#!/usr/bin/env python3
"""
Independent check of a claimed counterexample to Conjecture 3.3 of arXiv:2612.02839
(b_w(G) <= ceil(sqrt(n * w_max)) for every connected vertex-weighted graph G of order n).

Everything is written from Definition 2.1 (lines 188-197 of the .tex source), see ENUNCIADO.md.
All arithmetic is on Python integers; no floating point is used anywhere.

Readings that are checked (each reported separately):
  R1  literal Definition 2.1: a vertex first activated in round t transmits in round t + w(v);
      the process is complete when every vertex is active; at most one source per round,
      chosen among vertices inactive at the start of the round; rounds are 1, 2, ...
      (R1 also covers "a source may be an active vertex": such a selection has no effect, so it
      equals "no source", which the searches already allow. "Mandatory source" is a restriction,
      so it cannot lower b_w; the 11-round schedule is also replayed in a mandatory version.)
  R2  off-by-one reading (contradicts line 192): resistance is also decreased in the activation
      round, so a vertex activated in round t transmits in round t + w(v) - 1.
  R3  "complete = every vertex burned" (contradicts line 196).

State representation used by the simulator: rho[v] = -1 if v is inactive,
rho[v] = k > 0 if v is active with remaining resistance k, rho[v] = 0 if v is burned.
"""

import random
import sys
import time
from itertools import combinations

INACTIVE = -1


class IllegalMove(Exception):
    pass


# ----------------------------------------------------------------------------------------------
# Graphs
# ----------------------------------------------------------------------------------------------

def make_graph(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        assert b not in adj[a], "multi-edge"
        adj[a].append(b)
        adj[b].append(a)
    return [tuple(sorted(x)) for x in adj]


def is_tree(n, edges, adj):
    if len(edges) != n - 1:
        return False
    seen = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return len(seen) == n


def ceil_sqrt(m):
    """Exact integer ceil(sqrt(m)) for m >= 0."""
    r = 0
    while r * r < m:
        r += 1
    return r


# ----------------------------------------------------------------------------------------------
# Readings
# ----------------------------------------------------------------------------------------------

class Reading:
    def __init__(self, name, desc, offset, mode):
        # offset: remaining resistance given at activation, as a function of w(v).
        #   R1, R3: w(v)      (transmit in round t + w(v))
        #   R2:     w(v) - 1  (transmit in round t + w(v) - 1)
        # mode: 'active' (complete when all active) or 'burned' (complete when all burned)
        self.name, self.desc, self.offset, self.mode = name, desc, offset, mode

    def assign(self, w):
        a = [self.offset(x) for x in w]
        # With a resistance of 0 at activation the vertex would have to transmit in its own
        # activation round (chains of transmissions inside one round); not needed here.
        assert all(x >= 1 for x in a), "this reading needs every resistance >= 1"
        return a


R1 = Reading("R1", "literal Def. 2.1: transmit at t+w(v), complete = all ACTIVE", lambda x: x, "active")
R2 = Reading("R2", "off-by-one: transmit at t+w(v)-1, complete = all ACTIVE", lambda x: x - 1, "active")
R3 = Reading("R3", "transmit at t+w(v), complete = all BURNED", lambda x: x, "burned")


# ----------------------------------------------------------------------------------------------
# (a) Literal round-by-round simulator
# ----------------------------------------------------------------------------------------------

def play_round(rho, src, adj, assign):
    """One round of Definition 2.1, starting from the state rho at the start of the round.

    - The source (if any) must be inactive at the start of the round (line 190); it is activated
      immediately with remaining resistance assign[src] (line 192).
    - Every vertex activated in an EARLIER round with resistance k > 0 has its resistance decreased
      by one (line 192: "decreases by one in each subsequent round", "not decreased in its
      activation round"). If it reaches 0 now, the vertex burns and transmits to all neighbours,
      activating those still inactive (line 192).
    - Source selection and transmission are concurrent (line 194): both act on the start-of-round
      state; a vertex reached both ways is simply activated in this round.
    - Active vertices keep their resistance when fire arrives again (line 194).
    """
    if src is not None and rho[src] != INACTIVE:
        raise IllegalMove("source %d is not inactive at the start of the round" % src)
    new = list(rho)
    newly = set()
    if src is not None:
        newly.add(src)
    for v, k in enumerate(rho):
        if k > 0:
            new[v] = k - 1
            if k == 1:  # reaches zero in this round: burned, transmits
                for u in adj[v]:
                    if rho[u] == INACTIVE:
                        newly.add(u)
    for u in newly:
        new[u] = assign[u]
    return tuple(new)


def is_complete(rho, mode):
    if mode == "active":
        return all(k != INACTIVE for k in rho)
    return all(k == 0 for k in rho)


def simulate(schedule, adj, w, reading, verbose=False, max_rounds=10000):
    """Replay a schedule (list: entry r-1 = source of round r, or None). After the list ends no
    more sources are chosen. Returns (completion round, trace lines). Raises IllegalMove."""
    assign = reading.assign(w)
    n = len(adj)
    rho = tuple([INACTIVE] * n)
    lines = []
    if is_complete(rho, reading.mode):
        return 0, lines
    for r in range(1, max_rounds + 1):
        src = schedule[r - 1] if r - 1 < len(schedule) else None
        rho = play_round(rho, src, adj, assign)
        if verbose:
            n_act = sum(1 for k in rho if k != INACTIVE)
            n_burn = sum(1 for k in rho if k == 0)
            st = " ".join("." if k == INACTIVE else ("B" if k == 0 else str(k)) for k in rho)
            lines.append("  round %2d  source=%-4s active=%2d burned=%2d  [%s]"
                         % (r, "-" if src is None else str(src), n_act, n_burn, st))
        if is_complete(rho, reading.mode):
            return r, lines
    return None, lines


# ----------------------------------------------------------------------------------------------
# Directed delay distance and coverage sets
# ----------------------------------------------------------------------------------------------

def delay_distance(adj, assign):
    """D[x][v] = min over paths x=v0..vl=v of assign(v0)+...+assign(v_{l-1}) (destination excluded).
    Under R1 this is d_w of Definition 2.2. Floyd-Warshall on integers."""
    n = len(adj)
    INF = 10 ** 9
    D = [[INF] * n for _ in range(n)]
    for x in range(n):
        D[x][x] = 0
        for u in adj[x]:
            D[x][u] = assign[x]
    for k in range(n):
        Dk = D[k]
        for i in range(n):
            dik = D[i][k]
            if dik == INF:
                continue
            Di = D[i]
            for j in range(n):
                if dik + Dk[j] < Di[j]:
                    Di[j] = dik + Dk[j]
    return D


def coverage(adj, w, reading, B):
    """cov[i][x] = bitmask of vertices v with i + D[x][v] <= deadline(v), for rounds i = 1..B,
    where deadline(v) = B ('active' mode) or B - assign(v) ('burned' mode).

    WHY THIS IS A NECESSARY CONDITION (used for sound pruning and for the cover search).
    Causal-chain argument, straight from Definition 2.1: every vertex v that is not a source was
    activated in round act(v) by the transmission of a neighbour u, and u transmits exactly in
    round act(u) + assign(u). So act(v) = act(u) + assign(u). Following these predecessors back
    (activation rounds strictly decrease, so no vertex repeats and the chain is a path) we reach
    a source x selected in some round i, and act(v) = i + (sum of assign over the path except v)
    >= i + D[x][v]. Hence: if v is active by round B (resp. burned by round B, i.e. activated by
    B - assign(v)), then v is in cov[i][x] for the round i and vertex x of the source that starts
    v's chain. At most one source is selected per round."""
    assign = reading.assign(w)
    n = len(adj)
    D = delay_distance(adj, assign)
    if reading.mode == "active":
        deadline = [B] * n
    else:
        deadline = [B - assign[v] for v in range(n)]
    cov = [None] * (B + 1)
    for i in range(1, B + 1):
        row = []
        for x in range(n):
            m = 0
            for v in range(n):
                if i + D[x][v] <= deadline[v]:
                    m |= 1 << v
            row.append(m)
        cov[i] = tuple(row)
    return cov


# ----------------------------------------------------------------------------------------------
# (b1) Direct search over legal schedules, driven by the simulator, with sound pruning
# ----------------------------------------------------------------------------------------------

def direct_search(adj, w, reading, B, stats):
    """Returns a legal schedule completing within B rounds, or None if none exists.

    The search branches, in every round r = 1..B, over ALL legal choices: no source, or any vertex
    inactive at the start of round r. The state at the start of a round (rho) determines the
    whole future for given future choices, so this enumerates every legal schedule.

    Pruning (sound): at the start of round r, run the simulator with no further sources up to
    round B. Let U = vertices that are then still not done (not active, or not burned in mode
    'burned'). Claim: in ANY continuation that completes by round B, every v in U is in
    cov[i][x_i] for a source x_i selected in some round i with r <= i <= B.
    Proof: take v in U and its causal chain (see coverage()) rooted at a source x selected in
    round i. If i >= r, the claim holds. If i < r, let v_j be the last chain vertex activated
    before round r. It is in the current state with the same remaining resistance, and it has not
    transmitted yet (otherwise v_{j+1} would be active before round r), so in the no-source run it
    transmits in the same round as in the continuation. By induction along the rest of the chain,
    in the no-source run each later chain vertex is activated no later than in the continuation
    (a vertex activated at round a transmits at a + assign and activates its next chain vertex
    unless that vertex is already active). So v is done by round B in the no-source run, i.e.
    v not in U, a contradiction.
    Hence |U| <= sum_{i=r..B} max_x |cov[i][x] & U| is necessary; nodes violating it are cut.
    No other pruning is used."""
    n = len(adj)
    assign = reading.assign(w)
    mode = reading.mode
    cov = coverage(adj, w, reading, B)
    # Group rounds with identical coverage rows, so the bound is computed once per group.
    groups_from = {}
    for r in range(1, B + 1):
        g = {}
        for i in range(r, B + 1):
            g[cov[i]] = g.get(cov[i], 0) + 1
        groups_from[r] = list(g.items())

    def unsatisfied_after_fire_only(rho, r):
        s = rho
        for _ in range(r, B + 1):
            s = play_round(s, None, adj, assign)
        U = 0
        for v, k in enumerate(s):
            if (mode == "active" and k == INACTIVE) or (mode == "burned" and k != 0):
                U |= 1 << v
        return U

    def rec(rho, r):
        stats["nodes"] += 1
        if is_complete(rho, mode):
            return []
        if r > B:
            return None
        U = unsatisfied_after_fire_only(rho, r)
        if U == 0:
            return [None] * (B - r + 1)
        need = U.bit_count()
        bound = 0
        for row, cnt in groups_from[r]:
            bound += cnt * max((m & U).bit_count() for m in row)
        if need > bound:
            stats["pruned"] += 1
            return None
        choices = [v for v in range(n) if rho[v] == INACTIVE] + [None]
        for c in choices:
            res = rec(play_round(rho, c, adj, assign), r + 1)
            if res is not None:
                return [c] + res
        return None

    return rec(tuple([INACTIVE] * n), 1)


def brute_force_min(adj, w, reading, limit):
    """No pruning at all: smallest B <= limit such that some legal schedule completes by B.
    Breadth-first over the set of states reachable after each round, trying every legal choice
    (no source, or any inactive vertex). Merging equal states is exact because the state at the
    start of a round determines the future. Only for tiny graphs (validates the pruned searches)."""
    n = len(adj)
    assign = reading.assign(w)
    states = {tuple([INACTIVE] * n)}
    for B in range(0, limit + 1):
        if any(is_complete(s, reading.mode) for s in states):
            return B
        states = {play_round(s, c, adj, assign)
                  for s in states
                  for c in [v for v in range(n) if s[v] == INACTIVE] + [None]}
    return None


# ----------------------------------------------------------------------------------------------
# (b2) Exact cover search (second, different complete method)
# ----------------------------------------------------------------------------------------------

def cover_search(adj, w, reading, B):
    """Search for sources x_1..x_B (x_i may be 'none') with union of cov[i][x_i] = V.

    Necessity: shown in coverage(). Completeness of the search: the lowest-index uncovered vertex
    u must be covered by some (round, centre); we branch over all of them. Rounds whose coverage
    rows are identical are interchangeable, so we only record how many rounds of each class are
    still free. Failed (uncovered set, free counts) pairs are memoised; this is exact because the
    rest of the search depends only on that pair.
    Sufficiency is NOT assumed: any cover found is turned into a schedule and replayed by the
    simulator."""
    n = len(adj)
    cov = coverage(adj, w, reading, B)
    classes = []
    class_rounds = []
    index = {}
    for i in range(1, B + 1):
        if cov[i] not in index:
            index[cov[i]] = len(classes)
            classes.append(cov[i])
            class_rounds.append([])
        class_rounds[index[cov[i]]].append(i)
    full = (1 << n) - 1
    fail = set()

    def rec(uncov, free):
        if uncov == 0:
            return []
        key = (uncov, free)
        if key in fail:
            return None
        u = (uncov & -uncov).bit_length() - 1
        for c, cnt in enumerate(free):
            if cnt == 0:
                continue
            nf = free[:c] + (cnt - 1,) + free[c + 1:]
            for x in range(n):
                m = classes[c][x]
                if (m >> u) & 1:
                    res = rec(uncov & ~m, nf)
                    if res is not None:
                        return [(c, x)] + res
        fail.add(key)
        return None

    picks = rec(full, tuple(len(r) for r in class_rounds))
    if picks is None:
        return None
    xs = [None] * (B + 1)
    used = [0] * len(classes)
    for c, x in picks:
        xs[class_rounds[c][used[c]]] = x
        used[c] += 1
    return xs[1:]


def cover_to_schedule(xs, adj, w, reading):
    """Round i: select x_i if it is inactive at the start of round i, otherwise select nothing."""
    assign = reading.assign(w)
    rho = tuple([INACTIVE] * len(adj))
    sched = []
    for x in xs:
        c = x if (x is not None and rho[x] == INACTIVE) else None
        sched.append(c)
        rho = play_round(rho, c, adj, assign)
    return sched


def min_by_cover(adj, w, reading, upto):
    for B in range(1, upto + 1):
        xs = cover_search(adj, w, reading, B)
        if xs is not None:
            return B, xs
    return None, None


# ----------------------------------------------------------------------------------------------
# Self-tests of the simulator and of both searches
# ----------------------------------------------------------------------------------------------

def self_tests(out):
    ok = True
    # 1. The worked example of the paper (lines 199-270): P7, w(v4)=1, others 2,
    #    sources v3, v7, v1 in rounds 1-3, none in round 4. Expected states from the figure.
    adj = make_graph(7, [(i, i + 1) for i in range(6)])
    w = [2, 2, 2, 1, 2, 2, 2]
    expected = [
        (-1, -1, 2, -1, -1, -1, -1),
        (-1, -1, 1, -1, -1, -1, 2),
        (2, 2, 0, 1, -1, -1, 1),
        (1, 1, 0, 0, 2, 2, 0),
    ]
    rho = tuple([INACTIVE] * 7)
    assign = R1.assign(w)
    for r, (src, exp) in enumerate(zip([2, 6, 0, None], expected), start=1):
        rho = play_round(rho, src, adj, assign)
        good = rho == exp
        ok &= good
        out("  paper figure, end of round %d: %s %s" % (r, rho, "OK" if good else "MISMATCH, expected %s" % (exp,)))
    good = is_complete(rho, "active")
    ok &= good
    out("  paper figure: complete after round 4: %s" % good)

    # 2. Unit weights = classical burning; b(P_n) = ceil(sqrt(n)) (lines 93-94).
    for n in range(1, 13):
        adj = make_graph(n, [(i, i + 1) for i in range(n - 1)])
        w = [1] * n
        bc, _ = min_by_cover(adj, w, R1, n)
        bd = None
        for B in range(1, n + 1):
            st = {"nodes": 0, "pruned": 0}
            if direct_search(adj, w, R1, B, st) is not None:
                bd = B
                break
        good = bc == bd == ceil_sqrt(n)
        ok &= good
        out("  P_%d unit weights: cover=%s direct=%s expected=%d %s" % (n, bc, bd, ceil_sqrt(n), "OK" if good else "FAIL"))

    # 3. Star S_n, centre weight n, leaves weight 1: b_w = n-1 for n >= 5 (lines 462-466).
    for n in range(5, 9):
        adj = make_graph(n, [(0, i) for i in range(1, n)])
        w = [n] + [1] * (n - 1)
        bc, _ = min_by_cover(adj, w, R1, n)
        bd = None
        for B in range(1, n + 1):
            st = {"nodes": 0, "pruned": 0}
            if direct_search(adj, w, R1, B, st) is not None:
                bd = B
                break
        good = bc == bd == n - 1
        ok &= good
        out("  weighted star n=%d: cover=%s direct=%s expected=%d %s" % (n, bc, bd, n - 1, "OK" if good else "FAIL"))

    # 4. Random small trees, weights 2..3 (so R2 is defined): brute force without pruning vs both
    #    pruned searches, under all three readings.
    rnd = random.Random(20261203)
    count = 0
    for trial in range(60):
        n = rnd.randint(1, 6)
        edges = [(rnd.randrange(i), i) for i in range(1, n)]
        adj = make_graph(n, edges)
        w = [rnd.randint(2, 3) for _ in range(n)]
        for rd in (R1, R2, R3):
            lim = n + 4
            bb = brute_force_min(adj, w, rd, lim)
            bc, xs = min_by_cover(adj, w, rd, lim)
            bd = None
            for B in range(1, lim + 1):
                st = {"nodes": 0, "pruned": 0}
                s = direct_search(adj, w, rd, B, st)
                if s is not None:
                    bd = B
                    break
            sched_ok = True
            if xs is not None:
                cr, _ = simulate(cover_to_schedule(xs, adj, w, rd), adj, w, rd)
                sched_ok = cr is not None and cr <= bc
            good = (bb == bc == bd) and sched_ok
            ok &= good
            count += 1
            if not good:
                out("  random tree FAIL: n=%d edges=%s w=%s %s brute=%s cover=%s direct=%s"
                    % (n, edges, w, rd.name, bb, bc, bd))
    out("  random small trees: %d (tree, reading) cases compared, brute force = cover = direct: %s"
        % (count, "all OK" if ok else "SEE FAILURES"))
    return ok


# ----------------------------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------------------------

T1 = [(0, 1), (0, 11), (0, 16), (0, 18), (1, 2), (1, 7), (1, 9), (2, 3), (2, 5), (3, 4), (5, 6),
      (7, 8), (9, 10), (11, 12), (11, 14), (12, 13), (14, 15), (16, 17), (18, 19)]
T2 = [(0, 1), (0, 6), (0, 11), (0, 16), (0, 18), (1, 2), (1, 4), (2, 3), (4, 5), (6, 7), (6, 9),
      (7, 8), (9, 10), (11, 12), (11, 14), (12, 13), (14, 15), (16, 17), (18, 19)]


def main():
    out = print
    out("=== Self-tests ===")
    t0 = time.time()
    if not self_tests(out):
        out("SELF-TESTS FAILED")
        sys.exit(1)
    out("  self-tests passed (%.1f s)" % (time.time() - t0))

    # K_1 under R3: shows R3 cannot be the meaning of the conjecture.
    adj1 = make_graph(1, [])
    cr, _ = simulate([0], adj1, [1], R3)
    out("\nK_1 (w=1) under R3: completion round %s, conjectured bound ceil(sqrt(1*1)) = %d"
        % (cr, ceil_sqrt(1)))

    summary = []
    for name, edges in (("T1", T1), ("T2", T2)):
        n = 20
        adj = make_graph(n, edges)
        w = [5] * n
        wmax = max(w)
        bound = ceil_sqrt(n * wmax)
        out("\n" + "=" * 78)
        out("=== %s: n=%d, all weights 5, tree=%s, degrees=%s"
            % (name, n, is_tree(n, edges, adj), [len(a) for a in adj]))
        out("    n*w_max = %d, conjectured bound ceil(sqrt(n*w_max)) = %d" % (n * wmax, bound))
        assert is_tree(n, edges, adj)

        # ---- R1: exhaustive direct search for B = bound
        out("\n--- R1 (%s)" % R1.desc)
        st = {"nodes": 0, "pruned": 0}
        t0 = time.time()
        s = direct_search(adj, w, R1, bound, st)
        out("(b1) direct simulator search, every legal schedule of %d rounds: %s  [nodes=%d, cut=%d, %.1f s]"
            % (bound, "FOUND " + str(s) if s else "NONE completes", st["nodes"], st["pruned"], time.time() - t0))
        r1_lower = s is None

        # ---- R1: exact cover search for B = bound and bound+1
        xs10 = cover_search(adj, w, R1, bound)
        out("(b2) exact cover search, B=%d: %s" % (bound, "cover found " + str(xs10) if xs10 else "no cover"))
        r1_lower &= xs10 is None

        # ---- R1: uniform-weight shortcut (third check, uses the cover characterisation):
        #      with all weights 5 and B=10, rounds 1..5 reach radius 1 and rounds 6..10 radius 0,
        #      so B=10 is possible iff some 5 vertices have |N[S]| >= 15.
        best = 0
        for S in combinations(range(n), 5):
            m = 0
            for x in S:
                m |= 1 << x
                for u in adj[x]:
                    m |= 1 << u
            best = max(best, m.bit_count())
        out("(b3) max |N[S]| over 5-sets S = %d (need >= 15 for completion in 10 rounds)" % best)
        r1_lower &= best < 15

        # ---- R1: an 11-round schedule (c), found two ways and replayed
        xs11 = cover_search(adj, w, R1, bound + 1)
        sched = cover_to_schedule(xs11, adj, w, R1)
        cr, lines = simulate(sched, adj, w, R1, verbose=True)
        out("(c)  cover for B=%d: x_i = %s" % (bound + 1, xs11))
        out("     schedule (None = no source): %s" % sched)
        out("     replay by the simulator ('.' inactive, digit = remaining resistance, B = burned):")
        for ln in lines:
            out(ln)
        out("     completion round = %s" % cr)
        st = {"nodes": 0, "pruned": 0}
        s11 = direct_search(adj, w, R1, bound + 1, st)
        cr2, _ = simulate(s11, adj, w, R1)
        out("     direct search for B=%d also finds: %s -> replay completion round %s" % (bound + 1, s11, cr2))
        # Mandatory-source variant: fill empty rounds with some inactive vertex and replay.
        assign = R1.assign(w)
        rho = tuple([INACTIVE] * n)
        mand = []
        for r in range(1, cr + 1):
            c = sched[r - 1] if r - 1 < len(sched) else None
            if c is None:
                ina = [v for v in range(n) if rho[v] == INACTIVE]
                c = ina[0] if ina else None
            mand.append(c)
            rho = play_round(rho, c, adj, assign)
        crm, _ = simulate(mand, adj, w, R1)
        out("     mandatory-source version %s -> completion round %s" % (mand, crm))
        r1_b = bound + 1 if (r1_lower and cr == bound + 1) else None
        out("R1 RESULT %s: b_w = %s, bound = %d -> %s" % (name, r1_b, bound,
            "COUNTEREXAMPLE" if r1_b and r1_b > bound else "not shown"))
        summary.append((name, "R1", r1_b, bound))

        # ---- R2 and R3: exact value by cover search (lower bound) + simulator replay (upper bound)
        for rd in (R2, R3):
            out("\n--- %s (%s)" % (rd.name, rd.desc))
            b, xs = min_by_cover(adj, w, rd, n + 10)
            sch = cover_to_schedule(xs, adj, w, rd)
            crr, _ = simulate(sch, adj, w, rd)
            out("     smallest B with a cover: %d; schedule %s replayed -> completion round %s" % (b, sch, crr))
            if b - 1 >= 1:
                st = {"nodes": 0, "pruned": 0}
                t0 = time.time()
                sd = direct_search(adj, w, rd, b - 1, st)
                out("     direct search for B=%d: %s  [nodes=%d, %.1f s]"
                    % (b - 1, "FOUND" if sd else "NONE completes", st["nodes"], time.time() - t0))
                exact = (sd is None) and crr == b
            else:
                exact = crr == b
            val = b if exact else None
            out("%s RESULT %s: value = %s, bound = %d -> %s" % (rd.name, name, val, bound,
                "exceeds bound" if val and val > bound else "within bound"))
            summary.append((name, rd.name, val, bound))

    out("\n" + "=" * 78)
    out("SUMMARY")
    for name, rd, val, bound in summary:
        out("  %s %s: value %s vs bound %d -> %s" % (name, rd, val, bound,
            "exceeds" if val is not None and val > bound else "does not exceed"))


if __name__ == "__main__":
    main()
