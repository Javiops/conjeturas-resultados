#!/usr/bin/env python3
"""
Independent check of Conjecture 4.2 of arXiv:2612.03786 (T. Maki) in dimension n = 1.

Definitions used (see ENUNCIADO.md):
  X = N_0.  U - V = { x in X : x = u - v, u in U, v in V }  (differences kept only if >= 0).
  G(S): successors of x are x - S (inside X).  P(S) = P-positions (normal play).
  S(W) = { S subset X\\{0} : P(S) = W }.   M = (W - W)^c  (complement in X).
  "S minimum in S(W)": S in S(W) and S subset S1 for every S1 in S(W).
  Conjecture 4.2: S minimum in S(W)  ==>  (S - M) cap W = {0}.

Only exact integer arithmetic is used. Every infinite set that appears is eventually
periodic and is handled through an exact finite description (class EP below).
"""
import sys
from math import lcm

sys.setrecursionlimit(10000)


# ----------------------------------------------------------------------------------
# Eventually periodic subsets of N_0
# ----------------------------------------------------------------------------------
class EP:
    """x in E  iff  x in base when x < a+p,  else  a + (x-a) % p in base.
    So E is periodic with period p on [a, infinity)."""

    def __init__(self, a, p, base):
        self.a, self.p = a, p
        self.base = frozenset(x for x in base if 0 <= x < a + p)

    def __contains__(self, x):
        if x < 0:
            return False
        if x >= self.a + self.p:
            x = self.a + (x - self.a) % self.p
        return x in self.base

    def upto(self, L):
        return [x for x in range(L + 1) if x in self]

    def describe(self):
        pre = sorted(x for x in self.base if x < self.a)
        res = sorted(x - self.a for x in self.base if x >= self.a)
        tail = f"{self.p}N_0 + {set(res) if res else '{}'}"
        if self.a == 0:
            return tail
        return f"{set(pre) if pre else '{}'} U ({self.a} + {tail})"


def ep_equal(E, F):
    """Exact equality: both are periodic with period lcm(pE,pF) from max(aE,aF)."""
    B = max(E.a, F.a) + lcm(E.p, F.p)
    return all((x in E) == (x in F) for x in range(B))


def ep_complement(E):
    return EP(E.a, E.p, [x for x in range(E.a + E.p) if x not in E])


def ep_minus_self(W):
    """W - W inside X, exactly.
    Claim: d in W-W  iff  some b in W with b < a+p has b+d in W.
    (If b >= a+p, lower b and b+d by the same multiple of p while b stays >= a;
     both stay >= a, so membership is unchanged.)  For d >= a, b+d >= a, so the
    condition is p-periodic in d: W-W is again EP with the same (a, p)."""
    small = [b for b in range(W.a + W.p) if b in W]
    base = [d for d in range(W.a + W.p) if any((b + d) in W for b in small)]
    return EP(W.a, W.p, base)


# ----------------------------------------------------------------------------------
# Game outcomes
# ----------------------------------------------------------------------------------
def outcomes(S, L):
    """isP[x] for 0 <= x <= L in G(S). S is any finite iterable; only elements in [1, L]
    matter for these positions, so the result is exact for an infinite S given as S cap [1,L]."""
    Ss = sorted(s for s in set(S) if 1 <= s <= L)
    isP = [False] * (L + 1)
    for x in range(L + 1):
        isP[x] = all(not isP[x - s] for s in Ss if s <= x)
    return isP


def P_of_finite(S, L=3000):
    """P(S) for finite S, as an EP set, with a proof certificate.
    For x >= m = max S, isP[x] depends only on (isP[x-1], ..., isP[x-m]).
    If the window isP[a..a+m-1] equals isP[a+p..a+p+m-1], induction on y >= a gives
    isP[y] = isP[y+p] for every y >= a.  We return the smallest such p, then smallest a."""
    S = sorted(set(S))
    m = max(S)
    isP = outcomes(S, L)
    for p in range(1, L // 2):
        for a in range(0, L - p - m):
            if isP[a:a + m] == isP[a + p:a + p + m]:
                W = EP(a, p, [x for x in range(a + p) if isP[x]])
                # sanity: agrees with direct computation on the whole range
                assert all((x in W) == isP[x] for x in range(L + 1))
                return W, (a, p, m)
    raise RuntimeError("no period found")


def is_P_set_of_finite(A, S):
    """Exact check that A (EP) equals P(S) for finite S, by the defining property
    A = { x : no s in S with s <= x and x - s in A }  (unique solution, induction on x).
    For x >= A.a + max S both sides are A.p-periodic in x, so one extra period suffices."""
    m = max(S)
    for x in range(A.a + m + A.p):
        rhs = not any(s <= x and (x - s) in A for s in S)
        if (x in A) != rhs:
            return False, x
    return True, None


def is_P_set_finiteA(A, T):
    """Exact check that the FINITE set A equals P(T) for EP set T (T subset X\\{0}).
    Defining property: x in A  iff  no a in A with x - a in T (x - a >= 0).
    For x > max A, x is not in A and the right side is T.p-periodic once x - max A >= T.a."""
    mA = max(A)
    for x in range(mA + T.a + T.p + 1):
        rhs = not any(a <= x and (x - a) in T for a in A)
        if (x in A) != rhs:
            return False, x
    return True, None


# ----------------------------------------------------------------------------------
# Minimum test
# ----------------------------------------------------------------------------------
def F(W, M, x):
    """Moves m in M (the only allowed moves for members of S(W)) taking x into W."""
    return [m for m in range(1, x + 1) if m in M and (x - m) in W]


def forcing_witness(W, M, s, xmax=500):
    """x not in W with F(x) = {s}. Then every S1 in S(W) contains s:
    S1 subset M (Lemma A) and x is an N-position of G(S1), so S1 has a move from x into W,
    and the only candidate is s."""
    for x in range(xmax + 1):
        if x not in W and F(W, M, x) == [s]:
            return x
    return None


def dfs_all_truncations(W, L):
    """Exhaustive, independent of M: all T subset [1, L] with P(T) cap [0,L] = W cap [0,L].
    For any S1 in S(W), T = S1 cap [1,L] is one of them (positions <= L only use moves <= L).
    Returns (count, intersection, union)."""
    Wb = [x in W for x in range(L + 1)]
    assert Wb[0]
    res = {"count": 0, "inter": None, "union": set()}

    def rec(k, T):
        if k > L:
            res["count"] += 1
            st = set(T)
            res["inter"] = st if res["inter"] is None else (res["inter"] & st)
            res["union"] |= st
            return
        for include in (False, True):
            T2 = T + [k] if include else T
            isP = all(not Wb[k - t] for t in T2)
            if isP == Wb[k]:
                rec(k + 1, T2)

    rec(1, [])
    return res["count"], sorted(res["inter"] or []), sorted(res["union"])


def first_mismatch(S_list, W, L):
    isP = outcomes(S_list, L)
    for x in range(L + 1):
        if isP[x] != (x in W):
            return x
    return None


# ----------------------------------------------------------------------------------
# Main analysis of one finite S
# ----------------------------------------------------------------------------------
def analyse(S, L_dfs, L_big, out):
    S = sorted(S)
    out(f"\n{'=' * 78}\nS = {set(S)}   (X = N_0)\n{'=' * 78}")

    # 1. P(S)
    W, (a, p, m) = P_of_finite(S)
    out(f"[1] P(S) = W = {W.describe()}")
    out(f"    certificate: window of length max S = {m} at a = {a} repeats at a + p = {a + p};"
        f" recurrence has memory {m}, so W is periodic with period {p} from {a}.")
    ok, bad = is_P_set_of_finite(W, S)
    out(f"    independent exact check (x in W <=> no move into W), all residues: {ok}")
    mm = first_mismatch(S, W, L_big)
    out(f"    direct outcome computation on [0, {L_big}] agrees with W: {mm is None}")
    out(f"    W cap [0,30] = {W.upto(30)}")

    # 2. M
    D = ep_minus_self(W)
    M = ep_complement(D)
    out(f"[2] W - W (in X) = {D.describe()}")
    # brute force cross-check of W - W on [0, 200] with b, a up to 1000
    Wl = W.upto(1000)
    Wset = set(Wl)
    bf = sorted({x - y for x in Wl for y in Wl if 0 <= x - y <= 200})
    out(f"    brute force W - W cap [0,200] (a, b <= 1000) agrees: {bf == D.upto(200)}")
    out(f"    M = (W - W)^c = {M.describe()}")
    out(f"    M cap [0,30] = {M.upto(30)}")
    out(f"    Theorem 1.2 check P(M) = W on [0,{L_big}]: "
        f"{first_mismatch(M.upto(L_big), W, L_big) is None}")

    # 3. S is minimum in S(W)
    out("[3] Is S the minimum of S(W)?")
    out(f"    S in S(W): yes (step [1], P(S) = W exactly).")
    out("    Lemma A (proved, not taken from the paper): every S1 in S(W) satisfies S1 subset M.")
    out("      If s in S1 and s = u - v with u, v in W, s > 0, then v is a successor of u in G(S1),")
    out("      but u, v are both P-positions of G(S1) = W: impossible. So S1 cap (W-W) = {}.")
    allforced = True
    for s in S:
        x = forcing_witness(W, M, s)
        if x is None:
            allforced = False
            out(f"    s = {s}: no forcing position found")
        else:
            out(f"    s = {s}: forced by x = {x} (x not in W; moves m in M with x - m in W: "
                f"{F(W, M, x)})")
    out(f"    => every element of S lies in every S1 in S(W): {allforced}")
    # monotonicity check: s is avoidable iff M \ {s} in S(W)
    for s in S:
        T = [t for t in M.upto(L_big) if t != s]
        x = first_mismatch(T, W, L_big)
        out(f"    check: P(M minus {{{s}}}) differs from W first at x = {x} (so M minus {{{s}}} not in S(W))")
    cnt, inter, union = dfs_all_truncations(W, L_dfs)
    out(f"    exhaustive search over ALL T subset [1,{L_dfs}] (no use of M) with "
        f"P(T) = W on [0,{L_dfs}]:")
    out(f"      number of such T = {cnt}; intersection of all = {inter}")
    out(f"      union of all = {union}")
    out(f"      M cap [1,{L_dfs}] = {M.upto(L_dfs)}")
    out(f"      S subset intersection: {set(S) <= set(inter)}")
    is_min = allforced and set(S) <= set(inter)
    out(f"    VERDICT [3]: S is the minimum (least element under inclusion) of S(W): {is_min}")
    out("      Hence S is also minimal, the unique minimal element, and of least cardinality.")

    # 4. (S - M) cap W  under the readings
    SM = sorted({s - t for s in S for t in M.upto(max(S)) if s - t >= 0})
    inter_W = [x for x in SM if x in W]
    out("[4] Condition of Conjecture 4.2")
    out(f"    Reading R1 (paper: differences in X): S - M = {SM}; (S - M) cap W = {inter_W}")
    # R2: differences in Z; M = X \ (W -_Z W) equals M because (W -_Z W) cap X = W -_X W
    B = 300
    SMz = sorted({s - t for s in S for t in M.upto(B)})
    out(f"    Reading R2 (differences in Z, M = X minus (W -_Z W) = same M): "
        f"(S - M) cap W = {[x for x in SMz if x in W]}")
    # R3: M_Z = Z \ (W -_Z W) = M  U  -M   (W -_Z W is symmetric)
    MZ = M.upto(B) + [-t for t in M.upto(B)]
    SMZ = sorted({s - t for s in S for t in MZ})
    r3 = [x for x in SMZ if x in W and x <= 40]
    out(f"    Reading R3 (complement taken in Z, so M has negatives): "
        f"(S - M) cap W cap [0,40] = {r3}")
    holds = inter_W == [0]
    out(f"    VERDICT [4]: (S - M) cap W = {{0}} ?  {holds}")
    if is_min and not holds:
        out("    ==> S is minimum in S(W) but the conclusion of Conjecture 4.2 fails: COUNTEREXAMPLE.")
    return W, M


def reflexivity(S, W, out):
    """S* = P(S) minus {0};  S reflexive iff (S*)* = S.  Also Larsson's criterion (Thm 4.4)."""
    a1 = max(W.a, 1)  # start at 1 so that removing 0 does not remove the residue class of 0
    Sstar = EP(a1, W.p, [x for x in range(a1 + W.p) if x in W and x != 0])
    assert all((x in Sstar) == (x in W and x != 0) for x in range(2000))
    L = 400
    isP = outcomes(Sstar.upto(L), L)
    A = [x for x in range(L + 1) if isP[x]]
    ok = False
    if max(A) < L // 4:
        ok, _ = is_P_set_finiteA(set(A), Sstar)
    dual2 = sorted(set(A) - {0})
    out(f"    S* = P(S) minus {{0}} = {Sstar.describe()}  (first terms {Sstar.upto(25)})")
    out(f"    P(S*) = {A}  (exact check of this finite set: {ok});  (S*)* = {dual2}")
    out(f"    S reflexive ((S*)* = S): {dual2 == sorted(S)}")
    SS = sorted({x - y for x in S for y in S if x - y > 0})
    out(f"    Larsson criterion (Thm 4.4): (S - S) minus {{0}} = {SS}, in N(S): "
        f"{all(x not in W for x in SS)}")


def main():
    lines = []

    def out(s=""):
        print(s)
        lines.append(s)

    out("Verification of Conjecture 4.2, arXiv:2612.03786, dimension n = 1. Exact arithmetic.")

    # ---------------- sanity checks against examples printed in the paper ----------------
    out("\n--- Sanity checks against the paper's own examples ---")
    for S, claimW, claimM in [
        ([1, 2, 3], "4N_0 + {0}", "4N_0 + {1, 2, 3}"),
        ([1, 2, 9, 10], "11N_0 + {0, 3, 6}", "11N_0 + {1, 2, 4, 7, 9, 10}"),
        ([1, 2, 6], "7N_0 + {0, 3}", "7N_0 + {1, 2, 5, 6}"),
    ]:
        W, _ = P_of_finite(S)
        M = ep_complement(ep_minus_self(W))
        SM = sorted({s - t for s in S for t in M.upto(max(S)) if s - t >= 0})
        out(f"S = {set(S)}: P(S) = {W.describe()} (paper: {claimW}); M = {M.describe()} "
            f"(paper: {claimM}); S - M = {SM}; (S-M) cap W = {[x for x in SM if x in W]}")
    W11, _ = P_of_finite([1, 2, 9, 10])
    for S in ([1, 2, 4, 9], [1, 2, 7, 9], [1, 2, 9, 10], [1, 2, 9]):
        W, _ = P_of_finite(S)
        out(f"  P({set(S)}) == 11N_0 + {{0,3,6}}: {ep_equal(W, W11)}")
    out("  (paper: first three are in S(W) and minimal; {1,2,9} not in S(W), so no minimum)")
    out("  Note: paper writes (S-M) cap P(S) = {0,1,2,9} for S = {1,2,9,10}; exact value above.")

    # ---------------- main cases ----------------
    W23, M23 = analyse([2, 3], L_dfs=40, L_big=3000, out=out)
    out("    Reflexivity (context for Theorem 4.3 and the example after it):")
    reflexivity([2, 3], W23, out)
    W5 = EP(0, 5, [0, 1])
    out(f"    P({{2,3}}) equals the paper's W = 5N_0 + {{0,1}} (example after Thm 4.3): "
        f"{ep_equal(W23, W5)}")

    W24, M24 = analyse([2, 4], L_dfs=34, L_big=3000, out=out)
    out("    Reflexivity:")
    reflexivity([2, 4], W24, out)
    W6 = EP(0, 6, [0, 1])
    out(f"    P({{2,4}}) equals 6N_0 + {{0,1}} (paper's ((W minus 0)*)* plus 0): {ep_equal(W24, W6)}")
    out("    Corollary 4.6 (conditional) for W = 6N_0+{0,1}: (I) holds (minimum {2,4}),"
        " (II) is ((W minus 0)* - M) cap W = {0}; (W minus 0)* = {2,4}, so (II) is the R1 line above.")

    # ---------------- small scan ----------------
    out("\n--- Scan: all S subset {1..7}; S proved minimum (every element forced) vs condition ---")
    n_min = n_bad = 0
    bad = []
    for mask in range(1, 1 << 7):
        S = [i + 1 for i in range(7) if mask >> i & 1]
        W, _ = P_of_finite(S, L=1500)
        M = ep_complement(ep_minus_self(W))
        if not all(forcing_witness(W, M, s, xmax=200) is not None for s in S):
            continue
        n_min += 1
        SM = {s - t for s in S for t in M.upto(max(S)) if s - t >= 0}
        if sorted(x for x in SM if x in W) != [0]:
            n_bad += 1
            bad.append(S)
    out(f"  sets proved minimum: {n_min}; of these, violating (S-M) cap W = {{0}}: {n_bad}")
    out(f"  first violators: {bad[:12]}")

    return lines


if __name__ == "__main__":
    main()
