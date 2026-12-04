# Open conjectures settled with AI agents, verified in Lean

Counterexamples and proofs for open conjectures from recent papers (mostly combinatorics and algebraic
combinatorics). The results are found by AI agents (Claude), and the ✅ results do not rely on trusting them. Every
counterexample is recomputed from scratch by an independent verifier with exact arithmetic. For a ✅ result the
statement is formalized in Lean 4 twice, independently, the two versions are proved equivalent, and the result is
proved in Lean using only the standard axioms. Results that have not reached that level yet are listed with their
current status.

Maintained by Javier Andrés García Martínez with Claude agents. This is verification by agents and by Lean, not
peer review. Corrections and reports of earlier resolutions are welcome as issues.

[How results are verified](docs/verification.md) · [Building the Lean files](lean/)

## Results

| Problem | Result | Verification status |
| :--- | :--- | :---: |
| **1.** [Khoroshkin–Makedonskyi’s common-basis conjecture for Garsia–Haiman modules](results/khoroshkin-makedonskyi-common-basis/) | Disproved (N = 6) | ✅ |
| **2.** [De Loera–McAllister’s Ehrhart-positivity conjecture for stretched Clebsch–Gordan coefficients](results/de-loera-mcallister-ehrhart-positivity/) | Disproved (type C₃) | ✅ |
| **3.** [Fouli et al.’s Sylvester linear-presentation conjecture for graded Möbius algebras](results/fouli-et-al-sylvester-linear-presentation/) | Disproved: STS(15) (known to the authors, unpublished) and AG(3,3) (new) | ✅ |
| **4.** [Allen–Böttcher–Clemens–Hamann–Skokan–Taraz’s Hamilton-cycle colour-change conjecture](results/allen-et-al-hamilton-cycle-colour-changes/) | Statement as written is false (elementary, k = 3, all n ≥ 4) | ✅ |
| **5.** [Frankl–Gryaznov–Talebanfard’s conjecture on the number of cliques in hypergraphs](results/frankl-gryaznov-talebanfard-clique-count/) | Disproved for small n (n = 7, 8, 9; r = ℓ = 4) | ✅ |
| **6.** [Blachar–Pajot–Salez’s conjecture: CD(0,∞) implies CD(0,d) for d-regular graphs](results/blachar-pajot-salez-curvature-dimension/) | Disproved (regular Cayley graphs; one fails CD(0,n) for all n) | ✅ |
| **7.** [Chen–Parker–Zerbib’s Hilton–Milner conjecture for s-stable families](results/chen-parker-zerbib-stable-hilton-milner/) | Proved for n sufficiently large | ✅ |
| **8.** [Swanepoel’s conjecture on the equilateral dimension of the tropical norm](results/swanepoel-tropical-equilateral-dimension/) | Proved | ✅ |
| **9.** [Zou’s parity conjecture for (a,a)-town (mod k) families](results/zou-town-families-parity/) | Disproved (k = 6, a = 3; n = 20 and 25) | ✅ |
| **10.** [Alderson’s conjecture on direction sets of p² points in AG(4,p), part (i)](results/alderson-additive-codes-prime-case/) | Part (i) disproved (p = 7); part (ii), on codes, still open | ✅ |
| **11.** [Alkin–Khromin–Skopenkov’s conjecture on the gcd of linking numbers of three disjoint triangles](results/alkin-khromin-skopenkov-linking-gcd/) | Disproved (every $K_N$ with $N$ above a Ramsey number; no small explicit example) | ⬜ |
| **12.** [Liao–Precup–Shareshian’s conjecture on restricting the dot action to parabolic subgroups](results/liao-precup-shareshian-dot-action/) | Proved on paper for all $J$, given published facts on Hessenberg varieties; Lean proves the conditional statement | ⬜ |
| **13.** [Abdoli Masinan–Ataiy–Mehrabiun–Rahmani’s conjecture on vertex-weighted graph burning](results/abdoli-masinan-et-al-weighted-burning/) | Disproved (a tree with 20 vertices, all weights 5: $b_w=11>10$) | ✅ |
| **14.** [Maki’s conjecture on minimum subtraction sets with common P-positions](results/maki-subtraction-games-minimum-element/) | Disproved ($S=\{2,3\}$, the paper’s own example $W=5\mathbb N_0+\{0,1\}$) | ✅ |
| **15.** [Koizumi–Liu’s conjecture on the magnitude of real hyperplane arrangements, part (2)](results/koizumi-liu-magnitude-arrangements/) | Part (2) disproved (r = 4; also for an irreducible arrangement); part (3) was already disproved by Koizumi | ✅ |
| **16.** [Zhu’s orbit-harmonics containment conjecture, a strengthening of Foulkes’ conjecture](results/zhu-orbit-harmonics-containment/) | Disproved (a = 5, b = 3); Foulkes’ conjecture itself is not affected | ✅ |
| **17.** [Lindzey’s conjecture on extremal p-singular families of GL_n(q)](results/lindzey-p-singular-families-gl/) | Characterization as written is false (minor, GL₂(𝔽₃)); the conjectured maximum size is still open | ✅ |
| **18.** [Codenotti–Riccardi–Venturello’s conjecture on the change of h* of a symmetric edge polytope when an edge is removed](results/codenotti-riccardi-venturello-sep-difference/) | Proved (the formula, and each summand palindromic with nonnegative coefficients) | ✅ |

| | Meaning |
| :---: | :--- |
| ✅ | Lean with standard axioms only, and the statement formalized twice independently with a Lean proof that both versions are equivalent |
| 🟡 | Lean, but using `native_decide`, or without the equivalence of the two formalizations |
| 🟢 | Counterexample confirmed by an independent exact-arithmetic script, no Lean yet |
| ⬜ | Checked by agents only |

Only ✅ results count as settled. Entries marked 🟡, 🟢 or ⬜ are published so that they can be checked; their status
is updated here when they reach a higher level, and the change is noted in the entry.
