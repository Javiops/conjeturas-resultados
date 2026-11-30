# How results are verified

Each result goes through these steps. Different agents do different steps, and an agent never marks its own work
as verified: the deciding checks (running scripts, compiling Lean, listing axioms) are run by a program, not by an
agent.

1. **Exact statement.** The conjecture is copied literally from the paper (with the arXiv version), rewritten
   as a self-contained statement, and a separate agent compares the rewrite with the original and reports any
   missing, extra or changed hypothesis. Real ambiguities are recorded and stated in the result.
2. **Prior work.** Before attacking and again before publishing we search arXiv, Semantic Scholar, OpenAlex,
   DataCite (Zenodo, figshare), GitHub (including the repositories of other groups that use AI on conjectures),
   and the web. Anything someone else resolved first is withdrawn and does not count.
3. **Counterexamples** are saved as data. An independent verifier that never saw the search code writes its
   own checking script with exact arithmetic. The result counts only if that script, run by the system, ends with
   `VEREDICTO: CONFIRMADO`.
4. **Proofs** are reviewed by two independent agents with different roles (step-by-step checking and
   adversarial re-derivation). One serious flaw rejects the proof.
5. **Lean 4 + Mathlib.** Two agents formalize the statement separately, without seeing each other. A third
   proves in Lean that the two formalizations are equivalent. A fourth proves the result against the fixed
   statement, which it cannot modify. The files are compiled and the axioms checked: `sorry`, `axiom`, `admit`
   and similar are rejected, and the only accepted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Double formalization replaces a human check of the formal statement. It is not infallible: both formalizers
could misread the paper in the same way. That is why every result also gives the literal statement and an
elementary explanation you can check by hand.
