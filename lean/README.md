# Lean files

Lean 4 project with Mathlib (toolchain in `lean-toolchain`, Mathlib version pinned in `lakefile.toml` and
`lake-manifest.json`). Each result lives in its own folder under `Conjeturas/`:

- `Enunciado.lean`: the statement, `def Conjetura : Prop`.
- `EnunciadoB.lean`: a second formalization written independently, `B.Conjetura`.
- `Equivalencia.lean`: `theorem equivalencia : Conjetura ↔ B.Conjetura`.
- `Resultado.lean`: the result, e.g. `theorem refutacion : ¬ Conjetura`.

To build and check the axioms:

```
lake exe cache get
lake build
```

and, in a file importing the result, `#print axioms Conjeturas.Arxiv26110274901.refutacion`.
