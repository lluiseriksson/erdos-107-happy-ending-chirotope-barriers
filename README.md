# Erdős #107 Happy Ending Chirotope Barriers

Self-contained **Lean 4.36.0 (`Init`-only)** + **exact-$\mathbb{Z}/\mathbb{Q}$ Python** formalization and adversarial certificate suite for Erdős Problem #107 ($ES(n)$ Happy Ending chirotopes, monotone 3-signotope `packet`/`even` barriers, recursive $T(k,\ell)$ witnesses, and SAT extinction thresholds).

## Highlights

- **Pure `Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 Mathlib, 0 `sorryAx`, 0 `Classical.choice`):**
  - [`lean/HappyEndingChirotope.lean`](lean/HappyEndingChirotope.lean): 25 universal theorems including determinant shear invariance, Grassmann–Plücker syzygies (`plucker_unit_id`, `plucker_left_x_id`, `plucker_right_x_id`, and the key third relation `plucker_mid_x_id` closing patterns `0110`/`1001`), full realizable 3-signotope `packet` proof (`realizable_satisfies_packet`), Carathéodory interior/convex 4-point equivalence (`packet_even_iff_convex4`, `packet_not_even_iff_interior4`), cup/cap transitivity, and binomial sum bounds (`erdos_szekeres_lower_sum`, `erdos_szekeres_upper_le_pow2`).
  - [`lean/HappyEndingCerts.lean`](lean/HappyEndingCerts.lean): 16 zero-axiom kernel `decide` certificates (`cert01`–`cert16`) verifying exact integer constructions for $ES(4)\ge 5$ ($N=4$), $ES(5)\ge 9$ ($N=8$), $ES(6)\ge 17$ ($N=16$), $T(3,4)/T(4,4)$ cup-cap freedom, exhaustive 1024-state SAT proof of $ES(4)\le 5$, and exact gap tables $n=3\dots 8$.
  - [`lean/AuditAxioms.lean`](lean/AuditAxioms.lean): verifies all 41 Lean theorems (`0` `Classical.choice`, `0` `sorryAx`).
- **AST-Audited Zero-Float Verifier ([`scripts/verify_erdos107.py`](scripts/verify_erdos107.py)):**
  - `float_literals = 0`, `float_calls = 0`, `ast_div = 0`, `ast_clean = true`.
  - Emits 16 SHA-256 JSON certificates (`C01`–`C16`) + [`certificates/MANIFEST.json`](certificates/MANIFEST.json), including `C08` ($N=32$ exact integer $ES(7)\ge 33$ general-position witness with `0` convex 7-gons) and CaDiCaL 153 SAT proofs (`C09`–`C11`: $ES(4)=5$, $ES(5)=9$).
- **Adversarial Tests ([`tests/test_adversarial.py`](tests/test_adversarial.py)):** `58 passed in 1.61s`.
- **Figures & Paper:** 3 300-DPI PNG figures in [`figures/`](figures/) and LaTeX manuscript in [`paper/main.tex`](paper/main.tex) ([`paper/main.pdf`](paper/main.pdf)).

## Reproducing Locally / on Linux

```bash
lake build
lake env lean lean/AuditAxioms.lean
python3 scripts/verify_erdos107.py
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
