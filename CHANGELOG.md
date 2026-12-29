# Changelog

## 2026-12-29T14:40:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of Sections 1-2, exact `liminf sat(n, H) / n = 47 / 2`, and `lem_cover_no_touch` (Lemma 2.2) for the 111-vertex 3-connected counterexample graph `H` of `arXiv:2612.41430` (Mei Lu, Yilin Pan, Haixiang Zhang: *"A counterexample to Tuza's saturation conjecture"*, Dec 2026). Remaining Section 3 gap bound (`n % 28 != 10`) is honestly disclosed as reserved for file #2.
- **Changed files:** `TuzaSaturation.lean` (`3,322L`, `187,986B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `16/16` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`h_order`: `[propext]`; `nodup_allHVerts`: `[propext, Quot.sound]`).
- **Verification status:** Double-`PASS` (`@verifier` + `@trust-auditor`); `lean -DautoImplicit=false TuzaSaturation.lean` exits `0` with `0` errors (minor deprecation/unused-simp warnings only); `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
