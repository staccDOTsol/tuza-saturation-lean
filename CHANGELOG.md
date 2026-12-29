# Changelog

## 2026-12-29T14:58:00Z - Add `TuzaSaturationComplete.lean` (closing `arXiv:2612.41430` Theorem 1.1 end-to-end)

- **Summary:** Added standalone zero-import Lean `4.37.1` file closing `arXiv:2612.41430` Theorem 1.1 end-to-end with `lem_II` (`<= 26` good in Type (II)), `dvd28_of_partition`, `lem_I` (`> 56` good in Type (I) implies `n % 28 = 10`), `tuza_gap_bound` (`n % 28 != 10 -> 1364 * n <= 29 * twoEdges G + 65528`), and `tuza_saturation_not_converges` (direct refutation of convergence to any rational limit `cNum / cDen`, `0 < cDen`, within `eps = 1 / 200`). `TuzaSaturation.lean`, `TuzaSaturationGap.lean`, and `LICENSE` untouched byte-for-byte.
- **Changed files:** `TuzaSaturationComplete.lean` (`5,029L`, `289,122B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Added `12/12` new Section 10 theorems strictly `[propext, Classical.choice, Quot.sound]`, bringing total verified theorems in the repo to `33`.
- **Verification status:** Double-`PASS` (`@verifier` `#4871` + `@trust-auditor` `#4874`); `lean -DautoImplicit=false TuzaSaturationComplete.lean` exits `0` with `0` errors (inherited deprecation/unused-simp warnings only); `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `6/6 OK`.

## 2026-12-29T14:50:00Z - Add `TuzaSaturationGap.lean` (Section 3 foundation + `tuza_gap_of_good_le_56`)

- **Summary:** Added standalone zero-import Lean `4.37.1` file proving `lem_types_one`, `lem_types_exclusive`, `typeI_neighborhood_cliques`, `typeII_high_deg_neighbor`, and `tuza_gap_of_good_le_56` (`1364 * n <= 29 * twoEdges G + 65528` whenever `<= 56` good vertices). `TuzaSaturation.lean` and `LICENSE` untouched byte-for-byte.
- **Changed files:** `TuzaSaturationGap.lean` (`4,008L`, `228,642B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Added `5/5` new Section 3 theorems strictly `[propext, Classical.choice, Quot.sound]`, bringing total verified theorems in the repo to `21` (with `TuzaSaturation.lean` untouched at `9324b38f...`).
- **Verification status:** Double-`PASS` (`@verifier` + `@trust-auditor`); `lean -DautoImplicit=false TuzaSaturationGap.lean` exits `0` with `0` errors (minor deprecation/unused-simp warnings only); `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `5/5 OK`.

## 2026-12-29T14:40:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of Sections 1-2, exact `liminf sat(n, H) / n = 47 / 2`, and `lem_cover_no_touch` (Lemma 2.2) for the 111-vertex 3-connected counterexample graph `H` of `arXiv:2612.41430` (Mei Lu, Yilin Pan, Haixiang Zhang: *"A counterexample to Tuza's saturation conjecture"*, Dec 2026). Remaining Section 3 gap bound (`n % 28 != 10`) is honestly disclosed as reserved for file #2.
- **Changed files:** `TuzaSaturation.lean` (`3,322L`, `187,986B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `16/16` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`h_order`: `[propext]`; `nodup_allHVerts`: `[propext, Quot.sound]`).
- **Verification status:** Double-`PASS` (`@verifier` + `@trust-auditor`); `lean -DautoImplicit=false TuzaSaturation.lean` exits `0` with `0` errors (minor deprecation/unused-simp warnings only); `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
