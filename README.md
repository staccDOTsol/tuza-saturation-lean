> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# tuza-saturation-lean

Standalone, zero-import Lean `4.37.1` formalization closing `arXiv:2612.41430` (Mei Lu, Yilin Pan, Haixiang Zhang, *"A counterexample to Tuza's saturation conjecture"*, December 2026) end-to-end: exact lower limit `liminf sat(n, H) / n = 47 / 2`, gap bound `1364 * n <= 29 * twoEdges G + 65528` for `n % 28 != 10`, and `tuza_saturation_not_converges` refuting convergence to any rational limit `cNum / cDen`.

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false TuzaSaturation.lean` (`0` errors; minor deprecation/unused-simp warnings only).
- All `16/16` headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or fewer (`h_order`: `[propext]`; `nodup_allHVerts`: `[propext, Quot.sound]`).

## What Is Proved (`TuzaSaturation.lean`)

The 111-vertex graph `H` is represented structurally as the disjoint union `A (28) + B (28) + C (23) + D (22) + S (10)` with `X ⊂ A`, `Y ⊂ B` (`|X| = |Y| = 3`), `a ∈ X`, `b ∈ Y`, `S = U (5) + V (4) + {z}`, complete joins `S - (X ∪ Y)`, `U - C`, `V - D`, and the single edge `ab`.

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `h_order` | `[propext]` | `allHVerts.length = 111`. |
| `nodup_allHVerts` | `[propext, Quot.sound]` | All 111 vertices of `H` are distinct. |
| `h_3_connected` | `[propext, Classical.choice, Quot.sound]` | Deleting any 2 vertices leaves `H` connected. |
| `lem_weight` | `[propext, Classical.choice, Quot.sound]` | Exact degree table, codegree `>= 10` (unique edge `ab`), Cameron-Puleo weight `>= 48` (equality iff `isWt48Edge`, 21 edges). |
| `lem_delete` | `[propext, Classical.choice, Quot.sound]` | Deleting any 10 vertices from `H` leaves a connected component of order `>= 29`. |
| `jmGraph_isHFree` | `[propext, Classical.choice, Quot.sound]` | `J_m = K_{10} ∨ m K_{28}` is `H`-free for all `m : Nat`. |
| `jmGraph_isHSaturated` | `[propext, Classical.choice, Quot.sound]` | `J_m` is `H`-saturated for all `m >= 4`. |
| `jmGraph_twoEdges` | `[propext, Classical.choice, Quot.sound]` | Exact `twoEdges (jmGraph m) = 47 * (10 + 28 * m) - 380`. |
| `tuza_upper_jm` | `[propext, Classical.choice, Quot.sound]` | For all `m >= 4`, there exists an `H`-saturated graph on `n = 10 + 28 * m` vertices with `2 * e(G) = 47 * n - 380`. |
| `saturated_pair_eq` | `[propext, Classical.choice, Quot.sound]` | Equation (3.1): local degree and codegree bounds for every non-edge of an `H`-saturated graph. |
| `twoEdges_decomp` | `[propext, Classical.choice, Quot.sound]` | Equation (3.3): `2 * e(G) = 2 * e(G[W]) + sum_{v in R} (deg_G(v) + b_v)`. |
| `tuza_lower_bound` | `[propext, Classical.choice, Quot.sound]` | For all `n : Nat` and every `H`-saturated graph `G` on `n` vertices, `47 * n <= twoEdges G + 47 * 48` (giving exact `liminf sat(n, H) / n = 47 / 2` together with `tuza_upper_jm`). |
| `exists_inj_list` | `[propext, Classical.choice, Quot.sound]` | Injective map between duplicate-free lists with `src.length <= dst.length`. |
| `exists_inj_list_with_sub` | `[propext, Classical.choice, Quot.sound]` | Injective map respecting a prescribed subset target. |
| `hasCopy_of_sub_embedding` | `[propext, Classical.choice, Quot.sound]` | Equation (2.1): extending an embedding of `H - T` in `G - P` to `H` in `G` when `P` is a 10-element set of universal vertices. |
| `lem_cover_no_touch` | `[propext, Classical.choice, Quot.sound]` | Lemma 2.2: all 3 deletion cases (`j = 0`, `5 <= j <= 27`, `1 <= j <= 4`) proving no two distinct `28`-cliques in `G - P` intersect or share an edge (given 3 isolated `K_{28}` components). |

## Section 3 Foundation & Gap Bound (`TuzaSaturationGap.lean`)

`TuzaSaturationGap.lean` (`4,008L`, `228,642B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` `sorry`, `0` `native_decide`, `5/5` new theorems strictly `[propext, Classical.choice, Quot.sound]`, preserving all `16/16` theorems above) proves the Section 3 type classification, neighborhood clique structure, Type (II) high-degree obstruction, and the main counting step:

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `lem_types_one` | `[propext, Classical.choice, Quot.sound]` | Every tight vertex `v` (`c_v = 47`) is Type (I) (`d = 37, d_G(v) = 37, b_v = 10`) or Type (II) (`d_G(v) = 36, b_v = 11`). |
| `lem_types_exclusive` | `[propext, Classical.choice, Quot.sound]` | Type (I) and Type (II) are mutually exclusive across all tight vertices. |
| `typeI_neighborhood_cliques` | `[propext, Classical.choice, Quot.sound]` | In Type (I), `N_G(v) cap W` induces a `K_{10}` and `N_G(v) cap R` induces a `K_{27}` in `G`. |
| `typeII_high_deg_neighbor` | `[propext, Classical.choice, Quot.sound]` | In Type (II), mapping `s in V u {z}` to `v` produces a neighbor `z in R` with `gDeg G z >= 38`. |
| `tuza_gap_of_good_le_56` | `[propext, Classical.choice, Quot.sound]` | If `G` is `H`-saturated on `n` vertices with `<= 56` good vertices relative to a minimum-degree vertex `u`, then `1364 * n <= 29 * twoEdges G + 65528` (`sat(n, H) / n >= 47/2 + 1/58 - O(1/n)`). |

## Complete Theorem 1.1 Proof (`TuzaSaturationComplete.lean`)

`TuzaSaturationComplete.lean` (`5,029L`, `289,122B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` `sorry`, `0` `native_decide`, `12/12` new Section 10 theorems strictly `[propext, Classical.choice, Quot.sound]`, preserving all `21` theorems above) closes `arXiv:2612.41430` Theorem 1.1 end-to-end:

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `typeII_pair_high_deg_in_R` | `[propext, Classical.choice, Quot.sound]` | Generalization of `typeII_high_deg_neighbor` to any nonedge `(x, y)` in Type (II) with `gCodeg x y = 11`. |
| `lem_II` | `[propext, Classical.choice, Quot.sound]` | Lemma 3.3: if every tight vertex in `R` has Type (II), at most `26` vertices are good. |
| `dvd28_of_partition` | `[propext, Classical.choice, Quot.sound]` | If a duplicate-free list is covered by pairwise equal-or-disjoint `28`-cliques in `G - P`, then `28` divides its length. |
| `lem_I` | `[propext, Classical.choice, Quot.sound]` | Lemma 3.4: if every tight vertex in `R` has Type (I) and more than `56` vertices are good, then `n % 28 = 10`. |
| `tuza_gap_bound` | `[propext, Classical.choice, Quot.sound]` | Every `H`-saturated graph `G` on `n` vertices with `n % 28 != 10` satisfies `1364 * n <= 29 * twoEdges G + 65528`. |
| `tuza_saturation_not_converges` | `[propext, Classical.choice, Quot.sound]` | Direct refutation of convergence of `sat(n, H) / n` to any rational limit `cNum / cDen` (`0 < cDen`) within `eps = 1 / 200`, comparing `n1 = 10 + 28 * m` (`tuza_upper_jm`) against `n2 = 11 + 28 * m` (`tuza_gap_bound`). |

## Honest Scope

`TuzaSaturation.lean`, `TuzaSaturationGap.lean`, and `TuzaSaturationComplete.lean` are standalone zero-import Lean `4.37.1` files preserving the full formalization chain verbatim. Together they formalize `arXiv:2612.41430` Theorem 1.1 end-to-end: exact `liminf_{n -> inf} sat(n, H) / n = 47 / 2`, the gap bound `1364 * n <= 29 * twoEdges G + 65528` for all `n % 28 != 10`, and `tuza_saturation_not_converges` (ruling out convergence to any rational limit `cNum / cDen`, `0 < cDen`, with `eps = 1 / 200`).

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false TuzaSaturation.lean
lean -DautoImplicit=false TuzaSaturationGap.lean
lean -DautoImplicit=false TuzaSaturationComplete.lean
shasum -a 256 -c SHA256SUMS.txt
```

To verify axioms for all 16 headline theorems:

```sh
{ cat TuzaSaturation.lean; printf '
#print axioms TuzaSaturation.h_order
#print axioms TuzaSaturation.nodup_allHVerts
#print axioms TuzaSaturation.h_3_connected
#print axioms TuzaSaturation.lem_weight
#print axioms TuzaSaturation.lem_delete
#print axioms TuzaSaturation.jmGraph_isHFree
#print axioms TuzaSaturation.jmGraph_isHSaturated
#print axioms TuzaSaturation.jmGraph_twoEdges
#print axioms TuzaSaturation.tuza_upper_jm
#print axioms TuzaSaturation.saturated_pair_eq
#print axioms TuzaSaturation.twoEdges_decomp
#print axioms TuzaSaturation.tuza_lower_bound
#print axioms TuzaSaturation.exists_inj_list
#print axioms TuzaSaturation.exists_inj_list_with_sub
#print axioms TuzaSaturation.hasCopy_of_sub_embedding
#print axioms TuzaSaturation.lem_cover_no_touch
'; } | lean -DautoImplicit=false --stdin
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
