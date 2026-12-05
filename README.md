# mathoverflow-350445

Lean 4 formalization and accompanying paper resolving MathOverflow question 350445 (*Determinantal formula for plane partitions of shifted shape*, posed by Sam Hopkins on January 14, 2020: https://mathoverflow.net/questions/350445).

## Summary

For a strict partition `lam = (lam_0 > ... > lam_{l-1} > 0)` of length `l` and `m : Nat`, `ShiftedPlanePartition lam m` denotes the type of bounded shifted plane partitions `SPP^m(lam)` supported on the shifted Young diagram `S(lam) = {(i, j) | i < l, i <= j < i + lam_i}` with weakly decreasing rows and columns and entries in `{0, ..., m}`.

Formalized results in `Mathoverflow350445.lean` (15 public definitions and 18 exported theorems):

- **Classical determinants, Pfaffian enumeration, and row-separated classification**: `kreweras_det`, `macmahon_det`, `stembridge_hopkins_lai_pfaffian`, and `spp_two_row_formula` prove the Kreweras, MacMahon, Stembridge-Hopkins-Lai Pfaffian, and two-row summation formulas; `spp_separation_rank_exact`, `spp_height_one_hessenberg_det`, `row_separated_det_iff`, `spp_height_one_two_row_dets`, and `unit_slope_row_separated_two_row_iff` prove exact `(lam_0, lam_1)`-separation rank `m + 1`, the uniform `m = 1` lower-Hessenberg binomial-difference determinant, the exact existence criterion `l = 1 or m <= 1` for arbitrary row-separated `l x l` determinants over `C`, two coupled `2 x 2` single-binomial determinants at `m = 1`, and the `m = 0` threshold for unweighted unit-slope row-separated `2 x 2` binomial determinants over `R`.
- **Complex versus real `2 x 2` ridge and single-binomial thresholds and governing cubic**: `governing_cubic_irreducible_and_roots`, `spp_two_complex_ridge_cubic_classification`, `spp_two_row_complex_ridge_and_binom_iff`, and `spp_two_row_real_ridge_and_binom_iff` establish the complex threshold `m <= 2` (via a projective Mason-Stothers bound for `m >= 3` and an explicit degree-`6` complex single-binomial realization at `m = 2` governed by the `Q`-irreducible cubic `4 X^3 - 117 X^2 + 783 X - 1458`) and the real-slope threshold `m <= 1`.
- **Variable-lower-index `Z`-affine disproof, bordered determinants, and ridge-Pfaffian obstruction**: `spp_two_row_affine_int_binom_iff` and `mathoverflow_350445_disproof` prove the `m <= 1` threshold for complex-weighted `2 x 2` single-binomial determinants with integer-affine upper and lower indices and refute universal `l x l` rational-weighted `Z`-affine single-binomial determinants (failing at `l = 2` for every `m >= 2`); `spp_two_row_bordered_choose_det`, `spp_two_row_bordered_size_lower_bound`, and `no_pairwise_ridge_pfaffian` establish an explicit `(m + 3) x (m + 3)` unweighted `Nat.choose` determinant for `#SPP^m(a, b)`, the bordered size lower bound `m + 2`, and nonexistence of pairwise complex polynomial ridge Pfaffians whenever `m >= 6 * ((l + 1) / 2) - 5`.

All 18 exported theorems compile with zero `sorry` declarations and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Mathoverflow350445.lean` -- self-contained Lean 4 formalization and proofs.
- `Challenge.lean`, `Solution.lean`, and `comparator.json` -- standalone challenge and solution modules for kernel comparison.
- `paper/mathoverflow_350445.tex` and `paper/mathoverflow_350445.pdf` -- accompanying mathematical paper.
- `formalization.yaml` -- structured project and alignment metadata.

## Build and Verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Submission

Palomar registry submission form: https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
