module

public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Mathoverflow350445

/-- A strict partition `lam = (lam_0 > ... > lam_{l-1} > 0)` of length `l`. -/
def IsStrictPartition {l : ℕ} (lam : Fin l → ℕ) : Prop :=
  StrictAnti lam ∧ ∀ i : Fin l, 0 < lam i

/-- Membership `(i, j) ∈ S(lam)` in the shifted Young diagram of `lam`:
`i < l` and `i ≤ j < i + lam_i`. -/
def IsShiftedCell {l : ℕ} (lam : Fin l → ℕ) (i j : ℕ) : Prop :=
  ∃ hi : i < l, i ≤ j ∧ j < i + lam ⟨i, hi⟩

/-- Bounded shifted plane partitions `SPP^m(lam)`: arrays `pi : ℕ → ℕ → ℕ` supported on
`S(lam)`, bounded by `m`, and weakly decreasing along rows and columns of `S(lam)`. -/
def ShiftedPlanePartition {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) : Type :=
  { pi : ℕ → ℕ → ℕ //
    (∀ i j : ℕ, ¬ IsShiftedCell lam i j → pi i j = 0) ∧
    (∀ i j : ℕ, IsShiftedCell lam i j → pi i j ≤ m) ∧
    (∀ (i : Fin l) (j₁ j₂ : ℕ),
      i.1 ≤ j₁ → j₁ ≤ j₂ → j₂ < i.1 + lam i → pi i.1 j₂ ≤ pi i.1 j₁) ∧
    (∀ (i₁ i₂ : Fin l) (j : ℕ),
      i₁ ≤ i₂ → i₁.1 ≤ j → j < i₁.1 + lam i₁ → i₂.1 ≤ j → j < i₂.1 + lam i₂ →
        pi i₂.1 j ≤ pi i₁.1 j) }

/-- Membership `(i, j) ∈ D(lam / mu)` in the unshifted skew diagram of `lam / mu`. -/
def IsSkewCell {l : ℕ} (lam mu : Fin l → ℕ) (i j : ℕ) : Prop :=
  ∃ hi : i < l, mu ⟨i, hi⟩ ≤ j ∧ j < lam ⟨i, hi⟩

/-- Bounded skew plane partitions `PP^m(lam / mu)` with entries in `{0, ..., m}`. -/
def SkewPlanePartition {l : ℕ} (lam mu : Fin l → ℕ) (m : ℕ) : Type :=
  { pi : ℕ → ℕ → ℕ //
    (∀ i j : ℕ, ¬ IsSkewCell lam mu i j → pi i j = 0) ∧
    (∀ i j : ℕ, IsSkewCell lam mu i j → pi i j ≤ m) ∧
    (∀ (i : Fin l) (j₁ j₂ : ℕ),
      mu i ≤ j₁ → j₁ ≤ j₂ → j₂ < lam i → pi i.1 j₂ ≤ pi i.1 j₁) ∧
    (∀ (i₁ i₂ : Fin l) (j : ℕ),
      i₁ ≤ i₂ → mu i₁ ≤ j → j < lam i₁ → mu i₂ ≤ j → j < lam i₂ →
        pi i₂.1 j ≤ pi i₁.1 j) }

/-- Bounded ordinary plane partitions `PP^m(lam)` of partition shape `lam`. -/
def PlanePartition {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) : Type :=
  SkewPlanePartition lam (fun _ => 0) m

/-- Generalized integer binomial coefficient `C(n, k)` for `n, k : ℤ`: zero for `k < 0` and
`(∏_{r=0}^{k-1} (n - r)) / k!` for `k ≥ 0`, extending `Nat.choose` to all `n, k : ℤ`. -/
def intBinom (n k : ℤ) : ℤ :=
  if k < 0 then 0
  else (∏ r ∈ Finset.range k.toNat, (n - (r : ℤ))) / (Nat.factorial k.toNat : ℤ)

/-- Generalized binomial polynomial `C(x, k) = (∏_{r=0}^{k-1} (x - r)) / k!` over a field `K`. -/
noncomputable def genBinom {K : Type*} [Field K] (x : K) (k : ℕ) : K :=
  (∏ r ∈ Finset.range k, (x - (r : K))) / (k.factorial : K)

/-- Pfaffian of an even-sized `2n × 2n` matrix over a commutative ring. -/
def pfaffian {R : Type*} [CommRing R] : ∀ {n : ℕ}, Matrix (Fin (2 * n)) (Fin (2 * n)) R → R
  | 0, _ => 1
  | _ + 1, A =>
    ∑ j : Fin _, (-1 : R) ^ j.1 * A 0 j.succ *
      pfaffian (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))

/-- Padding of `lam : Fin l → ℕ` to even length `2 * ((l + 1) / 2)` by appending `0` when `l` is
odd. -/
def padStrict {l : ℕ} (lam : Fin l → ℕ) (i : Fin (2 * ((l + 1) / 2))) : ℕ :=
  if hi : i.1 < l then lam ⟨i.1, hi⟩ else 0

/-- The Hopkins--Lai `2r × 2r` skew-symmetric matrix `H J H^T` for `#SPP^m(lam)`, where
`r = ⌈l / 2⌉` and `H_{i,k} = C(lam_i - 1 + m + i - k, m + i - k)`. -/
def hopkinsLaiMatrix {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) :
    Matrix (Fin (2 * ((l + 1) / 2))) (Fin (2 * ((l + 1) / 2))) ℤ :=
  let r : ℕ := (l + 1) / 2
  let H : Matrix (Fin (2 * r)) (Fin (m + 2 * r)) ℤ := fun i k =>
    intBinom ((padStrict lam i : ℤ) - 1 + (m : ℤ) + (i : ℤ) - (k : ℤ))
      ((m : ℤ) + (i : ℤ) - (k : ℤ))
  let J : Matrix (Fin (m + 2 * r)) (Fin (m + 2 * r)) ℤ := fun k₁ k₂ =>
    if k₁ < k₂ then 1 else if k₂ < k₁ then -1 else 0
  H * J * H.transpose

/-- Prepending two leading parts `(a, b)` to a strict tail `tau : Fin t → ℕ`. -/
def prependTwo {t : ℕ} (a b : ℕ) (tau : Fin t → ℕ) : Fin (t + 2) → ℕ :=
  Fin.cases a (Fin.cases b tau)

/-- Lower-Hessenberg entry `C(x + k, k) - C(x + k - 2, k - 2)` of the uniform `m = 1`
determinantal formula for `#SPP^1(lam)`. -/
def hessenbergOneEntry (k : ℤ) (x : ℕ) : ℤ :=
  intBinom ((x : ℤ) + k) k - intBinom ((x : ℤ) + k - 2) (k - 2)

/-- Upper index of the explicit `(m + 3) × (m + 3)` pure `Nat.choose` matrix for `#SPP^m(a, b)`. -/
def borderedChooseUpper (m a b : ℕ) (i j : Fin (m + 3)) : ℕ :=
  let r : ℕ := if i.1 = 0 then 1 else if i.1 = 1 then 0 else i.1
  if r = 0 then if 1 ≤ j.1 ∧ j.1 ≤ m + 1 then a + (j.1 - 1) else 0
  else if j.1 = 0 then b + (r - 1) else 0

/-- Lower index of the explicit `(m + 3) × (m + 3)` pure `Nat.choose` matrix for `#SPP^m(a, b)`. -/
def borderedChooseLower (m : ℕ) (i j : Fin (m + 3)) : ℕ :=
  let r : ℕ := if i.1 = 0 then 1 else if i.1 = 1 then 0 else i.1
  if r = 0 then if 1 ≤ j.1 ∧ j.1 ≤ m + 1 then j.1 - 1 else 1
  else if j.1 = 0 then r - 1 else if r ≤ j.1 ∧ 2 ∣ (j.1 - r) then 0 else 1

/-- **Kreweras's determinantal formula**: for partitions `mu ≤ lam` of length `l`,
`#PP^m(lam / mu) = det(C(lam_i - mu_j + m, i - j + m))`. -/
theorem kreweras_det {l : ℕ} (lam mu : Fin l → ℕ) (m : ℕ)
    (hlam : Antitone lam) (hmu : Antitone mu) (hle : ∀ i : Fin l, mu i ≤ lam i) :
    (Nat.card (SkewPlanePartition lam mu m) : ℤ) =
      Matrix.det fun i j : Fin l =>
        if (i : ℤ) - (j : ℤ) + (m : ℤ) < 0 ∨ (lam i : ℤ) - (mu j : ℤ) < (i : ℤ) - (j : ℤ)
        then 0
        else ((lam i + m - mu j).choose ((i : ℤ) - (j : ℤ) + (m : ℤ)).toNat : ℤ) := by
  sorry

/-- **MacMahon's determinantal formula**: for every partition `lam` of length `l`,
`#PP^m(lam) = det(C(lam_i + m, i - j + m))`. -/
theorem macmahon_det {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) (hlam : Antitone lam) :
    (Nat.card (PlanePartition lam m) : ℤ) =
      Matrix.det fun i j : Fin l =>
        intBinom ((lam i : ℤ) + (m : ℤ)) ((i : ℤ) - (j : ℤ) + (m : ℤ)) := by
  sorry

/-- **Stembridge--Hopkins--Lai Pfaffian formula**: for every strict partition `lam` of length `l`
and every `m : ℕ`, `#SPP^m(lam) = Pf(hopkinsLaiMatrix lam m)`. -/
theorem stembridge_hopkins_lai_pfaffian {l : ℕ} (lam : Fin l → ℕ) (m : ℕ)
    (hlam : IsStrictPartition lam) :
    (Nat.card (ShiftedPlanePartition lam m) : ℤ) = pfaffian (hopkinsLaiMatrix lam m) := by
  sorry

/-- **Explicit two-row formula**: for `a > b ≥ 1` and `m : ℕ`,
`#SPP^m(a, b) = ∑_{s=0}^m C(a+s, s) C(b+s, s) - ∑_{s=0}^{m-1} C(a+s, s) C(b+s+2, s+2)`. -/
theorem spp_two_row_formula (m a b : ℕ) (hab : b < a) (hb : 0 < b) :
    (Nat.card (ShiftedPlanePartition ![a, b] m) : ℤ) =
      (∑ s ∈ Finset.range (m + 1), ((a + s).choose s : ℤ) * ((b + s).choose s : ℤ)) -
      (∑ s ∈ Finset.range m, ((a + s).choose s : ℤ) * ((b + s + 2).choose (s + 2) : ℤ)) := by
  sorry

/-- **Exact universal `(lam_0, lam_1)`-separation rank**: for every `m : ℕ` and fixed strict tail
`tau : Fin t → ℕ`, the counting function `(a, b) ↦ #SPP^m(a, b, tau)` on `a > b > tau_0` has exact
separation rank `m + 1` over `ℂ`. -/
theorem spp_separation_rank_exact {t : ℕ} (m : ℕ) (tau : Fin t → ℕ)
    (htau : IsStrictPartition tau) :
    (∃ (f g : Fin (m + 1) → ℕ → ℂ),
      ∀ a b : ℕ, b < a → 0 < b → (∀ i : Fin t, tau i < b) →
        (Nat.card (ShiftedPlanePartition (prependTwo a b tau) m) : ℂ) =
          ∑ r : Fin (m + 1), f r a * g r b) ∧
    (∀ k : ℕ, k < m + 1 →
      ¬ ∃ (f g : Fin k → ℕ → ℂ),
        ∀ a b : ℕ, b < a → 0 < b → (∀ i : Fin t, tau i < b) →
          (Nat.card (ShiftedPlanePartition (prependTwo a b tau) m) : ℂ) =
            ∑ r : Fin k, f r a * g r b) := by
  sorry

/-- **Uniform `m = 1` lower-Hessenberg determinant**: for every strict partition `lam` of length
`l`, `#SPP^1(lam) = det(C(lam_i + i - j + 1, i - j + 1) - C(lam_i + i - j - 1, i - j - 1))`. -/
theorem spp_height_one_hessenberg_det {l : ℕ} (lam : Fin l → ℕ) (hlam : IsStrictPartition lam) :
    (Nat.card (ShiftedPlanePartition lam 1) : ℤ) =
      Matrix.det fun i j : Fin l => hessenbergOneEntry ((i : ℤ) - (j : ℤ) + 1) (lam i) := by
  sorry

/-- **Theorem A (Exact row-separated classification)**: for all `l ≥ 1` and `m ≥ 0`, arbitrary
functions `M_{i,j} : ℕ → ℂ` satisfy `#SPP^m(lam) = det(M_{i,j}(lam_i))` for all strict partitions
`lam` of length `l` if and only if `l = 1` or `m ≤ 1`. -/
theorem row_separated_det_iff (l m : ℕ) (hl : 1 ≤ l) :
    (∃ M : Fin l → Fin l → ℕ → ℂ,
      ∀ lam : Fin l → ℕ, IsStrictPartition lam →
        (Nat.card (ShiftedPlanePartition lam m) : ℂ) =
          Matrix.det fun i j : Fin l => M i j (lam i)) ↔
    (l = 1 ∨ m ≤ 1) := by
  sorry

/-- **Height-one `2 × 2` single-binomial formulas**: for all `a > b ≥ 1`, `#SPP^1(a, b)` admits
both a pure unweighted `Nat.choose` `2 × 2` determinant and a unit-slope Kreweras-style `2 × 2`
determinant. -/
theorem spp_height_one_two_row_dets (a b : ℕ) (hab : b < a) (hb : 0 < b) :
    (Nat.card (ShiftedPlanePartition ![a, b] 1) : ℤ) =
      (!![((2 * a - b + 2).choose 2 : ℤ), ((a - b + 1).choose 1 : ℤ);
          ((2 * a - b).choose 1 : ℤ), ((0 : ℕ).choose 0 : ℤ)]).det ∧
    (Nat.card (ShiftedPlanePartition ![a, b] 1) : ℤ) =
      (!![intBinom (b : ℤ) 2, intBinom ((b : ℤ) + 1) 1;
          intBinom ((b : ℤ) - (a : ℤ) - 1) 1, intBinom 0 0]).det := by
  sorry

/-- **Unit-slope row-separated dichotomy**: an unweighted unit-slope row-separated `2 × 2`
single-binomial determinant `det(C(lam_i + γ_{i,j}, k_{i,j}))` exists over `ℝ` iff `m = 0`. -/
theorem unit_slope_row_separated_two_row_iff (m : ℕ) :
    (∃ (γ : Fin 2 → Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℕ),
      ∀ a b : ℕ, b < a → 0 < b →
        (Nat.card (ShiftedPlanePartition ![a, b] m) : ℝ) =
          Matrix.det fun i j : Fin 2 => genBinom ((![a, b] i : ℝ) + γ i j) (k i j)) ↔
    m = 0 := by
  sorry

/-- **Governing cubic of `m = 2`**: `4 X^3 - 117 X^2 + 783 X - 1458` is irreducible over `ℚ`,
satisfies `4 p^3 - 117 p^2 + 783 p - 1458 ≤ -243` for all `p ≤ 9 / 4`, and has three distinct real
roots in `(33 / 10, 34 / 10)`, `(5, 6)`, and `(20, 21)`. -/
theorem governing_cubic_irreducible_and_roots :
    Irreducible (Polynomial.C (4 : ℚ) * Polynomial.X ^ 3 - Polynomial.C 117 * Polynomial.X ^ 2 +
      Polynomial.C 783 * Polynomial.X - Polynomial.C 1458) ∧
    (∀ p : ℝ, p ≤ 9 / 4 → 4 * p ^ 3 - 117 * p ^ 2 + 783 * p - 1458 ≤ -243) ∧
    (∃ p₁ p₂ p₃ : ℝ,
      (33 / 10 < p₁ ∧ p₁ < 34 / 10) ∧ (5 < p₂ ∧ p₂ < 6) ∧ (20 < p₃ ∧ p₃ < 21) ∧
      (∀ p ∈ ({p₁, p₂, p₃} : Finset ℝ), 4 * p ^ 3 - 117 * p ^ 2 + 783 * p - 1458 = 0)) := by
  sorry

/-- **Complete complex uniqueness of the `m = 2` slope parameters**: every complex `2 × 2`
polynomial ridge-function determinant for `#SPP^2(a, b)` has two normalized direction slopes
`r₁, r₂ ∈ ℂ` satisfying `r₁ + r₂ = -3` and `4 (r₁ r₂)^3 - 117 (r₁ r₂)^2 + 783 (r₁ r₂) - 1458 = 0`
(which are real whenever all entry directions are real). -/
theorem spp_two_complex_ridge_cubic_classification
    (f : Fin 2 → Fin 2 → Polynomial ℂ) (α β : Fin 2 → Fin 2 → ℂ)
    (hdet : ∀ a b : ℕ, b < a → 0 < b →
      (Nat.card (ShiftedPlanePartition ![a, b] 2) : ℂ) =
        Matrix.det fun i j : Fin 2 => (f i j).eval (α i j * (a : ℂ) + β i j * (b : ℂ))) :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = -3 ∧
      4 * (r₁ * r₂) ^ 3 - 117 * (r₁ * r₂) ^ 2 + 783 * (r₁ * r₂) - 1458 = 0 ∧
      ((∀ i j, (α i j).im = 0 ∧ (β i j).im = 0) → r₁.im = 0 ∧ r₂.im = 0) := by
  sorry

/-- **Theorem B (Exact complex `2 × 2` ridge and single-binomial classification)**: over `ℂ`,
`#SPP^m(a, b)` admits a `2 × 2` polynomial ridge-function determinant — and equivalently a
complex-weighted `2 × 2` single-binomial determinant `det(c_{i,j} C(α_{i,j} a + β_{i,j} b + γ_{i,j},
k_{i,j}))` — if and only if `m ≤ 2`. -/
theorem spp_two_row_complex_ridge_and_binom_iff (m : ℕ) :
    ((∃ (f : Fin 2 → Fin 2 → Polynomial ℂ) (α β : Fin 2 → Fin 2 → ℂ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 => (f i j).eval (α i j * (a : ℂ) + β i j * (b : ℂ))) ↔
      m ≤ 2) ∧
    ((∃ (c α β γ : Fin 2 → Fin 2 → ℂ) (k : Fin 2 → Fin 2 → ℕ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 =>
              c i j * genBinom (α i j * (a : ℂ) + β i j * (b : ℂ) + γ i j) (k i j)) ↔
      m ≤ 2) := by
  sorry

/-- **Theorem C (Exact real-direction `2 × 2` ridge and single-binomial classification)**: with
real linear-form slopes (even allowing complex polynomial coefficients and complex weights/shifts),
`#SPP^m(a, b)` admits a `2 × 2` ridge or single-binomial determinant if and only if `m ≤ 1`. -/
theorem spp_two_row_real_ridge_and_binom_iff (m : ℕ) :
    ((∃ (f : Fin 2 → Fin 2 → Polynomial ℂ) (α β : Fin 2 → Fin 2 → ℝ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 =>
              (f i j).eval ((α i j : ℂ) * (a : ℂ) + (β i j : ℂ) * (b : ℂ))) ↔
      m ≤ 1) ∧
    ((∃ (c γ : Fin 2 → Fin 2 → ℂ) (α β : Fin 2 → Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℕ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 =>
              c i j * genBinom ((α i j : ℂ) * (a : ℂ) + (β i j : ℂ) * (b : ℂ) + γ i j)
                (k i j)) ↔
      m ≤ 1) := by
  sorry

/-- **Theorem D (Exact variable-lower-index `ℤ`-affine `2 × 2` single-binomial classification)**:
allowing arbitrary complex weights `c_{i,j} ∈ ℂ` and arbitrary integer-affine upper AND lower
indices `U_{i,j}(a, b), V_{i,j}(a, b)`, a `2 × 2` formula
`#SPP^m(a, b) = det(c_{i,j} C(U_{i,j}(a, b), V_{i,j}(a, b)))` exists if and only if `m ≤ 1`. -/
theorem spp_two_row_affine_int_binom_iff (m : ℕ) :
    (∃ (c : Fin 2 → Fin 2 → ℂ) (ua ub u0 va vb v0 : Fin 2 → Fin 2 → ℤ),
      ∀ a b : ℕ, b < a → 0 < b →
        (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
          Matrix.det fun i j : Fin 2 =>
            c i j * (intBinom (ua i j * (a : ℤ) + ub i j * (b : ℤ) + u0 i j)
              (va i j * (a : ℤ) + vb i j * (b : ℤ) + v0 i j) : ℂ)) ↔
    m ≤ 1 := by
  sorry

/-- **Negative resolution of MathOverflow 350445**: there is no universal single-binomial `l × l`
determinantal formula `#SPP^m(lam) = det(c_{i,j} C(U_{i,j}(lam), V_{i,j}(lam)))` with rational (or
even complex) weights and integer-affine upper and lower indices in `lam_0, ..., lam_{l-1}`
valid for all `l, m : ℕ` (already failing for `l = 2` and every `m ≥ 2`). -/
theorem mathoverflow_350445_disproof :
    ¬ ∀ l m : ℕ, 1 ≤ l → 1 ≤ m →
      ∃ (c : Fin l → Fin l → ℚ)
        (u v : Fin l → Fin l → Fin l → ℤ)
        (u₀ v₀ : Fin l → Fin l → ℤ),
        ∀ lam : Fin l → ℕ, IsStrictPartition lam →
          (Nat.card (ShiftedPlanePartition lam m) : ℚ) =
            Matrix.det fun i j : Fin l =>
              c i j * (intBinom ((∑ r : Fin l, u i j r * (lam r : ℤ)) + u₀ i j)
                ((∑ r : Fin l, v i j r * (lam r : ℤ)) + v₀ i j) : ℚ) := by
  sorry

/-- **Theorem E (Bordered `(m + 3) × (m + 3)` pure `Nat.choose` determinant)**: for every `m : ℕ`
and `a > b ≥ 1`, `#SPP^m(a, b)` is the determinant of an explicit `(m + 3) × (m + 3)` matrix of
unweighted nonnegative binomial coefficients `Nat.choose`. -/
theorem spp_two_row_bordered_choose_det (m a b : ℕ) (hab : b < a) (hb : 0 < b) :
    (Nat.card (ShiftedPlanePartition ![a, b] m) : ℤ) =
      Matrix.det fun i j : Fin (m + 3) =>
        (((borderedChooseUpper m a b i j).choose (borderedChooseLower m i j) : ℕ) : ℤ) := by
  sorry

/-- **Sharp bordered dimension lower bound**: any `(K + 1) × (K + 1)` single-row/single-column
bordered representation `#SPP^m(a, b) = det [[0, u(a)^T], [v(b), C]]` over `ℂ` requires
`K ≥ m + 1` (matrix size `≥ m + 2`). -/
theorem spp_two_row_bordered_size_lower_bound (m K : ℕ)
    (u v : Fin K → ℕ → ℂ) (C : Matrix (Fin K) (Fin K) ℂ)
    (hdet : ∀ a b : ℕ, b < a → 0 < b →
      (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
        Matrix.det (Fin.cases (Fin.cases 0 fun j => u j a)
          fun i => Fin.cases (v i b) fun j => C i j)) :
    m + 1 ≤ K := by
  sorry

/-- **Theorem F (Universal pairwise ridge-function Pfaffian obstruction)**: for every `l ≥ 2` and
every `m : ℕ` with `6 * ((l + 1) / 2) ≤ m + 5` (i.e., `m ≥ 6 ⌈l / 2⌉ - 5`, including every `m ≥ 1`
when `l = 2`), no `2 ⌈l / 2⌉ × 2 ⌈l / 2⌉` skew-symmetric matrix of pairwise complex polynomial
ridge functions `f_{i,j}(α_{i,j} lam_i + β_{i,j} lam_j)` has Pfaffian equal to `#SPP^m(lam)`. -/
theorem no_pairwise_ridge_pfaffian {l m : ℕ} (hl : 2 ≤ l) (hm : 6 * ((l + 1) / 2) ≤ m + 5) :
    ¬ ∃ (f : Fin (2 * ((l + 1) / 2)) → Fin (2 * ((l + 1) / 2)) → Polynomial ℂ)
        (α β : Fin (2 * ((l + 1) / 2)) → Fin (2 * ((l + 1) / 2)) → ℂ),
        ∀ lam : Fin l → ℕ, IsStrictPartition lam →
          (Nat.card (ShiftedPlanePartition lam m) : ℂ) =
            pfaffian fun i j : Fin (2 * ((l + 1) / 2)) =>
              if i < j then
                (f i j).eval (α i j * (padStrict lam i : ℂ) + β i j * (padStrict lam j : ℂ))
              else if j < i then
                -(f j i).eval (α j i * (padStrict lam j : ℂ) + β j i * (padStrict lam i : ℂ))
              else 0 := by
  sorry

end Mathoverflow350445

end
