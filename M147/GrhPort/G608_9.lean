module

public import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
public import GrhPort.G598_10
public import GrhPort.G213_6
public import Lib.DiscreteSeries.FlenstedJensen.Defs
public import Lib.Adelic.Witt.WittTheorem
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import GrhPort.G482_10
public import Lib.Weil.Periods.Grading
public import New.Spanning.Bessel.Basic
public import GrhPort.G523_3
public import GrhPort.G404_7

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Appendix.DiscreteSeries.Localization
section GrhPort0

/-!
# Localizing products of discrete series coefficients near the compact subgroups

This file treats a group `S` with a map `j : S →* U(ε) × U(η)` that satisfies
`New.DiscreteSeries.IsLaplaceDatum`. It proves facts about `New.HCParam.laplaceIntegrand`, the
product of the first discrete series coefficient, the conjugate of the second and `exp (-φ)`. It
shows that a coefficient with a large gap decays away from the maximal compact subgroup. It also
shows that, if `1 ≤ B` and both noncompact parts at `s` are small, the integrand takes the same
value at some `t` for which both components of `j t` are near `1`.

## Main definitions and results

* `New.DiscreteSeries.noncompactPart ε g`: the noncompact part `g - blockDiagPart ε g` of a
  matrix `g`.
* A coefficient with a large gap is small where the noncompact part of its argument is large
  (`New.DiscreteSeries.norm_dsCoeff_pow_four_le`).
* If `1 ≤ B` and both noncompact parts at `s` are small, then `laplaceIntegrand` takes the same
  value at some `t` for which both components of `j t` are near `1`
  (`New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le`).

Notions from other files:
* `New.USign ε`: the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of the signs `ε`.
* `New.blockDiagPart ε g`: the compact part of `g`, which keeps the entries `g i j` with
  `ε i = ε j`.
* `New.HCParam.lowestKType l`, `New.HCParam.dsCoeff l`: the highest weight of the lowest `K`-type
  of the parameter `l`, and the matrix coefficient of that `K`-type.
* `New.DiscreteSeries.IsLaplaceDatum`: the properties of `j` and `φ` that Laplace's method uses.
* `New.HCParam.laplaceIntegrand`: the function to which Laplace's method applies.

## Relation to the literature

This file uses the discrete series coefficient that is known as Flensted-Jensen's function, the
coefficient of the lowest `K`-type of a discrete series
(defined in `Lib.DiscreteSeries.FlenstedJensen.Defs`).
-/

noncomputable section

section Localization

open Finset Matrix Complex ComplexConjugate Set ComplexOrder Int New.HCParam

namespace New.DiscreteSeries

open Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} {l : HCParam ε} {η : m → ℤˣ} {k : HCParam η}
  {j : S →* USign ε × USign η} {τ : X → m} {B : ℝ} {M : ℕ}

/-! ### The relation `g ε gᴴ = ε` row by row -/

variable (ε) in
/-- The noncompact part `A - blockDiagPart ε A` of a matrix `A` for the signs `ε`: it keeps the
entries `A i j` with `ε i ≠ ε j` and puts zero elsewhere. -/
def noncompactPart (A : Matrix n n ℂ) : Matrix n n ℂ := A - blockDiagPart ε A

/-- Let `ε : n → ℤˣ` be a vector of signs and let `g` be in `U(ε) = USign ε`, the unitary group of
the diagonal matrix of `ε`. The entry `(i, i)` of the relation `g ε gᴴ = ε` reads
`2 re (x i i) = 2 ∑ j, ‖y i j‖² - ∑ j, ‖x i j‖²`, where `x = g - 1` and `y = noncompactPart ε g`
keeps the entries `g i j` with `ε i ≠ ε j` and is zero elsewhere. -/
lemma two_mul_re_sub_one_apply (g : USign ε) (i : n) :
    2 * (((g : Matrix n n ℂ) - 1) i i).re =
      2 * ∑ j : n, ‖noncompactPart ε g i j‖ ^ 2 - ∑ j : n, ‖((g : Matrix n n ℂ) - 1) i j‖ ^ 2 := by
  have h_form : (g : Matrix n n ℂ) * (signMatrix ε * (g : Matrix n n ℂ)ᴴ * signMatrix ε) = 1 := by
    rw [← U.inv_coe_eq_mul_conjTranspose_mul, mul_nonsing_inv _ g.1.det_ne_zero.isUnit]
  generalize (g : Matrix n n ℂ) = A at h_form ⊢
  have h_signed : ∑ j : n, (‖A i j‖ ^ 2 - 2 * ‖noncompactPart ε A i j‖ ^ 2) = 1 := by
    have h_entry : (A * (signMatrix ε * Aᴴ * signMatrix ε)) i i = 1 := by simp [h_form]
    rw [← ofReal_inj, ofReal_one, ← h_entry, Matrix.mul_apply, ofReal_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases units_eq_one_or (ε i) with hi | hi <;> rcases units_eq_one_or (ε j) with hj | hj <;>
      simp [signMatrix, noncompactPart, blockDiagPart, hi, hj, mul_conj', two_mul]
  have h_shift (j : n) :
      ‖(A - 1) i j‖ ^ 2 = ‖A i j‖ ^ 2 + if i = j then 1 - 2 * (A i i).re else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp [Complex.sq_norm, normSq_apply]
      ring
    · simp [hij]
  simp only [sum_sub_distrib, ← mul_sum] at h_signed
  rw [sum_congr rfl fun j _ ↦ h_shift j]
  simp [sum_add_distrib]
  linarith

/-- Let `g` be in `U(ε) = USign ε`, the unitary group of the diagonal matrix of the signs
`ε : n → ℤˣ`. Let `v`, `w` be integer vectors with `a (v i)² ≤ w i` for all `i` and `w i ≤ C` at
each index whose sign differs from that of some other index. Then, in Frobenius norms,
`a ‖v (g - 1)‖² + 2 re tr (w (g - 1)) ≤ 2 C ‖y‖²`. Here `v` and `w` act as the diagonal matrices
`intDiagonal v` and `intDiagonal w`, and `y = noncompactPart ε g` keeps the entries `g i j` with
`ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_sq_add_re_trace_le (g : USign ε) (a C : ℝ) (v w : n → ℤ)
    (h_lower : ∀ i : n, a * v i ^ 2 ≤ w i) (h_upper : ∀ i j : n, ε i ≠ ε j → w i ≤ C) :
    a * ‖intDiagonal v * ((g : Matrix n n ℂ) - 1)‖ ^ 2 +
        2 * (intDiagonal w * ((g : Matrix n n ℂ) - 1)).trace.re ≤
      2 * C * ‖noncompactPart ε g‖ ^ 2 := by
  -- Multiply the relation `two_mul_re_sub_one_apply` in the row `i` by `w i` and sum over `i`.
  set x : Matrix n n ℂ := (g : Matrix n n ℂ) - 1
  set y : Matrix n n ℂ := noncompactPart ε g with hy
  have h_row (i : n) : 2 * (x i i).re = 2 * ∑ j : n, ‖y i j‖ ^ 2 - ∑ j : n, ‖x i j‖ ^ 2 :=
    two_mul_re_sub_one_apply g i
  have h_trace : 2 * (intDiagonal w * x).trace.re =
      ∑ i : n, w i * (2 * ∑ j : n, ‖y i j‖ ^ 2 - ∑ j : n, ‖x i j‖ ^ 2) := by
    simp only [← h_row]
    simp [trace, re_sum, mul_sum, mul_left_comm]
  have h_norm : ‖intDiagonal v * x‖ ^ 2 = ∑ i : n, v i ^ 2 * ∑ j : n, ‖x i j‖ ^ 2 := by
    simp [frobenius_norm_sq_eq_sum, diagonal_mul, mul_pow, sq_abs, mul_sum]
  have h_noncompact (i : n) : w i * ∑ j : n, ‖y i j‖ ^ 2 ≤ C * ∑ j : n, ‖y i j‖ ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne (ε i) (ε j) with hij | hij
    · simp [hy, noncompactPart, blockDiagPart, hij]
    · exact mul_le_mul_of_nonneg_right (h_upper i j hij) (sq_nonneg _)
  rw [h_trace, h_norm, frobenius_norm_sq_eq_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h_weight : a * v i ^ 2 * ∑ j : n, ‖x i j‖ ^ 2 ≤ w i * ∑ j : n, ‖x i j‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (h_lower i) (by positivity)
  linarith [h_noncompact i]

/-- Let `g` be in `U(ε) = USign ε`, the unitary group of the diagonal matrix of the signs
`ε : n → ℤˣ`. Then `‖g - 1‖² = 2 ‖y‖² - 2 re tr (g - 1)` in Frobenius norms, where
`y = noncompactPart ε g` keeps the entries `g i j` with `ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_sub_one_sq (g : USign ε) :
    ‖(g : Matrix n n ℂ) - 1‖ ^ 2 =
      2 * ‖noncompactPart ε g‖ ^ 2 - 2 * ((g : Matrix n n ℂ) - 1).trace.re := by
  set x : Matrix n n ℂ := (g : Matrix n n ℂ) - 1
  set y : Matrix n n ℂ := noncompactPart ε g
  have h_row (i : n) : ∑ j : n, ‖x i j‖ ^ 2 = 2 * ∑ j : n, ‖y i j‖ ^ 2 - 2 * (x i i).re := by
    linarith [two_mul_re_sub_one_apply g i]
  calc ‖x‖ ^ 2 = ∑ i : n, ∑ j : n, ‖x i j‖ ^ 2 := frobenius_norm_sq_eq_sum
    _ = ∑ i : n, (2 * ∑ j : n, ‖y i j‖ ^ 2 - 2 * (x i i).re) := sum_congr rfl fun i _ ↦ h_row i
    _ = 2 * ‖y‖ ^ 2 - 2 * x.trace.re := by
      simp [frobenius_norm_sq_eq_sum, trace, re_sum, mul_sum, sum_sub_distrib]

omit [Fintype n] in
lemma conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by simp [signMatrix]

lemma norm_signMatrix_mul (A : Matrix n n ℂ) : ‖signMatrix ε * A‖ = ‖A‖ :=
  frobenius_norm_mul_of_unitary (by rw [conjTranspose_signMatrix, signMatrix_mul_self]) A

lemma norm_signMatrix_mul_conjTranspose_mul_signMatrix (A : Matrix n n ℂ) :
    ‖signMatrix ε * Aᴴ * signMatrix ε‖ = ‖A‖ := by
  rw [mul_assoc, norm_signMatrix_mul, ← conjTranspose_signMatrix (ε := ε), ← conjTranspose_mul,
    frobenius_norm_conjTranspose, norm_signMatrix_mul]

/-- For `g` in `U(ε)`, the noncompact parts of `g⁻¹` and of `g` have the same Frobenius norm. -/
lemma norm_noncompactPart_inv (g : USign ε) :
    ‖noncompactPart ε (g⁻¹ : USign ε)‖ = ‖noncompactPart ε g‖ := by
  have h_inv : noncompactPart ε (g⁻¹ : USign ε) =
      signMatrix ε * (noncompactPart ε g)ᴴ * signMatrix ε := by
    rw [U.coe_inv (signMatrix_mul_self ε) g]
    ext i j
    by_cases hij : ε i = ε j <;> simp [signMatrix, noncompactPart, blockDiagPart, hij, Ne.symm]
  rw [h_inv, norm_signMatrix_mul_conjTranspose_mul_signMatrix]

/-! ### The block on `X` -/

/-- A positive semidefinite matrix `z` is at least as close to `1` as `z²`, in Frobenius norm. -/
lemma norm_sub_one_le_norm_mul_self_sub_one {z : Matrix X X ℂ} (hz : z.PosSemidef) :
    ‖z - 1‖ ≤ ‖z * z - 1‖ := by
  -- As `z² - 1 = (z + 1) (z - 1)` and `(z + 1)² - 1 = z² + 2 z ≥ 0`, the difference of the squares
  -- is the trace of a positive semidefinite matrix.
  have h_pos : ((z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1)).PosSemidef :=
    ((posSemidef_conjTranspose_mul_self z).add (hz.add hz)).conjTranspose_mul_mul_same _
  have h_diff : (z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1) =
      (z * z - 1)ᴴ * (z * z - 1) - (z - 1)ᴴ * (z - 1) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hz.isHermitian.eq]
    noncomm_ring
  have h_trace : (0 : ℂ) ≤ (‖z * z - 1‖ ^ 2 : ℝ) - (‖z - 1‖ ^ 2 : ℝ) := by
    rw [← trace_star_mul_self_eq_norm_sq, ← trace_star_mul_self_eq_norm_sq, ← trace_sub, ← h_diff]
    exact h_pos.trace_nonneg
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (real_le_real.1 (sub_nonneg.1 h_trace))

/-- The indicator function of the coordinates off `X`: under `e : X ⊕ Fin M ≃ n` it is `0` on the
image of `X` and `1` on the image of `Fin M`. -/
def offBlockIndicator (e : X ⊕ Fin M ≃ n) (i : n) : ℤ := (e.symm i).elim 0 1

/-- The block of a matrix with rows and columns in `X`, seen in `n` through `e : X ⊕ Fin M ≃ n`. -/
abbrev onBlock (e : X ⊕ Fin M ≃ n) (A : Matrix n n ℂ) : Matrix X X ℂ :=
  A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)

lemma norm_onBlock_le (e : X ⊕ Fin M ≃ n) (A : Matrix n n ℂ) : ‖onBlock e A‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [frobenius_norm_sq_eq_sum, ← e.sum_comp, sum_add_distrib, add_assoc]
  positivity

/-- The square of the Frobenius norm of `A` is at most the sum of those of its rows off `X`, its
columns off `X` and its block `onBlock e A` on `X`, with `X` seen in `n` through `e`. Multiplication
by `intDiagonal (offBlockIndicator e)` on the left (right) keeps the rows (columns) off `X`. -/
lemma norm_sq_le_rows_add_columns_add_block (e : X ⊕ Fin M ≃ n) (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤
      ‖intDiagonal (offBlockIndicator e) * A‖ ^ 2 + ‖A * intDiagonal (offBlockIndicator e)‖ ^ 2 +
        ‖onBlock e A‖ ^ 2 := by
  -- Only the entries in both a row and a column off `X` are counted twice on the right.
  have h_count :
      ‖intDiagonal (offBlockIndicator e) * A‖ ^ 2 + ‖A * intDiagonal (offBlockIndicator e)‖ ^ 2 +
          ‖onBlock e A‖ ^ 2 =
        ‖A‖ ^ 2 + ∑ a : Fin M, ∑ b : Fin M, ‖A (e (.inr a)) (e (.inr b))‖ ^ 2 := by
    simp [frobenius_norm_sq_eq_sum, ← e.sum_comp, offBlockIndicator, sum_add_distrib]
    ring
  rw [h_count, le_add_iff_nonneg_right]
  positivity

/-- Let `g` be in `U(ε)`, the signs being `+1` on `X`, and let `a = onBlock e g` be the block of `g`
on `X`. Then `‖aᴴ a - 1‖` is at most the square of the norm of the rows of `g - 1` off `X`, which
left multiplication by the diagonal matrix `intDiagonal (offBlockIndicator e)` keeps. -/
lemma norm_onBlock_gram_sub_one_le (e : X ⊕ Fin M ≃ n) (hε : ∀ x : X, ε (e (.inl x)) = 1)
    (g : USign ε) :
    ‖(onBlock e g)ᴴ * onBlock e g - 1‖ ≤
      ‖intDiagonal (offBlockIndicator e) * ((g : Matrix n n ℂ) - 1)‖ ^ 2 := by
  -- The block on `X` of `gᴴ ε g = ε` reads `aᴴ a + onBlock e (Wᴴ ε W) = 1`, where `W` consists of
  -- the rows of `g - 1` off `X`.
  have h_form : (g : Matrix n n ℂ)ᴴ * signMatrix ε * (g : Matrix n n ℂ) = signMatrix ε :=
    mem_U.1 g.2
  generalize (g : Matrix n n ℂ) = A at h_form ⊢
  set W : Matrix n n ℂ := intDiagonal (offBlockIndicator e) * (A - 1) with hW
  have hW_on (x : X) (i : n) : W (e (.inl x)) i = 0 := by simp [hW, offBlockIndicator]
  have hW_off (a : Fin M) (x : X) : W (e (.inr a)) (e (.inl x)) = A (e (.inr a)) (e (.inl x)) := by
    simp [hW, offBlockIndicator]
  have h_split : onBlock e (Aᴴ * signMatrix ε * A) =
      (onBlock e A)ᴴ * onBlock e A + onBlock e (Wᴴ * signMatrix ε * W) := by
    ext x y
    simp [Matrix.mul_apply, signMatrix, diagonal_apply, ← e.sum_comp, hε, hW_on, hW_off]
  have h_one : onBlock e (signMatrix ε) = 1 := by
    ext
    simp [signMatrix, hε, Matrix.one_apply, diagonal_apply]
  rw [h_form, h_one] at h_split
  calc ‖(onBlock e A)ᴴ * onBlock e A - 1‖ = ‖onBlock e (Wᴴ * (signMatrix ε * W))‖ := by
        rw [h_split, sub_add_cancel_left, norm_neg, mul_assoc]
    _ ≤ ‖Wᴴ‖ * ‖signMatrix ε * W‖ := (norm_onBlock_le e _).trans (norm_mul_le _ _)
    _ = ‖W‖ ^ 2 := by rw [frobenius_norm_conjTranspose, norm_signMatrix_mul, sq]

/-- If `u` is unitary (`uᴴ * u = 1`) and `f : X ⊕ Y ≃ n` sends `X` to coordinates where `ε` is `1`,
then `u`, extended by `1` on the coordinates from `Y`, is an element `s` of `USign ε`: `s -
1 = inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ`. Here `inclMatrix ℂ (f ∘ .inl)`
is the matrix of the inclusion of `X` in `n`. -/
lemma exists_unitary_sub_one_eq_inclMatrix {u : Matrix X X ℂ} {Y : Type} [Fintype Y]
    (f : X ⊕ Y ≃ n) (hε : ∀ x : X, ε (f (.inl x)) = 1) (hu : uᴴ * u = 1) :
    ∃ s : USign ε, (s : Matrix n n ℂ) - 1 =
      inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ := by
  set Q : Matrix n X ℂ := inclMatrix ℂ (f ∘ .inl) with hQ
  have hQ_iso : Qᴴ * Q = 1 := by ext; simp [hQ, inclMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hQ_sgn : signMatrix ε * Q = Q := by
    ext i x
    by_cases hi : i = f (.inl x) <;> simp [hQ, inclMatrix, signMatrix, Matrix.one_apply, hε, hi]
  have hQ_sgn' : Qᴴ * signMatrix ε = Qᴴ := by
    rw [← conjTranspose_signMatrix, ← conjTranspose_mul, hQ_sgn]
  have h_expand : (uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1) = uᴴ * u - 1 := by noncomm_ring
  suffices h_form : (1 + Q * (u - 1) * Qᴴ)ᴴ * signMatrix ε * (1 + Q * (u - 1) * Qᴴ) =
      signMatrix ε from
    ⟨U.of IsHermitianInvolution.isUnit _ h_form, by simp⟩
  calc (1 + Q * (u - 1) * Qᴴ)ᴴ * signMatrix ε * (1 + Q * (u - 1) * Qᴴ)
      = signMatrix ε + Q * (uᴴ - 1) * (Qᴴ * signMatrix ε) + signMatrix ε * Q * (u - 1) * Qᴴ +
          Q * (uᴴ - 1) * (Qᴴ * (signMatrix ε * Q)) * (u - 1) * Qᴴ := by
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_left_comm]
    _ = signMatrix ε + Q * ((uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1)) * Qᴴ := by
        simp [hQ_sgn, hQ_sgn', hQ_iso, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    _ = signMatrix ε := by simp [h_expand, hu]

variable {e : X ⊕ Fin M ≃ n} {φ : S → ℂ}

/-! ### The phases at the logarithms -/

/-- For `‖A‖ ≤ 1 / 2` (Frobenius norm) and `0 ≤ r ≤ 1`, the geometric series of `(1 + r • A)⁻¹` may
be multiplied by `D` and `A` and traced term by term. -/
lemma hasSum_trace_geom {A : Matrix n n ℂ} (hA : ‖A‖ ≤ 2⁻¹) (D : Matrix n n ℂ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    HasSum (fun i : ℕ ↦ trace (D * ((-(r • A)) ^ i * A))) (trace (D * ((1 + r • A)⁻¹ * A))) := by
  have h_small : ‖-(r • A)‖ < 1 := by
    simpa using (norm_smul_le_of_le_one r hA hr).trans_lt two_inv_lt_one
  have h_geom : HasSum (fun i : ℕ ↦ D * ((-(r • A)) ^ i * A))
      (D * (Ring.inverse (1 - -(r • A)) * A)) :=
    ((hasSum_geom_series_inverse _ h_small).mul_right A).mul_left D
  simpa [← nonsing_inv_eq_ringInverse] using
    h_geom.mapL (traceLinearMap n ℂ ℂ).toContinuousLinearMap

/-- The difference `l.phase k (Y, Y') = tr (μ Y) - tr (μ' Y')` of the two phases, for the weights
`μ`, `μ'` of the lowest `K`-types of `l` and `k`, is compatible with subtraction of pairs. -/
lemma phase_sub (y z : Matrix n n ℂ × Matrix m m ℂ) :
    l.phase k (y - z) = l.phase k y - l.phase k z := by
  simp [phase, mul_sub, sub_sub_sub_comm]

/-- For a pair of matrices put `l.phase k (Y, Y') = tr (μ Y) - tr (μ' Y')`, where `μ` and `μ'` are
the diagonal matrices of the weights of the lowest `K`-types of the parameters `l` and `k`. Let
`j : S →* U(ε) × U(η)` and `φ : S → ℂ` satisfy `IsLaplaceDatum`, of which two conditions are used:
`φ` is additive, and `l.phase k (g - 1, g' - 1) = φ s` for `(g, g') = j s`. Then
`l.phase k ((g - 1) ^ (i + 1), (g' - 1) ^ (i + 1))` is `φ s` for `i = 0` and `0` for `i > 0`. -/
lemma IsLaplaceDatum.phase_pow_mul (hj : IsLaplaceDatum l k j τ B e φ) (s : S) (i : ℕ) :
    l.phase k (subOnePair j s ^ i * subOnePair j s) = 0 ^ i * φ s := by
  set x : Matrix n n ℂ × Matrix m m ℂ := subOnePair j s with hx
  -- For the induction, insert the factor `j t = 1 + subOnePair j t`; then put `t = 1`.
  suffices h_powers : ∀ t : S, l.phase k (x ^ i * x * (1 + subOnePair j t)) = 0 ^ i * φ s by
    rw [← h_powers 1, show subOnePair j 1 = 0 by simp, add_zero, mul_one]
  have h_step (t : S) : x * (1 + subOnePair j t) = subOnePair j (s * t) - subOnePair j t := by
    ext1 <;> simp [hx, sub_mul]
  intro t
  induction i generalizing t with
  | zero =>
    rw [pow_zero, one_mul, h_step, phase_sub, hj.phase_eq, hj.phase_eq, hj.phase_mul]
    ring
  | succ i ih =>
    have h_split : x ^ (i + 1) * x * (1 + subOnePair j t) =
        x ^ i * x * (1 + subOnePair j (s * t)) - x ^ i * x * (1 + subOnePair j t) := by
      rw [← mul_sub, add_sub_add_left_eq_sub, ← h_step, pow_succ, mul_assoc]
    rw [h_split, phase_sub, ih, ih]
    ring

/-- Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`. For a pair of matrices
put `l.phase k (Y, Y') = tr (μ Y) - tr (μ' Y')`, where `μ` and `μ'` are the diagonal matrices of the
weights of the lowest `K`-types of `l` and `k`. Let `j : S →* U(ε) × U(η)` and `φ : S → ℂ` satisfy
`IsLaplaceDatum`. In particular the function `φ` is additive, and `l.phase k (g - 1, g' - 1) = φ s`
for `(g, g') = j s`, where `(g - 1, g' - 1) = subOnePair j s`. If `g - 1` and `g' - 1` have
Frobenius norm at most `1 / 2`, then `l.phase k (log g, log g')` is again `φ s`. Here
`log g = logOneAdd (g - 1)`, and `logOneAdd Y` is the logarithm of `1 + Y`. -/
lemma IsLaplaceDatum.phase_logOneAdd (hj : IsLaplaceDatum l k j τ B e φ) (s : S)
    (h_fst : ‖(subOnePair j s).1‖ ≤ 2⁻¹) (h_snd : ‖(subOnePair j s).2‖ ≤ 2⁻¹) :
    l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s := by
  -- In the geometric series of `phase ((1 + r • x)⁻¹ * x)` only the term `phase x = φ s` is left,
  -- by `phase_pow_mul`; integrate over `r`.
  have h_powers (i : ℕ) : l.phase k (subOnePair j s ^ i * subOnePair j s) = 0 ^ i * φ s :=
    hj.phase_pow_mul s i
  set x : Matrix n n ℂ × Matrix m m ℂ := subOnePair j s
  let D : Matrix n n ℂ := intDiagonal l.lowestKType
  let D' : Matrix m m ℂ := intDiagonal k.lowestKType
  have h_integrand (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
      (D * ((1 + r • x.1)⁻¹ * x.1)).trace - (D' * ((1 + r • x.2)⁻¹ * x.2)).trace = φ s := by
    have h_term (i : ℕ) :
        (D * ((-(r • x.1)) ^ i * x.1)).trace - (D' * ((-(r • x.2)) ^ i * x.2)).trace =
          (-r : ℂ) ^ i * (0 ^ i * φ s) := by
      rw [← h_powers]
      simp [D, D', phase, ← neg_smul, smul_pow, mul_sub]
    have h_single : HasSum (fun i : ℕ ↦ (-r : ℂ) ^ i * (0 ^ i * φ s)) (φ s) := by
      convert hasSum_ite_eq (0 : ℕ) (φ s) with i
      cases i <;> simp
    refine ((hasSum_trace_geom h_fst D hr).sub (hasSum_trace_geom h_snd D' hr)).unique ?_
    simpa only [h_term] using h_single
  calc l.phase k (x.map logOneAdd logOneAdd)
      = ∫ r : ℝ in 0..1,
          ((D * ((1 + r • x.1)⁻¹ * x.1)).trace - (D' * ((1 + r • x.2)⁻¹ * x.2)).trace) := by
        rw [intervalIntegral.integral_sub
            (intervalIntegrable_trace_mul_inv_one_add_smul_mul h_fst D)
            (intervalIntegrable_trace_mul_inv_one_add_smul_mul h_snd D'),
          integral_trace_mul_inv_one_add_smul_mul h_fst,
          integral_trace_mul_inv_one_add_smul_mul h_snd, phase, Prod.map_fst, Prod.map_snd]
    _ = ∫ _ : ℝ in 0..1, φ s :=
        intervalIntegral.integral_congr fun r hr ↦
          h_integrand r (by rwa [Set.uIcc_of_le zero_le_one] at hr)
    _ = φ s := by simp

/-! ### Left translation by `U(X)` -/

/-- If `x - 1` vanishes in the rows `i` with `w i ≠ 0`, then the principal minor of `x` on
`{i | c ≤ w i}` is `det x` for `c ≤ 0` and `1` for `c > 0`. -/
lemma principalMinor_eq_ite_det {w : n → ℤ} {x : Matrix n n ℂ}
    (hx : ∀ i j : n, w i ≠ 0 → (x - 1) i j = 0) (c : ℤ) :
    principalMinor x (fun i : n ↦ c ≤ w i) = if c ≤ 0 then x.det else 1 := by
  have h_cut : diagonal (fun i : n ↦ if c ≤ w i then 1 else 0) * (x - 1) =
      if c ≤ 0 then x - 1 else 0 := by
    ext i j
    by_cases hi : w i = 0
    · split_ifs with hc <;> simp [diagonal_mul, hi, hc]
    · split_ifs <;> simp [diagonal_mul, hx i j hi]
  rw [principalMinor_eq_det, ← neg_sub x, mul_neg, h_cut, sub_neg_eq_add]
  split_ifs <;> simp

/-- Let `x` be invertible, with `x i j = 0` for `w i ≠ w j` and with `x - 1` vanishing in the rows
`i` with `w i ≠ 0`. Then left multiplication by `x` preserves `weightMinors w`, the coefficient of
a highest vector of weight `w`. -/
lemma weightMinors_mul_eq_of_zero_weight_block {w : n → ℤ} {x : Matrix n n ℂ} (hx_det : x.det ≠ 0)
    (hx_block : ∀ i j : n, w i ≠ w j → x i j = 0) (hx_row : ∀ i j : n, w i ≠ 0 → (x - 1) i j = 0)
    (y : Matrix n n ℂ) : weightMinors w (x * y) = weightMinors w y := by
  refine finprod_congr fun c ↦ ?_
  have h_mul : principalMinor (x * y) (fun i : n ↦ c ≤ w i) =
      principalMinor x (fun i : n ↦ c ≤ w i) * principalMinor y (fun i : n ↦ c ≤ w i) :=
    principalMinor_mul fun i j _ hi hj _ ↦ .inl (hx_block i j (by omega))
  rw [h_mul, principalMinor_eq_ite_det hx_row]
  split_ifs
  · rw [det_mul, mul_div_mul_left _ _ hx_det]
  · rw [one_mul]

omit [Fintype n] [DecidableEq X] in
/-- A matrix `u` on `X`, placed by `inclMatrix` in the rows and columns in the image of `σ`,
vanishes in the other rows and in the other columns. -/
lemma inclMatrix_mul_mul_conjTranspose_apply_eq_zero {σ : X → n} (u : Matrix X X ℂ) {i j : n}
    (hij : i ∉ range σ ∨ j ∉ range σ) : (inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) i j = 0 := by
  simp only [Set.mem_range, not_exists] at hij
  rcases hij with hi | hj
  · simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, fun x ↦ Ne.symm (hi x)]
  · simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, hj]

omit [Fintype n] [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`. If a function `f` is constant on the image of `σ`, then `A i j = 0` for `f i ≠ f j`. -/
lemma apply_eq_zero_of_sub_one_eq_inclMatrix {α : Type*} {f : n → α} {c : α} {σ : X → n}
    (hσ : ∀ x : X, f (σ x) = c) {u : Matrix X X ℂ} {A : Matrix n n ℂ}
    (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) {i j : n} (hij : f i ≠ f j) :
    A i j = 0 := by
  have h_outside : i ∉ range σ ∨ j ∉ range σ := by grind
  calc A i j = (A - 1) i j := by simp [show i ≠ j by grind]
    _ = 0 := by rw [hA, inclMatrix_mul_mul_conjTranspose_apply_eq_zero u h_outside]

omit [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`, where the sign is `+1`. Then `A` is block diagonal for the signs `ε`. -/
lemma mem_blockDiagAlg_of_sub_one_eq_inclMatrix {σ : X → n} (hσ_sign : ∀ x : X, ε (σ x) = 1)
    {u : Matrix X X ℂ} {A : Matrix n n ℂ} (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) :
    A ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.2 fun _ _ hij ↦ apply_eq_zero_of_sub_one_eq_inclMatrix hσ_sign hA hij

omit [Fintype n] [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`, where the weight `w` is `0`. Then `A - 1` vanishes in the rows `i` with `w i ≠ 0`. -/
lemma sub_one_apply_eq_zero_of_weight_ne_zero {w : n → ℤ} {σ : X → n}
    (hσ_weight : ∀ x : X, w (σ x) = 0) {u : Matrix X X ℂ} {A : Matrix n n ℂ}
    (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) (i j : n) (hi : w i ≠ 0) :
    (A - 1) i j = 0 := by
  have h_outside : i ∉ range σ := by grind
  rw [hA, inclMatrix_mul_mul_conjTranspose_apply_eq_zero u (.inl h_outside)]

omit [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`, where the weight `w` is `0`. Then the diagonal matrix of `w` kills `A - 1`. -/
lemma intDiagonal_mul_sub_one_eq_zero {w : n → ℤ} {σ : X → n} (hσ_weight : ∀ x : X, w (σ x) = 0)
    {u : Matrix X X ℂ} {A : Matrix n n ℂ} (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) :
    intDiagonal w * (A - 1) = 0 := by
  ext i j
  by_cases hi : w i = 0
  · simp [diagonal_mul, hi]
  · simp [diagonal_mul, sub_one_apply_eq_zero_of_weight_ne_zero hσ_weight hA i j hi]

omit [DecidableEq X] in
/-- Let `g₀ ∈ U(ε)` be such that `g₀ - 1` is a matrix `x` on `X` placed, by `inclMatrix`, in the
rows and columns in the image of `σ : X → n`, where the sign is `+1` and the weight `l.lowestKType`
of the lowest `K`-type of the parameter `l` is `0`. Then left translation by `g₀` preserves the
discrete series coefficient `l.dsCoeff`. -/
lemma dsCoeff_mul_eq_of_sub_one_eq_inclMatrix {σ : X → n} (hσ_sign : ∀ i : X, ε (σ i) = 1)
    (hσ_weight : ∀ i : X, l.lowestKType (σ i) = 0) {x : Matrix X X ℂ} {g₀ : USign ε}
    (hg₀ : (g₀ : Matrix n n ℂ) - 1 = inclMatrix ℂ σ * (x * (inclMatrix ℂ σ)ᴴ)) (g : USign ε) :
    l.dsCoeff (g₀ * g : USign ε) = l.dsCoeff g := by
  -- The matrix `g₀` is block diagonal both for the signs and for the weight.
  have hg₀_det : (g₀ : Matrix n n ℂ).det ≠ 0 := (g₀ : GL n ℂ).det_ne_zero
  have h_minors (y : Matrix n n ℂ) :
      weightMinors l.lowestKType (g₀ * y) = weightMinors l.lowestKType y :=
    weightMinors_mul_eq_of_zero_weight_block hg₀_det
      (fun i j hij ↦ apply_eq_zero_of_sub_one_eq_inclMatrix hσ_weight hg₀ hij)
      (sub_one_apply_eq_zero_of_weight_ne_zero hσ_weight hg₀) y
  have h_compact : blockDiagPart ε ((g₀ : Matrix n n ℂ) * g) = g₀ * blockDiagPart ε g :=
    blockDiagPart_mul_left (mem_blockDiagAlg_of_sub_one_eq_inclMatrix hσ_sign hg₀) _
  have h_quot : (blockDiagPart ε ((g₀ : Matrix n n ℂ) * g))⁻¹ * ((g₀ : Matrix n n ℂ) * g) =
      (blockDiagPart ε g)⁻¹ * g := by
    rw [h_compact, Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ hg₀_det.isUnit]
  rw [Subgroup.coe_mul, Units.val_mul, dsCoeff, dsCoeff, h_quot, h_compact]
  simp only [flenstedJensen, mul_assoc (g₀ : Matrix n n ℂ), h_minors]

/-- Left translation by a block diagonal element `g₀` of `U(ε)` preserves the Frobenius norm of the
noncompact part. -/
lemma norm_noncompactPart_mul_of_mem_blockDiagAlg {g₀ : USign ε}
    (hg₀ : (g₀ : Matrix n n ℂ) ∈ blockDiagAlg ε) (g : USign ε) :
    ‖noncompactPart ε (g₀ * g : USign ε)‖ = ‖noncompactPart ε g‖ := by
  have hg₀_unitary : (g₀ : Matrix n n ℂ) ∈ unitaryGroup n ℂ :=
    U_one_mem_unitaryGroup ⟨(g₀ : GL n ℂ), mem_maxCompactU.2 hg₀⟩
  have h_mul : noncompactPart ε (g₀ * g : USign ε) = g₀ * noncompactPart ε g := by
    rw [noncompactPart, noncompactPart, Subgroup.coe_mul, Units.val_mul,
      blockDiagPart_mul_left hg₀, mul_sub]
  rw [h_mul, frobenius_norm_mul_of_unitary (mem_unitaryGroup_iff'.1 hg₀_unitary)]

/-! ### Decay away from the maximal compact subgroup -/

/-- For nonnegative reals `μ i`, one has `1 + ∑ μ i ≤ ∏ (1 + μ i)`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (hμ : ∀ i : ι, 0 ≤ μ i) :
    1 + ∑ i ∈ s, μ i ≤ ∏ i ∈ s, (1 + μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    nlinarith [hμ a, s.sum_nonneg fun i _ ↦ hμ i]

/-- For a complex square matrix `A` with its Frobenius norm, `1 + ‖A‖² ≤ |det (1 + Aᴴ A)|`. -/
lemma one_add_norm_sq_le_norm_det_one_add (A : Matrix n n ℂ) :
    1 + ‖A‖ ^ 2 ≤ ‖(1 + Aᴴ * A).det‖ := by
  -- In terms of the eigenvalues `μ i ≥ 0` of `Aᴴ * A` this is `1 + ∑ μ i ≤ ∏ (1 + μ i)`.
  have hA : (Aᴴ * A).PosSemidef := A.posSemidef_conjTranspose_mul_self
  let μ : n → ℝ := hA.isHermitian.eigenvalues
  have hμ (i : n) : 0 ≤ μ i := hA.eigenvalues_nonneg i
  have h_sum : ‖A‖ ^ 2 = ∑ i : n, μ i := by
    rw [← ofReal_inj, ← trace_star_mul_self_eq_norm_sq, hA.isHermitian.trace_eq_sum_eigenvalues]
    simp [μ]
  have h_prod : ‖(1 + Aᴴ * A).det‖ = ∏ i : n, (1 + μ i) :=
    calc ‖(1 + Aᴴ * A).det‖ = ‖(Aᴴ * A).charpoly.eval (-1)‖ := by
          rw [eval_charpoly, map_neg, map_one, ← neg_add', det_neg]
          simp
      _ = ∏ i : n, ‖(-1 : ℂ) - μ i‖ := by
          simp [μ, hA.isHermitian.charpoly_eq, Polynomial.eval_prod]
      _ = ∏ i : n, (1 + μ i) := prod_congr rfl fun i _ ↦ by
          rw [← neg_add', norm_neg, ← ofReal_one, ← ofReal_add,
            Complex.norm_of_nonneg (add_nonneg zero_le_one (hμ i))]
  simpa [h_sum, h_prod] using one_add_sum_le_prod_one_add Finset.univ hμ

/-- The part of `gᴴ ε g = ε` that commutes with `ε` reads `aᴴ a = 1 + yᴴ y`, for the compact part
`a = blockDiagPart ε g` and the noncompact part `y = noncompactPart ε g`. -/
lemma conjTranspose_blockDiagPart_mul_blockDiagPart (g : USign ε) :
    (blockDiagPart ε g)ᴴ * blockDiagPart ε g =
      1 + (noncompactPart ε g)ᴴ * noncompactPart ε g := by
  -- With `g' = ε g ε` one has `a = (g + g') / 2`, `y = (g - g') / 2` and `gᴴ g' = g'ᴴ g = 1`.
  set g' : Matrix n n ℂ := signMatrix ε * g * signMatrix ε with hg'
  have h_right : (g : Matrix n n ℂ)ᴴ * g' = 1 := by
    rw [hg', ← mul_assoc, ← mul_assoc, mem_U.1 g.2, signMatrix_mul_self]
  have h_left : g'ᴴ * (g : Matrix n n ℂ) = 1 := by simpa using congrArg conjTranspose h_right
  simp only [noncompactPart, blockDiagPart_eq, ← hg', conjTranspose_sub, conjTranspose_smul,
    conjTranspose_add, star_inv₀, star_ofNat, mul_add, add_mul, mul_sub, sub_mul, smul_add,
    smul_mul_assoc, mul_smul_comm, h_left, h_right]
  module

/-- Let the doubled Harish-Chandra parameter `l : HCParam ε` satisfy `l.HasLargeGap h`, i.e. have
gap `c = 500 (card n)³ + h`: its entries are distinct, have the parity of `card n - 1`, and differ
by at least `2 c` where the signs `ε` differ. Then for `g` in `USign ε`, the unitary group of
`diag ε`, `‖l.dsCoeff g‖ ^ 4` is at most `(1 + ‖y‖²)⁻¹ ^ h`, where the noncompact part
`y = noncompactPart ε g` keeps the entries `g i j` with `ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_dsCoeff_pow_four_le {h : ℕ} [hg : l.HasLargeGap h] (g : USign ε) :
    ‖l.dsCoeff g‖ ^ 4 ≤ (1 + ‖noncompactPart ε g‖ ^ 2)⁻¹ ^ h := by
  set y : Matrix n n ℂ := noncompactPart ε g with hy
  have h_det : 1 + ‖y‖ ^ 2 ≤ ‖(blockDiagPart ε g).det‖ ^ 2 := by
    calc 1 + ‖y‖ ^ 2 ≤ ‖(1 + yᴴ * y).det‖ := one_add_norm_sq_le_norm_det_one_add y
      _ = ‖(blockDiagPart ε g).det‖ ^ 2 := by
          rw [hy, ← conjTranspose_blockDiagPart_mul_blockDiagPart, det_mul, det_conjTranspose,
            norm_mul, norm_star, sq]
  have h_coeff : ‖l.dsCoeff g‖ ^ 2 ≤ 1 / ‖(blockDiagPart ε g).det‖ ^ h :=
    (le_div_iff₀ (by simp)).2 (norm_dsCoeff_sq_mul_det_pow_le_one hg le_add_self g)
  calc ‖l.dsCoeff g‖ ^ 4 = (‖l.dsCoeff g‖ ^ 2) ^ 2 := by ring
    _ ≤ (1 / ‖(blockDiagPart ε g).det‖ ^ h) ^ 2 := by gcongr
    _ = (‖(blockDiagPart ε g).det‖ ^ 2)⁻¹ ^ h := by simp [sq, mul_pow]
    _ ≤ (1 + ‖y‖ ^ 2)⁻¹ ^ h := by gcongr

/-- Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`, and let
`j : S →* U(ε) × U(η)` (`U(ε) = USign ε`) satisfy `IsLaplaceDatum` for the splitting
`e : X ⊕ Fin M ≃ n` and the map `τ : X → m`. Then the weights `μ`, `μ'` of the lowest `K`-types of
`l` and `k` are `0` on the images of `X` under `e` and `τ`. Elsewhere `μ` is in `[-3 B, -B]`. `μ'`
is nonnegative, and at most `3 B` if `η` takes both signs. For `(g, g') = j s` the number
`φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is imaginary. Assume `1 ≤ B`. The rows of
`g - 1 = (subOnePair j s).1` off `X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`. Here
`y = noncompactPart ε g` and `y' = noncompactPart η g'` keep the entries at indices of opposite
signs. -/
lemma IsLaplaceDatum.norm_intDiagonal_mul_subOnePair_sq_le (hj : IsLaplaceDatum l k j τ B e φ)
    (hB : 1 ≤ B) (s : S) :
    ‖intDiagonal (offBlockIndicator e) * (subOnePair j s).1‖ ^ 2 ≤
      6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by
  -- Sum the row relations of `g` with the weights `-l.lowestKType`, those of `g'` with the weights
  -- `k.lowestKType`, and add: the real parts of the traces cancel.
  have h_lower (i : n) : B * (offBlockIndicator e i : ℝ) ^ 2 ≤ (-l.lowestKType) i := by
    obtain ⟨x | a, rfl⟩ := e.surjective i
    · simp [offBlockIndicator, hj.weight_eq_zero]
    · simpa [offBlockIndicator, le_neg] using (hj.weight_mem a).2
  have h_upper (i : n) : ((-l.lowestKType) i : ℝ) ≤ 3 * B := by
    obtain ⟨x | a, rfl⟩ := e.surjective i
    · simpa [hj.weight_eq_zero] using zero_le_one.trans hB
    · simpa [neg_le] using (hj.weight_mem a).1
  have h_fst : B * ‖intDiagonal (offBlockIndicator e) * (subOnePair j s).1‖ ^ 2 -
        2 * (intDiagonal l.lowestKType * (subOnePair j s).1).trace.re ≤
      2 * (3 * B) * ‖noncompactPart ε (j s).1‖ ^ 2 := by
    simpa [← diagonal_neg, ← sub_eq_add_neg] using
      norm_sq_add_re_trace_le (j s).1 B (3 * B) (offBlockIndicator e) (-l.lowestKType) h_lower
        fun i _ _ ↦ h_upper i
  have h_snd : 2 * (intDiagonal k.lowestKType * (subOnePair j s).2).trace.re ≤
      2 * (3 * B) * ‖noncompactPart η (j s).2‖ ^ 2 := by
    simpa using norm_sq_add_re_trace_le (j s).2 0 (3 * B) 0 k.lowestKType
      (fun i ↦ by simpa using (hj.weight_nonneg_and_le i i).1)
      fun i i' ↦ (hj.weight_nonneg_and_le i i').2
  -- The two weighted traces differ by `φ s`, which is imaginary.
  have h_traces : (intDiagonal l.lowestKType * (subOnePair j s).1).trace.re =
      (intDiagonal k.lowestKType * (subOnePair j s).2).trace.re := by
    rw [← sub_eq_zero, ← sub_re, ← hj.re_phase_eq_zero s, ← hj.phase_eq s, phase]
  exact le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le hB)

/-- In the setting of `IsLaplaceDatum.norm_intDiagonal_mul_subOnePair_sq_le`, let `(g, g') = j s`.
The columns of `g - 1 = (subOnePair j s).1` off `X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`,
for the noncompact parts `y = noncompactPart ε g` and `y' = noncompactPart η g'`. -/
lemma IsLaplaceDatum.norm_subOnePair_mul_intDiagonal_sq_le (hj : IsLaplaceDatum l k j τ B e φ)
    (hB : 1 ≤ B) (s : S) :
    ‖(subOnePair j s).1 * intDiagonal (offBlockIndicator e)‖ ^ 2 ≤
      6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by
  -- Apply the bound for the rows to `g⁻¹ = ε gᴴ ε`.
  have h_inv : intDiagonal (offBlockIndicator e) * (subOnePair j s⁻¹).1 =
      signMatrix ε * ((subOnePair j s).1 * intDiagonal (offBlockIndicator e))ᴴ * signMatrix ε := by
    simp only [map_inv, Prod.fst_inv, U.coe_inv (signMatrix_mul_self ε) (j s).1]
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rcases units_eq_one_or (ε a) with ha | ha <;> simp [signMatrix, ha, mul_comm]
    · simp [signMatrix, hab, mul_comm, mul_left_comm]
  calc ‖(subOnePair j s).1 * intDiagonal (offBlockIndicator e)‖ ^ 2
      = ‖intDiagonal (offBlockIndicator e) * (subOnePair j s⁻¹).1‖ ^ 2 := by
        rw [h_inv, norm_signMatrix_mul_conjTranspose_mul_signMatrix]
    _ ≤ 6 * (‖noncompactPart ε (j s⁻¹).1‖ ^ 2 + ‖noncompactPart η (j s⁻¹).2‖ ^ 2) :=
        hj.norm_intDiagonal_mul_subOnePair_sq_le hB s⁻¹
    _ = 6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by
        rw [map_inv, Prod.fst_inv, Prod.snd_inv, norm_noncompactPart_inv,
          norm_noncompactPart_inv]

/-- Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`, and let
`j : S →* U(ε) × U(η)` satisfy `IsLaplaceDatum`. Its image then contains `U(X)`, placed by
`e : X ⊕ Fin M ≃ n` in the first factor and by `τ : X → m` in the second, on indices where the sign
is `+1` and the weight of the lowest `K`-type is `0`; the bounds on the weights in terms of `B` are
not used. Let `u ∈ U(X)`. For each `s` there is `t` such that the block `onBlock e` on `X` of the
first component of `j t` is `u` times that of `j s`, while `laplaceIntegrand` and the norms of both
noncompact parts agree at `s` and `t`. -/
lemma IsLaplaceDatum.exists_laplaceIntegrand_eq_and_onBlock_eq (hj : IsLaplaceDatum l k j τ B e φ)
    {u : Matrix X X ℂ} (hu : u ∈ unitaryGroup X ℂ) (s : S) :
    ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
      onBlock e (j t).1 = u * onBlock e (j s).1 ∧
      ‖noncompactPart ε (j t).1‖ = ‖noncompactPart ε (j s).1‖ ∧
      ‖noncompactPart η (j t).2‖ = ‖noncompactPart η (j s).2‖ := by
  -- Take `t = s₀ s`, where `j s₀` is the diagonal copy of `u`.
  obtain ⟨s₀, hs₀⟩ := hj.exists_diagonal u hu
  obtain ⟨hs₀_fst, hs₀_snd⟩ :
      ((j s₀).1 : Matrix n n ℂ) - 1 =
          inclMatrix ℂ (e ∘ .inl) * ((u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ) ∧
        ((j s₀).2 : Matrix m m ℂ) - 1 = inclMatrix ℂ τ * ((u - 1) * (inclMatrix ℂ τ)ᴴ) := by
    simpa [Matrix.mul_assoc] using hs₀
  have hτ_sign (x : X) : η (τ x) = 1 := (hj.sign_weight_right x).1
  have hτ_weight (x : X) : k.lowestKType (τ x) = 0 := (hj.sign_weight_right x).2
  have h_phase : φ s₀ = 0 := by
    simp [← hj.phase_eq, phase, intDiagonal_mul_sub_one_eq_zero hj.weight_eq_zero hs₀_fst,
      intDiagonal_mul_sub_one_eq_zero hτ_weight hs₀_snd]
  have h_coeff_fst : l.dsCoeff (j (s₀ * s)).1 = l.dsCoeff (j s).1 := by
    rw [map_mul]
    exact dsCoeff_mul_eq_of_sub_one_eq_inclMatrix hj.sign_inl hj.weight_eq_zero hs₀_fst _
  have h_coeff_snd : k.dsCoeff (j (s₀ * s)).2 = k.dsCoeff (j s).2 := by
    rw [map_mul]
    exact dsCoeff_mul_eq_of_sub_one_eq_inclMatrix hτ_sign hτ_weight hs₀_snd _
  refine ⟨s₀ * s, ?_, ?_, ?_, ?_⟩
  · rw [laplaceIntegrand, laplaceIntegrand, h_coeff_fst, h_coeff_snd, hj.phase_mul, h_phase,
      zero_add]
  · rw [map_mul, Prod.fst_mul, Subgroup.coe_mul, Units.val_mul, eq_add_of_sub_eq hs₀_fst]
    ext x y
    simp [inclMatrix, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply, sub_mul]
  · rw [map_mul]
    exact norm_noncompactPart_mul_of_mem_blockDiagAlg
      (mem_blockDiagAlg_of_sub_one_eq_inclMatrix hj.sign_inl hs₀_fst) _
  · rw [map_mul]
    exact norm_noncompactPart_mul_of_mem_blockDiagAlg
      (mem_blockDiagAlg_of_sub_one_eq_inclMatrix hτ_sign hs₀_snd) _

/-- Let `j` satisfy `IsLaplaceDatum`, of which only `tr (g - 1) = tr (g' - 1)` is used. For
`(g, g') = j s` with noncompact parts `y = noncompactPart ε g` and `y' = noncompactPart η g'`, one
has `‖g' - 1‖² = ‖g - 1‖² - 2 ‖y‖² + 2 ‖y'‖²`. -/
lemma IsLaplaceDatum.norm_snd_sq (hj : IsLaplaceDatum l k j τ B e φ) (s : S) :
    ‖(subOnePair j s).2‖ ^ 2 =
      ‖(subOnePair j s).1‖ ^ 2 - 2 * ‖noncompactPart ε (j s).1‖ ^ 2 +
        2 * ‖noncompactPart η (j s).2‖ ^ 2 := by
  linarith [norm_sub_one_sq (j s).1, norm_sub_one_sq (j s).2,
    congrArg Complex.re (hj.trace_eq s)]

/-- **Localization.** Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`, with
weights `μ`, `μ'` of the lowest `K`-types, and let `j : S →* U(ε) × U(η)` satisfy `IsLaplaceDatum`:
its image contains `U(X)` diagonally on indices of weight `0`; for `(g, g') = j s` the traces of
`g - 1` and `g' - 1` agree and `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is imaginary and additive
in `s`; `μ` lies in `[-3 B, -B]` off `X` and `μ'` is nonnegative and, if `η` takes both signs, at
most `3 B`. Let `1 ≤ B`, so that `μ` is negative off `X`, and `0 < r ≤ 1 / 6`. If the noncompact
parts `y`, `y'` of the components of `j s` have `‖y‖² + ‖y'‖² ≤ r²`, then `laplaceIntegrand` has the
same value at `s` and at some `t` such that both components of `subOnePair j t = j t - 1` have
Frobenius norm at most `4 r`. -/
lemma IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le
    (hj : IsLaplaceDatum l k j τ B e φ) (r : ℝ) (hB : 1 ≤ B)
    (hr_pos : 0 < r) (hr_small : r ≤ 6⁻¹) (s : S)
    (hs : ‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2 ≤ r ^ 2) :
    ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
      ‖(subOnePair j t).1‖ ≤ 4 * r ∧
      ‖(subOnePair j t).2‖ ≤ 4 * r := by
  -- The block `a` of `(j s).1` on `X` is almost unitary, hence invertible as `r ≤ 1 / 6`. After
  -- translation by the inverse of its unitary part, the block on `X` is near `1`; the translation
  -- keeps the norms of the noncompact parts, so the rows and columns off `X` are still near those
  -- of `1`. The equality of the traces then bounds the second component.
  set a : Matrix X X ℂ := onBlock e (j s).1
  have h_gram : ‖aᴴ * a - 1‖ ≤ 6 * r ^ 2 :=
    calc ‖aᴴ * a - 1‖ ≤ ‖intDiagonal (offBlockIndicator e) * (subOnePair j s).1‖ ^ 2 :=
          norm_onBlock_gram_sub_one_le e hj.sign_inl (j s).1
      _ ≤ 6 * r ^ 2 := by linarith [hj.norm_intDiagonal_mul_subOnePair_sq_le hB s]
  have h_six : 6 * r ^ 2 ≤ r := by nlinarith
  have ha_unit : IsUnit a := by
    have h_small : ‖1 - aᴴ * a‖ < 1 := by linarith [norm_sub_rev (1 : Matrix X X ℂ) (aᴴ * a)]
    have h_unit : IsUnit (aᴴ * a) := by simpa using isUnit_one_sub_of_norm_lt_one h_small
    exact isUnit_of_mul_isUnit_right h_unit
  -- Write `a = k₁ * z₁` with `k₁` unitary and `z₁` positive semidefinite.
  obtain ⟨k₁, hk₁, z₁, hz₁, h_polar⟩ := exists_unitary_mul_posSemidef ha_unit
  have hk₁_inv : k₁ᴴ * k₁ = 1 := mem_unitaryGroup_iff'.1 hk₁
  have hz₁_near : ‖z₁ - 1‖ ≤ r := by
    have h_sq : aᴴ * a = z₁ * z₁ := by
      rw [h_polar, conjTranspose_mul, hz₁.isHermitian.eq, mul_assoc, ← mul_assoc k₁ᴴ, hk₁_inv,
        one_mul]
    rw [h_sq] at h_gram
    linarith [norm_sub_one_le_norm_mul_self_sub_one hz₁]
  obtain ⟨t, h_value, h_block, hy, hy'⟩ :
      ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
        onBlock e (j t).1 = star k₁ * a ∧
        ‖noncompactPart ε (j t).1‖ = ‖noncompactPart ε (j s).1‖ ∧
        ‖noncompactPart η (j t).2‖ = ‖noncompactPart η (j s).2‖ :=
    hj.exists_laplaceIntegrand_eq_and_onBlock_eq (Unitary.star_mem hk₁) s
  have h_on : onBlock e (subOnePair j t).1 = z₁ - 1 := by
    calc onBlock e (subOnePair j t).1 = onBlock e (j t).1 - 1 := by ext x y; simp [Matrix.one_apply]
      _ = k₁ᴴ * (k₁ * z₁) - 1 := by rw [h_block, ← h_polar, star_eq_conjTranspose]
      _ = z₁ - 1 := by rw [← mul_assoc, hk₁_inv, one_mul]
  rw [← hy, ← hy'] at hs
  -- The rows and the columns off `X` contribute `6 r²` each, the block on `X` contributes `r²`.
  have h_fst : ‖(subOnePair j t).1‖ ^ 2 ≤ 13 * r ^ 2 := by
    have h_block_le : ‖onBlock e (subOnePair j t).1‖ ^ 2 ≤ r ^ 2 := by rw [h_on]; gcongr
    linarith [norm_sq_le_rows_add_columns_add_block e (subOnePair j t).1,
      hj.norm_intDiagonal_mul_subOnePair_sq_le hB t, hj.norm_subOnePair_mul_intDiagonal_sq_le hB t]
  have h_snd : ‖(subOnePair j t).2‖ ^ 2 ≤ 15 * r ^ 2 := by
    linarith [hj.norm_snd_sq t, sq_nonneg ‖noncompactPart ε (j t).1‖]
  have h_root {x : ℝ} (hx : x ^ 2 ≤ 15 * r ^ 2) : x ≤ 4 * r :=
    le_of_sq_le_sq (by linarith [sq_nonneg r]) (by positivity)
  exact ⟨t, h_value, h_root (by linarith [sq_nonneg r]), h_root h_snd⟩

end New.DiscreteSeries

end Localization

end

end GrhPort0

-- New.Appendix.DiscreteSeries.Periods
section GrhPort1

/-!
# Lower bounds for periods by Laplace's method

This file proves lower bounds for periods of discrete series coefficients. Let
`j : S →* U(ε) × U(η)` be a homomorphism and write `θ` for the function `laplaceIntegrand` on `S`.
Laplace's method bounds the volume of a large ball by a power of `β` times `‖∫ θ‖`, where `β` bounds
the dimensions and the entries of the parameters.

## Main definitions and results

* The values of `θ` lie in a cone about the positive real axis, up to an exponentially small error
  (`IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add`). With the decay of the coefficients, `θ` is
  integrable and the volume of a large ball is at most a power of `β` times `‖∫ θ‖`
  (`IsLaplaceDatum.laplace_method`). The file `PositionGroup` applies this to the group of a
  stationary position.

Notions from other files:
* `USign ε` is the unitary group `U(ε)` of the diagonal form with signs `ε`, and
  `U.sum (signMatrix_sum ε η)` is the block embedding `(g, g') ↦ g ⊕ g'` of `U(ε) × U(η)`.
* `l.dsCoeff g` is the discrete series coefficient with doubled Harish-Chandra parameter
  `l = 2λ : HCParam ε`, given by Flensted-Jensen's integral and normalised to take the value `1`
  at the identity; `l.lowestKType` is the highest weight of its lowest `K`-type. On the maximal
  compact subgroup it is the coefficient at the highest weight vector of this `K`-type
  (`New.dsCoeff_of_mem_maxCompactU`).
* A parameter `l = 2λ` indexed by `n` has gap `A` if its entries are distinct and congruent to
  `card n - 1` mod 2, and `|λ a - λ b| ≥ A` whenever `ε a ≠ ε b`; `l.HasLargeGap h` says that `l`
  has gap `500 (card n)³ + h`.
* `l.laplaceIntegrand k j φ s` is the coefficient of `l` at the first component of `j s`, times the
  conjugate of the coefficient of `k` at the second, times `exp (-φ s)`.
* `IsLaplaceDatum l k j τ B e φ` collects the hypotheses of Laplace's method. Let `μ`, `μ'` be the
  weights `l.lowestKType`, `k.lowestKType` and let `j s = (g, g')`.
  - The parameter `l` is steep (`IsSteep`) for the splitting `e : X ⊕ Fin M ≃ n`: on `X` the sign is
    `+1` and `μ` is `0`; on the other `M` indices the signs are `+, -, +, …` and `μ` decreases
    strictly in `[-3 B, -B]`.
  - The weight `μ'` is nonnegative, at most `3 B` if `η` takes both signs, and `0` on the image of
    `τ : X → m`, where the sign is `+1`.
  - The phase `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is additive and imaginary, and
    `tr (g - 1) = tr (g' - 1)`.
  - For each unitary `u` indexed by `X` there is an `s` such that `g - 1` and `g' - 1` are `u - 1`
    extended by zero along `e` and along `τ`.

## Relation to the literature

This file is the step of Laplace's method that makes restriction periods explicitly large. Near 1 a
discrete series coefficient of U(p,q) is an explicit phase times a number close to the interval
[0,1], up to a tenth of its size and an exponentially small error, so that the losses at the
archimedean places are at most powers of the weights. The integral formula for coefficients,
non-vanishing of periods and fixed-rank asymptotics for coherent states are known in the literature.
Related work: Nelson–Venkatesh, The orbit method and analysis of automorphic forms, 2021; H. He, On
the Gan–Gross–Prasad conjecture for U(p,q), 2017; B. Sun, Matrix coefficients of cohomologically
induced representations, 2007.
-/

section LaplaceMethod

open Matrix Fintype Complex Real MeasureTheory ComplexConjugate New.HCParam

namespace New.DiscreteSeries

/-- Let `a, c, t ∈ [0, 1]`. If `u` is within `a / 10 + t` of `a` and `v` within `c / 10 + t` of `c`,
then `u v` is within `0.21 a c + 4 t` of `a c`. -/
lemma norm_mul_sub_mul_le {a c t : ℝ} {u v : ℂ} (ha : a ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) (hu : ‖u - a‖ ≤ a / 10 + t) (hv : ‖v - c‖ ≤ c / 10 + t) :
    ‖u * v - ↑(a * c)‖ ≤ 0.21 * (a * c) + 4 * t := by
  calc ‖u * v - ↑(a * c)‖
      = ‖a * (v - c) + (u - a) * c + (u - a) * (v - c)‖ := by rw [ofReal_mul]; ring_nf
    _ ≤ ‖a * (v - c)‖ + ‖(u - a) * c‖ + ‖(u - a) * (v - c)‖ := norm_add₃_le
    _ ≤ a * (c / 10 + t) + (a / 10 + t) * c + (a / 10 + t) * (c / 10 + t) := by
        simp only [norm_mul, Complex.norm_of_nonneg ha.1, Complex.norm_of_nonneg hc.1]
        gcongr <;> linarith [ha.1, hc.1, ht.1]
    _ ≤ 0.21 * (a * c) + 4 * t := by nlinarith [ha.1, hc.1, ht.1, ha.2, hc.2, ht.2]

/-- A complex number `z` within `0.21 p + 4 t` of a real number `p ≥ 0` lies in the cone
`‖z‖ ≤ 2 re z + 12 t`. -/
lemma norm_le_two_mul_re_add {p t : ℝ} {z : ℂ} (hp : 0 ≤ p) (hz : ‖z - p‖ ≤ 0.21 * p + 4 * t) :
    ‖z‖ ≤ 2 * z.re + 12 * t := by
  have h_norm : ‖z‖ ≤ p + ‖z - p‖ := by
    simpa [abs_of_nonneg hp] using norm_le_insert' z p
  have h_re : -‖z - p‖ ≤ z.re - p := by simpa using neg_le_of_abs_le (abs_re_le_norm (z - p))
  linarith

/-- If `T ≥ 1`, `T ρ = 10⁻¹³` and `h ≥ 10³⁰ T³`, then `(1 + ρ²) ^ (-h) ≤ exp (-100 T) ^ 4`. -/
lemma inv_one_add_sq_pow_le_exp_pow_four {T ρ : ℝ} {h : ℕ} (hT : 1 ≤ T) (hρ : T * ρ = 1e-13)
    (hh : 10 ^ 30 * T ^ 3 ≤ h) : (1 + ρ ^ 2)⁻¹ ^ h ≤ rexp (-100 * T) ^ 4 := by
  -- Take logarithms: `log (1 + ρ²) ≥ 2 ρ² / (ρ² + 2)`, `h ≥ 10³⁰ T³` and `ρ² T² = 10⁻²⁶`.
  have hρ_pos : 0 < ρ := by nlinarith
  have hρ_le : ρ ≤ 100⁻¹ := by nlinarith
  have h_gap : 400 * T ≤ 10 ^ 30 * T ^ 3 * (2 * ρ ^ 2 / (ρ ^ 2 + 2)) := by
    have h_sq : T ^ 2 * ρ ^ 2 = 1e-13 ^ 2 := by rw [← mul_pow, hρ]
    field_simp
    nlinarith
  have h_logs : 400 * T ≤ h * (1 + ρ ^ 2).log :=
    h_gap.trans (mul_le_mul hh (le_log_one_add_of_nonneg (sq_nonneg ρ)) (by positivity)
      (Nat.cast_nonneg h))
  rw [← log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv,
    Real.log_exp, Nat.cast_ofNat]
  linarith

/-- Let `β ≥ 16`, `N ≥ 1` and `V, I ≥ 0`; in the application `V` and `W` are the volumes of a large
and a small ball and `I` is the norm of an integral. If `V ≤ β ^ (16 N) W` and
`W / 4 ≤ 2 I + 6 β ^ (-50 N) 16 ^ (9 N) V`, then `V ≤ β ^ (20 N) I`, as the error term contributes
at most `V / 2`. -/
lemma le_pow_mul_of_le {β : ℝ} {N : ℕ} {V W I : ℝ} (hβ : 16 ≤ β) (hN : 1 ≤ N) (hV : 0 ≤ V)
    (hI : 0 ≤ I) (h_cover : V ≤ β ^ (16 * N) * W)
    (h_int : W / 4 ≤ 2 * I + 6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * V)) :
    V ≤ β ^ (20 * N) * I := by
  have hβ_one : 1 ≤ β := by linarith
  have h_main : 16 * β ^ (16 * N) ≤ β ^ (20 * N) :=
    calc 16 * β ^ (16 * N) ≤ β * β ^ (16 * N) := by gcongr
      _ ≤ β ^ (20 * N) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hβ_one (by omega)
  have h_error : 48 * β ^ (16 * N) * 16 ^ (9 * N) ≤ β ^ (50 * N) :=
    calc 48 * β ^ (16 * N) * 16 ^ (9 * N) ≤ β ^ 2 * β ^ (16 * N) * β ^ (9 * N) := by
          gcongr
          nlinarith
      _ ≤ β ^ (50 * N) := by
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ hβ_one (by omega)
  have h_half : β ^ (16 * N) * (24 * β⁻¹ ^ (50 * N) * 16 ^ (9 * N)) ≤ 1 / 2 := by
    rw [inv_pow]
    field_simp
    linarith
  have h_combined : V ≤ 8 * β ^ (16 * N) * I + 1 / 2 * V :=
    calc V ≤ β ^ (16 * N) * (8 * I + 24 * β⁻¹ ^ (50 * N) * 16 ^ (9 * N) * V) := by
          refine h_cover.trans ?_
          gcongr
          linarith
      _ = 8 * β ^ (16 * N) * I + β ^ (16 * N) * (24 * β⁻¹ ^ (50 * N) * 16 ^ (9 * N)) * V := by ring
      _ ≤ 8 * β ^ (16 * N) * I + 1 / 2 * V := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right h_main hI]

/-- If `N ≥ 1`, `t ≥ 1` and `h ≥ 10³⁰ (N t)³`, then `h ≥ 18 N`. -/
lemma eighteen_mul_le_of_mul_pow_three_le {N h : ℕ} {t : ℝ} (hN : 1 ≤ N) (ht : 1 ≤ t)
    (hh : 10 ^ 30 * (N * t) ^ 3 ≤ h) : 18 * N ≤ h := by
  have h_cube : N * t ≤ (N * t) ^ 3 :=
    le_self_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast hN) ht) three_ne_zero
  exact_mod_cast (by nlinarith : (18 * N : ℝ) ≤ h)

section Modulus

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {τ : X → m}
  {B T ρ : ℝ} {M h : ℕ} {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × USign η} {φ : S → ℂ}

/-- Under `IsLaplaceDatum` the phase `φ` is imaginary, so the factor `exp (-φ s)` of
`laplaceIntegrand` has modulus one, and the modulus at `s` is the product of the moduli of the
discrete series coefficients at the two components of `j s`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand (h_datum : IsLaplaceDatum l k j τ B e φ) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ = ‖l.dsCoeff (j s).1‖ * ‖k.dsCoeff (j s).2‖ := by
  simp [laplaceIntegrand, Complex.norm_exp, h_datum.re_phase_eq_zero]

open Norms.Frobenius in
/-- **Away from the maximal compact subgroup.** Let `j` and `φ` satisfy `IsLaplaceDatum` (so `φ` is
imaginary), let `T ≥ 1` and `T ρ = 10⁻¹³`, and let both doubled parameters `l`, `k` have gap
`500 · (dimension)³ + h` with `h ≥ 10³⁰ T³`. If the noncompact parts `y`, `y'` of the components of
`j s` (the entries that join indices of opposite signs) have `‖y‖² + ‖y'‖² ≥ ρ²` in the Frobenius
norm, then `laplaceIntegrand` has modulus at most `exp (-100 T)` at `s`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_of_far (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hT : 1 ≤ T) (hρ : T * ρ = 1e-13)
    (hh : 10 ^ 30 * T ^ 3 ≤ h) {s : S}
    (h_far : ρ ^ 2 ≤ ‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ rexp (-100 * T) := by
  set y : ℝ := ‖noncompactPart ε (j s).1‖
  set y' : ℝ := ‖noncompactPart η (j s).2‖
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (exp_nonneg _) four_ne_zero).1 ?_
  calc ‖l.laplaceIntegrand k j φ s‖ ^ 4 = ‖l.dsCoeff (j s).1‖ ^ 4 * ‖k.dsCoeff (j s).2‖ ^ 4 := by
        rw [h_datum.norm_laplaceIntegrand, mul_pow]
    _ ≤ (1 + y ^ 2)⁻¹ ^ h * (1 + y' ^ 2)⁻¹ ^ h := by
        gcongr
        exacts [norm_dsCoeff_pow_four_le (hg := hl) _, norm_dsCoeff_pow_four_le (hg := hk) _]
    _ ≤ (1 + ρ ^ 2)⁻¹ ^ h := by
        rw [← mul_pow, ← mul_inv]
        gcongr
        nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg y')]
    _ ≤ rexp (-100 * T) ^ 4 := inv_one_add_sq_pow_le_exp_pow_four hT hρ hh

/-- The matrix of the block sum `U.sum (signMatrix_sum ε η) g` of `g.1` in `U(ε)` and `g.2` in
`U(η)` is the block diagonal matrix `fromBlocks g.1 0 0 g.2`. -/
lemma coe_sum_eq_fromBlocks (g : USign ε × USign η) :
    (U.sum (signMatrix_sum ε η) g : Matrix (n ⊕ m) (n ⊕ m) ℂ) =
      fromBlocks (g.1 : Matrix n n ℂ) 0 0 (g.2 : Matrix m m ℂ) :=
  rfl

open Norms.L2Operator in
/-- The operator norm of the block sum `g.1 ⊕ g.2` of elements of the unitary groups `U(ε)` and
`U(η)` is the larger of the two norms. -/
lemma norm_coe_sum_eq_max (g : USign ε × USign η) :
    ‖(U.sum (signMatrix_sum ε η) g : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖ =
      max ‖(g.1 : Matrix n n ℂ)‖ ‖(g.2 : Matrix m m ℂ)‖ := by
  rw [coe_sum_eq_fromBlocks, norm_fromBlocks_zero_zero]

open Norms.L2Operator in
/-- The distance to `1`, in the operator norm, of the block sum `g.1 ⊕ g.2` of elements of the
unitary groups `U(ε)` and `U(η)` is the larger of the two distances to `1`. -/
lemma norm_sum_sub_one (g : USign ε × USign η) :
    ‖(U.sum (signMatrix_sum ε η) g : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ =
      max ‖(g.1 : Matrix n n ℂ) - 1‖ ‖(g.2 : Matrix m m ℂ) - 1‖ := by
  rw [← norm_fromBlocks_zero_zero, coe_sum_eq_fromBlocks]
  congr 1
  ext (a | a) (b | b) <;> simp [Matrix.one_apply]

end Modulus

/-- Let `j s = (g, g')` in `U(ε) × U(η)`. If `s ↦ g` is proper and `s ↦ g'` is continuous, then the
block diagonal sum `s ↦ g ⊕ g'` is a proper map to `U(ε ⊕ η)`. -/
lemma isProperMap_sum {n m S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Group S] {ε : n → ℤˣ} {η : m → ℤˣ} {j : S →* USign ε × USign η} [TopologicalSpace S]
    (hj : IsProperMap fun s : S ↦ (j s).1) (hj' : Continuous fun s : S ↦ (j s).2) :
    IsProperMap ((U.sum (signMatrix_sum ε η)).comp j) := by
  have hj_cont : Continuous fun s : S ↦ (j s).1 := hj.continuous
  have h_cont : Continuous ((U.sum (signMatrix_sum ε η)).comp j) := by
    simp only [U.sum, MonoidHom.coe_comp, continuous_U_iff_matrix, Function.comp_apply,
      MonoidHom.codRestrict_apply, MonoidHom.coe_prodMap, Subgroup.coe_subtype, val_blockGL_apply,
      Prod.map_fst, Prod.map_snd]
    fun_prop
  -- Composing with the upper left block gives back the proper map `s ↦ g`.
  let block (x : USign (Sum.elim ε η)) : Matrix n n ℂ :=
    (x : Matrix (n ⊕ m) (n ⊕ m) ℂ).toBlocks₁₁
  have h_comp : IsProperMap (block ∘ (U.sum (signMatrix_sum ε η)).comp j) := by
    change IsProperMap ((fun g : USign ε ↦ (g : Matrix n n ℂ)) ∘ fun s : S ↦ (j s).1)
    exact isClosedEmbedding_U.isProperMap.comp hj
  exact isProperMap_of_comp_of_t2 h_cont (by fun_prop [toBlocks₁₁]) h_comp

open Norms.L2Operator in
/-- Let `j` and `φ`, defined on a group `S`, satisfy `IsLaplaceDatum` (so `φ` is imaginary). Let the
doubled parameters `l`, `k` have gap `500 · (dimension)³ + h` and entries bounded by `L`, with
`card n + card m + L ≤ β`. Suppose `j s = (g, g')` and the block diagonal sum `g ⊕ g'` is within
`(200 β⁵)⁻¹` of `1` in the operator norm. Then `laplaceIntegrand` at `s` has norm at least `1 / 4`,
as each coefficient has norm at least `1 / 2`. -/
lemma IsLaplaceDatum.one_div_four_le_norm_laplaceIntegrand {n m X S : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] [DecidableEq X] [Group S] [Nonempty n]
    [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {τ : X → m} {B β : ℝ}
    {L M h : ℕ} {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × USign η} {φ : S → ℂ}
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) {s : S}
    (hs : ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹) :
    1 / 4 ≤ ‖l.laplaceIntegrand k j φ s‖ := by
  have hn_pos : (1 : ℝ) ≤ card n := Nat.one_le_cast.2 Fintype.card_pos
  have hm_pos : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨h_fst, h_snd⟩ : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ ∧
      ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ := by
    rwa [norm_sum_sub_one, max_le_iff] at hs
  have hl_half : 2⁻¹ ≤ ‖l.dsCoeff (j s).1‖ := half_le_norm_dsCoeff hl_le (by linarith) h_fst
  have hk_half : 2⁻¹ ≤ ‖k.dsCoeff (j s).2‖ := half_le_norm_dsCoeff hk_le (by linarith) h_snd
  calc (1 / 4 : ℝ) = 2⁻¹ * 2⁻¹ := by norm_num
    _ ≤ ‖l.dsCoeff (j s).1‖ * ‖k.dsCoeff (j s).2‖ := by gcongr
    _ = ‖l.laplaceIntegrand k j φ s‖ := (h_datum.norm_laplaceIntegrand s).symm

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] [Nonempty n] [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε}
  {k : HCParam η} {τ : X → m} {B β T : ℝ} {L M h : ℕ} {e : X ⊕ Fin M ≃ n}
  {j : S →* USign ε × USign η} {φ : S → ℂ}

section Cone

open Norms.Frobenius

/-- **The cone near the identity.** Let `j` and `φ` satisfy `IsLaplaceDatum`: in particular `φ` is
additive, and for `(g, g') = j s` it is `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))`. Let both
parameters have gap `500 · (dimension)³ + h` and entries bounded by `L`, let
`card n + card m + L ≤ β` and `log β ≥ 1`, put `T = (card n + card m)² log β` and let `δ T ≤ 10⁻¹²`.
If `g - 1` and `g' - 1` have Frobenius norm at most `δ`, then `z = laplaceIntegrand s` lies in the
cone `‖z‖ ≤ 2 re z + 12 exp (-100 T)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) (h_log_β : 1 ≤ β.log)
    (hT : T = (card n + card m : ℝ) ^ 2 * β.log) {δ : ℝ} (hδ : δ * T ≤ 1e-12)
    {s : S} (h_fst : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ δ)
    (h_snd : ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ δ) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 12 * rexp (-100 * T) := by
  -- The phases cancel, so the value is close to a product of two numbers in `[0, 1]`.
  have hn_pos : (1 : ℝ) ≤ card n := Nat.one_le_cast.2 Fintype.card_pos
  have hm_pos : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  have hT_one : 1 ≤ T := by nlinarith
  have hδ_half : δ ≤ 2⁻¹ := by nlinarith [(norm_nonneg _).trans h_fst]
  have h_dim (d : ℝ) (hd : 1 ≤ d) (hd' : d + 1 ≤ card n + card m) :
      d ^ 2 ≤ T ∧ d ^ 2 * (d + L + 1).log ≤ T := by
    have h_sq : d ^ 2 ≤ (card n + card m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h_log : (d + L + 1).log ≤ β.log := log_le_log (by positivity) (by linarith)
    refine ⟨by nlinarith, ?_⟩
    rw [hT]
    exact mul_le_mul h_sq h_log (log_nonneg (by linarith)) (sq_nonneg _)
  obtain ⟨hn_sq, hn_log⟩ := h_dim (card n) hn_pos (by linarith)
  obtain ⟨hm_sq, hm_log⟩ := h_dim (card m) hm_pos (by linarith)
  set ratio_l : ℂ := l.dsCoeff (j s).1 /
    cexp (intDiagonal l.lowestKType * logOneAdd (subOnePair j s).1).trace with h_ratio_l
  set ratio_k : ℂ := (-k).dsCoeff (j s).2 /
    cexp (intDiagonal (-k).lowestKType * logOneAdd (subOnePair j s).2).trace with h_ratio_k
  -- The phase at the matrix logarithms `logOneAdd` of the two components of `j s` is still `φ s`.
  have h_prod : l.laplaceIntegrand k j φ s = ratio_l * ratio_k := by
    have h_phase : l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s :=
      h_datum.phase_logOneAdd s (h_fst.trans hδ_half) (h_snd.trans hδ_half)
    rw [h_ratio_l, h_ratio_k, laplaceIntegrand, ← h_phase, dsCoeff_neg hk]
    -- Unfold the phase as a difference of traces and use `exp (x - y) = exp x / exp y`.
    simp [phase, intDiagonal, field, ← diagonal_neg, Complex.exp_sub, Complex.exp_neg]
  obtain ⟨a, ha, ha_near⟩ : ∃ a ∈ Set.Icc (0 : ℝ) 1, ‖ratio_l - a‖ ≤ a / 10 + rexp (-100 * T) :=
    exists_norm_dsCoeff_div_cexp_sub_le hl hl_le h_fst hT_one hn_sq hn_log hδ
  obtain ⟨c, hc, hc_near⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, ‖ratio_k - c‖ ≤ c / 10 + rexp (-100 * T) :=
    exists_norm_dsCoeff_div_cexp_sub_le hk.neg (by simpa using hk_le) h_snd hT_one hm_sq hm_log hδ
  have h_exp : rexp (-100 * T) ∈ Set.Icc 0 1 := ⟨exp_nonneg _, exp_le_one_iff.2 (by linarith)⟩
  rw [h_prod]
  exact norm_le_two_mul_re_add (mul_nonneg ha.1 hc.1)
    (norm_mul_sub_mul_le ha hc h_exp ha_near hc_near)

/-- **The cone.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`: the weight of the lowest
`K`-type of `l` is `0` on `X` and decreases in `[-3 B, -B]` elsewhere, that of `k` is nonnegative
and `0` on `X`, the difference `φ` of the two phases is additive and imaginary, and the image of `j`
contains `U(X)`, placed in the two factors by `e` and `τ`. Let the entries of `l` and `k` be bounded
by `L`, let `card n + card m + L ≤ β` and `log β ≥ 1`, and put `T = (card n + card m)² log β`. Let
both doubled parameters have gap `500 · (dimension)³ + h` with `h ≥ 10³⁰ T³`. Then every value `z`
of `laplaceIntegrand` at an `s`, with `j s = (g, g')`, satisfies
`‖z‖ ≤ 2 re z + 12 exp (-100 T)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h)
    (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ_le : card n + card m + L ≤ β) (h_log_β : 1 ≤ β.log)
    (hT : T = (card n + card m : ℝ) ^ 2 * β.log) (hh : 10 ^ 30 * T ^ 3 ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 12 * rexp (-100 * T) := by
  have hT_one : 1 ≤ T := by
    have h_card : (1 : ℝ) ≤ card n + card m := mod_cast Nat.add_pos_left Fintype.card_pos _
    nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, T * ρ = 1e-13 := ⟨1e-13 / T, by field_simp⟩
  rcases le_total (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) (ρ ^ 2) with
    h_near | h_far
  · -- By localization the value at `s` is also taken at a `t` with `j t` within `4 ρ` of `1`.
    have hρ_pos : 0 < ρ := by nlinarith
    have hρ_le : ρ ≤ 6⁻¹ := by nlinarith
    obtain ⟨t, hθ, h_fst, h_snd⟩ : ∃ t : S,
        l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
        ‖(subOnePair j t).1‖ ≤ 4 * ρ ∧ ‖(subOnePair j t).2‖ ≤ 4 * ρ :=
      h_datum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le ρ hB hρ_pos hρ_le s h_near
    rw [hθ]
    exact h_datum.norm_laplaceIntegrand_le_mul_re_add_of_near hl hk hl_le hk_le hβ_le h_log_β hT
      (by nlinarith : 4 * ρ * T ≤ 1e-12) h_fst h_snd
  · -- Away from the maximal compact subgroups the gap makes the value itself small.
    have h_small : ‖l.laplaceIntegrand k j φ s‖ ≤ rexp (-100 * T) :=
      h_datum.norm_laplaceIntegrand_le_of_far hl hk hT_one hρ hh h_far
    linarith [exp_nonneg (-100 * T),
      neg_le_of_abs_le (abs_re_le_norm (l.laplaceIntegrand k j φ s))]

end Cone

open Norms.L2Operator

/-- **Decay.** Let `j` and `φ` satisfy `IsLaplaceDatum` (so `φ` is imaginary). Let `l` and `k`
satisfy `HasLargeGap h`, i.e. have gap `500 · (dimension)³ + h`. Let `c ≤ h` and `j s = (g, g')`,
and write `g ⊕ g'` for the block diagonal sum `U.sum (signMatrix_sum ε η) (j s)` in `U(ε ⊕ η)`. Then
the norm of `laplaceIntegrand` at `s` is at most `(2 / ‖g ⊕ g'‖) ^ c`, where `‖g ⊕ g'‖` is the
operator norm. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_pow (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) {c : ℕ} (hc : c ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ c := by
  -- Use the decay of the coefficient at the larger component; the other one is at most `1`.
  rw [h_datum.norm_laplaceIntegrand, norm_coe_sum_eq_max]
  rcases max_choice ‖((j s).1 : Matrix n n ℂ)‖ ‖((j s).2 : Matrix m m ℂ)‖ with h_max | h_max
  · rw [h_max]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dsCoeff_le_one hk _)).trans
      (norm_dsCoeff_le_pow hl (hc.trans le_add_self) _)
  · rw [h_max]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_dsCoeff_le_one hl _)).trans
      (norm_dsCoeff_le_pow hk (hc.trans le_add_self) _)

/-- If `‖z‖ ≤ 2 re z + 12 E²` and `‖z‖ ≤ G²` with `E, G ≥ 0`, then `‖z‖ ≤ 2 re z + 6 E G`: this is
the geometric mean of the bounds `12 E²` and `3 G²` for `‖z‖ - 2 re z`. -/
lemma norm_le_two_mul_re_add_mul {z : ℂ} {E G : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G)
    (h_cone : ‖z‖ ≤ 2 * z.re + 12 * E ^ 2) (h_decay : ‖z‖ ≤ G ^ 2) :
    ‖z‖ ≤ 2 * z.re + 6 * E * G := by
  by_contra h_gt
  have h_nonneg : 0 ≤ 6 * E * G := by positivity
  have h_sq : (‖z‖ - 2 * z.re) * (‖z‖ - 2 * z.re) ≤ 12 * E ^ 2 * (3 * G ^ 2) :=
    mul_le_mul (by linarith) (by linarith [neg_le_of_abs_le (abs_re_le_norm z)]) (by linarith)
      (by positivity)
  nlinarith [mul_self_lt_mul_self h_nonneg (by linarith : 6 * E * G < ‖z‖ - 2 * z.re)]

/-- **The cone with a decaying error.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`. Let
the entries of `l` and `k` be bounded by `L`, let `log β ≥ 1` and `card n + card m + L ≤ β`, and put
`N = (card n + card m)²`. Let both doubled parameters have gap `500 · (dimension)³ + h`, with
`h ≥ 10³⁰ (N log β)³`. Write `j s = (g, g')` and `z` for the value at `s` of `laplaceIntegrand`.
Then `‖z‖ ≤ 2 re z + 6 β ^ (-50 N) (2 / ‖g ⊕ g'‖) ^ (9 N)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) (hβ : 1 ≤ β.log)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re +
      6 * β⁻¹ ^ (50 * (card n + card m) ^ 2) *
        (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^
          (9 * (card n + card m) ^ 2) := by
  -- Combine the constant error of the cone with the decay `‖z‖ ≤ (2 / ‖g ⊕ g'‖) ^ (18 N)`.
  set N : ℕ := (card n + card m) ^ 2 with hN
  have hN_cast : (N : ℝ) = (card n + card m) ^ 2 := by simp [hN]
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_le
  have h_gap : 18 * N ≤ h := eighteen_mul_le_of_mul_pow_three_le
    (Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)) hβ (by rwa [hN_cast])
  have h_err : rexp (-100 * ((card n + card m : ℝ) ^ 2 * β.log)) = (β⁻¹ ^ (50 * N)) ^ 2 := by
    rw [← hN_cast, ← pow_mul, ← exp_log (inv_pos.2 hβ_pos), ← Real.exp_nat_mul, Real.log_inv]
    push_cast
    ring_nf
  have h_cone : ‖l.laplaceIntegrand k j φ s‖ ≤
      2 * (l.laplaceIntegrand k j φ s).re + 12 * (β⁻¹ ^ (50 * N)) ^ 2 :=
    (h_datum.norm_laplaceIntegrand_le_mul_re_add hl hk hB hl_le hk_le hβ_le hβ rfl hh s).trans_eq
      (by rw [h_err])
  have h_decay : ‖l.laplaceIntegrand k j φ s‖ ≤
      ((2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N)) ^ 2 :=
    (h_datum.norm_laplaceIntegrand_le_pow hl hk (by omega) s).trans_eq (pow_mul _ _ 2)
  exact norm_le_two_mul_re_add_mul (by positivity) (by positivity) h_cone h_decay

/-- **The pointwise bounds.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`, let the entries
of `l` and `k` be bounded by `L`, let `β ≥ 3` and `card n + card m + L ≤ β`, put
`N = (card n + card m)²`, and let both parameters have gap `500 · (dimension)³ + h` with
`h ≥ 10³⁰ (N log β)³`. Write `j s = (g, g')`, `G = (2 / ‖g ⊕ g'‖) ^ (9 N)` in the operator norm and
`z` for the value at `s` of `laplaceIntegrand`. Then `‖z‖ ≤ G` and
`‖z‖ ≤ 2 re z + 6 β ^ (-50 N) G`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ : 3 ≤ β) (hβ_le : card n + card m + L ≤ β)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h)
    {N : ℕ} (hN : N = (card n + card m) ^ 2) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N) ∧
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 6 * β⁻¹ ^ (50 * N) *
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N) := by
  have h_log : 1 ≤ β.log := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans hβ)
  subst hN
  have h_gap : 18 * (card n + card m) ^ 2 ≤ h := eighteen_mul_le_of_mul_pow_three_le
    (Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)) h_log (by simpa using hh)
  exact ⟨h_datum.norm_laplaceIntegrand_le_pow hl hk (by omega) s,
    h_datum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow hl hk hB hl_le hk_le hβ_le h_log hh s⟩

/-- Integration of the bound `‖f‖ ≤ 2 re f + c G`: if moreover `‖f‖ ≥ 1 / 4` on `A`, then
`ν(A) / 4 ≤ 2 ‖∫ f‖ + c ∫ G`. -/
lemma measureReal_div_four_le {α : Type} [MeasurableSpace α] (ν : Measure α) {f : α → ℂ}
    {G : α → ℝ} {c : ℝ} {A : Set α} (hf : Integrable f ν) (hG : Integrable G ν)
    (h_le : ∀ s : α, ‖f s‖ ≤ 2 * (f s).re + c * G s) (hA : ∀ s ∈ A, 1 / 4 ≤ ‖f s‖) :
    ν.real A / 4 ≤ 2 * ‖∫ s : α, f s ∂ν‖ + c * ∫ s : α, G s ∂ν := by
  have h_re : Integrable (fun s : α ↦ (f s).re) ν := hf.re
  calc ν.real A / 4 ≤ 1 / 4 * ν.real {s : α | 1 / 4 ≤ ‖f s‖} := by
        linarith [(measureReal_mono hA (hf.measure_norm_ge_lt_top (by norm_num)).ne :
          ν.real A ≤ ν.real {s : α | 1 / 4 ≤ ‖f s‖})]
    _ ≤ ∫ s, ‖f s‖ ∂ν :=
        mul_meas_ge_le_integral_of_nonneg (.of_forall fun s ↦ norm_nonneg (f s)) hf.norm (1 / 4)
    _ ≤ ∫ s, 2 * (f s).re + c * G s ∂ν :=
        integral_mono hf.norm ((h_re.const_mul 2).add (hG.const_mul c)) h_le
    _ = 2 * (∫ s, f s ∂ν).re + c * ∫ s, G s ∂ν := by
        rw [integral_add (h_re.const_mul 2) (hG.const_mul c), integral_const_mul,
          integral_const_mul, show ∫ s, (f s).re ∂ν = (∫ s, f s ∂ν).re from integral_re hf]
    _ ≤ 2 * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by linarith [re_le_norm (∫ s, f s ∂ν)]

/-- If a square matrix `A` has `‖A - 1‖ ≤ 1` in the operator norm and `r ≥ 1`, then
`‖A‖ ≤ r + 1`. -/
lemma norm_le_add_one_of_norm_sub_one_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} {r : ℝ} (hr : 1 ≤ r) (hA : ‖A - 1‖ ≤ 1) : ‖A‖ ≤ r + 1 :=
  (norm_le_insert' A 1).trans (add_le_add (norm_one.trans_le hr) hA)

variable [MeasurableSpace S] [MeasurableMul S] (ν : Measure S) [ν.IsMulRightInvariant]

/-- The covering bound for two radii, for a right invariant measure `ν` on `S` and the `L²` operator
norm: for `J : S →* U(ζ)` with `ζ` indexed by `ι` and `β ≥ 10¹²`, the volume of `{‖J s‖ ≤ β + 1}` is
at most `β ^ (16 (card ι)²)` times that of `{‖J s - 1‖ ≤ (200 β⁵)⁻¹}`. -/
lemma measure_large_ball_le_pow_mul_small_ball {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ζ : ι → ℤˣ} (J : S →* USign ζ) (hβ : 10 ^ 12 ≤ β) :
    ν {s : S | ‖(J s : Matrix ι ι ℂ)‖ ≤ β + 1} ≤ ENNReal.ofReal (β ^ (16 * card ι ^ 2)) *
      ν {s : S | ‖(J s : Matrix ι ι ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹} := by
  have hβ16 : 16 ≤ β := le_trans (by norm_num) hβ
  have h_radii : 3 * (200 * β ^ 5) * (β + 1) ^ 2 ≤ β ^ 8 := by
    field_simp
    nlinarith
  have h_one : 1 ≤ 200 * β ^ 5 := by nlinarith [one_le_pow₀ (n := 5) (by linarith : 1 ≤ β)]
  simpa only [mul_one, ← pow_mul, ← mul_assoc, Nat.reduceMul] using
    measure_ball_le_covering ν J 1 h_one (by linarith) h_radii

/-- **Laplace's method.** Let `j : S →* U(ε) × U(η)` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`:
the weight of the lowest `K`-type of `l` is `0` at the indices `e (inl x)`, `x : X`, and decreases
in `[-3 B, -B]` elsewhere, that of `k` is nonnegative and `0` on the image of `τ`, the difference
`φ` of the two phases is additive and imaginary, and the image of `j` contains `U(X)`, placed in the
two factors by `e` and `τ`. Let the first component of `j` be proper and the second continuous, and
let `ν` be a right invariant measure on `S` that is finite on compact sets. Let the entries of the
Harish-Chandra parameters `l = 2λ`, `k` (doubled) be bounded by `L`, let `β ≥ 10¹²` bound
`card n + card m + L`, and let both have gap `500 · (dimension)³ + h` with
`h ≥ 10³⁰ ((card n + card m)² log β)³`. Then the function `θ = laplaceIntegrand` is integrable, and
the volume of the set of `s` at which both components of `j s` have operator norm at most `β + 1` is
at most `β ^ (20 (card n + card m)²) ‖∫ θ‖`. -/
theorem IsLaplaceDatum.laplace_method [TopologicalSpace S] [BorelSpace S]
    [IsFiniteMeasureOnCompacts ν] (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hj : IsProperMap fun s : S ↦ (j s).1) (hj' : Continuous fun s : S ↦ (j s).2)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hβ_le : card n + card m + L ≤ β)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h) :
    Integrable (l.laplaceIntegrand k j φ) ν ∧
    ν {s : S | ‖((j s).1 : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖((j s).2 : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (card n + card m) ^ 2) *
        ‖∫ s : S, l.laplaceIntegrand k j φ s ∂ν‖) := by
  -- Integrate the pointwise bounds (cone and decay) along the proper map `J : s ↦ g ⊕ g'`, where
  -- `j s = (g, g')`, and compare the volumes of a large and a small ball by covering.
  have hβ16 : 16 ≤ β := le_trans (by norm_num) hβ
  set N : ℕ := (card n + card m) ^ 2 with hN
  let J : S →* USign (Sum.elim ε η) := (U.sum (signMatrix_sum ε η)).comp j
  have hJ : IsProperMap J := isProperMap_sum hj hj'
  let Large : Set S := {s : S | ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖ ≤ β + 1}
  let UnitBall : Set S := {s | ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ 1}
  let Small : Set S := {s : S | ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹}
  let G (s : S) : ℝ := (2 / ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N)
  have h_decay_cone : ∀ s : S, ‖l.laplaceIntegrand k j φ s‖ ≤ G s ∧ ‖l.laplaceIntegrand k j φ s‖ ≤
      2 * (l.laplaceIntegrand k j φ s).re + 6 * β⁻¹ ^ (50 * N) * G s :=
    h_datum.norm_laplaceIntegrand_le_two_mul_re_add hl hk hB hl_le hk_le (by linarith) hβ_le hh hN
  -- The decay makes `laplaceIntegrand` integrable.
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)
  obtain ⟨hG_int, hG_le⟩ : Integrable G ν ∧ ∫ s, G s ∂ν ≤ 16 ^ (9 * N) * ν.real UnitBall := by
    simpa only [mul_one] using integral_decay_le ν hJ (c := 9 * N) (by rw [card_sum]; omega) 1
  have hθ_cont : Continuous (l.laplaceIntegrand k j φ) := by
    have hj_cont : Continuous fun s : S ↦ (j s).1 := hj.continuous
    obtain rfl : (fun s : S ↦ l.phase k (subOnePair j s)) = φ := funext h_datum.phase_eq
    fun_prop [laplaceIntegrand, phase]
  have hθ_int : Integrable (l.laplaceIntegrand k j φ) ν :=
    hG_int.mono' hθ_cont.aestronglyMeasurable (.of_forall fun s ↦ (h_decay_cone s).1)
  -- The covering bound compares the large ball with the small one, on which the integrand has
  -- norm at least `1 / 4`.
  have h_small_fin : ν Small ≠ ⊤ := measure_ball_ne_top_of_isProperMap ν hJ _
  have h_cover : ν Large ≤ ENNReal.ofReal (β ^ (16 * N)) * ν Small := by
    simpa only [card_sum] using measure_large_ball_le_pow_mul_small_ball ν J hβ
  have h_cover_real : ν.real Large ≤ β ^ (16 * N) * ν.real Small := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ β ^ (16 * N))] using
      ENNReal.toReal_mono (by finiteness) h_cover
  have h_large_fin : ν Large ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h_cover
  have h_int : ν.real Small / 4 ≤ 2 * ‖∫ s, l.laplaceIntegrand k j φ s ∂ν‖ +
      6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * ν.real Large) := by
    refine (measureReal_div_four_le ν hθ_int hG_int (fun s ↦ (h_decay_cone s).2) fun s hs ↦
      h_datum.one_div_four_le_norm_laplaceIntegrand hl hk hl_le hk_le hβ_le hs).trans ?_
    grw [hG_le, measureReal_mono (s₁ := UnitBall) (s₂ := Large)
      (fun s hs ↦ norm_le_add_one_of_norm_sub_one_le (by linarith) hs) h_large_fin]
  refine ⟨hθ_int, (measure_mono fun s hs ↦ ?_).trans <|
    (ENNReal.le_ofReal_iff_toReal_le h_large_fin (by positivity)).2 <|
      le_pow_mul_of_le hβ16 hN_pos measureReal_nonneg (norm_nonneg _) h_cover_real h_int⟩
  simpa [Large, J, norm_coe_sum_eq_max] using hs

end New.DiscreteSeries

end LaplaceMethod

end GrhPort1

-- Lib.General.Algebra.ResidueSums
section GrhPort2

/-!
# Sums of residues at simple real poles

This file computes sums of residues of rational functions whose denominator has simple real roots.
Let `p = nodal univ x` be the monic polynomial with the distinct roots `x i`. The residue of `F / p`
at `x i` is `F (x i) / p' (x i)`. This file also determines the sign of `p' (x i)` when the roots
are ordered.

## Main definitions and results

* `New.DiscreteSeries.sum_eval_div_eval_derivative_nodal` and
  `sum_eval_div_sub_mul_eval_derivative_nodal`: two sums of residues at simple poles.
* `New.DiscreteSeries.eval_derivative_nodal`: the derivative of `nodal univ x`, the monic
  polynomial with roots `x j`, at the root `x i` is the product of the `x i - x j` over `j ≠ i`.

## Relation to the literature

The residue sums rest on Lagrange interpolation.
-/

noncomputable section

section LagrangeWeights

open Finset Polynomial Lagrange

namespace New.DiscreteSeries

section Residues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {F : ℝ[X]}

/-- The derivative of `nodal univ x`, the monic polynomial with roots `x j`, at the root `x i` is
the product of the `x i - x j` over `j ≠ i`. -/
lemma eval_derivative_nodal (x : ι → ℝ) (i : ι) :
    (derivative (nodal univ x)).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal]

/-- Let `p = nodal univ x` be the monic polynomial with the distinct roots `x i` and let `F` be
monic of smaller degree. The residues `F (x i) / p' (x i)` of `F / p` add up to `1` if
`deg F + 1 = deg p` and to `0` otherwise. -/
theorem sum_eval_div_eval_derivative_nodal (hx : Function.Injective x) (hF : F.Monic)
    (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / (derivative (nodal univ x)).eval (x i) =
      if F.natDegree + 1 = Fintype.card ι then 1 else 0 := by
  -- By Lagrange's formula the sum is the coefficient of `F` in degree `deg p - 1`.
  simp_rw [eval_derivative_nodal]
  rw [← coeff_eq_sum hx.injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree)), card_univ]
  split_ifs with h_top
  · rw [← h_top, Nat.add_sub_cancel, hF.coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (by lia)

/-- Let `p = nodal univ x` have the distinct roots `x i`, let `deg F < deg p` and let `c` not be a
root. The residues of `F / ((t - c) p)` at the roots of `p` add up to minus the residue
`F (c) / p (c)` at the only other pole. -/
theorem sum_eval_div_sub_mul_eval_derivative_nodal (hx : Function.Injective x) {c : ℝ}
    (hc : ∀ i : ι, c ≠ x i) (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / ((x i - c) * (derivative (nodal univ x)).eval (x i)) =
      -(F.eval c / (nodal univ x).eval c) := by
  -- This is the barycentric form of Lagrange's formula for `F (c)`.
  have h_value : F.eval c = (nodal univ x).eval c *
      ∑ i : ι, nodalWeight univ x i * (c - x i)⁻¹ * F.eval (x i) := by
    rw [← eval_interpolate_not_at_node _ fun i _ ↦ hc i,
      ← eq_interpolate hx.injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree))]
  rw [h_value, mul_div_cancel_left₀ _ (eval_nodal_not_at_node fun i _ ↦ hc i), ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  grind [nodalWeight_eq_eval_derivative_nodal (mem_univ i)]

end Residues

section Signs

variable {M : ℕ} {x : Fin M → ℝ}

private lemma prod_erase_eq_prod_Ioi_mul_prod_Iio (f : Fin M → ℝ) (i : Fin M) :
    ∏ j ∈ univ.erase i, f j = (∏ j ∈ Ioi i, f j) * ∏ j ∈ Iio i, f j := by
  rw [← prod_disjUnion (disjoint_Ioi_Iio i), Ioi_disjUnion_Iio, compl_singleton]

/-- For decreasing roots `x 0 > x 1 > …` of `p = nodal univ x` the number `p' (x i)` has the sign
`(-1) ^ i`. -/
lemma derivative_nodal_sign_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  -- The factors `x i - x j` with `j < i` are negative, and those with `j > i` are positive.
  have h_split : (-1) ^ (i : ℕ) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Ioi i, (x i - x j)) * ∏ j ∈ Iio i, (x j - x i) := by
    rw [prod_erase_eq_prod_Ioi_mul_prod_Iio, ← Fin.card_Iio, mul_left_comm, ← prod_neg]
    simp_rw [neg_sub]
  rw [eval_derivative_nodal, h_split]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- For increasing roots `x 0 < … < x (M - 1)` of `p = nodal univ x` the number `p' (x i)` has the
sign `(-1) ^ (M - 1 - i)`. -/
lemma derivative_nodal_sign_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  -- The factors `x i - x j` with `j > i` are negative, and those with `j < i` are positive.
  have h_split : (-1) ^ (M - 1 - (i : ℕ)) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Ioi i, (x j - x i)) * ∏ j ∈ Iio i, (x i - x j) := by
    rw [prod_erase_eq_prod_Ioi_mul_prod_Iio, ← Fin.card_Ioi, ← mul_assoc, ← prod_neg]
    simp_rw [neg_sub]
  rw [eval_derivative_nodal, h_split]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

end Signs

end New.DiscreteSeries

end LagrangeWeights

end

end GrhPort2

-- New.Appendix.DiscreteSeries.Positions
section GrhPort3

/-!
# Positions of a smaller unitary group, and the two traces

A position of `U(η)` in `U(ε)` consists of independent vectors `v₁, …, v_{j₀}` and an isometry `i₀`
into their orthogonal complement. It is stationary for two weights `μ`, `μ'` if `μ` moves `v_j` to
`v_{j + 1}` for `j < j₀` and compresses to `μ'` on the image of `i₀`, and `i₀` is the identity on
the common coordinates `X`. For a matrix `Y` that lowers the flag of the `v_j` together with its
adjoint, and induces `Y'` on the image of `i₀`, we compute `tr Y - tr Y'` and `tr μ Y - tr μ' Y'`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix of the signs `ε i = ±1`, and `USign ε` its unitary group.
* `HCParam ε` consists of the integer vectors on `n`, used as doubled Harish-Chandra parameters
  `l = 2 λ`; `l.lowestKType` is the weight of the lowest `K`-type and `intDiagonal w` the diagonal
  matrix of a weight `w`.
* `l.phase k (Y, Y')` is `tr μ Y - tr μ' Y'` for the weights `μ`, `μ'` of the lowest `K`-types of
  `l` and `k`.
-/

noncomputable section

open Finset Matrix ComplexConjugate

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The adjoint `A†` of `A : (ℂ^m, η) → (ℂ^n, ε)` for the two hermitian forms. -/
def formAdjoint (ε : n → ℤˣ) (η : m → ℤˣ) (A : Matrix n m ℂ) : Matrix m n ℂ :=
  signMatrix η * Aᴴ * signMatrix ε

/-- The columns `v₁, …, v_{j₀ - 1}` of `v = (v₁, …, v_{j₀})`, where `j₀ = d + 1`. -/
def initCols {d : ℕ} (v : Matrix n (Fin (d + 1)) ℂ) : Matrix n (Fin d) ℂ :=
  v.submatrix id Fin.castSucc

/-- A position of `U(η)` in `U(ε)`, where the ranks differ by `2 j₀ - 1` and `j₀ = d + 1`. It
consists of independent vectors `v₁, …, v_{j₀}`, the columns of `v`, whose pairings for the form
`ε` vanish except that the pairing of `v_{j₀}` with itself is `±1`, and of an isometry `i₀` into
their orthogonal complement. -/
structure IsPosition (ε : n → ℤˣ) (η : m → ℤˣ) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop where
  /-- The ranks differ by `2 j₀ - 1`. -/
  card_eq : Fintype.card n = Fintype.card m + 2 * d + 1
  /-- The vectors `v₁, …, v_{j₀}` are independent. -/
  independent : LinearIndependent ℂ v.col
  /-- The product of `v_i` and `v_j` vanishes unless `i = j = j₀`. -/
  gram_eq_zero (a b : Fin (d + 1)) :
    a ≠ Fin.last d ∨ b ≠ Fin.last d → (vᴴ * signMatrix ε * v) a b = 0
  /-- The pairing of `v_{j₀}` with itself, which can be negative, is `±1`. -/
  gram_last_eq_sign : (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = 1 ∨
    (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = -1
  /-- The map `i₀` is an isometry. -/
  isometry : i₀ᴴ * signMatrix ε * i₀ = signMatrix η
  /-- The image of `i₀` is orthogonal to `v₁, …, v_{j₀}`. -/
  orthogonal : i₀ᴴ * signMatrix ε * v = 0

/-- Let `A_{≤ j}` be the span of the columns `v₁, …, v_j` of `v`. Then `Y` maps `A_{≤ j}` into
`A_{≤ j - 1}` for `j ≤ j₀ = d + 1`, and `σ` is the sum of the coefficients of `v_j` in
`Y v_{j + 1}` over `j < j₀`, which is determined by `Y` if the `v_j` are independent. -/
def LowersFlag (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (Y : Matrix n n ℂ) (σ : ℂ) : Prop :=
  ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ,
    (∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N a b = 0) ∧
    Y * v = initCols v * N ∧
    ∑ a : Fin d, N a a.succ = σ

/-- `Y` acts by `Y'` on the image of `i₀`, modulo the span `A_{≤ j₀ - 1}` of `v₁, …, v_{j₀ - 1}`. -/
def InducesOn (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ) (Y : Matrix n n ℂ)
    (Y' : Matrix m m ℂ) : Prop :=
  ∃ C : Matrix (Fin d) m ℂ, Y * i₀ = i₀ * Y' + initCols v * C

/-- A stationary position. Let `μ`, `μ'` be the weights of the lowest `K`-types of `l`, `k`, as
diagonal matrices. Then `μ` moves `v_j` to `v_{j + 1}` for `j < j₀` and compresses to `μ'`, and `i₀`
is the identity on `ℂ^X`, where `e` and `e'` place `X` among the coordinates `n` and `m`. -/
structure IsStationary {ε : n → ℤˣ} {η : m → ℤˣ} (l : HCParam ε) (k : HCParam η) {L L' : ℕ}
    (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop extends IsPosition ε η d v i₀ where
  /-- `μ v_j = v_{j + 1}` for `j < j₀`. -/
  shift : intDiagonal l.lowestKType * initCols v = v.submatrix id Fin.succ
  /-- `i₀† μ i₀ = μ'`. -/
  adjoint_weight_mul_eq : formAdjoint ε η i₀ * intDiagonal l.lowestKType * i₀ = intDiagonal
    k.lowestKType
  /-- `i₀ = 1` on `ℂ^X`. -/
  apply_inl (i : n) (x : X) : i₀ i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0

variable {ε : n → ℤˣ} {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

section Adjoint

/-- The adjoint for the forms reverses products: `(A A')† = A'† A†`. -/
lemma formAdjoint_mul {p : Type} [Fintype p] {κ : p → ℤˣ} [DecidableEq p] (A : Matrix n m ℂ)
    (A' : Matrix m p ℂ) : formAdjoint ε κ (A * A') = formAdjoint η κ A' * formAdjoint ε η A := by
  simp only [formAdjoint, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signMatrix η) (signMatrix η), signMatrix_mul_self, Matrix.one_mul]

lemma formAdjoint_sub (A A' : Matrix n m ℂ) :
    formAdjoint ε η (A - A') = formAdjoint ε η A - formAdjoint ε η A' := by
  simp only [formAdjoint, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma formAdjoint_formAdjoint (A : Matrix n m ℂ) : formAdjoint η ε (formAdjoint ε η A) = A := by
  simp [formAdjoint, conjTranspose_mul, IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc,
    signMatrix_mul_self, ← Matrix.mul_assoc (signMatrix ε) (signMatrix ε)]

lemma trace_formAdjoint (Y : Matrix n n ℂ) : (formAdjoint ε ε Y).trace = conj Y.trace := by
  rw [formAdjoint, trace_mul_cycle, signMatrix_mul_self, Matrix.one_mul, trace_conjTranspose,
    starRingEnd_apply]

lemma formAdjoint_intDiagonal (w : n → ℤ) : formAdjoint ε ε (intDiagonal w) = intDiagonal w := by
  have h_comm : signMatrix ε * (intDiagonal w)ᴴ = intDiagonal w * signMatrix ε := by
    simp [signMatrix, diagonal_conjTranspose, mul_comm]
  rw [formAdjoint, h_comm, Matrix.mul_assoc, signMatrix_mul_self, Matrix.mul_one]

lemma formAdjoint_one : formAdjoint ε ε (1 : Matrix n n ℂ) = 1 := by
  rw [formAdjoint, conjTranspose_one, Matrix.mul_one, signMatrix_mul_self]

/-- On the group `U(ε)` the adjoint for the form is the inverse. -/
lemma formAdjoint_val (g : USign ε) :
    formAdjoint ε ε ((g : GL n ℂ) : Matrix n n ℂ) = ((g⁻¹ : USign ε) : Matrix n n ℂ) :=
  (U.coe_inv IsHermitianInvolution.mul_self g).symm

/-- For `g` in `U(ε)` the adjoint of `g - 1` is `g⁻¹ - 1`. -/
lemma formAdjoint_sub_one (g : USign ε) :
    formAdjoint ε ε (((g : GL n ℂ) : Matrix n n ℂ) - 1) =
      ((g⁻¹ : USign ε) : Matrix n n ℂ) - 1 := by
  rw [formAdjoint_sub, formAdjoint_val, formAdjoint_one]

/-- A map `A` with `A† A = 1` is an isometry. -/
lemma isometry_of_formAdjoint_mul_self {A : Matrix n m ℂ} (hA : formAdjoint ε η A * A = 1) :
    Aᴴ * signMatrix ε * A = signMatrix η := by
  simpa [formAdjoint, ← Matrix.mul_assoc, signMatrix_mul_self] using
    congrArg (signMatrix η * ·) hA

/-- Let `τ` take values among the coordinates of sign `+1`. Then the adjoint for the forms `ε` and
`1` of the matrix with columns the standard vectors at `τ x` is its usual adjoint. -/
lemma formAdjoint_inclMatrix [Fintype X] [DecidableEq X] {τ : X → n} (hτ : ∀ x : X, ε (τ x) = 1) :
    formAdjoint ε 1 (inclMatrix ℂ τ) = (inclMatrix ℂ τ)ᴴ := by
  ext x i
  rcases eq_or_ne i (τ x) with rfl | hi
  · simp [formAdjoint, signMatrix, inclMatrix, Matrix.one_apply, id_eq, hτ]
  · simp [formAdjoint, signMatrix, inclMatrix, id_eq, hi, hi.symm]

end Adjoint

namespace IsPosition

lemma formAdjoint_mul_self (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * i₀ = 1 := by
  simpa [formAdjoint, Matrix.mul_assoc, signMatrix_mul_self] using
    congrArg (signMatrix η * ·) hP.isometry

lemma formAdjoint_mul_vec (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * v = 0 := by
  simpa [formAdjoint, Matrix.mul_assoc] using congrArg (signMatrix η * ·) hP.orthogonal

lemma vec_orthogonal (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * i₀ = 0 := by
  simpa [IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc] using
    congrArg conjTranspose hP.orthogonal

lemma initCols_orthogonal (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * i₀ = 0 :=
  show (vᴴ * signMatrix ε * i₀).submatrix Fin.castSucc id = 0 by simp [hP.vec_orthogonal]

/-- In a position (`hP : IsPosition ε η d v i₀`), the span of all the columns of `v` is orthogonal,
for the form `ε`, to the span of its first `d` columns `initCols v`:
`vᴴ * signMatrix ε * initCols v = 0`. -/
lemma orthogonal_initCols (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * initCols v = 0 :=
  Matrix.ext fun a b ↦ hP.gram_eq_zero a b.castSucc (Or.inr b.castSucc_ne_last)

/-- In a position (`hP : IsPosition ε η d v i₀`), the span of the first `d` columns `initCols v` of
`v` is orthogonal, for the form `ε`, to the span of all the columns of `v`:
`(initCols v)ᴴ * signMatrix ε * v = 0`. -/
lemma initCols_isotropic (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * v = 0 :=
  Matrix.ext fun a b ↦ hP.gram_eq_zero a.castSucc b (Or.inl a.castSucc_ne_last)

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent, and `i₀` is an isometry into their orthogonal complement for the
forms with signs `η` and `ε`. Then some matrix `Z` gives coordinates along all the `v_j` and
vanishes on the image of `i₀`: it satisfies `Z i₀ = 0` and `Z v = 1`. -/
lemma exists_mul_eq_zero_and_mul_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin (d + 1)) n ℂ, Z * i₀ = 0 ∧ Z * v = 1 := by
  obtain ⟨T, hT⟩ : HasLeftInv v := .of_ker_le_bot
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 hP.independent) : v.mulVecLin.ker = ⊥).le
  -- Project away from the image of `i₀` first.
  refine ⟨T * (1 - i₀ * formAdjoint ε η i₀), ?_, ?_⟩
  · simp [Matrix.mul_assoc, Matrix.sub_mul, hP.formAdjoint_mul_self]
  · simp [Matrix.mul_assoc, Matrix.sub_mul, hP.formAdjoint_mul_vec, hT]

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent, and `i₀` is an isometry into their orthogonal complement for the
forms with signs `η` and `ε`. Then some matrix `Z` gives coordinates along the first `j₀ - 1` of
these vectors, the columns of `initCols v`, and vanishes on the image of `i₀`. -/
lemma exists_mul_eq_zero_and_mul_initCols_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 := by
  obtain ⟨Z, hZ_zero, hZ_one⟩ := hP.exists_mul_eq_zero_and_mul_eq_one
  refine ⟨Z.submatrix Fin.castSucc id, congrArg (·.submatrix Fin.castSucc id) hZ_zero, ?_⟩
  show (Z * v).submatrix Fin.castSucc Fin.castSucc = 1
  rw [hZ_one, submatrix_one _ (Fin.castSucc_injective d)]

/-- The columns of `i₀` and the vectors `v₁, …, v_{j₀}` of a position are independent. -/
lemma hasLeftInv (hP : IsPosition ε η d v i₀) : HasLeftInv (fromCols i₀ v) := by
  obtain ⟨Z, hZ_zero, hZ_one⟩ := hP.exists_mul_eq_zero_and_mul_eq_one
  exact ⟨fromRows (formAdjoint ε η i₀) Z, by
    simp [hP.formAdjoint_mul_self, hP.formAdjoint_mul_vec, hZ_zero, hZ_one]⟩

/-- Let `(v, i₀)` be a position of `U(η)` in `U(ε)` (`IsPosition`): the columns `v₁, …, v_{j₀}` of
`v`, where `j₀ = d + 1`, are independent, their pairings for the form with signs `ε` vanish except
that of `v_{j₀}` with itself, which is `±1`, and `i₀` is an isometry into their orthogonal
complement. Let `A` be the span of `v₁, …, v_{j₀ - 1}`, the columns of `initCols v`. If the columns
of `M` are orthogonal to `A`, then they are linear combinations, with coefficient matrix `T`, of
the columns of `i₀` and of `v`. -/
lemma exists_eq_of_orthogonal (hP : IsPosition ε η d v i₀) {p : Type} {M : Matrix n p ℂ}
    (hM : (initCols v)ᴴ * signMatrix ε * M = 0) :
    ∃ T : Matrix (m ⊕ Fin (d + 1)) p ℂ, M = fromCols i₀ v * T := by
  -- The span of the columns lies in the kernel of the pairing with `A`, and the dimensions agree.
  obtain ⟨W, hW⟩ : ∃ W : Matrix (m ⊕ Fin (d + 1)) n ℂ, W * fromCols i₀ v = 1 := hP.hasLeftInv
  obtain ⟨Z, -, hZ⟩ : ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 :=
    hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  set combination : (m ⊕ Fin (d + 1) → ℂ) →ₗ[ℂ] n → ℂ := (fromCols i₀ v).mulVecLin
  set pairing : (n → ℂ) →ₗ[ℂ] Fin d → ℂ := ((initCols v)ᴴ * signMatrix ε).mulVecLin
  have h_inj : Function.Injective combination :=
    Function.LeftInverse.injective (g := W.mulVec) fun x ↦ by
      rw [mulVecLin_apply, mulVec_mulVec, hW, one_mulVec]
  have h_right : (initCols v)ᴴ * signMatrix ε * (signMatrix ε * Zᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (signMatrix ε), signMatrix_mul_self, Matrix.one_mul,
      ← conjTranspose_mul, hZ, conjTranspose_one]
  have h_surj : Function.Surjective pairing :=
    Function.RightInverse.surjective (g := (signMatrix ε * Zᴴ).mulVec) fun x ↦ by
      rw [mulVecLin_apply, mulVec_mulVec, h_right, one_mulVec]
  have h_eq : LinearMap.range combination = LinearMap.ker pairing := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, mul_fromCols, hP.initCols_orthogonal,
        hP.initCols_isotropic, fromCols_zero, mulVecLin_zero]
    · have h_combination_rank :
          Module.finrank ℂ (LinearMap.range combination) = Fintype.card m + (d + 1) := by
        simp [LinearMap.finrank_range_of_inj h_inj]
      have h_pairing_rank : Module.finrank ℂ (LinearMap.range pairing) = d := by
        rw [LinearMap.range_eq_top.2 h_surj, finrank_top, Module.finrank_fin_fun]
      have h_rank : d + Module.finrank ℂ (LinearMap.ker pairing) = Fintype.card m + 2 * d + 1 := by
        simpa [h_pairing_rank, hP.card_eq] using pairing.finrank_range_add_finrank_ker
      omega
  have h_col (j : p) : ∃ x : m ⊕ Fin (d + 1) → ℂ, combination x = Mᵀ j := by
    rw [← LinearMap.mem_range, h_eq, LinearMap.mem_ker]
    exact funext fun a ↦ congrFun₂ hM a j
  choose T hT using h_col
  exact ⟨(of T)ᵀ, Matrix.ext fun i j ↦ (congrFun (hT j) i).symm⟩

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`, except that of
`v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let `Y` map the
span of the `v_j` into `A`, the span of the first `j₀ - 1` of them (the columns of `initCols v`),
with matrix `N`, and let it act by `Y'` on the image of `i₀` modulo `A` (`InducesOn`). If `M`
vanishes on `A` and has its image in the orthogonal complement of `A`, then
`tr M Y = tr (i₀† M i₀) Y'`, with `i₀†` the adjoint for the two forms. -/
lemma trace_mul_eq_of_mul_initCols_eq_zero (hP : IsPosition ε η d v i₀) {M Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {N : Matrix (Fin d) (Fin (d + 1)) ℂ} (hN : Y * v = initCols v * N)
    (hY' : InducesOn d v i₀ Y Y') (h_ker : M * initCols v = 0)
    (h_range : (initCols v)ᴴ * signMatrix ε * M = 0) :
    (M * Y).trace = (formAdjoint ε η i₀ * M * i₀ * Y').trace := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin d) m ℂ, Y * i₀ = i₀ * Y' + initCols v * C := hY'
  obtain ⟨W, hW⟩ := hP.hasLeftInv
  -- `T` gives the coordinates of the columns of `M` along `i₀` and `v₁, …, v_{j₀}`.
  obtain ⟨T, rfl⟩ : ∃ T : Matrix (m ⊕ Fin (d + 1)) n ℂ, M = fromCols i₀ v * T :=
    hP.exists_eq_of_orthogonal h_range
  have hT_coord : T = W * (fromCols i₀ v * T) := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hT_ker : T * initCols v = 0 := by
    rw [hT_coord, Matrix.mul_assoc, h_ker, Matrix.mul_zero]
  have hT_top : formAdjoint ε η i₀ * (fromCols i₀ v * T) = toRows₁ T := by
    rw [← Matrix.mul_assoc, mul_fromCols, hP.formAdjoint_mul_self, hP.formAdjoint_mul_vec,
      ← fromRows_toRows T, fromCols_mul_fromRows]
    simp
  have h_blocks : T * (Y * fromCols i₀ v) = fromCols (T * i₀ * Y') 0 := by
    rw [mul_fromCols, hN, hC, mul_fromCols]
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hT_ker]
  calc (fromCols i₀ v * T * Y).trace = (T * (Y * fromCols i₀ v)).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = (toRows₁ T * i₀ * Y').trace := by
        rw [h_blocks]
        simp [trace, Fintype.sum_sum_type, Matrix.mul_apply]
    _ = (formAdjoint ε η i₀ * (fromCols i₀ v * T) * i₀ * Y').trace := by rw [hT_top]

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`, except that of
`v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let `i₀†` be its
adjoint for the two forms, and let `μ` be self-adjoint and send each `v_j`, for `j < j₀`, to
`v_{t j}`, where `t` is any map of indices. Let `Y` and its adjoint `Y†` map the span of all the
`v_j` into the span `A` of the first `j₀ - 1` of them, with the matrices `N` and `N'`, and let
`Y` act by `Y'` on the image of `i₀` modulo `A` (`InducesOn`). Then
`tr μ Y = tr (i₀† μ i₀) Y' + ∑ N j (t j) + conj (∑ N' j (t j))`. The terms come from a split of
`μ` into a self-adjoint rest that vanishes on `A`, its part `μ₁` on `A`, and the adjoint of
`μ₁`. -/
lemma trace_mul_eq_trace_add_sum_of_inducesOn (hP : IsPosition ε η d v i₀) {μ Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {t : Fin d → Fin (d + 1)} {N N' : Matrix (Fin d) (Fin (d + 1)) ℂ}
    (hμ : formAdjoint ε ε μ = μ) (ht : μ * initCols v = v.submatrix id t)
    (hY' : InducesOn d v i₀ Y Y') (hN : Y * v = initCols v * N)
    (hN' : formAdjoint ε ε Y * v = initCols v * N') :
    (μ * Y).trace = (formAdjoint ε η i₀ * μ * i₀ * Y').trace + ∑ a : Fin d, N a (t a) +
      conj (∑ a : Fin d, N' a (t a)) := by
  obtain ⟨Z, hZ_zero, hZ_one⟩ : ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 :=
    hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  -- `μ₁` is `μ` on `A` and `0` on a complement of `A` that contains the image of `i₀`.
  set μ₁ : Matrix n n ℂ := μ * initCols v * Z with hμ₁
  have h_on_flag : μ₁ * initCols v = μ * initCols v := by simp [hμ₁, Matrix.mul_assoc, hZ_one]
  have h_on_range : μ₁ * i₀ = 0 := by simp [hμ₁, Matrix.mul_assoc, hZ_zero]
  -- The image of `μ₁` lies in `A_{≤ j₀}`, so `μ₁†` vanishes on `A` and on the image of `i₀`.
  have h_adj_zero {p : Type} {A : Matrix n p ℂ} (hA : vᴴ * signMatrix ε * A = 0) :
      formAdjoint ε ε μ₁ * A = 0 := by
    have h_zero : (v.submatrix id t)ᴴ * signMatrix ε * A = 0 := congrArg (·.submatrix t id) hA
    simp only [Matrix.mul_assoc] at h_zero
    simp only [formAdjoint, hμ₁, ht, conjTranspose_mul, Matrix.mul_assoc, h_zero, Matrix.mul_zero]
  have h_adj_flag : formAdjoint ε ε μ₁ * initCols v = 0 := h_adj_zero hP.orthogonal_initCols
  have h_adj_range : formAdjoint ε ε μ₁ * i₀ = 0 := h_adj_zero hP.vec_orthogonal
  -- The rest is self-adjoint and vanishes on `A`, so its image is orthogonal to `A`.
  set M : Matrix n n ℂ := μ - μ₁ - formAdjoint ε ε μ₁ with hM
  have hM_adj : formAdjoint ε ε M = M := by
    rw [hM, formAdjoint_sub, formAdjoint_sub, formAdjoint_formAdjoint, hμ, sub_right_comm]
  have hM_ker : M * initCols v = 0 := by simp [hM, Matrix.sub_mul, h_on_flag, h_adj_flag]
  have hM_range : (initCols v)ᴴ * signMatrix ε * M = 0 := by
    rw [← hM_adj, formAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (signMatrix ε) (signMatrix ε), signMatrix_mul_self]
    simp [← conjTranspose_mul, hM_ker]
  have hM_on_range : M * i₀ = μ * i₀ := by simp [hM, Matrix.sub_mul, h_on_range, h_adj_range]
  have h_middle : (M * Y).trace = (formAdjoint ε η i₀ * μ * i₀ * Y').trace := by
    rw [hP.trace_mul_eq_of_mul_initCols_eq_zero hN hY' hM_ker hM_range, Matrix.mul_assoc _ M,
      hM_on_range, ← Matrix.mul_assoc]
  -- `Y μ₁` sends `v_j` to `Y v_{t j}` and vanishes on the complement.
  have h_trace_μ₁_mul {Y₀ : Matrix n n ℂ} {N₀ : Matrix (Fin d) (Fin (d + 1)) ℂ}
      (hN₀ : Y₀ * v = initCols v * N₀) : (μ₁ * Y₀).trace = ∑ a : Fin d, N₀ a (t a) := by
    have h_cols : Y₀ * v.submatrix id t = initCols v * N₀.submatrix id t :=
      congrArg (·.submatrix id t) hN₀
    calc (μ₁ * Y₀).trace = (initCols v * N₀.submatrix id t * Z).trace := by
          rw [trace_mul_comm, hμ₁, ht, ← Matrix.mul_assoc, h_cols]
      _ = (N₀.submatrix id t).trace := by rw [trace_mul_cycle, hZ_one, Matrix.one_mul]
      _ = ∑ a : Fin d, N₀ a (t a) := rfl
  have h_trace_adjoint_mul :
      (formAdjoint ε ε μ₁ * Y).trace = conj (∑ a : Fin d, N' a (t a)) := by
    rw [← h_trace_μ₁_mul hN', ← trace_formAdjoint (ε := ε), formAdjoint_mul (η := ε),
      formAdjoint_formAdjoint, trace_mul_comm]
  rw [← h_middle, ← h_trace_μ₁_mul hN, ← h_trace_adjoint_mul, hM, Matrix.sub_mul, Matrix.sub_mul,
    trace_sub, trace_sub]
  ring

/-- Let `(v, i₀)` be a position (`IsPosition`); only the independence of the columns
`v₁, …, v_{j₀}` of `v`, where `j₀ = d + 1`, matters here. Let `Y` lower their flag
(`LowersFlag`): it sends `v₁` to `0` and each `v_{j + 1}` into the span of `v₁, …, v_j`. Then the
sum `σ` of the coefficients of `v_j` in `Y v_{j + 1}` is determined by `Y`. -/
lemma lowersFlag_unique (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {σ σ' : ℂ}
    (hσ : LowersFlag d v Y σ) (hσ' : LowersFlag d v Y σ') : σ = σ' := by
  obtain ⟨N, -, hN, rfl⟩ := hσ
  obtain ⟨N', -, hN', rfl⟩ := hσ'
  obtain ⟨Z, -, hZ⟩ := hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  have h_eq : N = N' :=
    calc N = Z * (initCols v * N) := by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
      _ = Z * (initCols v * N') := by rw [← hN, hN']
      _ = N' := by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  rw [h_eq]

end IsPosition

/-- Let `g₁ - 1` and `g₂ - 1` lower the flag of the columns `v₁, …, v_{d + 1}` of `v`
(`LowersFlag`): they send `v₁` to `0` and each `v_{j + 1}` into the span of `v₁, …, v_j`, and the
coefficients of `v_j` in the images of the `v_{j + 1}` add up to `σ₁` and to `σ₂`. Then
`g₁ g₂ - 1` lowers the flag with sum `σ₁ + σ₂`, as `(g₁ - 1) (g₂ - 1)` lowers it by two steps. -/
lemma LowersFlag.mul {g₁ g₂ : Matrix n n ℂ} {σ₁ σ₂ : ℂ} (h₁ : LowersFlag d v (g₁ - 1) σ₁)
    (h₂ : LowersFlag d v (g₂ - 1) σ₂) : LowersFlag d v (g₁ * g₂ - 1) (σ₁ + σ₂) := by
  have h_prod : g₁ * g₂ - 1 = g₁ - 1 + (g₂ - 1) + (g₁ - 1) * (g₂ - 1) := by noncomm_ring
  rw [h_prod]
  generalize g₁ - 1 = Y₁, g₂ - 1 = Y₂ at h₁ h₂ ⊢
  obtain ⟨N₁, hN₁_tri, hN₁, rfl⟩ := h₁
  obtain ⟨N₂, hN₂_tri, hN₂, rfl⟩ := h₂
  have h_two_steps (a : Fin d) (b : Fin (d + 1)) (hba : b.val ≤ a.val + 1) :
      (N₁.submatrix id Fin.castSucc * N₂) a b = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun (t : Fin d) _ ↦ mul_eq_zero.2 ?_
    exact (le_or_gt t.val a.val).imp (hN₁_tri a t.castSucc) fun hat ↦ hN₂_tri t b (by omega)
  have hN₁_init : Y₁ * initCols v = initCols v * N₁.submatrix id Fin.castSucc :=
    congrArg (·.submatrix id Fin.castSucc) hN₁
  refine ⟨N₁ + N₂ + N₁.submatrix id Fin.castSucc * N₂, fun a b hba ↦ ?_, ?_, ?_⟩
  · simp [hN₁_tri a b hba, hN₂_tri a b hba, h_two_steps a b (by omega)]
  · show (Y₁ + Y₂ + Y₁ * Y₂) * v =
      initCols v * (N₁ + N₂ + N₁.submatrix id Fin.castSucc * N₂)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hN₁, hN₂]
    rw [← Matrix.mul_assoc, hN₁_init, Matrix.mul_assoc]
  · -- The product term vanishes next to the diagonal.
    simp [sum_add_distrib, h_two_steps]

variable {l : HCParam ε} {k : HCParam η} {L L' : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m}

/-- In a stationary position `(v, i₀)` for the parameters `l` and `k` let `μ` be the weight of the
lowest `K`-type of `l`, as a diagonal matrix. Then `μ ^ a v₁ = v_{a + 1}` for `a < j₀ = d + 1`. -/
lemma IsStationary.pow_mulVec_col_zero (hP : IsStationary l k e e' d v i₀) (a : Fin (d + 1)) :
    intDiagonal l.lowestKType ^ a.val *ᵥ v.col 0 = v.col a := by
  induction a using Fin.induction with
  | zero => simp
  | succ a ih =>
    rw [Fin.val_succ, pow_succ', ← mulVec_mulVec, ← Fin.val_castSucc, ih]
    exact congrArg (·.col a) hP.shift

/-- Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of `U(ε)` and `k` of
`U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position (`IsStationary`): a position in
which `μ v_j = v_{j + 1}` for `j < j₀ = d + 1`, and `i₀† μ i₀ = μ'`. If `a + b ≤ 2 d`, the pairing
of `μ ^ a v₁` and `μ ^ b v₁` for the hermitian form with signs `ε` is the pairing of `v_{j₀}` with
itself (which is `±1`) if `a + b = 2 d`, and `0` otherwise. -/
lemma IsStationary.gram_pow_mulVec (hP : IsStationary l k e e' d v i₀) {a b : ℕ}
    (hab : a + b ≤ 2 * d) :
    star (intDiagonal l.lowestKType ^ a *ᵥ v.col 0) ⬝ᵥ
        signMatrix ε *ᵥ intDiagonal l.lowestKType ^ b *ᵥ v.col 0 =
      if a + b = 2 * d then (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) else 0 := by
  -- As `μ` is self-adjoint, the product depends only on `a + b`.
  set μ : Matrix n n ℂ := intDiagonal l.lowestKType with hμ
  have h_gram_eq_pow_add (a b : ℕ) :
      star (μ ^ a *ᵥ v.col 0) ⬝ᵥ signMatrix ε *ᵥ μ ^ b *ᵥ v.col 0 =
      star (v.col 0) ⬝ᵥ (signMatrix ε * μ ^ (a + b)) *ᵥ v.col 0 := by
    have h_adj : (μ ^ a)ᴴ * signMatrix ε = signMatrix ε * μ ^ a := by
      simp [hμ, signMatrix, diagonal_pow, diagonal_conjTranspose, mul_comm]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h_adj, pow_add,
      Matrix.mul_assoc]
  -- Write `a + b = a' + b'` with `a', b' ≤ d`; then the product is that of two of the `v_j`.
  obtain ⟨a', b', h_split⟩ : ∃ a' b' : Fin (d + 1), a + b = a'.val + b'.val :=
    ⟨⟨min (a + b) d, by omega⟩, ⟨a + b - min (a + b) d, by omega⟩, by simp⟩
  have h_gram : star (v.col a') ⬝ᵥ signMatrix ε *ᵥ v.col b' = (vᴴ * signMatrix ε * v) a' b' :=
    (congrFun₂ (Matrix.mul_assoc vᴴ (signMatrix ε) v) a' b').symm
  rw [h_gram_eq_pow_add, h_split, ← h_gram_eq_pow_add, hP.pow_mulVec_col_zero,
    hP.pow_mulVec_col_zero, h_gram]
  split_ifs with h_eq
  · rw [Fin.eq_last_of_not_lt (i := a') (by omega), Fin.eq_last_of_not_lt (i := b') (by omega)]
  · exact hP.gram_eq_zero a' b' (by grind)

/-- Let `(v, i₀)` be a position of `U(η)` in `U(ε)` (`IsPosition`): the columns `v₁, …, v_{j₀}` of
`v`, where `j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`,
except that of `v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let
`Y` and its adjoint `Y†` for the form lower the flag of the `v_j` (`LowersFlag`: each `v_j` goes
into the span of the earlier ones), and let `Y` act by `Y'` on the image of `i₀` modulo the span of
`v₁, …, v_{j₀ - 1}` (`InducesOn`). Then `tr Y = tr Y'`. -/
lemma IsPosition.trace_eq (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {Y' : Matrix m m ℂ}
    {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : Y.trace = Y'.trace := by
  obtain ⟨N, hN_tri, hN, -⟩ := hY
  obtain ⟨N', hN'_tri, hN', -⟩ := hYadj
  -- Split the identity, which keeps each `v_j`: the three terms are the traces of `Y` on `A^⊥ / A`,
  -- on `A = A_{≤ j₀ - 1}` and on `ℂ^n / A^⊥`. The last two vanish, as `Y`, `Y†` lower the flag.
  have h_split : ((1 : Matrix n n ℂ) * Y).trace =
      (formAdjoint ε η i₀ * (1 : Matrix n n ℂ) * i₀ * Y').trace +
        ∑ a : Fin d, N a a.castSucc + conj (∑ a : Fin d, N' a a.castSucc) :=
    hP.trace_mul_eq_trace_add_sum_of_inducesOn formAdjoint_one (Matrix.one_mul (initCols v)) hY' hN
      hN'
  have hN_diag (a : Fin d) : N a a.castSucc = 0 := hN_tri a a.castSucc le_rfl
  have hN'_diag (a : Fin d) : N' a a.castSucc = 0 := hN'_tri a a.castSucc le_rfl
  simpa [hP.formAdjoint_mul_self, hN_diag, hN'_diag] using h_split

/-- Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of `U(ε)` and `k` of
`U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position (`IsStationary`): a position in
which `μ v_j = v_{j + 1}` for `j < j₀ = d + 1`, and `i₀† μ i₀ = μ'`. Let `Y` and its adjoint `Y†`
lower the flag of the `v_j` (`LowersFlag`), with sums `σ` and `σ'` of the coefficients next to the
diagonal, and let `Y` act by `Y'` on the image of `i₀` modulo the span of `v₁, …, v_{j₀ - 1}`
(`InducesOn`). Then the phase `l.phase k (Y, Y') = tr μ Y - tr μ' Y'` equals `σ + conj σ'`. -/
lemma IsStationary.phase_eq (hP : IsStationary l k e e' d v i₀) {Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : l.phase k (Y, Y') = σ + conj σ' := by
  obtain ⟨N, -, hN, hσ⟩ := hY
  obtain ⟨N', -, hN', hσ'⟩ := hYadj
  -- The weight moves `v_j` to `v_{j + 1}`.
  have h_split : (intDiagonal l.lowestKType * Y).trace =
      (formAdjoint ε η i₀ * intDiagonal l.lowestKType * i₀ * Y').trace +
        ∑ a : Fin d, N a a.succ + conj (∑ a : Fin d, N' a a.succ) :=
    hP.trace_mul_eq_trace_add_sum_of_inducesOn (formAdjoint_intDiagonal l.lowestKType) hP.shift hY'
      hN hN'
  rw [HCParam.phase, h_split, hP.adjoint_weight_mul_eq, hσ, hσ']
  ring

/-- **Two traces.** Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of
`U(ε)` and `k` of `U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position
(`IsStationary`): the columns `v₁, …, v_{j₀}` of `v`, where `j₀ = d + 1`, and an isometry `i₀`
into their orthogonal complement, with `μ v_j = v_{j + 1}` for `j < j₀` and `i₀† μ i₀ = μ'`. Let
`Y` and its adjoint `Y†` lower the flag of the `v_j` (`LowersFlag`), with sums `σ` and `σ'` of the
coefficients next to the diagonal, and let `Y` induce `Y'` on the image of `i₀` modulo the span of
`v₁, …, v_{j₀ - 1}` (`InducesOn`). Then `Y` and `Y'` have the same trace, and the phase
`tr μ Y - tr μ' Y'` is `σ + conj σ'`. -/
theorem IsStationary.trace_eq_and_phase_eq (hP : IsStationary l k e e' d v i₀) {Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') :
    Y.trace = Y'.trace ∧ l.phase k (Y, Y') = σ + conj σ' :=
  ⟨hP.trace_eq hY hY' hYadj, hP.phase_eq hY hY' hYadj⟩

end New.DiscreteSeries

end

end GrhPort3

-- New.Appendix.DiscreteSeries.StationaryPosition
section GrhPort4

/-!
# The stationary position

For weights `μ` and `μ'` on opposite sides of `0`, with alternating signs on each side, there is a
position `(v, i₀)` in which `μ` moves each vector `v_j` to `v_{j + 1}` for `j < j₀`, where
`j₀ = d + 1` is the number of vectors, and `i₀` compresses `μ` to `μ'`
(`IsSteep.exists_isStationary`). The weight `μ` is realized as multiplication by `t` on
polynomials, and the form as a sum of residues.

Throughout, `p = nodal univ μ` and `q = nodal univ μ'` are the monic polynomials with the roots
`μ i` and `μ' j`, and `q_j = nodal (univ.erase j) μ'` is `q / (t - μ' j)`. The roots are indexed
from `0`, the vectors `v₁, …, v_{j₀}` from `1`. The vector `polyVec μ μ' F` is written `[F]`, and
`alternatingSignForm x y` is written `⟨x, y⟩`.

Notions from other files:

* `l.lowestKType`: the highest weight of the lowest `K`-type for the doubled Harish-Chandra
  parameter `l = 2 λ : HCParam ε`, a vector of integers; `intDiagonal` turns it into a diagonal
  matrix.
* `IsSteep l B e`: on `X` the signs `ε` are `+1` and that weight is `0`; on `Fin L` the signs
  are `+, -, …` and the weight decreases strictly in `[-3 B, -B]`.
* `IsPosition ε η d v i₀`: the ranks differ by `2 d + 1`, the columns of `v` are independent, their
  products vanish except that the last column has norm `±1`, and `i₀` is an isometry into their
  orthogonal complement.
* `signMatrix ε` is the diagonal matrix of the signs `ε`, and `formAdjoint ε η A` is the adjoint
  `A†` for the hermitian forms with the signs `ε` and `η`.
-/

noncomputable section

open Finset Lagrange

namespace New.DiscreteSeries

section Polynomials

open Polynomial

variable {L L' d : ℕ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ} {D : ℝ}

/-- The reals `μ 0 > μ 1 > …`, the roots of `p = nodal univ μ`, lie below the reals
`μ' 0 < μ' 1 < …`, the roots of `q = nodal univ μ'`. -/
structure AreOppositeNodes (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) : Prop where
  /-- The roots of `p` decrease. -/
  strictAnti : StrictAnti μ
  /-- The roots of `q` increase. -/
  strictMono : StrictMono μ'
  /-- Each root of `p` is below each root of `q`. -/
  lt (i : Fin L) (j : Fin L') : μ i < μ' j

/-- The vector `[F]` of a real polynomial `F`, with the coordinates
`F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, where `p` and `q` are the monic polynomials with the roots
`μ i` and `μ' j`. -/
def polyVec (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (F : ℝ[X]) (i : Fin L) : ℝ :=
  F.eval (μ i) / √|(derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)|

/-- The factor `|p (μ' j) / q' (μ' j)| ^ (1 / 2)`, where `p` and `q` are the monic polynomials with
the roots `μ i` and `μ' j`. It is chosen to normalize the vector `[q / (t - μ' j)]`. -/
def isometryScale (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (j : Fin L') : ℝ :=
  √|(nodal univ μ).eval (μ' j) / (derivative (nodal univ μ')).eval (μ' j)|

/-- The bilinear form `x₀ y₀ - x₁ y₁ + …` with the alternating signs `+, -, …` on real vectors. -/
def alternatingSignForm (x y : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (-1) ^ (i : ℕ) * (x i * y i)

lemma mul_polyVec (F : ℝ[X]) (i : Fin L) : μ i * polyVec μ μ' F i = polyVec μ μ' (X * F) i := by
  rw [polyVec, polyVec, eval_mul, eval_X, mul_div_assoc]

lemma pow_mul_polyVec (F : ℝ[X]) (a : ℕ) (i : Fin L) :
    μ i ^ a * polyVec μ μ' F i = polyVec μ μ' (X ^ a * F) i := by
  simp [polyVec, mul_div_assoc]

/-- The value of `∏ k, (t - μ' k)` at `a` is `a - μ' j` times the value of the product over
`k ≠ j`. -/
lemma eval_nodal_eq_mul_erase (j : Fin L') (a : ℝ) :
    (nodal univ μ').eval a = (a - μ' j) * (nodal (univ.erase j) μ').eval a := by
  simp [nodal_eq_mul_nodal_erase (mem_univ j)]

/-- Let `q = nodal univ μ'` and `q_j = q / (t - μ' j)`, and write `[F] = polyVec μ μ' F`. Then
`μ [q_j] = μ' j [q_j] + [q]` entrywise, since `t q_j = μ' j q_j + q`. -/
lemma mul_polyVec_erase (j : Fin L') (i : Fin L) :
    μ i * polyVec μ μ' (nodal (univ.erase j) μ') i =
      μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i + polyVec μ μ' (nodal univ μ') i := by
  rw [polyVec, polyVec, eval_nodal_eq_mul_erase j]
  ring

namespace AreOppositeNodes

/-- As each `μ i` lies below the `L'` roots of `q = ∏ (t - μ' j)`, the number `q (μ i)` has the
sign `(-1) ^ L'`. -/
lemma neg_one_pow_mul_eval_nodal_pos (h : AreOppositeNodes μ μ') (i : Fin L) :
    0 < (-1) ^ L' * (nodal univ μ').eval (μ i) := by
  have h_neg : (-1) ^ L' * (nodal univ μ').eval (μ i) = ∏ j : Fin L', (μ' j - μ i) := by
    simp_rw [eval_nodal, ← neg_sub (μ i), prod_neg, card_fin]
  rw [h_neg]
  exact prod_pos fun j _ ↦ sub_pos.2 (h.lt i j)

lemma eval_nodal_ne_zero (h : AreOppositeNodes μ μ') (i : Fin L) : (nodal univ μ').eval (μ i) ≠ 0 :=
  right_ne_zero_of_mul (h.neg_one_pow_mul_eval_nodal_pos i).ne'

/-- If each `μ i` lies below each `μ' j`, then `nodal univ μ = ∏ i, (t - μ i)` takes a positive
value at each `μ' j`. -/
lemma eval_nodal_pos (h : AreOppositeNodes μ μ') (j : Fin L') : 0 < (nodal univ μ).eval (μ' j) := by
  simpa [eval_nodal] using prod_pos fun i (_ : i ∈ univ) ↦ sub_pos.2 (h.lt i j)

/-- For opposite nodes no entry of the vector `[q] = polyVec μ μ' q` of `q = ∏ (t - μ' j)` is zero:
it is `q (μ i)` divided by `|p' (μ i) q (μ i)| ^ (1 / 2)`, where `p = ∏ (t - μ i)`. -/
lemma polyVec_nodal_ne_zero (h : AreOppositeNodes μ μ') (i : Fin L) :
    polyVec μ μ' (nodal univ μ') i ≠ 0 := by
  have h_deriv : (derivative (nodal univ μ)).eval (μ i) ≠ 0 :=
    right_ne_zero_of_mul (derivative_nodal_sign_of_strictAnti h.strictAnti i).ne'
  simp [polyVec, h_deriv, h.eval_nodal_ne_zero i]

/-- Let the decreasing reals `μ i`, the roots of `p = nodal univ μ`, lie below the `L'` increasing
roots `μ' j` of `q = nodal univ μ'`. Here `polyVec μ μ' F` is the vector with the entries
`F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and `alternatingSignForm x y` is the alternating sum
`∑ i, (-1) ^ i x i y i`. For the vectors of `F₁` and `F₂` it is `(-1) ^ L'` times the sum of the
residues of `F₁ F₂ / (p q)` at the roots of `p`. -/
lemma alternatingSignForm_polyVec (h : AreOppositeNodes μ μ') (F₁ F₂ : ℝ[X]) :
    alternatingSignForm (polyVec μ μ' F₁) (polyVec μ μ' F₂) =
      (-1) ^ L' * ∑ i : Fin L, (F₁ * F₂).eval (μ i) /
        ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) := by
  rw [alternatingSignForm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  -- The sign of `w = p' (μ i) q (μ i)` is `(-1) ^ i (-1) ^ L'`.
  set w : ℝ := (derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i) with hw
  have h_sign : 0 < (-1) ^ (i : ℕ) * (-1) ^ L' * w := by
    rw [hw, mul_mul_mul_comm]
    exact mul_pos (derivative_nodal_sign_of_strictAnti h.strictAnti i)
      (h.neg_one_pow_mul_eval_nodal_pos i)
  have h_abs : |w| = (-1) ^ (i : ℕ) * (-1) ^ L' * w := by
    simpa [abs_mul] using abs_of_pos h_sign
  have hw_ne : w ≠ 0 := right_ne_zero_of_mul h_sign.ne'
  calc
    (-1) ^ (i : ℕ) * (polyVec μ μ' F₁ i * polyVec μ μ' F₂ i)
        = (-1) ^ (i : ℕ) * ((F₁ * F₂).eval (μ i) / |w|) := by
      rw [polyVec, polyVec, ← hw, div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg w), eval_mul]
    _ = (-1) ^ L' * ((F₁ * F₂).eval (μ i) / w) := by
      rw [h_abs]
      field_simp
      simp [← pow_mul]

/-- Let the decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots `μ' j`
of `q = nodal univ μ'`. Here `polyVec μ μ' G` is the vector with the entries
`G (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and `alternatingSignForm x y` is the alternating sum
`∑ i, (-1) ^ i x i y i`. For the vectors of `F` and `t ^ a q` it is `(-1) ^ L'` times the sum of
the residues of `t ^ a F / p`. -/
lemma alternatingSignForm_polyVec_X_pow_mul (h : AreOppositeNodes μ μ') (F : ℝ[X]) (a : ℕ) :
    alternatingSignForm (polyVec μ μ' F) (polyVec μ μ' (X ^ a * nodal univ μ')) =
      (-1) ^ L' *
        ∑ i : Fin L, (X ^ a * F).eval (μ i) / (derivative (nodal univ μ)).eval (μ i) := by
  have h_quotient (i : Fin L) : (F * (X ^ a * nodal univ μ')).eval (μ i) /
      ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) =
      (X ^ a * F).eval (μ i) / (derivative (nodal univ μ)).eval (μ i) := by
    rw [← mul_assoc, eval_mul, mul_div_mul_right _ _ (h.eval_nodal_ne_zero i), mul_comm F]
  simp_rw [h.alternatingSignForm_polyVec, h_quotient]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`. Here `polyVec μ μ' F` is the vector with
the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and `alternatingSignForm x y` is the
alternating sum `∑ i, (-1) ^ i x i y i`. For the vectors of `t ^ a q` and `t ^ b q` with
`a + b ≤ 2 d` it is `(-1) ^ L'` if `a + b = 2 d` and `0` otherwise. -/
lemma alternatingSignForm_polyVec_X_pow_mul_X_pow_mul (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) {a b : ℕ} (hab : a + b ≤ 2 * d) :
    alternatingSignForm (polyVec μ μ' (X ^ a * nodal univ μ'))
      (polyVec μ μ' (X ^ b * nodal univ μ')) =
      if a + b = 2 * d then (-1) ^ L' else 0 := by
  have h_degree : (X ^ (b + a) * nodal univ μ').natDegree = b + a + L' := by
    simp [(monic_X_pow _).natDegree_mul nodal_monic]
  have h_lt : (X ^ (b + a) * nodal univ μ').natDegree < Fintype.card (Fin L) := by
    rw [h_degree, Fintype.card_fin]
    lia
  have h_top : b + a + L' + 1 = L ↔ a + b = 2 * d := by lia
  rw [h.alternatingSignForm_polyVec_X_pow_mul, ← mul_assoc, ← pow_add,
    sum_eval_div_eval_derivative_nodal h.strictAnti.injective ((monic_X_pow _).mul nodal_monic)
      h_lt, h_degree]
  simp [h_top]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`, and let `q_j = q / (t - μ' j)`. Here
`polyVec μ μ' F` is the vector with the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and
`alternatingSignForm x y` is the alternating sum `∑ i, (-1) ^ i x i y i`. For the vectors of `q_j`
and `t ^ a q` with `a ≤ 2 d` it is `0`: the residues of `t ^ a q_j / p` add up to `0`, as the
numerator has degree below `L - 1`. -/
lemma alternatingSignForm_polyVec_erase_X_pow_mul (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) (j : Fin L') {a : ℕ} (ha : a ≤ 2 * d) :
    alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
      (polyVec μ μ' (X ^ a * nodal univ μ')) =
      0 := by
  have hL' : 0 < L' := j.pos
  have h_degree : (X ^ a * nodal (univ.erase j) μ').natDegree = a + (L' - 1) := by
    simp [(monic_X_pow _).natDegree_mul nodal_monic]
  have h_lt : (X ^ a * nodal (univ.erase j) μ').natDegree < Fintype.card (Fin L) := by
    rw [h_degree, Fintype.card_fin]
    lia
  have h_not_top : a + (L' - 1) + 1 ≠ L := by lia
  rw [h.alternatingSignForm_polyVec_X_pow_mul,
    sum_eval_div_eval_derivative_nodal h.strictAnti.injective ((monic_X_pow _).mul nodal_monic)
      h_lt, h_degree]
  simp [h_not_top]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`, and let `q_j = q / (t - μ' j)`. Here
`polyVec μ μ' F` is the vector with the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and
`alternatingSignForm x y` is the alternating sum `∑ i, (-1) ^ i x i y i`. For the vectors of `q_j`
and `q_j'` it is `0` if `j ≠ j'`, and `(-1) ^ (L' + 1) q' (μ' j) / p (μ' j)` if `j = j'`: the
quotient `q_j / ((t - μ' j') p)` has a pole besides the roots of `p` only when `j = j'`. -/
lemma alternatingSignForm_polyVec_nodal_erase (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (j j' : Fin L') :
    alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
      (polyVec μ μ' (nodal (univ.erase j') μ')) =
      if j = j' then
        (-1) ^ (L' + 1) * ((derivative (nodal univ μ')).eval (μ' j) / (nodal univ μ).eval (μ' j))
      else 0 := by
  have h_quotient (i : Fin L) : (nodal (univ.erase j) μ' * nodal (univ.erase j') μ').eval (μ i) /
      ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) =
      (nodal (univ.erase j) μ').eval (μ i) /
        ((μ i - μ' j') * (derivative (nodal univ μ)).eval (μ i)) := by
    rw [eval_mul, eval_nodal_eq_mul_erase j', ← mul_assoc,
      mul_div_mul_right _ _ (eval_nodal_not_at_node fun k _ ↦ (h.lt i k).ne), mul_comm]
  have h_degree : (nodal (univ.erase j) μ').natDegree < Fintype.card (Fin L) := by
    rw [natDegree_nodal, card_erase_of_mem (mem_univ j), card_fin, Fintype.card_fin]
    lia
  simp_rw [h.alternatingSignForm_polyVec, h_quotient]
  rw [sum_eval_div_sub_mul_eval_derivative_nodal h.strictAnti.injective (fun i ↦ (h.lt i j').ne')
    h_degree]
  split_ifs with hj
  · simp [← hj, eval_nodal_derivative_eval_node_eq, pow_succ]
  · simp [eval_nodal_at_node (mem_erase_of_ne_of_mem (Ne.symm hj) (mem_univ j'))]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`, and let `q_j = q / (t - μ' j)`. The vectors
of the `q_j`, each scaled by `isometryScale μ μ' j = |p (μ' j) / q' (μ' j)| ^ (1 / 2)`, are
orthogonal for `alternatingSignForm`, and the vector of index `j` has the norm `(-1) ^ j`. -/
lemma isometryScale_mul_alternatingSignForm (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (j j' : Fin L') :
    isometryScale μ μ' j * isometryScale μ μ' j' *
      alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
        (polyVec μ μ' (nodal (univ.erase j') μ')) =
      if j = j' then (-1) ^ (j : ℕ) else 0 := by
  rw [h.alternatingSignForm_polyVec_nodal_erase hL]
  obtain hj | rfl := ne_or_eq j j'
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  -- `P = p (μ' j)` is positive and `Q = q' (μ' j)` has the sign `(-1) ^ (L' - 1 - j)`.
  set P : ℝ := (nodal univ μ).eval (μ' j) with hP
  set Q : ℝ := (derivative (nodal univ μ')).eval (μ' j) with hQ

  have hP_pos : 0 < P := h.eval_nodal_pos j
  have hQ_sign : 0 < (-1) ^ (L' - 1 - (j : ℕ)) * Q :=
    derivative_nodal_sign_of_strictMono h.strictMono j
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hQ_sign.ne'
  have hQ_abs : |Q| = (-1) ^ (L' - 1 - (j : ℕ)) * Q := by
    simpa [abs_mul] using abs_of_pos hQ_sign
  have h_scale : isometryScale μ μ' j * isometryScale μ μ' j =
      P / ((-1) ^ (L' - 1 - (j : ℕ)) * Q) := by
    rw [isometryScale, ← hP, ← hQ, Real.mul_self_sqrt (abs_nonneg _), abs_div, abs_of_pos hP_pos,
      hQ_abs]
  have h_parity : (-1 : ℝ) ^ (L' + 1) = (-1) ^ (L' - 1 - (j : ℕ)) * (-1) ^ (j : ℕ) := by
    rw [show L' + 1 = L' - 1 - (j : ℕ) + (j : ℕ) + 2 by lia, pow_add, neg_one_sq, mul_one, pow_add]
  rw [ite_eq_left rfl, ite_eq_left rfl, h_scale, h_parity]
  field_simp

end AreOppositeNodes

/-- Any two of the reals `μ i` and `μ' j`, the roots of `p = nodal univ μ` and `q = nodal univ μ'`,
differ by at least `1`, and each `μ i` is within `D ≥ 1` of `0` and of every `μ' j`. -/
structure AreSeparatedNodes (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (D : ℝ) : Prop where
  /-- The bound is at least `1`. -/
  one_le : 1 ≤ D
  /-- Two roots of `p` differ by at least `1`. -/
  pairwise_left : Pairwise fun i j : Fin L ↦ 1 ≤ |μ i - μ j|
  /-- Two roots of `q` differ by at least `1`. -/
  pairwise_right : Pairwise fun i j : Fin L' ↦ 1 ≤ |μ' i - μ' j|
  /-- A root of `p` and a root of `q` differ by at least `1`. -/
  one_le_abs_sub (i : Fin L) (j : Fin L') : 1 ≤ |μ i - μ' j|
  /-- A root of `p` and a root of `q` differ by at most `D`. -/
  abs_sub_le (i : Fin L) (j : Fin L') : |μ i - μ' j| ≤ D
  /-- The roots of `p` have modulus at most `D`. -/
  abs_le (i : Fin L) : |μ i| ≤ D

/-- If the roots `μ i` of `p = ∏ (t - μ i)` differ by at least `1`, then `|p' (μ i)| ≥ 1`, as
`p' (μ i)` is the product of the differences `μ i - μ j` over `j ≠ i`. -/
lemma one_le_abs_derivative_nodal (hμ : Pairwise fun i j : Fin L ↦ 1 ≤ |μ i - μ j|) (i : Fin L) :
    1 ≤ |(derivative (nodal univ μ)).eval (μ i)| := by
  simpa [eval_derivative_nodal, abs_prod] using
    one_le_prod₀ fun j (hj : j ∈ univ.erase i) ↦ hμ (ne_of_mem_erase hj).symm

/-- If `a` is within `D ≥ 1` of each of the `L` nodes `μ i`, the value at `a` of
`nodal s μ = ∏ i ∈ s, (t - μ i)` has modulus at most `D ^ L`. -/
lemma abs_eval_nodal_le {s : Finset (Fin L)} {a : ℝ} (hD : 1 ≤ D)
    (ha : ∀ i : Fin L, |a - μ i| ≤ D) : |(nodal s μ).eval a| ≤ D ^ L := by
  rw [eval_nodal, abs_prod]
  calc
    ∏ i ∈ s, |a - μ i| ≤ ∏ i ∈ s, D := prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ha i
    _ = D ^ #s := prod_const D
    _ ≤ D ^ L := pow_le_pow_right₀ hD (card_finset_fin_le s)

namespace AreSeparatedNodes

/-- Let `AreSeparatedNodes μ μ' D` hold: any two of the reals `μ i` and `μ' j` differ by at least
`1`, and each `μ i` is within `D ≥ 1` of `0` and of every `μ' j`. Let `p = nodal univ μ` and
`q = nodal univ μ'`. If `|G (μ i)| ≤ |q (μ i)|`, the square of the entry
`F (μ i) G (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` of `polyVec μ μ' (F * G)` is at most
`F (μ i) ^ 2 |G (μ i)|`, as `|p' (μ i)| ≥ 1`. -/
lemma polyVec_sq_le (h : AreSeparatedNodes μ μ' D) {F G : ℝ[X]} {i : Fin L}
    (hG : |G.eval (μ i)| ≤ |(nodal univ μ').eval (μ i)|) :
    polyVec μ μ' (F * G) i ^ 2 ≤ F.eval (μ i) ^ 2 * |G.eval (μ i)| := by
  set w : ℝ := (derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i) with hw
  have h_denominator : |G.eval (μ i)| ≤ |w| := by
    rw [hw, abs_mul]
    exact hG.trans (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_abs_derivative_nodal h.pairwise_left i))
  calc
    polyVec μ μ' (F * G) i ^ 2 = F.eval (μ i) ^ 2 * |G.eval (μ i)| * (|G.eval (μ i)| / |w|) := by
      rw [polyVec, ← hw, div_pow, Real.sq_sqrt (abs_nonneg w), eval_mul, mul_pow,
        ← sq_abs (G.eval _)]
      ring
    _ ≤ F.eval (μ i) ^ 2 * |G.eval (μ i)| :=
      mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h_denominator (abs_nonneg w))

/-- Let the roots `μ i` of `p = nodal univ μ` and `μ' j` of `q = nodal univ μ'` differ by at least
`1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`, and let `L = L' + 2 d + 1`. For
`a ≤ 2 d` the entry `(μ i) ^ a q (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` of the vector
`polyVec μ μ' (X ^ a * q)` has modulus at most `D ^ a |q (μ i)| ^ (1 / 2) ≤ D ^ L`. -/
lemma abs_polyVec_le (h : AreSeparatedNodes μ μ' D) (hL : L = L' + 2 * d + 1) {a : ℕ}
    (ha : a ≤ 2 * d) (i : Fin L) :
    |polyVec μ μ' (X ^ a * nodal univ μ') i| ≤ D ^ L := by
  have hD : 0 ≤ D := zero_le_one.trans h.one_le
  refine abs_le_of_sq_le_sq ?_ (pow_nonneg hD L)
  calc
    polyVec μ μ' (X ^ a * nodal univ μ') i ^ 2
        ≤ (|μ i| ^ a) ^ 2 * |(nodal univ μ').eval (μ i)| := by
      rw [← abs_pow, sq_abs]
      simpa using h.polyVec_sq_le (F := X ^ a) le_rfl
    _ ≤ (D ^ a) ^ 2 * D ^ L' := by
      gcongr
      · exact h.abs_le i
      · exact abs_eval_nodal_le h.one_le (h.abs_sub_le i)
    _ ≤ (D ^ L) ^ 2 := by
      simpa [← pow_mul, ← pow_add] using pow_le_pow_right₀ h.one_le (by lia)

/-- Let the roots `μ i` of `p` and `μ' j` of `q` differ by at least `1`, with each `μ i` within
`D ≥ 1` of `0` and of the `μ' j`, and let `L = L' + 2 d + 1` and `q_j = q / (t - μ' j)`. The entry
`q_j (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` of the vector `polyVec` of `q_j`, multiplied by
`isometryScale μ μ' j = |p (μ' j) / q' (μ' j)| ^ (1 / 2)`, has modulus at most
`|p (μ' j) q_j (μ i)| ^ (1 / 2) ≤ D ^ L`. -/
lemma abs_isometryScale_mul_le (h : AreSeparatedNodes μ μ' D) (hL : L = L' + 2 * d + 1)
    (j : Fin L') (i : Fin L) :
    |isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i| ≤ D ^ L := by
  have hD : 0 ≤ D := zero_le_one.trans h.one_le
  have h_scale : isometryScale μ μ' j ^ 2 ≤ |(nodal univ μ).eval (μ' j)| := by
    rw [isometryScale, Real.sq_sqrt (abs_nonneg _), abs_div]
    exact div_le_self (abs_nonneg _) (one_le_abs_derivative_nodal h.pairwise_right j)
  have h_erase : |(nodal (univ.erase j) μ').eval (μ i)| ≤ |(nodal univ μ').eval (μ i)| := by
    rw [eval_nodal_eq_mul_erase j, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (h.one_le_abs_sub i j)
  have h_entry : polyVec μ μ' (nodal (univ.erase j) μ') i ^ 2 ≤
      |(nodal (univ.erase j) μ').eval (μ i)| := by
    simpa using h.polyVec_sq_le (F := 1) h_erase
  have h_left : |(nodal univ μ).eval (μ' j)| ≤ D ^ L :=
    abs_eval_nodal_le h.one_le fun k ↦ (abs_sub_comm (μ' j) (μ k)).trans_le (h.abs_sub_le k j)
  have h_right : |(nodal (univ.erase j) μ').eval (μ i)| ≤ D ^ L :=
    (abs_eval_nodal_le h.one_le (h.abs_sub_le i)).trans (pow_le_pow_right₀ h.one_le (by lia))
  refine abs_le_of_sq_le_sq ?_ (pow_nonneg hD L)
  calc
    (isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i) ^ 2
        ≤ |(nodal univ μ).eval (μ' j)| * |(nodal (univ.erase j) μ').eval (μ i)| := by
      rw [mul_pow]
      gcongr
    _ ≤ D ^ L * D ^ L := by gcongr
    _ = (D ^ L) ^ 2 := (sq _).symm

end AreSeparatedNodes

end Polynomials

section Matrices

open Matrix ComplexConjugate

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
  {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B D : ℝ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ}

/-- The matrix with the columns `v_{a + 1} = [t ^ a q]`, `a ≤ d`, where `q = nodal univ μ'` and
`[F] = polyVec μ μ' F`: through `e : X ⊕ Fin L ≃ n` the column has these coordinates on `Fin L` and
vanishes on `X`. -/
def positionVec (e : X ⊕ Fin L ≃ n) (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (d : ℕ) :
    Matrix n (Fin (d + 1)) ℂ :=
  (fromRows 0 (of fun (i : Fin L) (a : Fin (d + 1)) ↦
    (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ') i : ℂ))).submatrix e.symm id

/-- The matrix `i₀` that, through `e` and `e'`, is `1` on `ℂ^X` and sends the `j`th of the other
basis vectors to the vector `[q_j]`, where `q_j = nodal (univ.erase j) μ'` and
`[F] = polyVec μ μ' F`, scaled by `isometryScale μ μ' j`. -/
def positionIsometry [DecidableEq X] (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (μ : Fin L → ℝ)
    (μ' : Fin L' → ℝ) : Matrix n m ℂ :=
  (fromBlocks 1 0 0 (of fun (i : Fin L) (j : Fin L') ↦
    (↑(isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i) : ℂ))).submatrix
    e.symm e'.symm

omit [Fintype n] [DecidableEq n] [Fintype X] in
/-- The columns of `positionVec e μ μ' d` vanish on the coordinates in `X`. -/
lemma positionVec_apply_inl (x : X) (a : Fin (d + 1)) :
    positionVec e μ μ' d (e (Sum.inl x)) a = 0 := by simp [positionVec]

omit [Fintype n] [DecidableEq n] [Fintype X] in
/-- At the coordinate `e (Sum.inr i)`, the column of index `a` of `positionVec e μ μ' d` equals the
`i`th entry of the real vector `polyVec μ μ' (X ^ a * q)`, where `q = nodal univ μ'`. -/
lemma positionVec_apply_inr (i : Fin L) (a : Fin (d + 1)) :
    positionVec e μ μ' d (e (Sum.inr i)) a =
      (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ') i : ℂ) := by
  simp [positionVec]

omit [Fintype n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- The matrix `i₀ = positionIsometry e e' μ μ'` is the identity on `ℂ^X`: its column of index
`e' (Sum.inl x)` is the basis vector of index `e (Sum.inl x)`. -/
lemma positionIsometry_apply_inl [DecidableEq X] (i : n) (x : X) :
    positionIsometry e e' μ μ' i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0 := by
  obtain ⟨x' | i, rfl⟩ := e.surjective i <;> simp [positionIsometry, Matrix.one_apply]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- For `j : Fin L'`, the column of index `e' (Sum.inr j)` of `positionIsometry e e' μ μ'` vanishes
on the coordinates `e (Sum.inl x)` with `x` in `X`. -/
lemma positionIsometry_apply_inl_inr [DecidableEq X] (x : X) (j : Fin L') :
    positionIsometry e e' μ μ' (e (Sum.inl x)) (e' (Sum.inr j)) = 0 := by simp [positionIsometry]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- For `i : Fin L` and `j : Fin L'`, the entry of `positionIsometry e e' μ μ'` at
`(e (Sum.inr i), e' (Sum.inr j))` is `isometryScale μ μ' j` times the `i`th coordinate of
`polyVec μ μ' (nodal (univ.erase j) μ')`. -/
lemma positionIsometry_apply_inr_inr [DecidableEq X] (i : Fin L) (j : Fin L') :
    positionIsometry e e' μ μ' (e (Sum.inr i)) (e' (Sum.inr j)) =
      ((isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i : ℝ) : ℂ) := by
  simp [positionIsometry]

lemma alternatingSignForm_const_mul_left (c : ℝ) (x y : Fin L → ℝ) :
    alternatingSignForm (fun i : Fin L ↦ c * x i) y = c * alternatingSignForm x y := by
  simp [alternatingSignForm, mul_sum, mul_left_comm, mul_assoc]

lemma alternatingSignForm_const_mul_right (c : ℝ) (x y : Fin L → ℝ) :
    alternatingSignForm x (fun i : Fin L ↦ c * y i) = c * alternatingSignForm x y := by
  simp [alternatingSignForm, mul_sum, mul_left_comm]

omit [Fintype n] [DecidableEq n] [Fintype X] in
/-- Let the nodes differ by at least `1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`,
and let `L = L' + 2 d + 1`. The columns `[t ^ a q]`, `a ≤ d`, of `positionVec` have entries of norm
at most `D ^ L`. -/
lemma AreSeparatedNodes.norm_positionVec_le (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (i : n) (a : Fin (d + 1)) : ‖positionVec e μ μ' d i a‖ ≤ D ^ L := by
  obtain ⟨x | i, rfl⟩ := e.surjective i
  · simpa [positionVec_apply_inl] using pow_nonneg (zero_le_one.trans h.one_le) L
  · simpa [positionVec_apply_inr] using h.abs_polyVec_le hL (a := a.val) (by lia) i

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- Let the nodes differ by at least `1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`,
and let `L = L' + 2 d + 1`. The matrix `positionIsometry`, which is `1` on `ℂ^X` and has the scaled
vectors `[q_j]` as its other columns, has entries of norm at most `D ^ L`. -/
lemma AreSeparatedNodes.norm_positionIsometry_le [DecidableEq X] (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (i : n) (j : m) : ‖positionIsometry e e' μ μ' i j‖ ≤ D ^ L := by
  have h_one_le : 1 ≤ D ^ L := one_le_pow₀ h.one_le
  have h_nonneg : 0 ≤ D ^ L := zero_le_one.trans h_one_le
  obtain ⟨x' | j, rfl⟩ := e'.surjective j
  · classical
    rw [positionIsometry_apply_inl]
    split_ifs <;> simpa
  · obtain ⟨x | i, rfl⟩ := e.surjective i
    · rwa [positionIsometry_apply_inl_inr, norm_zero]
    · simpa [positionIsometry_apply_inr_inr] using h.abs_isometryScale_mul_le hL j i

/-- If `l` is steep, so that the signs `ε` are `+1` on `X` and alternate on `Fin L`, the hermitian
form with the matrix `signMatrix ε = diag ε`, taken on a column of `A` and a column of `A'`, is the
standard form on the coordinates in `X` plus the alternating form on the others. -/
lemma IsSteep.conjTranspose_mul_signMatrix_mul_apply {α β : Type} (hl : IsSteep l B e)
    (A : Matrix n α ℂ) (A' : Matrix n β ℂ) (a : α) (b : β) :
    (Aᴴ * signMatrix ε * A') a b =
      ∑ x : X, conj (A (e (Sum.inl x)) a) * A' (e (Sum.inl x)) b +
        ∑ i : Fin L, (-1) ^ i.val * (conj (A (e (Sum.inr i)) a) * A' (e (Sum.inr i)) b) := by
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simp [signMatrix, hl.sign_inl, hl.sign_inr, mul_comm, mul_left_comm]

/-- Let `l` be steep, so that through `e : X ⊕ Fin L ≃ n` the signs `ε` are `+1` on `X` and
`+, -, …` on `Fin L`. Let the column `a` of `A` vanish on `X` and have the real coordinates `f i`
on `Fin L`, and let the column `b` of `A'` have the real coordinates `g i` on `Fin L`. Then the
hermitian form with the matrix `signMatrix ε = diag ε` takes on the two columns the value
`alternatingSignForm f g = ∑ i, (-1) ^ i f i g i`. -/
lemma IsSteep.conjTranspose_mul_signMatrix_mul_apply_of_real {α β : Type} (hl : IsSteep l B e)
    {A : Matrix n α ℂ} {A' : Matrix n β ℂ} {a : α} {b : β} {f g : Fin L → ℝ}
    (hA_inl : ∀ x : X, A (e (Sum.inl x)) a = 0)
    (hA_inr : ∀ i : Fin L, A (e (Sum.inr i)) a = (f i : ℂ))
    (hA'_inr : ∀ i : Fin L, A' (e (Sum.inr i)) b = (g i : ℂ)) :
    (Aᴴ * signMatrix ε * A') a b = (alternatingSignForm f g : ℂ) := by
  rw [hl.conjTranspose_mul_signMatrix_mul_apply]
  simp [alternatingSignForm, hA_inl, hA_inr, hA'_inr]

omit [Fintype n] [Fintype X] [DecidableEq n] in
/-- If the nodes are opposite and `d < L`, the columns of `positionVec e μ μ' d` are linearly
independent over `ℂ`. -/
lemma AreOppositeNodes.linearIndependent_positionVec (h : AreOppositeNodes μ μ') (hd : d < L) :
    LinearIndependent ℂ (positionVec e μ μ' d).col := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  suffices h_zero : c = 0 from congrFun h_zero
  let node (j : Fin (d + 1)) : Fin L := j.castLE hd
  have h_inj : Function.Injective fun j : Fin (d + 1) ↦ (μ (node j) : ℂ) :=
    Complex.ofReal_injective.comp (h.strictAnti.injective.comp (Fin.castLE_injective hd))
  refine eq_zero_of_forall_index_sum_mul_pow_eq_zero h_inj fun j ↦ ?_
  have h_entry : (∑ a : Fin (d + 1), c a * (μ (node j) : ℂ) ^ a.val) *
      polyVec μ μ' (nodal univ μ') (node j) = 0 := by
    simpa [positionVec_apply_inr, ← pow_mul_polyVec, sum_mul, mul_assoc] using
      congrFun hc (e (Sum.inr (node j)))
  exact eq_zero_of_ne_zero_of_mul_right_eq_zero (mod_cast h.polyVec_nodal_ne_zero _) h_entry

/-- Let `l` be steep, so that the signs `ε` are `+1` on `X` and `+, -, …` on `Fin L`, let the
decreasing nodes `μ` lie below the increasing nodes `μ'`, and let `L = L' + 2 d + 1`. For the form
with the matrix `signMatrix ε = diag ε`, the products of the vectors `[t ^ a q]`, `a ≤ d`, vanish,
except that `[t ^ d q]` has the norm `(-1) ^ L'`. -/
lemma IsSteep.gram_positionVec (hl : IsSteep l B e) (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) (a b : Fin (d + 1)) :
    ((positionVec e μ μ' d)ᴴ * signMatrix ε * positionVec e μ μ' d) a b =
      if a.val + b.val = 2 * d then (-1) ^ L' else 0 := by
  have h_real : ((positionVec e μ μ' d)ᴴ * signMatrix ε * positionVec e μ μ' d) a b =
      (alternatingSignForm (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ'))
        (polyVec μ μ' (Polynomial.X ^ b.val * nodal univ μ')) : ℂ) :=
    hl.conjTranspose_mul_signMatrix_mul_apply_of_real (positionVec_apply_inl · a)
      (positionVec_apply_inr · a) (positionVec_apply_inr · b)
  rw [h_real, h.alternatingSignForm_polyVec_X_pow_mul_X_pow_mul hL (by lia)]
  simp [apply_ite Complex.ofReal]

omit [Fintype m] [DecidableEq m] in
/-- If `l` is steep, the nodes are opposite and `L = L' + 2 d + 1`, the columns outside `X` of
`positionIsometry`, which are the scaled `[q_j] = polyVec μ μ' (q / (t - μ' j))`, are orthogonal
with the norms `+1, -1, …` for the form with the matrix `signMatrix ε`. -/
lemma IsSteep.gram_positionIsometry_inr [DecidableEq X]
    (hl : IsSteep l B e) (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1) (j j' : Fin L') :
    ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionIsometry e e' μ μ')
      (e' (Sum.inr j)) (e' (Sum.inr j')) = if j = j' then (-1) ^ j.val else 0 := by
  let w (j : Fin L') : Fin L → ℝ := polyVec μ μ' (nodal (univ.erase j) μ')
  let s : Fin L' → ℝ := isometryScale μ μ'
  have h_real : ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionIsometry e e' μ μ')
      (e' (Sum.inr j)) (e' (Sum.inr j')) =
        (alternatingSignForm (fun i : Fin L ↦ s j * w j i) (fun i : Fin L ↦ s j' * w j' i) : ℂ) :=
    hl.conjTranspose_mul_signMatrix_mul_apply_of_real (positionIsometry_apply_inl_inr · j)
      (positionIsometry_apply_inr_inr · j) (positionIsometry_apply_inr_inr · j')
  rw [h_real, alternatingSignForm_const_mul_left, alternatingSignForm_const_mul_right, ← mul_assoc,
    h.isometryScale_mul_alternatingSignForm hL]
  simp [apply_ite Complex.ofReal]

/-- Let `l` be steep with respect to `B` and `e` (`IsSteep l B e`): the signs `ε` are `+1` on `X`,
where the weight of the lowest `K`-type is `0`, and `+, -, …` on `Fin L`, where that weight
decreases strictly in `[-3 B, -B]`. Let the signs `η` be `+1` on `X` and `+, -, …` on `Fin L'`,
where `L = L' + 2 d + 1`. Let the decreasing nodes `μ`, the roots of the monic polynomial `p`, lie
below the increasing nodes `μ'`, the roots of the monic polynomial `q`. For a polynomial `F` let
`[F] = polyVec μ μ' F` be the real vector with the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`.
The columns of `positionVec` are the vectors `[t ^ a q]`, `a ≤ d`, extended by `0` on `X`. The
matrix `i₀ = positionIsometry e e' μ μ'` is `1` on `ℂ^X`, and its column of index `e' (Sum.inr j)`
is `|p (μ' j) / q' (μ' j)| ^ (1 / 2)` times `[q / (t - μ' j)]`. These form a position of `U(η)` in
`U(ε)`: the ranks differ by `2 d + 1`, the vectors are independent with vanishing products except
that the last has norm `±1`, and `i₀` is an isometry into their orthogonal complement. -/
lemma IsSteep.isPosition [DecidableEq X]
    (hl : IsSteep l B e) (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (h_pos : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val) :
    IsPosition ε η d (positionVec e μ μ' d) (positionIsometry e e' μ μ') where
  card_eq := by
    simp [← Fintype.card_congr e, ← Fintype.card_congr e', hL, add_assoc]
  independent := h.linearIndependent_positionVec (by lia)
  gram_eq_zero a b hab := by
    have h_ne : a.val + b.val ≠ 2 * d := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_last] at hab
      lia
    rw [hl.gram_positionVec h hL, ite_eq_right h_ne]
  gram_last_eq_sign := by
    simpa [hl.gram_positionVec h hL, two_mul] using neg_one_pow_eq_or ℂ L'
  isometry := by
    ext j j'
    obtain ⟨x | j, rfl⟩ := e'.surjective j
    · rw [hl.conjTranspose_mul_signMatrix_mul_apply]
      obtain ⟨x' | j', rfl⟩ := e'.surjective j' <;>
        simp [positionIsometry_apply_inl, positionIsometry_apply_inl_inr, signMatrix,
          diagonal_apply, h_pos, eq_comm]
    · obtain ⟨x' | j', rfl⟩ := e'.surjective j'
      · rw [hl.conjTranspose_mul_signMatrix_mul_apply]
        simp [positionIsometry_apply_inl, positionIsometry_apply_inl_inr, signMatrix]
      · rw [hl.gram_positionIsometry_inr h hL]
        simp [signMatrix, diagonal_apply, h_alt]
  orthogonal := by
    ext j a
    obtain ⟨x | j, rfl⟩ := e'.surjective j
    · simp [hl.conjTranspose_mul_signMatrix_mul_apply, positionIsometry_apply_inl,
        positionVec_apply_inl]
    · have h_real : ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionVec e μ μ' d)
          (e' (Sum.inr j)) a = (alternatingSignForm
            (fun i : Fin L ↦ isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i)
            (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ')) : ℂ) :=
        hl.conjTranspose_mul_signMatrix_mul_apply_of_real (positionIsometry_apply_inl_inr · j)
          (positionIsometry_apply_inr_inr · j) (positionVec_apply_inr · a)
      rw [h_real, alternatingSignForm_const_mul_left,
        h.alternatingSignForm_polyVec_erase_X_pow_mul hL j (by lia)]
      simp

omit [Fintype X] in
/-- If the weight of the lowest `K`-type of `l` (`l.lowestKType`) is `μ` on `Fin L`, its diagonal
matrix `intDiagonal l.lowestKType` sends each of the first `d` columns `v_{a + 1} = [t ^ a q]` of
`positionVec` to the next column, as `μ [F] = [t F]`; `initCols` keeps these first `d` columns. -/
lemma intDiagonal_mul_positionVec (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i) :
    intDiagonal l.lowestKType * initCols (positionVec e μ μ' d) =
      (positionVec e μ μ' d).submatrix id Fin.succ := by
  ext i a
  obtain ⟨x | i, rfl⟩ := e.surjective i
  · simp [initCols, positionVec_apply_inl]
  · have hi : (l.lowestKType (e (Sum.inr i)) : ℂ) = μ i := mod_cast hμ i
    simp [initCols, hi, positionVec_apply_inr, ← Complex.ofReal_mul, mul_polyVec, pow_succ',
      mul_assoc]

omit [Fintype X] in
/-- Let the nodes differ by at least `1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`,
let `L = L' + 2 d + 1`, and let the weight of the lowest `K`-type of `l`, acting as a diagonal
matrix, be `μ` on `Fin L`. The first column `v₁` of `positionVec` is `0` on `X` and has the entries
`q (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` on `Fin L`. Then for `a ≤ 2 d` the entries of the `a`th
power of the diagonal matrix applied to `v₁`, which are those of `v₁` times `(μ i) ^ a`, have
modulus at most `D ^ L`. -/
lemma AreSeparatedNodes.norm_pow_mulVec_positionVec_le (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i)
    {a : ℕ} (ha : a ≤ 2 * d) (i : n) :
    ‖(intDiagonal l.lowestKType ^ a *ᵥ (positionVec e μ μ' d).col 0) i‖ ≤ D ^ L := by
  obtain ⟨x | i, rfl⟩ := e.surjective i
  · simpa [diagonal_pow, mulVec_diagonal, positionVec_apply_inl] using
      pow_nonneg (zero_le_one.trans h.one_le) L
  · have hi : (l.lowestKType (e (Sum.inr i)) : ℂ) = μ i := mod_cast hμ i
    have h_bound : |μ i ^ a * polyVec μ μ' (nodal univ μ') i| ≤ D ^ L := by
      simpa [pow_mul_polyVec] using h.abs_polyVec_le hL ha i
    simpa [diagonal_pow, mulVec_diagonal, positionVec_apply_inr, hi] using h_bound

variable [DecidableEq X]

omit [Fintype X] in
/-- Let `l` and `k` be Harish-Chandra parameters, each stored as twice its value, and let the
weights of their lowest `K`-types vanish on `X` and be `μ` and `μ'` on the other coordinates; the
weights act as diagonal matrices. The columns `v₁, …, v_{d + 1}` of `positionVec` are the vectors
`[t ^ a q]`, `a ≤ d`, extended by `0` on `X`, and `i₀ = positionIsometry e e' μ μ'` is `1` on `ℂ^X`
and has multiples of the vectors `[q_j]` as its other columns. Then `μ i₀ = i₀ μ'` modulo the span
of the `v_a`, as `μ [q_j] = μ' j [q_j] + v₁`. -/
lemma exists_intDiagonal_mul_positionIsometry
    (h_zero : ∀ x : X, l.lowestKType (e (Sum.inl x)) = 0)
    (h_zero' : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i)
    (hμ' : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) = μ' j) :
    ∃ C : Matrix (Fin (d + 1)) m ℂ, intDiagonal l.lowestKType * positionIsometry e e' μ μ' =
      positionIsometry e e' μ μ' * intDiagonal k.lowestKType +
        positionVec e μ μ' d * C := by
  -- Only `v₁` is needed: its coefficient in the column of index `e' (Sum.inr j)` is the scale.
  let coeff (j : m) : ℂ :=
    Sum.elim 0 (fun j : Fin L' ↦ (isometryScale μ μ' j : ℂ)) (e'.symm j)
  let C : Matrix (Fin (d + 1)) m ℂ := of fun a j ↦ if a = 0 then coeff j else 0
  refine ⟨C, ?_⟩
  ext i j
  have h_mul : (positionVec e μ μ' d * C) i j = positionVec e μ μ' d i 0 * coeff j := by
    simp [C, Matrix.mul_apply]
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, h_mul]
  obtain ⟨x' | j, rfl⟩ := e'.surjective j
  · obtain ⟨x | i, rfl⟩ := e.surjective i <;>
      simp [coeff, positionIsometry_apply_inl, h_zero, h_zero']
  · obtain ⟨x | i, rfl⟩ := e.surjective i
    · simp [positionIsometry_apply_inl_inr, positionVec_apply_inl]
    · have hi : (l.lowestKType (e (Sum.inr i)) : ℂ) = μ i := mod_cast hμ i
      have hj : (k.lowestKType (e' (Sum.inr j)) : ℂ) = μ' j := mod_cast hμ' j
      let w : ℝ := polyVec μ μ' (nodal (univ.erase j) μ') i
      let s : ℝ := isometryScale μ μ' j
      have h_shift : μ i * (s * w) = s * w * μ' j + polyVec μ μ' (nodal univ μ') i * s := by
        linear_combination s * mul_polyVec_erase (μ := μ) (μ' := μ') j i
      simpa [coeff, positionIsometry_apply_inr_inr, positionVec_apply_inr, hi, hj]
        using congrArg Complex.ofReal h_shift

/-- In a position `(v, i₀)` of `U(η)` in `U(ε)`, if `M i₀ = i₀ M'` modulo the span of the columns of
`v`, then `i₀† M i₀ = M'`. -/
lemma IsPosition.formAdjoint_mul_mul_eq {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}
    (h : IsPosition ε η d v i₀) {M : Matrix n n ℂ} {M' : Matrix m m ℂ}
    {C : Matrix (Fin (d + 1)) m ℂ} (hC : M * i₀ = i₀ * M' + v * C) :
    formAdjoint ε η i₀ * M * i₀ = M' :=
  calc
    formAdjoint ε η i₀ * M * i₀
        = signMatrix η * (i₀ᴴ * signMatrix ε * i₀) * M' +
          signMatrix η * (i₀ᴴ * signMatrix ε * v) * C := by
      simp only [formAdjoint, Matrix.mul_assoc, hC, Matrix.mul_add]
    _ = M' := by simp [h.isometry, h.orthogonal, signMatrix_mul_self]

/-- **The stationary position.** Let `l` be steep for `(X, L, B)` with `B ≥ 1`: on `X` the signs `ε`
are `+1` and the weight `μ` of its lowest `K`-type is `0`, and on the other `L` coordinates the
signs are `+, -, …` and `μ` decreases strictly in `[-3 B, -B]`. Let the weight `μ'` of the lowest
`K`-type of `k` vanish on `X`, where the signs `η` are `+1`, and increase strictly in `[0, B']` on
the other `L'` coordinates, where the signs are `+, -, …`. Let `B' ≥ 0` and `L = L' + 2 d + 1`. Then
there is a stationary position `(v, i₀)` with `j₀ = d + 1` vectors. Moreover `v_{j₀}` has the norm
`(-1) ^ L'`, and the entries of the `v_j`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at
most `(3 B + B') ^ L`. -/
theorem IsSteep.exists_isStationary {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
    {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B B' : ℝ} (hl : IsSteep l B e) (hB : 1 ≤ B)
    (hL : L = L' + 2 * d + 1) (hX_sign : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (hX_zero : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val)
    (h_mono : StrictMono fun j : Fin L' ↦ k.lowestKType (e' (Sum.inr j))) (hB' : 0 ≤ B')
    (h_mem : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) ∈ Set.Icc 0 B') :
    ∃ (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ),
      IsStationary l k e e' d v i₀ ∧
      (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = (-1) ^ L' ∧
      (∀ (i : n) (a : Fin (d + 1)), ‖v i a‖ ≤ (3 * B + B') ^ L) ∧
      (∀ (i : n) (j : m), ‖i₀ i j‖ ≤ (3 * B + B') ^ L) ∧
      ∀ a : ℕ, a ≤ 2 * d → ∀ i : n,
        ‖(intDiagonal l.lowestKType ^ a *ᵥ v.col 0) i‖ ≤ (3 * B + B') ^ L := by
  let μ (i : Fin L) : ℝ := l.lowestKType (e (Sum.inr i))
  let μ' (j : Fin L') : ℝ := k.lowestKType (e' (Sum.inr j))
  have hμ (i : Fin L) : -3 * B ≤ μ i ∧ μ i ≤ -B := Set.mem_Icc.1 (hl.weight_mem i)
  have hμ' (j : Fin L') : 0 ≤ μ' j ∧ μ' j ≤ B' := Set.mem_Icc.1 (h_mem j)
  have h_opposite : AreOppositeNodes μ μ' :=
    { strictAnti := Int.cast_strictMono.comp_strictAnti hl.weight_strictAnti
      strictMono := Int.cast_strictMono.comp h_mono
      lt i j := by linarith [hμ i, hμ' j] }
  -- The roots of `p q` are distinct integers, so they differ by at least `1`.
  have h_one_le {a b : ℤ} (hab : a ≠ b) : 1 ≤ |(a : ℝ) - b| :=
    mod_cast Int.one_le_abs (sub_ne_zero.2 hab)
  have h_separated : AreSeparatedNodes μ μ' (3 * B + B') :=
    { one_le := by linarith
      pairwise_left i j hij := h_one_le (hl.weight_strictAnti.injective.ne hij)
      pairwise_right i j hij := h_one_le (h_mono.injective.ne hij)
      one_le_abs_sub i j := h_one_le (Int.cast_lt.1 (h_opposite.lt i j)).ne
      abs_sub_le i j := abs_le.2 ⟨by linarith [hμ i, hμ' j], by linarith [hμ i, hμ' j]⟩
      abs_le i := abs_le.2 ⟨by linarith [hμ i], by linarith [hμ i]⟩ }
  let v : Matrix n (Fin (d + 1)) ℂ := positionVec e μ μ' d
  let i₀ : Matrix n m ℂ := positionIsometry e e' μ μ'
  have h_position : IsPosition ε η d v i₀ := hl.isPosition h_opposite hL hX_sign h_alt
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (d + 1)) m ℂ,
      intDiagonal l.lowestKType * i₀ = i₀ * intDiagonal k.lowestKType + v * C :=
    exists_intDiagonal_mul_positionIsometry hl.weight_eq_zero hX_zero (fun i ↦ rfl) fun j ↦ rfl
  have h_stationary : IsStationary l k e e' d v i₀ :=
    { h_position with
      shift := intDiagonal_mul_positionVec fun i ↦ rfl
      adjoint_weight_mul_eq := h_position.formAdjoint_mul_mul_eq hC
      apply_inl := positionIsometry_apply_inl }
  refine ⟨v, i₀, h_stationary, ?_, h_separated.norm_positionVec_le hL,
    h_separated.norm_positionIsometry_le hL,
    fun a ha ↦ h_separated.norm_pow_mulVec_positionVec_le hL (fun i ↦ rfl) ha⟩
  rw [hl.gram_positionVec h_opposite hL, Fin.val_last, ite_eq_left (two_mul d).symm]

end Matrices

end New.DiscreteSeries

end

end GrhPort4

-- New.Appendix.DiscreteSeries.PositionGroup
section GrhPort5

/-!
# The group of a position

The elements `g` of `U(ε)` for which `g - 1` lowers the flag of a position form a closed subgroup
`R`. It maps to `U(η)` by the action `g'` on the image of `i₀` modulo `A_{≤ j₀ - 1}`, and it
carries an additive sum `σ`.

* The period over `R` in a stationary position is bounded below by Laplace's method
  (`IsStationary.integrable_periodIntegrand_and_measure_le`). The bound passes to a group that maps
  properly onto `R` (`IsStationary.period_lower_bound_of_surjective`).
* The pairing over `U(ε)` of a coefficient of `U(ε)` with a conjugated coefficient of `U(ε ⊕ 1)` is
  bounded below (`IsSteep.exists_volume_le_mul_norm_integral_dsCoeff`). This is the period in a
  stationary position with one vector `v₁`, where `R` is the stabilizer of `v₁` in `U(ε ⊕ 1)`, a
  conjugate of `U(ε)`.

Notions from other files:
* `USign ε` is the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of signs, and
  `formAdjoint ε η A` is the adjoint `A†` of `A : (ℂ^m, η) → (ℂ^n, ε)` for these forms.
* `IsPosition ε η d v i₀`: the columns `v₁, …, v_{j₀}` of `v`, `j₀ = d + 1`, are independent, their
  products vanish except that `v_{j₀}` has norm `±1`, `i₀` is an isometry into their orthogonal
  complement, and `card n = card m + 2 d + 1`.
* `LowersFlag d v Y σ`: `Y` maps the span `A_{≤ j}` of `v₁, …, v_j` into `A_{≤ j - 1}` for `j ≤ j₀`,
  and `σ` is the sum of the coefficients of `v_j` in `Y v_{j + 1}`.
* `InducesOn d v i₀ Y Y'`: `Y i₀ = i₀ Y'` modulo `A_{≤ j₀ - 1}`.
* `IsSteep l B e`: for `e : X ⊕ Fin M ≃ n`, the weight of the lowest `K`-type of `l` is `0` on `X`
  and decreases in `[-3 B, -B]` on the other coordinates, with alternating signs there.
* `IsLaplaceDatum` collects the hypotheses of Laplace's method on a map into `U(ε) × U(η)`.
-/

noncomputable section

open Finset Matrix MeasureTheory ComplexConjugate Norms.L2Operator

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

omit [DecidableEq n] in
/-- Multiplying on the left commutes with taking the first `d` columns. -/
lemma mul_initCols {p : Type} (A : Matrix p n ℂ) (v : Matrix n (Fin (d + 1)) ℂ) :
    A * initCols v = (A * v).submatrix id Fin.castSucc :=
  rfl

/-- Let `initCols` take the first `d` of `d + 1` columns. If `g - 1` maps the columns of `v` into
the span of the first `d` columns with the matrix `N`, then `g` maps this span into itself, with
the matrix `1 + initCols N`. -/
lemma mul_initCols_eq {g : Matrix n n ℂ} {N : Matrix (Fin d) (Fin (d + 1)) ℂ}
    (hN : (g - 1) * v = initCols v * N) : g * initCols v = initCols v * (1 + initCols N) := by
  have h_init : (g - 1) * initCols v = initCols v * initCols N := by simp only [mul_initCols, hN]
  rw [Matrix.mul_add, ← h_init, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, add_sub_cancel]

/-- Let `g` be invertible and let `g - 1` lower the flag of the columns `v₁, …, v_{d + 1}` of `v`:
it sends each `v_j` to a combination of `v₁, …, v_{j - 1}`, and `σ` is the sum over `j ≤ d` of the
coefficients of `v_j` in `(g - 1) v_{j + 1}`. Then `g⁻¹ - 1` lowers the same flag, with some sum of
coefficients `σ'`. -/
lemma LowersFlag.inv {g : (Matrix n n ℂ)ˣ} {σ : ℂ}
    (h_lowers : LowersFlag d v ((g : Matrix n n ℂ) - 1) σ) :
    ∃ σ' : ℂ, LowersFlag d v ((↑g⁻¹ : Matrix n n ℂ) - 1) σ' := by
  obtain ⟨N, hN_tri, hN, -⟩ : ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ,
      (∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N a b = 0) ∧
      ((g : Matrix n n ℂ) - 1) * v = initCols v * N ∧ ∑ a : Fin d, N a a.succ = σ := h_lowers
  -- On the span of the first `d` columns of `v` the map `g` has a unipotent upper triangular matrix
  -- `T`.
  set T : Matrix (Fin d) (Fin d) ℂ := 1 + initCols N with hT
  have hT_tri : T.BlockTriangular id :=
    blockTriangular_one.add fun a b hba ↦ hN_tri a b.castSucc (le_of_lt hba)
  have hT_diag (a : Fin d) : T a a = 1 := by simp [hT, initCols, hN_tri]
  have hT_unit : IsUnit T.det := by simp [det_of_isUpperTriangular hT_tri, hT_diag]
  have : Invertible T := T.invertibleOfIsUnitDet hT_unit
  have hg_inv : (↑g⁻¹ : Matrix n n ℂ) * initCols v = initCols v * T⁻¹ :=
    calc _ = (↑g⁻¹ : Matrix n n ℂ) * ((g : Matrix n n ℂ) * initCols v) * T⁻¹ := by
          rw [mul_initCols_eq hN, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hT_unit]
      _ = initCols v * T⁻¹ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  -- The matrix of `g⁻¹ - 1 = -g⁻¹ (g - 1)` is `-(T⁻¹ N)`.
  have h_tri (a : Fin d) (b : Fin (d + 1)) (hba : b.val ≤ a.val) : (-(T⁻¹ * N)) a b = 0 := by
    rw [Matrix.neg_apply, neg_eq_zero, Matrix.mul_apply]
    refine sum_eq_zero fun t _ ↦ (lt_or_ge t a).elim (fun hta ↦ ?_) fun hat ↦ ?_
    · exact mul_eq_zero_of_left (blockTriangular_inv_of_blockTriangular hT_tri hta) _
    · exact mul_eq_zero_of_right _ (hN_tri t b (hba.trans hat))
  have h_mul : ((↑g⁻¹ : Matrix n n ℂ) - 1) * v = initCols v * -(T⁻¹ * N) :=
    calc _ = -((↑g⁻¹ : Matrix n n ℂ) * (((g : Matrix n n ℂ) - 1) * v)) := by
          rw [← Matrix.mul_assoc, mul_sub, Units.inv_mul, mul_one, ← Matrix.neg_mul, neg_sub]
      _ = initCols v * -(T⁻¹ * N) := by
          rw [hN, ← Matrix.mul_assoc, hg_inv, Matrix.mul_assoc, Matrix.mul_neg]
  exact ⟨_, -(T⁻¹ * N), h_tri, h_mul, rfl⟩

/-- The group `R` of the `g` in `U(ε)` with `(g - 1) A_{≤ j} ⊆ A_{≤ j - 1}` for `j ≤ j₀ = d + 1`,
where `A_{≤ j}` is the span of the first `j` columns of `v`. -/
def positionGroup (ε : n → ℤˣ) (v : Matrix n (Fin (d + 1)) ℂ) : Subgroup (USign ε) where
  carrier := {g : USign ε | ∃ σ : ℂ, LowersFlag d v (g.val.val - 1) σ}
  one_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  mul_mem' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ + σ₂, h₁.mul h₂⟩
  inv_mem' := fun ⟨_, h⟩ ↦ h.inv

/-- The sum of the coefficients of `v_j` in `g v_{j + 1}` over `j ≤ d`, where `v_j` are the columns
of `v` and `g` lies in the group `R = positionGroup ε v`. The choice is unique if the `v_j` are
independent, see `IsPosition.lowersFlag_unique`. -/
def positionSum (g : positionGroup ε v) : ℂ :=
  Exists.choose g.prop

/-- The matrix `g - 1` lowers the flag of the columns of `v`, with coefficient sum
`positionSum g`. -/
lemma lowersFlag_positionSum (g : positionGroup ε v) :
    LowersFlag d v ((g : Matrix n n ℂ) - 1) (positionSum g) := Exists.choose_spec g.prop

/-- For `g` in `positionGroup ε v`, the matrix `g - 1` maps the columns of `v` into the span of
the first `d` columns. -/
lemma exists_sub_one_mul_eq_initCols_mul (g : positionGroup ε v) :
    ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ, ((g : Matrix n n ℂ) - 1) * v = initCols v * N :=
  let ⟨N, _, hN, _⟩ := lowersFlag_positionSum g; ⟨N, hN⟩

namespace IsPosition

/-- For a position `(v, i₀)`, the sum of the coefficients of `v_j` in `g v_{j + 1}` is additive on
the group `positionGroup ε v`. -/
lemma positionSum_mul (hP : IsPosition ε η d v i₀) (g₁ g₂ : positionGroup ε v) :
    positionSum (g₁ * g₂) = positionSum g₁ + positionSum g₂ :=
  hP.lowersFlag_unique (lowersFlag_positionSum (g₁ * g₂))
    ((lowersFlag_positionSum g₁).mul (lowersFlag_positionSum g₂))

/-- For a position `(v, i₀)`, the group `positionGroup ε v` of the `g` for which `g - 1` lowers the
flag of the columns of `v` is closed in `U(ε)`. -/
lemma isClosed_positionGroup (hP : IsPosition ε η d v i₀) :
    IsClosed (positionGroup ε v : Set (USign ε)) := by
  -- In coordinates `Z` along `v₁, …, v_d` the matrix of `g - 1` is `Z (g - 1) v`.
  obtain ⟨Z, -, hZ : Z * initCols v = 1⟩ := hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  let N (g : USign ε) : Matrix (Fin d) (Fin (d + 1)) ℂ := Z * (((g : Matrix n n ℂ) - 1) * v)
  have h_eq : (positionGroup ε v : Set (USign ε)) =
      {g : USign ε | ∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N g a b = 0} ∩
      {g : USign ε | ((g : Matrix n n ℂ) - 1) * v = initCols v * N g} := by
    refine Set.ext fun g ↦ ⟨?_, fun ⟨h_tri, h_mul⟩ ↦ ⟨_, N g, h_tri, h_mul, rfl⟩⟩
    rintro ⟨σ, N₀, h_tri, h_mul, -⟩
    obtain rfl : N₀ = N g := by
      simp only [N, h_mul, ← Matrix.mul_assoc Z (initCols v), hZ, Matrix.one_mul]
    exact ⟨h_tri, h_mul⟩
  simp only [h_eq, Set.ofPred_forall]
  exact (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
    isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- For a position `(v, i₀)` and `g` in the group `positionGroup ε v`, the image of `(g - 1) i₀` is
orthogonal to the columns of `v` for the form of signs `ε`. -/
lemma vec_orthogonal_sub_one_mul (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    vᴴ * signMatrix ε * (((g : Matrix n n ℂ) - 1) * i₀) = 0 := by
  -- The adjoint `Y† = g⁻¹ - 1` maps the columns of `v` into the span of the first `d` columns.
  set Y : Matrix n n ℂ := (g : Matrix n n ℂ) - 1 with hY
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ,
      formAdjoint ε ε Y * v = initCols v * N := by
    simpa [hY, formAdjoint_sub_one] using exists_sub_one_mul_eq_initCols_mul g⁻¹
  calc vᴴ * signMatrix ε * (Y * i₀) = (formAdjoint ε ε Y * v)ᴴ * signMatrix ε * i₀ := by
        simp [formAdjoint, IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc,
          signMatrix_mul_self]
    _ = Nᴴ * ((initCols v)ᴴ * signMatrix ε * i₀) := by
        simp only [hN, conjTranspose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hP.initCols_orthogonal, Matrix.mul_zero]

/-- Let `(v, i₀)` be a position: the `d + 1` columns of `v` are independent, their products for the
form of signs `ε` vanish except that the last has norm `±1`, `i₀` is an isometry of `(ℂ^m, η)` into
their orthogonal complement, and `card n = card m + 2 d + 1`. Let `g` lie in `positionGroup ε v`, so
`g` is in `U(ε)` and `g - 1` maps each column of `v` into the span of the earlier ones. Then `g`
acts by `i₀† g i₀` on the image of `i₀` modulo the span of the first `d` columns of `v`. -/
lemma inducesOn (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    InducesOn d v i₀ ((g : Matrix n n ℂ) - 1)
      (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀ - 1) := by
  set Y : Matrix n n ℂ := (g : Matrix n n ℂ) - 1 with hY
  have h_orth : vᴴ * signMatrix ε * (Y * i₀) = 0 := hP.vec_orthogonal_sub_one_mul g
  -- Write `Y i₀ = i₀ T₁ + v T₂`; the last row of `T₂` vanishes, as `v_{d + 1}` has norm `±1`.
  obtain ⟨T, hT_cols : Y * i₀ = fromCols i₀ v * T⟩ :=
    hP.exists_eq_of_orthogonal (congrArg (·.submatrix Fin.castSucc id) h_orth)
  have hT : Y * i₀ = i₀ * toRows₁ T + v * toRows₂ T := by simp [hT_cols, ← fromCols_mul_fromRows]
  have h_top : formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀ - 1 = toRows₁ T :=
    calc _ = formAdjoint ε η i₀ * (Y * i₀) := by
          simp [hY, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hP.formAdjoint_mul_self]
      _ = toRows₁ T := by
          simp [hT, Matrix.mul_add, ← Matrix.mul_assoc, hP.formAdjoint_mul_self,
            hP.formAdjoint_mul_vec]
  have h_last (j : m) : T (Sum.inr (Fin.last d)) j = 0 := by
    have h_gram : vᴴ * signMatrix ε * v * toRows₂ T = 0 := by
      rwa [hT, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.vec_orthogonal,
        Matrix.zero_mul, zero_add] at h_orth
    have h_entry :
        (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) * T (Sum.inr (Fin.last d)) j = 0 := by
      simpa [Matrix.mul_apply (M := vᴴ * signMatrix ε * v), hP.gram_eq_zero, Fin.sum_univ_castSucc,
        Fin.castSucc_ne_last] using congrFun₂ h_gram (Fin.last d) j
    obtain h_norm | h_norm := hP.gram_last_eq_sign <;> simpa [h_norm] using h_entry
  refine ⟨(toRows₂ T).submatrix Fin.castSucc id, ?_⟩
  rw [hT, h_top, add_right_inj]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, h_last, initCols]

/-- Let `(v, i₀)` be a position: the `d + 1` columns of `v` are independent, their products for the
form of signs `ε` vanish except that the last has norm `±1`, `i₀` is an isometry of `(ℂ^m, η)` into
their orthogonal complement, and `card n = card m + 2 d + 1`. Then `g ↦ i₀† g i₀` is multiplicative
on the group `positionGroup ε v` of the `g` in `U(ε)` such that `g - 1` maps each column of `v` into
the span of the earlier ones. -/
lemma formAdjoint_conj_mul (hP : IsPosition ε η d v i₀) (g₁ g₂ : positionGroup ε v) :
    formAdjoint ε η i₀ * (↑(g₁ * g₂) : Matrix n n ℂ) * i₀ =
      formAdjoint ε η i₀ * (g₁ : Matrix n n ℂ) * i₀ *
        (formAdjoint ε η i₀ * (g₂ : Matrix n n ℂ) * i₀) := by
  obtain ⟨N, hN⟩ := exists_sub_one_mul_eq_initCols_mul g₁
  obtain ⟨C, h_act⟩ : ∃ C : Matrix (Fin d) m ℂ, (g₂ : Matrix n n ℂ) * i₀ =
      i₀ * (formAdjoint ε η i₀ * (g₂ : Matrix n n ℂ) * i₀) + initCols v * C := by
    simpa [InducesOn, Matrix.sub_mul, Matrix.mul_sub, sub_add_eq_add_sub] using hP.inducesOn g₂
  -- The element `g₁` preserves the span of `v₁, …, v_d`, on which `i₀†` vanishes.
  have h_zero : formAdjoint ε η i₀ * (g₁ : Matrix n n ℂ) * initCols v = 0 := by
    rw [Matrix.mul_assoc, mul_initCols_eq hN, ← Matrix.mul_assoc]
    simp [mul_initCols, hP.formAdjoint_mul_vec]
  calc formAdjoint ε η i₀ * (↑(g₁ * g₂) : Matrix n n ℂ) * i₀
      = formAdjoint ε η i₀ * (g₁ : Matrix n n ℂ) * ((g₂ : Matrix n n ℂ) * i₀) := by
        simp [Matrix.mul_assoc]
    _ = formAdjoint ε η i₀ * (g₁ : Matrix n n ℂ) * i₀ *
          (formAdjoint ε η i₀ * (g₂ : Matrix n n ℂ) * i₀) := by
        rw [h_act, Matrix.mul_add, ← Matrix.mul_assoc _ _ C, h_zero, Matrix.zero_mul, add_zero,
          ← Matrix.mul_assoc]

/-- For a position `(v, i₀)` and `g` in `positionGroup ε v`, the matrix `i₀† g i₀` preserves the
form of signs `η`, where `i₀† = formAdjoint ε η i₀`. -/
lemma isometry_formAdjoint_conj (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀)ᴴ * signMatrix η *
      (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀) = signMatrix η := by
  refine isometry_of_formAdjoint_mul_self ?_
  have h_adj : formAdjoint η η (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀) =
      formAdjoint ε η i₀ * (↑g⁻¹ : Matrix n n ℂ) * i₀ := by
    simp [formAdjoint_mul (η := ε), formAdjoint_formAdjoint, formAdjoint_val, Matrix.mul_assoc]
  simpa [h_adj, hP.formAdjoint_mul_self] using (hP.formAdjoint_conj_mul g⁻¹ g).symm

/-- The map `g ↦ g' = i₀† g i₀` from the group `positionGroup ε v` of a position `(v, i₀)` to
`U(η)`, where `i₀† = formAdjoint ε η i₀`. -/
def inducedHom (hP : IsPosition ε η d v i₀) : positionGroup ε v →* USign η :=
  MonoidHom.mk'
    (fun g ↦ U.of IsHermitianInvolution.isUnit (formAdjoint ε η i₀ * g.val.val.val * i₀)
      (hP.isometry_formAdjoint_conj g))
    fun g₁ g₂ ↦ Subtype.ext (Units.ext (hP.formAdjoint_conj_mul g₁ g₂))

lemma inducedHom_val (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    (hP.inducedHom g : Matrix m m ℂ) = formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀ := rfl

/-- For a position `(v, i₀)`, if `g` in `positionGroup ε v` acts by `y` on the image of `i₀` modulo
the span of the first `d` columns of `v`, then `y` is the image `i₀† g i₀` of `g` in `U(η)`. -/
lemma inducedHom_eq (hP : IsPosition ε η d v i₀) {g : positionGroup ε v} {y : USign η}
    (h_induces : InducesOn d v i₀ ((g : Matrix n n ℂ) - 1) ((y : Matrix m m ℂ) - 1)) :
    hP.inducedHom g = y := by
  obtain ⟨C, hC⟩ := h_induces
  have h_adj : formAdjoint ε η i₀ * (((g : Matrix n n ℂ) - 1) * i₀) = (y : Matrix m m ℂ) - 1 := by
    simp [hC, Matrix.mul_add, ← Matrix.mul_assoc, hP.formAdjoint_mul_self, mul_initCols,
      hP.formAdjoint_mul_vec]
  refine Subtype.ext (Units.ext ?_)
  simpa [inducedHom_val, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hP.formAdjoint_mul_self]
    using h_adj

/-- The function `θ g = c_l g * conj (c_k g') * exp (conj (σ g) - σ g)` on the group of a position
`(v, i₀)`. Here `l` and `k` are integer vectors, doubled Harish-Chandra parameters for `U(ε)` and
`U(η)`; `c_l`, `c_k` are their discrete series coefficients `HCParam.dsCoeff`, given by
Flensted-Jensen's normalised integral over the maximal compact subgroup (`HCParam.flenstedJensen`);
`g' = inducedHom g = i₀† g i₀`; and `σ` is the sum `positionSum`. -/
def periodIntegrand (hP : IsPosition ε η d v i₀) (l : HCParam ε) (k : HCParam η)
    (g : positionGroup ε v) : ℂ :=
  l.dsCoeff (g : Matrix n n ℂ) * conj (k.dsCoeff (hP.inducedHom g : Matrix m m ℂ)) *
    Complex.exp (conj (positionSum g) - positionSum g)

/-- Let `(v, i₀)` be a position: the `d + 1` columns of `v` are independent, their products for the
form of signs `ε` vanish except that the last has norm `±1`, `i₀` is an isometry of `(ℂ^m, η)` into
their orthogonal complement, and `card n = card m + 2 d + 1`. Every `y` in the unitary group
`U(η) = USign η` of the form of signs `η` is the image `i₀† g i₀` of an element `g` of
`positionGroup ε v` that acts by `y` on the image of `i₀` and fixes its orthogonal complement. -/
lemma exists_inducedHom_eq (hP : IsPosition ε η d v i₀) (y : USign η) :
    ∃ g : positionGroup ε v, hP.inducedHom g = y ∧
      (g : Matrix n n ℂ) - 1 = i₀ * ((y : Matrix m m ℂ) - 1) * formAdjoint ε η i₀ := by
  -- Extend `y` by the identity on the complement; the adjoint is the extension of `y⁻¹`.
  let A (z : USign η) : Matrix n n ℂ := 1 - i₀ * (1 - (z : Matrix m m ℂ)) * formAdjoint ε η i₀
  have h_cancel (M : Matrix m n ℂ) : formAdjoint ε η i₀ * (i₀ * M) = M := by
    simp [← Matrix.mul_assoc, hP.formAdjoint_mul_self]
  have h_sub : A y - 1 = i₀ * ((y : Matrix m m ℂ) - 1) * formAdjoint ε η i₀ := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul]
  have h_adj : formAdjoint ε ε (A y) = A y⁻¹ := by
    simp [A, formAdjoint_sub, formAdjoint_mul (η := η), formAdjoint_formAdjoint, formAdjoint_val,
      formAdjoint_one, Matrix.mul_assoc]
  have h_unitary : formAdjoint ε ε (A y) * A y = 1 := by
    have h_inv (M : Matrix m n ℂ) : (↑y⁻¹ : Matrix m m ℂ) * ((y : Matrix m m ℂ) * M) = M := by
      simp [← Matrix.mul_assoc]
    rw [h_adj]
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h_cancel, h_inv, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have h_lowers : LowersFlag d v (A y - 1) 0 :=
    ⟨0, by simp, by simp [h_sub, Matrix.mul_assoc, hP.formAdjoint_mul_vec], by simp⟩
  have h_induced : formAdjoint ε η i₀ * A y * i₀ = (y : Matrix m m ℂ) := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hP.formAdjoint_mul_self, h_cancel]
  exact ⟨⟨U.of IsHermitianInvolution.isUnit (A y) (isometry_of_formAdjoint_mul_self h_unitary), 0,
    h_lowers⟩, Subtype.ext (Units.ext h_induced), h_sub⟩

end IsPosition

/-- Let `(v, i₀)` be a stationary position for the parameters `l` and `k`, where `e` and `e'` place
the common coordinates `X` in `n` and `m`, and let `l` be steep: on `X` its sign is `+1` and its
weight is `0`, and on the other coordinates the signs alternate and the weight decreases strictly in
`[-3 B, -B]`. On `X` let `η = 1` and the weight of the lowest `K`-type of `k` vanish; let this
weight be nonnegative, and at most `3 B` unless `U(η)` is compact.

For `g` in the group `positionGroup ε v` let `g' = inducedHom g = i₀† g i₀`, and let `σ g` be
`positionSum g`, the sum over `j ≤ d` of the coefficient of `v_j` in `(g - 1) v_{j + 1}`. Then
`g ↦ (g, g')` and `φ = σ - conj σ` satisfy the hypotheses `IsLaplaceDatum` of Laplace's method:
`φ` is additive and imaginary and is the difference of the phases at `(g - 1, g' - 1)`, the traces
of `g - 1` and `g' - 1` agree, the conditions above on the weights hold, and the image of the map
contains `U(X)`, embedded diagonally. -/
theorem IsStationary.isLaplaceDatum [Fintype X] [DecidableEq X] {l : HCParam ε} {k : HCParam η}
    {M M' : ℕ} {e : X ⊕ Fin M ≃ n} {e' : X ⊕ Fin M' ≃ m} {B : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B) :
    IsLaplaceDatum l k ((positionGroup ε v).subtype.prod hP.inducedHom) (e' ∘ Sum.inl) B e
      fun g : positionGroup ε v ↦ positionSum g - conj (positionSum g) := by
  -- The sum is a homomorphism to the additive group of `ℂ`, so it sends inverses to negatives.
  have h_inv (g : positionGroup ε v) : positionSum g⁻¹ = -positionSum g :=
    (MonoidHom.mk' (Multiplicative.ofAdd ∘ positionSum) hP.positionSum_mul).map_inv g
  -- The adjoint of `g - 1` is `g⁻¹ - 1`, which lowers the flag with the opposite sum.
  have h_adj (g : positionGroup ε v) :
      LowersFlag d v (formAdjoint ε ε ((g : Matrix n n ℂ) - 1)) (-positionSum g) := by
    simpa [formAdjoint_sub_one, ← h_inv] using lowersFlag_positionSum g⁻¹
  refine
    { toIsSteep := h_steep
      phase_eq := fun g ↦ by
        rw [sub_eq_add_neg (positionSum g), ← map_neg]
        exact hP.phase_eq (lowersFlag_positionSum g) (hP.inducesOn g) (h_adj g)
      trace_eq := fun g ↦ hP.trace_eq (lowersFlag_positionSum g) (hP.inducesOn g) (h_adj g)
      phase_mul := fun g₁ g₂ ↦ by rw [hP.positionSum_mul, map_add, add_sub_add_comm]
      re_phase_eq_zero := fun g ↦ by simp
      sign_weight_right := fun x ↦ ⟨h_sign_inl x, h_weight_inl x⟩
      weight_nonneg_and_le := fun i i' ↦ ⟨h_weight_nonneg i, h_weight_le i i'⟩
      exists_diagonal := fun u hu ↦ ?_ }
  -- As `i₀ = 1` on `ℂ^X`, the copy of `U(η)` contains `U(X)`, embedded diagonally.
  obtain ⟨y, hy⟩ : ∃ y : USign η, (y : Matrix m m ℂ) - 1 =
      inclMatrix ℂ (e' ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e' ∘ Sum.inl))ᴴ :=
    exists_unitary_sub_one_eq_inclMatrix e' h_sign_inl (mem_unitaryGroup_iff'.1 hu)
  obtain ⟨g, rfl, hg⟩ := hP.exists_inducedHom_eq y
  have h_inc : i₀ * inclMatrix ℂ (e' ∘ Sum.inl) = inclMatrix ℂ (e ∘ Sum.inl) := by
    rw [mul_inclMatrix]
    ext i x
    simp [inclMatrix, hP.apply_inl, Matrix.one_apply]
  have h_inc_adj : (inclMatrix ℂ (e' ∘ Sum.inl))ᴴ * formAdjoint ε η i₀ =
      (inclMatrix ℂ (e ∘ Sum.inl))ᴴ := by
    rw [← formAdjoint_inclMatrix (τ := e' ∘ Sum.inl) h_sign_inl, ← formAdjoint_mul, h_inc,
      formAdjoint_inclMatrix (τ := e ∘ Sum.inl) h_steep.sign_inl]
  refine ⟨g, Prod.ext ?_ hy⟩
  show (g : Matrix n n ℂ) - 1 =
    inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ
  rw [hg, hy, Matrix.mul_assoc, Matrix.mul_assoc, h_inc_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    h_inc]

/-- **Lower bound for the period over the group of a position.** Let the integer vectors `l = 2 λ`
and `k = 2 λ'` be doubled Harish-Chandra parameters for `U(ε)` and `U(η)`. The weight of `l` is
`l.lowestKType = λ + ρ - 2 ρ_c`, the highest weight of the lowest `K`-type, and likewise for `k`.
Take a stationary position `(v, i₀)` of `U(η)` in `U(ε)`: the weight `μ` of `l`, as a diagonal
matrix, takes each of the first `d` columns of `v` to the next, `i₀† μ i₀` is the weight of `k`, and
`i₀` is the identity on the coordinates `X`, placed in `n` and `m` by `e` and `e'`. Let `l` be steep
with `B ≥ 1`. Let the weight of `k` vanish on `X`, where the signs are `+1`, be nonnegative, and be
at most `3 B` unless `U(η)` is compact. Let `L` bound the entries of `l` and `k`, let `β ≥ 10 ^ 12`
be at least `N + L`, where `N = card n + card m`, and let `h ≥ 10 ^ 30 (N² log β)³`. Let
`l.HasLargeGap h` hold: the entries of `l` are distinct, congruent to `card n - 1` mod 2, and
`|λ i - λ j| ≥ 500 (card n)³ + h` whenever `ε i ≠ ε j`. Let `k.HasLargeGap h` hold, the same
condition for `λ'`, `η` and `m`. Then `periodIntegrand` is integrable for every right invariant
measure `ν` on `positionGroup ε v` that is finite on compact sets, and the volume of the set of `g`
with operator norms `‖g‖, ‖i₀† g i₀‖ ≤ β + 1` is at most `β ^ (20 N²)` times the norm of its
integral.

Here `positionGroup ε v` is the group of the `g` in `U(ε)` such that, for `j ≤ d + 1`, `g - 1` maps
the span of `v_1, …, v_j` into that of `v_1, …, v_{j - 1}`. -/
theorem IsStationary.integrable_periodIntegrand_and_measure_le [Fintype X] [DecidableEq X]
    [Nonempty n] [Nonempty m] {l : HCParam ε} {k : HCParam η} {M M' L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin M' ≃ m} {B β : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e) (hB : 1 ≤ B)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B)
    (hl_gap : l.HasLargeGap h) (hk_gap : k.HasLargeGap h)
    (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_card : Fintype.card n + Fintype.card m + L ≤ β)
    (hh : 10 ^ 30 * ((Fintype.card n + Fintype.card m) ^ 2 * β.log) ^ 3 ≤ h)
    (ν : Measure (positionGroup ε v)) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] :
    Integrable (hP.periodIntegrand l k) ν ∧
    ν {g : positionGroup ε v |
        ‖(g : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖(hP.inducedHom g : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (Fintype.card n + Fintype.card m) ^ 2) *
        ‖∫ g : positionGroup ε v, hP.periodIntegrand l k g ∂ν‖) := by
  let j : positionGroup ε v →* USign ε × USign η := (positionGroup ε v).subtype.prod hP.inducedHom
  have h_integrand_eq : hP.periodIntegrand l k = l.laplaceIntegrand k j
      fun g : positionGroup ε v ↦ positionSum g - conj (positionSum g) := by
    ext g
    simp [IsPosition.periodIntegrand, HCParam.laplaceIntegrand, j]
  have h_cont : Continuous fun g : positionGroup ε v ↦ (j g).2 := by
    simp only [continuous_U_iff_matrix, j, MonoidHom.prod_apply, IsPosition.inducedHom_val]
    fun_prop
  rw [h_integrand_eq]
  exact (hP.isLaplaceDatum h_steep h_sign_inl h_weight_inl h_weight_nonneg
    h_weight_le).laplace_method ν hP.isClosed_positionGroup.isProperMap_subtypeVal h_cont hl_gap
    hk_gap hB hl_le hk_le hβ h_card hh

/-- **The period over a group that maps onto the group of a position.** Let `(v, i₀)` be a
stationary position of `U(η)` in `U(ε)` for the parameters `l = 2 λ` and `k = 2 λ'`: the columns
`v₁, …, v_{d + 1}` of `v` are independent, their products vanish except that the last has norm
`±1`, `i₀` is an isometry into their orthogonal complement and the identity on the common
coordinates `X` (placed by `e`, `e'`), the weight `μ = l.lowestKType`, as a diagonal matrix, takes
`v_j` to `v_{j + 1}`, and `i₀† μ i₀` is `μ' = k.lowestKType`. Let `l` be steep with `B ≥ 1`: on
`X` the signs are `+1` and `μ = 0`, and off `X` the signs alternate and `μ` decreases strictly in
`[-3 B, -B]`. Let `μ'` vanish on `X`, where the signs are `+1`, be nonnegative, and be at most `3 B`
unless `U(η)` is compact. Let `HasLargeGap h` hold for `l` and `k`: the entries are distinct, of
the parity of the dimension minus one, and entries of `λ` (resp. `λ'`) of opposite signs differ by
at least `500 (dimension)³ + h`, the dimension being `card n` (resp. `card m`). Let `L` bound the
entries of `l` and `k`, `N = card n + card m`, `β ≥ 10 ^ 12`, `β ≥ N + L` and
`h ≥ 10 ^ 30 (N² log β)³`.

Let `j : S →* U(ε) × U(η)` and write `j s = (g, g')`.
Let `s ↦ g` be proper and onto `positionGroup ε v`, let `g - 1` take each `v_j` into the span of
the earlier ones, with `σ s` the sum of the coefficients of `v_j` in `(g - 1) v_{j + 1}`, and let
`g` act by `g'` on the image of `i₀` modulo `v₁, …, v_d`. For a right invariant measure `ν` on `S`
that is finite on compact sets, the volume of the set where `‖g‖, ‖g'‖ ≤ β + 1` is at most
`β ^ (20 N²)` times the norm of the integral of
`laplaceIntegrand = c_l g * conj (c_k g') * exp (conj (σ s) - σ s)`, with the discrete series
coefficients `c_l`, `c_k`. -/
theorem IsStationary.period_lower_bound_of_surjective [Fintype X] [DecidableEq X] [Nonempty n]
    [Nonempty m] {l : HCParam ε} {k : HCParam η} {M M' L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin M' ≃ m} {B β : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e) (hB : 1 ≤ B)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B)
    (hl_gap : l.HasLargeGap h) (hk_gap : k.HasLargeGap h)
    (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_card : Fintype.card n + Fintype.card m + L ≤ β)
    (hh : 10 ^ 30 * ((Fintype.card n + Fintype.card m) ^ 2 * β.log) ^ 3 ≤ h)
    {S : Type} [Group S] [TopologicalSpace S] [MeasurableSpace S] [MeasurableMul S] [BorelSpace S]
    (ν : Measure S) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    {j : S →* USign ε × USign η} {σ : S → ℂ} (h_proper : IsProperMap fun s : S ↦ (j s).1)
    (h_onto : ∀ g ∈ positionGroup ε v, ∃ s : S, (j s).1 = g)
    (h_lowers : ∀ s : S, LowersFlag d v (((j s).1 : Matrix n n ℂ) - 1) (σ s))
    (h_induces : ∀ s : S,
      InducesOn d v i₀ (((j s).1 : Matrix n n ℂ) - 1) (((j s).2 : Matrix m m ℂ) - 1)) :
    ν {s : S | ‖((j s).1 : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖((j s).2 : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (Fintype.card n + Fintype.card m) ^ 2) *
        ‖∫ s : S, l.laplaceIntegrand k j (fun s : S ↦ σ s - conj (σ s)) s ∂ν‖) := by
  -- Apply the bound for `R = positionGroup ε v` to the image of `ν` under `f : s ↦ g`.
  let f : S →* positionGroup ε v :=
    ((MonoidHom.fst (USign ε) (USign η)).comp j).codRestrict _ fun s ↦ ⟨σ s, h_lowers s⟩
  have hf_val (s : S) : (f s : USign ε) = (j s).1 := rfl
  have hf : Measurable f := (h_proper.continuous.subtype_mk _).measurable
  have : (ν.map f).IsMulRightInvariant := ⟨fun g ↦ by
    obtain ⟨t, rfl⟩ : ∃ t : S, f t = g := (h_onto g g.prop).imp fun _ ↦ Subtype.ext
    conv_rhs => rw [← map_mul_right_eq_self ν t]
    simp (disch := fun_prop) only [Measure.map_map, Function.comp_def, map_mul]⟩
  have : IsFiniteMeasureOnCompacts (ν.map f) := ⟨fun K hK ↦ by
    rw [Measure.map_apply hf hK.measurableSet, ← Set.preimage_image_eq K Subtype.val_injective]
    exact (h_proper.isCompact_preimage (hK.image continuous_subtype_val)).measure_lt_top⟩
  obtain ⟨h_int, h_vol⟩ := hP.integrable_periodIntegrand_and_measure_le h_steep hB h_sign_inl
    h_weight_inl
    h_weight_nonneg h_weight_le hl_gap hk_gap hl_le hk_le hβ h_card hh (ν.map f)
  -- The image `g'` in `U(η)` and the sum `σ` are determined by `g`.
  have h_snd (s : S) : hP.inducedHom (f s) = (j s).2 := hP.inducedHom_eq (h_induces s)
  have h_sum (s : S) : positionSum (f s) = σ s :=
    hP.lowersFlag_unique (lowersFlag_positionSum (f s)) (h_lowers s)
  have h_integrand (s : S) : hP.periodIntegrand l k (f s) =
      l.laplaceIntegrand k j (fun s : S ↦ σ s - conj (σ s)) s := by
    simp [IsPosition.periodIntegrand, HCParam.laplaceIntegrand, hf_val, h_snd, h_sum]
  rw [integral_map hf.aemeasurable h_int.aestronglyMeasurable] at h_vol
  simpa only [Set.preimage_ofPred_eq, hf_val, h_snd, h_integrand] using
    (Measure.le_map_apply hf.aemeasurable _).trans h_vol

end New.DiscreteSeries

end

/-! ## Restriction to `U(ε)` -/

section RestrictionLemma

open Matrix Fintype MeasureTheory ComplexConjugate Norms.L2Operator

namespace New.DiscreteSeries

variable {n X : Type} [Fintype n] [DecidableEq n] [Fintype X] {ε : n → ℤˣ}

/-- Let `(v, i₀)` be a position of `U(ε)` in `U(ε ⊕ 1)` with one vector `v₁`, the only column of
`v`. If `v₁` has norm `1` for the form `ε ⊕ 1`, the matrix `(i₀, v₁)` preserves that form. -/
lemma IsPosition.gram_fromCols {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    (hP : IsPosition (Sum.elim ε 1) ε 0 v i₀)
    (h_norm : (vᴴ * signMatrix (Sum.elim ε (1 : Unit → ℤˣ)) * v) 0 0 = 1) :
    (fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * signMatrix (Sum.elim ε 1) *
      fromCols i₀ (replicateCol Unit (v.col 0)) = signMatrix (Sum.elim ε 1) := by
  have h_herm : ((fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * signMatrix (Sum.elim ε 1) *
      fromCols i₀ (replicateCol Unit (v.col 0))).IsHermitian :=
    isHermitian_conjTranspose_mul_mul _ (by simp [IsHermitian, signMatrix])
  refine Eq.trans ?_ (signMatrix_sum ε 1)
  -- The blocks: `i₀` is an isometry, `v₁` is orthogonal to its image (twice), `v₁` has norm `1`.
  ext (a | a) (b | b)
  · exact congrFun₂ hP.isometry a b
  · exact congrFun₂ hP.orthogonal a 0
  · rw [← h_herm.apply, fromBlocks_apply₂₁, Matrix.zero_apply, star_eq_zero]
    exact congrFun₂ hP.orthogonal b 0
  · exact h_norm.trans (by simp)

/-- For `w` in `U(ε ⊕ 1)` and `g` in `U(ε)`: `w (g ⊕ 1) w⁻¹ - 1 = w ((g - 1) ⊕ 0) w⁻¹`. -/
lemma conj_inl_sub_one (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) (g : USign ε) :
    ((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1 =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 *
        (↑(w⁻¹) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) := by
  have h_block : (U.inl ε (1 : Unit → ℤˣ) g : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1 =
      fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 := by
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  simp [← h_block, mul_sub_one, sub_mul]

/-- If `g` in `U(ε)` is within `1` of the identity, then `‖w (g ⊕ 1) w⁻¹‖ ≤ 1 + ‖w‖²` for `w` in
`U(ε ⊕ 1)`, in the `L²` operator norm. -/
lemma norm_conj_inl_le (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) {g : USign ε}
    (hg : ‖(g : Matrix n n ℂ) - 1‖ ≤ 1) :
    ‖((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤
      1 + ‖(w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 := by
  set W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := ↑w
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 with hY
  have hY_le : ‖Y‖ ≤ 1 := by rwa [hY, norm_fromBlocks_zero_zero, norm_zero,
    max_eq_left (norm_nonneg _)]
  calc ‖((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖
      = ‖1 + W * Y * (↑(w⁻¹) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ := by
        rw [← conj_inl_sub_one w g, add_sub_cancel]
    _ ≤ 1 + ‖W‖ * ‖Y‖ * ‖W‖ := (norm_add_le _ _).trans
        (add_le_add norm_one.le (norm_mul₃_le.trans_eq (by rw [U.norm_inv w])))
    _ ≤ 1 + ‖W‖ * 1 * ‖W‖ := by gcongr
    _ = 1 + ‖W‖ ^ 2 := by ring

/-- For `w` in `U(ε ⊕ 1)` and `g` in `U(ε)`: `(w (g ⊕ 1) w⁻¹ - 1) w = w ((g - 1) ⊕ 0)`. -/
lemma conj_inl_sub_one_mul (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) (g : USign ε) :
    (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) *
        (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 :=
  (Units.eq_mul_inv_iff_mul_eq _).1 (conj_inl_sub_one w g)

/-- Let `w = (i₀, v₁)` lie in `U(ε ⊕ 1)`, where `v₁` is the only column of `v`. For `g` in `U(ε)`
the element `w (g ⊕ 1) w⁻¹` fixes `v₁`: its difference with `1` lowers the flag of `v`, with sum of
coefficients `0`. -/
lemma lowersFlag_conj_inl_sub_one {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))}
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : USign ε) :
    LowersFlag 0 v
      (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1)
      0 := by
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
    ((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1
  -- Read the last column of `Y w = w ((g - 1) ⊕ 0)`.
  have h_vec : Y * replicateCol Unit (v.col 0) = 0 := by
    have h_eq := conj_inl_sub_one_mul w g
    rw [hw, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at h_eq
    simpa [Y] using h_eq.right
  refine ⟨0, fun a ↦ a.elim0, ?_, Finset.sum_of_isEmpty _⟩
  rw [Matrix.mul_zero]
  ext i b
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  exact congrFun₂ h_vec i ()

/-- Let `w = (i₀, v₁)` lie in `U(ε ⊕ 1)`, where `v₁` is the only column of `v`. For `g` in `U(ε)`,
`InducesOn 0 v i₀` holds: `w (g ⊕ 1) w⁻¹ - 1` acts on the image of `i₀` as `g - 1`. So
`(w (g ⊕ 1) w⁻¹ - 1) i₀ = i₀ (g - 1)`. -/
lemma inducesOn_conj_inl_sub_one {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))}
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : USign ε) :
    InducesOn 0 v i₀
      (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1)
      ((g : Matrix n n ℂ) - 1) := by
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
    ((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1
  -- Read the first block of columns of `Y w = w ((g - 1) ⊕ 0)`.
  have h_image : Y * i₀ = i₀ * ((g : Matrix n n ℂ) - 1) := by
    have h_eq := conj_inl_sub_one_mul w g
    rw [hw, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at h_eq
    simpa [Y] using h_eq.left
  exact ⟨0, by rw [Matrix.mul_zero, add_zero, h_image]⟩

/-- Let `(v, i₀)` be a position of `U(ε)` in `U(ε ⊕ 1)` with `d = 0`: `v` has a single column `v₁`,
of norm `±1` for the form `ε ⊕ 1`, and `i₀` is an isometry of `(ℂ^n, ε)` into its orthogonal
complement. Let `w = (i₀, v₁)` lie in `U(ε ⊕ 1)`. Every element `g` of `positionGroup (ε ⊕ 1) v`,
the stabilizer of `v₁`, has the form `w (y ⊕ 1) w⁻¹` with `y` in `U(ε)`. -/
lemma IsPosition.exists_conj_inl_eq {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))} (hP : IsPosition (Sum.elim ε 1) ε 0 v i₀)
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    {g : USign (Sum.elim ε (1 : Unit → ℤˣ))} (hg : g ∈ positionGroup (Sum.elim ε 1) v) :
    ∃ y : USign ε, w * U.inl ε 1 y * w⁻¹ = g := by
  -- The element `g` acts on the image of `i₀` by some `y` in `U(ε)`, and it fixes `v₁`.
  let y : USign ε := hP.inducedHom ⟨g, hg⟩
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := (g : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1
  have h_image : Y * i₀ = i₀ * ((y : Matrix n n ℂ) - 1) := by
    obtain ⟨C, hC⟩ : InducesOn 0 v i₀ Y ((y : Matrix n n ℂ) - 1) := hP.inducesOn ⟨g, hg⟩
    rw [hC, Subsingleton.elim C 0, Matrix.mul_zero, add_zero]
  have h_vec : Y * replicateCol Unit (v.col 0) = 0 := by
    obtain ⟨N, hN : Y * v = initCols v * N⟩ := exists_sub_one_mul_eq_initCols_mul ⟨g, hg⟩
    rw [Subsingleton.elim N 0, Matrix.mul_zero] at hN
    ext i b
    exact congrFun₂ hN i 0
  have h_cols : Y * (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((y : Matrix n n ℂ) - 1) 0 0 0 := by
    simp [hw, mul_fromCols, fromCols_mul_fromBlocks, h_image, h_vec]
  refine ⟨y, Subtype.ext (Units.ext (sub_left_injective (b := 1) ?_))⟩
  exact (Units.mul_left_inj _).1 ((conj_inl_sub_one_mul w y).trans h_cols.symm)

omit [Fintype X] [DecidableEq n] in
/-- If `l` is steep (so its weight is `0` on `X` and in `[-3 B, -B]` elsewhere) and has a large gap,
the weight of the lowest `K`-type of `-l` lies in `[0, 3 B]`. -/
lemma IsSteep.lowestKType_neg_mem {B : ℝ} {l : HCParam ε} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    (h_steep : IsSteep l B e) (hl_gap : l.HasLargeGap h) (hB : 0 ≤ B) (i : n) :
    ((-l).lowestKType i : ℝ) ∈ Set.Icc 0 (3 * B) := by
  obtain ⟨x | a, rfl⟩ := e.surjective i
  · simpa [h_steep.weight_eq_zero] using hB
  · obtain ⟨h_lower, h_upper⟩ := h_steep.weight_mem a
    have h_neg : ((-l).lowestKType (e (Sum.inr a)) : ℝ) = -l.lowestKType (e (Sum.inr a)) := by simp
    exact ⟨by linarith, by linarith⟩

/-- If the entries of `i₀` and of the only column of `v` have norm at most `R`, then the square
matrix `(i₀, v)` of size `card n + 1` has squared operator norm at most `(card n + 1)⁴ R²`. -/
lemma sq_norm_fromCols_le {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ} {R : ℝ}
    (hv : ∀ (i : n ⊕ Unit) (a : Fin 1), ‖v i a‖ ≤ R)
    (hi₀ : ∀ (i : n ⊕ Unit) (a : n), ‖i₀ i a‖ ≤ R) :
    ‖fromCols i₀ (replicateCol Unit (v.col 0))‖ ^ 2 ≤ card (n ⊕ Unit) ^ 4 * R ^ 2 := by
  calc _ ≤ (card (n ⊕ Unit) * card (n ⊕ Unit) * R) ^ 2 := by
        gcongr
        refine l2_opNorm_le_of_apply fun i a ↦ ?_
        rcases a with a | a
        exacts [hi₀ i a, hv i 0]
    _ = card (n ⊕ Unit) ^ 4 * R ^ 2 := by ring

/-- Let the integer vectors `l = 2 λ` for `U(ε)` and `-l'` for `U(ε ⊕ 1)` be steep with `B ≥ 1`: on
`X` the signs are `+1` and the weight of the lowest `K`-type is `0`; on the other `M`, resp.
`M + 1`, coordinates the signs are `+, -, +, …` and the weight decreases strictly in `[-3 B, -B]`.
Let `M` be even and let `λ` be a Harish-Chandra parameter with gap `500 (card n)³ + h` between
entries of opposite signs. Then `-l'`, `-l` have a stationary position with one vector `v`: an
isometry `i₀` of `(ℂ^n, ε)` into the orthogonal complement of `v`, the identity on `ℂ^X`, with
`i₀† μ' i₀ = μ` for the weights `μ'`, `μ` of `-l'`, `-l` as diagonal matrices. The form of signs
`ε ⊕ 1` has value `1` at `v`, and the entries of `v`, `i₀` have modulus at most `(6 B) ^ (M + 1)`.
-/
lemma IsSteep.exists_isStationary_conjTranspose_mul_mul_eq_one {B : ℝ} {l : HCParam ε}
    {l' : HCParam (Sum.elim ε (1 : Unit → ℤˣ))} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M) (h_steep : IsSteep l B e)
    (h_steep' : IsSteep (-l') B e') (hB : 1 ≤ B) (hl_gap : l.HasLargeGap h) :
    ∃ (v : Matrix (n ⊕ Unit) (Fin 1) ℂ) (i₀ : Matrix (n ⊕ Unit) n ℂ),
      IsStationary (-l') (-l) e' e 0 v i₀ ∧
      (vᴴ * signMatrix (Sum.elim ε (1 : Unit → ℤˣ)) * v) 0 0 = 1 ∧
      (∀ (i : n ⊕ Unit) (a : Fin 1), ‖v i a‖ ≤ (6 * B) ^ (M + 1)) ∧
      ∀ (i : n ⊕ Unit) (a : n), ‖i₀ i a‖ ≤ (6 * B) ^ (M + 1) := by
  classical
  have h_mono : StrictMono fun a : Fin M ↦ (-l).lowestKType (e (Sum.inr a)) := by
    simpa using h_steep.weight_strictAnti.neg
  obtain ⟨v, i₀, hP, h_norm, h_vec_le, h_isometry_le, -⟩ :=
    h_steep'.exists_isStationary (k := -l) (d := 0) hB rfl h_steep.sign_inl
      (by simp [h_steep.weight_eq_zero]) h_steep.sign_inr h_mono (by linarith) fun a ↦
        h_steep.lowestKType_neg_mem hl_gap (by linarith) (e (Sum.inr a))
  rw [show 6 * B = 3 * B + 3 * B by ring]
  -- The form takes the value `(-1) ^ M` at `v`, and `M` is even.
  exact ⟨v, i₀, hP, h_norm.trans hM.neg_one_pow, h_vec_le, h_isometry_le⟩

/-- **Restriction.** Let the parameter `l = 2 λ` of `U(ε)` be steep for `(X, M, B)` with `M` even
and `B ≥ 1`, and let `l' = 2 λ'` be a parameter of `U(ε ⊕ 1)` with `-l'` steep for `(X, M + 1, B)`.
With `n = card n`, let `HasLargeGap h` hold for both: the entries of `l` (resp. `l'`) are distinct
and of the parity of `n - 1` (resp. `n`), and two entries of `λ` (resp. `λ'`) at coordinates of
opposite sign differ by at least `500 n³ + h` (resp. `500 (n + 1)³ + h`). Let the entries of `l`,
`l'` be bounded by `L`, let `β ≥ 10¹²` bound `2 n + 1 + L` and `(n + 1)⁴ (6 B) ^ (2 M + 2)`, and let
`h ≥ 10³⁰ ((2 n + 1)² log β)³`.

Let `c_l`, `c_l'` be the discrete series coefficients `HCParam.dsCoeff`, given by Flensted-Jensen's
integral over the maximal compact subgroup, divided by the squared norm of the lowest `K`-type. The
measure `volume` on `U(ε)` is the Haar measure `haarU` made from Lebesgue measure by a Cayley chart,
with the compact dual normalisation. Then some `y` in `U(ε ⊕ 1)` with `‖y‖² ≤ β` has:
`β ^ (20 (2 n + 1)²)` times the modulus of the integral over `U(ε)` of
`c_l g * conj (c_l' (y⁻¹ (g ⊕ 1) y))` is at least the volume of `{g | ‖g - 1‖ ≤ 1}`. -/
theorem IsSteep.exists_volume_le_mul_norm_integral_dsCoeff [Nonempty n] {B β : ℝ} {l : HCParam ε}
    {l' : HCParam (Sum.elim ε (1 : Unit → ℤˣ))} {M L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M)
    (h_steep : IsSteep l B e) (h_steep' : IsSteep (-l') B e') (hB : 1 ≤ B)
    (hl : l.HasLargeGap h) (hl' : l'.HasLargeGap h)
    (hL : ∀ a : n, |l a| ≤ L) (hL' : ∀ a : n ⊕ Unit, |l' a| ≤ L) (hβ : 10 ^ 12 ≤ β)
    (hn : card (n ⊕ Unit) + card n + L ≤ β)
    (h_size : card (n ⊕ Unit) ^ 4 * (6 * B) ^ (2 * M + 2) ≤ β)
    (hh : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ h) :
    ∃ y : USign (Sum.elim ε (1 : Unit → ℤˣ)),
      ‖(y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {g : USign ε | ‖(g : Matrix n n ℂ) - 1‖ ≤ 1} ≤
        β ^ (20 * (card (n ⊕ Unit) + card n) ^ 2) *
          ‖∫ g : USign ε, l.dsCoeff g *
            conj (l'.dsCoeff (y⁻¹ * U.inl ε 1 g * y : USign (Sum.elim ε 1)))‖ := by
  -- Take a stationary position `(v, i₀)` of `U(ε)` in `U(ε ⊕ 1)` for the parameters `-l'`, `-l`,
  -- put `w = (i₀, v)` and `y = w⁻¹`, and bound the period over its group `w U(ε) w⁻¹` from below.
  classical
  have h_mem (i : n) : ((-l).lowestKType i : ℝ) ∈ Set.Icc 0 (3 * B) :=
    h_steep.lowestKType_neg_mem hl (by linarith) i
  obtain ⟨v, i₀, hP, h_norm, h_vec_le, h_isometry_le⟩ :=
    h_steep.exists_isStationary_conjTranspose_mul_mul_eq_one hM h_steep' hB hl
  let w : USign (Sum.elim ε (1 : Unit → ℤˣ)) :=
    U.of IsHermitianInvolution.isUnit (fromCols i₀ (replicateCol Unit (v.col 0)))
      (hP.gram_fromCols h_norm)
  have hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)) :=
    rfl
  have hw_norm : ‖(w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β :=
    calc _ ≤ card (n ⊕ Unit) ^ 4 * ((6 * B) ^ (M + 1)) ^ 2 :=
          sq_norm_fromCols_le h_vec_le h_isometry_le
      _ ≤ β := le_of_eq_of_le (by ring) h_size
  -- The first component of `j g = (w (g ⊕ 1) w⁻¹, g)` maps `U(ε)` onto the group of the position.
  let j : USign ε →* USign (Sum.elim ε (1 : Unit → ℤˣ)) × USign ε :=
    ((MulAut.conj w).toMonoidHom.comp (U.inl ε 1)).prod (MonoidHom.id (USign ε))
  have h_proper : IsProperMap fun g : USign ε ↦ (j g).1 :=
    (Homeomorph.smul (ConjAct.toConjAct w)).isProperMap.comp isProperMap_inl
  have h_zero (x : X) : (-l).lowestKType (e (Sum.inl x)) = 0 := by simp [h_steep.weight_eq_zero]
  have h_lowers (g : USign ε) :
      LowersFlag 0 v (((j g).1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) 0 :=
    lowersFlag_conj_inl_sub_one hw g
  have h_induces (g : USign ε) : InducesOn 0 v i₀
      (((j g).1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) (((j g).2 : Matrix n n ℂ) - 1) :=
    inducesOn_conj_inl_sub_one hw g
  let Large : Set (USign ε) := {g : USign ε |
    ‖((j g).1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤ β + 1 ∧ ‖((j g).2 : Matrix n n ℂ)‖ ≤ β + 1}
  have h_period : volume Large ≤ ENNReal.ofReal (β ^ (20 * (card (n ⊕ Unit) + card n) ^ 2) *
      ‖∫ g : USign ε, (-l').laplaceIntegrand (-l) j (fun _ ↦ 0 - conj 0) g‖) :=
    hP.period_lower_bound_of_surjective h_steep' hB h_steep.sign_inl h_zero
      (fun i ↦ mod_cast (h_mem i).left) (fun i _ _ ↦ (h_mem i).right) hl'.neg hl.neg
      (by simpa using hL') (by simpa using hL) hβ hn hh volume h_proper
      (fun _ ↦ hP.exists_conj_inl_eq hw) h_lowers h_induces
  -- The function `laplaceIntegrand` is the integrand of the pairing, and the ball `‖g - 1‖ ≤ 1`
  -- lies in the set whose volume `h_period` bounds.
  have h_integrand (g : USign ε) : (-l').laplaceIntegrand (-l) j (fun _ ↦ 0 - conj 0) g =
      l.dsCoeff g * conj (l'.dsCoeff (w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1))) := by
    rw [HCParam.laplaceIntegrand, dsCoeff_neg hl, dsCoeff_neg hl']
    simp [j, mul_comm]
  have h_ball : {g : USign ε | ‖(g : Matrix n n ℂ) - 1‖ ≤ 1} ⊆ Large := fun g hg ↦
    ⟨(norm_conj_inl_le w hg).trans (by linarith),
      norm_le_add_one_of_norm_sub_one_le (by linarith) hg⟩
  refine ⟨w⁻¹, by rwa [U.norm_inv], ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  simpa only [h_integrand, inv_inv] using (measure_mono h_ball).trans h_period

end New.DiscreteSeries

end RestrictionLemma

end GrhPort5

-- New.Spanning.Bessel.Average
section GrhPort6

/-!
# The group of the Bessel period at a real place

The group `R = U ⋊ H` at one real place, its Haar measure `du dh`, and the integral over `R` that
defines the Bessel function.

Here a shape `𝔰` gives the number of hyperbolic planes and the index set `κ` of the middle block,
`𝔰.G₁` is the unitary group of the hermitian space of that shape, `besselU` (the `U` of
`R = U ⋊ H`) is its block upper unitriangular subgroup, `H` is the image of the unitary group
`U(κ)` under `embedH`, and `besselS` is the Bessel subgroup generated by `besselU` and `H`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

open Matrix MeasureTheory Subgroup

noncomputable section

namespace New

open RealPlace Filling

variable (𝔰 : Shape)

lemma Shape.embedH_mem_besselS (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : embedH h ∈ besselS :=
  mem_partialUnitriangularGroup_of_mem_floorGroup (toBesselH_mem h)

/-- For `h` in `U(κ)` and `g` in `G₁`, conjugation by `embedH h`, the image of `h` in `G₁`,
preserves the unipotent group `besselU`: `embedH h * g * (embedH h)⁻¹ ∈ besselU` if and only if
`g ∈ besselU`. -/
lemma Shape.embedH_conj_mem_besselU_iff (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (g : 𝔰.G₁) :
    embedH h * g * (embedH h)⁻¹ ∈ besselU ↔ g ∈ besselU :=
  (mem_normalizer_iff.1 (besselS_le_normalizer_besselU (𝔰.embedH_mem_besselS h)) g).symm

/-- The group `R = U ⋊ H`, as the subgroup of `G₁ × U(κ)` of pairs `(g, h)` with
`(embedH h)⁻¹ g` in the unipotent group `besselU`. -/
def Shape.besselGraph : Subgroup (𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :=
  .ofDiv {s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) | (embedH s.2)⁻¹ * s.1 ∈ besselU} ⟨1, by simp⟩
    fun s hs t ht ↦ by
    -- For `s = h u` and `t = h' u'`, the unipotent part of `s t⁻¹` is `h' u u'⁻¹ h'⁻¹`.
    simpa [mul_assoc] using (𝔰.embedH_conj_mem_besselU_iff t.2 _).2 (mul_mem hs (inv_mem ht))

lemma Shape.mem_besselGraph {𝔰 : Shape} {s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)} :
    s ∈ 𝔰.besselGraph ↔ (embedH s.2)⁻¹ * s.1 ∈ besselU := Iff.rfl

/-- A pair `s = (g, h)` lies in `R = besselGraph` if and only if `g (embedH h)⁻¹` lies in the
unipotent group `besselU`: as the image `H` of `U(κ)` under `embedH` normalizes this group, the
factor in `H` may be taken on either side. -/
lemma Shape.mem_besselGraph_iff_mul_inv_mem {𝔰 : Shape} {s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)} :
    s ∈ 𝔰.besselGraph ↔ s.1 * (embedH s.2)⁻¹ ∈ besselU := by
  rw [Shape.mem_besselGraph, ← 𝔰.embedH_conj_mem_besselU_iff s.2, mul_inv_cancel_left]

instance : IsClosed (SetLike.coe 𝔰.besselGraph) :=
  (isClosed_of_entries_eq_one mem_besselU).preimage (by fun_prop)

instance : SecondCountableTopology 𝔰.besselGraph :=
  TopologicalSpace.Subtype.secondCountableTopology (SetLike.coe 𝔰.besselGraph)

/-- The coordinates `(u, h) ↦ (h u, h)` on `R`, with inverse `(g, h) ↦ (h⁻¹ g, h)`. -/
@[simps!]
def Shape.besselGraphChart :
    (𝔰.middleGram (1 : ℂ)).besselU × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ≃ₜ 𝔰.besselGraph where
  toFun q := ⟨(embedH q.2 * q.1.1, q.2), by simp [Shape.mem_besselGraph]⟩
  invFun s := (⟨(embedH s.1.2)⁻¹ * s.1.1, s.2⟩, s.1.2)
  left_inv q := by simp
  right_inv s := by simp

/-- The measure `du dh` on `R`. -/
def Shape.besselGraphMeasure : Measure 𝔰.besselGraph :=
  (𝔰.besselHaar.prod volume).map 𝔰.besselGraphChart

instance : 𝔰.besselGraphMeasure.IsOpenPosMeasure :=
  𝔰.besselGraphChart.continuous.isOpenPosMeasure_map 𝔰.besselGraphChart.surjective

/-- The measure `du dh` on `R` is finite on compact sets. -/
instance Shape.besselGraphMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure :=
  Measure.IsFiniteMeasureOnCompacts.map _ 𝔰.besselGraphChart

/-- The measure `du dh` on `R` (`besselGraphMeasure`) is invariant under right multiplication. -/
instance Shape.besselGraphMeasure_isMulRightInvariant :
    𝔰.besselGraphMeasure.IsMulRightInvariant := by
  -- Right multiplication by `h' u'` sends `(u, h)` to `(h'⁻¹ u h' u', h h')`, and conjugation by
  -- `h'⁻¹` preserves `du`.
  refine ⟨𝔰.besselGraphChart.surjective.forall.2 fun (u', h') ↦ ?_⟩
  let conj (u : (𝔰.middleGram (1 : ℂ)).besselU) : (𝔰.middleGram (1 : ℂ)).besselU :=
    ⟨embedH h'⁻¹ * u * (embedH h'⁻¹)⁻¹, (𝔰.embedH_conj_mem_besselU_iff h'⁻¹ _).2 u.2⟩
  have h_conj : MeasurePreserving conj 𝔰.besselHaar 𝔰.besselHaar :=
    measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
      (𝔰.embedH_mem_besselS h'⁻¹)
  have h_semiconj : Function.Semiconj 𝔰.besselGraphChart (Prod.map (conj · * u') (· * h'))
      (· * 𝔰.besselGraphChart (u', h')) :=
    fun q ↦ Subtype.ext (by simp [conj, mul_assoc])
  exact ((𝔰.besselGraphChart.measurable.measurePreserving _).of_semiconj
    ((h_conj.mul_right _ u').prod (measurePreserving_mul_right volume h')) h_semiconj
    (by fun_prop)).map_eq

/-- The measure `du dh` on `R` (`besselGraphMeasure`) is invariant under left multiplication. -/
instance Shape.besselGraphMeasure_isMulLeftInvariant :
    𝔰.besselGraphMeasure.IsMulLeftInvariant := by
  -- Left multiplication by `h' u'` sends `(u, h)` to `(c h * u, h' h)` with `c h = h⁻¹ u' h`: over
  -- each `h` this is a left translation of `U`.
  refine ⟨𝔰.besselGraphChart.surjective.forall.2 fun (u', h') ↦ ?_⟩
  let c (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (𝔰.middleGram (1 : ℂ)).besselU :=
    ⟨embedH k⁻¹ * u' * (embedH k⁻¹)⁻¹, (𝔰.embedH_conj_mem_besselU_iff k⁻¹ _).2 u'.2⟩
  have h_skew : MeasurePreserving (fun q ↦ (h' * q.1, c q.1 * q.2))
      (volume.prod 𝔰.besselHaar) (volume.prod 𝔰.besselHaar) :=
    (measurePreserving_mul_left volume h').skew_product (by fun_prop)
      (.of_forall fun k ↦ map_mul_left_eq_self _ (c k))
  have h_semiconj : Function.Semiconj 𝔰.besselGraphChart (fun q ↦ (c q.2 * q.1, h' * q.2))
      (𝔰.besselGraphChart (u', h') * ·) :=
    fun q ↦ Subtype.ext (by simp [c, mul_assoc])
  exact ((𝔰.besselGraphChart.measurable.measurePreserving _).of_semiconj
    (Measure.measurePreserving_swap.comp (h_skew.comp Measure.measurePreserving_swap)) h_semiconj
    (by fun_prop)).map_eq

instance : 𝔰.besselGraphMeasure.IsHaarMeasure where

namespace DiscreteSeries

variable {𝔰}

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For `s = (g, h)` in `R = besselGraph`, the element `g` lies in the Bessel subgroup
`besselS`. -/
@[simp]
lemma besselGraph_fst_mem_besselS (s : 𝔰.besselGraph) :
    (s : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).1 ∈ besselS := by
  obtain ⟨⟨g, h⟩, h_mem⟩ := s
  rw [Shape.mem_besselGraph_iff_mul_inv_mem] at h_mem
  exact mem_besselS.2 ⟨g * (embedH h)⁻¹, h_mem, embedH h, toBesselH_mem h, by simp⟩

variable {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] {I : Type*} [Fintype I] [DecidableEq I]
  (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

/-- For a Harish-Chandra parameter `l`, with `c_λ = l.dsCoeffInFrame` its discrete-series
coefficient read in the frame of `SignFrame`, a unitary representation `rep` of `U(κ)` and a vector
`v`, the integrand `c_λ(x⁻¹ s y) π(s)⁻¹ v` at `s` in `R`. For `s = (g, h)` the operator `π(s)⁻¹` is
the scalar `wave (-simpleRootSum g)` times `rep h⁻¹` (through `besselValueRep`), where
`wave c = exp (c - conj c)` and `simpleRootSum` is the sum of the superdiagonal frame entries. -/
def besselIntegrand (y : 𝔰.G₁) (s : 𝔰.besselGraph) : EuclideanSpace ℂ I :=
  l.dsCoeffInFrame (x⁻¹ * (s.1.1 * y)) • wave (-simpleRootSum s.1.1) •
    (besselValueRep rep s.1.2⁻¹).1 v

/-- The integral `∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds` over `R` with the measure `du dh`, which defines
the Bessel function. -/
def besselAverage (y : 𝔰.G₁) : EuclideanSpace ℂ I :=
  ∫ s : 𝔰.besselGraph, besselIntegrand l rep x v y s ∂𝔰.besselGraphMeasure

end DiscreteSeries

end New

end

end GrhPort6

-- New.Spanning.Bessel.LargeFunction
section GrhPort7

/-!
# Bessel systems of discrete series type and a Bessel function large at a point

Given a unitary frame that diagonalises the form `New.Shape.J₁`,
`New.Filling.IsDiscreteSeriesBessel` ties an abstract Bessel system `New.BesselSystem` to a discrete
series parameter `l` and a weight `kw` of the subgroup `H = U(X₀)`. Let `𝖴` be the unipotent group
`New.Shape.Form.besselU` and let `R = 𝖴 H` be the Bessel group, realised as the subgroup
`New.Shape.besselGraph` of `G₁ × H`. There is a point `x` of bounded size at which the period of a
discrete series coefficient over `R` is large. For a parameter of large gap, the average of the
coefficient over `R` converges absolutely (`integrable_besselIntegrand`). It is a Bessel function
(`isBesselFunction_besselAverage`) that the kernel of the discrete series reproduces
(`convolve_besselAverage`).

## Main definitions and results

* `New.DiscreteSeries.UnitarySignFrame`: a unitary frame taking `J₁` to the diagonal matrix of signs
  `ε`.
* `New.Filling.IsDiscreteSeriesBessel`: the Bessel system has type `(l, kw)`.
* `New.DiscreteSeries.IsSteep.exists_stationary_point`: a point `x` of bounded length at which the
  period over `R` is large. It carries the stationary position of `U(X₀)` to the standard frame.

Notions from other files:
* `New.Shape.G₁`: the unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on X₀ = ℂ^κ, and one vector z with h(z, z) = −1. Its Gram matrix is
  `splitGram ϱ (middleGram κ 1)`, indexed by `New.Shape.BesselIndex`. Here n = ϱ + 1, k = |κ| and
  r is the dimension of the whole space.
* `New.Shape.besselGraph`: the Bessel group `R = 𝖴 H`, stored as the pairs of an element of G₁ and
  its image in H, with the measure `du dh`.
* `New.simpleRootSum`: the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
* `New.besselLength`: for y in G₁, the infimum of ‖s y‖ + 1 over s in R; it is the length of y.
* `New.HCParam.HasLargeGap l A`: for `l = 2λ` with N coordinates, the entries are distinct, of the
  parity of N − 1, and entries of `λ` at coordinates of opposite sign are 500 N³ + A apart or more.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work. See
`Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

noncomputable section

section BesselType

open Matrix MeasureTheory

/-- A fixed unitary matrix p with pᴴJ₁p the diagonal matrix of the signs ε, where
J₁ = `New.Shape.J₁`. -/
class New.DiscreteSeries.UnitarySignFrame (𝔰 : Shape)
    (ε : outParam (𝔰.BesselIndex → ℤˣ)) extends SignFrame 𝔰.J₁ ε where
  /-- The matrix `p` is unitary. -/
  mem_unitary : matrix.val ∈ unitary (Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)

/-- The Bessel system `B` has type `(l, kw)`: its full function is the Bessel function of the
discrete series of parameter `l`, with values in the representation of `H` of weight `kw`. -/
structure New.Filling.IsDiscreteSeriesBessel {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (B : BesselSystem 𝔰 b f) (l : HCParam ε)
    (kw : ℕ → ℕ) where
  /-- The degree is given by Weyl's dimension polynomial at `l`. -/
  deg_eq : B.deg = weylDimensionPoly l
  /-- After an invertible change of coordinates `A`, the representation on the values is given by
  the transposed Schur matrix of weight `kw` at `gᵀ`. Here `Unit` is a set of places with one
  point. -/
  exists_conj_rep_eq_schur :
    letI V := WeylIndex 𝔰.κ fun _ : Unit ↦ kw
    ∃ (A : Matrix V B.Index ℂ) (A' : Matrix B.Index V ℂ),
      A * A' = 1 ∧
      A' * A = 1 ∧
      ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
        A * (B.rep g).val = (schur (fun _ ↦ kw) fun _ ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A
  /-- The full function is fixed by right convolution with the kernel `l.dsKernel`, carried over
  from `USign ε` by the fixed frame. -/
  integral_dsKernel_mul (y : 𝔰.G₁) (i : B.Index) :
    ∫ x : USign ε, l.dsKernel x * B.besselFn .full (y * DiscreteSeries.frameEquiv.symm x) i =
      B.besselFn .full y i
  /-- The full function is `c ∫_R c_l(x⁻¹ s y) π(s)⁻¹ v ds` for a constant `c`, a point `x` and a
  vector `v`, and the integral converges absolutely. Here `c_l` is the coefficient of `l` and `π`
  is the representation of `R` that is given by `B.rep` on `H` and a character on `𝖴`. -/
  exists_eq_besselAverage : ∃ (c : ℝ) (x : 𝔰.G₁) (v : EuclideanSpace ℂ B.Index), ∀ y : 𝔰.G₁,
    Integrable (DiscreteSeries.besselIntegrand l B.rep x v y) 𝔰.besselGraphMeasure ∧
      B.besselFn .full y = c • DiscreteSeries.besselAverage l B.rep x v y

end BesselType

/-!
## The stationary point

The point `x` carries the stationary position of `H` in `G₁` to the standard frame, by Witt's
theorem.
-/

namespace New

open Matrix Complex Norms.L2Operator ComplexConjugate Finset Fin RealPlace Filling
  IsHermitianInvolution MeasureTheory Subgroup

namespace DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- The measure on `R` unfolds 𝖴∖G₁ to G₁: for measurable `f ≥ 0`, the integral of `f (x s y)` over
`s` in `R` and then over `y` in G₁ for `besselQuotMeasure`, which computes integrals over 𝖴∖G₁,
is the integral of `f` over G₁. -/
lemma lintegral_unfold_besselGraphMeasure {x : 𝔰.G₁} (f : 𝔰.G₁ → ENNReal) (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g = ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
      f (x * (s.val.fst * y)) ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
  -- Write `s = k * u` with `k` in `H` and `u` in `𝖴`. The integrals over `u` and `y` unfold to one
  -- over the whole group, where left invariance removes `x * k`; and `H` has total mass `1`.
  have h_orbit :
      ∫⁻ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          f (x * (embedH k * (u.val * y))) ∂volume ∂𝔰.besselHaar ∂besselQuotMeasure =
        ∫⁻ g : 𝔰.G₁, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (x * (embedH k * g)) :=
    lintegral_orbitMeasure_lintegral
      (f := fun g : 𝔰.G₁ ↦ ∫⁻ k, f (x * (embedH k * g))) (by fun_prop)
  simp (disch := fun_prop) only [Shape.besselGraphMeasure, lintegral_map, lintegral_prod,
    Shape.besselGraphChart_apply_coe, mul_assoc]
  rw [h_orbit, lintegral_lintegral_swap (by fun_prop)]
  simp [← mul_assoc, lintegral_mul_left_eq_self]

/-- For `s` in `besselGraph` (the group `R`), its first component `s.val.fst` lowers the flag of the
frame `e₁, …, e_ϱ, z`: `(s.val.fst - 1) * frameCols = isotropicCols * N` for some strictly
triangular `N`. Here `frameCols` has columns `e₁, …, e_ϱ, z` and `isotropicCols` has columns
`e₁, …, e_ϱ`. The sum of the entries `N a a.succ` is `simpleRootSum s.val.fst`. -/
lemma exists_sub_one_mul_frameCols_eq (s : 𝔰.besselGraph) :
    ∃ N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ,
      (∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0) ∧
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
        𝔰.isotropicCols * N ∧
      ∑ a : Fin 𝔰.ϱ, N a a.succ = simpleRootSum s.val.fst := by
  -- Write `s = h u` with `u` in `𝖴`; the factor `h` fixes the frame, and `u` is unitriangular
  -- on it.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  refine ⟨(frameMatrix u - 1).submatrix castSucc id,
    fun a b hab ↦ sub_eq_zero.2 (frameMatrix_unitriangular hu _ _ hab), ?_, ?_⟩
  · simp [← Matrix.ext_iff, Matrix.mul_apply, apply_inr_of_mem_besselU hu, frameMatrix, inclMatrix,
      val_toBesselH_apply_coe, forall_fin_succ', Matrix.one_apply]
  · simp [Matrix.mul_apply, simpleRootSum, frameMatrix, val_toBesselH_apply_coe, Matrix.one_apply,
      ne_of_lt]

/-- An element `s` of `besselGraph` (the group `R`) acts on `X₀`, the span of the columns of
`definiteCols`, by its image `s.val.snd` in `H`, modulo the span of `e₁, …, e_ϱ` (the columns of
`isotropicCols`). -/
lemma exists_sub_one_mul_definiteCols_eq (s : 𝔰.besselGraph) :
    ∃ C : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ,
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.definiteCols =
        𝔰.definiteCols * ((s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1) + 𝔰.isotropicCols * C := by
  -- Write `s = h u`; the matrix `C` is the block of `u` from `X₀` to `e₁, …, e_ϱ`.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  use (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ).submatrix Sum.inl 𝔰.indexX₀
  simp [← Matrix.ext_iff, Matrix.mul_apply, apply_inr_of_mem_besselU hu, inclMatrix,
    val_toBesselH_apply_coe, Matrix.one_apply]

/-- Let `g` in `G₁` lower the flag of the frame `e₁, …, e_ϱ, z`. That is, `g - 1` maps the frame
into the span of `e₁, …, e_ϱ` by a strictly triangular matrix `N`. Then `g` is the first component
`s.val.fst` of some `s` in `besselGraph` (the group `R`). -/
lemma exists_besselGraph_fst_eq {g : 𝔰.G₁} {N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ}
    (hN_tri : ∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0)
    (hN : ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols = 𝔰.isotropicCols * N) :
    ∃ s : 𝔰.besselGraph, s.val.fst = g := by
  have h_mem : g ∈ besselS := by
    refine mem_besselS_iff_frameImage.2 fun i b hb ↦ sub_eq_zero.1 ?_
    have h_entry : (𝔰.isotropicCols * N) i b = 0 := by
      rcases i with a | i
      · simpa [inclMatrix, Matrix.mul_apply, Matrix.one_apply] using hN_tri a b hb
      · simp [inclMatrix, Matrix.mul_apply]
    rwa [← hN, mul_inclMatrix] at h_entry
  obtain ⟨u, hu, h, rfl⟩ := exists_besselU_mul_toBesselH h_mem isUnit_one
  exact ⟨⟨(u * embedH h, h), by simpa [Shape.mem_besselGraph_iff_mul_inv_mem] using hu⟩, rfl⟩

variable [p : UnitarySignFrame 𝔰 ε]

/-- The map `s ↦ (x⁻¹ s x, h)`, where `h` is the image of `s` in `H` and `x⁻¹ s x` is written in the
frame of signs `ε`. -/
def besselPairHom (x : 𝔰.G₁) : 𝔰.besselGraph →* USign ε × USign (1 : 𝔰.κ → ℤˣ) :=
  .domRestrict (.prodMap (.comp (frameEquiv (ε := ε)) (MulAut.conj x⁻¹).toMonoidHom)
    (inclusion (by simp [USign]))) 𝔰.besselGraph

/-- The first component `s ↦ x⁻¹ s x` of `besselPairHom x` is proper: `R` is closed in `G₁ × H` and
`H` is compact. -/
lemma isProperMap_besselPairHom_fst (x : 𝔰.G₁) :
    IsProperMap fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst := by
  exact ((Homeomorph.smul (x⁻¹ : ConjAct 𝔰.G₁)).trans frameEquiv.toHomeomorph).isProperMap.comp
    (isProperMap_fst_of_compactSpace.restrict inferInstance)

/-- The first entry of `subOnePair (besselPairHom x) s`, the first component minus one, is the
conjugate of `s - 1` by `x p`, where `p` is the frame of signs `ε`. -/
lemma subOnePair_besselPairHom_fst (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    (subOnePair (besselPairHom x) s).fst =
      (x.val * p.matrix)⁻¹.val * ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix).val := by
  simp [besselPairHom, frameEquiv, U.conj, mul_sub, sub_mul, mul_assoc]

/-- The second component of `besselPairHom x s` has the matrix of the image of `s` in `H`. -/
lemma besselPairHom_snd_val (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    ((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ) = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) := by
  simp [besselPairHom]

/-- The second entry of `subOnePair (besselPairHom x) s` is the image of `s` in `H`, minus one. -/
lemma subOnePair_besselPairHom_snd (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    (subOnePair (besselPairHom (ε := ε) x) s).snd = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1 := by
  simp [besselPairHom_snd_val]

variable {v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ} {i₀ : Matrix 𝔰.BesselIndex 𝔰.κ ℂ}

/-- The unitary frame `p` takes a vector with entries of modulus at most `M` to one of length at
most `√r M`, where `r` is the dimension. -/
lemma norm_frame_mulVec_le {M : ℝ} (hM : 0 ≤ M) {w : 𝔰.BesselIndex → ℂ}
    (hw : ∀ i : 𝔰.BesselIndex, ‖w i‖ ≤ M) :
    ‖WithLp.toLp 2 (p.matrix.val *ᵥ w)‖ ≤ √𝔰.r * M := by
  have h_sum : ∑ i : 𝔰.BesselIndex, ‖w i‖ ^ 2 ≤ 𝔰.r * M ^ 2 := by
    simpa using sum_le_card_nsmul univ _ _ fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
  refine (l2_opNorm_mulVec p.matrix.val (WithLp.toLp 2 w)).trans ?_
  grw [CStarRing.norm_of_mem_unitary p.mem_unitary, one_mul, EuclideanSpace.norm_eq, h_sum,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]

/-- Take a position (`IsPosition`) of `H = U(X₀)` in `U(ε)`: independent vectors `v₁, …, v_n` (the
columns of `v`) whose products for the form `signMatrix ε` vanish except that of `v_n` with itself,
and an isometry `i₀` of `X₀` into their orthogonal complement. Let `v_n` have norm `-1`. Let
`w 0 = v₁, …, w (n - 1) = v_n` continue to a sequence such that `w 0, …, w (2 n - 2)` have entries
of modulus at most `M ≥ 1`, and the product of `w a` and `w b` is `0` for `a + b < 2 n - 2` and `-1`
for `a + b = 2 n - 2`. Then there is an `x` in `G₁` such that `x p`, where `p` is the frame of signs
`ε`, takes `i₀` to the inclusion of `X₀` and `v₁, …, v_n` to `e₁, …, e_ϱ, z`, and such that
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in the Bessel group, is at most `8 n √r M`. -/
lemma IsPosition.exists_mul_eq_frameCols_and_besselLength_le (hP : IsPosition ε 1 𝔰.ϱ v i₀)
    (h_norm : (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1) {M : ℝ} (hM : 1 ≤ M)
    {w : ℕ → 𝔰.BesselIndex → ℂ} (hw : ∀ a : Fin (𝔰.ϱ + 1), w a = v.col a)
    (hw_le : ∀ a ≤ 2 * 𝔰.ϱ, ∀ i : 𝔰.BesselIndex, ‖w a i‖ ≤ M)
    (hw_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      star (w a) ⬝ᵥ signMatrix ε *ᵥ w b = if a + b = 2 * 𝔰.ϱ then -1 else 0) :
    ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧
      (x.val * p.matrix).val * v = 𝔰.frameCols ∧
      besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M) := by
  -- The columns of `i₀` and `v₁, …, v_n` have the Gram matrix of the basis of `X₀` and the frame.
  have h_entry (a b : Fin (𝔰.ϱ + 1)) :
      (vᴴ * signMatrix ε * v) a b = if a = last 𝔰.ϱ ∧ b = last 𝔰.ϱ then -1 else 0 := by
    split_ifs with hab
    · rw [hab.1, hab.2, h_norm]
    · exact hP.gram_eq_zero a b (not_and_or.1 hab)
  have h_frame : vᴴ * signMatrix ε * v = 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols := by
    simp_rw [← Matrix.ext_iff, h_entry]
    simp [Matrix.mul_apply, inclMatrix, splitGram, middleGram, forall_fin_succ', Matrix.one_apply]
  have h_gram : (p.matrix.val * fromCols i₀ v)ᴴ * 𝔰.J₁ * (p.matrix.val * fromCols i₀ v) =
      (fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ * 𝔰.J₁ * fromCols 𝔰.definiteCols 𝔰.frameCols := by
    rw [gram_mul, p.gram_eq]
    simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols]
    rw [hP.isometry, hP.orthogonal, hP.vec_orthogonal, h_frame]
    simp [← Matrix.ext_iff, Matrix.mul_apply, inclMatrix, splitGram, middleGram, forall_fin_succ',
      Matrix.one_apply]
  -- Both families are independent, so Witt's theorem gives `x`.
  have h_indep : HasLeftInv (p.matrix.val * fromCols i₀ v) := by
    obtain ⟨Z, hZ⟩ := hP.hasLeftInv
    exact ⟨Z * p.matrix⁻¹.val, by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ p.matrix.val, Units.inv_mul, Matrix.one_mul, hZ]⟩
  have h_indep' : HasLeftInv (fromCols 𝔰.definiteCols 𝔰.frameCols) :=
    ⟨(fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ, by
      simp [← Matrix.ext_iff, Matrix.mul_apply, inclMatrix, Matrix.one_apply, forall_fin_succ', eq_comm]⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝔰.G₁,
      x.val.val * (p.matrix.val * fromCols i₀ v) = fromCols 𝔰.definiteCols 𝔰.frameCols :=
    witt ⟨Complex.I, by simp⟩ isHermitian.eq IsHermitianInvolution.isUnit h_indep h_indep' h_gram
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_fromCols, fromCols_ext_iff] at hx
  obtain ⟨hx_isometry, hx_frame⟩ := hx
  refine ⟨x, hx_isometry, hx_frame, ?_⟩
  -- For `a ≤ 2 n - 2` the vectors `p (w a)` have length at most `√r M`, and their products for
  -- `J₁` are those of the `w a` for `signMatrix ε`.
  have h_vec (a : Fin (𝔰.ϱ + 1)) : frameVector x a = WithLp.toLp 2 (p.matrix.val *ᵥ w a) := by
    have h_inv : x⁻¹.val.val * 𝔰.frameCols = p.matrix.val * v := by
      simp [← hx_frame, ← Matrix.mul_assoc]
    ext i
    rw [hw]
    exact (congrFun₂ (mul_inclMatrix x⁻¹.val.val 𝔰.besselFrame) i a).symm.trans
      (congrFun₂ h_inv i a)
  have h_form (a b : ℕ) (hab : a + b ≤ 2 * 𝔰.ϱ) :
      star (p.matrix.val *ᵥ w a) ⬝ᵥ 𝔰.J₁ *ᵥ (p.matrix.val *ᵥ w b) =
        if a + b = 2 * 𝔰.ϱ then -1 else 0 := by
    rw [← hw_dual a b hab, ← p.gram_eq, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (star (w a)), ← star_mulVec]
  have h_rank : 1 ≤ √(𝔰.r : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  exact_mod_cast besselLength_le_of_dual x (one_le_mul_of_one_le_of_one_le h_rank hM)
    (fun a : ℕ ↦ WithLp.toLp 2 (p.matrix.val *ᵥ w a)) h_vec
    (fun a ha ↦ norm_frame_mulVec_le (zero_le_one.trans hM) (hw_le a ha))
    fun a b hab ↦ (dotProduct_comm _ _).trans (h_form a b hab)

section Point

variable {x : 𝔰.G₁}

/-- If `x p` takes the columns of `v` to the frame, then its first ϱ columns `initCols v` are the
images of `e₁, …, e_ϱ`, the columns of `isotropicCols`, under the inverse of `x p`. -/
lemma initCols_eq_of_frame (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    initCols v = (x.val * p.matrix)⁻¹.val * 𝔰.isotropicCols := by
  have h_isotropic : (x.val * p.matrix).val * initCols v = 𝔰.isotropicCols := by
    ext i a
    calc ((x.val * p.matrix).val * initCols v) i a
      _ = ((x.val * p.matrix).val * v) i a.castSucc := rfl
      _ = 𝔰.frameCols i a.castSucc := congrFun₂ h_frame i a.castSucc
      _ = 𝔰.isotropicCols i a := by simp [inclMatrix, Matrix.one_apply]
  rw [← h_isotropic, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- At a point `x` such that `x p` sends the columns `v₁, …, v_{ϱ+1}` of `v` to the frame
`frameCols`, `x⁻¹ s x - 1` lowers the flag of the `v_j` (`LowersFlag`: it maps the span of the first
`j` into that of the first `j - 1`). The sum of the coefficients of `v_j` in the image of `v_{j+1}`
is `simpleRootSum` of the `G₁` component of `s`. -/
lemma lowersFlag_besselPairHom (s : 𝔰.besselGraph)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    LowersFlag 𝔰.ϱ v (subOnePair (besselPairHom x) s).fst (simpleRootSum s.val.fst) := by
  obtain ⟨N, hN, h_eq, h_sum⟩ := exists_sub_one_mul_frameCols_eq s
  refine ⟨N, hN, ?_, h_sum⟩
  rw [subOnePair_besselPairHom_fst, Matrix.mul_assoc, h_frame, Matrix.mul_assoc, h_eq,
    initCols_eq_of_frame h_frame, Matrix.mul_assoc]

/-- Take a point `x` such that `x p` takes `i₀` to `definiteCols` and takes the columns of `v` to
`frameCols`. Then every `s` in `besselGraph` (the group `R`) satisfies `InducesOn` for the two
components of `subOnePair (besselPairHom x) s`. That is, `x⁻¹ s x` acts by the image of `s` in `H`
on the image of `i₀`, modulo the span of `v₁, …, v_ϱ`. -/
lemma inducesOn_besselPairHom (s : 𝔰.besselGraph)
    (h_isometry : (x.val * p.matrix).val * i₀ = 𝔰.definiteCols)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    InducesOn 𝔰.ϱ v i₀ (subOnePair (besselPairHom x) s).fst
      (subOnePair (besselPairHom (ε := ε) x) s).snd := by
  have h_inv : (x.val * p.matrix)⁻¹.val * 𝔰.definiteCols = i₀ := by
    rw [← h_isometry, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨C, hC⟩ := exists_sub_one_mul_definiteCols_eq s
  refine ⟨C, ?_⟩
  rw [subOnePair_besselPairHom_fst, subOnePair_besselPairHom_snd, Matrix.mul_assoc, h_isometry,
    Matrix.mul_assoc, hC, initCols_eq_of_frame h_frame, Matrix.mul_add, ← Matrix.mul_assoc, h_inv,
    Matrix.mul_assoc]

/-- Let `x` be in `G₁` and `p.matrix` the unitary matrix of `UnitarySignFrame`, with
`p.matrixᴴ J₁ p.matrix = diag(ε)`. Suppose `x * p.matrix` takes the columns of `v` to `frameCols`,
the frame `e₁, …, e_ϱ, z`. Let `g` be in `positionGroup ε v`: the `g` in `USign ε` such that `g - 1`
maps the span of the first `j` columns of `v` into the span of the first `j - 1`, for the `j` up to
a fixed bound. Then `g` is the first component `x⁻¹ s x` of `besselPairHom x s` for some `s` in
`besselGraph` (the group `R`). -/
lemma exists_besselPairHom_fst_eq (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols)
    {g : USign ε} (hg : g ∈ positionGroup ε v) :
    ∃ s : 𝔰.besselGraph, (besselPairHom x s).fst = g := by
  -- Write `g` as `x⁻¹ g₁ x` in the frame of signs; then `g₁` lowers the flag of the frame.
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : 𝔰.G₁, frameEquiv (x⁻¹ * g₁ * x) = g :=
    ⟨x * frameEquiv.symm g * x⁻¹, by simp [mul_assoc]⟩
  have h_conj : (g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1 =
      (x.val * p.matrix).val * ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix)⁻¹.val := by
    simp [← hg₁, frameEquiv, U.conj, mul_sub, sub_mul, mul_assoc]
  obtain ⟨σ, N, hN_tri, hN, -⟩ := hg
  have h_lowers : ((g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
      𝔰.isotropicCols * N := by
    rw [h_conj, ← h_frame, ← Matrix.mul_assoc, Units.inv_mul_cancel_right, Matrix.mul_assoc, hN,
      initCols_eq_of_frame h_frame, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  obtain ⟨s, hs⟩ : ∃ s : 𝔰.besselGraph, s.val.fst = g₁ := exists_besselGraph_fst_eq hN_tri h_lowers
  exact ⟨s, by simp [besselPairHom, hs, ← hg₁]⟩

end Point

/-- The bound `8 n √r M` of `IsPosition.exists_mul_eq_frameCols_and_besselLength_le` at
`M = (3 B + a) ^ (2 n)` is at most `b ^ (5 n)` when `1 ≤ B`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`. -/
lemma mul_sqrt_mul_pow_le_pow {B b : ℝ} {a : ℕ} (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) :
    8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) ≤ b ^ (5 * 𝔰.n) := by
  have hr : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 Fintype.card_pos
  have hb_one : 1 ≤ b := by nlinarith [Nat.one_le_cast (α := ℝ).2 (Nat.le_add_left 1 𝔰.ϱ)]
  calc _ ≤ 8 * 𝔰.n * (𝔰.r * (b ^ 2) ^ (2 * 𝔰.ϱ + 2)) := by
        gcongr
        exact Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ hr two_ne_zero⟩
    _ = 8 * 𝔰.n * 𝔰.r * b ^ (4 * (𝔰.ϱ + 1)) := by ring
    _ ≤ b * b ^ (4 * (𝔰.ϱ + 1)) := by gcongr
    _ ≤ b ^ (5 * 𝔰.n) := (pow_succ' b _).ge.trans (pow_le_pow_right₀ hb_one (by lia))

/-- Split the coordinates of `G₁` into `X` and `2 n` more (by `e`), and those of `H` into `X` and
one more (by `τ`). Let the parameter `l` of `U(ε)` be steep with bound `B ≥ 1` (its lowest `K`-type
has weight `0` on `X` and decreasing weight in `[-3 B, -B]` on the others, where the signs
alternate), and let the lowest `K`-type of the parameter `u` of `H` have weight `a` at the last
coordinate and `0` on `X`. Let both parameters have entries of modulus at most `L` and large gap
(`HasLargeGap`: for `2λ` with `N` coordinates, entries of `λ` at coordinates of opposite sign differ
by at least `500 N³ + excess`), where `10 ^ 30 ((r + k)² log β)³ ≤ excess`. If `10 ^ 12 ≤ β`,
`r + k + L ≤ β`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`, there is a point `x` whose length
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in `R`, is at most `b ^ (5 n)`, and such that
the volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R` is at most `β ^ (20 (r + k)²)` times the modulus of the
period. The period is the integral over `s` in `R`, with image `t` in `H`, of `c_l(x⁻¹ s x)` times
the conjugate of `c_u(t)` times `exp (conj σ - σ)`. Here `c_l = l.dsCoeff` and `c_u = u.dsCoeff` are
the discrete series coefficients, and `σ = simpleRootSum s` is the sum of the entries of `s` just
above the diagonal on the frame `e₁, …, e_ϱ, z`. -/
theorem IsSteep.exists_stationary_point {X : Type} [Fintype X] {l : HCParam ε}
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b β : ℝ}
    {a L excess : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2) (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b)
    (hl : l.HasLargeGap excess) (hu : u.HasLargeGap excess)
    (hL : ∀ i : 𝔰.BesselIndex, |l i| ≤ L) (hK : ∀ i : 𝔰.κ, |u i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : 𝔰.r + 𝔰.k + L ≤ β)
    (h_excess : 10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess) :
    ∃ x : 𝔰.G₁,
      besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      𝔰.besselGraphMeasure.real
          {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
        β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
          ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
            (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
            ∂𝔰.besselGraphMeasure‖ := by
  classical
  have : 𝔰.besselGraphMeasure.IsMulRightInvariant := 𝔰.besselGraphMeasure_isMulRightInvariant
  have : IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure :=
    𝔰.besselGraphMeasure_finiteOnCompacts
  have : Nonempty 𝔰.κ := ⟨τ (Sum.inr ())⟩
  -- The stationary position with `n` vectors, where the weight of `u` lies in `[0, a]`; there are
  -- `2 n` coordinates of `G₁` and one coordinate of `H` outside `X`.
  let e' : X ⊕ Fin 1 ≃ 𝔰.κ := ((Equiv.refl X).sumCongr finOneEquiv).trans τ
  have hX_sign (y : X) : (1 : 𝔰.κ → ℤˣ) (e' (Sum.inl y)) = 1 := Pi.one_apply _
  have hX_zero (y : X) : u.lowestKType (e' (Sum.inl y)) = 0 := by simp [e', ha]
  obtain ⟨v, i₀, hP, h_norm, -, -, h_pow_le⟩ :=
    h_steep.exists_isStationary (k := u) (e' := e') (d := 𝔰.ϱ) (B' := a) hB (by omega) hX_sign
      hX_zero (by simp) (Subsingleton.strictMono _) a.cast_nonneg (by simp [e', ha])
  -- The point: with `μ` the weight of the lowest `K`-type of `l` as a diagonal matrix, the vectors
  -- `μ ^ c v₁` continue `v₁, …, v_n`.
  have h_one_le : 1 ≤ 3 * B + a := by linarith [a.cast_nonneg (α := ℝ)]
  rw [pow_one] at h_norm
  obtain ⟨x, h_isometry, h_frame, h_len⟩ : ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧ (x.val * p.matrix).val * v = 𝔰.frameCols ∧
        besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) :=
    hP.exists_mul_eq_frameCols_and_besselLength_le h_norm (one_le_pow₀ h_one_le)
      hP.pow_mulVec_col_zero h_pow_le fun c c' hc ↦ by rw [hP.gram_pow_mulVec hc, h_norm]
  refine ⟨x, h_len.trans (mul_sqrt_mul_pow_le_pow hB hb hb_rank), ?_⟩
  -- The group of the position is `x⁻¹ R x`. The period over it bounds the volume of the set where
  -- both components have norm at most `β + 1`.
  let Large : Set 𝔰.besselGraph := {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ β + 1 ∧
      ‖((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ)‖ ≤ β + 1}
  have h_period : 𝔰.besselGraphMeasure Large ≤ ENNReal.ofReal (β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
      ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :=
    hP.period_lower_bound_of_surjective h_steep hB hX_sign hX_zero (by simp [ha, ite_nonneg])
      (by simp) hl hu hL hK hβ h_rank h_excess 𝔰.besselGraphMeasure
      (isProperMap_besselPairHom_fst x) (fun _ ↦ exists_besselPairHom_fst_eq h_frame)
      (lowersFlag_besselPairHom · h_frame) (inducesOn_besselPairHom · h_isometry h_frame)
  -- This set contains the unit ball, as `H` is compact.
  have h_ball : {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ⊆
      Large := by
    have hβ_one : 1 ≤ β := le_trans (by norm_num) hβ
    refine fun s hs ↦ ⟨(norm_le_insert' _ 1).trans (add_le_add (norm_one.trans_le hβ_one) hs), ?_⟩
    rw [besselPairHom_snd_val, CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.val.snd)]
    linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono h_ball).trans h_period)

end DiscreteSeries

end New

/-! ## The Bessel integral -/

namespace New.DiscreteSeries

open Matrix Fintype Complex Norms.L2Operator MeasureTheory ComplexConjugate ENNReal HCParam
  InnerProductSpace ContinuousLinearMap

variable {𝔰 : Shape} {I : Type*} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [UnitarySignFrame 𝔰 ε]

/-- The map `(y, s) ↦ s y` carries the measures of 𝖴∖G₁ and of the Bessel group `R = 𝖴 H` to the
Haar measure of G₁. -/
lemma measurePreserving_unfold_besselGraphMeasure :
    MeasurePreserving (fun q : 𝔰.G₁ × 𝔰.besselGraph ↦ q.snd.val.fst * q.fst)
      (besselQuotMeasure.prod 𝔰.besselGraphMeasure) volume := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun (g : 𝔰.G₁ → ℝ≥0∞) (hg : Measurable g) ↦ ?_⟩
  simp (disch := fun_prop) only [lintegral_map, lintegral_prod,
    lintegral_unfold_besselGraphMeasure (x := 1) g hg, one_mul]

variable (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

/-- The volume of the set of `s` in `R` with `‖x⁻¹ s x - 1‖ ≤ 1`, the matrix `x⁻¹ s x` being written
in the frame of signs `ε` (the first component of `besselPairHom x s`). -/
noncomputable def besselBallVolume : ℝ≥0∞ :=
  𝔰.besselGraphMeasure {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1‖ ≤ 1}

/-- The ball whose volume is `besselBallVolume x` has finite measure, as the conjugation by `x` is
proper on `R`. -/
lemma besselBallVolume_ne_top : besselBallVolume (ε := ε) x ≠ ∞ :=
  measure_ball_ne_top_of_isProperMap 𝔰.besselGraphMeasure
    (j := (MonoidHom.fst _ _).comp (besselPairHom x)) (isProperMap_besselPairHom_fst x) 1

/-- The ball whose volume is `besselBallVolume x` has nonzero measure, as it is a neighbourhood of
`1` in `R`. -/
lemma besselBallVolume_ne_zero : besselBallVolume (ε := ε) x ≠ 0 := by
  have h_cont : Continuous fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst :=
    (isProperMap_besselPairHom_fst x).continuous
  exact measure_sublevel_ne_zero _

/-- The covering bound: let `N = 9 r ^ 2`. The integral of `(2 / ‖x⁻¹ s y‖) ^ N` over `s` in
`besselGraph` (the group `R`) is at most `16 ^ N` times `besselBallVolume x`, uniformly in `y`. The
norm is the operator norm in the frame of signs `ε` (via `frameEquiv`). -/
lemma lintegral_decay_le_besselBallVolume (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph,
        .ofReal ((2 / ‖(frameEquiv (ε := ε) (x⁻¹ * (s.val.fst * y)) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^ (9 * 𝔰.r ^ 2))
        ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  let j : 𝔰.besselGraph →* USign ε := (MonoidHom.fst _ _).comp (besselPairHom x)
  have hj_apply (s : 𝔰.besselGraph) : j s = frameEquiv (x⁻¹ * s.val.fst * x) := rfl
  -- The general covering bound for the proper map `j`, at the point `x⁻¹ y`.
  have hr : 0 < 𝔰.r ^ 2 := pow_pos Fintype.card_pos 2
  refine (lintegral_decay_le 𝔰.besselGraphMeasure (j := j) (isProperMap_besselPairHom_fst x)
    (by lia) (frameEquiv (x⁻¹ * y))).trans_eq' ?_
  simp_rw [hj_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]

variable {l rep v} {excess : ℕ}

/-- If `l` has the gap `500 r ^ 3 + excess` (`HasLargeGap`), its coefficient `c_λ`, which is
`l.dsCoeffInFrame`, satisfies `|c_λ(g)| ≤ (2 / ‖g‖) ^ (j + 9 r ^ 2)` for `j ≤ excess`, the norm
being read in the frame of signs `ε`. -/
lemma norm_dsCoeffInFrame_le (h_gap : l.HasLargeGap excess) {j : ℕ} (hj : j ≤ excess) (g : 𝔰.G₁) :
    ‖l.dsCoeffInFrame g‖ ≤
      (2 / ‖(frameEquiv (ε := ε) g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^
        (j + 9 * 𝔰.r ^ 2) := by
  have h_sq : 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 := pow_le_pow_right₀ Fintype.card_pos (by lia)
  have h_exponent : j + 9 * 𝔰.r ^ 2 ≤ gapThreshold 𝔰.BesselIndex excess := by grind
  exact norm_dsCoeff_le_pow h_gap (mod_cast h_exponent) _

/-- For a continuous representation `rep`, the integrand `besselIntegrand l rep x v y s`, which is
`c_λ(x⁻¹ s y) π(s)⁻¹ v` with `c_λ = l.dsCoeffInFrame`, is jointly continuous in `y` and `s`. -/
lemma continuous_besselIntegrand (h_cont : Continuous rep) :
    Continuous (besselIntegrand l rep x v).uncurry := by
  change Continuous fun q : 𝔰.G₁ × 𝔰.besselGraph ↦
    l.dsCoeffInFrame (x⁻¹ * (q.snd.val.fst * q.fst)) •
      wave (-simpleRootSum q.snd.val.fst) • WithLp.toLp 2 ((rep q.snd.val.snd⁻¹).val *ᵥ v.ofLp)
  fun_prop [simpleRootSum, wave]

/-- For a unit vector `v`, the norm of the integrand `c_λ(x⁻¹ s y) π(s)⁻¹ v` is `|c_λ(x⁻¹ s y)|`,
as `π` is unitary. -/
lemma enorm_besselIntegrand (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) (s : 𝔰.besselGraph) :
    ‖besselIntegrand l rep x v y s‖ₑ = ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ := by
  simp [besselIntegrand, ← ofReal_norm, norm_smul, hv_norm, Unitary.norm_map]

/-- For a unit vector `v` and a parameter `l` of gap `500 r³ + excess`, the integral over `R` of the
norm of `besselIntegrand l rep x v y` is at most `16 ^ (9 r ^ 2)` times `besselBallVolume x`, the
volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`. -/
lemma lintegral_enorm_besselIntegrand_le (hv_norm : ‖v‖ = 1) (h_gap : l.HasLargeGap excess)
    (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph, ‖besselIntegrand l rep x v y s‖ₑ ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  refine (lintegral_mono fun s ↦ ?_).trans (lintegral_decay_le_besselBallVolume x y)
  grw [enorm_besselIntegrand x hv_norm, ← ofReal_norm,
    norm_dsCoeffInFrame_le h_gap (Nat.zero_le excess), zero_add]

/-- For a continuous representation `rep`, a unit vector `v` and a parameter `l` of gap
`500 r³ + excess`, the integral over `R` defining `besselAverage l rep x v y` converges
absolutely. -/
lemma integrable_besselIntegrand (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁) :
    Integrable (besselIntegrand l rep x v y) 𝔰.besselGraphMeasure :=
  ⟨((continuous_besselIntegrand x h_cont).uncurry_left y).aestronglyMeasurable,
    (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y).trans_lt
      (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)⟩

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame` and large
gap. For `s = (g, h)` in `R` let `π(s)` be the scalar `wave (simpleRootSum g)` times the operator
`besselValueRep rep h` of `rep h`. Let `W = besselAverage l rep x v`, that is,
`W(y) = ∫_R c_λ(x⁻¹ t y) π(t)⁻¹ v dt` for the measure `du dh` on `R = 𝖴 H`. Then
`W(s y) = π(s) W(y)` for all `s` in `R` and `y` in `G₁`. -/
lemma besselAverage_mul (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (s : 𝔰.besselGraph) (y : 𝔰.G₁) :
    besselAverage l rep x v (s.val.fst * y) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselAverage l rep x v y) := by
  -- Substitute `t * s⁻¹` for `t`; the measure is right invariant and `simpleRootSum` is additive.
  have h_wave (t : 𝔰.besselGraph) : wave (-simpleRootSum (t.val.fst * s.val.fst⁻¹)) =
      wave (simpleRootSum s.val.fst) * wave (-simpleRootSum t.val.fst) := by
    simp [simpleRootSum_mul, Filling.simpleRootSum_inv, wave, ← exp_add, add_sub_add_comm]
  have h_point (t : 𝔰.besselGraph) : besselIntegrand l rep x v (s.val.fst * y) (t * s⁻¹) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselIntegrand l rep x v y t) := by
    simp [besselIntegrand, h_wave, mul_assoc, smul_smul, mul_left_comm]
  rw [besselAverage, besselAverage, ← integral_mul_right_eq_self _ s⁻¹, funext h_point,
    integral_smul, integral_comp_comm _ (integrable_besselIntegrand x h_cont hv_norm h_gap y)]

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `ψ(u) = exp (σ - conj σ)`, `σ = simpleRootSum u`,
on the unipotent group `𝖴`. Then `W = besselAverage l rep x v`, given by
`W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds`, is a Bessel function: it is bounded and measurable, with
`W(u y) = ψ(u) W(y)` for `u` in `𝖴` and `W(h y) = rep h W(y)` for `h` in `H`. -/
lemma isBesselFunction_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : IsBesselFunction rep (besselAverage l rep x v) where
  stronglyMeasurable :=
    (continuous_besselIntegrand x h_cont).stronglyMeasurable.integral_prod_right
  bounded :=
    have h_le (y : 𝔰.G₁) : ‖besselAverage l rep x v y‖ₑ ≤
        .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x :=
      (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y)
    ⟨_, fun y ↦ toReal_mono (mul_ne_top ofReal_ne_top (besselBallVolume_ne_top x)) (h_le y)⟩
  map_unipotent_mul s hs y := by
    simpa using besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨⟨s, hs⟩, 1⟩) y
  map_unitary_mul k y := by
    simpa [simpleRootSum_eq_zero_of_mem_besselH, wave, besselValueRep] using
      besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨1, k⟩) y

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal
degree `deg` and large gap. Let `W = besselAverage l rep x v`. Then convolution with the idempotent
kernel `e_λ = deg c_λ` reproduces `W`: `∫ e_λ(a⁻¹) W(y a) da = W(y)` for all `y` in `G₁`. -/
lemma convolve_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    convolve (besselAverage l rep x v) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      besselAverage l rep x v := by
  -- Exchange the two integrals and use the product formula of the kernel `deg * c_λ`.
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_reprod (g : 𝔰.G₁) :
      ∫ a : 𝔰.G₁, l.formalDegree * l.dsCoeffInFrame a⁻¹ * l.dsCoeffInFrame (g * a) =
        l.dsCoeffInFrame g := by
    have h_deg : (l.formalDegree : ℂ) ≠ 0 := ofReal_ne_zero.2 (formalDegree_pos h_gap).ne'
    have h_one : l.dsCoeffInFrame (1 : 𝔰.G₁) = 1 := by simp [dsCoeffInFrame]
    have h_product := h_kernel.integral_inv_mul_translate g 1
    simp only [mul_one, h_one, div_mul_cancel₀ _ h_deg] at h_product
    rw [← mul_right_inj' h_deg, ← h_product, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a ↦ mul_left_comm ..)
  funext y
  have h_reprod_integrand (s : 𝔰.besselGraph) :
      ∫ a : 𝔰.G₁, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s =
        besselIntegrand l rep x v y s := by
    simp [besselIntegrand, smul_smul _ (l.dsCoeffInFrame (_ : 𝔰.G₁)), ← mul_assoc,
      integral_smul_const, h_reprod]
  -- The double integral converges, by the covering bound and the integrability of the kernel.
  have h_int : Integrable (Function.uncurry fun (a : 𝔰.G₁) (s : 𝔰.besselGraph) ↦
      (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s)
      (volume.prod 𝔰.besselGraphMeasure) := by
    have h_integrand_cont : Continuous (besselIntegrand l rep x v).uncurry :=
      continuous_besselIntegrand x h_cont
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), (lintegral_prod_le _).trans_lt ?_⟩
    calc ∫⁻ a : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
          ‖(l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s‖ₑ
          ∂𝔰.besselGraphMeasure
      _ ≤ ∫⁻ a : 𝔰.G₁, ‖l.formalDegree * l.dsCoeffInFrame a⁻¹‖ₑ *
          (.ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x) := by
        simp_rw [enorm_smul, lintegral_const_mul' _ _ enorm_ne_top]
        grw [lintegral_enorm_besselIntegrand_le x hv_norm h_gap]
      _ < ∞ := by
        rw [lintegral_mul_const'' _ (by fun_prop)]
        exact mul_lt_top h_kernel.integrable.comp_inv.hasFiniteIntegral
          (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)
  simp only [besselAverage, convolve, ← integral_smul, integral_integral_swap h_int,
    h_reprod_integrand]

/-- For a unit vector `v`, the norm of `besselAverage l rep x v y` is at most the integral of
`|c_λ(x⁻¹ s y)|` over `s` in `R`, where `c_λ = l.dsCoeffInFrame`. -/
lemma enorm_besselAverage_le (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) :
    ‖besselAverage l rep x v y‖ₑ ≤
      ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
        ∂𝔰.besselGraphMeasure := by
  simp_rw [← enorm_besselIntegrand (rep := rep) x hv_norm]
  exact enorm_integral_le_lintegral_enorm _

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Then
`W = besselAverage l rep x v`, given by `W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds` with `π` the unitary
representation of `R = 𝖴 H` in `besselIntegrand`, is integrable for `besselQuotMeasure`, the measure
on G₁ that computes integrals over 𝖴∖G₁. -/
lemma integrable_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : Integrable (besselAverage l rep x v) besselQuotMeasure := by
  -- The upper bound of `‖W‖` unfolds to the integral of `|c_λ|` over G₁.
  have h_coeff_int : Integrable (l.dsCoeffInFrame : 𝔰.G₁ → ℂ) :=
    (integrable_const_mul_iff (ofReal_ne_zero.2 (formalDegree_pos h_gap).ne').isUnit _).1
      (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  refine ⟨(isBesselFunction_besselAverage x h_cont hv_norm
    h_gap).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  calc _ ≤ ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure :=
      lintegral_mono (enorm_besselAverage_le x hv_norm)
    _ = ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ :=
      (lintegral_unfold_besselGraphMeasure (‖l.dsCoeffInFrame ·‖ₑ) (by fun_prop)).symm
    _ < ∞ := h_coeff_int.hasFiniteIntegral

/-- The norm is a period. Let `rep` be a continuous unitary representation of `H`, `v` a unit
vector, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal degree `deg` and
large gap. Let `W = besselAverage l rep x v`. Then `deg ‖W‖₂ ^ 2 = ⟪v, W(x)⟫`, the norm being that
of L²(𝖴∖G₁), computed by `besselQuotMeasure`. -/
lemma formalDegree_mul_integral_norm_sq_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    ((l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ) =
      ⟪v, besselAverage l rep x v x⟫_ℂ := by
  -- Insert the integral for one factor of `⟪W y, W y⟫`, unfold, and use that `e_λ` reproduces `W`
  -- at the point `x`.
  set W : 𝔰.G₁ → EuclideanSpace ℂ I := besselAverage l rep x v
  have hW : IsBesselFunction rep W := isBesselFunction_besselAverage x h_cont hv_norm h_gap
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  -- `Φ` is the integrand of `deg * ⟪W, W⟫` after one factor has been unfolded to G₁.
  let Φ (g : 𝔰.G₁) : ℂ := conj (l.formalDegree * l.dsCoeffInFrame (x⁻¹ * g)) * ⟪v, W g⟫_ℂ
  have hΦ_int : Integrable Φ := by
    obtain ⟨C, hC⟩ := hW.bounded
    refine (conjCLE.integrable_comp_iff.2 (h_kernel.integrable.comp_mul_left x⁻¹)).mul_bdd
      (c := ‖v‖ * C) hW.stronglyMeasurable.aestronglyMeasurable.const_inner (.of_forall fun g ↦ ?_)
    grw [norm_inner_le_norm, hC]
  have h_insert (y : 𝔰.G₁) : ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y) ∂𝔰.besselGraphMeasure =
      l.formalDegree * (‖W y‖ ^ 2 : ℂ) := by
    have h_point (s : 𝔰.besselGraph) :
        Φ (s.val.fst * y) = l.formalDegree * conj ⟪W y, besselIntegrand l rep x v y s⟫_ℂ := by
      -- Move `π(s)` to the other side of the inner product, as `π(s)⁻¹ = π(s)*`.
      simp [Φ, W, besselAverage_mul x h_cont hv_norm h_gap, besselIntegrand, wave,
        ← Unitary.star_eq_inv, star, adjoint_inner_left, ← exp_conj, neg_add_eq_sub, mul_assoc]
    simp_rw [h_point, integral_const_mul, integral_conj,
      integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap y), inner_conj_symm]
    exact congrArg _ (inner_self_eq_norm_sq_to_K (W y))
  calc _ = ∫ y : 𝔰.G₁, ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y)
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
        simp_rw [h_insert, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal,
          Complex.ofReal_mul]
    _ = ∫ g : 𝔰.G₁, Φ g := by
      have h_unfold := measurePreserving_unfold_besselGraphMeasure (𝔰 := 𝔰)
      rw [← h_unfold.map_eq] at hΦ_int ⊢
      rw [integral_map h_unfold.aemeasurable hΦ_int.aestronglyMeasurable]
      exact (integral_prod _ (hΦ_int.comp_measurable h_unfold.measurable)).symm
    _ = ∫ a : 𝔰.G₁, ⟪v, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • W (x * a)⟫_ℂ := by
      rw [← integral_mul_left_eq_self _ x]
      simp only [Φ, inv_mul_cancel_left, inner_smul_right, ← h_kernel.apply_inv]
    _ = ⟪v, convolve W (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) x⟫_ℂ :=
      integral_inner (hW.integrable_smul h_kernel.integrable.comp_inv x) v
    _ = ⟪v, W x⟫_ℂ := by rw [convolve_besselAverage x h_cont hv_norm h_gap]

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a vector of `ℂ^I` such
that `⟪v, rep k v⟫` is the coefficient of the parameter `u` at each `k` in `H`, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `g ↦ exp (σ - conj σ)`, `σ = simpleRootSum g`, on
`𝖴`. Let `W = besselAverage l rep x v`. Suppose that `besselBallVolume x`, the volume of
`{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`, is at most `P ≥ 0` times the modulus of the period
`∫_R c_λ(x⁻¹ s x) ⟪v, π(s)⁻¹ v⟫ ds`. Then it is at most `P` times the formal degree of `l` times
`‖W‖₂ ^ 2`, the norm being that of L²(𝖴∖G₁). -/
lemma besselBallVolume_le_of_period (h_cont : Continuous rep) (h_gap : l.HasLargeGap excess)
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {P : ℝ} (hP : 0 ≤ P)
    (hv : ∀ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪v, (besselValueRep rep k).val v⟫_ℂ = u.dsCoeff k)
    (h_period : 𝔰.besselGraphMeasure.real
        {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
      P * ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :
    besselBallVolume (ε := ε) x ≤ .ofReal P *
      (.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  have h_sq : ‖v‖ ^ 2 = 1 := by simpa using congrArg norm (hv 1)
  have hv_norm : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h_sq
  have h_deg : 0 ≤ l.formalDegree := (formalDegree_pos h_gap).le
  -- The period is `⟪v, W x⟫`, as `conj c_u(h) = conj ⟪v, π(h) v⟫ = ⟪v, π(h)⁻¹ v⟫`.
  have h_inner : ∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
      (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
      ∂𝔰.besselGraphMeasure = ⟪v, besselAverage l rep x v x⟫_ℂ := by
    rw [besselAverage, ← integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap x)]
    simp [← hv, besselPairHom, laplaceIntegrand, besselIntegrand, wave, inner_smul_right,
      ← Unitary.star_eq_inv, star, adjoint_inner_right, neg_add_eq_sub, mul_assoc,
      mul_comm (cexp _), dsCoeffInFrame]
  have h_nonneg :
      0 ≤ l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure :=
    mul_nonneg h_deg (integral_nonneg fun y ↦ sq_nonneg _)
  rw [h_inner, ← formalDegree_mul_integral_norm_sq_besselAverage x h_cont hv_norm h_gap,
    Complex.norm_of_nonneg h_nonneg] at h_period
  -- The set in `h_period` is the ball of `besselBallVolume`, by the definition of `subOnePair`.
  rwa [lintegral_enorm_sq (integrable_besselAverage x h_cont hv_norm h_gap)
      (isBesselFunction_besselAverage x h_cont hv_norm h_gap).memLp_top,
    ← ENNReal.ofReal_mul h_deg, ← ENNReal.ofReal_mul hP,
    le_ofReal_iff_toReal_le (besselBallVolume_ne_top x) (mul_nonneg hP h_nonneg)]

end New.DiscreteSeries

end

end GrhPort7

-- New.Spanning.Unfolding.PoincareSeries
section GrhPort8

/-!
# Poincaré series of fitting spaces, unfolding, Petersson products and source form coordinates

This file builds Poincaré series from the Bessel functions of filling data S (`New.Filling`) on a
hermitian space V that fits S, and computes their Petersson products.

K = `New.Filling.latticeStabilizer` and K(M) = `New.Filling.principalLevel` are levels in the
lattice basis of S. Here K(M) is the kernel of reduction at the chosen places, and M in this
notation is the product of the two level primes, not an adelic point. For a graded space Y on V that
fits S, the groups attached to Y correspond to those of S under `New.Filling.Fits.adelicEquiv` and
`New.Filling.Fits.finiteEquiv`, and algebraic forms of level `S.sourceLevel` get coordinates indexed
by classes and indices.

## Main definitions and results

* `New.Filling.Fits`: V matches S; this gives the identifications `New.Filling.Fits.ratEquiv`
  (rational points), `New.Filling.Fits.realHomeomorph` (infinite places) and
  `New.Filling.Fits.finiteEquiv` (finite places).
* `New.Filling.Fits.cutBessel`, `New.Filling.Fits.poincareSeries`: a coordinate i of the Bessel
  function, cut off and supported on the coset of a class c, and the series ∑_a φ_a ∑_γ of these,
  a = (c, i).
* `New.Filling.Fits.petersson_poincare`: the Petersson products of translated series are the
  amplitude sums `New.Filling.amplitudeSum` times the volume of the level.
* `New.Filling.Fits.poincareMap`, `New.Filling.Fits.coe_poincareMap`: the series are forms of level
  `New.Filling.stdPrincipalLevel`, linear in φ.
* `New.Filling.Fits.sourceFormCoords`: algebraic forms of level `S.sourceLevel` as vectors of the
  Euclidean space on classes times indices.
* `New.Filling.Fits.finrank_levelSpace_eq_sourceDim`: the dimension of the space of these forms is
  the number of classes times the dimension of the weight, and it is positive.

Notions from other files:
* `New.Filling.besselFn`: W_i(y), the product over the infinite places v of the i_v-th coordinate of
  the local Bessel function W_v at y_v. Only the full (not the cut) function is used: `.full`.
* `New.Filling.classRep`, `New.Filling.classUnipotent`, `New.Filling.classCutoff`: for a class c,
  its representative h_c, the group 𝖴_c(M) of rational unipotent u with h_c⁻¹ u h_c ∈ K(M), and a
  cutoff β_c at the infinite places whose translates under 𝖴_c(M) sum to 1.
* `New.Filling.termsOver`: the rational γ such that h_c⁻¹ γ h_c' lies in K and has reduction s.
* `New.Shape.Form.besselU`: the Bessel unipotent group 𝖴: the isometries of
  `New.Shape.Form.splitGram` T that are block upper unitriangular for the levels
  `New.BesselIndex.level`, so trivial on the middle block.
* X₀ is the hermitian space on κ with the standard form, all signs +1; U(X₀) is its unitary group.

## Relation to the literature

The file also contains known results stated on this proof's data: Poincaré series along a Bessel
subgroup and their unfolding. See `Lib.DiscreteSeries.Bruhat.FloorGroups`.
-/

noncomputable section

section PoincareSeries

open MeasureTheory Matrix Complex Subgroup Finset PiLp

namespace New.Filling

variable {E : Type} {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
  [Field E] [CMType E] [HasPrimitiveRoot5040 E] [p : DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- The hermitian space V, with grading Y, fits the filling data S: the Bessel system of S at each
infinite place v has type (l v, kw v), Y is standardly indexed, and `typeKernel l ε` is an
idempotent kernel. The finite part of the point of V is a finite idele times `toBesselH 𝔰 ↑S.N η`
times `S.latticeBasis` times an integral matrix that reduces to 1 at the chosen places. The element
η is central. -/
structure Fits (S : Filling E 𝔰) (V : Space E 𝔰.BesselIndex ε)
    (l : NumberField.InfinitePlace E → HCParam ε)
    (kw : NumberField.InfinitePlace E → ℕ → ℕ) (Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1))
    (η : Gf E 𝔰.κ) : Prop where
  /-- The Bessel system at each infinite place `v` has type `(l v, kw v)`. -/
  isDiscreteSeriesBessel (v : NumberField.InfinitePlace E) :
    IsDiscreteSeriesBessel (S.besselSystem v) (l v) (kw v)
  /-- The grading `Y` labels the basis of `V` in the standard way, by `besselIndexEquiv`. -/
  index_eq : Y.indexEquiv = 𝔰.besselIndexEquiv
  /-- The kernel `typeKernel l ε` is idempotent. -/
  isIdempotentKernel : IsIdempotentKernel (typeKernel l ε)
  /-- The finite part of the point of `V` is a finite idele times `toBesselH _ ↑S.N η` times
  `S.latticeBasis` times an integral matrix that reduces to 1 at the chosen places. -/
  exists_point_eq : ∃ k : intGL 𝔰.BesselIndex (Ô E),
    (∀ (i : Fin 2) (w : S.chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
    ∃ u : (𝔸f E)ˣ, V.xFin = u • (toBesselH 𝔰 ↑S.N η).1 * S.latticeBasis * k.1
  /-- The element η commutes with every element of the finite adelic unitary group on κ. -/
  central (a : Gf E 𝔰.κ) : Commute η a

/-- The principal level at the chosen places of S (integral matrices that reduce to 1 there), as an
open subgroup of the finite adelic unitary group in orthonormal local bases. -/
def stdPrincipalLevel (S : Filling E 𝔰) : OpenSubgroup (Gf E 𝔰.BesselIndex) :=
  ⟨levelOf (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⊥, isOpen_levelOf⟩

namespace Fits

section Series

variable {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}

variable (X : S.Fits V l kw Y η) (a : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε)

/-! ### Identifying the groups of `V` and of `S` -/

section

omit [HasPrimitiveRoot5040 E]

/-- If V fits S, the Gram matrix of V is the rational Gram matrix of S. -/
theorem J_eq_ratGram (X : S.Fits V l kw Y η) : V.J = S.ratGram := by
  -- Compare the two block matrices entry by entry; what is left is arithmetic of the indices.
  simp [Y.gram_eq, X.index_eq, ← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram,
    Fin.rev, Matrix.one_apply, Nat.Prime.ne_zero]
  lia

/-- The isomorphism from the rational points of the unitary group of S onto the discrete
subgroup Γ of V, given by `New.Space.ratEmbed`. -/
def ratEquiv : S.G E ≃* V.Γ :=
  MulEquiv.trans (MulEquiv.subgroupCongr (congrArg U X.J_eq_ratGram.symm))
    (V.ratEmbed.ofInjective V.ratEmbed_injective)

/-- The isomorphism, given by the point of V, from the standard adelic group of signs ε onto the
adelic points of the unitary group of S. -/
def adelicEquiv : New.G E ε ≃* S.G (𝔸 E) :=
  V.toRatCoords.trans (MulEquiv.subgroupCongr (by simp [X.J_eq_ratGram, map_splitGram_ratMiddle]))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For γ a rational point of the unitary group of S, `X.adelicEquiv` applied to the image
`X.ratEquiv γ` of γ in Γ equals `S.ratToAdelic γ`, the diagonal embedding of γ into the adelic
group. -/
theorem adelicEquiv_ratEquiv (γ : S.G E) : X.adelicEquiv (X.ratEquiv γ) = S.ratToAdelic γ := by
  -- The conjugations by the point of `V` in `X.adelicEquiv` and in `X.ratEquiv` cancel.
  erw [V.toRatCoords.trans_apply, V.toRatCoords.apply_symm_apply]
  rfl

/-- Let the hermitian space V fit the filling data S, and let x_v be the component of the point
`V.x` at an infinite place v. Then x_vᴴ J x_v is the diagonal matrix of the signs ε, where J is the
Gram matrix of S over ℂ: ϱ hyperbolic pairs around the middle block `S.ratMiddle ℂ`. -/
theorem gram_map_evalInf_point (X : S.Fits V l kw Y η) (v : NumberField.InfinitePlace E) :
    (GeneralLinearGroup.map (evalInf v) V.x).valᴴ * (S.ratMiddle ℂ).splitGram *
      (GeneralLinearGroup.map (evalInf v) V.x).val = signMatrix ε := by
  have h_map : (V.x.valᴴ * V.J.map toAdele * V.x.val).map (evalInf v) =
      (stdForm E ε).map (evalInf v) := by rw [V.gram_point]
  have h_star : V.x.valᴴ.map (evalInf v) = (V.x.val.map (evalInf v))ᴴ :=
    conjTranspose_map _ (by simp [Function.Semiconj])
  simpa [X.J_eq_ratGram, stdForm, signMatrix, mul_assoc, map_splitGram_ratMiddle, h_star]
    using h_map

/-- The homeomorphism from G_∞ onto ∏_v G₁, g_v ↦ d_v⁻¹x_v g_v p⁻¹, with x the point of V,
d_v = `New.Filling.basisScaleGL` and p the chosen unitary sign frame. -/
def realHomeomorph : (NumberField.InfinitePlace E → USign ε) ≃ₜ
    (NumberField.InfinitePlace E → U (𝔰.middleGram (1 : ℂ)).splitGram) :=
  -- At each place `v`, pass to `𝔰.G₁` by the frame `p`, then multiply on the left by
  -- `(S.basisScaleGL v)⁻¹ * V.x * p⁻¹`. Its three factors carry the form of `𝔰.G₁` in turn to that
  -- of `S`, to the diagonal form of signs `ε`, and back.
  Homeomorph.piCongrRight fun v ↦ DiscreteSeries.frameEquiv.symm.toHomeomorph.trans <|
    Homeomorph.mulLeft ⟨(S.basisScaleGL v)⁻¹ * GeneralLinearGroup.map (evalInf v) V.x * p.matrix⁻¹,
      gram_mul_of_gram_eq
        (gram_mul_of_gram_eq (gram_inv_of_gram_eq
          (S.conjTranspose_basisScaleGL_mul_splitGram_mul v))
          (X.gram_map_evalInf_point v))
        (gram_inv_of_gram_eq p.gram_eq)⟩

/-- The homeomorphism `X.realHomeomorph` turns left translation by g into left translation by the
infinite part of `X.adelicEquiv g`. -/
theorem realHomeomorph_mul (g' : New.G E ε) :
    X.realHomeomorph (g * g').1 = S.adelicToInf (X.adelicEquiv g) * X.realHomeomorph g'.1 := by
  -- At each place both sides are products of the same change-of-basis matrices.
  ext v : 2
  have h_comp : (g.1 v).val = GeneralLinearGroup.map (evalInf v) (G.toUnitary g).val := rfl
  -- `X.adelicEquiv` is conjugation by the point of `V`, and `X.realHomeomorph` multiplies by `x`.
  let x : GL 𝔰.BesselIndex ℂ := (S.basisScaleGL v)⁻¹ * GeneralLinearGroup.map (evalInf v) V.x
  change x * p.matrix⁻¹ * (p.matrix * (g * g').1 v * p.matrix⁻¹) =
    S.adelicToInf (X.adelicEquiv g) v * (x * p.matrix⁻¹ * (p.matrix * g'.1 v * p.matrix⁻¹))
  simp [x, adelicToInf, adelicEquiv, U.map, U.conj, Space.toRatCoords, mul_assoc, h_comp]

/-- The isomorphism from the standard finite adelic unitary group onto that of S in the lattice
basis: conjugate by the finite point of V, change to the lattice basis, then conjugate by the
inverse of the image `New.Filling.inclHFin` of η, that is x ↦ ι(η)⁻¹ x ι(η). -/
def finiteEquiv : Gf E 𝔰.BesselIndex ≃* S.GFin :=
  (U.conj V.xFin (by simpa [X.J_eq_ratGram, mul_assoc, map_splitGram_ratMiddle] using
    V.gram_xFin)).trans (S.toLatticeBasis.trans (MulAut.conj (S.inclHFin η)⁻¹))

/-- On finite parts, `X.finiteEquiv` is the finite part of `X.adelicEquiv` in the lattice basis,
conjugated by the inverse of `S.inclHFin η`. -/
theorem finiteEquiv_eq_conj_adelicToFin :
    X.finiteEquiv g.2 = (S.inclHFin η)⁻¹ * S.adelicToFin (X.adelicEquiv g) * S.inclHFin η := by
  simp only [finiteEquiv, adelicToFin, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass]
  congr 3
  ext : 2
  -- It remains to compare the matrices of the finite part in rational coordinates.
  show V.ratCoordMatrixFin g.2 = (V.ratCoordMatrix g).map Prod.snd
  exact V.ratCoordMatrixFin_snd g

/-- The isomorphism `New.Filling.Fits.finiteEquiv` is conjugation by an integral matrix x that
reduces to 1 at the chosen places. -/
theorem exists_coe_finiteEquiv_eq_conj :
    ∃ x : intGL 𝔰.BesselIndex (Ô E),
      (∀ (i : Fin 2) (w : S.chosenPlaces i), intGL.map (reduceAt w) x = 1) ∧
      ∀ k : Gf E 𝔰.BesselIndex, (X.finiteEquiv k).val = x * k * x⁻¹ := by
  obtain ⟨x, hx_red, u, hu⟩ := X.exists_point_eq
  refine ⟨x, hx_red, fun k ↦ ?_⟩
  simp [finiteEquiv, inclHFin, Filling.toLatticeBasis, U.conj, hu, Units.ext_iff, mul_assoc]

/-- The image of k under `New.Filling.Fits.finiteEquiv` preserves the lattice of S if and only if k
is integral in the orthonormal local bases of V. -/
theorem finiteEquiv_mem_latticeStabilizer_iff {k : Gf E 𝔰.BesselIndex} :
    X.finiteEquiv k ∈ S.latticeStabilizer ↔ k ∈ stdLevel E 𝔰.BesselIndex := by
  obtain ⟨x, -, h_conj⟩ := X.exists_coe_finiteEquiv_eq_conj
  change (X.finiteEquiv k).val ∈ intGL 𝔰.BesselIndex (Ô E) ↔ k.val ∈ intGL 𝔰.BesselIndex (Ô E)
  simp [h_conj, mul_mem_cancel_left, mul_mem_cancel_right]

/-- The image of k under `New.Filling.Fits.finiteEquiv` lies in the lattice stabilizer
`New.Filling.latticeStabilizer` with reduction s if and only if k lies in the integral subgroup
`New.stdLevel` with reduction s at the chosen places. Here s is a family of matrices over the
residue fields of these places. -/
theorem reduction_finiteEquiv_iff (k : Gf E 𝔰.BesselIndex) (s : S.ResidueGL) :
    (∃ h : X.finiteEquiv k ∈ S.latticeStabilizer, S.reduction ⟨X.finiteEquiv k, h⟩ = s) ↔
      ∃ h : k ∈ stdLevel E 𝔰.BesselIndex,
        stdLevel.reduceFamily (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⟨k, h⟩ =
          Sigma.uncurry s := by
  obtain ⟨x, hx_red, h_conj⟩ := X.exists_coe_finiteEquiv_eq_conj
  -- Conjugation by `x` does not change the reduction at a chosen place.
  have h_red (h : X.finiteEquiv k ∈ S.latticeStabilizer) (h' : k ∈ stdLevel E 𝔰.BesselIndex)
      (i : Fin 2) (w : S.chosenPlaces i) :
      S.reduction ⟨X.finiteEquiv k, h⟩ i w =
        stdLevel.reduceFamily (fun w : Σ i, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⟨k, h'⟩
          ⟨i, w⟩ := by
    have h_int : (⟨X.finiteEquiv k, h⟩ : intGL 𝔰.BesselIndex (Ô E)) = x * ⟨k, h'⟩ * x⁻¹ :=
      Subtype.ext (h_conj k)
    -- Both reductions unfold to `intGL.map (reduceAt w)`, which sends `x` to 1.
    simpa [hx_red, mul_assoc] using! congrArg (intGL.map (reduceAt w)) h_int
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨X.finiteEquiv_mem_latticeStabilizer_iff.1 h, ?_⟩,
    fun ⟨h, hs⟩ ↦ ⟨X.finiteEquiv_mem_latticeStabilizer_iff.2 h, ?_⟩⟩
  · exact funext fun ⟨i, w⟩ ↦ (h_red h _ i w).symm.trans (congrFun₂ hs i w)
  · exact funext₂ fun i w ↦ (h_red _ h i w).trans (congrFun hs ⟨i, w⟩)

/-- An element k lies in the principal level `S.stdPrincipalLevel`, taken in orthonormal local
bases, if and only if its image under `New.Filling.Fits.finiteEquiv` lies in the principal level
`S.principalLevel`, taken in the lattice basis of S. -/
theorem mem_stdPrincipalLevel_iff {k : Gf E 𝔰.BesselIndex} :
    k ∈ S.stdPrincipalLevel ↔ X.finiteEquiv k ∈ S.principalLevel :=
  mem_levelOf.trans (by simp [principalLevel, reduction_finiteEquiv_iff])

/-! ### The Poincaré series -/

open scoped Classical in
/-- For a = (c, i), the function of adelic g equal to β_c(y) W_i(y), y the image of g_∞ under
`New.Filling.Fits.realHomeomorph`, if ψ⁻¹(h_c⁻¹ ι(η)) g_f lies in `New.Filling.stdPrincipalLevel`,
and 0 otherwise; here ψ = `New.Filling.Fits.finiteEquiv`, ι = `New.Filling.inclHFin`, and β_c is the
cutoff of c. -/
def cutBessel (a : S.Classes × S.BesselCoord) (g : New.G E ε) : ℂ :=
  if X.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) * g.2 ∈ S.stdPrincipalLevel then
    (S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1) a.2
  else 0

open scoped Classical in
/-- For a = (c, i) and a rational point γ of the unitary group of S, `New.Filling.Fits.cutBessel` a
evaluated at (image of γ under `New.Filling.Fits.ratEquiv`)·g equals β_c(y) W_i(y) if h_c⁻¹ γ_f ι(η)
ψ(g_f) lies in `New.Filling.principalLevel`, and 0 otherwise. Here y is γ_∞ times the image of g_∞
under `New.Filling.Fits.realHomeomorph`. Also ψ = `New.Filling.Fits.finiteEquiv`,
ι = `New.Filling.inclHFin`, h_c = `New.Filling.classRep` of c and β_c is the cutoff of c. The
element η is the central finite adelic point of U(X₀) in the fit `X : S.Fits V l kw Y η`. -/
theorem cutBessel_ratEquiv_mul (γ : S.G E) :
    X.cutBessel a (X.ratEquiv γ * g) =
      let y : NumberField.InfinitePlace E → 𝔰.G₁ := S.ratToInf γ * X.realHomeomorph g.1
      if (S.classRep a.1)⁻¹ * (S.ratToFin γ * (S.inclHFin η * X.finiteEquiv g.2)) ∈
          S.principalLevel then
        (S.classCutoff a.1 y).toReal • S.besselFn .full y a.2
      else 0 := by
  have h_inf : X.realHomeomorph (X.ratEquiv γ * g).1 = S.ratToInf γ * X.realHomeomorph g.1 := by
    rw [realHomeomorph_mul, adelicEquiv_ratEquiv, ratToInf, MonoidHom.comp_apply]
  have h_fin : X.finiteEquiv (X.ratEquiv γ : New.G E ε).2 =
      (S.inclHFin η)⁻¹ * S.ratToFin γ * S.inclHFin η := by
    rw [finiteEquiv_eq_conj_adelicToFin, adelicEquiv_ratEquiv, ratToFin, MonoidHom.comp_apply]
  rw [cutBessel, h_inf]
  simp [X.mem_stdPrincipalLevel_iff, h_fin, mul_assoc]

/-- The cut-off function of a = (c, i) at γ·g is bounded by β_c(y) ∏_v ‖W_v(y_v)‖, where y is γ_∞
times the image of g_∞ under `New.Filling.Fits.realHomeomorph`, β_c is the cutoff of c and W_v is
the local Bessel function. -/
theorem enorm_cutBessel_ratEquiv_mul_le (γ : S.G E) :
    ‖X.cutBessel a (X.ratEquiv γ * g)‖ₑ ≤
      S.classCutoff a.1 (S.ratToInf γ * X.realHomeomorph g.1) *
        ∏ v : NumberField.InfinitePlace E,
          ‖(S.besselSystem v).besselFn .full ((S.ratToInf γ * X.realHomeomorph g.1) v)‖ₑ := by
  -- A coordinate of a vector is bounded by its norm.
  have h_coord (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      ‖S.besselFn .full y a.2‖ₑ ≤ ∏ v, ‖(S.besselSystem v).besselFn .full (y v)‖ₑ := by
    simp only [besselFn, enorm_eq_nnnorm, nnnorm_prod]
    norm_cast
    gcongr
    exact nnnorm_apply_le _ _
  simp only [cutBessel_ratEquiv_mul]
  split
  · grw [enorm_toReal_smul_le, h_coord]
  · simp

end

/-- The Poincaré series of φ: g ↦ ∑_a φ_a ∑_{γ∈Γ} `New.Filling.Fits.cutBessel` a (γg), where
Γ = `V.Γ` is the group of rational points and a runs over pairs (class, coordinate). -/
@[local simp]
def poincareSeries (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε) : ℂ :=
  ∑ a : S.Classes × S.BesselCoord, φ a * ∑' γ : V.Γ, X.cutBessel a (γ * g)

variable {X} [S.IsAdmissible]

/-- For admissible filling data, the cut-off Bessel function of a is measurable on the adelic
group. -/
@[fun_prop]
theorem measurable_cutBessel : Measurable (X.cutBessel a) :=
  .indicator (by fun_prop) S.stdPrincipalLevel.isOpen'.preimage_of_continuous.measurableSet

open scoped Classical in
/-- Assume `S.IsAdmissible`. For a = (c, i) and adelic g, sum `X.cutBessel a` at u·g over u in the
rational unipotent group `S.classUnipotent c`, with u embedded by `X.ratEquiv`. The sum is W_i(y),
the i-th coordinate of the full Bessel function `S.besselFn` at the image y of g_∞ under
`X.realHomeomorph`, if h_c⁻¹ ι(η) ψ(g_f) lies in `S.principalLevel`, and 0 otherwise. Here
h_c = `S.classRep c`, η is the central element in `X : S.Fits V l kw Y η`, ι = `S.inclHFin` and
ψ = `X.finiteEquiv`. -/
theorem tsum_cutBessel_classUnipotent :
    ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * g) =
      if (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2) ∈ S.principalLevel then
        S.besselFn .full (X.realHomeomorph g.1) a.2
      else 0 := by
  -- `S.besselFn` and the condition at the finite places are invariant under `S.classUnipotent a.1`,
  -- and the cutoffs `S.classCutoff` sum to `1` over this group.
  let x : S.GFin := S.inclHFin η * X.finiteEquiv g.2
  have h_level (u : S.classUnipotent a.1) :
      (S.classRep a.1)⁻¹ * (S.ratToFin u * x) ∈ S.principalLevel ↔
        (S.classRep a.1)⁻¹ * x ∈ S.principalLevel := by
    have hu : (S.classRep a.1)⁻¹ * S.ratToFin u * S.classRep a.1 ∈ S.principalLevel := by
      simpa using (Subgroup.mem_inf.1 u.2).2
    simp [← S.principalLevel.mul_mem_cancel_left hu (y := (S.classRep a.1)⁻¹ * x), mul_assoc]
  simp only [cutBessel_ratEquiv_mul, besselFn_mul_of_mem_classUnipotent, h_level, x]
  split
  · exact tsum_toReal_smul_of_tsum_eq_one (S.tsum_classCutoff_eq_one a.1 (X.realHomeomorph g.1)) _
  · exact tsum_zero

/-- Let V fit the admissible filling data S (the hypothesis X) and let a = (class, coordinate). The
sums over γ in the group `V.Γ` of rational points of the norms of the cut-off Bessel function
`X.cutBessel a` at γg are bounded uniformly in the adelic point g.

Known result: a step in the convergence of Poincaré series along a Bessel subgroup. -/
theorem exists_tsum_enorm_cutBessel_le :
    ∃ M : NNReal, ∀ g : New.G E ε, ∑' γ : V.Γ, ‖X.cutBessel a (γ * g)‖ₑ ≤ M := by
  -- `M` bounds the sum of the norms over the set `T` of terms over `(c, 1, c)` with `c = a.1`.
  let T : Set (S.G E) := Set.univ ∩ S.termsOver a.1 1 a.1
  obtain ⟨M, hM⟩ : ∃ M : NNReal, ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      ∑' γ : T, S.classCutoff a.1 ((S.ratToInf γ)⁻¹ * y) *
        ∏ v, ‖(S.besselSystem v).besselFn .full (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤ M :=
    (exists_tsum_classCutoff_mul_prod_enorm_le .univ a.1 1).imp fun _ hM y ↦
      (ENNReal.le_tsum a.1).trans (hM y)
  refine ⟨M, fun g ↦ ?_⟩
  -- All terms vanish unless some `δ` satisfies the level condition `InLevel δ` at the finite
  -- places. Then write the terms as `γ⁻¹ * δ` and compare with `hM` at the point
  -- `S.ratToInf δ * X.realHomeomorph g.1`.
  let InLevel (δ : S.G E) : Prop :=
    (S.classRep a.1)⁻¹ * (S.ratToFin δ * (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel
  have h_zero (δ : S.G E) (hδ : ¬InLevel δ) : X.cutBessel a (X.ratEquiv δ * g) = 0 :=
    (X.cutBessel_ratEquiv_mul a g δ).trans (ite_eq_right hδ)
  rw [← X.ratEquiv.tsum_eq]
  obtain h_none | ⟨δ, hδ⟩ : (∀ δ, ¬InLevel δ) ∨ ∃ δ, InLevel δ := by grind
  · simp [h_zero _ (h_none _)]
  -- If `γ⁻¹ * δ` satisfies the condition too, then `γ` lies in `T`.
  have h_over (γ : S.G E) (hγ : InLevel (γ⁻¹ * δ)) : γ ∈ T := by
    simpa [T, principalLevel, termsOver, translateByClassReps, mul_assoc] using mul_mem hδ
      (inv_mem hγ)
  calc ∑' γ : S.G E, ‖X.cutBessel a (X.ratEquiv γ * g)‖ₑ
      = ∑' γ : S.G E, ‖X.cutBessel a (X.ratEquiv (γ⁻¹ * δ) * g)‖ₑ :=
        ((Equiv.divLeft δ).symm.tsum_eq _).symm
    _ = ∑' γ : T, ‖X.cutBessel a (X.ratEquiv (γ.val⁻¹ * δ) * g)‖ₑ := by
        refine (tsum_subtype_eq_of_support_subset fun γ hγ ↦ h_over γ (by_contra fun h ↦ ?_)).symm
        exact hγ (by simp only [h_zero _ h, enorm_zero])
    _ ≤ M := by
        refine le_trans (ENNReal.tsum_le_tsum fun γ ↦ ?_) (hM (S.ratToInf δ * X.realHomeomorph g.1))
        simpa only [map_mul S.ratToInf, map_inv, mul_assoc] using
          X.enorm_cutBessel_ratEquiv_mul_le a g (γ.val⁻¹ * δ)

/-! ### Unfolding and Petersson products -/

/-- If the filling data are admissible, each cut-off Bessel function `X.cutBessel a` is integrable
on the adelic group. -/
theorem integrable_cutBessel : Integrable (X.cutBessel a) := by
  -- The sum of its norms over `V.Γ` is bounded and the quotient by `V.Γ` has finite volume.
  refine ⟨by fun_prop, ?_⟩
  calc ∫⁻ g, ‖X.cutBessel a g‖ₑ
    _ = ∫⁻ g, ∫⁻ γ : V.Γ, ‖X.cutBessel a (γ • g)‖ₑ ∂.count ∂V.quotMeasure :=
      (lintegral_orbitMeasure_lintegral (by fun_prop)).symm
    _ < ⊤ := by
      simp_rw [lintegral_count]
      exact IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _
        (X.exists_tsum_enorm_cutBessel_le a)

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- A function y invariant under Γ = `V.Γ` moves into the sum over Γ of the translates of
`X.cutBessel a`. -/
private theorem mul_tsum_cutBessel {y : New.G E ε → ℂ}
    (hy_inv : ∀ (γ : V.Γ) (g : New.G E ε), y (γ * g) = y g) :
    y g * ∑' γ : V.Γ, X.cutBessel a (γ * g) = ∑' γ : V.Γ, y (γ * g) * X.cutBessel a (γ * g) := by
  simp only [hy_inv, tsum_mul_left]

/-- For admissible filling data and a form y on V of any type e (a bounded automorphic function),
the product y·`X.cutBessel a` is integrable on the adelic group. -/
theorem integrable_mul_cutBessel {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable fun g : New.G E ε ↦ y g * X.cutBessel a g := by
  simpa only [mul_comm, id] using
    hy.isBoundedMeasurable.integrable_mul_comp (X.integrable_cutBessel a) id

/-- For admissible filling data and a form y on V of any type e, the product of y with the sum over
Γ = `V.Γ` of the translates of `X.cutBessel a` is integrable on Γ∖G. -/
theorem integrable_mul_tsum_cutBessel {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable (fun g : New.G E ε ↦ y g * ∑' γ : V.Γ, X.cutBessel a (γ * g)) V.Γ.quotMeasure := by
  have hy_inv (γ : V.Γ) (g : New.G E ε) : y (γ * g) = y g := hy.rat_mul _ γ.property g
  simpa only [mul_tsum_cutBessel a _ hy_inv] using
    integrable_quotMeasure_tsum V.Γ (integrable_mul_cutBessel a hy)

/-- Unfolding of one term, for admissible filling data and a form y on V of any type e: the
integral over Γ∖G of y times the sum over Γ = `V.Γ` of the translates of `X.cutBessel a` is
∫_G y·`X.cutBessel a`. -/
theorem integral_mul_tsum_cutBessel {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    ∫ g : New.G E ε, y g * ∑' γ : V.Γ, X.cutBessel a (γ * g) ∂V.Γ.quotMeasure =
      ∫ g : New.G E ε, y g * X.cutBessel a g := by
  have hy_inv (γ : V.Γ) (g : New.G E ε) : y (γ * g) = y g := hy.rat_mul _ γ.property g
  simpa only [mul_tsum_cutBessel a _ hy_inv] using
    integral_quotMeasure_tsum_eq V.Γ (integrable_mul_cutBessel a hy)

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- The product of y with the Poincaré series of φ, expanded over the pairs a. -/
private theorem mul_poincareSeries_eq_sum (y : New.G E ε → ℂ) :
    y g * X.poincareSeries φ g =
      ∑ a : S.Classes × S.BesselCoord, φ a * (y g * ∑' γ : V.Γ, X.cutBessel a (γ * g)) := by
  simp only [poincareSeries, Finset.mul_sum, mul_left_comm]

/-- For admissible filling data and a form y on V of any type e (a bounded automorphic function),
the product of y with the Poincaré series of φ is integrable on Γ∖G. -/
theorem integrable_mul_poincareSeries {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable (fun g : New.G E ε ↦ y g * X.poincareSeries φ g) V.Γ.quotMeasure := by
  simp only [mul_poincareSeries_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_mul_tsum_cutBessel a hy).const_mul (φ a)

/-- Unfolding, for admissible filling data and a form y on V of any type e (a bounded automorphic
function): the integral over Γ∖G of y times the Poincaré series of φ is
∑_a φ_a ∫_G y·`X.cutBessel a`. -/
theorem integral_mul_poincareSeries {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    ∫ g : New.G E ε, y g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      ∑ a : S.Classes × S.BesselCoord, φ a * ∫ g : New.G E ε, y g * X.cutBessel a g := by
  simp only [mul_poincareSeries_eq_sum]
  rw [integral_finsetSum _ fun a _ ↦ (integrable_mul_tsum_cutBessel a hy).const_mul (φ a)]
  simp only [integral_const_mul, integral_mul_tsum_cutBessel _ hy]

/-- Unfolding, for admissible filling data S. Let y be a form on V of any type e (a bounded
automorphic function). Then y times the Poincaré series of φ is integrable on Γ∖G, with integral ∑_a
φ_a ∫_G y·`X.cutBessel a`.

Known result: the unfolding of Poincaré series along a Bessel subgroup. -/
theorem integrable_and_integral_mul_poincareSeries {e : GInf E ε → ℂ} {y : New.G E ε → ℂ}
    (hy : V.IsForm e y) :
    Integrable (fun g : New.G E ε ↦ y g * X.poincareSeries φ g) V.Γ.quotMeasure ∧
    ∫ g : New.G E ε, y g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      ∑ a : S.Classes × S.BesselCoord, φ a * ∫ g : New.G E ε, y g * X.cutBessel a g :=
  ⟨integrable_mul_poincareSeries φ hy, integral_mul_poincareSeries φ hy⟩

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- Right convolution over the real points with `typeKernel l ε` fixes each coordinate of the full
Bessel function, read on G_∞ through `X.realHomeomorph`. -/
theorem integral_typeKernel_mul_besselFn (x : GInf E ε) (i : S.BesselCoord) :
    ∫ z : GInf E ε, typeKernel l ε z * S.besselFn .full (X.realHomeomorph (x * z)) i =
      S.besselFn .full (X.realHomeomorph x) i := by
  -- `X.realHomeomorph` is `frameEquiv.symm` at each place, followed by a left translation.
  have h_homeo (z : GInf E ε) (v : NumberField.InfinitePlace E) :
      X.realHomeomorph (x * z) v = X.realHomeomorph x v * DiscreteSeries.frameEquiv.symm (z v) := by
    simp [realHomeomorph, mul_assoc]
    rfl
  -- The integrand is a product over the places, and the kernel at `v` fixes the local function.
  let F (v : NumberField.InfinitePlace E) (z : USign ε) : ℂ := (l v).dsKernel z *
    (S.besselSystem v).besselFn .full (X.realHomeomorph x v * DiscreteSeries.frameEquiv.symm z)
      (i v)
  calc ∫ z : GInf E ε, typeKernel l ε z * S.besselFn .full (X.realHomeomorph (x * z)) i
      = ∫ z : GInf E ε, ∏ v, F v (z v) := by simp only [F, besselFn, h_homeo, prod_mul_distrib]
    _ = ∏ v, ∫ z : USign ε, F v z := integral_fintype_prod_volume_eq_prod F
    _ = S.besselFn .full (X.realHomeomorph x) i :=
        prod_congr rfl fun v _ ↦ (X.isDiscreteSeriesBessel v).integral_dsKernel_mul
          (X.realHomeomorph x v) (i v)

/-- Assume `S.IsAdmissible`. Let a = (c, i) and δ be in the adelic group. Consider the function
x ↦ sum over u in `S.classUnipotent c` of `X.cutBessel a` (u δ x). This function is fixed by right
convolution with `typeKernel l ε`: its convolution at each g equals its value at g. -/
theorem realConv_tsum_cutBessel_classUnipotent (δ : New.G E ε) :
    realConv (typeKernel l ε)
        (fun x : New.G E ε ↦ ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * (δ * x))) g
          =
      ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * (δ * g)) := by
  classical
  -- The sum is a translate of `S.besselFn` times an indicator at the finite places.
  have h_sum (x : GInf E ε) :
      ∑' u : S.classUnipotent a.1, X.cutBessel a ((X.ratEquiv u : New.G E ε) * (δ * (g * (x, 1)))) =
        if (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv (δ * g).2) ∈ S.principalLevel then
          S.besselFn .full (X.realHomeomorph ((δ * g).1 * x)) a.2
        else 0 := by
    simp [tsum_cutBessel_classUnipotent, mul_assoc]
  simp only [realConv, h_sum, tsum_cutBessel_classUnipotent]
  split
  · exact X.integral_typeKernel_mul_besselFn _ _
  · simp only [mul_zero, integral_zero]

/-- Let V fit the admissible filling data S (the hypothesis X) and let a = (class, coordinate). The
series g ↦ ∑_γ `X.cutBessel a` (γg) over the rational points γ ∈ `V.Γ` is a form on V of type
`typeKernel l ε` (the discrete series kernel of parameter l) and level `S.stdPrincipalLevel`. -/
theorem exists_levelSpace_tsum_cutBessel_eq :
    ∃ y : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel, ∀ g : New.G E ε,
      ∑' γ : V.Γ, X.cutBessel a (γ * g) = (y : V.Form (typeKernel l ε)) g := by
  obtain ⟨M, hM⟩ := X.exists_tsum_enorm_cutBessel_le a
  -- Group the series by cosets of `S.classUnipotent a.1`; `F q` is the part of the coset `q`.
  let cosetEquiv : (S.G E ⧸ S.classUnipotent a.1) × S.classUnipotent a.1 ≃ V.Γ :=
    (cosetProdEquiv (S.classUnipotent a.1)).trans X.ratEquiv.toEquiv
  let F (q : S.G E ⧸ S.classUnipotent a.1) (g : New.G E ε) : ℂ :=
    ∑' u : S.classUnipotent a.1, X.cutBessel a (cosetEquiv (q, u) * g)
  have h_group (g : New.G E ε) :
      ∑' γ : V.Γ, X.cutBessel a (γ * g) = ∑' q : S.G E ⧸ S.classUnipotent a.1, F q g := by
    rw [← cosetEquiv.tsum_eq]
    exact (cosetEquiv.summable_iff.2 (.of_enorm ((hM g).trans_lt ENNReal.coe_lt_top).ne)).tsum_prod
  have h_bound (g : New.G E ε) : ∑' q : S.G E ⧸ S.classUnipotent a.1, ‖F q g‖ₑ ≤ M := by
    grw [← hM g, ← cosetEquiv.tsum_eq, ENNReal.tsum_prod', ← enorm_tsum_le_tsum_enorm]
  have h_fix (q : S.G E ⧸ S.classUnipotent a.1) (g : New.G E ε) :
      realConv (typeKernel l ε) (F q) g = F q g := by
    simpa [F, cosetEquiv, mul_assoc] using
      X.realConv_tsum_cutBessel_classUnipotent a g (X.ratEquiv q.out⁻¹)
  have h_level : HasLevel (X.cutBessel a) S.stdPrincipalLevel := fun k hk g ↦ by
    classical
    rw [cutBessel, cutBessel, show (g * ((1 : GInf E ε), k)).1 = g.1 from mul_one g.1]
    exact if_congr (by rw [Prod.snd_mul, ← mul_assoc, mul_mem_cancel_right hk]) rfl rfl
  have : Countable (S.G E ⧸ S.classUnipotent a.1) := inferInstanceAs (Countable (Quotient _))
  obtain ⟨y, hy⟩ :
      ∃ y : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel.toSubgroup,
        (y.val : New.G E ε → ℂ) = fun g : New.G E ε ↦
          ∑' q : S.G E ⧸ S.classUnipotent a.1, realConv (typeKernel l ε) (F q) g :=
    V.exists_form_eq_tsum X.isIdempotentKernel S.stdPrincipalLevel (by fun_prop) h_level h_group
      ENNReal.coe_ne_top h_bound
  exact ⟨y, fun g ↦ by simp only [hy, h_fix, h_group]⟩

variable (X) in
open scoped Classical in
/-- For admissible filling data, the linear map from source forms φ to forms of type
`typeKernel l ε` and level `S.stdPrincipalLevel` that sends the basis vector at a to the form
g ↦ ∑_{γ∈Γ} `X.cutBessel a` (γg). It sends φ to the Poincaré series of φ, by
`New.Filling.Fits.coe_poincareMap`. -/
def poincareMap :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
  (basisFun 2 ℂ (S.Classes × S.BesselCoord)).constr ℂ fun a : S.Classes × S.BesselCoord ↦
    (X.exists_levelSpace_tsum_cutBessel_eq a).choose

omit [S.IsAdmissible] in
/-- Let the hermitian space V fit the admissible filling data S (the hypothesis X), and let φ be a
vector with coordinates φ_a indexed by pairs a = (class, Bessel coordinate). The form
`X.poincareMap φ` on V, of type `typeKernel l ε` and level `S.stdPrincipalLevel`, is as a function
on the adelic group the Poincaré series `X.poincareSeries φ`. -/
theorem coe_poincareMap (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ⇑(X.poincareMap φ : V.Form (typeKernel l ε)) = X.poincareSeries φ := by
  -- The series of each `X.cutBessel a` is a form `y a`, and `X.poincareMap φ = ∑_a φ_a y a`.
  let y (a : S.Classes × S.BesselCoord) :
      levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
    (X.exists_levelSpace_tsum_cutBessel_eq a).choose
  have hy (a : S.Classes × S.BesselCoord) (g : New.G E ε) :
      ∑' γ : V.Γ, X.cutBessel a (γ * g) = (y a : V.Form (typeKernel l ε)) g :=
    (X.exists_levelSpace_tsum_cutBessel_eq a).choose_spec g
  have h_sum : X.poincareMap φ = ∑ a : S.Classes × S.BesselCoord, φ a • y a := by
    simp [poincareMap, y]
  funext g
  -- Evaluation at `g` is linear.
  let ev : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel →ₗ[ℂ] ℂ :=
    { toFun z := (z : V.Form (typeKernel l ε)) g
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  calc ev (X.poincareMap φ)
      = ∑ a : S.Classes × S.BesselCoord, φ a * ev (y a) := by
        simp only [h_sum, map_sum, map_smul, smul_eq_mul]
    _ = X.poincareSeries φ g := sum_congr rfl fun a _ ↦ congrArg (φ a * ·) (hy a g).symm

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- The homeomorphism `X.realHomeomorph` from G_∞ onto ∏_v `𝔰.G₁` preserves the volumes. -/
theorem measurePreserving_realHomeomorph : MeasurePreserving X.realHomeomorph.toMeasurableEquiv :=
  .symm X.realHomeomorph.symm.toMeasurableEquiv <| volume_preserving_pi fun _ ↦
    DiscreteSeries.measurePreserving_frameEquiv.comp (measurePreserving_mul_left _ _)

variable (X) in
/-- The point ψ⁻¹(ι(η)⁻¹ h_c) of the finite adelic group of V that represents the class c. Here
h_c = `S.classRep c`, ψ = `New.Filling.Fits.finiteEquiv`, ι = `New.Filling.inclHFin`, and η is the
central element of the fit. -/
def classPoint (c : S.Classes) : Gf E 𝔰.BesselIndex :=
  X.finiteEquiv.symm ((S.inclHFin η)⁻¹ * S.classRep c)

open scoped Classical in
omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- The function `X.cutBessel a g` equals `S.classCutoff a.1` times the `a.2`-th coordinate of
`S.besselFn .full`, both evaluated at `X.realHomeomorph g.1`, times the indicator of
`S.stdPrincipalLevel` evaluated at `(X.classPoint a.1)⁻¹ * g.2`. -/
theorem cutBessel_eq_mul_indicator (g : New.G E ε) :
    X.cutBessel a g =
      ((S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1)
        a.2) *
        S.stdPrincipalLevel.carrier.indicator 1 ((X.classPoint a.1)⁻¹ * g.2) := by
  have h_point : (X.classPoint a.1)⁻¹ = X.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) := by
    simp [classPoint]
  simp [cutBessel, h_point, Set.indicator]

/-- **Folding.** Let V fit the admissible filling data S (the hypothesis X), and let z be a form on
V of type e and principal level J = `S.stdPrincipalLevel`. The integral over Γ∖G, Γ = `V.Γ`, of z
times the Poincaré series of φ is the volume of J times the sum over the classes c of ∫_{G_∞} β_c(y)
(∑_i φ_{(c, i)} W_i(y)) z(x, x_c) dx. Here y is the image of x under `X.realHomeomorph`,
x_c = `X.classPoint c`, W_i is the i-th coordinate of the Bessel function, and
β_c = `S.classCutoff c` is the cutoff for the quotient by `S.classUnipotent c`. -/
theorem integral_mul_poincareSeries_eq_sum_classes {e : GInf E ε → ℂ} {z : New.G E ε → ℂ}
    (hz : V.IsForm e z) (hz_level : HasLevel z S.stdPrincipalLevel.toSubgroup) :
    ∫ g : New.G E ε, z g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      volume.real S.stdPrincipalLevel.carrier * ∑ c : S.Classes, ∫ x : GInf E ε,
        (S.classCutoff c (X.realHomeomorph x)).toReal •
          (∑ i : S.BesselCoord, φ (c, i) * S.besselFn .full (X.realHomeomorph x) i) *
            z (x, X.classPoint c) := by
  rw [X.integral_mul_poincareSeries φ hz, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  -- On the coset of `x_c` the form `z` does not depend on the finite part, so the integrand splits.
  set A : GInf E ε → ℂ := fun x ↦ (S.classCutoff c (X.realHomeomorph x)).toReal •
    (∑ i : S.BesselCoord, φ (c, i) * S.besselFn .full (X.realHomeomorph x) i) * z
      (x, X.classPoint c)
  let χ (x : Gf E 𝔰.BesselIndex) : ℂ :=
    S.stdPrincipalLevel.carrier.indicator 1 ((X.classPoint c)⁻¹ * x)
  have h_split (g : New.G E ε) :
      ∑ i : S.BesselCoord, φ (c, i) * (z g * X.cutBessel (c, i) g) = A g.1 * χ g.2 := by
    simp only [cutBessel_eq_mul_indicator]
    by_cases hg : (X.classPoint c)⁻¹ * g.2 ∈ S.stdPrincipalLevel.carrier
    · have h_value : z g = z (g.1, X.classPoint c) := by
        simpa using hz_level _ hg (g.1, X.classPoint c)
      simp only [A, χ, h_value, real_smul, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    · simp [χ, Set.indicator_of_notMem hg]
  have h_vol : ∫ x : Gf E 𝔰.BesselIndex, χ x = volume.real S.stdPrincipalLevel.carrier := by
    rw [integral_mul_left_eq_self (Set.indicator _ 1), Pi.one_def,
      integral_indicator_const _ S.stdPrincipalLevel.isOpen'.measurableSet, real_smul, mul_one]
  calc
    ∑ i : S.BesselCoord, φ (c, i) * ∫ g : New.G E ε, z g * X.cutBessel (c, i) g
      = ∫ g : New.G E ε, A g.1 * χ g.2 := by
        simp only [← h_split, ← integral_const_mul]
        exact (integral_finsetSum _ fun i _ ↦ (integrable_mul_cutBessel (c, i) hz).const_mul _).symm
    _ = (∫ x : GInf E ε, A x) * ∫ x : Gf E 𝔰.BesselIndex, χ x := integral_prod_mul A χ
    _ = _ := by rw [h_vol, mul_comm]

end Series

omit [HasPrimitiveRoot5040 E] p in
/-- The principal level `S.stdPrincipalLevel` is normalised by the integral group `New.stdLevel`, so
the translate by an integral k of a function of principal level has principal level. -/
theorem hasLevel_mul_right {S : Filling E 𝔰} {z : New.G E ε → ℂ}
    (hz : HasLevel z S.stdPrincipalLevel.toSubgroup) (k : stdLevel E 𝔰.BesselIndex) :
    HasLevel (fun g : New.G E ε ↦ z (g * (1, k.1))) S.stdPrincipalLevel.toSubgroup := by
  rintro _ ⟨u, hu, rfl⟩ g
  have h_conj : ((k⁻¹ * u * k : stdLevel E 𝔰.BesselIndex) : Gf E 𝔰.BesselIndex) ∈
      S.stdPrincipalLevel.toSubgroup :=
    ⟨k⁻¹ * u * k, Normal.conj_mem' inferInstance u hu k, rfl⟩
  have h_swap : g * (1, u.1) * (1, k.1) = g * (1, k.1) * (1, (k⁻¹ * u * k).1) := by
    simp [mul_assoc]
  exact (congrArg z h_swap).trans (hz _ h_conj (g * (1, k.1)))

omit [HasPrimitiveRoot5040 E] in
/-- Let S be filling data, K = `S.latticeStabilizer` the integral points of its finite adelic
unitary group, and K(M) = `S.principalLevel` the elements of K whose reduction at the chosen places
is 1. Let c, c' be classes with representatives h_c = `S.classRep c` and h_c', let x be a finite
adelic point with h_c⁻¹ x ∈ K(M), and let k ∈ K have reduction s. For a rational point γ with finite
part γ_f = `S.ratToFin γ`, the element h_c'⁻¹ γ_f⁻¹ x k lies in K(M) if and only if γ is a term over
(c, s, c'). -/
theorem mem_principalLevel_iff_mem_termsOver {S : Filling E 𝔰} {c : S.Classes} (c' : S.Classes)
    {s : S.ResidueGL} {x : S.GFin} (hx : (S.classRep c)⁻¹ * x ∈ S.principalLevel)
    {k : S.latticeStabilizer} (hk : S.reduction k = s) (γ : S.G E) :
    (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) ∈ S.principalLevel ↔
      γ ∈ S.termsOver c s c' := by
  -- With `m = h_c⁻¹ x` in K of reduction 1, the element in question is `(h_c⁻¹ γ_f h_c')⁻¹ m k`.
  obtain ⟨m, hm_red, hm⟩ : ∃ m : S.latticeStabilizer,
      S.reduction m = 1 ∧ (m : S.GFin) = (S.classRep c)⁻¹ * x := mem_map.1 hx
  have h_elem : (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) =
      (S.translateByClassReps c c' γ)⁻¹ * (m * k : S.latticeStabilizer) := by
    simp [hm, translateByClassReps, mul_assoc]
  have h_red : S.reduction (m * k) = s := by rw [map_mul, hm_red, hk, one_mul]
  rw [h_elem]
  constructor
  · intro h_mem
    obtain ⟨n, hn_red, hn⟩ : ∃ n : S.latticeStabilizer, S.reduction n = 1 ∧
        (n : S.GFin) = (S.translateByClassReps c c' γ)⁻¹ * (m * k : S.latticeStabilizer) :=
          mem_map.1 h_mem
    have h_term : S.reduction (m * k * n⁻¹) = s := by
      rw [map_mul, map_inv, hn_red, h_red, inv_one, mul_one]
    exact ⟨m * k * n⁻¹, h_term, by simp [hn, mul_assoc]⟩
  · rintro ⟨n, hn_red, hn⟩
    have h_one : S.reduction (n⁻¹ * (m * k)) = 1 := by
      rw [map_mul, map_inv, hn_red, h_red, inv_mul_cancel]
    exact mem_map.2 ⟨n⁻¹ * (m * k), h_one, by simp [hn]⟩

/-- Let the filling data S be admissible, let T be a set of rational points, c and c' classes with
representatives h_c and h_c', and s a family of matrices over the residue fields of the chosen
places. The terms over (c, s, c') are the rational γ such that h_c⁻¹ γ h_c' lies in
`S.latticeStabilizer` and has reduction s. The amplitude sum is the sum, over the terms γ in T, of
the integrals over y ∈ ∏_v `𝔰.G₁` of β_c(y) β_c'(γ⁻¹y) `S.besselKernel .full γ y`. In its entry
i = (i₁, i₂) sum and integral can be exchanged. Here `𝔰.G₁` is the complex unitary group of the
hermitian form of the shape 𝔰, β_c is the cutoff `S.classCutoff c`, and the entry i of the kernel is
W_{i₁}(y) conj(W_{i₂}(γ⁻¹y)), with W the full Bessel function. -/
theorem amplitudeSum_apply_eq_integral_tsum {S : Filling E 𝔰} [S.IsAdmissible] (T : Set (S.G E))
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) (i : S.BesselCoord × S.BesselCoord) :
    S.amplitudeSum .full T c s c' i =
      ∫ y : NumberField.InfinitePlace E → 𝔰.G₁, ∑' γ : ↥(T ∩ S.termsOver c s c'),
        (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
          S.besselKernel .full γ y i := by
  have h_fin : ∑' γ : ↥(T ∩ S.termsOver c s c'), ∫⁻ y,
      ‖(S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
        S.besselKernel .full γ y‖ₑ < ⊤ := by
    grw [enorm_toReal_smul_le]
    exact (ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)
  simpa only [amplitudeSum, amplitude, PiLp.smul_apply] using
    tsum_integral_apply (by fun_prop) h_fin i

open scoped Classical in
/-- Let the hermitian space V fit the admissible filling data S, and let 𝒫a be the Poincaré series
(`X.poincareMap`) of the basis vector at a, as a form on V of type `typeKernel l ε`. For a = (c, i),
a' = (c', i') and k in `New.stdLevel` with reduction s at the chosen places, the Petersson product
⟨k𝒫a', 𝒫a⟩ is the volume of `S.stdPrincipalLevel` times the (i, i') entry of the amplitude sum, ∑_γ
∫ β_c(y) β_c'(γ⁻¹y) W_i(y) conj(W_i'(γ⁻¹y)) dy. Here γ runs over the rational points such that h_c⁻¹
γ h_c' lies in `S.latticeStabilizer` and has reduction s, y runs over ∏_v `𝔰.G₁`,
h_c = `S.classRep c`, β_c = `S.classCutoff c`, and W is the full Bessel function
`S.besselFn .full`. -/
theorem petersson_poincare {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε}
    {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
    {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} {X : S.Fits V l kw Y η} [S.IsAdmissible]
    (c c' : S.Classes) (i i' : S.BesselCoord) {k : stdLevel E 𝔰.BesselIndex} {s : S.ResidueGL}
    (hs : stdLevel.reduceFamily (fun w : Σ j : Fin 2, S.chosenPlaces j ↦ (w.snd : FinPlace E)) k =
      Sigma.uncurry s) :
    inner ℂ
        (V.formRep (typeKernel l ε) (k : Gf E 𝔰.BesselIndex)
          (X.poincareMap (EuclideanSpace.single (c', i') 1) : V.Form (typeKernel l ε)))
        (X.poincareMap (EuclideanSpace.single (c, i) 1)) =
      volume.real S.stdPrincipalLevel.carrier *
        S.amplitudeSum .full Set.univ c s c' (i, i') := by
  -- Fold the series of `(c, i)` against the translate `z` of that of `(c', i')`, which stays a sum.
  set z : V.Form (typeKernel l ε) := V.formRep (typeKernel l ε) (k : Gf E 𝔰.BesselIndex)
    (X.poincareMap (EuclideanSpace.single (c', i') 1) : V.Form (typeKernel l ε))
  have hz_level : HasLevel (star ⇑z) S.stdPrincipalLevel.toSubgroup := fun u hu g ↦
    congrArg star (hasLevel_mul_right
      (V.mem_levelSpace_formRep_iff.1 (X.poincareMap (.single (c', i') 1)).property) k u hu g)
  -- At `(x, x_c)` the term `γ⁻¹` of the series survives exactly when `γ` lies over `(c, s, c')`.
  have h_value (x : GInf E ε) : z (x, X.classPoint c) =
      ∑' γ : ↥(Set.univ ∩ S.termsOver c s c'),
        (S.classCutoff c' ((S.ratToInf γ)⁻¹ * X.realHomeomorph x)).toReal •
          S.besselFn .full ((S.ratToInf γ)⁻¹ * X.realHomeomorph x) i' := by
    obtain ⟨hk_mem, hk_red⟩ := (X.reduction_finiteEquiv_iff k s).2 ⟨k.property, hs⟩
    have h_one : (S.classRep c)⁻¹ * S.classRep c ∈ S.principalLevel := by simp
    have h_term (γ : S.G E) :
        X.cutBessel (c', i') ((X.ratEquiv γ⁻¹ : New.G E ε) * ((x, X.classPoint c) * (1, k.1))) =
          if γ ∈ S.termsOver c s c' then
            (S.classCutoff c' ((S.ratToInf γ)⁻¹ * X.realHomeomorph x)).toReal •
              S.besselFn .full ((S.ratToInf γ)⁻¹ * X.realHomeomorph x) i' else 0 := by
      rw [cutBessel_ratEquiv_mul]
      simp [← mem_principalLevel_iff_mem_termsOver c' h_one hk_red γ, classPoint, mul_assoc]
    calc
      _ = ∑' γ : S.G E,
          X.cutBessel (c', i')
            ((X.ratEquiv γ⁻¹ : New.G E ε) * ((x, X.classPoint c) * (1, k.1))) := by
        change (X.poincareMap (.single (c', i') 1)).val ((x, X.classPoint c) * (1, k.1)) = _
        rw [X.coe_poincareMap]
        simp [poincareSeries, ← ((Equiv.inv (S.G E)).trans X.ratEquiv.toEquiv).tsum_eq]
      _ = _ := by
        rw [← tsum_subtype_eq_of_support_subset (s := Set.univ ∩ S.termsOver c s c')]
        · exact tsum_congr fun γ ↦ by rw [h_term, ite_eq_left γ.property.2]
        · exact fun γ hγ ↦ ⟨trivial, by_contra fun h ↦ hγ ((h_term γ).trans (ite_eq_right h))⟩
  calc
    _ = ∫ g : New.G E ε, star (z g) * X.poincareSeries (.single (c, i) 1) g ∂V.Γ.quotMeasure := by
      rw [← X.coe_poincareMap]
      rfl
    _ = volume.real S.stdPrincipalLevel.carrier * ∫ x : GInf E ε,
        (S.classCutoff c (X.realHomeomorph x)).toReal • S.besselFn .full (X.realHomeomorph x) i *
          star (z (x, X.classPoint c)) := by
      refine (integral_mul_poincareSeries_eq_sum_classes _ (z.property : V.IsForm _ z).conj
        hz_level).trans ?_
      rw [Fintype.sum_eq_single c fun d hd ↦ by simp [Prod.ext_iff, hd]]
      simp [Prod.ext_iff]
    _ = _ := by
      rw [amplitudeSum_apply_eq_integral_tsum, ← X.measurePreserving_realHomeomorph.integral_comp']
      refine congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_))
      simp only [h_value, tsum_star, ← tsum_mul_left, besselKernel, ENNReal.toReal_mul, real_smul,
        ofReal_mul, star_mul', Homeomorph.toMeasurableEquiv_coe, RCLike.star_def, conj_ofReal]
      exact tsum_congr fun γ ↦ by ring

end Fits

end New.Filling

end PoincareSeries

/-!
## Groups of a graded fitting space and source forms in Bessel coordinates

* `New.Filling.Fits.adelicToFin_adelicEquiv_inclX`, `New.Filling.Fits.finiteEquiv_inclX`,
  `New.Filling.Fits.adelicToInf_inclX`: the embeddings of U(X₀) agree.
-/

open Matrix in
/-- In the labelling `𝔰.besselIndexEquiv`, the matrix acting by m on κ and trivially on the string
of length 2ϱ + 1 is the block matrix with m in the κ-block and the identity elsewhere. -/
lemma New.Shape.submatrix_fromBlocks_besselIndexEquiv (𝔰 : Shape) {R : Type*} [Zero R] [One R]
    (m : Matrix 𝔰.κ 𝔰.κ R) :
    (fromBlocks m 0 0 1).submatrix 𝔰.besselIndexEquiv.symm 𝔰.besselIndexEquiv.symm =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks m 0 0 1) 0 0 1) := by
  -- Compare entries block by block; what is left is arithmetic of the string indices.
  ext (i | (i | i) | i) (j | (j | j) | j) <;>
    simp [besselIndexEquiv, Matrix.one_apply, Fin.ext_iff] <;> lia

open Matrix in
/-- A Kronecker product acts on a product vector factor by factor. -/
lemma New.kroneckerPi_mulVec_prod {T : Type} [Fintype T] [DecidableEq T] {I : T → Type}
    [∀ v : T, Fintype (I v)] (M : ∀ v : T, Matrix (I v) (I v) ℂ) (z : ∀ v : T, I v → ℂ)
    (i : ∀ v : T, I v) :
    (kroneckerPi M *ᵥ fun j : ∀ v : T, I v ↦ ∏ v : T, z v (j v)) i =
      ∏ v : T, (M v *ᵥ z v) (i v) := by
  simp [kroneckerPi, mulVec, dotProduct, Finset.prod_univ_sum, Finset.prod_mul_distrib]

namespace New.Filling.Fits

open Matrix Equiv Grading

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
variable {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ}
variable {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- The grade of an index in the grading Y is twice the difference of ϱ and its level. -/
lemma gradeOf_eq_two_mul_sub_level (X : S.Fits V l kw Y η) (i : 𝔰.BesselIndex) :
    Y.gradeOf i = 2 * (𝔰.ϱ - BesselIndex.level i) := by
  rcases i with i | (i | i) | i <;>
    simp [X.index_eq, gradeOf, BesselIndex.level, Shape.besselIndexEquiv] <;> lia

/-- Under `X.adelicEquiv`, the unipotent group of the grading Y corresponds to the Bessel unipotent
group `besselU` of the adelic group of S. -/
lemma mem_unipotent_iff_mem_besselU (X : S.Fits V l kw Y η) {g : New.G E ε} :
    g ∈ Y.unipotent ↔ X.adelicEquiv g ∈ besselU := by
  -- Both groups prescribe some entries `(i, j)` of the same matrix to be those of the identity,
  -- and the prescribed entries are the same.
  have h_entry (i j : 𝔰.BesselIndex) :
      -Y.gradeOf j ≤ -Y.gradeOf i ↔ BesselIndex.level j ≤ BesselIndex.level i := by
    simp only [X.gradeOf_eq_two_mul_sub_level]
    lia
  exact forall₂_congr fun i j ↦ imp_congr_left (h_entry i j)

/-- Under `X.adelicEquiv`, the Bessel group of the grading Y corresponds to the Bessel group
`besselS` of the adelic group of S. -/
lemma mem_besselGroup_iff_mem_besselS (X : S.Fits V l kw Y η) {g : New.G E ε} :
    g ∈ Y.besselGroup ↔ X.adelicEquiv g ∈ besselS := by
  -- Both groups prescribe entries `(i, j)` of the same matrix, in the columns `j` of the string
  -- vectors of grade `≥ 0`, to be those of the identity; check each block of columns.
  have h_entry (i j : 𝔰.BesselIndex) :
      (Y.indexEquiv.symm j).isRight ∧ 0 ≤ Y.gradeOf j ∧ Y.gradeOf i ≤ Y.gradeOf j ↔
        BesselIndex.level j ≤ BesselIndex.level i ∧
          (Floors.FloorGroups.floorOf j < 𝔰.n ∧ BesselIndex.level j < 𝔰.n ∨ 𝔰.n < 𝔰.n) := by
    simp only [X.gradeOf_eq_two_mul_sub_level]
    rcases j with j | (j | j) | j <;>
      simp [X.index_eq, BesselIndex.level, Shape.besselIndexEquiv] <;> grind
  exact forall₂_congr fun i j ↦ imp_congr_left (h_entry i j)

/-- The image of `Y.inclX a` under `X.adelicEquiv` is, as a matrix over the adeles, the block matrix
that acts by `G.toUnitary a` on the κ block and fixes all other basis vectors. -/
lemma coe_adelicEquiv_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    ((X.adelicEquiv (Y.inclX a)).val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸 E)) =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks (G.toUnitary a).val 0 0 1) 0 0 1) := by
  rw [← Shape.submatrix_fromBlocks_besselIndexEquiv, ← X.index_eq]
  simp [adelicEquiv, inclX, U.reindex, U.sum]

/-- For `a` in the adelic unitary group of U(X₀) on κ: map `Y.inclX a` by `X.adelicEquiv`, then take
the finite part in the lattice basis (`S.adelicToFin`). The result is `S.inclHFin a.2`. -/
lemma adelicToFin_adelicEquiv_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToFin (X.adelicEquiv (Y.inclX a)) = S.inclHFin a.2 := by
  have h_snd : ((G.toUnitary a).val : Matrix 𝔰.κ 𝔰.κ (𝔸 E)).map Prod.snd = a.2.val := rfl
  simp [adelicToFin, U.map, inclHFin, toBesselH, Units.ext_iff, coe_adelicEquiv_inclX,
    fromBlocks_map, h_snd]

/-- The isomorphism `X.finiteEquiv` takes the finite part of `Y.inclX a` to `S.inclHFin a.2`. -/
lemma finiteEquiv_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    X.finiteEquiv (Y.inclX a).2 = S.inclHFin a.2 := by
  -- `X.finiteEquiv` is `S.adelicToFin ∘ X.adelicEquiv` conjugated by `S.inclHFin η`, which commutes
  -- with `S.inclHFin a.2` because η is central in `Gf E 𝔰.κ`.
  rw [finiteEquiv_eq_conj_adelicToFin, adelicToFin_adelicEquiv_inclX,
    ((X.central _).map _).inv_mul_cancel]

/-- The isomorphism `X.finiteEquiv` takes the embedding `Y.inclXFin` of the finite adelic points of
U(X₀) to `S.inclHFin`. -/
lemma finiteEquiv_inclXFin (X : S.Fits V l kw Y η) (a : Gf E 𝔰.κ) :
    X.finiteEquiv (Y.inclXFin a) = S.inclHFin a :=
  -- `Y.inclXFin a` is by definition the finite component of `Y.inclX (1, a)`.
  X.finiteEquiv_inclX (1, a)

/-- If `X` says that `V` with grading `Y` fits `S`, then for `a` in `Gf E 𝔰.κ` (finite adelic
U(X₀)), `Y.inclXFin a` lies in `stdLevel`, the stabiliser of the standard lattice, if and only if
`S.inclHFin a` lies in `S.latticeStabilizer`. -/
lemma inclXFin_mem_stdLevel_iff (X : S.Fits V l kw Y η) (a : Gf E 𝔰.κ) :
    Y.inclXFin a ∈ stdLevel E 𝔰.BesselIndex ↔ S.inclHFin a ∈ S.latticeStabilizer := by
  rw [← X.finiteEquiv_mem_latticeStabilizer_iff, finiteEquiv_inclXFin]

/-- A finite adelic point of U(X₀), embedded by the grading Y, lies in the principal level of V at
the chosen places if and only if its image `S.inclHFin a` lies in the principal level of S. -/
lemma inclXFin_mem_stdPrincipalLevel_iff (X : S.Fits V l kw Y η) (a : Gf E 𝔰.κ) :
    Y.inclXFin a ∈ S.stdPrincipalLevel ↔ S.inclHFin a ∈ S.principalLevel := by
  rw [X.mem_stdPrincipalLevel_iff, finiteEquiv_inclXFin]

/-- At each infinite place v, the embedding `Y.inclX` of the adelic unitary group U(X₀) on κ,
rescaled into `𝔰.G₁`, is the embedding `toBesselH` applied to the component at v. -/
lemma adelicToInf_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToInf (X.adelicEquiv (Y.inclX a)) =
      fun v : NumberField.InfinitePlace E ↦ toBesselH 𝔰 1
        ⟨a.1 v, signMatrix_one (n := 𝔰.κ) ▸ (a.1 v).property⟩ := by
  -- The diagonal rescaling `basisScale` is 1 on κ, so conjugating by it fixes this block matrix.
  have h_fst (v : NumberField.InfinitePlace E) (i j : 𝔰.κ) :
      ((G.toUnitary a).val i j).1 v = (a.1 v).val i j := rfl
  ext v (i | (i | i) | i) (j | (j | j) | j) <;>
    simp +contextual [adelicToInf_apply, coe_adelicEquiv_inclX, basisScale, toBesselH, h_fst,
      Matrix.one_apply, Nat.Prime.ne_zero, apply_ite Prod.fst, ite_apply]

/-- If the graded hermitian space V fits the filling data S, there is a linear isomorphism A from
functions on `WeylIndex 𝔰.κ kw` to functions on `S.BesselCoord` with this property. For every family
g of unitary κ×κ matrices g v, one per infinite place v, and every x, the vector A x times
`kroneckerPi` of the matrices `(S.besselSystem v).rep (g v)` equals A applied to `schur kw` of the
transposes (g v)ᵀ times x. -/
lemma exists_weylBesselEquiv (X : S.Fits V l kw Y η) :
    ∃ A : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ),
      ∀ (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ),
        A x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
            ((S.besselSystem v).rep (g v) :
              Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ)) =
          A (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) := by
  -- Multiply on the right by the Kronecker product `M` over the infinite places of the local
  -- matrices `A v`, with inverses `A' v`, that `IsDiscreteSeriesBessel.exists_conj_rep_eq_schur`
  -- gives.
  let I (v : NumberField.InfinitePlace E) : Type := WeylIndex 𝔰.κ fun _ : Unit ↦ kw v
  have h_local (v : NumberField.InfinitePlace E) :
      ∃ (A : Matrix (I v) (S.besselSystem v).Index ℂ)
        (A' : Matrix (S.besselSystem v).Index (I v) ℂ),
        A * A' = 1 ∧ A' * A = 1 ∧ ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          A * ((S.besselSystem v).rep g).val =
            (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A :=
    (X.isDiscreteSeriesBessel v).exists_conj_rep_eq_schur
  choose A A' hAA' hA'A hA using h_local
  -- `e` reads a global index as a tuple of local indices.
  let e : WeylIndex 𝔰.κ kw ≃ ∀ v, I v := (funUnique Unit (WeylIndex 𝔰.κ kw)).symm.trans (piComm _)
  let M : Matrix (WeylIndex 𝔰.κ kw) S.BesselCoord ℂ := (kroneckerPi A).submatrix e id
  have h_schur (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      (schur kw fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ =
        (kroneckerPi fun v ↦
          (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ).submatrix e e := by
    ext i j
    rw [Matrix.transpose_apply, schur_apply_eq_prod .refl]
    rfl
  have h_law (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      M * kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
        (schur kw fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * M := by
    rw [h_schur, submatrix_mul_equiv, ← kroneckerPi_mul]
    simp only [← hA, kroneckerPi_mul]
    rfl
  refine ⟨toLinearEquivRight'OfInv (M := (kroneckerPi A').submatrix id e) (M' := M)
    (by simp [M, ← coe_refl, ← kroneckerPi_mul, hA'A])
    (by simp [M, ← coe_refl, ← kroneckerPi_mul, hAA']), fun g x ↦ ?_⟩
  change x ᵥ* M ᵥ* kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
    (schur kw (fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) ᵥ* M
  rw [vecMul_vecMul, h_law, ← vecMul_vecMul, vecMul_transpose]

/-- A fixed change of coordinates as in `exists_weylBesselEquiv`, from the values of forms to the
dual of the values of the Bessel function. -/
def weylBesselEquiv (h : S.Fits V l kw Y η) : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ) :=
  h.exists_weylBesselEquiv.choose

/-- The change of coordinates `X.weylBesselEquiv` turns the Schur matrix of the transposes of the
g v into right multiplication by the Kronecker product of the local representations. -/
lemma weylBesselEquiv_vecMul (X : S.Fits V l kw Y η)
    (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ) :
    X.weylBesselEquiv x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
        ((S.besselSystem v).rep (g v) : Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ))
          =
      X.weylBesselEquiv
        (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) :=
  X.exists_weylBesselEquiv.choose_spec g x

/-- The linear isomorphism that sends an algebraic form of weight kw and level `S.sourceLevel` to
its values at the class representatives, in the coordinates `weylBesselEquiv`. -/
def sourceFormCoords (h : S.Fits V l kw Y η) :
    levelSpace (algFormRep kw 0) S.sourceLevel ≃ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  -- Evaluate at the class representatives, change coordinates in each class, then uncurry.
  freeLevelEquiv (stdSpace E 𝔰.κ).embFin (Space.weightRep kw 0 (stdSpace E 𝔰.κ)) 1
    S.classAut_eq_bot Quot.out_eq ≪≫ₗ LinearEquiv.piCongrRight
    (fun _ ↦ h.weylBesselEquiv) ≪≫ₗ LinearEquiv.symm
      (WithLp.linearEquiv .. ≪≫ₗ LinearEquiv.curry ..)

/-- If V fits the filling data S with weight kw, then `S.sourceDim` is the number of classes times
the dimension of the representation of weight kw. -/
lemma sourceDim_eq_card_mul_finrank (X : S.Fits V l kw Y η) :
    S.sourceDim = Fintype.card S.Classes * Module.finrank ℂ (WeylIndex 𝔰.κ kw → ℂ) := by
  rw [X.weylBesselEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, sourceDim]

/-- Let E be a CM field, and let V, with grading Y, fit the filling data S: among other conditions,
the Bessel system of S at each infinite place v has type (l v, kw v), and η is central. Let X₀ be
the hermitian space on `𝔰.κ` with the standard definite form. The space of algebraic forms on U(X₀)
of weight (kw, 0) and level `S.sourceLevel` has dimension `S.sourceDim`. This equals the number of
double cosets `S.Classes` of U(X₀) at that level times the dimension of `WeylIndex 𝔰.κ kw → ℂ`, the
representation of weight kw, and it is positive. -/
theorem finrank_levelSpace_eq_sourceDim {ε : 𝔰.BesselIndex → ℤˣ}
    {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
    {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (X : S.Fits V l kw Y η) :
    Module.finrank ℂ (levelSpace (algFormRep kw 0) S.sourceLevel) = S.sourceDim ∧
    S.sourceDim = Fintype.card S.Classes * Module.finrank ℂ (WeylIndex 𝔰.κ kw → ℂ) ∧
    0 < S.sourceDim := by
  refine ⟨?_, X.sourceDim_eq_card_mul_finrank, Nat.mul_pos Fintype.card_pos Fintype.card_pos⟩
  -- The level is free, so a form has one arbitrary value at each class.
  rw [X.sourceDim_eq_card_mul_finrank, Fintype.card_eq_nat_card]
  exact finrank_levelSpace_smoothFormRep S.classAut_eq_bot

end New.Filling.Fits

end

end GrhPort8
