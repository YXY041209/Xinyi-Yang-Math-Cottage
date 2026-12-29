module

public import GrhPort.G332_7
public import GrhPort.G535_10
public import Lib.Adelic.Landherr
public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import GrhPort.G526_9
public import GrhPort.G222_8

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- Lib.DiscreteSeries.Character.OpenOrbitIntegral
section GrhPort0

/-!
# Orbital integrals of discrete series coefficients and Weyl characters of U(n)

This file begins the computation of the orbital integrals of the discrete series coefficient
`New.HCParam.dsCoeff l` of `G = U(diag ε)` over the compact torus. Here `l = 2λ` is the parameter,
and `ε` is implicit in its type. If `l` has a gap then, at a point `x` of the torus with
`diag ε * x` accretive (`A` accretive: `A + Aᴴ` positive definite), the orbital integral is, up to a
constant of modulus one, a multiple of Weyl's character of `U(n)` of highest weight `λ - ρ`, minus
an error given by an integral over the unitary matrices outside the open orbit `G B`. Here `B` is
the group of invertible matrices that are upper triangular for `l`, that is, `b i j = 0` whenever
`l j < l i`; they are lower triangular when the coordinates are listed with `λ` decreasing. If `o`
reverses the order of `l`, the error is small at `diag(t ^ o i)` for small `t = 2⁻¹ ^ s`, so a
Laurent polynomial that is a multiple of it has no monomial of low level.

## Main definitions and results

* `New.le_norm_weightMinors_twoPowDiagConj`: for unitary `u`, if `f` decreases along `l` by steps of
  at least `|m|` and `h ≤ |l i - l j|`, a lower bound for `New.weightMinors l` at `u* diag(2^f) u`
  by its value at `diag(2^f)` and the entry `u i j`.
* `New.Orbital.orbital_eq_char_sub_offOrbitIntegral`: the formula for the orbital integral described
  above, with the error `New.Orbital.offOrbitIntegral`.
* `New.Orbital.coeff_eq_zero_of_low_level`: if `l` has a gap and `o` reverses its order, a Laurent
  polynomial that is a multiple of this error has no monomial of low level, by the bound
  `New.Orbital.exists_norm_offOrbitIntegral_le`.

Notions from other files:
* `New.HCParam.HasGap`: `l = 2λ` has distinct entries of the parity of `card n - 1`, and those of
  `λ` with different signs `ε` differ by at least `h`.
* `New.paramAddRho`: The integer vector `λ + ρ`, for ρ the half sum of the roots positive for `l`.
* `New.HCParam.dsCoeff`: The function c_λ on complex matrices given by Flensted-Jensen's integral
  `New.HCParam.flenstedJensen`; on K = U(diag ε) ∩ U(n) it is m_Λ with Λ = λ + ρ − 2ρ_c.
* `New.diagTorus`: For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as
  an element of U(diag ε); `New.diagTorusK x` is diag(x) as an element of `maxCompactU 1`, which is
  U(n).
* `New.Orbital.torusEval`: For a tuple x of unit complex numbers, the algebra homomorphism from
  Laurent polynomials to ℂ sending the monomial of exponent ν to ∏ x_a^{ν_a}.

## Relation to the literature

This is part of the known computation of the discrete series character on the compact Cartan
subgroup by orbital integrals, see `Lib.DiscreteSeries.Character.FormalDegree`.
-/

/-!
## Principal minors of conjugated diagonal matrices

Conventions: `New.weightMinors l g` is the product over `t ∈ ℤ` of the principal minors
`New.principalMinor` of `g` on `{i | t ≤ l i}`, those with `t ≤ 0` divided by `det g`.
-/

section SectorBound

open Matrix Finset Complex ComplexOrder

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n] (u : GL n ℂ) (f : n → ℤ)

/-- The matrix `u* diag(2^f) u`. For unitary `u` it is a positive definite matrix with eigenvalues
`2 ^ (f i)`. -/
@[simp]
noncomputable abbrev twoPowDiagConj : Matrix n n ℂ :=
  (u : Matrix n n ℂ)ᴴ * diagonal (fun k : n ↦ (2 : ℂ) ^ f k) * u

/-- For every invertible `u`, the matrix `u* diag(2^f) u` is positive semidefinite. -/
lemma posSemidef_twoPowDiagConj : (twoPowDiagConj u f).PosSemidef := by
  simp [zpow_nonneg, PosSemidef.conjTranspose_mul_mul_same]

/-- The norms of the principal minors of `u* diag(2^f) u` increase with the exponents `f`. -/
lemma norm_principalMinor_twoPowDiagConj_mono {f g : n → ℤ} (hfg : f ≤ g) (p : n → Prop)
    [DecidablePred p] :
    ‖principalMinor (twoPowDiagConj u f) p‖ ≤ ‖principalMinor (twoPowDiagConj u g) p‖ := by
  have h_diff : (twoPowDiagConj u g - twoPowDiagConj u f).PosSemidef := by
    simp [← sub_mul, ← mul_sub, hfg _, PosSemidef.conjTranspose_mul_mul_same]
  exact norm_det_le_norm_det_of_posSemidef ((posSemidef_twoPowDiagConj u f).submatrix _)
    (h_diff.submatrix _)

/-- For unitary `u`, the determinant of `u* diag(2^f) u` is that of `diag(2^f)`. -/
lemma det_twoPowDiagConj (hu : uᴴ = u.val⁻¹) :
    (twoPowDiagConj u f).det = (twoPowDiagConj 1 f).det := by
  simp [hu, det_conj', -det_mul]

/-- For unitary `u`, the inverse of `u* diag(2^f) u` is `u* diag(2^(-f)) u`. -/
lemma inv_twoPowDiagConj (hu : uᴴ = u.val⁻¹) :
    (twoPowDiagConj u f)⁻¹ = twoPowDiagConj u (-f) :=
  inv_eq_left_inv (by simp [mul_assoc, hu, ← mul_assoc (diagonal _), zpow_ne_zero])

lemma det_twoPowDiagConj_ne_zero : (twoPowDiagConj u f).det ≠ 0 := by
  simp [GeneralLinearGroup.det_ne_zero, prod_eq_zero_iff, zpow_ne_zero]

/-- Let `u` be unitary, let `f a + |m| ≤ f c` whenever `l c < l a`, let `h ≤ |l i - l j|` and
`l j ≤ l i`, and let `t` exceed some value of `l`. The minor of `u* diag(2^f) u` on `{k | t ≤ l k}`
is at least that of `diag(2^f)`, times `|u i j|² 2^m` if this set separates `i` from `j` with
`l i - h < t ≤ l i`. -/
lemma norm_principalMinor_mul_gain_le (h : ℕ) (u : GL n ℂ) (l f : n → ℤ) (i j : n) (m : ℤ) {t : ℤ}
    (hu : uᴴ = u.val⁻¹) (hf : ∀ a c : n, l c < l a → f a + |m| ≤ f c)
    (h_gap : h ≤ |l i - l j|) (hij : l j ≤ l i) (ht : ∃ a : n, l a < t) :
    (‖principalMinor (twoPowDiagConj 1 f) (t ≤ l ·)‖ *
        if t ∈ Ioc (l i - h) (l i) then ‖u i j‖ ^ 2 * 2 ^ m else 1) ≤
      ‖principalMinor (twoPowDiagConj u f) (t ≤ l ·)‖ := by
  -- truncate `f` at its least value `f c` outside the minor; inside it `f ≤ f c - |m|`
  obtain ⟨c, hc⟩ := exists_min_image ({k | l k < t} : Finset n) f (ht.imp (by simp))
  have inside (k : n) : l c < l k → f k + |m| ≤ f c := hf k c
  let g : n → ℤ := f ⊓ fun _ : n ↦ f c
  -- `q` is `{j}` if `l i - h < t ≤ l i` and empty otherwise; `p` is the rest outside the minor
  let q (k : n) : Prop := t ∈ Ioc (l i - h) (l i) ∧ k = j
  let p (k : n) : Prop := l k < t ∧ ¬q k
  have gain : (if t ∈ Ioc (l i - h) (l i) then ‖u i j‖ ^ 2 * 2 ^ m else 1) ≤
      (∏ k : n, if q k then (2 : ℝ) ^ f c else 1) *
        ‖principalMinor (twoPowDiagConj u g)⁻¹ q‖ := by
    grw [inv_twoPowDiagConj u g hu, ← re_le_norm]
    split_ifs with hsep
    · -- the `(j, j)` entry of the inverse is at least its term `‖u i j‖ ^ 2 * 2 ^ (-g i)`,
      -- and `m ≤ f c - g i` because `i` lies inside the minor
      have h_entry : principalMinor (twoPowDiagConj u (-g)) (· = j) =
          ((∑ k : n, ‖u k j‖ ^ 2 * 2 ^ (-g k) : ℝ) : ℂ) := by
        simp [principalMinor, default, toSquareBlockProp, diagonal, ← conj_mul']
        simp only [Matrix.mul_apply]
        simp [mul_right_comm]
      have h_exp : m ≤ f c + -g i := by grind [Pi.inf_apply, inside i]
      simp only [q, hsep, true_and, Fintype.prod_ite_eq', h_entry, ofReal_re]
      grw [← single_le_sum (fun _ _ ↦ by positivity) (mem_univ i), mul_left_comm,
        ← zpow_add₀ two_ne_zero, ← zpow_le_zpow_right₀ one_le_two h_exp]
    · simp only [q, hsep, false_and, ite_false, prod_const_one, one_mul]
      simp [principalMinor]
  -- Jacobi: the minor of the inverse on `q` is the minor on the complement over the determinant.
  -- Fischer: split the complement into `p` and `{k | t ≤ l k}`. Then use `g ≤ f c` and `g ≤ f`.
  have jacobi : ‖principalMinor (twoPowDiagConj u g)⁻¹ q‖ ≤
      ‖principalMinor (twoPowDiagConj u fun _ ↦ f c) p‖ *
        ‖principalMinor (twoPowDiagConj u f) (t ≤ l ·)‖ / ‖(twoPowDiagConj 1 g).det‖ := by
    grw [jacobi_complementary_minor (det_twoPowDiagConj_ne_zero u g), norm_div,
      fischer_inequality (posSemidef_twoPowDiagConj u g) p (t ≤ l ·) (by grind) (by grind),
      norm_principalMinor_twoPowDiagConj_mono u (f := g) (g := fun _ ↦ f c) inf_le_right p,
      norm_principalMinor_twoPowDiagConj_mono u (f := g) (g := f) inf_le_left (t ≤ l ·),
      det_twoPowDiagConj u g hu]
  -- `u` is unitary, so the remaining factors are products of powers of `2`; they cancel index by
  -- index, as `g` is `f` inside the minor and `f c` outside
  have cancel : ‖principalMinor (twoPowDiagConj 1 f) (t ≤ l ·)‖ *
      (∏ k : n, if q k then (2 : ℝ) ^ f c else 1) *
      ‖principalMinor (twoPowDiagConj u fun _ ↦ f c) p‖ / ‖(twoPowDiagConj 1 g).det‖ = 1 :=
    calc _ = ∏ k : n, (if t ≤ l k then (2 : ℝ) ^ f k else 1) * (if q k then 2 ^ f c else 1) *
          (if p k then 2 ^ f c else 1) / 2 ^ g k := by
          simp [g, principalMinor_eq_det, ← diagonal_one, ← smul_eq_mul_diagonal, hu,
            ← diagonal_smul, div_eq_inv_mul, ← mul_assoc, ← prod_inv_distrib, ← prod_mul_distrib,
            sub_ite, apply_ite norm]
      _ = 1 := prod_eq_one (by grind [zpow_ne_zero, Pi.inf_apply])
  grw [gain, jacobi]
  linear_combination ‖principalMinor (twoPowDiagConj u f) (t ≤ l ·)‖ * cancel

/-- Let `u` be unitary, let `f a + |m| ≤ f c` whenever `l c < l a`, and let the natural number `h`
be at most `|l i - l j|`. Then `|m_l(D)| (|u i j|² 2^m) ^ h ≤ |m_l(u* D u)|`, where `D = diag(2^f)`
and `m_l = New.weightMinors l` is the product of principal minors of weight `l`. -/
lemma le_norm_weightMinors_twoPowDiagConj (h : ℕ) (u : GL n ℂ) (l f : n → ℤ) (i j : n) (m : ℤ)
    (hu : uᴴ = u.val⁻¹) (hf : ∀ a c : n, l c < l a → f a + |m| ≤ f c) (h_gap : h ≤ |l i - l j|) :
    ‖weightMinors l (twoPowDiagConj 1 f)‖ * (‖u i j‖ ^ 2 * 2 ^ m) ^ h ≤
      ‖weightMinors l (twoPowDiagConj u f)‖ := by
  -- `weightMinors l` is a power of the determinant times the minors on `{k | t ≤ l k}`. Each minor
  -- of `twoPowDiagConj u f` is at least that of `twoPowDiagConj 1 f`; for `l j ≤ l i`, the `h`
  -- minors with `l i - h < t ≤ l i` contain `i` but not `j`, and gain the factor
  -- `‖u i j‖ ^ 2 * 2 ^ m`.
  -- passing to inverses replaces `l`, `f` by `-l`, `-f` (`weightMinors_neg`)
  wlog hij : l j ≤ l i generalizing l f with h_case
  · have h_neg (v : GL n ℂ) (hv : vᴴ = v.val⁻¹) :
        weightMinors (-l) (twoPowDiagConj v (-f)) = weightMinors l (twoPowDiagConj v f) := by
      rw [weightMinors_neg (det_twoPowDiagConj_ne_zero v _), inv_twoPowDiagConj v _ hv, neg_neg]
    rw [← h_neg u hu, ← h_neg 1 (by simp)]
    exact h_case (-l) (-f) (fun a c hac ↦ by grind [hf c a (neg_lt_neg_iff.1 hac), Pi.neg_apply])
      (by grind [Pi.neg_apply]) (by grind [Pi.neg_apply])
  -- all values of `l` lie in `[l a, b]`
  obtain ⟨a, ha⟩ := exists_min_image univ l ⟨i, mem_univ i⟩
  obtain ⟨b, hb⟩ := Finite.exists_le l
  have card_eq : h = #(Ioc (l a) b ∩ Ioc (l i - h) (l i)) := by grind [Ioc_inter_Ioc, Int.card_Ioc]
  have expand (v : GL n ℂ) (hv : vᴴ = v.val⁻¹) :
      ‖weightMinors l (twoPowDiagConj v f)‖ = ‖(twoPowDiagConj 1 f).det ^ l a‖ *
        ∏ t ∈ Ioc (l a) b, ‖principalMinor (twoPowDiagConj v f) (t ≤ l ·)‖ := by
    simp (disch := simp [det_twoPowDiagConj v f hv, ha, hb, prod_eq_zero_iff, zpow_ne_zero]) only
      [weightMinors_eq_det_zpow_mul_prod _ (l a) b, det_twoPowDiagConj v f hv, norm_mul, norm_prod]
  -- expand both sides; the powers of the determinant agree, so compare the minors for each `t`
  rw [expand u hu, expand 1 (by simp), card_eq, ← prod_const, ← prod_ite_mem, mul_assoc,
    ← prod_mul_distrib]
  gcongr with t ht
  exact norm_principalMinor_mul_gain_le h u l f i j m hu hf h_gap hij ⟨a, (mem_Ioc.1 ht).1⟩

end New

end SectorBound

/-!
## The orbital integral as a Weyl character minus an off-orbit error

The level of an exponent `γ` for `o : n → ℤ` is `o ⬝ᵥ γ`.
-/

section OrbitalOpenOrbit

namespace New.Orbital

open Matrix MeasureTheory Finset Complex DiscreteSeries ComplexOrder Norms.L2Operator Filter
  AddMonoidAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam (n := n) ε} {h : ℕ}

/-- For `l = 2λ` and `J = diag ε`, the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over
the `k` in `U(n)` outside `New.openOrbit ε l` (the open orbit `G B`), for the Haar
measure of mass one, where `m` is `New.weightMinors`. -/
noncomputable def offOrbitIntegral (l : HCParam (n := n) ε) (A : Matrix n n ℂ) : ℂ :=
  ∫ k : USign (1 : n → ℤˣ) in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε l}ᶜ,
    weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k) /
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * A * k)

omit [DecidableEq n] in
/-- For `l = 2λ` with a gap (see `HCParam.HasGap`), the weight
`-l.compactForm.lowestKType = -(λ - ρ)` is dominant for `U(n)` when the coordinates are listed with
`l` increasing: it is antitone along `l`, as `IsKDominant` asks with all signs `1`. -/
lemma isKDominant_neg_compactForm_lowestKType (hg : l.HasGap h) :
    IsKDominant 1 l (-l.compactForm.lowestKType) := by
  simpa [lowestKType_neg hg.signs_one] using hg.signs_one.neg.isKDominant_lowestKType

/-- The orbital integral as an integral over `G = U(diag ε)`: let `l = 2λ` have gap `h` (distinct
entries congruent to `card n - 1` mod 2, with `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`), and let `x`
lie on the torus with `A = J x` accretive (`J = diag ε`). If the integrand
`m_{-(λ-ρ)}(gᴴ J g) / m_{-(λ+ρ)}(gᴴ A g)` is integrable, then `σ ∫_G c_λ(g⁻¹ x g) dg` equals its
integral over `G`. Here `ρ` is the half sum of roots positive for `l`, `m_w = weightMinors w` is the
product of principal minors of weight `w`, `c_λ = l.dsCoeff` is `g ↦ Ξ(a, a⁻¹g)` with `a` the
block-diagonal part of `g` and `Ξ` the normalised integral `flenstedJensen`, and
`σ = m_{-(λ-ρ) - Λ}(J)` with `Λ = l.lowestKType = λ + ρ - 2ρ_c`. -/
lemma sign_mul_orbital_eq_integral_weightMinors_div (hg : l.HasGap h) (x : n → Circle)
    (hA : (signMatrix ε * diagTorus ε x).IsAccretive)
    (h_int : Integrable fun g : USign ε ↦
      weightMinors (-l.compactForm.lowestKType) ((g : Matrix n n ℂ)ᴴ * signMatrix ε * g) /
        weightMinors (-paramAddRho l) ((g : Matrix n n ℂ)ᴴ * (signMatrix ε * diagTorus ε x) * g)) :
    weightMinors (-l.compactForm.lowestKType - l.lowestKType) (signMatrix ε) *
        ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) =
      ∫ g : USign ε,
        weightMinors (-l.compactForm.lowestKType) ((g : Matrix n n ℂ)ᴴ * signMatrix ε * g) /
          weightMinors (-paramAddRho l)
            ((g : Matrix n n ℂ)ᴴ * (signMatrix ε * diagTorus ε x) * g) := by
  -- Expand `dsCoeff` as an integral over `K` and absorb `k` into `g` by invariance.
  let F (y : Matrix n n ℂ) : ℂ :=
    weightMinors (-l.compactForm.lowestKType) (yᴴ * signMatrix ε * y) /
      weightMinors (-paramAddRho l) (yᴴ * (signMatrix ε * diagTorus ε x) * y)
  let w (k : maxCompactU ε) : ℂ :=
    ofReal (‖weightMinors l.lowestKType k‖ ^ 2 / l.lowestKType.kTypeNormSq)
  have expand (g : USign ε) :
      weightMinors (-l.compactForm.lowestKType - l.lowestKType) (signMatrix ε) *
        l.dsCoeff (g⁻¹ * diagTorus ε x * g :) = ∫ k, w k * F (g * k : USign ε) ∂haarK ε := by
    have h_acc : ((signMatrix ε)⁻¹ * (g⁻¹ * diagTorus ε x * g :)).IsAccretive := by
      simpa [mul_assoc, U.inv_coe_eq_mul_conjTranspose_mul, IsHermitianInvolution.det_ne_zero] using
        hA.conjTranspose_mul_mul (k := g) (GeneralLinearGroup.det_ne_zero _)
    -- `dsCoeff` may be computed with any block diagonal `a` (here `J`) making `a⁻¹ * g` accretive
    rw [dsCoeff_eq_flenstedJensen hg (mem_blockDiagAlg_iff_commute.2 rfl) h_acc, flenstedJensen,
      ← integral_div, ← integral_const_mul]
    congr with k
    -- the numerator of `F (g * k)` is constant, as `(g * k)ᴴ J (g * k) = J`
    simp only [w, F, mem_U.1 (g * k).2]
    push_cast
    simp [U.inv_coe_eq_mul_conjTranspose_mul, mul_assoc, signMatrix, field, mul_conj', zpow_sub₀,
      prod_eq_zero_iff,
      GeneralLinearGroup.det_ne_zero]
  calc _ = ∫ g : USign ε, ∫ k, w k * F (g * k : USign ε) ∂haarK ε := by
        simp_rw [← integral_const_mul, expand]
    -- exchange the integrals; right translation by `k` preserves the measure of `G`
    _ = ∫ k, ∫ g : USign ε, w k * F g ∂volume ∂haarK ε :=
        integral_integral_skew_product (T := fun (k : maxCompactU ε) (g : USign ε) ↦ g * k)
          (f := fun z ↦ w z.1 * F z.2) (fun k ↦ map_mul_right_eq_self _ k.1)
          ((integrable_of_compactSpace (f := w)
            (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))).mul_prod h_int)
    -- `w` has integral one
    _ = ∫ g : USign ε, F g := by
        simp [-ofReal_pow, w, integral_complex_ofReal, (kTypeNormSq_pos _).ne',
          integral_const_mul, integral_mul_const, integral_div]

/-- Schur orthogonality for the coefficient `m_Λ = weightMinors Λ` on `U(n)`, where `l` has gap `h`
and `Λ = l.compactForm.lowestKType = λ - ρ` (`l.compactForm` is `l` with all signs `1`; this is not
the `Λ` of `dsCoeff`): for invertible `a` the integral of `m_Λ(u⁻¹ a) m_Λ(u)` is `N m_Λ(a)`, with
`N = ∫ |m_Λ(u)|² du` the number `Λ.kTypeNormSq`. -/
lemma integral_weightMinors_inv_mul_mul_weightMinors (hg : l.HasGap h) (a : Matrix n n ℂ)
    (ha : a.det ≠ 0) :
    ∫ u : maxCompactU (1 : n → ℤˣ),
        weightMinors l.compactForm.lowestKType ((u : Matrix n n ℂ)⁻¹ * a) *
          weightMinors l.compactForm.lowestKType (u : Matrix n n ℂ) ∂haarK 1 =
      l.compactForm.lowestKType.kTypeNormSq * weightMinors l.compactForm.lowestKType a := by
  have dom := isKDominant_neg_compactForm_lowestKType hg
  -- the function `g ↦ m_{-Λ}(a⁻¹ g)` is holomorphic of weight `-Λ`
  have h_hol : IsHolOfWeight 1 l (fun _ : Unit ↦ -l.compactForm.lowestKType)
      (fun g : Unit → USign 1 ↦ ∏ τ, weightMinors (-l.compactForm.lowestKType) (a⁻¹ * g τ)) 1 :=
    isHolOfWeight_weightMinors hg.injective a⁻¹ (fun _ ↦ dom) (by simpa)
  simpa [-ofReal_pow, weightMinors_unitary_inv, kTypeNormSq, weightMinors_neg, ha,
    GeneralLinearGroup.det_ne_zero, Matrix.mul_inv_rev] using
    h_hol.integral_mul_conj_weightMinors hg.injective dom h_hol.continuous

/-- Let `l = 2λ` have gap `h` (distinct entries congruent to `card n - 1` mod 2, with
`|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`), and let `x` be on the torus with `A = J x` accretive
(`J = diag ε`). Then the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over `U(n)` (Haar
measure `haarK 1` of mass one) is `N · χ(x)`, where `χ` is the character of highest weight `λ - ρ`
and `N = ∫ |m_{λ-ρ}(k)|² dk` over `U(n)`. Here `m_w = weightMinors w` is the product over integers
`t` of the principal minor on `{i | t ≤ w i}`, each factor with `t ≤ 0` divided by the
determinant. -/
lemma kTypeNormSq_mul_kTypeChar_eq_integral (hg : l.HasGap h) (x : n → Circle)
    (hA : (signMatrix ε * diagTorus ε x).IsAccretive) :
    l.compactForm.lowestKType.kTypeNormSq * l.compactForm.lowestKType.kTypeChar (diagTorusK x) =
      ∫ k : maxCompactU (1 : n → ℤˣ),
        weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (signMatrix ε * diagTorus ε x) * k)
        ∂haarK 1 := by
  -- Write the minors in `kTypeChar` as Flensted-Jensen integrals `∫ Φ (y, k) dk / N`.
  let K : Subgroup (USign (1 : n → ℤˣ)) := maxCompactU 1
  set Λ : HCParam (1 : n → ℤˣ) := l.compactForm.lowestKType
  set A : Matrix n n ℂ := signMatrix ε * diagTorus ε x
  let Φ (z : K × K) : ℂ :=
    weightMinors Λ (z.1⁻¹ * (signMatrix ε)⁻¹ * z.1 * z.2) * starRingEnd ℂ (weightMinors Λ z.2) /
      weightMinors (-paramAddRho l) ((z.2 : Matrix n n ℂ)ᴴ * (z.1⁻¹ * A * z.1) * z.2)
  have Φ_int : Integrable Φ ((haarK 1).prod (haarK 1)) := integrable_of_compactSpace <| by
    fun_prop (disch := simp (disch := simp [*, GeneralLinearGroup.det_ne_zero]) [A,
      maxCompactU.coe_inv, GeneralLinearGroup.det_ne_zero, IsHermitianInvolution.det_ne_zero])
  have expand (y : K) :
      weightMinors Λ (y⁻¹ * diagTorusK x * y).1 = (∫ k, Φ (y, k) ∂haarK 1) / Λ.kTypeNormSq := by
    -- split `y⁻¹ x y = a * z` with `a = y⁻¹ J⁻¹ y` and `z = y⁻¹ A y` accretive
    let a : Matrix n n ℂ := y⁻¹ * (signMatrix ε)⁻¹ * y
    have split : a⁻¹ * ((y⁻¹ * diagTorusK x * y : K) : Matrix n n ℂ) = y⁻¹ * A * y := by
      simp [a, A, diagTorus, mul_assoc, Matrix.mul_inv_rev, IsHermitianInvolution.det_ne_zero]
    have h_acc : (a⁻¹ * ((y⁻¹ * diagTorusK x * y : K) : Matrix n n ℂ)).IsAccretive := by
      rw [split]
      simp [maxCompactU.coe_inv, hA, GeneralLinearGroup.det_ne_zero]
    rw [← dsCoeff_of_mem_maxCompactU hg.signs_one (Subtype.prop _),
      dsCoeff_eq_flenstedJensen hg.signs_one (by simp) h_acc, split, flenstedJensen]
  -- After the substitution `(y, k) = (v * u, u⁻¹)` the denominator no longer depends on `u`,
  -- and the integral over `u` is a Schur orthogonality relation.
  have inner (v : K) : ∫ u, Φ (v * u, u⁻¹) ∂haarK 1 = Λ.kTypeNormSq *
      (weightMinors (-Λ) ((v : Matrix n n ℂ)ᴴ * signMatrix ε * v) /
        weightMinors (-paramAddRho l) ((v : Matrix n n ℂ)ᴴ * A * v)) := by
    let a : Matrix n n ℂ := (v : Matrix n n ℂ)⁻¹ * (signMatrix ε)⁻¹ * v
    have h_Φ (u : K) : Φ (v * u, u⁻¹) = weightMinors Λ ((u : Matrix n n ℂ)⁻¹ * a) *
        weightMinors Λ u / weightMinors (-paramAddRho l) ((v : Matrix n n ℂ)ᴴ * A * v) := by
      simp [Φ, a, weightMinors_unitary_inv, mul_assoc, ↓← maxCompactU.coe_inv,
        GeneralLinearGroup.det_ne_zero, Matrix.mul_inv_rev]
    simp [h_Φ, Λ, integral_weightMinors_inv_mul_mul_weightMinors hg, integral_div, a, mul_assoc,
      weightMinors_neg, mul_div_assoc (ofReal _), GeneralLinearGroup.det_ne_zero,
      IsHermitianInvolution.det_ne_zero, Matrix.mul_inv_rev, ↓← maxCompactU.coe_inv]
  -- the substitution is a shear followed by a swap, so it preserves the product measure
  have swap :
      ∫ y, ∫ k, Φ (y, k) ∂haarK 1 ∂haarK 1 = ∫ v, ∫ u, Φ (v * u, u⁻¹) ∂haarK 1 ∂haarK 1 :=
    (integral_integral Φ_int).trans (((measurePreserving_mul_prod_inv (haarK 1) (haarK 1)).comp
      Measure.measurePreserving_swap).fubini Φ_int).2.symm
  simp only [HCParam.kTypeChar, ContinuousMap.coe_mk, expand, integral_div, swap, inner]
  -- cancel the squared norm `N` from `N * ((N * ∫ …) / N / N)`
  have hN : (Λ.kTypeNormSq : ℂ) ≠ 0 := by simp [(kTypeNormSq_pos _).ne']
  rw [integral_const_mul, mul_div_cancel_left₀ _ hN, mul_div_cancel₀ _ hN]

/-- For injective `l`, a weight `w` antitone along `l` (`IsKDominant 1 l w`), an invertible `b`
upper triangular for `l`, and invertible `y`, `M`: replacing `y` by `y b` multiplies
`m_w(yᴴ M y)` by `|∏ k, b k k ^ w k| ^ 2`, where `m_w = weightMinors w`. -/
lemma weightMinors_conjTranspose_mul_mul_borel (hl : l.Injective) {w : n → ℤ}
    (hw : IsKDominant 1 l w) (y : GL n ℂ) {b M : Matrix n n ℂ} (hb : IsBorelMatrix l b)
    (hM_det : M.det ≠ 0) :
    weightMinors w (((y : Matrix n n ℂ) * b)ᴴ * M * (y * b)) =
      ‖diagChar w b‖ ^ 2 * weightMinors w ((y : Matrix n n ℂ)ᴴ * M * y) := by
  have hb' : IsBorelMatrix (-l) bᴴ := by simp_all [IsBorelMatrix, BlockTriangular]
  have h_conj : diagChar w bᴴ * diagChar w b = ‖diagChar w b‖ ^ 2 := by
    simp [diagChar, ↓← conj_mul']
  calc _ = diagChar w bᴴ * (weightMinors w ((y : Matrix n n ℂ)ᴴ * M * y) * diagChar w b) := by
        simp [mul_assoc bᴴ, ← mul_assoc _ (y : Matrix n n ℂ), hb, hb', hM_det, hb.2,
          GeneralLinearGroup.det_ne_zero, hw.weightMinors_oppBorel_mul (ε := 1) hl,
          hw.weightMinors_mul_borel (ε := 1) hl]
    _ = _ := by linear_combination weightMinors w ((y : Matrix n n ℂ)ᴴ * M * y) * h_conj

/-- For injective `l` and invertible `b` upper triangular for `l`, the quotient of
`diagChar w b = ∏ k, b k k ^ w k` at the weights `-l.compactForm.lowestKType` and `-paramAddRho l`
(these are `-(λ - ρ)` and `-(λ + ρ)` for a parameter `l = 2λ`) is its value at
`twoRho l ⊤ = 2ρ`, the sum of the roots that are positive for `l`. -/
lemma diagChar_div_diagChar_eq_twoRho (hl : l.Injective) {b : Matrix n n ℂ}
    (hb : IsBorelMatrix l b) :
    diagChar (-l.compactForm.lowestKType) b / diagChar (-paramAddRho l) b =
      diagChar (twoRho l ⊤) b := by
  simp only [diagChar, ← prod_div_distrib, ← zpow_sub₀ (hb.diag_ne_zero hl _)]
  simp [HCParam.lowestKType, twoRho, paramAddRho]

/-- The orbital integral is the part of Weyl's character over the open orbit. For `l = 2λ` of gap
`h` there is `σ` of modulus one such that, at every point `x` of the torus with `J x` accretive
(`J = diag ε`), `σ ∫_G c_λ(g⁻¹ x g) dg` is `N · χ(x)` minus `offOrbitIntegral l (J x)`. Here `c_λ`
is `l.dsCoeff`, `χ` is the character of `U(n)` of highest weight
`l.compactForm.lowestKType = λ - ρ`, and `N = ∫ |weightMinors (λ - ρ) k|² dk` over `U(n)`, with
`weightMinors ν` the product of principal minors of weight `ν`. Also, `offOrbitIntegral l A` is the
integral of `weightMinors_{-(λ-ρ)}(kᴴ J k) / weightMinors_{-(λ+ρ)}(kᴴ A k)` over the `k ∈ U(n)`
outside `openOrbit ε l`. -/
lemma orbital_eq_char_sub_offOrbitIntegral (hg : l.HasGap h) :
    ∃ σ : ℂ, ‖σ‖ = 1 ∧ ∀ x : n → Circle, (signMatrix ε * diagTorus ε x).IsAccretive →
      σ * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) =
        l.compactForm.lowestKType.kTypeNormSq * l.compactForm.lowestKType.kTypeChar (diagTorusK x) -
          offOrbitIntegral l (signMatrix ε * diagTorus ε x) := by
  -- Both sides are compared with integrals of `F y = m_{-Λ}(yᴴ J y) / m_{-μ}(yᴴ A y)`, where
  -- `J = signMatrix ε`, `A = J x`, `Λ = l.compactForm.lowestKType`, `μ = paramAddRho l`: over `G`
  -- it gives `σ` times the orbital integral, over `U(n)` it gives `Λ.kTypeNormSq * Λ.kTypeChar x`,
  -- and by `integral_eq_sub_setIntegral_compl_openOrbit` the two differ by `offOrbitIntegral`.
  refine ⟨weightMinors (-l.compactForm.lowestKType - l.lowestKType) (signMatrix ε),
    by simp [signMatrix, abs_unit_intCast], fun x hx ↦ ?_⟩
  let F (y : Matrix n n ℂ) : ℂ :=
    weightMinors (-l.compactForm.lowestKType) (yᴴ * signMatrix ε * y) /
      weightMinors (-paramAddRho l) (yᴴ * (signMatrix ε * diagTorus ε x) * y)
  -- Triangular `b` acts on both minors by a character; the quotient is that of `μ - Λ = 2ρ`.
  have F_mul (y : GL n ℂ) (b : Matrix n n ℂ) (hb : IsBorelMatrix l b) :
      F (y * b) = ‖diagChar (twoRho l ⊤) b‖ ^ 2 * F y := by
    unfold F
    rw [weightMinors_conjTranspose_mul_mul_borel hg.injective
        (isKDominant_neg_compactForm_lowestKType hg) y hb (IsHermitianInvolution.det_ne_zero _),
      weightMinors_conjTranspose_mul_mul_borel hg.injective hg.isKDominant_neg_paramAddRho y hb
        hx.det_ne_zero, ← diagChar_div_diagChar_eq_twoRho hg.injective hb]
    simp [div_pow, div_mul_div_comm]
  have F_cont : Continuous (F · : GL n ℂ → ℂ) := by
    -- both arguments are invertible, and the denominator is a minor of an accretive matrix
    unfold F
    fun_prop (disch := simp (disch := simp [*, GeneralLinearGroup.det_ne_zero])
      [GeneralLinearGroup.det_ne_zero, IsHermitianInvolution.det_ne_zero])
  obtain ⟨F_int, F_orbit⟩ : Integrable (fun g : USign ε ↦ F g) ∧ ∫ g : USign ε, F g =
      (∫ k : USign (1 : n → ℤˣ), F k) - offOrbitIntegral l (signMatrix ε * diagTorus ε x) :=
    integral_eq_sub_setIntegral_compl_openOrbit (F := fun y : Matrix n n ℂ ↦
        weightMinors (-l.compactForm.lowestKType) (yᴴ * signMatrix ε * y) /
          weightMinors (-paramAddRho l) (yᴴ * (signMatrix ε * diagTorus ε x) * y))
      hg.injective ε (fun y b hb ↦ by
        refine (F_mul y b hb).trans ?_
        rw [Complex.real_smul, Complex.ofReal_pow]) F_cont
  -- For the signs `1` the group `K` is all of `U(n)`, with the same measure.
  have h_meas : MeasurePreserving (maxCompactU (1 : n → ℤˣ)).subtype (haarK 1) volume :=
    MonoidHom.measurePreserving (by fun_prop) (by simp [mem_maxCompactU, Function.Surjective])
      (by simp)
  have K_eq_U : ∫ k : maxCompactU (1 : n → ℤˣ), F k ∂haarK 1 = ∫ k : USign (1 : n → ℤˣ), F k :=
    h_meas.hasLaw.integral_comp (f := fun k : USign (1 : n → ℤˣ) ↦ F k)
      (F_cont.comp continuous_subtype_val).aestronglyMeasurable
  rw [sign_mul_orbital_eq_integral_weightMinors_div hg x hx F_int,
    kTypeNormSq_mul_kTypeChar_eq_integral hg x hx, F_orbit, K_eq_U]

attribute [local fun_prop] AnalyticAt.fun_zpow

/-- The integral `offOrbitIntegral l A` over the unitary matrices outside the open orbit is
complex analytic in the matrix `A` at every accretive `A` (one with `A + Aᴴ` positive definite). -/
lemma analyticAt_offOrbitIntegral {A : Matrix n n ℂ} (hA : A.IsAccretive) :
    AnalyticAt ℂ (offOrbitIntegral l) A := by
  refine (isAnalyticFamily_of_differentiable ?_).analyticAt_integral _
  -- the integrand is continuous in `k` and differentiable in `z`, as `z` near `A` is accretive
  filter_upwards [hA.setOf_mem_nhds] with z (hz : z.IsAccretive) k
  constructor <;> fun_prop (disch := simp [hz, GeneralLinearGroup.det_ne_zero,
    IsHermitianInvolution.det_ne_zero, IsAccretive.det_ne_zero])

/-- Let `P`, `Q` be Laurent polynomials with `P(x) = Q(x) * offOrbitIntegral l (J x)` at the points
`x` of the torus with `J x` accretive, where `J = signMatrix ε`, evaluation at `x` is `torusEval x`,
and `offOrbitIntegral l A` is the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over the
`k ∈ U(n)` outside `openOrbit ε l`, with `l = 2λ`, `ρ` the half sum of roots positive for `l`, and
`m = weightMinors`. Then for real `z > 0` (written `0 < z` in the order of `ℂ`) and every integer
vector `f`, this identity holds at `x = ε * z ^ f`, by analytic continuation from `|z| = 1`. At that
point `J x = diag (z ^ f)`, and `weightMinors γ J` is the monomial of exponent `γ` at `ε`. -/
lemma eq_mul_offOrbitIntegral_of_pos {P Q : ℂ[n → ℤ]}
    (hP : ∀ x : n → Circle, (signMatrix ε * diagTorus ε x).IsAccretive →
      torusEval x P = torusEval x Q * offOrbitIntegral l (signMatrix ε * diagTorus ε x))
    (f : n → ℤ) {z : ℂ} (hz : 0 < z) :
    ∑ γ ∈ P.coeff.support, P.coeff γ * weightMinors γ (signMatrix ε) * z ^ (f ⬝ᵥ γ) =
      (∑ γ ∈ Q.coeff.support, Q.coeff γ * weightMinors γ (signMatrix ε) * z ^ (f ⬝ᵥ γ)) *
        offOrbitIntegral l (diagonal fun i : n ↦ z ^ f i) := by
  -- `T R z` is the value of `R` at `x = ε * z ^ f`, and `D z = signMatrix ε * x`
  let T (R : ℂ[n → ℤ]) (z : ℂ) : ℂ :=
    ∑ γ ∈ R.coeff.support, R.coeff γ * weightMinors γ (signMatrix ε) * z ^ (f ⬝ᵥ γ)
  let D (z : ℂ) : Matrix n n ℂ := diagonal (z ^ f ·)
  have D_acc {z : ℂ} (hz : 0 < z) : (D z).IsAccretive :=
    (PosDef.diagonal fun _ ↦ zpow_pos hz _).isAccretive
  have on_circle (θ : ℝ) (hθ : (D (circleMap 0 1 θ)).IsAccretive) : T P (circleMap 0 1 θ) =
      T Q (circleMap 0 1 θ) * offOrbitIntegral l (D (circleMap 0 1 θ)) := by
    let x : n → Circle := fun i ↦
      ⟨ε i * circleMap 0 1 θ ^ f i, by simp [Submonoid.unitSphere, abs_unit_intCast]⟩
    have hD : signMatrix ε * diagTorus ε x = D (circleMap 0 1 θ) := by
      simp [x, D, signMatrix, diagTorus, ← mul_assoc, ← Int.cast_mul]
    have eval_eq (R : ℂ[n → ℤ]) : torusEval x R = T R (circleMap 0 1 θ) := by
      simp [x, T, torusEval, signMatrix, dotProduct, lift_apply', mul_assoc, mul_zpow,
        prod_mul_distrib, Finsupp.sum, zpow_sum_of_ne_zero, _root_.zpow_mul]
    simpa only [eval_eq, hD] using hP x (by rwa [hD])
  have h_start : 0 < circleMap 0 1 0 := by simp [circleMap]
  have D_cont : ContinuousWithinAt (D ∘ circleMap 0 1) {0}ᶜ 0 := by fun_prop (disch := simp)
  have acc_near : ∀ᶠ θ : ℝ in nhdsWithin 0 {0}ᶜ, (D (circleMap 0 1 θ)).IsAccretive :=
    D_cont.tendsto.eventually (D_acc h_start).setOf_mem_nhds
  -- the circle tends to `1` without meeting it, as its derivative there is not zero
  have near_one : ∃ᶠ z : ℂ in nhdsWithin (circleMap 0 1 0) {circleMap 0 1 0}ᶜ,
      T P z = T Q z * offOrbitIntegral l (D z) :=
    ((hasDerivAt_circleMap 0 1 0).tendsto_nhdsNE (by simp)).frequently
      (acc_near.frequently.mono on_circle)
  have T_an (R : ℂ[n → ℤ]) : AnalyticOnNhd ℂ (T R) (Set.Ioi 0) := fun z (hz : 0 < z) ↦ by
    fun_prop (disch := simp [hz.ne'])
  have D_an {z : ℂ} (hz : 0 < z) : AnalyticAt ℂ D z :=
    ((diagonalLinearMap n ℂ ℂ).toContinuousLinearMap.analyticAt _).comp
      (f := fun z i ↦ z ^ f i) (.pi (by fun_prop (disch := simp [hz.ne'])))
  have rhs_an : AnalyticOnNhd ℂ (fun z ↦ T Q z * offOrbitIntegral l (D z)) (Set.Ioi 0) :=
    fun z hz ↦ (T_an Q z hz).mul ((analyticAt_offOrbitIntegral (D_acc hz)).comp (D_an hz))
  exact (T_an P).eqOn_of_preconnected_of_frequently_eq rhs_an (convex_Ioi _).isPreconnected
    h_start near_one hz

/-- For every parameter `l` and natural number `h` there is `r > 0` such that every unitary matrix
`k` outside the open orbit `openOrbit ε l` has an entry `k i j` between opposite signs
(`ε i ≠ ε j`) with `r |weightMinors (-Λ) (kᴴ J k)| < |k i j| ^ (2 h)`. Here `J = signMatrix ε` and
`Λ = l.compactForm.lowestKType`, so that the minor is the numerator of the integrand of
`offOrbitIntegral`. -/
lemma exists_entry_large_outside_orbit (l : HCParam (n := n) ε) (h : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : USign (1 : n → ℤˣ), (k : Matrix n n ℂ) ∉ openOrbit ε l →
      ∃ i j : n, ε i ≠ ε j ∧
        r * ‖weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k)‖ <
          ‖(k : Matrix n n ℂ) i j‖ ^ (2 * h) := by
  have compact : IsCompact {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε l}ᶜ :=
    ((isOpen_openOrbit ε l).preimage (by fun_prop)).isClosed_compl.isCompact
  -- the strict inequality holds for `(r, k')` near `(0, k)`, so by compactness for small `r > 0`
  refine (compact.eventually_forall_of_forall_eventually fun k hk ↦ ?_).exists_gt (a := 0)
  -- a unitary matrix with no nonzero entry between opposite signs lies in `G`, hence in `G B`
  obtain ⟨i, j, hij, hne⟩ : ∃ i j : n, ε i ≠ ε j ∧ (k : Matrix n n ℂ) i j ≠ 0 := by
    by_contra! h_block
    rw [← mem_blockDiagAlg, mem_blockDiagAlg_iff_commute] at h_block
    have h_unitary : (k : Matrix n n ℂ)ᴴ * k = 1 := by simpa [U] using k.prop
    exact hk ⟨⟨k, by simp [U, h_block.right_comm, h_unitary]⟩, 1,
      by simp [IsBorelMatrix, blockTriangular_one]⟩
  -- at `r = 0` the left side vanishes and the right side does not
  refine (ContinuousAt.eventually_lt ?_ (by fun_prop) (by simp [hne])).mono
    fun _ h_lt ↦ ⟨i, j, hij, h_lt⟩
  fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero, IsHermitianInvolution.det_ne_zero])

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `l = 2λ` have gap `h`: its entries are distinct, of the parity of `card n - 1`, and those
with opposite signs `ε` differ by at least `2 h`. Let `o` strictly reverse the order of `l`. Then
for every integer vector `e`, as `s → ∞`, `offOrbitIntegral l A` is `O(2⁻¹ ^ (s L))` at
`A = diag(2⁻¹ ^ (s o + e))`, where `L = o ⬝ᵥ paramAddRho l + h` and `paramAddRho l = λ + ρ`. Here
`offOrbitIntegral l A` is the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over the
`k ∈ U(n)` outside `New.openOrbit ε l`, with `J = diag ε` and `m = weightMinors`. -/
lemma exists_norm_offOrbitIntegral_le (hg : l.HasGap h) {o : n → ℤ}
    (ho : ∀ i j : n, l j < l i → o i < o j) (e : n → ℤ) :
    ∃ c : ℝ, ∀ᶠ s : ℕ in atTop, ‖offOrbitIntegral l (diagonal fun i : n ↦ 2⁻¹ ^ (s • o + e) i)‖ ≤
      c * 2⁻¹ ^ (s * (o ⬝ᵥ paramAddRho l + h)) := by
  obtain ⟨r, hr, large⟩ := exists_entry_large_outside_orbit l h
  obtain ⟨C, hC⟩ : ∃ C : ℤ, ∀ i : n, 2 * |e i| ≤ C := Finite.exists_le _
  refine ⟨2 ^ (C * h - e ⬝ᵥ paramAddRho l) / r, ?_⟩
  filter_upwards [eventually_gt_atTop C.toNat] with s hs
  set A : Matrix n n ℂ := diagonal fun i : n ↦ 2⁻¹ ^ (s • o + e) i
  set μ : n → ℤ := paramAddRho l with hμ
  -- the measure has mass at most one, so it is enough to bound the integrand at each `k`
  suffices h_point : ∀ k : USign (1 : n → ℤˣ), (k : Matrix n n ℂ) ∉ openOrbit ε l →
      ‖weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k) /
          weightMinors (-μ) ((k : Matrix n n ℂ)ᴴ * A * k)‖ ≤
        2 ^ (C * h - e ⬝ᵥ μ) / r * 2⁻¹ ^ (s * (o ⬝ᵥ μ + h)) from
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) h_point).trans
      (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  intro k hk
  obtain ⟨i, j, hij, entry⟩ := large k hk
  -- the entries of `s o` are at least `s` apart, and `e` changes each gap by at most `C`
  have steps (a c : n) (hac : (-μ) c < (-μ) a) : (-(s • o + e)) a + |s - C| ≤ (-(s • o + e)) c := by
    have o_lt : o c + 1 ≤ o a := ho c a (by simpa [hμ, hg.paramAddRho_lt_iff] using hac)
    have o_step : s * (o c + 1) ≤ s * o a := by gcongr
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Int.nsmul_eq_mul]
    grind
  have apart : (h : ℤ) ≤ |(-μ) i - (-μ) j| := by grind [paramAddRho, hg.gap i j hij, Pi.neg_apply]
  have diag_eq : ‖weightMinors (-μ) (twoPowDiagConj 1 (-(s • o + e)))‖ =
      2 ^ (s * (o ⬝ᵥ μ) + e ⬝ᵥ μ) := by
    simp [dotProduct, zpow_add₀, _root_.zpow_mul, mul_zpow, prod_mul_distrib, zpow_sum_of_ne_zero,
      zpow_ne_zero]
  have denom : 2 ^ (s * (o ⬝ᵥ μ) + e ⬝ᵥ μ) * (‖(k : Matrix n n ℂ) i j‖ ^ 2 * 2 ^ (s - C)) ^ h ≤
      ‖weightMinors (-μ) ((k : Matrix n n ℂ)ᴴ * A * k)‖ := by
    simpa [A, ← diag_eq] using le_norm_weightMinors_twoPowDiagConj h k (-μ) (-(s • o + e))
      i j (s - C) (by simp [U.inv_coe_eq_mul_conjTranspose_mul]) steps apart
  -- `entry` bounds the numerator above and `denom` bounds the denominator below
  refine (norm_div _ _).trans_le (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
  calc ‖weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k)‖
      ≤ ‖(k : Matrix n n ℂ) i j‖ ^ (2 * h) / r := (le_div_iff₀' hr).2 entry.le
    _ = 2 ^ (C * h - e ⬝ᵥ μ) / r * 2⁻¹ ^ (s * (o ⬝ᵥ μ + h)) *
          (2 ^ (s * (o ⬝ᵥ μ) + e ⬝ᵥ μ) * (‖(k : Matrix n n ℂ) i j‖ ^ 2 * 2 ^ (s - C)) ^ h) := by
        simp [field, pow_mul, mul_pow, div_pow, zpow_add₀, zpow_sub₀, _root_.zpow_mul]
    _ ≤ _ := by gcongr

/-- Let `l = 2λ` have gap `h`: its entries are distinct, congruent to `card n - 1` mod 2, and
`|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. Let `P`, `Q` be Laurent polynomials with
`P(x) = Q(x) · offOrbitIntegral l (J x)` at every torus point `x` where `J x` is accretive
(`J = diag ε`); here `offOrbitIntegral l A` is the integral of
`m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over the `k ∈ U(n)` outside `New.openOrbit ε l`, with
`m = weightMinors`. If `o` strictly reverses the order of `l` (`l j < l i` implies `o i < o j`) and
`o ⬝ᵥ γ < o ⬝ᵥ paramAddRho l + o ⬝ᵥ β + h` for every exponent `β` of `Q` (`paramAddRho l = λ + ρ`),
then the coefficient of `x^γ` in `P` is zero. -/
lemma coeff_eq_zero_of_low_level (hg : l.HasGap h) {P Q : ℂ[n → ℤ]}
    (hP : ∀ x : n → Circle, (signMatrix ε * diagTorus ε x).IsAccretive →
      torusEval x P = torusEval x Q * offOrbitIntegral l (signMatrix ε * diagTorus ε x))
    {o : n → ℤ} (ho : ∀ i j : n, l j < l i → o i < o j) (γ : n → ℤ)
    (hQ : ∀ β : n → ℤ, Q.coeff β ≠ 0 → o ⬝ᵥ γ < o ⬝ᵥ paramAddRho l + o ⬝ᵥ β + h) :
    P.coeff γ = 0 := by
  -- Let `β` be an exponent of `P` of least level `o ⬝ᵥ β`, and put `x = ε * t ^ o * 2⁻¹ ^ e`. As
  -- `t → 0` the right side of the continued identity `hP` is of smaller order than
  -- `t ^ (o ⬝ᵥ β)`, so the part of `P` of least level vanishes at `ε * 2⁻¹ ^ e`, for every `e`.
  by_contra hγ
  obtain ⟨β, hβ, β_min⟩ : ∃ β ∈ P.coeff.support, ∀ δ ∈ P.coeff.support, o ⬝ᵥ β ≤ o ⬝ᵥ δ :=
    P.coeff.support.exists_min_image (o ⬝ᵥ ·) ⟨γ, by simpa⟩
  let L : ℤ := o ⬝ᵥ paramAddRho l + h
  -- `S e R m t` is the value of `t ^ (m - o ⬝ᵥ β) * R` at `x = ε * t ^ o * 2⁻¹ ^ e`
  let S (e : n → ℤ) (R : ℂ[n → ℤ]) (m : ℤ) (t : ℂ) : ℂ := ∑ γ ∈ R.coeff.support,
    R.coeff γ * weightMinors γ (signMatrix ε) * t ^ (o ⬝ᵥ γ - (o ⬝ᵥ β - m)) * 2⁻¹ ^ (e ⬝ᵥ γ)
  have lowest_zero (e : n → ℤ) : S e P 0 0 = 0 := by
    obtain ⟨c, decay⟩ := exists_norm_offOrbitIntegral_le hg ho e
    -- at `t = 2⁻¹ ^ s` the bound `O(t ^ L)` for `offOrbitIntegral` makes up for the shift by `L`
    have le_small : ∀ᶠ s : ℕ in atTop,
        ‖S e P 0 ((1 / 2) ^ s : ℝ)‖ ≤ ‖S e Q L ((1 / 2) ^ s : ℝ)‖ * c := by
      filter_upwards [decay] with s hs
      have S_eq (R : ℂ[n → ℤ]) (m : ℤ) : S e R m (2⁻¹ ^ s) = 2⁻¹ ^ (s * (m - o ⬝ᵥ β)) *
          ∑ γ ∈ R.coeff.support,
            R.coeff γ * weightMinors γ (signMatrix ε) * 2⁻¹ ^ ((s • o + e) ⬝ᵥ γ) := by
        -- the powers of `2⁻¹ ^ s` add up
        simp [S, mul_sum, smul_dotProduct, -nsmul_eq_mul, Int.nsmul_eq_mul, zpow_sub₀,
          _root_.zpow_mul, zpow_add₀]
        grind
      have eq_mul : S e P 0 (2⁻¹ ^ s) = S e Q L (2⁻¹ ^ s) / 2⁻¹ ^ (s * L) *
          offOrbitIntegral l (diagonal (2⁻¹ ^ (s • o + e) ·)) := by
        rw [S_eq, S_eq, eq_mul_offOrbitIntegral_of_pos hP _ (by simp)]
        simp [field, _root_.zpow_mul, zpow_sub₀]
      push_cast
      grw [one_div, eq_mul, norm_mul, hs]
      simp [L, field]
    -- `o ⬝ᵥ β` is the least level in `P`, and by `hQ` the levels in `Q` exceed `o ⬝ᵥ β - L`: both
    -- sums are polynomials in `t`, so the inequality passes to `t = 0`, where that of `Q` vanishes
    have closed : IsClosed {t : ℝ | ‖S e P 0 t‖ ≤ ‖S e Q L t‖ * c} := by
      refine isClosed_le ?_ ?_ <;> fun_prop (disch := grind)
    have Q_zero : S e Q L 0 = 0 := sum_eq_zero (by grind [_root_.zero_zpow_eq])
    simpa [Q_zero] using closed.mem_of_tendsto summable_geometric_two.tendsto_atTop_zero le_small
  -- the characters `e ↦ 2⁻¹ ^ (e ⬝ᵥ γ)` are distinct, hence independent, so `P.coeff β = 0`
  let χ (γ : n → ℤ) : Multiplicative (n → ℤ) →* ℂ :=
    { toFun e := 2⁻¹ ^ (e.toAdd ⬝ᵥ γ), map_one' := by simp, map_mul' := by simp [zpow_add₀] }
  have χ_inj : χ.Injective := fun a b hab ↦ funext fun i ↦ by
    simpa [χ] using congr_arg (fun φ ↦ ‖φ (.ofAdd (Pi.single i 1))‖) hab
  -- the surviving terms at `t = 0` are those of level `o ⬝ᵥ β`
  have sum_zero : ∑ γ ∈ P.coeff.support,
      (P.coeff γ * weightMinors γ (signMatrix ε) * 0 ^ (o ⬝ᵥ γ - o ⬝ᵥ β)) • ⇑(χ γ) = 0 :=
    funext fun e ↦ by simpa [S, χ] using lowest_zero e.toAdd
  have coeff_zero : P.coeff β * weightMinors β (signMatrix ε) = 0 := by
    simpa using linearIndependent_iff'.1 ((linearIndependent_monoidHom _ ℂ).comp χ χ_inj) _ _
      sum_zero β hβ
  simp [Finsupp.mem_support_iff.1 hβ, signMatrix, prod_eq_zero_iff, zpow_ne_zero] at coeff_zero

end New.Orbital

end OrbitalOpenOrbit

end GrhPort0

-- Lib.DiscreteSeries.Character.FormalDegree
section GrhPort1

/-!
# Harish-Chandra's formula for formal degrees and stable orbital integrals

`New.Orbital.formalDegree_eq_weylDimensionPoly` is Harish-Chandra's formula for the formal degree of
a discrete series of `G = U(diag ε)`, and `New.Orbital.neg_one_pow_mul_sum_integral_dsKernel` gives
the stable sum of the orbital integrals of `New.HCParam.dsKernel` over the compact torus, both for a
parameter `l = 2λ` of gap `500 n³ + 10 n⁵`; `New.Orbital.harish_chandra_degree_and_orbital` states
the two together. By `New.Orbital.exists_laurent_orbital_integral` the orbital integral times a
product of roots is a Laurent polynomial; it is identified by comparing monomials of low level
(`New.Orbital.orbital_eq_char_sub_offOrbitIntegral`, `New.Orbital.coeff_eq_zero_of_low_level`).
The formal degree, with its constant, is read off from one coefficient in this comparison. The
orbital integrals converge absolutely by `New.Orbital.integrable_dsCoeff_conj`.

Conventions: `New.HCParam.rootProd l r` is the product of `x_a - x_b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`, and `New.HCParam.lowerCount l r a` counts these `b`;
`New.Orbital.alternant ε κ` is the alternant over the permutations that preserve the signs `ε`;
`New.Orbital.torusEval x` evaluates a Laurent polynomial at a point `x` of the torus.

Notions from other files:
* `New.Orbital.oppositePairs`: The finite set of pairs of indices (a,b) with ε_a = +1 and ε_b = −1.
* `New.weylDimensionPoly`: The product of `λ i - λ j` over the pairs with `λ j < λ i`, divided by
  `∏_{i < card n} i!`, for `l = 2λ`.
* `New.HCParam.formalDegree`: For signs ε and l=2λ, the reciprocal of the integral over U(diag ε) of
  the squared modulus of the matrix coefficient `l.dsCoeff`, for the compact dual measure.
* `New.HCParam.kTypeChar`: `l.compactForm.lowestKType.kTypeChar` is the character of U(n) of
  highest weight λ − ρ.
* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: l=2λ has distinct entries ≡ n−1 mod 2, and
  |λ_i−λ_j| ≥ h whenever ε_i ≠ ε_j; `HasLargeGap A` is the gap h = 500n³+A.

## Relation to the literature

Known result: Discrete series character on the compact Cartan via orbital integrals, and formal
degree. This is done only for U(p,q), for parameters of gap 500n³+10n⁵ and for the explicit
coefficient of the lowest K-type. It gives the formal degree, and the stable sum of elliptic orbital
integrals as a multiple of the conjugate of Weyl's character of the compact form, both exact in the
compact dual measure. Source:
Harish-Chandra, Discrete series for semisimple Lie groups II: explicit determination of the
characters, Acta Math. 116 (1966), Thm 16 (with part I, Acta Math. 113 (1965), Thm 3); Knapp,
Representation Theory of Semisimple Groups (1986), Thm 12.7.
-/

namespace New.Orbital

open Finset AddMonoidAlgebra Equiv Fintype Matrix HCParam

variable {n : Type _} [Fintype n] [DecidableEq n]

/-- Rearrangement with a gain: if `o` strictly reverses the order of `b`, then permuting `b` by `w`
raises `o ⬝ᵥ b` by at least `|b i - b (w i)|`, for every `i`. -/
theorem dotProduct_add_gain_le_comp_perm (o b : n → ℤ) (ho : ∀ i j : n, b j < b i → o i < o j)
    (w : Perm n) (i : n) : o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ b ∘ w := by
  -- Moving `o i` by `± 1` keeps `o` antivarying with `b`, so the rearrangement inequality applies
  -- to the moved vector; the extra terms give `± (b i - b (w i))`.
  have rearr (c : ℤ) (hc : c = 1 ∨ c = -1) :
      (o + Pi.single i c) ⬝ᵥ b ≤ (o + Pi.single i c) ⬝ᵥ b ∘ w :=
    Antivary.sum_mul_le_sum_mul_comp_perm fun x y hxy ↦ by grind [ho y x hxy, Pi.add_apply]
  have up : o ⬝ᵥ b + b i ≤ o ⬝ᵥ b ∘ w + b (w i) := by simpa using rearr 1 (.inl rfl)
  have down : o ⬝ᵥ b + -b i ≤ o ⬝ᵥ b ∘ w + -b (w i) := by simpa using rearr (-1) (.inr rfl)
  grind

/-- Antisymmetrising the alternant over the Weyl group of `K` (the permutations that fix the signs
`ε`) gives the alternant over all permutations, as many times as that group has elements. -/
lemma sum_sign_mul_eval_alternant (ε : n → ℤˣ) (κ : n → ℤ) (x : n → Circle) :
    ∑ τ : Perm n, τ.sign * torusEval (x ∘ τ) (alternant ε κ) =
      #{σ : Perm n | ε ∘ σ = ε} * torusEval x (alternant 1 κ) := by
  -- Each `w` contributes `w.sign` times the determinant of `(x a ^ κ (w b))`, which is the
  -- determinant of `(x a ^ κ b)`.
  have det_eq (w : Perm n) :
      ∑ τ : Perm n, (w.sign : ℂ) * (τ.sign * ∏ a, (x (τ a) : ℂ) ^ κ (w a)) =
        torusEval x (alternant 1 κ) := by
    simpa [alternant, torusEval, det_apply', mul_sum, Function.swap] using
      (det_permute' w⁻¹ (of fun a b : n ↦ (x a : ℂ) ^ κ (w b))).symm.trans (det_transpose _).symm
  calc ∑ τ : Perm n, τ.sign * torusEval (x ∘ τ) (alternant ε κ)
      = ∑ w ∈ {w : Perm n | ε ∘ w = ε},
          ∑ τ : Perm n, (w.sign : ℂ) * (τ.sign * ∏ a, (x (τ a) : ℂ) ^ κ (w a)) := by
        rw [sum_comm]
        simp [alternant, torusEval, mul_sum, ← sum_filter, mul_left_comm]
    _ = _ := by simp [det_eq]

/-- Here the level of an exponent is its dot product with `o = (-l).compactForm.lowerCount Eq`, the
vector that counts the larger entries of `l`. `l.rootProd r` is the Laurent polynomial ∏ (x_a − x_b)
over the pairs with `r (ε a) (ε b)` and `l b < l a`, and `(-l).lowerCount r a` counts the `b` with
`r (ε a) (ε b)` and `l a < l b`; `compactForm` is `l` with all signs set to 1, so there the
condition is `r 1 1`. For `N = 4 n²` and an exponent `γ` of
`l.compactForm.rootProd r * l.rootProd Ne ^ N`, the level of `(-l).compactForm.lowerCount r + N •
(-l).lowerCount Ne` is less than that of `γ` plus `500 n³ + 10 n⁵`. -/
lemma lowerCount_dotProduct_lt_of_coeff_ne_zero [Nonempty n] {ε : n → ℤˣ} (l : HCParam ε)
    (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] {γ : n → ℤ}
    (hγ : (l.compactForm.rootProd r * l.rootProd Ne ^ (4 * card n ^ 2)).coeff γ ≠ 0) :
    (-l).compactForm.lowerCount Eq ⬝ᵥ
        ((-l).compactForm.lowerCount r + (4 * card n ^ 2) • (-l).lowerCount Ne) <
      (-l).compactForm.lowerCount Eq ⬝ᵥ γ + (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by
  set N : ℕ := 4 * card n ^ 2 with hN
  set o : n → ℤ := (-l).compactForm.lowerCount Eq
  -- The product is a polynomial, so its exponent `γ` is nonnegative.
  have h_mem : (Multiplicative.ofAdd (l.compactForm.lowerCount r + N • l.lowerCount Ne),
      l.compactForm.rootProd r * l.rootProd Ne ^ N) ∈ leadingMonomials l := by
    rw [ofAdd_add, ofAdd_nsmul, ← Prod.mk_mul_mk, ← Prod.pow_mk]
    exact mul_mem (rootProd_mem_leadingMonomials l.compactForm r l fun _ _ h_lt ↦ h_lt)
      (pow_mem (rootProd_mem_leadingMonomials l Ne l fun _ _ h_lt ↦ h_lt) N)
  have γ_nonneg : 0 ≤ γ := (((mem_leadingMonomials_iff l).1 h_mem).2 γ hγ).left
  have h_right : 0 ≤ o ⬝ᵥ γ := dotProduct_nonneg_of_nonneg (lowerCount_nonneg _ Eq) γ_nonneg
  -- On the left every count is at most `n`, so the level is at most `n³ (1 + N)`.
  set c : ℤ := (card n : ℤ)
  have c_pos : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have h_entry (a : n) :
      o a * ((-l).compactForm.lowerCount r a + N * (-l).lowerCount Ne a) ≤ c * (c + N * c) := by
    have compact_nonneg : 0 ≤ (-l).compactForm.lowerCount r a := lowerCount_nonneg _ r a
    have noncompact_nonneg : 0 ≤ (-l).lowerCount Ne a := lowerCount_nonneg _ Ne a
    gcongr <;> apply lowerCount_le_card
  calc o ⬝ᵥ ((-l).compactForm.lowerCount r + N • (-l).lowerCount Ne)
      ≤ ∑ _a : n, c * (c + N * c) := sum_le_sum fun a _ ↦ by simpa using h_entry a
    _ = c ^ 3 + 4 * c ^ 5 := by simp [c, hN]; ring
    _ < o ⬝ᵥ γ + (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by
      push_cast
      linarith [pow_pos c_pos 3, pow_pos c_pos 5]

/-- Let `o` strictly reverse and `b` strictly keep the order of the injective parameter `l`. Let
`P = D ^ k · t` with `D = (-l).rootProd Ne`, where `t` is a formal series with `t a = 1` and each
exponent of `t` occurs in `alternant ε μ` for some `μ` with `μ - a` in the positive root cone of `l`
(`IsConeSeriesMultiple`). Let `δ = (-l).lowerCount Ne` be the exponent of the highest-level term of
`D` and suppose `a + k • δ = b`; then `P` has coefficient `1` at `b`, and for every exponent `γ` of
`P` some permutation `w` with `ε ∘ w = ε` gives `o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ b`. -/
lemma coeff_top_of_isConeSeriesMultiple {ε : n → ℤˣ} {l : HCParam ε} {o a b : n → ℤ} {k : ℕ}
    {P : ℂ[n → ℤ]} (hl : l.Injective) (ho : ∀ i j : n, l j < l i → o i < o j)
    (hb : ∀ i j : n, l j < l i → b j < b i) (hP : IsConeSeriesMultiple l a ((-l).rootProd Ne ^ k) P)
    (hab : a + k • (-l).lowerCount Ne = b) :
    P.coeff b = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ b := by
  obtain ⟨t, coeff_P, t_a, ht⟩ := hP
  set D : ℂ[n → ℤ] := (-l).rootProd Ne
  set δ : n → ℤ := (-l).lowerCount Ne
  simp_rw [coeff_P]
  have h_mem : (Multiplicative.ofAdd (k • δ), D ^ k) ∈ leadingMonomials o :=
    pow_mem (rootProd_mem_leadingMonomials (-l) Ne o fun i j h_lt ↦ ho j i (by simpa using h_lt)) k
  obtain ⟨coeff_top, level_lt⟩ := (mem_leadingMonomials_iff o).1 h_mem
  -- A non-zero term has `(-β + γ) ∘ w ∈ a + l.rootCone`, and `β ∘ w` is again an exponent of
  -- `D ^ k`.
  have exists_perm_level_le (γ β : n → ℤ) (hc : (D ^ k).coeff β * t (-β + γ) ≠ 0) :
      ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w + (if β ∘ w = k • δ then 0 else 1) ≤ o ⬝ᵥ b := by
    obtain ⟨μ, μ_alt, μ_cone⟩ := ht (-β + γ) (right_ne_zero_of_mul hc)
    obtain ⟨w, hw, rfl⟩ : ∃ w : Perm n, ε = ε ∘ w ∧ μ = (-β + γ) ∘ w := by
      -- The alternant of `μ` has a term at `-β + γ`; invert its permutation.
      rw [alternant_apply] at μ_alt
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero μ_alt
      obtain ⟨v_fixes, v_eq⟩ : ε ∘ v = ε ∧ μ ∘ v = -β + γ := by simp_all
      exact ⟨v.symm, (v.eq_comp_symm _ _).2 v_fixes, (v.eq_comp_symm _ _).2 v_eq⟩
    have cone_le : o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ β ∘ w + o ⬝ᵥ a := by
      simpa [Pi.add_comp, Pi.neg_comp] using μ_cone o ho
    have invariant : (D ^ k).coeff (β ∘ w) = 1 * (D ^ k).coeff β := by
      refine (torusEval_comp_eq_mul_iff w).mp ?_ β
      simp [D, torusEval_rootProd_noncompact_comp (l := -l) (neg_injective.comp hl) hw.symm]
    have top_or_lt : β ∘ w = k • δ ∨ o ⬝ᵥ β ∘ w < o ⬝ᵥ k • δ :=
      (level_lt _ (by simpa [invariant] using left_ne_zero_of_mul hc)).2
    -- Add `cone_le` to the level bound for `β ∘ w`, which is strict unless `β ∘ w = k • δ`.
    exact ⟨w, hw.symm, by grind [dotProduct_add]⟩
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · -- At `γ = b` only `β = k • δ` contributes: `o ⬝ᵥ b ∘ w ≤ o ⬝ᵥ b` forces `w = 1`.
    have only_top (β : n → ℤ) (hβ : β ≠ k • δ) : (D ^ k).coeff β * t (-β + b) = 0 := by
      by_contra hc
      obtain ⟨w, -, le⟩ := exists_perm_level_le b β hc
      -- As `l` is injective, `b` has exactly the order of `l`.
      have lt_iff (i j : n) : b j < b i ↔ l j < l i := by
        have : l i < l j → b i < b j := hb j i
        grind [hl.eq_iff (a := i) (b := j)]
      have b_inj : b.Injective := fun i j h_eq ↦ hl (by grind [lt_iff i j, lt_iff j i])
      have o_anti (i j : n) (h_lt : b j < b i) : o i < o j := ho i j ((lt_iff i j).1 h_lt)
      obtain rfl : w = 1 := Perm.ext fun i ↦ b_inj <| by
        grind [dotProduct_add_gain_le_comp_perm o b o_anti w i, Perm.one_apply]
      rw [Perm.coe_one, Function.comp_id, Function.comp_id, ite_eq_right hβ] at le
      lia
    calc ((D ^ k).coeff.sum fun β d ↦ d * t (-β + b))
        = (D ^ k).coeff (k • δ) * t (-(k • δ) + b) :=
          sum_eq_single (k • δ) (fun β _ hβ ↦ only_top β hβ) (by simp +contextual)
      _ = 1 := by rw [coeff_top, one_mul, ← hab, add_comm a, neg_add_cancel_left, t_a]
  · obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hγ
    exact (exists_perm_level_le γ β hβ).imp fun w hw ↦ by grind

/-- The product of the compact roots that are positive for `l` times that of the noncompact ones is
the product of all positive roots, which is the Weyl denominator of the compact form. -/
lemma prod_compact_mul_prod_noncompact {ε : n → ℤˣ} (l : HCParam ε) :
    l.rootProd Eq * l.rootProd Ne = l.compactForm.rootProd Eq := by
  simp only [rootProd, prod_filter, ← prod_mul_distrib, Pi.one_apply]
  -- Each pair is either compact or noncompact.
  congr! 2 with a - b
  grind

/-- If `l` has a gap (so that its entries are distinct), then reversing the order of `l` multiplies
the product of the noncompact positive roots by `-1` to the power `#(oppositePairs ε)`, which is
their number. -/
lemma prod_noncompact_neg {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h) :
    (-l).rootProd Ne = ((-1) ^ #(oppositePairs ε) : ℂ) • l.rootProd Ne := by
  refine eq_of_torusEval_eq fun x ↦ ?_
  have sign_eq : (∏ p ∈ oppositePairs ε, if (-l) p.2 < (-l) p.1 then (1 : ℂ) else -1) =
      (-1) ^ #(oppositePairs ε) * ∏ p ∈ oppositePairs ε, if l p.2 < l p.1 then (1 : ℂ) else -1 := by
    rw [← prod_neg]
    exact prod_congr rfl fun p hp ↦ by
      grind [oppositePairs, Pi.neg_apply, hgap.injective.eq_iff (a := p.1) (b := p.2)]
  rw [map_smul, smul_eq_mul, torusEval_rootProd_noncompact hgap.neg.injective,
    torusEval_rootProd_noncompact hgap.injective, sign_eq, mul_assoc]

omit [DecidableEq n] in
/-- The exponent `lowestKType + lowerCount Eq` in Weyl's formula for the lowest `K`-type, for any
signs `ε'` (`toHCParam ε' l` is `l` regarded for these signs), is
`paramAddRho l + (toHCParam 1 (-l)).lowerCount Eq`, a vector independent of the signs
(`paramAddRho l` is `λ + ρ`), minus the count of the negative noncompact roots. -/
lemma lowestKType_add_lowerCount_eq (ε' : n → ℤˣ) (l : n → ℤ) :
    (toHCParam ε' l).lowestKType + (toHCParam ε' l).lowerCount Eq =
      paramAddRho l + (toHCParam 1 (-l)).lowerCount Eq - (-toHCParam ε' l).lowerCount Ne := by
  funext a
  have split : #{b : n | l a < l b} =
      #{b : n | ε' a = ε' b ∧ l a < l b} + #{b : n | ε' a ≠ ε' b ∧ l a < l b} := by
    simpa only [filter_filter, and_comm] using
      (card_filter_add_card_filter_not (s := {b : n | l a < l b}) (fun b ↦ ε' a = ε' b)).symm
  simp only [Pi.add_apply, Pi.sub_apply, lowestKType, twoRho, lowerCount, Pi.one_apply, true_and,
    Pi.neg_apply, neg_lt_neg_iff, split]
  grind

omit [DecidableEq n] in
/-- Let `l` have gap `500 n³ + 10 n⁵`, let `2 κ = l + n - 1` and let `N = 4 n²`. Then
`κ + N • (-l).lowerCount Ne` keeps the order of `l`. -/
lemma add_smul_lowerCount_lt [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε} {κ : n → ℤ}
    (hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ))
    (two_κ : ∀ a : n, l a + card n - 1 = 2 * κ a) (i j : n) (lt : l j < l i) :
    (κ + (4 * card n ^ 2) • (-l).lowerCount Ne) j <
      (κ + (4 * card n ^ 2) • (-l).lowerCount Ne) i := by
  have gap (i j : n) (ne : ε i ≠ ε j) :
      2 * (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) ≤ |l i - l j| := hgap.gap i j ne
  set N : ℕ := 4 * card n ^ 2
  simp only [lowerCount, Pi.add_apply, Pi.neg_apply, neg_lt_neg_iff, nsmul_eq_mul,
    Pi.mul_apply, Pi.natCast_apply]
  -- Either `κ` drops by more than `N n`, which bounds the change of the second term, or by the gap
  -- all indices from `j` to `i` have the same sign, so the count at `j` is at most that at `i`.
  by_cases h_drop : N * card n < κ i - κ j
  · grw [card_le_univ]
    lia
  · have same_sign (a : n) (ha : l j ≤ l a) (ha' : l a ≤ l i) : ε a = ε i := by
      grind [gap a i, gap a j, two_κ i, two_κ j]
    refine add_lt_add_of_lt_of_le (by grind [two_κ i, two_κ j]) ?_
    gcongr 3
    grind

/-- Let `o` strictly reverse the order of `κ`, let entries of `κ` at indices of different sign `ε`
be at least `h` apart, and let `m < o ⬝ᵥ κ + o ⬝ᵥ β + h` for every exponent `β` of `Q`. Then the
products of `Q` with the alternants of `κ` over all permutations and over those that fix the signs
`ε` have the same coefficients up to level `m`. -/
lemma coeff_mul_alternant_of_level_le {ε : n → ℤˣ} {o κ : n → ℤ} {h m : ℤ} {Q : ℂ[n → ℤ]}
    (ho : ∀ i j : n, κ j < κ i → o i < o j) (gap : ∀ i j : n, ε i ≠ ε j → h ≤ |κ i - κ j|)
    (level : ∀ β : n → ℤ, Q.coeff β ≠ 0 → m < o ⬝ᵥ κ + o ⬝ᵥ β + h) (γ : n → ℤ) (hγ : o ⬝ᵥ γ ≤ m) :
    (Q * alternant 1 κ).coeff γ = (Q * alternant ε κ).coeff γ := by
  -- A permutation `v` that moves a sign raises the level of `κ` by at least `h`, which `level`
  -- excludes.
  have fixes (β : n → ℤ) (hβ : Q.coeff β ≠ 0) (v : Perm n) (hv : κ ∘ v = -β + γ) :
      ε ∘ v = ε := by
    funext i
    by_contra ne
    have gain : o ⬝ᵥ κ + |κ i - κ (v i)| ≤ o ⬝ᵥ κ ∘ v :=
      dotProduct_add_gain_le_comp_perm o κ ho v i
    rw [hv, dotProduct_add, dotProduct_neg] at gain
    linarith [level β hβ, gap i (v i) (Ne.symm ne)]
  simp only [coeff_mul_apply_left, alternant_apply, Finsupp.sum]
  refine sum_congr rfl fun β hβ ↦ congrArg _ (sum_congr rfl fun v _ ↦ if_congr ?_ rfl rfl)
  simpa using fixes β (Finsupp.mem_support_iff.1 hβ) v

lemma coeff_alternant_self (ε : n → ℤˣ) {κ : n → ℤ} (hκ : κ.Injective) :
    (alternant ε κ).coeff κ = 1 := by
  rw [alternant_apply, Fintype.sum_eq_single 1 fun w hw ↦
    ite_eq_right fun ⟨_, h_eq⟩ ↦ hw (Perm.ext fun a ↦ hκ (congrFun h_eq a))]
  simp

/-- Let `P` and `Q` be antisymmetric under the Weyl group of `K`, and let each of their exponents
have a Weyl conjugate of level at most `m`. If `P` and `c • Q` agree up to level `m`, they are
equal. -/
lemma eq_smul_of_coeff_eq_of_level_le {ε : n → ℤˣ} {o : n → ℤ} {m : ℤ} {c : ℂ} {P Q : ℂ[n → ℤ]}
    (P_anti : IsWeylAntisymm ε P.coeff) (Q_anti : IsWeylAntisymm ε Q.coeff)
    (P_low : ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m)
    (Q_low : ∀ γ : n → ℤ, Q.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m)
    (h_low : ∀ γ : n → ℤ, o ⬝ᵥ γ ≤ m → P.coeff γ = c * Q.coeff γ) : P = c • Q := by
  ext γ
  by_contra ne
  obtain ⟨w, hw, low_w⟩ : ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m :=
    if P_γ : P.coeff γ = 0 then Q_low γ fun Q_γ ↦ ne (by simp [P_γ, Q_γ]) else P_low γ P_γ
  have conj_eq : w.sign * P.coeff γ = c * (w.sign * Q.coeff γ) := by
    rw [← P_anti w hw γ, ← Q_anti w hw γ, h_low _ low_w]
  exact ne (by simpa [mul_left_comm c] using conj_eq)

omit [DecidableEq n] in
/-- The number of entries of `l` above `l i` strictly reverses the order of `l`. -/
lemma lowerCount_neg_compactForm_lt {ε : n → ℤˣ} (l : HCParam ε) {i j : n} (h_lt : l j < l i) :
    (-l).compactForm.lowerCount Eq i < (-l).compactForm.lowerCount Eq j := by
  have h_ssubset : ({a : n | l i < l a} : Finset n) ⊂ ({a : n | l j < l a} : Finset n) :=
    (ssubset_iff_of_subset (by grind)).2 ⟨i, by simpa using h_lt, by simp⟩
  simpa [lowerCount] using card_lt_card h_ssubset

/-- The exponent `κ` of the numerator in Weyl's character formula for the compact form of `l`. It
is `paramAddRho l` plus the vector that counts, at `i`, the entries of `l` above `l i`. -/
def numeratorExponent {ε : n → ℤˣ} (l : HCParam ε) : n → ℤ :=
  paramAddRho l + (-l).compactForm.lowerCount Eq

omit [DecidableEq n] in
/-- The exponent of Weyl's numerator is `(l + n - 1) / 2`. -/
lemma two_mul_numeratorExponent {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h) (a : n) :
    l a + card n - 1 = 2 * numeratorExponent l a := by
  have count : (#{b : n | l b < l a} : ℤ) + #{b : n | l a < l b} + 1 = card n :=
    mod_cast card_lt_add_card_gt_add_one hgap.injective a
  have h_two := two_mul_paramAddRho hgap a
  simp [numeratorExponent, lowerCount, twoRho] at h_two ⊢
  lia

/-- Weyl's character formula for the compact form of `l`: the Weyl denominator times the character
of the lowest `K`-type is the full alternant of `numeratorExponent l`. -/
lemma torusEval_rootProd_mul_kTypeChar {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h)
    (x : n → Circle) :
    torusEval x (l.compactForm.rootProd Eq) * l.compactForm.lowestKType.kTypeChar (diagTorusK x) =
      torusEval x (alternant 1 (numeratorExponent l)) := by
  -- The compact form has no noncompact roots.
  have exponent : l.compactForm.lowestKType + l.compactForm.lowerCount Eq = numeratorExponent l :=
    (lowestKType_add_lowerCount_eq 1 l).trans (by simp [numeratorExponent, lowerCount, funext_iff])
  simpa only [exponent] using
    (weyl_character_kTypeChar hgap.signs_one.injective hgap.signs_one.isKDominant_lowestKType).2 x

/-- The bound of `lowerCount_dotProduct_lt_of_coeff_ne_zero` for the product `(-l).rootProd Ne` of
the negative noncompact roots in place of `l.rootProd Ne`, with both sides shifted by the level of
`a`. -/
lemma level_add_lt_of_coeff_ne_zero [Nonempty n] {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε}
    (hgap : l.HasGap h) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (a : n → ℤ) {γ : n → ℤ}
    (hγ : (l.compactForm.rootProd r * (-l).rootProd Ne ^ (4 * card n ^ 2)).coeff γ ≠ 0) :
    (-l).compactForm.lowerCount Eq ⬝ᵥ
        (a + (-l).compactForm.lowerCount r + (4 * card n ^ 2) • (-l).lowerCount Ne) <
      (-l).compactForm.lowerCount Eq ⬝ᵥ a + (-l).compactForm.lowerCount Eq ⬝ᵥ γ +
        (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by
  rw [add_assoc, dotProduct_add, add_assoc, add_lt_add_iff_left]
  exact lowerCount_dotProduct_lt_of_coeff_ne_zero l r
    (by simpa [prod_noncompact_neg hgap, smul_pow] using hγ)

/-- Let `l` have gap `500 n³ + 10 n⁵`, let `D = (-l).rootProd Ne`, `N = 4 n²` and
`κ = numeratorExponent l`, and let the level of `γ` be `(-l).compactForm.lowerCount Eq ⬝ᵥ γ`. At
exponents of level at most that of `κ + N • (-l).lowerCount Ne`, the products of `D ^ N` with the
alternants of `κ` over all permutations and over the Weyl group of `K` have equal coefficients. -/
lemma coeff_pow_mul_alternant_one_of_level_le [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ)) (γ : n → ℤ)
    (hγ : (-l).compactForm.lowerCount Eq ⬝ᵥ γ ≤ (-l).compactForm.lowerCount Eq ⬝ᵥ
      (numeratorExponent l + (4 * card n ^ 2) • (-l).lowerCount Ne)) :
    ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant 1 (numeratorExponent l)).coeff γ =
      ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant ε (numeratorExponent l)).coeff γ := by
  set h : ℕ := 500 * card n ^ 3 + 10 * card n ^ 5 with hh
  set κ : n → ℤ := numeratorExponent l
  have two_κ (a : n) : l a + card n - 1 = 2 * κ a := two_mul_numeratorExponent hgap a
  have gap_κ (i j : n) (ne : ε i ≠ ε j) : h ≤ |κ i - κ j| := by
    have double : |l i - l j| = 2 * |κ i - κ j| := by grind [two_κ i, two_κ j]
    linarith [hgap.gap i j ne]
  have level_anti (i j : n) (lt : κ j < κ i) :
      (-l).compactForm.lowerCount Eq i < (-l).compactForm.lowerCount Eq j :=
    lowerCount_neg_compactForm_lt l (by linarith [two_κ i, two_κ j])
  refine coeff_mul_alternant_of_level_le level_anti gap_κ (fun β hβ ↦ ?_) γ hγ
  -- The compact form has no noncompact roots, so the case `r = Ne` of
  -- `level_add_lt_of_coeff_ne_zero` bounds the exponents of `D ^ N`.
  simpa [rootProd, lowerCount.eq_unfold, hh] using
    level_add_lt_of_coeff_ne_zero hgap Ne κ (γ := β) (by simpa [rootProd] using hβ)

/-- For injective `l`, a power of the product of the negative noncompact roots times the alternant
of `κ` is antisymmetric under the permutations that fix the signs `ε`. -/
lemma isWeylAntisymm_pow_mul_alternant {ε : n → ℤˣ} {l : HCParam ε} (hl : l.Injective)
    (κ : n → ℤ) (N : ℕ) :
    IsWeylAntisymm ε ((-l).rootProd Ne ^ N * alternant ε κ).coeff := fun w hw ↦ by
  refine (torusEval_comp_eq_mul_iff w).1 fun x ↦ ?_
  have D_invariant : torusEval (x ∘ w) ((-l).rootProd Ne) = torusEval x ((-l).rootProd Ne) :=
    torusEval_rootProd_noncompact_comp (neg_injective.comp hl) hw x
  have alt_anti : torusEval (x ∘ w) (alternant ε κ) = w.sign * torusEval x (alternant ε κ) :=
    (torusEval_comp_eq_mul_iff w).2 (isWeylAntisymm_alternant w hw) x
  simp only [map_mul, map_pow, D_invariant, alt_anti, mul_left_comm]

/-- For injective `κ`, a power of the product of the negative noncompact roots times the alternant
of `κ` is that power times a series `t` with `t κ = 1` whose exponents each occur in some
`alternant ε μ` with `μ - κ` in the positive root cone of `l` (`IsConeSeriesMultiple`): the series
is the alternant. -/
lemma isConeSeriesMultiple_pow_mul_alternant {ε : n → ℤˣ} (l : HCParam ε) {κ : n → ℤ}
    (hκ : κ.Injective) (N : ℕ) :
    IsConeSeriesMultiple l κ ((-l).rootProd Ne ^ N) ((-l).rootProd Ne ^ N * alternant ε κ) :=
  ⟨(alternant ε κ).coeff, coeff_mul_apply_left _ _, coeff_alternant_self ε hκ,
    fun γ hγ ↦ ⟨κ, hγ, by simp [rootCone]⟩⟩

/-- Let the Harish-Chandra parameter `l` for the signs `ε` have gap `500 n³ + 10 n⁵`
(`HasLargeGap (10 * n ^ 5)`), let `D = (-l).rootProd Ne` be the product of the negative noncompact
roots, and let `N = 4 n²`. Then `l.formalDegree` times the squared norm `kTypeNormSq` of the lowest
`K`-type of the compact form equals `1`. Moreover `Vc · D ^ (N + 1) · Θ = D ^ N · alternant ε
(numeratorExponent l)` (`IsOrbitalLaurent`), where `Θ x` is `l.formalDegree` times
`∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g)`, the normalised orbital integral of `l.dsCoeff`
on the diagonal torus, `Vc` is the Weyl denominator of `K`, the alternant is summed over the Weyl
group of `K`, and `numeratorExponent l` is the numerator exponent in Weyl's character formula for
the compact form.

The second part is Harish-Chandra's character formula on the compact torus, for the normalised
orbital integral of `l.dsCoeff`, with denominators cleared and only for parameters of this gap. -/
lemma formalDegree_mul_kTypeNormSq_and_isOrbitalLaurent [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    l.formalDegree * l.compactForm.lowestKType.kTypeNormSq = 1 ∧
    IsOrbitalLaurent l ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1))
      ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant ε (numeratorExponent l)) := by
  -- Let `Θ x` be `l.formalDegree` times the orbital integral of `l.dsCoeff` at `x`. By
  -- `exists_laurent_orbital_integral`, `P = l.rootProd Eq * D ^ (N + 1) * Θ` is a Laurent
  -- polynomial. It equals `scalar • numerator ε` for `numerator ε = D ^ N * alternant ε κ`: by
  -- `orbital_eq_char_sub_offOrbitIntegral` and `coeff_eq_zero_of_low_level` the difference has no
  -- exponent of low level, but each of its exponents has a Weyl conjugate of low level. The
  -- coefficients at `top = κ + N • δ` give `scalar = 1`.
  have hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := hg
  -- The level of `γ` is `o ⬝ᵥ γ`, where `o i` is the number of entries of `l` above `l i`.
  let o : n → ℤ := (-l).compactForm.lowerCount Eq
  let κ : n → ℤ := numeratorExponent l
  have two_κ (a : n) : l a + card n - 1 = 2 * κ a := two_mul_numeratorExponent hgap a
  let N : ℕ := 4 * card n ^ 2
  let D : ℂ[n → ℤ] := (-l).rootProd Ne
  obtain ⟨P, hP⟩ : ∃ P, IsOrbitalLaurent l (D ^ (N + 1)) P := exists_laurent_orbital_integral l hg
  let Λ : HCParam (1 : n → ℤˣ) := l.compactForm.lowestKType
  obtain ⟨σ, norm_σ, orbital⟩ : ∃ σ : ℂ, ‖σ‖ = 1 ∧ ∀ x : n → Circle,
      (signMatrix ε * diagTorus ε x).IsAccretive →
        σ * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) = Λ.kTypeNormSq *
          Λ.kTypeChar (diagTorusK x) - offOrbitIntegral l (signMatrix ε * diagTorus ε x) :=
    orbital_eq_char_sub_offOrbitIntegral hgap
  have σ_ne : σ ≠ 0 := norm_ne_zero_iff.mp (norm_σ.trans_ne one_ne_zero)
  let δ : n → ℤ := (-l).lowerCount Ne
  let noncompactSign : ℂ := (-1) ^ #(oppositePairs ε)
  have D_eq : D = noncompactSign • l.rootProd Ne := prod_noncompact_neg hgap
  let scalar : ℂ := l.formalDegree * Λ.kTypeNormSq * noncompactSign / σ
  let numerator (ε' : n → ℤˣ) : ℂ[n → ℤ] := D ^ N * alternant ε' κ
  let top : n → ℤ := κ + N • δ
  have o_anti (i j : n) (lt : l j < l i) : o i < o j := lowerCount_neg_compactForm_lt l lt
  have top_mono (i j : n) (lt : l j < l i) : top j < top i :=
    add_smul_lowerCount_lt hgap two_κ i j lt
  have top_eq : l.lowestKType + l.lowerCount Eq + (N + 1) • δ = top := by
    rw [show l.lowestKType + l.lowerCount Eq = κ - δ from lowestKType_add_lowerCount_eq ε l,
      succ_nsmul',
      ← add_assoc, sub_add_cancel]
  obtain ⟨P_top, P_low⟩ : P.coeff top = 1 ∧
      ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ top :=
    coeff_top_of_isConeSeriesMultiple hgap.injective o_anti top_mono hP.isConeSeriesMultiple top_eq
  have κ_inj : κ.Injective := fun i j h_eq ↦ hgap.injective (by grind [two_κ i, two_κ j])
  obtain ⟨numerator_top, numerator_low⟩ : (numerator ε).coeff top = 1 ∧
      ∀ γ : n → ℤ, (numerator ε).coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ top :=
    coeff_top_of_isConeSeriesMultiple hgap.injective o_anti top_mono
      (isConeSeriesMultiple_pow_mul_alternant l κ_inj N) rfl
  -- By `orbital` and Weyl's formula for `U(n)`, on the accretive part of the torus
  -- `P - scalar • numerator 1` is a multiple of `offOrbitIntegral`; with the bound
  -- `level_add_lt_of_coeff_ne_zero` this excludes exponents of level at most that of `top`.
  have off_orbit (x : n → Circle) (hx : (signMatrix ε * diagTorus ε x).IsAccretive) :
      torusEval x (P - scalar • numerator 1) =
        torusEval x (-(l.formalDegree * noncompactSign / σ) • (l.compactForm.rootProd Eq * D ^ N)) *
          offOrbitIntegral l (signMatrix ε * diagTorus ε x) := by
    have integral_eq : ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) =
        (Λ.kTypeNormSq * Λ.kTypeChar (diagTorusK x) -
          offOrbitIntegral l (signMatrix ε * diagTorus ε x)) / σ :=
      eq_div_of_mul_eq σ_ne ((mul_comm _ _).trans (orbital x hx))
    simp only [numerator, scalar, κ, Λ, map_sub, map_smul, map_mul, map_pow, hP.torusEval_eq,
      integral_eq, ← torusEval_rootProd_mul_kTypeChar hgap, ← prod_compact_mul_prod_noncompact l,
      pow_succ, D_eq, smul_eq_mul]
    ring
  have vanish (γ : n → ℤ) (hγ : o ⬝ᵥ γ ≤ o ⬝ᵥ top) : (P - scalar • numerator 1).coeff γ = 0 :=
    coeff_eq_zero_of_low_level hgap off_orbit o_anti γ fun β hβ ↦
      hγ.trans_lt (level_add_lt_of_coeff_ne_zero hgap Eq (paramAddRho l) (right_ne_zero_of_mul hβ))
  have P_eq : P = scalar • numerator ε := by
    refine eq_smul_of_coeff_eq_of_level_le hP.antisymm
      (isWeylAntisymm_pow_mul_alternant hgap.injective κ N) P_low numerator_low fun γ hγ ↦ ?_
    have numerator_one : (numerator 1).coeff γ = (numerator ε).coeff γ :=
      coeff_pow_mul_alternant_one_of_level_le hgap γ hγ
    simpa [numerator_one, sub_eq_zero] using vanish γ hγ
  have scalar_eq : scalar = 1 := by simpa [P_eq, numerator_top] using P_top
  have norm_eq : ‖scalar‖ = l.formalDegree * Λ.kTypeNormSq := by
    simp [scalar, noncompactSign, abs_of_pos, formalDegree_pos hg, norm_σ]
  exact ⟨by rw [← norm_eq, scalar_eq, norm_one], by rwa [P_eq, scalar_eq, one_smul] at hP⟩

/-- **Harish-Chandra's formal degree formula**, for a parameter `l` of gap `500 n³ + 10 n⁵`: the
formal degree of the discrete series, for the compact dual measure, is the value
`weylDimensionPoly l` of Weyl's dimension polynomial. -/
theorem formalDegree_eq_weylDimensionPoly [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) : l.formalDegree = weylDimensionPoly l := by
  rw [eq_inv_of_mul_eq_one_left (formalDegree_mul_kTypeNormSq_and_isOrbitalLaurent hg).1]
  exact weyl_dimension_formula (HasGap.signs_one hg)

/-- Absolute convergence of the orbital integrals: for a parameter `l` of gap `500 n³ + 10 n⁵` and a
regular point `x` of the compact torus, `g ↦ l.dsCoeff (g⁻¹ x g)` is integrable on `U(diag ε)`.

This is Harish-Chandra's convergence theorem for regular orbital integrals of Schwartz functions,
restricted to one discrete series coefficient (a Schwartz function by Harish-Chandra) of
`U(diag ε)`, the compact torus and parameters of large gap. -/
theorem integrable_dsCoeff_conj [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) {x : n → Circle} (x_inj : x.Injective) :
    MeasureTheory.Integrable fun g : USign ε ↦ l.dsCoeff (g⁻¹ * diagTorus ε x * g :) := by
  -- The integrand times a power `D` of the noncompact roots is integrable, and `D(x) ≠ 0`.
  let D : ℂ[n → ℤ] := (-l).rootProd Ne ^ (4 * card n ^ 2 + 1)
  let ψ : C(USign ε, C(maxCompactU ε, ℂ)) :=
    (ContinuousMap.mk fun p : USign ε × maxCompactU ε ↦
      l.dsCoeffSmooth.val (p.1⁻¹ * p.2 * p.1)).curry
  have hψ (g : USign ε) (k : maxCompactU ε) : ψ g k = l.dsCoeff (g⁻¹ * k * g :) := rfl
  choose s ν hν apply_eq using exists_sign_isKDominant hg.injective
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  obtain ⟨Y, hXY⟩ := hs.exists_isWeylFamily hg.injective
  obtain ⟨d, hd⟩ : ∃ d : C(maxCompactU ε, ℂ),
      ∀ (y : maxCompactU ε) (t : n → Circle), d (y * diagTorusK t * y⁻¹) = torusEval t D :=
    hXY.exists_apply_conj_eq hg.injective fun w hw t ↦ by
      simp [D, torusEval_rootProd_noncompact_comp hg.neg.injective hw]
  have d_ne : d (diagTorusK x) ≠ 0 := by
    rw [show d (diagTorusK x) = torusEval x D by simpa using hd 1 x, map_pow]
    exact pow_ne_zero _ (torusEval_rootProd_ne_zero (-l) Ne x_inj)
  have h_mul : MeasureTheory.Integrable fun g : USign ε ↦ d (diagTorusK x) * ψ g (diagTorusK x) :=
    (ContinuousMap.evalCLM ℂ (diagTorusK x)).integrable_comp
      (integrable_mul_dsCoeff_conj l hg hd hψ)
  exact (MeasureTheory.integrable_const_mul_iff d_ne.isUnit _).1 h_mul

/-- Let the Harish-Chandra parameter `l = 2λ` have gap `500 n³ + 10 n⁵`, and let `l.dsKernel g` be
`l.formalDegree` (`deg_λ`) times the conjugate of the discrete series coefficient `l.dsCoeff g`
(`c_λ(g)`). At a regular point `x` of the compact torus, the stable sum of the orbital integrals of
`l.dsKernel` is, up to the sign `(-1) ^ #(oppositePairs ε)`, the order of the Weyl group of `K`
times the conjugate of Weyl's character of `U(n)` of highest weight `l.compactForm.lowestKType`.
Here `oppositePairs ε` is the set of pairs `(a, b)` with `ε a = 1` and `ε b = -1`.

This is a consequence of Harish-Chandra's elliptic orbital integral formula for discrete series
coefficients. It gives only the sum over all permutations, and the integrals converge absolutely by
`integrable_dsCoeff_conj`. -/
theorem neg_one_pow_mul_sum_integral_dsKernel [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) {x : n → Circle} (x_inj : x.Injective) :
    (-1) ^ #(oppositePairs ε) *
        ∑ σ : Perm n, ∫ g : USign ε, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ σ) * g) =
      #{σ : Perm n | ε ∘ σ = ε} * star (l.compactForm.lowestKType.kTypeChar (diagTorusK x)) := by
  -- Divide the Laurent polynomial `D ^ N * alternant ε κ` of the orbital integral by `D ^ N` and
  -- antisymmetrise over all permutations; Weyl's character formula identifies the result.
  let κ : n → ℤ := numeratorExponent l
  let N : ℕ := 4 * card n ^ 2
  let D : ℂ[n → ℤ] := (-l).rootProd Ne
  let s : ℂ := (-1) ^ #(oppositePairs ε)
  let V : ℂ[n → ℤ] := l.compactForm.rootProd Eq
  have hP : IsOrbitalLaurent l (D ^ (N + 1)) (D ^ N * alternant ε κ) :=
    (formalDegree_mul_kTypeNormSq_and_isOrbitalLaurent hg).2
  have V_anti (w : Perm n) : torusEval (x ∘ w) V = w.sign * torusEval x V := by
    simp only [V, weyl_denominator (HasGap.signs_one hg).injective]
    exact (torusEval_comp_eq_mul_iff w).2 (isWeylAntisymm_alternant w rfl) x
  have D_eq : D = s • l.rootProd Ne := prod_noncompact_neg hg
  have V_eq : V = l.rootProd Eq * l.rootProd Ne := (prod_compact_mul_prod_noncompact l).symm
  have denom : l.rootProd Eq * D ^ (N + 1) = D ^ N * (s • V) := by
    rw [V_eq, ← mul_smul_comm, ← D_eq, pow_succ, mul_left_comm]
  -- Evaluate at `x ∘ τ` and cancel `D ^ N`.
  have integral_eq (τ : Perm n) : torusEval x V * s * l.formalDegree *
      ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε (x ∘ τ) * g :) =
        τ.sign * torusEval (x ∘ τ) (alternant ε κ) := by
    set I : ℂ := ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε (x ∘ τ) * g :)
    have eval_P : torusEval (x ∘ τ) (D ^ N * alternant ε κ) =
        torusEval (x ∘ τ) (l.rootProd Eq * D ^ (N + 1)) * (l.formalDegree * I) :=
      hP.torusEval_eq (x ∘ τ)
    have sign_sq : (τ.sign : ℂ) * τ.sign = 1 := by simp [← Int.cast_mul]
    have D_ne : torusEval (x ∘ τ) D ≠ 0 :=
      torusEval_rootProd_ne_zero (-l) Ne (x_inj.comp τ.injective)
    simp only [denom, map_mul, map_pow, map_smul, smul_eq_mul, V_anti τ, mul_assoc] at eval_P
    rw [mul_left_cancel₀ (pow_ne_zero N D_ne) eval_P]
    linear_combination -(torusEval x V * s * l.formalDegree * I) * sign_sq
  -- Conjugate, multiply by the Weyl denominator, sum over `τ` and compare with Weyl's formula.
  have kernel (τ : Perm n) : star (∫ g : USign ε, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ τ) * g)) =
      l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε (x ∘ τ) * g :) := by
    simp [dsKernel, integral_conj, MeasureTheory.integral_const_mul]
  refine star_injective (mul_left_cancel₀ (torusEval_rootProd_ne_zero l.compactForm Eq x_inj) ?_)
  calc torusEval x V *
        star (s * ∑ τ : Perm n, ∫ g : USign ε, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ τ) * g))
      = ∑ τ : Perm n, τ.sign * torusEval (x ∘ τ) (alternant ε κ) := by
        simp only [star_mul', show star s = s by simp [s], star_sum, kernel, mul_sum, ← mul_assoc,
          integral_eq]
    _ = #{σ : Perm n | ε ∘ σ = ε} * torusEval x (alternant 1 κ) :=
        sum_sign_mul_eval_alternant ε κ x
    _ = _ := by simp [κ, ← torusEval_rootProd_mul_kTypeChar hg, mul_left_comm]

/-- Let `l = 2λ` be a Harish-Chandra parameter for the signs `ε`, with `n` nonempty and gap
`500 n³ + 10 n⁵`. Then (a) the formal degree, the reciprocal of `∫ |c_λ|²` over `USign ε`, equals
`weylDimensionPoly l`; (b) at every regular point `x` of the compact torus (`x` injective), the sum
over all permutations `σ` of the orbital integrals `∫ l.dsKernel (g⁻¹ diag(x ∘ σ) g) dg`, which
converge absolutely by `integrable_dsCoeff_conj`, times `(-1)` to the number of pairs `(a, b)` with
`ε a = 1` and `ε b = -1`, equals `#{σ | ε ∘ σ = ε}` (the order of the Weyl group of `K`) times the
conjugate of Weyl's character `l.compactForm.lowestKType.kTypeChar` of the compact form at
`diag(x)`. Here `c_λ` is `l.dsCoeff`, `deg_λ` is `l.formalDegree`, and `l.dsKernel` is `deg_λ` times
the complex conjugate of `c_λ`.

These are Harish-Chandra's formal degree formula and the stable form, summed over all permutations,
of his formula for elliptic orbital integrals of discrete series coefficients, for U(p, q),
parameters with large gap and one coefficient. -/
theorem harish_chandra_degree_and_orbital {ε : n → ℤˣ} {l : HCParam ε} [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    l.formalDegree = weylDimensionPoly l ∧
    ∀ x : n → Circle, x.Injective →
      (-1) ^ #(oppositePairs ε) *
          ∑ σ : Perm n, ∫ g : USign ε, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ σ) * g) =
        #{σ : Perm n | ε ∘ σ = ε} * star (l.compactForm.lowestKType.kTypeChar (diagTorusK x)) :=
  ⟨formalDegree_eq_weylDimensionPoly hg, fun _ ↦ neg_one_pow_mul_sum_integral_dsKernel hg⟩

end New.Orbital

end GrhPort1

-- Lib.Adelic.TraceFormula.TraceComparison
section GrhPort2

/-!
# Comparison of traces of operators on forms for different spaces and signs

A simple trace formula for the unitary group of a hermitian space `V`, with terms sorted by the
characteristic polynomials `R` of rational points. The test function is `e ⊗ φ`, with `e` a cusp
kernel on the real group and `φ` locally constant of compact support on the finite adelic group.

This file proves the Selberg principle: orbital integrals of an irreducible `R` with a root off
the unit circle vanish. For `R` with all roots on the unit circle, it splits orbital integrals into
real and finite factors and matches the classes of different signs. It concludes that the trace on
forms depends neither on the space nor on its signs.

## Main definitions and results

* `New.Space.orbitalIntegral_eq_zero`: the orbital integral is `0` if `R` is irreducible with a root
  off the unit circle.
* `New.Space.exists_geometricSide_singleton_eq`: if `R` is irreducible with all roots on the unit
  circle, `E` contains the 5040th roots of unity and has an even number of infinite places, and the
  parameter has a large gap, its term is a product of characters of the compact unitary group times
  a number that depends only on `R` and `φ`.
* `New.trace_comparison`: let `E` contain the 5040th roots of unity and have an even number of
  infinite places, let `n ≥ 2`, and let the parameter have a large gap. If `φ` is cuspidal at a
  split place and, at a place `w'`, the elements of its support are integral with `0` a simple root
  of the characteristic polynomial modulo `w'`, the reducible `R` contribute nothing, so the trace
  depends neither on the space nor on its signs.

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic frame `x` in which it is `diag s`
  at infinity and `1` at the finite places. `V.ratEmbed` embeds `U(J)(E)` in `G = G_∞ × G_f` with
  image `Γ = V.Γ`, and `V.quotMeasure` integrates over `[G] = Γ \ G`.
* `New.IsCuspKernel B e`: `e` is a minimal convolution idempotent on `G_∞` with moment of order
  `B + 1` and decay of order `B`, and `α ⋆ e = e` for some continuous compactly supported `α`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ`
  lies in `S`, and `0` otherwise.
* `V.formRep e`: the action of `G_f` on the forms of type `e`, which for integrable `e` are the
  bounded automorphic functions on `G` fixed by right convolution with `e`; a level `K` is an open
  subgroup of the standard compact subgroup.
* `New.Space.orbitalIntegral` (in `Lib.Adelic.TraceFormula.OrbitalUnfolding`): the orbital integral
  `I_γ`, the integral of the term of `γ` over `G` modulo the rational centraliser of `γ`.

## Relation to the literature

Comparison of simple trace formulas for unitary groups that differ only at real places. Here
integrable idempotent kernels of very regular discrete series replace pseudo-coefficients, and the
CM field contains the 5040th roots of unity and has an even number of infinite places. There is no
truncation and no endoscopy. Source: Labesse, Changement de base CM et séries discrètes (2011),
Thms 5.4, 5.5 and their proofs; Arthur and Clozel (1989), ch. 1, Lemmas 2.4-2.6; integrable test
functions as in Knightly and Li, Traces of Hecke operators (2006); for the simple trace formula
with a cuspidal component, Flicker and Kazhdan (1988) and Harris and Labesse (2004), Prop. 1.10.5.

Selberg principle that orbital integrals of an idempotent vanish off the elliptic set. Here the
idempotent is a minimal convolution idempotent with polynomial decay on a product of groups
U(p,q), placed inside the adelic orbital integral of a rational point with irreducible
characteristic polynomial. If some eigenvalue has absolute value other than 1, this integral is
zero. Source: Harish-Chandra, Discrete series II, Acta Math. 116 (1966), Thm 11; Blanc and
Brylinski, Cyclic homology and the Selberg principle, J. Funct. Anal. 109 (1992); Hochs and Wang,
Orbital integrals and K-theory classes (2019), Cor 4.8.
-/

noncomputable section

open MeasureTheory Fintype

open NumberField Measure Matrix Polynomial Module Subgroup Complex MulAction New.Variety Finset
  Equiv Real ConjAct ENNReal

open scoped Norms.L2Operator InnerProductSpace ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s) {B : ℕ} {k e : GInf E s → ℂ}

/-! ### The Selberg principle -/

/-- The trace property for the triple kernel of `e ⊗ φ` at the rational point `γ`. Let `a` be a
weight on triples that is invariant under left translation by the rational centraliser of `γ`, and
let `b` be `a` composed with the rotation of triples. Then the kernel has the same integral against
`a` and against `b`, if both converge. -/
lemma integral_mul_tripleKernel_tripleRotate (φ : TestFunction (Gf E n)) (he : Measurable e)
    {γ : U V.J} {a b : G E s × GInf E s × GInf E s → ℝ} (ha_meas : Measurable a)
    (ha : Integrable (fun p : G E s × GInf E s × GInf E s ↦ a p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ))
    (hb : Integrable (fun p : G E s × GInf E s × GInf E s ↦ b p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ))
    (hab : ∀ p : G E s × GInf E s × GInf E s, a (V.tripleRotate γ p) = b p)
    (ha_inv : ∀ t : U V.J, Commute γ t → ∀ (x : G E s) (q : GInf E s × GInf E s),
      a (V.ratEmbed t * x, q) = a (x, q)) :
    ∫ p : G E s × GInf E s × GInf E s, b p * V.tripleKernel e φ γ p ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, a p * V.tripleKernel e φ γ p ∂V.tripleMeasure γ := by
  let f (p : G E s × GInf E s × GInf E s) : ℂ := a p * V.tripleKernel e φ γ p
  have h_comp (p : G E s × GInf E s × GInf E s) :
      f (V.tripleRotate γ p) = b p * V.tripleKernel e φ γ p := by
    simp only [f, hab, V.tripleKernel_tripleRotate]
  simpa only [h_comp] using V.integral_comp_tripleRotate (f := f) (by fun_prop) ha
    (by simpa only [h_comp] using hb)
    fun t ht x q ↦ by simp only [f, ha_inv t ht, V.tripleKernel_ratEmbed_mul φ ht]

/-- Let `V` be a hermitian space with a frame, and let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`:
a minimal idempotent with `‖x‖^(B+1) e(x)` integrable, `‖x‖^B e(x)` bounded, and `α ⋆ e = e` for
some continuous compactly supported `α`. Let the rational point `γ` have an irreducible
characteristic polynomial, and let `H` be a measurable function on the real group that moves by at
most `∏_w ‖b_w‖` under right multiplication by `b`. If the real part of `γ` shifts `H` by `ℓ` on the
left and every rational point that commutes with `γ` shifts it by a constant, then `ℓ` times the
orbital integral of `e ⊗ φ` at `γ` (over `G` modulo the rational centraliser of `γ`) vanishes. -/
lemma mul_orbitalIntegral_eq_zero [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : GL n E).val.charpoly) {H : GInf E s → ℝ} {ℓ : ℝ} (hH : Measurable H)
    (h_lip : ∀ a b : GInf E s, |H (a * b) - H a| ≤ ∏ w : InfinitePlace E, ‖(b w : Matrix n n ℂ)‖)
    (h_shift : ∀ y : GInf E s, H ((V.ratEmbed γ).1 * y) = ℓ + H y)
    (h_cent : ∀ t : U V.J, Commute γ t →
      ∃ r : ℝ, ∀ y : GInf E s, H ((V.ratEmbed t).1 * y) = r + H y) :
    ℓ * V.orbitalIntegral e φ γ = 0 := by
  -- Write `I_γ = tr (p p p γ)` for the projection `p(a, b) = e(a⁻¹ b)`; let `∂` multiply a kernel
  -- by `H b - H a`. On triples `(x, y, u)` the weights `a₁`, `a₂`, `a₃` are the increments of `H`
  -- along `x, x y, x y u, γ x`; they give `∂p p p`, `p ∂p p` and `p p ∂p`.
  have h_meas : Measurable e := he.continuous.measurable
  let P : G E s × GInf E s × GInf E s → ℂ := V.tripleKernel e φ γ
  let m : Measure (G E s × GInf E s × GInf E s) := V.tripleMeasure γ
  let a₁ (p : G E s × GInf E s × GInf E s) : ℝ := H (p.1.1 * p.2.1) - H p.1.1
  let a₂ (p : G E s × GInf E s × GInf E s) : ℝ := H (p.1.1 * p.2.1 * p.2.2) - H (p.1.1 * p.2.1)
  let a₃ (p : G E s × GInf E s × GInf E s) : ℝ := ℓ + H p.1.1 - H (p.1.1 * p.2.1 * p.2.2)
  have h_sum (p : G E s × GInf E s × GInf E s) :
      ℓ * P p = a₁ p * P p + a₂ p * P p + a₃ p * P p := by
    simp [a₁, a₂, a₃, ← add_mul]
  have one_le (y : GInf E s) : 1 ≤ ∏ w, ‖(y w).1.1‖ := (le_prod_opNorm y).1
  have h₀ : Integrable P m := by
    simpa using V.integrable_mul_tripleKernel hB φ he hγ (a := 1) measurable_one
      fun _ y u ↦ abs_one.trans_le (one_le_mul_of_one_le_of_one_le (one_le y) (one_le u))
  have h₁ : Integrable (fun p ↦ a₁ p * P p) m :=
    V.integrable_mul_tripleKernel hB φ he hγ (by fun_prop) fun x y u ↦
      (h_lip x.1 y).trans (le_mul_of_one_le_right (by positivity) (one_le u))
  have h₂ : Integrable (fun p ↦ a₂ p * P p) m :=
    V.integrable_mul_tripleKernel hB φ he hγ (by fun_prop) fun x y u ↦
      (h_lip (x.1 * y) u).trans (le_mul_of_one_le_left (by positivity) (one_le y))
  have h₁₂ : Integrable (fun p ↦ a₁ p * P p + a₂ p * P p) m := h₁.add h₂
  have h₃ : Integrable (fun p ↦ a₃ p * P p) m :=
    ((h₀.const_mul ℓ).sub h₁₂).congr (.of_forall fun p ↦ sub_eq_of_eq_add' (h_sum p))
  -- As `e ⋆ e = e`, the integral of `P` is `I_γ`, and that of `(a₁ + a₂) P` is that of `a₁ P`.
  have h_orb : ∫ p, P p ∂m = V.orbitalIntegral e φ γ := by
    rw [V.integral_tripleMeasure h₀ (.id _)]
    simp only [P, tripleKernel, id, integral_const_mul, integral_mul_const, he.convolution_self,
      orbitalIntegral, orbitalIntegrand]
  have h_add (p : G E s × GInf E s × GInf E s) : a₁ p * P p + a₂ p * P p =
      (H (p.1.1 * (p.2.1 * p.2.2)) - H p.1.1 : ℝ) * P p := by
    simp [a₁, a₂, mul_assoc, ← add_mul]
  have h_zero : ∫ p, a₂ p * P p ∂m = 0 := by
    rw [← add_eq_left (a := ∫ p, a₁ p * P p ∂m), ← integral_add h₁ h₂]
    simp only [h_add] at h₁₂ ⊢
    exact V.integral_mul_tripleKernel_mul φ he (b := fun x y ↦ H (x.1 * y) - H x.1) h₁₂ h₁
  -- The rotation carries `a₁` to `a₂` and `a₂` to `a₃`, so the three integrals agree.
  have h_incr {t : U V.J} (ht : Commute γ t) (a b : GInf E s) :
      H ((V.ratEmbed t).1 * a) - H ((V.ratEmbed t).1 * b) = H a - H b := by
    obtain ⟨r, hr⟩ := h_cent t ht
    simp [hr]
  have h₂₁ : ∫ p, a₂ p * P p ∂m = ∫ p, a₁ p * P p ∂m :=
    V.integral_mul_tripleKernel_tripleRotate φ h_meas (by fun_prop) h₁ h₂ (fun p ↦ rfl)
      fun t ht x q ↦ by simp only [a₁, Prod.fst_mul, mul_assoc, h_incr ht]
  have h₃₂ : ∫ p, a₃ p * P p ∂m = ∫ p, a₂ p * P p ∂m :=
    V.integral_mul_tripleKernel_tripleRotate φ h_meas (by fun_prop) h₂ h₃
      (fun p ↦ by simp [a₂, a₃, tripleRotate, mul_assoc, h_shift])
      fun t ht x q ↦ by simp only [a₂, Prod.fst_mul, mul_assoc, h_incr ht]
  calc ℓ * V.orbitalIntegral e φ γ
      = ∫ p, a₁ p * P p + a₂ p * P p + a₃ p * P p ∂m := by
        simp only [← h_orb, ← integral_const_mul, h_sum]
    _ = 0 := by rw [integral_add h₁₂ h₃, integral_add h₁ h₂, h₃₂, ← h₂₁, h_zero, add_zero, add_zero]

/-- The Selberg principle: let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`. If the characteristic
polynomial of the rational point `γ` is irreducible and its `i`-th complex root (`numberedRoots`)
under the embedding `Φ w` at the infinite place `w` lies off the unit circle, then the orbital
integral of `e ⊗ φ` at `γ` is zero. -/
theorem orbitalIntegral_eq_zero [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : GL n E).val.charpoly) {w : InfinitePlace E} {i : n}
    (h_root : ‖numberedRoots (Φ w) (γ : GL n E).val.charpoly i‖ ≠ 1) :
    V.orbitalIntegral e φ γ = 0 := by
  -- Let `ℓ ≠ 0` be the logarithm of the modulus of the root, and `H y` the logarithm of the norm
  -- of the `i`-th row of `k y`, with `k` diagonalising `γ` at `w`. Then `H (γ y) = ℓ + H y`.
  let A : Matrix n n ℂ := ((V.ratEmbed γ).1 w).1.1
  let d : n ↪ ℂ := numberedRoots (Φ w) γ.1.1.charpoly
  obtain ⟨k, hk⟩ : ∃ k : (Matrix n n ℂ)ˣ, SemiconjBy k.1 A (diagonal d) := by
    refine IsConj.symm (isConj_diagonal_of_isRoot_charpoly fun j ↦ ?_)
    have hA : A = (V.x.map (evalInf w))⁻¹.1 * γ.1.1.map (Φ w) * (V.x.map (evalInf w)).1 :=
      V.coe_ratEmbed_fst γ w
    rw [hA, charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    exact isRoot_numberedRoots hγ.separable (Φ w) j
  let Q : Matrix n n ℂ := diagonal (Pi.single i 1) * k.1
  have hQ_ne : Q ≠ 0 := by simp [Q]
  let H (y : GInf E s) : ℝ := ‖Q * (y w).1.1‖.log
  have hQ_mul (y : GInf E s) : Q * (y w).1.1 ≠ 0 := (y w).1.isUnit.mul_left_eq_zero.ne.2 hQ_ne
  -- An element that multiplies `Q` by a scalar `m` shifts `H` by `log ‖m‖`.
  have h_ne {t : GInf E s} {m : ℂ} (ht : Q * (t w).1.1 = m • Q) : m ≠ 0 :=
    fun h ↦ hQ_mul t (by rw [ht, h, zero_smul])
  have hH {t : GInf E s} {m : ℂ} (ht : Q * (t w).1.1 = m • Q) (y : GInf E s) :
      H (t * y) = ‖m‖.log + H y := by
    have h_mul : Q * ((t * y) w).1.1 = m • (Q * (y w).1.1) := by
      simp [← smul_mul_assoc, ← ht, mul_assoc]
    simp only [H, h_mul, norm_smul]
    exact Real.log_mul (norm_ne_zero_iff.2 (h_ne ht)) (norm_ne_zero_iff.2 (hQ_mul y))
  have hQ {t : Matrix n n ℂ} (ht : Commute t A) : Q * t = (k * t * k⁻¹.1) i i • Q :=
    row_mul_eq_smul_of_commute hk ht i
  have hQA : Q * A = d i • Q := by simpa [hk.eq] using hQ (.refl A)
  have hℓ : (‖d i‖.log : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.2 (h_ne hQA)) h_root)
  have h_lip (a b : GInf E s) : |H (a * b) - H a| ≤ ∏ v, ‖(b v).1.1‖ :=
    (abs_log_norm_mul_sub_le hQ_ne w a b).trans ((le_prod_opNorm b).2 w)
  have h_cent (t : U V.J) (ht : Commute γ t) :
      ∃ r : ℝ, ∀ y, H ((V.ratEmbed t).1 * y) = r + H y := by
    have h_comm : Commute ((V.ratEmbed t).1 w).1.1 A :=
      congrArg (fun g : G E s ↦ (g.1 w).1.1) (ht.map V.ratEmbed).symm.eq
    exact ⟨_, hH (hQ h_comm)⟩
  have h_mul_zero : (‖d i‖.log : ℂ) * V.orbitalIntegral e φ γ = 0 :=
    V.mul_orbitalIntegral_eq_zero hB φ he hγ (by fun_prop) h_lip (hH hQA) h_cent
  exact (mul_eq_zero.1 h_mul_zero).resolve_left hℓ

/-- An irreducible polynomial `R` whose `i`-th complex root at the infinite place `w` lies off the
unit circle does not contribute to the geometric side for `e ⊗ φ` (the integral over `Γ \ G` of the
terms of the rational points with characteristic polynomial `R` is zero). Here `e` is a cusp kernel
of order `B ≥ 13 n ^ 3`. -/
theorem geometricSide_singleton_eq_zero_of_norm_ne_one [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {R : E[X]} (hR : Irreducible R)
    {w : InfinitePlace E} {i : n} (h_root : ‖numberedRoots (Φ w) R i‖ ≠ 1) :
    V.geometricSide hB he {R} φ = 0 := by
  have h_class (c : FrameClass E n) : V.classIntegral e φ R c = 0 := by
    by_contra hc
    obtain ⟨γ, rfl, rfl⟩ := V.exists_frameClass_eq_of_classIntegral_ne_zero hc
    rw [(V.orbitalIntegral_unfold hB φ he.decay he.continuous.measurable hR).2] at hc
    exact hc (V.orbitalIntegral_eq_zero hB φ he hR h_root)
  refine (V.hasSum_classIntegral hB φ he.decay he.continuous.measurable hR).unique ?_
  rw [_root_.funext h_class]
  exact hasSum_zero

/-! ### All roots on the unit circle -/

/-- A rational point `γ` is an elliptic similitude of `V.J` with multiplier `1` if its
characteristic polynomial is irreducible with all complex roots on the unit circle. -/
lemma isEllipticSimilitude_of_norm_eq_one {γ : U V.J} (hγ : Irreducible (γ : GL n E).val.charpoly)
    (h_norm : ∀ (w : InfinitePlace E) (i : n),
      ‖numberedRoots (Φ w) (γ : GL n E).val.charpoly i‖ = 1) :
    IsEllipticSimilitude 1 γ V.J := by
  refine ⟨hγ, one_ne_zero, by simp [← mem_U], fun w r hr ↦ ?_⟩
  rw [roots_eq_map_numberedRoots hγ.separable] at hr
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
  simp [mul_conj', h_norm]

/-- Splitting of an orbital integral into real and finite factors, for the product
`typeKernel l s` of the discrete series kernels of parameters `l w`. Let the rational point `γ` be
conjugate by `g` to `(t, y)`, and let `β` be a function on `G_f` such that `x ↦ β (g⁻¹ x)_f` is a
cutoff (a weight of sum one on each orbit) for the rational centraliser of `γ`. Then `I_γ` is the
product of the real orbital integrals at the `t w` and the finite orbital integral at `y`, which is
written with `β`. -/
theorem orbitalIntegral_eq_prod_mul (φ : TestFunction (Gf E n)) {l : InfinitePlace E → n → ℤ}
    (hl : Measurable (typeKernel l s)) {γ : U V.J} {g : G E s} {t : GInf E s} {y : Gf E n}
    (hγ : V.ratEmbed γ = g * (t, y) * g⁻¹) {β : Gf E n → ℝ≥0∞}
    (hβ : IsCutoff (Measure.count : Measure ((centralizer {γ}).map V.ratEmbed))
      fun x : G E s ↦ β (g⁻¹ * x).2) :
    V.orbitalIntegral (typeKernel l s) φ γ =
      (∏ w : InfinitePlace E, ∫ h : USign s, (toHCParam s (l w)).dsKernel (h⁻¹ * t w * h)) *
        ∫ v : Gf E n, (β v).toReal • (φ : Gf E n → ℂ) (v⁻¹ * y * v) := by
  -- Insert the cutoff, translate by `g`, and split `G` into its real and finite parts.
  rw [orbitalIntegral,
    hβ.integral_orbitMeasure (fun u ↦ V.fixesLeft_orbitalIntegrand (typeKernel l s) φ γ _ u.2)
      (V.measurable_orbitalIntegrand hl φ γ),
    ← integral_fintype_prod_eq_prod, ← integral_prod_mul, ← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [typeKernel, orbitalIntegrand, hγ, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply,
    mul_smul_comm]

/-- Let `y` be an elliptic isometry (multiplier `1`) of a form with Gram matrix `1` in the finite
frame `x` and the sign `s i` on the eigenline of the root `z w (σ w i)`. Then there is a space of
signs `s` with finite frame `x` in which `y` is an isometry, with real component
`diag(z w ∘ σ w)` at each place `w`. -/
lemma exists_ratEmbed_eq_diagTorus {x : GL n (𝔸f E)} {y : GL n E} {σ : InfinitePlace E → Perm n}
    (hx : HasSignType (fun w : InfinitePlace E ↦ s ∘ (σ w).symm) 1 y {1} x)
    {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) y.val.charpoly i) :
    ∃ W : Space E n s, W.xFin = x ∧
      ∃ hy : y ∈ U W.J, ∀ w : InfinitePlace E,
        (W.ratEmbed ⟨y, hy⟩).1 w = diagTorus s (z w ∘ σ w) := by
  obtain ⟨β, h_ell, h_frame, h_pos⟩ := hx
  -- At each infinite place an eigenbasis of `y`, in the order `σ w`, has Gram matrix
  -- `signMatrix s`.
  have h_basis (w : InfinitePlace E) : ∃ k : GL n ℂ, k.1ᴴ * β.map (Φ w) * k = signMatrix s ∧
      k⁻¹.1 * y.1.map (Φ w) * k = diagonal fun i ↦ numberedRoots (Φ w) y.1.charpoly (σ w i) := by
    obtain ⟨k, d, -, h_pos_iff, h_signs⟩ := exists_eigenbasis_diag_form h_ell w (σ w)
    have h_sign (i : n) : 0 < d i * s i := by
      simpa only [eval_interpolate_univ_node, Function.comp_apply, symm_apply_apply]
        using (h_pos_iff _).1 (h_pos w) i
    exact h_signs s h_sign
  choose k h_gram h_eigen using h_basis
  let W : Space E n s :=
    { J := β
      x := mkAdelicGL (k, x)
      gram_point := gram_mkAdelicGL h_gram h_frame }
  have hy : y ∈ U β := by simpa [mem_U] using h_ell.conjTranspose_mul_mul
  refine ⟨W, rfl, hy, fun w ↦ ?_⟩
  have h_point : W.x.map (evalInf w) = k w := rfl
  have h_torus : (diagTorus s (z w ∘ σ w)).1.1 =
      diagonal fun i ↦ numberedRoots (Φ w) y.1.charpoly (σ w i) := by
    simp only [← hz]
    rfl
  ext : 2
  rw [h_torus, coe_ratEmbed_fst, h_point, h_eigen w]

/-- If the finite frames of two spaces conjugate the rational centraliser of `y` in the same way,
then the image in `G_f` of the centraliser of `y` in the first unitary group lies in that for the
second. -/
lemma map_embFin_centralizer_le {s' : n → ℤˣ} (W : Space E n s') {y : GL n E} (hy : y ∈ U V.J)
    (hy' : y ∈ U W.J) (h_conj : ∀ a : GL n E, Commute y a →
      V.xFin⁻¹ * toFinGL a * V.xFin = W.xFin⁻¹ * toFinGL a * W.xFin) :
    (centralizer {⟨y, hy⟩}).map V.embFin ≤ (centralizer {⟨y, hy'⟩}).map W.embFin := by
  rintro _ ⟨⟨a, ha⟩, h_cent, rfl⟩
  have h_comm : Commute y a := (Subtype.ext_iff.1 (mem_centralizer_singleton_iff.1 h_cent)).symm
  -- `a` is an isometry of `V` or `W` exactly if its conjugate by the frame is unitary.
  have ha' : a ∈ U W.J := by
    rwa [mem_U, ← W.mem_U_one_iff_gram_eq gram_xFin, ← h_conj a h_comm,
      V.mem_U_one_iff_gram_eq gram_xFin]
  refine ⟨⟨a, ha'⟩, mem_centralizer_singleton_iff.2 (Subtype.ext h_comm.symm), ?_⟩
  simp [Gf.val_ext_iff, coe_embFin, h_conj a h_comm]

/-- If the finite frames of two spaces conjugate the rational centraliser of `y` in the same way,
then the centralisers of `y` in the two unitary groups have the same image in `G_f`. -/
lemma map_embFin_centralizer_eq {s' : n → ℤˣ} (W : Space E n s') {y : GL n E} (hy : y ∈ U V.J)
    (hy' : y ∈ U W.J) (h_conj : ∀ a : GL n E, Commute y a →
      V.xFin⁻¹ * toFinGL a * V.xFin = W.xFin⁻¹ * toFinGL a * W.xFin) :
    (centralizer {⟨y, hy⟩}).map V.embFin = (centralizer {⟨y, hy'⟩}).map W.embFin :=
  (V.map_embFin_centralizer_le W hy hy' h_conj).antisymm
    (W.map_embFin_centralizer_le V hy' hy fun a ha ↦ (h_conj a ha).symm)

/-- The inverse of a group isomorphism `f` maps the centraliser of `f a` onto that of `a`. -/
lemma map_symm_centralizer_singleton {M N : Type*} [Group M] [Group N] (f : M ≃* N) (a : M) :
    (centralizer {f a}).map f.symm.toMonoidHom = centralizer {a} := by
  ext b
  rw [Subgroup.mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
    MulEquiv.symm_symm]
  simp only [Commute, SemiconjBy, ← map_mul, f.apply_eq_iff_eq]

/-- Let `E` contain the 5040th roots of unity. Let `y` be an elliptic isometry of a positive form
with orthonormal finite frame `u` (`HasSignType 1 1 y {1} u`), and let `z w` list the roots of its
characteristic polynomial at the place `w`. There is a number `c`, the finite orbital integral of
`φ`, with the following property. Suppose `typeKernel l s`, the product over `w` of the discrete
series kernels `dsKernel` for the parameters `l w`, is a cusp kernel of order `B ≥ 13 n ^ 3`.
Suppose `y` is an elliptic isometry of a form with orthonormal finite frame `x` and signs `s` at the
roots in the order `σ`. Suppose also that `x` conjugates the rational centraliser of `y` as `u`
does. Then on a space `V` of signs `s`, `V.classIntegral` of the class of `(x, y)` is `c` times the
product over `w` of the integrals over `U(diag s)` of `dsKernel` at conjugates of
`diag(z w ∘ σ w)`. -/
theorem exists_classIntegral_eq [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) [HasPrimitiveRoot5040 E] {u : GL n (𝔸f E)} {y : GL n E}
    (hu : HasSignType 1 1 y {1} u) {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) y.val.charpoly i) :
    ∃ c : ℂ, ∀ {s : n → ℤˣ} (V : Space E n s) {l : InfinitePlace E → n → ℤ}
      {σ : InfinitePlace E → Perm n} {x : GL n (𝔸f E)}, IsCuspKernel B (typeKernel l s) →
      HasSignType (fun w : InfinitePlace E ↦ s ∘ (σ w).symm) 1 y {1} x →
      (∀ a : GL n E, Commute y a → u⁻¹ * toFinGL a * u = x⁻¹ * toFinGL a * x) →
      V.classIntegral (typeKernel l s) φ y.val.charpoly (frameClass (x, y)) =
        (∏ w : InfinitePlace E, ∫ h : USign s,
          (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h)) * c := by
  -- The constant is the finite orbital integral in the definite space `W₀` with frame `u`.
  obtain ⟨W₀, rfl, hy₀, -⟩ := exists_ratEmbed_eq_diagTorus (s := 1) (σ := 1) hu hz
  -- The centraliser is cut with `W₀.Γf`, which contains it, so that it is seen to be discrete.
  obtain ⟨β, hβ_meas, hβ⟩ : ∃ β : Gf E n → ℝ≥0∞, IsCutoff
      (Measure.count : Measure ↥(W₀.Γf ⊓ (centralizer {⟨y, hy₀⟩}).map W₀.embFin)) β :=
    (hasCutoff_count _).out
  refine ⟨∫ v, (β v).toReal • φ.1 (v⁻¹ * W₀.embFin ⟨y, hy₀⟩ * v),
    fun {s} V l σ x he hx same_conj ↦ ?_⟩
  -- `W` is a space of signs `s` with frame `x` in which `y` is diagonal at infinity.
  obtain ⟨W, rfl, hy, h_diag⟩ := exists_ratEmbed_eq_diagTorus hx hz
  -- Landherr: `b` is a rational isometry from `W.J` to `V.J`, and conjugation by `b` becomes
  -- conjugation by `g ∈ G` under the embeddings.
  obtain ⟨b, g, hb, -, emb_conj⟩ := V.exists_x_eq_and_ratEmbed_conj_eq W
  set conj : U W.J ≃* U V.J := U.conj b hb
  let γ : U V.J := conj ⟨y, hy⟩
  have class_eq : frameClass (V.xFin, γ.1) = frameClass (W.xFin, y) :=
    frameClass_eq_iff.2 ⟨b, (V.mem_U_one_iff_gram_eq gram_xFin).2 hb, rfl⟩
  -- By `same_conj`, `y` and its centraliser have the same finite images for `W₀` and for `W`.
  have embf_eq : W₀.embFin ⟨y, hy₀⟩ = W.embFin ⟨y, hy⟩ := by
    simp [Gf.val_ext_iff, coe_embFin, same_conj]
  have centralizer_eq : W₀.Γf ⊓ (centralizer {⟨y, hy₀⟩}).map W₀.embFin =
      (centralizer {γ}).map (W.embFin.comp conj.symm) := by
    rw [inf_eq_right.2 (map_le_range _ _), W₀.map_embFin_centralizer_eq W hy₀ hy same_conj,
      ← map_symm_centralizer_singleton conj, Subgroup.map_map]
    rfl
  -- So `β` of the finite part of `g⁻¹ x` is a cutoff for the centraliser of `γ` in `V`.
  have cutoff : IsCutoff (Measure.count : Measure ((centralizer {γ}).map V.ratEmbed))
      fun x : G E s ↦ β (g⁻¹ * x).2 := by
    refine ⟨by fun_prop, fun x ↦ ?_⟩
    have emb_eq (a : U V.J) : V.ratEmbed a = g * W.ratEmbed (conj.symm a) * g⁻¹ := by
      rw [← emb_conj, MulEquiv.apply_symm_apply]
    rw [← hβ (g⁻¹ * x).2, centralizer_eq, lintegral_count, lintegral_count]
    calc _ = ∑' a : centralizer {γ}, β (g⁻¹ * (V.ratEmbed a * x)).2 :=
          tsum_image (fun t : G E s ↦ β (g⁻¹ * (t * x)).2) V.ratEmbed_injective.injOn
      _ = ∑' a : centralizer {γ}, β (W.embFin (conj.symm a) * (g⁻¹ * x).2) := by
          simp [embFin, mul_assoc, emb_eq]
      _ = ∑' t : (centralizer {γ}).map (W.embFin.comp conj.symm), β (t • (g⁻¹ * x).2) :=
          (tsum_image (fun t : Gf E n ↦ β (t * (g⁻¹ * x).2))
            (W.fact_embFin_injective.1.comp conj.symm.injective).injOn).symm
  have h_poly : γ.1.1.charpoly = y.1.charpoly := by simp [γ, conj]
  have h_irr : Irreducible γ.1.1.charpoly := by
    obtain ⟨_, h_ell, -⟩ := hu
    simpa only [h_poly] using h_ell.irreducible_charpoly
  have h_embed : V.ratEmbed γ =
      g * (fun w ↦ diagTorus s (z w ∘ σ w), W₀.embFin ⟨y, hy₀⟩) * g⁻¹ := by
    rw [emb_conj, embf_eq, ← _root_.funext h_diag]
    rfl
  have h_unfold : V.classIntegral (typeKernel l s) φ (γ : Matrix n n E).charpoly
      (frameClass (V.xFin, (γ : GL n E))) = V.orbitalIntegral (typeKernel l s) φ γ :=
    (V.orbitalIntegral_unfold hB φ he.decay he.continuous.measurable h_irr).2
  rw [← class_eq, ← h_poly, h_unfold,
    V.orbitalIntegral_eq_prod_mul φ he.continuous.measurable h_embed cutoff]

/-- Matching the classes. Let `E` contain the 5040th roots of unity, and let `ε`, `ε'` be families
of signs, each with product `1`. There is a permutation `f` of the classes of pairs (finite frame,
rational matrix) that carries those with polynomial `R` and signs `ε` onto those with polynomial
`R` and signs `ε'`. If `(u, y)` has the signs `ε` (`y` is an elliptic isometry, with the signs `ε`
on its eigenlines, of a form with orthonormal frame `u`), then `f` sends its class to the class of
a pair `(x, y)` with signs `ε'` such that `u` and `x` conjugate the rational centraliser of `y` in
the same way. -/
theorem exists_perm_signedClasses [HasPrimitiveRoot5040 E] {ε ε' : InfinitePlace E → n → ℤˣ}
    (hε : ∏ w : InfinitePlace E, ∏ i : n, ε w i = 1)
    (hε' : ∏ w : InfinitePlace E, ∏ i : n, ε' w i = 1) (R : E[X]) :
    ∃ f : Perm (FrameClass E n), f '' signedClasses R ε = signedClasses R ε' ∧
      ∀ (u : GL n (𝔸f E)) (y : GL n E) (_hu : HasSignType ε 1 y {1} u),
        ∃ x : GL n (𝔸f E), HasSignType ε' 1 y {1} x ∧
          f (frameClass (u, y)) = frameClass (x, y) ∧
          ∀ a : GL n E, Commute y a → u⁻¹ * toFinGL a * u = x⁻¹ * toFinGL a * x := by
  -- The frame is moved by an adelic matrix `Z y` that commutes with the centraliser of `y` and
  -- changes the signs by `ε / ε'`.
  have h_prod : ∏ w, ∏ i, (ε'⁻¹ * ε) w i = 1 := by simp [prod_mul_distrib, hε, hε']
  obtain ⟨f, hf⟩ := exists_hasSignType_mul_iff (fun _ : Unit ↦ ε'⁻¹ * ε) (fun _ ↦ h_prod) (U 1)
  have h_move (y : GL n E) : ∃ Z : GL n (𝔸f E),
      (∀ u, HasSignType ε 1 y {1} u ↔ HasSignType ε' 1 y {1} (Z * u)) ∧
      (∀ a, Commute y a → Commute (toFinGL a) Z) ∧
      ∀ u, f (frameClass (u, y)) = frameClass (Z * u, y) := by
    obtain ⟨Z, h_sign, h_comm, h_map⟩ := hf y ()
    refine ⟨Z, fun u ↦ ?_, h_comm, fun u ↦ h_map ⟦u⟧⟩
    simpa using h_sign 1 ε' {1} u
  choose Z h_iff h_comm h_class using h_move
  refine ⟨f, Set.Subset.antisymm ?_ ?_, fun u y hu ↦
    ⟨Z y * u, (h_iff y u).1 hu, h_class y u, fun a ha ↦ ?_⟩⟩
  · rintro _ ⟨_, ⟨u, y, hy, hu, rfl⟩, rfl⟩
    exact ⟨Z y * u, y, hy, (h_iff y u).1 hu, (h_class y u).symm⟩
  · rintro _ ⟨x, y, hy, hx, rfl⟩
    exact ⟨_, ⟨(Z y)⁻¹ * x, y, hy, (h_iff y _).2 (by simpa using hx), rfl⟩, by simp [h_class]⟩
  · simp only [_root_.mul_inv_rev, mul_assoc, (h_comm y a ha).left_comm, inv_mul_cancel_left]

omit [DecidableEq n] in
/-- If the number of infinite places is even, a family of signs that is a rearrangement of the same
`s` at each place has product `1`. -/
lemma prod_prod_comp_symm_eq_one (hE : Even (Core.numInfPlaces E)) (s : n → ℤˣ)
    (σ : InfinitePlace E → Perm n) :
    ∏ w : InfinitePlace E, ∏ i : n, (s ∘ (σ w).symm) i = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, card (InfinitePlace E) = m + m := hE
  have h_place (w : InfinitePlace E) : ∏ i, (s ∘ (σ w).symm) i = ∏ i, s i := (σ w).symm.prod_comp s
  simp only [h_place, prod_const, card_univ, hm, pow_add, Int.units_mul_self]

/-- Let `E` contain the 5040th roots of unity and have an even number of infinite places, and let
`z` be the numbered roots of `R`, on the unit circle. There is a number `c` with the following
property. On every space, suppose the product `typeKernel l s` of the discrete series kernels is a
cusp kernel of order `B ≥ 13 n ^ 3`. Then the contributions of the classes with polynomial `R` and
signs `s` in the order `σ` of the roots add up to the product of the real orbital integrals times
`c`. These classes are `signedClasses`: classes of pairs `(x, y)` with `y` an elliptic isometry of
characteristic polynomial `R`, with those signs on its eigenlines, of a form for which `x` is an
orthonormal frame. -/
theorem exists_tsum_signedClasses_eq [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) [HasPrimitiveRoot5040 E] (hE : Even (Core.numInfPlaces E))
    {R : E[X]} {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) R i) :
    ∃ c : ℂ, ∀ {s : n → ℤˣ} (V : Space E n s) {l : InfinitePlace E → n → ℤ},
      IsCuspKernel B (typeKernel l s) → ∀ σ : InfinitePlace E → Perm n,
      ∑' a : signedClasses R fun w : InfinitePlace E ↦ s ∘ (σ w).symm,
          V.classIntegral (typeKernel l s) φ R a =
        (∏ w : InfinitePlace E, ∫ h : USign s,
          (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h)) * c := by
  -- Match the classes with those of signs `1`, and add up their finite orbital integrals `C a`.
  have h_repr (a : signedClasses (n := n) R 1) : ∃ (u : GL n (𝔸f E)) (y : GL n E),
      y.1.charpoly = R ∧ HasSignType 1 1 y {1} u ∧ frameClass (u, y) = a := a.2
  choose u y h_poly h_sign h_rep using h_repr
  choose C hC using fun a ↦
    exists_classIntegral_eq hB φ (h_sign a) (z := z) (by simpa only [h_poly] using hz)
  refine ⟨∑' a, C a, fun {s} V l he σ ↦ ?_⟩
  obtain ⟨f, h_image, hf⟩ :=
    exists_perm_signedClasses (ε := 1) (by simp) (prod_prod_comp_symm_eq_one hE s σ) R
  rw [← h_image, tsum_image _ f.injective.injOn, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  obtain ⟨x, hx, h_class, h_conj⟩ := hf (u a) (y a) (h_sign a)
  rw [← h_rep, h_class, ← hC a V he hx h_conj, h_poly]

/-- The class of an elliptic rational point `γ` has the signs `ε` exactly if the form of `V` has
these signs on the eigenlines of `γ`: at each infinite place `w` the matrix `V.J p(γ)` is positive
definite, where `p` takes the value `ε w i` at the `i`-th root. -/
lemma frameClass_mem_signedClasses_iff {γ : U V.J} (hγ : IsEllipticSimilitude 1 γ V.J)
    (ε : InfinitePlace E → n → ℤˣ) :
    frameClass (V.xFin, (γ : GL n E)) ∈ signedClasses (γ : GL n E).val.charpoly ε ↔
      ∀ w : InfinitePlace E,
        (V.J.map (Φ w) * aeval ((γ : GL n E).val.map (Φ w)) (Lagrange.interpolate univ
          (numberedRoots (Φ w) (γ : GL n E).val.charpoly) fun i : n ↦ (ε w i : ℂ))).PosDef := by
  refine ⟨?_, fun h_pos ↦ ⟨V.xFin, γ, rfl, ⟨V.J, hγ, by simp [gram_xFin], h_pos⟩, rfl⟩⟩
  rintro ⟨x, a, h_poly, ⟨β, -, h_frame, h_pos⟩, h_class⟩ w
  -- The rational matrix `g` that identifies the classes carries `V.J` to the form `β` of `a`.
  obtain ⟨g, hg, hgγ⟩ : ∃ g : GL n E, V.xFin⁻¹ * toFinGL g * x ∈ U 1 ∧ g * a * g⁻¹ = γ :=
    frameClass_eq_iff.1 h_class.symm
  obtain rfl : g.1ᴴ * V.J * g.1 = β := (V.mem_U_one_iff_gram_eq h_frame).1 hg
  -- Conjugation by `g` keeps positivity and turns the polynomial in `γ` into that in `a`.
  have h_conj : SemiconjBy (g.map (Φ w)).1 (a.1.map (Φ w)) (γ.1.1.map (Φ w)) := by
    simp [SemiconjBy, ← hgγ, ← Matrix.map_mul]
  have h_form : (g.1ᴴ * V.J * g.1).map (Φ w) =
      star (g.map (Φ w)).1 * V.J.map (Φ w) * (g.map (Φ w)).1 :=
    map_conjTranspose_mul_mul (Φ w) (by simp) g.1 V.J
  rw [← (g.map (Φ w)).isUnit.posDef_star_left_conjugate_iff, mul_assoc, mul_assoc,
    ← aeval_semiconj h_conj, ← h_poly, ← mul_assoc, ← mul_assoc, ← h_form]
  exact h_pos w

/-- At the infinite place `w` the frame `V.x` carries the form `V.J` to the diagonal matrix of the
signs `s`. -/
lemma gram_map_evalInf (w : InfinitePlace E) :
    (V.x.map (evalInf w)).valᴴ * V.J.map (Φ w) * (V.x.map (evalInf w)).val = signMatrix s := by
  have h_map : (V.x.1ᴴ * V.J.map toAdele * V.x.1).map (evalInf w) = signMatrix s := by
    simp [V.gram_point, stdForm, signMatrix]
  rwa [map_conjTranspose_mul_mul (evalInf w) fun _ ↦ rfl, Matrix.map_map] at h_map

/-- Let `γ` be an elliptic rational point of `V`. For a permutation `σ` take the polynomial with
value `s (σ⁻¹ i)` at the `i`-th eigenvalue of `γ` at `w`. The `σ` for which `V.J` times this
polynomial in `γ` is positive definite are as many as those that fix `s`. -/
lemma card_perm_posDef {γ : U V.J} (hγ : IsEllipticSimilitude 1 γ V.J) (w : InfinitePlace E) :
    Nat.card {σ : Perm n //
      (V.J.map (Φ w) * aeval ((γ : GL n E).val.map (Φ w)) (Lagrange.interpolate univ
        (numberedRoots (Φ w) (γ : GL n E).val.charpoly) fun i : n ↦ s (σ.symm i))).PosDef} =
      #{σ : Perm n | s ∘ σ = s} := by
  classical
  -- In an eigenbasis `k` of `γ` the form is `diagonal d`, and positivity is read off from `d`.
  obtain ⟨k, d, hd, h_pos, h_basis⟩ := exists_eigenbasis_diag_form hγ w 1
  have h_frame : (V.x.map (evalInf w))⁻¹.1ᴴ * signMatrix s * (V.x.map (evalInf w))⁻¹.1 =
      V.J.map (Φ w) := gram_inv_of_gram_eq (V.gram_map_evalInf w)
  -- The form is hermitian and invertible, so the `d i` are real and nonzero; `ε i` is their sign.
  obtain ⟨g, hg⟩ : ∃ g : GL n ℂ, g.1ᴴ * diagonal (fun i ↦ (s i : ℂ)) * g.1 = diagonal d :=
    ⟨_, gram_mul_of_gram_eq h_frame hd⟩
  have hd_unit : IsUnit (diagonal d) := by simp [← hg, Pi.isUnit_iff]
  have hd_herm : (diagonal d)ᴴ = diagonal d := by simp [← hg, Pi.star_def, mul_assoc]
  have hd_im (i : n) : (d i).im = 0 := conj_eq_iff_im.1 (by simpa using congrFun₂ hd_herm i i)
  have hd_re (i : n) : (d i).re ≠ 0 := fun h ↦
    ((isUnit_diagonal.1 hd_unit).apply i).ne_zero (Complex.ext h (hd_im i))
  let ε (i : n) : ℤˣ := if 0 < d i then 1 else -1
  have h_sign (i : n) (u : ℤˣ) : 0 < d i * u ↔ ε i = u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [ε]
    · simp [ε, Complex.lt_def, (hd_re i).le_iff_lt, hd_im i]
  -- By Sylvester's law `ε` is a rearrangement `s ∘ τ` of `s`.
  obtain ⟨k', hk', -⟩ := h_basis ε fun i ↦ (h_sign i _).2 rfl
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm n, ∀ i, s (τ i) = ε i :=
    sylvester_law_of_inertia (gram_mul_of_gram_eq h_frame hk')
  -- `σ` counts on the left iff `s ∘ σ⁻¹ = ε = s ∘ τ`, that is, iff `τ σ` fixes `s`.
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (subtypeEquiv (.mulLeft τ) fun σ ↦ ?_)
  rw [h_pos, σ.surjective.forall]
  simp only [Perm.coe_one, id, eval_interpolate_univ_node, h_sign, symm_apply_apply, ← hτ]
  exact funext_iff.symm

/-- The class of an elliptic rational point `γ` has the signs `s` in as many orders `σ` of the roots
as there are families, indexed by the infinite places, of permutations that fix `s`. -/
lemma card_mem_signedClasses {γ : U V.J} (hγ : IsEllipticSimilitude 1 γ V.J) :
    Nat.card {σ : InfinitePlace E → Perm n // frameClass (V.xFin, (γ : GL n E)) ∈
      signedClasses (γ : GL n E).val.charpoly fun w : InfinitePlace E ↦ s ∘ (σ w).symm} =
      ∏ _ : InfinitePlace E, #{σ : Perm n | s ∘ σ = s} := by
  simp only [V.frameClass_mem_signedClasses_iff hγ, Function.comp_apply]
  -- The condition is one condition on `σ w` for each place `w`.
  rw [← _root_.funext (V.card_perm_posDef hγ), ← Nat.card_pi, ← Nat.card_congr subtypePiEquivPi]

/-- Let the doubled Harish-Chandra parameters `l w` have gap at least `500 n³ + 10 n⁵` and let `z w`
be regular points of the compact torus. The sum over all orders `σ` of the products of the real
orbital integrals of the discrete series kernels is the number of families of permutations that fix
`s` times the product of the conjugate characters of the compact group `U(n)` at the `z w`. The
signs in Harish-Chandra's formula cancel because the number of infinite places is even. -/
lemma sum_prod_integral_dsKernel [Nonempty n] (hE : Even (Core.numInfPlaces E))
    {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ w : InfinitePlace E, (toHCParam s (l w)).HasLargeGap (10 * card n ^ 5))
    (z : InfinitePlace E → n ↪ Circle) :
    ∑ σ : InfinitePlace E → Perm n, ∏ w : InfinitePlace E, ∫ h : USign s,
        (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h) =
      (∏ _ : InfinitePlace E, #{σ : Perm n | s ∘ σ = s} : ℕ) *
        ∏ w : InfinitePlace E,
          star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w))) := by
  let I (w : InfinitePlace E) (σ : Perm n) : ℂ :=
    ∫ h : USign s, (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ) * h)
  let ε : ℂ := (-1) ^ #(Orbital.oppositePairs s)
  have h_place (w : InfinitePlace E) : ε * ∑ σ, I w σ = #{σ : Perm n | s ∘ σ = s} *
      star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w))) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap w)).2 (z w) (z w).injective
  have h_sign : ∏ _ : InfinitePlace E, ε = 1 := by
    rw [prod_const, ← pow_mul]
    exact (hE.mul_left _).neg_one_pow
  calc ∑ σ : InfinitePlace E → Perm n, ∏ w, I w (σ w)
      = ∏ w, ∑ σ, I w σ := (Fintype.prod_sum I).symm
    _ = ∏ w, ε * ∑ σ, I w σ := by rw [prod_mul_distrib, h_sign, one_mul]
    _ = _ := by simp only [h_place, prod_mul_distrib, Nat.cast_prod]

/-- Elliptic terms. Let `E` contain the 5040th roots of unity and have an even number of infinite
places, and let `R` be irreducible with all roots `z w i` on the unit circle. There is a number `c`,
independent of the space, its signs and `l`, such that for all parameters `l` with gap at least
`500 n³ + 10 n⁵` whose kernel is a cusp kernel of order `B ≥ 13 n ^ 3`, the integral over `Γ \ G` of
the terms with characteristic polynomial `R` is `c` times the product of the conjugate characters
of the compact group `U(n)`. -/
theorem exists_geometricSide_singleton_eq [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) [HasPrimitiveRoot5040 E] (hE : Even (Core.numInfPlaces E))
    {R : E[X]} (hR : Irreducible R) {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) R i) :
    ∃ c : ℂ, ∀ {s : n → ℤˣ} (V : Space E n s) {l : InfinitePlace E → n → ℤ}
      (he : IsCuspKernel B (typeKernel l s)),
      ∀ (_h_gap : ∀ w : InfinitePlace E, (toHCParam s (l w)).HasLargeGap (10 * card n ^ 5)),
      V.geometricSide hB he {R} φ =
        c * ∏ w : InfinitePlace E,
          star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w))) := by
  classical
  obtain ⟨c, hc⟩ := exists_tsum_signedClasses_eq hB φ hE hz
  refine ⟨c, fun {s} V l he h_gap ↦ ?_⟩
  let I : FrameClass E n → ℂ := V.classIntegral (typeKernel l s) φ R
  let S (σ : InfinitePlace E → Perm n) : Set (FrameClass E n) :=
    signedClasses R fun w ↦ s ∘ (σ w).symm
  let N : ℕ := ∏ _ : InfinitePlace E, #{σ : Perm n | s ∘ σ = s}
  have hN : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ ↦ card_ne_zero.2 ⟨1, by simp⟩)
  have h_sum : HasSum I (V.geometricSide hB he {R} φ) :=
    V.hasSum_classIntegral hB φ he.decay he.continuous.measurable hR
  -- A class that contributes lies in `S σ` for exactly `N` values of `σ`.
  have h_count (a : FrameClass E n) : ∑ σ, (S σ).indicator I a = N * I a := by
    by_cases ha : I a = 0
    · simp [Set.indicator, ha]
    obtain ⟨γ, rfl, rfl⟩ := V.exists_frameClass_eq_of_classIntegral_ne_zero ha
    have h_ell : IsEllipticSimilitude 1 γ V.J :=
      V.isEllipticSimilitude_of_norm_eq_one hR fun w i ↦ by rw [← hz, Circle.norm_coe]
    have h_card : #{σ | frameClass (V.xFin, γ.1) ∈ S σ} = N := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact V.card_mem_signedClasses h_ell
    simp only [Set.indicator, ← sum_filter, sum_const, nsmul_eq_mul, h_card]
  have h_parts : HasSum (fun a ↦ ∑ σ, (S σ).indicator I a) (∑ σ, ∑' a : S σ, I a) :=
    hasSum_sum fun σ _ ↦ hasSum_subtype_iff_indicator.1
      (h_sum.summable.subtype fun a ↦ a ∈ S σ).hasSum
  refine mul_left_cancel₀ hN ?_
  calc N * V.geometricSide hB he {R} φ
      = ∑ σ, ∑' a : S σ, I a := (h_sum.mul_left _).unique (by simpa only [h_count] using h_parts)
    _ = (∑ σ : InfinitePlace E → Perm n, ∏ w, ∫ h : USign s,
          (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h)) * c := by
        rw [sum_mul]
        exact sum_congr rfl fun σ _ ↦ hc V he σ
    _ = N * (c * ∏ w, star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w)))) := by
        rw [sum_prod_integral_dsKernel hE h_gap z]
        ring

end Space

/-- Comparison of traces. Let the CM field `E` contain the 5040th roots of unity and have an even
number of infinite places, let `V`, `V'` be spaces of rank `n ≥ 2` over `E`, and let `l` be a family
of doubled Harish-Chandra parameters with gap at least `500 n³ + 10 n⁵` for the signs of both;
`typeKernel l s` is the product of their discrete series kernels. Let `K` be a level and `a` an
element of the group algebra of the finite adelic group. Suppose that the test function `a ⋆ 1_K`
is cuspidal at a split place `w`, and that the elements of its support are integral at `w'` with
`0` a simple root of the characteristic polynomial modulo `w'`. Then operators that act as `a` on
the forms of parameter `l` and level `K` on `V` and on `V'` have the same trace. -/
theorem trace_comparison [Nonempty n] [HasPrimitiveRoot5040 E] (hE : Even (Core.numInfPlaces E))
    (hn : 2 ≤ card n) {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ v : InfinitePlace E, (toHCParam s (l v)).HasLargeGap (10 * card n ^ 5))
    (h_gap' : ∀ v : InfinitePlace E, (toHCParam s' (l v)).HasLargeGap (10 * card n ^ 5))
    {K : Subgroup (Gf E n)} [hK : IsLevel K] {a : MonoidAlgebra ℂ (Gf E n)} {w w' : FinPlace E}
    (hw : w.IsSplit) (h_cusp : IsCuspidalAt hw (convIndicator hK.isOpen hK.isCompact a))
    (h_simple : ∀ g : Gf E n, (convIndicator hK.isOpen hK.isCompact a : Gf E n → ℂ) g ≠ 0 →
      HasSimpleZero (g.atPlace w'))
    {T : End ℂ (levelSpace (V.formRep (typeKernel l s)) K)}
    (hT : ∀ y : levelSpace (V.formRep (typeKernel l s)) K,
      (T y).val = (V.formRep (typeKernel l s)).asAlgebraHom a y.val)
    {T' : End ℂ (levelSpace (V'.formRep (typeKernel l s')) K)}
    (hT' : ∀ y : levelSpace (V'.formRep (typeKernel l s')) K,
      (T' y).val = (V'.formRep (typeKernel l s')).asAlgebraHom a y.val) :
    LinearMap.trace ℂ (levelSpace (V.formRep (typeKernel l s)) K) T =
      LinearMap.trace ℂ (levelSpace (V'.formRep (typeKernel l s')) K) T' := by
  -- Up to `vol K` each trace is the geometric side, a sum over characteristic polynomials `R`.
  let φ : TestFunction (Gf E n) := convIndicator hK.isOpen hK.isCompact a
  have hB : 13 * card n ^ 3 ≤ 10 * card n ^ 5 := by
    nlinarith [Nat.mul_le_mul_left (card n ^ 3) (Nat.pow_le_pow_left hn 2)]
  have he : IsCuspKernel (10 * card n ^ 5) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  have he' : IsCuspKernel (10 * card n ^ 5) (typeKernel l s') := isCuspKernel_typeKernel h_gap'
  -- The terms of each polynomial `R` agree: elliptic terms match, the others are zero.
  have h_term (R : E[X]) : V.geometricSide hB he {R} φ = V'.geometricSide hB he' {R} φ := by
    by_cases hR : Irreducible R
    · by_cases h_norm : ∀ (v : InfinitePlace E) (i : n), ‖numberedRoots (Φ v) R i‖ = 1
      · let z (v : InfinitePlace E) : n ↪ Circle :=
          (numberedRoots (Φ v) R).codRestrict _ fun i ↦ mem_sphere_zero_iff_norm.2 (h_norm v i)
        obtain ⟨c, hc⟩ := Space.exists_geometricSide_singleton_eq hB φ hE hR (z := z) fun _ _ ↦ rfl
        rw [hc V he h_gap, hc V' he' h_gap']
      · obtain ⟨v, i, h_root⟩ : ∃ v i, ‖numberedRoots (Φ v) R i‖ ≠ 1 := by simpa using h_norm
        rw [V.geometricSide_singleton_eq_zero_of_norm_ne_one hB φ he hR h_root,
          V'.geometricSide_singleton_eq_zero_of_norm_ne_one hB φ he' hR h_root]
    · rw [V.geometricSide_singleton_eq_zero hB he h_cusp h_simple hR,
        V'.geometricSide_singleton_eq_zero hB he' h_cusp h_simple hR]
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (measureReal_pos_of_isLevel K).ne') ?_
  calc volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ _ T
      = V.geometricSide hB he .univ φ := V.volume_mul_trace_eq hB he hT
    _ = ∑' R : E[X], V.geometricSide hB he {R} φ := (V.hasSum_geometricSide hB he φ).tsum_eq.symm
    _ = ∑' R : E[X], V'.geometricSide hB he' {R} φ := tsum_congr h_term
    _ = V'.geometricSide hB he' .univ φ := (V'.hasSum_geometricSide hB he' φ).tsum_eq
    _ = volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ _ T' :=
        (V'.volume_mul_trace_eq hB he' hT').symm

end New

end

end GrhPort2

-- Lib.Adelic.TraceFormula.CuspidalComparison
section GrhPort3

/-!
# Comparison of traces for a cuspidal test function

The comparison of traces `trace_comparison` asks for a test function that is cuspidal at a split
place `w` and is supported at a second place on elements whose characteristic polynomial has a
simple zero at `0` modulo that place. The second condition is removed here: at an auxiliary split
place `v` the level is cut down to the stabiliser of a line, where `T⁺ = lineHecke` forces the
simple zero and counts the spherical vectors through its determinant (`trace_eq_of_isCuspidalAt`).

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

noncomputable section

namespace New

open NumberField Module LinearMap MonoidAlgebra Filter Variety Fintype

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- An element `a` of the group algebra of the finite adelic group is integral at almost all places
`v`: it is a combination of group elements whose component at `v` lies in
`localIntGL n v = GL_n(O_v)`. -/
lemma eventually_mem_spanOn_atPlace_mem_localIntGL (a : ℂ[Gf E n]) :
    ∀ᶠ v : FinPlace E in cofinite, a ∈ spanOn ℂ {g : Gf E n | g.atPlace v ∈ localIntGL n v} := by
  have h_support : ∀ᶠ v : FinPlace E in cofinite,
      ∀ g ∈ a.coeff.support, g.atPlace v ∈ localIntGL n v :=
    a.coeff.support.eventually_all.2 fun g _ ↦ g.eventually_atPlace_mem_localIntGL
  filter_upwards [h_support] with v hv
  have hv' : (a.coeff.support : Set (Gf E n)) ⊆ {g : Gf E n | g.atPlace v ∈ localIntGL n v} :=
    fun g hg ↦ hv g hg
  exact Submodule.span_mono (Set.image_mono hv') a.mem_span_support_coeff

variable [HasPrimitiveRoot5040 E]

/-- The auxiliary place: let `E` contain the 5040th roots of unity. For an open subgroup `K`, an
element `a` of the group algebra and a place `w`, some split place `v` is neither `w` nor its
conjugate, `K` contains `maxCompactAt n v` (the integral elements that are `1` away from `v` and its
conjugate), and `a` is a combination of elements that are integral at `v`. -/
lemma exists_auxiliary_place {K : Subgroup (Gf E n)} (hK : K.IsOpen) (a : ℂ[Gf E n])
    (w : FinPlace E) :
    ∃ v : FinPlace E, v.IsSplit ∧
      v ∉ Set.conjClosure {w} ∧
      maxCompactAt n v ≤ K ∧
      a ∈ spanOn ℂ {g : Gf E n | g.atPlace v ∈ localIntGL n v} := by
  -- There are infinitely many split places, and the other conditions hold at almost all places.
  have h_split : ∃ᶠ v : FinPlace E in cofinite, v.IsSplit :=
    frequently_prime_q.mono fun _ ↦ isSplit_of_q_prime
  have h_ne : ∀ᶠ v : FinPlace E in cofinite, v ∉ Set.conjClosure {w} :=
    (Set.finite_singleton w).conjClosure.eventually_cofinite_notMem
  exact (h_split.and_eventually (h_ne.and ((eventually_maxCompactAt_le hK).and
    (eventually_mem_spanOn_atPlace_mem_localIntGL a)))).exists

variable [Nonempty n] {s s' : n → ℤˣ}

/-- Comparison of traces without the condition at a second place. Let the CM field `E` contain the
5040th roots of unity and have an even number of infinite places, let `V`, `V'` be hermitian spaces
of rank `N = card n ≥ 2` over `E` with signs `s`, `s'`, and let `l = 2λ` be a doubled Harish-Chandra
parameter whose `toHCParam s (l v)` and `toHCParam s' (l v)` have gap at least `500 N³ + 10 N⁵` at
every infinite place `v` (`HasLargeGap A` means gap `500 N³ + A`). Let `K` be a level (`IsLevel K`,
so `K` is open and compact), let `a` keep the `K`-fixed vectors in every representation
(`universalLevelAlgebra K`), and let the test function `a ⋆ 1_K` (`convIndicator`) be cuspidal at a
split place `w`. Then operators that act as `a` on the forms of parameter `l` and level `K`
(`levelSpace` of `formRep` at `typeKernel l s`, resp. `typeKernel l s'`, which the gap bound makes a
cusp kernel by `isCuspKernel_typeKernel`) on `V` and on `V'` have the same trace. -/
theorem trace_eq_of_isCuspidalAt (hE : Even (Core.numInfPlaces E)) (hn : 2 ≤ card n)
    (V : Space E n s) (V' : Space E n s') {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ v : InfinitePlace E, (toHCParam s (l v)).HasLargeGap (10 * card n ^ 5))
    (h_gap' : ∀ v : InfinitePlace E, (toHCParam s' (l v)).HasLargeGap (10 * card n ^ 5))
    {K : Subgroup (Gf E n)} [hK : IsLevel K] {a : ℂ[Gf E n]} (ha : a ∈ universalLevelAlgebra K)
    {w : FinPlace E} (hw : w.IsSplit)
    (h_cusp : IsCuspidalAt hw (convIndicator hK.isOpen hK.isCompact a))
    {T : End ℂ (levelSpace (V.formRep (typeKernel l s)) K)}
    (hT : ∀ y : levelSpace (V.formRep (typeKernel l s)) K,
      (T y).1 = (V.formRep (typeKernel l s)).asAlgebraHom a y.1)
    {T' : End ℂ (levelSpace (V'.formRep (typeKernel l s')) K)}
    (hT' : ∀ y : levelSpace (V'.formRep (typeKernel l s')) K,
      (T' y).1 = (V'.formRep (typeKernel l s')).asAlgebraHom a y.1) :
    trace ℂ (levelSpace (V.formRep (typeKernel l s)) K) T =
      trace ℂ (levelSpace (V'.formRep (typeKernel l s')) K) T' := by
  -- Cut the level at an auxiliary split place `v` down to the stabiliser of a line. There the
  -- positive powers of `T⁺ = lineHecke v i` make `0` a simple root modulo `v` of the
  -- characteristic polynomial on the support, so `trace_comparison` applies.
  obtain ⟨v, hv, hv_ne, h_max, h_int⟩ := exists_auxiliary_place hK.isOpen a w
  obtain ⟨i⟩ : Nonempty n := inferInstance
  let K' : OpenSubgroup (Gf E n) := ⟨cutLevel K v (lineStabilizer v i), IsLevel.isOpen⟩
  have : Module.Finite ℂ (levelSpace (V.formRep (typeKernel l s)) K'.1) :=
    V.finite_levelSpace (isCuspKernel_typeKernel h_gap) K'
  have : Module.Finite ℂ (levelSpace (V'.formRep (typeKernel l s')) K'.1) :=
    V'.finite_levelSpace (isCuspKernel_typeKernel h_gap') K'
  refine trace_eq_of_trace_cutLevel_eq hv h_max i V.inner_formRep V'.inner_formRep ha h_int
    (fun j m S S' hS hS' ↦ ?_) hT hT'
  refine trace_comparison hE hn V V' h_gap h_gap' (w' := v) hw ?_ (fun g hg ↦ ?_) hS hS'
  · -- Cuspidality at `w` survives the cut at `v` and convolution on the left.
    obtain ⟨h_ne, h_star_ne⟩ : v ≠ w ∧ star v ≠ w := not_or.1 hv_ne
    rw [pow_succ a, mapDomain_mul, ← mul_assoc]
    exact (h_cusp.convIndicator_offPlace hv h_ne h_star_ne h_max h_int).convIndicator_mul _
  · -- At `v` an element of the support is `x * k` with `k` in the stabiliser of a line and `x` in
    -- a set that carries the positive powers of `T⁺` and on which `x * k` has a simple zero.
    obtain ⟨x, hx, k, hk, h_eq⟩ : ∃ x ∈ {x : GL n (LocField v) |
        ∀ k ∈ lineStabilizer v i, HasSimpleZero (x * k)},
        ∃ k ∈ lineStabilizer v i, g.atPlace v = x * k :=
      exists_atPlace_eq_of_convIndicator_ne_zero hv
        (lineHecke_pow_mem_spanOn v i m.succ_pos) (a ^ (j + 1)) hg
    rw [h_eq]
    exact hx k hk

end New

end

end GrhPort3

-- Lib.Adelic.TraceFormula.CuspidalType
section GrhPort4

/-!
# An irreducible label in a tuple gives a cuspidal test function

Green's class function of a monic irreducible polynomial is cuspidal: over a finite field, it has
mean zero on the unipotent radical of every proper parabolic subgroup of `GL_n` that is cut out by
coordinates. If the polynomial is a label of degree `n` (so its constant term is nonzero), it
follows that the coefficients of its idempotent have sum zero over each coset of such a radical.
Inflated to the finite adelic group, the idempotent of a tuple of polynomials, one of which is an
irreducible label, gives a test function that is cuspidal at the place of that member.

Notions from other files:
* `labelChar θ c` is the class function of Green that belongs to the polynomial `c` and the
  multiplicative character `θ`, here always the chosen `faithfulChar k`; `labelIdem n c`
  is its idempotent in the group algebra of `GL_n`, and `tupleIdem n c` the tensor product of these.
* `radicalHom` at the projector `p` on a set `T` of coordinates sends `Z` to the element
  `1 + p Z (1-p)` of the unipotent radical of the parabolic subgroup of `T`. Sums over the radical
  are taken over all matrices `Z`, so that every element is counted equally often.
* `levelOf w ⊥` is the kernel of the reduction `stdLevel.reduceFamily w` of `stdLevel E n`, the
  maximal compact subgroup of the finite adelic unitary group `Gf E n`, at the places `w i`;
  `liftResidue` is a section of that reduction.
* `convIndicator _ _ a` is the convolution of `a` with the indicator of an open compact subgroup,
  and `IsCuspidalAt _ φ` says that all translates of `φ` have sum zero over the cosets of the proper
  radicals at a split place.

## Relation to the literature

The finite-field input is part of Green's theory of the characters of `GL_n(F_q)`; see
`Lib.LocalGL.Green.TauFunctions`.
-/

open NumberField MonoidAlgebra Matrix Multiplicative Finset Polynomial

namespace New

section FiniteField

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] [Finite k]

/-- For a set `T` of coordinates, the block of a matrix with rows in `T` and columns outside `T`,
as a linear map. -/
noncomputable def upperRightBlock (T : Finset n) :
    Matrix n n k →+ (({i // i ∉ T} → k) →ₗ[k] ({i // ¬i ∉ T} → k)) :=
  AddMonoidHom.mk' (fun Z : Matrix n n k ↦ toLin' (Z.submatrix Subtype.val Subtype.val))
    fun Y Z : Matrix n n k ↦ by simp [submatrix_add]

omit [Finite k] in
/-- Every linear map from the coordinates outside `T` to those in `T` is the upper right block of
some matrix. -/
lemma upperRightBlock_surjective (T : Finset n) :
    Function.Surjective (upperRightBlock (k := k) T) := by
  intro X
  let Z : Matrix n n k := of fun i j ↦
    if h : ¬i ∉ T ∧ j ∉ T then LinearMap.toMatrix' X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have h_block : Z.submatrix Subtype.val Subtype.val = LinearMap.toMatrix' X := by
    ext i j; simp [Z, i.2, j.2]
  exact ⟨Z, by simp [upperRightBlock, h_block]⟩

omit [Finite k] in
/-- The element `radicalHom _ (ofAdd Z)` of the radical of `T` has the similarity class of the block
triangular endomorphism with identity blocks on the diagonal and the upper right block of `Z` off
it. -/
lemma simClassOf_radicalHom (T : Finset n) (Z : Matrix n n k) :
    simClassOf (toLin' (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)).1) =
      simClassOf (blockTriangularEnd 1 1 (upperRightBlock T Z)) := by
  let e : {i // i ∉ T} ⊕ {i // ¬i ∉ T} ≃ n := Equiv.sumCompl (· ∉ T)
  have h_entry (i j : n) : (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)).1 i j =
      (1 : Matrix n n k) i j + if i ∈ T ∧ j ∉ T then Z i j else 0 := by
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
      simp [coe_radicalHom, coordProjector, mul_sub, hi, hj]
  have h_blocks : (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)).1.submatrix e e =
      fromBlocks 1 0 (Z.submatrix Subtype.val Subtype.val) 1 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · simp [e, h_entry, Matrix.one_apply, Subtype.ext_iff, hi]
    · have hn : i ≠ j := fun hij ↦ hj (hij ▸ hi)
      simp [e, h_entry, Matrix.one_apply, hi, hn]
    · have hn : i ≠ j := fun hij ↦ hi (hij.symm ▸ hj)
      simp [e, h_entry, Matrix.one_apply, not_not.mp hi, hj, hn]
    · simp [e, h_entry, Matrix.one_apply, Subtype.ext_iff, not_not.mp hj]
  rw [← simClassOf_submatrix e, h_blocks]
  -- splitting a vector into its coordinates outside and in `T` intertwines the two endomorphisms
  refine simClassOf_eq_iff.2
    ⟨LinearEquiv.sumArrowLequivProdArrow _ _ k k, fun x ↦ Prod.ext ?_ ?_⟩
  all_goals
    ext i
    simp [fromBlocks_mulVec, upperRightBlock, Function.comp_def,
      LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

/-- A function of the upper right block of a matrix has the same mean over all matrices as over all
linear maps. -/
lemma finMean_comp_upperRightBlock (T : Finset n)
    (f : (({i // i ∉ T} → k) →ₗ[k] ({i // ¬i ∉ T} → k)) → ℂ) :
    finMean (fun Z : Matrix n n k ↦ f (upperRightBlock T Z)) = finMean f :=
  finMean_comp_surjective (upperRightBlock T) (upperRightBlock_surjective T) f

/-- For a monic irreducible polynomial `c` over a finite field and a set `T` of coordinates that is
neither empty nor everything, Green's class function `labelChar (faithfulChar k) c` of `c`,
evaluated on `GL n k`, has mean zero on the unipotent radical of the parabolic subgroup of `T`
(the range of `radicalHom`). -/
lemma finMean_labelChar_radicalHom {c : k[X]} (hc_monic : c.Monic) (hc_irr : Irreducible c)
    {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) :
    finMean (fun Z : Matrix n n k ↦ (labelChar (faithfulChar k) c).evalGL
      (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z))) = 0 := by
  let V : Type := {i // ¬i ∉ T} → k
  let W : Type := {i // i ∉ T} → k
  let χ : Hall k := greenTau (faithfulChar k) c
  let f : (W →ₗ[k] V) → ℂ := fun X ↦ χ (simClassOf (blockTriangularEnd 1 1 X))
  have hV : Module.finrank k V ≠ 0 := by simpa [V] using hT_empty
  have hW : Module.finrank k W ≠ 0 := by
    simpa [W, Nat.sub_eq_zero_iff_le, card_lt_iff_ne_univ] using hT_univ
  calc _ = finMean fun Z : Matrix n n k ↦ f (upperRightBlock T Z) := by
        simp [f, χ, labelChar_eq_greenTau _ hc_irr hc_monic, Hall.evalGL, simClassOf_radicalHom]
    _ = χ.blockAverage (simClassOf (1 : Module.End k V)) (simClassOf (1 : Module.End k W)) :=
      (finMean_comp_upperRightBlock T f).trans (Hall.blockAverage_simClassOf χ 1 1).symm
    _ = 0 := by apply isCuspidal_greenTau <;> rwa [dim_simClassOf]

/-- For a finite field `k`, let `c` be an irreducible label of degree `card n` (a monic squarefree
polynomial of that degree with nonzero constant term), and let `labelIdem n c` be the idempotent
e_c = ∑ (Ξ_c(1)/|G|)·conj Ξ_c(g)·g of the complex group algebra ℂ[G], G = GL_n(k), where Ξ_c is the
character attached to `c`. For a proper nonempty set `T` of coordinates, let ε be the coordinate
projector onto `T`; the elements `1 + ε Z (1 - ε)` form the unipotent radical of the parabolic
subgroup keeping the span of the coordinates in `T`. Then for all `y z : GL n k`, the coefficients
of e_c at `y (1 + ε Z (1 - ε)) z` sum to zero as `Z` runs over all `n × n` matrices. -/
lemma sum_coeff_labelIdem_radicalHom {c : k[X]} (hc : IsLabel (Fintype.card n) c)
    (hc_irr : Irreducible c) {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) (y z : GL n k) :
    ∑ᶠ Z : Matrix n n k,
      (labelIdem n c).coeff (y * (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * z)) =
        0 := by
  let _ : Fintype (Matrix n n k) := .ofFinite _
  let χ : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  let U : Multiplicative (Matrix n n k) →* GL n k := radicalHom (isIdempotentElem_coordProjector T)
  -- The radical fixes no nonzero vector of the representation with character `χ`, so `χ` has sum
  -- zero over each coset.
  have h_mean : finMean (χ ∘ U *
      (Representation.trivial ℂ (Multiplicative (Matrix n n k)) ℂ).character) = 0 := by
    have h_triv : (Representation.trivial ℂ (Multiplicative (Matrix n n k)) ℂ).character = 1 := by
      ext Z; simp [Representation.character, Representation.trivial]
    rw [h_triv, mul_one]
    obtain ⟨hc_monic, -⟩ := hc
    exact finMean_labelChar_radicalHom hc_monic hc_irr hT_empty hT_univ
  have h_sum : ∑ Z : Matrix n n k, χ (U (ofAdd Z) * (z * y)) = 0 := by
    obtain ⟨h_char, -⟩ : IsIrreducibleChar χ := hc.isIrreducibleChar_labelChar (faithfulChar k)
    have h_elem : (Representation.trivial ℂ (Multiplicative (Matrix n n k)) ℂ).asAlgebraHom
        (groupAlgElem fun Z : Multiplicative (Matrix n n k) ↦ χ (U Z * (z * y))) = 0 :=
      h_char.asAlgebraHom_groupAlgElem_eq_zero U (z * y) h_mean
    -- the trivial representation sends a group algebra element to the sum of its coefficients
    simpa [asAlgebraHom_eq_sum, ← ofAdd.sum_comp] using LinearMap.congr_fun h_elem 1
  -- The coefficients are a multiple of the conjugate character, which is a class function.
  have h_coeff (u : GL n k) : (labelIdem n c).coeff (y * (u * z)) =
      χ 1 / Nat.card (GL n k) * starRingEnd ℂ (χ (u * (z * y))) := by
    have h_conj : χ (y * (u * z)) = χ (u * (z * y)) := by
      rw [show y * (u * z) = y * (u * (z * y)) * y⁻¹ by group]
      exact isClassFunction_evalGL _ y
    simp [← h_conj, labelIdem, hc, χ, groupAlgElem]
  calc ∑ᶠ Z : Matrix n n k, (labelIdem n c).coeff (y * (U (ofAdd Z) * z))
      = χ 1 / Nat.card (GL n k) *
          starRingEnd ℂ (∑ Z : Matrix n n k, χ (U (ofAdd Z) * (z * y))) := by
        simp only [finsum_eq_sum_of_fintype, h_coeff, map_sum, mul_sum]
    _ = 0 := by simp [h_sum]

end FiniteField

variable {E n ι : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : ι → FinPlace E} [Fintype ι]

omit [Fintype ι] in
lemma coe_mem_levelOf_bot {k : stdLevel E n} :
    k.1 ∈ levelOf w ⊥ ↔ stdLevel.reduceFamily w k = 1 := by
  rw [mem_levelOf, exists_prop_of_true k.2, Subgroup.mem_bot]

/-- For places `w i`, none conjugate to another or to itself, lift an element `a` of the group
algebra of their finite groups by `liftResidue` and convolve it with the indicator of `levelOf w ⊥`.
On the maximal compact subgroup, this test function is the coefficient function of `a`, composed
with reduction. -/
lemma convIndicator_mapDomain_liftResidue [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    (a : ℂ[∀ i : ι, GL n (ResField (w i))]) (k : stdLevel E n) :
    (convIndicator hK_open hK_compact
      (mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1) a)).1 k.1 =
      a.coeff (stdLevel.reduceFamily w k) := by
  classical
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp [mapDomain_add, ha, hb]
  | single s c =>
    have h_iff : (liftResidue s).1⁻¹ * k.1 ∈ levelOf w ⊥ ↔ s = stdLevel.reduceFamily w k := by
      rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, coe_mem_levelOf_bot, map_mul, map_inv,
        reduceFamily_liftResidue, inv_mul_eq_one]
    simp [convIndicator_single, Finsupp.single_apply, h_iff]

/-- For places `w i`, none conjugate to another or to itself, the test function `convIndicator` of
an element of the group algebra of their finite groups, lifted by the section `liftResidue` of
reduction and convolved with the indicator of `levelOf w ⊥`, vanishes off the maximal compact
subgroup `stdLevel E n`. -/
lemma convIndicator_mapDomain_liftResidue_of_notMem [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    (a : ℂ[∀ i : ι, GL n (ResField (w i))]) {g : Gf E n} (hg : g ∉ stdLevel E n) :
    (convIndicator hK_open hK_compact
      (mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1) a)).1 g = 0 := by
  classical
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, ha, hb]
  | single s c =>
    have h_notMem : (liftResidue s).1⁻¹ * g ∉ levelOf w ⊥ := fun h_mem ↦
      hg (((stdLevel E n).mul_mem_cancel_left (inv_mem (liftResidue s).2)).1
        (levelOf_le_stdLevel h_mem))
    rw [mapDomain_single, convIndicator_single, ite_eq_right h_notMem]

variable [DecidableEq ι]

/-- Let `c` be a tuple of polynomials over finite fields `k i` whose member at `x` is an irreducible
label of degree `card n` (monic, squarefree, nonzero constant term), and `T` a proper nonempty set
of coordinates. Then the coefficients of `tupleIdem n c`, the tensor product of the idempotents of
the `c i`, have sum zero over each coset of the radical of `T` in the factor at `x`. -/
lemma sum_coeff_tupleIdem_radicalHom {k : ι → Type} [∀ i : ι, Field (k i)]
    [∀ i : ι, Finite (k i)] {c : ∀ i : ι, (k i)[X]} {x : ι}
    (hc : IsLabel (Fintype.card n) (c x)) (hc_irr : Irreducible (c x))
    {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ)
    (s : ∀ i : ι, GL n (k i)) (t : GL n (k x)) :
    ∑ᶠ Z : Matrix n n (k x), (tupleIdem n c).coeff
      (s * Pi.mulSingle x (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * t)) = 0 := by
  -- The coefficient is a product over `ι`, and only the factor at `x` depends on `Z`.
  have h_coeff (u : GL n (k x)) : (tupleIdem n c).coeff (s * Pi.mulSingle x u) =
      (labelIdem n (c x)).coeff (s x * u) * ∏ i ∈ {x}ᶜ, (labelIdem n (c i)).coeff (s i) := by
    have h_prod : (tupleIdem n c).coeff (s * Pi.mulSingle x u) = ∏ i : ι,
        (labelIdem n (c i)).coeff (s i * Pi.mulSingle (M := fun i : ι ↦ GL n (k i)) x u i) := by
      simp [tupleIdem]
    rw [h_prod, Fintype.prod_eq_mul_prod_compl x, Pi.mulSingle_eq_same]
    exact congrArg _ (prod_congr rfl fun i hi ↦ by
      simp_all [Pi.mulSingle_eq_of_ne])
  simp only [h_coeff]
  rw [← finsum_mul, sum_coeff_labelIdem_radicalHom hc hc_irr hT_empty hT_univ, zero_mul]

/-- Let `w` be a family of places, none conjugate to another or to itself, and `c` a tuple of
polynomials over their residue fields whose member at `x` is an irreducible label of degree
`card n`. Then for every element `b` of the group algebra of the finite adelic unitary group, the
product of `b` with the lift of `tupleIdem n c` by `liftResidue`, convolved with the indicator of
the kernel `levelOf w ⊥` of reduction, gives a test function that is cuspidal at the split place
`w x` (`IsCuspidalAt`: the translates have sum zero over each coset of each proper radical). -/
theorem isCuspidalAt_convIndicator_tupleIdem [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {c : ∀ i : ι, (ResField (w i))[X]} {x : ι}
    (hc : IsLabel (Fintype.card n) (c x)) (hc_irr : Irreducible (c x)) (b : ℂ[Gf E n]) :
    IsCuspidalAt (hw.star_ne x x) (convIndicator hK_open hK_compact
      (b * mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1)
        (tupleIdem n c))) := by
  -- Left convolution by `b` preserves cuspidality, so it suffices to treat the lifted idempotent.
  refine IsCuspidalAt.convIndicator_mul ?_ b
  intro T hT_empty hT_univ t lift h_lift g
  let u (Z : Matrix n n (ResField (w x))) : stdLevel E n :=
    ⟨ofSplitPlace (hw.star_ne x x) (lift Z), (ofSplitPlace_mem_stdLevel _ _).2 (lift Z).2⟩
  by_cases hg : g ∈ stdLevel E n
  · -- On the maximal compact subgroup the sum is that of the coefficients of the idempotent.
    lift g to stdLevel E n using hg
    have h_red (Z : Matrix n n (ResField (w x))) : stdLevel.reduceFamily w (g * u Z) =
        stdLevel.reduceFamily w g *
          Pi.mulSingle x (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * t) := by
      rw [map_mul, ← h_lift, ← reduceFamily_ofSplitPlace x (lift Z)]
    calc ∑ᶠ Z : Matrix n n (ResField (w x)), (convIndicator hK_open hK_compact
            (mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1)
              (tupleIdem n c))).1 (g * u Z : stdLevel E n)
        = ∑ᶠ Z : Matrix n n (ResField (w x)), (tupleIdem n c).coeff (stdLevel.reduceFamily w g *
            Pi.mulSingle x (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * t)) :=
          finsum_congr fun Z ↦ by rw [convIndicator_mapDomain_liftResidue, h_red]
      _ = 0 := sum_coeff_tupleIdem_radicalHom hc hc_irr hT_empty hT_univ (stdLevel.reduceFamily w g)
        t
  · exact finsum_eq_zero_of_forall_eq_zero fun Z ↦ convIndicator_mapDomain_liftResidue_of_notMem _
      fun h_mem ↦ hg (((stdLevel E n).mul_mem_cancel_right (u Z).2).1 h_mem)

end New

end GrhPort4
