module

public import Lib.Analytic.EntireLFunction
public import New.Reduction.Data.AdmissibleData
public import Lib.General.Algebra.FittingIdealsAndLengths
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.NumberTheory.PadicLimitsValuation
public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Lib.GaloisRep.BaseChange.CommutingHeckeFamilies

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
section GrhPort0

/-!
# Growth of Dirichlet L-functions near the line `re s = 1`

Let `χ` be a character modulo `N`, and let `𝖿_χ(s)` (`regularL χ s`) be `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. Partial summation gives `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in
`re s ≥ 1 / 2`, and the three-lines theorem improves this to `|𝖿_χ(s)| ≤ l²` for `re s ≥ 1 - 1 / l`
and `|s| ≤ 3 e^l`, whenever `l ≥ 10¹⁰` and `N ≤ e^l`.

Notions from other files:
* `entireL χ`: the entire function equal to `L(s, χ)` if `χ` is not principal, and to the
  continuation of `(s - 1) L(s, χ)` if it is.

## Relation to the literature

Known result: the bound `L(s, χ) ≪ log (N |s|)` near `re s = 1` and away from the pole. It is proved
here for `𝖿_χ` and with a square in place of the first power. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Lemma 10.15.
-/

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
  HadamardThreeLines
open scoped Classical

namespace New

section Transform

variable {r : ℝ → ℂ} {C : ℝ} {s : ℂ}

/-- If `|r| ≤ C` on `(1, ∞)`, then the integrand of `∫₁^∞ r(t) t ^ (-s - 1) dt` is dominated by
`C t ^ (-re s - 1)`. -/
lemma norm_mul_cpow_neg_add_one_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) {t : ℝ} (ht : 1 < t) :
    ‖r t * t ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (h_bound t ht) (by positivity)

/-- For a bounded measurable `r`, the integral `∫₁^∞ r(t) t ^ (-s - 1) dt` converges in
`re s > 0`. -/
lemma integrableOn_mul_cpow_of_bounded (hr : Measurable r) (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C)
    (hs : 0 < s.re) : IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(s + 1))) (Ioi 1) := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  exact ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)

/-- If `|r| ≤ C` on `(1, ∞)`, then `|∫₁^∞ r(t) t ^ (-s - 1) dt| ≤ C / re s` for `re s > 0`. -/
lemma norm_integral_mul_cpow_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(s + 1))‖ ≤ C / s.re := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)
    _ = C / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt h_exp one_pos, Real.one_rpow, neg_add,
        neg_add_cancel_right, neg_div_neg_eq, mul_one_div]

/-- For a bounded measurable `r`, the integral `∫₁^∞ r(t) t ^ (-s - 1) dt` is holomorphic in
`re s > 0`. -/
lemma differentiableAt_integral_mul_cpow (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(z + 1))) s := by
  -- The integral is the Mellin transform at `-z` of `r` cut off below `1`. This function is
  -- bounded and vanishes near `0`, so its transform is holomorphic to the left of `0`.
  let f : ℝ → ℂ := (Ioi 1).indicator r
  have h_mellin (z : ℂ) : ∫ t in Ioi (1 : ℝ), r t * t ^ (-(z + 1)) = mellin f (-z) := by
    rw [mellin, ← inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      ← setIntegral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_comm, sub_eq_add_neg, add_comm]
  have f_bound (t : ℝ) : ‖f t‖ ≤ |C| := by
    by_cases ht : 1 < t <;> simp [f, ht, (h_bound t _).trans (le_abs_self C)]
  have f_loc : LocallyIntegrable f :=
    (locallyIntegrable_const |C|).mono (hr.indicator measurableSet_Ioi).aestronglyMeasurable
      (.of_forall fun t ↦ by simpa using f_bound t)
  have f_top : f =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    .of_bound |C| (.of_forall fun t ↦ by simpa using f_bound t)
  have f_bot : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t (ht : t < 1)
    simp [f, ht.le]
  simp only [h_mellin]
  exact (mellin_differentiableAt_of_isBigO_rpow (f_loc.locallyIntegrableOn _) f_top
    (by simpa : (-s).re < 0) f_bot (by simp)).comp s differentiableAt_id.neg

end Transform

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

/-- The mean value of a Dirichlet character over the classes modulo `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

/-- The mean value of a Dirichlet character has absolute value at most `1`. -/
lemma norm_charMean_le_one : ‖charMean χ‖ ≤ 1 := by
  have h_sum : ‖∑ a : ZMod N, χ a‖ ≤ N := by
    simpa using norm_sum_le_of_le Finset.univ fun a _ ↦ χ.norm_le_one a
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ h_sum N.cast_nonneg

/-- The mean value of a nonprincipal Dirichlet character is `0`. -/
lemma charMean_eq_zero (hχ : χ ≠ 1) : charMean χ = 0 := by
  rw [charMean, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]

/-- A sum of `χ` over `N` consecutive integers is `N` times the mean value `charMean χ` of `χ`,
that is, the sum over all classes modulo `N`. -/
lemma sum_range_char_add (M : ℕ) :
    ∑ n ∈ Finset.range N, χ (M + n : ℕ) = N * charMean χ := by
  rw [charMean, mul_div_cancel₀ _ (NeZero.natCast_ne N ℂ),
    ← Equiv.sum_comp (Equiv.addLeft (M : ZMod N))]
  -- `n ↦ n mod N` is a bijection from `{0, …, N - 1}` to `ZMod N`.
  have val_natCast : ∀ n ∈ Finset.range N, (n : ZMod N).val = n :=
    fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
  exact Finset.sum_nbij' (fun n ↦ (n : ZMod N)) ZMod.val (by simp) (by simp [ZMod.val_lt])
    val_natCast (fun a _ ↦ ZMod.natCast_zmod_val a) (by simp)

/-- The sum of the values of `χ` up to `x` differs from `x` times the mean value `charMean χ` by at
most `2 N`. -/
lemma norm_sum_char_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x‖ ≤ 2 * N := by
  -- The sums `S M` of `χ` less its mean have period `N`, so fewer than `N` terms count.
  let S (M : ℕ) : ℂ := ∑ n ∈ Finset.range M, (χ (1 + n : ℕ) - charMean χ)
  have S_periodic : Function.Periodic S N := by
    intro M
    -- The `N` terms by which `S (M + N)` exceeds `S M` add up to `0`.
    simp only [S, Finset.sum_range_add, add_eq_left, ← add_assoc]
    rw [Finset.sum_sub_distrib, sum_range_char_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_self]
  have S_le (M : ℕ) : ‖S M‖ ≤ 2 * M := by
    have term_le (n : ℕ) : ‖χ (1 + n : ℕ) - charMean χ‖ ≤ 2 :=
      (norm_sub_le_of_le (χ.norm_le_one _) (norm_charMean_le_one χ)).trans_eq one_add_one_eq_two
    exact (norm_sum_le_of_le (Finset.range M) fun n _ ↦ term_le n).trans_eq (by simp [mul_comm])
  have h_mod : ((⌊x⌋₊ % N : ℕ) : ℝ) + 1 ≤ N := mod_cast Nat.mod_lt _ (NeZero.pos N)
  have h_split : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x =
      S ⌊x⌋₊ - charMean χ * (x - ⌊x⌋₊ : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [S, Finset.sum_sub_distrib]
    ring
  calc
    _ ≤ ‖S (⌊x⌋₊ % N)‖ + ‖charMean χ‖ * |x - ⌊x⌋₊| := by
      rw [h_split, S_periodic.map_mod_nat, ← Real.norm_eq_abs, ← norm_real, ← norm_mul]
      exact norm_sub_le _ _
    _ ≤ 2 * (⌊x⌋₊ % N : ℕ) + 1 * 1 := by
      gcongr
      exacts [S_le _, norm_charMean_le_one χ, Nat.abs_sub_floor_le hx]
    _ ≤ 2 * N := by linarith

omit [NeZero N] in
/-- If `re s ≥ 1 + 1 / A` with `A > 0`, then `|L(s, χ)| ≤ 1 + A`, since the Dirichlet series of
`χ` is dominated by `ζ(re s)`. -/
lemma norm_LSeries_char_le {A : ℝ} (hA : 0 < A) (hs : 1 + 1 / A ≤ s.re) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 1 + A := by
  have hs_one : 1 < s.re := by linarith [one_div_pos.2 hA]
  have h_summable : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re :=
    Real.summable_one_div_nat_rpow.2 hs_one
  have term_le (n : ℕ) : ‖LSeries.term (χ ·) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  -- `ζ(σ) - 1 / (σ - 1) = 1 - σ T` with `T ≥ 0`
  have zeta_le : ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re ≤ 1 + 1 / (s.re - 1) := by
    have h_nonneg : 0 ≤ s.re * ZetaAsymptotics.termTSum s.re :=
      mul_nonneg (by linarith) (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
    linarith [ZetaAsymptotics.zeta_limit_aux1 hs_one]
  calc
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := tsum_of_norm_bounded h_summable.hasSum term_le
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re := by
      rw [h_summable.tsum_eq_zero_add]
      simp [Real.zero_rpow (one_pos.trans hs_one).ne']
    _ ≤ 1 + 1 / (s.re - 1) := zeta_le
    _ ≤ 1 + A := by linarith [(one_div_le hA (sub_pos.2 hs_one)).1 (by linarith)]

/-- `𝖿_χ(s)` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. The entire function `entireL χ`
has the factor `s - 1` in that case; dividing by `s` keeps the size of `L(s, χ)` for large `|s|`. -/
def regularL (s : ℂ) : ℂ := entireL χ s / if χ = 1 then s else 1

/-- `𝖿_χ` (`regularL χ`: `L(s, χ)`, times `(s - 1) / s` if `χ` is principal) is holomorphic in
`re s > 0`. -/
lemma differentiableAt_regularL (hs : 0 < s.re) : DifferentiableAt ℂ (regularL χ) s := by
  have h_denom_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if χ = 1 then z else 1) s := by
    split_ifs <;> fun_prop
  have h_denom_ne : (if χ = 1 then s else 1) ≠ 0 := by
    split_ifs
    exacts [ne_zero_of_re_pos hs, one_ne_zero]
  exact (analyticAt_entireL χ s).differentiableAt.div h_denom_diff h_denom_ne

/-- In `re s > 1` the regularised function `𝖿_χ` (`regularL χ`) is `L(s, χ) (s - δ) / s`, with
`δ = 1` if `χ` is principal and `δ = 0` otherwise. -/
lemma regularL_eq (hs : 1 < s.re) :
    regularL χ s = LSeries (fun n : ℕ ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs_zero : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [regularL, entireL, ← χ.LFunction_eq_LSeries hs]
  split_ifs with hχ
  · rw [hχ, LFunctionTrivChar₁, Function.update_of_ne (ne_of_apply_ne re hs.ne')]
    ring
  · field

/-- `|s - δ| ≤ |s|` in `re s ≥ 1 / 2`, where `δ` is `1` or `0` as the proposition `p` holds or
not (in the uses, `p` says that a character is principal). -/
lemma norm_sub_ite_le {p : Prop} [Decidable p] (hs : 1 / 2 ≤ s.re) :
    ‖s - if p then 1 else 0‖ ≤ ‖s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  split_ifs
  · simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
    -- For `δ = 1` this is `(re s - 1)² ≤ (re s)²`.
    linarith
  · simp

/-- Partial summation: `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in `re s ≥ 1 / 2`, where `𝖿_χ` (`regularL χ`) is
`L(s, χ)`, times `(s - 1) / s` if `χ` is principal, and `N` is the modulus of `χ`. -/
lemma norm_regularL_le_linear (hs : 1 / 2 ≤ s.re) : ‖regularL χ s‖ ≤ 1 + 4 * N * ‖s‖ := by
  -- Write `∑_{n ≤ t} χ(n) = κ t + r(t)` with `|r| ≤ 2 N`. Then `𝖿_χ = κ + (s - δ) Φ`, where
  -- `Φ(s) = ∫₁^∞ r(t) t ^ (-s - 1) dt`, first in `re s > 1` and then, by the identity theorem,
  -- in `re s > 0`.
  let κ : ℂ := charMean χ
  let δ : ℂ := if χ = 1 then 1 else 0
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * t ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 2 * N := norm_sum_char_sub_le χ (by linarith)
  have series_eq (z : ℂ) (hz : 1 < z.re) :
      LSeries (fun n : ℕ ↦ χ n) z = z * (Φ z + κ / (z - 1)) := by
    have h_exp : (-z).re < -1 := by simpa
    have h_sum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
        fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ) := by
      refine isBigO_of_le _ fun M ↦ ?_
      have sum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ M := by
        simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ ↦ χ.norm_le_one n
      simpa [abs_of_nonneg, Finset.sum_nonneg] using sum_le
    have h_main : κ / (z - 1) = ∫ t in Ioi (1 : ℝ), κ * t ^ (-z) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow,
        neg_add_eq_sub, ← neg_sub z, neg_div_neg_eq, mul_one_div]
    have h_int_r : IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(z + 1))) (Ioi 1) :=
      integrableOn_mul_cpow_of_bounded r_meas r_le (by linarith)
    have h_int_main : IntegrableOn (fun t : ℝ ↦ κ * t ^ (-z)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt h_exp one_pos).const_mul κ
    rw [LSeries_eq_mul_integral' _ zero_le_one hz h_sum, h_main,
      ← integral_add h_int_r h_int_main]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans ht).ne'
    simp only [r, neg_add, cpow_add _ _ ht_ne, cpow_neg_one]
    field
  have far_right (z : ℂ) (hz : 1 < z.re) : regularL χ z = κ + Φ z * (z - δ) := by
    have hz_one : z - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hz)
    rw [regularL_eq χ hz, series_eq z hz, mul_div_cancel_left₀ _ (ne_zero_of_re_pos (by linarith))]
    by_cases hχ : χ = 1
    · simp only [δ, ite_eq_left hχ]
      field
    · simp [δ, κ, ite_eq_right hχ, charMean_eq_zero χ hχ]
  have identity : EqOn (regularL χ) (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} := by
    have analytic {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z) :
        AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ (hF z hz).differentiableWithinAt) (isOpen_re_gt 0)
    have h_right : AnalyticOnNhd ℂ (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} :=
      analytic fun z hz ↦
        ((differentiableAt_integral_mul_cpow r_meas r_le hz).mul (by fun_prop)).const_add κ
    have h_near_two : regularL χ =ᶠ[𝓝 2] fun z ↦ κ + Φ z * (z - δ) :=
      eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right
    exact (analytic fun z ↦ differentiableAt_regularL χ).eqOn_of_preconnected_of_eventuallyEq
      h_right (convex_halfSpace_re_gt 0).isPreconnected (by simp) h_near_two
  have hs_pos : 0 < s.re := by linarith
  calc
    ‖regularL χ s‖ ≤ ‖κ‖ + ‖Φ s‖ * ‖s - δ‖ := by
      rw [identity hs_pos, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 + 2 * N / s.re * ‖s‖ := by
      gcongr
      exacts [norm_charMean_le_one χ, norm_integral_mul_cpow_le r_le hs_pos, norm_sub_ite_le hs]
    _ ≤ 1 + 2 * N / (1 / 2) * ‖s‖ := by gcongr
    _ = 1 + 4 * N * ‖s‖ := by ring

/-- For `l ≥ 1` and `re s > 1`, at distance at least `1 / l` from `1` if `χ` is principal, we have
`|L(s, χ)| ≤ 2 l |𝖿_χ(s)|`, where `𝖿_χ` (`regularL χ`) is `L(s, χ)`, times `(s - 1) / s` if `χ` is
principal. -/
lemma norm_LSeries_le_mul_norm_regularL (hs : 1 < s.re) (hl : 1 ≤ l)
    (h_far : χ = 1 → 1 / l ≤ ‖s - 1‖) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 2 * l * ‖regularL χ s‖ := by
  have hs_norm : 1 < ‖s‖ := hs.trans_le (re_le_norm s)
  have norm_le : ‖s‖ ≤ 2 * l * ‖s - if χ = 1 then 1 else 0‖ := by
    split_ifs with hχ
    · have h_one : 1 ≤ ‖s - 1‖ * l := (div_le_iff₀ (by linarith)).1 (h_far hχ)
      nlinarith [norm_nonneg (s - 1), norm_le_norm_sub_add s 1, norm_one (α := ℂ)]
    · simpa using le_mul_of_one_le_left (norm_nonneg s) (by linarith : 1 ≤ 2 * l)
  calc
    ‖LSeries (χ ·) s‖ = ‖LSeries (χ ·) s‖ / ‖s‖ * ‖s‖ := by field
    _ ≤ ‖LSeries (χ ·) s‖ / ‖s‖ * (2 * l * ‖s - if χ = 1 then 1 else 0‖) := by gcongr
    _ = 2 * l * ‖regularL χ s‖ := by simp [regularL_eq χ hs]; ring

/-- If `l ≥ 10¹⁰` and the modulus `N` is at most `e^l`, then `|𝖿_χ(s)| ≤ l²` for
`re s ≥ 1 - 1 / l` and `|s| ≤ 3 e^l`. Here `𝖿_χ` (`regularL χ`) is `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. -/
lemma norm_regularL_le_sq (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 * rexp l) : ‖regularL χ s‖ ≤ l ^ 2 := by
  -- Apply the three-lines theorem to `g(z) = 𝖿_χ(z) / (z - s + 2)` on the strip
  -- `a ≤ re z ≤ a + 1 / 3` whose right edge lies at `re s + 2 / l ≥ 1 + 1 / l`. The left edge,
  -- where `|g| ≤ e^(3 l)`, has the weight `6 / l` at `s`. The denominator makes `g` bounded; it
  -- has modulus at least `1` on the strip and is `2` at `s`.
  have inv_pos : 0 < 1 / l := by positivity
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  set a : ℝ := s.re + 2 * (1 / l) - 1 / 3 with ha
  let g (z : ℂ) : ℂ := regularL χ z / (z - (s - 2))
  have denom_ge (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖z - (s - 2)‖ :=
    le_trans (by simp; linarith) (re_le_norm _)
  have g_le_exp_cube (z : ℂ) (hz : a ≤ z.re) : ‖g z‖ ≤ rexp l ^ 3 := by
    have h_denom : 1 ≤ ‖z - (s - 2)‖ := denom_ge z hz
    have hz_norm : ‖z‖ ≤ 4 * rexp l * ‖z - (s - 2)‖ := by
      nlinarith [norm_le_norm_sub_add z (s - 2), norm_sub_le s 2, Complex.norm_two]
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc
      ‖regularL χ z‖ ≤ 1 + 4 * N * ‖z‖ := norm_regularL_le_linear χ (by linarith)
      _ ≤ 1 * ‖z - (s - 2)‖ + 4 * rexp l * (4 * rexp l * ‖z - (s - 2)‖) := by
        gcongr
        linarith
      _ = (1 + 16 * rexp l ^ 2) * ‖z - (s - 2)‖ := by ring
      _ ≤ rexp l ^ 3 * ‖z - (s - 2)‖ := by
        gcongr
        nlinarith [sq_nonneg (rexp l), mul_le_mul exp_ge exp_ge]
  have right_edge (z : ℂ) (hz : z.re = a + 1 / 3) : ‖g z‖ ≤ 1 + l := by
    have hz_norm : 0 < ‖z‖ := by linarith [re_le_norm z]
    calc
      ‖g z‖ ≤ ‖regularL χ z‖ :=
        (norm_div _ _).trans_le (div_le_self (norm_nonneg _) (denom_ge z (by linarith)))
      _ ≤ ‖LSeries (χ ·) z‖ / ‖z‖ * ‖z‖ := by
        rw [regularL_eq χ (by linarith), norm_mul, norm_div]
        gcongr
        exact norm_sub_ite_le (by linarith)
      _ = ‖LSeries (χ ·) z‖ := div_mul_cancel₀ _ hz_norm.ne'
      _ ≤ 1 + l := by
        have h_re_right : 1 + 1 / l ≤ z.re := by linarith
        exact norm_LSeries_char_le χ (by linarith) h_re_right
  have g_diff : DiffContOnCl ℂ g (verticalStrip a (a + 1 / 3)) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)] at hz
    obtain ⟨hz_left, -⟩ : a ≤ z.re ∧ z.re ≤ a + 1 / 3 := hz
    have hz_pos : 0 < z.re := by linarith
    have h_denom : z - (s - 2) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (denom_ge z hz_left))
    exact ((differentiableAt_regularL χ hz_pos).fun_div (by fun_prop)
      h_denom).differentiableWithinAt
  have weight : (s.re - a) / (a + 1 / 3 - a) = 1 - 6 / l := by rw [ha]; ring
  have three_lines : ‖g s‖ ≤ (rexp l ^ 3) ^ (1 - (1 - 6 / l)) * (1 + l) ^ (1 - 6 / l) := by
    have hs_strip : s ∈ verticalClosedStrip a (a + 1 / 3) := ⟨by linarith, by linarith⟩
    have g_bdd : BddAbove ((norm ∘ g) '' verticalClosedStrip a (a + 1 / 3)) :=
      ⟨rexp l ^ 3, forall_mem_image.2 fun z ⟨hz, _⟩ ↦ g_le_exp_cube z hz⟩
    rw [← weight]
    exact norm_le_interp_of_mem_verticalClosedStrip' (by linarith) hs_strip g_diff g_bdd
      (fun z hz ↦ g_le_exp_cube z hz.ge) right_edge
  have left_factor : (rexp l ^ 3) ^ (1 - (1 - 6 / l)) ≤ 3 ^ 18 := by
    have h_exp : ((3 : ℕ) * l) * (1 - (1 - 6 / l)) = (18 : ℕ) * 1 := by field
    rw [← Real.exp_nat_mul, ← Real.exp_mul, h_exp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_three.le 18
  have right_factor : (1 + l) ^ (1 - 6 / l) ≤ 1 + l :=
    rpow_le_self_of_one_le (by linarith) (sub_le_self 1 (by positivity))
  calc
    ‖regularL χ s‖ = 2 * ‖g s‖ := by simp [g, mul_div_cancel₀]
    _ ≤ 2 * (3 ^ 18 * (1 + l)) := by grw [three_lines, left_factor, right_factor]
    _ ≤ l ^ 2 := by nlinarith

/-- Cauchy's estimate: if `l ≥ 10¹⁰` and the modulus `N` is at most `e^l`, then `|𝖿_χ'(s)| ≤ 2 l³`
for `re s ≥ 1 - 1 / (2 l)` and `|s| ≤ 2 e^l`. Here `𝖿_χ` (`regularL χ`) is `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. -/
lemma norm_deriv_regularL_le (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l / 2 ≤ s.re)
    (h_norm : ‖s‖ ≤ 2 * rexp l) : ‖deriv (regularL χ) s‖ ≤ 2 * l ^ 3 := by
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have disc (z : ℂ) (hz : z ∈ closedBall s (1 / l / 2)) :
      1 - 1 / l ≤ z.re ∧ ‖z‖ ≤ 3 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    exact ⟨by linarith [neg_le_of_abs_le (abs_re_le_norm (z - s)), sub_re z s],
      by linarith [norm_le_norm_sub_add z s, add_one_le_exp l]⟩
  have h_diff : DiffContOnCl ℂ (regularL χ) (ball s (1 / l / 2)) :=
    DifferentiableOn.diffContOnCl_ball (fun z hz ↦ (differentiableAt_regularL χ
      (by linarith [(disc z hz).1])).differentiableWithinAt) subset_rfl
  have h_sphere (z : ℂ) (hz : z ∈ sphere s (1 / l / 2)) : ‖regularL χ z‖ ≤ l ^ 2 := by
    obtain ⟨hz_re, hz_norm⟩ := disc z (sphere_subset_closedBall hz)
    exact norm_regularL_le_sq χ hl hN hz_re hz_norm
  calc
    _ ≤ l ^ 2 / (1 / l / 2) :=
      norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) h_diff h_sphere
    _ = 2 * l ^ 3 := by field

end New

end

end GrhPort0

-- Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
section GrhPort1

/-!
# A zero-free region for Dirichlet L-functions

For a Dirichlet character `χ` and large `l`, the function `L(s, χ)` has no zero with
`re s ≥ 1 - l⁻²⁵` and `|s| ≤ e^l`, and its logarithmic derivative, with the pole removed, is at most
`2 l²⁵` there. The inequality `|L(σ, 1)³ L(σ + i t, χ)⁴ L(σ + 2 i t, χ²)| ≥ 1` bounds `L` from below
to the right of `re s = 1`, and the bound for the derivative carries this across the line. If `χ²`
is principal, the points near `1` are treated by `𝖿_χ(1) ≠ 0` and continuity; so how large `l` must
be depends on `χ`.

Notions from other files:
* `entireL χ`: the entire function `L(s, χ)`, or `(s - 1) L(s, χ)` if `χ` is principal;
* `regularL χ`, written `𝖿_χ` in comments: `entireL χ`, divided by `s` if `χ` is principal.

## Relation to the literature

Known result: the classical zero-free region, in the crude form with a power of the logarithm that
the 3-4-1 inequality gives directly. Source: Montgomery and Vaughan, Multiplicative Number Theory I,
2007, ch. 11.
-/

open Complex Real Filter Topology Metric
namespace New

variable {N : ℕ} [NeZero N]

/-- For all sufficiently small real `r`, the regularized L-function `regularL χ` (`L(s, χ)`, times
`(s - 1) / s` if `χ` is principal) has absolute value at least `r` within distance `r` of `1`. -/
lemma eventually_le_norm_regularL (χ : DirichletCharacter ℂ N) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s : ℂ, ‖s - 1‖ ≤ r → r ≤ ‖regularL χ s‖ := by
  have h_pos : 0 < ‖regularL χ 1‖ := by simp [regularL, entireL_ne_zero χ (s := 1) le_rfl]
  have h_near : ∀ᶠ s : ℂ in 𝓝 1, ‖regularL χ 1‖ / 2 ≤ ‖regularL χ s‖ :=
    (differentiableAt_regularL χ one_pos).continuousAt.norm.eventually_const_le (half_lt_self h_pos)
  filter_upwards [eventually_le_nhds (half_pos h_pos), eventually_closedBall_subset h_near]
    with r hr h_ball s hs using hr.trans (h_ball (mem_closedBall_iff_norm.2 hs))

/-- A lower bound from the 3-4-1 inequality. Let `l ≥ 10¹⁰`, `N ≤ e^l` and `0 < η ≤ 1`, and write
`𝖿_χ` for `regularL χ`, that is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. Then
`η³ ≤ 256 l⁷ |𝖿_χ(s)|⁴` for `re s ≥ 1 + η` and `|s| ≤ 3 e^l / 2`, if `χ²` is not principal or
`|s - 1| ≥ 1 / l`. -/
lemma pow_three_le_mul_norm_regularL_pow (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖) (h_re : 1 + η ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    η ^ 3 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by
  have hl_one : 1 ≤ l := by linarith
  -- the three points are `re s`, `s` and `s₂ = re s + 2 i im s`
  let s₂ : ℂ := s + s.im * I
  have re_s₂ : s₂.re = s.re := by simp [s₂]
  have norm_s₂ : ‖s₂‖ ≤ 3 * rexp l := by
    have h_im : ‖s.im * I‖ ≤ ‖s‖ := by simpa using abs_im_le_norm s
    linarith [norm_add_le s (s.im * I)]
  have dist_s₂ : ‖s - 1‖ ≤ ‖s₂ - 1‖ := by
    have h_sq : ‖s₂ - 1‖ ^ 2 = ‖s - 1‖ ^ 2 + 3 * s.im ^ 2 := by
      have im_s₂ : s₂.im = 2 * s.im := by simp [s₂, two_mul]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_s₂, im_s₂, one_im]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg s.im])
  have product : 1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ^ 3 * ‖LSeries (χ ·) s‖ ^ 4 *
      ‖LSeries ((χ ^ 2) ·) s₂‖ := by
    have at_re : (1 : ℂ) + (s.re - 1 : ℝ) = s.re := by simp
    have at_s : s.re + I * s.im = s := by rw [mul_comm, re_add_im]
    have at_s₂ : s.re + 2 * I * s.im = s₂ := by linear_combination at_s
    simpa only [at_re, at_s, at_s₂, norm_mul, norm_pow, ge_iff_le] using
      χ.norm_LSeries_product_ge_one (by linarith : 0 < s.re - 1) s.im
  have trivial_char_le : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ≤ 2 / η := calc
    _ ≤ 1 + 1 / η := norm_LSeries_char_le 1 (one_div_pos.2 hη) (by simpa using h_re)
    _ ≤ 1 / η + 1 / η := by linarith [one_le_one_div hη hη_le]
    _ = 2 / η := by ring
  have char_le : ‖LSeries (χ ·) s‖ ≤ 2 * l * ‖regularL χ s‖ :=
    norm_LSeries_le_mul_norm_regularL χ (by linarith) hl_one fun hχ ↦ h_far (by simp [hχ])
  have sq_char_le : ‖LSeries ((χ ^ 2) ·) s₂‖ ≤ 2 * l * l ^ 2 := by
    have h_far₂ : χ ^ 2 = 1 → 1 / l ≤ ‖s₂ - 1‖ := fun hχ ↦ (h_far hχ).trans dist_s₂
    have re_s₂_ge : 1 - 1 / l ≤ s₂.re := by linarith [one_div_pos.2 (one_pos.trans_le hl_one)]
    grw [norm_LSeries_le_mul_norm_regularL (χ ^ 2) (by linarith) hl_one h_far₂,
      norm_regularL_le_sq (χ ^ 2) hl hN re_s₂_ge norm_s₂]
  calc η ^ 3 ≤ η ^ 3 * ((2 / η) ^ 3 * (2 * l * ‖regularL χ s‖) ^ 4 * (2 * l * l ^ 2)) := by
        grw [← trivial_char_le, ← char_le, ← sq_char_le, ← product, mul_one]
    _ = 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by field

/-- Let `l ≥ 10¹⁰` and `N ≤ e^l`; if `χ²` is principal, let `|𝖿_χ| ≥ 1 / l` within `1 / l` of `1`,
where `𝖿_χ = regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.
Then `|𝖿_χ(s)| ≥ 12 / l²²` for `re s ≥ 1 + l⁻²⁵` and `|s| ≤ 3 e^l / 2`. -/
lemma div_pow_le_norm_regularL (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 + 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    12 / l ^ 22 ≤ ‖regularL χ s‖ := by
  have hl_one : 1 ≤ l := by linarith
  by_cases! h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖
  · -- if `χ²` is not principal or `s` is not near `1`, the 3-4-1 bound with `η = l⁻²⁵` applies
    have hη_le : 1 / l ^ 25 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl_one) (by positivity)
    have h_const : 256 * 12 ^ 4 ≤ l ^ 6 := by linarith [le_self_pow₀ hl_one (by norm_num : 6 ≠ 0)]
    have h_mul : 256 * l ^ 7 * (12 / l ^ 22) ^ 4 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := calc
      _ = 256 * 12 ^ 4 / l ^ 81 := by field
      _ ≤ l ^ 6 / l ^ 81 := by gcongr
      _ = (1 / l ^ 25) ^ 3 := by field
      _ ≤ _ := pow_three_le_mul_norm_regularL_pow χ hl hN (by positivity) hη_le h_far h_re h_norm
    exact le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg _)
      (le_of_mul_le_mul_left h_mul (by positivity))
  · obtain ⟨hχ, h_close⟩ : χ ^ 2 = 1 ∧ ‖s - 1‖ < 1 / l := h_far
    calc 12 / l ^ 22 ≤ l / l ^ 2 := by gcongr <;> linarith
      _ = 1 / l := by field
      _ ≤ ‖regularL χ s‖ := h_near hχ s h_close.le

/-- Let `l ≥ 10¹⁰` and `N ≤ e^l`; if `χ²` is principal, let `|𝖿_χ| ≥ 1 / l` within `1 / l` of `1`,
where `𝖿_χ = regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.
Then `𝖿_χ(s) ≠ 0` and `|𝖿_χ'(s) / 𝖿_χ(s)| ≤ l²⁵` for `re s ≥ 1 - l⁻²⁵` and `|s| ≤ e^l`. -/
lemma norm_logDeriv_regularL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ l ^ 25 := by
  -- Compare `s` with `v = s + 2 η`, `η = l⁻²⁵`: between them `𝖿_χ` changes by at most
  -- `2 l³ · 2 η = 4 / l²²`, and `|𝖿_χ(v)| ≥ 12 / l²²`.
  have hl_pos : 0 < l := by linarith
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / l ^ 25
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 25 ≤ 1 / l ^ 2 := by gcongr <;> linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.1 h_dist).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularL χ) z‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularL_le χ hl hN (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularL χ v - regularL χ s‖ ≤ 4 / l ^ 22 := calc
    _ ≤ 2 * l ^ 3 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        (mem_closedBall_iff_norm.2 dist_v.le)
    _ = 4 / l ^ 22 := by
      rw [dist_v]
      field
  have large_v : 12 / l ^ 22 ≤ ‖regularL χ v‖ :=
    div_pow_le_norm_regularL χ hl hN h_near (by linarith) (by linarith [norm_le_norm_sub_add v s])
  have large_s : 8 / l ^ 22 ≤ ‖regularL χ s‖ := calc
    _ = 12 / l ^ 22 - 4 / l ^ 22 := by ring
    _ ≤ ‖regularL χ s‖ := by linarith [norm_sub_norm_le (regularL χ v) (regularL χ s)]
  refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) large_s), ?_⟩
  calc ‖logDeriv (regularL χ) s‖ ≤ 2 * l ^ 3 / (8 / l ^ 22) := by
        grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = l ^ 25 / 4 := by field
    _ ≤ l ^ 25 := div_le_self (by positivity) (by norm_num)

/-- Let `χ` be a Dirichlet character mod `N ≥ 1`, `l ≥ 10¹⁰` and `N ≤ e^l`. If `χ²` is principal,
assume `|regularL χ z| ≥ 1 / l` whenever `|z - 1| ≤ 1 / l`, where `regularL χ` is `L(s, χ)` times
`(s - 1) / s` if `χ` is principal and `L(s, χ)` otherwise. Then for `re s ≥ 1 - l⁻²⁵` and
`|s| ≤ e^l`, the entire function `entireL χ` (equal to `L(s, χ)`, or to the continuation of
`(s - 1) L(s, χ)` if `χ` is principal) does not vanish at `s`, and its logarithmic derivative there
has norm at most `2 l²⁵`. -/
lemma norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have two_le : 2 ≤ l ^ 25 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ l) (by norm_num : 25 ≠ 0)]
  obtain ⟨h_ne, h_bound⟩ := norm_logDeriv_regularL_le χ hl hN h_near h_re h_norm
  -- `regularL χ` is `entireL χ` divided by the factor `u`, which is `s` or `1`
  let u (z : ℂ) : ℂ := if χ = 1 then z else 1
  have h_eq : regularL χ = fun z : ℂ ↦ entireL χ z / u z := by
    ext z
    by_cases hχ : χ = 1 <;> simp [regularL, u, hχ]
  obtain ⟨h_entire, hu⟩ : entireL χ s ≠ 0 ∧ u s ≠ 0 := by rwa [h_eq, div_ne_zero_iff] at h_ne
  have u_diff : DifferentiableAt ℂ u s := by by_cases hχ : χ = 1 <;> simp [u, hχ]
  have h_split : logDeriv (entireL χ) s = logDeriv (regularL χ) s + logDeriv u s := by
    have h_div : logDeriv (fun z : ℂ ↦ entireL χ z / u z) s =
        logDeriv (entireL χ) s - logDeriv u s :=
      logDeriv_div s h_entire hu (analyticAt_entireL χ s).differentiableAt u_diff
    rw [h_eq, h_div, sub_add_cancel]
  have u_bound : ‖logDeriv u s‖ ≤ 2 := by
    have hs_norm : 1 / 2 ≤ ‖s‖ := by
      linarith [re_le_norm s, one_div_le_one_div_of_le two_pos two_le]
    by_cases hχ : χ = 1
    · simpa [u, hχ] using (one_div_le (by linarith) two_pos).2 hs_norm
    · simp [u, hχ]
  refine ⟨h_entire, ?_⟩
  rw [h_split]
  linarith [norm_add_le (logDeriv (regularL χ) s) (logDeriv u s)]

/-- **Zero-free region** for a fixed character: for all large `l`, on `re s ≥ 1 - l⁻²⁵`,
`|s| ≤ e^l` the function `entireL χ` (`L(s, χ)` with the pole removed) does not vanish and its
logarithmic derivative is at most `2 l²⁵`. -/
theorem eventually_norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have inv_tendsto : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (N : ℝ),
    inv_tendsto.eventually (eventually_le_norm_regularL χ)] with l hl hN h_near s
  exact norm_logDeriv_entireL_le χ hl (by linarith [add_one_le_exp l]) fun _ ↦ h_near

end New

end GrhPort1

-- Lib.Analytic.Primes
section GrhPort2

/-!
# Primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window

Let `4 ∣ M` and let `A` be fixed. For large `W` there is a prime `p ≡ 1` modulo `M ^ k` with `log p`
in `[U, U + W]`, uniformly for `1 < k`, `M ^ k ≤ W ^ A` and `W ≤ U ≤ W ^ A`
(`New.exists_prime_modEq_one_log_mem`).

The characters modulo `M ^ k` with trivial square come from the fixed modulus `M ^ 2`, so the
zero-free region gives a disc about `1` without zeros, uniformly in `k`. Newman's contour argument
on its boundary yields the prime.

Independently, the first section proves `n ≤ φ n * (2 * log n + 1)` (`New.le_totient_mul_log`).

Notions from other files:
* `entireL χ` is `L(s, χ)`, times `s - 1` if `χ` is principal;
* `regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.

## Relation to the literature

Known result: primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window. It is a
consequence of the Siegel–Walfisz theorem. Only one prime is found, in a long window, and only for
moduli that are powers of a fixed multiple of `4`. Source: Montgomery and Vaughan, Multiplicative
Number Theory I, 2007, Cor. 11.19.
-/

/-! ## A lower bound for Euler's totient -/

section TotientBound

open Finset Real Nat Prime

/-- If every element of a finite set `S` of natural numbers exceeds `a`, then
`∏ p ∈ S, (1 - p⁻¹) ≥ a / (a + #S)`. -/
lemma New.div_add_card_le_prod_one_sub_inv (S : Finset ℕ) (a : ℕ) (ha : ∀ p ∈ S, a < p) :
    (a : ℚ) / (a + #S) ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) := by
  -- Remove the least element `b` of `S`: by induction the product is at least
  -- `(1 - b⁻¹) * b / (b + #S - 1) = (b - 1) / (b + #S - 1)`, and `a ≤ b - 1`.
  induction S using Finset.induction_on_min generalizing a with
  | empty => simp [div_self_le_one]
  | insert b S b_min ih =>
    have hab : (a : ℚ) + 1 ≤ b := mod_cast ha b (mem_insert_self b S)
    have hb : 0 < (b : ℚ) := lt_of_lt_of_le (by positivity) hab
    have hb_notMem : b ∉ S := fun h ↦ (b_min b h).false
    rw [prod_insert hb_notMem, card_insert_of_notMem hb_notMem, Nat.cast_succ]
    calc
      (a : ℚ) / (a + (#S + 1)) ≤ (b - 1) / (b + #S) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ = (1 - (b : ℚ)⁻¹) * (b / (b + #S)) := by field_simp
      _ ≤ (1 - (b : ℚ)⁻¹) * ∏ p ∈ S, (1 - (p : ℚ)⁻¹) :=
        mul_le_mul_of_nonneg_left (ih b b_min) (sub_nonneg.2 (cast_inv_le_one b))

/-- Every positive integer satisfies `n ≤ φ n * (2 * log n + 1)`. -/
lemma New.le_totient_mul_log {n : ℕ} (hn : 0 < n) : n ≤ φ n * (2 * Real.log n + 1) := by
  -- If `n` has `j` distinct prime factors, then `2 ^ j ≤ n`, so `j ≤ 2 * log n`, and
  -- `φ n / n = ∏ (1 - p⁻¹) ≥ 1 / (1 + j)`.
  set j : ℕ := #n.primeFactors
  have two_pow_le : 2 ^ j ≤ n :=
    (pow_card_le_prod _ _ 2 fun _ hp ↦ (prime_of_mem_primeFactors hp).two_le).trans
      (le_of_dvd hn n.prod_primeFactors_dvd)
  have card_le : j * Real.log 2 ≤ Real.log n := by grw [← two_pow_le]; simp
  have totient_ge : (n : ℝ) ≤ φ n * (1 + j) := by
    have h_prod : ((1 : ℕ) : ℚ) / ((1 : ℕ) + j) ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
      div_add_card_le_prod_one_sub_inv _ 1 fun _ hp ↦ (prime_of_mem_primeFactors hp).one_lt
    suffices h_rat : (n : ℚ) ≤ φ n * (1 + j) from mod_cast h_rat
    rw [totient_eq_mul_prod_factors, mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      ((div_le_iff₀ (by positivity)).1 (mod_cast h_prod))
  refine totient_ge.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [log_two_gt_d9]

end TotientBound

/-!
## Primes congruent to 1 mod M^k in a logarithmic window via Newman's method
-/

section AuxiliaryPrimes

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Chebyshev Polynomial ZMod MulChar

/-- If `4 ∣ M` and `2 ≤ k`, a character mod `M ^ k` whose square is trivial factors through modulus
`M ^ 2`, since every unit congruent to `1` mod `M ^ 2` is a square. -/
lemma New.factorsThrough_sq_of_sq_eq_one {M k : ℕ} [NeZero M] (hM : 4 ∣ M) (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ (M ^ k)} (hχ : χ ^ 2 = 1) :
    χ.FactorsThrough (M ^ 2) := by
  refine (χ.factorsThrough_iff_ker_unitsMap (pow_dvd_pow M hk)).mpr fun u hu ↦ ?_
  obtain ⟨m, hm⟩ := hM
  obtain ⟨t, ht⟩ : (↑(M ^ 2) : ℤ) ∣ 1 - (u : ZMod (M ^ k)).cast :=
    (intCast_eq_intCast_iff_dvd_sub u.val.cast 1 (M ^ 2)).mp
      (by simpa [unitsMap_def] using congrArg Units.val (MonoidHom.mem_ker.1 hu))
  have u_lin : 1 - (u : ZMod (M ^ k)) = M ^ 2 * t := by
    simpa using congrArg (Int.cast : ℤ → ZMod (M ^ k)) ht
  -- Newton's iteration from `0` solves `c ^ 2 + c = -M * m * t`, as the right side is nilpotent;
  -- then `(1 + 2 * c) ^ 2 = 1 - 4 * M * m * t = u`
  obtain ⟨c, hc⟩ : ∃ c : ZMod (M ^ k), M * m * t + c ^ 2 + c = 0 := by
    have h_nil : IsNilpotent ((M : ZMod (M ^ k)) * m * t) :=
      ⟨k, by simp [mul_pow, natCast_pow_eq_zero_of_le]⟩
    obtain ⟨c, ⟨-, hc⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (x := (0 : ZMod (M ^ k)))
      (P := C ((M : ZMod (M ^ k)) * m * t) + X ^ 2 + X) (by simpa using h_nil) (by simp)
    exact ⟨c, by simpa using hc⟩
  have hM_cast : (M : ZMod (M ^ k)) = 4 * m := by simp [hm]
  have u_eq : u = (1 + 2 * c) ^ 2 := by linear_combination -u_lin - 4 * hc - M * t * hM_cast
  refine Units.ext ?_
  simpa [u_eq, ← pow_apply', hχ] using one_apply_coe u

/-- If `4 ∣ M` and `2 ≤ k`, then for a character `χ` mod `M ^ k` with trivial square there is a
character `χ₀` mod `M ^ 2` with `regularL χ = regularL χ₀`, as the two moduli have the same prime
factors. Here `regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. -/
lemma New.exists_regularL_eq_of_sq_eq_one {M k : ℕ} [NeZero M] (hM : 4 ∣ M) (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ (M ^ k)} (hχ : χ ^ 2 = 1) :
    ∃ χ₀ : DirichletCharacter ℂ (M ^ 2), regularL χ = regularL χ₀ := by
  obtain ⟨h_dvd, χ₀, hχ₀⟩ := factorsThrough_sq_of_sq_eq_one hM hk hχ
  have h_one : χ = 1 ↔ χ₀ = 1 := by rw [hχ₀, changeLevel_eq_one_iff]
  have h_primes : (M ^ k).primeFactors = (M ^ 2).primeFactors := by
    simp [Nat.primeFactors_pow M (show k ≠ 0 by lia), Nat.primeFactors_pow M two_ne_zero]
  -- Changing the level multiplies by Euler factors at new primes, and there are none.
  have h_LFunction {z : ℂ} (h : χ₀ ≠ 1 ∨ z ≠ 1) : χ.LFunction z = χ₀.LFunction z := by
    rw [hχ₀, LFunction_changeLevel h_dvd χ₀ h, h_primes, Finset.prod_eq_one, mul_one]
    simp +contextual [ZMod.isUnit_prime_iff_not_dvd]
  have h_entire (z : ℂ) : entireL χ₀ z = entireL χ z := by
    by_cases hχ₀_one : χ₀ = 1
    · subst χ₀
      by_cases hz : z = 1 <;>
        simp [entireL, LFunctionTrivChar₁, LFunctionTrivChar, h_one.2 rfl, hz, h_primes,
          ← h_LFunction]
    · simp [entireL, hχ₀_one, mt h_one.1 hχ₀_one, h_LFunction (.inl hχ₀_one)]
  exact ⟨χ₀, funext fun z ↦ by by_cases h : χ₀ = 1 <;> simp [regularL, ← h_entire, h_one, h]⟩

/-- For `4 ∣ M` and `A` fixed, for all large `X` the following holds for every `k > 1`, every
Dirichlet character `χ` mod `M ^ k` with `M ^ k ≤ X ^ A`, and every `s` with `|s - 1| ≤ 1 / X`:
`entireL χ s ≠ 0` and `|logDeriv (entireL χ) s| ≤ X`. Here `entireL χ` is the entire function equal
to `L(s, χ)` for non-principal `χ`, and to the continuation of `(s - 1) L(s, χ)` for principal `χ`.
No exceptional zero can occur, because the real characters come from the fixed modulus `M ^ 2`. -/
lemma New.eventually_norm_logDeriv_entireL_le_near_one (A : ℕ) {M : ℕ} [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 1 < k → ∀ (χ : DirichletCharacter ℂ (M ^ k)) (s : ℂ),
      (M : ℝ) ^ k ≤ X ^ A → ‖s - 1‖ ≤ X⁻¹ → entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ X := by
  -- Apply the zero-free region with `l = (A + 1) log X`, for which `e ^ l = X ^ (A + 1)`.
  have h_log : Tendsto (fun X : ℝ ↦ (A + 1 : ℕ) * X.log) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by positivity)
  have h_inv : Tendsto (fun X : ℝ ↦ 1 / ((A + 1 : ℕ) * X.log)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_log
  have h_small : (fun X : ℝ ↦ 2 * ((A + 1 : ℕ) * X.log) ^ 25) =o[atTop] id := by
    simpa only [mul_pow, ← mul_assoc] using
      (isLittleO_pow_log_id_atTop (n := 25)).const_mul_left (2 * ((A + 1 : ℕ) : ℝ) ^ 25)
  filter_upwards [h_log.eventually_ge_atTop (10 ^ 10), h_small.eventuallyLE, eventually_ge_atTop 2,
    h_inv.eventually (eventually_all.2 fun χ₀ : DirichletCharacter ℂ (M ^ 2) ↦
      eventually_le_norm_regularL χ₀)] with X hl h_pow hX h_near k hk χ s hq hs
  set l : ℝ := (A + 1 : ℕ) * X.log with l_def
  have hX_pos : 0 < X := by linarith
  have hl_pow : 0 < l ^ 25 := pow_pos (by linarith) 25
  replace h_pow : 2 * l ^ 25 ≤ X := (le_abs_self _).trans (h_pow.trans_eq (abs_of_pos hX_pos))
  have h_exp : rexp l = X ^ A * X := by
    rw [l_def, Real.exp_nat_mul, Real.exp_log hX_pos, pow_succ]
  have h_one : 1 ≤ X ^ A := one_le_pow₀ (by linarith)
  have h_re_lower : 1 - 1 / l ^ 25 ≤ s.re := by
    have h_inv_le : X⁻¹ ≤ 1 / l ^ 25 := by
      simpa using inv_anti₀ hl_pow (show l ^ 25 ≤ X by linarith)
    have h_re : |s.re - 1| ≤ X⁻¹ := by simpa using (abs_re_le_norm (s - 1)).trans hs
    linarith [abs_le.1 h_re]
  have h_norm : ‖s‖ ≤ 2 := by
    linarith [norm_le_norm_sub_add s 1, norm_one (α := ℂ),
      inv_le_one_of_one_le₀ (show 1 ≤ X by linarith)]
  have h_level : ((M ^ k : ℕ) : ℝ) ≤ rexp l := by push_cast; nlinarith
  have h_not_small : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖ := fun hχ ↦ by
    obtain ⟨χ₀, h_eq⟩ := exists_regularL_eq_of_sq_eq_one hM hk hχ
    simpa only [h_eq] using h_near χ₀
  exact (norm_logDeriv_entireL_le χ hl h_level h_not_small h_re_lower (by nlinarith)).imp_right
    fun h_le ↦ h_le.trans h_pow

/-- If `log n * (σ - re z) ≤ E`, then moving the `n`-th term of the Dirichlet series of `a` from
`1 + z` to the real point `1 + σ` costs at most the factor `exp E`. -/
lemma New.norm_term_le_exp_mul (a : ℕ → ℂ) {z : ℂ} (σ E : ℝ) {n : ℕ}
    (h_le : Real.log n * (σ - z.re) ≤ E) :
    ‖term a (1 + z) n‖ ≤ Real.exp E * ‖term a (1 + σ) n‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  -- `↓cpow_add` must fire before simp rewrites the exponent.
  have h_eq : ‖term a (1 + z) n‖ = Real.exp (Real.log n * (σ - z.re)) * ‖term a (1 + σ) n‖ := by
    simp [hn, ↓cpow_add, cpow_def, norm_exp, field, mul_sub, Real.exp_sub, ← natCast_log]
  grw [h_eq, h_le]

/-- The Dirichlet series of the function that is `Λ n` at the numbers `n` that are not prime and
`0` at the primes converges absolutely at `3 / 4 = 1 + -4⁻¹`, because Chebyshev's functions satisfy
`ψ - θ = O(√x)`. -/
lemma New.summable_vonMangoldt_not_prime : Summable fun n : ℕ ↦
    ‖term (fun m : ℕ ↦ ((if m.Prime then 0 else vonMangoldt m : ℝ) : ℂ)) (1 + -4⁻¹) n‖ := by
  have h_bigO : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, if m.Prime then 0 else vonMangoldt m) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2⁻¹ : ℝ) := by
    simpa [Function.comp_def, psi_sub_theta_eq_sum_not_prime, sum_filter, sqrt_eq_rpow,
      ← Finset.Icc_add_one_left_eq_Ioc] using isBigO_psi_sub_theta_sqrt.natCast_atTop
  exact (LSeriesSummable_of_sum_norm_bigO_and_nonneg h_bigO
    (fun m ↦ by split_ifs <;> simp [vonMangoldt_nonneg]) (by simp) (by norm_num)).norm

/-- For `0 < re z` the Dirichlet series of `Λ` on the class `1` mod `q` has at `1 + z` the sum
`(1 - z * ∑ χ, L_χ'/L_χ (1 + z)) / φ(q) / z`. Here `L_χ = entireL χ` is `L(s, χ)` with the pole
removed. -/
lemma New.hasSum_residueClass_one (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ residueClass (1 : ZMod q) n) (1 + z)
      ((1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient / z) := by
  -- Use orthogonality of characters; the pole term `1 / z` comes from `χ = 1`.
  have h_re : 1 < (1 + z).re := by simpa using hz
  have h_coeff : (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) =
      (q.totient : ℂ)⁻¹ • ∑ χ : DirichletCharacter ℂ q, fun n : ℕ ↦ χ n * vonMangoldt n := by
    ext n
    simp [residueClass_apply]
  have h_value : (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient /
      z = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        ((if χ = 1 then 1 else 0) / (1 + z - 1) - logDeriv (entireL χ) (1 + z)) := by
    simp [ite_div]
    field_simp [ne_zero_of_re_pos hz]
  rw [h_coeff, h_value]
  exact (LSeriesHasSum.sum fun χ _ ↦ LSeriesHasSum_mul_vonMangoldt χ h_re).smul _

/-- There are `φ(q) ≥ 1` characters mod `q`, so `‖1 - ∑ χ, z * c χ‖ ≤ 2 φ(q)` if each term of the
sum has norm at most `1`. -/
lemma New.norm_one_sub_mul_sum_div_totient_le {q : ℕ} [NeZero q] {z : ℂ}
    {c : DirichletCharacter ℂ q → ℂ} (hc : ∀ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ 1) :
    ‖(1 - z * ∑ χ : DirichletCharacter ℂ q, c χ) / q.totient‖ ≤ 2 := by
  have h_pos : 1 ≤ (q.totient : ℝ) := mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h_sum : ∑ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ q.totient := by
    grw [sum_le_card_nsmul _ _ 1 fun χ _ ↦ hc χ]
    simp [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith), mul_sum]
  grw [norm_sub_le, norm_sum_le, norm_one]
  linarith

/-- On the circle `‖z‖ = 1 / X` the real part of `2 - U z - X (1 + X z)² / 4`, the exponent in
Newman's method, is at least (in fact equal to) that of `2 - (U + t) z` for some `t ∈ [0, X ^ 2]`,
namely `t = X ^ 2 / 2 * (1 + X * re z)`: the quadratic term acts as a shift of `U` by `t`. -/
lemma New.exists_shift_le_re_exponent (U : ℝ) {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : ‖z‖ = X⁻¹) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ X ^ 2 ∧
      2 - (U + t) * z.re ≤ (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re := by
  refine ⟨X ^ 2 / 2 * (1 + X * z.re), ?_⟩
  obtain ⟨h_lower, h_upper⟩ : -1 ≤ X * z.re ∧ X * z.re ≤ 1 := by
    rw [← abs_le, abs_mul, abs_of_pos hX]
    grw [z.abs_re_le_norm, hz, mul_inv_cancel₀ hX.ne']
  have h_im : X ^ 2 * z.im ^ 2 = 1 - (X * z.re) ^ 2 := by
    rw [← z.sq_norm_sub_sq_re, hz]
    field_simp
  have h_exponent : (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re =
      2 - U * z.re - X / 4 * ((1 + X * z.re) ^ 2 - X ^ 2 * z.im ^ 2) := by simp [sq]; ring
  refine ⟨mul_nonneg (by positivity) (by linarith), by nlinarith, le_of_eq ?_⟩
  linear_combination -h_exponent - X / 4 * h_im

section Circle

variable {a : ℕ → ℝ} {b : ℕ → ℂ} {F : ℂ → ℂ} {X U C : ℝ}

/-- Let `a ≥ 0` have the Dirichlet series `F z / z` at `1 + z` for `0 < re z`, with `‖F‖ ≤ 2` on
`‖z‖ ≤ 1 / X`, and let the series of `b` at `3 / 4` have absolute sum `C ≤ X`, where `200 ≤ X` and
`X² ≤ U`. If on a set of `n` the terms of the series of `a` at `1 + z` are at most `e ^ E` times
the sum of those of `a` at `1 + 1 / U` and those of `b` at `3 / 4`, then this part of the series is
at most `3 U e ^ E`. -/
lemma New.norm_le_of_term_le_majorant (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U) {z S : ℂ} {E : ℝ} {s : Set ℕ}
    (hS : HasSum (fun n : s ↦ term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n) S)
    (h_le : ∀ n ∈ s, ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖)) :
    ‖S‖ ≤ rexp E * (3 * U) := by
  -- The whole series of `a` at `1 + 1 / U` is `U F (1 / U) ≤ 2 U`.
  have hXU : X ≤ U := by nlinarith
  have hU_pos : 0 < U := by linarith
  have hX_pos' : 0 < X := by linarith
  have h_norm : HasSum (fun n : ℕ ↦ (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ : ℂ))
      (F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)) := by
    refine (h_series _ (by simpa using hU_pos)).congr_fun fun n ↦ ?_
    -- The order on `ℂ` is not in scope, so the two facts `0 ≤ _` in `ℂ` are left to `mod_cast`.
    exact norm_of_nonneg' (mod_cast term_nonneg (mod_cast ha n) (1 + U⁻¹))
  have h_total : (F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)).re ≤ 2 * U := by
    have h_abs : ‖((U⁻¹ : ℝ) : ℂ)‖ = U⁻¹ := by simp [hU_pos.le]
    grw [re_le_norm, norm_div, hF _ (h_abs.trans_le (inv_anti₀ hX_pos' hXU)), h_abs, div_inv_eq_mul]
  have h_part : HasSum (s.indicator (term (fun n : ℕ ↦ (a n : ℂ)) (1 + z))) S :=
    hasSum_subtype_iff_indicator.1 hS
  have h_bound (n : ℕ) : ‖s.indicator (term (fun n : ℕ ↦ (a n : ℂ)) (1 + z)) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) := by
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' h_le (fun _ _ ↦ by positivity) n
  calc
    ‖S‖ ≤ rexp E * ((F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)).re + C) :=
      h_part.norm_le_of_bounded (((hasSum_re h_norm).add hC).mul_left _) h_bound
    _ ≤ rexp E * (3 * U) := by
      gcongr
      linarith

/-- The bound on the circle in Newman's method. Let `a ≥ 0` have the Dirichlet series `F z / z` at
`1 + z` for `0 < re z` (here `term a s n` is the summand `a n / n ^ s`), with `‖F‖ ≤ 2` on
`‖z‖ ≤ 1 / X`. Let the series of `b` at `3 / 4` have absolute sum `C ≤ X`, let `200 ≤ X` and
`X² ≤ U`, and let `|a n| ≤ |b n|` whenever `log n` lies in `[U, U + X²]`. Then on `‖z‖ = 1 / X` we
have `‖F z - z P z‖ ≤ 3 U e ^ E`, where `P z` is the part with `n < e ^ U` of the series of `a`
and `E` is the real part of `2 - U z - X (1 + X z)² / 4`. -/
lemma New.norm_sub_mul_sum_term_le (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U)
    (h_window : ∀ n : ℕ, Real.log n ∈ Set.Icc U (U + X ^ 2) → ‖(a n : ℂ)‖ ≤ ‖b n‖) {z : ℂ}
    (hz : ‖z‖ = X⁻¹) :
    ‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re * (3 * U) := by
  have hX_pos : 0 < X := by linarith
  have hU_pos : 0 < U := (pow_pos hX_pos 2).trans_le hU
  have hz_small : ‖z‖ ≤ 200⁻¹ := hz.trans_le (inv_anti₀ (by simp) hX)
  set E : ℝ := (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re
  set P : ℂ := ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n
  -- On the circle the Gaussian factor shifts the cut from `U` to a point `U + t` of the window.
  obtain ⟨t, ht_nonneg, ht_le, hE⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ X ^ 2 ∧ 2 - (U + t) * z.re ≤ E :=
    exists_shift_le_re_exponent U hX_pos hz
  have h_unit : U * U⁻¹ = 1 := mul_inv_cancel₀ hU_pos.ne'
  have h_shift : t * U⁻¹ ≤ 1 := (div_le_one hU_pos).2 (ht_le.trans hU)
  have h_term_le_sum {n : ℕ} (h : Real.log n * (U⁻¹ - z.re) ≤ E) :
      ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
        (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) :=
    (norm_term_le_exp_mul _ U⁻¹ E h).trans (by gcongr; simp)
  rcases le_total z.re U⁻¹ with h_left | h_right
  · -- If `re z ≤ 1 / U`, then `E ≥ 0`, and we bound `F` and the finite sum `P` separately.
    have hU_re : U * z.re ≤ 1 := (mul_le_mul_of_nonneg_left h_left hU_pos.le).trans_eq h_unit
    have ht_re : t * z.re ≤ 1 := (mul_le_mul_of_nonneg_left h_left ht_nonneg).trans h_shift
    have hE_nonneg : 0 ≤ E := by linarith
    have hP : ‖P‖ ≤ rexp E * (3 * U) := by
      refine norm_le_of_term_le_majorant ha h_series hF hC hCX hX hU (Finset.hasSum ..) fun n hn ↦
        h_term_le_sum ?_
      have hn_lt : n < rexp U := Nat.lt_ceil.1 (mem_range.1 hn)
      have h_log : Real.log n ≤ U := by
        obtain rfl | hn_pos := n.eq_zero_or_pos
        · simpa using hU_pos.le
        · exact ((log_lt_iff_lt_exp (mod_cast hn_pos)).2 hn_lt).le
      have h_exponent : Real.log n * (U⁻¹ - z.re) ≤ U * (U⁻¹ - z.re) :=
        mul_le_mul_of_nonneg_right h_log (sub_nonneg.2 h_left)
      linarith
    calc
      ‖F z - z * P‖ ≤ ‖F z‖ + ‖z‖ * ‖P‖ := by grw [norm_sub_le, norm_mul]
      _ ≤ 2 + 200⁻¹ * (rexp E * (3 * U)) := by grw [hF z hz.le, hz_small, hP]
      _ ≤ rexp E * (3 * U) := by nlinarith only [E.one_le_exp hE_nonneg, hU, hX]
  · -- If `re z ≥ 1 / U`, then `F z - z P` is `z` times the tail `n ≥ e ^ U` of the series.
    have h_pos : 0 < z.re := (inv_pos.2 hU_pos).trans_le h_right
    have h_tail : ‖F z / z - P‖ ≤ rexp E * (3 * U) := by
      refine norm_le_of_term_le_majorant ha h_series hF hC hCX hX hU
        (s := {n | n ∉ (Finset.range ⌈rexp U⌉₊)}) (z := z) (S := F z / z - P)
        ((Finset.hasSum_iff_compl (Finset.range ⌈rexp U⌉₊)).1 (h_series z h_pos)) fun n hn ↦ ?_
      have hn_ge : rexp U ≤ n := Nat.ceil_le.1 (not_lt.1 (mt Finset.mem_range.2 hn))
      have h_log : U ≤ Real.log n := (le_log_iff_exp_le (U.exp_pos.trans_le hn_ge)).2 hn_ge
      rcases le_total (Real.log n) (U + X ^ 2) with h_in | h_out
      · -- In the window compare with the series of `b`.
        have ht_re : t * z.re ≤ U * 200⁻¹ :=
          mul_le_mul (ht_le.trans hU) (z.re_le_norm.trans hz_small) h_pos.le hU_pos.le
        have h_exponent_le : Real.log n * (-4⁻¹ - z.re) ≤ E := by
          have h_move : Real.log n * (-4⁻¹ - z.re) ≤ U * (-4⁻¹ - z.re) :=
            mul_le_mul_of_nonpos_right h_log (by linarith)
          linarith
        grw [← norm_term_le (f := fun n : ℕ ↦ (a n : ℂ)) (g := b) _ (h_window n ⟨h_log, h_in⟩),
          norm_term_le_exp_mul _ _ E h_exponent_le]
        simp [exp_pos]
      · -- Beyond the window we have `log n ≥ U + X² ≥ U + t`.
        refine h_term_le_sum ?_
        have h_move : Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re) :=
          mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.2 h_right)
        linarith
    calc
      ‖F z - z * P‖ = ‖z * (F z / z - P)‖ := by
        rw [mul_sub, mul_div_cancel₀ _ (ne_zero_of_re_pos h_pos)]
      _ ≤ rexp E * (3 * U) := by grw [norm_mul, h_tail, show ‖z‖ ≤ 1 by linarith, one_mul]

end Circle

/-- The function `F z - z P z` of Newman's method is analytic on a disc on which no
`entireL χ (1 + z)` vanishes: here `F z = (1 - z * ∑ χ, L_χ'/L_χ (1 + z)) / φ(q)`, with
`L_χ = entireL χ`, and `P z` is the part with `n < N` of the Dirichlet series at `1 + z` of `Λ` on
the class `1` mod `q` (`residueClass`). -/
lemma New.analyticOnNhd_sub_mul_sum_term (q : ℕ) [NeZero q] (N : ℕ) {r : ℝ}
    (h_ne : ∀ z : ℂ, ‖z‖ ≤ r → ∀ χ : DirichletCharacter ℂ q, entireL χ (1 + z) ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient -
        z * ∑ n ∈ .range N, term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) (1 + z) n)
      (Metric.closedBall 0 r) := by
  intro z hz
  have hz_ne (χ : DirichletCharacter ℂ q) : entireL χ (1 + z) ≠ 0 := h_ne z (by simpa using hz) χ
  have h_term (i : ℕ) : AnalyticAt ℂ
      (fun s : ℂ ↦ term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) s i) (1 + z) :=
    Differentiable.analyticAt (fun s ↦ (hasDerivAt_term _ i s).differentiableAt) _
  fun_prop (disch := simp_all) [logDeriv]

/-- Let `4 ∣ M` and let `A` be fixed. For all large `W` there is a prime `p ≡ 1` mod `M ^ k` with
`U ≤ log p ≤ U + W`, whenever `1 < k`, `M ^ k ≤ W ^ A` and `W ≤ U ≤ W ^ A`. This is a consequence
of the Siegel–Walfisz theorem, proved here directly by Newman's contour method. -/
theorem New.exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  -- Write `W = X ^ 2`, `q = M ^ k`. Let `F z / z` be the Dirichlet series of `Λ` on `1 mod q` at
  -- `1 + z`, and `P` its part with `n < e ^ U`. If the window has no prime, `F z - z P z` over
  -- `exp (2 - U z - X (1 + X z)² / 4)` is at most `3 U` on `‖z‖ = 1 / X`, yet of size
  -- `e ^ (X / 4 - 2) / φ(q)` at `0`.
  let b (n : ℕ) : ℂ := ↑(if n.Prime then 0 else vonMangoldt n : ℝ)
  obtain ⟨C, hC⟩ : Summable fun n ↦ ‖term b (1 + -4⁻¹) n‖ := summable_vonMangoldt_not_prime
  -- Take `X` large: `q, U ≤ X ^ (2 * A)`, so `3 * U * q ≤ 3 * X ^ (4 * A) < e ^ (X / 4 - 2)`.
  -- The substitution `W = X ^ 2` turns "for large `W`" into "for large `X = √W`".
  rw [← comap_sqrt_atTop, eventually_comap]
  filter_upwards [eventually_norm_logDeriv_entireL_le_near_one (2 * A) hM,
    (tendsto_exp_mul_div_rpow_atTop ↑(4 * A) 4⁻¹ (by simp)).eventually_gt_atTop (.exp 2 * 3),
    eventually_ge_atTop 200, eventually_ge_atTop C, eventually_gt_atTop 0] with
    X h_free h_exp hX200 hXC hX W hW k hk hq U ⟨hWU, hU⟩
  obtain rfl : W = X ^ 2 := by rw [← hW, sq_sqrt (sqrt_pos.1 (hX.trans_eq hW.symm)).le]
  have hU_pos : 0 < U := (pow_pos hX 2).trans_le hWU
  set q : ℕ := M ^ k
  simp only [← pow_mul, rpow_natCast, ← natCast_eq_natCast_iff, Nat.cast_one,
    Set.mem_Icc] at hq hU h_exp ⊢
  have hq_cast : (q : ℝ) ≤ X ^ (2 * A) := by simpa [q] using hq
  let a (n : ℕ) : ℂ := residueClass (1 : ZMod q) n
  let F (z : ℂ) : ℂ :=
    (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) :=
    hasSum_residueClass_one q hz
  -- For `‖z‖ ≤ 1 / X` each `z * logDeriv (entireL χ)` has norm at most `1`, so `‖F‖ ≤ 2`.
  have h_disc {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) (χ : DirichletCharacter ℂ q) :
      entireL χ (1 + z) ≠ 0 ∧ ‖logDeriv (entireL χ) (1 + z)‖ ≤ X :=
    h_free k hk χ (1 + z) hq (by simpa)
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F z‖ ≤ 2 := norm_one_sub_mul_sum_div_totient_le fun χ ↦ by
    grw [norm_mul, hz, (h_disc hz χ).2, inv_mul_cancel₀ hX.ne']
  by_contra h_none
  let P (z : ℂ) : ℂ := ∑ n ∈ .range ⌈U.exp⌉₊, term a (1 + z) n
  let G (z : ℂ) : ℂ := (F z - z * P z) / (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2).exp
  -- A bound on the circle bounds `G 0`, which is too large.
  suffices h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ → ‖G z‖ ≤ 3 * U by
    have hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := fun s hs ↦
      (analyticOnNhd_sub_mul_sum_term q ⌈U.exp⌉₊ (fun z hz χ ↦ (h_disc hz χ).1) s hs).div
        (by fun_prop) (Complex.exp_ne_zero _)
    have h_zero : ‖G 0‖ ≤ 3 * U := by
      simpa using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (inv_pos.2 hX)
        (hG.differentiableOn.diffContOnCl_ball le_rfl) (by simpa using h_circle)
    have h_value : ‖G 0‖ = rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      simp [G, F, norm_exp, Real.exp_sub, field]
    have h_large : 3 * U < rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      rw [lt_div_iff₀ (mod_cast Nat.totient_pos.2 (NeZero.pos q)), lt_div_iff₀ (exp_pos 2)]
      calc
        3 * U * q.totient * rexp 2 ≤ 3 * X ^ (2 * A) * X ^ (2 * A) * rexp 2 := by
          grw [Nat.totient_le, hq_cast, hU]
        _ = rexp 2 * 3 * X ^ (4 * A) := by ring
        _ < rexp (4⁻¹ * X) := (lt_div_iff₀ (by positivity)).1 h_exp
    linarith
  intro z hz
  rw [norm_div, norm_exp, div_le_iff₀' (by bound)]
  refine norm_sub_mul_sum_term_le (residueClass_nonneg _) h_series hF hC hXC hX200 hWU
    (fun n hn ↦ ?_) hz
  -- In the window no `n ≡ 1` is prime, so `Λ` on the class is at most `Λ` on the non-primes.
  by_cases h_prime : n.Prime
  · have h_class : (n : ZMod q) ≠ 1 := fun h ↦ h_none ⟨n, h_prime, h, hn⟩
    simp [residueClass, h_class]
  · simpa [b, h_prime, abs_of_nonneg, residueClass_nonneg] using residueClass_le (1 : ZMod q) n

end AuxiliaryPrimes

end GrhPort2

-- New.Reduction.Data.Existence
section GrhPort3

/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `New.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data are the fields
  (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data`: admissible data exist at every large `x`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Known result: Behrend's construction for several equations at once. Source: Shapira, Behrend-type
constructions for sets of linear equations, Acta Arith. 2006 (after Behrend, PNAS 32, 1946); compare
Alon–Shapira, A characterization of easily testable induced subgraphs (2006), Lemma 4.1 (preprint
numbering). Form here: all weights up to a given bound are avoided at once, modulo an
integer, with a fixed number of digits and the explicit count of points on a sphere. This concerns
`exists_three_term_free`.
-/

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s`, the field and the scales `x₁`, `b` come from `x`. The places
of weight `b` are `-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `exists_prime_modEq_one_log_mem`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

namespace New

open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- A sphere is strictly convex: if three integer vectors of equal squared length satisfy
`(α + α') v = α u + α' w` with `α, α' > 0`, they are equal. -/
lemma eq_of_add_mul_eq_of_sum_sq_eq {ι : Type*} [Fintype ι] {α α' : ℕ} {u v w : ι → ℕ}
    (hα : 0 < α) (hα' : 0 < α') (h_coord : ∀ l : ι, ((α : ℤ) + α') * v l = α * u l + α' * w l)
    (huv_sq : ∑ l : ι, u l ^ 2 = ∑ l : ι, v l ^ 2)
    (hvw_sq : ∑ l : ι, v l ^ 2 = ∑ l : ι, w l ^ 2) : u = v ∧ v = w := by
  -- the three squared lengths agree, so `α α' ∑ (u l - w l) ^ 2 = 0`
  have h_sq : ∑ l, (α * α' : ℤ) * (u l - w l : ℤ) ^ 2 = 0 := by
    zify at huv_sq hvw_sq
    calc _ = ∑ l, ((α + α') * (α * (u l : ℤ) ^ 2 + α' * (w l : ℤ) ^ 2) -
            ((α + α') * v l) ^ 2) := sum_congr rfl fun l _ ↦ by grind [h_coord l]
      _ = 0 := by
          simp only [mul_pow, sum_sub_distrib, sum_add_distrib, ← mul_sum, huv_sq, ← hvw_sq]
          ring
  obtain rfl : u = w := funext fun l ↦ by
    simpa [hα.ne', hα'.ne', sub_eq_zero] using
      (sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 h_sq l (mem_univ l)
  have h_eq : u = v := funext fun l ↦ by nlinarith [h_coord l]
  exact ⟨h_eq, h_eq.symm⟩

/-- **Behrend's sets.** If `0 < L` and `(L H) ^ n ≤ o`, there is a set `S` of at least
`H ^ n / (n H ^ 2)` integers in `[0, o)` such that a congruence `(α + α') e₂ ≡ α e₁ + α' e₃`
modulo `o`, with `e₁, e₂, e₃ ∈ S`, `α, α' > 0` and `α + α' ≤ L`, forces `e₁ = e₂ = e₃`. -/
lemma exists_three_term_free {n H L o : ℕ} (hL : 0 < L) (ho : (L * H) ^ n ≤ o) :
    ∃ S : Finset ℕ,
      (∀ e ∈ S, e < o) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #S ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  -- Take the integers whose digits in base `L * H` form a vector on a large sphere in
  -- `{0, …, H - 1} ^ n`. A congruence between three of them is an equation between digit vectors,
  -- which makes one a mean of the other two; on a sphere this forces equality.
  obtain ⟨k, hk⟩ := exists_large_sphere n H
  -- `map (L * H) v` is the number with digits `v` in base `L * H`
  have h_lt (v : Fin n → ℕ) (hv : ∀ l : Fin n, v l < L * H) : map (L * H) v < o :=
    calc ∑ l : Fin n, v l * (L * H) ^ (l : ℕ) < (L * H) ^ n :=
          (finFunctionFinEquiv fun l : Fin n ↦ ⟨v l, hv l⟩).isLt
      _ ≤ o := ho
  have h_sphere {v : Fin n → ℕ} :
      v ∈ sphere n H k ↔ (∀ l : Fin n, v l < H) ∧ ∑ l : Fin n, v l ^ 2 = k := by
    simp [sphere, Behrend.mem_box]
  have h_digit (v : Fin n → ℕ) (hv : v ∈ sphere n H k) (l : Fin n) : v l < L * H :=
    ((h_sphere.1 hv).1 l).trans_le (Nat.le_mul_of_pos_left H hL)
  have h_digit_sub : ↑(sphere n H k) ⊆ {v : Fin n → ℕ | ∀ l : Fin n, v l < L * H} :=
    fun v hv l ↦ h_digit v hv l
  have h_injOn : Set.InjOn ⇑(Behrend.map (L * H)) ↑(sphere n H k) :=
    Set.InjOn.mono (f := ⇑(Behrend.map (L * H))) h_digit_sub (map_injOn (n := n) (d := L * H))
  refine ⟨(sphere n H k).image (map (L * H)), forall_mem_image.2 fun v hv ↦ h_lt v (h_digit v hv),
    by simpa [card_image_of_injOn h_injOn] using hk, ?_⟩
  simp only [forall_mem_image, h_sphere]
  rintro u ⟨hu, hu_sq⟩ v ⟨hv, hv_sq⟩ w ⟨hw, hw_sq⟩ α α' hα hα' h_sum h_cong
  -- both sides of the congruence have digits below `L * H`, so they are equal digit by digit
  have h_left (l : Fin n) : ((α + α') • v) l < L * H :=
    show (α + α') * v l < L * H by nlinarith [hv l]
  have h_right (l : Fin n) : (α • u + α' • w) l < L * H :=
    show α * u l + α' * w l < L * H by nlinarith [hu l, hw l]
  have h_mean : (α + α') • v = α • u + α' • w := by
    refine map_injOn h_left h_right (Nat.ModEq.eq_of_lt_of_lt ?_ (h_lt _ h_left) (h_lt _ h_right))
    simpa only [map_add, map_nsmul, smul_eq_mul] using h_cong
  exact (eq_of_add_mul_eq_of_sum_sq_eq hα hα' (fun l ↦ mod_cast congrFun h_mean l)
    (hu_sq.trans hv_sq.symm) (hv_sq.trans hw_sq.symm)).imp (congrArg _) (congrArg _)

/-- The infinite places `P.Φ s` of `E = P.E s` form the group `(ℤ/q₁)ˣ`, `q₁ = P.q₁ s`;
`P.placeOfInt s ν` is the place of the residue of an integer `ν` prime to `q₁`, and `P.placeClass`
reduces a place modulo a divisor of `q₁`. The place of `g = 1 + 3 l₀ q₀`, where `q₀ = P.q₀` and
`l₀ = 3 ^ (⌊log₃ s⌋ + 4)`, has order `2 ^ s` modulo some power `2 ^ (s + v)` that divides `q₁`. -/
lemma Parameters.exists_orderOf_placeClass_eq (P : Parameters) (s : ℕ) :
    ∃ (v : ℕ) (hv : 2 ^ (s + v) ∣ P.q₁ s),
      orderOf (P.placeClass hv (P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ))) = 2 ^ s := by
  -- Write `q₀ = 2 ^ v u` with `u` odd and `v ≥ 2`; then `g = 1 + 2 ^ v (3 l₀ u)`.
  obtain ⟨v, u, hu, hq₀⟩ : ∃ v u : ℕ, Odd u ∧ P.q₀ = 2 ^ v * u :=
    Nat.exists_eq_two_pow_mul_odd (ne P.q₀)
  have h_four : 2 ^ 2 ∣ 2 ^ v * u := (Nat.dvd_trans (by norm_num) P.dvd_q₀).trans hq₀.dvd
  have h_two_le : 2 ≤ v := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1
    ((hu.coprime_two_left.pow_left 2).dvd_of_dvd_mul_right h_four)
  set a : ℕ := 3 * l₀ s * u with ha
  have ha_odd : Odd a := by simp [ha, l₀, Nat.odd_mul, Nat.odd_pow_iff, hu, Nat.odd_iff.2]
  have ha_odd_int : ¬(2 : ℤ) ∣ (a : ℤ) :=
    fun h ↦ ha_odd.not_two_dvd_nat (Int.natCast_dvd_natCast.mp h)
  have h_order : orderOf (1 + 2 ^ v * (a : ℤ) : ZMod (2 ^ (s + v))) = 2 ^ s :=
    ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two v (by omega) (a : ℤ) ha_odd_int s
  refine ⟨v, ⟨a, by grind [towerDeg_eq]⟩, ?_⟩
  rw [← orderOf_units, P.placeClass_placeOfInt (by simp [isCoprime_one_left]), ← h_order, hq₀, ha]
  push_cast
  ring_nf

/-- Let `y` be a place whose class modulo the part of `q₁` prime to the prime `ℓ` is `± ℓ ^ i`.
Then the square of its class modulo every divisor of `q₁` prime to `ℓ` is `ℓ ^ (2 i)`. -/
lemma Parameters.placeClass_sq_eq (P : Parameters) {s ℓ i q : ℕ} (hℓ : ℓ.Prime) {y : P.Φ s} {ε : ℤˣ}
    (hy : (P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ) y).val = (ε : ℤ) * ℓ ^ i) (hq : q ∣ P.q₁ s)
    (h_coprime : ℓ.Coprime q) : (P.placeClass hq y).val ^ 2 = (ℓ : ZMod q) ^ (2 * i) := by
  have h_dvd : q ∣ ordCompl[ℓ] (P.q₁ s) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hq (hℓ.coprime_iff_not_dvd.1 h_coprime)
  have h_val : (P.placeClass hq y).val =
      ZMod.castHom h_dvd (ZMod q) (P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ) y).val := by
    rw [Parameters.placeClass, ← ZMod.unitsMap_comp h_dvd (Nat.ordCompl_dvd (P.q₁ s) ℓ)]
    simp [Parameters.placeClass, ZMod.unitsMap_def]
  rw [h_val, hy, map_mul, map_pow, map_intCast, map_natCast, mul_pow, ← Int.cast_pow,
    Int.isUnit_sq ε.isUnit, Int.cast_one, one_mul, ← pow_mul']

/-- In a commutative group, `(g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b` forces
`(a + b) e₂ ≡ a e₁ + b e₃` modulo the order of `g`. -/
lemma modEq_orderOf_of_div_pow_eq {G : Type*} [CommGroup G] {g : G} {e₁ e₂ e₃ a b : ℕ}
    (h_eq : (g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b) :
    (a + b) * e₂ ≡ a * e₁ + b * e₃ [MOD orderOf g] := by
  refine Nat.ModEq.add_right_cancel' (e₁ * b) (pow_eq_pow_iff_modEq.1 ?_)
  rw [div_pow, div_pow, div_eq_div_iff_mul_eq_mul] at h_eq
  calc g ^ ((a + b) * e₂ + e₁ * b) = g ^ (e₃ * b + e₁ * (a + b)) := by
        simpa only [← pow_mul, ← pow_add, mul_comm e₂] using h_eq
    _ = g ^ (a * e₁ + b * e₃ + e₁ * b) := by ring_nf

/-- If `(2 l₀ H) ^ n ≤ 2 ^ s` and `2 l₀ (L + 1) < 2 ^ s`, there is a set of at least
`H ^ n / (n H ^ 2)` places of class `-1` modulo `q₀` that is sparse for the primes `ℓ ≤ L`: it has
no places `σ, τ, ρ` with `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`, modulo the part
of `q₁` prime to `ℓ`. -/
lemma Parameters.exists_large_isSparse (P : Parameters) {s n H L : ℕ}
    (h_room : (2 * l₀ s * H) ^ n ≤ 2 ^ s) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #T ∧
      P.IsSparse s L T := by
  -- Take the places `-g ^ e`, with `g = 1 + 3 l₀ q₀` and `e` in Behrend's set to base `2 l₀ H`.
  -- For `ℓ = 2` these have no ratio `± ℓ ^ i` modulo `3 l₀`. For odd `ℓ`, three of them in a
  -- forbidden position give a congruence between their exponents, which Behrend's set allows only
  -- if they are equal; then `ℓ ^ (2 i) ≡ 1`, which is false as `ℓ` has a large order.
  let g : P.Φ s := P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ)
  obtain ⟨v, hv, h_order_g⟩ := P.exists_orderOf_placeClass_eq s
  let ψ : P.Φ s →* (ZMod (2 ^ (s + v)))ˣ := P.placeClass hv
  -- Behrend's set `S` of exponents below the order of `ψ g`, for the weights up to `2 l₀`
  obtain ⟨S, h_lt, h_card, h_free⟩ := exists_three_term_free (o := orderOf (ψ g))
    (by linarith [mul_lt_l₀ s]) (h_room.trans h_order_g.ge)
  -- the places `-g ^ e` are distinct modulo `2 ^ (s + v)`, and `≡ -1` modulo `3 l₀ q₀`
  let place (e : ℕ) : P.Φ s := P.placeOfInt s (-1) * g ^ e
  have h_inj : Set.InjOn place S := fun e he e' he' h ↦
    pow_injOn_Iio_orderOf (x := ψ g) (h_lt e he) (h_lt e' he')
      (by simpa only [map_pow] using congrArg ψ (mul_left_cancel h))
  have h_class {q : ℕ} (hq : q ∣ P.q₁ s) (hq' : q ∣ 3 * l₀ s * P.q₀) (e : ℕ) :
      P.placeClass hq (place e) = -1 := by
    rw [Units.ext_iff, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      P.placeClass_placeOfInt isCoprime_one_left.neg_left,
      P.placeClass_placeOfInt (by simp [isCoprime_one_left]), Int.cast_natCast, Nat.cast_succ,
      (ZMod.natCast_eq_zero_iff _ q).2 hq']
    simp
  refine ⟨S.image place, forall_mem_image.2 fun e _ ↦ h_class _ (dvd_mul_left P.q₀ (3 * l₀ s)) e,
    by rwa [card_image_of_injOn h_inj], ?_⟩
  rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_ratio_i, h_ratio_j⟩
  obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hσ
  obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 hτ
  obtain ⟨e₃, he₃, rfl⟩ := mem_image.1 hρ
  obtain rfl | h_odd := hℓ.eq_two_or_odd'
  · -- `ℓ = 2`: modulo `3 l₀ = 3 ^ c` the ratio is `1`, so `4 ^ i ≡ 1`; but `4` has order `l₀ > i`
    set c : ℕ := Nat.log 3 s + 5
    have h_dvd : 3 ^ c ∣ P.q₁ s := Dvd.dvd.mul_left (dvd_mul_right ..) P.q₀
    have h_dvd' : 3 ^ c ∣ 3 * l₀ s * P.q₀ := ⟨P.q₀, by rw [l₀, ← pow_succ']⟩
    have h_four : (1 + 3 : ZMod (3 ^ c)) ^ i = 1 := by
      have h_sq := P.placeClass_sq_eq hℓ h_ratio_i h_dvd (.pow_right c (by norm_num))
      norm_num [map_div, h_class h_dvd h_dvd', pow_mul] at h_sq ⊢
      exact h_sq.symm
    have h_order : orderOf (1 + 3 : ZMod (3 ^ c)) = l₀ s :=
      ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) _
    linarith [orderOf_le_of_pow_eq_one hi h_four]
  · -- `ℓ` odd: modulo `2 ^ (s + v)`, the `2 j`-th power of the first ratio and the `2 i`-th
    -- power of the second are both `ℓ ^ (2 i j)`
    have h_coprime_two (k : ℕ) : ℓ.Coprime (2 ^ k) := .pow_right _ (by simpa using h_odd)
    have h_sq_i : (ψ (place e₂ / place e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * i) :=
      P.placeClass_sq_eq hℓ h_ratio_i hv (h_coprime_two _)
    have h_sq_j : (ψ (place e₃ / place e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * j) :=
      P.placeClass_sq_eq hℓ h_ratio_j hv (h_coprime_two _)
    have h_rel : ψ (place e₂ / place e₁) ^ (2 * j) = ψ (place e₃ / place e₁) ^ (2 * i) := by
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, pow_mul _ 2, h_sq_i, h_sq_j]
      ring
    -- compare exponents of `g`: `2 j e₂ ≡ 2 (j - i) e₁ + 2 i e₃`
    obtain ⟨a, ha, rfl⟩ : ∃ a > 0, a + i = j := ⟨j - i, by omega, by omega⟩
    have h_cong : (2 * a + 2 * i) * e₂ ≡ 2 * a * e₁ + 2 * i * e₃ [MOD orderOf (ψ g)] := by
      have h_ψ (e : ℕ) : ψ (place e / place e₁) = ψ g ^ e / ψ g ^ e₁ := by
        simp only [place, mul_div_mul_left_eq_div, map_div, map_pow]
      exact modEq_orderOf_of_div_pow_eq (by rwa [← h_ψ e₂, ← h_ψ e₃, ← mul_add])
    obtain ⟨rfl, -⟩ : e₁ = e₂ ∧ e₂ = e₃ :=
      h_free e₁ he₁ e₂ he₂ e₃ he₃ (2 * a) (2 * i) (by omega) (by omega) (by omega) h_cong
    -- so `2 ^ (s + 1) ∣ ℓ ^ (2 i) - 1`, and the order of `ℓ` is too large for that
    have h_pow : (ℓ : ZMod (2 ^ (s + 1))) ^ (2 * i) = 1 := by
      simpa using (P.placeClass_sq_eq hℓ h_ratio_i P.two_pow_dvd_q₁ (h_coprime_two _)).symm
    have h_order : 2 ^ s ≤ (ℓ + 1) * (2 * i) :=
      two_pow_le_of_pow_eq_one (q := ℓ) hℓ.one_lt (by omega) (by simpa using h_pow)
    have h_small : (ℓ + 1) * (2 * i) ≤ (L + 1) * (2 * l₀ s) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h_order, h_small, hL]

/-- **A large sparse set of places.** The infinite places `P.Φ s` of `E = P.E s` form the group
`(ℤ/q₁)ˣ`. Let `0 < n`, `1 ≤ W ≤ 2 ^ s ≤ W ^ n`, `(2 l₀) ^ n ≤ W`, `3 l₀ n 2 ^ n ≤ W ^ 3` and
`2 l₀ (L + 1) < 2 ^ s`. There is a set of at least `towerDeg s / W ^ 6` places of class `-1` modulo
`q₀` that is sparse for the primes `ℓ ≤ L`: it has no places `σ, τ, ρ` with `τ / σ ≡ ± ℓ ^ i` and
`ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`, modulo the part of `q₁` prime to `ℓ`. -/
lemma Parameters.exists_isSparse (P : Parameters) {s n L : ℕ} {W : ℝ} (hn : 0 < n) (hW : 1 ≤ W)
    (h_lower : W ≤ 2 ^ s) (h_upper : 2 ^ s ≤ W ^ n) (h_room : (2 * l₀ s) ^ n ≤ W)
    (h_count : 3 * l₀ s * n * 2 ^ n ≤ W ^ 3) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s L T := by
  have hW_pos : 0 < W := one_pos.trans_le hW
  -- the side `H = 2 ^ k` of Behrend's cube has `H ^ n ≤ 2 ^ s / W < (2 H) ^ n`, so `H ≤ W`
  obtain ⟨k, hk_lower, hk_upper⟩ :
      ∃ k : ℕ, (2 ^ n) ^ k ≤ 2 ^ s / W ∧ 2 ^ s / W < (2 ^ n) ^ (k + 1) :=
    exists_nat_pow_near ((one_le_div hW_pos).2 h_lower) (one_lt_pow₀ one_lt_two hn.ne')
  rw [pow_right_comm, le_div_iff₀ hW_pos] at hk_lower
  rw [pow_right_comm, div_lt_iff₀ hW_pos, pow_succ', mul_pow] at hk_upper
  have hH : 2 ^ k ≤ W :=
    le_of_pow_le_pow_left₀ hn.ne' hW_pos.le (by grw [← h_upper, ← hk_lower, ← hW, mul_one])
  have h_fit : (2 * l₀ s * 2 ^ k) ^ n ≤ 2 ^ s := by
    rify
    grw [mul_pow _ (2 ^ k), h_room, ← hk_lower, mul_comm]
  obtain ⟨T, h_class, h_card, h_sparse⟩ := P.exists_large_isSparse h_fit hL
  refine ⟨T, h_class, ?_, h_sparse⟩
  push_cast at h_card
  calc (towerDeg s : ℝ) = 3 * l₀ s * 2 ^ s := by simp [towerDeg_eq]
    _ ≤ 3 * l₀ s * (2 ^ n * (2 ^ k) ^ n * W) := by grw [hk_upper]
    _ = (2 ^ k) ^ n / (n * (2 ^ k) ^ 2) * (3 * l₀ s * n * 2 ^ n * W * (2 ^ k) ^ 2) := by field
    _ ≤ #T * (W ^ 3 * W * W ^ 2) := by gcongr
    _ = #T * W ^ 6 := by ring

/-- Pigeonhole in the class group: given `h + 1` pairs `(I i, J i)` of finite places with
`I i * J i` principal, `h` the class number, there are `i ≠ j` with `I i * J j` principal. -/
lemma exists_ne_isPrincipal_mul {K : Type*} [Field K] [NumberField K]
    {I J : Fin (classNumber K + 1) → FinPlace K}
    (h_principal : ∀ i : Fin (classNumber K + 1), ((I i).asIdeal * (J i).asIdeal).IsPrincipal) :
    ∃ i j : Fin (classNumber K + 1), i ≠ j ∧ ((I i).asIdeal * (J j).asIdeal).IsPrincipal := by
  -- two of the `I i` have the same class, and the class of `J j` is the inverse of that of `I j`
  let c (v : FinPlace K) : ClassGroup (𝓞 K) :=
    mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have h_iff (v w : FinPlace K) : (v.asIdeal * w.asIdeal).IsPrincipal ↔ c v * c w = 1 := by
    simp only [c, ← map_mul, MulMemClass.mk_mul_mk, mk0_eq_one_iff]
  obtain ⟨i, j, hij, h_same : c (I i) = c (I j)⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (c ∘ I) (by simp [← classNumber.eq_1])
  exact ⟨i, j, hij, by simpa only [h_iff, h_same] using h_principal j⟩

/-- The conditions on each of the two primes `p₀`, `p₁` of admissible data, whose product
`M = p₀ p₁` is called the principal level: `p` is a prime `≡ 1` modulo `q₂² = P.q₂ s ^ 2` in
`[b ^ 10, b ^ 11]`, where `b = exp L`. -/
structure Parameters.IsPrincipalLevelPrime (P : Parameters) (s : ℕ) (L : ℝ) (p : ℕ) : Prop where
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `p ≡ 1` modulo `q₂²`. -/
  modEq_one : p ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p` lies in `[b ^ 10, b ^ 11]`. -/
  mem_Icc : (p : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)

/-- The product `M = p₀ p₁` of the two primes of the principal level lies in `[b ^ 20, b ^ 22]`,
where `b = exp L`. -/
lemma Parameters.IsPrincipalLevelPrime.mul_mem_Icc {P : Parameters} {s p₀ p₁ : ℕ} {L : ℝ}
    (hp₀ : P.IsPrincipalLevelPrime s L p₀) (hp₁ : P.IsPrincipalLevelPrime s L p₁) :
    ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22) :=
  ⟨by grw [Nat.cast_mul, ← hp₀.mem_Icc.1, ← hp₁.mem_Icc.1, ← pow_add],
    by grw [Nat.cast_mul, hp₀.mem_Icc.2, hp₁.mem_Icc.2, ← pow_add]⟩

/-- The primes `p₀`, `p₁`. Let `0 < W` and `(2 h + 2) W ≤ L`, with `h` the class number of `K`.
If each window `[U, U + W]` with `10 L ≤ U ≤ 11 L` holds the logarithm of a prime `≡ 1` modulo
`q₂² = P.q₂ s ^ 2`, there are two distinct such primes `p₀`, `p₁` in `[b ^ 10, b ^ 11]`,
`b = exp L`, whose product is the norm `α ᾱ` of an integer `α` of `K`. -/
lemma Parameters.exists_prime_pair_norm (P : Parameters) (s : ℕ) {W L : ℝ} (hW : 0 < W)
    (h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L)
    (h_window : ∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (p₀ p₁ : ℕ) (α : 𝓞 P.K),
      p₀ ≠ p₁ ∧
      P.IsPrincipalLevelPrime s L p₀ ∧
      P.IsPrincipalLevelPrime s L p₁ ∧
      α * star α = p₀ * p₁ := by
  -- one prime from each of the `h + 1` disjoint windows starting at `10 L + 2 i W`
  have h_shift (i : Fin (classNumber P.K + 1)) : 0 ≤ i * W ∧ 2 * i * W + W ≤ L :=
    ⟨by positivity, by nlinarith [(mod_cast i.is_le : (i : ℝ) ≤ classNumber P.K)]⟩
  have h_exists (i : Fin (classNumber P.K + 1)) : ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧
      log p ∈ Set.Icc (10 * L + 2 * i * W) (10 * L + 2 * i * W + W) :=
    h_window (10 * L + 2 * i * W) ⟨by linarith [h_shift i], by linarith [h_shift i]⟩
  choose p hp h_mod h_log using h_exists
  have h_level (i : Fin (classNumber P.K + 1)) : P.IsPrincipalLevelPrime s L (p i) := by
    have hp_pos : (0 : ℝ) < p i := mod_cast (hp i).pos
    refine ⟨hp i, h_mod i, ?_⟩
    simp only [Set.mem_Icc, ← exp_nat_mul, ← le_log_iff_exp_le hp_pos, ← log_le_iff_le_exp hp_pos,
      Nat.cast_ofNat]
    exact ⟨by linarith [h_shift i, (h_log i).1], by linarith [h_shift i, (h_log i).2]⟩
  have h_inj : p.Injective := .of_lt_imp_ne fun i j (hij : i.val + 1 ≤ j) h_eq ↦ by
    rify at hij
    have h_lower : 10 * L + 2 * j * W ≤ log (p i) := by simpa only [h_eq] using (h_log j).1
    nlinarith only [hW, (h_log i).2, h_lower, hij]
  -- each `p i` is `≡ 1` mod `q₁ d`, so it splits in `K` as `I i * J i`
  have h_split (i : Fin (classNumber P.K + 1)) : ∃ I J : FinPlace P.K,
      I.q = p i ∧ J.q = p i ∧ Ideal.span {↑(p i)} = I.asIdeal * J.asIdeal := by
    have : Fact (p i).Prime := ⟨hp i⟩
    obtain ⟨I, hI⟩ := FinPlace.exists_natCast_mem P.K (p i)
    have hI_norm : I.q = p i := by
      simp [q_eq_iff_chiK_ne_neg_one I hI,
        P.chiK_eq_one_of_modEq_one ((h_mod i).of_dvd (P.q₁_mul_d_dvd_q₂.pow two_ne_zero))]
    obtain ⟨J, -, ⟨-, h_inert : I.q = p i ^ 2⟩ | h_two⟩ := prime_inert_or_eq_mul I hI
    -- the inert case would give `p i = p i ^ 2`
    exacts [by nlinarith only [hI_norm, h_inert, (hp i).one_lt], ⟨I, J, h_two⟩]
  choose I J hI hJ hIJ using h_split
  -- pigeonhole: some `I i * J j` with `i ≠ j` is principal; a generator has norm `p i * p j`
  obtain ⟨i, j, hij : i ≠ j, α, hα : (I i).asIdeal * (J j).asIdeal = .span {α}⟩ :=
    exists_ne_isPrincipal_mul (I := I) (J := J) fun i ↦ ⟨p i, (hIJ i).symm⟩
  exact ⟨p i, p j, α, h_inj.ne hij, h_level i, h_level j,
    by simp [← absNorm_span_eq_mul_star, ← hα, hI, hJ]⟩

/-- A prime `N ≡ 1` modulo `4` is a sum `a ^ 2 + b ^ 2` of two squares (Fermat), hence the norm
`y ȳ` of `y = a + b i` in the CM field `E = P.E s`, which contains `i`. -/
lemma Parameters.exists_mul_star_eq_prime (P : Parameters) (s : ℕ) {N : ℕ} (hN : N.Prime)
    (h_mod : N ≡ 1 [MOD 4]) : ∃ y : 𝓞 (P.E s), y * star y = N := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨a, b, hab : a ^ 2 + b ^ 2 = N⟩ := Nat.Prime.sq_add_sq (h_mod.trans_ne (by norm_num))
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 (P.E s), i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  refine ⟨a + b * i, ?_⟩
  simp only [← hab, star_add, star_mul, hi_star, star_natCast, Nat.cast_add, Nat.cast_pow]
  linear_combination -(b : 𝓞 (P.E s)) ^ 2 * hi_sq

/-- For `1 < q` and `1 < z`, the least power of `q` that is at least `z` is some `q ^ (e + 1)` with
`q ^ e < z`. -/
lemma exists_isLeast_pow {q : ℕ} {z : ℝ} (hq : 1 < q) (hz : 1 < z) :
    ∃ e : ℕ, IsLeast {n : ℕ | (∃ j : ℕ, n = q ^ j) ∧ z ≤ n} (q ^ (e + 1)) ∧ (q : ℝ) ^ e < z := by
  have h_exists : ∃ j : ℕ, z ≤ (q : ℝ) ^ j :=
    (pow_unbounded_of_one_lt z (mod_cast hq)).imp fun _ ↦ le_of_lt
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h_exists) (by simpa using hz)
  have h_le : z ≤ (q : ℝ) ^ (e + 1) := by simpa [he] using Nat.find_spec h_exists
  refine ⟨e, ⟨⟨⟨_, rfl⟩, mod_cast h_le⟩, ?_⟩, not_le.1 (Nat.find_min h_exists (by omega))⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Nat.pow_le_pow_right hq.le (he.ge.trans (Nat.find_min' h_exists (mod_cast hj)))

/-- The ranks at `x = exp y`, `y ≥ 2`. The least power `m` of `2` with `m ≥ √x` is at most `2 √x`,
and the least power `r` of `3` with `r ≥ x⁵` is at most `3 x⁵`. Both have a positive exponent, and
for `m = 2 ^ (e + 1)` the exponent `s = 22 (e + 1)` is at most `32 log x`. -/
lemma exists_isLeast_two_pow_three_pow {y : ℝ} (hy : 2 ≤ y) :
    ∃ m r s : ℕ,
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (5 * y) ≤ n} r ∧
      m ≤ 2 * exp (y / 2) ∧
      r ≤ 3 * exp (5 * y) ∧
      (∃ e : ℕ, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22) ∧
      (∃ e : ℕ, r = 3 ^ (e + 1)) ∧
      s ≤ 32 * y := by
  obtain ⟨a, hm, hm_pred_lt : ((2 : ℕ) : ℝ) ^ a < exp (y / 2)⟩ :=
    exists_isLeast_pow (z := exp (y / 2)) one_lt_two (by bound)
  obtain ⟨c, hr, hr_pred_lt : ((3 : ℕ) : ℝ) ^ c < exp (5 * y)⟩ :=
    exists_isLeast_pow (q := 3) (z := exp (5 * y)) (by simp) (by bound)
  refine ⟨2 ^ (a + 1), 3 ^ (c + 1), (a + 1) * 22, hm, hr, by simpa [pow_succ'] using hm_pred_lt.le,
    by simpa [pow_succ'] using hr_pred_lt.le, ⟨a, rfl, rfl⟩, ⟨c, rfl⟩, ?_⟩
  -- `a log 2 < y / 2` and `2 ≤ y`
  rw [← log_lt_iff_lt_exp (by positivity), log_pow, Nat.cast_ofNat] at hm_pred_lt
  push_cast
  nlinarith [log_two_gt_d9]

/-- The inequality `2 l₀ (k t + 1) < 2 ^ s` for `k = r + 1 - m`, `t = 5 r` and
`l₀ = 3 ^ (⌊log₃ s⌋ + 4)`, the bound on the exponents in `Parameters.IsSparse`. It holds when
`0 < y`, `10⁶ y ≤ exp y`, `exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`, `2 ^ s = m ^ 22` and
`l₀ ≤ 2592 y`. -/
lemma mul_rank_lt_two_pow {y : ℝ} {m r s : ℕ} (hy : 0 < y) (h_large : 1e6 * y ≤ exp y)
    (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hl : l₀ s ≤ 2592 * y) : 2 * l₀ s * ((r + 1 - m) * (5 * r) + 1) < 2 ^ s := by
  have h_rank : (((r + 1 - m) * (5 * r) + 1 : ℕ) : ℝ) ≤ 46 * exp (5 * y) ^ 2 := by
    have hm_pos : 0 < m := mod_cast (exp_pos _).trans_le hm
    grw [show r + 1 - m ≤ r by omega]
    push_cast
    grw [hr, hr]
    linarith [one_le_pow₀ (n := 2) (one_le_exp (x := 5 * y) (by positivity))]
  rw [h_pow, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ 2 * (2592 * y) * (46 * exp (5 * y) ^ 2) := by grw [h_rank, hl, Nat.cast_ofNat]
    _ < 1e6 * y * exp (5 * y) ^ 2 := by nlinarith [mul_pos hy (pow_pos (exp_pos (5 * y)) 2)]
    _ ≤ exp y * exp (5 * y) ^ 2 := by gcongr
    _ = exp (y / 2) ^ 22 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      ring_nf
    _ ≤ m ^ 22 := by gcongr

/-- The modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` if `2 ≤ y`, `0 < W`, `s ≤ 32 y` and
`99 q₀ d y ≤ n log W`. -/
lemma Parameters.q₂_sq_le (P : Parameters) {s n : ℕ} {y W : ℝ} (hy : 2 ≤ y) (hW : 0 < W)
    (hs : s ≤ 32 * y) (hn : 99 * P.q₀ * P.d * y ≤ n * log W) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n := by
  have h_prod : (0 : ℝ) ≤ P.q₀ * P.d := by positivity
  rw [Parameters.q₂, ← pow_mul, Nat.cast_pow, Nat.cast_mul]
  refine pow_le_of_le_log hW ?_
  grw [log_pow, ← hn, log_le_self h_prod]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hs h_prod, mul_le_mul_of_nonneg_right hy h_prod]

/-- For `0 ≤ W`, the logarithm of the integer `⌊exp W⌋` lies in `[W - 1, W]`. -/
lemma log_floor_exp_mem_Icc {W : ℝ} (hW : 0 ≤ W) : log ⌊exp W⌋₊ ∈ Set.Icc (W - 1) W := by
  have h_one : (1 : ℝ) ≤ ⌊exp W⌋₊ := mod_cast Nat.floor_pos.2 (one_le_exp hW)
  rw [Set.mem_Icc, le_log_iff_exp_le (by linarith), log_le_iff_le_exp (by linarith), exp_sub,
    div_le_iff₀ (exp_pos 1)]
  -- `exp W ≤ ⌊exp W⌋ e`, since `exp W < ⌊exp W⌋ + 1 ≤ 2 ⌊exp W⌋` and `2 ≤ e`
  exact ⟨by nlinarith [Nat.lt_floor_add_one (exp W), add_one_le_exp 1], Nat.floor_le (exp_pos W).le⟩

/-- The least multiple of `q` that exceeds `exp U` has logarithm in `[U, U + 1]` if `q ≤ exp U`. -/
lemma exists_isLeast_dvd_and_exp_lt {q : ℕ} {U : ℝ} (hq : 0 < q) (h_le : q ≤ exp U) :
    ∃ b : ℕ, IsLeast {b : ℕ | q ∣ b ∧ exp U < b} b ∧ log b ∈ Set.Icc U (U + 1) := by
  have hq' : (0 : ℝ) < q := mod_cast hq
  have h_lt_iff (c : ℕ) : exp U < (q * c : ℕ) ↔ ⌊exp U / q⌋₊ < c := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀' hq', Nat.cast_mul]
  have h_lt : exp U < (q * (⌊exp U / q⌋₊ + 1) : ℕ) := (h_lt_iff _).2 (Nat.lt_succ_self _)
  refine ⟨_, ⟨⟨dvd_mul_right .., h_lt⟩, ?_⟩, (le_log_iff_exp_le (by positivity)).2 h_lt.le, ?_⟩
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact Nat.mul_le_mul_left q ((h_lt_iff c).1 hc)
  · have h_floor : q * ⌊exp U / q⌋₊ ≤ exp U := (le_div_iff₀' hq').1 (Nat.floor_le (by positivity))
    rw [log_le_iff_le_exp (by positivity), exp_add, Nat.cast_mul, Nat.cast_succ]
    nlinarith [add_one_le_exp 1, exp_pos U]

/-- `W ^ n exp W ≤ exp (W ^ 6)` if `1 ≤ W` and `n + 1 ≤ W`. -/
lemma pow_mul_exp_le_exp_pow_six {n : ℕ} {W : ℝ} (hW : 1 ≤ W) (hn : n + 1 ≤ W) :
    W ^ n * exp W ≤ exp (W ^ 6) :=
  calc W ^ n * exp W ≤ exp W ^ n * exp W := by
        gcongr
        linarith [add_one_le_exp W]
    _ = exp ((n + 1) * W) := by rw [← exp_nat_mul, ← exp_add, add_one_mul]
    _ ≤ exp (W ^ 6) := by grw [hn, ← sq, pow_le_pow_right₀ hW (by norm_num : 2 ≤ 6)]

/-- The scale `b`, the least multiple of `q x₁` above `exp (W ^ 6)`, where `x₁ = ⌊exp W⌋` and
`q ≤ W ^ n`: `log b` lies in `[W ^ 6, W ^ 6 + 1]`, and `log log b` in `[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc {q n : ℕ} {W : ℝ} (hq : 0 < q) (hW : 1 ≤ W)
    (hn : n + 1 ≤ W) (hq_le : q ≤ W ^ n) :
    ∃ b : ℕ, IsLeast {b : ℕ | q * ⌊exp W⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hW_pow : 1 ≤ W ^ 6 := one_le_pow₀ hW
  have h_step_le : (q * ⌊exp W⌋₊ : ℕ) ≤ exp (W ^ 6) := by
    grw [← pow_mul_exp_le_exp_pow_six hW hn, Nat.cast_mul, hq_le, Nat.floor_le (exp_pos W).le]
  obtain ⟨b, hb, h_lower, h_upper⟩ := exists_isLeast_dvd_and_exp_lt
    (mul_pos hq (Nat.floor_pos.2 (one_le_exp (by linarith)))) h_step_le
  have h_log_pow : log (W ^ 6) = 6 * log W := by simp
  refine ⟨b, hb, ⟨h_lower, h_upper⟩, h_log_pow.ge.trans (log_le_log (by linarith) h_lower), ?_⟩
  rw [← h_log_pow, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp 1]

/-- Let `2 ≤ y`, `0 < n`, `10⁶ y ≤ W ≤ exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`,
`2 ^ s = m ^ 22 ≤ W ^ n`, `s ≤ 32 y`, `(5184 y) ^ n ≤ W` and `7776 y n 2 ^ n ≤ W`. At least
`towerDeg s / W ^ 6` places of class `-1` modulo `q₀` form a set that is sparse for the primes
`ℓ ≤ k t`, where `k = r + 1 - m` and `t = 5 r`: it has no places `σ, τ, ρ` with `τ / σ ≡ ± ℓ ^ i`
and `ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`, modulo the part of `q₁` prime to `ℓ`
(`Parameters.IsSparse`). -/
lemma Parameters.exists_isSparse_of_ranks (P : Parameters) {m r s n : ℕ} {y W : ℝ} (hy : 2 ≤ y)
    (hn : 0 < n) (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hs : s ≤ 32 * y) (hW : W ≤ exp (y / 2)) (h_upper : 2 ^ s ≤ W ^ n) (h_large : 1e6 * y ≤ W)
    (h_room : (5184 * y) ^ n ≤ W) (h_count : 7776 * y * n * 2 ^ n ≤ W) :
    ∃ T : Finset (P.Φ s), (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s ((r + 1 - m) * (5 * r)) T := by
  have hW_one : 1 < W := by linarith
  have h_lower : W ≤ 2 ^ s :=
    calc W ≤ m ^ 22 := (hW.trans hm).trans (le_self_pow₀ (by linarith) (by norm_num))
      _ = 2 ^ s := mod_cast h_pow.symm
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h, hW_one.not_ge] at h_lower
  have hl : l₀ s ≤ 2592 * y := by linarith [show (l₀ s : ℝ) ≤ 81 * s from mod_cast l₀_le_mul hs_ne]
  have h_exp : 1e6 * y ≤ exp y := (h_large.trans hW).trans (exp_le_exp.2 (by linarith))
  refine P.exists_isSparse hn hW_one.le h_lower h_upper ?_ ?_
    (mul_rank_lt_two_pow (by linarith) h_exp hm hr h_pow hl)
  · grw [← h_room, hl, ← mul_assoc, show (2 * 2592 : ℝ) = 5184 by norm_num]
  · grw [hl, ← le_self_pow₀ hW_one.le three_ne_zero]
    linarith

/-- The level `N`. Let `E = P.E s = K(ζ_{q₁})` with `K = ℚ(√-d)`, `d = P.d` and `q₁ = P.q₁ s`. Let
`b = exp L` with `7 ≤ L` and `W ^ 2 ≤ L`, let `2 ≤ m`, let the weights `κ τ` at the infinite places
`τ` of `E` lie in `[1, b]` and `M` in `[b ^ 20, b ^ 22]`, and let `q₁ d ≤ b`. Let each window
`[U, U + W]` with `m L ≤ U ≤ 24 m L` hold the logarithm of a prime `≡ 1` modulo `q₂²`. There is such
a prime `N` with `log N₋ ≤ log N ≤ log N₋ + √L` and `N = y ȳ` for an integer `y` of `E`. -/
lemma Parameters.exists_prime_log_mem_Icc_mul_star_eq (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ}
    {W L : ℝ} (hm_two : 2 ≤ m) (hL_seven : 7 ≤ L) (hW_sq : W ^ 2 ≤ L)
    (hκ_mem : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (hM_mem : (M : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22)) (h_cond : (P.q₁ s * P.d : ℕ) ≤ exp L)
    (h_window : ∀ U ∈ Set.Icc (m * L) (24 * m * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (N : ℕ) (y : 𝓞 (P.E s)), N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
      log N ∈ Set.Icc (P.logLevelMin s m κ M L) (P.logLevelMin s m κ M L + √L) ∧
      y * star y = N := by
  obtain ⟨N, hN, h_mod, h_lower, h_upper⟩ :=
    h_window _ (P.logLevelMin_mem_Icc hm_two hL_seven hκ_mem hM_mem h_cond)
  have h_four : 4 ∣ P.q₂ s ^ 2 :=
    calc 4 ∣ P.q₀ := .trans (by norm_num) P.dvd_q₀
      _ ∣ P.q₁ s * P.d := (dvd_mul_right P.q₀ (towerDeg s)).mul_right P.d
      _ ∣ P.q₂ s ^ 2 := P.q₁_mul_d_dvd_q₂.pow two_ne_zero
  obtain ⟨y, hy⟩ := P.exists_mul_star_eq_prime s hN (h_mod.of_dvd h_four)
  exact ⟨N, y, hN, h_mod, ⟨h_lower, by grw [h_upper, le_sqrt_of_sq_le hW_sq]⟩, hy⟩

/-- For any proposition `p`, the value `if p then b else x * b / x₁` (natural-number division) lies
in `[1, b]` if `1 ≤ x ≤ x₁ ≤ b`. -/
lemma ite_mul_div_mem_Icc {x x₁ b : ℕ} (hx : 1 ≤ x) (hx₁ : x ≤ x₁) (hb : x₁ ≤ b) (p : Prop)
    [Decidable p] : (if p then b else x * b / x₁) ∈ Set.Icc 1 b := by
  split_ifs
  exacts [⟨by omega, le_rfl⟩, ⟨Nat.div_pos (hb.trans (Nat.le_mul_of_pos_left b hx)) (by omega),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hx₁)⟩]

lemma exp_five_mul_log {x : ℝ} (hx : 0 < x) : exp (5 * log x) = x ^ 5 := by
  simpa [exp_log hx] using exp_nat_mul (log x) 5

lemma rpow_div_six_pow_six (x : ℕ) (ε : ℝ) : ((x : ℝ) ^ (ε / 6)) ^ 6 = (x : ℝ) ^ ε := by
  simp [← rpow_mul_natCast x.cast_nonneg]

/-! ### Admissible data -/

/-- The admissible data at the integer `x` and the real `W`. The ranks `m`, `r`, the exponent `s`
and the scales `x₁ = ⌊exp W⌋` and `b` are determined by `x` and `W`; the set `T` of `b`-places (the
infinite places of `P.E s` that get the weight `b`), the
primes `p₀ = g 0`, `p₁ = g 1`, `N` and the elements `α`, `β` with `α ᾱ = p₀ p₁` and `β β̄ = N` are
any with the listed properties. -/
structure Parameters.IsAdmissibleData (P : Parameters) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- `m` is the least power of `2` with `m ≥ √x`. -/
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  /-- `r` is the least power of `3` with `r ≥ x⁵`. -/
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  /-- `s = 22 log₂ m`. -/
  two_pow_eq : 2 ^ s = m ^ 22
  /-- `b` is the least multiple of `q₁ x₁` that exceeds `exp (W ^ 6)`. -/
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_eq_neg_one : ∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1
  /-- There are at least `towerDeg s / log b` of them. -/
  towerDeg_le : towerDeg s ≤ #T * log b
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (g i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : g.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  /-- The norm of `α` is `p₀ p₁`. -/
  α_mul_star : α * star α = g 0 * g 1
  /-- The level `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, for the weights `b` on `T` and `x b / x₁` elsewhere. -/
  log_N_mem :
    let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
    log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (log b))
      (P.logLevelMin s m κ (g 0 * g 1) (log b) + √(log b))
  /-- `β` times its complex conjugate is `N`. -/
  β_mul_star : β * star β = N

/-- The fields of the admissible data `D` are the given values, with `x₁ = ⌊exp W⌋`. The arguments
are those of `Parameters.IsAdmissibleData`. The heterogeneous equality `≍` is used where the type of
a field depends on `D.towerExp`. -/
structure Data.HasFields {P : Parameters} (D : Data P) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `x₁` is `⌊exp W⌋`. -/
  natX₁_eq : D.natX₁ = ⌊exp W⌋₊
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s
  /-- The set of `b`-places is `T`. -/
  bPlaces_heq : D.bPlaces ≍ T
  /-- The primes `p₀`, `p₁` are `g 0`, `g 1`. -/
  levelPrime_eq : D.levelPrime = g
  /-- The integer of `K` of norm `p₀ p₁` is `α`. -/
  piMBar_eq : D.piMBar = α
  /-- The level is `N`. -/
  N_eq : D.N = N
  /-- The integer of `E` whose product with its conjugate is the level is `β`. -/
  piN_heq : D.piN ≍ β

/-- `W` is a large scale for `y` with exponent `n`: `W` is small against `x = exp y` and large
against the parameters, `n` and the multiples of `y` and `y ^ n` listed below; `n` is so large that
`q₂² ≤ W ^ n` for `s ≤ 32 y` (`Parameters.q₂_sq_le`). -/
structure Parameters.IsLargeScale (P : Parameters) (n : ℕ) (y W : ℝ) : Prop where
  /-- `(e W ^ 6) ^ 100 ≤ x`. -/
  log_W_le : 100 * (6 * log W + 1) ≤ y
  /-- `log W` is large against `P.constantBound`, a bound for the constants that depend on `q₀` and
  `d` only. -/
  const_le : 1e12 * P.constantBound ≤ log W
  /-- `W` is large against `y`. -/
  mul_y_le_W : 2e6 * y ≤ W
  /-- `W` is large against the class number of `K`. -/
  classNumber_le : 2 * classNumber P.K + 2 ≤ W
  /-- `n` is positive. -/
  n_pos : 0 < n
  /-- `n` is small against `W`. -/
  add_one_le : n + 1 ≤ W
  /-- `n log W` is large against `log q₂²`. -/
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * log W
  /-- Room for a set of Behrend's type. -/
  pow_le : (5184 * y) ^ n ≤ W
  /-- The loss in the size of that set. -/
  mul_two_pow_le : 7776 * y * n * 2 ^ n ≤ W

/-- For `0 < ε < 1 / 100` there is an `n` such that `W = x ^ (ε / 6)` is a large scale for
`y = log x` with exponent `n` at every large integer `x`: `0 < n`, `100 (6 log W + 1) ≤ y`,
`99 q₀ d y ≤ n log W`, and `W` is at least `2 · 10⁶ y`, `(5184 y) ^ n`, `7776 y n 2 ^ n`, `n + 1`,
`2 h + 2` with `h` the class number of `K = P.K`, and `exp (10¹² c)`, where `c = P.constantBound`
bounds the constants that depend on `q₀ = P.q₀` and `d = P.d` only. -/
lemma Parameters.exists_eventually_isLargeScale (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∃ n : ℕ, ∀ᶠ x : ℕ in atTop, P.IsLargeScale n (log x) ((x : ℝ) ^ (ε / 6)) := by
  have hε_six : 0 < ε / 6 := by positivity
  obtain ⟨n, hn, hn_pos⟩ : ∃ n : ℕ, 99 * P.q₀ * P.d < n * (ε / 6) ∧ 0 < n := by
    simpa [div_lt_iff₀ hε_six] using exists_nat_gt (99 * P.q₀ * P.d / (ε / 6) ⊔ 0)
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop hε_six).comp tendsto_natCast_atTop_atTop
  have h_pow_le (c : ℝ) (j : ℕ) : ∀ᶠ x : ℕ in atTop, c * log x ^ j ≤ (x : ℝ) ^ (ε / 6) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop j hε_six).const_mul_left c).eventuallyLE] with x hx
    simpa [abs_of_nonneg (rpow_nonneg x.cast_nonneg _)] using (le_norm_self _).trans hx
  use n
  filter_upwards [eventually_gt_atTop 0, h_pow_le 2e6 1, h_pow_le (5184 ^ n) n,
    h_pow_le (7776 * n * 2 ^ n) 1, hW.eventually_ge_atTop (exp (1e12 * P.constantBound)),
    hW.eventually_ge_atTop (2 * classNumber P.K + 2), hW.eventually_ge_atTop (n + 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (100 / (1 - 100 * ε))]
    with x hx h_large h_room h_count h_const h_classNumber hn_le
      (h_small : 100 / (1 - 100 * ε) ≤ log x)
  have h_log : log ((x : ℝ) ^ (ε / 6)) = ε / 6 * log x := log_rpow (mod_cast hx) _
  exact
    { log_W_le := by linarith only [h_log, (div_le_iff₀ (by linarith)).1 h_small]
      const_le := (le_log_iff_exp_le (by positivity)).2 h_const
      mul_y_le_W := by simpa only [pow_one] using h_large
      classNumber_le := h_classNumber, n_pos := hn_pos, add_one_le := hn_le
      le_mul_log_W := by grw [h_log, hn, mul_assoc]
      pow_le := by rwa [mul_pow]
      mul_two_pow_le := by linarith only [h_count] }

namespace Parameters.IsLargeScale

variable {P : Parameters} {n s : ℕ} {y W : ℝ}

/-- A large scale `W` (`Parameters.IsLargeScale`) is at least `1`. -/
lemma one_le (h_scale : P.IsLargeScale n y W) : 1 ≤ W := by
  linarith [h_scale.add_one_le, n.cast_nonneg (α := ℝ)]

/-- If `W` is a large scale for `y` (`Parameters.IsLargeScale`), then `100 ≤ y`. -/
lemma hundred_le (h_scale : P.IsLargeScale n y W) : 100 ≤ y := by
  linarith [h_scale.log_W_le, log_nonneg h_scale.one_le]

/-- At a large scale `W`, the modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` for `s ≤ 32 y`. -/
lemma q₂_sq_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n :=
  P.q₂_sq_le (by linarith [h_scale.hundred_le]) (one_pos.trans_le h_scale.one_le) hs
    h_scale.le_mul_log_W

/-- At a large scale `W`, `q₁ d ≤ W ^ n` for `s ≤ 32 y`, as `q₁ d` divides `q₂²`. -/
lemma q₁_mul_d_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    (P.q₁ s * P.d : ℕ) ≤ W ^ n := by
  grw [Nat.le_of_dvd (NeZero.pos _) (P.q₁_mul_d_dvd_q₂.pow two_ne_zero), h_scale.q₂_sq_le hs]

/-- At a large scale `W`, `2 ^ s ≤ W ^ n` for `s ≤ 32 y`, as `2 ^ s` divides `q₁ d`. -/
lemma two_pow_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : 2 ^ s ≤ W ^ n :=
  (h_scale.q₁_mul_d_le hs).trans' <| mod_cast Nat.le_of_dvd (mul_pos (NeZero.pos _) P.d_prime.pos)
    (((pow_dvd_pow 2 s.le_succ).trans P.two_pow_dvd_q₁).mul_right P.d)

/-- Let `W` be a large scale for `y` with exponent `n` under the parameters `P`
(`Parameters.IsLargeScale`). If `s ≤ 32 y` and `W ^ 6 ≤ L`, then `P.q₁ s * P.d ≤ exp L`. -/
lemma q₁_mul_d_le_exp (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) {L : ℝ} (hL : W ^ 6 ≤ L) :
    (P.q₁ s * P.d : ℕ) ≤ exp L := by
  have hW : 0 ≤ W := zero_le_one.trans h_scale.one_le
  grw [h_scale.q₁_mul_d_le hs, ← hL,
    ← pow_mul_exp_le_exp_pow_six h_scale.one_le h_scale.add_one_le, ← one_le_exp hW, mul_one]

/-- Let the real `W` be a large scale for the real `y`, and let `s` be a natural number with
`s ≤ 32 y`. The least multiple `b` of `P.q₁ s * ⌊exp W⌋` above `exp (W ^ 6)` is positive, in the
form `exp (log b) = b`; it has `log b` in `[W ^ 6, W ^ 6 + 1]` and `log log b` in
`[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    ∃ b : ℕ, IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b ∧
      exp (log b) = b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hq₁_le : P.q₁ s ≤ W ^ n := by
    grw [Nat.le_mul_of_pos_right (P.q₁ s) P.d_prime.pos, h_scale.q₁_mul_d_le hs]
  obtain ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, h_log⟩ :=
    New.exists_isLeast_dvd_log_log_mem_Icc (NeZero.pos (P.q₁ s)) h_scale.one_le h_scale.add_one_le
      hq₁_le
  exact ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, exp_log ((exp_pos (W ^ 6)).trans hb_lt), h_log⟩

end Parameters.IsLargeScale

/-- Let `W` be a large scale for `log x`, and let admissible data at `x` and `W` be given. A term
`D : Data P` bundles such objects and scales `x`, `x₁` with the inequalities `(log b) ^ 100 ≤ x`,
`x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b`, `(log x₁) ^ 6 ≤ log b`, `10¹² P.constantBound ≤ log log b`,
`m ∈ [√x, 2 √x]` and `r ∈ [x⁵, 3 x⁵]`. There is a `D` whose fields equal the given objects, with
`x₁ = ⌊exp W⌋` (`Data.HasFields`). Moreover `W - 1 ≤ log x₁` and `W ^ 6 ≤ log b ≤ W ^ 6 + 1`. -/
lemma Parameters.IsAdmissibleData.exists_hasFields {P : Parameters} {x n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h_adm : P.IsAdmissibleData x W m r s b T g α N β) (h_scale : P.IsLargeScale n (log x) W) :
    ∃ D : Data P,
      D.HasFields x W m r s b T g α N β ∧
      W - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hy : 100 ≤ log x := h_scale.hundred_le
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  -- The ranks are those of `exists_isLeast_two_pow_three_pow`, and `b` is that of
  -- `exists_isLeast_dvd_log_log_mem_Icc`.
  obtain ⟨m', r', s', hm, hr, hm_upper, hr_upper, ⟨e, hm_pow, hs_eq⟩, hr_pow, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  obtain rfl : m = m' := h_adm.isLeast_m.unique (by simpa [exp_half, exp_log hx_pos] using hm)
  obtain rfl : r = r' := h_adm.isLeast_r.unique (by simpa [exp_five_mul_log hx_pos] using hr)
  obtain rfl : s = s' := Nat.pow_right_injective le_rfl <|
    show 2 ^ s = 2 ^ s' by rw [h_adm.two_pow_eq, hs_eq, pow_mul, ← hm_pow]
  obtain ⟨b', hb, hb_eq, h_log_b, h_log_log_lower, h_log_log_upper⟩ :=
    h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  obtain rfl : b = b' := h_adm.isLeast_b.unique hb
  obtain ⟨⟨-, hm_lower : exp (log x / 2) ≤ m⟩, -⟩ := hm
  obtain ⟨⟨-, hr_lower : exp (5 * log x) ≤ r⟩, -⟩ := hr
  obtain ⟨⟨hb_dvd : P.q₁ s * ⌊exp W⌋₊ ∣ b, -⟩, -⟩ := hb
  obtain ⟨hx₁_lower : W - 1 ≤ log ⌊exp W⌋₊, hx₁_upper : log ⌊exp W⌋₊ ≤ W⟩ :=
    log_floor_exp_mem_Icc (zero_le_one.trans hW_one)
  have hb_large : 2e8 * W ≤ log b := by
    nlinarith only [pow_le_pow_right₀ hW_one (by norm_num : 2 ≤ 6), h_log_b.1, h_scale.mul_y_le_W,
      hy]
  have h_log_log : log (log ⌊exp W⌋₊) ≤ log W :=
    log_le_log (by linarith [h_scale.mul_y_le_W]) hx₁_upper
  -- the fields not listed are the fields of `h_adm` of the same name
  let D : Data P :=
    { h_adm with
      m, r, towerExp := s, levelPrime := g, N
      natX := x, natX₁ := ⌊exp W⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp W⌋₊, logB := log b
      bPlaces := T, piMBar := α, piN := β
      levelPrime_prime := h_adm.levelPrime_prime
      levelPrime_modEq_one_q₂_sq := h_adm.levelPrime_modEq_one
      levelPrime_injective := h_adm.levelPrime_injective
      N_modEq_one_q₂_sq := h_adm.N_modEq_one
      weight τ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (by linarith)))
      exp_logB := hb_eq
      constantBound_le := by linarith [h_scale.const_le, log_nonneg hW_one]
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith [h_scale.mul_y_le_W]
      logX₁_le_logB := by linarith
      log_logX₁_le_log_logB := by linarith
      m_mem := ⟨hm_lower, hm_upper⟩, r_mem := ⟨hr_lower, hr_upper⟩
      exists_m_eq_two_pow := ⟨e, hm_pow, hs_eq⟩, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb_dvd, weight_eq _ := rfl
      placeClass_of_mem_bPlaces := h_adm.placeClass_eq_neg_one
      towerDeg_le_card_bPlaces_mul := h_adm.towerDeg_le
      levelPrime_mem i := by simpa only [hb_eq] using h_adm.levelPrime_mem i
      piMBar_mul_star := h_adm.α_mul_star, piN_mul_star := h_adm.β_mul_star }
  have h_fields : D.HasFields x W m r s b T g α N β :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, .rfl, rfl, rfl, rfl, .rfl⟩
  exact ⟨D, h_fields, hx₁_lower, h_log_b⟩

/-- **Admissible data are fields of the data.** Let `0 < ε < 1 / 100`. For every large enough
integer `x`, any admissible data (`Parameters.IsAdmissibleData`) at `x` and `W = x ^ (ε / 6)` are
the fields of some `D : Data P` (`Data.HasFields`). This `D` has `x ^ (ε / 6) - 1 ≤ D.logX₁`, and
`D.logB` lies in `[x ^ ε, x ^ ε + 1]`. -/
theorem eventually_exists_data_of_isAdmissibleData (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∀ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ)
      (β : 𝓞 (P.E s)), P.IsAdmissibleData x ((x : ℝ) ^ (ε / 6)) m r s b T g α N β →
      ∃ D : Data P,
        D.HasFields x ((x : ℝ) ^ (ε / 6)) m r s b T g α N β ∧
        (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
        D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  filter_upwards [h_scale] with x hx m r s b T g α N β h_adm
  simpa only [rpow_div_six_pow_six] using h_adm.exists_hasFields hx

/-- Let `W` be a large scale for `y = log x` with exponent `n`. Let the windows `[U, U + W]` with
`W ≤ U ≤ W ^ (n + 7)` hold logarithms of primes `≡ 1` modulo the powers `(q₀ d) ^ k ≤ W ^ (n + 7)`,
`k > 1`. Then admissible data exist at `x` and `W`: the least powers `m ≥ √x` of `2` and `r ≥ x⁵` of
`3`; `s` with `2 ^ s = m ^ 22`; the least multiple `b > exp (W ^ 6)` of `P.q₁ s * ⌊exp W⌋`; a sparse
set `T` of at least `towerDeg s / log b` infinite places of `E = P.E s` of class `-1` modulo `q₀`;
distinct primes `g 0`, `g 1` in `[b¹⁰, b¹¹]` and a prime `N` with `log N` in the interval of length
`√(log b)` that starts at `P.logLevelMin`, all `≡ 1` modulo `(q₀ d) ^ (2 (s + 6))`; and integers `α`
of `K = P.K = ℚ(√-d)` and `β` of `E` with `α ᾱ = g 0 * g 1` and `β β̄ = N`. -/
lemma Parameters.IsLargeScale.exists_isAdmissibleData {P : Parameters} {x n : ℕ} {W : ℝ}
    (h_scale : P.IsLargeScale n (log x) W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)),
      P.IsAdmissibleData x W m r s b T g α N β := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  -- ranks and field; `W ≤ m ≤ 2 ^ s ≤ W ^ n` and `q₂ s ^ 2 ≤ W ^ n`
  obtain ⟨m, r, s, hm, hr, -, hr_upper, ⟨e, hm_pow, hs_eq⟩, -, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  -- places
  obtain ⟨T, h_class_T, h_card, h_sparse⟩ := P.exists_isSparse_of_ranks (by linarith) h_scale.n_pos
    hm_lower hr_upper h_pow hs hW_le h_two_pow (by linarith) h_scale.pow_le h_scale.mul_two_pow_le
  -- scales and weights
  obtain ⟨b, hb, hb_eq, hL, -⟩ := h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ ⌊exp W⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp W⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  -- primes and level, from windows that start in `[L, 24 m L] ⊆ [W, W ^ (n + 7)]`
  replace h_window (U : ℝ) (h_lower : L ≤ U) (h_upper : U ≤ 24 * m * L) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W) := by
    have h_top : 24 * L ≤ W ^ 7 := by
      nlinarith only [hL.2, one_le_pow₀ (n := 6) hW_one, h_large, hy]
    have h_modulus : (P.q₂ s ^ 2 : ℕ) ≤ W ^ (n + 7) :=
      (h_scale.q₂_sq_le hs).trans (pow_le_pow_right₀ hW_one (n.le_add_right 7))
    rw [Parameters.q₂, ← pow_mul] at h_modulus ⊢
    refine h_window _ (by omega) (mod_cast h_modulus) U ⟨by linarith, ?_⟩
    calc U ≤ m * (24 * L) := by linarith
      _ ≤ W ^ (n + 7) := by grw [hm_le, h_top, pow_add]
  have h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L := by
    grw [h_scale.classNumber_le, ← sq, hL_sq]
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm⟩ := P.exists_prime_pair_norm s hW_pos h_classNumber_le
    fun U hU ↦ h_window U (by linarith [hU.1]) (by linarith [hU.2])
  have hg : ∀ i : Fin 2, P.IsPrincipalLevelPrime s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  obtain ⟨N, β, hN, hN_mod, hN_log, hβ⟩ := P.exists_prime_log_mem_Icc_mul_star_eq hm_two
    (by linarith) hL_sq hκ (hp₀.mul_mem_Icc hp₁) (h_scale.q₁_mul_d_le_exp hs hL.1)
    fun U hU ↦ h_window U (hm_mul.trans hU.1) hU.2
  exact ⟨m, r, s, b, T, ![p₀, p₁], α, N, β,
    { isLeast_m := by simpa [exp_half, exp_log hx_pos] using hm
      isLeast_r := by simpa [exp_five_mul_log hx_pos] using hr
      two_pow_eq := h_pow, isLeast_b := hb
      placeClass_eq_neg_one := h_class_T, towerDeg_le := by grw [h_card, hL.1]
      sparse := h_sparse
      levelPrime_prime i := (hg i).prime, levelPrime_modEq_one i := (hg i).modEq_one
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 h_ne
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      α_mul_star := h_norm
      N_prime := hN, N_modEq_one := hN_mod, log_N_mem := hN_log, β_mul_star := hβ }⟩

/-- **Existence of the data.** A term `D : Data P` consists of integer scales `x`, `x₁`, `b` with
`(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁` and `x₁ ^ 10⁶ ≤ b`, ranks `m`, `r`, the exponent `s` with
`2 ^ s = m ^ 22`, a large sparse set of infinite places of `E = K(ζ_{q₁})`, and primes `p₀ ≠ p₁`,
`N` of prescribed size and residue with `p₀ p₁ = α ᾱ` in `K = P.K` and `N = β β̄` in `E`. For
`0 < ε < 1 / 100` such a `D` exists at every large integer `x`, with `x₁ = ⌊exp (x ^ (ε / 6))⌋` and
`b` the least multiple of `q₁ x₁` that exceeds `exp (x ^ ε)`; `m` is the least power of `2` with
`m ≥ √x` and `r` the least power of `3` with `r ≥ x⁵`. Then `x ^ (ε / 6) - 1 ≤ log x₁` and
`x ^ ε ≤ log b ≤ x ^ ε + 1`. -/
theorem eventually_exists_data (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_scale, hW.eventually (exists_prime_modEq_one_log_mem _ (n + 7) h_four),
    eventually_exists_data_of_isAdmissibleData P hε hε_lt] with x hx h_window h_data
  -- admissible data exist, and they are the fields of the data `D`
  obtain ⟨m, r, s, b, T, g, α, N, β, h_adm⟩ := hx.exists_isAdmissibleData h_window
  obtain ⟨D, h_fields, h_logX₁, h_logB⟩ := h_data m r s b T g α N β h_adm
  obtain rfl : D.m = m := h_fields.m_eq
  obtain rfl : D.r = r := h_fields.r_eq
  obtain rfl : D.natB = b := h_fields.natB_eq
  obtain rfl : D.towerExp = s := h_fields.towerExp_eq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB := by
    simpa only [h_fields.natX₁_eq, rpow_div_six_pow_six] using h_adm.isLeast_b
  exact ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r, h_logX₁,
    h_logB⟩

end New

end GrhPort3

-- Lib.General.Algebra.BlockFittingBound
section GrhPort4

/-!
# A matrix of relations with small block determinant valuation

Linear algebra over a discrete valuation ring O (written `DVR O`) with normalized valuation
v = `addVal O` and fraction field K. The valuation of a determinant of relations is bounded by the
length of a module of solutions, taken modulo an element p or in K/O.

* `New.Selmer.exists_rows_addVal_det_le`: let ψ : A → M_d(O) be onto, N an A-submodule of A^ι, p ≠ 0
  and b < v(p). If the vectors modulo p killed by ψ(N) lie in a module of length at most b, then
  some square matrix B with rows in N has v(det ψ(B)) ≤ b, with ψ(B) read as a block matrix.
* `New.Selmer.divQuot`: the map x ↦ x/p from O/p to K/O (`New.Selmer.DivisibleQuot`). For p ≠ 0 it
  is injective with image the p-torsion.
* `New.Selmer.exists_rows_addVal_det_le_of_divisible`: the same bound when the vectors with entries
  in K/O killed by ψ(N) lie in a module of length at most b. It follows from the form modulo p and
  is the form that Ribet's lemma uses.

The idea: as ψ is onto, any d linear forms in the span of the rows of the ψ(t), t ∈ N, are the rows
of one ψ(t). So a basis of this span, divided into groups of d forms, gives B. The length of the
solutions bounds the determinant of such a basis by the duality lemma
`New.exists_matrix_addVal_det_le_length` for lattices in O^n.

## Relation to the literature

General linear algebra over a discrete valuation ring (elementary divisors).
-/

open IsDiscreteValuationRing Matrix Module Submodule Fintype Ideal LinearMap

/-- Let O be a discrete valuation ring (`DVR O`) with normalized valuation v = `addVal O`, let
ψ : A → M_d(O) be onto, N an A-submodule of A^ι, p ≠ 0 and b < v(p). Write `QuotSpan p` for O/p,
on whose vectors indexed by d the matrices act by multiplication. If all w in ((O/p)^d)^ι with
∑ j, ψ(t j) • w_j = 0 for every t ∈ N lie in a submodule Z of length at most b, then some square
matrix B with rows in N has v(det ψ(B)) ≤ b, where ψ(B) is read as a block matrix. -/
lemma New.Selmer.exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [DVR O] [Fintype ι]
    [DecidableEq ι] [Ring A] [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {p : O} (hp : p ≠ 0) {b : ℕ∞}
    (hb : b < addVal O p) {Z : Submodule O (ι → d → QuotSpan p)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → QuotSpan p, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  -- Let σ(t) ∈ O^(ι × d) be the sum of the rows of the d × (ι × d) matrix ψ(t). As ψ is onto, σ(N)
  -- is the span of all rows of the ψ(t), t ∈ N. Apply duality to the lattice
  -- L = p·O^(ι × d) + σ(N): there are a matrix M with rows in L and an S with annihilator L and
  -- v(det M) ≤ length S. This S embeds in Z, so v(det M) ≤ b. Modulo p the rows of M, in groups of
  -- d, are the rows of some ψ(B), and b < v(p), so det ψ(B) has the valuation of det M.
  obtain ⟨E, hE : ∀ X : Matrix d d O, ψ (E X) = X⟩ := hψ.hasRightInverse
  let σ : (ι → A) →ₗ[O] (ι × d → O) :=
    .pi fun x : ι × d ↦ ∑ c : d, entryLinearMap O O c x.2 ∘ₗ ψ.toLinearMap ∘ₗ proj x.1
  have σ_apply (s : ι → A) (j : ι) (l : d) : σ s (j, l) = ∑ c : d, ψ (s j) c l := by simp [σ]
  let L : Submodule O (ι × d → O) := range (p • .id) ⊔ (N.restrictScalars O).map σ
  -- The rows of M lie in L, and L is the annihilator of S in O^(ι × d).
  obtain ⟨M, S, M_mem, mem_L, det_le⟩ :=
    exists_matrix_addVal_det_le_length L hp fun v ↦ mem_sup_left ⟨v, rfl⟩
  have S_le : S ≤ Z.map (LinearEquiv.curry O (QuotSpan p) ι d).symm.toLinearMap := by
    refine fun w hw ↦ ⟨fun j l ↦ w (j, l), hZ_mem _ fun s hs ↦ funext fun i ↦ ?_, rfl⟩
    -- Row i of ψ(s) is σ(e • s), with e a preimage of the matrix unit at (i, i).
    let e : A := E (.single i i 1)
    have h_orth : ∑ x : ι × d, σ (e • s) x • w x = 0 :=
      (mem_L _).1 (mem_sup_right (mem_map_of_mem (N.smul_mem e hs))) w hw
    have σ_row (j : ι) (l : d) : σ (e • s) (j, l) = ψ (s j) i l := by
      simp [e, σ_apply, hE, Matrix.mul_apply, Matrix.single_apply, ite_and]
    simpa [σ_row, sum_prod_type] using h_orth
  have det_M : addVal O M.det ≤ b := by grw [det_le, length_le_of_le_map _ Z S_le, hZ]
  have M_row (k : ι) (c : d) : ∃ u : ι × d → O, ∃ s ∈ N, p • u + σ s = M (k, c) := by
    simpa [L, mem_sup] using M_mem (k, c)
  choose u t t_mem M_eq using M_row
  -- The matrix with ones in row c puts σ(t k c) into row c, so row (k, c) of ψ(B) is σ(t k c).
  let B : Matrix ι ι A := of fun k : ι ↦ ∑ c : d, E (updateRow 0 c 1) • t k c
  refine ⟨B, fun k ↦ N.sum_mem fun c _ ↦ N.smul_mem _ (t_mem k c), ?_⟩
  set ψB : Matrix (ι × d) (ι × d) O := comp ι ι d d O (B.map ψ)
  have B_apply (k j : ι) (c l : d) : ψB (k, c) (j, l) = σ (t k c) (j, l) := by
    simp [ψB, B, σ_apply, hE, Matrix.mul_apply, Matrix.sum_apply, updateRow_apply]
  have congr_p : p ∣ ψB.det - M.det := by
    rw [← Quotient.eq_zero_iff_dvd, map_sub, sub_eq_zero, RingHom.map_det, RingHom.map_det]
    congr 1
    ext ⟨k, c⟩ ⟨j, l⟩
    simp [B_apply, ← M_eq]
  have h_lt : addVal O M.det < addVal O (ψB.det - M.det) :=
    det_M.trans_lt (hb.trans_le (addVal_le_iff_dvd.2 congr_p))
  rwa [AddValuation.map_eq_of_lt_sub _ h_lt]

namespace New.Selmer

variable {O : Type} [CommRing O] [DVR O]

variable (O) in
/-- The divisible module K/O, where K = Frac(O). -/
abbrev DivisibleQuot : Type := FractionRing O ⧸ (1 : Submodule O (FractionRing O))

/-- Division by `a`, from O/a to K/O: the class of t goes to the class of t/a. -/
noncomputable def divQuot (a : O) : QuotSpan a →ₗ[O] DivisibleQuot O :=
  (Ideal.span {a}).liftQ ((1 : Submodule O (FractionRing O)).mkQ ∘ₗ
      LinearMap.toSpanSingleton O (FractionRing O) (algebraMap O (FractionRing O) a)⁻¹)
    (by
      rw [Ideal.span_singleton_le_iff_mem, mem_ker, LinearMap.comp_apply]
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact (Submodule.Quotient.mk_eq_zero _).2 (mem_one.2 ⟨1, by simp [Algebra.smul_def, ha]⟩))

lemma divQuot_mk (a t : O) : divQuot a (Ideal.Quotient.mk _ t) =
    Submodule.Quotient.mk (t • (algebraMap O (FractionRing O) a)⁻¹) := rfl

lemma divQuot_injective {a : O} (ha : a ≠ 0) : Function.Injective (divQuot a) := by
  rw [injective_iff_map_eq_zero, Ideal.Quotient.mk_surjective.forall]
  intro t ht
  rw [divQuot_mk, Submodule.Quotient.mk_eq_zero, mem_one] at ht
  obtain ⟨s, hs⟩ := ht -- s = t/a in K
  refine (Ideal.Quotient.eq_zero_iff_dvd ..).2 ⟨s, IsFractionRing.injective O (FractionRing O) ?_⟩
  simp [map_mul, hs, ha, Algebra.smul_def, mul_left_comm (algebraMap O (FractionRing O) a)]

/-- An element of K/O killed by `a ≠ 0` is the image of some x in O/a under division by `a`. -/
lemma exists_divQuot_eq {a : O} (ha : a ≠ 0) {y : DivisibleQuot O} (hy : a • y = 0) :
    ∃ x : QuotSpan a, divQuot a x = y := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_one] at hy
  obtain ⟨s, hs⟩ := hy
  exact ⟨Ideal.Quotient.mk _ s, by simp [divQuot_mk, Algebra.smul_def, hs, ha, mul_comm _ r]⟩

lemma exists_smul_eq_zero_divisibleQuot (y : DivisibleQuot O) : ∃ d : O, d ≠ 0 ∧ d • y = 0 := by
  induction y using Submodule.Quotient.induction_on with | _ r =>
  obtain ⟨d, s, hs⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors O) r
  exact ⟨d, nonZeroDivisors.coe_ne_zero d, (Submodule.Quotient.mk_eq_zero _).2 (mem_one.2 ⟨s, hs⟩)⟩

/-- Let `X` be a torsion module over a discrete valuation ring `O` with additive valuation `v`. If
the `a`-torsion of `X` is not all of `X`, then it contains a copy of `O / a`, so its length is at
least `v(a)`. -/
lemma addVal_le_length_torsionBy {X : Type} [AddCommGroup X] [Module O X] {a : O}
    (hX : ∀ z : X, ∃ a' : O, a' ≠ 0 ∧ a' • z = 0) (h_ne : torsionBy O X a ≠ ⊤) :
    addVal O a ≤ length O (torsionBy O X a) := by
  obtain ⟨z, hz⟩ : ∃ z : X, a • z ≠ 0 := by simpa [eq_top_iff'] using h_ne
  -- The annihilator of `z` is generated by some `b`, which does not divide `a`; so `b = a c`.
  obtain ⟨b, hb⟩ : ∃ b : O, ∀ t : O, t • z = 0 ↔ b ∣ t :=
    (IsPrincipalIdealRing.principal (torsionOf O X z)).principal.imp fun b h_ann t ↦ by
      rw [← mem_torsionOf_iff, h_ann, Ideal.mem_span_singleton]
  obtain ⟨c, rfl⟩ : a ∣ b := (ValuationRing.dvd_total a b).resolve_right fun h ↦ hz ((hb a).2 h)
  have hc : c ≠ 0 := by
    rintro rfl
    simpa [hb] using hX z
  -- The element `w = c z` is killed exactly by the multiples of `a`, so `t ↦ t w` embeds `O / a`.
  let w : torsionBy O X a := ⟨c • z, by simp [smul_smul, hb]⟩
  let mulW : O →ₗ[O] torsionBy O X a := LinearMap.toSpanSingleton O _ w
  have h_ker : Ideal.span {a} = LinearMap.ker mulW := by
    ext t
    have h_smul : t • w = 0 ↔ a * c ∣ t * c := by simp [w, Subtype.ext_iff, smul_smul, hb]
    simp [mulW, h_smul, Ideal.mem_span_singleton, mul_dvd_mul_iff_right hc]
  rw [← length_quot_span_eq_addVal]
  exact length_le_of_injective ((Ideal.span {a}).liftQ mulW h_ker.le)
    (LinearMap.ker_eq_bot.1 ((Ideal.span {a}).ker_liftQ_eq_bot' mulW h_ker))

/-- Let O be a discrete valuation ring with normalized valuation v = `addVal O` and fraction field
K, and write `DivisibleQuot O` for K/O. Let ψ : A → M_d(O) be onto and N an A-submodule of A^ι.
If all w in ((K/O)^d)^ι with ∑ j, ψ(t j) • w_j = 0 for every t ∈ N lie in a submodule Z of length
at most b, then some square matrix B with rows in N has v(det ψ(B)) ≤ b, where ψ(B) is read as a
block matrix. A matrix acts on (K/O)^d by multiplication. -/
lemma exists_rows_addVal_det_le_of_divisible {ι A d : Type} [Fintype ι] [DecidableEq ι] [Ring A]
    [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {b : ℕ}
    {Z : Submodule O (ι → d → DivisibleQuot O)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → DivisibleQuot O, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  -- Take `p = ϖ ^ (b + 1)`. Division by `p` embeds the vectors modulo `p` killed by `N` in `Z`.
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  let p : O := ϖ ^ (b + 1)
  have hp : p ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have hb : (b : ℕ∞) < addVal O p := by simp [p, hϖ, ENat.lt_natCast_add_one_iff]
  let E : (ι → d → QuotSpan p) →ₗ[O] (ι → d → DivisibleQuot O) :=
    ((divQuot p).compLeft d).compLeft ι
  have hE : Function.Injective E := (divQuot_injective hp).comp_left.comp_left
  have h_length : length O (Z.comap E) ≤ length O Z :=
    length_le_of_injective (E.restrict fun _ hw ↦ hw) fun _ _ h ↦
      Subtype.ext (hE (congrArg Subtype.val h))
  refine exists_rows_addVal_det_le ψ hψ N hp hb (h_length.trans hZ) fun w hw ↦
    hZ_mem (E w) fun t ht ↦ ?_
  have h_comm (j : ι) : ψ (t j) • E w j = (divQuot p).compLeft d (ψ (t j) • w j) :=
    funext fun l ↦ by simp [E, map_sum, map_smul]
  simp only [h_comm, ← map_sum, hw t ht, map_zero]

end New.Selmer

end GrhPort4

-- New.Congruences.LocalLoss.Basic
section GrhPort5

/-!
# Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength

This file provides the data for the bound on the loss of a lift at the places of `E` above `ℓ`
(`New.Selmer.eventually_exists_inClass_sum_dualDefect_le`). It defines the conditions on the weights
of a main summand and the unit of that bound, and studies the signs of the embeddings in a Galois
orbit that define b-places. Fix `ι : ℂ ≃ ℚ̄_ℓ` through `New.PadicIso`. For `e : E → ℚ̄_ℓ` and `g` in
`New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. `New.Selmer.cmSign σ` is `1` if `σ` belongs to
the CM type and `-1` if not.

## Main definitions and results

* `New.Selmer.crystallineLoss`, `New.Selmer.defectBound`: the crystalline loss, and the unit of the
  bound on the total loss of a lift.
* `New.Selmer.ribetCocycles.exists_graph_subrepresentation`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`. For these, `P.E s = K(ζ)`, where `K = ℚ(√-d)` and `P.ζ s` is
  a root of unity of order `P.q₁ s = 3^c 2^s q₀`, `c = ⌊log₃ s⌋ + 5`. The group `P.Φ s` of infinite
  places of `P.E s` is identified with `(ℤ/q₁)ˣ`, and `P.placeClass` reduces it modulo a divisor of
  `q₁`.
* `New.Data`: The admissible data `D`. Among them are the ranks `m`, `r`, `k = r + 1 - m`, the
  length `t = 5r`, the weight `natB` and the set `D.bPlaces` of b-places of `D.E = P.E D.towerExp`,
  which lies in the cyclotomic field of order `D.cyclotomicConductor = q₁ d`.
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (half the gap) and `D.natB` are read off
the data.
-/

section MainSummandWeights

variable {E : Type*} [Field E] {P : Parameters} (D : Data P)

open scoped Classical in
/-- The sign of a complex embedding σ of E: 1 if σ is the embedding the CM type chooses at its
place, and −1 otherwise. -/
def cmSign [c : PlaceEmbedding E] (σ : E →+* ℂ) : ℤˣ :=
  if σ = c.Φ (NumberField.InfinitePlace.mk σ) then 1 else -1

/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, for e: E → ℚ̄_ℓ and g in G_ℓ. -/
def complexEmbeddingOf {ℓ : ℕ} [Fact ℓ.Prime] [PadicIso ℓ] (e : E →+* PadicAlgCl ℓ) (g : Gp ℓ) :
    E →+* ℂ :=
  ιℓ.symm.toRingHom.comp (g⁻¹.toRingHom.comp (α := E) e)

/-- The conditions on the jumps `J σ` (a multiset of integers for each complex embedding `σ`) of a
main summand of rank `r` with a string of length `t`, for admissible data `D`: each jump is low or
near `∓w_j(σ)`, where `w_j = D.liftWeight j` is the weight of the `j`-th lift, `j ≤ D.m`; few jumps
have `|u| ≤ 2 halfGap²`, and at most `r` jumps at `σ` and `σ̄` together are negative. -/
structure IsMainSummandWeights (r t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) where
  /-- The rank `r` lies between `1` and `D.r`. -/
  rank_mem : r ∈ Set.Icc 1 D.r
  /-- The length `t` of the string is at most `D.t`. -/
  t_le : t ≤ D.t
  /-- For one `j ≤ m`, each jump `u` at an embedding `σ` is low, `Δ / 4 ≤ |u| ≤ 2 m Δ` with
  `Δ = D.gap = 2 halfGap`, or high: within `D.t` of `-w_j(σ)` if `σ` is in the CM type, of `w_j(σ)`
  otherwise. -/
  low_or_high : ∃ j ≤ D.m, ∀ σ : D.E →+* ℂ, ∀ u ∈ J σ,
    D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap ∨
    |cmSign σ * u + D.liftWeight j (NumberField.InfinitePlace.mk σ)| ≤ D.t
  /-- At most `r m / k` jumps `u` at `σ` are small: `|u| ≤ 2 halfGap²`. -/
  card_small_le (σ : D.E →+* ℂ) : (J σ).countP (·.natAbs ≤ 2 * D.halfGap ^ 2) * D.k ≤ r * D.m
  /-- At most `r` jumps at `σ` and `σ̄` together are negative. -/
  card_neg_le (σ : D.E →+* ℂ) : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r

/-- Let `σ` be a complex embedding of the field `E` of the admissible data `D`, with sign
`cmSign σ` equal to `1` if `σ` belongs to the CM type and `-1` if not. Let `w` be the weight
`D.liftWeight j` of the character of the `j`-th lift at the infinite place of `σ`, and let
`D.t = 5 * D.r`. If an integer `u` lies within `D.t` of `-cmSign σ * w`, then `|u|` exceeds every
`B` with `B + D.t < w`. -/
lemma lt_natAbs_of_abs_add_liftWeight_le {D : Data P} {j B : ℕ} {σ : D.E →+* ℂ} {u : ℤ}
    (hB : B + D.t < D.liftWeight j (NumberField.InfinitePlace.mk σ))
    (h_near : |cmSign σ * u + D.liftWeight j (NumberField.InfinitePlace.mk σ)| ≤ D.t) :
    B < u.natAbs := by
  rw [abs_le] at h_near
  obtain hσ | hσ := Int.units_eq_one_or (cmSign σ) <;>
    simp only [hσ, Units.val_neg, Units.val_one] at h_near <;> omega

/-- The crystalline loss of three natural numbers h, b, l: the l-adic valuation of the product of
(2b)! and P^(h³), where P is the product of the natural numbers k with
max(b − 30h³, 0) < k ≤ b + 30h³. -/
@[irreducible]
def crystallineLoss (h b l : ℕ) : ℕ :=
  padicValNat l
    ((2 * b).factorial * (∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3)

/-- The unit at `l` of the bound on the loss of a lift, for the data `D`:
`10⁶ (m/k) (natB v_l(M) + crystallineLoss halfGap natB l)`, where `v_l` is the `l`-adic valuation
and `M = D.M` is the product of the two level primes. -/
def defectBound (l : ℕ) : NNReal :=
  10 ^ 6 * (D.m / D.k * (D.natB * padicValNat l D.M + crystallineLoss D.halfGap D.natB l))

end MainSummandWeights

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

section BPlaceSpacing

open Fact Int ZMod IsCyclotomicExtension Parameters IsAlgClosed

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- The field `D.E` of the data `D` lies in the cyclotomic field of order
`D.cyclotomicConductor = q₁ d`. So an element `g` of `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` that fixes every `ζ` in
`ℚ̄_ℓ` with `ζ ^ D.cyclotomicConductor = 1` has `g (e x) = e x` for every embedding `e : D.E → ℚ̄_ℓ`
and every `x`. -/
lemma fixes_emb_of_fixes_rootsOfUnity {e : D.E →+* PadicAlgCl ℓ} {g : Gp ℓ}
    (h_roots : ∀ ζ : PadicAlgCl ℓ, ζ ^ D.cyclotomicConductor = 1 → g ζ = ζ) (x : D.E) :
    g (e x) = e x := by
  -- `e` extends to an embedding `ψ` of the cyclotomic field, which a root of unity generates
  let _ : Algebra (P.E D.towerExp) (cycloField (P.q₁ D.towerExp * P.d)) := toCycloField.toAlgebra
  obtain ⟨ψ, hψ⟩ : ∃ ψ : cycloField D.cyclotomicConductor →ₐ[ℚ] PadicAlgCl ℓ,
      ψ.domRestrict D.E = e.toRatAlgHom :=
    surjective_domRestrict_of_isAlgebraic (E := cycloField D.cyclotomicConductor) e.toRatAlgHom
  have h_zeta : g (ψ (zeta D.cyclotomicConductor ℚ _)) = ψ (zeta D.cyclotomicConductor ℚ _) :=
    h_roots _ (by rw [← map_pow, zeta_pow, map_one])
  have h_fix : (g.restrictScalars ℚ : PadicAlgCl ℓ →ₐ[ℚ] PadicAlgCl ℓ).comp ψ = ψ :=
    ((zeta_spec D.cyclotomicConductor ℚ _).powerBasis ℚ).algHom_ext h_zeta
  have hx : ψ (algebraMap D.E (cycloField D.cyclotomicConductor) x) = e x := DFunLike.congr_fun hψ x
  rw [← hx]
  exact DFunLike.congr_fun h_fix _

/-- A complex embedding `σ` sends `√-d` to `cmSign σ` times the chosen square root of `-d`. -/
lemma map_sqrtNegDInE_eq_cmSign_mul (σ : D.E →+* ℂ) :
    σ (P.sqrtNegDInE D.towerExp) = cmSign σ * QuadField.sqrtNegD P.d := by
  -- `σ` or its conjugate is chosen by the CM type at its place, and conjugation negates `√-d`
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ <;> rw [← hσ] <;> simp [cmSign, ← RCLike.star_def]

/-- Let `E = K(ζ)` with `K = ℚ(√-d)` and `ζ = P.ζ D.towerExp` a root of unity. For an infinite place
`w` of `E`, `Φ w` is the embedding at `w` that belongs to the CM type, the one that sends `√-d` to
the chosen complex root. For a complex embedding `σ` with place `w`, `Φ w` sends `ζ` to
`σ ζ ^ cmSign σ`. -/
lemma map_zeta_eq_zpow_cmSign (σ : D.E →+* ℂ) :
    Φ (NumberField.InfinitePlace.mk σ) (P.ζ D.towerExp) = σ (P.ζ D.towerExp) ^ (cmSign σ).val := by
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · -- `σ` is the embedding chosen by the CM type at its place: sign `1`
    rw [← hσ]
    simp [cmSign]
  · -- `σ` is its conjugate: sign `-1`, and conjugation inverts `P.ζ`
    rw [← hσ]
    simp [cmSign, ← RCLike.star_def, ← map_star_complex]

variable [PadicIso ℓ]

/-- Let `P` be the parameters of the data `D`, `ζ = P.ζ D.towerExp` the root of unity of order `q₁`
in `E`, `e : E → ℚ̄_ℓ`, and `g`, `g'` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, with complex embeddings
`σ = complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e` for the fixed `ι : ℂ ≃ ℚ̄_ℓ`.
Suppose `g' * g⁻¹` raises `e ζ ^ ℓ ^ a` to the power `ℓ ^ n`. Let `y` be the ratio of the places of
`σ` and `σ'` in the group `P.Φ D.towerExp ≃ (ℤ/q₁)ˣ` of infinite places of `E`. For `m ∣ q₁` prime
to `ℓ ^ a`, the reduction `P.placeClass hm y` of `y` modulo `m` is
`cmSign σ * cmSign σ' * ℓ ^ n`. -/
lemma placeClass_eq_cmSign_mul_pow (e : D.E →+* PadicAlgCl ℓ) (g g' : Gp ℓ) (a n : ℕ)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    {y : P.Φ D.towerExp} (m : ℕ) (hm : m ∣ P.q₁ D.towerExp) (h_coprime : (ℓ ^ a).Coprime m)
    (hy : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') * y =
      NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) :
    (P.placeClass hm y).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n := by
  -- A place sends `P.ζ` to the value of its embedding or to the inverse, according to `cmSign`, and
  -- `y` acts on `P.ζ` as the power `k`, its class mod `q₁`. Comparing the two places on `P.ζ`
  -- gives an equation between powers of the primitive root `z`, hence a congruence of exponents.
  set z : PadicAlgCl ℓ := e (P.ζ D.towerExp)
  set k : ℕ := (P.placeMulEquiv D.towerExp y : ZMod (P.q₁ D.towerExp)).val
  have z_prim : IsPrimitiveRoot z (P.q₁ D.towerExp) :=
    isPrimitiveRoot_zeta.map_of_injective e.injective
  have h_places :
      complexEmbeddingOf e g (P.ζ D.towerExp) ^ (cmSign (complexEmbeddingOf e g)).val =
        (complexEmbeddingOf e g' (P.ζ D.towerExp) ^ (cmSign (complexEmbeddingOf e g')).val) ^
          k := by
    rw [← map_zeta_eq_zpow_cmSign, ← map_zeta_eq_zpow_cmSign, ← hy, phi_mul, galOfPlace_zeta,
      map_pow]
  generalize cmSign (complexEmbeddingOf e g) = s,
    cmSign (complexEmbeddingOf e g') = s' at h_places ⊢
  -- carry the equation over to `PadicAlgCl ℓ` by `ιℓ`, then apply `g'`
  have h_padic : (g' * g⁻¹) z ^ s.val = (z ^ s'.val) ^ k := by
    simpa [complexEmbeddingOf] using congrArg (fun w : ℂ ↦ g' (ιℓ w)) h_places
  -- raise to the power `ℓ ^ a`, where `h_act` applies
  have h_pow : z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = z ^ ((s' : ℤ) * k * ℓ ^ a) :=
    calc
      z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = ((z ^ ℓ ^ a) ^ ℓ ^ n) ^ s.val := by
        simp only [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_rotate ((ℓ : ℤ) ^ a)]
      _ = ((g' * g⁻¹) z ^ s.val) ^ ℓ ^ a := by
        rw [← h_act, map_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
      _ = z ^ ((s' : ℤ) * k * ℓ ^ a) := by
        simp only [h_padic, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  have h_dvd : (P.q₁ D.towerExp : ℤ) ∣ (ℓ ^ n * s - s' * k) * ℓ ^ a := by
    have z_ne : z ≠ 0 := z_prim.ne_zero (NeZero.ne _)
    rw [← z_prim.zpow_eq_one_iff_dvd, sub_mul, zpow_sub₀ z_ne, h_pow,
      div_self (zpow_ne_zero _ z_ne)]
  -- modulo `m` the factor `ℓ ^ a` cancels
  have h_dvd_sub : (m : ℤ) ∣ ℓ ^ n * s - s' * k :=
    h_coprime.symm.cast.dvd_of_dvd_mul_right (mod_cast hm.natCast.trans h_dvd)
  have h_mod : ((s' : ℤ) * k : ZMod m) = ℓ ^ n * (s : ℤ) :=
    mod_cast (intCast_eq_intCast_iff_dvd_sub (s' * k) (ℓ ^ n * s) m).2 h_dvd_sub
  -- multiply by the sign `s'`, whose square is `1`
  calc
    (P.placeClass hm y).val = (s' : ℤ) * ((s' : ℤ) * k) := by
      simp [k, placeClass, unitsMap, ← mul_assoc, ← Int.cast_mul]
    _ = (s * s' : ℤ) * ℓ ^ n := by simp [h_mod, mul_comm, mul_left_comm, mul_assoc]

/-- Spacing of the b-places `D.bPlaces`, the sparse set of infinite places of `E` of weight `b` in
the data `D`. Let `e : E → ℚ̄_ℓ` for a prime `ℓ ≤ D.k * D.t = (D.r + 1 - D.m) * (5 * D.r)`, and let
`0 < i < n < l₀ s`, where `s = D.towerExp` and `l₀ s` is the least power of `3` above `27 s`. Let
`g' * g⁻¹` and `g' * g₁⁻¹` in `Gp ℓ` raise `e ζ ^ ℓ ^ a` to the powers `ℓ ^ n` and `ℓ ^ i`, where
`ζ = P.ζ s` generates `E` over `K = ℚ(√-d)`. Each `γ` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` gives the complex
embedding `complexEmbeddingOf e γ = ι⁻¹ ∘ γ⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`. If the embeddings
given by `g` and `g'` lie over b-places, then the one given by `g₁` does not. -/
lemma notMem_bPlaces_of_short_arc {e : D.E →+* PadicAlgCl ℓ} {g g' g₁ : Gp ℓ} {a i n : ℕ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    (h_act₁ : (g' * g₁⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ i)
    (hℓ_le : ℓ ≤ D.k * D.t) (hi_pos : 0 < i) (hi_lt : i < n) (hn_lt : n < l₀ D.towerExp) :
    NumberField.InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `placeClass_eq_cmSign_mul_pow`, the ratios of the places of `g₁` and `g` to that of `g'` are
  -- `± ℓ ^ i` and `± ℓ ^ n` modulo the part of `q₁` prime to `ℓ`, which the sparseness of
  -- `D.bPlaces` excludes.
  intro h_mem₁
  have h_coprime : (ℓ ^ a).Coprime (ordCompl[ℓ] D.q₁) :=
    (Nat.coprime_ordCompl hp.out (NeZero.ne D.q₁)).pow_left a
  let place (γ : Gp ℓ) : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e γ)
  have h_ratio₁ : (P.placeClass (Nat.ordCompl_dvd D.q₁ ℓ) (place g₁ / place g')).val =
      (cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ i :=
    placeClass_eq_cmSign_mul_pow e g₁ g' a i h_act₁ _ _ h_coprime
      (mul_div_cancel (place g') (place g₁))
  have h_ratio : (P.placeClass (Nat.ordCompl_dvd D.q₁ ℓ) (place g / place g')).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
    placeClass_eq_cmSign_mul_pow e g g' a n h_act _ _ h_coprime
      (mul_div_cancel (place g') (place g))
  exact D.sparse ℓ hp.out hℓ_le i n hi_pos hi_lt hn_lt
    ⟨place g', h_mem', place g₁, h_mem₁, place g, h_mem,
      cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g'),
      cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g'), h_ratio₁, h_ratio⟩

/-- Let the prime `ℓ` divide `D.cyclotomicConductor = q₁ d`, let `e : E → ℚ̄_ℓ`, and let `g`, `g'`
be in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. Suppose the complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `ι⁻¹ ∘ g'⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`, both
lie over b-places: members of the set `D.bPlaces` of infinite places of `E` of weight `b`, all of
class `-1` modulo `q₀`. Then both or neither belong to the CM type, so their signs `cmSign`
agree. -/
lemma cmSign_eq_of_mem_bPlaces {e : D.E →+* PadicAlgCl ℓ} {g g' : Gp ℓ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (hℓ_cond : ℓ ∣ D.cyclotomicConductor) :
    cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
  -- Suppose the signs are opposite, and split by whether `ℓ` divides `q₁` or `ℓ = d`.
  by_contra h_ne
  have h_neg : cmSign (complexEmbeddingOf e g) = -cmSign (complexEmbeddingOf e g') :=
    units_ne_iff_eq_neg.1 h_ne
  by_cases hℓ_q₁ : ℓ ∣ D.q₁
  · -- `ℓ ∣ q₁`: `g * g'⁻¹` sends `x = (1 + √-d) / 2` to `1 - x`, so both have the same norm;
    -- it is `< 1` as `ℓ` divides `x * (1 - x)`, against `x + (1 - x) = 1`.
    set x : PadicAlgCl ℓ := e (P.betaKInE D.towerExp)
    have sqrt_sum : complexEmbeddingOf e g (P.sqrtNegDInE D.towerExp) +
        complexEmbeddingOf e g' (P.sqrtNegDInE D.towerExp) = 0 := by
      rw [map_sqrtNegDInE_eq_cmSign_mul, map_sqrtNegDInE_eq_cmSign_mul, h_neg]
      simp
    -- apply `g ∘ ιℓ` to `sqrt_sum`
    have x_conj : (g * g'⁻¹) x = 1 - x := by
      have h_padic : 2 * x - 1 + (2 * (g * g'⁻¹) x - 1) = 0 := by
        simpa [sqrtNegDInE, map_ofNat, complexEmbeddingOf] using
          congrArg (fun w : ℂ ↦ g (ιℓ w)) sqrt_sum
      linear_combination h_padic / 2
    -- the Galois group acts on `PadicAlgCl ℓ` by isometries
    have norm_eq : ‖1 - x‖ = ‖x‖ := by simpa [← x_conj] using dist_smul (g * g'⁻¹) x 0
    have x_mul : x * (1 - x) = ((P.d + 1) / 4 : ℕ) := by
      simpa [map_ofNat] using congrArg
        (fun w : NumberField.RingOfIntegers (P.E D.towerExp) ↦ e w)
          (P.betaKInE_mul_one_sub D.towerExp)
    have norm_mul_lt : ‖x‖ * ‖x‖ < 1 :=
      calc
        ‖x‖ * ‖x‖ = ‖(((P.d + 1) / 4 : ℕ) : PadicAlgCl ℓ)‖ := by rw [← x_mul, norm_mul, norm_eq]
        _ < 1 := by
          rw [← map_natCast (algebraMap ℚ_[ℓ] _), PadicAlgCl.norm_extends]
          exact Padic.norm_natCast_lt_one_iff.2 (P.dvd_d_add_one_div_four_of_dvd_q₁ out hℓ_q₁)
    have one_le : 1 ≤ ‖x‖ := by simpa [norm_eq] using dist_triangle_max 1 (1 - x) 0
    exact (one_le_mul_of_one_le_of_one_le one_le one_le).not_gt norm_mul_lt
  · -- `ℓ = d`: `g' * g⁻¹` acts on `P.ζ` as some power `d ^ n`, so the ratio of the two places is
    -- both `-d ^ n` and `1` modulo `q₀` (b-places have class `-1`); but no power of `d` is `-1`.
    have ℓ_eq : ℓ = P.d :=
      (Nat.prime_dvd_prime_iff_eq out out).1 ((hp.out.dvd_mul.1 hℓ_cond).resolve_left hℓ_q₁)
    have hζ_pow : (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ D.q₁ = 1 := by
      simp [← map_pow, isPrimitiveRoot_zeta.pow_eq_one]
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ 0) = (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ ℓ ^ n :=
      exists_apply_eq_pow hℓ_q₁ hζ_pow (g' * g⁻¹)
    let τ : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g)
    let τ' : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g')
    have hq₀_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
    have h_ratio : (P.placeClass hq₀_dvd (τ / τ')).val =
        (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
      placeClass_eq_cmSign_mul_pow e g g' 0 n hn P.q₀ hq₀_dvd (by simp) (mul_div_cancel τ' τ)
    have h_one : (1 : ZMod P.q₀) = -P.d ^ n := by
      simpa [τ, τ', D.placeClass_of_mem_bPlaces, h_mem, h_mem', h_neg, ℓ_eq] using h_ratio
    exact P.d_pow_ne_neg_one n (by rw [h_one, neg_neg])

end BPlaceSpacing

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

section CocyclesAndSummands

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

section Cocycles

variable {O X G σ d : Type*} [CommRing O] [Group G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

/-- The cocycles `c : G → B ^ d` for `ρ`, with values in any `O`-module `B`, that obey the linear
relations among the families `(u x g - 1)_x`: for finitely supported `θ : G → O`, if
`∑ θ g • (u x g - 1) = 0` for all `x`, then `∑ θ g • c g = 0`. -/
def ribetCocyclesIn (B : Type*) [AddCommGroup B] [Module O B] : Submodule O (G → d → B) where
  carrier := {c ∈ obeying (cocycleRelations ρ) B | ∀ θ : G →₀ O,
    linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro c c' ⟨h_coc, h_rel⟩ ⟨h_coc', h_rel'⟩
    refine ⟨add_mem h_coc h_coc', fun θ hθ ↦ ?_⟩
    simpa [h_rel θ hθ, h_rel' θ hθ] using (bilinearCombination O O).map_add₂ c c' θ
  smul_mem' := by
    rintro s c ⟨h_coc, h_rel⟩
    refine ⟨smul_mem _ s h_coc, fun θ hθ ↦ ?_⟩
    exact ((bilinearCombination O O).map_smul₂ s c θ).trans (smul_eq_zero_of_right s (h_rel θ hθ))

/-- The cocycles `c : G → (O / a) ^ d` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x`: the case `B = O / a` of `ribetCocyclesIn`. -/
abbrev ribetCocycles (a : O) : Submodule O (G → d → QuotSpan a) :=
  ribetCocyclesIn u ρ (QuotSpan a)

variable {u ρ} in
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

/-- For finite `X` and noetherian `O`, a cocycle `c : G → (O/a)^d` in `ribetCocycles u ρ a` extends
to an equivariant map on a submodule: for some `k` there is a subrepresentation `Y` of (families of
matrices) × `(O/a)^d`, with `g` acting by left multiplication with `(u x g)_x` and through `ρ`
(`actionRep`), whose points are determined by their first component and which contains
`((u x g - 1)_x + a ^ k • v, c g)` for all `g` and all families `v`.

This is a consequence of the Artin–Rees lemma for the principal ideal `(a)`: with `I` the span of
the families `(u x g - 1)_x`, the elements of `I` divisible by `a ^ k` lie in `a • I` for some
`k`. -/
lemma ribetCocycles.exists_graph_subrepresentation [Finite X] [IsNoetherianRing O] {a : O}
    {c : G → d → QuotSpan a} (hc : c ∈ ribetCocycles u ρ a) :
    ∃ (k : ℕ) (Y : Subrepresentation ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod
      (actionRep O (d → QuotSpan a) ρ))),
      Function.Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧
      ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ k • v, c g) ∈ Y := by
  -- `Y` is the graph of the map that sends `u g - 1` to `c g`, extended by zero to `a ^ (k + 1)`
  -- times everything. By Artin–Rees, for a suitable `k` the span of the `u g - 1` meets these
  -- multiples inside `a` times the span, where the map vanishes as `a` kills its values.
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  obtain ⟨h_coc, h_ker : ∀ θ : G →₀ O, L θ = 0 → C θ = 0⟩ := mem_ribetCocycles.1 hc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
      a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range) := by
    simpa only [span_singleton_pow, ideal_span_singleton_smul] using
      (span {a}).exists_pow_inf_eq_pow_smul L.range
  -- `N (θ, v) = (L θ + a ^ (k + 1) • v, C θ)`, and `Y` is its range
  let N : (G →₀ O) × (X → Matrix σ σ O) →ₗ[O] (X → Matrix σ σ O) × (d → QuotSpan a) :=
    (L.prod C).coprod (a ^ (k + 1) • inl O (X → Matrix σ σ O) (d → QuotSpan a))
  -- the action of `g` on the target of `N` is induced by a linear map `shift g` of the source
  let shift (g : G) : End O ((G →₀ O) × (X → Matrix σ σ O)) :=
    prodMap (lsum O fun h ↦ lsingle (g * h) - lsingle g) (mulLeft O fun x ↦ u x g)
  have h_shift (g : G) :
      ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod (actionRep O (d → QuotSpan a) ρ)) g
        ∘ₗ N = N ∘ₗ shift g := by
    -- both components are checked on the generators, by the cocycle rule and `mul_sub`
    ext <;> simp [N, L, C, shift, h_coc, mul_sub]
  refine ⟨k + 1, ⟨N.range, ?_⟩, ?_, fun g v ↦ ?_⟩
  · rintro g _ ⟨z, rfl⟩
    exact ⟨shift g z, (LinearMap.congr_fun (h_shift g) z).symm⟩
  · -- a point `N (θ, v)` of `Y` with first component zero is zero
    refine (injective_iff_map_eq_zero
      (domRestrict (fst O (X → Matrix σ σ O) (d → QuotSpan a)) N.range)).2 ?_
    rintro ⟨_, ⟨θ, v⟩, rfl⟩ (h_fst : (N (θ, v)).fst = 0)
    have hv : L θ = a ^ (k + 1) • -v := by simpa [N, add_eq_zero_iff_eq_neg] using h_fst
    -- by `hk`, `L θ = L (a • η)` for some `η`; so `C θ = a • C η = 0`
    have h_mem : L θ ∈ a ^ (k + 1) • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range :=
      ⟨⟨-v, Submodule.mem_top, hv.symm⟩, L.mem_range_self θ⟩
    rw [hk (k + 1) k.le_succ] at h_mem
    obtain ⟨w, ⟨-, η, hw : L η = w⟩, hη : a ^ (k + 1 - k) • w = L θ⟩ := h_mem
    have h_aη : a • C η = 0 := funext fun i : d ↦ smul_quot_eq_zero_of_dvd dvd_rfl (C η i)
    have h_snd : C θ = 0 := by simpa [h_aη] using h_ker (a • η - θ) (by simp [← hη, hw])
    exact Subtype.ext (Prod.ext h_fst (by simpa [N] using h_snd))
  · exact ⟨(.single g 1, v), by simp [N, L, C]⟩

end Cocycles

/-- The index sets of the summands of a lift: `r` for the main summand, and one point for each of
the `t` characters, which are `1 × 1` summands. -/
def SummandCoordIndex (r : Type) {t : ℕ} : Option (Fin t) → Type
  | none => r
  | .some _ => Unit

/-- Each index set `SummandCoordIndex r i` is finite if `r` is. -/
instance {r : Type} [inst : Fintype r] {t : ℕ} :
    ∀ i : Option (Fin t), Fintype (SummandCoordIndex r i)
  | none => inst
  | .some _ => PUnit.fintype

/-- Each index set `SummandCoordIndex r i` has decidable equality if `r` has. -/
instance {r : Type} [inst : DecidableEq r] {t : ℕ} :
    ∀ i : Option (Fin t), DecidableEq (SummandCoordIndex r i)
  | none => inst
  | .some _ => instDecidableEqPUnit

variable {d : Type} [Fintype d] [DecidableEq d] {t ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
  [EmbeddedNumberField E] {O : CoeffRing ℓ} (T : Gal(Ω/E) →* Matrix d d O)

/-- The summands of a lift: `T` on the main summand, and on the summand of `e : Fin t` the Tate
twist `O(-e)`, the `e`-th power of the inverse cyclotomic character. -/
def summandRep : ∀ i : Option (Fin t), Gal(Ω/E) →* Matrix (SummandCoordIndex d i)
  (SummandCoordIndex d i) O
  | none => T
  | Option.some e => tateTwist ℓ E O e

end CocyclesAndSummands

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

section CrystallineConditions

variable (ℓ : ℕ) [ThePrime ℓ] {n : Type*} [Fintype n] [DecidableEq n]
  (E : Type) [Field E] [CMFieldWithRoot5040 E] (v : placesDividing E ℓ) {O : CoeffRing ℓ}

/-- A chosen embedding Ω → ℚ̄_ℓ that induces the chosen place of Ω above v, together with the
homomorphism to Gal(ℚ̄_ℓ over ℚ_ℓ) from the decomposition group of that place that goes with it in
the sense of `New.GaloisRep.InducesPlace`. -/
instance localChart : GaloisRep.PadicPlaceEmbedding E (placeOver v.1) ℓ :=
  -- An embedding of `Ω` into `PadicAlgCl ℓ` induces the place, which lies above `ℓ`; it gives the
  -- open embedding of the decomposition group. Both chosen maps are read off the type of `loc`.
  have loc :=
    (exists_inducesPlace E _
      (exists_comap_intQpBar_eq
        (v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 v.2)).choose_spec).choose_spec
  { isOpen_range := ⟨loc.2.1.2⟩, inducesPlace := loc, .. }

variable {ℓ E} (u : Gal(Ω/E) →* Matrix n n O)

/-- For g in Gal(ℚ̄_ℓ over ℚ_ℓ), the embedding of the coefficient ring O in ℂ_ℓ sending x to
g(x). -/
def coefficientEmbedding (O : CoeffRing ℓ) (g : Gp ℓ) : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] :=
  IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]
    |>.comp (g.toAlgHom.restrictScalars ℤ_[ℓ])
    |>.comp O.val.val

/-- The O-module Z_f at v: crystalline cocycles (`New.Period.crysCocycles`) of the decomposition
group of the chosen place above v, with values in O^n acted on through u. -/
def crysCocyclesAt : Submodule O (decompGroup Gal(Ω/E) (placeOver v.val) → n → ↑O) :=
  Period.crysCocycles
    (actionRep O (n → ↑O) (u.comp (decompGroup Gal(Ω/E) (placeOver v.val)).subtype))

/-- The linear relations that hold on the crystalline cocycles `New.Selmer.crysCocyclesAt v u` for
some v above ℓ, extended by zero from the decomposition group to relations on functions on
Gal(Ω/E). -/
def crysRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ v : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (crysCocyclesAt v u)

/-- The crystalline colength of the summand `u` modulo `ℓ ^ M`, with respect to a family `w` of
matrix representations of Gal(Ω/E): the length of the module of cocycles for `u` with values in
`(O/ℓ^M)^n` that obey every linear relation among the `(w x g - 1)_x` (`New.Selmer.ribetCocycles`),
modulo those that also obey the relations `New.Selmer.crysRelations u` of the crystalline cocycles
above `ℓ`. -/
abbrev crystallineColength {X σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : X → Gal(Ω/E) →* Matrix σ σ O) (M : ℕ) : ℕ∞ :=
  relLength (ribetCocycles w u (ℓ ^ M)) (obeying (crysRelations u) (QuotSpan ((ℓ : ↑O) ^ M)))

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, `O` the ring of integers of a finite Galois extension of `ℚ_ℓ` in `ℚ̄_ℓ`, and `u` a matrix
representation of `Gal(Ω/E)` over `O`. A function `c : Gal(Ω/E) → (O/a)^n` obeys the relations
`New.Selmer.crysRelations u` if and only if, for every place `v` of `E` above `ℓ`, its restriction
to the decomposition group of the chosen place over `v` obeys every linear relation
(`New.relationsOn`) that holds on the crystalline cocycles `New.Selmer.crysCocyclesAt v u`. -/
lemma obeying_crysRelations (u : Gal(Ω/E) →* Matrix n n O) {a : ↑O} :
    obeying (crysRelations u) (QuotSpan a) =
      ⨅ v : placesDividing E ℓ, (obeying (relationsOn (crysCocyclesAt v u)) (QuotSpan a)).comap
        (LinearMap.funLeft O (n → QuotSpan a) (↑)) := by
  ext c
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [crysRelations, obeying, forall_comm (α := _ →₀ _), LinearMap.funLeft, Function.comp_def]

end CrystallineConditions

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

section LocalEmbeddings

open Period IsAlgClosed GaloisRep Set Algebra.IsAlgebraic Setoid QuotientGroup

variable {ℓ : ℕ} [ThePrime ℓ] {E Γ : Type _} [Field E] [Group Γ] [TopologicalSpace Γ]
  {e : E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ}

/-- Every `ℤ_ℓ`-algebra map `O → ℂ_ℓ` is the restriction of an element of `Gp ℓ`, the Galois
group of `ℚ̄_ℓ` over `ℚ_ℓ`: it equals `coefficientEmbedding O g` for some `g`. -/
lemma coefficientEmbedding_surjective {O : CoeffRing ℓ} : (coefficientEmbedding O).Surjective := by
  intro γ
  -- Extend `γ` to an embedding `φ` of the algebraic extension `PadicAlgCl ℓ` of `O` in the
  -- algebraically closed field `ℂ_[ℓ]`; every such embedding comes from an element of `Gp ℓ`.
  let : Algebra O ℂ_[ℓ] := γ.toAlgebra
  have : Algebra.IsAlgebraic O (PadicAlgCl ℓ) := (isAlgebraic_iff_top ℤ_[ℓ] O).1 inferInstance
  have : Module.IsTorsionFree O ℂ_[ℓ] := (faithfulSMul_tower_top ℤ_[ℓ] O ℂ_[ℓ]).to_isTorsionFree
  let φ : PadicAlgCl ℓ →ₐ[O] ℂ_[ℓ] := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_gp_eq_algHom (φ.restrictScalars ℤ_[ℓ])
  refine ⟨g, AlgHom.ext fun x ↦ ?_⟩
  calc coefficientEmbedding O g x = φ x := (hg x).symm
    _ = γ x := φ.commutes x

/-- Let `emb` be an embedding `Ω → ℚ̄_ℓ` that induces the place `A` of `Ω`, with its map
`emb.toGp` from the decomposition group of `A` to `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. An element `g` of this
group acts on `O` through the Tate twist `tateTwist ℓ E O c`, the `c`-th power of the inverse
cyclotomic character, as the power `-c` of the local cyclotomic character at `emb.toGp g`. -/
lemma tateTwist_smul [CMFieldWithRoot5040 E] {O : CoeffRing ℓ} {A : ClosurePlace}
    {emb : PadicPlaceEmbedding E A ℓ} (c : ℕ) (g : decompGroup Gal(Ω/E) A) (x : Unit → ↑O) :
    tateTwist ℓ E O c g.val • x = cyclotomicGp (emb.toGp g) ^ (-c : ℤ) • x := by
  simp [funext_iff, emb.cyclotomicGp_eq_cyclotomicChar, tateTwist, cyclotomicInv, Units.smul_def,
    Algebra.smul_def]

variable [PadicIso ℓ]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise (`IsCompletionGroup e j`). Then `g` and `g'` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e` if and only if `g * g'⁻¹` is in the image of `j`. -/
lemma IsCompletionGroup.complexEmbeddingOf_eq_iff (hj : IsCompletionGroup e j) {g g' : Gp ℓ} :
    complexEmbeddingOf e g = complexEmbeddingOf e g' ↔ g * g'⁻¹ ∈ j.range := by
  have h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : E, g (e x) = e x := hj.2
  -- the left side says that `g⁻¹` and `g'⁻¹` agree on `e E`, the right that `g * g'⁻¹` fixes it
  simp [complexEmbeddingOf, g.symm_apply_eq, eq_comm, RingHom.ext_iff, h_range]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise. The index of this image is the number of distinct complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`, for `g` in `Gp ℓ`. -/
lemma IsCompletionGroup.index_eq_card_range (hj : IsCompletionGroup e j) :
    j.range.index = Nat.card (range (complexEmbeddingOf e)) := by
  -- Two elements give the same embedding iff their inverses lie in one coset of `j.range`.
  have h_left (g g' : Gp ℓ) : leftRel j.range g g' ↔ ker (complexEmbeddingOf e) g⁻¹ g'⁻¹ := by
    simp [hj.complexEmbeddingOf_eq_iff, leftRel_eq]
  exact Nat.card_congr
    ((Quotient.congr (Equiv.inv (Gp ℓ)) h_left).trans
      (quotientKerEquivRange (complexEmbeddingOf e)))

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, and `ι : ℂ ≃ ℚ̄_ℓ` the isomorphism fixed by `PadicIso ℓ`. Let `v` and `w` be places of `E`
above the prime `ℓ`, and `e_v`, `e_w` the restrictions to `E` of the embeddings `Ω → ℚ̄_ℓ` of their
charts `localChart`. If `ι⁻¹ ∘ g⁻¹ ∘ e_v = ι⁻¹ ∘ g'⁻¹ ∘ e_w` for some `g` and `g'` in
`Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, then `v = w`: a complex embedding determines its place above `ℓ`. -/
lemma eq_of_complexEmbeddingOf_localChart_eq [CMFieldWithRoot5040 E] {v w : placesDividing E ℓ}
    {g g' : Gp ℓ}
    (h_eq : complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g =
      complexEmbeddingOf ((localChart ℓ E w).e.comp (algebraMap E Ω)) g') :
    v = w := by
  -- the valuation ring that the chart at a place pulls back lies over that place
  have h_over (v : placesDividing E ℓ) :
      IsPlaceOver ((intQpBar ℓ).comap (localChart ℓ E v).e) v.1 := by
    obtain ⟨⟨h_comap : (intQpBar ℓ).comap (localChart ℓ E v).e = placeOver v.1, -⟩, -⟩ :=
      (localChart ℓ E v).inducesPlace
    simpa only [h_comap] using FinPlace.isPlaceOver_placeOver v.1
  ext x
  -- `x` lies in the place exactly when its image has norm `< 1`, and `Gp ℓ` acts by isometries.
  have h_norm :
      ‖(ιℓ (complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g x) : ℂ_[ℓ])‖ < 1 ↔
      ‖(ιℓ (complexEmbeddingOf ((localChart ℓ E w).e.comp (algebraMap E Ω)) g' x) : ℂ_[ℓ])‖ <
        1 := by
    rw [h_eq]
  simpa [← h_over v x, ← h_over w x, comap_apply_lt_one_iff, complexEmbeddingOf, ← smul_coe_Cp]
    using h_norm

open scoped Classical in
/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, and `ι : ℂ ≃ ℚ̄_ℓ` the isomorphism fixed by `PadicIso ℓ`. For each place `v` of `E` above the
prime `ℓ`, the chart `localChart ℓ E v` has an embedding `Ω → ℚ̄_ℓ` that induces a place above `v`.
Its restriction `e` to `E` gives the complex embeddings `complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`,
for `g` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. For distinct `v` these sets of embeddings are disjoint, so the
sums of `a` over them add up to at most the sum of `a` over all complex embeddings of `E`. -/
lemma sum_complexEmbeddingOf_le [CMFieldWithRoot5040 E] (a : (E →+* ℂ) → ℕ) :
    ∑ v : placesDividing E ℓ,
        ∑ σ : E →+* ℂ with
          ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g = σ,
        a σ ≤
      ∑ σ : E →+* ℂ, a σ := by
  let R (v : placesDividing E ℓ) : Finset (E →+* ℂ) :=
    {σ : E →+* ℂ | ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ E v).e.comp
      (algebraMap E Ω)) g = σ}
  -- An embedding determines its place, so the sets for distinct places are disjoint.
  have h_disj : Set.PairwiseDisjoint (Finset.univ : Finset (placesDividing E ℓ)) R :=
    fun v _ w _ hvw ↦ Finset.disjoint_filter.2 fun σ _ ⟨g, hg⟩ ⟨g', hg'⟩ ↦
      hvw (eq_of_complexEmbeddingOf_localChart_eq (hg.trans hg'.symm))
  rw [← Finset.sum_biUnion h_disj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end LocalEmbeddings

end New.Selmer

end

end GrhPort5

-- New.Congruences.FirstOrder.FittingBlock
section GrhPort6

/-!
# Modules of functions, Fitting ideals and trace ideals for Ribet's method

This file bounds Fitting ideals of modules `R^s / N` over `R = O[X j]`, `O` a discrete valuation
ring, through modules of functions, and states the conditions on traces and on common Ribet
elements. Each index `j : J` carries two pairs `τ j`, `τ' j` and `φ j`, `φ' j` of elements of `G`.
In the application `τ' j` is the inverse of the conjugate of `τ j`, so that `c (τ j) - c (τ' j)`
is the value at `τ j` of the sum of a cocycle `c` and its conjugate, an even class; likewise for
`φ`. The file also gives the linear algebra for several characters and for the main summand.

## Main definitions and results

* `New.Selmer.HasTriangleCost`, `New.Selmer.exists_mul_prod_X_mem_fittingIdeal`: if the module of
  functions `New.Selmer.formsMod` attached to `N ⊆ R^s`, `R = O[X j]`, satisfies a triangular
  condition along a finite set `I` of indices and a bound on lengths, then the Fitting ideal of
  `R^s / N` contains `∏ j ∈ I, X j` times a polynomial whose constant coefficient has bounded
  valuation.
* `New.Selmer.IsTraceIdeal`: an algebra `S` of families of polynomials in variables `X j` holds the
  characteristic polynomials, and an `S`-submodule `𝒥` holds the traces of given relations.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.formsMod Φ z N p`: the functions `g ↦ Ψ (z g)` on `G`, where `Ψ : O^n → O / p` runs
  over the `O`-linear maps that vanish on `Φ⁻¹ N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
-/

namespace New.Selmer

open Submodule Finset IsDiscreteValuationRing fittingIdeal MvPolynomial

variable {O G J n : Type} [CommRing O] [DVR O] [LinearOrder J] [Fintype n]
  {s : Finset G} {Φ : (n → O) →ₗ[O] s → MvPolynomial J O}

/-- There is a set `L ⊆ G` with two properties, where `Z₀` denotes the functions of `Z` that vanish
on `L`. (a) Let `j ∈ I` and `c ∈ Z₀`. If `c (τ i) = c (τ' i)` for all `i < j`, and
`c (φ i) = c (φ' i)` for those `i < j` in `I`, then `C • c (τ j) = C • c (τ' j)`. (b) Let `S ≤ Z₀`
be a submodule whose members vanish at all `τ j` and `τ' j` and have `c (φ j) = c (φ' j)` for
`j ∈ I`. Then the length of `Z / Z₀` plus the length of `S` modulo its `C`-torsion is at most
`b`. Here `relLength S T` is the length of `S / (S ⊓ T)`. -/
def HasTriangleCost {B : Type*} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B))
    (τ τ' φ φ' : J → G) (I : Finset J) (C : O) (b : ℕ∞) : Prop :=
  ∃ L : Set G,
    -- (a) the triangle along `I`
    (∀ j ∈ I, ∀ c ∈ Z ⊓ Submodule.pi L ⊥,
      (∀ i < j, c (τ i) = c (τ' i) ∧ (i ∈ I → c (φ i) = c (φ' i))) →
      C • c (τ j) = C • c (τ' j)) ∧
    -- (b) the cost
    ∀ S ≤ Z ⊓ Submodule.pi L ⊥,
      (∀ c ∈ S, (∀ j : J, c (τ j) = 0 ∧ c (τ' j) = 0) ∧ ∀ j ∈ I, c (φ j) = c (φ' j)) →
      relLength Z (Submodule.pi L ⊥) + relLength S (torsionBy O (G → B) C) ≤ b

omit [LinearOrder J] in
/-- Let `R` be the polynomial ring over `O` in the variables `X j` and `Φ : O^n → R^s`. Suppose
`p ≠ 0`, `Φ (p • O^n) ⊆ T`, and that modulo `T` the basis vector of `R^s` at each `g ∈ s` is
`Φ (z g)`. Let `T₀` be `T` plus all vectors of polynomials without constant term. Then the Fitting
ideal of `R^s / T` contains an element whose constant coefficient has valuation at most
`#s * addVal O C` plus the length, modulo `C`-torsion, of the module `formsMod Φ z T₀ p` of the
functions `Ψ ∘ z` for linear `Ψ : O^n → O / p` vanishing on `Φ⁻¹ T₀`. -/
lemma exists_mem_fittingIdeal_addVal_constantCoeff_le [DecidableEq G] [Finite J] {z : G → n → O}
    {T : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p : O} (C : O) (hp : p ≠ 0)
    (hT_smul_p : ∀ v : n → O, Φ (p • v) ∈ T)
    (h_basis : ∀ g : s, Φ (z g) - Pi.single g (1 : MvPolynomial J O) ∈ T) :
    ∃ d ∈ fittingIdeal T, addVal O (constantCoeff d) ≤
      relLength (formsMod Φ z (T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤) p)
        (torsionBy O (G → Unit → QuotSpan p) C) + #s * addVal O C := by
  -- `K` adds to `T₀` the relations that make the forms `C`-torsion, at the cost `f`; it holds the
  -- rows of `C • 1`. So `f * C ^ #s` lies in `fittingIdeal T` up to a polynomial `r` without
  -- constant term.
  set T₀ : Submodule (MvPolynomial J O) (s → MvPolynomial J O) :=
    T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤
  have hTT₀ : T ≤ T₀ := le_sup_left
  obtain ⟨f, K, hT₀K, hf, hC, hFittK⟩ : ∃ f : O, ∃ K ≥ T₀,
      addVal O f ≤ relLength (formsMod Φ z T₀ p) (torsionBy O (G → Unit → QuotSpan p) C) ∧
      (∀ ⦃w : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p,
        Ψ ∘ z ∈ torsionBy O (G → Unit → QuotSpan p) C → Ψ w = 0) → Φ w ∈ K) ∧
      ∀ d ∈ fittingIdeal K, f • d ∈ fittingIdeal T₀ :=
    fittingIdeal.exists_addVal_le_relLength z hp (fun w ↦ hTT₀ (hT_smul_p w)) _
  have h_rows (g : s) : (C • (1 : Matrix s s (MvPolynomial J O))) g ∈ K := by
    have hCg : Φ (C • z g) ∈ K := hC fun Ψ hΨ ↦ by simpa using congrFun hΨ g
    have h_row : (C • (1 : Matrix s s (MvPolynomial J O))) g =
        Φ (C • z g) - C • (Φ (z g) - Pi.single g 1) := by
      ext1 g'
      simp [smul_sub, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h_row]
    exact sub_mem hCg (smul_of_tower_mem K C (hT₀K (hTT₀ (h_basis g))))
  have h_det : Matrix.det (C • (1 : Matrix s s (MvPolynomial J O))) ∈ fittingIdeal K :=
    subset_span ⟨C • 1, h_rows, rfl⟩
  obtain ⟨d, hd, r, hr, hdr⟩ :
      ∃ d ∈ fittingIdeal T, ∃ r : MvPolynomial J O, constantCoeff r = 0 ∧
        d + r = f • Matrix.det (C • (1 : Matrix s s (MvPolynomial J O))) :=
    mem_sup.1 (fittingIdeal.sup_smul_top_le (hFittK _ h_det))
  have hd_coeff : constantCoeff d = f * C ^ #s := by simp [eq_sub_of_add_eq hdr, hr]
  refine ⟨d, hd, ?_⟩
  grw [hd_coeff, addVal_mul, addVal_pow, hf, nsmul_eq_mul]

/-- Let `Φ : O^n → R^s` with `R = O[X j]`, `p ≠ 0`, `Φ (p • O^n) ⊆ T`, and put `y g = Φ (z g)`.
Suppose that `y (τ i) - y (τ' i) = X i • (y (φ i) - y (φ' i))` modulo `T` for all `i`, and that
`X i • (y (φ i) - y (φ' i))` lies in `T` for `i < j`. Suppose that every linear `Ψ : O^n → O / p`
that vanishes on `Φ⁻¹ T` and has `Ψ (z (τ i)) = Ψ (z (τ' i))` for `i < j` has
`C • Ψ (z (τ j)) = C • Ψ (z (τ' j))`. Then `C X j • (y (φ j) - y (φ' j))` lies in `T`. -/
lemma smul_X_smul_mem_of_forall_form {z : G → n → O}
    {T : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p C : O} {τ τ' φ φ' : J → G} {j : J}
    (hp : p ≠ 0) (hT_smul_p : ∀ v : n → O, Φ (p • v) ∈ T)
    (h_tie : ∀ i : J, Φ (z (τ i) - z (τ' i)) - X (R := O) i • Φ (z (φ i) - z (φ' i)) ∈ T)
    (h_lt : ∀ i < j, X (R := O) i • Φ (z (φ i) - z (φ' i)) ∈ T)
    (h_form : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃v : n → O⦄, Φ v ∈ T → Ψ v = 0) →
      (∀ i < j, Ψ (z (τ i)) = Ψ (z (τ' i))) → C • Ψ (z (τ j)) = C • Ψ (z (τ' j))) :
    (C • X (R := O) j) • Φ (z (φ j) - z (φ' j)) ∈ T := by
  have h_rel : Φ (C • (z (τ j) - z (τ' j))) ∈ T := by
    -- By duality it is enough that every form `Ψ` kills the vector.
    refine mem_of_forall_form_eq_zero hp hT_smul_p fun Ψ hΨ ↦ ?_
    have hΨ_τ (i : J) (hij : i < j) : Ψ (z (τ i)) = Ψ (z (τ' i)) := by
      rw [← sub_eq_zero, ← map_sub]
      exact hΨ ((sub_mem_iff_left T (h_lt i hij)).1 (h_tie i))
    rw [map_smul, map_sub, smul_sub, h_form Ψ hΨ hΨ_τ, sub_self]
  simpa [smul_sub] using sub_mem h_rel (smul_of_tower_mem T C (h_tie j))

/-- Let `O` be a discrete valuation ring, `R` the polynomial ring over `O` in the variables `X j`,
let `Φ : O^n → R^s` and put `y g = Φ (z g)`. Suppose `p ≠ 0` and `Φ (p • O^n) ⊆ N`. Suppose that
modulo `N`, the basis vector of `R^s` at each `g ∈ s` is `y g`, and `y (τ j) = X j • y (φ j)` and
`y (τ' j) = X j • y (φ' j)` for every `j`. Suppose that every `i` below a member of `I` lies in `I`
or has `X i • R^s ⊆ N`. Let `Z = formsMod Φ z N p` be the module of the functions `Ψ ∘ z` on `G`,
for linear `Ψ : O^n → O / p` vanishing on `Φ⁻¹ N`, and suppose `HasTriangleCost` for `Z`: there is a
set `A ⊆ G` with two properties, where `Z₀` is the part of `Z` that vanishes on `A`. (a) For `j ∈ I`
and `c ∈ Z₀`, if `c (τ i) = c (τ' i)` for all `i < j` and `c (φ i) = c (φ' i)` for those `i < j` in
`I`, then `C • c (τ j) = C • c (τ' j)`. (b) The length of `Z / Z₀` plus the length of `Z₁` modulo
its `C`-torsion is at most `b`, for every submodule `Z₁ ≤ Z₀` whose members `c` vanish at all `τ j`,
`τ' j` and have `c (φ j) = c (φ' j)` for `j ∈ I`. Then the Fitting ideal of `R^s / N` contains
`F * ∏ j ∈ I, X j` for some polynomial `F` whose constant coefficient has valuation at most
`b + (#I + #s) * addVal O C`. -/
lemma exists_mul_prod_X_mem_fittingIdeal [DecidableEq G] [Finite J] {z : G → n → O}
    {N : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p : O} {τ τ' φ φ' : J → G}
    {C : O} {I : Finset J} {b : ℕ∞} (hp : p ≠ 0)
    (h_cost : HasTriangleCost (formsMod Φ z N p) τ τ' φ φ' I C b)
    (hN_smul_p : ∀ v : n → O, Φ (p • v) ∈ N)
    (h_basis : ∀ g : s, Φ (z g) - Pi.single g (1 : MvPolynomial J O) ∈ N)
    (hτ : ∀ j : J, Φ (z (τ j)) - X (R := O) j • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j : J, Φ (z (τ' j)) - X (R := O) j • Φ (z (φ' j)) ∈ N)
    (hI : ∀ j ∈ I, ∀ i < j, i ∈ I ∨ ∀ v : s → MvPolynomial J O, X (R := O) i • v ∈ N) :
    ∃ F : MvPolynomial J O,
      addVal O (constantCoeff F) ≤ b + (#I + #s) * addVal O C ∧
      F * ∏ j ∈ I, X j ∈ fittingIdeal N := by
  -- Enlarge `N` in three stages and follow the Fitting ideal back. The first, to `K`, costs a
  -- length (`fittingIdeal.exists_addVal_le_relLength`). The second, to `T`, is a triangle
  -- (`fittingIdeal.exists_ge_mul_prod_mem`). In the third, what remains is read at `X j = 0`
  -- (`exists_mem_fittingIdeal_addVal_constantCoeff_le`).
  obtain ⟨A, h_tri, h_len⟩ := h_cost
  -- First stage: `K` adds the relations that make the forms vanish on `A`, at the cost `e`.
  obtain ⟨e, K, hNK, he, hA, hFittK⟩ : ∃ e : O, ∃ K ≥ N,
      addVal O e ≤ relLength (formsMod Φ z N p) (.pi A ⊥) ∧
      (∀ ⦃w : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ Submodule.pi A ⊥ → Ψ w = 0) →
        Φ w ∈ K) ∧
      ∀ d ∈ fittingIdeal K, e • d ∈ fittingIdeal N :=
    fittingIdeal.exists_addVal_le_relLength z hp hN_smul_p (.pi A ⊥)
  have sol_le {K' : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} (hK' : K ≤ K') :
      formsMod Φ z K' p ≤ formsMod Φ z N p ⊓ .pi A ⊥ := by
    refine le_inf (formsMod_anti z (hNK.trans hK')) fun f hf g hg ↦ ?_
    obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hf
    exact hΨ (hK' (hA fun _ h ↦ h g hg))
  -- Second stage: `T` adds the vectors `v j`, for `j ∈ I` in increasing order.
  let v : J → s → MvPolynomial J O := fun j ↦ Φ (z (φ j) - z (φ' j))
  have h_diff (i : J) : Φ (z (τ i) - z (τ' i)) - X (R := O) i • v i ∈ K := by
    simpa [v, smul_sub, sub_sub_sub_comm] using hNK (sub_mem (hτ i) (hτ' i))
  have h_step (j : J) (hj : j ∈ I) (T : Submodule (MvPolynomial J O) (s → MvPolynomial J O))
      (hKT : K ≤ T) (hvT : ↑I ∩ Set.Iio j ⊆ v ⁻¹' T) : (C • X (R := O) j) • v j ∈ T := by
    have h_lt (i : J) (hij : i < j) : X (R := O) i • v i ∈ T := by
      rcases hI j hj i hij with hi | hX
      · exact T.smul_mem (X i) (hvT ⟨hi, hij⟩)
      · exact hKT (hNK (hX (v i)))
    refine smul_X_smul_mem_of_forall_form hp (fun w ↦ hKT (hNK (hN_smul_p w)))
      (fun i ↦ hKT (h_diff i))
      h_lt fun Ψ hΨ hΨ_τ ↦ ?_
    exact h_tri j hj (Ψ ∘ z) (sol_le hKT (mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩)) fun i hij ↦
      ⟨hΨ_τ i hij, fun hi ↦ Ψ.sub_mem_ker_iff.1 (hΨ (hvT ⟨hi, hij⟩))⟩
  obtain ⟨T, hKT, hvT, hFittT⟩ :
      ∃ T ≥ K, ↑I ⊆ v ⁻¹' T ∧ ∀ d ∈ fittingIdeal T, d * ∏ j ∈ I, C • X j ∈ fittingIdeal K :=
    fittingIdeal.exists_ge_mul_prod_mem (fun j ↦ C • X j) h_step
  -- Third stage: `T₀` adds the vectors of polynomials without constant term.
  let T₀ : Submodule (MvPolynomial J O) (s → MvPolynomial J O) :=
    T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤
  obtain ⟨d, hd, hd_val⟩ : ∃ d ∈ fittingIdeal T, addVal O (constantCoeff d) ≤
      relLength (formsMod Φ z T₀ p) (torsionBy O (G → Unit → QuotSpan p) C) + #s * addVal O C :=
    exists_mem_fittingIdeal_addVal_constantCoeff_le C hp (fun w ↦ hKT (hNK (hN_smul_p w)))
      fun g ↦ hKT (hNK (h_basis g))
  have h_lengths : relLength (formsMod Φ z N p) (.pi A ⊥) +
      relLength (formsMod Φ z T₀ p) (torsionBy O (G → Unit → QuotSpan p) C) ≤ b := by
    refine h_len _ (sol_le (le_sup_of_le_left hKT)) fun c hc ↦ ?_
    obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hc
    -- A vector that is `X j • y'` modulo `N` lies in `T₀`.
    have h_mem {j : J} {y y' : s → MvPolynomial J O} (hy : y - X (R := O) j • y' ∈ N) :
        y ∈ T₀ := by
      rw [← sub_add_cancel y (X (R := O) j • y')]
      exact add_mem_sup (hKT (hNK hy)) (smul_mem_smul (by simp) mem_top)
    exact ⟨fun j ↦ ⟨hΨ (h_mem (hτ j)), hΨ (h_mem (hτ' j))⟩,
      fun j hj ↦ Ψ.sub_mem_ker_iff.1 (hΨ (mem_sup_left (hvT hj)))⟩
  refine ⟨(e * C ^ #I) • d, ?_, ?_⟩
  · calc addVal O (constantCoeff ((e * C ^ #I) • d))
      _ = addVal O e + addVal O (constantCoeff d) + #I * addVal O C := by
        simp [add_right_comm]
      _ ≤ b + (#I + #s) * addVal O C := by
        grw [he, hd_val, ← add_assoc, h_lengths, add_assoc, add_mul, add_comm (#s * addVal O C)]
  · -- From `fittingIdeal T` back to `fittingIdeal K` costs `∏ j ∈ I, C • X j`, and back to
    -- `fittingIdeal N` costs `e`.
    simpa [prod_smul, mul_smul] using hFittK _ (hFittT d hd)

end New.Selmer

section RibetFirstOrder

namespace New.Selmer

open IsDiscreteValuationRing Matrix Module Submodule Polynomial MonoidAlgebra Finset Sum
  CompleteLattice
open Finsupp (linearCombination)
open MvPolynomial hiding X C aeval eval funext comap ext

section Definitions

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  {S : Subalgebra O (Y → MvPolynomial J L)}

/-- Elements of `S` and `𝒥` are families, indexed by `x : Y`, of polynomials over `L` in the
variables `X j`. The algebra `S` contains the variables and the coefficients of the characteristic
polynomials of `u`. The `S`-module `𝒥` contains `p` times the traces of the `u x g` and, for each
relation that ties `τ i` to `φ i`, the traces of its products with the `u x g` on the right. -/
structure IsTraceIdeal (𝒥 : Submodule S (Y → MvPolynomial J L)) {A : Type*} {K : Sort*}
    [CommRing A] [Algebra O A] [Algebra A L] (u : Y → G → Matrix σ σ A) (p : O) (τ φ : K → G)
    (k : K → J) (ε : J → O[X]) : Prop where
  /-- The algebra `S` contains the constant families `X j`. -/
  X_mem (j : J) : (fun _ : Y ↦ MvPolynomial.X j) ∈ S
  /-- The algebra `S` contains the coefficients of the characteristic polynomials of the `u x g`,
  as families of constants. -/
  charpoly_coeff_mem (g : G) (n : ℕ) :
    (fun x : Y ↦ MvPolynomial.C (algebraMap A L ((u x g).charpoly.coeff n))) ∈ S
  /-- The `S`-module `𝒥` contains `p` times the trace of `u x g`. -/
  smul_trace_mem (g : G) :
    (fun x : Y ↦ MvPolynomial.C (algebraMap A L (p • (u x g).trace))) ∈ 𝒥
  /-- The `S`-module `𝒥` contains the trace of
  `(τ i - 1 - X (k i) * (φ i - 1) * ε (k i) (φ i)) * g` under `u x`. -/
  trace_relation_mem (g : G) (i : K) :
    (fun x : Y ↦
      MvPolynomial.C (algebraMap A L ((u x (τ i) - 1) * u x g).trace) -
        MvPolynomial.X (k i) *
          MvPolynomial.C
            (algebraMap A L (((X - 1) * ε (k i)).aeval (u x (φ i)) * u x g).trace)) ∈ 𝒥

variable [Group G] (u : Y → G →* Matrix σ σ O) (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- The cocycles `c : G → B ^ r` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x` (`ribetCocyclesIn u ρ B`) and vanish on the set `T` and at `γ`. -/
noncomputable def ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r]
    (ρ : G →* Matrix r r O) (B : Type) [AddCommGroup B] [Module O B] (T : Set G) (γ : G) :
    Submodule O (G → r → B) :=
  ribetCocyclesIn u ρ B ⊓ Submodule.pi T ⊥ ⊓ (LinearMap.proj γ).ker

/-- Membership in `ribetCocyclesVanishingOn`, clause by clause: `c` lies in
`ribetCocyclesVanishingOn u ρ B T γ` iff `c` lies in `ribetCocyclesIn u ρ B`, `c g = 0` for all
`g ∈ T`, and `c γ = 0`. -/
lemma mem_ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r] {ρ : G →* Matrix r r O}
    {B : Type} [AddCommGroup B] [Module O B] {T : Set G} {γ : G} {c : G → r → B} :
    c ∈ ribetCocyclesVanishingOn u ρ B T γ ↔
      c ∈ ribetCocyclesIn u ρ B ∧ (∀ g ∈ T, c g = 0) ∧ c γ = 0 :=
  by simp only [ribetCocyclesVanishingOn, Submodule.mem_inf, Submodule.mem_pi, Pi.bot_apply,
    Submodule.mem_bot, LinearMap.mem_ker, LinearMap.proj_apply, and_assoc]

/-- A character `χ` as a representation by `1 × 1` matrices. -/
noncomputable abbrev rankOneRep (χ : G →* O) : G →* Matrix Unit Unit O :=
  (scalar Unit).toMonoidHom.comp χ

/-- The function `c : G → O / p` is a cocycle for the character `χ` that obeys the linear relations
among the families `(u x g - 1)_x` and vanishes at the `δ v`; if `c γ = 0`, then every `χ g - 1`
kills `c a`. -/
def IsCharacterCocycle (χ : G →* O) (δ : W → G) (γ a : G) {p : O} (c : G → Unit → QuotSpan p) :
    Prop :=
  -- (a) a cocycle for `χ` that obeys the relations
  c ∈ ribetCocycles u (rankOneRep χ) p ∧
  -- (b) zero at the `δ v`
  (∀ v : W, c (δ v) = 0) ∧
  -- (c) if `c γ = 0`, every `χ g - 1` kills `c a`
  (c γ = 0 → ∀ g : G, (χ g - 1) • c a = 0)

/-- The finite set `s` detects the module `Z` of functions: an element of `Z` that vanishes on `s`
is zero. -/
def IsDetectedBy {B : Type*} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B))
    (s : Finset G) : Prop :=
  ∀ c ∈ Z, (∀ g ∈ s, c g = 0) → c = 0

/-- One Ribet element for a family `β` of functions `β i : Y → L`. Here `S` is an algebra of
families, indexed by `x : Y`, of polynomials over `L` in the variables `X j`, and `𝒥` is an
`S`-module of such families. Every family of constant polynomials `x ↦ C (β i x)` lies in `S` and
vanishes on `𝓧`. One `f : S` multiplies all of them into `𝒥`; for `x ∈ 𝓧`, `f x` has no monomial
properly dividing `∏ X j`; and the coefficient of `∏ X j` in `f π` is `c`. -/
def IsCommonRibetElement [Fintype J] {I : Type*} (β : I → Y → L) {𝓧 : Set Y} (π : 𝓧) (c : L) :
    Prop :=
  (∀ i : I, (fun x : Y ↦ MvPolynomial.C (β i x)) ∈ S) ∧
  (∀ (i : I) (x : 𝓧), β i x = 0) ∧
  ∃ f : S,
    -- (a) `f` multiplies every `β i` into `𝒥`
    (∀ i : I, f.1 * (fun x : Y ↦ MvPolynomial.C (β i x)) ∈ 𝒥) ∧
    -- (b) on `𝓧`, `f` has no term below `∏ X j`
    (∀ x : 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.1 x).coeff d = 0) ∧
    -- (c) the coefficient of `∏ X j` at `π`
    (f.1 π).coeff (∑ j : J, Finsupp.single j 1) = c

end Definitions

-- The coefficientwise map makes `MvPolynomial J L` an algebra over `MvPolynomial J O`.
attribute [local instance] algebraMvPolynomial

section SmallLemmas

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Let `N` be a module of vectors over `A`, let `η e` be finitely many characters of `A`, and let
`c j` be finitely many coordinates. If for each `e` and each `i` some `w ∈ N` has coordinates
`w (c j)` that `η e` sends to the unit vector `i`, then for each `i` one `w ∈ N` does so for all `e`
at once. -/
lemma exists_common_unit_row {Λ A E ι κ : Type} [CommRing Λ] [Ring A] [Algebra Λ A] [Fintype E]
    [Fintype κ] [DecidableEq κ] (η : E → A →ₐ[Λ] Λ) (N : Submodule A (ι → A)) (c : κ → ι)
    (h_unit : ∀ (e : E) (i : κ), ∃ w ∈ N, ∀ j : κ, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ (e : E) (j : κ), η e (w (c j)) = if j = i then 1 else 0 := by
  classical
  choose m hm hm_eq using h_unit
  suffices ∃ w ∈ N, ∀ e ∈ univ, ∀ j : κ, η e (w (c j)) = if j = i then 1 else 0 by simpa
  -- Correct `w` on one more character `e` without changing it on the earlier ones.
  induction (univ : Finset E) using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert e s _ ih =>
    obtain ⟨w, hw, hw_eq⟩ := ih
    let w' : ι → A := w + ∑ j : κ, ((if j = i then 1 else 0) - w (c j)) • m e j
    have hw' : w' ∈ N := add_mem hw (sum_mem fun j _ ↦ N.smul_mem _ (hm e j))
    have h_new (j : κ) : η e (w' (c j)) = if j = i then 1 else 0 := by simp [w', hm_eq]
    have h_old (e' : E) (he' : e' ∈ s) (j : κ) : η e' (w' (c j)) = if j = i then 1 else 0 := by
      simp [w', hw_eq e' he']
    exact ⟨w', hw', (forall_mem_insert ..).2 ⟨h_new, h_old⟩⟩

/-- Let `R` be a `Λ`-algebra with characters `χ e : R →ₐ[Λ] Λ`, and let `π e` have `χ e (π e) = μ e`
and `χ e' (π e) = 0` for `e' ≠ e`. Let `N` be a module of relations among generators indexed by
`ι₀ ⊕ ι`. Suppose that the generators in `ι` suffice modulo the kernel of each `χ e`: for each `e`
and `i : ι₀` some `w ∈ N` is, under `χ e`, the unit vector `i` on `ι₀`. Let each row of `B e` be
`χ e` of the `ι`-part of some `w ∈ N` whose `ι₀`-part `χ e` kills. Then there is a square matrix `M`
with rows in `N` such that `det (χ e M) = μ e ^ #ι det (B e)` for all `e`. -/
lemma exists_rows_det_eq_pow_mul_det {Λ R E ι₀ ι : Type} [CommRing Λ] [Ring R] [Algebra Λ R]
    [Fintype E] [DecidableEq E] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι]
    (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) (N : Submodule R (ι₀ ⊕ ι → R))
    (h_gen : ∀ (e : E) (i : ι₀), ∃ w ∈ N, ∀ j : ι₀, χ e (w (.inl j)) = if j = i then 1 else 0)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∃ w ∈ N,
      (∀ j : ι₀, χ e (w (.inl j)) = 0) ∧ ∀ i : ι, χ e (w (.inr i)) = B e l i) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ k : ι₀ ⊕ ι, M k ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by
  classical
  -- The rows of `ι₀`: one relation that is the unit vector on every character at once
  -- (`exists_common_unit_row`). The rows of `ι`: `∑ e π e w e l` with `w e l` from `hB`, which is
  -- `μ e` times row `l` of `B e` on `χ e`, and zero on `ι₀`.
  choose w hw hw_zero hw_eq using hB
  have unit_row (i : ι₀) :
      ∃ v ∈ N, ∀ (e : E) (j : ι₀), χ e (v (.inl j)) = if j = i then 1 else 0 :=
    exists_common_unit_row χ N Sum.inl h_gen i
  choose v hv hv_eq using unit_row
  let M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R := Sum.elim v fun l ↦ ∑ e', π e' • w e' l
  have h_first (e : E) (i j : ι₀) : χ e (M (.inl i) (.inl j)) = if j = i then 1 else 0 :=
    hv_eq i e j
  have h_last (e : E) (l : ι) (k : ι₀ ⊕ ι) :
      χ e (M (.inr l) k) = μ e * χ e (w e l k) := by
    simp [M, Finset.sum_apply, hπ]
  refine ⟨M, fun k ↦ ?_, fun e ↦ ?_⟩
  · rcases k with i | l
    · exact hv i
    · exact sum_mem fun e' _ ↦ N.smul_mem _ (hw e' l)
  -- On `χ e` the matrix is block triangular, with `1` and `μ e • B e` on the diagonal.
  have h_blocks : M.map (χ e) = fromBlocks 1 ((M.map (χ e)).toBlocks₁₂) 0 (μ e • B e) := by
    ext (i | l) (j | j)
    · simp [h_first, Matrix.one_apply, eq_comm (a := i)]
    · rfl
    · simp [h_last, hw_zero]
    · simp [h_last, hw_eq]
  rw [h_blocks, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul]

/-- Let `R` be a `Λ`-algebra with characters `χ e : R →ₐ[Λ] Λ`, of kernels `𝔨 e`, let `π e` have
`χ e (π e) = μ e` and `χ e' (π e) = 0` for `e' ≠ e`, and let `y` span a left `R`-module `C`. If the
`y (inr i)` generate `C` modulo `𝔨 e • C` for every `e`, and each row of `B e` is a relation among
them modulo `𝔨 e • C`, then there is a square matrix `M` over `R`, whose rows are relations among
the `y k`, such that `det (χ e M) = μ e ^ #ι det (B e)` for all `e`. -/
lemma exists_relations_det_eq_pow_mul_det {Λ R C E ι₀ ι : Type} [CommRing Λ] [Ring R]
    [Algebra Λ R] [AddCommGroup C] [Module R C] [Fintype E] [DecidableEq E] [Fintype ι₀]
    [DecidableEq ι₀] [Fintype ι] [DecidableEq ι] (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) {y : ι₀ ⊕ ι → C}
    (hy : Submodule.span R (Set.range y) = ⊤)
    (h_gen : ∀ e : E, Submodule.span R (Set.range (y ∘ Sum.inr)) ⊔ RingHom.ker (χ e) • ⊤ = ⊤)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∑ i : ι, algebraMap Λ R (B e l i) • y (.inr i) ∈
      RingHom.ker (χ e) • (⊤ : Submodule R C)) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ l : ι₀ ⊕ ι, ∑ k : ι₀ ⊕ ι, M l k • y k = 0) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by
  -- The relations are the kernel of `f ↦ ∑ f k • y k`; an element of `𝔨 e • C` is such a sum
  -- with all coefficients in `𝔨 e`, as `y` spans `C`.
  let N : Submodule R (ι₀ ⊕ ι → R) := LinearMap.ker (Fintype.linearCombination R y)
  have mem_N (w : ι₀ ⊕ ι → R) : w ∈ N ↔ ∑ k, w k • y k = 0 := by
    simp [N, Fintype.linearCombination_apply]
  have h_ker (e : E) {m : C} (hm : m ∈ RingHom.ker (χ e) • (⊤ : Submodule R C)) :
      ∃ κ : ι₀ ⊕ ι → R, (∀ k, χ e (κ k) = 0) ∧ ∑ k, κ k • y k = m := by
    rw [← hy] at hm
    refine Submodule.smul_induction_on (p := fun m ↦ ∃ κ : ι₀ ⊕ ι → R,
      (∀ k, χ e (κ k) = 0) ∧ ∑ k, κ k • y k = m) hm (fun a ha c hc ↦ ?_) fun m₁ m₂ h₁ h₂ ↦ ?_
    · obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hc
      refine ⟨fun k ↦ a * f k, fun k ↦ ?_, by simp [Finset.smul_sum, mul_smul]⟩
      rw [map_mul, RingHom.mem_ker.1 ha, zero_mul]
    · obtain ⟨κ₁, hκ₁, rfl⟩ := h₁
      obtain ⟨κ₂, hκ₂, rfl⟩ := h₂
      exact ⟨κ₁ + κ₂, fun k ↦ by simp [hκ₁, hκ₂], by simp [add_smul, Finset.sum_add_distrib]⟩
  suffices h_rows : ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R, (∀ l, M l ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det by
    simpa only [mem_N] using h_rows
  refine exists_rows_det_eq_pow_mul_det χ hπ N (fun e i ↦ ?_) B fun e l ↦ ?_
  · -- `y (inl i)` is a combination of the `y (inr i')` plus an element of `𝔨 e • C`.
    have h_top : y (.inl i) ∈ Submodule.span R (Set.range (y ∘ Sum.inr)) ⊔
        RingHom.ker (χ e) • (⊤ : Submodule R C) := by
      rw [h_gen e]
      exact Submodule.mem_top
    obtain ⟨a, ha, m, hm, h_sum⟩ := Submodule.mem_sup.1 h_top
    obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 ha
    obtain ⟨κ, hκ, rfl⟩ := h_ker e hm
    refine ⟨Pi.single (.inl i) 1 - Sum.elim (fun _ ↦ 0) f - κ, (mem_N _).2 ?_, fun j ↦ ?_⟩
    · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add,
        Function.comp_apply] at h_sum ⊢
      simp [Pi.single_apply, ← h_sum]
    · simp [hκ, Pi.single_apply, eq_comm]
  · obtain ⟨κ, hκ, h_sum⟩ := h_ker e (hB e l)
    refine ⟨Sum.elim (fun _ ↦ 0) (fun i ↦ algebraMap Λ R (B e l i)) - κ, (mem_N _).2 ?_, fun j ↦ ?_,
      fun i ↦ ?_⟩
    · simp [sub_smul, Finset.sum_sub_distrib, Fintype.sum_sum_type, h_sum]
    · simp [hκ]
    · simp [hκ]

/-- If each of finitely many `ψ x` kills an element on which all characters `η e` are `1`, then one
such element is killed by all `ψ x`. -/
lemma exists_forall_eq_one_and_forall_eq_zero {Λ A B E I : Type} [CommRing Λ] [Ring A] [Ring B]
    [Algebra Λ A] [Algebra Λ B] [Fintype I] (η : E → A →ₐ[Λ] Λ) (ψ : I → A →ₐ[Λ] B)
    (h_each : ∀ x : I, ∃ k : A, (∀ e : E, η e k = 1) ∧ ψ x k = 0) :
    ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x : I, ψ x k = 0 := by
  classical
  suffices ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x ∈ univ, ψ x k = 0 by simpa
  -- Multiply the given elements.
  induction (univ : Finset I) using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s _ ih =>
    obtain ⟨k, hkη, hkψ⟩ : ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x' ∈ s, ψ x' k = 0 := ih
    obtain ⟨k', hk'η, hk'ψ⟩ : ∃ k' : A, (∀ e : E, η e k' = 1) ∧ ψ x k' = 0 := h_each x
    exact ⟨k * k', by simp [hkη, hk'η], by simp +contextual [hkψ, hk'ψ]⟩

/-- Let `η k` be finitely many characters of `A` and `a : A`. If `c` is a multiple of the product of
the differences `η e a - η k a` over `k ≠ e`, then some element of `A` is `c` on the character `η e`
and `0` on the other characters. -/
lemma exists_apply_eq_ite_of_prod_dvd {Λ A E : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype E] [DecidableEq E] (η : E → A →ₐ[Λ] Λ) (a : A) {e : E} {c : Λ}
    (hc : ∏ k ∈ ({e}ᶜ : Finset E), (η e a - η k a) ∣ c) :
    ∃ q : A, ∀ e' : E, η e' q = if e' = e then c else 0 := by
  obtain ⟨w, rfl⟩ : ∃ w : Λ, c = (∏ k ∈ {e}ᶜ, (η e a - η k a)) * w := hc
  let P : Λ[X] := ∏ k ∈ {e}ᶜ, (X - Polynomial.C (η k a))
  refine ⟨w • aeval a P, fun e' ↦ ?_⟩
  have h_value : η e' (w • aeval a P) = w * ∏ k ∈ {e}ᶜ, (η e' a - η k a) := by
    rw [map_smul, ← aeval_algHom_apply]
    simp [P]
  rw [h_value]
  split_ifs with he
  · rw [he, mul_comm]
  · rw [prod_eq_zero (i := e') (by simpa using he) (sub_self _), mul_zero]

/-- An element of the Fitting ideal of the image `f N` is a linear combination of determinants of
matrices `B i` whose rows are the images of elements `B' i j` of `N`. -/
lemma exists_sum_mul_det_of_mem_fittingIdeal_map {R ι M : Type} [CommRing R] [Fintype ι]
    [DecidableEq ι] [AddCommGroup M] [Module R M] {N : Submodule R M} {f : M →ₗ[R] ι → R} {d : R}
    (hd : d ∈ fittingIdeal (N.map f)) :
    ∃ (l : ℕ) (w : Fin l → R) (B : Fin l → Matrix ι ι R) (B' : Fin l → ι → M),
      (∀ (i : Fin l) (j : ι), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : ι), f (B' i j) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by
  rw [fittingIdeal] at hd
  obtain ⟨l, w, D, hw⟩ :
      ∃ (l : ℕ) (w : Fin l → R) (D : Fin l → det '' {B : Matrix ι ι R | ∀ j : ι, B j ∈ N.map f}),
        ∑ i : Fin l, w i • (D i : R) = d :=
    mem_span_set'.1 hd
  have h_det (i : Fin l) :
      ∃ B : Matrix ι ι R, (∀ j : ι, ∃ b ∈ N, f b = B j) ∧ B.det = D i := (D i).prop
  choose B hB hB_det using h_det
  choose B' hB' hB'_eq using hB
  exact ⟨l, w, B, B', hB', hB'_eq, by simp [hB_det, ← hw]⟩

/-- The ideal spanned by the monomials that do not divide `∏ X j`. -/
noncomputable abbrev nonDivisorIdeal (O J : Type) [CommRing O] [Fintype J] :
    Ideal (MvPolynomial J O) :=
  restrictSupportIdeal O (Set.Iic (∑ j : J, Finsupp.single j 1))ᶜ (isLowerSet_Iic _).compl

/-- A polynomial lies in `nonDivisorIdeal O J` if and only if none of its monomials divides
`∏ X j`. -/
lemma mem_nonDivisorIdeal [Fintype J] {f : MvPolynomial J O} :
    f ∈ nonDivisorIdeal O J ↔ ∀ d ∈ f.support, ¬d ≤ ∑ j : J, Finsupp.single j 1 :=
  Iff.rfl

/-- Let `X j` (`j : J`) be finitely many variables over the commutative ring `O`, each with a type
`ty j`. If `ty i < e`, the product of `X i` with `∏ j with ty j < e, X j` is divisible by `X i ^ 2`,
so it lies in `nonDivisorIdeal O J`, the ideal spanned by the monomials that do not divide
`∏ X j`. -/
lemma X_mem_colon_nonDivisorIdeal [Fintype J] {t : ℕ} {ty : J → Fin t} {i : J} {e : Fin t}
    (h_lt : ty i < e) :
    MvPolynomial.X i ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} := by
  classical
  let d : J →₀ ℕ := Finsupp.single i 1 + ∑ j : J with ty j < e, Finsupp.single j 1
  have h_monomial : MvPolynomial.X i * ∏ j : J with ty j < e, MvPolynomial.X j =
      monomial d (1 : O) := by
    simp [d, MvPolynomial.X, ← monomial_sum_one]
  have h_not_le : ¬d ≤ ∑ j : J, Finsupp.single j 1 := fun h_le ↦ by
    simpa [d, h_lt, Finsupp.single_apply] using h_le i
  rw [mem_colon_singleton, smul_eq_mul, h_monomial, mem_nonDivisorIdeal]
  intro d' hd'
  rwa [mem_singleton.1 (support_monomial_subset hd')]

/-- Let the variables `X j` of polynomials over the commutative ring `O` be indexed by a finite
linear order `J`, and let `ty : J →o Fin t` be a monotone map that gives each variable a type.
Suppose that `d e` is `Γ e * ∏ j with ty j = e, X j` up to an error `ζ e` that
`∏ j with ty j < e, X j` multiplies into `nonDivisorIdeal O J`, the ideal spanned by the monomials
that do not divide `∏ X j`. Then `F * ∏ d e` has no monomial properly dividing `∏ X j`, and the
coefficient of `∏ X j` is the constant term of `F * ∏ Γ e`. -/
lemma coeff_mul_prod_of_mem_colon [Fintype J] [LinearOrder J] {t : ℕ} (ty : J →o Fin t)
    {d ζ Γ : Fin t → MvPolynomial J O}
    (hζ : ∀ e : Fin t, ζ e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j})
    (hdζ : ∀ e : Fin t, d e + ζ e = Γ e * ∏ j : J with ty j = e, MvPolynomial.X j)
    (F : MvPolynomial J O) {i : J →₀ ℕ} (hi : i ≤ ∑ j : J, Finsupp.single j 1) :
    (F * ∏ e : Fin t, d e).coeff i =
      if ∑ j : J, Finsupp.single j 1 = i then constantCoeff (F * ∏ e : Fin t, Γ e) else 0 := by
  set 𝔫 : Ideal (MvPolynomial J O) := nonDivisorIdeal O J
  let error : MvPolynomial J O :=
    ∑ e : Fin t, ζ e * (∏ k : Fin t with k < e, (d k + ζ k)) * ∏ k : Fin t with e < k, d k
  -- The factor `∏ k < e, (d k + ζ k)` is a multiple of `∏ j with ty j < e, X j`, which
  -- multiplies `ζ e` into `𝔫`.
  have h_dvd (e : Fin t) :
      ∏ j : J with ty j < e, MvPolynomial.X j ∣ ∏ k : Fin t with k < e, (d k + ζ k) := by
    simp [hdζ, prod_fiberwise_eq_prod_filter, prod_mul_distrib]
  have h_error : error ∈ 𝔫 := by
    refine sum_mem fun e _ ↦ 𝔫.mem_of_dvd ?_ (mem_colon_singleton.1 (hζ e))
    exact (mul_dvd_mul_left (ζ e) (h_dvd e)).mul_right _
  have h_prod : ∏ e : Fin t, d e = ∏ e : Fin t, (d e + ζ e) - error :=
    eq_sub_of_add_eq (prod_add_ordered univ d ζ).symm
  have h_zero : (F * error).coeff i = 0 :=
    notMem_support_iff.1 fun h ↦ mem_nonDivisorIdeal.1 (𝔫.mul_mem_left F h_error) i h hi
  have h_main : F * ∏ e : Fin t, (d e + ζ e) =
      (F * ∏ e : Fin t, Γ e) * monomial (∑ j : J, Finsupp.single j 1) 1 := by
    simp [hdζ, sum_fiberwise, MvPolynomial.X, ← mul_assoc, ← monomial_sum_one, prod_mul_distrib]
  rw [h_prod, mul_sub, MvPolynomial.coeff_sub, h_zero, sub_zero, h_main, coeff_mul_monomial']
  simp +contextual [hi.ge_iff_eq', ← constantCoeff_eq]

/-- Let `χ x` (`x : Y`) be representations of the group algebra `Λ[G]` by `σ × σ` matrices and `η₀`
the augmentation, and let every `g - 1` be, up to elements that every `χ x` kills, in the left ideal
spanned by the `y i`. Further let `S` be an algebra of families `Y → L[X j]`, where `L[X j]` is
`MvPolynomial J L`, and `𝒥` an `S`-module of such families, and let `b` lie in the left ideal
spanned by the `w` with `x ↦ tr (χ x (w g))` in `𝒥` for every `g`. If `η₀ m = 0`, then
`b + m ρ₀ = b' + m' ρ₀` with `b'` in that left ideal and `m'` in the left ideal spanned by the
`y i`. -/
lemma exists_mem_span_add_mul_eq_add_mul {S : Subalgebra O (Y → MvPolynomial J L)}
    (𝒥 : Submodule S (Y → MvPolynomial J L)) {Λ ι : Type} [CommRing Λ]
    [Algebra Λ (MvPolynomial J L)] (χ : Y → Λ[G] →ₐ[Λ] Matrix σ σ Λ) (η₀ : Λ[G] →ₐ[Λ] Λ)
    (hη₀ : ∀ g : G, η₀ (.single g 1) = 1) (y : ι → Λ[G])
    (hy : ∀ g : G, ∃ m ∈ span Λ[G] (Set.range y), ∀ x : Y, χ x (.single g 1) = χ x m + 1)
    (ρ₀ : Λ[G]) {b m : Λ[G]}
    (hb : b ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥})
    (hm : η₀ m = 0) :
    ∃ b' ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥},
      ∃ m' ∈ span Λ[G] (Set.range y), b + m * ρ₀ = b' + m' * ρ₀ := by
  -- Under every `χ x`, an element `l` is some `l'` in the span plus the scalar `η₀ l`.
  have h_aug (l : Λ[G]) : ∃ l' ∈ span Λ[G] (Set.range y),
      ∀ x : Y, χ x l = χ x l' + algebraMap Λ (Matrix σ σ Λ) (η₀ l) := by
    induction l using MonoidAlgebra.induction_on with
    | of g => simpa [hη₀] using hy g
    | add l₁ l₂ ih₁ ih₂ =>
      obtain ⟨l₁', hl₁', hl₁'_eq⟩ := ih₁
      obtain ⟨l₂', hl₂', hl₂'_eq⟩ := ih₂
      refine ⟨l₁' + l₂', add_mem hl₁' hl₂', fun x ↦ ?_⟩
      simp only [map_add, hl₁'_eq, hl₂'_eq]
      abel
    | smul c l ih =>
      obtain ⟨l', hl', hl'_eq⟩ := ih
      refine ⟨c • l', smul_of_tower_mem _ c hl', fun x ↦ ?_⟩
      simp only [hl'_eq, map_mul, Algebra.smul_def, mul_add, AlgHom.commutes,
        Algebra.algebraMap_self_apply]
  -- As `η₀ m = 0`, the difference `(m - m') ρ₀` is killed by every `χ x`.
  obtain ⟨m', hm', hm'_eq⟩ : ∃ m' ∈ span Λ[G] (Set.range y), ∀ x : Y, χ x m = χ x m' := by
    simpa [hm] using h_aug m
  have h_kill : (m - m') * ρ₀ ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥} :=
    subset_span fun g ↦ by simp [hm'_eq, ← Pi.zero_def]
  refine ⟨b + (m - m') * ρ₀, add_mem hb h_kill, m', hm', ?_⟩
  rw [sub_mul, add_assoc, sub_add_cancel]

/-- Rows with a determinant of bounded valuation under a representation `ρ` whose matrices span. Let
`O` be a discrete valuation ring and `u x` (`x : Y`) matrix representations of `G` over `O`. Let
`ψ₀` be a representation of `A` by matrices over `O` that is `ρ` on the group elements `ofGroup g`,
and let `v` send vectors over `O` to rows over `A`, with `ψ₀ (v m j) = m j • 1`. Let `N` be a module
of rows that holds, for the vectors `z g`, the cocycle rule, the equations `z (gen i) = eᵢ`, the
linear relations among the families `(u x g - 1)_x`, and, through `ψ₀`, the equations `z (τ k) = 0`
and `z γ = 0`. If the cocycles of `ρ` with values in `DivisibleQuot O = Frac(O) / O` that obey those
linear relations and vanish at the `τ k` and at `γ` have length at most `b₀`, then for some square
matrix `B₀` with rows in `N` the determinant of the block matrix `ψ₀(B₀)` has valuation at most
`b₀`. -/
lemma exists_block_rows (u : Y → G →* Matrix σ σ O) [DVR O] {r ι A K : Type} [Fintype r]
    [DecidableEq r] [Fintype ι] [DecidableEq ι] [Ring A] [Algebra O A]
    (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤) (ψ₀ : A →ₐ[O] Matrix r r O)
    (ofGroup : G →* A) (hψ₀ : ∀ g : G, ψ₀ (ofGroup g) = ρ g) (v : (ι → O) →ₗ[O] ι → A)
    (hψ₀v : ∀ (m : ι → O) (j : ι), ψ₀ (v m j) = m j • 1) (gen : ι → G) (z : G → ι → O)
    (N : Submodule A (ι → A)) (τ : K → G) (γ : G) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀)
    (h_cocycle : ∀ g h : G, v (z (g * h) - z g) - ofGroup g • v (z h) ∈ N)
    (h_gen : ∀ i : ι, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      v (linearCombination O z θ) ∈ N)
    (h_τ : ∀ k : K, ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z (τ k)) j))
    (h_γ : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z γ) j)) :
    ∃ B₀ : Matrix ι ι A,
      (∀ i : ι, B₀ i ∈ N) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map ψ₀)).det ≤ b₀ := by
  -- A vector `w` with entries in `Frac(O) / O` that `ψ₀ N` kills is `Ψ ∘ z` on the generators, for
  -- the form `Ψ` that `w` defines, and `Ψ ∘ z` is a cocycle in the module `V` of `hb₀`.
  let V : Submodule O (G → r → DivisibleQuot O) :=
    ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ
  have h_span_le : span O (Set.range ρ) ≤ LinearMap.range ψ₀.toLinearMap := by
    simp [span_le, ← hψ₀, Set.subset_def]
  have h_surj : Function.Surjective ψ₀ :=
    ψ₀.toLinearMap.range_eq_top.1 (eq_top_mono h_span_le hρ_span)
  have h_length : length O (V.map (LinearMap.funLeft O (r → DivisibleQuot O) gen)) ≤ b₀ :=
    (length_le_of_le_map _ V le_rfl).trans hb₀
  refine exists_rows_addVal_det_le_of_divisible ψ₀ h_surj N h_length fun w hw ↦ ?_
  let Ψ : (ι → O) →ₗ[O] r → DivisibleQuot O := Fintype.linearCombination O w
  have hΨ (m : ι → O) : ∑ j : ι, ψ₀ (v m j) • w j = Ψ m := by
    simp [Ψ, hψ₀v, Fintype.linearCombination]
  -- A row in `N` with the image of `v m` under `ψ₀` gives `Ψ m = 0`.
  have h_zero (m : ι → O) (h_row : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v m j)) : Ψ m = 0 := by
    obtain ⟨t, ht, ht_eq⟩ := h_row
    simpa [ht_eq, hΨ] using hw t ht
  have h_coc (g h : G) : Ψ (z (g * h)) = Ψ (z g) + ρ g • Ψ (z h) := by
    simpa [hΨ, hψ₀, mul_smul, ← smul_sum, sub_smul, sub_eq_iff_eq_add'] using hw _ (h_cocycle g h)
  have h_gen_eq (i : ι) : Ψ (z (gen i)) = w i := by
    simpa [hΨ, sub_smul, Pi.single_apply, sub_eq_iff_eq_add'] using hw _ (h_gen i)
  have h_rel_eq (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      linearCombination O (Ψ ∘ z) θ = 0 := by
    rw [← Finsupp.apply_linearCombination, ← hΨ]
    exact hw _ (h_rel θ hθ)
  have h_obey : Ψ ∘ z ∈ ribetCocyclesIn u ρ (DivisibleQuot O) :=
    ⟨mem_obeying_cocycleRelations.2 h_coc, h_rel_eq⟩
  have h_mem : Ψ ∘ z ∈ V :=
    (mem_ribetCocyclesVanishingOn u).2
      ⟨h_obey, Set.forall_mem_range.2 fun k ↦ h_zero _ (h_τ k), h_zero _ h_γ⟩
  exact mem_map.2 ⟨Ψ ∘ z, h_mem, funext h_gen_eq⟩

/-- The character step. Let `u x` (`x : Y`) be matrix representations of `G` over `O`. Let `Φ` send
vectors over `O` to rows, and let `N` hold the images under `Φ` of the cocycle rule of the vectors
`z g` for the character `ξ`, of the `z (δ w)`, of the linear relations among the families
`(u x g - 1)_x`, and of the multiples `(ξ g - 1) (c₁ z γ + z a)`. Then every `c` in
`formsMod Φ z N p`, that is, `c = Ψ ∘ z` for a linear form `Ψ` modulo `p` that vanishes on `Φ⁻¹ N`,
is a cocycle for `ξ` that obeys the linear relations and vanishes at the `δ w`; and if `c γ = 0`,
then every `ξ g - 1` kills `c a`. -/
lemma isCharacterCocycle_of_mem_formsMod [DVR O] {n ι R : Type} [CommRing R] [Algebra O R]
    (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) {p : O} (ξ : G →* O)
    (δ : W → G) (a γ : G) (c₁ : O) (h_cocycle : ∀ g h : G, Φ (z (g * h) - z g - ξ g • z h) ∈ N)
    (h_δ : ∀ w : W, Φ (z (δ w)) ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      Φ (linearCombination O z θ) ∈ N)
    (h_fix : ∀ g : G, Φ ((ξ g - 1) • (c₁ • z γ + z a)) ∈ N) :
    ∀ c ∈ formsMod Φ z N p, IsCharacterCocycle u ξ δ γ a c := by
  intro c hc
  obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hc
  have h_coc (g h : G) : Ψ (z (g * h)) = Ψ (z g) + rankOneRep ξ g • Ψ (z h) := by
    have h_smul : rankOneRep ξ g • Ψ (z h) = ξ g • Ψ (z h) := by simp
    rw [h_smul, ← sub_eq_iff_eq_add', ← sub_eq_zero, ← map_sub, ← map_smul, ← map_sub]
    exact hΨ (h_cocycle g h)
  have h_rel_eq (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      linearCombination O (Ψ ∘ z) θ = 0 := by
    rw [← Finsupp.apply_linearCombination]
    exact hΨ (h_rel θ hθ)
  have h_obey : Ψ ∘ z ∈ ribetCocycles u (rankOneRep ξ) p :=
    mem_ribetCocycles.2 ⟨h_coc, h_rel_eq⟩
  have h_kill (hγ : Ψ (z γ) = 0) (g : G) : (ξ g - 1) • Ψ (z a) = 0 := by
    have h_fix_eq : Ψ ((ξ g - 1) • (c₁ • z γ + z a)) = 0 := hΨ (h_fix g)
    rwa [map_smul, map_add, map_smul, hγ, smul_zero, zero_add] at h_fix_eq
  exact ⟨h_obey, fun w ↦ hΨ (h_δ w), h_kill⟩

/-- Let `η` be a character of `A` and `p ≠ 0`. Let `N` hold `p` times every row and, for each
generator `gen i`, the row `v (z (gen i)) - eᵢ`, where `gen` is the identity on `s`. Let `E` read
rows under `η` on the `S₀`-coordinates only, and take the linear forms `Ψ` modulo `p` that kill
every `m` with `E (v m)` in the image of `N` under `E`. Suppose that every function `Ψ ∘ z` that
vanishes on `s` is zero. Then for each `i : S₀` some row in `N` is, under `η`, the unit vector `i`
on the `S₀`-coordinates. -/
lemma exists_unit_row {O G : Type} [CommRing O] [DVR O] {Λ A W S₀ : Type} [CommRing Λ]
    [Algebra O Λ] [Ring A] [Algebra Λ A] [Algebra O A] [IsScalarTower O Λ A] [Fintype W]
    [DecidableEq W] [Fintype S₀] [DecidableEq S₀] [DecidableEq G] {s : Finset G} (η : A →ₐ[Λ] Λ)
    (N : Submodule A (W ⊕ S₀ ⊕ s → A)) (v : (W ⊕ S₀ ⊕ s → O) →ₗ[O] W ⊕ S₀ ⊕ s → A)
    (gen : W ⊕ S₀ ⊕ s → G) (z : G → W ⊕ S₀ ⊕ s → O) {p : O} (hp : p ≠ 0)
    (h_p : ∀ w : W ⊕ S₀ ⊕ s → A, p • w ∈ N)
    (h_gen : ∀ i : W ⊕ S₀ ⊕ s, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_gen_s : ∀ j : s, gen (inr (inr j)) = j)
    (E : (W ⊕ S₀ ⊕ s → A) →ₗ[Λ] S₀ → Λ)
    (hE : ∀ (w : W ⊕ S₀ ⊕ s → A) (j : S₀), E w j = η (w (inr (inl j))))
    (h_detect :
      IsDetectedBy (formsMod (E.restrictScalars O ∘ₗ v) z ((N.restrictScalars Λ).map E) p) s)
    (i : S₀) :
    ∃ w ∈ N, ∀ j : S₀, η (w (inr (inl j))) = if j = i then 1 else 0 := by
  -- By duality (`mem_of_forall_form_eq_zero`), the image of `v (z (gen i))` lies in that of `N`;
  -- modulo `N` this row is the unit row `eᵢ`.
  let K : Submodule Λ (S₀ → Λ) := (N.restrictScalars Λ).map E
  have hK {w : W ⊕ S₀ ⊕ s → A} (hw : w ∈ N) : E w ∈ K := mem_map_of_mem hw
  have hK_p (m : W ⊕ S₀ ⊕ s → O) : E (v (p • m)) ∈ K := hK (by simpa using h_p (v m))
  -- The unit row at `g ∈ s` has no `S₀`-coordinates.
  have hK_s (g : s) : E (v (z g)) ∈ K := by
    have h_unit : E (Pi.single (inr (inr g)) 1) = 0 := funext fun j ↦ by simp [hE]
    simpa [h_gen_s, h_unit] using hK (h_gen (inr (inr g)))
  have hK_i : E (v (z (gen (inr (inl i))))) ∈ K := by
    refine mem_of_forall_form_eq_zero (Φ := E.restrictScalars O ∘ₗ v) hp hK_p fun Ψ hΨ ↦ ?_
    have h_zero : Ψ ∘ z = 0 :=
      h_detect _ (mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩) fun g hg ↦ hΨ (hK_s ⟨g, hg⟩)
    exact congrFun h_zero (gen (inr (inl i)))
  have hK_unit : E (Pi.single (inr (inl i)) 1) ∈ K := by
    simpa using K.sub_mem hK_i (hK (h_gen (inr (inl i))))
  obtain ⟨w, hw, hw_eq⟩ : ∃ w ∈ N, E w = E (Pi.single (inr (inl i)) 1) := mem_map.1 hK_unit
  exact ⟨w, hw, fun j ↦ by simpa [hE, Pi.single_apply] using congrFun hw_eq j⟩

/-- Clearing the `S₀`-coordinates. Let the rows `ν i ∈ N` be, under the character `η`, the unit
vectors on the `S₀`-coordinates. Subtracting multiples of them turns a row `w ∈ N` into a row of `N`
that is zero under `η` on the `S₀`-coordinates; on the `S`-coordinates it is the result of
eliminating the `S₀`-coordinates of `w` by the `ν i`. -/
lemma exists_row_apply_eq_zero {Λ A W S₀ S : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype S₀] [DecidableEq S₀] [Fintype S] [DecidableEq S] (η : A →ₐ[Λ] Λ)
    {N : Submodule A (W ⊕ S₀ ⊕ S → A)} {ν : S₀ → W ⊕ S₀ ⊕ S → A} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, η (ν i (inr (inl j))) = if j = i then 1 else 0)
    {w : W ⊕ S₀ ⊕ S → A} (hw : w ∈ N) :
    ∃ w' ∈ N,
      (∀ i : S₀, η (w' (inr (inl i))) = 0) ∧
      (fun j : S ↦ η (w' (inr (inr j)))) =
        vecMulLinear
          (fromRows (-of fun (i : S₀) (j : S) ↦ η (ν i (inr (inr j)))) (1 : Matrix S S Λ))
          fun l : S₀ ⊕ S ↦ η (w (inr l)) := by
  refine ⟨w - ∑ i : S₀, w (inr (inl i)) • ν i,
    sub_mem hw (sum_mem fun i _ ↦ N.smul_mem _ (hν i)), fun i ↦ ?_, funext fun j ↦ ?_⟩
  · simp [hν_eq]
  · simp [vecMul_eq_sum, Matrix.one_apply, sub_eq_neg_add]

end SmallLemmas

end New.Selmer

end RibetFirstOrder

end GrhPort6

-- Lib.GaloisRep.BaseChange.CongruenceLevelMatching
section GrhPort7

/-!
# Matching unit pairs at congruence levels and at unramified places of a step

This file concerns base change along a step `E' / E` (`New.IsStep`): an extension of prime degree
with a character `μ` of the finite ideles of `E`. It constructs levels at which the unit functions
match in the sense of `New.IsMatchingPair`.

## Main definitions and results

* `New.cocyclesSplit_and_isMatchingPair_of_congruence`: at a principal congruence level over a
  profinite ring with tame action, the cocycles split and the indicator functions of the level form
  a matching pair.
* `New.IsStepUnramifiedAt`: `w` is unramified in `E'`, and `μ ∘ Nm` kills the local units above `w`.
* `New.exists_isTameAtLevel_intAdeleMap`: `σ ≠ 1` is tame (`New.IsTameAtLevel`) on the integral
  adeles of `E'` at every `σ`-fixed level that vanishes at the totally ramified places dividing a
  fixed integer `C`.
* `New.exists_isBaseChangeLevel`: below any open subgroup `H` over `E` there are local levels over
  `E'` whose groups above any set of places are `σ`-stable, have split cocycles, and carry matching
  indicator functions.

Notions from other files:
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `τ` with `τ ^ p = 1` and a level `m`
  under which descent works.
* `New.CocyclesSplit`: every `s` in `K` of twisted norm `1` under `τ` is a coboundary `t * (τ t)⁻¹`
  on the support of `u`, for some `t ∈ K` that is `1` off it.
* `New.IsMatchingPair`: a function `f` and a twisted function `φ` match, one characteristic
  polynomial at a time, through a polynomial root (`New.IsNormRoot`).
* `New.localLevel`: the elements of `New.Gf E n` whose component at each place of a set `S` lies in
  a given local group, by default `GL_n` of the local integers, with no condition outside `S`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## Matching pairs at a congruence level over a profinite ring

The main lemma, `New.cocyclesSplit_and_isMatchingPair_of_congruence`, is the local input to the
comparison of trace formulas in base change at places with a principal congruence level.
-/

section UnitPairs

open Matrix Polynomial New U Set

/-- If `ι Y = v • (g - 1)` with `ι` injective, `ι` carries `τ` to `σ`, and `σ` fixes `v` and the
characteristic polynomial of `g`, then `τ` fixes the characteristic polynomial of `Y`. -/
lemma New.charpoly_map_eq_self_of_smul_sub_one {O R n : Type} [CommRing O] [CommRing R] [Fintype n]
    [DecidableEq n] {ι : O →+* R} (h_inj : (⇑ι).Injective) {τ : O →+* O} {σ : R →+* R}
    (hιτ : ∀ x : O, ι (τ x) = σ (ι x)) {v : R} (hσv : σ v = v) {Y : Matrix n n O} {g : Matrix n n R}
    (hY : Y.map ι = v • (g - 1)) (hg : g.charpoly.map σ = g.charpoly) :
    Y.charpoly.map τ = Y.charpoly := by
  -- Compare coefficients after applying the injective `ι`: `ι` carries `charpoly Y` to the
  -- characteristic polynomial of `v • (g - 1)`, whose coefficients are powers of `v` times those
  -- of `charpoly (g - 1) = (charpoly g).comp (X + 1)`, and `σ` fixes all of these.
  have h_shift : (g - 1).charpoly = g.charpoly.comp (X + 1) := by
    simpa using g.charpoly_sub_scalar 1
  refine Polynomial.ext fun i ↦ h_inj ?_
  rw [coeff_map, hιτ]
  simp [← coeff_map, ← charpoly_map, hY, hσv, hg, h_shift, charpoly_smul_coeff,
    Polynomial.map_add, map_comp]

/-- Let `O` be integrally closed in `R`, and let `-C` be a matrix over `R` killed by a monic
polynomial over `O`. If `M ∣ m` in `O`, then `det (1 + m • C)` is the image of an element of `O`
that is `1` modulo `M`. -/
lemma New.exists_det_one_add_smul_eq {O R k : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Fintype k] [DecidableEq k] (h_closed : IsIntegrallyClosedIn O R) {C : Matrix k k R} {F : O[X]}
    (hF : F.Monic) (hC : aeval (-C) (F.map (algebraMap O R)) = 0) {m M : O} (hM : M ∣ m) :
    ∃ w : O, (1 + m • C).det = 1 + algebraMap O R (M * w) := by
  -- The characteristic polynomial of `-C` divides a power of `F`, so its coefficients are integral
  -- and come from `O`. Its reverse takes the value `det (1 + m • C)` at `m` and `1` at `0`.
  have h_dvd : (-C).charpoly ∣ (F ^ Fintype.card k).map (algebraMap O R) := by
    simpa [hC] using charpoly_dvd_charpoly_aeval_comp (Y := -C) (F.map (algebraMap O R))
  have h_int : (-C).charpoly.reverse ∈ lifts (algebraMap O R) := by
    refine (reverse _).lifts_iff_coeff_lifts.mpr fun i ↦ h_closed.isIntegral_iff.mp ?_
    simpa [reverse] using isIntegral_coeff_of_dvd _ _ (hF.pow _) (charpoly_monic _) h_dvd _
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp h_int
  obtain ⟨w, hw⟩ : M ∣ Q.eval m - Q.eval 0 := hM.trans (by simpa using Q.sub_dvd_eval_sub m 0)
  use w
  rw [← hw]
  simp [← eval_map_apply, hQ, eval_det, ← smul_eq_mul_diagonal, reverse_charpoly, charpolyRev]

/-- Let `ι Y = v • (g - 1)`. For a polynomial `r` over `O`, the characteristic polynomial of `r Y`
at `r (v • (B - 1))` is a multiple of the characteristic polynomial of `g` at `B`. -/
lemma New.aeval_charpoly_dvd_of_smul_sub_one {O R n k : Type} [CommRing O] [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {ι : O →+* R} {v : R} {Y : Matrix n n O}
    {g : Matrix n n R} (hY : Y.map ι = v • (g - 1)) (B : Matrix k k R) (r : O[X]) :
    aeval B g.charpoly ∣ aeval (aeval (v • (B - 1)) (r.map ι)) ((aeval Y r).charpoly.map ι) := by
  -- `charpoly g` divides `(charpoly s(g)).comp s`; evaluate at `B` and read `s(g)` as `ι (r(Y))`.
  let s : R[X] := (r.map ι).comp (v • (X - 1))
  have h_dvd : g.charpoly ∣ (aeval g s).charpoly.comp s := charpoly_dvd_charpoly_aeval_comp s
  simpa [s, ← hY, ← map_aeval_matrix, charpoly_map, aeval_comp] using aeval_dvd B h_dvd

/-- For a unitary `γ`, a hermitian `v` and `a` with `a * v * v = v`, the matrix `B = v • (γ - 1)`
satisfies `star B * (1 + a • B) = -B`. -/
lemma New.star_smul_sub_one_mul_one_add_smul_eq_neg {R n : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {a v : R} (hav : a * v * v = v) (hv_star : star v = v)
    (γ : U (1 : Matrix n n R)) :
    star (v • (γ.val.val - 1)) * (1 + a • v • (γ.val.val - 1)) = -(v • (γ.val.val - 1)) := by
  -- Expand with `γᴴ = γ⁻¹`; `match_scalars` leaves one scalar identity for each of the
  -- coefficients, which follow from `a * v * v = v` and `star v = v`.
  simp [← inv_val_eq_conjTranspose, smul_smul, mul_add, mul_sub, sub_mul, star]
  match_scalars <;> grind

/-- The two support conditions of `New.IsMatchingPair` for the indicator functions of a subgroup
`L` of `G`. Let `Nm : G → G` map `L` into itself, and let `γ ∈ L` imply `a ∈ L`. Then the
indicator of `L` takes the same value at `j x` and at `a` whenever `j x = γ = Nm a`, and
`a⁻¹ * δ ∈ L` whenever `Nm δ = γ` and `δ` lies in the support of the indicator of `L`. -/
lemma indicator_comp_eq_and_inv_mul_mem_of_mem_imp_mem {G A : Type*} [Group G] {L : Subgroup G}
    {Nm : G → G} (j : A → G) (h_norm_mem : ∀ {δ : G}, δ ∈ L → Nm δ ∈ L) {γ a : G}
    (ha_mem : γ ∈ L → a ∈ L) :
    (∀ x : A, j x = γ → Nm a = γ → (indicator L 1 ∘ j) x = indicator L (1 : G → ℂ) a) ∧
    ∀ δ : G, Nm δ = γ → indicator L (1 : G → ℂ) δ ≠ 0 → a⁻¹ * δ ∈ L := by
  classical
  constructor
  · rintro x hjx rfl
    have h_iff : Nm a ∈ L ↔ a ∈ L := ⟨ha_mem, h_norm_mem⟩
    simp [hjx, Set.indicator_apply, h_iff]
  · rintro δ rfl hδ_supp
    have hδ_mem : δ ∈ L := by simpa using hδ_supp
    exact mul_mem (inv_mem (ha_mem (h_norm_mem hδ_mem))) hδ_mem

/-- Roots for one matrix in `New.cocyclesSplit_and_isMatchingPair_of_congruence`
(`ι = algebraMap O R`). Let `O` be profinite and integrally closed in `R`. Let `τ` commute with
`star`, be tame at levels `0` and `m = star m`, fix a `c` with `c - star c` a unit, and satisfy
`ι ∘ τ = σ ∘ ι`. Let `v` be `star`- and `σ`-fixed with `ι m * v = ι u` and `ι u * v = v`. If
`ι Y = v • (g - 1)`, `1 + m • Y` is a unit and `σ` fixes the characteristic polynomial of `g`, then
there are polynomials `z`, `z'` over `O` with the following property at `B' = v • (B - 1)`, for each
root `B` of that polynomial: `1 + m z'` inverts `1 + m z`, and the twisted norm
`T = (1 + m z) ⋯ τ^{p-1}(1 + m z)` has `(1 + m • B') * star T = T` if
`star B' * (1 + m • B') = -B'`. -/
lemma New.exists_twisted_root_of_smul_sub_one {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c u : O} (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R}
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hv_star : star v = v) (hσv : σ v = v) {Y : Matrix n n O} {g : U (1 : Matrix n n R)}
    (hY : Matrix.map Y (algebraMap O R) = v • (g.val.val - 1)) (hY_unit : IsUnit (1 + m • Y))
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z z' : O[X], ∀ {k : Type} [Fintype k] [DecidableEq k] {B : Matrix k k R},
      aeval B g.val.val.charpoly = 0 →
      let B' := v • (B - 1)
      let T := aeval B' (twistedNorm (.map τ) p (1 + m • z))
      aeval B' ((1 + m • z') * (1 + m • z)) = 1 ∧
      (star B' * (1 + m • B') = -B' → (1 + m • B') * star T = T) := by
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  have h_inj : (⇑ι).Injective := h_closed.algebraMap_injective
  -- The hypotheses of `exists_isTwistedRoot_of_charpoly_eq` for `Y` can be checked after applying
  -- `ι`.
  have h_rel : Yᴴ * (1 + m • Y) ^ 1 = (-1) ^ 1 * Y := by
    apply map_injective h_inj
    simp [hY, hmv, huv, hv_star, conjTranspose_map _ hι, Matrix.map_neg,
      ← inv_val_eq_conjTranspose, ← mul_assoc, smul_sub, mul_add, Matrix.map_add, map_smul',
      mul_sub, sub_mul, smul_smul]
  obtain ⟨y, z, z', h_roots⟩ := exists_isTwistedRoot_of_charpoly_eq hO hτ_tame hc h_unit hτ hm_star
    hm_tame.left rfl
    (charpoly_map_eq_self_of_smul_sub_one h_inj hιτ hσv hY hP) le_rfl h_rel hY_unit
  refine ⟨z, z', fun {k} _ _ B hB ↦ ?_⟩
  -- `B' = v • (B - 1)` is a root of the characteristic polynomial of `Y`.
  have h_root : aeval (v • (B - 1)) Y.charpoly = 0 := by
    simpa [ι, hB] using aeval_charpoly_dvd_of_smul_sub_one hY B X
  obtain ⟨-, h_inv, h_norm, h_split⟩ := h_roots (B := v • (B - 1)) h_root
  refine ⟨h_inv hm_tame, fun h_rel_B ↦ ?_⟩
  -- The exponents in `exists_isTwistedRoot_of_charpoly_eq` are `0` and `1` here.
  simpa only [h_norm hm_tame, tsub_self, pow_zero, one_mul, pow_one] using
    h_split (by simpa only [pow_one, neg_one_mul] using h_rel_B)

/-- Determinants for one matrix in `New.exists_isNormRoot_and_mem_of_mem`, where `ι` is
`algebraMap O R` and `m = u * M`. Let `O` be integrally closed in `R`, let `ι Y = v • (g - 1)`, let
`B` be a root of the characteristic polynomial of `g`, and let `(1 + m z') (1 + m z)` be `1` at
`B' = v • (B - 1)`. Then `det ((1 + m z) (B'))` is `1 + ι (M * w)` for some `w` over `O`, with
inverse `1 + ι (M * w')` for some `w'` over `O`. -/
lemma New.exists_det_one_add_smul_aeval_eq_of_smul_sub_one {O R n k : Type} [CommRing O]
    [CommRing R] [Algebra O R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (h_closed : IsIntegrallyClosedIn O R) {u M m : O} (hm_eq : u * M = m) {v : R}
    {Y : Matrix n n O} {g : Matrix n n R} (hY : Matrix.map Y (algebraMap O R) = v • (g - 1))
    {B : Matrix k k R} (hB : aeval B g.charpoly = 0) {z z' : O[X]}
    (h_prod : aeval (v • (B - 1)) ((1 + m • z') * (1 + m • z)) = 1) :
    ∃ w w' : O, (1 + algebraMap O R (M * w)) * (1 + algebraMap O R (M * w')) = 1 ∧
      (1 + m • aeval (v • (B - 1)) z).det = 1 + algebraMap O R (M * w) := by
  -- For a polynomial `r` over `O`, the matrix `-r (v • (B - 1))` is killed by the characteristic
  -- polynomial of `-r Y`, since `B` is a root of the characteristic polynomial of `g`.
  set ι : O →+* R := algebraMap O R
  have h_det (r : O[X]) : ∃ w : O, (1 + m • aeval (v • (B - 1)) r).det = 1 + ι (M * w) := by
    have h_killed : aeval (-aeval (v • (B - 1)) r) ((aeval Y (-r)).charpoly.map ι) = 0 := by
      simpa [ι, hB] using aeval_charpoly_dvd_of_smul_sub_one hY B (-r)
    exact exists_det_one_add_smul_eq h_closed (charpoly_monic _) h_killed (Dvd.intro_left u hm_eq)
  obtain ⟨w, hw⟩ := h_det z
  obtain ⟨w', hw'⟩ := h_det z'
  -- Take determinants in `(1 + m z') (1 + m z) = 1` at `v • (B - 1)`.
  have h_prod_eval : (1 + m • aeval (v • (B - 1)) z') * (1 + m • aeval (v • (B - 1)) z) = 1 := by
    simpa only [map_mul, map_add, map_one, map_smul] using h_prod
  have h_inv : (1 + ι (M * w')) * (1 + ι (M * w)) = 1 := by
    rw [← hw, ← hw', ← Matrix.det_mul, h_prod_eval, Matrix.det_one]
  exact ⟨w, w', mul_eq_one_symm h_inv, hw⟩

/-- The root for one characteristic polynomial in
`New.cocyclesSplit_and_isMatchingPair_of_congruence`, in its setting, with `u` and `v` `star`-fixed,
`σ v = v` and `u * m = m`. Suppose `Y s` over `O` has `ι (Y s) = v • (s - 1)` for each `s ∈ L`, and
one `g ∈ L` has `1 + m • Y g` a unit and a `σ`-fixed characteristic polynomial `P`. Then some root
`z` for `P` (`New.IsNormRoot`; among its conditions, its value at each matrix root `B` of `P` has
determinant in `D`) has `γ ∈ L → a ∈ L` for unitary `γ` of characteristic polynomial `P` and
`a * (u • z)(γ)ᴴ = (u • z)(γ)`. -/
lemma New.exists_isNormRoot_and_mem_of_mem {O R n : Type} [CommRing O] [CommRing R] [Algebra O R]
    [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R} {M : O}
    {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} (hm_eq : u * M = m)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D)
    (hu_star : star (algebraMap O R u) = algebraMap O R u) (hv_star : star v = v)
    (hum : algebraMap O R u * algebraMap O R m = algebraMap O R m) (hσv : σ v = v)
    (Y : ∀ s : U (1 : Matrix n n R), s ∈ L → Matrix n n O)
    (hY : ∀ (s : U (1 : Matrix n n R)) (hs : s ∈ L),
      Matrix.map (Y s hs) (algebraMap O R) = v • (s.val.val - 1))
    {g : U (1 : Matrix n n R)} (hg : g ∈ L) (hg_unit : IsUnit (1 + m • Y g hg))
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z : Polynomial R, IsNormRoot n σ p (algebraMap O R u) D g.val.val.charpoly z ∧
      ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = g.val.val.charpoly →
        IsRootQuotient γ (algebraMap O R u • z) a.val → γ ∈ L → a ∈ L := by
  classical
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  -- `q r` is `r` read in the coordinate `v • (X - 1)`
  let q : O[X] →+* R[X] := (compRingHom (v • (X - 1))).comp (mapRingHom ι)
  obtain ⟨z, z', h_at⟩ := exists_twisted_root_of_smul_sub_one hO hτ_tame hc h_unit hm_star hm_tame
    hτ h_closed hιτ hmv huv hv_star hσv (hY g hg) hg_unit hP
  have h_self (γ : U (1 : Matrix n n R)) (hγ : γ.val.val.charpoly = g.val.val.charpoly) :
      aeval γ.val.val g.val.val.charpoly = 0 := by rw [← hγ, aeval_self_charpoly]
  -- The root is `q (1 + m z)`: first the conditions of `IsNormRoot`, then `a ∈ L`.
  refine ⟨q (1 + m • z), ⟨?_, fun γ hγ ↦ ⟨fun _ B hB ↦ ?_, ?_⟩⟩, fun γ a hγ ha ↦ ?_⟩
  · simp [q, hum, Polynomial.map_add, smul_smul, sub_mul]
  · -- The determinant of the root at `B` is a unit `1 + ι (M * w)` of the kind that `D` contains.
    obtain ⟨w, w', h_inv, h_det⟩ : ∃ w w' : O, (1 + ι (M * w)) * (1 + ι (M * w')) = 1 ∧
        (1 + m • aeval (v • (B - 1)) z).det = 1 + ι (M * w) :=
      exists_det_one_add_smul_aeval_eq_of_smul_sub_one h_closed hm_eq (hY g hg) hB (h_at hB).left
    have h_q_eval : aeval B (q (1 + m • z)) = 1 + m • aeval (v • (B - 1)) z := by
      simp [q, ι, AlgHom.map_smul_of_tower, aeval_comp, aeval_map_algebraMap]
    have h_det_eq : (aeval B (q (1 + m • z))).det = 1 + ι (M * w) := by rw [h_q_eval, h_det]
    exact ⟨_, hD _ _ h_inv, h_det_eq.symm⟩
  · -- `B' = v • (γ - 1)` satisfies `star B' * (1 + m • B') = -B'`.
    have hB :
        star (v • (γ.val.val - 1)) * (1 + m • v • (γ.val.val - 1)) = -(v • (γ.val.val - 1)) := by
      simpa only [algebraMap_smul, ι] using
        star_smul_sub_one_mul_one_add_smul_eq_neg (a := ι m) (by rw [hmv, huv]) hv_star γ
    -- `q` commutes with taking norms, as `σ` fixes `v`
    have hq (r : O[X]) : q (r.map τ) = (q r).map σ := by
      simp [q, hσv, Polynomial.map_map, show ι.comp τ = σ.comp ι from RingHom.ext hιτ, map_comp]
    have hT : aeval γ.val.val (twistedNorm (.map σ) p (q (1 + m • z))) =
        aeval (v • (γ.val.val - 1)) (twistedNorm (.map τ) p (1 + m • z)) := by
      simpa [q, ι, aeval_comp] using
        congrArg (aeval γ.val.val) (map_twistedNorm q.toMonoidHom hq p (1 + m • z)).symm
    rw [IsRootQuotient, hT, ← hmv, mul_smul, algebraMap_smul]
    exact (h_at (h_self γ hγ)).2 hB
  -- If `γ ∈ L`, multiply `a * Zᴴ = Z` on the `u`-part, `Z = (1 + m z) (Y γ)`, by the adjoint of the
  -- inverse `1 + m z'`; this shows that `v • (a - 1)` comes from `O`.
  intro hγ_mem
  have h_inv : aeval (v • (γ.val.val - 1)) ((1 + m • z') * (1 + m • z)) = 1 :=
    (h_at (h_self γ hγ)).1
  have h_va_eq : v • a.val.val = v • (aeval (v • (γ.val.val - 1)) (1 + m • z) *
      (aeval (v • (γ.val.val - 1)) (1 + m • z'))ᴴ) := by
    let W : Matrix n n R := (aeval γ.val.val (q (1 + m • z')))ᴴ
    have h_mul : v • (a.val.val * (aeval γ.val.val (ι u • q (1 + m • z)))ᴴ) * W =
        v • aeval γ.val.val (ι u • q (1 + m • z)) * W := congrArg (fun x ↦ v • x * W) ha
    simpa [W, h_inv, huv, hu_star, ι, -algebraMap_smul, mul_comm v, ← map_mul, q, mul_assoc,
      -map_add, -Polynomial.map_add, ← conjTranspose_mul, aeval_comp, smul_smul] using h_mul
  refine (hL a).mpr ⟨u • (z.aeval (Y γ hγ_mem) + (1 + m • z).aeval (Y γ hγ_mem) *
    (z'.aeval (Y γ hγ_mem))ᴴ), ?_⟩
  simp [hm_star, conjTranspose_map _ hι, map_aeval_matrix, ι, smul_sub, ← hmv, hY, add_assoc,
    mul_smul, smul_comm v, h_va_eq, Matrix.map_add, map_smul', mul_add]

/-- Let `O` be profinite and integrally closed in `R`. Let `τ`, with `τ ^ p = 1`, be tame on `O` at
the levels `0` and `m = u * M` (`star m = m`), commute with `star`, and fix some `c` with
`c - star c` a unit. `ι = algebraMap O R` carries `τ` to a `σ` that commutes with `star`;
`mapEnd hσ` applies `σ` to each entry of a unitary matrix. Let `L` be the `σ`-stable group of
unitary `g` over `R` with `v • (g - 1)` over `O`, where `m * v = u` and `u * v = v`. Then (a) the
cocycles in `L` split on the support of `u`, and (b) for any map `j : A → U 1`, the indicator of `L`
and its pull-back along `j` form a matching pair (`New.IsMatchingPair`) for every `D` that holds the
units `1 + ι (M * y)`. -/
lemma New.cocyclesSplit_and_isMatchingPair_of_congruence {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] (h_starModule : StarModule O R)
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} (hσ : ∀ (x : R), σ (star x) = star (σ x))
    {v : R} {M : O} {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} {A : Type*}
    {j : A → U (1 : Matrix n n R)} (hm_eq : u * M = m)
    (hL_tw : ∀ k ∈ L, mapEnd (n := n) (σ := σ) hσ k ∈ L)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D) :
    -- (a)
    CocyclesSplit p (algebraMap O R u) L (mapEnd hσ) ∧
    -- (b)
    IsMatchingPair (A := A) hσ p (algebraMap O R u) D j L (indicator L 1 ∘ j) (indicator L 1) := by
  classical
  -- An element `s ∈ L` has `v • (s - 1) = ι Y` with `Y` over `O`, and `1 + m • Y` is a unitary
  -- matrix over `O` that lifts the `u`-part `cutAt s` of `s`. Both claims are transported from `O`:
  -- the first is Hilbert 90 at level `m`, the second uses the root that
  -- `New.exists_isNormRoot_and_mem_of_mem` gives.
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  have h_inj : (⇑ι).Injective := h_closed.algebraMap_injective
  -- `ι u` is an idempotent with `ι u * ι m = ι m`. The relations with `ι m` determine `ι u` and
  -- `v`, so `star` and `σ`, which fix `ι m`, fix them too.
  have hu : ι u * ι u = ι u := by linear_combination (1 - ι u) * hmv + ι m * huv
  have hum : ι u * ι m = ι m := by rw [← hm_eq, map_mul, ← mul_assoc, hu]
  have h_unique {a b : R} (hmb : ι m * b = a) (hab : a * b = b) (ham : a * ι m = ι m) :
      a = ι u ∧ b = v := by
    have ha : a = ι u := by linear_combination (ι u - 1) * hmb - b * hum + (1 - a) * hmv + v * ham
    exact ⟨ha, by linear_combination (b + v) * ha - hab - b * hmv + v * hmb + huv⟩
  have h_fixed (φ : R →+* R) (hφ : φ (ι m) = ι m) : φ (ι u) = ι u ∧ φ v = v := by
    apply h_unique
    · rw [← hmv, map_mul φ, hφ]
    · rw [← map_mul φ, huv]
    · rw [← hφ, ← map_mul φ, hum]
  obtain ⟨hu_star, hv_star⟩ : star (ι u) = ι u ∧ star v = v :=
    h_fixed (starRingEnd R) (by rw [starRingEnd_apply, ← hι, hm_star])
  obtain ⟨hσu, hσv⟩ := h_fixed σ (by rw [← hιτ, hm_tame.apply_eq_self])
  let e : U (1 : Matrix n n O) →* U (1 : Matrix n n R) := map ι hι (one_map_ringHom ι)
  choose Y hY using fun s ↦ (hL s).mp
  have h_lift (s : U (1 : Matrix n n R)) (hs : s ∈ L) :
      ∃ S : U (1 : Matrix n n O), S.val.val = 1 + m • Y s hs ∧ e S = cutAt hu hu_star s := by
    refine mem_range_map hι h_inj isUnit_one _ ?_
    simp [hY, hmv, Matrix.map_add, map_smul', smul_smul, cutAt, cutGL]
    module
  choose S hS hS_cut using h_lift
  have h_norm_mem {δ : U (1 : Matrix n n R)} : δ ∈ L → twistedNorm (mapEnd hσ) p δ ∈ L :=
    twistedNorm_mem (mapEnd hσ) p hL_tw
  refine ⟨fun s hs hN ↦ ?_, ?_, ?_⟩
  · -- the lift of `s` has norm `1` too, so it is a coboundary of some `t ≡ 1` mod `m`
    -- `e` and `cutAt` commute with the twists, so `e` carries the norm of `S s` to that of `s`.
    have h_e_comm (δ : U (1 : Matrix n n O)) : e (mapEnd hτ δ) = mapEnd hσ (e δ) := by
      simp [Units.ext_iff, e, U.map, hιτ, Function.comp_def]
    have h_cut_comm (δ : U (1 : Matrix n n R)) :
        cutAt hu hu_star (mapEnd hσ δ) = mapEnd hσ (cutAt hu hu_star δ) := by
      simp [Units.ext_iff, U.map, hσu, cutAt, cutGL, Matrix.map_add, map_smul']
    have h_norm : e (twistedNorm (mapEnd hτ) p (S s hs)) = e 1 := by
      rw [map_twistedNorm (σ := mapEnd hσ) e h_e_comm, hS_cut,
        ← map_twistedNorm (cutAt hu hu_star) h_cut_comm, hN, map_one, map_one]
    obtain ⟨t, W, ht : S s hs * mapEnd hτ t = t, hW : t.val.val = 1 + m • W⟩ :=
      unitary_hilbert90_at_level hO hτ_tame hc h_unit hτ (S s hs) hm_star hm_tame (hS s hs)
        (map_injective h_inj (congrArg (fun x : U (1 : Matrix n n R) ↦ x.val.val) h_norm))
    have h_et_mem : e t ∈ L := (hL (e t)).mpr ⟨u • W, by
      simp [e, U.map, hW, hmv, mul_comm v, map_smul', Matrix.map_add, smul_smul]⟩
    have h_et_off : (1 - ι u) • (e t).val.val = (1 - ι u) • 1 := by
      simp [e, U.map, hW, hum, Matrix.map_add, map_smul', smul_smul, sub_mul]
    refine ⟨e t, h_et_mem, h_et_off, ?_⟩
    -- On the `u`-part, `t⁻¹ * s * τ t = 1` is `e` applied to `t⁻¹ * S * τ t = 1`.
    have h_cob :
        ι u • (e (t⁻¹ * (S s hs * mapEnd hτ t))).val.val = ι u • (e (t⁻¹ * t)).val.val := by rw [ht]
    simpa [e, U.map, hS, hY, hmv, hu, hιτ, add_mul, mul_assoc, smul_sub, Function.comp_def,
      Matrix.map_add, map_smul', smul_smul, sub_mul, mul_add, mul_sub] using h_cob
  · -- the indicator of `L` is invariant under twisted conjugation by `L`
    simp +contextual [mul_mem_cancel_left, mul_mem_cancel_right, hL_tw, indicator]
  -- The polynomial is that of some `g`, which lies in `L` by the supports.
  rintro _ ⟨g, hg_supp, rfl⟩ hP
  have hg : g ∈ L := by
    rcases hg_supp with ⟨x, hx_supp, rfl⟩ | ⟨δ, hδ_supp, rfl⟩
    · simpa using hx_supp
    · exact h_norm_mem (by simpa using hδ_supp)
  obtain ⟨z, hz_root, hz_mem⟩ := exists_isNormRoot_and_mem_of_mem u hO hτ_tame hc h_unit hm_star
    hm_tame hτ h_closed hm_eq hιτ hmv huv hL hD hu_star hv_star hum hσv Y hY hg
    ⟨(S g hg).val, hS g hg⟩ hP
  exact ⟨z, hz_root, fun γ a hγ ha ↦
    indicator_comp_eq_and_inv_mul_mem_of_mem_imp_mem j h_norm_mem (hz_mem γ a hγ ha)⟩

end UnitPairs

/-!
## Unramified places of a step and levels with matching unit pairs

`New.placesAbove E' S` is the set of places above `S` and its conjugates, `New.idem A` the adele
that is `1` at the places of `A` and `0` elsewhere, `New.kerCompNorm E' μ` the kernel of `μ ∘ Nm`,
`New.baseChangeGf` the inclusion of the unitary groups, `New.galoisGf σ` the Galois action, and
`New.IsMatchingPairAbove` the matching condition `New.IsMatchingPair` above `S`.
-/

section BaseChangeLevel

open NumberField Matrix Set Valued Module Ideal Subtype

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']

section

variable [NumberField E'] (μ : (𝔸f E)ˣ →* ℂˣ)

/-- The place `u` of `E'` is unramified for the step `E' / E` and the character `μ`: its inertia
group is not all of `Gal(E'/E)`, and `μ` kills the norms of the local units at `u`. -/
structure IsStepUnramifiedPlace (u : FinPlace E') : Prop where
  /-- The inertia group of `u` is not all of `Gal(E'/E)`. -/
  exists_notMem_inertia : ∃ τ : Gal(E'/E), τ ∉ u.asIdeal.inertia Gal(E'/E)
  /-- `μ` is trivial on the norms of the local units at `u`. -/
  apply_localNorm_eq_one (x : (LocField u)ˣ) (hx : v x.val = 1) :
    μ (locIdele (u.below E) (localNorm E u x)) = 1

variable (E') in
/-- The place `w` of `E` is unramified for the step `E' / E` and the character `μ`: so is every
place of `E'` above it. -/
def IsStepUnramifiedAt (w : FinPlace E) : Prop :=
  ∀ u : FinPlace E', u.below E = w → IsStepUnramifiedPlace μ u

end

variable [CMType E'] [Fintype n] [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ)

/-- The subgroup `L` of the finite adelic unitary group over `E'` is a level at which the
indicator functions match above the set `S` of places of `E` and its conjugates: `L` is open and
stable under `σ`, its cocycles split above `S`, and the indicator function of `L` matches its
pull-back to `E`. -/
structure IsMatchingLevel (S : Set (FinPlace E)) (L : Subgroup (Gf E' n)) : Prop where
  /-- `L` is open. -/
  isOpen : L.IsOpen
  /-- `L` is stable under `σ`. -/
  galoisGf_mem_iff (k : Gf E' n) : galoisGf σ k ∈ L ↔ k ∈ L
  /-- The cocycles in `L` are coboundaries above `S`. -/
  cocyclesSplit : CocyclesSplit (finrank E E') (idem (placesAbove E' S)) L (galoisGf σ)
  /-- The indicator function of `L` and its pull-back to `E` form a matching pair above `S`. -/
  isMatchingPairAbove_indicator :
    IsMatchingPairAbove σ μ S L (indicator L 1 ∘ baseChangeGf (E' := E')) (indicator L 1)

/-- The local levels `K u` over `E'` form a base change level below the subgroup `H` of the finite
adelic unitary group over `E`. -/
structure IsBaseChangeLevel (H : Subgroup (Gf E n))
    (K : (u : FinPlace E') → Subgroup (GL n (LocField u))) : Prop where
  /-- Each `K u` lies in `GL_n(O_u)`. -/
  le_localIntGL (u : FinPlace E') : K u ≤ localIntGL n u
  /-- The group cut out by `K` above any set `S` and its conjugates is a matching level. -/
  isMatchingLevel (S : Set (FinPlace E)) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) K)
  /-- The elements over `E` that lie in `K u` at every `u` lie in `H`. -/
  comap_le : (localLevel n univ K).comap baseChangeGf ≤ H
  /-- `K u = GL_n(O_u)` at the places `u` above an unramified place `w` and its conjugate, when
  `H` contains the integral points supported at `w` and its conjugate (`maxCompactAt n w`). -/
  eq_localIntGL (w : FinPlace E) (hw : IsStepUnramifiedAt E' μ w) (hH : maxCompactAt n w ≤ H)
    (u : FinPlace E') (hu : u ∈ placesAbove E' {w}) : K u = localIntGL n u

end New

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ] {f : E →+* E}

/-- If the conjugate place `star u` is unramified for the step, so is `u`. -/
lemma IsStepUnramifiedPlace.of_star {u : FinPlace E'}
    (h_unram : IsStepUnramifiedPlace μ (star u)) : IsStepUnramifiedPlace μ u := by
  constructor
  · -- An element outside the inertia group of `star u` is outside that of `u`, since complex
    -- conjugation commutes with it.
    obtain ⟨τ, hτ⟩ := h_unram.exists_notMem_inertia
    refine ⟨τ, fun h_inertia ↦ hτ fun x ↦ ?_⟩
    have h_comm : τ • star x = star (τ • x) := RingOfIntegers.ext (map_star_CM τ.toRingHom _)
    have h_mem : τ • star x - star x ∈ u.asIdeal := h_inertia (star x)
    simpa [h_comm] using h_mem
  · -- For the norm `z` of a local unit `y`, `μ` kills `z * star z`, and `star z` is the norm of a
    -- local unit at `star u`, which `μ` kills too.
    intro y hy
    let z : (𝔸f E)ˣ := Units.map (adeleNorm E E') (locIdele u y)
    have h_sign : μ (z * star z) = 1 :=
      (hμ.apply_norm_eq_one_iff z).2 ⟨1, locIdele u y, by simp [z]⟩
    have h_star : μ (star z) = 1 := by
      rw [← units_map_adeleNorm_star, star_locIdele, adeleNorm_locIdele]
      exact h_unram.apply_localNorm_eq_one _ (by simpa using hy)
    have h_norm : z = locIdele (u.below E) (localNorm E u y) := adeleNorm_locIdele u y
    rwa [map_mul, h_star, mul_one, h_norm] at h_sign

/-- The finite adele that is `1` at the places of `A` and `x` at the others. -/
noncomputable def adeleOneOn {F : Type} [Field F] [NumberField F] (A : Set (FinPlace F))
    (x : 𝔸f F) : 𝔸f F :=
  x + idem A * (1 - x)

/-- The adele `adeleOneOn A x`, which is `1` on `A` and `x` off `A`, is continuous in `x`. -/
@[fun_prop]
lemma continuous_adeleOneOn {F : Type} [Field F] [NumberField F] (A : Set (FinPlace F)) :
    Continuous (adeleOneOn A) := by
  unfold adeleOneOn
  fun_prop

/-- If `a * b = 1`, the adeles that are `1` on `A` and `a`, resp. `b`, off `A` are inverse to each
other. -/
lemma adeleOneOn_mul_adeleOneOn_of_mul_eq_one (A : Set (FinPlace E')) {a b : 𝔸f E'}
    (h_mul : a * b = 1) : adeleOneOn A a * adeleOneOn A b = 1 := by
  -- `idem A` is idempotent, so the product is `a * b` off `A` and `1` on `A`.
  unfold adeleOneOn
  linear_combination (1 - idem A) * h_mul + ((1 - a) * (1 - b)) * idem_mul_self A

/-- Let every place of the set `T` of places of `E` be unramified for the step. Then so is every
place of `E'` above a place of `T` or above the conjugate of one. -/
lemma isStepUnramifiedPlace_of_mem_placesAbove {T : Set (FinPlace E)}
    (hT : ∀ w ∈ T, IsStepUnramifiedAt E' μ w) {u : FinPlace E'} (hu : u ∈ placesAbove E' T) :
    IsStepUnramifiedPlace μ u := by
  -- Either `u` lies above `T`, or `star u` does.
  rcases hu with h_below | h_star_below
  · exact hT (u.below E) h_below u rfl
  · exact (hT (star (u.below E)) h_star_below (star u) (below_star u)).of_star

/-- Let `μ` kill the norms of the local units at the places of `A`. For `x` near `0`, a unit idele
congruent to `1` modulo `adeleOneOn A x` lies in `kerCompNorm E' μ`, the kernel of `μ ∘ Nm`. -/
lemma eventually_mem_kerCompNorm_of_apply_localNorm_eq_one {A : Set (FinPlace E')}
    (hA : ∀ u ∈ A, ∀ x : (LocField u)ˣ, v x.val = 1 →
      μ (locIdele (u.below E) (localNorm E u x)) = 1) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'), ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - adeleOneOn A x * y = 1 → d ∈ kerCompNorm E' μ := by
  -- By compactness (the tube lemma) it is enough to see this at `x = 0`. There such an idele is
  -- `1` off `A`, and on `A` its components are local units, whose norms `μ` kills.
  have h_compact : IsCompact ((Ô E' : Set (𝔸f E')) ×ˢ
      ((idelesUnitOff (∅ : Set (FinPlace E')) : Set (𝔸f E')ˣ) \ (kerCompNorm E' μ).carrier)) :=
    isCompact_Ô.prod (isCompact_idelesUnitOff_empty.diff hμ.isClopen_kerCompNorm.isOpen)
  refine (h_compact.eventually_forall_mem
      (fun x (p : 𝔸f E' × (𝔸f E')ˣ) ↦ p.snd.val - adeleOneOn A x * p.fst) {1}ᶜ ?_).mono
    fun x hx y hy d hd h_eq ↦ by_contra fun h_notMem ↦ hx (y, d) ⟨hy, hd, h_notMem⟩ h_eq
  rintro ⟨y, d⟩ ⟨-, hd, h_notMem⟩
  refine isOpen_ne.mem_nhds fun h_eq ↦
    h_notMem (mem_of_locIdele_mem hμ.isClopen_kerCompNorm.isClosed fun u ↦ ?_)
  show μ (Units.map (adeleNorm E E') (locIdele u (ideleAt u d))) = 1
  rw [adeleNorm_locIdele]
  by_cases hu : u ∈ A
  · exact hA u hu _ (mem_idelesUnitOff.1 hd u (notMem_empty u))
  · have hd_one : ideleAt u d = 1 := Units.ext <| by
      simpa [adeleOneOn, hu, ideleAt] using congrArg (fun z : 𝔸f E' ↦ z u) h_eq
    simp [hd_one]

/-- Let `A` be a set of unramified places. For `x` near `0`, the norm of a unit idele congruent to
`1` modulo `adeleOneOn A x` is killed by `μ`. -/
lemma eventually_mem_kerCompNorm {A : Set (FinPlace E')} (hA : ∀ u ∈ A, IsStepUnramifiedPlace μ u) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'), ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - adeleOneOn A x * y = 1 → d ∈ kerCompNorm E' μ :=
  eventually_mem_kerCompNorm_of_apply_localNorm_eq_one fun u hu ↦ (hA u hu).apply_localNorm_eq_one

/-- Let the open subgroup `H` contain the integral points that are trivial on `S`, and let no place
of `A` lie above `S`. For `x` near `0`, an integral point `g` over `E` whose matrix over `E'` is
congruent to `1` modulo `adeleOneOn A x` lies in `H`. -/
lemma eventually_mem_of_baseChangeGf_congr {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S : Set (FinPlace E)} (hS : stdLevel E n ⊓ Gf.trivialOn n S ≤ H) {A : Set (FinPlace E')}
    (hA : ∀ u ∈ A, u.below E ∉ S) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'),
      ∀ Y : Matrix n n (𝔸f E'), (∀ i j : n, Y i j ∈ Ô E') → ∀ g ∈ stdLevel E n,
      (baseChangeGf g : Gf E' n).val.val - adeleOneOn A x • Y = 1 → g ∈ H := by
  -- By compactness (the tube lemma) it is enough to see this at `x = 0`. There such a point is `1`
  -- at the places of `S`, since no place above `S` is in `A`, so it lies in `H`.
  refine ((isCompact_Ô.matrix.prod (isCompact_stdLevel.diff hH)).eventually_forall_mem
      (fun x (p : Matrix n n (𝔸f E') × Gf E n) ↦
        p.snd.val.val.map (finAdeleIncl E E') - adeleOneOn A x • p.fst) {1}ᶜ ?_).mono ?_
  · rintro ⟨Y, g⟩ ⟨-, hg, h_notMem⟩
    refine isOpen_ne.mem_nhds fun h_eq ↦ h_notMem (hS ⟨hg, Gf.mem_trivialOn.2 fun w hw ↦ ?_⟩)
    obtain ⟨u, rfl⟩ := FinPlace.comap_surjective (algebraMap E E') w
    have huA : u ∉ A := fun hu ↦ hA u hu hw
    refine GeneralLinearGroup.ext fun i j ↦ (locMap (algebraMap E E') (w := u) rfl).injective ?_
    have h_entry : (g.val.val.map (finAdeleIncl E E')) i j u = (1 + adeleOneOn A 0 • Y) i j u := by
      rw [eq_add_of_sub_eq h_eq]
    refine h_entry.trans ?_
    by_cases hij : i = j <;> simp [adeleOneOn, hij, huA]
  · intro x hx Y hY g hg h_eq
    by_contra h_notMem
    exact hx (Y, g) ⟨hY, hg, h_notMem⟩ h_eq

/-- The elements `g` of `GL_n(O_u)` with `k * (g - 1)` integral at `u`. For `k` the inverse of an
integral adele `m`, this is the principal congruence subgroup of level `m` at `u`. -/
noncomputable def congruenceLevel {F : Type} [Field F] [NumberField F] (n : Type) [Fintype n]
    [DecidableEq n] (k : 𝔸f F) (u : FinPlace F) :
    Subgroup (GL n (LocField u)) :=
  congruenceGL ((v.leSubmodule 1).comap (.mulLeft v.integer (k u))) id

/-- An element `g` of `GL_n` of the completion at `u` lies in `congruenceLevel n k u` exactly when
it lies in `GL_n(O_u)` and `k * (g - 1)` has integral entries at `u`. -/
lemma mem_congruenceLevel {k : 𝔸f E'} {u : FinPlace E'} {g : GL n (LocField u)} :
    g ∈ congruenceLevel n k u ↔ g ∈ localIntGL n u ∧ ∀ i j : n, k u * (g.val - 1) i j ∈ LocInt u :=
  .rfl

/-- Let `k` be the inverse of an integral adele `m`. Then `g` lies in the level given by
`congruenceLevel n k` at the places above `S` and their conjugates exactly when `k * (g - 1)` is
integral at these places: the integrality of `g` itself follows. -/
lemma mem_localLevel_congruenceLevel {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (S : Set (FinPlace E)) (g : Gf E' n) :
    g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) ↔
      ∀ i j : n, idem (placesAbove E' S) * k * (g.val.val - 1) i j ∈ Ô E' := by
  -- The congruence makes `g` integral (multiply by `m`), and the entries of `g⁻¹` at `u` are
  -- conjugate to those of `g` at `star u`.
  simp only [mem_congruenceLevel, mem_localLevel, mul_assoc, idem_mul_mem_Ô, finAdele_mul_apply,
    ← atPlace_sub_one_apply, forall_and, mem_intGL]
  -- What is left is integrality of `g` and `g⁻¹` and the congruence, at each place above `S`. The
  -- congruence implies the rest; it matches the right side up to the order of the quantifiers.
  have h_swap : (∀ u ∈ placesAbove E' S, ∀ i j : n, k u * ((g.atPlace u).val - 1) i j ∈ LocInt u) ↔
      ∀ i j : n, ∀ u ∈ placesAbove E' S, v (k u * ((g.atPlace u).val - 1) i j) ≤ 1 :=
    ⟨fun h i j u hu ↦ h u hu i j, fun h u hu i j ↦ h i j u hu⟩
  refine (and_iff_right_of_imp fun h_cong ↦ ?_).trans h_swap
  have h_int (u : FinPlace E') (hu : u ∈ placesAbove E' S) (i j : n) :
      (g.atPlace u).val i j ∈ LocInt u := by
    have hm_int : (m : 𝔸f E') u ∈ LocInt u := mem_Ô.1 m.prop u
    simpa [← mul_assoc, ← finAdele_mul_apply, hmk, sub_eq_add_neg, add_mem_cancel_right,
      Matrix.one_apply, ite_mem] using mul_mem hm_int (h_cong u hu i j)
  refine ⟨h_int, fun u hu i j ↦ ?_⟩
  have h_int_star : (g.atPlace (star u)).val j i ∈ LocInt (star u) :=
    h_int (star u) (star_mem_placesAbove.2 hu) j i
  rw [g.atPlace_star rfl] at h_int_star
  exact (v_locMap_le_one_iff ..).1 h_int_star

/-- The integral adeles are integrally closed in the finite adeles, as each local ring of integers
is in its field. -/
lemma isIntegrallyClosedIn_Ô : IsIntegrallyClosedIn (Ô E') (𝔸f E') := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ mem_Ô.mpr fun u ↦ ?_
  exact (Valuation.integer.integers (v.comap (evalAt u))).mem_of_integral
    (hx.map_of_comp_eq (Subring.inclusion (iInf_le _ u)) 1 rfl)

/-- The ring homomorphism from the integral finite adeles of `E` to those of `F` induced by an
embedding `f : E → F`. -/
noncomputable def intAdeleMap {F : Type} [Field F] [NumberField F] (f : E →+* F) : Ô E →+* Ô F :=
  (adeleMap f).restrict (Ô E) (Ô F) fun _ ↦ (adeleMap_mem_Ô f).mpr

/-- For a ring endomorphism `f` of `E`, the `i`-th iterate of `intAdeleMap f` is the restriction of
`adeleMap f ^ i` to the integral adeles. -/
@[simp] lemma intAdeleMap_iterate (i : ℕ) (x : Ô E) :
    ((intAdeleMap f)^[i] x : 𝔸f E) = (adeleMap f ^ i) x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (intAdeleMap f x)

omit [CMType E] [CMType E'] in
/-- If `σ` moves the place `u`, then `σ` is not in the inertia group of `u`. -/
lemma notMem_inertia_of_comap_ne {u : FinPlace E'} (h_moved : u.comap σ ≠ u) :
    σ ∉ u.asIdeal.inertia Gal(E'/E) := by
  -- If `σ` were trivial modulo `u`, then `x` and `σ • x` would lie in `u` together.
  refine fun h_inertia ↦ h_moved ?_
  ext x
  have h_diff : RingOfIntegers.mapRingHom (σ : E' →+* E') x - x ∈ u.asIdeal := h_inertia x
  simpa using u.asIdeal.add_mem_iff_right (b := x) h_diff

variable (σ) in
include hμ in
/-- There is an integral adele `c` of `E'` fixed by `σ` such that `c - star c` is a unit. -/
lemma exists_intAdeleMap_eq_isUnit_sub_star :
    ∃ c : Ô E', intAdeleMap σ c = c ∧ IsUnit (c - star c) := by
  -- Take the image of an integral adele `z` of `E` with `z - star z` a unit.
  obtain ⟨z, hz⟩ : ∃ z : Ô E, IsUnit (z - star z) := exists_isUnit_sub_star_Ô
  let c : Ô E' := intAdeleMap (algebraMap E E') z
  have hc_sub : c - star c = intAdeleMap (algebraMap E E') (z - star z) :=
    Subtype.ext (by simp [c, intAdeleMap, adeleMap_star])
  refine ⟨c, Subtype.ext (by simp [c, intAdeleMap, mem_range_finAdeleIncl_iff.1]), ?_⟩
  simpa only [hc_sub] using hz.map (intAdeleMap (algebraMap E E'))

/-- Let `m * k = 1` with `k` fixed by `σ`. Then the level given by `congruenceLevel n k` at the
places above `S` and their conjugates is stable under `σ`. -/
lemma galoisGf_mem_localLevel_congruenceLevel_iff {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hk_fixed : adeleMap (σ : E' →+* E') k = k) (S : Set (FinPlace E)) (g : Gf E' n) :
    galoisGf σ g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) ↔
      g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) := by
  -- `σ` fixes `idem (placesAbove E' S) * k` and preserves integrality.
  have h_apply (i j : n) :
      (galoisGf σ g).val.val i j = adeleMap (σ : E' →+* E') (g.val.val i j) := rfl
  have h_entry (i j : n) : idem (placesAbove E' S) * k * ((galoisGf σ g).val.val - 1) i j =
      adeleMap (σ : E' →+* E') (idem (placesAbove E' S) * k * (g.val.val - 1) i j) := by
    simp [h_apply, hk_fixed, Matrix.one_apply, adeleMap_idem_placesAbove]
  simp only [mem_localLevel_congruenceLevel hmk, h_entry, adeleMap_mem_Ô]

/-- Let `m` be an integral adele fixed by `star`, with an inverse `k` fixed by `σ`. Suppose that
`σ` is tame at level `e * m` for every integral `e` that it fixes, and that `μ` kills the norms of
the unit ideles congruent to `1` modulo `m`. Then the principal congruence level of `m` above any
`S` is a matching level. -/
lemma isMatchingLevel_congruenceLevel {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hm_star : star m = m) (hk_fixed : adeleMap (σ : E' →+* E') k = k)
    (h_tame : ∀ e : Ô E', intAdeleMap σ e = e →
      IsTameAtLevel (intAdeleMap σ) (finrank E E') (e * m))
    (h_idele : ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - (m : 𝔸f E') * y = 1 → d ∈ kerCompNorm E' μ)
    (S : Set (FinPlace E)) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) (congruenceLevel n k)) := by
  -- Apply `cocyclesSplit_and_isMatchingPair_of_congruence` to the ring `Ô E'`, the idempotent `e`
  -- of the places above `S` and the level `e * m`.
  let L : Subgroup (Gf E' n) := localLevel n (placesAbove E' S) (congruenceLevel n k)
  have mem_L_iff_entries (g : Gf E' n) :
      g ∈ L ↔ ∀ i j : n, idem (placesAbove E' S) * k * (g.val.val - 1) i j ∈ Ô E' :=
    mem_localLevel_congruenceLevel hmk S g
  have h_stable (g : Gf E' n) : galoisGf σ g ∈ L ↔ g ∈ L :=
    galoisGf_mem_localLevel_congruenceLevel_iff hmk hk_fixed S g
  have h_open : L.IsOpen := by
    show IsOpen {g : Gf E' n | g ∈ L}
    simp only [mem_L_iff_entries]
    exact isOpen_Ô.matrix.preimage_of_continuous
  have mem_L_iff_lift (g : Gf E' n) : g ∈ L ↔ ∃ Y : Matrix n n (Ô E'),
      Y.map (Ô E').subtype = (idem (placesAbove E' S) * k) • (g.val.val - 1) := by
    rw [mem_L_iff_entries g]
    refine ⟨fun h_int ↦ ⟨fun i j ↦ ⟨_, h_int i j⟩, rfl⟩, fun ⟨Y, hY⟩ i j ↦ ?_⟩
    exact mem_of_eq_of_mem (congr_fun₂ hY i j).symm (Y i j).prop
  -- The idempotent `e` is fixed by `σ` and `star`, and `e * k` inverts `e * m` on the `e`-part.
  let e : Ô E' := ⟨idem (placesAbove E' S), idem_mem_Ô _⟩
  have he_fixed : intAdeleMap σ e = e :=
    Subtype.ext (by simp [e, intAdeleMap, adeleMap_idem_placesAbove])
  have he_star : star e = e := Subtype.ext (by simp [e, star_idem, preimage])
  have hem_star : star (e * m) = e * m := by rw [star_mul', he_star, hm_star]
  have hem_mul_ek : (e * m).val * (e * k) = e := by
    rw [MulMemClass.coe_mul, mul_mul_mul_comm]
    simp [e, hmk, idem_mul_self]
  have he_mul_ek : (e : 𝔸f E') * (e * k) = e * k := by simp [e, ← mul_assoc, idem_mul_self]
  -- An idele that, like its inverse, is `1` modulo `m` is a unit idele, so `μ` kills its norm.
  have h_mem_ker (y y' : Ô E') (h_inv : (1 + (m * y).val) * (1 + (m * y').val) = 1) :
      .mkOfMulEqOne _ _ h_inv ∈ kerCompNorm E' μ := by
    have h_unit : Units.mkOfMulEqOne _ _ h_inv ∈ idelesUnitOff (∅ : Set (FinPlace E')) :=
      idelesUnitOff_empty.ge ((Submonoid.mem_units_iff ..).2
        ⟨(1 + m * y).prop, (1 + m * y').prop⟩)
    exact h_idele y y.prop _ h_unit (add_sub_cancel_right _ _)
  -- The inputs on `Ô E'`: `σ` is tame at level `0`, and commutes with `star` and with the
  -- inclusion into `𝔸f E'`.
  have h_tame_zero : IsTameAtLevel (intAdeleMap σ) (finrank E E') (0 : Ô E') := by
    simpa only [zero_mul] using h_tame 0 (map_zero _)
  obtain ⟨c, hc_fixed, hc_unit⟩ := exists_intAdeleMap_eq_isUnit_sub_star σ
  have h_star_comm (x : Ô E') :
      intAdeleMap (σ : E' →+* E') (star x) = star (intAdeleMap (σ : E' →+* E') x) :=
    Subtype.ext (adeleMap_star _ x.val)
  have h_starModule : StarModule (Ô E') (𝔸f E') := ⟨fun r x ↦ star_mul' r.val x⟩
  have h_algebraMap (x : Ô E') : algebraMap (Ô E') (𝔸f E') (intAdeleMap σ x) =
      adeleMap (σ : E' →+* E') (algebraMap (Ô E') (𝔸f E') x) := by
    simp [intAdeleMap, Algebra.algebraMap_ofSubring]
  obtain ⟨h_split, h_pair⟩ :=
    cocyclesSplit_and_isMatchingPair_of_congruence (M := m) (v := e * k) e isProfiniteRing_intAdeles
      h_tame_zero
      hc_fixed hc_unit hem_star (h_tame e he_fixed) h_star_comm h_starModule isIntegrallyClosedIn_Ô
      (adeleMap_star σ) rfl (fun g ↦ (h_stable g).2) h_algebraMap hem_mul_ek he_mul_ek
      mem_L_iff_lift h_mem_ker
  exact
    { isOpen := h_open
      galoisGf_mem_iff := h_stable
      cocyclesSplit := h_split
      isMatchingPairAbove_indicator := h_pair }

/-- At a place `u` of `A` the adele `adeleOneOn A x` is `1`, so the level
`congruenceLevel n (adeleOneOn A x) u` is all of `GL_n(O_u)`. -/
lemma congruenceLevel_adeleOneOn_eq_localIntGL_of_mem {A : Set (FinPlace E')} (x : 𝔸f E')
    {u : FinPlace E'} (hu : u ∈ A) : congruenceLevel n (adeleOneOn A x) u = localIntGL n u := by
  ext g
  simp +contextual [adeleOneOn, mem_congruenceLevel, mem_intGL, sub_mem, hu, Matrix.one_apply,
    ite_mem]

/-- Let `m * k = 1`, and let `H` contain every integral point `g` over `E` whose matrix over `E'` is
congruent to `1` modulo `m`. Then `H` contains every point over `E` whose base change lies in
`congruenceLevel n k u` at every place `u` of `E'`, as `g - 1 = m • k • (g - 1)`. -/
lemma comap_localLevel_congruenceLevel_le {H : Subgroup (Gf E n)} {m : Ô E'} {k : 𝔸f E'}
    (hmk : m * k = 1)
    (h_mem_of_congr : ∀ Y : Matrix n n (𝔸f E'), (∀ i j : n, Y i j ∈ Ô E') → ∀ g ∈ stdLevel E n,
      (baseChangeGf g : Gf E' n).val.val - (m : 𝔸f E') • Y = 1 → g ∈ H) :
    (localLevel n univ (congruenceLevel n k)).comap baseChangeGf ≤ H := by
  intro g hg
  have h_at (u : FinPlace E') : (baseChangeGf g : Gf E' n).atPlace u ∈ congruenceLevel n k u :=
    mem_localLevel.1 hg u (mem_univ u)
  have hg_int : g ∈ stdLevel E n := by
    rw [← baseChangeGf_mem_stdLevel (E' := E'), mem_stdLevel_iff]
    exact fun u ↦ (mem_congruenceLevel.1 (h_at u)).left
  let Y : Matrix n n (𝔸f E') := k • ((baseChangeGf g : Gf E' n).val.val - 1)
  have hY_int (i j : n) : Y i j ∈ Ô E' := by
    refine mem_Ô.2 fun u ↦ ?_
    show k u * ((baseChangeGf g : Gf E' n).val.val - 1) i j u ∈ LocInt u
    simpa only [atPlace_sub_one_apply] using (mem_congruenceLevel.1 (h_at u)).right i j
  have h_eq : (baseChangeGf g : Gf E' n).val.val - (m : 𝔸f E') • Y = 1 := by
    rw [smul_smul, hmk, one_smul, sub_sub_self]
  exact h_mem_of_congr Y hY_int g hg_int h_eq

include hσ hμ

/-- For a step `E' / E` and `σ ≠ 1` there is an integer `C ≠ 0` with the following property. Let
`m` be an integral adele of `E'` fixed by `σ` whose reduction vanishes at every place `u` of `E'`
that divides `C` and has all of `Gal(E'/E)` as inertia group (a totally ramified place). Then `σ`
acts tamely on the integral adeles at level `m` (`IsTameAtLevel`). -/
lemma exists_isTameAtLevel_intAdeleMap :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ m : Ô E', intAdeleMap σ m = m →
      (∀ u : FinPlace E', (C : 𝓞 E') ∈ u.asIdeal →
        (∀ g : Gal(E'/E), g ∈ u.asIdeal.inertia Gal(E'/E)) → reduceAt u m = 0) →
      IsTameAtLevel (intAdeleMap σ) (finrank E E') m := by
  -- `C` is the absolute norm of the ideal of `σ • x - x`, for an integer `x` moved by `σ`. The main
  -- point is the last clause of `IsTameAtLevel`: a prime `P` modulo which `σ ^ i` is trivial
  -- contains `m`.
  obtain ⟨e, he⟩ : ∃ e : 𝓞 E', Algebra.trace E E' e = 1 := hμ.exists_trace_eq_one
  have h_pow : Function.Bijective fun j : Fin (finrank E E') ↦ σ ^ j.val :=
    bijective_pow_of_ne_one_of_prime_finrank hσ
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 E', σ • x ≠ x :=
    not_forall.1 ((IsGaloisGroup.faithful (𝓞 E) (B := 𝓞 E')).eq_of_smul_eq_smul.mt hσ)
  have hC : ((span {σ • x - x}).absNorm : 𝓞 E') ≠ 0 := by
    simpa [absNorm_eq_zero_iff, sub_eq_zero] using hx
  refine ⟨(span {σ • x - x}).absNorm, mod_cast hC, fun m hm h_red ↦ ⟨hm, ?_, ?_, finrank_pos, ?_⟩⟩
  · -- The powers of `σ` exhaust the Galois group, so the sum is the trace of `e`, which is `1`.
    refine ⟨algebraMap (𝓞 E') (Ô E') e, 0, Subtype.ext ?_⟩
    have h_trace : ∑ τ : Gal(E'/E), τ (e : E') = 1 := by
      rw [← trace_eq_sum_automorphisms, he, map_one]
    simpa [← h_pow.sum_comp, adeleMap_gal_pow, Finset.sum_range, sub_eq_zero] using
      congrArg (algebraMap E' (𝔸f E')) h_trace
  · -- `σ ^ finrank E E' = 1` on the finite adeles.
    ext y
    simp [adeleMap_pow_finrank_eq_one]
  -- `σ ^ i` generates the Galois group and acts trivially modulo the prime `u` of `𝓞 E'` under `P`.
  rintro i ⟨hi_pos : 0 < i, hi_lt : i < finrank E E'⟩ P _ hP
  have hi_ne : σ ^ i ≠ 1 := by
    simpa [hi_pos.ne'] using h_pow.injective.ne (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨0, finrank_pos⟩)
  have hi_mem : σ ^ i ∈ (P.under (𝓞 E')).inertia Gal(E'/E) := by
    intro y
    -- The image of `(σ ^ i) • y - y` in the integral adeles is `(σ ^ i) ȳ - ȳ` for the image `ȳ`
    -- of `y`, which is in `P`.
    have h_smul : ((σ ^ i • y : 𝓞 E') : E') = (σ ^ i) (y : E') := rfl
    have h_map : algebraMap (𝓞 E') (Ô E') ((σ ^ i) • y - y) =
        (intAdeleMap σ ^ i) (algebraMap (𝓞 E') (Ô E') y) - algebraMap (𝓞 E') (Ô E') y :=
      Subtype.ext (by simp [adeleMap_gal_pow, h_smul, -AlgEquiv.coe_pow])
    exact mem_comap.2 (mem_of_eq_of_mem h_map (hP _))
  have h_inertia : ∀ g : Gal(E'/E), g ∈ (P.under (𝓞 E')).inertia Gal(E'/E) :=
    (bijective_pow_of_ne_one_of_prime_finrank hi_ne).surjective.forall.2 fun j ↦ pow_mem hi_mem j
  -- So `u` contains `σ • x - x` and its norm `C`; in particular `u` is a place.
  have hC_mem : ((span {σ • x - x}).absNorm : 𝓞 E') ∈ P.under (𝓞 E') :=
    (span_singleton_le_iff_mem _).2 (h_inertia σ x) (absNorm_mem _)
  let u : FinPlace E' := ⟨P.under (𝓞 E'), inferInstance, fun h_bot ↦ hC (h_bot.le hC_mem)⟩
  have hm_red : m ∈ RingHom.ker (reduceAt u) := h_red u hC_mem h_inertia
  -- The kernel of reduction at `u` contains `C ≠ 0`, so it is generated by its contraction `u` to
  -- `𝓞 E'` (`map_under_Ô`), and `u` lies in `P`.
  rw [← map_under_Ô hC (I := RingHom.ker (reduceAt u)) (algebraMap_ResField_eq_zero.2 hC_mem)]
    at hm_red
  exact map_le_of_le_comap (fun _ ↦ algebraMap_ResField_eq_zero.1) hm_red

/-- Let `E'/E` be a step with character `μ` (`IsStep`): `E` contains a primitive 5040th root of
unity, and `E'` is a CM field Galois over `E` of prime degree. Let `σ ≠ 1` in `Gal(E'/E)` and let
`H` be an open subgroup of the finite adelic unitary group over `E`. Then some family `K` of
subgroups `K u` of `GL n` over the completions `E'_u` at the finite places `u` is a base change
level below `H` (`IsBaseChangeLevel σ μ H K`). -/
lemma exists_isBaseChangeLevel {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ K : (u : FinPlace E') → Subgroup (GL n (LocField u)), IsBaseChangeLevel σ μ H K := by
  -- Call `w` good if it is unramified and `w`, `star w` avoid the finite set `S₀` below. Let `A`
  -- be the places of `E'` above the good places and their conjugates, and `m` the integral adele
  -- that is `1` on `A` and a sufficiently divisible integer `N * C` off `A`. Take for `K u` the
  -- principal congruence subgroup of level `m`.
  obtain ⟨C, hC, h_tame⟩ := exists_isTameAtLevel_intAdeleMap hσ
  -- `S₀` avoids the places at which `H` is maximal (`hS₀_good`), and `H` contains the integral
  -- points that are trivial on `S₀` (`hS₀_le`).
  obtain ⟨S₀, hS₀_good, hS₀_le⟩ := exists_inf_trivialOn_le hH
  let A : Set (FinPlace E') := placesAbove E' {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀}
  have hA_unram (u : FinPlace E') (hu : u ∈ A) : IsStepUnramifiedPlace μ u :=
    isStepUnramifiedPlace_of_mem_placesAbove
      (T := {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀})
      (fun w (hw : w ∈ {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀}) ↦ hw.left) hu
  have hA_off (u : FinPlace E') (hu : u ∈ A) : u.below E ∉ (S₀ : Set (FinPlace E)) := by
    rcases hu with ⟨-, h_notMem⟩ | ⟨-, h_notMem⟩
    · exact fun hS₀ ↦ h_notMem (.inl hS₀)
    · exact fun hS₀ ↦ h_notMem (.inr (by simpa using hS₀))
  -- Both congruence conditions hold at `x = N * C` for a suitable `N ≠ 0`.
  obtain ⟨N, hN, h_small⟩ := mem_nhds_zero_finAdele_iff.1
    ((eventually_mem_kerCompNorm hA_unram).and
      (eventually_mem_of_baseChangeGf_congr hH hS₀_le hA_off))
  obtain ⟨h_idele, h_group⟩ := h_small C (by simp)
  let m : Ô E' := N * C + ⟨idem A, idem_mem_Ô A⟩ * (1 - N * C)
  have hm : adeleOneOn A (N * C) = m := by simp [adeleOneOn, m]
  rw [hm] at h_idele h_group
  -- `k` is the inverse of `m` in the adeles.
  let k : 𝔸f E' := adeleOneOn A (algebraMap E' (𝔸f E') (N * C)⁻¹)
  have hmk : m * k = 1 := by
    rw [← hm]
    refine adeleOneOn_mul_adeleOneOn_of_mul_eq_one A ?_
    have h_ne : (N * C : E') ≠ 0 := by positivity
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (algebraMap E' (𝔸f E')) (mul_inv_cancel₀ h_ne)
  have hm_star : star m = m := Subtype.ext (by simp [m, A, star_idem, preimage])
  have hk_fixed : adeleMap (σ : E' →+* E') k = k := by
    simp [k, A, adeleOneOn, adeleMap_idem_placesAbove]
  have hm_fixed : intAdeleMap σ m = m :=
    Subtype.ext (by simp [m, A, intAdeleMap, adeleMap_idem_placesAbove])
  -- `σ` is tame at `e * m` for every fixed `e`: a totally ramified place is off `A`, so `m = N * C`
  -- there, which vanishes modulo a place dividing `C`.
  have h_tame_m (e : Ô E') (he_fixed : intAdeleMap σ e = e) :
      IsTameAtLevel (intAdeleMap σ) (finrank E E') (e * m) := by
    refine h_tame (e * m) (by rw [map_mul, he_fixed, hm_fixed]) fun u hCu h_inertia ↦ ?_
    have huA : u ∉ A := fun hu ↦
      (hA_unram u hu).exists_notMem_inertia.elim fun τ hτ ↦ hτ (h_inertia τ)
    have hC_red : (C : ResField u) = 0 := by simpa using algebraMap_ResField_eq_zero.2 hCu
    simp [m, hC_red, huA]
  refine ⟨congruenceLevel n k,
    { le_localIntGL := fun u g hg ↦ (mem_congruenceLevel.1 hg).left
      isMatchingLevel := isMatchingLevel_congruenceLevel hmk hm_star hk_fixed h_tame_m h_idele
      comap_le := comap_localLevel_congruenceLevel_le hmk h_group
      eq_localIntGL := fun w h_unram hH_max u hu ↦ ?_ }⟩
  -- Such a place `w` is good, so above it `k u = 1` and the level is all of `GL_n(O_u)`.
  have hw_good : {w} ⊆ {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀} :=
    singleton_subset_iff.2 ⟨h_unram, not_or.2 (hS₀_good w hH_max)⟩
  have huA : u ∈ A := hu.imp (fun h ↦ hw_good h) fun h ↦ hw_good h
  exact congruenceLevel_adeleOneOn_eq_localIntGL_of_mem _ huA

end New

end BaseChangeLevel

end GrhPort7

-- Lib.GaloisRep.BaseChange.StepMatchingPairs
section GrhPort8

/-!
# Hecke-stable matching pairs for a step E'/E at split matched places

This file constructs sets of matching pairs of test functions (`New.IsMatchingPairAbove`) for a
step `E'/E` that are stable under Hecke operators. It works at places of `E` that are split over
`E⁺` and matched (`New.IsMatched`: `μ` is trivial there and the places above are permuted freely
by the Galois group). The pairs come from functions that are bi-invariant under the elements
integral at a set `V` of places of `E'` with one place above each pair `{w, star w}`. This file
also gives a criterion, `New.IsStep.isNormRoot_of_one_side`, for a root (`New.IsNormRoot`) that
is `1` outside the places above a set `T` of places of `E` containing no two conjugate ones.

## Main definitions and results

* `New.biInvariantPairs`, `New.isMatchingPairAbove_of_mem_biInvariantPairs`: the pairs
  `(F ∘ baseChangeGf, 1_K * F)`, where `F` is bi-invariant at `V`; they are matching pairs above
  the places below `V`.
* `New.exists_isHeckeStableMatching`: a set of matching pairs that contains the pair of indicator
  functions of the level and is stable under the Hecke operators `(T_{w,j}, T_{u,j})`.

Notions from other files:
* `New.Gf.supportedOn`, `New.Gf.trivialOn`: the elements with component `1` at every place outside
  `S ∪ S̄`, and those with component `1` at every place of `S`.
* `New.localLevel`: the elements whose component at each `w ∈ S` lies in `K w`; by default `K w` is
  `New.localIntGL`, the integral matrices with integral inverse.
* `New.IsStep`: the extension `E'/E` with a character `μ` of the finite ideles of `E` that detects
  norms.
* `New.IsMatched`: the places of `E` that split completely in `E'` and at which `μ` is trivial.
* `New.IsMatchingPairAbove`: matching pairs of functions at the places of `E'` above `S ∪ S̄`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

namespace New

section MatchedPlacePairs

open Set Matrix RingHom Polynomial Gf Variety Module

variable {E E' n W : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] {σ : Gal(E'/E)} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Gf E' n) W} {u : FinPlace E'}

attribute [-simp] evalAt_apply in
/-- Let `E'/E` be a step for `μ` and `σ` an element of `Gal(E'/E)`. Let `T` be a set of places of
`E` at which `μ` is trivial and which contains no place together with its conjugate, and let `B`
be the set of places of `E'` above `T` and its conjugates. Let `z` be a polynomial over the finite
adeles of `E'` that is `1` at every place not above `T`, and whose twisted norm along `σ`, with
`p` factors, is `X` modulo `P` at every place above `T`. Then:
* `z` is a norm root for `P` on `B` (`New.IsNormRoot`, for the ideles killed by `μ` after the
  norm);
* if unitary `γ` and `a` satisfy `a * ((idem B • z)(γ))ᴴ = (idem B • z)(γ)`, then at each place
  `u` above `T` the component of `a` is `z_u(γ_u)`. -/
lemma IsStep.isNormRoot_of_one_side {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep E' μ)
    {B : Set (FinPlace E')} {T : Set (FinPlace E)} (hB : B = placesAbove E' T)
    (hμ_loc : ∀ w ∈ T, ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) (hT : ∀ w ∈ T, star w ∉ T)
    {p : ℕ} {P z : (𝔸f E')[X]} [NeZero p]
    (hz : ∀ u : FinPlace E', u.below E ∉ T → z.map (evalAt u) = 1)
    (hP : ∀ u : FinPlace E', u.below E ∈ T →
      P.map (evalAt u) ∣ (twistedNorm (Polynomial.map (adeleMap σ)) p z).map (evalAt u) - X) :
    IsNormRoot n (adeleMap σ) p (idem B) (kerCompNorm E' μ) P z ∧
      ∀ γ a : Gf E' n, IsRootQuotient γ (idem B • z) a → ∀ u : FinPlace E', u.below E ∈ T →
        (a.atPlace u : Matrix n n (LocField u)) =
          aeval (γ.atPlace u : Matrix n n (LocField u)) (z.map (evalAt u)) := by
  classical
  -- The norm of `z`, evaluated at a unitary `g` with characteristic polynomial `P`, is `g` at the
  -- places above `T` and `1` elsewhere. So it is invertible, which makes `z` prime to `P`.
  have ev_idem (u : FinPlace E') (S : Set (FinPlace E')) :
      evalAt u (idem S) = if u ∈ S then 1 else 0 := idem_apply S u
  have mem_B (u : FinPlace E') : u ∈ B ↔ u.below E ∈ T ∨ star (u.below E) ∈ T := by
    rw [hB]
    rfl
  refine ⟨⟨?_, ?_⟩, fun γ a ha u hu ↦ ?_⟩
  · -- off `B` the polynomial `z` is `1`
    ext i u
    by_cases huB : u ∈ B
    · simp [← evalAt_apply, ev_idem, huB]
    · have hz_u : z.map (evalAt u) = 1 := hz u fun hu ↦ huB ((mem_B u).2 (.inl hu))
      simp [← evalAt_apply, ← coeff_map, ev_idem, huB, hz_u]
  · rintro g rfl
    have h_norm : (twistedNorm (Polynomial.map (adeleMap σ)) p z).aeval g.val.val =
        cutGL (idem_mul_self (FinPlace.below E ⁻¹' T)) g.val := by
      refine matrix_ext_evalAt fun u ↦ ?_
      by_cases hu : u.below E ∈ T
      · -- the norm is `X` modulo the characteristic polynomial; use Cayley–Hamilton
        obtain ⟨q, hq⟩ := hP u hu
        have h_norm_u : (twistedNorm (Polynomial.map (adeleMap σ)) p z).map (evalAt u) =
            g.val.val.charpoly.map (evalAt u) * q + X := sub_eq_iff_eq_add.1 hq
        rw [map_aeval_matrix, h_norm_u]
        simp [ev_idem, hu, aeval_self_charpoly, ← charpoly_map, cutGL, Matrix.map_add, map_smul']
      · -- no conjugate of `u` lies above `T`, so every factor of the norm is `1` at `u`
        have h_conj (f : E' →+* E') : (z.map (adeleMap f)).map (evalAt u) =
            (z.map (evalAt (u.comap f))).map (locMap f rfl) :=
          (z.map_map (adeleMap f) (evalAt u)).trans
            (z.map_map (evalAt (u.comap f)) (locMap f rfl)).symm
        simp [h_conj, hz, hu, ev_idem, twistedNorm_map_eq_prod, adeleMap_gal_pow, map_aeval_matrix,
          Polynomial.map_prod, cutGL, Matrix.map_add, map_smul']
    have h_coprime :
        IsCoprime g.val.val.charpoly (∏ i ∈ .range p, z.map (adeleMap σ ^ i)) := by
      rw [← twistedNorm_map_eq_prod, ← isUnit_aeval_iff_isCoprime, h_norm]
      exact Units.isUnit _
    -- `z` is the factor `i = 0` of its norm
    have h_coprime_z : IsCoprime g.val.val.charpoly (z.map (adeleMap σ ^ 0)) :=
      h_coprime.of_prod_right 0 (Finset.mem_range.2 (NeZero.pos p))
    obtain ⟨c, b, hb⟩ := h_coprime_z
    refine ⟨fun m M hM ↦ ?_, matrix_ext_evalAt fun u ↦ ?_⟩
    · -- `det z(M)` is an idele `d`; above `T` use `hμ_loc`, elsewhere its component is `1`
      have h_eval : aeval M (c * g.val.val.charpoly + b * z.map (adeleMap σ ^ 0)) = 1 := by
        rw [hb, map_one]
      have h_inv : aeval M b * aeval M z = 1 := by simpa [hM, one_def] using h_eval
      obtain ⟨d, hd⟩ : IsUnit (aeval M z).det := isUnit_det_of_left_inverse h_inv
      refine ⟨d, mem_of_locIdele_mem hμ.isClopen_kerCompNorm.isClosed fun u ↦ ?_, hd⟩
      by_cases hu : u.below E ∈ T
      · simp [adeleNorm_locIdele, hμ_loc _ hu]
      · have hd_val : (ideleAt u d : LocField u) = 1 := by
          simp [ideleAt, map_det, hd, hz u hu, map_aeval_matrix]
        simp [Units.val_eq_one.1 hd_val]
    · -- above `T` this reads `g * 1 = g`, at the conjugate places `g * g⁻¹ = 1`, and at the
      -- other places `1 * 1 = 1`
      rw [h_norm]
      by_cases hu : u.below E ∈ T
      · simp [← U.inv_val_eq_conjTranspose, Matrix.map_sub, ev_idem, mem_B, hu, hT _ hu, cutGL,
          star_idem, Matrix.map_add, map_smul', below_star]
      · by_cases hu' : star (u.below E) ∈ T <;>
          simp [← U.inv_val_eq_conjTranspose, Matrix.map_sub, ev_idem, mem_B, hu, hu', cutGL,
            star_idem, Matrix.map_add, map_smul', below_star]
  · -- take `ha` at `u`: the adjoint factor comes from `star u`, not above `T`, where `z = 1`
    have h_adj (M : Matrix n n (𝔸f E')) :
        Mᴴ.map (evalAt u) = (M.map (evalAt (star u)))ᵀ.map (conjLoc (star_star u)) := rfl
    have ha_u : ((a : Matrix n n (𝔸f E')) * (aeval (γ : Matrix n n (𝔸f E')) (idem B • z))ᴴ).map
          (evalAt u) = (aeval (γ : Matrix n n (𝔸f E')) (idem B • z)).map (evalAt u) :=
      congrArg (Matrix.map · (evalAt u)) ha
    show (a : Matrix n n (𝔸f E')).map (evalAt u) =
      aeval ((γ : Matrix n n (𝔸f E')).map (evalAt u)) (z.map (evalAt u))
    simpa [hB, mem_B, ev_idem, hz, hT, hu, h_adj, placesAbove, star_idem, map_smul', below_star,
      map_aeval_matrix] using ha_u

/-- Let `π` be a representation of the unitary group over `E'`, let `u` be a split place of `E'`
whose place `w` below is split, and let `E_w → E'_u` be onto. Let `x` be spherical at `u` (fixed by
the elements supported at `u` and integral there) and fixed by the elements supported at the other
places above `w` and their conjugates. Then the Hecke operator `T_{w,j}` of `π ∘ baseChangeGf` and
the Hecke operator `T_{u,j}` of `π` agree on `x`. -/
lemma heckeSplit_comp_baseChangeGf (hu : u.IsSplit) (hw : (u.below E).IsSplit)
    (h_surj : Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E)))) {j : ℕ}
    {x : W} (hx : x ∈ sphericalAt π u)
    (h_fix : ∀ k ∈ supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}), π k x = x) :
    heckeSplit (π.comp baseChangeGf) hw j x = heckeSplit π hu j x := by
  -- Transport the Hecke operator along `φ : GL n (E_w) → GL n (E'_u)`, `w` the place below `u`.
  -- It is onto since `E_w → E'_u` is, and the preimage of `localIntGL n u` is `localIntGL n w`.
  let φ : GL n (LocField (u.below E)) →* GL n (LocField u) := GeneralLinearGroup.map (locMap _ rfl)
  have h_right_inv (g : GL n (LocField u)) (k : localIntGL n u) :
      (basicDoubleCoset n u j).indicator (1 : GL n (LocField u) → ℂ) (g * k) =
        (basicDoubleCoset n u j).indicator 1 g := by
    simp
  have h_finite : HasFiniteCosets (localIntGL n (u.below E))
      ((basicDoubleCoset n (u.below E) j).indicator (1 : GL n (LocField (u.below E)) → ℂ)) := by
    simp
  have h_preimage (g : GL n (LocField (u.below E))) :
    φ g ∈ localIntGL n u ↔ g ∈ localIntGL n (u.below E) :=
    map_locMap_mem_intGL_iff rfl
  refine heckeFun_comp φ h_right_inv ((mem_sphericalAt_iff _).1 hx) h_finite
    (GL_map_surjective _ h_surj) h_preimage (fun g ↦ ?_) fun g ↦ ?_
  · -- the two elements differ by one supported at the other places above `w` and their
    -- conjugates, and such an element fixes `x`
    show π (baseChangeGf (ofSplitPlace hw g)) x = π (ofSplitPlace hu (φ g)) x
    have h_supp : (ofSplitPlace hu (φ g))⁻¹ * baseChangeGf (ofSplitPlace hw g) ∈
        supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}) := by
      -- the two elements have the same component at `u`
      have h_at_u : ((ofSplitPlace hu (φ g))⁻¹ * baseChangeGf (ofSplitPlace hw g)).atPlace u =
        1 := by
        simp [φ, atPlace_baseChangeGf]
      refine mem_supportedOn.2 fun v hv hv_star ↦ ?_
      by_cases h_star : star v = u
      · subst h_star
        exact atPlace_star_eq_one_iff.1 h_at_u
      by_cases h_eq : v = u
      · rwa [h_eq]
      -- both are `1` at a place that lies above neither `w` nor `star w`
      have h_below : v.below E ≠ u.below E := fun h ↦ hv ⟨h, h_eq⟩
      have h_below_star : star (v.below E) ≠ u.below E :=
        fun h ↦ hv_star ⟨(below_star v).trans h, h_star⟩
      simp [h_eq, h_star, h_below, h_below_star, atPlace_ofSplitPlace_of_ne, atPlace_baseChangeGf]
    calc π (baseChangeGf (ofSplitPlace hw g)) x
        = π (ofSplitPlace hu (φ g) * ((ofSplitPlace hu (φ g))⁻¹ * baseChangeGf (ofSplitPlace hw g)))
          x := by
          rw [mul_inv_cancel_left]
      _ = π (ofSplitPlace hu (φ g)) (π ((ofSplitPlace hu (φ g))⁻¹ * baseChangeGf
        (ofSplitPlace hw g)) x) := by
          rw [map_mul, Module.End.mul_apply]
      _ = π (ofSplitPlace hu (φ g)) x := by rw [h_fix _ h_supp]
  · -- a uniformiser of `E'_u` comes from `E_w`, so valuations and `basicDoubleCoset` are preserved
    have h_unit : ∃ ϖ : LocField (u.below E),
        IsUnit (Valued.v (locMap (algebraMap E E') rfl ϖ)).log := by
      refine (h_surj (uniformizer u)).imp fun ϖ hϖ ↦ ?_
      rw [hϖ]
      simp
    have h_val (y : LocField (u.below E)) :
        Valued.v (locMap (algebraMap E E') rfl y) = Valued.v y :=
      v_locMap_eq_of_isUnit_log _ rfl h_unit y
    -- `-coe_units_inv` keeps `↑(g⁻¹)` whole, so that `← map_inv` moves the map past the inverse
    simp [φ, basicDoubleCoset, indicator_apply, ← map_inv, -coe_units_inv, ← map_det,
      ← mapMatrix_apply, h_val]

/-- A set `St` of pairs `(f, φ)` of functions on the finite adelic unitary groups over `E` and `E'`
is stable under the Hecke operators `(T_{w,j}, T_{u,j})` for every `j`: for each pair, the pair
`(T_{w,j} f, T_{u,j} φ)` lies in `St`, the groups acting by left translation; `T_{u,j}` is
`heckeSplit`, the Hecke operator of the indicator of `basicDoubleCoset n u j` at level
`localIntGL n u`. The condition is empty unless `w` and `u` are both split. -/
def IsHeckeStableAt (St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ))) (w : FinPlace E)
    (u : FinPlace E') : Prop :=
  ∀ x ∈ St, ∀ (hw : w.IsSplit) (hu : u.IsSplit) (j : ℕ),
    (heckeSplit leftTranslation hw j x.1, heckeSplit leftTranslation hu j x.2) ∈ St

/-- A set `St` of pairs of functions on the finite adelic unitary groups over `E` and `E'`, all of
them matching pairs of level `B` above `S` for `σ` and `μ` (`New.IsMatchingPairAbove`). It contains
the indicator function of `B`, paired with its composition with `baseChangeGf`, and for each
place `w` of `S` it is stable under the Hecke operators at `w` and at some place above `w`. -/
structure IsHeckeStableMatching (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) (S : Set (FinPlace E))
    (B : Subgroup (Gf E' n)) (St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ))) : Prop where
  /-- `St` contains the indicator function of `B`, paired with its composition with
  `baseChangeGf`. -/
  indicator_mem :
    ((B : Set (Gf E' n)).indicator 1 ∘ baseChangeGf, (B : Set (Gf E' n)).indicator 1) ∈ St
  /-- Every member of `St` is a matching pair of level `B` above `S`. -/
  isMatchingPairAbove : ∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2
  /-- Above each `w` in `S` there is a place `u` such that `St` is stable under
  `(T_{w,j}, T_{u,j})`. -/
  exists_isHeckeStableAt : ∀ w ∈ S, ∃ u : FinPlace E', u.below E = w ∧ IsHeckeStableAt St w u

variable (E) in
/-- The unordered pair made of the place of `E` below `u` and its conjugate. -/
private noncomputable def belowPair (u : FinPlace E') : Sym2 (FinPlace E) :=
  s(u.below E, star (u.below E))

omit [CMType E'] in
/-- Let `S` be a set of split places of `E`. There is a set `V` of places of `E'` with exactly one
place above each pair `{w, star w}` with `w ∈ S`. In detail:
* every place of `V` lies above a place of `S`;
* no two places of `V` lie above the same place of `E`;
* the places below `V` include no place together with its conjugate;
* `S` and the places below `V` have the same closure under conjugation. -/
lemma exists_places_above_one_side {S : Set (FinPlace E)} (h_split : ∀ w ∈ S, w.IsSplit) :
    ∃ V : Set (FinPlace E'),
      (∀ u ∈ V, u.below E ∈ S) ∧
      InjOn (FinPlace.below E) V ∧
      (∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V) ∧
      S.conjClosure = (FinPlace.below E '' V).conjClosure := by
  -- Choose `V` among the places above `S` such that `belowPair` is a bijection from `V` onto the
  -- pairs `{w, star w}` with `w ∈ S`.
  obtain ⟨V, hV, h_bij⟩ := exists_subset_bijOn (FinPlace.below (L := E') E ⁻¹' S) (belowPair E)
  have hV_inj_pair : InjOn (belowPair E) V := h_bij.injOn
  have hV_surj_pair :
      SurjOn (belowPair E) V (belowPair E '' (FinPlace.below (L := E') E ⁻¹' S)) :=
    h_bij.surjOn
  have h_cover (w : FinPlace E) (hw : w ∈ S) :
      ∃ v ∈ V, v.below E = w ∨ v.below E = star w := by
    obtain ⟨u, rfl⟩ := FinPlace.comap_surjective (algebraMap E E') w
    obtain ⟨v, hv, h_pair⟩ : ∃ v ∈ V, belowPair E v = belowPair E u :=
      hV_surj_pair (mem_image_of_mem _ hw)
    rcases Sym2.eq_iff.1 h_pair with ⟨h_eq, -⟩ | ⟨h_eq, -⟩
    · exact ⟨v, hv, .inl h_eq⟩
    · exact ⟨v, hv, .inr h_eq⟩
  have hV_inj : InjOn (FinPlace.below E) V := by
    intro u hu v hv h_below
    have h_pair_eq : belowPair E u = belowPair E v := by simp [belowPair, h_below]
    exact hV_inj_pair hu hv h_pair_eq
  refine ⟨V, hV, hV_inj, ?_, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have h_pair_eq : belowPair E u = belowPair E v := by simp [belowPair, hvu, Sym2.eq_swap]
    obtain rfl : u = v := hV_inj_pair hu hv h_pair_eq
    exact h_split _ (hV hu) hvu.symm
  · rintro w (hw | hw)
    · obtain ⟨v, hv, hvw | hvw⟩ := h_cover w hw
      exacts [.inl ⟨v, hv, hvw⟩, .inr ⟨v, hv, hvw⟩]
    · obtain ⟨v, hv, hvw | hvw⟩ := h_cover (star w) hw
      exacts [.inr ⟨v, hv, hvw⟩, .inl ⟨v, hv, hvw.trans (star_star w)⟩]
  · have h_sub : FinPlace.below E '' V ⊆ S := image_subset_iff.2 hV
    exact union_subset_union h_sub (preimage_mono h_sub)

/-- Let `u` and `v` be places of `E'` above the same place of `E`. If the base change of `g` is
integral at `v` (its component lies in `localIntGL`, the integral matrices with integral inverse),
then it is integral at `u`. -/
lemma atPlace_baseChangeGf_mem_localIntGL {v : FinPlace E'} (h_below : v.below E = u.below E)
    {g : Gf E n} (hg : (baseChangeGf g).atPlace v ∈ localIntGL n v) :
    (baseChangeGf g).atPlace u ∈ localIntGL n u := by
  have h_down : g.atPlace (v.below E) ∈ localIntGL n (v.below E) :=
    (map_locMap_mem_intGL_iff rfl).1 hg
  rw [h_below] at h_down
  exact (map_locMap_mem_intGL_iff rfl).2 h_down

omit [CMType E] in
/-- Let `galoisGf σ` be the action of `σ` on the finite adelic unitary group, entry by entry. If
`k` is integral at the place `u.comap (σ ^ i)`, then its `i`-th image under `galoisGf σ` is
integral at `u`. -/
lemma atPlace_iterate_galoisGf_mem_localIntGL (i : ℕ) {k : Gf E' n}
    (hk : k.atPlace (u.comap ↑(σ ^ i)) ∈ localIntGL n (u.comap ↑(σ ^ i))) :
    ((galoisGf σ)^[i] k).atPlace u ∈ localIntGL n u := by
  induction i generalizing k with
  | zero => exact hk
  | succ i ih => exact ih ((map_locMap_mem_intGL_iff _).2 hk)

/-- If every `g ≠ 1` in the Galois group moves `u`, then `E_w → E'_u` is onto, where `w` is the
place below `u`. -/
lemma locMap_surjective_of_comap_ne [IsGalois E E']
    (h_moved : ∀ g ≠ (1 : Gal(E'/E)), u.comap g ≠ u) :
    Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E))) := by
  -- The norm of the adele that is `y` at `u` and `1` elsewhere has component `y` at `u`.
  intro y
  have h_norm : finAdeleIncl E E' (adeleNorm E E' (1 + singleAdele u (y - 1))) =
      ∏ g : Gal(E'/E), adeleMap g (1 + singleAdele u (y - 1)) :=
    finAdeleIncl_adeleNorm E E' (1 + singleAdele u (y - 1))
  have h_prod :
      evalAt u (∏ g : Gal(E'/E), adeleMap g (1 + singleAdele u (y - 1))) = y := by
    have h_coe_one : ((1 : Gal(E'/E)) : E' →+* E') = RingHom.id E' := rfl
    rw [map_prod, Fintype.prod_eq_single 1, h_coe_one, adeleMap_id]
    · simp
    · simp +contextual [h_moved, adeleMap_apply]
  exact ⟨_, (congrArg (evalAt u) h_norm).trans h_prod⟩

variable (E) in
/-- The places of `E'` outside `V` that lie above the same place of `E` as a place of `V`. -/
def otherConjugates (V : Set (FinPlace E')) : Set (FinPlace E') :=
  FinPlace.below E ⁻¹' FinPlace.below E '' V \ V

/-- `F` is invariant on both sides under the elements `k` that are integral at `V`:
`F (k⁻¹ * g) = F g` (left translation) and `F (g * k) = F g` for every `g`. -/
def IsBiInvariantAt (V : Set (FinPlace E')) (F : Gf E' n → ℂ) : Prop :=
  ∀ k ∈ localLevel n V, leftTranslation k F = F ∧ ∀ g : Gf E' n, F (g * k) = F g

variable (E n) in
/-- The pairs `(F ∘ baseChangeGf, 1_K * F)`, where `F` is bi-invariant at `V` and `K` is the
group of elements integral at `otherConjugates E V`. -/
noncomputable def biInvariantPairs (V : Set (FinPlace E')) :
    Set ((Gf E n → ℂ) × (Gf E' n → ℂ)) :=
  {(F ∘ baseChangeGf, indicator (localLevel n (otherConjugates E V)) 1 * F) |
    (F : Gf E' n → ℂ) (_ : IsBiInvariantAt V F)}

/-- An element is integral at every place above the places below `V` and their conjugates if
and only if it is integral at the places of `V` and at the other places above the same places of
`E` (`New.otherConjugates`). -/
lemma mem_localLevel_placesAbove_image {V : Set (FinPlace E')} {g : Gf E' n} :
    g ∈ localLevel n (placesAbove E' (FinPlace.below E '' V)) ↔
      g ∈ localLevel n V ∧ g ∈ localLevel n (otherConjugates E V) := by
  -- A unitary element is integral at `star u` iff it is integral at `u`.
  constructor
  · -- the places of `V` and the other conjugates all lie above the places below `V`
    intro hg
    refine ⟨fun u hu ↦ hg u (.inl ⟨u, hu, rfl⟩), ?_⟩
    rintro u ⟨hu_below, -⟩
    exact hg u (.inl hu_below)
  rintro ⟨hgV, hgA⟩
  have h_fibre (u : FinPlace E') (hu : u.below E ∈ FinPlace.below E '' V) :
      g.atPlace u ∈ localIntGL n u := by
    by_cases huV : u ∈ V
    · exact hgV u huV
    · exact hgA u ⟨hu, huV⟩
  rintro u (hu | hu)
  · exact h_fibre u hu
  · have h_star_below : (star u).below E ∈ FinPlace.below E '' V := by rwa [below_star]
    exact atPlace_star_mem_iff.1 (h_fibre (star u) h_star_below)

/-- Let `E'/E` be a step for `μ` and `σ ≠ 1`. Let `V` be a set of places of `E'` above matched
places of `E` (`New.IsMatched`), with at most one place above each place of `E`, and such that the
places below `V` include no place together with its conjugate. Then every pair in
`biInvariantPairs E n V` is a matching pair above the places below `V`, of level the group of
elements integral at the places above them and their conjugates. These pairs are
`(F ∘ baseChangeGf, 1_K * F)`, with `F` bi-invariant at `V` and `K` the elements integral at
`otherConjugates E V`. -/
lemma isMatchingPairAbove_of_mem_biInvariantPairs {μ : (𝔸f E)ˣ →* ℂˣ} (hσ : σ ≠ 1)
    [hμ : IsStep E' μ] {V : Set (FinPlace E')} (h_matched : ∀ v ∈ V, IsMatched E' μ (v.below E))
    (hV_inj : InjOn (FinPlace.below E) V)
    (hV_side : ∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V)
    {x : (Gf E n → ℂ) × (Gf E' n → ℂ)} (hx : x ∈ biInvariantPairs E n V) :
    IsMatchingPairAbove σ μ (FinPlace.below E '' V)
      (localLevel n (placesAbove E' (FinPlace.below E '' V))) x.1 x.2 := by
  classical
  -- The root is `X` at `V` and `1` elsewhere. Write `A` for the other conjugates.
  obtain ⟨F, hF, rfl⟩ := hx
  set B := localLevel n (placesAbove E' (FinPlace.below E '' V))
  set A := otherConjugates E V with hA
  have hB {g : Gf E' n} : g ∈ B ↔ g ∈ localLevel n V ∧ g ∈ localLevel n A :=
    mem_localLevel_placesAbove_image
  have h_bij : Function.Bijective (fun i : Fin (finrank E E') ↦ σ ^ i.val) :=
    bijective_pow_of_ne_one_of_prime_finrank hσ
  obtain ⟨h_inj, h_surj⟩ := h_bij
  -- the Galois group acts freely above matched places, and an orbit meets `V` at most once
  have h_unique {u : FinPlace E'} {g d : Gal(E'/E)} (hg : u.comap g ∈ V) :
      u.comap d ∈ V ↔ d = g := by
    obtain ⟨d, rfl⟩ := mul_left_surjective g d
    refine ⟨fun hd ↦ mul_eq_left.2 ?_, fun hdg ↦ by rwa [hdg]⟩
    have h_fixed : ((u.comap g : FinPlace E').comap d : FinPlace E') = u.comap g :=
      hV_inj hd hg ((below_comap _ u).trans (below_comap _ u).symm)
    -- by `IsMatched`, only `d = 1` fixes the place `u.comap g`
    exact (((h_matched _ hg).2 _ rfl).2 d).mtr h_fixed
  refine ⟨fun k hk ↦ ?_, fun P _hP_char _hP_fixed ↦ ⟨1 + idem V • (X - 1), ?_⟩⟩
  · -- twisted invariance under `B`, which is stable under `σ`
    have hσk : galoisGf σ k ∈ B := by
      intro u hu
      have hu_comap : u.comap ↑(σ ^ 1) ∈ placesAbove E' (FinPlace.below E '' V) := by
        simpa [placesAbove] using hu
      exact atPlace_iterate_galoisGf_mem_localIntGL 1 (hk _ hu_comap)
    intro δ
    show ((localLevel n A : Set (Gf E' n)).indicator 1 * F : Gf E' n → ℂ) (k⁻¹ * δ * galoisGf σ k) =
      ((localLevel n A : Set (Gf E' n)).indicator 1 * F : Gf E' n → ℂ) δ
    simp_all [IsBiInvariantAt, indicator, leftTranslation, funext_iff, mul_mem_cancel_left,
      mul_mem_cancel_right]
  have hμ_loc : ∀ w ∈ FinPlace.below E '' V, ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h_trivial, -⟩ := h_matched v hv
    exact h_trivial
  have h_one (u : FinPlace E') (hu : u.below E ∉ FinPlace.below E '' V) :
      (1 + idem V • (X - 1) : (𝔸f E')[X]).map (evalAt u) = 1 := by
    have huV : u ∉ V := fun huV ↦ hu ⟨u, huV, rfl⟩
    simp [huV]
  -- at a Galois conjugate of a place of `V` one factor of the norm is `X`, the others are `1`
  have h_dvd (u : FinPlace E') (hu : u.below E ∈ FinPlace.below E '' V) :
      P.map (evalAt u) ∣ (twistedNorm (Polynomial.map (adeleMap σ)) (finrank E E')
        (1 + idem V • (X - 1))).map (evalAt u) - X := by
    obtain ⟨v, hv, h_below⟩ := hu
    obtain ⟨i, rfl⟩ := h_surj.exists.1 (FinPlace.exists_gal_comap_eq h_below.symm)
    simp [Finset.prod_range, add_ite, h_unique hv, h_inj.eq_iff, twistedNorm_map_eq_prod,
      adeleMap_gal_pow, Polynomial.map_prod, adeleMap_apply, idem_apply]
  obtain ⟨h_root, h_at⟩ :=
    hμ.isNormRoot_of_one_side (n := n) rfl hμ_loc hV_side h_one h_dvd
  refine ⟨h_root, fun (γ a : Gf E' n) _ ha ↦ ?_⟩
  -- `a` is `γ` at `V` and `1` at `A`
  have h_off : a ∈ trivialOn n A ∧ γ⁻¹ * a ∈ trivialOn n V := by
    -- `↓` makes the membership lemmas fire first
    simp +contextual [↓mem_trivialOn, Units.ext_iff, h_at _ _ ha, ↓mem_image_of_mem,
      hA, otherConjugates]
  obtain ⟨haA_triv, haV_triv⟩ := h_off
  have haA : a ∈ localLevel n A := trivialOn_le_localLevel haA_triv
  have haV : γ⁻¹ * a ∈ localLevel n V := trivialOn_le_localLevel haV_triv
  -- write the degree as a successor, so that `twistedNorm δ` splits off its first factor `δ`
  rw [← Nat.succ_pred_prime hμ.out] at *
  refine ⟨?_, ?_⟩
  · -- first clause: `F γ = F a`, by invariance of `F` under `γ⁻¹ * a`
    obtain ⟨-, hF_right⟩ := hF _ haV
    simp +contextual [← hF_right γ, haA]
  rintro δ rfl hδ_ne
  have hδ : δ ∈ localLevel n A := by
    by_contra h_not
    simp [h_not] at hδ_ne
  -- the conjugates `σ ^ (i + 1) δ` in `twistedNorm δ` are integral at `V`, as `δ` is at `A`
  have h_rest :
      ((List.range (finrank E E').pred).map fun i ↦ (galoisGf σ)^[i + 1] δ).prod ∈
        localLevel n V := by
    refine list_prod_mem (List.forall_mem_map.2 fun i hi u hu ↦ ?_)
    refine atPlace_iterate_galoisGf_mem_localIntGL _ (hδ _ ⟨⟨u, hu, (below_comap _ u).symm⟩, ?_⟩)
    intro h_mem
    exact h_inj.ne (Fin.succ_ne_zero ⟨i, List.mem_range.1 hi⟩) ((h_unique (g := 1) hu).1 h_mem)
  -- second clause, `a⁻¹ * δ ∈ B`: at `A` both factors are integral; at `V` it is `(γ⁻¹ * a)⁻¹`
  -- divided by the product of those conjugates, as `γ` is `δ` times that product
  have h_at_V : a⁻¹ * δ ∈ localLevel n V := by
    simpa [twistedNorm, mul_div_assoc] using div_mem (inv_mem haV) h_rest
  have h_at_A : a⁻¹ * δ ∈ localLevel n A := mul_mem (inv_mem haA) hδ
  exact hB.2 ⟨h_at_V, h_at_A⟩

/-- Let `V` be a set of places of `E'` with at most one place above each place of `E`, such that the
places below `V` include no place together with its conjugate. Let `u` lie in `V` or be conjugate to
a place of `V`, with `E_w → E'_u` onto for the place `w` below `u`. Then the set
`biInvariantPairs E n V` is stable under the Hecke operators at `(w, u)`: this set consists of the
pairs `(f, φ) = (F ∘ baseChangeGf, 1_K * F)`, with `F` bi-invariant at `V` and `K` the group of
elements integral at `otherConjugates E V`, and for every such pair and every `j` the pair
`(T_{w,j} f, T_{u,j} φ)` of Hecke operators for left translation again lies in the set. -/
lemma isHeckeStableAt_biInvariantPairs {V : Set (FinPlace E')}
    (hV_inj : InjOn (FinPlace.below E) V)
    (hV_side : ∀ w ∈ FinPlace.below E '' V, star w ∉ FinPlace.below E '' V)
    (hu_conj : u ∈ V.conjClosure)
    (h_onto : Function.Surjective (locMap (algebraMap E E') (Eq.refl (u.below E)))) :
    IsHeckeStableAt (biInvariantPairs E n V) (u.below E) u := by
  rintro _ ⟨F, hF, rfl⟩ hw_split hu j
  -- an element of `localLevel V` is integral at `u`, which lies in `V` or is conjugate to it
  have h_at_u {k : Gf E' n} (hk : k ∈ localLevel n V) : k.atPlace u ∈ localIntGL n u :=
    hu_conj.elim (hk u) fun h_star ↦ atPlace_star_mem_iff.1 (hk _ h_star)
  have hF_sph : F ∈ sphericalAt leftTranslation u := by
    have hF_left (k : Gf E' n) (hk : k ∈ localLevel n V) (g : Gf E' n) : F (k⁻¹ * g) = F g := by
      obtain ⟨hF_k, -⟩ := hF k hk
      simpa [leftTranslation] using congrFun hF_k g
    simp +contextual [hF_left, mem_localLevel, mem_stdLevel_iff, leftTranslation, funext_iff]
  -- `u` is the only place above `w` in `V` or conjugate to a place of `V`
  have h_only (v : FinPlace E') (hv : v ∈ V.conjClosure) (h_below : v.below E = u.below E) :
      v = u := by
    match hv, hu_conj with
    | .inl hv, .inl huV => exact hV_inj hv huV h_below
    | .inr hv, .inr huV =>
      have h_below_star : (star v).below E = (star u).below E := by
        rw [below_star, below_star, h_below]
      exact star_injective (hV_inj hv huV h_below_star)
    | .inl hv, .inr huV =>
      have h_below_star : (star u).below E = star (v.below E) := by rw [below_star, h_below]
      exact absurd ⟨star u, huV, h_below_star⟩ (hV_side _ ⟨v, hv, rfl⟩)
    | .inr hv, .inl huV =>
      have h_below_star : (star v).below E = star (u.below E) := by rw [below_star, h_below]
      exact absurd ⟨star v, hv, h_below_star⟩ (hV_side _ ⟨u, huV, rfl⟩)
  have h_star_mem {v : FinPlace E'} (hv : v ∈ V) : star v ∈ V.conjClosure := by
    have h_star_star : star (star v) ∈ V := by rwa [star_star]
    exact .inr h_star_star
  refine ⟨heckeSplit leftTranslation hu j F, fun k hk ↦ ⟨?_, fun g ↦ ?_⟩, Prod.ext ?_ ?_⟩
  · obtain ⟨hF_left_k, -⟩ := hF k hk
    rw [← heckeSplit_comm_of_atPlace_mem hu j hF_sph (h_at_u hk), hF_left_k]
  · obtain ⟨-, hF_right_k⟩ := hF k hk
    simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, ← mul_assoc, hF_right_k, leftTranslation]
  · -- the other places above `w` and their conjugates lie outside `V`
    have h_other : supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u}) ≤ trivialOn n V :=
      supportedOn_le_trivialOn fun v hv ↦
        ⟨fun ⟨h_below, h_ne⟩ ↦ h_ne (h_only v (.inl hv) h_below),
          fun ⟨h_below, h_ne⟩ ↦ h_ne (h_only (star v) (h_star_mem hv) h_below)⟩
    have h_fix (k : Gf E' n) (hk : k ∈ supportedOn n (FinPlace.below E ⁻¹' {u.below E} \ {u})) :
        leftTranslation k F = F := (hF k (trivialOn_le_localLevel (h_other hk))).left
    rw [← heckeSplit_comp_baseChangeGf hu hw_split h_onto hF_sph h_fix]
    simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, leftTranslation, funext_iff]
  · -- translations at `u` are trivial at the other conjugates, so they fix the indicator
    have h_away : supportedOn n {u} ≤ trivialOn n (otherConjugates E V) := by
      refine supportedOn_le_trivialOn ?_
      rintro v ⟨⟨v', hv', h_below⟩, hvV⟩
      -- `u` is the only place above `w` in `V` or conjugate to it, and `v' ∈ V` but `v ∉ V`
      have h_ne : v' ≠ v := by
        rintro rfl
        exact hvV hv'
      constructor
      · intro hv_u
        rw [mem_singleton_iff] at hv_u
        have h_below_u : v'.below E = u.below E := by rw [h_below, hv_u]
        exact h_ne ((h_only v' (.inl hv') h_below_u).trans hv_u.symm)
      · intro hv_u
        rw [mem_singleton_iff] at hv_u
        have h_below_star : (star v').below E = u.below E := by
          rw [← hv_u, below_star, below_star, h_below]
        have h_star_eq : star v' = u := h_only (star v') (h_star_mem hv') h_below_star
        exact h_ne (star_injective (h_star_eq.trans hv_u.symm))
    have h_off (g : GL n (LocField u)) : ofSplitPlace hu g ∈ localLevel n (otherConjugates E V) :=
      trivialOn_le_localLevel (h_away (ofSplitPlace_mem_supportedOn hu g))
    simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, Finset.mul_sum, h_off, leftTranslation,
      funext_iff,
      indicator_subgroup_mul_left]

/-- Let `E'/E` be a step for `μ` (`New.IsStep`: `E'` CM, Galois of prime degree over `E`, with
conditions on `μ`), `σ ≠ 1` in `Gal(E'/E)`, and `S` a set of split places of `E` that are matched
(`μ` trivial on `E_w^×`; places above `w` have residue degree 1 and are moved by `σ`). Then some set
of matching pairs of level `B` above `S` contains the indicator of `B` paired with its composition
with `baseChangeGf`, and is Hecke-stable at each `w ∈ S` and at some place above it. Here `B` is the
group of elements integral at the places above `S` and their conjugates. -/
lemma exists_isHeckeStableMatching {μ : (𝔸f E)ˣ →* ℂˣ} (hσ : σ ≠ 1) [hμ : IsStep E' μ]
    {S : Set (FinPlace E)} (h_split : ∀ w ∈ S, w.IsSplit)
    (h_matched : ∀ w ∈ S, IsMatched E' μ w) :
    ∃ St : Set ((Gf E n → ℂ) × (Gf E' n → ℂ)),
      IsHeckeStableMatching σ μ S (localLevel n (placesAbove E' S)) St := by
  classical
  -- Choose a set `V` with one place of `E'` above each pair `{w, star w}` with `w ∈ S`, and
  -- take the bi-invariant pairs at `V`.
  obtain ⟨V, hV, hV_inj, hV_side, hV_conj⟩ := exists_places_above_one_side (E' := E') h_split
  have h_above : placesAbove E' S = placesAbove E' (FinPlace.below E '' V) :=
    congrArg (preimage (FinPlace.below E)) hV_conj
  -- the indicator function of the level at `V` is bi-invariant at `V`
  have h_ind : IsBiInvariantAt V (indicator (localLevel n V) 1 : Gf E' n → ℂ) := by
    simp +contextual [IsBiInvariantAt, indicator, leftTranslation, funext_iff, mul_mem_cancel_left,
      mul_mem_cancel_right]
  refine ⟨biInvariantPairs E n V, ⟨indicator (localLevel n V) 1, h_ind, ?_⟩,
    fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · -- a point from `E` that is integral at `V` is integral at all conjugates
    have h_int (g : Gf E n) (hg : baseChangeGf g ∈ localLevel n V) :
        baseChangeGf g ∈ localLevel n (otherConjugates E V) := by
      rintro u ⟨⟨v, hv, h_below⟩, -⟩
      exact atPlace_baseChangeGf_mem_localIntGL h_below (hg v hv)
    rw [h_above]
    ext g
    · simp +contextual [indicator, mem_localLevel_placesAbove_image, ite_and, h_int]
    · simp [indicator, mem_localLevel_placesAbove_image, ite_and]
  · rw [IsMatchingPairAbove, h_above]
    exact isMatchingPairAbove_of_mem_biInvariantPairs hσ (fun v hv ↦ h_matched _ (hV v hv))
      hV_inj hV_side hx
  · obtain ⟨u, rfl, hu_conj⟩ : ∃ u : FinPlace E', u.below E = w ∧ u ∈ V.conjClosure := by
      obtain ⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩ := hV_conj.le (.inl hw)
      · exact ⟨v, hvw, .inl hv⟩
      · have h_below : (star v).below E = w := by rw [below_star, hvw, star_star]
        have h_star_star : star (star v) ∈ V := by rwa [star_star]
        exact ⟨star v, h_below, .inr h_star_star⟩
    obtain ⟨-, h_over⟩ := h_matched _ hw
    obtain ⟨-, h_moved⟩ := h_over u rfl
    exact ⟨u, rfl, isHeckeStableAt_biInvariantPairs hV_inj hV_side hu_conj
      (locMap_surjective_of_comap_ne h_moved)⟩

end MatchedPlacePairs

end New

end GrhPort8
