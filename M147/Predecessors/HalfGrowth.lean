module

public import Predecessors.Conclusion

@[expose] public section

set_option backward.privateInPublic true

/-!
只用已经核验的狄利克雷级数、周期和积分估计取得半平面上的粗界。
主特征的估计用到上游 BV Goldbach 收录的 PrimeNumberTheoremAnd 中的 GlobalBound。
-/

namespace M147Inputs

open Complex DirichletCharacter
open scoped LSeries.notation

private theorem zeta_vertical (s : ℂ) (hs : 3 / 4 ≤ s.re) (hs' : s.re ≤ 2)
    (ht : 2 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 7 + 2 * |s.im| := by
  have h : ‖((s.re - 3 / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have he : ((s.re - 3 / 2 : ℝ) : ℂ) + 3 / 2 + I * (s.im : ℂ) = s := by
    push_cast
    rw [sub_add_cancel, mul_comm I, Complex.re_add_im]
  have hb := GlobalBound h ht
  rwa [he] at hb

private theorem euler_factors_le (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 < s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (q : ℝ) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_natCast_cpow_of_pos hp'.pos, Complex.neg_re]
      have hpow := Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ (p : ℝ)) (neg_nonpos.mpr hs.le)
      rw [Real.rpow_zero] at hpow
      linarith
    _ ≤ q := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

/-- 全部特征在指定竖带上均有线性增长界，包括主特征。 -/
theorem vertical_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 3 / 4 ≤ s.re) (hs' : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 100 * (q : ℝ) * (|s.im| + 2) := by
  have hpos : 0 < s.re := by linarith
  rw [mul_assoc, mul_left_comm (100 : ℝ)]
  by_cases hχ : χ = 1
  · subst χ
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
    change ‖LFunctionTrivChar q s‖ ≤ _
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
    exact mul_le_mul (euler_factors_le q s hpos) ((zeta_vertical s hs hs' ht).trans
      (by linarith)) (norm_nonneg _) (Nat.cast_nonneg q)
  · refine (LeanLabBV.PNTPort.DirichletZF.norm_LFunction_le hχ hpos).trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    rw [div_le_iff₀ hpos]
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hpos] at h
    nlinarith [mul_nonneg (show 0 ≤ s.re - 3/4 by linarith) (abs_nonneg s.im)]

/-- 绝对收敛半平面内，用同一个实数级数同时控制 L 函数及其倒数。 -/
theorem right_bounds {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1 / (s.re - 1) ∧
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  refine ⟨?_, (AuditMS.n71 q χ s hs).2⟩
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hs0 : s.re ≠ 0 := by linarith
  calc
    ‖LSeries ↗χ s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
      unfold LSeries
      refine tsum_of_norm_bounded hsum.hasSum ?_
      intro n
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · subst n
        simp [Real.zero_rpow hs0]
      · exact div_le_div_of_nonneg_right (χ.norm_le_one n) (by positivity)
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
      rw [hsum.tsum_eq_zero_add]
      simp [Real.zero_rpow hs0]
    _ ≤ 1 + 1 / (s.re - 1) := FarRight740.zeta_real_le hs

#print axioms vertical_bound
#print axioms right_bounds

end M147Inputs
