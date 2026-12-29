module

public import Predecessors.HughesDefs

@[expose] public section

set_option backward.privateInPublic true

-- 四个原始定义均由 HughesDefs 按 v1.0.0 原文引入，避免与余因子证明重复声明。
#check ArcsZS.FordZeta
#check ArcsMS.FordHurwitz
#check ArcsMS.KhaleZF
#check ArcsMS.SWIK


namespace M147Inputs
open Finset Complex
noncomputable section

/-- Khale 的结论在实部至少为 1 的部分直接由 Mathlib 给出。 -/
theorem nonvanishing_right (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (ht : 10 ≤ |t|) (hs : 1 ≤ σ) :
    DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hn : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    have hz : t = 0 := by simpa using congrArg Complex.im h
    subst t
    norm_num at ht
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hn) (by simpa using hs)

/-- 只剩临界带内的无零区。 -/
def KhaleStrip : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → ∀ σ t : ℝ, 10 ≤ |t| →
    σ < 1 → 1 - 1 / (10.5 * Real.log q + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ →
    DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0

theorem khale_of_strip (H : KhaleStrip) : ArcsMS.KhaleZF := by
  intro q _ χ hq σ t ht hl
  rcases lt_or_ge σ 1 with h | h
  · exact H q χ hq σ t ht h hl
  · exact nonvanishing_right q χ σ t ht h

def chiMu (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)

theorem chiMu_trivial (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 2 ≤ x) :
    ‖chiMu q χ x‖ ≤ x := by
  unfold chiMu
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      rw [norm_mul]
      have hm : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hm
    _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by linarith)

/-- 大模数的 Siegel–Walfisz 型界，常数可以取 1。 -/
theorem sw_large (q : ℕ) (χ : DirichletCharacter ℂ q) (x A : ℝ) (hx : 2 ≤ x)
    (hq : Real.log x ^ A ≤ Real.sqrt q) :
    ‖chiMu q χ x‖ ≤ Real.sqrt q * x * Real.log x ^ (-A) := by
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ x * Real.sqrt q :=
      mul_le_mul (chiMu_trivial q χ x hx) hq (by positivity) (by linarith)
    _ = _ := mul_comm _ _

/-- 仍然需要小模数一致估计。 -/
def SWSmall : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q → χ.IsPrimitive →
    ∀ x : ℝ, 2 ≤ x → Real.sqrt q < Real.log x ^ A →
      ‖chiMu q χ x‖ ≤ C * Real.sqrt q * x * Real.log x ^ (-A)

theorem sw_of_small (H : SWSmall) : ArcsMS.SWIK := by
  intro A hA
  obtain ⟨C,hC⟩ := H A hA
  refine ⟨max C 1, ?_⟩
  intro q χ hq hc x hx
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have mono (c b : ℝ) (h : c ≤ b) :
      c * Real.sqrt q * x * Real.log x ^ (-A) ≤ b * Real.sqrt q * x * Real.log x ^ (-A) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) hx0) (by positivity)
  rcases lt_or_ge (Real.sqrt q) (Real.log x ^ A) with h | h
  · exact (hC q χ hq hc x hx h).trans (mono _ _ (le_max_left _ _))
  · have hb := mono 1 (max C 1) (le_max_right _ _)
    rw [one_mul] at hb
    exact (sw_large q χ x A hx h).trans hb

#print axioms nonvanishing_right
#print axioms khale_of_strip
#print axioms sw_large
#print axioms sw_of_small
end
end M147Inputs


namespace M147Inputs
noncomputable section
open Complex

/-- 去掉首项并除以 s 后的 Hurwitz 级数差项。 -/
def shiftTerm (a : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ((((n : ℂ) + 1 + (a : ℂ)) ^ (-s)) - (((n : ℂ) + 1) ^ (-s))) / s

/-- 实部大于四分之一时，差项有关于 s 的一致可和上界。 -/
theorem shiftTerm_bound (a : ℝ) (ha : 0 ≤ a) (s : ℂ) (hs : 1 / 4 < s.re) (n : ℕ) :
    ‖shiftTerm a s n‖ ≤ a * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
  let f (x : ℝ) := ((n : ℂ) + 1 + x) ^ (-s)
  let df (x : ℝ) := -s * ((n : ℂ) + 1 + x) ^ (-s - 1)
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivWithinAt f (df x) (Set.Icc 0 a) x := by
    intro x hx
    have hp : (n : ℂ) + 1 + x ∈ slitPlane := by
      left
      simp only [add_re, natCast_re, one_re, ofReal_re]
      have := hx.1
      positivity
    have h : HasDerivAt (fun z : ℂ => (n : ℂ) + 1 + z) 1 (x : ℂ) :=
      (hasDerivAt_id' (x : ℂ)).const_add _
    simpa only [f, df, mul_one] using!
      (h.cpow_const (c := -s) hp).comp_ofReal.hasDerivWithinAt (s := Set.Icc 0 a)
  have hb : ∀ x ∈ Set.Ico (0 : ℝ) a, ‖df x‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
    intro x hx
    have hx0 := hx.1
    have h1 : 1 ≤ (n : ℝ) + 1 + x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold df
    rw [norm_mul, norm_neg]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : (n : ℂ) + 1 + x = (((n : ℝ) + 1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, neg_re, one_re]
    refine (Real.rpow_le_rpow_of_exponent_le h1 ?_).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
    linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb a ⟨ha, le_rfl⟩
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (by intro he; subst s; norm_num at hs)
  unfold shiftTerm
  rw [norm_div, div_le_iff₀ hs0]
  simp only [f, ofReal_zero, add_zero, sub_zero] at h
  exact h.trans_eq (by ring)

#print axioms shiftTerm_bound

end
end M147Inputs


namespace M147Inputs
noncomputable section
open Complex

/-- 在绝对收敛半平面，分离 Hurwitz ζ 的首项，再减去黎曼 ζ。 -/
theorem shiftSeries_eq (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    (∑' n : ℕ, shiftTerm a s n) =
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - riemannZeta s - (a : ℂ) ^ (-s)) / s := by
  have hA := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := a) ⟨ha.le, ha'⟩ hs
  have hZ := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 0) ⟨le_rfl, zero_le_one⟩ hs
  rw [← hasSum_nat_add_iff' 1] at hA hZ
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hA
  simp only [Finset.sum_range_one, Nat.cast_zero, ofReal_zero, add_zero,
    zero_cpow (Complex.ne_zero_of_one_lt_re hs), div_zero, sub_zero, Nat.cast_add, Nat.cast_one,
    QuotientAddGroup.mk_zero, HurwitzZeta.hurwitzZeta_zero] at hZ
  rw [sub_right_comm]
  simpa only [shiftTerm, Complex.cpow_neg, one_div] using ((hA.sub hZ).div_const s).tsum_eq

end
end M147Inputs


namespace M147Inputs
noncomputable section
open Complex Filter Set HurwitzZeta
open scoped Topology

private theorem shifted_majorant_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
  have H := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show -(5 / 4 : ℝ) < -1 by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one] using H

private theorem shift_ne_zero (s : ℂ) (hs : 1 / 4 < s.re) : s ≠ 0 := by
  intro h
  subst s
  norm_num at hs

/-- 一致可和的差项使右半平面的等式延拓到实部大于 1/4 的区域。 -/
theorem shiftSeries_extend (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (s : ℂ) (hs : 1 / 4 < s.re) :
    (∑' n : ℕ, shiftTerm a s n) =
      (hurwitzZeta (a : UnitAddCircle) s - riemannZeta s - (a : ℂ) ^ (-s)) / s := by
  let U : Set ℂ := {z | 1 / 4 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun z => ∑' n : ℕ, shiftTerm a z n) U := by
    refine differentiableOn_tsum_of_summable_norm (F := fun n z => shiftTerm a z n)
      (shifted_majorant_summable.mul_left a) ?_ ho (fun n z hz => shiftTerm_bound a ha.le z hz n)
    intro n z hz
    have h₁ : (n : ℂ) + 1 + (a : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [add_re, natCast_re, one_re, ofReal_re, zero_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h₂ : (n : ℂ) + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [add_re, natCast_re, one_re, zero_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have d : DifferentiableAt ℂ (fun z : ℂ => -z) z := differentiableAt_id.neg
    exact (((d.const_cpow (.inl h₁)).sub (d.const_cpow (.inl h₂))).div
      differentiableAt_id (shift_ne_zero z hz)).differentiableWithinAt
  have he : DifferentiableOn ℂ (fun z => (hurwitzZeta (a : UnitAddCircle) z -
      riemannZeta z - (a : ℂ) ^ (-z)) / z) U := by
    have d := differentiable_hurwitzZeta_sub_hurwitzZeta (a : UnitAddCircle) 0
    rw [hurwitzZeta_zero] at d
    intro z hz
    have hn : DifferentiableAt ℂ (fun z : ℂ => -z) z := differentiableAt_id.neg
    have hnz : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    exact (((d z).sub (hn.const_cpow (.inl hnz))).div differentiableAt_id
      (shift_ne_zero z hz)).differentiableWithinAt
  have h₂ : (2 : ℂ) ∈ U := by change 1 / 4 < (2 : ℂ).re; norm_num
  refine (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (he.analyticOnNhd ho) (convex_halfSpace_re_gt _).isPreconnected h₂ ?_ hs
  have hh : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (continuous_re.tendsto 2).eventually (lt_mem_nhds (by norm_num))
  exact hh.mono fun z hz => shiftSeries_eq a ha ha' z hz

/-- 平移量从右侧趋于零时，减去首项的 Hurwitz ζ 收敛到 Riemann ζ。 -/
theorem hurwitz_sub_first_tendsto (s : ℂ) (hs : 1 / 4 < s.re) :
    Tendsto (fun a : ℝ => hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s))
      (𝓝[>] 0) (𝓝 (riemannZeta s)) := by
  let C := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))
  have ht : Tendsto (fun a : ℝ => a * C * ‖s‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using (hi.mul_const C).mul_const ‖s‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun a => norm_nonneg _) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with a ha
  have hb : ‖∑' n : ℕ, shiftTerm a s n‖ ≤ a * C :=
    tsum_of_norm_bounded (shifted_majorant_summable.hasSum.mul_left a)
      (shiftTerm_bound a ha.1.le s hs)
  rw [shiftSeries_extend a ha.1 ha.2 s hs, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (shift_ne_zero s hs))] at hb
  rw [sub_right_comm]
  exact hb

/-- 同一常数下，Ford 的 Hurwitz 估计已经蕴含其 Riemann ζ 估计。 -/
theorem fordZeta_of_hurwitz (H : ArcsMS.FordHurwitz) : ArcsZS.FordZeta := by
  intro σ t ht hσ hσ'
  have hr : 1 / 4 < ((σ : ℂ) + (t : ℂ) * I).re := by
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    linarith
  apply le_of_tendsto (hurwitz_sub_first_tendsto _ hr).norm
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with a ha
  exact H a ha.1 ha.2 σ t ht hσ hσ'

#print axioms shiftSeries_eq
#print axioms shiftSeries_extend
#print axioms hurwitz_sub_first_tendsto
#print axioms fordZeta_of_hurwitz

end
end M147Inputs


namespace M147Inputs
open Complex Filter Set DirichletCharacter
open scoped Topology ComplexConjugate
noncomputable section

/-- 从绝对收敛半平面延拓 L 函数的共轭恒等式。 -/
theorem LFunction_inverse_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : s ≠ 1) :
    LFunction χ⁻¹ s = conj (LFunction χ (conj s)) := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hne : 2 ∈ ({1}ᶜ : Set ℂ) := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := conj ∘ LFunction χ ∘ conj) ?_ ?_ hpc hne ?_ hs
  · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_LFunction _ _ (.inl hz)).differentiableWithinAt
  · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hn : conj z ≠ 1 := by
      intro he
      have hz' : z = 1 := by simpa using congrArg (conj : ℂ → ℂ) he
      exact hz hz'
    exact (differentiableAt_conj_conj_iff.mpr
      (differentiableAt_LFunction χ _ (.inl hn))).differentiableWithinAt
  · have hn : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      (continuous_re.tendsto 2).eventually (lt_mem_nhds (by norm_num))
    refine hn.mono ?_
    intro z hz
    have hzc : 1 < (conj z).re := by simpa using (show 1 < z.re from hz)
    simp only [Function.comp_apply, LFunction_eq_LSeries _ hz, LFunction_eq_LSeries _ hzc,
      LSeries, Complex.conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    have ha : (n : ℂ).arg ≠ Real.pi := by
      have h₀ := Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg (α := ℝ) n)
      rw [ofReal_natCast] at h₀
      exact h₀ ▸ Real.pi_pos.ne
    have hc : conj (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) := MulChar.star_apply' χ _
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hc,
      ← Complex.conj_cpow _ _ ha, map_natCast (starRingEnd ℂ)]

/-- 在正实部且避开极点的区域，升高模数引入的欧拉因子不会产生零点。 -/
theorem LFunction_changeLevel_ne_zero_iff {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (s : ℂ) (hs : s ≠ 1) (hr : 0 < s.re) :
    LFunction (changeLevel hd χ) s ≠ 0 ↔ LFunction χ s ≠ 0 := by
  rw [LFunction_changeLevel hd χ (.inr hs)]
  have hprod : ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) ?_
      rw [Complex.norm_natCast_cpow_of_pos hp'.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt) (by linarith)
    exact sub_ne_zero.mpr (fun he => by rw [← he, norm_one] at hnorm; exact hnorm.false)
  exact ⟨fun h hz => h (by rw [hz, zero_mul]), fun h => mul_ne_zero h hprod⟩

/-- Khale 界的实部下端点。 -/
def khaleLeft (q : ℕ) (t : ℝ) : ℝ :=
  1 - 1 / (10.5 * Real.log q + 61.5 * Real.log t ^ (2 / 3 : ℝ) *
    Real.log (Real.log t) ^ (1 / 3 : ℝ))

private theorem khale_denom_gt_one {q : ℕ} {t : ℝ} (hq : 3 ≤ q) (ht : 10 ≤ t) :
    1 < 10.5 * Real.log q + 61.5 * Real.log t ^ (2 / 3 : ℝ) *
      Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) hq'
  have ht' : 1 < Real.log t := by
    apply (Real.lt_log_iff_exp_lt (by linarith : 0 < t)).2
    linarith [Real.exp_one_lt_d9]
  have ht'' : 0 < Real.log t := by linarith
  have hll := Real.log_pos ht'
  exact lt_add_of_lt_of_nonneg (by linarith [Real.log_three_gt_d9]) (by positivity)

theorem khaleLeft_pos {q : ℕ} {t : ℝ} (hq : 3 ≤ q) (ht : 10 ≤ t) :
    0 < khaleLeft q t := by
  have h := khale_denom_gt_one hq ht
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)

theorem khaleLeft_mono {d q : ℕ} {t : ℝ} (hd : 3 ≤ d) (hq : d ≤ q) (ht : 10 ≤ t) :
    khaleLeft d t ≤ khaleLeft q t := by
  have hlog := Real.log_le_log (show (0 : ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (show (d : ℝ) ≤ q by exact_mod_cast hq)
  unfold khaleLeft
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (zero_lt_one.trans (khale_denom_gt_one hd ht))
  exact add_le_add_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) _

private theorem point_ne_one {σ t : ℝ} (hσ : σ < 1) :
    (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro he
  exact hσ.ne (by simpa using congrArg Complex.re he)

/-- 只保留原始特征和正高度。导子为 1 的情形使用模 3 的端点。 -/
def KhalePrimitivePositive : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ σ t : ℝ, 10 ≤ t → σ < 1 → khaleLeft (max 3 d) t ≤ σ →
      LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0

theorem strip_of_primitive_positive (H : KhalePrimitivePositive) : KhaleStrip := by
  intro q _ χ hq σ t ht hs hl
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hdq : max 3 χ.conductor ≤ q :=
    max_le hq (Nat.le_of_dvd (by omega) χ.conductor_dvd_level)
  have hlow : khaleLeft (max 3 χ.conductor) |t| ≤ σ :=
    (khaleLeft_mono (le_max_left _ _) hdq ht).trans hl
  have hr : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by
    simpa using (khaleLeft_pos hq ht).trans_le (show khaleLeft q |t| ≤ σ from hl)
  have hp := LFunction_changeLevel_ne_zero_iff χ.conductor_dvd_level χ.primitiveCharacter
    _ (point_ne_one hs) hr
  rw [χ.changeLevel_primitiveCharacter] at hp
  apply hp.mpr
  rcases le_total 0 t with ht₀ | ht₀
  · rw [abs_of_nonneg ht₀] at ht hlow
    exact H _ _ χ.primitiveCharacter_isPrimitive σ t ht hs hlow
  · rw [abs_of_nonpos ht₀] at ht hlow
    have h := H _ _ χ.primitiveCharacter_isPrimitive.inv σ (-t) ht hs hlow
    rw [LFunction_inverse_conj _ _ (point_ne_one hs)] at h
    intro hz
    apply h
    simpa using congrArg (conj : ℂ → ℂ) hz

/-- 原始特征模 2 不存在，因为单位群是平凡群。 -/
private theorem not_primitive_mod_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  have hχ : χ = 1 := by
    apply MulChar.ext
    intro u
    have hu : u = 1 := by
      have hcard : Fintype.card (ZMod 2)ˣ = 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_two]
      obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hcard
      exact (ha u).trans (ha 1).symm
    rw [hu, Units.val_one, map_one, map_one]
  rw [hχ, isPrimitive_def, conductor_one]
  decide

/-- 上述原始特征条件完全等价于 Khale 临界带断言。 -/
theorem strip_iff_primitive_positive : KhaleStrip ↔ KhalePrimitivePositive := by
  refine ⟨?_, strip_of_primitive_positive⟩
  intro H d _ χ hχ σ t ht hs hl
  have hab : |t| = t := abs_of_pos (by linarith)
  rcases le_or_gt 3 d with hd | hd
  · apply H d χ hd σ t (by rwa [hab]) hs
    rw [max_eq_right hd] at hl
    rw [hab]
    exact hl
  · have hd₁ : d = 1 := by
      have hn := NeZero.ne d
      have hn₂ : d ≠ 2 := by
        intro he
        subst d
        exact not_primitive_mod_two χ hχ
      omega
    subst d
    have hl' : khaleLeft 3 t ≤ σ := hl
    have h3 := H 3 (changeLevel (one_dvd 3) χ) (by decide) σ t (by rwa [hab]) hs
      (by rw [hab]; exact hl')
    apply (LFunction_changeLevel_ne_zero_iff (one_dvd 3) χ _ (point_ne_one hs) _).mp h3
    simpa using (khaleLeft_pos (le_refl 3) ht).trans_le hl'

/-- 在有界高度和有界模数上，所有特征共享一个非零宽度的无零带。
该定理不给出宽度的数值，因此不能直接替代 Khale 的指定端点。 -/
theorem uniform_compact_strip (Q : ℕ) (T : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ Q →
      ∀ σ t : ℝ, 10 ≤ |t| → |t| ≤ T → 1 - ε ≤ σ →
        LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  let S : Set ℝ := Icc 10 T ∪ Icc (-T) (-10)
  have hc : IsCompact S := isCompact_Icc.union isCompact_Icc
  have ht (t : ℝ) : t ∈ S ↔ 10 ≤ |t| ∧ |t| ≤ T := by
    simp only [S, mem_union, mem_Icc, le_abs, abs_le]
    constructor
    · rintro (⟨a,b⟩ | ⟨a,b⟩)
      · exact ⟨Or.inl a, by constructor <;> linarith⟩
      · exact ⟨Or.inr (by linarith), by constructor <;> linarith⟩
    · rintro ⟨a | a, b,c⟩
      · exact Or.inl ⟨a,c⟩
      · exact Or.inr ⟨b,by linarith⟩
  let f (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I
  have hf : Continuous f := by unfold f; fun_prop
  let V : Set (ℝ × ℝ) := {p | f p ≠ 1 ∧ ∀ q ∈ Iic Q, ∀ [NeZero q]
      (χ : DirichletCharacter ℂ q), LFunction χ (f p) ≠ 0}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    change ∀ᶠ y in 𝓝 p, f y ≠ 1 ∧ ∀ q ∈ Iic Q, ∀ [NeZero q]
      (χ : DirichletCharacter ℂ q), LFunction χ (f y) ≠ 0
    refine (hf.continuousAt.eventually_ne hp.1).and ?_
    apply (eventually_all_finite (finite_Iic Q)).mpr
    intro q hq
    apply eventually_all.mpr
    intro hq₀
    apply eventually_all.mpr
    intro χ
    exact ((differentiableAt_LFunction χ _ (.inl hp.1)).continuousAt.comp
      hf.continuousAt).eventually_ne (hp.2 q hq χ)
  have hline : ({1} : Set ℝ) ×ˢ S ⊆ V := by
    rintro ⟨σ,t⟩ ⟨(hs : σ = 1), ht'⟩
    subst σ
    have ht₀ := ((ht t).mp ht').1
    constructor
    · intro h
      have hz : t = 0 := by simpa [f] using congrArg Complex.im h
      subst t
      norm_num at ht₀
    · intro q hq hq₀ χ
      exact nonvanishing_right q χ 1 t ht₀ le_rfl
  obtain ⟨U,W,hU,_,h₁,hW,huw⟩ :=
    generalized_tube_lemma isCompact_singleton hc hV hline
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU 1 (h₁ rfl)
  refine ⟨r/2, half_pos hr, ?_⟩
  intro q hq χ hqQ σ t ht₁ ht₂ hσ
  rcases lt_or_ge σ 1 with hs | hs
  · have hσU : σ ∈ U := by
      apply hrU
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith : σ - 1 < 0)]
      linarith
    have hp : (σ,t) ∈ V := huw ⟨hσU, hW ((ht t).mpr ⟨ht₁,ht₂⟩)⟩
    exact hp.2 q hqQ χ
  · exact nonvanishing_right q χ σ t ht₁ hs

/-- 导子和高度有界时，对所有充分大的模数，Khale 的指定端点已落在共同无零带内。 -/
theorem khale_bounded_conductor_height (D : ℕ) (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.conductor ≤ D →
      ∀ σ t : ℝ, 10 ≤ |t| → |t| ≤ T → khaleLeft q |t| ≤ σ →
        LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  obtain ⟨ε,hε,hε'⟩ := uniform_compact_strip D T
  have htend : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    htend.eventually (eventually_ge_atTop (1 / ε))] with q hq hl
  intro hq₀ χ hχ σ t ht ht' hs
  rcases lt_or_ge σ 1 with hσ | hσ
  · have hlg : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
    have ht₁ : 1 < Real.log |t| := by
      apply (Real.lt_log_iff_exp_lt (by linarith : 0 < |t|)).2
      linarith [Real.exp_one_lt_d9]
    have ht₂ : 0 < Real.log |t| := by linarith
    have ht₃ := Real.log_pos ht₁
    have hwidth : 1 - ε ≤ khaleLeft q |t| := by
      unfold khaleLeft
      apply sub_le_sub_left
      rw [← one_div_one_div ε]
      apply one_div_le_one_div_of_le (by positivity)
      have he : 1 / ε ≤ Real.log q := hl
      exact le_add_of_le_of_nonneg (by linarith) (by positivity)
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hn := hε' _ χ.primitiveCharacter hχ σ t ht ht' (hwidth.trans hs)
    have hr : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by
      simpa using (khaleLeft_pos hq ht).trans_le hs
    have hp := LFunction_changeLevel_ne_zero_iff χ.conductor_dvd_level χ.primitiveCharacter
      _ (point_ne_one hσ) hr
    rw [χ.changeLevel_primitiveCharacter] at hp
    exact hp.mpr hn
  · exact nonvanishing_right q χ σ t ht hσ

#print axioms khale_bounded_conductor_height
#print axioms strip_iff_primitive_positive
#print axioms uniform_compact_strip
#print axioms LFunction_inverse_conj
#print axioms LFunction_changeLevel_ne_zero_iff
#print axioms strip_of_primitive_positive
end
end M147Inputs


namespace M147Inputs.FordLocal
open Complex Filter Set MeasureTheory HurwitzZeta
open scoped Topology
noncomputable section

/-- 从 n+1 开始的幂函数及其原函数。 -/
def val (a : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1 + (a : ℂ)) ^ (-s)

def prim (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) ^ (1 - s) / (1 - s)

def err (a : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (val a s n - (prim s (n+1) - prim s n)) / s

private theorem point_change (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℂ) (α : ℝ) (hα : 0 < α) (hs : α ≤ s.re) (n : ℕ) :
    ‖val a s n - val 0 s n‖ ≤ ‖s‖ * ((n : ℝ)+1) ^ (-α-1) := by
  let f (x : ℝ) := ((n : ℂ) + 1 + x) ^ (-s)
  let df (x : ℝ) := -s * ((n : ℂ) + 1 + x) ^ (-s - 1)
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivWithinAt f (df x) (Set.Icc 0 a) x := by
    intro x hx
    have hp : (n : ℂ) + 1 + x ∈ slitPlane := by
      left
      simp only [add_re, natCast_re, one_re, ofReal_re]
      have := hx.1
      positivity
    have h : HasDerivAt (fun z : ℂ => (n : ℂ) + 1 + z) 1 (x : ℂ) :=
      (hasDerivAt_id' (x : ℂ)).const_add _
    simpa only [f, df, mul_one] using!
      (h.cpow_const (c := -s) hp).comp_ofReal.hasDerivWithinAt (s := Set.Icc 0 a)
  have hb : ∀ x ∈ Set.Ico (0 : ℝ) a, ‖df x‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-α-1) := by
    intro x hx
    have hx0 := hx.1
    have h1 : 1 ≤ (n : ℝ) + 1 + x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold df
    rw [norm_mul, norm_neg]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : (n : ℂ) + 1 + x = (((n : ℝ) + 1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, neg_re, one_re]
    refine (Real.rpow_le_rpow_of_exponent_le h1 ?_).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
    linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb a ⟨ha, le_rfl⟩
  rw [sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) ha')

private theorem err_bound (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℂ) (ht : 0 < s.im) (α : ℝ) (hα : 0 < α) (hs : α ≤ s.re) (n : ℕ) :
    ‖err a s n‖ ≤ 2 * ((n : ℝ)+1) ^ (-α-1) := by
  let b := (n : ℝ) + 1
  have hb : 0 < b := by unfold b; positivity
  have hle : b ≤ b + 1 := by linarith
  have hn : 0 ∉ uIcc b (b + 1) := by
    rw [uIcc_of_le hle]
    exact fun h => (not_le.mpr hb) h.1
  have hne : -s ≠ -1 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hP : (∫ x : ℝ in b..b+1, (x : ℂ) ^ (-s)) =
      prim s (n + 1) - prim s n := by
    rw [integral_cpow (.inr ⟨hne, hn⟩), show -s + 1 = 1 - s by ring, sub_div]
    simp [prim, b]
  have hI : (∫ x : ℝ in b..b+1, val a s n - (x : ℂ) ^ (-s)) =
      val a s n - (prim s (n+1) - prim s n) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_cpow (.inr hn)), intervalIntegral.integral_const,
      hP, add_sub_cancel_left, one_smul]
  have hbd : ∀ x ∈ uIoc b (b+1), ‖val a s n - (x : ℂ) ^ (-s)‖ ≤
      2 * (‖s‖ * ((n : ℝ)+1) ^ (-α-1)) := by
    intro x hx
    rw [uIoc_of_le hle] at hx
    have hx0 : 0 ≤ x-b := sub_nonneg.mpr hx.1.le
    have hx1 : x-b ≤ 1 := by linarith [hx.2]
    have he : (x : ℂ) ^ (-s) = val (x-b) s n := by
      unfold val b
      push_cast
      rw [add_sub_cancel]
    rw [he, two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (val 0 s n) _).trans
      (add_le_add (point_change a ha ha' s α hα hs n)
        (by rw [norm_sub_rev]; exact point_change _ hx0 hx1 s α hα hs n))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [hI, add_sub_cancel_left, abs_one, mul_one] at h
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (hα.trans_le hs))
  rw [err, norm_div, div_le_iff₀ hs0]
  exact h.trans_eq (by ring)

private theorem shiftedSum (N : ℕ) (α : ℝ) (hα : 0 < α) :
    Summable (fun n : ℕ => ((↑(n+N) : ℝ)+1) ^ (-α-1)) := by
  apply (summable_nat_add_iff (f := fun i : ℕ => ((i : ℝ)+1) ^ (-α-1)) N).mpr
  simpa only [Nat.cast_add, Nat.cast_one] using
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -α-1 < -1 by linarith)))

private theorem err_summable (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℂ) (ht : 0 < s.im) (hs : 0 < s.re) :
    Summable (fun n : ℕ => err a s (n+N)) :=
  ((shiftedSum N s.re hs).mul_left 2).of_norm_bounded
    (fun n => err_bound a ha ha' s ht s.re hs le_rfl (n+N))

private theorem val_sum (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    HasSum (val a s) (hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s)) := by
  have h := hasSum_hurwitzZeta_of_one_lt_re (a := a) ⟨ha.le, ha'⟩ hs
  rw [← hasSum_nat_add_iff' 1] at h
  unfold val
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
    Complex.cpow_neg, one_div] using h

private theorem prim_limit (s : ℂ) (hs : 1 < s.re) (N : ℕ) :
    Tendsto (fun n : ℕ => prim s (n+N)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (↑(n+N) : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
  suffices h' : Tendsto (fun n : ℕ => ((↑(n+N) : ℂ)+1) ^ (1-s)) atTop (𝓝 0) by
    simpa only [zero_div, prim] using h'.div_const (1-s)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine ((tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp h).congr' ?_
  filter_upwards with n
  change ((↑(n+N) : ℝ)+1) ^ (-(s.re-1)) = _
  rw [show (↑(n+N) : ℂ)+1 = (((↑(n+N) : ℝ)+1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, one_re, neg_sub]

private theorem cut_right (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (s : ℂ) (ht : 0 < s.im) (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s) =
      (∑ n ∈ Finset.range N, val a s n) - prim s N +
        s * ∑' n : ℕ, err a s (n+N) := by
  have hs0 : 0 < s.re := by linarith
  have hV := ((hasSum_nat_add_iff' N).mpr (val_sum a ha ha' s hs)).tendsto_sum_nat
  have hE := ((err_summable N a ha.le ha' s ht hs0).hasSum.mul_left s).tendsto_sum_nat
  have hL := hV.sub ((prim_limit s hs N).sub (tendsto_const_nhds (x := prim s N)))
  have hEq : (fun K : ℕ => ∑ n ∈ Finset.range K, s * err a s (n+N)) =
      fun K : ℕ => (∑ n ∈ Finset.range K, val a s (n+N)) - (prim s (K+N) - prim s N) := by
    funext K
    have e : prim s (K+N) - prim s N =
        ∑ n ∈ Finset.range K, (prim s (n+N+1) - prim s (n+N)) := by
      simpa only [zero_add, Nat.add_right_comm _ 1 N] using
        (Finset.sum_range_sub (fun n => prim s (n+N)) K).symm
    rw [e, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact mul_div_cancel₀ _ (ne_zero_of_re_pos hs0)
  rw [hEq] at hE
  have h := tendsto_nhds_unique hL hE
  rw [← h]
  abel

private def zone : Set ℂ := {z | 1/4 < z.re} ∩ {z | 0 < z.im}

private theorem zone_ne (s : ℂ) (hs : s ∈ zone) : s ≠ 1 := by
  have ht : 0 < s.im := hs.2
  intro he
  subst s
  simp at ht

private theorem dVal (a : ℝ) (ha : 0 < a) (n : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun z => val a z n) s := by
  have he : (n : ℂ) + 1 + (a : ℂ) ≠ 0 := by
    apply ne_zero_of_re_pos
    simp only [add_re, natCast_re, one_re, ofReal_re]
    positivity
  exact (differentiableAt_id.neg).const_cpow (.inl he)

private theorem dPrim (n : ℕ) (s : ℂ) (hs : s ∈ zone) :
    DifferentiableAt ℂ (fun z => prim z n) s := by
  have he : (n : ℂ) + 1 ≠ 0 := by
    apply ne_zero_of_re_pos
    simp only [add_re, natCast_re, one_re]
    positivity
  have d : DifferentiableAt ℂ (fun z : ℂ => 1-z) s :=
    (differentiableAt_const _).sub differentiableAt_id
  exact (d.const_cpow (.inl he)).div d (sub_ne_zero.mpr (zone_ne s hs).symm)

/-- Hurwitz ζ 减去首项后的截断公式。 -/
theorem cutoff (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (s : ℂ) (ht : 0 < s.im) (hs : 1 / 4 < s.re) (N : ℕ) :
    hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s) =
      (∑ n ∈ Finset.range N, val a s n) - prim s N +
        s * ∑' n : ℕ, err a s (n+N) := by
  have ho : IsOpen zone := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const continuous_im)
  have hD : DifferentiableOn ℂ (fun z => ∑' n : ℕ, err a z (n+N)) zone := by
    refine differentiableOn_tsum_of_summable_norm (F := fun n z => err a z (n+N))
      ((shiftedSum N (1/4) (by norm_num)).mul_left 2) ?_ ho ?_
    · intro n z hz
      have hr : 1 / 4 < z.re := hz.1
      exact (((dVal a ha _ z).sub ((dPrim _ z hz).sub (dPrim _ z hz))).div
        differentiableAt_id (ne_zero_of_re_pos (by linarith : 0 < z.re))).differentiableWithinAt
    · intro n z hz
      exact err_bound a ha.le ha' z hz.2 _ (by norm_num) (le_of_lt hz.1) _
  have hF : DifferentiableOn ℂ (fun z => hurwitzZeta (a : UnitAddCircle) z -
      (a : ℂ) ^ (-z)) zone := by
    intro z hz
    exact ((differentiableAt_hurwitzZeta _ (zone_ne z hz)).sub
      (differentiableAt_id.neg.const_cpow (.inl (ofReal_ne_zero.mpr ha.ne')))).differentiableWithinAt
  have hG : DifferentiableOn ℂ (fun z =>
      (∑ n ∈ Finset.range N, val a z n) - prim z N +
        z * ∑' n : ℕ, err a z (n+N)) zone := by
    have hsum : DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, val a z n) zone :=
      DifferentiableOn.fun_sum fun n _ z _ => (dVal a ha n z).differentiableWithinAt
    exact (hsum.sub (fun z hz => (dPrim N z hz).differentiableWithinAt)).add
      (differentiableOn_id.mul hD)
  have hp : 2 + I ∈ zone := by norm_num [zone]
  have hc : IsPreconnected zone :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)).isPreconnected
  refine (hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd ho) hc hp ?_ (show s ∈ zone from ⟨hs, ht⟩)
  have hh : ∀ᶠ z : ℂ in 𝓝 (2 + I), 1 < z.re :=
    (continuous_re.tendsto _).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hh, ho.mem_nhds hp] with z hz hz'
  exact cut_right a ha ha' z hz'.2 hz N

private theorem front_bound (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a)
    (s : ℂ) (α : ℝ) (hl : 1 / 2 ≤ α) (hr : α ≤ 18 / 19) (hs : α ≤ s.re) :
    ‖∑ n ∈ Finset.range N, val a s n‖ ≤ 20 * (N : ℝ) ^ (1 - α) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have he : 0 < 1 - α := by linarith
  have hA : AntitoneOn (fun x : ℝ => x ^ (-α)) (Icc (↑(1 : ℕ) : ℝ) (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
  have hu := AntitoneOn.sum_le_integral_Ico hN hA
  rw [integral_rpow (.inl (by linarith)), Nat.cast_one, Real.one_rpow, neg_add_eq_sub] at hu
  have hlower : 1 ≤ (N : ℝ) ^ (1 - α) := Real.one_le_rpow hNr he.le
  have hdiv : ((N : ℝ) ^ (1 - α) - 1) / (1 - α) ≤ 19 * (N : ℝ) ^ (1 - α) := by
    rw [div_le_iff₀ he]
    nlinarith [mul_nonneg (show 0 ≤ 18 / 19 - α by linarith)
      (show 0 ≤ (N : ℝ) ^ (1 - α) by positivity)]
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖val a s n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, (↑(n+1) : ℝ) ^ (-α) := by
      apply Finset.sum_le_sum
      intro n _
      have hp : 1 ≤ (n : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hv : val a s n = (((n : ℝ)+1+a : ℝ) : ℂ) ^ (-s) := by simp [val]
      rw [hv, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, Nat.cast_add_one]
      exact (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hs)).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
    _ ≤ _ := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < N by omega)]
      simp only [zero_add, Nat.cast_one, Real.one_rpow]
      linarith [hu.trans hdiv]

private theorem tail_raw (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℂ) (ht : 0 < s.im) (α : ℝ) (hl : 1 / 2 ≤ α) (hs : α ≤ s.re) :
    ‖∑' n : ℕ, err a s (n+N)‖ ≤ 2 * (2 * (N : ℝ) ^ (-α)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hα : 0 < α := by linarith
  have hA : AntitoneOn (fun x : ℝ => x ^ (-α-1)) (Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hNp.trans_le hx) hxy (by linarith)
  have hi := integrableOn_Ioi_rpow_of_lt (show -α-1 < -1 by linarith) hNp
  have hu := AntitoneOn.tsum_comp_add_le_integral N hA hi
      (fun t ht => Real.rpow_nonneg (hNp.trans ht).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith) hNp, sub_add_cancel, neg_div_neg_eq] at hu
  simp only [Nat.cast_add_one] at hu
  have hdiv : (N : ℝ) ^ (-α) / α ≤ 2 * (N : ℝ) ^ (-α) := by
    rw [div_le_iff₀ hα]
    nlinarith [Real.rpow_nonneg hNp.le (-α)]
  have hbd : ‖∑' n : ℕ, err a s (n+N)‖ ≤
      2 * ∑' n : ℕ, ((↑(n+N) : ℝ)+1) ^ (-α-1) :=
    tsum_of_norm_bounded ((shiftedSum N α hα).hasSum.mul_left 2)
      (fun n => err_bound a ha ha' s ht α hα hs (n+N))
  exact hbd.trans (mul_le_mul_of_nonneg_left (hu.trans hdiv) (by norm_num))

private theorem tail_bound (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℂ) (ht : 0 < s.im) (α : ℝ) (hl : 1 / 2 ≤ α) (hs : α ≤ s.re)
    (hsize : ‖s‖ ≤ 4 * (N : ℝ)) :
    ‖s * ∑' n : ℕ, err a s (n+N)‖ ≤ 16 * (N : ℝ) ^ (1 - α) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  rw [norm_mul]
  refine (mul_le_mul hsize (tail_raw N hN a ha ha' s ht α hl hs)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hNp.ne']
  ring

/-- 对 σ 的任意可选下界 α 使用同一条显式估计。 -/
theorem coarse (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (σ t : ℝ) (ht : 3 ≤ t)
    (hσ' : σ ≤ 1) (α : ℝ) (hl : 1 / 2 ≤ α) (hr : α ≤ 18 / 19) (hs : α ≤ σ) :
    ‖hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ 38 * t ^ (1 - α) := by
  let s := (σ : ℂ) + (t : ℂ) * I
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s.im := by linarith
  have hs1 : 1/4 < s.re := by linarith
  let N := ⌊t⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNt : (N : ℝ) ≤ t := Nat.floor_le ht0.le
  have htN : t < (N : ℝ)+1 := Nat.lt_floor_add_one t
  have hsize : ‖s‖ ≤ 4 * (N : ℝ) := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hre, him, abs_of_nonneg (by linarith : 0 ≤ σ), abs_of_nonneg ht0.le] at h
    linarith
  have hp : ‖prim s N‖ ≤ 2 := by
    have hd : t ≤ ‖1-s‖ := by
      simpa only [sub_im, one_im, him, zero_sub, abs_neg, abs_of_nonneg ht0.le]
        using Complex.abs_im_le_norm (1-s)
    rw [prim, norm_div, div_le_iff₀ (ht0.trans_le hd)]
    rw [show (N : ℂ)+1 = (((N : ℝ)+1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, one_re, hre]
    have hle := Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (N : ℝ)+1) (by linarith : 1-σ ≤ 1)
    rw [Real.rpow_one] at hle
    linarith
  have hfront := front_bound N hN u hu.le s α hl hr (by linarith)
  have htail := tail_bound N hN u hu.le hu' s hs0 α hl (by linarith) hsize
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg N) hNt (by linarith : 0 ≤ 1-α)
  have hone := Real.one_le_rpow (by linarith : 1 ≤ t) (by linarith : 0 ≤ 1-α)
  rw [cutoff u hu hu' s hs0 hs1 N]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

#print axioms cutoff
#print axioms coarse

private theorem ford_exponent (σ : ℝ) (hσ : σ ≤ 18 / 19) :
    1-σ ≤ 4.45 * (1-σ) ^ (3 / 2 : ℝ) := by
  have hx : 0 < 1-σ := by linarith
  have hy : 1 ≤ 4.45 * Real.sqrt (1-σ) := by
    have hh : 0 ≤ Real.sqrt (1-σ) := Real.sqrt_nonneg _
    by_contra! hn
    nlinarith [Real.sq_sqrt hx.le]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hx.ne',
      ← Real.sqrt_eq_rpow, ← mul_assoc]
  exact le_mul_of_one_le_left hx.le hy

private theorem two_thirds_lower {x c : ℝ} (hx : 0 ≤ x) (h : c^3 ≤ x^2) :
    c ≤ x ^ (2/3 : ℝ) := by
  have h3 : (x ^ (2/3 : ℝ)) ^ 3 = x^2 := by
    rw [← Real.rpow_mul_natCast hx, show (2/3 : ℝ) * ↑(3 : ℕ) = ↑(2 : ℕ) by norm_num,
      Real.rpow_natCast]
  by_contra! hh
  exact (not_le.mpr (pow_lt_pow_left₀ hh (by positivity) (by norm_num : (3 : ℕ) ≠ 0)))
    (h.trans_eq h3.symm)

private theorem low_height (t : ℝ) (ht : 3 ≤ t) (hu : Real.log t ≤ 57) :
    t ^ (1 - 18/19 : ℝ) ≤ 2 * Real.log t ^ (2/3 : ℝ) := by
  have hlog : 1 ≤ Real.log t := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) ht]
  have hlog0 : 0 ≤ Real.log t := by linarith
  rw [Real.rpow_def_of_pos (by linarith)]
  have he := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rcases le_or_gt (Real.log t) 9 with h | h
  · have hl := Real.one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 2/3)
    have hh : Real.exp (1 / 2) ≤ 2 := by
      have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.exp_le_exp.mpr (by linarith : Real.log t * (1 - 18/19) ≤ 1/2)).trans
      (by linarith)
  rcases le_or_gt (Real.log t) 38 with h' | h'
  · have hl := two_thirds_lower (c := 4) hlog0 (by nlinarith)
    have hh : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = ↑(2 : ℕ)*1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ h0.le he.le _).trans (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith : Real.log t * (1 - 18/19) ≤ 2)).trans
      (by linarith)
  have hl := two_thirds_lower (c := 11) hlog0 (by nlinarith)
  have hh : Real.exp 3 ≤ 22 := by
    rw [show (3 : ℝ) = ↑(3 : ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ h0.le he.le _).trans (by norm_num)
  exact (Real.exp_le_exp.mpr (by linarith : Real.log t * (1 - 18/19) ≤ 3)).trans
    (by linarith)

/-- 不借助文献假设，覆盖整个左段与所有对数高度不超过 57 的点。 -/
theorem ford_region (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (σ t : ℝ) (ht : 3 ≤ t)
    (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 1) (hr : σ ≤ 18/19 ∨ Real.log t ≤ 57) :
    ‖hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2/3 : ℝ) := by
  have ht1 : 1 ≤ t := by linarith
  have hlog : 1 ≤ Real.log t := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) ht]
  have hp := Real.one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 2/3)
  by_cases hx : σ ≤ 18/19
  · refine (coarse u hu hu' σ t ht hσ' σ hσ hx le_rfl).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hp)
    exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le ht1
      (ford_exponent σ hx)) (by positivity) (by norm_num)
  have hy := low_height t ht (hr.resolve_left hx)
  have hx' : 0 ≤ 1-σ := sub_nonneg.mpr hσ'
  have hpow := Real.one_le_rpow ht1
    (by positivity : (0 : ℝ) ≤ 4.45 * (1-σ) ^ (3/2 : ℝ))
  refine (coarse u hu hu' σ t ht hσ' (18/19) (by norm_num) le_rfl (by linarith)).trans ?_
  have hcoeff : 38 * (2 : ℝ) ≤ 76.2 * t ^ (4.45 * (1-σ) ^ (3/2 : ℝ)) := by linarith
  refine (mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 38)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (by linarith)

/-- 仍需估计的右侧高区。 -/
def HighStrip : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ σ t : ℝ, 3 ≤ t → 57 < Real.log t → 18/19 < σ → σ ≤ 1 →
    ‖hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2/3 : ℝ)

theorem ford_of_high_strip (h : HighStrip) : ArcsMS.FordHurwitz := by
  intro u hu hu' σ t ht hσ hσ'
  by_cases hr : σ ≤ 18/19 ∨ Real.log t ≤ 57
  · exact ford_region u hu hu' σ t ht hσ hσ' hr
  push Not at hr
  exact h u hu hu' σ t ht hr.2 hr.1 hσ'

#print axioms ford_region
#print axioms ford_of_high_strip

/-- 取平方高度为截断点，误差不超过常数 10，且与平移量无关。 -/
theorem square_cutoff (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (σ t : ℝ) (ht : 3 ≤ t)
    (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 1) :
    ‖hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) -
        ∑ n ∈ Finset.range ⌊t^2⌋₊, val u ((σ : ℂ) + (t : ℂ) * I) n‖ ≤ 10 := by
  let s := (σ : ℂ) + (t : ℂ) * I
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s.im := by linarith
  have hs1 : 1/4 < s.re := by linarith
  let N := ⌊t^2⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hNt : (N : ℝ) ≤ t^2 := Nat.floor_le (sq_nonneg _)
  have htN : t^2 < (N : ℝ)+1 := Nat.lt_floor_add_one _
  have hsize : ‖s‖ ≤ 2 * Real.sqrt N := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hre, him, abs_of_nonneg (by linarith : 0 ≤ σ), abs_of_nonneg ht0.le] at h
    have hh : t-1 ≤ Real.sqrt N := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
  have hp : ‖prim s N‖ ≤ 2 := by
    have hd : t ≤ ‖1-s‖ := by
      simpa only [sub_im, one_im, him, zero_sub, abs_neg, abs_of_nonneg ht0.le]
        using Complex.abs_im_le_norm (1-s)
    rw [prim, norm_div, div_le_iff₀ (ht0.trans_le hd)]
    rw [show (N : ℂ)+1 = (((N : ℝ)+1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, one_re, hre]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (N : ℝ)+1)
      (by linarith : 1-σ ≤ 1/2)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2))
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have he : ‖s * ∑' n : ℕ, err u s (n+N)‖ ≤ 8 := by
    rw [norm_mul]
    refine (mul_le_mul hsize (tail_raw N hN u hu.le hu' s hs0 (1/2) le_rfl
      (by linarith)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hNp.le, ← Real.sqrt_eq_rpow]
    have hne := (Real.sqrt_pos.mpr hNp).ne'
    field_simp
    ring
  rw [cutoff u hu hu' s hs0 hs1 N]
  have e (x y z : ℂ) : x-y+z-x = z-y := by abel
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

/-- 高区足以证明有限 Dirichlet 多项式界，常数 75 留出了余项空间。 -/
def FiniteHigh : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ σ t : ℝ, 3 ≤ t → 57 < Real.log t → 18/19 < σ → σ ≤ 1 →
    ‖∑ n ∈ Finset.range ⌊t^2⌋₊, val u ((σ : ℂ) + (t : ℂ) * I) n‖ ≤
      75 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2/3 : ℝ)

theorem ford_of_finite_high (h : FiniteHigh) : ArcsMS.FordHurwitz := by
  apply ford_of_high_strip
  intro u hu hu' σ t ht hlog hs hs'
  have hS := square_cutoff u hu hu' σ t ht (by linarith) hs'
  have hF := h u hu hu' σ t ht hlog hs hs'
  have hx : 0 ≤ 1-σ := sub_nonneg.mpr hs'
  have hpow := Real.one_le_rpow (by linarith : 1 ≤ t)
    (by positivity : (0 : ℝ) ≤ 4.45 * (1-σ) ^ (3/2 : ℝ))
  have hl := two_thirds_lower (c := 10) (by linarith : 0 ≤ Real.log t) (by nlinarith)
  have hm := mul_le_mul hpow hl (by norm_num : (0 : ℝ) ≤ 10) (by linarith)
  refine (norm_le_norm_sub_add _ (∑ n ∈ Finset.range ⌊t^2⌋₊,
    val u ((σ : ℂ) + (t : ℂ) * I) n)).trans ?_
  linarith only [hm, hF, hS]

#print axioms square_cutoff
#print axioms ford_of_finite_high
end
end M147Inputs.FordLocal

namespace M147Inputs.MobiusSW
noncomputable section
open Finset Real
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg)
variable {q : ℕ}


/-- 对非主特征的加权素数定理。与上游 PsiChi.Final 的结论逐定义相同。 -/
def PsiEstimate : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c K : ℝ, 0 < c ∧
    ∀ x : ℝ, 2 ≤ x → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      (N : ℝ) ≤ Real.log x ^ A →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod N)‖ ≤
        K * x * Real.exp (-c * Real.sqrt (Real.log x))

def a (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)

def b (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * χ (n : ZMod q)

def S (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊x⌋₊, a χ n
def P (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊x⌋₊, b χ n
def T (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a χ n * (Real.log n : ℂ)

theorem norm_a (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖a χ n‖ ≤ 1 := by
  unfold a
  rw [norm_mul]
  have h : ‖((moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans h

theorem norm_b (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖b χ n‖ ≤ vonMangoldt n := by
  unfold b
  rw [norm_mul, Complex.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)

theorem norm_S (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) : ‖S χ x‖ ≤ x := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => norm_a χ n)).trans ?_)
  simpa [Nat.card_Icc] using Nat.floor_le hx

theorem mem {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ Icc 1 ⌊x⌋₊ ↔ 1 ≤ n ∧ (n : ℝ) ≤ x := by rw [mem_Icc, Nat.le_floor_iff hx]

theorem mu_log (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.divisorsAntidiagonal, a χ p.1 * b χ p.2 =
      -(a χ n * (Real.log n : ℂ)) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (moebius i : ℝ) * Real.log i)
    (g := fun i => -vonMangoldt i)).mp
    (fun i _ => ArithmeticFunction.sum_moebius_mul_log_eq) n hn
  have h' := congrArg (fun t : ℝ => -(χ (n : ZMod q) * (t : ℂ))) h
  simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast] at h'
  refine Eq.trans ?_ (h'.trans (by unfold a; ring))
  apply sum_congr rfl
  intro p hp
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hp', Nat.cast_mul, map_mul]
  unfold a b
  ring


theorem hyper_sum {R : Type} [AddCommMonoid R] {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 ⌊x / m⌋₊, f m d := by
  rw [← sum_sigma (Icc 1 ⌊x⌋₊) (fun n => n.divisorsAntidiagonal)
    (fun p : Σ _ : ℕ, ℕ × ℕ => f p.2.1 p.2.2)]
  rw [← sum_sigma (Icc 1 ⌊x⌋₊) (fun m : ℕ => Icc 1 ⌊x / m⌋₊)
    (fun p : Σ _ : ℕ, ℕ => f p.1 p.2)]
  refine sum_bij' (fun p _ => ⟨p.2.1,p.2.2⟩) (fun p _ => ⟨p.1 * p.2,(p.1,p.2)⟩)
    ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨n,m,d⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal, mem hx] at hp
    obtain ⟨⟨_,hmd⟩,rfl,hn⟩ := hp
    have hm := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
    have hd := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have h1 : (m : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_mul_of_pos_right m hd)).trans hmd
    simp only [mem_sigma, mem hx, mem (div_nonneg hx hm'.le)]
    exact ⟨⟨hm,h1⟩,hd,(le_div_iff₀ hm').mpr (by rwa [mul_comm, ← Nat.cast_mul])⟩
  · rintro ⟨m,d⟩ hp
    obtain ⟨hm,hd⟩ := mem_sigma.mp hp
    have hm' : 0 < m := (mem_Icc.mp hm).1
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm'
    obtain ⟨hd',hdx⟩ := (mem (div_nonneg hx hm0.le)).mp hd
    have hmpos := Nat.mul_pos hm' hd'
    refine mem_sigma.mpr ⟨(mem hx).mpr ⟨hmpos,?_⟩,Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl,hmpos.ne'⟩⟩
    simpa only [Nat.cast_mul,mul_comm] using (le_div_iff₀ hm0).mp hdx
  · rintro ⟨n,m,d⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    simp only [hp.2.1]

theorem hyper_chi (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    -T χ x = ∑ m ∈ Icc 1 ⌊x⌋₊, a χ m * P χ (x / m) := by
  unfold T P
  simp only [mul_sum, ← sum_neg_distrib]
  rw [← hyper_sum hx (fun m d => a χ m * b χ d)]
  exact sum_congr rfl (fun n hn => (mu_log χ (mem_Icc.mp hn).1).symm)

theorem log_harmonic {x : ℝ} (hx : 1 ≤ x) :
    (∑ i ∈ Icc 1 ⌊x⌋₊, (i : ℝ)⁻¹) ≤ 1 + log x := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_floor_le_one_add_log x hx


/-- 计算所有 n ≤ x 的 log n，得到截断的 Λ(d)/d 和上界。 -/
theorem mangoldt_log_bound {x : ℝ} (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, vonMangoldt d / (d : ℝ)) ≤ 2 * log x := by
  have hx0 : 0 < x := by linarith
  have hh : (∑ d ∈ Icc 1 ⌊x⌋₊, (⌊x / d⌋₊ : ℝ) * vonMangoldt d) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, log n := by
    have h := hyper_sum hx0.le (fun d _ => vonMangoldt d)
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
    refine h.symm.trans (sum_congr rfl ?_)
    intro n _
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => vonMangoldt a),
      ArithmeticFunction.vonMangoldt_sum]
  apply le_of_mul_le_mul_right _ hx0
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, 2 * ((⌊x / d⌋₊ : ℝ) * vonMangoldt d) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,h2⟩ := (mem hx0.le).mp hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have ha : 1 ≤ x / d := (one_le_div hd0).mpr h2
      have hb : (1 : ℝ) ≤ ⌊x / d⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr ha : 1 ≤ ⌊x / d⌋₊)
      have hc : x / d ≤ 2 * (⌊x / d⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / d)]
      convert mul_le_mul_of_nonneg_right hc (vonMangoldt_nonneg (n := d)) using 1 <;> ring
    _ = 2 * ∑ n ∈ Icc 1 ⌊x⌋₊, log n := by rw [← mul_sum, hh]
    _ ≤ 2 * ∑ _n ∈ Icc 1 ⌊x⌋₊, log x := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro n hn
      obtain ⟨hn1,hn2⟩ := (mem hx0.le).mp hn
      exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn2
    _ ≤ _ := by
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [mul_comm (⌊x⌋₊ : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le)
        (mul_nonneg (by norm_num) (Real.log_nonneg hx))


theorem hyper_small (χ : DirichletCharacter ℂ q) {x y : ℝ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) :
    (∑ m ∈ Icc 1 ⌊x⌋₊, a χ m * P χ (min (x / m) y)) =
      ∑ d ∈ Icc 1 ⌊y⌋₊, b χ d * S χ (x / d) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc
    _ = ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 ⌊y⌋₊,
        if (d : ℝ) * m ≤ x then a χ m * b χ d else 0 := by
      apply sum_congr rfl
      intro m hm
      have hm0 : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have e : Icc 1 ⌊min (x / m) y⌋₊ =
          (Icc 1 ⌊y⌋₊).filter (fun d : ℕ => (d : ℝ) * m ≤ x) := by
        ext d
        rw [mem (le_min (div_nonneg hx0 hm0.le) hy0),mem_filter,mem hy0,le_min_iff,
          le_div_iff₀ hm0]
        exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
      rw [P, e, mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      have hd0 : 0 < (d : ℝ) := by linarith
      have e : Icc 1 ⌊x / d⌋₊ =
          (Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (d : ℝ) * m ≤ x) := by
        ext m
        rw [mem (div_nonneg hx0 hd0.le),mem_filter,mem hx0,le_div_iff₀ hd0,mul_comm (m : ℝ)]
        exact ⟨fun h => ⟨⟨h.1,(le_mul_of_one_le_left (Nat.cast_nonneg m) hd1).trans h.2⟩,h.2⟩,
          fun h => ⟨h.1.1,h.2⟩⟩
      rw [S,e,mul_sum,sum_filter]
      exact sum_congr rfl fun m _ => by rw [mul_comm (a χ m)]

theorem hyper_split (χ : DirichletCharacter ℂ q) {x y : ℝ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) :
    -T χ x = (∑ d ∈ Icc 1 ⌊y⌋₊, b χ d * S χ (x / d)) +
      ∑ m ∈ Icc 1 ⌊x⌋₊, a χ m * (P χ (x / m) - P χ (min (x / m) y)) := by
  rw [hyper_chi χ (by linarith), ← hyper_small χ hx hy, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring


def W (x : ℝ) := Real.sqrt (Real.log x)

theorem wnonneg (x : ℝ) : 0 ≤ W x := Real.sqrt_nonneg _

theorem wsq {x : ℝ} (hx : 1 ≤ x) : (W x)^2 = log x := Real.sq_sqrt (Real.log_nonneg hx)

/-- 指数衰减吸收任意固定次数的幂。 -/
theorem exp_poly (k : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    Real.exp (-c * t) * t ^ k ≤ (k.factorial : ℝ) / c ^ k := by
  have h := Real.pow_div_factorial_le_exp (c*t) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

/-- 在 y ≥ exp(√log x) 上使用非主特征素数定理。 -/
theorem psi_tail (H : PsiEstimate) (n : ℕ) (hn : 0 < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ u : ℝ, 2 ≤ u → (q : ℝ) ≤ u ^ (2 * n) →
        ∀ y : ℝ, exp u ≤ y → ‖P χ y‖ * u ^ n ≤ B * y := by
  obtain ⟨c,K,hc,h⟩ := H ((2 * n : ℕ) : ℝ) (by positivity)
  refine ⟨max K 0 * (((2 * n).factorial : ℝ) / c ^ (2 * n)), by
    have := le_max_right K 0
    positivity, ?_⟩
  intro q _ χ hχ u hu hq y hy
  have hu0 : 0 ≤ u := by linarith
  have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp u]
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hu' : u ≤ log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hq' : (q : ℝ) ≤ log y ^ ((2 * n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact hq.trans (pow_le_pow_left₀ hu0 hu' _)
  have h₁ : ‖P χ y‖ ≤ max K 0 * y * exp (-c * W y) :=
    (h y hy2 q χ hχ hq').trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0.le) (exp_pos _).le)
  have h₂ : u ^ n ≤ W y ^ (2 * n) := by
    rw [pow_mul,wsq hy1]
    exact pow_le_pow_left₀ hu0 hu' _
  have hK := le_max_right K 0
  calc
    _ ≤ max K 0 * y * exp (-c * W y) * W y ^ (2 * n) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = max K 0 * y * (exp (-c * W y) * W y ^ (2 * n)) := by ring
    _ ≤ max K 0 * y * (((2 * n).factorial : ℝ) / c ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left (exp_poly _ (wnonneg y) hc) (by positivity)
    _ = _ := by ring


/-- 逐段用 log(i+1)-log i ≤ 1/i，末段截在实数 x。 -/
theorem abel_correction (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖S χ x * (log x : ℂ) - T χ x‖ ≤
      ∑ i ∈ Icc 1 ⌊x⌋₊, ‖S χ i‖ / i := by
  let F (i : ℕ) := log (min x (i : ℝ))
  let c (i : ℕ) := F (i+1) - F i
  have hx0 : 0 ≤ x := by linarith
  have hi (i : ℕ) (hi : i ∈ Icc 1 ⌊x⌋₊) :
      ∑ j ∈ Icc i ⌊x⌋₊, c j = log x - log i := by
    have hi' := (mem_Icc.mp hi).2
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
    simp only [c,sum_range_sub, sub_sub_sub_cancel_right]
    simp only [F,Nat.cast_add,Nat.cast_one,min_eq_left (Nat.lt_floor_add_one x).le,
      min_eq_right ((mem hx0).mp hi).2]
  have hsum : S χ x * (log x : ℂ) - T χ x =
      ∑ j ∈ Icc 1 ⌊x⌋₊, S χ j * (c j : ℂ) := by
    unfold S T
    rw [sum_mul, ← sum_sub_distrib]
    calc
      _ = ∑ i ∈ Icc 1 ⌊x⌋₊, ∑ j ∈ Icc 1 ⌊x⌋₊,
          if i ≤ j then a χ i * (c j : ℂ) else 0 := by
        apply sum_congr rfl
        intro i h
        have h₀ := (mem_Icc.mp h).1
        have e : (Icc 1 ⌊x⌋₊).filter (fun j => i ≤ j) = Icc i ⌊x⌋₊ := by
          ext j
          simp only [mem_filter,mem_Icc]
          omega
        rw [← sum_filter, e, ← mul_sum, ← Complex.ofReal_sum,hi i h,Complex.ofReal_sub,mul_sub]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        have hj' := (mem_Icc.mp hj).2
        have e : (Icc 1 ⌊x⌋₊).filter (fun i => i ≤ j) = Icc 1 j := by
          ext i
          simp only [mem_filter,mem_Icc]
          omega
        rw [← sum_filter, e, ← sum_mul,Nat.floor_natCast]
  rw [hsum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i h
  obtain ⟨h1,h2⟩ := (mem hx0).mp h
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hci : c i = log (min x ((i : ℝ)+1) / i) := by
    simp only [c,F,Nat.cast_add,Nat.cast_one,min_eq_right h2]
    rw [Real.log_div (by positivity) hi0.ne']
  have hi1 : 1 ≤ min x ((i : ℝ)+1) / i := (one_le_div hi0).mpr (le_min h2 (by linarith))
  have hpos : 0 ≤ c i := hci ▸ Real.log_nonneg hi1
  rw [norm_mul,Complex.norm_of_nonneg hpos,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [hci]
  refine (Real.log_le_sub_one_of_pos (by linarith : 0 < min x ((i : ℝ)+1) / i)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hi0,add_mul,inv_mul_cancel₀ hi0.ne',one_mul,add_comm 1]
  exact min_le_right _ _


/-- 双曲线分解的长 Λ 因子部分。 -/
theorem tail_bound (χ : DirichletCharacter ℂ q) {x B : ℝ}
    (hx : 1 ≤ x) (hw : 2 ≤ W x) (hB : 0 ≤ B) (k : ℕ)
    (h : ∀ y : ℝ, exp (W x) ≤ y → ‖P χ y‖ * W x ^ (k+1) ≤ B * y) :
    ‖∑ m ∈ Icc 1 ⌊x⌋₊, a χ m * (P χ (x / m) - P χ (min (x / m) (exp (W x))))‖ * W x ^ k ≤
      4 * B * x * W x := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < W x := by linarith
  have hlog : 1 ≤ log x := by rw [← wsq hx]; nlinarith
  apply le_of_mul_le_mul_right _ hw0
  rw [mul_assoc _ (W x ^ k), ← pow_succ]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ W x ^ (k+1))).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (2 * B * x) * (m : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m _
      rcases le_total (x / m) (exp (W x)) with hm | hm
      · rw [min_eq_left hm,sub_self,mul_zero,norm_zero,zero_mul]
        positivity
      rw [min_eq_right hm, norm_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (norm_a χ m)) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
      rw [add_mul]
      calc
        _ ≤ B * (x / m) + B * exp (W x) := add_le_add (h _ hm) (h _ le_rfl)
        _ ≤ B * (x / m) + B * (x / m) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hB)
        _ = _ := by ring
    _ ≤ 2 * B * x * (1 + log x) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (log_harmonic hx) (by positivity)
    _ ≤ 2 * B * x * (2 * log x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [← wsq hx]; ring

def Growth (χ : DirichletCharacter ℂ q) (C : ℝ) (k : ℕ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ‖S χ x‖ * W x ^ k ≤ C * Real.sqrt q * x

theorem transfer {χ : DirichletCharacter ℂ q} {C : ℝ} {k : ℕ}
    (g : Growth χ C k) {x y : ℝ} (hy : 1 ≤ y) (hy' : log x ≤ 2 * log y) :
    ‖S χ y‖ * W x ^ k ≤ (2^k * C) * Real.sqrt q * y := by
  have hw : W x ≤ 2 * W y := by
    change Real.sqrt (log x) ≤ _
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (wnonneg _),?_⟩
    rw [mul_pow,wsq hy]
    linarith [Real.log_nonneg hy]
  calc
    _ ≤ ‖S χ y‖ * (2 * W y)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wnonneg x) hw _) (norm_nonneg _)
    _ = 2^k * (‖S χ y‖ * W y ^ k) := by rw [mul_pow]; ring
    _ ≤ 2^k * (C * Real.sqrt q * y) := mul_le_mul_of_nonneg_left (g y hy) (by positivity)
    _ = _ := by ring


theorem small_bound {χ : DirichletCharacter ℂ q} {x C : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hw : 2 ≤ W x) (hC : 0 ≤ C) (g : Growth χ C k) :
    ‖∑ d ∈ Icc 1 ⌊exp (W x)⌋₊, b χ d * S χ (x / d)‖ * W x ^ k ≤
      2 * (2^k * C) * Real.sqrt q * x * W x := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < W x := by linarith
  have hy : 1 ≤ exp (W x) := Real.one_le_exp (by linarith)
  have hwx : 2 * W x ≤ log x := by rw [← wsq hx]; nlinarith
  have hxy : exp (W x) ≤ x := (Real.le_log_iff_exp_le hx0).mp (by linarith)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ W x ^ k)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊exp (W x)⌋₊, (2^k * C * Real.sqrt q * x) * (vonMangoldt d / d) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd1,hd2⟩ := (mem (exp_pos (W x)).le).mp hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hdy : 1 ≤ x / d := (one_le_div hd0).mpr (hd2.trans hxy)
      have hlog : log x ≤ 2 * log (x / d) := by
        rw [Real.log_div hx0.ne' hd0.ne']
        linarith [(Real.log_le_iff_le_exp hd0).mpr hd2]
      rw [norm_mul,mul_assoc]
      refine (mul_le_mul (norm_b χ d) (transfer g hdy hlog)
        (by positivity) vonMangoldt_nonneg).trans_eq ?_
      ring
    _ ≤ (2^k * C * Real.sqrt q * x) * (2 * log (exp (W x))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mangoldt_log_bound hy) (by positivity)
    _ = _ := by rw [Real.log_exp]; ring

def cost (k : ℕ) : ℝ := (k.factorial : ℝ) / (1/2 : ℝ)^k

theorem cost_nonneg (k : ℕ) : 0 ≤ cost k := by unfold cost; positivity

theorem lower_cost (k : ℕ) {x : ℝ} (hx : 1 ≤ x) (hw : 2 ≤ W x) :
    W x ^ k ≤ cost k * Real.sqrt x := by
  have hw0 : 0 < W x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : W x ≤ log x := by rw [← wsq hx]; nlinarith
  have h := exp_poly k hw0.le (show (0:ℝ)<1/2 by norm_num)
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (cost_nonneg k))
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr (by linarith)

theorem root_one [NeZero q] : 1 ≤ Real.sqrt q := by
  have h : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  exact (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by simpa using h)


theorem correction_bound [NeZero q] {χ : DirichletCharacter ℂ q} {x C : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hw : 2 ≤ W x) (hC : 0 ≤ C) (g : Growth χ C k) :
    ‖S χ x * (log x : ℂ) - T χ x‖ * W x ^ k ≤
      (2^k * C + cost k) * Real.sqrt q * x * W x := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < W x := by linarith
  have hcost := cost_nonneg k
  have hq : 1 ≤ Real.sqrt q := root_one
  have hroot := Real.sqrt_nonneg x
  let F : ℝ := 2^k * C * Real.sqrt q
  have hF : 0 ≤ F := by unfold F; positivity
  refine (mul_le_mul_of_nonneg_right (abel_correction χ hx) (by positivity : 0 ≤ W x ^ k)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ Icc 1 ⌊x⌋₊, (F + if i ≤ ⌊Real.sqrt x⌋₊ then W x ^ k else 0) := by
      apply sum_le_sum
      intro i hi
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      have hi0 : 0 < (i : ℝ) := by linarith
      by_cases hh : i ≤ ⌊Real.sqrt x⌋₊
      · rw [ite_eq_left hh]
        exact (mul_le_of_le_one_left (by positivity) ((div_le_one hi0).mpr
          (norm_S χ hi0.le))).trans (le_add_of_nonneg_left hF)
      · have hgi : Real.sqrt x ≤ i := (not_le.mp (mt (Nat.le_floor_iff hroot).mpr hh)).le
        have hlog : log x ≤ 2 * log (i : ℝ) := by
          have hz := Real.log_le_log (Real.sqrt_pos.mpr hx0) hgi
          rw [Real.log_sqrt hx0.le] at hz
          linarith
        rw [ite_eq_right hh,add_zero,div_mul_eq_mul_div,div_le_iff₀ hi0]
        exact transfer g hi1 hlog
    _ = (⌊x⌋₊ : ℝ) * F +
        (((Icc 1 ⌊x⌋₊).filter (fun i => i ≤ ⌊Real.sqrt x⌋₊)).card : ℝ) * W x ^ k := by
      rw [sum_add_distrib, ← sum_filter]
      simp [Nat.card_Icc]
    _ ≤ x * F + Real.sqrt x * (cost k * Real.sqrt x) := by
      have hc : ((Icc 1 ⌊x⌋₊).filter (fun i => i ≤ ⌊Real.sqrt x⌋₊)).card ≤ ⌊Real.sqrt x⌋₊ := by
        have he : ((Icc 1 ⌊x⌋₊).filter (fun i => i ≤ ⌊Real.sqrt x⌋₊)) ⊆ Icc 1 ⌊Real.sqrt x⌋₊ :=
          fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
        simpa [Nat.card_Icc] using card_le_card he
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) hF)
        (mul_le_mul ((Nat.cast_le.mpr hc).trans (Nat.floor_le hroot)) (lower_cost k hx hw)
          (by positivity) hroot)
    _ = (2^k * C) * Real.sqrt q * x + cost k * x := by
      unfold F
      rw [← mul_assoc (Real.sqrt x),mul_comm (Real.sqrt x) (cost k),mul_assoc (cost k),
        Real.mul_self_sqrt hx0.le]
      ring
    _ ≤ (2^k * C + cost k) * Real.sqrt q * x := by
      rw [add_mul,add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcost hq) hx0.le)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)


theorem induction_step [NeZero q] {χ : DirichletCharacter ℂ q} {x C B : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hw : 2 ≤ W x) (hC : 0 ≤ C) (g : Growth χ C k)
    (hB : 0 ≤ B) (h : ∀ y : ℝ, exp (W x) ≤ y → ‖P χ y‖ * W x ^ (k+1) ≤ B * y) :
    ‖S χ x‖ * W x ^ (k+1) ≤
      ((2^k * C + cost k) + 2 * (2^k * C) + 4 * B) * Real.sqrt q * x := by
  have hw0 : 0 < W x := by linarith
  have hx0 : 0 < x := by linarith
  have hq : 1 ≤ Real.sqrt q := root_one
  have hT : ‖T χ x‖ * W x ^ k ≤
      2 * (2^k * C) * Real.sqrt q * x * W x + 4 * B * x * W x := by
    rw [← norm_neg (T χ x), hyper_split χ hx (Real.one_le_exp hw0.le)]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (small_bound hx hw hC g) (tail_bound χ hx hw hB k h)
  apply le_of_mul_le_mul_right _ hw0
  calc
    _ = ‖S χ x * (log x : ℂ)‖ * W x ^ k := by
      rw [norm_mul,Complex.norm_of_nonneg (Real.log_nonneg hx),← wsq hx,pow_succ]; ring
    _ ≤ (‖S χ x * (log x : ℂ) - T χ x‖ + ‖T χ x‖) * W x ^ k :=
      mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ _) (by positivity)
    _ ≤ (2^k * C + cost k) * Real.sqrt q * x * W x +
        (2 * (2^k * C) * Real.sqrt q * x * W x + 4 * B * x * W x) := by
      rw [add_mul]
      exact add_le_add (correction_bound hx hw hC g) hT
    _ ≤ (2^k * C + cost k) * Real.sqrt q * x * W x +
        (2 * (2^k * C) * Real.sqrt q * x * W x + 4 * B * x * W x * Real.sqrt q) :=
      add_le_add le_rfl (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hq))
    _ = _ := by ring


/-- 从非主特征的加权素数定理逐次获得半次对数节省。 -/
theorem all_growth (H : PsiEstimate) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      Growth χ C k := by
  induction k with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro q _ χ _ x hx
    rw [pow_zero,mul_one,one_mul]
    have hx0 : 0 ≤ x := by linarith
    exact (norm_S χ hx0).trans (le_mul_of_one_le_left hx0 root_one)
  | succ k ih =>
    obtain ⟨C,hC,g⟩ := ih
    obtain ⟨B,hB,h⟩ := psi_tail H (k+1) (by omega)
    let D := (2^k * C + cost k) + 2 * (2^k * C) + 4 * B
    let E := max (1 : ℝ) (max (2^(k+1)) D)
    have e1 : 1 ≤ E := le_max_left _ _
    have e2 : (2 : ℝ)^(k+1) ≤ E := (le_max_left _ _).trans (le_max_right _ _)
    have e3 : D ≤ E := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨E,by linarith,?_⟩
    intro q _ χ hχ x hx
    have hx0 : 0 ≤ x := by linarith
    have hq : 1 ≤ Real.sqrt q := root_one
    rcases le_total (W x) 2 with hw | hw
    · calc
        _ ≤ x * E := mul_le_mul (norm_S χ hx0)
            ((pow_le_pow_left₀ (wnonneg x) hw _).trans e2) (pow_nonneg (wnonneg x) _) hx0
        _ ≤ _ := by
          rw [mul_comm x]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hq) hx0
    rcases le_total (q : ℝ) (W x ^ (2 * (k+1))) with hsmall | hlarge
    · exact (induction_step hx hw hC (g q χ hχ) hB (h q χ hχ _ hw hsmall)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right e3 (Real.sqrt_nonneg _)) hx0)
    · have hp : W x ^ (k+1) ≤ Real.sqrt q := by
        apply (Real.le_sqrt (pow_nonneg (wnonneg x) _) (Nat.cast_nonneg _)).mpr
        rwa [← pow_mul, Nat.mul_comm (k+1)]
      rw [mul_comm (E * Real.sqrt q)]
      exact mul_le_mul (norm_S χ hx0)
        (hp.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) e1))
        (pow_nonneg (wnonneg x) _) hx0

/-- 保留任意正实指数和标准的模数因子，对全部非主特征成立。 -/
theorem uniform_nonprincipal (H : PsiEstimate) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ x : ℝ, 2 ≤ x →
        ‖S χ x‖ ≤ C * Real.sqrt q * x * Real.log x ^ (-A) := by
  obtain ⟨n,hn⟩ := exists_nat_gt A
  obtain ⟨C,_,hC⟩ := all_growth H (2*n)
  refine ⟨max C 1,?_⟩
  intro q _ χ hχ x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total 1 (log x) with h | h
  · have hr : log x ^ A ≤ W x ^ (2*n) := by
      rw [pow_mul,wsq hx1,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h hn.le
    exact ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans
      (hC q χ hχ x hx1)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hx0)
  · have hr : log x ^ A ≤ 1 := Real.rpow_le_one hl.le h hA.le
    exact ((mul_le_of_le_one_right (norm_nonneg _) hr).trans (norm_S χ hx0)).trans
      (le_mul_of_one_le_left hx0 (one_le_mul_of_one_le_of_one_le (le_max_right _ _) root_one))

#print axioms mu_log
#print axioms hyper_split
#print axioms mangoldt_log_bound
#print axioms all_growth
#print axioms uniform_nonprincipal


end
end M147Inputs.MobiusSW


namespace M147Inputs
open MobiusSW

/-- 模数大于 2 的本原特征必为非主特征。 -/
theorem sw_of_psi (H : MobiusSW.PsiEstimate) : ArcsMS.SWIK := by
  intro A hA
  obtain ⟨C,h⟩ := MobiusSW.uniform_nonprincipal H A hA
  refine ⟨C,?_⟩
  intro q χ hq hχ x hx
  have : NeZero q := ⟨by omega⟩
  have hn : χ ≠ 1 := by
    intro he
    have hh := (DirichletCharacter.isPrimitive_def _).mp hχ
    rw [he,DirichletCharacter.conductor_one] at hh
    omega
  exact h q χ hn x hx

theorem swSmall_of_psi (H : MobiusSW.PsiEstimate) : SWSmall := by
  intro A hA
  obtain ⟨C,h⟩ := sw_of_psi H A hA
  exact ⟨C,fun q χ hq hχ x hx _ => h q χ hq hχ x hx⟩

#print axioms sw_of_psi
#print axioms swSmall_of_psi
end M147Inputs
