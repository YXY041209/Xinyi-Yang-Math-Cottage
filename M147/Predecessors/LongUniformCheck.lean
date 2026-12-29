module

public import Predecessors.Final

@[expose] public section

set_option backward.privateInPublic true

/-! 素数前驱与普通正整数的最大素因子分布，对所有取值在 [0,1] 的函数作一致比较。 -/
namespace OpenProblems.QEDM147
open Finset Filter
noncomputable section
namespace Distribution

def trunc (y : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if y < gpf m then f (gpf m) else 0

def coeffAt (f : ℕ → ℝ) (d : ℕ) : ℝ := minWeight f d.primeFactors

variable {f : ℕ → ℝ}

private theorem coeffBound (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    |coeffAt f d| ≤ 1 := by
  unfold coeffAt minWeight
  split
  · rw [abs_mul, abs_neg, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul]
    exact (abs_of_nonneg (hf _).1).trans_le (hf _).2
  · simp

theorem trunc_eq_sum (y : ℕ) (f : ℕ → ℝ) (n : ℕ) (hy : 1 ≤ y) :
    trunc y f n =
      ∑ s ∈ (above y n).powerset, minWeight f s := by
  have hup : ∀ p ∈ n.primeFactors, p ≤ gpf n := by
    intro p hp
    exact le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)
  by_cases h : y < gpf n
  · have hne : n.primeFactors.Nonempty := by
      by_contra he
      have he' := Finset.not_nonempty_iff_eq_empty.mp he
      simp [gpf, he'] at h
      omega
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ hne id
    have hp' : gpf n = p := by
      have htwo : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      simpa [gpf, he] using (max_eq_right (show 1 ≤ p by omega) : max 1 p = p)
    have hmem : gpf n ∈ above y n :=
      mem_filter.mpr ⟨hp' ▸ hp, h⟩
    rw [sum_minWeight _ _ _ hmem (fun r hr => hup r (mem_filter.mp hr).1)]
    simp [trunc, h]
  · have he : above y n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact h (lt_of_lt_of_le h2 (hup p h1))
    simp [he, trunc, h, minWeight]

theorem trunc_eq_divisor_sum (y : ℕ) (f : ℕ → ℝ) (m x : ℕ) (hy : 1 ≤ y) (hm : 0 < m) (hmx : m ≤ x) :
    trunc y f m = ∑ d ∈ rough y x, if d ∣ m then coeffAt f d else 0 := by
  rw [trunc_eq_sum _ _ _ hy, ← Finset.sum_filter]
  have pf (s : Finset ℕ) (hs : s ∈ (above y m).powerset) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod (fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp ((mem_powerset.mp hs) hp)).1)
  refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hdiv : (∏ p ∈ s, p) ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset s m.primeFactors id
        (fun p hp => (mem_filter.mp (hsub hp)).1)) (Nat.prod_primeFactors_dvd m)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hdiv hm, (Nat.le_of_dvd hm hdiv).trans hmx⟩, ?_⟩, hdiv⟩
    rw [pf s hs]
    exact ⟨rfl, fun p hp => (mem_filter.mp (hsub hp)).2⟩
  · intro d hd
    obtain ⟨hd',hdm⟩ := mem_filter.mp hd
    have hlarge := (mem_filter.mp hd').2.2
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr ⟨Nat.primeFactors_mono hdm hm.ne' hp, hlarge p hp⟩
  · exact pf
  · intro d hd
    exact (mem_filter.mp (mem_filter.mp hd).1).2.1
  · intro s hs
    unfold coeffAt
    rw [pf s hs]

theorem trunc_expansion (y : ℕ) (f : ℕ → ℝ) (x : ℕ) (hy : 1 ≤ y) (w : ℕ → ℝ) :
    weighted x w (trunc y f) =
      ∑ d ∈ rough y x, coeffAt f d * multiples x d w := by
  unfold weighted
  calc
    _ = ∑ m ∈ Icc 1 x, ∑ d ∈ rough y x,
        coeffAt f d * (if d ∣ m then w m else 0) := by
      apply sum_congr rfl
      intro m hm
      rw [trunc_eq_divisor_sum y f m x hy (mem_Icc.mp hm).1
        (mem_Icc.mp hm).2, Finset.mul_sum]
      apply sum_congr rfl
      intro d _
      split <;> simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [multiples, Finset.mul_sum]

theorem trunc_difference (y x : ℕ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (hy : 1 ≤ y) (u v : ℕ → ℝ) :
    |weighted x u (trunc y f) - weighted x v (trunc y f)| ≤
      discrepancy y x u v := by
  rw [trunc_expansion y f x hy u, trunc_expansion y f x hy v,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro d _
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (coeffBound hf d)

private theorem expand_trunc {y : ℕ} (P : Bands y) (hy : 1 ≤ y)
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    P.expand (trunc y f) m = P.mass m * trunc y f m := by
  unfold Bands.mass Bands.expand
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hsel, hd⟩ := Finset.mem_filter.mp hb
  have hb0 := Nat.pos_of_dvd_of_pos hd hm
  have hq0 : 0 < m / b := Nat.div_pos (Nat.le_of_dvd hm hd) hb0
  have hby := selected_small hy P.prime P.small hsel
  have he : gpf m = max (gpf b) (gpf (m / b)) := by
    simpa only [Nat.mul_div_cancel' hd] using gpf_mul hb0 hq0
  rw [mul_one]
  unfold trunc
  rw [he]
  by_cases h : y < gpf (m / b)
  · rw [max_eq_right (hby.trans h.le)]
  · simp [not_lt.mpr (max_le hby (le_of_not_gt h)), h, hby]

private theorem expand_lower {y : ℕ} (P : Bands y) (hy : 1 ≤ y)
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    weighted x w (trunc y f) - P.loss x w ≤ weighted x w (P.expand (trunc y f)) := by
  unfold Bands.loss weighted
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro m hm
  rw [← mul_sub, expand_trunc P hy f m (mem_Icc.mp hm).1]
  apply mul_le_mul_of_nonneg_left _ (hw m)
  have h := P.mass_le_one m
  have ht : trunc y f m ≤ 1 := by unfold trunc; split; exact (hf _).2; norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)]

def ordinaryMean (x : ℕ) (f : ℕ → ℝ) : ℝ :=
  weighted x (uniformWeight x) (fun m => f (gpf m))

def shiftedMean (x : ℕ) (f : ℕ → ℝ) : ℝ :=
  primeAverage x (fun m => f (gpf m))

private theorem expand_upper {y : ℕ} (P : Bands y) (hy : 1 ≤ y)
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    primeAverage x (P.expand (trunc y f)) ≤ shiftedMean x f := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p hp
  have ht := Nat.two_le_of_mem_primesLE hp
  rw [expand_trunc P hy f _ (by omega)]
  unfold trunc
  split
  · exact mul_le_of_le_one_left (hf _).1 (P.mass_le_one _)
  · rw [mul_zero]
    exact (hf _).1

private theorem trunc_lower (y x : ℕ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    ordinaryMean x f - (smoothSet y x).card / (x : ℝ) ≤
      weighted x (uniformWeight x) (trunc y f) := by
  have he : ((smoothSet y x).card : ℝ) / (x : ℝ) =
      ∑ m ∈ Icc 1 x, if gpf m ≤ y then 1 / (x : ℝ) else 0 := by
    have hI : Icc 1 x = Ioc 0 x := by ext i; simp; omega
    rw [hI, ← sum_filter, sum_const, nsmul_eq_mul]
    unfold smoothSet
    ring
  unfold ordinaryMean weighted uniformWeight
  rw [he, ← sum_sub_distrib]
  apply sum_le_sum
  intro m _
  by_cases h : gpf m ≤ y
  · simp only [trunc, if_pos h, if_neg (not_lt.mpr h), mul_zero, sub_nonpos]
    exact mul_le_of_le_one_right (by positivity) (hf _).2
  · simp [trunc,h,lt_of_not_ge h]

private theorem smooth_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ((smoothSet (Brun.cutoff x) x).card : ℝ) / (x : ℝ) ≤ ε := by
  have ht : Tendsto (fun x : ℕ => 1 / Real.log x + 4 *
      (Real.log (Brun.cutoff x) / Real.log x)) atTop (nhds 0) := by
    simpa only [Brun.L, mul_zero, add_zero] using
      ((Brun.tendsto_L.const_div_atTop (1:ℝ)).add (Brun.cutoff_log.const_mul 4))
  filter_upwards [ht.eventually_lt_const hε, Brun.cutoff_large, eventually_gt_atTop (1 : ℕ)]
    with x h hy hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  rw [div_le_iff₀ (by linarith : (0:ℝ) < x)]
  apply le_of_mul_le_mul_right _ hl
  refine (smooth_card_log x (Brun.cutoff x) (by omega) (by omega)).trans ?_
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hl] at h
  exact (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg x)).trans_eq (by ring)

open Brun in
private theorem lower (hc : Cofactor) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc (0 : ℝ) 1) →
      ordinaryMean x f - ε ≤ shiftedMean x f := by
  obtain ⟨B,k,hB,_,h⟩ := hc
  have he : 0 < ε / 4 := by positivity
  filter_upwards [cutoff_large, (sieve_zero hB).eventually_lt_const he,
    (loss_zero hB k).eventually_lt_const he, h _ he, smooth_small _ he]
    with x hy hs hl hb hsm
  intro f hf
  have hy1 : 1 ≤ cutoff x := by omega
  have hb' := hb (trunc (cutoff x) f) (by
    intro n
    unfold trunc
    split
    · rw [abs_of_nonneg (hf _).1]; exact (hf _).2
    · simp)
  have hu := (abs_le.mp (trunc_difference (cutoff x) x hf hy1
    (weight B x) (uniformWeight x))).1
  have hd := expand_lower (family k x) hy1 hf x (weight B x) (weight_nonneg B x)
  have hp := expand_upper (family k x) hy1 hf x
  have ht := trunc_lower (cutoff x) x hf
  linarith only [hs,hl,hb',hu,hd,hp,ht,hsm]

private theorem complement (x : ℕ) (hx : 0 < x) (f : ℕ → ℝ) :
    ordinaryMean x (fun n => 1 - f n) = 1 - ordinaryMean x f ∧
    shiftedMean x (fun n => 1 - f n) ≤ 1 - shiftedMean x f := by
  constructor
  · unfold ordinaryMean weighted uniformWeight
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have he : (Icc 1 x).card = x := by rw [Nat.card_Icc]; omega
    rw [he, mul_one_div, div_self (by positivity)]
  · unfold shiftedMean primeAverage
    rw [sum_sub_distrib, sub_div, sum_const, nsmul_eq_mul,
      Nat.primesLE_card_eq_primeCounting, mul_one]
    by_cases h : (Nat.primeCounting x : ℝ) = 0
    · simp [h]
    · rw [div_self h]

open Brun in
theorem uniform_of_cofactor (hc : Cofactor) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc (0 : ℝ) 1) →
      |shiftedMean x f - ordinaryMean x f| < ε := by
  filter_upwards [lower hc _ (half_pos hε), eventually_gt_atTop (0:ℕ)] with x h hx
  intro f hf
  have h1 := h f hf
  have h2 := h (fun n => 1 - f n) (by
    intro n
    exact ⟨sub_nonneg.mpr (hf n).2, sub_le_self _ (hf n).1⟩)
  obtain ⟨he,hu⟩ := complement x hx f
  rw [he] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- 不引入新的解析前提，沿用 M147 实际证明中的余因子比较。 -/
theorem cofactor : Brun.Cofactor := by
  have hE := AuditEA.n36 AuditHeadline.hbody
    (majBody_of_zbody_invL M147Inputs.zbody_unconditional M147Inputs.inverse_unconditional)
    AuditEngineFinal.vin
  have hr := AuditRO.n7 (muPNT_of_invL M147Inputs.inverse_unconditional)
  exact Brun.cofactor_of_dyadic (Brun.dyadic_of_hughes (Brun.low2_of_cof2
    (AuditC2.cofactor2 hE AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody hr)))

/-- 测试函数可以依赖于 x。特别地可任意选取一组素数，甚至允许随 x 改变。 -/
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc (0 : ℝ) 1) →
      |shiftedMean x f - ordinaryMean x f| < ε :=
  uniform_of_cofactor cofactor ε hε

/-- 普通整数上的密度存在时，平移素数上的密度相同。 -/
theorem transfer {δ : ℝ} (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto (fun x => ordinaryMean x f) atTop (nhds δ)) :
    Tendsto (fun x => shiftedMean x f) atTop (nhds δ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform _ (half_pos hε), Metric.tendsto_nhds.mp h _ (half_pos hε)]
    with x hu ho
  have ht := hu f hf
  rw [← Real.dist_eq] at ht
  exact (dist_triangle _ (ordinaryMean x f) _).trans_lt (by linarith only [ht,ho])

#print axioms cofactor
#print axioms uniform
#print axioms transfer
#check uniform
#check transfer
end Distribution
end
end OpenProblems.QEDM147

namespace OpenProblems.QEDM147.Distribution
open Filter
noncomputable section

def eventGap (x : ℕ) (A : Set ℕ) : ℝ :=
  let f := A.indicator (fun _ => (1 : ℝ))
  |shiftedMean x f - ordinaryMean x f|

def maxFactorTV (x : ℕ) : ℝ := sSup (Set.range (eventGap x))

theorem maxFactorTV_tendsto : Tendsto maxFactorTV atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform _ (half_pos hε)] with x hx
  have hbound : ∀ A : Set ℕ, eventGap x A ≤ ε / 2 := by
    intro A
    refine (hx (A.indicator (fun _ => (1 : ℝ))) ?_).le
    intro n
    by_cases hn : n ∈ A <;> simp [hn]
  have hub : ∀ z ∈ Set.range (eventGap x), z ≤ ε / 2 := by
    rintro z ⟨A, rfl⟩
    exact hbound A
  have hn : 0 ≤ maxFactorTV x := by
    have h0 : 0 ≤ eventGap x ∅ := abs_nonneg _
    exact h0.trans (le_csSup ⟨ε / 2, hub⟩ (Set.mem_range_self (f := eventGap x) ∅))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact lt_of_le_of_lt (csSup_le (Set.range_nonempty _) hub) (half_lt_self hε)

#print axioms maxFactorTV_tendsto
#check maxFactorTV_tendsto
end
end OpenProblems.QEDM147.Distribution
