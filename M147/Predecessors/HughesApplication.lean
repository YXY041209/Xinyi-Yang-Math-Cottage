module

public import Predecessors.HughesDefs

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
namespace OpenProblems.QEDM147.Brun
open Finset Filter
noncomputable section

/-
单点位置集合与伴向量沿用 Hughes v1.0.0 的 MobBands1017.lean 构造。
原作者 Scott D. Hughes 等，Apache-2.0 许可详见 LICENSE。
本地修改为将实际区间族代入 Dirty.Data 并验证 StartBands。
-/
private def hpositions : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [mem_singleton.mp hz]
    norm_num [Count.Primitive, Count.e1]
  root_mem := mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [mem_singleton.mp hz, mem_singleton.mp hz']
    norm_num [Count.tau, Count.e1]

/-- 将严格递增选取的子族参数装入 Hughes 的数据结构。 -/
def hdata {x k : ℕ} (e : Fin k → Fin (nb x)) : Dirty.Data where
  K := k
  J := 0
  band := fun i => intervalPrimes (width x (e i))
  w := fun i => width x (e i)
  ρ := 0
  Zz := hpositions
  W := { w := fun _ => (0, 1)
         det_one := by
           intro z
           have hz : z.val = Count.e1 := mem_singleton.mp z.property
           rw [hz]
           norm_num [Count.det, Count.e1] }

/-- 区间自身仅含素数，额外的素数过滤保持不变。 -/
theorem hdata_P {x k : ℕ} (e : Fin k → Fin (nb x)) (i : Fin k) :
    Dirty.P (hdata e) i = intervalPrimes (width x (e i)) :=
  filter_eq_self.mpr (fun _ h => (mem_intervalPrimes.mp h).1)

theorem hdata_start {x k : ℕ} (e : Fin k → Fin (nb x)) (he : StrictMono e) (t : ℝ)
    (hw : ∀ i : Fin (nb x), 16 * width x i ≤ Real.log t ^ (31/100 : ℝ)) :
    ThmCof.StartBands (hdata e) 16 (31/100) t (start x) :=
  family_start_bands e he t hw

/-- 所有区间子族在同一实截断范围上同时满足 Hughes 低起点估计的尺度条件。 -/
theorem hdata_scale (C B : ℝ) (hB : 0 < B) :
    ∀ᶠ x : ℕ in atTop, ∀ t : ℝ, Real.sqrt x / 2 ≤ t → t ≤ x →
      C * Real.log (Real.log t) ≤ start x ∧
      start x ≤ Real.log t ^ (1/8 : ℝ) ∧
      (∀ (k : ℕ) (e : Fin k → Fin (nb x)), StrictMono e →
        ThmCof.StartBands (hdata e) 16 (31/100) t (start x)) ∧
      Real.log t ^ B ≤ L x ^ B ∧
      L x ^ B ≤ Real.exp (Real.log t ^ (1-1/8 : ℝ)) := by
  filter_upwards [family_scale C B hB] with x hx
  intro t ht ht'
  obtain ⟨h1,h2,hw,h3,h4⟩ := hx t ht ht'
  exact ⟨h1,h2,fun _ e he => hdata_start e he t hw,h3,h4⟩

#print axioms hdata_P
#print axioms hdata_start
#print axioms hdata_scale
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Finset

/-- 小素数欧拉乘积与 Hughes 的归一化因子相同。 -/
theorem density_inv_eq_cZ (B : ℝ) (x : ℕ) :
    (density (smallPrimes B x))⁻¹ = Rough.cZ (L x ^ B) := by
  unfold density smallPrimes Rough.cZ
  rw [← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
  calc
    _ = (((p : ℝ) - 1) / p)⁻¹ := by rw [sub_div,div_self hp'.ne',one_div]
    _ = _ := by rw [inv_div]

/-- 截断处采用严格不等式，因而当截断值恰好是素数时该素数仍然被筛除。 -/
theorem small_exclusion (B : ℝ) (x m : ℕ) :
    (∀ p ∈ smallPrimes B x, ¬ p ∣ m+1) ↔
      ∀ p ∈ (m+1).primeFactors, L x ^ B < (p : ℝ) := by
  constructor
  · intro h p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hle
    exact h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,(Nat.le_floor_iff' hp'.ne_zero).mpr hle⟩,hp'⟩) hd
  · intro h p hp hd
    obtain ⟨hp',hle⟩ := small_spec hp
    exact not_lt.mpr ((Nat.le_floor_iff' hp'.ne_zero).mp hle)
      (h p (Nat.mem_primeFactors.mpr ⟨hp',hd,Nat.succ_ne_zero _⟩))

theorem diff_eq_Lw (B : ℝ) (x m : ℕ) :
    diff B x m = Cof2.Lw (L x ^ B) (m + 1) - ArithmeticFunction.vonMangoldt (m+1) := by
  unfold diff numerator Cof2.Lw ArcsMS.RZ
  rw [density_inv_eq_cZ]
  by_cases h : ∀ p ∈ smallPrimes B x, ¬ p ∣ m+1
  · rw [ite_eq_left h,ite_eq_left ((small_exclusion B x m).mp h),mul_one]
  · rw [ite_eq_right h,ite_eq_right (mt (small_exclusion B x m).mpr h),mul_zero]

theorem sig_one (a : ℕ) : EngineEnd.sig (fun _ => (1 : ℂ)) a = 1 := by
  simp [EngineEnd.sig]

#print axioms diff_eq_Lw
#print axioms sig_one
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Finset
noncomputable section

/-- 将 Hughes 按 Fin k 枚举的素数元组与区间乘积集合重编号。
不同区间互不相交，因此将乘积取像不会损失重数。 -/
theorem sum_choices {N k : ℕ} (b : Fin N → Finset ℕ) (hp : Amp.PrimeBands b)
    (hd : Amp.DisjointBands b) (T : Finset (Fin N)) (e : Fin k ≃ ↥T) (f : ℕ → ℂ) :
    (∑ a : (i : Fin k) → {p : ℕ // p ∈ (b (e i).val).filter Nat.Prime},
      f (∏ i, (a i).val)) = ∑ n ∈ Amp.A b T, f n := by
  classical
  let D := (i : Fin k) → {p : ℕ // p ∈ (b (e i).val).filter Nat.Prime}
  let g (a : D) (j : Fin N) (hj : j ∈ T) := (a (e.symm ⟨j,hj⟩)).val
  have hg (a : D) : g a ∈ T.pi b := by
    apply mem_pi.mpr
    intro j hj
    have h := (mem_filter.mp (a (e.symm ⟨j,hj⟩)).property).1
    change g a j hj ∈ b (e (e.symm ⟨j,hj⟩)).val at h
    rw [e.apply_symm_apply] at h
    exact h
  let r (v : ∀ j ∈ T, ℕ) (hv : v ∈ T.pi b) : D := fun i =>
    ⟨v (e i).val (e i).property,
      mem_filter.mpr ⟨mem_pi.mp hv _ _, hp _ _ (mem_pi.mp hv _ _)⟩⟩
  unfold Amp.A
  rw [sum_image (Amp.choice_product_injective hp hd)]
  refine sum_bij' (fun a _ => g a) r (fun a _ => hg a)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    funext i
    apply Subtype.ext
    change (a (e.symm (e i))).val = (a i).val
    rw [e.symm_apply_apply]
  · intro v hv
    funext j hj
    exact congrArg (fun z : T => v z.val z.property) (e.apply_symm_apply ⟨j,hj⟩)
  · intro a _
    apply congrArg f
    apply Finset.prod_equiv e (by simp)
    intro i _
    change (a i).val = (a (e.symm (e i))).val
    rw [e.symm_apply_apply]

#print axioms sum_choices
end
end OpenProblems.QEDM147.Brun



namespace OpenProblems.QEDM147.Brun
open Finset Filter Real
noncomputable section

/-- 平移为 −1 时的 Hughes 内和，素数乘积系数取 1。 -/
def shValue (B : ℝ) (x : ℕ) (X : Dirty.Data) (u h : ℕ) :=
  ThmCof.Sh X (EngineEnd.sig (fun _ => (1:ℂ)))
    (fun n => ((ArithmeticFunction.vonMangoldt n - Cof2.Lw (L x ^ B) n : ℝ) : ℂ))
    (-1) ((u : ℝ)/2) h

def shTerm (B : ℝ) (x u h a : ℕ) : ℂ :=
  if u / 2 < a*h+1 ∧ a*h+1 ≤ u then -((diff B x (a*h) : ℝ) : ℂ) else 0

theorem half_open (u n : ℕ) : (u:ℝ)/2 < (n:ℝ) ↔ u / 2 < n := by
  rw [div_lt_iff₀ (by norm_num),Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  norm_cast

theorem cast_shift (B : ℝ) (x u h a : ℕ) :
    (if (u:ℝ) / 2 < (((((a*h : ℕ) : ℤ) - (-1) : ℤ)) : ℝ) ∧
        (((((a*h:ℕ) : ℤ) - (-1) : ℤ)) : ℝ) ≤ 2 * ((u:ℝ) / 2) then
      EngineEnd.sig (fun _ => (1:ℂ)) a *
        ((ArithmeticFunction.vonMangoldt ((((a*h:ℕ):ℤ) - (-1)).toNat) -
          Cof2.Lw (L x ^ B) ((((a*h:ℕ):ℤ) - (-1)).toNat) : ℝ) : ℂ) else 0) =
      shTerm B x u h a := by
  have ht : (((a*h:ℕ) : ℤ) - (-1)) = ((↑(a*h+1 : ℕ)) : ℤ) := by push_cast; ring
  simp only [ht,Int.toNat_natCast,Int.cast_natCast,half_open,show 2 * ((u:ℝ)/2) = u by ring,
    Nat.cast_le, sig_one,one_mul,shTerm,diff_eq_Lw]
  split <;> simp [neg_sub]

theorem scale_bound {t C Z U : ℝ} (hZ : 0 < Z) (hu : 0 ≤ U)
    (ht : t = U/2) (h : Z/4 ≤ Real.log t) :
    C * t * Real.log t ^ (-(3:ℝ)) ≤ 64 * |C| * U / Z ^ 3 := by
  have hl : 0 < Real.log t := by linarith
  rw [Real.rpow_neg hl.le, Real.rpow_ofNat, ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ t))
    (by positivity)).trans ?_
  refine (div_le_div₀ (by positivity : 0 ≤ |C| * U)
    (mul_le_mul_of_nonneg_left (by linarith : t ≤ U) (abs_nonneg C))
    (show 0 < (Z/4)^3 by positivity) (pow_le_pow_left₀ (by positivity) h 3)).trans_eq ?_
  ring

theorem sh_eq (B : ℝ) (x k : ℕ) (T : Finset (Fin (nb x))) (e : Fin k ≃ ↥T) (u h : ℕ) :
    ‖shValue B x (hdata (fun i => (e i).val)) u h‖ =
      |(family k x).inner T (diff B x) (u/2) u h| := by
  classical
  let P := family k x
  let E : Fin k → Fin (nb x) := fun i => (e i).val
  have hv : shValue B x (hdata E) u h = ∑ a ∈ Amp.A P.B T, shTerm B x u h a := by
    rw [← sum_choices P.B P.prime P.disj T e (shTerm B x u h)]
    unfold shValue ThmCof.Sh
    apply Finset.sum_congr rfl
    intro a _
    exact cast_shift B x u h (TypeI.av (X := hdata E) a)
  have hw : (∑ a ∈ Amp.A P.B T, shTerm B x u h a) =
      -((P.inner T (diff B x) (u/2) u h : ℝ) : ℂ) := by
    unfold Bands.inner
    rw [Complex.ofReal_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    unfold shTerm
    split <;> simp
  change ‖shValue B x (hdata E) u h‖ = |P.inner T (diff B x) (u/2) u h|
  rw [hv, hw, norm_neg, Complex.norm_real, Real.norm_eq_abs]

theorem dyadic_of_hughes (H : ThmCof.Low2Body) : DyadicEstimate := by
  classical
  obtain ⟨b,hb⟩ := H 3 (by norm_num)
  obtain ⟨k,hk,F,hF⟩ := hb 16 (1/8) (31/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C,x0,hC⟩ := hF F le_rfl (-1) (by norm_num)
  let B := max 1 b
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B,k,64 * |C|,hB,hk,by positivity,?_⟩
  have ht0 : Tendsto (fun x : ℕ => Real.sqrt x / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  filter_upwards [ht0.eventually_ge_atTop x0, hdata_scale F B hB, family_log_bounds,
    tendsto_L.eventually (eventually_gt_atTop 0), eventually_ge_atTop (1:ℕ)]
    with x hx0 hscale hlog hL hx
  intro u hu hu' T hT
  let t : ℝ := (u:ℝ)/2
  have ht1 : Real.sqrt x / 2 ≤ t := div_le_div_of_nonneg_right hu.le (by norm_num)
  have ht2 : t ≤ x := by
    unfold t
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : u ≤ x*2)
  obtain ⟨hst,hst',hw,hwb,hw'⟩ := hscale t ht1 ht2
  obtain ⟨hl,hl',_⟩ := hlog t ht1 ht2
  have hwb' := (Real.rpow_le_rpow_of_exponent_le hl (show b ≤ B from le_max_right _ _)).trans hwb
  have hcard : T.card = k := (mem_powersetCard.mp hT).2
  let e := T.orderIsoOfFin hcard
  let E : Fin k → Fin (nb x) := fun i => (e i).val
  have he : StrictMono E := fun _ _ hij => e.strictMono hij
  have hd := hC t (hx0.trans ht1) (start x) (hdata E) rfl (fun _ => (1:ℂ)) (L x ^ B)
    hst hst' (hw k E he) (by intro; simp) hwb' hw'
  have hu2 : ⌊2*t⌋₊ = u := by rw [show 2*t = (u:ℝ) by unfold t; ring, Nat.floor_natCast]
  calc
    _ = ∑ h ∈ Icc 1 u, ‖shValue B x (hdata E) u h‖ :=
      sum_congr rfl fun h _ => (sh_eq B x k T e.toEquiv u h).symm
    _ ≤ ∑ h ∈ Icc 1 (⌊2*t⌋₊ + (-1:ℤ).natAbs), ‖shValue B x (hdata E) u h‖ :=
      sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl (by rw [hu2]; exact Nat.le_add_right _ _))
        (by intros; positivity)
    _ ≤ C * t * Real.log t ^ (-(3:ℝ)) := hd
    _ ≤ _ := scale_bound (Z:=L x) (U:=u) hL (by positivity) rfl hl'

theorem claim_of_low2 (H : ThmCof.Low2Body) : Claim :=
  claim_of_dyadic (dyadic_of_hughes H)

#print axioms sh_eq
#print axioms dyadic_of_hughes
#print axioms claim_of_low2
end
end OpenProblems.QEDM147.Brun
