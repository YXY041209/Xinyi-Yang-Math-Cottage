module

public import Predecessors.Sieve

@[expose] public section

namespace OpenProblems.QEDM147
open Finset
noncomputable section

namespace RoughCount

/-- 对每个无平方因子积 d，把 log d 按全部素因子分配。 -/
theorem rough_log_eq {y x d : ℕ} (hd : d ∈ rough y x) :
    Real.log d = ∑ p ∈ d.primeFactors, Real.log p := by
  have he : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
    rw [← Nat.cast_prod, (mem_filter.mp hd).2.1]
  exact (congrArg Real.log he).symm.trans (Real.log_prod fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- 每一对 (d,p) 唯一对应 (d/p,p)。在后者上放宽限制后按余因子重排。 -/
theorem rough_log_cover (y x : ℕ) (hy : 0 < y) :
    ∑ d ∈ rough y x, Real.log d ≤
      ∑ k ∈ cofactors y x, ∑ p ∈ largePrimes y x k, Real.log p := by
  let s := (rough y x).sigma (fun d => d.primeFactors)
  let t := (cofactors y x).sigma (fun k => largePrimes y x k)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1 / z.2, z.2⟩
  let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1 * z.2, z.2⟩
  have hleft : Set.LeftInvOn g f ↑s := by
    rintro ⟨d,p⟩ h
    have hd : p ∣ d := Nat.dvd_of_mem_primeFactors (mem_sigma.mp h).2
    simp only [g,f,Nat.div_mul_cancel hd]
  have hsub : s.image f ⊆ t := by
    intro z hz
    obtain ⟨⟨d,p⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hp⟩ := mem_sigma.mp h
    obtain ⟨hd',_,hfac⟩ := mem_filter.mp hd
    obtain ⟨hd0,hdx⟩ := mem_Icc.mp hd'
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hyp := hfac p hp
    let k := d / p
    have hk : k * p = d := Nat.div_mul_cancel hpd
    have hkd : k ∣ d := ⟨p,hk.symm⟩
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd hd0
    change (⟨k,p⟩ : Σ _ : ℕ, ℕ) ∈ t
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hk0,(Nat.le_div_iff_mul_le hy).mpr
        ((Nat.mul_le_mul_left k hyp.le).trans (hk.le.trans hdx))⟩,?_⟩
      exact fun r hr => hfac r (Nat.primeFactors_mono hkd (show 0 < d from hd0).ne' hr)
    · refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hk0).mpr ?_,
        Nat.prime_of_mem_primeFactors hp⟩,hyp⟩
      change p * k ≤ x
      rw [mul_comm p,hk]
      exact hdx
  calc
    _ = ∑ z ∈ s.image f, Real.log z.2 := by
      rw [sum_image hleft.injOn]
      unfold s
      rw [sum_sigma]
      exact sum_congr rfl fun _ hd => rough_log_eq hd
    _ ≤ ∑ z ∈ t, Real.log z.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.log_natCast_nonneg _)
    _ = _ := by unfold t; rw [sum_sigma]

theorem rough_log_bound (y x : ℕ) (hy : 2 ≤ y) :
    (∑ d ∈ rough y x, Real.log d) * Real.log y ≤ 2 * (x : ℝ) * (1 + Real.log x) := by
  have hy0 : 0 < y := by omega
  have hl : 0 ≤ Real.log y := Real.log_natCast_nonneg y
  have h4 : Real.log 4 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have htheta (k : ℕ) :
      ∑ p ∈ largePrimes y x k, Real.log p ≤ 2 * (x : ℝ) * (k : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ p ∈ (x / k).primesLE, Real.log p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p _ _ => Real.log_natCast_nonneg p)
      _ = Chebyshev.theta (x / (k : ℝ)) := by
        rw [Chebyshev.theta_eq_sum_primesLE,Nat.floor_div_natCast,Nat.floor_natCast]
      _ ≤ Real.log 4 * (x / (k : ℝ)) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ 2 * (x / (k : ℝ)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (∑ k ∈ cofactors y x, 2 * (x : ℝ) * (k : ℝ)⁻¹) * Real.log y :=
      mul_le_mul_of_nonneg_right
        ((rough_log_cover y x hy0).trans (sum_le_sum (fun k _ => htheta k))) hl
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc (2 * (x : ℝ))]
      exact mul_le_mul_of_nonneg_left (harmonic_bound y x hy0) (by positivity)

end RoughCount

/-- 对 √x 以下直接计数，对 √x 以上利用 log d ≥ log x / 2。 -/
theorem rough_sharp_eight (y x : ℕ) (hy : 2 ≤ y) (hx : 3 ≤ x) :
    ((rough y x).card : ℝ) ≤ Real.sqrt x + 8 * (x : ℝ) / Real.log y := by
  let small (d : ℕ) := (d : ℝ) ≤ Real.sqrt x
  let lo := (rough y x).filter small
  let hi := (rough y x).filter (fun d => ¬ small d)
  have hpart : ((rough y x).card : ℝ) = lo.card + (hi.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := rough y x) small).symm
  have hlo : (lo.card : ℝ) ≤ Real.sqrt x := by
    have hsub : lo ⊆ Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro d hd
      obtain ⟨hd,hle⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,Nat.le_floor hle⟩
    have hc : lo.card ≤ ⌊Real.sqrt x⌋₊ := by simpa [Nat.card_Icc] using card_le_card hsub
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hly : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hlx : 1 < Real.log x := by
    have hn : (3 : ℝ) ≤ x := by exact_mod_cast hx
    linarith [Real.log_three_gt_d9,Real.log_le_log (by norm_num) hn]
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hhi : (hi.card : ℝ) * (Real.log x / 2) ≤ ∑ d ∈ rough y x, Real.log d := by
    calc
      _ = ∑ _d ∈ hi, Real.log x / 2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ d ∈ hi, Real.log d := by
        apply sum_le_sum
        intro d hd
        have he : Real.sqrt x < (d : ℝ) := not_le.mp (mem_filter.mp hd).2
        rw [← Real.log_sqrt hx0.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hx0) he.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun d _ _ => Real.log_natCast_nonneg d)
  rw [hpart]
  refine add_le_add hlo ((le_div_iff₀ hly).mpr ?_)
  apply le_of_mul_le_mul_right _ (show 0 < Real.log x by linarith)
  have hh := (mul_le_mul_of_nonneg_right hhi hly.le).trans
    (RoughCount.rough_log_bound y x hy)
  linarith only [hh, mul_le_mul_of_nonneg_left hlx.le hx0.le]

theorem rough_sharp (y x : ℕ) (hy : 2 ≤ y) (hx : 3 ≤ x) :
    ((rough y x).card : ℝ) ≤ Real.sqrt x + 16 * (x : ℝ) / Real.log y := by
  refine (rough_sharp_eight y x hy hx).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (8 : ℝ) ≤ 16) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)

/-- 消去平方根余项。x 至多为 y 时只能出现 1。
其余情形下 log y ≤ log x ≤ 2√x。该版本可直接用于余因子调和求和。 -/
theorem rough_sharp_all (y x : ℕ) (hy : 2 ≤ y) :
    ((rough y x).card : ℝ) ≤ 1 + 10 * (x : ℝ) / Real.log y := by
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  rcases le_or_gt x y with hxy | hxy
  · have hs : rough y x ⊆ {1} := by
      intro d hd
      obtain ⟨hi,_,h⟩ := mem_filter.mp hd
      obtain ⟨hd₀,hdx⟩ := mem_Icc.mp hi
      apply mem_singleton.mpr
      by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      have hgt := h p (hp.mem_primeFactors hpd (by omega))
      exact (not_le.mpr hgt) (((Nat.le_of_dvd hd₀ hpd).trans hdx).trans hxy)
    have hc : (rough y x).card ≤ 1 := by simpa using card_le_card hs
    exact (show ((rough y x).card : ℝ) ≤ 1 by exact_mod_cast hc).trans
      (le_add_of_nonneg_right (by positivity))
  have hx : 3 ≤ x := by omega
  have hx₀ : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxy' : Real.log y ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) (by exact_mod_cast hxy.le)
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx₀)
  rw [Real.log_sqrt hx₀.le] at hs
  have hly : Real.log y ≤ 2 * Real.sqrt x := by linarith
  have hm := mul_le_mul_of_nonneg_left hly (Real.sqrt_nonneg x)
  have hsq : Real.sqrt x ≤ 2 * (x : ℝ) / Real.log y := by
    rw [le_div_iff₀ hl]
    nlinarith only [hm, Real.sq_sqrt hx₀.le]
  refine (rough_sharp_eight y x hy hx).trans
    ((add_le_add hsq le_rfl).trans ?_)
  rw [← add_div, ← add_mul, show (2 : ℝ) + 8 = 10 by norm_num]
  exact le_add_of_nonneg_left zero_le_one


/-- 大除数转成小余因子后的调和求和界。 -/
theorem RoughCount.pair_sharp (y x T : ℕ) (hy : 2 ≤ y) :
    (↑(∑ k ∈ Icc 1 T, (rough y (x / k)).card) : ℝ) ≤
      T + 10 * (x : ℝ) / Real.log y * (1 + Real.log T) := by
  have hlog := Real.log_natCast_nonneg y
  have ht : ∑ k ∈ Icc 1 T, (k : ℝ)⁻¹ ≤ 1 + Real.log T := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log T
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ k ∈ Icc 1 T, (1 + 10 * (x : ℝ) / Real.log y * (k : ℝ)⁻¹) := by
      apply sum_le_sum
      intro k _
      refine (rough_sharp_all y (x / k) hy).trans (add_le_add le_rfl ?_)
      have ha : ((x / k : ℕ) : ℝ) ≤ x / (k : ℝ) := Nat.cast_div_le
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 10)) hlog).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      simpa [Nat.card_Icc] using add_le_add (le_rfl : (T : ℝ) ≤ T)
        (mul_le_mul_of_nonneg_left ht (show 0 ≤ 10 * (x : ℝ) / Real.log y by positivity))

#print axioms RoughCount.pair_sharp
#print axioms rough_sharp_all
#print axioms RoughCount.rough_log_bound
#print axioms rough_sharp_eight
#print axioms rough_sharp
end
end OpenProblems.QEDM147



namespace OpenProblems.QEDM147.Brun
open Filter
noncomputable section

/-- 适用于较低素因子截断值的筛误差。 -/
def lowTotal (y x T r : ℕ) (s : Finset ℕ) : ℝ :=
  (↑(x / T) : ℝ) * lossA s r x + lossE s r * (1 + Real.log x) +
    (T + 10 * (x : ℝ) / Real.log y * (1 + Real.log T)) * ((density s)⁻¹ / x)

/-- 这里 L = log x。 -/
def LowParameters (y x T r : ℕ) (s : Finset ℕ) : Prop :=
  let L := Real.log x
  0 < density s ∧ (density s)⁻¹ ≤ L ^ (1 / 40 : ℝ) ∧
  0 ≤ major s ∧ major s ≤ L ^ (1 / 20 : ℝ) ∧
  L^2 ≤ (T : ℝ) ∧ (T : ℝ) ≤ Real.sqrt x ∧
  Real.log T ≤ L ^ (1 / 40 : ℝ) ∧
  ((s.card : ℝ) + 1)^r ≤ Real.sqrt T ∧
  L ^ 3 ≤ (2 : ℝ)^r ∧ L ^ (1 / 10 : ℝ) ≤ Real.log y

set_option maxRecDepth 4096 in
private theorem low_powers {X z V A D C M U P Q : ℝ}
    (hz : 1 ≤ z) (hX : 0 < X) (hV : 0 < V)
    (hD : 0 < D) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (ha : A ≤ X / V) (hd : D ≤ z) (hc : C ≤ Real.sqrt V)
    (hm : M ≤ z^2) (hu : z^120 ≤ U) (hp : P ≤ z) (hq : z^4 ≤ Q)
    (hv : z^40 ≤ Real.sqrt V) (hx : V^2 ≤ X) :
    A * (C * (D / X)) + M / U * D * (1 + z^40) +
      (V + 10 * X / Q * (1 + P)) * (D / X) ≤ 24 / z^2 := by
  have hz0 : 0 < z := by linarith
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hL : 1 + z^40 ≤ 2 * z^40 := by linarith [one_le_pow₀ hz (n := 40)]
  have hP' : 1 + P ≤ 2 * z := by linarith
  have hz3 : z^3 ≤ Real.sqrt V :=
    (pow_le_pow_right₀ hz (show 3 ≤ (40 : ℕ) by decide)).trans hv
  have hv1 : 1 ≤ Real.sqrt V := (one_le_pow₀ hz (n := 3)).trans hz3
  have h1 : A * (C * (D / X)) ≤ 1 / z^2 := by
    calc
      _ ≤ (X / V) * (Real.sqrt V * (z / X)) := by gcongr
      _ = z / Real.sqrt V := by
        have hs : 0 < Real.sqrt V := by linarith
        field_simp
        rw [Real.sq_sqrt hV.le]
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
        exact hz3
  have h2 : M / U * D * (1 + z^40) ≤ 2 / z^2 := by
    calc
      _ ≤ z^2 / z^120 * z * (2 * z^40) :=
        mul_le_mul (mul_le_mul (div_le_div₀ (by positivity : 0 ≤ z^2) hm
          (by positivity : 0 < z^120) hu) hd hD.le (by positivity)) hL
          (by positivity) (by positivity)
      _ = 2 / z^77 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hz (by decide))
  have h3 : V * (D / X) ≤ 1 / z^2 := by
    have hv' : z^3 ≤ V := hz3.trans
      ((le_mul_of_one_le_right (Real.sqrt_nonneg _) hv1).trans_eq (Real.mul_self_sqrt hV.le))
    calc
      _ ≤ V * (z / V^2) := by gcongr
      _ = z / V := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ hV (by positivity),one_mul,← pow_succ']
        exact hv'
  have h4 : 10 * X / Q * (1 + P) * (D / X) ≤ 20 / z^2 := by
    calc
      _ ≤ 10 * X / z^4 * (2 * z) * (z / X) := by gcongr
      _ = _ := by field_simp; norm_num
  rw [add_mul V]
  exact (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by ring)

/-- 采用四十分之一次幂为单位，最后一个尾项节省两次幂。 -/
theorem lowTotal_bound {y x T r : ℕ} {s : Finset ℕ} (hx : 0 < x)
    (hL : 1 ≤ Real.log x) (h : LowParameters y x T r s) :
    0 ≤ lowTotal y x T r s ∧ lowTotal y x T r s ≤ 24 / Real.log x ^ (1 / 20 : ℝ) := by
  obtain ⟨hD,hd,hM,hm,hT,ht,hp,hc,hu,hq⟩ := h
  have hl : 0 < Real.log x := by linarith
  have hV : (1 : ℝ) ≤ T := (one_le_pow₀ hL).trans hT
  have hV0 : (0 : ℝ) < T := by linarith
  have hP := Real.log_nonneg hV
  have hX : (0 : ℝ) < x := by positivity
  have ha : ((x / T : ℕ) : ℝ) ≤ (x : ℝ) / T :=
    (le_div_iff₀ hV0).mpr (by exact_mod_cast Nat.div_mul_le_self x T)
  let z := Real.log x ^ (1 / 40 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hL (by norm_num)
  have p (n : ℕ) : z ^ n = Real.log x ^ ((1 / 40 : ℝ) * n) :=
    (Real.rpow_mul_natCast hl.le _ _).symm
  have e40 : z^40 = Real.log x := by rw [p]; norm_num
  have e2 : z^2 = Real.log x ^ (1 / 20 : ℝ) := by
    rw [p,show (1 / 40 : ℝ) * ↑(2 : ℕ) = 1/20 by norm_num]
  have hm' : major s ≤ z^2 := e2.symm ▸ hm
  have hq' : z^4 ≤ Real.log y := by
    rw [p,show (1 / 40 : ℝ) * ↑(4 : ℕ) = 1/10 by norm_num]
    exact hq
  have hu' : z^120 ≤ (2 : ℝ)^r := by rw [show 120 = 40 * 3 by decide,pow_mul,e40]; exact hu
  have hv' : z^40 ≤ Real.sqrt T := by rw [e40]; exact (Real.le_sqrt hl.le hV0.le).mpr hT
  have ht' : (T : ℝ)^2 ≤ x := (Real.le_sqrt hV0.le hX.le).mp ht
  have hQ : 0 ≤ Real.log y := (show 0 ≤ z^4 by positivity).trans hq'
  unfold lowTotal lossA lossE
  constructor
  · positivity
  have h' := low_powers hz hX hV0
    (inv_pos.mpr hD) (show 0 ≤ ((s.card : ℝ) + 1)^r by positivity)
    hP ha hd hc hm' hu' hp hq' hv' ht'
  rw [e40,e2] at h'
  exact h'
/-- 参数满足上述增长条件时，总筛误差趋于零。 -/
theorem lowTotal_tendsto (Y T r : ℕ → ℕ) (s : ℕ → Finset ℕ)
    (h : ∀ᶠ x in atTop, LowParameters (Y x) x (T x) (r x) (s x)) :
    Tendsto (fun x => lowTotal (Y x) x (T x) (r x) (s x)) atTop (nhds 0) := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun x : ℕ => 24 / Real.log x ^ (1 / 20 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 20)).comp hl)
  have hm := ((eventually_gt_atTop (0 : ℕ)).and ((hl.eventually_ge_atTop 1).and h)).mono
    (fun _ hx => lowTotal_bound hx.1 hx.2.1 hx.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (hm.mono fun _ hx => hx.1) (hm.mono fun _ hx => hx.2)

#print axioms lowTotal_bound
#print axioms lowTotal_tendsto
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Real Filter Finset
noncomputable section

def shortLevel (x : ℕ) := ⌈Real.exp ((L x) ^ (1/40 : ℝ) / 2)⌉₊
def lowCut (x : ℕ) := ⌈Real.exp ((L x) ^ (1/10 : ℝ))⌉₊

theorem shortLevel_bounds :
    ∀ᶠ x in atTop, (L x)^2 ≤ (shortLevel x : ℝ) ∧
      (shortLevel x : ℝ) ≤ Real.sqrt x ∧
      Real.log (shortLevel x) ≤ (L x)^(1/40 : ℝ) ∧
      (L x)^(1/40 : ℝ) / 2 ≤ Real.log (shortLevel x) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 4),
    ((tendsto_rpow_atTop (show (0:ℝ)<1/40 by norm_num)).comp tendsto_L).eventually
      (eventually_ge_atTop 2),
    log_power_small 4 1 (show (0:ℝ) < 1/40 by norm_num),
    eventually_gt_atTop (0:ℕ)] with x hx hl hlog hx0
  change 2 ≤ (L x)^(1/40:ℝ) at hl
  rw [pow_one] at hlog
  have hp : 0 < L x := by linarith
  have hlev : 0 < (shortLevel x : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have hb : (L x)^(1/40:ℝ)/2 ≤ Real.log (shortLevel x) ∧
      Real.log (shortLevel x) ≤ (L x)^(1/40:ℝ)/2 + 1 := ceil_exp_log (by positivity)
  have hu : Real.log (shortLevel x) ≤ (L x)^(1/40:ℝ) := by linarith
  refine ⟨?_,?_,hu,hb.1⟩
  · apply (Real.log_le_log_iff (by positivity) hlev).mp
    rw [Real.log_pow]
    push_cast
    linarith
  · apply (Real.log_le_log_iff hlev (by positivity)).mp
    rw [Real.log_sqrt (Nat.cast_nonneg x)]
    refine hu.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L x)
      (show (1/40:ℝ) ≤ 1/2 by norm_num)).trans ?_)
    rw [←Real.sqrt_eq_rpow]
    change Real.sqrt (L x) ≤ L x / 2
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem short_cap_depth (B : ℝ) (hB : 0 < B) (s : ℕ → Finset ℕ)
    (hc : ∀ᶠ x in atTop, ((s x).card : ℝ) ≤ L x ^ B) :
    ∀ᶠ x in atTop, (((s x).card : ℝ) + 1)^(depth x) ≤ Real.sqrt (shortLevel x) := by
  filter_upwards [depth_bounds, shortLevel_bounds, hc,
    log_power_small (44 * (1+B)) 2 (show (0:ℝ) < 1/40 by norm_num),
    (Real.tendsto_log_atTop.comp tendsto_L).eventually (eventually_ge_atTop 1),
    tendsto_L.eventually (eventually_ge_atTop 1)] with x hd ht hc' he hl hx
  change 1 ≤ Real.log (L x) at hl
  have hh := Real.one_le_rpow hx hB.le
  have hlog : Real.log ((↑(s x).card : ℝ)+1) ≤ (1+B)*Real.log (L x) := by
    have h := Real.log_le_log (show (0:ℝ)<(↑(s x).card : ℝ)+1 by positivity)
      (show (↑(s x).card : ℝ)+1 ≤ 2 * L x ^ B by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by linarith)] at h
    linarith [Real.log_two_lt_d9]
  have hlev : 0 < (shortLevel x : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_sqrt hlev.le]
  have hm := mul_le_mul hd.1 hlog (Real.log_nonneg (by simp)) (by positivity)
  linarith only [hm,he,ht.2.2.2]

theorem lowCut_dominates (B : ℝ) :
    ∀ᶠ x in atTop, L x ^ B ≤ (lowCut x : ℝ) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    log_power_small B 1 (show (0:ℝ) < 1/10 by norm_num)] with x hx h
  rw [pow_one] at h
  rw [Real.rpow_def_of_pos hx,mul_comm]
  exact (Real.exp_le_exp.mpr h).trans (Nat.le_ceil _)

theorem lowCut_large : ∀ᶠ x in atTop, 2 ≤ lowCut x := by
  filter_upwards [lowCut_dominates 1,tendsto_L.eventually_ge_atTop 2] with x hx h
  rw [Real.rpow_one] at hx
  exact_mod_cast h.trans hx

theorem low_params {B : ℝ} (hB : 0 < B) :
    ∀ᶠ x in atTop, LowParameters (lowCut x) x (shortLevel x) (depth x) (smallPrimes B x) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    small_mass hB (show (0:ℝ) < 1/40 by norm_num), shortLevel_bounds,
    depth_bounds, short_cap_depth B hB (smallPrimes B) small_card] with x hx hd ht hr hc
  obtain ⟨hp,_,hm⟩ := density_bounds _ (small_prime (x := x) (B := B))
  refine ⟨hp,hd,le_trans zero_le_one hm,?_,ht.1,ht.2.1,ht.2.2.1,hc,hr.2,
    (ceil_exp_log (t := L x^(1/10:ℝ)) (by positivity)).1⟩
  refine (major_le_density_inv_sq small_prime).trans
    ((pow_le_pow_left₀ (by positivity) hd 2).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hx.le,show (1/40:ℝ) * ↑(2:ℕ) = 1/20 by norm_num]
  rfl

theorem low_model_sieve (s : Finset ℕ) (y x T r : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ y) (hy : 2 ≤ y) (hT : 0 < T) (_ht : T ≤ x) :
    discrepancy y x (model s x) (uniformWeight x) ≤ lowTotal y x T r s := by
  have hp := fun p h => (hs p h).1
  obtain ⟨hv,_,hm⟩ := density_bounds s hp
  have hm' : 0 ≤ major s := le_trans zero_le_one hm
  have hcap : 0 ≤ (density s)⁻¹ / x := by positivity
  refine (SieveBound.discrepancy_split (y := y) hT hcap (show 0 ≤ lossA s r x by
    unfold lossA; positivity) (show 0 ≤ lossE s r by unfold lossE; positivity)
    (fun m _ => model_cap s hp x m) ?_).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (RoughCount.pair_sharp y x T hy) hcap))
  intro d hd _
  have hd0 := (mem_Icc.mp (mem_filter.mp hd).1).1
  apply model_diff s r x d hd0
  intro p h
  refine ⟨hp p h,?_⟩
  intro hdv
  exact not_lt.mpr (hs p h).2 ((mem_filter.mp hd).2.2 p
    (Nat.mem_primeFactors.mpr ⟨hp p h,hdv, (show 0 < d from hd0).ne'⟩))

theorem low_sieve_zero {B : ℝ} (hB : 0 < B) :
    Tendsto (fun x => discrepancy (lowCut x) x (weight B x) (uniformWeight x))
      atTop (nhds 0) := by
  have h := lowTotal_tendsto lowCut shortLevel depth (smallPrimes B) (low_params hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun x => sum_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [shortLevel_bounds,lowCut_dominates B,lowCut_large,
    tendsto_L.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with x ht hb hy hx hx'
  have htx : 1 ≤ shortLevel x := by
    have h' := (one_le_pow₀ hx (n := 2)).trans ht.1
    exact_mod_cast h'
  have htx' : shortLevel x ≤ x := by
    have hu : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ x by exact_mod_cast hx']⟩
    exact_mod_cast ht.2.1.trans hu
  apply low_model_sieve _ _ _ _ _ _ hy htx htx'
  intro p hp
  exact ⟨(small_spec hp).1,(small_spec hp).2.trans (Nat.floor_le_of_le hb)⟩

#print axioms low_model_sieve
#print axioms low_sieve_zero
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147
open Filter Finset
noncomputable section

namespace Bands
variable {y : ℕ} (P : Bands y)

/-- 区间族内所有素数的并集。 -/
def primes : Finset ℕ := univ.biUnion P.B

/-- 命中区间数不足的指示函数。 -/
def missed (m : ℕ) : ℝ := if Amp.varpi P.B m < P.K then 1 else 0

/-- 带内至少有一个素数平方整除 m 的指示函数。 -/
def squareHit (m : ℕ) : ℝ :=
  if ∃ p ∈ P.primes, p ^ 2 ∣ m then 1 else 0

theorem mass_nonneg (m : ℕ) : 0 ≤ P.mass m := by
  unfold mass expand
  apply sum_nonneg
  intro T _
  apply sum_nonneg
  intro b _
  rw [mul_one]
  exact_mod_cast (Amp.rho_nonnegative (bands := P.B) (T := T) (m / b))

theorem mass_eq_zero_of_missed {m : ℕ} (hm : Amp.varpi P.B m < P.K) : P.mass m = 0 := by
  refine le_antisymm ?_ (P.mass_nonneg m)
  have h : (∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
      Amp.divisorSum P.B T m) ≤ (0 : ℚ) := by
    refine (sum_le_sum (fun T _ => P.divisorSum_le T m)).trans ?_
    rw [← Amp.partI_general, ite_eq_right hm.not_ge]
  rw [P.mass_eq]
  exact_mod_cast h

/-- 每个整数的权重损失与区间命中不足的指示函数之差，只可能来自素数平方。 -/
theorem loss_pointwise (m : ℕ) :
    P.missed m ≤ 1 - P.mass m ∧ 1 - P.mass m ≤ P.missed m + P.squareHit m := by
  have hs : 0 ≤ P.squareHit m := by unfold squareHit; split <;> norm_num
  unfold missed
  split
  next h =>
    rw [P.mass_eq_zero_of_missed h]
    simp [hs]
  next h =>
    refine ⟨sub_nonneg.mpr (P.mass_le_one m), ?_⟩
    unfold squareHit
    split
    next _ => linarith [P.mass_nonneg m]
    next hn =>
      have H : ∀ i, ∀ p ∈ P.B i, ¬ p ^ 2 ∣ m := by
        intro i p hi hd
        exact hn ⟨p, mem_biUnion.mpr ⟨i, mem_univ _, hi⟩, hd⟩
      simp [P.mass_full m (not_lt.mp h) H]

theorem weighted_loss_bounds (x : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    weighted x w P.missed ≤ P.loss x w ∧
      P.loss x w ≤ weighted x w P.missed + weighted x w P.squareHit := by
  unfold loss weighted
  constructor
  · exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (P.loss_pointwise m).1 (hw m)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro m _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (P.loss_pointwise m).2 (hw m)

/-- 并集上界，不需要平方事件独立。 -/
theorem weighted_squareHit_le_sum (x : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    weighted x w P.squareHit ≤ ∑ p ∈ P.primes, multiples x (p ^ 2) w := by
  unfold weighted multiples
  rw [sum_comm (s := P.primes)]
  apply sum_le_sum
  intro m _
  have h₀ : ∀ p ∈ P.primes, 0 ≤ if p ^ 2 ∣ m then w m else 0 := by
    intro p _
    split <;> simp [hw]
  unfold squareHit
  split
  next h =>
    obtain ⟨p,hp,hd⟩ := h
    rw [mul_one]
    simpa only [ite_eq_left hd] using (single_le_sum h₀ hp)
  next _ =>
    rw [mul_zero]
    exact sum_nonneg h₀

/-- 望远镜估计，保留有限区间右端带来的负项。 -/
theorem sum_Ioc_inv_sq_le {L b : ℕ} (hL : 0 < L) (hb : L ≤ b) :
    ∑ n ∈ Ioc L b, 1 / (n : ℝ)^2 ≤ 1 / (L : ℝ) - 1 / (b : ℝ) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have hpos : (0 : ℝ) < b := by exact_mod_cast hL.trans_le hb
    have htel : 1 / ((b : ℝ) + 1) ^ 2 ≤ 1 / (b : ℝ) - 1 / ((b : ℝ) + 1) := by
      field_simp
      nlinarith
    linarith

theorem multiples_le_cap (x d : ℕ) (w : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ m ∈ Icc 1 x, w m ≤ W) :
    multiples x d w ≤ (x : ℝ) / d * W := by
  have hcard : ((Icc 1 x).filter (fun m => d ∣ m)).card = x / d := by
    rw [← Nat.card_multiples']
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  unfold multiples
  rw [← sum_filter]
  refine (sum_le_sum (g := fun _ => W) (fun m hm => hw m (mem_filter.mp hm).1)).trans ?_
  rw [sum_const, nsmul_eq_mul, hcard]
  exact mul_le_mul_of_nonneg_right Nat.cast_div_le hW

/-- 所有区间内的素数均严格大于 L 时，平方造成的损失至多为 xW/L。 -/
theorem weighted_squareHit_le (x L : ℕ) (w : ℕ → ℝ) (W : ℝ)
    (hL : 0 < L) (hB : ∀ i, ∀ p ∈ P.B i, L < p)
    (hw : ∀ m, 0 ≤ w m) (hW : 0 ≤ W) (hcap : ∀ m ∈ Icc 1 x, w m ≤ W) :
    weighted x w P.squareHit ≤ (x : ℝ) * W / L := by
  have hsub : P.primes ⊆ Ioc L (max L y) := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact mem_Ioc.mpr ⟨hB i p hi, (P.small i p hi).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ p ∈ P.primes, multiples x (p ^ 2) w := P.weighted_squareHit_le_sum x w hw
    _ ≤ ∑ p ∈ P.primes, (x : ℝ) * W * (1 / (p : ℝ)^2) := by
      apply sum_le_sum
      intro p _
      refine (multiples_le_cap x (p^2) w W hW hcap).trans_eq ?_
      rw [Nat.cast_pow]
      ring
    _ ≤ ∑ p ∈ Ioc L (max L y), (x : ℝ) * W * (1 / (p : ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (x : ℝ) * W * (1 / L) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_Ioc_inv_sq_le hL (le_max_left L y)).trans (sub_le_self _ (by positivity))
    _ = _ := by ring

theorem loss_le_missed_add (x L : ℕ) (w : ℕ → ℝ) (W : ℝ)
    (hL : 0 < L) (hB : ∀ i, ∀ p ∈ P.B i, L < p)
    (hw : ∀ m, 0 ≤ w m) (hW : 0 ≤ W) (hcap : ∀ m ∈ Icc 1 x, w m ≤ W) :
    P.loss x w ≤ weighted x w P.missed + (x : ℝ) * W / L :=
  (P.weighted_loss_bounds x w hw).2.trans
    (add_le_add le_rfl (P.weighted_squareHit_le x L w W hL hB hw hW hcap))

variable {Y : ℕ → ℕ} (A : ∀ x, Bands (Y x))

/-- 只要逐点权重上界 W 满足 xW = o(L)，带内平方因子的总误差趋于零。 -/
theorem squareHit_tendsto_zero (L : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (W : ℕ → ℝ)
    (hw : ∀ x m, 0 ≤ w x m)
    (hB : ∀ᶠ x : ℕ in atTop, 0 < L x ∧ ∀ i, ∀ p ∈ (A x).B i, L x < p)
    (hcap : ∀ᶠ x : ℕ in atTop, 0 ≤ W x ∧ ∀ m ∈ Icc 1 x, w x m ≤ W x)
    (hsmall : Tendsto (fun x : ℕ => (x : ℝ) * W x / L x) atTop (nhds 0)) :
    Tendsto (fun x => weighted x (w x) (A x).squareHit) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · exact Eventually.of_forall (fun x => sum_nonneg fun m _ =>
      mul_nonneg (hw x m) (by unfold squareHit; split <;> norm_num))
  filter_upwards [hB,hcap] with x hb hc
  exact (A x).weighted_squareHit_le x (L x) (w x) (W x) hb.1 hb.2 (hw x) hc.1 hc.2

theorem loss_tendsto_iff (w : ℕ → ℕ → ℝ) (hw : ∀ x m, 0 ≤ w x m)
    (hsq : Tendsto (fun x => weighted x (w x) (A x).squareHit) atTop (nhds 0)) :
    Tendsto (fun x => (A x).loss x (w x)) atTop (nhds 0) ↔
      Tendsto (fun x => weighted x (w x) (A x).missed) atTop (nhds 0) := by
  have hm (x : ℕ) : 0 ≤ weighted x (w x) (A x).missed :=
    sum_nonneg fun m _ => mul_nonneg (hw x m) (by unfold missed; split <;> norm_num)
  have hb (x : ℕ) := (A x).weighted_loss_bounds x (w x) (hw x)
  constructor
  · exact fun h => squeeze_zero hm (fun x => (hb x).1) h
  · intro h
    have hsum := h.add hsq
    rw [zero_add] at hsum
    exact squeeze_zero (fun x => (hm x).trans (hb x).1) (fun x => (hb x).2) hsum

/-- 均匀权重下，最低素数趋于无穷就足以消除平方项。 -/
theorem uniform_square_zero (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hB : ∀ᶠ x : ℕ in atTop, ∀ i, ∀ p ∈ (A x).B i, L x < p) :
    Tendsto (fun x => weighted x (uniformWeight x) (A x).squareHit) atTop (nhds 0) := by
  refine squareHit_tendsto_zero A L uniformWeight (fun x => 1 / (x : ℝ))
    (fun _ _ => by unfold uniformWeight; positivity)
    ((hL.eventually (eventually_gt_atTop 0)).and hB)
    (Eventually.of_forall fun _ => ⟨by positivity, fun _ _ => le_rfl⟩) ?_
  have ht : Tendsto (fun x => 1 / (L x : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
  have h : (x : ℝ) ≠ 0 := by positivity
  simp [h]

/-- 多对数放大的权重也允许平方误差消失。 -/
theorem log_square_zero (L : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (C B : ℝ)
    (hC : 0 ≤ C) (hw : ∀ x m, 0 ≤ w x m)
    (hB : ∀ᶠ x : ℕ in atTop, ∀ i, ∀ p ∈ (A x).B i, L x < p)
    (hL : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ (B + 1) ≤ (L x : ℝ))
    (hcap : ∀ᶠ x : ℕ in atTop, ∀ m ∈ Icc 1 x,
        w x m ≤ C * Real.log (x : ℝ) ^ B / (x : ℝ)) :
    Tendsto (fun x => weighted x (w x) (A x).squareHit) atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos := hlog.eventually (eventually_gt_atTop 0)
  refine squareHit_tendsto_zero A L w (fun x => C * Real.log (x : ℝ) ^ B / (x : ℝ)) hw ?_ ?_ ?_
  · filter_upwards [hB,hL,hpos] with x hb hl hp
    have hposL : (0 : ℝ) < L x := lt_of_lt_of_le (by positivity) hl
    exact ⟨by exact_mod_cast hposL, hb⟩
  · filter_upwards [hcap,hpos] with x hc hp
    exact ⟨by positivity,hc⟩
  have hsmall : Tendsto (fun x : ℕ => C / Real.log (x : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · filter_upwards [hpos] with x hp
    positivity
  filter_upwards [hpos,hL,eventually_gt_atTop (0 : ℕ)] with x hp hl hx
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans_eq ?_
  rw [Real.rpow_add hp, Real.rpow_one]
  have hxp : 0 < (x : ℝ) := by positivity
  have hbp : 0 < Real.log (x : ℝ) ^ B := by positivity
  field_simp

#print axioms squareHit_tendsto_zero
#print axioms loss_tendsto_iff
#print axioms uniform_square_zero
#print axioms log_square_zero
/-- 计算 m 落在素数集合 S 中的不同素因子总数。 -/
def countHit (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ S, if p ∣ m then 1 else 0

theorem countHit_eq_sum (m : ℕ) :
    countHit P.primes m = ∑ i, (Amp.omega P.B i m : ℝ) := by
  have hd : (↑(univ : Finset (Fin P.N)) : Set (Fin P.N)).PairwiseDisjoint P.B := by
    intro i _ j _ hij
    exact P.disj i j hij
  unfold countHit primes
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- 同一区间中不同素因子的聚集程度。 -/
def clustered (m : ℕ) : ℝ := ∑ i, (Amp.omega P.B i m : ℝ)^2

theorem missed_count_sq {m : ℕ} (hm : Amp.varpi P.B m < P.K) :
    countHit P.primes m ^ 2 ≤ (P.K : ℝ) * P.clustered m := by
  let s := univ.filter (fun i => 1 ≤ Amp.omega P.B i m)
  let f (i : Fin P.N) := (Amp.omega P.B i m : ℝ)
  have he : ∑ i, f i = ∑ i ∈ s, f i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hz : Amp.omega P.B i m = 0 := by
      simp only [mem_filter, hi, true_and] at hn
      omega
    simp [f,hz]
  rw [P.countHit_eq_sum m, he]
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := f)).trans ?_
  have hs : (s.card : ℝ) ≤ P.K := by
    exact_mod_cast (show s.card ≤ P.K from hm.le)
  refine mul_le_mul hs ?_ (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)

/-- 命中不足由总数的方差与同区间聚集项控制。 -/
theorem missed_control (R : ℝ) (m : ℕ) :
    R^2 * P.missed m ≤
      2 * ((countHit P.primes m - R)^2 + (P.K : ℝ) * P.clustered m) := by
  have hc : 0 ≤ P.clustered m := sum_nonneg fun _ _ => sq_nonneg _
  unfold missed
  split
  next h =>
    rw [mul_one]
    nlinarith only [P.missed_count_sq h, sq_nonneg (2 * countHit P.primes m - R)]
  next _ =>
    rw [mul_zero]
    positivity

theorem missed_moment (x : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) (R : ℝ) :
    R^2 * weighted x w P.missed ≤
      2 * (weighted x w (fun m => (countHit P.primes m - R)^2) +
        (P.K : ℝ) * weighted x w P.clustered) := by
  unfold weighted
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro m _
  have h := mul_le_mul_of_nonneg_left (P.missed_control R m) (hw m)
  linarith only [h]

/-- 模型的二阶矩若至多线性增长，命中不足造成的损失消失。 -/
theorem missed_of_moments (w : ℕ → ℕ → ℝ) (hw : ∀ x m, 0 ≤ w x m)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (C : ℝ)
    (hm : ∀ᶠ x in atTop,
      weighted x (w x) (fun m => (countHit (A x).primes m - R x)^2) +
        ((A x).K : ℝ) * weighted x (w x) (A x).clustered ≤ C * R x) :
    Tendsto (fun x => weighted x (w x) (A x).missed) atTop (nhds 0) := by
  have ht : Tendsto (fun x => 2 * C / R x) atTop (nhds 0) := tendsto_const_nhds.div_atTop hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun x => sum_nonneg fun m _ =>
      mul_nonneg (hw x m) (by unfold missed; split <;> norm_num))
  filter_upwards [hm, hR.eventually (eventually_gt_atTop 0)] with x h hx
  rw [le_div_iff₀ hx]
  apply le_of_mul_le_mul_left _ hx
  linarith only [(A x).missed_moment x (w x) (hw x) (R x), h]

#print axioms missed_moment
#print axioms missed_of_moments
/-- 模型中带内素因子计数的一阶矩。 -/
theorem countHit_moment (S : Finset ℕ) (x : ℕ) (w : ℕ → ℝ) :
    weighted x w (countHit S) = ∑ p ∈ S, multiples x p w := by
  unfold weighted countHit multiples
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  split <;> simp

theorem countHit_pair (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) (w : ℕ → ℝ) :
    weighted x w (fun m => countHit S m ^ 2) =
    ∑ p ∈ S, ∑ r ∈ S, multiples x (if p = r then p else p * r) w := by
  unfold weighted countHit multiples
  rw [sum_comm (s := S) (t := S)]
  simp_rw [sum_comm (s := S) (t := Icc 1 x)]
  apply sum_congr rfl
  intro m _
  rw [sq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hpr : p = r
  · subst p
    by_cases h : r ∣ m <;> simp [h]
  · have hd : p * r ∣ m ↔ p ∣ m ∧ r ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right p r).trans h, (dvd_mul_left r p).trans h⟩,
        fun h => ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr hpr).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [ite_eq_right hpr, hd]
    by_cases hp' : p ∣ m <;> by_cases hr' : r ∣ m <;> simp [hp',hr']

def reciprocalMass (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1 / (p : ℝ)

theorem reciprocalMass_nonneg (S : Finset ℕ) : 0 ≤ reciprocalMass S :=
  sum_nonneg fun _ _ => by positivity

private theorem uniform_multiple_le {x : ℕ} (hx : 0 < x) (d : ℕ) :
    multiples x d (uniformWeight x) ≤ 1 / (d : ℝ) := by
  refine (multiples_le_cap x d _ (1 / (x : ℝ)) (by positivity) (fun _ _ => le_rfl)).trans_eq ?_
  have hp : 0 < (x : ℝ) := by positivity
  rw [div_mul_eq_mul_div]
  simp [hp.ne']

private theorem uniform_multiple_ge {x : ℕ} (hx : 0 < x) {p : ℕ} (hp : 0 < p) :
    1 / (p : ℝ) - 1 / (x : ℝ) ≤ multiples x p (uniformWeight x) := by
  have hc : ((Icc 1 x).filter (fun m => p ∣ m)).card = x / p := by
    rw [← Nat.card_multiples']
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  unfold multiples uniformWeight
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc]
  have hdiv : x < (x / p + 1) * p := by
    rw [← Nat.div_lt_iff_lt_mul hp]
    omega
  have hcast : (x : ℝ) < (((x / p : ℕ) : ℝ) + 1) * p := by exact_mod_cast hdiv
  field_simp
  nlinarith

theorem countHit_unif_lower (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {x : ℕ} (hx : 0 < x) :
    reciprocalMass S - S.card / (x : ℝ) ≤ weighted x (uniformWeight x) (countHit S) := by
  rw [countHit_moment]
  have h := sum_le_sum (s := S) (fun p hp => uniform_multiple_ge hx (hS p hp).pos)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at h
  exact h

theorem countHit_unif_upper (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {x : ℕ} (hx : 0 < x) :
    weighted x (uniformWeight x) (fun m => countHit S m ^ 2) ≤
      reciprocalMass S ^ 2 + reciprocalMass S := by
  rw [countHit_pair S hS, sq]
  unfold reciprocalMass
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [mul_sum]
  have he : (1 : ℝ) / p = ∑ r ∈ S, if p = r then 1 / (p : ℝ) else 0 := by simp [hp]
  conv => rhs; rhs; rw [he]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  refine (uniform_multiple_le hx _).trans ?_
  by_cases h : p = r
  · simp only [ite_eq_left h]
    exact le_add_of_nonneg_left (by positivity)
  · simp [h, mul_comm, one_div, mul_inv_rev]

theorem countHit_variance (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {x : ℕ} (hx : 0 < x) (hcard : S.card ≤ x) :
    weighted x (uniformWeight x) (fun m => (countHit S m - reciprocalMass S)^2) ≤
      3 * reciprocalMass S := by
  let H := reciprocalMass S
  have hh := reciprocalMass_nonneg S
  have hsum : ∑ m ∈ Icc 1 x, uniformWeight x m * H^2 = H^2 := by
    simp only [uniformWeight, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← mul_assoc]
    have hn : (x : ℝ) ≠ 0 := by positivity
    simp [hn]
  have he :
      weighted x (uniformWeight x) (fun m => (countHit S m - H)^2) =
      weighted x (uniformWeight x) (fun m => countHit S m ^ 2) -
        2 * H * weighted x (uniformWeight x) (countHit S) + H^2 := by
    unfold weighted
    conv => rhs; rhs; rw [← hsum]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    ring
  have he' : (S.card : ℝ) / x ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
  have hl : H - 1 ≤ weighted x (uniformWeight x) (countHit S) :=
    (sub_le_sub_left he' H).trans (countHit_unif_lower S hS hx)
  rw [he]
  have hu := countHit_unif_upper S hS hx
  unfold H at *
  nlinarith only [hu, mul_le_mul_of_nonneg_left hl hh]

theorem clustered_unif_le (M : ℝ) (hM : ∀ i, reciprocalMass (P.B i) ≤ M)
    {x : ℕ} (hx : 0 < x) :
    weighted x (uniformWeight x) P.clustered ≤ (M+1) * reciprocalMass P.primes := by
  have hd : (↑(univ : Finset (Fin P.N)) : Set (Fin P.N)).PairwiseDisjoint P.B := by
    intro i _ j _ hij
    exact P.disj i j hij
  unfold weighted clustered reciprocalMass primes
  simp_rw [mul_sum]
  rw [sum_comm, sum_biUnion hd]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  have he (m : ℕ) : (Amp.omega P.B i m : ℝ) = countHit (P.B i) m := by
    unfold countHit
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [he]
  refine (countHit_unif_upper _ (P.prime i) hx).trans ?_
  change reciprocalMass (P.B i)^2 + _ ≤ (M+1) * reciprocalMass (P.B i)
  nlinarith only [mul_le_mul_of_nonneg_right (hM i) (reciprocalMass_nonneg (P.B i))]

/-- 每个区间的素数倒数和有共同上界，总倒数和发散，需命中的区间数有界。
在这些条件下，均匀模型中命中不足的密度趋于零。 -/
theorem uniform_missed_zero (K₀ : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hk : ∀ᶠ x in atTop, (A x).K ≤ K₀)
    (hb : ∀ᶠ x in atTop, ∀ i, reciprocalMass ((A x).B i) ≤ M)
    (hc : ∀ᶠ x in atTop, (A x).primes.card ≤ x)
    (hr : Tendsto (fun x => reciprocalMass (A x).primes) atTop atTop) :
    Tendsto (fun x => weighted x (uniformWeight x) (A x).missed) atTop (nhds 0) := by
  refine missed_of_moments A uniformWeight (fun _ _ => by unfold uniformWeight; positivity)
    _ hr (3 + (K₀ : ℝ) * (M+1)) ?_
  filter_upwards [hk,hb,hc,eventually_gt_atTop (0 : ℕ)] with x hK hB hC hx
  have hp : ∀ p ∈ (A x).primes, p.Prime := by
    intro p h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (A x).prime i p hi
  rw [add_mul, mul_assoc]
  refine add_le_add (countHit_variance _ hp hx hC) ?_
  refine (mul_le_mul_of_nonneg_left ((A x).clustered_unif_le M hB hx)
    (Nat.cast_nonneg ((A x).K : ℕ))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK)
    (mul_nonneg (by positivity) (reciprocalMass_nonneg _))

theorem uniform_loss_zero (K₀ : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hk : ∀ᶠ x in atTop, (A x).K ≤ K₀)
    (hb : ∀ᶠ x in atTop, ∀ i, reciprocalMass ((A x).B i) ≤ M)
    (hc : ∀ᶠ x in atTop, (A x).primes.card ≤ x)
    (hr : Tendsto (fun x => reciprocalMass (A x).primes) atTop atTop)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hB : ∀ᶠ x in atTop, ∀ i, ∀ p ∈ (A x).B i, L x < p) :
    Tendsto (fun x => (A x).loss x (uniformWeight x)) atTop (nhds 0) :=
  (loss_tendsto_iff A uniformWeight (fun _ _ => by unfold uniformWeight; positivity)
    (uniform_square_zero A L hL hB)).mpr (uniform_missed_zero A K₀ M hM hk hb hc hr)

#print axioms countHit_variance
#print axioms clustered_unif_le
#print axioms uniform_loss_zero

/-- 整数未被 S 中任何素数整除的指示函数。 -/
def avoid (S : Finset ℕ) (m : ℕ) : ℝ := if ∀ p ∈ S, ¬ p ∣ m then 1 else 0

def avoidDivs (L x : ℕ) (S : Finset ℕ) :=
  (rough L x).filter (fun d => d.primeFactors ⊆ S)

theorem avoid_expansion (S : Finset ℕ) (L m x : ℕ) (hm : 0 < m) (hmx : m ≤ x)
    (hS : ∀ p ∈ S, p.Prime ∧ L < p) :
    avoid S m = ∑ d ∈ avoidDivs L x S, if d ∣ m then (-1 : ℝ)^d.primeFactors.card else 0 := by
  let U := (above L m).filter (· ∈ S)
  have hu : U = ∅ ↔ ∀ p ∈ S, ¬ p ∣ m := by
    constructor
    · intro he p hp hd
      have hp' : p ∈ U := mem_filter.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨(hS p hp).1,hd,hm.ne'⟩, (hS p hp).2⟩, hp⟩
      simp [he] at hp'
    · intro h
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      exact h p h₂ (Nat.dvd_of_mem_primeFactors (mem_filter.mp h₁).1)
  have hsum : avoid S m = ∑ s ∈ U.powerset, (-1 : ℝ)^s.card := by
    by_cases h : U = ∅
    · rw [avoid, ite_eq_left (hu.mp h),h]
      simp
    · rw [avoid, ite_eq_right (mt hu.mpr h)]
      exact_mod_cast (Finset.sum_powerset_neg_one_pow_card_of_nonempty
        (nonempty_iff_ne_empty.mpr h)).symm
  have pf (s : Finset ℕ) (hs : s ∈ U.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => (hS p (mem_filter.mp (mem_powerset.mp hs hp)).2).1
  rw [hsum, ← sum_filter]
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hdiv : (∏ p ∈ s, p) ∣ m :=
      dvd_trans (prod_dvd_prod_of_subset s m.primeFactors id (fun _ hp =>
        (mem_filter.mp (mem_filter.mp (hsub hp)).1).1)) (Nat.prod_primeFactors_dvd m)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hdiv hm, (Nat.le_of_dvd hm hdiv).trans hmx⟩, ?_⟩, ?_⟩,hdiv⟩
    · rw [pf s hs]
      exact ⟨rfl, fun p hp => (mem_filter.mp (mem_filter.mp (hsub hp)).1).2⟩
    · rw [pf s hs]
      exact fun _ hp => (mem_filter.mp (hsub hp)).2
  · intro d hd
    obtain ⟨hd',hdm⟩ := mem_filter.mp hd
    obtain ⟨hr,hS'⟩ := mem_filter.mp hd'
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.primeFactors_mono hdm hm.ne' hp,
      (mem_filter.mp hr).2.2 p hp⟩, hS' hp⟩
  · exact pf
  · intro d hd
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1
  · intro s hs
    rw [pf s hs]

theorem avoid_average (S : Finset ℕ) (L x : ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ L < p) :
    weighted x w (avoid S) = ∑ d ∈ avoidDivs L x S,
      (-1 : ℝ)^d.primeFactors.card * multiples x d w := by
  unfold weighted multiples
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [avoid_expansion S L m x (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hS, mul_sum]
  apply sum_congr rfl
  intro d _
  split <;> simp [mul_comm]

theorem avoid_transfer (S : Finset ℕ) (L x : ℕ) (u v : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ L < p) :
    weighted x u (avoid S) ≤ weighted x v (avoid S) + discrepancy L x u v := by
  rw [← sub_le_iff_le_add', avoid_average S L x u hS, avoid_average S L x v hS,
    ← sum_sub_distrib]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  simp only [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

/-- 随机选一半区间。整数躲开选中区间的概率恰为 2 的负命中次数次方。 -/
def soft (m : ℕ) : ℝ := 1 / (2 : ℝ)^Amp.varpi P.B m

theorem soft_eq_average (m : ℕ) :
    P.soft m = (∑ T ∈ (univ : Finset (Fin P.N)).powerset, avoid (T.biUnion P.B) m)
      / (2 : ℝ)^P.N := by
  let hit := univ.filter (fun i => 1 ≤ Amp.omega P.B i m)
  have he : ((univ : Finset (Fin P.N)).powerset.filter
      (fun T => ∀ p ∈ T.biUnion P.B, ¬ p ∣ m)) = (univ \ hit).powerset := by
    ext T
    rw [mem_filter, mem_powerset, mem_powerset]
    constructor
    · intro h i hi
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_univ i,?_⟩
      intro hh
      have hp : ((P.B i).filter (fun p => p ∣ m)).Nonempty :=
        card_pos.mp (mem_filter.mp hh).2
      obtain ⟨p,hp⟩ := hp
      obtain ⟨hb,hd⟩ := mem_filter.mp hp
      exact h.2 p (mem_biUnion.mpr ⟨i,hi,hb⟩) hd
    · intro h
      refine ⟨subset_univ _,?_⟩
      intro p hp hd
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      have hh : 1 ≤ Amp.omega P.B i m := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
      exact (Finset.mem_sdiff.mp (h hi)).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  unfold avoid soft
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : (univ \ hit).card + Amp.varpi P.B m = P.N := by
    change (univ \ hit).card + hit.card = P.N
    simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ hit)
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, hcard]

theorem soft_transfer (L x : ℕ) (u v : ℕ → ℝ)
    (hB : ∀ i, ∀ p ∈ P.B i, L < p) :
    weighted x u P.soft ≤ weighted x v P.soft + discrepancy L x u v := by
  let T := (univ : Finset (Fin P.N)).powerset
  have he (w : ℕ → ℝ) : weighted x w P.soft =
      (∑ t ∈ T, weighted x w (avoid (t.biUnion P.B))) / (2 : ℝ)^P.N := by
    unfold weighted
    simp_rw [P.soft_eq_average, ← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]
  rw [he, he, div_add' _ _ _ (by positivity : (2 : ℝ)^P.N ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hconst : (2 : ℝ)^P.N * discrepancy L x u v = ∑ _ ∈ T, discrepancy L x u v := by
    simp [T]
  rw [mul_comm (discrepancy L x u v), hconst, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  apply avoid_transfer
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact ⟨P.prime i p hi,hB i p hi⟩

#print axioms soft_eq_average
#print axioms soft_transfer

theorem soft_control (R : ℝ) (m : ℕ) :
    R^2 * P.soft m ≤ 2 * ((countHit P.primes m - R)^2 + P.clustered m) := by
  let k := Amp.varpi P.B m
  let Q := {P with K := k + 1}
  have hm : countHit P.primes m ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * P.clustered m :=
    Q.missed_count_sq (m := m) (Nat.lt_succ_self k)
  have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ)^k := by
    exact_mod_cast (show k + 1 ≤ 2^k from Nat.lt_two_pow_self)
  have h1 : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ P.clustered m := sum_nonneg fun _ _ => sq_nonneg _
  have hsq := hm.trans (mul_le_mul_of_nonneg_right hpow hc)
  have hv := mul_le_mul_of_nonneg_left h1 (sq_nonneg (countHit P.primes m - R))
  unfold soft
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  change R^2 ≤ _ * (2 : ℝ)^k
  nlinarith only [hsq,hv,sq_nonneg (2 * countHit P.primes m - R)]

theorem soft_unif_bound (M : ℝ) (hM : ∀ i, reciprocalMass (P.B i) ≤ M)
    {x : ℕ} (hx : 0 < x) (hc : P.primes.card ≤ x) (hr : 0 < reciprocalMass P.primes) :
    weighted x (uniformWeight x) P.soft ≤ 2 * (4 + M) / reciprocalMass P.primes := by
  let R := reciprocalMass P.primes
  have hp : ∀ p ∈ P.primes, p.Prime := by
    intro p h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact P.prime i p hi
  have h : R^2 * weighted x (uniformWeight x) P.soft ≤
      2 * (weighted x (uniformWeight x) (fun m => (countHit P.primes m - R)^2) +
        weighted x (uniformWeight x) P.clustered) := by
    unfold weighted
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro m _
    have hh := mul_le_mul_of_nonneg_left (P.soft_control R m)
      (show 0 ≤ uniformWeight x m by unfold uniformWeight; positivity)
    linarith only [hh]
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_left _ hr
  unfold R at h
  linarith only [h,countHit_variance _ hp hx hc,P.clustered_unif_le M hM hx]

theorem missed_le_soft {k : ℕ} (hk : P.K ≤ k) (m : ℕ) :
    P.missed m ≤ (2 : ℝ)^k * P.soft m := by
  unfold missed soft
  split
  next h =>
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (h.le.trans hk)
  next _ => positivity

theorem missed_transfer (L x k : ℕ) (M : ℝ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hB : ∀ i, ∀ p ∈ P.B i, L < p) (hk : P.K ≤ k)
    (hM : ∀ i, reciprocalMass (P.B i) ≤ M)
    (hx : 0 < x) (hc : P.primes.card ≤ x) (hr : 0 < reciprocalMass P.primes) :
    weighted x w P.missed ≤ (2 : ℝ)^k *
      (2 * (4 + M) / reciprocalMass P.primes + discrepancy L x w (uniformWeight x)) := by
  have hm : weighted x w P.missed ≤ (2 : ℝ)^k * weighted x w P.soft := by
    unfold weighted
    rw [mul_sum]
    apply sum_le_sum
    intro m _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (P.missed_le_soft hk m) (hw m)
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (P.soft_transfer L x w (uniformWeight x) hB).trans
    (add_le_add (P.soft_unif_bound M hM hx hc hr) le_rfl)

/-- 将模型中未命中区间的误差统一吸收到最低区间以下的筛误差中。 -/
theorem model_loss_zero (k : ℕ) (M : ℝ) (L : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x m, 0 ≤ w x m)
    (hk : ∀ᶠ x in atTop, (A x).K ≤ k)
    (hb : ∀ᶠ x in atTop, ∀ i, reciprocalMass ((A x).B i) ≤ M)
    (hc : ∀ᶠ x in atTop, (A x).primes.card ≤ x)
    (hr : Tendsto (fun x => reciprocalMass (A x).primes) atTop atTop)
    (hB : ∀ᶠ x in atTop, ∀ i, ∀ p ∈ (A x).B i, L x < p)
    (hd : Tendsto (fun x => discrepancy (L x) x (w x) (uniformWeight x)) atTop (nhds 0))
    (hs : Tendsto (fun x => weighted x (w x) (A x).squareHit) atTop (nhds 0)) :
    Tendsto (fun x => (A x).loss x (w x)) atTop (nhds 0) := by
  apply (loss_tendsto_iff A w hw hs).mpr
  have ht : Tendsto (fun x => 2 * (4 + M) / reciprocalMass (A x).primes)
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hr
  have h := (ht.add hd).const_mul ((2 : ℝ)^k)
  rw [zero_add,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall (fun x => sum_nonneg fun m _ =>
      mul_nonneg (hw x m) (by unfold missed; split <;> norm_num))
  filter_upwards [hk,hb,hc,hB,hr.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with x h₁ h₂ h₃ h₄ h₅ hx
  exact (A x).missed_transfer _ x k M _ (hw x) h₄ h₁ h₂ hx h₃ h₅

#print axioms soft_control
#print axioms missed_transfer
#print axioms model_loss_zero
#print axioms loss_pointwise
#print axioms weighted_squareHit_le
#print axioms loss_le_missed_add

theorem discrepancy_antitone (L Y x : ℕ) (w v : ℕ → ℝ) (h : L ≤ Y) :
    discrepancy Y x w v ≤ discrepancy L x w v := by
  unfold discrepancy
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro d hd
  obtain ⟨hi,he,hp⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hi,he,fun p h' => h.trans_lt (hp p h')⟩

end Bands

/-- 统一使用低于全部区间的筛截断值 L。
在区间参数和权重上界满足下述条件时，无需另设权重损失的极限假设。 -/
theorem claim_of_lower_sieve (Y L : ℕ → ℕ) (P : ∀ x, Bands (Y x)) (w : ℕ → ℕ → ℝ)
    (k : ℕ) (M B C : ℝ) (hC : 0 ≤ C)
    (hy : ∀ᶠ x in atTop, 1 ≤ Y x ∧ L x ≤ Y x)
    (hw : ∀ x m, 0 ≤ w x m)
    (hk : ∀ᶠ x in atTop, (P x).K ≤ k)
    (hb : ∀ᶠ x in atTop, ∀ i, Bands.reciprocalMass ((P x).B i) ≤ M)
    (hc : ∀ᶠ x in atTop, (P x).primes.card ≤ x)
    (hr : Tendsto (fun x => Bands.reciprocalMass (P x).primes) atTop atTop)
    (hB : ∀ᶠ x in atTop, ∀ i, ∀ p ∈ (P x).B i, L x < p)
    (hL : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ (B + 1) ≤ (L x : ℝ))
    (hcap : ∀ᶠ x : ℕ in atTop, ∀ m ∈ Icc 1 x,
      w x m ≤ C * Real.log (x : ℝ) ^ B / (x : ℝ))
    (ordinary : ∀ q a : ℕ, 3 ≤ q → Nat.Coprime a q → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x in atTop, 1 / (Nat.totient q : ℝ) - δ ≤
        weighted x (uniformWeight x) (largeHit (Y x) q a))
    (sieve : Tendsto (fun x => discrepancy (L x) x (w x) (uniformWeight x)) atTop (nhds 0))
    (cofactor : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      weighted x (w x) ((P x).expand f) - δ ≤ primeAverage x ((P x).expand f)) :
    Claim := by
  have hs := Bands.log_square_zero P L w C B hC hw hB hL hcap
  have hl := Bands.model_loss_zero P k M L w hw hk hb hc hr hB sieve hs
  apply claim_of_band_estimates Y P w (hy.mono fun _ h => h.1) hw ordinary _ hl cofactor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sieve
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
  exact hy.mono fun x h => Bands.discrepancy_antitone (L x) (Y x) x (w x) (uniformWeight x) h.2

#print axioms claim_of_lower_sieve
end
end OpenProblems.QEDM147



namespace OpenProblems.QEDM147
noncomputable section
open Finset

/-- 模 M 的平移互素模型。 -/
def coprimeModel (M x m : ℕ) : ℝ :=
  if Nat.Coprime (m+1) M then (M : ℝ) / Nat.totient M / x else 0

theorem coprimeModel_nonneg (M x m : ℕ) : 0 ≤ coprimeModel M x m := by
  unfold coprimeModel
  split <;> positivity

/-- 按倍数的序号重新排列。 -/
theorem multiples_eq_sum_range {d : ℕ} (hd : 0 < d) (x : ℕ) (w : ℕ → ℝ) :
    multiples x d w = ∑ k ∈ range (x / d), w (d * (k + 1)) := by
  rw [multiples, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun k _ => d * (k+1)) (fun m _ => m / d - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have h := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.succ_pos _),
      by rw [Nat.mul_comm d]; exact (Nat.le_div_iff_mul_le hd).mp h⟩,
        dvd_mul_right _ _⟩
  · intro m hm
    obtain ⟨hmem, hdiv⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmx⟩ := mem_Icc.mp hmem
    have hmd := Nat.le_of_dvd hm1 hdiv
    have h1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hmd)
    have hx : m / d ≤ x / d := Nat.div_le_div_right hmx
    exact mem_range.mpr (by omega)
  · intro k _
    rw [Nat.mul_div_cancel_left _ hd, Nat.add_sub_cancel]
  · intro m hm
    obtain ⟨hmem, hdiv⟩ := mem_filter.mp hm
    have hmd := Nat.le_of_dvd (mem_Icc.mp hmem).1 hdiv
    have h1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hmd)
    rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel' hdiv]
  · intro _ _
    rfl

/-- 任意连续 M 个序号中的平移互素权重之和。 -/
theorem coprimeModel_block {M d : ℕ} (hM : 0 < M) (hc : d.Coprime M) (x j : ℕ) :
    (∑ k ∈ range M, coprimeModel M x (d * (j + k + 1))) = (M : ℝ) / x := by
  let f := fun k : ℕ => (d * (j + k + 1) + 1) % M
  have hinj : Set.InjOn f (range M) := by
    intro a ha b hb hab
    have he : d * (j+a+1)+1 ≡ d * (j+b+1)+1 [MOD M] := hab
    have h1 := Nat.ModEq.add_right_cancel' 1 he
    have h2 := Nat.ModEq.cancel_left_of_coprime hc.symm h1
    have h3 := Nat.ModEq.add_left_cancel' j (Nat.ModEq.add_right_cancel' 1 h2)
    exact h3.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have him : (range M).image f = range M := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hinj])
    intro k hk
    obtain ⟨a, _, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.mod_lt _ hM)
  let c := (M : ℝ) / Nat.totient M / x
  calc
    _ = ∑ k ∈ range M, if M.Coprime (f k) then c else 0 := by
      apply sum_congr rfl
      intro k _
      have he : M.Coprime (f k) ↔ (d * (j+k+1)+1).Coprime M := by
        unfold Nat.Coprime f
        rw [Nat.gcd_comm M _, ← Nat.gcd_rec, Nat.gcd_comm]
      simp only [coprimeModel, he, c]
    _ = ∑ r ∈ (range M).image f, if M.Coprime r then c else 0 :=
      by rw [sum_image hinj]
    _ = _ := by
      rw [him, ← sum_filter, sum_const, ← Nat.totient_eq_card_coprime, nsmul_eq_mul]
      have hn : (Nat.totient M : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hM).ne'
      unfold c
      rw [← mul_div_assoc, mul_div_cancel₀ _ hn]

private theorem periodic_sum_control {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (x : ℕ) (hblock : ∀ j : ℕ, (∑ k ∈ range M, f (j+k)) = (M : ℝ) / x) (n : ℕ) :
    |(∑ k ∈ range n, f k) - (n : ℝ) / x| ≤ (M : ℝ) / x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < M
    · have hsum : (∑ k ∈ range n, f k) ≤ (M : ℝ) / x := by
        have he : (∑ k ∈ range M, f k) = (M : ℝ) / x := by simpa using hblock 0
        rw [← he]
        exact sum_le_sum_of_subset_of_nonneg (range_mono hn.le) (fun i _ _ => hf i)
      have hn' : (n : ℝ) / x ≤ (M : ℝ) / x :=
        div_le_div_of_nonneg_right (by exact_mod_cast hn.le) (Nat.cast_nonneg _)
      have hnn : (0 : ℝ) ≤ (n : ℝ) / x := by positivity
      have hp : 0 ≤ ∑ k ∈ range n, f k := sum_nonneg fun k _ => hf k
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    rw [Nat.add_comm] at hr
    have hi := ih r (by omega)
    rw [hr, sum_range_add, hblock, Nat.cast_add, add_div, add_sub_add_right_eq_sub]
    exact hi

/-- 对任意与 M 互素的 d，整周期无误差，余项误差不超过一周期。 -/
theorem multiples_coprimeModel {M x d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hc : d.Coprime M) :
    |multiples x d (coprimeModel M x) - multiples x d (uniformWeight x)| ≤ (M : ℝ) / x := by
  rw [multiples_eq_sum_range hd, multiples_eq_sum_range hd]
  simp only [uniformWeight, sum_const, card_range, nsmul_eq_mul, mul_one_div]
  exact periodic_sum_control hM (fun k => coprimeModel M x (d * (k+1)))
    (fun _ => coprimeModel_nonneg _ _ _) x (coprimeModel_block hM hc x) _

theorem coprime_of_mem_rough {y x d M : ℕ} (hM : 0 < M) (hg : gpf M ≤ y)
    (hd : d ∈ rough y x) : d.Coprime M := by
  obtain ⟨hmem, _, hlarge⟩ := mem_filter.mp hd
  have hd0 : 0 < d := (mem_Icc.mp hmem).1
  by_contra h
  obtain ⟨p, hp, hpd, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have h1 := hlarge p (hp.mem_primeFactors hpd hd0.ne')
  have h2 : p ≤ gpf M :=
    (le_sup (f := id) (hp.mem_primeFactors hpM hM.ne')).trans (le_max_right _ _)
  exact h1.not_ge (h2.trans hg)

theorem discrepancy_coprimeModel {M y x : ℕ} (hM : 0 < M) (hg : gpf M ≤ y) :
    discrepancy y x (coprimeModel M x) (uniformWeight x) ≤
      ((rough y x).card : ℝ) * ((M : ℝ) / x) := by
  unfold discrepancy
  refine (sum_le_sum (g := fun _ => (M : ℝ) / x) ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
  intro d hd
  exact multiples_coprimeModel hM (mem_Icc.mp (mem_filter.mp hd).1).1
    (coprime_of_mem_rough hM hg hd)

#print axioms multiples_coprimeModel
#print axioms coprime_of_mem_rough
#print axioms discrepancy_coprimeModel

end
end OpenProblems.QEDM147
