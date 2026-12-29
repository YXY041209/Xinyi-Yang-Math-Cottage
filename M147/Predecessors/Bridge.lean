module

public import Predecessors.Concrete

@[expose] public section

namespace OpenProblems.QEDM147.Brun
open Filter Finset Real
noncomputable section

def numerator (B : ℝ) (x m : ℕ) : ℝ :=
  if ∀ p ∈ smallPrimes B x, ¬ p ∣ m+1 then (density (smallPrimes B x))⁻¹ else 0

def diff (B : ℝ) (x m : ℕ) : ℝ := numerator B x m - ArithmeticFunction.vonMangoldt (m+1)

theorem diff_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ x in atTop, ∀ m : ℕ, m ≤ x → |diff B x m| ≤ 2 * L x := by
  filter_upwards [small_mass hB (show (0:ℝ) < 1 by norm_num),tendsto_L.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with x h hl hx
  intro m hm
  rw [Real.rpow_one] at h
  have hd := (density_bounds _ (small_prime (x := x) (B := B))).1
  have he : 0 ≤ numerator B x m ∧ numerator B x m ≤ L x := by
    unfold numerator; split <;> constructor <;> first | positivity | assumption
  have hlog : Real.log (m+1 : ℕ) ≤ 2 * L x := by
    have ht : ((m+1:ℕ) : ℝ) ≤ 2 * x := by exact_mod_cast (show m+1 ≤ 2*x by omega)
    have hb := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by norm_num) (by positivity)] at hb
    unfold L at *
    linarith [Real.log_two_lt_d9]
  unfold diff
  rw [abs_le]
  constructor <;> linarith [ArithmeticFunction.vonMangoldt_le_log (n := m+1),
    ArithmeticFunction.vonMangoldt_nonneg (n := m+1)]

def part (F : ℕ → ℝ) (u : ℕ) := ∑ m ∈ Icc 1 (u - 1), F m

theorem part_sub (F : ℕ → ℝ) (u : ℕ) :
    part F u - part F (u/2) =
    ∑ m ∈ Icc 1 u, if u/2 < m+1 ∧ m+1 ≤ u then F m else 0 := by
  have he (v : ℕ) (hv : v ≤ u) :
      part F v = ∑ m ∈ Icc 1 u, if m+1 ≤ v then F m else 0 := by
    unfold part
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter,mem_Icc]
    omega
  rw [he u le_rfl,he _ (by omega),← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  split_ifs <;> first | omega | simp

theorem dyadic_sum (F : ℕ → ℝ) (x : ℕ) (D : ℝ) (hd : 0 ≤ D) (hl : 0 ≤ L x)
    (hf : ∀ m, m ≤ x → |F m| ≤ 2 * L x)
    (he : ∀ u : ℕ, Real.sqrt x < u → u ≤ x+1 →
      |∑ m ∈ Icc 1 u, if u/2 < m+1 ∧ m+1 ≤ u then F m else 0| ≤ D * u) :
    |∑ m ∈ Icc 1 x, F m| ≤ Real.sqrt x * (2 * L x) + 2 * D * (x+1 : ℕ) := by
  suffices h : ∀ u : ℕ, u ≤ x+1 → |part F u| ≤ Real.sqrt x * (2 * L x) + 2 * D * u by
    simpa only [part,Nat.add_sub_cancel] using h (x+1) le_rfl
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    rcases le_or_gt (u : ℝ) (Real.sqrt x) with h|h
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _m ∈ Icc 1 (u-1), 2 * L x :=
          sum_le_sum fun m hm => hf m (by have := (mem_Icc.mp hm).2; omega)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (by positivity)
          exact Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)
    have hup : 0 < u := Nat.cast_pos (α := ℝ) |>.mp ((Real.sqrt_nonneg _).trans_lt h)
    have hh := ih (u/2) (by omega) (by omega)
    have hsub := he u h hu
    rw [← part_sub] at hsub
    have hb : 2 * (↑(u/2 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 2*(u/2) ≤ u by omega)
    have he' := abs_sub_abs_le_abs_sub (part F u) (part F (u/2))
    linarith only [hsub,hh,he',mul_le_mul_of_nonneg_left hb hd]

theorem small_dyadic_error (C : ℝ) :
    Tendsto (fun x : ℕ =>
      (Real.sqrt x * (2 * L x) + 2 * (C / L x ^ 2) * (x+1 : ℕ)) / x) atTop (nhds 0) := by
  have ha := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have hb : Tendsto (fun x => C / L x ^ 2) atTop (nhds 0) :=
    by
      simp only [pow_two]
      exact tendsto_const_nhds.div_atTop (tendsto_L.atTop_mul_atTop₀ tendsto_L)
  have hc : Tendsto (fun x : ℕ => 1 + 1 / (x:ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  have h := ha.add ((hb.const_mul 2).mul hc)
  simp only [mul_zero,zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
  simp only [Function.comp_apply,L,Nat.cast_add,Nat.cast_one,← Real.sqrt_eq_rpow]
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) x)
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hx : (0:ℝ) < x)
  rw [add_div]
  congr 1
  · field_simp
    nlinarith [congrArg (fun z => z * Real.log x) he]
  · field_simp

#print axioms diff_bound
#print axioms dyadic_sum
#print axioms small_dyadic_error
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Finset Filter Real
noncomputable section

/-- 在所需的实数截断区间上比较两个对数，供所有实指数共用。 -/
theorem family_log_bounds :
    ∀ᶠ x : ℕ in atTop, ∀ t : ℝ, Real.sqrt x / 2 ≤ t → t ≤ x →
      1 ≤ Real.log t ∧ L x / 4 ≤ Real.log t ∧ Real.log t ≤ L x := by
  filter_upwards [tendsto_L.eventually_ge_atTop 4, eventually_gt_atTop (0 : ℕ)] with x hx hx0
  intro t ht htx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by positivity)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt (Nat.cast_nonneg x)] at hl
  change Real.log (x : ℝ) ≥ 4 at hx
  unfold L
  exact ⟨by linarith [Real.log_two_lt_d9], by linarith [Real.log_two_lt_d9],
    Real.log_le_log ht0 htx⟩

private theorem family_power_compare (a b : ℝ) (hb : 0 ≤ b) (hab : a < b) :
    ∀ᶠ x in atTop, ∀ z : ℝ, L x / 4 ≤ z → L x ^ a ≤ z ^ b := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_L).eventually_ge_atTop
      ((4 : ℝ) ^ b)] with x hx hg
  change (4 : ℝ)^b ≤ L x ^ (b-a) at hg
  intro z hz
  calc
    L x ^ a = L x ^ b / L x ^ (b-a) := by rw [← Real.rpow_sub hx, sub_sub_cancel]
    _ ≤ L x ^ b / (4 : ℝ)^b := div_le_div_of_nonneg_left (by positivity) (by positivity) hg
    _ = (L x / 4) ^ b := (Real.div_rpow hx.le (by norm_num) _).symm
    _ ≤ z ^ b := Real.rpow_le_rpow (by positivity) hz hb

/-- Hughes 低起点余因子估计中的参数区间，对所有截断 t 同时成立。 -/
theorem family_scale (C B : ℝ) (hB : 0 < B) :
    ∀ᶠ x : ℕ in atTop, ∀ t : ℝ, Real.sqrt x / 2 ≤ t → t ≤ x →
      C * Real.log (Real.log t) ≤ start x ∧
      start x ≤ Real.log t ^ (1/8 : ℝ) ∧
      (∀ i : Fin (nb x), 16 * width x i ≤ Real.log t ^ (31/100 : ℝ)) ∧
      Real.log t ^ B ≤ L x ^ B ∧
      L x ^ B ≤ Real.exp (Real.log t ^ (1-1/8 : ℝ)) := by
  filter_upwards [family_log_bounds, tendsto_L.eventually (eventually_gt_atTop 0),
    log_power_small (max C 0) 1 (show (0 : ℝ) < 1/10 by norm_num),
    log_power_small B 1 (show (0 : ℝ) < 1/10 by norm_num),
    family_power_compare (1/10) (1/8) (by norm_num) (by norm_num),
    family_power_compare (3/10) (31/100) (by norm_num) (by norm_num)]
    with x hl hx hc hb hs hw
  rw [pow_one] at hc hb
  intro t ht htx
  obtain ⟨h₁, h₂, h₃⟩ := hl t ht htx
  have hpos : 0 < Real.log t := by linarith
  have hstart : start x ≤ Real.log t ^ (1/8 : ℝ) := hs _ h₂
  refine ⟨?_,hstart,?_,Real.rpow_le_rpow hpos.le h₃ hB.le,?_⟩
  · exact (mul_le_mul (le_max_left C 0) (Real.log_le_log hpos h₃)
      (Real.log_nonneg h₁) (le_max_right _ _)).trans hc
  · exact fun i => (width_bounds x i).2.2.trans (hw _ h₂)
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_rpow hx]
    exact (hb.trans hstart).trans (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))

/-- 固定选取 k 段时，候选段组的数量至多为 log x。 -/
theorem nsub_bound (k : ℕ) :
    ∀ᶠ x in atTop, (((univ : Finset (Fin (nb x))).powersetCard k).card : ℝ) ≤ L x := by
  filter_upwards [growing.eventually (eventually_gt_atTop 0)] with x hx
  obtain ⟨hl,hs,hu⟩ := usable_at hx
  have hsub : (univ : Finset (Fin (nb x))).powersetCard k ⊆
      (univ : Finset (Fin (nb x))).powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hcard := card_le_card hsub
  rw [card_powerset, card_univ, Fintype.card_fin] at hcard
  calc
    _ ≤ (2 : ℝ) ^ nb x := by exact_mod_cast hcard
    _ ≤ (128 : ℝ) ^ nb x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 16 * (128 ^ nb x * start x) := by
      have hp : (0 : ℝ) ≤ 128 ^ nb x := by positivity
      nlinarith
    _ ≤ L x ^ (3/10 : ℝ) := hu
    _ ≤ L x := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hl (show (3/10 : ℝ) ≤ 1 by norm_num))

/-- 严格递增选出的区间满足 Hughes 定理的区间定义与幂次编号。 -/
theorem family_start_bands {x k : ℕ} (e : Fin k → Fin (nb x)) (he : StrictMono e) (t : ℝ)
    (hw : ∀ i : Fin (nb x), 16 * width x i ≤ Real.log t ^ (31/100 : ℝ)) :
    (∀ i : Fin k, intervalPrimes (width x (e i)) =
      (Finset.range (⌊Real.exp (16 * width x (e i))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (width x (e i)) < (p : ℝ))) ∧
    (∃ j : Fin k → ℕ, StrictMono j ∧ ∀ i : Fin k,
      width x (e i) = start x * (8 * 16) ^ (j i)) ∧
    (∀ i : Fin k, 16 * width x (e i) ≤ Real.log t ^ (31/100 : ℝ)) := by
  refine ⟨?_,⟨fun i => (e i).val + 1,?_,?_⟩,fun i => hw (e i)⟩
  · intro i
    ext p
    rw [intervalPrimes, mem_filter, mem_Icc, mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.1.one_le,h.1⟩,h.2⟩⟩
  · exact fun _ _ hij => Nat.succ_lt_succ (he hij)
  · intro i
    rw [width, show (8 : ℝ) * 16 = 128 by norm_num, mul_comm]

#print axioms family_scale
#print axioms nsub_bound
#print axioms family_start_bands
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Bands
open Finset
noncomputable section

variable {y : ℕ} (P : Bands y)

/-- 对每个区间组和每个余因子 h，以平移后的区间端点截取 Hughes 的内和。 -/
def inner (T : Finset (Fin P.N)) (g : ℕ → ℝ) (l u h : ℕ) : ℝ :=
  ∑ a ∈ Amp.A P.B T, if l < a*h+1 ∧ a*h+1 ≤ u then g (a*h) else 0

private theorem choice_pos {T : Finset (Fin P.N)} {a : ℕ} (ha : a ∈ Amp.A P.B T) :
    0 < a := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  apply prod_pos
  intro i _
  exact (P.prime i.val _ (mem_pi.mp hv _ i.property)).pos

private theorem rho_bounds (T : Finset (Fin P.N)) (h : ℕ) :
    0 ≤ (Amp.rho P.B T h : ℝ) ∧ (Amp.rho P.B T h : ℝ) ≤ 1 := by
  constructor
  · exact_mod_cast (Amp.rho_nonnegative (bands := P.B) (T := T) h)
  suffices Amp.rho P.B T h ≤ 1 by exact_mod_cast this
  unfold Amp.rho
  refine (mul_le_of_le_one_right (prod_nonneg (fun i _ => by positivity))
    (Amp.forbidden_le_one h)).trans ?_
  refine prod_le_one₀ (fun i _ => by positivity) ?_
  intro i _
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

/-- 对任意有界测试函数，展开后的函数仍有相同的上界。 -/
theorem expand_abs (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (m : ℕ) :
    |P.expand f m| ≤ 1 := by
  refine le_trans ?_ (P.mass_le_one m)
  unfold mass expand
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have h := (P.rho_bounds T (m/a)).1
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hf _) h

private def window (g : ℕ → ℝ) (l u m : ℕ) : ℝ :=
  if l < m+1 ∧ m+1 ≤ u then g m else 0

/-- 正整数 m 被 a 整除时，m ↦ m/a 在有限求和区间上具有逆映射 h ↦ ah。
余因子上界可延伸到 u，额外项由窗口函数消去。 -/
private theorem div_exchange (a l u : ℕ) (ha : 0 < a) (g r : ℕ → ℝ) :
    (∑ m ∈ Icc 1 u, if a ∣ m then window g l u m * r (m/a) else 0) =
      ∑ h ∈ Icc 1 u, window g l u (a*h) * r h := by
  rw [← sum_filter]
  let S := (Icc 1 u).filter (fun h => a*h ≤ u)
  calc
    _ = ∑ h ∈ S, window g l u (a*h) * r h := by
      refine sum_bij' (fun m _ => m/a) (fun h _ => a*h) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hi,hd⟩ := mem_filter.mp hm
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) ha,
          (Nat.div_le_self m a).trans h₂⟩, (Nat.mul_div_cancel' hd).le.trans h₂⟩
      · intro h hh
        obtain ⟨hi,hle⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha (mem_Icc.mp hi).1, hle⟩,
          dvd_mul_right _ _⟩
      · exact fun m hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
      · exact fun h _ => Nat.mul_div_cancel_left _ ha
      · intro m hm
        rw [Nat.mul_div_cancel' (mem_filter.mp hm).2]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro h hh hn
      have hgt : ¬a*h ≤ u := fun hle => hn (mem_filter.mpr ⟨hh,hle⟩)
      have hno : ¬(l < a*h+1 ∧ a*h+1 ≤ u) := by omega
      rw [window, ite_eq_right hno, zero_mul]

/-- 在一个给定区间组内，先对 m 的约数求和改为先对余因子 h 求和。 -/
private theorem inner_exchange (T : Finset (Fin P.N)) (g r : ℕ → ℝ) (l u : ℕ) :
    (∑ m ∈ Icc 1 u, window g l u m * (∑ a ∈ Amp.selectedDivisors P.B T m, r (m/a))) =
      ∑ h ∈ Icc 1 u, P.inner T g l u h * r h := by
  unfold Amp.selectedDivisors inner
  simp_rw [mul_sum, sum_filter, sum_mul]
  rw [sum_comm, sum_comm (s := Icc 1 u)]
  apply sum_congr rfl
  intro a ha
  exact div_exchange a l u (P.choice_pos ha) g r

/-- 将每个测试函数系数集中到相应的余因子上，保留区间及平移端点。 -/
theorem interval_eq (g f : ℕ → ℝ) (l u : ℕ) :
    (∑ m ∈ Icc 1 u, if l < m+1 ∧ m+1 ≤ u then g m * P.expand f m else 0) =
      ∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
        ∑ h ∈ Icc 1 u, P.inner T g l u h * ((Amp.rho P.B T h : ℝ) * f h) := by
  calc
    _ = ∑ m ∈ Icc 1 u, window g l u m * P.expand f m := by
      apply sum_congr rfl
      intro m _
      unfold window
      split <;> simp
    _ = _ := by
      unfold expand
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      simpa only [mul_sum] using P.inner_exchange T g
        (fun h => (Amp.rho P.B T h : ℝ) * f h) l u

/-- 去掉绝对值不超过一的余因子系数后，剩下 Hughes 型的内和绝对值之和。 -/
theorem interval_bound (g f : ℕ → ℝ) (l u : ℕ) (hf : ∀ h, |f h| ≤ 1) :
    |∑ m ∈ Icc 1 u, if l < m+1 ∧ m+1 ≤ u then g m * P.expand f m else 0| ≤
      ∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
        ∑ h ∈ Icc 1 u, |P.inner T g l u h| := by
  rw [P.interval_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  obtain ⟨h₀,h₁⟩ := P.rho_bounds T h
  rw [abs_mul, abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_right h₀ (hf h)).trans h₁)

#print axioms expand_abs
#print axioms interval_eq
#print axioms interval_bound

end
end OpenProblems.QEDM147.Bands



namespace OpenProblems.QEDM147.Brun
open Finset Filter Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
noncomputable section

def mWeight (x m : ℕ) : ℝ := vonMangoldt (m+1) / x

private theorem shifted_psi (x : ℕ) :
    ∑ m ∈ Icc 1 x, vonMangoldt (m+1) ≤ psi (↑(x+1 : ℕ)) := by
  rw [psi_eq_sum_Icc,Nat.floor_natCast]
  have hs : (Icc 1 x).image (fun m => m+1) ⊆ Icc 0 (x+1) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.add_le_add_right (mem_Icc.mp hm).2 _⟩
  have hi : Set.InjOn (fun m : ℕ => m + 1) ↑(Icc 1 x) := by
    intro i _ j _ hij
    exact Nat.add_right_cancel hij
  have h := sum_le_sum_of_subset_of_nonneg (f := fun n => vonMangoldt n) hs
    (fun n _ _ => vonMangoldt_nonneg)
  rw [sum_image hi] at h
  exact h

/-- 用非负测试函数 1-f 保留素数项，统一处理素数幂与右端点。 -/
private theorem shifted_gap (x : ℕ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    2 * theta x - (Nat.primeCounting x : ℝ) * Real.log x -
      Real.log x * (∑ p ∈ x.primesLE, f (p - 1)) ≤
      ∑ m ∈ Icc 1 x, vonMangoldt (m+1) * (1 - f m) := by
  let g (m : ℕ) := vonMangoldt (m+1) * (1 - f m)
  have hs : x.primesLE.image (fun p => p - 1) ⊆ Icc 1 x := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hp1 := Nat.two_le_of_mem_primesLE hp
    have hp2 := (Nat.mem_primesLE.mp hp).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hi : Set.InjOn (fun p : ℕ => p - 1) ↑x.primesLE := by
    intro i hi j hj hij
    have hi' := Nat.two_le_of_mem_primesLE hi
    have hj' := Nat.two_le_of_mem_primesLE hj
    change i-1 = j-1 at hij
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := g) hs (fun n _ _ =>
    mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr (abs_le.mp (hf n)).2))
  rw [sum_image hi] at h
  refine le_trans ?_ h
  have hc : (Nat.primeCounting x : ℝ) * Real.log x = ∑ _p ∈ x.primesLE, Real.log x := by
    rw [sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting]
  rw [theta_eq_sum_primesLE_log,hc,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum ?_
  intro p hp
  obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hp
  have hl : Real.log p ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hp2.pos) (Nat.cast_le.mpr hp1)
  unfold g
  rw [Nat.sub_add_cancel hp2.one_lt.le,vonMangoldt_apply_prime hp2]
  have h0 : 0 ≤ 1 + f (p - 1) := by linarith [(abs_le.mp (hf (p-1))).1]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) h0]

private theorem primeAverage_abs {x : ℕ} (hπ : 0 < Nat.primeCounting x)
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) : |primeAverage x f| ≤ 1 := by
  have hπ' : 0 < (Nat.primeCounting x : ℝ) := by exact_mod_cast hπ
  rw [primeAverage, abs_div, abs_of_pos hπ', div_le_iff₀ hπ',one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun p _ => hf (p - 1))).trans ?_
  simp [Nat.primesLE_card_eq_primeCounting]

def primeScale (x : ℕ) : ℝ := (Nat.primeCounting x : ℝ) * Real.log x / x

def primeError (x : ℕ) : ℝ := psi (↑(x+1 : ℕ)) / x + primeScale x -
  2 * (theta x / x) + |primeScale x - 1|

/-- 误差上界与测试函数无关。 -/
theorem mangoldt_estimate {x : ℕ} (hx : 0 < x) (hπ : 0 < Nat.primeCounting x)
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    weighted x (mWeight x) f - primeAverage x f ≤ primeError x := by
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have hπ' : 0 < (Nat.primeCounting x : ℝ) := by exact_mod_cast hπ
  have h := shifted_gap x f hf
  simp only [mul_sub,mul_one,sum_sub_distrib] at h
  have hscale : (Nat.primeCounting x : ℝ) * primeAverage x f =
      ∑ p ∈ x.primesLE, f (p - 1) := by
    rw [primeAverage,mul_div_cancel₀ _ hπ'.ne']
  rw [← hscale] at h
  have hb : weighted x (mWeight x) f ≤ psi (↑(x+1 : ℕ)) / x + primeScale x -
      2 * (theta x / x) + primeScale x * primeAverage x f := by
    simp only [weighted,mWeight,div_mul_eq_mul_div,← sum_div,primeScale]
    field_simp
    linarith only [h,shifted_psi x]
  have hc : (primeScale x - 1) * primeAverage x f ≤ |primeScale x - 1| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (primeAverage_abs hπ f hf)
  unfold primeError
  linarith only [hb,hc]

theorem primeScale_limit : Tendsto primeScale atTop (nhds 1) := by
  have h := tendsto_theta_div_atTop.add
    isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  rw [add_zero] at h
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr ?_
  intro x
  simp only [Function.comp_apply,id_eq,Nat.floor_natCast,primeScale]
  ring

theorem primeError_limit : Tendsto primeError atTop (nhds 0) := by
  have ht : Tendsto (fun x : ℕ => theta x / x) atTop (nhds 1) :=
    tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun x : ℕ => ((↑(x+1 : ℕ)) : ℝ) / x) atTop (nhds 1) := by
    have hi : Tendsto (fun x : ℕ => (1:ℝ) / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := hi.const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self hx'.ne']
  have hp : Tendsto (fun x : ℕ => psi (↑(x+1 : ℕ)) / x) atTop (nhds 1) := by
    have hs : Tendsto (fun x : ℕ => ((↑(x+1 : ℕ)) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h := (tendsto_psi_div_atTop.comp hs).mul ha
    rw [one_mul] at h
    refine h.congr ?_
    intro x
    simp only [Function.comp_apply]
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  have h := ((hp.add primeScale_limit).sub (ht.const_mul 2)).add
    (primeScale_limit.sub_const 1).abs
  rw [show (1 : ℝ) + 1 - 2 * 1 + |1 - 1| = 0 by norm_num] at h
  exact h

theorem mangoldt_uniform (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      weighted x (mWeight x) f - δ ≤ primeAverage x f := by
  filter_upwards [primeError_limit.eventually_lt_const hd,
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with x he hπ hx
  intro f hf
  linarith only [mangoldt_estimate hx hπ f hf,he]

#print axioms mangoldt_estimate
#print axioms primeError_limit
#print axioms mangoldt_uniform
end
end OpenProblems.QEDM147.Brun

namespace OpenProblems.QEDM147.Brun
open Finset Filter Real
noncomputable section

/-- 对每个 k 元区间子集的冯·曼戈尔特函数与筛模型之差，保持一致的分段估计。 -/
def DyadicEstimate : Prop :=
  ∃ (B : ℝ) (k : ℕ) (C : ℝ), 0 < B ∧ 1 ≤ k ∧ 0 ≤ C ∧
    ∀ᶠ x : ℕ in atTop, ∀ u : ℕ, Real.sqrt x < u → u ≤ x+1 →
      ∀ T ∈ (univ : Finset (Fin (family k x).N)).powersetCard (family k x).K,
        ∑ h ∈ Icc 1 u, |(family k x).inner T (diff B x) (u/2) u h| ≤
          C * (u : ℝ) / (L x)^3

theorem difference_eq (B : ℝ) (x : ℕ) (F : ℕ → ℝ) :
    weighted x (weight B x) F - weighted x (mWeight x) F =
      (∑ m ∈ Icc 1 x, diff B x m * F m) / x := by
  unfold weighted
  rw [← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro m _
  have h : weight B x m = numerator B x m / x := by
    unfold weight model numerator
    split <;> simp
  rw [h, mWeight,diff]
  ring

theorem cofactor_of_dyadic (H : DyadicEstimate) : Cofactor := by
  obtain ⟨B,k,C,hB,hk,hC,he⟩ := H
  refine ⟨B,k,hB,hk,?_⟩
  intro δ hd
  filter_upwards [he, diff_bound hB, nsub_bound k, tendsto_L.eventually (eventually_gt_atTop 0),
    (small_dyadic_error C).eventually_lt_const (half_pos hd),
    mangoldt_uniform _ (half_pos hd)] with x hu hb hn hl herr hmg
  intro f hf
  let P := family k x
  let G := P.expand f
  have hg : ∀ m, |G m| ≤ 1 := P.expand_abs f hf
  have hf' : ∀ m, m ≤ x → |diff B x m * G m| ≤ 2 * L x := by
    intro m hm
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg m)).trans (hb m hm)
  have hseg (u : ℕ) (h₁ : Real.sqrt x < u) (h₂ : u ≤ x+1) :
      |∑ m ∈ Icc 1 u, if u/2 < m+1 ∧ m+1 ≤ u then diff B x m * G m else 0| ≤
        C / L x ^ 2 * u := by
    refine (P.interval_bound (diff B x) f (u/2) u hf).trans ?_
    refine (sum_le_sum (hu u h₁ h₂)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ C * (u:ℝ) / L x ^ 3)).trans_eq ?_
    field_simp
  have ht := dyadic_sum (fun m => diff B x m * G m) x _
    (show 0 ≤ C / L x ^ 2 by positivity) hl.le hf' hseg
  have hdiff : weighted x (weight B x) G - weighted x (mWeight x) G ≤ δ / 2 := by
    rw [difference_eq]
    exact (div_le_div_of_nonneg_right ((le_abs_self _).trans ht) (Nat.cast_nonneg x)).trans herr.le
  change weighted x (weight B x) G - δ ≤ primeAverage x G
  linarith only [hdiff, hmg G hg]

theorem claim_of_dyadic (H : DyadicEstimate) : Claim :=
  claim_of_cofactor (cofactor_of_dyadic H)

#print axioms cofactor_of_dyadic
#print axioms claim_of_dyadic
end
end OpenProblems.QEDM147.Brun
