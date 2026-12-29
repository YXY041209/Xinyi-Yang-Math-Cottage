module

public import Mathlib

@[expose] public section

-- 根据 QED-M147 的数学题意重述，来源见 README.md。
namespace OpenProblems.QEDM147
noncomputable section

/-- 最大素因子。空集的情形取 1。 -/
def gpf (n : ℕ) : ℕ := max 1 (Finset.sup n.primeFactors id)

/-- 计算给定剩余类的素数样本数。 -/
def countRes (q a x : ℕ) : ℕ :=
  Finset.card (Finset.filter (fun p : ℕ => Nat.Prime p ∧ gpf (p - 1) % q = a % q) (Finset.range x.succ))

/-- QED-M147 的固定模数命题。 -/
def Claim : Prop :=
  ∀ (q a : ℕ), q ≥ 2 → a.Coprime q →
    Filter.Tendsto (fun x : ℕ => (countRes q a x : ℝ) / (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds (1 / (Nat.totient q : ℝ)))

end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

noncomputable section

/-- 最大素因子超过截断值且属于指定剩余类的指示函数。 -/
def largeHit (y q a n : ℕ) : ℝ :=
  if y < gpf n ∧ gpf n % q = a % q then 1 else 0

theorem gpf_mul {b h : ℕ} (hb : 0 < b) (hh : 0 < h) :
    gpf (b * h) = max (gpf b) (gpf h) := by
  unfold gpf
  rw [Nat.primeFactors_mul hb.ne' hh.ne', Finset.sup_union]
  refine eq_of_forall_ge_iff fun k => ?_
  simp only [max_le_iff]
  exact ⟨fun u => ⟨⟨u.1, u.2.1⟩, ⟨u.1, u.2.2⟩⟩,
    fun u => ⟨u.1.1, u.1.2, u.2.2⟩⟩

/-- 乘上一个最大素因子不超过截断值的正整数不改变指示函数。 -/
theorem largeHit_mul {y q a b h : ℕ} (hb : 0 < b) (hh : 0 < h) (hby : gpf b ≤ y) :
    largeHit y q a (b * h) = largeHit y q a h := by
  unfold largeHit
  rw [gpf_mul hb hh]
  by_cases hy : y < gpf h
  · rw [max_eq_right (hby.trans hy.le)]
  · have hm : max (gpf b) (gpf h) ≤ y := max_le hby (le_of_not_gt hy)
    simp only [not_lt.mpr hm, hy, false_and, ite_false]

end

end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Finset
noncomputable section

/-- 以非空集合最小元赋权的容斥系数。空集项为零。 -/
def minWeight (f : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  if hs : s.Nonempty then -((-1 : ℝ) ^ s.card) * f (s.min' hs) else 0

/-- 非空子集两两消去。两个子集只相差一个最大元。 -/
theorem sum_minWeight (f : ℕ → ℝ) (s : Finset ℕ) (p : ℕ)
    (hp : p ∈ s) (hmax : ∀ r ∈ s, r ≤ p) :
    ∑ t ∈ s.powerset, minWeight f t = f p := by
  let u := s.erase p
  have hu : p ∉ u := notMem_erase _ _
  have heq : insert p u = s := insert_erase hp
  conv_lhs => rw [← heq, sum_powerset_insert hu, ← sum_add_distrib]
  rw [sum_eq_single (∅ : Finset ℕ)]
  · simp [minWeight]
  · intro v hv hne
    have hs := mem_powerset.mp hv
    have hnv := nonempty_iff_ne_empty.mpr hne
    have hn : p ∉ v := fun h => hu (hs h)
    have hni : (insert p v).Nonempty := ⟨p, mem_insert_self _ _⟩
    have hmin : (insert p v).min' hni = v.min' hnv := by
      apply le_antisymm
      · exact min'_le _ _ (mem_insert_of_mem (min'_mem v hnv))
      · apply le_min'
        intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · exact hmax _ (mem_of_mem_erase (hs (min'_mem _ hnv)))
        · exact min'_le _ _ hb
    rw [minWeight, minWeight, dite_eq_left hnv, dite_eq_left hni, hmin, card_insert_of_notMem hn, pow_succ]
    ring
  · simp

def above (y n : ℕ) : Finset ℕ := n.primeFactors.filter (fun r => y < r)

def residue (q a r : ℕ) : ℝ := if r % q = a % q then 1 else 0

/-- 由题目中的 gpf 定义得到截断指示函数的容斥展开。 -/
theorem largeHit_eq_sum (y q a n : ℕ) (hy : 1 ≤ y) :
    largeHit y q a n =
      ∑ s ∈ (above y n).powerset, minWeight (residue q a) s := by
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
    simp [largeHit, h, residue]
  · have he : above y n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact h (lt_of_lt_of_le h2 (hup p h1))
    simp [he, largeHit, h, minWeight]

end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Finset
noncomputable section

/-- 不超过 x 的正整数中，取所有由不同的大素数相乘所得的数，允许空积。 -/
def rough (y x : ℕ) : Finset ℕ := (Icc 1 x).filter (fun d =>
    (∏ p ∈ d.primeFactors, p) = d ∧ ∀ p ∈ d.primeFactors, y < p)

/-- 容斥系数只依赖于除数，不依赖于原整数。 -/
def coeff (q a d : ℕ) : ℝ := minWeight (residue q a) d.primeFactors

theorem abs_coeff_le (q a d : ℕ) : |coeff q a d| ≤ 1 := by
  unfold coeff minWeight
  split
  · rw [abs_mul, abs_neg, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul]
    unfold residue
    split <;> simp
  · simp

theorem largeHit_eq_divisor_sum (y q a m x : ℕ) (hy : 1 ≤ y) (hm : 0 < m) (hmx : m ≤ x) :
    largeHit y q a m = ∑ d ∈ rough y x, if d ∣ m then coeff q a d else 0 := by
  rw [largeHit_eq_sum _ _ _ _ hy, ← Finset.sum_filter]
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
    unfold coeff
    rw [pf s hs]

/-- 以权函数 w 计数，按大素数乘积重新排列有限和。 -/
def weighted (x : ℕ) (w f : ℕ → ℝ) : ℝ := ∑ m ∈ Icc 1 x, w m * f m

def multiples (x d : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Icc 1 x, if d ∣ m then w m else 0

theorem weighted_expansion (y q a x : ℕ) (hy : 1 ≤ y) (w : ℕ → ℝ) :
    weighted x w (largeHit y q a) =
      ∑ d ∈ rough y x, coeff q a d * multiples x d w := by
  unfold weighted
  calc
    _ = ∑ m ∈ Icc 1 x, ∑ d ∈ rough y x,
        coeff q a d * (if d ∣ m then w m else 0) := by
      apply sum_congr rfl
      intro m hm
      rw [largeHit_eq_divisor_sum y q a m x hy (mem_Icc.mp hm).1
        (mem_Icc.mp hm).2, Finset.mul_sum]
      apply sum_congr rfl
      intro d _
      split <;> simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [multiples, Finset.mul_sum]

/-- 两套权函数在每个倍数集合上的差异总量。 -/
def discrepancy (y x : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ d ∈ rough y x, |multiples x d u - multiples x d v|

theorem weighted_difference_le (y q a x : ℕ) (hy : 1 ≤ y) (u v : ℕ → ℝ) :
    |weighted x u (largeHit y q a) - weighted x v (largeHit y q a)| ≤
      discrepancy y x u v := by
  rw [weighted_expansion y q a x hy u, weighted_expansion y q a x hy v,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro d _
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_coeff_le q a d)

end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Filter

/-!
## 从各既约余类的最终下界推出极限

对所有余类同时使用同一个误差。各项减去公共下界之后均非负，
所以任一项的剩余量至多为所有剩余量之和。
-/

private theorem finiteMassLimit (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ)
    (hsum : ∀ x, (∑ j ∈ s, f j x) ≤ 1)
    (hnorm : (s.card : ℝ) * c = 1)
    (hlo : ∀ j ∈ s, ∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, c - δ ≤ f j x)
    (i : ℕ) (hi : i ∈ s) : Tendsto (f i) atTop (nhds c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / ((s.card : ℝ) + 2)
  have hd : 0 < δ := by
    unfold δ
    positivity
  have he : δ * ((s.card : ℝ) + 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hn : 0 ≤ δ * (s.card : ℝ) := by positivity
  have hall : ∀ᶠ x in atTop, ∀ j ∈ s, c - δ ≤ f j x :=
    (Filter.eventually_all_finset s).mpr fun j hj => hlo j hj δ hd
  filter_upwards [hall] with x hx
  rw [Real.dist_eq, abs_lt]
  constructor
  · nlinarith only [hx i hi, he, hn, hd]
  · have hg : f i x - (c - δ) ≤ ∑ j ∈ s, (f j x - (c - δ)) :=
      Finset.single_le_sum (f := fun j => f j x - (c - δ))
        (fun j hj => sub_nonneg.mpr (hx j hj)) hi
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hg
    nlinarith only [hg, hsum x, hnorm, he, hd]

private def unitResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun b => Nat.Coprime q b)

/-- 每个素数至多被一个既约余类计入。 -/
private theorem sum_countRes_le (q x : ℕ) :
    (∑ b ∈ unitResidues q, countRes q b x) ≤ Nat.primeCounting x := by
  let ps := (Finset.range (x + 1)).filter Nat.Prime
  let g := fun p : ℕ => gpf (p - 1) % q
  calc
    _ = ∑ b ∈ unitResidues q, (ps.filter (fun p => g p = b)).card := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hbq : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      simp only [countRes, ps, g, Nat.mod_eq_of_lt hbq, Finset.filter_filter]
    _ = (ps.filter (fun p => g p ∈ unitResidues q)).card :=
      Finset.sum_card_fiberwise_eq_card_filter ps (unitResidues q) g
    _ ≤ ps.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Nat.primeCounting x :=
      (Nat.count_eq_card_filter_range Nat.Prime (x + 1)).symm

private theorem sum_ratio_le (q x : ℕ) :
    (∑ b ∈ unitResidues q,
      (countRes q b x : ℝ) / (Nat.primeCounting x : ℝ)) ≤ 1 := by
  by_cases hz : Nat.primeCounting x = 0
  · simp [hz]
  have hp : (0 : ℝ) < Nat.primeCounting x := by
    exact_mod_cast Nat.pos_of_ne_zero hz
  rw [← Finset.sum_div, ← Nat.cast_sum, div_le_iff₀ hp, one_mul]
  exact_mod_cast sum_countRes_le q x

/-- 只需对每个固定模数和既约余类证明任意精度的最终下界。 -/
theorem claim_of_lower_bounds
    (hlo : ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
        1 / (Nat.totient q : ℝ) - ε ≤
          (countRes q a x : ℝ) / (Nat.primeCounting x : ℝ)) : Claim := by
  intro q a hq ha
  have hq0 : 0 < q := by omega
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast (Nat.totient_pos.mpr hq0)
  have hcard : (unitResidues q).card = Nat.totient q :=
    (Nat.totient_eq_card_coprime q).symm
  have hnorm : ((unitResidues q).card : ℝ) * (1 / (Nat.totient q : ℝ)) = 1 := by
    rw [hcard, one_div, mul_inv_cancel₀ (ne_of_gt hφ)]
  have ha' : a % q ∈ unitResidues q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq0), ?_⟩
    apply Nat.Coprime.symm
    change Nat.gcd (a % q) q = 1
    rw [← Nat.gcd_rec q a]
    exact ha.symm
  have ht := finiteMassLimit (unitResidues q)
    (fun b x => (countRes q b x : ℝ) / (Nat.primeCounting x : ℝ))
    (1 / (Nat.totient q : ℝ)) (sum_ratio_le q) hnorm
    (fun b hb => hlo q b hq (Nat.Coprime.symm (Finset.mem_filter.mp hb).2))
    (a % q) ha'
  simpa only [countRes, Nat.mod_mod] using ht

#print axioms claim_of_lower_bounds

end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

noncomputable section

/-- 不超过 x 且 p − 1 的最大素因子不超过 y 的素数 p 的个数。 -/
def smallCount (y x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ gpf (p - 1) ≤ y)).card

/-- 若 r 为素数，则 2 的相应次幂不超过 n。非素数的指数恒为零。 -/
private theorem exponent_le_log_two {n x : ℕ} (hn : n ≠ 0) (hx : n ≤ x) (r : ℕ) :
    n.factorization r ≤ Nat.log 2 x := by
  by_cases hr : r.Prime
  · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc
      2 ^ n.factorization r ≤ r ^ n.factorization r := Nat.pow_le_pow_left hr.two_le _
      _ ≤ n := Nat.ordProj_le r hn
      _ ≤ x := hx
  · rw [Nat.factorization_eq_zero_of_not_prime n hr]
    exact Nat.zero_le _

/-- 截断点之外的指数可以从已知的最大素因子上界直接恢复为零。 -/
private theorem exponent_zero_above {n y r : ℕ} (hn : gpf n ≤ y) (hr : ¬ r ≤ y) :
    n.factorization r = 0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [Nat.support_factorization]
  intro hm
  unfold gpf at hn
  have hs : n.primeFactors.sup id ≤ y := (max_le_iff.mp hn).2
  exact hr ((Finset.le_sup (f := id) hm).trans hs)

/-- 用坐标 0 到 y 的指数向量编码 p − 1，给出固定 y 时的多对数上界。 -/
theorem smallCount_le (y x : ℕ) :
    smallCount y x ≤ (Nat.log 2 x + 1) ^ (y + 1) := by
  let s := (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ gpf (p - 1) ≤ y)
  have hmem (p : ↥s) :
      p.val ∈ Finset.range (x + 1) ∧ p.val.Prime ∧ gpf (p.val - 1) ≤ y :=
    Finset.mem_filter.mp p.property
  have htwo (p : ↥s) : 2 ≤ p.val := (hmem p).2.1.two_le
  have hn (p : ↥s) : p.val - 1 ≠ 0 := by
    have hp := htwo p
    omega
  have hx (p : ↥s) : p.val - 1 ≤ x := by
    have hp := Finset.mem_range.mp (hmem p).1
    omega
  let code : ↥s → Fin (y + 1) → Fin (Nat.log 2 x + 1) :=
    fun p i => ⟨(p.val - 1).factorization i.val,
      Nat.lt_succ_of_le (exponent_le_log_two (hn p) (hx p) i.val)⟩
  have hinj : Function.Injective code := by
    intro p q he
    have heq : p.val - 1 = q.val - 1 := by
      refine Nat.eq_of_factorization_eq (hn p) (hn q) ?_
      intro r
      by_cases hr : r ≤ y
      · exact congrArg Fin.val (congrFun he ⟨r, Nat.lt_succ_of_le hr⟩)
      · rw [exponent_zero_above (hmem p).2.2 hr, exponent_zero_above (hmem q).2.2 hr]
    apply Subtype.ext
    have hp := htwo p
    have hq := htwo q
    omega
  change s.card ≤ _
  have hc := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

#print axioms smallCount_le

end

end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Filter
open scoped Topology

/-- 固定次的二进制位数幂相对于素数计数趋于零。 -/
theorem tendsto_log_pow_div_primeCounting (k : ℕ) :
    Tendsto (fun x : ℕ =>
      ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ k / (Nat.primeCounting x : ℝ)) atTop (𝓝 0) := by
  have hpow (r : ℕ) :
      Tendsto (fun x : ℕ => Real.log (x : ℝ) ^ r / (x : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := r)).natCast_atTop.tendsto_div_nhds_zero
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 / Real.log 2
  have hC : 0 < C := div_pos (by norm_num) h₂
  have hbound : Tendsto (fun x : ℕ =>
      C ^ (k + 1) * (Real.log (x : ℝ) ^ (k + 1) / (x : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hpow (k + 1)).const_mul (C ^ (k + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · exact Eventually.of_forall fun x => by positivity
  have hsmall := (hpow 1).eventually_lt_const (show 0 < Real.log 2 / 4 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall] with x hx hs
  have hx₂ : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hl : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  rw [pow_one, div_lt_iff₀ hx₀] at hs
  have hlog : Real.log ((x : ℝ) + 1) ≤ 2 * Real.log (x : ℝ) := by
    have hsq : (x : ℝ) + 1 ≤ (x : ℝ) ^ 2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hsq
  have hπ : (x : ℝ) / (C * Real.log (x : ℝ)) ≤ (Nat.primeCounting x : ℝ) := by
    calc
      _ = ((x : ℝ) * Real.log 2 / 2) / Real.log (x : ℝ) := by
        unfold C
        field_simp
      _ ≤ ((x : ℝ) * Real.log 2 - Real.log ((x : ℝ) + 1)) / Real.log (x : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hl.le
      _ ≤ _ := Chebyshev.pi_ge x
  have hbits : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ C * Real.log (x : ℝ) := by
    have hb : (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb x 2
    have hone : 1 ≤ Real.log (x : ℝ) / Real.log 2 :=
      (one_le_div h₂).mpr (Real.log_le_log (by norm_num) hx₂)
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ 2 * (Real.log (x : ℝ) / Real.log 2) := by linarith
      _ = _ := by unfold C; ring
  calc
    _ ≤ (C * Real.log (x : ℝ)) ^ k / ((x : ℝ) / (C * Real.log (x : ℝ))) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbits k) (by positivity) hπ
    _ = _ := by rw [div_div_eq_mul_div, ← pow_succ, mul_pow, mul_div_assoc]

end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Filter

private theorem prime_gpf_of_gt_one {n : ℕ} (hn : 1 < gpf n) :
    (gpf n).Prime := by
  have hne : n.primeFactors.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [gpf, he] at hn
  obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup _ hne id
  have hp := Nat.prime_of_mem_primeFactors hr
  unfold gpf
  rw [he, id_eq, max_eq_right hp.one_lt.le]
  exact hp

/-- 非互素余类只可能来自有界的最大素因子。模零的同余即相等。 -/
private theorem gpf_le_of_nonCoprime {q a n : ℕ} (ha : ¬ Nat.Coprime a q)
    (hres : gpf n % q = a % q) : gpf n ≤ max (q + 1) a := by
  by_cases hq : q = 0
  · subst q
    simp only [Nat.mod_zero] at hres
    exact hres.le.trans (le_max_right _ _)
  by_contra! h
  have hp := prime_gpf_of_gt_one (n := n) (by omega)
  have hc : Nat.Coprime (gpf n) q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd
    omega
  apply ha
  apply Nat.Coprime.symm
  change Nat.gcd q a = 1
  rw [Nat.gcd_rec q a, ← hres, ← Nat.gcd_rec q (gpf n)]
  exact hc.symm

variable (hsmall : ∀ y : ℕ, Tendsto
  (fun x : ℕ => (smallCount y x : ℝ) / (Nat.primeCounting x : ℝ)) atTop (nhds 0))

include hsmall in
/-- 对任意固定模数，非互素余类在所有素数中的比例趋于零。 -/
theorem tendsto_countRes_nonCoprime_of_small (q a : ℕ) (ha : ¬ Nat.Coprime a q) :
    Tendsto (fun x : ℕ => (countRes q a x : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero (fun x => by positivity) ?_ (hsmall (max (q + 1) a))
  intro x
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold countRes smallCount
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hx, hprime, hres⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hx, hprime, gpf_le_of_nonCoprime ha hres⟩

private theorem countRes_two_partition (a x : ℕ) (ha : Nat.Coprime a 2) :
    countRes 2 a x + countRes 2 0 x = Nat.primeCounting x := by
  have hodd : a % 2 ≠ 0 := fun h =>
    (Nat.prime_two.coprime_iff_not_dvd.mp ha.symm) (Nat.dvd_of_mod_eq_zero h)
  have hnot (n : ℕ) : (¬ n % 2 = a % 2) ↔ n % 2 = 0 % 2 := by omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.range (x + 1)).filter Nat.Prime) (fun p => gpf (p - 1) % 2 = a % 2)
  rw [show Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card from
    Nat.count_eq_card_filter_range Nat.Prime (x + 1)]
  simpa only [countRes, Finset.filter_filter, hnot] using hpart

include hsmall in
/-- 模二只有一个既约余类，其比例是非互素余类比例的补数。 -/
theorem tendsto_countRes_two_of_small (a : ℕ) (ha : Nat.Coprime a 2) :
    Tendsto (fun x : ℕ => (countRes 2 a x : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds (1 / (Nat.totient 2 : ℝ))) := by
  have hz := tendsto_countRes_nonCoprime_of_small hsmall 2 0 (by decide)
  have ht : Tendsto (fun x : ℕ => 1 - (countRes 2 0 x : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  rw [Nat.totient_two, Nat.cast_one, div_one]
  apply ht.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with x hx
  have hne : (Nat.primeCounting x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : (countRes 2 a x : ℝ) + (countRes 2 0 x : ℝ) = Nat.primeCounting x := by
    exact_mod_cast countRes_two_partition a x ha
  change 1 - (countRes 2 0 x : ℝ) / (Nat.primeCounting x : ℝ) =
    (countRes 2 a x : ℝ) / (Nat.primeCounting x : ℝ)
  rw [sub_eq_iff_eq_add, ← add_div, he, div_self hne]

end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Filter

/-- 任意固定截断点以下的素数前驱在素数中占比为零。 -/
theorem smallCount_density_zero (y : ℕ) :
    Tendsto (fun x : ℕ => (smallCount y x : ℝ) / (Nat.primeCounting x : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero (fun x => by positivity) ?_ (tendsto_log_pow_div_primeCounting (y + 1))
  intro x
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast smallCount_le y x

/-- 非既约余类的极限。 -/
theorem countRes_nonCoprime (q a : ℕ) (ha : ¬ Nat.Coprime a q) :
    Tendsto (fun x : ℕ => (countRes q a x : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds 0) :=
  tendsto_countRes_nonCoprime_of_small smallCount_density_zero q a ha

/-- 原题中 q=2 的全部情形。 -/
theorem claim_two : ∀ a : ℕ, Nat.Coprime a 2 →
    Tendsto (fun x : ℕ => (countRes 2 a x : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds (1 / (Nat.totient 2 : ℝ))) :=
  tendsto_countRes_two_of_small smallCount_density_zero

#print axioms gpf_mul
#print axioms largeHit_mul
#print axioms largeHit_eq_sum
#print axioms smallCount_density_zero
#print axioms countRes_nonCoprime
#print axioms claim_two

end OpenProblems.QEDM147


/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Scott D. Hughes 等。Apache-2.0 许可全文见 LICENSE。
本地修改为合并模块并移除文件之间的 import，在 Lean 4.36.0 下验证。
-/

-- 原模块 AmpDefs

open scoped BigOperators

namespace Amp

def PrimeBands {N : ℕ} (bands : Fin N → Finset ℕ) : Prop :=
  ∀ i : Fin N, ∀ p ∈ bands i, Nat.Prime p

def DisjointBands {N : ℕ} (bands : Fin N → Finset ℕ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Disjoint (bands i) (bands j)

def omega {N : ℕ} (bands : Fin N → Finset ℕ) (i : Fin N) (n : ℕ) : ℕ :=
  ((bands i).filter (fun p => p ∣ n)).card

def varpi {N : ℕ} (bands : Fin N → Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => 1 ≤ omega bands i n)).card

def before {N : ℕ} (T : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ∉ T ∧ j.val < T.sup (fun i => i.val))

def F {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (n : ℕ) : ℚ :=
  (∏ i ∈ T, if 1 ≤ omega bands i n then (1 : ℚ) else 0) *
    ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0

def A {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) : Finset ℕ :=
  (T.pi bands).image (fun f => ∏ i ∈ T.attach, f i.val i.property)

def rho {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (h : ℕ) : ℚ :=
  (∏ i ∈ T, (1 + (omega bands i h : ℚ))⁻¹) *
    ∏ j ∈ before T, if omega bands j h = 0 then (1 : ℚ) else 0

def selectedDivisors {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : Finset ℕ :=
  (A bands T).filter (fun a => a ∣ n)

def divisorSum {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : ℚ :=
  ∑ a ∈ selectedDivisors bands T n, rho bands T (n / a)

def absDivisorSum {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : ℚ :=
  ∑ a ∈ selectedDivisors bands T n, |rho bands T (n / a)|

def NoSelectedSquare {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : Prop :=
  ∀ i ∈ T, ∀ p ∈ bands i, ¬ p ^ 2 ∣ n

def tiny : Fin 4 → Finset ℕ := ![{2, 3}, {5}, {7, 11}, ∅]

def DefsPins : Prop :=
  PrimeBands tiny ∧ DisjointBands tiny ∧
  omega tiny 0 12 = 2 ∧ omega tiny 0 4 = 1 ∧ omega tiny 2 0 = 2 ∧
  varpi tiny 30 = 2 ∧
  before ({0, 2} : Finset (Fin 4)) = {1} ∧
  F tiny {0, 2} 14 = 1 ∧ F tiny {0, 2} 70 = 0 ∧ F tiny {0, 3} 2 = 0 ∧
  rho tiny {0, 2} 6 = (1 / 3 : ℚ) ∧ rho tiny {0, 2} 30 = 0 ∧
  A tiny {0, 2} = {14, 21, 22, 33} ∧ A tiny {0, 3} = ∅ ∧
  selectedDivisors tiny {0, 2} 154 = {14, 22} ∧
  divisorSum tiny {0, 2} 154 = 1 ∧ absDivisorSum tiny {0, 2} 154 = 1 ∧
  F tiny {0} 0 = 1 ∧ rho tiny {0} 0 = (1 / 3 : ℚ) ∧
  divisorSum tiny {0} 0 = (2 / 3 : ℚ) ∧
  ¬ NoSelectedSquare tiny {0} 4 ∧ NoSelectedSquare tiny {0} 50

end Amp

-- 原模块 AmpStmt

open scoped BigOperators

namespace Amp

def PartI : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    PrimeBands bands → DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ,
      (if K ≤ varpi bands n then (1 : ℚ) else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K, F bands T n

def PartII : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    PrimeBands bands → DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ T : Finset (Fin N), T.card = K →
      ∀ n : ℕ, NoSelectedSquare bands T n →
        F bands T n = divisorSum bands T n

def PartIII : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    PrimeBands bands → DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ T : Finset (Fin N), T.card = K →
      ∀ n : ℕ, absDivisorSum bands T n ≤ (1 : ℚ)

end Amp

-- 原模块 AmpInitial

namespace Amp

theorem initial_exists {N K : ℕ} (S : Finset (Fin N)) (hK : K ≤ S.card) :
    ∃ T : Finset (Fin N), T.card = K ∧ T ⊆ S ∧
      ∀ i ∈ T, ∀ j ∈ S, j < i → j ∈ T := by
  classical
  let e := S.orderIsoOfFin rfl
  let f : Fin K → Fin N := fun i => (e (Fin.castLE hK i)).val
  let T := Finset.univ.image f
  have hf : Function.Injective f := by
    intro i j hij
    have he : e (Fin.castLE hK i) = e (Fin.castLE hK j) := Subtype.ext hij
    have hc := e.injective he
    exact Fin.ext (congrArg (fun x : Fin S.card => x.val) hc)
  refine ⟨T, ?_, ?_, ?_⟩
  · simp [T, Finset.card_image_of_injective _ hf]
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact (e (Fin.castLE hK a)).property
  · intro i hi j hj hji
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    let b : Fin S.card := e.symm ⟨j, hj⟩
    have hb : b < Fin.castLE hK a := by
      apply e.lt_iff_lt.mp
      change (e b).val < (e (Fin.castLE hK a)).val
      simpa [b, f] using hji
    have hbK : b.val < K := lt_trans hb a.isLt
    refine Finset.mem_image.mpr ⟨⟨b.val, hbK⟩, Finset.mem_univ _, ?_⟩
    change (e (Fin.castLE hK ⟨b.val, hbK⟩)).val = j
    have hc : Fin.castLE hK ⟨b.val, hbK⟩ = b := Fin.ext rfl
    rw [hc]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)

theorem initial_unique {N : ℕ} {S T U : Finset (Fin N)}
    (hT : T ⊆ S) (hU : U ⊆ S) (hcard : T.card = U.card)
    (hTi : ∀ i ∈ T, ∀ j ∈ S, j < i → j ∈ T)
    (hUi : ∀ i ∈ U, ∀ j ∈ S, j < i → j ∈ U) : T = U := by
  classical
  by_cases hTU : T ⊆ U
  · exact Finset.eq_of_subset_of_card_le hTU hcard.ge
  · obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp hTU
    have hUT : U ⊆ T := by
      intro j hjU
      rcases lt_trichotomy j i with hji | hji | hij
      · exact hTi i hiT j (hU hjU) hji
      · exact hji ▸ hiT
      · exact (hiU (hUi j hjU i (hT hiT) hij)).elim
    exact (Finset.eq_of_subset_of_card_le hUT hcard.le).symm

end Amp

-- 原模块 AmpSupport

open scoped BigOperators

namespace Amp

theorem F_indicator {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) :
    F bands T n = if (∀ i ∈ T, 1 ≤ omega bands i n) ∧
      (∀ j ∈ before T, omega bands j n = 0) then (1 : ℚ) else 0 := by
  classical
  rw [F, Finset.prod_boole, Finset.prod_boole]
  split_ifs <;> simp_all

theorem F_zero_or_one {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) : F bands T n = 0 ∨ F bands T n = 1 := by
  rw [F_indicator]
  split_ifs <;> simp

theorem F_one_iff {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) :
    F bands T n = 1 ↔ (∀ i ∈ T, 1 ≤ omega bands i n) ∧
      (∀ j ∈ before T, omega bands j n = 0) := by
  rw [F_indicator]
  split_ifs <;> simp_all

theorem F_one_iff_initial {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (n : ℕ) :
    F bands T n = 1 ↔
      T ⊆ Finset.univ.filter (fun i => 1 ≤ omega bands i n) ∧
      ∀ i ∈ T, ∀ j ∈ Finset.univ.filter (fun j => 1 ≤ omega bands j n),
        j < i → j ∈ T := by
  classical
  rw [F_one_iff]
  constructor
  · rintro ⟨hT, hB⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i hi⟩
    · intro i hi j hj hji
      by_contra hjT
      have hjB : j ∈ before T := by
        simp only [before, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjT, lt_of_lt_of_le hji (Finset.le_sup hi)⟩
      have hp := (Finset.mem_filter.mp hj).2
      have hz := hB j hjB
      omega
  · rintro ⟨hT, hI⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (Finset.mem_filter.mp (hT hi)).2
    · intro j hj
      have hj' : j ∉ T ∧ j.val < T.sup (fun i => i.val) := by
        simpa only [before, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      by_contra hn
      have hp : 1 ≤ omega bands j n := by omega
      obtain ⟨i, hi, hji⟩ := Finset.lt_sup_iff.mp hj'.2
      exact hj'.1 (hI i hi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hji)

end Amp

-- 原模块 AmpPartIProof

open scoped BigOperators

namespace Amp

/-- The identity also holds at K = 0 and for arbitrary bands. -/
theorem partI_general {N : ℕ} (bands : Fin N → Finset ℕ) (K n : ℕ) :
    (if K ≤ varpi bands n then (1 : ℚ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K, F bands T n := by
  classical
  let S := Finset.univ.filter (fun i => 1 ≤ omega bands i n)
  by_cases hK : K ≤ varpi bands n
  · obtain ⟨T, hcard, hTS, hTi⟩ := initial_exists S hK
    have hFT : F bands T n = 1 := (F_one_iff_initial bands T n).mpr ⟨hTS, hTi⟩
    have hmem : T ∈ (Finset.univ : Finset (Fin N)).powersetCard K :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    rw [ite_eq_left hK]
    symm
    rw [Finset.sum_eq_single T]
    · exact hFT
    · intro U hU hne
      rcases F_zero_or_one bands U n with hz | ho
      · exact hz
      · have hUI := (F_one_iff_initial bands U n).mp ho
        have hUC := (Finset.mem_powersetCard.mp hU).2
        have heq : U = T := initial_unique hUI.1 hTS (hUC.trans hcard.symm) hUI.2 hTi
        exact (hne heq).elim
    · intro habs
      exact (habs hmem).elim
  · rw [ite_eq_right hK]
    symm
    apply Finset.sum_eq_zero
    intro T hT
    rcases F_zero_or_one bands T n with hz | ho
    · exact hz
    · have hTS := ((F_one_iff_initial bands T n).mp ho).1
      have hcard := (Finset.mem_powersetCard.mp hT).2
      have hbound := Finset.card_le_card hTS
      have : K ≤ varpi bands n := by
        simpa only [hcard, varpi] using hbound
      exact (hK this).elim

theorem partI_proof : PartI := by
  intro N bands _ _ K _ n
  exact partI_general bands K n

end Amp

-- 原模块 AmpProducts243

open scoped BigOperators

namespace Amp

private theorem prime_dvd_product {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℕ) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ ∏ x ∈ s, g x ↔ ∃ x ∈ s, p ∣ g x := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih => simp [Finset.prod_insert ha, hp.dvd_mul, ih]

private theorem coprime_product_dvd {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℕ) {n : ℕ}
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (g x) (g y))
    (hd : ∀ x ∈ s, g x ∣ n) : (∏ x ∈ s, g x) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro x hx
      exact hc a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
        (by intro h; subst x; exact ha hx)
    · exact hd a (Finset.mem_insert_self _ _)
    · apply ih
      · intro x hx y hy hxy
        exact hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      · intro x hx
        exact hd x (Finset.mem_insert_of_mem hx)

variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}

lemma choice_ne (hb : DisjointBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands)
    {g : ∀ i ∈ T, ℕ} (hg : g ∈ T.pi bands)
    {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    f i hi ≠ g j hj := by
  intro h
  have hfi := Finset.mem_pi.mp hf i hi
  have hgj := Finset.mem_pi.mp hg j hj
  exact Finset.disjoint_left.mp (hb i j hij) hfi (h ▸ hgj)

lemma prime_dvd_choice (hp : PrimeBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands) {p : ℕ} (hpp : Nat.Prime p) :
    p ∣ (∏ i ∈ T.attach, f i.val i.property) ↔ ∃ i, ∃ hi : i ∈ T, p = f i hi := by
  rw [prime_dvd_product _ _ hpp]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i.val, i.property, (Nat.prime_dvd_prime_iff_eq hpp
      (hp i.val _ (Finset.mem_pi.mp hf i.val i.property))).mp h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, Finset.mem_attach _ _, h ▸ dvd_rfl⟩

lemma choice_product_injective (hp : PrimeBands bands) (hb : DisjointBands bands) :
    Set.InjOn (fun f : ∀ i ∈ T, ℕ => ∏ i ∈ T.attach, f i.val i.property) (T.pi bands) := by
  intro f hf g hg heq
  change (∏ i ∈ T.attach, f i.val i.property) = (∏ i ∈ T.attach, g i.val i.property) at heq
  funext i hi
  have hprime := hp i _ (Finset.mem_pi.mp hf i hi)
  have hd : f i hi ∣ ∏ j ∈ T.attach, g j.val j.property := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun j : T => f j.val j.property)
      (Finset.mem_attach T ⟨i, hi⟩)
  obtain ⟨j, hj, he⟩ := (prime_dvd_choice hp hg hprime).mp hd
  have hij : i = j := by
    by_contra h
    exact choice_ne hb hf hg hi hj h he
  subst j
  exact he

lemma choice_product_dvd_iff (hp : PrimeBands bands) (hb : DisjointBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands) {n : ℕ} :
    (∏ i ∈ T.attach, f i.val i.property) ∣ n ↔ ∀ i (hi : i ∈ T), f i hi ∣ n := by
  constructor
  · intro h i hi
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : T => f j.val j.property)
      (Finset.mem_attach T ⟨i, hi⟩)) h
  · intro h
    apply coprime_product_dvd
    · intro i _ j _ hij
      apply (Nat.coprime_primes (hp i.val _ (Finset.mem_pi.mp hf i.val i.property))
        (hp j.val _ (Finset.mem_pi.mp hf j.val j.property))).mpr
      exact choice_ne hb hf hf i.property j.property
        (by intro he; apply hij; exact Subtype.ext he)
    · intro i _
      exact h i.val i.property

lemma selectedDivisors_image (hp : PrimeBands bands) (hb : DisjointBands bands) (n : ℕ) :
    selectedDivisors bands T n =
      (T.pi (fun i => (bands i).filter (fun p => p ∣ n))).image
        (fun f => ∏ i ∈ T.attach, f i.val i.property) := by
  classical
  ext a
  simp only [selectedDivisors, Finset.mem_filter, A, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hd⟩
    refine ⟨f, Finset.mem_pi.mpr ?_, rfl⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hf i hi,
      (choice_product_dvd_iff hp hb hf).mp hd i hi⟩
  · rintro ⟨f, hf, rfl⟩
    have hf' : f ∈ T.pi bands := Finset.mem_pi.mpr
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_pi.mp hf i hi)).1)
    exact ⟨⟨f, hf', rfl⟩, (choice_product_dvd_iff hp hb hf').mpr
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_pi.mp hf i hi)).2)⟩

lemma card_selectedDivisors (hp : PrimeBands bands) (hb : DisjointBands bands) (n : ℕ) :
    (selectedDivisors bands T n).card = ∏ i ∈ T, omega bands i n := by
  classical
  rw [selectedDivisors_image hp hb, Finset.card_image_of_injOn]
  · exact Finset.card_pi _ _
  · intro f hf g hg he
    apply choice_product_injective hp hb ?_ ?_ he
    · exact Finset.mem_pi.mpr fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_pi.mp hf i hi)).1
    · exact Finset.mem_pi.mpr fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_pi.mp hg i hi)).1

end Amp

-- 原模块 AmpQuotients243

open scoped BigOperators

namespace Amp

variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}

lemma band_dvd_choice_iff (hp : PrimeBands bands) (hb : DisjointBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands) {i : Fin N} {p : ℕ}
    (hpi : p ∈ bands i) :
    p ∣ (∏ j ∈ T.attach, f j.val j.property) ↔ ∃ hi : i ∈ T, p = f i hi := by
  rw [prime_dvd_choice hp hf (hp i p hpi)]
  constructor
  · rintro ⟨j, hj, he⟩
    have hij : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hb i j hij) hpi
        (he ▸ Finset.mem_pi.mp hf j hj)
    subst j
    exact ⟨hj, he⟩
  · rintro ⟨hi, he⟩
    exact ⟨i, hi, he⟩

lemma prime_dvd_quotient_iff {p a n : ℕ} (hp : Nat.Prime p) (ha : a ∣ n)
    (hpa : ¬ p ∣ a) : p ∣ n / a ↔ p ∣ n := by
  have hmul := Nat.mul_div_cancel' ha
  constructor
  · intro h
    rw [← hmul]
    exact dvd_mul_of_dvd_right h a
  · intro h
    rw [← hmul, hp.dvd_mul] at h
    exact h.resolve_left hpa

lemma quotient_filter_insert (hp : PrimeBands bands) (hb : DisjointBands bands)
    {f : ∀ j ∈ T, ℕ} (hf : f ∈ T.pi bands) {n : ℕ}
    (hd : (∏ j ∈ T.attach, f j.val j.property) ∣ n) {i : Fin N} (hi : i ∈ T) :
    (bands i).filter (fun p => p ∣ n) =
      insert (f i hi) ((bands i).filter (fun p => p ∣ n / (∏ j ∈ T.attach, f j.val j.property))) := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨hpi, hpn⟩ := Finset.mem_filter.mp h
    by_cases he : p = f i hi
    · exact Finset.mem_insert.mpr (Or.inl he)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨hpi, (prime_dvd_quotient_iff (hp i p hpi) hd ?_).mpr hpn⟩
      intro hpa
      obtain ⟨hi', he'⟩ := (band_dvd_choice_iff hp hb hf hpi).mp hpa
      exact he he'
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · subst p
      exact Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hf i hi,
        (choice_product_dvd_iff hp hb hf).mp hd i hi⟩
    · obtain ⟨hpi, hpd⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨hpi, ?_⟩
      rw [← Nat.mul_div_cancel' hd]
      exact dvd_mul_of_dvd_right hpd _

lemma omega_quotient_lower (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) {i : Fin N} (hi : i ∈ T) :
    omega bands i n ≤ 1 + omega bands i (n / a) := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  unfold omega
  rw [quotient_filter_insert hp hb hf hd hi]
  exact (Finset.card_insert_le _ _).trans (by omega)

lemma omega_quotient_exact (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n)
    (hs : NoSelectedSquare bands T n) {i : Fin N} (hi : i ∈ T) :
    omega bands i n = 1 + omega bands i (n / a) := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  unfold omega
  rw [quotient_filter_insert hp hb hf hd hi, Finset.card_insert_of_notMem]
  · omega
  · intro hm
    have hpd := (Finset.mem_filter.mp hm).2
    have hpa : f i hi ∣ ∏ j ∈ T.attach, f j.val j.property :=
      Finset.dvd_prod_of_mem (fun j : T => f j.val j.property)
        (Finset.mem_attach T ⟨i, hi⟩)
    apply hs i hi (f i hi) (Finset.mem_pi.mp hf i hi)
    have hmul := (Nat.dvd_div_iff_mul_dvd hd).mp hpd
    apply dvd_trans _ hmul
    simpa [pow_two] using Nat.mul_dvd_mul_right hpa (f i hi)

lemma omega_quotient_outside (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) {i : Fin N} (hi : i ∉ T) :
    omega bands i (n / a) = omega bands i n := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  unfold omega
  congr 1
  ext p
  by_cases hpi : p ∈ bands i
  · have hnot : ¬ p ∣ ∏ j ∈ T.attach, f j.val j.property := by
      intro h
      obtain ⟨hi', _⟩ := (band_dvd_choice_iff hp hb hf hpi).mp h
      exact hi hi'
    simp only [Finset.mem_filter, hpi, true_and]
    exact prime_dvd_quotient_iff (hp i p hpi) hd hnot
  · simp [hpi]

lemma omega_positive_of_selected (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) {i : Fin N} (hi : i ∈ T) :
    1 ≤ omega bands i n := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  apply Finset.one_le_card.mpr
  exact ⟨f i hi, Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hf i hi,
    (choice_product_dvd_iff hp hb hf).mp hd i hi⟩⟩

end Amp

-- 原模块 AmpWeights243

open scoped BigOperators

namespace Amp

variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}

lemma rho_nonnegative (n : ℕ) : 0 ≤ rho bands T n := by
  unfold rho
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i hi
    positivity
  · apply Finset.prod_nonneg
    intro j hj
    split_ifs <;> norm_num

lemma forbidden_nonnegative (n : ℕ) :
    0 ≤ ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  apply Finset.prod_nonneg
  intro j hj
  split_ifs <;> norm_num

lemma forbidden_le_one (n : ℕ) :
    (∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0) ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro j hj
    split_ifs <;> norm_num
  · intro j hj
    split_ifs <;> norm_num

lemma forbidden_quotient (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) :
    (∏ j ∈ before T, if omega bands j (n / a) = 0 then (1 : ℚ) else 0) =
    ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [omega_quotient_outside hp hb ha (Finset.mem_filter.mp hj).2.1]

lemma rho_quotient_upper (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) :
    rho bands T (n / a) ≤
      (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) *
      ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  unfold rho
  rw [forbidden_quotient hp hb ha]
  apply mul_le_mul_of_nonneg_right _ (forbidden_nonnegative _)
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro i hi
    apply inv_anti₀
    · have h := omega_positive_of_selected hp hb ha hi
      exact_mod_cast (show 0 < omega bands i n by omega)
    · exact_mod_cast omega_quotient_lower hp hb ha hi

lemma rho_quotient_value (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) (hs : NoSelectedSquare bands T n) :
    rho bands T (n / a) =
      (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) *
      ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  unfold rho
  rw [forbidden_quotient hp hb ha]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  exact_mod_cast (omega_quotient_exact hp hb ha hs hi).symm

lemma selectedDivisors_empty_of_zero (hp : PrimeBands bands) (hb : DisjointBands bands)
    {n : ℕ} {i : Fin N} (hi : i ∈ T) (hz : omega bands i n = 0) :
    selectedDivisors bands T n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := omega_positive_of_selected hp hb ha hi
  omega

lemma F_zero_of_zero {n : ℕ} {i : Fin N} (hi : i ∈ T) (hz : omega bands i n = 0) :
    F bands T n = 0 := by
  unfold F
  have hprod : (∏ j ∈ T, if 1 ≤ omega bands j n then (1 : ℚ) else 0) = 0 := by
    apply Finset.prod_eq_zero_iff.mpr
    exact ⟨i, hi, by simp [hz]⟩
  rw [hprod, zero_mul]

lemma F_value_of_positive {n : ℕ} (hm : ∀ i ∈ T, 1 ≤ omega bands i n) :
    F bands T n = ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
  unfold F
  have hprod : (∏ i ∈ T, if 1 ≤ omega bands i n then (1 : ℚ) else 0) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [hm i hi]
  rw [hprod, one_mul]

lemma count_inverse_cancel (hp : PrimeBands bands) (hb : DisjointBands bands)
    {n : ℕ} (hm : ∀ i ∈ T, 1 ≤ omega bands i n) :
    ((selectedDivisors bands T n).card : ℚ) * (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) = 1 := by
  rw [card_selectedDivisors hp hb, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  apply mul_inv_cancel₀
  exact_mod_cast (show omega bands i n ≠ 0 by have h := hm i hi; omega)

end Amp

-- 原模块 AmpResults243

open scoped BigOperators

namespace Amp

lemma divisorSum_identity (N : ℕ) (bands : Fin N → Finset ℕ)
    (hp : PrimeBands bands) (hb : DisjointBands bands) (T : Finset (Fin N))
    (n : ℕ) (hs : NoSelectedSquare bands T n) :
    F bands T n = divisorSum bands T n := by
  by_cases hm : ∀ i ∈ T, 1 ≤ omega bands i n
  · rw [F_value_of_positive hm]
    unfold divisorSum
    rw [Finset.sum_congr rfl (fun a ha => rho_quotient_value hp hb ha hs)]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, count_inverse_cancel hp hb hm, one_mul]
  · push Not at hm
    obtain ⟨i, hi, hz⟩ := hm
    have hz' : omega bands i n = 0 := by omega
    rw [F_zero_of_zero hi hz']
    simp [divisorSum, selectedDivisors_empty_of_zero hp hb hi hz']

lemma absDivisorSum_bound (N : ℕ) (bands : Fin N → Finset ℕ)
    (hp : PrimeBands bands) (hb : DisjointBands bands) (T : Finset (Fin N)) (n : ℕ) :
    absDivisorSum bands T n ≤ (1 : ℚ) := by
  by_cases hm : ∀ i ∈ T, 1 ≤ omega bands i n
  · unfold absDivisorSum
    calc
      (∑ a ∈ selectedDivisors bands T n, |rho bands T (n / a)|) ≤
          ∑ _a ∈ selectedDivisors bands T n,
            (∏ i ∈ T, (omega bands i n : ℚ)⁻¹) *
            ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        rw [abs_of_nonneg (rho_nonnegative _)]
        exact rho_quotient_upper hp hb ha
      _ = ∏ j ∈ before T, if omega bands j n = 0 then (1 : ℚ) else 0 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, count_inverse_cancel hp hb hm, one_mul]
      _ ≤ 1 := forbidden_le_one _
  · push Not at hm
    obtain ⟨i, hi, hz⟩ := hm
    have hz' : omega bands i n = 0 := by omega
    simp [absDivisorSum, selectedDivisors_empty_of_zero hp hb hi hz']

theorem partII243 : Amp.PartII := by
  intro N bands hp hb K hK T hT n hs
  exact divisorSum_identity N bands hp hb T n hs

theorem partIII243 : Amp.PartIII := by
  intro N bands hp hb K hK T hT n
  exact absDivisorSum_bound N bands hp hb T n

end Amp

#print axioms Amp.partI_proof
#print axioms Amp.partII243
#print axioms Amp.partIII243


namespace OpenProblems.QEDM147
open Finset
noncomputable section

variable {N : ℕ} {bands : Fin N → Finset ℕ} {y : ℕ}

/-- 由各素数区间选出的乘积没有超过 y 的素因子。 -/
theorem selected_small (hy : 1 ≤ y) (hp : Amp.PrimeBands bands)
    (hband : ∀ i, ∀ p ∈ bands i, p ≤ y) {T : Finset (Fin N)} {b : ℕ}
    (hb : b ∈ Amp.A bands T) : gpf b ≤ y := by
  unfold Amp.A at hb
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
  refine max_le hy (Finset.sup_le ?_)
  intro p hmem
  have hpr := Nat.prime_of_mem_primeFactors hmem
  have hd := (Nat.mem_primeFactors.mp hmem).2.1
  obtain ⟨i,hi,rfl⟩ := (Amp.prime_dvd_choice hp hf hpr).mp hd
  exact hband i _ (Finset.mem_pi.mp hf i hi)

/-- 单组区间上的截断指示函数可以完全移到余因子上。 -/
theorem hit_on_selection (hy : 1 ≤ y) (hp : Amp.PrimeBands bands)
    (hband : ∀ i, ∀ p ∈ bands i, p ≤ y) {T : Finset (Fin N)} {m b : ℕ}
    (hm : 0 < m) (hb : b ∈ Amp.selectedDivisors bands T m) (q a : ℕ) :
    largeHit y q a m = largeHit y q a (m / b) := by
  obtain ⟨hsel, hd⟩ := Finset.mem_filter.mp hb
  have hb0 := Nat.pos_of_dvd_of_pos hd hm
  have hq0 : 0 < m / b := Nat.div_pos (Nat.le_of_dvd hm hd) hb0
  have h := largeHit_mul (q := q) (a := a) hb0 hq0 (selected_small hy hp hband hsel)
  rwa [Nat.mul_div_cancel' hd] at h

/-- 论文式 (2)。T 在所有 K 元区间子集中变化，右边只测试 m / b。 -/
theorem hit_amplifier (hy : 1 ≤ y) (hp : Amp.PrimeBands bands)
    (hb : Amp.DisjointBands bands) (hband : ∀ i, ∀ p ∈ bands i, p ≤ y)
    (K m q a : ℕ) (hm : 0 < m) (hk : K ≤ Amp.varpi bands m)
    (hs : ∀ i, ∀ p ∈ bands i, ¬ p ^ 2 ∣ m) :
    largeHit y q a m =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K,
        ∑ b ∈ Amp.selectedDivisors bands T m,
          (Amp.rho bands T (m / b) : ℝ) * largeHit y q a (m / b) := by
  have hbase := Amp.partI_general bands K m
  rw [ite_eq_left hk] at hbase
  have h1 : (1 : ℝ) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K, (Amp.F bands T m : ℝ) := by
    exact_mod_cast hbase
  calc
    _ = (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K,
          (Amp.F bands T m : ℝ)) * largeHit y q a m := by rw [← h1, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T _
      have hnosq : Amp.NoSelectedSquare bands T m := fun i _ => hs i
      rw [Amp.divisorSum_identity N bands hp hb T m hnosq, Amp.divisorSum, Rat.cast_sum,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hsel
      rw [hit_on_selection hy hp hband hm hsel q a]

#print axioms hit_amplifier
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
open Filter Finset
noncomputable section

/-- 从 p−1 上的截断指标直接得到题面计数的下界。 -/
def primeAverage (x : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ p ∈ x.primesLE, f (p - 1)) / (Nat.primeCounting x : ℝ)

theorem primeAverage_le_countRes (y q a x : ℕ) :
    primeAverage x (largeHit y q a) ≤ (countRes q a x : ℝ) / Nat.primeCounting x := by
  unfold primeAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : countRes q a x = (x.primesLE.filter
      (fun p => gpf (p-1) % q = a % q)).card := by
    rw [Nat.primesLE_eq_filter_range, Finset.filter_filter]
    rfl
  rw [e]
  calc
    _ ≤ ∑ p ∈ x.primesLE, if gpf (p-1) % q = a % q then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p _
      unfold largeHit
      by_cases h : gpf (p - 1) % q = a % q
      · simp only [h, and_true, ite_true]; split <;> simp
      · simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- 普通整数取均匀权重。 -/
def uniformWeight (x : ℕ) (_ : ℕ) : ℝ := 1 / (x : ℝ)

/-- 本定理明确列出未消去的三个分析前提。它不证明这些前提本身。 -/
theorem claim_of_estimates (Y : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hy : ∀ᶠ x in atTop, 1 ≤ Y x)
    (ordinary : ∀ q a : ℕ, 3 ≤ q → Nat.Coprime a q → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x in atTop, 1 / (Nat.totient q : ℝ) - δ ≤
        weighted x (uniformWeight x) (largeHit (Y x) q a))
    (sieve : Tendsto (fun x => discrepancy (Y x) x (w x) (uniformWeight x)) atTop (nhds 0))
    (shifted : ∀ q a : ℕ, 3 ≤ q → Nat.Coprime a q → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x in atTop, weighted x (w x) (largeHit (Y x) q a) - δ ≤
        primeAverage x (largeHit (Y x) q a)) :
    Claim := by
  apply claim_of_lower_bounds
  intro q a hq ha ε hε
  by_cases h : q = 2
  · subst q
    exact ((claim_two a ha).eventually_const_lt (sub_lt_self _ hε)).mono fun x hx => hx.le
  have h3 : 3 ≤ q := by omega
  have hd : 0 < ε / 3 := by positivity
  filter_upwards [hy, ordinary q a h3 ha _ hd, shifted q a h3 ha _ hd,
    sieve.eventually_lt_const hd] with x hx ho ht hs
  have ha' := weighted_difference_le (Y x) q a x hx (w x) (uniformWeight x)
  have hmin := (abs_le.mp ha').1
  have hc := primeAverage_le_countRes (Y x) q a x
  linarith only [hmin, ho, ht, hs, hc]

#print axioms weighted_difference_le
#print axioms primeAverage_le_countRes
#print axioms claim_of_estimates

end
end OpenProblems.QEDM147

namespace OpenProblems.QEDM147

open Filter Finset
noncomputable section

/-- 区间可以随计数上限改变。每个区间只含不超过截断点的素数。 -/
structure Bands (y : ℕ) where
  N : ℕ
  K : ℕ
  B : Fin N → Finset ℕ
  prime : Amp.PrimeBands B
  disj : Amp.DisjointBands B
  small : ∀ i, ∀ p ∈ B i, p ≤ y

namespace Bands
variable {y : ℕ} (P : Bands y)

/-- 余因子测试。即使同一素因子重复出现，也使用同一权重。 -/
def expand (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
    ∑ b ∈ Amp.selectedDivisors P.B T m, (Amp.rho P.B T (m / b) : ℝ) * f (m / b)

def mass (m : ℕ) : ℝ := P.expand (fun _ => 1) m

theorem mass_eq (m : ℕ) :
    P.mass m = ∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
      (Amp.divisorSum P.B T m : ℝ) := by
  simp only [mass, expand, mul_one, Amp.divisorSum, Rat.cast_sum]

/-- 每组区间的实际权重至多是其所属事件的指示值。 -/
theorem divisorSum_le (T : Finset (Fin P.N)) (m : ℕ) :
    Amp.divisorSum P.B T m ≤ Amp.F P.B T m := by
  by_cases h : ∀ i ∈ T, 1 ≤ Amp.omega P.B i m
  · rw [Amp.F_value_of_positive h, Amp.divisorSum]
    calc
      _ ≤ ∑ _b ∈ Amp.selectedDivisors P.B T m,
          (∏ i ∈ T, (Amp.omega P.B i m : ℚ)⁻¹) *
          ∏ j ∈ Amp.before T, if Amp.omega P.B j m = 0 then (1 : ℚ) else 0 :=
        sum_le_sum (fun _ hb => Amp.rho_quotient_upper P.prime P.disj hb)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc,
          Amp.count_inverse_cancel P.prime P.disj h, one_mul]
  · push Not at h
    obtain ⟨i,hi,hl⟩ := h
    have hz : Amp.omega P.B i m = 0 := by omega
    rw [Amp.F_zero_of_zero hi hz, Amp.divisorSum,
      Amp.selectedDivisors_empty_of_zero P.prime P.disj hi hz, sum_empty]

theorem mass_le_one (m : ℕ) : P.mass m ≤ 1 := by
  rw [P.mass_eq]
  have h : (∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
      Amp.divisorSum P.B T m) ≤ (1 : ℚ) := by
    refine (sum_le_sum (fun T _ => P.divisorSum_le T m)).trans ?_
    rw [← Amp.partI_general]
    split <;> simp
  exact_mod_cast h

theorem mass_full (m : ℕ) (hk : P.K ≤ Amp.varpi P.B m)
    (hs : ∀ i, ∀ p ∈ P.B i, ¬ p ^ 2 ∣ m) : P.mass m = 1 := by
  have h := Amp.partI_general P.B P.K m
  rw [ite_eq_left hk] at h
  rw [P.mass_eq]
  have he : (∑ T ∈ (univ : Finset (Fin P.N)).powersetCard P.K,
      Amp.divisorSum P.B T m) = 1 := by
    rw [h]
    exact sum_congr rfl (fun T _ =>
      (Amp.divisorSum_identity _ _ P.prime P.disj T m (fun i _ => hs i)).symm)
  exact_mod_cast he

theorem expand_hit (hy : 1 ≤ y) (q a m : ℕ) (hm : 0 < m) :
    P.expand (largeHit y q a) m = P.mass m * largeHit y q a m := by
  unfold mass expand
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← hit_on_selection hy P.prime P.small hm hb q a, mul_one]

theorem expand_hit_le (hy : 1 ≤ y) (q a m : ℕ) (hm : 0 < m) :
    P.expand (largeHit y q a) m ≤ largeHit y q a m := by
  rw [P.expand_hit hy q a m hm]
  exact mul_le_of_le_one_left (by unfold largeHit; split <;> simp) (P.mass_le_one m)

theorem prime_expand_le (hy : 1 ≤ y) (q a x : ℕ) :
    primeAverage x (P.expand (largeHit y q a)) ≤ primeAverage x (largeHit y q a) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p hp
  have ht := Nat.two_le_of_mem_primesLE hp
  exact P.expand_hit_le hy q a _ (by omega)

/-- 模型中未被分解捕获的权重。 -/
def loss (x : ℕ) (w : ℕ → ℝ) : ℝ := weighted x w (fun m => 1 - P.mass m)

theorem weighted_expand_lower (hy : 1 ≤ y) (q a x : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    weighted x w (largeHit y q a) - P.loss x w ≤
      weighted x w (P.expand (largeHit y q a)) := by
  unfold loss weighted
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro m hm
  rw [← mul_sub, P.expand_hit hy q a m (mem_Icc.mp hm).1]
  apply mul_le_mul_of_nonneg_left _ (hw m)
  have h := P.mass_le_one m
  unfold largeHit
  split <;> linarith
end Bands

/-- 把有限分解与极限归约相接，保留仍须证明的分析估计。 -/
theorem claim_of_band_estimates (Y : ℕ → ℕ) (P : ∀ x, Bands (Y x)) (w : ℕ → ℕ → ℝ)
    (hy : ∀ᶠ x in atTop, 1 ≤ Y x) (hw : ∀ x m, 0 ≤ w x m)
    (ordinary : ∀ q a : ℕ, 3 ≤ q → Nat.Coprime a q → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x in atTop, 1 / (Nat.totient q : ℝ) - δ ≤
        weighted x (uniformWeight x) (largeHit (Y x) q a))
    (sieve : Tendsto (fun x => discrepancy (Y x) x (w x) (uniformWeight x)) atTop (nhds 0))
    (lost : Tendsto (fun x => (P x).loss x (w x)) atTop (nhds 0))
    (cofactor : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      weighted x (w x) ((P x).expand f) - δ ≤ primeAverage x ((P x).expand f)) :
    Claim := by
  apply claim_of_estimates Y w hy ordinary sieve
  intro q a _ _ δ hd
  have hp := half_pos hd
  filter_upwards [hy, lost.eventually_lt_const hp, cofactor _ hp] with x hx hl hc
  have h := hc (largeHit (Y x) q a) (fun n => by unfold largeHit; split <;> simp)
  have hw' := (P x).weighted_expand_lower hx q a x (w x) (hw x)
  have hp' := (P x).prime_expand_le hx q a x
  linarith only [hl, h, hw', hp']

#print axioms Bands.mass_le_one
#print axioms Bands.mass_full
#print axioms Bands.expand_hit
#print axioms claim_of_band_estimates
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Finset Filter
noncomputable section

def smoothSet (y x : ℕ) : Finset ℕ := (Ioc 0 x).filter (fun n => gpf n ≤ y)

private theorem smooth_prod_pos (x y : ℕ) : 0 < ∏ n ∈ smoothSet y x, n :=
  prod_pos fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1

private theorem fac_comparison (p y x : ℕ) (hp : p.Prime) (hpy : p ≤ y) :
    y * x.factorial.factorization p ≤ 4 * x * y.factorial.factorization p := by
  have hd : y / p ≤ y.factorial.factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p * (y / p)))
      (Nat.factorial_ne_zero y)).mpr (Nat.factorial_dvd_factorial (Nat.mul_div_le y p)) p
    rw [Nat.factorization_factorial_mul hp] at h
    exact le_trans (Nat.le_add_left _ _) h
  have ht : p ≤ y / p * p := by
    have h : 1 ≤ y / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hpy)
    simpa using Nat.mul_le_mul_right p h
  have h1 : y ≤ 2 * (y / p * p) := by
    have h := Nat.lt_div_mul_add (a := y) hp.pos
    omega
  have h2 : p * x.factorial.factorization p ≤ 2 * x := by
    have h := Nat.sub_one_mul_factorization_factorial (n := x) hp
    calc
      _ ≤ 2 * (p - 1) * x.factorial.factorization p :=
        Nat.mul_le_mul_right _ (by have := hp.two_le; omega)
      _ ≤ _ := by rw [mul_assoc, h]; omega
  calc
    _ ≤ 2 * (y / p * p) * x.factorial.factorization p := Nat.mul_le_mul_right _ h1
    _ = 2 * (y / p) * (p * x.factorial.factorization p) := by ring
    _ ≤ 2 * y.factorial.factorization p * (2 * x) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) h2
    _ = _ := by ring

/-- 所有 y-平滑数的乘积可以用 y 的阶乘控制。 -/
theorem smooth_prod_dvd (x y : ℕ) :
    (∏ n ∈ smoothSet y x, n) ^ y ∣ y.factorial ^ (4 * x) := by
  have hp := smooth_prod_pos x y
  have sub : (∏ n ∈ smoothSet y x, n) ∣ x.factorial := by
    have he : (∏ n ∈ Ioc 0 x, n) = x.factorial := by
      exact Finset.prod_Ico_id_eq_factorial x
    rw [← he]
    exact prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne')
    (pow_ne_zero _ (Nat.factorial_ne_zero y))).mp
  intro p
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hpy : p ≤ y
  · by_cases hpr : p.Prime
    · have h := (Nat.factorization_le_iff_dvd hp.ne' (Nat.factorial_ne_zero _)).mpr sub p
      exact (Nat.mul_le_mul_left y h).trans (fac_comparison p y x hpr hpy)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpr]
  · have hz : (∏ n ∈ smoothSet y x, n).factorization p = 0 := by
      rw [Nat.factorization_prod_apply (S := smoothSet y x) (fun n h => (mem_Ioc.mp (mem_filter.mp h).1).1.ne')]
      apply sum_eq_zero
      intro n hn
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      intro hh
      exact hpy ((Finset.le_sup (f := id) hh).trans
        ((le_max_right 1 _).trans (mem_filter.mp hn).2))
    simp [hz]

theorem smooth_log_sum (x y : ℕ) (hy : 0 < y) :
    ∑ n ∈ smoothSet y x, Real.log n ≤ 4 * (x : ℝ) * Real.log y := by
  have hp := smooth_prod_pos x y
  have hb := Nat.le_of_dvd (pow_pos (Nat.factorial_pos y) (4 * x)) (smooth_prod_dvd x y)
  have h := Real.log_le_log (show (0 : ℝ) < ((∏ n ∈ smoothSet y x, n : ℕ) : ℝ) ^ y by
      positivity) (show ((∏ n ∈ smoothSet y x, n : ℕ) : ℝ) ^ y ≤
        (y.factorial : ℝ) ^ (4 * x) by exact_mod_cast hb)
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hfac : Real.log y.factorial ≤ (y : ℝ) * Real.log y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow y)
  rw [Real.log_pow, Real.log_pow, Nat.cast_prod, Real.log_prod (s := smoothSet y x) (fun n hn =>
    Nat.cast_ne_zero.mpr (mem_Ioc.mp (mem_filter.mp hn).1).1.ne')] at h
  apply le_of_mul_le_mul_left _ hy'
  refine h.trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left hfac (show 0 ≤ 4 * (x : ℝ) by positivity)).trans_eq (by ring)

/-- 对变化截断点的显式估计，无需固定 y。 -/
theorem smooth_card_log (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ((smoothSet y x).card : ℝ) * Real.log x ≤ (x : ℝ) * (1 + 4 * Real.log y) := by
  have hl : (x : ℝ) * Real.log x - Real.log x.factorial ≤ x := by
    have h := Real.log_le_log (by positivity)
      (Real.pow_div_factorial_le_exp (x : ℝ) (by positivity) x)
    rwa [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
  have h := sum_le_sum_of_subset_of_nonneg (s := smoothSet y x) (t := Ioc 0 x)
    (f := fun n : ℕ => Real.log x - Real.log n) (filter_subset _ _)
    (fun n hn _ => sub_nonneg.mpr (Real.log_le_log
      (Nat.cast_pos.mpr (mem_Ioc.mp hn).1) (Nat.cast_le.mpr (mem_Ioc.mp hn).2)))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Real.sum_log_eq_log_factorial, Nat.card_Ioc, tsub_zero] at h
  linarith only [h,hl,smooth_log_sum x y hy]

#print axioms smooth_card_log
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147

open Finset Filter
noncomputable section
namespace Ordinary

def primes (q a r t : ℕ) := (Ioc r t).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q])
def lower (y k : ℕ) := max y (gpf k - 1)
def hits (q a y x : ℕ) :=
  (Ioc 0 x).filter fun m => y < gpf m ∧ gpf m % q = a % q
def row (q a y x k : ℕ) := primes q a (lower y k) (x / k)

theorem row_iff {q a y x k p : ℕ} (hk : 0 < k) :
    p ∈ row q a y x k ↔
      (y < p ∧ gpf k ≤ p) ∧ p * k ≤ x ∧ p.Prime ∧ p % q = a % q := by
  unfold row primes lower
  rw [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, Nat.le_div_iff_mul_le hk]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩
    exact ⟨⟨h₁,by omega⟩,h₃,h₄,h₅⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩
    exact ⟨⟨⟨h₁,by omega⟩,h₃⟩,h₄,h₅⟩

theorem gpf_of_factor {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (h : gpf k ≤ p) :
    gpf (p * k) = p := by
  rw [gpf_mul hp.pos hk, show gpf p = p by
    simp [gpf, hp.primeFactors, max_eq_right hp.one_lt.le], max_eq_left h]

theorem gpf_spec {m y : ℕ} (hy : 1 ≤ y) (hm : y < gpf m) :
    (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := by
    by_contra h
    simp [gpf, not_nonempty_iff_eq_empty.mp h] at hm
    omega
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup _ hne id
  have hpp := Nat.prime_of_mem_primeFactors hp
  have eg : gpf m = p := by simp [gpf,he,max_eq_right hpp.one_lt.le]
  rw [eg]
  exact ⟨hpp,Nat.dvd_of_mem_primeFactors hp⟩

/-- 按最大素因子与余因子的唯一分解计数。允许最大素因子重复出现。 -/
theorem count_split (q a y x : ℕ) (hy : 1 ≤ y) :
    (hits q a y x).card = ∑ k ∈ Ioc 0 x, (row q a y x k).card := by
  rw [← card_sigma]
  refine card_bij' (fun m _ => ⟨m / gpf m, gpf m⟩)
    (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm',hl,hr⟩ := mem_filter.mp hm
    obtain ⟨hmp,hmx⟩ := mem_Ioc.mp hm'
    obtain ⟨hp,hd⟩ := gpf_spec hy hl
    have hmul := Nat.mul_div_cancel' hd
    have hk : 0 < m / gpf m := Nat.div_pos (Nat.le_of_dvd hmp hd) hp.pos
    have hle : gpf (m / gpf m) ≤ gpf m := by
      have h := gpf_mul hp.pos hk
      exact (le_max_right _ _).trans (h.symm.le.trans (congrArg gpf hmul).le)
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hk,(Nat.div_le_self _ _).trans hmx⟩,
      (row_iff hk).mpr ⟨⟨hl,hle⟩,hmul.le.trans hmx,hp,hr⟩⟩
  · rintro ⟨k,p⟩ hz
    obtain ⟨hk,hp⟩ := mem_sigma.mp hz
    have hk' := (mem_Ioc.mp hk).1
    obtain ⟨⟨hl,hg⟩,hx,hpr,he⟩ := (row_iff hk').mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hpr.pos hk',hx⟩,?_⟩
    change y < gpf (p * k) ∧ gpf (p * k) % q = a % q
    rw [gpf_of_factor hpr hk' hg]
    exact ⟨hl,he⟩
  · intro m hm
    exact Nat.mul_div_cancel' (gpf_spec hy (mem_filter.mp hm).2.1).2
  · rintro ⟨k,p⟩ hz
    obtain ⟨hk,hp⟩ := mem_sigma.mp hz
    have hk' := (mem_Ioc.mp hk).1
    obtain ⟨⟨_,hg⟩,_,hpr,_⟩ := (row_iff hk').mp hp
    change (⟨p * k / gpf (p * k), gpf (p * k)⟩ : Σ _ : ℕ, ℕ) = ⟨k,p⟩
    rw [gpf_of_factor hpr hk' hg, Nat.mul_div_cancel_left _ hpr.pos]

theorem hits_weight (q a y x : ℕ) :
    weighted x (uniformWeight x) (largeHit y q a) = ((hits q a y x).card : ℝ) / x := by
  have he : Icc 1 x = Ioc 0 x := by ext; simp; omega
  unfold weighted uniformWeight largeHit hits
  rw [he, ← mul_sum, ← sum_filter]
  simp [div_eq_mul_inv,mul_comm]

#print axioms count_split
end Ordinary
end
end OpenProblems.QEDM147

namespace OpenProblems.QEDM147
open Finset Filter
noncomputable section
namespace Ordinary

def pc (q a t : ℕ) : ℝ := (primes q a 0 t).card

theorem pc_limit {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    Tendsto (fun n : ℕ => pc q a n * Real.log n / n) atTop (nhds (1 / (Nat.totient q : ℝ))) := by
  have : NeZero q := ⟨hq.ne'⟩
  simpa only [Function.comp_def, Nat.floor_natCast, one_div, pc, primes] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp tendsto_natCast_atTop_atTop

theorem all_limit :
    Tendsto (fun n : ℕ => pc 1 0 n * Real.log n / n) atTop (nhds 1) := by
  simpa using pc_limit (a := 0) (q := 1) (by decide) (by decide)

theorem pc_close {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, |pc q a n - 1 / (Nat.totient q : ℝ) * pc 1 0 n| ≤ δ * pc 1 0 n := by
  let c := 1 / (Nat.totient q : ℝ)
  have h := ((pc_limit hq ha).sub (all_limit.const_mul c)).abs
  have h' := h.eventually_lt_const (show |1 / (Nat.totient q : ℝ) - c * 1| < δ / 2 by
    simp only [c, mul_one, sub_self, abs_zero]; positivity)
  filter_upwards [h', all_limit.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
     eventually_gt_atTop (1 : ℕ)] with n hn hn' hn1
  have hn0 : (0 : ℝ) < n := by positivity
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn1)
  have hr := hn.le.trans (show δ / 2 ≤ δ * (pc 1 0 n * Real.log n / n) by nlinarith)
  apply le_of_mul_le_mul_right _ (div_pos hl hn0)
  have H := abs_mul (pc q a n - 1 / (Nat.totient q : ℝ) * pc 1 0 n) (Real.log n / n)
  rw [abs_of_pos (div_pos hl hn0)] at H
  rw [← H]
  unfold c at hr
  ring_nf at hr ⊢
  exact hr

/-- 在两倍区间内的素数足以控制两个端点的素数定理误差。 -/
theorem double_pc : ∀ᶠ t in atTop, 3 * pc 1 0 t ≤ 2 * pc 1 0 (2 * t) := by
  have hm : Tendsto (fun t : ℕ => 2 * t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t) (fun t => by omega) tendsto_id
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [all_limit.eventually_lt_const (show (1 : ℝ) < 21 / 20 by norm_num),
    (all_limit.comp hm).eventually_const_lt (show (19 : ℝ)/20 < 1 by norm_num),
    hlog.eventually (eventually_gt_atTop (10 * Real.log 2)),
    eventually_gt_atTop (1 : ℕ)] with t h₁ h₂ h₃ ht
  have ht0 : (0 : ℝ) < t := by positivity
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  change 10 * Real.log 2 < Real.log t at h₃
  change 19 / 20 < pc 1 0 (2 * t) * Real.log ((↑(2*t : ℕ)) : ℝ) / (↑(2*t : ℕ) : ℝ) at h₂
  push_cast at h₂
  rw [Real.log_mul (by norm_num) ht0.ne',lt_div_iff₀ (by positivity)] at h₂
  rw [div_lt_iff₀ ht0] at h₁
  have hp : 0 ≤ pc 1 0 (2 * t) := Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ hl
  linarith only [h₁,h₂, mul_le_mul_of_nonneg_left h₃.le hp, ht0]

theorem count_sub {r t : ℕ} (q a : ℕ) (h : r ≤ t) :
    ((primes q a r t).card : ℝ) = pc q a t - pc q a r := by
  have he : primes q a r t ∪ primes q a 0 r = primes q a 0 t := by
    ext p
    simp only [mem_union, primes, mem_filter, mem_Ioc]
    grind
  have hdis : Disjoint (primes q a r t) (primes q a 0 r) := by
    rw [disjoint_left]
    intro p h₁ h₂
    exact (not_lt.mpr (mem_Ioc.mp (mem_filter.mp h₂).1).2)
      (mem_Ioc.mp (mem_filter.mp h₁).1).1
  unfold pc
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← card_union_of_disjoint hdis, he]

theorem row_lower {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in atTop, ∀ x k : ℕ,
      1 / (Nat.totient q : ℝ) * (row 1 0 y x k).card -
        4 * δ * (row 1 0 y (2 * x) k).card ≤ ((row q a y x k).card : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((pc_close hq ha δ hd).and double_pc)
  filter_upwards [eventually_ge_atTop N] with y hy
  intro x k
  let r := lower y k
  let t := x / k
  have hr : N ≤ r := hy.trans (le_max_left _ _)
  by_cases h : r ≤ t
  · have h₁ := (abs_le.mp (hN r hr).1).2
    have h₂ := (abs_le.mp (hN t (hr.trans h)).1).1
    have h₃ := (hN t (hr.trans h)).2
    have h₄ : pc 1 0 r ≤ pc 1 0 t := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p hp
      obtain ⟨hpr,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hpr).1,(mem_Ioc.mp hpr).2.trans h⟩,hp'⟩
    have h₅ : 2 * t ≤ 2 * x / k := by
      by_cases hk : k = 0
      · simp [hk,t]
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
    have h₆ : (primes 1 0 t (2 * t)).card ≤ (row 1 0 y (2 * x) k).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hpr,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt h (mem_Ioc.mp hpr).1,
        (mem_Ioc.mp hpr).2.trans h₅⟩,hp'⟩
    have hb : pc 1 0 t ≤ 2 * ((row 1 0 y (2 * x) k).card : ℝ) := by
      have hu := Nat.cast_le (α := ℝ) |>.mpr h₆
      rw [count_sub 1 0 (show t ≤ 2 * t by omega)] at hu
      linarith
    change _ * ((primes 1 0 r t).card : ℝ) - _ ≤ ((primes q a r t).card : ℝ)
    rw [count_sub 1 0 h, count_sub q a h]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ hd.le,
      mul_le_mul_of_nonneg_left hb hd.le]
  · have hz (q a : ℕ) : row q a y x k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      exact h (le_trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le (mem_Ioc.mp (mem_filter.mp hp).1).2)
    rw [hz 1 0,hz q a,card_empty,Nat.cast_zero,mul_zero]
    exact sub_le_self _ (by positivity)

#print axioms pc_close
#print axioms double_pc
#print axioms row_lower
end Ordinary
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
open Finset Filter
noncomputable section
namespace Ordinary

theorem all_card (y x : ℕ) :
    ((hits 1 0 y x).card : ℝ) = (x : ℝ) - (smoothSet y x).card := by
  have h : hits 1 0 y x = (Ioc 0 x).filter (fun n => ¬ gpf n ≤ y) := by
    ext p; simp [hits, Nat.mod_one]
  rw [h,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  unfold smoothSet
  rw [card_filter_add_card_filter_not, Nat.card_Ioc, tsub_zero]

theorem lower_finite {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in atTop, ∀ x : ℕ, 1 / (Nat.totient q : ℝ) * x -
      (smoothSet y x).card - 8 * δ * x ≤ ((hits q a y x).card : ℝ) := by
  filter_upwards [row_lower hq ha hd, eventually_ge_atTop 1] with y hy hy1
  intro x
  have hsum := sum_le_sum (s := Ioc 0 x) (fun k _ => hy x k)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    ← count_split 1 0 y x hy1, ← count_split q a y x hy1, all_card] at hsum
  have hle : ∑ k ∈ Ioc 0 x, (row 1 0 y (2*x) k).card ≤ 2 * x := by
    refine (sum_le_sum_of_subset_of_nonneg
      (t := Ioc 0 (2*x)) (Ioc_subset_Ioc le_rfl (show x ≤ 2*x by omega))
      (fun _ _ _ => Nat.zero_le _)).trans ?_
    rw [← count_split 1 0 y (2*x) hy1]
    simpa only [Nat.card_Ioc, tsub_zero] using
      (card_le_card (show hits 1 0 y (2*x) ⊆ Ioc 0 (2*x) from filter_subset _ _))
  have he : (↑(∑ k ∈ Ioc 0 x, (row 1 0 y (2*x) k).card) : ℝ) ≤ 2 * (x : ℝ) :=
    by exact_mod_cast hle
  have hc : 1 / (Nat.totient q : ℝ) ≤ 1 := by
    have hp := Nat.totient_pos.mpr hq
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hp
  have hu := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (smoothSet y x).card)
  linarith only [hu, hsum, mul_le_mul_of_nonneg_left he hd.le]

/-- 准许固定截断点，也准许任意次幂以下的变化截断点。 -/
theorem ordinary {Y : ℕ → ℕ} (hy : ∀ᶠ x in atTop, 1 ≤ Y x)
    (hlog : Tendsto (fun x : ℕ => Real.log (Y x) / Real.log x) atTop (nhds 0))
    (q a : ℕ) (hq : 3 ≤ q) (ha : Nat.Coprime a q) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x in atTop, 1 / (Nat.totient q : ℝ) - δ ≤
      weighted x (uniformWeight x) (largeHit (Y x) q a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((lower_finite (show 0 < q by omega) ha (show 0 < δ / 16 by positivity)).and
      (eventually_ge_atTop (1:ℕ)))
  have hn1 := (hN N le_rfl).2
  have hzero := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (1 + 4 * Real.log N)
  have hz : Tendsto (fun x : ℕ =>
      (1 + 4 * Real.log N) / Real.log x + 4 * (Real.log (Y x) / Real.log x))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using hzero.add (hlog.const_mul 4)
  filter_upwards [hy, eventually_gt_atTop (1:ℕ), hz.eventually_lt_const (half_pos hd)]
    with x hyx hx hx'
  let y := max N (Y x)
  have hy1 : 1 ≤ y := hyx.trans (le_max_right _ _)
  have ht := (hN y (le_max_left _ _)).1 x
  have hlogx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hxy : Real.log y ≤ Real.log N + Real.log (Y x) := by
    have h₁ := Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast hn1)
    have h₂ := Real.log_nonneg (show 1 ≤ (Y x : ℝ) by exact_mod_cast hyx)
    unfold y
    rcases le_total N (Y x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hlogx] at hx'
  have hsmall : ((smoothSet y x).card : ℝ) ≤ (δ / 2) * x := by
    apply le_of_mul_le_mul_right _ hlogx
    refine (smooth_card_log x y (by omega) hy1).trans ?_
    have he : 1 + 4 * Real.log y ≤ δ / 2 * Real.log x := by linarith
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg x)).trans_eq (by ring)
  have hsub : hits q a y x ⊆ hits q a (Y x) x := by
    intro m hm
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨h₁,lt_of_le_of_lt (le_max_right _ _) h₂,h₃⟩
  rw [hits_weight, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  linarith only [ht,hsmall]

#print axioms ordinary
end Ordinary
end
end OpenProblems.QEDM147

namespace OpenProblems.QEDM147
open Filter

/-- 普通整数项由截断值的增长条件推出。 -/
theorem claim_of_subpower_bands (Y : ℕ → ℕ) (P : ∀ x, Bands (Y x)) (w : ℕ → ℕ → ℝ)
    (hy : ∀ᶠ x in atTop, 1 ≤ Y x) (hw : ∀ x m, 0 ≤ w x m)
    (hlog : Tendsto (fun x : ℕ => Real.log (Y x) / Real.log x) atTop (nhds 0))
    (sieve : Tendsto (fun x => discrepancy (Y x) x (w x) (uniformWeight x)) atTop (nhds 0))
    (lost : Tendsto (fun x => (P x).loss x (w x)) atTop (nhds 0))
    (cofactor : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      weighted x (w x) ((P x).expand f) - δ ≤ primeAverage x ((P x).expand f)) :
    Claim := by
  exact claim_of_band_estimates Y P w hy hw (Ordinary.ordinary hy hlog) sieve lost cofactor

#print axioms claim_of_subpower_bands
end OpenProblems.QEDM147
