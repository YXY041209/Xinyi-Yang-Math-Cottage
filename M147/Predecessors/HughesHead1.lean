module

public import Predecessors.HughesDefs
public import Predecessors.HughesMeasure

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 Tau2Stmt
section
/-!
# Tau2 (the paper lines 894, 947)

For every real `T ≥ 1`: `∑_{1 ≤ n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`, with the explicit constant `C = 1`
(sharp: equality at `T = 1`). Here `τ(n) = (Nat.divisors n).card`, which equals
`ArithmeticFunction.sigma 0 n` by `ArithmeticFunction.sigma_zero_apply`; `Real.log` is the natural log.
-/

namespace Tau2Stmt

/-- Tau2 with `C = 1`, real cutoff `T ≥ 1`. -/
def Tau2 : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ T * (1 + Real.log T) ^ 3

end Tau2Stmt
end


-- 原模块 Tau2Proof
section
open Finset

namespace Tau2Proof

/-- Counting step: `∑_{n ≤ N} τ(n)^2 = ∑_{d,e ≤ N} ⌊N / lcm(d,e)⌋`. -/
theorem count_step (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, N / Nat.lcm d e := by
  have h1 : ∀ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (if d ∣ n ∧ e ∣ n then 1 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdiv : n.divisors = (Icc 1 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
    rw [hdiv, sq, Finset.card_eq_sum_ones, Finset.sum_mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_filter]
    by_cases hd : d ∣ n
    · simp only [hd, ite_true, true_and, mul_one]
    · simp [hd]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  have hI : Icc 1 N = Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, ← Nat.Ioc_filter_dvd_card_eq_div N (Nat.lcm d e)]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact Nat.lcm_dvd_iff.symm

/-- `∑_{d,e ≤ N} 1/lcm(d,e) ≤ (H_N)^3`, by the injection `(d,e) ↦ (g, d/g, e/g)`, `g = gcd(d,e)`. -/
theorem lcm_sum_le (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) ≤ ((harmonic N : ℚ) : ℝ) ^ 3 := by
  have hH : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  set g : ℕ × ℕ × ℕ → ℝ := fun x => (1 : ℝ) / ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) with hg
  have hcube : ((harmonic N : ℚ) : ℝ) ^ 3 = ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := by
    rw [hH, Finset.sum_product, pow_three, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hg]
    ring
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    with hφ
  have hinj : Set.InjOn φ ↑(Icc 1 N ×ˢ Icc 1 N) := by
    rintro ⟨d, e⟩ _ ⟨d', e'⟩ _ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨hg1, hd, he⟩ := h
    have h1 : d = d' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_left d' e'),
        hd, hg1]
    have h2 : e = e' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_right d' e'),
        he, hg1]
    rw [h1, h2]
  have hval : ∀ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) = g (φ p) := by
    rintro ⟨d, e⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hlcm : Nat.lcm d e = Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e) := by
      have hm := Nat.gcd_mul_lcm d e
      have hd : d = Nat.gcd d e * (d / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
      have he : e = Nat.gcd d e * (e / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
      apply Nat.eq_of_mul_eq_mul_left hgpos
      calc Nat.gcd d e * Nat.lcm d e = d * e := hm
        _ = (Nat.gcd d e * (d / Nat.gcd d e)) * (Nat.gcd d e * (e / Nat.gcd d e)) := by
          rw [← hd, ← he]
        _ = Nat.gcd d e * (Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e)) := by ring
    simp only [hg, hφ]
    rw [hlcm]
    push_cast
    ring
  have hsub : (Icc 1 N ×ˢ Icc 1 N).image φ ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨d, e⟩, hp, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hgd : Nat.gcd d e ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
    have hge : Nat.gcd d e ≤ e := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)
    simp only [hφ, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hgpos, by omega⟩, ⟨Nat.div_pos hgd hgpos, (Nat.div_le_self _ _).trans hp.1.2⟩,
      ⟨Nat.div_pos hge hgpos, (Nat.div_le_self _ _).trans hp.2.2⟩⟩
  have hnonneg : ∀ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), x ∉ (Icc 1 N ×ˢ Icc 1 N).image φ → 0 ≤ g x := by
    intro x _ _
    simp only [hg]
    positivity
  rw [← Finset.sum_product' (f := fun d e => (1 : ℝ) / (Nat.lcm d e : ℝ))]
  calc ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
      = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, g (φ p) := Finset.sum_congr rfl hval
    _ = ∑ x ∈ (Icc 1 N ×ˢ Icc 1 N).image φ, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = ((harmonic N : ℚ) : ℝ) ^ 3 := hcube.symm

/-- Tau2 with the constant 1: for every real `T ≥ 1`, `∑_{n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`. -/
theorem tau2 (T : ℝ) (hT : 1 ≤ T) :
    ∑ n ∈ Icc 1 ⌊T⌋₊, ((n.divisors.card : ℝ)) ^ 2 ≤ T * (1 + Real.log T) ^ 3 := by
  set N := ⌊T⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff T |>.mpr hT
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hc : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ)) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (count_step N)
    push_cast at this
    exact this
  have hHnn : (0 : ℝ) ≤ ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hHle : ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log T := by
    calc ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log T := by
        gcongr
  rw [hc]
  calc ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ)
      ≤ ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by
        apply Finset.sum_le_sum; intro d _; apply Finset.sum_le_sum; intro e _
        calc ((N / Nat.lcm d e : ℕ) : ℝ) ≤ (N : ℝ) / (Nat.lcm d e : ℝ) := Nat.cast_div_le
          _ ≤ T / (Nat.lcm d e : ℝ) := by gcongr
          _ = T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by ring
    _ = T * ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    _ ≤ T * ((harmonic N : ℚ) : ℝ) ^ 3 := by
        gcongr
        exact lcm_sum_le N
    _ ≤ T * (1 + Real.log T) ^ 3 := by
        gcongr

/-- The frozen statement `Tau2Stmt.Tau2`. -/
theorem main : Tau2Stmt.Tau2 := fun T hT => by
  have h := tau2 T hT
  simpa using h

end Tau2Proof
end


-- 原模块 Split608Arithmetic
section
namespace Split608
open Dirty EngineEnd EngineHead

lemma aval_pos {X : Data} (a : Tup X) : 0 < aval a := by
  unfold aval
  apply Finset.prod_pos
  intro i _hi
  exact (Finset.mem_filter.mp (a i).property).2.pos

lemma raw_cross (ν : ℤ) (a b : ℕ) (m kk r s : ℤ)
    (h : rawQ ν a b m kk r s) :
    (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b) := by
  obtain ⟨h, _hp, hm, hr⟩ := h
  have hc : (b : ℤ) * (m * kk + ν) = (a : ℤ) * (r * s + ν) := by
    rw [hm, hr]
    ring
  linear_combination hc

lemma raw_iff_cross (ν : ℤ) (a b : ℕ) (m kk r s : ℤ)
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : 0 < m * kk + ν) :
    rawQ ν a b m kk r s ↔
      (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b) := by
  constructor
  · exact raw_cross ν a b m kk r s
  · intro hx
    have hc : (b : ℤ) * (m * kk + ν) = (a : ℤ) * (r * s + ν) := by
      linear_combination hx
    have hd : (a : ℤ) ∣ (b : ℤ) * (m * kk + ν) := ⟨r * s + ν, hc⟩
    have hg : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
      simpa only [Int.gcd_natCast_natCast] using hab
    obtain ⟨h, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have haZ : 0 < (a : ℤ) := by exact_mod_cast ha
    have hh : 0 < h := by
      by_contra hn
      have hn' : h ≤ 0 := le_of_not_gt hn
      have hnp := mul_nonpos_of_nonneg_of_nonpos haZ.le hn'
      omega
    refine ⟨h, hh, hm, ?_⟩
    apply mul_left_cancel₀ (ne_of_gt haZ)
    calc
      (a : ℤ) * (r * s + ν) = (b : ℤ) * (m * kk + ν) := hc.symm
      _ = (a : ℤ) * ((b : ℤ) * h) := by rw [hm]; ring

lemma supported_positive (ν : ℤ) (M N : ℝ) (m kk : ℤ)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hm : M ≤ (m : ℝ)) (hk : N ≤ (kk : ℝ)) :
    0 < m * kk + ν := by
  have hprod : M * N ≤ (m : ℝ) * (kk : ℝ) :=
    mul_le_mul hm hk hN.le (hM.le.trans hm)
  have habs : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
  have hreal : (0 : ℝ) < (m : ℝ) * (kk : ℝ) + (ν : ℝ) := by linarith
  exact_mod_cast hreal

end Split608
end


-- 原模块 Split608Terms
section
namespace Split608
open Dirty EngineEnd EngineHead Classical

lemma term_difference (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ) (m kk r s : ℤ)
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hα : ∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ))
    (hβ : ∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ)) :
    (if rawQ ν a b m kk r s then
      α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0) -
      α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
        Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b =
      Dterm k L A0 ν α β a b m kk r s := by
  classical
  by_cases hm : α m = 0
  · simp [hm, Dterm]
  by_cases hk : β kk = 0
  · simp [hk, Dterm]
  have hp := supported_positive ν M N m kk hM hN hν (hα m hm) (hβ kk hk)
  rw [raw_iff_cross ν a b m kk r s ha hab hp]
  unfold Dterm
  split_ifs <;> ring

lemma full_difference (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ)
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hα : ∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ))
    (hβ : ∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ)) :
    ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
      ((∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if rawQ ν a b m kk r s then
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0) -
       ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
            Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b) =
      Dfull k L A0 ν α β M N a b := by
  classical
  unfold Dfull
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _hm
  apply Finset.sum_congr rfl
  intro kk _hk
  apply Finset.sum_congr rfl
  intro r _hr
  apply Finset.sum_congr rfl
  intro s _hs
  exact term_difference k L A0 ν M N α β a b m kk r s ha hab hM hN hν hα hβ

end Split608
end


-- 原模块 Split608Proof
section
namespace Split608
open Dirty EngineEnd EngineHead

/-- Exact frozen target: the paper lines 885–898. -/
theorem split : EngineHead.Split := by
  classical
  intro X k L A0 ν M N ξ α β hM hN hν hα hβ
  unfold QXi QMaj copSum gcdSum
  rw [← mul_sub, ← mul_add]
  congr 1
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  by_cases hab : Nat.Coprime (aval a) (aval b)
  · simp only [ite_eq_left hab, add_zero]
    rw [← mul_sub, mul_assoc,
      full_difference k L A0 ν M N α β (aval a) (aval b)
        (aval_pos a) hab hM hN hν hα hβ]
  · simp only [ite_eq_right hab, zero_add]
    rw [← mul_sub]
    congr 1
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]

end Split608
end


-- 原模块 Tau612Bridge
section
namespace Tau612Bridge

/-- The real-cutoff input specializes to the frozen natural-cutoff target;
the empty cutoff T=0 is proved directly. -/
theorem from_real (h : Tau2Stmt.Tau2) : EngineHeadPlan.Tau2 := by
  intro T
  by_cases hT : T = 0
  · subst T
    simp
  · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
    simpa using h (T : ℝ) hT1

/-- Conversely, the frozen natural form suffices for every source cutoff U≥1.
This records why the statement of n30 is sufficient at source lines 894 and 947. -/
theorem real_of_nat (h : EngineHeadPlan.Tau2) : Tau2Stmt.Tau2 := by
  intro U hU
  have hF : 1 ≤ ⌊U⌋₊ := (Nat.one_le_floor_iff U).mpr hU
  have hFr : (1 : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast hF
  have hFU : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hlog : Real.log (⌊U⌋₊ : ℝ) ≤ Real.log U :=
    Real.log_le_log (by linarith) hFU
  have hlog0 : 0 ≤ Real.log (⌊U⌋₊ : ℝ) := Real.log_nonneg hFr
  calc
    (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ((Nat.divisors n).card : ℝ) ^ 2)
        ≤ (⌊U⌋₊ : ℝ) * (1 + Real.log (⌊U⌋₊ : ℝ)) ^ 3 := h ⌊U⌋₊
    _ ≤ U * (1 + Real.log U) ^ 3 := by gcongr

end Tau612Bridge
end


-- 原模块 H617Root
section
/-!
# unit: H (n26, the paper line 1037) from the frozen statements of the decomposition (n46)

`H617.h_of : Split → Avg → Scales → GcdBound → T0Bound → WIns → H`.
`Split` is in the frozen `HeadTargets` (n24); `Avg`, `Scales`, `GcdBound`, `T0Bound`, `WIns` are in the
frozen `HeadPlan602` (namespace `EngineHeadPlan`). Nothing frozen is restated; fresh namespace `H617`.

Route: Split; Avg (ξ to a unimodular σ); `copSum σ = T0-sum + W-sum + pairSum σ` (finite algebra,
`cop_decomp`); Scales (n ≤ L, 2^n Y M ≤ x^2, omissions below 2^n, band primes ≤ Z, so the Z-sifted β avoids
every site); OBodyIn at σ, n; the scalar comparison `combine` with L ≥ 1, f ≥ 1, Y ≥ 1, f ≤ cY Y, n ≤ L.
-/

namespace H617

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan

/-- The scalar part of the composition. The four bounds give the bound of `HBody` with
`Ch = |CG| + |CT| cY + |CW| + |CO|`. -/
theorem combine
    (Y M N S2 L f x E0 A0 cY CG CT CW CO n qN cN gN tN wN oN : ℝ)
    (hY : 1 ≤ Y) (hM : 0 < M) (hN : 0 < N) (hS2 : 0 ≤ S2) (hL : 1 ≤ L) (hf : 1 ≤ f)
    (hfY : f ≤ cY * Y) (hcY : 0 < cY) (hx : 0 < x) (hn0 : 0 ≤ n) (hnL : n ≤ L)
    (hq : qN ≤ cN + gN) (hc : cN ≤ tN + wN + oN)
    (hg : gN ≤ CG * (Y * M * N) * S2 * L ^ (3 * A0 + 3) * f⁻¹)
    (ht : tN ≤ CT * (M * N) * S2 * L ^ (3 * A0 + 3))
    (hw : wN ≤ CW * (Y * M * N) * S2 * L ^ (3 * A0 + 4) * f⁻¹)
    (ho : oN ≤ CO * n * (Y * M * N) * S2 *
      (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) :
    qN ≤ (|CG| + |CT| * cY + |CW| + |CO|) * (Y * M * N) * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hf0 : 0 < f := lt_of_lt_of_le one_pos hf
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  have hP : 0 ≤ Y * M * N := mul_nonneg (mul_nonneg hY0 hM.le) hN.le
  have hPS : 0 ≤ Y * M * N * S2 := mul_nonneg hP hS2
  have hE : 0 ≤ L ^ (-E0) := Real.rpow_nonneg hL0.le _
  have hX : 0 ≤ x ^ (-(1 / 4000 : ℝ)) := Real.rpow_nonneg hx.le _
  have hL3 : 0 ≤ L ^ (3 * A0 + 3) := Real.rpow_nonneg hL0.le _
  have hF3 : 0 ≤ f ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hf0.le _
  have hT0 : 0 ≤ L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) := mul_nonneg hL3 hF3
  have hTB : L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) ≤
      L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) := by
    linarith
  have hB0 : 0 ≤ L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) :=
    le_trans hT0 hTB
  have hfinv : f⁻¹ ≤ f ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hfinv0 : 0 ≤ f⁻¹ := inv_nonneg.mpr hf0.le
  -- (a), (c): `L^(3A0+3) f⁻¹ ≤ B`
  have hkey : L ^ (3 * A0 + 3) * f⁻¹ ≤
      L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) :=
    le_trans (mul_le_mul_of_nonneg_left hfinv hL3) hTB
  have hkey0 : 0 ≤ L ^ (3 * A0 + 3) * f⁻¹ := mul_nonneg hL3 hfinv0
  -- the gcd terms
  have hgN : gN ≤ |CG| * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc gN ≤ CG * (Y * M * N) * S2 * L ^ (3 * A0 + 3) * f⁻¹ := hg
      _ = CG * (Y * M * N * S2 * (L ^ (3 * A0 + 3) * f⁻¹)) := by ring
      _ ≤ |CG| * (Y * M * N * S2 * (L ^ (3 * A0 + 3) * f⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hPS hkey0)
      _ ≤ |CG| * (Y * M * N * S2 * (L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact le_trans hkey (le_mul_of_one_le_left hB0 hL)
      _ = |CG| * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  -- the terms with `1 - w`
  have hpow4 : L ^ (3 * A0 + 4) = L ^ (3 * A0 + 3) * L := by
    rw [show 3 * A0 + 4 = (3 * A0 + 3) + 1 by ring]
    exact Real.rpow_add_one hL0.ne' _
  have hwN : wN ≤ |CW| * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc wN ≤ CW * (Y * M * N) * S2 * L ^ (3 * A0 + 4) * f⁻¹ := hw
      _ = CW * (Y * M * N * S2 * L * (L ^ (3 * A0 + 3) * f⁻¹)) := by rw [hpow4]; ring
      _ ≤ |CW| * (Y * M * N * S2 * L * (L ^ (3 * A0 + 3) * f⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg hPS hL0.le) hkey0)
      _ ≤ |CW| * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hkey (mul_nonneg hPS hL0.le)
  -- the `t = 0` (T0) terms: `1 ≤ cY Y f^(-1/3)` from `f ≤ cY Y`, `f ≥ 1`
  have hcYf : 1 ≤ cY * Y * f ^ (-(1 / 3 : ℝ)) := by
    have h1 : 1 ≤ cY * Y * f⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div hf0).mpr hfY
    have h2 : 0 ≤ cY * Y := le_trans hf0.le hfY
    exact le_trans h1 (mul_le_mul_of_nonneg_left hfinv h2)
  have hMN : 0 ≤ M * N * S2 * L ^ (3 * A0 + 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg hM.le hN.le) hS2) hL3
  have htN : tN ≤ |CT| * cY * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc tN ≤ CT * (M * N) * S2 * L ^ (3 * A0 + 3) := ht
      _ = CT * (M * N * S2 * L ^ (3 * A0 + 3)) := by ring
      _ ≤ |CT| * (M * N * S2 * L ^ (3 * A0 + 3)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hMN
      _ ≤ |CT| * (M * N * S2 * L ^ (3 * A0 + 3) * (cY * Y * f ^ (-(1 / 3 : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact le_mul_of_one_le_right hMN hcYf
      _ = |CT| * cY * (Y * M * N * S2 * (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)))) := by ring
      _ ≤ |CT| * cY * (Y * M * N * S2 * (L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hcY.le)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact le_trans hTB (le_mul_of_one_le_left hB0 hL)
      _ = |CT| * cY * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  -- the operator terms: `n ≤ L` and `L^(3A0) ≤ L^(3A0+3)`
  have hL3' : L ^ (3 * A0) ≤ L ^ (3 * A0 + 3) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hL30 : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0.le _
  have hB' : L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) ≤
      L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hL3' hF3
    linarith
  have hB'0 : 0 ≤ L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) := by
    have := mul_nonneg hL30 hF3
    linarith
  have hoN : oN ≤ |CO| * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc oN ≤ CO * n * (Y * M * N) * S2 *
          (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := ho
      _ = CO * (Y * M * N * S2 *
          (n * (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by ring
      _ ≤ |CO| * (Y * M * N * S2 *
          (n * (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hPS (mul_nonneg hn0 hB'0))
      _ ≤ |CO| * (Y * M * N * S2 * (L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact mul_le_mul hnL hB' hB'0 hL0.le
      _ = |CO| * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  have hfin : (|CG| + |CT| * cY + |CW| + |CO|) * (Y * M * N) * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) =
      |CG| * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) +
      |CT| * cY * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) +
      |CW| * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) +
      |CO| * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  rw [hfin]
  linarith

/-- `copSum σ = (T0-sum) + (W-sum) + pairSum σ`: finite algebra over the coprime pairs, with
`Dfull = (Dfull - Dprim) + (1 - w) Dprim + w Dprim`. -/
theorem cop_decomp (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) :
    copSum X k L A0 ν M N σ α β =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ a : Tup X, ∑ b : Tup X,
            (if Nat.Coprime (aval a) (aval b) then
              sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
                (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
            else 0) +
        ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ a : Tup X, ∑ b : Tup X,
            (if Nat.Coprime (aval a) (aval b) then
              sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * ((1 - wAB X a b : ℝ) : ℂ) *
                Dprim k L A0 ν α β M N (aval a) (aval b)
            else 0) +
        pairSum X k L A0 ν M N σ α β := by
  unfold copSum pairSum
  rw [← mul_add, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · push_cast
    ring
  · simp

/-- H (n26) from Split (n24), Avg, Scales, GcdBound, T0Bound and WIns. -/
theorem h_of (hS : EngineHead.Split) (hA : EngineHeadPlan.Avg) (hSc : EngineHeadPlan.Scales)
    (hG : EngineHeadPlan.GcdBound) (hT : EngineHeadPlan.T0Bound) (hW : EngineHeadPlan.WIns) :
    EngineHead.H := by
  rintro ⟨hO, hWin⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨CO, xO, hOb⟩ := hO ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψ hψc hψm hψT hψ1 hν hc hκ
    hθ hθκ hE0 hA0 hKE hCf hcY hcθ
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0
  have hCf0 : 0 < Cflat := by linarith
  obtain ⟨xS, hScb⟩ := hSc K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hc hκ hθ hθκ hCf0 hcY hcθ
  obtain ⟨CG, xG, hGb⟩ := hG ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  obtain ⟨CT, xT, hTb⟩ := hT ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  obtain ⟨CW, xW, hWb⟩ := hW hWin ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1
    hν hc hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨|CG| + |CT| * cY + |CW| + |CO|,
    max (max (max xO xS) (max xG xT)) (max xW (max (Real.exp 1) ((|(ν : ℝ)| + 1) ^ (6 : ℕ)))), ?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hR hJ hV hM hN hMN hξ hα hSa hβ hSb
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxO, hxS⟩, hxG, hxT⟩, hxW, hxe, hxν⟩ := hx
  -- scalar facts: x > 0, L = log x ≥ 1, M, N > 0, |ν| < M N
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hx6 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hM0 : 0 < M := lt_of_lt_of_le hx6 hM
  have hN0 : 0 < N := lt_of_lt_of_le hx6 hN
  have hν6 : |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
    have h0 : (0 : ℝ) ≤ |(ν : ℝ)| + 1 := by positivity
    have h1 : ((|(ν : ℝ)| + 1) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg h0 6) hxν (by norm_num)
    have h2 : ((|(ν : ℝ)| + 1) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = |(ν : ℝ)| + 1 := by
      rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast h0 (by norm_num)
    rw [h2] at h1
    exact h1
  have hνMN : |(ν : ℝ)| < M * N := by
    have h1 : 1 ≤ M := by linarith [abs_nonneg (ν : ℝ)]
    have h2 : |(ν : ℝ)| + 1 ≤ N := le_trans hν6 hN
    have h3 : N ≤ M * N := le_mul_of_one_le_left hN0.le h1
    linarith
  -- Split
  have hsplit := hS X k (Real.log x) A0 ν M N ξ α β hM0 hN0 hνMN (fun m hm => (hα m hm).1)
    (fun s hs => (hβ s hs).1)
  -- Avg
  obtain ⟨σ, hσ, hAvg⟩ := hA X k (Real.log x) A0 ν M N ξ α β hξ
  -- Scales
  obtain ⟨⟨n, hnL, h2n, hom⟩, hZ⟩ := hScb x hxS X hX k M N hR hJ hN hMN
  -- BHyp: Y ≥ 1, f ≤ cY Y, w_1 ≥ Cflat log L ≥ 0 so f ≥ 1
  obtain ⟨_, _, hw, _, hY1, hfY⟩ := hR.1
  have hf1 : 1 ≤ BFirst K0 hK0 X hX := by
    unfold BFirst
    apply Real.one_le_exp
    exact le_trans (mul_nonneg hCf0.le (Real.log_nonneg hL1)) (hw _)
  -- the Z-sifted β avoids every site
  have hβ' : ∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
      ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hβ s hs
    refine ⟨h1, h2, ?_⟩
    rintro ⟨i, p, hp⟩
    exact h3 p (Finset.mem_filter.1 hp).2 (hZ i p hp)
  have hYM : x ^ (1 / 6 : ℝ) ≤ k.Y * M := le_trans hM (le_mul_of_one_le_left hM0.le hY1)
  -- the four bounds
  have hOn := hOb x hxO X hX k M N Sa Sb σ α β n hR hJ hM0 hYM hN h2n hσ hα hSa hβ' hSb hom
  have hGn := hGb x hxG X hX k M N Sa Sb ξ α β hR hJ hV hM hN hMN hξ hα hSa hβ hSb
  have hTn := hTb x hxT X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hα hSa hβ hSb
  have hWn := hWb x hxW X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hα hSa hβ hSb
  -- the norm chain
  have hq : ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      ‖copSum X k (Real.log x) A0 ν M N ξ α β‖ + ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  refine combine k.Y M N ((Sa * Sb) ^ 2) (Real.log x) (BFirst K0 hK0 X hX) x E0 A0 cY CG CT CW CO
    (n : ℝ) _ _ _ _ _ _ hY1 hM0 hN0 (sq_nonneg _) hL1 hf1 hfY hcY hx0 (Nat.cast_nonneg n) hnL hq ?_
    hGn hTn hWn hOn
  refine le_trans hAvg ?_
  rw [cop_decomp]
  exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)

end H617
end


-- 原模块 Tau1P630
section
/-!
# Tau1 (the paper line 887) through the gate: `EngineHeadPlan.Tau1`.

Route (fresh namespace `Tau1P630`; ideas of n73 and of the gated Tau2 proof n41):
* `pick_spec`/`key`/`sq_le`: for `n ≥ 1`, a pair `(d1, d2)` of divisors gives the four-factorization
 `n = g * (d1/g) * (d2/g) * (n / lcm d1 d2)`, `g = gcd d1 d2`; deleting a factor `u` with
 `n ≤ u^4` (one exists: else the product of the first three is `< n^3`) leaves a triple whose
 product `d` divides `n` and has `d^4 ≤ n^3`. With the deleted position this is injective, so
 `τ(n)^2 ≤ 4 #{triples in [1,D]^3, product ≤ D, product ∣ n}` when `t^4 ≤ n^3 → t ≤ D`.
* `count_le`: `#{h ∈ [1,H] : d ∣ l h - ν} ≤ H / d + 1` when `gcd(l, ν) = 1` (all solutions are
 congruent mod `d`, since a solution forces `gcd(d, l) = 1`).
* `main_sum`: swap the sums; `small_sum`, `cube_eq`: `∑ (H/d + 1) ≤ (H + D) H_D^3`.
* `main`: `D = ⌊X^{3/4}⌋₊`, `X = lH + |ν|`, `H_D ≤ 1 + log D ≤ 1 + log X`.
-/

open Finset

namespace Tau1P630

/-- Product of a triple. -/
def tp (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

/-- Triples in `[1,D]^3` with product at most `D`. -/
def small (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D)).filter (fun t => tp t ≤ D)

/-- Delete one of the four factors `g, a, b, c` of `n`: the first one whose fourth power is
at least `n`, recording its position. -/
def pick (n g a b c : ℕ) : ℕ × (ℕ × ℕ × ℕ) :=
  if n ≤ g ^ 4 then (0, (a, b, c))
  else if n ≤ a ^ 4 then (1, (g, b, c))
  else if n ≤ b ^ 4 then (2, (g, a, c))
  else (3, (g, a, b))

/-- The deletion map on a pair of divisors of `n`. -/
def delMap (n : ℕ) (p : ℕ × ℕ) : ℕ × (ℕ × ℕ × ℕ) :=
  pick n (Nat.gcd p.1 p.2) (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) (n / Nat.lcm p.1 p.2)

/-- A left inverse of `delMap n` on pairs of divisors of `n`. -/
def delInv (n : ℕ) (q : ℕ × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  if q.1 = 0 then (n / tp q.2 * q.2.1, n / tp q.2 * q.2.2.1)
  else if q.1 = 1 then (q.2.1 * (n / tp q.2), q.2.1 * q.2.2.1)
  else if q.1 = 2 then (q.2.1 * q.2.2.1, q.2.1 * (n / tp q.2))
  else (q.2.1 * q.2.2.1, q.2.1 * q.2.2.2)

/-- If `t * u = n > 0` and `n ≤ u^4`, then `t^4 ≤ n^3`. -/
theorem pow4_of_big {n t u : ℕ} (hn : 0 < n) (htu : t * u = n) (hu : n ≤ u ^ 4) :
    t ^ 4 ≤ n ^ 3 := by
  have h1 : t ^ 4 * n ≤ t ^ 4 * u ^ 4 := Nat.mul_le_mul_left _ hu
  have h2 : t ^ 4 * u ^ 4 = n ^ 3 * n := by
    rw [← mul_pow, htu]; ring
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 hn

/-- The deletion on four positive factors of `n`. -/
theorem pick_spec (n g a b c : ℕ) (hn : 0 < n) (hprod : g * a * b * c = n) :
    delInv n (pick n g a b c) = (g * a, g * b) ∧ (pick n g a b c).1 < 4 ∧
      0 < (pick n g a b c).2.1 ∧ 0 < (pick n g a b c).2.2.1 ∧ 0 < (pick n g a b c).2.2.2 ∧
      tp (pick n g a b c).2 ∣ n ∧ tp (pick n g a b c).2 ^ 4 ≤ n ^ 3 := by
  have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  unfold pick
  split_ifs with H0 H1 H2
  · -- delete `g`
    have hdiv : n / (a * b * c) = g :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_, by norm_num, ha, hb, hc, ?_, ?_⟩
    · simp [delInv, tp, hdiv]
    · exact Dvd.intro_left g (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H0
  · -- delete `a`
    have hdiv : n / (g * b * c) = a :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_, by norm_num, hg, hb, hc, ?_, ?_⟩
    · simp [delInv, tp, hdiv]
    · exact Dvd.intro_left a (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H1
  · -- delete `b`
    have hdiv : n / (g * a * c) = b :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_, by norm_num, hg, ha, hc, ?_, ?_⟩
    · simp [delInv, tp, hdiv]
    · exact Dvd.intro_left b (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H2
  · -- delete `c`: here `g^4, a^4, b^4 < n`
    refine ⟨?_, by norm_num, hg, ha, hb, ?_, ?_⟩
    · simp [delInv]
    · exact Dvd.intro c (by simp only [tp]; exact hprod)
    · simp only [tp]
      have H0' : g ^ 4 < n := not_le.mp H0
      have H1' : a ^ 4 < n := not_le.mp H1
      have H2' : b ^ 4 < n := not_le.mp H2
      calc (g * a * b) ^ 4 = g ^ 4 * a ^ 4 * b ^ 4 := by ring
        _ ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul H0'.le H1'.le) H2'.le
        _ = n ^ 3 := by ring

/-- The four factors attached to a pair of divisors. -/
theorem key (n : ℕ) (hn : 0 < n) (d1 d2 : ℕ) (h1 : d1 ∣ n) (h2 : d2 ∣ n) :
    ∃ g a b c : ℕ, delMap n (d1, d2) = pick n g a b c ∧ g * a = d1 ∧ g * b = d2 ∧
      g * a * b * c = n := by
  have hd1 : 0 < d1 := Nat.pos_of_dvd_of_pos h1 hn
  have hgpos : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1
  have hga : Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2) = d1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 d2)
  have hgb : Nat.gcd d1 d2 * (d2 / Nat.gcd d1 d2) = d2 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d1 d2)
  have hlcm : Nat.lcm d1 d2 =
      Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2) * (d2 / Nat.gcd d1 d2) := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [Nat.gcd_mul_lcm]
    calc d1 * d2 = (Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2)) *
          (Nat.gcd d1 d2 * (d2 / Nat.gcd d1 d2)) := by rw [hga, hgb]
      _ = Nat.gcd d1 d2 * (Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2) * (d2 / Nat.gcd d1 d2)) := by
          ring
  refine ⟨Nat.gcd d1 d2, d1 / Nat.gcd d1 d2, d2 / Nat.gcd d1 d2, n / Nat.lcm d1 d2, rfl, hga,
    hgb, ?_⟩
  rw [← hlcm]
  exact Nat.mul_div_cancel' (Nat.lcm_dvd h1 h2)

/-- Each factor of a product of three positive naturals is at most the product. -/
theorem comp_le {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ≤ x * y * z ∧ y ≤ x * y * z ∧ z ≤ x * y * z := by
  refine ⟨?_, ?_, ?_⟩
  · calc x = x * 1 * 1 := by ring
      _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hy) hz
  · calc y = 1 * y * 1 := by ring
      _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hx le_rfl) hz
  · calc z = 1 * 1 * z := by ring
      _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hx hy) le_rfl

/-- `τ(n)^2 ≤ 4 #{t ∈ small D : tp t ∣ n}` for `n ≥ 1`, when every `t` with `t^4 ≤ n^3` is `≤ D`. -/
theorem sq_le (n D : ℕ) (hn : 0 < n) (hD : ∀ t : ℕ, t ^ 4 ≤ n ^ 3 → t ≤ D) :
    (n.divisors.card) ^ 2 ≤ 4 * ((small D).filter (fun t => tp t ∣ n)).card := by
  have hspec : ∀ p ∈ n.divisors ×ˢ n.divisors, delInv n (delMap n p) = p ∧
      delMap n p ∈ range 4 ×ˢ (small D).filter (fun t => tp t ∣ n) := by
    rintro ⟨d1, d2⟩ hp
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    obtain ⟨g, a, b, c, hdm, hga, hgb, hprod⟩ := key n hn d1 d2 hp.1.1 hp.2.1
    obtain ⟨hinv, hlt, hp1, hp2, hp3, hdvd, hpow⟩ := pick_spec n g a b c hn hprod
    rw [hdm]
    refine ⟨by rw [hinv, hga, hgb], ?_⟩
    have htpD : tp (pick n g a b c).2 ≤ D := hD _ hpow
    have hcl := comp_le hp1 hp2 hp3
    simp only [tp] at htpD
    rw [mem_product, mem_range, mem_filter]
    refine ⟨hlt, ?_, hdvd⟩
    unfold small
    rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
    exact ⟨⟨⟨hp1, hcl.1.trans htpD⟩, ⟨hp2, hcl.2.1.trans htpD⟩, ⟨hp3, hcl.2.2.trans htpD⟩⟩,
      htpD⟩
  have hinj : Set.InjOn (delMap n) ↑(n.divisors ×ˢ n.divisors) := by
    intro p hp q hq hpq
    rw [← (hspec p hp).1, ← (hspec q hq).1, hpq]
  have hmaps : Set.MapsTo (delMap n) ↑(n.divisors ×ˢ n.divisors)
      ↑(range 4 ×ˢ (small D).filter (fun t => tp t ∣ n)) :=
    fun p hp => (hspec p hp).2
  calc (n.divisors.card) ^ 2 = (n.divisors ×ˢ n.divisors).card := by rw [card_product, sq]
    _ ≤ (range 4 ×ˢ (small D).filter (fun t => tp t ∣ n)).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ = 4 * ((small D).filter (fun t => tp t ∣ n)).card := by rw [card_product, card_range]

/-- `#{h ∈ [1,H] : d ∣ l h - ν} ≤ H / d + 1` when `gcd(l, ν) = 1`. -/
theorem count_le (l : ℕ) (ν : ℤ) (hcop : Int.gcd (l : ℤ) ν = 1) (H d : ℕ) :
    ((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card ≤ H / d + 1 := by
  have hc : IsCoprime (l : ℤ) ν := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hmod : ∀ h ∈ (Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν),
      ∀ h' ∈ (Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν), h % d = h' % d := by
    intro h hh h' hh'
    rw [mem_filter] at hh hh'
    obtain ⟨k, hk⟩ := hh.2
    obtain ⟨u, v, huv⟩ := hc
    have hdl : IsCoprime (d : ℤ) (l : ℤ) := ⟨-v * k, u + v * h, by linear_combination huv + v * hk⟩
    have h3 : (d : ℤ) ∣ (l : ℤ) * ((h' : ℤ) - (h : ℤ)) := by
      have := dvd_sub hh'.2 hh.2
      convert this using 1
      ring
    exact Nat.modEq_iff_dvd.mpr (hdl.dvd_of_dvd_mul_left h3)
  have hinj : Set.InjOn (fun h : ℕ => h / d)
      ↑((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)) := by
    intro h hh h' hh' heq
    have hm := hmod h hh h' hh'
    have heq' : h / d = h' / d := heq
    rw [← Nat.div_add_mod h d, ← Nat.div_add_mod h' d, heq', hm]
  have hmaps : Set.MapsTo (fun h : ℕ => h / d)
      ↑((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)) ↑(range (H / d + 1)) := by
    intro h hh
    have hh' : h ∈ (Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν) := hh
    rw [mem_filter, mem_Icc] at hh'
    show h / d ∈ range (H / d + 1)
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hh'.1.2)
  calc ((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card
      ≤ (range (H / d + 1)).card := card_le_card_of_injOn _ hmaps hinj
    _ = H / d + 1 := card_range _

/-- The sum of `τ(lh - ν)^2` over `h ≤ H` against the sum over small triples. -/
theorem main_sum (l H : ℕ) (ν : ℤ) (hcop : Int.gcd (l : ℤ) ν = 1) (D : ℕ)
    (hD : ∀ h ∈ Icc 1 H, ∀ t : ℕ, t ^ 4 ≤ ((l : ℤ) * (h : ℤ) - ν).toNat ^ 3 → t ≤ D) :
    ∑ h ∈ Icc 1 H, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2 ≤
      4 * ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1) := by
  have step1 : ∀ h ∈ Icc 1 H,
      ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2 ≤
        4 * (((small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
    intro h hh
    by_cases hz : 0 < (l : ℤ) * (h : ℤ) - ν
    · have hn : 0 < ((l : ℤ) * (h : ℤ) - ν).toNat := by omega
      have h1 := sq_le _ D hn (hD h hh)
      have hfilt : (small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν) =
          (small D).filter (fun t => tp t ∣ ((l : ℤ) * (h : ℤ) - ν).toNat) := by
        apply filter_congr
        intro t _
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz.le]
        exact ⟨fun h2 => h2.2, fun h2 => ⟨hz, h2⟩⟩
      rw [hfilt]
      exact_mod_cast h1
    · have h0 : ((l : ℤ) * (h : ℤ) - ν).toNat = 0 := by omega
      rw [h0, Nat.divisors_zero, card_empty]
      simp
  have step2 : ∑ h ∈ Icc 1 H, (((small D).filter (fun t =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) =
      ∑ t ∈ small D, (((Icc 1 H).filter (fun h : ℕ =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
    simp only [card_filter]
    push_cast
    exact Finset.sum_comm
  have step3 : ∀ t ∈ small D, (((Icc 1 H).filter (fun h : ℕ =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) ≤
      (H : ℝ) / (tp t : ℝ) + 1 := by
    intro t _
    have h1 : ((Icc 1 H).filter (fun h : ℕ =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card ≤
        ((Icc 1 H).filter (fun h : ℕ => (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card := by
      apply card_le_card
      intro h
      rw [mem_filter, mem_filter]
      exact fun hh => ⟨hh.1, hh.2.2⟩
    have h2 := count_le l ν hcop H (tp t)
    calc (((Icc 1 H).filter (fun h : ℕ =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ)
        ≤ ((H / tp t + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ = ((H / tp t : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (H : ℝ) / (tp t : ℝ) + 1 := by gcongr; exact Nat.cast_div_le
  calc ∑ h ∈ Icc 1 H, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2
      ≤ ∑ h ∈ Icc 1 H, 4 * (((small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) :=
        sum_le_sum step1
    _ = 4 * ∑ h ∈ Icc 1 H, (((small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
        rw [mul_sum]
    _ = 4 * ∑ t ∈ small D, (((Icc 1 H).filter (fun h : ℕ =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
        rw [step2]
    _ ≤ 4 * ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum step3) (by norm_num)

/-- `∑_{t ∈ [1,D]^3} 1/(t1 t2 t3) = H_D^3`. -/
theorem cube_eq (D : ℕ) :
    ((harmonic D : ℚ) : ℝ) ^ 3 =
      ∑ t ∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D), (1 : ℝ) / (tp t : ℝ) := by
  have hH : ((harmonic D : ℚ) : ℝ) = ∑ i ∈ Icc 1 D, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hH, Finset.sum_product, pow_three, Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [tp]
  push_cast
  ring

/-- `∑_{t ∈ small D} (H / tp t + 1) ≤ (H + D) H_D^3`. -/
theorem small_sum (H D : ℕ) :
    ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1) ≤ ((H : ℝ) + D) * ((harmonic D : ℚ) : ℝ) ^ 3 := by
  have h1 : ∀ t ∈ small D,
      (H : ℝ) / (tp t : ℝ) + 1 ≤ ((H : ℝ) + D) * ((1 : ℝ) / (tp t : ℝ)) := by
    intro t ht
    have hmem := ht
    unfold small at hmem
    rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hmem
    have htp : 0 < tp t := by
      unfold tp
      have := hmem.1.1.1; have := hmem.1.2.1.1; have := hmem.1.2.2.1
      positivity
    have hpos : (0 : ℝ) < (tp t : ℝ) := by exact_mod_cast htp
    have hle : (tp t : ℝ) ≤ D := by exact_mod_cast hmem.2
    have h1D : (1 : ℝ) ≤ (D : ℝ) / (tp t : ℝ) := by rw [le_div_iff₀ hpos]; linarith
    calc (H : ℝ) / (tp t : ℝ) + 1 ≤ (H : ℝ) / (tp t : ℝ) + (D : ℝ) / (tp t : ℝ) := by linarith
      _ = ((H : ℝ) + D) * ((1 : ℝ) / (tp t : ℝ)) := by rw [mul_one_div, add_div]
  calc ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1)
      ≤ ∑ t ∈ small D, ((H : ℝ) + D) * ((1 : ℝ) / (tp t : ℝ)) := sum_le_sum h1
    _ = ((H : ℝ) + D) * ∑ t ∈ small D, (1 : ℝ) / (tp t : ℝ) := by rw [mul_sum]
    _ ≤ ((H : ℝ) + D) * ∑ t ∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D), (1 : ℝ) / (tp t : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => by positivity))
          (by positivity)
    _ = ((H : ℝ) + D) * ((harmonic D : ℚ) : ℝ) ^ 3 := by rw [cube_eq]

/-- The frozen statement `EngineHeadPlan.Tau1`. -/
theorem main : EngineHeadPlan.Tau1 := by
  intro l Hh ν _hl hcop
  have hX : (l : ℝ) * (Hh : ℝ) + |(ν : ℝ)| = ((l * Hh + ν.natAbs : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hX]
  set Xn : ℕ := l * Hh + ν.natAbs with hXn
  set D : ℕ := ⌊(Xn : ℝ) ^ (3 / 4 : ℝ)⌋₊ with hDdef
  have hXnn : (0 : ℝ) ≤ (Xn : ℝ) := Nat.cast_nonneg _
  have hpow : ((Xn : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (Xn : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXnn, ← Real.rpow_natCast]
    norm_num
  have hDprop : ∀ t : ℕ, t ^ 4 ≤ Xn ^ 3 → t ≤ D := by
    intro t ht
    apply Nat.le_floor
    by_contra hlt
    have h1 : ((Xn : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (t : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ (not_le.mp hlt) (Real.rpow_nonneg hXnn _) (by norm_num)
    rw [hpow] at h1
    have h2 : ((Xn ^ 3 : ℕ) : ℝ) < ((t ^ 4 : ℕ) : ℝ) := by push_cast; exact h1
    have h3 := Nat.cast_lt.mp h2
    omega
  have hnX : ∀ h ∈ Icc 1 Hh, ((l : ℤ) * (h : ℤ) - ν).toNat ≤ Xn := by
    intro h hh
    rw [mem_Icc] at hh
    have : (l : ℤ) * h ≤ (l : ℤ) * Hh := by exact_mod_cast Nat.mul_le_mul_left l hh.2
    omega
  have hD : ∀ h ∈ Icc 1 Hh, ∀ t : ℕ, t ^ 4 ≤ ((l : ℤ) * (h : ℤ) - ν).toNat ^ 3 → t ≤ D :=
    fun h hh t ht => hDprop t (ht.trans (Nat.pow_le_pow_left (hnX h hh) 3))
  have hDX : (D : ℝ) ≤ (Xn : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hXnn _)
  have hharm0 : (0 : ℝ) ≤ ((harmonic D : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hlogX : 0 ≤ Real.log (Xn : ℝ) := Real.log_natCast_nonneg _
  have hharm : ((harmonic D : ℚ) : ℝ) ≤ 1 + Real.log (Xn : ℝ) := by
    calc ((harmonic D : ℚ) : ℝ) ≤ 1 + Real.log D := harmonic_le_one_add_log D
      _ ≤ 1 + Real.log (Xn : ℝ) := by
        rcases Nat.eq_zero_or_pos D with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
        · have hXn1 : 1 ≤ Xn := by
            by_contra h0
            have hX0 : Xn = 0 := by omega
            rw [hX0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hDX
            have : (1 : ℝ) ≤ D := by exact_mod_cast hpos
            linarith
          have hle : (Xn : ℝ) ^ (3 / 4 : ℝ) ≤ (Xn : ℝ) := by
            calc (Xn : ℝ) ^ (3 / 4 : ℝ) ≤ (Xn : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hXn1) (by norm_num)
              _ = Xn := Real.rpow_one _
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos
          have := Real.log_le_log hDpos (hDX.trans hle)
          linarith
  have hlogX1 : (0 : ℝ) ≤ 1 + Real.log (Xn : ℝ) := by linarith
  calc ∑ h ∈ Icc 1 Hh, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2
      ≤ 4 * ∑ t ∈ small D, ((Hh : ℝ) / (tp t : ℝ) + 1) := main_sum l Hh ν hcop D hD
    _ ≤ 4 * (((Hh : ℝ) + D) * ((harmonic D : ℚ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (small_sum Hh D) (by norm_num)
    _ ≤ 4 * (((Hh : ℝ) + (Xn : ℝ) ^ (3 / 4 : ℝ)) * (1 + Real.log (Xn : ℝ)) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul (by linarith) (pow_le_pow_left₀ hharm0 hharm 3) (by positivity)
        have := Real.rpow_nonneg hXnn (3 / 4 : ℝ)
        positivity
    _ = 4 * ((Hh : ℝ) + (Xn : ℝ) ^ (3 / 4 : ℝ)) * (1 + Real.log (Xn : ℝ)) ^ 3 := by ring

end Tau1P630
end


-- 原模块 PrimCore635
section
/-!
# PrimCore (the paper line 947), proof of the frozen `EngineHeadPlan.PrimCore`

Fresh namespace `PrimCore635`; the frozen file `HeadPlan602` is imported by name and nothing it
defines is restated.

Route. `Dfull - Dprim = E * ∑ (Dterm - [P] Dterm) = E * ∑ [¬P] Dterm` with `E = η(a/Y) η(b/Y)`.
If `E = 0` both sides vanish. Otherwise `|ν(a-b)| < Z`. At a non-primitive position write
`Dterm = c * ([t = ν(a-b)] - Hnu t)`, `t = bmk - ars`, `c = α_m conj α_r β_k conj β_s`.
* `t = 0`: the raw indicator is `[0 = ν(a-b)] = 0` (`ν ≠ 0`, `a ≠ b`), so `Dterm = -(c * Hnu 0)`.
* `t ≠ 0`, `c ≠ 0`: then `β_k ≠ 0`, `β_s ≠ 0`; a prime `p` divides `gcd(m,s)` or `gcd(r,k)`, so it
 divides `s` or `k`, hence `p > Z` by sifting, and it divides `t`, so `|t| ≥ p > Z`. Then the raw
 indicator vanishes (`|ν(a-b)| < Z`) and `ψ1(-(t/Y)/ν) = 0` since `|t|/(Y|ν|) > Z/(Y|ν|) > T0`.
-/

namespace PrimCore635

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- At a non-primitive position where `β_k ≠ 0` and `β_s ≠ 0`, some prime `p > Z` divides
`t = bmk - ars`. -/
theorem exists_big_prime_dvd (β : ℤ → ℂ) (Z : ℝ)
    (hβ : ∀ s : ℤ, β s ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s)
    (a b : ℕ) (m kk r s : ℤ) (hkk : β kk ≠ 0) (hs : β s ≠ 0)
    (hnp : ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1)) :
    ∃ p : ℕ, Z < (p : ℝ) ∧ (p : ℤ) ∣ (b : ℤ) * m * kk - (a : ℤ) * r * s := by
  rcases not_and_or.mp hnp with h | h
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpd' : (p : ℤ) ∣ ((Int.gcd m s : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hm : (p : ℤ) ∣ m := dvd_trans hpd' (Int.gcd_dvd_left m s)
    have hs' : (p : ℤ) ∣ s := dvd_trans hpd' (Int.gcd_dvd_right m s)
    refine ⟨p, ?_, ?_⟩
    · by_contra hle
      exact hβ s hs p hp (not_lt.mp hle) hs'
    · exact dvd_sub ((hm.mul_left (b : ℤ)).mul_right kk) (hs'.mul_left ((a : ℤ) * r))
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpd' : (p : ℤ) ∣ ((Int.gcd r kk : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hr : (p : ℤ) ∣ r := dvd_trans hpd' (Int.gcd_dvd_left r kk)
    have hk : (p : ℤ) ∣ kk := dvd_trans hpd' (Int.gcd_dvd_right r kk)
    refine ⟨p, ?_, ?_⟩
    · by_contra hle
      exact hβ kk hkk p hp (not_lt.mp hle) hk
    · exact dvd_sub (hk.mul_left ((b : ℤ) * m)) ((hr.mul_left (a : ℤ)).mul_right s)

/-- The core computation for one position, for an abstract coefficient `c` and shift `t`. -/
theorem core_term (k : Kern) (L A0 : ℝ) (ν : ℤ) (T0 Z : ℝ) (a b : ℕ) (c : ℂ) (t : ℤ)
    (hν : ν ≠ 0) (hY : 0 < k.Y) (hab : a ≠ b)
    (hψ : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0)
    (hT : T0 * |(ν : ℝ)| * k.Y < Z)
    (hZ : |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| < Z)
    (hp : c ≠ 0 → t ≠ 0 → ∃ p : ℕ, Z < (p : ℝ) ∧ (p : ℤ) ∣ t) :
    c * ((if t = ν * ((a : ℤ) - b) then 1 else 0) - Hnu k L A0 ν t a b) =
      (if t = 0 then -(c * Hnu k L A0 ν 0 a b) else 0) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hab' : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have hraw : ¬ ((0 : ℤ) = ν * ((a : ℤ) - b)) := fun h => mul_ne_zero hν hab' h.symm
    rw [ite_eq_right hraw, ite_eq_left rfl]
    ring
  · rw [ite_eq_right ht0]
    by_cases hc : c = 0
    · rw [hc, zero_mul]
    · obtain ⟨p, hZp, hpt⟩ := hp hc ht0
      have htabs : (p : ℝ) ≤ |(t : ℝ)| := by
        have h1 : (p : ℤ) ≤ |t| := Int.le_of_dvd (abs_pos.mpr ht0) ((dvd_abs _ _).mpr hpt)
        have h2 : ((p : ℤ) : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast h1
        rw [Int.cast_abs] at h2
        exact_mod_cast h2
      have hraw : ¬ (t = ν * ((a : ℤ) - b)) := by
        intro h
        have h3 : |(t : ℝ)| = |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| := by
          rw [h]
          push_cast
          rfl
        linarith
      have hνpos : 0 < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
      have hψ0 : k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) = 0 := by
        apply hψ
        rw [abs_neg, abs_div, abs_div, abs_of_pos hY, lt_div_iff₀ hνpos, lt_div_iff₀ hY]
        have h4 : T0 * |(ν : ℝ)| * k.Y = T0 * k.Y * |(ν : ℝ)| := by ring
        linarith
      have hHnu : Hnu k L A0 ν t a b = 0 := by
        unfold Hnu
        rw [hψ0]
        simp
      rw [ite_eq_right hraw, hHnu]
      ring

/-- One position of the box: `Dterm - [P] Dterm = [¬P ∧ t = 0] (-(c * Hnu 0))`. -/
theorem term_eq (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (T0 Z : ℝ) (a b : ℕ)
    (hν : ν ≠ 0) (hY : 0 < k.Y) (hab : a ≠ b)
    (hψ : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0)
    (hβ : ∀ s : ℤ, β s ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s)
    (hT : T0 * |(ν : ℝ)| * k.Y < Z)
    (hZ : |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| < Z)
    (m kk r s : ℤ) :
    Dterm k L A0 ν α β a b m kk r s -
        (if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0) =
      (if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = 0 then
        -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) * Hnu k L A0 ν 0 a b)
      else 0) := by
  by_cases hP : Int.gcd m s = 1 ∧ Int.gcd r kk = 1
  · rw [ite_eq_left hP, sub_self, ite_eq_right (fun h => h.1 hP)]
  · rw [ite_eq_right hP, sub_zero]
    have hcond : (¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
        (b : ℤ) * m * kk - (a : ℤ) * r * s = 0) ↔ (b : ℤ) * m * kk - (a : ℤ) * r * s = 0 :=
      ⟨fun h => h.2, fun h => ⟨hP, h⟩⟩
    rw [if_congr hcond rfl rfl]
    unfold Dterm
    apply core_term k L A0 ν T0 Z a b _ _ hν hY hab hψ hT hZ
    intro hc _
    have hkk : β kk ≠ 0 := by
      intro h0
      apply hc
      rw [h0]
      ring
    have hs : β s ≠ 0 := by
      intro h0
      apply hc
      rw [h0]
      simp
    exact exists_big_prime_dvd β Z hβ a b m kk r s hkk hs hP

/-- The frozen `EngineHeadPlan.PrimCore`. -/
theorem main : EngineHeadPlan.PrimCore := by
  intro k L A0 ν α β M N T0 Z a b hν hY hab hψ hβ hT hZ
  unfold Dfull Dprim
  by_cases hE : k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) = 0
  · rw [hE]
    simp
  · have hZ' := hZ hE
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun kk _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    exact term_eq k L A0 ν α β T0 Z a b hν hY hab hψ hβ hT hZ' m kk r s

end PrimCore635
end


-- 原模块 Scales631Finite
section
namespace Scales631
open Reg Dirty Engine EngineRoot Finset

lemma group_card {X : Data} {G : Finset (Site X)} (hG : IsG (setup X) G) :
    G.card = X.K * (X.J + 1) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun q : Site X => q.1) (s := G) (t := Finset.univ) (by simp)
  calc
    G.card = ∑ i : Fin X.K, (G.filter (fun q => q.1 = i)).card := h
    _ = ∑ _i : Fin X.K, (X.J + 1) := Finset.sum_congr rfl (fun i _ => hG i)
    _ = X.K * (X.J + 1) := by simp

lemma prime_cap {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ}
    {ψ : ℝ → ℝ} {X : Data} {hX : X.K = K0} {k : Kern}
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    (p : ℝ) ≤ Real.exp (L ^ θ) := by
  have hb : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  rw [h.1.1 i] at hb
  have hpN : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  calc
    (p : ℝ) ≤ (⌊Real.exp (c * X.w i)⌋₊ : ℕ) := by exact_mod_cast hpN
    _ ≤ Real.exp (c * X.w i) := Nat.floor_le (le_of_lt (Real.exp_pos _))
    _ ≤ Real.exp (L ^ θ) := Real.exp_le_exp.mpr (h.2.1 i)

lemma omission_cap {X : Data} {G : Finset (Site X)} (hG : IsG (setup X) G)
    {B : ℝ} (hB : ∀ q : Site X, (val q : ℝ) ≤ Real.exp B)
    {D : ℕ} (hD : IsOmission X G D) :
    (D : ℝ) ≤ Real.exp ((X.K : ℝ) * (X.J + 1) * B) := by
  classical
  rcases hD with ⟨o, ho, rfl⟩
  have hsub : ∏ q ∈ G \ Finset.univ.image o, val q ≤ ∏ q ∈ G, val q := by
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
    intro q _ _
    exact (Finset.mem_filter.mp q.2.2).2.one_lt.le
  calc
    ((∏ q ∈ G \ Finset.univ.image o, val q : ℕ) : ℝ) ≤
        ((∏ q ∈ G, val q : ℕ) : ℝ) := by exact_mod_cast hsub
    _ = ∏ q ∈ G, (val q : ℝ) := by simp only [Nat.cast_prod]
    _ ≤ ∏ _q ∈ G, Real.exp B := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun q _ => hB q)
    _ = Real.exp B ^ G.card := by rw [Finset.prod_const]
    _ = Real.exp ((G.card : ℝ) * B) := (Real.exp_nat_mul B G.card).symm
    _ = Real.exp ((X.K : ℝ) * (X.J + 1) * B) := by rw [group_card hG]; push_cast; rfl

end Scales631
end


-- 原模块 Scales631Scalar
section
namespace Scales631

lemma absorption (a s : ℝ) (ha : 1 ≤ a) (hs : s < 1) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → a * L ^ s ≤ L := by
  let L0 : ℝ := a ^ ((1 - s)⁻¹)
  have hs0 : 0 < 1 - s := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hL01 : 1 ≤ L0 := Real.one_le_rpow ha (inv_nonneg.mpr hs0.le)
  refine ⟨L0, hL01, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := hL01.trans hL
  have hL0 : 0 < L := by linarith
  have hap : a ≤ L ^ (1-s) := by
    calc
      a = L0 ^ (1-s) := (Real.rpow_inv_rpow ha0 (ne_of_gt hs0)).symm
      _ ≤ L ^ (1-s) := Real.rpow_le_rpow (by linarith) hL hs0.le
  calc
    a * L ^ s ≤ L ^ (1-s) * L ^ s := mul_le_mul_of_nonneg_right hap (Real.rpow_nonneg hL0.le _)
    _ = L ^ ((1-s)+s) := (Real.rpow_add hL0 _ _).symm
    _ = L := by rw [sub_add_cancel, Real.rpow_one]

lemma scalar_scales (K : ℕ) (κ θ C : ℝ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hs : θ + κ < 1) (hC : 0 ≤ C) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → ∀ J : ℕ, (J : ℝ) ≤ L ^ κ →
      ∃ n : ℕ, (n : ℝ) ≤ L ∧
        (K : ℝ) * (J + 1) * L ^ θ < (n : ℝ) * Real.log 2 ∧
        (n : ℝ) * Real.log 2 + C * L ^ θ ≤ L / 6 := by
  let a : ℝ := 6 * (1 + 2 * K + C)
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have ha : 1 ≤ a := by dsimp [a]; linarith
  obtain ⟨L0, hL01, habs⟩ := absorption a (θ+κ) ha hs
  refine ⟨L0, hL01, ?_⟩
  intro L hL J hJ
  have hL1 : 1 ≤ L := hL01.trans hL
  have hLpos : 0 < L := by linarith
  have hθ0 : 0 ≤ L ^ θ := Real.rpow_nonneg hLpos.le _
  have hκ1 : 1 ≤ L ^ κ := Real.one_le_rpow hL1 hκ.le
  have hs1 : 1 ≤ L ^ (θ+κ) := Real.one_le_rpow hL1 (by linarith)
  have hθs : L ^ θ ≤ L ^ (θ+κ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  let S : ℝ := (K : ℝ) * (J + 1) * L ^ θ
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hScap : S ≤ 2 * K * L ^ (θ+κ) := by
    have hJcap : (J : ℝ) + 1 ≤ 2 * L ^ κ := by linarith
    have hm := mul_le_mul_of_nonneg_left hJcap hK
    have hm2 := mul_le_mul_of_nonneg_right hm hθ0
    calc
      S ≤ (K : ℝ) * (2 * L ^ κ) * L ^ θ := hm2
      _ = 2 * K * L ^ (θ+κ) := by rw [Real.rpow_add hLpos]; ring
  have hlog0 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hloglo : (1/6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hloghi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  let n : ℕ := ⌊S / Real.log 2⌋₊ + 1
  have hstrict : S < (n : ℝ) * Real.log 2 := by
    have hf := Nat.lt_floor_add_one (S / Real.log 2)
    have hf' : S / Real.log 2 < (n : ℝ) := by simpa [n] using hf
    exact (div_lt_iff₀ hlog0).mp hf'
  have hupper : (n : ℝ) * Real.log 2 ≤ S + Real.log 2 := by
    have hf := Nat.floor_le (div_nonneg hS0 hlog0.le)
    have hf' : (n : ℝ) - 1 ≤ S / Real.log 2 := by simpa [n] using hf
    have hm := (le_div_iff₀ hlog0).mp hf'
    nlinarith only [hm]
  have hbudget : (n : ℝ) * Real.log 2 + C * L ^ θ ≤ L / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hθs hC
    have hab := habs L hL
    dsimp [a] at hab
    nlinarith only [hupper, hScap, hmul, hloghi, hs1, hab]
  have hnL : (n : ℝ) ≤ L := by
    have hcpos : 0 ≤ C * L ^ θ := mul_nonneg hC hθ0
    have hmul := mul_le_mul_of_nonneg_left hloglo (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith only [hbudget, hcpos, hmul]
  exact ⟨n, hnL, hstrict, hbudget⟩

end Scales631
end


-- 原模块 Scales631Main
section
namespace Scales631
open Reg Dirty Engine EngineRoot

/-- The exact audited target; all choices are uniform over the varying datum. -/
theorem main : EngineHeadPlan.Scales := by
  intro K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hc hκ hθ hparam hCflat hcY hcθ
  have hs : θ + κ < 1 := by linarith
  obtain ⟨L0, hL01, hscalar⟩ := scalar_scales K0 κ θ cθ hκ hθ hs hcθ.le
  refine ⟨Real.exp L0, ?_⟩
  intro x hx X hX k M N hroot hJ hN hMN
  have hxpos : 0 < x := (Real.exp_pos L0).trans_le hx
  have hL : L0 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos L0) hx
    simpa only [Real.log_exp] using hh
  have hL1 : 1 ≤ Real.log x := hL01.trans hL
  obtain ⟨n, hn, hstrict, hbudget⟩ :=
    hscalar (Real.log x) hL X.J hroot.1.2.2.2.1
  have hY1 : 1 ≤ k.Y := hroot.1.2.2.2.2.1
  have hYpos : 0 < k.Y := by linarith
  have htwo : (2 : ℝ) ^ n * k.Y ≤ x ^ (1/6 : ℝ) := by
    calc
      (2 : ℝ) ^ n * k.Y = Real.exp ((n : ℝ) * Real.log 2 + Real.log k.Y) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_log hYpos]
      _ ≤ Real.exp (Real.log x / 6) := Real.exp_le_exp.mpr (by linarith [hroot.2.2.1])
      _ = x ^ (1/6 : ℝ) := by rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  refine ⟨⟨n, hn, ?_, ?_⟩, ?_⟩
  · by_cases hM : 0 ≤ M
    · calc
        (2 : ℝ) ^ n * k.Y * M ≤ N * M := mul_le_mul_of_nonneg_right (htwo.trans hN) hM
        _ = M * N := mul_comm _ _
        _ ≤ x ^ (2 : ℝ) := hMN
    · have hM0 : M ≤ 0 := le_of_lt (lt_of_not_ge hM)
      calc
        (2 : ℝ) ^ n * k.Y * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hM0
        _ ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hxpos.le _
  · intro G hG D hD
    have hcap := omission_cap hG
      (fun q : Site X => prime_cap hroot q.1 q.2.1 q.2.2) hD
    have hreal : (D : ℝ) < (2 : ℝ) ^ n := by
      calc
        (D : ℝ) ≤ Real.exp ((K0 : ℝ) * (X.J + 1) * Real.log x ^ θ) := by
          simpa only [hX] using hcap
        _ < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hstrict
        _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hreal
  · intro i p hp
    calc
      (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := prime_cap hroot i p hp
      _ ≤ Real.exp (Real.log x ^ (1-κ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))

end Scales631
end


-- 原模块 AvgP637
section
/-!
# Avg (the paper line 902) through the gate: `EngineHeadPlan.Avg`.

Fresh namespace `AvgP637`; the frozen `HeadPlan602` is imported by name and nothing is restated.
Route (n52; the written proof n80, L1-L9):
* `disc_mid`: a point of the closed unit disc is the mean of two points of the unit circle.
* `norm_le_of_mid`: if `a = (b + c) / 2` then `‖a‖ ≤ ‖b‖` or `‖a‖ ≤ ‖c‖`.
* `sig_update_mem`, `sig_update_notMem`: `sig` after changing one coordinate (`sig τ n` is a product
 over the Finset `n.primeFactors`, so each prime occurs at most once).
* `term_mid`: for coprime `n, m` (disjoint prime-factor sets), `τ ↦ sig τ n * conj (sig τ m) * D`
 satisfies the midpoint identity in every coordinate.
* `copSum_mid`: so does `copSum` (finite double sum, the coprimality `if`, a constant factor).
* `mid_induct`: induction over a finite set of coordinates, for an abstract `F` with the midpoint
 identity.
* `copSum_congr`: `copSum` reads `τ` only on the finite set `S0 X` of primes dividing some `aval a`.
* `main : EngineHeadPlan.Avg`: run `mid_induct` on `S0 X`, then put `σ = 1` off `S0 X`.
-/

namespace AvgP637

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead Function

/-- L1: a point of the closed unit disc is the mean of two points of the unit circle. -/
theorem disc_mid (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ z = (u + v) / 2 := by
  by_cases h0 : z = 0
  · refine ⟨1, -1, by simp, by simp, ?_⟩
    rw [h0]; ring
  · have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hr2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hs2 : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hrC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hwn : ‖z / ((‖z‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
      exact div_self hrpos.ne'
    have hwr : z / ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) = z := div_mul_cancel₀ z hrC
    refine ⟨z / ((‖z‖ : ℝ) : ℂ) * (((‖z‖ : ℝ) : ℂ) + ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I),
      z / ((‖z‖ : ℝ) : ℂ) * (((‖z‖ : ℝ) : ℂ) + ((-Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I),
      ?_, ?_, ?_⟩
    · rw [norm_mul, hwn, Complex.norm_add_mul_I, hs2,
        show ‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) = 1 by ring, Real.sqrt_one, one_mul]
    · rw [norm_mul, hwn, Complex.norm_add_mul_I, neg_sq, hs2,
        show ‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) = 1 by ring, Real.sqrt_one, one_mul]
    · have hsum : z / ((‖z‖ : ℝ) : ℂ) *
            (((‖z‖ : ℝ) : ℂ) + ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) +
          z / ((‖z‖ : ℝ) : ℂ) *
            (((‖z‖ : ℝ) : ℂ) + ((-Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) =
          2 * (z / ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hsum, hwr]; ring

/-- L2: if `a` is the mean of `b` and `c`, then `‖a‖` is at most one of `‖b‖`, `‖c‖`. -/
theorem norm_le_of_mid {a b c : ℂ} (h : a = (b + c) / 2) : ‖a‖ ≤ ‖b‖ ∨ ‖a‖ ≤ ‖c‖ := by
  have h2 : ‖a‖ ≤ (‖b‖ + ‖c‖) / 2 := by
    have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h, norm_div, hn2]
    have := norm_add_le b c
    linarith
  rcases le_total ‖b‖ ‖c‖ with hbc | hbc
  · right; linarith
  · left; linarith

/-- L4: changing a coordinate outside `n.primeFactors` does not change `sig _ n`. -/
theorem sig_update_notMem (τ : ℕ → ℂ) {p n : ℕ} (h : p ∉ n.primeFactors) (z : ℂ) :
    sig (update τ p z) n = sig τ n := by
  unfold sig
  exact Finset.prod_update_of_notMem h τ z

/-- L4: changing a coordinate inside `n.primeFactors`: the new value appears exactly once. -/
theorem sig_update_mem (τ : ℕ → ℂ) {p n : ℕ} (h : p ∈ n.primeFactors) (z : ℂ) :
    sig (update τ p z) n = z * ∏ q ∈ n.primeFactors.erase p, τ q := by
  unfold sig
  rw [← Finset.mul_prod_erase _ _ h, update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  exact update_of_ne (Finset.ne_of_mem_erase hq) z τ

/-- L5: one coprime term satisfies the midpoint identity in the coordinate `p`. -/
theorem term_mid (τ : ℕ → ℂ) (p n m : ℕ) (hnm : Nat.Coprime n m) (D u v : ℂ) :
    sig (update τ p ((u + v) / 2)) n * (starRingEnd ℂ) (sig (update τ p ((u + v) / 2)) m) * D =
      (sig (update τ p u) n * (starRingEnd ℂ) (sig (update τ p u) m) * D +
        sig (update τ p v) n * (starRingEnd ℂ) (sig (update τ p v) m) * D) / 2 := by
  by_cases hn : p ∈ n.primeFactors
  · have hm : p ∉ m.primeFactors := Finset.disjoint_left.mp hnm.disjoint_primeFactors hn
    simp only [sig_update_mem τ hn, sig_update_notMem τ hm]
    ring
  · simp only [sig_update_notMem τ hn]
    by_cases hm : p ∈ m.primeFactors
    · simp only [sig_update_mem τ hm, map_mul, map_div₀, map_add, map_ofNat]
      ring
    · simp only [sig_update_notMem τ hm]
      ring

/-- L6: `copSum` satisfies the midpoint identity in every coordinate. -/
theorem copSum_mid (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ)
    (τ : ℕ → ℂ) (p : ℕ) (u v : ℂ) :
    copSum X k L A0 ν M N (update τ p ((u + v) / 2)) α β =
      (copSum X k L A0 ν M N (update τ p u) α β + copSum X k L A0 ν M N (update τ p v) α β) / 2 := by
  have key : ∀ a b : Tup X,
      (if Nat.Coprime (aval a) (aval b) then
        sig (update τ p ((u + v) / 2)) (aval a) *
          (starRingEnd ℂ) (sig (update τ p ((u + v) / 2)) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0) =
      ((if Nat.Coprime (aval a) (aval b) then
          sig (update τ p u) (aval a) * (starRingEnd ℂ) (sig (update τ p u) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0) +
        (if Nat.Coprime (aval a) (aval b) then
          sig (update τ p v) (aval a) * (starRingEnd ℂ) (sig (update τ p v) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0)) / 2 := by
    intro a b
    split_ifs with h
    · exact term_mid τ p _ _ h _ u v
    · ring
  have hsum : ∀ f g : Tup X → Tup X → ℂ,
      ∑ a : Tup X, ∑ b : Tup X, (f a b + g a b) / 2 =
        ((∑ a : Tup X, ∑ b : Tup X, f a b) + ∑ a : Tup X, ∑ b : Tup X, g a b) / 2 := by
    intro f g
    simp only [Finset.sum_div, Finset.sum_add_distrib, add_div]
  unfold copSum
  simp only [key]
  rw [hsum]
  ring

/-- L7: induction over a finite set of coordinates, for any `F` with the midpoint identity. -/
theorem mid_induct (F : (ℕ → ℂ) → ℂ)
    (hF : ∀ (τ : ℕ → ℂ) (p : ℕ) (u v : ℂ),
      F (update τ p ((u + v) / 2)) = (F (update τ p u) + F (update τ p v)) / 2)
    (S : Finset ℕ) :
    ∀ τ : ℕ → ℂ, (∀ p ∈ S, ‖τ p‖ ≤ 1) →
      ∃ σ : ℕ → ℂ, (∀ p ∈ S, ‖σ p‖ = 1) ∧ (∀ p, p ∉ S → σ p = τ p) ∧ ‖F τ‖ ≤ ‖F σ‖ := by
  induction S using Finset.induction_on with
  | empty =>
    intro τ _
    exact ⟨τ, fun p hp => absurd hp (Finset.notMem_empty p), fun _ _ => rfl, le_rfl⟩
  | insert p S hpS ih =>
    intro τ hτ
    obtain ⟨u, v, hu, hv, huv⟩ := disc_mid (τ p) (hτ p (Finset.mem_insert_self p S))
    have hmid : F τ = (F (update τ p u) + F (update τ p v)) / 2 := by
      have h := hF τ p u v
      rwa [← huv, update_eq_self] at h
    have step : ∀ w : ℂ, ‖w‖ = 1 → ‖F τ‖ ≤ ‖F (update τ p w)‖ →
        ∃ σ : ℕ → ℂ, (∀ q ∈ insert p S, ‖σ q‖ = 1) ∧ (∀ q, q ∉ insert p S → σ q = τ q) ∧
          ‖F τ‖ ≤ ‖F σ‖ := by
      intro w hw hle
      have hτ' : ∀ q ∈ S, ‖update τ p w q‖ ≤ 1 := by
        intro q hq
        have hqp : q ≠ p := fun e => hpS (e ▸ hq)
        rw [update_of_ne hqp]
        exact hτ q (Finset.mem_insert_of_mem hq)
      obtain ⟨σ, hσ1, hσ2, hσ3⟩ := ih (update τ p w) hτ'
      refine ⟨σ, ?_, ?_, le_trans hle hσ3⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with h | h
        · rw [h, hσ2 p hpS, update_self]
          exact hw
        · exact hσ1 q h
      · intro q hq
        have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
        have hqp : q ≠ p := fun e => hq (e ▸ Finset.mem_insert_self p S)
        rw [hσ2 q hqS, update_of_ne hqp]
    rcases norm_le_of_mid hmid with h | h
    · exact step u hu h
    · exact step v hv h

/-- L8: the finite set of primes dividing some `aval a`. -/
def S0 (X : Data) : Finset ℕ := Finset.univ.biUnion (fun a : Tup X => (aval a).primeFactors)

/-- L8: `sig τ n` reads `τ` only on `n.primeFactors`. -/
theorem sig_congr {τ τ' : ℕ → ℂ} {n : ℕ} (h : ∀ q ∈ n.primeFactors, τ q = τ' q) :
    sig τ n = sig τ' n :=
  Finset.prod_congr rfl h

/-- L8: `copSum` reads `τ` only on `S0 X`. -/
theorem copSum_congr (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ)
    {τ τ' : ℕ → ℂ} (h : ∀ q ∈ S0 X, τ q = τ' q) :
    copSum X k L A0 ν M N τ α β = copSum X k L A0 ν M N τ' α β := by
  have hs : ∀ a : Tup X, sig τ (aval a) = sig τ' (aval a) := fun a =>
    sig_congr (fun q hq => h q (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hq⟩))
  unfold copSum
  simp only [hs]

/-- L9: `EngineHeadPlan.Avg` (the paper line 902). -/
theorem main : EngineHeadPlan.Avg := by
  intro X k L A0 ν M N ξ α β hξ
  obtain ⟨σ0, hσ1, -, hσ3⟩ := mid_induct (fun τ => copSum X k L A0 ν M N τ α β)
    (fun τ p u v => copSum_mid X k L A0 ν M N α β τ p u v) (S0 X) ξ (fun p _ => hξ p)
  refine ⟨fun p => if p ∈ S0 X then σ0 p else 1, ?_, ?_⟩
  · intro p
    dsimp only
    split_ifs with hp
    · exact hσ1 p hp
    · exact norm_one
  · have hc : copSum X k L A0 ν M N σ0 α β =
        copSum X k L A0 ν M N (fun p => if p ∈ S0 X then σ0 p else 1) α β :=
      copSum_congr X k L A0 ν M N α β (fun q hq => by simp only [hq, ↓reduceIte])
    rw [← hc]
    exact hσ3

end AvgP637
end


-- 原模块 HeadWeights632
section
namespace HeadWeights632
open Dirty EngineEnd
open scoped BigOperators
noncomputable section

lemma prime_coord (X : Data) (a : Tup X) (i : Fin X.K) : (a i).val.Prime :=
  (Finset.mem_filter.mp (a i).property).2

lemma vb_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  unfold Vb
  exact Finset.sum_nonneg fun p _ => by positivity

lemma aval_pos (X : Data) (a : Tup X) : 0 < aval a := by
  unfold aval
  exact Finset.prod_pos fun i _ => (prime_coord X a i).pos

/-- The probability weight on a tuple, in the positive-band case. -/
def wt (X : Data) (a : Tup X) : ℝ := ∏ i, (1 : ℝ) / ((a i).val * Vb X i)

lemma wt_nonneg (X : Data) (a : Tup X) : 0 ≤ wt X a := by
  unfold wt
  exact Finset.prod_nonneg fun i _ => one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (vb_nonneg X i))

lemma wt_factor (X : Data) (a : Tup X) :
    wt X a = ((aval a : ℝ) * ∏ i, Vb X i)⁻¹ := by
  simp only [wt, one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    aval, Nat.cast_prod]

lemma wt_identity (X : Data) (hV : ∀ i, 0 < Vb X i) (a b : Tup X) :
    ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ =
      (aval a : ℝ) * (aval b : ℝ) * (wt X a * wt X b) := by
  have ha : (aval a : ℝ) ≠ 0 := by exact_mod_cast (aval_pos X a).ne'
  have hb : (aval b : ℝ) ≠ 0 := by exact_mod_cast (aval_pos X b).ne'
  have hv : (∏ i, Vb X i) ≠ 0 := (Finset.prod_pos fun i _ => hV i).ne'
  rw [wt_factor, wt_factor, Finset.prod_pow]
  field_simp

lemma coord_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K) :
    (∑ q : {p : ℕ // p ∈ P X i}, (1 : ℝ) / ((q : ℕ) * Vb X i)) = 1 := by
  calc
    (∑ q : {p : ℕ // p ∈ P X i}, (1 : ℝ) / ((q : ℕ) * Vb X i)) =
        (∑ q : {p : ℕ // p ∈ P X i}, (1 : ℝ) / (q : ℕ)) / Vb X i := by
      simp only [div_mul_eq_div_div, Finset.sum_div]
    _ = Vb X i / Vb X i := by
      congr 1
      simpa only [Vb] using (Finset.sum_coe_sort (P X i) (fun p => (1 : ℝ) / p))
    _ = 1 := div_self (hV i).ne'

lemma total_mass (X : Data) (hV : ∀ i, 0 < Vb X i) :
    ∑ a : Tup X, wt X a = 1 := by
  simp only [wt]
  rw [← Fintype.prod_sum (fun (i : Fin X.K) (q : {p : ℕ // p ∈ P X i}) =>
    (1 : ℝ) / ((q : ℕ) * Vb X i))]
  simp only [coord_mass X hV, Finset.prod_const_one]

lemma marginal (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K)
    (p : ℕ) (hp : p ∈ P X i) :
    (∑ a : Tup X, if (a i).val = p then wt X a else 0) = (1 : ℝ) / (p * Vb X i) := by
  classical
  let g (j : Fin X.K) (q : {p : ℕ // p ∈ P X j}) : ℝ :=
    if j = i then (if q.val = p then 1 / (q.val * Vb X j) else 0)
    else 1 / (q.val * Vb X j)
  have hg (a : Tup X) :
      (∏ j, g j (a j)) = if (a i).val = p then wt X a else 0 := by
    by_cases ha : (a i).val = p
    · rw [ite_eq_left ha]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, ha]
      · simp [g, hj]
    · rw [ite_eq_right ha]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g, ha]
  calc
    (∑ a : Tup X, if (a i).val = p then wt X a else 0) =
        ∑ a : Tup X, ∏ j, g j (a j) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (hg a).symm
    _ = ∏ j, ∑ q : {p : ℕ // p ∈ P X j}, g j q := (Fintype.prod_sum g).symm
    _ = ∑ q : {p : ℕ // p ∈ P X i}, g i q := by
      apply Finset.prod_eq_single i
      · intro j _ hji
        simpa only [g, ite_eq_right hji] using coord_mass X hV j
      · simp
    _ = (1 : ℝ) / (p * Vb X i) := by
      rw [Fintype.sum_eq_single (⟨p, hp⟩ : {p : ℕ // p ∈ P X i})]
      · simp [g]
      · intro q hq
        have hqp : q.val ≠ p := fun h => hq (Subtype.ext h)
        simp [g, hqp]

lemma shared_prime (X : Data) (a b : Tup X) (hab : ¬ Nat.Coprime (aval a) (aval b)) :
    ∃ i j : Fin X.K, ∃ p ∈ P X i ∩ P X j, (a i).val = p ∧ (b j).val = p := by
  classical
  have hg : Nat.gcd (aval a) (aval b) ≠ 1 := by simpa only [Nat.coprime_iff_gcd_eq_one] using hab
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpa : p ∣ aval a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ aval b := hpg.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp hpa
  obtain ⟨j, _, hj⟩ := (hp.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hpb
  have hai : (a i).val = p := ((prime_coord X a i).eq_one_or_self_of_dvd p hi).resolve_left hp.ne_one |>.symm
  have hbj : (b j).val = p := ((prime_coord X b j).eq_one_or_self_of_dvd p hj).resolve_left hp.ne_one |>.symm
  exact ⟨i, j, p, Finset.mem_inter.mpr ⟨hai ▸ (a i).property, hbj ▸ (b j).property⟩, hai, hbj⟩

end
end HeadWeights632
end


-- 原模块 HeadCollision632
section
namespace HeadCollision632
open Dirty EngineEnd HeadWeights632
open scoped BigOperators
noncomputable section

lemma total_pair_mass (X : Data) (hV : ∀ i, 0 < Vb X i) :
    (∑ ab : Tup X × Tup X, wt X ab.1 * wt X ab.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, total_mass X hV, mul_one]
  exact total_mass X hV

lemma event_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (i j : Fin X.K)
    (p : ℕ) (hp : p ∈ P X i ∩ P X j) :
    (∑ ab : Tup X × Tup X,
      if (ab.1 i).val = p ∧ (ab.2 j).val = p then wt X ab.1 * wt X ab.2 else 0) =
      (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
  classical
  calc
    (∑ ab : Tup X × Tup X,
      if (ab.1 i).val = p ∧ (ab.2 j).val = p then wt X ab.1 * wt X ab.2 else 0) =
        (∑ a : Tup X, if (a i).val = p then wt X a else 0) *
          (∑ b : Tup X, if (b j).val = p then wt X b else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : (a i).val = p <;> by_cases hb : (b j).val = p <;> simp [ha, hb]
    _ = (1 / ((p : ℝ) * Vb X i)) * (1 / ((p : ℝ) * Vb X j)) := by
      rw [marginal X hV i p (Finset.mem_inter.mp hp).1,
        marginal X hV j p (Finset.mem_inter.mp hp).2]
    _ = (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
      simp only [one_div, mul_inv_rev, pow_two]
      ring

lemma bad_mass (X : Data) (hV : ∀ i, 0 < Vb X i) :
    (∑ ab : Tup X × Tup X,
      if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) ≤
      ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
  classical
  let e (i j : Fin X.K) (p : ℕ) (ab : Tup X × Tup X) : ℝ :=
    if (ab.1 i).val = p ∧ (ab.2 j).val = p then wt X ab.1 * wt X ab.2 else 0
  have he (i j : Fin X.K) (p : ℕ) (ab : Tup X × Tup X) : 0 ≤ e i j p ab := by
    dsimp [e]
    split <;> first | exact mul_nonneg (wt_nonneg X _) (wt_nonneg X _) | exact le_rfl
  have hpt (ab : Tup X × Tup X) :
      (if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) ≤
        ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j, e i j p ab := by
    by_cases hab : ¬ Nat.Coprime (aval ab.1) (aval ab.2)
    · rw [ite_eq_left hab]
      obtain ⟨i, j, p, hp, ha, hb⟩ := shared_prime X ab.1 ab.2 hab
      have h1 : e i j p ab ≤ ∑ q ∈ P X i ∩ P X j, e i j q ab :=
        Finset.single_le_sum (fun q _ => he i j q ab) hp
      have h2 : (∑ q ∈ P X i ∩ P X j, e i j q ab) ≤
          ∑ l : Fin X.K, ∑ q ∈ P X i ∩ P X l, e i l q ab :=
        Finset.single_le_sum (f := fun l : Fin X.K =>
          ∑ q ∈ P X i ∩ P X l, e i l q ab)
          (fun l _ => Finset.sum_nonneg fun q _ => he i l q ab) (Finset.mem_univ j)
      have h3 : (∑ l : Fin X.K, ∑ q ∈ P X i ∩ P X l, e i l q ab) ≤
          ∑ k : Fin X.K, ∑ l : Fin X.K, ∑ q ∈ P X k ∩ P X l, e k l q ab :=
        Finset.single_le_sum (f := fun k : Fin X.K =>
          ∑ l : Fin X.K, ∑ q ∈ P X k ∩ P X l, e k l q ab)
          (fun k _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun q _ => he k l q ab) (Finset.mem_univ i)
      have hei : e i j p ab = wt X ab.1 * wt X ab.2 := by simp [e, ha, hb]
      rw [hei] at h1
      exact h1.trans (h2.trans h3)
    · rw [ite_eq_right hab]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun p _ => he i j p ab
  calc
    (∑ ab : Tup X × Tup X,
      if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) ≤
        ∑ ab : Tup X × Tup X, ∑ i : Fin X.K, ∑ j : Fin X.K,
          ∑ p ∈ P X i ∩ P X j, e i j p ab := Finset.sum_le_sum fun ab _ => hpt ab
    _ = ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          ∑ ab : Tup X × Tup X, e i j p ab := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p hp
      exact event_mass X hV i j p hp

end
end HeadCollision632
end


-- 原模块 HeadPairs632
section
namespace HeadPairs632
open Dirty EngineEnd HeadWeights632 HeadCollision632
open scoped BigOperators
noncomputable section

lemma count_to_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (Y : ℝ) (hY : 0 ≤ Y)
    (s : Finset (Tup X × Tup X))
    (hs : ∀ ab ∈ s, (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y) :
    ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ * (s.card : ℝ) ≤
      16 * Y ^ 2 * ∑ ab ∈ s, wt X ab.1 * wt X ab.2 := by
  classical
  calc
    ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ * (s.card : ℝ) =
        ∑ _ab ∈ s, ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ := by simp [mul_comm]
    _ ≤ ∑ ab ∈ s, 16 * Y ^ 2 * (wt X ab.1 * wt X ab.2) := by
      apply Finset.sum_le_sum
      intro ab hab
      rw [wt_identity X hV ab.1 ab.2]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
      have hmul := mul_le_mul (hs ab hab).1 (hs ab hab).2
        (Nat.cast_nonneg (aval ab.2)) (by positivity : (0 : ℝ) ≤ 4 * Y)
      nlinarith
    _ = 16 * Y ^ 2 * ∑ ab ∈ s, wt X ab.1 * wt X ab.2 := by rw [Finset.mul_sum]

theorem main : EngineHeadPlan.PairCount := by
  classical
  intro X Y hY
  have hsum0 : 0 ≤ ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
      (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro p _
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) (vb_nonneg X i)) (vb_nonneg X j))
  by_cases hv0 : ∃ i : Fin X.K, Vb X i = 0
  · obtain ⟨i, hi⟩ := hv0
    have hz : (∏ j : Fin X.K, Vb X j ^ 2 : ℝ) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp only [hz, inv_zero, zero_mul]
    exact ⟨by positivity, mul_nonneg (by positivity) hsum0⟩
  · have hV : ∀ i, 0 < Vb X i := fun i => lt_of_le_of_ne (vb_nonneg X i)
        (Ne.symm (fun hi => hv0 ⟨i, hi⟩))
    constructor
    · let s := Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)
      have hs : ∀ ab ∈ s, (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y :=
        fun ab hab => (Finset.mem_filter.mp hab).2
      have hm : (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤ 1 := by
        calc
          (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤
              ∑ ab : Tup X × Tup X, wt X ab.1 * wt X ab.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ab _ _ => mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
          _ = 1 := total_pair_mass X hV
      exact (count_to_mass X hV Y hY s hs).trans
        (by simpa using mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 16 * Y ^ 2))
    · let s := Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)
      let b := Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2))
      have hs : ∀ ab ∈ s, (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y :=
        fun ab hab => (Finset.mem_filter.mp hab).2.2
      have hsb : s ⊆ b := by
        intro ab hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2.1⟩
      have hm : (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤
          ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
            (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
        calc
          (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤ ∑ ab ∈ b, wt X ab.1 * wt X ab.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsb
              (fun ab _ _ => mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
          _ = (∑ ab : Tup X × Tup X,
              if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) := by
            exact Finset.sum_filter _ _
          _ ≤ _ := bad_mass X hV
      exact (count_to_mass X hV Y hY s hs).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))

end
end HeadPairs632
end


-- 原模块 Prim635
section
/-!
# Prim (the paper line 947) from PrimCore, proof of the frozen `EngineHeadPlan.Prim`

Fresh namespace `Prim635`; the frozen file `HeadPlan602` is imported by name and nothing it defines is
restated. The frozen `EngineHeadPlan.PrimCore` is a hypothesis of the theorem (`pg lean --uses`).

Route. Apply `PrimCore` with `Z = exp(L^(1-κ))`, `L = log x`, and the same `T0`.
Constants, chosen before all varying data: `B = (|T0| + 3)|ν| > 0`, `δ = 1 - κ - θ > 0`,
`C = cθ + |log B| + 1 > 0`, `L0 = C^(1/δ) + 1`, `x0 = exp L0`.
For `x ≥ x0`, `L ≥ L0 ≥ 1`, so `L^δ > C` and `L^θ ≥ 1`; hence
`L^(1-κ) = L^θ L^δ > C L^θ ≥ cθ L^θ + log B`, so `Z > B exp(cθ L^θ) ≥ B Y` (`log Y ≤ cθ L^θ`).
* `0 < Y` from `1 ≤ Y` (the `BHyp` conjunct of `RootHyp`).
* `aval a ≠ aval b`: equal coprime products would be `1`, but `K = K0 ≥ 1` and every band element is
 prime.
* `ψ1 = ψ` vanishes beyond `T0`; `β` is `Z`-sifted by hypothesis.
* `T0 |ν| Y ≤ B Y < Z`.
* `η = 0` off `[1,4]`, so `η(a/Y) η(b/Y) ≠ 0` gives `Y ≤ a, b ≤ 4Y`, `|ν(a-b)| ≤ 3|ν|Y ≤ B Y < Z`.
-/

namespace Prim635

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- The scalar comparison: for `L ≥ C^(δ⁻¹) + 1`, `L^(θ+δ) > cθ L^θ + log B`. -/
theorem scalar_bound (θ δ cθ B L : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hcθ : 0 < cθ)
    (hL : (cθ + |Real.log B| + 1) ^ δ⁻¹ + 1 ≤ L) :
    cθ * L ^ θ + Real.log B < L ^ (θ + δ) := by
  set C : ℝ := cθ + |Real.log B| + 1 with hC
  have hC0 : 0 < C := by
    have := abs_nonneg (Real.log B)
    linarith
  have hR0 : 0 ≤ C ^ δ⁻¹ := Real.rpow_nonneg hC0.le _
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLδ : C < L ^ δ := by
    have h1 : (C ^ δ⁻¹) ^ δ < L ^ δ := Real.rpow_lt_rpow hR0 (by linarith) hδ
    rwa [Real.rpow_inv_rpow hC0.le hδ.ne'] at h1
  have hLθ : 1 ≤ L ^ θ := Real.one_le_rpow hL1 hθ.le
  rw [Real.rpow_add hL0]
  have h2 : L ^ θ * C < L ^ θ * L ^ δ := mul_lt_mul_of_pos_left hLδ (by linarith)
  have h3 : |Real.log B| + 1 ≤ (|Real.log B| + 1) * L ^ θ := by
    have h4 : 0 ≤ |Real.log B| + 1 := by
      have := abs_nonneg (Real.log B)
      linarith
    nlinarith
  have h5 : Real.log B ≤ |Real.log B| := le_abs_self _
  have h6 : L ^ θ * C = cθ * L ^ θ + (|Real.log B| + 1) * L ^ θ := by
    rw [hC]
    ring
  linarith

/-- From the scalar comparison: `B Y < exp(L^(θ+δ))` when `log Y ≤ cθ L^θ`, `0 < Y`, `0 < B`. -/
theorem exp_bound (θ δ cθ B L Y : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hcθ : 0 < cθ) (hB : 0 < B)
    (hY : 0 < Y) (hlogY : Real.log Y ≤ cθ * L ^ θ)
    (hL : (cθ + |Real.log B| + 1) ^ δ⁻¹ + 1 ≤ L) :
    B * Y < Real.exp (L ^ (θ + δ)) := by
  have h1 := scalar_bound θ δ cθ B L hθ hδ hcθ hL
  have h2 : Real.exp (cθ * L ^ θ + Real.log B) < Real.exp (L ^ (θ + δ)) := Real.exp_lt_exp.mpr h1
  rw [Real.exp_add, Real.exp_log hB] at h2
  have h3 : Y ≤ Real.exp (cθ * L ^ θ) := by
    rw [← Real.exp_log hY]
    exact Real.exp_le_exp.mpr hlogY
  have h4 : B * Y ≤ B * Real.exp (cθ * L ^ θ) := mul_le_mul_of_nonneg_left h3 hB.le
  have h5 : B * Real.exp (cθ * L ^ θ) = Real.exp (cθ * L ^ θ) * B := by ring
  linarith

/-- A product of one prime from each of at least one band is not `1`. -/
theorem aval_ne_one (X : Data) (hK : 0 < X.K) (a : Tup X) : aval a ≠ 1 := by
  intro h1
  let i0 : Fin X.K := ⟨0, hK⟩
  have hmem : (a i0).1 ∈ P X i0 := (a i0).2
  have hp : (a i0).1.Prime := (Finset.mem_filter.mp hmem).2
  have hd : (a i0).1 ∣ aval a := Finset.dvd_prod_of_mem (fun i => (a i).1) (Finset.mem_univ i0)
  rw [h1] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

/-- `η` vanishes off `[1,4]`, so `η(n/Y) ≠ 0` gives `Y ≤ n ≤ 4Y`. -/
theorem supp_bounds (η : ℝ → ℝ) (Y n : ℝ) (hY : 0 < Y)
    (hη : ∀ x, (x < 1 ∨ 4 < x) → η x = 0) (hn : η (n / Y) ≠ 0) :
    Y ≤ n ∧ n ≤ 4 * Y := by
  have h1 : 1 ≤ n / Y := by
    by_contra h
    exact hn (hη _ (Or.inl (not_le.mp h)))
  have h2 : n / Y ≤ 4 := by
    by_contra h
    exact hn (hη _ (Or.inr (not_le.mp h)))
  rw [le_div_iff₀ hY, one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1, h2⟩

/-- The frozen `EngineHeadPlan.Prim`, from the frozen `EngineHeadPlan.PrimCore`. -/
theorem main (hcore : EngineHeadPlan.PrimCore) : EngineHeadPlan.Prim := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ _hsm _hcs _hψm hψT _hψ4 hν _hc hκ hθ hθκ
    _hE0 _hA0 _hKE _hCf _hcY hcθ _hv0
  have hνpos : 0 < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
  set B : ℝ := (|T0| + 3) * |(ν : ℝ)| with hBdef
  have hB : 0 < B := by
    have := abs_nonneg T0
    have h3 : 0 < |T0| + 3 := by linarith
    exact mul_pos h3 hνpos
  set δ : ℝ := 1 - κ - θ with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  refine ⟨Real.exp ((cθ + |Real.log B| + 1) ^ δ⁻¹ + 1), ?_⟩
  intro x hx X hX k M N Sa Sb α β hR _hJ _hV _hM _hN _hMN _hα _hSa hβ _hSb a b hab
  obtain ⟨hBH, _hw, hlogY, _hcmp, _hηm, hηs, hψeq⟩ := hR
  have hY1 : 1 ≤ k.Y := hBH.2.2.2.2.1
  have hY : 0 < k.Y := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (cθ + |Real.log B| + 1) ^ δ⁻¹ + 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hexp : 1 - κ = θ + δ := by
    rw [hδdef]
    ring
  have hkey : B * k.Y < Real.exp (Real.log x ^ (1 - κ)) := by
    rw [hexp]
    exact exp_bound θ δ cθ B (Real.log x) k.Y hθ hδ hcθ hB hY hlogY hL
  have hBY : |(ν : ℝ)| * (|T0| * k.Y) + |(ν : ℝ)| * (3 * k.Y) = B * k.Y := by
    rw [hBdef]
    ring
  have hTY : 0 ≤ |(ν : ℝ)| * (|T0| * k.Y) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hY.le)
  have h3Y : 0 ≤ |(ν : ℝ)| * (3 * k.Y) := mul_nonneg (abs_nonneg _) (by linarith)
  apply hcore k (Real.log x) A0 ν α β M N T0 (Real.exp (Real.log x ^ (1 - κ))) (aval a) (aval b)
    hν hY
  · -- `aval a ≠ aval b`
    intro hEq
    rw [hEq, Nat.coprime_self] at hab
    exact aval_ne_one X (by omega) b hab
  · -- `ψ1` vanishes beyond `T0`
    intro u hu
    rw [hψeq]
    exact hψT u hu
  · -- `β` is `Z`-sifted
    intro s hs p hp hpZ
    exact (hβ s hs).2.2 p hp hpZ
  · -- `T0 |ν| Y < Z`
    have h1 : T0 * |(ν : ℝ)| * k.Y ≤ |(ν : ℝ)| * (|T0| * k.Y) := by
      have h2 : T0 ≤ |T0| := le_abs_self T0
      have h3 : 0 ≤ |(ν : ℝ)| * k.Y := mul_nonneg (abs_nonneg _) hY.le
      nlinarith
    linarith
  · -- `|ν(a-b)| < Z` on the support of `η(a/Y) η(b/Y)`
    intro hE
    have ha := supp_bounds k.η k.Y (aval a : ℝ) hY hηs (left_ne_zero_of_mul hE)
    have hb := supp_bounds k.η k.Y (aval b : ℝ) hY hηs (right_ne_zero_of_mul hE)
    have hd : |(aval a : ℝ) - (aval b : ℝ)| ≤ 3 * k.Y := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have h1 : |(ν : ℝ) * ((aval a : ℝ) - (aval b : ℝ))| ≤ |(ν : ℝ)| * (3 * k.Y) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    linarith

end Prim635
end


-- 原模块 Pair641Defs
section
/-! Local notation for the proof of the frozen PairBound. -/

set_option linter.unusedVariables false

namespace PairBound641

open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

abbrev PairPos := (ℕ × ℕ) × (ℕ × ℕ)
noncomputable def tau (n : ℕ) : ℝ := (Nat.divisors n).card
noncomputable def A (M : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2*M⌋₊
noncomputable def Pbox (M N : ℝ) : Finset (ℕ × ℕ) := (A M).product (A N)
noncomputable def Bbox (M N : ℝ) : Finset PairPos :=
  (Pbox M N).product (Pbox M N)
def prod1 (q : PairPos) : ℕ := q.1.1*q.1.2
def prod2 (q : PairPos) : ℕ := q.2.1*q.2.2
noncomputable def wt (α β : ℤ → ℂ) (q : PairPos) : ℝ :=
  ‖α (q.1.1:ℤ)‖ * ‖α (q.2.1:ℤ)‖ *
    ‖β (q.1.2:ℤ)‖ * ‖β (q.2.2:ℤ)‖
def detval (a b : ℕ) (q : PairPos) : ℤ :=
  (b:ℤ)*(prod1 q:ℤ) - (a:ℤ)*(prod2 q:ℤ)
def Raw (ν : ℤ) (a b : ℕ) (q : PairPos) : Prop :=
  rawQ ν a b (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ)
def Det (ν : ℤ) (a b : ℕ) (q : PairPos) : Prop :=
  Nat.Coprime a b ∧ detval a b q = ν*((a:ℤ)-b)
noncomputable def RF (M N : ℝ) (ν : ℤ) (l h : ℕ) : Finset (ℕ × ℕ) :=
  (Pbox M N).filter (fun p => ((p.1*p.2:ℕ):ℤ) = (l:ℤ)*(h:ℤ)-ν)
noncomputable def CF (M N : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Pbox M N).filter (fun p => p.1*p.2 = n)
noncomputable def E (D a b : ℕ) (W : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 D).product (Finset.Icc 1 D)).filter
    (fun uv => |(b:ℝ)*(uv.1:ℝ)-(a:ℝ)*(uv.2:ℝ)| ≤ W)


end PairBound641
end


-- 原模块 Pair641Basic
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma int_nat_Icc (T : ℝ) (hT : 0 ≤ T) :
    Finset.Icc (1 : ℤ) ⌊T⌋ = (Finset.Icc (1 : ℕ) ⌊T⌋₊).map
      ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩ := by
  ext z
  simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
  rw [← Int.natCast_floor_eq_floor hT]
  constructor
  · intro h
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    omega
  · rintro ⟨n, hn, rfl⟩
    exact_mod_cast hn

lemma box_cast_sum (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
  (∑ m ∈ Finset.Icc (1:ℤ) ⌊2*M⌋,
    ∑ kk ∈ Finset.Icc (1:ℤ) ⌊2*N⌋,
    ∑ r ∈ Finset.Icc (1:ℤ) ⌊2*M⌋,
    ∑ s ∈ Finset.Icc (1:ℤ) ⌊2*N⌋, F m kk r s) =
  ∑ q ∈ Bbox M N, F (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ) := by
  rw [int_nat_Icc (2*M) (by positivity), int_nat_Icc (2*N) (by positivity)]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Bbox, Pbox, A,
    Finset.product_eq_sprod]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]

lemma wt_nonneg (α β : ℤ → ℂ) (q : PairPos) : 0 ≤ wt α β q := by
  unfold wt
  positivity

lemma wt_le (Sa Sb : ℝ) (α β : ℤ → ℂ)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb) (q : PairPos) :
    wt α β q ≤ (Sa*Sb)^2 := by
  have ha : 0 ≤ Sa := (norm_nonneg _).trans (hα 0)
  have hb : 0 ≤ Sb := (norm_nonneg _).trans (hβ 0)
  calc
    _ ≤ Sa * Sa * Sb * Sb := by
      exact mul_le_mul (mul_le_mul (mul_le_mul (hα _) (hα _) (norm_nonneg _) ha)
        (hβ _) (norm_nonneg _) (by positivity)) (hβ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma nu_one (ν : ℤ) (hν : ν ≠ 0) : 1 ≤ |(ν : ℝ)| := by
  have h : 1 ≤ ν.natAbs := Int.natAbs_pos.mpr hν
  have hh : (1 : ℤ) ≤ |ν| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  exact_mod_cast hh

lemma pair_products (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (p : ℕ × ℕ) (hp : p ∈ Pbox M N) :
    1 ≤ p.1 * p.2 ∧ (p.1 * p.2 : ℕ) ≤ ⌊4*(M*N)⌋₊ ∧
    ((p.1*p.2 : ℕ) : ℝ) ≤ 4*(M*N) := by
  rcases Finset.mem_product.mp hp with ⟨hm,hk⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm0,hm1⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk0,hk1⟩
  have hm2 : (p.1 : ℝ) ≤ 2*M := (Nat.le_floor_iff (by positivity)).mp hm1
  have hk2 : (p.2 : ℝ) ≤ 2*N := (Nat.le_floor_iff (by positivity)).mp hk1
  have hb : ((p.1*p.2 : ℕ) : ℝ) ≤ 4*(M*N) := by
    push_cast
    nlinarith [mul_le_mul hm2 hk2 (Nat.cast_nonneg p.2) (by positivity : 0 ≤ 2*M)]
  exact ⟨Nat.mul_pos hm0 hk0, (Nat.le_floor_iff (by positivity)).mpr hb, hb⟩

lemma CF_le_tau (M N : ℝ) (n : ℕ) : ((CF M N n).card:ℝ) ≤ tau n := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
    rcases Finset.mem_product.mp hp with ⟨hm,hk⟩
    have hm0 := (Finset.mem_Icc.mp hm).1
    have hk0 := (Finset.mem_Icc.mp hk).1
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, by nlinarith⟩
  · intro p hp q hq heq
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    have hp0 := (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1).1
    apply Prod.ext heq
    apply Nat.eq_of_mul_eq_mul_left hp0
    simpa only [heq] using ep.trans eq.symm

lemma RF_le_tau (M N : ℝ) (ν : ℤ) (l h : ℕ) :
    ((RF M N ν l h).card:ℝ) ≤ tau (((l:ℤ)*(h:ℤ)-ν).toNat) := by
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (CF_le_tau M N _)
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
  apply Finset.mem_filter.mpr ⟨hp, ?_⟩
  rw [← he, Int.toNat_natCast]

lemma weighted_indicator_le {ι : Type*} (s : Finset ι) (P : ι → Prop)
    (w : ι → ℝ) (C : ℝ) (hw : ∀ q ∈ s, w q ≤ C) :
    (∑ q ∈ s, w q * (if P q then 1 else 0)) ≤ C * (s.filter P).card := by
  calc
    _ = ∑ q ∈ s.filter P, w q := by simp [Finset.sum_filter]
    _ ≤ ∑ _q ∈ s.filter P, C := Finset.sum_le_sum fun q hq => hw q (Finset.mem_filter.mp hq).1
    _ = _ := by simp [mul_comm]

end PairBound641
end


-- 原模块 Pair641Scalar
section
namespace PairBound641
open Classical

lemma log21_lt_four : Real.log (21:ℝ) < 4 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 4
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma log_cube_scale (X U : ℝ) (hX : 1 < X)
    (hU : 1 ≤ U) (hUX : U ≤ 21*X) :
    0 ≤ 1+Real.log U ∧ (1+Real.log U)^3 ≤ (5+Real.log X)^3 := by
  have hp : 0 ≤ 1+Real.log U := by linarith [Real.log_nonneg hU]
  refine ⟨hp, pow_le_pow_left₀ hp ?_ 3⟩
  have hl := Real.log_le_log (by linarith : 0 < U) hUX
  rw [Real.log_mul (by norm_num : (21:ℝ) ≠ 0) (by linarith : X ≠ 0)] at hl
  linarith [log21_lt_four]

lemma power_scale (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hYX : Y^4 ≤ X) :
    (21*X)^(3/4:ℝ) ≤ 10*(X/Y) := by
  have hyroot : Y ≤ X^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ Y^4) hYX (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul hY.le 4 (1/4:ℝ)] at h
    norm_num at h
    exact h
  have hprod : X^(3/4:ℝ) * Y ≤ X := by
    calc
      _ ≤ X^(3/4:ℝ) * X^(1/4:ℝ) := mul_le_mul_of_nonneg_left hyroot (Real.rpow_nonneg hX.le _)
      _ = X := by rw [← Real.rpow_add hX]; norm_num
  have hsmall : X^(3/4:ℝ) ≤ X/Y := (le_div_iff₀ hY).mpr hprod
  have hconst : (21:ℝ)^(3/4:ℝ) ≤ 10 := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 21^3)
      (by norm_num : (21:ℝ)^3 ≤ 10^4) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 21) 3 (1/4:ℝ),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10) 4 (1/4:ℝ)] at h
    norm_num at h ⊢
    exact h
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 21) hX.le]
  exact mul_le_mul hconst hsmall (Real.rpow_nonneg hX.le _) (by norm_num)

lemma shifted_square_bound (hTau1 : EngineHeadPlan.Tau1)
    (X Y : ℝ) (ν : ℤ) (l : ℕ)
    (hX : 1 < X) (hY : 1 ≤ Y) (hYX : Y^4 ≤ X)
    (hνX : |(ν:ℝ)| < X) (hl : 1 ≤ l) (hlY : (l:ℝ) ≤ 4*Y)
    (hgcd : Int.gcd (l:ℤ) ν = 1) :
    (∑ h ∈ Finset.Icc 1 ⌊5*X/Y⌋₊, tau (((l:ℤ)*(h:ℤ)-ν).toNat)^2) ≤
      60*(X/Y)*(5+Real.log X)^3 := by
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  have hYX' : Y ≤ X := by
    have h1 : Y ≤ Y^4 := by nlinarith [sq_nonneg (Y^2-1), sq_nonneg (Y-1)]
    exact h1.trans hYX
  have hXY : 1 ≤ X/Y := (le_div_iff₀ hY0).mpr (by simpa using hYX')
  let H : ℕ := ⌊5*X/Y⌋₊
  have hH : (H:ℝ) ≤ 5*X/Y := Nat.floor_le (by positivity)
  rw [mul_div_assoc] at hH
  have hH1 : 1 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by
    have : 1 ≤ 5*X/Y := by rw [mul_div_assoc]; nlinarith
    simpa using this)
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hH1r : (1:ℝ) ≤ H := by exact_mod_cast hH1
  have hU1 : 1 ≤ (l:ℝ)*(H:ℝ)+|(ν:ℝ)| := by
    nlinarith [abs_nonneg (ν:ℝ)]
  have hU : (l:ℝ)*(H:ℝ)+|(ν:ℝ)| ≤ 21*X := by
    have hm := mul_le_mul hlY hH (Nat.cast_nonneg H) (by positivity : 0 ≤ 4*Y)
    have he : 4*Y*(5*(X/Y)) = 20*X := by field_simp; ring
    rw [he] at hm
    linarith
  have hp := (Real.rpow_le_rpow (by positivity) hU (by norm_num : (0:ℝ) ≤ 3/4)).trans
    (power_scale X Y hX0 hY0 hYX)
  have hlog := log_cube_scale X _ hX hU1 hU
  have hc := hlog.2
  have hc0 : 0 ≤ (1+Real.log ((l:ℝ)*(H:ℝ)+|(ν:ℝ)|))^3 := pow_nonneg hlog.1 3
  have hsum := hTau1 l H ν hl hgcd
  change (∑ h ∈ Finset.Icc 1 H, tau (((l:ℤ)*(h:ℤ)-ν).toNat)^2) ≤ _ at hsum
  apply hsum.trans
  calc
    _ ≤ (60*(X/Y)) * (5+Real.log X)^3 := by
      apply mul_le_mul _ hc hc0
        (by positivity)
      nlinarith
    _ = _ := rfl

lemma unshifted_square_bound (hTau2 : Tau2Stmt.Tau2) (X : ℝ) (hX : 1 < X) :
    (∑ j ∈ Finset.Icc 1 ⌊4*X⌋₊, (tau j)^2) ≤ 4*X*(5+Real.log X)^3 := by
  have h := hTau2 (4*X) (by linarith)
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    (log_cube_scale X (4*X) hX (by linarith) (by linarith)).2 (by linarith)

end PairBound641
end


-- 原模块 Pair641Raw
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma raw_quotient (M N Y : ℝ) (ν : ℤ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y)
    (ha : Y ≤ (a:ℝ)) (hνX : |(ν:ℝ)| < M*N)
    (q : PairPos) (hq : q ∈ Bbox M N) (hr : Raw ν a b q) :
    ∃ h : ℕ, h ∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊ ∧
      q.1 ∈ RF M N ν a h ∧ q.2 ∈ RF M N ν b h := by
  rcases Finset.mem_product.mp hq with ⟨hqp,hqr⟩
  obtain ⟨j,hj,he1,he2⟩ := hr
  let h := j.toNat
  have hjc : (h:ℤ) = j := Int.toNat_of_nonneg hj.le
  have h1 : 1 ≤ h := by omega
  have he1r : (a:ℝ)*(h:ℝ) = ((q.1.1*q.1.2:ℕ):ℝ)+(ν:ℝ) := by
    have hh : (a:ℤ)*(h:ℤ) = ((q.1.1*q.1.2:ℕ):ℤ)+ν := by
      simpa only [hjc, Nat.cast_mul] using he1.symm
    exact_mod_cast hh
  have hup := (pair_products M N hM hN q.1 hqp).2.2
  have hbound : (h:ℝ) ≤ 5*(M*N)/Y := by
    apply (le_div_iff₀ hY).mpr
    have haH := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg h)
    have hv := le_abs_self (ν:ℝ)
    nlinarith
  refine ⟨h, Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff (by positivity)).mpr hbound⟩, ?_, ?_⟩
  · apply Finset.mem_filter.mpr ⟨hqp, ?_⟩
    simp only [hjc, Nat.cast_mul]
    linear_combination he1
  · apply Finset.mem_filter.mpr ⟨hqr, ?_⟩
    simp only [hjc, Nat.cast_mul]
    linear_combination he2

lemma raw_card_le_divisor_squares (M N Y : ℝ) (ν : ℤ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y)
    (ha : Y ≤ (a:ℝ)) (hνX : |(ν:ℝ)| < M*N) :
    (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      ((∑ h ∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊, tau (((a:ℤ)*(h:ℤ)-ν).toNat)^2) +
       (∑ h ∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊, tau (((b:ℤ)*(h:ℤ)-ν).toNat)^2)) / 2 := by
  let I := Finset.Icc 1 ⌊5*(M*N)/Y⌋₊
  have hs : (Bbox M N).filter (Raw ν a b) ⊆ I.biUnion
      (fun h => (RF M N ν a h).product (RF M N ν b h)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq,hr⟩
    obtain ⟨h,hi,ha,hb⟩ := raw_quotient M N Y ν a b hM hN hY ha hνX q hq hr
    exact Finset.mem_biUnion.mpr ⟨h,hi,Finset.mem_product.mpr ⟨ha,hb⟩⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hreal : (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      ∑ h ∈ I, ((RF M N ν a h).card:ℝ)*((RF M N ν b h).card:ℝ) := by
    simp only [Finset.product_eq_sprod, Finset.card_product] at hh
    exact_mod_cast hh
  apply hreal.trans
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  have hh := mul_le_mul (RF_le_tau M N ν a h) (RF_le_tau M N ν b h)
    (Nat.cast_nonneg _) (by unfold tau; positivity)
  nlinarith [sq_nonneg (tau (((a:ℤ)*(h:ℤ)-ν).toNat)-tau (((b:ℤ)*(h:ℤ)-ν).toNat))]

lemma raw_card_bound (hTau1 : EngineHeadPlan.Tau1)
    (M N Y : ℝ) (ν : ℤ) (a b : ℕ)
    (hν : ν ≠ 0) (hM : 0 < M) (hN : 0 < N)
    (hνX : |(ν:ℝ)| < M*N) (hY : 1 ≤ Y) (hYX : Y^4 ≤ M*N)
    (ha0 : Y ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ 4*Y)
    (hb0 : Y ≤ (b:ℝ)) (hb1 : (b:ℝ) ≤ 4*Y)
    (hga : Int.gcd (a:ℤ) ν = 1) (hgb : Int.gcd (b:ℤ) ν = 1) :
    (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      60*((M*N)/Y)*(5+Real.log (M*N))^3 := by
  have hX : 1 < M*N := lt_of_le_of_lt (nu_one ν hν) hνX
  have ha : 1 ≤ a := by exact_mod_cast (hY.trans ha0)
  have hb : 1 ≤ b := by exact_mod_cast (hY.trans hb0)
  have h1 := shifted_square_bound hTau1 (M*N) Y ν a hX hY hYX hνX ha ha1 hga
  have h2 := shifted_square_bound hTau1 (M*N) Y ν b hX hY hYX hνX hb hb1 hgb
  have h3 := raw_card_le_divisor_squares M N Y ν a b hM hN (by linarith) ha0 hνX
  linarith

lemma weighted_raw_bound (hTau1 : EngineHeadPlan.Tau1)
    (M N Y Sa Sb : ℝ) (ν : ℤ) (a b : ℕ) (α β : ℤ → ℂ)
    (hν : ν ≠ 0) (hM : 0 < M) (hN : 0 < N)
    (hνX : |(ν:ℝ)| < M*N) (hY : 1 ≤ Y) (hYX : Y^4 ≤ M*N)
    (ha0 : Y ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ 4*Y)
    (hb0 : Y ≤ (b:ℝ)) (hb1 : (b:ℝ) ≤ 4*Y)
    (hga : Int.gcd (a:ℤ) ν = 1) (hgb : Int.gcd (b:ℤ) ν = 1)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb) :
    (∑ q ∈ Bbox M N, wt α β q * (if Raw ν a b q then 1 else 0)) ≤
      60*(Sa*Sb)^2*((M*N)/Y)*(5+Real.log (M*N))^3 := by
  apply (weighted_indicator_le _ _ _ ((Sa*Sb)^2) (fun q _ => wt_le Sa Sb α β hα hβ q)).trans
  have h := mul_le_mul_of_nonneg_left
    (raw_card_bound hTau1 M N Y ν a b hν hM hN hνX hY hYX ha0 ha1 hb0 hb1 hga hgb)
    (sq_nonneg (Sa*Sb))
  convert h using 1 <;> ring

end PairBound641
end


-- 原模块 Pair641Det
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma raw_cross (ν : ℤ) (a b : ℕ) (m kk r s : ℤ)
    (h : rawQ ν a b m kk r s) :
    (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b) := by
  obtain ⟨h, _hp, hm, hr⟩ := h
  have hc : (b : ℤ) * (m * kk + ν) = (a : ℤ) * (r * s + ν) := by
    rw [hm, hr]
    ring
  linear_combination hc

lemma raw_iff_cross (ν : ℤ) (a b : ℕ) (m kk r s : ℤ)
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : 0 < m * kk + ν) :
    rawQ ν a b m kk r s ↔
      (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b) := by
  constructor
  · exact raw_cross ν a b m kk r s
  · intro hx
    have hc : (b : ℤ) * (m * kk + ν) = (a : ℤ) * (r * s + ν) := by
      linear_combination hx
    have hd : (a : ℤ) ∣ (b : ℤ) * (m * kk + ν) := ⟨r * s + ν, hc⟩
    have hg : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
      simpa only [Int.gcd_natCast_natCast] using hab
    obtain ⟨h, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have haZ : 0 < (a : ℤ) := by exact_mod_cast ha
    have hh : 0 < h := by
      by_contra hn
      have hn' : h ≤ 0 := le_of_not_gt hn
      have hnp := mul_nonpos_of_nonneg_of_nonpos haZ.le hn'
      omega
    refine ⟨h, hh, hm, ?_⟩
    apply mul_left_cancel₀ (ne_of_gt haZ)
    calc
      (a : ℤ) * (r * s + ν) = (b : ℤ) * (m * kk + ν) := hc.symm
      _ = (a : ℤ) * ((b : ℤ) * h) := by rw [hm]; ring

lemma supported_positive (ν : ℤ) (M N : ℝ) (m kk : ℤ)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hm : M ≤ (m : ℝ)) (hk : N ≤ (kk : ℝ)) :
    0 < m * kk + ν := by
  have hprod : M * N ≤ (m : ℝ) * (kk : ℝ) :=
    mul_le_mul hm hk hN.le (hM.le.trans hm)
  have habs : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
  have hreal : (0 : ℝ) < (m : ℝ) * (kk : ℝ) + (ν : ℝ) := by linarith
  exact_mod_cast hreal


lemma weighted_det_le_raw (M N Y : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 1 ≤ Y)
    (ha : Y ≤ (a:ℝ)) (hνX : |(ν:ℝ)| < M*N)
    (hsα : ∀ m, α m ≠ 0 → M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (hsβ : ∀ s, β s ≠ 0 → N ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*N) (q : PairPos) :
    wt α β q * (if Det ν a b q then 1 else 0) ≤
      wt α β q * (if Raw ν a b q then 1 else 0) := by
  by_cases hw : wt α β q = 0
  · simp [hw]
  by_cases hd : Det ν a b q
  · have ham : α (q.1.1:ℤ) ≠ 0 := by intro h; simp [wt,h] at hw
    have hbk : β (q.1.2:ℤ) ≠ 0 := by intro h; simp [wt,h] at hw
    have hp := supported_positive ν M N (q.1.1:ℤ) (q.1.2:ℤ)
      hM hN hνX (hsα _ ham).1 (hsβ _ hbk).1
    have ha0 : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by linarith : (0:ℝ) < Y) ha)
    have hr : Raw ν a b q := by
      apply (raw_iff_cross ν a b _ _ _ _ ha0 hd.1 hp).mpr
      simpa only [detval,prod1,prod2,Nat.cast_mul,mul_assoc] using hd.2
    simp [hd,hr]
  · simp only [hd, ite_false, mul_zero]
    exact mul_nonneg (wt_nonneg α β q) (by split <;> norm_num)

lemma two_raw_bound (hTau1 : EngineHeadPlan.Tau1)
    (M N Y Sa Sb : ℝ) (ν : ℤ) (a b : ℕ) (α β : ℤ → ℂ)
    (hν : ν ≠ 0) (hM : 0 < M) (hN : 0 < N)
    (hνX : |(ν:ℝ)| < M*N) (hY : 1 ≤ Y) (hYX : Y^4 ≤ M*N)
    (ha0 : Y ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ 4*Y)
    (hb0 : Y ≤ (b:ℝ)) (hb1 : (b:ℝ) ≤ 4*Y)
    (hga : Int.gcd (a:ℤ) ν = 1) (hgb : Int.gcd (b:ℤ) ν = 1)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb)
    (hsα : ∀ m, α m ≠ 0 → M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (hsβ : ∀ s, β s ≠ 0 → N ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*N) :
    (∑ q ∈ Bbox M N, wt α β q *
      ((if Raw ν a b q then 1 else 0) + (if Det ν a b q then 1 else 0))) ≤
      120*(Sa*Sb)^2*((M*N)/Y)*(5+Real.log (M*N))^3 := by
  have hr := weighted_raw_bound hTau1 M N Y Sa Sb ν a b α β hν hM hN hνX hY hYX
    ha0 ha1 hb0 hb1 hga hgb hα hβ
  have hd : (∑ q ∈ Bbox M N, wt α β q * (if Det ν a b q then 1 else 0)) ≤
      ∑ q ∈ Bbox M N, wt α β q * (if Raw ν a b q then 1 else 0) := by
    apply Finset.sum_le_sum
    intro q _
    exact weighted_det_le_raw M N Y ν α β a b hM hN hY ha0 hνX hsα hsβ q
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end PairBound641
end
