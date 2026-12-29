module

public import Predecessors.HughesApplication

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Scott D. Hughes 等。Apache-2.0 许可全文见 LICENSE。
本地修改为按依赖次序合并原模块，在 Lean 4.36.0 下只保留余因子定理第二部分
所需的命题与证明，并将其接到 QED-M147 的 Lean 归约。
-/

-- 原模块 ThmCofPlan

namespace ThmCofPlan

open Dirty EngineEnd Finset

/-- The regrouping for one multiplier `d = av a ≥ 1`, `fa = 1`, `x ≥ |ν| + 1`. -/
def RegroupOne : Prop :=
  ∀ (d : ℕ) (G γ : ℕ → ℂ) (ν : ℤ) (x : ℝ), 1 ≤ d → |(ν : ℝ)| + 1 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (if d ∣ (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat then
          G n * γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d) else 0) =
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        (if x < ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧ ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
          γ h * G ((((d * h : ℕ) : ℤ) - ν).toNat) else 0)

/-- The goal's step (1), `fa = 1`, in the form used: the sum over `n` of `G(n) 𝔉(n + ν)` is the sum over the
cofactor `1 ≤ h ≤ ⌊2x⌋ + |ν|` of `γ(h) S_h`, for `x ≥ |ν| + 1`, every `X`, `ξ`, `G`, `γ`. -/
def Regroup : Prop :=
  ∀ (X : Data) (ξ G γ : ℕ → ℂ) (ν : ℤ) (x : ℝ), |(ν : ℝ)| + 1 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, G n * TypeI.Fb X ξ γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat) =
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), γ h * ThmCof.Sh X ξ G ν x h

open Classical in
/-- Step (2): `γ(h) = conj(S_h)/|S_h|`, `0` when `S_h = 0`, has values in the unit disc and `γ(h) S_h = |S_h|`. -/
def UnitGamma : Prop :=
  ∀ (X : Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ),
    ‖(if ThmCof.Sh X ξ G ν x h = 0 then 0 else
        (starRingEnd ℂ) (ThmCof.Sh X ξ G ν x h) / ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ))‖ ≤ 1 ∧
    (if ThmCof.Sh X ξ G ν x h = 0 then 0 else
        (starRingEnd ℂ) (ThmCof.Sh X ξ G ν x h) / ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ)) *
      ThmCof.Sh X ξ G ν x h = ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ)

/-- Step (3): a start `w1 ≥ 0`, `w1 ≥ C_♭ log L` gives the four band hypotheses of `Cof.CofBody` and
`Cof2.Cof2Body`, in their frozen text. -/
def StartToBands : Prop :=
  ∀ (X : Data) (c θ x w1 Cflat : ℝ), 1 ≤ 8 * c → 0 ≤ w1 → Cflat * Real.log (Real.log x) ≤ w1 →
    ThmCof.StartBands X c θ x w1 →
      (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
      (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
      (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
      (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

end ThmCofPlan

-- 原模块 CofBands1162

namespace CofBands1162

open Dirty EngineEnd Finset

theorem startToBands : ThmCofPlan.StartToBands := by
  intro X c θ x w1 Cflat h8c hw1 hCw hSB
  obtain ⟨hB1, ⟨t, ht, htw⟩, hB4⟩ := hSB
  refine ⟨hB1, ?_, ?_, hB4⟩
  · intro i j hij
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have htij : t i + 1 ≤ t j := ht hlt
    rw [htw i, htw j]
    calc 8 * c * (w1 * (8 * c) ^ t i) = w1 * (8 * c) ^ (t i + 1) := by ring
      _ ≤ w1 * (8 * c) ^ t j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h8c htij) hw1
  · intro i
    rw [htw i]
    calc Cflat * Real.log (Real.log x) ≤ w1 := hCw
      _ = w1 * 1 := (mul_one w1).symm
      _ ≤ w1 * (8 * c) ^ t i := mul_le_mul_of_nonneg_left (one_le_pow₀ h8c) hw1

end CofBands1162

-- 原模块 Fab61RegroupOne

/-!
Proof of the frozen `ThmCofPlan.RegroupOne` (node n42), fresh namespace.
The substitution `n = d h - ν` is a bijection between the `n` of `(⌊x⌋, ⌊2x⌋]` with `d ∣ n + ν`
and the `h` of `[1, ⌊2x⌋ + |ν|]` with `x < d h - ν ≤ 2x`, when `x ≥ |ν| + 1` and `d ≥ 1`.
-/

namespace Fab61RegroupOne

open Finset

theorem mem_Ioc_floor {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
  rw [Finset.mem_Ioc, Nat.floor_lt hx0, Nat.le_floor_iff (by linarith)]

theorem regroupOne : ThmCofPlan.RegroupOne := by
  intro d G γ ν x hd hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hfl : ν.natAbs + 1 ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun n _ => (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d)
    (fun h _ => ((((d * h : ℕ) : ℤ) - ν).toNat)) ?_ ?_ ?_ ?_ ?_
  · -- the image of an admissible `n` is an admissible `h`
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hn1, hdv⟩ := hn
    have hn1' := hn1
    rw [Finset.mem_Ioc] at hn1'
    obtain ⟨k, hk⟩ := hdv
    have hN : ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (n : ℤ) + ν := by
      rw [Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; ring
    have hkd : (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    rw [hkd]
    have hk' : ((d * k : ℕ) : ℤ) = (n : ℤ) + ν := by rw [← hk, hN]
    have hm : ((((d * k : ℕ) : ℤ) - ν : ℤ) : ℝ) = (n : ℝ) := by
      rw [hk']; push_cast; ring
    rw [hm, ← mem_Ioc_floor hx0]
    refine ⟨?_, hn1⟩
    rw [Finset.mem_Icc]
    have hdk : (d * k : ℕ) = n + ν := by exact_mod_cast hk'
    constructor
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; push_cast at hk'; omega
      · exact h0
    · have : k ≤ d * k := Nat.le_mul_of_pos_left k hd
      omega
  · -- the image of an admissible `h` is an admissible `n`
    intro h hh
    rw [Finset.mem_filter] at hh ⊢
    obtain ⟨_, hlo, hhi⟩ := hh
    have hpos : (0 : ℤ) ≤ ((d * h : ℕ) : ℤ) - ν := by
      have : (0 : ℝ) < ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) := lt_of_le_of_lt hx0 hlo
      exact_mod_cast this.le
    have hcast : (((((d * h : ℕ) : ℤ) - ν).toNat : ℕ) : ℝ) = ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    refine ⟨?_, ?_⟩
    · rw [mem_Ioc_floor hx0, hcast]; exact ⟨hlo, hhi⟩
    · refine ⟨h, ?_⟩
      have : ((((1 : ℕ) : ℤ) * ((((d * h : ℕ) : ℤ) - ν).toNat : ℤ) + ν)) = ((d * h : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hpos]; push_cast; ring
      rw [this, Int.toNat_natCast]
  · -- left inverse
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, _⟩, k, hk⟩ := hn
    have hN : ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (n : ℤ) + ν := by
      rw [Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; ring
    have hkd : (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hkd]
    have hk' : ((d * k : ℕ) : ℤ) = (n : ℤ) + ν := by rw [← hk, hN]
    rw [hk']; simp
  · -- right inverse
    intro h hh
    rw [Finset.mem_filter] at hh
    obtain ⟨_, hlo, _⟩ := hh
    have hpos : (0 : ℤ) ≤ ((d * h : ℕ) : ℤ) - ν := by
      have : (0 : ℝ) < ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) := lt_of_le_of_lt hx0 hlo
      exact_mod_cast this.le
    have : ((((1 : ℕ) : ℤ) * ((((d * h : ℕ) : ℤ) - ν).toNat : ℤ) + ν)) = ((d * h : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hpos]; push_cast; ring
    simp only [this, Int.toNat_natCast]
    exact Nat.mul_div_cancel_left h (by omega)
  · -- the summands agree
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, _⟩, k, hk⟩ := hn
    have hN : ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (n : ℤ) + ν := by
      rw [Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; ring
    have hkd : (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hkd]
    have hk' : ((d * k : ℕ) : ℤ) = (n : ℤ) + ν := by rw [← hk, hN]
    rw [hk', mul_comm]; simp

end Fab61RegroupOne

-- 原模块 Fab61Regroup

/-!
Proof of the frozen `ThmCofPlan.Regroup` (node n45) from the frozen
`ThmCofPlan.RegroupOne` (node n42), fresh namespace. Both sides are sums over the tuples `a`;
exchange the sums and apply `RegroupOne` with `d = av a ≥ 1` (a product of primes) for each tuple.
No injectivity of `av` is used.
-/

namespace Fab61Regroup

open Dirty EngineEnd Finset

theorem av_ne_zero {X : Data} (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) : TypeI.av a ≠ 0 := by
  unfold TypeI.av
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact (Finset.mem_filter.mp (a i).2).2.ne_zero

theorem regroup_of (h1 : ThmCofPlan.RegroupOne) : ThmCofPlan.Regroup := by
  intro X ξ G γ ν x hx
  have hL : ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, G n * TypeI.Fb X ξ γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat) =
      ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, ξ (TypeI.av a) *
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (if TypeI.av a ∣ (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat then
          G n * γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / TypeI.av a) else 0) := by
    simp only [TypeI.Fb, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have hR : ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), γ h * ThmCof.Sh X ξ G ν x h =
      ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, ξ (TypeI.av a) *
        ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
          (if x < ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
              ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
            γ h * G ((((TypeI.av a * h : ℕ) : ℤ) - ν).toNat) else 0) := by
    simp only [ThmCof.Sh, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro h _
    split_ifs <;> ring
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro a _
  have hd : 1 ≤ TypeI.av a := Nat.one_le_iff_ne_zero.mpr (av_ne_zero a)
  rw [h1 (TypeI.av a) G γ ν x hd hx]

end Fab61Regroup

-- 原模块 Fab61UnitGamma

/-!
Proof of the frozen `ThmCofPlan.UnitGamma` (node n48), fresh namespace.
For `S ≠ 0`: `‖conj S / ‖S‖‖ = ‖S‖ / ‖S‖ = 1` and `conj S / ‖S‖ * S = ‖S‖^2 / ‖S‖ = ‖S‖`; for `S = 0` both sides are `0`.
-/

namespace Fab61UnitGamma

open Dirty EngineEnd Finset

theorem unitGamma : ThmCofPlan.UnitGamma := by
  intro X ξ G ν x h
  by_cases hS : ThmCof.Sh X ξ G ν x h = 0
  · simp [hS]
  · simp only [hS, ite_false]
    have hn : (‖ThmCof.Sh X ξ G ν x h‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hS
    have hn' : ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    constructor
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
    · have hc : (starRingEnd ℂ) (ThmCof.Sh X ξ G ν x h) * ThmCof.Sh X ξ G ν x h =
          ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [div_mul_eq_mul_div, hc, pow_two, mul_div_assoc, div_self hn', mul_one]

end Fab61UnitGamma

-- 原模块 Fab61Main2

/-!
`ThmCof.Main2` (node n41) from the frozen `ThmCofPlan.Regroup` (n45) and
`ThmCofPlan.UnitGamma` (n48), fresh namespace. As for `Main1`, with `Cof2.Cof2Body` (`fa = 1`,
the same `B`) and `G = Λ - Λ_w` cast to `ℂ`, exactly as in `ThmCof.Body2`.
-/

namespace Fab61Main2

open Dirty EngineEnd Finset

theorem main2_of (hR : ThmCofPlan.Regroup) (hU : ThmCofPlan.UnitGamma) : ThmCof.Main2 := by
  intro hC A hA
  obtain ⟨B, hB⟩ := hC A hA
  refine ⟨B, fun c κ θ hc hκ hθ hcκθ => ?_⟩
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ 1 hc hκ hθ hcκθ le_rfl
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨C, x0, hx⟩ := hCf Cflat hCflat ν hν
  refine ⟨C, max x0 (|(ν : ℝ)| + 1), fun x hx0 X hXK ξ w hB1 hB2 hB3 hB4 hξ hwB hwZ => ?_⟩
  have hγ1 := fun h => (hU X (sig ξ)
    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h).1
  have hγ2 := fun h => (hU X (sig ξ)
    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h).2
  have key := hx x (le_of_max_le_left hx0) X hXK ξ _ w hB1 hB2 hB3 hB4 hξ hγ1 hwB hwZ
  rw [hR X (sig ξ) _ _ ν x (le_of_max_le_right hx0), Finset.sum_congr rfl (fun h _ => hγ2 h),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun h _ => norm_nonneg _))] at key
  exact key

end Fab61Main2

-- 原模块 CofLowRoot1162 的第二部分

namespace CofLowRoot1162

open Dirty EngineEnd Finset

/-- `log (log x) ≥ 0` for `x ≥ e`. -/
theorem loglog_nonneg {x : ℝ} (hx : Real.exp 1 ≤ x) : 0 ≤ Real.log (Real.log x) := by
  apply Real.log_nonneg
  have h := Real.log_le_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at h

theorem low2_of_body2 (hS : ThmCofPlan.StartToBands) (h2 : ThmCof.Body2) :
    ThmCof.Low2Body := by
  intro A hA
  obtain ⟨B, hB⟩ := h2 A hA
  refine ⟨B, fun c κ θ hc hθ hθ2 hκ hκθ hκ3 => ?_⟩
  have h23 : 2 * θ + 3 * κ < 1 := by linarith
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ hc hκ hθ h23
  refine ⟨K0, hK0, max Cflat0 0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨C, x0, hx⟩ := hCf Cflat (le_trans (le_max_left _ _) hCflat) ν hν
  refine ⟨C, max x0 (Real.exp 1), fun x hx0 w1 X hXK ξ w hw1 _ hSB hξ hwB hwZ => ?_⟩
  have hw10 : 0 ≤ w1 := le_trans (mul_nonneg (le_trans (le_max_right _ _) hCflat)
    (loglog_nonneg (le_of_max_le_right hx0))) hw1
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hS X c θ x w1 Cflat (by linarith) hw10 hw1 hSB
  exact hx x (le_of_max_le_left hx0) X hXK ξ w hB1 hB2 hB3 hB4 hξ hwB hwZ

end CofLowRoot1162

namespace OpenProblems.QEDM147.Brun

/-- 从 Hughes 对截断冯·曼戈尔特函数的余因子估计推出低起点版本。 -/
theorem low2_of_cof2 (H : Cof2.Cof2Body) : ThmCof.Low2Body :=
  CofLowRoot1162.low2_of_body2 CofBands1162.startToBands
    (Fab61Main2.main2_of (Fab61Regroup.regroup_of Fab61RegroupOne.regroupOne)
      Fab61UnitGamma.unitGamma H)

theorem claim_of_cof2 (H : Cof2.Cof2Body) : Claim :=
  claim_of_low2 (low2_of_cof2 H)

#print axioms low2_of_cof2
#print axioms claim_of_cof2
end OpenProblems.QEDM147.Brun
