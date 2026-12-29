module

public import Determinant.AllCutoffsExceptional

/-! # 莫比乌斯截断行列式和的受限均方与统一例外集

这里只导入已证明的模块，用完整陈述公开每一个待核对的结论。
-/

@[expose] public section
noncomputable section
open Finset

open MobiusDeterminant
namespace DeterminantBounds

/-- 对小于 T² 的自然数的任意子集，允许每个取样点独立选择截断，行绝对值和满足受限均方估计。 -/
theorem restricted_mean (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∀ S : Finset ℕ, S⊆range (T^2) →
      ∀ D : ℕ → ℕ, (∑ n∈S, (frozenRowTotal w n (D n))^2) ≤
       C*(T:ℝ)^(3+η)*((T:ℝ)+S.card) := by
  exact MobiusDeterminant.restricted_determinant_mean w hw η hη

/-- 半开区间 [T²,4T²) 内有同一个受控例外集。其外对所有正整数截断和绝对值至多一的实数行权重同时成立。 -/
theorem uniform_exceptions (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∃ bad : Finset ℕ,
      bad ⊆ Ico (T^2) ((2*T)^2) ∧ (bad.card:ℝ)≤C*(T:ℝ)^(1-32*ε+η) ∧
      ∀ N ∈ Ico (T^2) ((2*T)^2), N∉bad → ∀ D : ℕ, 1≤D →
        ∀ β : ℕ → ℝ, (∀ r, |β r|≤1) →
          |frozenValue w N D β|≤(N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) := by
  exact MobiusDeterminant.all_cutoffs_exceptional w hw ε η hε hη

end DeterminantBounds
