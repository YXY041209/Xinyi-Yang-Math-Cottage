module

public import Mathlib

/-! # 莫比乌斯截断行列式和的受限均方与统一例外集

本文件仅陈述待核对的命题。所有数学定义均在下方给出，证明见独立的 Solution 模块。
-/

@[expose] public section
noncomputable section
open Finset

namespace MobiusDeterminant

/-- 设 U=√N。对 mk+rℓ=N 的各行减去积分主项，乘以截断的莫比乌斯约数和及实权 β 后求和。 -/
noncomputable def frozenValue (w : Fin 4 → ℝ → ℝ) (N D : ℕ) (β : ℕ → ℝ) : ℝ := by
  classical
  exact
    let U := Real.sqrt N
    let J := Finset.Icc 1 ⌊U⌋₊
    let α := fun m : ℕ =>
      ∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)
    let W := fun (m r : ℕ) (x : ℝ) =>
      w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    let B := (J.product J).filter (fun mr => mr.2.Coprime N ∧ mr.1.Coprime mr.2)
    ∑ mr ∈ B,
      let m := mr.1
      let r := mr.2
      α m * β r * w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
        ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m r k) -
          (∫ x : ℝ, W m r x)/(r : ℝ))

/-- 固定行 r，保留两个互素约束及全部四个光滑权，省略自由的实数行权重。 -/
noncomputable def frozenRow (w : Fin 4 → ℝ → ℝ) (N D r : ℕ) : ℝ := by
  classical
  exact
    let U := Real.sqrt N
    let J := Finset.Icc 1 ⌊U⌋₊
    let W := fun (m : ℕ) (x : ℝ) =>
      w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    ∑ m ∈ J.filter (fun m => r.Coprime N ∧ m.Coprime r),
      (∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)) *
      w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
      ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m k) -
          (∫ x : ℝ, W m x)/(r : ℝ))

/-- 对 1 至 ⌊√N⌋ 各行误差的绝对值求和，N=0 时为空和。 -/
noncomputable def frozenRowTotal (w : Fin 4 → ℝ → ℝ) (N D : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊Real.sqrt (N:ℝ)⌋₊, |frozenRow w N D r|

end MobiusDeterminant

open MobiusDeterminant
namespace DeterminantBounds

/-- 对小于 T² 的自然数的任意子集，允许每个取样点独立选择截断，行绝对值和满足受限均方估计。 -/
theorem restricted_mean (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∀ S : Finset ℕ, S⊆range (T^2) →
      ∀ D : ℕ → ℕ, (∑ n∈S, (frozenRowTotal w n (D n))^2) ≤
       C*(T:ℝ)^(3+η)*((T:ℝ)+S.card) := by
  sorry

/-- 半开区间 [T²,4T²) 内有同一个受控例外集。其外对所有正整数截断和绝对值至多一的实数行权重同时成立。 -/
theorem uniform_exceptions (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∃ bad : Finset ℕ,
      bad ⊆ Ico (T^2) ((2*T)^2) ∧ (bad.card:ℝ)≤C*(T:ℝ)^(1-32*ε+η) ∧
      ∀ N ∈ Ico (T^2) ((2*T)^2), N∉bad → ∀ D : ℕ, 1≤D →
        ∀ β : ℕ → ℝ, (∀ r, |β r|≤1) →
          |frozenValue w N D β|≤(N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) := by
  sorry

end DeterminantBounds
