module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Prime.Infinite

/-! # 短区间 Kloosterman 和的联合矩下界

本文件仅陈述待核对的命题。所有数学定义均在下方给出，证明见独立的 Solution 模块。
-/

@[expose] public section
noncomputable section
open Finset

namespace ShortMoments
variable {p : ℕ} [Fact p.Prime]

/-- 左闭右开的自然数区间，取中心参数 c 和半长度 n。 -/
def interval (c n : ℕ) := Ico (c-n) (c+n)

/-- 对区间元素的线性项及其模 p 逆元项之和取标准加性特征，再求和。 -/
def expSum (I : Finset ℕ) (a b : ZMod p) : ℂ :=
  ∑ j ∈ I, ZMod.stdAddChar (a*(j : ZMod p)+b*(j : ZMod p)⁻¹)

/-- 绝对值的 k 次方在全部 a 及非零 b 上的平均，归一化因子为 p(p−1)。 -/
def joint (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (k : ℕ) : ℝ :=
  (∑ a : ZMod p, ∑ b ∈ (univ : Finset (ZMod p)).erase 0, ‖expSum I a b‖^k) /
    ((p:ℝ)*((p:ℝ)-1))

end ShortMoments

open ShortMoments
namespace MomentBounds

variable {p : ℕ} [Fact p.Prime]

/-- 设 H=2n≥128，p 为至少 H² 的素数，2c=p+1。区间长度为 H，元素均为单位，且满足所列三个严格矩下界。 -/
theorem lower_bounds (n c : ℕ) (hn : 64 ≤ n) (hc : c+c=p+1) (hp : (2*n)^2 ≤ p) :
    let H := 2*(n:ℝ)
    8*(2*n) ≤ p-1 ∧ (interval c n).card=2*n ∧
    (∀ j ∈ interval c n, j.Coprime p) ∧
    2*H^2 < joint p (interval c n) 4 ∧
    133/10*H^3 < joint p (interval c n) 6 ∧
    12123/250*H^4 < joint p (interval c n) 8 := by
  sorry

/-- 在同一显式区间上同时超过四阶精细数值界、六阶系数 13 和八阶系数 48 的阈值。 -/
theorem counterexamples (n : ℕ) (hn : 64 ≤ n) (hp : (2*n)^2 ≤ p) :
    let H := 2*(n:ℝ)
    let c := (p+1)/2
    let I := interval c n
    c+c=p+1 ∧ 8*(2*n) ≤ p-1 ∧ I.card=2*n ∧
    (∀ j ∈ I, j.Coprime p) ∧
    2*H^2-H+H^2/((p:ℝ)-1) < joint p I 4 ∧
    13*H^3 < joint p I 6 ∧ 48*H^4 < joint p I 8 := by
  sorry

end MomentBounds
