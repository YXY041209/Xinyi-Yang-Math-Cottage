module

public import Moments.UniformRange

/-! # 短区间 Kloosterman 和的联合矩下界

这里只导入已证明的模块，用完整陈述公开每一个待核对的结论。
-/

@[expose] public section
noncomputable section
open Finset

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
  exact ShortMoments.uniform_range n c hn hc hp

/-- 在同一显式区间上同时超过四阶精细数值界、六阶系数 13 和八阶系数 48 的阈值。 -/
theorem counterexamples (n : ℕ) (hn : 64 ≤ n) (hp : (2*n)^2 ≤ p) :
    let H := 2*(n:ℝ)
    let c := (p+1)/2
    let I := interval c n
    c+c=p+1 ∧ 8*(2*n) ≤ p-1 ∧ I.card=2*n ∧
    (∀ j ∈ I, j.Coprime p) ∧
    2*H^2-H+H^2/((p:ℝ)-1) < joint p I 4 ∧
    13*H^3 < joint p I 6 ∧ 48*H^4 < joint p I 8 := by
  exact ShortMoments.simultaneous n hn hp

end MomentBounds
