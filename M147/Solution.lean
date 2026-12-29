module

public import Predecessors.LongUniformCheck

@[expose] public section

namespace M147

open Finset Filter
noncomputable section

/-- 最大素因子。规定 P(1) = 1，参数 0 不参与任何样本。 -/
def P (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

/-- 给定模数和剩余类，计数满足 P(p−1) ≡ a (mod q) 的素数 p ≤ X。 -/
def hits (q a X : ℕ) : ℕ :=
  ((range (X + 1)).filter (fun p => Nat.Prime p ∧ P (p - 1) % q = a % q)).card

/-- QED-M147。对每个固定模数，可逆剩余类各占 1/φ(q)。 -/
theorem residueClasses (q a : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) :
    Tendsto (fun X : ℕ => (hits q a X : ℝ) / (Nat.primeCounting X : ℝ))
      atTop (nhds (1 / (Nat.totient q : ℝ))) :=
  OpenProblems.QEDM147.equidistribution q a hq ha

/-- 事件 A 在两种均匀抽样下的概率之差的绝对值。样本量 X ≥ 2 时两边都是概率。 -/
def gap (X : ℕ) (A : Set ℕ) : ℝ :=
  let f := A.indicator (fun _ => (1 : ℝ))
  |(∑ p ∈ X.primesLE, f (P (p - 1))) / (Nat.primeCounting X : ℝ) -
    (∑ n ∈ Icc 1 X, (1 / (X : ℝ)) * f (P n))|

/-- 全部自然数子集上的概率差上确界，每个 X 分别取上确界。 -/
def totalVariation (X : ℕ) : ℝ := sSup (Set.range (gap X))

/-- 最大素因子精确取值的两个分布在总变差距离下趋近，允许 A 依赖于 X。 -/
theorem totalVariation_tendsto :
    Tendsto totalVariation atTop (nhds 0) :=
  OpenProblems.QEDM147.Distribution.maxFactorTV_tendsto

end
end M147

#print axioms M147.residueClasses
#print axioms M147.totalVariation_tendsto
