module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat

/-! # 重复差集的复现图样判据和定量结果

Erdős 第 332 题的一个具体充分条件及其逆命题。所有条件在本文件中完整给出。
独立编译的 Solution 模块给出文末各项命题的证明。
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace Erdos332

/-- 在 A 中有无穷多对有序表示的整数差。 -/
def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d } }
/-- 存在正整数 M，使每个长 M 的半开整数区间都与 S 相交。 -/
def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)
/-- 从 a 开始的 L 个自然数。 -/
def slab (L a : ℕ) := Ico a (a+L)
/-- 所有起点在 S 中的长 L 区间的并。 -/
def sample (L : ℕ) (S : Finset ℕ) := S.biUnion (slab L)
/-- 起点集 S 的各段两两不交。 -/
def Apart (L : ℕ) (S : Finset ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a+L ≤ b
/-- 存在任意大的自然数平移量，使 T 的所有点同时落入 A。 -/
def Recurs (A : Set ℕ) (T : Finset ℕ) : Prop :=
  ∀ C : ℕ, ∃ u ≥ C, ∀ x ∈ T, u+x ∈ A
open Classical in
/-- F 上所有可复现的非空子集，每个子集只计一次。 -/
def patterns (A : Set ℕ) (F : Finset ℕ) : Finset (Finset ℕ) :=
  F.powerset.filter fun T => T.Nonempty ∧ Recurs A T
/-- 某个正段长与正段数下，每次采样的复现图样数均严格超过段内总容量。 -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ S : Finset ℕ, S.card = k → Apart L S →
    k * (2^L - 1) < (patterns A (sample L S)).card
/-- 每个长 M 的半开整数区间都与 D 相交。 -/
def GapAtMost (D : Set ℤ) (M : ℕ) :=
  ∀ z : ℤ, ∃ s ∈ D, z ≤ s ∧ s < z + (M:ℤ)
open Classical in
/-- A 的自然数值示性函数。 -/
def bit (A : Set ℕ) (n : ℕ) := if n ∈ A then 1 else 0
/-- A 在从 u 开始的 n 个自然数中的点数。 -/
def hits (A : Set ℕ) (u n : ℕ) := ∑ i ∈ range n, bit A (u+i)
/-- 对所有足够大的平移，至多一个偏移量命中 A。 -/
def SeparatedShifts (A : Set ℕ) (S : Finset ℕ) :=
  ∃ C : ℕ, ∀ u ≥ C, ∑ s ∈ S, bit A (u+s) ≤ 1
/-- 存在 k，使每组 k 个不同偏移量在任意远处都能同时命中至少两个。 -/
def PackingCondition (A : Set ℕ) :=
  ∃ k : ℕ, 0 < k ∧ ∀ S : Finset ℕ, S.card = k → ¬ SeparatedShifts A S
/-- 在任意大的尺度上存在密度有固定正下界的区间。 -/
def PositiveUB (A : Set ℕ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℕ, r * n ≤ (hits A u n:ℝ)
/-- 从 z 开始的长 L 区间与 A 相交的所有 z。 -/
def widen (A : Set ℕ) (L : ℕ) : Set ℕ :=
  {z | ∃ i < L, z+i ∈ A}
/-- A 有无穷多个两两不交的正向平移副本。 -/
def DisjointCopies (A : Set ℕ) :=
  ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ i j : ℕ, i < j → ∀ x ∈ A, ∀ y ∈ A, x + f j ≠ y + f i

section
variable {σ τ : Type*}

/-- 数位规则。状态和低位分支确定允许的五进制选择及后继状态。 -/
structure Rule (σ : Type*) where
  choices : σ → ℕ → Finset ℕ
  child : σ → ℕ → ℕ → σ
  small : ∀ s a, choices s a ⊆ range 5
/-- 从低位起按规则读取的有限字，数位为 q*a + 9*j，基数为 45，空字为零。 -/
inductive Word (q : ℕ) (P : Rule σ) : σ → ℕ → Prop where
  | nil (s) : Word q P s 0
  | cons {s a j n} (ha : a < 3) (hj : j ∈ P.choices s a)
      (ht : Word q P (P.child s a j) n) :
      Word q P s (q*a + 9*j + 45*n)
/-- 每个由任一类合法字给出的格号都在宽 m 的对应格中命中 A。 -/
def Fills (m : ℕ) (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ) (A : Set ℕ) :=
  ∀ x : ℕ, Word 1 P s x ∨ Word 3 Q t x → ∃ e < m, m*x+e ∈ A
/-- 要求填满两类合法格，所有点须在对应类的指定半格。 -/
def SplitCells (m : ℕ) (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ) (A : Set ℕ) :=
  Fills m P Q s t A ∧
  ∀ z ∈ A, (z%m < m/2 ∧ Word 1 P s (z/m)) ∨ (m/2 ≤ z%m ∧ Word 3 Q t (z/m))
/-- 每个状态及每个三进制分支至少允许 a 种选择。 -/
def BranchMin (P : Rule σ) (a : ℕ) :=
  ∀ s i, i < 3 → a ≤ (P.choices s i).card

end
end Erdos332

open MeasureTheory Metric
open scoped ComplexConjugate
namespace Waves332

/-- 周长为 1 的实圆群。 -/
abbrev T := AddCircle (1 : ℝ)
/-- 圆群上的连续复值函数。 -/
abbrev Cx := C(T, ℂ)
/-- 频率 n 的标准特征标。 -/
abbrev χ (n : ℤ) : Cx := fourier n
/-- 归一化 Haar 概率测度。 -/
abbrev m : Measure T := AddCircle.haarAddCircle
/-- 带相位指数和的模平方。 -/
def power (F : Finset ℕ) (z : ℕ → ℂ) (x : T) : ℂ :=
  let p := ∑ a ∈ F, z a * χ a x
  p * conj p
/-- 用归一化功率密度积分连续测试函数。 -/
def moment (F : Finset ℕ) (z : ℕ → ℂ) (f : Cx) : ℂ :=
  (F.card : ℂ)⁻¹ * ∫ x, f x * power F z x ∂m
/-- 可用的四个单位复根。 -/
def phases : Set ℂ := {1, -1, Complex.I, -Complex.I}
/-- 有限子集基数趋于无穷时，四相位归一化功率测度的弱极限。 -/
def Realized (A : Set ℕ) (μ : Measure T) : Prop :=
  IsProbabilityMeasure μ ∧
  ∃ (F : ℕ → Finset ℕ) (z : ℕ → ℕ → ℂ),
    (∀ j, (F j).Nonempty ∧ ↑(F j) ⊆ A ∧ ∀ a ∈ F j, z j a ∈ phases) ∧
    Tendsto (fun j => (F j).card) atTop atTop ∧
    ∀ f : Cx, Tendsto (fun j => moment (F j) (z j) f) atTop (𝓝 (∫ x, f x ∂μ))
/-- 对概率测度积分所得复线性泛函。 -/
def avg (μ : Measure T) [IsProbabilityMeasure μ] : Cx →ₗ[ℂ] ℂ where
  toFun g := ∫ x, g x ∂μ
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    apply integral_add
    · exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  map_smul' a f := by
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply] using
      integral_const_mul (μ := μ) a (fun x => f x)
/-- 两种测度相对 Haar 测度的偏差，分别作为实、虚分量。 -/
def delta (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Cx →ₗ[ℂ] ℂ :=
  (avg μ - avg m) + Complex.I • (avg ν - avg m)
/-- 在同一非空开集上，以同一正幅度实现所有整数频率的局部积分等式。 -/
def LocalWaves (P : Measure T → Prop) : Prop :=
  ∃ (U : Set T) (η : ℝ), IsOpen U ∧ U.Nonempty ∧ 0 < η ∧
    ∀ k : ℤ, ∃ (μ ν : Measure T) (hm : IsProbabilityMeasure μ) (hn : IsProbabilityMeasure ν),
      P μ ∧ P ν ∧ ∀ f : Cx, (∀ x, x ∉ U → f x = 0) →
        @delta μ ν hm hn f = (η : ℂ) * avg m (f * χ k)
/-- 在以 c 为中心、半径 l/2 的开球上实现局部波。 -/
def Window (P : Measure T → Prop) (c : T) (l : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ k : ℤ, ∃ (μ ν : Measure T) (hm : IsProbabilityMeasure μ)
    (hn : IsProbabilityMeasure ν), P μ ∧ P ν ∧
      ∀ f : Cx, (∀ x, x ∉ ball c (l/2) → f x = 0) →
        @delta μ ν hm hn f = (η : ℂ) * avg m (f * χ k)
/-- 可实现弧长与零的上确界，整圆长为 1。 -/
def width (P : Measure T → Prop) :=
  sSup (insert (0:ℝ) {l | 0 < l ∧ l ≤ 1 ∧ ∃ c, Window P c l})
open Classical in
/-- 长 N 的整数半开区间与 D 的交集基数。 -/
def boxCount (D : Set ℤ) (z : ℤ) (N : ℕ) : ℕ :=
  ((Ico z (z+N)).filter (· ∈ D)).card
/-- 某一正长度下所有平移窗口的共同密度下界的上确界。 -/
def lowerDensity (D : Set ℤ) : ℝ :=
  sSup {b : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ z : ℤ, b * N ≤ (boxCount D z N : ℝ)}

end Waves332

open Erdos332
namespace Registry332

/-- 每个合法的长 L、共 k 段的采样至少有 r 个非空复现图样。 -/
def Counts (L k r : ℕ) (A : Set ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = k → Apart L S → r ≤ (patterns A (sample L S)).card

/-- 对每个正长度，都能在任意远处找到满足给定实数计数下界的区间。 -/
def FloorAt (h : ℕ → ℝ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n : ℝ)

/-- 第 j 个二进尺度之后，所有长度上的相对计数要求的上确界。 -/
def rho (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j))

/-- 上 Banach 密度至少为 δ，写成每个严格较小比例都可在任意大尺度达到。 -/
def DensityAtLeast (δ : ℝ) (A : Set ℕ) : Prop :=
  ∀ r : ℝ, r < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℕ, r*n ≤ (hits A u n:ℝ)

/-- 题面所需的充分性。 -/
theorem sufficient (A : Set ℕ) :
    Erdos332.erdos_332.answer A → HasBoundedGaps (D_A A) := by sorry

/-- 给定单集合时，图样计数条件也必要。 -/
theorem criterion (A : Set ℕ) :
    Erdos332.erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by sorry

/-- 同一段长下的二次下界等价于图样判据。 -/
theorem growth (A : Set ℕ) :
    Erdos332.erdos_332.answer A ↔ ∃ L : ℕ, 0 < L ∧ ∀ S : Finset ℕ, Apart L S →
      S.card^2 ≤ 2*(patterns A (sample L S)).card := by sorry

/-- 固定正段长、正段数的最小普遍充分整数门槛。 -/
theorem sharp (L k r : ℕ) (hl : 0 < L) (hk : 0 < k) :
    (∀ A : Set ℕ, Counts L k r A → HasBoundedGaps (D_A A)) ↔ k*(2^L-1) < r := by sorry

/-- 段长固定而允许调整段数时，门槛等价于扩宽集合的有限平移条件。 -/
theorem packing (A : Set ℕ) (L : ℕ) (hl : 0 < L) :
    (∃ k : ℕ, 0 < k ∧ Counts L k (k*(2^L-1)+1) A) ↔ PackingCondition (widen A L) := by sorry

/-- 单状态 45 进制分半填格模型的最优分支数之和。 -/
theorem branch (m a b : ℕ) (hm : 2 ≤ m) (ha : a ≤ 5) (hb : b ≤ 5) :
    (∀ (P Q : Rule Unit) (A : Set ℕ), BranchMin P a → BranchMin Q b →
      SplitCells m P Q () () A → HasBoundedGaps (D_A A)) ↔ 7 ≤ a+b := by sorry

/-- 同一计数下界容许任意预定长度的空档，各集合自身仍有有界间隙。 -/
theorem sparse (M : ℕ) :
    ∃ A : Set ℕ, DisjointCopies A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      Counts 4 271 4081 A ∧ HasBoundedGaps (D_A A) ∧ ¬ GapAtMost (D_A A) M := by sorry

/-- 相同重复差集可对应不同的固定参数图样数，门槛 63 将二者分开。 -/
theorem separation :
    ∃ A B : Set ℕ, D_A A = Set.univ ∧ D_A B = Set.univ ∧
      (∀ F : Finset ℕ, F.card = 10 →
        (patterns A F).card = 55 ∧ (patterns B F).card = 175) ∧
      ¬ Counts 5 2 63 A ∧ Counts 5 2 63 B := by sorry

open Classical in
/-- 局部下界保证逐集有界间隙、正密度、倒数和发散及非零重复差的四个判据。 -/
theorem intervals (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    ((∀ A, FloorAt h A → HasBoundedGaps (D_A A)) ↔
        0 < limsup (fun n : ℕ => h n / n) atTop) ∧
    ((∀ A, FloorAt h A → PositiveUB {d : ℕ | (d : ℤ) ∈ D_A A}) ↔
        0 < limsup (fun n : ℕ => h n / n) atTop) ∧
    ((∀ A, FloorAt h A → ¬ Summable (fun d : ℕ =>
        if 0 < d ∧ (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0)) ↔ ¬ Summable (rho h)) ∧
    ((∀ A, FloorAt h A → ∃ d : ℕ, 0 < d ∧ (d:ℤ) ∈ D_A A) ↔
        ∃ n : ℕ, 0 < n ∧ 1 < h n) := by sorry

/-- 给定统一界 t+1 的精确周期容量检验，对 h 不额外限制。 -/
theorem capacity (h : ℕ → ℝ) (t : ℕ) :
    (∀ A, FloorAt h A → GapAtMost (D_A A) (t+1)) ↔
      ∀ d : ℕ, 0 < d → ∃ n : ℕ, 0 < n ∧
        ((d*(n/(2*d+t)) + min (n%(2*d+t)) d : ℕ) : ℝ) < h n := by sorry

/-- 同一个界适用于满足局部计数下界的全部集合的判据。 -/
theorem uniform (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    (∃ M : ℕ, 0 < M ∧ ∀ A, FloorAt h A → GapAtMost (D_A A) M) ↔
      1/2 ≤ limsup (fun n : ℕ => h n / n) atTop := by sorry

/-- 有限族在给定上 Banach 密度下界时的最优公共间隙界。 -/
theorem joint {ι : Type*} (I S : Finset ι) (δ : ι → ℝ)
    (hδ : ∀ i ∈ I, δ i ≤ 1) (hS : ∀ i, i ∈ S ↔ i ∈ I ∧ δ i = 1/2) (t : ℕ) :
    (∀ A : ι → Set ℕ, (∀ i ∈ I, DensityAtLeast (δ i) (A i)) →
      GapAtMost {d | ∀ i ∈ I, d ∈ D_A (A i)} (t+1)) ↔
    (∀ i ∈ I, 1/2 ≤ δ i) ∧ 2^S.card ≤ t+1 := by sorry

/-- 任意集合族的共同局部波存在性等价于公共重复差集具有有界间隙。 -/
theorem waves {ι : Type*} (A : ι → Set ℕ) :
    Waves332.LocalWaves (fun μ => ∀ i, Waves332.Realized (A i) μ) ↔
      HasBoundedGaps (⋂ i, D_A (A i)) := by sorry

/-- 共同可实现弧长的上确界等于公共重复差集的下均匀密度。 -/
theorem arcs {ι : Type*} (A : ι → Set ℕ) :
    Waves332.width (fun μ => ∀ i, Waves332.Realized (A i) μ) =
      Waves332.lowerDensity (⋂ i, D_A (A i)) := by sorry

/-- 窗口密度的下确界随长度趋于共同弧长上确界。 -/
theorem limit {ι : Type*} (A : ι → Set ℕ) :
    Tendsto (fun n : ℕ => ⨅ z : ℤ, (Waves332.boxCount (⋂ i, D_A (A i)) z n : ℝ) / n)
      atTop (𝓝 (Waves332.width (fun μ => ∀ i, Waves332.Realized (A i) μ))) := by sorry

end Registry332
