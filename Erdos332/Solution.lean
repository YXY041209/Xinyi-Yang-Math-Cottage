module

public import Erdos332.Basic
public import Erdos332.Patterns
public import Erdos332.Intervals
public import Erdos332.Waves

/-! # 公开命题的逐项证明
本模块只导入证明源码。图样的单集合版本与单指标集合族版本由 count_eq 连接。
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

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

theorem count_eq (A : Set ℕ) (F : Finset ℕ) :
    (patterns A F).card = complexity (fun _ : Unit => A) F := by
  have he : patterns A F = masks (fun _ : Unit => A) F := by
    classical
    ext T
    simp [patterns, masks, Recurs, Appears]
  exact congrArg Finset.card he

theorem counts_iff (L k r : ℕ) (A : Set ℕ) :
    Counts L k r A ↔ AtLeastPatterns L k r A := by
  simp only [Counts, AtLeastPatterns, count_eq]

/-- 题面所需的充分性。 -/
theorem sufficient (A : Set ℕ) :
    Erdos332.erdos_332.answer A → HasBoundedGaps (D_A A) :=
  Erdos332.erdos_332 A

/-- 给定单集合时，图样计数条件也必要。 -/
theorem criterion (A : Set ℕ) :
    Erdos332.erdos_332.answer A ↔ HasBoundedGaps (D_A A) :=
  Erdos332.erdos_332_iff A

/-- 同一段长下的二次下界等价于图样判据。 -/
theorem growth (A : Set ℕ) :
    Erdos332.erdos_332.answer A ↔ ∃ L : ℕ, 0 < L ∧ ∀ S : Finset ℕ, Apart L S →
      S.card^2 ≤ 2*(patterns A (sample L S)).card := by
  simp only [count_eq]
  exact Erdos332.answer_iff_quadratic A

/-- 固定正段长、正段数的最小普遍充分整数门槛。 -/
theorem sharp (L k r : ℕ) (hl : 0 < L) (hk : 0 < k) :
    (∀ A : Set ℕ, Counts L k r A → HasBoundedGaps (D_A A)) ↔ k*(2^L-1) < r := by
  simp only [counts_iff]
  exact Erdos332.sharp_number L k r hl hk

/-- 段长固定而允许调整段数时，门槛等价于扩宽集合的有限平移条件。 -/
theorem packing (A : Set ℕ) (L : ℕ) (hl : 0 < L) :
    (∃ k : ℕ, 0 < k ∧ Counts L k (k*(2^L-1)+1) A) ↔ PackingCondition (widen A L) := by
  simp only [counts_iff]
  exact (Erdos332.fixed_length_audit A hl).1

/-- 单状态 45 进制分半填格模型的最优分支数之和。 -/
theorem branch (m a b : ℕ) (hm : 2 ≤ m) (ha : a ≤ 5) (hb : b ≤ 5) :
    (∀ (P Q : Rule Unit) (A : Set ℕ), BranchMin P a → BranchMin Q b →
      SplitCells m P Q () () A → HasBoundedGaps (D_A A)) ↔ 7 ≤ a+b :=
  Erdos332.branch_threshold m a b hm ha hb

/-- 同一计数下界容许任意预定长度的空档，各集合自身仍有有界间隙。 -/
theorem sparse (M : ℕ) :
    ∃ A : Set ℕ, DisjointCopies A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      Counts 4 271 4081 A ∧ HasBoundedGaps (D_A A) ∧ ¬ GapAtMost (D_A A) M := by
  obtain ⟨A,hd,hu,hp,_,_,hc,_,hg,hm⟩ := Erdos332.arbitrary_hole M
  exact ⟨A,hd,hu,hp,(counts_iff _ _ _ _).mpr hc,hg,hm⟩

/-- 相同重复差集可对应不同的固定参数图样数，门槛 63 将二者分开。 -/
theorem separation :
    ∃ A B : Set ℕ, D_A A = Set.univ ∧ D_A B = Set.univ ∧
      (∀ F : Finset ℕ, F.card = 10 →
        (patterns A F).card = 55 ∧ (patterns B F).card = 175) ∧
      ¬ Counts 5 2 63 A ∧ Counts 5 2 63 B := by
  simp only [count_eq, counts_iff]
  exact Erdos332.fixed_test_separation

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
        ∃ n : ℕ, 0 < n ∧ 1 < h n) :=
  Intervals332.interval_classification h hh

/-- 给定统一界 t+1 的精确周期容量检验，对 h 不额外限制。 -/
theorem capacity (h : ℕ → ℝ) (t : ℕ) :
    (∀ A, FloorAt h A → GapAtMost (D_A A) (t+1)) ↔
      ∀ d : ℕ, 0 < d → ∃ n : ℕ, 0 < n ∧
        ((d*(n/(2*d+t)) + min (n%(2*d+t)) d : ℕ) : ℝ) < h n :=
  Intervals332.uniform_bound_exact h t

/-- 同一个界适用于满足局部计数下界的全部集合的判据。 -/
theorem uniform (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    (∃ M : ℕ, 0 < M ∧ ∀ A, FloorAt h A → GapAtMost (D_A A) M) ↔
      1/2 ≤ limsup (fun n : ℕ => h n / n) atTop :=
  Intervals332.uniform_threshold h hh

/-- 有限族在给定上 Banach 密度下界时的最优公共间隙界。 -/
theorem joint {ι : Type*} (I S : Finset ι) (δ : ι → ℝ)
    (hδ : ∀ i ∈ I, δ i ≤ 1) (hS : ∀ i, i ∈ S ↔ i ∈ I ∧ δ i = 1/2) (t : ℕ) :
    (∀ A : ι → Set ℕ, (∀ i ∈ I, DensityAtLeast (δ i) (A i)) →
      GapAtMost {d | ∀ i ∈ I, d ∈ D_A (A i)} (t+1)) ↔
    (∀ i ∈ I, 1/2 ≤ δ i) ∧ 2^S.card ≤ t+1 :=
  Intervals332.density_gap_joint I S δ (fun i => Intervals332.BanachAtLeast (δ i))
    (fun i _ => Intervals332.banach_class (δ i)) hδ hS t

/-- 任意集合族的共同局部波存在性等价于公共重复差集具有有界间隙。 -/
theorem waves {ι : Type*} (A : ι → Set ℕ) :
    Waves332.LocalWaves (fun μ => ∀ i, Waves332.Realized (A i) μ) ↔
      HasBoundedGaps (⋂ i, D_A (A i)) :=
  Waves332.waves_iff_joint A

/-- 共同可实现弧长的上确界等于公共重复差集的下均匀密度。 -/
theorem arcs {ι : Type*} (A : ι → Set ℕ) :
    Waves332.width (fun μ => ∀ i, Waves332.Realized (A i) μ) =
      Waves332.lowerDensity (⋂ i, D_A (A i)) :=
  Waves332.width_eq A

/-- 窗口密度的下确界随长度趋于共同弧长上确界。 -/
theorem limit {ι : Type*} (A : ι → Set ℕ) :
    Tendsto (fun n : ℕ => ⨅ z : ℤ, (Waves332.boxCount (⋂ i, D_A (A i)) z n : ℝ) / n)
      atTop (𝓝 (Waves332.width (fun μ => ∀ i, Waves332.Realized (A i) μ))) :=
  Waves332.width_limit A

end Registry332
