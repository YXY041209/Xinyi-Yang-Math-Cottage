module

public import Results.ParityRank
public import Results.TwoCases
public import Results.OrbitRank

/-! 三项有限轨道结果的证明入口。各证明模块可以单独编译，不导入题面。 -/

@[expose] public section
namespace CollatzResults

/-- 压缩映射。奇步只合并一次除二。 -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- 从 x 出发，按从零起算的压缩步取样。 -/
def run (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => T (run n k)

/-- 前 n 步中的奇步总数。 -/
def grade (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => grade n k + run n k % 2

/-- 从下标 n 开始与 p+1 个整数系数作点积。 -/
def dot (c f : Nat → Int) (n : Nat) : Nat → Int
  | 0 => c 0 * f n
  | p+1 => c (p+1) * f (n+(p+1)) + dot c f n p

def intSeq (y : Nat → Nat) (i : Nat) : Int := y i

/-- 前 N 个样本上所有完整行均满足给定关系。 -/
def recurrence (c : Nat → Int) (p N : Nat) (x : Nat → Int) :=
  ∀ n, n+p<N → dot c x n p=0

/-- 以 3 为底，指数为偶步数。 -/
def evenWeight (x n : Nat) := 3^(n-grade x n)

/-- 从 n 开始的 j 个输入每遇偶步乘 3，遇奇步保持原值。 -/
def blockWeight (e : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (if e (n+j)=0 then 3 else 1)*blockWeight e n j

def parity (x i : Nat) := run x i%2

/-- 每行从自己的起点重新计权，检验 p+1 列的整右核。 -/
def weightedFull (e : Nat → Nat) (p n : Nat) :=
  ∀ c : Nat → Int, (∀ i≤p, dot c (intSeq (blockWeight e (n+i))) 0 p=0) →
    ∀ i≤p, c i=0

/-- 正向仿射倍率小于 1 而终点不低于首项，且起点大于 2。 -/
def Paradox (x n : Nat) := 2<x ∧ 3^grade x n<2^n ∧ x≤run x n

/-- 对所有有时间次序的端点检验回落比。 -/
def Safe (x n : Nat) := ∀ i j, i≤j → j≤n → run x i≤3*run x j

/-- 前缀倍率严格介于 1/3 和 1 之间。 -/
def Interior (x n : Nat) := 3^grade x n<2^n ∧ 2^n<3^(grade x n+1)

/-- 在分母 b 为正的前提下，用整数比较回落比上界 a/b。 -/
def RatioBound (x n a b : Nat) :=
  ∀ i j, i≤j → j≤n → b*run x i≤a*run x j

/-- 真实高度的连续汉克尔方阵。对每一行作整数点积，要求共同右核平凡。 -/
def hankelFull (z : Nat → Nat) (p n : Nat) :=
  ∀ c : Nat → Int, (∀ m≥n, m≤n+p → dot c (fun i => ↑(z i)) m p=0) →
    ∀ i≤p, c i=0

theorem weightRun : run = ParityRank.Collatz.run := by
  funext x i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ParityRank.Collatz.run,ih]
    rfl

theorem weightGrade : grade = ParityRank.Collatz.grade := by
  funext x i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [grade,ParityRank.Collatz.grade,ih,weightRun]

theorem weightDot (c : Nat → Int) (p : Nat) (f : Nat → Int) (n : Nat) :
    dot c f n p = ParityRank.Collatz.act242 c p 1 1 f n := by
  unfold ParityRank.Collatz.act242
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [dot,ParityRank.Collatz.form242,ih,Int.one_pow,Int.mul_one,Int.one_mul]

theorem weightWord : blockWeight = ParityRank.Collatz.word275 := by
  funext e n j
  induction j with
  | zero => rfl
  | succ j ih => rw [blockWeight,ParityRank.Collatz.word275,ih]

theorem casesRun : run = TwoCases.Collatz.run := by
  funext x i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,TwoCases.Collatz.run,ih]
    rfl

theorem casesGrade : grade = TwoCases.Collatz.grade := by
  funext x i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [grade,TwoCases.Collatz.grade,ih,casesRun]

theorem orbitRun : run = OrbitRank.Collatz.run := by
  funext x i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,OrbitRank.Collatz.run,ih]
    rfl

theorem orbitDot (c : Nat → Int) (p : Nat) (f : Nat → Int) (n : Nat) :
    dot c f n p = OrbitRank.Collatz.act242 c p 1 1 f n := by
  unfold OrbitRank.Collatz.act242
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [dot,OrbitRank.Collatz.form242,ih,Int.one_pow,Int.mul_one,Int.one_mul]

/-- 偶步权重在全部完整行上满足正阶关系时，起点至多为 2 的 10p 次幂。 -/
theorem weightedHeight {x p M K : Nat} {c : Nat → Int}
    (h : recurrence c p (M+1) (intSeq (evenWeight x)))
    (t : 0<p) (e : c p≠0) (b : x≤2^K) (a : K+8*p<M) :
    x≤2^(10*p) := by
  unfold recurrence evenWeight at h
  simp only [weightGrade, weightDot] at h
  exact ParityRank.Collatz.rec260.height285 h t e b a

/-- 存在连续满列秩的奇偶权重方阵。每行以本行的首权重作归一化。 -/
theorem weightedBlocks {x p K : Nat} (b : x≤2^K) (l : 2^(10*p)<x) :
    ∃ n, n+2*p≤K+8*p+1 ∧ weightedFull (parity x) p n := by
  unfold weightedFull parity
  simp only [weightRun, weightWord, weightDot]
  exact ParityRank.Collatz.full275.bitsV2 b l

/-- 起点大于 2。段的线性倍率小于 1、末项不低于首项且无严格三倍回落，恰有这两例。 -/
theorem classification (x n : Nat) :
    (Paradox x n ∧ Safe x n) ↔ ((x=9 ∨ x=18) ∧ n=8) := by
  unfold Paradox Safe
  rw [casesGrade, casesRun]
  exact TwoCases.Collatz.complete172 x n

/-- 其余悖论段含有一次短的严格回落。长度上界使用见证子段起点的二进制对数。 -/
theorem localDrop {x n : Nat} (h : Paradox x n)
    (e : ¬((x=9 ∨ x=18) ∧ n=8)) :
    ∃ i t, i+t≤n ∧ 0<t ∧ t≤2*(run x i).log2+6 ∧
      (∀ j, 0<j → j<t → Interior (run x i) j) ∧
      3^(grade (run x i) t+1)<2^t ∧ 3*run x (i+t)<run x i := by
  unfold Paradox at h
  rw [casesGrade, casesRun] at h
  unfold Interior
  rw [casesGrade, casesRun]
  exact TwoCases.Collatz.Paradox170.localDropV2 h e

/-- 将单向回落比的上限改为不超过 3 的非负有理数 a/b。两例的临界比值分别是 13/5 与 18/7。 -/
theorem thresholds {x n a b : Nat} (pos : 0<b) (cap : a≤3*b) :
    (Paradox x n ∧ RatioBound x n a b) ↔
      n=8 ∧ ((x=9 ∧ 13*b≤5*a) ∨ (x=18 ∧ 18*b≤7*a)) := by
  unfold Paradox RatioBound
  rw [casesGrade, casesRun]
  exact TwoCases.Collatz.thresholdsV2 (x:=x) (n:=n) pos cap

/-- 真实高度的有限递推给出起点上界。系数为整数，最高项非零，无系数大小限制。 -/
theorem orbitHeight {x p M K : Nat} {c : Nat → Int}
    (h : recurrence c p (M+1) (intSeq (run x)))
    (v : 0<p) (b : x≤2^K) (u : K+32*p≤M) (e : c p≠0) :
    x≤2^(64*p) := by
  unfold recurrence at h
  simp only [orbitRun, orbitDot] at h
  exact OrbitRank.Collatz.rec260.startV3 h v b u e

/-- 对所有满足起点条件的轨道，在线性窗口内找到连续可逆的真实高度汉克尔方阵。 -/
theorem orbitBlocks {x p M K : Nat} (a : 2^(64*p)<x) (b : x≤2^K)
    (u : K+32*p≤M) :
    ∃ n, n+2*p≤M ∧ hankelFull (run x) p n := by
  unfold hankelFull
  simp only [orbitRun, orbitDot]
  exact OrbitRank.Collatz.run.squareV3 a b u

/-- 从 2 的 K 次幂出发，正阶 p 不大于 K 时，能容纳该方阵的最小末下标恰为 K+p。 -/
theorem dyadicWindow {K p M : Nat} (v : 0<p) (u : p≤K) :
    (∃ n, n+2*p≤M ∧ hankelFull (run (2^K)) p n) ↔ K+p≤M := by
  unfold hankelFull
  simp only [orbitRun, orbitDot]
  exact OrbitRank.Collatz.run.exactWindowV3 v u

end CollatzResults
