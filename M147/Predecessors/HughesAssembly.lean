module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
原作者 Scott D. Hughes 等，Apache-2.0 许可全文见 LICENSE。
本地修改为按源码依赖顺序合并 AuditEA 所需的 19 个模块，复用
HughesDefs 中已有的定义，并将部分证明写法调整为 Lean 4.36.0。
-/

-- 原模块 EngAsmPlan

/-!
Statements for the assembly of the paper lines 829-835 and 881-883.
Only Prop definitions. The original 26-file chain is the sole import closure.
All new arithmetic expressions are local lets, not alternate frozen definitions.
-/

namespace EngineAsm.Plan

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open Classical

/-- Line 881, reduction (1): the two fixed smooth cutoffs, with all HBody bounds.
The order is the coerced infinity of NatInfinity, exactly as in HBody/MajBodyIn. -/
def Cutoffs (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ) : Prop :=
  0 < ηm ∧ 0 < ψm ∧ 4 < T0 ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0 ∧
  HasCompactSupport η0 ∧
  (∀ t : ℝ, (t < 1 ∨ 4 < t) → η0 t = 0) ∧
  (∀ t : ℝ, 0 ≤ η0 t ∧ |η0 t| ≤ ηm) ∧
  (∀ (n : ℕ) (t : ℝ), 2 ≤ t → t ≤ (2 : ℝ) ^ n →
    ∑ j ∈ Finset.range n, η0 (t / (2 : ℝ) ^ j) = 1) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
  (∀ t : ℝ, |ψ t| ≤ ψm) ∧
  (∀ t : ℝ, T0 < |t| → ψ t = 0) ∧
  (∀ t : ℝ, |t| ≤ 4 → ψ t = 1)

/-- Line 881, reduction (1): existence, not an assumed cutoff. -/
def PartUnity : Prop :=
  ∃ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0

/-- Lines 821-826, used at 881 and 1037. Follows the sharp statement of
MajArcs n31 AdmSupport, with the original ArcsAL.Adm. -/
def AdmBasic : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- Lines 837-845 (U1,U2,U5): precisely the four band premises in EngineBody. -/
def Bands (c Cflat θ x : ℝ) (X : Data) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
  (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- Line 881 and (U2), reduction (2). A concrete finite range and its contributing
subset; RootHyp is on X with only J replaced. Count is a real inequality. -/
def ScaleFit : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat ηm x : ℝ)
    (η0 ψ : ℝ → ℝ) (X : Data) (hX : X.K = K0),
    2 ≤ c → 0 < κ → 0 < θ → 1 ≤ Cflat → 2 ≤ Real.log x →
    (∀ t : ℝ, |η0 t| ≤ ηm) →
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → η0 t = 0) →
    Bands c Cflat θ x X →
    let L := Real.log x
    let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
    let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
    let scales : Finset ℕ := (Finset.range n).filter
      (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
    (∀ a : Tup X, 2 ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ (2 : ℝ) ^ n) ∧
    (∀ j : ℕ, j ∈ scales ↔ ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0) ∧
    (scales.card : ℝ) ≤ 2 * K0 * L ^ θ + 2 ∧
    (∀ j ∈ scales,
      let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
      RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm L ψ X' hX k)

/-- Line 881, the exact finite dyadic split. No positivity assumption on h is
needed here: each block uses the same integer quotient as EngSum. -/
def DyadicSplit : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) (η0 : ℝ → ℝ) (n : ℕ),
    (∀ a : Tup X, 2 ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ (2 : ℝ) ^ n) →
    (∀ t : ℝ, 2 ≤ t → t ≤ (2 : ℝ) ^ n →
      ∑ j ∈ Finset.range n, η0 (t / (2 : ℝ) ^ j) = 1) →
    let scales : Finset ℕ := (Finset.range n).filter
      (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
    let T : ℕ → ℂ := fun j =>
      ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
            γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
    EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j

/-- Lines 881-883, reduction (3). The block and S use exactly EngSum/QXi's
signed integer Icc ranges. Summability and the h-support bound are conclusions.
The explicit positivity premise is discharged from AdmBasic and large x in Assembly. -/
def CauchyStep : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ),
    0 < M → 0 < N → 0 < k.Y → (|ν| : ℝ) ≤ M * N →
    (∀ i : Fin X.K, Vb X i ≠ 0) →
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0) →
    (∀ h : ℤ, ‖γ h‖ ≤ 1) →
    (∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν) →
    let S : ℤ → ℂ := fun h =>
      ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0
    let T : ℂ :=
      ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
            γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
    (Function.support S).Finite ∧
    (∀ h : ℤ, S h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y) ∧
    Summable (fun h : ℤ => γ h * S h) ∧
    Summable (fun h : {h : ℤ // 0 < h} => ‖S h‖ ^ 2) ∧
    T = ∑' h : ℤ, γ h * S h ∧
    (((∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β ∧
    ‖T‖ ^ 2 ≤ (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) *
      ‖QXi X k ν M N ξ α β‖

/-- Lines 881,1037,1039,1081, reduction (1),(4): combined estimate with explicit
K0 and constant order. E0/A0/K0 conditions are conclusions, not extra assumptions.
v0,v1 and Cflat0 precede Cflat and nu. Ch,x0 follow nu and are uniform in all data.
The upper and lower V bounds needed by the final sum are returned as conclusions. -/
def QEstimate : Prop :=
  ∀ (c κ θ C D cX : ℝ),
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    let F : ℝ := 2 * D + 2
    let E0 : ℝ := F + 2 * C + 1
    let A0 : ℝ := E0 + 2
    let K0 : ℕ := max 1 ⌈(2 * E0 + 2) / κ⌉₊
    ∃ hK0 : 1 ≤ K0,
      0 < E0 ∧ 1 ≤ A0 ∧ E0 + 1 < A0 ∧ 2 * E0 + 2 ≤ κ * K0 ∧
      ∀ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0 →
        ∃ v0 v1 : ℝ, 0 < v0 ∧ 0 < v1 ∧
        ∃ Cflat0 : ℝ, 1 ≤ Cflat0 ∧ 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat0 ∧
        ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
          ∃ Ch x0 : ℝ, 0 ≤ Ch ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
              (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
              RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm (Real.log x) ψ X hX k →
              k.η = η0 → X.J = ⌊Real.log x ^ κ⌋₊ →
              x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
              (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
                ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) →
                  ¬ (p : ℤ) ∣ s) →
              (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
              (∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1) ∧
              ‖QXi X k ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-F)

/-- Lines 881,1037,1039,1081: the two audited halves and U1 imply QEstimate.
Only AdmBasic is an intermediate premise; PartUnity supplies Cutoffs at assembly. -/
def QBound : Prop := AdmBasic → EngineHead.HBody → MajBodyIn → VIn → QEstimate

/-- Lines 829-835,881-883, reduction (5): the finite dyadic sum and Cauchy close
the target from QEstimate. The three analytic inputs enter through QBound. -/
def Assembly : Prop :=
  PartUnity → AdmBasic → ScaleFit → DyadicSplit → CauchyStep → QEstimate → EngineBody

/-- Lines 829-835: non-vacuity at every K0. The conjunction repeats the data
hypotheses of EngineBody verbatim and in the same order, followed by nonzero alpha,beta.
The bounded gamma and xi are witnesses too, rather than omitted premises. -/
def EngLive : Prop :=
  ∀ (K0 : ℕ) (c κ θ C cX Cflat : ℝ),
    1 ≤ K0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
    0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        (∀ h : ℤ, ‖γ h‖ ≤ 1) ∧ (∀ p : ℕ, ‖ξ p‖ ≤ 1) ∧
        Adm x κ M α ∧
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) ∧
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) ∧
        (∃ m : ℤ, α m ≠ 0) ∧ (∃ s : ℤ, β s ≠ 0)

end EngineAsm.Plan

-- 原模块 AdmBasic851

/-! A direct proof from the frozen admissibility definition; no analytic input. -/
namespace AdmBasic851

open Complex

/-- The support and norm conclusions hold without a separate positivity hypothesis on M. -/
theorem admBasic (x κ M : ℝ) (α : ℤ → ℂ) (hα : ArcsAL.Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  rcases hα with ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg0, hformula⟩
  have hM : 0 ≤ M := by linarith
  constructor
  · intro m hm
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hw.1, hw.2.trans hM2⟩
    · have hz : α m = 0 := by rw [hformula m, ite_eq_right hw]
      exact (hm hz).elim
  · intro m
    rw [hformula m]
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [ite_eq_left hw]
      have hm : 0 < (m : ℝ) := lt_of_le_of_lt (hM.trans hM1) hw.1
      have hphase : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm]
        simp
      have hmob : ‖((ArithmeticFunction.moebius
          (ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        have hh := ArithmeticFunction.abs_moebius_le_one
          (n := ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)
        rw [Complex.norm_intCast]
        exact_mod_cast hh
      split_ifs
      · simp only [mul_one, norm_mul, hphase, one_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hg0 _)).trans hmob
      · simp
    · rw [ite_eq_right hw]
      simp

end AdmBasic851

-- 原模块 AdmGate863

/-! Adapter for n45, the paper lines 821-826.
AdmBasic851 is unchanged. The frozen interface is definitionally its statement.
-/

namespace EngineAsm.Gate863

theorem admBasic : EngineAsm.Plan.AdmBasic := AdmBasic851.admBasic

end EngineAsm.Gate863

-- 原模块 AssemblyCert866

namespace EngineAsm.AssemblyCert866

theorem block_regroup (M N Y P Q R : Real) (hY : Not (Y = 0)) :
    (5 * M * N / Y) * P * (Q * (Y * M * N) * R) =
      5 * Q * P * (M * N)^2 * R := by
  field_simp [hY]

theorem half_twice (F : Real) : -F / 2 + -F / 2 = -F := by ring

theorem final_exponent (D : Real) : 1 - (2 * D + 2) / 2 = -D := by ring

theorem final_constant (K : Real) : 2 * (K + 1) + 1 = 2 * K + 3 := by ring

end EngineAsm.AssemblyCert866

-- 原模块 AsmSum855

/-! Local-only final arithmetic, the paper 1039; assembly step (5). -/
namespace Asm855

/-- The last exponent comparison has a half power to spare, uniformly in real D. -/
theorem final_power (L D F : ℝ) (hL : 1 ≤ L) (hF : F = 2 * D + 2) :
    L ^ ((1 : ℝ)/2 - F/2) ≤ L ^ (-D) := by
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hexp : (1 : Real)/2 - F/2 = -D - 1/2 := by rw [hF]; ring
  rw [hexp]
  linarith

/-- F=2D+2 allows theta<=1, uniformly in real D. -/
theorem sum_bound {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N L θ D F K cX x : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hcX : 0 ≤ cX) (hx : 0 ≤ x)
    (hL : 1 ≤ L) (hθ : θ ≤ 1) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * K * L ^ θ + 1)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * L ^ (-F/2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * K + 1) * B * cX) * x * L ^ (-D) := by
  have hLp : 0 < L := by linarith
  have hpow : 0 ≤ L ^ (-F/2) := (Real.rpow_pos_of_pos hLp _).le
  have htheta : L ^ θ ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL hθ
  have hcnt : (S.card : ℝ) ≤ (2 * K + 1) * L := by
    nlinarith [mul_le_mul_of_nonneg_left htheta (show 0 ≤ 2 * K by positivity)]
  have hcx : 0 ≤ cX * x := mul_nonneg hcX hx
  have hper : ∀ j ∈ S, ‖T j‖ ≤ B * (cX * x) * L ^ (-F/2) := by
    intro j hj
    apply (hT j hj).trans
    calc
      B * M * N * L ^ (-F/2) = (B * (M * N)) * L ^ (-F/2) := by ring
      _ ≤ (B * (cX * x)) * L ^ (-F/2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hB) hpow
  have hc : 0 ≤ B * (cX * x) * L ^ (-F/2) := by positivity
  calc
    ‖∑ j ∈ S, T j‖ ≤ ∑ j ∈ S, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, B * (cX * x) * L ^ (-F/2) := Finset.sum_le_sum hper
    _ = (S.card : ℝ) * (B * (cX * x) * L ^ (-F/2)) := by simp
    _ ≤ ((2 * K + 1) * L) *
        (B * (cX * x) * L ^ (-F/2)) := mul_le_mul_of_nonneg_right hcnt hc
    _ = (((2 * K + 1) * B * cX) * x) * L ^ (1 - F/2) := by
      rw [sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_one]
      ring
    _ = (((2 * K + 1) * B * cX) * x) * L ^ (-D) := by
      have hexp : (1 : ℝ) - F/2 = -D := by rw [hF]; ring
      rw [hexp]

/-- The requested log-x form, with natural K0 and theta<1/2. -/
theorem log_sum_bound {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N θ D F cX x : ℝ) (K0 : ℕ)
    (hB : 0 ≤ B) (hcX : 0 ≤ cX) (hx : 0 ≤ x)
    (hL : 1 ≤ Real.log x) (hθ : θ < (1 : ℝ)/2) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * (K0 : ℝ) * Real.log x ^ θ + 1)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * Real.log x ^ (-F/2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * (K0 : ℝ) + 1) * B * cX) * x * Real.log x ^ (-D) := by
  exact sum_bound S T B M N (Real.log x) θ D F K0 cX x hB
    (Nat.cast_nonneg K0) hcX hx hL (by linarith) hF hcard hMN hT

end Asm855

-- 原模块 AssemblyHelpers866

namespace EngineAsm.AssemblyHelpers866
open Filter

/-- An eventual threshold selected after nu, independent of all data. -/
theorem large_threshold (ν : ℤ) : ∃ t : ℝ, ∀ x : ℝ, t ≤ x →
    0 < x ∧ 2 ≤ Real.log x ∧ |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
  have he := (tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).eventually_ge_atTop
    (|(ν : ℝ)| + 1)
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 he
  refine ⟨max (Real.exp 2) t, ?_⟩
  intro x hx
  have hexp : Real.exp 2 ≤ x := (le_max_left _ _).trans hx
  have hxp : 0 < x := (Real.exp_pos 2).trans_le hexp
  exact ⟨hxp, (Real.le_log_iff_exp_le hxp).2 hexp,
    ht x ((le_max_right _ _).trans hx)⟩

/-- A simple sufficient threshold; the strict conclusion gives room at both signs of nu. -/
theorem mn_large (a M N : ℝ) (ha : 0 ≤ a) (hM : a + 1 ≤ M) (hN : a + 1 ≤ N) :
    0 < M ∧ 0 < N ∧ a < M * N := by
  have hMp : 0 < M := by linarith
  have hNp : 0 < N := by linarith
  refine ⟨hMp, hNp, ?_⟩
  calc
    a < M := by linarith
    _ = M * 1 := by ring
    _ ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) hMp.le

/-- No finite-window hypothesis is needed: strict coefficient support is sufficient. -/
theorem support_pos (ν m k : ℤ) (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hν : |(ν : ℝ)| ≤ M * N) (hm : M < (m : ℝ)) (hk : N < (k : ℝ)) :
    0 < m * k + ν := by
  have hmk : M * N < (m : ℝ) * (k : ℝ) :=
    (mul_lt_mul_of_pos_right hm hN).trans
      (mul_lt_mul_of_pos_left hk (hM.trans hm))
  have hreal : (0 : ℝ) < (m : ℝ) * (k : ℝ) + (ν : ℝ) := by
    linarith [neg_abs_le (ν : ℝ)]
  exact_mod_cast hreal

/-- Cauchy and the Q estimate give one block bound with a constant uniform in Y. -/
theorem block_norm (z : ℂ) (M N Y P Q q L F v1 : ℝ) (K : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hL : 0 < L)
    (hVP : P ≤ (v1 ^ 2) ^ K)
    (hsq : ‖z‖ ^ 2 ≤ (5 * M * N / Y) * P * q)
    (hq : q ≤ Q * (Y * M * N) * L ^ (-F)) :
    ‖z‖ ≤ Real.sqrt (5 * Q * (v1 ^ 2) ^ K) * M * N * L ^ (-F / 2) := by
  have hs : ‖z‖ ^ 2 ≤ 5 * Q * P * (M * N) ^ 2 * L ^ (-F) := by
    calc
      _ ≤ (5 * M * N / Y) * P * q := hsq
      _ ≤ (5 * M * N / Y) * P * (Q * (Y * M * N) * L ^ (-F)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := AssemblyCert866.block_regroup M N Y P Q (L ^ (-F)) hY.ne'
  have hs' : ‖z‖ ^ 2 ≤ 5 * Q * (v1 ^ 2) ^ K * (M * N) ^ 2 * L ^ (-F) := by
    apply hs.trans
    gcongr
  have hB : (Real.sqrt (5 * Q * (v1 ^ 2) ^ K)) ^ 2 = 5 * Q * (v1 ^ 2) ^ K :=
    Real.sq_sqrt (by positivity)
  have hpow : (L ^ (-F / 2)) ^ 2 = L ^ (-F) := by
    rw [sq, ← Real.rpow_add hL, AssemblyCert866.half_twice]
  apply (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp
  calc
    ‖z‖ ^ 2 ≤ 5 * Q * (v1 ^ 2) ^ K * (M * N) ^ 2 * L ^ (-F) := hs'
    _ = (Real.sqrt (5 * Q * (v1 ^ 2) ^ K) * M * N * L ^ (-F / 2)) ^ 2 := by
      simp only [mul_pow]
      rw [hB, hpow]
      ring

/-- Adapter from the frozen +2 scale count to the unchanged Asm855 sum lemma.
Using K+1/2 yields the exact coefficient 2K+2. -/
theorem sum_bound_two {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N L θ D F cX x : ℝ) (K : ℕ)
    (hB : 0 ≤ B) (hcX : 0 ≤ cX) (hx : 0 ≤ x) (hL : 1 ≤ L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * K * L ^ θ + 2)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * L ^ (-F / 2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * (K : ℝ) + 2) * B * cX) * x * L ^ (-D) := by
  have hcnt : (S.card : ℝ) ≤ 2 * ((K : ℝ) + 1 / 2) * L ^ θ + 1 := by
    nlinarith [Real.one_le_rpow hL hθ0]
  have h := Asm855.sum_bound S T B M N L θ D F ((K : ℝ) + 1 / 2) cX x
    hB (by positivity) hcX hx hL hθ1 hF hcnt hMN hT
  convert! h using 1; ring

end EngineAsm.AssemblyHelpers866

-- 原模块 AssemblyProof866

namespace EngineAsm.AssemblyProof866
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open EngineAsm.Plan
open Classical

/-- Local proof of the exact frozen Assembly, the paper 829-835,881-883. -/
theorem assembly : Assembly := by
  intro hPart hAdm hFit hSplit hCS hQ c κ θ C D cX hc hκ hθ hgap hC hD hcX
  let F : ℝ := 2 * D + 2
  let E0 : ℝ := F + 2 * C + 1
  let A0 : ℝ := E0 + 2
  let K0 : ℕ := max 1 ⌈(2 * E0 + 2) / κ⌉₊
  obtain ⟨hK0, hE, hA, hEA, hκK, hcut⟩ := hQ c κ θ C D cX hc hκ hθ hgap hC hD hcX
  obtain ⟨η0, ψ, ηm, ψm, T0, hcutoff⟩ := hPart
  obtain ⟨v0, v1, hv0, hv1, Cflat0, hC0, hClarge, hafter⟩ :=
    hcut η0 ψ ηm ψm T0 hcutoff
  refine ⟨K0, hK0, Cflat0, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨Qch, Qx0, hQch, hQx0, hbound⟩ := hafter Cflat hCf ν hν
  let B := Real.sqrt (5 * Qch * (v1 ^ 2) ^ K0)
  let Ch := (2 * (K0 : ℝ) + 2) * B * cX
  obtain ⟨xlarge, hlarge⟩ : ∃ t : ℝ, ∀ x : ℝ, t ≤ x →
      0 < x ∧ 2 ≤ Real.log x ∧ |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
    exact AssemblyHelpers866.large_threshold ν
  refine ⟨Ch, max Qx0 xlarge, ?_⟩
  intro x hx X hX M N γ ξ α β hb hs hlo hhi hM hN hMN hγ hξ hα hβ hβnorm
  have hxQ : Qx0 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxp, hL, hr⟩ := hlarge x ((le_max_right _ _).trans hx)
  let L := Real.log x
  let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
  have hbands : Bands c Cflat θ x X := ⟨hb, hs, hlo, hhi⟩
  have hηbd : ∀ t : ℝ, |η0 t| ≤ ηm := fun t => hcutoff.2.2.2.2.2.2.1 t |>.2
  have hηsupp : ∀ t : ℝ, t < 1 ∨ 4 < t → η0 t = 0 := hcutoff.2.2.2.2.2.1
  let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
  let scales : Finset ℕ := (Finset.range n).filter
    (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
  obtain ⟨hav, hscales, hcard, hroot⟩ := hFit K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX
    hc hκ hθ (hC0.trans hCf) hL hηbd hηsupp hbands
  let T : ℕ → ℂ := fun j =>
    ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
          γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
  have hdecomp : EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j :=
    hSplit X ν M N γ ξ α β η0 n hav (hcutoff.2.2.2.2.2.2.2.1 n)
  obtain ⟨hMp, hNp, habslt⟩ := AssemblyHelpers866.mn_large |(ν : ℝ)| M N
    (abs_nonneg _) (hr.trans hM) (hr.trans hN)
  have habs : |(ν : ℝ)| ≤ M * N := habslt.le
  have hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν := by
    intro m _ kk _ hm hk
    exact AssemblyHelpers866.support_pos ν m kk M N hMp hNp habs
      ((hAdm x κ M α hα).1 m hm).1 (hβ kk hk).1
  have hT : ∀ j ∈ scales, ‖T j‖ ≤ B * M * N * L ^ (-F / 2) := by
    intro j hj
    let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
    obtain ⟨hV, hQest⟩ := hbound x hxQ X' hX k M N ξ α β (hroot j hj)
      rfl rfl hM hN hMN hξ hα hβ hβnorm
    have hVnz : ∀ i : Fin X'.K, Vb X' i ≠ 0 := by
      intro i
      exact ne_of_gt (hv0.trans_le (hV i).1)
    have hsq := (hCS X' k ν M N γ ξ α β hMp hNp (by dsimp [k]; positivity)
      habs hVnz hηsupp hγ hpos).2.2.2.2.2.2
    change ‖T j‖ ^ 2 ≤ _ at hsq
    have hVP : (∏ i : Fin X'.K, Vb X' i ^ 2) ≤ (v1 ^ 2) ^ K0 := by
      calc
        _ ≤ ∏ _i : Fin X'.K, v1 ^ 2 := by
          apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
          intro i _
          exact (sq_le_sq₀ (hv0.trans_le (hV i).1).le hv1.le).2 (hV i).2
        _ = _ := by simp [X', hX]
    exact AssemblyHelpers866.block_norm (T j) M N k.Y (∏ i : Fin X'.K, Vb X' i ^ 2)
      Qch ‖QXi X' k ν M N ξ α β‖ L F v1 K0 hMp hNp (by dsimp [k]; positivity)
      (by positivity) hQch (by dsimp [L]; linarith) hVP hsq hQest
  rw [hdecomp]
  exact AssemblyHelpers866.sum_bound_two scales T B M N L θ D F cX x K0
    (Real.sqrt_nonneg _) hcX.le hxp.le (by dsimp [L]; linarith) hθ.le (by linarith)
    rfl hcard hMN hT
end EngineAsm.AssemblyProof866

-- 原模块 Cauchy852

/-!
# unit: local feasibility of `EngineAsm.Plan.CauchyStep` (the paper lines 881-883)

Fresh namespace `Cauchy852`. The only import is the frozen `EngAsmPlan` (sha256 1df57d7e...),
whose closure is the original 26-file chain under `EngAsmDefs` (sha256 35dc70961a6b83d0).
No frozen definition is restated: `Sf`, `Tf`, `Af`, `cf`, `Hs` below are helper abbreviations
that are definitionally the `let`s of `CauchyStep`.
-/

namespace Cauchy852

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open ComplexConjugate
open Classical

/-! ## Helpers -/

/-- Every tuple product is positive: each coordinate is a prime of its band. -/
theorem aval_pos (X : Data) (a : Tup X) : 0 < aval a := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h2 := (a i).2
  unfold P at h2
  exact (Finset.mem_filter.1 h2).2.pos

theorem aval_int_pos (X : Data) (a : Tup X) : (0 : ℤ) < ((aval a : ℕ) : ℤ) := by
  exact_mod_cast aval_pos X a

theorem aval_int_ne (X : Data) (a : Tup X) : ((aval a : ℕ) : ℤ) ≠ 0 :=
  (aval_int_pos X a).ne'

/-- The `S_Y(h)` of `CauchyStep` (the same text as its `let S`). -/
noncomputable def Sf (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (h : ℤ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0

/-- The `T_Y` of `CauchyStep` (the same text as its `let T`). -/
noncomputable def Tf (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
        γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0

/-- The inner `(m, kk)` sum of `S_Y(h)` at a fixed tuple. -/
noncomputable def Af (X : Data) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a : Tup X) (h : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0

/-- The weight `ξ(a) η(a/Y)` of a tuple. -/
noncomputable def cf (X : Data) (k : Kern) (ξ : ℕ → ℂ) (a : Tup X) : ℂ :=
  sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ)

theorem Sf_eq (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (h : ℤ) :
    Sf X k ν M N ξ α β h = ∑ a : Tup X, cf X k ξ a * Af X ν M N α β a h := rfl

/-- All quotients `(m kk + ν)/a`: a finite set containing every `h` that can occur. -/
noncomputable def Hs (X : Data) (ν : ℤ) (M N : ℝ) : Finset ℤ :=
  ((Finset.univ : Finset (Tup X)) ×ˢ
      (Finset.Icc (1 : ℤ) ⌊2 * M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2 * N⌋)).image
    (fun p => (p.2.1 * p.2.2 + ν) / ((aval p.1 : ℕ) : ℤ))

theorem mem_Hs {X : Data} {ν : ℤ} {M N : ℝ} (a : Tup X) {m kk h : ℤ}
    (hm : m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋) (hk : kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋)
    (he : m * kk + ν = ((aval a : ℕ) : ℤ) * h) : h ∈ Hs X ν M N := by
  unfold Hs
  rw [Finset.mem_image]
  refine ⟨(a, m, kk), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hm, hk⟩
  · show (m * kk + ν) / ((aval a : ℕ) : ℤ) = h
    rw [he, Int.mul_ediv_cancel_left _ (aval_int_ne X a)]

theorem Sf_eq_zero_of_not_mem {X : Data} {k : Kern} {ν : ℤ} {M N : ℝ} {ξ : ℕ → ℂ}
    {α β : ℤ → ℂ} {h : ℤ} (hh : h ∉ Hs X ν M N) : Sf X k ν M N ξ α β h = 0 := by
  rw [Sf_eq]
  apply Finset.sum_eq_zero
  intro a _
  have : Af X ν M N α β a h = 0 := by
    unfold Af
    apply Finset.sum_eq_zero
    intro m hm
    apply Finset.sum_eq_zero
    intro kk hk
    rw [ite_eq_right]
    intro he
    exact hh (mem_Hs a hm hk he)
  rw [this, mul_zero]

/-! ## Moving one finite sum inside several others -/

theorem swap4 {ι κ μ ρ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ρ)
    (f : ι → κ → μ → ρ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, f i j l q =
      ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ i ∈ s, f i j l q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

theorem swap5 {ι κ μ ρ τ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ρ)
    (w : Finset τ) (f : ι → κ → μ → ρ → τ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ p ∈ w, f i j l q p =
      ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ p ∈ w, ∑ i ∈ s, f i j l q p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

/-! ## The linear identity: `T = ∑_h γ(h) S(h)` -/

theorem T_eq_sum (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) :
    Tf X k ν M N γ ξ α β = ∑ h ∈ Hs X ν M N, γ h * Sf X k ν M N ξ α β h := by
  unfold Tf Sf
  simp only [Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun kk hk => ?_
  by_cases hd : ((aval a : ℕ) : ℤ) ∣ m * kk + ν
  · rw [ite_eq_left hd, Finset.sum_eq_single ((m * kk + ν) / ((aval a : ℕ) : ℤ))]
    · rw [ite_eq_left (Int.mul_ediv_cancel' hd).symm]
      ring
    · intro h _ hne
      rw [ite_eq_right, mul_zero, mul_zero]
      intro he
      apply hne
      rw [he, Int.mul_ediv_cancel_left _ (aval_int_ne X a)]
    · intro hn
      exact absurd (mem_Hs a hm hk (Int.mul_ediv_cancel' hd).symm) hn
  · rw [ite_eq_right hd, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro h _
    rw [ite_eq_right, mul_zero, mul_zero]
    intro he
    exact hd ⟨h, he⟩

/-! ## The quadratic identity at fixed `(a, b)` -/

theorem L_ab (a b : ℕ) (ha : 0 < a) (ν : ℤ) (Im In H : Finset ℤ)
    (hH : ∀ m ∈ Im, ∀ kk ∈ In, ∀ h : ℤ, m * kk + ν = (a : ℤ) * h → h ∈ H)
    (α β : ℤ → ℂ) :
    ∑ h ∈ H.filter (fun h => 0 < h),
      (∑ m ∈ Im, ∑ kk ∈ In, if m * kk + ν = (a : ℤ) * h then α m * β kk else 0) *
      conj (∑ r ∈ Im, ∑ s ∈ In, if r * s + ν = (b : ℤ) * h then α r * β s else 0)
    = ∑ m ∈ Im, ∑ kk ∈ In, ∑ r ∈ Im, ∑ s ∈ In,
        if rawQ ν a b m kk r s then α m * conj (α r) * β kk * conj (β s) else 0 := by
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [swap5]
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun kk hk => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hq : rawQ ν a b m kk r s
  · obtain ⟨h0, h0pos, e1, e2⟩ := hq
    rw [ite_eq_left ⟨h0, h0pos, e1, e2⟩, Finset.sum_eq_single h0]
    · rw [ite_eq_left e1, ite_eq_left e2, map_mul]
      ring
    · intro h _ hne
      rw [ite_eq_right, zero_mul]
      intro he
      apply hne
      exact mul_left_cancel₀ ha' (he.symm.trans e1)
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_filter]
      exact ⟨hH m hm kk hk h0 e1, h0pos⟩
  · rw [ite_eq_right hq]
    apply Finset.sum_eq_zero
    intro h hh
    rw [Finset.mem_filter] at hh
    by_cases e1 : m * kk + ν = (a : ℤ) * h
    · by_cases e2 : r * s + ν = (b : ℤ) * h
      · exact absurd ⟨h, hh.2, e1, e2⟩ hq
      · rw [ite_eq_right e2, map_zero, mul_zero]
    · rw [ite_eq_right e1, zero_mul]

/-! ## The quadratic identity: `∑_{h>0} S(h) conj S(h) = ∑_{a,b} ...` -/

theorem quad (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    ∑ h ∈ (Hs X ν M N).filter (fun h => 0 < h),
        Sf X k ν M N ξ α β h * conj (Sf X k ν M N ξ α β h) =
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0 := by
  have e1 : ∀ h, Sf X k ν M N ξ α β h * conj (Sf X k ν M N ξ α β h) =
      ∑ a : Tup X, ∑ b : Tup X, (cf X k ξ a * conj (cf X k ξ b)) *
        (Af X ν M N α β a h * conj (Af X ν M N α β b h)) := by
    intro h
    rw [Sf_eq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl fun h _ => e1 h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  have hL := L_ab (aval a) (aval b) (aval_pos X a) ν (Finset.Icc (1 : ℤ) ⌊2 * M⌋)
    (Finset.Icc (1 : ℤ) ⌊2 * N⌋) (Hs X ν M N)
    (fun m hm kk hk h he => mem_Hs a hm hk he) α β
  unfold Af
  rw [hL]
  congr 1
  unfold cf
  rw [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-! ## The support of `S` -/

theorem support_bound {X : Data} {k : Kern} {ν : ℤ} {M N : ℝ} {ξ : ℕ → ℂ} {α β : ℤ → ℂ}
    (hY : 0 < k.Y) (hη : ∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0)
    (hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν)
    (h : ℤ) (hS : Sf X k ν M N ξ α β h ≠ 0) :
    0 < h ∧ (h : ℝ) * k.Y ≤ 4 * M * N + ν := by
  rw [Sf_eq] at hS
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hηa : k.η ((aval a : ℝ) / k.Y) ≠ 0 := by
    intro h0
    apply ha
    unfold cf
    rw [h0]
    simp
  have hA : Af X ν M N α β a h ≠ 0 := right_ne_zero_of_mul ha
  unfold Af at hA
  obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  obtain ⟨kk, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  have he : m * kk + ν = ((aval a : ℕ) : ℤ) * h := by
    by_contra hne
    rw [ite_eq_right hne] at hk'
    exact hk' rfl
  rw [ite_eq_left he] at hk'
  have hp := hpos m hm kk hk (left_ne_zero_of_mul hk') (right_ne_zero_of_mul hk')
  have hApos := aval_int_pos X a
  have hhpos : 0 < h := by
    rw [he] at hp
    exact pos_of_mul_pos_right hp hApos.le
  refine ⟨hhpos, ?_⟩
  have hge : 1 ≤ (aval a : ℝ) / k.Y := by
    by_contra hlt
    push Not at hlt
    exact hηa (hη _ (Or.inl hlt))
  have hYa : k.Y ≤ (aval a : ℝ) := by
    rwa [le_div_iff₀ hY, one_mul] at hge
  have hm1 := Finset.mem_Icc.1 hm
  have hk1 := Finset.mem_Icc.1 hk
  have hmR : (m : ℝ) ≤ 2 * M := le_trans (Int.cast_le.2 hm1.2) (Int.floor_le _)
  have hkR : (kk : ℝ) ≤ 2 * N := le_trans (Int.cast_le.2 hk1.2) (Int.floor_le _)
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1.1
  have hk0 : (1 : ℝ) ≤ kk := by exact_mod_cast hk1.1
  have heR : (m : ℝ) * kk + ν = (aval a : ℝ) * h := by exact_mod_cast he
  have hh1 : (0 : ℝ) < h := by exact_mod_cast hhpos
  have hmk : (m : ℝ) * kk ≤ 2 * M * (2 * N) :=
    mul_le_mul hmR hkR (by linarith) (by linarith)
  calc (h : ℝ) * k.Y ≤ (h : ℝ) * (aval a : ℝ) := mul_le_mul_of_nonneg_left hYa hh1.le
    _ = (m : ℝ) * kk + ν := by rw [heR]; ring
    _ ≤ 4 * M * N + ν := by linarith

/-! ## The main theorem, stated with the helper names -/

theorem main (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < k.Y) (hν : (|ν| : ℝ) ≤ M * N)
    (hV : ∀ i : Fin X.K, Vb X i ≠ 0)
    (hη : ∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1)
    (hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν) :
    (Function.support (Sf X k ν M N ξ α β)).Finite ∧
    (∀ h : ℤ, Sf X k ν M N ξ α β h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y) ∧
    Summable (fun h : ℤ => γ h * Sf X k ν M N ξ α β h) ∧
    Summable (fun h : {h : ℤ // 0 < h} => ‖Sf X k ν M N ξ α β h‖ ^ 2) ∧
    Tf X k ν M N γ ξ α β = ∑' h : ℤ, γ h * Sf X k ν M N ξ α β h ∧
    (((∑' h : {h : ℤ // 0 < h}, ‖Sf X k ν M N ξ α β h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β ∧
    ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) *
      ‖QXi X k ν M N ξ α β‖ := by
  set S := Sf X k ν M N ξ α β with hSdef
  set H := Hs X ν M N with hHdef
  have hSH : ∀ h, h ∉ H → S h = 0 := fun h hh => Sf_eq_zero_of_not_mem hh
  have hνle : (ν : ℝ) ≤ (|ν| : ℝ) := by
    have := le_abs_self (ν : ℝ)
    simpa using this
  -- (2) the support of S
  have h2 : ∀ h : ℤ, S h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y := by
    intro h hS
    obtain ⟨hp, hle⟩ := support_bound hY hη hpos h hS
    refine ⟨hp, ?_⟩
    rw [le_div_iff₀ hY]
    linarith
  -- (1) finiteness
  have h1 : (Function.support S).Finite := by
    apply (Finset.finite_toSet H).subset
    intro h hh
    by_contra hn
    exact hh (hSH h hn)
  -- (3) summability of γ S
  have h3 : Summable (fun h : ℤ => γ h * S h) := by
    apply summable_of_ne_finset_zero (s := H)
    intro h hh
    rw [hSH h hh, mul_zero]
  -- (4) summability of ‖S‖² on h > 0
  have h4 : Summable (fun h : {h : ℤ // 0 < h} => ‖S h‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := H.subtype (fun h => 0 < h))
    intro h hh
    rw [Finset.mem_subtype] at hh
    rw [hSH h hh, norm_zero]
    ring
  -- (5) T as a sum over h
  have h5 : Tf X k ν M N γ ξ α β = ∑' h : ℤ, γ h * S h := by
    rw [tsum_eq_sum (s := H) (fun h hh => by rw [hSH h hh, mul_zero])]
    exact T_eq_sum X k ν M N γ ξ α β
  -- (6) the exact identity
  have hR : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 =
      ∑ h ∈ H.filter (fun h => 0 < h), ‖S h‖ ^ 2 := by
    rw [tsum_eq_sum (s := H.subtype (fun h => 0 < h)) (fun h hh => by
      rw [Finset.mem_subtype] at hh
      rw [hSH h hh, norm_zero]
      ring)]
    exact Finset.sum_subtype_eq_sum_filter (fun h => ‖S h‖ ^ 2)
  have hP0 : ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (hV i)
  have h6 : (((∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β := by
    rw [hR]
    unfold QXi
    rw [mul_inv_cancel_left₀ hP0, ← quad X k ν M N ξ α β]
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Complex.mul_conj']
  -- (7) the inequality
  set z : ℝ := (4 * M * N + (|ν| : ℝ)) / k.Y with hzdef
  set I : Finset ℤ := Finset.Icc (1 : ℤ) ⌊z⌋ with hIdef
  have hSI : ∀ h, h ∉ I → S h = 0 := by
    intro h hh
    by_contra hne
    obtain ⟨hp, hle⟩ := h2 h hne
    apply hh
    rw [Finset.mem_Icc]
    exact ⟨hp, Int.le_floor.2 hle⟩
  have hT : Tf X k ν M N γ ξ α β = ∑ h ∈ I, γ h * S h := by
    rw [h5, tsum_eq_sum (s := I) (fun h hh => by rw [hSI h hh, mul_zero])]
  have hR' : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 = ∑ h ∈ I, ‖S h‖ ^ 2 := by
    rw [tsum_eq_sum (s := I.subtype (fun h => 0 < h)) (fun h hh => by
      rw [Finset.mem_subtype] at hh
      rw [hSI h hh, norm_zero]
      ring)]
    refine (Finset.sum_subtype_eq_sum_filter (fun h => ‖S h‖ ^ 2)).trans ?_
    rw [Finset.filter_true_of_mem]
    intro h hh
    have := (Finset.mem_Icc.1 hh).1
    omega
  have hRnn : 0 ≤ ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 :=
    tsum_nonneg fun h => sq_nonneg _
  have hPnn : 0 ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) :=
    Finset.prod_nonneg fun i _ => sq_nonneg _
  have hRP : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 =
      (∏ i : Fin X.K, Vb X i ^ 2) * ‖QXi X k ν M N ξ α β‖ := by
    have := congrArg (fun w : ℂ => ‖w‖) h6
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRnn,
      Real.norm_of_nonneg hPnn] at this
    exact this
  have hCS : ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := by
    rw [hT]
    calc ‖∑ h ∈ I, γ h * S h‖ ^ 2 ≤ (∑ h ∈ I, ‖S h‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc ‖∑ h ∈ I, γ h * S h‖ ≤ ∑ h ∈ I, ‖γ h * S h‖ := norm_sum_le _ _
            _ ≤ ∑ h ∈ I, ‖S h‖ := by
              apply Finset.sum_le_sum
              intro h _
              rw [norm_mul]
              calc ‖γ h‖ * ‖S h‖ ≤ 1 * ‖S h‖ :=
                    mul_le_mul_of_nonneg_right (hγ h) (norm_nonneg _)
                _ = ‖S h‖ := one_mul _
      _ ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hz0 : 0 ≤ z := by
    rw [hzdef]
    apply div_nonneg _ hY.le
    have : (0 : ℝ) ≤ (|ν| : ℝ) := by positivity
    positivity
  have hcard : (I.card : ℝ) ≤ 5 * M * N / k.Y := by
    have hcz : (I.card : ℝ) ≤ z := by
      rw [hIdef, Int.card_Icc, add_sub_cancel_right]
      have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.2 hz0
      have hc : ((⌊z⌋.toNat : ℕ) : ℝ) = ((⌊z⌋ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
      rw [hc]
      exact Int.floor_le z
    calc (I.card : ℝ) ≤ z := hcz
      _ ≤ 5 * M * N / k.Y := by
        rw [hzdef]
        apply div_le_div_of_nonneg_right _ hY.le
        linarith
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  calc ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := hCS
    _ = (I.card : ℝ) * ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 := by rw [hR']
    _ ≤ (5 * M * N / k.Y) * ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hRnn
    _ = (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) * ‖QXi X k ν M N ξ α β‖ := by
        rw [hRP]
        ring

/-- The frozen statement `EngineAsm.Plan.CauchyStep` (the paper lines 881-883). -/
theorem cauchyStep : EngineAsm.Plan.CauchyStep := by
  intro X k ν M N γ ξ α β hM hN hY hν hV hη hγ hpos
  exact main X k ν M N γ ξ α β hM hN hY hν hV hη hγ hpos

end Cauchy852

-- 原模块 EngAsmRoot869

/-!
# EngAsmRoot869: the root composition for `EngineAsm.EngAsm` (n36)

the paper Theorem thm:engine, lines 829-835; Cauchy in h, lines 881-883;
constants line 1039 and Remark rem:order.

The theorem assumes exactly the seven frozen statements of EngAsmPlan.lean
(sha256 1df57d7e7a7551729a5e85b0611b5220ed988fa5f7708a46989155babe293031),
in the `--uses` order of the plan: n39 PartUnity, n45 AdmBasic, n48 ScaleFit,
n49 DyadicSplit, n50 CauchyStep, n58 QBound, n59 Assembly.
No lemma is proved here: QBound turns HBody, MajBodyIn, VIn (the antecedents of
EngAsm) and AdmBasic into QEstimate, and Assembly turns the six intermediates into
EngineBody. Fresh namespace; no definition is restated.
-/

namespace EngAsmRoot869

open EngineAsm

theorem engAsm (hPU : Plan.PartUnity) (hAdm : Plan.AdmBasic) (hSF : Plan.ScaleFit)
    (hDS : Plan.DyadicSplit) (hCS : Plan.CauchyStep) (hQB : Plan.QBound)
    (hAsm : Plan.Assembly) : EngineAsm.EngAsm :=
  fun hH hMaj hV => hAsm hPU hAdm hSF hDS hCS (hQB hAdm hH hMaj hV)

end EngAsmRoot869

-- 原模块 EngLiveStmt853

/-!
# Working statement shape for the non-vacuity EngLive of Engine (the paper lines 829-835)

Local feasibility file. Not frozen, not filed. Imports `EngAsmDefs` by name and restates no
definition. Only a statement; no proof.

`EngLive`: for every `K0 ≥ 1`, `c ≥ 2`, `κ, θ > 0` with `2θ + 3κ < 1`, `C ≥ 0`, `cX > 0`, `C_♭ ≥ 1` there is
`x1` such that for every `x ≥ x1` there are `X : Data` with `X.K = K0`, `M`, `N`, `γ`, `ξ`, `α`, `β`
satisfying the data hypotheses of `EngineAsm.EngineBody`, copied as text and in the same order, and
moreover `α ≠ 0`, `β ≠ 0` and every band `P_i` has a prime (so `Tup X` is nonempty).
-/

namespace EngLiveS

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex

/-- Non-vacuity of `EngineAsm.EngineBody` at general `K0` (lines 829-835). The conjuncts before the last
three are the data hypotheses of `EngineBody`, verbatim and in its order. -/
def EngLive : Prop :=
  ∀ (K0 : ℕ), 1 ≤ K0 → ∀ (c κ θ C cX Cflat : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
    0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        (∀ h : ℤ, ‖γ h‖ ≤ 1) ∧ (∀ p : ℕ, ‖ξ p‖ ≤ 1) ∧
        Adm x κ M α ∧
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) ∧
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) ∧
        (∃ m : ℤ, α m ≠ 0) ∧ (∃ s : ℤ, β s ≠ 0) ∧
        (∀ i : Fin X.K, (Dirty.P X i).Nonempty)

end EngLiveS

-- 原模块 EngLive853

/-!
# EngLive (Engine, unit; the paper lines 829-835): local proof, fresh namespace.

Instance, for given `K0, c, κ, θ, C, cX, C_♭` and `x` large, `L = log x`:
* `w_i = (8c)^i C_♭ log L` (`i = 0, ..., K0-1`; the paper's `(8c)^{i-1}` with `i` from `1`). Band `i` is
 defined as the right side of the band equation of `EngineBody`, so that equation holds by `rfl`.
* `J = 0`, `ρ = 0`, `Zz = {e1}`, `W = (0,1)`: these fields occur in no hypothesis of `EngineBody` and not in
 `EngSum`.
* `M = x^{1/2}`, `N = x^{1/3}`, `γ = 1`, `ξ = 1`.
* `α` = the indicator of a Bertrand prime `p ∈ (M, 2M]`. It is admissible with `v = 0`,
 `M1 = max(M, p-1)`, `M2 = p`, `g0 = -1`: `s(p) = 1`, `r(p) = p > U = x^{1/5}`, `μ(p) = -1`.
* `β` = the indicator of a Bertrand prime `q ∈ (N, 2N]`, and `q > N > Z = exp(L^{1-κ})`.
* Every band has a prime (Bertrand in `(e^{w_i}, 2e^{w_i}]`, as `w_i ≥ 1` and `c ≥ 2`).
"Large x" is: `x ≥ 1`, `log x ≥ e`, `c(8c)^{K0} C_♭ log L ≤ L^θ`, `x^{1/6} ≥ 1/cX`, `L^κ > 3`.
-/

namespace EngLive853

open Filter Topology Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex

/-- One position `e1`, at `ρ = 0`. -/
def onePos : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

/-- Its companion `(0, 1)`, of determinant one. -/
def oneComp : Count.CompanionChoice onePos where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

/-- `w_i = (8c)^i C_♭ log log x`. -/
noncomputable def wv (c Cflat x : ℝ) (i : ℕ) : ℝ := (8 * c) ^ i * Cflat * Real.log (Real.log x)

/-- The data: `K0` bands, band `i` the primes of `(e^{w_i}, e^{c w_i}]`. -/
noncomputable def dat (K0 : ℕ) (c Cflat x : ℝ) : Data where
  K := K0
  J := 0
  band := fun i => (Finset.range (⌊Real.exp (c * wv c Cflat x i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (wv c Cflat x i) < (p : ℝ))
  w := fun i => wv c Cflat x i
  ρ := 0
  Zz := onePos
  W := oneComp

/-- The indicator of the integer `p`. -/
noncomputable def ind (p : ℤ) : ℤ → ℂ := fun m => if m = p then 1 else 0

lemma ind_self (p : ℤ) : ind p p = 1 := ite_eq_left rfl

lemma ind_ne {p m : ℤ} (h : m ≠ p) : ind p m = 0 := ite_eq_right h

lemma norm_ind_le (p m : ℤ) : ‖ind p m‖ ≤ 1 := by
  unfold ind
  split_ifs <;> simp

/-- Bertrand's postulate for a real `M ≥ 1`: a prime in `(M, 2M]`. -/
lemma exists_prime_real (M : ℝ) (hM : 1 ≤ M) : ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℝ) ≤ 2 * M := by
  have h0 : ⌊M⌋₊ ≠ 0 := (Nat.floor_pos.mpr hM).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊M⌋₊ h0
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : M < ⌊M⌋₊ + 1 := Nat.lt_floor_add_one M
    have h2 : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hlt
    push_cast at h2
    linarith
  · have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
    have h2 : (p : ℝ) ≤ ((2 * ⌊M⌋₊ : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at h2
    linarith

/-- `s(p) = 1` for a prime `p > Z`. -/
lemma sPart_prime {Z : ℝ} {p : ℕ} (hp : p.Prime) (hZ : Z < p) : sPart Z p = 1 := by
  unfold sPart
  have hf : p.primeFactors.filter (fun r : ℕ => (r : ℝ) ≤ Z) = ∅ := by
    rw [hp.primeFactors]
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hr
    linarith
  rw [hf, Finset.prod_empty]

/-- `r(p) = p` for a prime `p > Z`. -/
lemma rPart_prime {Z : ℝ} {p : ℕ} (hp : p.Prime) (hZ : Z < p) : rPart Z p = p := by
  unfold rPart
  rw [sPart_prime hp hZ, Nat.div_one]

/-- The indicator of a prime `p ∈ (M, 2M]` with `p > Z` and `p > x^{1/5}` is admissible. -/
lemma adm_ind (x κ M : ℝ) (p : ℕ) (hp : p.Prime) (hx : 0 ≤ x) (hMp : M < p)
    (hp2 : (p : ℝ) ≤ 2 * M) (hZ : Real.exp (Real.log x ^ (1 - κ)) < p)
    (hU : x ^ (1 / 5 : ℝ) < p) : Adm x κ M (ind (p : ℤ)) := by
  refine ⟨0, max M ((p : ℝ) - 1), p, fun _ => -1, by simpa using hx, le_max_left _ _,
    max_le hMp.le (by linarith), hp2, fun _ => by simp, ?_⟩
  intro m
  by_cases hm : m = (p : ℤ)
  · subst hm
    have hcond : max M ((p : ℝ) - 1) < (((p : ℤ) : ℝ)) ∧ (((p : ℤ) : ℝ)) ≤ (p : ℝ) := by
      rw [Int.cast_natCast]
      exact ⟨max_lt hMp (by linarith), le_refl _⟩
    rw [ite_eq_left hcond, ind_self]
    simp only [Int.toNat_natCast, rPart_prime hp hZ, ArithmeticFunction.moebius_apply_prime hp,
      ite_eq_left hU]
    simp
  · have hcond : ¬ (max M ((p : ℝ) - 1) < (m : ℝ) ∧ (m : ℝ) ≤ (p : ℝ)) := by
      rintro ⟨h1, h2⟩
      have h1' : ((p : ℤ) - 1 : ℤ) < m := by
        have h3 : ((p : ℝ) - 1) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
        have : (((p : ℤ) - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h2' : m ≤ (p : ℤ) := by
        have : (m : ℝ) ≤ (((p : ℤ)) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    rw [ite_eq_right hcond, ind_ne hm]

/-- A band of the paper's form with `w ≥ 1` and `c ≥ 2` contains a prime. -/
lemma band_has_prime (c w : ℝ) (hc : 2 ≤ c) (hw : 1 ≤ w) :
    ∃ p : ℕ, p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ∧ p.Prime := by
  have he1 : (1 : ℝ) ≤ Real.exp w := Real.one_le_exp (by linarith)
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_real (Real.exp w) he1
  have h3 : Real.exp (c * w) = Real.exp w * Real.exp ((c - 1) * w) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : (2 : ℝ) ≤ Real.exp ((c - 1) * w) := by
    have h5 : (1 : ℝ) ≤ (c - 1) * w := by nlinarith
    have h6 : Real.exp 1 ≤ Real.exp ((c - 1) * w) := Real.exp_le_exp.mpr h5
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    linarith
  have h8 : (p : ℝ) ≤ Real.exp (c * w) := by
    rw [h3]; nlinarith [Real.exp_pos w]
  have h9 : p ≤ ⌊Real.exp (c * w)⌋₊ := Nat.le_floor h8
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, h1⟩, hp⟩

/-- EngLive. -/
theorem engLive : EngLiveS.EngLive := by
  intro K0 _hK0 c κ θ C cX Cflat hc hκ hθ _hθκ hC hcX hCf
  have hc0 : 0 < c := by linarith
  have hCf0 : 0 < Cflat := by linarith
  have hApos : 0 < c * (8 * c) ^ K0 * Cflat := by positivity
  -- the conditions on `x`
  have ev0 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have ev1 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  have ev2 : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.log x)‖ ≤ (c * (8 * c) ^ K0 * Cflat)⁻¹ * ‖Real.log x ^ θ‖ :=
    ((isLittleO_log_rpow_atTop hθ).comp_tendsto Real.tendsto_log_atTop).def
      (inv_pos.mpr hApos)
  have ev3 : ∀ᶠ x : ℝ in atTop, cX⁻¹ ≤ x ^ (1 / 6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop cX⁻¹
  have ev4 : ∀ᶠ x : ℝ in atTop, 3 < Real.log x ^ κ :=
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).eventually_gt_atTop 3
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [ev0, ev1, ev2, ev3, ev4] with x h0 h1 h2 h3 h4
  have hx0 : 0 < x := by linarith
  -- `L = log x`
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (by norm_num)) h1
  have hLpos : 0 < Real.log x := by linarith
  have hlogL : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogL0 : 0 ≤ Real.log (Real.log x) := by linarith
  have hLθ : 0 ≤ Real.log x ^ θ := Real.rpow_nonneg hLpos.le θ
  have hAlog : c * (8 * c) ^ K0 * Cflat * Real.log (Real.log x) ≤ Real.log x ^ θ := by
    rw [Real.norm_of_nonneg hlogL0, Real.norm_of_nonneg hLθ] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 hApos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul] at h5
  -- `M = x^{1/2}`, `N = x^{1/3}`
  have hM1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow h0 (by norm_num)
  have hN1 : 1 ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow h0 (by norm_num)
  have h6M : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have h6N : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have h5M : x ^ (1 / 5 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have hNM : x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  have hMN : x ^ (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ) ≤ cX * x := by
    have e1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ) = x ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have e2 : x = x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hpos : 0 < x ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [e1]
    calc x ^ (5 / 6 : ℝ) = cX * (x ^ (5 / 6 : ℝ) * cX⁻¹) := by
          rw [mul_left_comm, mul_inv_cancel₀ hcX.ne', mul_one]
      _ ≤ cX * (x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ)) := by gcongr
      _ = cX * x := by rw [← e2]
  -- `Z = exp(L^{1-κ}) < N`
  have hZ : Real.exp (Real.log x ^ (1 - κ)) < x ^ (1 / 3 : ℝ) := by
    have e3 : Real.log x ^ (1 - κ) * Real.log x ^ κ = Real.log x := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hpos : 0 < Real.log x ^ (1 - κ) := Real.rpow_pos_of_pos hLpos _
    have h6 : Real.log x ^ (1 - κ) * 3 < Real.log x ^ (1 - κ) * Real.log x ^ κ :=
      mul_lt_mul_of_pos_left h4 hpos
    have h5 : Real.log x ^ (1 - κ) < Real.log x * (1 / 3) := by linarith
    rw [Real.rpow_def_of_pos hx0]
    exact Real.exp_lt_exp.mpr h5
  -- the two primes
  obtain ⟨p, hp, hMp, hp2⟩ := exists_prime_real (x ^ (1 / 2 : ℝ)) hM1
  obtain ⟨q, hq, hNq, hq2⟩ := exists_prime_real (x ^ (1 / 3 : ℝ)) hN1
  have hZp : Real.exp (Real.log x ^ (1 - κ)) < p := by linarith
  have hZq : Real.exp (Real.log x ^ (1 - κ)) < q := by linarith
  have hUp : x ^ (1 / 5 : ℝ) < p := by linarith
  refine ⟨dat K0 c Cflat x, rfl, x ^ (1 / 2 : ℝ), x ^ (1 / 3 : ℝ), fun _ => 1, fun _ => 1,
    ind (p : ℤ), ind (q : ℤ), ?_, ?_, ?_, ?_, h6M, h6N, hMN, fun _ => by simp, fun _ => by simp,
    adm_ind x κ (x ^ (1 / 2 : ℝ)) p hp hx0.le hMp hp2 hZp hUp, ?_, ?_,
    ⟨(p : ℤ), by rw [ind_self]; exact one_ne_zero⟩, ⟨(q : ℤ), by rw [ind_self]; exact one_ne_zero⟩,
    ?_⟩
  · -- the band equation
    intro i
    rfl
  · -- the spacing `w_{i+1} ≥ 8c w_i`
    intro i j hij
    show 8 * c * wv c Cflat x i ≤ wv c Cflat x j
    unfold wv
    rw [← hij, pow_succ]
    apply le_of_eq
    ring
  · -- `C_♭ log L ≤ w_i`
    intro i
    show Cflat * Real.log (Real.log x) ≤ wv c Cflat x i
    unfold wv
    have h8c : (1 : ℝ) ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ Cflat * Real.log (Real.log x) := mul_nonneg hCf0.le hlogL0
    nlinarith
  · -- `c w_i ≤ L^θ`
    intro i
    show c * wv c Cflat x i ≤ Real.log x ^ θ
    unfold wv
    have hi : (8 * c) ^ (i : ℕ) ≤ (8 * c) ^ K0 :=
      pow_le_pow_right₀ (by linarith) (le_of_lt (show (i : ℕ) < K0 from i.isLt))
    have hnn : 0 ≤ c * Cflat * Real.log (Real.log x) :=
      mul_nonneg (mul_nonneg hc0.le hCf0.le) hlogL0
    calc c * ((8 * c) ^ (i : ℕ) * Cflat * Real.log (Real.log x))
        = (8 * c) ^ (i : ℕ) * (c * Cflat * Real.log (Real.log x)) := by ring
      _ ≤ (8 * c) ^ K0 * (c * Cflat * Real.log (Real.log x)) := mul_le_mul_of_nonneg_right hi hnn
      _ = c * (8 * c) ^ K0 * Cflat * Real.log (Real.log x) := by ring
      _ ≤ Real.log x ^ θ := hAlog
  · -- `β`: support in `(N, 2N]`, no prime factor `≤ Z`
    intro s hs
    have hsq : s = (q : ℤ) := by
      by_contra hne
      exact hs (ind_ne hne)
    subst hsq
    rw [Int.cast_natCast]
    refine ⟨hNq, hq2, ?_⟩
    intro r hr hrZ hdvd
    have hrq : r ∣ q := Int.natCast_dvd_natCast.mp hdvd
    have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    subst hreq
    linarith
  · -- `|β| ≤ L^C`
    intro s
    exact le_trans (norm_ind_le _ _) (Real.one_le_rpow hL1 hC)
  · -- every band has a prime
    intro i
    have hw1 : 1 ≤ wv c Cflat x i := by
      unfold wv
      have h8c : (1 : ℝ) ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
      have h7 : 1 ≤ Cflat * Real.log (Real.log x) := by nlinarith
      nlinarith
    obtain ⟨r, hr, hrp⟩ := band_has_prime c (wv c Cflat x i) hc hw1
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrp⟩⟩

end EngLive853

-- 原模块 EngLivePlan853

/-!
# unit: `EngLive853.engLive` proves the plan candidate's `EngineAsm.Plan.EngLive`
(EngAsmPlan.lean of unit checkpoint n35, sha256 1df57d7e7a7551729a5e85b0611b5220ed988fa5f7708a46989155babe293031).
The candidate has the same twelve data conjuncts, a different binder order, and no band-nonempty conjunct.
-/

namespace EngLivePlan853

theorem engLive_plan : EngineAsm.Plan.EngLive := by
  intro K0 c κ θ C cX Cflat hK0 hc hκ hθ hθκ hC hcX hCf
  obtain ⟨x1, hx1⟩ := EngLive853.engLive K0 hK0 c κ θ C cX Cflat hc hκ hθ hθκ hC hcX hCf
  refine ⟨x1, fun x hx => ?_⟩
  obtain ⟨X, hXK, M, N, γ, ξ, α, β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hα, hβ, -⟩ :=
    hx1 x hx
  exact ⟨X, hXK, M, N, γ, ξ, α, β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hα, hβ⟩

end EngLivePlan853

-- 原模块 EngAsmPins

/-!
# Pins for Engine (the paper lines 829-835, 881-883; step 1 of the stage goal)

Imports the frozen `EngAsmDefs` by name. Only closed `Prop` definitions; no proofs.
Items 1-4 are the four items of step 1 of the stage goal. Items marked ADDED are not in that list.

* `AlphaZero` (item 1): `EngSum = 0` when `α = 0`.
* `NoPrime` (item 1): `EngSum = 0` when some band has no prime.
* `NoJ` (item 2): `EngSum` does not depend on the field `J` of `X`.
* `BandsOnly` (item 2, ADDED in this form): `EngSum` depends on `X` only through `K` and the bands, so not on
 `J`, `w`, `ρ`, `Zz` or `W`.
* `Value` (item 3): for EVERY `X` with `K = 2` and bands `{2, 4}`, `{1, 3, 5}` (primes `{2}`, `{3, 5}`), at
 `ν = -12`, `M = 7/4` (so `1 ≤ m ≤ 3`), `N = 3` (so `1 ≤ k ≤ 6`), `γ h = h + 2i`, `ξ p = p + i`,
 `α m = m + i`, `β k = k - i`, `EngSum = -1382 + 974 i`. The ten nonzero terms `(a, m, k, h)` are
 `(6,1,6,-1) (6,2,3,-1) (6,2,6,0) (6,3,2,-1) (6,3,4,0) (6,3,6,1) (10,1,2,-1) (10,2,1,-1) (10,2,6,0)
 (10,3,4,0)`: eight have `h ≤ 0`, so the sum over `h` runs over all integers.
* `SigProd` (item 4): `sig ξ (aval a) = ∏ i, ξ (a i)` when the bands are pairwise disjoint.
* `BandForm` (ADDED): the band set of the hypotheses of `EngineBody` and `VIn`,
 `(range (⌊e^{c w}⌋₊ + 1)).filter (p prime ∧ e^w < p)`, at `w = log 2`, `c = log 5 / log 2` (`c ≥ 2`) is
 `{3, 5}`: the primes of `(e^w, e^{c w}] = (2, 5]`, left end excluded, right end included.
-/

namespace EngineAsmPins

open Dirty EngineEnd EngineAsm

/-- Item 1 (line 833): `EngSum` vanishes when `α = 0`. -/
def AlphaZero : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (β : ℤ → ℂ),
    EngSum X ν M N γ ξ (fun _ => 0) β = 0

/-- Item 1 (line 833): `EngSum` vanishes when some band has no prime (then `A_T` is empty). -/
def NoPrime : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → EngSum X ν M N γ ξ α β = 0

/-- Item 2: `EngSum` does not depend on the field `J` of `X`. -/
def NoJ : Prop :=
  ∀ (X : Data) (J' : ℕ) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    EngSum { X with J := J' } ν M N γ ξ α β = EngSum X ν M N γ ξ α β

/-- Item 2, ADDED in this form: `EngSum` depends on `X` only through `K` and the bands (not on `J`, `w`, `ρ`,
`Zz`, `W`). -/
def BandsOnly : Prop :=
  ∀ (X X' : Data) (hK : X.K = X'.K), (∀ i : Fin X.K, X.band i = X'.band (Fin.cast hK i)) →
    ∀ (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
      EngSum X ν M N γ ξ α β = EngSum X' ν M N γ ξ α β

/-- Item 3 (line 833): one explicit value, for every `X` with these two bands; terms with `h = -1, 0, 1`. -/
def Value : Prop :=
  ∀ X : Data, X.K = 2 →
    (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 4} else {1, 3, 5}) →
    EngSum X (-12) (7 / 4) 3 (fun h => (h : ℂ) + 2 * Complex.I) (fun p => (p : ℂ) + Complex.I)
      (fun m => (m : ℂ) + Complex.I) (fun k => (k : ℂ) - Complex.I) = -1382 + 974 * Complex.I

/-- Item 4 (line 883, `ξ` multiplicative on `A_T`): `ξ(a) = ∏ ξ(a_i)` when the bands are pairwise disjoint. -/
def SigProd : Prop :=
  ∀ X : Data, (∀ i j : Fin X.K, i ≠ j → Disjoint (X.band i) (X.band j)) →
    ∀ (ξ : ℕ → ℂ) (a : Tup X), sig ξ (aval a) = ∏ i, ξ (a i).1

/-- ADDED: the band set of `EngineBody` and `VIn` at `w = log 2`, `c = log 5 / log 2` is the primes of `(2, 5]`. -/
def BandForm : Prop :=
  (Finset.range (⌊Real.exp ((Real.log 5 / Real.log 2) * Real.log 2)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (Real.log 2) < (p : ℝ)) = {3, 5}

/-- All pins. -/
def Pins : Prop := AlphaZero ∧ NoPrime ∧ NoJ ∧ BandsOnly ∧ Value ∧ SigProd ∧ BandForm

end EngineAsmPins

-- 原模块 PinsProof848

/-! Local proofs of the pins of EngAsmPins. Not submitted to the gate before the audit. -/

namespace PinsProof848

open Dirty EngineEnd EngineAsm EngineAsmPins

theorem alphaZero : AlphaZero := by
  intro X ν M N γ ξ β
  simp [EngSum]

theorem noPrime : NoPrime := by
  rintro X ν M N γ ξ α β ⟨i, hi⟩
  have : IsEmpty (Tup X) := ⟨fun a => by
    have h := (a i).2
    simp only [Dirty.P, Finset.mem_filter] at h
    exact hi _ h.1 h.2⟩
  simp [EngSum]

theorem noJ : NoJ := by
  intro X J' ν M N γ ξ α β
  rfl

theorem bandsOnly : BandsOnly := by
  intro X X' hK hb ν M N γ ξ α β
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  obtain ⟨K', J', band', w', ρ', Zz', W'⟩ := X'
  simp only at hK
  subst hK
  have : band = band' := funext fun i => hb i
  subst this
  rfl

theorem sigProd : SigProd := by
  intro X hdisj ξ a
  have hmem : ∀ i, (a i).1 ∈ X.band i ∧ ((a i).1).Prime := fun i => Finset.mem_filter.1 (a i).2
  have hinj : Function.Injective (fun i => (a i).1) := by
    intro i j hij
    by_contra hne
    have hi := (hmem i).1
    have hj := (hmem j).1
    simp only at hij
    rw [hij] at hi
    exact Finset.disjoint_left.1 (hdisj i j hne) hi hj
  have h1 : (∏ i, (a i).1) = ∏ p ∈ Finset.univ.image (fun i => (a i).1), p := by
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]
  have h2 : (∏ p ∈ Finset.univ.image (fun i => (a i).1), p).primeFactors =
      Finset.univ.image (fun i => (a i).1) :=
    Nat.primeFactors_prod (fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact (hmem i).2)
  show ∏ p ∈ (∏ i, (a i).1).primeFactors, ξ p = ∏ i, ξ (a i).1
  rw [h1, h2, Finset.prod_image (fun i _ j _ h => hinj h)]

theorem bandForm : BandForm := by
  have h5 : Real.exp (Real.log 5 / Real.log 2 * Real.log 2) = 5 := by
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    exact Real.exp_log (by norm_num)
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  unfold BandForm
  rw [h5, h2]
  have hf : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  rw [hf]
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp6, hpr, hp2⟩
    have : 2 < p := by exact_mod_cast hp2
    interval_cases p <;> first | omega | (exfalso; norm_num at hpr)
  · rintro (rfl | rfl) <;> norm_num

theorem sum_pi_two {α : Fin 2 → Type} [∀ i, Fintype (α i)] (g : α 0 → α 1 → ℂ) :
    ∑ a : (i : Fin 2) → α i, g (a 0) (a 1) = ∑ x : α 0, ∑ y : α 1, g x y := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv α) _ _ (fun a => rfl)

/-- The sum over the tuples of a two-band family, as a double sum over the two prime sets. -/
theorem sum_tup_two (X : Data) (hK : X.K = 2) (f : ℕ → ℕ → ℂ) :
    ∑ a : Tup X, f (a ⟨0, by omega⟩).1 (a ⟨1, by omega⟩).1 =
      ∑ p ∈ P X ⟨0, by omega⟩, ∑ q ∈ P X ⟨1, by omega⟩, f p q := by
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  simp only at hK
  subst hK
  have := sum_pi_two (α := fun i : Fin 2 => {p : ℕ // p ∈ P ⟨2, J, band, w, ρ, Zz, W⟩ i})
    (fun x y => f x.1 y.1)
  refine this.trans ?_
  rw [← Finset.sum_coe_sort (P ⟨2, J, band, w, ρ, Zz, W⟩ ⟨0, Nat.zero_lt_two⟩)]
  refine Fintype.sum_congr _ _ (fun x => ?_)
  rw [← Finset.sum_coe_sort (P ⟨2, J, band, w, ρ, Zz, W⟩ ⟨1, Nat.one_lt_two⟩)]
  rfl

theorem value : Value := by
  intro X hK hb
  have hP0 : P X ⟨0, by omega⟩ = {2} := by
    unfold Dirty.P; rw [hb, ite_eq_left rfl]; decide
  have hP1 : P X ⟨1, by omega⟩ = {3, 5} := by
    unfold Dirty.P; rw [hb, ite_eq_right (by simp)]; decide
  have hfl1 : ⌊(2 : ℝ) * (7 / 4)⌋ = 3 := by norm_num [Int.floor_eq_iff]
  have hfl2 : ⌊(2 : ℝ) * 3⌋ = 6 := by norm_num [Int.floor_eq_iff]
  have hI3 : Finset.Icc (1 : ℤ) 3 = {1, 2, 3} := by decide
  have hI6 : Finset.Icc (1 : ℤ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hav : ∀ a : Tup X, aval a = (a ⟨0, by omega⟩).1 * (a ⟨1, by omega⟩).1 := by
    intro a
    obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
    simp only at hK
    subst hK
    simp [aval, Fin.prod_univ_two]
  have hsig6 : sig (fun p => (p : ℂ) + Complex.I) 6 = (2 + Complex.I) * (3 + Complex.I) := by
    have : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
      rfl
    simp [sig, this]
  have hsig10 : sig (fun p => (p : ℂ) + Complex.I) 10 = (2 + Complex.I) * (5 + Complex.I) := by
    have : (10 : ℕ).primeFactors = {2, 5} := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_five]
      rfl
    simp [sig, this]
  unfold EngSum
  simp_rw [hav]
  rw [sum_tup_two X hK (fun p q => sig (fun p => (p : ℂ) + Complex.I) (p * q) *
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊(2 : ℝ) * (7 / 4)⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊(2 : ℝ) * 3⌋,
        if ((p * q : ℕ) : ℤ) ∣ m * kk + -12 then
          (((((m * kk + -12) / ((p * q : ℕ) : ℤ)) : ℤ) : ℂ) + 2 * Complex.I) * ((m : ℂ) + Complex.I) *
            ((kk : ℂ) - Complex.I) else 0)]
  rw [hP0, hP1, hfl1, hfl2, hI3, hI6]
  simp only [Finset.sum_singleton]
  norm_num [hsig6, hsig10]
  apply Complex.ext <;> simp <;> norm_num

/-- Non-vacuity of `Value`: a `Data` with these two bands exists (one-point position set at `ρ = 0`). -/
def pos0 : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    show Int.gcd 1 0 = 1
    rfl
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst hz hz'
    norm_num [Count.tau, Count.e1]

def comp0 : Count.CompanionChoice pos0 where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    simp only [pos0, Finset.mem_singleton] at hz
    subst hz
    show (1 : ℤ) * 1 - 0 * 0 = 1
    norm_num

theorem value_nonvacuous : ∃ X : Data, X.K = 2 ∧
    ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 4} else {1, 3, 5} :=
  ⟨⟨2, 0, fun i => if (i : ℕ) = 0 then {2, 4} else {1, 3, 5}, fun _ => 0, 0, pos0, comp0⟩, rfl, fun _ => rfl⟩

theorem pins : Pins := ⟨alphaZero, noPrime, noJ, bandsOnly, value, sigProd, bandForm⟩

end PinsProof848

-- 原模块 Prove860

/-! Audit evidence, local only, not for the gate: proofs of the frozen
`EngineAsm.Plan.DyadicSplit` and `EngineAsm.Plan.ScaleFit` exactly as frozen. -/

namespace EngineAsm.Audit860

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
open Classical

theorem dyadicSplit : Plan.DyadicSplit := by
  intro X ν M N γ ξ α β η0 n hA hpart
  dsimp only
  rw [Finset.sum_filter_of_ne]
  · unfold EngSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h := hpart (aval a : ℝ) (hA a).1 (hA a).2
    have hc : ∑ j ∈ Finset.range n, ((η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h
    rw [hc, mul_one]
  · intro j _ hj
    by_contra hne
    push Not at hne
    apply hj
    apply Finset.sum_eq_zero
    intro a _
    rw [hne a]
    simp

theorem prime_facts {X : Data} {c : ℝ}
    (hband : ∀ i : Fin X.K, X.band i =
      (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (a : Tup X) (i : Fin X.K) :
    2 ≤ (a i).val ∧ Real.exp (X.w i) < ((a i).val : ℝ) ∧
      ((a i).val : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp := Finset.mem_filter.mp (a i).property
  have hb := hp.1
  rw [hband i] at hb
  have hf := Finset.mem_filter.mp hb
  refine ⟨hp.2.two_le, hf.2.2, ?_⟩
  have hn : (a i).val ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have h := Finset.mem_range.mp hf.1
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)

theorem aval_pos' (X : Data) (a : Tup X) : 0 < aval a := by
  apply Finset.prod_pos
  intro i _
  exact (Finset.mem_filter.mp (a i).property).2.pos

theorem prime_le_aval' (X : Data) (a : Tup X) (i : Fin X.K) : (a i).val ≤ aval a := by
  apply Nat.le_of_dvd (aval_pos' X a)
  exact Finset.dvd_prod_of_mem (fun i : Fin X.K => (a i).val) (Finset.mem_univ i)

theorem aval_le_exp {X : Data} {c θ L : ℝ}
    (hband : ∀ i : Fin X.K, X.band i =
      (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hupper : ∀ i : Fin X.K, c * X.w i ≤ L ^ θ) (a : Tup X) :
    (aval a : ℝ) ≤ Real.exp ((X.K : ℝ) * L ^ θ) := by
  calc
    (aval a : ℝ) = ∏ i : Fin X.K, ((a i).val : ℝ) := by simp [aval]
    _ ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _; exact (prime_facts hband a i).2.2
    _ = Real.exp (∑ i : Fin X.K, c * X.w i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((X.K : ℝ) * L ^ θ) := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ i : Fin X.K, c * X.w i) ≤ ∑ _i : Fin X.K, L ^ θ :=
          Finset.sum_le_sum (fun i _ => hupper i)
        _ = (X.K : ℝ) * L ^ θ := by simp

theorem active_ratio' {eta : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, (t < 1 ∨ 4 < t) → eta t = 0)
    {a Y : ℝ} (hY : 0 < Y) (ha : eta (a / Y) ≠ 0) : Y ≤ a ∧ a ≤ 4 * Y := by
  have hl : 1 ≤ a / Y := by
    by_contra h; exact ha (hsupp _ (Or.inl (lt_of_not_ge h)))
  have hu : a / Y ≤ 4 := by
    by_contra h; exact ha (hsupp _ (Or.inr (lt_of_not_ge h)))
  constructor
  · simpa using (le_div_iff₀ hY).mp hl
  · exact (div_le_iff₀ hY).mp hu

theorem scaleFit : Plan.ScaleFit := by
  intro K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX hc hκ hθ hCflat hLx hη hsupp hB
  obtain ⟨hband, hspacing, hstart, hupper⟩ := hB
  dsimp only
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hLθ : (0 : ℝ) ≤ Real.log x ^ θ := Real.rpow_nonneg hL0.le θ
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2p : (0 : ℝ) < Real.log 2 := by linarith
  have hy0 : (0 : ℝ) ≤ (K0 : ℝ) * Real.log x ^ θ / Real.log 2 := by positivity
  have hpowc : Real.exp ((K0 : ℝ) * Real.log x ^ θ) ≤
      (2 : ℝ) ^ ⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hce := Nat.le_ceil ((K0 : ℝ) * Real.log x ^ θ / Real.log 2)
    have he : (K0 : ℝ) * Real.log x ^ θ =
        Real.log 2 * ((K0 : ℝ) * Real.log x ^ θ / Real.log 2) := by
      field_simp
    calc (K0 : ℝ) * Real.log x ^ θ
        = Real.log 2 * ((K0 : ℝ) * Real.log x ^ θ / Real.log 2) := he
      _ ≤ Real.log 2 * (⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hce hlog2p.le
  have hXK : (X.K : ℝ) = (K0 : ℝ) := by rw [hX]
  have havalexp : ∀ a : Tup X, (aval a : ℝ) ≤ Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by
    intro a; rw [← hXK]; exact aval_le_exp hband hupper a
  have hfirst : ∀ a : Tup X, (2 : ℝ) ≤ (aval a : ℝ) ∧
      Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) < (aval a : ℝ) := by
    intro a
    have hp := prime_facts hband a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))
    have hle : ((a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))).val : ℝ) ≤ (aval a : ℝ) := by
      exact_mod_cast prime_le_aval' X a _
    have h2 : (2 : ℝ) ≤ ((a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))).val : ℝ) := by
      exact_mod_cast hp.1
    exact ⟨h2.trans hle, hp.2.1.trans_le hle⟩
  -- an active scale has 2^j ≤ aval a ≤ 4*2^j, hence j ≤ ceil
  have hactive : ∀ j : ℕ, (∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0) →
      j ≤ ⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ := by
    rintro j ⟨a, ha⟩
    have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hr := active_ratio' hsupp hY ha
    have h := (hr.1.trans (havalexp a)).trans hpowc
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨(hfirst a).1, (havalexp a).trans (hpowc.trans ?_)⟩
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _)
  · intro j
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hj
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hactive j hj)), hj⟩
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) ?_
    rw [Finset.card_range]
    push_cast
    have hce : (⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ : ℝ) <
        (K0 : ℝ) * Real.log x ^ θ / Real.log 2 + 1 := Nat.ceil_lt_add_one hy0
    have hyle : (K0 : ℝ) * Real.log x ^ θ / Real.log 2 ≤ 2 * K0 * Real.log x ^ θ := by
      rw [div_le_iff₀ hlog2p]
      have : (0 : ℝ) ≤ (K0 : ℝ) * Real.log x ^ θ := by positivity
      nlinarith
    linarith
  · intro j hj
    obtain ⟨-, a, ha⟩ := Finset.mem_filter.mp hj
    have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hr := active_ratio' hsupp hY ha
    have hapos : (0 : ℝ) < (aval a : ℝ) := by exact_mod_cast aval_pos' X a
    refine ⟨⟨hband, hspacing, hstart, ?_, ?_, ?_⟩, hupper, ?_, rfl, hη, hsupp, rfl⟩
    · exact Nat.floor_le (Real.rpow_nonneg hL0.le κ)
    · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · show Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) ≤ 4 * (2 : ℝ) ^ j
      exact ((hfirst a).2.le.trans hr.2)
    · show Real.log ((2 : ℝ) ^ j) ≤ (K0 : ℝ) * Real.log x ^ θ
      exact (Real.log_le_log hY hr.1).trans ((Real.log_le_iff_le_exp hapos).mpr (havalexp a))

end EngineAsm.Audit860

-- 原模块 QBound857

/-!
# QBound857: local feasibility proof of `EngineAsm.Plan.QBound`

the paper lines 881, 1037, 1039, 1081; stage reduction steps (1) and (4).

`EngineAsm.Plan.QBound` is the frozen statement of `EngAsmPlan.lean`
(sha256 1df57d7e7a7551729a5e85b0611b5220ed988fa5f7708a46989155babe293031):
`AdmBasic → HBody → MajBodyIn → VIn → QEstimate`.
Fresh namespace; no definition is restated; the only import is the frozen plan file.

Constants, in the order of step (1): `F = 2D+2`, `E0 = F+2C+1`, `A0 = E0+2`,
`K0 = max 1 ⌈(2E0+2)/κ⌉₊`; `v0, v1` from `VIn` at `c` (`v1` replaced by `max v1 1`);
`Cflat0 = max (max 1 (20 (K0+3A0+E0+2))) Cm`, `Cm` the `Cflat0` of `MajBodyIn` at
`(K0, c, κ, θ, A0, C, E = F, cY = 4, cθ = K0, ηm, cX, v0, η0, ψ)`; then `Cflat`, then `ν`;
then `Ch1, x1` from `HBody` (at `ν`, `cY = 4`, `cθ = K0`, `Sa = 1`, `Sb = L^C`) and
`Ch2, x2` from `MajBodyIn`; `Ch = 3 max Ch1 0 + max Ch2 0`,
`x0 = max (max (max 2 x1) (max x2 x3)) (max cX (exp (exp (max W0 0))))`, where `x3` is
the threshold of `asym (2C+1+F)` and `W0` comes from `VIn`.
-/

namespace QBound857

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
open EngineAsm EngineAsm.Plan

/-- The threshold for the term `x^(-1/4000)` of HBody: for every real `a` there is `x3`
with `log(log x) * a ≤ log x / 4000` for all `x ≥ x3`. -/
theorem asym (a : ℝ) : ∃ x3 : ℝ, ∀ x : ℝ, x3 ≤ x →
    Real.log (Real.log x) * a ≤ Real.log x * (1 / 4000) := by
  have h := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1 / 4000)).def one_pos
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x3 (Real.exp 1), fun x hx => ?_⟩
  have he : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hb := hx3 x (le_trans (le_max_left _ _) hx)
  simp only [Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (Real.rpow_nonneg hLpos.le _), abs_of_nonneg (Real.rpow_nonneg hxpos.le _),
    one_mul] at hb
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos hLpos a) hb
  rw [Real.log_rpow hLpos, Real.log_rpow hxpos] at h2
  linarith

/-- Step (4), the bracket of HBody at `Sa = 1`, `Sb = L^C`:
`Ch P (1 L^C)^2 L (L^(-E0) + (L^(3A0+3) BF^(-1/3) + x^(-1/4000))) ≤ max Ch 0 * P * (3 L^(-F))`
when `BF = exp w0`, `w0 ≥ Cflat log L`, `L ≥ 1`, `E0 = F+2C+1`, `Cflat ≥ 3(2C+4+3A0+F)` and
`log L (2C+1+F) ≤ log x / 4000`. -/
theorem bracket_le (L x BF w0 C E0 A0 F Cflat Ch P : ℝ) (hL : 1 ≤ L) (hx : 0 < x)
    (hBF : BF = Real.exp w0) (hE0 : E0 = F + 2 * C + 1)
    (hCf : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat)
    (hw0 : Cflat * Real.log L ≤ w0)
    (hasym : Real.log L * (2 * C + 1 + F) ≤ Real.log x * (1 / 4000)) (hP : 0 ≤ P) :
    Ch * P * (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) * BF ^ (-(1 / 3 : ℝ)) +
      x ^ (-(1 / 4000 : ℝ)))) ≤ max Ch 0 * P * (3 * L ^ (-F)) := by
  subst hBF
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have h1 : (1 * L ^ C) ^ 2 * L = L ^ (2 * C + 1) := by
    rw [one_mul, sq, ← Real.rpow_add hLpos, show 2 * C + 1 = (C + C) + 1 by ring,
      Real.rpow_add hLpos (C + C) 1, Real.rpow_one]
  have t1 : L ^ (2 * C + 1) * L ^ (-E0) = L ^ (-F) := by
    rw [← Real.rpow_add hLpos, hE0]
    congr 1
    ring
  have t2 : L ^ (2 * C + 1) * (L ^ (3 * A0 + 3) * Real.exp w0 ^ (-(1 / 3 : ℝ))) ≤
      L ^ (-F) := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hLpos,
      Real.rpow_def_of_pos hLpos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hCf hlL, hw0]
  have t3 : L ^ (2 * C + 1) * x ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-F) := by
    rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hLpos,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [hasym]
  have hG0 : 0 ≤ (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
      Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
    rw [h1]
    exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg (Real.rpow_nonneg hLpos.le _)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hLpos.le _)
        (Real.rpow_nonneg (Real.exp_pos _).le _)) (Real.rpow_nonneg hx.le _)))
  have hG3 : (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
      Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) ≤ 3 * L ^ (-F) := by
    rw [h1, mul_add, mul_add]
    linarith [t1, t2, t3]
  calc Ch * P * (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
      = (Ch * P) * ((1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
    _ ≤ (max Ch 0 * P) * ((1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) hG0
    _ ≤ (max Ch 0 * P) * (3 * L ^ (-F)) :=
        mul_le_mul_of_nonneg_left hG3 (mul_nonneg (le_max_right _ _) hP)

/-- The frozen `EngineAsm.Plan.QBound` of `EngAsmPlan.lean`. -/
theorem qBound : QBound := by
  unfold QBound QEstimate
  intro hAdm hH hMaj hV c κ θ C D cX hc hκ hθ hθκ hC hD hcX F E0 A0 K0
  have hFdef : F = 2 * D + 2 := rfl
  have hE0def : E0 = F + 2 * C + 1 := rfl
  have hA0def : A0 = E0 + 2 := rfl
  have hK0 : 1 ≤ K0 := le_max_left _ _
  have hFpos : 0 < F := by linarith
  have hE0 : 0 < E0 := by linarith
  have hA0 : 1 ≤ A0 := by linarith
  have hE0A0 : E0 + 1 < A0 := by linarith
  have hK0pos : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hK0)
  have hK0nn : (0 : ℝ) ≤ (K0 : ℝ) := hK0pos.le
  have hK0κ : 2 * E0 + 2 ≤ κ * (K0 : ℝ) := by
    have h1 : (2 * E0 + 2) / κ ≤ (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    have h3 := (div_le_iff₀ hκ).1 (le_trans h1 h2)
    linarith
  refine ⟨hK0, hE0, hA0, hE0A0, hK0κ, ?_⟩
  intro η0 ψ ηm ψm T0 hCut
  obtain ⟨_hηm, _hψm, _hT0, hη0s, _hη0c, hη0z, _hη0b, _hη0p, hψs, hψc, hψb, hψT, hψ1⟩ := hCut
  obtain ⟨v0, v1, W0, hv0, hVb⟩ := hV c hc
  refine ⟨v0, max v1 1, hv0, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  obtain ⟨Cm, hCm⟩ := hMaj K0 hK0 c κ θ A0 C F 4 (K0 : ℝ) ηm cX v0 η0 ψ hη0s hη0z hψs hψc
    hc hκ hθ hθκ hA0 hC hFpos (by norm_num) hK0pos hcX hv0
  refine ⟨max (max 1 (20 * ((K0 : ℝ) + 3 * A0 + E0 + 2))) Cm,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCflat
  have hCf20 : 20 * ((K0 : ℝ) + 3 * A0 + E0 + 2) ≤ Cflat :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCflat
  have hCfm : Cm ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf3 : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat := by
    nlinarith [hCf20, hK0nn, hA0, hE0, hE0def]
  obtain ⟨Ch1, x1, hH1⟩ := hH ν K0 hK0 c κ θ A0 E0 Cflat 4 (K0 : ℝ) ηm ψm T0 v0 ψ
    hψs hψc hψb hψT hψ1 hν hc hκ hθ hθκ hE0 hE0A0 hK0κ hCf20 (by norm_num) hK0pos hv0
  obtain ⟨Ch2, x2, hM2⟩ := hCm Cflat hCfm ν hν
  obtain ⟨x3, hx3⟩ := asym (2 * C + 1 + F)
  refine ⟨3 * max Ch1 0 + max Ch2 0,
    max (max (max 2 x1) (max x2 x3)) (max cX (Real.exp (Real.exp (max W0 0)))),
    add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (le_max_right _ _),
    le_trans (le_max_left 2 x1) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hkη hJ hM hN hMN hξ hAdmα hβ hβb
  -- the thresholds
  have hxa : max (max 2 x1) (max x2 x3) ≤ x := le_trans (le_max_left _ _) hx
  have hxb : max cX (Real.exp (Real.exp (max W0 0))) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxa
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxa
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxa
  have hxcX : cX ≤ x := le_trans (le_max_left _ _) hxb
  have hxW : Real.exp (Real.exp (max W0 0)) ≤ x := le_trans (le_max_right _ _) hxb
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxW
  have hLW : Real.exp (max W0 0) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxW
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (le_max_right _ _)) hLW
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hlLW : max W0 0 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hLW
    rwa [Real.log_exp] at this
  have hlL0 : 0 ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hlLW
  -- what RootHyp gives
  obtain ⟨⟨hband, _hspace, hstart, _hJle, hY1, _hBF⟩, _hup, _hlogY, _hcmp, _hηb, _hηz, _hψeq⟩ :=
    id hRoot
  -- VIn at c: v0 ≤ V_i ≤ v1, since w_i ≥ Cflat log L ≥ log L ≥ max W0 0 ≥ W0
  have hVi : ∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1 := by
    intro i
    apply hVb X i (hband i)
    have h1 : Real.log (Real.log x) ≤ Cflat * Real.log (Real.log x) :=
      le_mul_of_one_le_left hlL0 hCf1
    linarith [hstart i, le_max_left W0 0]
  have hv0i : ∀ i : Fin X.K, v0 ≤ Vb X i := fun i => (hVi i).1
  refine ⟨fun i => ⟨(hVi i).1, le_trans (hVi i).2 (le_max_left _ _)⟩, ?_⟩
  -- AdmBasic: support in (M, 2M] and |α| ≤ 1
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hAdmα
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hMN2 : M * N ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc M * N ≤ cX * x := hMN
      _ ≤ x * x := mul_le_mul_of_nonneg_right hxcX hxpos.le
      _ = x ^ 2 := by ring
  have hP : 0 ≤ k.Y * M * N :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hY1) hMpos.le) hNpos.le
  -- the two halves
  have hHB := hH1 x hx1 X hX k M N 1 (Real.log x ^ C) ξ α β hRoot hJ hv0i hM hN hMN2 hξ
    (fun m hm => ⟨(hαs m hm).1.le, (hαs m hm).2⟩) hαb
    (fun s hs => ⟨(hβ s hs).1.le, (hβ s hs).2.1, (hβ s hs).2.2⟩) hβb
  have hMB := hM2 x hx2 X hX k M N ξ α β hRoot hkη hv0i hM hN hMN hξ hAdmα hβ hβb
  have hBr := bracket_le (Real.log x) x (BFirst K0 hK0 X hX)
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) C E0 A0 F Cflat Ch1 (k.Y * M * N)
    hL1 hxpos rfl hE0def hCf3 (hstart _) (hx3 x hx3') hP
  have hMaj' : ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) :=
    le_trans hMB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
      (Real.rpow_nonneg hLpos.le _))
  calc ‖QXi X k ν M N ξ α β‖
      = ‖(QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β) +
          QMaj X k (Real.log x) A0 ν M N ξ α β‖ := by rw [sub_add_cancel]
    _ ≤ ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ +
          ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ := norm_add_le _ _
    _ ≤ max Ch1 0 * (k.Y * M * N) * (3 * Real.log x ^ (-F)) +
          max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) := add_le_add (le_trans hHB hBr) hMaj'
    _ = (3 * max Ch1 0 + max Ch2 0) * (k.Y * M * N) * Real.log x ^ (-F) := by ring

end QBound857

-- 原模块 PartUnity851

namespace PartUnity851

noncomputable def phi (t : ℝ) : ℝ := Real.smoothTransition (t - 1)
noncomputable def eta (t : ℝ) : ℝ := phi t - phi (t / 2)
noncomputable def psi : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

theorem phi_low {t : ℝ} (ht : t ≤ 1) : phi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem phi_high {t : ℝ} (ht : 2 ≤ t) : phi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem eta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) phi :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hp.sub (hp.comp (contDiff_id.div_const 2))

theorem eta_support (t : ℝ) (ht : t < 1 ∨ 4 < t) : eta t = 0 := by
  rcases ht with ht | ht
  · rw [eta, phi_low ht.le, phi_low (by linarith)]
    simp
  · rw [eta, phi_high (by linarith), phi_high (by linarith)]
    simp

theorem eta_bound (t : ℝ) : |eta t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (t-1)
  have h2 := Real.smoothTransition.le_one (t-1)
  have h3 := Real.smoothTransition.nonneg (t/2-1)
  have h4 := Real.smoothTransition.le_one (t/2-1)
  rw [eta, phi, phi, abs_le]
  constructor <;> linarith

theorem telescope (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range n, eta (t / (2 : ℝ)^j) = phi t - phi (t/(2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eta, pow_succ]
    have h : t / (2:ℝ)^n / 2 = t / ((2:ℝ)^n * 2) := by ring
    rw [h]
    ring

theorem partition (n : ℕ) (t : ℝ) (ht : 2 ≤ t) (htn : t ≤ (2:ℝ)^n) :
    ∑ j ∈ Finset.range n, eta (t / (2 : ℝ)^j) = 1 := by
  rw [telescope, phi_high ht, phi_low ((div_le_one (by positivity)).2 htn)]
  norm_num

theorem psi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := ContDiffBump.contDiff _
theorem psi_compact : HasCompactSupport psi := ContDiffBump.hasCompactSupport _
theorem psi_one (t : ℝ) (ht : |t| ≤ 4) : psi t = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq] using ht
theorem psi_bound (t : ℝ) : |psi t| ≤ 1 := by
  unfold psi
  rw [abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _
theorem psi_support (t : ℝ) (ht : (5:ℝ) < |t|) : psi t = 0 := by
  apply ContDiffBump.zero_of_le_dist
  simpa [Real.dist_eq] using ht.le

theorem partUnity : ∃ eta0 psi0 : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) eta0 ∧
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → eta0 t = 0) ∧
    (∀ t : ℝ, |eta0 t| ≤ 1) ∧
    (∀ n : ℕ, ∀ t : ℝ, 2 ≤ t → t ≤ (2:ℝ)^n →
      ∑ j ∈ Finset.range n, eta0 (t / (2:ℝ)^j) = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) psi0 ∧ HasCompactSupport psi0 ∧
    (∀ t : ℝ, |psi0 t| ≤ 1) ∧
    (∀ t : ℝ, 5 < |t| → psi0 t = 0) ∧
    (∀ t : ℝ, |t| ≤ 4 → psi0 t = 1) :=
  ⟨eta, psi, eta_smooth, eta_support, eta_bound, partition,
    psi_smooth, psi_compact, psi_bound, psi_support, psi_one⟩

end PartUnity851

-- 原模块 UnityGate863

/-! Adapter for n39, the paper line 881.
The original feasibility module is retained under its original module name.
The frozen interface additionally asks for eta's compact support and nonnegativity.
-/

namespace EngineAsm.Gate863

theorem eta_nonneg (t : ℝ) : 0 ≤ PartUnity851.eta t := by
  by_cases ht : t < 1
  · rw [PartUnity851.eta_support t (Or.inl ht)]
  · have ht1 : 1 ≤ t := le_of_not_gt ht
    have hm := Real.smoothTransition.monotone
      (show t / 2 - 1 ≤ t - 1 by linarith)
    exact sub_nonneg.mpr hm

theorem eta_compact : HasCompactSupport PartUnity851.eta := by
  refine HasCompactSupport.intro (K := Set.Icc (1 : ℝ) 4) isCompact_Icc ?_
  intro t ht
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  exact PartUnity851.eta_support t ht

theorem partUnity : EngineAsm.Plan.PartUnity :=
  ⟨PartUnity851.eta, PartUnity851.psi, 1, 1, 5,
    one_pos, one_pos, by norm_num,
    PartUnity851.eta_smooth, eta_compact, PartUnity851.eta_support,
    fun t => ⟨eta_nonneg t, PartUnity851.eta_bound t⟩,
    PartUnity851.partition, PartUnity851.psi_smooth, PartUnity851.psi_compact,
    PartUnity851.psi_bound, PartUnity851.psi_support, PartUnity851.psi_one⟩

end EngineAsm.Gate863

-- 原模块 AuditEA

/-!
Outside audit of Engine. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditEA

theorem n39 : EngineAsm.Plan.PartUnity := EngineAsm.Gate863.partUnity
theorem n45 : EngineAsm.Plan.AdmBasic := EngineAsm.Gate863.admBasic
theorem n48 : EngineAsm.Plan.ScaleFit := EngineAsm.Audit860.scaleFit
theorem n49 : EngineAsm.Plan.DyadicSplit := EngineAsm.Audit860.dyadicSplit
theorem n50 : EngineAsm.Plan.CauchyStep := Cauchy852.cauchyStep
theorem n58 : EngineAsm.Plan.QBound := QBound857.qBound
theorem n59 : EngineAsm.Plan.Assembly := EngineAsm.AssemblyProof866.assembly
theorem n36 : EngineAsm.EngAsm := EngAsmRoot869.engAsm n39 n45 n48 n49 n50 n58 n59
theorem n40 : EngineAsmPins.Pins := PinsProof848.pins
theorem n60 : EngineAsm.Plan.EngLive := EngLivePlan853.engLive_plan

end AuditEA

#print axioms AuditEA.n36
