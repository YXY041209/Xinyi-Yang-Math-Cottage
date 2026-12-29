module

public import Predecessors.HughesAL
public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 ArcsFoldDefs
section
-- Source CountDefs.lean: Count.Vec
namespace ArcsFold.Count
abbrev Vec : Type := ℤ × ℤ

end ArcsFold.Count

-- Source CountDefs.lean: Count.e1
namespace ArcsFold.Count
def e1 : Vec := (1, 0)

end ArcsFold.Count

-- Source CountDefs.lean: Count.det
namespace ArcsFold.Count
def det (z w : Vec) : ℤ := z.1 * w.2 - z.2 * w.1

end ArcsFold.Count

-- Source CountDefs.lean: Count.Primitive
namespace ArcsFold.Count
def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1

end ArcsFold.Count

-- Source CountDefs.lean: Count.tau
namespace ArcsFold.Count
noncomputable def tau (rho : ℝ) (z : Vec) : ℝ :=
  (z.1 : ℝ) - rho * (z.2 : ℝ)

end ArcsFold.Count

-- Source CountDefs.lean: Count.PositionSet
namespace ArcsFold.Count
abbrev PositionSet := _root_.Count.PositionSet

end ArcsFold.Count

-- Source CountDefs.lean: Count.PositionSet.Pos
namespace ArcsFold.Count
abbrev PositionSet.Pos {rho : ℝ} (P : PositionSet rho) : Type :=
  {z : Vec // z ∈ P.points}

end ArcsFold.Count

-- Source CountDefs.lean: Count.CompanionChoice
namespace ArcsFold.Count
abbrev CompanionChoice {rho : ℝ} (P : PositionSet rho) := _root_.Count.CompanionChoice P

end ArcsFold.Count

-- Source DirtyDefs.lean: Dirty.Data
namespace ArcsFold.Dirty
open ArcsFold.Count
abbrev Data := _root_.Dirty.Data

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.P
namespace ArcsFold.Dirty
open ArcsFold.Count
variable (X : Data)
def P (i : Fin X.K) : Finset ℕ := (X.band i).filter Nat.Prime

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.Vb
namespace ArcsFold.Dirty
open ArcsFold.Count
variable (X : Data)
noncomputable def Vb (i : Fin X.K) : ℝ := ∑ p ∈ P X i, (1 : ℝ) / p

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.Kern
namespace ArcsFold.Dirty
open ArcsFold.Count
abbrev Kern := _root_.Dirty.Kern

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.dZ
namespace ArcsFold.Dirty
open ArcsFold.Count
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.M1
namespace ArcsFold.Dirty
open ArcsFold.Count
def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}

end ArcsFold.Dirty

-- Source DirtyDefs.lean: Dirty.cmpM1
namespace ArcsFold.Dirty
open ArcsFold.Count
noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

end ArcsFold.Dirty

-- Source MvDefs.lean: ArcsMV.dpoly
namespace ArcsFold.ArcsMV
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsFold.ArcsMV

-- Source MvDefs.lean: ArcsMV.Ps
namespace ArcsFold.ArcsMV
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsFold.ArcsMV

-- Source ArcL2Defs.lean: ArcsAL.sPart
namespace ArcsFold.ArcsAL
open Complex
noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.rPart
namespace ArcsFold.ArcsAL
open Complex
noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.Adm
namespace ArcsFold.ArcsAL
open Complex
def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.Mal
namespace ArcsFold.ArcsAL
open Complex
noncomputable def Mal (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((M : ℂ))⁻¹ * ArcsFold.ArcsMV.dpoly ⌊2 * M⌋₊
    (fun m : ℕ => if s0 ∣ m ∧ Nat.Coprime (m / s0) q then α m * χ (m / s0 : ℕ) else 0) t

end ArcsFold.ArcsAL

-- Source ArcL2Defs.lean: ArcsAL.Nbe
namespace ArcsFold.ArcsAL
open Complex
noncomputable def Nbe (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ArcsFold.ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t

end ArcsFold.ArcsAL

-- Source ArcL2Targets.lean: ArcsAL.MvMajBody
namespace ArcsFold.ArcsAL
open ArcsFold.ArcsMV
def MvMajBody : Prop :=
  ∀ C cX : ℝ, 0 ≤ C → 0 < cX → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (M N T0 T : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x → 0 ≤ T →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))

end ArcsFold.ArcsAL

-- Source ArcL2Targets.lean: ArcsAL.ArcL2Body
namespace ArcsFold.ArcsAL
open ArcsFold.ArcsMV
def ArcL2Body : Prop :=
  ∀ Bq Bt C Ad κ ϑ cX : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < Ad → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 →
    0 < cX →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) → (∀ p : ℕ, ‖w p‖ ≤ 1) →
        Adm x κ M α →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

end ArcsFold.ArcsAL

-- Source EngineB.lean: Engine.BFirst
namespace ArcsFold.Engine
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : ArcsFold.Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))

end ArcsFold.Engine

-- Source EngineB.lean: Engine.BHyp
namespace ArcsFold.Engine
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : ArcsFold.Dirty.Data) (hX : X.K = K0) (k : ArcsFold.Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y

end ArcsFold.Engine

-- Source RootTargets461.lean: EngineRoot.RootHyp
namespace ArcsFold.EngineRoot
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine
def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
  Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
  (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ

end ArcsFold.EngineRoot

-- Source EndDefs.lean: EngineEnd.sig
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
noncomputable def sig (σ : ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, σ p

end ArcsFold.EngineEnd

-- Source EndDefs.lean: EngineEnd.Tup
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
abbrev Tup (X : Data) : Type := (i : Fin X.K) → {p : ℕ // p ∈ P X i}

end ArcsFold.EngineEnd

-- Source EndDefs.lean: EngineEnd.aval
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
def aval {X : Data} (a : Tup X) : ℕ := ∏ i, (a i).1

end ArcsFold.EngineEnd



/-!
# The analytic reductions of the major arcs (ArcRed; the paper lines 1043-1075). Definitions.

Imports the frozen `ArcL2Targets` (namespace `ArcsAL`: `Mal`, `Nbe`, `Adm`, `MvMajBody`, `ArcL2Body`) and the
frozen `HeadDefs` (through it `EndDefs`: `ArcsFold.EngineEnd.Tup`, `aval`, `sig`; `DirtyDefs`: `ArcsFold.Dirty.Data`, `Kern`,
`P`, `Vb`; `EngineB`: `ArcsFold.Engine.BHyp`; `RootTargets461`: `ArcsFold.EngineRoot.RootHyp`). Only definitions; no proofs.

The paper's `B_λ` (line 1054) and its analogue in `Q_2` differ only in the data: a coefficient on primes
(`ξ̄ χ_b` or `ξ χ_a`), and the real number in the additive phase (`νλ` or `-νλ`). So one object serves both:

* `Bl X Y η μ ρ t = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}`, with `ρ(b) = sig ρ b`
 the product of `ρ(p)` over the primes of `b`, and `A_T` = `Tup X` (one prime from each band).
 The paper's `B_λ` is `Bl X Y η (νλ) (p ↦ conj ξ(p) · χ_b(p))`.
* `Qp … t = Bl · Mal · Nbe`, the paper's `Q_1` (line 1057); `Q_2` is `Qp` at the second data set.
* `etaNV`, `psiNV`: the smooth cutoffs of the audited non-vacuity instance of Headline
 (`EngineHead.nonvacHEta`, `nonvacHPsi`), repeated here for `NonVacB`.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd ArcsFold.ArcsAL Complex

/-- `B(t) = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}` (line 1054). -/
noncomputable def Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
    ∑ b : Tup X, sig ρ (aval b) * ((η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I)

/-- `Q(t) = B(t) M_α^{(s_0)}(t) N_β(t)` (line 1057). -/
noncomputable def Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) : ℂ :=
  Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t

/-- A smooth cutoff, positive exactly on `(1, 4)`, equal to `1` on `[2, 3]`. -/
noncomputable def etaNV : ℝ → ℝ :=
  (⟨1, 3 / 2, by norm_num, by norm_num⟩ : ContDiffBump (5 / 2 : ℝ))

/-- A smooth cutoff, equal to `1` on `[-4, 4]`, supported in `[-5, 5]`. -/
noncomputable def psiNV : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

end ArcsFold.ArcsMJ
end


-- 原模块 ArcsFoldTargets
section
/-!
# Target shapes of ArcRed (the paper lines 1043-1075). Statements only.

* `ArcL2B := ArcL2Body → ArcL2BBody`: (eq:arcL2) as printed, with `B` in place of `P_s` (lines 1071-1075:
 `ĝ`, the prime of band 1, Minkowski), for the generic data of `Bl`. The exponents of `q ≤ L^{Bq}`,
 `|t| ≤ MN·L^{Bt}` and `|μ| ≤ L^{Bm}` are free; the paper's are `A_0 + 1`, `A_0 + 2` and `A_0 + 1`.
* `KerInv`: the Fourier inversion of lines 1043-1051. For `ψ0` smooth of compact support (the paper's
 `ψ_ν`) and every `j`, constants `CF`, `X0` such that for `Λ ≥ 1`, `X ≥ X0`, `|λ| ≤ Λ` there is `F` with
 `|F(v,s)| ≤ CF (1 + |v|/Λ)^{-j} (1 + |s|/Λ)^{-j}` and
 `ψ0(X(w-w')) e(λX(w-w')) = X^{-1} ∬ F(t/X, s) w^{it} (w')^{i(s-t)} dt ds` for `w, w' ∈ [1,16]`.
 `F` may depend on `j`. The integrability of `(s,t) ↦ F(t/X, s)` is part of the conclusion.
* `ArcInt := MvMajBody → ArcL2BBody → ArcIntBody`: the bound for (eq:arcint) (line 1066 and the
 sentences after it), `≤ K·CF·L^{-A}(s_1 s_2)^{-1/2}`, for every continuous `F` with the decay above at the
 scale `L^{Bd}` and the exponent `j` that the statement supplies, and for two independent data sets.
* `NonVacB`: the hypotheses of `ArcL2BBody` hold together, for every `C_♭ ≥ 1` and arbitrarily large `x`, in
 the form in which the downstream module meets them (`RootHyp` at the audited parameters of Headline),
 with the integral positive.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV Complex

/-- (eq:arcL2) as printed, for the generic `Bl`. -/
def ArcL2BBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bt Bm C Ad cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < Ad →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ| ≤ Real.log x ^ Bm → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
        Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

/-- ArcL2B: (eq:arcL2) as printed from its reduced form (closed in ArcL2). -/
def ArcL2B : Prop := ArcL2Body → ArcL2BBody

/-- The Fourier inversion of lines 1043-1051. -/
def KerInv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 → ∀ j : ℕ,
    ∃ CF X0 : ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Λ) ^ (-(j : ℝ)) * (1 + |s| / Λ) ^ (-(j : ℝ))) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          ((ψ0 (X * (w - w')) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
            ((X : ℂ))⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)

/-- The bound for (eq:arcint), for two independent data sets and every `F` with the decay of `KerInv`. -/
def ArcIntBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ (j : ℕ) (Cflat0 : ℝ), ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
            Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
            Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
            ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
          K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- ArcInt: the bound for (eq:arcint) from (eq:mvmaj) and the printed (eq:arcL2). -/
def ArcInt : Prop := MvMajBody → ArcL2BBody → ArcIntBody

/-- Non-vacuity of `ArcL2BBody`, at the audited parameters of Headline (`K0 = 21`, `c = 2`,
`κ = 1/10`, `θ = 3/10`, `A0 = 2`, `cY = cθ = ηm = 1`), for every `C_♭ ≥ 1` and arbitrarily large `x`, under
`RootHyp` with `k.η = etaNV`, `X.J = ⌊L^κ⌋` and `β` on `Z`-sifted integers (as Headline and the
downstream module require), with `q ≥ 3`, `s0 ≥ 2`, `μ ≠ 0`, `χm` non-principal and the integral positive. -/
def NonVacB : Prop :=
  ∀ Bq Bt Bm C cX Cflat : ℝ, 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X : Data) (hX : X.K = 21) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp 21 (by norm_num) 2 (1 / 10) (3 / 10) 2 Cflat 1 1 1 (Real.log x) psiNV X hX k ∧
        k.η = etaNV ∧ X.J = ⌊Real.log x ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : Fin X.K, (1 / 32 : ℝ) ≤ Vb X i) ∧
        3 ≤ q ∧ (q : ℝ) ≤ Real.log x ^ Bq ∧ 2 ≤ s0 ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧ χm ≠ 1 ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        μ ≠ 0 ∧ |μ| ≤ Real.log x ^ Bm ∧ (∀ p : ℕ, ‖ρ p‖ ≤ 1) ∧
        Adm x (1 / 10) M α ∧
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - (1 / 10 : ℝ))) → ¬ (p : ℤ) ∣ n) ∧
        (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) ∧
        0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y etaNV μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2

end ArcsFold.ArcsMJ
end


-- 原模块 ArcsFoldPlan
section
/-!
Statements only for the analytic major-arc reductions, the paper lines 1043-1075.
Every exported declaration is a closed Prop. No target or intermediate is proved here.
Local lets specify the actual functions, sets and normalizations being asserted.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV Complex MeasureTheory

/-- Line 1071: angular-frequency Mellin inversion, with the constant before mu. -/
def GHat : Prop :=
  ∀ η0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ μ : ℝ,
      let g : ℝ → ℂ := fun y => (y * η0 y : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ))
      ∃ gh : ℝ → ℂ,
        (∀ u : ℝ,
          Integrable (fun v : ℝ => g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
          gh u = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ v : ℝ, g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
        Integrable gh ∧
        (∫ u : ℝ, ‖gh u‖) ≤ Cg * (1 + |μ|) ^ (2 : ℕ) ∧
        ∀ y : ℝ, 0 < y →
          Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
          g y = ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)

/-- Line 1073: factorization for any integrable inversion witness supplied by GHat. -/
def BlFactor : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 0 ≤ Cflat → 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    ∀ (η0 : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (gh : ℝ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → Integrable gh →
      (∀ y : ℝ, 0 < y →
        Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
        (y * η0 y : ℝ) * Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ)) =
          ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) →
      let S : Fin X.K → ℝ → ℂ := fun i τ =>
        ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ ArcsFold.Dirty.P X i,
          ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)
      (∀ (i : Fin X.K) (τ : ℝ), ‖S i τ‖ ≤ 1) ∧
      ∀ t : ℝ,
        Integrable (fun u : ℝ => gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
          ∏ i : Fin X.K, S i (t + u)) ∧
        Bl X k.Y η0 μ ρ t =
          ∫ u : ℝ, gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
            ∏ i : Fin X.K, S i (t + u)

/-- Line 1066, (U4): also covers zero bands and zero bands count. -/
def BlSup : Prop :=
  ∀ η0 : ℝ → ℝ, Continuous η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∀ (X : Data) (Y μ : ℝ) (ρ : ℕ → ℂ),
      0 < Y → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
      ∀ t : ℝ, ‖Bl X Y η0 μ ρ t‖ ≤ 4 * sSup (Set.range (fun y : ℝ => |η0 y|))

/-- Line 1075: any band's dyadic pieces, including all P/Pset/w requirements of ArcL2Body. -/
def Pieces : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L θ : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 1 ≤ Cflat → Real.exp 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) →
    ∀ (ρ : ℕ → ℂ), (∀ p : ℕ, ‖ρ p‖ ≤ 1) → ∀ i : Fin X.K,
      let Pval : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i)
      let Pset : ℕ → Finset ℕ := fun n => (ArcsFold.Dirty.P X i).filter
        (fun p : ℕ => Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n)
      let weight : ℕ → ℕ → ℂ := fun n p =>
        if Pval n ≤ (p : ℝ) then ρ p * (Pval n : ℂ) / (p : ℂ) else 0
      ∃ Iset : Finset ℕ,
        (Iset.card : ℝ) ≤ 2 * L ^ θ ∧
        ArcsFold.Dirty.P X i = Iset.biUnion Pset ∧
        (∀ n ∈ Iset, ∀ m ∈ Iset, n ≠ m → Disjoint (Pset n) (Pset m)) ∧
        (∀ n ∈ Iset,
          0 < Pval n ∧ L ^ Cflat ≤ 2 * Pval n ∧
          Real.log (Pval n) ≤ c * X.w i ∧ Real.log (Pval n) ≤ L ^ θ ∧
          (∀ p ∈ Pset n, p.Prime ∧ Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n) ∧
          (∀ p : ℕ, ‖weight n p‖ ≤ 1) ∧
          (∀ p ∈ Pset n, weight n p = ρ p * (Pval n : ℂ) / (p : ℂ))) ∧
        ∀ τ : ℝ,
          (∑ p ∈ ArcsFold.Dirty.P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
            ∑ n ∈ Iset, ArcsFold.ArcsMV.Ps (Pval n) (Pset n) (weight n) τ

/-- Line 1047: a uniform compact rectangle and mixed derivatives before oscillatory parameters. -/
def KDeriv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∃ (φ0 : ℝ → ℝ) (X0 R : ℝ) (D : ℕ → ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ0 ∧ HasCompactSupport φ0 ∧
      (∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ0 y = 0) ∧
      (∀ y : ℝ, 1 ≤ y → y ≤ 16 → φ0 y = 1) ∧
      1 ≤ X0 ∧ 0 < R ∧ (∀ j1 j2 : ℕ, 0 < D j1 j2) ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K : ℝ → ℝ → ℂ := fun z ζ =>
          (φ0 (Real.exp z) * φ0 (Real.exp (z + ζ / X)) : ℝ) *
          (ψ0 (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) *
          Complex.exp (2 * Real.pi * I *
            ((lam * (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) : ℂ))
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) ∧
        HasCompactSupport (Function.uncurry K) ∧
        tsupport (Function.uncurry K) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ∧
        ∀ (j1 j2 : ℕ) (z ζ : ℝ),
          ‖iteratedDeriv j1 (fun z' : ℝ =>
              iteratedDeriv j2 (fun ζ' : ℝ => K z' ζ') ζ) z‖ ≤
            D j1 j2 * Λ ^ (j1 + j2)

/-- Lines 1049-1051 and 1066: fit at Lambda=(log x)^Bd, for every j, hence the supplied j. -/
def ArcIntFit : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∀ Bd : ℝ, 0 < Bd → ∀ j : ℕ,
      ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
        1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤
            CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
              (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ0 ((M * N) * (w - w')) : ℝ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)

/-- Line 1066: full and tail integrability, and the tail saving; j is chosen before Cflat. -/
def ArcIntTail : Prop :=
  BlSup → MvMajBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ, 4 < (j : ℝ) → A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
        Integrable (fun p : ℝ × ℝ =>
          if Rcut < |p.1| ∨ M * N * Rcut < |p.2| then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if Rcut < |s| ∨ M * N * Rcut < |t| then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- Line 1066: the central rectangle; valid for every natural j before Cflat. -/
def ArcIntMain : Prop :=
  ArcL2BBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ,
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ =>
          if |p.1| ≤ Rcut ∧ |p.2| ≤ M * N * Rcut then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if |s| ≤ Rcut ∧ |t| ≤ M * N * Rcut then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- Lines 1071-1075: the printed L2 target from the Mellin and dyadic intermediates. -/
def ArcL2BAssembly : Prop := GHat → BlFactor → Pieces → ArcL2B

/-- Lines 1047-1051: compact smooth mixed derivative control implies the kernel target. -/
def KerInvAssembly : Prop := KDeriv → KerInv

/-- Line 1066: splitting the full integrable function into tail and central rectangle. -/
def ArcIntAssembly : Prop := BlSup → ArcIntTail → ArcIntMain → ArcInt

/-- Lines 1049-1051 and 1066: specialization at the common logarithmic scale. -/
def FitAssembly : Prop := KerInv → ArcIntFit

end ArcsFold.ArcsMJ
end


-- 原模块 ArcIntRoot824
section
-- (the paper line 1066): root of the target ArcsFold.ArcsMJ.ArcInt (n71).
-- It only applies the assumed frozen statements, in the order of --uses: n87, n77, n80, n81.

namespace ArcIntRoot824

theorem arcInt_of_parts (hAsm : ArcsFold.ArcsMJ.ArcIntAssembly)
    (hSup : ArcsFold.ArcsMJ.BlSup) (hTail : ArcsFold.ArcsMJ.ArcIntTail)
    (hMain : ArcsFold.ArcsMJ.ArcIntMain) : ArcsFold.ArcsMJ.ArcInt :=
  hAsm hSup hTail hMain

end ArcIntRoot824
end


-- 原模块 ArcsFoldPins
section
/-!
# Pins of ArcRed, step 1 (the paper lines 1054, 1057, 640). Statements only; no proofs.

Imports the frozen `ArcRedTargets` and through it `ArcRedDefs` (`ArcsFold.ArcsMJ.Bl`, `Qp`, `etaNV`, `psiNV`),
`ArcL2Targets`, `ArcL2Defs` (`ArcsFold.ArcsAL.Mal`, `Nbe`), `HeadDefs`, `EndDefs` (`ArcsFold.EngineEnd.sig`, `Tup`, `aval`) and
`DirtyDefs` (`ArcsFold.Dirty.Data`, `P`, `Vb`). Every declaration below is a closed `Prop` definition; none is assumed.
`Pins` is their conjunction. Declarations marked (added) are not in the module's list for step 1.

* line 1054: `B_λ(t) = ∏_i V_i^{-1} Y^{-1} ∑_{b ∈ A_T} ξ̄(b) η(b/Y) e(νλ b/Y) χ_b(b) b^{it}`, here `Bl`;
* line 1057: `Q_1 = B_λ M_α^{(s_0)} N_β`, here `Qp`;
* line 640: `η` smooth on `[1, 4]`, `ψ_1 ∈ C_c^∞`, `ψ_1 = 1` on `[-4, 4]`; `etaNV`, `psiNV` are the cutoffs
 `EngineHead.nonvacHEta`, `nonvacHPsi` of Headline (HeadNonvac605.lean lines 13-19, values at
 lines 37 and 56).

A Dirichlet character `χ : DirichletCharacter ℂ q` is a `MulChar (ZMod q) ℂ`; it is applied to a natural `n`
through the cast `ℕ → ZMod q`, written here `χ (n : ZMod q)`. The smoothness order is written
`((⊤ : ℕ∞) : WithTop ℕ∞)`, the `C^∞` order (the same term as `(⊤ : ℕ∞)` in the target shapes).
-/

namespace ArcsFold.ArcsMJPins

open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ

/-- `sig ρ (p1 p2) = ρ p1 · ρ p2` for distinct primes `p1, p2`, and `sig ρ 1 = 1`. -/
def SigMul : Prop :=
  (∀ (ρ : ℕ → ℂ) (p1 p2 : ℕ), p1.Prime → p2.Prime → p1 ≠ p2 → sig ρ (p1 * p2) = ρ p1 * ρ p2) ∧
    (∀ ρ : ℕ → ℂ, sig ρ 1 = 1)

/-- (added) `sig` runs over the prime factors without multiplicity: `sig ρ p = ρ p` and `sig ρ (p ^ 2) = ρ p`
for a prime `p`, and `sig ρ 0 = 1` (`Nat.primeFactors 0 = ∅`). -/
def SigEdge : Prop :=
  (∀ (ρ : ℕ → ℂ) (p : ℕ), p.Prime → sig ρ p = ρ p ∧ sig ρ (p ^ 2) = ρ p) ∧ (∀ ρ : ℕ → ℂ, sig ρ 0 = 1)

/-- For squarefree `n` and a Dirichlet character `χ` modulo `q` (any natural `q`):
`sig (p ↦ conj (ξ p) · χ p) n = conj (sig ξ n) · χ n`, with `χ` applied to naturals through `ℕ → ZMod q`. -/
def SigConjChar : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (n : ℕ), Squarefree n →
    sig (fun p : ℕ => starRingEnd ℂ (ξ p) * χ (p : ZMod q)) n = starRingEnd ℂ (sig ξ n) * χ (n : ZMod q)

/-- (added) A Dirichlet character vanishes at every natural not coprime to its modulus (any natural `q`,
`q = 0` included): `χ (n : ZMod q) = 0`. -/
def CharOff : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ), ¬ Nat.Coprime n q → χ (n : ZMod q) = 0

/-- `Q = B · M_α^{(s_0)} · N_β` (line 1057): `Qp` unfolds to the product, by `rfl`. -/
def QpDef : Prop :=
  ∀ (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ),
    Qp X Y η μ ρ M N q s0 χm χk α β t = Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t

/-- `etaNV`: `C^∞`, zero outside `(1, 4)`, `etaNV 1 = 0`, `etaNV 2 = 1`, `etaNV 4 = 0`. -/
def EtaNV : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) etaNV ∧ (∀ y : ℝ, (y ≤ 1 ∨ 4 ≤ y) → etaNV y = 0) ∧
    etaNV 1 = 0 ∧ etaNV 2 = 1 ∧ etaNV 4 = 0

/-- (added) `etaNV` is positive on `(1, 4)`, takes values in `[0, 1]`, equals `1` on `[3/2, 7/2]`, and meets the
hypotheses of `ArcL2BBody` and of `RootHyp` (`ηm = 1`) in their exact forms. -/
def EtaNVMore : Prop :=
  (∀ y : ℝ, 1 < y → y < 4 → 0 < etaNV y) ∧ (∀ y : ℝ, 0 ≤ etaNV y ∧ etaNV y ≤ 1) ∧
    (∀ y : ℝ, 3 / 2 ≤ y → y ≤ 7 / 2 → etaNV y = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) etaNV ∧ (∀ y : ℝ, (y < 1 ∨ 4 < y) → etaNV y = 0) ∧ (∀ y : ℝ, |etaNV y| ≤ 1)

/-- `psiNV`: `C^∞` with compact support, `psiNV 0 = 1`, `psiNV 4 = 1`, `psiNV 5 = 0`. -/
def PsiNV : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psiNV ∧ HasCompactSupport psiNV ∧
    psiNV 0 = 1 ∧ psiNV 4 = 1 ∧ psiNV 5 = 0

/-- (added) `psiNV = 1` on `[-4, 4]`, `psiNV = 0` where `|x| ≥ 5`, `0 ≤ psiNV ≤ 1`, and the hypotheses of
`KerInv` on `ψ0` in their exact form. -/
def PsiNVMore : Prop :=
  (∀ x : ℝ, |x| ≤ 4 → psiNV x = 1) ∧ (∀ x : ℝ, 5 ≤ |x| → psiNV x = 0) ∧
    (∀ x : ℝ, 0 ≤ psiNV x ∧ psiNV x ≤ 1) ∧ ContDiff ℝ (⊤ : ℕ∞) psiNV ∧ HasCompactSupport psiNV

/-- One explicit value of `Bl` (line 1054). One band, `band = {3, 5}`, so `V = 1/3 + 1/5 = 8/15` and `Tup X` is
the two choices `b = 3`, `b = 5`. With `Y = 1`, `η y = y`, `μ = 1/4`, `ρ 3 = 1`, `ρ p = 2` for `p ≠ 3`, `t = 0`:
`e(3/4) = -i`, `e(5/4) = i`, and `Bl = (15/8)(1·3·(-i) + 2·5·i) = 105 i / 8`. -/
def BlValue : Prop :=
  ∀ X : Data, X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) →
    Bl X 1 (fun y : ℝ => y) (1 / 4) (fun p : ℕ => if p = 3 then 1 else 2) 0 = 105 / 8 * Complex.I

/-- (added) The same data at `Y = 2`, `η y = y`, `μ = 0`, `ρ = 1` and every real `t`:
`Bl = (15/8)(1/2)((3/2) 3^{it} + (5/2) 5^{it})`, with `n^{it} = exp(i t log n)`. -/
def BlValueT : Prop :=
  ∀ X : Data, X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) → ∀ t : ℝ,
    Bl X 2 (fun y : ℝ => y) 0 (fun _ : ℕ => 1) t =
      15 / 32 * (3 * Complex.exp (((t * Real.log 3 : ℝ) : ℂ) * Complex.I) +
        5 * Complex.exp (((t * Real.log 5 : ℝ) : ℂ) * Complex.I))

/-- (added) A data set as in `BlValue` exists, so `BlValue` and `BlValueT` are not vacuous. -/
def BlFixture : Prop := ∃ X : Data, X.K = 1 ∧ ∀ i : Fin X.K, X.band i = {3, 5}

/-- `Bl = 0` when some band has no prime (then `Tup X` is empty). -/
def BlEmpty : Prop :=
  ∀ (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → Bl X Y η μ ρ t = 0

/-- The pins of step 1. -/
def Pins : Prop :=
  SigMul ∧ SigEdge ∧ SigConjChar ∧ CharOff ∧ QpDef ∧ EtaNV ∧ EtaNVMore ∧ PsiNV ∧ PsiNVMore ∧ BlValue ∧
    BlValueT ∧ BlFixture ∧ BlEmpty

end ArcsFold.ArcsMJPins
end


-- 原模块 Fold812Pins
section
/-! unit : port of the local proof of the step-1 pins (n63, Rev790Pins.lean, sha256 57cf847c...)
to the frozen pins of the top-level audit-approved re-cut, `ArcsFold.ArcsMJPins.Pins` (ArcsFoldPins.lean, sha256 66c902c4..., n74).
Imports only `ArcsFoldPins` (closure: ArcsFoldTargets, ArcsFoldDefs and the retained DirtyDefs, DirtyGen, CountDefs,
RegDefs, plus Mathlib). The proof bodies are n63's; only the opened namespaces (`ArcsFold.*`; the retained `Count`
for the fixture, whose structure types `ArcsFold` aliases) and the declaration namespaces (`Fold812*`) are new.
Local file; not submitted to the gate. -/

open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ ArcsFold.ArcsMJPins Count

namespace Fold812

/-- The `C^∞` order is strictly below the analytic order `⊤ : WithTop ℕ∞`. -/
theorem smooth_ne_analytic : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ (⊤ : WithTop ℕ∞) := WithTop.coe_ne_top
theorem smooth_lt_analytic : ((⊤ : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) := WithTop.coe_lt_top _

/-- The short form `(⊤ : ℕ∞)` in the target shapes is the coerced `C^∞` order (definitional, by `Iff.rfl`). -/
theorem short_form_is_coe (f : ℝ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) f ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := Iff.rfl

/-! ### A `Data` with one band `{3, 5}` (own construction). -/

def fixPos : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    show Int.gcd (1 : ℤ) 0 = 1
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    simp only [tau, e1]
    norm_num

def fixW : CompanionChoice fixPos where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = e1 := Finset.mem_singleton.mp hz
    subst hz'
    show det e1 (0, 1) = 1
    rfl

def fixData : Data := ⟨1, 0, fun _ => {3, 5}, fun _ => 0, 0, fixPos, fixW⟩

theorem blFixture : BlFixture := ⟨fixData, rfl, fun _ => rfl⟩

/-! ### The explicit value `BlValue`, proved from the definition of `Bl`. -/

theorem exp_three_quarters :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4)) = -Complex.I := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4) =
      (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

theorem exp_five_quarters :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((5 : ℂ) / 4)) = Complex.I := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((5 : ℂ) / 4) =
      2 * (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

theorem blValue : BlValue := by
  intro X hK hband
  obtain ⟨K, J, band, w, ρ0, Zz, W⟩ := X
  simp only at hK hband
  subst hK
  set X : Data := ⟨1, J, band, w, ρ0, Zz, W⟩ with hXdef
  have hP : P X 0 = {3, 5} := by
    show (band 0).filter Nat.Prime = {3, 5}
    rw [hband 0]
    decide
  have hV : Vb X 0 = 1 / 3 + 1 / 5 := by
    unfold Vb
    rw [hP, Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    norm_num
  -- the sum over `Tup X` is the sum over the primes of the single band
  have hsum : ∀ f : ℕ → ℂ, (∑ b : Tup X, f (aval b)) = f 3 + f 5 := by
    intro f
    let e : Tup X ≃ {p : ℕ // p ∈ P X 0} := Equiv.piUnique (fun i : Fin 1 => {p : ℕ // p ∈ P X i})
    rw [Fintype.sum_equiv e _ (fun p : {p : ℕ // p ∈ P X 0} => f p.1)]
    · rw [← Finset.sum_subtype (P X 0) (fun _ => Iff.rfl) f, hP,
        Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    · intro b
      have hb : aval b = (b 0).1 := Fin.prod_univ_one (fun i : Fin 1 => (b i).1)
      rw [hb]
      rfl
  unfold Bl
  rw [hsum (fun n : ℕ => sig (fun p : ℕ => if p = 3 then 1 else 2) n *
      (((fun y : ℝ => y) ((n : ℝ) / 1) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * (n : ℝ) / 1 : ℝ) : ℂ)) *
      ((n : ℕ) : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))]
  rw [Fin.prod_univ_one, hV]
  simp only [sig, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors, Finset.prod_singleton]
  have e3 : Complex.exp (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((3 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      -Complex.I := by
    rw [show (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((3 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4) by push_cast; ring]
    exact exp_three_quarters
  have e5 : Complex.exp (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((5 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      Complex.I := by
    rw [show (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((5 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((5 : ℂ) / 4) by push_cast; ring]
    exact exp_five_quarters
  rw [e3, e5]
  simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
  push_cast
  field_simp
  ring_nf

/-! ### `BlEmpty`: no prime in some band gives an empty `Tup X`. -/

theorem blEmpty : BlEmpty := by
  intro X Y η μ ρ t ⟨i, hi⟩
  have hE : IsEmpty (Tup X) := ⟨fun b => by
    have h := (b i).2
    simp only [P, Finset.mem_filter] at h
    exact hi _ h.1 h.2⟩
  unfold Bl
  rw [Fintype.sum_empty, mul_zero]

/-! ### `SigConjChar` (squarefree `n`, any Dirichlet character, any modulus). -/

theorem sigConjChar : SigConjChar := by
  intro q χ ξ n hn
  unfold sig
  rw [Finset.prod_mul_distrib, map_prod (starRingEnd ℂ)]
  congr 1
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod, map_prod χ]

theorem sigMul : SigMul := by
  refine ⟨fun ρ p1 p2 h1 h2 hne => ?_, fun ρ => ?_⟩
  · unfold sig
    rw [Nat.primeFactors_mul h1.ne_zero h2.ne_zero, h1.primeFactors, h2.primeFactors,
      Finset.prod_union (Finset.disjoint_singleton.mpr hne), Finset.prod_singleton, Finset.prod_singleton]
  · simp [sig]

theorem qpDef : QpDef := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

end Fold812



/-! The required cutoff pins `EtaNV`, `PsiNV`, proved from the bump definitions (n63's proofs). -/
open ArcsFold.ArcsMJ ArcsFold.ArcsMJPins

namespace Fold812Cut

theorem etaNV_pin : EtaNV := by
  unfold EtaNV etaNV
  set f : ContDiffBump (5 / 2 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩ with hf
  refine ⟨f.contDiff, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist y (5 / 2)
    rw [Real.dist_eq]
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist (1 : ℝ) (5 / 2)
    rw [Real.dist_eq]; norm_num [abs_of_neg]
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |(2 : ℝ) - 5 / 2| ≤ 1
    norm_num [abs_of_neg]
  · apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist (4 : ℝ) (5 / 2)
    rw [Real.dist_eq]; norm_num

theorem psiNV_pin : PsiNV := by
  unfold PsiNV psiNV
  set f : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩ with hf
  refine ⟨f.contDiff, f.hasCompactSupport, ?_, ?_, ?_⟩
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |(0 : ℝ) - 0| ≤ 4
    norm_num
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |(4 : ℝ) - 0| ≤ 4
    norm_num
  · apply f.zero_of_le_dist
    show (5 : ℝ) ≤ dist (5 : ℝ) 0
    rw [Real.dist_eq]; norm_num

end Fold812Cut



/-! The added pins of ArcsFoldPins, proved from the definitions (n63's proofs). -/
open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ ArcsFold.ArcsMJPins

namespace Fold812More

theorem sigEdge : SigEdge := by
  refine ⟨fun ρ p hp => ⟨?_, ?_⟩, fun ρ => ?_⟩
  · simp [sig, hp.primeFactors]
  · simp [sig, Nat.primeFactors_prime_pow (by norm_num : (2 : ℕ) ≠ 0) hp]
  · simp [sig]

theorem charOff : CharOff := by
  intro q χ n h
  apply χ.map_nonunit
  rwa [ZMod.isUnit_iff_coprime]

theorem etaNVMore : EtaNVMore := by
  unfold EtaNVMore etaNV
  set f : ContDiffBump (5 / 2 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩ with hf
  refine ⟨?_, fun y => ⟨f.nonneg, f.le_one⟩, ?_, f.contDiff, ?_, fun y => ?_⟩
  · intro y h1 h4
    apply f.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq]
    show |y - 5 / 2| < 3 / 2
    rw [abs_lt]; constructor <;> linarith
  · intro y h1 h2
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |y - 5 / 2| ≤ 1
    rw [abs_le]; constructor <;> linarith
  · intro y hy
    apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist y (5 / 2)
    rw [Real.dist_eq]
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg f.nonneg]; exact f.le_one

theorem psiNVMore : PsiNVMore := by
  unfold PsiNVMore psiNV
  set f : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩ with hf
  refine ⟨?_, ?_, fun x => ⟨f.nonneg, f.le_one⟩, f.contDiff, f.hasCompactSupport⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  · intro x hx
    apply f.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact hx

theorem natcpow (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ((n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by norm_cast,
    ← Complex.ofReal_log (by positivity)]
  congr 1
  push_cast
  ring

theorem blValueT : BlValueT := by
  intro X hK hband t
  obtain ⟨K, J, band, w, ρ0, Zz, W⟩ := X
  simp only at hK hband
  subst hK
  set X : Data := ⟨1, J, band, w, ρ0, Zz, W⟩ with hXdef
  have hP : P X 0 = {3, 5} := by
    show (band 0).filter Nat.Prime = {3, 5}
    rw [hband 0]
    decide
  have hV : Vb X 0 = 1 / 3 + 1 / 5 := by
    unfold Vb
    rw [hP, Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    norm_num
  have hsum : ∀ f : ℕ → ℂ, (∑ b : Tup X, f (aval b)) = f 3 + f 5 := by
    intro f
    let e : Tup X ≃ {p : ℕ // p ∈ P X 0} := Equiv.piUnique (fun i : Fin 1 => {p : ℕ // p ∈ P X i})
    rw [Fintype.sum_equiv e _ (fun p : {p : ℕ // p ∈ P X 0} => f p.1)]
    · rw [← Finset.sum_subtype (P X 0) (fun _ => Iff.rfl) f, hP,
        Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    · intro b
      have hb : aval b = (b 0).1 := Fin.prod_univ_one (fun i : Fin 1 => (b i).1)
      rw [hb]
      rfl
  unfold Bl
  rw [hsum (fun n : ℕ => sig (fun _ : ℕ => (1 : ℂ)) n *
      (((fun y : ℝ => y) ((n : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((0 : ℝ) * (n : ℝ) / 2 : ℝ) : ℂ)) *
      ((n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I))]
  rw [Fin.prod_univ_one, hV, natcpow 3 (by norm_num) t, natcpow 5 (by norm_num) t]
  simp only [sig, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors, Finset.prod_singleton,
    zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul]
  push_cast
  ring

end Fold812More



theorem Fold812Pins.pins : ArcsFold.ArcsMJPins.Pins :=
  ⟨Fold812.sigMul, Fold812More.sigEdge, Fold812.sigConjChar, Fold812More.charOff,
    Fold812.qpDef, Fold812Cut.etaNV_pin, Fold812More.etaNVMore, Fold812Cut.psiNV_pin,
    Fold812More.psiNVMore, Fold812.blValue, Fold812More.blValueT, Fold812.blFixture,
    Fold812.blEmpty⟩
end


-- 原模块 FoldAsm811
section
-- unit: ArcIntAsm795.lean (sha256 e4b4fc5a0e66a639...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. `ArcsFold.ArcsMJ.ArcIntAssembly := BlSup → ArcIntTail → ArcIntMain → ArcInt` (the paper line 1066).
The full double integral is the sum of the tail part and the central-rectangle part (exact complements),
each integrable on `ℝ × ℝ`, so the iterated integral splits by `integral_prod` and `integral_add`.
j = ⌊2(A + 2Bd + 2C + 4)⌋₊ + 5 is chosen before Cflat0 = max(Cflat0_tail, Cflat0_main).
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

/-- Iterated integral of an integrable function on `ℝ × ℝ` equals the integral on the product. -/
theorem iter_eq_prod (f : ℝ → ℝ → ℂ) (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s : ℝ, ∫ t : ℝ, f s t) = ∫ p : ℝ × ℝ, f p.1 p.2 :=
  (integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hf).symm

/-- The choice of `j`. -/
theorem exists_j (A Bd C : ℝ) : ∃ j : ℕ, 4 < (j : ℝ) ∧ A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 := by
  refine ⟨⌊2 * (A + 2 * Bd + 2 * C + 4)⌋₊ + 5, ?_, ?_⟩
  · push_cast
    have := Nat.cast_nonneg (α := ℝ) ⌊2 * (A + 2 * Bd + 2 * C + 4)⌋₊
    linarith
  · push_cast
    have h := Nat.lt_floor_add_one (2 * (A + 2 * Bd + 2 * C + 4))
    linarith

theorem arcIntAssembly : ArcsFold.ArcsMJ.ArcIntAssembly := by
  intro hBlSup hTail hMain hMv hL2B
  intro K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA hcY hcX hv0
  obtain ⟨j, hj4, hjA⟩ := exists_j A Bd C
  obtain ⟨Cf1, hT⟩ := hTail hBlSup hMv K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1
    hθ0 hθ1 hBq hBd hC hA hcY hcX hv0 j hj4 hjA
  obtain ⟨Cf2, hM⟩ := hMain hL2B K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1
    hθ0 hθ1 hBq hBd hC hA hcY hcX hv0 j
  refine ⟨j, max Cf1 Cf2, ?_⟩
  intro Cflat hCflat
  obtain ⟨K1, x1, h1⟩ := hT Cflat (le_of_max_le_left hCflat)
  obtain ⟨K2, x2, h2⟩ := hM Cflat (le_of_max_le_right hCflat)
  refine ⟨K1 + K2, max x1 x2, ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2'
    hF hFb
  have t1 := h1 x (le_of_max_le_left hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2
    α1 β1 α2 β2 F hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2
    hβ1 hβ1' hβ2 hβ2' hF hFb
  have t2 := h2 x (le_of_max_le_right hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2
    α1 β1 α2 β2 F hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2
    hβ1 hβ1' hβ2 hβ2' hF hFb
  dsimp only at t1 t2
  obtain ⟨hInt, hIntT, hBT⟩ := t1
  obtain ⟨hIntM, hBM⟩ := t2
  set H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
    Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
    Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
    ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)) with hHdef
  set R : ℝ := Real.log x ^ (Bd + 1) with hRdef
  set G1 : ℝ → ℝ → ℂ := fun s t => if R < |s| ∨ M * N * R < |t| then H s t else 0 with hG1
  set G2 : ℝ → ℝ → ℂ := fun s t => if |s| ≤ R ∧ |t| ≤ M * N * R then H s t else 0 with hG2
  have hsplit : ∀ s t : ℝ, H s t = G1 s t + G2 s t := by
    intro s t
    simp only [hG1, hG2]
    by_cases h : R < |s| ∨ M * N * R < |t|
    · have h' : ¬ (|s| ≤ R ∧ |t| ≤ M * N * R) := by
        rintro ⟨ha, hb⟩
        rcases h with h | h <;> linarith
      rw [ite_eq_left h, ite_eq_right h']
      ring
    · have h' : |s| ≤ R ∧ |t| ≤ M * N * R := by
        push_neg at h
        exact h
      rw [ite_eq_right h, ite_eq_left h']
      ring
  have hG1i : Integrable (fun p : ℝ × ℝ => G1 p.1 p.2) := hIntT
  have hG2i : Integrable (fun p : ℝ × ℝ => G2 p.1 p.2) := hIntM
  have key : (∫ s : ℝ, ∫ t : ℝ, H s t) =
      (∫ s : ℝ, ∫ t : ℝ, G1 s t) + ∫ s : ℝ, ∫ t : ℝ, G2 s t := by
    rw [iter_eq_prod H hInt, iter_eq_prod G1 hG1i, iter_eq_prod G2 hG2i,
      ← integral_add hG1i hG2i]
    congr 1
    funext p
    exact hsplit p.1 p.2
  show ‖∫ s : ℝ, ∫ t : ℝ, H s t‖ ≤ (K1 + K2) * CF * Real.log x ^ (-A) /
      Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
  rw [key]
  calc ‖(∫ s : ℝ, ∫ t : ℝ, G1 s t) + ∫ s : ℝ, ∫ t : ℝ, G2 s t‖
      ≤ ‖∫ s : ℝ, ∫ t : ℝ, G1 s t‖ + ‖∫ s : ℝ, ∫ t : ℝ, G2 s t‖ := norm_add_le _ _
    _ ≤ K1 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) +
        K2 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := add_le_add hBT hBM
    _ = (K1 + K2) * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by ring

end ArcIntFold811
end


-- 原模块 FoldMixing810
section
open MeasureTheory Complex

namespace FoldMixing810

lemma weighted_cauchy {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h f : α → ℝ} (hh : Integrable h ν) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Integrable (fun x => h x * f x) ν)
    (hf2 : Integrable (fun x => h x * (f x) ^ 2) ν) :
    (∫ x, h x * f x ∂ν) ^ 2 ≤ (∫ x, h x ∂ν) * ∫ x, h x * (f x) ^ 2 ∂ν := by
  have hquad : ∀ z : ℝ, 0 ≤ (∫ x, h x ∂ν) * (z * z) +
      (-2 * ∫ x, h x * f x ∂ν) * z + ∫ x, h x * (f x) ^ 2 ∂ν := by
    intro z
    have hn : 0 ≤ ∫ x, h x * (z - f x) ^ 2 ∂ν :=
      integral_nonneg (fun x => mul_nonneg (hh0 x) (sq_nonneg _))
    have he : (fun x => h x * (z - f x) ^ 2) =
        fun x => h x * (z * z) + (h x * f x) * (-2 * z) + h x * (f x) ^ 2 := by
      funext x; ring
    have hi0 : Integrable (fun x => h x * (z * z)) ν := hh.mul_const _
    have hi1 : Integrable (fun x => (h x * f x) * (-2 * z)) ν := hf.mul_const _
    have his : Integrable (fun x => h x * (z * z) + (h x * f x) * (-2 * z)) ν := hi0.add hi1
    rw [he, integral_add his hf2, integral_add hi0 hi1, integral_mul_const,
      integral_mul_const] at hn
    nlinarith
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith

lemma norm_integral_sq_le {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ u, ‖f u‖ ≤ 1) :
    ‖∫ u, g u * f u‖ ^ 2 ≤
      (∫ u, ‖g u‖) * ∫ u, ‖g u‖ * ‖f u‖ ^ 2 := by
  have hi1 : Integrable (fun u => ‖g u‖ * ‖f u‖) :=
    hg.norm.mul_bdd (c := 1) hf.norm.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => by
      simpa only [norm_norm] using hb u))
  have hi2 : Integrable (fun u => ‖g u‖ * ‖f u‖ ^ 2) :=
    hg.norm.mul_bdd (c := 1) (hf.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (f u), hb u]))
  have hnorm := norm_integral_le_integral_norm (μ := volume) (fun u => g u * f u)
  simp_rw [norm_mul] at hnorm
  have hsq : ‖∫ u, g u * f u‖ ^ 2 ≤ (∫ u, ‖g u‖ * ‖f u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hsq.trans (weighted_cauchy hg.norm (fun u => norm_nonneg _) hi1 hi2)

lemma mixing_bound {ν : Measure ℝ} [SFinite ν] {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hb : ∀ u t, ‖f u t‖ ≤ 1) {W : ℝ → ℝ} (hW : Integrable W ν)
    (hW0 : ∀ t, 0 ≤ W t) {R : ℝ}
    (hR : ∀ u, (∫ t, ‖f u t‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖∫ u, g u * f u t‖ ^ 2 * W t ∂ν) ≤ (∫ u, ‖g u‖) ^ 2 * R := by
  let H : ℝ × ℝ → ℝ := fun p => ‖g p.1‖ * (‖f p.1 p.2‖ ^ 2 * W p.2)
  have hprod : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * W p.2) (volume.prod ν) :=
    hg.norm.mul_prod hW
  have hHi : Integrable H (volume.prod ν) := by
    apply hprod.mono
    · exact hg.norm.aestronglyMeasurable.comp_fst.mul
        ((hf.norm.pow 2).aestronglyMeasurable.mul hW.aestronglyMeasurable.comp_snd)
    · apply Filter.Eventually.of_forall
      intro p
      dsimp [H]
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (hW0 p.2))),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (hW0 p.2))]
      have hsq : ‖f p.1 p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f p.1 p.2), hb p.1 p.2]
      nlinarith [mul_nonneg (norm_nonneg (g p.1)) (hW0 p.2),
        mul_nonneg (mul_nonneg (norm_nonneg (g p.1)) (hW0 p.2)) (show 0 ≤ 1 - ‖f p.1 p.2‖ ^ 2 by linarith)]
  have hi : Integrable (fun t => ∫ u, H (u,t)) ν := hHi.integral_prod_right
  have hpoint : ∀ t, ‖∫ u, g u * f u t‖ ^ 2 * W t ≤ (∫ u, ‖g u‖) * ∫ u, H (u,t) := by
    intro t
    have hft : Continuous (fun u => f u t) := hf.comp (continuous_id.prodMk continuous_const)
    have hs := mul_le_mul_of_nonneg_right (norm_integral_sq_le hg hft (fun u => hb u t)) (hW0 t)
    have he : (∫ u, H (u,t)) = (∫ u, ‖g u‖ * ‖f u t‖ ^ 2) * W t := by
      simp only [H, ← mul_assoc]
      exact integral_mul_const _ _
    rw [he]
    nlinarith
  have hleft0 : ∀ᵐ t ∂ν, 0 ≤ ‖∫ u, g u * f u t‖ ^ 2 * W t :=
    Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW0 t))
  calc
    _ ≤ ∫ t, (∫ u, ‖g u‖) * (∫ u, H (u,t)) ∂ν :=
      integral_mono_of_nonneg hleft0
        (hi.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = (∫ u, ‖g u‖) * ∫ u, ∫ t, H (u,t) ∂ν := by
      rw [integral_const_mul]
      congr 1
      exact (integral_integral_swap (μ := volume) (ν := ν)
        (f := fun u t => H (u,t)) hHi).symm
    _ ≤ (∫ u, ‖g u‖) ^ 2 * R := by
      have he : ∀ u, (∫ t, H (u,t) ∂ν) = ‖g u‖ * ∫ t, ‖f u t‖ ^ 2 * W t ∂ν := by
        intro u
        exact integral_const_mul (μ := ν) ‖g u‖ (fun t => ‖f u t‖ ^ 2 * W t)
      have hn : 0 ≤ ∫ u, ‖g u‖ := integral_nonneg (fun u => norm_nonneg _)
      have hle : (∫ u, ∫ t, H (u,t) ∂ν) ≤ (∫ u, ‖g u‖) * R := by
        rw [← integral_mul_const]
        apply integral_mono hHi.integral_prod_left (hg.norm.mul_const R)
        intro u
        change (∫ t, H (u,t) ∂ν) ≤ ‖g u‖ * R
        rw [he]
        exact mul_le_mul_of_nonneg_left (hR u) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hle hn]


lemma finite_sum_bound {ι : Type*} (J : Finset ι) {ν : Measure ℝ}
    {F : ι → ℝ → ℂ} {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t)
    (hi : ∀ n ∈ J, Integrable (fun t => ‖F n t‖ ^ 2 * W t) ν)
    {R : ℝ} (hR : ∀ n ∈ J, (∫ t, ‖F n t‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖∑ n ∈ J, F n t‖ ^ 2 * W t ∂ν) ≤ (J.card : ℝ) ^ 2 * R := by
  classical
  have hp : ∀ t, ‖∑ n ∈ J, F n t‖ ^ 2 * W t ≤
      (J.card : ℝ) * ∑ n ∈ J, ‖F n t‖ ^ 2 * W t := by
    intro t
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J (fun n => F n t)) 2
    have hsq := hnorm.trans (sq_sum_le_card_mul_sum_sq (s := J) (f := fun n => ‖F n t‖))
    have := mul_le_mul_of_nonneg_right hsq (hW t)
    simpa only [Finset.sum_mul, mul_assoc] using this
  calc
    _ ≤ ∫ t, (J.card : ℝ) * ∑ n ∈ J, ‖F n t‖ ^ 2 * W t ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW t)))
        ((integrable_finsetSum J hi).const_mul _) (Filter.Eventually.of_forall hp)
    _ = (J.card : ℝ) * ∑ n ∈ J, ∫ t, ‖F n t‖ ^ 2 * W t ∂ν := by
      rw [integral_const_mul, integral_finsetSum J hi]
    _ ≤ (J.card : ℝ) ^ 2 * R := by
      have hh := Finset.sum_le_sum hR
      simp only [Finset.sum_const, nsmul_eq_mul] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (J.card : ℝ) by positivity)]


end FoldMixing810
end


-- 原模块 FoldAssemblyHelpers810
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV

namespace FoldAssembly810

lemma phase_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ => (a : ℂ) ^ ((t : ℂ) * I)) := by
  simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0)]
  fun_prop

lemma dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (phase_continuous hn0)

lemma ps_continuous (P : ℝ) (A : Finset ℕ) (v : ℕ → ℂ)
    (hA : ∀ p ∈ A, p.Prime) : Continuous (Ps P A v) := by
  unfold Ps
  apply continuous_const.mul
  apply continuous_finsetSum
  intro p hp
  exact continuous_const.mul (phase_continuous (by exact_mod_cast (hA p hp).pos))

noncomputable def bandS (X : Data) (ρ : ℕ → ℂ) (i : Fin X.K) (t : ℝ) : ℂ :=
  ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)

lemma bandS_continuous (X : Data) (ρ : ℕ → ℂ) (i : Fin X.K) : Continuous (bandS X ρ i) := by
  unfold bandS
  apply continuous_const.mul
  apply continuous_finsetSum
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  exact (continuous_const.mul (phase_continuous (by exact_mod_cast hprime.pos))).div_const _

lemma norm_prod_le_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (i0 : ι) : ‖∏ i, a i‖ ≤ ‖a i0‖ := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hrest : ∏ i ∈ Finset.univ.erase i0, ‖a i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ha i)
  simpa using mul_le_mul_of_nonneg_left hrest (norm_nonneg (a i0))

lemma piece_integral_bound {X : Data} {ρ : ℕ → ℂ} {i : Fin X.K} {v0 : ℝ}
    (hv0 : 0 < v0) (hv : v0 ≤ Vb X i) {J : Finset ℕ} {pv : ℕ → ℝ}
    {ps : ℕ → Finset ℕ} {w : ℕ → ℕ → ℂ}
    (hsum : ∀ τ : ℝ, (∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
      ∑ n ∈ J, Ps (pv n) (ps n) (w n) τ)
    {ν : Measure ℝ} {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (u : ℝ)
    (hi : ∀ n ∈ J, Integrable (fun t => ‖Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t) ν)
    {R : ℝ} (hR : ∀ n ∈ J, (∫ t, ‖Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖bandS X ρ i (t + u)‖ ^ 2 * W t ∂ν) ≤ v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R := by
  have hV : 0 < Vb X i := hv0.trans_le hv
  have hiden : ∀ t, ‖bandS X ρ i (t + u)‖ ^ 2 * W t =
      (Vb X i)⁻¹ ^ 2 * (‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t) := by
    intro t
    simp only [bandS, hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hV, mul_pow, mul_assoc]
  simp_rw [hiden]
  rw [integral_const_mul]
  have hbound := FoldMixing810.finite_sum_bound J hW hi hR
  have hnonneg : 0 ≤ (∫ t, ‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν) :=
    integral_nonneg (fun t => mul_nonneg (sq_nonneg _) (hW t))
  have hinv : (Vb X i)⁻¹ ≤ v0⁻¹ := (inv_le_inv₀ hV hv0).mpr hv
  have hinvsq := pow_le_pow_left₀ (inv_nonneg.mpr hV.le) hinv 2
  calc
    _ ≤ v0⁻¹ ^ 2 * ∫ t, ‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν :=
      mul_le_mul_of_nonneg_right hinvsq hnonneg
    _ ≤ _ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbound (sq_nonneg v0⁻¹)


end FoldAssembly810
end


-- 原模块 FoldAssembly810
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV

namespace FoldAssembly810

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem assembly : ArcsFold.ArcsMJ.ArcL2BAssembly := by
  classical
  intro hG hFactor hPieces hAL
  intro K0 hK0 c κ θ Bq Bt Bm C Ad cY cX v0 η hη hηs hc hκ hκ1 hθ hθ1
    hBq hBt hBm hC hAd hcY hcX hv0
  obtain ⟨Cg, hCg, hG⟩ := hG η hη hηs
  let Ad' := Ad + θ + 2 * Bm
  have hAd' : 0 < Ad' := by dsimp [Ad']; positivity
  obtain ⟨CF0, hAL⟩ := hAL Bq Bt C Ad' κ θ cX hBq hBt hC hAd' hκ hκ1 hθ hθ1 hcX
  refine ⟨max 1 CF0, ?_⟩
  intro Cflat hCF
  have hCF1 : 1 ≤ Cflat := (le_max_left _ _).trans hCF
  obtain ⟨Ka, xa, hAL⟩ := hAL Cflat ((le_max_right _ _).trans hCF)
  let Kp := max Ka 1
  refine ⟨64 * Cg ^ 2 * Kp / v0 ^ 2, max xa (Real.exp (Real.exp 1)), ?_⟩
  intro x hx X hX k M N μ q s0 χm χk ρ α β hBH hw hV hq hqL hs0 hs0q hM hN hMN hμ hρ hα hβ hβb
  let L := Real.log x
  have hxbase : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxbase
  have hL : Real.exp 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos _) hxbase
  have hL1 : 1 ≤ L := (le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL1
  have hMp : 0 < M := (Real.rpow_pos_of_pos hx0 _).trans_le hM
  have hNp : 0 < N := (Real.rpow_pos_of_pos hx0 _).trans_le hN
  let T := M * N * L ^ Bt
  have hT : 0 < T := by dsimp [T]; positivity
  let ν : Measure ℝ := volume.restrict (Set.Icc (-T) T)
  let W : ℝ → ℝ := fun t => ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
  have hW0 : ∀ t, 0 ≤ W t := fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWc : Continuous W := by
    have hm : Continuous (Mal M q s0 χm α) := continuous_const.mul (dpoly_continuous _ _)
    have hn : Continuous (Nbe N q χk β) := continuous_const.mul (dpoly_continuous _ _)
    exact (hm.norm.pow 2).mul (hn.norm.pow 2)
  have hWi : Integrable W ν := hWc.continuousOn.integrableOn_Icc
  have hKp : 0 < Kp := lt_of_lt_of_le (by norm_num) (le_max_right Ka 1)
  let R := Kp * L ^ (-(2 * Ad')) / (s0 : ℝ)
  have hs0p : 0 < (s0 : ℝ) := by exact_mod_cast hs0
  have hRp : 0 < R := by dsimp [R]; positivity
  let i0 : Fin X.K := ⟨0, by omega⟩
  obtain ⟨gh, hghform, hghi, hghbound, hInv⟩ := hG μ
  obtain ⟨hS, hFactor⟩ := hFactor K0 hK0 c κ Cflat cY L X hX k hc
    (by linarith) hL1 hBH η μ ρ gh hρ hghi hInv
  change ∀ i t, ‖bandS X ρ i t‖ ≤ 1 at hS
  let pv : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i0)
  let ps : ℕ → Finset ℕ := fun n => (P X i0).filter
    (fun p : ℕ => pv n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * pv n)
  let wt : ℕ → ℕ → ℂ := fun n p => if pv n ≤ (p : ℝ) then ρ p * (pv n : ℂ) / (p : ℂ) else 0
  obtain ⟨J, hcard, hcover, hdis, hdata, hsum⟩ :=
    hPieces K0 hK0 c κ Cflat cY L θ X hX k hc hCF1 hL hBH hw ρ hρ i0
  have hpiece : ∀ u n, n ∈ J → (∫ t, ‖Ps (pv n) (ps n) (wt n) (t + u)‖ ^ 2 * W t ∂ν) ≤ R := by
    intro u n hn
    rcases hdata n hn with ⟨hp, hplo, hplog, hplogL, hps, hwt, hwtval⟩
    have ht := hAL x ((le_max_left _ _).trans hx) M N (pv n) u q s0 χm χk (ps n) (wt n) α β
      hq hqL hs0 hs0q hM hN hMN hplo hplogL hps hwt hα hβ hβb
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), ← integral_Icc_eq_integral_Ioc] at ht
    have hKa : Ka ≤ Kp := le_max_left _ _
    have hreplace : Ka * L ^ (-(2 * Ad')) / (s0 : ℝ) ≤ R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKa (Real.rpow_pos_of_pos hL0 _).le) hs0p.le
    apply le_trans ?_ hreplace
    simpa only [ν, W, mul_assoc] using ht
  have hpiecei : ∀ u n, n ∈ J → Integrable (fun t => ‖Ps (pv n) (ps n) (wt n) (t + u)‖ ^ 2 * W t) ν := by
    intro u n hn
    have hp : Continuous (Ps (pv n) (ps n) (wt n)) :=
      ps_continuous _ _ _ (fun p hp => ((hdata n hn).2.2.2.2.1 p hp).1)
    exact (((hp.comp (continuous_id.add continuous_const)).norm.pow 2).mul hWc).continuousOn.integrableOn_Icc
  have hY : 0 < k.Y := lt_of_lt_of_le (by norm_num) hBH.2.2.2.2.1
  let f : ℝ → ℝ → ℂ := fun u t => (k.Y : ℂ) ^ (-((u : ℂ) * I)) * ∏ i, bandS X ρ i (t + u)
  have hfc : Continuous (Function.uncurry f) := by
    have hy : Continuous (fun u : ℝ => (k.Y : ℂ) ^ (-((u : ℂ) * I))) := by
      simpa only [Function.comp_def, Complex.ofReal_neg, neg_mul] using
        (phase_continuous hY).comp continuous_neg
    exact (hy.comp continuous_fst).mul (continuous_finsetProd _ (fun i _ =>
      (bandS_continuous X ρ i).comp (continuous_snd.add continuous_fst)))
  have hf1 : ∀ u t, ‖f u t‖ ≤ ‖bandS X ρ i0 (t + u)‖ := by
    intro u t
    have hnY : ‖(k.Y : ℂ) ^ (-((u : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
      simp
    dsimp [f]
    rw [norm_mul, hnY, one_mul]
    exact norm_prod_le_factor _ (fun i => hS i (t + u)) i0
  have hfb : ∀ u t, ‖f u t‖ ≤ 1 := fun u t => (hf1 u t).trans (hS _ _)
  have hslice : ∀ u, (∫ t, ‖f u t‖ ^ 2 * W t ∂ν) ≤ v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R := by
    intro u
    have hi : Integrable (fun t => ‖bandS X ρ i0 (t + u)‖ ^ 2 * W t) ν :=
      ((((bandS_continuous X ρ i0).comp (continuous_id.add continuous_const)).norm.pow 2).mul hWc).continuousOn.integrableOn_Icc
    calc
      _ ≤ ∫ t, ‖bandS X ρ i0 (t + u)‖ ^ 2 * W t ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW0 t))) hi
          (Filter.Eventually.of_forall (fun t => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hf1 u t) 2) (hW0 t)))
      _ ≤ _ := piece_integral_bound hv0 (hV i0) hsum hW0 u (hpiecei u) (hpiece u)
  have hmix := FoldMixing810.mixing_bound hghi hfc hfb hWi hW0 hslice
  have htarget : (∫ t in (-T)..T, ‖ArcsFold.ArcsMJ.Bl X k.Y η μ ρ t‖ ^ 2 *
      ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
      (∫ u, ‖gh u‖) ^ 2 * (v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R) := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    convert hmix using 1
    congr 1
    funext t
    rw [(hFactor t).2]
    simp only [f, bandS, W, mul_assoc]
  have hLbm : 1 ≤ L ^ Bm := Real.one_le_rpow hL1 hBm.le
  have hH : (∫ u, ‖gh u‖) ≤ 4 * Cg * (L ^ Bm) ^ 2 := by
    have hs : (1 + |μ|) ^ 2 ≤ 4 * (L ^ Bm) ^ 2 := by nlinarith only [abs_nonneg μ, hμ, hLbm]
    exact hghbound.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs hCg.le])
  have hH0 : 0 ≤ ∫ u, ‖gh u‖ := integral_nonneg (fun u => norm_nonneg _)
  have hHsq := pow_le_pow_left₀ hH0 hH 2
  have hcardsq := pow_le_pow_left₀ (Nat.cast_nonneg J.card) hcard 2
  have hnum : (∫ u, ‖gh u‖) ^ 2 * (v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R) ≤
      (4 * Cg * (L ^ Bm) ^ 2) ^ 2 * (v0⁻¹ ^ 2 * (2 * L ^ θ) ^ 2 * R) := by
    apply mul_le_mul hHsq
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardsq (sq_nonneg _)) hRp.le
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hRp.le
    · exact sq_nonneg _
  apply htarget.trans (hnum.trans_eq ?_)
  have hpows : (L ^ Bm) ^ (4 : ℕ) * (L ^ θ) ^ (2 : ℕ) * L ^ (-(2 * Ad')) = L ^ (-(2 * Ad)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    dsimp [Ad']
    ring
  dsimp [R]
  calc
    _ = (64 * Cg ^ 2 * Kp / v0 ^ 2) *
        ((L ^ Bm) ^ (4 : ℕ) * (L ^ θ) ^ (2 : ℕ) * L ^ (-(2 * Ad'))) / (s0 : ℝ) := by ring
    _ = _ := by rw [hpows]


end FoldAssembly810
end


-- 原模块 FoldFactorAlgebra810
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd

namespace FoldProof810

lemma factor_band_mem_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : ArcsFold.Dirty.Data} {hX : X.K = K0} {k : ArcsFold.Dirty.Kern}
    (hB : ArcsFold.Engine.BHyp K0 hK0 c κ Cflat cY L X hX k)
    {i : Fin X.K} {p : ℕ} (hp : p ∈ ArcsFold.Dirty.P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := (Finset.mem_filter.mp hp).1
  rw [hB.1 i] at hp'
  rcases Finset.mem_filter.mp hp' with ⟨hr, hpr, hlo⟩
  exact ⟨hpr, hlo, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩


lemma phase_norm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

lemma phase_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ => (a : ℂ) ^ ((t : ℂ) * I)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp_rw [Complex.cpow_def_of_ne_zero ha']
  fun_prop

lemma finite_monotone {k : ℕ} {f : Fin k → ℝ}
    (hf : ∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → f i ≤ f j) : Monotone f := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k => exact Fin.monotone_iff_le_succ.mpr (fun i => hf _ _ rfl)

lemma band_separation {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (hc : 2 ≤ c) (hCf : 0 ≤ Cflat)
    (hL : 1 ≤ L) (hB : BHyp K0 hK0 c κ Cflat cY L X hX k) :
    ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
  have hw : ∀ i, 0 ≤ X.w i := fun i =>
    (mul_nonneg hCf (Real.log_nonneg hL)).trans (hB.2.2.1 i)
  have hm : Monotone X.w := finite_monotone (fun i j hij => by
    have := hB.2.1 i j hij
    nlinarith [hw i])
  intro i j hij
  let r : Fin X.K := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt (Nat.succ_le_of_lt hij) this⟩
  have hstep := hB.2.1 i r rfl
  have hrj : r ≤ j := Nat.succ_le_of_lt hij
  have := hm hrj
  nlinarith [hw i]

lemma tuple_injective {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (hc : 2 ≤ c) (hCf : 0 ≤ Cflat)
    (hL : 1 ≤ L) (hB : BHyp K0 hK0 c κ Cflat cY L X hX k) (b : Tup X) :
    Function.Injective (fun i => (b i).val) := by
  intro i j heq
  by_contra hne
  have key : ∀ i j : Fin X.K, i < j → (b i).val < (b j).val := by
    intro i j hij
    have hi := (factor_band_mem_bounds hB (b i).property).2.2
    have hj := (factor_band_mem_bounds hB (b j).property).2.1
    have hs := Real.exp_le_exp.mpr (band_separation hc hCf hL hB i j hij)
    exact_mod_cast hi.trans_lt (hs.trans_lt hj)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (ne_of_lt (key i j hij)) heq
  · exact (ne_of_gt (key j i hji)) heq

lemma tuple_prime {X : Data} (b : Tup X) (i : Fin X.K) : (b i).val.Prime :=
  (Finset.mem_filter.mp (b i).property).2

lemma tuple_pos {X : Data} (b : Tup X) : 0 < aval b := by
  exact Finset.prod_pos (fun i _ => (tuple_prime b i).pos)

lemma sig_tuple {X : Data} (b : Tup X) (hb : Function.Injective (fun i => (b i).val))
    (ρ : ℕ → ℂ) : sig ρ (aval b) = ∏ i, ρ (b i).val := by
  classical
  have himg : (∏ p ∈ Finset.univ.image (fun i => (b i).val), p) = aval b := by
    rw [Finset.prod_image (fun _ _ _ _ h => hb h)]
    rfl
  have hp : ∀ p ∈ Finset.univ.image (fun i => (b i).val), Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact tuple_prime b i
  rw [sig, ← himg, Nat.primeFactors_prod hp, Finset.prod_image (fun _ _ _ _ h => hb h)]

lemma nat_prod_cpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, a i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        Finset.prod_insert hi, ih]

lemma tuple_factor_sum {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val)) (t : ℝ) :
    (∑ b : Tup X, sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ)) =
      ∏ i : Fin X.K, ∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ) := by
  classical
  have hterm : ∀ b : Tup X,
      sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ) =
        ∏ i, ρ (b i).val * ((b i).val : ℂ) ^ ((t : ℂ) * I) / ((b i).val : ℂ) := by
    intro b
    rw [sig_tuple b (hinj b), aval, nat_prod_cpow, Nat.cast_prod,
      Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin X.K) (p : {p // p ∈ P X i}) =>
    ρ p.val * (p.val : ℂ) ^ ((t : ℂ) * I) / (p.val : ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.sum_coe_sort (P X i) (fun (p : ℕ) => ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ))

lemma band_sum_norm {X : Data} (ρ : ℕ → ℂ) (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    (i : Fin X.K) (t : ℝ) :
    ‖∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ ≤ Vb X i := by
  calc
    _ ≤ ∑ p ∈ P X i, ‖ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      rw [norm_div, norm_mul, show ‖(p : ℂ) ^ ((t : ℂ) * I)‖ = 1 by
        exact phase_norm hp0 t, mul_one, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hρ p) hp0.le

lemma normalized_band_norm {X : Data} (ρ : ℕ → ℂ) (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    (i : Fin X.K) (t : ℝ) :
    ‖((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
      ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ ≤ 1 := by
  have hv : 0 ≤ Vb X i := Finset.sum_nonneg (fun p _ => by positivity)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  calc
    _ ≤ (Vb X i)⁻¹ * Vb X i :=
      mul_le_mul_of_nonneg_left (band_sum_norm ρ hρ i t) (inv_nonneg.mpr hv)
    _ ≤ 1 := by
      by_cases hz : Vb X i = 0
      · simp [hz]
      · rw [inv_mul_cancel₀ hz]


end FoldProof810
end


-- 原模块 FoldBlFactor810
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd

namespace FoldProof810

lemma normalized_product {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val)) (t : ℝ) :
    (∏ i : Fin X.K, ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
      ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ *
        ∑ b : Tup X, sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Complex.ofReal_prod,
    tuple_factor_sum ρ hinj t]

lemma mellin_shift {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) (t u : ℝ) :
    (Y : ℂ) ^ (-((u : ℂ) * I)) * (a : ℂ) ^ (((t + u : ℝ) : ℂ) * I) =
      (a : ℂ) ^ ((t : ℂ) * I) * ((a / Y : ℝ) : ℂ) ^ ((u : ℂ) * I) := by
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.ofReal_add, add_mul, Complex.cpow_add _ _ hac, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg ha.le hY.le, Complex.cpow_neg]
  ring

lemma bl_integrand_expand {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val))
    {Y : ℝ} (hY : 0 < Y) (gh : ℝ → ℂ) (t u : ℝ) :
    gh u * (Y : ℂ) ^ (-((u : ℂ) * I)) *
      (∏ i : Fin X.K, ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
        ρ p * (p : ℂ) ^ (((t + u : ℝ) : ℂ) * I) / (p : ℂ)) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ∑ b : Tup X,
        (gh u * (((aval b : ℝ) / Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) *
          (sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ)) := by
  rw [normalized_product ρ hinj]
  rw [mul_left_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have ha : 0 < (aval b : ℝ) := by exact_mod_cast tuple_pos b
  have hs := mellin_shift ha hY t u
  push_cast at hs ⊢
  linear_combination (∏ i : Fin X.K, (Vb X i : ℂ))⁻¹ * gh u * sig ρ (aval b) / (aval b : ℂ) * hs

theorem blFactor : ArcsFold.ArcsMJ.BlFactor := by
  classical
  intro K0 hK0 c κ Cflat cY L X hX k hc hCf hL hB η0 μ ρ gh hρ hgh hInv
  dsimp only
  refine ⟨normalized_band_norm ρ hρ, ?_⟩
  intro t
  have hY : 0 < k.Y := lt_of_lt_of_le (by norm_num) hB.2.2.2.2.1
  have hinj := tuple_injective hc hCf hL hB
  have ha : ∀ b : Tup X, 0 < (aval b : ℝ) := fun b => by exact_mod_cast tuple_pos b
  have hi : ∀ b : Tup X, Integrable (fun u : ℝ =>
      (gh u * (((aval b : ℝ) / k.Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) *
        (sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ))) := by
    intro b
    exact ((hInv _ (div_pos (ha b) hY)).1).mul_const _
  have heq := bl_integrand_expand ρ hinj hY gh t
  constructor
  · simp_rw [heq]
    exact (integrable_finsetSum _ (fun b _ => hi b)).const_mul _
  · simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum _ (fun b _ => hi b)]
    simp_rw [integral_mul_const]
    have hv : ∀ b : Tup X,
        (∫ u : ℝ, gh u * (((aval b : ℝ) / k.Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) =
        ((aval b : ℝ) / k.Y * η0 ((aval b : ℝ) / k.Y) : ℝ) *
          Complex.exp (2 * Real.pi * I * ((μ * ((aval b : ℝ) / k.Y) : ℝ) : ℂ)) := by
      intro b
      exact (hInv _ (div_pos (ha b) hY)).2.symm
    simp_rw [hv]
    rw [ArcsFold.ArcsMJ.Bl, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hac : (aval b : ℂ) ≠ 0 := by exact_mod_cast (tuple_pos b).ne'
    have hYc : (k.Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    push_cast
    simp only [mul_div_assoc]
    field_simp


end FoldProof810
end


-- 原模块 FoldBlSup810
section
/-!
unit. `ArcsFold.ArcsMJ.BlSup` (the paper line 1066, (U4)): `‖Bl X Y η0 μ ρ t‖ ≤ 4 sup |η0|`.
If `η0 (n/Y) ≠ 0` then `n/Y ≤ 4`, so `Y⁻¹ ≤ 4/n`; `|sig ρ n| ≤ 1`, the phases have modulus 1,
and `∑_{b ∈ Tup X} 1/aval b = ∏_i V_i`. If `∏ V_i = 0` then `Bl = 0`.
-/

namespace FoldSup810

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem norm_sig_le (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1) (n : ℕ) : ‖sig ρ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hρ p)

theorem norm_exp_phase (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_natCast_cpow_tI (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖((n : ℂ)) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem aval_pos (X : Data) (b : Tup X) : 0 < aval b := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h := (b i).2
  simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
  exact h.2.pos

theorem sum_inv_aval (X : Data) :
    (∑ b : Tup X, (1 : ℝ) / (aval b : ℝ)) = ∏ i : Fin X.K, Vb X i := by
  have h1 : ∀ b : Tup X, (1 : ℝ) / (aval b : ℝ) = ∏ i, (1 : ℝ) / ((b i).1 : ℝ) := by
    intro b
    unfold aval
    rw [Nat.cast_prod]
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
  simp_rw [h1]
  unfold Vb
  have h2 : ∀ i : Fin X.K, (∑ p ∈ P X i, (1 : ℝ) / (p : ℝ)) =
      ∑ p : {p // p ∈ P X i}, (1 : ℝ) / ((p : ℕ) : ℝ) :=
    fun i => (Finset.sum_coe_sort (P X i) (fun p : ℕ => (1 : ℝ) / (p : ℝ))).symm
  rw [Finset.prod_congr rfl (fun i _ => h2 i)]
  rw [Fintype.prod_sum (fun i (p : {p // p ∈ P X i}) => (1 : ℝ) / ((p : ℕ) : ℝ))]

theorem blSup : ArcsFold.ArcsMJ.BlSup := by
  intro η0 hη0 hsupp X Y μ ρ hY hρ t
  set S := sSup (Set.range (fun y : ℝ => |η0 y|)) with hS
  have hcs : HasCompactSupport (fun y : ℝ => |η0 y|) := by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 4))
    intro y hy
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    simp [hsupp y hy]
  have hbdd : BddAbove (Set.range (fun y : ℝ => |η0 y|)) :=
    (continuous_abs.comp hη0).bddAbove_range_of_hasCompactSupport hcs
  have hle : ∀ y, |η0 y| ≤ S := fun y => le_csSup hbdd ⟨y, rfl⟩
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hle 0)
  have hV0 : 0 ≤ ∏ i : Fin X.K, Vb X i :=
    Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun p _ => by positivity))
  set T : Tup X → ℂ := fun b => sig ρ (aval b) * ((η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I) with hT
  have hterm : ∀ b : Tup X, Y⁻¹ * ‖T b‖ ≤ 4 * S * ((1 : ℝ) / (aval b : ℝ)) := by
    intro b
    have hn := aval_pos X b
    have hnR : (0 : ℝ) < (aval b : ℝ) := by exact_mod_cast hn
    simp only [hT]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_phase, norm_natCast_cpow_tI _ hn,
      Complex.norm_real, Real.norm_eq_abs]
    have hsig := norm_sig_le ρ hρ (aval b)
    have hsig0 := norm_nonneg (sig ρ (aval b))
    by_cases hz : η0 ((aval b : ℝ) / Y) = 0
    · rw [hz]
      simp only [abs_zero, mul_zero, mul_one]
      positivity
    · have h4 : (aval b : ℝ) / Y ≤ 4 := by
        by_contra hcon
        exact hz (hsupp _ (Or.inr (lt_of_not_ge hcon)))
      have h4' : (aval b : ℝ) ≤ 4 * Y := by
        rw [div_le_iff₀ hY] at h4
        exact h4
      have hYn : Y⁻¹ ≤ 4 / (aval b : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hY hnR]
        linarith
      have habs := hle ((aval b : ℝ) / Y)
      have habs0 := abs_nonneg (η0 ((aval b : ℝ) / Y))
      calc Y⁻¹ * (‖sig ρ (aval b)‖ * |η0 ((aval b : ℝ) / Y)| * 1 * 1)
          ≤ (4 / (aval b : ℝ)) * (1 * S) := by
            apply mul_le_mul hYn _ (by positivity) (by positivity)
            nlinarith
        _ = 4 * S * ((1 : ℝ) / (aval b : ℝ)) := by ring
  have hsum : Y⁻¹ * ‖∑ b : Tup X, T b‖ ≤ 4 * S * ∏ i : Fin X.K, Vb X i := by
    calc Y⁻¹ * ‖∑ b : Tup X, T b‖ ≤ Y⁻¹ * ∑ b : Tup X, ‖T b‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hY.le)
      _ = ∑ b : Tup X, Y⁻¹ * ‖T b‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ b : Tup X, 4 * S * ((1 : ℝ) / (aval b : ℝ)) := Finset.sum_le_sum (fun b _ => hterm b)
      _ = 4 * S * ∑ b : Tup X, (1 : ℝ) / (aval b : ℝ) := by rw [Finset.mul_sum]
      _ = 4 * S * ∏ i : Fin X.K, Vb X i := by rw [sum_inv_aval]
  have hBl : Bl X Y η0 μ ρ t = ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
      ∑ b : Tup X, T b := rfl
  rw [hBl, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hV0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, mul_assoc]
  rcases eq_or_lt_of_le hV0 with h0 | hpos
  · rw [← h0]
    simp only [inv_zero, zero_mul]
    positivity
  · calc (∏ i : Fin X.K, Vb X i)⁻¹ * (Y⁻¹ * ‖∑ b : Tup X, T b‖)
        ≤ (∏ i : Fin X.K, Vb X i)⁻¹ * (4 * S * ∏ i : Fin X.K, Vb X i) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hV0)
      _ = 4 * S := by field_simp

end FoldSup810
end


-- 原模块 FoldFit810
section
/-!
Local proof of the exact n38 fit assembly, the paper lines 1049--1051 and 1066.
The top-level audit statement is imported unchanged. No proof of KerInv is assumed except
as the visible argument required by FitAssembly.
-/

namespace FoldFit810

open Complex MeasureTheory

/-- The threshold works for every real X0 and even for Bd = 0. -/
theorem scale_threshold (X0 Bd x M N : ℝ) (hBd : 0 ≤ Bd)
    (hx : max (Real.exp 1) ((max X0 1) ^ (3 : ℕ)) ≤ x)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N) :
    1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧ X0 ≤ M * N := by
  have hex : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hex
  have hlog : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hex
    simpa only [Real.log_exp] using this
  have hT : 0 ≤ max X0 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hcube : max X0 1 ≤ x ^ (1 / 3 : ℝ) := by
    calc
      max X0 1 = ((max X0 1) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        simpa only [one_div, Nat.cast_ofNat] using
          (Real.pow_rpow_inv_natCast hT (by norm_num : (3 : ℕ) ≠ 0)).symm
      _ ≤ x ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hT _) ((le_max_right _ _).trans hx) (by norm_num)
  have hroot : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hprod : x ^ (1 / 3 : ℝ) ≤ M * N := by
    calc
      x ^ (1 / 3 : ℝ) = x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      _ ≤ M * N := mul_le_mul hM hN hroot.le (hroot.le.trans hM)
  exact ⟨Real.one_le_rpow hlog hBd,
    mul_pos (hroot.trans_le hM) (hroot.trans_le hN),
    (le_max_left _ _).trans (hcube.trans hprod)⟩

/-- Pure imaginary powers of positive real bases have modulus exactly one. -/
theorem norm_phase (w t : ℝ) (hw : 0 < w) :
    ‖(w : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
  simp

theorem continuous_phase (w : ℝ) (hw : 0 < w) :
    Continuous (fun t : ℝ => (w : ℂ) ^ ((t : ℂ) * I)) := by
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hwc]
  fun_prop

/-- This needs only the product L1 conclusion of KerInv, with no decay-order restriction. -/
theorem integrable_phases (F : ℝ → ℝ → ℂ) (X w w' : ℝ)
    (hF : Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1))
    (hw : 0 < w) (hw' : 0 < w') :
    Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1 *
      (w : ℂ) ^ ((p.2 : ℂ) * I) *
      (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (w : ℂ) ^ ((p.2 : ℂ) * I)) :=
    (continuous_phase w hw).comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ =>
      (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) :=
    (continuous_phase w' hw').comp (continuous_fst.sub continuous_snd)
  have hi := hF.mul_bdd h1.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_phase w p.2 hw).le))
  exact hi.mul_bdd h2.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_phase w' (p.1 - p.2) hw').le))

theorem fitAssembly : ArcsFold.ArcsMJ.FitAssembly := by
  intro hKer ψ0 hψ hsupp Bd hBd j
  obtain ⟨CF, X0, hKerF⟩ := hKer ψ0 hψ hsupp j
  refine ⟨max CF 1, max (Real.exp 1) ((max X0 1) ^ (3 : ℕ)),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro x M N lam hx hM hN hlam
  obtain ⟨hΛ, hMNpos, hX⟩ := scale_threshold X0 Bd x M N hBd.le hx hM hN
  obtain ⟨F, hFc, hFd, hFi, hId⟩ := hKerF (Real.log x ^ Bd) (M * N) lam hΛ hX hlam
  refine ⟨hΛ, hMNpos, F, hFc, ?_, hFi, ?_⟩
  · intro v s
    exact (hFd v s).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CF 1) (by positivity)) (by positivity))
  · intro w w' hw hw16 hw' hw16'
    exact ⟨integrable_phases F (M * N) w w' hFi
      (lt_of_lt_of_le (by norm_num) hw) (lt_of_lt_of_le (by norm_num) hw'),
      hId w w' hw hw16 hw' hw16'⟩

end FoldFit810
end


-- 原模块 FoldFitRoot806
section
namespace FoldFitRoot806
theorem fit_of (hD : ArcsFold.ArcsMJ.KDeriv)
    (hK : ArcsFold.ArcsMJ.KerInvAssembly)
    (hF : ArcsFold.ArcsMJ.FitAssembly) : ArcsFold.ArcsMJ.ArcIntFit := hF (hK hD)
end FoldFitRoot806
end


-- 原模块 FoldFourier810
section
/-! unit: Fourier helpers adapted from the n35 prototypes, under a fresh namespace.
P1 decay: f ∈ C², compact support ⇒ (1+u²)‖𝓕 f u‖ ≤ ‖f‖₁ + (4π²)⁻¹‖f''‖₁
P2 𝓕 f integrable, with ‖𝓕 f‖₁ ≤ π·(‖f‖₁ + (4π²)⁻¹‖f''‖₁)
P3 ghat(u) = (2π)⁻¹∫ G v e^{-iuv} dv = (2π)⁻¹ 𝓕 G (u/(2π))
P4 ∫ ghat(u) y^{iu} du = G (log y) for y > 0 (Mathlib inversion + dilation u = 2πξ)
-/
open MeasureTheory Complex Real FourierTransform

namespace FoldFourier810

theorem hcs_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integrable_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) : ∀ k ≤ n, Integrable (iteratedDeriv k f) := by
  intro k hk
  exact (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hcs_iteratedDeriv hc k)

/-- P1. -/
theorem decay2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (u : ℝ) :
    (1 + u ^ 2) * ‖𝓕 f u‖ ≤ (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ :=
  Real.one_add_sq_mul_norm_fourier_le hf (integrable_iteratedDeriv hf hc) u

theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp <;> fun_prop) hf

/-- P2. -/
theorem integrable_fourier_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (𝓕 f) ∧
      ∫ u, ‖𝓕 f u‖ ≤ π * ((∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖) := by
  set C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ with hC
  have hint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hb : ∀ u : ℝ, ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    have h1 : 0 < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1, mul_comm]
    exact decay2 hf hc u
  have hI : Integrable (𝓕 f) :=
    (integrable_inv_one_add_sq.const_mul C).mono'
      (continuous_fourier_of_integrable hint).aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hI, ?_⟩
  calc ∫ u, ‖𝓕 f u‖ ≤ ∫ u, C * (1 + u ^ 2)⁻¹ :=
        integral_mono hI.norm (integrable_inv_one_add_sq.const_mul C) hb
    _ = π * C := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

/-- P3: the paper's ĝ in terms of Mathlib's 𝓕 (𝓕 f ξ = ∫ e^{-2πi v ξ} f v dv). -/
theorem ghat_eq (G : ℝ → ℂ) (u : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ v : ℝ, G v * Complex.exp (-((u : ℂ) * v * I)) =
      (2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π)) := by
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext v
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

/-- P4: inversion in the form g(y) = ∫ ĝ(u) y^{iu} du, with G = g ∘ exp. -/
theorem ghat_inversion {G : ℝ → ℂ} (hc : Continuous G) (hi : Integrable G)
    (hF : Integrable (𝓕 G)) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, ((2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π))) * (y : ℂ) ^ ((u : ℂ) * I) =
      G (Real.log y) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set h : ℝ → ℂ := fun ξ => ((2 * π : ℂ)⁻¹ * 𝓕 G ξ) *
      Complex.exp (↑(2 * π * (ξ * Real.log y)) * I) with hh
  have key : ∀ u : ℝ, ((2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π))) * (y : ℂ) ^ ((u : ℂ) * I) =
      h (u / (2 * π)) := by
    intro u
    simp only [hh]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
    congr 1
    push_cast
    field_simp
  simp_rw [key]
  rw [Measure.integral_comp_div h (2 * π), abs_of_pos h2pi]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  congr 1; ext ξ
  simp only [hh, smul_eq_mul, Complex.real_smul]
  have e1 : (inner ℝ ξ (Real.log y) : ℝ) = ξ * Real.log y := by
    simp [mul_comm]
  rw [e1]
  push_cast
  field_simp


end FoldFourier810
end


-- 原模块 FoldModulation810
section
open Complex Real MeasureTheory

namespace FoldModulation810

noncomputable def osc (μ v : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * (μ : ℂ) * (Real.exp v : ℂ))

lemma osc_norm (μ v : ℝ) : ‖osc μ v‖ = 1 := by
  simp [osc, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma osc_smooth (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (osc μ) := by
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (Real.exp v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  unfold osc
  fun_prop

lemma osc_deriv (μ v : ℝ) : HasDerivAt (osc μ)
    ((2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * osc μ v) v := by
  convert (((Real.hasDerivAt_exp v).ofReal_comp.const_mul (2 * Real.pi * I * (μ : ℂ))).cexp) using 1 <;>
    first | rfl | (simp only [osc]; ring)

lemma first_deriv {a : ℝ → ℂ} (ha : Differentiable ℝ a) (μ v : ℝ) :
    deriv (fun v => a v * osc μ v) v =
      (deriv a v + (2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * a v) * osc μ v := by
  convert ((ha v).hasDerivAt.mul (osc_deriv μ v)).deriv using 1 <;> ring

lemma second_deriv {a : ℝ → ℂ} (ha : Differentiable ℝ a) (ha' : Differentiable ℝ (deriv a))
    (μ v : ℝ) :
    iteratedDeriv 2 (fun v => a v * osc μ v) v =
      (deriv (deriv a) v +
        (μ : ℂ) * ((2 * Real.pi * I) *
          (2 * deriv a v * (Real.exp v : ℂ) + a v * (Real.exp v : ℂ))) +
        (μ : ℂ) ^ (2 : ℕ) * ((2 * Real.pi * I) ^ (2 : ℕ) * a v * (Real.exp v : ℂ) ^ (2 : ℕ))) * osc μ v := by
  have hfirst : deriv (fun v => a v * osc μ v) =
      fun v => (deriv a v + (2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * a v) * osc μ v :=
    funext (first_deriv ha μ)
  have hd := ((ha' v).hasDerivAt.add
    ((((Real.hasDerivAt_exp v).ofReal_comp.const_mul (2 * Real.pi * I * (μ : ℂ))).mul
      (ha v).hasDerivAt))).mul (osc_deriv μ v)
  rw [show iteratedDeriv 2 (fun v => a v * osc μ v) = deriv (deriv (fun v => a v * osc μ v)) by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero], hfirst]
  convert hd.deriv using 1 <;> (try dsimp only [Pi.mul_apply, Pi.add_apply]) <;> ring

lemma quadratic_norm_bound (a b c : ℂ) (μ : ℝ) :
    ‖a + (μ : ℂ) * b + (μ : ℂ) ^ (2 : ℕ) * c‖ ≤
      (‖a‖ + ‖b‖ + ‖c‖) * (1 + |μ|) ^ 2 := by
  calc
    _ ≤ ‖a‖ + |μ| * ‖b‖ + |μ| ^ 2 * ‖c‖ := by
      have := norm_add_le (a + (μ : ℂ) * b) ((μ : ℂ) ^ (2 : ℕ) * c)
      have := norm_add_le a ((μ : ℂ) * b)
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
        (norm_add_le (a + (μ : ℂ) * b) ((μ : ℂ) ^ (2 : ℕ) * c)).trans
          (add_le_add (norm_add_le a ((μ : ℂ) * b)) le_rfl)
    _ ≤ _ := by
      have hm : 0 ≤ |μ| := abs_nonneg μ
      have h1 : 1 ≤ (1 + |μ|) ^ 2 := by nlinarith
      have h2 : |μ| ≤ (1 + |μ|) ^ 2 := by nlinarith [sq_nonneg |μ|]
      have h3 : |μ| ^ 2 ≤ (1 + |μ|) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg a),
        mul_le_mul_of_nonneg_left h2 (norm_nonneg b),
        mul_le_mul_of_nonneg_left h3 (norm_nonneg c)]

lemma uniform_second_L1 {a : ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hac : HasCompactSupport a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : ℝ,
      (∫ v : ℝ, ‖iteratedDeriv 2 (fun v => a v * osc μ v) v‖) ≤ D * (1 + |μ|) ^ 2 := by
  let b : ℝ → ℂ := fun v => (2 * Real.pi * I) *
    (2 * deriv a v * (Real.exp v : ℂ) + a v * (Real.exp v : ℂ))
  let c : ℝ → ℂ := fun v => (2 * Real.pi * I) ^ (2 : ℕ) * a v * (Real.exp v : ℂ) ^ (2 : ℕ)
  have had : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := (contDiff_infty_iff_deriv.mp ha).2
  have hadd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv a)) := (contDiff_infty_iff_deriv.mp had).2
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hbc : HasCompactSupport b := by
    exact ((hac.deriv.mul_left.mul_right).add hac.mul_right).mul_left
  have hcc : HasCompactSupport c := hac.mul_left.mul_right
  have hi0 : Integrable (deriv (deriv a)) := hadd.continuous.integrable_of_hasCompactSupport hac.deriv.deriv
  have hi1 : Integrable b := hb.integrable_of_hasCompactSupport hbc
  have hi2 : Integrable c := hc.integrable_of_hasCompactSupport hcc
  refine ⟨(∫ v, ‖deriv (deriv a) v‖) + (∫ v, ‖b v‖) + (∫ v, ‖c v‖), by positivity, ?_⟩
  intro μ
  have hbound : ∀ v : ℝ, ‖iteratedDeriv 2 (fun v => a v * osc μ v) v‖ ≤
      (‖deriv (deriv a) v‖ + ‖b v‖ + ‖c v‖) * (1 + |μ|) ^ 2 := by
    intro v
    rw [second_deriv (contDiff_infty_iff_deriv.mp ha).1 (contDiff_infty_iff_deriv.mp had).1,
      norm_mul, osc_norm, mul_one]
    exact quadratic_norm_bound _ _ _ μ
  calc
    _ ≤ ∫ v, (‖deriv (deriv a) v‖ + ‖b v‖ + ‖c v‖) * (1 + |μ|) ^ 2 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => norm_nonneg _))
        (((hi0.norm.add hi1.norm).add hi2.norm).mul_const _) (Filter.Eventually.of_forall hbound)
    _ = _ := by
      have he0 := integral_add hi0.norm hi1.norm
      have he1 := integral_add (hi0.norm.add hi1.norm) hi2.norm
      dsimp only [Pi.add_apply] at he0 he1
      rw [integral_mul_const, he1, he0]


end FoldModulation810
end


-- 原模块 FoldGHat810
section
open Complex Real MeasureTheory FourierTransform

namespace FoldGHat810

set_option maxHeartbeats 1000000

lemma cutoff_compact {η : ℝ → ℝ} (hs : ∀ y, (y < 1 ∨ 4 < y) → η y = 0) :
    HasCompactSupport (fun v : ℝ => (Real.exp v * η (Real.exp v) : ℝ)) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc 0 (Real.log 4)) isCompact_Icc isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro v hv
  have hn : η (Real.exp v) ≠ 0 := fun h => hv (by simp [h])
  have hlow : 1 ≤ Real.exp v := le_of_not_gt (fun h => hn (hs _ (Or.inl h)))
  have hhi : Real.exp v ≤ 4 := le_of_not_gt (fun h => hn (hs _ (Or.inr h)))
  constructor
  · simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 1) hlow
  · simpa using Real.log_le_log (Real.exp_pos v) hhi

lemma gh_integrable {G : ℝ → ℂ} (hF : Integrable (𝓕 G)) :
    Integrable (fun u : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))) := by
  exact (hF.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul _

lemma gh_L1 {G : ℝ → ℂ} (hF : Integrable (𝓕 G)) :
    (∫ u : ℝ, ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))‖) =
      ∫ u : ℝ, ‖𝓕 G u‖ := by
  simp_rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [integral_const_mul, Measure.integral_comp_div (fun u => ‖𝓕 G u‖) (2 * Real.pi),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  simp only [smul_eq_mul]
  field_simp

theorem ghat : ArcsFold.ArcsMJ.GHat := by
  intro η hη hs
  let a : ℝ → ℂ := fun v => (Real.exp v * η (Real.exp v) : ℝ)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul (hη.comp Real.contDiff_exp))
  have hac : HasCompactSupport a := (cutoff_compact hs).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hac
  obtain ⟨D, hD, hDbound⟩ := FoldModulation810.uniform_second_L1 ha hac
  let A : ℝ := ∫ v, ‖a v‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let Cg : ℝ := 1 + Real.pi * (A + (4 * Real.pi ^ 2)⁻¹ * D)
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  refine ⟨Cg, hCg, ?_⟩
  intro μ
  dsimp only
  let G : ℝ → ℂ := fun v => a v * FoldModulation810.osc μ v
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := ha.mul (FoldModulation810.osc_smooth μ)
  have hGc : HasCompactSupport G := hac.mul_right
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by simp)
  obtain ⟨hF, hFbound⟩ := FoldFourier810.integrable_fourier_C2 hG2 hGc
  let gh : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))
  have hghi : Integrable gh := gh_integrable hF
  have hGnorm : ∀ v, ‖G v‖ = ‖a v‖ := by
    intro v
    simp only [G, norm_mul, FoldModulation810.osc_norm, mul_one]
  have hGB : (∫ v, ‖G v‖) = A := by simp_rw [hGnorm]; rfl
  have hformula : ∀ v, G v =
      (Real.exp v * η (Real.exp v) : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * Real.exp v : ℝ) : ℂ)) := by
    intro v
    dsimp [G, a, FoldModulation810.osc]
    push_cast
    congr 2 <;> ring
  refine ⟨gh, ?_, hghi, ?_, ?_⟩
  · intro u
    have hi : Integrable (fun v : ℝ => G v * Complex.exp (-I * (u : ℂ) * (v : ℂ))) := by
      refine hGi.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall (fun v => ?_))
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    refine ⟨by simpa only [hformula] using hi, ?_⟩
    dsimp [gh]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← FoldFourier810.ghat_eq G u]
    refine congrArg (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ * z) ?_
    apply integral_congr_ae
    filter_upwards [] with v
    rw [hformula]
    push_cast
    congr 2 <;> ring
  · change (∫ u, ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))‖) ≤ _
    rw [gh_L1 hF]
    have hQ : 1 ≤ (1 + |μ|) ^ 2 := by nlinarith [abs_nonneg μ]
    have hb := hDbound μ
    calc
      _ ≤ Real.pi * ((∫ v, ‖G v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 G v‖) := hFbound
      _ ≤ Cg * (1 + |μ|) ^ 2 := by
        rw [hGB]
        have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (4 * Real.pi ^ 2)⁻¹ by positivity)
        have hmulA := mul_le_mul_of_nonneg_left hQ hA
        have hpi : 0 < Real.pi := Real.pi_pos
        dsimp [Cg]
        nlinarith
  · intro y hy
    have hcphase : Continuous (fun u : ℝ => (y : ℂ) ^ ((u : ℂ) * I)) := by
      simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)]
      fun_prop
    refine ⟨hghi.mul_bdd (c := 1) hcphase.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_)), ?_⟩
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    · rw [show (∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) = G (Real.log y) from
          by simpa only [gh, Complex.ofReal_mul, Complex.ofReal_ofNat] using
            FoldFourier810.ghat_inversion hG.continuous hGi hF hy, hformula, Real.exp_log hy]


end FoldGHat810
end


-- 原模块 FoldKerInvFourier806
section
open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- Fourier transform with angular frequency and inverse normalization. -/
noncomputable def angular (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * 𝓕 f (u / (2 * π))

theorem angular_eq (f : ℝ → ℂ) (u : ℝ) :
    angular f u = (2 * π : ℂ)⁻¹ *
      ∫ x : ℝ, f x * Complex.exp (-((u : ℂ) * x * I)) := by
  unfold angular
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

theorem continuous_fourier {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp <;> fun_prop) hf

theorem continuous_angular {f : ℝ → ℂ} (hf : Integrable f) : Continuous (angular f) :=
  continuous_const.mul ((continuous_fourier hf).comp (continuous_id.div_const _))

theorem integrable_angular {f : ℝ → ℂ} (hf : Integrable (𝓕 f)) :
    Integrable (angular f) := by
  exact (hf.comp_div (by positivity : (2 * π : ℝ) ≠ 0)).const_mul _

theorem angular_inversion {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕 f)) (x : ℝ) :
    ∫ u : ℝ, angular f u * Complex.exp ((u : ℂ) * x * I) = f x := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  set h : ℝ → ℂ := fun ξ => ((2 * π : ℂ)⁻¹ * 𝓕 f ξ) *
    Complex.exp (↑(2 * π * (ξ * x)) * I)
  have key : ∀ u : ℝ, angular f u * Complex.exp ((u : ℂ) * x * I) =
      h (u / (2 * π)) := by
    intro u
    dsimp [angular, h]
    congr 2
    push_cast
    field_simp
  simp_rw [key]
  rw [Measure.integral_comp_div h (2 * π), abs_of_pos hp]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) x
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  congr 1; ext ξ
  simp only [h, smul_eq_mul, Complex.real_smul]
  have e1 : (inner ℝ ξ x : ℝ) = ξ * x := by simp [mul_comm]
  rw [e1]
  push_cast
  field_simp

theorem hcs_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integrable_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) : ∀ k ≤ n, Integrable (iteratedDeriv k f) := by
  intro k hk
  exact (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hcs_iteratedDeriv hc k)

theorem integrable_fourier_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Integrable (𝓕 f) := by
  let C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖
  have hb : ∀ u : ℝ, ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2), mul_comm]
    exact Real.one_add_sq_mul_norm_fourier_le hf (integrable_iteratedDeriv hf hc) u
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_fourier (hf.continuous.integrable_of_hasCompactSupport hc)).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

/-- Two genuinely one-dimensional inversions; no interchange of integrals is used.
The remaining analytic hypotheses on the partial transform are visible. -/
theorem two_inversions (K : ℝ → ℝ → ℂ)
    (hKc : ∀ q, Continuous (fun z => K z q))
    (hKi : ∀ q, Integrable (fun z => K z q))
    (hKF : ∀ q, Integrable (𝓕 (fun z => K z q)))
    (hAc : ∀ s, Continuous (fun q => angular (fun z => K z q) s))
    (hAi : ∀ s, Integrable (fun q => angular (fun z => K z q) s))
    (hAF : ∀ s, Integrable (𝓕 (fun q => angular (fun z => K z q) s)))
    (z q : ℝ) :
    K z q = ∫ s : ℝ, ∫ v : ℝ,
      angular (fun q' => angular (fun z' => K z' q') s) v *
        Complex.exp ((v : ℂ) * q * I) * Complex.exp ((s : ℂ) * z * I) := by
  rw [← angular_inversion (hKc q) (hKi q) (hKF q) z]
  congr 1; ext s
  rw [integral_mul_const]
  congr 1
  exact (angular_inversion (hAc s) (hAi s) (hAF s) q).symm


end FoldKer792806
end


-- 原模块 FoldKerInvCoordinates806
section
open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

theorem cpow_imaginary {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (w : ℂ) ^ ((t : ℂ) * I) = Complex.exp ((t : ℂ) * Real.log w * I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le]
  congr 1
  ring

theorem norm_cpow_imaginary {w : ℝ} (hw : 0 < w) (t : ℝ) :
    ‖(w : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
  simp

theorem frozen_phase {X w w' : ℝ} (hX : X ≠ 0) (hw : 0 < w) (hw' : 0 < w')
    (s t : ℝ) :
    Complex.exp (((t / X : ℝ) : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
        Complex.exp ((s : ℂ) * Real.log w' * I) =
      (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  rw [cpow_imaginary hw, cpow_imaginary hw', ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX]
  <;> ring

/-- The factor X⁻¹ and the order of the two arguments are exactly those of KerInv.
This change of variables holds even for nonintegrable functions, because Lean's
Bochner integral and the positive dilation formula are defined in that case too. -/
theorem scaled_iterated_inverse (F : ℝ → ℝ → ℂ) {X w w' : ℝ}
    (hX : 0 < X) (hw : 0 < w) (hw' : 0 < w') :
    (X : ℂ)⁻¹ * (∫ s : ℝ, ∫ t : ℝ,
      F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) *
        (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) =
      ∫ s : ℝ, ∫ v : ℝ, F v s *
        Complex.exp ((v : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
        Complex.exp ((s : ℂ) * Real.log w' * I) := by
  let H : ℝ → ℝ → ℂ := fun s v => F v s *
    Complex.exp ((v : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
    Complex.exp ((s : ℂ) * Real.log w' * I)
  have hp : ∀ s t : ℝ,
      F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) *
        (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) =
      H s (t / X) := by
    intro s t
    simpa only [H, mul_assoc] using
      congrArg (fun a : ℂ => F (t / X) s * a) (frozen_phase hX.ne' hw hw' s t).symm
  simp_rw [hp]
  simp only [Measure.integral_comp_div, abs_of_pos hX, Complex.real_smul]
  rw [integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hX.ne'), one_mul]

noncomputable def kernel (φ ψ : ℝ → ℝ) (X lam z q : ℝ) : ℂ :=
  (φ (Real.exp z) * φ (Real.exp (z + q / X)) : ℝ) *
    (ψ (X * Real.exp z * (Real.exp (q / X) - 1)) : ℝ) *
    Complex.exp (2 * Real.pi * I *
      ((lam * (X * Real.exp z * (Real.exp (q / X) - 1)) : ℝ) : ℂ))

theorem kernel_at_logs (φ ψ : ℝ → ℝ) {X w w' : ℝ} (lam : ℝ)
    (hX : X ≠ 0) (hw : 0 < w) (hw' : 0 < w') (hφw : φ w = 1) (hφw' : φ w' = 1) :
    kernel φ ψ X lam (Real.log w') (X * (Real.log w - Real.log w')) =
      (ψ (X * (w - w')) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * (X * (w - w')) : ℝ) : ℂ)) := by
  have hq : X * (Real.log w - Real.log w') / X = Real.log w - Real.log w' := by
    field_simp
  have hz : Real.log w' + (Real.log w - Real.log w') = Real.log w := by ring
  have hu : X * Real.exp (Real.log w') *
      (Real.exp (X * (Real.log w - Real.log w') / X) - 1) = X * (w - w') := by
    rw [hq, Real.exp_sub, Real.exp_log hw, Real.exp_log hw']
    field_simp
    <;> ring
  simp only [kernel, hq, hz, Real.exp_log hw, Real.exp_log hw', hφw, hφw',
    one_mul, mul_one]
  have hu' : X * w' * (Real.exp (Real.log w - Real.log w') - 1) = X * (w - w') := by
    simpa only [hq, Real.exp_log hw'] using hu
  rw [hu']
  simp

theorem kernel_inversion_frozen (φ ψ : ℝ → ℝ) (F : ℝ → ℝ → ℂ)
    {X w w' : ℝ} (lam : ℝ) (hX : 0 < X) (hw : 0 < w) (hw' : 0 < w')
    (hφw : φ w = 1) (hφw' : φ w' = 1)
    (hinv : ∀ z q : ℝ, kernel φ ψ X lam z q =
      ∫ s : ℝ, ∫ v : ℝ, F v s * Complex.exp ((v : ℂ) * q * I) *
        Complex.exp ((s : ℂ) * z * I)) :
    (ψ (X * (w - w')) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
      (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, F (t / X) s *
        (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  rw [scaled_iterated_inverse F hX hw hw']
  rw [← hinv, kernel_at_logs φ ψ lam hX.ne' hw hw' hφw hφw']


end FoldKer792806
end


-- 原模块 FoldKerInvDecay806
section
open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- Pure order-2j bounds suffice for product order-j decay, with constant 4^j. -/
theorem product_weight_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    (1 + x) ^ j * (1 + y) ^ j ≤
      4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j)) := by
  let m := max 1 (max x y)
  have hm : 1 ≤ m := le_max_left _ _
  have hxm : x ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hym : y ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmn : 0 ≤ m := le_trans zero_le_one hm
  have h1 : (1 + x) ^ j ≤ (2 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have h2 : (1 + y) ^ j ≤ (2 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have h3 : m ^ (2 * j) ≤ 1 + x ^ (2 * j) + y ^ (2 * j) := by
    rcases le_total x y with hxy | hyx
    · by_cases h : 1 ≤ y
      · simp only [m, max_eq_right hxy, max_eq_right h]
        linarith [pow_nonneg hx (2 * j)]
      · have hy1 : y ≤ 1 := le_of_not_ge h
        simp only [m, max_eq_right hxy, max_eq_left hy1, one_pow]
        linarith [pow_nonneg hx (2 * j), pow_nonneg hy (2 * j)]
    · by_cases h : 1 ≤ x
      · simp only [m, max_eq_left hyx, max_eq_right h]
        linarith [pow_nonneg hy (2 * j)]
      · have hx1 : x ≤ 1 := le_of_not_ge h
        simp only [m, max_eq_left hyx, max_eq_left hx1, one_pow]
        linarith [pow_nonneg hx (2 * j), pow_nonneg hy (2 * j)]
  calc
    (1 + x) ^ j * (1 + y) ^ j ≤ (2 * m) ^ j * (2 * m) ^ j :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 ^ j * m ^ (2 * j) := by
      rw [← mul_pow]
      have he : (2 * m) * (2 * m) = 4 * m ^ 2 := by ring
      rw [he, mul_pow, ← pow_mul]
    _ ≤ 4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

theorem product_decay_of_pure {a C x y : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) (h0 : a ≤ C)
    (h1 : x ^ (2 * j) * a ≤ C) (h2 : y ^ (2 * j) * a ≤ C) :
    a ≤ (3 * 4 ^ j * C) * (1 + x) ^ (-(j : ℝ)) * (1 + y) ^ (-(j : ℝ)) := by
  have hp : 0 < (1 + x) ^ j * (1 + y) ^ j := by positivity
  have hb : ((1 + x) ^ j * (1 + y) ^ j) * a ≤ 3 * 4 ^ j * C := by
    calc
      _ ≤ (4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j))) * a :=
        mul_le_mul_of_nonneg_right (product_weight_le hx hy j) ha
      _ = 4 ^ j * (a + x ^ (2 * j) * a + y ^ (2 * j) * a) := by ring
      _ ≤ 4 ^ j * (C + C + C) := by gcongr
      _ = 3 * 4 ^ j * C := by ring
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + x), Real.rpow_natCast,
    Real.rpow_neg (by positivity : 0 ≤ 1 + y), Real.rpow_natCast]
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hp]
  simpa only [mul_comm] using hb

/-- A convenient stronger denominator, used only to establish integrability. -/
theorem inv_square_weight_le (x : ℝ) :
    (1 + |x|) ^ (-(2 : ℝ)) ≤ (1 + x ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |x|), Real.rpow_two]
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  nlinarith [abs_nonneg x, sq_abs x]

theorem integrable_scaled_weight {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (1 + |x| / a) ^ (-(2 : ℝ))) := by
  have hi : Integrable (fun x : ℝ => (1 + (x / a) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div ha.ne'
  apply hi.mono'
  · have hc : Continuous (fun x : ℝ => 1 + |x| / a) := by fun_prop
    exact (hc.rpow_const (fun x => Or.inl (by positivity))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [abs_div, abs_of_pos ha] using inv_square_weight_le (x / a)

theorem integrable_of_pure_square {f : ℝ → ℂ} {C Λ : ℝ}
    (hc : Continuous f) (hΛ : 0 < Λ) (h0 : ∀ v : ℝ, ‖f v‖ ≤ C)
    (h2 : ∀ v : ℝ, (|v| / Λ) ^ 2 * ‖f v‖ ≤ C) : Integrable f := by
  have hi : Integrable (fun v : ℝ => (1 + (v / Λ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hΛ.ne'
  apply (hi.const_mul (2 * C)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + (v / Λ) ^ 2)]
  have hs : (|v| / Λ) ^ 2 = (v / Λ) ^ 2 := by simp only [div_pow, sq_abs]
  have hv := h2 v
  rw [hs] at hv
  nlinarith [h0 v]

/-- Product decay of order two gives precisely the unweighted product L1 clause.
No a.e.-only slice assertion is used. -/
theorem integrable_rescaled_of_decay (F : ℝ → ℝ → ℂ) {C Λ X : ℝ}
    (hF : Continuous (Function.uncurry F)) (hΛ : 0 < Λ) (hX : 0 < X)
    (hb : ∀ v s : ℝ, ‖F v s‖ ≤
      C * (1 + |v| / Λ) ^ (-(2 : ℝ)) * (1 + |s| / Λ) ^ (-(2 : ℝ))) :
    Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) := by
  have h1 := integrable_scaled_weight hΛ
  have h2 : Integrable (fun t : ℝ => (1 + |t / X| / Λ) ^ (-(2 : ℝ))) :=
    h1.comp_div hX.ne'
  have hprod := (h1.mul_prod h2).const_mul C
  apply hprod.mono'
  · exact (hF.comp ((continuous_snd.div_const X).prodMk continuous_fst)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    calc
      ‖F (p.2 / X) p.1‖ ≤
          C * (1 + |p.2 / X| / Λ) ^ (-(2 : ℝ)) *
            (1 + |p.1| / Λ) ^ (-(2 : ℝ)) := hb _ _
      _ = C * ((1 + |p.1| / Λ) ^ (-(2 : ℝ)) *
            (1 + |p.2 / X| / Λ) ^ (-(2 : ℝ))) := by ring


end FoldKer792806
end


-- 原模块 FoldKerInvTransform806
section
open MeasureTheory Complex Real FourierTransform Set

namespace FoldKer792806

noncomputable def doubleAngular (K : ℝ → ℝ → ℂ) (v s : ℝ) : ℂ :=
  angular (fun q => angular (fun z => K z q) s) v

theorem continuous_angular_family (H : ℝ → ℝ → ℂ)
    (hH : Continuous (Function.uncurry H)) {a b : ℝ}
    (hzero : ∀ p x : ℝ, x ∉ Icc a b → H p x = 0) :
    Continuous (fun p : ℝ × ℝ => angular (H p.2) p.1) := by
  let f : (ℝ × ℝ) → ℝ → ℂ := fun p x =>
    H p.2 x * Complex.exp (-((p.1 : ℂ) * x * I))
  have hfc : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.2 p.2) :=
      hH.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)) from by fun_prop)
    exact hc.mul (by fun_prop)
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hfc
    (isCompact_Icc : IsCompact (Icc a b))
  have he : (fun p : ℝ × ℝ => angular (H p.2) p.1) =
      fun p => (2 * π : ℂ)⁻¹ * ∫ x in Icc a b, f p x := by
    ext p
    rw [angular_eq]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [f, hzero p.2 x hx])).symm
  rw [he]
  exact continuous_const.mul hc

theorem partial_angular_zero (K : ℝ → ℝ → ℂ) {c d s q : ℝ}
    (hzero : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (hq : q ∉ Icc c d) :
    angular (fun z => K z q) s = 0 := by
  simp [angular_eq, hzero _ _ hq]

theorem continuous_partial_angular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b : ℝ}
    (hzero : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0) :
    Continuous (fun p : ℝ × ℝ => angular (fun z => K z p.2) p.1) := by
  exact continuous_angular_family (fun q z => K z q)
    (hK.comp continuous_swap) (fun q z hz => hzero z q hz)

theorem continuous_doubleAngular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b c d : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) :
    Continuous (Function.uncurry (doubleAngular K)) := by
  have hc := continuous_partial_angular K hK hz
  exact continuous_angular_family (fun s q => angular (fun z => K z q) s) hc
    (fun s q h => partial_angular_zero K hq h)

theorem integrable_partial_angular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b c d : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (s : ℝ) :
    Integrable (fun q => angular (fun z => K z q) s) := by
  have hc := (continuous_partial_angular K hK hz).comp
    ((continuous_const (y := s)).prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc c d))
  intro q h
  exact partial_angular_zero K hq h

theorem integrable_fourier_of_angular {f : ℝ → ℂ} (hf : Integrable (angular f)) :
    Integrable (𝓕 f) := by
  have hc : IsUnit (2 * π : ℂ)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero (by
    exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)))
  have hi := (integrable_const_mul_iff hc (fun u : ℝ => 𝓕 f (u / (2 * π)))).mp hf
  exact (integrable_comp_div_iff (𝓕 f) (by positivity : (2 * π : ℝ) ≠ 0)).mp hi

structure SliceData (K : ℝ → ℝ → ℂ) : Prop where
  continuous_K : ∀ q, Continuous (fun z => K z q)
  integrable_K : ∀ q, Integrable (fun z => K z q)
  integrable_fourier_K : ∀ q, Integrable (𝓕 (fun z => K z q))
  continuous_A : ∀ s, Continuous (fun q => angular (fun z => K z q) s)
  integrable_A : ∀ s, Integrable (fun q => angular (fun z => K z q) s)
  integrable_fourier_A : ∀ s, Integrable (𝓕 (fun q => angular (fun z => K z q) s))

theorem sliceData_of_moments (K : ℝ → ℝ → ℂ)
    (hKs : ContDiff ℝ 2 (Function.uncurry K)) {a b c d Λ C : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (hΛ : 0 < Λ)
    (hm : ∀ v s : ℝ, ‖doubleAngular K v s‖ ≤ C ∧
      (|v| / Λ) ^ 2 * ‖doubleAngular K v s‖ ≤ C) :
    SliceData K ∧ Continuous (Function.uncurry (doubleAngular K)) := by
  have hK := hKs.continuous
  have hA := continuous_partial_angular K hK hz
  have hF := continuous_doubleAngular K hK hz hq
  have hcs : ∀ q : ℝ, HasCompactSupport (fun z => K z q) := by
    intro q
    exact HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc a b)) (fun z h => hz z q h)
  refine ⟨?_, hF⟩
  constructor
  · intro q
    exact hK.comp (continuous_id.prodMk (continuous_const (y := q)))
  · intro q
    exact (hK.comp (continuous_id.prodMk (continuous_const (y := q)))).integrable_of_hasCompactSupport
      (hcs q)
  · intro q
    exact integrable_fourier_C2 (hKs.comp (contDiff_id.prodMk (contDiff_const (c := q)))) (hcs q)
  · intro s
    have hp : Continuous (fun q : ℝ => (s, q)) := by fun_prop
    have hh := hA.comp hp
    exact hh
  · intro s
    exact integrable_partial_angular K hK hz hq s
  · intro s
    apply integrable_fourier_of_angular
    have hp : Continuous (fun v : ℝ => (v, s)) := by fun_prop
    have hh := hF.comp hp
    apply integrable_of_pure_square hh hΛ
    · intro v
      exact (hm v s).1
    · intro v
      exact (hm v s).2


end FoldKer792806
end


-- 原模块 FoldKerInvSupport806
section
open MeasureTheory Complex Real FourierTransform Set

namespace FoldKer792806

theorem log_sub_le_twice {a b : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ 2 * (b - a) := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hlog : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log hap hab)
  have h := Real.log_le_sub_one_of_pos (div_pos hbp hap)
  rw [Real.log_div hbp.ne' hap.ne'] at h
  have hh : a * (Real.log b - Real.log a) ≤ b - a := by
    calc
      _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h hap.le
      _ = b - a := by field_simp
  nlinarith

theorem abs_log_sub_le_twice {a b : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) :
    |Real.log b - Real.log a| ≤ 2 * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact log_sub_le_twice ha hb hab
  · rw [abs_sub_comm (Real.log b), abs_sub_comm b]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact log_sub_le_twice hb ha hba

theorem kernel_continuous (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (X lam : ℝ) : Continuous (Function.uncurry (kernel φ ψ X lam)) := by
  unfold kernel Function.uncurry
  fun_prop

theorem kernel_smooth (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (X lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel φ ψ X lam)) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      φ (Real.exp p.1) * φ (Real.exp (p.1 + p.2 / X))) := by fun_prop
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      X * Real.exp p.1 * (Real.exp (p.2 / X) - 1)) := by fun_prop
  have haC := Complex.ofRealCLM.contDiff.comp ha
  have hψC := Complex.ofRealCLM.contDiff.comp (hψ.comp hu)
  have huC := Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := lam)).mul hu)
  exact (haC.mul hψC).mul (((contDiff_const (c := (2 * π * I : ℂ))).mul huC).cexp)

/-- Uniform support in z and q uses only pointwise cutoff vanishing. -/
theorem kernel_support_bound (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam z q : ℝ} (hX : 0 < X)
    (hψ : ∀ u : ℝ, R < |u| → ψ u = 0)
    (hk : kernel φ ψ X lam z q ≠ 0) :
    Real.log (1 / 2) ≤ z ∧ z ≤ Real.log 32 ∧ |q| ≤ 2 * R := by
  let a := Real.exp z
  let b := Real.exp (z + q / X)
  let u := X * Real.exp z * (Real.exp (q / X) - 1)
  have hφa : φ a ≠ 0 := by
    intro h
    apply hk
    simp [kernel, a] at h ⊢
    rw [h]
    simp
  have hφb : φ b ≠ 0 := by
    intro h
    apply hk
    simp only [kernel]
    simp only [b] at h
    rw [h]
    simp
  have hψu : ψ u ≠ 0 := by
    intro h
    apply hk
    simp only [kernel]
    simp only [u] at h
    rw [h]
    simp
  have hal : (1 / 2 : ℝ) ≤ a := le_of_not_gt (fun h => hφa (hφ a (Or.inl h)))
  have hau : a ≤ 32 := le_of_not_gt (fun h => hφa (hφ a (Or.inr h)))
  have hbl : (1 / 2 : ℝ) ≤ b := le_of_not_gt (fun h => hφb (hφ b (Or.inl h)))
  have hur : |u| ≤ R := le_of_not_gt (fun h => hψu (hψ u h))
  have hla : Real.log a = z := Real.log_exp z
  have hlb : Real.log b = z + q / X := Real.log_exp _
  have hu : u = X * (b - a) := by dsimp [u, b, a]; rw [Real.exp_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hla]
    exact Real.log_le_log (by norm_num) hal
  · rw [← hla]
    exact Real.log_le_log (Real.exp_pos z) hau
  · have hlog := abs_log_sub_le_twice hal hbl
    rw [hla, hlb] at hlog
    have hsub : z + q / X - z = q / X := by ring
    rw [hsub, abs_div, abs_of_pos hX] at hlog
    have hq : |q| ≤ 2 * |u| := by
      rw [hu, abs_mul, abs_of_pos hX]
      have ht := (div_le_iff₀ hX).mp hlog
      nlinarith
    linarith

theorem kernel_hasCompactSupport (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) :
    HasCompactSupport (Function.uncurry (kernel φ ψ X lam)) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod (isCompact_Icc :
    IsCompact (Set.Icc (-2 * R) (2 * R))))
  intro p hp
  by_contra hn
  obtain ⟨hzl, hzu, hq⟩ := kernel_support_bound φ ψ hφ hX hψ hn
  apply hp
  refine ⟨⟨hzl, hzu⟩, ?_⟩
  simpa only [neg_mul, Set.mem_Icc] using abs_le.mp hq

theorem compact_support_radius {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, R < |u| → ψ u = 0 := by
  obtain ⟨R, hR, hb⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR, ?_⟩
  intro u hu
  by_contra h
  have := hb u (subset_tsupport ψ h)
  rw [Real.norm_eq_abs] at this
  linarith

theorem kernel_zslice_compact (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) (q : ℝ) :
    HasCompactSupport (fun z => kernel φ ψ X lam z q) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (Real.log (1 / 2)) (Real.log 32)))
  intro z hz
  by_contra hn
  obtain ⟨hzl, hzu, _⟩ := kernel_support_bound φ ψ hφ hX hψ hn
  exact hz ⟨hzl, hzu⟩

theorem kernel_qslice_compact (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) (z : ℝ) :
    HasCompactSupport (fun q => kernel φ ψ X lam z q) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-(2 * R)) (2 * R)))
  intro q hq
  by_contra hn
  have hb := (kernel_support_bound φ ψ hφ hX hψ hn).2.2
  exact hq (abs_le.mp hb)

theorem kernel_zslice_fourier_integrable (φ ψ : ℝ → ℝ)
    (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) (q : ℝ) :
    Integrable (𝓕 (fun z => kernel φ ψ X lam z q)) := by
  have hs := (kernel_smooth φ ψ hφs hψs X lam).comp
    (contDiff_id.prodMk (contDiff_const (c := q)))
  exact integrable_fourier_C2 (hs.of_le (by simp))
    (kernel_zslice_compact φ ψ hφ hX hψ q)

noncomputable def cutoffBump : ContDiffBump (17 / 2 : ℝ) :=
  ⟨15 / 2, 8, by norm_num, by norm_num⟩

theorem cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) (cutoffBump : ℝ → ℝ) :=
  cutoffBump.contDiff

theorem cutoff_compact : HasCompactSupport (cutoffBump : ℝ → ℝ) :=
  cutoffBump.hasCompactSupport

theorem cutoff_one (w : ℝ) (hw : 1 ≤ w) (hw' : w ≤ 16) : cutoffBump w = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  change |w - 17 / 2| ≤ 15 / 2
  rw [abs_le]
  constructor <;> linarith

theorem cutoff_zero (y : ℝ) (hy : y < (1 / 2 : ℝ) ∨ 32 < y) : cutoffBump y = 0 := by
  apply cutoffBump.zero_of_le_dist
  change 8 ≤ |y - 17 / 2|
  rcases hy with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith


end FoldKer792806
end


-- 原模块 FoldKerInvAssembly806
section
open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- The remaining uniform Fourier estimate. Every constant is outside Λ,X,lam.
The frequency coordinates are divided by Λ before raising to a natural power.
This definition is not claimed proved in the local partial packet. -/
def UniformKernelData : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ (φ : ℝ → ℝ) (X0 : ℝ) (D : ℕ → ℝ),
      (∀ w : ℝ, 1 ≤ w → w ≤ 16 → φ w = 1) ∧ 1 ≤ X0 ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K := kernel φ ψ X lam
        SliceData K ∧ Continuous (Function.uncurry (doubleAngular K)) ∧
          ∀ (n : ℕ) (v s : ℝ),
            ‖doubleAngular K v s‖ ≤ D n ∧
            (|v| / Λ) ^ n * ‖doubleAngular K v s‖ ≤ D n ∧
            (|s| / Λ) ^ n * ‖doubleAngular K v s‖ ≤ D n

/-- A partial assembly, with the one still-open premise displayed as an argument.
The conclusion is the exact top-level audit's definition, imported without restatement. -/
theorem kerInv_of_uniformData (h : UniformKernelData) : ArcsFold.ArcsMJ.KerInv := by
  intro ψ hψ hc j
  obtain ⟨φ, X0, D, hφ, hX0, hdata⟩ := h ψ hψ hc
  refine ⟨3 * 4 ^ j * D (2 * j), X0, ?_⟩
  intro Λ X lam hΛ hX hlam
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  obtain ⟨hslice, hcont, hmom⟩ := hdata Λ X lam hΛ hX hlam
  let K := kernel φ ψ X lam
  let F := doubleAngular K
  have hdecay : ∀ (k : ℕ) (v s : ℝ), ‖F v s‖ ≤
      (3 * 4 ^ k * D (2 * k)) * (1 + |v| / Λ) ^ (-(k : ℝ)) *
        (1 + |s| / Λ) ^ (-(k : ℝ)) := by
    intro k v s
    obtain ⟨h0, hv, hs⟩ := hmom (2 * k) v s
    exact product_decay_of_pure (norm_nonneg _) (by positivity) (by positivity) k h0 hv hs
  refine ⟨F, hcont, hdecay j, ?_, ?_⟩
  · exact integrable_rescaled_of_decay F hcont hΛp hXp (hdecay 2)
  · intro w w' hw hw16 hw' hw'16
    apply kernel_inversion_frozen φ ψ F lam hXp (by linarith) (by linarith)
      (hφ w hw hw16) (hφ w' hw' hw'16)
    intro z q
    exact two_inversions K hslice.continuous_K hslice.integrable_K
      hslice.integrable_fourier_K hslice.continuous_A hslice.integrable_A
      hslice.integrable_fourier_A z q

/-- Sharper remaining gap: pure normalized Fourier moments for one fixed cutoff.
No regularity or L1 assumptions are included; those are discharged below.
Proving this Prop would complete the target through kerInv_of_uniformMoments. -/
def UniformMoments : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ D : ℕ → ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      let F := doubleAngular (kernel (cutoffBump : ℝ → ℝ) ψ X lam)
      ∀ (n : ℕ) (v s : ℝ),
        ‖F v s‖ ≤ D n ∧ (|v| / Λ) ^ n * ‖F v s‖ ≤ D n ∧
          (|s| / Λ) ^ n * ‖F v s‖ ≤ D n

theorem uniformData_of_moments (h : UniformMoments) : UniformKernelData := by
  intro ψ hψ hcψ
  obtain ⟨D, hD⟩ := h ψ hψ hcψ
  obtain ⟨R, hR, hψzero⟩ := compact_support_radius hcψ
  refine ⟨(cutoffBump : ℝ → ℝ), 1, D, cutoff_one, le_rfl, ?_⟩
  intro Λ X lam hΛ hX hlam
  have hXp : 0 < X := by linarith
  have hΛp : 0 < Λ := by linarith
  let K := kernel (cutoffBump : ℝ → ℝ) ψ X lam
  have hK : Continuous (Function.uncurry K) :=
    kernel_continuous _ ψ cutoff_smooth.continuous hψ.continuous X lam
  have hz : ∀ z q : ℝ, z ∉ Set.Icc (Real.log (1 / 2)) (Real.log 32) → K z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl, hu, _⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψzero hn
    exact hz ⟨hl, hu⟩
  have hq : ∀ z q : ℝ, q ∉ Set.Icc (-(2 * R)) (2 * R) → K z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψzero hn).2.2
    exact hq (abs_le.mp hb)
  have hKs : ContDiff ℝ 2 (Function.uncurry K) :=
    (kernel_smooth _ ψ cutoff_smooth hψ X lam).of_le (by simp)
  have hm : ∀ v s : ℝ, ‖doubleAngular K v s‖ ≤ D 2 ∧
      (|v| / Λ) ^ 2 * ‖doubleAngular K v s‖ ≤ D 2 := by
    intro v s
    exact ⟨(hD Λ X lam hΛ hX hlam 2 v s).1, (hD Λ X lam hΛ hX hlam 2 v s).2.1⟩
  obtain ⟨hslice, hF⟩ := sliceData_of_moments K hKs hz hq hΛp hm
  exact ⟨hslice, hF, hD Λ X lam hΛ hX hlam⟩

theorem kerInv_of_uniformMoments (h : UniformMoments) : ArcsFold.ArcsMJ.KerInv :=
  kerInv_of_uniformData (uniformData_of_moments h)


end FoldKer792806
end


-- 原模块 FoldKerInvFubini806
section
open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

theorem doubleAngular_eq (K : ℝ → ℝ → ℂ) (v s : ℝ) :
    doubleAngular K v s = (2 * π : ℂ)⁻¹ * (2 * π : ℂ)⁻¹ *
      ∫ q : ℝ, ∫ z : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I)) := by
  unfold doubleAngular
  rw [angular_eq]
  have hp : ∀ q : ℝ,
      angular (fun z => K z q) s * Complex.exp (-((v : ℂ) * q * I)) =
      (2 * π : ℂ)⁻¹ * ∫ z : ℝ,
        K z q * Complex.exp (-((s : ℂ) * z * I)) *
          Complex.exp (-((v : ℂ) * q * I)) := by
    intro q
    rw [angular_eq, integral_mul_const]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  ring

/-- Fubini exposes the other pure slice, without differentiating a partial transform. -/
theorem doubleAngular_swap (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) (hcK : HasCompactSupport (Function.uncurry K))
    (v s : ℝ) :
    doubleAngular K v s = doubleAngular (fun q z => K z q) s v := by
  let f : ℝ → ℝ → ℂ := fun z q =>
    K z q * Complex.exp (-((s : ℂ) * z * I)) * Complex.exp (-((v : ℂ) * q * I))
  have hfc : Continuous (Function.uncurry f) := by
    exact (hK.mul (by fun_prop)).mul (by fun_prop)
  have hfcs : HasCompactSupport (Function.uncurry f) :=
    (hcK.mul_right).mul_right
  have hs := integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) hfc hfcs
  rw [doubleAngular_eq, doubleAngular_eq]
  refine congrArg (fun z : ℂ => (2 * π : ℂ)⁻¹ * (2 * π : ℂ)⁻¹ * z) ?_
  calc
    (∫ q : ℝ, ∫ z : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I))) =
      ∫ z : ℝ, ∫ q : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I)) := hs.symm
    _ = ∫ z : ℝ, ∫ q : ℝ, K z q * Complex.exp (-((v : ℂ) * q * I)) *
        Complex.exp (-((s : ℂ) * z * I)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      apply integral_congr_ae
      filter_upwards [] with q
      ring


end FoldKer792806
end


-- 原模块 FoldKerInvMoments806
section
open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- Exact angular normalization eliminates every 2π from the derivative multiplier. -/
theorem angular_moment_le {f : ℝ → ℂ} (n : ℕ) (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) (v : ℝ) :
    |v| ^ n * ‖angular f v‖ ≤ (2 * π)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have hpc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm : (2 * π * I : ℂ) * ((v / (2 * π) : ℝ) : ℂ) = (v : ℂ) * I := by
    push_cast
    field_simp
    <;> ring
  have hd := congrFun (Real.fourier_iteratedDeriv (N := (n : ℕ∞)) hf
    (fun k hk => integrable_iteratedDeriv hf hc k (by exact_mod_cast hk)) (by rfl))
      (v / (2 * π))
  have hn : ‖𝓕 (iteratedDeriv n f) (v / (2 * π))‖ =
      |v| ^ n * ‖𝓕 f (v / (2 * π))‖ := by
    rw [hd, norm_smul, norm_pow, hm]
    simp
  have ha : ‖angular f v‖ = (2 * π)⁻¹ * ‖𝓕 f (v / (2 * π))‖ := by
    unfold angular
    rw [norm_mul, norm_inv]
    congr 2
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.norm_of_nonneg hp.le
  calc
    |v| ^ n * ‖angular f v‖ = (2 * π)⁻¹ * ‖𝓕 (iteratedDeriv n f) (v / (2 * π))‖ := by
      rw [ha, hn]
      ring
    _ ≤ (2 * π)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ :=
      mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (by positivity)


end FoldKer792806
end


-- 原模块 FoldKerInvCompact800806
section
open MeasureTheory Complex Real Set
open scoped Topology
namespace FoldKer800806

noncomputable def E (x : ℝ) : ℝ := dslope Real.exp 0 x

theorem E_mul (x : ℝ) : x * E x = Real.exp x - 1 := by
  simpa [E, smul_eq_mul] using sub_smul_dslope Real.exp 0 x

theorem E_smooth : ContDiff ℝ (⊤ : ℕ∞) E := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p, hp⟩ := analyticAt_rexp (x := 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have hh : (fun t : ℝ => (Real.exp t - 1) / t) =ᶠ[𝓝 x] E := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      simp [E, dslope_of_ne Real.exp ht, slope_def_field, div_eq_mul_inv]
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.exp t - 1) / t) x from by
      fun_prop (disch := exact hx)).congr_of_eventuallyEq hh.symm

noncomputable def U (z q e : ℝ) : ℝ := q * Real.exp z * E (e*q)

theorem U_at_inv {X : ℝ} (hX : X ≠ 0) (z q : ℝ) :
    U z q X⁻¹ = X * Real.exp z * (Real.exp (q/X)-1) := by
  have h := E_mul (X⁻¹*q)
  rw [div_eq_inv_mul] at ⊢
  unfold U
  calc
    q * Real.exp z * E (X⁻¹*q) = X * Real.exp z * ((X⁻¹*q)*E (X⁻¹*q)) := by
      field_simp
    _ = _ := by rw [h]


abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable def amplitude (φ ψ : ℝ → ℝ) (z q e : ℝ) : ℝ :=
  φ (Real.exp z) * φ (Real.exp (z+e*q)) * ψ (U z q e)

noncomputable def normalizedZ (φ ψ : ℝ → ℝ) (p : Params) (t : ℝ) : ℂ :=
  (amplitude φ ψ (p.1+p.2.2.2.2*t) p.2.1 p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I* (p.2.2.2.1 * U p.1 p.2.1 p.2.2.1 * t *
      E (p.2.2.2.2*t) : ℝ))

noncomputable def normalizedQ (φ ψ : ℝ → ℝ) (p : Params) (t : ℝ) : ℂ :=
  (amplitude φ ψ p.1 (p.2.1+p.2.2.2.2*t) p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I* (p.2.2.2.1 * Real.exp (p.1+p.2.2.1*p.2.1) * t *
      E (p.2.2.1*p.2.2.2.2*t) : ℝ))

theorem amplitude_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => amplitude φ ψ p.1 p.2.1 p.2.2) := by
  unfold amplitude U
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => E (p.2.2*p.2.1)) :=
    E_smooth.comp (by fun_prop)
  fun_prop

theorem normalizedZ_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedZ φ ψ)) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ =>
      (p.1.1+p.1.2.2.2.2*p.2,p.1.2.1,p.1.2.2.1)) from by fun_prop)
  have he := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.2.2*p.2) from by fun_prop)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => U p.1.1 p.1.2.1 p.1.2.2.1) := by
    unfold U
    have hE := E_smooth.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.1*p.1.2.1) from by fun_prop)
    fun_prop
  unfold normalizedZ Function.uncurry
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*π*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Params × ℝ => p.1.2.2.2.1 * U p.1.1 p.1.2.1 p.1.2.2.1 * p.2)).mul he))).cexp)

theorem normalizedQ_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedQ φ ψ)) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ =>
      (p.1.1,p.1.2.1+p.1.2.2.2.2*p.2,p.1.2.2.1)) from by fun_prop)
  have he := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.1*p.1.2.2.2.2*p.2) from by fun_prop)
  unfold normalizedQ Function.uncurry
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*π*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Params × ℝ => p.1.2.2.2.1 * Real.exp (p.1.1+p.1.2.2.1*p.1.2.1) * p.2)).mul he))).cexp)

theorem joint_deriv_smooth (H : Params → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => deriv (H p.1) p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun p : Params × ℝ => fun t : ℝ => H p.1 t)) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd := hu.fderiv (f := fun p : Params × ℝ => fun t : ℝ => H p.1 t)
    (g := fun p : Params × ℝ => p.2) contDiff_snd
    (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)
  have ha := hd.clm_apply (contDiff_const (c := (1 : ℝ)))
  simpa only [deriv] using ha

theorem joint_iterated_smooth (n : ℕ) (H : Params → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => iteratedDeriv n (H p.1) p.2) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    have hd := joint_deriv_smooth H hH
    simpa only [iteratedDeriv_succ'] using ih (fun p t => deriv (H p) t) hd

theorem normalized_bounds (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (R : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Params,
      p.1 ∈ Icc (Real.log (1/2)) (Real.log 32) → p.2.1 ∈ Icc (-(2*R)) (2*R) →
      p.2.2.1 ∈ Icc 0 1 → p.2.2.2.1 ∈ Icc (-1) 1 → p.2.2.2.2 ∈ Icc 0 1 →
      ‖iteratedDeriv n (normalizedZ φ ψ p) 0‖ ≤ C ∧
      ‖iteratedDeriv n (normalizedQ φ ψ p) 0‖ ≤ C := by
  let S : Set Params := (Icc (Real.log (1/2)) (Real.log 32)).prod
    ((Icc (-(2*R)) (2*R)).prod ((Icc 0 1).prod ((Icc (-1) 1).prod (Icc 0 1))))
  have hS : IsCompact S := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hz := (joint_iterated_smooth n _ (normalizedZ_smooth φ ψ hφ hψ)).continuous.comp
    (show Continuous (fun p : Params => (p,(0 : ℝ))) from by fun_prop)
  have hq := (joint_iterated_smooth n _ (normalizedQ_smooth φ ψ hφ hψ)).continuous.comp
    (show Continuous (fun p : Params => (p,(0 : ℝ))) from by fun_prop)
  obtain ⟨Cz,hCz⟩ := hS.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨Cq,hCq⟩ := hS.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max 0 (max Cz Cq), le_max_left _ _, ?_⟩
  intro p hpz hpq hpe hpt hpd
  have hp : p ∈ S := ⟨hpz,hpq,hpe,hpt,hpd⟩
  exact ⟨(hCz p hp).trans ((le_max_left Cz Cq).trans (le_max_right _ _)),
    (hCq p hp).trans ((le_max_right Cz Cq).trans (le_max_right _ _))⟩


end FoldKer800806
end


-- 原模块 FoldKerInvTransfer800806
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

theorem U_z_add (z q e h : ℝ) : U (z+h) q e = Real.exp h * U z q e := by
  simp only [U, Real.exp_add]
  ring

theorem e_mul_U (z q e : ℝ) : e * U z q e = Real.exp z * (Real.exp (e*q)-1) := by
  unfold U
  calc
    e * (q * Real.exp z * E (e*q)) = Real.exp z * ((e*q)*E (e*q)) := by ring
    _ = _ := by rw [E_mul]

theorem U_q_add (z q e h : ℝ) (he : e ≠ 0) :
    U z (q+h) e - U z q e = Real.exp (z+e*q) * h * E (e*h) := by
  apply mul_left_cancel₀ he
  rw [mul_sub, e_mul_U, e_mul_U]
  have hh := E_mul (e*h)
  calc
    Real.exp z * (Real.exp (e*(q+h))-1) - Real.exp z * (Real.exp (e*q)-1) =
      Real.exp z * Real.exp (e*q) * (Real.exp (e*h)-1) := by
        rw [mul_add, Real.exp_add]
        ring
    _ = e * (Real.exp (z+e*q) * h * E (e*h)) := by
      rw [Real.exp_add, ← hh]
      ring

theorem amplitude_at_inv (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0) (z q : ℝ) :
    (amplitude φ ψ z q X⁻¹ : ℂ) =
      (φ (Real.exp z) * φ (Real.exp (z+q/X)) : ℝ) *
        (ψ (X * Real.exp z * (Real.exp (q/X)-1)) : ℝ) := by
  simp only [amplitude, U_at_inv hX, div_eq_inv_mul, Complex.ofReal_mul]

theorem normalizedZ_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q t : ℝ) :
    normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ) t =
      kernel φ ψ X lam (z+δ*t) q *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * U z q X⁻¹ * t * E (δ*t) =
      lam * U (z+δ*t) q X⁻¹ - lam * U z q X⁻¹ := by
    rw [U_z_add]
    calc
      (lam*δ) * U z q X⁻¹ * t * E (δ*t) =
        lam * U z q X⁻¹ * ((δ*t)*E (δ*t)) := by ring
      _ = _ := by rw [E_mul]; ring
  simp only [normalizedZ, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring

theorem normalizedQ_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q t : ℝ) :
    normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ) t =
      kernel φ ψ X lam z (q+δ*t) *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * Real.exp (z+X⁻¹*q) * t * E (X⁻¹*δ*t) =
      lam * U z (q+δ*t) X⁻¹ - lam * U z q X⁻¹ := by
    rw [← mul_sub, U_q_add z q X⁻¹ (δ*t) (inv_ne_zero hX)]
    simp only [mul_assoc]
    ring
  simp only [normalizedQ, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring

theorem norm_phase (u : ℝ) : ‖Complex.exp (-(2*Real.pi*I*(u : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem scaled_iterated_norm (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (δ a : ℝ) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖iteratedDeriv n (fun t => f (a+δ*t)*c) 0‖ = |δ|^n * ‖iteratedDeriv n f a‖ := by
  rw [iteratedDeriv_mul_const_field, norm_mul, hc, mul_one]
  have hs : ContDiff ℝ n (fun t => f (a+t)) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hd := congrFun (iteratedDeriv_comp_const_smul hs δ) 0
  rw [hd, norm_smul, norm_pow, Real.norm_eq_abs, iteratedDeriv_comp_const_add]
  simp

theorem normalizedZ_derivative_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (n : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv n (normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ)) 0‖ =
      |δ|^n * ‖iteratedDeriv n (fun z => kernel φ ψ X lam z q) z‖ := by
  have he : normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ) =
      fun t => kernel φ ψ X lam (z+δ*t) q *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
    ext t
    exact normalizedZ_eq φ ψ hX lam δ z q t
  rw [he]
  exact scaled_iterated_norm _
    ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_id.prodMk contDiff_const))
    n δ z _ (norm_phase _)

theorem normalizedQ_derivative_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (n : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv n (normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ)) 0‖ =
      |δ|^n * ‖iteratedDeriv n (fun q => kernel φ ψ X lam z q) q‖ := by
  have he : normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ) =
      fun t => kernel φ ψ X lam z (q+δ*t) *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
    ext t
    exact normalizedQ_eq φ ψ hX lam δ z q t
  rw [he]
  exact scaled_iterated_norm _
    ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_const.prodMk contDiff_id))
    n δ q _ (norm_phase _)

end FoldKer800806
end


-- 原模块 FoldKerInvSlices800806
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

theorem tsupport_iterated_subset (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem iterated_zero_outside {f : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S)
    (hf : ∀ x, x ∉ S → f x = 0) (n : ℕ) {x : ℝ} (hx : x ∉ S) :
    iteratedDeriv n f x = 0 := by
  by_contra hn
  have hts : tsupport f ⊆ S := closure_minimal
    (fun y hy => by by_contra h; exact hy (hf y h)) hS
  exact hx (hts (tsupport_iterated_subset f n (subset_tsupport _ hn)))

theorem pure_slice_bounds (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hψ0 : ∀ u : ℝ, R < |u| → ψ u = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      ∀ z q : ℝ,
        ‖iteratedDeriv n (fun z => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) z‖ ≤ C*Λ^n ∧
        ‖iteratedDeriv n (fun q => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) q‖ ≤ C*Λ^n := by
  obtain ⟨C,hC,hbound⟩ := normalized_bounds (cutoffBump : ℝ → ℝ) ψ cutoff_smooth hψ R n
  refine ⟨C,hC,?_⟩
  intro Λ X lam hΛ hX hlam z q
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  have hz0 : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact hz ⟨hl,hu⟩
  have hq0 : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact hq (abs_le.mp hb)
  by_cases hz : z ∈ Icc (Real.log (1/2)) (Real.log 32)
  · by_cases hq : q ∈ Icc (-(2*R)) (2*R)
    · have he : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hXp.le, inv_le_one_of_one_le₀ hX⟩
      have hd : Λ⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hΛp.le, inv_le_one_of_one_le₀ hΛ⟩
      have ht : lam*Λ⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        have hh : |lam*Λ⁻¹| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΛp)]
          calc
            |lam| * Λ⁻¹ ≤ Λ*Λ⁻¹ := mul_le_mul_of_nonneg_right hlam (inv_nonneg.mpr hΛp.le)
            _ = 1 := mul_inv_cancel₀ hΛp.ne'
        exact abs_le.mp hh
      obtain ⟨hbz,hbq⟩ := hbound (z,q,X⁻¹,lam*Λ⁻¹,Λ⁻¹) hz hq he ht hd
      rw [normalizedZ_derivative_norm _ ψ cutoff_smooth hψ hXp.ne' n] at hbz
      rw [normalizedQ_derivative_norm _ ψ cutoff_smooth hψ hXp.ne' n] at hbq
      have transfer : ∀ a : ℝ, |Λ⁻¹|^n*a ≤ C → a ≤ C*Λ^n := by
        intro a ha
        rw [abs_of_pos (inv_pos.mpr hΛp), inv_pow] at ha
        calc
          a = (Λ^n) * ((Λ^n)⁻¹*a) := by field_simp
          _ ≤ (Λ^n)*C := mul_le_mul_of_nonneg_left ha (by positivity)
          _ = _ := by ring
      exact ⟨transfer _ hbz, transfer _ hbq⟩
    · have hzero : (fun z => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) = 0 :=
        funext (fun z => hq0 z q hq)
      have hqzero := iterated_zero_outside isClosed_Icc (hq0 z) n hq
      rw [hzero, iteratedDeriv_const_zero, hqzero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  · have hzero : (fun q => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) = 0 :=
      funext (fun q => hz0 z q hz)
    have hzzero := iterated_zero_outside isClosed_Icc (fun z hz => hz0 z q hz) n hz
    rw [hzero, iteratedDeriv_const_zero, hzzero, norm_zero]
    exact ⟨by positivity, by positivity⟩

end FoldKer800806
end


-- 原模块 FoldKerMixedSmooth806
section
open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806

theorem param_deriv_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → ℝ → ℂ) (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => deriv (H p.1) p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p : P × ℝ => fun t : ℝ => H p.1 t)) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd := hu.fderiv (f := fun p : P × ℝ => fun t : ℝ => H p.1 t)
    (g := fun p : P × ℝ => p.2) contDiff_snd
    (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)
  simpa only [deriv] using hd.clm_apply (contDiff_const (c := (1 : ℝ)))

theorem param_iterated_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (n : ℕ) (H : P → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => iteratedDeriv n (H p.1) p.2) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    simpa only [iteratedDeriv_succ'] using
      ih (fun p t => deriv (H p) t) (param_deriv_smooth H hH)

noncomputable def mixedPhase (p : Params) (u v : ℝ) : ℝ :=
  U p.1 p.2.1 p.2.2.1 * u * E (p.2.2.2.2*u) +
    Real.exp (p.1+p.2.2.2.2*u+p.2.2.1*p.2.1) * v * E (p.2.2.1*p.2.2.2.2*v)

noncomputable def normalized (φ ψ : ℝ → ℝ) (p : Params) (u v : ℝ) : ℂ :=
  (amplitude φ ψ (p.1+p.2.2.2.2*u) (p.2.1+p.2.2.2.2*v) p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I*(p.2.2.2.1*mixedPhase p u v : ℝ))

theorem normalized_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => normalized φ ψ p.1.1 p.1.2 p.2) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ =>
      (p.1.1.1+p.1.1.2.2.2.2*p.1.2,p.1.1.2.1+p.1.1.2.2.2.2*p.2,p.1.1.2.2.1)) from by fun_prop)
  have hE1 := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.2.2*p.1.2) from by fun_prop)
  have hE2 := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.1*p.1.1.2.2.2.2*p.2) from by fun_prop)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => U p.1.1.1 p.1.1.2.1 p.1.1.2.2.1) := by
    unfold U
    have he := E_smooth.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.1*p.1.1.2.1) from by fun_prop)
    fun_prop
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ =>
      p.1.1.2.2.2.1 * mixedPhase p.1.1 p.1.2 p.2) := by
    unfold mixedPhase
    fun_prop
  unfold normalized
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*Real.pi*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp hp)).cexp)

theorem param_mixed_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → ℝ → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : (P × ℝ) × ℝ => H p.1.1 p.1.2 p.2))
    (j1 j2 : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : P =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (H p u) 0) 0) := by
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun p : (P × ℝ) × ℝ =>
      iteratedDeriv j2 (H p.1.1 p.1.2) p.2) :=
    param_iterated_smooth j2 (fun p : P × ℝ => H p.1 p.2) hH
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => (p,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ =>
      iteratedDeriv j2 (H p.1 p.2) 0) := hi.comp hc
  have ho : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (H p.1 u) 0) p.2) :=
    param_iterated_smooth j1 (fun p u => iteratedDeriv j2 (H p u) 0) he
  have hc' : ContDiff ℝ (⊤ : ℕ∞) (fun p : P => (p,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  exact ho.comp hc'

theorem normalized_mixed_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j1 j2 : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (normalized φ ψ p u) 0) 0) :=
  param_mixed_smooth (normalized φ ψ) (normalized_smooth φ ψ hφ hψ) j1 j2

theorem normalized_bound (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (R : ℝ) (j1 j2 : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : Params,
      p.1 ∈ Icc (Real.log (1/2)) (Real.log 32) → p.2.1 ∈ Icc (-(2*R)) (2*R) →
      p.2.2.1 ∈ Icc 0 1 → p.2.2.2.1 ∈ Icc (-1) 1 → p.2.2.2.2 ∈ Icc 0 1 →
      ‖iteratedDeriv j1 (fun u => iteratedDeriv j2 (normalized φ ψ p u) 0) 0‖ ≤ C := by
  let S : Set Params := (Icc (Real.log (1/2)) (Real.log 32)).prod
    ((Icc (-(2*R)) (2*R)).prod ((Icc 0 1).prod ((Icc (-1) 1).prod (Icc 0 1))))
  have hS : IsCompact S := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (normalized_mixed_smooth φ ψ hφ hψ j1 j2).continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro p hz hq he ht hd
  exact (hC p ⟨hz,hq,he,ht,hd⟩).trans (by linarith [le_max_left C 0])

end FoldKerMixed806
end


-- 原模块 FoldKerMixedTransfer806
section
open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806

theorem normalized_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q u v : ℝ) :
    normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u v =
      kernel φ ψ X lam (z+δ*u) (q+δ*v) *
        Complex.exp (-(2*Real.pi*I*((lam*U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * mixedPhase (z,q,X⁻¹,lam*δ,δ) u v =
      lam * U (z+δ*u) (q+δ*v) X⁻¹ - lam * U z q X⁻¹ := by
    have hq := U_q_add (z+δ*u) q X⁻¹ (δ*v) (inv_ne_zero hX)
    have hz := U_z_add z q X⁻¹ (δ*u)
    have he := E_mul (δ*u)
    dsimp [mixedPhase]
    rw [show X⁻¹*δ*v = X⁻¹*(δ*v) by ring]
    rw [← mul_sub]
    calc
      _ = lam * ((δ*u*E (δ*u))*U z q X⁻¹ +
          Real.exp (z+δ*u+X⁻¹*q)*(δ*v)*E (X⁻¹*(δ*v))) := by ring
      _ = _ := by rw [he, ← hq, hz]; ring
  simp only [normalized, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring

theorem scaled_iterated_value (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (δ a : ℝ) (c : ℂ) :
    iteratedDeriv n (fun t => f (a+δ*t)*c) 0 =
      (δ^n : ℝ) • (iteratedDeriv n f a) * c := by
  rw [iteratedDeriv_mul_const_field]
  have hs : ContDiff ℝ n (fun t => f (a+t)) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hd := congrFun (iteratedDeriv_comp_const_smul hs δ) 0
  rw [hd, iteratedDeriv_comp_const_add]
  simp

theorem mixed_smooth (K : ℝ → ℝ → ℂ)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (n : ℕ) (q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => iteratedDeriv n (K z) q) := by
  exact (param_iterated_smooth n K hK).comp (contDiff_id.prodMk contDiff_const)

theorem normalized_mixed_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (j1 j2 : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv j1 (fun u =>
        iteratedDeriv j2 (normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u) 0) 0‖ =
      |δ|^(j1+j2) * ‖iteratedDeriv j1 (fun z' =>
        iteratedDeriv j2 (kernel φ ψ X lam z') q) z‖ := by
  let c : ℂ := Complex.exp (-(2*Real.pi*I*((lam*U z q X⁻¹ : ℝ) : ℂ)))
  have he : (fun u => iteratedDeriv j2 (normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u) 0) =
      fun u => (δ^j2 : ℝ) •
        iteratedDeriv j2 (kernel φ ψ X lam (z+δ*u)) q * c := by
    funext u
    have hn : normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u =
        fun v => kernel φ ψ X lam (z+δ*u) (q+δ*v)*c := by
      funext v
      exact normalized_eq φ ψ hX lam δ z q u v
    rw [hn]
    exact scaled_iterated_value _
      ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_const.prodMk contDiff_id)) j2 δ q c
  rw [he]
  simp only [Complex.real_smul]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
  have hs := mixed_smooth _ (kernel_smooth φ ψ hφ hψ X lam) j2 q
  have hd := scaled_iterated_value _ hs j1 δ z (1 : ℂ)
  simp only [mul_one] at hd
  rw [hd, norm_mul, norm_mul, norm_phase, mul_one, norm_smul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_add]
  rw [abs_pow]
  ring

end FoldKerMixed806
end


-- 原模块 FoldKDeriv806
section
open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806

theorem mixed_bounds (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hψ0 : ∀ u : ℝ, R < |u| → ψ u = 0) (j1 j2 : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      ∀ z q : ℝ, ‖iteratedDeriv j1 (fun z' =>
        iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) z‖ ≤ C*Λ^(j1+j2) := by
  obtain ⟨C,hC,hbound⟩ := normalized_bound (cutoffBump : ℝ → ℝ) ψ cutoff_smooth hψ R j1 j2
  refine ⟨C,hC,?_⟩
  intro Λ X lam hΛ hX hlam z q
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  have hz0 : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact hz ⟨hl,hu⟩
  have hq0 : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact hq (abs_le.mp hb)
  by_cases hz : z ∈ Icc (Real.log (1/2)) (Real.log 32)
  · by_cases hq : q ∈ Icc (-(2*R)) (2*R)
    · have he : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hXp.le, inv_le_one_of_one_le₀ hX⟩
      have hd : Λ⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hΛp.le, inv_le_one_of_one_le₀ hΛ⟩
      have ht : lam*Λ⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        have hh : |lam*Λ⁻¹| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΛp)]
          calc
            |lam| * Λ⁻¹ ≤ Λ*Λ⁻¹ := mul_le_mul_of_nonneg_right hlam (inv_nonneg.mpr hΛp.le)
            _ = 1 := mul_inv_cancel₀ hΛp.ne'
        exact abs_le.mp hh
      have hb := hbound (z,q,X⁻¹,lam*Λ⁻¹,Λ⁻¹) hz hq he ht hd
      rw [normalized_mixed_norm _ ψ cutoff_smooth hψ hXp.ne' j1 j2] at hb
      rw [abs_of_pos (inv_pos.mpr hΛp), inv_pow] at hb
      calc
        _ = (Λ^(j1+j2)) * ((Λ^(j1+j2))⁻¹ * ‖iteratedDeriv j1 (fun z' =>
          iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) z‖) := by field_simp
        _ ≤ (Λ^(j1+j2))*C := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    · have hzero : (fun z' => iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) = 0 := by
        funext z'
        exact iterated_zero_outside isClosed_Icc (hq0 z') j2 hq
      rw [hzero, iteratedDeriv_const_zero, norm_zero]
      positivity
  · have hinner : ∀ z', z' ∉ Icc (Real.log (1/2)) (Real.log 32) →
        iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q = 0 := by
      intro z' hz'
      have he : kernel (cutoffBump : ℝ → ℝ) ψ X lam z' = 0 := funext (fun q' => hz0 z' q' hz')
      rw [he, iteratedDeriv_const_zero]
    rw [iterated_zero_outside isClosed_Icc hinner j1 hz, norm_zero]
    positivity

theorem kDeriv : ArcsFold.ArcsMJ.KDeriv := by
  intro ψ hψ hc
  obtain ⟨R,hR,hψ0⟩ := compact_support_radius hc
  have hb := fun j1 j2 => mixed_bounds ψ hψ hψ0 j1 j2
  choose D hD hbD using hb
  let Rbig : ℝ := max (max |Real.log (1/2)| |Real.log 32|) (2*R) + 1
  refine ⟨(cutoffBump : ℝ → ℝ),1,Rbig,D,cutoff_smooth,cutoff_compact,cutoff_zero,cutoff_one,
    le_rfl,?_,hD,?_⟩
  · dsimp [Rbig]
    have : 0 ≤ max (max |Real.log (1/2)| |Real.log 32|) (2*R) :=
      (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  · intro Λ X lam hΛ hX hlam
    change ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel (cutoffBump : ℝ → ℝ) ψ X lam)) ∧ _
    refine ⟨kernel_smooth _ ψ cutoff_smooth hψ X lam,
      kernel_hasCompactSupport _ ψ cutoff_zero (by linarith) hψ0,?_,
      (fun j1 j2 z q => hbD j1 j2 Λ X lam hΛ hX hlam z q)⟩
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro p hp
    obtain ⟨hl,hu,hq⟩ := kernel_support_bound _ ψ cutoff_zero (by linarith : 0 < X) hψ0 hp
    have hzlo := (neg_abs_le (Real.log (1/2)))
    have hzhi := le_abs_self (Real.log 32)
    have hr1 : |Real.log (1/2)| ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_left |Real.log (1/2)| |Real.log 32|,
        le_max_left (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    have hr2 : |Real.log 32| ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_right |Real.log (1/2)| |Real.log 32|,
        le_max_left (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    have hr3 : 2*R ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_right (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    exact ⟨⟨by linarith,by linarith⟩,abs_le.mp (hq.trans hr3)⟩

end FoldKerMixed806
end


-- 原模块 FoldKerInvPureMoments800806
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

theorem integral_norm_le_box (f : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Icc a b → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x : ℝ, ‖f x‖) ≤ B*(b-a) := by
  have he : (∫ x in Icc a b, ‖f x‖) = ∫ x : ℝ, ‖f x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, norm_zero])
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (f := fun x => ‖f x‖)
    (s := Icc a b) isCompact_Icc.measure_lt_top
    (fun x hx => by simpa only [Real.norm_eq_abs, abs_norm] using hb x)
  rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _)),
    Real.volume_real_Icc_of_le hab] at hi
  exact hi

theorem norm_angular_le_box (f : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Icc a b → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B) (v : ℝ) :
    ‖angular f v‖ ≤ (2*π)⁻¹*B*(b-a) := by
  rw [angular_eq, norm_mul, norm_inv]
  have hn : ‖(2*π : ℂ)‖ = 2*π := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.norm_of_nonneg (show (0 : ℝ) ≤ 2*π by positivity)
  rw [hn]
  have hi : ‖∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I))‖ ≤ B*(b-a) := by
    have he : (∫ x in Icc a b, f x * Complex.exp (-((v : ℂ)*x*I))) =
        ∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, zero_mul])
    rw [← he]
    have hh := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Icc a b)
      (f := fun x => f x * Complex.exp (-((v : ℂ)*x*I)))
      isCompact_Icc.measure_lt_top (fun x hx => by
        simpa [norm_mul, Complex.norm_exp] using hb x)
    rwa [Real.volume_real_Icc_of_le hab] at hh
  calc
    (2*π)⁻¹ * ‖∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I))‖ ≤
      (2*π)⁻¹*(B*(b-a)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

theorem angular_const_mul (f : ℝ → ℂ) (c : ℂ) (v : ℝ) :
    angular (fun x => c*f x) v = c*angular f v := by
  simp only [angular_eq]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

/-- One pure moment uses only the inner derivative and a compact outer interval. -/
theorem doubleAngular_inner_moment (K : ℝ → ℝ → ℂ) {a b c d B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K))
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0)
    (n : ℕ) (hbound : ∀ z q : ℝ, ‖iteratedDeriv n (fun z => K z q) z‖ ≤ B)
    (v s : ℝ) :
    |s|^n * ‖doubleAngular K v s‖ ≤ (2*π)⁻¹*((2*π)⁻¹*B*(b-a))*(d-c) := by
  let A : ℝ → ℂ := fun q => angular (fun z => K z q) s
  have hA : ∀ q : ℝ, ‖(s : ℂ)^n*A q‖ ≤ (2*π)⁻¹*B*(b-a) := by
    intro q
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hs : ContDiff ℝ n (fun z => K z q) :=
      (hKs.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hc : HasCompactSupport (fun z => K z q) :=
      HasCompactSupport.intro isCompact_Icc (fun z h => hz z q h)
    calc
      |s|^n * ‖A q‖ ≤ (2*π)⁻¹*∫ z : ℝ, ‖iteratedDeriv n (fun z => K z q) z‖ :=
        angular_moment_le n hs hc s
      _ ≤ (2*π)⁻¹*(B*(b-a)) := mul_le_mul_of_nonneg_left
        (integral_norm_le_box _ hab
          (fun z h => iterated_zero_outside isClosed_Icc (fun z h => hz z q h) n h)
          (fun z => hbound z q)) (by positivity)
      _ = _ := by ring
  have hA0 : ∀ q, q ∉ Icc c d → (s : ℂ)^n*A q = 0 := by
    intro q h
    dsimp [A]
    rw [partial_angular_zero K hq h, mul_zero]
  have hh := norm_angular_le_box (fun q => (s : ℂ)^n*A q) hcd hA0 hA v
  rw [angular_const_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

end FoldKer800806
end


-- 原模块 FoldKerInvUniform800806
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

/-- The closed obligation n48, using the exact unchanged definition from n52. -/
theorem uniformMoments : FoldKer792806.UniformMoments := by
  intro ψ hψ hcψ
  obtain ⟨R,hR,hψ0⟩ := compact_support_radius hcψ
  choose C hC hbounds using (fun n : ℕ => pure_slice_bounds ψ hψ hψ0 n)
  let W : ℝ := (2*π)⁻¹*(2*π)⁻¹*(Real.log 32-Real.log (1/2))*(4*R)
  refine ⟨fun n => max (W*C 0) (W*C n), ?_⟩
  intro Λ X lam hΛ hX hlam
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  let K := kernel (cutoffBump : ℝ → ℝ) ψ X lam
  have hKs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) :=
    kernel_smooth _ ψ cutoff_smooth hψ X lam
  have hKc : HasCompactSupport (Function.uncurry K) :=
    kernel_hasCompactSupport _ ψ cutoff_zero hXp hψ0
  have hab : Real.log (1/2) ≤ Real.log 32 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hcd : -(2*R) ≤ 2*R := by linarith
  have hz : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) → K z q = 0 := by
    intro z q h
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact h ⟨hl,hu⟩
  have hq : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) → K z q = 0 := by
    intro z q h
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact h (abs_le.mp hb)
  have hs_moment : ∀ (n : ℕ) (v s : ℝ),
      |s|^n * ‖doubleAngular K v s‖ ≤ W*C n*Λ^n := by
    intro n v s
    have hh := doubleAngular_inner_moment K hab hcd hKs hz hq n
      (fun z q => (hbounds n Λ X lam hΛ hX hlam z q).1) v s
    calc
      _ ≤ (2*π)⁻¹*((2*π)⁻¹*(C n*Λ^n)*(Real.log 32-Real.log (1/2)))*
          (2*R-(-(2*R))) := hh
      _ = W*C n*Λ^n := by dsimp [W]; ring
  have hv_moment : ∀ (n : ℕ) (v s : ℝ),
      |v|^n * ‖doubleAngular K v s‖ ≤ W*C n*Λ^n := by
    intro n v s
    rw [doubleAngular_swap K hKs.continuous hKc v s]
    have hswap : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun q z => K z q)) := by
      change ContDiff ℝ (⊤ : ℕ∞) ((Function.uncurry K) ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      exact hKs.comp (contDiff_snd.prodMk contDiff_fst)
    have hh := doubleAngular_inner_moment (fun q z => K z q) hcd hab hswap
      (fun q z h => hq z q h) (fun q z h => hz z q h) n
      (fun q z => (hbounds n Λ X lam hΛ hX hlam z q).2) s v
    calc
      _ ≤ (2*π)⁻¹*((2*π)⁻¹*(C n*Λ^n)*(2*R-(-(2*R))))*
          (Real.log 32-Real.log (1/2)) := hh
      _ = W*C n*Λ^n := by dsimp [W]; ring
  dsimp only
  intro n v s
  have h0 : ‖doubleAngular K v s‖ ≤ W*C 0 := by
    simpa only [pow_zero, one_mul, mul_one] using hs_moment 0 v s
  have normalized : ∀ a : ℝ, |a|^n*‖doubleAngular K v s‖ ≤ W*C n*Λ^n →
      (|a|/Λ)^n*‖doubleAngular K v s‖ ≤ max (W*C 0) (W*C n) := by
    intro a ha
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hΛp n)]
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hΛp.le n))
  exact ⟨h0.trans (le_max_left _ _), normalized v (hv_moment n v s),
    normalized s (hs_moment n v s)⟩

/-- Unconditional local proof of the top-level audit's unchanged KerInv statement. -/
theorem kerInv : ArcsFold.ArcsMJ.KerInv := FoldKer792806.kerInv_of_uniformMoments uniformMoments

end FoldKer800806
end


-- 原模块 FoldKerGate806
section
namespace FoldKerGate806
/-- The approved assembly implication; the constructed proof actually needs no mixed-bound input. -/
theorem assembly : ArcsFold.ArcsMJ.KerInvAssembly := by
  intro _
  exact FoldKer800806.kerInv
end FoldKerGate806
end


-- 原模块 FoldKerRoot806
section
namespace FoldKerRoot806
theorem kerInv_of (hD : ArcsFold.ArcsMJ.KDeriv)
    (hA : ArcsFold.ArcsMJ.KerInvAssembly) : ArcsFold.ArcsMJ.KerInv := hA hD
end FoldKerRoot806
end


-- 原模块 FoldHelpers811
section
-- unit: ArcIntHelpers795.lean (sha256 54aed0fa0fe33a32...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. Shared helper lemmas (no intermediate of the Plan is proved here): sig, phases, aval,
the tuple sum, AM-GM, interval monotonicity and reflection, if-to-interval integrals, continuity of Bl, dpoly, Qp,
the unimodular phase, and |F| <= CF from the decay bound. Used by BlSup795, MainCore795, ArcIntMain795, TailInterval795.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem norm_sig_le (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1) (n : ℕ) : ‖sig ρ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hρ p)

theorem norm_exp_phase (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_natCast_cpow_tI (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖((n : ℂ)) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem aval_pos (X : Data) (b : Tup X) : 0 < aval b := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h := (b i).2
  simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
  exact h.2.pos

theorem sum_inv_aval (X : Data) :
    (∑ b : Tup X, (1 : ℝ) / (aval b : ℝ)) = ∏ i : Fin X.K, Vb X i := by
  have h1 : ∀ b : Tup X, (1 : ℝ) / (aval b : ℝ) = ∏ i, (1 : ℝ) / ((b i).1 : ℝ) := by
    intro b
    unfold aval
    rw [Nat.cast_prod]
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
  simp_rw [h1]
  unfold Vb
  have h2 : ∀ i : Fin X.K, (∑ p ∈ P X i, (1 : ℝ) / (p : ℝ)) =
      ∑ p : {p // p ∈ P X i}, (1 : ℝ) / ((p : ℕ) : ℝ) :=
    fun i => (Finset.sum_coe_sort (P X i) (fun p : ℕ => (1 : ℝ) / (p : ℝ))).symm
  rw [Finset.prod_congr rfl (fun i _ => h2 i)]
  rw [Fintype.prod_sum (fun i (p : {p // p ∈ P X i}) => (1 : ℝ) / ((p : ℕ) : ℝ))]

theorem amgm (lam x y : ℝ) (hl : 0 < lam) : x * y ≤ (lam * x ^ 2 + lam⁻¹ * y ^ 2) / 2 := by
  have key : lam * x ^ 2 + lam⁻¹ * y ^ 2 - 2 * (x * y) = lam⁻¹ * (lam * x - y) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ lam⁻¹ * (lam * x - y) ^ 2 := by positivity
  linarith

/-- `∫_{-T}^{T} |g(s-t)|^2 dt ≤ ∫_{-T'}^{T'} |g|^2` when `|s| + T ≤ T'`. -/
theorem shift_bound (g : ℝ → ℂ) (hg : Continuous g) (s T T' : ℝ) (hT : 0 ≤ T)
    (hs : |s| + T ≤ T') :
    (∫ t in (-T)..T, ‖g (s - t)‖ ^ 2) ≤ ∫ t in (-T')..T', ‖g t‖ ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => ‖g u‖ ^ 2) s]
  have h1 := neg_abs_le s
  have h2 := le_abs_self s
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Filter.Eventually.of_forall (fun u => by positivity)
  · exact (by fun_prop : Continuous (fun u => ‖g u‖ ^ 2)).intervalIntegrable _ _

theorem mono_bound (f : ℝ → ℂ) (hf : Continuous f) (T T' : ℝ) (hT : 0 ≤ T) (hTT : T ≤ T') :
    (∫ t in (-T)..T, ‖f t‖ ^ 2) ≤ ∫ t in (-T')..T', ‖f t‖ ^ 2 := by
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Filter.Eventually.of_forall (fun u => by positivity)
  · exact (by fun_prop : Continuous (fun u => ‖f u‖ ^ 2)).intervalIntegrable _ _

/-- An `if` on `|t| ≤ T` integrates as the interval integral. -/
theorem integral_ite_abs (φ : ℝ → ℝ) (hφ : Continuous φ) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t : ℝ, if |t| ≤ T then φ t else 0) = ∫ t in (-T)..T, φ t := by
  have hset : {t : ℝ | |t| ≤ T} = Set.Icc (-T) T := by
    ext t; simp [abs_le]
  have heq : (fun t : ℝ => if |t| ≤ T then φ t else 0) = Set.indicator (Set.Icc (-T) T) φ := by
    funext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [heq, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

theorem integrable_ite_abs (φ : ℝ → ℝ) (hφ : Continuous φ) (T : ℝ) :
    Integrable (fun t : ℝ => if |t| ≤ T then φ t else 0) := by
  have heq : (fun t : ℝ => if |t| ≤ T then φ t else 0) = Set.indicator (Set.Icc (-T) T) φ := by
    funext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [heq]
  exact (hφ.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

theorem cont_cpow_nat (n : ℕ) (hn : 0 < n) :
    Continuous (fun t : ℝ => ((n : ℕ) : ℂ) ^ ((t : ℂ) * I)) :=
  (continuous_ofReal.mul continuous_const).const_cpow (Or.inl (by exact_mod_cast hn.ne'))

theorem cont_dpoly (N : ℕ) (a : ℕ → ℂ) : Continuous (ArcsFold.ArcsMV.dpoly N a) := by
  unfold ArcsFold.ArcsMV.dpoly
  apply continuous_finsetSum
  intro n hn
  have h1 := (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (cont_cpow_nat n (by omega))

theorem cont_Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) :
    Continuous (Bl X Y η μ ρ) := by
  unfold Bl
  apply continuous_const.mul
  apply continuous_finsetSum
  intro b _
  exact continuous_const.mul (cont_cpow_nat _ (aval_pos X b))

theorem cont_Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) :
    Continuous (Qp X Y η μ ρ M N q s0 χm χk α β) := by
  have h1 := cont_Bl X Y η μ ρ
  have h2 : Continuous (Mal M q s0 χm α) := by
    unfold Mal
    exact continuous_const.mul (cont_dpoly _ _)
  have h3 : Continuous (Nbe N q χk β) := by
    unfold Nbe
    exact continuous_const.mul (cont_dpoly _ _)
  exact (h1.mul h2).mul h3

theorem norm_phase (Z : ℝ) (hZ : 0 < Z) (s : ℝ) : ‖((Z : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
  simp

theorem cont_phase (Z : ℝ) (hZ : 0 < Z) :
    Continuous (fun s : ℝ => ((Z : ℝ) : ℂ) ^ (-((s : ℂ) * I))) :=
  (continuous_ofReal.mul continuous_const).neg.const_cpow (Or.inl (by exact_mod_cast hZ.ne'))

theorem F_le (F : ℝ → ℝ → ℂ) (CF D : ℝ) (j : ℕ) (hD : 0 < D)
    (hFb : ∀ v s : ℝ, ‖F v s‖ ≤
      CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ))) :
    0 ≤ CF ∧ ∀ v s, ‖F v s‖ ≤ CF := by
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  refine ⟨hCF, fun v s => ?_⟩
  have hv1 : 1 ≤ 1 + |v| / D := by
    have := div_nonneg (abs_nonneg v) hD.le
    linarith
  have hs1 : 1 ≤ 1 + |s| / D := by
    have := div_nonneg (abs_nonneg s) hD.le
    linarith
  have hj : -(j : ℝ) ≤ 0 := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have h1 : (1 + |v| / D) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv1 hj
  have h2 : (1 + |s| / D) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 hj
  have h2' : 0 ≤ (1 + |s| / D) ^ (-(j : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖F v s‖ ≤ CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ)) := hFb v s
    _ ≤ CF * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCF) h2 h2' (by linarith)
    _ = CF := by ring

end ArcIntFold811
end


-- 原模块 FoldMainCore811
section
-- unit: MainCore795.lean (sha256 01b2bd9ac65a33b5...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. Core of `ArcsFold.ArcsMJ.ArcIntMain` (the paper line 1066): the abstract rectangle bound `main_core`.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem main_core (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (Hs : ℝ)
    (ph : ℝ → ℂ) (hph : Continuous ph) (hph1 : ∀ s, ‖ph s‖ = 1)
    (CF R T T' a b : ℝ) (hCF : 0 ≤ CF) (hR : 0 ≤ R) (hT : 0 ≤ T) (hTT : T ≤ T')
    (hRT : R + T ≤ T') (hFb : ∀ v s, ‖F v s‖ ≤ CF)
    (ha : (∫ t in (-T')..T', ‖f t‖ ^ 2) ≤ a) (hb : (∫ t in (-T')..T', ‖g t‖ ^ 2) ≤ b)
    (ha0 : 0 < a) (hb0 : 0 < b) :
    Integrable (fun p : ℝ × ℝ =>
      if |p.1| ≤ R ∧ |p.2| ≤ T then F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 else 0) ∧
    ‖∫ s : ℝ, ∫ t : ℝ,
      if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0‖ ≤
      2 * R * CF * Real.sqrt (a * b) := by
  set Φ : ℝ × ℝ → ℂ := fun p => F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 with hΦdef
  have hΦ : Continuous Φ := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (p.2 / Hs) p.1) :=
      hF.comp ((continuous_snd.div_const Hs).prodMk continuous_fst)
    exact ((h1.mul (hf.comp continuous_snd)).mul
      (hg.comp (continuous_fst.sub continuous_snd))).mul (hph.comp continuous_fst)
  constructor
  · have hGeq : (fun p : ℝ × ℝ =>
        if |p.1| ≤ R ∧ |p.2| ≤ T then F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 else 0) =
        Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-T) T) Φ := by
      funext p
      simp only [Set.indicator, Set.mem_prod, Set.mem_Icc, abs_le, hΦdef]
    rw [hGeq]
    exact (hΦ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · set lam : ℝ := Real.sqrt b / Real.sqrt a with hlam
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
    have hl : 0 < lam := div_pos hsb hsa
    -- inner bound
    have inner : ∀ s : ℝ, ‖∫ t : ℝ,
        (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ ≤
        if |s| ≤ R then CF * Real.sqrt (a * b) else 0 := by
      intro s
      by_cases hsR : |s| ≤ R
      · rw [ite_eq_left hsR]
        have hpt : ∀ t : ℝ, ‖(if |s| ≤ R ∧ |t| ≤ T then
            F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ ≤
            (if |t| ≤ T then CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) else 0) := by
          intro t
          by_cases htT : |t| ≤ T
          · rw [ite_eq_left ⟨hsR, htT⟩, ite_eq_left htT, norm_mul, norm_mul, norm_mul, hph1, mul_one]
            have h1 := hFb (t / Hs) s
            have h2 := amgm lam ‖f t‖ ‖g (s - t)‖ hl
            have h3 : 0 ≤ ‖f t‖ * ‖g (s - t)‖ := by positivity
            calc ‖F (t / Hs) s‖ * ‖f t‖ * ‖g (s - t)‖ = ‖F (t / Hs) s‖ * (‖f t‖ * ‖g (s - t)‖) := by
                  ring
              _ ≤ CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) :=
                  mul_le_mul h1 h2 h3 hCF
          · have hn : ¬ (|s| ≤ R ∧ |t| ≤ T) := fun h => htT h.2
            rw [ite_eq_right hn, ite_eq_right htT, norm_zero]
        have hcont : Continuous (fun t : ℝ =>
            CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2)) := by fun_prop
        calc ‖∫ t : ℝ, (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖
            ≤ ∫ t : ℝ, ‖(if |s| ≤ R ∧ |t| ≤ T then
                F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (if |t| ≤ T then
                CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) else 0) := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall (fun t => norm_nonneg _)
              · exact integrable_ite_abs _ hcont T
              · exact Filter.Eventually.of_forall hpt
          _ = ∫ t in (-T)..T, CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) :=
              integral_ite_abs _ hcont T hT
          _ = CF / 2 * (lam * (∫ t in (-T)..T, ‖f t‖ ^ 2) +
                lam⁻¹ * ∫ t in (-T)..T, ‖g (s - t)‖ ^ 2) := by
              have i1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume (-T) T :=
                (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable _ _
              have i2 : IntervalIntegrable (fun t => ‖g (s - t)‖ ^ 2) MeasureTheory.volume (-T) T :=
                (by fun_prop : Continuous (fun t => ‖g (s - t)‖ ^ 2)).intervalIntegrable _ _
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_add (i1.const_mul lam) (i2.const_mul lam⁻¹),
                ← intervalIntegral.integral_const_mul]
              congr 1
              funext t
              ring
          _ ≤ CF / 2 * (lam * a + lam⁻¹ * b) := by
              have e1 := le_trans (mono_bound f hf T T' hT hTT) ha
              have e2 := le_trans (shift_bound g hg s T T' hT (by linarith)) hb
              have : lam * (∫ t in (-T)..T, ‖f t‖ ^ 2) + lam⁻¹ * ∫ t in (-T)..T, ‖g (s - t)‖ ^ 2 ≤
                  lam * a + lam⁻¹ * b := by
                have hli : 0 < lam⁻¹ := inv_pos.2 hl
                nlinarith
              exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = CF * Real.sqrt (a * b) := by
              rw [hlam, Real.sqrt_mul ha0.le]
              have ea : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha0.le).symm
              have eb : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb0.le).symm
              field_simp
              nth_rewrite 1 [ea]
              nth_rewrite 2 [eb]
              ring
      · rw [ite_eq_right hsR]
        have hz : (fun t : ℝ => (if |s| ≤ R ∧ |t| ≤ T then
            F (t / Hs) s * f t * g (s - t) * ph s else 0)) = fun _ => 0 := by
          funext t
          rw [ite_eq_right (fun h => hsR h.1)]
        rw [hz, integral_zero, norm_zero]
    -- outer bound
    have hc0 : 0 ≤ CF * Real.sqrt (a * b) := by positivity
    calc ‖∫ s : ℝ, ∫ t : ℝ,
          (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖
        ≤ ∫ s : ℝ, ‖∫ t : ℝ,
          (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, (if |s| ≤ R then CF * Real.sqrt (a * b) else 0) := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun s => norm_nonneg _)
          · exact integrable_ite_abs _ continuous_const R
          · exact Filter.Eventually.of_forall inner
      _ = ∫ s in (-R)..R, CF * Real.sqrt (a * b) := integral_ite_abs _ continuous_const R hR
      _ = 2 * R * CF * Real.sqrt (a * b) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          ring

end ArcIntFold811
end


-- 原模块 FoldMain811
section
-- unit: ArcIntMain795.lean (sha256 6969f49b0a274aff...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. `ArcsFold.ArcsMJ.ArcIntMain` (the paper line 1066): the central rectangle, from ArcL2BBody at
Bt = Bd + 2, Bm = Bd, Ad = (A + Bd + 1)/2, through `main_core`.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem arcIntMain : ArcsFold.ArcsMJ.ArcIntMain := by
  intro hL2B K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA hcY hcX
    hv0 j
  have hAd : 0 < (A + Bd + 1) / 2 := by linarith
  obtain ⟨Cf0, hCf⟩ := hL2B K0 hK0 c κ θ Bq (Bd + 2) Bd C ((A + Bd + 1) / 2) cY cX v0 η0 hη0 hsupp
    hc hκ0 hκ1 hθ0 hθ1 hBq (by linarith) hBd hC hAd hcY hcX hv0
  refine ⟨Cf0, fun Cflat hCflat => ?_⟩
  obtain ⟨Kb, xb, hKb⟩ := hCf Cflat hCflat
  refine ⟨2 * max Kb 1, max xb (Real.exp 2), ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2' hF hFb
  have hxe : Real.exp 2 ≤ x := le_of_max_le_right hx
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hx1 : 1 ≤ x := le_trans he2 hxe
  have hL : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := le_trans hx16 hMx
  have hN1 : 1 ≤ N := le_trans hx16 hNx
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hY1 : 1 ≤ k.Y := hB.2.2.2.2.1
  have hZ : 0 < k.Y * (M * N) := by positivity
  have hb1 := hKb x (le_of_max_le_left hx) X hX k M N μ1 q s1 χm1 χk1 ρ1 α1 β1 hB hw hv hq1 hq2
    hs1 hs1' hMx hNx hMN hμ1 hρ1 hα1 hβ1 hβ1'
  have hb2 := hKb x (le_of_max_le_left hx) X hX k M N μ2 q s2 χm2 χk2 ρ2 α2 β2 hB hw hv hq1 hq2
    hs2 hs2' hMx hNx hMN hμ2 hρ2 hα2 hβ2 hβ2'
  have hsq : ∀ (μ : ℝ) (ρ : ℕ → ℂ) (s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
      (t : ℝ), ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 =
      ‖Qp X k.Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2 := by
    intro μ ρ s0 χm χk α β t
    simp only [Qp, norm_mul, mul_pow]
  simp only [hsq] at hb1 hb2
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hKm : 0 < max Kb 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2R : (0 : ℝ) < (s2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : 0 < L ^ Bd := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hCF, hFle⟩ := F_le F CF (L ^ Bd) j hDpos hFb
  set E : ℝ := L ^ (-(2 * ((A + Bd + 1) / 2))) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos hL0 _
  set a : ℝ := max Kb 1 * E / (s1 : ℝ) with hadef
  set b : ℝ := max Kb 1 * E / (s2 : ℝ) with hbdef
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha : (∫ t in (-(M * N * L ^ (Bd + 2)))..(M * N * L ^ (Bd + 2)),
      ‖Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t‖ ^ 2) ≤ a := by
    refine le_trans hb1 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le) hs1R.le
  have hb : (∫ t in (-(M * N * L ^ (Bd + 2)))..(M * N * L ^ (Bd + 2)),
      ‖Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 t‖ ^ 2) ≤ b := by
    refine le_trans hb2 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le) hs2R.le
  have hR0 : 0 ≤ L ^ (Bd + 1) := Real.rpow_nonneg hL0.le _
  have hpow : L ^ (Bd + 2) = L ^ (Bd + 1) * L := by
    rw [show Bd + 2 = (Bd + 1) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  have hT0 : 0 ≤ M * N * L ^ (Bd + 1) := by positivity
  have hTT : M * N * L ^ (Bd + 1) ≤ M * N * L ^ (Bd + 2) := by
    rw [hpow]
    have h1 : L ^ (Bd + 1) ≤ L ^ (Bd + 1) * L := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hRT : L ^ (Bd + 1) + M * N * L ^ (Bd + 1) ≤ M * N * L ^ (Bd + 2) := by
    rw [hpow]
    have e : M * N * (L ^ (Bd + 1) * L) - (L ^ (Bd + 1) + M * N * L ^ (Bd + 1)) =
        L ^ (Bd + 1) * ((M * N - 1) * (L - 1) + (L - 2)) := by ring
    have h1 : 0 ≤ (M * N - 1) * (L - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ L ^ (Bd + 1) * ((M * N - 1) * (L - 1) + (L - 2)) :=
      mul_nonneg hR0 (by linarith)
    linarith
  have core := main_core (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
    (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
    (cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) F hF (M * N)
    (fun s : ℝ => ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)))
    (cont_phase _ hZ) (norm_phase _ hZ) CF (L ^ (Bd + 1)) (M * N * L ^ (Bd + 1))
    (M * N * L ^ (Bd + 2)) a b hCF hR0 hT0 hTT hRT hFle ha hb ha0 hb0
  have hE : L ^ (Bd + 1) * E = L ^ (-A) := by
    rw [hEdef, ← Real.rpow_add hL0]
    congr 1
    ring
  have hsab : Real.sqrt (a * b) = max Kb 1 * E / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by
    have : a * b = (max Kb 1 * E) ^ 2 / ((s1 : ℝ) * (s2 : ℝ)) := by
      rw [hadef, hbdef]
      field_simp
    rw [this, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  intro H Rcut
  refine ⟨core.1, le_trans core.2 (le_of_eq ?_)⟩
  rw [hsab, ← hE]
  ring

end ArcIntFold811
end


-- 原模块 FoldPieces810
section
open Complex Real Finset MeasureTheory

namespace FoldProof810

lemma band_mem_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : ArcsFold.Dirty.Data} {hX : X.K = K0} {k : ArcsFold.Dirty.Kern}
    (hB : ArcsFold.Engine.BHyp K0 hK0 c κ Cflat cY L X hX k)
    {i : Fin X.K} {p : ℕ} (hp : p ∈ ArcsFold.Dirty.P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := (Finset.mem_filter.mp hp).1
  rw [hB.1 i] at hp'
  rcases Finset.mem_filter.mp hp' with ⟨hr, hpr, hlo⟩
  exact ⟨hpr, hlo, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩

lemma dyadic_pos (w : ℝ) (n : ℕ) : 0 < (2 : ℝ) ^ n * Real.exp w := by positivity

lemma log_dyadic (w : ℝ) (n : ℕ) :
    Real.log ((2 : ℝ) ^ n * Real.exp w) = (n : ℝ) * Real.log 2 + w := by
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]

lemma dyadic_partition {w c : ℝ} (hw : 1 ≤ w) (hc : 2 ≤ c)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) :
    let pv : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp w
    let ps : ℕ → Finset ℕ := fun n => A.filter (fun (p : ℕ) => pv n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * pv n)
    ∃ J : Finset ℕ,
      (J.card : ℝ) ≤ 2 * c * w ∧ A = J.biUnion ps ∧
      (∀ n ∈ J, ∀ m ∈ J, n ≠ m → Disjoint (ps n) (ps m)) ∧
      ∀ n ∈ J, Real.log (pv n) ≤ c * w := by
  classical
  dsimp only
  let d := (c - 1) * w / Real.log 2
  let J := Finset.range (⌊d⌋₊ + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    exact this
  have hcw : 0 ≤ (c - 1) * w := mul_nonneg (by linarith) (by linarith)
  have hd : 0 ≤ d := div_nonneg hcw hl2.le
  have hdle : d ≤ 2 * (c - 1) * w := by
    apply (div_le_iff₀ hl2).mpr
    nlinarith [mul_nonneg hcw (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
  have hJ : ∀ n ∈ J, (n : ℝ) ≤ d := by
    intro n hn
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).trans (Nat.floor_le hd)
  have hlog : ∀ n ∈ J, Real.log ((2 : ℝ) ^ n * Real.exp w) ≤ c * w := by
    intro n hn
    rw [log_dyadic]
    have := (le_div_iff₀ hl2).mp (hJ n hn)
    linarith
  have hdis : ∀ n m : ℕ, n ≠ m →
      Disjoint (A.filter (fun (p : ℕ) => (2 : ℝ) ^ n * Real.exp w ≤ (p : ℝ) ∧
        (p : ℝ) < 2 * ((2 : ℝ) ^ n * Real.exp w)))
        (A.filter (fun (p : ℕ) => (2 : ℝ) ^ m * Real.exp w ≤ (p : ℝ) ∧
        (p : ℝ) < 2 * ((2 : ℝ) ^ m * Real.exp w))) := by
    intro n m hne
    apply Finset.disjoint_left.mpr
    intro p hpn hpm
    have hn := (Finset.mem_filter.mp hpn).2
    have hm := (Finset.mem_filter.mp hpm).2
    have key : ∀ a b : ℕ, a < b → 2 * ((2 : ℝ) ^ a * Real.exp w) ≤ (2 : ℝ) ^ b * Real.exp w := by
      intro a b hab
      have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.succ_le_of_lt hab)
      have := mul_le_mul_of_nonneg_right hh (Real.exp_pos w).le
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
    rcases lt_or_gt_of_ne hne with hnm | hmn
    · exact (not_lt_of_ge (key n m hnm |>.trans hm.1)) hn.2
    · exact (not_lt_of_ge (key m n hmn |>.trans hn.1)) hm.2
  refine ⟨J, ?_, ?_, fun n _ m _ hne => hdis n m hne, hlog⟩
  · simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have := Nat.floor_le hd
    nlinarith
  · apply Finset.ext
    intro p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp
      have hp0 : 0 < (p : ℝ) := (Real.exp_pos w).trans (hA p hp).1
      have hpl : w < Real.log (p : ℝ) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos w) (hA p hp).1
      have hpu : Real.log (p : ℝ) ≤ c * w := by
        simpa only [Real.log_exp] using Real.log_le_log hp0 (hA p hp).2
      let r := (Real.log (p : ℝ) - w) / Real.log 2
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hrd : r ≤ d := (div_le_div_iff_of_pos_right hl2).mpr (by nlinarith)
      refine ⟨⌊r⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hrd)), hp, ?_, ?_⟩
      · apply (Real.log_le_log_iff (dyadic_pos w _) hp0).mp
        rw [log_dyadic]
        have := (le_div_iff₀ hl2).mp (Nat.floor_le hr)
        linarith
      · apply (Real.log_lt_log_iff hp0 (by positivity)).mp
        rw [Real.log_mul (by norm_num) (ne_of_gt (dyadic_pos w _)), log_dyadic]
        have := (div_lt_iff₀ hl2).mp (Nat.lt_floor_add_one r)
        nlinarith
    · rintro ⟨n, _, hp, _⟩
      exact hp

lemma cut_weight_norm {ρ : ℕ → ℂ} (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    {P : ℝ} (hP : 0 < P) (p : ℕ) :
    ‖(if P ≤ (p : ℝ) then ρ p * (P : ℂ) / (p : ℂ) else 0)‖ ≤ 1 := by
  split_ifs with hp
  · have hp0 : 0 < (p : ℝ) := hP.trans_le hp
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP,
      Complex.norm_natCast]
    exact (div_le_one hp0).mpr ((mul_le_mul_of_nonneg_right (hρ p) hP.le).trans (by simpa using hp))
  · simp

lemma piece_polynomial {A : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (ρ : ℕ → ℂ) (hA : ∀ p ∈ A, P ≤ (p : ℝ)) (τ : ℝ) :
    ArcsFold.ArcsMV.Ps P A (fun (p : ℕ) => if P ≤ (p : ℝ) then ρ p * (P : ℂ) / (p : ℂ) else 0) τ =
      ∑ p ∈ A, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ) := by
  classical
  rw [ArcsFold.ArcsMV.Ps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [ite_eq_left (hA p hp)]
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp

theorem pieces : ArcsFold.ArcsMJ.Pieces := by
  classical
  intro K0 hK0 c κ Cflat cY L θ X hX k hc hCf hL hB hθ ρ hρ i
  dsimp only
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlogL : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL
  have hw : 1 ≤ X.w i := by
    have := hB.2.2.1 i
    nlinarith
  obtain ⟨J, hcard, hcover, hdis, hlog⟩ := dyadic_partition hw hc (ArcsFold.Dirty.P X i)
    (fun p hp => (band_mem_bounds hB hp).2)
  refine ⟨J, hcard.trans (by nlinarith [hθ i]), hcover, hdis, ?_, ?_⟩
  · intro n hn
    have hpv := dyadic_pos (X.w i) n
    refine ⟨hpv, ?_, hlog n hn, (hlog n hn).trans (hθ i), ?_, ?_, ?_⟩
    · have hbase : L ^ Cflat ≤ Real.exp (X.w i) := by
        rw [Real.rpow_def_of_pos hL0]
        exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hB.2.2.1 i)
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (X.w i)).le
      nlinarith [Real.exp_pos (X.w i)]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpa, hpn⟩
      exact ⟨(band_mem_bounds hB hpa).1, hpn⟩
    · exact cut_weight_norm hρ hpv
    · intro p hp
      exact ite_eq_left (Finset.mem_filter.mp hp).2.1
  · intro τ
    calc
      _ = ∑ n ∈ J, ∑ p ∈ (ArcsFold.Dirty.P X i).filter
            (fun (p : ℕ) => (2 : ℝ) ^ n * Real.exp (X.w i) ≤ (p : ℝ) ∧
              (p : ℝ) < 2 * ((2 : ℝ) ^ n * Real.exp (X.w i))),
            ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ) := by
          conv_lhs => rw [hcover]
          exact Finset.sum_biUnion (fun n hn m hm hne => hdis n hn m hm hne)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (piece_polynomial (dyadic_pos (X.w i) n) ρ
            (fun p hp => (Finset.mem_filter.mp hp).2.1) τ).symm


end FoldProof810
end


-- 原模块 FoldRootOf810
section
namespace FoldRoot810

theorem arcl2b_of (h1 : ArcsFold.ArcsMJ.GHat) (h2 : ArcsFold.ArcsMJ.BlFactor)
    (h3 : ArcsFold.ArcsMJ.Pieces) (h4 : ArcsFold.ArcsMJ.ArcL2BAssembly) : ArcsFold.ArcsMJ.ArcL2B :=
  h4 h1 h2 h3


end FoldRoot810
end


-- 原模块 TailShell802
section
/-!
unit. The weighted shell lemmas for the tail of (eq:arcint), the paper line 1066 (n41's W1, W2;
n53's L12-L17 by unit shells instead of dyadic ones). Pure analysis: no stage definitions.
`w1`: if `f ≥ 0` is continuous and every interval of length `a` carries mass at most `c`, then
`∫⁻ f(t) (1 + |t|/a)^(-r) ≤ 2 c S(r)`, `S(r) = ∑ (n+1)^(-r)`, for `r > 1`.
`w2`: the same in `t` uniformly in `s`, times `(1 + |s|/D)^(-r)`, on `ℝ × ℝ`, with integrability.
-/

namespace ArcIntTail802

open MeasureTheory

/-- The constant of the unit shells. -/
noncomputable def shellS (r : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-r)

theorem summable_shell (r : ℝ) (hr : 1 < r) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-r)) := by
  have h := (Real.summable_nat_rpow_inv (p := r)).2 hr
  have h2 := (summable_nat_add_iff 1).2 h
  refine h2.congr (fun n => ?_)
  push_cast
  rw [Real.rpow_neg (by positivity)]

theorem shellS_nonneg (r : ℝ) : 0 ≤ shellS r :=
  tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)

/-- The unit shells `n a ≤ |t| < (n+1) a`. -/
def shell (a : ℝ) (n : ℕ) : Set ℝ := {t : ℝ | (n : ℝ) * a ≤ |t| ∧ |t| < ((n : ℝ) + 1) * a}

theorem shell_meas (a : ℝ) (n : ℕ) : MeasurableSet (shell a n) := by
  have h1 : MeasurableSet {t : ℝ | (n : ℝ) * a ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h2 : MeasurableSet {t : ℝ | |t| < ((n : ℝ) + 1) * a} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  exact h1.inter h2

theorem shell_disj (a : ℝ) (ha : 0 < a) : Pairwise (Function.onFun Disjoint (shell a)) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro t ht1 ht2
  obtain ⟨h1, h2⟩ := ht1
  obtain ⟨h3, h4⟩ := ht2
  apply hnm
  have e1 : (n : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4) ha.le
  have e2 : (m : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2) ha.le
  have f1 : n < m + 1 := by exact_mod_cast e1
  have f2 : m < n + 1 := by exact_mod_cast e2
  omega

theorem shell_cover (a : ℝ) (ha : 0 < a) : (⋃ n : ℕ, shell a n) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨⌊|t| / a⌋₊, ?_⟩
  show (⌊|t| / a⌋₊ : ℝ) * a ≤ |t| ∧ |t| < ((⌊|t| / a⌋₊ : ℝ) + 1) * a
  constructor
  · have h := Nat.floor_le (div_nonneg (abs_nonneg t) ha.le)
    calc (⌊|t| / a⌋₊ : ℝ) * a ≤ |t| / a * a := mul_le_mul_of_nonneg_right h ha.le
      _ = |t| := div_mul_cancel₀ _ ha.ne'
  · have h := Nat.lt_floor_add_one (|t| / a)
    calc |t| = |t| / a * a := (div_mul_cancel₀ _ ha.ne').symm
      _ < ((⌊|t| / a⌋₊ : ℝ) + 1) * a := mul_lt_mul_of_pos_right h ha

theorem shell_sub (a : ℝ) (n : ℕ) :
    shell a n ⊆ Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a) ∪
      Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a) := by
  intro t ht
  obtain ⟨h1, h2⟩ := ht
  have e : ((n : ℝ) + 1) * a = (n : ℝ) * a + a := by ring
  rw [e] at h2
  rcases le_or_gt 0 t with h | h
  · left
    rw [abs_of_nonneg h] at h1 h2
    exact ⟨h1, h2.le⟩
  · right
    rw [abs_of_neg h] at h1 h2
    constructor <;> linarith

/-- W1, unit shells, in `ℝ≥0∞`. -/
theorem w1 (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) (a c r : ℝ) (ha : 0 < a)
    (hr : 1 < r) (hI : ∀ u : ℝ, (∫ t in u..(u + a), f t) ≤ c) :
    (∫⁻ t, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r))) ≤ ENNReal.ofReal (2 * c * shellS r) := by
  have hc : 0 ≤ c :=
    le_trans (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf0 t)) (hI 0)
  have hS := shellS_nonneg r
  have hIcc : ∀ u : ℝ, (∫⁻ t in Set.Icc u (u + a), ENNReal.ofReal (f t)) ≤ ENNReal.ofReal c := by
    intro u
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc (ae_of_all _ (fun t => hf0 t))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hI u
  have hshell : ∀ n : ℕ, (∫⁻ t in shell a n, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (2 * c) := by
    intro n
    calc (∫⁻ t in shell a n, ENNReal.ofReal (f t))
        ≤ ∫⁻ t in Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a) ∪
            Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a), ENNReal.ofReal (f t) :=
          lintegral_mono_set (shell_sub a n)
      _ ≤ (∫⁻ t in Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a), ENNReal.ofReal (f t)) +
            ∫⁻ t in Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a), ENNReal.ofReal (f t) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c := add_le_add (hIcc _) (hIcc _)
      _ = ENNReal.ofReal (2 * c) := by
          rw [← ENNReal.ofReal_add hc hc]
          ring_nf
  have hw : ∀ n : ℕ, ∀ t ∈ shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (f t) := by
    intro n t ht
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (n : ℝ) + 1 ≤ 1 + |t| / a := by
      have : (n : ℝ) ≤ |t| / a := (le_div_iff₀ ha).2 ht.1
      linarith
    have h2 : (1 + |t| / a) ^ (-r) ≤ ((n : ℝ) + 1) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    calc f t * (1 + |t| / a) ^ (-r) ≤ f t * ((n : ℝ) + 1) ^ (-r) :=
          mul_le_mul_of_nonneg_left h2 (hf0 t)
      _ = ((n : ℝ) + 1) ^ (-r) * f t := mul_comm _ _
  calc (∫⁻ t, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)))
      = ∫⁻ t in ⋃ n : ℕ, shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) := by
        rw [shell_cover a ha, Measure.restrict_univ]
    _ = ∑' n : ℕ, ∫⁻ t in shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) :=
        lintegral_iUnion (shell_meas a) (shell_disj a ha) _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (2 * c) := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc (∫⁻ t in shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)))
            ≤ ∫⁻ t in shell a n, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (f t) :=
              setLIntegral_mono' (shell_meas a n) (hw n)
          _ = ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ∫⁻ t in shell a n, ENNReal.ofReal (f t) :=
              lintegral_const_mul _ hf.measurable.ennreal_ofReal
          _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (2 * c) := by
              gcongr
              exact hshell n
    _ = (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r))) * ENNReal.ofReal (2 * c) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (shellS r) * ENNReal.ofReal (2 * c) := by
        rw [shellS, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_shell r hr)]
    _ = ENNReal.ofReal (2 * c * shellS r) := by
        rw [← ENNReal.ofReal_mul hS]
        ring_nf

/-- The weight `(1 + |u|/e)^(-r)` lies in `[0, 1]` and is continuous. -/
theorem wt_le_one (u e r : ℝ) (he : 0 < e) (hr : 0 ≤ r) :
    0 ≤ (1 + |u| / e) ^ (-r) ∧ (1 + |u| / e) ^ (-r) ≤ 1 := by
  have h1 : 1 ≤ 1 + |u| / e := by
    have := div_nonneg (abs_nonneg u) he.le
    linarith
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)⟩

theorem cont_wt (e r : ℝ) (he : 0 < e) : Continuous (fun u : ℝ => (1 + |u| / e) ^ (-r)) := by
  apply Continuous.rpow_const
  · exact continuous_const.add (continuous_abs.div_const e)
  · intro u
    left
    have := div_nonneg (abs_nonneg u) he.le
    linarith

/-- W2 on `ℝ × ℝ`: integrability and the bound, uniformly in the shift. -/
theorem w2 (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (hf0 : ∀ s t, 0 ≤ f s t)
    (a D c r : ℝ) (ha : 0 < a) (hD : 0 < D) (hr : 1 < r)
    (hI : ∀ s u : ℝ, (∫ t in u..(u + a), f s t) ≤ c) :
    Integrable (fun p : ℝ × ℝ => f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) ∧
    (∫ p : ℝ × ℝ, f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) ≤
      2 * c * shellS r * (2 * D * shellS r) := by
  have hc : 0 ≤ c :=
    le_trans (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf0 0 t)) (hI 0 0)
  have hS := shellS_nonneg r
  have hfs : ∀ s, Continuous (f s) := fun s => hf.comp (continuous_const.prodMk continuous_id)
  have hGc : Continuous (fun p : ℝ × ℝ =>
      f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
    (hf.mul ((cont_wt a r ha).comp continuous_snd)).mul ((cont_wt D r hD).comp continuous_fst)
  have hG0 : ∀ p : ℝ × ℝ, 0 ≤ f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r) := by
    intro p
    have := hf0 p.1 p.2
    positivity
  have hlin : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r))) ≤
      ENNReal.ofReal (2 * c * shellS r * (2 * D * shellS r)) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hGc.measurable.ennreal_ofReal.aemeasurable]
    have hsw : ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) ≤ ENNReal.ofReal (2 * D * shellS r) := by
      have h := w1 (fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one) D D r hD hr
        (fun u => by rw [intervalIntegral.integral_const]; simp)
      simpa using h
    calc (∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
          (f (s, t).1 (s, t).2 * (1 + |(s, t).2| / a) ^ (-r) * (1 + |(s, t).1| / D) ^ (-r)))
        = ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (f s t * (1 + |t| / a) ^ (-r)) := by
          congr 1
          funext s
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          funext t
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only
          ring
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) * ENNReal.ofReal (2 * c * shellS r) := by
          apply lintegral_mono
          intro s
          dsimp only
          gcongr
          exact w1 (f s) (hfs s) (fun t => hf0 s t) a c r ha hr (hI s)
      _ = (∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r))) * ENNReal.ofReal (2 * c * shellS r) :=
          lintegral_mul_const _ (cont_wt D r hD).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 * D * shellS r) * ENNReal.ofReal (2 * c * shellS r) := by
          gcongr
      _ = ENNReal.ofReal (2 * c * shellS r * (2 * D * shellS r)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  constructor
  · exact ⟨hGc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hGc.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

end ArcIntTail802
end


-- 原模块 TailCore802
section
/-!
unit. The abstract tail of (eq:arcint), the paper line 1066 (n41 section 6; n53 L18-L23).
For continuous `Q1, Q2`, a jointly continuous `F` at the decay bound of order `j = 2r`, a unimodular phase,
and an interval bound of length `P D` for `t ↦ |Q1 t| |Q2 (s - t)|`, uniform in `s`:
the full integrand and its tail (strict OR, `Rc = D L`) are integrable on `ℝ × ℝ`, and the tail is at most
`CF L^(-r) (2 B S(r)) (2 D S(r))`. Half of the decay pays for convergence, half for the saving `L^(-r)`.
-/

namespace ArcIntTail802

open MeasureTheory

theorem iter_eq_prod' (f : ℝ → ℝ → ℂ) (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s : ℝ, ∫ t : ℝ, f s t) = ∫ p : ℝ × ℝ, f p.1 p.2 :=
  (integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hf).symm

theorem tail_core (Q1 Q2 : ℝ → ℂ) (hQ1 : Continuous Q1) (hQ2 : Continuous Q2)
    (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (P : ℝ) (hP : 0 < P)
    (ph : ℝ → ℂ) (hph : Continuous ph) (hph1 : ∀ s, ‖ph s‖ = 1)
    (CF D L Rc r B : ℝ) (j : ℕ) (hD : 0 < D) (hL : 0 < L) (hRc : Rc = D * L) (hr : 1 < r)
    (hj : (j : ℝ) = 2 * r)
    (hFb : ∀ v s : ℝ, ‖F v s‖ ≤
      CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ)))
    (hI : ∀ s u : ℝ, (∫ t in u..(u + P * D), ‖Q1 t‖ * ‖Q2 (s - t)‖) ≤ B) :
    Integrable (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) ∧
    Integrable (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) ∧
    ‖∫ s : ℝ, ∫ t : ℝ,
      if Rc < |s| ∨ P * Rc < |t| then F (t / P) s * Q1 t * Q2 (s - t) * ph s else 0‖ ≤
      CF * L ^ (-r) * (2 * B * shellS r * (2 * D * shellS r)) := by
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have ha : 0 < P * D := mul_pos hP hD
  have hr0 : 0 ≤ r := by linarith
  have hS := shellS_nonneg r
  have hLr : 0 ≤ L ^ (-r) := Real.rpow_nonneg hL.le _
  have hfc : Continuous (Function.uncurry (fun s t : ℝ => ‖Q1 t‖ * ‖Q2 (s - t)‖)) :=
    (hQ1.comp continuous_snd).norm.mul ((hQ2.comp (continuous_fst.sub continuous_snd)).norm)
  obtain ⟨hGi, hGb⟩ := w2 (fun s t : ℝ => ‖Q1 t‖ * ‖Q2 (s - t)‖) hfc
    (fun s t => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (P * D) D B r ha hD hr hI
  have hW : ∀ u e : ℝ, 0 < e →
      (1 + |u| / e) ^ (-(j : ℝ)) = (1 + |u| / e) ^ (-r) * (1 + |u| / e) ^ (-r) := by
    intro u e he
    rw [← Real.rpow_add (by positivity), hj]
    congr 1
    ring
  have key : ∀ s t : ℝ, ‖F (t / P) s * Q1 t * Q2 (s - t) * ph s‖ ≤
      CF * (‖Q1 t‖ * ‖Q2 (s - t)‖) *
        ((1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r)) *
        ((1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r)) := by
    intro s t
    have h := hFb (t / P) s
    have e1 : |t / P| / D = |t| / (P * D) := by rw [abs_div, abs_of_pos hP, div_div]
    rw [e1, hW _ _ ha, hW _ _ hD] at h
    rw [norm_mul, norm_mul, norm_mul, hph1, mul_one]
    have h0 : 0 ≤ ‖Q1 t‖ * ‖Q2 (s - t)‖ := by positivity
    calc ‖F (t / P) s‖ * ‖Q1 t‖ * ‖Q2 (s - t)‖ = ‖F (t / P) s‖ * (‖Q1 t‖ * ‖Q2 (s - t)‖) := by ring
      _ ≤ CF * ((1 + |t| / (P * D)) ^ (-r) * (1 + |t| / (P * D)) ^ (-r)) *
            ((1 + |s| / D) ^ (-r) * (1 + |s| / D) ^ (-r)) * (‖Q1 t‖ * ‖Q2 (s - t)‖) :=
          mul_le_mul_of_nonneg_right h h0
      _ = _ := by ring
  have huv : ∀ s t : ℝ, 0 ≤ (1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r) ∧
      (1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r) ≤ 1 := by
    intro s t
    obtain ⟨u0, u1⟩ := wt_le_one t (P * D) r ha hr0
    obtain ⟨v0, v1⟩ := wt_le_one s D r hD hr0
    exact ⟨mul_nonneg u0 v0, by nlinarith⟩
  have hdomG : ∀ p : ℝ × ℝ, ‖F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1‖ ≤
      CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) := by
    intro p
    obtain ⟨h0, h1⟩ := huv p.1 p.2
    have hk := key p.1 p.2
    have hf0 : 0 ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) := by positivity
    calc _ ≤ _ := hk
      _ ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) *
            ((1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hf0 h0)
      _ = _ := by ring
  have hHc : Continuous (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (p.2 / P) p.1) :=
      hF.comp ((continuous_snd.div_const P).prodMk continuous_fst)
    exact ((h1.mul (hQ1.comp continuous_snd)).mul
      (hQ2.comp (continuous_fst.sub continuous_snd))).mul (hph.comp continuous_fst)
  have hHi : Integrable (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) :=
    Integrable.mono' (hGi.const_mul CF) hHc.aestronglyMeasurable (ae_of_all _ hdomG)
  have hTm : MeasurableSet {p : ℝ × ℝ | Rc < |p.1| ∨ P * Rc < |p.2|} :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hind : (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) = Set.indicator {p : ℝ × ℝ | Rc < |p.1| ∨ P * Rc < |p.2|}
        (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) := by
    funext p
    simp only [Set.indicator, Set.mem_setOf_eq]
  have hTi : Integrable (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) := by
    rw [hind]
    exact hHi.indicator hTm
  have tailpt : ∀ p : ℝ × ℝ, ‖(if Rc < |p.1| ∨ P * Rc < |p.2| then
      F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖ ≤
      CF * L ^ (-r) *
        (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) := by
    intro p
    obtain ⟨u0, u1⟩ := wt_le_one p.2 (P * D) r ha hr0
    obtain ⟨v0, v1⟩ := wt_le_one p.1 D r hD hr0
    by_cases hp : Rc < |p.1| ∨ P * Rc < |p.2|
    · rw [ite_eq_left hp]
      have hUV : (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r) ≤ L ^ (-r) := by
        rcases hp with h | h
        · have hL' : L ≤ 1 + |p.1| / D := by
            rw [hRc] at h
            have h2 : L < |p.1| / D := by
              rw [lt_div_iff₀ hD]
              linarith [mul_comm D L]
            linarith
          have hv : (1 + |p.1| / D) ^ (-r) ≤ L ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos hL hL' (by linarith)
          calc _ ≤ 1 * L ^ (-r) := mul_le_mul u1 hv v0 zero_le_one
            _ = L ^ (-r) := one_mul _
        · have hL' : L ≤ 1 + |p.2| / (P * D) := by
            rw [hRc] at h
            have h2 : L < |p.2| / (P * D) := by
              rw [lt_div_iff₀ ha]
              have e : L * (P * D) = P * (D * L) := by ring
              linarith
            linarith
          have hu : (1 + |p.2| / (P * D)) ^ (-r) ≤ L ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos hL hL' (by linarith)
          calc _ ≤ L ^ (-r) * 1 := mul_le_mul hu v1 v0 hLr
            _ = L ^ (-r) := mul_one _
      have hk := key p.1 p.2
      have hf0 : 0 ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) := by positivity
      have h0 := mul_nonneg u0 v0
      calc _ ≤ _ := hk
        _ ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) * L ^ (-r) *
              ((1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUV hf0) h0
        _ = _ := by ring
    · rw [ite_eq_right hp, norm_zero]
      have : 0 ≤ ‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ := by positivity
      positivity
  refine ⟨hHi, hTi, ?_⟩
  rw [iter_eq_prod' (fun s t : ℝ =>
    if Rc < |s| ∨ P * Rc < |t| then F (t / P) s * Q1 t * Q2 (s - t) * ph s else 0) hTi]
  calc ‖∫ p : ℝ × ℝ, (if Rc < |p.1| ∨ P * Rc < |p.2| then
        F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖
      ≤ ∫ p : ℝ × ℝ, ‖(if Rc < |p.1| ∨ P * Rc < |p.2| then
        F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, CF * L ^ (-r) *
          (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
        integral_mono hTi.norm (hGi.const_mul (CF * L ^ (-r))) tailpt
    _ = CF * L ^ (-r) * ∫ p : ℝ × ℝ,
          (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
        integral_const_mul _ _
    _ ≤ CF * L ^ (-r) * (2 * B * shellS r * (2 * D * shellS r)) :=
        mul_le_mul_of_nonneg_left hGb (mul_nonneg hCF hLr)

end ArcIntTail802
end


-- 原模块 FoldTailInterval811
section
-- unit: TailInterval795.lean (sha256 001b196d4979b65a...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. First pieces of `ArcsFold.ArcsMJ.ArcIntTail` (the paper line 1066), n41 section 6. `BlSup` enters as a
hypothesis, as in ArcIntTail itself: (T1) `adm_support_bound`; (T2) `qp_sq_le`, `qp_int_le`; (T3) `interval_bound`.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory


theorem norm_moebius_le (r : ℕ) : ‖((ArithmeticFunction.moebius r : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem adm_support_bound (x κ M : ℝ) (α : ℤ → ℂ) (hM : 0 ≤ M) (h : Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧ (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  obtain ⟨v, M1, M2, g0, _hv, hM1, _hM12, hM2, hg0, hα⟩ := h
  constructor
  · intro m hm
    rw [hα m] at hm
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hc.1, le_trans hc.2 hM2⟩
    · rw [ite_eq_right hc] at hm
      exact absurd rfl hm
  · intro m
    rw [hα m]
    split_ifs with hc hc2
    · have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt hM (lt_of_le_of_lt hM1 hc.1)
      rw [norm_mul, norm_mul, norm_mul, norm_one, mul_one]
      have e1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [← Complex.ofReal_intCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
        simp
      rw [e1, one_mul]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hg0 _) (norm_moebius_le _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [norm_mul, norm_mul, norm_mul, norm_zero, mul_zero]
      exact zero_le_one
    · rw [norm_zero]
      exact zero_le_one

theorem qp_sq_le (hBl : ArcsFold.ArcsMJ.BlSup) (X : Data) (Y : ℝ) (hY : 0 < Y) (η0 : ℝ → ℝ) (hη : Continuous η0)
    (hsupp : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) (μ : ℝ) (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1)
    (M N : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2 ≤
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
        ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 := by
  have hB := hBl η0 hη hsupp X Y μ ρ hY hρ t
  have e : Qp X Y η0 μ ρ M N q s0 χm χk α β t =
      Bl X Y η0 μ ρ t * (Mal M q s0 χm α t * Nbe N q χk β t) := by
    unfold Qp
    ring
  rw [e, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr

theorem qp_int_le (hBl : ArcsFold.ArcsMJ.BlSup) (X : Data) (Y : ℝ) (hY : 0 < Y) (η0 : ℝ → ℝ) (hη : Continuous η0)
    (hsupp : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) (μ : ℝ) (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1)
    (M N : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (T0 T Bmv : ℝ)
    (hT : 0 ≤ T)
    (hMv : (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤ Bmv) :
    (∫ t in T0..(T0 + T), ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) ≤
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * Bmv := by
  have hc1 : Continuous (fun t => ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) :=
    (cont_Qp X Y η0 μ ρ M N q s0 χm χk α β).norm.pow 2
  have hMal : Continuous (Mal M q s0 χm α) := by
    unfold Mal
    exact continuous_const.mul (cont_dpoly _ _)
  have hNbe : Continuous (Nbe N q χk β) := by
    unfold Nbe
    exact continuous_const.mul (cont_dpoly _ _)
  have hc2 : Continuous (fun t => (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
      ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) :=
    continuous_const.mul ((hMal.mul hNbe).norm.pow 2)
  calc (∫ t in T0..(T0 + T), ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2)
      ≤ ∫ t in T0..(T0 + T), (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)
          (fun t _ => qp_sq_le hBl X Y hY η0 hη hsupp μ ρ hρ M N q s0 χm χk α β t)
    _ = (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          ∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * Bmv :=
        mul_le_mul_of_nonneg_left hMv (by positivity)

/-- The interval bound (I) of n41 section 6, uniform in the shift `s`. -/
theorem interval_bound (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (c H s1 s2 : ℝ)
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hfI : ∀ T0 T : ℝ, 0 ≤ T → (∫ t in T0..(T0 + T), ‖f t‖ ^ 2) ≤ c / s1 * (1 + T / H))
    (hgI : ∀ T0 T : ℝ, 0 ≤ T → (∫ t in T0..(T0 + T), ‖g t‖ ^ 2) ≤ c / s2 * (1 + T / H))
    (s a l : ℝ) (hl : 0 ≤ l) :
    (∫ t in a..(a + l), ‖f t‖ * ‖g (s - t)‖) ≤ c / Real.sqrt (s1 * s2) * (1 + l / H) := by
  set lam : ℝ := Real.sqrt s1 / Real.sqrt s2 with hlam
  have hq1 : 0 < Real.sqrt s1 := Real.sqrt_pos.2 hs1
  have hq2 : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hl0 : 0 < lam := div_pos hq1 hq2
  have i1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume a (a + l) :=
    (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g (s - t)‖ ^ 2) MeasureTheory.volume a (a + l) :=
    (by fun_prop : Continuous (fun t => ‖g (s - t)‖ ^ 2)).intervalIntegrable _ _
  have hshift : (∫ t in a..(a + l), ‖g (s - t)‖ ^ 2) =
      ∫ t in (s - a - l)..((s - a - l) + l), ‖g t‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => ‖g u‖ ^ 2) s]
    congr 1 <;> ring
  have hH1 : 0 ≤ 1 + l / H := by
    have := div_nonneg hl hH.le
    linarith
  calc (∫ t in a..(a + l), ‖f t‖ * ‖g (s - t)‖)
      ≤ ∫ t in a..(a + l), (lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2 := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact (by fun_prop : Continuous (fun t => ‖f t‖ * ‖g (s - t)‖)).intervalIntegrable _ _
        · exact (by fun_prop : Continuous (fun t =>
            (lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2)).intervalIntegrable _ _
        · intro t _
          exact amgm lam ‖f t‖ ‖g (s - t)‖ hl0
    _ = (lam * (∫ t in a..(a + l), ‖f t‖ ^ 2) +
          lam⁻¹ * ∫ t in a..(a + l), ‖g (s - t)‖ ^ 2) / 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (i1.const_mul lam) (i2.const_mul lam⁻¹),
          intervalIntegral.integral_div]
    _ ≤ (lam * (c / s1 * (1 + l / H)) + lam⁻¹ * (c / s2 * (1 + l / H))) / 2 := by
        rw [hshift]
        have e1 := hfI a l hl
        have e2 := hgI (s - a - l) l hl
        have hli : 0 < lam⁻¹ := inv_pos.2 hl0
        have : lam * (∫ t in a..(a + l), ‖f t‖ ^ 2) +
            lam⁻¹ * (∫ t in (s - a - l)..((s - a - l) + l), ‖g t‖ ^ 2) ≤
            lam * (c / s1 * (1 + l / H)) + lam⁻¹ * (c / s2 * (1 + l / H)) := by
          nlinarith
        linarith
    _ = c / Real.sqrt (s1 * s2) * (1 + l / H) := by
        rw [hlam, Real.sqrt_mul hs1.le]
        field_simp
        simp only [Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le]
        ring

end ArcIntFold811
end


-- 原模块 FoldTail811
section
-- unit: ArcIntTail802.lean (sha256 ccd90e145f389627...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcIntTail802); proofs unchanged apart from names.

/-!
unit. `ArcsFold.ArcsMJ.ArcIntTail` (the paper line 1066): the part of the double integral with
`|s| > L^(Bd+1)` or `|t| > MN L^(Bd+1)`. From BlSup and MvMajBody (both hypotheses of ArcIntTail):
interval bounds for `|Qp_i|^2` (MvMajBody at (C, cX), BlSup, `ArcIntFold811.qp_int_le`), the shifted product bound
(`ArcIntFold811.interval_bound`, intervals of length `MN L^Bd`), then `tail_core` with `D = L^Bd`, `r = j/2`.
Witnesses: `Cflat0 = 0`; `K = 8 S(j/2)^2 (4 sup|η0|)^2 max(Kv, 1)`; `x0 = max(xv, e)`, `(Kv, xv)` from MvMajBody.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ ArcIntTail802 Complex MeasureTheory

theorem arcIntTail : ArcsFold.ArcsMJ.ArcIntTail := by
  intro hBl hMv K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA
    hcY hcX hv0 j hj4 hjA
  obtain ⟨Kv, xv, hKv⟩ := hMv C cX hC hcX
  refine ⟨0, fun Cflat _ => ?_⟩
  refine ⟨8 * shellS ((j : ℝ) / 2) ^ 2 * (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
    max Kv 1, max xv (Real.exp 1), ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2' hF hFb
  -- scales
  have hxe : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log x := by linarith
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := le_trans hx16 hMx
  have hN1 : 1 ≤ N := le_trans hx16 hNx
  have hP : 0 < M * N := by positivity
  have hY1 : 1 ≤ k.Y := hB.2.2.2.2.1
  have hY0 : 0 < k.Y := by linarith
  have hZ : 0 < k.Y * (M * N) := by positivity
  have hD1 : 1 ≤ Real.log x ^ Bd := Real.one_le_rpow hL1 hBd.le
  have hD0 : 0 < Real.log x ^ Bd := by linarith
  have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2R : (0 : ℝ) < (s2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 1 < (j : ℝ) / 2 := by linarith
  have hj : (j : ℝ) = 2 * ((j : ℝ) / 2) := by ring
  have hSη : 0 ≤ sSup (Set.range (fun y : ℝ => |η0 y|)) :=
    Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  have hKv1 : 1 ≤ max Kv 1 := le_max_right _ _
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
      (max Kv 1 * Real.log x ^ (2 * C + 4)) := ⟨_, rfl⟩
  -- (T2) square bounds for every Qp of the data, on every interval
  have hsq : ∀ (μ : ℝ) (ρ : ℕ → ℂ) (s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → 1 ≤ s0 → Adm x κ M α →
      (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
      ∀ T0 T : ℝ, 0 ≤ T →
        (∫ t in T0..(T0 + T), ‖Qp X k.Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) ≤
          c0 / (s0 : ℝ) * (1 + T / (M * N)) := by
    intro μ ρ s0 χm χk α β hρ hs0 hα hβ hβ' T0 T hT
    have hs0R : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hαs, hαn⟩ := ArcIntFold811.adm_support_bound x κ M α (by linarith) hα
    have hmv := hKv x (le_of_max_le_left hx) M N T0 T q s0 χm χk α β hs0 hMx hNx hMN hT
      hαs hαn hβ hβ'
    have hw0 : 0 ≤ Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by positivity
    have hmv' : (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        max Kv 1 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
      refine le_trans hmv ?_
      have e1 : Kv * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) =
          Kv * (Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))) := by ring
      have e2 : max Kv 1 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) =
          max Kv 1 * (Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
    have hq := ArcIntFold811.qp_int_le hBl X k.Y hY0 η0 hη0.continuous hsupp μ ρ hρ M N q s0 χm χk α β
      T0 T _ hT hmv'
    refine le_trans hq (le_of_eq ?_)
    rw [hc0]
    ring
  -- (T3) the shifted product on intervals of length MN L^Bd, uniformly in s
  have hI : ∀ s u : ℝ, (∫ t in u..(u + M * N * Real.log x ^ Bd),
      ‖Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t‖ *
        ‖Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t)‖) ≤
      c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd) := by
    intro s u
    have h := ArcIntFold811.interval_bound (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
      (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
      (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _)
      c0 (M * N) s1 s2 hP hs1R hs2R
      (hsq μ1 ρ1 s1 χm1 χk1 α1 β1 hρ1 hs1 hα1 hβ1 hβ1')
      (hsq μ2 ρ2 s2 χm2 χk2 α2 β2 hρ2 hs2 hα2 hβ2 hβ2') s u (M * N * Real.log x ^ Bd)
      (by positivity)
    have e : M * N * Real.log x ^ Bd / (M * N) = Real.log x ^ Bd := by
      field_simp
    rw [e] at h
    exact h
  intro H Rcut
  have hRc : Rcut = Real.log x ^ Bd * Real.log x := by
    show Real.log x ^ (Bd + 1) = Real.log x ^ Bd * Real.log x
    rw [Real.rpow_add hL0, Real.rpow_one]
  have core := tail_core (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
    (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
    (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _)
    F hF (M * N) hP (fun s : ℝ => ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)))
    (ArcIntFold811.cont_phase _ hZ) (ArcIntFold811.norm_phase _ hZ) CF (Real.log x ^ Bd) (Real.log x)
    Rcut ((j : ℝ) / 2) (c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd)) j
    hD0 hL0 hRc hr hj hFb hI
  refine ⟨core.1, core.2.1, le_trans core.2.2 ?_⟩
  -- exponent arithmetic: L^(-j/2) L^(2C+4) L^(2Bd) ≤ L^(-A), from A + 2Bd + 2C + 4 < j/2
  have hS := shellS_nonneg ((j : ℝ) / 2)
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have hE : Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
      (Real.log x ^ Bd * Real.log x ^ Bd) ≤ Real.log x ^ (-A) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hDD : (1 + Real.log x ^ Bd) * Real.log x ^ Bd ≤
      2 * (Real.log x ^ Bd * Real.log x ^ Bd) := by nlinarith
  have hpos : 0 ≤ Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
  have hsq0 : 0 < Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := Real.sqrt_pos.2 (mul_pos hs1R hs2R)
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = 4 * shellS ((j : ℝ) / 2) ^ 2 * CF *
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * max Kv 1 /
        Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
  calc CF * Real.log x ^ (-((j : ℝ) / 2)) *
        (2 * (c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd)) *
          shellS ((j : ℝ) / 2) * (2 * Real.log x ^ Bd * shellS ((j : ℝ) / 2)))
      = Z * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          ((1 + Real.log x ^ Bd) * Real.log x ^ Bd)) := by
        rw [hZdef, hc0]
        ring
    _ ≤ Z * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          (2 * (Real.log x ^ Bd * Real.log x ^ Bd))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDD hpos) hZ0
    _ = Z * (2 * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          (Real.log x ^ Bd * Real.log x ^ Bd))) := by ring
    _ ≤ Z * (2 * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left (by linarith) hZ0
    _ = 8 * shellS ((j : ℝ) / 2) ^ 2 * (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          max Kv 1 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by
        rw [hZdef]
        ring

end ArcIntFold811
end


-- 原模块 ArcsFoldUniform810Defs
section
/- Proposed supplemental statement only. Not frozen or submitted.
 Uniform strengthening of n68 with the fit's L1 conclusions retained.
 The eight top-level audit base files remain byte for byte unchanged. -/
namespace ArcsFold.ArcsMJ
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL Complex MeasureTheory

def UniformFitBody : Prop :=
  ∀
    (ψ0 : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ0) (hc : HasCompactSupport ψ0)
    (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η0) (hηs : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hc2 : 2 ≤ c) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hBq : 0 < Bq)
    (hBd : 0 < Bd) (hC : 0 ≤ C) (hA : 0 < A) (hcY : 0 < cY) (hcX : 0 < cX) (hv0 : 0 < v0),
    ∃ (j : ℕ) (Cflat0 CF : ℝ), 0 < CF ∧ ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 lam : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        |lam| ≤ Real.log x ^ Bd →
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤
            CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) *
              (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ0 ((M * N) * (w - w')) : ℝ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) ∧
          ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
              Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
              Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
              ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- ArcIntBody is the original visible hypothesis consumed by the downstream module. -/
def UniformFit : Prop := ArcIntBody → UniformFitBody

end ArcsFold.ArcsMJ
end


-- 原模块 FoldUniformGate810
section
-- Prospective gate package: the supplemental statement must first be filed and audited.
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.ArcsAL ArcsFold.ArcsMJ Complex MeasureTheory
namespace FoldUniformGate810

/-- Ready for --uses [ArcIntFit]; ArcIntBody remains in UniformFit's visible body. -/
theorem uniformFit_of (hfit : ArcsFold.ArcsMJ.ArcIntFit) : ArcsFold.ArcsMJ.UniformFit := by
  intro hbody ψ0 hψ hc K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη hηs hc2 hκ0 hκ1 hθ0 hθ1
    hBq hBd hC hA hcY hcX hv0
  obtain ⟨j, Cflat0, hb⟩ := hbody K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη hηs hc2 hκ0 hκ1 hθ0 hθ1
    hBq hBd hC hA hcY hcX hv0
  obtain ⟨CF, x0f, hCF, hf⟩ := hfit ψ0 hψ hc Bd hBd j
  refine ⟨j, Cflat0, CF, hCF, fun Cflat hCflat => ?_⟩
  obtain ⟨K, x0b, hK⟩ := hb Cflat hCflat
  refine ⟨K, max x0f x0b, ?_⟩
  intro x hx X hX k M N μ1 μ2 lam q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 hB hw hv hq1 hq hs1
    hs1q hs2 hs2q hM hN hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1s hβ1 hβ2s hβ2 hlam
  obtain ⟨_, _, F, hFc, hFd, hFi, hinv⟩ := hf x M N lam (le_of_max_le_left hx) hM hN hlam
  refine ⟨F, hFc, hFd, hFi, hinv, ?_⟩
  exact hK x (le_of_max_le_right hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2
    F hB hw hv hq1 hq hs1 hs1q hs2 hs2q hM hN hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1s hβ1 hβ2s hβ2 hFc hFd


end FoldUniformGate810
end


-- 原模块 AuditAR
section
/-!
Outside audit of ArcRed. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditAR

theorem n75 : ArcsFold.ArcsMJ.GHat := FoldGHat810.ghat
theorem n76 : ArcsFold.ArcsMJ.BlFactor := FoldProof810.blFactor
theorem n78 : ArcsFold.ArcsMJ.Pieces := FoldProof810.pieces
theorem n83 : ArcsFold.ArcsMJ.ArcL2BAssembly := FoldAssembly810.assembly
theorem n70 : ArcsFold.ArcsMJ.ArcL2B := FoldRoot810.arcl2b_of n75 n76 n78 n83
theorem n79 : ArcsFold.ArcsMJ.KDeriv := FoldKerMixed806.kDeriv
theorem n84 : ArcsFold.ArcsMJ.KerInvAssembly := FoldKerGate806.assembly
theorem n72 : ArcsFold.ArcsMJ.KerInv := FoldKerRoot806.kerInv_of n79 n84
theorem n87 : ArcsFold.ArcsMJ.ArcIntAssembly := ArcIntFold811.arcIntAssembly
theorem n77 : ArcsFold.ArcsMJ.BlSup := FoldSup810.blSup
theorem n80 : ArcsFold.ArcsMJ.ArcIntTail := ArcIntFold811.arcIntTail
theorem n81 : ArcsFold.ArcsMJ.ArcIntMain := ArcIntFold811.arcIntMain
theorem n71 : ArcsFold.ArcsMJ.ArcInt := ArcIntRoot824.arcInt_of_parts n87 n77 n80 n81
theorem n74 : ArcsFold.ArcsMJPins.Pins := Fold812Pins.pins
theorem n88 : ArcsFold.ArcsMJ.FitAssembly := FoldFit810.fitAssembly
theorem n82 : ArcsFold.ArcsMJ.ArcIntFit := FoldFitRoot806.fit_of n79 n84 n88
theorem n94 : ArcsFold.ArcsMJ.UniformFit := FoldUniformGate810.uniformFit_of n82

end AuditAR
end


-- 原模块 ArcRedDefs
section
/-!
# The analytic reductions of the major arcs (ArcRed; the paper lines 1043-1075). Definitions.

Imports the frozen `ArcL2Targets` (namespace `ArcsAL`: `Mal`, `Nbe`, `Adm`, `MvMajBody`, `ArcL2Body`) and the
frozen `HeadDefs` (through it `EndDefs`: `EngineEnd.Tup`, `aval`, `sig`; `DirtyDefs`: `Dirty.Data`, `Kern`,
`P`, `Vb`; `EngineB`: `Engine.BHyp`; `RootTargets461`: `EngineRoot.RootHyp`). Only definitions; no proofs.

The paper's `B_λ` (line 1054) and its analogue in `Q_2` differ only in the data: a coefficient on primes
(`ξ̄ χ_b` or `ξ χ_a`), and the real number in the additive phase (`νλ` or `-νλ`). So one object serves both:

* `Bl X Y η μ ρ t = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}`, with `ρ(b) = sig ρ b`
 the product of `ρ(p)` over the primes of `b`, and `A_T` = `Tup X` (one prime from each band).
 The paper's `B_λ` is `Bl X Y η (νλ) (p ↦ conj ξ(p) · χ_b(p))`.
* `Qp … t = Bl · Mal · Nbe`, the paper's `Q_1` (line 1057); `Q_2` is `Qp` at the second data set.
* `etaNV`, `psiNV`: the smooth cutoffs of the audited non-vacuity instance of Headline
 (`EngineHead.nonvacHEta`, `nonvacHPsi`), repeated here for `NonVacB`.
-/

namespace ArcsMJ

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd ArcsAL Complex

/-- `B(t) = ∏_i V_i^{-1} · Y^{-1} ∑_{b ∈ A_T} ρ(b) η(b/Y) e(μ b/Y) b^{it}` (line 1054). -/
noncomputable def Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
    ∑ b : Tup X, sig ρ (aval b) * ((η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I)

/-- `Q(t) = B(t) M_α^{(s_0)}(t) N_β(t)` (line 1057). -/
noncomputable def Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) : ℂ :=
  Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t

/-- A smooth cutoff, positive exactly on `(1, 4)`, equal to `1` on `[2, 3]`. -/
noncomputable def etaNV : ℝ → ℝ :=
  (⟨1, 3 / 2, by norm_num, by norm_num⟩ : ContDiffBump (5 / 2 : ℝ))

/-- A smooth cutoff, equal to `1` on `[-4, 4]`, supported in `[-5, 5]`. -/
noncomputable def psiNV : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

end ArcsMJ
end


-- 原模块 ArcRedTargets
section
/-!
# Target shapes of ArcRed (the paper lines 1043-1075). Statements only.

* `ArcL2B := ArcL2Body → ArcL2BBody`: (eq:arcL2) as printed, with `B` in place of `P_s` (lines 1071-1075:
 `ĝ`, the prime of band 1, Minkowski), for the generic data of `Bl`. The exponents of `q ≤ L^{Bq}`,
 `|t| ≤ MN·L^{Bt}` and `|μ| ≤ L^{Bm}` are free; the paper's are `A_0 + 1`, `A_0 + 2` and `A_0 + 1`.
* `KerInv`: the Fourier inversion of lines 1043-1051. For `ψ0` smooth of compact support (the paper's
 `ψ_ν`) and every `j`, constants `CF`, `X0` such that for `Λ ≥ 1`, `X ≥ X0`, `|λ| ≤ Λ` there is `F` with
 `|F(v,s)| ≤ CF (1 + |v|/Λ)^{-j} (1 + |s|/Λ)^{-j}` and
 `ψ0(X(w-w')) e(λX(w-w')) = X^{-1} ∬ F(t/X, s) w^{it} (w')^{i(s-t)} dt ds` for `w, w' ∈ [1,16]`.
 `F` may depend on `j`. The integrability of `(s,t) ↦ F(t/X, s)` is part of the conclusion.
* `ArcInt := MvMajBody → ArcL2BBody → ArcIntBody`: the bound for (eq:arcint) (line 1066 and the
 sentences after it), `≤ K·CF·L^{-A}(s_1 s_2)^{-1/2}`, for every continuous `F` with the decay above at the
 scale `L^{Bd}` and the exponent `j` that the statement supplies, and for two independent data sets.
* `NonVacB`: the hypotheses of `ArcL2BBody` hold together, for every `C_♭ ≥ 1` and arbitrarily large `x`, in
 the form in which the downstream module meets them (`RootHyp` at the audited parameters of Headline),
 with the integral positive.
-/

namespace ArcsMJ

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd ArcsAL ArcsMV Complex

/-- (eq:arcL2) as printed, for the generic `Bl`. -/
def ArcL2BBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bt Bm C Ad cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < Ad →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ| ≤ Real.log x ^ Bm → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
        Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

/-- ArcL2B: (eq:arcL2) as printed from its reduced form (closed in ArcL2). -/
def ArcL2B : Prop := ArcL2Body → ArcL2BBody

/-- The Fourier inversion of lines 1043-1051. -/
def KerInv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 → ∀ j : ℕ,
    ∃ CF X0 : ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Λ) ^ (-(j : ℝ)) * (1 + |s| / Λ) ^ (-(j : ℝ))) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          ((ψ0 (X * (w - w')) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
            ((X : ℂ))⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)

/-- The bound for (eq:arcint), for two independent data sets and every `F` with the decay of `KerInv`. -/
def ArcIntBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ (j : ℕ) (Cflat0 : ℝ), ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
            Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
            Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
            ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
          K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- ArcInt: the bound for (eq:arcint) from (eq:mvmaj) and the printed (eq:arcL2). -/
def ArcInt : Prop := MvMajBody → ArcL2BBody → ArcIntBody

/-- Non-vacuity of `ArcL2BBody`, at the audited parameters of Headline (`K0 = 21`, `c = 2`,
`κ = 1/10`, `θ = 3/10`, `A0 = 2`, `cY = cθ = ηm = 1`), for every `C_♭ ≥ 1` and arbitrarily large `x`, under
`RootHyp` with `k.η = etaNV`, `X.J = ⌊L^κ⌋` and `β` on `Z`-sifted integers (as Headline and the
downstream module require), with `q ≥ 3`, `s0 ≥ 2`, `μ ≠ 0`, `χm` non-principal and the integral positive. -/
def NonVacB : Prop :=
  ∀ Bq Bt Bm C cX Cflat : ℝ, 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X : Data) (hX : X.K = 21) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp 21 (by norm_num) 2 (1 / 10) (3 / 10) 2 Cflat 1 1 1 (Real.log x) psiNV X hX k ∧
        k.η = etaNV ∧ X.J = ⌊Real.log x ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : Fin X.K, (1 / 32 : ℝ) ≤ Vb X i) ∧
        3 ≤ q ∧ (q : ℝ) ≤ Real.log x ^ Bq ∧ 2 ≤ s0 ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧ χm ≠ 1 ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        μ ≠ 0 ∧ |μ| ≤ Real.log x ^ Bm ∧ (∀ p : ℕ, ‖ρ p‖ ≤ 1) ∧
        Adm x (1 / 10) M α ∧
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - (1 / 10 : ℝ))) → ¬ (p : ℤ) ∣ n) ∧
        (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) ∧
        0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y etaNV μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2

end ArcsMJ
end


-- 原模块 ArcRedPlan
section
/-!
Statements only for the analytic major-arc reductions, the paper lines 1043-1075.
Every exported declaration is a closed Prop. No target or intermediate is proved here.
Local lets specify the actual functions, sets and normalizations being asserted.
-/

namespace ArcsMJ

open Dirty Engine EngineEnd ArcsAL ArcsMV Complex MeasureTheory

/-- Line 1071: angular-frequency Mellin inversion, with the constant before mu. -/
def GHat : Prop :=
  ∀ η0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ μ : ℝ,
      let g : ℝ → ℂ := fun y => (y * η0 y : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ))
      ∃ gh : ℝ → ℂ,
        (∀ u : ℝ,
          Integrable (fun v : ℝ => g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
          gh u = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ v : ℝ, g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
        Integrable gh ∧
        (∫ u : ℝ, ‖gh u‖) ≤ Cg * (1 + |μ|) ^ (2 : ℕ) ∧
        ∀ y : ℝ, 0 < y →
          Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
          g y = ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)

/-- Line 1073: factorization for any integrable inversion witness supplied by GHat. -/
def BlFactor : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 0 ≤ Cflat → 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    ∀ (η0 : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (gh : ℝ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → Integrable gh →
      (∀ y : ℝ, 0 < y →
        Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
        (y * η0 y : ℝ) * Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ)) =
          ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) →
      let S : Fin X.K → ℝ → ℂ := fun i τ =>
        ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ Dirty.P X i,
          ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)
      (∀ (i : Fin X.K) (τ : ℝ), ‖S i τ‖ ≤ 1) ∧
      ∀ t : ℝ,
        Integrable (fun u : ℝ => gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
          ∏ i : Fin X.K, S i (t + u)) ∧
        Bl X k.Y η0 μ ρ t =
          ∫ u : ℝ, gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
            ∏ i : Fin X.K, S i (t + u)

/-- Line 1066, (U4): also covers zero bands and zero bands count. -/
def BlSup : Prop :=
  ∀ η0 : ℝ → ℝ, Continuous η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∀ (X : Data) (Y μ : ℝ) (ρ : ℕ → ℂ),
      0 < Y → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
      ∀ t : ℝ, ‖Bl X Y η0 μ ρ t‖ ≤ 4 * sSup (Set.range (fun y : ℝ => |η0 y|))

/-- Line 1075: any band's dyadic pieces, including all P/Pset/w requirements of ArcL2Body. -/
def Pieces : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L θ : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 1 ≤ Cflat → Real.exp 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) →
    ∀ (ρ : ℕ → ℂ), (∀ p : ℕ, ‖ρ p‖ ≤ 1) → ∀ i : Fin X.K,
      let Pval : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i)
      let Pset : ℕ → Finset ℕ := fun n => (Dirty.P X i).filter
        (fun p : ℕ => Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n)
      let weight : ℕ → ℕ → ℂ := fun n p =>
        if Pval n ≤ (p : ℝ) then ρ p * (Pval n : ℂ) / (p : ℂ) else 0
      ∃ Iset : Finset ℕ,
        (Iset.card : ℝ) ≤ 2 * L ^ θ ∧
        Dirty.P X i = Iset.biUnion Pset ∧
        (∀ n ∈ Iset, ∀ m ∈ Iset, n ≠ m → Disjoint (Pset n) (Pset m)) ∧
        (∀ n ∈ Iset,
          0 < Pval n ∧ L ^ Cflat ≤ 2 * Pval n ∧
          Real.log (Pval n) ≤ c * X.w i ∧ Real.log (Pval n) ≤ L ^ θ ∧
          (∀ p ∈ Pset n, p.Prime ∧ Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n) ∧
          (∀ p : ℕ, ‖weight n p‖ ≤ 1) ∧
          (∀ p ∈ Pset n, weight n p = ρ p * (Pval n : ℂ) / (p : ℂ))) ∧
        ∀ τ : ℝ,
          (∑ p ∈ Dirty.P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
            ∑ n ∈ Iset, ArcsMV.Ps (Pval n) (Pset n) (weight n) τ

/-- Line 1047: a uniform compact rectangle and mixed derivatives before oscillatory parameters. -/
def KDeriv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∃ (φ0 : ℝ → ℝ) (X0 R : ℝ) (D : ℕ → ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ0 ∧ HasCompactSupport φ0 ∧
      (∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ0 y = 0) ∧
      (∀ y : ℝ, 1 ≤ y → y ≤ 16 → φ0 y = 1) ∧
      1 ≤ X0 ∧ 0 < R ∧ (∀ j1 j2 : ℕ, 0 < D j1 j2) ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K : ℝ → ℝ → ℂ := fun z ζ =>
          (φ0 (Real.exp z) * φ0 (Real.exp (z + ζ / X)) : ℝ) *
          (ψ0 (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) *
          Complex.exp (2 * Real.pi * I *
            ((lam * (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) : ℂ))
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) ∧
        HasCompactSupport (Function.uncurry K) ∧
        tsupport (Function.uncurry K) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ∧
        ∀ (j1 j2 : ℕ) (z ζ : ℝ),
          ‖iteratedDeriv j1 (fun z' : ℝ =>
              iteratedDeriv j2 (fun ζ' : ℝ => K z' ζ') ζ) z‖ ≤
            D j1 j2 * Λ ^ (j1 + j2)

/-- Lines 1049-1051 and 1066: fit at Lambda=(log x)^Bd, for every j, hence the supplied j. -/
def ArcIntFit : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∀ Bd : ℝ, 0 < Bd → ∀ j : ℕ,
      ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
        1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤
            CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
              (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ0 ((M * N) * (w - w')) : ℝ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)

/-- Line 1066: full and tail integrability, and the tail saving; j is chosen before Cflat. -/
def ArcIntTail : Prop :=
  BlSup → MvMajBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ, 4 < (j : ℝ) → A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
        Integrable (fun p : ℝ × ℝ =>
          if Rcut < |p.1| ∨ M * N * Rcut < |p.2| then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if Rcut < |s| ∨ M * N * Rcut < |t| then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- Line 1066: the central rectangle; valid for every natural j before Cflat. -/
def ArcIntMain : Prop :=
  ArcL2BBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ,
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ =>
          if |p.1| ≤ Rcut ∧ |p.2| ≤ M * N * Rcut then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if |s| ≤ Rcut ∧ |t| ≤ M * N * Rcut then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- Lines 1071-1075: the printed L2 target from the Mellin and dyadic intermediates. -/
def ArcL2BAssembly : Prop := GHat → BlFactor → Pieces → ArcL2B

/-- Lines 1047-1051: compact smooth mixed derivative control implies the kernel target. -/
def KerInvAssembly : Prop := KDeriv → KerInv

/-- Line 1066: splitting the full integrable function into tail and central rectangle. -/
def ArcIntAssembly : Prop := BlSup → ArcIntTail → ArcIntMain → ArcInt

/-- Lines 1049-1051 and 1066: specialization at the common logarithmic scale. -/
def FitAssembly : Prop := KerInv → ArcIntFit

end ArcsMJ
end


-- 原模块 ArcRedPins
section
/-!
# Pins of ArcRed, step 1 (the paper lines 1054, 1057, 640). Statements only; no proofs.

Imports the frozen `ArcRedTargets` and through it `ArcRedDefs` (`ArcsMJ.Bl`, `Qp`, `etaNV`, `psiNV`),
`ArcL2Targets`, `ArcL2Defs` (`ArcsAL.Mal`, `Nbe`), `HeadDefs`, `EndDefs` (`EngineEnd.sig`, `Tup`, `aval`) and
`DirtyDefs` (`Dirty.Data`, `P`, `Vb`). Every declaration below is a closed `Prop` definition; none is assumed.
`Pins` is their conjunction. Declarations marked (added) are not in the module's list for step 1.

* line 1054: `B_λ(t) = ∏_i V_i^{-1} Y^{-1} ∑_{b ∈ A_T} ξ̄(b) η(b/Y) e(νλ b/Y) χ_b(b) b^{it}`, here `Bl`;
* line 1057: `Q_1 = B_λ M_α^{(s_0)} N_β`, here `Qp`;
* line 640: `η` smooth on `[1, 4]`, `ψ_1 ∈ C_c^∞`, `ψ_1 = 1` on `[-4, 4]`; `etaNV`, `psiNV` are the cutoffs
 `EngineHead.nonvacHEta`, `nonvacHPsi` of Headline (HeadNonvac605.lean lines 13-19, values at
 lines 37 and 56).

A Dirichlet character `χ : DirichletCharacter ℂ q` is a `MulChar (ZMod q) ℂ`; it is applied to a natural `n`
through the cast `ℕ → ZMod q`, written here `χ (n : ZMod q)`. The smoothness order is written
`((⊤ : ℕ∞) : WithTop ℕ∞)`, the `C^∞` order (the same term as `(⊤ : ℕ∞)` in the target shapes).
-/

namespace ArcsMJPins

open Dirty EngineEnd ArcsAL ArcsMJ

/-- `sig ρ (p1 p2) = ρ p1 · ρ p2` for distinct primes `p1, p2`, and `sig ρ 1 = 1`. -/
def SigMul : Prop :=
  (∀ (ρ : ℕ → ℂ) (p1 p2 : ℕ), p1.Prime → p2.Prime → p1 ≠ p2 → sig ρ (p1 * p2) = ρ p1 * ρ p2) ∧
    (∀ ρ : ℕ → ℂ, sig ρ 1 = 1)

/-- (added) `sig` runs over the prime factors without multiplicity: `sig ρ p = ρ p` and `sig ρ (p ^ 2) = ρ p`
for a prime `p`, and `sig ρ 0 = 1` (`Nat.primeFactors 0 = ∅`). -/
def SigEdge : Prop :=
  (∀ (ρ : ℕ → ℂ) (p : ℕ), p.Prime → sig ρ p = ρ p ∧ sig ρ (p ^ 2) = ρ p) ∧ (∀ ρ : ℕ → ℂ, sig ρ 0 = 1)

/-- For squarefree `n` and a Dirichlet character `χ` modulo `q` (any natural `q`):
`sig (p ↦ conj (ξ p) · χ p) n = conj (sig ξ n) · χ n`, with `χ` applied to naturals through `ℕ → ZMod q`. -/
def SigConjChar : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (n : ℕ), Squarefree n →
    sig (fun p : ℕ => starRingEnd ℂ (ξ p) * χ (p : ZMod q)) n = starRingEnd ℂ (sig ξ n) * χ (n : ZMod q)

/-- (added) A Dirichlet character vanishes at every natural not coprime to its modulus (any natural `q`,
`q = 0` included): `χ (n : ZMod q) = 0`. -/
def CharOff : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ), ¬ Nat.Coprime n q → χ (n : ZMod q) = 0

/-- `Q = B · M_α^{(s_0)} · N_β` (line 1057): `Qp` unfolds to the product, by `rfl`. -/
def QpDef : Prop :=
  ∀ (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ),
    Qp X Y η μ ρ M N q s0 χm χk α β t = Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t

/-- `etaNV`: `C^∞`, zero outside `(1, 4)`, `etaNV 1 = 0`, `etaNV 2 = 1`, `etaNV 4 = 0`. -/
def EtaNV : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) etaNV ∧ (∀ y : ℝ, (y ≤ 1 ∨ 4 ≤ y) → etaNV y = 0) ∧
    etaNV 1 = 0 ∧ etaNV 2 = 1 ∧ etaNV 4 = 0

/-- (added) `etaNV` is positive on `(1, 4)`, takes values in `[0, 1]`, equals `1` on `[3/2, 7/2]`, and meets the
hypotheses of `ArcL2BBody` and of `RootHyp` (`ηm = 1`) in their exact forms. -/
def EtaNVMore : Prop :=
  (∀ y : ℝ, 1 < y → y < 4 → 0 < etaNV y) ∧ (∀ y : ℝ, 0 ≤ etaNV y ∧ etaNV y ≤ 1) ∧
    (∀ y : ℝ, 3 / 2 ≤ y → y ≤ 7 / 2 → etaNV y = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) etaNV ∧ (∀ y : ℝ, (y < 1 ∨ 4 < y) → etaNV y = 0) ∧ (∀ y : ℝ, |etaNV y| ≤ 1)

/-- `psiNV`: `C^∞` with compact support, `psiNV 0 = 1`, `psiNV 4 = 1`, `psiNV 5 = 0`. -/
def PsiNV : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psiNV ∧ HasCompactSupport psiNV ∧
    psiNV 0 = 1 ∧ psiNV 4 = 1 ∧ psiNV 5 = 0

/-- (added) `psiNV = 1` on `[-4, 4]`, `psiNV = 0` where `|x| ≥ 5`, `0 ≤ psiNV ≤ 1`, and the hypotheses of
`KerInv` on `ψ0` in their exact form. -/
def PsiNVMore : Prop :=
  (∀ x : ℝ, |x| ≤ 4 → psiNV x = 1) ∧ (∀ x : ℝ, 5 ≤ |x| → psiNV x = 0) ∧
    (∀ x : ℝ, 0 ≤ psiNV x ∧ psiNV x ≤ 1) ∧ ContDiff ℝ (⊤ : ℕ∞) psiNV ∧ HasCompactSupport psiNV

/-- One explicit value of `Bl` (line 1054). One band, `band = {3, 5}`, so `V = 1/3 + 1/5 = 8/15` and `Tup X` is
the two choices `b = 3`, `b = 5`. With `Y = 1`, `η y = y`, `μ = 1/4`, `ρ 3 = 1`, `ρ p = 2` for `p ≠ 3`, `t = 0`:
`e(3/4) = -i`, `e(5/4) = i`, and `Bl = (15/8)(1·3·(-i) + 2·5·i) = 105 i / 8`. -/
def BlValue : Prop :=
  ∀ X : Data, X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) →
    Bl X 1 (fun y : ℝ => y) (1 / 4) (fun p : ℕ => if p = 3 then 1 else 2) 0 = 105 / 8 * Complex.I

/-- (added) The same data at `Y = 2`, `η y = y`, `μ = 0`, `ρ = 1` and every real `t`:
`Bl = (15/8)(1/2)((3/2) 3^{it} + (5/2) 5^{it})`, with `n^{it} = exp(i t log n)`. -/
def BlValueT : Prop :=
  ∀ X : Data, X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) → ∀ t : ℝ,
    Bl X 2 (fun y : ℝ => y) 0 (fun _ : ℕ => 1) t =
      15 / 32 * (3 * Complex.exp (((t * Real.log 3 : ℝ) : ℂ) * Complex.I) +
        5 * Complex.exp (((t * Real.log 5 : ℝ) : ℂ) * Complex.I))

/-- (added) A data set as in `BlValue` exists, so `BlValue` and `BlValueT` are not vacuous. -/
def BlFixture : Prop := ∃ X : Data, X.K = 1 ∧ ∀ i : Fin X.K, X.band i = {3, 5}

/-- `Bl = 0` when some band has no prime (then `Tup X` is empty). -/
def BlEmpty : Prop :=
  ∀ (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → Bl X Y η μ ρ t = 0

/-- The pins of step 1. -/
def Pins : Prop :=
  SigMul ∧ SigEdge ∧ SigConjChar ∧ CharOff ∧ QpDef ∧ EtaNV ∧ EtaNVMore ∧ PsiNV ∧ PsiNVMore ∧ BlValue ∧
    BlValueT ∧ BlFixture ∧ BlEmpty

end ArcsMJPins
end


-- 原模块 Bridge
section
namespace AuditRecut

theorem b0 : @ArcsFold.ArcsAL.Adm = @ArcsAL.Adm := rfl
theorem b1 : @ArcsFold.ArcsAL.ArcL2Body = @ArcsAL.ArcL2Body := rfl
theorem b2 : @ArcsFold.ArcsAL.Mal = @ArcsAL.Mal := rfl
theorem b3 : @ArcsFold.ArcsAL.MvMajBody = @ArcsAL.MvMajBody := rfl
theorem b4 : @ArcsFold.ArcsAL.Nbe = @ArcsAL.Nbe := rfl
theorem b5 : @ArcsFold.ArcsAL.rPart = @ArcsAL.rPart := rfl
theorem b6 : @ArcsFold.ArcsAL.sPart = @ArcsAL.sPart := rfl
theorem b7 : @ArcsFold.ArcsMJ.ArcInt = @ArcsMJ.ArcInt := rfl
theorem b8 : @ArcsFold.ArcsMJ.ArcIntAssembly = @ArcsMJ.ArcIntAssembly := rfl
theorem b9 : @ArcsFold.ArcsMJ.ArcIntBody = @ArcsMJ.ArcIntBody := rfl
theorem b10 : @ArcsFold.ArcsMJ.ArcIntFit = @ArcsMJ.ArcIntFit := rfl
theorem b11 : @ArcsFold.ArcsMJ.ArcIntMain = @ArcsMJ.ArcIntMain := rfl
theorem b12 : @ArcsFold.ArcsMJ.ArcIntTail = @ArcsMJ.ArcIntTail := rfl
theorem b13 : @ArcsFold.ArcsMJ.ArcL2B = @ArcsMJ.ArcL2B := rfl
theorem b14 : @ArcsFold.ArcsMJ.ArcL2BAssembly = @ArcsMJ.ArcL2BAssembly := rfl
theorem b15 : @ArcsFold.ArcsMJ.ArcL2BBody = @ArcsMJ.ArcL2BBody := rfl
theorem b16 : @ArcsFold.ArcsMJ.Bl = @ArcsMJ.Bl := rfl
theorem b17 : @ArcsFold.ArcsMJ.BlFactor = @ArcsMJ.BlFactor := rfl
theorem b18 : @ArcsFold.ArcsMJ.BlSup = @ArcsMJ.BlSup := rfl
theorem b19 : @ArcsFold.ArcsMJ.FitAssembly = @ArcsMJ.FitAssembly := rfl
theorem b20 : @ArcsFold.ArcsMJ.GHat = @ArcsMJ.GHat := rfl
theorem b21 : @ArcsFold.ArcsMJ.KDeriv = @ArcsMJ.KDeriv := rfl
theorem b22 : @ArcsFold.ArcsMJ.KerInv = @ArcsMJ.KerInv := rfl
theorem b23 : @ArcsFold.ArcsMJ.KerInvAssembly = @ArcsMJ.KerInvAssembly := rfl
theorem b24 : @ArcsFold.ArcsMJ.NonVacB = @ArcsMJ.NonVacB := rfl
theorem b25 : @ArcsFold.ArcsMJ.Pieces = @ArcsMJ.Pieces := rfl
theorem b26 : @ArcsFold.ArcsMJ.Qp = @ArcsMJ.Qp := rfl
theorem b27 : @ArcsFold.ArcsMJ.etaNV = @ArcsMJ.etaNV := rfl
theorem b28 : @ArcsFold.ArcsMJ.psiNV = @ArcsMJ.psiNV := rfl
theorem b29 : @ArcsFold.ArcsMJPins.BlEmpty = @ArcsMJPins.BlEmpty := rfl
theorem b30 : @ArcsFold.ArcsMJPins.BlFixture = @ArcsMJPins.BlFixture := rfl
theorem b31 : @ArcsFold.ArcsMJPins.BlValue = @ArcsMJPins.BlValue := rfl
theorem b32 : @ArcsFold.ArcsMJPins.BlValueT = @ArcsMJPins.BlValueT := rfl
theorem b33 : @ArcsFold.ArcsMJPins.CharOff = @ArcsMJPins.CharOff := rfl
theorem b34 : @ArcsFold.ArcsMJPins.EtaNV = @ArcsMJPins.EtaNV := rfl
theorem b35 : @ArcsFold.ArcsMJPins.EtaNVMore = @ArcsMJPins.EtaNVMore := rfl
theorem b36 : @ArcsFold.ArcsMJPins.Pins = @ArcsMJPins.Pins := rfl
theorem b37 : @ArcsFold.ArcsMJPins.PsiNV = @ArcsMJPins.PsiNV := rfl
theorem b38 : @ArcsFold.ArcsMJPins.PsiNVMore = @ArcsMJPins.PsiNVMore := rfl
theorem b39 : @ArcsFold.ArcsMJPins.QpDef = @ArcsMJPins.QpDef := rfl
theorem b40 : @ArcsFold.ArcsMJPins.SigConjChar = @ArcsMJPins.SigConjChar := rfl
theorem b41 : @ArcsFold.ArcsMJPins.SigEdge = @ArcsMJPins.SigEdge := rfl
theorem b42 : @ArcsFold.ArcsMJPins.SigMul = @ArcsMJPins.SigMul := rfl
theorem b43 : @ArcsFold.ArcsMV.Ps = @ArcsMV.Ps := rfl
theorem b44 : @ArcsFold.ArcsMV.dpoly = @ArcsMV.dpoly := rfl
theorem b45 : @ArcsFold.Count.CompanionChoice = @Count.CompanionChoice := rfl
theorem b46 : @ArcsFold.Count.PositionSet = @Count.PositionSet := rfl
theorem b47 : @ArcsFold.Count.PositionSet.Pos = @Count.PositionSet.Pos := rfl
theorem b48 : @ArcsFold.Count.Primitive = @Count.Primitive := rfl
theorem b49 : @ArcsFold.Count.Vec = @Count.Vec := rfl
theorem b50 : @ArcsFold.Count.det = @Count.det := rfl
theorem b51 : @ArcsFold.Count.e1 = @Count.e1 := rfl
theorem b52 : @ArcsFold.Count.tau = @Count.tau := rfl
theorem b53 : @ArcsFold.Dirty.Data = @Dirty.Data := rfl
theorem b54 : @ArcsFold.Dirty.Kern = @Dirty.Kern := rfl
theorem b55 : @ArcsFold.Dirty.M1 = @Dirty.M1 := rfl
theorem b56 : @ArcsFold.Dirty.P = @Dirty.P := rfl
theorem b57 : @ArcsFold.Dirty.Vb = @Dirty.Vb := rfl
theorem b58 : @ArcsFold.Dirty.cmpM1 = @Dirty.cmpM1 := rfl
theorem b59 : @ArcsFold.Dirty.dZ = @Dirty.dZ := rfl
theorem b60 : @ArcsFold.Engine.BFirst = @Engine.BFirst := rfl
theorem b61 : @ArcsFold.Engine.BHyp = @Engine.BHyp := rfl
theorem b62 : @ArcsFold.EngineEnd.Tup = @EngineEnd.Tup := rfl
theorem b63 : @ArcsFold.EngineEnd.aval = @EngineEnd.aval := rfl
theorem b64 : @ArcsFold.EngineEnd.sig = @EngineEnd.sig := rfl
theorem b65 : @ArcsFold.EngineRoot.RootHyp = @EngineRoot.RootHyp := rfl

end AuditRecut
end


-- 原模块 CheckAR
section
/-!
Audit of ArcRed: statements under the original names (through the `rfl`
equalities of `Bridge.lean`), shape checks, compositions with the audited proofs of ArcL2,
MeanValue, ZetaSum and Mellin, and a live instance.
-/
namespace CheckAR

/-! The three targets, the non-vacuity statement and the pins, under the original names. -/

theorem arcL2B : ArcsMJ.ArcL2B := Eq.mp AuditRecut.b13 AuditAR.n70
theorem kerInv : ArcsMJ.KerInv := Eq.mp AuditRecut.b22 AuditAR.n72
theorem arcInt : ArcsMJ.ArcInt := Eq.mp AuditRecut.b7 AuditAR.n71
theorem pins : ArcsMJPins.Pins := Eq.mp AuditRecut.b36 AuditAR.n74

/-! Shapes, in the original names. -/

example : ArcsMJ.ArcL2B = (ArcsAL.ArcL2Body → ArcsMJ.ArcL2BBody) := rfl
example : ArcsMJ.ArcInt = (ArcsAL.MvMajBody → ArcsMJ.ArcL2BBody → ArcsMJ.ArcIntBody) := rfl

/-- (eq:arcL2) as printed, with `B_λ`, from Ford's Theorem 1 (both inequalities), Khale's zero-free region and
Iwaniec–Kowalski (5.80), and nothing else. -/
theorem arcl2b_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsMJ.ArcL2BBody :=
  fun hF hk hf hs => arcL2B (CheckAL.arcl2_inputs hF hk hf hs)

/-- The bound for (eq:arcint) from the same four statements. -/
theorem arcint_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsMJ.ArcIntBody :=
  fun hF hk hf hs => arcInt CheckAL.mvmaj (arcl2b_inputs hF hk hf hs)

/-- The fit of the kernel at the scale `L^{Bd}` (a plan statement of the formalization; no hypothesis). -/
theorem arcIntFit : ArcsFold.ArcsMJ.ArcIntFit := AuditAR.n82

/-- The uniform fit (the supplemental statement: `CF` fixed before `C_♭` and the data), from the same four
statements. It exists under the `ArcsFold` names only. -/
theorem uniformFit_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsFold.ArcsMJ.UniformFitBody :=
  fun hF hk hf hs => AuditAR.n94 (Eq.mpr AuditRecut.b9 (arcint_inputs hF hk hf hs))

end CheckAR
end

#print axioms CheckAR.arcint_inputs
