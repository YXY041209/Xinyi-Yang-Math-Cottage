module

public import Predecessors.HughesAR
public import Predecessors.HughesDefs
public import Predecessors.HughesMJ
public import Predecessors.HughesMeasure

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 MajProbe
section
/-!
Consistency probe: the folded definitions of `MajFoldDefs` equal the originals by `rfl`; the target
in the original names; the measure input is the closed lemma of Headline; and a fit check of `MajBody`
against the data of the audited `NonVacB`.
-/

namespace MajProbe

theorem m1nu : @ArcsFold.Engine.M1nu = @Engine.M1nu := rfl
theorem cmpnu : @ArcsFold.Engine.cmpNu = @Engine.cmpNu := rfl
theorem hnu : @ArcsFold.EngineEnd.Hnu = @EngineEnd.Hnu := rfl
theorem qmaj : @ArcsFold.EngineHead.QMaj = @EngineHead.QMaj := rfl

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL ArcsMV Complex in
/-- `MajBody` written over the original frozen names (the draft compiled on 2026-11-15). -/
def MajBodyOrig : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)

theorem majBody : ArcsFold.ArcsMJ.MajBody = MajBodyOrig := rfl

/-- The measure input is the lemma proved in Headline. -/
theorem arcMeas : ArcsFold.ArcsMJ.ArcMeas :=
  fun L A0 Y ν hν hL hY => HeadHnu632.measure_M1nu_bound L A0 Y ν hν hL hY

end MajProbe
end


-- 原模块 CheckMJ
section
/-!
Audit of MajArcs: the target, its composition with the audited proofs of the earlier
stages (ArcRed and below, Headline for the measure of the arcs), the same statement over
the original names (through `MajProbe`), and a fit check.
-/
namespace CheckMJ

/-- The target (`MajFoldDefs`) assembled from the constituent declarations. -/
theorem maj : ArcsFold.ArcsMJ.Maj := AuditMJ.n12

example : ArcsFold.ArcsMJ.Maj =
    (ArcsFold.ArcsMJ.ArcIntFit → ArcsFold.ArcsMJ.ArcIntBody → ArcsFold.ArcsMJ.ArcMeas →
      ArcsFold.ArcsMJ.MajBody) := rfl

/-- The pins of step 1 and the positivity of the measure of the arcs. -/
theorem pins : ArcsFold.MajFoldPins.Pins := AuditMJ.n16
theorem arcsNonEmpty : ArcsFold.ArcsMJ.ArcsNonEmpty := AuditMJ.n37

/-- The bound for `Q_Y^{ξ,maj}` (line 1081, end) from Ford's Theorem 1 (both inequalities), Khale's zero-free
region and Iwaniec–Kowalski (5.80), and nothing else. The three hypotheses of `Maj` are discharged by
`CheckAR.arcIntFit` (no input), `CheckAR.arcint_inputs` and the measure lemma of Headline. -/
theorem majBody_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsFold.ArcsMJ.MajBody :=
  fun hF hk hf hs =>
    maj CheckAR.arcIntFit (Eq.mpr AuditRecut.b9 (CheckAR.arcint_inputs hF hk hf hs)) MajProbe.arcMeas

/-- The same over the original frozen names (`EngineHead.QMaj`, `EngineRoot.RootHyp`, `ArcsAL.Adm`). -/
theorem majBodyOrig_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → MajProbe.MajBodyOrig :=
  fun hF hk hf hs => Eq.mp MajProbe.majBody (majBody_inputs hF hk hf hs)

end CheckMJ
end

namespace EngAsmCheck
theorem majBodyIn (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : EngineAsm.MajBodyIn :=
  CheckMJ.majBodyOrig_inputs hF hk hf hs
#print axioms majBodyIn
end EngAsmCheck
