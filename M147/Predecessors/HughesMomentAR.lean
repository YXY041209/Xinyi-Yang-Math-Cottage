module

public import Predecessors.HughesDefs
public import Predecessors.HughesEndpoint
public import Predecessors.HughesEngine1
public import Predecessors.HughesHead2
public import Predecessors.HughesMertens
public import Predecessors.HughesMoment5
public import Predecessors.HughesPair
public import Predecessors.HughesRoot6

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 AuditEngineMoment
section
/-!
Outside audit of EngineDet, part 2: thm:moment for the per-list moments of line 1008.

`AuditMertensFinal.eq_main_bands` bounds `M_R = ⟨u, (A A^*)^R u⟩`. The engine (line 1008) needs the same
bound for `∑_G M_R^{(G)}`, the sum over lists of the per-list moments, which is not `M_R`. Here the chain of
compositions that led to `eq_main_bands` is repeated with Core's `Reg.Root` replaced by
EngineDet's `EngineG.G` (c). Every other step is the closed proof used before.

* `sumG X k R` : `∑_{G list} Re M_R^{(G)}` for the paper's matrix.
* `sumG_nonneg`, `momentG_real` : from `EngineG.G` (b).
* `moment_boundG`, `moment_bound_clean_onlyG`, `moment_finalG` : the three starting inequalities.
* `eq_mainG`, `eq_main_smoothG`, `eq_main_bandsG` : (eq:main) for `sumG`, with the hypotheses of
 `eq_main`, `eq_main_smooth` and `eq_main_bands` respectively, and the same quantifier order.
-/

open Reg Count Dirty Engine
open scoped ContDiff

namespace AuditEngineMoment

/-- `∑_{G list} Re M_R^{(G)}` for the paper's matrix (line 1008). -/
noncomputable def sumG (X : Data) (k : Kern) (R : ℕ) : ℝ :=
  ∑ G ∈ Finset.univ.filter (IsG (setup X)),
    (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re

/-- The hypotheses of `EngineG.G` hold for the paper's matrix, so (a), (b), (c) hold for every family of
bounds. -/
theorem g_paper (X : Data) (k : Kern) (R : ℕ)
    (c : Finset (Fin (setup X).K) → Finset (Fin (setup X).K) → ℝ)
    (hc : ∀ St I, IsBound (MB (setup X) (AuditCompose.AAA X k) St I (X.K * R)) (c St I)) :
    (∀ G : Finset (setup X).S, (momentG (setup X) (AuditCompose.AAA X k) R G).im = 0 ∧
        0 ≤ (momentG (setup X) (AuditCompose.AAA X k) R G).re) ∧
      sumG X k R ≤ (∑ St, ∑ I, c St I) ^ (2 * R) := by
  obtain ⟨-, hb, hcc⟩ := (AuditEngine.g (setup X)).2 (AuditCompose.AAA X k)
    (AuditCompose.linesAgree X k) (AuditCompose.joinedSupport X k) (AuditCompose.vNonneg X)
    (AuditCompose.nuSum X) R c hc
  exact ⟨hb, hcc⟩

theorem moment_boundG (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct Cx cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct) (hCx : 0 ≤ Cx)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hcompF : ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) (X.K * R),
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) t ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hcompBk : ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) (X.K * R),
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) s ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hclean : IsBound (MB (setup X) (AuditCompose.AAA X k) ∅ ∅ (X.K * R)) cClean) :
    0 ≤ sumG X k R ∧ sumG X k R ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) * AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R) ^ (2 * R) := by
  have hdirty := AuditDirty.dirtyNorm X k f v0 ηm ψm L A0 Cc Ct Cx (Good X k) hBand hv0 hV hf hw hη hψ
    (fun s hs => hs.2) hY hL hCt hCx hcc hct (X.K * R) hB heps hcompF hcompBk
  have hg := g_paper X k R
    (fun St I => if St = ∅ ∧ I = ∅ then cClean
      else AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R)
    (by
      intro St I
      split_ifs with h
      · rw [h.1, h.2]
        exact hclean
      · exact hdirty St I h)
  have hroot := hg.2
  rw [AuditCompose.sum_masks] at hroot
  exact ⟨Finset.sum_nonneg (fun G _ => (hg.1 G).2), hroot⟩

theorem moment_bound_clean_onlyG (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hclean : IsBound (MB (setup X) (AuditCompose.AAA X k) ∅ ∅ (X.K * R)) cClean) :
    0 ≤ sumG X k R ∧ sumG X k R ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) *
        AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) R) ^ (2 * R) :=
  moment_boundG X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) cClean R
    hBand hv0 hV hf hw hη hψ hY hL hCt
    (AuditBoxCompose.cx_nonneg X.K v0 Ct Cc hCt (AuditBoxCompose.cc_nonneg k L A0 Cc hY hL hcc))
    hcc hct hB heps
    (fun St I hI t => AuditBox.b2Col X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hI t)
    (fun St I hSt s => AuditBox.b2Row X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hSt s)
    hclean

theorem moment_finalG (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ) (R : ℕ)
    (hcmp : k.cmp = cmpM1 L A0 k.Y) (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (hf : 1 ≤ f) (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) (hrep : Clean.PsiRep k.ψ1 g G0 G1)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1) :
    0 ≤ sumG X k R ∧ sumG X k R ≤
      (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        ((2 ^ X.K) ^ 2 - 1) *
          AuditCompose.Cdirty X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0|
            (BoxB2.CxB2 X.K v0 |T0| (4 * ηm ^ 2 * ψm)) R) ^ (2 * R) :=
  moment_bound_clean_onlyG X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0| _ R
    hBand hv0 hV hf hw hη hψ hY (lt_of_lt_of_le zero_lt_one hL) (abs_nonneg _)
    (AuditCleanCompose.psiComp_bound k L A0 ηm ψm hcmp hη hψ hY hL hA0)
    (AuditCleanCompose.psiComp_support k T0 hY hψs) hB heps
    (AuditCleanCompose.clean_closed X k L A0 f v0 ηm ψm T0 G0 G1 g hcmp hBand hv0 hV hf hw hη hψ hY hL
      hA0 hηs hψs hrep (X.K * R))

/-- **(eq:main) for `∑_G M_R^{(G)}`**, with the hypotheses and quantifier order of
`AuditMainCompose.eq_main`. -/
theorem eq_mainG (K : ℕ) (A0 C θ cY cθ v0 ηm ψm T0 G0 G1 : ℝ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
      (∀ x, T0 < |x| → k.ψ1 x = 0) → Clean.PsiRep k.ψ1 g G0 G1 →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  by_cases hpos : 0 ≤ ψm ∧ 0 ≤ G0 ∧ 0 ≤ G1
  · obtain ⟨hψm, hG0, hG1⟩ := hpos
    obtain ⟨Cmain, L0, hM2⟩ := AuditMain.m2.2 K A0 C θ cY cθ (AuditMainCompose.Cl K v0 ηm ψm T0 G0 G1)
      (AuditMainCompose.Cd K v0 ηm ψm T0) hK hA0 hC hθ0 hθ1 hcY hcθ
      (AuditMainCompose.Cl_nonneg K v0 ηm ψm T0 G0 G1 hv0 hψm hG0 hG1)
      (AuditMainCompose.Cd_nonneg K v0 ηm ψm T0 hψm)
    refine ⟨Cmain, max L0 1, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    have hL0 : L0 ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hexp : (0 : ℝ) ≤ 4 * C * K + 1 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)) zero_le_one
    have hf1 : 1 ≤ f := le_trans (Real.one_le_rpow hL1 hexp) hfL
    obtain ⟨heps, hmain⟩ := hM2 L f k.Y X.J R hL0 hR hRL hq hfL hY hfY hlogY
    have hB : 1 ≤ X.K * R := by
      rw [hXK]
      exact Nat.mul_pos (by omega) (by omega)
    have hmf := moment_finalG X k L A0 f v0 ηm ψm T0 G0 G1 g R hcmp hBand hv0 hV
      hf1 hw hη hψ hY hL1 hA0 hηs hψs hrep hB (by rw [hXK]; exact heps)
    obtain ⟨hnn, hmf⟩ := hmf
    rw [AuditMainCompose.base_eq, hXK] at hmf
    have hnorm : ‖((sumG X k R : ℝ) : ℂ)‖ = sumG X k R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hroot := hmain ((sumG X k R : ℝ) : ℂ) (by rw [hnorm]; exact hmf)
    rw [hnorm] at hroot
    exact ⟨hnn, hroot⟩
  · refine ⟨0, 0, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    exfalso
    apply hpos
    refine ⟨le_trans (abs_nonneg _) (hψ 0),
      le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) hrep.2.2.1, ?_⟩
    have h1 := hrep.2.2.2 1 one_pos
    rw [div_one] at h1
    exact le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) h1

/-- (eq:main) for `∑_G M_R^{(G)}` with ψ₁ a fixed smooth compactly supported function, as
`AuditMainFinal.eq_main_smooth`. -/
theorem eq_main_smoothG (K : ℕ) (A0 C θ cY cθ v0 ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨g, G0, G1, hrep⟩ := AuditMain.m4.2 ψ hs hc
  obtain ⟨ψm, hψm⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨T0, hT0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨Cmain, L0, h⟩ := eq_mainG K A0 C θ cY cθ v0 ηm ψm T0 G0 G1 hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, L0, ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hηs hψ
  have hψb : ∀ x, |k.ψ1 x| ≤ ψm := fun x => by rw [hψ, ← Real.norm_eq_abs]; exact hψm x
  have hψs : ∀ x, T0 < |x| → k.ψ1 x = 0 := by
    intro x hx
    rw [hψ]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hT0 hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith
  have hrep' : Clean.PsiRep k.ψ1 g G0 G1 := by rw [hψ]; exact hrep
  exact h X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψb hηs hψs hrep'

/-- **(eq:main) for `∑_G M_R^{(G)}` on the paper's bands at a fixed `c ≥ 2`**, Mertens proved: the
hypotheses and quantifier order of `AuditMertensFinal.eq_main_bands`. This is what line 1008 takes from
thm:moment. -/
theorem eq_main_bandsG (K : ℕ) (A0 C θ cY cθ ηm c : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hc2 : 2 ≤ c) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨v0, W0, hv0, hW0⟩ := AuditMertensFinal.v1.2.2 c hc2
  obtain ⟨Cmain, L0', h⟩ := eq_main_smoothG K A0 C θ cY cθ v0 ηm ψ hs hc hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, max L0' (max 1 (Real.exp W0)), ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hband hsucc hw hη hηs hψ
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLW : Real.exp W0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have h1e : (1 : ℝ) ≤ 4 * C * K + 1 := by
    have : (0 : ℝ) ≤ 4 * C * K := mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)
    linarith
  have hLf : L ≤ f := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 h1e
    rw [Real.rpow_one] at this
    exact le_trans this hfL
  have hW0f : W0 ≤ Real.log f := by
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
    have h1 : W0 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos W0) hLW
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log hL0 hLf)
  have hw0 : ∀ i, 0 ≤ X.w i := fun i =>
    le_trans (Real.log_nonneg (le_trans hL1 hLf)) (hw i)
  have hsep : ∀ i j, i < j → c * X.w i ≤ X.w j := fun i j hij =>
    (AuditMertensFinal.sep_of_succ X c (by linarith) hw0 hsucc i j hij).le
  have hBand : BandHyp X :=
    ⟨fun i p hp => ⟨((AuditMertensFinal.mem_of_eq X i c (hband i) p).1 hp).1,
        ((AuditMertensFinal.mem_of_eq X i c (hband i) p).1 hp).2.1⟩,
      AuditMertensFinal.disjoint_of_sep X c hband hsep⟩
  have hV : ∀ i, v0 ≤ Vb X i := by
    intro i
    rw [AuditMertensFinal.vb_eq X i c (hband i)]
    exact hW0 _ (le_trans hW0f (hw i))
  exact h X k L f R hXK (le_trans (le_max_left _ _) hL) hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw
    hη hηs hψ

end AuditEngineMoment
end


-- 原模块 AuditMomentAR
section
/-!
Outside audit of Root, part 2: (eq:momentar), the paper lines 1004-1011.

`RootProbe.pointwise` and `RootProbe.momentar` are the top-level audit's composition, written before the stage with
the three inputs as hypotheses. Here the hypotheses are discharged by the closed proofs:
`AuditEngineMoment.eq_main_bandsG` (thm:moment for the per-list moments), `AuditRoot.n12` (target A) and
`AuditRoot.n15` (target R).
-/

open Reg Count Dirty Engine EngineRoot
open scoped ContDiff

namespace RootProbe

/-- `AuditEngineMoment.sumG` is `EngineRoot.sumG` (same body). -/
example (X : Data) (k : Kern) (R : ℕ) :
    EngineRoot.sumG X k R = ∑ G ∈ Finset.univ.filter (IsG (setup X)),
      (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re := rfl

/-- The statement of `AuditEngineMoment.eq_main_bandsG`, copied. -/
def MG : Prop :=
  ∀ (K : ℕ) (A0 C θ cY cθ ηm c : ℝ) (ψ : ℝ → ℝ)
    (_ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (_ : HasCompactSupport ψ)
    (_ : 1 ≤ K) (_ : 0 < A0) (_ : 0 < C) (_ : 0 < θ) (_ : θ < 1) (_ : 0 < cY)
    (_ : 0 < cθ) (_ : 2 ≤ c),
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))

/-- Line 1008: at the engine's parameters, `∑_G M_R^{(G)} ≤ L^{-2RE_0}` at every real root. -/
theorem pointwise (hM : MG) (hA : EngineRoot.A) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (X : Data) (hX : X.K = K0) (k : Kern) (R : ℕ) (Xr : Data)
      (ν : ℤ) (A B T s t0 r : ℝ),
      RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k → X.J = ⌊L ^ κ⌋₊ →
      R = ⌈L ^ (θ + 2 * κ)⌉₊ → IsRootData X ν A B T s t0 r Xr →
      (0 ≤ sumG Xr k R ∧ sumG Xr k R ≤ L ^ (-(2 * (R : ℝ) * E0))) ∧
        Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0)) := by
  have hA0' : 0 < A0 := by linarith
  have hθ1 : θ < 1 := by linarith
  obtain ⟨Cmain, L1, hmain⟩ := hM K0 A0 1 θ cY cθ ηm c ψ hs hcs hK0 hA0' one_pos hθ hθ1 hcY hcθ hc
  obtain ⟨L2, hAr⟩ := hA K0 κ θ A0 E0 Cflat Cmain hK0 hκ hθ hθκ hE0 hA0 hKE hCf
  refine ⟨max L1 (max L2 2), ?_⟩
  intro L hL X hX k R Xr ν A B T s t0 r hyp hJ hR hroot
  have hL1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLtwo : (2 : ℝ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  obtain ⟨⟨hband, hU5, hstart, -, hY1, hfY⟩, -, hlogY, hcmp, hη, hηs, hψ⟩ := hyp
  have hCfpos : 0 < Cflat := by
    have : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    nlinarith
  have hw : ∀ i : Fin X.K, 0 < X.w i := fun i =>
    lt_of_lt_of_le (mul_pos hCfpos hlogL) (hstart i)
  obtain ⟨hR1, hRL, hq, hfL, hbound, hexp⟩ := hAr L hL2 X.J R (L ^ Cflat) hJ hR le_rfl
  have hfdef : L ^ Cflat = Real.exp (Cflat * Real.log L) := by
    rw [Real.rpow_def_of_pos hLpos, mul_comm]
  have hfle : L ^ Cflat ≤ cY * k.Y := by
    refine le_trans ?_ hfY
    rw [hfdef]
    exact Real.exp_le_exp.2 (hstart _)
  have hlogf : ∀ i : Fin X.K, Real.log (L ^ Cflat) ≤ X.w i := by
    intro i
    rw [hfdef, Real.log_exp]
    exact hstart i
  have hsucc : ∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j := by
    intro i j hij
    have h8 := hU5 i j hij
    have hwi := hw i
    nlinarith
  obtain ⟨Z, W, -, rfl⟩ := hroot
  obtain ⟨hS0, hS⟩ := hmain ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k L (L ^ Cflat) R hX hL1 hR1 hRL hq
    hfL hY1 hfle hlogY hcmp hband hsucc hlogf hη hηs hψ
  refine ⟨⟨hS0, ?_⟩, hexp⟩
  have hSle := le_trans hS hbound
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  set S := sumG ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k R with hSdef
  have h1 : S = (S ^ ((1 : ℝ) / (2 * R))) ^ ((2 : ℝ) * R) := by
    rw [← Real.rpow_mul hS0]
    have : (1 : ℝ) / (2 * R) * (2 * R) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [h1]
  have h2 : (L ^ (-E0)) ^ ((2 : ℝ) * R) = L ^ (-(2 * (R : ℝ) * E0)) := by
    rw [← Real.rpow_mul hLpos.le]
    congr 1
    ring
  rw [← h2]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hSle (by positivity)

/-- (eq:momentar), up to the volume of the box. -/
theorem momentar (hM : MG) (hA : EngineRoot.A) (hR : EngineRoot.R) (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hψm : ∀ x, |ψ x| ≤ ψm) (hT0 : ∀ x, T0 < |x| → ψ x = 0)
    (hν : ν ≠ 0) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ → R = ⌈Real.log x ^ (θ + 2 * κ)⌉₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A * B * ((MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1) *
            Real.log x ^ (-(2 * (R : ℝ) * E0)) := by
  have hA0' : (1 : ℝ) ≤ A0 := by linarith
  have hCfpos : 0 < Cflat := by
    have : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    nlinarith
  obtain ⟨Cpos0, hRr⟩ := hR ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ hν hc hκ hθ hθκ hA0' hCfpos hcY hcθ
    hψm hT0
  obtain ⟨L0, hpt⟩ := pointwise hM hA K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψ hs hcs hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ
  refine ⟨Cpos0, fun Cpos hCpos => ?_⟩
  obtain ⟨x0, hx0⟩ := hRr Cpos hCpos
  refine ⟨max x0 (max (Real.exp L0) 3), ?_⟩
  intro x hx X hX k A B R Xf hyp hJ hRd hAx hBx hfam
  have hxx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp L0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL0 : L0 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L0) hxe
    rwa [Real.log_exp] at this
  have hRle : (R : ℝ) ≤ Real.log x ^ (θ + 2 * κ) + 1 := by
    rw [hRd]
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg (Real.log_nonneg hx1) _)).le
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hR1 : 1 ≤ R := by
    rw [hRd]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos _)).ne'
  obtain ⟨-, hnorm⟩ := hx0 x hxx0 X hX k A B R Xf hyp hR1 hRle hAx hBx hfam
  set Lr := Real.log x ^ (-(2 * (R : ℝ) * E0)) with hLr
  have hApos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hAx
  have hBpos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hBx
  have hvol : MeasureTheory.volume rootBox < ⊤ := by
    refine lt_of_le_of_lt (MeasureTheory.measure_mono (t := Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Icc 0 1) ?_)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
    exact Set.prod_mono subset_rfl (Set.prod_mono subset_rfl Set.Ico_subset_Icc_self)
  have hptw : ∀ p ∈ rootBox, ‖sumG (Xf p.1 p.2.1 p.2.2) k R‖ ≤ Lr := by
    rintro ⟨s, t0, r⟩ ⟨hs', ht', hr'⟩
    obtain ⟨⟨h0, h1⟩, -⟩ := hpt (Real.log x) hL0 X hX k R _ ν A B _ s t0 r hyp hJ hRd
      (hfam s t0 r hs'.1 hs'.2 ht'.1 ht'.2 hr'.1 hr'.2)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hI := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol hptw
  have hxexp : x ^ (-(1 / 4000 : ℝ)) ≤ Lr := by
    obtain ⟨Z, W, hZ, hXr⟩ := hfam 1 1 0 le_rfl (by norm_num) le_rfl (by norm_num) le_rfl one_pos
    have := (hpt (Real.log x) hL0 X hX k R _ ν A B _ 1 1 0 hyp hJ hRd ⟨Z, W, hZ, hXr⟩).2
    rwa [Real.exp_log hxpos] at this
  have hpi : 0 < Real.pi ^ 2 / 6 := by positivity
  set I := ∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k R with hIdef
  have hcI : ‖((A * B / (Real.pi ^ 2 / 6) * I : ℝ) : ℂ)‖ ≤
      A * B / (Real.pi ^ 2 / 6) * (Lr * MeasureTheory.volume.real rootBox) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have htri := norm_sub_norm_le (momentA X k (Real.log x) A0 ν A B R)
    ((A * B / (Real.pi ^ 2 / 6) * I : ℝ) : ℂ)
  have hABx : A * B * x ^ (-(1 / 4000 : ℝ)) ≤ A * B * Lr :=
    mul_le_mul_of_nonneg_left hxexp (by positivity)
  have : ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
      A * B / (Real.pi ^ 2 / 6) * (Lr * MeasureTheory.volume.real rootBox) + A * B * Lr := by
    linarith
  refine le_trans this (le_of_eq ?_)
  simp only [MeasureTheory.measureReal_def]
  field_simp

end RootProbe

namespace AuditMomentAR

theorem mg : RootProbe.MG := AuditEngineMoment.eq_main_bandsG

/-- Line 1008 at every real root, with no hypothesis left. -/
theorem pointwise : type_of% (RootProbe.pointwise mg AuditRoot.n12) :=
  RootProbe.pointwise mg AuditRoot.n12

/-- (eq:momentar), up to the volume of the box, with no hypothesis left. -/
theorem momentar : type_of% (RootProbe.momentar mg AuditRoot.n12 AuditRoot.n15) :=
  RootProbe.momentar mg AuditRoot.n12 AuditRoot.n15

end AuditMomentAR
end


-- 原模块 AuditPairInputs
section
/-!
Outside audit, bridge to Pairing: the closed inputs of that stage, from the audited proofs.
`EnginePair.Inputs = Engine.H ∧ EngineRoot.Z ∧ EngineRoot.EmptyWindow461 ∧ EnginePair.MomentAR`.
-/
namespace AuditPairInputs

theorem momentAR : EnginePair.MomentAR := AuditMomentAR.momentar

theorem inputs : EnginePair.Inputs :=
  ⟨AuditEngine.h, AuditRoot.n10, AuditRoot.n20, momentAR⟩

end AuditPairInputs
end


-- 原模块 PairProbeK
section
/-! The top-level audit's composition of the operator bound, written before Pairing (pair_terms_probe.lean.txt, lines 281-353, unchanged except that the `example` about RootProbe.momentar is dropped). -/

open Reg Count Dirty Engine EngineRoot
open scoped ContDiff

namespace PairProbe
open EnginePair

/-- The operator bound: P, G and E give `⟨f, 𝒦 f⟩_*` for every bounded `f`. -/
theorem kbound (hI : Inputs) (hP : EnginePair.P) (hG : EnginePair.G) (hE : EngineRoot.E)
    (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hψm : ∀ x, |ψ x| ≤ ψm) (hT0 : ∀ x, T0 < |x| → ψ x = 0)
    (hν : ν ≠ 0) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
  have hA0' : (1 : ℝ) ≤ A0 := by linarith
  have hK0r : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hCf' : 30 * κ * (K0 : ℝ) + 1 ≤ Cflat := by nlinarith
  obtain ⟨Cp, x1, hp⟩ := hP hI ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ hθκ
    hE0 hA0 hKE hCf hcY hcθ
  obtain ⟨Ce, x2, he⟩ := hE ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ hν hc hκ hθ hθκ hA0' hCf' hcY hcθ
    hψm hT0
  refine ⟨max |Cp| (2 * |Ce|), max (max x1 x2) 3, fun x hx X hX k A B S f hH hJ hAl hBl hAu hf => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hAB : 0 ≤ A * B :=
    mul_nonneg (le_trans (Real.rpow_nonneg hx0.le _) hAl) (le_trans (Real.rpow_nonneg hx0.le _) hBl)
  have h1 := hp x hx1 X hX k A B S f hH hJ hAl hBl hAu hf
  have h2 := hG X k (Real.log x) A0 ν A B S f hf
  obtain ⟨h3, h4⟩ := he x hx2 X hX k A B hH hAl hBl
  have hBF : 0 ≤ BFirst K0 hK0 X hX := by unfold BFirst; exact (Real.exp_pos _).le
  have ha0 : 0 ≤ Real.log x ^ (-E0) := Real.rpow_nonneg hl _
  have hb0 : 0 ≤ Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hl _) (Real.rpow_nonneg hBF _)) (Real.rpow_nonneg hx0.le _)
  generalize Real.log x ^ (-E0) = a at *
  generalize Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)) = b at *
  generalize edgeMass X k ν A B (kNuRaw X k ν A B) = e1 at *
  generalize edgeMass X k ν A B (kNuComp X k (Real.log x) A0 ν A B) = e2 at *
  generalize pairStar X (KK X k (Real.log x) A0 ν A B) f = pk at *
  generalize pairStar X (AAnu X k (Real.log x) A0 ν A B) f = pa at *
  have hS : 0 ≤ S ^ 2 := sq_nonneg S
  have hm1 : |Cp| ≤ max |Cp| (2 * |Ce|) := le_max_left _ _
  have hm2 : 2 * |Ce| ≤ max |Cp| (2 * |Ce|) := le_max_right _ _
  generalize max |Cp| (2 * |Ce|) = m at *
  have t1 : ‖pk‖ ≤ ‖pa‖ + ‖pk - pa‖ := by
    have := norm_add_le pa (pk - pa); simpa using this
  have u1 : Cp * (A * B) * S ^ 2 * a ≤ m * (A * B) * S ^ 2 * a := by
    have : Cp ≤ m := le_trans (le_abs_self _) hm1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hAB) hS) ha0
  have u2 : Ce * (A * B) * b ≤ |Ce| * (A * B) * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hAB) hb0
  have u3 : S ^ 2 * (e1 + e2) ≤ m * (A * B) * S ^ 2 * b := by
    have h5 : e1 + e2 ≤ 2 * |Ce| * (A * B) * b := by linarith
    have h6 : 2 * |Ce| * (A * B) * b ≤ m * (A * B) * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hAB) hb0
    calc S ^ 2 * (e1 + e2) ≤ S ^ 2 * (m * (A * B) * b) := mul_le_mul_of_nonneg_left (le_trans h5 h6) hS
      _ = m * (A * B) * S ^ 2 * b := by ring
  calc ‖pk‖ ≤ ‖pa‖ + ‖pk - pa‖ := t1
    _ ≤ m * (A * B) * S ^ 2 * a + m * (A * B) * S ^ 2 * b := by linarith
    _ = m * (A * B) * S ^ 2 * (a + b) := by ring

end PairProbe
end


-- 原模块 AuditOperator
section
/-!
Outside audit of Pairing, part 2: the operator bound for `𝒦` on bounded functions.
`PairProbe.kbound` takes Inputs, P, G, E as hypotheses; here they are the audited proofs.
-/

open Reg Count Dirty Engine EngineRoot EnginePair

namespace AuditOperator

/-- (eq:pairing) for every bounded `f`, with no hypothesis left. -/
theorem pbody : EnginePair.PBody := AuditPair.n19 AuditPairInputs.inputs

/-- The operator bound, written out: `|⟨f, 𝒦 f⟩_*| ≤ Ck A B S² (L^(-E0) + L^(3A0) f^(-1/3) + x^(-1/4000))`. -/
def KBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

theorem kbound : KBound :=
  PairProbe.kbound AuditPairInputs.inputs AuditPair.n19 AuditPair.n17 AuditRoot.n16

end AuditOperator
end


-- 原模块 AuditEndpoint
section
/-!
Composition of the outside audits: the closed inputs of Endpoint from the audited operator bound,
and the operator headline with no hypothesis left.
-/
namespace AuditEndpoint

theorem inputs : EngineEnd.Inputs := ⟨AuditOperator.kbound, AuditPair.n32⟩
theorem bij : EngineEnd.Bij := AuditEnd.n28
theorem w : EngineEnd.W := AuditEnd.n34
theorem obody : EngineEnd.OBody := AuditEnd.n37 inputs

end AuditEndpoint
end


-- 原模块 AuditHeadline
section
/-!
Composition of the outside audits: the headline of Headline with no hypothesis left.

* `inputs`: `EngineHead.Inputs` from the audited operator headline (`AuditEndpoint.obody`) and weights (`w`).
* `hbody`: `EngineHead.HBody` (line 1037 of the paper with the standing lower bound `v0 ≤ V_i`).
* `headline`: the same bound with `v0` removed. Under `RootHyp` the bands are the paper's
 `P_i = {e^{w_i} < p ≤ e^{c w_i}}` with `w_i ≥ Cflat log L`, so the audited Mertens lower bound V1 at `c`
 gives `v0 ≤ V_i` once `Cflat log log x ≥ W0`.
-/

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

namespace AuditHeadline

theorem inputs : EngineHead.Inputs := ⟨AuditEndpoint.obody, AuditEndpoint.w⟩

theorem split : EngineHead.Split := AuditHead.n24

theorem hbody : EngineHead.HBody := AuditHead.n26 inputs

theorem headline :
    ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0 + 3) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
              x ^ (-(1 / 4000 : ℝ)))) := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψ hψc hψm hψT hψ1 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ
  obtain ⟨_, _, hV1⟩ := AuditMertensFinal.v1
  obtain ⟨v0, W0, hv0, hV⟩ := hV1 c hc
  obtain ⟨Ch, x0, h⟩ := hbody ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν
    hc hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0
  have hCf0 : 0 < Cflat := by nlinarith
  refine ⟨Ch, max x0 (Real.exp (Real.exp (W0 / Cflat))), ?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hR hJ
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : Real.exp (Real.exp (W0 / Cflat)) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
  have hL : Real.exp (W0 / Cflat) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hx1
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLL : W0 / Cflat ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hW : W0 ≤ Cflat * Real.log (Real.log x) := by
    rw [div_le_iff₀ hCf0] at hLL; linarith
  refine h x hx0 X hX k M N Sa Sb ξ α β hR hJ ?_
  intro i
  obtain ⟨⟨hband, _, hflat, _⟩, _⟩ := hR
  rw [AuditMertensFinal.vb_eq X i c (hband i)]
  exact hV _ (le_trans hW (hflat i))

end AuditHeadline
end

#print axioms AuditHeadline.hbody
