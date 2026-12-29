module

public import Predecessors.HughesLow
public import Predecessors.HughesCofB
public import Predecessors.HughesAssembly
public import Predecessors.HughesTypeI
public import Predecessors.HughesRough
public import Predecessors.SWComplete

@[expose] public section

namespace M147Inputs

/-- 对不小于 3 的模数与不小于 10 的高度，目标无零带在临界线右侧。 -/
theorem half_lt_khaleLeft {q : ℕ} {t : ℝ} (hq : 3 ≤ q) (ht : 10 ≤ t) :
    1 / 2 < khaleLeft q t := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hq'
  have ht' : 1 < Real.log t := by
    apply (Real.lt_log_iff_exp_lt (by linarith : 0 < t)).2
    linarith [Real.exp_one_lt_d9]
  have ht'' : 0 < Real.log t := by linarith
  have hll := Real.log_pos ht'
  have h : 2 < 10.5 * Real.log q + 61.5 * Real.log t ^ (2 / 3 : ℝ) *
      Real.log (Real.log t) ^ (1 / 3 : ℝ) :=
    lt_add_of_lt_of_nonneg (by linarith [Real.log_three_gt_d9]) (by positivity)
  unfold khaleLeft
  have hu := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) h
  linarith

/-- 半平面无零定理可直接消去 Khale 输入。该定理在本引理中作为显式前提。 -/
theorem khale_of_half_plane
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    KhalePrimitivePositive := by
  intro d _ χ _ σ t ht hσ hleft
  apply H d χ
  · simpa using (half_lt_khaleLeft (le_max_left 3 d) ht).trans_le hleft
  · right
    intro he
    exact hσ.ne (by simpa using congrArg Complex.re he)

#print axioms half_lt_khaleLeft
#print axioms khale_of_half_plane
end M147Inputs

namespace OpenProblems.QEDM147
open M147Inputs

/-- 由 Hughes 的双线性和估计与粗数估计推出余因子比较，继而得到原题。 -/
theorem claim_of_engine (he : EngineAsm.EngineBody) (hr : Rough.RoughABody) : Claim :=
  Brun.claim_of_cof2 (AuditC2.cofactor2 he AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody hr)

/-- 更明确地分离矩估计、主弧估计与解析输入。 -/
theorem claim_of_engine_parts (hH : EngineHead.HBody) (hm : EngineAsm.MajBodyIn)
    (hf : FordLocal.FiniteHigh) (hk : KhalePrimitivePositive) : Claim := by
  obtain ⟨_,hK,hF,_⟩ := hughes_inputs hf hk
  exact claim_of_engine (AuditEA.n36 hH hm AuditEngineFinal.vin)
    (AuditRoughFinal.roughA hK hF)

#print axioms claim_of_engine
#print axioms claim_of_engine_parts
end OpenProblems.QEDM147
