module

public import Predecessors.ExternalRanges
public import LeanLabBV.PNTPort.PsiChi.Final

@[expose] public section

namespace M147Inputs

theorem sw_unconditional : ArcsMS.SWIK :=
  sw_of_psi LeanLabBV.PNTPort.PsiChi.psiChi_nonprincipal_bound

theorem swSmall_unconditional : SWSmall :=
  swSmall_of_psi LeanLabBV.PNTPort.PsiChi.psiChi_nonprincipal_bound

#print axioms sw_unconditional
#print axioms swSmall_unconditional
/-- 上游余因子定理的四个分析输入，可以从两个明确的估计推出。 -/
theorem hughes_inputs (hf : FordLocal.FiniteHigh) (hk : KhalePrimitivePositive) :
    ArcsZS.FordZeta ∧ ArcsMS.KhaleZF ∧ ArcsMS.FordHurwitz ∧ ArcsMS.SWIK := by
  have h := FordLocal.ford_of_finite_high hf
  exact ⟨fordZeta_of_hurwitz h, khale_of_strip (strip_of_primitive_positive hk), h, sw_unconditional⟩

#print axioms hughes_inputs
end M147Inputs
