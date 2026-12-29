module

public import Predecessors.EngineStep
public import Predecessors.HughesMomentAR
public import Predecessors.HughesMajor

@[expose] public section

namespace OpenProblems.QEDM147
open M147Inputs

/-- Hughes 的主弧、矩估计和梅滕斯估计给出双线性和界。 -/
theorem engine_of_analysis (hf : ArcsMS.FordHurwitz) (hk : ArcsMS.KhaleZF) :
    EngineAsm.EngineBody :=
  AuditEA.n36 AuditHeadline.hbody
    (EngAsmCheck.majBodyIn (fordZeta_of_hurwitz hf) hk hf sw_unconditional) AuditEngineFinal.vin

/-- 由两项外部估计推出完整余因子界。 -/
theorem cofactor_of_analysis (hf : ArcsMS.FordHurwitz) (hk : ArcsMS.KhaleZF) :
    Cof2.Cof2Body :=
  AuditC2.cofactor2 (engine_of_analysis hf hk) AuditTypeIFinal.typeIBody
    AuditTypeIFinal.apBody (AuditRoughFinal.roughA hk hf)

/-- 此入口显式保留两项外部估计作为前提。 -/
theorem claim_of_analysis (hf : ArcsMS.FordHurwitz) (hk : ArcsMS.KhaleZF) :
    Claim :=
  Brun.claim_of_cof2 (cofactor_of_analysis hf hk)

theorem claim_of_high_and_primitive
    (hf : FordLocal.FiniteHigh) (hk : KhalePrimitivePositive) : Claim :=
  claim_of_analysis (FordLocal.ford_of_finite_high hf)
    (khale_of_strip (strip_of_primitive_positive hk))

#print axioms engine_of_analysis
#print axioms cofactor_of_analysis
#print axioms claim_of_analysis
#print axioms claim_of_high_and_primitive
#check claim_of_high_and_primitive

end OpenProblems.QEDM147
