module

public import Predecessors.Conclusion

@[expose] public section

/-
改编自 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Hughes v1.0.0 的 Roots748、MsttAssembly750、CheckAL、CheckAR、CheckMJ。
Apache-2.0，许可全文见 LICENSE。
本地改动为直接从统一逆 L 函数估计装配 MuPNT 和 MsttBody，
再以 ZBody 和本地已证的 SWIK 得到主弧估计，接回 M147 的结论。
-/

namespace OpenProblems.QEDM147

open ArcsMS ArcsMSCore

/-- 在模数为 1 的情形，逆 L 函数估计与 ζ 在低高度盒子上的界给出莫比乌斯和估计。 -/
theorem muPNT_of_invL
    (hi : ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, InvLAt A C1 C X0) : MuPNT := by
  intro A hA
  obtain ⟨C1, C, X0, H⟩ := hi A hA
  obtain ⟨K, X1, hb⟩ := AuditMS.n79 A (max C1 0) (max C 1) (max X0 3) hA (le_max_right _ _)
    (le_trans zero_le_one (le_max_right _ _)) (Roots748.invLAt_pos H) AuditMS.n81
  exact AuditMS.n77 A K X1 hA hb

/-- 以高度 T₁ 分开使用小高度莫比乌斯和估计与围道平移估计，再作分部求和。 -/
theorem msttBody_of_invL
    (hi : ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, InvLAt A C1 C X0) : MsttBody := by
  intro α A hα hα1 hA
  obtain ⟨C1, C, X0, HI⟩ := hi A hA
  obtain ⟨KC, XC, HC⟩ := AuditMS.n68 A α (max C1 0) (max C 1) (max X0 3)
    hA hα hα1 (le_max_right _ _) (le_trans zero_le_one (le_max_right _ _))
    (Roots748.invLAt_pos HI)
  obtain ⟨KS, XS, HS⟩ :=
    AuditMS.n72 M147Inputs.sw_unconditional (muPNT_of_invL hi) A α
      (2 * A + max C1 0 + 2) hA hα hα1 (by positivity)
  let K : ℝ := max (max KC KS) 0
  refine ⟨3 * K, max (max XC XS) (max 3 (Real.exp (Real.log 2 / α))), ?_⟩
  intro X hX q χ hq0 hq t ht a b ha hb
  have hXC : XC ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hXS : XS ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX
  have hXe : Real.exp (Real.log 2 / α) ≤ X :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX
  have hXp : 0 < X := by linarith
  have hN : (2 : ℝ) ≤ X ^ α := by
    rw [Real.rpow_def_of_pos hXp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log X * α) := Real.exp_le_exp.mpr (by
        have hl := Real.log_le_log (Real.exp_pos _) hXe
        rw [Real.log_exp] at hl
        have := (div_le_iff₀ hα).mp hl
        nlinarith)
  have hE : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKC : KC ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKS : KS ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hpref : ∀ u : ℝ, X ^ α / 2 ≤ u → u ≤ 2 * X ^ α →
      ‖pre χ t u‖ ≤ K * u * Real.log X ^ (-A) := by
    intro u hu hu2
    have hu0 : 0 ≤ u := by linarith
    rcases le_or_gt |t| (T1p A (max C1 0) X) with hsmall | hlarge
    · exact (HS X hXS q χ hq0 hq t hsmall u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKS hu0) hE)
    · have : NeZero q := ⟨by omega⟩
      exact (HC X hXC q χ hq t hlarge ht u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hu0) hE)
  have H := AuditMS.n70 q χ t (X ^ α) K (Real.log X ^ (-A)) hN hK0 hE hpref a b ha hb
  have heq : (X ^ α) ^ (1 / 2 : ℝ) = X ^ (α / 2) := by
    rw [← Real.rpow_mul hXp.le]
    congr 1
    ring
  simpa only [heq, mul_assoc] using H

/-- 统一逆 L 函数估计给出 Mellin 估计，由此与 ZBody 合成主弧界。 -/
theorem majBody_of_zbody_invL (hz : ArcsZS.ZBody)
    (hi : ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, InvLAt A C1 C X0) : EngineAsm.MajBodyIn := by
  have hMellin := AuditMS.n9 (msttBody_of_invL hi)
  have hL2 := AuditAL.n10 hz AuditArcs.s2body hMellin AuditMV.n4
  have hInt := CheckAR.arcInt CheckAL.mvmaj (CheckAR.arcL2B hL2)
  exact Eq.mp MajProbe.majBody
    (CheckMJ.maj CheckAR.arcIntFit (Eq.mpr AuditRecut.b9 hInt) MajProbe.arcMeas)

/-- 从 ZBody 与统一逆 L 函数估计推出 M147。 -/
theorem claim_of_zbody_invL (hz : ArcsZS.ZBody)
    (hi : ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, ArcsMSCore.InvLAt A C1 C X0) : Claim :=
  claim_of_engine
    (AuditEA.n36 AuditHeadline.hbody (majBody_of_zbody_invL hz hi) AuditEngineFinal.vin)
    (AuditRO.n7 (muPNT_of_invL hi))

#print axioms muPNT_of_invL
#print axioms msttBody_of_invL
#print axioms majBody_of_zbody_invL
#print axioms claim_of_zbody_invL

end OpenProblems.QEDM147
