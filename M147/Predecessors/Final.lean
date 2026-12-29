module

public import Predecessors.HalfResult
public import New.Reduction.OneSidedBound

@[expose] public section

/-! 由本机 grh-lean 的半平面无零定理推出 QED-M147。 -/

namespace M147Inputs

theorem rightStrip : RightStrip := strip_of_half_plane New.grh

theorem khale_unconditional : ArcsMS.KhaleZF :=
  khale_of_strip (strip_of_primitive_positive (khale_of_half_plane New.grh))

theorem zbody_unconditional : ArcsZS.ZBody :=
  zbody_of_log_bound (strip_log_bound rightStrip)

theorem inverse_unconditional :
    ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, ArcsMSCore.InvLAt A C1 C X0 :=
  inverse_of_log_bound (strip_log_bound rightStrip)

#print axioms rightStrip
#print axioms khale_unconditional
#print axioms zbody_unconditional
#print axioms inverse_unconditional
end M147Inputs

namespace OpenProblems.QEDM147

/-- 对每个固定的模数，最大素因子在可逆剩余类中等分布。 -/
theorem solution : Claim := claim_of_half_plane New.grh

theorem equidistribution (q a : ℕ) (hq : 2 ≤ q) (ha : Nat.Coprime a q) :
    Filter.Tendsto (fun x : ℕ => (countRes q a x : ℝ) / (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds (1 / (Nat.totient q : ℝ))) :=
  solution q a hq ha

theorem mod_four (a : ℕ) (ha : a = 1 ∨ a = 3) :
    Filter.Tendsto (fun x : ℕ => (countRes 4 a x : ℝ) / (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hcop : Nat.Coprime a 4 := by rcases ha with rfl | rfl <;> decide
  have hφ : Nat.totient 4 = 2 := by decide
  simpa only [hφ, Nat.cast_ofNat] using equidistribution 4 a (by decide) hcop

#print DirichletLNonvanishingRightOfHalf
#check New.grh
#print axioms New.grh
#print Claim
#print solution
#check equidistribution
#check mod_four
#print axioms solution
#print axioms equidistribution
#print axioms mod_four
end OpenProblems.QEDM147
