module

public import Predecessors.HalfLog
public import Predecessors.HalfInverse
public import Predecessors.HalfZetaApply
public import Predecessors.HalfAssembly

@[expose] public section

namespace OpenProblems.QEDM147
open M147Inputs

/-- 一个固定的无零带足以推出原题，免去 Ford 与 Khale 的显式常数。 -/
theorem claim_of_right_strip (H : RightStrip) : Claim :=
  claim_of_zbody_invL (zbody_of_log_bound (strip_log_bound H))
    (inverse_of_log_bound (strip_log_bound H))

/-- 直接使用 Dirichlet L 函数的半平面无零表述。 -/
theorem claim_of_half_plane
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    Claim :=
  claim_of_right_strip (strip_of_half_plane H)

#print axioms claim_of_right_strip
#print axioms claim_of_half_plane
#print RightStrip
#check claim_of_right_strip
#check claim_of_half_plane
end OpenProblems.QEDM147
