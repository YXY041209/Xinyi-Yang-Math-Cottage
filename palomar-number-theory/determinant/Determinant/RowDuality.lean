module

public import Mathlib

@[expose] public section

namespace MobiusDeterminant

/-- Dualizing the unrestricted bounded real weights leaves an exact sum of absolute row errors. -/
theorem bounded_rows_iff {ι : Type*} (J : Finset ι) (E : ι → ℝ) (B : ℝ) :
    (∀ β : ι → ℝ, (∀ r, |β r| ≤ 1) → |∑ r ∈ J, β r * E r| ≤ B) ↔
    ∑ r ∈ J, |E r| ≤ B := by
  classical
  constructor
  · intro h
    let β : ι → ℝ := fun r => if 0 ≤ E r then 1 else -1
    have hb (r : ι) : |β r| ≤ 1 := by unfold β; split <;> norm_num
    have he (r : ι) : β r * E r = |E r| := by
      unfold β
      split
      · rename_i hr; simp [abs_of_nonneg hr]
      · rename_i hr; simp [abs_of_neg (lt_of_not_ge hr)]
    simpa only [he, abs_of_nonneg (Finset.sum_nonneg fun r _ => abs_nonneg (E r))] using h β hb
  · intro h β hb
    calc
      _ ≤ ∑ r ∈ J, |β r * E r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ J, |E r| := Finset.sum_le_sum fun r _ => by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (hb r) (abs_nonneg (E r))
      _ ≤ B := h

end MobiusDeterminant
