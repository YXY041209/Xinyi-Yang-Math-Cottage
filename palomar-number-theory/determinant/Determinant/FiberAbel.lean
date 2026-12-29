module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace MobiusDeterminant

/-- Abel's inequality with a single endpoint and the exact discrete variation.
The coefficient and the weight may both be complex. The prefix of length zero is included. -/
theorem fiber_abel_variation (A B : ℕ → ℂ) (L : ℕ) {H : ℝ}
    (hprefix : ∀ t ≤ L, ‖∑ i ∈ range t, A i‖ ≤ H) :
    ‖∑ i ∈ range L, A i * B i‖ ≤
      H * (‖B (L-1)‖ + ∑ i ∈ range (L-1), ‖B (i+1)-B i‖) := by
  rw [show (∑ i ∈ range L, A i * B i) =
      (∑ i ∈ range L, A i) * B (L-1) -
        ∑ i ∈ range (L-1), (∑ j ∈ range (i+1), A j) * (B (i+1)-B i) by
    simpa only [smul_eq_mul] using Finset.sum_range_by_parts' A B L]
  apply (norm_sub_le _ _).trans
  rw [mul_add, Finset.mul_sum, norm_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hprefix L le_rfl) (norm_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    have h := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (hprefix (i+1) (by omega)) (norm_nonneg _)

/-- The natural-index sampling mesh used for a fixed divisor in TH-8006.
Only derivative estimates at points of a convex set containing the grid are needed. -/
theorem fiber_abel_smooth_grid (A : ℕ → ℂ) (F : ℝ → ℂ)
    (M L d : ℕ) {U H C : ℝ} (hU : 0 < U) {s : Set ℝ} (hs : Convex ℝ s)
    (hF : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hderiv : ∀ x ∈ s, ‖deriv F x‖ ≤ C)
    (hmesh : ∀ i ≤ L-1, (((d*(M+i) : ℕ) : ℝ)/U) ∈ s)
    (hprefix : ∀ t ≤ L, ‖∑ l ∈ Ico M (M+t), A l‖ ≤ H) :
    ‖∑ l ∈ Ico M (M+L), A l * F (((d*l : ℕ) : ℝ)/U)‖ ≤
      H * (‖F (((d*(M+(L-1)) : ℕ) : ℝ)/U)‖ +
        C * (((L-1 : ℕ) : ℝ) * ((d : ℝ)/U))) := by
  let x := fun i : ℕ => ((d*(M+i) : ℕ) : ℝ)/U
  have hpre (t : ℕ) (ht : t ≤ L) : ‖∑ i ∈ range t, A (M+i)‖ ≤ H := by
    simpa only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] using hprefix t ht
  have hH : 0 ≤ H := by simpa using hpre 0 (Nat.zero_le L)
  have hstep (i : ℕ) (hi : i ∈ range (L-1)) :
      ‖F (x (i+1))-F (x i)‖ ≤ C*((d : ℝ)/U) := by
    have hlt := mem_range.mp hi
    have hb := hs.norm_image_sub_le_of_norm_deriv_le hF hderiv
      (hmesh i (by omega)) (hmesh (i+1) (by omega))
    have heq : x (i+1)-x i = (d : ℝ)/U := by dsimp [x]; push_cast; ring
    change ‖F (x (i+1))-F (x i)‖ ≤ C * ‖x (i+1)-x i‖ at hb
    rwa [heq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hU.le)] at hb
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  apply (fiber_abel_variation (fun i => A (M+i)) (fun i => F (x i)) L hpre).trans
  apply mul_le_mul_of_nonneg_left _ hH
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i ∈ range (L-1), C * ((d : ℝ)/U) := sum_le_sum hstep
    _ = _ := by simp; ring

/-- The same bound with an arbitrary arithmetic mask (e.g. coprimality).
For an interval of physical width at most one, only the endpoint and first derivative remain. -/
theorem fiber_abel_filtered_unit_window (A : ℕ → ℂ) (F : ℝ → ℂ)
    (keep : ℕ → Prop) [DecidablePred keep] (M L d : ℕ) {U H C V : ℝ} (hU : 0 < U)
    (hC : 0 ≤ C) {s : Set ℝ} (hs : Convex ℝ s)
    (hF : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hderiv : ∀ x ∈ s, ‖deriv F x‖ ≤ C)
    (hmesh : ∀ i ≤ L-1, (((d*(M+i) : ℕ) : ℝ)/U) ∈ s)
    (hend : ‖F (((d*(M+(L-1)) : ℕ) : ℝ)/U)‖ ≤ V)
    (hwidth : ((L-1 : ℕ) : ℝ)*((d : ℝ)/U) ≤ 1)
    (hprefix : ∀ t ≤ L, ‖∑ l ∈ (Ico M (M+t)).filter keep, A l‖ ≤ H) :
    ‖∑ l ∈ (Ico M (M+L)).filter keep, A l * F (((d*l : ℕ) : ℝ)/U)‖ ≤ H*(V+C) := by
  classical
  let c := fun l : ℕ => if keep l then A l else 0
  have hpre (t : ℕ) (ht : t ≤ L) : ‖∑ l ∈ Ico M (M+t), c l‖ ≤ H := by
    simpa only [sum_filter, c] using hprefix t ht
  have hH : 0 ≤ H := by simpa using hpre 0 (Nat.zero_le L)
  have h := fiber_abel_smooth_grid c F M L d hU hs hF hderiv hmesh hpre
  have heq : (∑ l ∈ (Ico M (M+L)).filter keep, A l * F (((d*l : ℕ) : ℝ)/U)) =
      ∑ l ∈ Ico M (M+L), c l * F (((d*l : ℕ) : ℝ)/U) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases hl : keep l <;> simp [c,hl]
  rw [heq]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hH
  apply add_le_add hend
  simpa using mul_le_mul_of_nonneg_left hwidth hC


end MobiusDeterminant
