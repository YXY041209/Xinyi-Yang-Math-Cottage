module

public import Determinant.RowDuality

@[expose] public section

namespace MobiusDeterminant

/-- Group a filtered product in the second coordinate, retaining its whole first-coordinate fiber. -/
theorem weighted_pairs_by_row (J : Finset ℕ) (good : ℕ → ℕ → Prop) [DecidableRel good]
    (entry : ℕ → ℕ → ℝ) (β : ℕ → ℝ) :
    (∑ mr ∈ (J.product J).filter (fun mr => good mr.1 mr.2), β mr.2 * entry mr.1 mr.2) =
      ∑ r ∈ J, β r * ∑ m ∈ J.filter (fun m => good m r), entry m r := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ r ∈ J, ∑ m ∈ J, (if good m r then β r * entry m r else 0) :=
      Finset.sum_product_right J J
        (fun mr : ℕ × ℕ => if good mr.1 mr.2 then β mr.2 * entry mr.1 mr.2 else 0)
    _ = _ := ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : good m r <;> simp [h]

/-- Exact row reduction for the frozen Möbius determinant expression, for any budget. -/
theorem frozen_bound_iff_rows (w : Fin 4 → ℝ → ℝ) (N D : ℕ) (budget : ℝ) :
    let U := Real.sqrt N
    let J := Finset.Icc 1 ⌊U⌋₊
    let α := fun m : ℕ =>
      ∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)
    let W := fun (m r : ℕ) (x : ℝ) =>
      w 2 (x / U) * w 3 (((N : ℝ) - (m : ℝ) * x) / ((r : ℝ) * U))
    let B := (J.product J).filter (fun mr => mr.2.Coprime N ∧ mr.1.Coprime mr.2)
    let discrepancy := fun m r : ℕ =>
      (∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m r k) -
        (∫ x : ℝ, W m r x) / (r : ℝ)
    let E := fun r : ℕ =>
      ∑ m ∈ J.filter (fun m => r.Coprime N ∧ m.Coprime r),
        α m * w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) * discrepancy m r
    (∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |∑ mr ∈ B,
        α mr.1 * β mr.2 * w 0 ((mr.1 : ℝ)/U) * w 1 ((mr.2 : ℝ)/U) *
          discrepancy mr.1 mr.2| ≤ budget) ↔ ∑ r ∈ J, |E r| ≤ budget := by
  classical
  intro U J α W B discrepancy E
  rw [← bounded_rows_iff J E budget]
  have regroup (β : ℕ → ℝ) :
      (∑ mr ∈ B,
        α mr.1 * β mr.2 * w 0 ((mr.1 : ℝ)/U) * w 1 ((mr.2 : ℝ)/U) *
          discrepancy mr.1 mr.2) = ∑ r ∈ J, β r * E r := by
    calc
      _ = ∑ mr ∈ B, β mr.2 *
          (α mr.1 * w 0 ((mr.1 : ℝ)/U) * w 1 ((mr.2 : ℝ)/U) * discrepancy mr.1 mr.2) :=
        Finset.sum_congr rfl fun mr _ => by ring
      _ = _ := weighted_pairs_by_row J (fun m r => r.Coprime N ∧ m.Coprime r)
        (fun m r => α m * w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) * discrepancy m r) β
  simp only [regroup]

end MobiusDeterminant
