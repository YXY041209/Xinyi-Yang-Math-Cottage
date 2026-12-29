module

public import Determinant.FrozenRows

@[expose] public section

namespace MobiusDeterminant

noncomputable def frozenValue (w : Fin 4 → ℝ → ℝ) (N D : ℕ) (β : ℕ → ℝ) : ℝ := by
  classical
  exact
    let U := Real.sqrt N
    let J := Finset.Icc 1 ⌊U⌋₊
    let α := fun m : ℕ =>
      ∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)
    let W := fun (m r : ℕ) (x : ℝ) =>
      w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    let B := (J.product J).filter (fun mr => mr.2.Coprime N ∧ mr.1.Coprime mr.2)
    ∑ mr ∈ B,
      let m := mr.1
      let r := mr.2
      α m * β r * w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
        ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m r k) -
          (∫ x : ℝ, W m r x)/(r : ℝ))

noncomputable def frozenRow (w : Fin 4 → ℝ → ℝ) (N D r : ℕ) : ℝ := by
  classical
  exact
    let U := Real.sqrt N
    let J := Finset.Icc 1 ⌊U⌋₊
    let W := fun (m : ℕ) (x : ℝ) =>
      w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    ∑ m ∈ J.filter (fun m => r.Coprime N ∧ m.Coprime r),
      (∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)) *
      w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
      ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m k) -
          (∫ x : ℝ, W m x)/(r : ℝ))

theorem frozenValue_bound_iff_rows (w : Fin 4 → ℝ → ℝ) (N D : ℕ) (B : ℝ) :
    (∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) → |frozenValue w N D β| ≤ B) ↔
    ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt N⌋₊, |frozenRow w N D r| ≤ B := by
  exact frozen_bound_iff_rows w N D B

end MobiusDeterminant
