module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace MobiusDeterminant

noncomputable def detSample (X : ℕ) (f : ℕ → ℂ) : EuclideanSpace ℂ (Fin X) :=
  WithLp.toLp 2 (fun i => f i.val)

theorem detSample_sq (X : ℕ) (f : ℕ → ℂ) :
    ‖detSample X f‖^2 = ∑ n ∈ range X, ‖f n‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fin.sum_univ_eq_sum_range (fun n => ‖f n‖^2) X

theorem detSample_dominate (X : ℕ) (f g : ℕ → ℂ) {W : ℝ} (hw : 0≤W)
    (H : ∀ n<X, ‖f n‖≤W*‖g n‖) : ‖detSample X f‖≤W*‖detSample X g‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [detSample_sq,mul_pow,detSample_sq,mul_sum]
  apply sum_le_sum
  intro n hn
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (H n (mem_range.mp hn)) 2

theorem detSample_sum {ι : Type*} (X : ℕ) (S : Finset ι) (f : ι → ℕ → ℂ) :
    detSample X (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, detSample X (f i) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin X => ℂ)).injective
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply]
  rfl

theorem detSample_hasSum {ι : Type*} (X : ℕ) (f : ι → ℕ → ℂ) (g : ℕ → ℂ)
    (H : ∀ n<X, HasSum (fun i => f i n) (g n)) : HasSum (fun i => detSample X (f i)) (detSample X g) := by
  have hs : HasSum (fun i (n : Fin X) => f i n) (fun n : Fin X => g n) :=
    Pi.hasSum.mpr (fun n => H n n.isLt)
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin X => ℂ)).symm.toContinuousLinearMap.hasSum hs

end MobiusDeterminant
