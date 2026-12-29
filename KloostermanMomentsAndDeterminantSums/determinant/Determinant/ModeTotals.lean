module

public import Determinant.DivisorFibers
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.PSeries

@[expose] public section

open Finset

namespace MobiusDeterminant

theorem sum_tau_le_log (T : ℕ) :
    (∑ r ∈ Icc 1 T, (r.divisors.card : ℝ)) ≤ (T : ℝ)*(1+Real.log T) := by
  have h := divisor_fiber_expansion (R := ℝ) T T (fun _ => 1) (fun _ => 1)
  have hf (r : ℕ) (hr : r ∈ Icc 1 T) :
      r.divisors.filter (fun d => d ≤ T) = r.divisors := by
    exact filter_eq_self.mpr (fun d hd => (Nat.le_of_dvd (mem_Icc.mp hr).1
      (Nat.mem_divisors.mp hd).1).trans (mem_Icc.mp hr).2)
  have ha : (∑ r ∈ Icc 1 T, (r.divisors.card : ℝ)) = ∑ d ∈ Icc 1 T, ((T/d : ℕ) : ℝ) := by
    simpa +contextual [hf, Nat.card_Icc] using h
  rw [ha]
  calc
    _ ≤ ∑ d ∈ Icc 1 T, (T : ℝ)*(d : ℝ)⁻¹ := by
      refine sum_le_sum (fun d hd => ?_)
      rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast (mem_Icc.mp hd).1)]
      exact_mod_cast Nat.div_mul_le_self T d
    _ = (T : ℝ)*∑ d ∈ Icc 1 T, (d : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log T)
      (Nat.cast_nonneg _)

/-- Remove the nonzero Poisson modes with an absolute constant independent of the box. -/
theorem absolute_mode_sum : ∃ K : ℝ, 0 < K ∧ ∀ (f : ℤ → ℂ) (B : ℝ), 0 ≤ B → f 0 = 0 →
    (∀ h : ℤ, h ≠ 0 → ‖f h‖ ≤ B/(1+|(h : ℝ)|^2)) → ‖∑' h, f h‖ ≤ K*B := by
  let a := fun h : ℤ => 1/(h : ℝ)^2
  have hs : Summable a := Real.summable_one_div_int_pow.mpr (by decide)
  have ha (h : ℤ) : 0 ≤ a h := by dsimp [a]; positivity
  refine ⟨1+∑' h, a h, by linarith [(show 0 ≤ ∑' h, a h from tsum_nonneg ha)],fun f B hB h0 H => ?_⟩
  have hm (h : ℤ) : ‖f h‖ ≤ B*a h := by
    by_cases hh : h = 0
    · simp [hh,h0,a]
    · apply (H h hh).trans
      have hp : 0 < (h : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hh)
      simp only [a, sq_abs, mul_one_div]
      exact div_le_div_of_nonneg_left hB hp (by linarith)
  have hsB := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun h => norm_nonneg (f h)) hm hsB
  calc
    _ ≤ ∑' h, ‖f h‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' h, B*a h := hn.tsum_le_tsum hm hsB
    _ = B*(∑' h, a h) := tsum_mul_left
    _ ≤ _ := by nlinarith

end MobiusDeterminant
