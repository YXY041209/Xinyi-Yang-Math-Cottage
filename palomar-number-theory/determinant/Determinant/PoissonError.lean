module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries

@[expose] public section

open Real MeasureTheory Asymptotics Filter
open scoped FourierTransform SchwartzMap Real

namespace MobiusDeterminant

/-- Shifted Poisson summation with the exact integral removed. -/
theorem shifted_poisson_error (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∑' n : ℤ, f (x+n)) - (∫ t : ℝ, f t) =
    ∑' h : ℤ, if h = 0 then 0 else 𝓕 f h * fourier h (x : UnitAddCircle) := by
  let a : ℤ → ℂ := fun h => 𝓕 f h * fourier h (x : UnitAddCircle)
  have hF : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hs : Summable a := by
    apply Summable.of_norm
    simpa only [a, norm_mul, fourier_apply, Circle.norm_coe, mul_one] using hF.norm
  have hz : a 0 = ∫ t : ℝ, f t := by
    simp [a, SchwartzMap.fourier_coe, Real.fourier_eq]
  have he := (hasSum_ite_sub_hasSum hs.hasSum (0 : ℤ)).tsum_eq
  rw [f.tsum_eq_tsum_fourier]
  simpa only [hz, a] using he.symm

end MobiusDeterminant
