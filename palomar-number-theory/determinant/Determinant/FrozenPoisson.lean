module

public import Determinant.ProgressionSamples
public import Determinant.WindowPoisson

@[expose] public section

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace MobiusDeterminant

/-- The precise finite-sample error in TH-8006 is the sum of the nonzero Fourier modes,
with the Bézout shift and the scaled transform dictated by its modulus. -/
theorem frozen_poisson_error {f g : ℝ → ℝ}
    (hf : ∀ j : ℕ, ContDiff ℝ j f) (hg : ∀ j : ℕ, ContDiff ℝ j g)
    (sf : Function.support f ⊆ Set.Icc (1/4 : ℝ) 1)
    (sg : Function.support g ⊆ Set.Icc (1/4 : ℝ) 1)
    {U : ℝ} {m r N : ℕ} (hU : 0 < U) (hr : 0 < r) (hm : m.Coprime r) :
    let W := fun x : ℝ => f (x/U) * g (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    let a : ℤ := Nat.gcdA m r * N
    ∃ F : 𝓢(ℝ, ℂ), (∀ t, F t = (W ((r : ℝ)*t) : ℂ)) ∧
      (((∑ k ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) -
         (∫ x : ℝ, W x)/(r : ℝ) : ℝ) : ℂ) =
        ∑' h : ℤ, if h = 0 then 0 else 𝓕 F h * fourier h (((a : ℝ)/r : ℝ) : UnitAddCircle) := by
  intro W a
  obtain ⟨F, hF, hPoisson⟩ :=
    window_progression_poisson (N := (N : ℝ)) (m := (m : ℝ)) hf hg sf sg hU
      (show 0 < (r : ℝ) by exact_mod_cast hr)
  refine ⟨F, hF, ?_⟩
  have hS : (∑ k ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) =
      ∑' n : ℤ, W ((a : ℝ) + r*n) := by
    simpa only [W, a, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      (frozen_samples_eq_progression (N := N) sf sg hU hr hm)
  rw [Complex.ofReal_sub, hS, Complex.ofReal_tsum]
  exact hPoisson (a : ℝ)

end MobiusDeterminant
