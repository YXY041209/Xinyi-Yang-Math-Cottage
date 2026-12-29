module

public import Determinant.FrozenPoisson

@[expose] public section

open Real MeasureTheory
open scoped FourierTransform SchwartzMap

namespace MobiusDeterminant

/-- The scaled transform from the frozen Poisson formula, in unit-length coordinates. -/
theorem fourier_window_scaled {f g : ℝ → ℝ}
    (sf : Function.support f ⊆ Set.Icc (1/4 : ℝ) 1)
    {U N m r : ℝ} (hU : 0 < U) (hr : 0 < r) (hsq : U^2 = N)
    (F : 𝓢(ℝ, ℂ))
    (hF : ∀ v : ℝ, F v = ((f ((r*v)/U) * g ((N-m*(r*v))/(r*U)) : ℝ) : ℂ)) (h : ℤ) :
    𝓕 F (h : ℝ) = ((U/r : ℝ) : ℂ) *
      ∫ t in Set.Icc (1/4 : ℝ) 1,
        ((f t * g ((1-(m/U)*t)/(r/U)) : ℝ) : ℂ) *
          Complex.exp (((-2*Real.pi*t*(h : ℝ)/(r/U) : ℝ) : ℂ) * Complex.I) := by
  let K : ℝ → ℂ := fun t =>
    ((f t * g ((1-(m/U)*t)/(r/U)) : ℝ) : ℂ) *
      Complex.exp (((-2*Real.pi*t*(h : ℝ)/(r/U) : ℝ) : ℂ) * Complex.I)
  have hind (v : ℝ) : Complex.exp (((-2*Real.pi*v*(h : ℝ) : ℝ) : ℂ)*Complex.I) * F v =
      K ((r/U)*v) := by
    rw [hF]
    dsimp only [K]
    have h1 : (r/U)*v = (r*v)/U := by ring
    have h2 : (1-(m/U)*((r/U)*v))/(r/U) = (N-m*(r*v))/(r*U) := by
      rw [← hsq]
      field_simp [hU.ne', hr.ne']
    have h3 : -2*Real.pi*((r/U)*v)*(h : ℝ)/(r/U) = -2*Real.pi*v*(h : ℝ) := by
      field_simp [hU.ne', hr.ne']
    rw [h2, h3, h1, mul_comm]
  have hloc : (∫ t in Set.Icc (1/4 : ℝ) 1, K t) = ∫ t, K t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : f t = 0 := by
      by_contra hne
      exact ht (sf (Function.mem_support.mpr hne))
    simp [K, hz]
  change 𝓕 (F : ℝ → ℂ) (h : ℝ) = ((U/r : ℝ) : ℂ) * ∫ t in Set.Icc (1/4 : ℝ) 1, K t
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  simp_rw [hind]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (div_pos hr hU)), inv_div, hloc]
  rfl


/-- The frozen cell error with the scaled integral inserted at every nonzero frequency. -/
theorem frozen_poisson_scaled {f g : ℝ → ℝ}
    (hf : ∀ j : ℕ, ContDiff ℝ j f) (hg : ∀ j : ℕ, ContDiff ℝ j g)
    (sf : Function.support f ⊆ Set.Icc (1/4 : ℝ) 1)
    (sg : Function.support g ⊆ Set.Icc (1/4 : ℝ) 1)
    {U : ℝ} {m r N : ℕ} (hU : 0 < U) (hr : 0 < r) (hm : m.Coprime r)
    (hsq : U^2 = (N : ℝ)) :
    let W := fun x : ℝ => f (x/U) * g (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    let a : ℤ := Nat.gcdA m r * N
    (((∑ k ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) -
         (∫ x : ℝ, W x)/(r : ℝ) : ℝ) : ℂ) =
        ∑' h : ℤ, if h = 0 then 0 else
          (((U/r : ℝ) : ℂ) * ∫ t in Set.Icc (1/4 : ℝ) 1,
            ((f t * g ((1-((m : ℝ)/U)*t)/((r : ℝ)/U)) : ℝ) : ℂ) *
              Complex.exp (((-2*Real.pi*t*(h : ℝ)/((r : ℝ)/U) : ℝ) : ℂ) * Complex.I)) *
            fourier h (((a : ℝ)/r : ℝ) : UnitAddCircle) := by
  obtain ⟨F, hF, hP⟩ := frozen_poisson_error (N := N) hf hg sf sg hU hr hm
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simpa only [fourier_window_scaled (m := (m : ℝ)) sf hU hr' hsq F hF] using hP

end MobiusDeterminant
