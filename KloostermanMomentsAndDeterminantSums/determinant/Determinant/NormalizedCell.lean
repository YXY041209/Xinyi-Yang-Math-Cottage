module

public import Determinant.ScaledFourier
public import Determinant.FrozenAmplitude

@[expose] public section

open Real MeasureTheory
open scoped FourierTransform SchwartzMap

namespace MobiusDeterminant

/-- The first Poisson expansion with the outer m-weight absorbed into the normalized window. -/
theorem frozen_normalized_cell (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1)
    {U : ℝ} {m r N : ℕ} (hU : 0 < U) (hr : 0 < r) (hm : m.Coprime r)
    (hsq : U^2 = (N : ℝ)) :
    let W := fun x : ℝ => w 2 (x/U) * w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    let a : ℤ := Nat.gcdA m r * N
    ((w 0 (m/U) : ℝ) : ℂ) *
        (((∑ k ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) -
         (∫ x : ℝ, W x)/(r : ℝ) : ℝ) : ℂ) =
      ((U/r : ℝ) : ℂ) * ∑' h : ℤ, if h = 0 then 0 else
        𝓕 (normalizedWeight w ((m : ℝ)/U, U/r)) ((h : ℝ)*(U/r)) *
          fourier h (((a : ℝ)/r : ℝ) : UnitAddCircle) := by
  intro W a
  obtain ⟨F, hF, hP⟩ := frozen_poisson_error (N := N)
    (hw 2).1 (hw 3).1 (hw 2).2 (hw 3).2 hU hr hm
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let c : ℂ := (w 0 (m/U) : ℝ)
  let b : ℝ := U/r
  let u : ℝ := m/U
  have hscale (x : ℝ) : x / ((r : ℝ)/U) = x*b := by rw [div_eq_mul_inv, inv_div]
  have hcoeff (h : ℤ) :
      c * 𝓕 F (h : ℝ) = (b : ℂ) * 𝓕 (normalizedWeight w (u,b)) ((h : ℝ)*b) := by
    let K : ℝ → ℂ := fun t =>
      ((w 2 t * w 3 ((1-u*t)/((r : ℝ)/U)) : ℝ) : ℂ) *
        Complex.exp (((-2*Real.pi*t*(h : ℝ)/((r : ℝ)/U) : ℝ) : ℂ)*Complex.I)
    have hunit : 𝓕 (normalizedWeight w (u,b)) ((h : ℝ)*b) =
        c * ∫ t in Set.Icc (1/4 : ℝ) 1, K t := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      have hi (t : ℝ) :
          Complex.exp (((-2*π*t*((h : ℝ)*b) : ℝ) : ℂ)*Complex.I) • normalizedWeight w (u,b) t =
            c * K t := by
        simp only [smul_eq_mul, normalizedWeight, K, hscale, ← mul_assoc]
        simp only [c, u, Complex.ofReal_mul]
        ring
      simp_rw [hi]
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)).symm
      have hz : w 2 t = 0 := by
        by_contra hne
        exact ht ((hw 2).2 hne)
      simp [K, hz]
    have htrans : 𝓕 F (h : ℝ) = (b : ℂ) * ∫ t in Set.Icc (1/4 : ℝ) 1, K t :=
      fourier_window_scaled (m := (m : ℝ)) (hw 2).2 hU hr' hsq F hF h
    rw [htrans, hunit]
    ring
  change c * _ = (b : ℂ) * _
  rw [hP, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro h
  by_cases hh : h = 0
  · simp [hh]
  · simp only [hh, ite_false]
    rw [← mul_assoc, hcoeff, mul_assoc]

end MobiusDeterminant
