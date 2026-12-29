module

public import Determinant.WeightWindow
public import Determinant.PoissonError

@[expose] public section

open Real MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

namespace MobiusDeterminant

theorem window_progression_poisson {f g : ℝ → ℝ}
    (hf : ∀ j : ℕ, ContDiff ℝ j f) (hg : ∀ j : ℕ, ContDiff ℝ j g)
    (sf : Function.support f ⊆ Set.Icc (1/4 : ℝ) 1)
    (sg : Function.support g ⊆ Set.Icc (1/4 : ℝ) 1)
    {U N m r : ℝ} (hU : 0 < U) (hr : 0 < r) :
    let W := fun x : ℝ => f (x/U) * g ((N-m*x)/(r*U))
    ∃ F : 𝓢(ℝ, ℂ), (∀ t, F t = (W (r*t) : ℂ)) ∧ ∀ a : ℝ,
      (∑' n : ℤ, (W (a+r*n) : ℂ)) - ((∫ x : ℝ, W x)/r : ℝ) =
        ∑' h : ℤ, if h = 0 then 0 else 𝓕 F h * fourier h ((a/r : ℝ) : UnitAddCircle) := by
  intro W
  let G : ℝ → ℂ := fun t => (W (r*t) : ℂ)
  have hf' := contDiff_infty.mpr hf
  have hg' := contDiff_infty.mpr hg
  have hG : ContDiff ℝ ∞ G := by
    dsimp [G,W]
    apply Complex.ofRealCLM.contDiff.comp (f := fun t : ℝ => f (r*t/U)*g ((N-m*(r*t))/(r*U)))
    fun_prop
  have hc : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (U/4)/r) (b := U/r))
    intro t ht
    have ht' : W (r*t) ≠ 0 := by
      intro hz
      exact ht (by simp [G,hz])
    obtain ⟨h₁,h₂,_⟩ := weight_window sf sg hU hr ht'
    exact ⟨(div_le_iff₀ hr).mpr (by linarith), (le_div_iff₀ hr).mpr (by linarith)⟩
  let F := hc.toSchwartzMap hG
  refine ⟨F, fun _ => rfl, fun a => ?_⟩
  have arg (n : ℤ) : r*(a/r+n) = a+r*n := by field_simp
  have hI : (∫ t : ℝ, F t) = ((∫ x : ℝ, W x)/r : ℝ) := by
    change (∫ t : ℝ, (W (r*t) : ℂ)) = _
    rw [integral_complex_ofReal (f := fun t : ℝ => W (r*t)), Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr)]
    congr 1
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have h := shifted_poisson_error F (a/r)
  rw [hI] at h
  simpa only [show ∀ n : ℤ, F (a/r+n) = (W (a+r*n) : ℂ) from fun n => by
    change (W (r*(a/r+n)) : ℂ) = _
    rw [arg]] using h

end MobiusDeterminant
