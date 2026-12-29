module

public import Determinant.FrozenAmplitude
public import Determinant.WindowVariation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open Set Real MeasureTheory
open scoped FourierTransform ContDiff

namespace MobiusDeterminant

/-- Keeping s=r/U and b=U/r as separate parameters makes the transformed frequency
independent of the modulus, while the sampled parameters satisfy s*b=1. -/
noncomputable def middleWeight (w : Fin 4 → ℝ → ℝ) (p : ℝ × ℝ × ℝ) (z : ℝ) : ℂ :=
  (w 0 p.1 * w 2 (4*p.2.1*z) * w 3 (p.2.2-4*p.1*z) : ℝ)

noncomputable def middleBox : Set (ℝ × ℝ × ℝ) :=
  Icc (1/4 : ℝ) 1 ×ˢ (Icc (1/4 : ℝ) 1 ×ˢ Icc (1 : ℝ) 4)

theorem middleWeight_smooth (w : Fin 4 → ℝ → ℝ) (hw : ∀ i, ∀ j : ℕ, ContDiff ℝ j (w i)) :
    ContDiff ℝ ∞ (Function.uncurry (middleWeight w)) := by
  have h (i) : ContDiff ℝ ∞ (w i) := contDiff_infty.mpr (hw i)
  apply Complex.ofRealCLM.contDiff.comp (f := fun q : (ℝ × ℝ × ℝ) × ℝ =>
    w 0 q.1.1 * w 2 (4*q.1.2.1*q.2) * w 3 (q.1.2.2-4*q.1.1*q.2))
  fun_prop

theorem middleWeight_support (w : Fin 4 → ℝ → ℝ) (hs : Function.support (w 2) ⊆ Icc (1/4:ℝ) 1)
    (p : ℝ × ℝ × ℝ) (hp : p ∈ middleBox) : Function.support (middleWeight w p) ⊆ Icc 0 1 := by
  intro z hz
  have hn : w 2 (4*p.2.1*z) ≠ 0 := fun H => hz (by simp [middleWeight,H])
  obtain ⟨hl,hu⟩ := hs hn
  have hp1 := hp.2.1.1
  have hp4 : 1 ≤ 4*p.2.1 := by linarith
  constructor
  · by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4*p.2.1) hn.le]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hp4) (by linarith : 0 ≤ z)]

theorem middleWeight_uniform (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Icc (1/4:ℝ) 1)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ (∀ p ∈ middleBox, ∀ ξ : ℝ,
       (1+|ξ|^k)*‖𝓕 (middleWeight w p) ξ‖ ≤ C) ∧
      ∀ p ∈ middleBox, ∀ q ∈ middleBox, ∀ ξ : ℝ,
       (1+|ξ|^k)*‖𝓕 (middleWeight w p) ξ - 𝓕 (middleWeight w q) ξ‖ ≤ C*‖p-q‖ := by
  have hc : IsCompact middleBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hv : Convex ℝ middleBox := (convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))
  have hf := middleWeight_smooth w (fun i => (hw i).1)
  have hs := middleWeight_support w (hw 2).2
  obtain ⟨A,hA,H⟩ := uniform_window_decay _ hf _ hc hs k
  obtain ⟨B,hB,G⟩ := uniform_window_variation _ hf _ hc hv hs k
  exact ⟨max A B,hA.trans_le (le_max_left ..),
    fun p hp ξ => (H p hp ξ).trans (le_max_left ..),
    fun p hp q hq ξ => (G p hp q hq ξ).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

theorem middleWeight_transform (w : Fin 4 → ℝ → ℝ) (u s b ξ : ℝ) (hs : 0 < s) (hb : s*b=1) :
    (b : ℂ) * 𝓕 (normalizedWeight w (u,b)) (ξ*b) =
      4 * 𝓕 (middleWeight w (u,s,b)) (4*ξ) := by
  let K := fun t : ℝ => Complex.exp (((-2*π*t*(ξ*b) : ℝ) : ℂ)*Complex.I) *
    normalizedWeight w (u,b) t
  have he (z : ℝ) : K ((4*s)*z) =
      Complex.exp (((-2*π*z*(4*ξ) : ℝ) : ℂ)*Complex.I) * middleWeight w (u,s,b) z := by
    dsimp only [K, normalizedWeight, middleWeight]
    rw [show -2*π*(4*s*z)*(ξ*b) = -2*π*z*(4*ξ) by linear_combination -8*π*z*ξ*hb]
    rw [show (1-u*(4*s*z))*b = b-4*u*z by linear_combination -4*u*z*hb]
  have hfour : 𝓕 (normalizedWeight w (u,b)) (ξ*b) = ∫ t : ℝ, K t := by
    rw [Real.fourier_real_eq_integral_exp_smul]; rfl
  have hfour' : 𝓕 (middleWeight w (u,s,b)) (4*ξ) = ∫ z : ℝ, K ((4*s)*z) := by
    rw [Real.fourier_real_eq_integral_exp_smul]; simp only [he,smul_eq_mul]
  rw [hfour, hfour', Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (by positivity)), Complex.real_smul]
  push_cast
  have hsc : (s : ℂ)*(b : ℂ) = 1 := by exact_mod_cast hb
  field_simp [show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne']
  linear_combination (∫ t : ℝ, K t)*hsc

end MobiusDeterminant
