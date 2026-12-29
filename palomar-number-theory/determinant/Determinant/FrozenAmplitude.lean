module

public import Determinant.UniformWindowDecay

@[expose] public section

open Set
open scoped ContDiff FourierTransform

namespace MobiusDeterminant

/-- Normalized integrand for the first Poisson transform. Its parameters are m/U and U/r.
The outer r-weight and scalar U/r are constant along a fixed divisor fiber. -/
noncomputable def normalizedWeight (w : Fin 4 → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  (w 0 p.1 * w 2 t * w 3 ((1-p.1*t)*p.2) : ℝ)

theorem normalizedWeight_smooth (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, ∀ j : ℕ, ContDiff ℝ j (w i)) :
    ContDiff ℝ ∞ (Function.uncurry (normalizedWeight w)) := by
  have hs (i) : ContDiff ℝ ∞ (w i) := contDiff_infty.mpr (hw i)
  apply Complex.ofRealCLM.contDiff.comp (f := fun q : (ℝ × ℝ) × ℝ =>
    w 0 q.1.1 * w 2 q.2 * w 3 ((1-q.1.1*q.2)*q.1.2))
  fun_prop

theorem normalizedWeight_support (w : Fin 4 → ℝ → ℝ)
    (hw : Function.support (w 2) ⊆ Icc (1/4 : ℝ) 1) (p : ℝ × ℝ) :
    Function.support (normalizedWeight w p) ⊆ Icc 0 1 := by
  intro x hx
  have hne : w 2 x ≠ 0 := fun hz => hx (by simp [normalizedWeight,hz])
  obtain ⟨hl,hr⟩ := hw hne
  exact ⟨by linarith,hr⟩

theorem frozen_weight_decay (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Icc (1/4 : ℝ) 1)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (1:ℝ) 4, ∀ h : ℤ,
    (1 + |(h : ℝ)|^k) * ‖𝓕 (normalizedWeight w (u,b)) (h*b)‖ ≤ C := by
  obtain ⟨C,hC,H⟩ := uniform_window_decay _ (normalizedWeight_smooth w (fun i => (hw i).1))
    _ (isCompact_Icc.prod isCompact_Icc)
    (fun p _ => normalizedWeight_support w (hw 2).2 p) k
  refine ⟨C,hC,fun u hu b hb h => ?_⟩
  have hBound := H (u,b) (show (u,b) ∈ (Icc (0:ℝ) 1) ×ˢ (Icc (1:ℝ) 4) from ⟨hu,hb⟩)
  refine le_trans ?_ (hBound ((h : ℝ)*b))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine add_le_add le_rfl ?_
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ b by linarith [hb.1])]
  exact le_mul_of_one_le_right (abs_nonneg _) hb.1

end MobiusDeterminant
