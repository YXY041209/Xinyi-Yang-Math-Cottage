module

public import Predecessors.HalfZeta

@[expose] public section

namespace M147Inputs

/-- 取平凡模数一，固定带宽后把所有与高度无关的项并入常数。 -/
theorem zbody_of_log_bound
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ τ h : ℝ),
      3 ≤ |τ| → 0 < h → h ≤ 1 / 32 → 1 - h ≤ σ → σ ≤ 1 + h →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 ∧
      |Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖| ≤
        7 * Real.log (1 + 1 / h) + 1536 * h ^ 2 * (Real.log (100 * (q : ℝ) * (|τ| + 3)) + 1)) :
    ArcsZS.ZBody := by
  apply zbody_of_quadratic
  refine ⟨1536, by norm_num, ?_⟩
  intro η hη hη'
  let A : ℝ := 7 * Real.log (1 + 1 / η) + 1536 * η ^ 2 * (Real.log 200 + 1)
  refine ⟨Real.exp A, Real.exp_pos A, ?_⟩
  intro σ τ hσ hσ' ht
  obtain ⟨hne, hb⟩ := H 1 1 σ τ η ht hη hη' hσ (by linarith)
  rw [DirichletCharacter.LFunction_modOne_eq] at hne hb
  have ht0 : 0 < |τ| := by linarith
  have hl : Real.log (100 * ((1 : ℕ) : ℝ) * (|τ| + 3)) ≤ Real.log 200 + Real.log |τ| := by
    rw [← Real.log_mul (by norm_num : (200 : ℝ) ≠ 0) ht0.ne', Nat.cast_one]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hne)]
  refine (le_abs_self _).trans (hb.trans ?_)
  dsimp [A]
  calc
    _ ≤ 7 * Real.log (1 + 1 / η) + 1536 * η ^ 2 * (Real.log 200 + Real.log |τ| + 1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) (by positivity))
    _ = _ := by ring

#print axioms zbody_of_log_bound

end M147Inputs
