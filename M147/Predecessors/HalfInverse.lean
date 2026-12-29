module

public import Predecessors.Conclusion

@[expose] public section

set_option backward.privateInPublic true

namespace M147Inputs

open ArcsMSCore

/-- Hughes 的无零带宽度小于所选对数尺度。 -/
private theorem dlt_quarter_le {X : ℝ} (q : ℕ) (hX : 8 ≤ X) (hL : 1 ≤ Real.log X) :
    dlt q X / 4 ≤ 1 / Real.sqrt (Real.log X) := by
  have hp : 0 < Real.log X := by linarith
  have hroot : Real.sqrt (Real.log X) ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hL (show (1 / 2 : ℝ) ≤ 2 / 3 by norm_num)).trans
      (Real.rpow_le_rpow hp.le (Real.log_le_log (by linarith) (by linarith)) (by norm_num))
  have hs := Real.sqrt_pos.2 hp
  have hD : Real.sqrt (Real.log X) ≤ UpperL739.DD q X := by
    linarith [UpperL739.DD_ge_T q hX]
  have hd : dlt q X ≤ 1 / Real.sqrt (Real.log X) := by
    rw [UpperL739.dlt_eq]
    exact one_div_le_one_div_of_le hs hD
  linarith [UpperL739.dlt_pos q hX]

/-- 当模数至多为对数幂时，二次项乘以对数因子仍然有统一上界。 -/
private theorem quadratic_log_le {A X τ : ℝ} {q : ℕ} [NeZero q]
    (hA : 0 < A) (hX : 8 ≤ X) (hL : 1024 ≤ Real.log X)
    (hq : (q : ℝ) ≤ Real.log X ^ A) (ht : |τ| ≤ 2 * X) :
    1536 * (1 / Real.sqrt (Real.log X)) ^ 2 *
      (Real.log (100 * (q : ℝ) * (|τ| + 3)) + 1) ≤ 1536 * (A + 2) := by
  have hX' : 0 < X := by linarith
  have hL' : 0 < Real.log X := by linarith
  have hq' : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlogq : Real.log q ≤ A * Real.log X := by
    have h := Real.log_le_log hq' hq
    rw [Real.log_rpow hL'] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos hL']) hA.le)
  have hlogt : Real.log (|τ| + 3) ≤ Real.log 3 + Real.log X := by
    rw [← Real.log_mul (by norm_num) hX'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hm : Real.log (100 * (q : ℝ) * (|τ| + 3)) + 1 ≤ (A + 2) * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hq'.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num),
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  rw [div_pow, one_pow, Real.sq_sqrt hL'.le]
  calc
    _ ≤ 1536 * (1 / Real.log X) * ((A + 2) * Real.log X) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 1536 * (A + 2) := by field_simp

/-- 取 h 为对数平方根的倒数，在窄带内应用对数界，右侧用绝对收敛的级数。 -/
theorem inverse_of_log_bound
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ τ h : ℝ),
      3 ≤ |τ| → 0 < h → h ≤ 1 / 32 → 1 - h ≤ σ → σ ≤ 1 + h →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 ∧
      |Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖| ≤
        7 * Real.log (1 + 1 / h) +
          1536 * h ^ 2 * (Real.log (100 * (q : ℝ) * (|τ| + 3)) + 1)) :
    ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, ArcsMSCore.InvLAt A C1 C X0 := by
  intro A hA
  refine ⟨7, Real.exp (1536 * (A + 2)), max 8 (Real.exp 1024), ?_⟩
  intro X hX q _ χ hq σ τ hσ ht ht'
  obtain ⟨hX8, he⟩ := max_le_iff.mp hX
  have hL : 1024 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).2 he
  have hL' : 0 < Real.log X := by linarith
  let h := 1 / Real.sqrt (Real.log X)
  have hp : 0 < h := by unfold h; positivity
  have hs : h ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))
  have h1 : 1 + 1 / h ≤ Real.log X := by
    simp only [h, one_div, inv_inv]
    nlinarith [Real.sq_sqrt hL'.le, sq_nonneg (Real.sqrt (Real.log X) - 1)]
  rcases le_or_gt σ (1 + h) with hu | hu
  · have hl : 1 - h ≤ σ := (sub_le_sub_left (dlt_quarter_le q hX8 (by linarith)) 1).trans hσ
    obtain ⟨hne, hb⟩ := H q χ σ τ h (by linarith) hp hs hl hu
    refine ⟨hne, ?_⟩
    apply (Real.log_le_log_iff (norm_pos_iff.mpr (inv_ne_zero hne)) (by positivity)).1
    rw [norm_inv, Real.log_inv, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_rpow hL']
    have h2 := Real.log_le_log (by positivity) h1
    have h3 := quadratic_log_le hA hX8 hL hq ht'
    linarith only [(abs_le.mp hb).1, h2, h3]
  · let w := (σ : ℂ) + (τ : ℂ) * Complex.I
    have hw : w.re = σ := by simp [w]
    obtain ⟨hne, hb⟩ := AuditMS.n71 q χ w (by linarith)
    refine ⟨hne, hb.trans ?_⟩
    calc
      1 + 1 / (w.re - 1) ≤ 1 + 1 / h :=
        add_le_add_right (one_div_le_one_div_of_le hp (by linarith)) _
      _ ≤ Real.log X := h1
      _ ≤ Real.log X ^ (7 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Real.log X by linarith)
          (show (1 : ℝ) ≤ 7 by norm_num)
      _ ≤ Real.exp (1536 * (A + 2)) * Real.log X ^ (7 : ℝ) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))

#print axioms inverse_of_log_bound

end M147Inputs
