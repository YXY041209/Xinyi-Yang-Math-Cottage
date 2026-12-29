module

public import Predecessors.HalfDisc
public import Predecessors.HalfGrowth

@[expose] public section

set_option backward.privateInPublic true

namespace M147Inputs
open Metric Complex DirichletCharacter

/-- 这里只用到临界带的一部分。 -/
def RightStrip : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    3/4 < s.re → s.re < 1 → 2 ≤ |s.im| → LFunction χ s ≠ 0

theorem strip_of_half_plane
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0) : RightStrip := by
  intro q _ χ s hs hs' _
  apply H q χ s (by linarith)
  exact Or.inr fun he => hs'.ne (by rw [he, one_re])

private theorem right_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    {h : ℝ} (hh : 0 < h) (hs : 1 + h ≤ s.re) :
    |Real.log ‖LFunction χ s‖| ≤ Real.log (1+1/h) := by
  have ha : 1 < s.re := by linarith
  have hne := LFunction_ne_zero_of_one_le_re χ
    (Or.inr (show s ≠ 1 by intro he; rw [he,one_re] at ha; exact lt_irrefl _ ha)) ha.le
  have hp := norm_pos_iff.mpr hne
  have hc : 1 + 1/(s.re-1) ≤ 1 + 1/h :=
    add_le_add_right (one_div_le_one_div_of_le hh (by linarith)) _
  obtain ⟨hb,hi⟩ := right_bounds χ s ha
  rw [norm_inv] at hi
  refine abs_le.mpr ⟨?_,Real.log_le_log hp (hb.trans hc)⟩
  have ht := Real.log_le_log (inv_pos.mpr hp) (hi.trans hc)
  rw [Real.log_inv] at ht
  linarith

theorem strip_log_bound (H : RightStrip) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ τ h : ℝ) (ht : 3 ≤ |τ|) (hh : 0 < h) (hs : h ≤ 1/32)
    (hlo : 1-h ≤ σ) (hhi : σ ≤ 1+h) :
    LFunction χ ((σ:ℂ)+(τ:ℂ)*I) ≠ 0 ∧
    |Real.log ‖LFunction χ ((σ:ℂ)+(τ:ℂ)*I)‖| ≤
      7 * Real.log (1+1/h) + 1536*h^2*(Real.log (100*(q:ℝ)*(|τ|+3))+1) := by
  let c := ((1+h : ℝ) : ℂ) + (τ:ℂ)*I
  have hre : c.re = 1+h := by simp [c]
  have him : c.im = τ := by simp [c]
  have hd (z : ℂ) (hz : z ∈ ball c (1/4)) :
      3/4 < z.re ∧ z.re ≤ 2 ∧ 2 ≤ |z.im| ∧ |z.im| ≤ |τ|+1 ∧ z ≠ 1 := by
    rw [mem_ball,dist_eq_norm] at hz
    have ha := (Complex.abs_re_le_norm (z-c)).trans_lt hz
    have hb := (Complex.abs_im_le_norm (z-c)).trans_lt hz
    rw [sub_re, hre,abs_lt] at ha
    rw [sub_im, him] at hb
    have hc := abs_le.mp (abs_abs_sub_abs_le_abs_sub z.im τ)
    have hi : 2 ≤ |z.im| := by linarith
    refine ⟨by linarith,by linarith,hi,by linarith,?_⟩
    intro he
    rw [he,one_im,abs_zero] at hi
    norm_num at hi
  have hn (z : ℂ) (hz : z ∈ ball c (1/4)) : LFunction χ z ≠ 0 := by
    obtain ⟨ha,_,hb,_,hc⟩ := hd z hz
    rcases lt_or_ge z.re 1 with hx|hx
    · exact H q χ z ha hx hb
    · exact LFunction_ne_zero_of_one_le_re χ (Or.inr hc) hx
  have hu (z : ℂ) (hz : z ∈ ball c (1/4)) :
      Real.log ‖LFunction χ z‖ ≤ Real.log (100*(q:ℝ)*(|τ|+3)) := by
    obtain ⟨ha,hb,hc,he,_⟩ := hd z hz
    refine Real.log_le_log (norm_pos_iff.mpr (hn z hz)) ((vertical_bound χ z ha.le hb hc).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hf : DifferentiableOn ℂ (LFunction χ) (ball c (1/4)) := fun z hz =>
    (differentiableAt_LFunction χ z (Or.inl (hd z hz).2.2.2.2)).differentiableWithinAt
  have hB : 0 ≤ Real.log (1+1/h) := Real.log_nonneg (by simp [hh.le])
  have hU : 0 ≤ Real.log (100*(q:ℝ)*(|τ|+3)) := by
    have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    apply Real.log_nonneg
    nlinarith [abs_nonneg τ]
  let k := σ - (1+h)
  have hk : |k| ≤ 2*h := abs_le.mpr (by unfold k; constructor <;> linarith)
  have heq : (σ:ℂ)+(τ:ℂ)*I = c + (k:ℂ) := by unfold c k; push_cast; ring
  rw [heq]
  refine ⟨hn _ ?_, log_extrapolation hh hs hB hU hf hn hu
    (right_log χ c hh hre.ge) (right_log χ _ hh (by rw [add_re,hre,ofReal_re]; linarith)) k hk⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
  linarith

#print axioms strip_of_half_plane
#print axioms strip_log_bound
end M147Inputs
