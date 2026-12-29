module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace MobiusDeterminant

theorem window_derivatives {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ℝ → ℂ) (hf : ContDiff ℝ ∞ (Function.uncurry F)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : P × ℝ => iteratedDeriv k (F p.1) p.2) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hf
  | succ k ih =>
    let G : (P × ℝ) → ℝ → ℂ := fun p y => iteratedDeriv k (F p.1) y
    have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
      ih.comp (show ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ => (q.1.1,q.2)) by fun_prop)
    simp only [iteratedDeriv_succ]
    exact hG.fderiv_apply contDiff_snd (contDiff_const (c := (1 : ℝ))) (by simp)

theorem window_derivative_support (f : ℝ → ℂ)
    (hf : Function.support f ⊆ Icc 0 1) (k : ℕ) :
    Function.support (iteratedDeriv k f) ⊆ Icc 0 1 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)

/-- Uniform integration by parts for a smooth compact parameter family of cell weights. -/
theorem uniform_window_decay {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ℝ → ℂ) (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (K : Set P) (hK : IsCompact K) (hs : ∀ p ∈ K, Function.support (F p) ⊆ Icc 0 1)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ ξ : ℝ,
      (1 + |ξ|^k) * ‖𝓕 (F p) ξ‖ ≤ C := by
  have hL (n : ℕ) : ∃ B : ℝ, ∀ p ∈ K,
      ∫ x : ℝ, ‖iteratedDeriv n (F p) x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (window_derivatives F hf n).continuous.continuousOn
    refine ⟨B, fun p hp => ?_⟩
    have hres : (∫ x in Icc (0:ℝ) 1, ‖iteratedDeriv n (F p) x‖) =
        ∫ x : ℝ, ‖iteratedDeriv n (F p) x‖ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [Function.notMem_support.mp (fun hx' => hx (window_derivative_support _ (hs p hp) n hx'))]
    rw [← hres]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun x => ‖iteratedDeriv n (F p) x‖)
      (isCompact_Icc (a := (0:ℝ)) (b := 1)).measure_lt_top
      (fun x hx => by simpa only [Real.norm_eq_abs, abs_norm] using hB (p,x) ⟨hp,hx⟩)
    simp [Real.norm_eq_abs, Real.volume_real_Icc_of_le] at hb
    exact (le_abs_self _).trans hb
  obtain ⟨B,hB⟩ := hL 0
  obtain ⟨A,hA⟩ := hL k
  let c := ((2 * Real.pi)^k)⁻¹
  refine ⟨1 + |B| + c*|A|, by dsimp [c]; positivity, fun p hp ξ => ?_⟩
  have hfp : ContDiff ℝ ∞ (F p) := hf.comp (g := Function.uncurry F)
    (show ContDiff ℝ ∞ (fun x : ℝ => (p,x)) by fun_prop)
  have hInt (n : ℕ) : Integrable (iteratedDeriv n (F p)) :=
    (hfp.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (window_derivative_support _ (hs p hp) n))
  have hFourier := Real.one_add_pow_mul_norm_fourier_le (hfp.of_le (by simp) : ContDiff ℝ k (F p))
    (fun n _ => hInt n) ξ
  have h0 : (∫ x : ℝ, ‖F p x‖) ≤ |B| := by simpa using (hB p hp).trans (le_abs_self B)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmul := mul_le_mul_of_nonneg_left ((hA p hp).trans (le_abs_self A)) hc
  change _ ≤ _ + c * _ at hFourier
  linarith

end MobiusDeterminant
