module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Determinant.UniformWindowDecay

@[expose] public section

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace MobiusDeterminant

private theorem fiber_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry F)) (p : P) :
    ContDiff ℝ ∞ (F p) :=
  hf.comp (g := Function.uncurry F)
    (show ContDiff ℝ ∞ (fun t : ℝ => (p,t)) by fun_prop)

private theorem fiber_sub_support {f g : ℝ → ℂ}
    (hf : Function.support f ⊆ Icc 0 1) (hg : Function.support g ⊆ Icc 0 1) :
    Function.support (f - g) ⊆ Icc 0 1 := by
  intro t ht
  by_contra hn
  exact ht (by simp [Function.notMem_support.mp (fun h => hn (hf h)),
    Function.notMem_support.mp (fun h => hn (hg h))])

private theorem window_derivative_difference_L1
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ℝ → ℂ) (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (K : Set P) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hs : ∀ p ∈ K, Function.support (F p) ⊆ Icc 0 1) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ q ∈ K,
      (∫ t : ℝ, ‖iteratedDeriv n (F p - F q) t‖) ≤ B * ‖p - q‖ := by
  let G : P × ℝ → ℂ := fun z => iteratedDeriv n (F z.1) z.2
  have hG : ContDiff ℝ ∞ G := window_derivatives F hf n
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  refine ⟨|B|, abs_nonneg _, fun p hp q hq => ?_⟩
  have hpt (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖iteratedDeriv n (F p - F q) t‖ ≤ |B| * ‖p - q‖ := by
    have hv := (hconv.prod (convex_Icc (0 : ℝ) 1)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := G) (fun z _ => hG.differentiable (by simp) z)
      (fun z hz => (hB z hz).trans (le_abs_self B))
      (show (q,t) ∈ K ×ˢ Icc 0 1 from ⟨hq,ht⟩)
      (show (p,t) ∈ K ×ˢ Icc 0 1 from ⟨hp,ht⟩)
    rw [iteratedDeriv_sub ((fiber_smooth hf p).of_le (by simp)).contDiffAt
      ((fiber_smooth hf q).of_le (by simp)).contDiffAt]
    simpa [G, Prod.norm_def] using hv
  have hres : (∫ t in Icc (0 : ℝ) 1, ‖iteratedDeriv n (F p - F q) t‖) =
      ∫ t : ℝ, ‖iteratedDeriv n (F p - F q) t‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [Function.notMem_support.mp (fun h => ht (window_derivative_support _
      (fiber_sub_support (hs p hp) (hs q hq)) n h))]
  rw [← hres]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun t => ‖iteratedDeriv n (F p - F q) t‖)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top
    (fun t ht => by simpa only [Real.norm_eq_abs, abs_norm] using hpt t ht)
  simp [Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

/-- Uniform parameter variation, with arbitrary polynomial frequency decay. -/
theorem uniform_window_variation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ℝ → ℂ) (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (K : Set P) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hs : ∀ p ∈ K, Function.support (F p) ⊆ Icc 0 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ q ∈ K, ∀ ξ : ℝ,
      (1 + |ξ|^k) * ‖𝓕 (F p) ξ - 𝓕 (F q) ξ‖ ≤ C * ‖p - q‖ := by
  obtain ⟨B,hB0,hB⟩ := window_derivative_difference_L1 F hf K hK hconv hs 0
  obtain ⟨A,hA0,hA⟩ := window_derivative_difference_L1 F hf K hK hconv hs k
  let c := ((2 * Real.pi)^k)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨1 + B + c*A, by positivity, fun p hp q hq ξ => ?_⟩
  let f := HasCompactSupport.toSchwartzMap (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hs p hp))
    (fiber_smooth hf p)
  let g := HasCompactSupport.toSchwartzMap (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hs q hq))
    (fiber_smooth hf q)
  have hsub : 𝓕 (F p - F q) ξ = 𝓕 (F p) ξ - 𝓕 (F q) ξ :=
    congrArg (fun a : SchwartzMap ℝ ℂ => a ξ) (FourierTransform.fourier_sub f g)
  have hd := (fiber_smooth hf p).sub (fiber_smooth hf q)
  have hInt (n : ℕ) : Integrable (iteratedDeriv n (F p - F q)) :=
    (hd.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (window_derivative_support _ (fiber_sub_support (hs p hp) (hs q hq)) n))
  have hFourier := Real.one_add_pow_mul_norm_fourier_le
    (hd.of_le (by simp) : ContDiff ℝ k (F p - F q)) (fun n _ => hInt n) ξ
  have h0 : (∫ t : ℝ, ‖(F p - F q) t‖) ≤ B * ‖p-q‖ := by simpa using hB p hp q hq
  change _ ≤ _ + c * _ at hFourier
  rw [← hsub]
  calc
    _ ≤ _ := hFourier
    _ ≤ B * ‖p - q‖ + c * (A * ‖p - q‖) :=
      add_le_add h0 (mul_le_mul_of_nonneg_left (hA p hp q hq) hc)
    _ ≤ (1 + B + c*A) * ‖p - q‖ := by nlinarith [norm_nonneg (p-q)]

/-- At fixed b and frequency, the Fourier transform is Lipschitz in the cell parameter u. -/
theorem window_fourier_variation
    (A : ℝ × ℝ → ℝ → ℂ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (1 : ℝ) 4, Function.support (A (u,b)) ⊆ Icc 0 1)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ Icc (1 : ℝ) 4, ∀ ξ : ℝ,
        ‖𝓕 (A (u,b)) ξ - 𝓕 (A (v,b)) ξ‖ ≤ C * |u-v| / (1 + |ξ|^k) := by
  obtain ⟨C,hC,h⟩ := uniform_window_variation A hA (Icc 0 1 ×ˢ Icc 1 4)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    (fun p hp => hs p.1 hp.1 p.2 hp.2) k
  refine ⟨C,hC, fun u hu v hv b hb ξ => (le_div_iff₀ (by positivity)).2 ?_⟩
  have hbnd := h (u,b) ⟨hu,hb⟩ (v,b) ⟨hv,hb⟩ ξ
  simpa [Prod.norm_def, Real.norm_eq_abs, mul_comm (1 + |ξ|^k)] using hbnd

end MobiusDeterminant
