module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Lib.DiscreteSeries.Bruhat.QuadricBlocks
public import New.Spanning.Frames.Lengths

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- Lib.DiscreteSeries.Bruhat.FourierKernels
section GrhPort0

/-!
# Fourier kernels between solved measures

The measure theory, valid at any place, that bounds the kernel ψ(ξ ⟨v, y⟩), tested on measurable
integrable functions that vanish off a given set. The square norm of a function is the square of its
L² norm. A measure that is solved in a block has three kinds of coordinates: those of the block,
whose measures give bounded mass to a box; inner coordinates, in which Plancherel's inequality is
applied; and the remaining outer coordinates, which are estimated by the volume of a box.

* `New.Floors.Place.FourierSqNormLe`: the kernel ψ(ξ ⟨v, y⟩) multiplies square norms by at most a
  given constant. The bound passes to images of the measures.
* `New.Floors.Place.IsSolvedIn.setLIntegral_le`: a bound for the integral, over a box, of a function
  of the inner coordinates by its integral in those coordinates alone.
* `New.Floors.Place.IsSolvedIn.fourierSqNormLe`: the bound for the kernel between two measures that
  are solved in two disjoint blocks.

Notions from other files:
* `New.Floors.Place`: a place A, with its character ψ, its modulus |·| = `modulus` and the constant
  c = `kernelBound` of Plancherel's inequality.
* `New.Floors.Place.IsSolvedIn`: a measure on A^κ is the volume in the coordinates off a block times
  a family of measures in the coordinates of the block, each of mass at most M on a box.
* `New.Floors.coordinateBox`: the box of a set R, that is, the vectors with all coordinates in R.

## Relation to the literature
Standard consequences of Fubini's theorem and the inequalities of Cauchy–Schwarz and Plancherel.
-/

namespace New.Floors

open Matrix MeasureTheory Measure ProbabilityTheory ENNReal Fintype Set Sum

/-- Cauchy–Schwarz on the support: if g vanishes off S, then the square of its integral is at most
μ(S) times the integral of its square over S. -/
lemma enorm_integral_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℂ} {S : Set Y}
    (hg_meas : AEStronglyMeasurable g μ) (hg_supp : ∀ y : Y, g y ≠ 0 → y ∈ S) :
    ‖∫ y : Y, g y ∂μ‖ₑ ^ 2 ≤ μ S * ∫⁻ y : Y in S, ‖g y‖ₑ ^ 2 ∂μ := by
  have h_supp : Function.support (fun y : Y ↦ ‖g y‖ₑ) ⊆ S :=
    fun y hy ↦ hg_supp y (enorm_ne_zero.1 hy)
  have h_cs : (∫⁻ y : Y in S, ‖g y‖ₑ ∂μ) ^ 2 ≤
      (∫⁻ _ : Y in S, 1 ∂μ) * ∫⁻ y : Y in S, ‖g y‖ₑ ^ 2 ∂μ :=
    sq_lintegral_le aemeasurable_const (hg_meas.enorm.pow_const 2).restrict
      fun y : Y ↦ (one_mul (‖g y‖ₑ ^ 2)).ge
  grw [enorm_integral_le_lintegral_enorm, ← setLIntegral_eq_of_support_subset h_supp, h_cs,
    setLIntegral_one]

section Fibres

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {ν : Measure W} {ζ : Kernel W Z}
  [SFinite ν] [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞}

/-- Let each measure ζ(w) give mass at most M to V. The integral over B × V of a function of the
first variable is at most M times its integral over B. -/
lemma setLIntegral_comp_fst_le {B : Set W} {F : W → ℝ≥0∞} (hB : MeasurableSet B)
    (hV : MeasurableSet V) (h_fibre : ∀ w : W, ζ w V ≤ M) (hF : Measurable F) :
    ∫⁻ p : W × Z in B ×ˢ V, F p.1 ∂ν ⊗ₘ ζ ≤ M * ∫⁻ w : W in B, F w ∂ν := by
  rw [Measure.setLIntegral_compProd (by fun_prop) hB hV, ← lintegral_const_mul M hF]
  refine lintegral_mono fun w ↦ ?_
  grw [← h_fibre w, mul_comm]
  exact (setLIntegral_const V (F w)).le

/-- Cauchy–Schwarz in the fibres. Let each measure ζ(w) give mass at most M to V, and let f vanish
unless its second variable lies in V. Integration over the fibres multiplies the square norm of f by
at most M. -/
lemma lintegral_enorm_integral_kernel_sq_le {f : W × Z → ℂ} (hf : Measurable f)
    (h_supp : ∀ p : W × Z, f p ≠ 0 → p.2 ∈ V) (h_fibre : ∀ w : W, ζ w V ≤ M) :
    ∫⁻ w : W, ‖∫ z : Z, f (w, z) ∂ζ w‖ₑ ^ 2 ∂ν ≤ M * ∫⁻ p : W × Z, ‖f p‖ₑ ^ 2 ∂ν ⊗ₘ ζ := by
  rw [Measure.lintegral_compProd (by fun_prop),
    ← lintegral_const_mul M (Measurable.lintegral_kernel_prod_right (by fun_prop))]
  refine lintegral_mono fun w ↦ ?_
  have h_cs : ‖∫ z : Z, f (w, z) ∂ζ w‖ₑ ^ 2 ≤
      ζ w V * ∫⁻ z : Z in V, ‖f (w, z)‖ₑ ^ 2 ∂ζ w :=
    enorm_integral_sq_le (hf.comp measurable_prodMk_left).aestronglyMeasurable
      fun z ↦ h_supp (w, z)
  grw [h_cs, h_fibre w, setLIntegral_le_lintegral]

/-- The integral over the fibres of an integrable function is integrable. -/
lemma integrable_integral_kernel {f : W × Z → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f (ν ⊗ₘ ζ)) : Integrable (fun w : W ↦ ∫ z : Z, f (w, z) ∂ζ w) ν := by
  obtain ⟨-, h_norm⟩ :=
    (Measure.integrable_compProd_iff hf_int.aestronglyMeasurable).1 hf_int
  exact h_norm.mono' hf_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
    (.of_forall fun _ ↦ norm_integral_le_integral_norm _)

/-- Cauchy–Schwarz in the first of three variables (y, w, z). If f vanishes unless y lies in S, then
the square of its integral is at most μ(S) times the integral over y of the square of its integral
over w and z. -/
lemma enorm_integral_prod_compProd_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {η : Kernel (Y × W) Z} [IsSFiniteKernel η] {f : (Y × W) × Z → ℂ} {S : Set Y}
    (hf_meas : Measurable f) (hf_int : Integrable f ((μ.prod ν) ⊗ₘ η))
    (h_supp : ∀ p : (Y × W) × Z, f p ≠ 0 → p.1.1 ∈ S) :
    ‖∫ p : (Y × W) × Z, f p ∂(μ.prod ν) ⊗ₘ η‖ₑ ^ 2 ≤
      μ S * ∫⁻ y : Y, ‖∫ w : W, ∫ z : Z, f ((y, w), z) ∂η (y, w) ∂ν‖ₑ ^ 2 ∂μ := by
  have h_fibre : Integrable (fun q : Y × W ↦ ∫ z : Z, f (q, z) ∂η q) (μ.prod ν) :=
    integrable_integral_kernel hf_meas hf_int
  have h_supp' (y : Y) (hy : ∫ w : W, ∫ z : Z, f ((y, w), z) ∂η (y, w) ∂ν ≠ 0) : y ∈ S := by
    obtain ⟨w, hw⟩ := exists_ne_zero_of_integral_ne_zero hy
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hw
    exact h_supp ((y, w), z) hz
  rw [Measure.integral_compProd hf_int, integral_prod _ h_fibre]
  grw [enorm_integral_sq_le h_fibre.integral_prod_left.aestronglyMeasurable h_supp',
    setLIntegral_le_lintegral]

end Fibres

namespace Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {κ n : Type} [Fintype κ] [Fintype n] {J : Matrix κ κ A} {ξ : A} {ρ' ρ : Measure (κ → A)}
  {S' S : Set (κ → A)} {C : ℝ≥0∞}

/-- The kernel ψ(ξ ⟨v, y⟩), with ψ the character of the place and ⟨v, y⟩ = v* J y, multiplies
square norms by at most C from the functions on (S, ρ) to the functions on (S', ρ'). It is tested on
the measurable integrable functions φ that vanish off S. -/
def FourierSqNormLe (J : Matrix κ κ A) (ξ : A) (ρ' ρ : Measure (κ → A)) (S' S : Set (κ → A))
    (C : ℝ≥0∞) : Prop :=
  ∀ φ : (κ → A) → ℂ, Measurable φ → Integrable φ ρ → (∀ y : κ → A, φ y ≠ 0 → y ∈ S) →
    ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ∂ρ' ≤
      C * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ

/-- The constant may be enlarged. -/
lemma FourierSqNormLe.mono {C' : ℝ≥0∞} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hC : C ≤ C') :
    FourierSqNormLe J ξ ρ' ρ S' S C' := by
  intro φ hφ_meas hφ_int hφ_supp
  grw [h φ hφ_meas hφ_int hφ_supp, hC]

/-- A bound for the kernel (`FourierSqNormLe`) passes to the images of the two measures under maps
f', f with ξ₁ ⟨f' v, f y⟩ = ξ ⟨v, y⟩ for all v, y; the two products are formed with J₁ and J. It
holds on all sets U', U, with U' measurable, whose preimages lie in S', S. -/
lemma FourierSqNormLe.map {J₁ : Matrix n n A} {ξ₁ : A} {f' f : (κ → A) → n → A}
    {U' U : Set (n → A)} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hf' : Measurable f')
    (hf : Measurable f)
    (h_phase : ∀ v y : κ → A, ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ f y = ξ * star v ⬝ᵥ J *ᵥ y)
    (hU' : MeasurableSet U') (h_sub' : ∀ v : κ → A, f' v ∈ U' → v ∈ S')
    (h_sub : ∀ y : κ → A, f y ∈ U → y ∈ S) :
    FourierSqNormLe J₁ ξ₁ (ρ'.map f') (ρ.map f) U' U C := by
  intro φ hφ_meas hφ_int hφ_supp
  have h_transform (v : κ → A) :
      ∫ y : n → A, ψ (ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ y) * φ y ∂ρ.map f =
        ∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ (f y) ∂ρ := by
    rw [integral_map hf.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [h_phase]
  calc ∫⁻ v : n → A in U', ‖∫ y : n → A, ψ (ξ₁ * star v ⬝ᵥ J₁ *ᵥ y) * φ y ∂ρ.map f‖ₑ ^ 2
        ∂ρ'.map f'
      ≤ ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ (f y) ∂ρ‖ₑ ^ 2 ∂ρ' := by
        grw [restrict_map hf' hU', lintegral_map_le _ hf'.aemeasurable]
        simp only [h_transform]
        exact lintegral_mono_set h_sub'
    _ ≤ C * ∫⁻ y : κ → A, ‖φ (f y)‖ₑ ^ 2 ∂ρ :=
        h (φ ∘ f) (hφ_meas.comp hf) (hφ_int.comp_measurable hf)
          fun y hy ↦ h_sub y (hφ_supp (f y) hy)
    _ = C * ∫⁻ y : n → A, ‖φ y‖ₑ ^ 2 ∂ρ.map f := by rw [lintegral_map (by fun_prop) hf]

variable {ι B B' : Type} [Fintype ι] [Fintype B'] {blk : B → κ} {blk' : B' → κ}
  {inner : ι → κ} {R R' : Set A} {M M' : ℝ≥0∞}

omit [Fintype κ] [Fintype n] in
/-- Multiplication by a value of ψ preserves the absolute value. -/
lemma enorm_psi_mul (x : A) (z : ℂ) : ‖P.ψ x * z‖ₑ = ‖z‖ₑ := by
  simp [← ofReal_norm (P.ψ x), norm_psi]

/-- Plancherel's inequality in the second of two variables: the partial Fourier transform multiplies
square norms by at most (c / |ξ|)^(card ι), where c = `kernelBound` and |·| = `modulus`. -/
lemma lintegral_lintegral_fourier_le [DecidableEq ι] {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [SFinite μ] (ξ : Aˣ) {g : Y × (ι → A) → ℂ} (hg_meas : Measurable g)
    (hg_int : Integrable g (μ.prod volume)) :
    ∫⁻ w' : ι → A, ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) * g (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.kernelBound / P.modulus ξ) ^ card ι * ∫⁻ q : Y × (ι → A), ‖g q‖ₑ ^ 2 ∂μ.prod volume := by
  have h_meas : Measurable fun q : (ι → A) × Y ↦
      ‖∫ w : ι → A, P.ψ (ξ * star q.1 ⬝ᵥ w) * g (q.2, w)‖ₑ ^ 2 :=
    (StronglyMeasurable.integral_prod_right
      (Measurable.stronglyMeasurable (by fun_prop))).measurable.enorm.pow_const 2
  rw [lintegral_lintegral_swap h_meas.aemeasurable, lintegral_prod _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae (hg_int.prod_right_ae.mono fun y hy ↦ ?_)
  exact plancherel_inequality ξ hy (by fun_prop)

/-- Plancherel's inequality in w, after Cauchy–Schwarz in z. Let each measure ζ(y, w) give mass at
most M to V, and let f(y, w, z) vanish unless z lies in V. The partial Fourier transform in w of the
integral of f over z has square norm at most (c / |ξ|)^(card ι) M times that of f. Here ψ is the
character of the place, c = `kernelBound` and |·| = `modulus`. -/
lemma lintegral_lintegral_fourier_integral_kernel_le [DecidableEq ι] {Y Z : Type}
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞} (ξ : Aˣ)
    {f : (Y × (ι → A)) × Z → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f ((μ.prod volume) ⊗ₘ ζ))
    (h_supp : ∀ p : (Y × (ι → A)) × Z, f p ≠ 0 → p.2 ∈ V)
    (h_fibre : ∀ q : Y × (ι → A), ζ q V ≤ M) :
    ∫⁻ w' : ι → A, ∫⁻ y : Y,
        ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) * ∫ z : Z, f ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.kernelBound / P.modulus ξ) ^ card ι *
        (M * ∫⁻ p : (Y × (ι → A)) × Z, ‖f p‖ₑ ^ 2 ∂(μ.prod volume) ⊗ₘ ζ) := by
  grw [lintegral_lintegral_fourier_le ξ
      hf_meas.stronglyMeasurable.integral_kernel_prod_right'.measurable
      (integrable_integral_kernel hf_meas hf_int),
    lintegral_enorm_integral_kernel_sq_le hf_meas h_supp h_fibre]

/-- The vector with outer coordinates p.1.1, inner coordinates p.1.2 and coordinates p.2 in the
block, along a bijection e of indices. -/
def blockChart {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ) (p : ((η → A) × (ι → A)) × (B → A)) : κ → A :=
  ((p.1.1 ⊕ᵥ p.1.2) ⊕ᵥ p.2) ∘ e.symm

omit [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] P [Fintype κ] [Fintype ι]
  in
/-- A vector lies in the box of R exactly when its three parts do. -/
lemma preimage_blockChart_coordinateBox {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ) (R : Set A) :
    blockChart e ⁻¹' coordinateBox κ R =
      (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R := by
  ext p
  simp [blockChart, e.surjective.forall]

omit [CommRing A] [StarRing A] [TopologicalSpace A] P in
/-- The box of a measurable set is measurable. -/
lemma measurableSet_coordinateBox (κ : Type) [Fintype κ] (hR : MeasurableSet R) :
    MeasurableSet (coordinateBox κ R) :=
  (MeasurableSet.univ_pi fun _ : κ ↦ hR).congr (Set.ext fun x ↦ by simp)

omit [CommRing A] [StarRing A] [TopologicalSpace A] P [Fintype κ] in
/-- If T(y, w, z) ≤ K H(y, w), the integral of H(y, w) over all w is at most D, and each measure
ζ(y, w) gives mass at most M to V, then the integral of T over (S × U) × V is at most K M D μ(S). -/
lemma setLIntegral_le_of_le_comp_fst {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [SFinite (volume : Measure (ι → A))] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {S : Set Y} {U : Set (ι → A)} {V : Set Z}
    {M K D : ℝ≥0∞} {T : (Y × (ι → A)) × Z → ℝ≥0∞} {H : Y × (ι → A) → ℝ≥0∞}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h_fibre : ∀ q : Y × (ι → A), ζ q V ≤ M) (hH : Measurable H)
    (hT : ∀ p : (Y × (ι → A)) × Z, T p ≤ K * H p.1)
    (hD : ∀ y : Y, ∫⁻ w : ι → A, H (y, w) ≤ D) :
    ∫⁻ p : (Y × (ι → A)) × Z in (S ×ˢ U) ×ˢ V, T p ∂(μ.prod volume) ⊗ₘ ζ ≤
      K * (M * (D * μ S)) := by
  calc _ ≤ K * (M * ∫⁻ q : Y × (ι → A) in S ×ˢ univ, H q ∂μ.prod volume) := by
        grw [lintegral_mono hT, lintegral_const_mul _ (by fun_prop),
          setLIntegral_comp_fst_le (hS.prod hU) hV h_fibre hH,
          lintegral_mono_set (prod_mono_right (subset_univ U))]
    _ ≤ K * (M * (D * μ S)) := by
        grw [← prod_restrict, restrict_univ, lintegral_prod _ (by fun_prop), lintegral_mono hD,
          setLIntegral_const]

omit [Fintype n] in
/-- The square of the transform of φ is a measurable function of its variable v. -/
lemma measurable_enorm_integral_fourier_sq [SFinite ρ] {φ : (κ → A) → ℂ} (hφ : Measurable φ)
    (J : Matrix κ κ A) (ξ : A) :
    Measurable fun v : κ → A ↦ ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 :=
  (StronglyMeasurable.integral_prod_right
    (Measurable.stronglyMeasurable (by fun_prop))).measurable.enorm.pow_const 2

omit [Fintype κ] in
/-- The square norm in y of the partial Fourier transform in w of the integral over z of a
measurable f(y', y, w, z) is a measurable function of y' and w'. -/
lemma measurable_lintegral_fourier_integral_kernel {Y Y' Z : Type} [MeasurableSpace Y]
    [MeasurableSpace Y'] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] (ξ : A) {f : Y' → (Y × (ι → A)) × Z → ℂ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun q' : Y' × (ι → A) ↦ ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) *
      ∫ z : Z, f q'.1 ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by
  let g (y' : Y') (q : Y × (ι → A)) : ℂ := ∫ z : Z, f y' (q, z) ∂ζ q
  have hg : Measurable (Function.uncurry g) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := ζ.prodMkLeft Y')
      (f := fun r z ↦ f r.1 (r.2, z)) (Measurable.stronglyMeasurable (by fun_prop))).measurable
  change Measurable fun q' : Y' × (ι → A) ↦
    ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) * g q'.1 (y, w)‖ₑ ^ 2 ∂μ
  refine Measurable.lintegral_prod_right (Measurable.pow_const (Measurable.enorm ?_) 2)
  exact (StronglyMeasurable.integral_prod_right
    (Measurable.stronglyMeasurable (by fun_prop))).measurable

/-- Cauchy–Schwarz in the outer coordinates. Let a chart x(y, w, z) carry (μ × volume) ⊗ ζ to ρ, let
φ(x(y, w, z)) vanish unless y lies in S, and let the product v* J x(y, w, z) be b(y) + w'*w +
a(y, w, z). The square of the transform of φ at v is at most μ(S) times the square norm in y of the
partial Fourier transform at w' of the integral of ψ(ξ a) φ(x) over z. -/
lemma enorm_integral_fourier_sq_le {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} [SFinite μ] {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ]
    {x : (Y × (ι → A)) × Z → κ → A}
    (h_chart : MeasurePreserving x ((μ.prod volume) ⊗ₘ ζ) ρ) {φ : (κ → A) → ℂ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable φ ρ) {S : Set Y}
    (h_supp : ∀ p : (Y × (ι → A)) × Z, φ (x p) ≠ 0 → p.1.1 ∈ S) (ξ : A) (v : κ → A)
    (w' : ι → A) {b : Y → A} {a : (Y × (ι → A)) × Z → A}
    (h_phase : ∀ p : (Y × (ι → A)) × Z,
      star v ⬝ᵥ J *ᵥ x p = b p.1.1 + (star w' ⬝ᵥ p.1.2 + a p)) :
    ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ≤
      μ S * ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) *
        ∫ z : Z, P.ψ (ξ * a ((y, w), z)) * φ (x ((y, w), z)) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by
  have h_meas : Measurable x := h_chart.measurable
  let term (p : (Y × (ι → A)) × Z) : ℂ := P.ψ (ξ * star v ⬝ᵥ J *ᵥ x p) * φ (x p)
  have h_int : Integrable term ((μ.prod volume) ⊗ₘ ζ) :=
    (h_chart.integrable_comp_of_integrable hφ_int).bdd_mul (c := 1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_psi])
  rw [← h_chart.map_eq, integral_map h_meas.aemeasurable (by fun_prop)]
  grw [enorm_integral_prod_compProd_sq_le (by fun_prop) h_int
    fun p hp ↦ h_supp p (right_ne_zero_of_mul hp)]
  simp only [term, h_phase, mul_add, AddChar.map_add_eq_mul, mul_assoc, integral_const_mul,
    enorm_psi_mul, le_refl]

omit [TopologicalSpace A] [MeasureSpace A] [StarRing A] P [Fintype κ] [Fintype ι] [Fintype B'] in
/-- Indices given by an injective map that avoids the inner coordinates and the block of the chart
are outer coordinates. -/
lemma exists_inl_inl_eq_of_injective {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ)
    (h_inj : Function.Injective ((e ∘ inl ∘ inr) ⊕ᵥ (blk' ⊕ᵥ (e ∘ inr)))) (i : B') :
    ∃ k : η, e (inl (inl k)) = blk' i := by
  obtain ⟨(k | k) | k, hk⟩ := e.surjective (blk' i)
  · exact ⟨k, hk⟩
  · have h_eq : (inl k : ι ⊕ (B' ⊕ B)) = inr (inl i) := h_inj hk
    exact absurd h_eq inl_ne_inr
  · have h_eq : (inr (inr k) : ι ⊕ (B' ⊕ B)) = inr (inl i) := h_inj hk
    exact absurd (inr_injective h_eq) inr_ne_inl

omit [TopologicalSpace A] [MeasureSpace A] P in
/-- The product v* J y for v = `blockChart e' p'` and y = `blockChart e p`, two charts with the same
inner indices, where the rows of J at these indices and at the block of v are those of the identity
matrix and `out` locates that block among the outer indices of y. In a triple, p.1.1 is outer, p.1.2
inner and p.2 in the block. The product is that of the block of v with outer coordinates of y, plus
that of the inner coordinates, plus the term of the outer coordinates of v. -/
lemma star_blockChart_dotProduct_mulVec [DecidableEq κ] {η η' : Type} [Fintype η']
    (e : (η ⊕ ι) ⊕ B ≃ κ) (e' : (η' ⊕ ι) ⊕ B' ≃ κ) {J : Matrix κ κ A} {out : B' → η}
    (h_inner : e' ∘ inl ∘ inr = e ∘ inl ∘ inr)
    (h_out : ∀ i : B', e (inl (inl (out i))) = e' (inr i))
    (h_orth : ∀ (i : ι ⊕ B') (k : κ), J (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) k =
      (1 : Matrix κ κ A) (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) k)
    (p' : ((η' → A) × (ι → A)) × (B' → A)) (p : ((η → A) × (ι → A)) × (B → A)) :
    star (blockChart e' p') ⬝ᵥ J *ᵥ blockChart e p =
      star p'.2 ⬝ᵥ p.1.1 ∘ out + (star p'.1.2 ⬝ᵥ p.1.2 +
        star p'.1.1 ⬝ᵥ (J *ᵥ blockChart e p) ∘ e' ∘ inl ∘ inl) := by
  have h_row (i : ι ⊕ B') (x : κ → A) :
      (J *ᵥ x) (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) = x (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) := by
    simp only [mulVec, dotProduct, h_orth i]
    exact congrFun (one_mulVec x) _
  have h_inner_entry (i : ι) : (J *ᵥ blockChart e p) (e' (inl (inr i))) = p.1.2 i := by
    have h_index : e' (inl (inr i)) = e (inl (inr i)) := congrFun h_inner i
    have h_eq : (J *ᵥ blockChart e p) (e (inl (inr i))) = blockChart e p (e (inl (inr i))) :=
      h_row (inl i) _
    rw [h_index, h_eq]
    simp [blockChart]
  have h_block_entry (i : B') : (J *ᵥ blockChart e p) (e' (inr i)) = p.1.1 (out i) := by
    have h_eq : (J *ᵥ blockChart e p) (e' (inr i)) = blockChart e p (e' (inr i)) :=
      h_row (inr i) _
    rw [h_eq, ← h_out]
    simp [blockChart]
  rw [dotProduct, ← e'.sum_comp]
  simp [blockChart.eq_def e', dotProduct, h_inner_entry, h_block_entry, add_comm]

variable [Fintype B]

/-- Let ρ be solved in a block, that is, let it be the volume in the free coordinates times measures
of mass at most M on the box of R in the block, and let inner coordinates off the block be given.
The free coordinates split into the inner ones and the rest, the outer ones. In `blockChart`, ρ is
the volume in the outer and the inner coordinates times such measures. -/
lemma IsSolvedIn.exists_blockChart (h : IsSolvedIn blk ρ R M)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) :
    ∃ (η : Type) (_ : Fintype η) (e : (η ⊕ ι) ⊕ B ≃ κ)
      (ζ : Kernel ((η → A) × (ι → A)) (B → A)) (_ : IsSFiniteKernel ζ),
      e ∘ inl ∘ inr = inner ∧ e ∘ inr = blk ∧ card η = card κ - card ι - card B ∧
      MeasurePreserving (blockChart e) ((volume.prod volume) ⊗ₘ ζ) ρ ∧
      ∀ q : (η → A) × (ι → A), ζ q (coordinateBox B R) ≤ M := by
  classical
  obtain ⟨η₀, _, e₀, ζ, rfl, _, h_chart, h_mass⟩ := h
  -- Each inner index is a free index `j i`, and `f` lists the free indices.
  have h_free (i : ι) : ∃ k : η₀, e₀ (inl k) = inner i := by
    obtain ⟨k | k, hk⟩ := e₀.surjective (inner i)
    · exact ⟨k, hk⟩
    · have h_eq : (inr k : ι ⊕ B) = inl i := h_inj hk
      exact absurd h_eq inr_ne_inl
  choose j hj using h_free
  have hj_inj : Function.Injective j := fun i i' h_eq ↦ by
    have h_eq' : inner i = inner i' := by rw [← hj, ← hj, h_eq]
    have h_index : (inl i : ι ⊕ B) = inl i' := h_inj h_eq'
    exact inl_injective h_index
  obtain ⟨η, _, f, rfl⟩ := exists_equiv_comp_inr_eq hj_inj
  let e : (η ⊕ ι) ⊕ B ≃ κ := (f.sumCongr (.refl B)).trans e₀
  let join (q : (η → A) × (ι → A)) : η₀ → A := (q.1 ⊕ᵥ q.2) ∘ f.symm
  have h_join : MeasurePreserving join (volume.prod volume) volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : η ⊕ ι ↦ A) f.symm).symm _).comp
      measurePreserving_sumElim
  have h_base : MeasurePreserving (Prod.map join id)
      ((volume.prod volume) ⊗ₘ ζ.comap join h_join.measurable) (volume ⊗ₘ ζ) := by
    refine ⟨h_join.measurable.prodMap measurable_id, ext_of_lintegral _ fun F hF ↦ ?_⟩
    have h_meas : Measurable join := h_join.measurable
    rw [lintegral_map hF (by fun_prop), Measure.lintegral_compProd (by fun_prop),
      Measure.lintegral_compProd hF,
      ← h_join.lintegral_comp hF.lintegral_kernel_prod_right']
    simp only [Kernel.comap_apply, Prod.map_apply, id_eq]
  refine ⟨η, inferInstance, e, ζ.comap join h_join.measurable, inferInstance, funext hj, rfl, ?_,
    ?_, fun q ↦ h_mass (join q)⟩
  · rw [← card_congr e, card_sum, card_sum]
    lia
  · suffices h_eq : blockChart e =
        (fun p ↦ (p.1 ⊕ᵥ p.2) ∘ e₀.symm) ∘ Prod.map join id by
      rw [h_eq]
      exact h_chart.comp h_base
    ext p k
    obtain ⟨k | k, rfl⟩ := e₀.surjective k
    · simp [blockChart, e, join]
    · simp [blockChart, e, join]

/-- Let ρ be solved in a block with fibres of mass at most M on the box of R, that is, let it be the
volume in the coordinates off the block times such measures in the block. For a function G of inner
coordinates off the block, the integral over the box of R is at most the volume of the box in the
outer coordinates, times M, times the integral of G over the box in A^ι. -/
theorem IsSolvedIn.setLIntegral_le (h : IsSolvedIn blk ρ R M) (hR : MeasurableSet R)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) {G : (ι → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : κ → A in coordinateBox κ R, G (x ∘ inner) ∂ρ ≤
      volume R ^ (card κ - card ι - card B) * M * ∫⁻ w : ι → A in coordinateBox ι R, G w := by
  obtain ⟨η, _, e, ζ, _, rfl, rfl, h_card, h_chart, h_mass⟩ := h.exists_blockChart h_inj
  calc ∫⁻ x : κ → A in coordinateBox κ R, G (x ∘ e ∘ inl ∘ inr) ∂ρ
    _ = ∫⁻ p : ((η → A) × (ι → A)) × (B → A) in
          (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R, G p.1.2
          ∂(volume.prod volume) ⊗ₘ ζ := by
      rw [← h_chart.setLIntegral_comp_preimage (measurableSet_coordinateBox κ hR) (by fun_prop),
        preimage_blockChart_coordinateBox]
      simp [blockChart, Function.comp_def]
    _ ≤ M * ∫⁻ q : (η → A) × (ι → A) in coordinateBox η R ×ˢ coordinateBox ι R, G q.2
          ∂volume.prod volume :=
      setLIntegral_comp_fst_le (F := fun q : (η → A) × (ι → A) ↦ G q.2)
        ((measurableSet_coordinateBox η hR).prod (measurableSet_coordinateBox ι hR))
        (measurableSet_coordinateBox B hR) h_mass (by fun_prop)
    _ = volume R ^ (card κ - card ι - card B) * M *
          ∫⁻ w : ι → A in coordinateBox ι R, G w := by
      rw [← prod_restrict, lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, restrict_apply_univ, volume_coordinateBox, h_card]
      ring

/-- Let ρ be solved in the block `blk`, meaning it is the volume in the other coordinates times an
s-finite kernel of block measures, each of mass at most M on the box of R (vectors with all
coordinates in R). Let ρ' be solved likewise in `blk'` with M' and a measurable R', and let the
inner coordinates and both blocks be pairwise disjoint. If the rows of J at the inner indices and at
`blk'` are those of the identity, then for a unit ξ the kernel ψ(ξ v* J y), with ψ the character of
the place, multiplies square norms from the box of R with ρ to the box of R' with ρ' by at most
(c / |ξ|) per inner coordinate (c = `kernelBound`, |·| = `modulus`), times M, M' and the volume of R
(resp. R') raised to the number of coordinates outside the inner ones and `blk` (resp. `blk'`). -/
theorem IsSolvedIn.fourierSqNormLe [DecidableEq ι] [DecidableEq κ] (h' : IsSolvedIn blk' ρ' R' M')
    (h : IsSolvedIn blk ρ R M) (hR' : MeasurableSet R')
    (h_inj : Function.Injective (inner ⊕ᵥ (blk' ⊕ᵥ blk))) {J : Matrix κ κ A}
    (h_orth : ∀ (i : ι ⊕ B') (k : κ),
      J ((inner ⊕ᵥ blk') i) k = (1 : Matrix κ κ A) ((inner ⊕ᵥ blk') i) k) (ξ : Aˣ) :
    FourierSqNormLe J ξ ρ' ρ (coordinateBox κ R') (coordinateBox κ R)
      (volume R' ^ (card κ - card ι - card B') * M' * (volume R ^ (card κ - card ι - card B) * M) *
        (P.kernelBound / P.modulus ξ) ^ card ι) := by
  -- As the blocks are disjoint and the rows of J at the block of `v` are those of the identity, the
  -- fibre variables of `v` and of `y` are not paired. So the kernel is a Fourier kernel in the
  -- inner coordinates times phases, and Cauchy–Schwarz handles the rest.
  intro φ hφ_meas hφ_int hφ_supp
  have h_inj' : Function.Injective (inner ⊕ᵥ blk') := by
    simpa [Sum.elim_comp_map] using
      h_inj.comp (Sum.map_injective.2 ⟨Function.injective_id, inl_injective⟩)
  obtain ⟨η', _, e', ζ', _, h_inner', rfl, h_card', h_chart', h_mass'⟩ :=
    h'.exists_blockChart h_inj'
  have h_inj_blk : Function.Injective (inner ⊕ᵥ blk) := by
    simpa [Sum.elim_comp_map] using
      h_inj.comp (Sum.map_injective.2 ⟨Function.injective_id, inr_injective⟩)
  obtain ⟨η, _, e, ζ, _, rfl, rfl, h_card, h_chart, h_mass⟩ := h.exists_blockChart h_inj_blk
  -- The block of `v` consists of outer coordinates of `y`.
  have h_outer : ∀ i : B', ∃ k : η, e (inl (inl k)) = e' (inr i) :=
    exists_inl_inl_eq_of_injective e h_inj
  choose out h_out using h_outer
  -- With the outer coordinates `y'` of `v` fixed, their term `a y'` of the product is a function
  -- of `y`. The term of the block of `v` involves only the outer coordinates of `y`.
  let a (y' : η' → A) (p : ((η → A) × (ι → A)) × (B → A)) : A :=
    star y' ⬝ᵥ (J *ᵥ blockChart e p) ∘ e' ∘ inl ∘ inl
  -- `f y'` is φ times that phase, and `H` the square norm, in the outer coordinates of `y`, of the
  -- Fourier transform in the inner ones of the integral of `f y'` over the block of `y`.
  let f (y' : η' → A) (p : ((η → A) × (ι → A)) × (B → A)) : ℂ :=
    P.ψ (ξ * a y' p) * φ (blockChart e p)
  let H (q' : (η' → A) × (ι → A)) : ℝ≥0∞ := ∫⁻ y : η → A,
    ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) * ∫ z : B → A, f q'.1 ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2
  let c : ℝ≥0∞ := (P.kernelBound / P.modulus ξ) ^ card ι
  let T (v : κ → A) : ℝ≥0∞ := ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2
  have h_chart_meas : Measurable (blockChart e) := h_chart.measurable
  have h_box (p : ((η → A) × (ι → A)) × (B → A)) (hp : φ (blockChart e p) ≠ 0) :
      p ∈ (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R :=
    (preimage_blockChart_coordinateBox e R).subset (hφ_supp _ hp)
  have hH_meas : Measurable H :=
    measurable_lintegral_fourier_integral_kernel (ξ : A) (f := f) (by fun_prop)
  have h_schwarz (p' : ((η' → A) × (ι → A)) × (B' → A)) :
      T (blockChart e' p') ≤ volume (coordinateBox η R) * H p'.1 :=
    enorm_integral_fourier_sq_le h_chart hφ_meas hφ_int (fun p hp ↦ (mem_prod.1 (h_box p hp).1).1)
      ξ (blockChart e' p') _ (b := fun y : η → A ↦ star p'.2 ⬝ᵥ y ∘ out)
      (star_blockChart_dotProduct_mulVec e e' h_inner' h_out h_orth p')
  -- Plancherel's inequality in the inner coordinates, Cauchy–Schwarz in the block of `y`.
  have h_plancherel (y' : η' → A) :
      ∫⁻ w' : ι → A, H (y', w') ≤ c * (M * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ) := by
    have hf_int : Integrable (f y') ((volume.prod volume) ⊗ₘ ζ) :=
      (h_chart.integrable_comp_of_integrable hφ_int).bdd_mul (c := 1)
        (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_psi])
    have h_supp (p : ((η → A) × (ι → A)) × (B → A)) (hp : f y' p ≠ 0) :
        p.2 ∈ coordinateBox B R := by
      obtain ⟨-, h_mem⟩ := h_box p (right_ne_zero_of_mul hp)
      exact h_mem
    grw [lintegral_lintegral_fourier_integral_kernel_le ξ (by fun_prop) hf_int h_supp h_mass,
      ← h_chart.lintegral_comp (by fun_prop)]
    simp only [f, c, enorm_psi_mul, le_refl]
  have : SFinite ρ := by
    rw [← h_chart.map_eq]
    infer_instance
  have h_transform : Measurable T := measurable_enorm_integral_fourier_sq hφ_meas J ξ
  calc ∫⁻ v : κ → A in coordinateBox κ R', T v ∂ρ'
    _ = ∫⁻ p' : ((η' → A) × (ι → A)) × (B' → A) in
          (coordinateBox η' R' ×ˢ coordinateBox ι R') ×ˢ coordinateBox B' R',
          T (blockChart e' p') ∂(volume.prod volume) ⊗ₘ ζ' := by
      rw [← h_chart'.setLIntegral_comp_preimage (measurableSet_coordinateBox κ hR') h_transform,
        preimage_blockChart_coordinateBox]
    _ ≤ volume (coordinateBox η R) * (M' * (c * (M * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ) *
          volume (coordinateBox η' R'))) :=
      setLIntegral_le_of_le_comp_fst (measurableSet_coordinateBox η' hR')
        (measurableSet_coordinateBox ι hR') (measurableSet_coordinateBox B' hR') h_mass' hH_meas
        h_schwarz h_plancherel
    _ = volume R' ^ (card κ - card ι - card B') * M' * (volume R ^ (card κ - card ι - card B) * M) *
          c * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ := by
      rw [volume_coordinateBox, volume_coordinateBox, h_card, h_card']
      ring

end Place

end New.Floors

end GrhPort0

-- New.Spanning.Frames.Levels
section GrhPort1

/-!
# Place data, floor measures and depth

A place datum `F` fixes a unit M, a compact set K and a basis adapted to the frame. The group
measure is built floor by floor: floor `l ≤ ϱ` chooses the frame vector f_l on its quadric and an
element of the Heisenberg group along it, and floor ϱ + 1 carries the measure of H. The letters
Y^(l), K and M are those of the head of `New.Spanning.Frames.Lengths`.

Notions from other files:
* G = `T.G` is the unitary group of `T.splitGram`, a hermitian form with ϱ = `𝔰.ϱ` hyperbolic pairs
  e_a, e*_a; its basis vectors are indexed by `𝔰.BesselIndex`, and n = `𝔰.n` is ϱ + 1.
* G^(l) = `floorGroup l` is the group of isometries that fix the basis vectors of floor below l;
  H = `besselH` is G^(ϱ+1).
* R^(l) = `partialUnitriangularGroup l` is the group of isometries that are unitriangular on the
  first l frame vectors, and U = `besselU` is the Bessel unipotent group.
* `orbitPoint b g` is the vector g⁻¹ f_b, where f_b is the frame vector of floor b, and
  `F.floorQuadricMeasure b` is the measure on the quadric through f_b.
* η_l = `heisenbergMeasure l` is the measure of the Heisenberg group of floor l, and `weylLaw l` is
  a measure carried by the inverse Weyl elements of floor l.

## Main definitions and results

* `New.Floors.PlaceData`, `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.groupMeasure`:
  the data and the measures.
* `New.Floors.PlaceData.IsNear`, `New.Floors.PlaceData.IsStable`,
  `New.Floors.PlaceData.stableProducts`, `New.Floors.PlaceData.depth`,
  `New.Floors.PlaceData.depthWeight`: points near K, stable vectors, their products with e_a, depth
  and the weight.
* `New.Floors.PlaceData.measurePreserving_orbitPoint`: a floor measure maps to the measure of the
  quadric.
* `New.Floors.PlaceData.partialGroupMeasure_mconv_dirac`,
  `New.Floors.PlaceData.lintegral_partialGroupMeasure_weylElem_inv_mul`: invariance on the right,
  and invariance under a Weyl element on the left for the lower floors, for integrals of functions
  fixed on the left by G^(j), when the group measure is Haar.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open Matrix MeasureTheory Measure BesselIndex ENNReal Fintype FloorGroups Place TraceOne Function
  Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

/-!
## Place data, floor measures and their invariance

`New.Floors.descConv σ a i` is the convolution `σ (a + i - 1) ∗ ⋯ ∗ σ a`, and `η_l` is
`New.Floors.Place.heisenbergMeasure l`.
-/

/-- The data of a place: a basis of hyperbolic pairs and orthonormal vectors, the measures of the
top floor and of H, the level M (the field `levelUnit`), the close pairs of vectors, the compact set
K of the group and the set of positions. -/
structure PlaceData extends HyperbolicBasis ι T m where
  /-- The measure of the top floor, on G^(ϱ) = `floorGroup 𝔰.ϱ`. -/
  topFloorMeasure : Measure T.G
  /-- A right invariant measure carried by H = `besselH`; see
  `measureH_mem_and_invariant_and_le_one`. -/
  measureH : Measure T.G
  /-- The level M, a unit by which differences of vectors and frequencies are divided. -/
  levelUnit : Aˣ
  /-- The close pairs (ω₁, ω₂) of vectors. In the place data that are used they are the pairs with
  |ω₁|² + |ω₂|² < 1 at a real place, and those with ω₁ in the lattice and ω₂ ≡ ω₁ modulo M at the
  finite places. -/
  closePairs : Set ((𝔰.BesselIndex → A) × (𝔰.BesselIndex → A))
  /-- The compact set K in the unitary group G. -/
  boxSet : Set T.G
  /-- The positions: the elements of G by which the second point of a pair differs from the
  first. -/
  positions : Set T.G
  /-- The measure `topFloorMeasure` is s-finite. -/
  [sFinite_topFloorMeasure : SFinite topFloorMeasure]
  /-- The measure of H is s-finite. -/
  [sFinite_measureH : SFinite measureH]
  /-- The measure of H is not zero. -/
  [neZero_measureH : NeZero measureH]
  /-- `topFloorMeasure` is carried by G^(ϱ), and σ ↦ σ⁻¹ f_ϱ maps it to the measure of the top
  quadric. -/
  topFloorMeasure_mem_and_map_eq :
      (∀ᵐ x : T.G ∂topFloorMeasure, x ∈ floorGroup 𝔰.ϱ) ∧
      topFloorMeasure.map (orbitPoint 𝔰.top) = toHyperbolicBasis.floorQuadricMeasure 𝔰.top
  /-- The measure of H is carried by H, is invariant under right translation by H, and for every g
  gives mass at most 1 to the h with h g ∈ U K. -/
  measureH_mem_and_invariant_and_le_one :
      (∀ᵐ x : T.G ∂measureH, x ∈ besselH) ∧
      (∀ s ∈ besselH, measureH ∗ₘ dirac s = measureH) ∧
      ∀ g : T.G, measureH {h : T.G | ∃ u ∈ besselU, u * (h * g) ∈ boxSet} ≤ 1
  /-- The level is fixed by the involution. -/
  star_levelUnit : star levelUnit.1 = levelUnit
  /-- The set of close pairs is open, contains 0 and has compact closure. -/
  isOpen_closePairs_and_zero_mem_and_isCompact_closure :
    IsOpen closePairs ∧ 0 ∈ closePairs ∧ IsCompact (closure closePairs)
  /-- The set K is compact and the set of positions is measurable. -/
  isCompact_boxSet_and_measurableSet_positions : IsCompact boxSet ∧ MeasurableSet positions

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

attribute [instance] sFinite_topFloorMeasure sFinite_measureH neZero_measureH

/-- The measure `F.topFloorMeasure` of the top floor is carried by G^(ϱ) = `floorGroup 𝔰.ϱ`. -/
lemma ae_topFloorMeasure_mem_floorGroup (F : PlaceData ι T m) : ∀ᵐ x : T.G ∂F.topFloorMeasure,
  x ∈ floorGroup 𝔰.ϱ :=
  F.topFloorMeasure_mem_and_map_eq.left

/-- The map `orbitPoint 𝔰.top`, σ ↦ σ⁻¹ f_ϱ with f_ϱ = z the last frame vector, carries
`F.topFloorMeasure`, the measure of the top floor that is part of the place data `F`, to
`F.floorQuadricMeasure 𝔰.top`, the measure on the top quadric. -/
lemma map_orbitPoint_topFloorMeasure (F : PlaceData ι T m) :
    F.topFloorMeasure.map (orbitPoint 𝔰.top) = F.floorQuadricMeasure 𝔰.top :=
  F.topFloorMeasure_mem_and_map_eq.right

/-- The measure `F.measureH` is carried by H = `besselH`, the fixer of the hyperbolic pairs and the
last frame vector. -/
lemma ae_measureH_mem_besselH (F : PlaceData ι T m) : ∀ᵐ x : T.G ∂F.measureH, x ∈ besselH :=
  F.measureH_mem_and_invariant_and_le_one.left

/-- The measure `F.measureH` is invariant under right translation by H = `besselH`. -/
lemma measureH_mconv_dirac (F : PlaceData ι T m) {s : T.G} (hs : s ∈ besselH) :
    F.measureH ∗ₘ dirac s = F.measureH := by
  obtain ⟨-, h_right, -⟩ := F.measureH_mem_and_invariant_and_le_one
  exact h_right s hs

/-- For every g, the h with h g ∈ U K, that is u h g ∈ K for some u in U, have mass at most 1 for
`F.measureH`. Here U = `besselU` is the Bessel unipotent group and K = `F.boxSet`. -/
lemma measureH_setOf_mul_mem_boxSet_le_one (g : T.G) :
    F.measureH {h : T.G | ∃ u ∈ besselU, u * (h * g) ∈ F.boxSet} ≤ 1 := by
  obtain ⟨-, -, h_mass⟩ := F.measureH_mem_and_invariant_and_le_one
  exact h_mass g

/-- The measure θ_l of floor l on G^(l). For l ≤ ϱ the map `orbitPoint l` carries it to the quadric
measure `F.floorQuadricMeasure l`, and for l < ϱ it lives on the big cell. Floor n = ϱ + 1 carries
the measure of H, and higher floors a unit mass at 1. -/
def floorMeasure (l : ℕ) : Measure T.G :=
  if l < 𝔰.ϱ then weylLaw l ∗ₘ heisenbergMeasure l
  else if l = 𝔰.ϱ then F.topFloorMeasure
  else if l = 𝔰.n then F.measureH
  else dirac 1

/-- Every floor measure is s-finite. -/
instance : SFinite (F.floorMeasure l) := by
  fun_cases floorMeasure
  all_goals infer_instance

/-- `partialGroupMeasure l i` convolves the Heisenberg and floor measures of the i floors from l on.
For l + i = ϱ + 2 it is invariant under right translation by G^(l)
(`partialGroupMeasure_mconv_dirac`). -/
abbrev partialGroupMeasure : ℕ → ℕ → Measure T.G :=
  descConv fun a : ℕ ↦ heisenbergMeasure a ∗ₘ F.floorMeasure a

/-- The measure (η_{ϱ+1}∗θ_{ϱ+1}) ∗ ⋯ ∗ (η₀∗θ₀) on the unitary group, the convolution over all
floors, where η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. -/
abbrev groupMeasure : Measure T.G := F.partialGroupMeasure 0 (𝔰.ϱ + 2)

/-- The convolution θ_(ϱ+1) ∗ ⋯ ∗ θ_l of the floor measures from l on. It serves to integrate
functions on G^(l) that are left invariant under U ∩ G^(l). -/
@[simp]
abbrev quotientMeasureFrom (l : ℕ) : Measure T.G := descConv F.floorMeasure l (𝔰.ϱ + 2 - l)

/-- A point g is near at j if R^(j) g meets K = `F.boxSet`, where R^(j) =
`partialUnitriangularGroup j`. -/
def IsNear (j : ℕ) (g : T.G) : Prop := ∃ ξ ∈ T.partialUnitriangularGroup j, ξ * g ∈ F.boxSet

/-- The rank 2 m + 2 of a block of orthonormal basis vectors in which the equation of a quadric is
solved. -/
abbrev blockRank (_ : PlaceData ι T m) : ℕ := 2 * m + 2

/-- The indices of the orthonormal basis vectors that remain when two blocks are set aside. These
vectors span the space X'. -/
abbrev FreeIndex : Type := Fin (card ι - 2 * F.blockRank)

/-- The index in ι of a basis vector of X'. These are the first `card ι - 2 * F.blockRank`
orthonormal basis vectors in a fixed numbering of ι. -/
def freeIndex (i : F.FreeIndex) : ι :=
  (equivFin ι).symm (i.castLE (Nat.sub_le (card ι) (2 * F.blockRank)))

/-- The matrix whose columns are the basis vectors of X'; it embeds X' into the space. For a vector
y, we write y_X for the vector of the products of these columns with y. -/
abbrev orthonormalPart : Matrix 𝔰.BesselIndex F.FreeIndex A :=
  fromRows 0 ((F.basisMatrix.toCols₂.toCols₂.toCols₁.submatrix id F.freeIndex).fromRows 0)

/-- A vector ω is short from g and g' if (g⁻¹ ω, g'⁻¹ ω) is a close pair. -/
abbrev IsShortFrom (g g' : T.G) (ω : 𝔰.BesselIndex → A) : Prop :=
  (g⁻¹.val.val *ᵥ ω, g'⁻¹.val.val *ᵥ ω) ∈ F.closePairs

/-- The class of ω in Y^(l) is stable at g and g', with ω as its lift at g: the vector ω is
orthogonal to the e_b, b < l, and (g⁻¹ ω, g'⁻¹ ω') is a close pair for some ω' that agrees with ω
at all indices k with l ≤ `level k` (for l ≤ ϱ, another lift of the class). -/
def IsStable (l : ℕ) (g g' : T.G) (ω : 𝔰.BesselIndex → A) : Prop :=
  IsOrthogonalBelow l ω ∧ ∃ ω' : 𝔰.BesselIndex → A,
    CongrBelow l ω ω' ∧ (g⁻¹.val.val *ᵥ ω, g'⁻¹.val.val *ᵥ ω') ∈ F.closePairs

/-- The set 𝔡_a at the points x and x y: the products ⟨e_a, ω⟩ with the vectors ω of Y^(a) that are
stable at x and x y. In the place data that are used it is a disc at a real place, and at the finite
places a fractional ideal, contained in the integers if x is near at a + 1. -/
def stableProducts (a : Fin 𝔰.ϱ) (x y : T.G) : Set A :=
  (fun ω : 𝔰.BesselIndex → A ↦ ω (eStar a)) ''
    {ω : 𝔰.BesselIndex → A | F.IsStable a x (x * y) ω}

/-- The depth of the vector e_a at the points x and x y: the inverse of the volume of 𝔡_a. In the
place data that are used it is as follows. At the finite places it is the index of the ideal 𝔡_a if
x is near at a + 1 (`New.Floors.IntegralPlace.IsLargeLatticeData.exists_ideal_depth_eq`). At a real
place it is 1 / π times the infimum of |ζ|² at x plus |ζ|² at x y over the duals ζ of e_a in Y^(a)
(`New.Floors.RealPlaceSizes.depth_eq`). -/
def depth (a : Fin 𝔰.ϱ) (x y : T.G) : ℝ≥0∞ := (volume (F.stableProducts a x y))⁻¹

/-- The exponent s of the depths in `depthWeight`: the rank of X' minus (3 n + 1 + m). -/
abbrev volumeExponent : ℕ := card F.FreeIndex - (3 * 𝔰.n + 1 + m)

/-- The weight of length j at the points x and x y: the product of the powers depth^(-s),
s = `F.volumeExponent`, over the first j vectors e_a. -/
def depthWeight (j : ℕ) (x y : T.G) : ℝ≥0∞ :=
  ∏ a : Fin 𝔰.ϱ with a.val < j, (F.depth a x y)⁻¹ ^ F.volumeExponent

/-- The common vectors: the ω in X' that are killed by the rows of v and are short from g
and g z. -/
def commonVectors (g z : T.G) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A) : Set (F.FreeIndex → A) :=
  {ω : F.FreeIndex → A | v *ᵥ ω = 0 ∧ F.IsShortFrom g (g * z) (F.orthonormalPart *ᵥ ω)}

/-- The numbers (⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩) / M for two pairs (ω₁, ω₂), (ω'₁, ω'₂) in `closePairs`. In
the place data that are used they lie in the disc of radius 1 at a real place and are integral at
the finite places. -/
def productDifferences : Set A :=
  {c : A | ∃ z ∈ F.closePairs, ∃ z' ∈ F.closePairs,
    c = F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2)}

/-- The function φ on X' controls the products with the set W of vectors, and its s-th power,
s = `F.volumeExponent`, has integral at most Λ^(99 n (j+1)) over the vectors of size j for the
scale `S`. -/
structure IsCommonBound (S : Size T) (Λ : ℝ≥0∞) (W : Set (F.FreeIndex → A))
    (φ : (F.FreeIndex → A) → ℝ≥0∞) : Prop where
  /-- The function φ is measurable. -/
  measurable : Measurable φ
  /-- φ(u) bounds 1 / vol ⟨u, W⟩. -/
  inv_volume_le (u : F.FreeIndex → A) :
    (volume ((fun ω : F.FreeIndex → A ↦ star u ⬝ᵥ ω) '' W))⁻¹ ≤ φ u
  /-- φ(u) bounds the volume of the numbers c with ⟨c u, W⟩ inside `productDifferences`. -/
  volume_le (u : F.FreeIndex → A) :
    volume {c : A | ∀ ω ∈ W, star (c • u) ⬝ᵥ ω ∈ F.productDifferences} ≤ φ u
  /-- The integral of φ^s over the vectors of size j is at most Λ^(99 n (j+1)). -/
  lintegral_le (j : ℕ) :
    ∫⁻ u : F.FreeIndex → A in S.vecsOfSize j, φ u ^ F.volumeExponent ≤ Λ ^ (99 * 𝔰.n * (j + 1))

/-- The number |g|^(r+1/2), where r = k + 1 + 2 (ϱ - (l + 1)) is the rank of the vector part of the
Heisenberg group of floor l; by default g is the level M. -/
def floorModulus (l : ℕ) (g := F.levelUnit) : ℝ≥0∞ :=
  P.modulus g ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))) * P.modulus g ^ (2⁻¹ : ℝ)

variable {F}

/-- The enumeration of the basis of V_a, the span of the basis vectors of floor at least a: first
the hyperbolic pair e_a, e*_a, then the basis vectors of the higher floors. -/
def floorIndexEnum (a : Fin 𝔰.ϱ) :
    Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → 𝔰.BesselIndex :=
  ![.inl a, eStar a] ⊕ᵥ Subtype.val

/-- The Gram matrix of the basis vectors of floor at least l. -/
def upperGram (l : ℕ) :
    Matrix {i : 𝔰.BesselIndex // l ≤ floorOf i} {i : 𝔰.BesselIndex // l ≤ floorOf i} A :=
  T.splitGram.submatrix Subtype.val Subtype.val

/-- The enumeration `floorIndexEnum a` of the basis of V_a has no repetitions. -/
lemma floorIndexEnum_injective (a : Fin 𝔰.ϱ) : Injective (floorIndexEnum a) := by
  -- the only coincidences to exclude are those of `e_a`, `e*_a` with a higher pair
  suffices (∀ c : Fin 𝔰.ϱ, a < c → a ≠ c) ∧ ∀ c : Fin 𝔰.ϱ, a < c → c ≠ a by
    simpa [floorIndexEnum, Injective] using this
  exact ⟨fun c hc ↦ hc.ne, fun c hc ↦ hc.ne'⟩

/-- The enumeration `floorIndexEnum a` lists exactly the basis indices of floor at least a. -/
lemma mem_range_floorIndexEnum (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    i ∈ Set.range (floorIndexEnum a) ↔ a.val ≤ floorOf i := by
  have h_le (c : Fin 𝔰.ϱ) : c = a ∨ a < c ↔ a ≤ c := by rw [le_iff_eq_or_lt, eq_comm]
  obtain c | (k | z) | c := i
  · -- `e_c` is listed if `c = a` or `a < c`
    simp [floorIndexEnum, h_le]
  · -- the middle indices other than `z` have floor `n`
    have ha : a.val ≤ 𝔰.n := by grind
    simp [floorIndexEnum, ha]
  · -- `z` has floor ϱ
    simp [floorIndexEnum]
  · -- `e*_c` is listed if `c = a` or `a < c`
    simp [floorIndexEnum, h_le]

omit [IsHermitianUnit T.splitGram] [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- In the basis `floorIndexEnum a` of V_a, the form `T.splitGram` is a hyperbolic plane plus the
form `upperGram (a + 1)` on the higher floors. -/
lemma gram_inclMatrix_floorIndexEnum (a : Fin 𝔰.ϱ) :
    (inclMatrix A (floorIndexEnum a))ᴴ * T.splitGram * inclMatrix A (floorIndexEnum a) =
      planeSumGram (upperGram (T := T) (a + 1)) := by
  rw [gram_inclMatrix]
  -- the pair of floor `a` is orthogonal to the higher pairs
  suffices (∀ c : Fin 𝔰.ϱ, a < c → a = c → (1 : A) = 0) ∧
      ∀ c : Fin 𝔰.ϱ, a < c → c = a → (1 : A) = 0 by
    simpa [floorIndexEnum, upperGram, ← ext_iff] using this
  exact ⟨fun c hc h ↦ absurd h hc.ne, fun c hc h ↦ absurd h hc.ne'⟩

/-- For a < ϱ, the measure `F.floorQuadricMeasure a.castSucc` on the quadric h(v, v) = 0 of V_a can
be computed in the basis `floorIndexEnum a`. It is the image, under extension by zero, of the
measure `quadricMeasure` with parameter 0 of a hyperbolic plane plus the form `upperGram (a + 1)` on
the higher floors. -/
lemma floorQuadricMeasure_castSucc_eq_map (a : Fin 𝔰.ϱ) :
    F.floorQuadricMeasure a.castSucc =
      (quadricMeasure (upperGram (T := T) (a + 1)) 0).map
        (inclMatrix A (floorIndexEnum a) *ᵥ ·) := by
  -- Disintegrations of `floorVolume a` along `h(v, v)` are unique, and both sides are the member
  -- at `h(e_a, e_a) = 0` of such a disintegration.
  let E : Matrix 𝔰.BesselIndex (Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}) A :=
    inclMatrix A (floorIndexEnum a)
  have h_left : Eᴴ * E = 1 := by
    simpa [submatrix_one _ (floorIndexEnum_injective a)] using
      gram_inclMatrix (A := A) (floorIndexEnum a) 1
  have h_vol : volume.map (E *ᵥ ·) = floorVolume a.castSucc :=
    map_inclMatrix_eq_floorVolume _ (floorIndexEnum_injective a) (mem_range_floorIndexEnum a)
  have h_herm : (upperGram (T := T) (a + 1)).IsHermitian :=
    IsHermitian.submatrix IsHermitianUnit.conjTranspose_eq _
  have h_dis :
      IsDisintegration (volume.map (E *ᵥ ·)) T.splitGram fun β : skewAdjoint A ↦
        (quadricMeasure (upperGram (T := T) (a + 1)) β).map (E *ᵥ ·) :=
    (isDisintegration_quadricMeasure (T := upperGram (T := T) (a + 1)) h_herm).map
      (gram_inclMatrix_floorIndexEnum a) h_left
  have h_zero :
      skewUnitMul (T.splitGram (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.castSucc)) = 0 := by
    ext
    simp
  rw [← h_zero]
  exact (F.isDisintegration_floorVolume _ h_vol).unique h_dis

/-- Let a < ϱ, let t be a unit, u a vector on the floors above a and β skew. The point ((t, t u), β)
of the chart `flatChart` of the quadric h(v, v) = 0 for a hyperbolic plane plus `upperGram (a + 1)`
is sent by `inclMatrix A (floorIndexEnum a)` to the image of e_a under the product of the Heisenberg
element `heisenbergElem a (u, β)` and the Weyl element `floorWeyl a t`. -/
lemma inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec (a : Fin 𝔰.ϱ) (t : Aˣ)
    (u : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) (β : skewAdjoint A) :
    inclMatrix A (floorIndexEnum a) *ᵥ
        flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      (heisenbergElem (T := T) a (u, β)).val.val *ᵥ
        (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 := by
  have h_weyl : (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 =
      Pi.single (eStar a) t.val := by
    ext i
    simp [floorWeyl, weylOn, level, ← Pi.single_apply, col_apply']
  -- `c = h(u, u)`, written with the Gram matrix of the higher floors or after extension by zero
  set c : A := star u ⬝ᵥ upperGram (T := T) (a + 1) *ᵥ u with hc
  have h_form : star (inclMatrix A Subtype.val *ᵥ u) ⬝ᵥ T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ u
      = c := by
    rw [hc, upperGram, ← gram_inclMatrix, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
  -- the coordinates of the chart point, where `h(t u, t u) = t̄ t c`
  have h_chart : flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      ![(β - element * c) * t, t] ⊕ᵥ t.val • u := by
    have h_cancel : Ring.inverse (star t.val) * star t.val = 1 :=
      Ring.inverse_mul_cancel _ t.isUnit.star
    have h_scale : star (t.val • u) ⬝ᵥ upperGram (T := T) (a + 1) *ᵥ t.val • u =
        star t.val * (t * c) := by
      simp [mulVec_smul, hc, mul_left_comm]
    rw [flatChart, h_scale]
    congr 2
    rw [ZeroMemClass.coe_zero]
    linear_combination (-element * t * c) * h_cancel
  have h_incl (x y : A) (w : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) :
      inclMatrix A (floorIndexEnum a) *ᵥ (![x, y] ⊕ᵥ w) =
        Pi.single (eStar a) y + inclMatrix A Subtype.val *ᵥ w + x • Pi.single (.inl a) 1 := by
    ext i
    simp [floorIndexEnum, inclMatrix, mulVec_apply_eq_sum, Pi.single_apply, Matrix.one_apply,
      add_comm, add_assoc]
    -- the two sums differ only in their `Fintype` instances
    congr!
  rw [h_chart, h_incl, mulVec_smul, h_weyl, heisenbergElem_mulVec, h_form]
  simp [inclMatrix_val_mulVec, ↓splitGram_col]

/-- Let f be the b-th vector of the frame (e_0, …, e_{ϱ-1}, z) = `𝔰.besselFrame`. The map
`orbitPoint b`, σ ↦ σ⁻¹ f, carries the measure `F.floorMeasure b` on the isometries fixing the basis
vectors of floor below b to the measure `F.floorQuadricMeasure b` on the quadric h(v, v) = h(f, f)
in the span of the other basis vectors. -/
lemma measurePreserving_orbitPoint {F : PlaceData ι T m} (b : Fin 𝔰.n) :
    MeasurePreserving (orbitPoint b) (F.floorMeasure b) (F.floorQuadricMeasure b) := by
  refine ⟨by fun_prop, b.lastCases (by simp [floorMeasure, map_orbitPoint_topFloorMeasure]) fun a ↦
               ?_⟩
  -- Below floor ϱ, integrate a test function `Φ` in the flat chart `χ` of the quadric. A chart
  -- point is the value of `orbitPoint` at a point of the big cell, the inverse of `floorWeyl a t`
  -- times a Heisenberg element.
  refine ext_of_lintegral _ fun Φ hΦ ↦ ?_
  let V : Type := {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A
  let χ (t : A) (u : V) (β : skewAdjoint A) : 𝔰.BesselIndex → A :=
    inclMatrix A (floorIndexEnum a) *ᵥ flatChart (upperGram (T := T) (a + 1)) 0 ((t, u), β)
  set d : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) with hd
  -- both integrals are iterated integrals over `t`, the higher floors and the skew elements
  have h_floor : ∫⁻ v, Φ v ∂(F.floorMeasure a.castSucc).map (orbitPoint a.castSucc) =
      ∫⁻ t : A, modulus t ^ d * ∫⁻ u : V, ∫⁻ β : skewAdjoint A,
        Φ (orbitPoint a.castSucc ((floorWeyl a t : T.G)⁻¹ * heisenbergElem a (u, β)))
          ∂P.skewMeasure := by
    -- `fun_prop` has to unfold the measurable space that `volume` carries
    simp (disch := with_unfolding_all fun_prop) [floorMeasure, heisenbergMeasure, lintegral_map,
      mconv, lintegral_prod, lintegral_withDensity_eq_lintegral_mul, hd, V]
  have h_quadric : ∫⁻ v, Φ v ∂F.floorQuadricMeasure a.castSucc =
      ∫⁻ t : A, ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t u β) ∂P.skewMeasure := by
    rw [floorQuadricMeasure_castSucc_eq_map]
    simp (disch := with_unfolding_all fun_prop)
      [lintegral_map, lintegral_prod, volume_eq_prod, χ, V]
  rw [h_floor, h_quadric]
  refine lintegral_congr_of_ae_imp ae_isUnit ?_
  rintro _ ⟨t, rfl⟩
  calc _ = modulus t.val ^ d *
        ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t (t.val • u) β) ∂P.skewMeasure := by
        -- `orbitPoint` inverts, and the inverse of `heisenbergElem a (u, β)` has parameters
        -- `(-u, c - β)` with `c` independent of `β`; both substitutions keep the measure
        rw [← lintegral_neg_eq_self]
        refine congrArg _ (lintegral_congr fun u ↦ ?_)
        let v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ (-u)
        let c : skewAdjoint A := skewPart (element * star v ⬝ᵥ T.splitGram *ᵥ v)
        have h_point (β : skewAdjoint A) :
            orbitPoint a.castSucc ((floorWeyl a t.val : T.G)⁻¹ * heisenbergElem a (-u, β)) =
              χ t (t.val • u) (c - β) := by
          refine .trans ?_ (inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec a t u (c - β)).symm
          rw [mulVec_mulVec]
          simp [orbitPoint, heisenbergElem_inv, c, v]
        simp only [h_point]
        exact lintegral_sub_left_eq_self (fun β : skewAdjoint A ↦ Φ (χ t (t.val • u) β)) c
    _ = ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t u β) ∂P.skewMeasure := by
      -- scaling the higher floors by `t` has modulus `modulus t` to the power of their dimension
      have h_scale : (volume : Measure V).map (t.val • ·) = (modulus t.val ^ d)⁻¹ • volume := by
        simpa [↓card_subtype_succ_le_floorOf_eq, smul_mulVec] using
          map_mulVec_volume _ (t.val • (1 : Matrix {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} _ A))
            (by simp [t.isUnit.pow])
      rw [eq_comm, lintegral_eq_mul_lintegral_map h_scale (by simp) (by simp),
        lintegral_map (by fun_prop) (by fun_prop)]

/-- For a floor `b : Fin 𝔰.n`, that is b ≤ ϱ, and s in G^(b) = `floorGroup b`, the map σ ↦ s σ⁻¹ f,
with f the frame vector of floor b, carries the floor measure `F.floorMeasure b` to the quadric
measure `F.floorQuadricMeasure b`. -/
lemma measurePreserving_mulVec_orbitPoint {s : T.G} {F : PlaceData ι T m} (b : Fin 𝔰.n)
    (hs : s ∈ floorGroup b) :
    MeasurePreserving (s *ᵥ orbitPoint b ·) (F.floorMeasure b) (F.floorQuadricMeasure b) := by
  -- `s` preserves `floorVolume b` and the form, hence the disintegration along the form.
  let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := s
  have h_incl : MeasurePreserving
      (fun v : {i : 𝔰.BesselIndex // b ≤ floorOf i} → A ↦ inclMatrix A Subtype.val *ᵥ v)
      volume (floorVolume b) :=
    (by fun_prop : Measurable _).measurePreserving volume
  -- extension by zero intertwines `M` with its block on the floors from `b` on
  have h_vol : MeasurePreserving (M *ᵥ ·) (floorVolume b) (floorVolume b) :=
    h_incl.of_semiconj (measurePreserving_floor_block_mulVec hs)
      (inclMatrix_mulVec_floor_block b.is_le hs) (by fun_prop)
  have h_form : Mᴴ * T.splitGram * M = T.splitGram := s.prop
  have h_inv : s⁻¹.val.val * M = 1 := s.val.inv_mul
  have h_image : IsDisintegration ((floorVolume b).map (M *ᵥ ·)) T.splitGram
      fun β : skewAdjoint A ↦ (F.floorQuadricMeasure b β).map (M *ᵥ ·) :=
    (F.isDisintegration_floorVolume b rfl).map h_form h_inv
  have h_same : IsDisintegration ((floorVolume b).map (M *ᵥ ·)) T.splitGram
      fun β : skewAdjoint A ↦ F.floorQuadricMeasure b β :=
    F.isDisintegration_floorVolume b h_vol.map_eq
  have h_quadric :
      MeasurePreserving (M *ᵥ ·) (F.floorQuadricMeasure b) (F.floorQuadricMeasure b) :=
    { measurable := h_vol.measurable, map_eq := h_image.unique h_same }
  exact h_quadric.comp (measurePreserving_orbitPoint b)

/-- The measure θ_l = `F.floorMeasure l` of floor l is concentrated on the group
G^(l) = `floorGroup l`: almost every `x` lies in `floorGroup l`. -/
lemma ae_floorMeasure_mem : ∀ᵐ x : T.G ∂F.floorMeasure l, x ∈ floorGroup l := by
  fun_cases floorMeasure
  · -- below floor ϱ, both factors are carried by G^(l)
    have h_heisenberg : ∀ᵐ x : T.G ∂heisenbergMeasure l, x ∈ floorGroup l :=
      ae_mem_floorUnipotent.mono fun x hx ↦ hx.1
    have h_weyl : ∀ᵐ x : T.G ∂weylLaw l, x ∈ floorGroup l := by
      simp [ae_map_iff measurable_floorWeyl.fun_inv.aemeasurable, measurableSet_floorGroup]
    exact ae_mem_mconv h_weyl h_heisenberg measurableSet_floorGroup
  -- floors ϱ and ϱ + 1 carry `F.topFloorMeasure` and `F.measureH`, the higher ones the Dirac
  -- measure at 1
  case case2 h_floor => simp [ae_topFloorMeasure_mem_floorGroup, h_floor]
  case case3 h_floor => simp [ae_measureH_mem_besselH, h_floor]
  case case4 => simp

/-- Congruence rule for integrals over floor `l`: since `F.floorMeasure l` is carried by the group
G^(l) = `floorGroup l`, the integrand may be changed outside G^(l). -/
@[congr]
lemma lintegral_floorMeasure_congr {μ : Measure T.G} (hμ : F.floorMeasure l = μ)
    (h_eq : ∀ σ ∈ floorGroup l, f σ = Φ σ) :
    lintegral (F.floorMeasure l) f = lintegral μ Φ := by
  rw [← hμ]
  exact lintegral_congr_of_ae_imp ae_floorMeasure_mem h_eq

/-- The measure of floor `𝔰.n = ϱ + 1` is the measure of H. -/
@[simp]
lemma floorMeasure_top : F.floorMeasure 𝔰.n = F.measureH := by simp [floorMeasure]

/-- The convolution θ_{ϱ+1} ∗ ⋯ ∗ θ_l of the floor measures from floor `l` on is the convolution
from floor `l + 1` on, convolved with θ_l = `F.floorMeasure l`. -/
lemma quotientMeasureFrom_eq_succ_mconv :
    F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by
  obtain hl | hl : l < 𝔰.ϱ + 2 ∨ 𝔰.ϱ + 2 ≤ l := lt_or_ge l (𝔰.ϱ + 2)
  · rw [quotientMeasureFrom, show 𝔰.ϱ + 2 - l = 𝔰.ϱ + 2 - (l + 1) + 1 by lia, descConv]
  · -- all three measures are the Dirac measure at 1
    have h_dirac : F.floorMeasure l = dirac 1 := by grind [floorMeasure]
    rw [h_dirac, mconv_dirac_one, quotientMeasureFrom, quotientMeasureFrom,
      Nat.sub_eq_zero_of_le hl,
      Nat.sub_eq_zero_of_le (hl.trans l.le_succ), descConv, descConv]

/-- Let l < ϱ = `𝔰.ϱ`, the number of hyperbolic pairs, and let θ_a = `F.floorMeasure a`. Then
θ_{l+i} ∗ ⋯ ∗ θ_l equals `weylLaw l` ∗ (θ_{l+i} ∗ ⋯ ∗ θ_{l+1}) ∗ η_l. Here `weylLaw l` is carried by
the inverses of the elements `floorWeyl l c` that swap the lines of e_l and e*_l, and
η_l = `heisenbergMeasure l` is the Haar measure of the Heisenberg group attached to e_l. -/
lemma descConv_floorMeasure_succ {F : PlaceData ι T m} (h : l < 𝔰.ϱ) :
    descConv F.floorMeasure l (i + 1) =
      (weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i) ∗ₘ heisenbergMeasure l := by
  -- `weylLaw l` commutes with the higher floors, which are carried by `G^(l+1)`
  have h_comm :
      descConv F.floorMeasure (l + 1) i ∗ₘ weylLaw l =
        weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i := by
    refine mconv_comm_of_ae ((ae_descConv_mem ae_floorMeasure_mem).mono fun s hs ↦ ?_)
    have h_commute (c : A) : (floorWeyl l c : T.G)⁻¹ * s = s * (floorWeyl l c)⁻¹ :=
      (commute_weylOn (by lia) hs).inv_left.eq
    simp (disch := fun_prop) [dirac_mconv, mconv_dirac, Measure.map_map, comp_def, h_commute]
  rw [descConv, floorMeasure, ite_eq_left h, ← mconv_assoc, h_comm]

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let j < ϱ and let w_j(c) = `floorWeyl j c` be the Weyl element of floor j with unit parameter
c. The diagonal elements `weylRatio (j + 1) p q` and `weylRatio j p q`, with entries p_a / q_a at
the e_a, differ by a factor that takes w_j((p_j / q_j) c)⁻¹ to w_j(c)⁻¹. -/
lemma weylRatio_succ_mul_floorWeyl_inv (hj : j < 𝔰.ϱ) (p q : ℕ → Aˣ) (c : Aˣ) :
    weylRatio (j + 1) p q * (floorWeyl j ((p j / q j).val * c : A))⁻¹ =
      (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) := by
  -- Compare the entries: both sides are a diagonal matrix times a monomial matrix. The `simp` call
  -- writes the entries as case distinctions on the floor and level of the two indices.
  ext a b
  simp [coe_weylRatio, floorWeyl, weylOn, division_def, Ring.mul_inverse_rev]
  grind [Units.inv_mul, =_ star_mul, oppositeIndex_involutive_and_floorOf_level]

/-- Let j ≤ ϱ = `𝔰.ϱ`, the number of hyperbolic pairs e_a, e*_a, and let `weylRatio j p q` be the
diagonal isometry that scales e_a by p_a / q_a for a < j. Left translation by it multiplies the
integral of a measurable Φ ≥ 0 for `F.quotientMeasureFrom 0`, the convolution of all the measures
`F.floorMeasure a`, by the product over a < j of |p_a / q_a| ^ (k + 2 (ϱ - a)). Here k = `𝔰.k` and
|·| is the `modulus` of the ring `A`, the factor by which a unit scales its volume. -/
lemma lintegral_weylRatio_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} {p q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ)
    (hΦ : Measurable Φ) :
    ∫⁻ x : T.G, Φ (weylRatio j p q * x) ∂F.quotientMeasureFrom 0 =
      (∏ a ∈ Finset.range j, modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))) *
        ∫⁻ x : T.G, Φ x ∂F.quotientMeasureFrom 0 := by
  induction j with
  | zero => simp [weylRatio]
  | succ j ih =>
    -- split off the Weyl element of floor `j`; `μ` is the rest of the convolution
    let μ : Measure T.G :=
      descConv F.floorMeasure (j + 1) (𝔰.ϱ - j + 1) ∗ₘ heisenbergMeasure j ∗ₘ
        descConv F.floorMeasure 0 j
    have hμ : F.quotientMeasureFrom 0 = weylLaw j ∗ₘ μ := by
      rw [quotientMeasureFrom, show 𝔰.ϱ + 2 - 0 = j + (𝔰.ϱ - j + 1 + 1) by lia,
        descConv_add, zero_add, descConv_floorMeasure_succ hj, mconv_assoc, mconv_assoc]
    -- integrate first over the parameter `c` of that Weyl element
    have h_split (Ψ : T.G → ℝ≥0∞) (hΨ : Measurable Ψ) :
        ∫⁻ x : T.G, Ψ x ∂F.quotientMeasureFrom 0 =
          ∫⁻ c : A, P.modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (j + 1))) *
            ∫⁻ y : T.G, Ψ ((floorWeyl j c)⁻¹ * y) ∂μ := by
      rw [hμ, lintegral_mconv hΨ, lintegral_map (by fun_prop) (by fun_prop),
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
    -- rescaling the parameter of the Weyl element by `r` absorbs the new factor
    set r : Aˣ := p j / q j with hr
    have h_shift (c : Aˣ) :
        weylRatio (j + 1) p q * (floorWeyl j (r * c : A))⁻¹ =
          (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) :=
      weylRatio_succ_mul_floorWeyl_inv hj p q c
    have h_exp : 𝔰.k + 2 * (𝔰.ϱ - j) = 𝔰.k + 1 + 2 * (𝔰.ϱ - (j + 1)) + 1 := by lia
    have hΦ_shift (n : ℕ) : Measurable fun x : T.G ↦ Φ (weylRatio n p q * x) := by fun_prop
    -- by induction it suffices to compare the translations by the elements of length `j + 1`, `j`
    rw [Finset.prod_range_succ_comm, ← hr, mul_assoc, ← ih (by lia), h_split _ (hΦ_shift (j + 1)),
      h_split _ (hΦ_shift j)]
    -- substitute `r * c` for `c` on the left, which costs the factor `modulus r`
    rw [lintegral_eq_mul_lintegral_map (map_mul_volume r) (modulus_ne_zero r) (modulus_ne_top r),
      lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    -- almost every parameter is a unit, where `h_shift` applies
    refine lintegral_congr_ae (ae_isUnit.mono ?_)
    rintro _ ⟨c, rfl⟩
    simp [h_exp, h_shift, mul_pow, ← mul_assoc, pow_succ']

/-- Let S be a subgroup that contains G^(l) = `floorGroup l`, the isometries fixing the basis
vectors of floor below l, and let R^(l) = `partialUnitriangularGroup l` be the group of the
isometries unitriangular on the first l frame vectors. If f ≥ 0 is measurable and left invariant
under R^(l+1) ∩ S, its integral for the measure `F.floorMeasure l` on G^(l) does not change under
right translation by an element s of R^(l) ∩ S. -/
lemma lintegral_floorMeasure_mul_right {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}
    {F : PlaceData ι T m} (hS : floorGroup l ≤ S)
    (hf_inv : (partialUnitriangularGroup (l + 1) ⊓ S).FixesLeft f)
    (hs : s ∈ partialUnitriangularGroup l ⊓ S) (hf : Measurable f := by fun_prop) :
    ∫⁻ x : T.G, f (x * s) ∂F.floorMeasure l = ∫⁻ x : T.G, f x ∂F.floorMeasure l := by
  obtain ⟨hs_unitri, hsS⟩ : s ∈ partialUnitriangularGroup l ∧ s ∈ S := Subgroup.mem_inf.mp hs
  obtain ⟨γ, hγ, ν, hν, rfl⟩ : ∃ γ ∈ floorGroup l, ∃ ν ∈ unipotentBelow l, s = γ * ν :=
    exists_floorGroup_mul_unipotentBelow hs_unitri
  -- The factor ν drops out: x γ ν = ((x γ) ν (x γ)⁻¹) x γ, and f is invariant under the conjugate.
  have h_drop (x : T.G) (hx : x ∈ floorGroup l) : f (x * (γ * ν)) = f (x * γ) := by
    have h_unitri : x * γ * ν * (x * γ)⁻¹ ∈ partialUnitriangularGroup (l + 1) :=
      unipotentBelow_le_partialUnitriangularGroup (conj_mem_unipotentBelow (mul_mem hx hγ) hν)
    have h_mem : x * γ * ν * (x * γ)⁻¹ ∈ S := by
      rw [mul_assoc x γ]
      exact mul_mem (mul_mem (hS hx) hsS) (inv_mem (hS (mul_mem hx hγ)))
    calc f (x * (γ * ν)) = f (x * γ * ν * (x * γ)⁻¹ * (x * γ)) := by
          rw [inv_mul_cancel_right, mul_assoc]
      _ = f (x * γ) := hf_inv _ ⟨h_unitri, h_mem⟩ (x * γ)
  rw [lintegral_floorMeasure_congr rfl h_drop]
  obtain h | rfl | h := lt_trichotomy l 𝔰.n
  · -- On G^(l), `f = f₀ ∘ orbitPoint b`; the points of `x` and of `x γ` differ by the action of
    -- `γ⁻¹`, and both maps carry the floor measure to the same quadric measure.
    let b : Fin 𝔰.n := ⟨l, h⟩
    obtain ⟨f₀, hf₀, hf_eq⟩ : ∃ f₀ : (𝔰.BesselIndex → A) → ℝ≥0∞,
        Measurable f₀ ∧ ∀ x ∈ floorGroup l, f x = f₀ (orbitPoint b x) :=
      exists_factor_orbitPoint b hf fun t ⟨ht_unitri, ht⟩ ↦ hf_inv t ⟨ht_unitri, hS ht⟩
    calc ∫⁻ x : T.G, f (x * γ) ∂F.floorMeasure l
        = ∫⁻ x : T.G, f₀ ((γ⁻¹ : T.G) *ᵥ orbitPoint b x) ∂F.floorMeasure l := by
          refine lintegral_floorMeasure_congr rfl fun x hx ↦ ?_
          rw [hf_eq _ (mul_mem hx hγ), orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev,
            Subgroup.coe_mul, Units.val_mul]
      _ = ∫⁻ v : 𝔰.BesselIndex → A, f₀ v ∂F.floorQuadricMeasure b :=
          (measurePreserving_mulVec_orbitPoint b (inv_mem hγ)).lintegral_comp hf₀
      _ = ∫⁻ x : T.G, f₀ (orbitPoint b x) ∂F.floorMeasure l :=
          ((measurePreserving_orbitPoint b).lintegral_comp hf₀).symm
      _ = ∫⁻ x : T.G, f x ∂F.floorMeasure l := (lintegral_floorMeasure_congr rfl hf_eq).symm
  · -- on the last floor G^(l) is H, under which `F.measureH` is right invariant
    rw [floorMeasure_top, ← lintegral_mconv_dirac, F.measureH_mconv_dirac (by simpa using hγ)]
  · -- above the last floor the group G^(l) is trivial
    have hγ_one : γ = 1 := by simpa [floorGroup_eq_bot h] using hγ
    simp [hγ_one]

/-- The convolution `F.partialGroupMeasure l i` of the Heisenberg and floor measures of the `i`
floors from `l` on is carried by G^(l) = `floorGroup l`, the isometries fixing the basis vectors of
floor below `l`. -/
lemma ae_partialGroupMeasure_mem {F : PlaceData ι T m} :
    ∀ᵐ x : T.G ∂F.partialGroupMeasure l i, x ∈ floorGroup l := by
  have h_heisenberg {a : ℕ} : ∀ᵐ x : T.G ∂heisenbergMeasure a, x ∈ floorGroup a :=
    ae_mem_floorUnipotent.mono fun x hx ↦ hx.1
  exact ae_descConv_mem (ae_mem_mconv h_heisenberg ae_floorMeasure_mem)

/-- Let η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. If l + i = ϱ + 2, the convolution
(η_{ϱ+1}∗θ_{ϱ+1}) ∗ ⋯ ∗ (η_l∗θ_l) of i factors is invariant under right translation by every s in
G^(l) = `floorGroup l`. -/
lemma partialGroupMeasure_mconv_dirac {s : T.G} {F : PlaceData ι T m} (h : l + i = 𝔰.ϱ + 2)
    (hs : s ∈ floorGroup l) :
    F.partialGroupMeasure l i ∗ₘ dirac s = F.partialGroupMeasure l i := by
  induction i generalizing l s with
  | zero =>
    have hl : 𝔰.ϱ + 2 ≤ l := by lia
    have hs_one : s = 1 := by simpa [floorGroup_eq_bot hl] using hs
    rw [hs_one, mconv_dirac_one]
  | succ i ih =>
    -- Write the measure as `ρ ∗ₘ F.floorMeasure l` and apply `lintegral_floorMeasure_mul_right` to
    -- the `ρ`-average of a test function.
    let ρ : Measure T.G := F.partialGroupMeasure (l + 1) i ∗ₘ heisenbergMeasure l
    have h_split : F.partialGroupMeasure l (i + 1) = ρ ∗ₘ F.floorMeasure l := by
      rw [partialGroupMeasure, descConv, mconv_assoc]
    -- An element `t` of `R^(l+1) ∩ G^(l)` is `u * n` with `u` in `G^(l+1)`, absorbed by induction,
    -- and `n` in the Heisenberg group of floor `l`, absorbed by `heisenbergMeasure l`.
    have hρ_right (t : T.G) (ht : t ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
        ρ ∗ₘ dirac t = ρ := by
      obtain ⟨u, hu, n, hn, rfl⟩ :
          ∃ u ∈ floorGroup (l + 1), ∃ n ∈ floorUnipotent l, t = u * n :=
        exists_floorGroup_mul_floorUnipotent ht
      obtain ⟨hn_right, -⟩ := heisenbergMeasure_mconv_dirac hn
      have hu_right : F.partialGroupMeasure (l + 1) i ∗ₘ dirac u = F.partialGroupMeasure (l + 1)
        i :=
        ih (by lia) hu
      calc ρ ∗ₘ dirac (u * n)
          = F.partialGroupMeasure (l + 1) i ∗ₘ (heisenbergMeasure l ∗ₘ dirac u) ∗ₘ dirac n := by
            simp only [ρ, ← dirac_mconv_dirac, mconv_assoc]
        _ = (F.partialGroupMeasure (l + 1) i ∗ₘ dirac u) ∗ₘ (heisenbergMeasure l ∗ₘ dirac n) := by
            simp only [← dirac_mconv_heisenbergMeasure_comm hu, mconv_assoc]
        _ = ρ := by rw [hu_right, hn_right]
    refine ext_of_lintegral _ fun f hf ↦ ?_
    let avg (y : T.G) : ℝ≥0∞ := ∫⁻ x : T.G, f (x * y) ∂ρ
    have h_inv : (partialUnitriangularGroup (l + 1) ⊓ floorGroup l).FixesLeft avg := by
      intro t ht g
      simp only [avg, ← lintegral_mconv_dirac, ← dirac_mconv_dirac, ← mconv_assoc, hρ_right t ht]
    calc ∫⁻ x : T.G, f x ∂(F.partialGroupMeasure l (i + 1) ∗ₘ dirac s)
        = ∫⁻ y : T.G, avg (y * s) ∂F.floorMeasure l := by
          rw [lintegral_mconv_dirac, h_split, lintegral_mconv_symm (by fun_prop)]
          simp only [avg, mul_assoc]
      _ = ∫⁻ y : T.G, avg y ∂F.floorMeasure l :=
          lintegral_floorMeasure_mul_right le_rfl h_inv
            ⟨mem_partialUnitriangularGroup_of_mem_floorGroup hs, hs⟩
      _ = ∫⁻ x : T.G, f x ∂F.partialGroupMeasure l (i + 1) := by
        rw [h_split, lintegral_mconv_symm hf]

/-- The group measure, the convolution over all floors, is right invariant. -/
instance isMulRightInvariant_groupMeasure : F.groupMeasure.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    -- G^(0) is the whole group
    have hg : g ∈ floorGroup 0 := by simp
    rw [← mconv_dirac, groupMeasure, partialGroupMeasure_mconv_dirac (zero_add (𝔰.ϱ + 2)) hg]

/-- Let η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. The measure
`F.partialGroupMeasure 0 j` = (η_{j−1}∗θ_{j−1}) ∗ ⋯ ∗ (η₀∗θ₀) equals the ascending convolution η₀ ∗
⋯ ∗ η_{j−1} convolved with the descending convolution θ_{j−1} ∗ ⋯ ∗ θ₀. -/
lemma partialGroupMeasure_zero_eq {F : PlaceData ι T m} :
    F.partialGroupMeasure 0 j = ascConv heisenbergMeasure j ∗ₘ descConv F.floorMeasure 0 j := by
  induction j with
  | zero => simp [descConv, ascConv]
  | succ j ih =>
    -- `F.floorMeasure j` is carried by `floorGroup j`, so it commutes with the lower
    -- `heisenbergMeasure`.
    have h_comm :
        F.floorMeasure j ∗ₘ ascConv heisenbergMeasure j =
          ascConv heisenbergMeasure j ∗ₘ F.floorMeasure j :=
      mconv_comm_of_ae (F.ae_floorMeasure_mem.mono ascConv_heisenbergMeasure_dirac_comm)
    calc F.partialGroupMeasure 0 (j + 1)
        = (heisenbergMeasure j ∗ₘ F.floorMeasure j) ∗ₘ F.partialGroupMeasure 0 j := by
          simp only [partialGroupMeasure, descConv_succ]
      _ = heisenbergMeasure j ∗ₘ ((F.floorMeasure j ∗ₘ ascConv heisenbergMeasure j) ∗ₘ
            descConv F.floorMeasure 0 j) := by
          simp only [ih, mconv_assoc]
      _ = ascConv heisenbergMeasure (j + 1) ∗ₘ descConv F.floorMeasure 0 (j + 1) := by
          simp only [h_comm, descConv_succ, ascConv_heisenbergMeasure_succ, mconv_assoc]

/-- The measure θ_l = `F.floorMeasure l` of every floor of the place datum `F` is non-zero. -/
lemma floorMeasure_ne_zero {F : PlaceData ι T m} (l : ℕ) : F.floorMeasure l ≠ 0 := by
  obtain hl | rfl | hl : l < 𝔰.n ∨ l = 𝔰.n ∨ 𝔰.n < l := lt_trichotomy l 𝔰.n
  · -- the measure maps onto a non-zero quadric measure
    have h_map : (F.floorMeasure l).map (orbitPoint ⟨l, hl⟩) = F.floorQuadricMeasure ⟨l, hl⟩ :=
      (measurePreserving_orbitPoint ⟨l, hl⟩).map_eq
    have h_quadric : F.floorQuadricMeasure ⟨l, hl⟩ ≠ 0 := by
      simp (disch := fun_prop) [NeZero.ne]
    intro h_zero
    rw [h_zero, Measure.map_zero] at h_map
    exact h_quadric h_map.symm
  · rw [floorMeasure_top]
    exact NeZero.ne F.measureH
  · have h_dirac : F.floorMeasure l = dirac 1 := by grind [floorMeasure]
    rw [h_dirac]
    exact dirac_ne_zero

/-- The measure `F.partialGroupMeasure l i` of the place data `F` is non-zero. It is the convolution
of the measures `heisenbergMeasure a` and `F.floorMeasure a` over the `i` floors l ≤ a < l + i.
Floor a < ϱ is the hyperbolic pair e_a, e*_a, floor ϱ is z, and floor ϱ + 1 holds the other middle
vectors. -/
lemma partialGroupMeasure_ne_zero {F : PlaceData ι T m} : F.partialGroupMeasure l i ≠ 0 := by
  have h_heis (a : ℕ) : (heisenbergMeasure a : Measure T.G) ≠ 0 := by
    obtain ha | ha : a < 𝔰.ϱ ∨ 𝔰.ϱ ≤ a := lt_or_ge a 𝔰.ϱ
    · -- it is a factor of `F.floorMeasure a`
      intro h_zero
      apply F.floorMeasure_ne_zero a
      rw [floorMeasure, ite_eq_left ha, h_zero, mconv_zero]
    · rw [heisenbergMeasure_eq_dirac_one ha]
      exact dirac_ne_zero
  -- the total mass of a convolution is the product of the total masses
  have h_univ (μ μ' : Measure T.G) [SFinite μ] [SFinite μ'] :
      (μ ∗ₘ μ') Set.univ = μ Set.univ * μ' Set.univ := by
    simp [mconv_apply_eq_lintegral .univ]
  rw [← measure_univ_ne_zero]
  induction i generalizing l with
  | zero => simp [descConv]
  | succ i ih =>
    have h_mass : F.partialGroupMeasure l (i + 1) Set.univ = F.partialGroupMeasure (l + 1) i
      Set.univ *
        (heisenbergMeasure (T := T) l Set.univ * F.floorMeasure l Set.univ) := by
      rw [partialGroupMeasure, descConv, h_univ, h_univ]
    rw [h_mass]
    refine mul_ne_zero ih ?_
    simp [h_heis, floorMeasure_ne_zero]

/-- Let the measure `F.groupMeasure` on the unitary group, the convolution over all floors, be a
Haar measure and equal `ρ ∗ ν`, with `ρ` carried by the subgroup `S`, right invariant under `S` and
commuting with the unit mass at `s`. Then left translation by `s` does not change the `ν`-integral
of a measurable `Φ ≥ 0` that is invariant under left translation by `S` (`S.FixesLeft Φ`). -/
lemma lintegral_mul_left_eq_of_factor {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ] {s : T.G}
    {S : Subgroup T.G} {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} [F.groupMeasure.IsHaarMeasure]
    (h_factor : F.groupMeasure = ρ ∗ₘ ν) (hρ_mem : ∀ᵐ y : T.G ∂ρ, y ∈ S)
    (hρ_right : ∀ t ∈ S, ρ ∗ₘ dirac t = ρ) (hs : dirac s ∗ₘ ρ = ρ ∗ₘ dirac s) (hΦ : Measurable Φ)
    (hΦ_inv : S.FixesLeft Φ) :
    ∫⁻ g : T.G, Φ (s * g) ∂ν = lintegral ν Φ := by
  -- Take `f > 0` integrable for `F.groupMeasure`. For any `μ` with `F.groupMeasure = ρ ∗ₘ μ`, the
  -- integral of `Φ` for `μ` is the integral for `F.groupMeasure` of `Φ * f` divided by the
  -- `ρ`-average of `f`, an expression that does not mention `μ`.
  obtain ⟨f, hf_pos, hf, hf_int⟩ : ∃ f : T.G → NNReal,
      (∀ x : T.G, 0 < f x) ∧ Measurable f ∧ ∫⁻ x : T.G, f x ∂F.groupMeasure < ∞ :=
    exists_pos_lintegral_lt_of_sigmaFinite F.groupMeasure top_ne_zero
  let avg (g : T.G) : ℝ≥0∞ := ∫⁻ y : T.G, f (y * g) ∂ρ
  have h_avg (y : T.G) (hy : y ∈ S) (g : T.G) : avg (y * g) = avg g :=
    calc ∫⁻ x : T.G, f (x * (y * g)) ∂ρ
        = ∫⁻ x : T.G, f (x * g) ∂(ρ ∗ₘ dirac y) := by
          rw [lintegral_mconv_dirac]
          simp only [mul_assoc]
      _ = avg g := by rw [hρ_right y hy]
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact F.partialGroupMeasure_ne_zero (h_factor.trans (zero_mconv ν))
  have h_avg_ne (g : T.G) : avg g ≠ 0 := by
    have hf_ne (x : T.G) : f x ≠ 0 := (hf_pos x).ne'
    simpa (disch := fun_prop) [avg, EventuallyEq, hf_ne] using hρ
  have h_formula (μ : Measure T.G) [SFinite μ] (hμ : F.groupMeasure = ρ ∗ₘ μ) :
      ∫⁻ x : T.G, Φ x / avg x * f x ∂F.groupMeasure = lintegral μ Φ := by
    rw [hμ, lintegral_mconv_symm (by fun_prop)] at hf_int ⊢
    have h_avg_lt : ∀ᵐ g : T.G ∂μ, avg g < ∞ := ae_lt_top (by fun_prop) hf_int.ne
    refine lintegral_congr_ae (h_avg_lt.mono fun g hg ↦ ?_)
    calc ∫⁻ y : T.G, Φ (y * g) / avg (y * g) * f (y * g) ∂ρ
        = ∫⁻ y : T.G, Φ g / avg g * f (y * g) ∂ρ :=
          lintegral_congr_ae (hρ_mem.mono fun y hy ↦ by simp only [hΦ_inv y hy g, h_avg y hy])
      _ = Φ g / avg g * avg g := lintegral_const_mul _ (by fun_prop)
      _ = Φ g := ENNReal.div_mul_cancel (h_avg_ne g) hg.ne
  -- the translate of `ν` by `s` is such a measure too, as `F.groupMeasure` is left invariant
  have h_translate : F.groupMeasure = ρ ∗ₘ (dirac s ∗ₘ ν) := by
    rw [← mconv_assoc, ← hs, mconv_assoc, ← h_factor, dirac_mconv, map_mul_left_eq_self]
  rw [← lintegral_dirac_mconv, ← h_formula _ h_translate, h_formula ν h_factor]

/-- Let `F.groupMeasure`, the convolution of the measures `heisenbergMeasure a` and
`F.floorMeasure a` over all ϱ + 2 floors a (ϱ = `𝔰.ϱ`), be a Haar measure. Let j ≤ ϱ + 2 and let `p`
be a sequence of units. Let w be the inverse of the Weyl element `weylElem j p`, which sends e_a to
p_a e*_a and e*_a to e_a / p̄_a for a < j and fixes the other basis vectors. If Φ ≥ 0 is measurable
and left invariant under G^(j) = `floorGroup j`, the isometries fixing the basis vectors of floor
below j, then Φ(w g) and Φ(g) have the same integral for the convolution `F.partialGroupMeasure 0 j`
over the floors below j. -/
lemma lintegral_partialGroupMeasure_weylElem_inv_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m}
    [F.groupMeasure.IsHaarMeasure] (p : ℕ → Aˣ) (hΦ : Measurable Φ)
    (hΦ_inv : (floorGroup j).FixesLeft Φ) (hj : j ≤ 𝔰.ϱ + 2 := by lia) :
    ∫⁻ g : T.G, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j =
      ∫⁻ g : T.G, Φ g ∂F.partialGroupMeasure 0 j := by
  -- Apply `lintegral_mul_left_eq_of_factor` to the floors `j, …, ϱ + 1` of `F.groupMeasure`; they
  -- are carried by `floorGroup j`, which commutes with `weylElem j p`.
  obtain ⟨i, hij⟩ : ∃ i : ℕ, 𝔰.ϱ + 2 = j + i := Nat.exists_eq_add_of_le hj
  have hM : F.groupMeasure = F.partialGroupMeasure j i ∗ₘ F.partialGroupMeasure 0 j := by
    rw [groupMeasure, hij, partialGroupMeasure, descConv_add, zero_add]
  have h_comm : F.partialGroupMeasure j i ∗ₘ dirac (weylElem j p)⁻¹ =
      dirac (weylElem j p)⁻¹ ∗ₘ F.partialGroupMeasure j i := by
    refine mconv_comm_of_ae (ae_partialGroupMeasure_mem.mono fun s hs ↦ ?_)
    have h_commute : (weylElem j p : T.G)⁻¹ * s = s * (weylElem j p)⁻¹ :=
      (commute_weylElem hs).inv_left.eq
    rw [dirac_mconv_dirac, dirac_mconv_dirac, h_commute]
  have h_right (t : T.G) (ht : t ∈ floorGroup j) :
      F.partialGroupMeasure j i ∗ₘ dirac t = F.partialGroupMeasure j i :=
    partialGroupMeasure_mconv_dirac hij.symm ht
  exact lintegral_mul_left_eq_of_factor hM ae_partialGroupMeasure_mem h_right h_comm.symm hΦ hΦ_inv

end PlaceData

end LevelGauge

end New.Floors

end

end GrhPort1

-- New.Spanning.Frames.TwoGauges
section GrhPort2

/-!
# Comparing the lengths at two points; minors and heads

Each isometry g of the form `T.splitGram` gives a gauge, the size of g⁻¹ y, on vectors y. The
gauges at two points differ little on Y^(l-1) if they differ little on Y^(l), the frame vector
e_(l-1) has short lifts at both points, and it has a short dual that looks nearly the same from both
points. Over a head, such duals come from determinants of blocks of the isometries (Cramer's rule).

Notions from other files:
* `S.ofSize i`, `S.vecsOfSize i`, `S.HasMatrixSize i`: the numbers x of size i (|x| ≤ L^i at a real
  place, L^i x integral at the finite places, for a fixed scale L), and the vectors and matrices all
  of whose entries have size i.
* Y^(l): the vectors orthogonal to e_0, …, e_(l-1) (`IsOrthogonalBelow l`) modulo the span of these
  (`CongrBelow l`). The basis vectors e_a and e*_a have the indices `inl a` and `eStar a`.
* `S.GaugesDifferLe r g g' l t`: for each ω orthogonal to e_0, …, e_(l-1) with g⁻¹ ω of size i, the
  class of ω in Y^(l) has a lift ω' such that (g⁻¹ ω - g'⁻¹ ω') / r has size i + t.
* R^(l) = `partialUnitriangularGroup l`: the isometries that change each frame vector of index below
  l by a combination of the earlier ones. U_(<l) = `unipotentBelow l`: the isometries that are
  unitriangular when all basis vectors other than e_a, e*_a (a < l) are put on one middle level.
* `S.IsHead j p`: the inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. The Weyl element
  w_p = `weylElem j p` sends e_a to p_a e*_a for a < j.

## Main definitions and results

* `New.Floors.Size.GaugesDifferLe.of_succ`,
  `New.Floors.Size.GaugesDifferLe.on_whole_space_of_hasShortDual`: the recursion down the quotients.
* `New.Floors.Size.GaugesDifferLe.hasMatrixSize_sub_one`: a bound on the whole space bounds the
  matrix `(x - 1) / r`.
* `New.Floors.Size.leadingMinor_mem_ofSize`, `New.Floors.Size.head_products_mem_ofSize`: the leading
  minors have bounded size.
* `New.Floors.Size.dual_mem_vecsOfSize`, `New.Floors.Size.hasMatrixSize_of_isHead`: short duals over
  a head, and bounds for the sizes of g and w_p⁻¹ g.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section Size

open Matrix BesselIndex Sum Fintype FloorGroups Finset Fin

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A}

variable {c i j : ℕ} [IsHermitianUnit T.splitGram] {s g x : T.G} {a : Fin 𝔰.ϱ} {p : ℕ → Aˣ}
  {r : Aˣ} {S : Size T}

namespace Size

/-- Let the isometries `ξ` and `ξ'` change each frame vector of index below `l` by a combination of
the earlier ones (`partialUnitriangularGroup l`). If all entries of `ξ g` and `ξ' γ⁻¹ g` have size 1
(size i: in `S.ofSize i`), then the leading minors of order `j ≤ l` of `T.frameGram γ`, the matrix
of the products ⟨f_a, γ f_b⟩ of the `𝔰.n = ϱ + 1` frame vectors f_a, have size `9 * 𝔰.n`. -/
theorem leadingMinor_mem_ofSize {l : ℕ} {γ g ξ ξ' : T.G} (hξ : ξ ∈ partialUnitriangularGroup l)
    (hξ' : ξ' ∈ partialUnitriangularGroup l)
    (hg : S.HasMatrixSize 1 (↑(ξ * g) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hγg : S.HasMatrixSize 1 (↑(ξ' * (γ⁻¹ * g)) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram γ) j ∈ S.ofSize (9 * 𝔰.n) := by
  -- The element `x = (ξ g) (ξ' γ⁻¹ g)⁻¹ = ξ γ ξ'⁻¹` has size 7, and `T.frameGram x` has the same
  -- leading minors of order at most `l` as `T.frameGram γ`.
  let x : T.G := ξ * g * (ξ' * (γ⁻¹ * g))⁻¹
  let X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := x
  have h_size : S.HasMatrixSize 7 X := hg.mul hγg.inv
  have h_minor : leadingMinor (T.frameGram γ) j = leadingMinor (T.frameGram X) j := by
    have hx : ξ⁻¹ * x * ξ' = γ := by simp [x, mul_assoc]
    rw [← leadingMinor_frameGram_partialUnitriangularGroup_mul hξ hξ' x hj, hx]
  -- In `J x`, with `J = T.splitGram`, the row of `e_a` is the row of `e*_a` in `x`.
  have h_row (i k : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
      (T.splitGram * X) i k = X (oppositeIndex i) k :=
    splitGram_mulVec_apply (e := fun m ↦ X m k) i hi
  have h_all : S.HasMatrixSize 9 (T.splitGram * X) := hasMatrixSize_splitGram.mul h_size
  rw [h_minor, leadingMinor]
  obtain ⟨_ | j, hj_lt⟩ := j
  · rw [det_isEmpty]
    exact (S.zero_one_mem_ofSize _).right
  -- All rows of the minor but the last belong to vectors `e_a`, `a < ϱ`.
  have hj_le : j ≤ 𝔰.ϱ := by lia
  refine mem_ofSize_mono (i := 9 * (j + 1)) ?_ (by lia)
  refine det_mem_ofSize_of_last_row _ hj_le (fun a b ↦ ?_) fun b ↦ h_all _ _
  rw [submatrix_apply, submatrix_apply, frameGram, submatrix_apply,
    h_row _ _ (floorOf_besselFrame.trans_lt (a.is_lt.trans_le hj_le))]
  exact h_size _ _

omit [IsHermitianUnit T.splitGram] in
/-- Let g, g' be isometries and r a self-adjoint unit of size 1. Write Y^(l) for the vectors
orthogonal to e_0, …, e_(l-1) modulo the span of these. Assume that the class of
e_a = `Pi.single (inl a) 1` in Y^(a) has lifts f, f' with g⁻¹ f and g'⁻¹ f' of size c. Assume also
that e_a has a short dual ζ in Y^(a): ⟨e_a, ζ⟩ = 1, and g⁻¹ ζ and (g⁻¹ ζ - g'⁻¹ ζ') / r have size c
for some lift ζ' of ζ. Suppose the lengths at g and g' differ by at most L^t modulo r on Y^(a+1):
each class [ω] with g⁻¹ ω of size i has a lift ω' with (g⁻¹ ω - g'⁻¹ ω') / r of size i + t. Then
they differ by at most L^(t + 4 c + 12) modulo r on Y^(a). -/
lemma GaugesDifferLe.of_succ {g' : T.G} {t : ℕ} (hr_star : star r.val = r)
    (hr_size : ↑r ∈ S.ofSize 1) (hg : S.InducedLengthLe g a c (Pi.single (inl a) 1))
    (hg' : S.InducedLengthLe g' a c (Pi.single (inl a) 1)) (h_dual : S.HasShortDual r g g' a c)
    (h : S.GaugesDifferLe r g g' (a + 1) t) : S.GaugesDifferLe r g g' a (t + (4 * c + 12)) := by
  -- Write ω = α ζ + ω₀ with α = ⟨e_a, ω⟩, so that ω₀ is orthogonal to e_a. The class of ω₀ in
  -- Y^(a+1) has a lift ω₀' with g'⁻¹ ω₀' close to g⁻¹ ω₀ modulo r. Pairing with the dual ζ bounds
  -- μ / r, where μ is the coefficient of e_a in ω₀' - ω₀, and α ζ' + ω₀' - μ f' is the lift of ω,
  -- where f' is the short lift of e_a at g'.
  intro i ω hω hω_len
  obtain ⟨f, hf, hf_len⟩ : ∃ f, CongrBelow a (Pi.single (inl a) 1) f ∧ S.LengthLeAt g c f := hg
  obtain ⟨f', hf', hf'_len⟩ :
      ∃ f', CongrBelow a (Pi.single (inl a) 1) f' ∧ S.LengthLeAt g' c f' := hg'
  obtain ⟨ζ, hζ, hζ_one, hζ_len, ζ', hζ', hζ_agree⟩ : ∃ ζ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧
      S.LengthLeAt g c ζ ∧ S.AgreesModulo r g g' a c ζ := h_dual
  set α : A := ω (eStar a) with hα
  have hα_size : α ∈ S.ofSize (c + i + 3) := by
    have h_form : star (g⁻¹.val.val *ᵥ f) ⬝ᵥ T.splitGram *ᵥ g⁻¹.val.val *ᵥ ω = α := by
      rw [U.form_mulVec_mulVec, hf.form_eq_left hω a.is_lt.le]
      simp [hα]
    rw [← h_form]
    exact form_mem_ofSize hf_len hω_len
  set ω₀ : 𝔰.BesselIndex → A := ω - α • ζ with hω₀
  have hω₀_orth : IsOrthogonalBelow (a + 1) ω₀ := fun b hb ↦ by
    obtain hb | hb := Nat.lt_succ_iff_lt_or_eq.1 hb
    · simp [hω₀, hω b hb, hζ b hb]
    · simp [hω₀, hα, Fin.ext hb, hζ_one]
  have hω₀_len : S.LengthLeAt g (c + i + 3 + c + 1) ω₀ := by
    simpa only [LengthLeAt, hω₀, mulVec_sub, mulVec_smul] using
      sub_mem_vecsOfSize (mem_vecsOfSize_mono hω_len) (smul_mem_vecsOfSize hα_size hζ_len)
  obtain ⟨ω₀', hω₀', hω₀_agree⟩ : S.AgreesModulo r g g' (a + 1) (c + i + 3 + c + 1 + t) ω₀ :=
    h _ ω₀ hω₀_orth hω₀_len
  set μ : A := ω₀' (inl a) - ω₀ (inl a) with hμ
  have hμ_size : r⁻¹.val * μ ∈ S.ofSize (c + (c + i + 3 + c + 1 + t) + 6) := by
    rw [hμ, ← hω₀'.form_sub_form (T := T) hω₀_orth hζ hζ_one hζ', ← U.form_mulVec_mulVec g'⁻¹,
      ← U.form_mulVec_mulVec g⁻¹ ζ]
    exact form_sub_form_mem_ofSize hr_star hr_size hζ_len hζ_agree (mem_vecsOfSize_mono hω₀_len)
      hω₀_agree
  refine ⟨α • ζ' + (ω₀' - μ • f'), fun k hk ↦ ?_, ?_⟩
  · rw [Pi.add_apply, hω₀'.sub_smul hf' k hk]
    simp [hω₀, hζ' k hk]
  · set M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g⁻¹.val.val
    set M' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g'⁻¹.val.val
    have h_terms : r⁻¹.val • (M *ᵥ ω - M' *ᵥ (α • ζ' + (ω₀' - μ • f'))) =
        r⁻¹.val • (M *ᵥ ω₀ - M' *ᵥ ω₀') -
          (-α • r⁻¹.val • (M *ᵥ ζ - M' *ᵥ ζ') - (r⁻¹.val * μ) • M' *ᵥ f') := by
      simp only [hω₀, mulVec_add, mulVec_sub, mulVec_smul]
      module
    have h_dual_term : -α • r⁻¹.val • (M *ᵥ ζ - M' *ᵥ ζ') ∈ S.vecsOfSize (c + i + 3 + c) :=
      smul_mem_vecsOfSize (neg_mem_ofSize hα_size) hζ_agree
    have h_frame_term :
        (r⁻¹.val * μ) • M' *ᵥ f' ∈ S.vecsOfSize (c + (c + i + 3 + c + 1 + t) + 6 + c) :=
      smul_mem_vecsOfSize hμ_size hf'_len
    rw [h_terms]
    exact mem_vecsOfSize_mono (sub_mem_vecsOfSize (mem_vecsOfSize_mono hω₀_agree)
      (sub_mem_vecsOfSize (mem_vecsOfSize_mono h_dual_term) h_frame_term))

omit [IsHermitianUnit T.splitGram] in
/-- Let g, g' be isometries, r a self-adjoint unit of size 1 and j ≤ ϱ. For each a < j, let the
class of e_a = `Pi.single (inl a) 1` in Y^(a) have lifts f, f' with g⁻¹ f and g'⁻¹ f' of size c. Let
e_a also have a short dual ζ in Y^(a): ⟨e_a, ζ⟩ = 1, and g⁻¹ ζ and (g⁻¹ ζ - g'⁻¹ ζ') / r have size c
for some lift ζ' of ζ. Suppose the lengths at g and g' differ by at most L^t modulo r on Y^(j): each
class [ω] with g⁻¹ ω of size i has a lift ω' with (g⁻¹ ω - g'⁻¹ ω') / r of size i + t. Then they
differ by at most L^(t + (4 c + 12) j) modulo r on Y^(0), the whole space. -/
lemma GaugesDifferLe.on_whole_space_of_hasShortDual {g' : T.G} {t : ℕ} (hr_star : star r.val = r)
    (hr_size : ↑r ∈ S.ofSize 1) (hj : j ≤ 𝔰.ϱ)
    (hg : ∀ a : Fin 𝔰.ϱ, a.val < j → S.InducedLengthLe g a c (Pi.single (inl a) 1))
    (hg' : ∀ a : Fin 𝔰.ϱ, a.val < j → S.InducedLengthLe g' a c (Pi.single (inl a) 1))
    (h_dual : ∀ a : Fin 𝔰.ϱ, a.val < j → S.HasShortDual r g g' a c)
    (h : S.GaugesDifferLe r g g' j t) : S.GaugesDifferLe r g g' 0 (t + (4 * c + 12) * j) := by
  induction j generalizing t with
  | zero => simpa using h
  | succ j ih =>
    lift j to Fin 𝔰.ϱ using hj
    have hj_lt : j.val < j.val + 1 := j.val.lt_succ_self
    have h_step : S.GaugesDifferLe r g g' j (t + (4 * c + 12)) :=
      h.of_succ hr_star hr_size (hg j hj_lt) (hg' j hj_lt) (h_dual j hj_lt)
    rw [show t + (4 * c + 12) * (j.val + 1) = t + (4 * c + 12) + (4 * c + 12) * j.val by ring]
    exact ih j.is_lt.le (fun a ha ↦ hg a (ha.trans hj_lt)) (fun a ha ↦ hg' a (ha.trans hj_lt))
      (fun a ha ↦ h_dual a (ha.trans hj_lt)) h_step

/-- Let g, x be isometries and r a unit with star r = r. Suppose `S.GaugesDifferLe r g (g * x) 0 i`:
the lengths at g and g x differ by at most L^i modulo r on the whole space. Then r⁻¹ • (x - 1) has
size i + 4. Size i means entries in `S.ofSize i`, for the scale L of `S`. -/
lemma GaugesDifferLe.hasMatrixSize_sub_one (hr_star : star r.val = r)
    (h : S.GaugesDifferLe r g (g * x) 0 i) :
    S.HasMatrixSize (i + 4) (r⁻¹.val • ((x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) - 1)) := by
  -- On the whole space a class has one lift, so the columns of g give those of (1 - x⁻¹) / r. The
  -- matrix (x - 1) / r is the adjoint, for the form, of N = (x⁻¹ - 1) / r.
  set N : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := r⁻¹.val • (x⁻¹.val.val - 1) with hN
  have h_col (k n : 𝔰.BesselIndex) : N n k ∈ S.ofSize i := by
    set ω : 𝔰.BesselIndex → A := g.val.val *ᵥ Pi.single k 1 with hω
    have hω_len : S.LengthLeAt g 0 ω := lengthLeAt_mulVec_iff.mpr (single_mem_vecsOfSize k)
    obtain ⟨ω', h_congr, h_agree⟩ : S.AgreesModulo r g (g * x) 0 (0 + i) ω :=
      h 0 ω (fun b hb ↦ absurd hb b.val.not_lt_zero) hω_len
    obtain rfl : ω = ω' := funext fun m ↦ (h_congr m (Nat.zero_le _)).symm
    have h_entry : N n k = -(r⁻¹.val • (g⁻¹.val.val *ᵥ ω - (g * x)⁻¹.val.val *ᵥ ω)) n := by
      simp only [hN, hω, mulVec_mulVec]
      simp [mul_sub, Matrix.mul_assoc]
    rw [h_entry, ← zero_add i]
    exact neg_mem_ofSize (h_agree n)
  have h_adj : T.splitGram * (r⁻¹.val • (x.val.val - 1)) = Nᴴ * T.splitGram := by
    have h_inv : T.splitGram * x.val.val = x⁻¹.val.valᴴ * T.splitGram := by
      simpa only [inv_inv] using U.form_mul_inv_eq x⁻¹
    simp [hN, hr_star, ← inverse_star_unit, h_inv, mul_sub, Matrix.sub_mul]
  exact fun a b ↦ adjoint_apply_mem_ofSize h_adj a b fun n _ k ↦ h_col k n

/-- A bound by Cramer's rule. Let K be a set of isometries of the form (elements of `T.G`) whose
entries all have size 1, and let a < j ≤ ϱ, where ϱ is the number of hyperbolic pairs e_b, e*_b. Let
s ∈ R^(j) with s g ∈ K, and let η w_p⁻¹ g ∈ K for some η ∈ R^(j). Then p₀ ⋯ p_a times the i-th entry
of the column s e*_a has size 8 ϱ. -/
lemma head_prod_mul_dual_mem_ofSize {S : Size T} {K : Set T.G} {j : ℕ} {p : ℕ → Aˣ} {s g : T.G}
    {a : Fin 𝔰.ϱ}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs : s ∈ partialUnitriangularGroup j) (hsK : s * g ∈ K) (ha : a.val < j) (i : 𝔰.BesselIndex) :
    (∏ b ∈ Finset.range (a + 1), p b).val *
      (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize (8 * 𝔰.ϱ) := by
  -- Take the rows e*_b (b < a) and i, and the columns e_d (d ≤ a), of s w_p η⁻¹. This block has
  -- size 7, being part of (s g) (η w_p⁻¹ g)⁻¹, and its determinant is the given product.
  obtain ⟨η, hη, hηK⟩ := h_near
  let c : Fin (a + 1) → Fin 𝔰.ϱ := Fin.castLE a.is_lt
  let R (b : Fin (a + 1)) : 𝔰.BesselIndex := if b = .last a then i else eStar (c b)
  let Z : Matrix (Fin (a + 1)) (Fin (a + 1)) A :=
    (s * weylElem j p * η⁻¹).val.val.submatrix R fun d ↦ inl (c d)
  have Z_size : S.HasMatrixSize 7 Z := fun b d ↦ by
    simpa [Z, Matrix.mul_assoc] using (hK hsK).mul (hK hηK).inv (R b) (inl (c d))
  -- Z = L C, where L is the same block of s w_p (w_p sends e_d to p d e*_d) and C is the block of
  -- η⁻¹ on e_0, …, e_a. L is lower triangular, C is unitriangular since η⁻¹ ∈ R^(j).
  let L : Matrix (Fin (a + 1)) (Fin (a + 1)) A := of fun b d ↦ s.val.val (R b) (eStar (c d)) * p d
  let C : Matrix (Fin (a + 1)) (Fin (a + 1)) A :=
    η⁻¹.val.val.submatrix (fun b ↦ inl (c b)) fun d ↦ inl (c d)
  have column (m : 𝔰.BesselIndex) (d : Fin (a + 1)) (hm : d ≤ level m) :
      η⁻¹.val.val m (inl (c d)) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) m (inl (c d)) :=
    mem_partialUnitriangularGroup.mp (inv_mem hη) m _ hm (by simp [c, ha, level, val_lt_of_le])
  have det_C : C.det = 1 := det_eq_one_of_unitriangular (lev := id) fun b d hbd ↦
    (column (inl (c b)) d hbd).trans (by simp [c, Matrix.one_apply])
  have Z_eq : Z = L * C := by
    ext b d
    -- Rows other than e_0, …, e_a have level at least d, so the column e_d of η⁻¹ vanishes there.
    have h_zero (m : 𝔰.BesselIndex) (hm : m ∉ Set.range fun e ↦ inl (c e)) :
        η⁻¹.val.val m (inl (c d)) = 0 := by
      have h_level : ↑d ≤ level m := by
        obtain e | (e | e) := m
        · exact le_of_not_gt fun he ↦ hm ⟨⟨e, Nat.lt_trans he d.is_lt⟩, rfl⟩
        · exact (c d).is_lt.le
        · exact (c d).is_lt.le.trans (le_level_eStar e)
      rw [column m d h_level, one_apply_ne fun h_eq ↦ hm ⟨d, h_eq.symm⟩]
    have h_weyl (e : Fin (a + 1)) : (s * weylElem j p).val.val (R b) (inl (c e)) = L b e := by
      have he_lt : e.val < j ∧ e.val < 𝔰.ϱ := by lia
      simp [L, Matrix.mul_apply, c, he_lt, weylElem, weylOn, level]
    calc Z b d = ∑ m, (s * weylElem j p).val.val (R b) m * η⁻¹.val.val m (inl (c d)) := by
          simp only [Z, submatrix_apply, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
      _ = ∑ e, (s * weylElem j p).val.val (R b) (inl (c e)) * C e d :=
          (sum_of_injective _ (inl_injective.comp (Fin.castLE_injective _)) _ _
            (fun m hm ↦ by rw [h_zero m hm, mul_zero]) fun _ ↦ rfl).symm
      _ = (L * C) b d := by simp only [h_weyl, Matrix.mul_apply]
  -- The row of s at e*_b agrees with that of 1 outside the columns e*_d, d < b; so L is lower
  -- triangular, with p b on the diagonal for b < a.
  have s_row (b d : Fin (a + 1)) (hbd : b ≤ d) :
      s.val.val (eStar (c b)) (eStar (c d)) = if b = d then 1 else 0 := by
    have hb : (c b).val < j := (Nat.le_of_lt_succ b.is_lt).trans_lt ha
    have h_ne (e : Fin 𝔰.ϱ) (he : e < c b) : (eStar (c d) : 𝔰.BesselIndex) ≠ eStar e := by
      simpa using (he.trans_le (show c b ≤ c d from hbd)).ne'
    rw [partialUnitriangularGroup_apply_eStar hs hb _ h_ne]
    simp [c, Matrix.one_apply]
  have L_lower : L.BlockTriangular OrderDual.toDual := fun b d (hbd : b < d) ↦ by
    simp [L, R, Fin.ne_last_of_lt hbd, s_row b d hbd.le, hbd.ne]
  have L_diag (b : Fin a) : L b.castSucc b.castSucc = p b := by simp [L, R, s_row]
  have L_last : L (.last a) (.last a) = s.val.val i (eStar a) * p a := by simp [L, R, c, castLE]
  have det_Z : Z.det = (∏ b ∈ Finset.range (a + 1), p b).val * s.val.val i (eStar a) := by
    rw [det_eq_of_eq_mul_det_one C det_C Z_eq, det_of_isLowerTriangular _ L_lower,
      prod_univ_castSucc, L_last, prod_range_succ, prod_range]
    simp only [L_diag, Units.val_mul, Units.coe_prod]
    ring
  rw [← det_Z]
  exact mem_ofSize_mono (det_mem_ofSize Z a.is_lt Z_size)

/-- The leading minors at a Weyl element have bounded size. Let `K` be a set of isometries whose
matrices have size 1, and let j ≤ ϱ. Let η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s
g ∈ K. Then the products p₀ ⋯ p_(l-1), l ≤ j, which are the leading minors of `T.frameGram w_p`,
have size 9 n, where n = `𝔰.n` = ϱ + 1. -/
lemma head_products_mem_ofSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) :
    ∀ l : ℕ, l ≤ j → (↑(∏ a ∈ Finset.range l, p a) : A) ∈ S.ofSize (9 * 𝔰.n) := by
  intro l hl
  obtain ⟨η, hη, hηK⟩ := h_near
  obtain ⟨hs, hsK⟩ := hs_near
  rw [← leadingMinor_frameGram_weylElem (T := T) hj p (j := ⟨l, by lia⟩) hl]
  exact leadingMinor_mem_ofSize hs hη (hK hsK) (hK hηK) hl

/-- A bound for s e*_a, by Cramer's rule. Let `K` be a set of isometries whose matrices have size 1,
and let a < j ≤ ϱ. Let η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s g ∈ K. Let `p` be
a head: the inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. Then all entries of the
vector s e*_a have size 8 ϱ + 1. -/
lemma dual_mem_vecsOfSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) (hp : S.IsHead j p) (ha : a < j) :
    (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (eStar a) 1 ∈
      S.vecsOfSize (8 * 𝔰.ϱ + 1) := by
  intro i
  obtain ⟨hs, hsK⟩ := hs_near
  set M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := ↑s
  set P : Aˣ := ∏ b ∈ Finset.range (a + 1), p b
  have hP_inv : P⁻¹.val ∈ S.ofSize 1 := hp (a + 1) ha
  have h_cramer : P.val * M i (eStar a) ∈ S.ofSize (8 * 𝔰.ϱ) :=
    head_prod_mul_dual_mem_ofSize hK hj h_near hs hsK ha i
  have h_entry : (M *ᵥ Pi.single (eStar a) 1) i = P⁻¹.val * (P.val * M i (eStar a)) := by simp
  rw [h_entry, add_comm (8 * 𝔰.ϱ)]
  exact S.mul_mem_ofSize hP_inv h_cramer

/-- The entries of a head and of the dual vectors have bounded size. Let `K` be a set of isometries
whose matrices have size 1, and let a < j ≤ ϱ. With R^(j) = `partialUnitriangularGroup j` and the
Weyl element w_p = `weylElem j p`, let η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s g
∈ K. Let `p` be a head: the inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. Then p_a, its
inverse and the entries of the column s e*_a have size 10 n, where n = `𝔰.n` = ϱ + 1. -/
lemma head_entries_mem_ofSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) (hp : S.IsHead j p) (ha : a < j) :
    (p a : A) ∈ S.ofSize (10 * 𝔰.n) ∧
    (((p a)⁻¹ : Aˣ) : A) ∈ S.ofSize (10 * 𝔰.n) ∧
    ∀ i : 𝔰.BesselIndex,
      (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize (10 * 𝔰.n) := by
  -- Both p a and its inverse are quotients of two consecutive products p₀ ⋯ p_(l-1).
  let P (l : ℕ) : Aˣ := ∏ b ∈ Finset.range l, p b
  have h_quot {l m : ℕ} (hl : l ≤ j) (hm : m ≤ j) : ((P l)⁻¹ * P m).val ∈ S.ofSize (10 * 𝔰.n) :=
    mem_ofSize_mono (S.mul_mem_ofSize (hp l hl)
      (head_products_mem_ofSize hK hj h_near hs_near m hm))
  have h_succ : P (a + 1) = P a * p a := prod_range_succ p a
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa only [h_succ, inv_mul_cancel_left] using h_quot ha.le ha
  · simpa only [h_succ, _root_.mul_inv_rev, inv_mul_cancel_right] using h_quot ha ha.le
  · simpa using mem_ofSize_mono (j := 10 * 𝔰.n) (dual_mem_vecsOfSize hK hj h_near hs_near hp ha i)

omit [IsHermitianUnit T.splitGram] in
/-- If p_a and its inverse have size i for all a < j with a < ϱ, then the inverse of the Weyl
element w_p = `weylElem j p` has size i: its entries are 0, 1, star p_a and p_a⁻¹. -/
lemma hasMatrixSize_weylElem_inv (hp : ∀ a : Fin 𝔰.ϱ, a < j → (p a : A) ∈ S.ofSize i)
    (hp_inv : ∀ a : Fin 𝔰.ϱ, a < j → (((p a)⁻¹ : Aˣ) : A) ∈ S.ofSize i) :
    S.HasMatrixSize i (((weylElem j p)⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  intro k m
  obtain ⟨h_zero, h_one⟩ := S.zero_one_mem_ofSize i
  by_cases hm : floorOf m < j ∧ floorOf m < 𝔰.ϱ
  · obtain ⟨hmj, hmϱ⟩ := hm
    have h_entry : (weylElem j p : T.G)⁻¹.val.val k m =
        if k = oppositeIndex m then
          if level m < 𝔰.ϱ then star (p (floorOf m)).val else (p (floorOf m))⁻¹.val
        else 0 := by
      simp [weylElem, weylOn, hmj, hmϱ]
    rw [h_entry]
    split_ifs
    exacts [star_mem_ofSize (hp ⟨_, hmϱ⟩ hmj), hp_inv ⟨_, hmϱ⟩ hmj, h_zero]
  · rw [show (weylElem j p : T.G)⁻¹.val.val k m = if k = m then 1 else 0 by
      simp [weylElem, weylOn, hm]]
    split_ifs
    exacts [h_one, h_zero]

/-- Let j ≤ ϱ and let the isometry s lie in R^(j) = `partialUnitriangularGroup j` and in
`unipotentBelow j`. If the columns s e*_a, a < j, have size d, then s⁻¹ has size (4 (d + 1) + 12)
j + 5. -/
lemma hasMatrixSize_inv_of_mem_unipotentBelow {d : ℕ} (hj : j ≤ 𝔰.ϱ)
    (hs : s ∈ partialUnitriangularGroup j) (hs_unip : s ∈ unipotentBelow j)
    (h_col : ∀ a : Fin 𝔰.ϱ, a < j → ∀ i : 𝔰.BesselIndex,
      (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize d) :
    S.HasMatrixSize ((4 * (d + 1) + 12) * j + 5)
      ((s⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  -- Compare the gauges at 1 and at 1 * s⁻¹. They agree on Y^(j), where s acts as 1, and the e*_a
  -- are short duals as the columns s e*_a have size d. This bounds s⁻¹ - 1.
  set c : ℕ := d + 1
  have h_top : S.GaugesDifferLe 1 (1 : T.G) (1 * s⁻¹) j 0 := by
    intro i ω hω _
    refine ⟨s⁻¹.val.val *ᵥ ω, hω.congrBelow_mulVec (inv_mem hs_unip), ?_⟩
    simp [vecsOfSize, zero_one_mem_ofSize]
  have h_lift (a : Fin 𝔰.ϱ) (ha : a.val < j) :
      S.InducedLengthLe (1 * s⁻¹) a c (Pi.single (inl a) 1) := by
    refine ⟨(1 * s⁻¹).val.val *ᵥ Pi.single (inl a) 1, fun k hk ↦ ?_,
      lengthLeAt_mulVec_iff.2 (single_mem_vecsOfSize (inl a))⟩
    simpa [Matrix.one_apply, Pi.single_apply] using
      mem_partialUnitriangularGroup.1 (inv_mem hs) k (inl a) hk (.inl ⟨ha, ha⟩)
  have h_dual (a : Fin 𝔰.ϱ) (ha : a.val < j) : S.HasShortDual 1 (1 : T.G) (1 * s⁻¹) a c := by
    have h_diff : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (eStar a) 1 -
        s.val.val *ᵥ Pi.single (eStar a) 1 ∈ S.vecsOfSize c := by
      rw [one_mulVec, mulVec_single_one]
      exact sub_mem_vecsOfSize (single_mem_vecsOfSize (eStar a)) (h_col a ha)
    exact ⟨Pi.single (eStar a) 1, fun b hb ↦ Pi.single_eq_of_ne (by grind) 1, by simp,
      lengthLeAt_one_iff.2 (single_mem_vecsOfSize (eStar a)), Pi.single (eStar a) 1, .refl _ _,
      by simpa using h_diff⟩
  have h_differ : S.GaugesDifferLe 1 (1 : T.G) (1 * s⁻¹) 0 (0 + (4 * c + 12) * j) :=
    h_top.on_whole_space_of_hasShortDual (by simp) (S.zero_one_mem_ofSize 1).right hj
      (fun a _ ↦ ⟨_, .refl _ _, lengthLeAt_one_iff.2 (single_mem_vecsOfSize (inl a))⟩) h_lift h_dual
  have h_one_sub : S.HasMatrixSize ((4 * c + 12) * j + 4) (1 - s⁻¹.val.val) := fun a b ↦ by
    simpa using neg_mem_ofSize (h_differ.hasMatrixSize_sub_one (by simp) a b)
  simpa only [sub_sub_cancel] using HasMatrixSize.one.sub h_one_sub

/-- Let `K` be a set of isometries whose matrices have size 1, and let j ≤ ϱ. Let η w_p⁻¹ g ∈ K for
some η ∈ R^(j), and let s ∈ R^(j) with s g ∈ K. Let `p` be a head: the inverses of the products p₀ ⋯
p_(l-1), l ≤ j, have size 1. If s also lies in `unipotentBelow j`, then g has size 60 n² and w_p⁻¹ g
has size 99 n², with n = `𝔰.n` = ϱ + 1. -/
lemma hasMatrixSize_of_isHead {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) (hp : S.IsHead j p)
    (hs_unip : s ∈ unipotentBelow j) :
    S.HasMatrixSize (60 * 𝔰.n ^ 2) (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) ∧
    S.HasMatrixSize (99 * 𝔰.n ^ 2)
      (((weylElem j p)⁻¹ * g : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  -- Write g = s⁻¹ (s g). The columns s e*_a bound s⁻¹, and the entries of p bound w_p⁻¹.
  have h_entries (a : Fin 𝔰.ϱ) (ha : a < j) :
      (p a : A) ∈ S.ofSize (10 * 𝔰.n) ∧ (((p a)⁻¹ : Aˣ) : A) ∈ S.ofSize (10 * 𝔰.n) ∧
        ∀ i, (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize (10 * 𝔰.n) :=
    head_entries_mem_ofSize hK hj h_near hs_near hp ha
  choose h_p h_p_inv h_col using h_entries
  obtain ⟨hs, hsK⟩ := hs_near
  have h_g : S.HasMatrixSize (60 * 𝔰.n ^ 2) (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
    have h_prod : S.HasMatrixSize ((4 * (10 * 𝔰.n + 1) + 12) * j + 5 + 1 + 1)
        ((s⁻¹ * (s * g) : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :=
      (hasMatrixSize_inv_of_mem_unipotentBelow hj hs hs_unip h_col).mul (hK hsK)
    rw [inv_mul_cancel_left] at h_prod
    -- The size is rounded up using j ≤ ϱ.
    exact h_prod.mono (by nlinarith)
  exact ⟨h_g, ((hasMatrixSize_weylElem_inv h_p h_p_inv).mul h_g).mono (by nlinarith)⟩

end Size

end Size

end New.Floors

end

end GrhPort2
