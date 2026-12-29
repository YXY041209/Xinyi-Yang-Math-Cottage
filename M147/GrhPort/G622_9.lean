module

public import GrhPort.G482_10
public import Lib.DiscreteSeries.Bruhat.QuadricBlocks
public import Mathlib.Probability.Kernel.WithDensity
public import Lib.CM.Sigma.Basic
public import Lib.DiscreteSeries.Bruhat.FloorFibre
public import Lib.Weil.Construction.HeisenbergModel
public import New.Spanning.Bessel.Basic
public import GrhPort.G558_10
public import GrhPort.G515_8
public import GrhPort.G568_7
public import Lib.Cohomology.Etale.Basic
public import GrhPort.G545_5
public import GrhPort.G617_4
public import GrhPort.G526_9
public import GrhPort.G404_7
public import GrhPort.G575_7
public import GrhPort.G339_9
public import GrhPort.G246_9
public import GrhPort.G372_8
public import GrhPort.G395_9

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- Lib.DiscreteSeries.Bruhat.SphereFibres
section GrhPort0

/-!
# The spheres of ℂ^κ as fibres of the standard form

* `New.Floors.exists_isDisintegration_le_sphereDensity`: in rank at least two, the volume of ℂ^κ
  disintegrates along y ↦ y* y into a measurable family of measures on the spheres, whose mass on a
  box is bounded.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures, indexed by the skew scalars, whose
  integrals of compactly supported continuous functions are finite and continuous in the index and
  which integrates over the index to a given measure, the index recording the value of a form.
* `New.Floors.lintegral_eq_polar`: polar coordinates on ℂ^κ by the unitary group. The squared norm
  r has density `sphereDensity k r / 2`, where `sphereDensity k r` = 2 π^k r^(k-1) / (k-1)!.

## Relation to the literature
Elementary: polar coordinates.
-/

namespace New.Floors

open MeasureTheory Measure ProbabilityTheory Matrix Real Fintype Set RealPlace

/-- Substitution of `r = 2 t` in a Lebesgue integral over the real line. -/
lemma lintegral_eq_lintegral_two_mul {G : ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ r : ℝ, G r = ∫⁻ t : ℝ, 2 * G (2 * t) := by
  conv_lhs => rw [← smul_map_volume_mul_left two_ne_zero, lintegral_smul_measure,
    lintegral_map hG (by fun_prop)]
  rw [lintegral_const_mul _ (by fun_prop)]
  simp

/-- If the entries of a vector of ℂ^κ have modulus at most R, then its squared norm is at most
|κ| R². -/
lemma re_star_dotProduct_self_le {κ : Type} [Fintype κ] {y : κ → ℂ} {R : ℝ}
    (h_le : ∀ i : κ, ‖y i‖ ≤ R) : (star y ⬝ᵥ y).re ≤ card κ * R ^ 2 :=
  calc (star y ⬝ᵥ y).re = ∑ i : κ, ‖y i‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    _ ≤ ∑ _ : κ, R ^ 2 := by
        gcongr with i
        exact h_le i
    _ = card κ * R ^ 2 := by simp

/-- Let κ have k ≥ 2 elements. Over the complex place the volume of ℂ^κ disintegrates along the
standard form y ↦ y* y into an s-finite kernel l from the skew (purely imaginary) numbers β to ℂ^κ:
the integral of f (y* y, y) over the volume is the iterated integral of f (-2 i β, y) against l β
and then β, and for continuous compactly supported g ≥ 0 the integral of g against l β is finite
and continuous in β. Moreover the mass that l β gives to the vectors with entries of modulus at
most R is at most `sphereDensity k (k R²)`, where `sphereDensity k r` = 2 π^k r^(k-1) / (k-1)!. -/
theorem exists_isDisintegration_le_sphereDensity {κ : Type} [Fintype κ] [DecidableEq κ]
    (hκ : 1 < card κ) :
    ∃ l : _root_.ProbabilityTheory.Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      complexPlace.IsDisintegration volume (1 : Matrix κ κ ℂ) l ∧
      ∀ (β : skewAdjoint ℂ) (R : ℝ), l β {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} ≤
        ENNReal.ofReal (sphereDensity (card κ) (card κ * R ^ 2)) := by
  -- For `β = t i` the sphere of squared radius `r = 2 t ≥ 0` is the orbit of `√r` times a basis
  -- vector. It gets the invariant measure of mass `sphereDensity (card κ) r`, the mass being zero
  -- for `r < 0`, and by polar coordinates these measures integrate to the volume.
  have h_card_pos : 0 < card κ := by lia
  obtain ⟨i₀⟩ : Nonempty κ := card_pos_iff.1 h_card_pos
  let point (r : ℝ) (h : U (1 : Matrix κ κ ℂ)) : κ → ℂ := h.val.val *ᵥ √r • Pi.single i₀ 1
  let mass (r : ℝ) : ENNReal := .ofReal (sphereDensity (card κ) r⁺)
  have h_form {r : ℝ} (hr : 0 ≤ r) (h : U (1 : Matrix κ κ ℂ)) :
      star (point r h) ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ point r h = r := by
    rw [U.form_mulVec_mulVec]
    simp [star_trivial √r, ← Complex.ofReal_mul, mul_self_sqrt hr]
  have h_zero {r : ℝ} (hr : r ≤ 0) : mass r = 0 := by
    simp [mass, sphereDensity, posPart_eq_zero.2 hr, Nat.sub_ne_zero_of_lt hκ]
  obtain ⟨l, _, hl⟩ : ∃ l : _root_.ProbabilityTheory.Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      ∀ β : skewAdjoint ℂ, l β = volume.map (point (2 * β.val.im)) :=
    exists_kernel_eq_map volume
      (K := fun p : skewAdjoint ℂ × U 1 ↦ point (2 * p.1.val.im) p.2) (by fun_prop)
  have h_lintegral (β : skewAdjoint ℂ) {F : (κ → ℂ) → ENNReal} (hF : Measurable F) :
      ∫⁻ x : κ → ℂ, F x ∂l.withDensity (fun β _ ↦ mass (2 * β.val.im)) β =
        mass (2 * β.val.im) * ∫⁻ h : U (1 : Matrix κ κ ℂ), F (point (2 * β.val.im) h) := by
    rw [_root_.ProbabilityTheory.Kernel.withDensity_apply _ (by fun_prop), withDensity_const, hl, lintegral_smul_measure,
      lintegral_map hF (by fun_prop), smul_eq_mul]
  refine ⟨l.withDensity fun β _ ↦ mass (2 * β.val.im),
    _root_.ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity l fun _ _ ↦ ENNReal.ofReal_ne_top,
    ⟨fun {g} hg _ ↦ ?_, fun f hf ↦ ?_⟩, fun β R ↦ ?_⟩
  · -- the integrands are continuous on the compact unitary group
    let integrand (β : skewAdjoint ℂ) (h : U (1 : Matrix κ κ ℂ)) : NNReal :=
      (sphereDensity (card κ) (2 * β.val.im)⁺).toNNReal * g (point (2 * β.val.im) h)
    have h_integral (β : skewAdjoint ℂ) :
        ∫⁻ x : κ → ℂ, g x ∂l.withDensity (fun β _ ↦ mass (2 * β.val.im)) β =
          ∫⁻ h : U (1 : Matrix κ κ ℂ), integrand β h := by
      rw [h_lintegral β (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      rfl
    simp only [h_integral]
    exact continuous_lintegral_and_lt_top isCompact_univ (F := integrand) (by fun_prop)
      fun β h _ ↦ mem_univ h
  · -- polar coordinates, then the substitution `r = 2 t`
    simp (disch := fun_prop) only [h_lintegral]
    rw [lintegral_eq_polar i₀ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
      lintegral_eq_lintegral_two_mul (.indicator (by fun_prop) measurableSet_Ioi),
      complexPlace_skewMeasure, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun t ↦ ?_
    have h_im : ((t : ℂ) * Complex.I).im = t := by simp
    obtain ht | ht := le_or_gt (2 * t) 0
    · rw [indicator_of_notMem (notMem_Ioi.2 ht), h_im, h_zero ht, mul_zero, zero_mul]
    · have h_level : complexPlace.skewUnit⁻¹.val * (t * Complex.I) = (2 * t : ℝ) := by
        simp [field]
      have h_point (h : U (1 : Matrix κ κ ℂ)) :
          f (star (point (2 * t) h) ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ point (2 * t) h, point (2 * t) h) =
            f (((2 * t : ℝ) : ℂ), point (2 * t) h) := by
        rw [h_form ht.le h]
      rw [indicator_of_mem (mem_Ioi.2 ht), ← mul_assoc, h_level, ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      simp only [h_im, mass, posPart_eq_self.2 ht.le]
      rw [← lintegral_congr h_point]
  · -- if the box meets the sphere of squared radius `2 * β.val.im`, that is at most `card κ * R²`
    rw [_root_.ProbabilityTheory.Kernel.withDensity_apply _ (by fun_prop), withDensity_const, hl, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply (by fun_prop) (by measurability)]
    obtain h_empty | ⟨h, hh⟩ :=
      (point (2 * β.val.im) ⁻¹' {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R}).eq_empty_or_nonempty
    · simp [h_empty]
    obtain hr | hr := le_total (2 * β.val.im) 0
    · simp [h_zero hr]
    have h_le : 2 * β.val.im ≤ card κ * R ^ 2 := by
      have h_norm : star (point (2 * β.val.im) h) ⬝ᵥ point (2 * β.val.im) h =
          (2 * β.val.im : ℝ) := by
        rw [← h_form hr h, one_mulVec]
      simpa [h_norm] using re_star_dotProduct_self_le hh
    grw [prob_le_one, mul_one]
    simp only [mass, sphereDensity, posPart_eq_self.2 hr]
    gcongr

end New.Floors

end GrhPort0

-- New.Spanning.Frames.RealPlaceGauge
section GrhPort1

/-!
# Floor measures at the complex place: Haar measure, place datum and gauge

The group `New.Shape.G₁` is the unitary group of the complex form with basis `e_a`, `x_i` (`i : κ`),
`z`, `e*_a`. Here the `e_a, e*_a` are `ϱ` hyperbolic pairs, the `x_i` are orthonormal and
`h(z, z) = -1`. The filling argument at a place needs a place datum (`New.Floors.PlaceData`) and a
gauge (`New.Floors.Gauge`). A place datum consists of measures on the floors of a tower of
subgroups, a set of close pairs of vectors and a box; a gauge consists of sizes in which volumes are
bounded by powers of one constant. The place `ℂ` lies over a real place of the totally real field,
and the docstrings call it a real place.

## Main definitions and results

* `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar`: the convolution of the measures
  `New.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors is
  `New.Shape.besselHaar`, Lebesgue measure in the free entries of the unipotent group
  `New.Shape.Form.besselU`. Both are invariant, and the Gaussian `New.Floors.dualColumnGaussian`
  fixes the constant.
* `New.Floors.RealPlaceSizes.complexData`, `New.Floors.RealPlaceSizes.gauge`: the place datum and
  the gauge at `ℂ`.
* `New.Floors.RealPlaceSizes.haarRatio`,
  `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul`: the product measure
  `New.Floors.PlaceData.groupMeasure` over all floors is a finite positive multiple of the Haar
  measure, and the multiple is bounded by a ratio of volumes `New.volU` of compact unitary groups.
  The bound (`New.Floors.RealPlaceSizes.inv_groupMeasure_le`) compares two descriptions of the fibre
  measure of the Gram map on tuples `(y_0, y*_0, …, y_(ϱ-1), y*_(ϱ-1), y_ϱ)`: by Haar measure, and
  by choosing the vectors in turn.
* `New.Floors.RealPlaceSizes.exists_orthonormal_mul_eq_zero_and_fixed`: common subspaces of two
  points at `ℂ`, orthogonal to `n` given vectors, of each rank up to the free rank less `3 n`.
* `New.Floors.lengthAt`, `New.Floors.inducedLength`, `New.Floors.realDepth`: the Euclidean length at
  a point of `G₁`, the induced length on a quotient along the frame, and the depth of a frame vector
  as the infimum of |ζ|_g² + |ζ|_g'² over its duals ζ.
* `New.Floors.RealPlaceSizes.stableProducts_eq`, `New.Floors.RealPlaceSizes.depth_eq`: the set 𝔡_a
  (`New.Floors.PlaceData.stableProducts`) is a disc, and its inverse area
  `New.Floors.PlaceData.depth` is `New.Floors.realDepth` divided by π.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.Floors.cellChart`: The chart of floor `l`: if `l = ϱ` and `c ≠ 0`, the boost with parameter
  `c / min 1 ‖c‖`; otherwise the Weyl element `floorWeyl l c`, which is `1` if `l ≥ ϱ` or `c = 0`.
* `New.Floors.cellLaw`: for floor l, the image of the measure with density `cellDensity 𝔰 l` on ℂ
  under `c ↦ (cellChart 𝔰 l c)⁻¹`; the chart is a Weyl element below the top floor ϱ.
* `New.Floors.PlaceData.floorMeasure`: the measure θ_l of floor l of place data; `groupMeasure` is
  𝖬 = (η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η₀ ∗ θ₀), with η_l = `Place.heisenbergMeasure l`.
* `New.LeGramFibre J E m`: the law of `g E` under `m` is at most the fibre measure of the Gram map
  on the tuples with the Gram matrix of `E`.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## Convolution of the measures of the Heisenberg groups

The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor `ϱ + 1`
(`New.Floors.FloorGroups.floorOf`).
-/

namespace New.Floors

open Matrix MeasureTheory Measure RealPlace Fintype Real FloorGroups Finset

variable {𝔰 : Shape}

/-- The Gaussian exp(−π Σ_{b<l}(Σ_i |g_{i,e*_b}|² + (Im g_{e_b,e*_b})²)) on G₁, the inner sum over
the indices i of floor greater than b. -/
noncomputable abbrev dualColumnGaussian (l : ℕ) (g : 𝔰.G₁) : ENNReal :=
  ‖rexp
    (-π *
      ∑ b : Fin 𝔰.ϱ with b.val < l,
        let w : 𝔰.BesselIndex → ℂ := g.val.val *ᵥ Pi.single (eStar b) 1
        ∑ i : 𝔰.BesselIndex with b < floorOf i, ‖w i‖ ^ 2 + (w (Sum.inl b)).im ^ 2)‖ₑ

/-- The Heisenberg element of floor `a` with vector `v` (on the floors above `a`) and skew parameter
`β` sends `e*_a` to `e*_a + v + (β - τ h(v, v)) e_a`, where `v` is extended by zero. -/
lemma heisenbergElem_mulVec_single_eStar (a : Fin 𝔰.ϱ)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar a) 1 =
      Pi.single (eStar a) 1 + inclMatrix ℂ Subtype.val *ᵥ v +
        (β - TraceOne.element * star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ
          𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v) • Pi.single (Sum.inl a) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec]

/-- A Heisenberg element of floor `a` fixes the basis vectors `e*_b` with `b < a`. -/
lemma heisenbergElem_mulVec_single_eStar_of_lt {a b : Fin 𝔰.ϱ} (hb : b < a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar b) 1 =
      Pi.single (eStar b) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec, hb.ne', hb.not_gt]

/-- Let `ν` lie in the unitriangular group `unipotentBelow a` of the floors below `a`, and let `n`
be the Heisenberg element of floor `a` with vector `v` and skew parameter `β`. The Gaussian
`dualColumnGaussian` in the free entries of the columns `e*_b`, `b ≤ a`, of `ν n` is
`exp (-π (|v|² + (Im β)²))` times the Gaussian in those of the columns `e*_b`, `b < a`, of `ν`. -/
lemma dualColumnGaussian_succ_mul_heisenbergElem {a : Fin 𝔰.ϱ} {ν : 𝔰.G₁}
    (hν : ν ∈ unipotentBelow a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    dualColumnGaussian (a + 1) (ν * TraceOne.heisenbergElem a (v, β)) =
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖v i‖ ^ 2 +
        (β : ℂ).im ^ 2))‖ₑ * dualColumnGaussian a ν := by
  -- The element `n` puts `v` and `Im β` into the free entries of column `e*_a` and fixes the
  -- earlier vectors `e*_b`; the element `ν` keeps the free entries of column `e*_a`.
  let col : 𝔰.BesselIndex → ℂ :=
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
      Pi.single (eStar a) 1
  have col_free (i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}) : col i = v i := by
    have h_ne (j : 𝔰.BesselIndex) (hj : floorOf j = a) : i.val ≠ j :=
      fun h ↦ by simpa [h, hj] using i.property
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, i.property, h_ne (.inl a) rfl, h_ne (eStar a) rfl]
  have col_im : (col (.inl a)).im = (β : ℂ).im := by
    have form_real (w : 𝔰.BesselIndex → ℂ) : (star w ⬝ᵥ 𝔰.J₁ *ᵥ w).im = 0 :=
      Complex.conj_eq_iff_im.1 (star_dotProduct_mulVec_comm IsHermitianUnit.conjTranspose_eq w w)
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, -mulVec_mulVec, form_real]
  have col_zero (b : Fin 𝔰.ϱ) (hb : b.val < a) : col (eStar b) = 0 := by
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, Fin.ne_of_lt hb, Fin.not_lt.2 hb.le]
  have col_kept (i : 𝔰.BesselIndex) (hi : a ≤ floorOf i) : (ν *ᵥ col) i = col i :=
    unipotentBelow_mulVec_apply hν col_zero i (.inl hi)
  have h_erase : ({b : Fin 𝔰.ϱ | b.val < a + 1} : Finset (Fin 𝔰.ϱ)).erase a =
      ({b : Fin 𝔰.ϱ | b.val < a} : Finset (Fin 𝔰.ϱ)) := by grind
  push_cast [dualColumnGaussian, ← mulVec_mulVec]
  -- Split off the term of column `e*_a` and compare the summands.
  rw [← add_sum_erase (a := a) _ _ (by simp), h_erase, mul_add, exp_add, enorm_mul,
    ← sum_subtype_eq_sum_filter, subtype_univ]
  congr 4
  · congr 1
    · exact sum_congr rfl fun i _ ↦ by rw [col_kept i i.property.le, col_free]
    · rw [col_kept (.inl a) le_rfl, col_im]
  · exact sum_congr rfl fun b hb ↦ by
      rw [heisenbergElem_mulVec_single_eStar_of_lt (by simpa using hb)]

/-- At the place `ℂ` the measure `heisenbergMeasure a` on the Heisenberg group of floor `a < ϱ` is
the image of Lebesgue measure in `(v, r)` under the map to the Heisenberg element with vector `v`
and skew parameter `r i`. -/
lemma lintegral_heisenbergMeasure_complex (a : Fin 𝔰.ϱ) {f : 𝔰.G₁ → ENNReal} (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g ∂complexPlace.heisenbergMeasure a =
      ∫⁻ x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ,
        f (TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)) := by
  let skew (r : ℝ) : skewAdjoint ℂ := ⟨r * .I, by simp [skewAdjoint.mem_iff]⟩
  have h_skew : MeasurePreserving skew volume complexPlace.skewMeasure := ⟨by fun_prop, rfl⟩
  rw [Place.heisenbergMeasure, dite_eq_left a.is_lt, lintegral_map hf (by fun_prop)]
  exact (((MeasurePreserving.id volume).prod h_skew).lintegral_comp (by fun_prop)).symm

/-- Let `l ≤ ϱ`. The Gaussian `dualColumnGaussian l` has integral `1` against the convolution
`η_0 ∗ ⋯ ∗ η_(l-1)` of the measures `heisenbergMeasure` of the floors below `l`. -/
lemma lintegral_dualColumnGaussian_ascConv {l : ℕ} (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ ν : 𝔰.G₁, dualColumnGaussian l ν ∂ascConv complexPlace.heisenbergMeasure l = 1 := by
  -- Induction on `l`: the Gaussian factors into a standard Gaussian on the Heisenberg group of the
  -- last floor and the Gaussian of the lower floors.
  induction l with
  | zero => simp [ascConv, dualColumnGaussian]
  | succ a ih =>
    lift a to Fin 𝔰.ϱ using hl
    let η : Measure 𝔰.G₁ := ascConv complexPlace.heisenbergMeasure a
    let n (x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ) : 𝔰.G₁ :=
      TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)
    let gauss (x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ) : ENNReal :=
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖x.1 i‖ ^ 2 + x.2 ^ 2))‖ₑ
    calc
      ∫⁻ ν, dualColumnGaussian (a + 1) ν ∂η ∗ₘ complexPlace.heisenbergMeasure a
        = ∫⁻ x, ∫⁻ ν, dualColumnGaussian (a + 1) (ν * n x) ∂η := by
        rw [lintegral_mconv_symm (by fun_prop),
          lintegral_heisenbergMeasure_complex a (by fun_prop)]
      _ = ∫⁻ x, ∫⁻ ν, gauss x * dualColumnGaussian a ν ∂η := by
        refine lintegral_congr fun x ↦
          lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
        rw [dualColumnGaussian_succ_mul_heisenbergElem hν]
        simp [gauss]
      _ = (∫⁻ x, gauss x) * ∫⁻ ν, dualColumnGaussian a ν ∂η :=
        lintegral_lintegral_mul (by fun_prop) (by fun_prop)
      _ = 1 := by rw [lintegral_gaussian_eq_one, ih a.is_lt.le, one_mul]

open scoped Classical in
/-- For `y` in G₁, the Gaussian `dualColumnGaussian ϱ` at `y⁻¹` is the standard Gaussian in the
entries of `y` in the rows `e_a`: the complex entries at the positions `IsFreeEntry` (column `e_b`
or `e*_b` with `b > a`, or a middle column) and the imaginary parts of the entries at
`(e_a, e*_a)`. -/
lemma dualColumnGaussian_inv (y : 𝔰.G₁) :
    dualColumnGaussian 𝔰.ϱ y⁻¹ =
      ‖rexp (-π *
        (∑ p : Fin 𝔰.ϱ × 𝔰.BesselIndex with IsFreeEntry p,
            ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl p.1) p.2‖ ^ 2 +
          ∑ a : Fin 𝔰.ϱ,
            ((y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl a) (eStar a)).im ^ 2))‖ₑ := by
  -- Since `y⁻¹ = J y* J`, column `e*_a` of `y⁻¹` is row `e_a` of `y` up to conjugation, signs and
  -- the exchange of `e_b` with `e*_b`.
  rw [dualColumnGaussian, U.coe_inv IsHermitianInvolution.mul_self]
  congr 3
  simp [sum_filter, sum_prod_type, splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply,
    sum_add_distrib]
  ring

/-- The function `y ↦ dualColumnGaussian ϱ y⁻¹` has integral `1` against the Haar measure
`besselHaar` of the unipotent group 𝖴 = `besselU`. -/
lemma lintegral_dualColumnGaussian_inv_besselHaar :
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU,
      dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar = 1 := by
  classical
  -- The free entries carry `besselHaar` to Lebesgue measure.
  let gauss (x : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ)) : ENNReal :=
    ‖rexp (-π * (∑ p, ‖x.1 p‖ ^ 2 + ∑ a, x.2 a ^ 2))‖ₑ
  calc
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU, dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar
      = ∫⁻ y, gauss (freeEntries IsFreeEntry (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ∂𝔰.besselHaar := by
      refine lintegral_congr fun y ↦ ?_
      rw [dualColumnGaussian_inv, ← sum_subtype_eq_sum_filter, subtype_univ]
      simp [gauss]
    _ = ∫⁻ x, gauss x := measurePreserving_freeEntries_besselHaar.lintegral_comp (by fun_prop)
    _ = 1 := lintegral_gaussian_eq_one

/-- The Haar measure `New.Shape.besselHaar` of the unipotent group 𝖴 = `besselU`, carried to G₁ by
the inclusion, is the convolution η₀ ∗ ⋯ ∗ η_{ϱ−1} of the measures
`New.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors. -/
lemma ascConv_heisenbergMeasure_eq_besselHaar :
    ascConv complexPlace.heisenbergMeasure 𝔰.ϱ = 𝔰.besselHaar.map .val := by
  -- Both measures are invariant under translation by `𝖴` and give a Gaussian the integral `1`.
  refine ext_of_lintegral _ fun f hf ↦ ?_
  set η : Measure 𝔰.G₁ := ascConv complexPlace.heisenbergMeasure 𝔰.ϱ
  have h_gauss_η : ∫⁻ x : 𝔰.G₁, dualColumnGaussian 𝔰.ϱ x ∂η = 1 :=
    lintegral_dualColumnGaussian_ascConv le_rfl
  have h_gauss_haar : ∫⁻ y : (𝔰.middleGram 1).besselU,
    dualColumnGaussian 𝔰.ϱ y⁻¹.val ∂𝔰.besselHaar = 1 :=
    lintegral_dualColumnGaussian_inv_besselHaar
  have h_inv (y : (𝔰.middleGram 1).besselU) : η ∗ₘ dirac y.val = η ∧ dirac y.val ∗ₘ η = η :=
    ascConv_heisenbergMeasure_invariant ((unipotentBelow_eq_besselU le_rfl).ge y.property)
  have h_right (y : (𝔰.middleGram (1 : ℂ)).besselU) :
      ∫⁻ x : 𝔰.G₁, f (x * y) ∂η = ∫⁻ x : 𝔰.G₁, f x ∂η := by
    simp (disch := fun_prop) only [← lintegral_mconv_dirac, h_inv]
  have h_left (y : (𝔰.middleGram (1 : ℂ)).besselU) :
      ∫⁻ x : 𝔰.G₁, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) ∂η = 1 := by
    simp (disch := fun_prop) only [← lintegral_dirac_mconv, h_inv, h_gauss_η]
  calc
    ∫⁻ x, f x ∂η = ∫⁻ y, ∫⁻ x, dualColumnGaussian 𝔰.ϱ y⁻¹.val * f (x * y) ∂η ∂𝔰.besselHaar := by
      simp (disch := fun_prop) only [lintegral_const_mul, h_right, lintegral_mul_const,
        h_gauss_haar, one_mul]
    _ = ∫⁻ x, ∫⁻ y, dualColumnGaussian 𝔰.ϱ y⁻¹.val * f (x * y) ∂𝔰.besselHaar ∂η :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, ∫⁻ y, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y ∂𝔰.besselHaar ∂η := by
      -- almost every `x` lies in `𝖴`; substitute `x * y` for `y`
      refine lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun x hx ↦ ?_
      simpa using lintegral_mul_left_eq_self (μ := 𝔰.besselHaar)
        (fun y ↦ dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y) ⟨x, unipotentBelow_le_besselU hx⟩
    _ = ∫⁻ y, ∫⁻ x, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y ∂η ∂𝔰.besselHaar :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, f x ∂𝔰.besselHaar.map Subtype.val := by
      simp (disch := fun_prop) only [lintegral_mul_const, h_left, one_mul, lintegral_map]

end New.Floors

/-!
## The place datum and the gauge at the complex place

`∗ₘ` is convolution of measures. In comments 𝖴 is the unipotent group `New.Shape.Form.besselU` and H
the image of `U(κ)` in `G₁`.
-/

section RealPlaceGauge

namespace New.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp

variable (𝔰 : Shape) (ρ : ℝ)

/-- The numerical hypotheses at a real place on the shape `𝔰`, a box radius `ρ`, an exponent `s` and
a base `b`. Here ϱ is the number of hyperbolic planes, n = ϱ + 1, k = |κ| is the rank of the
positive summand X₀ and r the rank of the whole space: ρ = b^(6n+2) ≥ 8r with b ≥ 2,
k = s + 3n + 6 ≥ n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. -/
structure RealPlaceSizes (s : ℕ) (b : ℝ) where
  /-- The box radius is ρ = b^(6n+2). -/
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  /-- The box radius ρ is at least eight times the rank r. -/
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  /-- The rank of X₀ is s + 3n + 6. -/
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 6
  /-- The exponent s exceeds 10⁹ n³. -/
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  /-- The rank of X₀ is at least n⁷. -/
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  /-- The number ϱ is at least 10⁸. -/
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  /-- The base b is at least 2. -/
  two_le_b : 2 ≤ b

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- If the squared Euclidean lengths of two vectors add up to less than `1`, all their entries have
modulus at most `1`. -/
lemma norm_apply_le_one_of_sq_add_sq_lt_one {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (h : ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 < 1) (i : ι) : ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 := by
  have hu : ‖toLp 2 u‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 v‖]
  have hv : ‖toLp 2 v‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 u‖]
  exact ⟨(PiLp.norm_apply_le (toLp 2 u) i).trans hu, (PiLp.norm_apply_le (toLp 2 v) i).trans hv⟩

/-- The Haar measure of the compact group `U(κ)`, carried into `𝔰.G₁` by `embedH`, is invariant
under right translation by the image of an element `u` of `U(κ)`. -/
lemma map_embedH_mconv_dirac (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    volume.map (embedH (𝔰 := 𝔰)) ∗ₘ dirac (embedH u) = volume.map embedH := by
  -- `embedH` abbreviates the homomorphism `toBesselH 𝔰 1`.
  change volume.map (toBesselH 𝔰 1) ∗ₘ dirac (toBesselH 𝔰 1 u) = volume.map (toBesselH 𝔰 1)
  rw [← map_dirac, ← map_mconv_monoidHom (toBesselH 𝔰 1) (by fun_prop), mconv_dirac,
    map_mul_right_eq_self]

/-- The place datum at `ℂ`: the unit `levelUnit = 1`, the close pairs `(ω₁, ω₂)` with
`|ω₁|² + |ω₂|² < 1` for the Euclidean length, the box `‖x‖ ≤ ρ` in operator norm, all positions
allowed, `measureH` the Haar measure of the compact group `U(κ)` carried into `𝔰.G₁`, and
`topFloorMeasure` the law `cellLaw ϱ` of floor `ϱ` convolved with `measureH`. -/
@[simps toHyperbolicBasis topFloorMeasure measureH levelUnit closePairs boxSet positions]
def RealPlaceSizes.complexData : PlaceData {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 where
  toHyperbolicBasis := complexBasis 𝔰
  topFloorMeasure := cellLaw 𝔰.ϱ ∗ₘ volume.map embedH
  measureH := volume.map embedH
  levelUnit := 1
  closePairs := {u : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ) |
    ‖toLp 2 u.1‖ ^ 2 + ‖toLp 2 u.2‖ ^ 2 < 1}
  boxSet := {x : (𝔰.middleGram (1 : ℂ)).G | ‖x.val.val‖ ≤ ρ}
  positions := Set.univ
  topFloorMeasure_mem_and_map_eq := by
                        refine ⟨ae_mem_mconv ?_ ?_ measurableSet_floorGroup,
                          map_orbitPoint_cellLaw_top (by simp [hF.k_eq])⟩
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall fun _ ↦ inv_mem cellChart_mem_floorGroup)
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall embedH_mem_floorGroup)
  measureH_mem_and_invariant_and_le_one := by
                            refine ⟨?_, fun s hs ↦ ?_, fun _ ↦ prob_le_one⟩
                            · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                                (.of_forall toBesselH_mem)
                            · obtain ⟨u, rfl⟩ : ∃ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
                                s = toBesselH 𝔰 1 u :=
                                exists_eq_toBesselH hs isUnit_one
                              exact map_embedH_mconv_dirac u
  star_levelUnit := by simp
  isOpen_closePairs_and_zero_mem_and_isCompact_closure := by
                                         refine ⟨isOpen_lt (by fun_prop) continuous_const, by simp,
                                           ((isBounded_closedBall (x := 0) (r := 1)).subset fun u
                                             hu ↦ ?_).isCompact_closure⟩
                                         simpa [Prod.norm_def, pi_norm_le_iff_of_nonneg, forall_and]
                                           using
                                           norm_apply_le_one_of_sq_add_sq_lt_one hu
  isCompact_boxSet_and_measurableSet_positions := ⟨isCompact_U_norm_le ρ, MeasurableSet.univ⟩

/-- A chosen constant c in [0, ∞] with 𝖬 = c · dy, where 𝖬 is the product `groupMeasure` of the
measures of all floors of the place datum at ℂ and dy is the Haar measure `volume` on G₁. -/
def RealPlaceSizes.haarRatio : ℝ≥0∞ :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius, and let
`θ_l = floorMeasure l` be the measure of floor `l` of the place datum `complexData` at `ℂ`. Let `E`
be the tuple of the basis vectors of the floors below `l`, and `E'` the same tuple with the frame
vector `besselFrame l` of floor `l` added; `q` is its set of indices. If the image of `m` under
`g ↦ g E` is at most the fibre measure of the Gram map over the Gram matrix of `E` (`LeGramFibre`),
then the same holds for `E'` and the image of the product of `m` and `θ_l / 2` under
`(g, σ) ↦ g σ⁻¹ E'`. -/
lemma RealPlaceSizes.leGramFibre_mconv_floorMeasure (hF : RealPlaceSizes 𝔰 ρ s b) (l : Fin 𝔰.n)
    {m : Measure 𝔰.G₁} [SFinite m] {q : 𝔰.BesselIndex → Prop} [DecidablePred q]
    (hq : ∀ i : 𝔰.BesselIndex, q i ↔ floorOf i < l ∨ i = 𝔰.besselFrame l)
    (hm : LeGramFibre 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex)) m) :
    LeGramFibre 𝔰.J₁ (inclMatrix ℂ (Subtype.val : Subtype q → 𝔰.BesselIndex))
      (m ∗ₘ ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure l).inv)) := by
  have h_law : (hF.complexData.floorMeasure l).inv.map
      (fun g : 𝔰.G₁ ↦ g *ᵥ Pi.single (𝔰.besselFrame l) (1 : ℂ)) =
        (complexBasis 𝔰).floorQuadricMeasure l := by
    rw [Measure.inv, Measure.map_map (by fun_prop) measurable_inv]
    exact (hF.complexData.measurePreserving_orbitPoint l).map_eq
  have h_mem : ∀ᵐ g : 𝔰.G₁ ∂(hF.complexData.floorMeasure l).inv, g ∈ floorGroup l :=
    (ae_map_iff measurable_inv.aemeasurable measurableSet_floorGroup).2
      (hF.complexData.ae_floorMeasure_mem.mono fun _ ↦ inv_mem)
  refine hm.insert (by simp [floorOf_besselFrame]) hq ?_ (ae_smul_measure h_mem _)
  simp (disch := fun_prop) only [Measure.map_smul, h_law]
  exact leFibreMeasure_frameVector l

/-- An element `g` of the Heisenberg group `floorUnipotent a` of floor `a` fixes `e_a` and the basis
vectors of lower floors: in these columns `k` it agrees with the identity matrix. -/
lemma apply_of_mem_floorUnipotent {a : Fin 𝔰.ϱ} {g : 𝔰.G₁} (hg : g ∈ floorUnipotent a)
    (i k : 𝔰.BesselIndex) (hk : floorOf k < a ∨ k = .inl a) :
    g.val.val i k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i k := by
  obtain ⟨h_floor, h_unip⟩ : g ∈ floorGroup a ∧ g ∈ unipotentBelow (a + 1) := hg
  obtain hk | rfl := hk
  · exact mem_floorGroup.1 h_floor i k hk
  by_cases hi : floorOf i < a
  · exact apply_eq_one_apply_of_mem_floorGroup h_floor i _ (.inl ⟨hi, hi.trans a.is_lt⟩)
  · -- `g` is unitriangular for `BesselIndex.level`, and `i` has level at least that of `e_a`.
    have h_level : BesselIndex.level (.inl a : 𝔰.BesselIndex) = a := rfl
    have h_le : BesselIndex.level (.inl a : 𝔰.BesselIndex) ≤ BesselIndex.level i := by
      grind [floorOf_level_cases i]
    have h_mem : g ∈ partialUnitriangularGroup (a + 1) :=
      unipotentBelow_le_partialUnitriangularGroup h_unip
    exact mem_partialUnitriangularGroup.1 h_mem i _ h_le (by simp [h_level])

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius, and let `l ≤ ϱ`. For the
place datum `complexData` at `ℂ`, the measure `partialGroupMeasure 0 l` is the product
`(η_(l-1) ∗ θ_(l-1)) ∗ ⋯ ∗ (η_0 ∗ θ_0)`, where `η_a` is the measure of the Heisenberg group of floor
`a` and `θ_a` the measure of floor `a`. Its image under `g ↦ g⁻¹ (e_0, e*_0, …, e_(l-1), e*_(l-1))`,
divided by `2 ^ (2 l)`, is at most the fibre measure of the Gram map on the tuples with the Gram
matrix of the first `l` hyperbolic pairs. -/
lemma RealPlaceSizes.leGramFibre_partialGroupMeasure (hF : RealPlaceSizes 𝔰 ρ s b) {l : ℕ}
    (hl : l ≤ 𝔰.ϱ) :
    LeGramFibre 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex))
      ((2⁻¹ : ℝ≥0∞) ^ (2 * l) • (hF.complexData.partialGroupMeasure 0 l).inv) := by
  -- Choose the vectors of the tuple in turn.
  induction l with
  | zero =>
    have : IsEmpty {i : 𝔰.BesselIndex // floorOf i < 0} := ⟨fun i ↦ Nat.not_lt_zero _ i.2⟩
    simpa [descConv, Measure.inv] using leGramFibre_dirac _
  | succ a ih =>
    lift a to Fin 𝔰.ϱ using hl
    have h_split : (2⁻¹ : ℝ≥0∞) ^ (2 * (a.val + 1)) •
      (hF.complexData.partialGroupMeasure 0 (a + 1)).inv =
        (((2⁻¹ : ℝ≥0∞) ^ (2 * a.val) • (hF.complexData.partialGroupMeasure 0 a).inv) ∗ₘ
          ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure a).inv)) ∗ₘ
            ((2⁻¹ : ℝ≥0∞) • complexPlace.heisenbergMeasure a) := by
      simp only [descConv_succ, inv_mconv, Measure.inv_eq_self, mconv_smul_left, mconv_smul_right,
        smul_smul, mconv_assoc]
      ring_nf
    have h_index (i : 𝔰.BesselIndex) :
        floorOf i < a + 1 ↔ (floorOf i < a ∨ i = .inl a) ∨ i = eStar a := by
      obtain i | (i | i) | i := i <;> simp <;> lia
    -- Add the frame vector `e_a`, then the dual vector `e*_a`.
    have h_frame : LeGramFibre 𝔰.J₁
        (inclMatrix ℂ
          (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} → 𝔰.BesselIndex))
        (((2⁻¹ : ℝ≥0∞) ^ (2 * a.val) • (hF.complexData.partialGroupMeasure 0 a).inv) ∗ₘ
          ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure a).inv)) :=
      hF.leGramFibre_mconv_floorMeasure a.castSucc (by simp) (ih a.2.le)
    rw [h_split]
    refine h_frame.insert (j := eStar a) (by simp) h_index ?_ ?_
    · have h_zero : (𝔰.J₁ (eStar a) (eStar a)).re = 0 := by simp
      simp (disch := fun_prop) only [Measure.map_smul, h_zero]
      exact leFibreMeasure_dualVector a
    · exact ae_smul_measure (ae_mem_floorUnipotent.mono fun _ ↦ apply_of_mem_floorUnipotent) _

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. Let `groupMeasure` be the
product of the Heisenberg and floor measures of all floors of the place datum `complexData` at `ℂ`.
Its image under inversion is at most `volU r / volU k` times the Haar measure `volume` of `G₁`. -/
lemma RealPlaceSizes.inv_groupMeasure_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure.inv ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by
  -- Add `z` to the hyperbolic pairs. The complement `X₀` of this tuple is definite, and the
  -- measure of floor `ϱ + 1` is the Haar measure of `U(X₀)`.
  have h_disjoint (i : {i : 𝔰.BesselIndex // floorOf i < 𝔰.n}) (j : 𝔰.κ) :
      i.val ≠ 𝔰.indexX₀ j := fun h ↦ by simpa [h] using i.2
  have h_bij : Function.Bijective (Sum.elim Subtype.val 𝔰.indexX₀ :
      {i : 𝔰.BesselIndex // floorOf i < 𝔰.n} ⊕ 𝔰.κ → 𝔰.BesselIndex) :=
    ⟨Subtype.val_injective.sumElim (fun _ _ h ↦ by simpa using h) h_disjoint,
      by rintro (i | (i | i) | i) <;> simp⟩
  let e : {i : 𝔰.BesselIndex // floorOf i < 𝔰.n} ⊕ 𝔰.κ ≃ 𝔰.BesselIndex := .ofBijective _ h_bij
  have h_index (i : 𝔰.BesselIndex) :
      floorOf i < 𝔰.n ↔ floorOf i < 𝔰.top ∨ i = 𝔰.besselFrame 𝔰.top := by
    obtain i | (i | i) | i := i <;> simp
  let m : Measure 𝔰.G₁ := ((2⁻¹ : ℝ≥0∞) ^ (2 * 𝔰.ϱ) •
    (hF.complexData.partialGroupMeasure 0 𝔰.ϱ).inv) ∗ₘ
    ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure 𝔰.ϱ).inv)
  have h_tuple : LeGramFibre 𝔰.J₁ (inclMatrix ℂ (e ∘ inl)) m :=
    hF.leGramFibre_mconv_floorMeasure 𝔰.top h_index (hF.leGramFibre_partialGroupMeasure le_rfl)
  calc hF.complexData.groupMeasure.inv
      = (hF.complexData.partialGroupMeasure 0 𝔰.ϱ).inv ∗ₘ (hF.complexData.floorMeasure 𝔰.ϱ).inv ∗ₘ
          volume.map embedH := by simp [descConv_succ, inv_mconv, mconv_assoc]
    _ = (2 : ℝ≥0∞) ^ (2 * 𝔰.ϱ + 1) • (m ∗ₘ volume.map embedH) := by
        simp only [m, mconv_smul_left, mconv_smul_right, smul_smul, mconv_assoc, ← pow_succ',
          ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_smul]
    _ ≤ (2 : ℝ≥0∞) ^ (2 * 𝔰.ϱ + 1) •
          ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k / 2 ^ (2 * 𝔰.ϱ + 1)) • volume := by
        gcongr
        exact h_tuple.mconv_embedH_le e fun _ ↦ rfl
    _ = ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by
        rw [smul_smul, ← ofReal_ofNat, ← ofReal_pow zero_le_two, ← ofReal_mul (by positivity),
          mul_div_cancel₀ _ (by positivity)]

/-- The convolution `groupMeasure` of the Heisenberg and floor measures of all floors of the place
datum at `ℂ` is `haarRatio` times the Haar measure of `G₁`. -/
lemma RealPlaceSizes.groupMeasure_eq_haarRatio_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure = hF.haarRatio • volume :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose_spec

/-- Assume the numerical hypotheses `hF`. The constant `haarRatio`, the ratio of the measure
`groupMeasure` of the place datum at ℂ to the Haar measure of `G₁`, is at most `volU r / volU k`, a
ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.haarRatio ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
  -- Haar measure is invariant under inversion. Compare the measures of a ball.
  have h_inv : hF.complexData.groupMeasure.inv = hF.haarRatio • volume := by
    simp [hF.groupMeasure_eq_haarRatio_smul, Measure.inv, Measure.map_smul,
      measurable_inv.aemeasurable]
  have h_smul_le : hF.haarRatio • (volume : Measure 𝔰.G₁) ≤
      ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume :=
    h_inv.symm.trans_le hF.inv_groupMeasure_le
  let B : Set 𝔰.G₁ := {g | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 2}
  have hB_ne_zero : volume B ≠ 0 := measure_sublevel_ne_zero volume
  have hB_ne_top : volume B ≠ ∞ := (isCompact_U_norm_le (J := 𝔰.J₁) 2).measure_ne_top
  have h_le : hF.haarRatio * volume B ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) * volume B :=
    h_smul_le B
  exact (ENNReal.mul_le_mul_iff_left hB_ne_zero hB_ne_top).1 h_le

open PlaceData Shape in
/-- Assume the numerical hypotheses `hF`. Let `f` be a measurable function on `G₁` that is invariant
on the left under the unipotent group 𝖴 = `besselU`. Its integral against the convolution
`quotientMeasureFrom 0` of the floor measures of the place datum `complexData` at `ℂ` is `haarRatio`
times its integral against `besselQuotMeasure`, which integrates over `𝖴 \ G₁`. -/
lemma RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul (hF : RealPlaceSizes 𝔰 ρ s b)
    {f : 𝔰.G₁ → ℝ≥0∞} (hf : Measurable f) (h_inv : besselU.FixesLeft f) :
    ∫⁻ g : 𝔰.G₁, f g ∂hF.complexData.quotientMeasureFrom 0 =
      hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by
  -- `groupMeasure` is `du ∗ θ`, with `θ` the convolution of the measures of the floors. So
  -- `(g, u) ↦ u g` carries `θ × du` to `haarRatio` times Haar measure, and `θ` represents the
  -- quotient of that measure by 𝖴.
  set θ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0 with hθ
  have h_conv : 𝔰.besselHaar.map .val ∗ₘ θ = hF.haarRatio • volume := by
    simpa [hθ, partialGroupMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
      hF.groupMeasure_eq_haarRatio_smul
  have h_incl : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ ((p.2 : 𝔰.G₁), p.1))
      (θ.prod 𝔰.besselHaar) ((𝔰.besselHaar.map .val).prod θ) := by
    have h_val : MeasurePreserving Subtype.val 𝔰.besselHaar (𝔰.besselHaar.map .val) :=
      measurable_subtype_coe.measurePreserving _
    exact (h_val.prod (.id θ)).comp measurePreserving_swap
  have h_mul : MeasurePreserving (fun p : 𝔰.G₁ × 𝔰.G₁ ↦ p.1 * p.2)
      ((𝔰.besselHaar.map .val).prod θ) (hF.haarRatio • volume) := ⟨measurable_mul, h_conv⟩
  have h_unfold : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ p.2 • p.1) (θ.prod 𝔰.besselHaar)
      (hF.haarRatio • volume) := h_mul.comp h_incl
  have h_law : ProbabilityTheory.IdentDistrib f f
      (orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume)) θ :=
    identDistrib_orbitMeasure_of_unfold (.id _) h_unfold hf measurable_id fun u ↦ h_inv u u.2
  calc ∫⁻ g : 𝔰.G₁, f g ∂θ
      = ∫⁻ g : 𝔰.G₁, f g ∂orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume) :=
        h_law.lintegral_eq.symm
    _ = hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by
        simp [withDensity_smul_measure]

open PlaceData Shape in
/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. The measure `groupMeasure`
of the place datum `complexData` at `ℂ` is a number `haarRatio`, neither `0` nor `∞`, times the Haar
measure `volume` of `G₁`. For measurable `f` invariant on the left under 𝖴, the integral of `f`
against `quotientMeasureFrom 0 = θ_(ϱ+1) ∗ ⋯ ∗ θ_0`, the product of the measures of the floors, is
`haarRatio` times its integral against `besselQuotMeasure`, the Haar measure weighted by a cutoff
for 𝖴. Moreover `haarRatio` is at most `volU r / volU k`, a ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
    hF.complexData.groupMeasure = hF.haarRatio • volume ∧
    (∀ f : 𝔰.G₁ → ℝ≥0∞, Measurable f → besselU.FixesLeft f →
      ∫⁻ g : (𝔰.middleGram (1 : ℂ)).G, f g ∂hF.complexData.quotientMeasureFrom 0 =
        hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure) ∧
    ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  have h_smul : hF.complexData.groupMeasure = hF.haarRatio • volume :=
    hF.groupMeasure_eq_haarRatio_smul
  have h_ne_zero : hF.haarRatio ≠ 0 := fun h_zero ↦ by
    simp [h_zero, partialGroupMeasure_ne_zero] at h_smul
  refine ⟨⟨h_ne_zero, (hF.haarRatio_le.trans_lt ofReal_lt_top).ne⟩, h_smul,
    fun f ↦ hF.lintegral_quotientMeasureFrom_eq_haarRatio_mul, ?_⟩
  have hk : 0 < volU 𝔰.k := volU_pos 𝔰.k
  have hr : 0 < volU 𝔰.r := volU_pos 𝔰.r
  calc ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio
      ≤ ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
        grw [hF.haarRatio_le]
    _ = 1 := by
        rw [← ofReal_mul (div_pos hk hr).le, div_mul_div_cancel₀ hr.ne', div_self hk.ne',
          ofReal_one]

/-- The measure `groupMeasure` of the place datum at `ℂ` is a Haar measure on `G₁`. -/
instance : hF.complexData.groupMeasure.IsHaarMeasure := by
  simp [hF.haarRatio_ne_zero_and_groupMeasure_eq_smul, IsHaarMeasure.smul]

attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open Fock Set ComplexOrder ProbabilityTheory Complex EuclideanSpace Size

/-- The polydisc of radius `r` in `ι → ℂ` has volume `(π r²) ^ card ι`. -/
lemma volume_closedBall_pi_complex {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : ι → ℂ) r) = ENNReal.ofReal ((π * r ^ 2) ^ card ι) := by
  rw [MeasureTheory.volume_pi_closedBall _ hr, ofReal_pow (by positivity), ofReal_mul pi_pos.le,
    ofReal_pow hr, ← NNReal.coe_real_pi, ofReal_coe_nnreal, mul_comm]
  simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ]

/-- If the rank of `C` plus `d` is at most the number of columns of `C`, then some `d` columns of a
unitary matrix `Q` lie in the kernel of `C`. -/
lemma exists_unitary_mul_submatrix_eq_zero {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) {d : ℕ} (hd : C.rank + d ≤ card ι) :
    ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = d ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 := by
  -- Take eigenvectors of `Cᴴ * C` with eigenvalue `0`.
  have H : (Cᴴ * C).IsHermitian := C.isHermitian_conjTranspose_mul_self
  have h_rank : C.rank = card {i : ι // H.eigenvalues i ≠ 0} := by
    rw [← H.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
  obtain ⟨D, hD, D_card⟩ : ∃ D ⊆ ({i | H.eigenvalues i = 0} : Finset ι), D.card = d :=
    Finset.exists_subset_card_eq (by grind [card_subtype_compl, card_subtype])
  refine ⟨H.eigenvectorUnitary, D, D_card, ?_⟩
  rw [← conjTranspose_mul_self_mul_eq_zero]
  ext a i
  have h_eig : H.eigenvalues i = 0 := by simpa using hD i.2
  have h_ker : (Cᴴ * C) *ᵥ ⇑(H.eigenvectorBasis i) = 0 := by
    rw [H.mulVec_eigenvectorBasis, h_eig, zero_smul]
  exact congrFun h_ker a

/-- Let `Q` be a unitary matrix and `D` a nonempty set of indices. Send `u` to the squared length of
the coordinates in `D` of `Qᴴ u` and to the other coordinates. This carries Lebesgue measure to the
product of Lebesgue measure and the measure on `r > 0` with density
`sphereDensity #D r / 2 = π ^ #D r ^ (#D - 1) / (#D - 1)!`. -/
lemma measurePreserving_normSq_prod_compl {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by
  have h_unitary : MeasurePreserving (fun u : ι → ℂ ↦ Q.valᴴ *ᵥ u) volume volume :=
    complexPlace.measurePreserving_mulVec Q.valᴴ (Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (star Q).2))
  have h_split : MeasurePreserving
      (fun w : ι → ℂ ↦ (fun i : D ↦ w i, fun i : {i : ι // i ∉ D} ↦ w i)) volume volume := by
    have h_pi := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ D)
    rwa [Subsingleton.elim (Subtype.fintype (· ∈ D)) inferInstance] at h_pi
  exact ((measurePreserving_normSq_sphereDensity.prod (.id _)).comp h_split).comp h_unitary

/-- If the entries of `u` have modulus at most `R` and `Q` is unitary, then the entries of `Qᴴ u`
have modulus at most `card ι * R`. -/
lemma norm_unitary_conjTranspose_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) {R : ℝ} {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ R) (i : ι) :
    ‖(Q.valᴴ *ᵥ u) i‖ ≤ card ι * R := by
  calc ‖(Q.valᴴ *ᵥ u) i‖ ≤ ∑ k : ι, ‖star (Q.val k i) * u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, 1 * R := by
        gcongr with k
        grw [norm_mul, norm_star, entry_norm_bound_of_unitary Q.2, hu k]
    _ = card ι * R := by simp

/-- The integral of `(36 / r) ^ s` over `0 < r ≤ R` against the density
`sphereDensity (s + 1) r / 2 = π ^ (s + 1) r ^ s / s!` is at most `4 * 3 ^ 144 * R`. -/
lemma setLIntegral_inv_pow_sphereDensity_le (s : ℕ) (R : ℝ) :
    ∫⁻ r : ℝ in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioi 0)).withDensity
          (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)) ≤
      ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
  have integrand_le (r : ℝ) (hr : 0 < r) : ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
      (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤ ENNReal.ofReal (4 * 3 ^ 144) := by
    rw [← ofReal_inv_of_pos (by positivity), ← ofReal_pow (by positivity),
      ← ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    calc sphereDensity (s + 1) r / 2 * (r / 36)⁻¹ ^ s = π * ((π * 36) ^ s / s.factorial) := by
          simp only [sphereDensity, Nat.add_sub_cancel, inv_div, div_pow, mul_pow, pow_succ]
          field
      _ ≤ 4 * ((4 * 36) ^ s / s.factorial) := by gcongr <;> exact pi_le_four
      _ ≤ 4 * rexp (4 * 36) := by grw [pow_div_factorial_le_exp _ (by norm_num) s]
      _ = 4 * rexp 1 ^ 144 := by norm_num [exp_one_pow]
      _ ≤ 4 * 3 ^ 144 := by grw [exp_one_lt_three]
  rw [restrict_withDensity measurableSet_Iic, restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  calc _ ≤ ∫⁻ r : ℝ in Ioc 0 R, ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
          (ENNReal.ofReal (r / 36))⁻¹ ^ s :=
        lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _
    _ ≤ ∫⁻ _r : ℝ in Ioc 0 R, ENNReal.ofReal (4 * 3 ^ 144) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr ↦ integrand_le r hr.1
    _ = ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- Let n = `𝔰.n` = ϱ + 1; the shape 𝔰 enters only through this number. Let C be a matrix with
s + 1 + 3 n ≤ L columns and rank at most 3 n, and let L ≥ 4. The kernel of C contains orthonormal
vectors, the columns of a matrix O, such that for every j the integral of (36 / |Oᴴ u|²)^s over the
u with entries of modulus at most L^j is at most (L²)^(99 n (j+1)). -/
lemma exists_orthonormal_ker_lintegral_le {𝔰 : Shape} {s : ℕ} {L : ℝ} {m ι : Type}
    [Fintype m] [Fintype ι] [DecidableEq ι] (C : Matrix m ι ℂ)
    (hcard : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (hrank : C.rank ≤ 3 * 𝔰.n) (hL : card ι ≤ L) :
    ∃ (D : Finset ι) (O : Matrix ι D ℂ),
      C * O = 0 ∧ Oᴴ * O = 1 ∧
      ∀ j : ℕ,
        ∫⁻ u : ι → ℂ in {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j},
            (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
          (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  -- The columns of `O` are `s + 1` columns of a unitary matrix `Q`. Pass to the basis `Q`; of the
  -- coordinates in `D` keep only `|Oᴴ u|²`, of law `μ`. The integral splits as a product.
  obtain ⟨Q, D, D_card, hCO⟩ : ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = s + 1 ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 :=
    exists_unitary_mul_submatrix_eq_zero C (by lia)
  set O : Matrix ι D ℂ := Q.val.submatrix id (↑)
  have hO : Oᴴ * O = 1 := by
    have hQ : Q.valᴴ * Q.val = 1 := Unitary.star_mul_self_of_mem Q.2
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hQ]
    exact submatrix_one _ Subtype.val_injective
  refine ⟨D, O, hCO, hO, fun j ↦ ?_⟩
  have : Nonempty D := (D.card_pos.1 (by lia)).coe_sort
  have hL_pos : 0 < L := by linarith
  let μ : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)
  let Φ (u : ι → ℂ) : ℝ × ({i : ι // i ∉ D} → ℂ) :=
    (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖, fun i ↦ (Q.valᴴ *ᵥ u) i)
  have h_coord (u : ι → ℂ) : Oᴴ *ᵥ u = fun i : D ↦ (Q.valᴴ *ᵥ u) i := rfl
  have hΦ : MeasurePreserving Φ volume (μ.prod volume) := by
    simpa only [Φ, μ, h_coord, card_coe, D_card] using measurePreserving_normSq_prod_compl Q D
  let R : ℝ := L * (L * L ^ j) ^ 2
  let B : Set ({i : ι // i ∉ D} → ℂ) := closedBall 0 (L * L ^ j)
  have box_subset : {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j} ⊆ Φ ⁻¹' Iic R ×ˢ B := by
    intro u hu
    have coord_le (i : ι) : ‖(Q.valᴴ *ᵥ u) i‖ ≤ L * L ^ j := by
      grw [norm_unitary_conjTranspose_mulVec_le Q hu i, hL]
    refine ⟨?_, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ coord_le i)⟩
    calc ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ = ∑ i : D, ‖(Q.valᴴ *ᵥ u) i‖ ^ 2 := by
          rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm, norm_sq_eq, h_coord]
      _ ≤ ∑ _i : D, (L * L ^ j) ^ 2 := by
          gcongr with i
          exact coord_le i
      _ = D.card * (L * L ^ j) ^ 2 := by simp
      _ ≤ L * (L * L ^ j) ^ 2 := by grw [D.card_le_univ, hL]
  have hB : volume B = ENNReal.ofReal ((π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)) := by
    have h_compl : card {i : ι // i ∉ D} = 3 * 𝔰.n := by simp [hcard, D_card]
    rw [volume_closedBall_pi_complex (by positivity), h_compl]
  have const_le : 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) ≤
      (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
    have h3 : 3 ≤ L := by linarith
    have h_exp : 145 + (2 * j + 3) * (3 * 𝔰.n + 1) ≤ 2 * (99 * 𝔰.n * (j + 1)) := by
      nlinarith only [Nat.succ_pos 𝔰.ϱ, show 𝔰.n = 𝔰.ϱ + 1 from rfl]
    calc 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)
        ≤ L * L ^ 144 * R * (L * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) := by
          gcongr
          exact pi_le_four.trans h4
      _ = L ^ (145 + (2 * j + 3) * (3 * 𝔰.n + 1)) := by
          simp only [R]
          ring
      _ ≤ L ^ (2 * (99 * 𝔰.n * (j + 1))) := pow_le_pow_right₀ (by linarith) h_exp
      _ = (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := pow_mul ..
  calc
    _ ≤ ∫⁻ u in Φ ⁻¹' Iic R ×ˢ B, (ENNReal.ofReal ((Φ u).1 / 36))⁻¹ ^ s :=
      lintegral_mono_set box_subset
    _ = ∫⁻ p in Iic R ×ˢ B, (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s ∂μ.prod volume :=
      hΦ.setLIntegral_comp_preimage (f := fun p ↦ (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s)
        (measurableSet_Iic.prod measurableSet_closedBall) (by fun_prop)
    _ = (∫⁻ r in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s ∂μ) * volume B := by
      rw [← prod_restrict, lintegral_prod_symm _ (by fun_prop)]
      simp [Set.univ_inter]
    _ ≤ ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R * volume B := by
      grw [setLIntegral_inv_pow_sphereDensity_le]
    _ ≤ (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
      rw [hB, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity), ← ofReal_pow hL_pos.le,
        ← ofReal_pow (by positivity)]
      exact ofReal_le_ofReal const_le

/-- The box size `ρ` is at least 4, being at least 8 times the rank. -/
lemma RealPlaceSizes.four_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ := by
  have hr : (1 : ℝ) ≤ 𝔰.r := by exact_mod_cast card_pos_iff.2 ⟨𝔰.besselFrame 𝔰.top⟩
  linarith [hF.eight_mul_r_le_rho]

/-- Let `e = orthonormalPart` be the matrix whose columns are the free orthonormal basis vectors of
the place datum at `ℂ`, and let `g` be in the unitary group `G₁` of the form of matrix `J₁`. If `J₁`
fixes `g e w`, then `g e w` and `w` have the same Euclidean length. -/
lemma RealPlaceSizes.norm_sq_mulVec_of_fixed (hF : RealPlaceSizes 𝔰 ρ s b) (g : 𝔰.G₁)
    (w : hF.complexData.FreeIndex → ℂ)
    (h_fix :
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w) :
    ‖toLp 2 (g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have he : eᴴ * (𝔰.J₁ * e) = 1 := by
    ext
    simp [e, complexBasis, Matrix.mul_apply, splitGram, middleGram, Matrix.one_apply, PlaceData.freeIndex,
      Subtype.val_inj]
  calc ‖toLp 2 (g.val.val *ᵥ e *ᵥ w)‖ ^ 2
      = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ g.val.val *ᵥ e *ᵥ w‖ := by
        rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm]
    _ = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w‖ := by rw [h_fix]
    _ = ‖star (e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ e *ᵥ w‖ := by rw [U.form_mulVec_mulVec]
    _ = ‖star w ⬝ᵥ w‖ := by simp [he]

/-- At a real place, with `⟨u, v⟩ = star u ⬝ᵥ J₁ v`, the numbers `⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩` for two
close pairs `(ω₁, ω₂)` and `(ω'₁, ω'₂)`, which form the set `productDifferences`, have modulus at
most `1`. -/
lemma RealPlaceSizes.norm_le_of_mem_productDifferences (hF : RealPlaceSizes 𝔰 ρ s b) {c : ℂ}
    (hc : c ∈ hF.complexData.productDifferences) : ‖c‖ ≤ 1 := by
  obtain ⟨⟨ω₁, ω₂⟩, h_close, ⟨ω₁', ω₂'⟩, h_close', rfl⟩ := hc
  have form_le (u v : 𝔰.BesselIndex → ℂ) :
      ‖star u ⬝ᵥ 𝔰.J₁ *ᵥ v‖ ≤ (‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2) / 2 := by
    rw [dotProduct_comm]
    refine (norm_inner_J₁_le (v := toLp 2 u) (w := toLp 2 v)).trans ?_
    linarith [two_mul_le_add_sq ‖toLp 2 u‖ ‖toLp 2 v‖]
  change ‖toLp 2 ω₁‖ ^ 2 + ‖toLp 2 ω₂‖ ^ 2 < 1 at h_close
  change ‖toLp 2 ω₁'‖ ^ 2 + ‖toLp 2 ω₂'‖ ^ 2 < 1 at h_close'
  simp only [complexData_levelUnit, inv_one, Units.val_one, one_mul]
  grw [norm_sub_le, form_le, form_le]
  linarith

/-- Assume the numerical hypotheses `hF`, and let `e = orthonormalPart` embed the span `X'` of the
free orthonormal basis vectors of the place datum at `ℂ` into the space. The common vectors are the
`w` in `X'` with `v w = 0` and `|x⁻¹ e w|² + |(x y)⁻¹ e w|² < 1`. Let the columns of `O` be
orthonormal, killed by `v`, and carried by `x⁻¹ e` and `(x y)⁻¹ e` into the space on which `J₁` is
the identity. If `r = |Oᴴ u|²` is not `0`, the products `⟨u, w⟩` with the common vectors `w` cover
the closed disc of radius `|Oᴴ u| / 2`. -/
lemma RealPlaceSizes.closedBall_subset_image_commonVectors (hF : RealPlaceSizes 𝔰 ρ s b)
    {D : Type} [Fintype D] [DecidableEq D] {x y : 𝔰.G₁}
    {v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ}
    {O : Matrix hF.complexData.FreeIndex D ℂ}
    (hO : Oᴴ * O = 1) (hv : v * O = 0)
    (h_fix : ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁), ∀ t : D → ℂ,
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t)
    {u : hF.complexData.FreeIndex → ℂ} {r : ℂ} (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r)
    (hr_ne : r ≠ 0) :
    closedBall 0 (|√‖r‖| / 2) ⊆ (fun w : hF.complexData.FreeIndex → ℂ ↦ star u ⬝ᵥ w) ''
      hF.complexData.commonVectors x y v := by
  intro t ht
  rw [mem_closedBall_zero_iff] at ht
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  -- The multiple `w` of `O Oᴴ u` with `⟨u, w⟩ = t` has length at most `1 / 2`.
  let w : hF.complexData.FreeIndex → ℂ := O *ᵥ (t / r) • Oᴴ *ᵥ u
  have h_adj (z : hF.complexData.FreeIndex → ℂ) (z' : D → ℂ) :
      star z ⬝ᵥ O *ᵥ z' = star (Oᴴ *ᵥ z) ⬝ᵥ z' := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have h_prod : star u ⬝ᵥ w = t := by
    rw [h_adj, dotProduct_smul, hr, smul_eq_mul, div_mul_cancel₀ t hr_ne]
  have h_len : ‖star w ⬝ᵥ w‖ ≤ 4⁻¹ := by
    have h_back : Oᴴ *ᵥ w = (t / r) • Oᴴ *ᵥ u := by rw [mulVec_mulVec, hO, one_mulVec]
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_ne
    calc ‖star w ⬝ᵥ w‖ = ‖star (t / r) * (t / r * r)‖ := by
          rw [h_adj, h_back, star_smul, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul,
            smul_eq_mul]
      _ = ‖t‖ ^ 2 / ‖r‖ := by
          rw [div_mul_cancel₀ t hr_ne, norm_mul, norm_star, norm_div]
          ring
      _ ≤ (|√‖r‖| / 2) ^ 2 / ‖r‖ := by gcongr
      _ = 4⁻¹ := by
          rw [div_pow, sq_abs, sq_sqrt hr_pos.le]
          field
  refine ⟨w, ⟨by simp [w, hv], ?_⟩, h_prod⟩
  change ‖toLp 2 (x⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 + ‖toLp 2 ((x * y)⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 < 1
  rw [hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inl rfl) _),
    hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inr rfl) _)]
  linarith

/-- A closed disc of radius `R ≥ 0` in `ℂ` has area `π R²`. -/
lemma volume_closedBall_eq_ofReal_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- For `t > 0`, a set `W ⊆ ℂ` that contains the closed disc of radius `√t / 2` about `0` has
`(volume W)⁻¹` at most `36 / t`. -/
lemma inv_volume_le_of_closedBall_subset {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : closedBall 0 (√t / 2) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  refine ENNReal.inv_le_inv.2 ?_
  calc ENNReal.ofReal (t / 36) ≤ ENNReal.ofReal (π * (√t / 2) ^ 2) := by
        rw [div_pow, sq_sqrt ht.le]
        exact ofReal_le_ofReal (by nlinarith [pi_gt_three])
    _ = volume (closedBall (0 : ℂ) (√t / 2)) :=
        (volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)).symm
    _ ≤ volume W := measure_mono hW

/-- For `t > 0`, a subset of the disc of radius `2 / √t` in `ℂ` has area at most `36 / t`. -/
lemma volume_le_of_subset_closedBall {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : W ⊆ closedBall 0 (2 / √t)) : volume W ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  calc volume W ≤ volume (closedBall (0 : ℂ) (2 / √t)) := measure_mono hW
    _ = ENNReal.ofReal (π * (2 / √t) ^ 2) :=
        volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)
    _ = ENNReal.ofReal (4 * π / t) := by
        rw [div_pow, sq_sqrt ht.le]
        ring_nf
    _ ≤ ENNReal.ofReal (36 / t) := by
        gcongr
        linarith [pi_le_four]
    _ = (ENNReal.ofReal (t / 36))⁻¹ := by
        rw [← ofReal_inv_of_pos (by positivity), inv_div]

/-- The Gram matrix `J₁` swaps `e_a` with `e*_a`, fixes the `x_i` and negates `z`. So it fixes a
vector `w` with equal coordinates at `e_a` and `e*_a` and with coordinate `0` at `z`. -/
lemma J₁_mulVec_eq_self_of_apply_eq {w : 𝔰.BesselIndex → ℂ}
    (h_pair : ∀ a : Fin 𝔰.ϱ, w (inl a) = w (eStar a)) (h_z : w (inr (inl (inr ()))) = 0) :
    𝔰.J₁ *ᵥ w = w := by
  ext k
  obtain a | (i | ⟨⟩) | a := k <;>
    simp [mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply, h_pair, h_z]

/-- At `ℂ` the span `X'` of the free orthonormal basis vectors has rank `s + 1 + 3 n`. -/
lemma RealPlaceSizes.card_freeIndex_complexData (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex = s + 1 + 3 * 𝔰.n := by
  have h_block : hF.complexData.blockRank = 2 := rfl
  have h_index : card {i : 𝔰.κ // i ≠ 𝔰.k₀} = s + 3 * 𝔰.n + 5 := by simp [hF.k_eq]
  rw [card_fin, h_block, h_index]
  lia

/-- For the place datum `hF.complexData` at `ℂ`, the number of indices in `FreeIndex` (the
orthonormal basis vectors left when two blocks are set aside) is at most the box radius `ρ`. -/
lemma RealPlaceSizes.card_freeIndex_complexData_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex ≤ ρ := by
  have k_le_r : 𝔰.k ≤ 𝔰.r := by
    simp only [Shape.r, card_sum]
    lia
  have card_le_r : card hF.complexData.FreeIndex ≤ 8 * 𝔰.r := by
    linarith [hF.card_freeIndex_complexData, hF.k_eq]
  exact le_trans (mod_cast card_le_r) hF.eight_mul_r_le_rho

/-- Assume the numerical hypotheses `hF`. Let `e = orthonormalPart` embed the span `X'` of the free
orthonormal basis vectors (`FreeIndex`) of the place datum `complexData` at `ℂ` into the space. Let
`x` and `y` be in `G₁`, and let `v` be a matrix whose number of rows is at most `𝔰.n`. Then there is
a matrix `C` of rank at most `3 * 𝔰.n` such that every `w` in `X'` with `C w = 0` has `v w = 0`.
Such a `w` also has `J₁ g e w = g e w` for `g = x⁻¹` and `g = (x y)⁻¹`. -/
lemma RealPlaceSizes.exists_rank_le_and_fixed_of_mulVec_eq_zero (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) :
    ∃ C : Matrix (m ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
      C.rank ≤ 3 * 𝔰.n ∧
      ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
        v *ᵥ w = 0 ∧
        ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
          𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
            g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w := by
  -- The `n` rows of `N` cut out the space on which `J₁` is the identity.
  let N : Matrix (Fin 𝔰.ϱ ⊕ Unit) 𝔰.BesselIndex ℂ :=
    (1 - 𝔰.J₁).submatrix (Sum.map id (inl ∘ inr)) id
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have hN (u : 𝔰.BesselIndex → ℂ) (hu : N *ᵥ u = 0) : 𝔰.J₁ *ᵥ u = u := by
    refine J₁_mulVec_eq_self_of_apply_eq (fun a ↦ ?_) ?_
    · simpa [N, mulVec_eq_sum, splitGram, Matrix.one_apply, ← sub_eq_add_neg, sub_eq_zero]
        using congrFun hu (inl a)
    · simpa [N, mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply] using congrFun hu (inr ())
  refine ⟨fromRows v (fromRows (N * x⁻¹.val.val * e) (N * (x * y)⁻¹.val.val * e)), ?_,
    fun w hw ↦ ?_⟩
  · grw [rank_le_card_height]
    simp only [card_sum, card_fin, card_unit]
    lia
  · obtain ⟨hv, hx, hxy⟩ : v *ᵥ w = 0 ∧ N *ᵥ x⁻¹.val.val *ᵥ e *ᵥ w = 0 ∧
        N *ᵥ (x * y)⁻¹.val.val *ᵥ e *ᵥ w = 0 := by
      simpa only [fromRows_mulVec, ← mulVec_mulVec, funext_iff, Sum.forall, elim_inl, elim_inr,
        Pi.zero_apply] using hw
    refine ⟨hv, ?_⟩
    rintro g (rfl | rfl)
    exacts [hN _ hx, hN _ hxy]

/-- Let `e = orthonormalPart` embed the span `X'` of the free orthonormal basis vectors of the place
datum at `ℂ` into the space, let `x` and `y` be in `G₁`, and let `v` be a matrix with at most `n`
rows. For every `d` up to the rank of `X'` less `3 n` there are `d` orthonormal vectors of `X'`, the
columns of `O`, that are killed by `v` and carried by `x⁻¹ e` and by `(x y)⁻¹ e` into the space on
which `J₁` is the identity. -/
theorem RealPlaceSizes.exists_orthonormal_mul_eq_zero_and_fixed (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) {d : ℕ} (hd : d + 3 * 𝔰.n ≤ card hF.complexData.FreeIndex) :
    ∃ O : Matrix hF.complexData.FreeIndex (Fin d) ℂ,
      Oᴴ * O = 1 ∧
      v * O = 0 ∧
      ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
        𝔰.J₁ * (g.val.val * hF.complexData.orthonormalPart * O) =
          g.val.val * hF.complexData.orthonormalPart * O := by
  -- Take `d` columns of a unitary matrix in the kernel of the matrix `C` of the conditions.
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  obtain ⟨C, rank_le, hC⟩ :
      ∃ C : Matrix (m ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
        C.rank ≤ 3 * 𝔰.n ∧ ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
          v *ᵥ w = 0 ∧ ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
            𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w = g.val.val *ᵥ e *ᵥ w :=
    hF.exists_rank_le_and_fixed_of_mulVec_eq_zero x y v hm
  obtain ⟨Q, D, D_card, hCQ⟩ :
      ∃ (Q : unitaryGroup hF.complexData.FreeIndex ℂ) (D : Finset hF.complexData.FreeIndex),
        D.card = d ∧ C * Q.val.submatrix id ((↑) : D → hF.complexData.FreeIndex) = 0 :=
    exists_unitary_mul_submatrix_eq_zero C (by lia)
  let σ : Fin d ≃ D := (D.equivFinOfCardEq D_card).symm
  let O : Matrix hF.complexData.FreeIndex (Fin d) ℂ := Q.val.submatrix id fun j ↦ σ j
  have hCO : C * O = 0 := by
    ext i j
    exact congrFun₂ hCQ i (σ j)
  have h_ker (t : Fin d → ℂ) : C *ᵥ O *ᵥ t = 0 := by rw [mulVec_mulVec, hCO, zero_mulVec]
  refine ⟨O, ?_, ?_, fun g hg ↦ ?_⟩
  · have hQ : Q.valᴴ * Q.val = 1 := Unitary.star_mul_self_of_mem Q.2
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hQ]
    exact submatrix_one _ (Subtype.val_injective.comp σ.injective)
  · refine Matrix.ext_iff_mulVec.2 fun t ↦ ?_
    rw [← mulVec_mulVec, (hC _ (h_ker t)).1, zero_mulVec]
  · refine Matrix.ext_iff_mulVec.2 fun t ↦ ?_
    simpa only [← mulVec_mulVec] using (hC _ (h_ker t)).2 g hg

/-- Let `L ≥ ρ`, and let `S` be the size in which size `j` means modulus at most `L ^ j`. Let
`W = commonVectors x y v` be the set of the `w` with `v w = 0` and `|x⁻¹ w|² + |(x y)⁻¹ w|² < 1`.
Then some measurable `φ` is a common bound for `W` with constant `L²`: `φ u` bounds the inverse area
of `⟨u, W⟩` and the area of the numbers `c` with `⟨c u, W⟩` inside `productDifferences`, a subset of
the unit disc, and the integral of `φ ^ volumeExponent` over the vectors of size `j` is at most
`(L²) ^ (99 n (j + 1))`. -/
lemma RealPlaceSizes.exists_isCommonBound (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L)
    {S : Size (𝔰.middleGram (1 : ℂ))} (hS : ∀ j : ℕ, S.ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j})
    (x y : 𝔰.G₁) (v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ) :
    ∃ φ : (hF.complexData.FreeIndex → ℂ) → ℝ≥0∞, hF.complexData.IsCommonBound S
      (ENNReal.ofReal L ^ 2) (hF.complexData.commonVectors x y v) φ := by
  -- At most `3 n` linear conditions on `w` give `v w = 0` and put `x⁻¹ w` and `(x y)⁻¹ w` into the
  -- space on which `J₁` is the identity; the columns of `O` are orthonormal solutions, and
  -- `φ u = 36 / |Oᴴ u|²`.
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  obtain ⟨C, rank_le, hC⟩ :
      ∃ C : Matrix (Fin 𝔰.ϱ ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
        C.rank ≤ 3 * 𝔰.n ∧ ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
          v *ᵥ w = 0 ∧ ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
            𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w = g.val.val *ᵥ e *ᵥ w :=
    hF.exists_rank_le_and_fixed_of_mulVec_eq_zero x y v (by simp)
  have exponent_eq : hF.complexData.volumeExponent = s := by
    rw [PlaceData.volumeExponent, hF.card_freeIndex_complexData]
    lia
  obtain ⟨D, O, hCO, hO, h_int⟩ :
      ∃ (D : Finset hF.complexData.FreeIndex) (O : Matrix hF.complexData.FreeIndex D ℂ),
        C * O = 0 ∧ Oᴴ * O = 1 ∧ ∀ j : ℕ,
          ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j},
              (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
            (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) :=
    exists_orthonormal_ker_lintegral_le C hF.card_freeIndex_complexData (hF.four_le.trans hρ)
      rank_le (hF.card_freeIndex_complexData_le.trans hρ)
  have h_ker (t : D → ℂ) : C *ᵥ O *ᵥ t = 0 := by rw [mulVec_mulVec, hCO, zero_mulVec]
  have hv : v * O = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun t ↦ ?_
    rw [← mulVec_mulVec, (hC _ (h_ker t)).1, zero_mulVec]
  have h_fix (g : 𝔰.G₁) (hg : g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁)) (t : D → ℂ) :
      𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ O *ᵥ t = g.val.val *ᵥ e *ᵥ O *ᵥ t :=
    (hC _ (h_ker t)).2 g hg
  let q (u : hF.complexData.FreeIndex → ℂ) : ℝ := ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖
  have h_disc (u : hF.complexData.FreeIndex → ℂ) (hu : 0 < q u) : closedBall 0 (√(q u) / 2) ⊆
      (fun w ↦ star u ⬝ᵥ w) '' hF.complexData.commonVectors x y v := by
    rw [← abs_of_nonneg (sqrt_nonneg (q u))]
    exact hF.closedBall_subset_image_commonVectors hO hv h_fix rfl (norm_pos_iff.1 hu)
  refine ⟨fun u ↦ (ENNReal.ofReal (q u / 36))⁻¹,
    { measurable := by fun_prop
      inv_volume_le u := ?_
      volume_le u := ?_
      lintegral_le j := by
        simpa only [vecsOfSize, hS, mem_ofPred_eq, exponent_eq] using h_int j }⟩
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    · exact inv_volume_le_of_closedBall_subset h_pos (h_disc u h_pos)
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    refine volume_le_of_subset_closedBall h_pos fun c hc ↦ ?_
    -- Test `c` on a common vector `w` whose product with `u` is `√(q u) / 2`.
    obtain ⟨w, hw, hw_eq⟩ :
        ∃ w ∈ hF.complexData.commonVectors x y v, star u ⬝ᵥ w = √(q u) / 2 :=
      h_disc u h_pos (by simp [abs_of_nonneg])
    have h_test : ‖c‖ * (√(q u) / 2) ≤ 1 := by
      simpa [hw_eq, abs_of_nonneg] using hF.norm_le_of_mem_productDifferences (hc w hw)
    rw [mem_closedBall_zero_iff, le_div_iff₀ (sqrt_pos.2 h_pos)]
    linarith

/-- A vector of `𝔰.BesselIndex → ℂ` with entries of modulus at most `R` has squared Euclidean length
at most `r R²`, where `r` is the rank. -/
lemma norm_toLp_sq_le {R : ℝ} {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ R) :
    ‖toLp 2 ω‖ ^ 2 ≤ 𝔰.r * R ^ 2 := by
  calc ‖toLp 2 ω‖ ^ 2 = ∑ k : 𝔰.BesselIndex, ‖ω k‖ ^ 2 := norm_sq_eq _
    _ ≤ ∑ _k : 𝔰.BesselIndex, R ^ 2 := by
        gcongr with k
        exact hω k
    _ = 𝔰.r * R ^ 2 := by simp

/-- Assume the numerical hypotheses `hF` and `ρ ≤ L`. Take two vectors `ω₁`, `ω₂` indexed by
`𝔰.BesselIndex` whose entries have modulus at most `L ^ i`. Dividing both by `L ^ (i + 2)` gives a
pair in `closePairs` of the place datum `complexData` at ℂ. -/
lemma RealPlaceSizes.smul_mem_closePairs (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) {i : ℕ}
    {ω₁ ω₂ : 𝔰.BesselIndex → ℂ}
    (h₁ : ∀ k : 𝔰.BesselIndex, ‖ω₁ k‖ ≤ L ^ i) (h₂ : ∀ k : 𝔰.BesselIndex, ‖ω₂ k‖ ≤ L ^ i) :
    (((L : ℂ) ^ (i + 2))⁻¹ • ω₁, ((L : ℂ) ^ (i + 2))⁻¹ • ω₂) ∈ hF.complexData.closePairs := by
  have h4 : 4 ≤ L := hF.four_le.trans hρ
  have hr : 8 * 𝔰.r ≤ L := hF.eight_mul_r_le_rho.trans hρ
  have entry_le {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ L ^ i)
      (k : 𝔰.BesselIndex) : ‖(((L : ℂ) ^ (i + 2))⁻¹ • ω) k‖ ≤ (L ^ 2)⁻¹ := by
    rw [Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg (by linarith)]
    grw [hω k]
    field_simp
    rw [pow_add]
  change ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₁)‖ ^ 2 + ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₂)‖ ^ 2 < 1
  calc _ ≤ 𝔰.r * (L ^ 2)⁻¹ ^ 2 + 𝔰.r * (L ^ 2)⁻¹ ^ 2 :=
        add_le_add (norm_toLp_sq_le (entry_le h₁)) (norm_toLp_sq_le (entry_le h₂))
    _ = 2 * 𝔰.r / L ^ 4 := by ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [le_self_pow₀ (a := L) (by linarith) four_ne_zero]

/-- The gauge of scale `L ≥ ρ` for the place datum at `ℂ`: a number has size `j` if its modulus is
at most `L ^ j`, and the constant whose powers bound moduli and volumes is the field `loss`, equal
to `L²`. -/
def RealPlaceSizes.gauge (hρ : ρ ≤ L := by rfl) : Gauge hF.complexData := by
  obtain ⟨hk, hr, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.four_le.trans hρ
  refine
    { ofSize j := {x | ‖x‖ ≤ L ^ j}
      loss := .ofReal L ^ 2
      mul_mem_ofSize hx hy := (norm_mul_le_of_le hx hy).trans_eq (pow_add ..).symm
      sum_mem_ofSize := fun h_card hf ↦ ?sum
      neg_mem_iff_and_star_mem_iff := by simp
      zero_one_mem_ofSize i :=
        ⟨by simpa using by positivity, by simpa using one_le_pow₀ (by linarith)⟩
      splitGram_and_inv_mem := by
              simp [inv_eq_left_inv IsHermitianInvolution.mul_self, h4.trans',
                (entry_norm_bound_of_unitary IsHermitianInvolution.mem_unitary ..).trans]
      isCompact_ofSize _ := by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _
      two_le_loss := ?le
      loss_ne_top := by simp
      pairs_le := by simp
      one_le_kernelBound := by simpa [abs_of_pos pi_pos] using by linarith [two_le_pi]
      levelUnit_mem_ofSize := by simpa using by linarith
      hasMatrixSize_basisMatrix := ?basis
      traceOne_div_mem_ofSize := ?trace
      hasMatrixSize_boxSet := by
              simp +contextual [HasMatrixSize, (norm_apply_le_l2_opNorm ..).trans, hρ.trans']
      mem_vecsOfSize_of_mem_closePairs := fun ω₁ ω₂ h_close ↦ ?close
      exists_unit_smul_mem_closePairs i _ :=
        ⟨(Units.mk0 ((L : ℂ) ^ (i + 2)) (by simpa using by linarith))⁻¹,
          by simp [abs_of_nonneg, h4.trans'],
          fun _ h₁ _ h₂ ↦ hF.smul_mem_closePairs hρ h₁ h₂⟩
      modulus_le := ?md
      volume_ofSize_le := ?vol
      two_mul_blockRank_le := by simp [hk, PlaceData.blockRank]
      exists_blockKernel := ?block
      exists_commonBound x _ y _ := hF.exists_isCommonBound hρ (fun _ ↦ rfl) x y }
  case block =>
    -- the spheres of ℂ² have mass at most `4 π² L ^ (2 j)` in size `j`
    obtain ⟨l, h_finite, h_dis, h_mass⟩ :=
      exists_isDisintegration_le_sphereDensity (κ := Fin 2) (by simp)
    refine ⟨l, h_finite, h_dis, fun β j ↦ (h_mass β (L ^ j)).trans ?_⟩
    have h_one : 1 ≤ L ^ j := one_le_pow₀ (by linarith)
    have h_sphere : sphereDensity 2 (2 * (L ^ j) ^ 2) ≤ (L ^ 2) ^ (2 * (j + 1)) :=
      calc sphereDensity 2 (2 * (L ^ j) ^ 2) = 4 * π ^ 2 * (L ^ j) ^ 2 := by
            simp only [sphereDensity]
            norm_num
            ring
        _ ≤ L ^ 2 * L ^ 2 * (L ^ j) ^ 4 := by
            gcongr
            exacts [by nlinarith, pi_le_four.trans h4, by norm_num]
        _ = (L ^ 2) ^ (2 * (j + 1)) := by ring
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h_sphere)
  case sum =>
    rify at h_card
    simp_all [pow_succ']
    grw [norm_sum_le, hf]
    simp
    bound
  case le =>
    simp (disch := positivity)
    bound [sq_nonneg (L - 1)]
  case basis =>
    simp [HasMatrixSize, apply_ite, complexBasis, Pi.single_apply, Matrix.one_apply]
    grind [norm_add_le, norm_one, norm_I]
  case trace =>
    simp
    linarith
  case close =>
    have h_entry (k : 𝔰.BesselIndex) : ‖ω₁ k‖ ≤ 1 ∧ ‖ω₂ k‖ ≤ 1 :=
      norm_apply_le_one_of_sq_add_sq_lt_one h_close k
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa using (h_entry k).1.trans (by linarith)
    · simpa using (norm_sub_le_of_le (h_entry k).1 (h_entry k).2).trans (by linarith)
  case md =>
    simp (disch := positivity) [← ofReal_norm, pow_right_comm]
    bound
  case vol =>
    simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
    grw [pi_le_four, h4]
    ring_nf
    bound

/-- A number has size `j` in the gauge of scale `L` if and only if its modulus is at most
`L ^ j`. -/
lemma RealPlaceSizes.mem_gauge_ofSize_iff (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) {j : ℕ}
    {x : ℂ} : x ∈ (hF.gauge hρ).ofSize j ↔ ‖x‖ ≤ L ^ j :=
  Iff.rfl

/-- At the place `ℂ`, let each of the points `y` and `γ⁻¹ y` be near at `l`: some element of the
partly unitriangular group `partialUnitriangularGroup l` moves it into the box of operator norm at
most `ρ`. Then the leading minors of order `j ≤ l` of `realFrameGram γ`, the matrix of the products
`h(f_a, γ f_b)` of the `n` frame vectors `f = (e_0, …, e_(ϱ-1), z)`, have modulus at most
`ρ ^ (9 n)`. -/
theorem RealPlaceSizes.norm_leadingMinor_le_of_isNear (hF : RealPlaceSizes 𝔰 ρ s b) {l : ℕ}
    {γ y : 𝔰.G₁} (hy : hF.complexData.IsNear l y) (hγy : hF.complexData.IsNear l (γ⁻¹ * y))
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    ‖leadingMinor (realFrameGram γ) j‖ ≤ ρ ^ (9 * 𝔰.n) :=
  (hF.mem_gauge_ofSize_iff le_rfl).1
    ((hF.gauge le_rfl).leadingMinor_mem_ofSize_of_isNear hy hγy hj)

/-! ### Lengths and the depth at the complex place -/

/-- The length of the vector y at the point g: the Euclidean length of g⁻¹ y. -/
def lengthAt (g : 𝔰.G₁) (y : 𝔰.BesselIndex → ℂ) : ℝ := ‖toLp 2 (g⁻¹.val.val *ᵥ y)‖

/-- The length at the point g of the class of y modulo the e_b, b < l: the infimum of the lengths
at g of its lifts. -/
def inducedLength (g : 𝔰.G₁) (l : ℕ) (y : 𝔰.BesselIndex → ℂ) : ℝ :=
  ⨅ y' : {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'}, lengthAt g y'

/-- The depth of e_a at the points g and g': the infimum of |ζ|_g² + |ζ|_g'², for the lengths
`inducedLength` modulo the e_b, b < a, over the ζ orthogonal to these e_b with ⟨e_a, ζ⟩ = 1. The
product ⟨e_a, ζ⟩ is the coordinate of ζ at e*_a. -/
def realDepth (a : Fin 𝔰.ϱ) (g g' : 𝔰.G₁) : ℝ :=
  ⨅ ζ : {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1},
    inducedLength g a ζ ^ 2 + inducedLength g' a ζ ^ 2

section Depth

variable {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {l : ℕ} {y : 𝔰.BesselIndex → ℂ} {t : ℝ}

lemma lengthAt_nonneg : 0 ≤ lengthAt g y := norm_nonneg _

lemma lengthAt_smul (c : ℂ) : lengthAt g (c • y) = ‖c‖ * lengthAt g y := by
  simp [lengthAt, norm_smul, mulVec_smul]

lemma inducedLength_nonneg : 0 ≤ inducedLength g l y := Real.iInf_nonneg fun _ ↦ lengthAt_nonneg

lemma realDepth_nonneg : 0 ≤ realDepth a g g' := Real.iInf_nonneg fun _ ↦ by positivity

/-- The squared induced length of y at g is below t exactly if some lift y' of its class modulo the
e_b, b < l, has squared length below t at g. -/
lemma inducedLength_sq_lt_iff :
    inducedLength g l y ^ 2 < t ↔
      ∃ y' : 𝔰.BesselIndex → ℂ, CongrBelow l y y' ∧ lengthAt g y' ^ 2 < t := by
  have : Nonempty {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'} := ⟨y, .refl l y⟩
  rw [← lt_sqrt inducedLength_nonneg, inducedLength,
    ciInf_lt_iff ⟨0, forall_mem_range.2 fun _ ↦ lengthAt_nonneg⟩]
  simp [lt_sqrt lengthAt_nonneg]

/-- The depth of the basis vector e_a at the points g and g' is below t exactly if there are a
vector ζ orthogonal to the e_b, b < a, with ⟨e_a, ζ⟩ = 1 and a vector ζ' congruent to ζ modulo these
e_b such that |g⁻¹ ζ|² + |g'⁻¹ ζ'|² < t in the Euclidean length. -/
lemma realDepth_lt_iff {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {t : ℝ} :
    realDepth a g g' < t ↔
      ∃ ζ ζ' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ CongrBelow a ζ ζ' ∧
        lengthAt g ζ ^ 2 + lengthAt g' ζ' ^ 2 < t := by
  have : Nonempty {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1} :=
    ⟨Pi.single (eStar a) 1, fun b hb ↦ by simp [Fin.ne_of_lt hb], by simp⟩
  have h_bdd : BddBelow (range
      fun ζ : {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1} ↦
        inducedLength g a ζ ^ 2 + inducedLength g' a ζ ^ 2) :=
    ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩
  rw [realDepth, ciInf_lt_iff h_bdd]
  constructor
  · -- Choose a lift `ζ₁` at `g`, then a lift `ζ₂` at `g'`.
    rintro ⟨⟨ζ, h_orth, h_one⟩, h_lt⟩
    obtain ⟨ζ₁, h₁, h_lt₁⟩ : ∃ ζ₁ : 𝔰.BesselIndex → ℂ, CongrBelow a ζ ζ₁ ∧
        lengthAt g ζ₁ ^ 2 < t - inducedLength g' a ζ ^ 2 :=
      inducedLength_sq_lt_iff.1 (lt_sub_iff_add_lt.2 h_lt)
    obtain ⟨ζ₂, h₂, h_lt₂⟩ : ∃ ζ₂ : 𝔰.BesselIndex → ℂ, CongrBelow a ζ ζ₂ ∧
        lengthAt g' ζ₂ ^ 2 < t - lengthAt g ζ₁ ^ 2 :=
      inducedLength_sq_lt_iff.1 (lt_sub_comm.1 h_lt₁)
    have h_orth₁ : IsOrthogonalBelow a ζ₁ := h_orth.of_congrBelow h₁ a.isLt.le
    have h_one₁ : ζ₁ (eStar a) = 1 := (h₁.apply_eStar a.isLt.le a).trans h_one
    exact ⟨ζ₁, ζ₂, h_orth₁, h_one₁, h₁.symm.trans h₂, lt_sub_iff_add_lt'.1 h_lt₂⟩
  · rintro ⟨ζ, ζ', h_orth, h_one, h_congr, h_lt⟩
    have h_lt₂ : inducedLength g' a ζ ^ 2 < t - lengthAt g ζ ^ 2 :=
      inducedLength_sq_lt_iff.2 ⟨ζ', h_congr, lt_sub_iff_add_lt'.2 h_lt⟩
    have h_lt₁ : inducedLength g a ζ ^ 2 < t - inducedLength g' a ζ ^ 2 :=
      inducedLength_sq_lt_iff.2 ⟨ζ, .refl a ζ, lt_sub_comm.1 h_lt₂⟩
    exact ⟨⟨ζ, h_orth, h_one⟩, lt_sub_iff_add_lt.1 h_lt₁⟩

/-- At ℂ a number c lies in `stableProducts a x y` exactly if c = ⟨e_a, ω⟩ for a vector ω orthogonal
to the e_b, b < a, whose class modulo these e_b has a lift ω' with |ω|_x² + |ω'|_{x y}² < 1. -/
lemma RealPlaceSizes.mem_stableProducts_iff (hF : RealPlaceSizes 𝔰 ρ s b) {a : Fin 𝔰.ϱ} {x y : 𝔰.G₁}
    {c : ℂ} :
    c ∈ hF.complexData.stableProducts a x y ↔
      ∃ ω ω' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ω ∧ ω (eStar a) = c ∧ CongrBelow a ω ω' ∧
        lengthAt x ω ^ 2 + lengthAt (x * y) ω' ^ 2 < 1 := by
  simp only [PlaceData.stableProducts, PlaceData.IsStable, complexData_closePairs, lengthAt,
    mem_image,
    mem_ofPred_eq]
  tauto

/-- Assume the numerical hypotheses `hF`. For the place datum `complexData` at ℂ, the set
`stableProducts a x y` of products with e_a (see `mem_stableProducts_iff`) is the disc of the c ∈ ℂ
with ‖c‖² d < 1. Here d = `realDepth a x (x * y)` is the depth of e_a at the points x and x y. -/
lemma RealPlaceSizes.stableProducts_eq (hF : RealPlaceSizes 𝔰 ρ s b) (a : Fin 𝔰.ϱ) (x y : 𝔰.G₁) :
    hF.complexData.stableProducts a x y = {c : ℂ | ‖c‖ ^ 2 * realDepth a x (x * y) < 1} := by
  -- For c ≠ 0 write ω = c ζ with ⟨e_a, ζ⟩ = 1; the bound 1 on the squared lengths becomes 1 / |c|².
  ext c
  rw [hF.mem_stableProducts_iff, mem_ofPred_eq]
  obtain rfl | hc := eq_or_ne c 0
  · exact iff_of_true ⟨0, 0, fun _ _ ↦ rfl, rfl, .refl a 0, by simp [lengthAt]⟩ (by simp)
  have hc_pos : 0 < ‖c‖ ^ 2 := by positivity
  rw [← lt_div_iff₀' hc_pos, realDepth_lt_iff]
  constructor
  · rintro ⟨ω, ω', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c⁻¹ • ω, c⁻¹ • ω', h_orth.smul _, by simp [h_val, hc], h_congr.smul _, ?_⟩
    rw [lengthAt_smul, lengthAt_smul, lt_div_iff₀' hc_pos, norm_inv]
    field_simp
    exact h_lt
  · rintro ⟨ζ, ζ', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c • ζ, c • ζ', h_orth.smul _, by simp [h_val], h_congr.smul _, ?_⟩
    rwa [lengthAt_smul, lengthAt_smul, mul_pow, mul_pow, ← mul_add, ← lt_div_iff₀' hc_pos]

/-- At ℂ the depth `PlaceData.depth a x y`, the inverse area of the set `stableProducts a x y`, is
the depth `realDepth` of e_a at the points x and x y, divided by π. -/
lemma RealPlaceSizes.depth_eq (hF : RealPlaceSizes 𝔰 ρ s b) (a : Fin 𝔰.ϱ) (x y : 𝔰.G₁) :
    hF.complexData.depth a x y = ENNReal.ofReal (realDepth a x (x * y) / π) := by
  rw [PlaceData.depth, hF.stableProducts_eq]
  set d : ℝ := realDepth a x (x * y)
  obtain h_zero | h_pos : 0 = d ∨ 0 < d :=
    (realDepth_nonneg (a := a) (g := x) (g' := x * y)).eq_or_lt
  · simp [← h_zero]
  have h_ball : {c : ℂ | ‖c‖ ^ 2 * d < 1} = ball 0 √(1 / d) := by
    ext c
    rw [mem_ball_zero_iff, lt_sqrt (norm_nonneg c), lt_div_iff₀ h_pos, mem_ofPred_eq]
  have h_area : volume (ball (0 : ℂ) √(1 / d)) = ENNReal.ofReal (π / d) := by
    rw [← addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq_ofReal_pi_mul_sq (sqrt_nonneg _),
      sq_sqrt (by positivity), mul_one_div]
  rw [h_ball, h_area, ← ofReal_inv_of_pos (by positivity), inv_div]

/-- If y has length at most L^i at g, then y has size i at g in the gauge of scale L: the entries of
g⁻¹ y have modulus at most L^i. -/
lemma RealPlaceSizes.lengthLeAt_of_lengthAt_le (hF : RealPlaceSizes 𝔰 ρ s b) {g : 𝔰.G₁} {i : ℕ}
    {y : 𝔰.BesselIndex → ℂ} (hρ : ρ ≤ L) (h : lengthAt g y ≤ L ^ i) :
    (hF.gauge hρ).LengthLeAt g i y := by
  intro k
  rw [hF.mem_gauge_ofSize_iff hρ]
  exact (PiLp.norm_apply_le (toLp 2 (g⁻¹.val.val *ᵥ y)) k).trans h

/-- Let y have size i at g in the gauge of scale L: the entries of g⁻¹ y have modulus at most L^i.
Then y has length at most √r L^i at g, where r is the rank. -/
lemma RealPlaceSizes.lengthAt_le_of_lengthLeAt (hF : RealPlaceSizes 𝔰 ρ s b) {g : 𝔰.G₁} {i : ℕ}
    {y : 𝔰.BesselIndex → ℂ} (hρ : ρ ≤ L) (h : (hF.gauge hρ).LengthLeAt g i y) :
    lengthAt g y ≤ √𝔰.r * L ^ i := by
  have hL : 0 ≤ L ^ i := pow_nonneg (by linarith [hF.four_le]) i
  have h_entry (k : 𝔰.BesselIndex) : ‖(g⁻¹.val.val *ᵥ y) k‖ ≤ L ^ i :=
    (hF.mem_gauge_ofSize_iff hρ).1 (h k)
  calc lengthAt g y = ‖toLp 2 (g⁻¹.val.val *ᵥ y)‖ := rfl
    _ ≤ √(𝔰.r * (L ^ i) ^ 2) := le_sqrt_of_sq_le (norm_toLp_sq_le h_entry)
    _ = √𝔰.r * L ^ i := by rw [sqrt_mul (by positivity), sqrt_sq hL]

end Depth

end New.Floors

end RealPlaceGauge

end

end GrhPort1

-- New.Spanning.Frames.RealShells
section GrhPort2

/-!
# Cut Bessel functions at ℂ: integration of the local estimates over shells

This file integrates pointwise local estimates for Bessel functions at the place ℂ over the group.
Every position lies in a dyadic shell, and the positions outside the position ball at a scale are
the remote positions. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place. The results are the absolute convergence of the forms, an
integrated bound, and a bound for the form of each floor.

Throughout k = card κ and n = ϱ + 1 (`New.Shape.n`), as in the exponents.
`New.Floors.RealPlaceSizes.complexData` is the place datum at ℂ: box ‖x‖ ≤ ρ, Haar measure
`New.Floors.PlaceData.groupMeasure`. `New.Floors.RealPlaceSizes.gauge` measures sizes by powers of
L. A list p is a head of length j (`New.Floors.Size.IsHead`) if the inverses of p₀ ⋯ p_{l-1}, l ≤ j,
have modulus at most L. `New.Floors.PlaceData.floorForm` is the form of floor j.
`New.Floors.PlaceData.formIntegrandL1Norm` and `New.Floors.PlaceData.formMajorant` bound its
integrand at a position x. `New.Floors.Gauge.weightedSquareProduct` is the weighted product of norms
that their squares are compared to.

## Main definitions and results

* `New.Floors.IsCutBessel`: the cut, at size ρ, of a normalised Bessel function (`New.IsCutPair`) of
  irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.lintegral_formMajorant_ne_top`: the forms converge absolutely.
* `New.Floors.IsCutBessel.norm_floorForm_le`: a local bound with gain (π / |y|) ^ (2 (k - 5)) gives
  a bound for the form.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.IsCutPair`: Two Bessel functions, full and cut (`New.FullOrCut.select`), with base b and
  degree f. The cut one vanishes where `New.besselLength` exceeds b ^ (6 n + 2), n = ϱ + 1. Their L²
  distance is at most b ^ (-r³ f) √(card I), and f also sets their decay.
* `New.Floors.RealPlaceSizes`: The box radius is ρ = b ^ (6 n + 2) ≥ 8 r with b ≥ 2, the exponent
  s > 10⁹ n³ is fixed by k = s + 3 n + 6, and k ≥ n⁷, ϱ ≥ 10⁸.
* `New.headWeight`: The product of max(1, |δ|⁻¹) ^ K over the products δ = p₀ ⋯ p_l, l < j, if these
  have modulus at most R, and 0 otherwise. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.Floors.PlaceData.IsNear`: g is near at j if the coset `partialUnitriangularGroup j` · g meets
  the box. The frame is (e₀, …, e_{ϱ-1}, z), where e_a, e*_a are the hyperbolic pairs of basis
  vectors, and `New.Shape.top` is the position of z. `New.realFrameGram` x is the matrix of the
  products h(f_a, x f_b) of the frame vectors f_a; its entries are the frame entries of x.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.Floors.PlaceData.headDensity`: A product of powers of |p_a q_a|,
  a < j. A normalised integral is an integral over G₁ times this density and
  `New.Floors.IsCutBessel.formConst`.
-/

noncomputable section

namespace New.Floors

section ComplexShells

open MeasureTheory Size Fintype Real PlaceData Shape ENNReal Finset Gauge RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L t b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

/-! ### Cut Bessel functions and their gauges -/

/-- `F` is the cut of the normalised Bessel function `F₀` of irreducible type `rep`: the two form a
cut pair (`New.IsCutPair`) with base `b` and decay rate `f`, and the box radius `ρ`, the exponent
`s` and `b` satisfy the numerical hypotheses `New.Floors.RealPlaceSizes`. -/
structure IsCutBessel (F : C(𝔰.G₁, EuclideanSpace ℂ I))
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ) (ρ : ℝ) (s : ℕ) (b : ℝ)
    (F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)) (f : ℕ) : Prop extends
    IsCutPair b f rep (FullOrCut.select F₀ F), RealPlaceSizes 𝔰 ρ s b where
  /-- Every matrix that commutes with all `rep h` is scalar. -/
  irreducible (M : Matrix I I ℂ) :
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
      M ∈ Set.range (Matrix.scalar I)

/-- The position ball at scale `T`: the entries of `x - 1` have modulus at most `T ^ (99 n)`. -/
def positionBall (𝔰 : Shape) (T : ℝ) : Set 𝔰.G₁ :=
  {x | ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ T ^ (99 * 𝔰.n)}

lemma measurableSet_positionBall (T : ℝ) : MeasurableSet (positionBall 𝔰 T) := by
  simp only [positionBall, Set.ofPred_forall]
  exact .iInter fun a ↦ .iInter fun c ↦ measurableSet_le (by fun_prop) measurable_const

/-- The shell of height `2 ^ i`: the positions `x` for which `2 ^ i` is the least of `1, 2, 4, …`
that bounds the moduli of the entries of `x - 1`. -/
def dyadicShell (𝔰 : Shape) (i : ℕ) : Set 𝔰.G₁ :=
  {x | IsLeast {l : ℕ | ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ 2 ^ l} i}

/-- Every position lies in a dyadic shell. -/
lemma exists_mem_dyadicShell (x : 𝔰.G₁) : ∃ i : ℕ, x ∈ dyadicShell 𝔰 i := by
  let X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := x - 1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ a c : 𝔰.BesselIndex, ‖X a c‖ ≤ B :=
    ⟨_, fun a c ↦ norm_apply_le_l2_opNorm ..⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, B < 2 ^ l := pow_unbounded_of_one_lt B _root_.one_lt_two
  have h_bound : ∃ l : ℕ, ∀ a c : 𝔰.BesselIndex, ‖X a c‖ ≤ 2 ^ l :=
    ⟨l, fun a c ↦ (hB a c).trans hl.le⟩
  exact ⟨Nat.find h_bound, Nat.isLeast_find h_bound⟩

/-- A position `x` in the dyadic shell `dyadicShell 𝔰 i` of height `2 ^ i` is not in
`positionBall 𝔰 T` for a scale `T ≥ 1` with `2 * T ^ (99 * 𝔰.n) ≤ 2 ^ i`. -/
lemma notMem_positionBall_of_mem_dyadicShell {i : ℕ} {x : 𝔰.G₁} (hx : x ∈ dyadicShell 𝔰 i)
    {T : ℝ} (one_le_T : 1 ≤ T) (h_half : 2 * T ^ (99 * 𝔰.n) ≤ 2 ^ i) :
    x ∉ positionBall 𝔰 T := by
  intro h_close
  obtain ⟨-, h_least⟩ := hx
  cases i with
  | zero => linarith [one_le_pow₀ one_le_T (n := 99 * 𝔰.n)]
  | succ i =>
    -- `2 ^ i` would bound the entries of `x - 1`, against the minimality of `i + 1`.
    have pow_le : T ^ (99 * 𝔰.n) ≤ 2 ^ i := by linarith [pow_succ' (2 : ℝ) i]
    exact i.not_succ_le_self (h_least fun a c ↦ (h_close a c).trans pow_le)

namespace IsCutBessel

/-- The normalising constant vol U(k) / vol U(r) / (λ · card I)² of the forms, where k = card κ, r
is the rank of the group and λ = `New.Floors.RealPlaceSizes.haarRatio` is the ratio of the two Haar
measures. -/
def formConst (hF : IsCutBessel F rep ρ s b F₀ f) : ℝ :=
  volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2

section

/-- A cut Bessel function `F` is cut for the place datum at ℂ: it is a Bessel function of frequency
`1` and vanishes off the translates of the box `‖x‖ ≤ ρ` by the Bessel unipotent group. -/
lemma isCut_complexData (hF : IsCutBessel F rep ρ s b F₀ f) : hF.complexData.IsCut F := by
  have h_bes : IsBesselFunction rep F := hF.isBesselFunction .cut
  refine ⟨⟨h_bes.toIsBoundedMeasurable, by simpa using h_bes.map_unipotent_mul⟩,
    fun {x} hx ↦ ?_⟩
  have h_size : besselLength x ≤ ρ := hF.rho_eq.ge.trans' (hF.inCut_of_ne_zero x hx)
  exact RealPlace.exists_norm_le_of_besselLength_le h_size

/-- For the gauge of size `L`, a number has size `i` if its modulus is at most `L ^ i`. -/
lemma mem_ofSize_gauge (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) {i : ℕ} {z : ℂ} :
    z ∈ (hF.gauge hL).ofSize i ↔ ‖z‖ ≤ L ^ i :=
  Iff.rfl

/-- For the gauge of size `L`, the list `p` is a head of length `j` if the products of its first
`l ≤ j` entries have inverse modulus at most `L`. -/
lemma isHead_gauge_iff (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) :
    (hF.gauge hL).IsHead j p ↔ ∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L := by
  simp only [IsHead, hF.mem_ofSize_gauge, Units.val_inv_eq_inv_val, norm_inv, pow_one]

/-- If the orbital integral J(γ) = ∫ F(y) ⊗ F(γ⁻¹y)^* dy of a cut Bessel function `F` of box size
`ρ` is not zero, then all leading minors of the matrix `realFrameGram γ` of the products
`h(f_a, γ f_b)` have modulus at most `ρ ^ (9 * 𝔰.n)`, where f is the frame (e₀, …, e_{ϱ-1}, z).
-/
theorem norm_leadingMinor_le_of_besselOrbitalIntegral_ne_zero (hF : IsCutBessel F rep ρ s b F₀ f)
    {γ : 𝔰.G₁} (hγ : besselOrbitalIntegral volume F γ ≠ 0) (j : Fin (𝔰.n + 1)) :
    ‖leadingMinor (realFrameGram γ) j‖ ≤ ρ ^ (9 * 𝔰.n) :=
  hF.mem_ofSize_gauge le_rfl |>.1 <|
    (hF.gauge le_rfl).leadingMinor_mem_ofSize_of_besselOrbitalIntegral_ne_zero
      hF.isCut_complexData hγ j

/-- The exponent `s` is at least `10 ^ 10 * 𝔰.n ^ 4`, since the hypotheses carried by `hF` give
`s + 3 𝔰.n + 6 ≥ 𝔰.n ^ 7` and `𝔰.n > 10 ^ 8`. -/
lemma mul_pow_four_le_s (hF : IsCutBessel F rep ρ s b F₀ f) : 10 ^ 10 * 𝔰.n ^ 4 ≤ s := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 𝔰.ϱ = 10 ^ 8 + N := exists_add_of_le hF.ten_pow_le_varrho
  simp only [hF.k_eq, Shape.n, hN] at hK ⊢
  lia

/-- The exponent in the weight of the place datum at ℂ is `s`, since `k = s + 3 n + 6`. -/
lemma volumeExponent_eq (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.volumeExponent = s := by
  simp [PlaceData.volumeExponent, PlaceData.blockRank, hF.k_eq]

end

/-- If `1 ≤ L` and `L ^ K ≤ B`, then `max L x ^ K ≤ B * max 1 x ^ K`: replacing `L` by `max L x`
costs at most the factor `max 1 x ^ K`. -/
lemma max_pow_le_mul_max_one_pow {K : ℕ} {L B x : ℝ} (hB : L ^ K ≤ B) (hL : 1 ≤ L) :
    max L x ^ K ≤ B * max 1 x ^ K := by
  have h_max : max L x ≤ L * max 1 x :=
    max_le (le_mul_of_one_le_right (by positivity) (le_max_left 1 x))
      ((le_max_right 1 x).trans (le_mul_of_one_le_left (by positivity) hL))
  grw [h_max, mul_pow, hB]

/-- If the product δ of the first `j + 1` entries of `p` has modulus at most `R`, the weight
`New.headWeight` gains the factor `max 1 ‖δ‖⁻¹ ^ K` from length `j` to length `j + 1`. -/
lemma headWeight_succ_of_le {R : ℝ} (K : ℕ) (h_le : ‖(∏ a ∈ range (j + 1), p a).val‖ ≤ R) :
    headWeight R K (j + 1) p =
      headWeight R K j p * max 1 ‖(∏ a ∈ range (j + 1), p a).val‖⁻¹ ^ K := by
  rw [Units.coe_prod] at h_le ⊢
  rw [headWeight, prod_range_succ, ite_eq_left h_le, headWeight]

/-- For a cut Bessel function `F` of box radius ρ and lists p, q there is L ≥ ρ such that (a) p and
q are heads of length j for the gauge of size L: the products of their first l terms, l ≤ j, have
inverse modulus at most L; (b) L ^ K ≤ ρ ^ K times the weights `New.headWeight` R K j of p and q,
for every R that bounds the moduli of these products. -/
lemma exists_gauge_isHead (hF : IsCutBessel F rep ρ s b F₀ f) (j : ℕ) (p q : ℕ → ℂˣ) (K : ℕ) :
    ∃ L : ℝ, ∃ hL : ρ ≤ L,
      (hF.gauge hL).IsHead j p ∧
      (hF.gauge hL).IsHead j q ∧
      ∀ R : ℝ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
        L ^ K ≤ ρ ^ K * (headWeight R K j p * headWeight R K j q) := by
  -- Induction on `j`: `L` is the largest of `ρ` and the inverse norms of the partial products.
  -- Each step enlarges `L` once for `p` and once for `q` (`max_pow_le_mul_max_one_pow`).
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  simp only [hF.isHead_gauge_iff, exists_prop]
  induction j with
  | zero => exact ⟨ρ, le_rfl, by simpa, by simpa, fun R _ ↦ by simp [headWeight]⟩
  | succ j ih =>
    obtain ⟨L, hL, head_p, head_q, h_weight⟩ := ih
    let x : ℂˣ := ∏ a ∈ range (j + 1), p a
    let y : ℂˣ := ∏ a ∈ range (j + 1), q a
    let L' : ℝ := max (max L ‖x.val‖⁻¹) ‖y.val‖⁻¹
    have L_le : L ≤ L' := le_max_of_le_left (le_max_left ..)
    have head_p' : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L' := by grind
    have head_q' : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, q a).val‖⁻¹ ≤ L' := by grind
    refine ⟨L', hL.trans L_le, head_p', head_q', fun R h_le ↦ ?_⟩
    have ⟨hx, hy⟩ : ‖x.val‖ ≤ R ∧ ‖y.val‖ ≤ R := h_le (j + 1) le_rfl
    have one_le_L : 1 ≤ L := one_le_ρ.trans hL
    let B : ℝ := ρ ^ K * (headWeight R K j p * headWeight R K j q)
    have step_x : max L ‖x.val‖⁻¹ ^ K ≤ B * max 1 ‖x.val‖⁻¹ ^ K :=
      max_pow_le_mul_max_one_pow (h_weight R fun l hl ↦ h_le l (by lia)) one_le_L
    calc L' ^ K ≤ B * max 1 ‖x.val‖⁻¹ ^ K * max 1 ‖y.val‖⁻¹ ^ K :=
          max_pow_le_mul_max_one_pow step_x (le_max_of_le_left one_le_L)
      _ = ρ ^ K * (headWeight R K (j + 1) p * headWeight R K (j + 1) q) := by
        rw [headWeight_succ_of_le K hx, headWeight_succ_of_le K hy]
        ring

/-- For a cut Bessel function `F`, the integral `pairingNormSq` of `|⟪F x, F y⟫| ^ 2` over two
points of the quotient by the Bessel unipotent group is at most λ² · card I, where λ = `haarRatio`
is the ratio of the two Haar measures. -/
lemma pairingNormSq_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.pairingNormSq F ≤ hF.haarRatio ^ 2 * card I := by
  -- The integral over `y` is at most `haarRatio * ‖F x‖ ^ 2`, as `∫ F ⊗ F^* ≤ 1` on the quotient.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have h_meas : Measurable fun g : 𝔰.G₁ ↦ ‖F g‖ₑ ^ 2 := h_cut.stronglyMeasurable.enorm.pow_const 2
  have h_inv : besselU.FixesLeft fun g : 𝔰.G₁ ↦ ‖F g‖ₑ ^ 2 := fun u hu g ↦ by
    simp [h_cut.map_unipotent_mul u hu, enorm_smul, ← ofReal_norm (wave _)]
  set μ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0
  -- `h_unfold` turns integrals of invariant functions against `quotientMeasureFrom 0` into
  -- `haarRatio` times integrals over the quotient.
  obtain ⟨-, -, h_unfold, -⟩ := hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  have h_norm : ∫⁻ g, ‖F g‖ₑ ^ 2 ∂μ ≤ hF.haarRatio * card I := by
    have h_quot : ∫⁻ g, ‖F g‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_cut_le
    grw [h_unfold _ h_meas h_inv, h_quot]
  have h_inner (v : EuclideanSpace ℂ I) :
      ∫⁻ y, ‖inner ℂ v (F y)‖ₑ ^ 2 ∂μ ≤ hF.haarRatio * ‖v‖ₑ ^ 2 := by
    have h_meas_inner : Measurable fun y : 𝔰.G₁ ↦ ‖inner ℂ v (F y)‖ₑ ^ 2 := by fun_prop
    have h_inv_inner : besselU.FixesLeft fun y : 𝔰.G₁ ↦ ‖inner ℂ v (F y)‖ₑ ^ 2 := fun u hu g ↦ by
      simp [h_cut.map_unipotent_mul u hu, enorm_mul, ← ofReal_norm (wave _)]
    have h_quot : ∫⁻ y, ‖inner ℂ v (F y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ ‖v‖ₑ ^ 2 :=
      hF.toIsCutPair.lintegral_sq_inner_cut_le hF.irreducible v
    grw [h_unfold _ h_meas_inner h_inv_inner, h_quot]
  calc hF.complexData.pairingNormSq F ≤ ∫⁻ x, hF.haarRatio * ‖F x‖ₑ ^ 2 ∂μ :=
        lintegral_mono fun x ↦ h_inner (F x)
    _ = hF.haarRatio * ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := lintegral_const_mul _ h_meas
    _ ≤ hF.haarRatio ^ 2 * card I := by grw [h_norm, sq, mul_assoc]

/-! ### Support of the forms -/

/-- Support: let `F` be a cut Bessel function and `l ≤ j ≤ ϱ`. If the product of the first `l`
entries of `p` or of `q` has modulus above `ρ ^ (9 n)`, then the majorant `formMajorant` of the form
of floor `j`, in which both correlations are replaced by their moduli, vanishes at every
position `x`. -/
lemma formMajorant_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) (x : 𝔰.G₁) :
    hF.complexData.formMajorant j p q F x = 0 := by
  -- An active point `y` (`IsActive`) would bound the products of the entries of both lists
  -- (`head_products_mem_ofSize`). There are none, so `formMajorant_sq_le` holds with the gain `0`.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  obtain ⟨L, hL, hp, -⟩ := hF.exists_gauge_isHead j p q 0
  have h_small {r : ℕ → ℂˣ} {y : 𝔰.G₁} (hy : F y ≠ 0)
      (h_near : hF.complexData.IsNear j ((FloorGroups.weylElem j r)⁻¹ * y)) :
      ‖(∏ a ∈ range l, r a).val‖ ≤ ρ ^ (9 * 𝔰.n) := by
    obtain ⟨u, hu⟩ : hF.complexData.IsNear j y := h_cut.isNear_of_ne_zero hy
    exact (hF.mem_ofSize_gauge le_rfl).1
      (head_products_mem_ofSize (hF.gauge le_rfl).hasMatrixSize_boxSet hj h_near hu l hl)
  have no_active (y : 𝔰.G₁) : ¬ hF.complexData.IsActive j p q F x y := by
    rintro ⟨hy, near_p, near_q⟩
    rcases h_big with big_p | big_q
    · exact big_p.not_ge (h_small (fun h ↦ hy (by simp [h])) near_p)
    · exact big_q.not_ge (h_small (fun h ↦ hy (by simp [h])) near_q)
  have h_sq : hF.complexData.formMajorant j p q F x ^ 2 ≤
      0 ^ hF.complexData.volumeExponent * ∞ ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x :=
    formMajorant_sq_le (hF.gauge hL) h_cut hj hp (Set.mem_univ x) (fun _ ↦ le_top) le_top
      fun _ y h_active ↦ (no_active y h_active).elim
  simpa [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero] using h_sq

/-- Let `F` be a cut Bessel function (`hF`) and `l ≤ j ≤ 𝔰.ϱ`. If the product of the first `l`
entries of `p` or of `q` has modulus above `ρ ^ (9 * 𝔰.n)`, then the form `floorForm j p q F ω` of
floor `j` at the place datum `hF.complexData` is zero. This holds for every weight `ω` with
`‖ω x‖ ≤ 1` for all `x`. -/
lemma floorForm_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1) :
    hF.complexData.floorForm j p q F ω = 0 := by
  have h_modulus (x : 𝔰.G₁) : hF.complexData.formIntegrandL1Norm j p q F x ω = 0 :=
    le_zero_iff.1 ((hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant hω).trans_eq
      (hF.formMajorant_eq_zero_of_lt hj hl h_big x))
  have h_le : ‖hF.complexData.floorForm j p q F ω‖ₑ ≤ hF.complexData.headDensity j p q *
      ∫⁻ x, hF.complexData.formIntegrandL1Norm j p q F x ω ∂hF.complexData.groupMeasure :=
    enorm_floorForm_le ω
  simpa [h_modulus] using h_le

/-! ### Deep vectors and dyadic shells -/

/-- Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size
`L ≥ ρ`, and `x` not in the position ball at a scale `T ≥ L ^ (11 n)`. Suppose `⟪F y, F (y x)⟫ ≠ 0`
and that `w_p⁻¹ y` and `w_q⁻¹ y x` are near at `j`, for the Weyl elements `weylElem j`. Then some
e_a, `a ≥ j`, has `realDepth` at least `T ^ 2`: the infimum of the sum of the squared lengths at `y`
and at `y x`, modulo the e_b with `b < a`, of the vectors ζ orthogonal to these e_b with h(e_a,
ζ) = 1. -/
lemma exists_sq_le_realDepth (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) {x y : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T)
    (hy : inner ℂ (F y) (F (y * x)) ≠ 0)
    (near_p : hF.complexData.IsNear j ((FloorGroups.weylElem j p)⁻¹ * y))
    (near_q : hF.complexData.IsNear j ((FloorGroups.weylElem j q)⁻¹ * (y * x))) :
    ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ T ^ 2 ≤ realDepth a y (y * x) := by
  -- Otherwise `T⁻¹` lies in each of the discs 𝔡_a = `stableProducts a y x`, `a ≥ j`, and
  -- `hasMatrixSize_sub_one_of_stableProducts`, in the gauge of size `T`, puts `x` in the position
  -- ball.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have one_le_L : 1 ≤ L := by linarith [hF.four_le]
  have pow_le (a : ℕ) (ha : a ≤ 11 * 𝔰.n) : L ^ a ≤ T := (pow_le_pow_right₀ one_le_L ha).trans hT
  have L_le : L ≤ T := by simpa using pow_le 1 (by lia)
  have T_pos : 0 < T := by linarith
  let Γ : Gauge hF.complexData := hF.gauge (hL.trans L_le)
  by_contra! h_shallow
  obtain ⟨u, hu, u_box⟩ := h_cut.exists_mul_mem_box (x := y) fun h ↦ hy (by simp [h])
  obtain ⟨v, hv, v_box⟩ := h_cut.exists_mul_mem_box (x := y * x) fun h ↦ hy (by simp [h])
  have h_level : ↑hF.complexData.levelUnit⁻¹ ∈ (hF.gauge hL).ofSize 1 := by
    simpa [hF.mem_ofSize_gauge] using one_le_L
  have h_subset : (hF.gauge hL).ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1 := fun c hc ↦ by
    simpa [Γ, hF.mem_ofSize_gauge] using
      ((hF.mem_ofSize_gauge hL).1 hc).trans (pow_le (10 * 𝔰.n) (by lia))
  have h_diff : Γ.HasMatrixSize 2
      (hF.complexData.levelUnit⁻¹.val • ((v * (y * x)).val.val - (u * y).val.val)) := by
    simpa using (Γ.hasMatrixSize_boxSet v_box).sub (Γ.hasMatrixSize_boxSet u_box)
  have h_disc (a : Fin 𝔰.ϱ) (ha : j ≤ a) :
      ∃ c : ℂˣ, ↑c ∈ hF.complexData.stableProducts a y x ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := by
    refine ⟨(Units.mk0 (T : ℂ) (by simpa using T_pos.ne'))⁻¹, ?_,
      by simp [Γ, hF.mem_ofSize_gauge, abs_of_pos T_pos]⟩
    simpa [hF.stableProducts_eq, inv_mul_lt_one₀ (pow_pos T_pos 2)] using h_shallow a ha
  have h_size : Γ.HasMatrixSize (99 * 𝔰.n) (hF.complexData.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ.hasMatrixSize_sub_one_of_stableProducts (hF.gauge hL) hj hp hq (fun _ ↦ h_level)
      (fun _ ↦ h_subset) ⟨u, hu, v, hv, u_box, v_box, h_diff⟩ near_p near_q h_disc
  exact hx fun a c ↦ by simpa [Γ, hF.mem_ofSize_gauge] using h_size a c

/-- Far means deep at a real place. Let `F` be a cut Bessel function and `p`, `q` heads of length
`j ≤ ϱ` for the gauge of size `L`. A point `y` is active if `⟪F y, F (y x)⟫ ≠ 0` and `w_p⁻¹ y`,
`w_q⁻¹ y x` are near at `j`. If `x` is not in `positionBall` at a scale `T ≥ L ^ (11 n)` and
`T⁻¹ ≤ τ / 2`, then every active point has a vector e_a, `a ≥ j`, whose depth, the inverse area of
the disc `stableProducts a`, is at least `τ⁻²`. -/
lemma hasDeepVector_of_notMem (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T τ : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) (hτ : T⁻¹ ≤ τ / 2) {x : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T) :
    hF.complexData.HasDeepVector j p q F x (.ofReal τ ^ 2)⁻¹ := by
  rintro y ⟨hy, near_p, near_q⟩
  obtain ⟨a, ha, h_depth⟩ : ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ T ^ 2 ≤ realDepth a y (y * x) :=
    hF.exists_sq_le_realDepth hj hp hq hT hx hy near_p near_q
  have T_pos : 0 < T := (pow_pos (by linarith [hF.four_le]) _).trans_le hT
  have τ_pos : 0 < τ := by linarith [inv_pos.2 T_pos]
  have h_le : (τ ^ 2)⁻¹ ≤ realDepth a y (y * x) / π :=
    calc (τ ^ 2)⁻¹ ≤ ((2 * T⁻¹) ^ 2)⁻¹ := by
          gcongr
          linarith
      _ = T ^ 2 / 4 := by field
      _ ≤ realDepth a y (y * x) / π := div_le_div₀ realDepth_nonneg h_depth pi_pos pi_le_four
  refine ⟨a, ha, ?_⟩
  grw [hF.depth_eq, ← h_le, ← ofReal_pow τ_pos.le, ofReal_inv_of_pos (by positivity)]

/-- Let `F` be a cut Bessel function of box radius `ρ` and `j ≤ ϱ`. For every `g`, the set of `σ`
with `σ g` near at `j + 1` (`New.Floors.PlaceData.IsNear`) has measure at most
`(π ρ ^ 24) ^ k ρ ^ (9999 n)` for the measure `floorMeasure j` of floor `j`. This is `FloorMassLe`
for the weight `1`. -/
lemma floorMassLe (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    hF.complexData.FloorMassLe j (.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n))) 1 := by
  intro g
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have h_volume : (ρ ^ 24) ^ (𝔰.k - 5) ≤ (π * ρ ^ 24) ^ 𝔰.k := by
    grw [← one_le_two.trans two_le_pi, one_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ one_le_ρ) (by lia)
  -- The bound of `floorMassLe_one` in the gauge of size `ρ`, whose `loss` is `ρ ^ 2`.
  have h_real : (ρ ^ 2) ^ (99 * 𝔰.n * 13) * ((ρ ^ 2) ^ 12) ^ (𝔰.k - 5) ≤
      (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) :=
    calc _ = (ρ ^ 24) ^ (𝔰.k - 5) * ρ ^ (2574 * 𝔰.n) := by ring
      _ ≤ _ := by
        gcongr
        lia
  grw [(hF.gauge le_rfl).floorMassLe_one ⟨j, by lia⟩ g, volume_ofSize_le]
  -- Both sides are images of reals: rewrite the shapes out instead of using `toReal` and the
  -- `finiteness` discharger, which diverges on this goal.
  have h_card : Fintype.card hF.complexData.FreeIndex = 𝔰.k - 5 := by
    simp [PlaceData.blockRank, Nat.sub_sub]
  have ρ_nonneg : 0 ≤ ρ := le_trans zero_le_one one_le_ρ
  have h_loss : (hF.gauge le_rfl).loss = ENNReal.ofReal ρ ^ 2 := rfl
  have h_pow (e : ℕ) : (ENNReal.ofReal ρ ^ 2) ^ e = ENNReal.ofReal ((ρ ^ 2) ^ e) := by
    rw [← pow_mul, ← ENNReal.ofReal_pow ρ_nonneg, pow_mul]
  rw [h_card, h_loss, h_pow (99 * 𝔰.n * (7 + 6)), h_pow (11 + 1)]
  rw [← ENNReal.ofReal_pow (pow_nonneg (sq_nonneg ρ) _)]
  rw [← ENNReal.ofReal_mul (pow_nonneg (sq_nonneg ρ) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show 99 * 𝔰.n * (7 + 6) = 99 * 𝔰.n * 13 by ring, show (11 : ℕ) + 1 = 12 by ring]
  exact h_real

/-- The bound `(π ρ ^ 24) ^ k ρ ^ (9999 n)` for the mass of a floor is at least 1. -/
lemma one_le_massBound (hF : IsCutBessel F rep ρ s b F₀ f) :
    1 ≤ ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)) := by
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_π : 1 ≤ π := one_le_two.trans two_le_pi
  exact one_le_ofReal.2
    (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_π (one_le_pow₀ one_le_ρ)))
      (one_le_pow₀ one_le_ρ))

/-- If `2 ≤ L`, `0 < τ ≤ 1`, `n ≠ 0` and `L ^ (2400 n²) ≤ τ ^ (400 n²) H`, then at the scale
`T = L ^ (11 n + 1) / τ` the number `T ^ (99 n)` is at most half of `H`. -/
lemma two_mul_div_pow_le_of_pow_le {n : ℕ} (hn : n ≠ 0) {L τ H : ℝ} (two_le_L : 2 ≤ L)
    (τ_pos : 0 < τ) (τ_le : τ ≤ 1) (h_le : L ^ (2400 * n ^ 2) ≤ τ ^ (400 * n ^ 2) * H) :
    2 * (L ^ (11 * n + 1) / τ) ^ (99 * n) ≤ H := by
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  have n_le : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  refine le_of_mul_le_mul_left ?_ (pow_pos τ_pos (400 * n ^ 2))
  calc τ ^ (400 * n ^ 2) * (2 * (L ^ (11 * n + 1) / τ) ^ (99 * n))
      ≤ τ ^ (99 * n) * (L * (L ^ (11 * n + 1) / τ) ^ (99 * n)) := by
        gcongr ?_ * (?_ * _)
        exact pow_le_pow_of_le_one τ_pos.le τ_le (by lia)
    _ = L ^ ((11 * n + 1) * (99 * n) + 1) := by
        rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ τ_pos.ne', ← pow_mul, ← pow_succ']
    _ ≤ L ^ (2400 * n ^ 2) := pow_le_pow_right₀ one_le_L (by lia)
    _ ≤ τ ^ (400 * n ^ 2) * H := h_le

/-- Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`,
whose `loss` is L². The dyadic shell of index `i` is a shell of height H = `2 ^ i` for this gauge.
It is covered by the positions `x` with `x - 1` of size 1 for at most 2 H ^ (9 n) gauges of loss at
most L² H². If σ < 1 and L ^ (2400 n²) ≤ σ ^ (400 n²) H, then at each of its positions every active
point has a vector e_a, `a ≥ j`, of depth at least σ⁻². -/
lemma isShell_dyadicShell [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (i : ℕ) :
    (hF.gauge hL).IsShell j p q F (dyadicShell 𝔰 i) (2 ^ i) := by
  have two_le_L : 2 ≤ L := by linarith [hF.four_le]
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  refine ⟨one_le_pow₀ one_le_two, by finiteness, ?_, fun x hx σ hσ_lt hσ ↦ ?_⟩
  · -- One gauge, of size `L * 2 ^ i`, covers the shell.
    have ρ_le : ρ ≤ L * 2 ^ i :=
      hL.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    have h_cover : dyadicShell 𝔰 i ⊆ (hF.gauge ρ_le).positionsOfSize := by
      rintro x ⟨h_bound, -⟩
      refine ⟨Set.mem_univ x, fun a c ↦ ?_⟩
      simpa [hF.mem_ofSize_gauge] using
        (h_bound a c).trans (le_mul_of_one_le_left (by positivity) one_le_L)
    have h_scale : (hF.gauge ρ_le).loss ≤ (hF.gauge hL).loss * (2 ^ i) ^ 2 := by
      simp [RealPlaceSizes.gauge, ofReal_mul (zero_le_one.trans one_le_L), mul_pow]
    refine ⟨{hF.gauge ρ_le}, ?_, by simpa using h_cover, by simpa using h_scale⟩
    simpa using one_le_mul one_le_two (one_le_pow₀ (one_le_pow₀ one_le_two))
  -- Pass to real numbers: `L ^ (2400 n²) ≤ τ ^ (400 n²) 2 ^ i` with `0 < τ < 1`.
  lift σ to NNReal using hσ_lt.ne_top with τ
  have τ_lt : (τ : ℝ) < 1 := by exact_mod_cast hσ_lt
  have h_real : L ^ (2400 * 𝔰.n ^ 2) ≤ (τ : ℝ) ^ (400 * 𝔰.n ^ 2) * 2 ^ i :=
    calc L ^ (2400 * 𝔰.n ^ 2) = ((hF.gauge hL).loss ^ (1200 * 𝔰.n ^ 2)).toReal := by
          simp [RealPlaceSizes.gauge, ← pow_mul, zero_le_one.trans one_le_L, ← mul_assoc]
      _ ≤ ((τ : ℝ≥0∞) ^ (400 * 𝔰.n ^ 2) * 2 ^ i).toReal := by
        have hb : ((τ : ℝ≥0∞) ^ (400 * 𝔰.n ^ 2) * 2 ^ i) ≠ ∞ :=
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        exact toReal_mono hb hσ
      _ = (τ : ℝ) ^ (400 * 𝔰.n ^ 2) * 2 ^ i := by simp
  have τ_pos : (0 : ℝ) < τ := τ.coe_nonneg.lt_of_ne fun h_zero ↦ by
    rw [← h_zero, zero_pow (by positivity), zero_mul] at h_real
    exact h_real.not_gt (by positivity)
  -- The position `x` is not in the position ball at the scale `T = L ^ (11 n + 1) / τ`.
  let T : ℝ := L ^ (11 * 𝔰.n + 1) / τ
  have h_scale : L ^ (11 * 𝔰.n + 1) ≤ T := le_div_self (by positivity) τ_pos τ_lt.le
  have h_far : x ∉ positionBall 𝔰 T :=
    notMem_positionBall_of_mem_dyadicShell hx ((one_le_pow₀ one_le_L).trans h_scale)
      (two_mul_div_pow_le_of_pow_le (by lia) two_le_L τ_pos τ_lt.le h_real)
  have h_radius : T⁻¹ ≤ τ / 2 := by
    rw [inv_div]
    gcongr
    exact two_le_L.trans (le_self_pow₀ one_le_L (by lia))
  have pow_le : L ^ (11 * 𝔰.n) ≤ T := (pow_le_pow_right₀ one_le_L (by lia)).trans h_scale
  simpa only [ofReal_coe_nnreal] using hF.hasDeepVector_of_notMem hj hp hq pow_le h_radius h_far

/-! ### Summation over the shells -/

/-- Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`,
and `1 ≤ t`. Let `φ` lie below the majorant of the form of floor `j` and, if `1 < t`, have a square
at most `((π ρ ^ 24) ^ k ρ ^ (9999 n) / t ^ s) ^ 2` times the product of norms. Then the normalised
integral of `φ`, times the dimension `card I` of the value space, is at most `scaledVolumeRatio * L
^ (10 ^ 9 n ^ 4) * ρ ^ (24 k) * t ^ (10 ^ 8 n ^ 4) / t ^ s`. -/
lemma formConst_mul_lintegral_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) {φ : 𝔰.G₁ → ℝ≥0∞}
    (hφ_le : φ ≤ hF.complexData.formMajorant j p q F)
    (hφ_gain : 1 < t → ∀ x : 𝔰.G₁, φ x ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x) :
    card I * (‖(hF.formConst : ℂ)‖ₑ *
        (hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure)) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
  -- Sum over the dyadic shells with the mass bound `V`, the gain `t⁻¹` and `r = s - 10 ^ 8 n ^ 4`.
  obtain ⟨one_le_ρ, one_le_L⟩ : 1 ≤ ρ ∧ 1 ≤ L := by grind [hF.four_le]
  have one_le_π : 1 ≤ π := one_le_two.trans two_le_pi
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -⟩ :=
    hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  obtain ⟨r, hr⟩ : ∃ r : ℕ, s = 10 ^ 8 * 𝔰.n ^ 4 + r :=
    exists_add_of_le ((by lia : 10 ^ 8 * 𝔰.n ^ 4 ≤ 10 ^ 10 * 𝔰.n ^ 4).trans hF.mul_pow_four_le_s)
  let V : ℝ := (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)
  have h_cover : φ.support ⊆ ⋃ i, dyadicShell 𝔰 i := fun x _ ↦
    Set.mem_iUnion.2 (exists_mem_dyadicShell x)
  have h_gain (h_lt : ENNReal.ofReal t⁻¹ < 1) (x : 𝔰.G₁) (_ : x ∈ hF.complexData.positions) :
      φ x ^ 2 ≤ (.ofReal V * .ofReal t⁻¹ ^ hF.complexData.volumeExponent) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x := by
    rw [hF.volumeExponent_eq, ← ofReal_pow (by positivity), ← ofReal_mul (by positivity), inv_pow]
    have ht' : 1 < t := (inv_lt_one₀ (lt_of_lt_of_le zero_lt_one ht)).1 (ofReal_lt_one.1 h_lt)
    simpa only [V, div_eq_mul_inv] using hφ_gain ht' x
  have r_le : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ hF.complexData.volumeExponent := by
    rw [hF.volumeExponent_eq]
    lia
  have h_shells : hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure ≤
      .ofReal V * min 1 (.ofReal t⁻¹) ^ r * (hF.gauge hL).loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
        hF.complexData.shellNormalization F :=
    (hF.gauge hL).lintegral_le_of_shells (hF.isShell_dyadicShell hj hp hq) h_cover
      hF.isCut_complexData hj hp hq (hF.floorMassLe hj) hF.one_le_massBound hφ_le h_gain r_le
  -- At the place ℂ the level is `1`, `kernelBound` is `π ^ 2` and the `loss` is `L ^ 2`.
  have unit_le : hF.complexData.shellNormalization F ≤
      .ofReal (π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ))) * (hF.haarRatio ^ 2 * card I) := by
    grw [shellNormalization, hF.pairingNormSq_le]
    simp [floorModulus, PlaceData.blockRank, Nat.sub_sub, ← pow_mul, pi_pos.le]
  have scale_eq : (hF.gauge hL).loss = .ofReal L ^ 2 := by simp [RealPlaceSizes.gauge]
  grw [h_shells, min_le_right, unit_le, scale_eq]
  -- `haarRatio`, `card I` and the volumes cancel: it remains to compare powers of `π`, `ρ` and `L`.
  suffices h_powers :
      π ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
          π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ)) ≤
        π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4) by
    have t_pow : t ^ s = t ^ (10 ^ 8 * 𝔰.n ^ 4) * t ^ r := by rw [← pow_add, ← hr]
    rw [t_pow]
    have hne_card : (card I : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hne_V : ENNReal.ofReal V ≠ ∞ := ENNReal.ofReal_ne_top
    have hne_t : ENNReal.ofReal t⁻¹ ^ r ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hne_L : (ENNReal.ofReal L ^ 2) ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hne_π : ENNReal.ofReal (π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ))) ≠ ∞ := ENNReal.ofReal_ne_top
    have hne_ratio : hF.haarRatio ^ 2 ≠ ∞ := ENNReal.pow_ne_top ratio_ne_top
    refine (ENNReal.toReal_le_toReal ?_ ENNReal.ofReal_ne_top).mp ?_
    · exact ENNReal.mul_ne_top hne_card (ENNReal.mul_ne_top eNorm_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hne_V hne_t) hne_L)
          (ENNReal.mul_ne_top hne_π (ENNReal.mul_ne_top hne_ratio hne_card))))
    · -- Reduce the extended reals to reals with every side condition written out: `simpa`
      -- diverges in its final `isDefEq` against the unreduced `toReal`s.
      have hfc : 0 ≤ hF.formConst := by
        unfold formConst
        exact div_nonneg (div_nonneg (volU_pos _).le (volU_pos _).le) (sq_nonneg _)
      have hR_ne : hF.haarRatio.toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨ratio_ne_zero, ratio_ne_top⟩
      have hc_ne : (card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have ht0 : t ≠ 0 := by linarith
      have ρ_nonneg : 0 ≤ ρ := le_trans zero_le_one one_le_ρ
      have hV : 0 ≤ V :=
        mul_nonneg (pow_nonneg (mul_nonneg pi_nonneg (pow_nonneg ρ_nonneg 24)) _)
          (pow_nonneg ρ_nonneg _)
      have ht_inv : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_trans zero_le_one ht)
      have hL : 0 ≤ L := le_trans zero_le_one one_le_L
      have hπ : 0 ≤ π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ)) := pow_nonneg pi_nonneg _
      have hsvr : 0 ≤ 𝔰.scaledVolumeRatio :=
        le_of_lt (by simp [Shape.scaledVolumeRatio, pi_pos])
      have hRHS : 0 ≤ 𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
          t ^ (10 ^ 8 * 𝔰.n ^ 4) / (t ^ (10 ^ 8 * 𝔰.n ^ 4) * t ^ r) :=
        div_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg hsvr (pow_nonneg hL _)) (pow_nonneg ρ_nonneg _))
            (pow_nonneg (le_trans zero_le_one ht) _))
          (mul_nonneg (pow_nonneg (le_trans zero_le_one ht) _)
            (pow_nonneg (le_trans zero_le_one ht) _))
      have hfac : 0 ≤ volU 𝔰.k / volU 𝔰.r * ρ ^ (24 * 𝔰.k) * t⁻¹ ^ r :=
        mul_nonneg
          (mul_nonneg (div_nonneg (volU_pos _).le (volU_pos _).le) (pow_nonneg ρ_nonneg _))
          (pow_nonneg ht_inv _)
      have hfc_norm : (‖(hF.formConst : ℂ)‖ₑ).toReal = hF.formConst := by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg ((hF.formConst : ℂ)))]
        simp [abs_of_nonneg hfc]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hV, ENNReal.toReal_ofReal ht_inv, ENNReal.toReal_ofReal hL,
        ENNReal.toReal_ofReal hπ, ENNReal.toReal_ofReal hRHS]
      rw [hfc_norm]
      calc
        _ = (volU 𝔰.k / volU 𝔰.r * ρ ^ (24 * 𝔰.k) * t⁻¹ ^ r) *
            (π ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
              π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ))) := by
          simp [formConst, mul_pow, ← pow_mul, field, hR_ne, hc_ne,
            (volU_pos 𝔰.r).ne', (volU_pos 𝔰.k).ne']
        _ ≤ (volU 𝔰.k / volU 𝔰.r * ρ ^ (24 * 𝔰.k) * t⁻¹ ^ r) *
            (π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4)) :=
          mul_le_mul_of_nonneg_left h_powers hfac
        _ = _ := by
          simp [Shape.scaledVolumeRatio, mul_pow, ← pow_mul, field, ht0,
            (volU_pos 𝔰.r).ne', (volU_pos 𝔰.k).ne']
  calc
    _ ≤ π ^ 𝔰.k * L ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
        π ^ (2 * (𝔰.k * 𝔰.ϱ)) := by
      gcongr
      exact Nat.sub_le ..
    _ = π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (9999 * 𝔰.n + 2 * (400000000 * 𝔰.n ^ 4)) := by ring
    _ ≤ π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4) := by
      gcongr
      have n_le : 𝔰.n ≤ 𝔰.n ^ 4 := Nat.le_self_pow four_ne_zero 𝔰.n
      lia

/-- Remote positions. Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the
gauge of size `L ≥ ρ`. Let `1 ≤ t`. Integrate the majorant `formMajorant` over the positions `x`
that are not in `positionBall` at the scale `t L ^ (11 n)`, meaning some entry of `x - 1` has
modulus above that scale to the power `99 n`. This integral, times `formConst` and `headDensity`, is
at most `scaledVolumeRatio * L ^ (10 ^ 9 n ^ 4) * ρ ^ (24 k) * t ^ (10 ^ 8 n ^ 4) / t ^ s`. -/
lemma formConst_mul_setLIntegral_compl_positionBall_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ)
    {hL : ρ ≤ L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) :
    ‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x in (positionBall 𝔰 (t * L ^ (11 * 𝔰.n)))ᶜ,
          hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
  -- These positions have a deep vector; apply the sum over all shells to the majorant on them.
  obtain ⟨two_le_L, one_le_L⟩ : 2 ≤ L ∧ 1 ≤ L := by grind [hF.four_le]
  have one_le_card : (1 : ℝ≥0∞) ≤ card I := mod_cast card_pos
  rw [← lintegral_indicator (measurableSet_positionBall _).compl]
  refine (le_mul_of_one_le_left' one_le_card).trans
    (hF.formConst_mul_lintegral_le hj hp hq ht (Set.indicator_le_self _ _) fun _ x ↦ ?_)
  by_cases hx : x ∈ positionBall 𝔰 (t * L ^ (11 * 𝔰.n))
  · simp [hx]
  have h_radius : (t * L ^ (11 * 𝔰.n))⁻¹ ≤ t⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    gcongr
    exact two_le_L.trans (le_self_pow₀ one_le_L (by lia))
  have h_deep : hF.complexData.HasDeepVector j p q F x (.ofReal t⁻¹ ^ 2)⁻¹ :=
    hF.hasDeepVector_of_notMem hj hp hq (le_mul_of_one_le_left (by positivity) ht) h_radius hx
  have ρ_pos : 0 < ρ := by linarith [hF.four_le]
  let V : ℝ := (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)
  rw [Set.indicator_of_mem hx]
  calc hF.complexData.formMajorant j p q F x ^ 2
      ≤ (.ofReal t⁻¹ ^ 2) ^ s * .ofReal V ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x := by
        simpa only [hF.volumeExponent_eq] using (hF.gauge hL).formMajorant_sq_le_of_hasDeepVector
          hF.isCut_complexData hj hp ⟨⟩ (hF.floorMassLe hj) hF.one_le_massBound h_deep
    _ = .ofReal (V / t ^ s) ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x := by
        rw [div_eq_mul_inv, ← inv_pow, ofReal_mul (q := t⁻¹ ^ s) (by positivity),
          ofReal_pow (by positivity) s]
        ring

/-- Absolute convergence: if `F` is a cut Bessel function (`hF`) and `j ≤ 𝔰.ϱ`, then the majorant
`formMajorant j p q F` of the form of floor `j` at the place datum `hF.complexData` has finite
integral over `(𝔰.middleGram 1).G` against `hF.complexData.groupMeasure`. -/
lemma lintegral_formMajorant_ne_top [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : (𝔰.middleGram (1 : ℂ)).G,
      hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure ≠ ∞ := by
  -- `formConst_mul_lintegral_le` with `t = 1` gives a finite bound for a nonzero multiple of it.
  obtain ⟨L, hL, hp, hq, -⟩ := hF.exists_gauge_isHead j p q 0
  have h_finite : card I * (‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
      ∫⁻ x, hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure)) ≠ ∞ :=
    ne_top_of_le_ne_top ofReal_ne_top
      (hF.formConst_mul_lintegral_le hj hp hq le_rfl le_rfl fun h ↦ absurd h (lt_irrefl 1))
  have h_factor : card I * ‖(hF.formConst : ℂ)‖ₑ * hF.complexData.headDensity j p q ≠ 0 := by
    simp [headDensity, formConst, prod_eq_zero_iff, toReal_ne_zero, ne_of_gt,
      haarRatio_ne_zero_and_groupMeasure_eq_smul]
  intro h_top
  rw [h_top, ← mul_assoc, ← mul_assoc, ENNReal.mul_top h_factor] at h_finite
  exact h_finite rfl

/-- Let `ρ`, `s`, `b` be the sizes of a cut Bessel function, `0 < r` and `1 ≤ L`, and let `H ≥ 0`
satisfy `L ^ n ^ 6 ≤ ρ ^ n ^ 6 * H`. At `t = max 1 (ρ ^ 24 * r)`, the bound for the sum over all
shells (`formConst_mul_lintegral_le`) is at most `scaledVolumeRatio * b ^ (2000 n ^ 9) * dampedPower
(k - n ^ 7) r⁻¹ * H`. -/
lemma shell_bound_le_dampedPower (hF : IsCutBessel F rep ρ s b F₀ f) {r H : ℝ} (r_pos : 0 < r)
    (one_le_L : 1 ≤ L) (H_nonneg : 0 ≤ H) (L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H) :
    𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        max 1 (ρ ^ 24 * r) ^ (10 ^ 8 * 𝔰.n ^ 4) / max 1 (ρ ^ 24 * r) ^ s ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) r⁻¹ * H := by
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have const_pos : 0 < 𝔰.scaledVolumeRatio := by
    unfold scaledVolumeRatio volU
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 𝔰.ϱ = 10 ^ 8 + N := exists_add_of_le hF.ten_pow_le_varrho
  -- The exponent bounds use `10 ^ 8 ≤ 𝔰.ϱ` and `𝔰.n ^ 7 + K = 𝔰.k = s + 3 * 𝔰.n + 6`.
  have exp_L : 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 := by
    simp only [Shape.n, hN]
    lia
  have exp_t : 10 ^ 8 * 𝔰.n ^ 4 + (K + 6) ≤ s := by
    simp only [hF.k_eq, Shape.n, hN] at hK ⊢
    lia
  set t : ℝ := max 1 (ρ ^ 24 * r)
  have one_le_t : 1 ≤ t := le_max_left ..
  have mul_le_t : ρ ^ 24 * r ≤ t := le_max_right ..
  have const_le : ρ ^ 𝔰.n ^ 6 * ρ ^ (24 * 𝔰.n ^ 7) ≤ b ^ (2000 * 𝔰.n ^ 9) := by
    -- Both sides are powers of `b`, as `ρ = b ^ (6 * 𝔰.n + 2)`: compare exponents.
    simp only [hF.rho_eq, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_b (by lia)
  have div_le : ρ ^ 24 / t ≤ r⁻¹ := by
    have t_pos : 0 < t := lt_of_lt_of_le zero_lt_one one_le_t
    rw [div_le_iff₀ t_pos]
    exact (le_inv_mul_iff₀' r_pos).mpr mul_le_t
  have inv_le : t⁻¹ ≤ min 1 r⁻¹ :=
    le_min (inv_le_one_of_one_le₀ one_le_t) (inv_anti₀ r_pos
      ((le_mul_of_one_le_left r_pos.le (one_le_pow₀ one_le_ρ)).trans mul_le_t))
  calc
    _ ≤ 𝔰.scaledVolumeRatio * (ρ ^ 𝔰.n ^ 6 * H) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ (10 ^ 8 * 𝔰.n ^ 4 + (K + 6)) := by
      grw [exp_L, L_le, ← exp_t]
    _ = 𝔰.scaledVolumeRatio * (ρ ^ 𝔰.n ^ 6 * ρ ^ (24 * 𝔰.n ^ 7)) *
        ((ρ ^ 24 / t) ^ K * t⁻¹ ^ 6) * H := by
      simp [hK, field, pow_add, div_pow, mul_add, pow_mul]
    _ ≤ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * (r⁻¹ ^ K * min 1 r⁻¹ ^ 6) * H := by
      grw [const_le, div_le, inv_le]
    _ = _ := by rw [dampedPower, hK, Nat.add_sub_cancel_left]

/-- For `1 ≤ ρ`, `0 < r`, `1 ≤ ρ ^ 24 * r` and `s ≤ m ≤ k`, the power `(π ^ 2 / r ^ 2) ^ m` is at
most the square of `(π ρ ^ 24) ^ k ρ ^ e / (ρ ^ 24 r) ^ s`. -/
lemma pi_sq_div_sq_pow_le {m k : ℕ} (e : ℕ) {r : ℝ} (one_le_ρ : 1 ≤ ρ) (r_pos : 0 < r)
    (one_le_mul : 1 ≤ ρ ^ 24 * r) (s_le : s ≤ m) (m_le : m ≤ k) :
    (π ^ 2 / r ^ 2) ^ m ≤ ((π * ρ ^ 24) ^ k * ρ ^ e / (ρ ^ 24 * r) ^ s) ^ 2 := by
  have one_le_base : 1 ≤ π * ρ ^ 24 :=
    one_le_mul_of_one_le_of_one_le (one_le_two.trans two_le_pi) (one_le_pow₀ one_le_ρ)
  have ratio_eq : π / r = π * ρ ^ 24 / (ρ ^ 24 * r) := by field
  calc (π ^ 2 / r ^ 2) ^ m = ((π * ρ ^ 24) ^ m * 1 / (ρ ^ 24 * r) ^ m) ^ 2 := by
        rw [mul_one, ← div_pow, ← div_pow, ← ratio_eq, pow_right_comm]
    _ ≤ ((π * ρ ^ 24) ^ k * ρ ^ e / (ρ ^ 24 * r) ^ s) ^ 2 := by
        gcongr
        exact one_le_pow₀ one_le_ρ

/-- Let `F` be a cut Bessel function with base `b`, let `j ≤ ϱ` be a floor, `p`, `q` lists of units,
`y` a unit and `ω` a weight of modulus at most one on G₁. At a position `x`, `formIntegrandL1Norm`
is the integral of the modulus of the integrand of the form `floorForm j p q F ω` of floor `j`, and
`Γ.weightedSquareProduct` is the product of the second moments of its two correlations, with the
constants of the gauge `Γ`. Suppose that for every gauge in which `p` is a head of length `j` the
square of the first is at most the second times `(π / ‖y‖) ^ (2 (k - 5))`, which is the value at the
place ℂ of the power in `h_local`. Then the modulus of the form, normalised by `formConst`, times
the dimension `card I` is at most `scaledVolumeRatio * b ^ (2000 n ^ 9)` times
`dampedPower (k - n ^ 7) ‖y‖⁻¹` times the weights `New.headWeight` of `p` and `q`. -/
lemma norm_floorForm_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) (y : ℂˣ)
    {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1)
    (h_local : ∀ Γ : Gauge hF.complexData, Γ.IsHead j p → ∀ {x : 𝔰.G₁},
      hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
        (complexPlace.kernelBound / complexPlace.modulus y) ^ card hF.complexData.FreeIndex *
          Γ.weightedSquareProduct j p q F x) :
    card I * ‖hF.formConst * hF.complexData.floorForm j p q F ω‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j q) := by
  -- Apply `formConst_mul_lintegral_le` with `t = max 1 (ρ ^ 24 * ‖y‖)` in a gauge for both heads.
  -- The weights of the heads pay the size `L` of the gauge if their partial products are at most
  -- `R`; if not, the form is `0` (`floorForm_eq_zero_of_lt`).
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have y_pos : 0 < ‖(y : ℂ)‖ := y.norm_pos
  set R : ℝ := b ^ (60 * 𝔰.n ^ 2)
  set H : ℝ := headWeight R (𝔰.n ^ 6) j p * headWeight R (𝔰.n ^ 6) j q
  have H_nonneg : 0 ≤ H := mul_nonneg (headWeight_nonneg ..) (headWeight_nonneg ..)
  have bound_nonneg : 0 ≤ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) *
      dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ * H := by
    unfold scaledVolumeRatio volU dampedPower
    positivity
  by_cases! h_minors :
      ∃ l ≤ j, R < ‖(∏ a ∈ range l, p a).val‖ ∨ R < ‖(∏ a ∈ range l, q a).val‖
  · obtain ⟨l, hl, h_big⟩ := h_minors
    have pow_le_R : ρ ^ (9 * 𝔰.n) ≤ R := by
      have three_le_n : 3 ≤ 𝔰.n := Nat.succ_le_succ (le_trans (by norm_num) hF.ten_pow_le_varrho)
      rw [hF.rho_eq, ← pow_mul]
      show b ^ ((6 * 𝔰.n + 2) * (9 * 𝔰.n)) ≤ b ^ (60 * 𝔰.n ^ 2)
      refine pow_le_pow_right₀ one_le_b ?_
      calc (6 * 𝔰.n + 2) * (9 * 𝔰.n) = 54 * 𝔰.n ^ 2 + 6 * 𝔰.n * 3 := by ring
        _ ≤ 54 * 𝔰.n ^ 2 + 6 * 𝔰.n * 𝔰.n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (6 * 𝔰.n) three_le_n) (54 * 𝔰.n ^ 2)
        _ = 60 * 𝔰.n ^ 2 := by ring
    have form_eq : hF.complexData.floorForm j p q F ω = 0 :=
      hF.floorForm_eq_zero_of_lt hj hl (h_big.imp pow_le_R.trans_lt pow_le_R.trans_lt) hω
    have h_zero : card I * ‖hF.formConst * hF.complexData.floorForm j p q F ω‖ = 0 := by
      rw [form_eq, mul_zero, norm_zero, mul_zero]
    calc card I * ‖hF.formConst * hF.complexData.floorForm j p q F ω‖ = 0 := h_zero
      _ ≤ _ := bound_nonneg
  obtain ⟨L, hL, hp, hq, h_pay⟩ : ∃ L : ℝ, ∃ hL : ρ ≤ L, (hF.gauge hL).IsHead j p ∧
      (hF.gauge hL).IsHead j q ∧
      ∀ R : ℝ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
        L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * (headWeight R (𝔰.n ^ 6) j p * headWeight R (𝔰.n ^ 6) j q) :=
    hF.exists_gauge_isHead j p q (𝔰.n ^ 6)
  have L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H := h_pay R h_minors
  let t : ℝ := max 1 (ρ ^ 24 * ‖(y : ℂ)‖)
  have one_le_t : 1 ≤ t := le_max_left ..
  have h_major (x : 𝔰.G₁) :
      hF.complexData.formIntegrandL1Norm j p q F x ω ≤ hF.complexData.formMajorant j p q F x :=
    hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant hω
  -- For `1 < t` we have `t = ρ ^ 24 * ‖y‖`, and `h_local` gives the gain that
  -- `formConst_mul_lintegral_le` asks for.
  have h_gain (ht : 1 < t) (x : 𝔰.G₁) : hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x := by
    have exp_le : s ≤ 𝔰.k - 5 := by
      rw [hF.k_eq]
      lia
    have one_le_mul : 1 ≤ ρ ^ 24 * ‖(y : ℂ)‖ := ((lt_max_iff.1 ht).resolve_left (lt_irrefl 1)).le
    have t_eq : t = ρ ^ 24 * ‖(y : ℂ)‖ := max_eq_right one_le_mul
    have h_real : (π ^ 2 / ‖(y : ℂ)‖ ^ 2) ^ (𝔰.k - 5) ≤
        ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / (ρ ^ 24 * ‖(y : ℂ)‖) ^ s) ^ 2 :=
      pi_sq_div_sq_pow_le (9999 * 𝔰.n) one_le_ρ y_pos one_le_mul exp_le (Nat.sub_le ..)
    grw [h_local (hF.gauge hL) hp, t_eq]
    gcongr 1
    -- At the place ℂ, `kernelBound` is `π ^ 2` and the modulus of `y` is `‖y‖ ^ 2`.
    have h_card : Fintype.card hF.complexData.FreeIndex = 𝔰.k - 5 := by
      simp [PlaceData.blockRank, Nat.sub_sub]
    have ρ_nonneg : 0 ≤ ρ := le_trans zero_le_one one_le_ρ
    have h_kb : Place.kernelBound ℂ = ENNReal.ofReal (π ^ 2) := rfl
    have h_mod : Place.modulus (y : ℂ) = ‖(y : ℂ)‖ₑ ^ 2 := rfl
    have hX : 0 ≤ (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / (ρ ^ 24 * ‖(y : ℂ)‖) ^ s :=
      div_nonneg
        (mul_nonneg (pow_nonneg (mul_nonneg pi_nonneg (pow_nonneg ρ_nonneg 24)) 𝔰.k)
          (pow_nonneg ρ_nonneg (9999 * 𝔰.n)))
        (pow_nonneg (mul_nonneg (pow_nonneg ρ_nonneg 24) (norm_nonneg (y : ℂ))) s)
    rw [h_card, h_kb, h_mod, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (y : ℂ)) 2]
    refine (ENNReal.toReal_le_toReal ?_ ?_).mp ?_
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr (pow_pos y_pos 2)).ne')
    · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg π),
        ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg (y : ℂ)) 2)]
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hX]
      exact h_real
  rw [← ofReal_le_ofReal_iff bound_nonneg]
  calc
    _ = card I * (‖(hF.formConst : ℂ)‖ₑ * ‖hF.complexData.floorForm j p q F ω‖ₑ) := by
      rw [ofReal_mul (Nat.cast_nonneg _), ofReal_natCast, ofReal_norm, enorm_mul]
    _ ≤ card I * (‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x, hF.complexData.formIntegrandL1Norm j p q F x ω ∂hF.complexData.groupMeasure)) := by
      grw [enorm_floorForm_le]
    _ ≤ .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
      grw [hF.formConst_mul_lintegral_le hj hp hq one_le_t h_major h_gain]
    _ ≤ .ofReal (𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) *
        dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ * H) :=
      ofReal_le_ofReal (hF.shell_bound_le_dampedPower y_pos (one_le_ρ.trans hL) H_nonneg L_le)

end IsCutBessel

end ComplexShells

end New.Floors

end

end GrhPort2

-- New.Spanning.Frames.RealBandLimits
section GrhPort3

/-!
# The normalized cell integral Ξ and the local bounds at ℂ for cut Bessel functions

This file defines the normalized cell integral Ξ at the chart of the top floor, proves that it is
continuous, and gives the descent from each floor to the one below. It bounds the mass on the bottom
floor by the position ball and remote positions, and proves decay in the frequency and for unequal
last entries. At the end, a cut Bessel function `F` of a Bessel function `W` satisfies the local
bounds `New.HasLocalBounds` read by the sieve, given bounds on the matrix coefficient of `W` and on
volumes of balls. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place.

`New.HasLocalBounds` asks for a system of forms `New.SieveSystem` on floors `0, …, ϱ + 1`, each
below the top an integral of the next one.

Throughout `F` is the cut of the Bessel function `W`, n = ϱ + 1, k = card κ and r is the rank of G₁.

## Main definitions and results

* `New.Floors.IsCutBessel.norm_floorForm_zero_le`: the mass at a real place, by the position ball
  and remote positions.
* `New.Floors.IsCutBessel.norm_floorForm_wave_le`, `New.Floors.IsCutBessel.norm_floorForm_heads_le`:
  decay in the frequency and for unequal last entries.
* `New.Floors.exists_hasLocalBounds_of_isCutBessel`: the local bounds.

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1. `New.Shape.Form.besselU`: The
  unipotent group 𝖴 of block upper unitriangular elements with middle block 1.
  `New.besselQuotMeasure` computes integrals over 𝖴∖G₁. The frame is (e₀, …, e_{ϱ-1}, z), where e_a,
  e*_a are the hyperbolic pairs of basis vectors, and `New.Shape.top` is the position of z.
  `New.realFrameGram` x is the matrix of the products h(f_a, x f_b) of the frame vectors f_a; its
  entries are the frame entries of x.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.wave`: The character c ↦ exp (c - c̄) of ℂ. `New.unitOrOne`: c as a unit if c ≠ 0, and 1
  otherwise.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `New.Floors.IsCutBessel` (in `New.Spanning.Frames.RealShells`): the cut, at size ρ, of a
  normalised Bessel function of irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.formConst` (in `New.Spanning.Frames.RealShells`): the normalising constant
  vol U(k) / vol U(r) / (λ · card I)² of the forms.

## Relation to the literature

The estimates supply the local bounds of the Bessel systems built in
`New.Spanning.Bessel.FillingData`.
-/

noncomputable section

namespace New.Floors

/-!
## The normalized cell integral Ξ and the top floor
-/

section BandLimits

open Matrix MeasureTheory Measure Fintype RealPlace Real ENNReal InnerProductSpace Finset
  FloorGroups IsCutBessel Function Norms.L2Operator PlaceData Gauge

variable {𝔰 : Shape} {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {ρ b : ℝ} {f : ℕ} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}

variable (F) in
/-- The vector Ξ(p): the tensor J(w_p σ_p) times the real normalising factor of
`New.normalizedOrbitalIntegral`. Here J(γ) = ∫ F(y) ⊗ F(γ⁻¹y)^* dy, w_p is the Weyl element
`weylElem ϱ p`, and σ_p is the chart `New.Floors.cellChart` of floor ϱ at the last entry `p ϱ`. -/
noncomputable def normalizedCellIntegral (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  normalizedOrbitalIntegral (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p

/-- The vector Ξ(p) = `normalizedCellIntegral F p` of a cut Bessel function `F` is continuous in the
list `p` of units. -/
lemma IsCutBessel.continuous_normalizedCellIntegral (hF : IsCutBessel F rep ρ s b W f) :
    Continuous (normalizedCellIntegral F) := by
  -- Near `p` all `c` are heads for one gauge `Γ`, so the integrand of `besselOrbitalIntegral` is
  -- supported in a fixed compact set, and it is jointly continuous.
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨L, hL, hp, -⟩ := hF.exists_gauge_isHead 𝔰.ϱ p p 0
  let Γ : Gauge hF.complexData := hF.gauge (le_add_of_le_of_nonneg hL zero_le_one)
  have boost_cont : Continuous fun c : (ℕ → ℂˣ) × 𝔰.G₁ ↦ cellChart 𝔰 𝔰.ϱ (c.1 𝔰.ϱ) := by
    -- At a nonzero entry of the top floor, `cellChart` is given by the formula for the boost.
    have chart_eq (c : ℂˣ) : cellChart 𝔰 𝔰.ϱ c =
        cellBoost 𝔰 (c / (min 1 ‖(c : ℂ)‖ : ℝ)) (one_le_norm_div_min c.ne_zero) :=
      dite_eq_left ⟨rfl, c.ne_zero⟩
    simp only [continuous_U_iff_matrix, chart_eq]
    fun_prop (disch := simp [ne_of_gt])
  -- The inverse partial products of `p` have norm at most L < L + 1, the size of `Γ`.
  have heads : ∀ᶠ c in nhds p, Γ.IsHead 𝔰.ϱ c := by
    refine (Set.finite_Iic 𝔰.ϱ).eventually_all.2 fun i hi ↦ ?_
    have norm_cont : ContinuousAt (fun c : ℕ → ℂˣ ↦ ‖((∏ a ∈ range i, c a)⁻¹ : ℂˣ).val‖) p := by
      fun_prop
    have p_lt : ‖((∏ a ∈ range i, p a)⁻¹ : ℂˣ).val‖ < (L + 1) ^ 1 := (hp i hi).trans_lt (by simp)
    exact norm_cont.eventually_le_const p_lt
  have J_cont :
      ContinuousOn (fun c ↦ besselOrbitalIntegral volume F
        (weylElem 𝔰.ϱ c * cellChart 𝔰 𝔰.ϱ (c 𝔰.ϱ)))
        {c | Γ.IsHead 𝔰.ϱ c} := by
    refine (PiLp.continuous_toLp ..).comp_continuousOn (continuousOn_pi.2 fun i ↦
      continuousOn_integral_of_compact_support (Γ.isCompact_hasMatrixSize (j := 60 * 𝔰.n ^ 2))
        ?_ fun c y hc y_large ↦ ?_)
    -- The integrand is jointly continuous in the list `c` and the point `y`.
    have hcoord : ∀ j : I, Continuous (fun v : EuclideanSpace ℂ I ↦ v.ofLp j) := fun j ↦ by fun_prop
    have hweyl : Continuous (fun q : ℕ → ℂˣ ↦ (weylElem 𝔰.ϱ q : 𝔰.G₁)) := by fun_prop
    have hG : Continuous (fun x : (ℕ → ℂˣ) × 𝔰.G₁ ↦
        ((weylElem 𝔰.ϱ x.1 : 𝔰.G₁) * cellChart 𝔰 𝔰.ϱ (x.1 𝔰.ϱ))⁻¹ * x.2) :=
      (continuous_inv.comp ((hweyl.comp continuous_fst).mul boost_cont)).mul continuous_snd
    have hA : Continuous (fun x : (ℕ → ℂˣ) × 𝔰.G₁ ↦ (F x.2).ofLp i.1) :=
      (hcoord i.1).comp (F.continuous_toFun.comp continuous_snd)
    have hB : Continuous (fun x : (ℕ → ℂˣ) × 𝔰.G₁ ↦
        (starRingEnd ℂ) ((F (((weylElem 𝔰.ϱ x.1 : 𝔰.G₁) * cellChart 𝔰 𝔰.ϱ (x.1 𝔰.ϱ))⁻¹ * x.2)).ofLp i.2)) :=
      continuous_star.comp ((hcoord i.2).comp (F.continuous_toFun.comp hG))
    exact (hA.mul hB).continuousOn
    -- Off the compact set one of the two values of `F` in the integrand is zero.
    have h_zero : F y = 0 ∨ F ((weylElem 𝔰.ϱ c * cellChart 𝔰 𝔰.ϱ (c 𝔰.ϱ))⁻¹ * y) = 0 := by
      by_contra! ⟨hy, hy'⟩
      exact y_large
        (Γ.hasMatrixSize_of_ne_zero hF.isCut_complexData hc cellChart_mem_floorGroup hy hy')
    rcases h_zero with h | h <;> rw [h] <;> simp
  -- `normalizedCellIntegral` is `besselOrbitalIntegral` times a continuous real factor.
  have factor_cont : ContinuousAt (fun q : ℕ → ℂˣ ↦
      √𝔰.openCellConst * √(‖(q 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / (card I : ℝ) *
        ∏ a ∈ range 𝔰.ϱ, ‖(q a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) p := by fun_prop
  exact .smul (M := ℝ) factor_cont (J_cont.continuousAt heads)

/-- The compact group U(κ), embedded in G₁ by `embedH`, acts on the values of a cut Bessel function
by unitary maps, so left translation by it keeps the inner products of these values. -/
lemma IsCutBessel.inner_embedH_mul (hF : IsCutBessel F rep ρ s b W f)
    (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x y : 𝔰.G₁) :
    ⟪F (embedH k * x), F (embedH k * y)⟫_ℂ = ⟪F x, F y⟫_ℂ := by
  simp [(hF.isBesselFunction .cut).map_unitary_mul, Unitary.map_mem,
    ContinuousLinearMap.inner_map_map_of_mem_unitary]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `F` be a cut Bessel function and let `p`, `q` have the same entry at index `ϱ`, `q ϱ = p ϱ`.
Let `σ` fix the hyperbolic basis vectors of floor below `ϱ`, with h(z, σ
z) = `realFrameGram σ 𝔰.top 𝔰.top` equal to `p ϱ`. Then the inner product of
`normalizedCellIntegral F p` and `normalizedCellIntegral F q` equals that of
`normalizedOrbitalIntegral σ F p` and `normalizedOrbitalIntegral σ F q`. -/
lemma IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry [Nonempty I]
    (hF : IsCutBessel F rep ρ s b W f) {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    {p q : ℕ → ℂˣ} (hp : realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ) (hq : q 𝔰.ϱ = p 𝔰.ϱ) :
    ⟪normalizedCellIntegral F p, normalizedCellIntegral F q⟫_ℂ =
      ⟪normalizedOrbitalIntegral σ F p, normalizedOrbitalIntegral σ F q⟫_ℂ := by
  by_cases! norm_p : ‖(p 𝔰.ϱ).val‖ ≤ 1
  · -- The normalising factor √(‖p ϱ‖ ^ 2 - 1) vanishes on both sides.
    simp [normalizedCellIntegral, norm_p, hF.k_eq, normalizedOrbitalIntegral, sqrt_eq_zero']
  obtain ⟨L, hL, head_p, head_q, -⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  obtain ⟨k, k', rfl⟩ : ∃ k k' : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      σ = embedH k * cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ) * embedH k' :=
    cartan_decomposition hσ hp norm_p
  -- Both sides have the same normalising factors and are double integrals.
  simp only [normalizedCellIntegral, normalizedOrbitalIntegral, hq, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, hσ, cellChart_mem_floorGroup,
    inner_besselOrbitalIntegral _ hF.isCut_complexData F.continuous_toFun head_p head_q]
  congr 2
  -- On the right-hand side, multiply both variables on the left by `k`, which commutes with the
  -- Weyl elements.
  have translate (r : ℕ → ℂˣ) (τ y : 𝔰.G₁) :
      (weylElem 𝔰.ϱ r * (embedH k * τ * embedH k'))⁻¹ * (embedH k * y) =
        embedH k'⁻¹ * ((weylElem 𝔰.ϱ r * τ)⁻¹ * y) := by
    simp [mul_assoc, weylElem_mul_left_comm, embedH_mem_floorGroup]
  nth_rw 2 [← integral_mul_left_eq_self _ (embedH k, embedH k)]
  simp only [Prod.fst_mul, Prod.snd_mul, translate, hF.inner_embedH_mul]

/-- The integrand `partialCorrelationProduct` above the top floor ϱ, for a cut Bessel function `F`,
the Weyl elements w_p, w_q = `weylElem ϱ p`, `weylElem ϱ q` and `σ` fixing the hyperbolic basis
vectors, is ⟪F y, F (y x)⟫ ⟪F (σ⁻¹ w_q⁻¹ y x), F (σ⁻¹ w_p⁻¹ y)⟫ at the position `x` and the point
`y`. -/
lemma IsCutBessel.partialCorrelationProduct_top_eq (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ)
    {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (x y : (𝔰.middleGram (1 : ℂ)).G) :
    hF.complexData.partialCorrelationProduct (𝔰.ϱ + 1) F x ((weylElem 𝔰.ϱ q)⁻¹ * weylElem 𝔰.ϱ p)
        (weylElem 𝔰.ϱ p * σ) y =
      ⟪F y, F (y * x)⟫_ℂ *
        ⟪F (σ⁻¹ * (weylElem 𝔰.ϱ q)⁻¹ * (y * x)), F (σ⁻¹ * (weylElem 𝔰.ϱ p)⁻¹ * y)⟫_ℂ := by
  -- The partial correlations are averages over U(κ) of inner products, which U(κ) keeps.
  have average_eq (d u v : (𝔰.middleGram (1 : ℂ)).G) :
      hF.complexData.partialCorrelation (𝔰.ϱ + 1) (frameCorrelation F d) u v =
        ∫ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪F (embedH k * u), F (d * (embedH k * v))⟫_ℂ := by
    simp (disch := fun_prop) [descConv, integral_map, partialCorrelation]
  simp only [partialCorrelationProduct, average_eq]
  simp [mul_assoc, hF.inner_embedH_mul, embedH_mem_floorGroup, weylElem_mul_left_comm, hσ]

/-- Descent on the top floor ϱ. Let `F` be a cut Bessel function, φ a measurable function on ℂ with
|φ| ≤ 1, and `p`, `q` lists of units. Let p_c and q_c be these lists with the entry at position ϱ
set to c (to 1 if c = 0), and let Φ(c) = φ(c) ⟪Ξ(p_c), Ξ(q_c)⟫, where Ξ =
`normalizedCellIntegral F`. Then Φ is Lebesgue integrable on ℂ, and its integral is `formConst`
times the form `floorForm` of floor ϱ at `p`, `q` with the weight x ↦ φ(h(z, x z)). -/
lemma IsCutBessel.descent_last_entry_of_norm_le_one [Nonempty I] (hF : IsCutBessel F rep ρ s b W f)
    (p q : ℕ → ℂˣ) {φ : ℂ → ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : ℂ, ‖φ c‖ ≤ 1) :
    let Φ (c : ℂ) : ℂ := φ c *
      ⟪normalizedCellIntegral F (update p 𝔰.ϱ (unitOrOne c)),
        normalizedCellIntegral F (update q 𝔰.ϱ (unitOrOne c))⟫_ℂ
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst *
      hF.complexData.floorForm 𝔰.ϱ p q F fun x : 𝔰.G₁ ↦ φ (realFrameGram x 𝔰.top 𝔰.top) := by
  -- Apply `integrable_and_integral_succ_eq_mul_floorForm` with the chart `cellChart` and the
  -- density `cellDensity`; it remains to identify the integrand at each unit `z`.
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩,
    measure_eq : hF.complexData.groupMeasure = hF.haarRatio • volume, -⟩ :=
      hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  obtain ⟨L, hL, head_p, head_q, -⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  have density_lt_top : ∀ᵐ c : ℂ, cellDensity 𝔰 𝔰.ϱ c < ∞ := by simp [cellDensity]
  have floor_eq : hF.complexData.floorMeasure (𝔰.top : ℕ) =
      (volume.withDensity (cellDensity 𝔰 𝔰.ϱ)).map (fun c : ℂ ↦ (cellChart 𝔰 𝔰.ϱ c)⁻¹) ∗ₘ
        hF.complexData.measureH :=
    (ite_eq_right (by simp)).trans (ite_eq_left rfl)
  have support_H : ∀ᵐ h ∂hF.complexData.measureH,
      h ∈ partialUnitriangularGroup (𝔰.top + 1) ⊓ floorGroup 𝔰.top :=
    hF.complexData.ae_measureH_mem_besselH.mono partialUnitriangularGroup_inf_floorGroup_last.ge
  refine integrable_and_integral_succ_eq_mul_floorForm hF.gauge hF.isCut_complexData 𝔰.top hφ hφ_le
    (hF.lintegral_formMajorant_ne_top le_rfl) support_H density_lt_top floor_eq
    (Place.ae_isUnit.mono ?_)
  rintro _ ⟨z, rfl⟩
  by_cases! norm_z : ‖z.val‖ ≤ 1
  · -- Both the normalising factor and the density vanish.
    simp [normalizedCellIntegral, norm_z, hF.k_eq, normalizedOrbitalIntegral, cellDensity,
      sqrt_eq_zero']
  -- On the right both measures are `groupMeasure`, which is `haarRatio` times `volume`.
  have top_stack :
      (hF.complexData.measureH ∗ₘ hF.complexData.floorMeasure (𝔰.top : ℕ)) ∗ₘ
        hF.complexData.partialGroupMeasure 0 (𝔰.top : ℕ) = hF.complexData.groupMeasure := by
    rw [show (𝔰.top : ℕ) = 𝔰.ϱ from rfl, ← partialGroupMeasure_top]
    simp [descConv_add]
  rw [top_stack, measure_eq]
  -- The Gram form is a double integral for `volume`; substitute (y, y x).
  let σ : (𝔰.middleGram (1 : ℂ)).G := cellChart 𝔰 𝔰.ϱ z
  have integral_eq :
      ∫ y : (𝔰.middleGram (1 : ℂ)).G × (𝔰.middleGram (1 : ℂ)).G, ⟪F y.1, F y.2⟫_ℂ *
          ⟪F (σ⁻¹ * (weylElem 𝔰.ϱ q)⁻¹ * y.2), F (σ⁻¹ * (weylElem 𝔰.ϱ p)⁻¹ * y.1)⟫_ℂ
          ∂volume.prod volume =
        ∫ y : (𝔰.middleGram (1 : ℂ)).G × (𝔰.middleGram (1 : ℂ)).G,
          hF.complexData.partialCorrelationProduct (𝔰.ϱ + 1) F y.1
            ((weylElem 𝔰.ϱ q)⁻¹ * weylElem 𝔰.ϱ p)
            (weylElem 𝔰.ϱ p * σ) y.2 ∂volume.prod volume := by
    rw [← (measurePreserving_prod_mul_swap ..).hasLaw.integral_comp (by fun_prop)]
    simp only [σ, hF.partialCorrelationProduct_top_eq p q cellChart_mem_floorGroup, comp_def]
  -- The constants agree: `haarRatio` cancels against `formConst`, and `Shape.openCellConst` is
  -- the constant of `cellDensity` times the ratio of volumes in `formConst`.
  let N (r : ℕ → ℂˣ) : ℝ := √𝔰.openCellConst * √(‖z.val‖ ^ 2 - 1) ^ (𝔰.k - 1) / card I *
    ∏ a ∈ range 𝔰.ϱ, ‖(update r 𝔰.ϱ z a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))
  have const_eq : N q * N p = hF.formConst * ((hF.complexData.headDensity 𝔰.ϱ p q).toReal *
      (cellDensity 𝔰 𝔰.ϱ z).toReal * (hF.haarRatio.toReal * hF.haarRatio.toReal)) := by
    have density_eq : (cellDensity 𝔰 𝔰.ϱ z).toReal =
        2 * π ^ 𝔰.k / (𝔰.k - 1).factorial * max (‖z.val‖ ^ 2 - 1) 0 ^ (𝔰.k - 1) := by
      rw [cellDensity, ite_eq_right (lt_irrefl _), toReal_ofReal (by positivity), posPart_def]
    rw [density_eq]
    simp [N, headDensity, prod_range, ne_of_lt, ← toReal_rpow, ← one_div, ← sqrt_eq_rpow, mul_pow,
      prod_mul_distrib]
    grind [formConst, toReal_ne_zero, Shape.openCellConst, 𝔰.openCellConst_pos, pow_right_comm]
  -- Both sides are φ z times the constant times the integral.
  simp [normalizedCellIntegral, inner_besselOrbitalIntegral _ hF.isCut_complexData
    F.continuous_toFun head_p
      head_q, prod_smul_left, prod_smul_right,
    realFrameGram_cellChart norm_z, mul_left_comm _ (φ _), ← mul_assoc _ _ (integral ..),
    normalizedOrbitalIntegral, cellChart_mem_floorGroup, weylRatio]
  rw [integral_eq]
  congr 2
  exact_mod_cast const_eq

/-- Descent on the top floor for the character `wave c = exp (c - c̄)`. Give `p` and `q` the common
entry c at position ϱ. The integral over c of `wave (ξ c)` times the Gram form of
`normalizedCellIntegral` converges. It is `formConst` times the form of floor ϱ with the weight
x ↦ `wave` (ξ h(z, x z)). -/
lemma IsCutBessel.integrable_and_integral_wave_mul_inner_normalizedCellIntegral [Nonempty I]
    (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let Φ (c : ℂ) : ℂ := wave (ξ * c) *
      ⟪normalizedCellIntegral F (update p 𝔰.ϱ (unitOrOne c)),
        normalizedCellIntegral F (update q 𝔰.ϱ (unitOrOne c))⟫_ℂ
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst *
      hF.complexData.floorForm 𝔰.ϱ p q F fun x : 𝔰.G₁ ↦ wave (ξ * realFrameGram x 𝔰.top 𝔰.top) :=
  hF.descent_last_entry_of_norm_le_one p q (φ := fun c ↦ wave (ξ * c)) (by fun_prop [wave])
    fun c ↦ (norm_wave (ξ * c)).le

/-- The matrix coefficient `⟪A, R(x) B⟫` in `L²(𝖴∖G₁)`, where `R(x)` is right translation, 𝖴 is the
unipotent group `besselU` and `besselQuotMeasure` computes integrals over `𝖴∖G₁`. -/
noncomputable def quotientPairing (A B : 𝔰.G₁ → EuclideanSpace ℂ I) (x : 𝔰.G₁) : ℂ :=
  ∫ y, ⟪A y, B (y * x)⟫_ℂ ∂besselQuotMeasure

/-- Cauchy–Schwarz on `𝖴∖G₁`; right translation keeps the norm of a Bessel function. Let `A` be
strongly measurable, `B` a Bessel function of type `rep`, and `x` in `G₁`. For `besselQuotMeasure`,
the square of the integral of ‖⟪A y, B (y x)⟫‖ is at most the product of the integrals of ‖A y‖² and
‖B y‖². -/
lemma sq_lintegral_enorm_inner_le {A B : 𝔰.G₁ → EuclideanSpace ℂ I} (hA : StronglyMeasurable A)
    (hB : IsBesselFunction rep B) (x : 𝔰.G₁) :
    (∫⁻ y, ‖⟪A y, B (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure) ^ 2 ≤
      (∫⁻ y, ‖A y‖ₑ ^ 2 ∂besselQuotMeasure) * ∫⁻ y, ‖B y‖ₑ ^ 2 ∂besselQuotMeasure := by
  have hB_meas : StronglyMeasurable B := hB.stronglyMeasurable
  have h_inv (u : (𝔰.middleGram (1 : ℂ)).besselU) (y : 𝔰.G₁) :
      ‖B (u • y)‖ₑ ^ 2 = ‖B y‖ₑ ^ 2 := by
    rw [Subgroup.smul_def, smul_eq_mul,
      hB.enorm_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU u.2)]
  have h_translate : ∫⁻ y, ‖B (y * x)‖ₑ ^ 2 ∂besselQuotMeasure =
      ∫⁻ y, ‖B y‖ₑ ^ 2 ∂besselQuotMeasure :=
    (identDistrib_orbitMeasure_mul_right (F := fun y ↦ ‖B y‖ₑ ^ 2) x h_inv).lintegral_eq
  rw [← h_translate]
  refine sq_lintegral_le (by fun_prop) (by fun_prop) fun y ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left' (coe_mono (nnnorm_inner_le_nnnorm ..)) 2

/-!
## The mass on the bottom floor, decay, and the local bounds
-/

/-- The difference of two Bessel functions of the same type `rep` is a Bessel function. -/
lemma isBesselFunction_sub {A B : 𝔰.G₁ → EuclideanSpace ℂ I} (hA : IsBesselFunction rep A)
    (hB : IsBesselFunction rep B) : IsBesselFunction rep fun y : 𝔰.G₁ ↦ A y - B y where
  stronglyMeasurable := hA.stronglyMeasurable.sub hB.stronglyMeasurable
  bounded := by
    obtain ⟨a, A_le⟩ := hA.bounded
    obtain ⟨c, B_le⟩ := hB.bounded
    exact ⟨a + c, fun y ↦ norm_sub_le_of_le (A_le y) (B_le y)⟩
  map_unipotent_mul u hu y := by
    rw [hA.map_unipotent_mul u hu, hB.map_unipotent_mul u hu, smul_sub]
  map_unitary_mul h y := by rw [hA.map_unitary_mul, hB.map_unitary_mul, map_sub]

/-- Let `F` be the cut of the Bessel function `W` with base `b` and degree `f`, so that their L²
distance is at most `b ^ (-r ^ 3 f) √(card I)`. Replacing `F` by `W` changes the matrix coefficient
`quotientPairing` by at most `2 b ^ (-r ^ 3 f) card I` at every position `x`. -/
lemma IsCutBessel.enorm_quotientPairing_sub_le (hF : IsCutBessel F rep ρ s b W f) (x : 𝔰.G₁) :
    ‖quotientPairing F F x - quotientPairing W W x‖ₑ ≤
      2 * (.ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) * card I) := by
  -- The difference is `⟪F - W, R(x) F⟫ + ⟪W, R(x) (F - W)⟫`.
  have hF_bes : IsBesselFunction rep F := hF.isBesselFunction .cut
  have hW_bes : IsBesselFunction rep W := hF.isBesselFunction .full
  have h_sub_bes : IsBesselFunction rep fun y ↦ F y - W y := isBesselFunction_sub hF_bes hW_bes
  set ε : ℝ≥0∞ := .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f))
  have F_norm : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_cut_le
  have W_norm : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_full_eq.le
  have sub_norm : ∫⁻ y, ‖F y - W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ ε ^ 2 * card I :=
    hF.lintegral_sq_sub_le
  have integrable {B : C(𝔰.G₁, EuclideanSpace ℂ I)} (hB : IsBesselFunction rep B)
      (B_norm : ∫⁻ y, ‖B y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I) :
      Integrable (fun y ↦ ⟪B y, B (y * x)⟫_ℂ) besselQuotMeasure := by
    have L1_le : ∫⁻ y, ‖⟪B y, B (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure ≤ card I := by
      grw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
        sq_lintegral_enorm_inner_le hB.stronglyMeasurable hB, B_norm, sq]
    exact ⟨by fun_prop, L1_le.trans_lt (natCast_lt_top (card I))⟩
  have first_le : ∫⁻ y, ‖⟪F y - W y, F (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure ≤ ε * card I := by
    grw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      sq_lintegral_enorm_inner_le h_sub_bes.stronglyMeasurable hF_bes, sub_norm, F_norm]
    exact le_of_eq (by ring)
  have second_le : ∫⁻ y, ‖⟪W y, F (y * x) - W (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure ≤ ε * card I := by
    grw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      sq_lintegral_enorm_inner_le hW_bes.stronglyMeasurable h_sub_bes, sub_norm, W_norm]
    exact le_of_eq (by ring)
  calc
    _ = ‖∫ y, ⟪F y - W y, F (y * x)⟫_ℂ + ⟪W y, F (y * x) - W (y * x)⟫_ℂ ∂besselQuotMeasure‖ₑ := by
      simp_rw [inner_sub_left, inner_sub_right, sub_add_sub_cancel]
      rw [integral_sub (integrable hF_bes F_norm) (integrable hW_bes W_norm), quotientPairing,
        quotientPairing]
    _ ≤ ∫⁻ y, ‖⟪F y - W y, F (y * x)⟫_ℂ‖ₑ + ‖⟪W y, F (y * x) - W (y * x)⟫_ℂ‖ₑ
        ∂besselQuotMeasure :=
      (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y ↦ enorm_add_le _ _)
    _ ≤ 2 * (ε * card I) := by grw [lintegral_add_left (by fun_prop), first_le, second_le, two_mul]

/-- For a cut Bessel function `F` and `x` in G₁, the number `formIntegrandL1Norm` that bounds the
form of floor `0` with weight `1` at the position `x` is λ² |∫_{𝖴∖G₁} ⟪F(y), F(y x)⟫ dy|². The
integral is the matrix coefficient `quotientPairing F F x`, and λ = `haarRatio` is the ratio of the
measure of the place datum to the Haar measure of G₁. The value does not depend on the lists `p`,
`q`. -/
lemma IsCutBessel.formIntegrandL1Norm_zero_eq (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ)
    (x : 𝔰.G₁) :
    hF.complexData.formIntegrandL1Norm 0 p q F x 1 = hF.haarRatio ^ 2 * ‖quotientPairing F F x‖ₑ ^
      2 := by
  obtain ⟨⟨-, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -, h_unfold, -⟩ :=
    hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  let c (y : 𝔰.G₁) : ℂ := ⟪F y, F (y * x)⟫_ℂ
  have c_meas : Measurable c := by fun_prop
  have c_inv (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) : c (u * y) = c y := by
    simp only [c, mul_assoc u, (hF.isBesselFunction .cut).map_unipotent_mul u hu, inner_smul_left,
      inner_smul_right]
    simp [← mul_assoc, Complex.mul_conj']
  -- The integrand `c` is left invariant under `𝖴`, so its law for the floors is `hF.haarRatio`
  -- times its law on the quotient.
  have h_law : (hF.complexData.quotientMeasureFrom 0).map c = hF.haarRatio • besselQuotMeasure.map
    c := by
    refine ext_of_lintegral _ fun g hg ↦ ?_
    have g_inv : besselU.FixesLeft fun y : 𝔰.G₁ ↦ g (c y) := fun u hu y ↦ congrArg g (c_inv u hu y)
    rw [lintegral_smul_measure, lintegral_map hg c_meas, lintegral_map hg c_meas]
    exact h_unfold (fun y ↦ g (c y)) (hg.comp c_meas) g_inv
  have h_pairing : hF.complexData.partialCorrelation 0 (frameCorrelation F 1) 1 x =
      hF.haarRatio.toReal • quotientPairing F F x :=
    calc
      _ = ∫ y, c y ∂hF.complexData.quotientMeasureFrom 0 := by simp [c, partialCorrelation]
      _ = ∫ z, z ∂(hF.complexData.quotientMeasureFrom 0).map c :=
        (integral_map c_meas.aemeasurable aestronglyMeasurable_id).symm
      _ = hF.haarRatio.toReal • ∫ z, z ∂besselQuotMeasure.map c := by
        rw [h_law, integral_smul_measure]
      _ = _ := by
        rw [integral_map (f := fun z ↦ z) c_meas.aemeasurable aestronglyMeasurable_id,
          quotientPairing]
  -- At floor `0` the Weyl elements are trivial, so the two factors of the integrand are conjugate.
  have h_square : hF.complexData.formIntegrandL1Norm 0 p q F x 1 =
      ‖hF.complexData.partialCorrelation 0 (frameCorrelation F 1) 1 x‖ₑ ^ 2 := by
    simp [formIntegrandL1Norm, descConv, ← partialCorrelationProduct_eq hF.gauge
      hF.isCut_complexData,
      partialCorrelationProduct, sq, weylRatio]
  rw [h_square, h_pairing, enorm_smul, mul_pow, Real.enorm_of_nonneg toReal_nonneg,
    ofReal_toReal ratio_ne_top]

/-- Minkowski's inequality in `L²`: if `g` and `h` have `L²` norms at most `α` and `β`, then `g + h`
has `L²` norm at most `α + β`. -/
lemma lintegral_add_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {g h : X → ℝ≥0∞}
    {α β : ℝ≥0∞} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hα : ∫⁻ x : X, g x ^ 2 ∂μ ≤ α ^ 2) (hβ : ∫⁻ x : X, h x ^ 2 ∂μ ≤ β ^ 2) :
    ∫⁻ x : X, (g x + h x) ^ 2 ∂μ ≤ (α + β) ^ 2 := by
  have root_le_iff {a c : ℝ≥0∞} : a ^ (1 / 2 : ℝ) ≤ c ↔ a ≤ c ^ 2 := by
    rw [one_div, rpow_inv_le_iff two_pos, ENNReal.rpow_two]
  have minkowski : (∫⁻ x, (g x + h x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.rpow_two, Pi.add_apply] using lintegral_Lp_add_le hg hh one_le_two
  exact root_le_iff.1 (minkowski.trans (add_le_add (root_le_iff.2 hα) (root_le_iff.2 hβ)))

/-- The box radius `ρ = b ^ (6 n + 2)` of a cut Bessel function is at most `b ^ (7 n)`. -/
lemma IsCutBessel.rho_le_pow (hF : IsCutBessel F rep ρ s b W f) : ρ ≤ b ^ (7 * 𝔰.n) := by
  have two_le_n : 2 ≤ 𝔰.n := Nat.succ_le_succ (le_trans (by norm_num) hF.ten_pow_le_varrho)
  rw [hF.rho_eq]
  exact pow_le_pow_right₀ (one_le_two.trans hF.two_le_b) (by lia)

/-- For a cut Bessel function `F` (`IsCutBessel F rep ρ s b W f`), the rank `𝔰.r` = 2ϱ + k + 1 of G₁
equals `s + 5 * 𝔰.n + 5`. This follows from `k = s + 3 n + 6`. -/
lemma IsCutBessel.r_eq_add (hF : IsCutBessel F rep ρ s b W f) : 𝔰.r = s + 5 * 𝔰.n + 5 := by
  rw [show 𝔰.r = 𝔰.ϱ + (𝔰.k + 1 + 𝔰.ϱ) by simp, hF.k_eq]
  lia

/-- Let `F` be a cut Bessel function (`IsCutBessel`) with box radius `ρ` and base `b`. Let
n = ϱ + 1, where ϱ is the number of hyperbolic planes of `𝔰`, and let r be the rank of G₁. If `x`
lies in the position ball at the scale `T = b ^ (6 r) * ρ ^ (11 n)`, that is, the entries of `x - 1`
have modulus at most `T ^ (99 n)`, then the matrix of `x` has operator norm at most
`b ^ (700 n r)`. -/
lemma IsCutBessel.norm_le_of_mem_positionBall (hF : IsCutBessel F rep ρ s b W f) {x : 𝔰.G₁}
    (hx : x ∈ positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))) :
    ‖(x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ b ^ (700 * 𝔰.n * 𝔰.r) := by
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have ρ_le : ρ ≤ b ^ (7 * 𝔰.n) := hF.rho_le_pow
  let X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := x
  let R : ℝ := (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n)) ^ (99 * 𝔰.n)
  have one_le_R : 1 ≤ R :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_b) (one_le_pow₀ one_le_ρ))
  have h_entries : ‖X - 1‖ ≤ 𝔰.r * 𝔰.r * R := l2_opNorm_le_of_apply hx
  have rank_sq_le : (𝔰.r : ℝ) * 𝔰.r + 1 ≤ ρ ^ 2 := by
    nlinarith [hF.eight_mul_r_le_rho, hF.four_le, Nat.cast_nonneg (α := ℝ) 𝔰.r]
  have cube_le : 10 ^ 9 * 𝔰.n ^ 3 ≤ 𝔰.r := hF.mul_cube_lt_s.le.trans (by grind [hF.r_eq_add])
  calc ‖X‖ ≤ ‖X - 1‖ + 1 := by simpa using norm_add_le (X - 1) 1
    _ ≤ (𝔰.r * 𝔰.r + 1) * R := by linarith
    _ ≤ ρ ^ 2 * R := by gcongr
    _ ≤ (b ^ (7 * 𝔰.n)) ^ 2 * (b ^ (6 * 𝔰.r) * (b ^ (7 * 𝔰.n)) ^ (11 * 𝔰.n)) ^ (99 * 𝔰.n) := by
      unfold R
      gcongr
    _ ≤ b ^ (700 * 𝔰.n * 𝔰.r) := by
      simp only [← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ one_le_b ?_
      -- Exponents: `14 n + 7623 n ^ 3 ≤ 106 n r`, as `10 ^ 9 n ^ 3 ≤ r`.
      have one_le_n : 1 ≤ 𝔰.n := Nat.succ_pos _
      generalize 𝔰.n = n, 𝔰.r = r at *
      -- `10 ^ 9 n ^ 3 ≤ r` and `1 ≤ n` give `14 n + 7623 n ^ 3 ≤ 106 n r` through `n ^ 4`.
      have hn4 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right one_le_n (by decide : 1 ≤ 4)
      have hn34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right one_le_n (by decide)
      have hq : 10 ^ 9 * n ^ 4 ≤ n * r := by
        calc 10 ^ 9 * n ^ 4 = n * (10 ^ 9 * n ^ 3) := by ring
          _ ≤ n * r := Nat.mul_le_mul_left n cube_le
      nlinarith only [hn4, hn34, hq]

/-- For `2 ≤ b`, `n, r ≥ 1` and `f ≥ 4000 n`, the square of the error `2 b ^ (-r ^ 3 f)` times the
volume bound `T ^ (9 r²) b ^ (99 r²)` at the radius `T = b ^ (700 n r)` is at most `b ^ (-24)`. -/
lemma sq_error_mul_ballBound_le {n r : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h_degree : 4000 * n ≤ f) :
    (2 * b⁻¹ ^ (r ^ 3 * f)) ^ 2 * ((b ^ (700 * n * r)) ^ (9 * r ^ 2) * b ^ (99 * r ^ 2)) ≤
      (b⁻¹ ^ 12) ^ 2 := by
  have one_le_b : 1 ≤ b := one_le_two.trans hb
  let E : ℕ := 2 + 6300 * n * r ^ 3 + 99 * r ^ 2
  have exponent_le : E + 24 ≤ 2 * (r ^ 3 * f) := by
    have sq_le_cube : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right hr (by lia)
    have one_le_cube : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
    have cube_le : r ^ 3 ≤ r ^ 3 * n := Nat.le_mul_of_pos_right _ hn
    have degree_le : r ^ 3 * (4000 * n) ≤ r ^ 3 * f := Nat.mul_le_mul_left _ h_degree
    lia
  calc
    _ ≤ (b * b⁻¹ ^ (r ^ 3 * f)) ^ 2 * ((b ^ (700 * n * r)) ^ (9 * r ^ 2) * b ^ (99 * r ^ 2)) := by
      gcongr
    _ = b ^ E / b ^ (2 * (r ^ 3 * f)) := by ring
    _ ≤ b ^ E / b ^ (E + 24) := by gcongr
    _ = (b⁻¹ ^ 12) ^ 2 := by field

/-- Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and `deg > 0`. Suppose that the matrix
coefficient `quotientPairing W W` has squared `L²` norm at most `(card I) ^ 2 / deg`, and that the
ball of radius `T ≥ 1` in G₁ has volume at most `T ^ (9 r²) b ^ (99 r²) / deg`. Then on the position
ball at the scale `b ^ (6 r) * ρ ^ (11 n)` the matrix coefficient of `F` has squared `L²` norm at
most `(1 + b⁻¹ ^ 12) ^ 2 (card I) ^ 2 / deg`. -/
lemma IsCutBessel.setLIntegral_quotientPairing_sq_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) :
    ∫⁻ x : 𝔰.G₁ in positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n)),
        ‖quotientPairing F F x‖ₑ ^ 2 ≤
      .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2 := by
  -- Compare with the coefficient of `W`, which has norm at most `card I / √deg`; the difference is
  -- small at every position of a set of bounded volume.
  have hb : 2 ≤ b := hF.two_le_b
  have one_le_b : 1 ≤ b := one_le_two.trans hb
  set C : Set 𝔰.G₁ := positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))
  let ε : ℝ≥0∞ := .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f))
  let α : ℝ≥0∞ := .ofReal √deg⁻¹ * card I
  have α_sq : α ^ 2 = .ofReal deg⁻¹ * card I ^ 2 := by
    rw [mul_pow, ← ofReal_pow (sqrt_nonneg _), sq_sqrt (by positivity)]
  have h_meas : StronglyMeasurable (quotientPairing W W) := .integral_prod_right (by fun_prop)
  have h_schur : ∫⁻ x in C, ‖quotientPairing W W x‖ₑ ^ 2 ≤ α ^ 2 := by
    grw [setLIntegral_le_lintegral, h_coeff, α_sq]
  let T : ℝ := b ^ (700 * 𝔰.n * 𝔰.r)
  let V : ℝ := T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)
  have h_volume : volume C ≤ .ofReal deg⁻¹ * .ofReal V := by
    grw [← h_ball T (one_le_pow₀ one_le_b), ← mul_assoc, ← ofReal_mul (by positivity),
      inv_mul_cancel₀ deg_pos.ne', ofReal_one, one_mul]
    exact measure_mono fun x hx ↦ hF.norm_le_of_mem_positionBall hx
  have h_small : (2 * ε) ^ 2 * .ofReal V ≤ .ofReal (b⁻¹ ^ 12) ^ 2 := by
    have one_le_r : 1 ≤ 𝔰.r := Fintype.card_pos
    grw [← ofReal_pow (by positivity), ← sq_error_mul_ballBound_le hb (by lia) one_le_r h_degree,
      ofReal_mul (sq_nonneg _), ofReal_pow (by positivity) 2, ofReal_mul zero_le_two, ofReal_ofNat]
  have h_change : ∫⁻ _ in C, (2 * (ε * card I)) ^ 2 ≤ (.ofReal (b⁻¹ ^ 12) * α) ^ 2 :=
    calc _ ≤ (2 * (ε * card I)) ^ 2 * (.ofReal deg⁻¹ * .ofReal V) := by
          grw [setLIntegral_const, h_volume]
      _ = (2 * ε) ^ 2 * .ofReal V * α ^ 2 := by
          rw [α_sq]
          ring
      _ ≤ (.ofReal (b⁻¹ ^ 12) * α) ^ 2 := by grw [h_small, ← mul_pow]
  calc
    _ ≤ ∫⁻ x in C, (‖quotientPairing W W x‖ₑ + 2 * (ε * card I)) ^ 2 := by
      refine lintegral_mono fun x ↦ pow_le_pow_left' ?_ 2
      grw [← hF.enorm_quotientPairing_sub_le x, ← enorm_add_le, add_sub_cancel]
    _ ≤ (α + .ofReal (b⁻¹ ^ 12) * α) ^ 2 :=
      lintegral_add_sq_le (by fun_prop) aemeasurable_const h_schur h_change
    _ = (1 + .ofReal (b⁻¹ ^ 12)) ^ 2 * (.ofReal deg⁻¹ * card I ^ 2) := by
      rw [← one_add_mul, mul_pow, α_sq]
    _ = .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2 := by
      rw [div_eq_mul_inv, ofReal_mul (sq_nonneg _), ofReal_pow (by positivity) 2,
        ofReal_add zero_le_one (by positivity), ofReal_one, mul_assoc]

/-- Let `ρ`, `s`, `b` be the sizes of a cut Bessel function, Θ = `scaledVolumeRatio` the constant of
the local bounds, `deg * Θ ≤ b ^ (4 r²)` and `t = b ^ (6 r)`. Then
`Θ ρ ^ (10⁹ n⁴) ρ ^ (24 k) t ^ (10⁸ n⁴) / t ^ s`, which bounds the contribution of the remote
positions, is at most `b⁻¹ ^ 12 / deg`. -/
lemma IsCutBessel.scaledVolumeRatio_mul_pow_div_pow_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg) (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2)) :
    𝔰.scaledVolumeRatio * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
      (b ^ (6 * 𝔰.r)) ^ (10 ^ 8 * 𝔰.n ^ 4) / (b ^ (6 * 𝔰.r)) ^ s ≤ b⁻¹ ^ 12 / deg := by
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have ρ_nonneg : 0 ≤ ρ := by linarith [hF.four_le]
  have ρ_le : ρ ≤ b ^ (7 * 𝔰.n) := hF.rho_le_pow
  have const_le : 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2) / deg := (le_div_iff₀' deg_pos).2 deg_le
  let E : ℕ := 4 * 𝔰.r ^ 2 + 7 * 𝔰.n * (10 ^ 9 * 𝔰.n ^ 4) + 7 * 𝔰.n * (24 * 𝔰.k) +
    6 * 𝔰.r * (10 ^ 8 * 𝔰.n ^ 4)
  have exponent_le : E + 12 ≤ 6 * 𝔰.r * s := by
    -- Use `r = s + 5 n + 5`, `k = s + 3 n + 6` and `10 ^ 10 n ^ 4 ≤ s`.
    simp only [E, hF.r_eq_add, hF.k_eq]
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = 10 ^ 10 * 𝔰.n ^ 4 + d := exists_add_of_le hF.mul_pow_four_le_s
    lia
  calc
    _ ≤ b ^ (4 * 𝔰.r ^ 2) / deg * (b ^ (7 * 𝔰.n)) ^ (10 ^ 9 * 𝔰.n ^ 4) *
        (b ^ (7 * 𝔰.n)) ^ (24 * 𝔰.k) * (b ^ (6 * 𝔰.r)) ^ (10 ^ 8 * 𝔰.n ^ 4) /
          (b ^ (6 * 𝔰.r)) ^ s := by gcongr
    _ = b ^ E / b ^ (6 * 𝔰.r * s) / deg := by
      simp only [E, pow_add, pow_mul b (7 * 𝔰.n), pow_mul b (6 * 𝔰.r), div_eq_mul_inv]
      ac_rfl
    _ ≤ b ^ E / b ^ (E + 12) / deg := by gcongr
    _ = b⁻¹ ^ 12 / deg := by field

variable [Nonempty I]

/-- For `2 ≤ b`, the sum of the bounds `(1 + b⁻¹ ^ 12) ^ 2` for the positions in the position ball
and `b⁻¹ ^ 12` for the remote positions is at most `1 + b⁻¹ ^ 10`. -/
lemma one_add_inv_pow_twelve_sq_add_le (hb : 2 ≤ b) :
    (1 + b⁻¹ ^ 12) ^ 2 + b⁻¹ ^ 12 ≤ 1 + b⁻¹ ^ 10 := by
  have inv_le : b⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hb
  have pow_le_one : b⁻¹ ^ 12 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  calc (1 + b⁻¹ ^ 12) ^ 2 + b⁻¹ ^ 12 = 1 + (3 + b⁻¹ ^ 12) * b⁻¹ ^ 2 * b⁻¹ ^ 10 := by ring
    _ ≤ 1 + (3 + 1) * 2⁻¹ ^ 2 * b⁻¹ ^ 10 := by gcongr
    _ = 1 + b⁻¹ ^ 10 := by ring

/-- The normalising constant `formConst` = vol U(k) / vol U(r) / (λ · card I)², times
(λ · card I)², is vol U(k) / vol U(r). Its product with the ratio λ = `haarRatio` of the Haar
measures is at most `1`. -/
lemma IsCutBessel.enorm_formConst_mul_le_one (hF : IsCutBessel F rep ρ s b W f) :
    ‖(hF.formConst : ℂ)‖ₑ * hF.haarRatio * (hF.haarRatio * card I) ^ 2 ≤ 1 := by
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -, -,
    ratio_le : .ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1⟩ :=
      hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  simpa [← toReal_le_toReal, field, formConst, mul_eq_top, le_of_lt, ratio_ne_zero,
    ratio_ne_top, abs_of_pos] using ratio_le

/-- The mass at a real place. Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and `deg > 0`.
Suppose that the matrix coefficient `quotientPairing W W` has squared `L²` norm at most
`(card I) ^ 2 / deg`, that `deg * scaledVolumeRatio ≤ b ^ (4 r²)`, and that the ball of radius
`T ≥ 1` in G₁ has volume at most `T ^ (9 r²) b ^ (99 r²) / deg`. Then the form `floorForm 0` of
floor `0` with weight `1`, times the normalising constant `formConst`, has modulus at most
`(1 + b⁻¹ ^ 10) / deg` for all lists `p`, `q`. -/
lemma IsCutBessel.norm_floorForm_zero_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2))
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) (p q : ℕ → ℂˣ) :
    ‖hF.formConst * hF.complexData.floorForm 0 p q F 1‖ ≤ (1 + b⁻¹ ^ 10) / deg := by
  -- Split the positions at the scale `b ^ (6 r) * ρ ^ (11 n)` into those in the position ball and
  -- remote ones.
  have hb : 2 ≤ b := hF.two_le_b
  let C : Set 𝔰.G₁ := positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))
  let μ : Measure 𝔰.G₁ := hF.complexData.groupMeasure
  let c : ℝ≥0∞ := ‖(hF.formConst : ℂ)‖ₑ
  let Φ (x : 𝔰.G₁) : ℝ≥0∞ := hF.complexData.formIntegrandL1Norm 0 p q F x 1
  have close_le : c * ∫⁻ x in C, Φ x ∂μ ≤ .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) := by
    obtain ⟨⟨-, ratio_ne_top : hF.haarRatio ≠ ∞⟩, μ_eq : μ = hF.haarRatio • volume, -⟩ :=
      hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
    calc
      _ = c * (hF.haarRatio * (hF.haarRatio ^ 2 * ∫⁻ x in C, ‖quotientPairing F F x‖ₑ ^ 2)) := by
          simp only [Φ, hF.formIntegrandL1Norm_zero_eq]
          rw [μ_eq, setLIntegral_smul_measure, lintegral_const_mul' _ _ (pow_ne_top ratio_ne_top),
            smul_eq_mul]
      _ ≤ c * (hF.haarRatio * (hF.haarRatio ^ 2 *
            (.ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2))) := by
          grw [hF.setLIntegral_quotientPairing_sq_le deg_pos h_coeff h_ball h_degree]
      _ = c * hF.haarRatio * (hF.haarRatio * card I) ^ 2 *
            .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) := by ring
      _ ≤ .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) := by grw [hF.enorm_formConst_mul_le_one, one_mul]
  -- At floor `0` every list is a head, and `headDensity` is an empty product.
  have density_eq : hF.complexData.headDensity 0 p q = 1 := by rw [headDensity, prod_range_zero]
  have remote_le : c * ∫⁻ x in Cᶜ, Φ x ∂μ ≤ .ofReal (b⁻¹ ^ 12 / deg) := by
    have head (l : ℕ → ℂˣ) : hF.gauge.IsHead 0 l := by simp [Size.IsHead, Size.zero_one_mem_ofSize]
    have Φ_le (x : 𝔰.G₁) : Φ x ≤ hF.complexData.formMajorant 0 p q F x :=
      hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant (by simp)
    have one_le_scale : 1 ≤ b ^ (6 * 𝔰.r) := one_le_pow₀ (one_le_two.trans hb)
    calc
      _ ≤ c * (hF.complexData.headDensity 0 p q *
            ∫⁻ x in Cᶜ, hF.complexData.formMajorant 0 p q F x ∂μ) := by
          grw [density_eq, one_mul, lintegral_mono Φ_le]
      _ ≤ .ofReal (b⁻¹ ^ 12 / deg) :=
          (hF.formConst_mul_setLIntegral_compl_positionBall_le zero_le (head p) (head q)
            one_le_scale).trans
            (ofReal_le_ofReal (hF.scaledVolumeRatio_mul_pow_div_pow_le deg_pos deg_le))
  rw [← ofReal_le_ofReal_iff (by positivity)]
  calc
    _ = c * ‖hF.complexData.floorForm 0 p q F 1‖ₑ := by rw [ofReal_norm, enorm_mul]
    _ ≤ c * ∫⁻ x, Φ x ∂μ := by grw [enorm_floorForm_le, density_eq, one_mul]
    _ = c * ∫⁻ x in C, Φ x ∂μ + c * ∫⁻ x in Cᶜ, Φ x ∂μ := by
      rw [← mul_add, lintegral_add_compl _ (measurableSet_positionBall _)]
    _ ≤ .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) + .ofReal (b⁻¹ ^ 12 / deg) :=
      add_le_add close_le remote_le
    _ ≤ .ofReal ((1 + b⁻¹ ^ 10) / deg) := by
      grw [← ofReal_add (by positivity) (by positivity), ← add_div,
        one_add_inv_pow_twelve_sq_add_le hb]

/-- For a cut Bessel function `F`, lists `p`, `q`, a floor `i ≤ ϱ` and a frequency `ν ≠ 0`, take the
form of floor `i`, normalised by `formConst`, whose weight is the character `wave` of `ν` times the
diagonal frame entry number `i`. Its modulus times the dimension `card I` is at most
`scaledVolumeRatio * b ^ (2000 n ^ 9)` times the decay `dampedPower (k - n ^ 7) ‖ν‖⁻¹` times the
weights `headWeight` of `p` and `q`. -/
theorem IsCutBessel.norm_floorForm_wave_le (hF : IsCutBessel F rep ρ s b W f) {i : ℕ}
    (hi : i ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) (ν : ℂˣ) :
    card I * ‖hF.formConst * hF.complexData.floorForm i p q F
        fun x : 𝔰.G₁ ↦ wave (ν * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_le hi⟩)‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(ν : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i q) :=
  hF.norm_floorForm_le hi ν (fun _ ↦ (norm_wave _).le) fun Γ hp ↦
    Γ.formIntegrandL1Norm_sq_le_of_char hF.isCut_complexData hi hp trivial fun _ _ ↦ rfl

/-- Decay for unequal last entries at a real place. If `i + 1 ≤ ϱ` and `ν = (p i)⁻¹ - (q i)⁻¹` is
not zero, the modulus of the form of floor `i + 1` with weight `1`, normalised by `formConst`, times
the dimension `card I` is at most `scaledVolumeRatio * b ^ (2000 n ^ 9)` times the decay
`dampedPower (k - n ^ 7) ‖ν‖⁻¹` times the weights `headWeight` of `p` and `q`. -/
theorem IsCutBessel.norm_floorForm_heads_le (hF : IsCutBessel F rep ρ s b W f) {i : ℕ}
    (hi : i + 1 ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) (ν : ℂˣ)
    (hν : (ν : ℂ) = ((p i)⁻¹ : ℂˣ) - ((q i)⁻¹ : ℂˣ)) :
    card I * ‖hF.formConst * hF.complexData.floorForm (i + 1) p q F 1‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(ν : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) (i + 1) p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) (i + 1) q) :=
  hF.norm_floorForm_le hi ν (by simp) fun Γ hp ↦
    Γ.formIntegrandL1Norm_sq_le_of_heads hF.isCut_complexData hi hp trivial rfl (by simp [hν])

/-- Let `F` be a cut Bessel function (`IsCutBessel`) and `i < ϱ`. Replace the entries of `p` and `q`
at position `i` by the common unit `unitOrOne c`, which is 1 at c = 0. Then the integral over c of
`wave (ξ * c)` times the normalised form of floor `i + 1` converges. It equals the normalised form
of floor `i` with the weight x ↦ `wave (ξ * (realFrameGram x).diag i)`. A normalised form is
`formConst` times `floorForm`, and that of floor `i + 1` has weight 1. Here ϱ is the number of
hyperbolic planes. -/
lemma IsCutBessel.integrable_and_integral_wave_mul_floorForm_succ (hF : IsCutBessel F rep ρ s b W f)
    {i : ℕ} (hi : i < 𝔰.ϱ) (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let Φ (c : ℂ) : ℂ := wave (ξ * c) * (hF.formConst *
      hF.complexData.floorForm (i + 1) (update p i (unitOrOne c)) (update q i (unitOrOne c)) F 1)
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst * hF.complexData.floorForm i p q F
      fun x : 𝔰.G₁ ↦ wave (ξ * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_lt hi⟩) :=
  hF.gauge.integral_psi_mul_floorForm_succ hF.isCut_complexData ⟨i, hi⟩ hF.formConst ξ
    (hF.lintegral_formMajorant_ne_top hi.le)

/-- Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and let `deg > 0` play the part of a formal
degree: the matrix coefficient `quotientPairing W W` has squared `L²` norm at most
`(card I) ^ 2 / deg`. Suppose also that `deg * scaledVolumeRatio ≤ b ^ (4 r²)` and that the ball of
radius `T ≥ 1` in G₁ has volume at most `T ^ (9 r²) b ^ (99 r²) / deg`. Then there are forms `J i`
on pairs of lists with the local bounds `HasLocalBounds`: each form below the top is an integral of
the next, whose `wave` transform in the entry `i` decays in the frequency; `J (i + 1) p q` decays in
`(p i)⁻¹ - (q i)⁻¹` for `i < ϱ`; the bottom form has modulus at most `(1 + b⁻¹ ^ 10) / deg`; and the
top form `J (ϱ + 1)` is continuous, and positive semidefinite on lists with a common last entry. -/
lemma exists_hasLocalBounds_of_isCutBessel (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2))
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) :
    ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ, HasLocalBounds b F deg J := by
  -- The forms are the normalised forms of the floors `i ≤ ϱ` and the Gram form of
  -- `normalizedCellIntegral` on top.
  let J (i : ℕ) (p q : ℕ → ℂˣ) : ℂ :=
    if i ≤ 𝔰.ϱ then hF.formConst * hF.complexData.floorForm i p q F 1
    else ⟪normalizedCellIntegral F p, normalizedCellIntegral F q⟫_ℂ
  have J_floor {i : ℕ} (hi : i ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) :
      J i p q = hF.formConst * hF.complexData.floorForm i p q F 1 := ite_eq_left hi
  have J_top (p q : ℕ → ℂˣ) : J (𝔰.ϱ + 1) p q = ⟪normalizedCellIntegral F p,
    normalizedCellIntegral F q⟫_ℂ :=
    ite_eq_right (Nat.not_succ_le_self 𝔰.ϱ)
  -- The local bounds do not keep the factor `card I` of the bounds for the decay.
  have one_le_card : (1 : ℝ) ≤ card I := mod_cast card_pos
  refine ⟨J,
    { psi_zero := by simp [wave]
      integrable_and_integral_update := fun i p q ξ hi ↦ ?_
      posSemidef := fun a _ _ ↦ ?_
      continuous := ?_
      norm_bot_le := fun p q ↦ ?_
      norm_le_of_isUnit_sub := fun i p q hi ξ_unit ↦ ?_ },
    fun σ hσ p q hp hq ↦ (J_top p q).trans
      (hF.inner_normalizedCellIntegral_eq_of_last_entry hσ hp hq)⟩
  · -- Descent: the transform in the next entry is the form of floor `i` with the weight `ω`.
    let ω (x : 𝔰.G₁) : ℂ := wave (ξ * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_le hi⟩)
    intro Φ
    have ⟨Φ_integrable, integral_Φ⟩ : Integrable Φ ∧
        ∫ c, Φ c = hF.formConst * hF.complexData.floorForm i p q F ω := by
      obtain hlt | rfl := hi.lt_or_eq
      · simpa only [Φ, J_floor hlt] using hF.integrable_and_integral_wave_mul_floorForm_succ hlt p q
          ξ
      · simp only [Φ, J_top]
        exact hF.integrable_and_integral_wave_mul_inner_normalizedCellIntegral p q ξ
    rw [integral_Φ]
    refine ⟨Φ_integrable, fun ξ_zero ↦ ?_, fun ξ_unit ↦ ?_⟩
    · have ω_eq : ω = 1 := funext fun x ↦ by simp [ω, ξ_zero, wave]
      rw [ω_eq, J_floor hi]
    · exact (le_mul_of_one_le_left (norm_nonneg _) one_le_card).trans
        (hF.norm_floorForm_wave_le hi p q ξ_unit.unit)
  · -- The top form is a Gram form, so it is positive semidefinite.
    simp only [J_top]
    exact posSemidef_gram ℂ fun i ↦ normalizedCellIntegral F (a i)
  · simpa only [uncurry_def, J_top] using
      hF.continuous_normalizedCellIntegral.fst'.inner hF.continuous_normalizedCellIntegral.snd'
  · rw [J_floor zero_le]
    exact hF.norm_floorForm_zero_le deg_pos h_coeff deg_le h_ball h_degree p q
  · -- Decay in the difference of the inverse last entries.
    rw [J_floor hi]
    exact (le_mul_of_one_le_left (norm_nonneg _) one_le_card).trans
      (hF.norm_floorForm_heads_le hi p q ξ_unit.unit (by simp))

end BandLimits

end New.Floors

end

end GrhPort3

-- New.Spanning.Bessel.FillingData
section GrhPort4

/-!
# Filling data from admissible data, with Bessel systems at the real places

The filling theorem is stated for abstract data (`New.Filling`). This file builds such data from
admissible data D (`New.Data`). At each real place it constructs a Bessel system of the type fixed
by D. It then assembles these systems, the relevant primes and places, and the level `D.levelX 0`
into the filling data. It identifies that level with the preimage of the level K(M) of
`New.Filling.principalLevel`: here M = p₀ p₁, and K(M) includes a congruence modulo π.

## Main definitions and results

* `New.Data.exists_besselSystem`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `New.BesselSystem.orthonormal`, in `New.Spanning.Bessel.Orthonormality`.
* `New.Data.filling`: the prime `New.Data.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `New.Data.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `New.Filling.principalLevel`.

Notions from other files:
* `New.Data.piNIdele`: the principal finite idele of `π`, where `N = π π̄`; `New.Data.piNPlaces` is
  the set of places dividing `π`.
* `New.Data.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Relation to the literature

At a real place, integrals of a Bessel function on an indefinite unitary group against its
translates have Fourier transforms decaying beyond a band; the bounds themselves are proved in the
imported files. These integrals replace Petersson's J-Bessel kernel in showing that few translates
almost span the target forms. Rank one is classical, and Bessel kernels are studied for GL(n) and
GSp(4).

Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF
§10.22; Baruch, Bessel distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov
trace formula for GSp(4), 2025.
-/

namespace New.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`New.DiscreteSeries.IsSteep.exists_stationary_point`.
-/

section BesselSystemExists

open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

variable {P : Parameters} (D : Data P)

lemma card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- An orthonormal frame with the signs of `Y₀`. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  Nonempty.some <|
  -- For a string of length `2 ϱ + 1`, `exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` asks
  -- for `ϱ + 1` minus signs.
  have ⟨p, hp_form, hp_unitary⟩ := Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix
    D.shape.besselIndexEquiv (.id ℂ)
    one_pos ((D.negCount_gridSigns false 0 0).trans (by grind))
  ⟨{ matrix := (.mkOfMulEqOne _ _ (hp_unitary rfl))⁻¹
     gram_eq := by
       -- The two Gram matrices agree entry by entry.
       convert! hp_form
       simp [← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev,
         Matrix.one_apply]
       lia
     mem_unitary := ⟨hp_unitary rfl, Units.inv_mul _⟩ }⟩

/-- The Schur matrices of weight `w`, written in an orthonormal basis for their Gram form, give a
continuous unitary representation of U(n), with n = `𝔰.κ`, which is conjugate to the transposed
Schur matrices of transposes and is irreducible: only scalars commute with it. If `u` is the
Harish-Chandra parameter of the weight `w`, then `dsCoeff`, the coefficient attached to `u`, is a
diagonal matrix coefficient of it, seen as operators by `besselValueRep`. -/
lemma exists_unitary_schur_rep {𝔰 : Shape} {w : Unit → ℕ → ℕ} {u : Unit → HCParam (n := 𝔰.κ) 1}
    (hu : IsHCParam w 0 u) :
    ∃ rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ,
      -- (a) `rep` is conjugate to the transposed Schur matrices of the transposes
      (∃ C : (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)ˣ, ∀ h : U 1,
        C.val * (rep h).val = (schur w fun _ : Unit ↦ h.val.valᵀ)ᵀ * C.val) ∧
      -- (b) only scalars commute with `rep`
      (∀ M : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
        (∀ h : U 1, Commute M (rep h).val) → M ∈ Set.range (scalar (WeylIndex 𝔰.κ w))) ∧
      -- (c) continuity
      Continuous rep ∧
      -- (d) `dsCoeff` is a diagonal matrix coefficient
      ∃ v : EuclideanSpace ℂ (WeylIndex 𝔰.κ w), ∀ k : U 1,
        inner ℂ v ((besselValueRep rep k).val v) = (u ()).dsCoeff k := by
  -- Write the positive definite Gram matrix as `star B * B` and conjugate the Schur matrices by
  -- `B`: adjointness for the Gram form becomes adjointness for the standard form.
  obtain ⟨_, ⟨B, rfl⟩, h_gram⟩ : ∃ b : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
      IsUnit b ∧ weylGramOver = star b * b :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp weylGramOver_posDef.isStrictlyPositive
  let φ :=
    MulSemiringAction.toAlgEquiv ℂ (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) (toConjAct B)
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) : φ A = B.val * A * B.val⁻¹ := by
    simp [φ, units_smul_def]
  have h_unitary (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      φ (schur w fun _ : Unit ↦ g.val.val) ∈ unitaryGroup (WeylIndex 𝔰.κ w) ℂ := by
    -- The Schur matrix of a unitary `g` keeps the Gram form.
    have h_form : (schur w fun _ : Unit ↦ g.val.val)ᴴ *
        (weylGramOver * schur w fun _ : Unit ↦ g.val.val) = weylGramOver (R := ℂ) := by
      simpa [← U.inv_val_eq_conjTranspose] using GL.schur_conjTranspose_weylGram_schur .refl
        (κ := w) (fun _ : Unit ↦ g.val.val) (fun _ : Unit ↦ g.val.val)
    rw [mem_unitaryGroup_iff', hφ]
    simpa [h_gram, star_eq_conjTranspose, conjTranspose_nonsing_inv, mul_assoc] using
      congrArg (fun A ↦ B.valᴴ⁻¹ * A * B.val⁻¹) h_form
  let rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ :=
    .mk' (fun g ↦ ⟨φ (schur w fun _ : Unit ↦ g.val.val), h_unitary g⟩) (by simp [schur_mul_left])
  refine ⟨rep, ⟨star B, fun g ↦ ?_⟩, fun M hM ↦ ?_, ?_,
    .toLp 2 (B.val *ᵥ highestVector w u), fun k ↦ ?_⟩
  · -- `star B = weylGramOver * B⁻¹`, so this is adjointness for the Gram form.
    have h_adjoint : (weylGramOver * schur w fun _ : Unit ↦ g.val.val) =
        (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * weylGramOver := weylGramOver_mul_schur (R := ℂ) _
    rw [h_gram] at h_adjoint
    simp [rep, hφ, ← mul_assoc, h_adjoint]
  · -- Schur's lemma for `φ.symm M`.
    obtain ⟨c, hc⟩ : φ.symm M ∈ Set.range (scalar (WeylIndex 𝔰.κ w)) :=
      mem_range_scalar_of_commute_schur fun g hg ↦ by
        simpa [rep] using! (hM (U.of isUnit_one (g ()) (by simp [hg]))).map φ.symm
    exact ⟨c, (φ.commutes c).symm.trans (φ.eq_symm_apply.mp hc)⟩
  · refine Continuous.subtype_mk ?_ h_unitary
    simp only [hφ]
    fun_prop
  · -- The coefficient at `B x`, with `x` the highest vector, is that of `x` for the Gram form: a
    -- product of principal minors of `k` in the decreasing order `p` of `u ()`, as is `dsCoeff` on
    -- this group.
    obtain ⟨p, hp⟩ := exists_equiv_decreasingPosition (hu ()).1
    set x : WeylIndex 𝔰.κ w → ℂ := highestVector w u with hx
    calc _ = star (B.val *ᵥ x) ⬝ᵥ φ (schur w fun _ : Unit ↦ k.val.val) *ᵥ B.val *ᵥ x :=
          dotProduct_comm _ _
      _ = x ⬝ᵥ weylGramOver *ᵥ (schur w fun _ : Unit ↦ k.val.val) *ᵥ x := by
          simp [hx, hφ, h_gram, star_mulVec, star_highestVector, dotProduct_mulVec, mul_assoc,
            star_eq_conjTranspose]
      _ = (u ()).dsCoeff k := by
          simpa [hx, weylRep, hp, highestVector, funext (hu.lowestKType_eq _),
            dsCoeff_of_mem_maxCompactU (hu.hasGap () 0) (k := ⟨k, _⟩) k.prop] using!
            weylRep_coeff_eq_prod_weightMinors (κ := w) (e := 0) (fun _ : Unit ↦ p) _

/-- If the parameter `D.paramW v` of the discrete series at the place `v` has entries of size at
most `3 a`, then Weyl's dimension polynomial at it is at most `b ^ (2 r ^ 2)`, where `a` and `b` are
the size parameters of D and `r` is the number of its row indices. -/
lemma weylDimensionPoly_paramW_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) ≤ D.b ^ (2 * D.r ^ 2) := by
  -- Each of the at most `r ^ 2` halved differences is at most `3 a ≤ b ^ 2`, and the denominator is
  -- at least one.
  have hb : 1 ≤ D.b ^ 2 := one_le_pow₀ D.le_of_hasLogBound
  have h_factor (i j : D.RowIndex) : |(D.paramW v i - D.paramW v j : ℝ) / 2| ≤ D.b ^ 2 := by
    rify at h_abs
    grw [abs_div, abs_sub, h_abs, h_abs, abs_two, add_self_div_two]
    exact D.le_of_hasLogBound
  have h_denom : (1 : ℝ) ≤ ∏ i ∈ Finset.range (Fintype.card D.RowIndex), ↑i.factorial :=
    Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
  calc weylDimensionPoly (D.paramW v)
      ≤ ∏ i, ∏ j with D.paramW v j < D.paramW v i, |(D.paramW v i - D.paramW v j : ℝ) / 2| := by
        grw [weylDimensionPoly, le_abs_self (∏ _, _), ← h_denom, div_one]
        simp only [abs_prod, le_refl]
    _ ≤ ∏ _ : D.RowIndex, (D.b ^ 2) ^ D.r := by
        gcongr with i
        grw [h_factor, prod_const, card_filter_le, card_univ, card_rowIndex]
    _ = D.b ^ (2 * D.r ^ 2) := by
        rw [prod_const, card_univ, card_rowIndex, ← pow_mul, ← pow_mul, ← sq]

/-- The quotient of the volumes of U(k) and U(r) is at most `(b ^ r) ^ r`, where `k` and `r` are the
rank of X₀ and the number of row indices of D, and `b` is its size parameter. -/
lemma volU_div_volU_le : volU D.k / volU D.r ≤ (D.b ^ D.r) ^ D.r := by
  -- The quotient is a product of `r - k` numbers `i! / (2 π ^ (i + 1)) ≤ b ^ r`.
  have h_factor (i : ℕ) (hi : i < D.r) : (sphereDensity (i + 1) 1)⁻¹ ≤ D.b ^ D.r := by
    calc (sphereDensity (i + 1) 1)⁻¹ = i.factorial / (2 * Real.pi ^ (i + 1)) := by
          simp [sphereDensity, div_eq_mul_inv]
      _ ≤ (D.r : ℝ) ^ D.r := by
          grw [← show 1 ≤ 2 * Real.pi ^ (i + 1) by bound [Real.two_le_pi], div_one,
            Nat.factorial_le hi.le, Nat.factorial_le_pow, Nat.cast_pow]
      _ ≤ D.b ^ D.r := pow_le_pow_left₀ D.r.cast_nonneg D.le_of_hasLogBound _
  calc volU D.k / volU D.r = ∏ i ∈ Ico D.k D.r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 D.r, ← prod_range_mul_prod_Ico _ D.k_le_r, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ ≤ ∏ _ ∈ Ico D.k D.r, D.b ^ D.r := by
        gcongr with i hi
        exact h_factor i (mem_Ico.1 hi).2
    _ ≤ (D.b ^ D.r) ^ D.r := by
        grw [prod_const, Nat.card_Ico, tsub_le_self]
        exact one_le_pow₀ D.le_of_hasLogBound

/-- The constant `scaledVolumeRatio` of the local bounds for the shape of D is at most
`b ^ (2 r ^ 2)`, where `b` is the size parameter of D and `r` the number of its row indices. -/
lemma scaledVolumeRatio_le : D.shape.scaledVolumeRatio ≤ D.b ^ (2 * D.r ^ 2) := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have h_pi : Real.pi ≤ D.b := D.le_of_hasLogBound
  have h_mul : (2 * D.shape.ϱ + 1) * D.k ≤ D.r ^ 2 := D.nat_le_of_hasLogBound
  grw [Shape.scaledVolumeRatio, show D.shape.k = D.k from D.card_X₀,
    show D.shape.r = D.r from D.card_rowIndex, D.volU_div_volU_le, h_pi, h_mul]
  exact le_of_eq (by ring)

/-- If every entry `D.paramW v i` has absolute value at most `3 * D.a`, then Weyl's dimension
polynomial at `D.paramW v`, times the constant `D.shape.scaledVolumeRatio` of the local bounds, is
at most `D.b ^ (4 r ^ 2)`, where `r = D.shape.r` is the rank of G₁. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
  have h_nonneg : 0 ≤ D.shape.scaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  grw [D.weylDimensionPoly_paramW_le v h_abs, D.scaledVolumeRatio_le,
    show D.shape.r = D.r from D.card_rowIndex, ← pow_add]
  exact le_of_eq (by ring)

/-- The entries of `D.paramW v`, twice the Harish-Chandra parameter at the place `v` of the discrete
series on G₁, have absolute value at most `3 a`, where `a = D.a` is a size parameter of D. -/
lemma abs_paramW_le (v : D.Φ) (i : D.RowIndex) : |D.paramW v i| ≤ ↑(3 * D.a) :=
  (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.nat_le_of_hasLogBound)

/-- Let `u ()`, indexed by the basis `D.shape.κ` of X₀, list twice the Harish-Chandra parameter of
the weight on the compact group U(X₀) that has `D.columnCount v h` columns of height `h` for each
`h` below the rank. Then the highest weight `lowestKType` attached to `u ()` is `D.columnCount v 1`
at one index `i` and `0` at the others, and the entries of `u ()` have absolute value at most
`3 * D.a`. Here the natural number `D.a` is a size parameter of the data D, the product
`D.natX * D.natB`. -/
lemma exists_lowestKType_eq_ite (v : D.Φ) {u : Unit → D.shape.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u) :
    ∃ i : D.shape.κ,
      (∀ j : D.shape.κ, (toHCParam 1 (u ())).lowestKType j =
        ↑(if j = i then D.columnCount v 1 else 0 : ℕ)) ∧
      ∀ j : D.shape.κ, |u () j| ≤ ↑(3 * D.a) := by
  have h_card : card D.shape.κ = D.k := D.card_X₀
  -- The index `i` is the one at which `u` is largest.
  obtain ⟨i, hi⟩ := hu.exists_decreasingPosition_eq () card_pos
  have hk : D.k ≤ D.a := D.nat_le_of_hasLogBound
  -- Of the heights above `p` and below `k`, only height 1 has columns; so the sum vanishes
  -- unless `p = 0`.
  have h_column (p : ℕ) :
      ∑ q ∈ Ioo p (card D.shape.κ), D.columnCount v q = if p = 0 then D.columnCount v 1 else 0 := by
    rw [sum_eq_ite 1] <;> grind [columnCount]
  refine ⟨i, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h_position : decreasingPosition (u ()) j = 0 ↔ j = i := by
      grind [(hu ()).1, hu.eq_hcParameter () j]
    rw [hu.lowestKType_eq, diagramWeight_apply, rankAt, h_column]
    simp [h_position]
  · -- The entry at `j` is the Harish-Chandra value at the position of `j`.
    rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, h_column, Pi.zero_apply]
    grind [columnCount, decreasingPosition]

/-- The size inequalities `Floors.RealPlaceSizes`, under which cut Bessel functions have local
bounds, hold for `D.shape` with box radius `b ^ (6 n + 2)`, exponent `k - (3 n + 6)` and base
`b = D.b`. Here `D.shape` describes the hermitian space Y₀, the sum of some hyperbolic planes, a
space X₀ and a line; `n = D.shape.n` is the number of planes plus one and `k = D.shape.k` is the
rank of X₀. -/
lemma realPlaceSizes : Floors.RealPlaceSizes D.shape (D.b ^ (6 * D.shape.n + 2))
    (D.shape.k - (3 * D.shape.n + 6)) D.b := by
  have h_card : D.shape.k = D.k := D.card_X₀
  have h_room : 10 ^ 9 * D.shape.n ^ 3 + (3 * D.shape.n + 6) < D.shape.k :=
    h_card.ge.trans_lt' D.nat_lt_of_hasLogBound
  exact {
    rho_eq := rfl, k_eq := by omega, mul_cube_lt_s := by omega
    eight_mul_r_le_rho := D.le_of_hasLogBound.trans (le_self_pow₀ D.le_of_hasLogBound nofun)
    pow_seven_le_k := h_card.ge.trans' D.nat_le_of_hasLogBound
    ten_pow_le_varrho := D.nat_le_of_hasLogBound
    two_le_b := D.le_of_hasLogBound }

/-- An inequality of exponents of `b = D.b`, where `r` and `k` are the ranks of G₁ and U(X₀): the
loss `3 * (20 * (r + k) ^ 2)` in the lower bound for the period and the further `99 r ^ 2` allowed
for cutting the Bessel function add up to at most `400 r ^ 2`. -/
lemma exponent_add_le_mul_sq_r :
    3 * (20 * (D.shape.r + D.shape.k) ^ 2) + 99 * D.shape.r ^ 2 ≤ 400 * D.shape.r ^ 2 := by
  have hk : D.shape.k ≤ D.shape.r := D.card_X₀.trans_le (D.k_le_r.trans D.card_rowIndex.ge)
  nlinarith

/-- At an infinite place `v`, three times `D.liftWeight 0 v`, which is the weight of the character
of the lift of index `0` (the first one), plus the number `D.columnCount v 1` of columns of height 1
in the weight on X₀ is at most `b ^ 2`, where `b = D.b` is the size parameter of D. -/
lemma liftWeight_add_columnCount_le (v : D.Φ) :
    3 * (D.liftWeight 0 v : ℝ) + D.columnCount v 1 ≤ D.b ^ 2 := by
  have h_count : D.columnCount v 1 ≤ D.a := by grind [columnCount]
  grw [h_count]
  exact D.le_of_hasLogBound

/-- The ranks `r` of G₁ and `k` of U(X₀) and the bound `3 a` on the entries of the parameters
`D.paramW v` add up to at most `b ^ 3`, where `a` and `b` are the size parameters of D. -/
lemma rank_add_le_cube : D.shape.r + D.shape.k + (3 * D.a : ℕ) ≤ D.b ^ 3 := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

/-- For the ranks `r` of G₁ and `k` of U(X₀) and the size parameter `b` of D, the number `r ^ 7`,
which bounds from below the gaps of the Harish-Chandra parameters at the real places, is at least
`10 ^ 30` times the cube of `(r + k) ^ 2 log (b ^ 3)`. -/
lemma rank_sq_mul_log_le :
    10 ^ 30 * ((D.shape.r + D.shape.k) ^ 2 * (D.b ^ 3).log) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If a
Bessel function `F` is fixed by convolution with `deg * c_l`, then each coordinate of `F` is fixed
by right convolution with the kernel `l.dsKernel`, carried over from `USign ε` by the frame. -/
lemma _root_.New.IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] [IsHermitianInvolution 𝔰.J₁] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (hF_fix : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (y : 𝔰.G₁) (j : I) :
    ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  calc ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j :=
        (eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j).symm
    _ = F y j := by rw [hF_fix]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **Bessel functions at a real place**: for each infinite place `v : D.Φ` of the field of `D`
there is a Bessel system `B : BesselSystem D.shape D.b D.f`. Such a system is a full Bessel function
on the group G₁, the unitary group of the hermitian form of the shape `D.shape`, together with a cut
version of bounded support, and the two satisfy the bounds listed in `BesselSystem`. It is built for
the shape `D.shape` of the hermitian space Y₀ of `D`, with size parameter `D.b`, and the number
`D.f` of infinite places sets the rate of decay. Its type (`IsDiscreteSeriesBessel`) is
`(D.paramW v, D.columnCount v)`: the doubled parameter of the discrete series whose Bessel function
is the full function, and the numbers of columns of each height in the weight of the representation
on the values. -/
lemma exists_besselSystem (v : D.Φ) :
    ∃ B : BesselSystem D.shape D.b D.f, IsDiscreteSeriesBessel B (D.paramW v)
      (D.columnCount v) := by
  -- `F` is the normalised Bessel average `besselAverage` at a stationary point `x`; it is fixed by
  -- the kernel of the parameter `l`, and the second function of the system is its cut. The L² norm
  -- of `F` and the volume of balls give the local bounds of the cut.
  have : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  -- The parameter `l` on `G₁`, in the frame of signs `ε`: size, gap and formal degree.
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a) := D.abs_paramW_le v
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  have h_deg : l.formalDegree = weylDimensionPoly (D.paramW v) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap.mono D.nat_le_of_hasLogBound)).1
  -- The representation on the values, with a unit vector `e` at which its coefficient is `dsCoeff`.
  obtain ⟨u, hu⟩ : ∃ u : Unit → D.shape.κ → ℤ, IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u :=
    ⟨_, isHCParam_hcParameter D.shape.κ _ 0⟩
  obtain ⟨rep, ⟨C, hC⟩, h_irred, h_cont, e, h_coef⟩ := exists_unitary_schur_rep hu
  have he : ‖e‖ = 1 := by
    have h_sq : ‖e‖ ^ 2 = 1 := by simpa using congrArg norm (h_coef 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h_sq
  -- A point `x` of length at most `b ^ (5 n)` where the volume of the unit ball is bounded by the
  -- L² norm of the average.
  obtain ⟨x, hx, h_volume⟩ : ∃ x : D.shape.G₁, besselLength x ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : D.shape.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨i, h_weight, h_abs_u⟩ := D.exists_lowestKType_eq_ite v hu
    obtain ⟨numbering, h_steep⟩ := D.exists_isSteep false
    have hu_gap : (toHCParam 1 (u ())).HasLargeGap (D.r ^ 7) := hu.hasGap () _
    -- At the stationary point the period is large.
    obtain ⟨x, hx, h_period⟩ := (h_steep v).exists_stationary_point (.swap (.inr ()) i)
      (ha := by simpa using h_weight) (hB := D.le_of_hasLogBound)
      (hb := D.liftWeight_add_columnCount_le v) (hb_rank := D.le_of_hasLogBound) (hl := h_gap)
      (hu := hu_gap) (hL := h_abs) (hK := h_abs_u) (hβ := D.le_of_hasLogBound)
      (h_rank := D.rank_add_le_cube) (h_excess := D.rank_sq_mul_log_le)
    refine ⟨x, hx, ?_⟩
    rw [pow_mul]
    exact besselBallVolume_le_of_period x h_cont h_gap (by positivity) h_coef h_period
  -- The normalised average `F` is fixed by the kernel and forms a cut pair with its cut.
  let I : Type := WeylIndex D.shape.κ fun _ : Unit ↦ D.columnCount v
  obtain ⟨c, F, hF_eq, hF_fix, h_tail⟩ : ∃ (c : ℝ) (F : C(D.shape.G₁, EuclideanSpace ℂ I)),
      (∀ y : D.shape.G₁, F y = c • besselAverage l rep x e y) ∧
      convolve F (fun g : D.shape.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair D.b D.f rep (FullOrCut.select F (besselCut D.b F)) :=
    exists_isCutPair_besselAverage h_gap h_abs D.f h_cont he h_volume hx
      (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
      (hm := D.exponent_add_le_mul_sq_r) (hL_le := D.le_of_hasLogBound)
      (hf := D.nat_le_of_hasLogBound)
  have hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : D.shape.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P : ℝ) (hP : D.b ^ 5 ≤ P) :
      HasSchurBound F rep P (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P hF_fix
      (D.le_of_hasLogBound.trans hP)
  have h_const : l.formalDegree * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
    grw [h_deg, D.weylDimensionPoly_mul_scaledVolumeRatio_le v h_abs]
  -- The local bounds use the norm of the matrix coefficient of `F` and the volume of balls.
  obtain ⟨J, h_band⟩ : ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ,
      HasLocalBounds D.b (besselCut D.b F) l.formalDegree J := by
    have h_coeff : ∫⁻ g : D.shape.G₁, ‖Floors.quotientPairing F F g‖ₑ ^ 2 =
        .ofReal l.formalDegree⁻¹ * card I ^ 2 := by
      rw [← hF_norm]
      exact hF.lintegral_enorm_sq_integral_inner_translate h_gap h_tail.integrable hF_fix
    exact Floors.exists_hasLocalBounds_of_isCutBessel ⟨h_tail, D.realPlaceSizes, h_irred⟩ h_deg_pos
      h_coeff.le h_const (fun _ ↦ formalDegree_mul_volume_ball_le h_gap h_abs D.le_of_hasLogBound
        D.le_of_hasLogBound) D.nat_le_of_hasLogBound
  refine ⟨{
      Index := I, besselFn := FullOrCut.select F (besselCut D.b F),
      deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
      irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := D.le_of_hasLogBound,
      bandLimit := J, hasLocalBounds := h_band }, {
      deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
      exists_eq_besselAverage :=
        ⟨c, x, e, fun y ↦ ⟨integrable_besselIntegrand x h_cont he h_gap y, hF_eq y⟩⟩,
      integral_dsKernel_mul := hF.integral_dsKernel_mul_eq_of_convolve_eq h_gap hF_fix }⟩

end BesselSystemExists

section FillingData

open Real Parameters Nat

variable {P : Parameters} (D : Data P)

/-- The prime `D.levelPrime i` divides an integral finite adele `r` (an element of `Ô D.E`) iff the
component of `r` has valuation less than 1 at each chosen place `w` above that prime (the type
`D.ChosenPlace i`) and at the conjugate place `star w`. -/
lemma natCast_levelPrime_dvd_iff (i : Fin 2) (r : Ô D.E) :
    ↑(D.levelPrime i) ∣ r ↔
      ∀ w : D.ChosenPlace i, Valued.v (r.1 w) < 1 ∧ Valued.v (r.1 (star w.1)) < 1 := by
  -- As the prime is unramified, it divides `r` iff `r` vanishes modulo every place above it.
  have h_red : ↑(D.levelPrime i) ∣ r ↔ ∀ w : FinPlace D.E,
    ↑(D.levelPrime i) ∈ w.1 → Valued.v (r.1 w) < 1 := by
    simpa using dvd_iff_reduceAt_eq_zero
      (intValuation_natCast_eq_exp_neg_one ·
        (not_dvd_q₁_mul_d_of_modEq_one (D.levelPrime_modEq_one i))) r
  refine h_red.trans ⟨fun h_vanish ⟨w, _, hw⟩ ↦ ⟨h_vanish w hw, h_vanish (star w) (by simpa)⟩,
    fun h_pairs w hw ↦ ?_⟩
  -- A place above the prime is chosen or is the conjugate of a chosen place.
  by_cases h_chosen : D.IsChosen w
  · exact (h_pairs ⟨w, h_chosen, hw⟩).1
  · have h_conj := (h_pairs ⟨star w, (isChosen_star_iff hw).2 h_chosen, by simpa⟩).2
    rwa [star_star] at h_conj

instance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) where
  out := by
    -- Take logarithms and replace log 2 by a rational lower bound, which `D.le_of_hasLogBound` can
    -- compare.
    suffices h : 10 * D.logB ≤ D.ϱ * Real.log 2 by simpa [← le_log_iff_exp_le] using h
    grw [← log_two_gt_d9]
    norm_num
    exact D.le_of_hasLogBound

/-- The filling data `New.Filling` attached to the admissible data D. They record the prime N, the
idele of π (in the field `piN`), the primes p₀, p₁ with chosen places, `deltaE`, and Bessel systems
chosen from `New.Data.exists_besselSystem`. The type of the chosen systems is stated in
`New.Data.isDiscreteSeriesBessel_filling_besselSystem`. -/
noncomputable def filling : Filling D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := D.piNIdele
  deltaE := P.deltaE D.towerExp
  b := D.b
  chosenPlaces i := {w | D.piM ∈ w.1 ∧ ↑(D.levelPrime i) ∈ w.1}
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem v := (D.exists_besselSystem v).choose
  piN_mul_star := mod_cast D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨D.isSplitLevel_piNPlaces.q_eq w hw, ?_⟩
      rw [D.isSplitSquarefree_piNIdele.v_apply,
        ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)]
    · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
  piN_mem := coe_mem_Ô D.piN
  levelPrime_prime_and_ne i := ⟨D.levelPrime_prime i, D.nat_lt_of_hasLogBound.ne⟩
  le_levelPrime i := (D.levelPrime_mem i).1
  levelPrime_le i := (D.levelPrime_mem i).2
  chosenPlaces_q i w hw := D.q_eq_levelPrime hw.2
  chosenPlaces_injective := D.isConjApart_chosenPlace.1
  star_notMem_chosenPlaces hw hw' := IsChosen.not_star hw.1 hw'.1
  M_dvd_iff r := by
    -- The primes `D.levelPrime 0` and `D.levelPrime 1` are distinct, so their product divides `r`
    -- iff both do.
    have h_prod : ↑(D.levelPrime 0 * D.levelPrime 1) ∣ r ↔ ∀ i : Fin 2, ↑(D.levelPrime i) ∣ r := by
      have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by grind [coprime_primes, Data]
      simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
    rw [h_prod, Sigma.forall]
    exact forall_congr' fun i ↦ (D.natCast_levelPrime_dvd_iff i r).trans
      (forall_congr' fun w ↦ by simp)
  card_chosenPlaces := D.card_chosenPlace
  star_deltaE := P.star_deltaE
  span_deltaE := P.differentIdeal_eq_span_deltaE
  -- Each size inequality is compared on the logarithmic scale; `D.card_X₀` identifies the rank.
  ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
  half_pow_le_inv_pow_six := by
                 rify [inv_pow]
                 exact D.le_of_hasLogBound
  mul_finrank_le_pow := by
             rify [finrank_eq_two_mul_card_infinitePlace, pow_mul']
             exact D.le_of_hasLogBound
  pow_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  thousand_mul_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  k_le_f := D.card_X₀.trans_le D.nat_le_of_hasLogBound
  mul_rootDiscr_pow_le := by
                 rify [Shape.k, card_X₀]
                 exact D.le_of_hasLogBound
  numInfPlaces_le_div := D.le_of_hasLogBound
  k_le_b := (Nat.cast_le.2 D.card_X₀.le).trans D.le_of_hasLogBound
  rootDiscr_le_b := D.le_of_hasLogBound
  succ_le_b := D.le_of_hasLogBound
  thousand_le_b := D.le_of_hasLogBound
  one_le_b := D.le_of_hasLogBound
  M_le_b_pow := D.le_of_hasLogBound
  le_M := D.le_of_hasLogBound
  five_le_N := D.le_of_hasLogBound
  pow_chain := ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound.trans D.card_X₀.ge⟩

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, D.columnCount v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `D.columnCount v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    Filling.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) (D.columnCount v) :=
  (D.exists_besselSystem v).choose_spec

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `New.Filling.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  -- Both sides say that `k` satisfies the congruence modulo `piN` and reduces to `1` at the chosen
  -- places; the left side also asks for `k ∈ stdLevel` (integrality), which the congruence
  -- contains.
  ext k
  -- The chosen places stay subtypes (`-Subtype.forall`), as the lemma on reductions is stated.
  simp [levelX, Filling.principalLevel, levelOf, Subgroup.mem_comap, funext_iff, Sigma.forall,
    D.filling.reduction_inclHFin_eq_one_iff, D.filling.inclHFin_mem_latticeStabilizer_iff,
      -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

end FillingData

end New.Data

end GrhPort4

-- New.Spanning.Unfolding.FrameMass
section GrhPort5

/-!
# Masses of spheres and of frames

For the data `D` and an infinite place `v`, the file defines the mass `sph_l` of the unit sphere of
`ℂ ^ l` and the product `fr_v = N ^ k sph_{k+1} ⋯ sph_r`. By the approximate formula for the ratio
of masses in consecutive ranks, the product of the `fr_v` over the infinite places is at most
`N ^ (k f) mass_k / mass_r` up to a factor close to one, where `f` is the number of infinite places
and `mass_l` is the mass `New.mass` in rank `l`.

## Main definitions and results

* `New.Data.unitSphereMass`, `New.Data.frameMass`: the numbers `sph_l` and `fr_v`.
* `New.Data.prod_frameMass_mul_le`: the upper bound for the product of the `fr_v`.
* `New.Data.prod_frameMass_mul_openCellConst_eq`: the product of the `fr_v` in terms of the
  constants `New.Filling.siegelConst` and `New.Shape.openCellConst`.

Notions from other files:
* `New.Data`: the data: a CM field `E` with `f` infinite places (the type `D.Φ`) and root
  discriminant `rd = D.rootDisc`, a generator `P.deltaE D.towerExp` of its different, a prime level
  `N`, a weight `b`, the length `x` of the prime sum, and ranks `r = k + 2 ϱ + 1`.
* `New.Data.shape`: the shape of the hermitian space `Y₀` of rank `r`, which is the sum of `ϱ`
  hyperbolic planes, a space `X₀` of rank `k` and a line.
* `New.mass E l`: the mass of the genus of the standard hermitian lattice `O_E ^ l`.
* `New.Filling.siegelConst`: `c_S = (π ^ k / ((k - 1)! N ^ k)) ^ f |disc E| ^ (1/4) vol(Ô) ^ k`.
* `New.Shape.openCellConst`: `c_G = vol U(k) (2 π ^ k / (k - 1)!) / vol U(r)`.
* `New.volÔ E`: the volume `vol(Ô) = (2 / rd) ^ f` of the integral finite adeles.
-/

noncomputable section

namespace New.Data

open Finset Real Filling Shape NumberField

variable {P : Parameters} (D : Data P)

/-- For the prime level `N` and the rank `k ≥ 1` of the data, the logarithm of `N ^ k / (N ^ k - 1)`
is at most `2 / N`. -/
lemma log_pow_div_pow_sub_one_le : log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ (2 / D.N : ℝ) := by
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have N_le_pow : D.N ≤ D.N ^ D.k := Nat.le_self_pow D.k_pos.ne' D.N
  have pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
    sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')
  calc _ ≤ (D.N ^ D.k : ℝ) / (D.N ^ D.k - 1) - 1 := log_le_sub_one_of_pos (by positivity)
    _ = 1 / (D.N ^ D.k - 1) := by field
    _ ≤ 2 / D.N := by
      field_simp
      norm_cast
      lia

/-- The `r - k` errors `2 / 2 ^ ϱ` of the mass formula in the ranks between `k` and `r` add up to at
most `log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma sum_two_div_two_pow_le_log_sub :
    ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ D.ϱ : ℝ) ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have h_error_budget : (D.r - D.k) * (2 / 2 ^ D.ϱ) + 2 * (D.f * (2 / D.N)) ≤
      2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2) := D.le_of_hasLogBound
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub D.k_le_r]
  linarith [le_log_one_add_of_nonneg (x := D.b⁻¹ ^ 9) (by positivity)]

/-- The main term of `log (mass_{i+1} / mass_i)`, with `mass_l` the mass of the genus of `O_E ^ l`,
is `f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`, with `rd` the root discriminant and `f` the
number of infinite places of `E`. The sum over `k ≤ i < r` of the differences between logarithm and
main term has absolute value at most `log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma abs_sum_log_mass_ratio_sub_le :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have h_places : 8 * D.f ≤ 2 ^ D.ϱ := D.nat_le_of_hasLogBound
  have h_rank : 4 * D.ϱ + 12 ≤ D.k := D.nat_le_of_hasLogBound
  have h_bound (i : ℕ) (hi : i ∈ Ico D.k D.r) :
      |log (mass D.E (i + 1)) - log (mass D.E i) -
        D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))| ≤
          2 / 2 ^ D.ϱ :=
    abs_log_mass_ratio_sub_le D.E i D.ϱ h_places (h_rank.trans (mem_Ico.mp hi).1)
  calc |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
        D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))|
      ≤ ∑ i ∈ Ico D.k D.r, |log (mass D.E (i + 1)) - log (mass D.E i) -
        D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ D.ϱ : ℝ) := sum_le_sum h_bound
    _ ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := D.sum_two_div_two_pow_le_log_sub

/-- At every infinite place `v`, the generator `ϖ` of the different of `E` has `2 ≤ |ϖ|_v ≤ b`,
where `b` is the weight of the data. -/
lemma apply_deltaE_mem_Icc (v : D.Φ) : v (P.deltaE D.towerExp).val ∈ Set.Icc 2 D.b :=
  ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩

/-- At the infinite place `v`, let `ϖ = P.deltaE D.towerExp`. Write `|ϖ|_v = v ϖ` and let `b = D.b`
be the scale of the data. Then the numbers `2 / |ϖ|_v` and `|ϖ|_v ^ (-1 / 2)` lie between `b⁻¹` and
`1`. -/
theorem two_div_and_inv_sqrt_deltaE_mem_Icc (v : D.Φ) :
    2 / v (P.deltaE D.towerExp).val ∈ Set.Icc D.b⁻¹ 1 ∧
      (√(v (P.deltaE D.towerExp).val))⁻¹ ∈ Set.Icc D.b⁻¹ 1 := by
  obtain ⟨h_two, h_le⟩ : 2 ≤ v (P.deltaE D.towerExp).val ∧ v (P.deltaE D.towerExp).val ≤ D.b :=
    D.apply_deltaE_mem_Icc v
  set w : ℝ := v (P.deltaE D.towerExp).val
  have hw_pos : 0 < w := two_pos.trans_le h_two
  have h_one_le_sqrt : 1 ≤ √w := one_le_sqrt.2 (one_le_two.trans h_two)
  have h_sqrt_le : √w ≤ D.b := (sqrt_le_left (hw_pos.le.trans h_le)).2 (by nlinarith)
  refine ⟨⟨?_, (div_le_one hw_pos).2 h_two⟩, inv_anti₀ (sqrt_pos.2 hw_pos) h_sqrt_le,
    inv_le_one_of_one_le₀ h_one_le_sqrt⟩
  calc D.b⁻¹ ≤ w⁻¹ := inv_anti₀ hw_pos h_le
    _ = 1 / w := inv_eq_one_div w
    _ ≤ 2 / w := div_le_div_of_nonneg_right one_le_two hw_pos.le

/-- The number `sph_l = (2π) ^ l / (|ϖ|_v ^ (l - 1 / 2) (l - 1)!)` at the infinite place `v`, where
`ϖ` generates the different of `E`. For `l ≥ 1` it is the mass of the unit sphere of `ℂ ^ l` for
the fibre measure `dy / d⟨y, y⟩`, when `ℂ` carries `2 / |ϖ|_v` and `ℝ` carries `|ϖ|_v ^ (-1 / 2)`
times Lebesgue measure. -/
def unitSphereMass (l : ℕ) (v : D.Φ) : ℝ :=
  (2 * π) ^ l / (v (P.deltaE D.towerExp).val ^ (l - 1 / 2 : ℝ) * (l - 1).factorial)

/-- The number `fr_v = N ^ k sph_{k+1} ⋯ sph_r` at the infinite place `v`, where `N` is the level,
`k ≤ r` are the ranks of the data and `sph_l` is `New.Data.unitSphereMass`. -/
def frameMass (v : D.Φ) : ℝ :=
  D.N ^ D.k * ∏ i ∈ Ico D.k D.r, D.unitSphereMass (i + 1) v

lemma unitSphereMass_pos (l : ℕ) (v : D.Φ) : 0 < D.unitSphereMass l v := by
  have hϖ : 0 < v (P.deltaE D.towerExp).val := InfinitePlace.pos_iff.mpr D.filling.deltaE_ne_zero
  unfold unitSphereMass
  positivity

lemma frameMass_pos (v : D.Φ) : 0 < D.frameMass v :=
  mul_pos (pow_pos (mod_cast D.N_prime.pos) _) (prod_pos fun _ _ ↦ D.unitSphereMass_pos _ v)

/-- The mass `sph_l` of the unit sphere of `ℂ ^ l` is at most one for `l ≥ 1`, at every infinite
place `v`. This is a corollary of the size of the different. -/
lemma one_le_inv_unitSphereMass {l : ℕ} (hl_pos : 1 ≤ l) (v : D.Φ) :
    1 ≤ (D.unitSphereMass l v)⁻¹ := by
  have hw_one : 1 ≤ v (P.deltaE D.towerExp).val := D.le_of_hasLogBound
  have hw_lower : 2 * π ≤ √(v (P.deltaE D.towerExp).val) := D.le_of_hasLogBound
  rw [unitSphereMass, inv_div, one_le_div (by positivity)]
  set w : ℝ := v (P.deltaE D.towerExp).val
  calc (2 * π) ^ l ≤ √w ^ l := by gcongr
    _ = w ^ (1 / 2 * l : ℝ) := by rw [sqrt_eq_rpow, rpow_mul_natCast (by linarith)]
    _ ≤ w ^ (l - 1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hw_one (by linarith [Nat.one_le_cast (α := ℝ).mpr hl_pos])
    _ ≤ w ^ (l - 1 / 2 : ℝ) * (l - 1).factorial :=
      le_mul_of_one_le_right (by positivity) (mod_cast (l - 1).factorial_pos)

/-- For `l ≤ r` and every infinite place `v`, the number `sph_l` satisfies `sph_l⁻¹ ≤ x ^ (18 l)`.
For `l ≥ 1` it is the mass of the unit sphere of `ℂ ^ l`; for `l = 0` the formula that defines it
gives `|ϖ|_v ^ (1 / 2)`, with `ϖ` the generator of the different. -/
lemma inv_unitSphereMass_le_pow {l : ℕ} (hl_le : l ≤ D.r) (v : D.Φ) :
    (D.unitSphereMass l v)⁻¹ ≤ D.x ^ (18 * l) := by
  -- With `w = |ϖ|_v` we have `w ^ (l - 1 / 2) ≤ w ^ l`, `(l - 1)! ≤ r ^ l` and `w r ≤ x ^ 18`.
  have hw_one : 1 ≤ v (P.deltaE D.towerExp).val := D.le_of_hasLogBound
  have hw_upper : v (P.deltaE D.towerExp).val * D.r ≤ D.x ^ 18 := D.le_of_hasLogBound
  rw [unitSphereMass, inv_div]
  set w : ℝ := v (P.deltaE D.towerExp).val
  have h_rpow : w ^ (l - 1 / 2 : ℝ) ≤ w ^ l :=
    (rpow_le_rpow_of_exponent_le hw_one (by linarith)).trans_eq (rpow_natCast w l)
  have h_factorial : ((l - 1).factorial : ℝ) ≤ D.r ^ l := mod_cast
    (Nat.factorial_le (l.sub_le 1)).trans (l.factorial_le_pow.trans (Nat.pow_le_pow_left hl_le l))
  calc w ^ (l - 1 / 2 : ℝ) * (l - 1).factorial / (2 * π) ^ l
      ≤ w ^ (l - 1 / 2 : ℝ) * (l - 1).factorial :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith [two_le_pi]))
    _ ≤ w ^ l * D.r ^ l := by gcongr
    _ = (w * D.r) ^ l := (mul_pow w D.r l).symm
    _ ≤ (D.x ^ 18) ^ l := by gcongr
    _ = D.x ^ (18 * l) := (pow_mul D.x 18 l).symm

/-- The rank `r` of the data equals `k + (2 ϱ + 1)`, where `k` is the smaller rank of the data and
`ϱ` the number of hyperbolic planes. -/
lemma r_eq_k_add_two_mul_varrho_add_one : D.r = D.k + (2 * D.ϱ + 1) := by
  linarith [D.r_add_one, D.m_eq_two_mul_varrho_add_two]

/-- For the ranks `k ≤ r` of the data there are `2 ϱ + 1` integers `i` with `k ≤ i < r`, where `ϱ`
is the number of hyperbolic planes. -/
lemma cast_card_Ico_k_r : ((Ico D.k D.r).card : ℝ) = 2 * D.ϱ + 1 := by
  simp [D.r_eq_k_add_two_mul_varrho_add_one]

/-- The number `fr_v = N ^ k sph_{k+1} ⋯ sph_r` is at least `b ^ (-(ϱ + 1) r)` at every infinite
place `v`. -/
lemma inv_pow_le_frameMass (v : D.Φ) : (D.b ^ ((D.ϱ + 1) * D.r))⁻¹ ≤ D.frameMass v := by
  -- Each of the `r - k = 2 ϱ + 1` sphere masses is at least `x ^ (-18 r)`, and `x ^ 36 ≤ b`.
  have hx_one : 1 ≤ D.x := D.le_of_hasLogBound
  have h_scale : D.x ^ 36 ≤ D.b := D.le_of_hasLogBound
  have h_card : (Ico D.k D.r).card = 2 * D.ϱ + 1 := mod_cast D.cast_card_Ico_k_r
  have h_factor (i : ℕ) (hi : i ∈ Ico D.k D.r) :
      (D.x ^ (18 * D.r))⁻¹ ≤ D.unitSphereMass (i + 1) v := by
    have hi_lt : i < D.r := (mem_Ico.mp hi).2
    refine inv_le_of_inv_le₀ (D.unitSphereMass_pos (i + 1) v) ?_
    calc (D.unitSphereMass (i + 1) v)⁻¹ ≤ D.x ^ (18 * (i + 1)) :=
          D.inv_unitSphereMass_le_pow hi_lt v
      _ ≤ D.x ^ (18 * D.r) := pow_le_pow_right₀ hx_one (Nat.mul_le_mul_left 18 hi_lt)
  have h_exponent : 18 * D.r * (2 * D.ϱ + 1) ≤ 36 * ((D.ϱ + 1) * D.r) := by nlinarith
  calc (D.b ^ ((D.ϱ + 1) * D.r))⁻¹ ≤ ((D.x ^ 36) ^ ((D.ϱ + 1) * D.r))⁻¹ := by gcongr
    _ ≤ ((D.x ^ (18 * D.r)) ^ (2 * D.ϱ + 1))⁻¹ := by
      rw [← pow_mul, ← pow_mul]
      gcongr
    _ = ∏ _i ∈ Ico D.k D.r, (D.x ^ (18 * D.r))⁻¹ := by rw [prod_const, h_card, inv_pow]
    _ ≤ ∏ i ∈ Ico D.k D.r, D.unitSphereMass (i + 1) v :=
      prod_le_prod₀ (fun _ _ ↦ by positivity) h_factor
    _ ≤ D.frameMass v := le_mul_of_one_le_left
      (prod_nonneg fun _ _ ↦ (D.unitSphereMass_pos _ v).le) (mod_cast pow_pos D.N_prime.pos _)

/-- The logarithm of the product of the sphere masses `sph_{i+1}` over the `f` infinite places is
`-f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`, with `rd` the root discriminant of `E`. -/
lemma log_prod_unitSphereMass (i : ℕ) :
    log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) =
      -(D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))) := by
  have h_different : ∏ v : D.Φ, v (P.deltaE D.towerExp).val ^ ((i + 1 : ℕ) - 1 / 2 : ℝ) =
      (D.rootDisc ^ D.f) ^ ((i + 1 : ℕ) - 1 / 2 : ℝ) := by
    rw [Real.finsetProd_rpow _ _ fun v _ ↦ apply_nonneg v _, P.prod_deltaE_eq_rootDiscr_pow]
  have rd_pos : 0 < D.rootDisc := rootDiscr_pos D.E
  have h_prod : ∏ v : D.Φ, D.unitSphereMass (i + 1) v = ((2 * π) ^ (i + 1)) ^ D.f /
      ((D.rootDisc ^ D.f) ^ ((i + 1 : ℕ) - 1 / 2 : ℝ) * i.factorial ^ D.f) := by
    simp only [unitSphereMass, prod_div_distrib, prod_mul_distrib, h_different, prod_const,
      card_univ, Nat.add_sub_cancel]
  simp (disch := positivity) only [h_prod, log_div, log_mul, log_rpow, log_pow]
  push_cast
  ring

/-- The product of the sphere masses `sph_{i+1}` over the infinite places is `mass_i / mass_{i+1}`
up to a factor close to one: the logarithms differ by at most `2 / 2 ^ ϱ` for `i ≥ k`. -/
lemma abs_log_prod_unitSphereMass_sub_le {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) - (log (mass D.E i) - log (mass D.E (i + 1)))| ≤
      2 / 2 ^ D.ϱ := by
  have h_places : 8 * D.f ≤ 2 ^ D.ϱ := D.nat_le_of_hasLogBound
  have h_rank : 4 * D.ϱ + 12 ≤ D.k := D.nat_le_of_hasLogBound
  rw [log_prod_unitSphereMass, ← neg_sub (log (mass D.E (i + 1))), neg_sub_neg]
  exact abs_log_mass_ratio_sub_le D.E i D.ϱ h_places (h_rank.trans hi)

lemma prod_unitSphereMass_pos (l : ℕ) : 0 < ∏ v : D.Φ, D.unitSphereMass l v :=
  prod_pos fun v _ ↦ D.unitSphereMass_pos l v

/-- The product of the sphere masses `sph_{k+1}, …, sph_r` over all infinite places is positive. -/
lemma prod_prod_unitSphereMass_pos :
    0 < ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v :=
  prod_pos fun i _ ↦ D.prod_unitSphereMass_pos (i + 1)

/-- The product of `fr_v = D.frameMass v = N ^ k sph_{k+1} ⋯ sph_r` over the `f = D.f` infinite
places `v` in `D.Φ` equals `(N ^ k) ^ f` times the product, over `k ≤ i < r`, of the products of
`sph_{i+1}` over the infinite places. -/
lemma prod_frameMass_eq_mul_prod :
    ∏ v : D.Φ, D.frameMass v =
      (D.N ^ D.k) ^ D.f * ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v := by
  simp only [frameMass, prod_mul_distrib, prod_const, card_univ]
  rw [prod_comm]

/-- The product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite places is at most
`(1 + b⁻⁹) (1 - N ^ (-k)) ^ (2 f) N ^ (k f) mass_k / mass_r`. The statement has `mass_r` and the
factor `(1 - N ^ (-k)) ^ (2 f)` moved to the left side. -/
lemma prod_frameMass_mul_le :
    (∏ v : D.Φ, D.frameMass v) * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
      (1 + D.b⁻¹ ^ 9) * ((D.N ^ D.k) ^ D.f * mass D.E D.k) := by
  -- Take logarithms: the product of the `sph_{i+1}` is `mass_i / mass_{i+1}` up to a small error,
  -- and these ratios telescope.
  let sphereProd : ℝ := ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v
  have sphereProd_pos : 0 < sphereProd := D.prod_prod_unitSphereMass_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have ratio_pos : (0 : ℝ) < D.N ^ D.k / (D.N ^ D.k - 1) := div_pos
    (mod_cast pow_pos D.N_prime.pos _)
    (sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne'))
  have log_sphereProd_add_le : log (mass D.E D.r) - log (mass D.E D.k) + log sphereProd ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
    rw [log_prod fun i _ ↦ (D.prod_unitSphereMass_pos (i + 1)).ne',
      ← sum_Ico_sub (fun i : ℕ ↦ log (mass D.E i)) D.k_le_r, ← sum_add_distrib]
    refine (sum_le_sum fun i hi ↦ ?_).trans D.sum_two_div_two_pow_le_log_sub
    linarith [le_of_abs_le (D.abs_log_prod_unitSphereMass_sub_le (mem_Ico.mp hi).1)]
  have h_ratio : D.f * log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f * (2 / D.N) :=
    mul_le_mul_of_nonneg_left D.log_pow_div_pow_sub_one_le D.f.cast_nonneg
  have sphereProd_mul_mass_le :
      sphereProd * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
        (1 + D.b⁻¹ ^ 9) * mass D.E D.k := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  rw [D.prod_frameMass_eq_mul_prod]
  linear_combination ((D.N : ℝ) ^ D.k) ^ D.f * sphereProd_mul_mass_le

/-- For the ranks `k` and `r = k + 2 ϱ + 1` of the data, the sum of the integers `i` with
`k ≤ i < r` is `(2 ϱ + 1) (k + ϱ)`, where `ϱ` is the number of hyperbolic planes. -/
lemma sum_Ico_k_r_cast : ∑ i ∈ Ico D.k D.r, (i : ℝ) = (2 * D.ϱ + 1) * (D.k + D.ϱ) := by
  have h_gauss : (∑ i ∈ range (2 * D.ϱ + 1), i) * 2 = (2 * D.ϱ + 1) * (2 * D.ϱ) :=
    sum_range_id_mul_two (2 * D.ϱ + 1)
  rw [← Nat.cast_sum _ fun i : ℕ ↦ i, sum_Ico_eq_sum_range, D.r_eq_k_add_two_mul_varrho_add_one,
    add_tsub_cancel_left, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  norm_cast
  linarith

/-- The logarithm of the product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite
places, as a linear form in the logarithms of `N`, `2`, `π`, the root discriminant and the `i!`. -/
lemma log_prod_frameMass :
    log (∏ v : D.Φ, D.frameMass v) =
      D.f * (D.k * log D.N - ∑ i ∈ Ico D.k D.r, log i.factorial + (2 * D.ϱ + 1) *
        ((D.k + D.ϱ + 1) * (log 2 + log π) - (D.k + D.ϱ + 1 / 2) * log D.rootDisc)) := by
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  rw [prod_frameMass_eq_mul_prod, log_mul (by positivity) D.prod_prod_unitSphereMass_pos.ne',
    log_prod fun i _ ↦ (D.prod_unitSphereMass_pos (i + 1)).ne', log_pow, log_pow]
  simp only [log_prod_unitSphereMass, sum_neg_distrib, ← mul_sum]
  have h_sum : ∑ i ∈ Ico D.k D.r,
      ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)) =
        ∑ i ∈ Ico D.k D.r, log i.factorial + (2 * D.ϱ + 1) *
          ((D.k + D.ϱ + 1 / 2) * log D.rootDisc - (D.k + D.ϱ + 1) * log (2 * π)) := by
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
      sum_Ico_k_r_cast, cast_card_Ico_k_r]
    ring
  rw [h_sum, log_mul two_ne_zero pi_ne_zero]
  ring

/-- The logarithm of `c_G = vol U(k) (2 π ^ k / (k - 1)!) / vol U(r)`, the constant of the open
cell, as a linear form in the logarithms of `2`, `π` and the factorials. Here `vol U(j)` is the
volume of the compact unitary group. The shape `D.shape` records the number `ϱ` of hyperbolic planes
and an index set with `k` elements. -/
lemma log_openCellConst :
    log D.shape.openCellConst =
      log 2 + D.k * log π - log (D.k - 1).factorial + ∑ i ∈ Ico D.k D.r, log i.factorial -
        (2 * D.ϱ + 1) * (log 2 + (D.k + D.ϱ + 1) * log π) := by
  have h_vol : volU D.r = volU D.k * ∏ i ∈ Ico D.k D.r, 2 * π ^ (i + 1) / i.factorial := by
    simp only [volU, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
      prod_range_mul_prod_Ico _ D.k_le_r]
  have h_cell : D.shape.openCellConst = (∏ i ∈ Ico D.k D.r, 2 * π ^ (i + 1) / i.factorial)⁻¹ *
      (2 * π ^ D.k / (D.k - 1).factorial) := by
    rw [openCellConst, Shape.k, Shape.r, card_X₀, card_rowIndex, h_vol,
      div_mul_cancel_left₀ (volU_pos _).ne', sphereDensity, one_pow, mul_one]
  rw [h_cell, log_mul (by positivity) (by positivity), log_inv, log_prod fun i _ ↦ by positivity]
  simp (disch := positivity) only [log_div, log_mul, log_pow, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, sum_const, nsmul_eq_mul, Nat.cast_succ, sum_Ico_k_r_cast, cast_card_Ico_k_r]
  ring

/-- The product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite places `v` of `E`
satisfies `(∏ fr_v) c_G ^ f |disc E| ^ (ϱ / 2) = c_S N ^ (2 k f) vol(Ô) ^ (ϱ + 1 + 2 ϱ (ϱ + k))`. -/
lemma prod_frameMass_mul_openCellConst_eq :
    (∏ v : D.Φ, D.frameMass v) *
        (D.shape.openCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2) =
      D.filling.siegelConst * ((D.N ^ D.k) ^ D.f) ^ 2 *
        volÔ D.E ^ (D.ϱ + 1 + 2 * (D.ϱ * (D.ϱ + D.k))) := by
  -- Both sides are positive, and their logarithms are linear in those of `2`, `π`, `N`, the root
  -- discriminant and the factorials.
  have rd_pos : 0 < D.rootDisc := rootDiscr_pos D.E
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have frame_pos : 0 < ∏ v : D.Φ, D.frameMass v := prod_pos fun v _ ↦ D.frameMass_pos v
  have cell_pos : 0 < D.shape.openCellConst := D.shape.openCellConst_pos
  have h_root : √√|(NumberField.discr D.E : ℝ)| = √(D.rootDisc ^ D.f) := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (by positivity)]
  have h_siegel : D.filling.siegelConst = (π ^ D.k / (D.k - 1).factorial / D.N ^ D.k) ^ D.f *
      √(D.rootDisc ^ D.f) * ((D.rootDisc / 2) ^ D.f)⁻¹ ^ D.k := by
    rw [siegelConst, volÔ_eq, h_root, Shape.k, card_X₀, show D.filling.N = D.N from rfl]
  rw [h_siegel, volÔ_eq, h_root]
  refine log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_inv, log_sqrt,
    log_prod_frameMass, log_openCellConst]
  push_cast
  ring

end New.Data

end

end GrhPort5

-- Lib.Weil.DualPair.Flip
section GrhPort6

/-!
# Flipping a dual pair by adjoints: Weil actions and theta kernels modulo ideals

For hermitian spaces `V`, `W`, the Weil representation on the data space of `Hom(V, W)` gives the
action `New.pairWeil V W` of the two unitary groups and the theta kernel `New.pairTheta V W`.
Taking adjoints identifies this pair with the pair `(W, V⁻)`, where `V⁻ = New.Seesaw.flipSpace V`
has the signs opposite to those of `V`. This file gives the effect of the adjoint on Weil actions,
on theta kernels and on the polynomial vectors of the Fock model (`New.flipPoly`). For theta
kernels `New.modKernel` built from functions on matrices modulo an ideal `𝔪`, the flip is expressed
by a finite Fourier transform.

## Main definitions and results

* `New.flipCoords`: the adjoint, twisted by the idele `New.flipIdele`, as a change of coordinates
  `New.CoordChange`; it depends on a unit `c` of `Ô` with `c̄ c = -1`. `New.Seesaw.flipSpace` is the
  opposite space `V⁻`.
* `New.flipCoords_map_pairWeil`, `New.exists_theta_flipCoords_map_eq_mul`,
  `New.flipCoords_map_schrodingerOp`: it intertwines the actions of the pairs once the characters
  are changed, keeps the theta functional up to a number of modulus one, and moves a datum to the
  conjugate places.
* `New.exists_pairTheta_flip`: the resulting identity of theta kernels, after a change of point.
* `New.Modulus.exists_modKernel_flip`: a kernel `New.modKernel` of (V, S) as a constant times a
  kernel of (S, T), where V has the signs opposite to T.
* `New.Exchange.exists_conj_modKernel_eq_swap`: the complex conjugate of a kernel of (S, T) as a
  kernel of (T, S).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄; its restriction to the norm-one ideles is
  `New.WeilData.upsilonU1`.
* `New.Modulus`: a nonzero ideal 𝔪 of O_E prime to its complex conjugate; `𝔪.ResidueRing` is O_E/𝔪,
  `𝔪.generator` a finite idele generating 𝔪 in Ô, equal to 1 off 𝔪, and `𝔪.primAddChar` the
  primitive additive character x ↦ ψ_f(ȷαᾱ x / 𝔪.generator) of O_E/𝔪.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = χ_{a,b}(g, h) ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)), where
  χ_{a,b}(g, h) = a(det h) b(det g)⁻¹ is `New.pairChar`. The theta kernel `New.pairTheta` S T a b f
  (g, h) is θ(ω_{a,b}(g, h) f), where θ is the theta functional `New.Space.θ`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New

/-!
## The adjoint flip on Weil actions and theta kernels

The change of coordinates `New.flipCoords`, its effect on Weil actions and theta kernels, the
opposite space `New.Seesaw.flipSpace`, and its effect on the polynomial vectors of the Fock model
(`New.flipPoly`, `New.realMap_flipCoords_polyVector`).
-/

section Flip

open NumberField Matrix WeilData Fock stdLattice Fintype CoordChange G Int Weil MvPolynomial

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  {s : n → ℤˣ} {t t' : a → ℤˣ} {c : (Ô E)ˣ} (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
  (V : Space E a t) (W : Space E n s) (V' : Space E a t')

/-- For a unit `c` of `Ô` and a sign `t`, the idele with component `t` at every infinite place and
finite part `c α / ᾱ`, where `α` is the finite idele of the Weil data. -/
@[simps! -isSimp val]
def flipIdele (c : (Ô E)ˣ) (t : ℤˣ) : (𝔸 E)ˣ :=
  MulEquiv.prodUnits.symm (t.map (castRingHom (InfinitePlace E → ℂ)).1, c.map (Ô E).subtype * α *
    star α⁻¹)

/-- For a unit c of Ô with c̄c = −1 (hypothesis `hc`) and signs t′ = −t (hypothesis `ht`), the
change of coordinates x ↦ (1, cα/ᾱ) ε_s xᴴ ε_t, where ε_s, ε_t are the standard diagonal forms of
the signs (`New.flipCoords_apply`). On points it goes from signs t′_i s_j to signs s_j t_i. It
carries functions from signs s_j t_i to signs t′_i s_j. -/
def flipCoords : CoordChange E (.id ℂ) (homSigns t s) (homSigns s t') where
  φ := starCoordEquiv (.prodComm ..) (flipIdele c ∘ homSigns t s)
  realEquiv :=
    starCoordEquiv (.prodCongr 1 (.prodComm ..)) fun i ↦ .map (castRingHom ℂ) (homSigns t s i.2)
  finEquiv := starCoordEquiv (.prodComm ..) fun _ ↦ c.map (Ô E).subtype
  apply_adelicSum := by
    -- In the finite part the factors `star α` and `star α⁻¹` cancel.
    simp [adelicSum, val_scaleIdele_fst, val_scaleIdele_snd, ← mul_assoc, mul_comm,
      starCoordEquiv, val_flipIdele, _root_.funext_iff, Prod.ext_iff]
    grind [star_mul', star_one, α.mul_inv]
  beta_realEquiv := by
    -- Conjugation exchanges the two sums in the exponent, and `t' = -t` changes their signs.
    simp [ht, realHeisenberg, signMatrix, dotProduct, Finset.sum_comm (γ := a), ← mul_assoc,
      ← cast_mul,
      mul_comm, pairSign, mulVec_diagonal, sum_prod_type, starCoordEquiv]
    grind
  vac_realEquiv := by
    simp [dotProduct, Finset.sum_comm (γ := a), ← mul_assoc, ← cast_mul, mul_comm, realVac,
      starCoordEquiv, sum_prod_type]
  selfDualAddChar_finEquiv := by
    -- The sign from `star c * c = -1` is made up for by `selfDualAddChar_star`.
    simp_all [dotProduct, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc,
      mul_comm, ← selfDualAddChar_star, star_half, starCoordEquiv, sum_prod_type]
  dot_finEquiv := by
    simp_all [dotProduct, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc,
      mul_comm, starCoordEquiv, sum_prod_type]
  finEquiv_mem x := by
    -- Both the unit `c` and conjugation preserve `Ô E`.
    erw [Submodule.smul_mem_iff' _ c]
    simp [intVectors, stdLattice]
    grind [star_star, star_mem_Ô]

/-- For a unit `c` of `Ô E` with c̄c = −1 and signs `t' = -t`, the map `φ` of the change of
coordinates `flipCoords` is computed as follows. It reads a vector `x` on pairs in `a × n` as a
matrix and sends it to ε_s xᴴ ε_t, where ε_s = `stdForm E s` and ε_t = `stdForm E t` are diag(s) and
diag(t) at the infinite places and the identity at the finite places. It then scales by the idele
`flipIdele c 1` (1 at the infinite places, cα/ᾱ at the finite places, α from the Weil data) and
reads the result back as a vector on pairs. -/
lemma flipCoords_apply (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t) (x : a × n → 𝔸 E) :
    (flipCoords (s := s) hc ht).φ x =
      matrixToVec ((flipIdele c 1).1 • (stdForm E s * (vecToMatrix x)ᴴ * stdForm E t)) := by
  simp [flipCoords, stdForm, matrixToVec, vecToMatrix, field, starCoordEquiv, pairSign,
    val_flipIdele, _root_.funext_iff, Prod.ext_iff]

/-- Let V, W be spaces of ranks |a| and |n|, let V' have the signs opposite to those of V, and let c
be a unit of Ô with c̄c = −1. Transport by `New.flipCoords` is the change of coordinates x ↦ (1,
cα/ᾱ) ε_s xᴴ ε_t, where α is the idele of the Weil data and ε are the diagonal sign forms. It sends
ω(g, h) f of the pair (V, W) to the value at (h, g) of `New.pairChar` for υ^|n| and υ^|a|, times
ω(h, g⁻) of the pair (W, V') applied to the transported f. Here ω(g, h) is the Weil action of
`New.G.onHom` (g, h), υ is `New.WeilData.upsilonU1`, and g⁻ = `New.G.neg` g has the matrix of g, in
the group of the opposite signs. -/
lemma flipCoords_map_omega (hc : star (c : 𝔸f E) * c = -1) (V : Space E a t) (W : Space E n s)
    {V' : Space E a (-t)} (g : G E t) (h : G E s) (f : 𝒮 (V.hom W)) :
    (flipCoords hc rfl).map ((V.hom W).ω (onHom (g, h)) f) =
      pairChar (upsilonU1 ^ card n) (upsilonU1 ^ card a) (h, g) •
        (W.hom V').ω (onHom (h, G.neg g)) ((flipCoords hc rfl).map f) := by
  -- The flip turns `onHom (h, neg g)` into `onHom (g, h)`, so by `map_omega` it intertwines the two
  -- Weil representations up to the ratio of the multipliers `weilMultiplier`.
  have h_mulVec (x : a × n → 𝔸 E) :
      (flipCoords (s := s) (t := t) hc rfl).φ ((onHom (h, neg g)).adeleMatrix *ᵥ x) =
        (onHom (g, h)).adeleMatrix *ᵥ (flipCoords (s := s) (t := t) hc rfl).φ x := by
    -- `↓`: `onHom_mulVec` must apply before the simp set unfolds `onHom` to a Kronecker product.
    simp [↓onHom_mulVec, flipCoords_apply, adeleMatrix_inv, Matrix.mul_assoc, -matrixToVec_smul]
  suffices h_ratio : weilMultiplier (onHom (g, h)) =
      pairChar (upsilonU1 ^ card n) (upsilonU1 ^ card a) (h, g) *
        weilMultiplier (onHom (h, neg g)) from
    map_omega _ h_mulVec h_ratio f
  -- `onHom (h, neg g)` is the reindexed transpose of `neg (onHom (g, h))⁻¹`, so they have the same
  -- `weilMultiplier`: its finite factor and the principal minors of its real factors do not see
  -- transposition or reindexing.
  have Δ_transpose : weilMultiplier (onHom (h, neg g)) = weilMultiplier (neg (onHom (g, h))⁻¹) := by
    let swap : Matrix (n × a) (n × a) (𝔸f E) →+* Matrix (a × n) (a × n) (𝔸f E) :=
      (reindexRingEquiv (𝔸f E) (Equiv.prodComm n a)).toRingHom
    have h_fin_eq : (((onHom (h, neg g)).2 : GL (a × n) (𝔸f E)) : Matrix (a × n) (a × n) (𝔸f E)) =
        ((Units.map swap.toMonoidHom ((neg (onHom (g, h))⁻¹).2 : GL (n × a) (𝔸f E)) :
          GL (a × n) (𝔸f E)) : Matrix (a × n) (a × n) (𝔸f E))ᵀ := ext fun _ _ ↦ mul_comm ..
    have h_le : (Ô E).matrix ≤ (Ô E).matrix.comap swap := by tauto
    rw [weilMultiplier, finMultiplier, IsSaturating.glMultiplier_transpose
      ((saturatingElem _).property.map_of_le_comap swap h_le) h_fin_eq]
    congrm (∏ w, starRingEnd ℂ ?_) * chiFin $(Units.ext (det_reindex_self ..))
    rw [← principalMinor_submatrix (.prodComm ..), ← principalMinor_transpose]
    congr!
    · exact ext fun _ _ ↦ mul_comm ..
    · simp [mul_comm, pairSign]
  -- So `conj_weilMultiplier_of_eq_neg` at `(onHom (g, h))⁻¹` is the required ratio, as inversion
  -- conjugates `weilMultiplier`.
  simpa [Δ_transpose, det_onHom, weilMultiplier_inv]
    using conj_weilMultiplier_of_eq_neg rfl (onHom (g, h))⁻¹.adeleMatrix_neg

/-- The opposite space of the space V with matrix J and point x: it has matrix −J and the opposite
signs. Its point is x scaled by the idele (1, ūᾱ/α), where u = `New.Weil.normNegOne` is a fixed
unit of Ô with ūu = −1. -/
@[simps -isSimp]
def Seesaw.flipSpace : Space E a (-t) where
  J := -V.J
  x := .scalar a (star (flipIdele normNegOne 1)) * V.x
  gram_point := by
    -- The scalar is `1` at the infinite places, where the signs change with `J`; its finite part
    -- has norm `-1`, which makes up for the sign of `-J`.
    simp [Matrix.map_neg, V.gram_point, stdForm, ← smul_eq_diagonal_mul, ← diagonal_smul,
      val_flipIdele, Prod.ext_iff, _root_.funext_iff]
    grind [star_normNegOne_mul_self, star_mul, star_one, α.mul_inv]

/-- The adjoint intertwines the actions of the pairs. Let V, W be spaces of ranks |a| and |n|, and
let V' have the signs opposite to those of V. Transport by `New.flipCoords` takes ω_{a',b}(g, h) of
the pair (V, W) to ω_{b⁻¹υ^|n|, a'⁻¹υ^|a|}(h, g⁻) of the pair (W, V'); these are the characters that
belong to the inverse splitting characters. Here ω is `New.pairWeil`, υ is
`New.WeilData.upsilonU1` and g⁻ = `New.G.neg` g has the matrix of g. -/
lemma flipCoords_map_pairWeil (hc : star (c : 𝔸f E) * c = -1) (V : Space E a t) (W : Space E n s)
    (V' : Space E a (-t)) (a' b : AutChar E) (g : G E t) (h : G E s) (f : 𝒮 (V.hom W)) :
    (flipCoords hc rfl).map (pairWeil V W a' b (g, h) f) =
      pairWeil W V' (b⁻¹ * upsilonU1 ^ card n) (a'⁻¹ * upsilonU1 ^ card a) (h, G.neg g)
        ((flipCoords hc rfl).map f) := by
  -- The powers of `upsilonU1` in the new characters give the factor of `flipCoords_map_omega`.
  have h_char : pairChar a' b (g, h) * pairChar (upsilonU1 ^ card n) (upsilonU1 ^ card a) (h, g) =
      pairChar (b⁻¹ * upsilonU1 ^ card n) (a'⁻¹ * upsilonU1 ^ card a) (h, G.neg g) := by
    simp [field]
  rw [pairWeil_apply, pairWeil_apply, map_smul, flipCoords_map_omega, smul_smul, h_char]

/-- The adjoint keeps the theta functional up to a number of modulus one. Let E be a CM field with
Weil data and finite idele α, and let c be a unit of Ô with c̄c = −1. Let V' have the signs t′ = −t
opposite to those of V, and let its point be `star (flipIdele c 1) • x_V`, that is, x_V multiplied
by 1 at the infinite places and by conj(cα/ᾱ) at the finite places.

Then there is z ∈ ℂ with ‖z‖ = 1 such that θ(f^φ) = z θ(f) for all f in 𝒮(Hom(V, W)). Here f^φ on
Hom(W, V') is the transport of f by φ = `New.flipCoords`. -/
lemma exists_theta_flipCoords_map_eq_mul
    (hV' : (V'.x : Matrix a a (𝔸 E)) = star (flipIdele c 1 : 𝔸 E) • V.x) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ f : 𝒮 (V.hom W), (W.hom V').θ ((flipCoords hc ht).map f) = z * (V.hom W).θ f := by
  -- The flip matches rational points: the adjoint of a rational matrix `ξ` is `V.J⁻¹ * ξᴴ * W.J`.
  have h_ratVectors (x : a × n → 𝔸 E)
      (hx : (flipCoords (s := s) hc ht).φ x ∈ (V.hom W).ratVectors) :
      (1 : G E (homSigns s t')) • x ∈ (W.hom V').ratVectors := by
    obtain ⟨ξ, hξ⟩ := V.mem_ratVectors_hom.1 hx
    refine W.mem_ratVectors_hom.2 ⟨V.J⁻¹ * ξᴴ * W.J, ?_⟩
    simp_all [← conjTranspose_map_toAdele, V.map_J_inv, W.map_J, flipCoords_apply,
      conjTranspose_nonsing_inv, Matrix.mul_assoc, -matrixToVec_smul]
  -- Hence the two theta functionals are proportional, by the uniqueness of theta functionals.
  obtain ⟨z, hz, hθ⟩ :=
    (flipCoords hc ht).exists_theta_omega_map (V.hom W) (W.hom V') 1 h_ratVectors
  have hz_ne : z ≠ 0 := fun hz_zero ↦ by simp [hz_zero] at hz
  refine ⟨z⁻¹, by rw [norm_inv, hz, inv_one], fun f ↦ ?_⟩
  simpa [eq_inv_mul_iff_mul_eq₀ hz_ne] using (hθ f).symm

/-- The adjoint moves a datum to the conjugate places. Let `A` be a set of finite places disjoint
from its conjugate and `Ψ` a Schwartz–Bruhat function above `A`. Transport by `New.flipCoords`
sends the vector named by `Ψ` at `A` on the vacuum of Hom(V, W) to the vector named by
`y ↦ Ψ (c yᴴ)` at the conjugate of `A` on the vacuum of Hom(W, V'). -/
lemma flipCoords_map_schrodingerOp {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (Ψ : (n × a → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat A Ψ] :
    (flipCoords hc ht).map ((V.hom W).schrodingerOp A Ψ (V.hom W).vacElem) =
      (W.hom V').schrodingerOp (star ⁻¹' A)
        (fun y : a × n → 𝔸f E ↦ Ψ (matrixToVec ((c : 𝔸f E) • (vecToMatrix y)ᴴ)))
          (W.hom V').vacElem := by
  have h_apply (y : a × n → 𝔸f E) :
      (flipCoords (s := s) hc ht).finEquiv y = matrixToVec ((c : 𝔸f E) • (vecToMatrix y)ᴴ) := rfl
  have hA_star : (star ⁻¹' A).IsConjDisjoint := by
    have h : star ⁻¹' (star ⁻¹' A) = A := by ext x; simp
    show Disjoint (star ⁻¹' A) (star ⁻¹' (star ⁻¹' A))
    rw [h]
    exact Disjoint.symm hA
  -- The finite part carries the part at the conjugate of a set of places to the part at that set.
  have h_idem (B : Set (FinPlace E)) (y : a × n → 𝔸f E) :
      (flipCoords (s := s) hc ht).finEquiv (idem (star ⁻¹' B) • y) =
        idem B • (flipCoords (s := s) hc ht).finEquiv y := by
    rw [← star_idem B]
    simp [h_apply, matrixToVec, vecToMatrix, _root_.funext_iff, mul_left_comm]
  have h_conjClosure : (star ⁻¹' A).conjClosure = star ⁻¹' A.conjClosure := by
    simp [Set.conjClosure]
  refine map_schrodingerOp _ (h_idem A) (fun y ↦ ?_) hA hA_star
  rw [h_conjClosure, h_idem]

/-- The adjoint followed by a change of point. Let V, W be spaces of ranks |a| and |n|, let V' be a
space with the signs t′ = −t opposite to those of V, and let l in the group of V' satisfy
x_{V'} l = (1, conj(cα/ᾱ)) x_V on the points. For each character b there is a z of modulus one such
that θ^{W,V'}_{b⁻¹υ^|n|, a'⁻¹υ^|a|}(f^φ)(h, g') = z θ^{V,W}_{a',b}(f)(g, h)
for all characters a', data f, and g, h, g' where g' has the matrix l g. Here θ is `New.pairTheta`,
υ is `New.WeilData.upsilonU1` and f^φ is the transport of f by φ = `New.flipCoords`. -/
lemma exists_pairTheta_flip (l : G E t')
    (hl : (V'.x : Matrix a a (𝔸 E)) * l.adeleMatrix = star (flipIdele c 1 : 𝔸 E) • V.x)
      (b : AutChar E) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ (a' : AutChar E) (f : 𝒮 (V.hom W)) (g : G E t) (h : G E s) (g' : G E t'),
        g'.adeleMatrix = l.adeleMatrix * g.adeleMatrix →
        pairTheta W V' (b⁻¹ * upsilonU1 ^ card n) (a'⁻¹ * upsilonU1 ^ card a)
            ((flipCoords hc ht).map f) (h, g') =
          z * pairTheta V W a' b f (g, h) := by
  subst ht
  -- The space `V'.move l` has the point that the adjoint asks for.
  obtain ⟨z, hz, hθ⟩ := exists_theta_flipCoords_map_eq_mul hc rfl V W (V'.move l) hl
  let b' : AutChar E := b⁻¹ * upsilonU1 ^ card n
  refine ⟨b'.val l.det * z, by simp [Circle.norm_coe, hz], fun a' f g h g' hg' ↦ ?_⟩
  let a'' : AutChar E := a'⁻¹ * upsilonU1 ^ card a
  let f' : 𝒮 (W.hom V') := (flipCoords hc rfl).map f
  obtain rfl : g' = l * neg g := ext_adeleMatrix (by simpa using hg')
  have h_adjoint :
      pairTheta W (V'.move l) b' a'' f' (h, neg g) = z * pairTheta V W a' b f (g, h) := by
    unfold pairTheta
    rw [← hθ, flipCoords_map_pairWeil]
    rfl
  -- Move the point back by `l`.
  have hW : W.move 1 = W := by simp [Space.move]
  have h_move : pairTheta (W.move 1) (V'.move l) b' a'' f' (h, neg g) =
      (b'.val l.det : ℂ)⁻¹ * pairTheta W V' b' a'' f' (h, l * neg g) := by
    simpa using Space.pairTheta_move W V' b' a'' 1 h l (neg g) f'
  rw [hW] at h_move
  rw [mul_assoc, ← h_adjoint, h_move, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

/-- The ℂ-algebra map on polynomials sending the variable X_(τ,i,j) to −s_i t_j X_(τ,j,i):
transposition with signs. -/
def flipPoly (t : a → ℤˣ) (s : n → ℤˣ) :
    MvPolynomial (InfinitePlace E × n × a) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × a × n) ℂ :=
  bind₁ fun p : InfinitePlace E × n × a ↦ (homSigns (-t) s p.2 : ℂ) • X (R := ℂ) (p.1, p.2.swap)

/-- The archimedean part `New.CoordChange.realMap` of `New.flipCoords` sends the Fock vector of a
polynomial `P` to the Fock vector of `New.flipPoly t' s P`. -/
lemma realMap_flipCoords_polyVector (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
    (P : MvPolynomial (InfinitePlace E × n × a) ℂ) :
    (flipCoords (s := s) hc ht).realMap (polyVector (realSigns E (homSigns t s)) P) =
      polyVector (realSigns E (homSigns s t')) (flipPoly t' s P) := by
  -- The real part of `flipCoords` fixes the Gaussian, so it suffices to compare the points at which
  -- `P` is evaluated: the coordinates `holomorphicCoord` are swapped and multiplied by signs.
  ext x
  have h_coord :
      holomorphicCoord (realSigns E (homSigns t s)) ((flipCoords (s := s) hc ht).realEquiv x) =
        fun i ↦ -(s i.2.1 * t' i.2.2 *
          holomorphicCoord (realSigns E (homSigns s t')) x (i.1, i.2.swap)) := by
    aesop (add simp [holomorphicCoord_eq, flipCoords, mul_comm, starCoordEquiv, pairSign,
      units_ne_iff_eq_neg])
  simp [realMap, ← aeval_eq_eval, aeval_bind₁, ↓vac_realEquiv, flipPoly, h_coord, pairSign]

end Flip

/-!
## Flipped and conjugate theta kernels modulo an ideal

A theta kernel `New.modKernel` S T a b 𝔪 D P g h is attached to spaces S, T, characters a, b of
[U(1)], a function D on matrices modulo 𝔪 and a polynomial P. A kernel of one pair is written as a
constant times a kernel of the reversed pair.

The idea: the indicator of a class modulo 𝔪 comes from a translate of the vacuum, and after the flip
this translate is the datum of an additive character modulo 𝔪. Throughout υ is
`New.WeilData.upsilonU1`, and a constant is controlled only through the square of its modulus.
-/

section KernelFlip

open NumberField Matrix ComplexConjugate WeilData Space Fintype G Gf CoordChange Weil Exchange

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E]
  (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

/-- The scalar matrix ū / u in the finite adelic unitary group `Gf E n` of rank n, where u is α
times the chosen idele generating 𝔪. The index type n defaults to `Unit`: a bare `𝔪.flipScalar`
is the rank-one case `𝔪.flipScalar Unit`. -/
noncomputable def Modulus.flipScalar (n := Unit) [Fintype n] [DecidableEq n] : Gf E n :=
  scalarFin n (divStar (star (𝔪.generator * α)))

/-- The Heisenberg translate of the vacuum of a space `X` by the finite vector with entries
−α w_i / 𝔪.generator at the places dividing 𝔪 and 0 at the other places (`New.finVec` multiplies
by α), for an integral vector `w`. -/
private def Modulus.vacTranslate {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℤˣ}
    (X : Space E ι r) (w : ι → Ô E) : 𝒮 X :=
  X.ϱ (finVec (idem 𝔪.places • -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ w)) X.vacElem

/-- The translate of the vacuum by a vector above 𝔪 is the operator named by the indicator of the
translated integral box, applied to the vacuum. -/
private lemma Modulus.vacTranslate_eq_schrodingerOp_boxIndicator {ι : Type} [Fintype ι]
    [DecidableEq ι] {r : ι → ℤˣ} (X : Space E ι r) (w : ι → Ô E) :
    𝔪.vacTranslate X w =
      X.schrodingerOp 𝔪.places
        (fun x : ι → 𝔸f E ↦
          boxIndicator ι 𝔪.places (x + -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ w))
        X.vacElem := by
  have h_idem : idem 𝔪.places.conjClosure * idem 𝔪.places = idem 𝔪.places := by
    grind [idem_mul_self, idem_mul_star, idem_conjClosure_eq_add_star, 𝔪.isConjDisjoint_places]
  rw [vacTranslate, ← isSchwartzBruhat_boxIndicator.schrodingerAct_idem 𝔪.isConjDisjoint_places,
    schrodingerOp_schrodingerAct_boxIndicator 𝔪.isConjDisjoint_places, projOn_vacElem,
    smul_smul _ (idem _), h_idem]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E) in
/-- The module of the idele `𝔪.generator` is the inverse of the number N𝔪 of elements of O_E/𝔪. -/
lemma Modulus.finIdeleAbs_generator :
    finIdeleAbs 𝔪.generator = (card 𝔪.ResidueRing : ℝ)⁻¹ := by
  -- The idele generates the kernel of the reduction of `Ô E` onto `𝔪.ResidueRing`.
  have h_ker : Ideal.span {(⟨𝔪.generator.val, 𝔪.generator_mem⟩ : Ô E)} =
      RingHom.ker 𝔪.reduction := by
    ext x
    rw [RingHom.mem_ker, reduction_eq_zero_iff_generator_inv_mul_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ by simp [hy], fun hx ↦ ⟨⟨_, hx⟩, Subtype.ext (by simp)⟩⟩
  have h_index : genIndex 𝔪.generator.val = card 𝔪.ResidueRing := by
    rw [genIndex_eq_card isOpen_Ô isCompact_Ô 𝔪.generator_mem (Units.isUnit _), h_ker,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective 𝔪.reduction_surjective).toEquiv,
      Nat.card_eq_fintype_card]
  rw [← h_index, genIndex_eq_inv_finIdeleAbs, inv_inv]

/-- Let u = ḡ / g for the generator g of 𝔪, as a scalar in the finite unitary group of rank m.
For a space V of rank m with signs −t, a space S of rank n and characters a, b there is one
constant C, with |C|² = N𝔪^(mn), such that ω_{a,b}(u, 1) sends the vacuum translate
(`New.Modulus.vacTranslate`) by every integral w to C times the operator named by the lift of the
point mass at the class of w modulo 𝔪, applied to the vacuum. Here ω_{a,b} is `New.pairWeil` of the
pair (V, S), and N𝔪 is the number of elements of O_E/𝔪. -/
private lemma Modulus.exists_pairWeil_vacTranslate (V : Space E m (-t)) (a b : AutChar E) :
    ∃ C : ℂ, ‖C‖ ^ 2 = card 𝔪.ResidueRing ^ (card m * card n) ∧ ∀ w : n × m → Ô E,
      pairWeil V S a b ((1, scalarFin m (divStar (star 𝔪.generator))), 1, 1)
          (𝔪.vacTranslate (V.hom S) w) =
        C • (V.hom S).schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single (𝔪.reduction ∘ w) 1))
          (V.hom S).vacElem := by
  classical
  have h_disj : 𝔪.places.IsConjDisjoint := 𝔪.isConjDisjoint_places
  let u : Gf E m := scalarFin m (divStar (star 𝔪.generator))
  have hu : u ∈ supportedOn m 𝔪.places := by
    simp_all [u, atPlace, scalarFin, generator_spec, map_mul, Units.ext_iff, map_zero, coe_divStar]
  -- `C` is the factor in `pairWeil_schrodingerOp_of_mem_supportedOn`. Above `𝔪` the determinant of
  -- `u` is `g⁻¹ ^ m`, of module `N𝔪 ^ m`.
  let C : ℂ := (a.spaceChar (card m)).val (detOn 𝔪.places (1 : Gf E n).val) /
      (b.spaceChar (card n)).val (detOn 𝔪.places u.val) *
    √(ideleAbs (detOn 𝔪.places u.val)) ^ card n /
    √(ideleAbs (detOn 𝔪.places (1 : Gf E n).val)) ^ card m
  have h_det : detOn 𝔪.places u.val * finIdeleIncl (𝔪.generator ^ card m) = 1 := by
    ext w
    · simp
    · have h_ne : 𝔪.generator.val w ≠ 0 := (𝔪.generator.isUnit.map (evalAt w)).ne_zero
      rw [Units.val_mul, Prod.snd_mul, ← evalAt_apply, map_mul, evalAt_apply, detOn_apply]
      split_ifs with hw
      · simp [u, atPlace, scalarFin, coe_divStar, map_zero, map_mul, h_ne,
          𝔪.generator_apply_of_notMem (𝔪.not_le_star w hw)]
      · simp [𝔪.generator_apply_of_notMem hw]
  have h_abs : ideleAbs (detOn 𝔪.places u.val) = card 𝔪.ResidueRing ^ card m := by
    rw [eq_inv_of_mul_eq_one_left h_det, map_inv]
    change (finIdeleAbs (𝔪.generator ^ card m))⁻¹ = _
    rw [map_pow, finIdeleAbs_generator, inv_pow, inv_inv]
  have h_norm : ‖C‖ ^ 2 = card 𝔪.ResidueRing ^ (card m * card n) := by
    simp [C, h_abs, Circle.norm_coe, ← pow_mul, mul_comm _ 2, pow_mul _ 2]
  simp only [vacTranslate_eq_schrodingerOp_boxIndicator]
  -- `pairWeil_schrodingerOp_of_mem_supportedOn`: `u` acts on a named function by `x ↦ x u`, up to a
  -- constant; the congruence term leaves the equation of the two functions.
  refine ⟨C, h_norm, fun w ↦ (pairWeil_schrodingerOp_of_mem_supportedOn
    h_disj hu (one_mem _) _).trans congr(_ • schrodingerOp _ _ $(?_) _)⟩
  -- Above `𝔪` the scalar `u` is `𝔪.generator⁻¹`, so the box moved by `u` is the coset of `w`:
  -- after unfolding, both sides are indicators, of x u − w / 𝔪.generator and of
  -- (x − w) / 𝔪.generator being integral above 𝔪, and `generator_spec` matches the two conditions.
  rw [𝔪.liftFn_single]
  ext
  simp [u, boxIndicator, mem_integralBox, mem_Ô, vecToMatrix, scalarFin, idem_apply, coe_divStar,
    matrixToVec]
  congr! 6
  grind [generator_spec]

/-- Let c be a unit of Ô such that −c satisfies c̄c = −1 (the form in which the flip takes it), V a
space of rank m with signs −t, and v an integral n × m matrix. The flip φ = `New.flipCoords` for
the unit −c carries the vacuum translate by v (`New.Modulus.vacTranslate`) of Hom(V, S) to the
operator of Hom(S, T) named by the lift of the character ρ ↦ ψ(tr(ρ v)) modulo 𝔪, applied to the
vacuum; here ψ is `New.Modulus.primAddChar` shifted by −c̄. -/
private lemma Modulus.flipCoords_map_vacTranslate {c : (Ô E)ˣ}
    (hc_neg : star ((-c : (Ô E)ˣ) : 𝔸f E) * ((-c : (Ô E)ˣ) : 𝔸f E) = -1) (V : Space E m (-t))
    (v : Matrix n m (Ô E)) :
    (flipCoords (s := s) hc_neg (neg_neg t).symm).map (𝔪.vacTranslate (V.hom S) (matrixToVec v)) =
      (S.hom T).schrodingerOp 𝔪.places
        (𝔪.liftFn ((fun ρ : Matrix m n 𝔪.ResidueRing ↦
          𝔪.primAddChar.mulShift (𝔪.reduction (-star c))
          (ρ * of fun (i : n) (j : m) ↦ 𝔪.reduction (v i j)).trace) ∘ vecToMatrix))
        (S.hom T).vacElem := by
  -- The flipped translate is again a translate of the vacuum, by a vector at the conjugate places,
  -- and the character names it (`schrodingerOp_char_eq_translate_projOn`).
  have hc : star (c : 𝔸f E) * c = -1 := by simpa using hc_neg
  let y : m × n → Ô E := -star (c : Ô E) • matrixToVec v ∘ .swap
  have h_vec : idem 𝔪.places • -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ matrixToVec v =
      (flipCoords (s := s) hc_neg (neg_neg t).symm).finEquiv
        (star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ y)) := by
    simp [y, flipCoords, starCoordEquiv, funext_iff, matrixToVec]
    grind
  rw [vacTranslate, h_vec, ← apply_finVec, map_rho, map_vacElem, ← projOn_vacElem (S := 𝔪.places),
    ← 𝔪.schrodingerOp_char_eq_translate_projOn, projOn_vacElem]
  congr with x
  simp [y, vecToMatrix, trace, Matrix.mul_apply, dotProduct, sum_prod_type, mul_left_comm (x _),
    ← Finset.mul_sum, matrixToVec]

/-- Flip of a pair. Let c be a unit of Ô with c̄c = −1, T a space of rank m, V a space with the
opposite signs whose point is (1, c) times that of T (hypothesis `hV`), and S a space of rank n.
Thus T has the negated form of V and the point of V times (1, c⁻¹), where c⁻¹ = −c̄. For characters
a, b of [U(1)] there is a complex C such that (a) |C|² · N𝔪^(mn) = 1, N𝔪^(mn) being the number of
m × n matrices over O_E/𝔪, and (b) θ^{V,S}_{a,b}[D,P](g⁻,h) = C θ^{S,T}_{b⁻¹υⁿ,a⁻¹υᵐ}[D̂,P′](h,gu)
for all D, P, g, h. Here θ[D,P] is the kernel `New.modKernel` of the function D modulo 𝔪 and the
polynomial P, and g⁻ = `New.G.neg` g is g in the group of V. The character υ is the splitting
character restricted to the norm-one ideles. D̂(ρ) = ∑_v D(v)ψ(−c̄ tr ρv), where
ψ = `New.Modulus.primAddChar` is the primitive character of O_E/𝔪. P′ = `New.flipPoly` of P sends
X_(τ,i,j) to −s_i t_j X_(τ,j,i). u = `New.Modulus.flipScalar` of rank m is the scalar ū₀/u₀, with u₀
equal to α times the idele generating 𝔪, placed at the finite places. -/
lemma Modulus.exists_modKernel_flip (c : (Ô E)ˣ) (hc : star (c : 𝔸f E) * c = -1)
    (V : Space E m (-t)) (hV : ((1, c) : 𝔸 E) • (T.x : Matrix m m (𝔸 E)) = V.x) (a b : AutChar E) :
    ∃ C : ℂ,
      ‖C‖ ^ 2 * card 𝔪.ResidueRing ^ (card m * card n) = 1 ∧
      ∀ (D : Matrix n m 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n × m) ℂ)
        (g : G E t) (h : G E s),
        modKernel V S a b 𝔪 D P (G.neg g) h =
          C * modKernel S T (b⁻¹ * upsilonU1 ^ card n) (a⁻¹ * upsilonU1 ^ card m) 𝔪
            (matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-star c))) D) (flipPoly t s P) h
            (g * (1, 𝔪.flipScalar m)) := by
  classical
  -- By linearity take for `D` the indicator of one class `v`. The scalar `u` carries a translate
  -- of the vacuum to `C` times the datum of `D`; `exists_pairTheta_flip` flips the kernel of that
  -- translate, and the flipped translate is the datum of the character `ρ ↦ ψ (tr (ρ v))`.
  let u : Gf E m := scalarFin m (divStar (star 𝔪.generator))
  obtain ⟨C, hC_norm, hC⟩ := 𝔪.exists_pairWeil_vacTranslate S V a b
  -- The scalar `l = ᾱ / α` links the points of `T` and `V` as the flip requires.
  let l : G E t := (1, scalarFin m (divStar (star α)))
  have h_point : (T.x : Matrix m m (𝔸 E)) * l.adeleMatrix = star (flipIdele (-c) 1 : 𝔸 E) •
    V.x := by
    simp [l, ← hV, val_flipIdele, smul_smul, Prod.star_def, adeleMatrix_scalarFin, coe_divStar]
    grind
  have hc_neg : star ((-c : (Ô E)ˣ) : 𝔸f E) * ((-c : (Ô E)ˣ) : 𝔸f E) = -1 := by simpa using hc
  -- `exists_pairTheta_flip`: a number `z` of modulus one relates the theta function of `(V, S)` at
  -- `(g, h)` to that of `(S, T)` at `(h, l g)`, for the datum moved by `flipCoords`.
  obtain ⟨z, hz, h_flip⟩ := exists_pairTheta_flip hc_neg (neg_neg t).symm V S T l h_point b
  have h_norm : ‖(z * C)⁻¹‖ ^ 2 * card 𝔪.ResidueRing ^ (card m * card n) = 1 := by
    rw [norm_inv, norm_mul, hz, one_mul, inv_pow, hC_norm, inv_mul_cancel₀ (by positivity)]
  refine ⟨(z * C)⁻¹, h_norm, fun D P g h ↦ ?_⟩
  let ψ : AddChar 𝔪.ResidueRing ℂ := 𝔪.primAddChar.mulShift (𝔪.reduction (-star c))
  have h_single (v : Matrix n m 𝔪.ResidueRing) :
      z * C * modKernel V S a b 𝔪 (Pi.single v 1) P (.neg g) h =
        modKernel S T (b⁻¹ * upsilonU1 ^ card n) (a⁻¹ * upsilonU1 ^ card m) 𝔪
          (fun ρ ↦ ψ (ρ * v).trace) (flipPoly t s P) h (g * (1, 𝔪.flipScalar m)) := by
    obtain ⟨v, rfl⟩ := 𝔪.reduction_surjective.comp_left.comp_left v
    have h_mat : (g * (1, 𝔪.flipScalar m)).adeleMatrix = l.adeleMatrix *
      (G.neg g * (1, u)).adeleMatrix := by
      -- `-map_mul` keeps the image of a product whole, in the form that `grind` matches.
      simp [l, u, flipScalar, -map_mul, smul_smul, adeleMatrix_scalarFin, coe_divStar]
      grind
    -- Move `(1, u)` from the datum into the group argument (`hC`, `pairTheta_mul`), then flip.
    calc
      _ = z * pairTheta V S a b
            (integrated _ (Fock.polyVector _ P) (𝔪.vacTranslate (V.hom S) (matrixToVec v)))
            (G.neg g * (1, u), h) := by
        -- `erw`, `rfl`: `modKernel` and `modDatum` unfold, and `pairTheta` is linear in the datum,
        -- only up to definitional unfolding.
        erw [modKernel, modDatum, Pi.single_comp_equiv (.curry ..), mul_assoc, ← smul_eq_mul C,
          ← map_smul, ← map_smul, ← map_smul, ← hC, ← pairWeil_integrated_fin, ← pairTheta,
          ← pairTheta_mul, Prod.mk_mul_mk, mul_one h]
        rfl
      _ = _ := by
        -- `erw`, `rfl`: the flipped datum matches `pairTheta` and `modKernel` only after unfolding.
        erw [← h_flip _ _ _ _ _ h_mat, map_integrated, realMap_flipCoords_polyVector,
          𝔪.flipCoords_map_vacTranslate S T hc_neg V v]
        rfl
  -- Expand `D` in indicators of classes; both kernels are linear in their datum.
  have h_ft : matrixFourier ψ D = ∑ v, D v • fun ρ ↦ ψ (ρ * v).trace := (Finset.sum_fn ..).symm
  have hzC_ne : z * C ≠ 0 := fun h0 ↦ by simp [h0] at h_norm
  nth_rw 1 [eq_inv_mul_iff_mul_eq₀ hzC_ne, pi_eq_sum_univ' D, h_ft, ← modKernelBilin_apply,
    ← modKernelBilin_apply]
  simp [Finset.mul_sum, mul_left_comm _ (D _), h_single]

/-- Reversal of a pair. For spaces S, T of ranks n, m and characters a, b there is a complex c
such that (a) |c|² · N𝔪^(nm) = 1, with N𝔪 the number of elements of O_E/𝔪, and (b) for all
D, P, g, h the complex conjugate of θ^{S,T}_{a,b}[D,P](g,h) is c θ^{T,S}_{b,a}[D′,P′](h,gu).
Here D′ is the Fourier transform of D̄ for `New.Modulus.primAddChar`, P′ is the signed transpose
`New.flipPoly` of P̄ (the polynomial with conjugate coefficients) and u = `New.Modulus.flipScalar`,
placed at the finite places. -/
lemma Exchange.exists_conj_modKernel_eq_swap (a b : AutChar E) :
    ∃ c : ℂ,
      ‖c‖ ^ 2 * card 𝔪.ResidueRing ^ (card n * card m) = 1 ∧
      ∀ (D : Matrix m n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × m × n) ℂ)
        (g : G E s) (h : G E t),
        conj (modKernel S T a b 𝔪 D P g h) =
          c * modKernel T S b a 𝔪
            (matrixFourier 𝔪.primAddChar fun v : Matrix m n 𝔪.ResidueRing ↦ conj (D v))
            (flipPoly s t (P.map conj)) h (g * 𝔪.flipScalar n) := by
  -- Conjugation passes to `S.neg` (`exists_conj_modKernel_eq_mul_modKernel_neg`, at the cost of a
  -- phase `c` and of the factor `𝔪.normNegOne⁻¹` in `D`), and the flip comes back to `S` on the
  -- other side.
  obtain ⟨c, hc_norm, h_neg⟩ := exists_conj_modKernel_eq_mul_modKernel_neg S T
  -- `h_flip`: the flip of a pair for (S.neg, T) and the characters a⁻¹υⁿ, b⁻¹υᵐ, with the unit
  -- `normNegOne`.
  obtain ⟨C, hC_norm, h_flip⟩ :=
    𝔪.exists_modKernel_flip T S normNegOne star_normNegOne_mul_self S.neg rfl
      (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card m)
  refine ⟨c * C, by simp [hc_norm, hC_norm], fun D P g h ↦ ?_⟩
  -- In the Fourier transform substitute `v ↦ 𝔪.normNegOne⁻¹ • v`; the inverse of `normNegOne` is
  -- `-star normNegOne`.
  have h_ft : matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-(star normNegOne : (Ô E)ˣ))))
      (fun v ↦ conj (D (𝔪.normNegOne⁻¹ • v))) = matrixFourier 𝔪.primAddChar fun v ↦ conj (D v) := by
    ext ρ
    apply sum_equiv (MulAction.toPerm 𝔪.normNegOne⁻¹)
    simp [-map_neg]
    -- Termwise the characters agree: `𝔪.normNegOne⁻¹` is the class of `-star normNegOne`.
    exact fun v ↦ Or.inl rfl
  rw [h_neg a b 𝔪, h_flip, h_ft, mul_assoc]
  simp [inv_mul_cancel_comm]

/-- Flip for lines. Let S have rank n, let ε = ±1 in ℤˣ, and let L, L′ be the standard lines
`New.signedSpace` of signs −ε and ε. For every modulus 𝔪, characters b, a′ and k in the finite
unitary group of rank one there are an additive character ψ of O_E/𝔪 and a nonzero c such that
(a) |c|² · N𝔪ⁿ = 1, N𝔪ⁿ being the number of columns of length n over O_E/𝔪, and
(b) θ^{L,S}_{1,b}[D,P](k,h) = c θ^{S,L′}_{a′,υ}[D̂,P′](h,kf) for all P, D, h.
Here θ[D,P] is `New.modKernel`, υ is `New.WeilData.upsilonU1`, D̂ is the Fourier transform
`New.Exchange.matrixFourier` of D for ψ, P′ is the signed transpose `New.flipPoly` of P,
f = `New.Modulus.flipScalar`, and k, kf are placed at the finite places. Any a′ is allowed since c
may depend on k. -/
lemma exists_modKernel_flip_line (ε : ℤˣ) (𝔪 : Modulus E) (b a' : AutChar E) (k : Gf E Unit) :
    ∃ ψ : AddChar 𝔪.ResidueRing ℂ, ∃ c : ℂˣ,
      ‖(c : ℂ)‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1 ∧
      ∀ (P : MvPolynomial (InfinitePlace E × n × Unit) ℂ) (D : Matrix n Unit 𝔪.ResidueRing → ℂ)
        (h : G E s),
        modKernel (signedSpace E fun _ : Unit ↦ -ε) S 1 b 𝔪 D P (1, k) h =
          c * modKernel S (signedSpace E fun _ : Unit ↦ ε) a' upsilonU1 𝔪 (matrixFourier ψ D)
            (flipPoly (fun _ : Unit ↦ ε) s P) h (1, k * 𝔪.flipScalar Unit) := by
  -- The line of sign `-ε` is the flip of the line of sign `ε` for the unit `c₀ = normNegOne ^ ε`;
  -- passing to an arbitrary character `a'` costs a phase by `modKernel_twist`.
  let c₀ : (Ô E)ˣ := normNegOne ^ (ε : ℤ)
  have h_star_c₀ : star (c₀ : 𝔸f E) * c₀ = -1 := by
    fin_cases ε <;> simp [c₀, normNegOne_inv, mul_comm ((normNegOne : (Ô E)ˣ) : 𝔸f E)]
  have h_point :
      ((1, c₀) : 𝔸 E) • ((signedSpace E fun _ : Unit ↦ ε).x : Matrix Unit Unit (𝔸 E)) =
        (signedSpace E fun _ : Unit ↦ -ε).x := by
    fin_cases ε <;> simp [c₀, signedSpace, ← ext_iff, normNegOneIdele, normNegOne_inv]
  -- The flip of a pair, for T the line of sign `ε` and V the line of sign `-ε`.
  obtain ⟨C, hC, h_flip⟩ := 𝔪.exists_modKernel_flip S _ c₀ h_star_c₀ _ h_point 1 b
  have hC_ne : C ≠ 0 := fun hC_zero ↦ by simp [hC_zero] at hC
  let μ : AutChar E := b⁻¹ * upsilonU1 ^ card n / a'
  let g : G E fun _ : Unit ↦ ε := (1, k * 𝔪.flipScalar Unit)
  let c : ℂˣ := Units.mk0 C hC_ne * Circle.toUnits (μ.val g.det)
  refine ⟨𝔪.primAddChar.mulShift (𝔪.reduction (-star c₀)), c,
    by simpa [c, Circle.norm_coe] using hC, fun P D h ↦ (h_flip D P (1, k) h).trans ?_⟩
  rw [← mul_div_cancel a' (_ * _), inv_one, mul_comm 1, modKernel_twist]
  simp [c, μ, g, field]

end KernelFlip

end New

end

end GrhPort6

-- Lib.Weil.DualPair.TwoEdges
section GrhPort7

/-!
# Two edges V → V′ → V″ joined into one datum of the pair (V′, V⁻ ⊕ V″)

This file joins data on two consecutive edges V → V′ → V″ into one datum of the pair
(V′, V⁻ ⊕ V″), where V⁻ ⊕ V″ is `New.Seesaw.flipSum`. A datum on `Hom(V, V′)` is carried by the
adjoint to `Hom(V′, V⁻)` and multiplied with a datum on `Hom(V′, V″)`. The joining map is
compatible with the theta functional `New.Space.θ`, with translations and with the Weil actions,
which become `New.Seesaw.tripleWeil`. On the finite parts `New.Space.finitePart`, the spans of the
finite translates of the vacuum, it induces an injective map from the tensor product onto the
finite part.

## Main definitions and results

* `New.Seesaw.arrowProduct`: for two consecutive edges V → V′ → V″, the bounded bilinear map that
  joins data on Hom(V, V′) and Hom(V′, V″) into one datum of the pair (V′, V⁻ ⊕ V″). It is
  compatible with the theta functional up to a nonzero constant (`New.Seesaw.theta_arrowProduct`)
  and with the Weil actions (`New.Seesaw.arrowProduct_twistedPairWeil`).
* `New.Seesaw.homHeisenbergOp_arrowProduct`, `New.Seesaw.finHeisenbergOp_arrowProduct`: the
  joining map is compatible with translations.
* `New.Seesaw.arrowTensor`: the induced map on the tensor product of the finite parts. It is
  injective (`New.Seesaw.injective_arrowTensor`), with a left inverse
  (`New.Seesaw.leftInverse_arrowTensor`), and its range is the finite part
  (`New.Seesaw.range_arrowTensor`).
* `New.Seesaw.theta_tripleWeil_rat_mul`: `θ` of `New.Seesaw.tripleWeil` is invariant under rational
  points in the first two groups.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄; its restriction to the norm-one ideles is
  `New.WeilData.upsilonU1`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = χ_{a,b}(g, h) ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)), where
  χ_{a,b}(g, h) = a(det h) b(det g)⁻¹ is `New.pairChar`. The theta kernel `New.pairTheta` S T a b f
  (g, h) is θ(ω_{a,b}(g, h) f), where θ is the theta functional `New.Space.θ`.
* `New.Seesaw.flipSpace` (in `Lib.Weil.DualPair.Flip`): the opposite space V⁻ of V, with matrix −J
  and the opposite signs.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New.Seesaw

open Prod Matrix TensorProduct Space WeilData Submodule Fintype LinearMap Weil

variable {E ι ι' ι'' : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')) (a b : AutChar E) (g : G E ε)
  (t : (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart)

/-- For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of the opposite space
V⁻ = `New.Seesaw.flipSpace V` and V''. -/
abbrev flipSum (V : Space E ι ε) (V'' : Space E ι'' ε'') : Space E (ι ⊕ ι'') (-ε ⊕ᵥ ε'') :=
  (flipSpace V).sum V''

/-- The bounded bilinear map combining data on Hom(V,V') and Hom(V',V'') into one datum on
Hom(V', V⁻ ⊕ V''), the first being carried to Hom(V', V⁻) by a scaled adjoint. -/
def arrowProduct : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V'.hom V'') →L[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  (V'.hom (flipSum V V'')).boxProd (homSigns_sum_target signs_comp_refl) (V₂ := V'.hom V'') ∘L
    (flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))

/-- For g = (g₁,g₂,g₃), the Weil operator of (g₂, g₁ ⊕ g₃) on Hom(V', V⁻ ⊕ V''), times the product
of `pairChar` for `rankTwist a` at (g₁,g₂), `pairChar` for `rankTwist b` at (g₂,g₃) and `pairChar`
for (υ^{rk V'}, υ^{rk V}) at (g₂,g₁). -/
def tripleWeil (g : G E ε × G E ε' × G E ε'') :
    𝒮 (V'.hom (flipSum V V'')) →L[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  (pairChar (rankTwist a ι) (rankTwist a ι') (Prod.fst g, g.2.1) *
      pairChar (rankTwist b ι') (rankTwist b ι'') g.2 *
      pairChar (upsilonU1 ^ card ι') (upsilonU1 ^ card ι) (g.2.1, g.1)) •
    (V'.hom (flipSum V V'')).ω (G.onHom (g.2.1, G.sum (g.1.neg, g.2.2)))

/-- The linear map induced by `New.Seesaw.arrowProduct` from the tensor product of the finite parts
𝒮_f of Hom(V,V') and Hom(V',V'') to the data on Hom(V', V⁻ ⊕ V''). -/
def arrowTensor :
    (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart →ₗ[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  TensorProduct.lift arrowProduct.toLinearMap₁₂ ∘ₗ
    mapIncl (V.hom V').finitePart (V'.hom V'').finitePart

/-- The Weil representation of the finite adelic U(V) × U(V') on finite data for Hom(V,V'),
normalised by the characters `rankTwist a` for the ranks of V and V'. -/
abbrev liftWeilFin : Gf E ι × Gf E ι' →* Module.End ℂ ↥(V.hom V').finitePart :=
  pairWeilFinite V V' (rankTwist a ι) (rankTwist a ι')

/-- `New.Seesaw.arrowProduct` applied: the product of the flip of f with f'. -/
private lemma arrowProduct_apply :
    arrowProduct f f' =
      (V'.hom (flipSum V V'')).boxProd (homSigns_sum_target signs_comp_refl) (V₂ := V'.hom V'')
        ((flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))
          f)
        f' :=
  rfl

/-- The entries of a block matrix `fromRows A B` over the first block of rows are those of A. -/
private lemma matrixToVec_fromRows_comp_inl {R m₁ m₂ k : Type*} (A : Matrix m₁ k R)
    (B : Matrix m₂ k R) :
    matrixToVec (fromRows A B) ∘ (Equiv.sumProdDistrib m₁ m₂ k).symm ∘ Sum.inl = matrixToVec A :=
  rfl

/-- The entries of a block matrix `fromRows A B` over the second block of rows are those of B. -/
private lemma matrixToVec_fromRows_comp_inr {R m₁ m₂ k : Type*} (A : Matrix m₁ k R)
    (B : Matrix m₂ k R) :
    matrixToVec (fromRows A B) ∘ (Equiv.sumProdDistrib m₁ m₂ k).symm ∘ Sum.inr = matrixToVec B :=
  rfl

@[simp]
lemma ratCoordMatrix_flipSpace : (flipSpace V).ratCoordMatrix g.neg = V.ratCoordMatrix g := by
  simp [ratCoordMatrix_eq, ← star_mul, flipSpace_x, ← smul_eq_diagonal_mul, ← map_inv,
    ← smul_eq_mul_diagonal, Matrix.mul_assoc, ← mul_smul]

/-! ### Compatibility of the joining map with `θ`, translations and the Weil action -/

variable (V V' V'') in
/-- There is a constant `z ≠ 0` such that the theta functional of the joined datum
`New.Seesaw.arrowProduct f f'` is `z` times the product of the theta functionals of `f` and `f'`. -/
lemma theta_arrowProduct :
    ∃ z ≠ (0 : ℂ), ∀ (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')),
      (V'.hom (flipSum V V'')).θ (arrowProduct f f') =
        z * ((V.hom V').θ f * (V'.hom V'').θ f') := by
  -- `arrowProduct f f'` is the product of the flip of `f` with `f'`; `θ` is multiplicative on such
  -- products, and the flip multiplies `θ f` by a constant `z` of modulus one.
  obtain ⟨z, hz, h_flip⟩ := exists_pairTheta_flip star_normNegOne_mul_self rfl V V' (flipSpace V) 1
    (by simp [flipSpace_x, ← smul_eq_diagonal_mul]) 1
  refine ⟨z, fun hz_zero ↦ by simp [hz_zero] at hz, fun f f' ↦ ?_⟩
  -- At the identity the theta kernels are the values of `θ`.
  have h_one :
      (V'.hom (flipSpace V)).θ
          ((flipCoords star_normNegOne_mul_self rfl).map (V := V'.hom (flipSpace V)) f) =
        z * (V.hom V').θ f := by
    simpa [pairTheta, mk_one_one] using h_flip 1 f 1 1 1 (by simp)
  rw [arrowProduct_apply, theta_boxProd_target rfl _ rfl, h_one, mul_assoc]

/-- Translating the joined datum by the block matrix with rows `w*` (the adjoint of `w`) and `w'`
is the same as translating `f` by `w` and `f'` by `w'` before joining. -/
lemma homHeisenbergOp_arrowProduct (w : Matrix ι' ι (𝔸 E)) (w' : Matrix ι'' ι' (𝔸 E)) :
    homHeisenbergOp (fromRows (V.formAdjoint V' w) w') (arrowProduct f f') =
      arrowProduct (homHeisenbergOp w f) (homHeisenbergOp w' f') := by
  -- The action passes through the product and the flip; the second blocks agree at once. On the
  -- first block the flip takes the adjoint again, which undoes `formAdjoint`.
  simp [homHeisenbergOp, homAtPoint, sum, flipSpace_x, ← map_inv, ← smul_eq_mul_diagonal,
    Matrix.mul_assoc, fromBlocks_mul_fromRows, arrowProduct, rho_boxProd, ← CoordChange.map_rho,
    matrixToVec_fromRows_comp_inl, matrixToVec_fromRows_comp_inr, formAdjoint, map_J_inv, V'.map_J,
    ← mul_smul, flipCoords_apply, vecToMatrix_matrixToVec, -matrixToVec_smul]

private lemma finVec_comp {m k : Type*} (x : m → 𝔸f E) (e : k → m) :
    finVec x ∘ e = finVec (x ∘ e) :=
  rfl

/-- The finite Heisenberg operator of `y` on the joined datum acts on `f'` by the second block of
`y` and on `f` by `normNegOne` (the fixed unit u of Ô with ūu = −1) times the conjugate transpose of
the first block. The scalar is `stdLattice.semichar` of the first block, squared. -/
lemma finHeisenbergOp_arrowProduct (y : (ι ⊕ ι'') × ι' → 𝔸f E) :
    finHeisenbergOp (V'.hom (flipSum V V'')) y (arrowProduct f f') =
      stdLattice.semichar (fun q : ι' × ι ↦ y (Sum.inl q.2, q.1)) ^ 2 •
        arrowProduct
          (finHeisenbergOp (V.hom V')
            (fun q : ι' × ι ↦ ((normNegOne : (Ô E)ˣ) : 𝔸f E) * star (y (Sum.inl q.2, q.1))) f)
          (finHeisenbergOp (V'.hom V'') (fun q : ι'' × ι' ↦ y (Sum.inr q.1, q.2)) f') := by
  -- `stdLattice.semichar y` is an additive character at a multiple of the norm form `y* y`, the sum
  -- over the two blocks. The flip changes the sign of the first block; the square corrects it.
  have h_scalar :
      stdLattice.semichar y =
        (stdLattice.semichar fun q : ι' × ι ↦ y (Sum.inl q.2, q.1)) ^ 2 *
          ((stdLattice.semichar fun q : ι'' × ι' ↦ y (Sum.inr q.1, q.2)) *
            stdLattice.semichar fun q : ι' × ι ↦
              ((normNegOne : (Ô E)ˣ) : 𝔸f E) * star (y (Sum.inl q.2, q.1))) := by
    simp [stdLattice.semichar, dotProduct, sum_prod_type, sq, ← AddChar.map_add_eq_mul,
      mul_mul_mul_comm _ (y _), Finset.sum_comm (γ := ι)]
    -- Without -two_mul_half, grind rewrites 2 * half = 1 first and misses the ring identity.
    grind [-stdLattice.two_mul_half]
  -- The action passes through the product and the flip; it remains to compare the scalars.
  simp [finHeisenbergOp, arrowProduct, rho_boxProd, ← CoordChange.map_rho, ← mul_smul]
  rw [finVec_comp, CoordChange.apply_finVec, h_scalar]
  rfl -- The vectors agree by the definitions of `finEquiv` and `finVec`.

@[simp]
lemma arrowProduct_vacElem :
    arrowProduct (V.hom V').vacElem (V'.hom V'').vacElem = (V'.hom (flipSum V V'')).vacElem := by
  simp [arrowProduct]

/-- Acting on `f` by `(g, g')` and on `f'` by `(g', g'')` and then joining is the same as joining
and then acting by `New.Seesaw.tripleWeil` at `(g, g', g'')`. -/
lemma arrowProduct_twistedPairWeil (g' : G E ε') (g'' : G E ε'') :
    arrowProduct (twistedPairWeil (rankTwist a) (g, g') f)
        (twistedPairWeil (rankTwist b) (g', g'') f') =
      tripleWeil a b (g, g', g'') (arrowProduct f f') := by
  -- `flipCoords_map_omega` moves the first action through the flip; `omega_boxProd` joins the two
  -- Weil actions.
  simp [pairWeil, flipCoords_map_omega, arrowProduct, ← mul_smul, tripleWeil]
  rw [omega_boxProd (g₁ := .onHom (g', g.neg)) (g₂ := .onHom (g', g''))]
  · -- The scalars on the two sides are the same product of character values.
    module
  · -- The matrix of `(g', g.neg ⊕ g'')` on `Hom(V', V⁻ ⊕ V'')` is block diagonal.
    aesop

/-! ### The joining map on finite parts -/

/-- The point evaluations separate the finite part: a vector u of the finite part of the data on
Hom(V, V′) with θ(ϱ(x) u) = 0 for every point x is zero. -/
private lemma eq_zero_of_forall_theta_rho_eq_zero {u : (V.hom V').finitePart}
    (h : ∀ x : ι' × ι → 𝔸 E, (V.hom V').θ ((V.hom V').ϱ x u) = 0) : u = 0 :=
  -- `θ (ϱ x f)` is the value `f x` (`theta_rho`), and data are determined by their values.
  Subtype.ext ((V.hom V').data_ext fun x ↦ by simpa [theta_rho] using h x)

/-- The induced map `New.Seesaw.arrowTensor` on the tensor product of the finite parts is
injective. -/
lemma injective_arrowTensor :
    Function.Injective (arrowTensor (V := V) (V' := V') (V'' := V'')) := by
  -- The value of `arrowTensor t` at a point `(x, x')` is, up to the constant of
  -- `theta_arrowProduct`, the value at `x'` of `t` contracted with the evaluation at the flip of
  -- `x`; the point evaluations separate, so contract with each.
  refine LinearMap.ker_eq_bot.mp (ker_eq_bot'.mpr fun t ht ↦ ?_)
  obtain ⟨z, hz_ne, hz⟩ := theta_arrowProduct V V' V''
  refine tensor_eq_zero_of_separating
    (f := fun x ↦ ((V.hom V').θ ∘L (V.hom V').ϱ x).toLinearMap.domRestrict (V.hom V').finitePart)
    (fun h ↦ eq_zero_of_forall_theta_rho_eq_zero fun x ↦ h x) t fun x ↦ ?_
  -- Write the point `x` as the flip of a point `y`.
  obtain ⟨y, rfl⟩ := (flipCoords star_normNegOne_mul_self rfl (t := ε) (s := ε')).φ.surjective x
  ext x'
  replace ht : arrowTensor t ((y ⊕ᵥ x') ∘ Equiv.sumProdDistrib ι ι'' ι') = 0 := by simp [ht]
  obtain ⟨S, rfl⟩ := t.exists_finset
  rw [← theta_rho] at ht ⊢
  simp_all [Function.comp_def, ← Finset.mul_sum, arrowProduct, arrowTensor, rho_boxProd,
    ← CoordChange.map_rho]

lemma leftInverse_arrowTensor : arrowTensor.leftInverse (arrowTensor t) = t :=
  leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr injective_arrowTensor) t

/-- The range of `arrowTensor`, the linear map induced by `arrowProduct` from 𝒮_f(Hom(V,
V')) ⊗ 𝒮_f(Hom(V', V'')) to 𝒮(Hom(V', V⁻ ⊕ V'')), is exactly the finite part 𝒮_f of the target. Here
V⁻ ⊕ V'' = `flipSum V V''`, with V⁻ the opposite space of V. -/
lemma range_arrowTensor : arrowTensor.range = (V'.hom (flipSum V V'')).finitePart := by
  -- Both sides are spans. By `finHeisenbergOp_arrowProduct` each generator
  -- `finHeisenbergOp _ y vacElem` of `finitePart` is a nonzero multiple of `arrowProduct` of two
  -- generators; what is left is that every pair of generators arises from some `y`.
  simp [← map₂_eq_range_lift_comp_mapIncl, finitePart, map₂_span_span, ← arrowProduct_vacElem,
    finHeisenbergOp_arrowProduct, le_antisymm_iff, span_le, smul_mem, mem_span_of_mem,
    arrowTensor, Set.range_subset_iff]
  show ∀ (x : ι' × ι → 𝔸f E) (x' : ι'' × ι' → 𝔸f E),
    arrowProduct ((V.hom V').finHeisenbergOp x (V.hom V').vacElem)
        ((V'.hom V'').finHeisenbergOp x' (V'.hom V'').vacElem) ∈
      span ℂ (Set.range fun z : (ι ⊕ ι'') × ι' → 𝔸f E ↦
        (stdLattice.semichar fun q : ι' × ι ↦ z (Sum.inl q.2, q.1)) ^ 2 •
          arrowProduct
            ((V.hom V').finHeisenbergOp
              (fun q : ι' × ι ↦ ((normNegOne : (Ô E)ˣ) : 𝔸f E) * star (z (Sum.inl q.2, q.1)))
              (V.hom V').vacElem)
            ((V'.hom V'').finHeisenbergOp (fun q : ι'' × ι' ↦ z (Sum.inr q.1, q.2))
              (V'.hom V'').vacElem))
  intro x x'
  -- Conjugation followed by multiplication by the unit `normNegOne` is onto.
  obtain ⟨y, rfl⟩ :
      ∃ y : ι' × ι → 𝔸f E, (fun q ↦ ((normNegOne : (Ô E)ˣ) : 𝔸f E) * star (y q)) = x :=
    (starMulAut.toEquiv.trans
      (normNegOne.map (Ô E).subtype.toMonoidHom).mulLeft).surjective.comp_left x
  -- The witness has blocks `y` and `x'`; its generator is the given product times a nonzero scalar.
  let z₀ : (ι ⊕ ι'') × ι' → 𝔸f E := matrixToVec (flip y.curry ⊕ᵥ vecToMatrix x')
  exact (smul_mem_iff _ (by simp)).mp (subset_span ⟨z₀, rfl⟩)

/-- `New.Seesaw.arrowTensor` intertwines the normalised Weil representations
`New.Seesaw.liftWeilFin` of finite adelic points on the two factors with `New.Seesaw.tripleWeil`
at the same points, for characters `a` and `b`. -/
lemma arrowTensor_map_liftWeilFin (p : Gf E ι) (q : Gf E ι') (r : Gf E ι'') :
    arrowTensor (TensorProduct.map (liftWeilFin a (p, q)) (liftWeilFin b (q, r)) t) =
      tripleWeil a b ((1, p), (1, q), 1, r) (arrowTensor t) := by
  -- Both sides are linear in `t`; on pure tensors this is `arrowProduct_twistedPairWeil`.
  induction t with
  | tmul u u' => simp [arrowProduct_twistedPairWeil, arrowTensor, tripleWeil]
  | add u u' hu hu' => simp_all [arrowTensor]

/-- The theta functional of `tripleWeil a b (g, g', k) f` is unchanged when `g` is multiplied on the
left by a rational point `γ` of `U(V)` and `g'` by a rational point `δ` of `U(V')`. -/
lemma theta_tripleWeil_mul_mul_eq_of_mem_Gamma (f : 𝒮 (V'.hom (flipSum V V''))) {γ : G E ε}
    (hγ : γ ∈ V.Γ) {δ : G E ε'} (hδ : δ ∈ V'.Γ) (g : G E ε) (g' : G E ε') (k : G E ε'') :
    (V'.hom (flipSum V V'')).θ (tripleWeil a b (γ * g, δ * g', k) f) =
      (V'.hom (flipSum V V'')).θ (tripleWeil a b (g, g', k) f) := by
  -- Automorphy of the theta kernel of `V'` and `flipSum V V''` with trivial characters.
  have hγ_sum : G.sum (γ.neg, 1) ∈ (flipSum V V'').Γ :=
    (sum_mem_Gamma _ _).mpr ⟨by simpa [mem_Gamma_iff_ratCoordMatrix] using hγ, one_mem _⟩
  have h_aut : pairTheta V' (flipSum V V'') 1 1 f (δ * g', .sum (γ.neg, 1) * .sum (g.neg, k)) =
      pairTheta V' (flipSum V V'') 1 1 f (g', .sum (g.neg, k)) :=
    (pairThetaKer V' (flipSum V V'') 1 1).rat_mul hδ hγ_sum g' _ f
  -- The characters in `tripleWeil` are trivial on the determinants of rational points.
  obtain ⟨γ, rfl⟩ := hγ
  obtain ⟨δ, rfl⟩ := hδ
  simpa [pairTheta, pairWeil, ← G.sum.map_mul, tripleWeil] using h_aut

/-- The function `F x = θ (tripleWeil a b x f)` of a triple of adelic points is unchanged when the
first point is multiplied on the left by a rational point `γ` of `U(V)` and the second by a rational
point `δ` of `U(V')`. -/
lemma theta_tripleWeil_rat_mul (f : 𝒮 (V'.hom (flipSum V V''))) :
    let F (x : G E ε × G E ε' × G E ε'') := (V'.hom (flipSum V V'')).θ (tripleWeil a b x f)
    ∀ γ ∈ V.Γ, ∀ δ ∈ V'.Γ, ∀ (g : G E ε) (g' : G E ε') (k : G E ε''),
      F (γ * g, δ * g', k) = F (g, g', k) :=
  fun _ hγ _ hδ g g' k ↦ theta_tripleWeil_mul_mul_eq_of_mem_Gamma a b f hγ hδ g g' k

end New.Seesaw

end

end GrhPort7

-- Lib.Adelic.AutomorphicForms.BlockPeriods
section GrhPort8

/-!
# Periods of algebraic forms over a block subgroup as class sums via branching

This file takes an algebraic form `ψ` on a definite unitary group of rank `m + 1`, a finite point
`u` of rank one and an automorphic `Φ(x, g) = L_g(ρ₀(x) c)` on the block subgroup of rank `m`.
It turns the integral of `Φ(h) ψ_t(diag(h, u))` into a class sum (`New.classIntegral`) over the
finite adelic points. Here `ψ_t = New.algFormCoeff 1 t ψ`, and `ρ`, `ρ₀` are the representations
`New.conjWeylRep` of weights `(κ, e)` and `(κ₀, e₀)`. The archimedean integral gives an
intertwiner from weight `(κ, e)` to weight `(κ₀, e₀)`, which multiplicity one for branching
(`New.SpansBranchingMaps`) makes a multiple of the given matrix `A`.

## Main definitions and results

* `New.Seesaw.integral_algFormCoeff_blockEmb`: the period over a block subgroup as a class sum.
* `New.Seesaw.isAutomorphic_algFormCoeff_blockEmb`: for a finite point `u` of rank one, the
  restriction `h ↦ ψ_t(diag(h, u))` to a block is automorphic on the smaller standard space.

Notions from other files:
* `New.Space.IsAutomorphic`: a function on `G = G_∞ × G_f` that is continuous, left invariant under
  rational points and right invariant under an open subgroup of `G_f`.
* `New.algFormCoeff s L φ`: the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`; it is `New.ofAlgForm l s φ` for
  `L = ⟨v⁺, ·⟩`, where `⟨·, ·⟩ = New.gramForm`.
* `New.classIntegral Γ K f`: the integral of `f` over `Γ \ G_f` for `vol K = 1`, as a finite sum.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` for sources.
-/

noncomputable section

namespace New.Seesaw

open NumberField MeasureTheory Matrix Space

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq ι]

/-- The archimedean component of `diag((y, k), 1) = G.blockEmb hσ ((y, k), 1)` at a place `τ` is the
block matrix `diag(y τ, 1)`, reindexed along `σ` (`GL.blockScalar`). -/
lemma val_fst_blockEmb_one {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    (y : GInf E (1 : ι → ℤˣ)) (k : Gf E ι) (τ : InfinitePlace E) :
    ((G.blockEmb hσ ((y, k), (1 : G E (1 : Unit → ℤˣ)))).1 τ : GL X ℂ).val =
      GL.blockScalar (fun _ : InfinitePlace E ↦ σ) (fun w : InfinitePlace E ↦ (y w : GL ι ℂ).val) 1
        τ := by
  ext a b
  obtain ⟨a | a, rfl⟩ := σ.surjective a <;> obtain ⟨b | b, rfl⟩ := σ.surjective b <;>
    rw [← G.adeleMatrix_fst] <;> simp [G.blockEmb, GL.blockScalar]

/-- The block embedding sends a finite point `(1, k)` of the block to a finite point. -/
lemma fst_blockEmb_one_one {σ : ι ⊕ Unit ≃ X}
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1) (k : Gf E ι) :
    (G.blockEmb hσ ((1, k), (1 : G E (1 : Unit → ℤˣ)))).1 = 1 := by
  ext τ : 3
  simp [val_fst_blockEmb_one, GL.blockScalar]

/-- `conjWeylMatrix κ e y` is `weylRep κ e` at the entrywise complex conjugate of `y`;
`conjWeylRep κ e y v` is `conjWeylMatrix κ e y *ᵥ v`. -/
lemma conjWeylMatrix_eq_weylRep_map_conj {E X : Type} [Field E] [CMType E] [Fintype X]
    [DecidableEq X] (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (y : GInf E (1 : X → ℤˣ)) :
    conjWeylMatrix κ e y = weylRep κ e
      fun τ : InfinitePlace E ↦ (y τ : GL X ℂ).map (starRingEnd ℂ) :=
  rfl

/-- The entrywise complex conjugate of a unitary matrix is unitary. -/
lemma map_conj_mem_uSign_one {g : GL X ℂ} (hg : g.valᴴ * g.val = 1) :
    g.map (starRingEnd ℂ) ∈ USign (1 : X → ℤˣ) := by
  simp [U, ← conjTranspose_map (⇑(starRingEnd ℂ)) fun _ ↦ rfl, ← Matrix.map_mul, hg]

variable {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {κ₀ : InfinitePlace E → ℕ → ℕ} {e₀ : InfinitePlace E → ℤ}

/-- Let `ψ` be an algebraic form, `t` a linear functional and `ψ_t = algFormCoeff 1 t ψ` the
function `(x, g) ↦ t (ρ(x⁻¹) ψ(g))`. For a finite point `u` of rank one, the restriction
`h ↦ ψ_t(diag(h, u))` to a block is automorphic on the smaller standard space. Here
`diag = G.blockEmb hσ`. -/
lemma isAutomorphic_algFormCoeff_blockEmb {σ : ι ⊕ Unit ≃ X}
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (ψ : AlgForm X κ e) (u : Gf E Unit) :
    (stdSpace E ι).IsAutomorphic
      fun h : G E (1 : ι → ℤˣ) ↦ algFormCoeff 1 t ψ (G.blockEmb hσ (h, 1, u)) := by
  let j : G E (1 : ι → ℤˣ) × G E (1 : Unit → ℤˣ) →* G E (1 : X → ℤˣ) := G.blockEmb hσ
  obtain ⟨h_cont, h_rat, K', h_level⟩ := (stdSpace E X).isAutomorphic_algFormCoeff (L := t) ψ
  -- `jf` is the block embedding `k ↦ diag(k, 1)` on finite points.
  let jf : Gf E ι →* Gf E X :=
    (MonoidHom.snd _ _).comp (j.comp (((MonoidHom.inr _ _).prod 1)))
  have jf_cont : Continuous fun k : Gf E ι ↦ (j ((1, k), 1)).2 := by fun_prop
  have j_fin (k : Gf E ι) : j ((1, k), 1) = (1, jf k) := Prod.ext (fst_blockEmb_one_one hσ k) rfl
  refine ⟨by fun_prop, fun γ hγ g ↦ ?_, K'.comap jf jf_cont, fun k hk g ↦ ?_⟩
  · -- `diag(γ, 1)` is a rational point
    have hγ_rat : j (γ, 1) ∈ (stdSpace E X).Γ := by simpa [j]
    calc algFormCoeff 1 t ψ (j (γ * g, 1, u))
      _ = algFormCoeff 1 t ψ (j (γ, 1) * j (g, 1, u)) := by simp [← map_mul]
      _ = algFormCoeff 1 t ψ (j (g, 1, u)) := h_rat _ hγ_rat _
  · -- the preimage of the level `K'` under `jf` is a level of the restriction
    calc algFormCoeff 1 t ψ (j (g * (1, k), 1, u))
      _ = algFormCoeff 1 t ψ (j (g, 1, u) * (1, jf k)) := by simp [← j_fin, ← map_mul]
      _ = algFormCoeff 1 t ψ (j (g, 1, u)) := h_level (jf k) hk _

/-- Suppose every intertwiner from weight `(κ, e)` to weight `(κ₀, e₀)` is a multiple of `A`
(`SpansBranchingMaps`). Then so is a matrix `B` with `B ρ(diag(y, 1)) = ρ₀(y) B` for all `y` in the
archimedean group of the block. Here `ρ` and `ρ₀` are the representations `conjWeylMatrix` of
weights `(κ, e)` and `(κ₀, e₀)`, and `diag(y, 1)` is the archimedean part of `G.blockEmb hσ`. -/
lemma exists_eq_smul_of_intertwines {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    {A B : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ}
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (hB : ∀ y : GInf E (1 : ι → ℤˣ),
      B * conjWeylMatrix κ e (G.blockEmb hσ ((y, (1 : Gf E ι)), (1 : G E (1 : Unit → ℤˣ)))).1 =
        conjWeylMatrix κ₀ e₀ y * B) :
    ∃ C : ℂ, B = C • A := by
  -- `conjWeylMatrix` acts through complex conjugation: apply `hB` to the conjugate `y` of `g`.
  refine hA B fun g hg ↦ ?_
  let y : InfinitePlace E → USign (1 : ι → ℤˣ) :=
    fun τ ↦ ⟨(g τ).map (starRingEnd ℂ), map_conj_mem_uSign_one (hg τ)⟩
  let d : GInf E (1 : X → ℤˣ) := (G.blockEmb hσ ((y, (1 : Gf E ι)), (1 : G E (1 : Unit → ℤˣ)))).1
  -- The conjugate `x` of `d = diag(y, 1)` is `diag(g, 1)`, as the conjugate of `y` is `g`.
  let x : InfinitePlace E → GL X ℂ := fun τ ↦ (d τ : GL X ℂ).map (starRingEnd ℂ)
  have hx (τ : InfinitePlace E) : (x τ).val =
      GL.blockScalar (fun _ : InfinitePlace E ↦ σ) (fun w ↦ (g w).val) 1 τ := by
    rw [GeneralLinearGroup.val_map_apply, val_fst_blockEmb_one]
    ext a b
    obtain ⟨a | a, rfl⟩ := σ.surjective a <;> obtain ⟨b | b, rfl⟩ := σ.surjective b <;>
      simp [GL.blockScalar, y]
  have hy : (fun τ ↦ (y τ : GL ι ℂ).map (starRingEnd ℂ)) = g := by
    ext
    simp [y]
  refine ⟨x, hx, ?_⟩
  calc B * weylRep κ e x
    _ = conjWeylMatrix κ₀ e₀ y * B := hB y
    _ = weylRep κ₀ e₀ g * B := by rw [conjWeylMatrix_eq_weylRep_map_conj, hy]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Let `V` be standard, `diag = G.blockEmb hσ` the embedding of the product of the block and the
rank-one group, and `A` a matrix of which every intertwiner from weight `(κ, e)` to weight
`(κ₀, e₀)` is a multiple (`SpansBranchingMaps`). For a linear form `t` and a vector `c` there is
`C` such that, for algebraic forms `ψ`, finite points `u` of rank one, every level `K` (an open
subgroup of `stdLevel`) and automorphic `Φ(x, g) = L_g(ρ₀(x) c)`, the integral of
`Φ(h) ψ_t(diag(h, u))` over `Γ \ G` is `C / [stdLevel : K]` times the class integral at level `K` of
`g ↦ L_g(A ψ(diag(g, u)))`. Here `ρ₀ = conjWeylRep κ₀ e₀`, `ψ_t = algFormCoeff 1 t ψ` and
`[stdLevel : K] = stdLevelIndex K`. -/
lemma integral_algFormCoeff_blockEmb {s : ι → ℤˣ}
    (V : Space E ι s) [hV : V.IsStd] {σ : ι ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = s ⊕ᵥ 1)
    {A : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ}
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (c : WeylIndex ι κ₀ → ℂ) :
    ∃ C : ℂ,
      ∀ (ψ : AlgForm X κ e) (Φ : G E s → ℂ) (u : Gf E Unit)
        (L : Gf E ι → (WeylIndex ι κ₀ → ℂ) →ₗ[ℂ] ℂ) (K : Subgroup (Gf E ι)) [IsLevel K],
      V.IsAutomorphic Φ →
      (∀ (x : GInf E s) (g : Gf E ι), Φ (x, g) = L g (conjWeylRep κ₀ e₀ x c)) →
      ∫ h : G E s, Φ h * algFormCoeff 1 t ψ (G.blockEmb hσ (h, 1, u)) ∂V.quotMeasure =
        C / stdLevelIndex K *
          classIntegral stdRatPoints K fun g : Gf E ι ↦
            L g (A *ᵥ ψ.val (G.blockEmb hσ ((1, g), 1, u)).2) := by
  -- Averaging the rank-one map `t.smulRight c` over the archimedean group gives an intertwiner `B`,
  -- and `B = C • A` by `hA`. The integral over `Γ \ G` is an archimedean integral, which
  -- produces `B`, inside a class sum over the finite part.
  -- A standard space has all signs `1` and the identity as its point.
  induction hV
  let j : G E (1 : ι → ℤˣ) × G E (1 : Unit → ℤˣ) →* G E (1 : X → ℤˣ) := G.blockEmb hσ
  -- The archimedean group of the block acts on weight `(κ, e)` through `x ↦ diag(x, 1)`.
  let R : GInf E (1 : ι → ℤˣ) →* Matrix (WeylIndex X κ) (WeylIndex X κ) ℂ :=
    (conjWeylMatrix κ e).comp
      ((MonoidHom.fst _ _).comp (j.comp ((MonoidHom.inl _ _).prod 1)))
  let M : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ := (t.smulRight c).toMatrix'
  have hR : Continuous R := (continuous_conjWeylMatrix κ e 1).comp
    (by fun_prop : Continuous fun x : GInf E (1 : ι → ℤˣ) ↦ (j ((x, 1), 1)).1)
  have hρ₀ : Continuous fun x : GInf E (1 : ι → ℤˣ) ↦ conjWeylMatrix κ₀ e₀ x :=
    continuous_conjWeylMatrix κ₀ e₀ 1
  -- The average `B` of `ρ₀(x) M R(x⁻¹)` intertwines `R` with `ρ₀`.
  obtain ⟨B, hB_comm, hB_int⟩ :=
    exists_intertwining_mean volume (conjWeylMatrix κ₀ e₀) R M (by fun_prop)
  obtain ⟨C, hC⟩ : ∃ C : ℂ, B = C • A := exists_eq_smul_of_intertwines hσ hA hB_comm
  refine ⟨C, fun ψ Φ u L K hK hΦ hΦ_eq ↦ ?_⟩
  -- The restriction `h ↦ ψ_t(diag(h, u))` is automorphic, so the integral over `Γ \ G` is the class
  -- integral of the archimedean integrals, divided by the index `stdLevelIndex K`.
  have h_prod : (stdSpace E ι).IsAutomorphic fun h ↦ Φ h * algFormCoeff 1 t ψ (j (h, 1, u)) :=
    hΦ.map₂ (isAutomorphic_algFormCoeff_blockEmb hσ t ψ u) fun a b ↦ a * b
  rw [integral_eq_classIntegral_of_isLevel h_prod hK, eq_comm, div_eq_inv_mul, mul_assoc,
    ← classIntegral_const_mul]
  congr with g
  -- At each finite point `g`, the archimedean integral is `hB_int` for the linear form
  -- `N ↦ L g (N *ᵥ v)`, with `v` the value of `ψ` at `diag(g, u)`.
  let v : WeylIndex X κ → ℂ := ψ.val (j ((1, g), 1, u)).2
  have h_integrand (x : GInf E (1 : ι → ℤˣ)) :
      L g ((conjWeylMatrix κ₀ e₀ x * M * R x⁻¹) *ᵥ v) =
        Φ (x, g) * algFormCoeff 1 t ψ (j ((x, g), 1, u)) := by
    -- The archimedean part of `diag((x, g), u)` is `diag(x, 1)`; its finite part is `diag(g, u)`.
    have h_rank_one : M *ᵥ R x⁻¹ *ᵥ v = t (R x⁻¹ *ᵥ v) • c := LinearMap.toMatrix'_mulVec _ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, h_rank_one, mulVec_smul, map_smul, smul_eq_mul,
      hΦ_eq, mul_comm]
    rfl
  calc C * L g (A *ᵥ v)
    _ = L g (B *ᵥ v) := by rw [hC, smul_mulVec, map_smul, smul_eq_mul]
    _ = ∫ x, L g ((conjWeylMatrix κ₀ e₀ x * M * R x⁻¹) *ᵥ v) :=
      (hB_int (L g ∘ₗ toLin'.toLinearMap.flip v)).symm
    _ = ∫ x, Φ (x, g) * algFormCoeff 1 t ψ (j ((x, g), 1, u)) :=
      integral_congr_ae (.of_forall h_integrand)

end New.Seesaw

end

end GrhPort8
