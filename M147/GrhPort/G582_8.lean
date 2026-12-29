module

public import GrhPort.G575_7
public import GrhPort.G568_7
public import GrhPort.G523_3
public import GrhPort.G526_9
public import GrhPort.G395_9
public import GrhPort.G515_8

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Frames.TopFloor
section GrhPort0

/-!
# The density at the last entry

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the pairing over a fibre and the density at the last entry. The pairing of
the scaled orbital integrals over the fixer of `z` in G^(ϱ), `PlaceData.fiberPairing`, is a function
of `e = l⁻¹ z` on the last vector quadric. At a large lattice datum it agrees there with a step
function. Its integral over the vectors `e` with a given pairing `⟨z, e⟩` is the density
`PlaceData.lastEntryDensity`. The file proves four things. This density is continuous. Its sums
against positive semidefinite matrices, over heads with one common last entry, are nonnegative. Its
Fourier transform in the last entry is the form of floor `𝔰.ϱ`. Finally, the file bounds, by the
fiber pairing at a point, the sums of the pairings of scaled orbital integrals over the congruence
cosets of the links that lie over that point.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.sum_fiberPairing_nonneg`: At a large lattice datum
  `F` and at every vector `e`, the sum of the fiber pairings of the heads `ω a` against a positive
  semidefinite matrix `R` is a nonnegative real.
* `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric`: At a large
  lattice datum `F`, the form `F.floorForm 𝔰.ϱ` with the weight `ψ (ξ θ)` on the last diagonal entry
  `θ` of the frame Gram matrix is the integral, over the points `e` of the last vector quadric, of
  `ψ (ξ ⟨z, e⟩)` (`z` the last frame vector) times any continuous function `Φ` that extends the
  fiber pairing.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` give measures on these groups (`F.measureH` on `besselH`) and a congruence subgroup
  `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that they are large lattice data at a finite
  place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
* `PlaceData.scaledOrbitalIntegral` (in `New.Spanning.Frames.TopCorrelation`) is the normalized
  orbital integral of the finite Bessel vector of `Z` at `w_p l⁻¹`, indexed by pairs of cosets.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Set ENNReal SemilocalField FloorGroups InnerProductSpace
  ComplexOrder Function PlaceData Filter Finset

section FiberPairing

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) {j : Type} [Fintype j]

open scoped Classical in
/-- The pairing of the scaled orbital integrals of `Z` with heads `p` and `q` at `k * l`, integrated
over `k` in `besselH`, the fixer of the last frame vector `z` in the floor group G^(ϱ), as a
function of the vector `e = l⁻¹ z` for `l` in G^(ϱ); it is zero off the orbit of `z`. -/
def PlaceData.fiberPairing (e : 𝔰.BesselIndex → A) : ℂ :=
  if h : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e then
    ∫ k : T.G, ⟪scaledOrbitalIntegral Z p (k * h.choose),
      scaledOrbitalIntegral Z q (k * h.choose)⟫_ℂ ∂F.measureH
  else 0

/-- Two elements `l`, `l'` of the floor group G^(ϱ) with `l'⁻¹ z = l⁻¹ z` differ on the left by an
element of `besselH`, the fixer in G^(ϱ) of the last frame vector `z`. -/
lemma mul_inv_mem_besselH_of_orbitPoint_eq {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {l l' : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ)
    (hl' : l' ∈ T.floorGroup 𝔰.ϱ) (h_point : orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l) :
    l' * l⁻¹ ∈ T.besselH := by
  simpa only [inv_inv] using partialUnitriangularGroup_inf_floorGroup_last.le
    (inv_mul_mem_of_orbitPoint_eq (inv_mem hl') (inv_mem hl) (by simpa using h_point))

/-- For `l` in the floor group G^(ϱ) = `T.floorGroup 𝔰.ϱ`, the fixer of the hyperbolic pairs,
`fiberPairing Z p q` at `orbitPoint 𝔰.top l = l⁻¹ z` is the integral over `k` of the pairing of
`scaledOrbitalIntegral Z p (k * l)` and `scaledOrbitalIntegral Z q (k * l)`. Here `k` is integrated
against `F.measureH`, the measure of the place datum on `besselH`, the fixer of `z` in G^(ϱ). -/
lemma PlaceData.fiberPairing_orbitPoint {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    fiberPairing Z p q (orbitPoint 𝔰.top l) =
      ∫ k : T.G, ⟪scaledOrbitalIntegral Z p (k * l),
        scaledOrbitalIntegral Z q (k * l)⟫_ℂ ∂F.measureH := by
  -- The chosen element is `l` up to `besselH` on the left, and `F.measureH` is right invariant.
  have h_ex : ∃ l' ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l := ⟨l, hl, rfl⟩
  let l' : T.G := h_ex.choose
  obtain ⟨hl', h_point⟩ : l' ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l :=
    h_ex.choose_spec
  have h_fix : l' * l⁻¹ ∈ T.besselH := mul_inv_mem_besselH_of_orbitPoint_eq hl hl' h_point
  have h_pres : MeasurePreserving (fun k : T.G ↦ k * (l' * l⁻¹)) F.measureH F.measureH :=
    ⟨measurable_mul_const _, by rw [← mconv_dirac, F.measureH_mconv_dirac h_fix]⟩
  let f (g : T.G) : ℂ := ⟪scaledOrbitalIntegral Z p g, scaledOrbitalIntegral Z q g⟫_ℂ
  calc fiberPairing Z p q (orbitPoint 𝔰.top l)
    _ = ∫ k, f (k * l') ∂F.measureH := dite_eq_left h_ex
    _ = ∫ k, f (k * (l' * l⁻¹) * l) ∂F.measureH := by simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = ∫ k, f (k * l) ∂F.measureH :=
      h_pres.integral_comp (measurableEmbedding_mulRight _) fun k ↦ f (k * l)

/-- Every `l` in `T.floorGroup 𝔰.ϱ` maps `lastVectorQuadric T` into itself. Here
`lastVectorQuadric T` is the set of vectors with no component along the hyperbolic pairs and with
the norm of the last frame vector `z`. -/
lemma mulVec_mem_lastVectorQuadric {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) {e : 𝔰.BesselIndex → A}
    (he : e ∈ lastVectorQuadric T) : (l : GL 𝔰.BesselIndex A).val *ᵥ e ∈ lastVectorQuadric T := by
  obtain ⟨h_floor, h_norm⟩ : (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
      star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z := he
  refine ⟨fun i hi ↦ ?_, (U.form_mulVec_mulVec l e e).trans h_norm⟩
  -- The row `i` of `l` is that of the identity matrix.
  have h_row (a : 𝔰.BesselIndex) :
      (l : GL 𝔰.BesselIndex A) i a = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i a :=
    apply_eq_one_apply_of_mem_floorGroup hl i a (.inl ⟨hi, hi⟩)
  simp [mulVec, dotProduct, h_row, Matrix.one_apply, h_floor i hi]

/-- The pairings of the scaled orbital integrals of `Z` at `l`, for the heads `ω a`, summed against
a matrix `R`. If `R` is the Gram matrix of vectors `x a`, this is the squared norm of the sum over
`a` of the scaled orbital integrals tensored with the `x a`. -/
def PlaceData.headSumNormSq (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (l : T.G) : ℂ :=
  ∑ a : j, ∑ b : j, R a b * ⟪scaledOrbitalIntegral Z (ω a) l, scaledOrbitalIntegral Z (ω b) l⟫_ℂ

/-- Let `F` be a place datum and `Z` a group between the congruence subgroup `F.congruenceSubgroup`
and the integral unitary group. The sum `headSumNormSq Z R ω l` against `R` of the pairings of the
scaled orbital integrals with heads `ω a` splits over the coordinates `x` of these integrals, which
are pairs of cosets of `F.congruenceSubgroup` in `Z`: the term of `x` is `v^* R v` for the vector
`v a = scaledOrbitalIntegral Z (ω a) l x`. -/
lemma PlaceData.headSumNormSq_eq_sum {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {j : Type} [Fintype j] (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (l : T.G) :
    headSumNormSq Z R ω l = ∑ x : Z.Cosets × Z.Cosets,
      star (fun a : j ↦ scaledOrbitalIntegral Z (ω a) l x) ⬝ᵥ R *ᵥ fun a : j ↦
        scaledOrbitalIntegral Z (ω a) l x := by
  let c (a : j) : EuclideanSpace ℂ (Z.Cosets × Z.Cosets) := scaledOrbitalIntegral Z (ω a) l
  calc headSumNormSq Z R ω l
    _ = ∑ a : j, ∑ b : j, ∑ x : Z.Cosets × Z.Cosets, star (c a x) * (R a b * c b x) := by
      simp [c, headSumNormSq, inner, mul_sum, mul_comm, mul_assoc]
    _ = ∑ x : Z.Cosets × Z.Cosets, ∑ a : j, ∑ b : j, star (c a x) * (R a b * c b x) := by
      simp only [sum_comm (γ := Z.Cosets × Z.Cosets)]
    _ = _ := by simp [c, mulVec, dotProduct, mul_sum]

/-- The pairings of the scaled orbital integrals of `Z` at `l` for the heads `ω a`, summed against a
positive semidefinite matrix `R`, give a nonnegative real. -/
lemma PlaceData.headSumNormSq_nonneg {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    (l : T.G) : 0 ≤ headSumNormSq Z R ω l := by
  rw [headSumNormSq_eq_sum]
  exact sum_nonneg fun x _ ↦ hR.dotProduct_mulVec_nonneg _

/-- For `l` in the floor group `T.floorGroup 𝔰.ϱ`, the vector `orbitPoint 𝔰.top l = l⁻¹ z` lies in
`lastVectorQuadric T`: it has no component along the hyperbolic pairs and has the norm of the last
frame vector `z`. -/
lemma orbitPoint_mem_lastVectorQuadric {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    orbitPoint 𝔰.top l ∈ lastVectorQuadric T := by
  have hz : Pi.single (𝔰.besselFrame 𝔰.top) 1 ∈ lastVectorQuadric T := by
    refine ⟨fun i hi ↦ Pi.single_eq_of_ne ?_ 1, by simp⟩
    rintro rfl
    simp at hi
  exact mulVec_mem_lastVectorQuadric (inv_mem hl) hz

namespace IntegralPlace.IsLargeLatticeData

/-- If the form `T` of shape `𝔰` has a large lattice datum `F`, the index set `𝔰.κ` of the basis
vectors outside the hyperbolic pairs and the last frame vector has at least two elements. -/
lemma two_le_card {F : PlaceData ι T (m + 1)} [_h : P.IsLargeLatticeData F] :
    2 ≤ Fintype.card 𝔰.κ := by
  have h_rank : Fintype.card 𝔰.κ + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
  omega

/-- Let `F` be a large lattice datum, `R` a positive semidefinite matrix, and `l` in the floor group
G^(ϱ). Let `headSumNormSq Z R ω (g * l)`, the nonnegative sum against `R` of the pairings of scaled
orbital integrals, be integrated over `g` in `besselH`, the fixer in G^(ϱ) of the last frame vector
`z`. The integral is the sum against `R` of the fiber pairings of the heads `ω a` at `l⁻¹ z`. -/
lemma lintegral_headSumNormSq_eq {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) {j : Type}
    [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∫⁻ g : T.G, ENNReal.ofReal (headSumNormSq Z R ω (g * l)).re ∂F.measureH =
      ENNReal.ofReal
        (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) (orbitPoint 𝔰.top l)).re := by
  have h_int (a b : j) : Integrable
      (fun g : T.G ↦ ⟪scaledOrbitalIntegral Z (ω a) (g * l),
        scaledOrbitalIntegral Z (ω b) (g * l)⟫_ℂ) F.measureH :=
    integrable_inner_scaledOrbitalIntegral Z (ω a) (ω b) hl
  simpa only [fiberPairing_orbitPoint Z _ _ hl, headSumNormSq] using
    lintegral_ofReal_re_sum_sum_mul (R := R) h_int fun g ↦ headSumNormSq_nonneg Z hR ω (g * l)

/-- If `F` is a large lattice datum (`P.IsLargeLatticeData F`) and `R` is positive semidefinite,
then for every vector `e` the sum `∑ a b, R a b * fiberPairing Z (ω a) (ω b) e` is a nonnegative
real. -/
lemma sum_fiberPairing_nonneg {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) {j : Type}
    [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    (e : 𝔰.BesselIndex → A) : 0 ≤ ∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) e := by
  by_cases h_orbit : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e
  · -- At `l⁻¹ z` the sum is the integral over `besselH` of `headSumNormSq Z R ω (g * l) ≥ 0`.
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e := h_orbit
    have h_int (a b : j) : Integrable
        (fun g : T.G ↦ ⟪scaledOrbitalIntegral Z (ω a) (g * l),
          scaledOrbitalIntegral Z (ω b) (g * l)⟫_ℂ) F.measureH :=
      integrable_inner_scaledOrbitalIntegral Z (ω a) (ω b) hl
    simpa only [fiberPairing_orbitPoint Z _ _ hl] using
      sum_sum_mul_integral_nonneg (R := R) h_int fun g ↦ headSumNormSq_nonneg Z hR ω (g * l)
  · simp [fiberPairing, h_orbit]

/-- The scaled orbital integral of the finite Bessel vector of `Z` with head `r` does not change
when the inverse link `l` is multiplied on the left by an element of
`besselH ⊓ F.congruenceSubgroup`, the fixer of the hyperbolic pairs and the last frame vector in the
congruence subgroup. -/
lemma _root_.New.Floors.PlaceData.scaledOrbitalIntegral_mul_left {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (r : ℕ → Aˣ) {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup)
      (l : T.G) :
    scaledOrbitalIntegral Z r (k * l) = scaledOrbitalIntegral Z r l := by
  have hW (y : T.G) : Z.besselVector ((weylElem 𝔰.ϱ r * (k * l)⁻¹)⁻¹ * y) =
      Z.besselVector ((weylElem 𝔰.ϱ r * l⁻¹)⁻¹ * y) := by
    simp [mul_assoc, besselVector_mul_left Z hk]
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral,
    besselOrbitalIntegral_congr F.groupMeasure fun y _ ↦ hW y]

/-- Let the elements `β θ` of a group lie in distinct left cosets of a subgroup `K`, so that at most
one `g * β θ` lies in `K`. If `c θ ≤ b` whenever `g * β θ ∈ K`, then the sum of the `c θ` over the
`θ` with `g * β θ ∈ K` is at most `b`. -/
lemma _root_.New.Floors.sum_indicator_mul_le_of_inv_mul_mem {G i : Type*} [Group G] [Fintype i]
    {K : Subgroup G} {β : i → G} (h_sep : ∀ θ θ' : i, (β θ)⁻¹ * β θ' ∈ K → θ = θ') {g : G}
    {c : i → ℝ≥0∞} {b : ℝ≥0∞} (h_le : ∀ θ : i, g * β θ ∈ K → c θ ≤ b) :
    ∑ θ : i, (K : Set G).indicator (fun _ : G ↦ c θ) (g * β θ) ≤ b := by
  by_cases h_mem : ∃ θ : i, g * β θ ∈ K
  · obtain ⟨θ, hθ⟩ := h_mem
    have h_other (θ' : i) (hθ' : θ' ≠ θ) : g * β θ' ∉ K := fun h_mem' ↦
      hθ' (h_sep θ' θ (by simpa [mul_assoc] using mul_mem (inv_mem h_mem') hθ))
    rw [Fintype.sum_eq_single θ fun θ' hθ' ↦ indicator_of_notMem (h_other θ' hθ') _,
      indicator_of_mem hθ]
    exact h_le θ hθ
  · simp [indicator_of_notMem (not_exists.1 h_mem _)]

/-- Let `F` be a large lattice datum and `R` a positive semidefinite matrix. Let the elements `l θ`
of the floor group G^(ϱ) lie over one vector `e = (l θ)⁻¹ z` and in distinct right cosets of the
congruence subgroup `F.congruenceSubgroup`. Then the sums `headSumNormSq Z R ω (l θ)` against `R` of
the pairings of scaled orbital integrals, times the volume of the congruence subgroup in `besselH`,
the fixer of `z` in G^(ϱ), add up to at most the sum of the fiber pairings at `e` against `R`. -/
lemma sum_headSumNormSq_le_fiberPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {j : Type} [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef)
    (ω : j → ℕ → Aˣ) {e : 𝔰.BesselIndex → A} {i : Type} [Fintype i] {l : i → T.G}
    (hl : ∀ θ : i, l θ ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l θ) = e)
    (h_sep : ∀ θ θ' : i, l θ * (l θ')⁻¹ ∈ F.congruenceSubgroup → θ = θ') :
    F.measureH F.congruenceSubgroup * ∑ θ : i, ENNReal.ofReal (headSumNormSq Z R ω (l θ)).re ≤
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) e).re := by
  -- The right side is an integral over `besselH`. Each `θ` gives a coset of the congruence group
  -- on which the integrand is the term of `θ`, and these cosets are disjoint.
  obtain _ | ⟨⟨θ₀⟩⟩ := isEmpty_or_nonempty i
  · rw [univ_eq_empty, sum_empty, mul_zero]
    exact zero_le
  obtain ⟨l₀, hl₀, rfl⟩ : ∃ l₀ ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l₀ = e := ⟨l θ₀, hl θ₀⟩
  -- `l₀ = β θ * l θ` with `β θ` in `besselH`. For `g` in `besselH` with `g * β θ` in
  -- `F.congruenceSubgroup`, the scaled orbital integrals at `g * l₀` are those at `l θ`.
  let β (θ : i) : T.G := l₀ * (l θ)⁻¹
  have hβ (θ : i) : β θ ∈ besselH := by
    obtain ⟨h_floor, h_point⟩ : l θ ∈ T.floorGroup 𝔰.ϱ ∧
        orbitPoint 𝔰.top (l θ) = orbitPoint 𝔰.top l₀ := hl θ
    exact mul_inv_mem_besselH_of_orbitPoint_eq h_floor hl₀ h_point.symm
  have h_coset (θ : i) (g : T.G) (hg : g ∈ besselH) (hgβ : g * β θ ∈ F.congruenceSubgroup)
      (r : ℕ → Aˣ) : scaledOrbitalIntegral Z r (l θ) = scaledOrbitalIntegral Z r (g * l₀) := by
    have h_arg : g * l₀ = g * β θ * l θ := by simp [β, mul_assoc]
    rw [h_arg, scaledOrbitalIntegral_mul_left Z r ⟨mul_mem hg (hβ θ), hgβ⟩]
  have β_sep (θ θ' : i) (h_quot : (β θ)⁻¹ * β θ' ∈ F.congruenceSubgroup) : θ = θ' :=
    h_sep θ θ' (by simpa [β, mul_assoc] using h_quot)
  have h_mem : ∀ᵐ g : T.G ∂F.measureH, g ∈ besselH := F.ae_measureH_mem_besselH
  let I (g : T.G) : ℝ≥0∞ := ENNReal.ofReal (headSumNormSq Z R ω g).re
  calc F.measureH F.congruenceSubgroup * ∑ θ : i, I (l θ)
    _ = ∑ θ : i, ∫⁻ g, (F.congruenceSubgroup : Set T.G).indicator (fun _ ↦ I (l θ)) (g * β θ)
          ∂F.measureH := by
      simp_rw [← lintegral_mconv_dirac, F.measureH_mconv_dirac (hβ _),
        lintegral_indicator_const measurableSet_unitaryLevel, mul_sum, mul_comm]
    _ = ∫⁻ g, ∑ θ : i, (F.congruenceSubgroup : Set T.G).indicator (fun _ ↦ I (l θ)) (g * β θ)
          ∂F.measureH :=
      (lintegral_finsetSum _ (by fun_prop (disch := exact measurableSet_unitaryLevel))).symm
    _ ≤ ∫⁻ g, I (g * l₀) ∂F.measureH := by
      refine lintegral_le_of_ae_imp h_mem fun g hg ↦
        sum_indicator_mul_le_of_inv_mul_mem β_sep fun θ hθ ↦ le_of_eq ?_
      simp only [I, headSumNormSq, h_coset θ g hg hθ]
    _ = ENNReal.ofReal
          (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) (orbitPoint 𝔰.top l₀)).re :=
      lintegral_headSumNormSq_eq Z hR ω hl₀

/-- At a large lattice datum `F`, the fiber pairing, as a function on the orbit of the last frame
vector `z` under the floor group G^(ϱ), is invariant under the matrices of
`besselH ⊓ F.congruenceSubgroup`, the fixer of the hyperbolic pairs and `z` in the congruence
subgroup. -/
lemma fiberPairing_mulVec {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup) {l : T.G}
    (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    fiberPairing Z p q ((k : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top l) =
      fiberPairing Z p q (orbitPoint 𝔰.top l) := by
  obtain ⟨hk_fix, -⟩ : k ∈ besselH ∧ k ∈ F.congruenceSubgroup := Subgroup.mem_inf.1 hk
  have hk' : k ∈ T.floorGroup 𝔰.ϱ := floorGroup_anti 𝔰.ϱ.le_succ hk_fix
  have h_point : (k : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top l =
      orbitPoint 𝔰.top (l * k⁻¹) := by
    rw [orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev, inv_inv]
    rfl
  -- Substitute `k * y` for `y` in the scaled orbital integral; `k` commutes with the Weyl element.
  have h_corr (r : ℕ → Aˣ) (g : T.G) :
      scaledOrbitalIntegral Z r (g * (l * k⁻¹)) = scaledOrbitalIntegral Z r (g * l) := by
    let w : T.G := weylElem 𝔰.ϱ r
    unfold scaledOrbitalIntegral
    refine congrArg ((F.headDensity 𝔰.ϱ r 1).toReal • ·) (PiLp.ext fun i ↦ ?_)
    change ∫ y : T.G, Z.besselVector y i.1 * starRingEnd ℂ
          (Z.besselVector ((w * (g * (l * k⁻¹))⁻¹)⁻¹ * y) i.2) ∂F.groupMeasure =
      ∫ y : T.G, Z.besselVector y i.1 * starRingEnd ℂ
          (Z.besselVector ((w * (g * l)⁻¹)⁻¹ * y) i.2) ∂F.groupMeasure
    rw [← integral_mul_left_eq_self _ k]
    simp [w, mul_assoc, (weylElem_mul_left_comm hk').2, besselVector_mul_left Z hk]
  rw [h_point, fiberPairing_orbitPoint Z p q hl,
    fiberPairing_orbitPoint Z p q (mul_mem hl (inv_mem hk'))]
  simp only [h_corr]

/-- At a large lattice datum `F` there is a compact subset `C` of the floor group `T.floorGroup 𝔰.ϱ`
such that `fiberPairing Z p q e` vanishes unless `e` is in the image of `C` under
`orbitPoint 𝔰.top`. -/
lemma exists_isCompact_fiberPairing_support {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ C : Set T.G, IsCompact C ∧
      C ⊆ T.floorGroup 𝔰.ϱ ∧
      ∀ e : 𝔰.BesselIndex → A, fiberPairing Z p q e ≠ 0 → e ∈ orbitPoint 𝔰.top '' C := by
  obtain ⟨C, hC, h_supp⟩ : ∃ C : Set T.G, IsCompact C ∧
      ∀ l ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z p l ≠ 0 → l ∈ C :=
    exists_isCompact_scaledOrbitalIntegral_support Z p
  refine ⟨C ∩ T.floorGroup 𝔰.ϱ, hC.inter_right (isClosed_of_entries_eq_one mem_floorGroup),
    inter_subset_right, fun e he ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e :=
    by_contra fun h_off ↦ he (dite_eq_right h_off)
  -- Some `k * l` with `k` in `besselH` has a nonzero scaled orbital integral; its point is the
  -- same.
  obtain ⟨k, hk, h_ne⟩ : ∃ k ∈ T.besselH, scaledOrbitalIntegral Z p (k * l) ≠ 0 := by
    by_contra! h_zero
    refine he ((fiberPairing_orbitPoint Z p q hl).trans (integral_eq_zero_of_ae ?_))
    filter_upwards [F.ae_measureH_mem_besselH] with k hk
    simp [h_zero k hk]
  obtain ⟨hk_tri, hk_floor⟩ : k ∈ partialUnitriangularGroup 𝔰.n ∧ k ∈ T.floorGroup 𝔰.ϱ :=
    partialUnitriangularGroup_inf_floorGroup_last.ge hk
  have hkl : k * l ∈ T.floorGroup 𝔰.ϱ := mul_mem hk_floor hl
  have k_fix : orbitPoint 𝔰.top k = Pi.single (𝔰.besselFrame 𝔰.top) 1 :=
    (mem_partialUnitriangularGroup_succ_iff hk_floor).1 hk_tri
  refine ⟨k * l, ⟨h_supp _ hkl h_ne, hkl⟩, ?_⟩
  calc orbitPoint 𝔰.top (k * l)
    _ = ((l⁻¹ : T.G) : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top k := by
      rw [orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev]
      rfl
    _ = orbitPoint 𝔰.top l := by rw [k_fix, orbitPoint]

/-- Let the form `T` have a large lattice datum `F`, let the units of `A` be open, and let `z` be
the last frame vector. The map `l ↦ orbitPoint 𝔰.top l = l⁻¹ z` has local sections on
`lastVectorQuadric T`, the vectors without components in the hyperbolic planes that have the norm of
`z`. For `l` in `T.floorGroup 𝔰.ϱ`, there is a map `σ` tending to `1` at `l⁻¹ z`. Every point `x` of
the quadric near `l⁻¹ z` then has `σ x` in `T.floorGroup 𝔰.ϱ` and
`orbitPoint 𝔰.top (l * σ x) = x`. -/
lemma exists_section_orbitPoint {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]
    [IsOpenUnits A] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∃ σ : (𝔰.BesselIndex → A) → T.G, Tendsto σ (nhds (orbitPoint 𝔰.top l)) (nhds 1) ∧
      ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
        σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x := by
  -- Conjugate by `l` the Eichler map that takes `l x` to `z`.
  obtain ⟨u, hu_dual, hu_last⟩ : ∃ u : 𝔰.BesselIndex → A,
      star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧ u (𝔰.besselFrame 𝔰.top) = 0 :=
    h.exists_isotropic
  have h_open : Topology.IsOpenEmbedding (Units.val : Aˣ → A) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  let z : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame 𝔰.top) 1
  have h_move : Tendsto (fun x : 𝔰.BesselIndex → A ↦ (l : GL 𝔰.BesselIndex A).val *ᵥ x)
      (nhds (orbitPoint 𝔰.top l)) (nhds z) :=
    Continuous.tendsto' (by fun_prop) _ _ (orbitPoint_eq_iff.1 rfl)
  have h_inv : ContinuousAt Ring.inverse (z (𝔰.besselFrame 𝔰.top)) := by
    have hz_one : z (𝔰.besselFrame 𝔰.top) = (1 : Aˣ) := Pi.single_eq_same _ _
    have h_units : Continuous fun a : Aˣ ↦ Ring.inverse (a : A) :=
      Units.continuous_coe_inv.congr (by simp)
    rw [hz_one]
    exact h_open.continuousAt_iff.1 h_units.continuousAt
  have h_eichler : Tendsto (topEichler hu_dual hu_last) (nhds z) (nhds 1) := by
    rw [← topEichler_single hu_dual hu_last]
    exact continuousAt_topEichler hu_dual hu_last h_inv
  have h_unit : ∀ᶠ e in nhds z, IsUnit (e (𝔰.besselFrame 𝔰.top)) :=
    (h_open.isOpen_range.preimage (by fun_prop)).mem_nhds ⟨1, by simp [z]⟩
  refine ⟨fun x : 𝔰.BesselIndex → A ↦
    l⁻¹ * topEichler hu_dual hu_last ((l : GL 𝔰.BesselIndex A).val *ᵥ x) * l, ?_, ?_⟩
  · simpa using ((h_eichler.comp h_move).const_mul l⁻¹).mul_const l
  · filter_upwards [h_move.eventually h_unit] with x hx_unit hx
    let e : 𝔰.BesselIndex → A := (l : GL 𝔰.BesselIndex A).val *ᵥ x
    obtain ⟨h_floor, h_norm⟩ : (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
        star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z := mulVec_mem_lastVectorQuadric hl hx
    refine ⟨mul_mem (mul_mem (inv_mem hl) (topEichler_mem_floorGroup _ _ h_floor)) hl, ?_⟩
    -- The Eichler map of `e = l x` sends `e` to `z`.
    have h_sends : (topEichler hu_dual hu_last e : GL 𝔰.BesselIndex A).val *ᵥ e = z :=
      orbitPoint_eq_iff.1 (orbitPoint_topEichler hu_dual hu_last h_norm hx_unit)
    rw [orbitPoint_eq_iff]
    simpa [e, z, mul_assoc, ← mulVec_mulVec] using h_sends

/-- At a large lattice datum `F`, the fiber pairing `fiberPairing Z p q` is locally constant along
the last vector quadric `lastVectorQuadric T` at the points `orbitPoint 𝔰.top l = l⁻¹ z`, for `l` in
the floor group `T.floorGroup 𝔰.ϱ` and `z` the last frame vector. Near such a point it takes the
same value at every point of the quadric. -/
lemma eventually_fiberPairing_eq {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] [IsOpenUnits A] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
      fiberPairing Z p q x = fiberPairing Z p q (orbitPoint 𝔰.top l) := by
  obtain ⟨σ, σ_tendsto, σ_spec⟩ : ∃ σ : (𝔰.BesselIndex → A) → T.G,
      Tendsto σ (nhds (orbitPoint 𝔰.top l)) (nhds 1) ∧
      ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
        σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x :=
    h.exists_section_orbitPoint hl
  -- The scaled orbital integrals do not see `σ x` when it is near `1`.
  have h_near (r : ℕ → Aˣ) : ∀ᶠ x in nhds (orbitPoint 𝔰.top l), σ x ∈ T.floorGroup 𝔰.ϱ →
      ∀ g ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z r (g * σ x) = scaledOrbitalIntegral Z r g :=
    σ_tendsto (eventually_scaledOrbitalIntegral_mul_eq_self Z r).curry_nhds.self_of_nhds
  filter_upwards [σ_spec, h_near p, h_near q] with x hσ hp hq hx
  obtain ⟨σ_mem, h_point⟩ : σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x := hσ hx
  rw [← h_point, fiberPairing_orbitPoint Z p q hl, fiberPairing_orbitPoint Z p q (mul_mem hl σ_mem)]
  refine integral_congr_ae (F.ae_measureH_mem_besselH.mono fun k hk ↦ ?_)
  have hkl : k * l ∈ T.floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl
  have hp_eq : scaledOrbitalIntegral Z p (k * (l * σ x)) = scaledOrbitalIntegral Z p (k * l) := by
    rw [← mul_assoc, hp σ_mem _ hkl]
  have hq_eq : scaledOrbitalIntegral Z q (k * (l * σ x)) = scaledOrbitalIntegral Z q (k * l) := by
    rw [← mul_assoc, hq σ_mem _ hkl]
  simp only [hp_eq, hq_eq]

/-- At a large lattice datum `F`, the fiber pairing agrees on the last vector quadric with a
function `Φ` of compact support that is invariant under small translations and under
`besselH ⊓ F.congruenceSubgroup`, the fixer of the hyperbolic pairs and the last frame vector in the
congruence subgroup. -/
lemma exists_step_function_eqOn_fiberPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] :
    ∃ Φ : (𝔰.BesselIndex → A) → ℂ,
      HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric T, Φ e = fiberPairing Z p q e := by
  obtain ⟨C, hC, hC_floor, h_supp⟩ : ∃ C : Set T.G, IsCompact C ∧ C ⊆ T.floorGroup 𝔰.ϱ ∧
      ∀ e : 𝔰.BesselIndex → A, fiberPairing Z p q e ≠ 0 → e ∈ orbitPoint 𝔰.top '' C :=
    exists_isCompact_fiberPairing_support Z p q
  have h_integral : besselH ⊓ F.congruenceSubgroup ≤ (intGL 𝔰.BesselIndex P.integers).subgroupOf
    T.G := by
    intro k hk
    obtain ⟨-, h_int, -⟩ : k ∈ besselH ∧ (k : GL 𝔰.BesselIndex A) ∈ intGL 𝔰.BesselIndex P.integers ∧
        IsIntMatrix P.integers (F.levelUnit⁻¹ • ((k : GL 𝔰.BesselIndex A).val - 1)) :=
      Subgroup.mem_inf.1 hk
    exact h_int
  refine exists_step_function_extension h_integral (hC.image (continuous_orbitPoint (b := 𝔰.top)))
    ?_ ?_ ?_
  · -- the support lies in the image of `C`, which is on the quadric
    intro x hx
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ C, orbitPoint 𝔰.top l = x := h_supp x hx
    exact ⟨mem_image_of_mem _ hl, orbitPoint_mem_lastVectorQuadric (hC_floor hl)⟩
  · intro k hk x hx
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ C, orbitPoint 𝔰.top l = x := h_supp x hx
    exact fiberPairing_mulVec Z p q hk (hC_floor hl)
  · rintro _ ⟨l, hl, rfl⟩
    exact eventually_fiberPairing_eq Z p q (hC_floor hl)

/-- At a large lattice datum `F`, the form `F.floorForm 𝔰.ϱ` with the weight `ψ (ξ θ)` on the last
diagonal entry `θ` of the frame Gram matrix is the integral, over the points `e` of the last vector
quadric, of `ψ (ξ ⟨z, e⟩)` (`z` the last frame vector) times any continuous function `Φ` that
extends the fiber pairing. -/
lemma floorForm_top_eq_integral_floorQuadric {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] (ξ : A) {Φ : (𝔰.BesselIndex → A) → ℂ}
    (hΦ : Continuous Φ) (Φ_eq : ∀ e ∈ lastVectorQuadric T, Φ e = fiberPairing Z p q e) :
    F.floorForm 𝔰.ϱ p q Z.besselVector
        (fun x : T.G ↦ P.ψ (ξ * T.frameGram x.val 𝔰.top 𝔰.top)) =
      ∫ e : 𝔰.BesselIndex → A, P.ψ (ξ * (T.splitGram *ᵥ e) 𝔰.z) * Φ e
        ∂F.floorQuadricMeasure 𝔰.top := by
  -- The measure on the floor group is `F.measureH ∗ₘ F.floorMeasure 𝔰.ϱ`, and `orbitPoint` maps
  -- `F.floorMeasure 𝔰.ϱ` to the measure of the top quadric.
  let f (l : T.G) : ℂ :=
    P.ψ (ξ * T.frameGram l⁻¹.val 𝔰.top 𝔰.top) * ⟪scaledOrbitalIntegral Z p l,
      scaledOrbitalIntegral Z q l⟫_ℂ
  obtain ⟨f_int, h_form⟩ : Integrable f (F.measureH ∗ₘ F.floorMeasure 𝔰.ϱ) ∧
      F.floorForm 𝔰.ϱ p q Z.besselVector
          (fun x : T.G ↦ P.ψ (ξ * T.frameGram x.val 𝔰.top 𝔰.top)) =
        ∫ l, f l ∂(F.measureH ∗ₘ F.floorMeasure 𝔰.ϱ) := by
    rw [← partialGroupMeasure_top]
    exact floorForm_top_eq_integral Z p q ξ
  have h_entry (l k : T.G) (hk : k ∈ T.besselH) :
      T.frameGram (k * l)⁻¹.val 𝔰.top 𝔰.top = (T.splitGram *ᵥ orbitPoint 𝔰.top l) 𝔰.z := by
    -- The factor `k⁻¹` fixes `z`, and the entry at `l⁻¹` is `⟨z, l⁻¹ z⟩`.
    have hk_inv : k⁻¹ ∈ T.partialUnitriangularGroup (𝔰.top + 1) ⊓ T.floorGroup 𝔰.top :=
      partialUnitriangularGroup_inf_floorGroup_last.ge (inv_mem hk)
    have h_one : orbitPoint 𝔰.top (1 : T.G) = Pi.single (𝔰.besselFrame 𝔰.top) 1 :=
      orbitPoint_eq_iff.2 (one_mulVec _)
    calc T.frameGram (k * l)⁻¹.val 𝔰.top 𝔰.top
      _ = T.frameGram (1 * l⁻¹ : T.G) 𝔰.top 𝔰.top := by
        rw [_root_.mul_inv_rev, (frameGram_diag_mul hk_inv l⁻¹).2, one_mul]
      _ = star (orbitPoint 𝔰.top (1 : T.G)) ⬝ᵥ T.splitGram *ᵥ orbitPoint 𝔰.top l := by
        rw [frameGram_eq_form_orbitPoint]
      _ = (T.splitGram *ᵥ orbitPoint 𝔰.top l) 𝔰.z := by simp [h_one]
  have h_pres : MeasurePreserving (orbitPoint 𝔰.top) (F.floorMeasure 𝔰.ϱ)
      (F.floorQuadricMeasure 𝔰.top) :=
    measurePreserving_orbitPoint 𝔰.top
  calc
    _ = ∫ l, ∫ k, f (k * l) ∂F.measureH ∂F.floorMeasure 𝔰.ϱ := by
      rw [h_form, mconv, integral_map measurable_mul.aemeasurable f_int.aestronglyMeasurable]
      exact integral_prod_symm _ (f_int.comp_measurable measurable_mul)
    _ = ∫ l, P.ψ (ξ * (T.splitGram *ᵥ orbitPoint 𝔰.top l) 𝔰.z) * Φ (orbitPoint 𝔰.top l)
        ∂F.floorMeasure 𝔰.ϱ := by
      refine integral_congr_ae (F.ae_floorMeasure_mem.mono fun l hl ↦ ?_)
      have h_fiber : Φ (orbitPoint 𝔰.top l) =
          ∫ k, ⟪scaledOrbitalIntegral Z p (k * l),
            scaledOrbitalIntegral Z q (k * l)⟫_ℂ ∂F.measureH :=
        (Φ_eq _ (orbitPoint_mem_lastVectorQuadric hl)).trans (fiberPairing_orbitPoint Z p q hl)
      simp only [h_fiber, ← integral_const_mul]
      refine integral_congr_ae (F.ae_measureH_mem_besselH.mono fun k hk ↦ ?_)
      simp only [f, h_entry l k hk]
    _ = _ := by
      rw [← h_pres.map_eq, integral_map h_pres.aemeasurable (by fun_prop)]

end IntegralPlace.IsLargeLatticeData

end FiberPairing

section TopDensity

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {j : Type} [Fintype j] {N : A}

/-- The density at the last entry `t = p 𝔰.ϱ` of the head `p`: the integral of the fiber pairing of
the heads `p`, `q` over the vectors `e` of the last vector quadric with `⟨z, e⟩ = t` (`z` the last
frame vector), with `(modulus π)⁻¹` times the measure `dx / d⟨x, x⟩` on the sphere over `t`. It is
used with `π * star π = N`, so that this factor is `|N| ^ (-1/2)`, and for heads with `q 𝔰.ϱ = t`,
although the definition does not read `q 𝔰.ϱ`. -/
def PlaceData.lastEntryDensity (π : Aˣ) [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) :
      ℂ :=
  (P.modulus π)⁻¹.toReal * ∫ x : 𝔰.κ → A, fiberPairing Z p q (vectorOfLastEntry π (p 𝔰.ϱ) x)
    ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π (p 𝔰.ϱ))

variable {π : Aˣ} [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]

namespace IntegralPlace.IsLargeLatticeData

/-- Descent from the last entry. Let `π` be a unit with `π * star π = N`, and `F` a large lattice
datum of `latticeMiddleGram 𝔰 N`. This is the Gram matrix in the lattice basis of the sum of the
standard form on `𝔰.κ → A` and a line spanned by `z` of norm `-N`. The density
`lastEntryDensity π Z p q` is `(modulus π)⁻¹` times the integral of `fiberPairing Z p q` over the
vectors `e` of the last vector quadric with `⟨z, e⟩ = p 𝔰.ϱ`. Replace the entries `p 𝔰.ϱ`, `q 𝔰.ϱ`
by `unitOrOne t` (`t` if it is a unit, else `1`). Then the density times `P.ψ (ξ t)` is integrable
in `t`. Its integral is `F.floorForm 𝔰.ϱ p q Z.besselVector` with the weight `P.ψ (ξ θ)`, where `θ`
is the last diagonal entry of the frame Gram matrix. -/
lemma integral_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) (ξ : A) :
    let f (t : A) : ℂ := P.ψ (ξ * t) *
      lastEntryDensity π Z (update p 𝔰.ϱ (unitOrOne t)) (update q 𝔰.ϱ (unitOrOne t))
    Integrable f ∧ ∫ t : A, f t = F.floorForm 𝔰.ϱ p q Z.besselVector
      fun x : (latticeMiddleGram 𝔰 N).G ↦
        P.ψ (ξ * (latticeMiddleGram 𝔰 N).frameGram x.val 𝔰.top 𝔰.top) := by
  -- Both sides are the integral over the top quadric of `g e = ψ (ξ ⟨z, e⟩) Φ e`, where `Φ` is the
  -- step function that extends the fiber pairing.
  intro f
  obtain ⟨Φ, Φ_supp, Φ_unif, -, Φ_eq⟩ : ∃ Φ : (𝔰.BesselIndex → A) → ℂ, HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N), Φ e = fiberPairing Z p q e :=
    exists_step_function_eqOn_fiberPairing Z p q
  have Φ_cont : Continuous Φ := (isLocallyConstant_of_eventually_add Φ_unif).continuous
  let g (e : 𝔰.BesselIndex → A) : ℂ := P.ψ (ξ * ((latticeMiddleGram 𝔰 N).splitGram *ᵥ e) 𝔰.z) * Φ e
  have g_cont : Continuous g := .mul (by fun_prop) Φ_cont
  let slice (t : A) : ℂ :=
    (P.modulus π)⁻¹.toReal * ∫ x, g (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
      (lastEntrySphereIndex π t)
  obtain ⟨slice_int, slice_eq⟩ :
      Integrable slice ∧ ∫ t, slice t = ∫ e, g e ∂F.floorQuadricMeasure 𝔰.top :=
    F.integral_floorQuadricMeasure_top hN h.two_le_card g_cont Φ_supp.mul_left
  -- Almost every `t` is a unit, and the fiber pairing does not see the entry `𝔰.ϱ` of the heads.
  have f_eq : slice =ᵐ[volume] f := by
    filter_upwards [P.ae_isUnit] with _ ⟨t, ht⟩
    subst ht
    have h_heads (e : 𝔰.BesselIndex → A) :
        fiberPairing Z (update p 𝔰.ϱ t) (update q 𝔰.ϱ t) e = fiberPairing Z p q e := by
      simp [fiberPairing, scaledOrbitalIntegral, headDensity, prod_range, LT.lt.ne]
    have h_sphere : ∫ x, Φ (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
      (lastEntrySphereIndex π t) =
        ∫ x, fiberPairing Z p q (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
          (lastEntrySphereIndex π t) :=
      integral_congr_ae ((ae_vectorOfLastEntry_mem_lastVectorQuadric hN h.two_le_card _).mono
        fun _ ↦ Φ_eq _)
    have h_last (x : 𝔰.κ → A) :
        ((latticeMiddleGram 𝔰 N).splitGram *ᵥ vectorOfLastEntry π (t : A) x) 𝔰.z = t :=
      (form_vectorOfLastEntry hN).2
    simp only [slice, f, g, lastEntryDensity, update_self, unitOrOne_val, h_last,
      integral_const_mul, h_heads, h_sphere]
    ring
  refine ⟨slice_int.congr f_eq, ?_⟩
  rw [← integral_congr_ae f_eq, slice_eq,
    floorForm_top_eq_integral_floorQuadric Z p q ξ Φ_cont Φ_eq]

/-- Let `π` be a unit with `π * star π = N`, and let `F` be a large lattice datum of the lattice
form `latticeMiddleGram 𝔰 N`, whose last frame vector `z` has norm `-N`. Then the density
`lastEntryDensity π Z p q` is continuous as a function of the pair `(p, q)`. -/
lemma continuous_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) :
    Continuous (lastEntryDensity π Z).uncurry := by
  classical
  -- Near `(p, q)` the fiber pairing does not change, and its step function `Φ` does not see the
  -- change of the last entry. What moves is the sphere; the fiber measures are weakly continuous.
  refine continuous_iff_continuousAt.2 fun (p, q) ↦ ?_
  obtain ⟨Φ, Φ_supp, Φ_unif, -, Φ_eq⟩ : ∃ Φ : (𝔰.BesselIndex → A) → ℂ, HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N), Φ e = fiberPairing Z p q e :=
    exists_step_function_eqOn_fiberPairing Z p q
  have Φ_cont : Continuous Φ := (isLocallyConstant_of_eventually_add Φ_unif).continuous
  have h_emb : Topology.IsClosedEmbedding
      (vectorOfLastEntry π (p 𝔰.ϱ) : (𝔰.κ → A) → 𝔰.BesselIndex → A) :=
    isClosedEmbedding_vectorOfLastEntry
  have h_weak : Continuous fun b ↦ ∫ x, Φ (vectorOfLastEntry π (p 𝔰.ϱ) x) ∂P.normFiberMeasure 𝔰.κ
    b :=
    (isDisintegration_normFiberMeasure h.two_le_card).continuous_integral
      (Φ_cont.comp h_emb.continuous)
      (Φ_supp.comp_isClosedEmbedding h_emb)
  have h_level : Continuous fun z : (ℕ → Aˣ) × (ℕ → Aˣ) ↦ lastEntrySphereIndex π (z.1 𝔰.ϱ : A) := by
    fun_prop
  refine ((h_weak.comp h_level).const_mul ((P.modulus π)⁻¹.toReal : ℂ)).continuousAt.congr ?_
  have h_corr (r : ℕ → Aˣ) : ∀ᶠ r' in nhds r, ∀ l ∈ (latticeMiddleGram 𝔰 N).floorGroup 𝔰.ϱ,
      scaledOrbitalIntegral Z r' l = scaledOrbitalIntegral Z r l := by
    filter_upwards [(Continuous.prodMk_left 1).continuousAt
      (eventually_scaledOrbitalIntegral_mul_eq_self Z r)]
      with r' h_eq l hl
    simpa only [mul_one] using h_eq (one_mem _) l hl
  have h_shift : Tendsto (fun z : (ℕ → Aˣ) × (ℕ → Aˣ) ↦
      vectorOfLastEntry π ((z.1 𝔰.ϱ : A) - p 𝔰.ϱ) (0 : 𝔰.κ → A)) (nhds (p, q)) (nhds 0) :=
    Continuous.tendsto' (by fun_prop) (p, q) 0 (by simp [vectorOfLastEntry, ← Pi.zero_def])
  filter_upwards [prod_mem_nhds (h_corr p) (h_corr q), h_shift.eventually Φ_unif]
    with z ⟨hp, hq⟩ hΦ
  -- `z` is a pair of heads near `(p, q)`; the density at `z` is the integral of `Φ` on its sphere
  have h_pairing (e : 𝔰.BesselIndex → A) : fiberPairing Z z.1 z.2 e = fiberPairing Z p q e := by
    by_cases h_orbit : ∃ l ∈ (latticeMiddleGram 𝔰 N).floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e
    · obtain ⟨l, hl, rfl⟩ : ∃ l ∈ (latticeMiddleGram 𝔰 N).floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e :=
        h_orbit
      rw [fiberPairing_orbitPoint Z z.1 z.2 hl, fiberPairing_orbitPoint Z p q hl]
      refine integral_congr_ae (F.ae_measureH_mem_besselH.mono fun k hk ↦ ?_)
      have hkl : k * l ∈ floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl
      simp only [hp _ hkl, hq _ hkl]
    · simp [fiberPairing, h_orbit]
  have h_add (x : 𝔰.κ → A) :
      vectorOfLastEntry π (p 𝔰.ϱ) x + vectorOfLastEntry π ((z.1 𝔰.ϱ : A) - p 𝔰.ϱ) (0 : 𝔰.κ → A) =
        vectorOfLastEntry π (z.1 𝔰.ϱ) x := by
    rw [vectorOfLastEntry, vectorOfLastEntry, vectorOfLastEntry, ← mulVec_add]
    congr 1
    simp [funext_iff, mul_sub]
  change (P.modulus π)⁻¹.toReal * ∫ x, Φ (vectorOfLastEntry π (p 𝔰.ϱ) x)
      ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π (z.1 𝔰.ϱ : A)) = lastEntryDensity π Z z.1 z.2
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_vectorOfLastEntry_mem_lastVectorQuadric hN h.two_le_card _] with x hx
  rw [h_pairing, ← Φ_eq _ hx, ← h_add, hΦ]

/-- Let `π * star π = N`, and let `F` be a large lattice datum of `latticeMiddleGram 𝔰 N`. The fiber
pairing at `vectorOfLastEntry π t x = x - N⁻¹ t z` is integrable in `x` for
`P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)`, the fiber measure `dx / d⟨x, x⟩` of the sphere
`x* x = t t̄ / N - N`. -/
lemma integrable_fiberPairing_vectorOfLastEntry {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A]
    (hN : π * star ↑π = N) (t : A) :
    Integrable (fun x : 𝔰.κ → A ↦ fiberPairing Z p q (vectorOfLastEntry π t x))
      (P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)) := by
  -- On the sphere the pairing agrees with a continuous function of compact support.
  let μ : Measure (𝔰.κ → A) := P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)
  have : IsFiniteMeasureOnCompacts μ :=
    (isDisintegration_normFiberMeasure h.two_le_card).isFiniteMeasureOnCompacts _
  have h_emb : Topology.IsClosedEmbedding (vectorOfLastEntry π t : (𝔰.κ → A) → 𝔰.BesselIndex → A) :=
    isClosedEmbedding_vectorOfLastEntry
  obtain ⟨Φ, Φ_supp, Φ_unif, -, Φ_eq⟩ : ∃ Φ : (𝔰.BesselIndex → A) → ℂ, HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N), Φ e = fiberPairing Z p q e :=
    exists_step_function_eqOn_fiberPairing Z p q
  have Φ_cont : Continuous Φ := (isLocallyConstant_of_eventually_add Φ_unif).continuous
  have Φ_int : Integrable (Φ ∘ vectorOfLastEntry π t) μ :=
    (Φ_cont.comp h_emb.continuous).integrable_of_hasCompactSupport
      (Φ_supp.comp_isClosedEmbedding h_emb)
  exact Φ_int.congr ((ae_vectorOfLastEntry_mem_lastVectorQuadric hN h.two_le_card _).mono fun _ ↦
    Φ_eq _)

/-- For heads `ω a` with a common last entry `t`, the sum of the densities against a matrix `R` is
`(modulus π)⁻¹` times the sum against `R` of the integrals of the fiber pairings over the sphere of
`t`. -/
lemma _root_.New.Floors.PlaceData.sum_lastEntryDensity_eq
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) =
      (P.modulus π)⁻¹.toReal * ∑ a : j, ∑ b : j, R a b * ∫ x : 𝔰.κ → A,
        fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
          (lastEntrySphereIndex π t) := by
  simp only [lastEntryDensity, ht, mul_sum, mul_left_comm (R _ _)]

/-- Let `π * star π = N`, and let `F` be a large lattice datum of `latticeMiddleGram 𝔰 N`. Suppose
the heads `ω a` have a common last entry `ω a 𝔰.ϱ = t`, and `R` is a positive semidefinite matrix.
Then the sum `∑ a, ∑ b, R a b * lastEntryDensity π Z (ω a) (ω b)` is a nonnegative real. -/
lemma sum_lastEntryDensity_nonneg {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N)
    {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) := by
  have h_sphere : 0 ≤ ∑ a : j, ∑ b : j, R a b * ∫ x : 𝔰.κ → A,
      fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
        (lastEntrySphereIndex π t) :=
    sum_sum_mul_integral_nonneg (fun a b ↦
      integrable_fiberPairing_vectorOfLastEntry Z (ω a) (ω b) hN t)
      fun x ↦ sum_fiberPairing_nonneg Z hR ω (vectorOfLastEntry π t x)
  rw [sum_lastEntryDensity_eq Z R ω ht]
  exact mul_nonneg (Complex.zero_le_real.2 toReal_nonneg) h_sphere

/-- Let `π * star π = N`, and let `F` be a large lattice datum of `latticeMiddleGram 𝔰 N`. Take
heads `ω a` (sequences of units) with a common last entry `ω a 𝔰.ϱ = t` and a positive semidefinite
matrix `R`. Then the sum of `lastEntryDensity π Z (ω a) (ω b)` against `R` is nonnegative. It is
`(P.modulus π)⁻¹` times the integral of the sums of `fiberPairing Z (ω a) (ω b)` against `R` at
`vectorOfLastEntry π t x = x - N⁻¹ t z`. Here `x` is integrated against
`P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)`, the fiber measure `dx / d⟨x, x⟩` of the sphere
`x* x = t t̄ / N - N`. -/
lemma sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N)
    {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) ∧
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b)).re =
        (P.modulus π)⁻¹ * ∫⁻ x : 𝔰.κ → A, ENNReal.ofReal
            (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x)).re
          ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t) := by
  refine ⟨sum_lastEntryDensity_nonneg Z hN hR ω ht, ?_⟩
  let μ : Measure (𝔰.κ → A) := P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)
  have h_sphere : ∫⁻ x : 𝔰.κ → A, ENNReal.ofReal
      (∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x)).re ∂μ =
        ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * ∫ x : 𝔰.κ → A,
          fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x) ∂μ).re :=
    lintegral_ofReal_re_sum_sum_mul
      (fun a b ↦ integrable_fiberPairing_vectorOfLastEntry Z (ω a) (ω b) hN t)
      fun x ↦ sum_fiberPairing_nonneg Z hR ω (vectorOfLastEntry π t x)
  rw [sum_lastEntryDensity_eq Z R ω ht, h_sphere, Complex.re_ofReal_mul, ofReal_mul toReal_nonneg,
    ofReal_toReal (by simp)]

end IntegralPlace.IsLargeLatticeData

end TopDensity

end New.Floors

end

end GrhPort0

-- New.Spanning.MainTerm.KloostermanSum
section GrhPort1

/-!
# The orbital integral at the finite places is a Kloosterman sum

Let `𝖴` be the unipotent group `New.Shape.Form.besselU` over a finite place, or a product of finite
places, let `K(M)` be the principal congruence subgroup of a level `M`, and let `ψ_𝖴` be the
character of `𝖴`. The finite Bessel function `χ` is `ψ_𝖴(u)` on `u K(M)` and zero off `𝖴 K(M)`.

* `New.Floors.PlaceData.kloostermanSum`: the sum of `ψ_𝖴(u) conj ψ_𝖴(u')` over the pairs `u`, `u'`
  in `𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`.
* `New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply`: the entry
  `(a, b)` of the orbital integral of the finite Bessel vector at `x` is the volume of `K(M)` times
  the Kloosterman sum of `x` at `s = a b⁻¹`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `𝔰.ϱ` hyperbolic planes and a middle space with
  Gram matrix `T`. The group `T.G` is its unitary group.
* `New.Floors.PlaceData ι T (m + 1)`: the data of a place. They include the level `M = F.levelUnit`
  and a basis of the middle space made of `m + 2` hyperbolic pairs and orthonormal vectors indexed
  by `ι`.
* `New.Floors.IntegralPlace.IsLargeLatticeData`: these data come from the lattice of vectors
  integral over `P.integers`, with conditions on the rank, the character of the place and the group.
* `New.Floors.IntegralPlace.extendedBesselChar`: the finite Bessel function `χ`.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`: for a group `Z` between `K(M)` and the
  integral points, the vector of the translates of `χ` by the cosets of `K(M)` in `Z`.
* `New.besselOrbitalIntegral μ W x`: the orbital integral of `W(y) ⊗ W(x⁻¹ y)^*` over `y`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

open MeasureTheory Measure Function

/-- Let `μ` be a left invariant measure on a group `G` and `J` an open subgroup of finite volume.
The integral of a function on the cosets `y J` is the volume of `J` times its sum over the cosets.
If the sum does not converge, both sides are zero. -/
lemma New.integral_comp_quotientMk {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] {J : Subgroup G} (hJ : IsOpen (J : Set G)) (_h_fin : μ J ≠ ⊤)
    (f : G ⧸ J → ℂ) : ∫ y : G, f y ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  -- The image of `μ` on the countable discrete quotient is `μ J` times the counting measure.
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have : Countable (G ⧸ J) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  let : MeasurableSpace (G ⧸ J) := ⊤
  have h_meas : Measurable (QuotientGroup.mk : G → G ⧸ J) := fun s _ ↦
    ((isOpen_discrete s).preimage QuotientGroup.continuous_mk).measurableSet
  have h_map : μ.map QuotientGroup.mk = μ J • (count : Measure (G ⧸ J)) := by
    refine ext_of_singleton fun q ↦ ?_
    obtain ⟨a : G, rfl⟩ := QuotientGroup.mk_surjective q
    have h_coset : QuotientGroup.mk ⁻¹' {(a : G ⧸ J)} = (fun y : G ↦ a⁻¹ * y) ⁻¹' J :=
      Set.ext fun y ↦ by simp [eq_comm (b := (a : G ⧸ J)), QuotientGroup.eq]
    simp [Measure.map_apply h_meas (measurableSet_singleton _), h_coset]
  have h_count : ∫ q : G ⧸ J, f q ∂count = ∑' q : G ⧸ J, f q := by
    by_cases hf : Integrable f count
    · simp [integral_countable hf]
    · rw [integral_undef hf, tsum_eq_zero_of_not_summable]
      rwa [← summable_norm_iff, ← integrable_count_iff]
  rw [← integral_map h_meas.aemeasurable measurable_from_top.aestronglyMeasurable, h_map,
    integral_smul_measure, h_count, Measure.real]

lemma New.inv_mul_out_coe_mem {G : Type*} [Group G] (J : Subgroup G) (y : G) :
    y⁻¹ * (y : G ⧸ J).out ∈ J :=
  QuotientGroup.eq.1 (y : G ⧸ J).out_eq'.symm

namespace New.Floors

open IntegralPlace PlaceData

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] (F : PlaceData ι T (m + 1))

/-- The cosets `u (𝖴 ∩ K(M))` in the unipotent group `𝖴 = T.besselU`, where
`K(M) = F.congruenceSubgroup` is the principal congruence subgroup of the place data `F`. In the
type of `F`, `ι` and `m + 1` give the shape of the basis of the middle space in `F`: `m + 2`
hyperbolic pairs and orthonormal vectors indexed by `ι`. -/
abbrev PlaceData.UnipotentCosets : Type := T.besselU ⧸ F.congruenceSubgroup.subgroupOf T.besselU

open scoped Classical in
/-- The Kloosterman sum of `x` at `s`: the sum of `χ(u) conj χ(u')` over the pairs of cosets
`u`, `u'` in `𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`, each coset being read through its chosen
representative. Here `𝖴 = T.besselU` is the Bessel unipotent group, `K(M) = F.congruenceSubgroup` is
the principal congruence subgroup of level `M = F.levelUnit`, and
`χ = extendedBesselChar F.levelUnit` is the finite Bessel function, which on `𝖴` is the character
`ψ_𝖴`. -/
def PlaceData.kloostermanSum (x s : T.G) : ℂ :=
  ∑' w : F.UnipotentCosets × F.UnipotentCosets,
    if s⁻¹ * ((w.1.out : T.G)⁻¹ * x * (w.2.out : T.G)) ∈ F.congruenceSubgroup then
      extendedBesselChar F.levelUnit (w.1.out : T.G) * star
        (extendedBesselChar F.levelUnit (w.2.out : T.G))
    else 0

variable {F}

lemma PlaceData.inv_mul_out_mem (u : T.besselU) :
    (u : T.G)⁻¹ * ((u : F.UnipotentCosets).out : T.G) ∈ F.congruenceSubgroup :=
  Subgroup.mem_subgroupOf.1 (inv_mul_out_coe_mem (F.congruenceSubgroup.subgroupOf T.besselU) u)

/-- Let `𝖴 = T.besselU` be the Bessel unipotent group (the block upper unitriangular elements of the
unitary group `T.G`) and `K(M) = F.congruenceSubgroup` the principal congruence subgroup of level
`M = F.levelUnit`. Two cosets in `F.UnipotentCosets = 𝖴 / (𝖴 ∩ K(M))` whose chosen representatives
lie in one left coset of `K(M)` in `T.G` are equal. -/
lemma PlaceData.unipotentCosets_eq_of_inv_mul_mem {w w' : F.UnipotentCosets}
    (h_mem : (w.out : T.G)⁻¹ * (w'.out : T.G) ∈ F.congruenceSubgroup) : w = w' := by
  rwa [← w.out_eq', ← w'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]

/-- Let `𝖴 = T.besselU` be the Bessel unipotent group and `K(M) = F.congruenceSubgroup` the
principal congruence subgroup of level `M = F.levelUnit`. If `y ∈ 𝖴 K(M)`, then `y ∈ w K(M)` for the
chosen representative `w` of some coset in `F.UnipotentCosets = 𝖴 / (𝖴 ∩ K(M))`. -/
lemma PlaceData.exists_out_inv_mul_mem {y : T.G}
    (hy : ∃ u ∈ T.besselU, u⁻¹ * y ∈ F.congruenceSubgroup) :
    ∃ w : F.UnipotentCosets, (w.out : T.G)⁻¹ * y ∈ F.congruenceSubgroup := by
  obtain ⟨u, hu, huy⟩ := hy
  exact ⟨(⟨u, hu⟩ : T.besselU),
    by simpa [mul_assoc] using mul_mem (inv_mem (inv_mul_out_mem ⟨u, hu⟩)) huy⟩

/-- An integral point `s` of the unitary group normalises `K(M) = F.congruenceSubgroup`, so the
cosets `s K(M)` and `K(M) s` agree. -/
lemma PlaceData.inv_mul_mem_congruenceSubgroup_iff {s z : T.G}
    (hs : s ∈ unitaryLevel P.integers 1 T.splitGram) :
    s⁻¹ * z ∈ F.congruenceSubgroup ↔ z * s⁻¹ ∈ F.congruenceSubgroup :=
  ⟨fun h ↦ by simpa [mul_assoc] using conj_mem_unitaryLevel hs h,
    fun h ↦ by simpa [mul_assoc] using conj_mem_unitaryLevel (inv_mem hs) h⟩

/-- If `s⁻¹ a b⁻¹` lies in `K(M) = F.congruenceSubgroup` and `a`, `b` are integral points of the
unitary group, then `s` is an integral point. -/
lemma PlaceData.mem_unitaryLevel_one_of_inv_mul_mul_inv_mem {s a b : T.G}
    (ha : a ∈ unitaryLevel P.integers 1 T.splitGram)
    (hb : b ∈ unitaryLevel P.integers 1 T.splitGram)
    (hab : s⁻¹ * a * b⁻¹ ∈ F.congruenceSubgroup) : s ∈ unitaryLevel P.integers 1 T.splitGram := by
  simpa [mul_assoc] using
    mul_mem (mul_mem ha (inv_mem hb)) (inv_mem (unitaryLevel_le_unitaryLevel_one hab))

omit [IsHermitianUnit T.splitGram] in
/-- For a unit `g` let `K(g)` be the subgroup of points integral over `P.integers` and congruent to
`1` modulo `g`, and let `𝖴 = T.besselU` be the Bessel unipotent group. The finite Bessel function
`extendedBesselChar g` is zero off `𝖴 K(g)`; at a point of `𝖴 K(g)`, written as `u k` with a chosen
`u` in `𝖴`, its value is `ψ(σ(u) / g)`, where `ψ = P.ψ` is the additive character of the place and
`σ(u)` is the sum of the entries of `u` at the simple roots. It takes the same value at two points
of a coset `y K(g)`. -/
lemma IntegralPlace.extendedBesselChar_eq_of_inv_mul_mem {g : Aˣ} {y z : T.G}
    (hyz : y⁻¹ * z ∈ unitaryLevel P.integers g T.splitGram) :
      extendedBesselChar g z = extendedBesselChar g y := by
  rw [← extendedBesselChar_mul_of_mem_unitaryLevel (y := y) hyz, mul_inv_cancel_left]

/-- Let `F` be place data for `T` at the finite place `P`, with level `M = F.levelUnit`, principal
congruence subgroup `K(M) = F.congruenceSubgroup` and finite Bessel function
`χ = extendedBesselChar F.levelUnit`. Let `x` be a point of `T.G` and `s` an integral point. Then
the sum of `χ(y s⁻¹) conj χ(x⁻¹ y)` over the cosets `y K(M)`, with `y` the chosen representative, is
the Kloosterman sum of `x` at `s`: the sum of `χ(u) conj χ(u')` over the pairs `u`, `u'` in
`𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`. -/
lemma PlaceData.tsum_extendedBesselChar_mul_star_extendedBesselChar {F : PlaceData ι T (m + 1)}
    (x : T.G) {s : T.G} (hs : s ∈ unitaryLevel P.integers 1 T.splitGram) :
    ∑' q : T.G ⧸ F.congruenceSubgroup, extendedBesselChar F.levelUnit (q.out * s⁻¹) * star
      (extendedBesselChar F.levelUnit (x⁻¹ * q.out)) =
      F.kloostermanSum x s := by
  classical
  -- A term is zero unless `y K(M) = u s K(M) = x u' K(M)` with `u`, `u'` in `𝖴`. These are unique
  -- modulo `𝖴 ∩ K(M)`, and the value is `ψ_𝖴(u) conj ψ_𝖴(u')`. So `(u, u') ↦ x u' K(M)` is a
  -- bijection between the supports of the two sums that preserves the terms.
  refine tsum_eq_tsum_of_ne_zero_bij (fun w ↦ (x * (w.val.2.out : T.G) : T.G)) ?_ ?_ ?_
  · -- The map is injective.
    rintro ⟨⟨w₁, w₁'⟩, hw₁⟩ ⟨⟨w₂, w₂'⟩, hw₂⟩ h_eq
    obtain rfl : w₁' = w₂' :=
      unipotentCosets_eq_of_inv_mul_mem (by simpa [mul_assoc] using QuotientGroup.eq.1 h_eq)
    -- Both `w₁⁻¹ x w₁' s⁻¹` and `w₂⁻¹ x w₁' s⁻¹` lie in `K(M)`.
    simp only [mem_support, ite_ne_right_iff, inv_mul_mem_congruenceSubgroup_iff hs] at hw₁ hw₂
    obtain rfl : w₁ = w₂ :=
      unipotentCosets_eq_of_inv_mul_mem (by simpa [mul_assoc] using mul_mem hw₁.1 (inv_mem hw₂.1))
    rfl
  · -- Every coset with a nonzero term is in the image.
    intro q hq
    obtain ⟨w, h_left : (w.out : T.G)⁻¹ * (q.out * s⁻¹) ∈ F.congruenceSubgroup⟩ :=
      exists_out_inv_mul_mem (exists_besselU_of_extendedBesselChar_ne_zero (left_ne_zero_of_mul hq))
    obtain ⟨w', h_right : (w'.out : T.G)⁻¹ * (x⁻¹ * q.out) ∈ F.congruenceSubgroup⟩ :=
      exists_out_inv_mul_mem
        (exists_besselU_of_extendedBesselChar_ne_zero (star_ne_zero.1 (right_ne_zero_of_mul hq)))
    have h_cond : s⁻¹ * ((w.out : T.G)⁻¹ * x * (w'.out : T.G)) ∈ F.congruenceSubgroup := by
      rw [← mul_assoc, ← inv_mul_mem_congruenceSubgroup_iff hs] at h_left
      simpa [mul_assoc] using mul_mem h_left (inv_mem h_right)
    have h_coset : ((x * (w'.out : T.G) : T.G) : T.G ⧸ F.congruenceSubgroup) = q :=
      (QuotientGroup.eq.2 (by simpa [mul_assoc] using h_right)).trans q.out_eq'
    refine ⟨⟨(w, w'), ?_⟩, h_coset⟩
    rwa [mem_support, ite_eq_left h_cond, ← extendedBesselChar_eq_of_inv_mul_mem h_left,
      ← extendedBesselChar_eq_of_inv_mul_mem h_right]
  · -- The terms agree.
    rintro ⟨⟨w, w'⟩, hw⟩
    have h_cond : s⁻¹ * ((w.out : T.G)⁻¹ * x * (w'.out : T.G)) ∈ F.congruenceSubgroup :=
      (ite_ne_right_iff.1 hw).1
    let y : T.G := ((x * (w'.out : T.G) : T.G) : T.G ⧸ F.congruenceSubgroup).out
    have h_right : (w'.out : T.G)⁻¹ * (x⁻¹ * y) ∈ F.congruenceSubgroup := by
      simpa [mul_assoc] using inv_mul_out_coe_mem F.congruenceSubgroup (x * (w'.out : T.G))
    have h_left : (w.out : T.G)⁻¹ * (y * s⁻¹) ∈ F.congruenceSubgroup := by
      rw [← mul_assoc, ← inv_mul_mem_congruenceSubgroup_iff hs]
      simpa [mul_assoc] using mul_mem h_cond h_right
    rw [ite_eq_left h_cond, extendedBesselChar_eq_of_inv_mul_mem h_left,
      extendedBesselChar_eq_of_inv_mul_mem h_right]

/-- Assume `P.IsLargeLatticeData F`, which says, with `R = P.integers`, that: the form is unimodular
over `R`, and the basis and the level `M = F.levelUnit` are integral;
* the compact set, the close pairs, the positions and the measures of `F` are those given by the
lattice of integral vectors, and some isotropic vector is dual to the last frame vector;
* the rank is large: `ζ_R(m) ^ 𝔰.n ≤ 1 + 2⁻¹ ^ 𝔰.n` for the ideal zeta function `ζ_R`,
`m < 9 * 𝔰.n`, and `ι` has at least `53 * 𝔰.n` elements;
* the character of the place is trivial on traces, and the unitary group `T.G` is unimodular.

Then `μ = F.groupMeasure`, the measure on `T.G` built from `F`, is a Haar measure. Let `Z` be a
group between the principal congruence subgroup `K(M) = F.congruenceSubgroup` and the integral
points, and `a`, `b` cosets of `K(M)` in `Z` whose representatives satisfy `a b⁻¹ ∈ s K(M)`. Let `W`
be the Bessel vector of `Z`, with coordinates `W_a(y) = χ(y a⁻¹)` for the finite Bessel function
`χ = extendedBesselChar F.levelUnit`. Then `∫ W_a(y) conj W_b(x⁻¹ y) dμ(y)` is `μ(K(M))` times the
Kloosterman sum of `x` at `s`. -/
theorem IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply
    [hF : P.IsLargeLatticeData F] (Z : F.IntermediateGroup) (x : T.G) {s : T.G} {a b : Z.Cosets}
    (hab : s⁻¹ * (a.out : T.G) * (b.out : T.G)⁻¹ ∈ F.congruenceSubgroup) :
    besselOrbitalIntegral F.groupMeasure Z.besselVector x (a, b) =
      F.groupMeasure.real F.congruenceSubgroup • F.kloostermanSum x s := by
  have hZ : (Z : Subgroup T.G) ≤ unitaryLevel P.integers 1 T.splitGram := Z.property.2
  have hs : s ∈ unitaryLevel P.integers 1 T.splitGram :=
    mem_unitaryLevel_one_of_inv_mul_mul_inv_mem (hZ a.out.property) (hZ b.out.property) hab
  -- Put `y b` for `y`. The integrand is then constant on the cosets `y K(M)`.
  let Φ (q : T.G ⧸ F.congruenceSubgroup) : ℂ := extendedBesselChar F.levelUnit (q.out * s⁻¹) * star
    (extendedBesselChar F.levelUnit (x⁻¹ * q.out))
  have h_coset (y : T.G) :
      extendedBesselChar F.levelUnit (y * (b.out : T.G) * (a.out : T.G)⁻¹) * star
        (extendedBesselChar F.levelUnit (x⁻¹ * y)) = Φ y := by
    let z : T.G := (y : T.G ⧸ F.congruenceSubgroup).out
    have hz : y⁻¹ * z ∈ F.congruenceSubgroup := inv_mul_out_coe_mem _ y
    have h_first : (y * (b.out : T.G) * (a.out : T.G)⁻¹)⁻¹ * (z * s⁻¹) ∈ F.congruenceSubgroup := by
      simpa [mul_assoc] using conj_mem_unitaryLevel hs (mul_mem hab hz)
    have h_second : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) ∈ F.congruenceSubgroup := by simpa [mul_assoc] using hz
    rw [← extendedBesselChar_eq_of_inv_mul_mem h_first,
      ← extendedBesselChar_eq_of_inv_mul_mem h_second]
  have h_open : IsOpen (F.congruenceSubgroup : Set T.G) := unitaryLevel_open_compact.1
  have h_fin : F.groupMeasure F.congruenceSubgroup ≠ ⊤ :=
    groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one
  calc
    _ = ∫ y : T.G, extendedBesselChar F.levelUnit (y * (a.out : T.G)⁻¹) *
          star (extendedBesselChar F.levelUnit (x⁻¹ * y * (b.out : T.G)⁻¹)) ∂F.groupMeasure := by
      simp [besselOrbitalIntegral, IntermediateGroup.besselVector]
    _ = ∫ y : T.G, extendedBesselChar F.levelUnit (y * (b.out : T.G) * (a.out : T.G)⁻¹) *
          star (extendedBesselChar F.levelUnit (x⁻¹ * y)) ∂F.groupMeasure := by
      rw [← integral_mul_right_eq_self _ (b.out : T.G)]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = ∫ y : T.G, Φ y ∂F.groupMeasure := by simp only [h_coset]
    _ = F.groupMeasure.real F.congruenceSubgroup • ∑' q : T.G ⧸ F.congruenceSubgroup, Φ q :=
      integral_comp_quotientMk F.groupMeasure h_open h_fin Φ
    _ = _ := by rw [tsum_extendedBesselChar_mul_star_extendedBesselChar x hs]

end New.Floors

end

end GrhPort1

-- New.Spanning.MainTerm.GlobalToLocal
section GrhPort2

/-!
# Class sums as orbit sums, and unfolding at a set of primes

This file links the global sums of the filling argument to the local theory at a finite set `T` of
finite places, stable under conjugation. A finite adelic point is studied through its projection
`New.Filling.toPlaces` to `T` and the condition `New.Filling.IsIntegralOff` of being integral off
`T`. This file writes a class sum as a finite sum of orbit sums over the terms in the big cell. It
compares levels, moduli and characters with those at `T`, and it counts images modulo `M` by
measures. It unfolds each orbit sum to a Kloosterman sum at `T` times an orbital integral at
infinity.

With `h_c` the representative `New.Filling.classRep c` of the class `c`,
`New.Filling.translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`, `New.Filling.termsOver c s c'` the set
of rational `γ` for which it is integral of reduction `s` modulo `M`, and
`New.Floors.FloorGroups.weylElem ϱ p` the Weyl element `w_p`. `New.Filling.boundedNonzeroIntegers`
is the finite set of bounded nonzero integers that contains the nonzero leading minors of
contributing terms. `New.Filling.entrySet` is the set 𝒯 of quotients of two of its elements. The
number `New.Filling.termDisc γ` is formed from the last two leading minors of the frame products of
`γ`.

## Main definitions and results

* `New.Filling.exists_amplitudeSum_eq_sum_cosetAmplitude`: a class sum for the cut function is a
  finite sum over the heads with entries in the finite set `New.Filling.entrySet`. Let these entries
  be units off `T` and let all terms over `(c, s, c')` lie in the big cell. If the terms with
  `termDisc γ ≠ 0` and one link have a nonzero sum, those that contribute lie in the double cosets
  of the `w_p σ` for one `σ`. These cosets carry the orbit sums `New.Filling.cosetAmplitude`, over
  the `u γ u'⁻¹` with `u`, `u'` in the unipotent group `New.Shape.Form.besselU`.
* `New.Filling.IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq`: let `B` be a
  subgroup of the finite adelic group and `μ` an s-finite measure at `T`, carried by the projections
  of elements of `B` integral off `T` and right invariant under the projections of `B`. Then the
  order of the image of `B ∩ K` modulo `M` times `μ K(M)` is the `μ`-measure of the integral points.
* `New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`: for `γ = w_p σ` with
  `σ ∈ floorGroup ϱ`, and with `h_c⁻¹ γ h_c'` and the inverses of the entries of `p` integral off
  `T`, the orbit sum is a Kloosterman sum at `T` times an orbital integral at infinity. Each double
  coset unfolds to one integral, the double cosets correspond to the pairs in the Kloosterman sum,
  and the values of the extended Bessel character are its terms.
* `New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude`: so the orbit sum times
  `headDensity` and the mass of `K(M)` is an entry of the integral at `T` times the integral at
  infinity.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.principalLevel`: The group `K` of integral points of
  the finite adelic unitary group, and the kernel `K(M)` of its reduction modulo `M`;
  `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`.
* `New.Filling.amplitude`: The integral of β_c(y) β_c'(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* over the infinite
  points y, with β_c the cutoff `New.Filling.classCutoff` and W the full or the cut Bessel function
  at infinity, according to the argument `side`.
* `New.Floors.IntegralPlace.extendedBesselChar`: The finite Bessel function, a character of u on u
  K(M) for u in 𝖴 = `New.Shape.Form.besselU`, and 0 off 𝖴 K(M).
* `New.Filling.IsFillingData` (in `New.Spanning.MainTerm.FillingLevel`): the place data at `T` is
  large lattice data for the chosen place structure, with modulus the component of `M` at `T`.
* `New.Filling.cosetAmplitude` (in `New.Spanning.MainTerm.FillingLevel`): the sum of the amplitudes
  of the `u γ u'⁻¹` over the pairs of rational points of 𝖴 for which it is a term over `(c, s, c')`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

/-! ### Terms in the big cell and class sums -/

section

/-- For classes `c`, `c'`, the translate `translateByClassReps c c'` (h_c⁻¹ γ h_c') of
`u⁻¹ * γ * u'` equals the inverse of the translate of `u` by `c, c`, times the translate of `γ` by
`c, c'`, times the translate of `u'` by `c', c'`. -/
lemma translateByClassReps_inv_mul_mul (c c' : S.Classes) (u γ u' : S.G E) :
    S.translateByClassReps c c' (u⁻¹ * γ * u') =
      (S.translateByClassReps c c u)⁻¹ * S.translateByClassReps c c' γ *
        S.translateByClassReps c' c' u' := by
  simp [translateByClassReps, mul_assoc]

/-- If `σ` fixes the vectors `e_a`, `e*_a` of the `ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`), so does
its translate `h_c⁻¹ σ h_c'` by class representatives. -/
lemma translateByClassReps_mem_floorGroup {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) (c c' : S.Classes) :
    S.translateByClassReps c c' σ ∈ floorGroup 𝔰.ϱ := by
  simp [mem_floorGroup, Sum.forall, apply_eq_one_apply_of_mem_floorGroup hσ,
    coe_translateByClassReps, classBasis, toBesselH,
    besselLatticeBasis, Matrix.mul_apply, Matrix.one_apply]

/-- Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let
`L = h_c⁻¹ σ h_c'` be its translate by the representatives of the classes `c`, `c'`, and let `z` be
the last frame vector, of index `𝔰.top`. Then `L z = orbitPoint 𝔰.top L⁻¹` is the vector
`c.out⁻¹ ω - (t / N) z` in the lattice basis, where `N = π π̄` with `π = S.piN`. Here
`t = h(z, σ z)` is the last diagonal entry of `S.frameProducts σ`, `ω` holds the coordinates of
`σ z` at the basis vectors `𝔰.indexX₀ j` of `X₀`, and `c.out ∈ U(X₀)` is the chosen representative
of `c`. -/
lemma orbitPoint_top_translateByClassReps_inv {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (c c' : S.Classes) :
    orbitPoint 𝔰.top (S.translateByClassReps c c' σ)⁻¹ =
      vectorOfLastEntry S.piN (algebraMap E (𝔸f E) (S.frameProducts σ 𝔰.top 𝔰.top))
        (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) := by
  -- The change of basis on the right fixes `z`, so the column of `σ` at `z` remains.
  have h_fix : (classBasis c').val *ᵥ Pi.single 𝔰.z 1 = Pi.single 𝔰.z 1 := by
    simp [funext_iff, Sum.forall, classBasis, toBesselH, besselLatticeBasis, Matrix.mul_apply]
  have h_column : orbitPoint 𝔰.top (S.translateByClassReps c c' σ)⁻¹ =
      S.latticeBasis⁻¹.val *ᵥ
        fromBlocks 1 0 0 (fromBlocks (fromBlocks c.out⁻¹.val.val 0 0 1) 0 0 1) *ᵥ
        fun i : 𝔰.BesselIndex ↦ algebraMap E (𝔸f E) (σ.val.val i 𝔰.z) := by
    have h_map : σ.val.val.map (algebraMap E (𝔸f E)) *ᵥ Pi.single 𝔰.z 1 =
        fun i : 𝔰.BesselIndex ↦ algebraMap E (𝔸f E) (σ.val.val i 𝔰.z) := mulVec_single_one _ 𝔰.z
    rw [← h_map, ← h_fix]
    simp [orbitPoint, coe_translateByClassReps, classBasis, toBesselH, ← mulVec_mulVec,
      -mulVec_single]
  rw [h_column, vectorOfLastEntry]
  -- Both sides are the inverse of the lattice basis applied to a vector; compare the vectors.
  congr 1
  simp [funext_iff, Sum.forall, frameGram, splitGram, middleGram, mulVec, ← piN_mul_star,
    ← mul_assoc, ← star_mul, apply_eq_one_apply_of_mem_floorGroup hσ, dotProduct, Matrix.mul_apply]

/-- The norm equation. Let `σ` be an isometry of the hermitian form `h` over `E`, and let it fix the
vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let `z` be the basis
vector `𝔰.z`, the last frame vector (index `𝔰.top`), with `h(z, z) = -N` for the prime `N = S.N`.
Then `N ω̄ · ω = t t̄ - N²`, where `ω` holds the coordinates of `σ z` in the basis of `X₀` indexed
by `𝔰.κ` and `t = h(z, σ z)` is the last diagonal entry of `S.frameProducts σ`. -/
lemma mul_star_dotProduct_eq_last_frameProducts {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    S.N * star (fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) ⬝ᵥ
        (fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z) =
      S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 := by
  -- With `a` the coordinate of `σ z` at `z`, we have `t = -N a` and
  -- `-N = h(σ z, σ z) = ω̄ · ω - N a ā`.
  let ω : 𝔰.κ → E := fun j ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z
  let a : E := σ.val.val 𝔰.z 𝔰.z
  have h_last : S.frameProducts σ 𝔰.top 𝔰.top = -(S.N * a) := by
    simp [a, frameGram, middleGram, splitGram, Matrix.mul_apply]
  have h_form : (σ.val.valᴴ * (S.ratMiddle E).splitGram * σ.val.val) 𝔰.z 𝔰.z =
      (S.ratMiddle E).splitGram 𝔰.z 𝔰.z := by rw [mem_U.1 σ.prop]
  have h_norm : star ω ⬝ᵥ ω + -(star a * S.N * a) = -S.N := by
    simpa [apply_eq_one_apply_of_mem_floorGroup hσ, middleGram, splitGram, Matrix.mul_apply, dotProduct,
      Matrix.one_apply]
      using h_form
  rw [h_last, star_neg, star_mul', star_natCast]
  linear_combination S.N * h_norm

/-- Weyl elements move to the left of the translate: `h_c⁻¹ (w_p σ) h_c' = w_p (h_c⁻¹ σ h_c')`, with
the entries `p` read in the finite adeles on the right. -/
lemma translateByClassReps_weylElem_mul (c c' : S.Classes) (p : ℕ → Eˣ) (σ : S.G E) :
    S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ) =
      weylElem 𝔰.ϱ (Units.map (algebraMap E (𝔸f E)) ∘ p) * S.translateByClassReps c c' σ := by
  -- No `e*_a` has level below `ϱ`.
  have h_level (a : Fin 𝔰.ϱ) : ¬2 * 𝔰.ϱ - a < 𝔰.ϱ := by lia
  -- The Weyl element commutes with the change of basis, entry by entry.
  simp +contextual [Subtype.ext_iff, ← mul_assoc, Units.ext_iff, ← ext_iff, Sum.forall, weylElem,
    weylOn, coe_translateByClassReps, classBasis, toBesselH, besselLatticeBasis,
      fromBlocks_multiply,
    fromCols_mul_fromBlocks, Matrix.mul_apply, Matrix.one_apply, BesselIndex.level, h_level,
    apply_ite (algebraMap E (𝔸f E))]

end

/-- Let `S` satisfy the standing hypotheses `New.Filling.IsAdmissible`. Let `γ` be a term over
`(c, s, c')` (`termsOver`). Suppose that its amplitude for the cut Bessel function W♭, the integral
of `W♭(y) ⊗ W♭(γ⁻¹ y)^*` against the cutoffs of `c`, `c'` over the points `y` at infinity, is
nonzero. Then each nonzero leading minor `δ` of the matrix `S.frameProducts γ = (h(f_j, γ f_l))` of
products of the frame `f` with its image lies in `S.boundedNonzeroIntegers`: it is an integer of `E`
with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place. Here `b = S.b` is the size parameter of
`S` and `n = 𝔰.n = ϱ + 1`. -/
lemma leadingMinor_mem_boundedNonzeroIntegers [WeilData E]
    [S.IsAdmissible] {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (h_amp : S.amplitude .cut c c' γ ≠ 0) {l : Fin (𝔰.n + 1)}
    (h_ne : leadingMinor (S.frameProducts γ) l ≠ 0) :
    leadingMinor (S.frameProducts γ) l ∈ S.boundedNonzeroIntegers := by
  refine ⟨h_ne, IsIntegral.det fun _ _ ↦ isIntegral_frameProducts hγ _ _, fun v ↦ ?_⟩
  -- At some point `y` both `W♭(y)` and `W♭(γ⁻¹ y)` are nonzero. Unipotent translates of the two
  -- points lie in the boxes, and they do not change the minors.
  obtain ⟨y, hy⟩ : ∃ y : InfinitePlace E → 𝔰.G₁, S.besselKernel .cut γ y ≠ 0 := by
    by_contra! h_zero
    exact h_amp (by simp [amplitude, h_zero])
  have h_cut {z : InfinitePlace E → 𝔰.G₁} {i : S.BesselCoord} (hz : S.besselFn .cut z i ≠ 0)
      (w : InfinitePlace E) : InCut (z w) S.b :=
    (S.besselSystem w).isCutPair.inCut_of_ne_zero _ fun h_zero ↦
      hz (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [h_zero]))
  obtain ⟨i, hi⟩ : ∃ i : S.BesselCoord × S.BesselCoord, S.besselKernel .cut γ y i ≠ 0 := by
    by_contra! h_zero
    exact hy (PiLp.ext h_zero)
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ S.classUnipotent c, S.ratToInf u * y ∈ S.boxedPoints :=
    exists_classUnipotent_mul_mem_boxedPoints c (h_cut (left_ne_zero_of_mul hi))
  obtain ⟨u', hu', hu'_box⟩ :
      ∃ u' ∈ S.classUnipotent c', S.ratToInf u' * ((S.ratToInf γ)⁻¹ * y) ∈ S.boxedPoints :=
    exists_classUnipotent_mul_mem_boxedPoints c' (h_cut (star_ne_zero.1 (right_ne_zero_of_mul hi)))
  have h_near : S.IsNear (u * γ * u'⁻¹) :=
    ⟨S.ratToInf u * y, hu_box, by simpa [mul_assoc] using hu'_box⟩
  rw [← leadingMinor_frameGram_besselU_mul (inv_mem hu.1) (inv_mem hu'.1), inv_inv]
  exact h_near.norm_map_leadingMinor_sq_le _ _

/-- Let `S` satisfy the standing hypotheses `New.Filling.IsAdmissible`. Let `u`, `u'` be rational
points of the group 𝖴 = `besselU` of block upper unitriangular isometries. Let `σ` fix the vectors
`e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let `p ϱ = h(z, σ z)` be the
last diagonal entry of `S.frameProducts σ`. Write `w_p` for the Weyl element `weylElem 𝔰.ϱ p`. Let
`γ = u⁻¹ (w_p σ) u'` be a term over `(c, s, c')` (`S.termsOver c s c'`): `h_c⁻¹ γ h_c'` lies in `K`
and has reduction `s`. Suppose that its amplitude `S.amplitude .cut c c' γ` for the cut Bessel
function W♭ is nonzero. Then for every `a ≤ ϱ` the entry `p a` lies in 𝒯 = `S.entrySet`, the finite
set of quotients of two elements of `S.boundedNonzeroIntegers`. -/
lemma entry_mem_entrySet [WeilData E]
    [S.IsAdmissible] {c c' : S.Classes} {s : S.ResidueGL} {u u' σ : S.G E}
    {p : ℕ → Eˣ} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top = p 𝔰.ϱ)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c')
    (h_amp : S.amplitude .cut c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') ≠ 0)
    {a : ℕ} (ha : a ≤ 𝔰.ϱ) : p a ∈ S.entrySet := by
  -- The minors are the products of the first entries, and `p a` is a quotient of two of them.
  have h_prod (l : Fin (𝔰.n + 1)) : ∏ j ∈ Finset.range l, (p j).val ∈ S.boundedNonzeroIntegers := by
    have h_minor : leadingMinor (S.frameProducts (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u')) l =
        ∏ j ∈ Finset.range l, (p j).val :=
      (leadingMinor_frameGram_besselU_mul hu hu' l).trans
        (leadingMinor_weylElem_mul_of_last_entry hσ hθ l)
    rw [← h_minor]
    exact leadingMinor_mem_boundedNonzeroIntegers hγ h_amp
      (by simp [h_minor, Finset.prod_eq_zero_iff])
  refine (Finite.mem_toFinset _).2 ⟨_, h_prod ⟨a + 1, by lia⟩, _, h_prod ⟨a, by lia⟩, ?_⟩
  rw [Finset.prod_range_succ, mul_div_cancel_left₀ _ (by simp [Finset.prod_eq_zero_iff])]

/-- For a star-stable set of places `T`, `integralOff T` is closed under `star`. -/
instance isStarStable_integralOff : IsStarStable (integralOff T) where
  star_mem {a} ha := by
    rw [← sub_adeleOfLocal_mem_iff T] at ha ⊢
    rw [← star_evalPlaces, adeleOfLocal_star, ← star_sub]
    exact star_mem_Ô ha

section

/-- Let `T` be a finite set of finite places, stable under conjugation; integral off `T` means
integral at every finite place outside `T`. Let `u`, `u'` be rational points of the unipotent group
`besselU`. Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs
(`floorGroup 𝔰.ϱ`). Let the inverses of the entries `p a`, `a < ϱ`, be integral off `T`. Suppose
`γ = u⁻¹ (w_p σ) u'` is a term over `(c, s, c')` (`S.termsOver c s c'`): `h_c⁻¹ γ h_c'` lies in `K`
and has reduction `s`. Then the translates `h_c⁻¹ u h_c` and `h_c⁻¹ σ h_c'` (`translateByClassReps`)
are integral off `T`. -/
lemma isIntegralOff_of_mem_termsOver {c c' : S.Classes} {s : S.ResidueGL} {u u' σ : S.G E}
    {p : ℕ → Eˣ} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c') :
    S.IsIntegralOff T (S.translateByClassReps c c u) ∧
      S.IsIntegralOff T (S.translateByClassReps c c' σ) := by
  obtain ⟨k, -, hk⟩ : ∃ k : S.latticeStabilizer, S.reduction k = s ∧
      k.val = S.translateByClassReps c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') := hγ
  have h_int : S.IsIntegralOff T k.val := (mem_latticeStabilizer_iff.1 k.prop).1
  rw [hk, translateByClassReps_inv_mul_mul, translateByClassReps_weylElem_mul] at h_int
  obtain ⟨h_left, h_mid, -⟩ := big_cell_factors_mem_intGL S.isUnimodular_latticeMiddle.splitGram
    (hu.translateByClassReps_mem_besselU c) (hu'.translateByClassReps_mem_besselU c')
    (translateByClassReps_mem_floorGroup hσ c c') hp h_int
  exact ⟨h_left, h_mid⟩

/-- Suppose the entries `p a`, `a < ϱ`, and their inverses are integral off `T`, and `h_c⁻¹ σ h_c'`
(`translateByClassReps c c' σ`) is integral off `T`. Then so is `h_c⁻¹ (w_p σ) h_c'`, where
`w_p = weylElem 𝔰.ϱ p`. -/
lemma isIntegralOff_weylElem_mul {c c' : S.Classes} {σ : S.G E} {p : ℕ → Eˣ}
    (hp : ∀ a < 𝔰.ϱ, (p a).val ∈ ratIntegralOff T ∧ (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' σ)) :
    S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)) := by
  rw [translateByClassReps_weylElem_mul]
  refine mul_mem (weylOn_mem_intGL S.isUnimodular_latticeMiddle.splitGram fun a ha ↦ ?_) h_off
  rw [Ring.inverse_unit]
  exact hp a ha

variable (S T) in
/-- The properties of the element `σ` that names the link `Λ` over `(c, s, c')`: it fixes the
hyperbolic planes, the last diagonal entry `t` of its frame products lies in 𝒯 with `t t̄ - N²`
totally positive, and its translate is integral off `T`. The element `k` is a lift of `s`. -/
structure NamesLink (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes)
    (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)) (t : Eˣ) (σ : S.G E)
    (k : S.latticeStabilizer) : Prop where
  /-- `σ` fixes the hyperbolic planes. -/
  mem_floorGroup : σ ∈ floorGroup 𝔰.ϱ
  /-- `t` is the last diagonal entry of the frame products of `σ`. -/
  frameProducts_top_top : S.frameProducts σ 𝔰.top 𝔰.top = t
  /-- `t t̄ - N²` is totally positive. -/
  sq_lt_norm_sq (v : InfinitePlace E) : S.N ^ 2 < ‖Φ v t.1‖ ^ 2
  /-- `k` reduces to `s`. -/
  reduction_eq : S.reduction k = s
  /-- `Λ` is the link of `w_1 σ`, which is that of `w_p σ` for every head `p`. -/
  link_eq : Λ = link (weylElem 𝔰.ϱ 1 * σ)
  /-- The last entry lies in 𝒯. -/
  mem_entrySet : t ∈ S.entrySet
  /-- The translate `h_c⁻¹ σ h_c'` is integral off `T`. -/
  isIntegralOff : S.IsIntegralOff T (S.translateByClassReps c c' σ)

/-- Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`), and
let `θ = h(z, σ z)` be the last diagonal entry of the matrix `S.frameProducts σ` of products of the
frame with its image under `σ`. Let `N = S.N` be the prime with `h(z, z) = -N`. If `θ θ̄ ≠ N²`, then
`N² < |θ|²` at every infinite place `v`, read through its chosen embedding `Φ v`. -/
lemma sq_lt_norm_sq_last_frameProducts {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 ≠ 0)
    (v : InfinitePlace E) :
    S.N ^ 2 < ‖Φ v (S.frameProducts σ 𝔰.top 𝔰.top)‖ ^ 2 := by
  let θ : E := S.frameProducts σ 𝔰.top 𝔰.top
  let ω : 𝔰.κ → E := fun j ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z
  -- The difference equals `N ω̄ · ω`, so it is nonnegative, hence positive, at each infinite place.
  have h_norm : S.N * star ω ⬝ᵥ ω = θ * star θ - S.N ^ 2 :=
    mul_star_dotProduct_eq_last_frameProducts hσ
  have h_nonneg : 0 ≤ Φ v (θ * star θ - S.N ^ 2) := by
    rw [← h_norm]
    simp [dotProduct, conj_mul']
    -- The goal is `0 ≤ N ∑ j, ‖ω j‖²` at the place `v`.
    positivity
  have h_pos : 0 < Φ v (θ * star θ - S.N ^ 2) := ((map_ne_zero (Φ v)).2 hθ).lt_of_le' h_nonneg
  simpa [θ, mul_conj', sq] using (Complex.lt_def.1 h_pos).1

/-- For `σ` fixing the `ϱ` hyperbolic pairs, the map `(p, u, u') ↦ u (w_p σ) u'⁻¹` is injective,
where `u`, `u'` are rational points of 𝖴 = `besselU` and `p` is a `ϱ`-tuple with entries in 𝒯 =
`S.entrySet`, completed by the last entry `t` (`padTuple`). -/
lemma injective_bigCellTerm {σ : S.G E} (hσ : σ ∈ floorGroup 𝔰.ϱ) (t : Eˣ) :
    Injective fun i : (Fin 𝔰.ϱ → S.entrySet) × (S.ratMiddle E).besselU × (S.ratMiddle E).besselU ↦
      i.2.1.val * (weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (i.1 a).val) t) * σ) * i.2.2.val⁻¹ :=
  fun _ _ h ↦ by simpa [Prod.ext_iff, funext_iff, padTuple] using big_cell_unique hσ h

/-- The Weyl element depends only on the entries of its tuple below `ϱ`, so these may be completed
by any last entry `t`. -/
lemma weylElem_padTuple (p : ℕ → Eˣ) (t : Eˣ) :
    (weylElem 𝔰.ϱ p : S.G E) = weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ p a) t) :=
  weylElem_congr fun a ha ↦ by simp [padTuple, ha]

end

/-- Let `S` satisfy the standing hypotheses `New.Filling.IsAdmissible`. Let `σ` fix the vectors
`e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`), let `t` be the last diagonal
entry of `S.frameProducts σ`, and let `u`, `u'` lie in the unipotent group `besselU`. Let
`γ = u⁻¹ (w_p σ) u'` be a term over `(c, s, c')`, and suppose that its amplitude for the cut Bessel
function W♭, the integral of `W♭(y) ⊗ W♭(γ⁻¹ y)^*` against the cutoffs of `c`, `c'` over the points
`y` at infinity, is nonzero. Then `t` and the entries `p a`, `a < ϱ`, lie in 𝒯 = `S.entrySet`, the
finite set of quotients of two elements of `S.boundedNonzeroIntegers`. -/
lemma head_and_last_mem_entrySet [WeilData E] [S.IsAdmissible] {c c' : S.Classes} {s : S.ResidueGL}
    {u u' σ : S.G E} {p : ℕ → Eˣ} {t : Eˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (ht : S.frameProducts σ 𝔰.top 𝔰.top = t) (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (hγ : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c')
    (h_amp : S.amplitude .cut c c' (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u') ≠ 0) :
    (∀ a : Fin 𝔰.ϱ, p a ∈ S.entrySet) ∧ t ∈ S.entrySet := by
  rw [weylElem_padTuple p t] at hγ h_amp
  have h_mem {a : ℕ} (ha : a ≤ 𝔰.ϱ) : padTuple (fun a : Fin 𝔰.ϱ ↦ p a) t a ∈ S.entrySet :=
    entry_mem_entrySet hu hu' hσ (by simp [padTuple, ht]) hγ h_amp ha
  exact ⟨fun a ↦ by simpa [padTuple] using h_mem a.2.le, by simpa [padTuple] using h_mem le_rfl⟩

/-- Let `σ` fix the vectors `e_a`, `e*_a` of the `ϱ = 𝔰.ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`). Let
`θ = h(z, σ z)` be the last diagonal entry of the matrix `S.frameProducts σ` of products of the
frame with its image, and suppose `θ θ̄ ≠ N²` for `N = S.N = -h(z, z)`. Let `u`, `u'` lie in the
group 𝖴 = `besselU` of block upper unitriangular isometries, and take the Weyl element
`w_p = weylElem 𝔰.ϱ p`, with `e_a ↦ p_a e*_a` and `e*_a ↦ e_a / p̄_a` for `a < ϱ`. Then
`γ = u (w_p σ) u'⁻¹` lies in `S.termsOfLink Λ` for the link `Λ` (`New.link`) of `w_1 σ`: the link of
`γ` is `Λ`, and `termDisc γ = D D̄ - N² D' D̄'` is nonzero, with `D`, `D'` the last two leading
minors of `S.frameProducts γ`. -/
lemma mem_termsOfLink_bigCell {σ : S.G E} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)}
    (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hθ : S.frameProducts σ 𝔰.top 𝔰.top * star (S.frameProducts σ 𝔰.top 𝔰.top) - S.N ^ 2 ≠ 0)
    (hΛ : Λ = link (weylElem 𝔰.ϱ 1 * σ)) (p : ℕ → Eˣ) {u u' : S.G E}
    (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    u * (weylElem 𝔰.ϱ p * σ) * u'⁻¹ ∈ S.termsOfLink Λ := by
  -- Both conditions hold for `w_p σ` and are invariant under 𝖴 on either side.
  rw [← inv_inv u]
  constructor
  · rw [termDisc, frameDisc_frameGram_inv_mul_mul_of_mem_besselU (inv_mem hu) (inv_mem hu'),
      frameDisc_weylElem_mul hσ]
    exact mul_ne_zero (by simp [Finset.prod_eq_zero_iff]) hθ
  · rw [link_inv_mul_mul_of_mem_besselU (inv_mem hu) (inv_mem hu'), hΛ,
      link_weylElem_mul_eq_iff hσ hσ]

/-- A sum of amplitudes is a finite sum of orbit sums over 𝖴 × 𝖴, with 𝖴 = `besselU`. Let `S`
satisfy the standing hypotheses `New.Filling.IsAdmissible`, and let the elements of the finite set
𝒯 = `S.entrySet` be units off the set of places `T`. The terms over `(c, s, c')` are the rational
`γ` with `h_c⁻¹ γ h_c'` in the group `K = S.latticeStabilizer` of integral points and of reduction
`s`; let the leading minors `D_0, …, D_ϱ` of their matrices `S.frameProducts γ` be nonzero. Let `A`
be the sum `amplitudeSum` of the amplitudes, for the cut Bessel function, of the terms with
`termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|² ≠ 0` and link `Λ`, and suppose `A ≠ 0`. Then there are `t ∈ 𝒯`,
`σ` and `k ∈ K` with the properties `NamesLink`: `σ` fixes the `ϱ` hyperbolic pairs, `t` is the
last diagonal entry of `S.frameProducts σ`, `t t̄ - N²` is totally positive, `Λ` is the link of
`w_1 σ`, `h_c⁻¹ σ h_c'` is integral off `T`, and `k` reduces to `s`. Moreover `A` is the sum, over
the `ϱ`-tuples `p` in 𝒯 followed by `t` (`padTuple`), of the sums `cosetAmplitude` of the amplitudes
of the terms `u w_p σ u'⁻¹` with `u`, `u'` in 𝖴. -/
lemma exists_amplitudeSum_eq_sum_cosetAmplitude [WeilData E] [S.IsAdmissible] {c c' : S.Classes}
    {s : S.ResidueGL} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)}
    (h_entry_units : ∀ t ∈ S.entrySet, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T)
    (h_sum_ne : S.amplitudeSum .cut (S.termsOfLink Λ) c s c' ≠ 0)
    (h_minors : ∀ γ ∈ S.termsOver c s c', ∀ l : Fin 𝔰.n,
      leadingMinor (S.frameProducts γ) l.castSucc ≠ 0) :
    ∃ (t : Eˣ) (σ : S.G E) (k : S.latticeStabilizer), S.NamesLink T c s c' Λ t σ k ∧
      S.amplitudeSum .cut (S.termsOfLink Λ) c s c' = ∑ p : Fin 𝔰.ϱ → S.entrySet,
        S.cosetAmplitude .cut c s c'
          (weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t) * σ) := by
  classical
  -- Take a contributing term γ₀ and write γ₀ = u₀⁻¹ w_{p₀} σ u₀' in the big cell. The contributing
  -- terms γ over (c, s, c') with link Λ and `termDisc γ ≠ 0` are among the u w_p σ u'⁻¹ with p in
  -- 𝒯, each occurring once; sum over (u, u') for fixed p.
  obtain ⟨⟨γ₀, ⟨h_disc₀, hΛ⟩, hγ₀⟩, h_amp₀⟩ :
      ∃ γ : ↥(S.termsOfLink Λ ∩ S.termsOver c s c'), S.amplitude .cut c c' γ.1 ≠ 0 := by
    by_contra! h_zero
    exact h_sum_ne (by simp [amplitudeSum, h_zero])
  obtain ⟨u₀, hu₀, u₀', hu₀', p₀, σ, hσ, rfl⟩ := exists_big_cell_decomp (h_minors _ hγ₀)
  have h_link : Λ = link (weylElem 𝔰.ϱ 1 * σ) := by
    rw [← hΛ, link_inv_mul_mul_of_mem_besselU hu₀ hu₀', link_weylElem_mul_eq_iff hσ hσ]
  -- With θ the last diagonal entry of `S.frameProducts σ`, the number θ θ̄ - N² is a factor of
  -- `termDisc γ₀`, which is nonzero.
  let θ : E := S.frameProducts σ 𝔰.top 𝔰.top
  have hθ_norm : θ * star θ - S.N ^ 2 ≠ 0 := by
    rw [termDisc, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu₀ hu₀',
      frameDisc_weylElem_mul hσ] at h_disc₀
    exact right_ne_zero_of_mul h_disc₀
  have hθ_gt (v : InfinitePlace E) : S.N ^ 2 < ‖Φ v θ‖ ^ 2 :=
    sq_lt_norm_sq_last_frameProducts hσ hθ_norm v
  have hθ_ne : θ ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, (sq_nonneg _).not_gt] using hθ_gt Classical.ofNonempty
  let t : Eˣ := Units.mk0 θ hθ_ne
  let δ (i : (Fin 𝔰.ϱ → S.entrySet) × (S.ratMiddle E).besselU × (S.ratMiddle E).besselU) : S.G E :=
    i.2.1.val * (weylElem 𝔰.ϱ (padTuple (fun a ↦ (i.1 a).val) t) * σ) * i.2.2.val⁻¹
  let a : S.G E → EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    (S.termsOfLink Λ ∩ S.termsOver c s c').indicator (S.amplitude .cut c c')
  -- Every contributing term is a value of δ: it lies in the big cell, and the link fixes σ.
  have hδ_onto (γ : S.G E) (hγ : γ ∈ S.termsOfLink Λ ∩ S.termsOver c s c')
      (h_amp : S.amplitude .cut c c' γ ≠ 0) : γ ∈ range δ := by
    obtain ⟨⟨-, hγ_link⟩, hγ_over⟩ := hγ
    obtain ⟨u, hu, u', hu', p, τ, hτ, rfl⟩ := exists_big_cell_decomp (h_minors γ hγ_over)
    obtain rfl : τ = σ := (link_weylElem_mul_eq_iff hτ hσ).1
      ((link_inv_mul_mul_of_mem_besselU hu hu').symm.trans (hγ_link.trans h_link))
    obtain ⟨hp, -⟩ := head_and_last_mem_entrySet (t := t) hσ rfl hu hu' hγ_over h_amp
    refine ⟨(fun a ↦ ⟨p a, hp a⟩, ⟨u, hu⟩⁻¹, ⟨u', hu'⟩⁻¹), ?_⟩
    simp [δ, ← weylElem_padTuple]
  have h_sum : HasSum (a ∘ δ) (S.amplitudeSum .cut (S.termsOfLink Λ) c s c') := by
    have h_zero (γ : S.G E) (hγ : γ ∉ range δ) : a γ = 0 :=
      indicator_apply_eq_zero.2 fun h ↦ not_not.1 (mt (hδ_onto γ h) hγ)
    rw [Injective.hasSum_iff (g := δ) (injective_bigCellTerm hσ t) h_zero]
    exact hasSum_subtype_iff_indicator.1 (summable_amplitude _ c s c').hasSum
  obtain ⟨h_head₀, ht⟩ := head_and_last_mem_entrySet (t := t) hσ rfl hu₀ hu₀' hγ₀ h_amp₀
  have h_off : S.IsIntegralOff T (S.translateByClassReps c c' σ) :=
    (isIntegralOff_of_mem_termsOver hu₀ hu₀' hσ (fun a ↦ (h_entry_units _ (h_head₀ a)).2) hγ₀).2
  obtain ⟨k, hk, -⟩ := hγ₀
  refine ⟨t, σ, k,
    { mem_floorGroup := hσ, frameProducts_top_top := rfl,
      sq_lt_norm_sq := hθ_gt, reduction_eq := hk,
      link_eq := h_link, mem_entrySet := ht, isIntegralOff := h_off }, ?_⟩
  have h_fiber (p : Fin 𝔰.ϱ → S.entrySet) : ∑' q, (a ∘ δ) (p, q) =
      S.cosetAmplitude .cut c s c' (weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) t) * σ) := by
    refine tsum_congr fun ⟨u, u'⟩ ↦ ?_
    have h_mem : δ (p, u, u') ∈ S.termsOfLink Λ :=
      mem_termsOfLink_bigCell hσ hθ_norm h_link _ u.prop u'.prop
    simp only [a, δ, Function.comp_apply, indicator, mem_inter_iff, h_mem, true_and]
  simp_rw [← h_fiber]
  exact (h_sum.prod_fiberwise fun p ↦ (h_sum.summable.prod_factor p).hasSum).unique
    (hasSum_fintype _)

/-! ### Global against local: levels, moduli and characters -/

/-- For a finite adele `t` and a tuple `x` of finite adeles, the vector `vectorOfLastEntry` of their
projections to `T`, formed with the projection of `S.piN`, is the projection of their vector
`vectorOfLastEntry`. -/
theorem vectorOfLastEntry_evalPlaces (t : 𝔸f E) (x : 𝔰.κ → 𝔸f E) :
    vectorOfLastEntry (S.piN.map (evalPlaces T)) (evalPlaces T t) (evalPlaces T ∘ x) =
      evalPlaces T ∘ vectorOfLastEntry S.piN t x := by
  -- Coordinate by coordinate: `evalPlaces T` is a ring homomorphism that commutes with `star`.
  apply funext
  simp [Sum.forall, vectorOfLastEntry, besselLatticeBasis, middleInclusionMatrix, mulVec,
    dotProduct,
    Matrix.diagonal, apply_ite (evalPlaces T), ← star_evalPlaces, -Units.val_inv_eq_inv_val]

/-- The projection to `T` of h_c⁻¹ w_p σ h_c' is w_p times the projection of h_c⁻¹ σ h_c'. -/
lemma toPlaces_translateByClassReps_weylElem_mul {σ : (S.ratMiddle E).G} {p : ℕ → Eˣ}
    (c c' : S.Classes) :
    S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)) =
      weylElem 𝔰.ϱ (Units.map (ratToPlaces T) ∘ p) *
        S.toPlaces T (S.translateByClassReps c c' σ) := by
  -- Move the adelic Weyl element to the left and project it entry by entry.
  set q : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ p
  rw [translateByClassReps_weylElem_mul, map_mul]
  congr 1
  -- The name `q` keeps `simp` from unfolding the units on the right.
  ext : 3
  simp [toPlaces, U.map, weylElem, weylOn, apply_ite (evalPlaces T), -star_algebraMap_finAdele,
    -Units.val_inv_eq_inv_val]
  rfl

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

/-- Let `P` be a structure of a finite place on the product of the completions at `T`, with modulus
`P.modulus`. Let `x` and `x⁻¹` lie in the ring `ratIntegralOff T` of `T`-integers of `E`. Then the
square root of `P.modulus` at the component `evalPlaces T x` of `x` at `T` is the inverse of the
product of the absolute values `‖Φ v x‖` over the infinite places `v`, with `Φ v` the chosen
embedding. -/
theorem _root_.New.Floors.IntegralPlace.modulus_evalPlaces_rpow_half {x : Eˣ}
    (hx : x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T) :
    P.modulus (evalPlaces T x.val) ^ (2⁻¹ : ℝ) = (∏ v : InfinitePlace E, ‖Φ v x.val‖ₑ)⁻¹ := by
  obtain ⟨hx_int, hx_inv⟩ := hx
  let u : (LocProd T)ˣ := x.map (ratToPlaces T).1
  -- The product formula: the inequality `sqrt_genIndex_le_prod_norm` for `x` and for `x⁻¹` gives
  -- equality.
  have h_prod : √(genIndex u.1) = ∏ v : InfinitePlace E, ‖Φ v x.1‖ := by
    refine (sqrt_genIndex_le_prod_norm T x.ne_zero hx_int).antisymm ?_
    simpa [u, genIndex_eq_inv_prod_norm] using
      inv_anti₀ (Real.sqrt_pos.2 (genIndex_pos u⁻¹))
        (sqrt_genIndex_le_prod_norm T x⁻¹.ne_zero hx_inv)
  have h_modulus : P.modulus (evalPlaces T x.val) = (ENNReal.ofReal √(genIndex u.1) ^ 2)⁻¹ :=
    inv_eq_iff_eq_inv.1 (P.inv_modulus_eq_sqrt_genIndex_sq u)
  rw [h_modulus, h_prod]
  simp [inv_rpow, ← rpow_natCast_mul, ofReal_prod_of_nonneg]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). A finite adelic point `x` lies in the principal level `K(M)` exactly when it is integral
off `T` and its projection to `T` lies in the group `K(M) = F.congruenceSubgroup`. -/
theorem IsFillingData.mem_principalLevel_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈ F.congruenceSubgroup := by
  rw [principalLevel_eq_unitaryLevel, mem_unitaryLevel_iff hM_inv.out, ← hF.levelUnit_eq]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Two elements `k`, `l` of the group `K` of integral points have the same reduction modulo
`M` exactly when their projections to `T` are in the same left coset of
`K(M) = F.congruenceSubgroup`. -/
theorem IsFillingData.reduction_eq_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (k l : S.latticeStabilizer) :
    S.reduction k = S.reduction l ↔ (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congruenceSubgroup := by
  obtain ⟨l, rfl⟩ : ∃ a : S.latticeStabilizer, k * a = l := mul_left_surjective k l
  simpa [principalLevel, mem_latticeStabilizer_iff.mp l.prop] using hF.mem_principalLevel_iff
    (x := l)

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). For a finite adelic point `x` integral off `T`, the character `P.ψ` at the sum of the
simple root coordinates of its projection, divided by `F.levelUnit`, is the unipotent character of
`S` at `x`. -/
theorem IsFillingData.psi_simpleRootSum_eq_unipotentChar [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (h_off : S.IsIntegralOff T x) :
    P.ψ (F.levelUnit⁻¹.val * simpleRootSum (S.toPlaces T x)) = S.unipotentChar x := by
  have h_int : S.ideleM⁻¹.val * simpleRootSum x ∈ integralOff T :=
    mul_mem hM_inv.out (sum_mem fun _ _ ↦ h_off.isIntMatrix _ _)
  calc
    _ = S.charOnPlaces T (evalPlaces T (S.ideleM⁻¹.val * simpleRootSum x)) := by
      simp [hF.levelUnit_eq, hF.psi_eq, simpleRootSum, toPlaces, U.map]
    _ = _ := S.charOnPlaces_evalPlaces T h_int

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Then `P.modulus F.levelUnit` is `(M ^ f)⁻¹ ^ 2`, with `M` read as the natural number
`S.M` and `f` the number of infinite places of `E`. -/
theorem IsFillingData.modulus_levelUnit [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    P.modulus F.levelUnit = (S.M ^ numInfPlaces E : ℝ≥0∞)⁻¹ ^ 2 := by
  -- The product formula for `S.ideleM`, which is a unit off `T`, squared.
  have h_rat : P.modulus F.levelUnit ^ (2⁻¹ : ℝ) = (S.M ^ numInfPlaces E : ℝ≥0∞)⁻¹ := by
    simpa [hF.levelUnit_eq, ideleM_val, ← ofReal_norm] using
      P.modulus_evalPlaces_rpow_half ⟨((mem_Ô_iff T).1 S.ideleM_mem).2, hM_inv.out⟩
  rw [← h_rat, ← rpow_natCast, Nat.cast_ofNat, rpow_inv_rpow two_ne_zero]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let 𝖴 = `besselU` be the group of block upper unitriangular isometries. The order
`S.unipotentOrder` of the reduction modulo `M` of the integral points of 𝖴, times the measure
`F.unipotentMass` of 𝖴 ∩ K(M) at `T`, is one. Here `K(M) = F.congruenceSubgroup` consists of the
integral points congruent to `1` modulo `M`. -/
theorem IsFillingData.unipotentOrder_mul_unipotentMass_eq_one [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    S.unipotentOrder * F.unipotentMass = 1 := by
  -- By `modulus_levelUnit` the floor `l` has volume `(M ^ f)⁻¹ ^ (2 d + 1)`, with
  -- `f = numInfPlaces E` and `d = k + 1 + 2 (ϱ - (l + 1))`; sum the exponents.
  have h_sum (n : ℕ) :
      ∑ l ∈ .range n, (2 * (𝔰.k + 1 + 2 * (n - (l + 1))) + 1) = n * (2 * 𝔰.k + 2 * n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => grind [Finset.sum_range_succ']
  simp [-Nat.cast_mul, PlaceData.unipotentMass, PlaceData.floorModulus, hF.modulus_levelUnit,
    ← rpow_natCast_mul, ← pow_mul _ 2, ← pow_succ, Finset.prod_pow_eq_pow_sum]
  rw [pow_mul, h_sum, ← mul_pow]
  simp [ENNReal.mul_inv_cancel, Nat.Prime.ne_zero, -Nat.cast_mul]

/-! ### Counting images modulo `M` by measures -/

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let `B` be a subgroup of the finite adelic unitary group and `μ` an s-finite measure on
the unitary group over the product `LocProd T` of the completions at `T`. Suppose that almost every
point for `μ` is the projection (`toPlaces`) of an element of `B` integral off `T`, and that `μ` is
invariant under right translation by the projections of the elements of `B`. Then the order of the
image `S.reducedImage B` modulo `M` of the integral points of `B`, times the measure of the
principal congruence subgroup `K(M) = F.congruenceSubgroup`, is the measure of the group
`unitaryLevel P.integers 1 _` of integral points at `T`. -/
theorem IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] {B : Subgroup S.GFin}
    {μ : Measure (U (S.latticeMiddle (LocProd T)).splitGram)} [SFinite μ]
    (h_supp : ∀ᵐ z : U (S.latticeMiddle (LocProd T)).splitGram ∂μ,
      ∃ x ∈ B, S.toPlaces T x = z ∧ S.IsIntegralOff T x)
    (h_inv : ∀ x ∈ B, μ ∗ₘ Measure.dirac (S.toPlaces T x) = μ) :
    Nat.card (S.reducedImage B) * μ F.congruenceSubgroup =
      μ (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) := by
  classical
  -- Choose lifts `k s ∈ B ∩ K` of the `s ∈ S.reducedImage B`. Almost everywhere, the integral
  -- points are the disjoint union of the cosets `C s = K(M) (k s)⁻¹`, all of measure `μ K(M)`.
  have h_lift (s : S.reducedImage B) :
      ∃ k : S.latticeStabilizer, k.val ∈ B ∧ S.reduction k = s := s.2
  choose k hkB hk_red using h_lift
  let C (s : S.reducedImage B) : Set (U (S.latticeMiddle (LocProd T)).splitGram) :=
    (· * S.toPlaces T (k s)) ⁻¹' F.congruenceSubgroup
  have hC_meas (s : S.reducedImage B) : MeasurableSet (C s) :=
    measurable_mul_const _ P.measurableSet_unitaryLevel
  have hC_vol (s : S.reducedImage B) : μ (C s) = μ F.congruenceSubgroup := by
    nth_rw 2 [← h_inv _ (hkB s)]
    rw [μ.mconv_dirac, μ.map_apply (by fun_prop) P.measurableSet_unitaryLevel]
  have hC_disj : Pairwise (onFun Disjoint C) := by
    refine fun s t hst ↦ disjoint_left.2 fun z hs ht ↦ hst (Subtype.ext ?_)
    rw [← hk_red s, ← hk_red t, hF.reduction_eq_iff]
    simpa using mul_mem (inv_mem hs.out) ht.out
  have h_cover : ⋃ s, C s =ᵐ[μ]
      (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram : Set _) := by
    refine eventuallyEqSet_iff.2 (h_supp.mono ?_)
    rintro _ ⟨x, hx, rfl, hx_off⟩
    refine mem_iUnion.trans ⟨fun ⟨s, hs⟩ ↦ ?_, fun hxK ↦ ?_⟩
    · exact (mul_mem_cancel_right (mem_latticeStabilizer_iff.1 (k s).prop).2).1
        (P.unitaryLevel_le_unitaryLevel_one hs)
    · -- The point `x` lies in `S.latticeStabilizer`; take for `s` the reduction of `x⁻¹`.
      lift x to S.latticeStabilizer using mem_latticeStabilizer_iff.2 ⟨hx_off, hxK⟩
      refine ⟨⟨S.reduction x⁻¹, x⁻¹, inv_mem hx, rfl⟩, ?_⟩
      simpa [C] using (hF.reduction_eq_iff x⁻¹ _).1 (by simp [hk_red])
  rw [← measure_congr h_cover, measure_iUnion hC_disj hC_meas]
  simp [hC_vol, Nat.card_eq_fintype_card]

/-! ### Double cosets and the Kloosterman sum -/

omit P in
/-- Let `γ = w_p σ` with `σ` fixing the `ϱ` hyperbolic pairs of the basis. Let 𝖴 = `besselU` be the
unipotent group and `𝖴_c(M) = S.classUnipotent c` the group of its rational points `u` with
`h_c⁻¹ u h_c ≡ 1` modulo `M`. Let `r` and `r'` list rational points of 𝖴 without repetition, with
exactly one in each of the cosets `u 𝖴_c(M)` and `u' 𝖴_c'(M)` for which `u⁻¹ γ u'` is a term. Let
`W = S.besselFn side` be the full or the cut Bessel function on the points at infinity. Then the sum
`cosetAmplitude` of the amplitudes of the terms `u γ u'⁻¹` is the sum, over the pairs of
representatives that give a term `δ`, of the orbital integrals `∫ W(y) ⊗ W(δ⁻¹ y)^* dy`. -/
lemma hasSum_besselOrbitalIntegral_cosetAmplitude [WeilData E]
    [S.IsAdmissible] {side : FullOrCut} {σ : S.G E}
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (p : ℕ → Eˣ) {c c' : S.Classes} {s : S.ResidueGL} {ι ι' : Type}
    {r : ι → S.G E} {r' : ι' → S.G E} (hr : ∀ w : ι, r w ∈ besselU) (hr' : ∀ w : ι', r' w ∈ besselU)
    (r_inj : Injective r) (r'_inj : Injective r')
    (h_rep : ∀ u ∈ besselU, ∀ u' ∈ besselU,
      u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c' →
        (∃! v : S.classUnipotent c, u * v.val⁻¹ ∈ range r) ∧
        ∃! v' : S.classUnipotent c', u' * v'.val⁻¹ ∈ range r') :
    HasSum
      (fun w : ι × ι' ↦ (S.termsOver c s c').indicator
        (fun δ : S.G E ↦ besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf δ))
        ((r w.1)⁻¹ * (weylElem 𝔰.ϱ p * σ) * r' w.2))
      (S.cosetAmplitude side c s c' (weylElem 𝔰.ϱ p * σ)) := by
  -- The group `𝖴_c(M) × 𝖴_c'(M)` acts freely on the terms in `X = 𝖴 γ 𝖴`, and each orbit contains
  -- one `δ w`. So the cutoffs may be replaced by the indicator of the set of the `δ w`.
  set γ : S.G E := weylElem 𝔰.ϱ p * σ
  let f (x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU) : S.G E := x.1.val * γ * x.2.val⁻¹
  have f_inj : Injective f := fun _ _ h ↦ (big_cell_unique hσ h).2
  have f_move (u u' : (S.ratMiddle E).besselU)
      (x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU) :
      f (u * x.1, u' * x.2) = u * f x * u'.val⁻¹ := by simp [f, mul_assoc]
  let X : Set (S.G E) := range f
  have hX : S.IsStable X := fun u hu u' hu' δ ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨_, (f_move ⟨u, hu⟩ ⟨u', hu'⟩ x).trans (by simp [hx, mul_assoc])⟩,
      fun ⟨x, hx⟩ ↦ ⟨_, (f_move ⟨u, hu⟩⁻¹ ⟨u', hu'⟩⁻¹ x).trans (by simp [hx])⟩⟩
  have h_block : S.amplitudeSum side X c s c' = S.cosetAmplitude side c s c' γ := by
    rw [amplitudeSum, tsum_subtype _ (S.amplitude side c c'),
      ← f_inj.tsum_eq (support_indicator_subset.trans inter_subset_left), ← indicator_indicator]
    exact tsum_congr fun x ↦ indicator_of_mem (mem_range_self x) _
  let δ (w : ι × ι') : S.G E := (r w.1)⁻¹ * γ * r' w.2
  have δ_eq (w : ι × ι') : δ w = f (⟨r w.1, hr w.1⟩⁻¹, ⟨r' w.2, hr' w.2⟩⁻¹) := by simp [δ, f]
  have δ_inj : Injective δ := fun w w' h ↦ by
    simpa [δ_eq, f_inj.eq_iff, Prod.ext_iff, r_inj.eq_iff, r'_inj.eq_iff] using h
  have h_one (x : S.G E) (hx : x ∈ X ∩ S.termsOver c s c') :
      ∑' v : S.classUnipotent c × S.classUnipotent c',
        (range δ).indicator (1 : S.G E → ℝ≥0∞) (v.1 * x * v.2⁻¹) = 1 := by
    obtain ⟨⟨⟨u, u'⟩, rfl⟩, h_over⟩ := hx
    have h_iff (v : S.classUnipotent c × S.classUnipotent c') : v.1 * f (u, u') * v.2⁻¹ ∈ range δ ↔
        u.val⁻¹ * v.1.val⁻¹ ∈ range r ∧ u'.val⁻¹ * v.2.val⁻¹ ∈ range r' := by
      have h_move : v.1 * f (u, u') * v.2⁻¹ = f (⟨v.1, v.1.prop.1⟩ * u, ⟨v.2, v.2.prop.1⟩ * u') :=
        (f_move ⟨v.1, v.1.prop.1⟩ ⟨v.2, v.2.prop.1⟩ (u, u')).symm
      rw [h_move]
      simp only [mem_range, δ_eq, f_inj.eq_iff, Prod.exists, Prod.mk.injEq, inv_eq_iff_eq_inv,
        Subtype.ext_iff, exists_and_left, exists_and_right]
      simp
    obtain ⟨⟨v, hv, v_unique⟩, v', hv', v'_unique⟩ :=
      h_rep _ (inv_mem u.2) _ (inv_mem u'.2) (by simpa [f] using h_over)
    rw [tsum_eq_single (v, v'), indicator_of_mem ((h_iff (v, v')).2 ⟨hv, hv'⟩), Pi.one_apply]
    refine fun z hz ↦ indicator_of_notMem (fun h_mem ↦ hz ?_) _
    exact Prod.ext (v_unique _ ((h_iff z).1 h_mem).1) (v'_unique _ ((h_iff z).1 h_mem).2)
  obtain ⟨h_sum, h_int, -⟩ := hasSum_amplitudeSum_of_cutoff (side := side) hX c s c'
    (fun x _ ↦ (range δ).indicator 1 x) (fun x hx _ ↦ h_one x hx) fun _ ↦ measurable_const
  -- Only the `δ w` contribute, each with one integral over the infinite points.
  let g (x : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    ∫ y, ((range δ).indicator (1 : S.G E → ℝ≥0∞) x).toReal • S.besselKernel side x y
  have h_zero (x : S.G E) (hx : x ∉ range δ) : (X ∩ S.termsOver c s c').indicator g x = 0 :=
    indicator_apply_eq_zero.2 fun _ ↦ by simp [g, indicator_of_notMem hx]
  rw [← h_block]
  refine ((δ_inj.hasSum_iff h_zero).2 (hasSum_subtype_iff_indicator.1 h_sum)).congr_fun fun w ↦ ?_
  by_cases hw : δ w ∈ S.termsOver c s c'
  · have h_mem : δ w ∈ X ∩ S.termsOver c s c' := ⟨⟨_, (δ_eq w).symm⟩, hw⟩
    rw [indicator_of_mem hw, Function.comp_apply, indicator_of_mem h_mem]
    ext i
    rw [eval_integral_piLp (h_int ⟨δ w, h_mem⟩).eval_piLp i]
    simp [besselOrbitalIntegral, besselKernel]
  · have h_not : δ w ∉ X ∩ S.termsOver c s c' := fun h ↦ hw h.2
    rw [indicator_of_notMem hw, Function.comp_apply, indicator_of_notMem h_not]

/-- Let `F` be a filling datum at `T` (`hF`), that is, a large lattice datum on the completions at
`T` whose modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off
`T` (`hM_inv`). Let `k` be a point of `S.latticeStabilizer`, with reduction `S.reduction k` modulo
`M`. Let `γ` be a rational element whose translate `S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'` is
integral off `T` (`h_off`). Then `γ` lies in `S.termsOver c (S.reduction k) c'` exactly when the
projection of its translate to `T` lies in `S.toPlaces T k · K(M)`, with
`K(M) = F.congruenceSubgroup`. Lying in `S.termsOver` means the translate is integral with reduction
`S.reduction k`. -/
lemma IsFillingData.mem_termsOver_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    {c c' : S.Classes} {γ : S.G E} (k : S.latticeStabilizer)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ)) :
    γ ∈ S.termsOver c (S.reduction k) c' ↔
      (S.toPlaces T k)⁻¹ * S.toPlaces T (S.translateByClassReps c c' γ) ∈ F.congruenceSubgroup := by
  constructor
  · rintro ⟨l, h_red, hl⟩
    rw [← hl, ← hF.reduction_eq_iff, h_red]
  · intro h
    have h_int : S.translateByClassReps c c' γ ∈ S.latticeStabilizer :=
      mem_latticeStabilizer_iff.2 ⟨h_off, (mul_mem_cancel_left
        (inv_mem (mem_latticeStabilizer_iff.1 k.2).2)).1 (P.unitaryLevel_le_unitaryLevel_one h)⟩
    exact ⟨⟨_, h_int⟩, ((hF.reduction_eq_iff k ⟨_, h_int⟩).2 h).symm, rfl⟩

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let `S` satisfy the standing hypotheses `New.Filling.IsAdmissible`, let 𝖴 = `besselU` be
the group of block upper unitriangular isometries, and put `K(M) = F.congruenceSubgroup` and
`𝖴_c(M) = S.classUnipotent c`. The translate `S.translateByClassReps c c u = h_c⁻¹ u h_c`, read at
`T`, matches the cosets `u 𝖴_c(M)` of the points `u` of 𝖴 over `E` whose translate is integral off
`T` with the cosets of `𝖴 ∩ K(M)` in 𝖴 at `T`. This is stated by a list `r` of rational
representatives, one for each coset at `T`. -/
lemma IsFillingData.exists_injective_mem_besselU_and_isIntegralOff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] (c : S.Classes) :
    ∃ r : F.UnipotentCosets → S.G E,
      Injective r ∧
      (∀ w : F.UnipotentCosets, r w ∈ besselU) ∧
      (∀ w : F.UnipotentCosets, S.IsIntegralOff T (S.translateByClassReps c c (r w))) ∧
      (∀ w : F.UnipotentCosets,
        w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps c c (r w)) ∈ F.congruenceSubgroup) ∧
      ∀ u ∈ besselU, S.IsIntegralOff T (S.translateByClassReps c c u) →
        ∃! v : S.classUnipotent c, u * v.val⁻¹ ∈ range r := by
  let pos (u : S.G E) : S.GFin := S.translateByClassReps c c u
  -- Lift a point at `T` by `1` off `T`, and approximate the lift by a rational point.
  have h_dense (w : F.UnipotentCosets) : ∃ u ∈ besselU,
      S.IsIntegralOff T (pos u) ∧ w.out.val⁻¹ * S.toPlaces T (pos u) ∈ F.congruenceSubgroup := by
    obtain ⟨x, hx, hx_off, hx_unip, -⟩ := S.exists_isIntegralOff_toPlaces_eq w.out.val
    obtain ⟨u, hu, hux, -⟩ := exists_rat_approx_unipotentChar_eq c (hx_unip w.out.2)
    obtain ⟨h_off, h_level⟩ := hF.mem_principalLevel_iff.1 hux
    exact ⟨u, hu, (mul_mem_cancel_left (inv_mem hx_off)).1 h_off, by simpa [hx] using h_level⟩
  choose r hr r_off r_level using h_dense
  refine ⟨r, fun w w' h ↦ PlaceData.unipotentCosets_eq_of_inv_mul_mem ?_, hr, r_off, r_level,
    fun u hu h_off ↦ ?_⟩
  · simpa [h] using mul_mem (r_level w) (inv_mem (r_level w'))
  -- The point `u` lies in `r w 𝖴_c(M)` exactly when `w` is the coset of its translate at `T`.
  let u₀ : (S.latticeMiddle (LocProd T)).besselU :=
    ⟨S.toPlaces T (pos u), (hu.translateByClassReps_mem_besselU c).map_mem_agreeWithOneOn _⟩
  let w₀ : F.UnipotentCosets := u₀
  have hw₀ : (S.toPlaces T (pos u))⁻¹ * w₀.out.val ∈ F.congruenceSubgroup :=
    PlaceData.inv_mul_out_mem (F := F) u₀
  have h_coset (w : F.UnipotentCosets) : (r w)⁻¹ * u ∈ S.classUnipotent c ↔ w = w₀ := by
    have h_unip : (r w)⁻¹ * u ∈ S.classUnipotent c ↔ (pos (r w))⁻¹ * pos u ∈ S.principalLevel := by
      simp [pos, classUnipotent, translateByClassReps, mul_assoc, mul_mem (inv_mem (hr w)) hu]
    have h_int : S.IsIntegralOff T ((pos (r w))⁻¹ * pos u) := mul_mem (inv_mem (r_off w)) h_off
    rw [h_unip, hF.mem_principalLevel_iff, and_iff_right h_int, map_mul, map_inv]
    refine ⟨fun h ↦ PlaceData.unipotentCosets_eq_of_inv_mul_mem ?_, ?_⟩
    · simpa [mul_assoc] using mul_mem (mul_mem (r_level w) h) hw₀
    · rintro rfl
      simpa [mul_assoc] using inv_mem (mul_mem hw₀ (r_level w₀))
  refine ⟨⟨(r w₀)⁻¹ * u, (h_coset w₀).2 rfl⟩, ⟨w₀, by simp⟩, ?_⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  obtain rfl : v = (r w)⁻¹ * u := by simp [hw]
  simp only [(h_coset w).1 hv]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). For a rational point `u` of 𝖴 = `besselU` whose translate `h_c⁻¹ u h_c` is integral off
`T`, the finite Bessel function `P.extendedBesselChar F.levelUnit` at the projection of the
translate is the character `S.unipotentChar` at the finite part of `u`. -/
lemma IsFillingData.extendedBesselChar_toPlaces_translateByClassReps [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    {c : S.Classes} {u : S.G E} (hu : u ∈ besselU)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c u)) :
    P.extendedBesselChar F.levelUnit (S.toPlaces T (S.translateByClassReps c c u)) = S.unipotentChar
      (S.ratToFin u) := by
  have hu' : S.translateByClassReps c c u ∈ besselU := hu.translateByClassReps_mem_besselU c
  -- The character is trivial on the integral points off `T`, and conjugation by `h_c` keeps it.
  rw [P.extendedBesselChar_eq (u := S.toPlaces T (S.translateByClassReps c c u))
    (hu'.map_mem_agreeWithOneOn _)
      (by simp),
    hF.psi_simpleRootSum_eq_unipotentChar h_off,
    unipotentChar_eq_of_mem_principalLevel hu' (ratToFin_mem_besselU_iff.mpr hu) c.out
      (by simp [translateByClassReps, mul_assoc])]

omit P in
/-- Phases at the infinite places. Let `W = S.besselFn side` be the full or the cut Bessel function
at infinity (`side : FullOrCut`), and `J(γ) = ∫ W(y) ⊗ W(γ⁻¹ y)^* dy` the orbital integral
`besselOrbitalIntegral`. Let `u`, `u'` be rational points of the group 𝖴 = `besselU` of block upper
unitriangular isometries, and let `γ` be rational. Then `J(S.ratToInf (u⁻¹ γ u')) = ψ(u) conj ψ(u')
J(S.ratToInf γ)`, where `ψ(u) = S.unipotentChar (S.ratToFin u)` is the character of 𝖴 at the image
of `u` at the finite places. -/
lemma besselOrbitalIntegral_ratToInf_besselU_mul {side : FullOrCut} {u u' : S.G E}
    (hu : u ∈ besselU) (hu' : u' ∈ besselU) (γ : S.G E) :
    besselOrbitalIntegral volume (fun y : InfinitePlace E → 𝔰.G₁ ↦
      WithLp.toLp 2 (S.besselFn side y))
        (S.ratToInf (u⁻¹ * γ * u')) =
      (S.unipotentChar (S.ratToFin u) * star (S.unipotentChar (S.ratToFin u'))) •
        besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ) := by
  let χ : ℂ := S.unipotentChar (S.ratToFin u) * star (S.unipotentChar (S.ratToFin u'))
  have h_norm (x : S.GFin) : ‖S.unipotentChar x‖ = 1 := norm_selfDualChar
  have h_ne (x : S.GFin) : S.unipotentChar x ≠ 0 := norm_ne_zero_iff.1 (by simp [h_norm])
  have h_kernel (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel side (u⁻¹ * γ * u') y = χ • S.besselKernel side γ (S.ratToInf u * y) := by
    have h_move := besselKernel_besselU_mul (side := side) hu hu' (u⁻¹ * γ * u') y
    rw [show u * (u⁻¹ * γ * u') * u'⁻¹ = γ by group] at h_move
    simp only [χ]
    rw [h_move, smul_smul, Complex.star_def, ← Complex.inv_eq_conj (h_norm _), mul_mul_mul_comm,
      mul_inv_cancel₀ (h_ne _), inv_mul_cancel₀ (h_ne _), one_mul, one_smul]
  ext i
  calc
    _ = ∫ y, S.besselKernel side (u⁻¹ * γ * u') y i := rfl
    _ = χ * ∫ y, S.besselKernel side γ (S.ratToInf u * y) i := by
      simp only [h_kernel, PiLp.smul_apply, smul_eq_mul, integral_const_mul]
    _ = χ * ∫ y, S.besselKernel side γ y i := by
      rw [integral_mul_left_eq_self (S.besselKernel side γ · i)]

variable [WeilData E]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let `γ = w_p σ`, with the inverses of the entries `p a`, `a < ϱ`, integral off `T`, `σ`
fixing the `ϱ` hyperbolic pairs and `h_c⁻¹ γ h_c'` integral off `T`. Let `x` and `s` be the
projections to `T` of `h_c⁻¹ γ h_c'` and of the integral point `k`, and `k̄` the reduction of `k`.
The Kloosterman sum `F.kloostermanSum x s` is the sum of `χ(u) conj χ(u')` over the cosets `u`, `u'`
in `𝖴 / (𝖴 ∩ K(M))` at `T` with `u⁻¹ x u' ∈ s K(M)`, where `χ` is the character of 𝖴 = `besselU`.
Then the orbit sum `New.Filling.cosetAmplitude` of `γ` over `(c, k̄, c')` is this sum times the
orbital integral of `γ` at the infinite places, for the full or the cut Bessel function
`S.besselFn side`. -/
theorem IsFillingData.cosetAmplitude_eq_kloostermanSum_smul [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} (k : S.latticeStabilizer) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) :
    S.cosetAmplitude side c (S.reduction k) c' (weylElem 𝔰.ϱ p * σ) =
      F.kloostermanSum (S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)))
        (S.toPlaces T k) •
        besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y))
          (S.ratToInf (weylElem 𝔰.ϱ p * σ)) := by
  classical
  set γ : S.G E := weylElem 𝔰.ϱ p * σ
  obtain ⟨r, r_inj, hr, r_off, r_level, r_rep⟩ :=
    hF.exists_injective_mem_besselU_and_isIntegralOff c
  obtain ⟨r', r'_inj, hr', r'_off, r'_level, r'_rep⟩ :=
    hF.exists_injective_mem_besselU_and_isIntegralOff c'
  -- In a term `u⁻¹ γ u'` over `(c, k̄, c')`, `u` and `u'` have translates integral off `T`.
  have h_int (u : S.G E) (hu : u ∈ besselU) (u' : S.G E) (hu' : u' ∈ besselU)
      (h_over : u⁻¹ * γ * u' ∈ S.termsOver c (S.reduction k) c') :
      S.IsIntegralOff T (S.translateByClassReps c c u) ∧
        S.IsIntegralOff T (S.translateByClassReps c' c' u') := by
    obtain ⟨h_left, -⟩ := isIntegralOff_of_mem_termsOver hu hu' hσ hp h_over
    obtain ⟨l, -, hl⟩ := h_over
    have h_all : S.IsIntegralOff T l.val := (mem_latticeStabilizer_iff.1 l.2).1
    rw [hl, translateByClassReps_inv_mul_mul] at h_all
    exact ⟨h_left, (mul_mem_cancel_left (mul_mem (inv_mem h_left) h_off)).1 h_all⟩
  -- Unfolding: each double coset gives one orbital integral at the infinite places.
  have h_sum := hasSum_besselOrbitalIntegral_cosetAmplitude (side := side) hσ p hr hr' r_inj r'_inj
    fun u hu u' hu' h_over ↦ (h_int u hu u' hu' h_over).imp (r_rep u hu) (r'_rep u' hu')
  -- Rational and local pairs: `(r w)⁻¹ γ (r' w')` is a term over `(c, k̄, c')` exactly when
  -- `(w, w')` is a pair in the sum at `T`.
  let x : (S.latticeMiddle (LocProd T)).G := S.toPlaces T (S.translateByClassReps c c' γ)
  let s : (S.latticeMiddle (LocProd T)).G := S.toPlaces T k
  have h_pair (w w' : F.UnipotentCosets) :
      (r w)⁻¹ * γ * r' w' ∈ S.termsOver c (S.reduction k) c' ↔
        s⁻¹ * (w.out.val⁻¹ * x * w'.out.val) ∈ F.congruenceSubgroup := by
    have h_term : S.IsIntegralOff T (S.translateByClassReps c c' ((r w)⁻¹ * γ * r' w')) := by
      rw [translateByClassReps_inv_mul_mul]
      exact mul_mem (mul_mem (inv_mem (r_off w)) h_off) (r'_off w')
    have h_conj : s⁻¹ * (w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps c c (r w))) * s⁻¹⁻¹ ∈
        F.congruenceSubgroup :=
      conj_mem_unitaryLevel (inv_mem (mem_latticeStabilizer_iff.1 k.2).2) (r_level w)
    rw [hF.mem_termsOver_iff k h_term, ← mul_mem_cancel_left h_conj,
      ← mul_mem_cancel_right (inv_mem (r'_level w')), translateByClassReps_inv_mul_mul]
    simp [x, s, mul_assoc]
  -- Phases: the factor of a pair is the term of the Kloosterman sum.
  have h_phase {d : S.Classes} {u : S.G E} {w : F.UnipotentCosets} (hu : u ∈ besselU)
      (hu_off : S.IsIntegralOff T (S.translateByClassReps d d u))
      (hw : w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps d d u) ∈ F.congruenceSubgroup) :
      S.unipotentChar (S.ratToFin u) = P.extendedBesselChar F.levelUnit w.out.val := by
    rw [← hF.extendedBesselChar_toPlaces_translateByClassReps hu hu_off,
      P.extendedBesselChar_eq_of_inv_mul_mem hw]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, PlaceData.kloostermanSum, ← tsum_mul_right]
  refine ((EuclideanSpace.proj i).hasSum h_sum).tsum_eq.symm.trans (tsum_congr fun w ↦ ?_)
  by_cases hw : (r w.1)⁻¹ * γ * r' w.2 ∈ S.termsOver c (S.reduction k) c'
  · rw [indicator_of_mem hw, ite_eq_left ((h_pair w.1 w.2).1 hw),
      besselOrbitalIntegral_ratToInf_besselU_mul (hr _) (hr' _),
      h_phase (hr _) (r_off _) (r_level _), h_phase (hr' _) (r'_off _) (r'_level _)]
    rfl
  · rw [indicator_of_notMem hw, ite_eq_right (mt (h_pair w.1 w.2).2 hw), map_zero, zero_mul]

/-- Unfolding, for either of the Bessel functions at infinity. Let `S` be admissible, and let `F` be
a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose modulus
`F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T` (`hM_inv`).
Put `K(M) = F.congruenceSubgroup`. Let `γ = w_p σ`, with `w_p = weylElem 𝔰.ϱ p`. Suppose the
inverses of the entries `p i`, `i < ϱ`, are integral off `T`, `σ` fixes the `ϱ` hyperbolic pairs,
and `h_c⁻¹ γ h_c'` is integral off `T`, for class representatives `h_c`, `h_c'` of `c`, `c'`. Let
`Z` be a group between `K(M)` and the integral points at `T`. Let `k ∈ S.latticeStabilizer`, and let
the cosets `a`, `b` of `Z.Cosets` satisfy `k⁻¹ a b⁻¹ ∈ K(M)`. Let `q` and `l` be the projections to
`T` of `p` and of `h_c⁻¹ σ h_c'`, and let `κ = F.headDensity 𝔰.ϱ q 1` be the density, a product of
powers of the `P.modulus (q i)`, `i < ϱ`. Then `F.scaledOrbitalIntegral Z q l⁻¹` is `κ` times the
orbital integral of the finite Bessel vector of `Z` at `w_q l`. Its entry `(a, b)` times the
integral `New.besselOrbitalIntegral` of `γ` at the infinite places is `κ` times the measure of
`K(M)` times the orbit sum `New.Filling.cosetAmplitude` of `γ` over `(c, k̄, c')`, with `k̄` the
reduction of `k`. -/
theorem IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} {Z : F.IntermediateGroup} {k : S.latticeStabilizer}
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) {a b : Z.Cosets}
    (hab : (S.toPlaces T k)⁻¹ * a.out.val * b.out.val⁻¹ ∈ F.congruenceSubgroup) :
    let q : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ p
    let γ : S.G E := weylElem 𝔰.ϱ p * σ
    F.scaledOrbitalIntegral Z q (S.toPlaces T (S.translateByClassReps c c' σ))⁻¹ (a, b) •
        besselOrbitalIntegral volume (fun y : InfinitePlace E → 𝔰.G₁ ↦
          WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ) =
      (F.headDensity 𝔰.ϱ q 1).toReal • F.groupMeasure.real F.congruenceSubgroup •
        S.cosetAmplitude side c (S.reduction k) c' γ := by
  -- Both the entry at `T` and the orbit sum contain the Kloosterman sum.
  intro q γ
  rw [PlaceData.scaledOrbitalIntegral, inv_inv, ← toPlaces_translateByClassReps_weylElem_mul,
    PiLp.smul_apply, smul_assoc,
    IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply Z _ hab, smul_assoc,
    hF.cosetAmplitude_eq_kloostermanSum_smul k hσ hp h_off]

end New.Filling

end GrhPort2

-- New.Spanning.Unfolding.ReducedGroups
section GrhPort3

/-!
# The finite groups `Ū`, `H̄` and `R̄`

The reductions `Ū`, `H̄`, `R̄` of the groups `besselU`, `besselH`, `besselS` at the chosen places
are products over these places (`mem_reducedImage_iff_forall_place`). The factor of `Ū` at `w`
consists of the block unitriangular matrices over `𝔽_w` (`mem_reducedImage_besselU`), and that of
`H̄` is `GL_k(𝔽_w)` with `k = |𝔰.κ|` (`reducedImageBesselHEquiv`). Counting free entries gives the
order of `Ū` (`card_reducedImage_besselU`). Each element of `R̄` is a product of elements of `Ū` and
`H̄` (`mem_reducedImage_besselS`); these two meet in the identity, and `R̄` normalises `Ū`. For
admissible `S`, the order of `H̄` is the index of the level `S.sourceLevel` in the points of the
unitary group of `X₀` that preserve the lattice (`relIndex_sourceLevel`).

Notions from other files:
* `unitriangular lev R`: the invertible matrices over `R` that agree with `1` at the entries
  `(i, j)` with `lev j ≤ lev i`; `BesselIndex.level` is the level function of the Bessel basis.
* `S : Filling E 𝔰`: the data of the filling theorem, among them the sets `S.chosenPlaces i`.
* `S.latticeStabilizer`: the elements of the finite adelic unitary group `S.GFin` that are
  invertible over the integral adeles `Ô E`; `S.reduction` reduces them modulo the chosen places.
* `S.reducedImage B`: the image of `B ⊓ S.latticeStabilizer` under `S.reduction`.
-/

noncomputable section

open Matrix Finset

namespace New

/-- A ring homomorphism maps the entries of the identity matrix to those of the identity matrix:
the entrywise form of `Matrix.map_one`. -/
lemma map_matrix_one_apply {n R R' : Type*} [DecidableEq n] [CommRing R] [CommRing R']
    (f : R →+* R') (i j : n) : f ((1 : Matrix n n R) i j) = (1 : Matrix n n R') i j :=
  congrFun₂ (Matrix.map_one f f.map_zero f.map_one) i j

section KerEq

variable {G H K : Type*} [Group G] [Group H] [Group K] {f : G →* H} {g : G →* K}

/-- Two surjective homomorphisms with the same kernel have isomorphic targets: both are isomorphic
to the quotient by the kernel. -/
def mulEquivOfKerEq (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h_ker : f.ker = g.ker) : H ≃* K :=
  (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))

/-- For surjective homomorphisms `f` and `g` with the same kernel, the isomorphism
`mulEquivOfKerEq hf hg h_ker` sends `f a` to `g a` for every `a : G`. -/
lemma mulEquivOfKerEq_apply (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h_ker : f.ker = g.ker) (a : G) : mulEquivOfKerEq hf hg h_ker (f a) = g a := by
  have h_symm : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f a) = (a : G ⧸ f.ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [mulEquivOfKerEq, MulEquiv.trans_apply, h_symm]
  rfl

end KerEq

section Unitriangular

variable {n α R : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] [CommRing R] (lev : n → α)

/-- The free entries of a block unitriangular matrix: the pairs `(i, j)` with `lev i < lev j`. -/
abbrev FreeEntry (lev : n → α) : Type _ := {p : n × n // lev p.1 < lev p.2}

/-- A matrix that is block unitriangular for the level function `lev` (equal to `1` at the entries
`(i, j)` with `lev j ≤ lev i`) is the same as a choice of its free entries. -/
def unitriangularEquiv (R : Type*) [CommRing R] : unitriangular lev R ≃ (FreeEntry lev → R) where
  toFun u p := (u : GL n R) p.val.1 p.val.2
  invFun a :=
    let Z : Matrix n n R :=
      of fun i j ↦ if h : lev i < lev j then a ⟨(i, j), h⟩ else (1 : Matrix n n R) i j
    have hZ : ∀ i j : n, lev j ≤ lev i → Z i j = (1 : Matrix n n R) i j :=
      fun _ _ hij ↦ dite_eq_right hij.not_gt
    have h_det : IsUnit Z.det := by simp [det_eq_one_of_unitriangular hZ]
    ⟨GeneralLinearGroup.mk'' Z h_det, hZ⟩
  left_inv u := by
    ext i j
    change (if lev i < lev j then (u : GL n R) i j else (1 : Matrix n n R) i j) = (u : GL n R) i j
    exact ite_eq_left_iff.2 fun hij ↦ (u.2 i j (not_lt.1 hij)).symm
  right_inv a := funext fun p ↦ dite_eq_left p.2

/-- The block unitriangular matrix with the free entries `a` has the entry `a (i, j)` at a pair
`(i, j)` with `lev i < lev j`. -/
lemma unitriangularEquiv_symm_apply_of_lt (a : FreeEntry lev → R) {i j : n} (hij : lev i < lev j) :
    ((unitriangularEquiv lev R).symm a : GL n R) i j = a ⟨(i, j), hij⟩ :=
  dite_eq_left hij

/-- The number of matrices over a ring with `q` elements that are block unitriangular for the level
function `lev` is `q` to the power of the number of free entries. -/
lemma card_unitriangular (R : Type*) [CommRing R] :
    Nat.card (unitriangular lev R) = Nat.card R ^ Nat.card (FreeEntry lev) :=
  (Nat.card_congr (unitriangularEquiv lev R)).trans Nat.card_fun

/-- Let `n` be the index type and `lev : n → α` a level function. Suppose every family `t` has a
common preimage `y` under the maps `f p : R → F p`. Then a family `s p` in `unitriangular lev (F p)`
lifts to one `u` in `unitriangular lev R` with `GeneralLinearGroup.map (f p) u = s p`. -/
lemma exists_unitriangular_map_eq {ι : Type*} {F : ι → Type*} [∀ p : ι, CommRing (F p)]
    (f : ∀ p : ι, R →+* F p) (hf : ∀ t : ∀ p : ι, F p, ∃ y : R, ∀ p : ι, f p y = t p)
    (s : ∀ p : ι, GL n (F p)) (hs : ∀ p : ι, s p ∈ unitriangular lev (F p)) :
    ∃ u ∈ unitriangular lev R, ∀ p : ι, GeneralLinearGroup.map (f p) u = s p := by
  -- Lift the free entries; the others are those of the identity matrix.
  choose lift h_lift using fun e : FreeEntry lev ↦ hf fun p ↦ s p e.val.1 e.val.2
  let u : unitriangular lev R := (unitriangularEquiv lev R).symm lift
  refine ⟨u, u.2, fun p ↦ GeneralLinearGroup.ext fun i j ↦ ?_⟩
  change f p ((u : GL n R) i j) = s p i j
  obtain h_free | h_fixed := lt_or_ge (lev i) (lev j)
  · rw [unitriangularEquiv_symm_apply_of_lt lev lift h_free, h_lift]
  · rw [u.2 i j h_fixed, hs p i j h_fixed, map_matrix_one_apply]

/-- The level function `BesselIndex.level` has the block sizes `1, …, 1, m, 1, …, 1`, with `ϱ` ones
on each side and `m` the cardinality of `μ`. It has `(2ϱ choose 2) + 2ϱ m` free entries. -/
lemma card_freeEntry_level (ϱ : ℕ) (μ : Type) [Fintype μ] :
    Nat.card (FreeEntry (BesselIndex.level (ϱ := ϱ) (μ := μ))) =
      (2 * ϱ).choose 2 + 2 * ϱ * Fintype.card μ := by
  -- The row `i` has its free entries at the indices of higher level. Count them for `i` in each
  -- of the three blocks of indices, of level `< ϱ`, `= ϱ` and `> ϱ`.
  let row (i : SplitIndex ϱ μ) : ℕ :=
    ∑ j : SplitIndex ϱ μ, if BesselIndex.level i < BesselIndex.level j then 1 else 0
  have h_lt_high (b : Fin ϱ) {c : ℕ} (hc : c ≤ ϱ) : c < 2 * ϱ - b := by omega
  have h_low (a : Fin ϱ) :
      row (.inl a) = ∑ b : Fin ϱ, (if a < b then 1 else 0) + (Fintype.card μ + ϱ) := by
    simp [row, BesselIndex.level, h_lt_high, -sum_boole]
  have h_mid (x : μ) : row (.inr (.inl x)) = ϱ := by
    simp [row, BesselIndex.level, fun b : Fin ϱ ↦ b.isLt.le.not_gt, h_lt_high, -sum_boole]
  have h_high (a : Fin ϱ) : row (.inr (.inr a)) = ∑ b : Fin ϱ, if b < a then 1 else 0 := by
    have h_high_iff (b : Fin ϱ) : 2 * ϱ - a < 2 * ϱ - b ↔ b < a := by omega
    simp [row, BesselIndex.level, h_lt_high, lt_asymm, h_high_iff, -sum_boole]
  have h_pairs_lt : ∑ a : Fin ϱ, ∑ b : Fin ϱ, (if a < b then 1 else 0) = ϱ.choose 2 := by
    rw [← Fintype.sum_prod_type', ← card_filter, Fintype.card_product_filter_lt, Fintype.card_fin]
  have h_pairs_gt : ∑ a : Fin ϱ, ∑ b : Fin ϱ, (if b < a then 1 else 0) = ϱ.choose 2 :=
    sum_comm.trans h_pairs_lt
  have h_choose : (2 * ϱ).choose 2 = ϱ.choose 2 + ϱ * ϱ + ϱ.choose 2 := by
    simp [two_mul, Nat.add_choose_eq, Finset.Nat.antidiagonal_succ, add_assoc]
  calc _ = ∑ i : SplitIndex ϱ μ, row i := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    _ = ϱ.choose 2 + ϱ * (Fintype.card μ + ϱ) + Fintype.card μ * ϱ + ϱ.choose 2 := by
        simp [h_low, h_mid, h_high, sum_add_distrib, h_pairs_lt, h_pairs_gt, add_assoc, -sum_boole]
    _ = (2 * ϱ).choose 2 + 2 * ϱ * Fintype.card μ := by linarith [h_choose]

end Unitriangular

section Unitary

variable {n R : Type*} [Fintype n] [CommRing R] [StarRing R] [DecidableEq n]

/-- Let `J` be a hermitian matrix, `e` an idempotent with `e ē = 0`, and `u'` an inverse adjoint of
`u`, that is `uᴴ J u' = J`. The matrix that is `u` on the factor `e R`, `u'` on the factor `ē R`
and `1` on the remaining factor preserves `J`. -/
lemma conjTranspose_one_add_smul_sub_one_mul_mul_eq {J u u' : Matrix n n R} {e : R} (hJ : Jᴴ = J)
    (he : e * e = e) (he_star : e * star e = 0) (h_adj : uᴴ * J * u' = J) :
    (1 + e • (u - 1) + star e • (u' - 1))ᴴ * J * (1 + e • (u - 1) + star e • (u' - 1)) = J := by
  have h_adj' : u'ᴴ * J * u = J := by simpa [hJ, mul_assoc] using congrArg conjTranspose h_adj
  have he' : star e * star e = star e := by rw [← star_mul, he]
  -- Expand; the terms with the factor `e ē` vanish.
  calc _ = J + e • (u'ᴴ * J * u - J) + star e • (uᴴ * J * u' - J) := by
        simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
          star_star, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
          smul_sub, smul_smul, he, he', he_star, mul_comm (star e) e, one_mul, mul_one, zero_smul]
        abel
    _ = J := by simp [h_adj, h_adj']

/-- The split form `T.splitGram` (`ϱ` hyperbolic planes and a middle space with Gram matrix `T`)
has the entry zero at `(i, j)` unless the levels of `i` and `j` add up to `2ϱ`. The level is `a`
at the index `a` of the first block, `ϱ` on the middle block and `2ϱ - a` at the index `a` of the
last block. -/
lemma splitGram_apply_eq_zero {A : Type} [CommRing A] {𝔰 : Shape} (T : 𝔰.Form A)
    {i j : 𝔰.BesselIndex} (h_level : BesselIndex.level i + BesselIndex.level j ≠ 2 * 𝔰.ϱ) :
    T.splitGram i j = 0 := by
  rcases i with a | a | a <;> rcases j with b | b | b
  case inl.inr.inr | inr.inr.inl =>
    have h_ne : a ≠ b := by
      simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at h_level
      omega
    simp [splitGram, h_ne]
  case inr.inl.inr.inl => exact absurd (two_mul 𝔰.ϱ).symm h_level
  -- The six remaining blocks are zero.
  all_goals simp [splitGram]

/-- Let `T'` and `T` be arbitrary, and let `Z` be strictly block upper triangular: it vanishes at
the entries `(d, c)` where the level of `c` is at most that of `d`. Then so is
`T'.splitGram * Zᴴ * T.splitGram`: the transpose reverses the order of the levels, and the two Gram
matrices reverse it back. -/
lemma splitGram_mul_conjTranspose_mul_splitGram_apply_eq_zero {A : Type} [CommRing A] [StarRing A]
    {𝔰 : Shape} (T' T : 𝔰.Form A) {Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A}
    (hZ : ∀ d c : 𝔰.BesselIndex, BesselIndex.level c ≤ BesselIndex.level d → Z d c = 0)
    {i j : 𝔰.BesselIndex} (hij : BesselIndex.level j ≤ BesselIndex.level i) :
    (T'.splitGram * Zᴴ * T.splitGram) i j = 0 := by
  simp only [Matrix.mul_apply, sum_mul]
  refine sum_eq_zero fun d _ ↦ sum_eq_zero fun c _ ↦ ?_
  by_cases h_left : BesselIndex.level i + BesselIndex.level c = 2 * 𝔰.ϱ
  · by_cases h_right : BesselIndex.level d + BesselIndex.level j = 2 * 𝔰.ϱ
    · rw [Matrix.conjTranspose_apply, hZ d c (by omega), star_zero, mul_zero, zero_mul]
    · rw [splitGram_apply_eq_zero T h_right, mul_zero]
  · rw [splitGram_apply_eq_zero T' h_left, zero_mul, zero_mul]

/-- Let `J = T.splitGram` be the Gram matrix of `ϱ` hyperbolic planes and a middle space with
invertible Gram matrix `T`. A matrix `u` that is block unitriangular for `BesselIndex.level` has an
inverse adjoint `u'`, that is `uᴴ J u' = J`, which is again block unitriangular. -/
lemma exists_invAdjoint_unitriangular {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape}
    {T : 𝔰.Form A} (hT : IsUnit T)
    {u : GL 𝔰.BesselIndex A} (hu : u ∈ unitriangular BesselIndex.level A) :
    ∃ u' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A, u.valᴴ * T.splitGram * u' = T.splitGram ∧
      ∀ i j : 𝔰.BesselIndex, BesselIndex.level j ≤ BesselIndex.level i →
        u' i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by
  -- Take `u' = J⁻¹ (u⁻¹)ᴴ J = 1 + J⁻¹ (u⁻¹ - 1)ᴴ J`, where `J⁻¹` is the split form of `T⁻¹`.
  obtain ⟨T', hT'⟩ : ∃ T' : 𝔰.Form A, T * T' = 1 := hT.exists_right_inv
  have h_inv : T.splitGram * T'.splitGram = 1 := splitGram_mul_splitGram_eq_one hT'
  refine ⟨1 + T'.splitGram * (u⁻¹.val - 1)ᴴ * T.splitGram, ?_, fun i j hij ↦ ?_⟩
  · calc _ = u.valᴴ * (1 + T.splitGram * T'.splitGram * (u⁻¹.val - 1)ᴴ) * T.splitGram := by
          noncomm_ring
      _ = (u⁻¹.val * u.val)ᴴ * T.splitGram := by simp [h_inv, -Units.inv_mul, -coe_units_inv]
      _ = T.splitGram := by rw [u.inv_mul, conjTranspose_one, one_mul]
  · rw [Matrix.add_apply, add_eq_left]
    exact splitGram_mul_conjTranspose_mul_splitGram_apply_eq_zero T' T
      (fun d c hdc ↦ sub_eq_zero.2 (inv_mem hu d c hdc)) hij

end Unitary

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

open scoped Classical in
/-- Let `P` be a set of chosen places of the filling data `S`. There is an idempotent `e` of the
ring `Ô E` of integral finite adeles with `e * star e = 0`, where `star` is complex conjugation.
Modulo the places of `P`, `e` reduces (`reduceAt`) to `1`, and modulo the other chosen places it
reduces to `0`. `star e` reduces to `0` modulo all the chosen places. -/
lemma exists_idempotent_reduceAt_eq_ite (P : Set (Σ i : Fin 2, S.chosenPlaces i)) :
    ∃ e : Ô E, e * e = e ∧ e * star e = 0 ∧
      ∀ p : Σ i : Fin 2, S.chosenPlaces i,
        reduceAt (p.2 : FinPlace E) e = (if p ∈ P then 1 else 0) ∧
        reduceAt (p.2 : FinPlace E) (star e) = 0 := by
  let places : Set (FinPlace E) := (fun p ↦ (p.2 : FinPlace E)) '' P
  let e : Ô E := ⟨idem places, idem_mem_Ô places⟩
  have h_star_notMem : ∀ p : Σ i : Fin 2, S.chosenPlaces i,
      (p.2 : FinPlace E) ∉ star ⁻¹' places := by
    rintro ⟨i, w, hw⟩ ⟨⟨j, v, hv⟩, -, rfl : v = star w⟩
    exact S.star_notMem_chosenPlaces hw hv
  refine ⟨e, Subtype.ext (idem_mul_self places), ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · refine Subtype.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun w ↦ ?_)
    change idem places w * star (idem places) w = 0
    by_cases hw : w ∈ places
    · obtain ⟨p, -, rfl⟩ := hw
      rw [star_idem, idem_of_notMem (h_star_notMem p), mul_zero]
    · rw [idem_of_notMem hw, zero_mul]
  · simp only [e, places, reduceAt_idem, S.chosenPlaces_injective.mem_set_image]
  · rw [show star e = ⟨idem (star ⁻¹' places), idem_mem_Ô _⟩ from Subtype.ext (star_idem places),
      reduceAt_idem, ite_eq_right (h_star_notMem p)]

open scoped Classical in
/-- Let `J = (S.latticeMiddle (Ô E)).splitGram` be the Gram matrix in the lattice basis of the
filling data `S`, let `u` and `u'` be matrices over the integral finite adeles with `uᴴ J u' = J`,
and let `P` be a set of chosen places. Some `k` in the stabiliser of the lattice agrees with `1` at
every entry where `u` and `u'` do, and its reduction is that of `u` modulo the places of `P` and `1`
modulo the other chosen places. -/
lemma exists_reduction_eq_of_invAdjoint (P : Set (Σ i : Fin 2, S.chosenPlaces i))
    {u u' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)}
    (h_adj : uᴴ * (S.latticeMiddle (Ô E)).splitGram * u' = (S.latticeMiddle (Ô E)).splitGram) :
    ∃ k : S.latticeStabilizer,
      (∀ a b : 𝔰.BesselIndex, u a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)) a b →
        u' a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)) a b →
        (k : GL 𝔰.BesselIndex (𝔸f E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b) ∧
      ∀ p : Σ i : Fin 2, S.chosenPlaces i,
        (S.reduction k p.1 p.2).val = if p ∈ P then u.map (reduceAt (p.2 : FinPlace E)) else 1 := by
  -- Glue `u` at the places of `P`, `u'` at their conjugates and `1` elsewhere.
  obtain ⟨e, he, he_star, h_red⟩ := S.exists_idempotent_reduceAt_eq_ite P
  let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) := 1 + e • (u - 1) + star e • (u' - 1)
  have hM : Mᴴ * (S.latticeMiddle (Ô E)).splitGram * M = (S.latticeMiddle (Ô E)).splitGram :=
    conjTranspose_one_add_smul_sub_one_mul_mul_eq Floors.IsHermitianUnit.conjTranspose_eq he he_star
      h_adj
  let g : (S.latticeMiddle (Ô E)).G := U.of Floors.IsHermitianUnit.isUnit M hM
  let k : S.GFin := U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle _) g
  refine ⟨⟨k, g, rfl⟩, fun a b hu hu' ↦ ?_, fun p ↦ ?_⟩
  · change (Ô E).subtype (M a b) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b
    simp [M, hu, hu', map_matrix_one_apply]
  · change M.map (reduceAt (p.2 : FinPlace E)) = _
    ext a b
    split_ifs with hp <;> simp [M, h_red p, hp, map_matrix_one_apply]

/-- Let `k` lie in the stabiliser of the lattice (the integral points of the finite adelic unitary
group of the filling `S`). If `k` agrees with `1` at the entry `(a, b)`, so does its reduction at
every chosen place `w`. -/
lemma reduction_apply_eq_one_apply {k : S.latticeStabilizer} {a b : 𝔰.BesselIndex}
    (hk : (k : GL 𝔰.BesselIndex (𝔸f E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b)
    (i : Fin 2) (w : S.chosenPlaces i) :
    S.reduction k i w a b =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField (w : FinPlace E))) a b := by
  rw [reduction_apply_congr 1 i w hk, map_one, Pi.one_apply, Pi.one_apply, Units.val_one]

/-- Let `Ū = S.reducedImage besselU` be the reduction at the chosen places of the integral points of
the Bessel unipotent group. An element `s` of `S.ResidueGL`, the product of the general linear
groups over the residue fields at the chosen places, lies in `Ū` if and only if all its components
`s i w` are block upper unitriangular for `BesselIndex.level`. -/
theorem mem_reducedImage_besselU {s : S.ResidueGL} :
    s ∈ S.reducedImage besselU ↔ ∀ (i : Fin 2) (w : S.chosenPlaces i),
      s i w ∈ unitriangular BesselIndex.level (ResField (w : FinPlace E)) := by
  refine ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩ i w a b hab
    exact S.reduction_apply_eq_one_apply (hk a b hab) i w
  -- Lift the free entries to `Ô`, and complete the lift `u` by its inverse adjoint `u'`.
  have h_lift (t : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField (p.2 : FinPlace E)) :
      ∃ y : Ô E, ∀ p : Σ i : Fin 2, S.chosenPlaces i, reduceAt (p.2 : FinPlace E) y = t p :=
    -- Prescribe `t p` at both indices over `p`; the index `(p, false)` stands for `p` itself.
    (S.exists_reduceAboveM_eq fun x ↦ t x.1).imp fun y hy p ↦ hy (p, false)
  obtain ⟨u, hu, hu_red⟩ :=
    exists_unitriangular_map_eq BesselIndex.level _ h_lift _ fun p ↦ hs p.1 p.2
  obtain ⟨u', h_adj, hu'⟩ :=
    exists_invAdjoint_unitriangular (T := S.latticeMiddle (Ô E)) Floors.IsHermitianUnit.isUnit hu
  -- Some `k` agrees with `1` where `u` and `u'` do, and reduces as `u` does at all chosen places.
  obtain ⟨k, hk_one, hk_red⟩ := S.exists_reduction_eq_of_invAdjoint Set.univ h_adj
  refine ⟨k, fun a b hab ↦ hk_one a b (hu a b hab) (hu' a b hab), funext₂ fun i w ↦ Units.ext ?_⟩
  calc
    _ = u.val.map (reduceAt (w : FinPlace E)) := by
      rw [hk_red ⟨i, w⟩, ite_eq_left (Set.mem_univ _)]
    _ = (s i w).val := congrArg Units.val (hu_red ⟨i, w⟩)

/-- Let the shape `𝔰` have `ϱ = 𝔰.ϱ` hyperbolic planes and a summand `X₀` of rank `k = 𝔰.k`. The
function `BesselIndex.level` cuts the basis indices `𝔰.BesselIndex` into blocks of sizes
`1, …, 1, k + 1, 1, …, 1`, with `ϱ` ones on each side. There are `ϱ (2k + 2ϱ + 1)` free entries, the
positions `(i, j)` above the block diagonal. -/
lemma card_freeEntry_besselIndex (𝔰 : Shape) :
    Nat.card (FreeEntry (BesselIndex.level : 𝔰.BesselIndex → ℕ)) =
      𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1) := by
  have h_choose : (2 * 𝔰.ϱ).choose 2 = 𝔰.ϱ * (2 * 𝔰.ϱ - 1) := by
    rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  calc Nat.card (FreeEntry (BesselIndex.level : 𝔰.BesselIndex → ℕ))
      = (2 * 𝔰.ϱ).choose 2 + 2 * 𝔰.ϱ * (𝔰.k + 1) := by
        rw [card_freeEntry_level, show Fintype.card 𝔰.MiddleIndex = 𝔰.k + 1 by simp]
    _ = 𝔰.ϱ * (2 * 𝔰.ϱ - 1 + 2 * (𝔰.k + 1)) := by
      rw [h_choose]
      ring
    _ = 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1) := by
      obtain h_zero | h_pos := Nat.eq_zero_or_pos 𝔰.ϱ
      · simp [h_zero]
      · rw [show 2 * 𝔰.ϱ - 1 + 2 * (𝔰.k + 1) = 2 * 𝔰.k + 2 * 𝔰.ϱ + 1 by omega]

/-- The order of `Ū = S.reducedImage besselU`, the reduction of the integral points of the Bessel
unipotent group, is `S.unipotentOrder = M ^ (f ϱ (2k + 2ϱ + 1))`. Here `M` is the product of the two
level primes, `f` the number of infinite places of `E`, `k` the dimension of `X₀` and `ϱ` the number
of hyperbolic planes. -/
theorem card_reducedImage_besselU : Nat.card (S.reducedImage besselU) = S.unipotentOrder := by
  let d : ℕ := 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)
  let equivPi : S.reducedImage besselU ≃ ∀ (i : Fin 2) (w : S.chosenPlaces i),
      unitriangular (BesselIndex.level : 𝔰.BesselIndex → ℕ) (ResField (w : FinPlace E)) :=
    { toFun s i w := ⟨(s : S.ResidueGL) i w, S.mem_reducedImage_besselU.1 s.2 i w⟩
      invFun t := ⟨fun i w ↦ t i w, S.mem_reducedImage_besselU.2 fun i w ↦ (t i w).2⟩ }
  calc Nat.card (S.reducedImage besselU)
      = ∏ i : Fin 2, ∏ w : S.chosenPlaces i, Nat.card
          (unitriangular (BesselIndex.level : 𝔰.BesselIndex → ℕ) (ResField (w : FinPlace E))) := by
        simp only [Nat.card_congr equivPi, Nat.card_pi]
    _ = ∏ i : Fin 2, ∏ _w : S.chosenPlaces i, S.levelPrime i ^ d := by
        simp only [card_unitriangular, card_freeEntry_besselIndex, card_resField_eq_levelPrime, d]
    _ = (S.levelPrime 0 * S.levelPrime 1) ^ (numInfPlaces E * d) := by
        simp [S.card_chosenPlaces, mul_pow, ← pow_mul, mul_comm d]
    _ = S.unipotentOrder := rfl

/-- Let `r` be a relation on the indices, and let `B` be a subgroup of the finite adelic unitary
group `S.GFin` that consists of the elements that agree with `1` at all entries `(a, b)` with
`r a b`. Its reduction `S.reducedImage B` is the product of its projections to the chosen places:
`s` lies in it if and only if each component `s i w` is the component of some element of it. -/
theorem mem_reducedImage_iff_forall_place {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {B : Subgroup S.GFin}
    (hB : ∀ k : S.GFin, k ∈ B ↔ ∀ a b : 𝔰.BesselIndex, r a b →
      (k : GL 𝔰.BesselIndex (𝔸f E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b)
    {s : S.ResidueGL} :
    s ∈ S.reducedImage B ↔
      ∀ (i : Fin 2) (w : S.chosenPlaces i), ∃ t ∈ S.reducedImage B, t i w = s i w := by
  classical
  refine ⟨fun hs i w ↦ ⟨s, hs, rfl⟩, fun hs ↦ ?_⟩
  -- It suffices to treat the elements with a single component `s i w`.
  suffices h_single : ∀ (i : Fin 2) (w : S.chosenPlaces i),
      Pi.mulSingle i (Pi.mulSingle w (s i w)) ∈ S.reducedImage B by
    refine Subgroup.pi_mem_of_mulSingle_mem s fun i ↦ ?_
    let single : (∀ v : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField (v : FinPlace E))) →*
      S.ResidueGL :=
      MonoidHom.mulSingle
        (fun j : Fin 2 ↦ ∀ v : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField (v : FinPlace E))) i
    exact Subgroup.pi_mem_of_mulSingle_mem (H := (S.reducedImage B).comap single) (s i) (h_single i)
  intro i w
  -- This component is the reduction of some `k` in `B`, the image of a unitary `g` over `Ô`.
  obtain ⟨t, ⟨⟨k, M, hM⟩, hk, rfl⟩, hk_red⟩ := hs i w
  obtain ⟨g, -, rfl⟩ := U.mem_range_map coe_star_Ô (Ô E).subtype_injective
    Floors.IsHermitianUnit.isUnit (S.map_splitGram_latticeMiddle _) (congrArg Units.val hM)
  have hg_one (a b : 𝔰.BesselIndex) (hab : r a b) :
      (g : GL 𝔰.BesselIndex (Ô E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)) a b :=
    (Ô E).subtype_injective (((hB _).1 hk a b hab).trans (map_matrix_one_apply _ a b).symm)
  have hg_red : (g : GL 𝔰.BesselIndex (Ô E)).val.map (reduceAt (w : FinPlace E)) = (s i w).val :=
    congrArg Units.val hk_red
  -- Replace `g` by `1` away from `w` and its conjugate; `g` is its own inverse adjoint.
  obtain ⟨l, hl_one, hl_red⟩ := S.exists_reduction_eq_of_invAdjoint {⟨i, w⟩} g.2
  have hl_mem : (l : S.GFin) ∈ B :=
    (hB l).2 fun a b hab ↦ hl_one a b (hg_one a b hab) (hg_one a b hab)
  refine ⟨l, hl_mem, funext₂ fun j v ↦ Units.ext ?_⟩
  rw [hl_red ⟨j, v⟩]
  split_ifs with hv
  · cases hv
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hg_red]
  · obtain rfl | hj := eq_or_ne j i
    · have h_ne : v ≠ w := fun h ↦ hv (by simp [h])
      simp [h_ne]
    · simp [hj]

/-- The group `R̄ = S.reducedImage besselS`, the reduction of the integral points of the Bessel
subgroup, is the product of its projections to the chosen places: `s` lies in `R̄` if and only if
each component `s i w` is the component of some element of `R̄`. -/
theorem mem_reducedImage_besselS_iff_forall_place {s : S.ResidueGL} :
    s ∈ S.reducedImage besselS ↔
      ∀ (i : Fin 2) (w : S.chosenPlaces i), ∃ t ∈ S.reducedImage besselS, t i w = s i w :=
  S.mem_reducedImage_iff_forall_place fun _ ↦ Iff.rfl

/-- The hermitian space `V` of the filling data `S` is the sum of `𝔰.ϱ` hyperbolic planes, the
standard hermitian space `X₀` with basis indexed by `𝔰.κ`, and a line. The map `S.inclHFin` extends
an isometry of `X₀` to `V` by the identity on the other summands and writes it in the lattice basis
of `S`; `S.latticeStabilizer` is the group of isometries that are invertible over `Ô E` in this
basis. Let `k` be an element of the finite adelic unitary group `Gf E 𝔰.κ` of `X₀` that is integral
and is `1` away from the chosen places and their conjugates. Then `S.inclHFin k` lies in
`S.latticeStabilizer`. -/
lemma inclHFin_mem_latticeStabilizer_of_supportedOn {k : Gf E 𝔰.κ} (hk : k ∈ stdLevel E 𝔰.κ)
    (hk_supp : k ∈ Gf.supportedOn 𝔰.κ
      (Set.range fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E))) :
    S.inclHFin k ∈ S.latticeStabilizer := by
  let M : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := k
  refine S.inclHFin_mem_latticeStabilizer_iff.2
    ⟨hk, fun _ j ↦ mem_span_unit_iff.2 (mem_Ô.2 fun w ↦ ?_)⟩
  -- The row `k₀` of `k - 1` must be divisible by `π_N` (the idele `S.piN`) at `w`.
  change Valued.v (evalAt w ((S.piN⁻¹).val * (M - 1) 𝔰.k₀ j)) ≤ 1
  -- Either `π_N` is a unit at `w`, or `w` has norm `N = S.N`, and then `k` is `1` at `w`.
  obtain h_unit | h_norm : Valued.v (S.piN.val w) = 1 ∨ FinPlace.q w = S.N :=
    (S.N_split w).imp_right And.left
  · simpa [idele_inv_apply_and_ne_zero, h_unit] using
      mem_Ô.1 ((hk.isIntMatrix.sub .one) 𝔰.k₀ j) w
  · have h_notMem (v : FinPlace E) (hv_norm : v.q = S.N) :
        v ∉ Set.range fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E) := by
      rintro ⟨⟨i, x, hx⟩, rfl⟩
      exact (S.levelPrime_prime_and_ne i).2 ((S.chosenPlaces_q i x hx).symm.trans hv_norm)
    have h_one : Gf.atPlace w k = 1 :=
      Gf.mem_supportedOn.1 hk_supp w (h_notMem w h_norm) (h_notMem _ ((q_star w).trans h_norm))
    have h_entry : evalAt w ((M - 1) 𝔰.k₀ j) = 0 := by
      rw [Matrix.sub_apply, map_sub, map_matrix_one_apply, sub_eq_zero]
      exact congrArg (fun g : GL 𝔰.κ (LocField w) ↦ g 𝔰.k₀ j) h_one
    simp only [map_mul, h_entry, mul_zero, map_zero, zero_le_one]

/-- The chosen places of the filling `S` are distinct, and none is conjugate to a chosen place. -/
lemma isConjApart_chosenPlaces :
    IsConjApart fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E) := by
  refine ⟨S.chosenPlaces_injective, ?_⟩
  rintro ⟨i, v, hv⟩ ⟨j, w, hw⟩ (rfl : star v = w)
  exact S.star_notMem_chosenPlaces hv hw

/-- The integral elements `k` of the unitary group of `X₀` whose image `S.inclHFin k` in the unitary
group of the whole space preserves the lattice. -/
abbrev latticeStabilizerH : Subgroup (stdLevel E 𝔰.κ) :=
  (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ)

/-- If the image `S.inclHFin k` of an element `k` of the unitary group of `X₀` preserves the
lattice, then its reduction lies in `H̄ = S.reducedImage besselH`. -/
lemma reduction_inclHFin_mem_reducedImage_besselH {k : Gf E 𝔰.κ}
    (hk : S.inclHFin k ∈ S.latticeStabilizer) :
    S.reduction ⟨S.inclHFin k, hk⟩ ∈ S.reducedImage besselH :=
  ⟨⟨S.inclHFin k, hk⟩, inclHFin_mem_besselH k, rfl⟩

/-- The homomorphism from `S.latticeStabilizerH` to `H̄ = S.reducedImage besselH` that sends `k` to
the reduction of `S.inclHFin k` at the chosen places. -/
def toReducedImageBesselH : S.latticeStabilizerH →* S.reducedImage besselH :=
  let incl : S.latticeStabilizerH →* S.latticeStabilizer :=
    (S.inclHFin.comp ((stdLevel E 𝔰.κ).subtype.comp S.latticeStabilizerH.subtype)).codRestrict
      S.latticeStabilizer fun k ↦ k.2
  (S.reduction.comp incl).codRestrict (S.reducedImage besselH)
    fun k ↦ S.reduction_inclHFin_mem_reducedImage_besselH k.2

/-- Every element of `H̄ = S.reducedImage besselH` is the reduction of `S.inclHFin k` for some `k`
in `S.latticeStabilizerH`. -/
lemma toReducedImageBesselH_surjective : Function.Surjective S.toReducedImageBesselH := by
  rintro ⟨s, ⟨x, hx⟩, hx_mem, rfl⟩
  obtain ⟨k, rfl⟩ : x ∈ S.inclHFin.range := range_inclHFin.ge hx_mem
  exact ⟨⟨⟨k, (S.inclHFin_mem_latticeStabilizer_iff.1 hx).1⟩, hx⟩, rfl⟩

/-- The homomorphism from `S.latticeStabilizerH` to the product of the groups `GL_κ(𝔽_w)` over the
chosen places `w` that sends `k` to the family of its reductions. -/
def reduceLatticeStabilizerH : S.latticeStabilizerH →*
    ∀ p : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.κ (ResField (p.2 : FinPlace E)) :=
  (stdLevel.reduceFamily fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E)).comp
    S.latticeStabilizerH.subtype

/-- Every family of invertible matrices over the residue fields at the chosen places is the family
of the reductions of some element of `S.latticeStabilizerH`. -/
lemma reduceLatticeStabilizerH_surjective : Function.Surjective S.reduceLatticeStabilizerH := by
  intro t
  have := S.isConjApart_chosenPlaces
  -- Lift `t` to an integral `k` that is `1` away from the chosen places and their conjugates.
  obtain ⟨k, hk_supp, hk_red⟩ := exists_reduceFamily_eq t
  exact ⟨⟨k, S.inclHFin_mem_latticeStabilizer_of_supportedOn k.2 hk_supp⟩, hk_red⟩

/-- For `k` in `S.latticeStabilizerH`, the image `S.inclHFin k` reduces to `1` at the chosen places
if and only if `k` does. -/
lemma ker_toReducedImageBesselH : S.toReducedImageBesselH.ker = S.reduceLatticeStabilizerH.ker := by
  ext k
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, funext_iff, Sigma.forall]
  exact forall₂_congr (S.reduction_inclHFin_eq_one_iff k.2)

/-- The group `H̄ = S.reducedImage besselH`, the reduction of the integral points of the fixer of
the basis vectors outside `X₀`, is the product of the groups `GL_κ(𝔽_w)` over the chosen places `w`,
where `κ` indexes the standard basis of `X₀`. Both groups are images of `S.latticeStabilizerH`, with
the same kernel. -/
def reducedImageBesselHEquiv : S.reducedImage besselH ≃*
    ∀ p : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.κ (ResField (p.2 : FinPlace E)) :=
  mulEquivOfKerEq S.toReducedImageBesselH_surjective S.reduceLatticeStabilizerH_surjective
    S.ker_toReducedImageBesselH

/-- Let `k` be an integral element of the unitary group of `X₀` whose image `S.inclHFin k` preserves
the lattice. The isomorphism `S.reducedImageBesselHEquiv` sends the reduction of `S.inclHFin k` to
the family of the reductions of `k` at the chosen places. -/
lemma reducedImageBesselHEquiv_reduction_inclHFin (k : stdLevel E 𝔰.κ)
    (hk : S.inclHFin k ∈ S.latticeStabilizer) (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reducedImageBesselHEquiv
        ⟨S.reduction ⟨S.inclHFin k, hk⟩, S.reduction_inclHFin_mem_reducedImage_besselH hk⟩ p =
      stdLevel.reduceAt (p.2 : FinPlace E) k :=
  congrFun (mulEquivOfKerEq_apply S.toReducedImageBesselH_surjective
    S.reduceLatticeStabilizerH_surjective S.ker_toReducedImageBesselH ⟨k, hk⟩) p

/-- The group `H̄ = S.reducedImage besselH` is isomorphic to the product of the groups `GL_κ(𝔽_w)`
over the chosen places `w`, compatibly with reduction: for an integral element `k` of the unitary
group of `X₀` whose image `S.inclHFin k` preserves the lattice, the reduction of `S.inclHFin k`
corresponds to the family of the reductions `stdLevel.reduceAt w k`. -/
theorem exists_mulEquiv_reducedImage_besselH :
    ∃ φ : S.reducedImage besselH ≃*
        ∀ p : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.κ (ResField (p.2 : FinPlace E)),
      ∀ (k : stdLevel E 𝔰.κ) (hk : S.inclHFin k ∈ S.latticeStabilizer)
        (p : Σ i : Fin 2, S.chosenPlaces i),
        φ ⟨S.reduction ⟨S.inclHFin k, hk⟩, S.reduction_inclHFin_mem_reducedImage_besselH hk⟩ p =
          stdLevel.reduceAt (p.2 : FinPlace E) k :=
  ⟨S.reducedImageBesselHEquiv, S.reducedImageBesselHEquiv_reduction_inclHFin⟩

/-- An element of the stabiliser of the lattice lies in the principal congruence subgroup
`S.principalLevel` if and only if it reduces to `1` at all chosen places. -/
lemma coe_mem_principalLevel_iff_reduction_eq_one {k : S.latticeStabilizer} :
    (k : S.GFin) ∈ S.principalLevel ↔ S.reduction k = 1 :=
  Subgroup.mem_map_iff_mem S.latticeStabilizer.subtype_injective

/-- The finite adelic points `k` of the unitary group of `X₀` with `S.inclHFin k` in
`S.principalLevel` (the principal congruence subgroup) have index `|H̄|` among those with
`S.inclHFin k` in `S.latticeStabilizer`. -/
theorem relIndex_comap_principalLevel :
    (S.principalLevel.comap S.inclHFin).relIndex (S.latticeStabilizer.comap S.inclHFin) =
      Nat.card (S.reducedImage besselH) := by
  -- The subgroup is the kernel of the reduction, whose image is `H̄`.
  let reduce : S.latticeStabilizer.comap S.inclHFin →* S.ResidueGL :=
    S.reduction.comp (S.inclHFin.subgroupComap S.latticeStabilizer)
  have h_ker :
      (S.principalLevel.comap S.inclHFin).subgroupOf (S.latticeStabilizer.comap S.inclHFin) =
        reduce.ker :=
    Subgroup.ext fun k ↦
      S.coe_mem_principalLevel_iff_reduction_eq_one (k := ⟨S.inclHFin k, k.2⟩)
  have h_range : reduce.range = S.reducedImage besselH := by
    refine le_antisymm ?_ ?_
    · rintro s ⟨k, rfl⟩
      exact S.reduction_inclHFin_mem_reducedImage_besselH k.2
    · rintro s ⟨⟨x, hx⟩, hx_mem, rfl⟩
      obtain ⟨k, rfl⟩ : x ∈ S.inclHFin.range := range_inclHFin.ge hx_mem
      exact ⟨⟨k, hx⟩, rfl⟩
  rw [Subgroup.relIndex, h_ker, Subgroup.index_ker, h_range]

/-- For admissible data `S`, the level `S.sourceLevel` has index `|H̄|` in the group of the finite
adelic points `k` of the unitary group of `X₀` whose image `S.inclHFin k` preserves the lattice. -/
theorem relIndex_sourceLevel [S.IsAdmissible] :
    S.sourceLevel.relIndex (S.latticeStabilizer.comap S.inclHFin) =
      Nat.card (S.reducedImage besselH) := by
  rw [IsAdmissible.sourceLevel_eq, relIndex_comap_principalLevel]

/-- The reductions `Ū` and `H̄` of the integral points of `besselU` and `besselH` at the chosen
places meet in the identity only. -/
lemma disjoint_reducedImage_besselU_besselH :
    Disjoint (S.reducedImage besselU) (S.reducedImage besselH) := by
  refine Subgroup.disjoint_def.2 ?_
  rintro s ⟨u, hu, h_red⟩ ⟨h, hh, rfl⟩
  -- The element `u⁻¹ h` is congruent to `1`, hence so is its factor `h`.
  have h_prod : (u⁻¹ * h : S.GFin) ∈ S.principalLevel :=
    S.coe_mem_principalLevel_iff_reduction_eq_one.2 (show S.reduction (u⁻¹ * h) = 1 by simp [h_red])
  refine S.coe_mem_principalLevel_iff_reduction_eq_one.1 ?_
  rw [principalLevel_eq_unitaryLevel] at h_prod ⊢
  exact mem_unitaryLevel_of_besselU_mul (inv_mem hu) hh h_prod

/-- Let `S : Filling E 𝔰`. In `S.ResidueGL`, the matrix groups over the residue fields at the chosen
places of `S`, the reduction `R̄` of the integral points of `besselS` is the set of products `u * h`
with `u` in `Ū` and `h` in `H̄`. -/
lemma mem_reducedImage_besselS {s : S.ResidueGL} :
    s ∈ S.reducedImage besselS ↔
      ∃ u ∈ S.reducedImage besselU, ∃ h ∈ S.reducedImage besselH, s = u * h := by
  constructor
  · -- If `u h` is integral then so is `h` (`unitaryLevel (Ô E) 1` is the group of the integral
    -- points), hence also `u`.
    rintro ⟨⟨x, h_int⟩, h_mem, rfl⟩
    obtain ⟨u, hu, h, hh, rfl⟩ := mem_besselS.1 h_mem
    have hh_int : h ∈ S.latticeStabilizer :=
      unitaryLevel_one.le (mem_unitaryLevel_of_besselU_mul hu hh (unitaryLevel_one.ge h_int))
    have hu_int : u ∈ S.latticeStabilizer := (mul_mem_cancel_right hh_int).1 h_int
    exact ⟨S.reduction ⟨u, hu_int⟩, ⟨⟨u, hu_int⟩, hu, rfl⟩,
      S.reduction ⟨h, hh_int⟩, ⟨⟨h, hh_int⟩, hh, rfl⟩,
      S.reduction.map_mul ⟨u, hu_int⟩ ⟨h, hh_int⟩⟩
  · rintro ⟨u', ⟨u, hu, rfl⟩, h', ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨u * h, mem_besselS.2 ⟨u, hu, h, hh, rfl⟩, S.reduction.map_mul u h⟩

/-- The reduction `R̄` of the Bessel subgroup `besselS` normalises the reduction `Ū` of its
unipotent subgroup `besselU`. This is a corollary of `besselS_le_normalizer_besselU`. -/
lemma reducedImage_besselS_le_normalizer :
    S.reducedImage besselS ≤ Subgroup.normalizer (S.reducedImage besselU) := by
  refine Subgroup.le_normalizer_iff.2 ?_
  rintro s' ⟨s, hs, rfl⟩ u' ⟨u, hu, rfl⟩
  exact ⟨s * u * s⁻¹, (besselS_le_normalizer_besselU hs u).1 hu, by simp⟩

/-- Let `Ū`, `H̄`, `R̄` be the reductions of `besselU`, `besselH` (the fixer of the basis vectors
outside `X₀`) and `besselS`. Then `|R̄| = |H̄| |Ū|`, where `|Ū| = S.unipotentOrder`. -/
theorem card_reducedImage_besselS :
    Nat.card (S.reducedImage besselS) = Nat.card (S.reducedImage besselH) * S.unipotentOrder := by
  -- Multiplication is a bijection from `Ū × H̄` onto `R̄`.
  let mul (p : S.reducedImage besselU × S.reducedImage besselH) : S.reducedImage besselS :=
    ⟨p.1 * p.2, S.mem_reducedImage_besselS.2 ⟨p.1, p.1.prop, p.2, p.2.prop, rfl⟩⟩
  have h_bij : Function.Bijective mul := by
    refine ⟨fun p q hpq ↦ Subgroup.mul_injective_of_disjoint
      S.disjoint_reducedImage_besselU_besselH (congrArg Subtype.val hpq), ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨u, hu, h, hh, rfl⟩ := S.mem_reducedImage_besselS.1 hs
    exact ⟨(⟨u, hu⟩, ⟨h, hh⟩), rfl⟩
  rw [← Nat.card_eq_of_bijective mul h_bij, Nat.card_prod, card_reducedImage_besselU, mul_comm]

end Filling

end New

end

end GrhPort3

-- New.Spanning.MainTerm.SiegelTopBound
section GrhPort4

/-!
# Siegel's formula as an upper bound, and domination of class sums by the density at the last entry

Finite-place estimate of the filling theorem: global sums are bounded by integrals over the product
of the completions at a finite set `T` of places, stable under conjugation.

* `New.Filling.adelicFrequency`, `New.Filling.localFrequency`: passage between skew-adjoint
  frequencies at `T` and self-adjoint finite adeles, through multiplication by `-ϖ⁻¹` and `-ϖ`,
  where `ϖ = S.deltaE` generates the different.
* `New.Filling.normDensity_indicator_eq_mul`: the density of a test function that is `Ψ` at `T` and
  the indicator of the lattice off `T` splits into an integral of Gauss sums of the lattice and the
  density of `Ψ` at `T`.
* `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure`: this density is
  at most `1 + b⁻⁶` times the volume of the lattice times the integral of `Ψ` over the sphere of `β`
  at `T`.
* `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere`: Siegel's formula bounds the sum of a
  step function over rational points with last entry `t` by a constant times its integral over the
  sphere of `t`.
* `New.Filling.IsFillingData.exists_step_sum_fiberPairing`: for any matrix `R`, the positive part of
  the real part of the sum of the fiber pairings against `R` is, on the top quadric, the restriction
  of a compactly supported invariant step function.
* `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`: the squared
  norms of class sums with one last entry `t` are bounded by `(1 + b⁻⁶) * S.scaledSiegelConst` times
  archimedean densities and densities at `T`, divided by the normalized mass.

The `IsFillingData` results assume `S` admissible, `S.ideleM⁻¹` integral off `T` and `F` filling
data. Conventions: `Φ v` is the embedding of the CM type at `v`. The last entry of `γ` is the
product of the last frame vector with its image under `γ`.

Notions from other files:
* `New.Floors.IntegralPlace`: A structure on `LocProd T`, the product of the completions at `T`: an
  open compact self-dual subring `R` of volume one, a character `ψ`, a trace-one element `τ`, a skew
  unit and the modulus `modulus`.
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b and ϖ, κ_v, N, `besselDegree`, the
  second moments, the number of Bessel coordinates, an index and the mass.
* `New.Filling.latticeStabilizer`: The group `K` of integral points of the finite adelic unitary
  group; `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`, the kernel of
  reduction modulo `M`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling


open NumberField MeasureTheory Matrix ENNReal NNReal Fintype Filter Topology Floors FloorGroups Set
  OpenAddSubgroup Finset Complex IntegralPlace CoordChange IsLargeLatticeData ComplexOrder

section

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

section Factorisation

variable (S T) in
/-- A skew frequency `b` at the places of `T`, as a self-adjoint finite adele: extend by zero and
multiply by `-ϖ⁻¹`, where `ϖ = S.deltaE` generates the different. -/
noncomputable def adelicFrequency (b : skewAdjoint (LocProd T)) : selfAdjoint (𝔸f E) :=
  ⟨(-S.deltaE.val⁻¹ : E) * adeleOfLocal T b.1, by
    simp [selfAdjoint.mem_iff, ← adeleOfLocal_star, skewAdjoint.star_val_eq,
      ← coe_star_ringOfIntegers, S.star_deltaE]⟩

variable (S T) in
/-- The part at the places of `T` of a self-adjoint finite adele, multiplied by `-ϖ`, where `ϖ =
S.deltaE` generates the different. -/
noncomputable def localFrequency (z : selfAdjoint (𝔸f E)) : skewAdjoint (LocProd T) :=
  ⟨evalPlaces T ((-S.deltaE.val : E) * z.1), by
    simp [skewAdjoint.mem_iff, star_evalPlaces, ← coe_star_ringOfIntegers, S.star_deltaE]⟩

@[fun_prop] lemma continuous_adelicFrequency : Continuous (S.adelicFrequency T) :=
  .subtype_mk (by fun_prop) _

@[fun_prop] lemma continuous_localFrequency : Continuous (S.localFrequency T) :=
  .subtype_mk (by fun_prop) _

lemma adelicFrequency_add (b b' : skewAdjoint (LocProd T)) :
    S.adelicFrequency T (b + b') = S.adelicFrequency T b + S.adelicFrequency T b' :=
  Subtype.ext (by simp [adelicFrequency, mul_add])

/-- `adelicFrequency` is a section of `localFrequency`, compatibly with translations. -/
lemma localFrequency_adelicFrequency_add (b : skewAdjoint (LocProd T)) (z : selfAdjoint (𝔸f E)) :
    S.localFrequency T (S.adelicFrequency T b + z) = b + S.localFrequency T z := by
  ext1
  simp [localFrequency, adelicFrequency, mul_add, ← mul_assoc, ← map_mul (algebraMap E (𝔸f E))]

/-- The difference of a self-adjoint adele `z` and `adelicFrequency (localFrequency z)` vanishes at
`T`, so it kills the adeles that vanish off `T`. -/
lemma sub_adelicFrequency_mul_adeleOfLocal (z : selfAdjoint (𝔸f E)) (a : LocProd T) :
    (z.1 - S.adelicFrequency T (S.localFrequency T z)) * adeleOfLocal T a = 0 := by
  have h_inv : ((-S.deltaE.val⁻¹ : E) : 𝔸f E) * (-S.deltaE.val : E) = 1 := by simp [← map_mul]
  have h_eval : evalPlaces T (z.1 - S.adelicFrequency T (S.localFrequency T z)) = 0 := by
    simp only [adelicFrequency, localFrequency, map_sub, map_mul (evalPlaces T),
      evalPlaces_adeleOfLocal, ← mul_assoc]
    rw [← map_mul, h_inv, map_one, one_mul, sub_self]
  rw [← adeleOfLocal_evalPlaces_mul, h_eval, zero_mul, map_zero]

variable [P : IntegralPlace (LocProd T)]

/-- Let `b` be skew in `LocProd T`, let `b̃ = S.adelicFrequency T b` be `-ϖ⁻¹ b` extended by zero,
and let `y` be a self-adjoint finite adele. Then `ψf E (b̃ y / 2) = P.ψ (τ b y_T)`, where `y_T` is
the part of `y` at `T` and `τ = P.element` has `τ + τ̄ = 1`. `P` is a place structure on `LocProd T`
whose character `P.ψ` is `x ↦ ψf E (-x / ϖ)` (`S.charOnPlaces T`). -/
lemma ψf_adelicFrequency_mul (hψ : P.ψ = S.charOnPlaces T) (b : skewAdjoint (LocProd T)) {y : 𝔸f E}
    (hy : star y = y) :
    (ψf E ((2⁻¹ : E) * (S.adelicFrequency T b * y)) : ℂ) = P.ψ
      (P.element * b * evalPlaces T y) := by
  let x : 𝔸f E := (-S.deltaE.val⁻¹ : E) * adeleOfLocal T (P.element * b * evalPlaces T y)
  have h_local : P.element * b * evalPlaces T y - star (P.element * b * evalPlaces T y) =
      evalPlaces T y * b := by
    rw [star_mul', star_mul', star_evalPlaces, hy, skewAdjoint.star_val_eq]
    linear_combination (evalPlaces T y * b) * P.element_add_star
  have h_trace : x + star x = S.adelicFrequency T b * y := by
    rw [star_mul', star_neg_inv_deltaE, ← adeleOfLocal_star, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      ← map_sub, h_local, adeleOfLocal_evalPlaces_mul, adelicFrequency, mul_assoc, mul_comm y]
  rw [← h_trace, ψf_inv_two_mul_add_star, hψ, charOnPlaces_apply_eq_ψf]

/-- The phase `ψf E (ζ (x* x - β) / 2)` that detects the quadric `x* x = β` is a product of a phase
off `T` and a phase at `T`. The frequency `ζ` is the sum of `S.adelicFrequency T b` and of a
self-adjoint adele `z` for which `S.localFrequency T z` is integral. The vector `x` is the sum of a
vector `y` at `T`, extended by zero (`adeleOfLocal`), and of an adelic vector `w` integral at `T`.
`P` is a place structure on `LocProd T` whose character `P.ψ` is `x ↦ ψf E (-x / ϖ)`
(`S.charOnPlaces T`). -/
lemma ψf_quadric_eq_mul (hψ : P.ψ = S.charOnPlaces T) {κ : Type} [Fintype κ] {β : 𝔸f E}
    (hβ : star β = β) (b : skewAdjoint (LocProd T)) {z : selfAdjoint (𝔸f E)}
    (hz : (S.localFrequency T z : LocProd T) ∈ P.integers) (y : κ → LocProd T) {w : κ → 𝔸f E}
    (hw : evalPlaces T ∘ w ∈ intVectors P.integers κ) :
    let x : κ → 𝔸f E := adeleOfLocal T ∘ y + w
    let y' : κ → LocProd T := y + evalPlaces T ∘ w
    (ψf E ((2⁻¹ : E) * ((S.adelicFrequency T b + z).val * (star x ⬝ᵥ x - β))) : ℂ) =
      ψf E ((2⁻¹ : E) * ((z : 𝔸f E) * (star w ⬝ᵥ w - (β - adeleOfLocal T (evalPlaces T β))))) *
        P.ψ (P.element * (b + S.localFrequency T z).val * (star y' ⬝ᵥ y' - evalPlaces T β)) := by
  intro x y'
  set β' : 𝔸f E := β - adeleOfLocal T (evalPlaces T β)
  set b' : skewAdjoint (LocProd T) := S.localFrequency T z
  have hβ' : star β' = β' := by simp [β', ← adeleOfLocal_star, hβ]
  have norm_star (v : κ → 𝔸f E) : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
  have eval_x : evalPlaces T (star x ⬝ᵥ x - β) = star y' ⬝ᵥ y' - evalPlaces T β := by
    simp [x, y', dotProduct, ← star_evalPlaces]
  -- the values of the form at `x` and `w` differ only at `T`
  have h_diff : star x ⬝ᵥ x - β - (star w ⬝ᵥ w - β') = adeleOfLocal T
      (star y ⬝ᵥ y' + star (evalPlaces T ∘ w) ⬝ᵥ y - evalPlaces T β) := by
    simp [x, y', β', dotProduct, Finset.sum_add_distrib, mul_add, add_mul, adeleOfLocal_star,
      adeleOfLocal_evalPlaces_mul, mul_comm _ (evalPlaces T _), mul_comm (w _)]
    ring
  have h_arg : (S.adelicFrequency T b + z).1 * (star x ⬝ᵥ x - β) =
      z * (star w ⬝ᵥ w - β') + S.adelicFrequency T (b + b') * (star x ⬝ᵥ x - β) -
        S.adelicFrequency T b' * (star w ⬝ᵥ w - β') := by
    rw [adelicFrequency_add, AddSubgroup.coe_add, AddSubgroup.coe_add]
    linear_combination (z.1 - S.adelicFrequency T b') * h_diff +
      S.sub_adelicFrequency_mul_adeleOfLocal (T := T) z _
  -- the last term is integral at `T`, so its phase is one
  have h_int : P.ψ (P.element * b' * evalPlaces T (star w ⬝ᵥ w - β')) = 1 := by
    have h_norm : evalPlaces T (star w ⬝ᵥ w - β') ∈ P.integers := by
      simpa [β', dotProduct, ← star_evalPlaces] using
        sum_mem fun i _ ↦ mul_mem (P.isAdelic.star_mem (hw i)) (hw i)
    obtain ⟨tau_mem : P.element ∈ P.integers, -⟩ := P.data_normalised
    exact (P.self_dual _).2 h_norm _ (mul_mem tau_mem hz)
  rw [h_arg, mul_sub, mul_add, AddChar.map_sub_eq_div, AddChar.map_add_eq_mul, Circle.coe_div,
    Circle.coe_mul, ψf_adelicFrequency_mul hψ _ (by simp [norm_star, hβ]),
    ψf_adelicFrequency_mul hψ _ (by simp [norm_star, hβ']), h_int, div_one, eval_x]

/-- Let `f` be the function on adelic vectors that is `Ψ` at `T` times the indicator of the vectors
integral off `T`, and let `β` be hermitian. The density `normDensity f β = ∫ z, ∫ x, f x * ψf E (z
(x* x - β) / 2)` is a product of two factors. The first is the integral of the Gauss sums of the
standard lattice over the self-adjoint `z` for which `S.localFrequency T z`, the part of `-ϖ z` at
`T`, is integral. The second is the density of `Ψ` at `T`, with `P.skewMeasure` the measure on skew
elements and `P.element` of trace `1`. `P` is a place structure on `LocProd T` whose character `P.ψ`
is `x ↦ ψf E (-x / ϖ)` (`S.charOnPlaces T`).

This is a two-factor form of the factorization of the finite adelic density into local densities,
as in Siegel–Weil theory: the density at `T` and one integral of Gauss sums, not split over the
remaining places. -/
lemma normDensity_indicator_eq_mul [WeilData E] (hψ : P.ψ = S.charOnPlaces T) {κ : Type} [Fintype κ]
    {Ψ : (κ → LocProd T) → ℝ≥0} (hΨ : Continuous Ψ) {β : 𝔸f E} (hβ : star β = β) :
    normDensity ((intVectors (integralOff T) κ : Set (κ → 𝔸f E)).indicator
        fun x : κ → 𝔸f E ↦ Ψ (evalPlaces T ∘ x)) β =
      (∫ z : selfAdjoint (𝔸f E) in
          {z : selfAdjoint (𝔸f E) | (S.localFrequency T z : LocProd T) ∈ P.integers},
        ∫ w : κ → 𝔸f E in (stdLattice E κ : Set (κ → 𝔸f E)),
          (ψf E ((2⁻¹ : E) *
            ((z : 𝔸f E) * (star w ⬝ᵥ w - (β - adeleOfLocal T (evalPlaces T β))))) : ℂ)) *
      ∫ b : skewAdjoint (LocProd T), ∫ y : κ → LocProd T,
        Ψ y * P.ψ (P.element * (b : LocProd T) * (star y ⬝ᵥ y - evalPlaces T β))
        ∂volume ∂P.skewMeasure := by
  classical
  -- Split first the frequency and then the vector into their parts at `T` and off `T`.
  let L : Set (κ → 𝔸f E) := intVectors (integralOff T) κ
  have L_meas : MeasurableSet L := (isOpen_intVectors (isOpen_integralOff T)).measurableSet
  obtain ⟨lat_open, -, lat_vol⟩ := P.isOpen_isCompact_volume_intVectors (ι := κ)
  obtain ⟨-, -, -, -, skew_vol⟩ := P.data_normalised
  have lattice_eq : (stdLattice E κ : Set (κ → 𝔸f E)) =
      (evalPlaces T ∘ ·) ⁻¹' intVectors P.integers κ ∩ L := by
    ext
    simp [coe_stdLattice, L, intVectors, mem_Ô_iff T, forall_and]
  -- the frequency: `adelicFrequency` is a section of `localFrequency`
  rw [normDensity]
  refine integral_eq_mul_of_section P.skewMeasure (by fun_prop) (by fun_prop)
    localFrequency_adelicFrequency_add
    (SemilocalField.isOpen_O.preimage continuous_subtype_val).measurableSet skew_vol fun b z hz ↦ ?_
  rw [integral_withDensity_eq_integral_smul (.indicator (by fun_prop) L_meas), lattice_eq,
    ← setIntegral_indicator L_meas]
  -- the vector: `adeleOfLocal T` is a section of `evalPlaces T`
  have h_section (y : κ → LocProd T) (x : κ → 𝔸f E) :
      evalPlaces T ∘ (adeleOfLocal T ∘ y + x) = y + evalPlaces T ∘ x := by simp [funext_iff]
  refine integral_eq_mul_of_section volume (ι := (adeleOfLocal T ∘ ·)) (by fun_prop) (by fun_prop)
    h_section lat_open.measurableSet lat_vol fun y w hw ↦ ?_
  have mem_L : adeleOfLocal T ∘ y + w ∈ L ↔ w ∈ L :=
    forall_congr' fun i ↦ add_mem_cancel_left (adeleOfLocal_mem_integralOff T (y i))
  rw [ψf_quadric_eq_mul hψ hβ b hz y hw]
  by_cases hw' : w ∈ L
  · rw [Set.indicator_of_mem (mem_L.2 hw'), Set.indicator_of_mem hw', h_section, NNReal.smul_def,
      real_smul, mul_left_comm]
  · rw [Set.indicator_of_notMem (mem_L.not.2 hw'), Set.indicator_of_notMem hw', zero_smul, zero_mul]

end Factorisation

variable (S T) in
/-- The finite idele `π = S.piN`, with `π π̄ = N`, read at the places of `T`. -/
noncomputable abbrev piNAt : (LocProd T)ˣ := S.piN.map (evalPlaces T)

lemma piNAt_mul_star : S.piNAt T * star (S.piNAt T).1 = (S.N : LocProd T) := by
  simpa [star_evalPlaces] using congrArg (evalPlaces T) S.piN_mul_star

end

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

/-- Let the inverse of the level `M = S.ideleM` be integral off `T`, and let `F` be a filling datum
at `T`: a large lattice datum of modulus `M` for the place structure `P`, whose character is that of
`S`. Let `K(M) = F.congruenceSubgroup` be the group of integral isometries at `T` of the form
`S.latticeMiddle` congruent to `1` modulo `M`, let `Z` be a group between `K(M)` and the integral
isometries, and let `Z.Cosets` be the cosets of `K(M)` in `Z`. Write `μ = F.groupMeasure` for the
measure of the unitary group at `T` and `μ_H = F.measureH` for that of `H = besselH`, the fixer of
all basis vectors outside the definite part `X₀`. Then there is a real `D > 0` with two properties.
The constant `S.scaledSiegelConst` is `D` times the number of classes times the constant
`S.siegelConst` of Siegel's formula. The normalized mass
`Z.massRatio = μ Z * μ K(M) / F.unipotentMass ^ 2`, where `F.unipotentMass` is the product of the
floor volumes below `ϱ`, is at most `μ_H K(M) * (μ K(M) ^ 2 * card Z.Cosets) * D`. -/
lemma IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le
    [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) :
    ∃ D : ℝ,
      0 < D ∧
      S.scaledSiegelConst = D * Fintype.card S.Classes * S.siegelConst ∧
      Z.massRatio ≤ F.measureH F.congruenceSubgroup *
        (F.groupMeasure F.congruenceSubgroup ^ 2 * Fintype.card Z.Cosets) * ENNReal.ofReal D := by
  -- In `Z.massRatio = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup / F.unipotentMass ^ 2`
  -- cover `Z` by the cosets of `F.congruenceSubgroup` and use
  -- `S.unipotentOrder * F.unipotentMass = 1`. Here `D = card (reducedImage besselS) *
  -- S.unipotentOrder = card (reducedImage besselH) * S.unipotentOrder ^ 2`.
  refine ⟨Nat.card (S.reducedImage besselS) * S.unipotentOrder, ?_, rfl, div_le_of_le_mul ?_⟩
  · have hM : 0 < S.M := two_pos.trans_le two_le_M
    have h_card : 0 < Nat.card (S.reducedImage besselS) := Nat.card_pos
    positivity
  -- for `F.measureH`, the group `F.congruenceSubgroup` has index `card (reducedImage besselH)` in
  -- the integral points
  obtain ⟨h_carried : ∀ᵐ z ∂F.measureH, z ∈ besselH,
      h_invariant : ∀ s ∈ besselH, F.measureH ∗ₘ .dirac s = F.measureH, -⟩ :=
        F.measureH_mem_and_invariant_and_le_one
  obtain ⟨-, h_box : F.boxSet = unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
      h_box_mass : F.measureH F.boxSet = 1, -⟩ := hF.volume_le_and_boxSet_closePairs_positions_eq
  have h_lift : ∀ᵐ z ∂F.measureH, ∃ x ∈ besselH, S.toPlaces T x = z ∧ S.IsIntegralOff T x := by
    filter_upwards [h_carried] with z hz
    obtain ⟨x, h_eq, h_off, -, h_mem⟩ := exists_isIntegralOff_toPlaces_eq z
    exact ⟨x, h_mem hz, h_eq, h_off⟩
  have index : Nat.card (S.reducedImage besselH) * F.measureH F.congruenceSubgroup = 1 := by
    rw [← h_box_mass, h_box]
    exact hF.card_reducedImage_mul_measure_congruenceSubgroup_eq h_lift fun x hx ↦
      h_invariant _ (hx.map_mem_agreeWithOneOn _)
  have cover : (Z.val : Set (U (S.latticeMiddle (LocProd T)).splitGram)) ⊆
      ⋃ d : Z.Cosets, (· * d.out.val⁻¹) ⁻¹' F.congruenceSubgroup :=
    fun y hy ↦ Set.mem_iUnion.2 ((Z.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq hy).imp
      fun d hd ↦ (hd d).2 rfl)
  have h_Z : F.groupMeasure Z ≤ Fintype.card Z.Cosets * F.groupMeasure F.congruenceSubgroup := by
    grw [cover, measure_iUnion_fintype_le]
    simp
  calc F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup
    _ ≤ Fintype.card Z.Cosets * F.groupMeasure F.congruenceSubgroup * F.groupMeasure
      F.congruenceSubgroup := by
      gcongr
    _ = Nat.card (S.reducedImage besselH) * F.measureH F.congruenceSubgroup *
        (F.groupMeasure F.congruenceSubgroup ^ 2 * Fintype.card Z.Cosets) *
        (S.unipotentOrder * F.unipotentMass) ^ 2 := by
      rw [index, hF.unipotentOrder_mul_unipotentMass_eq_one]
      ring
    _ = F.measureH F.congruenceSubgroup *
      (F.groupMeasure F.congruenceSubgroup ^ 2 * Fintype.card Z.Cosets) *
        ENNReal.ofReal (Nat.card (S.reducedImage besselS) * S.unipotentOrder) *
        F.unipotentMass ^ 2 := by
      rw [← Nat.cast_mul, ENNReal.ofReal_natCast, card_reducedImage_besselS]
      push_cast
      ring

variable [ok : S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)]

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in
/-- Let `N⁻¹` be integral off `T`, for the prime `N = S.N`. Let `β = (t t̄ - N²) / N` be positive
under the embeddings `Φ v` of the CM type, and let `C` be the constant of Siegel's formula in rank
`k = card 𝔰.κ` at `β`; its first factor `classSum stdRatPoints S.sourceLevel 1` is the mass of the
set `S.Classes` of double cosets of the level `S.sourceLevel` in the definite unitary group. Let `u`
be a unit at `T` with `u ū = N`, and `P.modulus u` its modulus. Then `‖C‖` times `1 + S.b⁻⁶`, the
volume `volÔ E ^ k` of the standard lattice and `P.modulus u` is
`(1 + S.b⁻⁶) * card S.Classes * S.siegelConst` times `(∏ v, (|t|_v² - N²)) ^ (k - 1)`. Here `S.b` is
the size parameter of `S` and `S.siegelConst = (π^k / ((k - 1)! N^k))^f |disc E|^(1/4) (volÔ E)^k`,
with `f` the number of infinite places. -/
lemma siegel_constant_eq (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    [P : IntegralPlace (LocProd T)] {t : E} {u : (LocProd T)ˣ} (hu : u * star u.1 = S.N)
    (hβ_pos : ∀ v : InfinitePlace E, 0 < (Φ v ((t * star t - S.N ^ 2) / S.N)).re) {C : ℂ}
    (hC : (classSum stdRatPoints S.sourceLevel 1 * √√|NumberField.discr E| *
      ∏ v : InfinitePlace E, Real.pi ^ card 𝔰.κ / (card 𝔰.κ - 1).factorial *
        (Φ v ((t * star t - S.N ^ 2) / S.N)).re ^ (card 𝔰.κ - 1) : ℝ) = C) :
    ‖C‖ₑ * (.ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k) * P.modulus u =
      .ofReal ((1 + S.b⁻¹ ^ 6) * card S.Classes * S.siegelConst *
        (∏ v : InfinitePlace E, (‖Φ v t‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) := by
  have hN₀ : 0 < S.N := S.N_prime.pos
  obtain ⟨d, h_rank : 1000 * (2 * 𝔰.ϱ + 2) + d = 𝔰.k⟩ := S.thousand_mul_le_k.dest
  -- The product formula for `N = u ū` gives `P.modulus u` as a power of `N⁻¹`.
  have h_formula : P.modulus (evalPlaces T ((S.N : E) : 𝔸f E)) ^ (2⁻¹ : ℝ) =
      (∏ v : InfinitePlace E, ‖Φ v (S.N : E)‖ₑ)⁻¹ :=
    P.modulus_evalPlaces_rpow_half (x := .mk0 _ (by simp [Nat.Prime.ne_zero])) ⟨by simp, hT_N⟩
  have h_md : P.modulus u.1 = (‖(S.N : ℂ)‖ₑ ^ card (InfinitePlace E))⁻¹ := by
    simpa [← hu, ← sq, ← ENNReal.rpow_natCast_mul] using h_formula
  -- both sides are finite, so they are compared as real numbers
  have h_finite : ‖C‖ₑ * (.ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k) * P.modulus u ≠ ∞ := by
    simp [mul_eq_top]
  refine (ofReal_toReal h_finite).symm.trans (congrArg _ ?_)
  set β : E := (t * star t - S.N ^ 2) / S.N
  rw [h_md, ← hC]
  -- evaluate the class sum of `1`, then expand `S.siegelConst` and `β`
  simp (disch := positivity) [classSum_sourceLevel_eq_sum, abs_of_nonneg, abs_of_pos (hβ_pos _),
    prod_mul_distrib]
  simp [siegelConst, β, mul_conj', sq, div_pow, ← h_rank, mul_add, Finset.prod_pow]
  field

section Level

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

omit [IntegralPlace (LocProd T)] in
/-- Let `Ψ` be a function of compact support on the vectors of the whole space over the product
`LocProd T` of the completions at `T`. For `x` in the definite part `X₀` (basis `𝔰.κ`) let
`vectorOfLastEntry π τ x` be `x - (π π̄)⁻¹ τ z` in the basis `besselLatticeBasis 𝔰 π`, with `z` the
last frame vector. Then the function on adelic vectors `y` of `X₀` that is
`Ψ (vectorOfLastEntry π τ y_T)`, with `y_T` the part of `y` at `T`, times the indicator of the
vectors integral off `T` has compact support. -/
lemma hasCompactSupport_testFunction {Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0}
    (hΨ : HasCompactSupport Ψ) (π : (LocProd T)ˣ) (τ : LocProd T) :
    HasCompactSupport ((intVectors (integralOff T) 𝔰.κ : Set (𝔰.κ → 𝔸f E)).indicator
      fun y : 𝔰.κ → 𝔸f E ↦ Ψ (vectorOfLastEntry π τ (evalPlaces T ∘ y))) := by
  -- A vector in the support is an integral vector plus the extension by zero of its part at
  -- `T`, and that part is read off a point of the support of `Ψ`.
  let part (e : 𝔰.BesselIndex → LocProd T) (i : 𝔰.κ) : 𝔸f E :=
    adeleOfLocal T (((besselLatticeBasis 𝔰 π).val *ᵥ e) (𝔰.indexX₀ i))
  refine .of_support_subset_isCompact
    ((hΨ.image (f := part) (by fun_prop)).add stdLattice.isCompact_stdLattice) ?_
  rw [support_indicator]
  rintro y ⟨hy_int, hy_supp⟩
  let e : 𝔰.BesselIndex → LocProd T := vectorOfLastEntry π τ (evalPlaces T ∘ y)
  have h_int : ∀ i : 𝔰.κ, (y - part e) i ∈ Ô E := fun i ↦ by
    simpa [e, part, vectorOfLastEntry, sub_adeleOfLocal_mem_iff] using hy_int i
  exact ⟨part e, ⟨e, subset_closure hy_supp, rfl⟩, y - part e, h_int, add_sub_cancel ..⟩

/-- Let the inverse of the level `M = S.ideleM` be integral off `T`, and let `F` be a filling datum
at `T`: a large lattice datum of modulus `M` for the place structure `P`, whose character is that of
`S`. Let `f` be the function on adelic vectors `x` of `X₀` that is `Ψ (x - N⁻¹ t z)` at `T`
(`vectorOfLastEntry`, for `N = π π̄`, `π = S.piN` and a rational `t`) times the indicator of the
vectors integral off `T`. If `Ψ` is invariant under `besselH ⊓ F.congruenceSubgroup`, then `f` is
invariant under the level `S.sourceLevel` of the finite adelic unitary group `Gf E 𝔰.κ` of `X₀`. -/
lemma IsFillingData.testFunction_mulVec (hF : S.IsFillingData T F)
    {Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0}
    (hΨ : ∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → LocProd T,
      Ψ (k.val.val *ᵥ x) = Ψ x)
    (t : E) {k : Gf E 𝔰.κ} (hk : k ∈ S.sourceLevel) (y : 𝔰.κ → 𝔸f E) :
    let f : (𝔰.κ → 𝔸f E) → ℝ≥0 := (intVectors (integralOff T) 𝔰.κ : Set (𝔰.κ → 𝔸f E)).indicator
      fun x : 𝔰.κ → 𝔸f E ↦ Ψ (vectorOfLastEntry (S.piN.map (evalPlaces T)) (evalPlaces T t)
        (evalPlaces T ∘ x))
    f ((k : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) *ᵥ y) = f y := by
  classical
  have h_int : k.val ∈ intGL 𝔰.κ (integralOff T) := by
    have h_full : k.val ∈ intGL 𝔰.κ (Ô E) := S.isLevel_sourceLevel.le hk
    grind [mem_intGL, mem_Ô_iff T]
  -- at `T` the matrix `k` acts on the vectors with last entry `t` as an element `k'` of
  -- `F.congruenceSubgroup`
  let k' : U (S.latticeMiddle (LocProd T)).splitGram := S.toPlaces T (S.inclHFin k)
  have hk' : k' ∈ besselH ⊓ F.congruenceSubgroup :=
    ⟨(inclHFin_mem_besselH k).map_mem_agreeWithOneOn _,
      (hF.mem_principalLevel_iff.mp (ok.sourceLevel_eq.le hk)).2⟩
  let tail (x : 𝔰.κ → 𝔸f E) : 𝔰.BesselIndex → LocProd T :=
    vectorOfLastEntry (S.piN.map (evalPlaces T)) (evalPlaces T t) (evalPlaces T ∘ x)
  have h_tail : tail (k.val.val *ᵥ y) = k'.val.val *ᵥ tail y := by
    have h_map : k'.val.val = (S.inclHFin k).val.val.map (evalPlaces T) := rfl
    ext1
    simp only [tail, vectorOfLastEntry_evalPlaces, h_map, ← RingHom.map_mulVec]
    simp [vectorOfLastEntry, inclHFin, toLatticeBasis, ← mulVec_mulVec,
      mulVec_mulVec _ (besselLatticeBasis ..).val, toBesselH, fromBlocks_mulVec]
  exact if_congr (mulVec_mem_intVectors_iff h_int) ((congrArg Ψ h_tail).trans (hΨ k' hk' _)) rfl

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in
/-- Let `M = S.ideleM` be the level, and let `F` be a filling datum at `T`: a large lattice datum of
modulus `M` for the place structure `P`, whose character is that of `S`. Let `Ψ ≥ 0` be continuous
of compact support on the vectors of rank `k = card 𝔰.κ` over the product `LocProd T` of the
completions at `T`, and let `β` be hermitian. Let `f` be `Ψ` at `T` times the indicator of the
vectors integral off `T`. The density `normDensity f β = ∫ z, ∫ x, f x * ψf E (z (x* x - β) / 2)`
has norm at most `1 + S.b⁻⁶` times the volume `volÔ E ^ k` of the standard lattice times the
integral of `Ψ` over the sphere `y* y = β` at `T`. The sphere carries the fiber measure
`P.normFiberMeasure` with index `δβ`, the product of `δ = P.skewUnit` and the part of `β` at `T`.

This is an upper bound form of the factorization into local densities in Siegel–Weil theory: the
factor at `T` is kept, and the remaining factor is only bounded, by `(1 + S.b⁻⁶) volÔ E ^ k`. -/
lemma IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure [WeilData E]
    (hF : S.IsFillingData T F)
    {Ψ : (𝔰.κ → LocProd T) → ℝ≥0} (hΨ : Continuous Ψ) (h_supp : HasCompactSupport Ψ) {β : 𝔸f E}
    (hβ : star β = β) {δβ : skewAdjoint (LocProd T)}
    (hδβ : P.skewUnit⁻¹.1 * δβ = evalPlaces T β) :
    ‖normDensity ((intVectors (integralOff T) 𝔰.κ : Set (𝔰.κ → 𝔸f E)).indicator
        fun x : 𝔰.κ → 𝔸f E ↦ Ψ (evalPlaces T ∘ x)) β‖ₑ ≤
      .ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k *
        ∫⁻ y : 𝔰.κ → LocProd T, Ψ y ∂P.normFiberMeasure 𝔰.κ δβ := by
  have h_rank : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
  -- the exponent of the ideal zeta sum is `μ = 3ϱ + 4`, and `2 (μ + 1) ≤ k`
  have h_degree : 1 * Module.finrank ℚ E ≤ 2 ^ (2 * 𝔰.ϱ) :=
    S.mul_finrank_le_pow.trans' (by gcongr; lia)
  have h_zeta : idealZeta (Ô E) (𝔰.ϱ + 2 * 𝔰.ϱ + 4) ≤ .ofReal (1 + S.b⁻¹ ^ 6) := by
    grw [← S.half_pow_le_inv_pow_six]
    simpa using idealZeta_intAdeles_pow_le 𝔰.ϱ h_degree
  have h_card : 2 * (𝔰.ϱ + 2 * 𝔰.ϱ + 4 + 1) ≤ card 𝔰.κ := by
    simpa using show 2 * (𝔰.ϱ + 2 * 𝔰.ϱ + 4 + 1) ≤ 𝔰.k by omega
  rw [normDensity_indicator_eq_mul hF.psi_eq hΨ hβ, enorm_mul]
  gcongr
  · -- the integral of Gauss sums off `T`
    grw [enorm_integral_le_lintegral_enorm, setLIntegral_le_lintegral, ← h_zeta]
    exact lintegral_gauss_sum_le_idealZeta
      (le_two_of_pow_le_ofReal (idealZeta_intAdeles_pow_le 𝔰.ϱ h_degree)) h_card _
  · simpa only [one_mulVec, hδβ] using enorm_localDensity_le
      (P.isDisintegration_normFiberMeasure hF.two_le_card) conjTranspose_one hF.psi_add_star hΨ
        h_supp δβ

omit [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] ok in
/-- Let `t` be in `E`, read at `T` as `ratToPlaces T t`, and let `π = S.piNAt T` be the unit at `T`
with `π π̄ = N = S.N`. Then the index `lastEntrySphereIndex π t` of the sphere
`ω* ω = t t̄ / N - N`, divided by `P.skewUnit`, is the value at `T` of `β = (t t̄ - N²) / N`. -/
lemma skewUnit_inv_mul_lastEntrySphereIndex_piNAt (t : E) :
    P.skewUnit⁻¹.1 * lastEntrySphereIndex (S.piNAt T) (ratToPlaces T t) =
      evalPlaces T (((t * star t - S.N ^ 2) / S.N : E) : 𝔸f E) := by
  set π : (LocProd T)ˣ := S.piNAt T
  set β : E := (t * star t - S.N ^ 2) / S.N
  have hπ : π * star π.1 = S.N := piNAt_mul_star
  have h_rat : t * star t = S.N * (β + S.N) := by field [S.N_prime.ne_zero]
  have h_coe : (lastEntrySphereIndex π (ratToPlaces T t)).1 = P.skewUnit *
      ((π * star π)⁻¹.1 * ratToPlaces T t * star (ratToPlaces T t) - π * star π.1) := rfl
  rw [h_coe, Units.inv_mul_cancel_left, sub_eq_iff_eq_add, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
  simpa [hπ] using congrArg (ratToPlaces T) h_rat

/-- Let the inverse of the level `M = S.ideleM` be integral off `T`, and let `F` be a filling datum
at `T`: a large lattice datum of modulus `M` for the place structure `P`, whose character is that of
`S`. The space has the hyperbolic pairs `e_a, e*_a` (`a < ϱ`), a definite part `X₀` with basis `𝔰.κ`
and a vector `z`; `floorGroup 𝔰.ϱ` is the group of isometries that fix the hyperbolic pairs. Let
`γ₁`, `γ₂` be elements of this group over `E` with the same product `⟨z, γ z⟩`
(`S.frameProducts γ 𝔰.top 𝔰.top`) and the same `X₀`-part of `γ z`. Let `h_c` be the representative
of the double coset `c`, and let the left classes `c₁`, `c₂` be equal. If the translates
`h_c⁻¹ γ h_c'` (`S.translateByClassReps`) are integral off `T` and lie in one coset of
`F.congruenceSubgroup` at `T`, then `γ₁ = γ₂` and the right classes `c₁'`, `c₂'` are equal. -/
lemma IsFillingData.classes_eq_and_eq_of_inv_mul_mem_congruenceSubgroup (hF : S.IsFillingData T F)
    {c₁ c₂ c₁' c₂' : S.Classes} {γ₁ γ₂ : S.G E} (h_leftClass : c₁ = c₂)
    (hγ₁ : γ₁ ∈ floorGroup 𝔰.ϱ) (hγ₂ : γ₂ ∈ floorGroup 𝔰.ϱ)
    (h_tail : S.frameProducts γ₁ 𝔰.top 𝔰.top = S.frameProducts γ₂ 𝔰.top 𝔰.top)
    (h_col : ∀ l : 𝔰.κ, γ₁.val.val (𝔰.indexX₀ l) 𝔰.z = γ₂.val.val (𝔰.indexX₀ l) 𝔰.z)
    (h_off₁ : S.IsIntegralOff T (S.translateByClassReps c₁ c₁' γ₁))
    (h_off₂ : S.IsIntegralOff T (S.translateByClassReps c₂ c₂' γ₂))
    (h_coset : (S.toPlaces T (S.translateByClassReps c₁ c₁' γ₁))⁻¹ *
      S.toPlaces T (S.translateByClassReps c₂ c₂' γ₂) ∈ F.congruenceSubgroup) :
    c₁' = c₂' ∧ γ₁ = γ₂ := by
  -- `γ₁⁻¹` and `γ₂⁻¹` give the same point `FloorGroups.orbitPoint 𝔰.top`, so `γ₁⁻¹ γ₂` lies in
  -- `floorGroup 𝔰.n`; its `translateByClassReps` lies in `S.principalLevel`, which forces
  -- `c₁' = c₂'` and makes it unipotent, hence trivial.
  have same_z : FloorGroups.orbitPoint 𝔰.top γ₁⁻¹ = FloorGroups.orbitPoint 𝔰.top γ₂⁻¹ := by
    simpa [funext_iff, Unique.forall_iff, FloorGroups.orbitPoint,
      apply_eq_one_apply_of_mem_floorGroup hγ₁,
      apply_eq_one_apply_of_mem_floorGroup hγ₂, h_col, frameGram, splitGram, Matrix.mul_apply, middleGram,
      Nat.Prime.ne_zero] using h_tail
  have fixes : γ₁⁻¹ * γ₂ ∈ floorGroup 𝔰.n :=
    partialUnitriangularGroup_inf_floorGroup_last.le (inv_mul_mem_of_orbitPoint_eq hγ₁ hγ₂ same_z)
  have level : S.translateByClassReps c₁' c₂' (γ₁⁻¹ * γ₂) ∈ S.principalLevel := by
    have h_quotient : S.translateByClassReps c₁' c₂' (γ₁⁻¹ * γ₂) =
        (S.translateByClassReps c₁ c₁' γ₁)⁻¹ * S.translateByClassReps c₂ c₂' γ₂ := by
      simp [translateByClassReps, h_leftClass, mul_assoc]
    rw [h_quotient]
    exact hF.mem_principalLevel_iff.mpr ⟨mul_mem (inv_mem h_off₁) h_off₂, by simpa using h_coset⟩
  obtain ⟨hc', hU : γ₁⁻¹ * γ₂ ∈ besselU, -⟩ :=
    eq_and_mem_classUnipotent_of_besselS (mem_partialUnitriangularGroup_of_mem_floorGroup fixes)
      level
  exact ⟨hc', inv_mul_eq_one.mp <|
    eq_one_of_mem_floorGroup_inf ⟨fixes, (unipotentBelow_eq_besselU le_rfl).ge hU⟩ (by simp)⟩

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in
/-- Let `Z` be a group between the congruence group `F.congruenceSubgroup` and the integral
isometries, `R` a matrix and `ω p` finitely many heads. The fiber pairing
`F.fiberPairing Z (ω p) (ω q)` is the pairing of the orbital integrals `F.scaledOrbitalIntegral Z`
of two heads, integrated over `besselH`, the fixer of all basis vectors outside the definite part
`X₀`. On the top quadric the positive part of the real part of their sum against `R` agrees with a
function `Ψ ≥ 0` of compact support, invariant under small translations and under
`besselH ⊓ F.congruenceSubgroup`. -/
lemma IsFillingData.exists_step_sum_fiberPairing (hF : S.IsFillingData T F)
    (Z : F.IntermediateGroup) {J : Type} [Fintype J] (R : Matrix J J ℂ) (ω : J → ℕ → (LocProd T)ˣ) :
    ∃ Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0,
      HasCompactSupport Ψ ∧
      (∀ᶠ v : 𝔰.BesselIndex → LocProd T in 𝓝 0, ∀ x : 𝔰.BesselIndex → LocProd T, Ψ (x + v) = Ψ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → LocProd T,
        Ψ (k.val.val *ᵥ x) = Ψ x) ∧
      ∀ e ∈ lastVectorQuadric (S.latticeMiddle (LocProd T)),
        Ψ e = ENNReal.ofReal (∑ p : J, ∑ q : J, R p q * F.fiberPairing Z (ω p) (ω q) e).re := by
  choose Ψpair pair_supp pair_unif pair_inv pair_eq using
    fun p q : J ↦ exists_step_function_eqOn_fiberPairing Z (ω p) (ω q)
  refine ⟨fun e ↦ (∑ p, ∑ q, R p q * Ψpair p q e).re.toNNReal, ?_, ?_, fun k hk x ↦ ?_,
    fun e he ↦ ?_⟩
  · refine .intro (isCompact_iUnion fun p ↦ isCompact_iUnion fun q ↦ pair_supp p q) fun e he ↦ ?_
    simp only [mem_iUnion, not_exists] at he
    simp [fun p q ↦ image_eq_zero_of_notMem_tsupport (he p q)]
  · filter_upwards [eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ pair_unif p q] with v hv x
    simp only [hv]
  · simp only [pair_inv _ _ k hk]
  · simp only [pair_eq _ _ e he, ENNReal.ofReal]

/-- Let the inverse of the level `M = S.ideleM` be integral off `T`, and let `F` be a filling datum
at `T`. Let `Z` be a group between the congruence group `F.congruenceSubgroup` and the integral
isometries at `T`. The heads `a p` (`p : J`) are sequences in `Eˣ`, with Weyl elements
`w_p = weylElem 𝔰.ϱ (a p)` and entries below `ϱ` that are units off `T`; `F.headDensity` is a
product of powers of the moduli of these entries at `T`. Let `W = S.besselFn side` be the Bessel
function at the infinite places or its cut, as `side` says, and let `R` be the Gram matrix of the
tensors `ρ p • ∫ W(y) ⊗ W((w_p γ)⁻¹ y)^* dy` (`besselOrbitalIntegral`). Let `ρ p` times the head
density be the same number `w` for all `p`. Let the integral elements `n i` (`i : ι`) lie in `Z` at
`T` and have distinct reductions `s i`. Then the squared norms of
`∑ p, S.cosetAmplitude side c (s i) c' (w_p γ)`, times `w ^ 2`, the number of cosets of
`F.congruenceSubgroup` in `Z` and the squared volume of `F.congruenceSubgroup`, add up to at most
`F.headSumNormSq` at `g⁻¹`, where `g = S.toPlaces T (S.translateByClassReps c c' γ)` for
`γ ∈ floorGroup 𝔰.ϱ` whose translate is integral off `T`: the pairings of the orbital integrals
`F.scaledOrbitalIntegral` at `T` of two heads, summed against `R`. -/
lemma IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq [WeilData E]
    (hF : S.IsFillingData T F) {side : FullOrCut} {Z : F.IntermediateGroup}
    {ι J : Type} [Fintype ι] [Fintype J] {c c' : S.Classes} {γ : S.G E} (hγ : γ ∈ floorGroup 𝔰.ϱ)
    {n : ι → S.latticeStabilizer} (h_inj : (fun i : ι ↦ S.reduction (n i)).Injective)
    (hn : ∀ i : ι, S.toPlaces T (n i) ∈ Z.val) {a : J → ℕ → Eˣ} {ρ : J → ℝ} {w : ℝ}
    (h_weight : ∀ p : J,
      ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal = w)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ))
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T) :
    let R : Matrix J J ℂ := .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ))
    F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets *
        ∑ i : ι, ENNReal.ofReal (w ^ 2 * ‖∑ p : J, S.cosetAmplitude side c (S.reduction (n i)) c'
          (weylElem 𝔰.ϱ (a p) * γ)‖ ^ 2) ≤
      ENNReal.ofReal (F.headSumNormSq Z R (fun p : J ↦ Units.map (ratToPlaces T) ∘ a p)
        (S.toPlaces T (S.translateByClassReps c c' γ))⁻¹).re := by
  classical
  -- The entry `(b, A i b)` of the sum over the heads, with `A i b` the coset of `(n i)⁻¹ * b`, is,
  -- up to a constant, the squared norm of the class sum at the reduction of `n i`; these entries
  -- are distinct.
  intro R
  have h_coset (i : ι) (b : Z.Cosets) : ∃ b' : Z.Cosets,
      (S.toPlaces T (n i))⁻¹ * b.out.1 * b'.out.1⁻¹ ∈ F.congruenceSubgroup :=
    (Z.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq (mul_mem (inv_mem (hn i)) b.out.2)).imp
      fun b' hb' ↦ (hb' b').2 rfl
  choose A hA using h_coset
  let v (x : Z.Cosets × Z.Cosets) (p : J) : ℂ :=
    F.scaledOrbitalIntegral Z (Units.map (ratToPlaces T) ∘ a p)
    (S.toPlaces T (S.translateByClassReps c c' γ))⁻¹ x
  have h_nonneg (x : Z.Cosets × Z.Cosets) : 0 ≤ (star (v x) ⬝ᵥ R *ᵥ v x).re :=
    (Complex.nonneg_iff.1 (PosSemidef.dotProduct_mulVec_nonneg (posSemidef_gram ..) (v x))).1
  have h_entry (i : ι) (b : Z.Cosets) : .ofReal (star (v (b, A i b)) ⬝ᵥ R *ᵥ v (b, A i b)).re =
      F.groupMeasure F.congruenceSubgroup ^ 2 * .ofReal (w ^ 2 * ‖∑ p, S.cosetAmplitude side c
        (S.reduction (n i)) c' (weylElem 𝔰.ϱ (a p) * γ)‖ ^ 2) := by
    -- by unfolding, the tensor behind the entry is `w` times the mass of `K(M)` times the class sum
    have h_tensor : ∑ p, v (b, A i b) p • (ρ p • besselOrbitalIntegral volume
          (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
          (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ))) =
        w • F.groupMeasure.real F.congruenceSubgroup • ∑ p, S.cosetAmplitude side c
          (S.reduction (n i)) c' (weylElem 𝔰.ϱ (a p) * γ) := by
      simp only [v, smul_comm (M := ℂ) (N := ℝ),
        hF.scaledOrbitalIntegral_smul_eq_cosetAmplitude hγ (fun l ↦ (h_head _ l l.2).2)
          (isIntegralOff_weylElem_mul (h_head _) h_off) (hA i b),
        smul_smul (ρ _), h_weight, ← smul_sum]
    simp only [R, star_dotProduct_gram_mulVec, h_tensor]
    simp (disch := positivity) [norm_smul, ← Complex.ofReal_pow, mul_pow, Measure.real,
      ofReal_toReal (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)]
    ring
  have h_distinct : (fun θ : ι × Z.Cosets ↦ (θ.2, A θ.1 θ.2)).Injective := by
    rintro ⟨i, b⟩ ⟨k, _⟩ h_eq
    obtain ⟨rfl, hAb⟩ := Prod.mk.inj h_eq
    have h_red : S.reduction (n i) = S.reduction (n k) :=
      (hF.reduction_eq_iff ..).2 (by simpa [hAb] using div_mem (hA i b) (hA k b))
    rw [h_inj h_red]
  calc
    _ = ∑ θ : ι × Z.Cosets, .ofReal (star (v (θ.2, A θ.1 θ.2)) ⬝ᵥ R *ᵥ v (θ.2, A θ.1 θ.2)).re := by
      simp only [sum_prod_type, h_entry, sum_const, card_univ, nsmul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ x, .ofReal (star (v x) ⬝ᵥ R *ᵥ v x).re := by
      rw [← sum_image (f := fun x ↦ ENNReal.ofReal (star (v x) ⬝ᵥ R *ᵥ v x).re) h_distinct.injOn]
      exact sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      rw [PlaceData.headSumNormSq_eq_sum, Complex.re_sum, ofReal_sum_of_nonneg fun x _ ↦ h_nonneg x]

/-- The terms over one point `e`. Let the inverse of the level `M = S.ideleM` be integral off `T`,
and let `F` be a filling datum at `T`. Let `Z` be a group between the congruence group
`F.congruenceSubgroup` and the integral isometries at `T`. The heads `a p` (`p : J`) are sequences
in `Eˣ`, with Weyl elements `w_p = weylElem 𝔰.ϱ (a p)` and entries below `ϱ` that are units off `T`;
`F.headDensity` is a product of powers of the moduli of these entries at `T`. Let
`W = S.besselFn side` be the Bessel function at the infinite places or its cut, as `side` says. Let
the triples `(c' i, S.reduction (n i), γ i)`, `i : ι`, be distinct, with `γ i` rational and fixing
the `ϱ` hyperbolic pairs (`floorGroup 𝔰.ϱ`) and `n i` in `Z` at `T`. Let the translates
`h_c⁻¹ γ h_c'` by the class representatives be integral off `T` and send the last frame vector `z`
to `e` at `T` (`orbitPoint 𝔰.top g = g⁻¹ z`). Let the left class `c i`, the product `⟨z, γ i z⟩` and
the `X₀`-part of `γ i z` be the same for all `i`. Let `ρ p` times the head density be `w`. Let `R`
be positive semidefinite and, for every `i`, the Gram matrix of the tensors
`ρ p • ∫ W(y) ⊗ W((w_p γ i)⁻¹ y)^* dy`. Then the squared norms of the sums over `p` of
`S.cosetAmplitude` at `w_p γ i`, times `w ^ 2`, the `F.measureH`-mass and the squared
`F.groupMeasure`-mass of `F.congruenceSubgroup` and the number of its cosets in `Z`, add up to at
most the real part of `∑ p q, R p q * F.fiberPairing Z (ω p) (ω q) e`. Here `ω p` is `a p` read at
`T`, the fiber pairing is the pairing of the orbital integrals of two heads integrated over
`besselH`, and `S.cosetAmplitude side c s c' γ` is the sum of the amplitudes of the rational
`u γ u'⁻¹`, with `u`, `u'` unipotent, whose translate by the class representatives is integral with
reduction `s`. -/
lemma IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing [WeilData E]
    (hF : S.IsFillingData T F) {side : FullOrCut}
    {Z : F.IntermediateGroup} {ι J : Type} [Fintype ι] [Fintype J] {c c' : ι → S.Classes}
    {γ : ι → S.G E} {n : ι → S.latticeStabilizer}
    (h_inj : (fun i : ι ↦ (c' i, S.reduction (n i), γ i)).Injective)
    (h_leftClass : ∀ i k : ι, c i = c k)
    (hγ : ∀ i : ι, γ i ∈ floorGroup 𝔰.ϱ)
    (h_tail : ∀ i k : ι, S.frameProducts (γ i) 𝔰.top 𝔰.top = S.frameProducts (γ k) 𝔰.top 𝔰.top)
    (h_col : ∀ (i k : ι) (l : 𝔰.κ),
      (γ i).val.val (𝔰.indexX₀ l) 𝔰.z = (γ k).val.val (𝔰.indexX₀ l) 𝔰.z)
    (hn : ∀ i : ι, S.toPlaces T (n i) ∈ Z.val)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (γ i)))
    {e : 𝔰.BesselIndex → LocProd T}
    (he : ∀ i : ι, orbitPoint 𝔰.top (S.toPlaces T (S.translateByClassReps (c i) (c' i) (γ i)))⁻¹ =
      e)
    {a : J → ℕ → Eˣ} {R : Matrix J J ℂ} (R_psd : R.PosSemidef) {ρ : J → ℝ} {w : ℝ}
    (hR : ∀ i : ι, R = .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ i)))
    (h_weight : ∀ p : J, ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal = w)
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T) :
    let ω (p : J) : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ a p
    F.measureH F.congruenceSubgroup * (F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets) *
        ∑ i : ι, .ofReal (w ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
          (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2) ≤
      .ofReal (∑ p : J, ∑ q : J, R p q * F.fiberPairing Z (ω p) (ω q) e).re := by
  classical
  -- Group the classes by the pair of the right class and the rational element, and bound each
  -- group by `sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq`. Different pairs have positions in
  -- different cosets of `F.congruenceSubgroup`.
  intro ω
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · simp [Finset.univ_eq_empty (α := ι)]
  obtain ⟨c₀, rfl⟩ : ∃ c₀, c = fun _ ↦ c₀ := ⟨c i₀, funext (h_leftClass · i₀)⟩
  let pair (i : ι) : S.Classes × S.G E := (c' i, γ i)
  let pos (x : Set.range pair) : (S.latticeMiddle (LocProd T)).G :=
    (S.toPlaces T (S.translateByClassReps c₀ x.1.1 x.1.2))⁻¹
  have h_point (x : Set.range pair) :
      pos x ∈ floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (pos x) = e := by
    obtain ⟨_, i, rfl⟩ := x
    exact ⟨inv_mem (.map_mem_agreeWithOneOn _
      (translateByClassReps_mem_floorGroup (hγ i) c₀ (c' i))),
      he i⟩
  have h_sep (x x' : Set.range pair) (hK : pos x * (pos x')⁻¹ ∈ F.congruenceSubgroup) : x = x' := by
    obtain ⟨_, i, rfl⟩ := x
    obtain ⟨_, k, rfl⟩ := x'
    exact Subtype.ext (Prod.ext_iff.2 (hF.classes_eq_and_eq_of_inv_mul_mem_congruenceSubgroup rfl
      (hγ i) (hγ k)
      (h_tail i k) (h_col i k) (h_off i) (h_off k) (by simpa [pos, pair] using hK)))
  refine .trans ?_ (sum_headSumNormSq_le_fiberPairing Z R_psd ω h_point h_sep)
  rw [mul_assoc, ← Finset.sum_fiberwise univ (Set.rangeFactorization pair), mul_sum]
  gcongr with x
  obtain ⟨_, k, rfl⟩ := x
  have h_same (i : {i // pair i = pair k}) : c' i = c' k ∧ γ i = γ k := Prod.mk.inj i.2
  have h_inj_fiber : (fun i : {i // pair i = pair k} ↦ S.reduction (n i)).Injective :=
    fun i i' h ↦ Subtype.ext (h_inj (by simp [h_same i, h_same i', h]))
  rw [hR k]
  refine .trans (le_of_eq ?_) (hF.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq (hγ k)
    h_inj_fiber (fun i ↦ hn i) h_weight (h_off k) h_head)
  rw [sum_subtype (F := inferInstance) (p := (pair · = pair k)) _ (by simp [Subtype.ext_iff])]
  simp only [h_same, pair]

omit [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)]
  [IntegralPlace (LocProd T)] in
/-- The space has the hyperbolic pairs `e_a, e*_a` (`a < ϱ`), a definite part `X₀` with basis `𝔰.κ`
and a vector `z`; `floorGroup 𝔰.ϱ` is the group of isometries that fix the hyperbolic pairs. Let `γ`
be an element of this group over `E` with `⟨z, γ z⟩ = t`, and `x` the `X₀`-part of `γ z`, moved by
the inverse of the representative of the class `c`. Then at `T` the translate `h_c⁻¹ γ h_c'` sends
`z` to `vectorOfLastEntry S.piN t x = x - N⁻¹ t z`, written in the lattice basis. -/
lemma orbitPoint_toPlaces_translateByClassReps {c c' : S.Classes} {γ : S.G E}
    (hγ : γ ∈ floorGroup 𝔰.ϱ) {t : E} (h_tail : S.frameProducts γ 𝔰.top 𝔰.top = t) :
    orbitPoint 𝔰.top (S.toPlaces T (S.translateByClassReps c c' γ))⁻¹ =
      evalPlaces T ∘ vectorOfLastEntry S.piN (algebraMap E (𝔸f E) t)
        (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun l : 𝔰.κ ↦ γ.val.val (𝔰.indexX₀ l) 𝔰.z) := by
  rw [← h_tail, ← orbitPoint_top_translateByClassReps_inv hγ c c']
  have h_map : (S.toPlaces T (S.translateByClassReps c c' γ)).val.val =
      (S.translateByClassReps c c' γ).val.val.map (evalPlaces T) := rfl
  ext l
  simp [orbitPoint, h_map]

end Level

variable [WeilData E]

/-- Siegel's formula as an upper bound. Let `S` be admissible, with the inverse of the level
`M = S.ideleM` integral off `T`, let `N⁻¹` be integral off `T`, where `N = S.N`, and let `F` be a
filling datum at `T`: a large lattice datum of modulus `M` for the place structure `P`, whose
character is that of `S`. Let `Ψ ≥ 0` be a function of compact support on the vectors over the
product `LocProd T` of the completions at `T`, invariant under small translations and under the
elements of `F.congruenceSubgroup` that fix all basis vectors outside the definite part `X₀`
(`besselH`). Let `|t|_v > N` under all embeddings `Φ v` of the CM type. For a pair `z = (class, v)`
let `x` be the rational vector `v` of `X₀` moved by the inverse of the representative of the class.
If the pairs in a finite set `s` have `N (v* v) = t t̄ - N²` and `x` integral off `T`, then the
values of `Ψ` at `vectorOfLastEntry S.piN t x` (`x` minus `N⁻¹ t` times the last frame vector) add
up to at most the product of `1 + S.b⁻⁶`, the number of classes, `S.siegelConst = (π^k / ((k - 1)!
N^k))^f |disc E|^(1/4) (volÔ E)^k`, `(∏ v, (|t|_v² - N²)) ^ (k - 1)`, the inverse modulus of
`S.piNAt T` (a unit of norm `N`) and the integral of `Ψ ∘ vectorOfLastEntry` over the sphere
`y* y = (t t̄ - N²) / N`, for the fiber measure `P.normFiberMeasure` with index
`lastEntrySphereIndex`. Here `S.b` is the size parameter of `S`, `k` the rank of `X₀` and `f` the
number of infinite places. -/
theorem IsFillingData.siegel_sum_le_lintegral_sphere (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {Ψ : (𝔰.BesselIndex → LocProd T) → ℝ≥0}
    (Ψ_supp : HasCompactSupport Ψ)
    (Ψ_unif : ∀ᶠ v : 𝔰.BesselIndex → LocProd T in 𝓝 0,
      ∀ x : 𝔰.BesselIndex → LocProd T, Ψ (x + v) = Ψ x)
    (Ψ_inv : ∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → LocProd T,
      Ψ (k.val.val *ᵥ x) = Ψ x)
    {s : Finset (S.Classes × (𝔰.κ → E))} {t : E}
    (ht : ∀ v : InfinitePlace E, S.N ^ 2 < ‖Φ v t‖ ^ 2)
    (h_norm : ∀ z ∈ s, S.N * star z.2 ⬝ᵥ z.2 = t * star t - S.N ^ 2)
    (h_int : ∀ z ∈ s, ∀ i : 𝔰.κ,
      (z.1.out⁻¹.1.1 *ᵥ algebraMap E (𝔸f E) ∘ z.2) i ∈ integralOff T) :
    (∑ z ∈ s, Ψ (evalPlaces T ∘
        vectorOfLastEntry S.piN t (z.1.out⁻¹.1.1 *ᵥ algebraMap E (𝔸f E) ∘ z.2)) : ℝ≥0∞) ≤
      .ofReal ((1 + S.b⁻¹ ^ 6) * card S.Classes * S.siegelConst *
          (∏ v : InfinitePlace E, (‖Φ v t‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) *
        ((P.modulus (S.piNAt T))⁻¹ *
          ∫⁻ y : 𝔰.κ → LocProd T, Ψ (vectorOfLastEntry (S.piNAt T) (ratToPlaces T t) y)
          ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex (S.piNAt T) (ratToPlaces T t))) := by
  -- Apply `classSum_eq_mul_normDensity` at the norm `β = (t t̄ - N²) / N` to the test function `f`
  -- that is `Ψ` at `T` and the indicator of the integral vectors off `T`; bound the density by
  -- `enorm_normDensity_le_mul_lintegral_normFiberMeasure`.
  classical
  have hN₀ : 0 < S.N := S.N_prime.pos
  have h_rank : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
  set β : E := (t * star t - S.N ^ 2) / S.N
  set π : (LocProd T)ˣ := S.piNAt T
  let t' : LocProd T := evalPlaces T t
  have hβ : star β = β := by simp [β, field]
  have hβ_pos (v : InfinitePlace E) : 0 < (Φ v β).re := by simpa [β, mul_conj', sq, hN₀] using ht v
  have h_level : P.skewUnit⁻¹.1 * lastEntrySphereIndex π t' = evalPlaces T β :=
    skewUnit_inv_mul_lastEntrySphereIndex_piNAt t
  have Ψ_lc : IsLocallyConstant Ψ := isLocallyConstant_of_eventually_add Ψ_unif
  -- the integral vectors off `T` form a clopen set
  let L : OpenAddSubgroup (𝔰.κ → 𝔸f E) :=
    ⟨(intVectors (integralOff T) 𝔰.κ).toAddSubgroup, isOpen_intVectors (isOpen_integralOff T)⟩
  let f : LocallyConstant (𝔰.κ → 𝔸f E) ℝ≥0 :=
    .indicator ⟨fun y ↦ Ψ (vectorOfLastEntry π t' (evalPlaces T ∘ y)),
      Ψ_lc.comp_continuous (by fun_prop)⟩
      (isClopen L)
  let C : ℂ := (classSum stdRatPoints S.sourceLevel 1 * √√|NumberField.discr E| *
    ∏ v : InfinitePlace E, Real.pi ^ card 𝔰.κ / (card 𝔰.κ - 1).factorial *
      (Φ v β).re ^ (card 𝔰.κ - 1) : ℝ)
  obtain ⟨h_summable, (h_siegel : ((classSum stdRatPoints S.sourceLevel fun h : Gf E 𝔰.κ ↦
      ((∑' v : 𝔰.κ → E, if star v ⬝ᵥ v = β then f (h⁻¹.1.1 *ᵥ fun i ↦ (v i : 𝔸f E)) else 0 :
        ℝ≥0) : ℝ) : ℝ) : ℂ) = C * normDensity f β)⟩ :=
    classSum_eq_mul_normDensity (by lia) S.sourceLevel f
      (fun k hk ↦ hF.testFunction_mulVec Ψ_inv t hk)
      (hasCompactSupport_testFunction Ψ_supp π t') hβ hβ_pos
  set I : ℝ≥0∞ := ∫⁻ y, (Ψ (vectorOfLastEntry π (ratToPlaces T t) y) : ℝ≥0∞)
    ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π (ratToPlaces T t))
  calc
    _ ≤ ‖C * normDensity f β‖ₑ := by
      -- each pair `z ∈ s` has norm `β` and is integral off `T`, so it is a term of the class sum
      rw [← h_siegel]
      simp_rw [classSum_sourceLevel_eq_sum, ← NNReal.coe_sum, enorm_eq_nnnorm, nnnorm_real,
        nnnorm_eq, ofNNReal_finsetSum, ENNReal.coe_tsum (h_summable _)]
      grw [← ENNReal.tsum_prod.trans (tsum_fintype _), ← ENNReal.sum_le_tsum s]
      gcongr with z hz
      have h_norm_eq : star z.2 ⬝ᵥ z.2 = β := by simp [β, ← h_norm z hz, Nat.Prime.ne_zero]
      grw [ite_eq_left h_norm_eq, ← vectorOfLastEntry_evalPlaces]
      exact (ite_eq_left (h_int z hz)).ge
    _ ≤ ‖C‖ₑ * (.ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k * I) := by
      rw [enorm_mul]
      gcongr
      exact hF.enorm_normDensity_le_mul_lintegral_normFiberMeasure
        (Ψ_lc.continuous.comp isClosedEmbedding_vectorOfLastEntry.continuous)
        (Ψ_supp.comp_isClosedEmbedding isClosedEmbedding_vectorOfLastEntry)
        (by rw [star_algebraMap_finAdele, hβ]) h_level
    _ = ‖C‖ₑ * (.ofReal (1 + S.b⁻¹ ^ 6) * volÔ E ^ 𝔰.k) * P.modulus π * ((P.modulus π)⁻¹ * I) := by
      rw [mul_assoc _ (P.modulus π), ENNReal.mul_inv_cancel_left (by simp) (by simp), ← mul_assoc]
    _ = _ := by rw [siegel_constant_eq hT_N piNAt_mul_star hβ_pos (C := C) rfl]

omit [WeilData E] [S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] in
/-- If the lattice basis and the translate `h_c⁻¹ γ h_c'` (`S.translateByClassReps`) of a rational
element `γ` of `floorGroup 𝔰.ϱ` are integral off `T`, then so is the `X₀`-part of the column of `γ`
at `z`, moved by the inverse of the representative of `c`. -/
lemma x₀Part_mem_integralOff (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    [_P : IntegralPlace (LocProd T)] {c c' : S.Classes} {γ : S.G E} (hγ : γ ∈ floorGroup 𝔰.ϱ)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ)) (i : 𝔰.κ) :
    (c.out⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ fun l : 𝔰.κ ↦ γ.val.val (𝔰.indexX₀ l) 𝔰.z) i ∈
      integralOff T := by
  have column : orbitPoint 𝔰.top (S.translateByClassReps c c' γ)⁻¹ ∈
      intVectors (integralOff T) 𝔰.BesselIndex :=
    fun l ↦ by simpa [orbitPoint] using h_off.isIntMatrix l 𝔰.z
  rw [orbitPoint_top_translateByClassReps_inv hγ] at column
  exact (mulVec_mem_intVectors_iff (inv_mem hT_basis)).1 column (𝔰.indexX₀ i)

/-- Siegel's step, for one last entry `t`. Let `S` be admissible, with the inverse of the level
`M = S.ideleM` integral off `T`, let `N⁻¹` and the lattice basis be integral off `T`, and let `F` be
a filling datum at `T`. Let `Z` be a group between the congruence group `F.congruenceSubgroup` and
the integral isometries at `T`. The heads `a p` (`p : J`) are sequences in `Eˣ`, with Weyl elements
`w_p = weylElem 𝔰.ϱ (a p)` and entries below `ϱ` that are units off `T`; `F.headDensity` is a
product of powers of the moduli of these entries at `T`. Let `W = S.besselFn side` be the Bessel
function at the infinite places or its cut, as `side` says. Let the terms
`(c i, c' i, S.reduction (n i), γ i)`, `i : j`, be distinct, with `γ i` rational, fixing the `ϱ`
hyperbolic pairs (`floorGroup 𝔰.ϱ`) and with `⟨z, γ i z⟩ = t`, translates by the class
representatives integral off `T` and `n i` in `Z` at `T`; there is at least one term, `i₀`. Let
`N < ‖t‖` at all infinite places, and let the heads have entry `t` at `ϱ`. Assume that `R` is, for
every `i`, the Gram matrix of the tensors `ρ p • ∫ W(y) ⊗ W((w_p γ i)⁻¹ y)^* dy`
(`besselOrbitalIntegral`), and that `ρ p` times the head density is `r * √G`, where
`G = (∏ v, (‖t‖_v² - N²)) ^ (k - 1)`. Then the squared norms of the sums over `p` of
`S.cosetAmplitude` at `w_p γ i`, times `r ^ 2`, add up to at most
`(1 + S.b⁻⁶) * S.scaledSiegelConst` times the real part of
`∑ p q, R p q * F.lastEntryDensity / Z.massRatio`. -/
theorem IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {side : FullOrCut} {Z : F.IntermediateGroup}
    {j J : Type} [Fintype j] [Fintype J] {c c' : j → S.Classes} {γ : j → S.G E}
    {n : j → S.latticeStabilizer} {t : Eˣ}
    (h_inj : (fun i : j ↦ (c i, c' i, S.reduction (n i), γ i)).Injective)
    (hγ : ∀ i : j, γ i ∈ floorGroup 𝔰.ϱ) (h_tail : ∀ i : j, S.frameProducts (γ i) 𝔰.top 𝔰.top = t)
    (ht : ∀ v : InfinitePlace E, S.N ^ 2 < ‖Φ v (t : E)‖ ^ 2)
    (hn : ∀ i : j, S.toPlaces T (n i) ∈ Z.val)
    (h_off : ∀ i : j, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (γ i))) (i₀ : j)
    {a : J → ℕ → Eˣ} (h_last : ∀ p : J, a p 𝔰.ϱ = t)
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T)
    {R : Matrix J J ℂ} {ρ : J → ℝ} {r : ℝ}
    (hR : ∀ i : j, R = .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ i)))
    (h_weight : ∀ p : J, ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal =
      r * √((∏ v : InfinitePlace E, (‖Φ v (t : E)‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1))) :
    ∑ i : j, r ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
        (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * (∑ p : J, ∑ q : J, R p q *
        (F.lastEntryDensity (S.piNAt T) Z (Units.map (ratToPlaces T) ∘ a p)
          (Units.map (ratToPlaces T) ∘ a q) / Z.massRatio.toReal)).re := by
  classical
  -- Group the classes by the point `g i` of Siegel's sum (the class and the `X₀`-part of `γ i z`).
  -- Over one point they are bounded by the value of a step function `Ψ`; Siegel's formula sums
  -- over the points, and the integral of `Ψ` over the sphere of `t`, divided by the modulus of
  -- `S.piNAt T`, is the real part of the sum `Q` of densities.
  let ω (p : J) : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ a p
  let y (i : j) : ℝ := r ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
    (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2
  set G : ℝ := (∏ v : InfinitePlace E, (‖Φ v t.1‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)
  let g (i : j) : S.Classes × (𝔰.κ → E) := (c i, fun l ↦ (γ i).1.1 (𝔰.indexX₀ l) 𝔰.z)
  let x (z : S.Classes × (𝔰.κ → E)) : 𝔰.κ → 𝔸f E := z.1.out⁻¹.1.1 *ᵥ algebraMap E (𝔸f E) ∘ z.2
  let Q : ℂ := ∑ p, ∑ q, R p q * F.lastEntryDensity (S.piNAt T) Z (ω p) (ω q)
  have R_psd : R.PosSemidef := by simpa only [hR i₀] using posSemidef_gram ℂ _
  have G_pos : 0 < G := by simp [G, ht, prod_pos]
  -- The translate of a term by the class representatives moves `z` to the vector with last entry
  -- `t` over `g i`, which has norm `(t t̄ - N²) / N` and is integral off `T`.
  have norm_eq (i : j) : S.N * star (g i).2 ⬝ᵥ (g i).2 = t.1 * star t.1 - S.N ^ 2 := by
    rw [← h_tail i]
    exact mul_star_dotProduct_eq_last_frameProducts (hγ i)
  have x_int (i : j) : ∀ l : 𝔰.κ, x (g i) l ∈ integralOff T :=
    x₀Part_mem_integralOff hT_basis (hγ i) (h_off i)
  have point_eq (i : j) : orbitPoint 𝔰.top
    (S.toPlaces T (S.translateByClassReps (c i) (c' i) (γ i)))⁻¹ =
      evalPlaces T ∘ vectorOfLastEntry S.piN t.1 (x (g i)) :=
    orbitPoint_toPlaces_translateByClassReps (hγ i) (h_tail i)
  -- Extend the real part of the sum of the fiber pairings against `R` to a step function `Ψ`; its
  -- value at a point bounds the classes there.
  obtain ⟨Ψ, Ψ_supp, Ψ_unif, Ψ_inv, Ψ_eq : ∀ e ∈ lastVectorQuadric (S.latticeMiddle (LocProd T)),
      Ψ e = ENNReal.ofReal (∑ p, ∑ q, R p q * F.fiberPairing Z (ω p) (ω q) e).re⟩ :=
    hF.exists_step_sum_fiberPairing Z R ω
  obtain ⟨D, hD : 0 < D, h_const : S.scaledSiegelConst = D * card S.Classes * S.siegelConst,
      h_unit : Z.massRatio ≤ F.measureH F.congruenceSubgroup *
        (F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets) * .ofReal D⟩ :=
    hF.exists_scaledSiegelConst_eq_and_massRatio_le Z
  have le_Ψ (k₀ : j) :
      .ofReal G * (Z.massRatio / .ofReal D) * ∑ k with g k = g k₀, .ofReal (y k) ≤
        (Ψ (evalPlaces T ∘ vectorOfLastEntry S.piN t.1 (x (g k₀))) : ℝ≥0∞) := by
    have same (k k' : {k // g k = g k₀}) :
        c k = c k' ∧ (g k).2 = (g k').2 := Prod.mk.inj (k.2.trans k'.2.symm)
    have point_mem : evalPlaces T ∘ vectorOfLastEntry S.piN t.1 (x (g k₀)) ∈
        lastVectorQuadric (S.latticeMiddle (LocProd T)) := by
      rw [← point_eq]
      exact orbitPoint_mem_lastVectorQuadric (inv_mem (.map_mem_agreeWithOneOn _
        (translateByClassReps_mem_floorGroup (hγ k₀) (c k₀) (c' k₀))))
    have h_scale (k : j) : ENNReal.ofReal G * .ofReal (y k) =
        .ofReal ((r * √G) ^ 2 * ‖∑ p, S.cosetAmplitude side (c k) (S.reduction (n k)) (c' k)
          (weylElem 𝔰.ϱ (a p) * γ k)‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul G_pos.le, mul_pow, Real.sq_sqrt G_pos.le, mul_left_comm, mul_assoc]
    suffices h_over : F.measureH F.congruenceSubgroup *
      (F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets) *
        ∑ k : {k // g k = g k₀}, ENNReal.ofReal G * .ofReal (y k) ≤
          Ψ (evalPlaces T ∘ vectorOfLastEntry S.piN t.1 (x (g k₀))) by
      grw [div_le_of_le_mul h_unit, mul_comm (ENNReal.ofReal G), mul_assoc _ (ENNReal.ofReal G),
        mul_sum, sum_subtype (F := inferInstance) (p := fun k ↦ g k = g k₀) _ mem_filter_univ,
        h_over]
    simp only [h_scale, Ψ_eq _ point_mem]
    exact hF.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing (ι := {k // g k = g k₀})
      (fun k k' h ↦ Subtype.ext (h_inj (Prod.ext (same k k').1 h))) (fun k k' ↦ (same k k').1)
      (fun k ↦ hγ k) (fun k k' ↦ by simp only [h_tail])
      (fun k k' ↦ congrFun (same k k').2) (fun k ↦ hn k) (fun k ↦ h_off k)
      (fun k ↦ by rw [point_eq, k.2]) R_psd (fun k ↦ hR k) h_weight h_head
  -- Siegel's formula sums over the points; the normalized integral over the sphere is `Q.re`.
  obtain ⟨⟨re_nonneg : 0 ≤ Q.re, -⟩, h_sphere⟩ :=
    sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral Z piNAt_mul_star
    R_psd ω (t := t.map (ratToPlaces T)) fun p ↦ by simp [ω, h_last]
  have h_total : .ofReal G * (Z.massRatio / .ofReal D) * ∑ k, .ofReal (y k) ≤
      .ofReal ((1 + S.b⁻¹ ^ 6) * card S.Classes * S.siegelConst * G) * ENNReal.ofReal Q.re := by
    calc
      _ ≤ ∑ z ∈ univ.image g, (Ψ (evalPlaces T ∘ vectorOfLastEntry S.piN t.1 (x z)) : ℝ≥0∞) := by
        rw [← sum_fiberwise_of_maps_to fun k _ ↦ mem_image_of_mem g (mem_univ k), mul_sum]
        exact sum_le_sum (forall_mem_image.2 fun k _ ↦ le_Ψ k)
      _ ≤ _ := hF.siegel_sum_le_lintegral_sphere hT_N Ψ_supp Ψ_unif Ψ_inv ht
        (forall_mem_image.2 fun k _ ↦ norm_eq k)
        (forall_mem_image.2 fun k _ ↦ x_int k)
      _ = _ := by
        -- almost every point of the sphere lies on the top quadric, where `Ψ_eq` gives `Ψ`
        rw [h_sphere, lintegral_congr_ae
          ((P.ae_vectorOfLastEntry_mem_lastVectorQuadric piNAt_mul_star hF.two_le_card _).mono
            fun _ ↦ Ψ_eq _)]
        rfl
  -- pass to real numbers and cancel the constants
  have unit_pos : 0 < Z.massRatio.toReal := (massRatio_ne_zero_and_ne_top Z).elim toReal_pos
  have h_real : G * (Z.massRatio.toReal / D) * ∑ i, y i ≤
      (1 + S.b⁻¹ ^ 6) * card S.Classes * S.siegelConst * G * Q.re := by
    simpa (disch := finiteness) only [toReal_sum, toReal_mul, toReal_ofReal, toReal_div,
      siegelConst] using toReal_mono (by finiteness) h_total
  have h_re : (∑ p, ∑ q, R p q *
      (F.lastEntryDensity (S.piNAt T) Z (ω p) (ω q) / Z.massRatio.toReal)).re =
        Q.re / Z.massRatio.toReal := by
    simp [Q, ← mul_div_assoc, ← Finset.sum_div]
  refine le_of_mul_le_mul_left (h_real.trans_eq ?_) (by positivity)
  rw [h_re, h_const]
  field

end New.Filling

end GrhPort4

-- New.Spanning.MainTerm.FiniteSieveSystem
section GrhPort5

/-!
# The sieve system at the finite places

The finite half of the input of the sieve `New.Filling.sieve`.

* `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem`: read the completions at a finite
  set `T` of places as one ring `LocProd T`. There is a subgroup `Z` of the unitary group over it
  that contains the components at `T` of the integral elements fixing given vectors at a set `Sg` of
  chosen places, and for which the forms `New.Floors.PlaceData.floorForm` and the density
  `New.Floors.PlaceData.lastEntryDensity`, divided by `Z.massRatio`, satisfy `New.SieveSystem`.

The subgroup is that of `New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le`,
which bounds the form of floor `0`: it saves the power `b ^ (6 * 𝔰.k)` of the base `b` of the
filling for each place in a given set `Sg` of chosen places.

Notions from other files:
* `New.Filling.IsAdmissible`: the standing hypotheses on the level and the sizes of a filling `S`.
* `New.Filling.IsFillingData`: `F` is a large lattice datum over `LocProd T`, its modulus
  `g = F.levelUnit` is the component at `T` of `S.ideleM` (the product `S.M` of the two level primes
  as a finite idele), and the character is that of `S` at `T`.
* `New.Floors.PlaceData.massIntegral`: `ϰ(Z) = ∫ |∫_Z phase(y x y⁻¹) dy| ^ 2 dx`.
* `New.Floors.PlaceData.IntermediateGroup.massRatio`: `vol(Z) vol(K(g)) / unipotentMass ^ 2`, where
  `vol` is `New.Floors.PlaceData.groupMeasure` and `Z` lies between `K(g)` and the integral points.
* `New.SieveSystem`: the recursion, positivity, continuity and bounds that the sieve asks of a
  family of forms at a place.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open Finset ComplexOrder MeasureTheory Floors ENNReal PlaceData IntegralPlace.IsLargeLatticeData

/-- Let `S` be admissible filling data over the CM field `E`. Let `b = S.b` be the real number in
whose powers sizes are measured, `M = S.M` the product of the two level primes, `f = numInfPlaces E`
the number of infinite places, and `n = 𝔰.n = ϱ + 1` with `ϱ` the number of hyperbolic planes. Then
`(2 (M ^ f) ^ 2) ^ (n ^ 6) ≤ b ^ (n ^ 9 * f)`. -/
lemma two_mul_M_pow_sq_pow_le {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
    (S : Filling E 𝔰) [S.IsAdmissible] :
    (2 * ((S.M : ℝ) ^ numInfPlaces E) ^ 2) ^ 𝔰.n ^ 6 ≤ S.b ^ (𝔰.n ^ 9 * numInfPlaces E) := by
  have one_le_b : 1 ≤ S.b := S.one_le_b
  have exponent_le : 46 * numInfPlaces E + 1 ≤ 𝔰.n ^ 3 * numInfPlaces E := by
    grw [Shape.n, ← S.ten_pow_five_le_varrho]
    grind [S.k_le_f, S.pow_chain]
  calc
    _ ≤ (S.b * ((S.b ^ 23) ^ numInfPlaces E) ^ 2) ^ 𝔰.n ^ 6 := by
      grw [S.M_le_b_pow, show 2 ≤ S.b by linarith [S.thousand_le_b]]
    _ = S.b ^ ((46 * numInfPlaces E + 1) * 𝔰.n ^ 6) := by ring
    _ ≤ S.b ^ (𝔰.n ^ 3 * numInfPlaces E * 𝔰.n ^ 6) := by gcongr
    _ = S.b ^ (𝔰.n ^ 9 * numInfPlaces E) := by ring

/-- Let `S` be admissible filling data, `T` a conjugation-stable finite set of finite places, and
`F` a filling datum at `T`: measures and a modulus `g` for the unitary group `G` of the hermitian
form of `S` over the product `LocProd T` of the completions. Let `K` be the group of integral points
of `G`, `K(g) = F.congruenceSubgroup` its principal congruence subgroup and `vol = F.groupMeasure`
the Haar measure. Then `F.massIntegral K = ∫_G |∫_K χ(y x y⁻¹) dy| ^ 2 dx`, with
`χ = phase F.levelUnit` the generic character of the unipotent group `U` extended to `U K(g)` and by
zero, is at most `vol(K) vol(K(g)) (1 + b⁻¹ ^ 6)`, where `b = S.b` is the size parameter of `S`. -/
lemma IsFillingData.massIntegral_full_le {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
    {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) :
    let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
    F.massIntegral K ≤
      F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * .ofReal (1 + S.b⁻¹ ^ 6) := by
  intro K
  obtain ⟨-, h_box : F.boxSet = K, -⟩ := hF.volume_le_and_boxSet_closePairs_positions_eq
  -- `h_rank`: the side condition `t + 2 * 10 ^ 9 * n ^ 4 ≤ k` of
  -- `massIntegral_le_main_add_error` at `t = n`, from `S.pow_chain` by a short chain.
  have h_rank : 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
    obtain ⟨h_pow_four, h_pow_six, h_pow_seven⟩ := S.pow_chain
    have h_n_le : 𝔰.n ≤ 𝔰.n ^ 6 := Nat.le_self_pow (n := 6) (by norm_num) 𝔰.n
    have h_two : 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 10 ^ 10 * 𝔰.n ^ 4 :=
      Nat.mul_le_mul_right (𝔰.n ^ 4) (by norm_num)
    omega
  -- `massIntegral_le_main_add_error` for `Z = K` and `Q = 2`
  have h_main_term : F.massIntegral K ≤
      F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure K + 2⁻¹ ^ 𝔰.n) :=
    massIntegral_le_main_add_error ⟨K, P.unitaryLevel_le_unitaryLevel_one, le_rfl⟩ le_rfl
      modulus_le_half h_rank
  grw [h_main_term, ← half_pow_le_inv_pow_six]
  gcongr
  calc F.groupMeasure K + 2⁻¹ ^ 𝔰.n
      ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n) + 2⁻¹ ^ 𝔰.n := by grw [← h_box, hF.groupMeasure_boxSet_le]
    _ = .ofReal (1 + 2⁻¹ ^ 𝔰.ϱ) := by
      simp [ofReal_add, pow_succ, add_assoc, ← mul_add, inv_two_add_inv_two, -inv_pow]

/-- Let `Z` be a group between the congruence subgroup of the place datum `F` and the integral
points, and let `c = Z.massRatio` be its normalising constant in `ℝ≥0∞`. A bound `‖x‖ₑ ≤ c * D` with
`D` finite gives `‖x / c.toReal‖ ≤ D.toReal`. -/
lemma norm_div_massRatio_le {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
    {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (Z : F.IntermediateGroup) {x : ℂ} {D : ℝ≥0∞} (hD : D ≠ ∞)
    (h_le : ‖x‖ₑ ≤ Z.massRatio * D) : ‖x / Z.massRatio.toReal‖ ≤ D.toReal := by
  simpa using toReal_mono hD (div_le_of_le_mul' h_le : ‖x‖ₑ / Z.massRatio ≤ D)

/-- Let `F` be a filling datum with modulus `g = F.levelUnit` on the unitary group over `LocProd T`,
the product of the completions at `T`, with integers `O`; let both level primes be units off `T`.
Let `Z` lie between `K(g)` and the integral points, `j ≤ ϱ`, let `p`, `q` be sequences of units and
`ξ` a unit. Let the weight `ω` be either `x ↦ P.ψ (ξ * G x j j)`, with `P.ψ` the additive character
of the place and `G x` the matrix of products of the frame with its image under `x`, or the constant
`1` with `j = i + 1` and `ξ = g⁻¹ * ((p i)⁻¹ - (q i)⁻¹)`. Take the orbital integral
`F.floorForm j p q` of floor `j` of `Z.besselVector` and divide it by `Z.massRatio = vol(Z)
vol(K(g)) / F.unipotentMass ^ 2`. The norm is at most `S.frequencyDecay T ξ = [O : ξ O] ^ ((k -
n⁷) / 2) / [O : O ∩ ξ⁻¹ O] ^ 3 * b ^ (n⁹ f)` times the weights `finHeadWeight (n ^ 6) j` of `p` and
`q`; that of `p` is the product over `l < j` of `[O : D O] ^ (n⁶ / 2)` for `D = p 0 * ⋯ * p l`, and
`0` if some `D` is not integral. Here `n = 𝔰.n = ϱ + 1`, `k = 𝔰.k`, `b = S.b`, `f` is the number of
infinite places, and `[O : ξ O]` is the generalised index `genIndex ξ`. -/
lemma IsFillingData.norm_floorForm_div_massRatio_le {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] (Z : F.IntermediateGroup)
    {j : ℕ} {p q : ℕ → (LocProd T)ˣ}
    {ξ : LocProd T} {ω : (S.latticeMiddle (LocProd T)).G → ℂ} (hj : j ≤ 𝔰.ϱ) (hξ : IsUnit ξ)
    (hω : (ω = fun x : (S.latticeMiddle (LocProd T)).G ↦
        P.ψ (ξ * ((S.latticeMiddle (LocProd T)).frameGram x.1.1).diag ⟨j, by lia⟩)) ∨
      ∃ i : ℕ, j = i + 1 ∧ ω = 1 ∧ ξ = F.levelUnit⁻¹.1 * ((p i)⁻¹.1 - (q i)⁻¹.1)) :
    ‖F.floorForm j p q Z.besselVector ω / Z.massRatio.toReal‖ ≤
      S.frequencyDecay T ξ * (finHeadWeight (𝔰.n ^ 6) j p * finHeadWeight (𝔰.n ^ 6) j q) := by
  obtain ⟨pow_four_le, half_pow_le_inv_pow_six, pow_seven_le⟩ : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧
    3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k := S.pow_chain
  have h_bound : ‖F.floorForm j p q Z.besselVector ω‖ₑ ≤ Z.massRatio *
      (.ofReal √(genIndex ξ) ^ (𝔰.k - 𝔰.n ^ 7) * (denomIndex P.integers ξ : ℝ≥0∞)⁻¹ ^ 6 *
        (2 / P.modulus F.levelUnit) ^ 𝔰.n ^ 6 *
          .ofReal (finHeadWeight (𝔰.n ^ 6) j p * finHeadWeight (𝔰.n ^ 6) j q)) :=
    enorm_floorForm_le (ξ := hξ.unit) Z (𝔰.k - 𝔰.n ^ 7) hj (by omega) pow_four_le hω
  -- `frequencyDecay` keeps only the third power of the index of the denominator
  have h_cube : (denomIndex P.integers ξ : ℝ≥0∞)⁻¹ ^ 6 ≤ (denomIndex P.integers ξ : ℝ≥0∞)⁻¹ ^ 3 :=
    pow_le_pow_right_of_le_one' (by simp [Nat.one_le_iff_ne_zero, denomIndex_ne_zero]) (by norm_num)
  grw [h_cube] at h_bound
  grw [norm_div_massRatio_le Z (by simp [denomIndex_ne_zero, mul_eq_top, div_eq_top]) h_bound]
  -- the factors agree one by one, except the power of `2 / modulus F.levelUnit = 2 (S.M ^ f) ^ 2`
  -- (`modulus_levelUnit`), which is bounded by `two_mul_M_pow_sq_pow_le`
  simp (disch := positivity) [-Nat.cast_mul, modulus_levelUnit, frequencyDecay, finHeadWeight,
    -map_prod]
  gcongr _ * ?_ * _
  exact S.two_mul_M_pow_sq_pow_le

/-- Let `F` be a filling datum with modulus `g` on the unitary group `G` over the completions at
`T`, and let `Z` lie between the congruence subgroup `K(g)` and the integral points. Take the
orbital integral `F.floorForm 0` of `Z.besselVector`, the vector of the translates of the generic
character `χ = phase F.levelUnit` by the cosets of `K(g)` in `Z`. Its norm times the square of
`F.unipotentMass` is at most `F.massIntegral Z = ∫_G |∫_Z χ(y x y⁻¹) dy| ^ 2 dx`. -/
lemma IsFillingData.enorm_floorForm_zero_mul_le {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) (p q : ℕ → (LocProd T)ˣ) :
    ‖F.floorForm 0 p q Z.besselVector 1‖ₑ * F.unipotentMass ^ 2 ≤ F.massIntegral Z := by
  -- Both sides are integrals of `|k₀|²`, up to the factor `F.unipotentMass ^ 2`.
  let k₀ (z : (S.latticeMiddle (LocProd T)).G) : ℂ :=
    F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 z
  have h_form : ‖F.floorForm 0 p q Z.besselVector 1‖ₑ ≤ ∫⁻ z, ‖k₀ z‖ₑ ^ 2 ∂F.groupMeasure := by
    rw [floorForm_zero_eq_integral hF.gauge (isCut_besselVector Z), ← integral_complex_ofReal]
    exact (enorm_integral_le_lintegral_enorm _).trans_eq (by simp [k₀, ← ofReal_norm])
  have h_floorZeroForm_eq :
      F.massIntegral Z = ∫⁻ z, ‖k₀ z‖ₑ ^ 2 * F.unipotentMass ^ 2 ∂F.groupMeasure := by
    simp only [massIntegral, enorm_integral_extendedBesselChar_eq_enorm_mul, mul_pow, k₀]
  grw [h_form, h_floorZeroForm_eq, lintegral_mul_const_le]

/-- Let `F` be a filling datum with modulus `g` on the unitary group `G` over the completions at
`T`, `K` the integral points, `vol = F.groupMeasure` the Haar measure, and `K(g) ≤ Z ≤ K`. Write
`ϰ(Z) = F.massIntegral Z = ∫_G |∫_Z χ(y x y⁻¹) dy| ^ 2 dx` with `χ = phase F.levelUnit` the generic
character, `b = S.b` for the size parameter and `k = 𝔰.k` for the rank of the definite summand. If
`ϰ(Z) vol(K) (b ^ (6 k)) ^ s ≤ ϰ(K) vol(Z)` for a natural number `s`, then the orbital integral
`F.floorForm 0` of `Z.besselVector`, divided by `Z.massRatio = vol(Z) vol(K(g)) / F.unipotentMass ^
2`, has norm at most `(1 + b⁻¹ ^ 6) / (b ^ (6 k)) ^ s`. -/
lemma IsFillingData.norm_floorForm_zero_div_massRatio_le {E : Type} {𝔰 : Shape} [Field E]
    [CMType E] [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)}
    [T.StarStable] {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) (s : ℕ)
    (h_floorZeroForm_le : let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
      F.massIntegral Z * F.groupMeasure K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ s ≤
        F.massIntegral K * F.groupMeasure Z)
    (p q : ℕ → (LocProd T)ˣ) :
    ‖F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal‖ ≤
      (1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ s := by
  let K := unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let vol : Measure (S.latticeMiddle (LocProd T)).G := F.groupMeasure
  have one_le_b : 1 ≤ S.b := S.one_le_b
  have h_cleared : ‖F.floorForm 0 p q Z.besselVector 1‖ₑ * F.unipotentMass ^ 2 *
        .ofReal (S.b ^ (6 * 𝔰.k)) ^ s * vol K ≤
      vol Z * vol F.congruenceSubgroup * .ofReal (1 + S.b⁻¹ ^ 6) * vol K := calc
    _ ≤ F.massIntegral Z * vol K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ s := by
      grw [hF.enorm_floorForm_zero_mul_le, mul_right_comm]
    _ ≤ F.massIntegral K * vol Z := h_floorZeroForm_le
    _ ≤ vol K * vol F.congruenceSubgroup * .ofReal (1 + S.b⁻¹ ^ 6) * vol Z :=
      mul_le_mul_left hF.massIntegral_full_le _
    _ = vol Z * vol F.congruenceSubgroup * .ofReal (1 + S.b⁻¹ ^ 6) * vol K := by ring
  refine (norm_div_massRatio_le Z ofReal_ne_top ?_).trans_eq (toReal_ofReal (by positivity))
  -- clear the denominators and multiply by `vol K`, which is finite and nonzero
  rwa [ofReal_div_of_pos (by positivity), IntermediateGroup.massRatio,
    ← ENNReal.mul_div_mul_comm (by simp) (by simp),
    ENNReal.le_div_iff_mul_le (by simp; left; positivity) (by simp [mul_eq_top]),
    ← ENNReal.mul_le_mul_iff_left (P.unitaryLevel_open_compact.1.measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top le_rfl : vol K ≠ ∞), ← mul_assoc, ofReal_pow (by positivity)]

/-- Let `S` be admissible and `F` a filling datum (a large lattice datum on the unitary group over
the completions at `T`, whose modulus `g` is the component of `S.ideleM`, the product of the two
level primes of `S`), and let `S.ideleM⁻¹` be integral off `T`. Let `Sg` be a set of chosen places
above the first level prime, and for each such place `w` let `d w` be a nonzero vector of the span
of the frame modulo `w` or its conjugate. There is a subgroup `Z` between the congruence subgroup
`K(g)` and the integral points such that (a) `Z` contains the component at `T` of each integral
adelic element whose reduction lies in `S.fixer Sg d`, that is, fixes `d w` for all `w ∈ Sg`; (b)
the orbital integral `F.floorForm 0` of `Z.besselVector` (the translates of the generic character by
the cosets of `K(g)` in `Z`), divided by `Z.massRatio = vol(Z) vol(K(g)) / F.unipotentMass ^ 2`, is
a real number between `0` and `(1 + b⁻¹ ^ 6) / (b ^ (6 k)) ^ #Sg`, where `b = S.b` is the size
parameter and `k = 𝔰.k` the rank of the definite summand. -/
theorem IsFillingData.exists_intermediateGroup_norm_floorForm_div_le {E : Type} {𝔰 : Shape}
    [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Sg : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] :
    ∃ Z : F.IntermediateGroup,
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      ∀ p q : ℕ → (LocProd T)ˣ,
        0 ≤ F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal ∧
        ‖F.floorForm 0 p q Z.besselVector 1 / Z.massRatio.toReal‖ ≤
          (1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg := by
  obtain ⟨Z, h_mem, h_floorZeroForm_le⟩ := hF.exists_intermediateGroup_places Sg d Fact.out
  refine ⟨Z, h_mem, fun p q ↦
    ⟨?_, hF.norm_floorForm_zero_div_massRatio_le Z #Sg h_floorZeroForm_le p q⟩⟩
  rw [floorForm_zero_eq_integral hF.gauge (isCut_besselVector Z), ← Complex.ofReal_div]
  positivity

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `F` be a filling datum on the unitary group over the completions at `T`, and let `Z` lie
between its congruence subgroup and the integral points. Let `S.piNAt T` be the component at `T` of
the idele `π_N` with `π π̄ = N`, where `N = S.N` is the split rational prime of `S`. For sequences
of units `p`, `q`, the density `F.lastEntryDensity (S.piNAt T) Z p q` integrates the pairing of the
scaled orbital integrals of `p` and `q` over the vectors of the top quadric with last entry `p ϱ`.
On finitely many sequences `a i` with the same entry `t` at position `ϱ = 𝔰.ϱ`, the number of
hyperbolic planes, it is a positive semidefinite matrix. -/
lemma IsFillingData.posSemidef_lastEntryDensity {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) {κ : Type} [Fintype κ]
    (a : κ → ℕ → (LocProd T)ˣ) (t : (LocProd T)ˣ) (ha : ∀ i : κ, a i 𝔰.ϱ = t) :
    (Matrix.of fun i j : κ ↦ F.lastEntryDensity (S.piNAt T) Z (a i) (a j)).PosSemidef := by
  classical
  refine ⟨.ext fun i j ↦ ?_, fun x ↦ ?_⟩
  · -- the pairing is Hermitian
    simp [lastEntryDensity, fiberPairing, ← integral_conj, apply_dite, ha]
  · -- the quadratic form of `x` is the integral of a nonnegative function
    have h_nonneg : 0 ≤ ∑ i : κ, ∑ j : κ,
        Matrix.vecMulVec (star ⇑x) ⇑x i j * F.lastEntryDensity (S.piNAt T) Z (a i) (a j) :=
      sum_lastEntryDensity_nonneg Z piNAt_mul_star (Matrix.posSemidef_vecMulVec_star_self x) a ha
    simpa [x.sum_fintype, Matrix.vecMulVec_apply, mul_right_comm] using h_nonneg

/-- Let `F` be a filling datum of admissible data `S` on the unitary group over `LocProd T`, the
product of the completions at the finite places `T`. Its modulus `g = F.levelUnit` is the component
at `T` of `S.ideleM`, the product `M = S.M` of the two level primes as a finite idele; let
`S.ideleM⁻¹` be integral off `T`. Let `Sg` be a set of chosen places above the first level prime and
`d w` a nonzero vector of the span of the frame modulo `w` or its conjugate. There is a subgroup `Z`
between the congruence subgroup `K(g)` and the integral points such that (a) `Z` contains the
component at `T` of each integral adelic element whose reduction lies in `S.fixer Sg d`, that is,
fixes `d w` for all `w ∈ Sg`; (b) the forms `J j p q` in two sequences of units, given by the
orbital integral `F.floorForm j` for `j ≤ ϱ` (the number of hyperbolic planes) and by the density
`F.lastEntryDensity` at the prime `S.piNAt T` above `S.N` for `j > ϱ`, divided by the ratio of
volumes `Z.massRatio`, are a `SieveSystem`. That is: `J j` is the integral of `J (j + 1)` over a
common entry `unitOrOne c` at position `j ≤ ϱ`; the same integral twisted by `ψ (ξ * c)` at a unit
`ξ`, and also `J (j + 1) p q` if `j < ϱ` and `ξ = M⁻¹ (p j)⁻¹ - M⁻¹ (q j)⁻¹` is a unit, are bounded
by `S.frequencyDecay T ξ` times the weights `finHeadWeight (n ^ 6)` of `p` and `q`; `J (ϱ + 1)` is
continuous, and positive semidefinite on sequences with a common entry at `ϱ`; and
`‖J 0 p q‖ ≤ (1 + b⁻¹ ^ 6) / (b ^ (6 k)) ^ #Sg`. Here `ψ = S.charOnPlaces T` is the additive
character of `S` restricted to `T`, `b = S.b` is the size parameter, `n = 𝔰.n = ϱ + 1` and `k = 𝔰.k`
is the rank of the definite summand. -/
lemma IsFillingData.exists_intermediateGroup_sieveSystem {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Sg : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] :
    ∃ Z : F.IntermediateGroup,
      -- (a)
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      -- (b)
      SieveSystem unitOrOne (fun u : (LocProd T)ˣ ↦ ratToPlaces T S.M⁻¹ * ↑u⁻¹) 𝔰.ϱ
        (fun (j : ℕ) (p q : ℕ → (LocProd T)ˣ) ↦ (if j ≤ 𝔰.ϱ then F.floorForm j p q Z.besselVector 1
          else F.lastEntryDensity (S.piNAt T) Z p q) / Z.massRatio.toReal)
        (S.charOnPlaces T) ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg)
        (finHeadWeight (𝔰.n ^ 6)) (S.frequencyDecay T) := by
  -- `Z` and the bottom bound come from the bound of floor `0`; the steps are the descent of the
  -- floors below the top and `integral_lastEntryDensity` at the top.
  obtain ⟨Z, h_mem, h_floor_zero⟩ := hF.exists_intermediateGroup_norm_floorForm_div_le Sg d
  obtain ⟨pow_four_le, half_pow_le_inv_pow_six, pow_seven_le⟩ : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧
    3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k := S.pow_chain
  rw [← hF.psi_eq]
  refine ⟨Z, h_mem, by simp, fun j p q ξ hj ↦ ?step, fun a t ha ↦ ?posSemidef, ?continuous,
    fun p q ↦ ?bottom, fun j p q hj hξ ↦ ?off_diagonal⟩
  case step =>
    -- floor `j` is the integral of floor `j + 1`
    simp_rw [← mul_div_assoc, integral_div, ite_eq_left hj]
    split_ifs with hj'
    · obtain ⟨h_int, h_eq⟩ := hF.gauge.integral_psi_mul_floorForm_succ (p := p) (q := q)
        (isCut_besselVector Z) ⟨j, hj'⟩ 1 ξ (hF.lintegral_formMajorant_ne_top Z 0 hj (by omega))
      simp only [one_mul] at h_int h_eq
      rw [h_eq]
      exact ⟨h_int.div_const _, fun hξ ↦ by simp [hξ, Pi.one_def],
        fun hξ ↦ hF.norm_floorForm_div_massRatio_le Z hj hξ (.inl rfl)⟩
    · obtain rfl : j = 𝔰.ϱ := by omega
      obtain ⟨h_int, h_eq⟩ := integral_lastEntryDensity Z p q piNAt_mul_star ξ
      rw [h_eq]
      exact ⟨h_int.div_const _, fun hξ ↦ by simp [hξ, Pi.one_def],
        fun hξ ↦ hF.norm_floorForm_div_massRatio_le Z hj hξ (.inl rfl)⟩
  case posSemidef =>
    simp only [Nat.not_succ_le_self, ↓reduceIte, div_eq_inv_mul]
    exact .smul (α := ℂ) (hF.posSemidef_lastEntryDensity Z a t ha) (by positivity)
  case continuous =>
    simpa [Function.uncurry_def] using (continuous_lastEntryDensity Z piNAt_mul_star).div_const _
  case bottom => simpa only [ite_eq_left zero_le] using (h_floor_zero p q).2
  case off_diagonal =>
    -- the second case of `norm_floorForm_div_massRatio_le`
    rw [ite_eq_left (Nat.succ_le_of_lt hj)]
    refine hF.norm_floorForm_div_massRatio_le Z hj hξ (.inr ⟨j, rfl, rfl, ?_⟩)
    rw [hF.levelUnit_eq, mul_sub]
    rfl

end New.Filling

end GrhPort5

-- New.Spanning.MainTerm.EnergyEstimate
section GrhPort6

/-!
# Main-term bound for the second moment over open reductions fixing given vectors

This file proves the main-term estimate of the filling theorem. The subgroup
`New.Filling.fixer Sg D` consists of the reductions s that fix the given vectors `D w` modulo w or
its conjugate, at the chosen places `w ∈ Sg` above the first prime. It shows that every term over an
open reduction lies in the big cell. It then proves Siegel's step and uses it to bound the sum over
the open reductions that fix the vectors at `Sg`.

## Main definitions and results

* `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`: Siegel's step, which bounds the
  squared norms of finitely many class sums by densities at finite places weighted by the local
  bounds.
* `New.Filling.sum_norm_sum_cosetAmplitude_sq_le`: the estimate for finitely many distinct classes
  whose reductions fix the vectors at `Sg`. The bound is (1 + b⁻⁴) b^(−6 𝔰.k |Sg|) times the main
  second moment times `unipotentCovolume`².
* `New.Filling.linkSecondMoment_isOpenElement_le`: the squared norms of the class sums of the cut
  function add up to at most the same bound. The sum runs over all links, pairs of classes and
  reductions s that are open and fix the vectors at `Sg`; only terms with `termDisc γ ≠ 0` enter.

Notions from other files:
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the constant
  `scaledSiegelConst`, the second moments, the number of Bessel coordinates and an index.
* `New.Filling.mainSecondMoment`: The real number `sourceDim`² / (`besselDegree` · mass), with the
  mass `New.mass` of the genus of the standard lattice of rank dim V.
* `New.Filling.termsOver` c s c': The terms over (c, s, c'): rational γ such that h_c⁻¹ γ h_c' lies
  in the stabiliser K of the lattice and has reduction s.

## Relation to the literature

In the unfolded second moment of the Poincaré series, the summed main terms are dominated by the
quadratic form of a positive kernel of local Bessel (orbital) integrals at a finite set of primes,
with a constant close to one. With the sieve this bounds the main term above. Kloosterman sums as
local orbital integrals, normal forms for Bessel double cosets and Siegel's formula are known in the
literature. Related work: Jacquet–Ye, Germs of Kloosterman integrals for GL(3), 1999; Y. Liu,
Relative trace formulae toward Bessel and Fourier–Jacobi periods, 2014; Siegel, Über die analytische
Theorie der quadratischen Formen, 1935.
-/

section MainTermEstimate

open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The leading minors of the frame products (the products of the frame of the middle form over
the lattice with its image under `X`) commute with ring maps. -/
lemma leadingMinor_frameGram_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (l : Fin (𝔰.n + 1)) :
    leadingMinor ((S.latticeMiddle R').frameGram (X.map φ)) l =
      φ (leadingMinor ((S.latticeMiddle R).frameGram X) l) := by
  rw [leadingMinor, leadingMinor, map_det, Shape.Form.frameGram, Shape.Form.frameGram,
    ← S.map_splitGram_latticeMiddle φ, ← Matrix.map_mul, RingHom.mapMatrix_apply, submatrix_map,
    submatrix_map]

/-- If `γ ∈ S.termsOver c s c'`, that is, `h_c⁻¹ γ h_c'` lies in K and has reduction `s`, then for
each `l` the leading minor of order `l` of `S.frameProducts γ` is integral. At every place `w` in
`S.chosenPlaces i` its reduction `reduceAt w` equals the same minor of
`(S.latticeMiddle (ResField w)).frameGram (s i w)`. -/
lemma exists_leadingMinor_reduceAt_eq {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (l : Fin (𝔰.n + 1)) :
    ∃ δ : Ô E, δ.1 = algebraMap E (𝔸f E) (leadingMinor (S.frameProducts γ) l) ∧
      ∀ (i : Fin 2) (w : S.chosenPlaces i), reduceAt w.1 δ =
        leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s i w).1) l := by
  -- The translate of `γ` by class representatives has an integral matrix with the frame products of
  -- `γ` and reduction `s`.
  obtain ⟨k, rfl, hk⟩ := hγ
  let X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) :=
    of fun a b ↦ ⟨k.1.1.1 a b, (mem_intGL.1 k.2).1 a b⟩
  refine ⟨leadingMinor ((S.latticeMiddle (Ô E)).frameGram X) l, ?_, fun i w ↦ ?_⟩
  · have h_gram : (S.latticeMiddle (𝔸f E)).frameGram (X.map (Ô E).subtype) =
        (S.frameProducts γ).map (algebraMap E (𝔸f E)) :=
      (congrArg (fun g : S.GFin ↦ (S.latticeMiddle (𝔸f E)).frameGram g.1.1) hk).trans
        frameGram_translateByClassReps
    rw [← (Ô E).coe_subtype, ← leadingMinor_frameGram_map, h_gram, leadingMinor, leadingMinor,
      map_det, RingHom.mapMatrix_apply, submatrix_map]
  · rw [show (S.reduction k i w).1 = X.map (reduceAt w.1) from rfl, leadingMinor_frameGram_map]

/-- If `s` is open, that is, at some chosen place above the first prime none of its proper leading
minors of frame products vanishes, then for every term `γ` over a block `(c, s, c')` no proper
leading minor of the frame products of `γ` vanishes: `γ` lies in the big cell. -/
lemma IsOpenElement.leadingMinor_ne_zero {c c' : S.Classes} {s : S.ResidueGL}
    (hs : S.IsOpenElement s) {γ : S.G E} (hγ : γ ∈ S.termsOver c s c') (l : Fin 𝔰.n) :
    leadingMinor (S.frameProducts γ) l.castSucc ≠ 0 := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨δ, hδ, h_red⟩ := exists_leadingMinor_reduceAt_eq hγ l.castSucc
  intro h_zero
  exact hw l (by rw [← h_red, show δ = 0 from Subtype.ext (by simp [hδ, h_zero]), map_zero])

/-- With `f` the number of infinite places, the factor `(1 + S.b⁻¹ ^ 10) ^ f` of the sieve is at
most `1 + S.b⁻¹ ^ 9`, because `f ≤ S.b / 1000` by the hypothesis `S.IsAdmissible`. -/
lemma one_add_inv_pow_ten_pow_le [S.IsAdmissible] :
    (1 + S.b⁻¹ ^ 10) ^ Core.numInfPlaces E ≤ 1 + S.b⁻¹ ^ 9 := by
  have hb_one : 1 ≤ S.b := le_trans (by norm_num) S.thousand_le_b
  set u : ℝ := S.b⁻¹ ^ 9 / 1000 with hu_def
  have hu : 0 ≤ u := by positivity
  have h_le_one : S.b⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb_one)
  have h_exp : |rexp u - 1| ≤ 2 * |u| := abs_exp_sub_one_le (abs_le.2 ⟨by linarith, by linarith⟩)
  calc (1 + S.b⁻¹ ^ 10) ^ Core.numInfPlaces E
      ≤ rexp (S.b⁻¹ ^ 10) ^ Core.numInfPlaces E := by grw [add_comm, add_one_le_exp]
    _ = rexp (Core.numInfPlaces E * S.b⁻¹ ^ 10) := (Real.exp_nat_mul _ _).symm
    _ ≤ rexp (S.b / 1000 * S.b⁻¹ ^ 10) := by grw [S.numInfPlaces_le_div]
    _ = rexp u := by simp [u, field]
    _ ≤ 1 + S.b⁻¹ ^ 9 := by linarith [le_abs_self (rexp u - 1), abs_of_nonneg hu]

/-- For `0 ≤ u ≤ 1 / 1000` one has `(1 + u⁶) ((1 + u⁹)² (1 + u⁶) + u¹⁰) ≤ 1 + u⁴`. With `u = b⁻¹`
this collects the error factors in `sieve_constant_le`. -/
lemma one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four {u : ℝ} (hu : 0 ≤ u)
    (hu_le : u ≤ 1 / 1000) :
    (1 + u ^ 6) * ((1 + u ^ 9) * (1 + u ^ 9) * (1 + u ^ 6) + u ^ 10) ≤ 1 + u ^ 4 := by
  -- All powers on the left are at most `s = u ^ 4 / 100`.
  have hu_one : u ≤ 1 := by linarith
  set s : ℝ := u ^ 4 / 100 with hs_def
  have hs : 0 ≤ s := by positivity
  have hs_one : s ≤ 1 := by linarith [pow_le_one₀ hu hu_one (n := 4)]
  have h_six : u ^ 6 ≤ s := by
    have h_sq : u ^ 2 ≤ 1 / 100 := by nlinarith
    calc u ^ 6 = u ^ 4 * u ^ 2 := by ring
      _ ≤ u ^ 4 * (1 / 100) := by gcongr
      _ = s := by ring
  have h_nine : u ^ 9 ≤ s := (pow_le_pow_of_le_one hu hu_one (by norm_num)).trans h_six
  have h_ten : u ^ 10 ≤ s := (pow_le_pow_of_le_one hu hu_one (by norm_num)).trans h_six
  calc
    _ ≤ (1 + s) * ((1 + s) * (1 + s) * (1 + s) + s) := by gcongr
    _ = 1 + s * (5 + 7 * s + 4 * s ^ 2 + s ^ 3) := by ring
    _ ≤ 1 + s * (5 + 7 * 1 + 4 * 1 ^ 2 + 1 ^ 3) := by gcongr
    _ ≤ 1 + u ^ 4 := by linarith

/-- The normalising constant `r` of the main term, used with `k = 𝔰.k - 1`: the product over the
infinite places of √`openCellConst` and powers of the squared scales `frameScaleSq` of the frame
vectors, divided by the number of Bessel coordinates. -/
noncomputable abbrev normalizingConst (S : Filling E 𝔰) [S.IsAdmissible] (k : ℕ) : ℝ :=
  (∏ v : NumberField.InfinitePlace E,
    √𝔰.openCellConst * ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (k + 2 * a.rev)) /
      Fintype.card S.BesselCoord

/-- Assume `S.IsAdmissible` and `𝔰.k = kPred + 1`. The product of the Poisson summation constants
`S.poissonConst i` over `i < 𝔰.n` is `S.normalizingConst kPred ^ 2` times
`volÔ E ^ 𝔰.n (dim / Λ) ^ 2 / c_G ^ f`, where `dim = Fintype.card S.BesselCoord` is the number of
Bessel coordinates, `Λ = S.frameScaleProd`, `c_G = 𝔰.openCellConst` and `f` is the number of
infinite places. -/
lemma prod_poissonConst_eq [S.IsAdmissible] {kPred : ℕ} (hk : 𝔰.k = kPred + 1) :
    ∏ i ∈ Finset.range 𝔰.n, S.poissonConst i =
      S.normalizingConst kPred ^ 2 *
        (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
          𝔰.openCellConst ^ Core.numInfPlaces E) := by
  have h_scale (v : NumberField.InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≠ 0 :=
    (S.frameScaleSq_pos v a).ne'
  have h_cell : 𝔰.openCellConst ≠ 0 := 𝔰.openCellConst_pos.ne'
  -- one factor `S.frameScaleSq v a` splits off each power in `S.frameScaleProd`
  have h_prod : S.frameScaleProd =
      (∏ v : NumberField.InfinitePlace E, ∏ a : Fin 𝔰.n,
        S.frameScaleSq v a ^ (kPred + 2 * a.rev)) *
        ∏ a : Fin 𝔰.n, ∏ v : NumberField.InfinitePlace E, S.frameScaleSq v a := by
    rw [Finset.prod_comm (s := univ) (t := univ) (f := fun (a : Fin 𝔰.n) v ↦ S.frameScaleSq v a)]
    simp only [frameScaleProd, hk, ← prod_mul_distrib, ← pow_succ, Fin.val_rev, Nat.succ_sub_succ,
      add_right_comm kPred 1]
  simp only [poissonConst, normalizingConst, prod_range, prod_div_distrib, prod_const, card_univ,
    card_range, prod_mul_distrib, prod_pow, h_prod, div_pow, mul_pow, ← pow_mul, mul_comm _ 2]
  rw [pow_mul √𝔰.openCellConst, sq_sqrt 𝔰.openCellConst_pos.le]
  field [prod_eq_zero_iff, h_scale]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- The error is measured against the identity second moment. Let `f` be the number of infinite
places, `n = 𝔰.n = ϱ + 1` the number of frame vectors, `k = 𝔰.k` and `dim` the number of Bessel
coordinates. The left side has three factors: the constant `scaledSiegelConst` of Siegel's step; the
quotient `vol(Ô) ^ n (dim / Λ)² / c_G ^ f` of the constants of Poisson summation by the squared
normalising constant, where `Λ = frameScaleProd` is a product of powers of the squared scales of the
frame vectors and `c_G = openCellConst = vol U(k)² / (vol U(k + 2ϱ + 1) vol U(k - 1))`; and
`decayConst`, the product over the infinite places `v` of a volume ratio of the shape times
`(|κ_v| ^ (2ϱ + 1) / (M N)) ^ (k - n⁷)` with `κ_v = S.realM v`. It is at most `b ^ (n⁹ f)` times
`dim * identitySecondMoment * unipotentCovolume²`. Here `identitySecondMoment` is the order of the
reduction of the Bessel subgroup times the number of classes times `dim`. -/
lemma scaledSiegelConst_mul_decayConst_le [S.IsAdmissible] :
    S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
        𝔰.openCellConst ^ Core.numInfPlaces E) * S.decayConst ≤
      S.b ^ (𝔰.n ^ 9 * Core.numInfPlaces E) *
        (Fintype.card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2) := by
  -- Apart from the common factor `c`, both sides are `f`-th powers, of `A` and of `b ^ n⁹ * B`.
  have hb : 1 ≤ S.b := S.one_le_b
  have hM : (1 : ℝ) ≤ S.M := mod_cast one_le_two.trans two_le_M
  have hN : (1 : ℝ) ≤ S.N := mod_cast S.N_prime.pos
  obtain ⟨s, hs, hs_sq⟩ : ∃ s : ℝ, 1 ≤ s ∧ NumberField.rootDiscr E = s ^ 2 :=
    ⟨√(NumberField.rootDiscr E), Real.one_le_sqrt.2 (one_le_rootDiscr E),
      (sq_sqrt (rootDiscr_pos E).le).symm⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le (by
    grw [← S.pow_le_k, Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num : 7 ≤ 9)]
    lia)
  -- `Q ^ f` is the product of the `|κ_v|` and `x` the base of the decay at one place. The power
  -- `S.M ^ D` is an explicit factor of `A`, and its square is a factor of `B`.
  let Q : ℝ := S.M * s ^ 2 / (2 * π)
  let x : ℝ := Q ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)
  let D : ℕ := 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)
  let A : ℝ := S.M ^ D * (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k * s * (2 / s ^ 2) ^ 𝔰.k) *
    ((2 / s ^ 2) ^ 𝔰.n / 𝔰.openCellConst) * (𝔰.scaledVolumeRatio * x ^ K)
  let B : ℝ := (S.M ^ D / S.N ^ 𝔰.k * (s ^ 2 / 2) ^ (𝔰.ϱ * (𝔰.k + 𝔰.ϱ)) * s ^ 𝔰.ϱ) ^ 2
  let c : ℝ := Nat.card (S.reducedImage besselS) * card S.Classes *
    (card S.BesselCoord / S.frameScaleProd) ^ 2
  have h_kappa : ∏ v, |S.realM v| = Q ^ Core.numInfPlaces E := by rw [prod_abs_realM, hs_sq]
  have h_disc : √√|(NumberField.discr E : ℝ)| = s ^ Core.numInfPlaces E := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (pow_pos (rootDiscr_pos E) _).le, hs_sq,
      pow_right_comm, sqrt_sq (by positivity)]
  have h_vol : (volÔ E : ℝ) = (2 / s ^ 2) ^ Core.numInfPlaces E := by
    rw [volÔ_eq, hs_sq, ← inv_pow, inv_div]
  have h_left : S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 /
      𝔰.openCellConst ^ Core.numInfPlaces E) * S.decayConst = c * A ^ Core.numInfPlaces E := by
    rw [scaledSiegelConst, unipotentOrder, Nat.cast_pow]
    simp only [siegelConst, decayConst, show 𝔰.k - 𝔰.n ^ 7 = K by lia, prod_mul_distrib, prod_pow,
      prod_div_distrib, prod_const, card_univ, h_kappa, h_disc, h_vol, A, c, x, D, mul_pow, div_pow]
    ring
  have h_right : card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2 =
      c * B ^ Core.numInfPlaces E := by
    have h_sum : ∑ a ∈ range 𝔰.ϱ, (a + (𝔰.k + 1) + a) = 𝔰.ϱ * (𝔰.k + 𝔰.ϱ) := by
      induction 𝔰.ϱ with
      | zero => simp
      | succ n ih => grind [sum_range_succ]
    simp only [identitySecondMoment, sourceDim, unipotentCovolume, h_sum, h_disc, h_vol,
      Nat.cast_mul, B, c, D, mul_pow, div_pow, div_div_eq_mul_div]
    ring
  -- At one place, `A` is `B` times factors that do not depend on `k`.
  have hQ : 1 ≤ Q :=
    (one_le_pow_iff_of_nonneg (by positivity) Fintype.card_ne_zero).1
      ((Finset.one_le_prod₀ fun v _ ↦ S.one_le_abs_realM v).trans_eq h_kappa)
  have h_place : A = B * ((2 / s ^ 2) ^ (𝔰.n + 2 * 𝔰.ϱ ^ 2) * (s / s ^ (2 * 𝔰.ϱ)) /
      (2 * S.M ^ (𝔰.ϱ * (2 * 𝔰.ϱ + 1))) * x⁻¹ ^ 𝔰.n ^ 7) := by
    have h_x : x ^ K = x ^ 𝔰.k * x⁻¹ ^ 𝔰.n ^ 7 := by
      simp [hK, pow_add, field]
    simp only [A, B, h_x]
    generalize x⁻¹ ^ 𝔰.n ^ 7 = y
    simp only [x, Q, D, Shape.openCellConst, Shape.scaledVolumeRatio, sphereDensity, one_pow,
      mul_pow, div_pow]
    field_simp [(volU_pos _).ne']
    ring
  -- Those factors are at most `b ^ n⁹`: `2 / s²` is at most `b`, `s / s^(2ϱ)` at most `1` and
  -- `x⁻¹` at most a power of `b`.
  have h_factor : (2 / s ^ 2) ^ (𝔰.n + 2 * 𝔰.ϱ ^ 2) * (s / s ^ (2 * 𝔰.ϱ)) /
      (2 * S.M ^ (𝔰.ϱ * (2 * 𝔰.ϱ + 1))) * x⁻¹ ^ 𝔰.n ^ 7 ≤ S.b ^ 𝔰.n ^ 9 := by
    have h_two : 2 / s ^ 2 ≤ S.b := (div_le_self zero_le_two (one_le_pow₀ hs)).trans two_le_b
    have h_s : s / s ^ (2 * 𝔰.ϱ) ≤ 1 :=
      div_le_one_of_le₀ (le_self_pow₀ hs (by grind [S.ten_pow_five_le_varrho])) (by positivity)
    have h_inv : x⁻¹ ≤ S.b ^ 23 * S.b ^ (60 * 𝔰.n) := by
      grw [inv_div, div_le_self (by positivity) (one_le_pow₀ hQ), S.M_le_b_pow, S.N_le]
    grw [div_le_self (by positivity)
        (by exact one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hM)), h_two, h_s, h_inv,
      mul_one, ← pow_add, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ hb ?_
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 𝔰.ϱ = 10 ^ 5 + m := exists_add_of_le S.ten_pow_five_le_varrho
    simp only [Shape.n, hm]
    lia
  rw [h_left, h_right, pow_mul, mul_left_comm, ← mul_pow, h_place, mul_comm B]
  gcongr

/-- Let `S` be admissible with size parameter `b`, `kPred = 𝔰.k - 1`, and let the number `numSieved`
of places at which vectors are fixed be at most `f`, the number of infinite places. The theorem
`sieve` bounds a sum of last entry densities over pairs of heads by `(∏ i, poissonConst i) * ((∏ v,
(1 + b⁻¹⁰) / deg v) * m + ε)`. Here `poissonConst i`, the constant of Poisson summation in entry
`i`, is vol(Ô) over the Jacobian of the scaling at the infinite places; `deg v` is the degree of the
Bessel system at `v`; `m` bounds the mass at the finite places; and
`ε = b^(2403 𝔰.n⁹ f) * decayConst` is the error, `decayConst` being the product of the constants in
the decay at the infinite places. For `m = (1 + b⁻⁶) / b^(6 𝔰.k numSieved)`, this bound times the
constant `(1 + b⁻⁶) * scaledSiegelConst` of Siegel's step is at most `r² (1 + b⁻⁴) b^(-6 𝔰.k
numSieved) * mainSecondMoment * unipotentCovolume²`, where `r = S.normalizingConst kPred` and
`mainSecondMoment = sourceDim² / ((∏ v, deg v) * mass)`, with the mass of the genus of the standard
Hermitian lattice of rank `𝔰.r`. -/
lemma sieve_constant_le [S.IsAdmissible] {kPred numSieved : ℕ} (hk : 𝔰.k = kPred + 1)
    (h_numSieved : numSieved ≤ Core.numInfPlaces E) :
    (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        ((∏ i ∈ Finset.range 𝔰.n, S.poissonConst i) *
          ((∏ v : NumberField.InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
              ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved) +
            S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst)) ≤
      S.normalizingConst kPred ^ 2 *
        ((1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment *
          S.unipotentCovolume ^ 2) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_cell : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  rw [prod_poissonConst_eq hk]
  set f : ℕ := Core.numInfPlaces E
  set r : ℝ := S.normalizingConst kPred
  set w : ℝ := volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 / 𝔰.openCellConst ^ f
  set y : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment * S.unipotentCovolume ^ 2
  -- The masses: the constants make up the main second moment.
  have h_const : S.scaledSiegelConst * w ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * S.unipotentCovolume ^ 2 := by
    have h_scale : 0 < S.frameScaleProd :=
      prod_pos fun v _ ↦ prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _
    grw [IsAdmissible.scaledSiegelConst_le]
    refine le_of_eq ?_
    simp only [w, f]
    field_simp [volÔ_ne_zero (E := E)]
  have h_mass : S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
      ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) ≤
        (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) * y := by
    grw [prod_div_distrib, prod_const, card_univ, ← besselDegree, h_const,
      one_add_inv_pow_ten_pow_le]
    refine le_of_eq ?_
    simp only [y, inv_pow (S.b ^ (6 * 𝔰.k))]
    field_simp
  -- The errors: they are at most `b ^ (O(n⁹ f))` times `dim` times the identity second moment,
  -- which is at most `b ^ (-11 𝔰.k f)` times the main second moment.
  have h_error : S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst) ≤
      S.b⁻¹ ^ 10 * y := by
    have h_exp : 2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved) ≤
        11 * (𝔰.k * f) := by
      have h_rank : 512000 * 𝔰.n ^ 9 ≤ 𝔰.k := S.pow_le_k.trans_eq' (by ring)
      linarith [Nat.mul_le_mul_right f h_rank, Nat.mul_le_mul_left 𝔰.k h_numSieved,
        show 0 < 𝔰.n ^ 9 * f from Nat.mul_pos (by positivity) Fintype.card_pos]
    calc
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.scaledSiegelConst * w * S.decayConst) := by ring
      _ ≤ S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.b ^ (𝔰.n ^ 9 * f) *
          (S.b ^ (2 * 𝔰.k * f) * S.identitySecondMoment * S.unipotentCovolume ^ 2)) := by
        grw [scaledSiegelConst_mul_decayConst_le, IsAdmissible.card_besselCoord_le]
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved)) *
          S.identitySecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        simp only [pow_add, inv_pow, ← pow_mul]
        field_simp
      _ ≤ S.mainSecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        grw [h_exp, IsAdmissible.mul_identitySecondMoment_le]
      _ = _ := by ring
  calc
    _ = r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        (S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) +
        S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst))) := by ring
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        ((1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) + S.b⁻¹ ^ 10) * y) := by
      grw [h_mass, h_error]
      exact le_of_eq (by ring)
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 4) * y) := by
      grw [one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four (by positivity)
        (by simpa using inv_anti₀ (by simp) S.thousand_le_b)]
    _ = _ := by ring

/-- The square of the normalising constant is positive. -/
lemma normalizingConst_sq_pos [S.IsAdmissible] (kPred : ℕ) :
    0 < S.normalizingConst kPred ^ 2 := by
  have h_prod : 0 < ∏ v : NumberField.InfinitePlace E,
      √𝔰.openCellConst * ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (kPred + 2 * a.rev) :=
    prod_pos fun v _ ↦ mul_pos (Real.sqrt_pos.2 𝔰.openCellConst_pos)
      (prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _)
  unfold normalizingConst
  positivity

/-- Let `P` be a structure of finite place on the product of the completions at `T`, and `G` a
filling datum for it. Let the head have ϱ first entries `p`, units off `T`, and last entry `t` with
‖t‖² > N² at every infinite place; `x v a` is its entry of index `a` under `Φ v` times
`S.frameScaleSq v a = κ_v^(2(ϱ - a)) / N`, the squared scale of the frame vector `a`
(`κ_v = S.realM v`). The first factor on the left is the product over `v` of the scalars of
`normalizedOrbitalIntegral` at `x v`; in it `openCellConst` is a ratio of volumes of compact unitary
groups and `(S.besselSystem v).Index` indexes a basis of the value space of the Bessel functions at
`v`. The second factor `G.headDensity` is a product of powers of the moduli of `p` for `P`. Their
product is `S.normalizingConst kPred`, with `kPred = 𝔰.k - 1`, times the square root of (∏ (‖t‖² -
N²))^(𝔰.k - 1). By the product formula the powers of `p` cancel; the constant collects
√`openCellConst`, the powers of the squared scales and the numbers of indices. -/
lemma gramScalar_mul_headDensity [WeilData E]
    [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable] {P : Floors.IntegralPlace (LocProd T)}
    {G : Floors.PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
      (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)} (_hG : S.IsFillingData T G) {kPred : ℕ} (hk : 𝔰.k = kPred + 1)
    {T₀ : Finset Eˣ} (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    {t : Eˣ} (h_large : ∀ v : NumberField.InfinitePlace E, S.N ^ 2 < ‖Φ v t.val‖ ^ 2)
    (p : Fin 𝔰.ϱ → T₀) :
    let x (v : NumberField.InfinitePlace E) (a : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t a).val)
    (∏ v : NumberField.InfinitePlace E, √𝔰.openCellConst *
        √(‖(x v 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / Fintype.card (S.besselSystem v).Index *
        ∏ a ∈ Finset.range 𝔰.ϱ, ‖(x v a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) *
      (G.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t)
        1).toReal =
      S.normalizingConst kPred *
        √((∏ v : NumberField.InfinitePlace E, (‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) := by
  intro x
  have h_sqrt : √((∏ v : NumberField.InfinitePlace E, (‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) =
      (∏ v : NumberField.InfinitePlace E, √(‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1) := by
    simp [sqrt_eq_rpow, rpow_pow_comm, finsetProd_rpow, (h_large _).le, prod_nonneg]
  -- The product formula cancels the entries of the head.
  have h_product (a : Fin 𝔰.ϱ) :
      P.modulus (evalPlaces T (p a : Eˣ).val) ^ (2⁻¹ : ℝ) =
        (∏ v : NumberField.InfinitePlace E, ‖Φ v (p a : Eˣ).val‖ₑ)⁻¹ :=
    P.modulus_evalPlaces_rpow_half (hT₀ (p a) (p a).prop)
  have h_scale (v : NumberField.InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≠ 0 :=
    (S.frameScaleSq_pos v a).ne'
  -- In the normalising constant, split off the scale of the last frame vector.
  have h_const : S.normalizingConst kPred =
      (∏ v : NumberField.InfinitePlace E, √𝔰.openCellConst *
        ((∏ a : Fin 𝔰.ϱ, S.frameScaleSq v a ^ (kPred + 2 * (a.rev + 1))) *
          S.frameScaleSq v 𝔰.ϱ ^ kPred)) / Fintype.card S.BesselCoord := by
    simp only [normalizingConst, Fin.prod_univ_castSucc, Fin.rev_castSucc, Fin.rev_last,
      Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, mul_zero, add_zero]
  rw [h_sqrt, h_const]
  simp [x, frameScaleSq.eq_1 S _ 𝔰.ϱ, div_pow, div_mul_eq_mul_div, div_sub_one, -one_div, hk,
    mul_add, unitOrOne, mul_pow, abs_of_pos, pow_add, padTuple, prod_pow, prod_range, h_scale,
    Floors.PlaceData.headDensity, h_product,
    Finset.prod_comm (t := (univ : Finset (Fin 𝔰.ϱ))), prod_eq_zero_iff, field,
    Nat.Prime.ne_zero, prod_mul_distrib]

/-- Let `S` be an admissible filling, and `σ` a rational element of the floor group (it fixes the
hyperbolic basis vectors `e_a`, `e*_a` for `a < ϱ`) with last frame product `t`. A head is a tuple
`p` of ϱ entries from a finite set `T₀` of units of `E`, followed by `t`; `x v p a` is its entry of
index `a` under the embedding `Φ v`, times the squared scale `S.frameScaleSq v a` of the frame
vector `a` at `v`. The Weyl element `w_p` of the head sends `e_a` to `p_a e*_a` and `e*_a` to
`e_a / p̄_a` for `a < ϱ`. Let `W = S.besselFn .cut` be the product over the infinite places of the
cut Bessel functions W♭, which have bounded support modulo the Bessel subgroup, and let
`besselOrbitalIntegral volume W γ` be the tensor ∫ W(g) ⊗ W(γ⁻¹ g)^* dg. Let `R p q` be the product
over `v` of `bandLimit 𝔰.n`, the top one of the forms on pairs of heads that the Bessel system at
`v` provides for the sieve. Then `R` is the Gram matrix of the orbital integrals at `γ = w_p σ`,
each weighted by the product over `v` of the scalar of `normalizedOrbitalIntegral`, √c_G · (|x_ϱ|² -
1)^((k - 1)/2) · |I|⁻¹ · ∏_{a<ϱ} |x_a|^(k + 1 + 2(ϱ - a - 1)), where `x = x v p`, `k = 𝔰.k`,
`c_G = 𝔰.openCellConst` and `I` is the index set of the Bessel system at `v`. -/
lemma prod_bandLimit_eq_gram [S.IsAdmissible] {T₀ : Finset Eˣ} {σ : S.G E} {t : Eˣ}
    (hσ : σ ∈ Shape.Form.floorGroup 𝔰.ϱ) (h_tail : S.frameProducts σ 𝔰.top 𝔰.top = t) :
    let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (a : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t a).val)
    let R : Matrix (Fin 𝔰.ϱ → T₀) (Fin 𝔰.ϱ → T₀) ℂ := fun p q : Fin 𝔰.ϱ → T₀ ↦
      ∏ v : NumberField.InfinitePlace E, (S.besselSystem v).bandLimit 𝔰.n (x v p) (x v q)
    R = Matrix.gram ℂ fun p : Fin 𝔰.ϱ → T₀ ↦
      (∏ v : NumberField.InfinitePlace E, √𝔰.openCellConst *
          √(‖(x v p 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / Fintype.card (S.besselSystem v).Index *
          ∏ a ∈ Finset.range 𝔰.ϱ, ‖(x v p a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) •
        besselOrbitalIntegral volume
          (fun g : NumberField.InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn .cut g))
          (S.ratToInf
            (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t) * σ)) := by
  intro x R
  ext p q
  -- At each infinite place both heads end in the last frame product of `σ`, so the band limit is an
  -- inner product of normalised orbital integrals.
  have h_local (v : NumberField.InfinitePlace E) :
      (S.besselSystem v).bandLimit 𝔰.n (x v p) (x v q) =
        inner ℂ (normalizedOrbitalIntegral (S.ratToInf σ v) ((S.besselSystem v).besselFn .cut)
          (x v p))
          (normalizedOrbitalIntegral (S.ratToInf σ v) ((S.besselSystem v).besselFn .cut)
            (x v q)) := by
    have h_last : realFrameGram (S.ratToInf σ v) 𝔰.top 𝔰.top = x v p 𝔰.ϱ := by
      simp [h_tail, x, frameScaleSq, padTuple, unitOrOne, S.N_prime.ne_zero]
    have h_same : x v q 𝔰.ϱ = x v p 𝔰.ϱ := by simp [x, padTuple]
    exact (S.besselSystem v).hasLocalBounds.right (S.ratToInf σ v)
      (hσ.ratToInf_mem_agreeWithOneOn v) (x v p) (x v q) h_last h_same
  refine (prod_congr rfl fun v _ ↦ h_local v).trans ?_
  -- the scaled orbital integrals of the product vector are the products of the local ones
  simp_rw [normalizedOrbitalIntegral, gram_apply, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    real_smul]
  simp only [inner, besselFn, besselOrbitalIntegral, Pi.mul_apply, Pi.inv_apply, Complex.star_def,
    prod_univ_sum, ratToInf_weylElem_mul, prod_mul_distrib, ← map_prod, sum_prod_type,
    ← integral_fintype_prod_volume_eq_prod, ← ofReal_prod]
  rfl'

variable [WeilData E]

/-- Siegel's step. Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data,
and let `kPred = 𝔰.k - 1`. Let `1 / M`, `1 / N`, the lattice basis and its inverse be integral off
the finite set of places `T`. Let `P` be a structure of finite place on the product of the
completions at `T`, `G` a filling datum for it, and `Y` a group between the congruence group of `G`
and the integral points. Take finitely many distinct classes `(c i, S.reduction (n i), c' i, σ i)`,
with `σ i` in the floor group, last entry `t i` with ‖t i‖² > N² at every infinite place, position
integral off `T` and lift `n i` in `Y` at `T`.

On the left, `S.cosetAmplitude .cut c s c' γ` is the sum of the amplitudes of the cut function at
`u γ u'⁻¹` over the rational unipotent `u`, `u'` for which this element lies over `(c, s, c')`. It
is summed over `γ = w_p σ`, for the Weyl elements `w_p` of the heads with first entries `p` in a
finite set `T₀` of units off `T`. The squared norms of these class sums, times `r²` for the
normalising constant `r`, add up to at most `(1 + b⁻⁶) * S.scaledSiegelConst` times the real part of
a sum over the last entries and the pairs of heads. The summand is the product of the top forms
`bandLimit 𝔰.n` of the Bessel systems at the infinite places with the density `G.lastEntryDensity`
at `T`, divided by `Y.massRatio = vol(Y) vol(K) / fl²`, where `K` is the congruence group of `G` and
`fl = G.unipotentMass`. -/
lemma IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le [S.IsAdmissible] {T : Finset (FinPlace E)}
    [T.StarStable] [Fact (S.ideleM⁻¹.val ∈ integralOff T)] {P : Floors.IntegralPlace (LocProd T)}
    {G : Floors.PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
      (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)} (hG : S.IsFillingData T G) (Y : G.IntermediateGroup)
    {kPred : ℕ} (hk : 𝔰.k = kPred + 1) {ι : Type} [Fintype ι] [DecidableEq Eˣ]
    {c c' : ι → S.Classes} {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_mem_Y : ∀ i : ι, S.toPlaces T (n i) ∈ Y.val) {T₀ : Finset Eˣ}
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i))) :
    let r : ℝ := S.normalizingConst kPred
    -- the heads at the infinite place `v` and at `T`
    let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b : Fin 𝔰.ϱ ↦ (p b).val) t a).val)
    let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
      Units.map (ratToPlaces T) ∘ padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) t
    r ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
          (∏ v : NumberField.InfinitePlace E,
            (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
          (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re := by
  -- Group the classes by their last entry, and apply
  -- `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` to each group. `R t` is the product of
  -- the top kernels at the infinite places, and `ρ t p` that of the scalars in
  -- `normalizedOrbitalIntegral`.
  intro r x y
  let R (t : Eˣ) : Matrix (Fin 𝔰.ϱ → T₀) (Fin 𝔰.ϱ → T₀) ℂ :=
    fun p q ↦ ∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t) (x v q t)
  let ρ (t : Eˣ) (p : Fin 𝔰.ϱ → T₀) : ℝ :=
    ∏ v, √𝔰.openCellConst * √(‖(x v p t 𝔰.ϱ).1‖ ^ 2 - 1) ^ (𝔰.k - 1) /
      card (S.besselSystem v).Index *
      ∏ a ∈ range 𝔰.ϱ, ‖(x v p t a).1‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))
  have h_weight (i : ι) (p : Fin 𝔰.ϱ → T₀) :
      ρ (t i) p * (G.headDensity 𝔰.ϱ (y p (t i)) 1).toReal =
        r * √((∏ v, (‖Φ v (t i).1‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) :=
    gramScalar_mul_headDensity hG hk hT₀ (h_large i) p
  -- the classes with the last entry of `i`
  have h_top (i : ι) :
      ∑ j : {j // t j = t i}, r ^ 2 * ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c j)
          (S.reduction (n j)) (c' j)
          (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) (t i)) * σ j)‖ ^ 2 ≤
        (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * (∑ p, ∑ q, R (t i) p q *
          (G.lastEntryDensity (S.piNAt T) Y (y p (t i)) (y q (t i)) / Y.massRatio.toReal)).re := by
    have h_fiber_tail (j : {j // t j = t i}) : S.frameProducts (σ j) 𝔰.top 𝔰.top = t i := by
      rw [h_tail j, j.2]
    have h_fiber_gram (j : {j // t j = t i}) : R (t i) = .gram ℂ fun p : Fin 𝔰.ϱ → T₀ ↦
        ρ (t i) p • besselOrbitalIntegral volume (fun g ↦ .toLp 2 (S.besselFn .cut g))
          (S.ratToInf
            (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) (t i)) * σ j)) :=
      prod_bandLimit_eq_gram (hσ j) (h_fiber_tail j)
    have h_head (p : Fin 𝔰.ϱ → T₀) (l : ℕ) (hl : l < 𝔰.ϱ) :
        (padTuple (fun a ↦ (p a).1) (t i) l).1 ∈ ratIntegralOff T ∧
          (padTuple (fun a ↦ (p a).1) (t i) l)⁻¹.1 ∈ ratIntegralOff T := by
      simpa only [padTuple, dite_eq_left hl] using hT₀ _ (p ⟨l, hl⟩).2
    exact hG.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity hT_basis hT_N
      (j := {j // t j = t i})
      (c := (c ·)) (c' := (c' ·)) (h_inj.comp Subtype.val_injective) (hσ ·) h_fiber_tail (h_large i)
      (hn_mem_Y ·) (h_off ·) ⟨i, rfl⟩ (fun p ↦ by simp [padTuple]) h_head h_fiber_gram (h_weight i)
  rw [mul_sum, ← sum_fiberwise_of_maps_to fun i ↦ mem_image_of_mem t, re_sum, mul_sum]
  refine sum_le_sum (forall_mem_image.2 fun i _ ↦ ?_)
  rw [sum_subtype (p := fun j : ι ↦ t j = t i) (F := inferInstance) _ (by simp)]
  simpa only [Subtype.prop (p := (t · = t i))] using h_top i

/-- Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data, with size
parameter `b = S.b`, and `Sg` a set of chosen places above the first level prime p₀
(`S.chosenPlaces 0`). Take finitely many distinct classes `(c i, S.reduction (n i), c' i, σ i)`
whose last entries `t i` lie in a finite set `T₀` of units off `T`, whose positions are integral off
`T` and whose reductions are in `S.fixer Sg D`. Here `σ i` is in the floor group, its last frame
product is `t i`, and ‖t i‖² > N² at every infinite place; `1 / M`, `1 / N`, the lattice basis and
its inverse are integral off `T`. The double coset sum `S.cosetAmplitude .cut c s c' γ` adds the
amplitudes of the cut Bessel function at `u γ u'⁻¹` over the rational unipotent `u`, `u'` for which
this element lies over `(c, s, c')`. These sums, added over the heads with entries in `T₀`, have
total square norm at most `(1 + b⁻⁴) b^(-6 𝔰.k |Sg|)` times
`mainSecondMoment = sourceDim² / (besselDegree * mass)` times `unipotentCovolume²`. -/
lemma sum_norm_sum_cosetAmplitude_sq_le [S.IsAdmissible] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) {ι : Type} [Fintype ι] {c c' : ι → S.Classes}
    {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_fix : ∀ i : ι, S.reduction (n i) ∈ S.fixer Sg D)
    {T₀ : Finset Eˣ} (ht : ∀ i : ι, t i ∈ T₀) {T : Finset (FinPlace E)} [T.StarStable]
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    [hT_M : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i))) :
    ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
  classical
  -- Siegel's step bounds the sum by the top densities, `sieve` bounds these, and
  -- `sieve_constant_le` evaluates the constant.
  obtain ⟨kPred, hk⟩ : ∃ kPred : ℕ, 𝔰.k = kPred + 1 := ⟨𝔰.k - 1, by grind [S.thousand_mul_le_k]⟩
  -- at `T`: a filling datum `G`, and a group `Y` that contains the components of the `n i` and
  -- whose normalised forms are a system for the sieve, with the density at the last entry as top
  -- form
  obtain ⟨P, G, hG⟩ := S.exists_isFillingData T
  obtain ⟨Y, hY_mem, hY_sys⟩ := hG.exists_intermediateGroup_sieveSystem Sg D
  -- the heads at the infinite place `v` and at `T`, and the weighted sum of the top densities
  let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
    unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b ↦ (p b).val) t a).val)
  let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
    Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t
  let topSum : ℝ := (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
    (∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
      (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re
  have h_siegel : S.normalizingConst kPred ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀,
      S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) (t i)) * σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * topSum :=
    hG.mul_sum_norm_sum_cosetAmplitude_sq_le Y hk h_inj hσ h_tail h_large
      (fun i ↦ hY_mem (n i) (hn_fix i)) hT₀ hT_basis hT_N h_off
  have h_sieve : topSum ≤ (∏ i ∈ range 𝔰.n, S.poissonConst i) *
      ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) +
        S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst) := by
    have h_top_index : ¬𝔰.n ≤ 𝔰.ϱ := Nat.not_succ_le_self 𝔰.ϱ
    simpa only [ite_eq_right h_top_index] using
      S.sieve T hT₀ hT_M.out hY_sys (U := univ.image t) (image_subset_iff.2 fun i _ ↦ ht i)
  have h_coeff : 0 ≤ (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst := by
    unfold scaledSiegelConst siegelConst
    positivity
  have hSg : #Sg ≤ Core.numInfPlaces E := Sg.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  refine le_of_mul_le_mul_left (h_siegel.trans ?_) (normalizingConst_sq_pos kPred)
  exact (mul_le_mul_of_nonneg_left h_sieve h_coeff).trans (sieve_constant_le hk hSg)

/-- Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data, `Sg` a set of
chosen places above the first level prime p₀, and `D w` a nonzero vector of the span of the frame
modulo `w` or modulo its conjugate. On the left, `linkSecondMoment` sums the squared norms of the
class sums of the cut function over all links, pairs of classes, and reductions `s` that are open
and fix `D w` for `w ∈ Sg`. With `X` the isotropic span of `e₁, …, e_ϱ`, the link of a term `γ` is
the module of pairs of classes in `X^⊥/X` of `t` and `γ⁻¹ t`, for `t` orthogonal to `X` and `γ X`;
each class sum runs over the terms of one link. Only terms `γ` with
`termDisc γ = |Δ|² - N² |Δ'|² ≠ 0` enter, where `Δ` is the determinant and `Δ'` the leading minor of
size ϱ of the frame products of `γ`. The bound is `(1 + b⁻⁴) b^(-6 𝔰.k |Sg|)` times
`mainSecondMoment = sourceDim² / (besselDegree * mass)` times `unipotentCovolume²`. Here `b` is the
size parameter of `S`, `𝔰.k` is the rank of X₀, `mass` is the mass of the genus of the standard
Hermitian lattice of rank `𝔰.r`, and `unipotentCovolume` is an explicit number which, if `E`
contains a primitive 5040th root of unity, is the integral of the cutoff `S.classCutoff c` over the
real unipotent group, for every class `c` (`lintegral_classCutoff_eq_unipotentCovolume`). -/
theorem linkSecondMoment_isOpenElement_le [S.IsAdmissible] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0}
      {s : S.ResidueGL | s ∈ S.fixer Sg D ∧ S.IsOpenElement s} ≤
      .ofReal ((1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2) := by
  -- The left side is a sum of squared norms of blocks. It suffices to bound finite sums `F` of
  -- nonzero blocks; each is a finite sum of double coset sums over the tuples `p` of entries in
  -- `S.entrySet`. These entries are units off the set `T` of places, and the inverses of the level
  -- and of `N` are integral there.
  obtain ⟨T, _, hT₀, hT_M, hT_basis, hT_N⟩ := S.exists_places_integralOff S.entrySet
  simp_rw [linkSecondMoment, ← ENNReal.tsum_prod]
  refine (tsum_subtype_support _).ge.trans (ENNReal.summable.tsum_le_of_sum_le fun F ↦ ?_)
  -- a block `j` has two classes, a reduction and a link
  let block (j : F) : S.Classes × S.Classes × {s | s ∈ S.fixer Sg D ∧ S.IsOpenElement s} ×
      Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := j.val.val
  let c (j : F) : S.Classes := (block j).fst
  let c' (j : F) : S.Classes := (block j).snd.fst
  let s (j : F) : S.ResidueGL := (block j).snd.snd.fst
  let Λ (j : F) : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := (block j).snd.snd.snd
  let classSum (j : F) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    S.amplitudeSum .cut (S.termsOfLink (Λ j)) (c j) (s j) (c' j)
  have hs (j : F) : s j ∈ S.fixer Sg D ∧ S.IsOpenElement (s j) := (block j).snd.snd.fst.prop
  have h_ne (j : F) : classSum j ≠ 0 := by simpa using show ‖classSum j‖ₑ ^ 2 ≠ 0 from j.val.prop
  have h_class (j : F) : ∃ (t : Eˣ) (σ : S.G E) (n : S.latticeStabilizer),
      S.NamesLink T (c j) (s j) (c' j) (Λ j) t σ n ∧
      classSum j = ∑ p : Fin 𝔰.ϱ → S.entrySet, S.cosetAmplitude .cut (c j) (s j) (c' j)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) t) * σ) :=
    exists_amplitudeSum_eq_sum_cosetAmplitude hT₀ (h_ne j)
      fun _ ↦ (hs j).right.leadingMinor_ne_zero
  choose t σ n h_names h_sum using h_class
  have h_red (j : F) : S.reduction (n j) = s j := (h_names j).reduction_eq
  -- distinct blocks give distinct tuples `(c j, c' j, S.reduction (n j), σ j)`: `S.reduction (n j)`
  -- is the reduction of `j` and `σ j` determines its link
  have h_inj : (fun j ↦ (c j, c' j, S.reduction (n j), σ j)).Injective := by
    intro i j h
    obtain ⟨hc, hc', h_s, h_eq⟩ : c i = c j ∧ c' i = c' j ∧ s i = s j ∧ σ i = σ j := by
      simpa [h_red] using h
    have hΛ : Λ i = Λ j := by rw [(h_names i).link_eq, (h_names j).link_eq, h_eq]
    exact Subtype.ext (Subtype.ext (Prod.ext hc (Prod.ext hc' (Prod.ext (Subtype.ext h_s) hΛ))))
  have h_bound : ∑ j : F, ‖classSum j‖ ^ 2 ≤
      (1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
    simpa only [h_sum, ← h_red] using sum_norm_sum_cosetAmplitude_sq_le Sg D h_inj
      (fun j ↦ (h_names j).mem_floorGroup)
      (fun j ↦ (h_names j).frameProducts_top_top) (fun j ↦ (h_names j).sq_lt_norm_sq)
      (by simpa only [h_red] using fun j ↦ (hs j).left)
      (fun j ↦ (h_names j).mem_entrySet) hT₀ hT_basis hT_N fun j ↦ (h_names j).isIntegralOff
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h_bound)
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg ‖classSum j‖,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (F.sum_coe_sort _).symm

end New.Filling

end MainTermEstimate

end GrhPort6

-- New.Spanning.RemainingTerms.LinkVectors
section GrhPort7

/-!
# The vectors `z⁺` and `Υ_γ⁻¹ z⁺`

Let `γ` be an element of the unitary group, with the link isometry `Υ_γ` of the positive space
`X₀ ⊥ E z⁺`. Let `z` be the last vector of the frame and let `A` be spanned by the others. The
vectors of the lattice `Λ` of a class `c` that are orthogonal to `A` and `γ A` have as their image a
lattice `L¹` in `X₀ ⊥ E z⁺`. It contains the lattice `L⁺_γ` of the vectors whose part in `A` is
divisible by the level `M = S.M`, so what lies in the dual of `L¹` lies in the dual of `L⁺_γ`.

* `New.Filling.linkVectors_mulVec_perpToPositive_mem`: if `γ` is a term over `(c, s, c')`, the
  products of `z⁺` and `Υ_γ⁻¹ z⁺` with `L¹` are integral.
* `New.Filling.linkVectors_mulVec_eq_zero_iff`: the orthogonal complement of the two vectors is
  `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀`.
* `New.Filling.exists_lift_mem_linkedX₀_iff_exists_orthogonal`: the vectors of `L⁺_γ ∩ X₀^γ`.
* `New.Filling.HasCellRank.exists_linkIsometry_symm_eq_smul`,
  `New.Filling.linearIndependent_linkVectors_and_prod_norm_det`: the two vectors are proportional if
  `γ` has a cell rank and the discriminant `𝗀` of the two frames is zero; if `𝗀` is not zero, they
  are independent, and their Gram determinant is computed
  (`New.Filling.linearIndependent_linkVectors`, `New.Filling.prod_norm_det_gram_linkVectors`).
* `New.Filling.linkVectorPairs`: the negatives of the two vectors, as pairs in the graph of `Υ_γ`;
  there they represent the products with `z` and `γ z`
  (`New.Filling.linkVectorPairs_mul_linkMetric_mul`).

Notions from other files:
* `S.G E`: the unitary group of the form `S.ratGram` on the space with the basis `e₁, …, e_ϱ`, a
  basis of `X₀`, `z`, `e*₁, …, e*_ϱ`; the frame is `(e₁, …, e_ϱ, z)`.
* `S.positiveGram`: the Gram matrix of `X₀ ⊥ E z⁺`, where `z⁺` has the norm `N = S.N`.
* `linkIsometry γ`: the isometry `Υ_γ` of `X₀ ⊥ E z⁺`.
* `S.HasCellRank j γ`: the term `γ` has the cell rank `j`, the order of a distinguished leading
  minor of the products of the frame with its image under `γ`.
* `perpToPositive γ`: the map from `isotropicPerp γ = (A + γ A)^⊥` to `X₀ ⊥ E z⁺`.
-/

noncomputable section

open Matrix Sum NumberField

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}
  {j : Fin (𝔰.ϱ + 2)}

/-- The two vectors `z⁺` and `Υ_γ⁻¹ z⁺` of the positive space `X₀ ⊥ E z⁺`, as columns. Here
`Υ_γ = linkIsometry γ` is the link isometry of `γ`, and `inr ()` is the index of `z⁺`. -/
def linkVectors (γ : S.G E) : Matrix 𝔰.MiddleIndex (Fin 2) E :=
  (of ![Pi.single (inr ()) 1, (linkIsometry γ).symm (Pi.single (inr ()) 1)])ᵀ

/-- The two vectors `k z` and `z`, as columns, where `k` is in the unitary group of the form with
the middle block `T`, and `z` is the last vector of the frame `(e₁, …, e_ϱ, z)`. -/
abbrev lastFramePair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G) :
    Matrix 𝔰.BesselIndex (Fin 2) R :=
  (framePair k).submatrix id ![inr 𝔰.top, inl 𝔰.top]

/-- The products of a vector `a` of `X₀ ⊥ E z⁺` with `z⁺` and `Υ_γ⁻¹ z⁺` are `N` times the
`z⁺`-coordinates of `a` and of `Υ_γ a`, where `Υ_γ` is the link isometry of `γ`. -/
lemma linkVectors_mulVec (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a =
      ![S.N * a (inr ()), S.N * linkIsometry γ a (inr ())] := by
  have h_single (b : 𝔰.MiddleIndex → E) :
      star (Pi.single (inr ()) 1 : 𝔰.MiddleIndex → E) ⬝ᵥ S.positiveGram *ᵥ b =
        S.N * b (inr ()) := by
    rw [dotProduct_positiveGram_mulVec_eq_sum_add]
    simp
  rw [← mulVec_mulVec]
  funext i
  fin_cases i
  · exact h_single a
  · change star ((linkIsometry γ).symm (Pi.single (inr ()) 1)) ⬝ᵥ S.positiveGram *ᵥ a =
      S.N * linkIsometry γ a (inr ())
    rw [← dotProduct_positiveGram_mulVec_linkIsometry γ, LinearEquiv.apply_symm_apply, h_single]

/-- The vectors `a` orthogonal, for `S.positiveGram`, to `z⁺` and `Υ_γ⁻¹ z⁺` in `X₀ ⊥ E z⁺` are
exactly the image under `inclPositive E 𝔰` of `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` (`linkedX₀ γ`). -/
theorem linkVectors_mulVec_eq_zero_iff (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a = 0 ↔ a ∈ (linkedX₀ γ).map (inclPositive E 𝔰) := by
  have h_coords : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a = 0 ↔
      a (inr ()) = 0 ∧ linkIsometry γ a (inr ()) = 0 := by
    simp [linkVectors_mulVec, S.N_prime.ne_zero]
  rw [h_coords, ← mem_range_inclPositive]
  constructor
  · rintro ⟨⟨v, rfl⟩, h_link⟩
    exact ⟨v, mem_linkedX₀.2 h_link, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, rfl⟩, mem_linkedX₀.1 hv⟩

/-- A vector `y` is orthogonal to the frame `(γ e₁, …, γ e_ϱ, γ z)` if and only if the coordinates
of `γ⁻¹ y` at the dual basis vectors `e*_a` and at `z` vanish. -/
lemma frameImage_conjTranspose_mulVec_eq_zero_iff (γ : S.G E) (y : 𝔰.BesselIndex → E) :
    ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ y = 0 ↔
      (∀ a : Fin 𝔰.ϱ,
        ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y) (eStar a) = 0) ∧
      ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y) 𝔰.z = 0 := by
  set x : 𝔰.BesselIndex → E := (↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y
    with hx
  have h_move : ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ y =
      (S.ratGram *ᵥ x) ∘ 𝔰.besselFrame := by
    rw [hx, mulVec_mulVec, U.form_mul_inv_eq γ]
    rfl
  have h_dual (a : Fin 𝔰.ϱ) : (S.ratGram *ᵥ x) (𝔰.besselFrame a.castSucc) = x (eStar a) := by
    simp [Shape.besselFrame]
  have h_z : (S.ratGram *ᵥ x) (𝔰.besselFrame (Fin.last 𝔰.ϱ)) = -(S.N * x 𝔰.z) := by
    rw [splitGram_mulVec]
    simp [Shape.besselFrame, Shape.middleGram, mulVec, dotProduct]
  rw [h_move, funext_iff, Fin.forall_fin_succ']
  simp only [Function.comp_apply, h_dual, h_z]
  simp [S.N_prime.ne_zero]

/-- Let `A` be spanned by the vectors of the frame other than the last one, `z`. For `y` in
`isotropicPerp γ`, so orthogonal to `A` and `γ A`, let `v = perpToPositive γ y` be its image in
`X₀ ⊥ E z⁺`. Then the `z⁺`-coordinate (index `inr ()`) of `Υ_γ v = linkIsometry γ v` is the
`z`-coordinate of `y`. -/
lemma linkIsometry_perpToPositive_apply (γ : S.G E) (y : isotropicPerp γ) :
    linkIsometry γ (perpToPositive γ y) (inr ()) = y.val 𝔰.z := by
  have h_link : linkMatrix γ *ᵥ y.val ∈ link γ := ⟨y, y.prop, rfl⟩
  change linkIsometry γ (linkSource E 𝔰 (linkMatrix γ *ᵥ y.val)) (inr ()) = y.val 𝔰.z
  rw [linkIsometry_linkSource h_link, linkTarget_linkMatrix_mulVec, elim_inr]

/-- Let `A` be spanned by the vectors of the frame other than the last one, `z`. For `y` orthogonal
to `A` and `γ A`, with the image `v` in `X₀ ⊥ E z⁺`, the products of `v` with `z⁺` and `Υ_γ⁻¹ z⁺`
are minus those of `y` with `γ z` and `z`. -/
lemma linkVectors_mulVec_perpToPositive (γ : S.G E) (y : isotropicPerp γ) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ perpToPositive γ y =
      -(((lastFramePair γ)ᴴ * S.ratGram) *ᵥ y.val) := by
  -- The middle form has the value `-N` at `z`.
  have h_last (a : Unit ⊕ Unit) :
      S.N * (linkMatrix γ *ᵥ y.val) (a.map inr inr) =
        -((((framePair γ).submatrix id
          (Sum.map (fun _ : Unit ↦ 𝔰.top) fun _ : Unit ↦ 𝔰.top))ᴴ * S.ratGram) *ᵥ y.val) a := by
    rw [framePair_last_eq_zRowBlockDiagonal_mul, ← mulVec_mulVec]
    rcases a with a | a <;> simp [Shape.middleGram, mulVec, dotProduct]
  rw [linkVectors_mulVec, linkIsometry_perpToPositive_apply,
    show y.val 𝔰.z = (linkMatrix γ *ᵥ y.val) (inl (inr ())) by simp]
  funext i
  fin_cases i
  exacts [h_last (inr ()), h_last (inl ())]

/-- If `k` lies in the stabilizer of the standard lattice, the linear forms given by the products
with `k z` and `z`, in the lattice basis (where the middle block of the Gram matrix is
`S.latticeMiddle`), have coefficients in the integral finite adeles. -/
lemma isIntMatrix_lastFramePair_mul (k : S.latticeStabilizer) :
    IsIntMatrix (Ô E) ((lastFramePair k.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) := by
  have h_pair : IsIntMatrix (Ô E) ((framePair k.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) :=
    (isIntMatrix_framePair k.prop.isIntMatrix).conjTranspose.mul
      S.isUnimodular_latticeMiddle.splitGram.isIntMatrix
  exact fun i ↦ h_pair (![inr 𝔰.top, inl 𝔰.top] i)

/-- Let `γ` be a term over `(c, s, c')`: in the coordinates of the classes `c` and `c'` it
stabilizes the standard lattice and has the reduction `s`. Let `Λ` be the lattice of the class `c`,
and let `A` be spanned by the vectors of the frame other than the last one. The vectors `z⁺` and
`Υ_γ⁻¹ z⁺` have integral products with the image in `X₀ ⊥ E z⁺` of every vector `y` of `Λ` that is
orthogonal to `A` and `γ A`. -/
theorem linkVectors_mulVec_perpToPositive_mem {c c' : S.Classes} {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (y : isotropicPerp γ)
    (hy : ((↑) : E → 𝔸f E) ∘ y.val ∈ preimageLattice (Ô E) (S.classCoord c)) :
    ((↑) : E → 𝔸f E) ∘ (((linkVectors γ)ᴴ * S.positiveGram) *ᵥ perpToPositive γ y) ∈
      intVectors (Ô E) (Fin 2) := by
  obtain ⟨k, -, hk⟩ :
      ∃ k : S.latticeStabilizer, S.reduction k = s ∧ k.val = S.translateByClassReps c c' γ := hγ
  have h_value : ((lastFramePair k.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ
      S.classCoord c *ᵥ (((↑) : E → 𝔸f E) ∘ y.val) =
      ((↑) : E → 𝔸f E) ∘ (((lastFramePair γ)ᴴ * S.ratGram) *ᵥ y.val) := by
    rw [hk]
    funext i
    exact congrFun₂ (framePair_translateByClassReps_mul_classCoord c c' γ ![inr 𝔰.top, inl 𝔰.top]
      (replicateCol Unit y.val)) i ()
  have h_int : ((↑) : E → 𝔸f E) ∘ (((lastFramePair γ)ᴴ * S.ratGram) *ᵥ y.val) ∈
      intVectors (Ô E) (Fin 2) := by
    rw [← h_value]
    exact (isIntMatrix_lastFramePair_mul k).mulVec hy
  rw [linkVectors_mulVec_perpToPositive]
  exact fun i ↦ by simpa using h_int i

/-- Let `Λ` be the lattice of the class `c`. For `a` in the span of `e₁, …, e_ϱ` and `v` in
`X₀`, the vector `a + v` lies in `Λ` if and only if `a` has integral coordinates and `v` lies in
`Λ ∩ X₀`. -/
lemma elim_mem_preimageLattice_classCoord_iff (c : S.Classes) (a : Fin 𝔰.ϱ → E) (v : 𝔰.κ → E) :
    ((↑) : E → 𝔸f E) ∘ (a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0) : 𝔰.BesselIndex → E) ∈
        preimageLattice (Ô E) (S.classCoord c) ↔
      (∀ i : Fin 𝔰.ϱ, (a i : 𝔸f E) ∈ Ô E) ∧ ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c := by
  simp [preimageLattice, classLatticeX₀, intVectors, classCoord_eq_fromBlocks, fromBlocks_mulVec,
    mulVec, dotProduct]

/-- Let `Λ` be the lattice of the class `c`, let `A` be spanned by the vectors of the frame other
than the last one, and let `L⁺_γ` be the image in `X₀ ⊥ E z⁺` of the vectors of `Λ` that are
orthogonal to `A` and `γ A` and whose part in `A` is divisible by the level `M = S.M`. A vector `v`
of `X₀` lies in `L⁺_γ` and in `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` (`linkedX₀ γ`) if and only if it lies in `Λ`
and some vector of `v + M (Λ ∩ A)` is orthogonal to the image of the frame under `γ`. -/
theorem exists_lift_mem_linkedX₀_iff_exists_orthogonal (c : S.Classes) (γ : S.G E) (v : 𝔰.κ → E) :
    ((∃ y : isotropicPerp γ,
        ((↑) : E → 𝔸f E) ∘ y.val ∈ preimageLattice (Ô E) (S.classCoord c) ∧
        (∀ i : Fin 𝔰.ϱ, S.ideleM⁻¹ • (y.val (inl i) : 𝔸f E) ∈ Ô E) ∧
        perpToPositive γ y = v ⊕ᵥ 0) ∧
      v ∈ linkedX₀ γ) ↔
    (((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c ∧
      ∃ a : Fin 𝔰.ϱ → E, (∀ i : Fin 𝔰.ϱ, S.ideleM⁻¹ • (a i : 𝔸f E) ∈ Ô E) ∧
        ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ
          (a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0)) = 0) := by
  set γInv : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := ↑(γ⁻¹ : S.G E)
  have h_source (y : isotropicPerp γ) :
      perpToPositive γ y = (y.val ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ (γInv *ᵥ y.val) 𝔰.z :=
    linkSource_linkMatrix_mulVec y.val
  rw [mem_linkedX₀]
  constructor
  · rintro ⟨⟨y, h_int, h_level, h_image⟩, h_zero⟩
    obtain ⟨h_dual, h_dual'⟩ : (∀ a : Fin 𝔰.ϱ, y.val (eStar a) = 0) ∧
        ∀ a : Fin 𝔰.ϱ, (γInv *ᵥ y.val) (eStar a) = 0 := mem_isotropicPerp.1 y.prop
    have h_z : y.val 𝔰.z = 0 := by rw [← linkIsometry_perpToPositive_apply, h_image, h_zero]
    rw [h_source] at h_image
    have h_eq : y.val = (fun a : Fin 𝔰.ϱ ↦ y.val (inl a)) ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0) := by
      ext (a | (i | i) | a)
      exacts [rfl, congrFun h_image (inl i), h_z, h_dual a]
    rw [h_eq, elim_mem_preimageLattice_classCoord_iff] at h_int
    refine ⟨h_int.2, fun a ↦ y.val (inl a), h_level, ?_⟩
    rw [← h_eq, frameImage_conjTranspose_mulVec_eq_zero_iff]
    exact ⟨h_dual', congrFun h_image (inr ())⟩
  · rintro ⟨h_int, a, ha, h_orth⟩
    let x : 𝔰.BesselIndex → E := a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0)
    obtain ⟨h_dual', h_z'⟩ : (∀ b : Fin 𝔰.ϱ, (γInv *ᵥ x) (eStar b) = 0) ∧ (γInv *ᵥ x) 𝔰.z = 0 :=
      (frameImage_conjTranspose_mulVec_eq_zero_iff γ x).1 h_orth
    let y : isotropicPerp γ := ⟨x, mem_isotropicPerp.2 ⟨fun _ ↦ rfl, h_dual'⟩⟩
    have h_image : perpToPositive γ y = v ⊕ᵥ 0 := by
      rw [h_source, h_z']
      rfl
    have ha_int (i : Fin 𝔰.ϱ) : (a i : 𝔸f E) ∈ Ô E := by
      simpa [Units.smul_def] using mul_mem S.ideleM_mem (ha i)
    refine ⟨⟨y, (elim_mem_preimageLattice_classCoord_iff c a v).2 ⟨ha_int, h_int⟩, ha, h_image⟩, ?_⟩
    rw [← h_image, linkIsometry_perpToPositive_apply]
    rfl

/-- Let `γ` have a cell rank `j` (`HasCellRank`): it is in the normal form
`NormOnePairOccursFrom j γ`, the leading minor of order `j` of the products of the frame with its
image under `γ` is not zero, and `j` is the top index `ϱ + 1` exactly if the discriminant
`𝗀 = S.termDisc γ` of these two frames is not zero. If `𝗀 = 0`, then `Υ_γ⁻¹ z⁺` is a multiple of
`z⁺`. -/
theorem HasCellRank.exists_linkIsometry_symm_eq_smul (hγ : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) :
    ∃ μ : E, (linkIsometry γ).symm (Pi.single (inr ()) 1) = μ • Pi.single (inr ()) 1 := by
  -- Here `X₀^γ = X₀`, so the vector is orthogonal to `X₀`.
  set w : 𝔰.MiddleIndex → E := (linkIsometry γ).symm (Pi.single (inr ()) 1)
  have h_orth (v : 𝔰.κ → E) : star w ⬝ᵥ S.positiveGram *ᵥ (v ⊕ᵥ 0) = 0 := by
    have h_products : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ (v ⊕ᵥ 0) = 0 :=
      (linkVectors_mulVec_eq_zero_iff γ _).2 ⟨v, by simp [hγ.linkedX₀_eq_top h_disc], rfl⟩
    rw [← mulVec_mulVec] at h_products
    exact congrFun h_products 1
  use w (inr ())
  ext (i | i)
  · have h_coord : star w ⬝ᵥ S.positiveGram *ᵥ (Pi.single i 1 ⊕ᵥ 0) = star (w (inl i)) := by
      rw [dotProduct_positiveGram_mulVec_eq_sum_add]
      simp [Pi.single_apply]
    rw [h_orth, eq_comm, star_eq_zero] at h_coord
    simp [h_coord]
  · simp

/-- Let `γ` have the cell rank `j`: it is in the normal form `NormOnePairOccursFrom j γ`, the
leading minor `δ_j` of order `j` of the products of the frame with its image under `γ` is not zero,
and `j` is the top index exactly if the discriminant `𝗀` of these two frames is not zero. Then
`𝗀 = |δ_j|² (1 - |u|²)`, where `u` is the `z⁺`-coordinate of `Υ_γ⁻¹ z⁺`, `Υ_γ` is the link
isometry of `γ`, and `|x|²` means `x x̄`. -/
lemma HasCellRank.termDisc_eq_mul_linkIsometry_symm (hγ : S.HasCellRank j γ) :
    S.termDisc γ =
      leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j) *
        (1 - star ((linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ())) *
          (linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ())) := by
  set w : 𝔰.MiddleIndex → E := (linkIsometry γ).symm (Pi.single (inr ()) 1) with hw
  have hN : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  by_cases h_disc : S.termDisc γ = 0
  · -- The vector `w` is `μ z⁺` and has the norm of `z⁺`, so `|μ| = 1`.
    obtain ⟨μ, hμ⟩ : ∃ μ : E, w = μ • Pi.single (inr ()) 1 :=
      hγ.exists_linkIsometry_symm_eq_smul h_disc
    have h_norm : star w ⬝ᵥ S.positiveGram *ᵥ w = S.N := by
      rw [← dotProduct_positiveGram_mulVec_linkIsometry γ, hw, LinearEquiv.apply_symm_apply,
        dotProduct_positiveGram_mulVec_eq_sum_add]
      simp
    rw [hμ, dotProduct_positiveGram_mulVec_eq_sum_add] at h_norm
    simp [h_disc, hμ, show star μ * μ = 1 by simpa [hN] using h_norm]
  · -- Let `δ` be the determinant of the products and `δ'` the minor before it. The link sends
    -- `y₀ + δ' z⁺` to `-(δ / N) z⁺` for some `y₀` in `X₀`, so `w = -(N / δ) (y₀ + δ' z⁺)`.
    obtain rfl : j = ⊤ := Fin.eq_last_of_not_lt (not_lt.2 (hγ.lt_iff_termDisc_ne_zero.2 h_disc))
    have hδ : (S.frameProducts γ).det ≠ 0 := ((termDisc_pos_or_eq_zero γ).resolve_right h_disc).2
    obtain ⟨y, hy, hy_top⟩ : ∃ y : Fin (𝔰.ϱ + 1) → E,
        S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (S.frameProducts γ).det ∧
        y 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
      exists_mulVec_eq_single_det (S.frameProducts γ)
    have h_image : linkIsometry γ (-(S.N / (S.frameProducts γ).det) •
        (((frameImage γ *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ y 𝔰.top)) = Pi.single (inr ()) 1 := by
      rw [map_smul, linkIsometry_frameImage_mulVec hy]
      ext (i | i) <;> simp [hN, hδ]
    have h_coord : w (inr ()) = -(S.N / (S.frameProducts γ).det) *
        leadingMinor (S.frameProducts γ) 𝔰.top.castSucc := by
      rw [hw, ← h_image, LinearEquiv.symm_apply_apply, ← hy_top]
      rfl
    have h_minor : leadingMinor (S.frameProducts γ) ⊤ = (S.frameProducts γ).det := rfl
    rw [h_coord, h_minor, termDisc, frameDisc, star_mul', star_neg, star_div₀, star_natCast]
    field_simp [star_ne_zero.2 hδ]

/-- The Gram matrix of `z⁺` and `Υ_γ⁻¹ z⁺` for the form `S.positiveGram` of the positive space
`X₀ ⊥ E z⁺`. Both diagonal entries are `N = S.N`, the norm of `z⁺`. The entries off the diagonal are
`N u` (row 1, column 2) and `N ū` (row 2, column 1), where `u` is the `z⁺`-coordinate of
`Υ_γ⁻¹ z⁺`. -/
lemma gram_linkVectors (γ : S.G E) :
    (linkVectors γ)ᴴ * S.positiveGram * linkVectors γ =
      !![(S.N : E), S.N * (linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ());
        S.N * star ((linkIsometry γ).symm (Pi.single (inr ()) 1) (inr ())), S.N] := by
  set w : 𝔰.MiddleIndex → E := (linkIsometry γ).symm (Pi.single (inr ()) 1) with hw
  have h_first : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ Pi.single (inr ()) 1 =
      ![(S.N : E), S.N * star (w (inr ()))] := by
    ext i
    fin_cases i <;> simp [linkVectors, positiveGram, Matrix.mul_apply, diagonal, hw, mul_comm]
  have h_second : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ w = ![S.N * w (inr ()), S.N] := by
    simp [linkVectors_mulVec, hw]
  ext i k
  fin_cases i <;> fin_cases k
  exacts [congrFun h_first 0, congrFun h_second 0, congrFun h_first 1, congrFun h_second 1]

/-- If `γ` has the cell rank `j` (`HasCellRank`), the Gram determinant of `z⁺` and `Υ_γ⁻¹ z⁺`,
times `|δ_j|²`, is `N² 𝗀`. Here `𝗀` is the discriminant of the frame and its image under `γ`, and
`δ_j` is the leading minor of order `j` of their products, which is not zero. -/
lemma HasCellRank.det_gram_linkVectors_mul (hγ : S.HasCellRank j γ) :
    ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det *
        (leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j)) =
      S.N ^ 2 * S.termDisc γ := by
  rw [gram_linkVectors, det_fin_two_of, hγ.termDisc_eq_mul_linkIsometry_symm]
  ring

/-- Let `γ` have the cell rank `j` (`HasCellRank`), so that the leading minor `δ_j` of order `j` of
the products of the frame with its image under `γ` is not zero, and let `𝗀` be the discriminant of
these two frames. At each infinite place `v` the Gram determinant of `z⁺` and `Υ_γ⁻¹ z⁺` has the
modulus `N² |𝗀|_v / |δ_j|_v²`. Here `|x|_v` is the modulus `‖Φ v x‖` under the complex embedding
chosen at `v`. -/
lemma HasCellRank.norm_det_gram_linkVectors (hγ : S.HasCellRank j γ) (v : InfinitePlace E) :
    ‖Φ v ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det‖ =
      S.N ^ 2 * ‖Φ v (S.termDisc γ)‖ / ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2 := by
  have h_det : ‖Φ v (((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det *
      (leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j)))‖ =
      ‖Φ v (S.N ^ 2 * S.termDisc γ)‖ := by
    rw [hγ.det_gram_linkVectors_mul]
  obtain ⟨-, h_minor : leadingMinor (S.frameProducts γ) j ≠ 0, -⟩ := hγ
  rw [eq_div_iff (by simpa using h_minor)]
  simpa [sq] using h_det

/-- If the discriminant `𝗀 = S.termDisc γ` of the frame and its image under `γ` is not zero, then
`z⁺` and `Υ_γ⁻¹ z⁺`, the columns of `linkVectors γ` (with `Υ_γ = linkIsometry γ`), are linearly
independent. -/
theorem linearIndependent_linkVectors (h_disc : S.termDisc γ ≠ 0) :
    LinearIndependent E (linkVectors γ).col := by
  have hγ : S.HasCellRank ⊤ γ := hasCellRank_last h_disc
  have h_det : ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, h_disc, S.N_prime.ne_zero] using hγ.det_gram_linkVectors_mul
  have h_ker (x : Fin 2 → E) (hx : linkVectors γ *ᵥ x = 0) : x = 0 := by
    refine eq_zero_of_mulVec_eq_zero h_det ?_
    rw [← mulVec_mulVec, hx, mulVec_zero]
  exact mulVec_injective_iff.1 ((injective_iff_map_eq_zero (linkVectors γ).mulVecLin).2 h_ker)

/-- If the discriminant `𝗀` of the frame and its image under `γ` is not zero, then the product over
the `f` infinite places `v` of the modulus of the Gram determinant of `z⁺` and `Υ_γ⁻¹ z⁺` under the
embedding `Φ v` is `N ^ f Nm 𝗀 / 𝗀♯`. Here `Υ_γ` is the link isometry of `γ`, the prime `N = S.N`
is the norm of `z⁺`, and `Nm 𝗀 = S.termDiscNorm γ` is the same product for `𝗀`. The gauge
`𝗀♯ = S.minorGauge ⊤ c c' γ` at the top cell rank is the absolute norm of the determinant of the
products of the two frames, divided by `N ^ f`: the two indices through which the gauge depends on
the classes `c` and `c'` are `1` at this rank. -/
theorem prod_norm_det_gram_linkVectors [HasPrimitiveRoot5040 E] (h_disc : S.termDisc γ ≠ 0)
    (c c' : S.Classes) :
    ∏ v : InfinitePlace E, ‖Φ v ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det‖ =
      S.N ^ numInfPlaces E * S.termDiscNorm γ / S.minorGauge ⊤ c c' γ := by
  have hγ : S.HasCellRank ⊤ γ := hasCellRank_last h_disc
  have h_top : ((⊤ : Fin (𝔰.ϱ + 2)) : ℕ) - 𝔰.ϱ = 1 := by simp
  -- At the top cell rank both indices in the gauge are `1`.
  have h_gauge : S.minorGauge ⊤ c c' γ =
      (∏ v : InfinitePlace E, ‖Φ v (leadingMinor (S.frameProducts γ) ⊤)‖ ^ 2) /
        S.N ^ numInfPlaces E := by
    rw [hγ.minorGauge_eq, isotropicRowsIndex_top, isotropicRowsIndex_top, minorNorm,
      abs_norm_eq_prod_norm_sq,
      h_top, mul_one, pow_mul', Nat.cast_one]
    field_simp [S.N_prime.ne_zero]
  simp only [hγ.norm_det_gram_linkVectors, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [h_gauge, termDiscNorm, Finset.prod_const, Finset.card_univ, div_div_eq_mul_div]
  ring

/-- Let `E` contain a primitive 5040th root of unity. If the discriminant `𝗀` of the frame and its
image under `γ` is not zero, then `z⁺` and `Υ_γ⁻¹ z⁺` are linearly independent, and the lattice that
they span has the discriminant `N ^ f Nm 𝗀 / 𝗀♯`. The discriminant is the product over the `f`
infinite places `v` of the modulus of the Gram determinant under the embedding `Φ v`,
`Nm 𝗀 = S.termDiscNorm γ` is the same product for `𝗀`, and `𝗀♯` is the gauge `minorGauge` at the top
cell rank, for any classes `c` and `c'`. -/
theorem linearIndependent_linkVectors_and_prod_norm_det [HasPrimitiveRoot5040 E]
    (h_disc : S.termDisc γ ≠ 0) (c c' : S.Classes) :
    LinearIndependent E (linkVectors γ).col ∧
    ∏ v : InfinitePlace E, ‖Φ v ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det‖ =
      S.N ^ numInfPlaces E * S.termDiscNorm γ / S.minorGauge ⊤ c c' γ :=
  ⟨linearIndependent_linkVectors h_disc, prod_norm_det_gram_linkVectors h_disc c c'⟩

/-! ### The two vectors as pairs in the link -/

/-- The index in `linkVectors γ = (z⁺, Υ_γ⁻¹ z⁺)` of the vector that represents the product with
`z` on each half of a pair: `Υ_γ⁻¹ z⁺` for the first half and `z⁺` for the second half, on which
this is the product with `γ z` before the pair is formed. -/
def zFormIndex : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ ↦ 1) fun _ ↦ 0

lemma zFormIndex_injective : zFormIndex.Injective := by decide

/-- The two pairs in the link of `γ` (the graph of `Υ_γ`) with the sources `-Υ_γ⁻¹ z⁺` (column
`inl ()`) and `-z⁺` (column `inr ()`). -/
def linkVectorPairs (γ : S.G E) : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Unit ⊕ Unit) E :=
  (of fun a : Unit ⊕ Unit ↦
    ((linkSourceEquiv γ).symm (-(linkVectors γ).col (zFormIndex a))).val)ᵀ

lemma col_linkVectorPairs_mem (γ : S.G E) (a : Unit ⊕ Unit) : (linkVectorPairs γ).col a ∈ link γ :=
  ((linkSourceEquiv γ).symm (-(linkVectors γ).col (zFormIndex a))).prop

lemma linkSource_col_linkVectorPairs (γ : S.G E) (a : Unit ⊕ Unit) :
    linkSource E 𝔰 ((linkVectorPairs γ).col a) = -(linkVectors γ).col (zFormIndex a) :=
  (linkSourceEquiv γ).apply_symm_apply _

/-- The link of `γ` (`link γ`) consists of the pairs of the classes of `t` and `γ⁻¹ t` modulo `A`,
for `t` orthogonal to `A` and `γ A`. Write such a pair as `p = (y₀ + λ' z, y₀' + λ z)`, so that `λ'`
is the `z`-coordinate of the first class and `λ` that of the second; its source `linkSource E 𝔰 p`
is `y₀ + λ z⁺`. The two columns of `linkVectorPairs γ` are the pairs with the sources `-Υ_γ⁻¹ z⁺`
(column `inl ()`) and `-z⁺` (column `inr ()`). The product of column `a` with `p`, for the form
`S.linkMetric` on pairs, is minus the product of column `zFormIndex a` of `linkVectors γ` with
`y₀ + λ z⁺`, for the form `S.positiveGram` of `X₀ ⊥ E z⁺`. -/
lemma conjTranspose_linkVectorPairs_mul_mulVec_apply {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (a : Unit ⊕ Unit) :
    (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ p) a =
      -(((linkVectors γ)ᴴ * S.positiveGram) *ᵥ linkSource E 𝔰 p) (zFormIndex a) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change star ((linkVectorPairs γ).col a) ⬝ᵥ S.linkMetric *ᵥ p =
    -(star ((linkVectors γ).col (zFormIndex a)) ⬝ᵥ S.positiveGram *ᵥ linkSource E 𝔰 p)
  rw [linkMetric_form_of_mem_link (col_linkVectorPairs_mem γ a) hp, linkSource_col_linkVectorPairs,
    star_neg, neg_dotProduct]

omit [CMType E] in
lemma col_mem_of_colSpan_le {m σ : Type} [Fintype σ] {y : Matrix m σ E} {V : Submodule E (m → E)}
    (hy : colSpan y ≤ V) (a : σ) : y.col a ∈ V := by
  classical exact hy ⟨Pi.single a 1, y.mulVec_single_one a⟩

/-- Let the columns of `w` lie in the link of `γ`. Their products with the columns of
`linkVectorPairs γ` for `S.linkMetric` are the two rows `zRowBlockDiagonal (S.ratMiddle E)` applied
to them: the products with `z` on each half of a pair. -/
lemma linkVectorPairs_mul_linkMetric_mul {σ : Type} [Fintype σ]
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E} (hw : colSpan w ≤ link γ) :
    (linkVectorPairs γ)ᴴ * S.linkMetric * w = zRowBlockDiagonal (S.ratMiddle E) * w := by
  ext a i
  have h_mem : w.col i ∈ link γ := col_mem_of_colSpan_le hw i
  change (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ w.col i) a =
    (zRowBlockDiagonal (S.ratMiddle E) *ᵥ w.col i) a
  rw [conjTranspose_linkVectorPairs_mul_mulVec_apply h_mem, linkVectors_mulVec,
    linkIsometry_linkSource h_mem]
  cases a <;> simp [zFormIndex, linkSource, linkTarget, Shape.middleGram, mulVec, dotProduct]

/-- The Gram matrix of the two columns of `linkVectorPairs γ` for `S.linkMetric` equals the Gram
matrix of `Υ_γ⁻¹ z⁺` and `z⁺` for `S.positiveGram`: that is, the Gram matrix of the columns of
`linkVectors γ`, reindexed by `zFormIndex`. -/
lemma gram_linkVectorPairs (γ : S.G E) :
    (linkVectorPairs γ)ᴴ * S.linkMetric * linkVectorPairs γ =
      ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix zFormIndex zFormIndex := by
  ext a b
  change (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ (linkVectorPairs γ).col b) a =
    (((linkVectors γ)ᴴ * S.positiveGram) *ᵥ (linkVectors γ).col (zFormIndex b)) (zFormIndex a)
  rw [conjTranspose_linkVectorPairs_mul_mulVec_apply (col_linkVectorPairs_mem γ b),
    linkSource_col_linkVectorPairs,
    mulVec_neg, Pi.neg_apply, neg_neg]

end New.Filling

end
end GrhPort7
