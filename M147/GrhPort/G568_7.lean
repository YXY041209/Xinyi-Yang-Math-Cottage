module

public import GrhPort.G558_10
public import New.Spanning.Unfolding.BesselLevelStructure

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Frames.StandardLevel
section GrhPort0

/-!
# Place data and gauges at a finite place from the lattice of integral vectors

The estimates on the tower of unitary groups are proved for an abstract place `A` (a
`New.Floors.Place`) with a place datum (`New.Floors.PlaceData`) and a gauge (`New.Floors.Gauge`).
This file supplies these data at a finite place `New.Floors.IntegralPlace`, whose ring of integers
is `integers`, from the lattice of integral vectors. A finite place in this sense may be a finite
set of finite places read as one ring.

* `New.Floors.IntegralPlace.IsLatticeData`, `New.Floors.IntegralPlace.exists_isLatticeData`: the
  lattice datum, and its existence.
* `New.Floors.IntegralPlace.IsLargeLatticeData`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: such a datum with rank bounds, a character
  trivial on traces and a unimodular group, and its gauges.
* `New.Floors.IntegralPlace.IsLargeLatticeData.heisenbergMeasure_eq_floorModulus`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.ascConv_mconv_unitaryLevel_coset`: masses of the
  congruence subgroup `K(g)` and its cosets.
* `New.Floors.IntegralPlace.IsLargeLatticeData.groupMeasure_boxSet_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.le_partialGroupMeasure_boxSet`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure`: bounds for the mass of
  the group of integral isometries, and the fact that `F.groupMeasure` is a Haar measure.

The form `h` has Gram matrix `T.splitGram`: `ϱ` hyperbolic planes and a middle block `T`. The number
`ϱ` comes from the shape `𝔰`. `New.unitaryLevel integers g J` is the congruence subgroup `K(g)` of
the unitary group (integral elements congruent to `1` modulo `g`), `P.modulus u` is the factor by
which a unit `u` scales the volume, and `z` is the last vector of the frame e_0, …, e_(ϱ-1), z.

Notions from other files:
* `New.latticeMiddleGram`: The Gram matrix of X₀ ⊕ Az in the basis x_i (i ≠ k₀), v, z, where
  v = x_{k₀}/p̄ + z/N and N = p p̄.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Floors.HyperbolicBasis`: A basis of the middle block made of a first hyperbolic pair, `m`
  more pairs and an orthonormal part indexed by `ι`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselH`: The block upper unitriangular isometries, and
  the isometries that fix all basis vectors outside X₀.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Fintype PlaceData FloorGroups Pointwise Place
  SemilocalField Finset

/-! ### The vector `x - (π π̄)⁻¹ t z` in the lattice basis -/

section TailVector

variable {A : Type} {𝔰 : Shape} [CommRing A] [StarRing A]

/-- The vector x − (ππ̄)⁻¹t z of X₀ ⊕ Az, for x in `𝔰.κ → A` and t in A, written in the lattice
basis `besselLatticeBasis 𝔰 π`. -/
def vectorOfLastEntry (π : Aˣ) (t : A) (x : 𝔰.κ → A) : 𝔰.BesselIndex → A :=
  (besselLatticeBasis 𝔰 π)⁻¹.val *ᵥ (0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0))

variable {π : Aˣ} {N t : A} {x : 𝔰.κ → A}

/-- Let `π π̄ = N`, let `h` be the form with Gram matrix `J = (latticeMiddleGram 𝔰 N).splitGram`,
and let `e = vectorOfLastEntry π t x`. Then (a) `h(e, e) = x* x - t t̄ / (π π̄)`, and (b)
`h(z, e) = t`. -/
lemma form_vectorOfLastEntry (hN : π * star ↑π = N) :
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
    let e : 𝔰.BesselIndex → A := vectorOfLastEntry π t x
    -- (a) the value h(e, e)
    star e ⬝ᵥ J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t ∧
    -- (b) the pairing h(z, e)
    (J *ᵥ e) 𝔰.z = t := by
  intro J e
  -- in the standard basis `e` has coordinates `v`, and the middle block is `middleGram`
  let B : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := besselLatticeBasis 𝔰 π
  let s : A := (π * star π)⁻¹.val * t
  let v : 𝔰.BesselIndex → A := 0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -s) ⊕ᵥ 0)
  have h_coord : B *ᵥ e = v := by simp [B, e, v, s, vectorOfLastEntry, mulVec_mulVec]
  have h_pair : J *ᵥ e = Bᴴ *ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
    rw [← h_coord, mulVec_mulVec, mulVec_mulVec, gram_besselLatticeBasis π N hN]
  have h_cancel : N * s = t := by
    rw [← hN, ← mul_assoc, ← Units.coe_star, ← Units.val_mul, Units.mul_inv, one_mul]
  constructor
  · calc star e ⬝ᵥ J *ᵥ e
      _ = star v ⬝ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
        rw [h_pair, ← star_mulVec_dotProduct, h_coord]
      _ = star x ⬝ᵥ x - star s * (N * s) := by
        simp [v, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
      _ = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t := by
        rw [h_cancel]
        simp [s, mul_comm, mul_left_comm]
  · rw [h_pair, ← h_cancel]
    simp [B, v, besselLatticeBasis, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply]

/-- The vector `vectorOfLastEntry π t x` depends continuously on the pair `(t, x)`. -/
@[fun_prop]
lemma continuous_vectorOfLastEntry [TopologicalSpace A] [MeasureSpace A] [P : Place A] :
    Continuous fun z : A × (𝔰.κ → A) ↦ vectorOfLastEntry π z.1 z.2 := by
  refine continuous_const.matrix_mulVec (continuous_pi ?_)
  rintro (i | (i | i) | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

end TailVector

/-! ### The lattice datum of integral vectors -/

variable {ι : Type} {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {g : Aˣ} (F : PlaceData ι T m)

/-- The principal congruence subgroup K(g) of the place datum `F`: the integral isometries congruent
to 1 modulo the unit `g = F.levelUnit`. -/
abbrev PlaceData.congruenceSubgroup : Subgroup (U T.splitGram) :=
  unitaryLevel O F.levelUnit T.splitGram

variable (𝔰 g) in
/-- The pairs (ω₁, ω₂) of vectors with ω₁ integral and ω₂ ≡ ω₁ modulo g. -/
abbrev IntegralPlace.congruentPairs : Set ((𝔰.BesselIndex → A) × (𝔰.BesselIndex → A)) :=
  {ω : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) |
    ω.1 ∈ intVectors P.integers 𝔰.BesselIndex ∧ g⁻¹.val • (ω.1 - ω.2) ∈ intVectors P.integers
      𝔰.BesselIndex}

/-- For a unit `g` of the finite place `A`, the set `P.congruentPairs 𝔰 g` of the pairs (ω₁, ω₂)
with ω₁ and g⁻¹ (ω₁ - ω₂) integral is open, contains 0 and has compact closure. -/
lemma IntegralPlace.isOpen_congruentPairs_and_isCompact_closure :
    IsOpen (P.congruentPairs 𝔰 g) ∧ 0 ∈ P.congruentPairs 𝔰 g ∧
      IsCompact (closure (P.congruentPairs 𝔰 g)) := by
  obtain ⟨h_open, h_compact, -⟩ := isOpen_isCompact_volume_intVectors (A := A) (ι := 𝔰.BesselIndex)
  refine ⟨.inter (h_open.preimage continuous_fst) (h_open.preimage (by fun_prop)), by simp, ?_⟩
  -- The set lies in the image of the pairs of integral vectors under (ω, δ) ↦ (ω, ω - g δ).
  have h_image : IsCompact ((fun ω : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) ↦
      (ω.1, ω.1 - g.val • ω.2)) ''
        (intVectors P.integers 𝔰.BesselIndex ×ˢ intVectors P.integers 𝔰.BesselIndex)) :=
    (h_compact.prod h_compact).image (by fun_prop)
  exact h_image.closure_of_subset fun ω hω ↦ ⟨(ω.1, g⁻¹.val • (ω.1 - ω.2)), hω, by simp [smul_smul]⟩

/-- The place datum `F` at a finite place is the one given by the lattice of integral vectors. Its
data are integral (`integral_data`). Its box is the group `K` of integral isometries, and its close
pairs are the pairs of integral vectors congruent modulo the level. Its measures are normalised or
bounded below on `K` (`volume_le_and_boxSet_closePairs_positions_eq`). An isotropic vector is dual
to the last frame vector (`exists_isotropic`). -/
structure IntegralPlace.IsLatticeData : Prop where
  /-- The Gram matrix is hermitian and invertible over `integers`, the basis `F.basisMatrix` is
  integral, and the unit `F.levelUnit` is integral and fixed by the involution. -/
  integral_data :
      IsUnimodular integers T.splitGram ∧ IsIntMatrix integers F.basisMatrix ∧ F.levelUnit.1 ∈
        integers ∧
        star F.levelUnit.1 = F.levelUnit
  /-- The box `F.boxSet` is the group of integral isometries. Its `F.topFloorMeasure`-measure is at
  least the volume of the units of `integers`, and its `F.measureH`-measure is `1`. The close pairs
  are the pairs of integral vectors congruent modulo `F.levelUnit`. The positions `F.positions` are
  the `y⁻¹ * u * y
  * k`, with `u` in `T.besselU` and `k` in `F.congruenceSubgroup`. -/
  volume_le_and_boxSet_closePairs_positions_eq :
      volume P.intUnits ≤ F.topFloorMeasure F.boxSet ∧
      F.boxSet = unitaryLevel integers 1 T.splitGram ∧
      F.measureH F.boxSet = 1 ∧
      F.closePairs = P.congruentPairs 𝔰 F.levelUnit ∧
      F.positions = {y⁻¹ * u * y | (y : T.G) (u ∈ T.besselU)} * F.congruenceSubgroup
  /-- There is a vector `u` such that pairing with `u` reads the coordinate at the last frame vector
  z, and this coordinate of `u` is zero; so `u` is isotropic with h(u, z) = 1. -/
  exists_isotropic : ∃ u : 𝔰.BesselIndex → A,
    star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧ u (𝔰.besselFrame 𝔰.top) = 0

/-- A lattice datum with `m + 1` further hyperbolic pairs is large if its ranks satisfy the bounds
of `zeta_le_and_le_card`, the character of the place is trivial on traces, and the unitary group is
unimodular. -/
class IntegralPlace.IsLargeLatticeData (F : PlaceData ι T (m + 1)) :
  Prop extends P.IsLatticeData F where
  /-- The ideal zeta sum of `P.integers` at `m` has `𝔰.n`-th power at most `1 + 2⁻¹ ^ 𝔰.n`, the
  number `m` is less than `9 * 𝔰.n`, and the orthonormal part of the basis has at least `53 * 𝔰.n`
  vectors. -/
  zeta_le_and_le_card :
      idealZeta P.integers m ^ 𝔰.n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) ∧
      m < 9 * 𝔰.n ∧
      53 * 𝔰.n ≤ Fintype.card ι
  /-- The character of the place is trivial on traces. -/
  psi_add_star (x : A) : P.ψ (x + star x) = 1
  /-- The unitary group is unimodular: some left Haar measure is right invariant. -/
  unimodular : ∃ ν : Measure T.G, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant

omit [IsHermitianUnit T.splitGram] in
/-- Let `T.G` be the unitary group of the form with middle block `T` over the finite place `A`, and
K = `unitaryLevel integers 1 T.splitGram` its subgroup of isometries over the ring of integers.
Let H = `T.besselH` be the fixer of the basis vectors outside `𝔰.κ`, and 𝖴 = `T.besselU` the group
of block upper unitriangular isometries. There is an s-finite measure on `T.G`, carried by H and
invariant under right translation by H, that gives K mass `1` and, for every `y`, gives the set
𝖴 K y⁻¹ mass at most `1`. -/
lemma IntegralPlace.exists_right_invariant_measure_besselH :
    ∃ η : Measure T.G,
      SFinite η ∧
      η (unitaryLevel integers 1 T.splitGram) = 1 ∧
      (∀ᵐ x : T.G ∂η, x ∈ T.besselH) ∧
      (∀ s ∈ T.besselH, η ∗ₘ dirac s = η) ∧
      ∀ y : T.G, η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ unitaryLevel integers 1 T.splitGram} ≤
        1 := by
  -- `ν` is the right Haar measure on the closed subgroup `H` with ν (H ∩ K) = 1, and `η` its
  -- image in the whole group
  let K : Subgroup (U T.splitGram) := unitaryLevel integers 1 T.splitGram
  let H : Subgroup T.G := T.besselH
  have h_closed : IsClosed (H : Set T.G) := isClosed_of_entries_eq_one mem_floorGroup
  have h_emb : MeasurableEmbedding (Subtype.val : H → T.G) :=
    .subtype_coe h_closed.measurableSet
  have h_open : IsOpen (K : Set T.G)⁻¹ := IsOpen.inv unitaryLevel_open_compact.1
  let K₀ : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Subtype.val ⁻¹' (K : Set T.G)⁻¹, unitaryLevel_open_compact.2.inv.preimage_val h_closed⟩,
      1, by rw [h_open.preimage_val.interior_eq]; simp⟩
  let ν : Measure H := (haarMeasure K₀).inv
  let η : Measure T.G := ν.map Subtype.val
  have η_apply (S : Set T.G) : η S = ν (Subtype.val ⁻¹' S) := h_emb.map_apply ν S
  have η_box : η K = 1 :=
    calc η K = haarMeasure K₀ (Subtype.val ⁻¹' (K : Set T.G))⁻¹ := by rw [η_apply, Measure.inv_apply]
      _ = 1 := haarMeasure_self
  have η_right (s : T.G) (hs : s ∈ H) : η ∗ₘ dirac s = η := by
    have h_pres : MeasurePreserving (· * s) η η :=
      (h_emb.measurable.measurePreserving ν).of_semiconj (measurePreserving_mul_right ν ⟨s, hs⟩)
        (fun _ ↦ rfl) (by fun_prop)
    rw [mconv_dirac, h_pres.map_eq]
  -- the `h` in H with `h y ∈ besselU · K` lie in one right coset of H ∩ K
  have η_le (y : T.G) : η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ K} ≤ 1 := by
    rw [← η_box, η_apply, η_apply]
    exact measure_le_of_div_mem fun h ⟨u, hu, huh⟩ ↦ ⟨h, fun k ⟨w, hw, hwk⟩ ↦
      div_mem_unitaryLevel_of_besselU_mul h.prop k.prop hu hw huh hwk⟩
  exact ⟨η, inferInstance, η_box, h_emb.ae_map_iff.mpr (by simp), η_right, η_le⟩

/-- Let `N` in `P.integers` be self-conjugate and let the rank `𝔰.k` of X₀ be `|ι| + 2 m + 1`. Then
the middle block `latticeMiddleGram 𝔰 N` has an integral hyperbolic basis in which the coordinate
at z (the index `inr ()`) of a vector is its coefficient at the second vector `inl 1` of the first
pair. -/
lemma IntegralPlace.exists_isIntMatrix_hyperbolicBasis {N : A} (hN : N ∈ P.integers)
    (hN_star : star N = N) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    ∃ B : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m,
      IsIntMatrix P.integers B.basisMatrix ∧ B.basisMatrix (inr ()) = Pi.single (inl 1) 1 := by
  -- `E` makes the plane of `𝔰.k₀` and z hyperbolic, turns `2 * m` orthonormal vectors into `m`
  -- hyperbolic pairs by means of `c` with `star c * c = -1`, and keeps the others.
  obtain ⟨c, hc, hc_norm⟩ : ∃ c ∈ P.integers, star c * c = -1 := P.isAdelic.exists_norm_neg_one
  have f : SplitIndex m ι ≃ {i : 𝔰.κ // 𝔰.k₀ ≠ i} := equivOfCardEq (by simp +arith [hm])
  let C : Matrix (SplitIndex m ι) (SplitIndex m ι) A :=
    fromBlocks 1 (fromCols 0 (P.element • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 ((-star P.element * c) • 1))
  let E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A :=
    inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ fun i ↦ inl (f i)) *
      fromBlocks !![-1, -N * P.element; 0, 1] 0 0 C
  have E_int : IsIntMatrix P.integers E :=
    .mul (by simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]) (by
      simp [C, hc, hN, IsIntMatrix, data_normalised, mul_mem, Matrix.one_apply, ite_mem,
        IsStarStable.star_mem])
  have E_form : Eᴴ * latticeMiddleGram 𝔰 N * E = planeSumGram (hyperbolicGram (Fin m) 1) := by
    have h_ne (i : SplitIndex m ι) : (f i : 𝔰.κ) ≠ 𝔰.k₀ := (f i).prop.symm
    have h_trace : P.element + star P.element = 1 := P.element_add_star
    rw [gram_mul, gram_inclMatrix]
    -- each entry reduces to `hc_norm`, `h_trace` or `hN_star`
    simp [← Matrix.ext_iff, Matrix.mul_apply, C, latticeMiddleGram, diagonal, h_ne,
      Subtype.val_inj, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, mul_assoc, mul_add, mul_sum,
      sum_add_distrib, Matrix.one_apply]
    grind
  obtain ⟨V, hV, hV_eq⟩ : ∃ V ∈ intGL 𝔰.MiddleIndex P.integers, V.val = latticeMiddleGram 𝔰 N :=
    (isUnimodular_latticeMiddleGram 𝔰 ⟨hN, hN_star⟩).2
  have h_det : P.modulus (latticeMiddleGram 𝔰 N).det = 1 := by rw [← hV_eq, modulus_det_eq_one hV]
  refine ⟨⟨E, E_form, by lia, h_det⟩, E_int, ?_⟩
  simp [E, funext_iff, Matrix.mul_apply, inclMatrix, Matrix.one_apply]

omit [IsHermitianUnit T.splitGram] in
/-- If a hyperbolic basis of the middle block is integral, so is the basis of each floor. -/
lemma IntegralPlace.isIntMatrix_floorBasis {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix) (b : Fin 𝔰.n) :
      IsIntMatrix P.integers (B.floorBasis b) := by
  refine .mul (.mul ?_ ?_) ?_
  · simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]
  · simp [IsIntMatrix, hB _, diagonal, ite_mem]
  · simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]

omit [IsHermitianUnit T.splitGram] in
/-- A combination of the columns of `B.floorBasis b`, the basis of the space of the floor `b`,
vanishes at every basis index whose floor (`floorOf`) is below `b`. -/
lemma HyperbolicBasis.floorBasis_mulVec_eq_zero (B : HyperbolicBasis ι T m) {b : Fin 𝔰.n}
    (v : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) {i : 𝔰.BesselIndex}
    (hi : floorOf i < b) : (B.floorBasis b *ᵥ v) i = 0 := by
  have hb : (b : ℕ) < 𝔰.ϱ + 1 := b.is_lt
  -- the columns of `floorBasis b` involve only basis indices of floor at least `b`
  simp only [floorBasis, ← mulVec_mulVec]
  refine sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (one_apply_ne ?_) _
  rintro rfl
  rcases j with (j | j) | ⟨j, hj⟩ | ⟨j, hj⟩
  · -- an index of X₀ has floor `ϱ + 1`
    exact absurd (hi.trans hb) (lt_irrefl (𝔰.ϱ + 1))
  · -- the index of z has floor `ϱ`
    exact absurd hb (Nat.not_lt.2 hi)
  · exact absurd hi (Nat.not_lt.2 hj)
  · exact absurd hi (Nat.not_lt.2 hj)

omit [DecidableEq ι] in
/-- An integral form `J` takes values in `P.integers` on integral vectors. -/
lemma IntegralPlace.star_dotProduct_mulVec_mem_integers {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : star v ⬝ᵥ J *ᵥ w ∈ P.integers :=
  sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hv i)) (hJ.mulVec hw i)

omit [DecidableEq ι] in
/-- For an integral form `J` and integral vectors `v` and `w`, the matrix of the rank one map
`y ↦ h(w, y) v` is integral, where `h` is the form of `J`. -/
lemma IntegralPlace.isIntMatrix_vecMulVec_star_vecMul {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : IsIntMatrix P.integers (vecMulVec v (star w ᵥ* J)) :=
  fun i j ↦ mul_mem (hv i)
    (sum_mem fun k _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hw k)) (hJ k j))

omit [DecidableEq ι] in
/-- The flat chart `flatChart J β` of the quadric `h(v, v) = δ⁻¹ β` in a hyperbolic plane plus an
integral form `J`, with integral parameter `β`, maps `((t, w), a)` to an integral vector if `t` is a
unit of `P.integers` and `w` and `a` are integral. -/
lemma IntegralPlace.flatChart_mem_intVectors {J : Matrix ι ι A} (hJ : IsIntMatrix P.integers J)
    {β a : skewAdjoint A} (hβ : (β : A) ∈ P.integers) (ha : (a : A) ∈ P.integers)
    {t : Aˣ} (ht : t.val ∈ P.integers) (ht_inv : t⁻¹.val ∈ P.integers)
    {w : ι → A} (hw : w ∈ intVectors P.integers ι) :
    flatChart J β ((t, w), a) ∈ intVectors P.integers (Fin 2 ⊕ ι) := by
  obtain ⟨h_element, -, h_skew_inv, -⟩ := data_normalised (A := A)
  have h_norm : P.skewUnit⁻¹.val * β - star w ⬝ᵥ J *ᵥ w ∈ P.integers :=
    sub_mem (mul_mem h_skew_inv hβ) (star_dotProduct_mulVec_mem_integers hJ hw hw)
  have h_inv : Ring.inverse (star t.val) ∈ P.integers := by
    simpa using isAdelic.toIsStarStable.star_mem ht_inv
  have h_first : Ring.inverse (star t.val) * P.element *
      (P.skewUnit⁻¹.val * β - star w ⬝ᵥ J *ᵥ w) + t * a ∈ P.integers :=
    add_mem (mul_mem (mul_mem h_inv h_element) h_norm) (mul_mem ht ha)
  rintro (i | i)
  · fin_cases i
    · exact h_first
    · exact ht
  · exact hw i


/-- Let `T.splitGram` be unimodular over `P.integers`. Let `u` be an integral vector with
`star u ᵥ* T.splitGram` equal to the dual of the last frame vector z, and with z-coordinate `0`. Let
`e` be integral with z-coordinate `r`, a unit of `P.integers`. Then the scaled Eichler map along `u`
attached to `e` lies in `unitaryLevel P.integers 1 T.splitGram`, the group of integral
isometries. -/
lemma IntegralPlace.topEichler_mem_unitaryLevel_one (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {e : 𝔰.BesselIndex → A}
    (he : e ∈ intVectors P.integers 𝔰.BesselIndex) {r : Aˣ} (hr_inv : r⁻¹.val ∈ P.integers)
    (he_last : e 𝔰.z = r) :
    topEichler hu_dual hu_last e ∈ unitaryLevel P.integers 1 T.splitGram := by
  -- The map is `1 + r⁻¹ (r u h(v, ·) - (v + s u) h(u, ·))` with `r⁻¹`, `v` and `s` integral.
  let z : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame 𝔰.top) 1
  let s : A := star (e - z) ⬝ᵥ T.splitGram *ᵥ e -
    P.element * (star e ⬝ᵥ T.splitGram *ᵥ e - star z ⬝ᵥ T.splitGram *ᵥ z)
  have hJ : IsIntMatrix P.integers T.splitGram := hT.isIntMatrix
  have hz : z ∈ intVectors P.integers 𝔰.BesselIndex := single_mem_intVectors _
  have hv : e - z ∈ intVectors P.integers 𝔰.BesselIndex := sub_mem he hz
  have hs : s ∈ P.integers :=
    sub_mem (star_dotProduct_mulVec_mem_integers hJ hv he) (mul_mem data_normalised.1
      (sub_mem (star_dotProduct_mulVec_mem_integers hJ he he)
        (star_dotProduct_mulVec_mem_integers hJ hz hz)))
  have hru : e 𝔰.z • u ∈ intVectors P.integers 𝔰.BesselIndex := fun i ↦ mul_mem (he 𝔰.z) (hu i)
  have hvs : e - z + s • u ∈ intVectors P.integers 𝔰.BesselIndex :=
    fun i ↦ add_mem (hv i) (mul_mem hs (hu i))
  have h_inv : Ring.inverse (e 𝔰.z) ∈ P.integers := by rwa [he_last, Ring.inverse_unit]
  have h_int : IsIntMatrix P.integers (Ring.inverse (e 𝔰.z) •
      (vecMulVec (e 𝔰.z • u) (star (e - z) ᵥ* T.splitGram) -
        vecMulVec (e - z + s • u) (star u ᵥ* T.splitGram))) :=
    .smul h_inv (.sub (isIntMatrix_vecMulVec_star_vecMul hJ hru hv)
      (isIntMatrix_vecMulVec_star_vecMul hJ hvs hu))
  refine hT.mem_unitaryLevel (one_mem _) ?_
  rw [inv_one, one_smul, coe_topEichler, topEichlerMatrix, add_sub_cancel_left]
  have h_last : e (𝔰.besselFrame 𝔰.top) = e 𝔰.z := by simp
  rw [h_last]
  exact h_int

/-- Let the form be unimodular, let `u` be an integral isotropic vector dual to the last frame
vector z, and let `B` be an integral hyperbolic basis in which the z-coordinate is the coefficient
at the second vector of the first pair. Then there is a measure `θ` on the group of the top floor
(`T.floorGroup 𝔰.ϱ`) that `orbitPoint`, the map `σ ↦ σ⁻¹ z`, carries to the measure
`B.floorQuadricMeasure` of the top quadric, and that gives the group of integral isometries mass at
least the volume of `P.intUnits`, the set of units of the ring of integers. -/
lemma IntegralPlace.exists_measure_floorGroup_top (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix)
    (hB_last : B.basisMatrix (inr ()) = Pi.single (inl 1) 1) :
    ∃ θ : Measure T.G,
      SFinite θ ∧
      (∀ᵐ x : T.G ∂θ, x ∈ T.floorGroup 𝔰.ϱ) ∧
      θ.map (orbitPoint 𝔰.top) = B.floorQuadricMeasure 𝔰.top ∧
      volume P.intUnits ≤ θ (unitaryLevel P.integers 1 T.splitGram) := by
  -- `θ` is the image of the chart measure under the Eichler maps `Φ p` attached to the points
  -- `φ p` of the quadric through z
  let J : Matrix (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m)
      (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m) A := hyperbolicGram (FloorPairs 𝔰.top m) 1
  let β : skewAdjoint A :=
    P.skewUnitMul (T.splitGram (𝔰.besselFrame 𝔰.top) (𝔰.besselFrame 𝔰.top))
  let φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) :
      𝔰.BesselIndex → A := B.floorBasis 𝔰.top *ᵥ flatChart J β p
  let Φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) : T.G :=
    topEichler hu_dual hu_last (φ p)
  have φ_last (t : A) (w) (a : skewAdjoint A) : φ ((t, w), a) 𝔰.z = t := by
    simp [φ, Matrix.mul_apply, mulVec, dotProduct, HyperbolicBasis.floorBasis, inclMatrix,
      flatChart, Matrix.one_apply, hB_last]
  have Φ_meas : Measurable Φ := (measurable_topEichler hu_dual hu_last).comp (by fun_prop)
  have Φ_orbit (t : A) (w) (a : skewAdjoint A) (ht : IsUnit t) :
      orbitPoint 𝔰.top (Φ ((t, w), a)) = φ ((t, w), a) := by
    have hJ : Jᴴ = J := by
      simp [J, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
    refine orbitPoint_topEichler hu_dual hu_last ?_ (by simpa [φ_last])
    rw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, B.gram_floorBasis,
      form_flatChart hJ ht]
    simp [β]
  -- integral parameters whose first coordinate is a unit of `integers` give integral isometries
  have Φ_box : (intUnits ×ˢ SetLike.coe (intVectors P.integers _)) ×ˢ
      {a : skewAdjoint A | a.val ∈ P.integers} ⊆ Φ ⁻¹' unitaryLevel P.integers 1 T.splitGram := by
    rintro ⟨⟨_, w⟩, a⟩ ⟨⟨⟨ht, t, ht_inv, rfl⟩, hw⟩, ha⟩
    have hJ : IsIntMatrix P.integers J := by simp [J, IsIntMatrix, Matrix.one_apply, ite_mem]
    obtain ⟨-, h_skew, -⟩ := data_normalised (A := A)
    have hβ : (β : A) ∈ P.integers := mul_mem h_skew (hT.isIntMatrix _ _)
    have φ_int : φ ((t, w), a) ∈ intVectors P.integers 𝔰.BesselIndex :=
      (isIntMatrix_floorBasis hB _).mulVec (flatChart_mem_intVectors hJ hβ ha ht ht_inv hw)
    exact topEichler_mem_unitaryLevel_one hT hu hu_dual hu_last φ_int ht_inv (φ_last t w a)
  refine ⟨(volume.prod P.skewMeasure).map Φ, inferInstance, ?_, ?_, ?_⟩
  · refine (ae_map_iff Φ_meas.aemeasurable measurableSet_floorGroup).2 (.of_forall fun p ↦ ?_)
    exact topEichler_mem_floorGroup hu_dual hu_last fun i hi ↦ B.floorBasis_mulVec_eq_zero _ hi
  · have h_chart : B.floorQuadricMeasure 𝔰.top = (volume.prod P.skewMeasure).map φ :=
      Measure.map_map (by fun_prop) (by fun_prop)
    rw [Measure.map_map (by fun_prop) Φ_meas, h_chart]
    -- the first coordinate is almost always a unit
    refine map_congr ?_
    filter_upwards [quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)]
      with ⟨⟨t, w⟩, a⟩ ht using Φ_orbit t w a ht
  · grw [← le_map_apply Φ_meas.aemeasurable, ← Φ_box]
    simp [volume_eq_prod, isOpen_isCompact_volume_intVectors, data_normalised]


/-- At the finite place `P`, let `N` be in `P.integers` with `star N = N`, let `g` be a unit of `A`
in `P.integers` with `star g = g`, and let the rank `𝔰.k` of X₀ be `|ι| + 2 m + 1`. Then the matrix
`latticeMiddleGram 𝔰 N` has a place datum `F : PlaceData ι (latticeMiddleGram 𝔰 N) m` with
`P.IsLatticeData F` and `F.levelUnit = g`. -/
theorem IntegralPlace.exists_isLatticeData {N : A}
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram] (hN : N ∈ integers ∧ star N = N)
    (hg : g.val ∈ integers ∧ star g.val = g) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    ∃ F : PlaceData ι (latticeMiddleGram 𝔰 N) m, P.IsLatticeData F ∧ F.levelUnit = g := by
  let T : 𝔰.Form A := latticeMiddleGram 𝔰 N
  let K : Subgroup T.G := unitaryLevel integers 1 T.splitGram
  have h_unimod : IsUnimodular integers T.splitGram :=
    (isUnimodular_latticeMiddleGram 𝔰 hN).splitGram
  -- pairing with `x` reads the coordinate at z
  let x : 𝔰.BesselIndex → A := Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)
  have hx : x ∈ intVectors integers 𝔰.BesselIndex := fun i ↦ by simp [x, Pi.single_apply, ite_mem]
  have hx_dual : star x ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 := by
    simp [x, T, splitGram, latticeMiddleGram, diagonal, funext_iff]
  have hx_last : x (𝔰.besselFrame 𝔰.top) = 0 := by simp [x]
  obtain ⟨B, hB, hB_last⟩ := exists_isIntMatrix_hyperbolicBasis hN.1 hN.2 hm
  obtain ⟨θ, _, θ_mem, θ_map, θ_box⟩ :=
    exists_measure_floorGroup_top h_unimod hx hx_dual hx_last hB hB_last
  obtain ⟨η, _, η_box, η_spec⟩ := exists_right_invariant_measure_besselH (T := T)
  let F : PlaceData ι T m :=
    { B with
      topFloorMeasure := θ
      measureH := η
      levelUnit := g
      closePairs := P.congruentPairs 𝔰 g
      boxSet := K
      positions := {y⁻¹ * u * y | (y : T.G) (u ∈ T.besselU)} * unitaryLevel integers g T.splitGram
      neZero_measureH := ⟨fun h ↦ by simp [h] at η_box⟩
      topFloorMeasure_mem_and_map_eq := ⟨θ_mem, θ_map⟩
      measureH_mem_and_invariant_and_le_one := η_spec
      star_levelUnit := hg.2
      isOpen_closePairs_and_zero_mem_and_isCompact_closure :=
        isOpen_congruentPairs_and_isCompact_closure
      isCompact_boxSet_and_measurableSet_positions :=
                                            ⟨unitaryLevel_open_compact.2,
                                              unitaryLevel_open_compact.1.mul_left.measurableSet⟩ }
  exact ⟨F, ⟨⟨h_unimod, hB, hg⟩, ⟨θ_box, rfl, η_box, rfl, rfl⟩, x, hx_dual, hx_last⟩, rfl⟩

/-! ### Large lattice data: gauges and masses -/

namespace IntegralPlace.IsLargeLatticeData

variable {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]

/-- The close pairs of a large lattice datum are the pairs of integral vectors congruent modulo the
level. -/
theorem closePairs_eq : F.closePairs = P.congruentPairs 𝔰 F.levelUnit := by
  obtain ⟨-, -, -, h_close, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  exact h_close

/-- An integral unit `α` of `A` has `modulus α ≤ 1`, so `2 ≤ 2 / modulus α`. -/
lemma two_le_two_div_modulus {α : Aˣ} (hα : α.val ∈ integers) : 2 ≤ 2 / P.modulus α := by
  grw [modulus_le_one α hα, div_one]

/-- For a unit `α` of `A`, the inverse modulus of `α ^ j` is at most `(2 / modulus α) ^ j`. -/
lemma inv_modulus_pow_le (α : Aˣ) (j : ℕ) : (P.modulus (α ^ j).val)⁻¹ ≤ (2 / P.modulus α) ^ j := by
  grw [← one_le_two]
  simp [ENNReal.inv_pow]

include h in
/-- Let `F` be a large lattice datum with `m + 1` further pairs, so that the ideal zeta sum
`ζ = idealZeta P.integers m` is at most 2, and let `α` be an integral unit of `A`. The bound
`ζ * modulus (α ^ j) ^ (-n)`, which occurs for masses on quadrics, is at most `(2 / modulus α) ^ k`
if `j * n + 1 ≤ k`. -/
lemma idealZeta_mul_inv_modulus_pow_le {α : Aˣ} (hα : α.val ∈ integers) {j n k : ℕ}
    (hk : j * n + 1 ≤ k) :
    idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ n ≤ (2 / P.modulus α) ^ k := by
  have h_two : 2 ≤ 2 / P.modulus α := two_le_two_div_modulus hα
  have h_zeta : idealZeta P.integers m ≤ 2 := le_two_of_pow_le_ofReal h.zeta_le_and_le_card.1
  calc idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ n
    _ ≤ 2 / P.modulus α * ((2 / P.modulus α) ^ j) ^ n := by
      grw [h_zeta.trans h_two, inv_modulus_pow_le]
    _ = (2 / P.modulus α) ^ (j * n + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (2 / P.modulus α) ^ k := pow_le_pow_right₀ (one_le_two.trans h_two) hk

/-- The box of a large lattice datum is the group of integral isometries. -/
theorem boxSet_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  simp only [h.volume_le_and_boxSet_closePairs_positions_eq]

include h in
/-- If `F` is a large lattice datum (`P.IsLargeLatticeData F`), the Gram matrix `T.splitGram` is
hermitian and invertible over `integers`, that is, unimodular. -/
theorem isUnimodular_splitGram : IsUnimodular integers T.splitGram :=
  h.integral_data.1

/-- At a large lattice datum the basis matrix has entries in `integers`. -/
theorem isIntMatrix_basisMatrix : IsIntMatrix integers F.basisMatrix := by
  simp only [h.integral_data]

include h in
/-- At a large lattice datum with `m + 1` further hyperbolic pairs, the ideal zeta sum of
`P.integers` at `m` is at most `2`. -/
theorem idealZeta_le_two : idealZeta P.integers m ≤ 2 :=
  le_two_of_pow_le_ofReal h.zeta_le_and_le_card.1

include h in
/-- At a large lattice datum the form `T.splitGram` takes integral values on integral vectors. -/
theorem star_dotProduct_splitGram_mulVec_mem {v w : 𝔰.BesselIndex → A}
    (hv : v ∈ intVectors integers 𝔰.BesselIndex) (hw : w ∈ intVectors integers 𝔰.BesselIndex) :
    star v ⬝ᵥ T.splitGram *ᵥ w ∈ integers :=
  sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hv i))
    (h.isUnimodular_splitGram.isIntMatrix.mulVec hw i)

include h in
/-- The quadrics of a block. The place datum has m + 1 further hyperbolic pairs, so a block has rank
2 m + 4. Its volume disintegrates along the standard form into an s-finite kernel, and on each
quadric the points y with u y integral, u a unit, have mass at most ζ |u|^(-(2 m + 3)), where ζ is
the ideal zeta sum `idealZeta P.integers m`. -/
lemma exists_kernel_isDisintegration_coordinateBox_le :
    ∃ q : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel q ∧
      IsDisintegration volume 1 q ∧
      ∀ (β : skewAdjoint A) (u : Aˣ),
        q β (coordinateBox (Fin F.blockRank) {x : A | u.val * x ∈ P.integers}) ≤
          idealZeta P.integers m * (P.modulus u)⁻¹ ^ (2 * m + 3) :=
  exists_kernel_isDisintegration_le h.psi_add_star h.idealZeta_le_two
    (Fintype.card_fin _) (by lia)

/-- For a large lattice datum `F`, the elements of `F.productDifferences` are integral. These are
the numbers (h(ω₁, ω'₁) - h(ω₂, ω'₂)) / g, where g = `F.levelUnit`, h is the form `T.splitGram`, and
(ω₁, ω₂), (ω'₁, ω'₂) are pairs in `F.closePairs`. -/
lemma mem_of_mem_productDifferences {c : A} (hc : c ∈ F.productDifferences) : c ∈ P.integers := by
  obtain ⟨z, hz, z', hz', rfl⟩ : ∃ z ∈ F.closePairs, ∃ z' ∈ F.closePairs,
      c = F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2) := hc
  rw [closePairs_eq] at hz hz'
  obtain ⟨hz_int, hz_cong⟩ := hz
  obtain ⟨hz'_int, hz'_cong⟩ := hz'
  obtain ⟨-, -, hg, -⟩ := h.integral_data
  -- Write `z.1 - z.2 = g • b` and `z'.1 - z'.2 = g • d` with `b` and `d` integral.
  let b : 𝔰.BesselIndex → A := F.levelUnit⁻¹.val • (z.1 - z.2)
  let d : 𝔰.BesselIndex → A := F.levelUnit⁻¹.val • (z'.1 - z'.2)
  have h_gap : F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2) =
      star z.1 ⬝ᵥ T.splitGram *ᵥ d + star b ⬝ᵥ T.splitGram *ᵥ z'.1 -
        F.levelUnit * star b ⬝ᵥ T.splitGram *ᵥ d := by
    have h_star : star F.levelUnit⁻¹.val = F.levelUnit⁻¹.val := by
      simp [← inverse_star_unit, F.star_levelUnit]
    simp only [b, d, mulVec_sub, mulVec_smul, star_smul, star_sub, h_star, smul_sub,
      dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    grind [F.levelUnit.mul_inv]
  rw [h_gap]
  exact sub_mem (add_mem (h.star_dotProduct_splitGram_mulVec_mem hz_int hz'_cong)
    (h.star_dotProduct_splitGram_mulVec_mem hz_cong hz'_int))
    (mul_mem hg (h.star_dotProduct_splitGram_mulVec_mem hz_cong hz'_cong))

/-- Let `F` be a large lattice datum, `x` an integral isometry, and `z = y⁻¹ u y k` with `u` in
`T.besselU` and `k` in `F.congruenceSubgroup`. Let `v` have `ϱ` rows, and let `σ` split
`F.FreeIndex` into `3 ϱ` excepted indices and `d` others, listed by `σ ∘ inr`. There is a matrix `V`
invertible over the integers such that every integral combination `ω` of its columns at these `d`
indices is in `F.commonVectors x z v`: `v ω = 0`, and (x⁻¹ w, (x z)⁻¹ w) is a close pair for the
vector `w = F.orthonormalPart *ᵥ ω`. -/
lemma exists_intGL_mulVec_mem_commonVectors {x y u k : T.G}
    (hx : x ∈ unitaryLevel integers 1 T.splitGram)
    (hu : u ∈ T.besselU) (hk : k ∈ F.congruenceSubgroup) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A)
    {d : ℕ} (σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin d ≃ F.FreeIndex) :
    ∃ V ∈ intGL F.FreeIndex P.integers, ∀ t ∈ intVectors P.integers (Fin d),
      V.val.submatrix id (σ ∘ inr) *ᵥ t ∈ F.commonVectors x (y⁻¹ * u * y * k) v := by
  -- A column operation `V` clears `3 ϱ` rows outside `3 ϱ` columns: the rows of `v`, the last `ϱ`
  -- rows of `N`, and the first `ϱ` rows of `(u⁻¹ - 1) N`. `Y` has the other columns.
  let N : Matrix 𝔰.BesselIndex F.FreeIndex A := (y * x⁻¹).val.val * F.orthonormalPart
  let C : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) F.FreeIndex A :=
    fromRows v (N ∘ inr ∘ inr ⊕ᵥ ((u⁻¹.val.val - 1) * N) ∘ inl)
  obtain ⟨V, hV, h_clear⟩ := isAdelic.isValuationPair.exists_mul_clear_cols C
    (.trans .inl σ.toEmbedding)
  let Y : Matrix F.FreeIndex (Fin d) A := V.val.submatrix id (σ ∘ inr)
  have h_zero (a : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (j : Fin d) : (C * Y) a j = 0 :=
    h_clear a (σ (inr j)) (by simp)
  have h_orth : v * Y = 0 := ext fun a ↦ h_zero (inl a)
  -- `u⁻¹` fixes the columns of `N Y`: off the first rows it is the identity except in the last
  -- columns (`apply_inr_of_mem_besselU`), and these meet the last rows of `N Y`, which vanish
  have h_fix : (u⁻¹.val.val - 1) * N * Y = 0 := by
    ext (i | i) j
    · exact h_zero (inr (inr i)) j
    · have h_last (a : Fin 𝔰.ϱ) : (N * Y) (eStar a) j = 0 := h_zero (inr (inl a)) j
      have hu_inv : u⁻¹ ∈ T.besselU := inv_mem hu
      generalize u⁻¹ = u' at hu_inv ⊢
      simp [Matrix.mul_assoc, Matrix.mul_apply (N := N * Y), apply_inr_of_mem_besselU hu_inv, h_last,
        Matrix.one_apply]
  -- so `(x z)⁻¹ = k⁻¹ y⁻¹ u⁻¹ y x⁻¹` acts on the columns as `k⁻¹ x⁻¹`
  let W : Matrix 𝔰.BesselIndex (Fin d) A := x⁻¹.val.val * (F.orthonormalPart * Y)
  have h_act : (x * (y⁻¹ * u * y * k))⁻¹.val.val * (F.orthonormalPart * Y) = k⁻¹.val.val * W := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h_fix
    calc
      _ = (k⁻¹ * y⁻¹).val.val * (u⁻¹.val.val * (N * Y)) := by simp [N, Matrix.mul_assoc]
      _ = (k⁻¹ * y⁻¹).val.val * (N * Y) := by rw [h_fix]
      _ = k⁻¹.val.val * W := by simp [N, W, Matrix.mul_assoc]
  have h_int : IsIntMatrix integers W :=
    (inv_mem hx).1.isIntMatrix.mul (by simp [Matrix.mul_apply, h.isIntMatrix_basisMatrix _, Y,
      hV.isIntMatrix _, IsIntMatrix, mul_mem, sum_mem])
  have h_cong : IsIntMatrix integers (F.levelUnit⁻¹.val • (W - k⁻¹.val.val * W)) := by
    simpa [← smul_neg, Matrix.sub_mul, Units.smul_def] using ((inv_mem hk).2.mul h_int).neg
  refine ⟨V, hV, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [mulVec_mulVec, h_orth, zero_mulVec]
  · rw [IsShortFrom, closePairs_eq]
    simp only [mulVec_mulVec]
    rw [h_act]
    exact ⟨h_int.mulVec ht, by simpa only [smul_mulVec, sub_mulVec] using h_cong.mulVec ht⟩
/-- Let `F` be a large lattice datum, `α` an integral unit of `A`, and `S` the sizes for which size
`j` means that `α ^ j * c` is integral. Let `x` be an integral isometry (`F.boxSet`), `z` a product
`y⁻¹ u y k` with `u` in `T.besselU` and `k` in `F.congruenceSubgroup` (`F.positions`), and
W = `F.commonVectors x z v`. Some measurable φ is an `IsCommonBound` with loss `2 / P.modulus α`:
φ(w) bounds 1 / vol ⟨w, W⟩ and the volume of the `c` with ⟨c w, W⟩ ⊆ `F.productDifferences`, and the
integral of `φ ^ F.volumeExponent` over the vectors of size `j` is at most
`(2 / P.modulus α) ^ (99 * 𝔰.n * (j + 1))`. -/
lemma exists_isCommonBound {α : Aˣ} (hα : α.val ∈ integers) {S : Size T}
    (hS : ∀ j : ℕ, S.ofSize j = {c : A | α ^ j * c ∈ integers}) {x z : T.G} (hx : x ∈ F.boxSet)
    (hz : z ∈ F.positions) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A) :
    ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound S (2 / P.modulus α) (F.commonVectors x z v) φ := by
  -- Take for φ(u) the content index of `Yᴴ u`, where the integral combinations of the columns of
  -- `Y` are common vectors.
  obtain ⟨-, hm, h_card⟩ := h.zeta_le_and_le_card
  simp only [h.volume_le_and_boxSet_closePairs_positions_eq] at hx hz
  obtain ⟨_, ⟨y, n, hn, rfl⟩, k, hk, rfl⟩ := Set.mem_mul.1 hz
  have σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin (F.volumeExponent + (m + 5)) ≃ F.FreeIndex :=
    equivOfCardEq <| by
      simp only [volumeExponent, Fintype.card_sum, Fintype.card_fin]
      lia
  obtain ⟨V, hV, h_common⟩ : ∃ V ∈ intGL F.FreeIndex P.integers,
      ∀ t ∈ intVectors P.integers (Fin (F.volumeExponent + (m + 5))),
        V.val.submatrix id (σ ∘ inr) *ᵥ t ∈ F.commonVectors x (y⁻¹ * n * y * k) v :=
    h.exists_intGL_mulVec_mem_commonVectors hx hn hk v σ
  set Y : Matrix F.FreeIndex (Fin (F.volumeExponent + (m + 5))) A := V.val.submatrix id (σ ∘ inr)
  have h_adj (u : F.FreeIndex → A) (t : Fin (F.volumeExponent + (m + 5)) → A) :
      star u ⬝ᵥ Y *ᵥ t = star (Yᴴ *ᵥ u) ⬝ᵥ t := by
    simp [star_mulVec, dotProduct_mulVec]
  refine ⟨fun u ↦ P.contentIndex 0 (Yᴴ *ᵥ u), by fun_prop, fun u ↦ le_iInf fun h_unit ↦ ?_,
    fun u ↦ le_iInf fun _ ↦ measure_mono fun c hc i ↦ ?_, fun j ↦ ?_⟩
  · -- if `t` is the content of `Yᴴ u`, the products of `u` with common vectors fill
    -- `star t • integers`
    obtain ⟨t, r, hr, hrt, ht⟩ : ∃ t : Aˣ, ∃ r ∈ intVectors integers _, r ⬝ᵥ Yᴴ *ᵥ u = t ∧
        ∀ c : A, (∀ j, c * (Yᴴ *ᵥ u) j ∈ integers) ↔ t * c ∈ integers := exists_content h_unit
    have h_vol : P.modulus (star t).val ≤ volume
        ((fun w : F.FreeIndex → A ↦ star u ⬝ᵥ w) '' F.commonVectors x (y⁻¹ * n * y * k) v) := by
      refine modulus_le_volume fun a ha ↦ ⟨Y *ᵥ (a • star r), h_common _ fun i ↦ ?_, ?_⟩
      · exact mul_mem ha (isAdelic.toIsStarStable.star_mem (hr i))
      · simp [star_dotProduct_star, h_adj, hrt, mul_comm]
    simpa [ht] using ENNReal.inv_le_inv.2 h_vol
  · -- test the condition on `c` at the `i`-th column of `Y`
    have h_mem : star (c • u) ⬝ᵥ Y *ᵥ Pi.single i 1 ∈ integers :=
      h.mem_of_mem_productDifferences (hc _ (h_common _ (single_mem_intVectors i)))
    have h_star : c * (Yᴴ *ᵥ u) i = star (star (c • u) ⬝ᵥ Y *ᵥ Pi.single i 1) := by
      rw [h_adj, dotProduct_single, mul_one, Pi.star_apply, star_star, mulVec_smul]
      rfl
    rw [h_star]
    exact isAdelic.toIsStarStable.star_mem h_mem
  · simp only [Size.vecsOfSize, hS]
    calc
      _ ≤ idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ (3 * 𝔰.ϱ + (m + 5)) :=
        lintegral_contentIndex_pow_le h.idealZeta_le_two σ 0 (α ^ j) hV
          ⟨by simp +arith, Fintype.card_fin _, by lia⟩
      _ ≤ (2 / P.modulus α) ^ (99 * 𝔰.n * (j + 1)) :=
        h.idealZeta_mul_inv_modulus_pow_le hα (by rw [Shape.n] at hm ⊢; nlinarith)

/-- The gauge of scale `α` at a large lattice datum, for an integral self-conjugate unit `α` of `A`:
a number `x` has size `j` if `α ^ j * x` is integral, and the field `loss` is `2 / P.modulus α`. -/
@[simp]
def gauge (α : Aˣ := 1) (hα : α.1 ∈ integers := by simp)
    (sα : star α.1 = α := by simp [*] <;> ring) :
    Gauge F where
  ofSize j := {x : A | α ^ j * x ∈ integers}
  loss := 2 / P.modulus α
  mul_mem_ofSize hx hy := by grind [integers.mul_mem hx hy]
  sum_mem_ofSize := by simp_all [pow_succ', mul_assoc, mul_sum, mul_mem, sum_mem]
  neg_mem_iff_and_star_mem_iff := by
             refine ⟨by simp, fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> simpa [sα] using isAdelic.1.1 hx
  zero_one_mem_ofSize := by simp [pow_mem hα]
  splitGram_and_inv_mem := by
          simp [hα, h.integral_data.1.isIntMatrix _,
            h.integral_data.1.isUnit_det_and_isIntMatrix_inv.2 _, mul_mem]
  isCompact_ofSize j := isCompact_O.preimage_smul (α ^ j)
  two_le_loss := two_le_two_div_modulus hα
  loss_ne_top := by simp [div_eq_top]
  pairs_le := h.zeta_le_and_le_card.2.1
  one_le_kernelBound := by simp [data_normalised]
  levelUnit_mem_ofSize := by simp [hα, h.integral_data, mul_mem]
  hasMatrixSize_basisMatrix := by simp [hα, h.integral_data.2.1 _, Size.HasMatrixSize, mul_mem]
  traceOne_div_mem_ofSize := by simp [hα, data_normalised, mul_mem]
  hasMatrixSize_boxSet := by
          simp_all [h.volume_le_and_boxSet_closePairs_positions_eq, unitaryLevel, mem_intGL,
            -Sum.forall, Size.HasMatrixSize, mul_mem]
  mem_vecsOfSize_of_mem_closePairs ω₁ ω₂ hω := by
    rw [closePairs_eq] at hω
    exact ⟨fun i ↦ mul_mem (pow_mem hα 1) (hω.1 i), fun i ↦ mul_mem (pow_mem hα 1) (hω.2 i)⟩
  exists_unit_smul_mem_closePairs i hM := by
    -- Take `c = α ^ (i + 1)`: one factor `α` clears the denominator `g`, the others those of the
    -- vectors.
    have h_inv : (α : A) ^ (i + 2) * (α ^ (i + 1))⁻¹.val = α := by
      rw [pow_succ', mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one]
    refine ⟨α ^ (i + 1), by rwa [Set.mem_ofPred, h_inv], fun ω₁ h₁ ω₂ h₂ ↦ ?_⟩
    rw [closePairs_eq]
    refine ⟨fun k ↦ by simpa [pow_succ', mul_assoc] using mul_mem hα (h₁ k), fun k ↦ ?_⟩
    convert integers.mul_mem hM (integers.sub_mem (h₁ k) (h₂ k)) using 1
    simp
    ring
  modulus_le j u hu := (inv_modulus_pow_le α j).trans'
         (by simpa [mul_comm] using modulus_le_one (α ^ j * u) hu)
  volume_ofSize_le j := (volume_setOf_mul_mem (α ^ j)).trans_le <| (inv_modulus_pow_le α j).trans <|
    by
           bound [one_le_two.trans (two_le_two_div_modulus hα)]
  two_mul_blockRank_le := by
    obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
    simp only [blockRank]
    lia
  exists_blockKernel := by
                 obtain ⟨l, h_sfinite, h_dis, h_mass⟩ :=
                   h.exists_kernel_isDisintegration_coordinateBox_le
                 exact ⟨l, h_sfinite, h_dis, fun β j ↦
                   (h_mass β (α ^ j)).trans
                     (h.idealZeta_mul_inv_modulus_pow_le hα (by simp only [blockRank]; nlinarith))⟩
  exists_commonBound _ hx _ hz := h.exists_isCommonBound hα (fun _ ↦ rfl) hx hz

/-- At a large lattice datum, let `y` and `γ⁻¹ y` be near at `l`: elements of
`partialUnitriangularGroup l` move them into the group of integral isometries. Then the leading
minors of order `j ≤ l` of the matrix of the products `h(f_a, γ f_b)` of the frame vectors are
integral. -/
theorem leadingMinor_mem_of_isNear {l : ℕ} {γ y : T.G} (hy : F.IsNear l y)
    (hγy : F.IsNear l (γ⁻¹ * y)) {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (γ.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)) j ∈ P.integers := by
  -- In the gauge of scale `1` every size means integral.
  simpa [gauge] using
    (h.gauge 1 (one_mem P.integers) (star_one A)).leadingMinor_mem_ofSize_of_isNear hy hγy hj

include h in
/-- At a large lattice datum `F`, let `g` be an integral self-conjugate unit of `A`, `a < 𝔰.ϱ`, and
`S` a subgroup of the unipotent group `unipotentBelow a` of the floors below `a`. Some `u ∈ S` moves
the point `P.heisenbergElem a (v, β)` of the Heisenberg group of floor `a` into the congruence
subgroup `unitaryLevel integers g T.splitGram` exactly when every entry of `g⁻¹ * v` and also
`g⁻¹ * β` are integral. -/
lemma exists_mul_heisenbergElem_mem_unitaryLevel_iff
    (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ) {S : Subgroup T.G}
    (hS : S ≤ unipotentBelow a) (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A)
    (β : skewAdjoint A) :
    (∃ u ∈ S, u * P.heisenbergElem (T := T) a (v, β) ∈ unitaryLevel integers g T.splitGram) ↔
      (∀ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, g⁻¹.val * v i ∈ integers) ∧
      g⁻¹.val * (β : A) ∈ integers := by
  -- Write the extension of `v` by zero as `g • w`; then `v / g` is integral if and only if `w` is.
  obtain ⟨w, hw⟩ : ∃ w : 𝔰.BesselIndex → A, g • w = inclMatrix A Subtype.val *ᵥ v :=
    MulAction.surjective g _
  have h_int : (∀ i, g⁻¹.val * v i ∈ integers) ↔ w ∈ intVectors integers 𝔰.BesselIndex := by
    rw [← inv_smul_smul g w, hw]
    simp [inclMatrix_val_mulVec, dite_mem, intVectors, Units.smul_def]
  obtain ⟨hg_mem, hg_star⟩ := hg
  rw [h_int]
  constructor
  · -- In the gauge of scale `1`, the column of `e*_a` gives `w` and `(β - τ h(v, v)) / g`.
    rintro ⟨u, hu, -, h_cong⟩
    obtain ⟨hw_int, hβ⟩ := h.gauge.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem (i := 0) (u := g)
      (t := (v, β)) ⟨u, hS hu, fun i ↦ by simpa [Units.smul_def] using h_cong i (eStar a)⟩
    rw [← hw] at hw_int hβ
    replace hw_int : w ∈ intVectors integers 𝔰.BesselIndex := fun i ↦ by
      simpa [Units.smul_def] using hw_int i
    replace hβ : g⁻¹.val * (β : A) - P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by
      simpa [Units.smul_def, mulVec_smul, hg_star, mul_sub, mul_left_comm, mul_assoc] using hβ
    have h_form : P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by
      simp [data_normalised, mul_mem, hg_mem, h.star_dotProduct_splitGram_mulVec_mem hw_int hw_int]
    exact ⟨hw_int, by simpa using add_mem hβ h_form⟩
  · -- Take `u = 1`: with `e = e_a`, the Eichler map minus `1`, divided by `g`, is
    -- `(w - s e) h(e, ·) - e h(w, ·)` with `s` integral.
    rintro ⟨hw_int, hβ⟩
    let e : 𝔰.BesselIndex → A := Pi.single (inl a) 1
    let s : A := P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w - g⁻¹.val * (β : A)
    have hJ : IsIntMatrix integers T.splitGram := h.isUnimodular_splitGram.isIntMatrix
    have he : e ∈ intVectors integers 𝔰.BesselIndex := single_mem_intVectors _
    have hs : s ∈ integers := sub_mem (mul_mem (mul_mem data_normalised.1 hg_mem)
      (h.star_dotProduct_splitGram_mulVec_mem hw_int hw_int)) hβ
    have hws : w - s • e ∈ intVectors integers 𝔰.BesselIndex :=
      fun i ↦ sub_mem (hw_int i) (mul_mem hs (he i))
    have h_param : P.element * star (g • w) ⬝ᵥ T.splitGram *ᵥ (g • w) - (β : A) = g * s := by
      simp [s, Units.smul_def, mulVec_smul, hg_star, mul_sub, mul_left_comm, mul_assoc]
    have h_eichler : eichlerMap T.splitGram e (-(g • w)) (g * s) - 1 =
        g • (vecMulVec (w - s • e) (star e ᵥ* T.splitGram) -
          vecMulVec e (star w ᵥ* T.splitGram)) := by
      ext i j
      simp only [eichlerMap, Units.smul_def, star_neg, star_smul, hg_star, neg_vecMul, smul_vecMul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨1, S.one_mem, h.isUnimodular_splitGram.mem_unitaryLevel hg_mem ?_⟩
    simp only [one_mul, TraceOne.heisenbergElem, ← hw]
    change IsIntMatrix integers (g⁻¹ • (eichlerMap T.splitGram e (-(g • w)) _ - 1))
    rw [h_param, h_eichler, inv_smul_smul]
    exact .sub (isIntMatrix_vecMulVec_star_vecMul hJ hws he)
      (isIntMatrix_vecMulVec_star_vecMul hJ he hw_int)

/-- For a large lattice datum, an integral self-conjugate unit `g` of `A`, `a < ϱ` and a subgroup
`S` of the unipotent group `unipotentBelow a` of the floors below `a`, the set `S·K(g)` has mass
`F.floorModulus a g = modulus g ^ (𝔰.k + 1 + 2(ϱ − a − 1) + 1/2)` for the measure
`heisenbergMeasure a` of the Heisenberg group of floor `a`. -/
theorem heisenbergMeasure_eq_floorModulus (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ)
    {S : Subgroup T.G} (hS : S ≤ unipotentBelow a) :
    heisenbergMeasure a
        {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      F.floorModulus a g := by
  -- `heisenbergMeasure a` is the image of `dv dβ` under the Heisenberg chart, and the preimage of
  -- `S·K(g)` is a box.
  have h_chart : P.heisenbergElem (T := T) a ⁻¹'
      {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      Set.univ.pi (fun _ ↦ {x : A | g⁻¹.val * x ∈ integers}) ×ˢ
        {β : skewAdjoint A | g⁻¹.val * (β : A) ∈ integers} := by
    ext ⟨v, β⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred, mul_one, Set.mem_prod, Set.mem_univ_pi] using
      h.exists_mul_heisenbergElem_mem_unitaryLevel_iff hg a hS v β
  have h_star : star g⁻¹.val = g⁻¹.val := by simp [← inverse_star_unit, hg]
  -- each coordinate of floor above `a` contributes `modulus g`, and `β` contributes
  -- `modulus g ^ (1 / 2)`
  rw [heisenbergMeasure, dite_eq_left a.is_lt,
    map_apply (by fun_prop) measurableSet_exists_mul_mem_level, h_chart, prod_prod,
    skewMeasure_setOf_mul_mem g⁻¹ h_star, volume_pi_pi, prod_const, Finset.card_univ,
    card_subtype_succ_le_floorOf_eq]
  simp [floorModulus, inv_rpow]

/-- For a large lattice datum `F` (`P.IsLargeLatticeData F`), a self-conjugate unit `g` of `A` in
`integers`, and `j ≤ 𝔰.ϱ` (the number of hyperbolic planes), the convolution
`ascConv heisenbergMeasure j` of the Heisenberg measures `heisenbergMeasure l`, `l < j`, gives the
congruence subgroup `unitaryLevel integers g T.splitGram` the mass `∏ l < j, F.floorModulus l g`.
Each factor is
|g|^(r+1/2), where r is the rank of the vector part of floor `l`. -/
theorem ascConv_unitaryLevel (hg : g.val ∈ integers ∧ star g.val = g) (j : ℕ) (hj : j ≤ 𝔰.ϱ) :
    ascConv heisenbergMeasure j (unitaryLevel integers g T.splitGram : Set (U T.splitGram)) =
      ∏ l ∈ Finset.range j, F.floorModulus l g := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    -- unfolding splits off the factor `heisenbergMeasure j`, of mass `F.floorModulus j g`
    rw [prod_range_succ, ← ih (by lia), ← heisenbergMeasure_eq_floorModulus hg ⟨j, hj⟩ le_rfl,
      ← ascConv_mconv_unfolding]
    simp [ascConv]

variable {c : T.G} {θ : Measure T.G} [SFinite θ]

/-- Unfolding over all floors. Let `F` be a large lattice datum and `g` a self-conjugate unit of `A`
in `integers`. Write `K(g) = unitaryLevel integers g T.splitGram`. Then the convolution
`ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ` gives the coset `K(g) c⁻¹` the mass
`∏ l < 𝔰.ϱ, F.floorModulus l g` times the `θ`-mass of `𝖴 K(g) c⁻¹`. Here `𝖴` is the Bessel unipotent
group `T.besselU`. -/
theorem ascConv_mconv_unitaryLevel_coset (hg : g.val ∈ integers ∧ star g.val = g) :
    (ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ)
        {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l g) *
        θ {y : T.G | ∃ u ∈ T.besselU, u * (y * c) ∈ unitaryLevel integers g T.splitGram} := by
  -- The two top floors contribute the unit mass at `1`.
  have h_top : ascConv (T := T) heisenbergMeasure (𝔰.ϱ + 2) = ascConv heisenbergMeasure 𝔰.ϱ := by
    simp [ascConv]
  rw [ascConv_mconv_unfolding, h_top, h.ascConv_unitaryLevel hg 𝔰.ϱ le_rfl]
  simp [unipotentBelow_eq_besselU]

/-- For a large lattice datum `F` at a finite place, the box `F.boxSet`, which is the group of
integral isometries, has `F.groupMeasure`-mass at most `1 + 2⁻¹ ^ n`, where `n = ϱ + 1`. -/
theorem groupMeasure_boxSet_le : F.groupMeasure F.boxSet ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := by
  -- Unfolding at level `1` bounds `F.groupMeasure F.boxSet` by the mass of the frames near the box,
  -- and each of the `𝔰.n` floors contributes at most `idealZeta P.integers m`: for the gauge of
  -- scale `1` every `ofSize j` is `P.integers`, of volume `1`.
  have h_floor (l : Fin 𝔰.n) : F.FloorMassLe l (idealZeta P.integers m) 1 := by
    -- Solve the equation in a block. The other coordinates are free in `P.integers`.
    obtain ⟨q, _, h_dis, h_mass⟩ := h.exists_kernel_isDisintegration_coordinateBox_le
    obtain ⟨blk', blk, h_inj⟩ : ∃ blk' blk : Fin F.blockRank → ι,
        Function.Injective (F.freeIndex ⊕ᵥ (blk' ⊕ᵥ blk)) := h.gauge.exists_blocks
    have h_blocks : Function.Injective (blk' ⊕ᵥ blk) := h_inj.comp inr_injective
    have h_blk : Function.Injective blk := h_blocks.comp inr_injective
    -- `mid` places the orthonormal indices among the indices of the hyperbolic form
    let mid : ι → FloorPairs l (m + 1) ⊕ ι ⊕ FloorPairs l (m + 1) := inr ∘ inl
    have h_mid : Function.Injective mid := inr_injective.comp inl_injective
    refine h.gauge.floorMassLe_one_of_le l fun β ↦ ?_
    have h_solved : IsSolvedIn (inr ∘ mid ∘ blk)
        (quadricMeasure (hyperbolicGram (FloorPairs l (m + 1)) (1 : Matrix ι ι A)) β) P.integers
        (idealZeta P.integers m) := by
      refine h_dis.isSolvedIn_quadricMeasure (h_mass := fun b ↦ by simpa using h_mass b 1)
        (hT := ?_) (h_inj := h_mid.comp h_blk) (h_orth := ?_) β
      · simp [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
          conjTranspose_fromCols_eq_fromRows_conjTranspose]
      · rintro i (k | k | k) <;> simp [mid, Matrix.one_apply]
    have h_disjoint : Function.Injective ((inr ∘ mid ∘ blk') ⊕ᵥ (inr ∘ mid ∘ blk) :
        Fin F.blockRank ⊕ Fin F.blockRank →
          Fin 2 ⊕ FloorPairs l (m + 1) ⊕ ι ⊕ FloorPairs l (m + 1)) := by
      simpa only [comp_elim] using inr_injective.comp (h_mid.comp h_blocks)
    simpa [SemilocalField.volume_O, volume_coordinateBox, Size.vecsOfSize, Set.univ_inter,
      -Sum.forall] using!
      h_solved.setLIntegral_le isOpen_O.measurableSet h_disjoint measurable_one
  calc F.groupMeasure F.boxSet
    _ ≤ F.quotientMeasureFrom 0 {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * 1)} := by
      simpa [h.boxSet_eq, floorModulus, IsNear, partialGroupMeasure_zero_eq] using
        (h.ascConv_mconv_unitaryLevel_coset (g := 1) (c := 1) (by simp)).le
    _ ≤ idealZeta P.integers m ^ 𝔰.n := F.quotientMeasureFrom_isNear_le h_floor 0 1
    _ ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := h.zeta_le_and_le_card.1

/-- The box of a large lattice datum is a group, so its mass for a convolution `σ ∗ₘ θ` is at least
the product of its masses for `σ` and `θ`. -/
lemma mul_le_mconv_boxSet (σ θ : Measure T.G) [SFinite θ] :
    σ F.boxSet * θ F.boxSet ≤ (σ ∗ₘ θ) F.boxSet := by
  grw [← prod_prod, mconv, ← le_map_apply (by fun_prop), boxSet_eq]
  exact measure_mono fun z ⟨hz₁, hz₂⟩ ↦ mul_mem hz₁ hz₂

/-- Let `F` be a large lattice datum. The measure `weylLaw l` is the image of `modulus c ^ d dc`
under `c ↦ (floorWeyl l c)⁻¹`, for a natural number `d` depending on the floor `l`. It gives the box
`F.boxSet` mass at least the volume of `P.intUnits`, the set of units of the ring of integers. -/
lemma volume_intUnits_le_weylLaw_boxSet (l : ℕ) : volume P.intUnits ≤ weylLaw l F.boxSet := by
  -- For a unit `u` of `P.integers` the Weyl element `floorWeyl l u` lies in the box, and the
  -- density `modulus u ^ d` is at least `1`.
  have h_mem : P.intUnits ⊆ (fun c : A ↦ (floorWeyl (T := T) l c)⁻¹) ⁻¹' F.boxSet := by
    rintro _ ⟨hu, u, hu_inv, rfl⟩
    rw [boxSet_eq]
    refine inv_mem (h.isUnimodular_splitGram.mem_unitaryLevel integers.one_mem ?_)
    simp [floorWeyl, weylOn, Matrix.one_apply, hu, hu_inv, IsIntMatrix, ite_mem,
      IsStarStable.star_mem, sub_mem]
  have h_density (d : ℕ) : ∀ c ∈ P.intUnits, 1 ≤ P.modulus c ^ d := by
    rintro _ ⟨-, u, hu_inv, rfl⟩
    exact one_le_pow₀ (by simpa using modulus_le_one _ hu_inv)
  let d : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))
  calc volume P.intUnits
    _ ≤ ∫⁻ c in P.intUnits, P.modulus c ^ d := by
      grw [← meas_le_lintegral₀ (by fun_prop) (h_density d), restrict_eq_self _ subset_rfl]
    _ ≤ volume.withDensity (fun c : A ↦ P.modulus c ^ d) P.intUnits := withDensity_apply_le _ _
    _ ≤ volume.withDensity (fun c : A ↦ P.modulus c ^ d)
          ((fun c : A ↦ (floorWeyl (T := T) l c)⁻¹) ⁻¹' F.boxSet) := measure_mono h_mem
    _ ≤ weylLaw l F.boxSet := le_map_apply (by fun_prop) _

/-- Let `F` be a large lattice datum at a finite place. Let `l + i = 𝔰.ϱ`. The measure
`F.partialGroupMeasure l (i + 2)` convolves the Heisenberg and floor measures of the `i + 2` floors
from `l` on. It gives the box `F.boxSet`, the group of integral isometries, mass at least
`volume P.intUnits ^ (i + 1)`. -/
theorem le_partialGroupMeasure_boxSet (i l : ℕ) (hl : l + i = 𝔰.ϱ) :
    volume P.intUnits ^ (i + 1) ≤ F.partialGroupMeasure l (i + 2) F.boxSet := by
  -- Each floor contributes at least `volume P.intUnits`; descend from the top floor.
  induction i generalizing l with
  | zero =>
    obtain rfl : l = 𝔰.ϱ := hl
    obtain ⟨h_theta, -, h_norm, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
    calc volume P.intUnits ^ (0 + 1)
      _ ≤ F.measureH F.boxSet * F.topFloorMeasure F.boxSet := by simpa [h_norm] using h_theta
      _ ≤ (F.measureH ∗ₘ F.topFloorMeasure) F.boxSet := h.mul_le_mconv_boxSet _ _
      _ = F.partialGroupMeasure 𝔰.ϱ (0 + 2) F.boxSet := by simp [descConv, floorMeasure]
  | succ i ih =>
    have h_eta : heisenbergMeasure l F.boxSet = 1 := by
      simpa [floorModulus, ← h.boxSet_eq] using
        h.heisenbergMeasure_eq_floorModulus (g := 1) (by simp) ⟨l, by lia⟩ bot_le
    calc volume P.intUnits ^ (i + 1 + 1)
      _ ≤ F.partialGroupMeasure (l + 1) (i + 2) F.boxSet *
          (heisenbergMeasure l F.boxSet * (weylLaw l F.boxSet * heisenbergMeasure l F.boxSet)) := by
        rw [h_eta, mul_one, one_mul, pow_succ]
        exact mul_le_mul' (ih (l + 1) (by lia)) (h.volume_intUnits_le_weylLaw_boxSet l)
      _ ≤ (F.partialGroupMeasure (l + 1) (i + 2) ∗ₘ
            (heisenbergMeasure l ∗ₘ (weylLaw l ∗ₘ heisenbergMeasure l))) F.boxSet := by
        grw [h.mul_le_mconv_boxSet, h.mul_le_mconv_boxSet, h.mul_le_mconv_boxSet]
      _ = F.partialGroupMeasure l (i + 1 + 2) F.boxSet := by
        have hl_lt : l < 𝔰.ϱ := by lia
        simp [descConv, floorMeasure, hl_lt]

/-- For a large lattice datum, `F.groupMeasure` is a Haar measure. -/
instance isHaarMeasure_groupMeasure : F.groupMeasure.IsHaarMeasure := by
  -- `F.groupMeasure` is right invariant, so it is a multiple `d • ν` of a unimodular Haar measure
  obtain ⟨ν, hν_haar, hν_right⟩ : ∃ ν : Measure T.G, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant :=
    h.unimodular
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, F.groupMeasure = d • ν :=
    exists_eq_smul_haar ν F.isMulRightInvariant_groupMeasure
  have hd_zero : d ≠ 0 := fun h_zero ↦ by simp [h_zero, partialGroupMeasure_ne_zero] at hd
  -- `d` is finite because the box has finite mass for `F.groupMeasure` and non-zero mass for `ν`
  have hd_top : d ≠ ∞ := by
    rintro rfl
    have h_box : ν F.boxSet ≠ 0 := by
      rw [boxSet_eq]
      exact unitaryLevel_open_compact.1.measure_ne_zero ν ⟨1, one_mem _⟩
    simpa [hd, h_box] using h.groupMeasure_boxSet_le
  rw [hd]
  exact .smul _ hd_zero hd_top

end IntegralPlace.IsLargeLatticeData

end New.Floors

end

end GrhPort0

-- New.Spanning.Frames.BesselVector
section GrhPort1

/-!
# The Bessel vector at the finite places

Let `A` collect finitely many finite places, with integers `R` and character `ψ`, and let `F` be a
large lattice datum of modulus `g` for the unitary group `T.G`. Write `𝖴 = T.besselU`, `K(g)` for
the principal congruence subgroup and `K = K(1)`, and let `K(g) ≤ Z ≤ K`. This file constructs a cut
Bessel function from the translates of the Bessel character by the cosets of `K(g)` in `Z`, and
computes its correlations and norms.

## Main definitions and results

* `New.Floors.IntegralPlace.extendedBesselChar`: the Bessel character of `𝖴`, extended to `𝖴 K(g)`
  and by zero outside it.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isCut_besselVector`: the vector of its translates by
  the cosets of `K(g)` in `Z`; it is a cut Bessel function.
* `New.Floors.IntegralPlace.IsLargeLatticeData.unipotentMass_mul_inner_besselVector`: its
  correlations as integrals over `𝖴` of the extended character, cut off by `Z`.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_enorm_sq_besselVector`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio`: its norms.

Notions from other files:
* `New.Shape.Form.besselU`: the Bessel unipotent group `𝖴` of the block upper unitriangular
  isometries of `T.splitGram`.
* `New.simpleRootSum`: the sum `σ(s)` of the entries of `s` just above the diagonal of its block on
  the frame vectors.
* `New.unitaryLevel`: `unitaryLevel R g J` is the group `K(g)` of integral isometries of `J` that
  are congruent to `1` modulo the unit `g`.
* `New.Floors.PlaceData`: the data `F` of a place, among them the modulus `F.levelUnit`, the compact
  set `F.boxSet` and the measures whose product over all floors is `F.groupMeasure`.
* `New.Floors.PlaceData.IsCut`: a Bessel function of frequency `F.levelUnit⁻¹` that vanishes off the
  translates of `F.boxSet` by `𝖴`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

section Phase

open scoped Classical in
/-- The function χ_g on the unitary group: equal to ψ(σ(u) / g) on u K(g) for `u` in the Bessel
unipotent group 𝖴 = `besselU`, and to 0 off 𝖴 K(g). Here ψ is the character of the place,
σ = `simpleRootSum` is the sum of the entries at the simple roots, and K(g) is the principal
congruence subgroup of level `g`. The value does not depend on the chosen `u`: see
`extendedBesselChar_eq`. -/
def IntegralPlace.extendedBesselChar (g : Aˣ) (z : T.G) : ℂ :=
  if h : ∃ u ∈ T.besselU, u⁻¹ * z ∈ unitaryLevel integers g T.splitGram then
    P.ψ (g⁻¹.val * simpleRootSum h.choose)
  else
    0

/-- The function χ_g = `extendedBesselChar g` vanishes off 𝖴 K(g), the product of the Bessel
unipotent group and the principal congruence subgroup of level `g`. -/
theorem IntegralPlace.extendedBesselChar_eq_zero {y : T.G} {g : Aˣ}
    (hy : ¬∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g y = 0 :=
  dite_eq_right hy

/-- A point where χ_g = `extendedBesselChar g` does not vanish lies in 𝖴 K(g), the product of the
Bessel unipotent group and the principal congruence subgroup of level `g`. -/
theorem IntegralPlace.exists_besselU_of_extendedBesselChar_ne_zero {y : T.G} {g : Aˣ}
    (hy : extendedBesselChar g y ≠ 0) :
    ∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram :=
  by_contra fun h_none ↦ hy (extendedBesselChar_eq_zero h_none)

/-- The values of χ_g = `extendedBesselChar g` have absolute value at most 1. -/
theorem IntegralPlace.norm_extendedBesselChar_le_one {y : T.G} {g : Aˣ} :
    ‖extendedBesselChar g y‖ ≤ 1 := by
  fun_cases extendedBesselChar
  · exact (P.norm_psi _).le
  · simp

/-- If `y` lies in u K(g), with `u` in the Bessel unipotent group and K(g) the principal congruence
subgroup, then χ_g = `extendedBesselChar g` has the value ψ(σ(u) / g) at `y`, where σ =
`simpleRootSum`. -/
lemma IntegralPlace.extendedBesselChar_eq {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU)
    (huy : u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g y = P.ψ (g⁻¹.val * simpleRootSum u) := by
  -- `extendedBesselChar` is defined with a chosen `v` in place of `u`; the two differ by an element
  -- of K(g).
  have hex : ∃ v ∈ T.besselU, v⁻¹ * y ∈ unitaryLevel integers g T.splitGram := ⟨u, hu, huy⟩
  rw [extendedBesselChar, dite_eq_left hex]
  set v : T.G := hex.choose
  obtain ⟨hv, hvy⟩ : v ∈ T.besselU ∧ v⁻¹ * y ∈ unitaryLevel integers g T.splitGram :=
    hex.choose_spec
  have h_lev : v⁻¹ * u ∈ unitaryLevel integers g T.splitGram := by
    simpa using mul_mem hvy (inv_mem huy)
  -- The character `ψ` is trivial on the integers, which are self-dual.
  have h_int : g⁻¹.val * simpleRootSum (v⁻¹ * u) ∈ integers := inv_mul_simpleRootSum_mem h_lev
  have h_triv : P.ψ (g⁻¹.val * simpleRootSum (v⁻¹ * u)) = 1 := by
    simpa using (self_dual _).2 h_int 1 (one_mem _)
  have h_add : simpleRootSum u = simpleRootSum v + simpleRootSum (v⁻¹ * u) := by
    rw [← simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU hv)
      (mem_partialUnitriangularGroup_of_mem_besselU (mul_mem (inv_mem hv) hu)), mul_inv_cancel_left]
  rw [h_add, mul_add, P.ψ.map_add_eq_mul, h_triv, mul_one]

/-- Let `x` lie in the Bessel subgroup `besselS`, which contains and normalises the Bessel unipotent
group 𝖴, and in u K(g), with `u` in 𝖴 and K(g) the principal congruence subgroup. Then left
translation by `x` multiplies χ_g = `extendedBesselChar g` by ψ(σ(u) / g). -/
theorem IntegralPlace.extendedBesselChar_besselS_mul {x y u : T.G} {g : Aˣ} (hx : x ∈ T.besselS)
    (hu : u ∈ T.besselU) (hux : u⁻¹ * x ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g (x * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y := by
  -- `x` normalises `besselU`, so `y ∈ v K(g)` gives `x * y ∈ (x * v * x⁻¹ * u) K(g)`, and
  -- conversely.
  by_cases hy : ∃ v ∈ T.besselU, v⁻¹ * y ∈ unitaryLevel integers g T.splitGram
  · obtain ⟨v, hv, hvy⟩ := hy
    have h_conj : x * v * x⁻¹ ∈ T.besselU := (besselS_le_normalizer_besselU hx v).1 hv
    have h_lev : (x * v * x⁻¹ * u)⁻¹ * (x * y) ∈ unitaryLevel integers g T.splitGram := by
      simpa [mul_assoc] using mul_mem hux hvy
    -- `simpleRootSum` is additive on `besselS`, hence unchanged by conjugation.
    have hvS : v ∈ T.besselS := mem_partialUnitriangularGroup_of_mem_besselU hv
    have h_inv : simpleRootSum (x * v * x⁻¹) = simpleRootSum v := by
      apply add_right_cancel (b := simpleRootSum x)
      rw [← simpleRootSum_mul (mul_mem (mul_mem hx hvS) (inv_mem hx)) hx, inv_mul_cancel_right,
        simpleRootSum_mul hx hvS, add_comm]
    have h_add : simpleRootSum (x * v * x⁻¹ * u) = simpleRootSum u + simpleRootSum v := by
      rw [simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU h_conj)
        (mem_partialUnitriangularGroup_of_mem_besselU hu), h_inv, add_comm]
    rw [extendedBesselChar_eq (mul_mem h_conj hu) h_lev, extendedBesselChar_eq hv hvy, h_add,
      mul_add, P.ψ.map_add_eq_mul]
  · have hxy : ¬∃ v ∈ T.besselU, v⁻¹ * (x * y) ∈ unitaryLevel integers g T.splitGram := by
      rintro ⟨v, hv, hvxy⟩
      refine hy ⟨x⁻¹ * (v * u⁻¹) * x, ?_, ?_⟩
      · simpa using (besselS_le_normalizer_besselU (inv_mem hx) _).1 (mul_mem hv (inv_mem hu))
      · simpa [mul_assoc] using mul_mem (inv_mem hux) hvxy
    rw [extendedBesselChar_eq_zero hy, extendedBesselChar_eq_zero hxy, mul_zero]

/-- The function χ_g = `extendedBesselChar g` is invariant under right translation by the principal
congruence subgroup K(g). -/
theorem IntegralPlace.extendedBesselChar_mul_of_mem_unitaryLevel {y k : T.G} {g : Aˣ}
    (hk : k ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g (y * k) = extendedBesselChar g y := by
  classical
  simp only [extendedBesselChar, ← mul_assoc, mul_mem_cancel_right hk]

/-- Left translation by an element `u` of the Bessel unipotent group multiplies χ_g =
`extendedBesselChar g` by ψ(σ(u) / g), where ψ is the character of the place and σ =
`simpleRootSum`. -/
theorem IntegralPlace.extendedBesselChar_besselU_mul {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU) :
    extendedBesselChar g (u * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y :=
  extendedBesselChar_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU hu) hu (by simp)

/-- The function χ_g = `extendedBesselChar g`, the Bessel character extended to 𝖴 K(g) and by zero
outside it, is continuous. -/
@[fun_prop]
theorem IntegralPlace.continuous_extendedBesselChar {g : Aˣ} :
    Continuous (extendedBesselChar (T := T) g) := by
  -- `extendedBesselChar g` is fixed by right translation by the open subgroup K(g), so it is
  -- locally constant.
  have h_fix : ∀ᶠ k : T.G in nhds 1, ∀ y : T.G,
    extendedBesselChar g (y * k) = extendedBesselChar g y := by
    filter_upwards [unitaryLevel_open_compact.1.mem_nhds (one_mem _)] with k hk y
    exact extendedBesselChar_mul_of_mem_unitaryLevel hk
  exact (isLocallyConstant_of_eventually_mul h_fix).continuous

/-- The principal congruence subgroup K(g) = `unitaryLevel integers g T.splitGram` of level `g` lies
in the integral unitary group K(1) = `unitaryLevel integers 1 T.splitGram`. -/
theorem IntegralPlace.unitaryLevel_le_unitaryLevel_one {g : Aˣ} :
    unitaryLevel integers g T.splitGram ≤ unitaryLevel integers 1 T.splitGram := by
  rintro k ⟨hk_int, -⟩
  rw [unitaryLevel_one]
  exact hk_int

end Phase

variable [IsHermitianUnit T.splitGram]

/-- The type of all subgroups Z with K(g) ≤ Z ≤ K. Here K(g) = `F.congruenceSubgroup` is the
principal congruence subgroup of the place datum `F` and K is the integral unitary group. -/
abbrev PlaceData.IntermediateGroup (F : PlaceData ι T (m + 1)) : Type :=
  ↥(Set.Icc F.congruenceSubgroup (unitaryLevel integers 1 T.splitGram))

/-- The product fl over the floors l < ϱ of the volumes `F.floorModulus l`. At a large lattice datum
it is the mass of 𝖴 ∩ K(g) in the Bessel unipotent group 𝖴, where K(g) = `F.congruenceSubgroup`. -/
abbrev PlaceData.unipotentMass (F : PlaceData ι T (m + 1)) : ℝ≥0∞ :=
  ∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l

/-- The number ϰ(Z) = ∫_G |∫_Z χ_g(y x y⁻¹) dy|² dx for a subgroup `Z` of the unitary group G, both
integrals for the measure `F.groupMeasure`, with χ_g = `New.Floors.IntegralPlace.extendedBesselChar
F.levelUnit`. -/
def PlaceData.massIntegral (F : PlaceData ι T (m + 1)) (Z : Subgroup T.G) : ℝ≥0∞ :=
  ∫⁻ x : T.G, ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
    ∂F.groupMeasure

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

/-- Every intermediate group `Z` of the place datum `F` lies in
`unitaryLevel integers 1 T.splitGram`, the group of unitary elements with integral entries. -/
theorem PlaceData.IntermediateGroup.le_unitaryLevel_one (Z : F.IntermediateGroup) :
    Z.val ≤ unitaryLevel integers 1 T.splitGram :=
  Z.prop.2

/-- The cosets K(g) a of K(g) = `F.congruenceSubgroup` in a group `Z` with K(g) ≤ Z ≤ K, for a in
`Z`. -/
def PlaceData.IntermediateGroup.Cosets (Z : F.IntermediateGroup) : Type :=
  Quotient (rightRel (F.congruenceSubgroup.subgroupOf Z))

/-- The group K(g) has finitely many cosets in `Z`. -/
instance : Fintype Z.Cosets :=
  -- The open subgroup K(g) has finite index in the compact integral group, hence in `Z`.
  letI : Fintype (Z ⧸ F.congruenceSubgroup.subgroupOf Z) :=
    fintypeOfIndexNeZero fun h_zero ↦
      unitaryLevel_open_compact.2.relIndex_ne_zero unitaryLevel_open_compact.1
        (relIndex_eq_zero_of_le_right Z.le_unitaryLevel_one h_zero)
  fintypeQuotientRightRel

/-- The number vol(Z) · vol(K(g)) / fl² for a group `Z` with K(g) ≤ Z ≤ K, where
vol = `F.groupMeasure`, K(g) = `F.congruenceSubgroup` and fl = `F.unipotentMass`. -/
def PlaceData.IntermediateGroup.massRatio (Z : F.IntermediateGroup) : ℝ≥0∞ :=
  F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup / F.unipotentMass ^ 2

/-- The finite Bessel vector of `y`: its coordinate at the coset K(g) z in `Z` is χ_g(y z⁻¹), with
χ_g = `extendedBesselChar F.levelUnit`. The definition uses a chosen representative z of each
coset. -/
def PlaceData.IntermediateGroup.besselVector (y : T.G) : EuclideanSpace ℂ Z.Cosets :=
  WithLp.toLp 2 fun c ↦ extendedBesselChar F.levelUnit (y * c.out.val⁻¹)

/-- The product `F.unipotentMass` of the floor volumes of a place datum `F` is positive and
finite. -/
@[simp]
lemma PlaceData.unipotentMass_ne_zero_and_ne_top : F.unipotentMass ≠ 0 ∧ F.unipotentMass ≠ ∞ := by
  simp [unipotentMass, floorModulus, prod_eq_zero_iff, prod_ne_top, mul_eq_top]

/-- Let `Z` be a group with K(g) ≤ Z ≤ K. If the values at `x` and `y` of the finite Bessel vector
of `Z` are not orthogonal, there are `u`, `v` in the Bessel unipotent group such that `u x` lies in
K and `v y` lies in the coset `u x K(g)`. -/
theorem PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero (Z : F.IntermediateGroup)
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup := by
  -- Some coset `c` contributes a nonzero term to the inner product: neither vector vanishes there.
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (Finset.univ : Finset Z.Cosets),
      ⟪extendedBesselChar F.levelUnit (x * c.out.val⁻¹),
        extendedBesselChar F.levelUnit (y * c.out.val⁻¹)⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero h_inner
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ T.besselU, u⁻¹ * (x * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero fun h_zero ↦ hc (by rw [h_zero, inner_zero_left])
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ T.besselU, v⁻¹ * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero fun h_zero ↦ hc (by rw [h_zero, inner_zero_right])
  -- The representative of `c` is integral, so it normalises K(g).
  have hc_int : c.out.val ∈ unitaryLevel integers 1 T.splitGram := Z.le_unitaryLevel_one c.out.prop
  refine ⟨u⁻¹, inv_mem hu, v⁻¹, inv_mem hv, ?_, ?_⟩
  · simpa [mul_assoc] using mul_mem (unitaryLevel_le_unitaryLevel_one hux) hc_int
  · simpa [mul_assoc] using conj_mem_unitaryLevel (inv_mem hc_int) (mul_mem (inv_mem hux) hvy)

/-- A group `Z` with K(g) ≤ Z ≤ K is open, since it contains the open subgroup K(g). -/
theorem PlaceData.IntermediateGroup.isOpen : Z.val.IsOpen :=
  isOpen_mono Z.prop.1 unitaryLevel_open_compact.1

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let K(g) ≤ Z ≤ K, with K(g) = `F.congruenceSubgroup`. For `y` in `Z` there is exactly one coset
`c` of K(g) in `Z` whose chosen representative `c.out` satisfies `y * c.out⁻¹ ∈ K(g)`. -/
theorem PlaceData.IntermediateGroup.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq
    (Z : F.IntermediateGroup) (hy : y ∈ Z.val) :
    ∃ d : Z.Cosets, ∀ c : Z.Cosets, y * c.out.val⁻¹ ∈ F.congruenceSubgroup ↔ c = d := by
  -- `d` is the coset of `y` itself.
  refine ⟨⟦⟨y, hy⟩⟧, fun c ↦ Iff.symm ?_⟩
  calc c = ⟦⟨y, hy⟩⟧ ↔ rightRel (F.congruenceSubgroup.subgroupOf Z) c.out ⟨y, hy⟩ :=
         Quotient.eq_mk_iff_out
    _ ↔ ⟨y, hy⟩ * c.out⁻¹ ∈ F.congruenceSubgroup.subgroupOf Z.val := rightRel_apply
    _ ↔ y * c.out.val⁻¹ ∈ F.congruenceSubgroup := mem_subgroupOf

/-- The inverse modulus of a unit `u` is its generalised index `genIndex u` (the inverse of the
factor by which `u` scales Haar measure), written as the square of its square root. -/
theorem IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq (u : Aˣ) :
    (P.modulus u)⁻¹ = (ENNReal.ofReal √(genIndex u.val)) ^ 2 := by
  simp [modulus_eq_inv_genIndex, ← ofReal_pow, genIndex_pos, le_of_lt]

/-- Leading coordinates of a lattice. Let the matrix `X` over `A` have a left inverse, and let the
index `i` be alone in its weight `wt i`. Consider the vectors `v` that vanish at the indices of
larger weight and such that `X *ᵥ v` has entries in the ring of integers R = `integers`. Their
coordinates at `i` form the set c R for some unit c of `A`. -/
theorem IntegralPlace.exists_unit_leadingCoord_iff_mem_integers {n κ : Type} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {X : Matrix n κ A} (hX : HasLeftInv X) (wt : κ → ℕ) (i : κ)
    (hi : ∀ l : κ, wt l = wt i → l = i) :
    ∃ c : Aˣ, ∀ t : A,
      (∃ v : κ → A, X *ᵥ v ∈ intVectors P.integers n ∧ (∀ l : κ, wt i < wt l → v l = 0) ∧ v i = t) ↔
        c⁻¹.val * t ∈ P.integers := by
  -- The lattice of the `v` with `X *ᵥ v` integral has a triangular basis `b`, and the diagonal
  -- entry `b i i` is the unit sought.
  obtain ⟨b, hb_tri, hXb, L, hL, hLXb⟩ : ∃ b : GL κ A, b.val.BlockTriangular wt ∧
      IsIntMatrix integers (X * b.val) ∧ ∃ L : Matrix κ n A,
        IsIntMatrix integers L ∧ L * (X * b.val) = 1 :=
    isValuationPair.exists_isPrimitiveMatrix_mul hX wt
  have h_col (l : κ) (hl : wt i < wt l) : b.val l i = 0 := hb_tri hl
  -- On vectors that vanish at the larger weights the row `i` of `b⁻¹` sees only the entry `i`.
  have h_row (v : κ → A) (hv : ∀ l : κ, wt i < wt l → v l = 0) :
      (b⁻¹.val *ᵥ v) i = b⁻¹.val i i * v i := by
    have h_inv_tri : b⁻¹.val.BlockTriangular wt := by
      simpa using blockTriangular_inv_of_blockTriangular hb_tri
    refine sum_eq_single i (fun l _ hl ↦ ?_) (by simp)
    obtain h_lt | h_gt : wt l < wt i ∨ wt i < wt l := Nat.lt_or_gt_of_ne (mt (hi l) hl)
    · exact mul_eq_zero_of_left (h_inv_tri h_lt) _
    · exact mul_eq_zero_of_right _ (hv l h_gt)
  have h_unit : b.val i i * b⁻¹.val i i = 1 := by
    have h_one : (b⁻¹.val * b.val) i i = b⁻¹.val i i * b.val i i := h_row (b.val.col i) h_col
    rw [mul_comm, ← h_one, Units.inv_mul, one_apply_eq]
  let c : Aˣ := .mkOfMulEqOne (b.val i i) (b⁻¹.val i i) h_unit
  refine ⟨c, fun t ↦ ⟨?_, fun ht ↦ ?_⟩⟩
  · -- For `v` in the lattice `b⁻¹ *ᵥ v = L *ᵥ X *ᵥ v` is integral.
    rintro ⟨v, hv_int, hv, rfl⟩
    have h_inv : b⁻¹.val = L * X := by
      rw [coe_units_inv, inv_eq_left_inv ((L.mul_assoc X b.val).trans hLXb)]
    change b⁻¹.val i i * v i ∈ integers
    rw [← h_row v hv, h_inv, ← mulVec_mulVec]
    exact hL.mulVec hv_int i
  · -- Conversely, `t` is the coordinate of the multiple `c⁻¹ * t` of the column `i` of `b`.
    refine ⟨(c⁻¹.val * t) • b.val.col i, fun k ↦ ?_, fun l hl ↦ by simp [h_col l hl], ?_⟩
    · rw [mulVec_smul]
      change c⁻¹.val * t * (X * b.val) k i ∈ integers
      exact mul_mem ht (hXb k i)
    · change c⁻¹.val * t * c.val = t
      rw [mul_right_comm, Units.inv_mul, one_mul]

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- The compact set `F.boxSet` of a large lattice datum is the integral unitary group. -/
theorem box_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  obtain ⟨-, h_box, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  exact h_box

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`), a subgroup `S` of the
integral unitary group `unitaryLevel integers 1 T.splitGram` has finite measure `F.groupMeasure S`,
for the convolution measure `F.groupMeasure` on the unitary group. -/
theorem groupMeasure_ne_top {S : Subgroup (U T.splitGram)}
    (hS : S ≤ unitaryLevel integers 1 T.splitGram) :
    F.groupMeasure S ≠ ∞ :=
  (measure_lt_top_mono hS unitaryLevel_open_compact.2.measure_lt_top).ne

/-- For a large lattice datum and K(g) ≤ Z ≤ K, the number `Z.massRatio` = vol(Z) · vol(K(g)) / fl²,
with fl = `F.unipotentMass`, is positive and finite. -/
theorem massRatio_ne_zero_and_ne_top : Z.massRatio ≠ 0 ∧ Z.massRatio ≠ ∞ := by
  -- `Z` and K(g) are open, so of positive Haar measure, and integral, so of finite measure.
  have hZ_pos : F.groupMeasure Z ≠ 0 := Z.isOpen.measure_ne_zero _ ⟨1, one_mem _⟩
  have hK_pos : F.groupMeasure F.congruenceSubgroup ≠ 0 :=
    unitaryLevel_open_compact.1.measure_ne_zero _ ⟨1, one_mem _⟩
  have hZ_fin : F.groupMeasure Z ≠ ∞ := groupMeasure_ne_top Z.le_unitaryLevel_one
  have hK_fin : F.groupMeasure F.congruenceSubgroup ≠ ∞ :=
    groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one
  simp [IntermediateGroup.massRatio, hZ_pos, hK_pos, hZ_fin, hK_fin, div_eq_top, mul_eq_top]

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`) and a group `Z` with
K(g) ≤ Z ≤ K, the contribution of K(g) = `F.congruenceSubgroup` to the integral `F.massIntegral Z`
is vol(Z)² · vol(K(g)), where vol = `F.groupMeasure`. -/
theorem setLIntegral_congruenceSubgroup_integral_sq :
    ∫⁻ x : T.G in F.congruenceSubgroup,
        ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
          ∂F.groupMeasure =
      F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup := by
  -- For `x` in K(g) the integrand is a constant of modulus `1` on `Z`, as `Z` normalises K(g).
  have h_const (x : T.G) (hx : x ∈ F.congruenceSubgroup) (y : T.G) (hy : y ∈ Z.val) :
      extendedBesselChar F.levelUnit (y * x * y⁻¹) = P.ψ
        (F.levelUnit⁻¹.val * simpleRootSum (1 : T.G)) := by
    have h_conj : y * x * y⁻¹ ∈ F.congruenceSubgroup :=
      conj_mem_unitaryLevel (Z.le_unitaryLevel_one hy) hx
    exact extendedBesselChar_eq (one_mem _) (by simpa using h_conj)
  have h_inner (x : T.G) (hx : x ∈ F.congruenceSubgroup) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 =
        F.groupMeasure Z ^ 2 := by
    rw [setIntegral_congr_fun Z.isOpen.measurableSet (h_const x hx)]
    simp [Measure.real, ← ofReal_norm, Set.univ_inter, groupMeasure_ne_top Z.le_unitaryLevel_one]
  rw [setLIntegral_congr_fun measurableSet_unitaryLevel h_inner, setLIntegral_const]

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`) and `Z` with K(g) ≤ Z ≤ K, the
finite Bessel vector W = `Z.besselVector` is a cut Bessel function (`F.IsCut`). That is: W is
bounded and measurable; W(u x) = ψ(σ(u) / g) W(x) for u in the Bessel unipotent group 𝖴, where
σ = `simpleRootSum` and g = `F.levelUnit`; and W vanishes off the translates by 𝖴 of the compact set
`F.boxSet`. -/
theorem isCut_besselVector : F.IsCut Z.besselVector := by
  -- Each coordinate has norm at most `1`.
  have h_bdd (x : T.G) : ‖Z.besselVector x‖ ≤ √(∑ _ : Z.Cosets, 1 ^ 2) := by
    grw [EuclideanSpace.norm_eq, IntermediateGroup.besselVector, norm_extendedBesselChar_le_one]
  have h_meas : StronglyMeasurable Z.besselVector := by fun_prop [IntermediateGroup.besselVector]
  have h_law (u : T.G) (hu : u ∈ T.besselU) (x : T.G) :
      Z.besselVector (u * x) = P.ψ (F.levelUnit⁻¹.val * simpleRootSum u) • Z.besselVector x := by
    ext c
    simp [IntermediateGroup.besselVector, extendedBesselChar_besselU_mul hu, mul_assoc]
  have h_supp {x : T.G} (hx : Z.besselVector x ≠ 0) : ∃ u ∈ T.besselU, u * x ∈ F.boxSet := by
    obtain ⟨u, hu, -, -, hux, -⟩ : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
        u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * x) ∈ F.congruenceSubgroup :=
      exists_mem_congruenceSubgroup_of_inner_ne_zero Z (inner_self_ne_zero.2 hx)
    exact ⟨u, hu, box_eq.ge hux⟩
  exact { toIsBoundedMeasurable := ⟨h_meas, _,
    h_bdd⟩, map_unipotent_mul := h_law, exists_mul_mem_box := h_supp }

/-- For a large lattice datum and K(g) ≤ Z ≤ K, let the orbital integral J(γ) = ∫_G W(y) ⊗ W(γ⁻¹y)^*
dy (`besselOrbitalIntegral`, for the Haar measure `F.groupMeasure`) of the finite Bessel vector
`W = Z.besselVector` be non-zero. Then all leading minors of `T.frameGram γ`, the matrix of the
products h(f_a, γ f_b) of the frame vectors f_a under the form h = `T.splitGram`, are integral. -/
theorem leadingMinor_mem_of_besselOrbitalIntegral_ne_zero (Z : F.IntermediateGroup) {γ : T.G}
    (hγ : besselOrbitalIntegral F.groupMeasure Z.besselVector γ ≠ 0) (j : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram γ.val.val) j ∈ P.integers := by
  -- For the gauge of scale `1`, having any given size means being integral.
  let Γ : Gauge F := h.gauge 1 (one_mem P.integers) (star_one A)
  have h_size : leadingMinor (T.frameGram γ.val.val) j ∈ Γ.ofSize (9 * 𝔰.n) :=
    Γ.leadingMinor_mem_ofSize_of_besselOrbitalIntegral_ne_zero (isCut_besselVector Z) hγ j
  simpa [Γ, gauge] using h_size

/-- The pairing of two translates of the finite Bessel vector as an integral over the Bessel
unipotent group 𝖴. For a large lattice datum and K(g) ≤ Z ≤ K, let fl = `F.unipotentMass` be the
mass of 𝖴 ∩ K(g), let W_Z = `Z.besselVector`, and let χ_g = `extendedBesselChar F.levelUnit` be the
Bessel character of 𝖴, extended to 𝖴 K(g) and by zero outside it. Then fl·⟨W_Z(y), W_Z(yx)⟩ is the
integral of 1_Z(uy)·χ_g(uyx(uy)⁻¹) over u for `ascConv heisenbergMeasure (𝔰.ϱ + 2)`. This is the
convolution η_0 ∗ ⋯ ∗ η_{ϱ+1} of the measures η_l = `heisenbergMeasure l`, where ϱ = `𝔰.ϱ` is the
number of hyperbolic planes of the shape 𝔰. It is carried by 𝖴. -/
theorem unipotentMass_mul_inner_besselVector (y x : T.G) :
    F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ =
      ∫ u : T.G, Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹))
        (u * y)
        ∂ascConv heisenbergMeasure (𝔰.ϱ + 2) := by
  classical
  -- On `besselU` the integrand is the sum over the cosets `c` of `a c` times the indicator of a set
  -- `S c`, and `S c` has mass `F.unipotentMass` whenever `a c` does not vanish.
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  let S : Z.Cosets → Set T.G := fun c ↦ {u : T.G | u * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup}
  let a : Z.Cosets → ℂ := fun c ↦ Z.besselVector (y * x) c * star (Z.besselVector y c)
  have hS_meas (c : Z.Cosets) : MeasurableSet (S c) :=
    measurable_mul_const _ measurableSet_unitaryLevel
  have hg : F.levelUnit.val ∈ integers ∧ star F.levelUnit.val = F.levelUnit := h.integral_data.2.2
  have h_mass (c : Z.Cosets) : ν (S c) = F.unipotentMass *
      dirac 1 {z : T.G | ∃ u ∈ T.besselU, u * (z * (y * c.out.val⁻¹)) ∈ F.congruenceSubgroup} := by
    simpa only [mconv_dirac_one] using h.ascConv_mconv_unitaryLevel_coset (θ := dirac 1) hg
  have h_integrand (u : T.G) (hu : u ∈ T.besselU) :
      Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) (u * y) =
        ∑ c : Z.Cosets, (S c).indicator (fun _ ↦ a c) u := by
    by_cases huy : u * y ∈ Z.val
    · -- `u` lies in exactly one `S d`; there the characters of `u⁻¹` in the two factors cancel.
      obtain ⟨d, hS⟩ : ∃ d : Z.Cosets, ∀ c : Z.Cosets, u ∈ S c ↔ c = d := by
        simpa [S, mul_assoc] using Z.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq huy
      have hu_mem : u * (y * d.out.val⁻¹) ∈ F.congruenceSubgroup := (hS d).2 rfl
      have h_right : Z.besselVector y d = P.ψ (F.levelUnit⁻¹.val * simpleRootSum u⁻¹) :=
        extendedBesselChar_eq (inv_mem hu) (by simpa using hu_mem)
      have h_left : Z.besselVector (y * x) d =
          P.ψ (F.levelUnit⁻¹.val * simpleRootSum u⁻¹) * extendedBesselChar F.levelUnit
            (u * y * x * (u * y)⁻¹) := by
        rw [← extendedBesselChar_mul_of_mem_unitaryLevel hu_mem,
          ← extendedBesselChar_besselU_mul (inv_mem hu)]
        simp [IntermediateGroup.besselVector, mul_assoc]
      have h_cancel : a d = extendedBesselChar F.levelUnit (u * y * x * (u * y)⁻¹) := by
        simp [a, h_left, h_right, mul_comm (P.ψ _), mul_assoc, Complex.conj_mul']
      simpa [huy, hS, Set.indicator] using h_cancel.symm
    · -- `u` lies in no `S c`, as K(g) ≤ `Z`.
      obtain ⟨h_lower, -⟩ : F.congruenceSubgroup ≤ Z.val ∧ Z.val ≤ unitaryLevel integers 1
        T.splitGram :=
        Z.prop
      have hS (c : Z.Cosets) : u ∉ S c := fun hc ↦
        huy (by simpa [mul_assoc] using mul_mem (h_lower hc) c.out.prop)
      simp [huy, hS]
  have h_ae : ∀ᵐ u : T.G ∂ν, Set.indicator Z
    (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) (u * y) =
      ∑ c : Z.Cosets, (S c).indicator (fun _ ↦ a c) u :=
    ae_ascConv_mem_unipotentBelow.mono fun u hu ↦ h_integrand u (unipotentBelow_le_besselU hu)
  have h_fin (c : Z.Cosets) : ν (S c) ≠ ∞ := by
    rw [h_mass]
    exact ENNReal.mul_ne_top unipotentMass_ne_zero_and_ne_top.2 (measure_ne_top _ _)
  rw [integral_congr_ae h_ae,
    integral_finsetSum _ fun c _ ↦ (integrableOn_const (h_fin c)).integrable_indicator (hS_meas c),
    PiLp.inner_apply, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : Z.besselVector y c = 0
  · simp [a, hc]
  -- Otherwise `y c⁻¹ ∈ u K(g)` for some `u`, so the Dirac mass in `h_mass` is `1`.
  obtain ⟨u, hu, huy⟩ : ∃ u ∈ T.besselU, u⁻¹ * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero hc
  have h_one : (1 : T.G) ∈ {z : T.G | ∃ u ∈ T.besselU, u * (z *
    (y * c.out.val⁻¹)) ∈ F.congruenceSubgroup} :=
    ⟨u⁻¹, inv_mem hu, by simpa using huy⟩
  rw [integral_indicator_const _ (hS_meas c), Measure.real, h_mass, dirac_apply_of_mem h_one,
    mul_one]
  simp [a, Complex.real_smul]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the Haar measure of `Z` is the
number of cosets of K(g) = `F.congruenceSubgroup` in `Z` times the measure of K(g). -/
theorem card_cosets_mul_groupMeasure :
    card Z.Cosets * F.groupMeasure F.congruenceSubgroup = F.groupMeasure Z := by
  obtain ⟨h_lower, h_upper⟩ : F.congruenceSubgroup ≤ Z.val ∧ Z.val ≤ unitaryLevel integers 1
    T.splitGram :=
    Z.prop
  have h_compact : IsCompact (Z.val : Set T.G) :=
    unitaryLevel_open_compact.2.of_isClosed_subset (Z.val.isClosed_of_isOpen Z.isOpen) h_upper
  have h_card : card Z.Cosets = F.congruenceSubgroup.relIndex Z.val := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (quotientRightRelEquivQuotientLeftRel _)
  rw [h_card, ← relIndex_mul_measure_inf h_compact unitaryLevel_open_compact.1,
    inf_of_le_left h_lower]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the set of `u` with `u y ∈ Z`
has mass at most one for the convolution of the measures `heisenbergMeasure`, which is carried by
the Bessel unipotent group 𝖴. -/
theorem ascConv_setOf_mul_mem_le_one (y : T.G) :
    ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} ≤ 1 := by
  -- `Z` lies in the integral points, and at level `1` the floor volumes are `1`.
  calc ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val}
    _ ≤ (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l 1) * 1 := by
      grw [Z.le_unitaryLevel_one, ← mconv_dirac_one (ascConv heisenbergMeasure (𝔰.ϱ + 2)),
        h.ascConv_mconv_unitaryLevel_coset (by simp), prob_le_one]
    _ = 1 := by simp [floorModulus]

/-- For a large lattice datum and K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be the mass of 𝖴 ∩ K(g)
and `W_Z = Z.besselVector`. Then `fl ‖W_Z y‖²` is the mass of the `u` with `u y ∈ Z` for
`ascConv heisenbergMeasure (𝔰.ϱ + 2)`. This is the convolution η_0 ∗ ⋯ ∗ η_{ϱ+1} of the measures
η_l = `heisenbergMeasure l`, where ϱ = `𝔰.ϱ` is the number of hyperbolic planes of the shape 𝔰. It
is carried by the Bessel unipotent group 𝖴. -/
theorem enorm_sq_besselVector_mul_unipotentMass (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass =
      ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} := by
  -- This is `unipotentMass_mul_inner_besselVector` at `x = 1`, where the extended Bessel character
  -- is constant.
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  have h_meas : MeasurableSet {u : T.G | u * y ∈ Z.val} :=
    measurable_mul_const y Z.isOpen.measurableSet
  have h_phase : ‖extendedBesselChar F.levelUnit (1 : T.G)‖ₑ = 1 := by
    rw [extendedBesselChar_eq (one_mem _) (by simp), ← ofReal_norm]
    simp
  have h_indicator (u : T.G) : Set.indicator Z
    (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * 1 * z⁻¹)) (u * y) =
      {u : T.G | u * y ∈ Z.val}.indicator (fun _ ↦ extendedBesselChar F.levelUnit (1 : T.G)) u := by
    by_cases huy : u * y ∈ Z.val
    · simp [huy]
    · simp [huy]
  have h_unfold : F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector y⟫_ℂ =
      ν.real {u : T.G | u * y ∈ Z.val} • extendedBesselChar F.levelUnit (1 : T.G) := by
    rw [← integral_indicator_const _ h_meas]
    simpa only [mul_one y, h_indicator] using unipotentMass_mul_inner_besselVector Z y 1
  calc ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass
    _ = ‖F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector y⟫_ℂ‖ₑ := by
      -- `toReal_prod` would expand the product `F.unipotentMass`.
      simp [← ofReal_norm, mul_comm F.unipotentMass, -toReal_prod]
    _ = ν {u : T.G | u * y ∈ Z.val} := by
      rw [h_unfold, enorm_smul, h_phase, mul_one, Real.enorm_of_nonneg measureReal_nonneg,
        ofReal_measureReal ((ascConv_setOf_mul_mem_le_one Z y).trans_lt one_lt_top).ne]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the normalised Bessel vector
`√fl W_Z` has norm at most one at every point, where `fl = F.unipotentMass` is the mass of 𝖴 ∩ K(g)
and `W_Z = Z.besselVector`. -/
theorem enorm_sq_besselVector_mul_le_one (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ≤ 1 :=
  (enorm_sq_besselVector_mul_unipotentMass Z y).trans_le (ascConv_setOf_mul_mem_le_one Z y)

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. The squared norm of `√fl W_Z` on 𝖴∖G is the measure
of `Z`; by `card_cosets_mul_groupMeasure` this is the number of cosets of K(g) in `Z` times the
measure of K(g). Functions on 𝖴∖G are integrated against `F.quotientMeasureFrom 0`, the product of
the measures of all floors. -/
theorem lintegral_enorm_sq_besselVector :
    F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
      F.groupMeasure Z := by
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  have h_conv : F.groupMeasure = ν ∗ₘ F.quotientMeasureFrom 0 := F.partialGroupMeasure_zero_eq
  obtain ⟨-, h_top⟩ : F.unipotentMass ≠ 0 ∧ F.unipotentMass ≠ ∞ :=
    unipotentMass_ne_zero_and_ne_top
  calc F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0
    _ = ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ∂F.quotientMeasureFrom 0 := by
      rw [mul_comm, lintegral_mul_const' _ _ h_top]
    _ = ∫⁻ y : T.G, ν {u : T.G | u * y ∈ Z.val} ∂F.quotientMeasureFrom 0 :=
      lintegral_congr (enorm_sq_besselVector_mul_unipotentMass Z)
    _ = (ν ∗ₘ F.quotientMeasureFrom 0) Z := (mconv_apply_eq_lintegral Z.isOpen.measurableSet).symm
    _ = F.groupMeasure Z := by rw [h_conv]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. For fixed `x`, the integral of |⟨W_Z(x), W_Z(y)⟩|²
over `y` in 𝖴∖G, that is against `F.quotientMeasureFrom 0`, times fl², is at most
‖W_Z(x)‖² · vol(K(g)). -/
theorem lintegral_inner_besselVector_sq_mul_le (x : T.G) :
    (∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0) *
        F.unipotentMass * F.unipotentMass ≤
      ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
  classical
  -- Only the `y` in a set `S` of mass vol(K(g)) / fl count, and `√fl ‖W_Z y‖ ≤ 1` bounds
  -- `√fl |⟨W_Z x, W_Z y⟩|` by `‖W_Z x‖`.
  let θ : Measure T.G := F.quotientMeasureFrom 0
  have h_conv : F.groupMeasure = ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ :=
    F.partialGroupMeasure_zero_eq
  by_cases hx : Z.besselVector x = 0
  · simp [hx]
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ T.besselU, u * x ∈ F.boxSet :=
    (isCut_besselVector Z).exists_mul_mem_box hx
  let S : Set T.G := {y : T.G | ∃ v ∈ T.besselU, v * (y * (u * x)⁻¹) ∈ F.congruenceSubgroup}
  -- By right invariance K(g) has the measure of the coset K(g) `u * x`; unfold along `besselU`.
  have h_mass : F.groupMeasure F.congruenceSubgroup = F.unipotentMass * θ S := by
    have hg : F.levelUnit.val ∈ integers ∧ star F.levelUnit.val = F.levelUnit := h.integral_data.2.2
    calc F.groupMeasure F.congruenceSubgroup
      _ = F.groupMeasure {z : T.G | z * (u * x)⁻¹ ∈ F.congruenceSubgroup} :=
        (measure_preimage_mul_right _ (u * x)⁻¹ _).symm
      _ = F.unipotentMass * θ S := by
        rw [h_conv]
        exact h.ascConv_mconv_unitaryLevel_coset hg
  -- The pairing vanishes outside `S`: the integral point `u * x` normalises K(g).
  have h_supp (y : T.G) (hy : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) : y ∈ S := by
    obtain ⟨v, hv, w, hw, -, h_close⟩ : ∃ v ∈ besselU, ∃ w ∈ besselU,
        v * x ∈ unitaryLevel integers 1 T.splitGram ∧ (v * x)⁻¹ * (w * y) ∈ F.congruenceSubgroup :=
      exists_mem_congruenceSubgroup_of_inner_ne_zero Z hy
    refine ⟨u * v⁻¹ * w, mul_mem (mul_mem hu (inv_mem hv)) hw, ?_⟩
    simpa [mul_assoc] using conj_mem_unitaryLevel (box_eq.le hux) h_close
  have h_bound (y : T.G) :
      ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 * F.unipotentMass ≤
        S.indicator (fun _ ↦ ‖Z.besselVector x‖ₑ ^ 2) y := by
    by_cases hy : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ = 0
    · simp [hy]
    have h_schwarz : ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ≤
        ‖Z.besselVector x‖ₑ * ‖Z.besselVector y‖ₑ :=
      coe_le_coe.2 (nnnorm_inner_le_nnnorm _ _)
    rw [Set.indicator_of_mem (h_supp y hy)]
    grw [h_schwarz, mul_pow, mul_assoc, enorm_sq_besselVector_mul_le_one, mul_one]
  calc
    _ ≤ (∫⁻ y : T.G, S.indicator (fun _ ↦ ‖Z.besselVector x‖ₑ ^ 2) y ∂θ) * F.unipotentMass := by
      grw [lintegral_mul_const_le, lintegral_mono h_bound]
    _ ≤ ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
      grw [lintegral_indicator_const_le, h_mass, mul_assoc, mul_comm F.unipotentMass]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. The integral `F.pairingNormSq` of |⟨W_Z(x),
W_Z(y)⟩|² over (𝖴∖G)², times fl, is at most `Z.massRatio`, the number vol(Z) · vol(K(g)) / fl² for
the Haar measure vol = `F.groupMeasure`. -/
theorem pairingNormSq_mul_le_massRatio :
    F.pairingNormSq Z.besselVector * F.unipotentMass ≤ Z.massRatio := by
  -- Bound the integral over `y`, then integrate over `x` by `lintegral_enorm_sq_besselVector`.
  let θ : Measure T.G := F.quotientMeasureFrom 0
  let I : T.G → ℝ≥0∞ := fun x ↦ ∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂θ
  have h_le : F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass ≤
      ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ :=
    calc (∫⁻ x : T.G, I x ∂θ) * F.unipotentMass * F.unipotentMass
      _ ≤ ∫⁻ x : T.G, I x * F.unipotentMass * F.unipotentMass ∂θ := by
        grw [lintegral_mul_const_le, lintegral_mul_const_le]
      _ ≤ ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ :=
        lintegral_mono (lintegral_inner_besselVector_sq_mul_le Z)
  have h_sq_ne_zero : F.unipotentMass ^ 2 ≠ 0 := by simp
  have h_sq_ne_top : F.unipotentMass ^ 2 ≠ ∞ := by simp
  rw [IntermediateGroup.massRatio,
    ENNReal.le_div_iff_mul_le (.inl h_sq_ne_zero) (.inl h_sq_ne_top)]
  calc F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass ^ 2
    _ = F.unipotentMass * (F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass) := by
      ring
    _ ≤ F.unipotentMass *
        ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ := by
      grw [h_le]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
      rw [lintegral_mul_const' _ _ (groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one),
        ← mul_assoc, lintegral_enorm_sq_besselVector]

/-- For a large lattice datum `F`, a group `Z` with K(g) ≤ Z ≤ K and `x` in the unitary group `T.G`,
write χ_g = `extendedBesselChar F.levelUnit` and W_Z = `Z.besselVector`. The absolute value of ∫_Z
χ_g(y x y⁻¹) dy for `F.groupMeasure`, the inner integral of `F.massIntegral Z`, is the absolute
value of an integral times the mass `F.unipotentMass` of 𝖴 ∩ K(g). That integral is the integral of
⟨W_Z(z), W_Z(z x)⟩ over z for `F.quotientMeasureFrom 0`. -/
theorem enorm_integral_extendedBesselChar_eq_enorm_mul :
    ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ =
      ‖F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x‖ₑ * F.unipotentMass := by
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  let θ : Measure T.G := F.quotientMeasureFrom 0
  have h_conv : F.groupMeasure = ν ∗ₘ θ := F.partialGroupMeasure_zero_eq
  let f : T.G → ℂ := Set.indicator Z fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)
  have h_on : IntegrableOn (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) Z
    F.groupMeasure :=
    integrableOn_of_bounded (groupMeasure_ne_top Z.le_unitaryLevel_one) (by fun_prop)
      (.of_forall fun _ ↦ norm_extendedBesselChar_le_one)
  have h_int : Integrable f (ν ∗ₘ θ) := by
    rw [← h_conv]
    exact h_on.integrable_indicator Z.isOpen.measurableSet
  have h_pairing : F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x =
      ∫ y : T.G, ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ∂θ := by
    simp [partialCorrelation, θ]
  -- Integrate `unipotentMass_mul_inner_besselVector` over `y` against `θ`.
  have h_unfold : ∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure =
      F.unipotentMass.toReal * F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x :=
    calc
      _ = ∫ z : T.G, f z ∂(ν ∗ₘ θ) := by rw [← integral_indicator Z.isOpen.measurableSet, h_conv]
      _ = ∫ y : T.G, ∫ u : T.G, f (u * y) ∂ν ∂θ :=
        (integral_mconv h_int).trans (integral_integral_swap (h_int.comp_measurable measurable_mul))
      _ = ∫ y : T.G, F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ∂θ := by
        simp only [unipotentMass_mul_inner_besselVector Z, f, ν]
      _ = F.unipotentMass.toReal * F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1
        x := by
        rw [integral_const_mul, h_pairing]
  -- `toReal_prod` would expand the product `F.unipotentMass`.
  simp [h_unfold, mul_comm F.unipotentMass, ← ofReal_norm, -toReal_prod]

end IntegralPlace.IsLargeLatticeData

end New.Floors

end

end GrhPort1

-- New.Spanning.Frames.OneFrame
section GrhPort2

/-!
# One frame

After Cauchy–Schwarz each frame is paired with itself. The square of a partial correlation is
integrated over the position ball along the Heisenberg groups of the frame: a step below the pivot
uses up a weight, a step above it adds a vector by Parseval's formula. The letters G^(l), R^(l),
U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those of
`New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le`: Cauchy–Schwarz for a pivot whose range
  has small mass.
* `New.Floors.Gauge.lintegral_cutSquare_le`: one step above the pivot.
* `New.Floors.Gauge.lintegral_weightedSquare_le`,
  `New.Floors.Gauge.lintegral_weightedSquareIntegral_le`: the bound for one frame.
* `New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq`: a gain on the position ball
  survives the integration.

Notions from other files:
* `F.floorMeasure l`, written θ_l: the measure of floor l, carried by G^(l) = `floorGroup l`;
  `descConv F.floorMeasure l i` is the convolution θ_{l+i−1} ∗ ⋯ ∗ θ_l.
* `F.IsPairingKernel j k d`: the rules of a correlation k(g, y) = ⟪W g, W (d y)⟫ of a Bessel
  function W, where d commutes with G^(j); `F.partialCorrelation l k`, written k_l, is the average
  of k over the floors from l on.
* `F.depthWeight l g x`, written ℘_l(g, gx): the product of negative powers of the depths of the
  first l frame vectors; `F.weightedSquare l k x g` is ℘_l(g, gx)·|k_{l+1}(g, gx)|².
* `F.weightedSquareSum k x l`, written 𝖻_l: the sum of the integrated weighted squares over the
  floors from l on; `F.weightedSquareIntegral l k x` is its integral over the floors below l.
* `F.IsNear l g`: the coset R^(l) g meets `F.boxSet`, where R^(l) = `partialUnitriangularGroup l`.
-/

namespace New.Floors.PlaceData

open MeasureTheory Measure ProbabilityTheory FloorGroups Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {K : ENNReal}
  {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {x g y : T.G} {k : T.G → T.G → ℂ} {d : T.G}

/-! ### Estimates for pairing kernels -/

/-- If `F.pivotL1Norm l k g y`, the θ_l-integral of |k_{l+1}(σg, σy)|, is not zero, then
k(xg, xy) ≠ 0 for some x in G^(l) = `floorGroup l`. -/
lemma exists_ne_zero_of_pivotL1Norm_ne_zero (h : F.pivotL1Norm l k g y ≠ 0) :
    ∃ x ∈ floorGroup l, k (x * g) (x * y) ≠ 0 := by
  obtain ⟨σ, hσ, h_ne⟩ :
      ∃ σ ∈ floorGroup l, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ≠ 0 :=
    exists_ne_zero_of_ae ae_floorMeasure_mem h
  by_contra! h_zero
  -- Otherwise the integrand of `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` vanishes almost
  -- everywhere, as `x * σ` lies in `floorGroup l`.
  have h_integrand (x : T.G) (hx : x ∈ floorGroup (l + 1)) :
      k (x * (σ * g)) (x * (σ * y)) = 0 := by
    simpa only [mul_assoc] using h_zero (x * σ) (mul_mem (floorGroup_anti l.le_succ hx) hσ)
  exact enorm_ne_zero.1 h_ne
    (integral_eq_zero_of_ae ((ae_descConv_mem ae_floorMeasure_mem).mono h_integrand))

/-- For `l ≤ 𝔰.ϱ`, the integral over σ against θ_l = `F.floorMeasure l` of the squared modulus of
the correlation `F.partialCorrelation (l + 1) k` from floor l + 1 on, taken at (σ g, σ (g x)), is at
most `F.weightedSquareSum k x l g` divided by `F.depthWeight l g x`. -/
lemma lintegral_partialCorrelation_sq_le (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤
      F.weightedSquareSum k x l g / F.depthWeight l g x := by
  -- The weight is invariant under `floorGroup l`, so it leaves the integral of `F.weightedSquare`,
  -- a part of `F.weightedSquareSum`.
  have h_ne_zero : F.depthWeight l g x ≠ 0 := by simp
  have h_ne_top : F.depthWeight l g x ≠ ⊤ := by simp
  have h_square : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 * F.depthWeight l g x =
        F.weightedSquare l k x (σ * g) := by
    intro σ hσ
    simp [weightedSquare, mem_partialUnitriangularGroup_of_mem_floorGroup hσ, mul_assoc, mul_comm]
  rw [ENNReal.le_div_iff_mul_le (.inl h_ne_zero) (.inl h_ne_top),
    ← lintegral_mul_const' _ _ h_ne_top, lintegral_floorMeasure_congr rfl h_square]
  grw [weightedSquareSum, ite_eq_left (Nat.lt_succ_of_le hl), ← le_self_add]

namespace IsPairingKernel

/-! ### Weighted squares and their sums over the floors -/

/-- For a pairing kernel `k` at any floor `j`, the sum `F.weightedSquareSum k x l g` of the weighted
squares over the floors from `l` on is jointly measurable in the points `x` and `g` of the group. -/
@[fun_prop]
lemma measurable_weightedSquareSum (hk : F.IsPairingKernel j k d) :
    Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x l g) := by
  -- Descending induction on the floor `l`, along the recursion of `weightedSquareSum`; from `𝔰.n`
  -- on the function vanishes. The recursion is run at the points `x = g = 1`, which the statement
  -- does not mention: they only fill the arguments, here and in the induction hypothesis.
  fun_induction F.weightedSquareSum k 1 l 1 with
  | case1 l _ hl ih =>
    have h_succ : Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x (l + 1) g) := ih 1
    simp only [weightedSquareSum.eq_1 _ _ _ l, hl, ite_true]
    fun_prop
  | case2 l _ hl =>
    simp only [weightedSquareSum.eq_1 _ _ _ l, hl, ite_false]
    fun_prop

/-- Let `k` be a pairing kernel at floor `j`: it obeys the rules of a correlation ⟪W g, W (d y)⟫,
with `d` commuting with `floorGroup j`. Consider the weighted square `F.weightedSquare j k x`. It is
left invariant under R^(j+1) = `partialUnitriangularGroup (j + 1)`. It vanishes at the points g that
are not near at `j + 1`. -/
lemma fixesLeft_weightedSquare_and_eq_zero (hk : F.IsPairingKernel j k d) :
    (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
    ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 := by
  refine ⟨fun s hs g ↦ ?_, fun g hg ↦ ?_⟩
  · -- Write `s = γ ν`: weight and kernel are invariant under `γ`; `ν` fixes the weight and
    -- multiplies the kernel by a character value, of modulus one.
    have hs_low : s ∈ partialUnitriangularGroup j := partialUnitriangularGroup_anti le_self_add hs
    obtain ⟨γ, hγ, ν, hν, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, s = γ * ν :=
      exists_floorGroup_mul_unipotentBelow hs_low
    have hγ_up : γ ∈ partialUnitriangularGroup (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 hs
    have h_weight : F.depthWeight j (γ * ν * g) x = F.depthWeight j g x := by simp [hs_low]
    have h_norm : ‖F.partialCorrelation (j + 1) k (γ * (ν * g)) (γ * (ν * (g * x)))‖ₑ =
        ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ := by
      rw [hk.partialCorrelation_mul_left j.le_succ ⟨hγ_up, hγ⟩, hk.equivariance hν hν]
      simp [← ofReal_norm]
    rw [weightedSquare, weightedSquare, h_weight, ← h_norm]
    simp only [mul_assoc]
  · have h_zero : F.partialCorrelation (j + 1) k g (g * x) = 0 :=
      not_imp_comm.1 hk.isNear_of_partialCorrelation_ne_zero hg
    simp [h_zero]

/-- Let `k` be a pairing kernel at floor `j`: it obeys the rules of a correlation ⟪W g, W (d y)⟫,
`d` commuting with `floorGroup j`. The sum 𝖻_j = `F.weightedSquareSum k x j` of the integrated
weighted squares of `k` over the floors from `j` on is left invariant under
R^(j) = `partialUnitriangularGroup j` and vanishes at the points g that are not near at `j`. -/
lemma fixesLeft_weightedSquareSum_and_eq_zero (hk : F.IsPairingKernel j k d) (x : T.G) :
    (partialUnitriangularGroup j).FixesLeft (F.weightedSquareSum k x j) ∧
    ∀ g : T.G, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0 := by
  -- Descending induction on the floor `j`, along the recursion of `weightedSquareSum`; from `𝔰.n`
  -- on the function vanishes. The recursion is run at the point `g = 1`, which the statement does
  -- not mention: it only fills the argument, here and in the induction hypothesis.
  fun_induction F.weightedSquareSum k x j 1 with
  | case2 j _ hj => simp [weightedSquareSum.eq_1 _ _ _ j, hj]
  | case1 j _ hj ih =>
    obtain ⟨h_sum_inv, h_sum_far⟩ :
        (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquareSum k x (j + 1)) ∧
          ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquareSum k x (j + 1) g = 0 :=
      ih 1 (hk.mono j.le_succ)
    obtain ⟨h_square_inv, h_square_far⟩ :
        (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
          ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 :=
      hk.fixesLeft_weightedSquare_and_eq_zero
    simp only [Subgroup.FixesLeft, weightedSquareSum.eq_1 _ _ _ j, hj, ite_true]
    refine ⟨fun s hs g ↦ ?_, fun g hg ↦ ?_⟩
    · -- The integrand is invariant under `partialUnitriangularGroup (j + 1)`, so
      -- `lintegral_floorMeasure_mul_right` absorbs `s`.
      have h_inv :
          (partialUnitriangularGroup (j + 1) ⊓ ⊤).FixesLeft fun σ : T.G ↦
            F.weightedSquare j k x (σ * g) + F.weightedSquareSum k x (j + 1) (σ * g) :=
        fun s ⟨hs, _⟩ σ ↦ by simp only [mul_assoc, h_square_inv s hs, h_sum_inv s hs]
      simpa only [mul_assoc] using lintegral_floorMeasure_mul_right le_top h_inv ⟨hs, ⟨⟩⟩
    · -- For `σ` in `floorGroup j` the point `σ g` is not near at `j + 1`, so the integrand
      -- vanishes.
      by_contra h_ne
      obtain ⟨σ, hσ, h_integrand⟩ : ∃ σ ∈ floorGroup j,
          F.weightedSquare j k x (σ * g) + F.weightedSquareSum k x (j + 1) (σ * g) ≠ 0 :=
        exists_ne_zero_of_ae F.ae_floorMeasure_mem h_ne
      have h_far : ¬F.IsNear (j + 1) (σ * g) := fun h_near ↦ hg (h_near.of_floorGroup_mul hσ)
      exact h_integrand (by rw [h_square_far _ h_far, h_sum_far _ h_far, add_zero])

/-- Cauchy–Schwarz on floor `l` for a pairing kernel `k`. Suppose that for every point z the
θ_l-integral of u(σz) over the σ with σz near at `l + 1` is at most `K`, and that ‖k_{l+1}(σg,
σy)‖² ≤ u(σg)·v(σ) for σ in `floorGroup l`, with `u` and `v` measurable. Then the square of
`F.pivotL1Norm l k g y`, the θ_l-integral of ‖k_{l+1}(σg, σy)‖, is at most `K` times the
θ_l-integral of `v`. -/
lemma pivotL1Norm_sq_le (hk : F.IsPairingKernel j k d) {u v : T.G → ENNReal}
    (h_mass : F.FloorMassLe l K u)
    (h_bound : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ * g) * v σ)
    (hu : Measurable u := by fun_prop) (hv : Measurable v := by fun_prop) :
    F.pivotL1Norm l k g y ^ 2 ≤ K * ∫⁻ σ : T.G, v σ ∂F.floorMeasure l := by
  classical
  -- `F.floorMeasure l` lives on `floorGroup l`, so the integrand may be cut to that group; the cut
  -- function `f` vanishes outside the set `N` on which `h_mass` bounds the integral of `u`.
  let f : T.G → ENNReal :=
    indicator (T.floorGroup l) fun σ ↦ ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ
  let N : Set T.G := {σ | F.IsNear (l + 1) (σ * g)}
  have h_supp : f.support ⊆ N := by
    intro σ hσ
    obtain ⟨-, h_ne⟩ := indicator_apply_ne_zero.1 hσ
    exact hk.isNear_of_partialCorrelation_ne_zero (enorm_ne_zero.1 h_ne)
  have h_sq (σ : T.G) : f σ ^ 2 ≤ u (σ * g) * v σ := by
    by_cases hσ : σ ∈ floorGroup l
    · simpa [f, hσ] using h_bound σ hσ
    · simp [f, hσ]
  calc
    F.pivotL1Norm l k g y ^ 2 = (∫⁻ σ in N, f σ ∂F.floorMeasure l) ^ 2 := by
      rw [setLIntegral_eq_of_support_subset h_supp, lintegral_floorMeasure_congr rfl eqOn_indicator,
        pivotL1Norm]
    _ ≤ (∫⁻ σ in N, u (σ * g) ∂F.floorMeasure l) * ∫⁻ σ in N, v σ ∂F.floorMeasure l :=
      sq_lintegral_le (by fun_prop) (by fun_prop) h_sq
    _ ≤ K * ∫⁻ σ, v σ ∂F.floorMeasure l := by grw [h_mass g, setLIntegral_le_lintegral]

/-- Cauchy–Schwarz on floor `l` for a pairing kernel `k`, without a weight: if for every `g` the σ
with σ g near at `l + 1` have θ_l-mass at most `K` (`F.FloorMassLe l K 1`), where
θ_l = `F.floorMeasure l`, then the square of `F.pivotL1Norm l k g y` is at most `K` times the
θ_l-integral of ‖`F.partialCorrelation (l + 1) k (σ * g) (σ * y)`‖². -/
lemma pivotL1Norm_sq_le_of_floorMassLe_one (hk : F.IsPairingKernel j k d)
    (h_mass : F.FloorMassLe l K 1) :
    F.pivotL1Norm l k g y ^ 2 ≤
      K * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure l :=
  hk.pivotL1Norm_sq_le h_mass fun _ _ ↦ (one_mul _).ge

/-- Let `k` be a pairing kernel at any floor `j`, and let `l ≤ 𝔰.ϱ`. Then
`F.weightedSquareIntegral l k x`, the integral of `F.weightedSquareSum k x l` against θ_{l−1} ∗ ⋯ ∗
θ₀, is the integral of the weighted square `F.weightedSquare l k x` against θ_l ∗ ⋯ ∗ θ₀ plus
`F.weightedSquareIntegral (l + 1) k x`. -/
lemma weightedSquareIntegral_eq_add_succ (hk : F.IsPairingKernel j k d) (hl : l ≤ 𝔰.ϱ) :
    F.weightedSquareIntegral l k x =
      ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) +
        F.weightedSquareIntegral (l + 1) k x := by
  -- Split off the last factor `F.floorMeasure l` of `descConv F.floorMeasure 0 (l + 1)`; the inner
  -- integral is `F.weightedSquareSum k x l`.
  rw [weightedSquareIntegral, weightedSquareIntegral, ← lintegral_add_left (by fun_prop),
    descConv_succ, lintegral_mconv_symm (by fun_prop)]
  exact lintegral_congr fun g ↦ by rw [weightedSquareSum, ite_eq_left (Nat.lt_succ_of_le hl)]

/-- For a pairing kernel `k` and `l ≤ 𝔰.n`, `F.weightedSquareIntegral l k x`, the integrated sum of
the weighted squared correlations from floor `l` on, is at most `F.weightedSquareIntegral 0 k x`,
the same quantity taken over all floors. -/
lemma weightedSquareIntegral_le_weightedSquareIntegral_zero (hk : F.IsPairingKernel j k d)
    (hl : l ≤ 𝔰.n) :
    F.weightedSquareIntegral l k x ≤ F.weightedSquareIntegral 0 k x := by
  induction l with
  | zero => rfl
  | succ l ih => grw [← ih (by lia), hk.weightedSquareIntegral_eq_add_succ (l := l) (by lia),
    ← le_add_self]

end IsPairingKernel

end New.Floors.PlaceData

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)

/-! ### Integrals of inverse depth weights and weighted squares over several floors -/

/-- Deep vectors are rare, one floor. Let `Γ` be a gauge for the data `F` of a place, with constant
Λ = `Γ.loss`, let n = `𝔰.n` = ϱ + 1 be the number of floors, each with its measure
`F.floorMeasure a`, and let `x` lie in `F.positions`. The inverse depth weight
`F.invDepthWeight (a + 1) x` at `σ g` has integral over the `σ` of floor `a` at most Λ^(10⁴ n) times
the inverse depth weight of length `a` at `g`. -/
lemma Gauge.lintegral_invDepthWeight_floorMeasure_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    (a : Fin 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (a + 1) x (σ * g) ∂F.floorMeasure a ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) * F.invDepthWeight a x g := by
  -- On floor `a` the integrand is `F.invDepthWeight a x g` times the power of the depth, cut to the
  -- near points.
  have h_set : MeasurableSet {σ : T.G | F.IsNear (a + 1) (σ * g)} :=
    measurable_mul_const g measurableSet_isNear
  have h_eq : ∀ σ ∈ floorGroup a.val, F.invDepthWeight (a + 1) x (σ * g) =
      {σ : T.G | F.IsNear (a + 1) (σ * g)}.indicator
        (fun σ : T.G ↦ F.depth a (σ * g) x ^ F.volumeExponent * F.invDepthWeight a x g) σ := by
    intro σ hσ
    by_cases h_near : F.IsNear (a + 1) (σ * g)
    · simp [invDepthWeight, h_near, h_near.of_floorGroup_mul hσ, depthWeight_succ, ENNReal.mul_inv,
        mem_partialUnitriangularGroup_of_mem_floorGroup hσ, depth_ne_zero, depth_ne_top,
          ENNReal.inv_pow,
        mul_comm]
    · simp [invDepthWeight, h_near]
  rw [lintegral_floorMeasure_congr rfl h_eq, lintegral_indicator h_set,
    lintegral_mul_const _ (by fun_prop)]
  grw [Γ.floorMassLe_depth_pow a hx g]

/-- Deep vectors are rare, several floors. Let `Γ` be a gauge for the place datum `F`, with constant
Λ = `Γ.loss`, let n = `𝔰.n` and `l + i ≤ ϱ`, and let `x` lie in `F.positions`. The inverse depth
weight of length `l + i` at `σ g` has integral over the `σ` in the `i` floors from `l` on at most
Λ^(10⁴ n i) times the inverse depth weight of length `l` at `g`. -/
lemma Gauge.lintegral_invDepthWeight_descConv_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (l + i) x (σ * g) ∂descConv F.floorMeasure l i ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ i * F.invDepthWeight l x g := by
  induction i generalizing l g with
  | zero => simp [descConv]
  | succ i ih =>
    let C : ℝ≥0∞ := Γ.loss ^ (10 ^ 4 * 𝔰.n)
    -- Integrate over floor `l` last, and apply the bound for the floors from `l + 1` on.
    calc ∫⁻ σ, F.invDepthWeight (l + (i + 1)) x (σ * g) ∂descConv F.floorMeasure l (i + 1)
        = ∫⁻ τ, ∫⁻ σ, F.invDepthWeight (l + 1 + i) x (σ * (τ * g))
            ∂descConv F.floorMeasure (l + 1) i ∂F.floorMeasure l := by
          rw [descConv, lintegral_mconv_symm (by fun_prop)]
          simp only [mul_assoc, add_assoc, add_comm 1 i]
      _ ≤ ∫⁻ τ, C ^ i * F.invDepthWeight (l + 1) x (τ * g) ∂F.floorMeasure l :=
          lintegral_mono fun τ ↦ ih (by lia) (τ * g)
      _ ≤ C ^ i * (C * F.invDepthWeight l x g) := by
          rw [lintegral_const_mul _ (by fun_prop)]
          grw [Γ.lintegral_invDepthWeight_floorMeasure_le hx ⟨l, by lia⟩]
      _ = C ^ (i + 1) * F.invDepthWeight l x g := by rw [pow_succ, mul_assoc]

/-- Let `k` be a pairing kernel at any floor `j`, `x` any point of the group and `l + i ≤ ϱ`. The
weighted square of floor `l + i`, taken at the pair `σ g`, `σ g x`, has integral over `σ` against
the convolution of the measures of the floors from `l` to `l + i` at most
`F.weightedSquareSum k x l g`, of which it is one term once the recursion is unfolded. -/
lemma PlaceData.IsPairingKernel.lintegral_weightedSquare_le_weightedSquareSum {x : T.G}
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ)
    (g : T.G) :
    ∫⁻ σ : T.G, F.weightedSquare (l + i) k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by
  induction i generalizing l g with
  | zero =>
    grw [weightedSquareSum, ite_eq_left (by lia), ← le_self_add]
    simp [descConv]
  | succ i ih =>
    calc ∫⁻ σ, F.weightedSquare (l + (i + 1)) k x (σ * g) ∂descConv F.floorMeasure l (i + 1 + 1)
        = ∫⁻ τ, ∫⁻ σ, F.weightedSquare (l + 1 + i) k x (σ * (τ * g))
            ∂descConv F.floorMeasure (l + 1) (i + 1) ∂F.floorMeasure l := by
          rw [descConv, lintegral_mconv_symm (by fun_prop)]
          simp only [mul_assoc, add_assoc, add_comm 1 i]
      _ ≤ ∫⁻ τ, F.weightedSquareSum k x (l + 1) (τ * g) ∂F.floorMeasure l :=
          lintegral_mono fun τ ↦ ih (by lia) (τ * g)
      _ ≤ F.weightedSquareSum k x l g := by
          conv_rhs => rw [weightedSquareSum, ite_eq_left (by lia)]
          exact lintegral_mono fun τ ↦ le_add_self

/-- Let μ be a measure on the group, in the variable x, let j ≤ ϱ and let k be a pairing kernel at
floor j. If for every floor l with `j ≤ l ≤ 𝔰.ϱ` the integral of the weighted square of floor l,
over g against the convolution θ_l ∗ ⋯ ∗ θ₀ of the floor measures and over x against μ, is at most
`c`, then the weighted square integral `F.weightedSquareIntegral j k x` has μ-integral at most
`𝔰.n * c`. -/
theorem lintegral_weightedSquareIntegral_le_of_lintegral_le {k : T.G → T.G → ℂ} {d : T.G} {c : ℝ≥0∞}
    {μ : Measure T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ)
    (h_term : ∀ {l : ℕ}, j ≤ l → l ≤ 𝔰.ϱ →
      ∫⁻ x : T.G, ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) ∂μ ≤ c) :
    ∫⁻ x : T.G, F.weightedSquareIntegral j k x ∂μ ≤ 𝔰.n * c := by
  -- Add up the terms, from the top floor down to floor `j`.
  have h_partial (l : ℕ) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ + 1) :
      l * c + ∫⁻ x, F.weightedSquareIntegral l k x ∂μ ≤ 𝔰.n * c := by
    induction hl using Nat.decreasingInduction with
    | self => simp [weightedSquareIntegral, weightedSquareSum]
    | of_succ l hl ih =>
      have hl' : l ≤ 𝔰.ϱ := by lia
      calc l * c + ∫⁻ x, F.weightedSquareIntegral l k x ∂μ
          ≤ l * c + (c + ∫⁻ x, F.weightedSquareIntegral (l + 1) k x ∂μ) := by
            simp only [hK.weightedSquareIntegral_eq_add_succ hl']
            grw [lintegral_add_left (by fun_prop), h_term hjl hl']
        _ = (l + 1 : ℕ) * c + ∫⁻ x, F.weightedSquareIntegral (l + 1) k x ∂μ := by
            rw [Nat.cast_succ, add_one_mul, add_assoc]
        _ ≤ 𝔰.n * c := ih (by lia)
  exact le_add_self.trans (h_partial j le_rfl hj.step)

/-! ### The bound for one frame -/

/-- For a pairing kernel `k`, the modulus of the correlation `F.partialCorrelation (l + 1) k` above
floor `l` does not change when its second point is multiplied on the left by an element `n` of
`unipotentBelow l`, the unipotent group of the first `l` floors. -/
lemma PlaceData.IsPairingKernel.enorm_partialCorrelation_mul_of_mem_unipotentBelow
    {k : T.G → T.G → ℂ} {d n : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hn : n ∈ unipotentBelow l) (g y : T.G) :
    ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ = ‖F.partialCorrelation (l + 1) k g y‖ₑ := by
  -- The two correlations differ by a value of `ψ`, which has modulus `1`.
  have h_law : F.partialCorrelation (l + 1) k (1 * g) (n * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (d * n * d⁻¹) - simpleRootSum 1)) *
        F.partialCorrelation (l + 1) k g y :=
    hK.equivariance (one_mem _) hn g y
  rw [one_mul] at h_law
  simp [h_law, ← ofReal_norm]

/-- The measure of the `ν` in the unipotent group of the first `l` floors for which `g⁻¹ ν y` lies
in the position ball. -/
def Gauge.closeMass (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure l

/-- The squared modulus of the correlation above floor `l`, cut to the pairs `(g, y)` for which the
positions `g⁻¹ ν y` in the position ball have positive measure: `∞ * m` is `0` for `m = 0` and `∞`
otherwise, so the minimum is `0` or the square. Such a `y` lies in `Γ.closeBelow l g`; the cut takes
the place of the indicator of that set because it is measurable in the pair. -/
def Gauge.cutSquare (k : T.G → T.G → ℂ) (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  (∞ * Γ.closeMass l g y) ⊓ ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2

/-- The cost of one step up from floor `l`: `Γ.floorConst l` below the top floor, and `1` on the top
floor, where only the group H is left, of mass at most `1` on near points. -/
def Gauge.climbConst (l : ℕ) : ℝ≥0∞ := if l < 𝔰.ϱ then Γ.floorConst l else 1

/-- If translating the Haar measure of the unipotent group of the first `l` floors by `σ` on the
left is the same as translating it by `t` on the right, then moving `g`, `y` to `σ g`, `t y` does
not change the mass of the position ball. -/
lemma Gauge.closeMass_mul_mul {l : ℕ} {g y σ t : T.G}
    (h : dirac σ ∗ₘ ascConv heisenbergMeasure l = ascConv heisenbergMeasure l ∗ₘ dirac t) :
    Γ.closeMass l (σ * g) (t * y) = Γ.closeMass l g y := by
  -- Substitute `ν ↦ σ⁻¹ ν t` in the integral on the right.
  have h_subst : Γ.closeMass l g y =
      ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (σ⁻¹ * ν * t * y))
        ∂ascConv heisenbergMeasure l :=
    lintegral_eq_of_dirac_mconv_eq h
  rw [h_subst]
  simp [closeMass, mul_assoc]

/-- For a pairing kernel `k`, the cut square of floor `l` is jointly measurable in its two
points. -/
@[fun_prop]
lemma Gauge.measurable_cutSquare {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d)
    (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := by
  have hB : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  unfold cutSquare closeMass
  fun_prop

/-- Let `g` be near at `a + 1`. Let `n₀` lie in the Heisenberg group `floorUnipotent a` and `ν₀` in
`unipotentBelow a`, and let `g⁻¹ ν₀ n₀ y` lie in the position ball `Γ.positionsOfSize`. Then there
are `t` in `partialUnitriangularGroup (a + 1) ⊓ floorGroup a` and `ν` in `unipotentBelow (a + 1)`
with two properties. First, the matrix `t ν g` has size 1 for the gauge `Γ`. Second, for each `n` in
the Heisenberg group with `n y` in `Γ.closeBelow a g`, some vector `v` differs from (t n₀ (t n)⁻¹ -
1) e*_a by a combination of the e_b, b < a (`CongrBelow`), and has size 17 after division by the
level unit `F.levelUnit`. -/
lemma Gauge.exists_centre_of_isNear (Γ : Gauge F) (a : Fin 𝔰.ϱ) {g y n₀ ν₀ : T.G}
    (h_near : F.IsNear (a + 1) g) (hn₀ : n₀ ∈ floorUnipotent a) (hν₀ : ν₀ ∈ unipotentBelow a)
    (hy₀ : g⁻¹ * (ν₀ * (n₀ * y)) ∈ Γ.positionsOfSize) :
    ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a, ∃ ν ∈ unipotentBelow (a + 1),
      Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
      ∀ n ∈ floorUnipotent a, n * y ∈ Γ.closeBelow a g → ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
  -- Write the element `ξ` that moves `g` into the box as `t * ν`. The point `t ν ν₀ n₀ y` is close
  -- to `ξ g`, and its translate by `t n (t n₀)⁻¹` lies in `Γ.closeBelow a (ξ g)`.
  obtain ⟨ξ, hξ, h_box⟩ := h_near
  obtain ⟨t, ht, ν, hν, rfl⟩ : ∃ t ∈ floorGroup a, ∃ ν ∈ unipotentBelow a, ξ = t * ν :=
    exists_floorGroup_mul_unipotentBelow (partialUnitriangularGroup_anti a.val.le_succ hξ)
  have ht_mem : t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a :=
    ⟨(mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 hξ, ht⟩
  have hν_succ : ν ∈ unipotentBelow (a + 1) := by grind
  refine ⟨t, ht_mem, ν, hν_succ, Γ.hasMatrixSize_boxSet h_box, ?_⟩
  rintro n hn ⟨μ, hμ, hy⟩
  -- Put `δ = n n₀⁻¹`; the translating element is `t δ t⁻¹`.
  let δ : T.G := n * n₀⁻¹
  have hδ : δ ∈ floorUnipotent a := mul_mem hn (inv_mem hn₀)
  have h_move : t * n * (t * n₀)⁻¹ ∈ floorUnipotent a := by
    obtain ⟨s, hs, r, hr, rfl⟩ : ∃ s ∈ floorGroup (a + 1), ∃ r ∈ floorUnipotent a, t = s * r :=
      exists_floorGroup_mul_floorUnipotent ht_mem
    have h_inner : r * δ * r⁻¹ ∈ floorUnipotent a := mul_mem (mul_mem hr hδ) (inv_mem hr)
    have h_outer : s * (r * δ * r⁻¹) * s⁻¹ ∈ floorUnipotent a :=
      conj_mem_floorUnipotent h_inner s hs
    simpa [δ, mul_assoc] using h_outer
  -- The translate is `t δ ν ν₀ n₀ y`, and `κ = t ν μ δ (ν ν₀)⁻¹ δ⁻¹ t⁻¹` moves it to `t ν μ n y`.
  let κ : T.G := t * (ν * μ * (δ * (ν * ν₀)⁻¹ * δ⁻¹)) * t⁻¹
  have h_conj : δ * (ν * ν₀)⁻¹ * δ⁻¹ ∈ unipotentBelow a :=
    conj_mem_unipotentBelow hδ.1 (inv_mem (mul_mem hν hν₀))
  have hκ : κ ∈ unipotentBelow a := conj_mem_unipotentBelow ht (mul_mem (mul_mem hν hμ) h_conj)
  have h_close : t * n * (t * n₀)⁻¹ * (t * ν * (ν₀ * (n₀ * y))) ∈ Γ.closeBelow a (t * ν * g) :=
    ⟨κ, hκ, by simpa [κ, δ, mul_assoc] using hy⟩
  have h_start : (t * ν * g)⁻¹ * (t * ν * (ν₀ * (n₀ * y))) ∈ Γ.positionsOfSize := by
    simpa [mul_assoc] using hy₀
  simpa [mul_assoc] using Γ.exists_lift_of_mem_closeBelow a h_box h_start h_move h_close

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- One floor up. Let `Γ` be a gauge (size bounds for the place data `F`), `k` a pairing kernel for
`F` whose twist `d` commutes with G^(j) = `floorGroup j`, and `j ≤ l ≤ ϱ`. The cut square
`Γ.cutSquare k l g y` is the squared modulus of the correlation `k` above floor `l`. It is set to
zero where the positions of `(g, y)` in the position ball have measure zero. Its integral over `n`
against `heisenbergMeasure l`, taken at `(g, n * y)`, is at most the step cost `Γ.climbConst l`
times the integral of `Γ.cutSquare k (l + 1)` at `(σ * g, σ * y)` against `F.floorMeasure (l + 1)`.
Below the top floor this is Parseval's formula; on the top floor it is Cauchy–Schwarz on
H = `T.besselH`. -/
lemma Gauge.lintegral_cutSquare_le (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ) (g y : T.G) :
    ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ≤
      Γ.climbConst l *
        ∫⁻ σ : T.G, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) := by
  have h_positions : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  by_cases h_closeMass : Γ.closeMass (l + 1) g y = 0
  · -- Then `Γ.closeMass l g (n * y) = 0` for almost every `n`, since the measure of the
    -- unipotent group of the first `l + 1` floors is that of the first `l` floors convolved with
    -- `heisenbergMeasure l`.
    have h_meas : Measurable fun n : T.G ↦ Γ.closeMass l g (n * y) := by
      unfold closeMass
      fun_prop
    have h_zero : ∫⁻ n : T.G, Γ.closeMass l g (n * y) ∂heisenbergMeasure l = 0 := by
      simpa (disch := fun_prop) [closeMass, ascConv, lintegral_mconv_symm, mul_assoc]
        using h_closeMass
    calc ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l
        ≤ ∫⁻ n : T.G, ∞ * Γ.closeMass l g (n * y) ∂heisenbergMeasure l :=
          lintegral_mono fun n ↦ inf_le_left
      _ = 0 := by rw [lintegral_const_mul _ h_meas, h_zero, mul_zero]
      _ ≤ _ := zero_le
  -- Otherwise the truncation on the right does nothing: by `closeMass_mul_mul` the mass of the
  -- position ball is the same at `σ g`, `σ y`.
  suffices h_uncut :
      ∫⁻ n : T.G, (∞ * Γ.closeMass l g (n * y)) ⊓ ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ ^ 2
          ∂heisenbergMeasure l ≤
        Γ.climbConst l * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1 + 1) k (σ * g) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (l + 1) by
    simpa +contextual only [cutSquare, Γ.closeMass_mul_mul
      (ascConv_heisenbergMeasure_dirac_comm _ _),
      top_mul h_closeMass, top_inf_eq] using h_uncut
  unfold climbConst
  split_ifs with hlϱ
  · -- Below the top floor this is Parseval, `Gauge.parseval_heisenbergMeasure_le`, at the
    -- frequency `F.levelUnit⁻¹`; on `floorUnipotent l` the function `Γ.cutSquare k l g (· * y)`
    -- vanishes off the set `S`.
    let a : Fin 𝔰.ϱ := ⟨l, hlϱ⟩
    let S : Set T.G :=
      {n ∈ floorUnipotent l | n * y ∈ Γ.closeBelow l g ∧ F.IsNear (l + 1) g}
    have h_twist (s : T.G) (hs : s ∈ floorUnipotent l) :
        F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ 0)) =
          F.levelUnit⁻¹.val * simpleRootSum s := by
      simp [hK.conj_eq_self _ (floorGroup_anti hjl hs.1), simpleRootSum_eq_zero_of_mem_besselH]
    have h_supp (n : T.G) (hn : n ∈ floorUnipotent l) (h_ne : Γ.cutSquare k l g (n * y) ≠ 0) :
        n ∈ S := by
      obtain ⟨h_mass, h_up⟩ : Γ.closeMass l g (n * y) ≠ 0 ∧
          F.partialCorrelation (l + 1) k g (n * y) ≠ 0 := by
        simpa [cutSquare] using h_ne
      obtain ⟨ν, hν, h_pos⟩ : ∃ ν ∈ unipotentBelow l,
          Γ.positionsOfSize.indicator (1 : T.G → ℝ≥0∞) (g⁻¹ * (ν * (n * y))) ≠ 0 :=
        exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow h_mass
      exact ⟨hn, ⟨ν, hν, Set.mem_of_indicator_ne_zero h_pos⟩,
        hK.isNear_of_partialCorrelation_ne_zero h_up⟩
    have h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a,
        ∃ ν ∈ unipotentBelow (a + 1), Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
          ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
            CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
            F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
      rintro n₀ ⟨hn₀, ⟨ν₀, hν₀, hy₀⟩, h_near⟩
      obtain ⟨t, ht, ν, hν, h_size, h_lift⟩ := Γ.exists_centre_of_isNear a h_near hn₀ hν₀ hy₀
      exact ⟨t, ht, ν, hν, h_size, fun n ⟨hn, h_close, _⟩ ↦ h_lift n hn h_close⟩
    refine (Γ.parseval_heisenbergMeasure_le a (ξ := F.levelUnit⁻¹) (u := F.levelUnit) (ε := 0)
      (C := 1)
      (hK.mono (hjl.trans l.le_succ)) g y h_twist
      (fun n hn h_ne ↦ ⟨h_supp n hn h_ne, by simp [a, cutSquare]⟩) h_centre).trans ?_
    -- The constant of Parseval's inequality is `Γ.floorConst l`.
    have h_freq : P.modulus (F.levelUnit⁻¹.val * F.levelUnit.val) = 1 := by simp
    have h_exp : 100 * 𝔰.n * (1 + 17 + 31) = 4900 * 𝔰.n := by ring
    rw [h_freq, h_exp, div_one, one_mul, floorConst]
    exact le_of_eq (by ring)
  · -- On the top floor `heisenbergMeasure l` is the unit mass, and Cauchy–Schwarz costs the
    -- constant 1.
    have hl_top : l = 𝔰.ϱ := by lia
    obtain ⟨-, -, h_mass⟩ := F.measureH_mem_and_invariant_and_le_one
    have h_vol : F.FloorMassLe (l + 1) 1 1 := fun g' ↦ by
      have h_le : F.measureH {h : T.G | ∃ u ∈ besselU, u * (h * g') ∈ F.boxSet} ≤ 1 := h_mass g'
      -- Without `Subtype.exists` both sets keep the same form.
      simpa [IsNear, hl_top, -Subtype.exists, Set.univ_inter] using h_le
    grw [heisenbergMeasure_eq_dirac_one (by lia),
      ← hK.pivotL1Norm_sq_le_of_floorMassLe_one h_vol, ← hK.enorm_partialCorrelation_le]
    simp

/-- All floors above `l`. Let `k` be a pairing kernel at floor `j` and `j ≤ l ≤ ϱ + 1`. The Haar
measure `F.groupMeasure` factors as the convolution of `ascConv heisenbergMeasure l`, the measure of
the unipotent group of the first `l` floors, with an s-finite measure `ρ`; and the integral of the
cut square against `ρ` and the floors up to `l`, times the costs of the floors below `l`, is at most
the product of all costs times the squared L² norm of the kernel.

The factorization is a form of Weil's quotient integral formula for the unipotent group of the
first `l` floors, with an s-finite measure `ρ` on the group in place of the invariant measure on
cosets. -/
lemma Gauge.exists_factor_cutSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ + 1) :
    ∃ ρ : Measure T.G, SFinite ρ ∧
      F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ ρ ∧
      (∏ a ∈ range l, Γ.climbConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, Γ.cutSquare k l g y ∂ρ ∂descConv F.floorMeasure 0 (l + 1) ≤
        (∏ a ∈ range 𝔰.ϱ, Γ.floorConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom
            0 := by
  have h_meas (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := Γ.measurable_cutSquare hK l
  induction hl using Nat.decreasingInduction with
  | self =>
    refine ⟨F.quotientMeasureFrom 0, inferInstance, by
      simp [partialGroupMeasure_zero_eq, ascConv], ?_⟩
    -- Above the top floor the kernel is not averaged and there is no cost.
    gcongr ?_ * ∫⁻ g, ∫⁻ y, ?_ ∂_ ∂_
    · simp [climbConst, prod_range, Fin.prod_univ_castSucc]
    · simp [cutSquare, partialCorrelation, descConv]
  | of_succ l hl ih =>
    -- By induction there is such a measure `ρ` for `l + 1`.
    obtain ⟨ρ, hρ, h_factor_succ, h_mass⟩ := ih (by lia)
    have h_factor : F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ (heisenbergMeasure l ∗ₘ ρ) := by
      rw [h_factor_succ, ascConv, mconv_assoc]
    refine ⟨heisenbergMeasure l ∗ₘ ρ, inferInstance, h_factor, le_trans ?_ h_mass⟩
    grw [prod_range_succ, mul_assoc, descConv_succ (l + 1), lintegral_mconv_symm (by fun_prop),
      ← lintegral_const_mul (Γ.climbConst l) (by fun_prop)]
    gcongr with g
    -- `Γ.cutSquare k (l + 1) g'` is left invariant under `unipotentBelow (l + 1)`, so
    -- `lintegral_mul_left_eq_of_factor` lets `y` move by `σ`.
    have h_shift (σ : T.G) (hσ : σ ∈ floorGroup (l + 1)) :
        ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂ρ =
          ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) y ∂ρ := by
      refine lintegral_mul_left_eq_of_factor h_factor_succ ae_ascConv_mem_unipotentBelow
        (fun ν hν ↦ (ascConv_heisenbergMeasure_invariant hν).1)
        (ascConv_heisenbergMeasure_dirac_comm _ hσ) (by fun_prop) fun ν hν y ↦ ?_
      have h_closeMass :
          Γ.closeMass (l + 1) (σ * g) (ν * y) = Γ.closeMass (l + 1) (σ * g) y := by
        simpa using Γ.closeMass_mul_mul (σ := 1) (g := σ * g) (y := y)
          (by simp [ascConv_heisenbergMeasure_invariant hν])
      simp [cutSquare, h_closeMass, hK.enorm_partialCorrelation_mul_of_mem_unipotentBelow hν]
    -- Apply `lintegral_cutSquare_le` for each `y`, swap the integrals and undo the shift.
    calc ∫⁻ y, Γ.cutSquare k l g y ∂heisenbergMeasure l ∗ₘ ρ
        = ∫⁻ y, ∫⁻ n, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ∂ρ :=
          lintegral_mconv_symm (by fun_prop)
      _ ≤ ∫⁻ y, Γ.climbConst l *
            ∫⁻ σ, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) ∂ρ :=
          lintegral_mono fun y ↦ Γ.lintegral_cutSquare_le hK hjl hl.le_pred g y
      _ = Γ.climbConst l *
            ∫⁻ σ, ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂ρ ∂F.floorMeasure (l + 1) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
      _ = Γ.climbConst l *
            ∫⁻ σ, ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) y ∂ρ ∂F.floorMeasure (l + 1) := by
          rw [lintegral_floorMeasure_congr rfl h_shift]

/-- One frame, one pivot. Let `k` be a pairing kernel at floor `j` and `j ≤ l ≤ ϱ`. Over the
position ball `Γ.positionsOfSize`, the squared modulus of the correlation above floor `l`, weighted
by `F.depthWeight l`, has integral at most the product of the costs `Γ.floorConst` of the floors
times the squared L² norm of the kernel. -/
theorem Gauge.lintegral_weightedSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, ∫⁻ g : T.G, F.weightedSquare l k x g
        ∂descConv F.floorMeasure 0 (l + 1) ∂F.groupMeasure ≤
      (∏ a ∈ range 𝔰.ϱ, Γ.floorConst a) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0 := by
  -- Put `x = g⁻¹ ν y` with `ν` in the unipotent group of the first `l` floors. The modulus of the
  -- correlation does not depend on `ν`, and the weight has bounded integral over `ν`.
  have h_positions : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  have h_meas : Measurable ↿(Γ.cutSquare k l) := Γ.measurable_cutSquare hK l
  obtain ⟨ρ, hρ, h_factor, h_mass⟩ := Γ.exists_factor_cutSquare_le hK hjl hl.step
  grw [← h_mass, lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  gcongr with g
  suffices h_inner : ∀ y : T.G,
      ∫⁻ ν, Γ.positionsOfSize.indicator (F.weightedSquare l k · g) (g⁻¹ * (ν * y))
          ∂ascConv heisenbergMeasure l ≤
        (∏ a ∈ range l, Γ.climbConst a) * Γ.cutSquare k l g y by
    rw [← lintegral_indicator h_positions, ← lintegral_mul_left_eq_self _ g⁻¹, h_factor,
      lintegral_mconv_symm (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_mono h_inner
  intro y
  have h_bound : (∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight l g) (g⁻¹ * (ν * y))
        ∂ascConv heisenbergMeasure l) * ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2 ≤
      (∏ a ∈ range l, Γ.climbConst a) * Γ.cutSquare k l g y := by
    by_cases h_up : F.partialCorrelation (l + 1) k g y = 0
    · simp [h_up]
    by_cases h_closeMass : Γ.closeMass l g y = 0
    · -- Almost no `ν` has `g⁻¹ ν y` in `Γ.positionsOfSize`, so the integral of the weight vanishes.
      rw [lintegral_congr_of_ae_imp ((lintegral_eq_zero_iff (by fun_prop)).1 h_closeMass)
        (g := fun _ ↦ 0) (by simp +contextual)]
      simp
    · have h_near : F.IsNear l g := (hK.isNear_of_partialCorrelation_ne_zero h_up).anti l.le_succ
      rw [cutSquare, top_mul h_closeMass, top_inf_eq]
      grw [Γ.lintegral_depthWeight_le hl g y h_near]
      gcongr with a ha
      have ha_lt : a < 𝔰.ϱ := (mem_range.1 ha).trans_le hl
      rw [climbConst, ite_eq_left ha_lt]
  refine le_of_eq_of_le ?_ h_bound
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
  simp [weightedSquare, hK.enorm_partialCorrelation_mul_of_mem_unipotentBelow hν, Set.indicator]

/-- **One frame.** Let `k` be a pairing kernel at floor `j ≤ ϱ`. Over the position ball
`Γ.positionsOfSize`, the integral of `F.weightedSquareIntegral j k` for `F.groupMeasure` is at most
`𝔰.n` = ϱ + 1 times the product of the costs `Γ.floorConst l`, l < ϱ, times the squared L² norm of
`k` for `F.quotientMeasureFrom 0` in each variable. -/
theorem Gauge.lintegral_weightedSquareIntegral_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, F.weightedSquareIntegral j k x ∂F.groupMeasure ≤
      𝔰.n * ((∏ l ∈ range 𝔰.ϱ, Γ.floorConst l) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0) :=
  lintegral_weightedSquareIntegral_le_of_lintegral_le hK hj fun hjl hl ↦
    Γ.lintegral_weightedSquare_le hK hjl hl

/-- Let `p`, `q` be sequences of units of the ring `A` of the place `P`, with modulus |·|, let
`j ≤ ϱ` and r_a = `𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))`. In the product over a < j of |p_a q_a|^(r_a) (the
squared `F.headDensity`), |p_a|^(-(2 r_a + 1)) (the squared `F.floorModulus`) and
|p_a / q_a|^(r_a + 1), the powers of |p_a| cancel and |q_0 ⋯ q_(j-1)|⁻¹ is left. -/
lemma PlaceData.headDensity_sq_mul_eq_modulus (F : PlaceData ι T m) (p q : ℕ → Aˣ) (hj : j ≤ 𝔰.ϱ) :
    F.headDensity j p q ^ 2 * (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2 *
        ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a)) =
      P.modulus (∏ a ∈ range j, q a)⁻¹.val := by
  rw [← Finset.prod_inv_distrib, Units.coe_prod, map_prod, headDensity, ← prod_pow, ← prod_pow,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha ↦ ?_
  rw [floorModulus]
  set r : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) with hr
  have h_exp : 𝔰.k + 2 * (𝔰.ϱ - a) = r + 1 := by grind
  have h_sqrt (z : ℝ≥0∞) : (z ^ (2⁻¹ : ℝ)) ^ 2 = z := rpow_inv_natCast_pow two_ne_zero z
  -- An identity of monomials in the units `p a`, `q a`: compare exponents additively.
  have h_units : (p a * q a) ^ r * (((p a)⁻¹ ^ r) ^ 2 * (p a)⁻¹) * (p a / q a) ^ (r + 1) =
      (q a)⁻¹ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div]
    module
  rw [h_exp, pow_right_comm, h_sqrt, mul_pow, h_sqrt, ← h_units]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]

/-- Let `W` be a cut Bessel function, j ≤ ϱ, 𝖬 = `F.groupMeasure` a Haar measure, `p` any sequence
of units, `q` a head of length `j` for the gauge `Γ`, and `S` a subset of the position ball of the
gauge `Γ'`. Let `f` have the gain `e` on `S`: f(x)² is at most e² times
`Γ.weightedSquareProduct j p q W x`, the product of the two second moments at x with its constants.
Then `F.headDensity j p q` times ∫_S f d𝖬 is at most e times the squared norm `F.pairingNormSq W` of
the correlation, times the product over l < ϱ of the `F.floorModulus l`,
`P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ)`, Λ^(1500000 n³ + 1) and Λ'^(25000 n²), where
Λ = `Γ.loss`, Λ' = `Γ'.loss` and n = ϱ + 1. -/
theorem Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq {p q : ℕ → Aˣ} {I : Type} [Fintype I]
    {W : T.G → EuclideanSpace ℂ I} (Γ Γ' : Gauge F) (hW_cut : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    [F.groupMeasure.IsHaarMeasure] (hq : Γ.IsHead j q) {S : Set T.G} {e : ℝ≥0∞} {f : T.G → ℝ≥0∞}
    (hS : S ⊆ Γ'.positionsOfSize)
    (h_point : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x : T.G in S, f x ∂F.groupMeasure ≤
      e * (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) *
        Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ'.loss ^ (25000 * 𝔰.n ^ 2) * F.pairingNormSq W *
          Γ.loss := by
  -- Square both sides. Cauchy–Schwarz splits the integral into two integrals of
  -- `weightedSquareIntegral`, which `Gauge.lintegral_weightedSquareIntegral_le` bounds by
  -- `pairingNormSq W`, the second up to the modulus `J` of left translation by `weylRatio j p q`.
  let D : ℝ≥0∞ := (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2
  let J : ℝ≥0∞ := ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))
  let V : ℝ≥0∞ := ∏ l ∈ range 𝔰.ϱ, Γ'.floorConst l
  have h_mod : F.headDensity j p q ^ 2 * D * J ≤ Γ.loss ^ 2 :=
    (F.headDensity_sq_mul_eq_modulus p q hj).trans_le
      (Γ.modulus_le 2 _ (Γ.mem_ofSize_mono (hq j le_rfl)))
  have ker₁ : F.IsPairingKernel 0 (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hW_cut 0
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hW_cut j p q
  have hW_meas : StronglyMeasurable W := hW_cut.stronglyMeasurable
  let N₁ : T.G → ℝ≥0∞ := F.weightedSquareIntegral 0 (frameCorrelation W 1)
  let N₂ : T.G → ℝ≥0∞ := F.weightedSquareIntegral j (frameCorrelation W (weylRatio j p q))
  let E₁ : ℝ≥0∞ := ∫⁻ x in Γ'.positionsOfSize, N₁ x ∂F.groupMeasure
  let E₂ : ℝ≥0∞ := ∫⁻ x in Γ'.positionsOfSize, N₂ x ∂F.groupMeasure
  have h_cs : (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2 ≤
      e ^ 2 * (D * Γ.floorsConst ^ 3 * E₁) * E₂ := by
    -- Bound `f`, which need not be measurable, by a square root; then enlarge `S`.
    let u : T.G → ℝ≥0∞ := fun x ↦ (e ^ 2 * Γ.weightedSquareProduct j p q W x) ^ (2⁻¹ : ℝ)
    have hu_meas : Measurable u := by fun_prop [weightedSquareProduct, weightedSquareIntegral]
    have hN₁ : Measurable N₁ := by fun_prop [weightedSquareIntegral]
    have hN₂ : Measurable N₂ := by fun_prop [weightedSquareIntegral]
    have hf_le (x : T.G) (hx : x ∈ S) : f x ≤ u x :=
      (le_rpow_inv_iff two_pos).2 (mod_cast h_point x hx)
    have hu_sq (x : T.G) : u x ^ 2 ≤ e ^ 2 * (D * Γ.floorsConst ^ 3 * N₁ x) * N₂ x :=
      (rpow_inv_natCast_pow two_ne_zero _).trans_le
        (by rw [weightedSquareProduct, mul_assoc (e ^ 2)])
    calc (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2
        ≤ (∫⁻ x in Γ'.positionsOfSize, u x ∂F.groupMeasure) ^ 2 := by
          grw [setLIntegral_mono hu_meas hf_le, lintegral_mono_set hS]
      _ ≤ (∫⁻ x in Γ'.positionsOfSize, e ^ 2 * (D * Γ.floorsConst ^ 3 * N₁ x) ∂F.groupMeasure) *
            E₂ :=
          sq_lintegral_le (by fun_prop) (by fun_prop) hu_sq
      _ = e ^ 2 * (D * Γ.floorsConst ^ 3 * E₁) * E₂ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ hN₁]
  have hE₁ : E₁ ≤ 𝔰.n * (V * F.pairingNormSq W) := by
    simpa only [V, PlaceData.pairingNormSq, frameCorrelation, one_mul] using
      Γ'.lintegral_weightedSquareIntegral_le ker₁ zero_le
  have hE₂ : E₂ ≤ 𝔰.n * (V * (J * F.pairingNormSq W)) := by
    -- Left translation by `weylRatio j p q` multiplies the inner integral by `J`.
    have h_translate (g : T.G) :
        ∫⁻ y, ‖⟪W g, W (weylRatio j p q * y)⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
          J * ∫⁻ y, ‖⟪W g, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 :=
      lintegral_weylRatio_mul (Φ := fun y ↦ ‖⟪W g, W y⟫_ℂ‖ₑ ^ 2) hj (by fun_prop)
    rw [PlaceData.pairingNormSq, ← lintegral_const_mul J (by fun_prop),
      ← lintegral_congr h_translate]
    exact Γ'.lintegral_weightedSquareIntegral_le ker₂ hj
  have h_rank : (𝔰.n : ℝ≥0∞) ≤ Γ'.loss ^ 𝔰.n := by
    grw [← Γ'.two_le_loss]
    exact_mod_cast 𝔰.n.lt_two_pow_self.le
  let C : ℝ≥0∞ :=
    (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ)
  have h_floors : Γ'.loss ^ 𝔰.n * V ≤ C * Γ'.loss ^ (25000 * 𝔰.n ^ 2) := by
    have h_exp : 𝔰.n + 4900 * 𝔰.n * 𝔰.ϱ ≤ 25000 * 𝔰.n ^ 2 := by nlinarith
    grw [← pow_le_pow_right₀ Γ'.one_le_loss h_exp]
    simp only [C, V, prod_mul_distrib, prod_const, card_range, ← pow_mul, pow_add]
    exact le_of_eq (by ring)
  -- It remains to collect the constants; `h_rank` and `h_floors` bound those that come from `Γ'`.
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow]
  calc F.headDensity j p q ^ 2 * (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2
      ≤ F.headDensity j p q ^ 2 *
          (e ^ 2 * (D * Γ.floorsConst ^ 3 * (𝔰.n * (V * F.pairingNormSq W))) *
            (𝔰.n * (V * (J * F.pairingNormSq W)))) := by grw [h_cs, hE₁, hE₂]
    _ = F.headDensity j p q ^ 2 * D * J * e ^ 2 * Γ.floorsConst ^ 3 * (𝔰.n * V) ^ 2 *
          F.pairingNormSq W ^ 2 := by ring
    _ ≤ Γ.loss ^ 2 * e ^ 2 * Γ.floorsConst ^ 3 * (C * Γ'.loss ^ (25000 * 𝔰.n ^ 2)) ^ 2 *
          F.pairingNormSq W ^ 2 := by grw [h_mod, h_rank, h_floors]
    _ = _ := by
      simp only [C, floorsConst]
      ring

end New.Floors

end

end GrhPort2

-- New.Spanning.Frames.FiniteDepth
section GrhPort3

/-!
# Depth, heads and far positions at the finite places

This file proves the facts about a large lattice datum at the finite places that bound the local
Bessel kernels: the sets 𝔡_a are fractional ideals, the heads of a nonvanishing form have integral
leading products, and a position far from the identity forces a small ideal. Here `R = integers` is
the ring of integers of `A`, K is the group of integral points of the unitary group (in statements,
`K : ℕ` is an exponent), K(g) is its principal congruence subgroup of level `g = F.levelUnit`, and
`n = 𝔰.n = ϱ + 1`. In the gauge `Γ` of scale `α` an element `a` has size `i` if `α ^ i * a ∈ R`, and
losses are powers of `Γ.loss = 2 / modulus α`.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_ideal_depth_eq`: at a near point the products
  with the stable vectors form an ideal of `R`, and the depth is its index.
* `New.Floors.IntegralPlace.IsLargeLatticeData.prod_mem_of_formMajorant_ne_zero`: the forms vanish
  unless the leading products of both heads are integral.
* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_gauge_of_formMajorant_ne_zero`: a scale
  adapted to two heads.
* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_volume_stableProducts_le`: a large denominator
  of `(x - 1) / g` forces a deep vector.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData`: the place data is given by a lattice, in a
  unimodular unitary group of large rank; its box `F.boxSet` is K.
* `New.Floors.PlaceData.stableProducts`: the set 𝔡_a of the products of e_a with the vectors that
  are stable at two points `x` and `x * y`.
* `New.Floors.PlaceData.IsNear`: `x` is near at `j` if a translate of `x` by
  `T.partialUnitriangularGroup j` lies in the box.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`: for a group `Z` with K(g) ≤ Z ≤ K, the
  vector whose coordinate at the coset K(g) z is `extendedBesselChar F.levelUnit (y * z⁻¹)`.
* `New.Floors.PlaceData.formMajorant`: an integral of moduli of orbital integrals that bounds the
  form of two heads.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- Let `F` be a large lattice datum, `R = integers` the ring of integers of `A` and `P.intUnits`
its set of units. The hypothesis `hB` has two parts: `B` is at least `2`, and the non-units of `R`
have volume at most `B⁻¹`. Then the group `K = unitaryLevel integers 1 T.splitGram` of integral
points of the unitary group has measure at least `2⁻¹ ^ 𝔰.n` for the measure `F.groupMeasure`. -/
theorem inv_two_pow_le_groupMeasure {B : ℝ≥0∞}
    (hB : 2 ≤ B ∧ volume ((P.integers : Set A) \ P.intUnits) ≤ B⁻¹) :
    2⁻¹ ^ 𝔰.n ≤ F.groupMeasure (unitaryLevel integers 1 T.splitGram) := by
  -- The non-units of `R` have volume at most `B⁻¹ ≤ 2⁻¹` and `R` has volume `1`.
  obtain ⟨hB_two, hB_volume⟩ := hB
  have h_units : 2⁻¹ ≤ volume P.intUnits :=
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := one_sub_inv_two.symm
      _ ≤ volume (P.integers : Set A) - volume (P.integers \ P.intUnits) := by
        rw [SemilocalField.volume_O]
        gcongr
        exact hB_volume.trans (ENNReal.inv_le_inv.2 hB_two)
      _ ≤ volume (P.integers \ (P.integers \ P.intUnits)) := le_measure_sdiff
      _ ≤ volume P.intUnits := measure_mono sdiff_sdiff_le
  -- The integral group is the box, of measure at least `volume P.intUnits ^ 𝔰.n`.
  grw [h_units, ← h.box_eq]
  exact h.le_partialGroupMeasure_boxSet 𝔰.ϱ 0 (zero_add _)

/-- For a large lattice datum, the set 𝔡_a = `F.stableProducts a x y` (the coordinates at the dual
of e_a of the vectors that are stable, `F.IsStable a`, at the points x and x y) is c R for some unit
c of A, where R = `integers`. -/
theorem exists_stableProducts_eq_unit_mul_integers (a : Fin 𝔰.ϱ) (x y : T.G) :
    ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} := by
  -- A stable vector `w` with second lift `w + d` is a point `(w, d)` of the lattice on which `X`
  -- is integral. The weight `wt` makes the coordinate of `w` at `e*_a` the leading one: larger
  -- weights belong to the `e*_b`, `b < a`, and to the coordinates of `d` off the `e_b`, `b < a`.
  let M (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  let X : Matrix (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) A :=
    fromBlocks (M x⁻¹) 0 (F.levelUnit⁻¹.val • (M x⁻¹ - M (x * y)⁻¹))
      (-F.levelUnit⁻¹.val • M (x * y)⁻¹)
  let wt : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → ℕ :=
    BesselIndex.level ⊕ᵥ fun k ↦ if BesselIndex.level k < a then 0 else 2 * 𝔰.ϱ + 1
  have hX : HasLeftInv X := by
    refine ⟨fromBlocks (M x) 0 (M (x * y) - M x) (-F.levelUnit.val • M (x * y)), ?_⟩
    simp [X, M, fromBlocks_multiply, smul_smul, mul_sub, sub_mul, mul_assoc]
  have h_close (w d : 𝔰.BesselIndex → A) : X *ᵥ (w ⊕ᵥ d) ∈ intVectors P.integers _ ↔
      (M x⁻¹ *ᵥ w, M (x * y)⁻¹ *ᵥ (w + d)) ∈ F.closePairs := by
    simp [closePairs_eq, X, fromBlocks_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, mulVec_add,
      intVectors, mul_sub, sub_add_eq_sub_sub, ← sub_eq_add_neg]
  have h_zero (w d : 𝔰.BesselIndex → A) :
      (∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex, wt (.inl (eStar a)) < wt l → (w ⊕ᵥ d) l = 0) ↔
        IsOrthogonalBelow a w ∧ CongrBelow a w (w + d) := by
    have hwt : wt (.inl (eStar a)) = 2 * 𝔰.ϱ - (a : ℕ) := by
      simp only [wt, Sum.elim_inl, Sum.elim_inr, BesselIndex.level]
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro b hb
        have hlt : wt (.inl (eStar a)) < wt (.inl (eStar b)) := by
          rw [hwt]
          simp only [wt, Sum.elim_inl, Sum.elim_inr, BesselIndex.level]
          have ha := a.isLt
          have hb' := b.isLt
          omega
        have h0 := hz (.inl (eStar b)) hlt
        simpa using h0
      · intro k hk
        have hlt : wt (.inl (eStar a)) < wt (.inr k) := by
          rw [hwt]
          simp only [wt, Sum.elim_inr]
          split_ifs with hk2
          · omega
          · omega
        have h0 := hz (.inr k) hlt
        have hd : d k = 0 := by simpa using h0
        calc (w + d) k = w k + d k := by simp [Pi.add_apply]
          _ = w k := by rw [hd, add_zero]
    · rintro ⟨h1, h2⟩ l hl
      rcases l with k | k
      · have hk : 2 * 𝔰.ϱ - (a : ℕ) < BesselIndex.level k := by
          rw [hwt] at hl
          simpa [wt] using hl
        rcases k with b | (c | b)
        · exfalso
          simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at hk
          have ha := a.isLt
          have hb' := b.isLt
          omega
        · exfalso
          simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at hk
          have ha := a.isLt
          omega
        · have hb : b.val < (a : ℕ) := by
            simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at hk
            have ha := a.isLt
            have hb' := b.isLt
            omega
          simpa using h1 b hb
      · have hk : 2 * 𝔰.ϱ - (a : ℕ) <
            (if BesselIndex.level k < (a : ℕ) then 0 else 2 * 𝔰.ϱ + 1) := by
          rw [hwt] at hl
          simpa [wt] using hl
        split_ifs at hk with hk2
        · omega
        · have hkk : (a : ℕ) ≤ BesselIndex.level k := by omega
          have hd : d k = 0 := by
            have h' : w k + d k = w k := by simpa [Pi.add_apply] using h2 k hkk
            calc d k = (w k + d k) - w k := by ring
              _ = 0 := by rw [h', sub_self]
          simpa using hd
  have h_alone : ∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex,
      wt l = wt (.inl (eStar a)) → l = .inl (eStar a) := by
    have hwt : wt (.inl (eStar a)) = 2 * 𝔰.ϱ - (a : ℕ) := by
      simp only [wt, Sum.elim_inl, Sum.elim_inr, BesselIndex.level]
    intro l hl
    rcases l with k | k
    · rw [hwt] at hl
      have hk : BesselIndex.level k = 2 * 𝔰.ϱ - (a : ℕ) := by simpa [wt] using hl
      rcases k with b | (c | b)
      · exfalso
        simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at hk
        have ha := a.isLt
        have hb' := b.isLt
        omega
      · exfalso
        simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at hk
        have ha := a.isLt
        omega
      · have hb : b = a := by
          simp only [BesselIndex.level, Sum.elim_inl, Sum.elim_inr] at hk
          have ha := a.isLt
          have hb' := b.isLt
          omega
        rw [hb]
    · exfalso
      rw [hwt] at hl
      have hk : (if BesselIndex.level k < (a : ℕ) then 0 else 2 * 𝔰.ϱ + 1) =
          2 * 𝔰.ϱ - (a : ℕ) := by simpa [wt] using hl
      split_ifs at hk with hk2
      · have ha := a.isLt
        omega
      · have ha := a.isLt
        omega
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, ∀ t : A,
      (∃ v : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → A, X *ᵥ v ∈ intVectors P.integers _ ∧
        (∀ l, wt (.inl (eStar a)) < wt l → v l = 0) ∧
        v (.inl (eStar a)) = t) ↔ c⁻¹.val * t ∈ integers :=
    exists_unit_leadingCoord_iff_mem_integers hX wt (.inl (eStar a)) h_alone
  refine ⟨c, Set.ext fun t ↦ Iff.trans ?_ (hc t)⟩
  constructor
  · rintro ⟨w, ⟨h_orth, w', h_congr, hw⟩, rfl⟩
    have h_add : w + (w' - w) = w' := add_sub_cancel w w'
    refine ⟨w ⊕ᵥ (w' - w), (h_close w (w' - w)).2 ?_, (h_zero w (w' - w)).2 ⟨h_orth, ?_⟩, rfl⟩
    · rwa [h_add]
    · rwa [h_add]
  · rintro ⟨v, hv_int, hv_zero, rfl⟩
    rw [← Sum.elim_comp_inl_inr v] at hv_int hv_zero
    obtain ⟨h_orth, h_congr⟩ :
        IsOrthogonalBelow a (v ∘ .inl) ∧ CongrBelow a (v ∘ .inl) (v ∘ .inl + v ∘ .inr) :=
      (h_zero (v ∘ .inl) (v ∘ .inr)).1 hv_zero
    exact ⟨v ∘ .inl,
      ⟨h_orth, v ∘ .inl + v ∘ .inr, h_congr, (h_close (v ∘ .inl) (v ∘ .inr)).1 hv_int⟩, rfl⟩

/-- For a large lattice datum, let x be near at a + 1. Then the set 𝔡_a = `F.stableProducts a x y`,
the coordinates at the dual of e_a of the vectors that are stable at x and x y, lies in the ring of
integers. -/
theorem stableProducts_subset {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) :
    F.stableProducts a x y ⊆ P.integers := by
  -- If `ξ x` is integral, so is `ξ w = (ξ x) (x⁻¹ w)`, which has the same product with `e_a`.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ T.partialUnitriangularGroup (a + 1), ξ * x ∈ F.boxSet := h_near
  rintro _ ⟨w, ⟨h_orth, w', -, hw⟩, rfl⟩
  rw [closePairs_eq] at hw
  have hw_int : x⁻¹.val.val *ᵥ w ∈ intVectors integers 𝔰.BesselIndex := hw.left
  obtain ⟨hξx_int, -⟩ : ξ * x ∈ unitaryLevel integers 1 T.splitGram := box_eq.le h_box
  have h_int : (ξ.val.val *ᵥ w) (eStar a) ∈ integers := by
    simpa [mul_assoc] using hξx_int.isIntMatrix.mulVec hw_int (eStar a)
  rwa [partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth] at h_int

/-- **Depth at the finite places.** For a large lattice datum, let x be near at a + 1. Then the set
𝔡_a = `F.stableProducts a x y`, the coordinates at the dual of e_a of the vectors that are stable at
x and x y, is an ideal of the ring of integers, and the depth of e_a, the inverse of the volume of
this set, is the index of this ideal. -/
theorem exists_ideal_depth_eq {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) (y : T.G) :
    ∃ I : Ideal P.integers,
      (∀ t : P.integers, t ∈ I ↔ ↑t ∈ F.stableProducts a x y) ∧ F.depth a x y = I.cardQuot := by
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} :=
    exists_stableProducts_eq_unit_mul_integers a x y
  have hc_mem : c.val ∈ P.integers := stableProducts_subset h_near (hc.ge (by simp))
  obtain ⟨I, -, hI_image, hI_card⟩ : ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {t : A | c⁻¹.val * t ∈ integers} ∧ I.cardQuot = (P.modulus c)⁻¹ :=
    exists_ideal_cardQuot_eq c hc_mem
  refine ⟨I, fun t ↦ ?_, ?_⟩
  · rw [hc, ← hI_image]
    exact integers.subtype_injective.mem_set_image.symm
  · rw [depth, hc, volume_setOf_mul_mem, modulus_inv, inv_inv, hI_card]

/-- For a large lattice datum and a group Z between the congruence subgroup K(g) and the integral
group K, if the finite Bessel vectors `Z.besselVector` at two points x and z are not orthogonal,
then for each a and each y the set 𝔡_a = `F.stableProducts a x y` contains a unit c of A lying in
the ring `integers`, and has volume at most the modulus of c. -/
theorem exists_unit_mem_stableProducts (a : Fin 𝔰.ϱ) {z : T.G} (y : T.G)
    (h_inner : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0) :
    ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a x y ∧
      volume (F.stableProducts a x y) ≤ P.modulus c := by
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} :=
    exists_stableProducts_eq_unit_mul_integers a x y
  obtain ⟨u, hu, v, hv, hux, -⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * z) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  have h_near : F.IsNear (a + 1) x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu,
    box_eq.ge hux⟩
  have hc_mem : c.val ∈ F.stableProducts a x y := hc.ge (by simp)
  have h_volume : volume (F.stableProducts a x y) = P.modulus c := by
    rw [hc, volume_setOf_mul_mem, modulus_inv, inv_inv]
  exact ⟨c, stableProducts_subset h_near hc_mem, hc_mem, h_volume.le⟩

/-- Let `F` be a large lattice datum with level unit `F.levelUnit`. Let `Z` be a group between the
congruence subgroup K(g) and the integral group K. Let `Γ` be a gauge, a notion of size together
with a scale. If the finite Bessel vectors `Z.besselVector x` and `Z.besselVector y` are not
orthogonal, there are u, v in the Bessel unipotent group `besselU` with (a) u x and v y in the box
`F.boxSet` of integral points, and (b) `Γ.HasMatrixSize 2` holding for (v y − u
x) / `F.levelUnit`. -/
theorem exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero {Γ : Gauge F}
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ besselU, ∃ v ∈ besselU,
      -- (a)
      u * x ∈ F.boxSet ∧ v * y ∈ F.boxSet ∧
      -- (b)
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
  obtain ⟨u, hu, v, hv, hux, h_close⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  -- `(v y - u x) / g = u x · ((u x)⁻¹ v y - 1) / g` is a product of integral matrices.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
    obtain ⟨hux_int, -⟩ := hux
    obtain ⟨-, h_congr⟩ := h_close
    simpa [mul_sub, mul_assoc, Units.smul_def] using hux_int.isIntMatrix.mul h_congr
  have hvy : v * y ∈ unitaryLevel integers 1 T.splitGram := by
    simpa [mul_assoc] using mul_mem hux (unitaryLevel_le_unitaryLevel_one h_close)
  -- The box is the integral group, and an integral column `ω` has size `1`, as `(ω, ω)` is a
  -- close pair.
  have h_size (ω : 𝔰.BesselIndex → A) (hω : ω ∈ intVectors P.integers 𝔰.BesselIndex) :
      ω ∈ Γ.vecsOfSize 1 := by
    have h_pair : (ω, ω) ∈ F.closePairs := closePairs_eq.ge ⟨hω, by simp⟩
    exact (Γ.mem_vecsOfSize_of_mem_closePairs h_pair).1
  exact ⟨u, hu, v, hv, box_eq.ge hux, box_eq.ge hvy,
    fun i j ↦ mem_ofSize_mono (h_size _ (fun k ↦ h_int k j) i)⟩

/-- Let `F` be a large lattice datum, `Z` a group between the congruence subgroup K(g) and the
integral group K, `j ≤ ϱ`, and let `p`, `q` be sequences of units. If the majorant `F.formMajorant`
of their form of floor `j` (an integral of moduli of orbital integrals of the Bessel vector of `Z`)
is nonzero at a point `x`, then the products `p 0 ⋯ p (l - 1)` and `q 0 ⋯ q (l - 1)`, `l ≤ j`, lie
in the ring `integers`. -/
theorem prod_mem_of_formMajorant_ne_zero (Z : F.IntermediateGroup) {j : ℕ}
    (hj : j ≤ 𝔰.ϱ) {p q : ℕ → Aˣ} {x : T.G}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) {l : ℕ} (hl : l ≤ j) :
    (∏ a ∈ Finset.range l, p a).val ∈ integers ∧ (∏ a ∈ Finset.range l, q a).val ∈ integers := by
  -- Where the integrand is not zero, the frames `y`, `y * x` and their translates by the inverses
  -- of the Weyl elements of `p` and of `q` respectively are near at `j`.
  obtain ⟨y, -, hy⟩ :
      ∃ y ∈ floorGroup 0,
        F.pivotL1Norm j (frameCorrelation Z.besselVector 1) y (y * x) *
          F.pivotL1Norm j (frameCorrelation Z.besselVector (weylRatio j p q))
            ((weylElem j p)⁻¹ * y) ((weylElem j p)⁻¹ * y * x) ≠ 0 :=
    exists_ne_zero_of_ae ae_partialGroupMeasure_mem hx
  obtain ⟨σ, hσ, h_first⟩ : ∃ σ ∈ floorGroup j,
      ⟪Z.besselVector (σ * y), Z.besselVector (1 * (σ * (y * x)))⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (left_ne_zero_of_mul hy)
  obtain ⟨τ, hτ, h_second⟩ : ∃ τ ∈ floorGroup j,
      ⟪Z.besselVector (τ * ((weylElem j p)⁻¹ * y)),
        Z.besselVector (weylRatio j p q * (τ * ((weylElem j p)⁻¹ * y * x)))⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (right_ne_zero_of_mul hy)
  have h_near {ρ z : T.G} (hρ : ρ ∈ floorGroup j) (hz : Z.besselVector (ρ * z) ≠ 0) :
      F.IsNear j z :=
    ((isCut_besselVector Z).isNear_of_ne_zero hz).of_floorGroup_mul hρ le_rfl
  have h_pair {ρ z z' : T.G} (hρ : ρ ∈ floorGroup j)
      (hz : ⟪Z.besselVector (ρ * z), Z.besselVector (ρ * z')⟫_ℂ ≠ 0) :
      F.IsNear j z ∧ F.IsNear j z' :=
    ⟨h_near hρ fun h_zero ↦ hz (by rw [h_zero, inner_zero_left]),
      h_near hρ fun h_zero ↦ hz (by rw [h_zero, inner_zero_right])⟩
  obtain ⟨h_y, h_yx⟩ : F.IsNear j y ∧ F.IsNear j (y * x) := h_pair hσ (by simpa using h_first)
  obtain ⟨h_py, h_qyx⟩ :
      F.IsNear j ((weylElem j p)⁻¹ * y) ∧ F.IsNear j ((weylElem j q)⁻¹ * (y * x)) :=
    h_pair hτ (by simpa [weylRatio, mul_assoc, ← (weylElem_mul_left_comm hτ).2] using h_second)
  -- In the gauge of scale `1` every size means integral.
  have h_minor {r : ℕ → Aˣ} {z : T.G} (hz : F.IsNear j z)
      (hrz : F.IsNear j ((weylElem j r)⁻¹ * z)) :
      (∏ a ∈ Finset.range l, r a).val ∈ integers := by
    obtain ⟨ξ, hξ⟩ : F.IsNear j z := hz
    simpa using head_products_mem_ofSize (h.gauge 1 (one_mem integers)
      (star_one A)).hasMatrixSize_boxSet hj hrz
      hξ l hl
  exact ⟨h_minor h_y h_py, h_minor h_yx h_qyx⟩

/-- Let `r` be a sequence of units of `A` all of whose products `r 0 ⋯ r (l - 1)`, `l ≤ j`, are
integral. Then some unit `β` of `A` lying in `integers` is an integral multiple of each of them and
of each `r i`, `i < j`, and the weight `finHeadWeight K j r` equals `√(genIndex β) ^ K`. Here
`genIndex β` is the inverse of the factor by which `β` scales Haar measure, and the weight is the
product of the numbers `√(genIndex (r 0 ⋯ r l)) ^ K` over `l < j`. -/
theorem exists_unit_multiple_of_prod_mem (j K : ℕ) (r : ℕ → Aˣ)
    (h_minor : ∀ l ≤ j, (∏ a ∈ Finset.range l, r a).val ∈ integers) :
    ∃ β : Aˣ, β.val ∈ integers ∧
      (∀ l ≤ j, (β / ∏ a ∈ Finset.range l, r a).val ∈ integers) ∧
      (∀ i < j, (β / r i).val ∈ integers) ∧
      finHeadWeight K j r = √(genIndex β.val) ^ K := by
  let β : Aˣ := ∏ l ∈ Finset.range (j + 1), ∏ a ∈ Finset.range l, r a
  have h_weight : finHeadWeight K j r = √(genIndex β.val) ^ K := by
    unfold β
    induction j with
    | zero => simp [finHeadWeight]
    | succ j ih =>
      have h_last : (∏ a ∈ Finset.range (j + 1), r a).val ∈ integers := h_minor (j + 1) le_rfl
      rw [finHeadWeight, prod_range_succ, ← finHeadWeight,
        ih fun l hl ↦ h_minor l (hl.trans j.le_succ), prod_range_succ _ (j + 1)]
      simp [h_last, ← Units.coe_prod, genIndex_pos, le_of_lt, mul_pow]
  have h_int (l : ℕ) (hl : l ∈ Finset.range (j + 1)) : (∏ a ∈ Finset.range l, r a).val ∈ integers :=
    h_minor l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  have hβ : β.val ∈ integers := by
    rw [Units.coe_prod]
    exact prod_mem h_int
  have h_div (l : ℕ) (hl : l ≤ j) : (β / ∏ a ∈ Finset.range l, r a).val ∈ integers := by
    rw [← prod_erase_eq_div (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl)), Units.coe_prod]
    exact prod_mem fun i hi ↦ h_int i (Finset.mem_of_mem_erase hi)
  refine ⟨β, hβ, h_div, fun i hi ↦ ?_, h_weight⟩
  have h_quot : β / r i = β / (∏ a ∈ Finset.range (i + 1), r a) * ∏ a ∈ Finset.range i, r a := by
    rw [prod_range_succ, div_mul_eq_div_div_swap, div_mul_cancel]
  rw [h_quot, Units.val_mul]
  exact mul_mem (h_div (i + 1) hi) (h_minor i hi.le)

/-- Let `g`, `β`, `γ` be units of `A` lying in `integers`, and `α` a unit with `modulus α = modulus
g * (modulus β * modulus γ) ^ 2`. If `4 E ≤ K`, then `(2 / modulus α) ^ E` is at most
`(2 / modulus g) ^ K` times `√(genIndex β) ^ K * √(genIndex γ) ^ K`. -/
theorem two_div_modulus_pow_le_mul_sqrt_genIndex_pow {α g β γ : Aˣ} (hg : g.val ∈ P.integers)
    (hβ : β.val ∈ P.integers) (hγ : γ.val ∈ P.integers)
    (h_modulus : P.modulus α = P.modulus g * (P.modulus β * P.modulus γ) ^ 2) {E K : ℕ}
    (hE : 4 * E ≤ K) :
    (2 / P.modulus α) ^ E ≤
      (2 / P.modulus g) ^ K * ENNReal.ofReal (√(genIndex β.val) ^ K * √(genIndex γ.val) ^ K) := by
  let b : ℝ≥0∞ := ENNReal.ofReal √(genIndex β.val)
  let c : ℝ≥0∞ := ENNReal.ofReal √(genIndex γ.val)
  have hb : (P.modulus β)⁻¹ = b ^ 2 := inv_modulus_eq_sqrt_genIndex_sq β
  have hc : (P.modulus γ)⁻¹ = c ^ 2 := inv_modulus_eq_sqrt_genIndex_sq γ
  have h_base : 2 / P.modulus α = 2 / P.modulus g * (b * c) ^ 4 :=
    calc 2 / P.modulus α
      _ = 2 / P.modulus g * ((P.modulus β)⁻¹ * (P.modulus γ)⁻¹) ^ 2 := by
        simp [h_modulus, div_eq_mul_inv, ENNReal.mul_inv, sq, mul_assoc]
      _ = 2 / P.modulus g * (b * c) ^ 4 := by rw [hb, hc, ← mul_pow, ← pow_mul]
  -- Compare powers base by base: each base is at least 1, and `4 * E ≤ K`.
  have hg_base : 1 ≤ 2 / P.modulus g := one_le_two.trans (two_le_two_div_modulus hg)
  have hb_base : 1 ≤ b := by simp [b, one_le_genIndex, hβ]
  have hc_base : 1 ≤ c := by simp [c, one_le_genIndex, hγ]
  have hE_le : E ≤ K := by lia
  calc (2 / P.modulus α) ^ E
    _ = (2 / P.modulus g) ^ E * (b * c) ^ (4 * E) := by rw [h_base, mul_pow, ← pow_mul]
    _ ≤ (2 / P.modulus g) ^ K * (b * c) ^ K :=
      mul_le_mul' (pow_le_pow_right₀ hg_base hE_le)
        (pow_le_pow_right₀ (one_le_mul hb_base hc_base) hE)
    _ = _ := by simp [b, c, mul_pow]

/-- Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Z` be a group between
the congruence subgroup of level `g` and the group of integral points, let `j ≤ 𝔰.ϱ`, and let `p`,
`q` be sequences of units of `A`. Suppose that the majorant `F.formMajorant` of their form of floor
`j`, for the Bessel vector of `Z`, is not zero at some point. Then there is a unit `α` of `A`, lying
in `integers` and fixed by the involution, with the following properties in the gauge `Γ` of scale
`α`. The inverses of the products `p 0 ⋯ p (l - 1)` and `q 0 ⋯ q (l - 1)`, `l ≤ j`, have size 1
(`Γ.IsHead`); so have `g⁻¹` if `j ≠ 0` and `1 / p i - 1 / q i` for `i < j`; and if `4 E ≤ K`, then
`Γ.loss ^ E` is at most `(2 / modulus g) ^ K` times the weights `New.finHeadWeight K j` of `p` and
`q`. -/
theorem exists_gauge_of_formMajorant_ne_zero {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    (Z : F.IntermediateGroup) {j : ℕ} (hj : j ≤ 𝔰.ϱ) (K : ℕ) (p q : ℕ → Aˣ)
    (h_ne : ∃ x : T.G, F.formMajorant j p q Z.besselVector x ≠ 0) :
    ∃ (α : Aˣ) (hα_mem : α.val ∈ integers) (hα_star : star α.val = α.val),
      let Γ : Gauge F := h.gauge α hα_mem hα_star
      Γ.IsHead j p ∧
      Γ.IsHead j q ∧
      (j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) ∧
      (∀ i : ℕ, i < j → (p i)⁻¹.val - (q i)⁻¹.val ∈ Γ.ofSize 1) ∧
      ∀ E : ℕ, 4 * E ≤ K →
        Γ.loss ^ E ≤
          (2 / P.modulus F.levelUnit) ^ K * ENNReal.ofReal
            (finHeadWeight K j p * finHeadWeight K j q) := by
  -- The leading products of `p` and `q` are integral. With common multiples `β` of those of `p`
  -- and `γ` of those of `q`, the scale `α = g * star (β * γ) * β * γ` has all the properties.
  have hg : F.levelUnit.val ∈ integers := by
    obtain ⟨-, -, hg, -⟩ := h.integral_data
    exact hg
  obtain ⟨x, hx⟩ : ∃ x : T.G, F.formMajorant j p q Z.besselVector x ≠ 0 := h_ne
  have h_minors (l : ℕ) (hl : l ≤ j) :
      (∏ a ∈ Finset.range l, p a).val ∈ integers ∧ (∏ a ∈ Finset.range l, q a).val ∈ integers :=
    prod_mem_of_formMajorant_ne_zero Z hj hx hl
  obtain ⟨β, hβ, hβ_minor, hβ_entry, hβ_weight⟩ : ∃ β : Aˣ, β.val ∈ integers ∧
      (∀ l ≤ j, (β / ∏ a ∈ Finset.range l, p a).val ∈ integers) ∧
        (∀ i < j, (β / p i).val ∈ integers) ∧
      finHeadWeight K j p = √(genIndex β.val) ^ K :=
    exists_unit_multiple_of_prod_mem j K p fun l hl ↦ (h_minors l hl).left
  obtain ⟨γ, hγ, hγ_minor, hγ_entry, hγ_weight⟩ : ∃ γ : Aˣ, γ.val ∈ integers ∧
      (∀ l ≤ j, (γ / ∏ a ∈ Finset.range l, q a).val ∈ integers) ∧
        (∀ i < j, (γ / q i).val ∈ integers) ∧
      finHeadWeight K j q = √(genIndex γ.val) ^ K :=
    exists_unit_multiple_of_prod_mem j K q fun l hl ↦ (h_minors l hl).right
  have h_star : (star (β * γ)).val ∈ integers := isAdelic.toIsStarStable.star_mem (mul_mem hβ hγ)
  let α : Aˣ := F.levelUnit * star (β * γ) * β * γ
  have hα_mem : α.val ∈ integers := mul_mem (mul_mem (mul_mem hg h_star) hβ) hγ
  have hα_star : star α.val = α.val := by
    simp [α, star_levelUnit, mul_comm, mul_left_comm, mul_assoc]
  let Γ : Gauge F := h.gauge α hα_mem hα_star
  have h_size (z : A) : z ∈ Γ.ofSize 1 ↔ α.val * z ∈ integers := by simp [Γ]
  -- A unit that divides `β` or `γ` divides `α`, and so does `g`.
  have h_dvd_left (u : Aˣ) (hu : (β / u).val ∈ integers) : α.val * u⁻¹.val ∈ integers := by
    have h_quot : α * u⁻¹ = F.levelUnit * star (β * γ) * γ * (β / u) := by
      simp only [α, div_eq_mul_inv, mul_assoc, mul_left_comm]
    rw [← Units.val_mul, h_quot]
    exact mul_mem (mul_mem (mul_mem hg h_star) hγ) hu
  have h_dvd_right (u : Aˣ) (hu : (γ / u).val ∈ integers) : α.val * u⁻¹.val ∈ integers := by
    have h_quot : α * u⁻¹ = F.levelUnit * star (β * γ) * β * (γ / u) := by
      simp only [α, div_eq_mul_inv, mul_assoc]
    rw [← Units.val_mul, h_quot]
    exact mul_mem (mul_mem (mul_mem hg h_star) hβ) hu
  have h_dvd_g : α.val * F.levelUnit⁻¹.val ∈ integers := by
    have h_quot : α * F.levelUnit⁻¹ = star (β * γ) * β * γ := by
      rw [mul_comm]
      simp only [α, mul_assoc, inv_mul_cancel_left]
    rw [← Units.val_mul, h_quot]
    exact mul_mem (mul_mem h_star hβ) hγ
  have h_close (i : ℕ) (hi : i < j) : α.val * ((p i)⁻¹.val - (q i)⁻¹.val) ∈ integers := by
    rw [mul_sub]
    exact sub_mem (h_dvd_left (p i) (hβ_entry i hi)) (h_dvd_right (q i) (hγ_entry i hi))
  -- The involution keeps the modulus.
  have h_modulus : P.modulus α = P.modulus F.levelUnit * (P.modulus β * P.modulus γ) ^ 2 := by
    simp only [α, Units.val_mul, Units.coe_star, map_mul, modulus_star, sq, mul_assoc]
  have hp_head : Γ.IsHead j p := fun l hl ↦ (h_size _).2 (h_dvd_left _ (hβ_minor l hl))
  have hq_head : Γ.IsHead j q := fun l hl ↦ (h_size _).2 (h_dvd_right _ (hγ_minor l hl))
  refine ⟨α, hα_mem, hα_star, hp_head, hq_head, fun _ ↦ (h_size _).2 h_dvd_g,
    fun i hi ↦ (h_size _).2 (h_close i hi), fun E hE ↦ ?_⟩
  change (2 / P.modulus α) ^ E ≤ _
  rw [hβ_weight, hγ_weight]
  exact two_div_modulus_pow_le_mul_sqrt_genIndex_pow hg hβ hγ h_modulus hE

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup K(g) = `F.congruenceSubgroup` and the group of integral points, and let `p`, `q` be any two
sequences of units. A point `x` at which the majorant `F.formMajorant` of their form of floor `j`,
for the Bessel vector of `Z`, does not vanish lies in `F.positions`, the set of products of a
conjugate of an element of the Bessel unipotent group `besselU` and an element of K(g). -/
theorem mem_positions_of_formMajorant_ne_zero {F : PlaceData ι T (m + 1)} {x : T.G}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) :
    x ∈ F.positions := by
  -- Some frames `σ * y` and `σ * y * x` pair; by
  -- `PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero`, `x` is then a conjugate by `σ * y`
  -- of an element of `besselU`, times an element of `F.congruenceSubgroup`, which is the form of a
  -- position.
  obtain ⟨y, -, hy⟩ :
      ∃ y ∈ floorGroup 0,
        F.pivotL1Norm j (frameCorrelation Z.besselVector 1) y (y * x) *
          F.pivotL1Norm j (frameCorrelation Z.besselVector (weylRatio j p q))
            ((weylElem j p)⁻¹ * y) ((weylElem j p)⁻¹ * y * x) ≠ 0 :=
    exists_ne_zero_of_ae ae_partialGroupMeasure_mem hx
  obtain ⟨σ, -, h_pair⟩ :
      ∃ σ ∈ floorGroup j, ⟪Z.besselVector (σ * y), Z.besselVector (1 * (σ * (y * x)))⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (left_ne_zero_of_mul hy)
  rw [one_mul] at h_pair
  obtain ⟨u, hu, v, hv, -, h_lev⟩ :
      ∃ u ∈ besselU, ∃ v ∈ besselU,
        u * (σ * y) ∈ unitaryLevel integers 1 T.splitGram ∧
        (u * (σ * y))⁻¹ * (v * (σ * (y * x))) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_pair
  have h_positions (z : T.G) : z ∈ F.positions ↔
      ∃ a : T.G, (∃ s : T.G, ∃ w ∈ besselU, s⁻¹ * w * s = a) ∧ ∃ k ∈ F.congruenceSubgroup,
        a * k = z := by
    obtain ⟨-, -, -, -, h_eq⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
    rw [h_eq]
    exact Set.mem_mul
  have h_factor :
      (σ * y)⁻¹ * (v⁻¹ * u) * (σ * y) * ((u * (σ * y))⁻¹ * (v * (σ * (y * x)))) = x := by
    simp [mul_assoc]
  exact (h_positions x).2 ⟨_, ⟨σ * y, v⁻¹ * u, mul_mem (inv_mem hv) hu, rfl⟩, _, h_lev, h_factor⟩

/-- Let `d i`, `i < ϱ`, be units of `A` lying in `integers`, and let `σ ≤ 1` satisfy `σ ^ 2 ≤ |d i|`
for `j ≤ i`. Then the `d i` with `j ≤ i` have a common multiple `C` in `integers`, a unit of `A`
fixed by the involution, of modulus at least `σ ^ (4 n)`. -/
theorem exists_star_eq_common_multiple {j : ℕ} {d : Fin 𝔰.ϱ → Aˣ}
    (hd_int : ∀ i : Fin 𝔰.ϱ, (d i).val ∈ P.integers) {σ : ℝ≥0∞} (hσ_le : σ ≤ 1)
    (hd_modulus : ∀ i : Fin 𝔰.ϱ, j ≤ i → σ ^ 2 ≤ P.modulus (d i)) :
    ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧
      σ ^ (4 * 𝔰.n) ≤ P.modulus C := by
  have hd_star (i : Fin 𝔰.ϱ) : star (d i).val ∈ P.integers :=
    isAdelic.toIsStarStable.star_mem (hd_int i)
  let C : Aˣ := ∏ i : Fin 𝔰.ϱ with j ≤ i.val, d i * star (d i)
  have hC : C.val ∈ P.integers := by simp [C, hd_int, hd_star, prod_mem, mul_mem]
  have hC_star : star C.val = C.val := by simp [C, mul_comm]
  have hC_div (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (C / d i).val ∈ P.integers := by
    have h_quot : C / d i = (∏ k ∈ ({k : Fin 𝔰.ϱ | j ≤ k.val} : Finset (Fin 𝔰.ϱ)).erase i, d k) *
        ∏ k : Fin 𝔰.ϱ with j ≤ k.val, star (d k) := by
      simp [C, hi, prod_mul_distrib, mul_div_right_comm, prod_erase_eq_div]
    simp [h_quot, hd_int, hd_star, prod_mem, mul_mem]
  have h_card : 2 * 2 * #{i : Fin 𝔰.ϱ | j ≤ i.val} ≤ 4 * 𝔰.n := by grind [card_finset_fin_le]
  refine ⟨C, hC, hC_star, hC_div, ?_⟩
  calc σ ^ (4 * 𝔰.n)
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, (σ ^ 2) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_right_of_le_one' hσ_le h_card
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, P.modulus (d i) ^ 2 :=
      prod_le_prod fun i hi ↦ pow_le_pow_left' (hd_modulus i (by simpa using hi)) 2
    _ = P.modulus C := by simp [C, sq]

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup of level `g` and the group of integral points, let `n = 𝔰.n`, and let `Γ` be the gauge of
scale `α`, in which size 1 means that `α` times the element lies in `integers` and
`Γ.loss = 2 / modulus α`. Let `c` divide every common denominator in `integers` of the entries of
`(x - 1) / g`, let `σ < 1` satisfy `modulus c * Γ.loss ^ (10 n · 99 n) ≤ σ ^ (400 n²)`, let `p`, `q`
be heads of length `j ≤ ϱ` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Suppose that the Bessel
vectors of `Z` at `y` and `y * x` are not orthogonal and that these two points, moved back by the
Weyl elements `weylElem j p` and `weylElem j q`, are near at `j`. Then for some `i ≥ j` the set
`F.stableProducts i y x`, the coordinates at the dual of e_i of the vectors that are stable at `y`
and `y * x`, has volume at most `σ ^ 2`. -/
theorem exists_volume_stableProducts_le {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    {x y : T.G} (Z : F.IntermediateGroup) {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    {α : Aˣ} {hα_mem : α.val ∈ integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα_mem hα_star) (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {c : Aˣ} {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ_bound : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2))
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear j ((weylElem j p)⁻¹ * y))
    (hq_near : F.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    ∃ i : Fin 𝔰.ϱ, j ≤ i ∧ volume (F.stableProducts i y x) ≤ σ ^ 2 := by
  by_contra! h_large
  -- Each ideal holds a unit `d i` lying in `integers` whose modulus bounds the volume of the ideal.
  have h_units (i : Fin 𝔰.ϱ) : ∃ d : Aˣ, d.val ∈ integers ∧ d.val ∈ F.stableProducts i y x ∧
      volume (F.stableProducts i y x) ≤ P.modulus d :=
    exists_unit_mem_stableProducts Z i x h_pair
  choose d hd_int hd_mem hd_vol using h_units
  obtain ⟨C, hC, hC_star, hC_div, hC_md⟩ : ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧ σ ^ (4 * 𝔰.n) ≤ P.modulus C :=
    exists_star_eq_common_multiple hd_int hσ_lt.le fun i hi ↦
      (h_large i hi).le.trans (hd_vol i)
  -- In the gauge of scale `α ^ (10 * 𝔰.n) * C` every `(d i)⁻¹`, `j ≤ i`, has size 1, so by
  -- `Gauge.hasMatrixSize_sub_one_of_stableProducts` the matrix `(x - 1) / g` has size `99 * 𝔰.n`.
  have h_scale : (α ^ (10 * 𝔰.n) * C).val ∈ integers := mul_mem (pow_mem hα_mem _) hC
  let Γ' : Gauge F :=
    h.gauge (α ^ (10 * 𝔰.n) * C) h_scale (by simp [hα_star, hC_star, mul_comm])
  have h_subset : Γ.ofSize (10 * 𝔰.n) ⊆ Γ'.ofSize 1 := by
    intro b hb
    have hb_int : α.val ^ (10 * 𝔰.n) * b ∈ integers := by simpa [hΓ] using hb
    simpa [Γ', mul_left_comm C.val, mul_assoc] using mul_mem hC hb_int
  have hd_inv (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (d i)⁻¹.val ∈ Γ'.ofSize 1 := by
    simpa [Γ', mul_assoc, div_eq_mul_inv] using mul_mem (pow_mem hα_mem _) (hC_div i hi)
  have h_size : Γ'.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ'.hasMatrixSize_sub_one_of_stableProducts Γ hj hp_head hq_head hg_size (fun _ ↦ h_subset)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z h_pair) hp_near hq_near
      fun i hi ↦ ⟨d i, hd_mem i, hd_inv i hi⟩
  -- That power of the scale is then a common denominator, so `c` divides it.
  have h_entries (i k : 𝔰.BesselIndex) :
      (α ^ (10 * 𝔰.n) * C).val ^ (99 * 𝔰.n) * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈
        integers :=
    h_size i k
  have h_dvd : c⁻¹.val * (α ^ (10 * 𝔰.n) * C).val ^ (99 * 𝔰.n) ∈ integers :=
    h_den _ (pow_mem h_scale _) h_entries
  have h_md : P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) := by
    refine Γ.modulus_le _ _ ?_
    simpa [hΓ, ← pow_mul, mul_left_comm c⁻¹.val, mul_pow] using h_dvd
  -- Compare moduli: `4 * 99 < 400` leaves a spare factor `σ < 1`.
  let X : ℝ≥0∞ := P.modulus (C ^ (99 * 𝔰.n)).val
  have hX_zero : X ≠ 0 := by simp [X]
  have hX_top : X ≠ ∞ := by simp [X]
  have hX_lt : X < X :=
    calc X = P.modulus c * P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val := by simp [X, ← map_mul]
      _ ≤ σ ^ (400 * 𝔰.n ^ 2) := by grw [h_md, hσ_bound]
      _ ≤ σ * (σ ^ (4 * 𝔰.n)) ^ (99 * 𝔰.n) := by
        simpa only [← pow_mul, ← pow_succ'] using pow_le_pow_right_of_le_one' hσ_lt.le (by lia)
      _ ≤ σ * X := by grw [hC_md, ← map_pow, ← C.val_pow_eq_pow_val]
      _ < X := by simpa using ENNReal.mul_lt_mul_left hX_zero hX_top hσ_lt
  exact hX_lt.false

end IntegralPlace.IsLargeLatticeData

end New.Floors

end

end GrhPort3

-- New.Spanning.Frames.Gains
section GrhPort4

/-!
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- **Separating the frames.** Let `p` be a head of length j ≤ ϱ with Weyl element
w_p = `weylElem j p`, let `x` be a position and `F.groupMeasure` a Haar measure. Let `B`, `B'` be
measurable, left invariant under `partialUnitriangularGroup j` and zero off the points near at `j`.
Suppose `f(g)² ≤ K · B(g) / wgt(g) · B'(w_p⁻¹ g) / wgt(w_p⁻¹ g)` where `f(g) ≠ 0`, for the weight
`wgt = F.depthWeight j · x`. Then the square of the integral of `f` against
`F.partialGroupMeasure 0 j` is at most `K · D² · ∫ B · ∫ B'`, with `B`, `B'` integrated against the
convolution of the measures of the floors below `j`. Here `D` is the product of the
`F.floorModulus a (p a)⁻¹` over a < j, times `Γ.floorsConst`. -/
theorem Gauge.sq_lintegral_le_mul_lintegral (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {f B B' : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hB : (partialUnitriangularGroup j).FixesLeft B ∧ ∀ g : T.G, ¬F.IsNear j g → B g = 0)
    (hB' : (partialUnitriangularGroup j).FixesLeft B' ∧ ∀ g : T.G, ¬F.IsNear j g → B' g = 0)
    (hB_meas : Measurable B) (hB'_meas : Measurable B')
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * (B g / F.depthWeight j g x) *
      (B' ((weylElem j p)⁻¹ * g) / F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤
      K * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
        (∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 j) *
        ∫⁻ g : T.G, B' g ∂descConv F.floorMeasure 0 j := by
  -- Cauchy–Schwarz with the weights crossed: `B` at `g` is paired with the inverse weight at
  -- `w_p⁻¹ g`, and conversely. Then integrate each inverse weight over the unipotent group.
  let D : ℝ≥0∞ := (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst
  have h_weight {Φ : T.G → ℝ≥0∞} (hΦ : ∀ g : T.G, ¬F.IsNear j g → Φ g = 0) (g : T.G) :
      Φ g / F.depthWeight j g x = Φ g * F.invDepthWeight j x g := by
    by_cases h_near : F.IsNear j g
    · simp [invDepthWeight, h_near, div_eq_mul_inv]
    · simp [hΦ g h_near]
  have h_cross (g : T.G) : f g ^ 2 ≤ B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g *
      (K * (B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g))) := by
    by_cases h_zero : f g = 0
    · simp [h_zero]
    refine (hf g h_zero).trans_eq ?_
    rw [h_weight hB.2, h_weight hB'.2]
    ring
  -- In the first integral put `w_p g` for `g`.
  have h_first : ∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j
    ≤
      D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j := by
    let Φ (g : T.G) : ℝ≥0∞ := B' g * F.invDepthWeight j x (weylElem j p * g)
    have hΦ_inv : (floorGroup j).FixesLeft Φ := by
      simp +contextual [Φ, weylElem_mul_left_comm, hB'.1]
    calc ∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j
        = ∫⁻ g, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j := by simp [Φ]
      _ = ∫⁻ g, Φ g ∂F.partialGroupMeasure 0 j :=
          lintegral_partialGroupMeasure_weylElem_inv_mul p (by fun_prop) hΦ_inv
      _ ≤ D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j := by
          rw [partialGroupMeasure_zero_eq]
          exact Γ.lintegral_mul_invDepthWeight_le hj hp hx .refl hB' hB'_meas
  -- In the second, `w_p⁻¹` is the Weyl element of the head `star p`.
  have h_second : ∫⁻ g, B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j
    ≤
      D * ∫⁻ g, B g ∂descConv F.floorMeasure 0 j := by
    grw [← weylElem_star, partialGroupMeasure_zero_eq,
      Γ.lintegral_mul_invDepthWeight_le hj hp.star_head hx .refl hB hB_meas]
    simp [D, floorModulus]
  calc (∫⁻ g, f g ∂F.partialGroupMeasure 0 j) ^ 2
      ≤ (∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j) *
          ∫⁻ g, K * (B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g)) ∂F.partialGroupMeasure 0
            j :=
        sq_lintegral_le (by fun_prop) (by fun_prop) h_cross
    _ ≤ (D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j) *
          (K * (D * ∫⁻ g, B g ∂descConv F.floorMeasure 0 j)) := by
        grw [lintegral_const_mul _ (by fun_prop), h_first, h_second]
    _ = _ := by ring

/-- The separation of the frames for the weighted squares of the two correlations ⟨W g, W y⟩ and ⟨W
g, W (w_q⁻¹ w_p y)⟩. Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `x` a position
and `F.groupMeasure` a Haar measure. Suppose that, where `f(g) ≠ 0`, the square f(g)² is at most
`K * Γ.floorsConst` times the two sums of weighted squares, at g and at w_p⁻¹ g, each divided by its
weight. Then the square of the integral of `f` against `F.partialGroupMeasure 0 j` is at most `K`
times `Γ.weightedSquareProduct j p q W x`, the product of the second moments
`F.weightedSquareIntegral` of the two correlations and of a constant that depends on `Γ` and `p`. -/
theorem Gauge.sq_lintegral_le_weightedSquareProduct (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure]
    {f : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * Γ.floorsConst *
      (F.weightedSquareSum (frameCorrelation W 1) x j g / F.depthWeight j g x) *
      (F.weightedSquareSum (frameCorrelation W (weylRatio j p q)) x j ((weylElem j p)⁻¹ * g) /
        F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤ K * Γ.weightedSquareProduct j p q W x := by
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio j p q)
  have ker₁ : F.IsPairingKernel j k₁ 1 := Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j k₂ (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  have h_norm : F.weightedSquareIntegral j k₁ x ≤ F.weightedSquareIntegral 0 k₁ x :=
    ker₁.weightedSquareIntegral_le_weightedSquareIntegral_zero hj.step
  calc (∫⁻ g, f g ∂F.partialGroupMeasure 0 j) ^ 2
      ≤ K * Γ.floorsConst * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
          F.weightedSquareIntegral j k₁ x * F.weightedSquareIntegral j k₂ x :=
        Γ.sq_lintegral_le_mul_lintegral hj hp hx (ker₁.fixesLeft_weightedSquareSum_and_eq_zero x)
          (ker₂.fixesLeft_weightedSquareSum_and_eq_zero x) (by fun_prop) (by fun_prop) hf
    _ ≤ K * Γ.weightedSquareProduct j p q W x := by
        grw [h_norm, weightedSquareProduct]
        exact le_of_eq (by ring)

/-- The modulus of the correlation of the kernel `k` above floor `a` at the points `y`, `y x`, cut
to the `y` at which the vector of floor `a` has depth at least `D`. -/
def PlaceData.deepModulus (F : PlaceData ι T m) (x : T.G) (D : ℝ≥0∞) (k : T.G → T.G → ℂ)
    (a : Fin 𝔰.ϱ) :
    T.G → ℝ≥0∞ :=
  {y : T.G | D ≤ F.depth a y x}.indicator fun y : T.G ↦ ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ

/-- For a pairing kernel `k`, the cut modulus `F.deepModulus x D k a` is measurable. -/
@[fun_prop]
lemma PlaceData.IsPairingKernel.measurable_deepModulus {k : T.G → T.G → ℂ} {d : T.G}
    (hK : F.IsPairingKernel j k d) (D : ℝ≥0∞) (a : Fin 𝔰.ϱ) :
    Measurable (F.deepModulus x D k a) := by
  have h_deep : MeasurableSet {y : T.G | D ≤ F.depth a y x} :=
    measurableSet_le measurable_const (by fun_prop)
  exact Measurable.indicator (by fun_prop) h_deep

/-- **The cut at the first deep vector.** Let `k` be a pairing kernel (`F.IsPairingKernel`), and
suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some vector from floor `l` on has
depth at least `D` at `σ g`. Then `F.pivotL1Norm l k g (g * x)`, the integral over floor `l` of the
modulus of the correlation from floor `l + 1` on, is at most a sum of pieces, one for each floor `a`
with `l ≤ a < ϱ`: the integral of `F.deepModulus x D k a` over the floors from `l` to `a`. -/
theorem PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus {k : T.G → T.G → ℂ} {d g : T.G}
    {D : ℝ≥0∞} {l : ℕ} (hK : F.IsPairingKernel j k d)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
      ∫⁻ σ : T.G, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) := by
  -- Downward induction on `l`: a frame is deep on floor `l`, or its first deep vector comes later.
  induction h_gap : 𝔰.ϱ - l generalizing l g with
  | zero =>
    -- No floor `a` has `l ≤ a`, so the kernel vanishes along the orbit.
    have h_vanish : ¬∃ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 := by
      rintro ⟨σ, hσ, h_ne⟩
      obtain ⟨a, hla, -⟩ : ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x := h_deep σ hσ h_ne
      lia
    have h_zero : F.pivotL1Norm l k g (g * x) = 0 := by
      by_contra h_ne
      exact h_vanish (exists_ne_zero_of_pivotL1Norm_ne_zero h_ne)
    simp [h_zero]
  | succ i ih =>
    lift l to Fin 𝔰.ϱ using (by lia)
    -- Each piece is an integral over floor `l` of an integral over the floors from `l + 1` to `a`.
    have h_piece (a : Fin 𝔰.ϱ) :
        ∫⁻ σ, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) =
          ∫⁻ σ, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
            ∂descConv F.floorMeasure (l + 1) (a - l) ∂F.floorMeasure l := by
      have h_meas : Measurable fun σ : T.G ↦ F.deepModulus x D k a (σ * g) := by fun_prop
      simp only [descConv, lintegral_mconv_symm h_meas, mul_assoc]
    rw [Finset.sum_congr rfl fun a _ ↦ h_piece a, ← lintegral_finsetSum _ (by fun_prop)]
    rw [pivotL1Norm]
    refine lintegral_mono_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
    by_cases h_first : D ≤ F.depth l (σ * g) x
    · -- The integrand is the term `a = l` of the sum.
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ zero_le) (a := l) (by simp))
      simp [descConv, deepModulus, h_first, mul_assoc]
    · -- The depth on floor `l` is the same at all `τ * (σ * g)`, so a later vector is deep.
      have h_later : ∀ τ ∈ floorGroup (l + 1), k (τ * (σ * g)) (τ * (σ * g * x)) ≠ 0 →
          ∃ a : Fin 𝔰.ϱ, l.val + 1 ≤ a ∧ D ≤ F.depth a (τ * (σ * g)) x := by
        intro τ hτ h_ne
        have h_mem : τ * σ ∈ floorGroup l.val := mul_mem (floorGroup_anti l.val.le_succ hτ) hσ
        have h_same : F.depth l (τ * (σ * g)) x = F.depth l (σ * g) x :=
          depth_mul_left (mem_partialUnitriangularGroup_of_mem_floorGroup hτ)
        obtain ⟨a, hla, h_depth⟩ : ∃ a : Fin 𝔰.ϱ, l.val ≤ a ∧ D ≤ F.depth a (τ * (σ * g)) x := by
          simpa only [mul_assoc] using h_deep (τ * σ) h_mem (by simpa only [mul_assoc] using h_ne)
        refine ⟨a, Nat.lt_of_le_of_ne hla fun h_eq ↦ h_first ?_, h_depth⟩
        rwa [← Fin.ext h_eq, h_same] at h_depth
      have h_len (a : Fin 𝔰.ϱ) (ha : l.val + 1 ≤ a) : a.val - (l + 1) + 1 = a - l := by lia
      calc ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ
          ≤ F.pivotL1Norm (l + 1) k (σ * g) (σ * g * x) := by
            grw [hK.enorm_partialCorrelation_le, mul_assoc]
        _ ≤ ∑ a : Fin 𝔰.ϱ with l.val + 1 ≤ a.val, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
              ∂descConv F.floorMeasure (l + 1) (a - l) :=
            (ih h_later (by lia)).trans_eq
              (Finset.sum_congr rfl fun a ha ↦ by rw [h_len a (mem_filter.1 ha).2])
        _ ≤ ∑ a : Fin 𝔰.ϱ with l.val ≤ a.val, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
              ∂descConv F.floorMeasure (l + 1) (a - l) :=
            sum_le_sum_of_subset (monotone_filter_right _ fun a _ ↦ Nat.le_of_succ_le)

/-- One piece of the cut. Let `Γ` be a gauge with constant Λ = `Γ.loss`, `k` a pairing kernel for
`j` and `d`, `x` a position, `l ≤ a` and `g` a point. The piece is the integral of
`F.deepModulus x ε⁻¹ k a (σ g)` in σ over the floors from `l` to `a`. Its square is at most ε^s
Λ^(10⁴ n ϱ) times the sum `F.weightedSquareSum k x l g` of the weighted squares from floor `l` on,
divided by the weight of length `l` at `g`. Here n = `𝔰.n`, and s = `F.volumeExponent` is the power
of the inverse depths in the weight `F.depthWeight`. -/
lemma Gauge.lintegral_deepModulus_sq_le {x : T.G} (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G}
    {l : ℕ} {a : Fin 𝔰.ϱ} (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions) (hla : l ≤ a)
    (ε : ℝ≥0∞) (g : T.G) :
    (∫⁻ σ : T.G, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2 ≤
      ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
        (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
  -- Cauchy–Schwarz against the inverse weight of length `a + 1`, whose integral is bounded by a
  -- power of Λ times `(F.depthWeight l g x)⁻¹`. The gain ε^s comes from `1 ≤ ε * F.depth a y x`,
  -- which holds where the deep modulus is not zero.
  have h_point (y : T.G) : F.deepModulus x ε⁻¹ k a y ^ 2 ≤
      ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x y * F.weightedSquare a k x y := by
    by_cases h_zero : F.deepModulus x ε⁻¹ k a y = 0
    · simp [h_zero]
    obtain ⟨h_depth, h_ne⟩ : ε⁻¹ ≤ F.depth a y x ∧ F.partialCorrelation (a + 1) k y (y * x) ≠
      0 := by
      simpa [deepModulus] using h_zero
    have h_inv : F.invDepthWeight (a + 1) x y = (F.depthWeight (a + 1) y x)⁻¹ := by
      simp [invDepthWeight, hK.isNear_of_partialCorrelation_ne_zero h_ne]
    have h_gain : 1 ≤ ε * F.depth a y x := by
      rwa [ENNReal.inv_le_iff_le_mul (by simp [depth_ne_top]) (by simp [depth_ne_zero])] at h_depth
    calc F.deepModulus x ε⁻¹ k a y ^ 2
        ≤ (ε * F.depth a y x) ^ F.volumeExponent * ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ ^
          2 := by
          grw [← h_gain]
          simp [deepModulus, h_depth]
      _ = ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x y * F.weightedSquare a k x y := by
          rw [h_inv, mul_pow, ← depthWeight_div_succ, div_eq_mul_inv]
          ring
  -- Write `a = l + i`, so that the integrals run over `i + 1` floors.
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a.val = l + i := Nat.exists_eq_add_of_le hla
  have h_len : a.val - l = i := by lia
  have h_weight : ∫⁻ σ, F.invDepthWeight (a + 1) x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ * (F.depthWeight l g x)⁻¹ := by
    have h_pow : (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ (i + 1) ≤ (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ :=
      pow_le_pow_right₀ (one_le_pow₀ Γ.one_le_loss) (by lia)
    have h_inv : F.invDepthWeight l x g ≤ (F.depthWeight l g x)⁻¹ := Set.indicator_le_self _ _ g
    grw [hi, add_assoc, Γ.lintegral_invDepthWeight_descConv_le hx (by lia), h_pow, h_inv]
  have h_square : ∫⁻ σ, F.weightedSquare a k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by
    grw [hi, hK.lintegral_weightedSquare_le_weightedSquareSum (by lia)]
  calc (∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2
      ≤ (∫⁻ σ, ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x (σ * g)
            ∂descConv F.floorMeasure l (i + 1)) *
          ∫⁻ σ, F.weightedSquare a k x (σ * g) ∂descConv F.floorMeasure l (i + 1) := by
        rw [h_len]
        exact sq_lintegral_le (by fun_prop) (by fun_prop) fun σ ↦ h_point (σ * g)
    _ ≤ ε ^ F.volumeExponent * ((Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ * (F.depthWeight l g x)⁻¹) *
          F.weightedSquareSum k x l g := by
        grw [lintegral_const_mul _ (by fun_prop), h_weight, h_square]
    _ = _ := by
        rw [div_eq_mul_inv]
        ring

/-- **Gain from a deep vector.** Let `x` be a position and `k` a pairing kernel
(`F.IsPairingKernel`), and suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some
vector from floor `l` on has depth at least `ε⁻¹` at `σ g`. Then the square of `F.pivotL1Norm`, the
integral over floor `l` of the modulus of the correlation from floor `l + 1` on, is at most
`ε ^ F.volumeExponent` times `Γ.floorsConst` times the sum of the weighted squared correlations from
floor `l` on, divided by the weight `F.depthWeight` of length `l`. -/
theorem Gauge.pivotL1Norm_sq_le_of_deep {k : T.G → T.G → ℂ} {d g : T.G} {ε : ℝ≥0∞} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ ε⁻¹ ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ^ 2 ≤ ε ^ F.volumeExponent * Γ.floorsConst *
      (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
  -- Cut into at most `𝔰.ϱ` pieces, each at most the square root of `B`.
  let B : ℝ≥0∞ := ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
    (F.weightedSquareSum k x l g / F.depthWeight l g x)
  have h_piece (a : Fin 𝔰.ϱ) (hla : l ≤ a) :
      ∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) ≤
        B ^ (2 : ℝ)⁻¹ :=
    (le_rpow_inv_iff two_pos).2 (mod_cast Γ.lintegral_deepModulus_sq_le hK hx hla ε g)
  have h_sum : F.pivotL1Norm l k g (g * x) ≤ 𝔰.ϱ * B ^ (2 : ℝ)⁻¹ := by
    calc F.pivotL1Norm l k g (g * x)
        ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
            ∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) :=
          hK.pivotL1Norm_le_sum_deepModulus h_deep
      _ ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val, B ^ (2 : ℝ)⁻¹ :=
          sum_le_sum fun a ha ↦ h_piece a (mem_filter.1 ha).2
      _ ≤ 𝔰.ϱ * B ^ (2 : ℝ)⁻¹ := by grw [sum_const, nsmul_eq_mul, card_finset_fin_le]
  have h_count : (𝔰.ϱ : ℝ≥0∞) ≤ Γ.loss ^ 𝔰.ϱ := by
    grw [← Γ.two_le_loss]
    exact_mod_cast 𝔰.ϱ.lt_two_pow_self.le
  have h_const : (Γ.loss ^ 𝔰.ϱ) ^ 2 * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ ≤ Γ.floorsConst := by
    have h_exp : 𝔰.ϱ * 2 + 10 ^ 4 * 𝔰.n * 𝔰.ϱ ≤ 10 ^ 6 * 𝔰.n ^ 3 := by lia
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ Γ.one_le_loss h_exp
  calc F.pivotL1Norm l k g (g * x) ^ 2
      ≤ (Γ.loss ^ 𝔰.ϱ) ^ 2 * (B ^ (2 : ℝ)⁻¹) ^ 2 := by grw [h_sum, h_count, mul_pow]
    _ = (Γ.loss ^ 𝔰.ϱ) ^ 2 * B := by
        have h_sq : (B ^ (2 : ℝ)⁻¹) ^ 2 = B := rpow_inv_natCast_pow two_ne_zero B
        rw [h_sq]
    _ = ε ^ F.volumeExponent * ((Γ.loss ^ 𝔰.ϱ) ^ 2 * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ) *
          (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
        simp only [B]
        ring
    _ ≤ _ := by grw [h_const]

/-- One position, no gain. Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` any
sequence of units, `x` a position and `F.groupMeasure` a Haar measure. Let `V` bound the mass of
floor `j`: for every g, the τ with τ g near at j + 1 have `F.floorMeasure j`-measure at most `V`.
Then Cauchy–Schwarz on floor `j` for each of the two factors `F.pivotL1Norm` gives `F.formMajorant
j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x`. -/
theorem Gauge.formMajorant_sq_le_of_floorMassLe (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) :
    F.formMajorant j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  -- Each pivot costs a factor `V`; the constant `Γ.floorsConst ≥ 1` is not needed.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun y _ ↦ ?_
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio j p q)
  let z : T.G := (weylElem j p)⁻¹ * y
  have h_pivot {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) (g : T.G) :
      F.pivotL1Norm j k g (g * x) ^ 2 ≤
        V * (F.weightedSquareSum k x j g / F.depthWeight j g x) := by
    grw [hK.pivotL1Norm_sq_le_of_floorMassLe_one h_vol, lintegral_partialCorrelation_sq_le hj]
  have h_const : 1 ≤ Γ.floorsConst := one_le_pow₀ Γ.one_le_loss
  calc (F.pivotL1Norm j k₁ y (y * x) * F.pivotL1Norm j k₂ z (z * x)) ^ 2
      ≤ V * (F.weightedSquareSum k₁ x j y / F.depthWeight j y x) *
          (V * (F.weightedSquareSum k₂ x j z / F.depthWeight j z x)) := by
        grw [mul_pow, h_pivot (Γ.isPairingKernel_frameCorrelation_one hk j),
          h_pivot (Γ.isPairingKernel_frameCorrelation hk j p q)]
    _ = V ^ 2 * 1 * (F.weightedSquareSum k₁ x j y / F.depthWeight j y x) *
          (F.weightedSquareSum k₂ x j z / F.depthWeight j z x) := by ring
    _ ≤ _ := by grw [h_const]

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` a second sequence of units,
`x` a position and `F.groupMeasure` a Haar measure. Let `V ≥ 1` bound the mass of floor `j`: for
every g, the τ with τ g near at j + 1 have `F.floorMeasure j`-measure at most `V`. Suppose that
every active point g has a floor a ≥ j with `σ⁻¹ ≤ F.depth a g x`. Then the square of the majorant
`F.formMajorant j p q W x` of the form at `x` is at most `σ ^ F.volumeExponent * V ^ 2` times
`Γ.weightedSquareProduct`, the product of the second moments of the two correlations with its
constants. -/
theorem Gauge.formMajorant_sq_le_of_hasDeepVector (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {σ V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) (hV : 1 ≤ V) (h_deep : F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  -- The second pivot is bounded by the mass `V`, the first by the lemma on a deep vector.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun y h_ne ↦ ?_
  have ker₁ : F.IsPairingKernel j (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  grw [mul_pow, ker₂.pivotL1Norm_sq_le_of_floorMassLe_one h_vol,
    lintegral_partialCorrelation_sq_le hj]
  -- The second modulus is not zero, so for some `τ` the function `W` vanishes at neither of the
  -- translates by `τ` of the two points.
  obtain ⟨τ, hτ, hτ_ne⟩ : ∃ τ ∈ floorGroup j, frameCorrelation W (weylRatio j p q)
      (τ * ((weylElem j p)⁻¹ * y)) (τ * ((weylElem j p)⁻¹ * y * x)) ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (right_ne_zero_of_mul h_ne)
  have h_ne_p : W (τ * ((weylElem j p)⁻¹ * y)) ≠ 0 := fun h ↦ hτ_ne (by simp [h])
  have h_ne_q : W (τ * ((weylElem j q)⁻¹ * (y * x))) ≠ 0 := fun h ↦
    hτ_ne (by simp [weylRatio, weylElem_mul_left_comm hτ, h, mul_assoc])
  -- Hence both points are near at `j` along the whole orbit of `y` under `floorGroup j`.
  have h_near {ρ : T.G} (hρ : ρ ∈ floorGroup j) {r : ℕ → Aˣ} {z : T.G}
      (hz : W (τ * ((weylElem j r)⁻¹ * z)) ≠ 0) : F.IsNear j ((weylElem j r)⁻¹ * (ρ * z)) := by
    refine .of_floorGroup_mul (hk.isNear_of_ne_zero ?_) (div_mem hτ hρ)
    simpa [weylElem_mul_left_comm hρ, div_eq_mul_inv, mul_assoc] using hz
  have h_deep_orbit (ρ : T.G) (hρ : ρ ∈ floorGroup j)
      (h_pair : frameCorrelation W 1 (ρ * y) (ρ * (y * x)) ≠ 0) :
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ σ⁻¹ ≤ F.depth a (ρ * y) x := by
    have h_inner : ⟪W (ρ * y), W (ρ * y * x)⟫_ℂ ≠ 0 := by simpa [mul_assoc] using h_pair
    have h_near_q : F.IsNear j ((weylElem j q)⁻¹ * (ρ * y * x)) := by
      simpa only [mul_assoc] using h_near hρ h_ne_q
    exact h_deep (ρ * y) ⟨h_inner, h_near hρ h_ne_p, h_near_q⟩
  grw [Γ.pivotL1Norm_sq_le_of_deep ker₁ hx h_deep_orbit, ← le_self_pow hV two_ne_zero]
  exact le_of_eq (by ring)

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `x` a position, `F.groupMeasure` a
Haar measure and `V ≥ 1` a bound for the mass of floor `j`. Write w_p = `weylElem j p` and
w_q = `weylElem j q`. Suppose that, if `σ < 1`, every active point g has a floor a ≥ j with
`σ⁻¹ ≤ F.depth a g x`; g is active when ⟨W g, W (g x)⟩ ≠ 0 and w_p⁻¹ g, w_q⁻¹ g x are near at j.
Then the square of the majorant of the form at `x` is at most `σ ^ F.volumeExponent * V ^ 2` times
`Γ.weightedSquareProduct`, the product of the second moments of the two correlations with its
constants. -/
theorem Gauge.formMajorant_sq_le (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {σ V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (h_deep : σ < 1 → F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  rcases lt_or_ge σ 1 with hσ | hσ
  · exact Γ.formMajorant_sq_le_of_hasDeepVector hk hj hp hx h_vol hV (h_deep hσ)
  · grw [Γ.formMajorant_sq_le_of_floorMassLe hk hj hp hx h_vol, ← hσ, one_pow, one_mul]

/-- With no head, both pivots give the same integral: the majorant of floor `0` for the heads `1`,
`1` is the square of the integral `F.pivotL1Norm` over the pivot of the kernel ⟨W y, W y'⟩ at
the points `1`, `x`. -/
lemma PlaceData.formMajorant_zero_eq :
    F.formMajorant 0 1 1 W x = F.pivotL1Norm 0 (frameCorrelation W 1) 1 x ^ 2 := by
  simp [formMajorant, descConv, weylRatio, sq]

/-- One position, no head. Let `W` be a cut Bessel function and `x` a position, and take both
sequences p, q equal to the constant `1`. Suppose every active point g has a floor a with
`σ⁻¹ ≤ F.depth a g x`; at floor `0`, g is active when ⟨W g, W (g x)⟩ ≠ 0. Then
`F.formMajorant 0 1 1 W x ^ 2` is at most `(σ ^ F.volumeExponent) ^ 2` times
`Γ.weightedSquareProduct 0 1 1 W x`, the product of the second moments with its constants. -/
theorem Gauge.formMajorant_zero_sq_le_of_hasDeepVector (hk : F.IsCut W) (hx : x ∈ F.positions)
    {σ : ℝ≥0∞} (h_deep : F.HasDeepVector 0 1 1 W x σ⁻¹) :
    F.formMajorant 0 1 1 W x ^ 2 ≤ (σ ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 W
      x := by
  let k : T.G → T.G → ℂ := frameCorrelation W 1
  -- At floor `0` every point is near, as soon as the box is not empty. So a point is active if
  -- its correlation is not zero.
  have h_near {z : T.G} (y : T.G) (hy : W y ≠ 0) : F.IsNear 0 z := by
    obtain ⟨u, -, hu_box⟩ : ∃ u ∈ T.besselU, u * y ∈ F.boxSet := hk.exists_mul_mem_box hy
    exact ⟨u * y * z⁻¹, by simp, by simpa using hu_box⟩
  have h_deep_orbit (y : T.G) (_ : y ∈ floorGroup 0) (hy : k (y * 1) (y * (1 * x)) ≠ 0) :
      ∃ a : Fin 𝔰.ϱ, 0 ≤ a.val ∧ σ⁻¹ ≤ F.depth a (y * 1) x := by
    have h_pair : ⟪W y, W (y * x)⟫_ℂ ≠ 0 := by simpa [k] using hy
    have h_ne : W y ≠ 0 := fun h ↦ h_pair (by simp [h])
    simpa using h_deep y ⟨h_pair, h_near y h_ne, h_near y h_ne⟩
  -- The gain for one pivot; the weight of length `0` is `1`.
  have h_pivot_le : F.pivotL1Norm 0 k 1 x ^ 2 ≤
      σ ^ F.volumeExponent * Γ.floorsConst * F.weightedSquareSum k x 0 1 := by
    have ker : F.IsPairingKernel 0 k 1 := Γ.isPairingKernel_frameCorrelation_one hk 0
    simpa [depthWeight] using Γ.pivotL1Norm_sq_le_of_deep (l := 0) (g := 1) ker hx h_deep_orbit
  have h_norm : Γ.weightedSquareProduct 0 1 1 W x =
      Γ.floorsConst ^ 3 * F.weightedSquareSum k x 0 1 ^ 2 := by
    simp [k, descConv, weylRatio, Gauge.weightedSquareProduct, PlaceData.weightedSquareIntegral,
      mul_assoc, sq]
  have h_const : Γ.floorsConst ^ 2 ≤ Γ.floorsConst ^ 3 :=
    pow_le_pow_right₀ (one_le_pow₀ Γ.one_le_loss) (by norm_num)
  calc F.formMajorant 0 1 1 W x ^ 2
      = (F.pivotL1Norm 0 k 1 x ^ 2) ^ 2 := by rw [formMajorant_zero_eq]
    _ ≤ (σ ^ F.volumeExponent * Γ.floorsConst * F.weightedSquareSum k x 0 1) ^ 2 := by
        grw [h_pivot_le]
    _ = (σ ^ F.volumeExponent) ^ 2 *
          (Γ.floorsConst ^ 2 * F.weightedSquareSum k x 0 1 ^ 2) := by ring
    _ ≤ _ := by grw [h_norm, h_const]

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` a second sequence of units,
`x` a position and `F.groupMeasure` a Haar measure. Let ψ be the additive character of the place,
and let ψ(ηz) = ψ(ξz) for the unit ξ and all numbers z of size 200 n² (n = `𝔰.n`) in the gauge
(`Γ.ofSize`). Weight the form by ψ(η Z_jj), where Z_jj is the diagonal entry j of the frame Gram
matrix `T.frameGram`. Then the square of its modulus `F.formIntegrandL1Norm j p q W x` is at most
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `Γ.weightedSquareProduct`, the product of
the second moments of the two correlations with its constants. -/
theorem Gauge.formIntegrandL1Norm_sq_le_of_char (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {η : A}
    (hφ : ∀ z ∈ Γ.ofSize (200 * 𝔰.n ^ 2), ψ (η * z) = ψ (ξ * z)) :
    F.formIntegrandL1Norm j p q W x
        (fun y : T.G ↦ ψ (η * (T.frameGram y).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.weightedSquareProduct j p q W x := by
  -- On the supports the weight is the character of frequency `ξ`, so the inner integral is `f σ`
  -- times the conjugate of a Fourier transform `G` of `f'`. Cauchy–Schwarz in `σ` and the
  -- Plancherel bound of `Gauge.correlation_plancherel` conclude.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun g h_ne ↦ ?_
  lift j to Fin 𝔰.n using (by lia)
  grw [← lintegral_partialCorrelation_sq_le hj, ← lintegral_partialCorrelation_sq_le hj]
  have ker₁ : F.IsPairingKernel j (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  let f (σ : T.G) : ℂ := F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * g) (σ * (g * x))
  let f' (τ : T.G) : ℂ := F.partialCorrelation (j + 1) (frameCorrelation W (weylRatio j p q))
    (τ * ((weylElem j p)⁻¹ * g)) (τ * ((weylElem j p)⁻¹ * (g * x)))
  have h_form : F.formIntegrand j p q W x
      (fun y : T.G ↦ ψ (η * (T.frameGram y).diag ⟨j, Nat.lt_succ_of_le hj⟩)) g =
        ∫ σ, ∫ τ, ψ (η * star (orbitPoint j σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint j τ) *
          (f σ * conj (f' τ)) ∂F.floorMeasure j ∂F.floorMeasure j := by
    -- The Gram entry is rewritten before `simp` distributes the coercion over `σ * τ⁻¹`.
    simp [Matrix.diag, ↓frameGram_eq_form_orbitPoint, formIntegrand, partialCorrelationProduct,
      mul_assoc,
      f, f']
  rw [h_form] at h_ne ⊢
  -- The double integral is not zero, so `g` and `(weylElem j p)⁻¹ * g` are near at `j`, and one
  -- `t` moves both to a bounded size.
  obtain ⟨σ, hσ, τ, hτ, hfσ, hfτ⟩ : ∃ σ ∈ floorGroup j, ∃ τ ∈ floorGroup j, f σ ≠ 0 ∧ f' τ ≠ 0 := by
    by_contra! h_zero
    refine enorm_ne_zero.1 h_ne (integral_eq_zero_of_ae (ae_floorMeasure_mem.mono fun σ hσ ↦
      integral_eq_zero_of_ae (ae_floorMeasure_mem.mono fun τ hτ ↦ ?_)))
    exact mul_eq_zero_of_right _ (by simpa [or_iff_not_imp_left] using h_zero σ hσ τ hτ)
  obtain ⟨t, ht, h_size, h_size'⟩ : ∃ t ∈ floorGroup j,
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (t * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t * ((weylElem j p)⁻¹ * g)).val.val :=
    exists_hasMatrixSize_of_isNear hj hp
      ((ker₁.isNear_of_partialCorrelation_ne_zero hfσ).of_floorGroup_mul hσ)
      ((ker₂.isNear_of_partialCorrelation_ne_zero hfτ).of_floorGroup_mul hτ)
  let S : Set T.G := {σ | t.val.val *ᵥ orbitPoint j σ ∈ Γ.vecsOfSize (60 * 𝔰.n ^ 2 + 6)}
  let S' : Set T.G := {τ | t.val.val *ᵥ orbitPoint j τ ∈ Γ.vecsOfSize (99 * 𝔰.n ^ 2 + 6)}
  have h_supp : ∀ᵐ σ ∂F.floorMeasure j, f σ ≠ 0 → σ ∈ S :=
    Γ.correlation_support ht h_size ker₁ (g * x)
  have h_supp' : ∀ᵐ τ ∂F.floorMeasure j, f' τ ≠ 0 → τ ∈ S' :=
    Γ.correlation_support ht h_size' ker₂ ((weylElem j p)⁻¹ * (g * x))
  -- On the supports the Gram entry has size `200 * 𝔰.n ^ 2`, where `hφ` applies.
  have h_char {σ τ : T.G} (hσ : σ ∈ S) (hτ : τ ∈ S') :
      ψ (η * star (orbitPoint j σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint j τ) =
        ψ (ξ * star (t.val.val *ᵥ orbitPoint j σ) ⬝ᵥ
          T.splitGram *ᵥ t.val.val *ᵥ orbitPoint j τ) := by
    rw [← U.form_mulVec_mulVec t]
    exact hφ _ (Γ.mem_ofSize_mono (Γ.dotProduct_mem_ofSize
      (fun a _ ↦ Γ.neg_mem_iff_and_star_mem_iff.2.2 (hσ a))
      (Size.HasMatrixSize.mulVec Γ.splitGram_and_inv_mem.1 hτ)))
  let G (v : 𝔰.BesselIndex → A) : ℂ :=
    ∫ τ, ψ ((-ξ).val * star (v + 0) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint j τ) * f' τ
      ∂F.floorMeasure j
  have hG : Measurable G := by
    unfold G f'
    fun_prop
  have h_inner : ∀ᵐ σ ∂F.floorMeasure j,
      ∫ τ, ψ (η * star (orbitPoint j σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint j τ) *
        (f σ * conj (f' τ)) ∂F.floorMeasure j = f σ * conj (G (t *ᵥ orbitPoint j σ)) := by
    filter_upwards [h_supp] with σ hσ
    rw [← integral_conj, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h_supp'] with τ hτ
    by_cases hfσ : f σ = 0
    · simp [hfσ]
    by_cases hfτ : f' τ = 0
    · simp [hfτ]
    rw [h_char (hσ hfσ) (hτ hfτ)]
    simp [P.ψ.map_neg_eq_inv, inv_eq_conj, mul_left_comm _ (ψ _)]
  have h_const : Γ.loss ^ (99 * 𝔰.n * (60 * 𝔰.n ^ 2 + 6 + 6)) *
      Γ.loss ^ (99 * 𝔰.n * (99 * 𝔰.n ^ 2 + 12)) ≤ Γ.floorsConst := by
    have h_cube : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow three_ne_zero _
    rw [← pow_add]
    exact pow_le_pow_right₀ Γ.one_le_loss (by linarith)
  have h_bound : ∫⁻ σ in S, ‖G (t *ᵥ orbitPoint j σ)‖ₑ ^ 2 ∂F.floorMeasure j ≤
      Γ.floorsConst * (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex *
        ∫⁻ τ, ‖f' τ‖ₑ ^ 2 ∂F.floorMeasure j := by
    calc ∫⁻ σ in S, ‖G (t *ᵥ orbitPoint j σ)‖ₑ ^ 2 ∂F.floorMeasure j
        = ∫⁻ v in Γ.vecsOfSize (60 * 𝔰.n ^ 2 + 6), ‖G v‖ₑ ^ 2 ∂F.floorQuadricMeasure j :=
          (measurePreserving_mulVec_orbitPoint j ht).setLIntegral_comp_preimage
            (f := fun v ↦ ‖G v‖ₑ ^ 2) measurableSet_vecsOfSize (by fun_prop)
      _ ≤ Γ.loss ^ (99 * 𝔰.n * (60 * 𝔰.n ^ 2 + 6 + 6)) * Γ.loss ^ (99 * 𝔰.n * (99 * 𝔰.n ^ 2 + 12)) *
            (P.kernelBound / P.modulus (-ξ).val) ^ card F.FreeIndex *
            ∫⁻ τ, ‖f' τ‖ₑ ^ 2 ∂F.floorMeasure j :=
          Γ.correlation_plancherel ht h_size' ker₂ ((weylElem j p)⁻¹ * (g * x)) (by simp) (-ξ) 0
            (.inr rfl)
      _ ≤ _ := by
          grw [h_const]
          simp
  have h_off : ∀ᵐ σ ∂F.floorMeasure j, σ ∉ S → f σ * conj (G (t *ᵥ orbitPoint j σ)) = 0 :=
    h_supp.mono fun σ hσ h_out ↦ mul_eq_zero_of_left (of_not_not (mt hσ h_out)) _
  rw [integral_congr_ae h_inner, ← setIntegral_eq_integral_of_ae_compl_eq_zero h_off]
  calc ‖∫ σ in S, f σ * conj (G (t *ᵥ orbitPoint j σ)) ∂F.floorMeasure j‖ₑ ^ 2
      ≤ (∫⁻ σ in S, ‖f σ * conj (G (t *ᵥ orbitPoint j σ))‖ₑ ∂F.floorMeasure j) ^ 2 := by
        grw [enorm_integral_le_lintegral_enorm]
    _ ≤ (∫⁻ σ in S, ‖f σ‖ₑ ^ 2 ∂F.floorMeasure j) *
          ∫⁻ σ in S, ‖G (t *ᵥ orbitPoint j σ)‖ₑ ^ 2 ∂F.floorMeasure j :=
        sq_lintegral_le (by fun_prop) (by fun_prop) (by simp [mul_pow])
    _ ≤ (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.floorsConst *
          (∫⁻ σ, ‖f σ‖ₑ ^ 2 ∂F.floorMeasure j) * ∫⁻ τ, ‖f' τ‖ₑ ^ 2 ∂F.floorMeasure j := by
        grw [h_bound, setLIntegral_le_lintegral]
        exact le_of_eq (by ring)
    _ = _ := by simp only [f, f', mul_assoc]

/-- Let `t₀`, `t` lie in `floorGroup (a + 1)`, and let the matrices `t₀ n₀ g` and `t n g` have size
`s` in the gauge (all their entries lie in `Γ.ofSize s`). Then the column of `t₀ n₀ (t₀ n)⁻¹ - 1` at
the basis vector `eStar a` has size `2 s + 6`. -/
lemma Gauge.sub_one_mulVec_eStar_mem_vecsOfSize {a : Fin 𝔰.ϱ} {s : ℕ} {t₀ t n₀ n g : T.G}
    (ht₀ : t₀ ∈ floorGroup (a + 1)) (ht : t ∈ floorGroup (a + 1))
    (h_size₀ : Γ.HasMatrixSize s (t₀ * n₀ * g).val.val)
      (h_size : Γ.HasMatrixSize s (t * n * g).val.val) :
    ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1 ∈
      Γ.vecsOfSize (2 * s + 6) := by
  -- The inverses of `t₀` and `t` fix `eStar a`, so the column can be read off
  -- `(t₀ n₀ g) (t n g)⁻¹ - 1`.
  have h_fix (r : T.G) (hr : r ∈ floorGroup (a + 1)) (b : 𝔰.BesselIndex) :
      r.val.val⁻¹ b (eStar a) = if b = eStar a then 1 else 0 := by
    simpa [Matrix.one_apply] using mem_floorGroup.1 (inv_mem hr) b (eStar a) (by simp)
  have h_prod : Γ.HasMatrixSize (s + (s + 4) + 1 + 1)
      ((t₀ * n₀ * g).val.val * (t * n * g)⁻¹.val.val - 1) := (h_size₀.mul h_size.inv).sub .one
  intro c
  have h_col : ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) c (eStar a) ∈
      Γ.ofSize (s + (s + 4) + 1 + 1) := by
    simpa [Matrix.mul_apply, Matrix.one_apply, h_fix t ht, h_fix t₀ ht₀, mul_assoc] using
      h_prod c (eStar a)
  exact Γ.mem_ofSize_mono (by simpa using h_col)

/-- Parseval's inequality along the last vector of two heads. Let `W` be a cut Bessel function, `p`
a head of length i + 1 ≤ ϱ, `q` a second sequence of units, and
`ξ = (1 / p_i - 1 / q_i) / F.levelUnit` a unit. On the Heisenberg group of floor `i` the characters
of the two points differ by the frequency `-ξ p_i`. Write the correlation for
`frameCorrelation W (weylRatio (i + 1) p q)`. For `n` in this group let `Φ n` vanish unless
`w_p n g` is near at `i + 1`, and be at most `C` times the squared correlation from floor `i + 1` on
at `(n g, n y)`. Then the integral of `Φ` is at most `C` times
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex`, `F.floorModulus i (p i)⁻¹`, `Γ.floorsConst` and
the squared L² norm of the correlation on the next floor. -/
lemma Gauge.lintegral_heisenbergMeasure_le_of_heads (hk : F.IsCut W) {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ)
    (hp : Γ.IsHead (i + 1) p) (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val))
    (g y : T.G) {Φ : T.G → ℝ≥0∞} {C : ℝ≥0∞}
    (hΦ : ∀ n ∈ floorUnipotent i, Φ n ≠ 0 → F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧
      Φ n ≤ C * ‖F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q))
        (n * g) (n * y)‖ₑ ^ 2) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure i ≤
      C * ((P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ *
        Γ.floorsConst *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q))
          (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure (i + 1)) := by
  -- Apply Parseval's inequality `Gauge.parseval_heisenbergMeasure_le`, with frequency `-ξ p_i`
  -- and scale `p_i⁻¹`, to the set `S` of the `n` at which both `w_p n g` and `n g` are near.
  lift i to Fin 𝔰.ϱ using hi
  let d : T.G := weylRatio (i + 1) p q
  let k : T.G → T.G → ℂ := frameCorrelation W d
  have ker₂ : F.IsPairingKernel (i + 1) k d := Γ.isPairingKernel_frameCorrelation hk (i + 1) p q
  let S : Set T.G := {n ∈ floorUnipotent i |
    F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧ F.IsNear (i + 1) (n * g)}
  have h_twist (s : T.G) (hs : s ∈ floorUnipotent i) :
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ 1)) =
        (-ξ * p i).val * simpleRootSum s := by
    rw [simpleRootSum_weylRatio_conj i hs le_rfl, ite_eq_left i.val.lt_succ_self, pow_one]
    simp only [Units.val_mul, Units.val_neg, hξ, div_eq_mul_inv]
    linear_combination (F.levelUnit⁻¹.val * simpleRootSum s) * (p i).inv_mul
  have h_supp (n : T.G) (hn : n ∈ floorUnipotent i) (h_ne : Φ n ≠ 0) :
      n ∈ S ∧ Φ n ≤ C * ‖F.partialCorrelation (i + 1) k (n ^ 1 * g) (n * y)‖ₑ ^ 2 := by
    obtain ⟨h_near, h_le⟩ : F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧
        Φ n ≤ C * ‖F.partialCorrelation (i + 1) k (n * g) (n * y)‖ₑ ^ 2 := hΦ n hn h_ne
    have h_up : F.partialCorrelation (i + 1) k (n * g) (n * y) ≠ 0 :=
      fun h ↦ h_ne (by simpa [h] using h_le)
    exact ⟨⟨hn, h_near, ker₂.isNear_of_partialCorrelation_ne_zero h_up⟩, by rwa [pow_one]⟩
  -- For `n` in `S`, some `t` in `floorGroup (i + 1)` moves `n g` to size `99 n²`, and the entry
  -- `p_i` of the head has size `10 n`.
  have h_move (n : T.G) (hn : n ∈ S) : ∃ t ∈ floorGroup (i + 1),
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t * n * g).val.val := by
    obtain ⟨-, h_weyl, h_near⟩ := hn
    obtain ⟨t, ht, -, h_size⟩ : ∃ t ∈ floorGroup (i + 1),
        Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (t * (weylElem (i + 1) p * (n * g))).val.val ∧
        Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t * (n * g)).val.val := by
      simpa only [inv_mul_cancel_left] using
        Γ.exists_hasMatrixSize_of_isNear i.isLt hp h_weyl (by simpa using h_near)
    exact ⟨t, ht, by rwa [mul_assoc]⟩
  have h_head (n : T.G) (hn : n ∈ S) : (p i).val ∈ Γ.ofSize (10 * 𝔰.n) := by
    obtain ⟨-, ⟨s, h_box⟩, h_near⟩ := hn
    have h_near' :
        F.IsNear (i + 1) ((weylElem (i + 1) p)⁻¹ * (weylElem (i + 1) p * (n * g))) := by
      simpa using h_near
    exact (Size.head_entries_mem_ofSize Γ.hasMatrixSize_boxSet i.isLt h_near' h_box hp .refl).1
  have h_centre (n₀ : T.G) (hn₀ : n₀ ∈ S) : ∃ t₀ ∈ partialUnitriangularGroup (i + 1) ⊓ floorGroup i,
      ∃ u ∈ unipotentBelow (i + 1), Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t₀ * u * g).val.val ∧
        ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
          CongrBelow i (((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar i) 1) v ∧
          (p i)⁻¹⁻¹.val • v ∈ Γ.vecsOfSize (999 * 𝔰.n ^ 2) := by
    obtain ⟨t₀, ht₀, h_size₀⟩ := h_move n₀ hn₀
    obtain ⟨⟨-, hn₀_low⟩, -⟩ := hn₀
    have ht₀_mem : t₀ ∈ partialUnitriangularGroup (i + 1) ⊓ floorGroup i :=
      ⟨mem_partialUnitriangularGroup_of_mem_floorGroup ht₀, floorGroup_anti i.val.le_succ ht₀⟩
    refine ⟨t₀, ht₀_mem, n₀, hn₀_low, h_size₀, fun n hn ↦ ?_⟩
    obtain ⟨t, ht, h_size⟩ := h_move n hn
    -- The column is its own lift; it has size `198 n² + 6`, so `p_i` times it has size `999 n²`.
    let v : 𝔰.BesselIndex → A := ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar i) 1
    have hv : v ∈ Γ.vecsOfSize (2 * (99 * 𝔰.n ^ 2) + 6) :=
      Γ.sub_one_mulVec_eStar_mem_vecsOfSize ht₀ ht h_size₀ h_size
    refine ⟨v, fun _ _ ↦ rfl, fun c ↦ ?_⟩
    rw [inv_inv]
    exact Γ.mem_ofSize_mono (Γ.mul_mem_ofSize (h_head n hn) (hv c))
  have h_modulus : P.modulus (↑(-ξ * p i) * ↑(p i)⁻¹) = P.modulus ξ := by simp
  have h_exp : 100 * 𝔰.n * (99 * 𝔰.n ^ 2 + 999 * 𝔰.n ^ 2 + 31) ≤ 10 ^ 6 * 𝔰.n ^ 3 := by
    have h_cube : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow three_ne_zero _
    linarith
  grw [Γ.parseval_heisenbergMeasure_le i (-ξ * p i) (p i)⁻¹ 1 C ker₂ g y h_twist h_supp
    h_centre, h_modulus, pow_le_pow_right₀ Γ.one_le_loss h_exp]

/-- At a point `g` near at `i + 1`, `F.invDepthWeight i x (weylElem i p * ((weylElem (i + 1) p)⁻¹ *
g))` equals `(F.depthWeight i g x)⁻¹`: the inverse weight of length `i` does not see the last factor
of the Weyl element of length `i + 1`. -/
lemma PlaceData.invDepthWeight_weylElem_of_isNear_succ {i : ℕ} {g : T.G}
    (h_near : F.IsNear (i + 1) g) :
    F.invDepthWeight i x (weylElem i p * ((weylElem (i + 1) p)⁻¹ * g)) =
      (F.depthWeight i g x)⁻¹ := by
  have h_mem : (floorWeyl i (p i).val : T.G)⁻¹ ∈ partialUnitriangularGroup i :=
    inv_mem (mem_partialUnitriangularGroup_of_mem_floorGroup floorWeyl_mem_floorGroup)
  rw [weylElem_succ, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left,
    invDepthWeight_mul_left h_mem,
    invDepthWeight, Set.indicator_of_mem (s := {z | F.IsNear i z}) (h_near.anti i.le_succ)]

/-- Let `p` be a head of length i + 1 ≤ ϱ with Weyl element w_p = `weylElem (i + 1) p`, let `x` be a
position, `F.groupMeasure` a Haar measure and `wgt_l = F.depthWeight l · x`. Let `φ` be left
invariant under `floorGroup (i + 1)`, and let `B` be left invariant under
`partialUnitriangularGroup (i + 1)` and zero off the points near at `i + 1`. Suppose that the
integral of `φ (n g)²` over the `n` in the Heisenberg group of floor `i` with `w_p n g` near at
`i + 1` is at most `C · B(g) / wgt_(i+1)(g)`. Let `u(g)` be `wgt_(i+1)(g) φ(g)²` times the inverse
depth weight of length `i` at `weylElem i p * g`, cut to the `g` with `w_p g` near. Then the
integral of `u(w_p⁻¹ g)` against `F.partialGroupMeasure 0 (i + 1)` is at most `C · ∫ B` times
`Γ.floorsConst` and the product of the `F.floorModulus a (p a)⁻¹` over a < i, with `B` integrated
against the convolution of the measures of the floors up to `i`. -/
lemma Gauge.lintegral_indicator_le_of_section (hx : x ∈ F.positions)
    [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ) (hp : Γ.IsHead (i + 1) p)
    {φ B u : T.G → ℝ≥0∞} {C : ℝ≥0∞} (hφ_meas : Measurable φ) (hB_meas : Measurable B)
    (hφ : (floorGroup (i + 1)).FixesLeft φ)
    (hB : (partialUnitriangularGroup (i + 1)).FixesLeft B ∧ ∀ g : T.G,
      ¬F.IsNear (i + 1) g → B g = 0)
    (h_section : ∀ g : T.G,
      ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        C * (B g / F.depthWeight (i + 1) g x))
    (hu : u = {g : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * g)}.indicator fun g : T.G ↦
      F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g) * φ g ^ 2) :
    ∫⁻ g : T.G, u ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) ≤
      C * ((∏ a ∈ range i, F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
        ∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 (i + 1)) := by
  let w : T.G := weylElem (i + 1) p
  let r (g : T.G) : ℝ≥0∞ := F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g)
  have hu_meas : Measurable u := by
    rw [hu]
    exact .indicator (by fun_prop) (measurable_const_mul w measurableSet_isNear)
  -- Integrate first over the Heisenberg group of floor `i`, which fixes `r`.
  have h_heisenberg (g : T.G) : ∫⁻ n, u (n * g) ∂heisenbergMeasure i ≤
      C * (B g * F.invDepthWeight i x (weylElem i p * g)) := by
    have h_set : MeasurableSet {n : T.G | F.IsNear (i + 1) (w * (n * g))} :=
      (measurable_mul_const g).const_mul w measurableSet_isNear
    have h_cancel : F.depthWeight (i + 1) g x * (B g / F.depthWeight (i + 1) g x) = B g :=
      ENNReal.mul_div_cancel (by simp) (by simp)
    calc ∫⁻ n, u (n * g) ∂heisenbergMeasure i
        = r g * ∫⁻ n in {n | F.IsNear (i + 1) (w * (n * g))}, φ (n * g) ^ 2
            ∂heisenbergMeasure i := by
          rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator h_set]
          refine lintegral_congr_ae (ae_mem_floorUnipotent.mono fun n ⟨hn_floor, hn_low⟩ ↦ ?_)
          simp [hu, w, r, Set.indicator, weylElem_mul_left_comm hn_floor, invDepthWeight_mul_left,
            unipotentBelow_le_partialUnitriangularGroup hn_low]
      _ ≤ r g * (C * (B g / F.depthWeight (i + 1) g x)) := by grw [h_section g]
      _ = C * (F.depthWeight (i + 1) g x * (B g / F.depthWeight (i + 1) g x) *
            F.invDepthWeight i x (weylElem i p * g)) := by
          simp only [r]
          ring
      _ = _ := by rw [h_cancel]
  have h_inv : (floorGroup (i + 1)).FixesLeft u := by
    intro σ hσ g
    have h_near : F.IsNear (i + 1) (w * (σ * g)) ↔ F.IsNear (i + 1) (w * g) := by
      rw [(weylElem_mul_left_comm hσ).1,
        isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hσ)]
    have h_value : r (σ * g) * φ (σ * g) ^ 2 = r g * φ g ^ 2 := by
      simp [r, weylElem_mul_left_comm, hφ σ hσ, hσ, invDepthWeight_mul_left,
        floorGroup_anti i.le_succ hσ, mem_partialUnitriangularGroup_of_mem_floorGroup]
    by_cases h : F.IsNear (i + 1) (w * g)
    · simp [hu, w, r, h, h_near.2 h, h_value]
    · simp [hu, w, h, mt h_near.1 h]
  have hp_short : Γ.IsHead i p := fun l hl ↦ hp l hl.step
  -- Shift by `w`, integrate over floor `i`, then over the unipotent group of the floors below.
  let ν : Measure T.G := ascConv heisenbergMeasure i ∗ₘ descConv F.floorMeasure 0 (i + 1)
  calc ∫⁻ g, u (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)
      = ∫⁻ g, ∫⁻ n, u (n * g) ∂heisenbergMeasure i ∂ν := by
        rw [lintegral_partialGroupMeasure_weylElem_inv_mul p hu_meas h_inv,
          partialGroupMeasure_zero_eq,
          ascConv_heisenbergMeasure_succ, mconv_assoc, lintegral_mconv_symm hu_meas]
    _ ≤ C * ∫⁻ g, B g * F.invDepthWeight i x (weylElem i p * g) ∂ν := by
        grw [lintegral_mono h_heisenberg, lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := by grw [Γ.lintegral_mul_invDepthWeight_le (by lia) hp_short hx i.le_succ hB hB_meas]

/-- **Separating the frames when one pivot runs over a section.** Let `p` be a head of length
i + 1 ≤ ϱ with Weyl element w_p = `weylElem (i + 1) p`, let `x` be a position and `F.groupMeasure`
a Haar measure. Let `wgt_i φ₁²` and `B` be left invariant under `partialUnitriangularGroup (i + 1)`
and `φ₂` under `floorGroup (i + 1)`, and let all three vanish off the points near at `i + 1`; here
`wgt_l = F.depthWeight l · x`. Suppose that the integral of `φ₂ (n g)²` over the `n` in the
Heisenberg group of floor `i` with `w_p n g` near at `i + 1` is at most `K` times
`F.floorModulus i (p i)⁻¹ * Γ.floorsConst` times `B(g) / wgt_(i+1)(g)`. Then the square of the
integral of `φ₁(g) φ₂(w_p⁻¹ g)` against `F.partialGroupMeasure 0 (i + 1)` is at most
`K · ∫ wgt_i φ₁² · ∫ B` times `Γ.floorsConst ^ 3` and the square of the product of the
`F.floorModulus a (p a)⁻¹` over a ≤ i. The last two integrals are against the convolution of the
measures of the floors up to `i`. -/
theorem Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section (hx : x ∈ F.positions)
    [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ) (hp : Γ.IsHead (i + 1) p)
    {φ₁ φ₂ B : T.G → ℝ≥0∞} {K : ℝ≥0∞} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hB_meas : Measurable B)
    (hφ₁ : ((partialUnitriangularGroup (i + 1)).FixesLeft
        fun g : T.G ↦ F.depthWeight i g x * φ₁ g ^ 2) ∧
      ∀ g : T.G, ¬F.IsNear (i + 1) g → F.depthWeight i g x * φ₁ g ^ 2 = 0)
    (hφ₂ : (floorGroup (i + 1)).FixesLeft φ₂ ∧ ∀ g : T.G, ¬F.IsNear (i + 1) g → φ₂ g = 0)
    (hB : (partialUnitriangularGroup (i + 1)).FixesLeft B ∧ ∀ g : T.G,
      ¬F.IsNear (i + 1) g → B g = 0)
    (h_section : ∀ g : T.G,
      ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ₂ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        K * F.floorModulus i (p i)⁻¹ * Γ.floorsConst * (B g / F.depthWeight (i + 1) g x)) :
    (∫⁻ g : T.G, φ₁ g * φ₂ ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)) ^ 2 ≤
      K * (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
        (∫⁻ g : T.G, F.depthWeight i g x * φ₁ g ^ 2 ∂descConv F.floorMeasure 0 (i + 1)) *
        ∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 (i + 1) := by
  -- Cauchy–Schwarz with the weights crossed: `wgt_i φ₁²` at `g` is paired with the inverse weight
  -- of length `i + 1` at `w⁻¹ g`, and `wgt_(i+1) φ₂²` at `w⁻¹ g` with that of length `i` at `g`.
  obtain ⟨hφ₂_inv, hφ₂_zero⟩ := hφ₂
  let w : T.G := weylElem (i + 1) p
  let r (g : T.G) : ℝ≥0∞ := F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g)
  let u : T.G → ℝ≥0∞ := {g | F.IsNear (i + 1) (w * g)}.indicator fun g ↦ r g * φ₂ g ^ 2
  have hu_meas : Measurable u :=
    .indicator (by fun_prop) (measurable_const_mul w measurableSet_isNear)
  have h_cross (g : T.G) : (φ₁ g * φ₂ (w⁻¹ * g)) ^ 2 ≤
      F.depthWeight i g x * φ₁ g ^ 2 * F.invDepthWeight (i + 1) x (w⁻¹ * g) * u (w⁻¹ * g) := by
    -- Where the left side is not zero, both points are near and the weights cancel.
    rcases em' (F.IsNear (i + 1) g) with h_far | h_near
    · have h_zero : φ₁ g = 0 := by simpa using hφ₁.2 g h_far
      simp [h_zero]
    rcases em' (F.IsNear (i + 1) (w⁻¹ * g)) with h_far' | h_near'
    · simp [hφ₂_zero _ h_far']
    have h_short : F.invDepthWeight i x (weylElem i p * (w⁻¹ * g)) = (F.depthWeight i g x)⁻¹ :=
      invDepthWeight_weylElem_of_isNear_succ h_near
    have h_long : F.invDepthWeight (i + 1) x (w⁻¹ * g) = (F.depthWeight (i + 1) (w⁻¹ * g) x)⁻¹ := by
      simp [invDepthWeight, h_near']
    have h_u : u (w⁻¹ * g) = r (w⁻¹ * g) * φ₂ (w⁻¹ * g) ^ 2 :=
      Set.indicator_of_mem (by simpa using h_near) _
    calc (φ₁ g * φ₂ (w⁻¹ * g)) ^ 2
        = F.depthWeight i g x * (F.depthWeight i g x)⁻¹ *
            (F.depthWeight (i + 1) (w⁻¹ * g) x * (F.depthWeight (i + 1) (w⁻¹ * g) x)⁻¹) *
            (φ₁ g * φ₂ (w⁻¹ * g)) ^ 2 := by simp [ENNReal.mul_inv_cancel]
      _ ≤ _ := by
          simp only [h_long, h_u, r, h_short]
          exact le_of_eq (by ring)
  -- In the first integral, `w⁻¹` is the Weyl element of the head `star p`.
  have h_first : ∫⁻ g, F.depthWeight i g x * φ₁ g ^ 2 * F.invDepthWeight (i + 1) x (w⁻¹ * g)
        ∂F.partialGroupMeasure 0 (i + 1) ≤
      (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
        ∫⁻ g, F.depthWeight i g x * φ₁ g ^ 2 ∂descConv F.floorMeasure 0 (i + 1) := by
    grw [← weylElem_star, partialGroupMeasure_zero_eq,
      Γ.lintegral_mul_invDepthWeight_le hi hp.star_head hx .refl hφ₁ (by fun_prop)]
    simp [floorModulus]
  have h_second : ∫⁻ g, u (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) ≤
      K * F.floorModulus i (p i)⁻¹ * Γ.floorsConst *
        ((∏ a ∈ range i, F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
          ∫⁻ g, B g ∂descConv F.floorMeasure 0 (i + 1)) :=
    Γ.lintegral_indicator_le_of_section hx hi hp hφ₂_meas hB_meas hφ₂_inv hB h_section rfl
  calc (∫⁻ g, φ₁ g * φ₂ (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)) ^ 2
      ≤ (∫⁻ g, F.depthWeight i g x * φ₁ g ^ 2 * F.invDepthWeight (i + 1) x (w⁻¹ * g)
          ∂F.partialGroupMeasure 0 (i + 1)) * ∫⁻ g, u (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) :=
        sq_lintegral_le (by fun_prop) (by fun_prop) h_cross
    _ ≤ _ := by
        grw [h_first, h_second, prod_range_succ]
        exact le_of_eq (by ring)

/-- The phase of the lifts. Let the place datum `F` have a gauge, let `W` be a cut Bessel function,
`ξ = (1 / p_i - 1 / q_i) / F.levelUnit`, and let `n` lie in the Heisenberg group of floor `i`. Let
`y'` be the point over `n` of the section `⟨e_i, y'⟩ = star p_i`. The correlation from floor `i + 1`
on at `(n g, n g')` is the integral, over the next vector `y = σ⁻¹ e_(i+1)`, of `ψ(-ξ ⟨y', y⟩)`
times the correlation from floor `i + 2` on at `(σ g, σ g')`, which does not depend on `y'`. -/
lemma Gauge.partialCorrelation_mul_eq_integral_sectionPoint (Γ : Gauge F) (hk : F.IsCut W)
    {i : Fin 𝔰.ϱ} (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) {n : T.G}
    (hn : n ∈ floorUnipotent i) (g g' : T.G) :
    F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (n * g) (n * g') =
      ∫ σ : T.G, ψ (-ξ.val * star (sectionPoint i (star (p i).val) n) ⬝ᵥ
          T.splitGram *ᵥ orbitPoint i.succ σ) *
        F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
          (σ * g')
          ∂F.floorMeasure (i + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t : ({k : 𝔰.BesselIndex // i + 1 ≤ floorOf k} → A) × skewAdjoint A,
      n = P.heisenbergElem (T := T) i t := exists_eq_heisenbergElem_of_mem hn
  let ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1
  obtain ⟨μ, hμ⟩ : ∃ μ : A, sectionPoint i (star (p i).val) (P.heisenbergElem (T := T) i t) =
      star (p i).val • (Pi.single (eStar i) 1 - ω + μ • Pi.single (Sum.inl i) 1) :=
    exists_sectionPoint_heisenbergElem_eq (star (p i).val) t
  have h_phase : F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q))
      (P.heisenbergElem (T := T) i t * g) (P.heisenbergElem (T := T) i t * g') =
        ∫ σ : T.G, ψ (-(F.levelUnit⁻¹.val * ((p i / q i).val - 1)) *
            star ω ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ) *
          F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
            (σ * g')
            ∂F.floorMeasure (i + 1) := by
    simpa [ω] using partialCorrelation_weylRatio_heisenbergElem i (ε := 1) le_rfl le_rfl
      (Γ.isPairingKernel_frameCorrelation hk (i + 1) p q) t g g'
  rw [h_phase]
  refine integral_congr_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
  -- The next vector `y` is orthogonal to `e_i` and `e*_i`, so `⟨y', y⟩ = -p_i ⟨ω, y⟩`.
  have h_orth (k : 𝔰.BesselIndex) (h_lt : floorOf k < i + 1) :
      star (Pi.single k (1 : A)) ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ =
        star (Pi.single k (1 : A)) ⬝ᵥ T.splitGram *ᵥ Pi.single (𝔰.besselFrame i.succ) 1 := by
    have h_fix : (σ.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single k 1 =
        Pi.single k 1 := by
      ext l
      simpa [Pi.single_apply, Matrix.one_apply] using mem_floorGroup.1 hσ l k h_lt
    rw [← U.form_mulVec_mulVec σ, h_fix, orbitPoint_eq_iff.1 rfl]
  have h_floor : floorOf (𝔰.besselFrame i.succ) = i + 1 := floorOf_besselFrame
  have h_e : star (Pi.single (Sum.inl i) (1 : A)) ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ = 0 := by
    have h_ne : eStar i ≠ 𝔰.besselFrame i.succ := fun h ↦ by
      rw [← h] at h_floor
      exact i.val.succ_ne_self h_floor.symm
    rw [h_orth _ (by simp)]
    simp [h_ne]
  have h_dual : star (Pi.single (eStar i) (1 : A)) ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ = 0 := by
    have h_ne : Sum.inl i ≠ 𝔰.besselFrame i.succ := fun h ↦ by simp [← h] at h_floor
    rw [h_orth _ (by simp)]
    simp [h_ne]
  have h_form : star (sectionPoint i (star (p i).val) (P.heisenbergElem (T := T) i t)) ⬝ᵥ
        T.splitGram *ᵥ orbitPoint i.succ σ =
      -(p i).val * star ω ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ := by
    simp only [hμ, star_smul, star_add, star_sub, star_star, smul_dotProduct, add_dotProduct,
      sub_dotProduct, h_e, h_dual, smul_eq_mul]
    ring
  have h_freq : -(F.levelUnit⁻¹.val * ((p i / q i).val - 1)) = -ξ.val * -(p i).val := by
    rw [hξ, div_eq_mul_inv, Units.val_mul]
    linear_combination -F.levelUnit⁻¹.val * (p i).inv_mul
  simp only [h_form, h_freq, mul_assoc]

/-- Plancherel's bound for a pivot on a section. Let `W` be a cut Bessel function, `p` a head of
length `i + 1` and `ξ = (1 / p_i - 1 / q_i) / F.levelUnit`. Let `φ(σ)` be the correlation from floor
`i + 2` on at `(σ g, σ g')`, let `y = orbitPoint i.succ σ`, and let `y'` be the point over `n` of
the section `⟨e_i, y'⟩ = star p_i`. Over the `n` with `w_p n g` near at `i + 1`, the squared L² norm
of `n ↦ ∫ ψ(-ξ ⟨y', y⟩) φ(σ) dθ_(i+1)(σ)` is at most
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `F.floorModulus i (p i)⁻¹ * Γ.floorsConst`
times that of `φ`. -/
lemma Gauge.lintegral_section_le (hk : F.IsCut W) {i : Fin 𝔰.ϱ} (hp : Γ.IsHead (i + 1) p)
    (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) (g g' : T.G) :
    ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))},
        ‖∫ σ : T.G, ψ (-ξ.val * star (sectionPoint i (star (p i).val) n) ⬝ᵥ
            T.splitGram *ᵥ orbitPoint i.succ σ) *
          F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
            (σ * g')
            ∂F.floorMeasure (i + 1)‖ₑ ^ 2 ∂heisenbergMeasure i ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ * Γ.floorsConst *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q))
          (σ * g) (σ * g')‖ₑ ^ 2 ∂F.floorMeasure (i + 1) := by
  have h_meas : MeasurableSet {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))} :=
    ((measurable_mul_const g).const_mul _) measurableSet_isNear
  rw [← lintegral_indicator h_meas]
  refine (Γ.lintegral_heisenbergMeasure_le_of_heads hk i.isLt hp hξ g g' (C := 1)
    fun n hn h_ne ↦ ?_).trans_eq (one_mul _)
  have h_near : n ∈ {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))} :=
    Set.mem_of_indicator_ne_zero h_ne
  rw [Set.indicator_of_mem h_near, ← Γ.partialCorrelation_mul_eq_integral_sectionPoint hk hξ hn,
    one_mul]
  exact ⟨h_near, le_rfl⟩

/-- Let `W` be a cut Bessel function, `p` a head of length j = i + 1 ≤ ϱ, `q` a second sequence of
units, `x` a position and `F.groupMeasure` a Haar measure, and let
`ξ = (1 / p_i - 1 / q_i) / F.levelUnit` be a unit. Then the square of the L¹ norm
`F.formIntegrandL1Norm j p q W x 1` of the form integrand with weight `1` at `x` is at most
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `Γ.weightedSquareProduct j p q W x`, the
product of the second moments of the two correlations with `Γ.floorsConst ^ 3` and the squares of
the `F.floorModulus a (p a)⁻¹` over a < j. -/
theorem Gauge.formIntegrandL1Norm_sq_le_of_heads (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : j = i + 1)
    (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    F.formIntegrandL1Norm j p q W x 1 ^ 2 ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.weightedSquareProduct j p q W x := by
  -- Separate the frames, with the first pivot `y'` on a section. The second correlation carries
  -- the phase `ψ(-ξ ⟨y', y⟩)`, and Plancherel's formula gives the gain.
  subst hi
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio (i + 1) p q)
  have ker₁ : F.IsPairingKernel i k₁ 1 := Γ.isPairingKernel_frameCorrelation_one hk i
  have ker₂ : F.IsPairingKernel (i + 1) k₂ (weylRatio (i + 1) p q) :=
    Γ.isPairingKernel_frameCorrelation hk (i + 1) p q
  let φ₁ (g : T.G) : ℝ≥0∞ := ‖F.partialCorrelation (i + 1) k₁ g (g * x)‖ₑ
  let φ₂ (g : T.G) : ℝ≥0∞ := ‖F.partialCorrelation (i + 1) k₂ g (g * x)‖ₑ
  have h_form : F.formIntegrandL1Norm (i + 1) p q W x 1 =
      ∫⁻ g, φ₁ g * φ₂ ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) := by
    simp [formIntegrandL1Norm, ← partialCorrelationProduct_eq Γ hk, partialCorrelationProduct, φ₁,
      φ₂, k₁, k₂]
  have hφ₂ : (floorGroup (i + 1)).FixesLeft φ₂ ∧ ∀ g : T.G, ¬F.IsNear (i + 1) g → φ₂ g = 0 :=
    ⟨fun σ hσ g ↦ by simp [φ₂, ker₂.partialCorrelation_mul_left, hσ, mul_assoc],
      fun g hg ↦ enorm_eq_zero.2 (not_imp_comm.1 ker₂.isNear_of_partialCorrelation_ne_zero hg)⟩
  have h_section (g : T.G) :
      ∫⁻ n in {n | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ₂ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ *
          Γ.floorsConst *
          (F.weightedSquareSum k₂ x (i + 1) g / F.depthWeight (i + 1) g x) := by
    grw [← lintegral_partialCorrelation_sq_le hj, ← Γ.lintegral_section_le hk (i := ⟨i, hj⟩) hp hξ]
    refine le_of_eq (lintegral_congr_ae (ae_restrict_of_ae (ae_mem_floorUnipotent.mono ?_)))
    intro n hn
    simp only [φ₂, k₂, mul_assoc n]
    rw [Γ.partialCorrelation_mul_eq_integral_sectionPoint hk (i := ⟨i, hj⟩) hξ hn]
  have h_energy : ∫⁻ g, F.weightedSquare i k₁ x g ∂descConv F.floorMeasure 0 (i + 1) ≤
      F.weightedSquareIntegral 0 k₁ x := by
    grw [← ker₁.weightedSquareIntegral_le_weightedSquareIntegral_zero (by lia : i ≤ 𝔰.n),
      ker₁.weightedSquareIntegral_eq_add_succ (by lia),
      ← le_self_add]
  calc F.formIntegrandL1Norm (i + 1) p q W x 1 ^ 2
      ≤ (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex *
          (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
          (∫⁻ g, F.weightedSquare i k₁ x g ∂descConv F.floorMeasure 0 (i + 1)) *
          ∫⁻ g, F.weightedSquareSum k₂ x (i + 1) g ∂descConv F.floorMeasure 0 (i + 1) := by
        rw [h_form]
        exact Γ.sq_lintegral_mul_comp_weylElem_inv_le_of_section hx hj hp
          (by fun_prop) (by fun_prop) (by fun_prop)
          ker₁.fixesLeft_weightedSquare_and_eq_zero hφ₂
            (ker₂.fixesLeft_weightedSquareSum_and_eq_zero x)
          h_section
    _ ≤ _ := by
        grw [h_energy]
        exact le_of_eq (by simp only [weightedSquareProduct, weightedSquareIntegral, k₁, k₂,
          mul_assoc])

end New.Floors

end

end GrhPort4

-- New.Spanning.Frames.Shells
section GrhPort5

/-!
# The sum over the shells

The positions are cut into shells by their height. On one shell the bound for one frame loses a
power of the height. Below a threshold this loss is affordable. Above it every position has a deep
vector, whose gain pays for the loss. The argument is the same at a real place and at the finite
places; the shells that are summed have the powers of 2 as heights.

Notions from other files:
* A `PlaceData` `F` at the place is its data: a unit `F.levelUnit`, the positions, a compact box and
  measures.
* A gauge `Γ` is a notion of size at the place, with a scale `Γ.loss ≥ 2` that bounds volumes.
* `F.formMajorant` is the integral of the moduli of the two correlations of `W` at a position, and
  `Γ.weightedSquareProduct` is the product of their second moments, with a constant.
* `F.FloorMassLe j V 1` says that the mass of floor `j` near the next floor is at most `V`.

Contents of this file:
* `New.Floors.Gauge.IsShell`: a set of positions with a finite height at least 1. It is covered by
  few position balls (`New.Floors.Gauge.positionsOfSize`, each for its own gauge).
* `New.Floors.Gauge.IsShell.setLIntegral_le`: one shell.
* `New.Floors.Gauge.IsShell.setLIntegral_formMajorant_le`: the gain on a remote shell.
* `New.Floors.Gauge.IsShell.setLIntegral_le_inv_height`: a few factors of the gain pay for the
  growth in the height.
* `New.Floors.Gauge.lintegral_le_of_shells`: the sum over the shells. The integral over a shell is
  at most a common bound times the inverse of the height, and `∑ 2⁻¹ ^ i = 2`.
-/

noncomputable section

namespace New.Floors

open MeasureTheory ENNReal Fintype PlaceData Finset Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {I : Type} [Fintype I]

/-- The unit in which integrals over positions are measured: the product of the moduli
`F.floorModulus l` of the level `F.levelUnit` on the Heisenberg groups (at finite places the volume
of the congruence subgroup of the unipotent group), times a power of the constant `P.kernelBound` of
Plancherel's formula, times the squared `L²` norm `F.pairingNormSq W` of the correlation of `W`. -/
def PlaceData.shellNormalization (F : PlaceData ι T m) (W : T.G → EuclideanSpace ℂ I) : ℝ≥0∞ :=
  (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) * F.pairingNormSq W

/-- For a gauge `Γ`, heads `p`, `q` of length `j` and the function `W`, a set `S` is a shell of the
given finite height at least 1 if it is covered by few position balls, and if a large height forces
a deep vector at each of its points. -/
structure Gauge.IsShell (Γ : Gauge F) (j : ℕ) (p q : ℕ → Aˣ) (W : T.G → EuclideanSpace ℂ I)
    (S : Set T.G) (height : ℝ≥0∞) : Prop where
  /-- The height is at least 1. -/
  one_le_height : 1 ≤ height
  /-- The height is finite. -/
  height_ne_top : height ≠ ∞
  /-- `S` is covered by few position balls: for `x` in `S` the matrix `(x - 1) / F.levelUnit` has
  size 1 in the sense of one of at most `2 height ^ (9 n)` gauges `Γ'`, that is, `x` is in
  `Γ'.positionsOfSize`, and the scales `Γ'.loss` are at most `Γ.loss height²`. -/
  exists_cover : ∃ 𝒢 : Finset (Gauge F), (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧
    S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧ ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2
  /-- Far means deep: if `σ < 1` and `Γ.loss ^ (1200 n²) ≤ σ^(400 n²) height`, every active point
  has a vector of depth at least `σ⁻²` after the head. -/
  hasDeepVector : ∀ x ∈ S, ∀ σ : ℝ≥0∞, σ < 1 → Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤ σ ^ (400 * 𝔰.n ^ 2) *
    height →
    F.HasDeepVector j p q W x (σ ^ 2)⁻¹

/-- A shell lies in the set `F.positions` of positions of the level. -/
lemma Gauge.IsShell.subset_positions {Γ : Gauge F} {j : ℕ} {p q : ℕ → Aˣ}
    {W : T.G → EuclideanSpace ℂ I} {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) : S ⊆ F.positions := by
  obtain ⟨𝒢, -, h_subset, -⟩ := hS.exists_cover
  intro x hx
  obtain ⟨Γ', -, h_close⟩ := Set.mem_iUnion₂.1 (h_subset hx)
  simp only [Gauge.positionsOfSize] at h_close
  exact h_close.1

/-- The height of a shell is finite and not zero, so it cancels against its inverse. -/
lemma Gauge.IsShell.inv_height_mul_height {Γ : Gauge F} {j : ℕ} {p q : ℕ → Aˣ}
    {W : T.G → EuclideanSpace ℂ I} {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) : height⁻¹ * height = 1 :=
  ENNReal.inv_mul_cancel (one_pos.trans_le hS.one_le_height).ne' hS.height_ne_top

variable [F.groupMeasure.IsHaarMeasure] {Γ : Gauge F} {j r : ℕ} {p q : ℕ → Aˣ}
  {W : T.G → EuclideanSpace ℂ I} {f : T.G → ℝ≥0∞} {e V : ℝ≥0∞}

/-- Let `S ⊆ T.G` be a shell of height `height` for the gauge `Γ` and the sequences of units `p`,
`q`. Let `j ≤ 𝔰.ϱ`, and let `W` be a cut Bessel function (`F.IsCut W`). Only `q` is assumed to be a
head of length `j` for `Γ`. Suppose `f` has the gain `e` at each `x ∈ S`, that is, `f x ^ 2 ≤ e ^
2 * Γ.weightedSquareProduct j p q W x`. Then `F.headDensity j p q` times the integral of `f` over
`S` is at most `e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
F.shellNormalization W`. -/
theorem Gauge.IsShell.setLIntegral_le {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hq : Γ.IsHead j q)
    (h_gain : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
        W := by
  obtain ⟨𝒢, h_card, h_subset, h_lambda⟩ : ∃ 𝒢 : Finset (Gauge F),
      (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧ S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧
        ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2 := hS.exists_cover
  let B : ℝ≥0∞ := e * (Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ.loss ^ (25000 * 𝔰.n ^ 2) * Γ.loss) *
    height ^ (50000 * 𝔰.n ^ 2) * F.shellNormalization W
  -- Cauchy–Schwarz and the bound for one frame cost powers of `Γ.loss` and `Γ'.loss`.
  have h_piece (Γ' : 𝒢) :
      F.headDensity j p q * ∫⁻ x in S ∩ Γ'.val.positionsOfSize, f x ∂F.groupMeasure ≤ B := by
    have h_gain_piece : ∀ x ∈ S ∩ Γ'.val.positionsOfSize,
        f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x := fun x hx ↦ h_gain x hx.1
    grw [Γ.headDensity_mul_lintegral_le_mul_pairingNormSq Γ' hW hj hq Set.inter_subset_right
      h_gain_piece,
      h_lambda Γ' Γ'.prop]
    simp only [B, shellNormalization]
    exact le_of_eq (by ring)
  have h_cover : S ⊆ ⋃ Γ' : 𝒢, S ∩ Γ'.val.positionsOfSize := fun x hx ↦ by
    obtain ⟨Γ', hΓ', h_close⟩ := Set.mem_iUnion₂.1 (h_subset hx)
    exact Set.mem_iUnion.2 ⟨⟨Γ', hΓ'⟩, hx, h_close⟩
  have h_scale : Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ.loss ^ (25000 * 𝔰.n ^ 2) * Γ.loss * Γ.loss ≤
      Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) := by
    rw [← pow_add, ← pow_succ, ← pow_succ]
    exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
  have h_height : height ^ (50000 * 𝔰.n ^ 2) * height ^ (9 * 𝔰.n) ≤
      height ^ (10 ^ 5 * 𝔰.n ^ 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hS.one_le_height (by lia)
  calc F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure
      ≤ ∑' Γ' : 𝒢, F.headDensity j p q *
          ∫⁻ x in S ∩ Γ'.val.positionsOfSize, f x ∂F.groupMeasure := by
        grw [lintegral_mono_set h_cover, lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ #𝒢 * B := by
        grw [ENNReal.tsum_le_tsum h_piece]
        simp
    _ ≤ e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
      W := by
        grw [h_card, Γ.two_le_loss, ← h_scale, ← h_height]
        simp only [B]
        exact le_of_eq (by ring)

/-- Let `S` be a shell of height `height` for the gauge `Γ` and `p`, `q`. Let `j ≤ 𝔰.ϱ`, and let
`p`, `q` be heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and
let `V ≥ 1` with `F.FloorMassLe j V 1`. Let `height > Γ.loss ^ (2400 * 𝔰.n ^ 2)`, and let
`τ ^ (800 * 𝔰.n ^ 2) = height⁻¹`. Then `F.headDensity j p q` times the integral of
`F.formMajorant j p q W` over `S` is at most `V * τ ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n
^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization W`. -/
theorem Gauge.IsShell.setLIntegral_formMajorant_le {S : Set T.G} {height τ : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (h_remote : Γ.loss ^ (2400 * 𝔰.n ^ 2) < height) (hτ : τ ^ (800 * 𝔰.n ^ 2) = height⁻¹) :
    F.headDensity j p q * ∫⁻ x in S, F.formMajorant j p q W x ∂F.groupMeasure ≤
      V * τ ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
        F.shellNormalization W := by
  have τ_lt : τ < 1 := lt_of_pow_lt_pow_left' (800 * 𝔰.n ^ 2) <| by
    rw [hτ, one_pow, ENNReal.inv_lt_one]
    exact (one_le_pow₀ Γ.one_le_loss).trans_lt h_remote
  -- This inequality gives every active point a vector of depth at least `τ⁻²` after the head.
  have h_root : Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤ τ ^ (400 * 𝔰.n ^ 2) * height := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
    calc (Γ.loss ^ (1200 * 𝔰.n ^ 2)) ^ 2
        = Γ.loss ^ (2400 * 𝔰.n ^ 2) := by ring
      _ ≤ τ ^ (800 * 𝔰.n ^ 2) * height * height := by
          rw [hτ, hS.inv_height_mul_height, one_mul]
          exact h_remote.le
      _ = (τ ^ (400 * 𝔰.n ^ 2) * height) ^ 2 := by ring
  refine hS.setLIntegral_le hW hj hq fun x hx ↦ ?_
  have h_deep : F.HasDeepVector j p q W x (τ ^ 2)⁻¹ := hS.hasDeepVector x hx τ τ_lt h_root
  grw [Γ.formMajorant_sq_le_of_hasDeepVector hW hj hp (hS.subset_positions hx) h_mass hV h_deep]
  exact le_of_eq (by ring)

/-- Let `S` be a shell of height `height` for `Γ` and `p`, `q`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be
heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1`
with `F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`, and `f x ^
2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` on `S`. Suppose also `e ≤ 1`
and `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q` times the integral of
`f` over `S` is at most `height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) *
F.shellNormalization W)`. -/
theorem Gauge.IsShell.setLIntegral_le_inv_height {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V) (he : e ≤ 1)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : ∀ x ∈ S,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W) := by
  have h_cancel : height⁻¹ * height = 1 := hS.inv_height_mul_height
  -- It suffices to find `g ≤ e` such that the integral has the bound with the gain
  -- `V * g ^ F.volumeExponent` and `g ^ (9 · 10⁷ n⁴) height ^ (1 + 10⁵ n²) ≤ Γ.loss ^ (29 · 10⁷
  -- n⁴)`.
  suffices h_split : ∃ g : ℝ≥0∞, g ≤ e ∧
      g ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * height ^ (1 + 10 ^ 5 * 𝔰.n ^ 2) ≤
        Γ.loss ^ (29 * 10 ^ 7 * 𝔰.n ^ 4) ∧
      F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
        V * g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
          F.shellNormalization W by
    obtain ⟨g, hg, h_pay, h_bound⟩ := h_split
    have h_exp : g ^ F.volumeExponent ≤ g ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * e ^ r := by
      grw [pow_le_pow_right_of_le_one' (hg.trans he) hr, pow_add, ← hg]
    have h_scale : Γ.loss ^ (29 * 10 ^ 7 * 𝔰.n ^ 4) * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) ≤
        Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
    calc F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure
        = height⁻¹ * height * (F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure) := by
          rw [h_cancel, one_mul]
      _ ≤ height⁻¹ * (V * e ^ r *
            (g ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * height ^ (1 + 10 ^ 5 * 𝔰.n ^ 2) *
              Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3)) * F.shellNormalization W) := by
          grw [h_bound, h_exp]
          exact le_of_eq (by ring)
      _ ≤ height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W) := by
          grw [h_pay, h_scale]
  obtain h_close | h_remote := le_or_gt height (Γ.loss ^ (2400 * 𝔰.n ^ 2))
  · -- Up to the height `Γ.loss ^ (2400 n²)` take `g = e`.
    refine ⟨e, le_rfl, ?_, hS.setLIntegral_le hW hj hq h_gain⟩
    grw [he, one_pow, one_mul, h_close, ← pow_mul]
    exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
  -- Beyond it take the smaller of `e` and `τ = height ^ (-1 / (800 n²))`.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0∞, τ ^ (800 * 𝔰.n ^ 2) = height⁻¹ :=
    ⟨height⁻¹ ^ ((800 * 𝔰.n ^ 2 : ℕ) : ℝ)⁻¹, rpow_inv_natCast_pow (by positivity) _⟩
  refine ⟨min e τ, min_le_left e τ, ?_, ?_⟩
  · have h_exp : 800 * 𝔰.n ^ 2 * (112500 * 𝔰.n ^ 2) = 9 * 10 ^ 7 * 𝔰.n ^ 4 := by ring
    calc min e τ ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * height ^ (1 + 10 ^ 5 * 𝔰.n ^ 2)
        ≤ (τ ^ (800 * 𝔰.n ^ 2)) ^ (112500 * 𝔰.n ^ 2) * height ^ (112500 * 𝔰.n ^ 2) := by
          rw [← pow_mul, h_exp]
          gcongr
          · exact min_le_right e τ
          · exact hS.one_le_height
          · lia
      _ = 1 := by rw [hτ, ← mul_pow, h_cancel, one_pow]
      _ ≤ Γ.loss ^ (29 * 10 ^ 7 * 𝔰.n ^ 4) := one_le_pow₀ Γ.one_le_loss
  · obtain h_le | h_le := le_total e τ
    · rw [min_eq_left h_le]
      exact hS.setLIntegral_le hW hj hq h_gain
    · grw [min_eq_right h_le, lintegral_mono hf]
      exact hS.setLIntegral_formMajorant_le hW hj hp hq h_mass hV h_remote hτ

/-- **The sum over the shells.** Let each `S i` be a shell of height `2 ^ i` for the gauge `Γ` and
`p`, `q`. Let the `S i` cover the support of `f`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be heads of length
`j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1` with
`F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`. Suppose also that if
`e < 1`, then `f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` for
`x ∈ F.positions`. Let `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q`
times the integral of `f` over `T.G` is at most `V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
F.shellNormalization W`. -/
theorem Gauge.lintegral_le_of_shells {S : ℕ → Set T.G}
    (hS : ∀ i : ℕ, Γ.IsShell j p q W (S i) (2 ^ i)) (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W := by
  have h_sum : ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ ≤ 2 := by
    simp [ENNReal.inv_pow, ENNReal.tsum_geometric]
  set B : ℝ≥0∞ := V * min 1 e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W with hB
  have h_shell (i : ℕ) :
      F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure ≤ (2 ^ i)⁻¹ * B := by
    have h_gain_min : ∀ x ∈ S i,
        f x ^ 2 ≤ (V * min 1 e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x := by
      intro x hx
      obtain he_lt | he_ge := lt_or_ge e 1
      · rw [min_eq_right he_lt.le]
        exact h_gain he_lt x ((hS i).subset_positions hx)
      · grw [min_eq_left he_ge, one_pow, mul_one, hf]
        exact Γ.formMajorant_sq_le_of_floorMassLe hW hj hp ((hS i).subset_positions hx) h_mass
    exact (hS i).setLIntegral_le_inv_height hW hj hp hq h_mass hV (min_le_left 1 e) hf h_gain_min hr
  calc F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure
      = F.headDensity j p q * ∫⁻ x in ⋃ i, S i, f x ∂F.groupMeasure := by
        rw [setLIntegral_eq_of_support_subset h_cover]
    _ ≤ ∑' i : ℕ, F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure := by
        grw [lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ ∑' i : ℕ, (2 ^ i)⁻¹ * B := ENNReal.tsum_le_tsum h_shell
    _ ≤ Γ.loss ^ (10 ^ 8 * 𝔰.n ^ 4) * B := by
        have h_two : (2 : ℝ≥0∞) ≤ Γ.loss ^ (10 ^ 8 * 𝔰.n ^ 4) :=
          Γ.two_le_loss.trans (le_self_pow₀ Γ.one_le_loss (by positivity))
        grw [ENNReal.tsum_mul_right, h_sum, h_two]
    _ = V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W := by
        rw [hB]
        ring

end New.Floors

end

end GrhPort5

-- New.Spanning.Frames.FiniteShells
section GrhPort6

/-!
# Shells, decay and mass at the finite places

The positions `x` are sorted by the ideal of the denominators of `(x - 1) / g`, and into dyadic
shells by its index. The sum over the shells gives the decay of the forms in the frequency and the
mass. Here `R = P.integers` is the ring of integers of `A`, `g = F.levelUnit` is the level unit of
the place datum `F`, `ϱ = 𝔰.ϱ`, `n = 𝔰.n = ϱ + 1` and `k = 𝔰.k`.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: the gauge of scale `α`, for a unit `α` of `A`
  that is integral and fixed by the involution; size `j` means `α ^ j * x ∈ R`, and the loss is
  `2 / modulus α`.
* `New.Floors.Size.IsHead`: `p` is a head of length `j` if the inverses of the products
  `p 0 ⋯ p (l - 1)`, `l ≤ j`, have size 1.
* `New.Floors.PlaceData.HasDeepVector`: at a given position, every active point has a vector after
  the head of at least the given depth.
* `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the modulus of
  the integrand of the form of floor `j` at a position, and a majorant of it that does not depend on
  the weight.
* `New.Floors.PlaceData.IntermediateGroup`: an integral group `Z` that contains the congruence group
  `K(g) = F.congruenceSubgroup`.

## Main definitions and results

* `New.Floors.PlaceData.dyadicShell`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell`: the shells; each collects few
  ideals.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`: the sum over the shells.
* `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`: the decay in the frequency.
* `New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`: the positions
  outside `K(g)` contribute little to the mass.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

variable {j K : ℕ} (r t : ℕ) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
  (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)

omit h in
/-- The shell of an ideal `J` of `R = P.integers`: the positions `x` for which `J` is the set of the
common denominators in `R` of the entries of `(x - 1) / g`, where `g = F.levelUnit`. -/
def _root_.New.Floors.PlaceData.idealShell (F : PlaceData ι T (m + 1)) (J : Ideal P.integers) :
    Set T.G :=
  {x ∈ F.positions |
    {ε : A | ε ∈ integers ∧
      ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers} =
    integers.subtype '' J}

omit h in
/-- For `x` in the group `T.G` and `g = F.levelUnit`, the common denominators in `R = P.integers` of
the entries of `(x - 1) / g` form a principal ideal `J = c R`, where `c ∈ R` is a unit of `A`, and
`J` has finite index `(modulus c)⁻¹`. -/
theorem exists_denominator_ideal (x : T.G) :
    ∃ (c : Aˣ) (J : Ideal P.integers),
      c.val ∈ integers ∧
      J.cardQuot ≠ 0 ∧
      J.cardQuot = (P.modulus c)⁻¹ ∧
      integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} ∧
      {ε : A | ε ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers} =
          integers.subtype '' J := by
  -- Take `c = t⁻¹` for the content `t` of the vector `D` that lists `1` and these entries.
  classical
  let D (i : Option (𝔰.BesselIndex × 𝔰.BesselIndex)) : A :=
    i.elim 1 (F.levelUnit⁻¹.val • (x.val.val - 1)).uncurry
  obtain ⟨t, -, -, -, ht⟩ :
      ∃ t : Aˣ, ∃ r ∈ intVectors integers _, r ⬝ᵥ D = t ∧
        ∀ ε : A, (∀ i, ε * D i ∈ integers) ↔ t * ε ∈ integers :=
    exists_content (i := none) isUnit_one
  have hc : t⁻¹.val ∈ integers := by simpa [D] using (ht t⁻¹.val).2 (by simp) none
  obtain ⟨J, hJ_ne, hJ, hJ_card⟩ :
      ∃ J : Ideal P.integers, J.cardQuot ≠ 0 ∧
        integers.subtype '' J = {ε : A | t⁻¹⁻¹.val * ε ∈ integers} ∧
        J.cardQuot = (P.modulus t⁻¹.val)⁻¹ :=
    exists_ideal_cardQuot_eq t⁻¹ hc
  -- A common denominator of `1` and the entries is an `ε` with `t ε` integral.
  have h_den (ε : A) :
      (ε ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) ↔
      t * ε ∈ integers := by
    rw [← ht ε, Option.forall, Prod.forall]
    simp only [D, Option.elim, Function.uncurry, mul_one]
  refine ⟨t⁻¹, J, hc, hJ_ne, hJ_card, hJ, ?_⟩
  rw [hJ, inv_inv]
  exact Set.ext h_den

omit h in
/-- If the shell `F.idealShell J` has a point `x`, then `J = c R` for a unit `c` of `A` that lies in
`R = P.integers`, and the index of `J` is `(modulus c)⁻¹`. -/
theorem exists_generator_of_mem_idealShell {J : Ideal P.integers} {x : T.G}
    (hx : x ∈ F.idealShell J) :
    ∃ c : Aˣ,
      c.val ∈ integers ∧
      J.cardQuot = (P.modulus c)⁻¹ ∧
      integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} := by
  obtain ⟨c, J', hc, -, h_card, hJ', h_den'⟩ := exists_denominator_ideal (F := F) x
  obtain ⟨-, h_den⟩ := hx
  have h_image : integers.subtype '' (J' : Set P.integers) =
      integers.subtype '' (J : Set P.integers) := h_den'.symm.trans h_den
  obtain rfl : J' = J :=
    SetLike.coe_injective (integers.subtype_injective.image_injective h_image)
  exact ⟨c, hc, h_card, hJ'⟩

/-- An ideal of denominators of large index forces a deep vector. Let `F` be a large lattice datum
with level unit `g = F.levelUnit`, and let `Γ = h.gauge α` be the gauge of scale `α`. Let `p`, `q`
be heads of length `j ≤ 𝔰.ϱ` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Let `x` lie in the shell
`F.idealShell J` of the ideal `J` of `R = P.integers`. Suppose `σ < 1` and
`Γ.loss ^ (990 𝔰.n²) ≤ σ ^ (400 𝔰.n²) · J.cardQuot`. Then
`F.HasDeepVector j p q Z.besselVector x (σ²)⁻¹` holds: at every point `y` that is active at `x` for
the Bessel vector of `Z`, the depth `F.depth a y x` is at least `σ⁻²` for some index `a ≥ j`. -/
theorem hasDeepVector_of_mem_idealShell {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    {α : Aˣ} {hα : α.val ∈ integers} {hα_star : star α.val = α} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1)
    {J : Ideal P.integers} {x : T.G} (hx : x ∈ F.idealShell J) {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :
    F.HasDeepVector j p q Z.besselVector x (σ ^ 2)⁻¹ := by
  obtain ⟨c, -, h_card, hJ_eq⟩ :
      ∃ c : Aˣ, c.val ∈ integers ∧ J.cardQuot = (P.modulus c)⁻¹ ∧
        integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} :=
    exists_generator_of_mem_idealShell hx
  obtain ⟨-, hx_den⟩ := hx
  have h_root : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) := by
    obtain ⟨hc_ne_zero, hc_ne_top⟩ := modulus_ne_zero_and_ne_top c
    grw [hσ, h_card, mul_left_comm, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, mul_one]
  have h_dvd (ε : A) (hε : ε ∈ integers)
      (h_den : ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) :
      c⁻¹.val * ε ∈ integers :=
    (hx_den.trans hJ_eq).subset ⟨hε, h_den⟩
  exact hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦
    exists_volume_stableProducts_le Z hj hΓ hp_head hq_head hg_size hσ_lt h_root h_dvd hy h_near_p
      h_near_q

/-- Let `F` be a large lattice datum, `Γ` a gauge and `J` an ideal of finite index of
`R = P.integers`. Then some gauge `Γ'` contains the shell `F.idealShell J` in `Γ'.positionsOfSize`:
for every position `x` in it, the matrix `(x - 1) / F.levelUnit` has size 1 for `Γ'`. Moreover
`Γ'.loss ≤ Γ.loss · J.cardQuot²`, where `J.cardQuot = [R : J]`. -/
theorem exists_gauge_idealShell_subset {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    (Γ : Gauge F) {J : Ideal P.integers} (hJ : J.cardQuot ≠ 0) :
    ∃ Γ' : Gauge F, F.idealShell J ⊆ Γ'.positionsOfSize ∧ Γ'.loss ≤ Γ.loss * J.cardQuot ^ 2 := by
  obtain h_empty | ⟨x₀, hx₀⟩ := (F.idealShell J).eq_empty_or_nonempty
  · have one_le : (1 : ℝ≥0∞) ≤ J.cardQuot := by exact_mod_cast hJ.pos
    exact ⟨Γ, h_empty.le.trans (Set.empty_subset _), le_mul_of_one_le_right' (one_le_pow₀ one_le)⟩
  -- In the gauge of scale `star c * c` the matrices `(x - 1) / F.levelUnit` have size 1, and its
  -- `loss` is `2 / modulus c ^ 2 = 2 [R : J] ^ 2`.
  obtain ⟨c, hc, h_card, hJ_eq⟩ :
      ∃ c : Aˣ, c.val ∈ integers ∧ J.cardQuot = (P.modulus c)⁻¹ ∧
        integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} :=
    exists_generator_of_mem_idealShell hx₀
  have hc_star : star c.val ∈ integers := isAdelic.toIsStarStable.star_mem hc
  refine ⟨h.gauge (star c * c) (mul_mem hc_star hc),
    fun x ⟨hx_pos, hx_den⟩ ↦ ⟨hx_pos, fun i k ↦ ?_⟩, ?_⟩
  · have hc_gen : c.val ∈ {ε : A | c⁻¹.val * ε ∈ integers} := by simp
    obtain ⟨-, h_den⟩ : c.val ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, c.val * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers :=
      (hx_den.trans hJ_eq).superset hc_gen
    simpa [mul_assoc] using mul_mem hc_star (h_den i k)
  · grw [h_card, ← Γ.two_le_loss]
    simp [div_eq_mul_inv, sq, ENNReal.mul_inv]

omit h in
/-- The dyadic shell of height `2 ^ t`: the positions for which `2 ^ t` is the least of `1, 2, 4, …`
that bounds the index of the ideal of the common denominators of the entries of `(x - 1) / g`. -/
def _root_.New.Floors.PlaceData.dyadicShell (F : PlaceData ι T (m + 1)) (t : ℕ) : Set T.G :=
  ⋃ J ∈ {J : Ideal P.integers | J.cardQuot ≠ 0 ∧ Nat.clog 2 J.cardQuot = t}, F.idealShell J

/-- For `N ≠ 0`, the least power of two that is at least `N` is at most `2 N`. -/
theorem two_pow_clog_le_two_mul {N : ℕ} (hN : N ≠ 0) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  obtain rfl | h_one := (Nat.one_le_iff_ne_zero.2 hN).eq_or_lt
  · simp
  · have h_pred : 2 ^ (Nat.clog 2 N).pred < N := Nat.pow_pred_clog_lt_self 2 h_one
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h_one), pow_succ']
    omega

/-- Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Γ = h.gauge α` be the
gauge of scale `α`, let `p`, `q` be heads of length `j ≤ ϱ` for `Γ`, and let `g⁻¹` have size 1
unless `j = 0`. Then `F.dyadicShell t` is a shell of height `2 ^ t` for the Bessel vector of `Z`: it
is covered by the position balls of few gauges `Γ'` with `Γ'.loss ≤ Γ.loss (2 ^ t)²`, and a large
height forces a deep vector. -/
theorem isShell_dyadicShell {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ) {α : Aˣ}
    {hα : α.val ∈ integers} {hα_star : star α.val = α} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) (t : ℕ) :
    Γ.IsShell j p q Z.besselVector (F.dyadicShell t) (2 ^ t) := by
  classical
  have h_one_le : (1 : ℝ≥0∞) ≤ 2 ^ t := one_le_pow₀ one_le_two
  refine ⟨h_one_le, by finiteness, ?few_gauges, fun x hx σ hσ_lt hσ ↦ ?deep_vector⟩
  case few_gauges =>
    -- Take one gauge `G J` for each of the finitely many ideals of index at most `2 ^ t`.
    obtain ⟨h_zeta, hm : m < 9 * 𝔰.n, -⟩ := h.zeta_le_and_le_card
    -- As `idealZeta P.integers m ≤ 2`, at most `2 (2 ^ t) ^ m` ideals have index at most `2 ^ t`.
    have h_zeta_two : idealZeta P.integers m ≤ 2 := le_two_of_pow_le_ofReal h_zeta
    have h_ne_zero : ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m ≠ 0 := by simp
    obtain ⟨h_finite, h_card⟩ :
        ∃ h_finite : {J : {J : Ideal P.integers // J.cardQuot ≠ 0} |
            ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m ≤ (J.val.cardQuot : ℝ≥0∞)⁻¹ ^ m}.Finite,
          (#h_finite.toFinset : ℝ≥0∞) ≤ 2 / ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m :=
      ENNReal.finset_card_const_le_le_of_tsum_le ofNat_ne_top h_zeta_two h_ne_zero
    have h_gauge (J : {J : Ideal P.integers // J.cardQuot ≠ 0}) :
        ∃ Γ' : Gauge F, F.idealShell J.val ⊆ Γ'.positionsOfSize ∧
          Γ'.loss ≤ Γ.loss * J.val.cardQuot ^ 2 :=
      exists_gauge_idealShell_subset Γ J.prop
    choose G hG_subset hG_scale using h_gauge
    let S : Finset {J : Ideal P.integers // J.cardQuot ≠ 0} :=
      {J ∈ h_finite.toFinset | J.val.cardQuot ≤ 2 ^ t}
    have hS_card : (#S : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ m :=
      calc (#S : ℝ≥0∞) ≤ #h_finite.toFinset := Nat.cast_le.2 (card_filter_le _ _)
        _ ≤ 2 / ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m := h_card
        _ = 2 * (2 ^ t) ^ m := by rw [div_eq_mul_inv, ← ENNReal.inv_pow, inv_inv]
    have hS_cover : F.dyadicShell t ⊆ ⋃ Γ' ∈ S.image G, Γ'.positionsOfSize := by
      intro x hx
      obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
      have h_le : J.cardQuot ≤ 2 ^ Nat.clog 2 J.cardQuot := Nat.le_pow_clog one_lt_two _
      have h_mem : (⟨J, hJ⟩ : {J : Ideal P.integers // J.cardQuot ≠ 0}) ∈ h_finite.toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        gcongr
        exact_mod_cast h_le
      exact Set.mem_biUnion (mem_image_of_mem G (mem_filter.2 ⟨h_mem, h_le⟩))
        (hG_subset ⟨J, hJ⟩ hxJ)
    have hS_scale (Γ' : Gauge F) (hΓ' : Γ' ∈ S.image G) : Γ'.loss ≤ Γ.loss * (2 ^ t) ^ 2 := by
      obtain ⟨J, hJ, rfl⟩ := mem_image.1 hΓ'
      have h_le : (J.val.cardQuot : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast (mem_filter.1 hJ).2
      grw [hG_scale J, h_le]
    have h_few : (#(S.image G) : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ (9 * 𝔰.n) := by
      grw [card_image_le, hS_card, pow_le_pow_right₀ h_one_le hm.le]
    exact ⟨S.image G, h_few, hS_cover, hS_scale⟩
  case deep_vector =>
    -- The index of the ideal is at least half the height; one factor `Γ.loss ≥ 2` pays for this.
    obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
    have h_half : (2 : ℝ≥0∞) ^ Nat.clog 2 J.cardQuot ≤ 2 * J.cardQuot := by
      exact_mod_cast two_pow_clog_le_two_mul hJ
    have h_double : 2 * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :=
      calc _ ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n) + 1) := by grw [Γ.two_le_loss, pow_succ']
        _ ≤ Γ.loss ^ (1200 * 𝔰.n ^ 2) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
        _ ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) := by grw [hσ, h_half, mul_left_comm]
    have h_large : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot := by
      rwa [ENNReal.mul_le_mul_iff_right two_ne_zero ofNat_ne_top] at h_double
    exact hasDeepVector_of_mem_idealShell Z hj hΓ hp_head hq_head hg_size hxJ hσ_lt h_large

/-- The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit
`g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length
`j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below
the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a
square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where
`s = F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` is at most
`min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n⁴)`. -/
theorem lintegral_shells_le {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} (r : ℕ) {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) {α : Aˣ} {hα : (α : A) ∈ integers}
    {hα_star : star (α : A) = (α : A)} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {f : T.G → ℝ≥0∞} {e : ℝ≥0∞}
    (hf : ∀ {x : T.G}, f x ≤ F.formMajorant j p q Z.besselVector x)
    (he : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
  have h_exp : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent := by
    have h_card : 𝔰.k + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
    simp only [volumeExponent, blockRank, Fintype.card_fin]
    lia
  -- Each position lies in the dyadic shell of the denominator ideal of `(x - 1) / g`.
  have h_cover : f.support ⊆ ⋃ t : ℕ, F.dyadicShell t := by
    intro x hx
    obtain ⟨c, J, -, hJ_finite, -, -, h_den⟩ := exists_denominator_ideal (F := F) x
    have h_pos : x ∈ F.positions :=
      mem_positions_of_formMajorant_ne_zero Z (ne_bot_of_le_ne_bot hx hf)
    have hxJ : x ∈ F.idealShell J := ⟨h_pos, h_den⟩
    exact Set.mem_iUnion.2 ⟨Nat.clog 2 J.cardQuot, Set.mem_iUnion₂.2 ⟨J, ⟨hJ_finite, rfl⟩, hxJ⟩⟩
  -- The mass of floor `j`, bounded in the gauge of scale `1`, where the loss is `2`.
  have h_mass : F.FloorMassLe j (2 ^ (99 * (𝔰.n * 13))) 1 := by
    simpa [SemilocalField.volume_O, mul_assoc] using
      h.gauge.floorMassLe_one ⟨j, by lia⟩
  have one_le_mass : (1 : ℝ≥0∞) ≤ 2 ^ (99 * (𝔰.n * 13)) := one_le_pow₀ one_le_two
  have h_gain (he_lt : e < 1) (x : T.G) (hx : x ∈ F.positions) : f x ^ 2 ≤
      (2 ^ (99 * (𝔰.n * 13)) * e ^ F.volumeExponent) ^ 2 *
        Γ.weightedSquareProduct j p q Z.besselVector x := by
    grw [he he_lt x hx, ← one_le_mass, one_mul]
  have h_unit : F.shellNormalization Z.besselVector ≤ Z.massRatio := by
    simpa [shellNormalization, data_normalised, mul_comm] using pairingNormSq_mul_le_massRatio Z
  calc F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure
      ≤ 2 ^ (99 * (𝔰.n * 13)) * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
          F.shellNormalization Z.besselVector :=
        Γ.lintegral_le_of_shells (isShell_dyadicShell Z hj hΓ hp_head hq_head hg_size) h_cover
          (isCut_besselVector Z) hj hp_head hq_head h_mass one_le_mass (fun _ ↦ hf) h_gain h_exp
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (99 * (𝔰.n * 13) + 4 * 10 ^ 8 * 𝔰.n ^ 4) := by
        grw [h_unit, Γ.two_le_loss]
        exact le_of_eq (by ring)
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
        gcongr
        · exact Γ.one_le_loss
        · lia

/-- Let `F` be a large lattice datum, let `Z` be a group with `F.congruenceSubgroup` ≤ `Z` ≤ K,
where K is the integral unitary group, let `p`, `q` be any sequences of units of `A`, and let
`j ≤ 𝔰.ϱ`. Suppose `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k` for some `r`, so the rank `𝔰.k` is large. Then the majorant
`F.formMajorant j p q Z.besselVector` of the form of floor `j` has a finite integral over the group
`T.G` for `F.groupMeasure`. -/
theorem lintegral_formMajorant_ne_top {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} (r : ℕ) {p q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G, F.formMajorant j p q Z.besselVector x ∂F.groupMeasure ≠ ∞ := by
  -- If the majorant is not identically zero, `exists_gauge_of_formMajorant_ne_zero` gives a gauge
  -- to which `lintegral_shells_le` applies with `e = 1`. Its bound is finite and
  -- `F.headDensity j p q ≠ 0`.
  by_cases! h_ne : ∀ x : T.G, F.formMajorant j p q Z.besselVector x = 0
  · simp [h_ne]
  obtain ⟨α, hα, hα_star, hp_head, hq_head, hg_size, -⟩ :=
    exists_gauge_of_formMajorant_ne_zero Z hj 0 p q h_ne
  set Γ : Gauge F := h.gauge α hα hα_star
  have h_bound : F.headDensity j p q *
      ∫⁻ x : T.G, F.formMajorant j p q Z.besselVector x ∂F.groupMeasure ≤
        min 1 (1 : ℝ≥0∞) ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) :=
    lintegral_shells_le Z r hj hr rfl hp_head hq_head hg_size le_rfl (by simp)
  have h_density : F.headDensity j p q ≠ 0 := by simp [headDensity, prod_eq_zero_iff]
  have h_finite : min 1 (1 : ℝ≥0∞) ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) ≠ ∞ := by
    simp [massRatio_ne_zero_and_ne_top, mul_eq_top, Γ.loss_ne_top]
  exact (lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top h_finite h_bound) h_density).ne

/-- Two units `ξ`, `β` of `A` have a common divisor `η` over the ring `R = P.integers` of integers.
That is, `ξ η⁻¹ ∈ R` and `η⁻¹ β ∈ R`. This `η` is a unit of `A` and is congruent to `ξ` modulo
`β R`: `η = ξ + c β` for some `c ∈ R`. -/
theorem exists_unit_common_divisor (ξ β : Aˣ) :
    ∃ η : Aˣ,
      ξ * η⁻¹.val ∈ P.integers ∧
      η⁻¹ * β.val ∈ P.integers ∧
      ∃ c ∈ P.integers, η = ξ + c * β := by
  -- For some integral idempotent `e`, `d = ξ - e (ξ - β)` divides `ξ = d x` and `β = d y`.
  obtain ⟨e, he_idem, ⟨x, hx, hξ⟩, he, y, hy, hβ⟩ :
      ∃ e : A, e * e = e ∧ (∃ x ∈ P.integers, ξ = (ξ - e * (ξ - β)) * x) ∧
        e ∈ P.integers ∧ ∃ y ∈ P.integers, β = (ξ - e * (ξ - β)) * y := by
    simpa using isValuationPair ξ.val β
  -- Since `e d = e β`, one has `d = ξ + (e - x e) β`, with inverse `ξ⁻¹ x`.
  have h_ed : e * (ξ - e * (ξ - β) : A) = e * β := by
    linear_combination (β - ξ : A) * he_idem
  have hd_eq : (ξ + (e - x * e) * β : A) = ξ - e * (ξ - β) := by
    linear_combination e * hξ + x * h_ed
  have hd_inv : (ξ - e * (ξ - β) : A) * (ξ⁻¹.val * x) = 1 := by
    linear_combination ξ.mul_inv - ξ⁻¹.val * hξ
  let η : Aˣ := .mkOfMulEqOne (ξ + (e - x * e) * β) (ξ⁻¹.val * x) (by rw [hd_eq, hd_inv])
  have hη_inv : η⁻¹.val = ξ⁻¹.val * x := rfl
  refine ⟨η, ?_, ?_, e - x * e, sub_mem he (mul_mem hx he), rfl⟩
  · rwa [hη_inv, Units.mul_inv_cancel_left]
  · have hy_eq : ξ⁻¹.val * x * β = y := by
      linear_combination (ξ⁻¹.val * x) * hβ + y * hd_inv
    rwa [hη_inv, hy_eq]

/-- The unit that gives the gain for the weights of `enorm_floorForm_le`. Let `F` be a large lattice
datum with level unit `g = F.levelUnit`, let `α` be a unit of `A` that is integral and fixed by the
involution, and measure sizes in the gauge `Γ = h.gauge α` of scale `α`. Let `p` be a head of length
`j ≤ ϱ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `1 / p i - 1 / q i` have size 1 for `i < j`. Let
the weight `ω` and the unit `ξ` be of one of two kinds: (a) `ω x = ψ (ξ h(f_j, x f_j))` for the
frame vector `f_j`, or (b) `ω = 1`, `j = i + 1` and `ξ = (1 / p i - 1 / q i) / g`. Then there are
units `η` and `w` such that `w`, `ξ w` and `ξ / η` are integral, at every position the square of
`F.formIntegrandL1Norm` for the Bessel vector of `Z` is at most
`(kernelBound / modulus η) ^ card F.FreeIndex` times `Γ.weightedSquareProduct`, and
`min 1 √(genIndex η) ^ 2` is at most `modulus w / modulus (α ^ (200 n²))`. Here `genIndex η` is the
inverse of the modulus of `η` and `kernelBound` is the constant in Plancherel's formula. -/
theorem exists_unit_formIntegrandL1Norm_sq_le {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {ξ : Aˣ} (hj : j ≤ 𝔰.ϱ) {α : Aˣ}
    (hα : (α : A) ∈ integers) (hα_star : star (α : A) = (α : A)) {ω : T.G → ℂ}
    (hp_head : (h.gauge α hα hα_star).IsHead j p)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ (h.gauge α hα hα_star).ofSize 1)
    (h_close : ∀ i < j, (p i)⁻¹.val - (q i)⁻¹.val ∈ (h.gauge α hα hα_star).ofSize 1)
    (hω :
      (ω = fun x : T.G ↦ P.ψ (ξ * (T.frameGram x.val.val).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ∨
      ∃ i : ℕ, j = i + 1 ∧ ω = 1 ∧ ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    ∃ η w : Aˣ,
      w.val ∈ integers ∧
      ξ * w.val ∈ integers ∧
      ξ * η⁻¹.val ∈ integers ∧
      (∀ x ∈ F.positions,
        F.formIntegrandL1Norm j p q Z.besselVector x ω ^ 2 ≤
          (P.kernelBound / P.modulus η) ^ card F.FreeIndex *
            (h.gauge α hα hα_star).weightedSquareProduct j p q Z.besselVector x) ∧
      min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2 ≤
        P.modulus w * P.modulus (α ^ (200 * 𝔰.n ^ 2))⁻¹.val := by
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  set Γ : Gauge F := h.gauge α hα hα_star
  set β : Aˣ := α ^ (200 * 𝔰.n ^ 2)
  have hβ : β.val ∈ integers := pow_mem hα _
  obtain rfl | ⟨i, hi, rfl, hξ⟩ := hω
  · -- Free head: `η ≡ ξ` modulo `β R`, so `ψ(ξ z) = ψ(η z)` whenever `β z ∈ R`; `w = β / η`.
    obtain ⟨η, hξη, hηβ, c, hc, hη⟩ :
        ∃ η : Aˣ, ξ * η⁻¹.val ∈ P.integers ∧ η⁻¹ * β.val ∈ P.integers ∧
          ∃ c ∈ P.integers, η = ξ + c * β :=
      exists_unit_common_divisor ξ β
    have hψ (z : A) (hz : z ∈ Γ.ofSize (200 * 𝔰.n ^ 2)) : P.ψ (ξ * z) = P.ψ (η * z) := by
      have hβz : P.ψ (c * (β * z)) = 1 := by
        simpa [mul_comm] using (self_dual (β * z)).2 hz c hc
      rw [hη, add_mul, P.ψ.map_add_eq_mul, mul_assoc, hβz, mul_one]
    have hwξ : ξ * (η⁻¹ * β).val ∈ integers := by simpa [mul_assoc] using mul_mem hξη hβ
    refine ⟨η, η⁻¹ * β, hηβ, hwξ, hξη,
      fun x hx ↦ Γ.formIntegrandL1Norm_sq_le_of_char h_cut hj hp_head hx hψ, ?_⟩
    grw [min_le_right, ← inv_modulus_eq_sqrt_genIndex_sq, ← map_mul]
    simp
  · -- Summed head: `η = ξ` and `w = β`, as `ξ` has size `2 ≤ 200 * 𝔰.n ^ 2`.
    have hξ_size : ξ.val ∈ Γ.ofSize (200 * 𝔰.n ^ 2) := by
      rw [hξ]
      exact mem_ofSize_mono (Γ.mul_mem_ofSize (hg_size (by lia)) (h_close i hi.ge))
    refine ⟨ξ, β, hβ, ?_, by simp,
      fun x hx ↦ Γ.formIntegrandL1Norm_sq_le_of_heads h_cut hj hp_head hx hi hξ, ?_⟩
    · have hβξ : β.val * ξ ∈ integers := hξ_size
      rwa [mul_comm]
    · simp [ENNReal.mul_inv_cancel, pow_le_one']

/-- If `ξ`, `w` are units of `A` with `w` and `ξ w` in `R = P.integers`, then `P.modulus w` is at
most the inverse of `denomIndex R ξ = [R : R ∩ ξ⁻¹ R]`. -/
theorem modulus_le_inv_denomIndex {ξ w : Aˣ} (hw : w.val ∈ P.integers)
    (hξw : ξ * w.val ∈ P.integers) :
    P.modulus w ≤ (denomIndex P.integers ξ.val : ℝ≥0∞)⁻¹ := by
  -- `w R` lies in `R ∩ ξ⁻¹ R`, whose volume is the inverse of its index in `R`.
  let L : AddSubgroup A := P.integers.toAddSubgroup.comap (AddMonoidHom.mulLeft ξ.val)
  have h_volume : volume ((L : Set A) ∩ P.integers.toAddSubgroup) =
      (denomIndex P.integers ξ.val : ℝ≥0∞)⁻¹ :=
    measure_inter_eq_inv_relIndex_add isCompact_O (isOpen_O.preimage (continuous_const_mul ξ.val))
      volume SemilocalField.volume_O
  rw [← h_volume]
  refine modulus_le_volume fun a ha ↦ ⟨?_, P.integers.mul_mem hw ha⟩
  change ξ.val * (w.val * a) ∈ integers
  rw [← mul_assoc]
  exact mul_mem hξw ha

/-- Let `ξ`, `η`, `w` be units of `A` with `w`, `ξ w` and `ξ / η` in `R`, and put
`e = √(genIndex η)`. If `min 1 e ^ 2 ≤ modulus w · L`, then `min 1 e ^ (t + 12)` is at most
`√(genIndex ξ) ^ t` times the sixth power of `L / denomIndex R ξ`, where
`denomIndex R ξ = [R : R ∩ ξ⁻¹ R]`. -/
theorem min_sqrt_genIndex_pow_le {ξ η w : Aˣ} {L : ℝ≥0∞} (t : ℕ) (hw : w.val ∈ P.integers)
    (hξw : ξ * w.val ∈ P.integers) (hξη : ξ * η⁻¹.val ∈ P.integers)
    (h_sq : min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2 ≤ P.modulus w * L) :
    min 1 (ENNReal.ofReal √(genIndex η.val)) ^ (t + 12) ≤
      ENNReal.ofReal √(genIndex ξ.val) ^ t * ((denomIndex P.integers ξ.val : ℝ≥0∞)⁻¹ * L) ^ 6 := by
  -- `ξ / η` is integral, so its index is at least 1.
  have h_index : genIndex η.val ≤ genIndex ξ.val :=
    calc genIndex η.val ≤ genIndex (ξ * η⁻¹.val) * genIndex η.val :=
        le_mul_of_one_le_left (genIndex_pos η).le (one_le_genIndex hξη (by simp))
      _ = genIndex ξ.val := by rw [← map_mul, η.inv_mul_cancel_right]
  calc _ = min 1 (ENNReal.ofReal √(genIndex η.val)) ^ t *
        (min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2) ^ 6 := by ring
    _ ≤ _ := by grw [h_sq, modulus_le_inv_denomIndex hw hξw, min_le_right, h_index]

/-- The bound for the form of floor `j ≤ 𝔰.ϱ`. Let `F` be a large lattice datum with level unit
`g = F.levelUnit`, let `Z` be an integral group that contains the congruence subgroup
K(g) = `F.congruenceSubgroup`, let `R` = `integers` be the ring of integers of `A`, let `p`, `q` be
sequences of units of `A`, and let `t + 10¹⁰ 𝔰.n⁴ ≤ 𝔰.k` and `10¹⁰ 𝔰.n⁴ ≤ K`. The weight `ω` and the
unit `ξ` are of one of two kinds: (a) `ω x = P.ψ (ξ ⟨f_j, x f_j⟩)` for the hermitian form of `T` and
the frame vector `f_j`, or (b) `ω = 1`, `j = i + 1` and `ξ = (1 / p i - 1 / q i) / g`. Then the form
`F.floorForm` of `p`, `q` and the Bessel vector of `Z` has norm at most the product of
`Z.massRatio = vol(Z) vol(K(g)) / F.unipotentMass ^ 2`, of `√(genIndex ξ) ^ t`, of the sixth power
of the inverse of `denomIndex R ξ = [R : R ∩ ξ⁻¹ R]`, of `(2 / P.modulus g) ^ K` and of the weights
`New.finHeadWeight K j` of `p` and `q`. -/
theorem enorm_floorForm_le {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
  (Z : F.IntermediateGroup)
    {j K : ℕ} (t : ℕ) {p q : ℕ → Aˣ} {ξ : Aˣ} (hj : j ≤ 𝔰.ϱ)
    (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k) {ω : T.G → ℂ} (hK : 10 ^ 10 * 𝔰.n ^ 4 ≤ K)
    (hω :
      -- free head: the weight is the character `ψ(ξ ·)` of the diagonal Gram entry of index `j`
      (ω = fun x : T.G ↦ P.ψ (ξ * (T.frameGram x.val.val).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ∨
      -- summed head: no weight, and `ξ` is read off the last entries of the heads
      ∃ i : ℕ, j = i + 1 ∧ ω = 1 ∧ ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    ‖F.floorForm j p q Z.besselVector ω‖ₑ ≤
      Z.massRatio *
        (ENNReal.ofReal √(genIndex ξ.val) ^ t * (denomIndex integers ξ.val : ℝ≥0∞)⁻¹ ^ 6 *
          (2 / P.modulus F.levelUnit) ^ K *
          ENNReal.ofReal (finHeadWeight K j p * finHeadWeight K j q)) := by
  -- Apply `lintegral_shells_le` in the gauge of `exists_gauge_of_formMajorant_ne_zero`, with the
  -- gain `e = √(genIndex η)` that the local theorems give for a suitable unit `η` dividing `ξ`;
  -- then trade `min 1 e ^ 12` for `(denomIndex R ξ)⁻¹ ^ 6`.
  have h_major {x : T.G} :
      F.formIntegrandL1Norm j p q Z.besselVector x ω ≤ F.formMajorant j p q Z.besselVector x :=
    (isCut_besselVector Z).formIntegrandL1Norm_le_formMajorant (by bound)
  by_cases! h_ne : ∀ x : T.G, F.formMajorant j p q Z.besselVector x = 0
  · grw [PlaceData.enorm_floorForm_le, h_major]
    simp [h_ne]
  obtain ⟨α, hα_mem, hα_star, hp_head, hq_head, hg_size, h_close, h_Lambda_pow⟩ :
      ∃ (α : Aˣ) (hα_mem : α.val ∈ integers) (hα_star : star α.val = α.val),
        let Γ : Gauge F := h.gauge α hα_mem hα_star
        Γ.IsHead j p ∧ Γ.IsHead j q ∧ (j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) ∧
        (∀ i : ℕ, i < j → (p i)⁻¹.val - (q i)⁻¹.val ∈ Γ.ofSize 1) ∧
        ∀ E : ℕ, 4 * E ≤ K → Γ.loss ^ E ≤
          (2 / P.modulus F.levelUnit) ^ K * ENNReal.ofReal
            (finHeadWeight K j p * finHeadWeight K j q) :=
    exists_gauge_of_formMajorant_ne_zero Z hj K p q h_ne
  set Γ : Gauge F := h.gauge α hα_mem hα_star
  let β : Aˣ := α ^ (200 * 𝔰.n ^ 2)
  obtain ⟨η, w, hw, hξw, hξη, h_local, h_md⟩ :
      ∃ η w : Aˣ, w.val ∈ integers ∧ ξ * w.val ∈ integers ∧ ξ * η⁻¹.val ∈ integers ∧
        (∀ x ∈ F.positions, F.formIntegrandL1Norm j p q Z.besselVector x ω ^ 2 ≤
          (P.kernelBound / P.modulus η) ^ card F.FreeIndex *
            Γ.weightedSquareProduct j p q Z.besselVector x) ∧
        min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2 ≤ P.modulus w * P.modulus β⁻¹.val :=
    exists_unit_formIntegrandL1Norm_sq_le Z hj hα_mem hα_star hp_head hg_size h_close hω
  set e : ℝ≥0∞ := ENNReal.ofReal √(genIndex η.val) with he
  set s : ℝ≥0∞ := ENNReal.ofReal √(genIndex ξ.val)
  set d : ℝ≥0∞ := (denomIndex integers ξ.val : ℝ≥0∞)⁻¹
  -- `P.kernelBound = 1`, so `P.kernelBound / modulus η = e ^ 2`.
  have h_gain (he_lt : e < 1) (x : T.G) (hx : x ∈ F.positions) :
      F.formIntegrandL1Norm j p q Z.besselVector x ω ^ 2 ≤
        (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x := by
    have h_kernel : P.kernelBound = 1 := by simp [data_normalised]
    have h_exp : F.volumeExponent ≤ card F.FreeIndex := tsub_le_self
    grw [h_local x hx, h_kernel, one_div, inv_modulus_eq_sqrt_genIndex_sq, pow_right_comm, ← he,
      pow_le_pow_right_of_le_one' he_lt.le h_exp]
  have hβ_md : P.modulus β⁻¹.val ≤ Γ.loss ^ (200 * 𝔰.n ^ 2) := by
    have h_one : β.val * β⁻¹.val ∈ integers := by simp
    exact Γ.modulus_le (200 * 𝔰.n ^ 2) β⁻¹ h_one
  have h_pow : min 1 e ^ (t + 12) ≤ s ^ t * (d * Γ.loss ^ (200 * 𝔰.n ^ 2)) ^ 6 :=
    min_sqrt_genIndex_pow_le t hw hξw hξη (h_md.trans (by grw [hβ_md]))
  -- The exponents of `Γ.loss` add up to at most `K / 4`.
  let E : ℕ := 200 * 𝔰.n ^ 2 * 6 + 10 ^ 9 * 𝔰.n ^ 4
  have hE : 4 * E ≤ K := by
    have h_sq : 𝔰.n ^ 2 ≤ 𝔰.n ^ 4 := Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num)
    omega
  calc ‖F.floorForm j p q Z.besselVector ω‖ₑ
      ≤ F.headDensity j p q * ∫⁻ x : T.G,
        F.formIntegrandL1Norm j p q Z.besselVector x ω ∂F.groupMeasure :=
        PlaceData.enorm_floorForm_le ω
    _ ≤ min 1 e ^ (t + 12) * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) :=
        lintegral_shells_le Z (t + 12) hj (by lia) rfl hp_head hq_head hg_size h_major h_gain
    _ ≤ s ^ t * (d * Γ.loss ^ (200 * 𝔰.n ^ 2)) ^ 6 * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
        grw [h_pow]
    _ = Z.massRatio * (s ^ t * d ^ 6 * Γ.loss ^ E) := by ring
    _ ≤ Z.massRatio * (s ^ t * d ^ 6 * (2 / P.modulus F.levelUnit) ^ K *
          ENNReal.ofReal (finHeadWeight K j p * finHeadWeight K j q)) := by
        grw [h_Lambda_pow E hE, ← mul_assoc (s ^ t * d ^ 6)]

/-- Let `Q` be at most the index of every proper ideal of finite index of the ring of integers `R`.
A unit `c` of `A` with `c ∈ R` and `c⁻¹ ∉ R` has modulus at most `Q⁻¹`: it generates a proper ideal
of index `(modulus c)⁻¹`. -/
theorem modulus_le_inv_of_le_cardQuot {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A]
    {Q : ℕ} (hQ_le : ∀ I : Ideal P.integers, I ≠ ⊤ → I.cardQuot ≠ 0 → Q ≤ I.cardQuot) (c : Aˣ)
    (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) : P.modulus c ≤ (Q : ℝ≥0∞)⁻¹ := by
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ : ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧ I.cardQuot = (P.modulus c)⁻¹ :=
    exists_ideal_cardQuot_eq c hc
  have h_proper : I ≠ ⊤ := by
    rintro rfl
    -- `1` lies in the image of the whole ring, which is the set of `x` with `c⁻¹ * x` integral.
    have h_one : (1 : A) ∈ {x : A | c⁻¹.val * x ∈ integers} := hI_eq.le ⟨1, Submodule.mem_top, rfl⟩
    exact hc_inv (by simpa using h_one)
  rw [ENNReal.le_inv_iff_le_inv, ← hI_card]
  exact_mod_cast hQ_le I h_proper hI_ne

/-- Let `R = P.integers` be the ring of integers of `A`. A unit `c` of `A` with `c ∈ R` and
`c⁻¹ ∉ R` has modulus at most `1 / 2`. -/
theorem modulus_le_half {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] (c : Aˣ)
    (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) : P.modulus c ≤ 2⁻¹ := by
  have h_two (I : Ideal P.integers) (h_proper : I ≠ ⊤) (h_finite : I.cardQuot ≠ 0) :
      2 ≤ I.cardQuot :=
    (Nat.two_le_iff _).2 ⟨h_finite, mt Submodule.cardQuot_eq_one_iff.1 h_proper⟩
  exact_mod_cast modulus_le_inv_of_le_cardQuot h_two c hc hc_inv

/-- Let `R = P.integers` be the ring of integers of `A`. For a unit `c` of `A` with `c ∈ R` and
`c⁻¹ ∉ R`, the ideal `c R` consists of non-units of `R`, so the modulus of `c` is at most the volume
of the set of non-units. -/
theorem modulus_le_volume_nonunits {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
    (c : Aˣ) (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) :
    P.modulus c ≤ volume (P.integers \ P.intUnits) := by
  refine modulus_le_volume fun a ha ↦ ⟨mul_mem hc ha, ?_⟩
  rintro ⟨-, v, hv : v⁻¹.val ∈ integers, hcv : (v : A) = c * a⟩
  have h_inv : c⁻¹.val = a * v⁻¹.val := by grind [Units.mul_inv]
  have h_mem : a * v⁻¹.val ∈ integers := mul_mem ha hv
  exact hc_inv (by rwa [h_inv])

/-- Let `F` be a large lattice datum with level unit `g` and congruence subgroup
K(g) = `F.congruenceSubgroup`, let `Z` be an integral group that contains K(g), and let `e` bound
the modulus of every integral unit of `A` whose inverse is not integral. If the point `x` of the
group `T.G` is not in K(g), every point `y` that is active at `x` has an index `a` with
`e⁻¹ ≤ F.depth a y x`. -/
theorem hasDeepVector_of_notMem_congruenceSubgroup {F : PlaceData ι T (m + 1)} {x : T.G}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {e : ℝ≥0∞}
    (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e)
    (hx : x ∉ F.congruenceSubgroup) :
    F.HasDeepVector 0 1 1 Z.besselVector x e⁻¹ := by
  -- Otherwise each set `F.stableProducts a y x` contains a unit of `R`, and `(x - 1) / g` is
  -- integral.
  refine hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦ ?_
  by_contra! h_big : ∀ a : Fin 𝔰.ϱ, 0 ≤ a.val → e < volume (F.stableProducts a y x)
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have h_unit (a : Fin 𝔰.ϱ) (ha : 0 ≤ a.val) :
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a y x ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := by
    obtain ⟨c, hc, hc_mem, hc_vol⟩ : ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a y x ∧
        volume (F.stableProducts a y x) ≤ P.modulus c :=
      exists_unit_mem_stableProducts Z a x hy
    have hc_inv : c⁻¹.val ∈ integers := by
      by_contra h_not
      exact (h_big a ha).not_ge (hc_vol.trans (he c hc h_not))
    exact ⟨c, hc_mem, by simpa [Γ] using hc_inv⟩
  have h_size : Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ.hasMatrixSize_sub_one_of_stableProducts Γ bot_le h_head h_head (hM := by simp) (hS := by simp)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z hy) h_near_p h_near_q h_unit
  -- In the gauge of scale `1` every size means integral.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • (x.val.val - 1)) := fun i k ↦ by
    have h_entry : (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ Γ.ofSize (99 * 𝔰.n) := h_size i k
    simpa [Γ] using h_entry
  obtain ⟨h_gram : IsUnimodular integers T.splitGram, -, hg : F.levelUnit.val ∈ integers, -⟩ :=
    h.integral_data
  exact hx (h_gram.mem_unitaryLevel hg h_int)

/-- Let `F` be a large lattice datum with congruence group K(g) = `F.congruenceSubgroup`, and let
`Z` be a group with K(g) ≤ `Z` ≤ K. Let `e` bound `P.modulus c` for every unit `c` of `A` in
`integers` whose inverse is not in `integers`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Then the majorant
`F.formMajorant 0 1 1 Z.besselVector` has integral at most
`min 1 e ^ r · Z.massRatio · 2 ^ (10⁹ 𝔰.n⁴)` outside K(g). -/
theorem setLIntegral_compl_congruenceSubgroup_le_pow {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {e : ℝ≥0∞}
    (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e) {r : ℕ}
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * 2 ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  -- Sum over the shells in the gauge of scale `1`, where `Γ.loss = 2`. Outside K(g) there is a
  -- vector of depth at least `e⁻¹`, which gives the gain `e ^ F.volumeExponent`.
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  let f : T.G → ℝ≥0∞ :=
    (F.congruenceSubgroup : Set T.G)ᶜ.indicator (F.formMajorant 0 1 1 Z.besselVector)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have h_gain (_ : e < 1) (x : T.G) (hx : x ∈ F.positions) :
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 Z.besselVector x := by
    by_cases hx_level : x ∈ F.congruenceSubgroup
    · simp [f, hx_level]
    · simpa [f, hx_level] using Γ.formMajorant_zero_sq_le_of_hasDeepVector (isCut_besselVector Z)
        hx (hasDeepVector_of_notMem_congruenceSubgroup Z he hx_level)
  have h_major {x : T.G} : f x ≤ F.formMajorant 0 1 1 Z.besselVector x :=
    Set.indicator_le_self _ _ x
  have h_shell : ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * 2 ^ (10 ^ 9 * 𝔰.n ^ 4) := by
    simpa [headDensity, Γ] using lintegral_shells_le Z r bot_le hr (Γ := Γ) rfl
      h_head h_head (fun h_ne ↦ absurd rfl h_ne) h_major h_gain
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  rwa [lintegral_indicator h_meas.compl] at h_shell

/-- **Outside the congruence subgroup.** Let `F` be a large lattice datum with congruence group
K(g) = `F.congruenceSubgroup`, and let `Z` be a group with K(g) ≤ Z ≤ K, where K is the integral
unitary group. Let `Q ≥ 2` be such that every unit `c` of `A` with `c ∈ R` and `c⁻¹ ∉ R` has modulus
at most `Q⁻¹`. If `t + 2 · 10⁹ n⁴ ≤ k`, where n = `𝔰.n` and k = `𝔰.k`, then the integral of
`F.formMajorant 0 1 1 Z.besselVector` over the complement of K(g), against `F.groupMeasure`, is at
most `Q⁻¹ ^ t * Z.massRatio`. -/
theorem setLIntegral_compl_congruenceSubgroup_le {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      Q⁻¹ ^ t * Z.massRatio := by
  let N : ℕ := 10 ^ 9 * 𝔰.n ^ 4
  have h_shell : ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
      F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
        min 1 Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N :=
    setLIntegral_compl_congruenceSubgroup_le_pow Z hQ (by lia)
  -- The spare powers of `Q⁻¹ ≤ 2⁻¹` absorb `2 ^ N`.
  have h_two : Q⁻¹ * 2 ≤ 1 := by grw [hQ_two, ENNReal.inv_mul_le_one]
  calc _ ≤ Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N := by grw [h_shell, min_le_right]
    _ = Q⁻¹ ^ t * Z.massRatio * (Q⁻¹ * 2) ^ N := by
      rw [pow_add, mul_pow, mul_right_comm (Q⁻¹ ^ t), mul_assoc]
    _ ≤ Q⁻¹ ^ t * Z.massRatio := by grw [h_two, one_pow, mul_one]

/-- Let `F` be a large lattice datum with congruence group K(g) = `F.congruenceSubgroup`, where
`g = F.levelUnit`, and let `Z` be a group with K(g) ≤ `Z` ≤ K. Let `vol` be the Haar measure
`F.groupMeasure`. Let `Q ≥ 2` be such that `Q⁻¹` bounds `P.modulus c` for every unit `c` of `A` in
`integers` whose inverse is not in `integers`, and let `t + 2 · 10⁹ 𝔰.n⁴ ≤ 𝔰.k`. Then
`F.massIntegral Z = ∫_G |∫_Z extendedBesselChar g (y x y⁻¹) dy|² dx` is at most `vol(Z) vol(K(g))`
times the sum of `vol(Z)`, which comes from K(g), and the error `Q⁻¹ ^ t`, which comes from its
complement. The function `extendedBesselChar g` is `New.Floors.IntegralPlace.extendedBesselChar
F.levelUnit`. -/
theorem massIntegral_le_main_add_error {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    F.massIntegral Z ≤
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
  have h_ker : F.IsPairingKernel 0 (frameCorrelation Z.besselVector 1) 1 :=
    h.gauge.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  have h_integrand (x : T.G) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 ≤
        F.formMajorant 0 1 1 Z.besselVector x * F.unipotentMass ^ 2 := by
    rw [formMajorant_zero_eq]
    grw [(enorm_integral_extendedBesselChar_eq_enorm_mul Z).le, h_ker.enorm_partialCorrelation_le,
      mul_pow]
  have h_cancel : Z.massRatio * F.unipotentMass ^ 2 =
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
    rw [IntermediateGroup.massRatio, ENNReal.div_mul_cancel (by simp) (by simp)]
  calc F.massIntegral Z
      ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          (∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
            F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure) * F.unipotentMass ^ 2 := by
        grw [massIntegral, ← lintegral_add_compl _ h_meas,
          setLIntegral_congruenceSubgroup_integral_sq,
          setLIntegral_mono' h_meas.compl fun x _ ↦ h_integrand x]
        rw [lintegral_mul_const' _ _ (by simp)]
    _ ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          Q⁻¹ ^ t * (Z.massRatio * F.unipotentMass ^ 2) := by
        grw [setLIntegral_compl_congruenceSubgroup_le Z hQ_two hQ ht, mul_assoc]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
        rw [h_cancel]
        ring

end IntegralPlace.IsLargeLatticeData

end New.Floors

end

end GrhPort6
