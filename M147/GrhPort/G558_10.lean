module

public import GrhPort.G554_3
public import New.Spanning.Bessel.Basic
public import Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Lib.SiegelWeil.Mass
public import Lib.DiscreteSeries.Bruhat.QuadricBlocks

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Frames.Correlations
section GrhPort0

/-!
# The scale, near points and partial correlations

The structure `New.Floors.Gauge` collects the few facts about a place that the estimates use. A
correlation is a kernel on pairs of points with a character law; integrating it over the floors from
`l` on gives the partial correlations. The letters G^(l), R^(l), U_(<l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge`, `New.Floors.Gauge.positionsOfSize`: a scale with its constant Λ =
  `Γ.loss`, and the close positions.
* `New.Floors.PlaceData.IsPairingKernel`, `New.Floors.PlaceData.partialCorrelation`: kernels and
  partial correlations.
* `New.Floors.PlaceData.weightedSquare`, `New.Floors.PlaceData.weightedSquareIntegral`: the second
  moments of one frame.
* `New.Floors.Gauge.isBalanced_of_isNear`: near points are balanced.

Notions from other files:
* `New.Floors.PlaceData`: the data of a place, among them the level M = `F.levelUnit`, the compact
  set K = `F.boxSet` of the unitary group G = `T.G`, and the set `F.positions` of the elements by
  which the second point of a pair differs from the first.
* `New.Floors.PlaceData.IsNear`: g is near at j if R^(j) g meets K, for R^(j) =
  `partialUnitriangularGroup j`.
* `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.quotientMeasureFrom`: the measure of
  floor l on G^(l) = `floorGroup l`, and the convolution of the measures of the floors from l on.
* `New.Floors.Size`: a filtration `ofSize i` of the numbers by size; a vector or a matrix has size i
  if all its entries have.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open Matrix MeasureTheory Measure BesselIndex ENNReal Fintype FloorGroups Place TraceOne Function
  Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔰 : Shape} {T : 𝔰.Form A} {m : ℕ}
  [IsHermitianUnit T.splitGram] (F : PlaceData ι T m)

namespace PlaceData

variable (j : ℕ) (k : T.G → T.G → ℂ) (w x g y : T.G) (K : ℝ≥0∞)

/-- For every g, the integral of c(σ g) for the measure of floor j, over the σ with σ g near at
j + 1 (`IsNear`), is at most the bound `K` (a number, not the compact set `F.boxSet`). -/
def FloorMassLe (c : T.G → ℝ≥0∞) : Prop :=
  ∀ g : T.G,
    ∫⁻ σ : T.G in {σ : T.G | F.IsNear (j + 1) (σ * g)}, c (σ * g) ∂F.floorMeasure j ≤ K

/-- The correlation from floor j on: the integral of k(x g, x y) in x for `F.quotientMeasureFrom j`,
the measure on G that represents the quotient (U ∩ G^(j)) ∖ G^(j), where U = `besselU`. -/
def partialCorrelation : ℂ := ∫ x : T.G, k (x * g) (x * y) ∂F.quotientMeasureFrom j

/-- The rules for a kernel k on G × G and an element w that commutes with G^(j). They hold for the
correlation k(g, y) = ⟪W g, W (w y)⟫ of a Bessel function W. -/
structure IsPairingKernel : Prop where
  /-- The kernel is jointly measurable. -/
  measurable : Measurable ↿k
  /-- For n, n' in U_(<l) = `unipotentBelow l`, putting n before g and n' before y multiplies the
  correlation from floor l + 1 on by ψ((σ₀(w n' w⁻¹) - σ₀(n)) / M), where σ₀ = `simpleRootSum`, ψ is
  the additive character of the place and M = `F.levelUnit` is the level. -/
  equivariance : ∀ {l : ℕ} {n n' : T.G}, n ∈ unipotentBelow l → n' ∈ unipotentBelow l → ∀ g y : T.G,
    F.partialCorrelation (l + 1) k (n * g) (n' * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (w * n' * w⁻¹) - simpleRootSum n)) *
        F.partialCorrelation (l + 1) k g y
  /-- The element w commutes with G^(j). -/
  conj_eq_self : ∀ s ∈ floorGroup j, w * s * w⁻¹ = s
  /-- The integral of |k(x g, x y)| over the floors from l on has a finite bound that does not
  depend on g and y. -/
  exists_lintegral_le (l : ℕ) :
    ∃ c < ∞, ∀ g y : T.G, ∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c
  /-- If the correlation of g and y from floor l on is not zero, then g is near at l. -/
  isNear_of_partialCorrelation_ne_zero : ∀ {l : ℕ} {g y : T.G},
    F.partialCorrelation l k g y ≠ 0 → F.IsNear l g

/-- The function of z that is the inverse of the weight `F.depthWeight j z x` of length j at the
points z and z x if z is near at j, and 0 elsewhere. -/
def invDepthWeight : T.G → ℝ≥0∞ :=
  {z : T.G | F.IsNear j z}.indicator fun z : T.G ↦ (F.depthWeight j z x)⁻¹

/-- The integral over the σ in floor j of the modulus of the correlation of σ g and σ y from floor
j + 1 on. -/
def pivotL1Norm : ℝ≥0∞ :=
  ∫⁻ σ : T.G, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

/-- The weight of length j times the squared modulus of the correlation from floor j + 1 on, both
taken at the points g and g x. -/
abbrev weightedSquare : ℝ≥0∞ := F.depthWeight j g x * ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ ^
  2

/-- The function b_j(g) = ∫ (a_j + b_{j+1})(σ g) dθ_j(σ) for j < n = `𝔰.n`, and 0 for j ≥ n, where
a_j is `New.Floors.PlaceData.weightedSquare` at the position x and θ_j = `F.floorMeasure j`. -/
def weightedSquareSum (x : T.G) (j : ℕ) (g : T.G) : ℝ≥0∞ :=
  if j < 𝔰.n then
    ∫⁻ σ : T.G,
      F.weightedSquare j k x (σ * g) + weightedSquareSum x (j + 1) (σ * g) ∂F.floorMeasure j
  else
    0

/-- The integral of `F.weightedSquareSum k x j`, the sum of the weighted squared correlations from
floor j on, over the floors below j. -/
def weightedSquareIntegral : ℝ≥0∞ := ∫⁻ g : T.G,
  F.weightedSquareSum k x j g ∂descConv F.floorMeasure 0 j

end PlaceData

/-- The data through which a gauge is used at either kind of place, for the data F: sizes of numbers
for one scale element, together with a number Λ = `loss` whose powers bound moduli and volumes, also
those of the products with close pairs. It is not the length itself: lengths at a point are bounded
by `New.Floors.Size.LengthLeAt`, and at a real place the length is `lengthAt`. The last two fields
are the facts that are proved separately at a real place and at the finite places. -/
structure Gauge extends Size T where
  /-- The constant Λ of the scale: losses are its powers. -/
  loss : ℝ≥0∞
  /-- The set of numbers of size j is compact. -/
  isCompact_ofSize (j : ℕ) : IsCompact (ofSize j)
  /-- Λ is at least 2. -/
  two_le_loss : 2 ≤ loss
  /-- Λ is finite. -/
  loss_ne_top : loss ≠ ∞
  /-- The number m of further hyperbolic pairs is at most 9 n. -/
  pairs_le : m ≤ 9 * 𝔰.n
  /-- The constant `P.kernelBound` in Plancherel's formula is at least 1. -/
  one_le_kernelBound : 1 ≤ P.kernelBound
  /-- The level M has size 1. -/
  levelUnit_mem_ofSize : (F.levelUnit : A) ∈ ofSize 1
  /-- The basis has size 1. -/
  hasMatrixSize_basisMatrix : toSize.HasMatrixSize 1 F.basisMatrix
  /-- The element of trace one, divided by the skew unit, has size 1. -/
  traceOne_div_mem_ofSize : element * skewUnit⁻¹.val ∈ ofSize 1
  /-- The elements of K = `F.boxSet` have size 1. -/
  hasMatrixSize_boxSet ⦃x : T.G⦄ : x ∈ F.boxSet → toSize.HasMatrixSize 1 x.val.val
  /-- For a close pair (ω₁, ω₂), the vectors ω₁ and (ω₁ - ω₂) / M have size 1. -/
  mem_vecsOfSize_of_mem_closePairs ⦃ω₁ ω₂ : 𝔰.BesselIndex → A⦄ : (ω₁, ω₂) ∈ F.closePairs →
    ω₁ ∈ toSize.vecsOfSize 1 ∧ F.levelUnit⁻¹.val • (ω₁ - ω₂) ∈ toSize.vecsOfSize 1
  /-- If 1 / M has size 1, some unit c with inverse of size i + 2 turns any two vectors of size i
  into a close pair. -/
  exists_unit_smul_mem_closePairs (i : ℕ) : F.levelUnit⁻¹.val ∈ ofSize 1 →
    ∃ c : Aˣ, c⁻¹.val ∈ ofSize (i + 2) ∧
      ∀ ω₁ ∈ toSize.vecsOfSize i, ∀ ω₂ ∈ toSize.vecsOfSize i,
        (c.val • ω₁, c.val • ω₂) ∈ F.closePairs
  /-- An invertible number of size j has modulus at most Λ^j. -/
  modulus_le (j : ℕ) (u : Aˣ) : (u : A) ∈ ofSize j → P.modulus u ≤ loss ^ j
  /-- The numbers of size j have volume at most Λ^(j+1). -/
  volume_ofSize_le (j : ℕ) : volume (ofSize j) ≤ loss ^ (j + 1)
  /-- There is room for two blocks among the orthonormal basis vectors. -/
  two_mul_blockRank_le : 2 * F.blockRank ≤ card ι
  /-- The quadrics of a block, of rank p = `F.blockRank`. The volume of A^p disintegrates along the
  standard form into an s-finite kernel, each measure of which gives mass at most Λ^(p (j+1)) to
  the vectors of size j. -/
  exists_blockKernel : ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
      ∀ (β : skewAdjoint A) (j : ℕ), l β (toSize.vecsOfSize j) ≤ loss ^ (F.blockRank * (j + 1))
  /-- Common vectors. For g in K, a position z and ϱ linear forms on X' = `F.FreeIndex → A` (the
  rows of v), let W = `F.commonVectors g z v` be the set of vectors killed by the forms and short
  (`IsShortFrom`) from g and g z. Some φ controls the products ⟨u, ω⟩ with ω ∈ W, in the sense of
  `IsCommonBound`. -/
  exists_commonBound : ∀ g ∈ F.boxSet, ∀ z ∈ F.positions, ∀ v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A,
      ∃ φ : (F.FreeIndex → A) → ℝ≥0∞, F.IsCommonBound toSize loss (F.commonVectors g z v) φ

/-- The constant Λ of a gauge is at least 1. -/
@[simp]
lemma Gauge.one_le_loss (Γ : Gauge F) : 1 ≤ Γ.loss := one_le_two.trans Γ.two_le_loss

/-- Let `y` and `γ⁻¹ y` be near at `l`: elements of `partialUnitriangularGroup l` move them into the
compact set `F.boxSet` of the place datum `F`. Then the leading minors of order `j ≤ l` of the
matrix `T.frameGram γ` of the products `h(e_a, γ e_b)` of the frame vectors, for the form `h` with
Gram matrix `T.splitGram`, lie in step `9 * 𝔰.n` of the filtration by size of every gauge `Γ`. -/
theorem Gauge.leadingMinor_mem_ofSize_of_isNear {F : PlaceData ι T m} (Γ : Gauge F) {l : ℕ}
    {γ y : T.G} (hy : F.IsNear l y) (hγy : F.IsNear l (γ⁻¹ * y))
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram γ.val.val) j ∈ Γ.ofSize (9 * 𝔰.n) := by
  obtain ⟨ξ, hξ, hξ_box⟩ : ∃ ξ ∈ partialUnitriangularGroup l, ξ * y ∈ F.boxSet := hy
  obtain ⟨ξ', hξ', hξ'_box⟩ : ∃ ξ' ∈ partialUnitriangularGroup l, ξ' * (γ⁻¹ * y) ∈ F.boxSet := hγy
  exact Size.leadingMinor_mem_ofSize hξ hξ' (Γ.hasMatrixSize_boxSet hξ_box)
    (Γ.hasMatrixSize_boxSet hξ'_box) hj

/-- The close positions of a gauge Γ for the place datum F: the positions z ∈ `F.positions` for
which the matrix (z - 1) / M has size 1, where M = `F.levelUnit` is the level. -/
def Gauge.positionsOfSize (Γ : Gauge F) : Set T.G :=
  {z ∈ F.positions | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))}

end LevelGauge

end New.Floors

end

section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

namespace PlaceData

/-- Being near at j (some element of R^(j) = `partialUnitriangularGroup j` moves the point into
`F.boxSet`) does not change under left multiplication by an element ξ of R^(j). -/
@[simp]
lemma isNear_mul_iff (hξ : ξ ∈ partialUnitriangularGroup j) :
    F.IsNear j (ξ * g) ↔ F.IsNear j g := by
  constructor
  · rintro ⟨η, hη, h_box⟩
    refine ⟨η * ξ, mul_mem hη hξ, ?_⟩
    rwa [mul_assoc]
  · rintro ⟨η, hη, h_box⟩
    refine ⟨η * ξ⁻¹, mul_mem hη (inv_mem hξ), ?_⟩
    rwa [mul_assoc, inv_mul_cancel_left]

/-- If g is near at i (an element of `partialUnitriangularGroup i` moves it into `F.boxSet`), it is
near at every j ≤ i, since these groups decrease with i. -/
lemma IsNear.anti (h_near : F.IsNear i g) (hji : j ≤ i) : F.IsNear j g := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup i, ξ * g ∈ F.boxSet := h_near
  exact ⟨ξ, partialUnitriangularGroup_anti hji hξ, h_box⟩

/-- If x lies in G^(j) = `floorGroup j` and x g is near at some i ≥ j (an element of
`partialUnitriangularGroup i` moves it into `F.boxSet`), then g is near at j. -/
lemma IsNear.of_floorGroup_mul (h_near : F.IsNear i (x * g)) (hx : x ∈ floorGroup j)
    (hji : j ≤ i := by first | rfl | lia) :
    F.IsNear j g :=
  (isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hx)).mp (h_near.anti hji)

open Pointwise in
/-- The set of points of the unitary group that are near at `j` for the place datum `F` (some
element of `partialUnitriangularGroup j` moves them into the compact set `F.boxSet`) is
measurable. -/
lemma measurableSet_isNear : MeasurableSet {g : T.G | F.IsNear j g} := by
  -- It is the product of the closed subgroup `partialUnitriangularGroup j` with the compact box, so
  -- closed.
  have h_closed : IsClosed (T.partialUnitriangularGroup j : Set T.G) :=
    isClosed_of_entries_eq_one (H := partialUnitriangularGroup j) .rfl
  have h_box : IsCompact F.boxSet := F.isCompact_boxSet_and_measurableSet_positions.1
  have h_eq : (T.partialUnitriangularGroup j : Set T.G) * F.boxSet = {g : T.G | F.IsNear j g} := by
    ext g
    constructor
    · rintro ⟨ξ, hξ, x, hx, rfl⟩
      refine ⟨ξ⁻¹, inv_mem hξ, ?_⟩
      rwa [inv_mul_cancel_left]
    · rintro ⟨ξ, hξ, hξ_box⟩
      exact ⟨ξ⁻¹, inv_mem hξ, ξ * g, hξ_box, inv_mul_cancel_left ξ g⟩
  rw [← h_eq]
  exact (h_closed.mul_right_of_isCompact h_box).measurableSet

/-- Suppose that on each floor a < n the σ with σ g near at a + 1 (`IsNear`) have mass at most V for
`F.floorMeasure a`, whatever g is. Then for every c the g with g c near at ϱ + 2 have mass at most
V^(n-l) for the measure `F.quotientMeasureFrom l` of the floors from l on. Here n = `𝔰.n` = ϱ + 1,
and ϱ is the number of hyperbolic pairs of the shape `𝔰`. -/
lemma quotientMeasureFrom_isNear_le {V : ℝ≥0∞} (hV : ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1) (l : ℕ)
    (c : T.G) :
    F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} ≤ V ^ (𝔰.n - l) := by
  -- Induction on the number of floors: peel off the lowest floor `l`, which has mass `≤ V`.
  induction hi : 𝔰.n - l generalizing l c with
  | zero =>
    -- only `F.measureH` is left, where the mass is at most 1, or `F.quotientMeasureFrom l` is a
    -- unit mass
    obtain rfl | hl : l = 𝔰.ϱ + 1 ∨ 𝔰.ϱ + 2 - l = 0 := by lia
    · simp [descConv, IsNear, measureH_setOf_mul_mem_boxSet_le_one, -Subtype.exists]
    · simp [hl, descConv, indicator_apply_le']
  | succ i ih =>
    have hl : l < 𝔰.n := by lia
    have h_meas : MeasurableSet {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} :=
      measurable_mul_const c measurableSet_isNear
    let mass (σ : T.G) : ℝ≥0∞ :=
      F.quotientMeasureFrom (l + 1) {x : T.G | F.IsNear (𝔰.ϱ + 2) (x * (σ * c))}
    let N : Set T.G := {σ : T.G | F.IsNear (l + 1) (σ * c)}
    have h_floor : F.floorMeasure l N ≤ V := by simpa [Set.univ_inter, N] using hV ⟨l, hl⟩ c
    -- if `σ * c` is not near at `l + 1`, no point `x * σ * c` with `x` on the higher floors is near
    have h_support : support mass ⊆ N := by
      have h_ae : ∀ᵐ x : T.G ∂F.quotientMeasureFrom (l + 1), x ∈ floorGroup (l + 1) :=
        ae_descConv_mem ae_floorMeasure_mem
      refine support_subset_iff'.2 fun σ hσ ↦ measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h_ae] with x hx_floor hx
      exact hσ (IsNear.of_floorGroup_mul hx hx_floor)
    calc F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)}
      _ = ∫⁻ σ : T.G, mass σ ∂F.floorMeasure l := by
        rw [quotientMeasureFrom_eq_succ_mconv, mconv_apply_eq_lintegral h_meas]
        simp only [mass, mem_ofPred_eq, mul_assoc]
      _ = ∫⁻ σ : T.G in N, mass σ ∂F.floorMeasure l :=
        (setLIntegral_eq_of_support_subset h_support).symm
      _ ≤ ∫⁻ _ : T.G in N, V ^ i ∂F.floorMeasure l :=
        lintegral_mono fun σ ↦ ih (l + 1) (σ * c) (by lia)
      _ ≤ V ^ (i + 1) := by grw [setLIntegral_const, h_floor, pow_succ]

end PlaceData

/-- Coordinates of a Heisenberg element. Let n = `heisenbergElem a t` have the parameters
t = (ω, β) on floor a, so that (n - 1) e*_a = ω + (β - τ ⟨ω, ω⟩) e_a, where τ = `element` has trace
one and ω is extended by zero. If v differs from (n - 1) e*_a only in the coordinates e_b, b < a
(`CongrBelow`), and v / u has size i, then ω / u and (β - τ ⟨ω, ω⟩) / u have size i. -/
lemma Size.mem_vecsOfSize_of_congrBelow_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A} {v : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a
      (((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1) v)
    (h_short : u⁻¹.val • v ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by
  set ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1 with hω
  have hω_low (k : 𝔰.BesselIndex) (hk : floorOf k ≤ a) : ω k = 0 := by
    simp [hω, inclMatrix_val_mulVec, hk.not_gt]
  have h_column : ((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1 =
      ω + (t.2.val - element * star ω ⬝ᵥ T.splitGram *ᵥ ω) • Pi.single (inl a) 1 := by
    rw [sub_mulVec, one_mulVec, heisenbergElem_mulVec, ← hω]
    simp [splitGram_col, hω_low, add_assoc]
  rw [h_column] at h_congr
  have h_inl : v (inl a) = t.2.val - element * star ω ⬝ᵥ T.splitGram *ᵥ ω := by
    simp [h_congr (inl a) le_rfl, hω_low]
  refine ⟨fun k ↦ ?_, by simpa [h_inl] using h_short (inl a)⟩
  by_cases hk : floorOf k ≤ a
  · simp [hω_low k hk, S.zero_one_mem_ofSize]
  · have h_ne : k ≠ inl a := fun h ↦ hk (by simp [h])
    have h_level : a ≤ BesselIndex.level k := by grind [floorOf_level_cases k]
    have hv : v k = ω k := by simp [h_congr k h_level, h_ne]
    simpa [hv] using h_short k

omit [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- The vector e*_a is orthogonal to the e_b with b < a. -/
lemma isOrthogonalBelow_single_eStar (a : Fin 𝔰.ϱ) :
    IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) :=
  fun b hb ↦ Pi.single_eq_of_ne (by grind) 1

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- For n in G^(a) = `floorGroup a` and ν in U_(<a) = `unipotentBelow a`, the vector (ν n - 1) e*_a
differs from (n - 1) e*_a only in the coordinates e_b, b < a. -/
lemma congrBelow_sub_one_mulVec {n ν : T.G} (hn : n ∈ floorGroup a) (hν : ν ∈ unipotentBelow a) :
    CongrBelow a ((n.val.val - 1) *ᵥ Pi.single (eStar a) 1)
      (((ν * n).val.val - 1) *ᵥ Pi.single (eStar a) 1) := by
  have h_orth : IsOrthogonalBelow a (n.val.val *ᵥ Pi.single (eStar a) (1 : A)) :=
    (isOrthogonalBelow_single_eStar a).mulVec (mem_partialUnitriangularGroup_of_mem_floorGroup hn)
      le_rfl
  intro k hk
  have h_fix : ((ν * n).val.val *ᵥ Pi.single (eStar a) (1 : A)) k =
      (n.val.val *ᵥ Pi.single (eStar a) (1 : A)) k := by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
    exact h_orth.congrBelow_mulVec hν k hk
  rw [sub_mulVec, sub_mulVec, Pi.sub_apply, Pi.sub_apply, h_fix]

/-- Let the Heisenberg element n = `heisenbergElem a t` have the parameters t = (ω, β) on floor a,
with ω extended by zero, and let τ = `element`. If (ν n - 1) e*_a / u has size i for some ν in
U_(<a) = `T.unipotentBelow a`, then ω / u and (β - τ ⟨ω, ω⟩) / u have size i. -/
lemma Size.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A}
    (h_column : ∃ ν ∈ T.unipotentBelow a, u⁻¹.val • (fun k : 𝔰.BesselIndex ↦
      ((ν * heisenbergElem a t).val.val - 1) k (eStar a)) ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by
  obtain ⟨ν, hν, h_short⟩ := h_column
  have h_floor : heisenbergElem (T := T) a t ∈ floorGroup a :=
    (heisenbergElem_mem_floorUnipotent a t).1
  refine mem_vecsOfSize_of_congrBelow_heisenbergElem (congrBelow_sub_one_mulVec h_floor hν) ?_
  rwa [mulVec_single_one]

namespace Gauge

/-- The set of vectors all of whose entries have size `j` for the gauge `Γ` is measurable. -/
lemma measurableSet_vecsOfSize {n : Type} [Fintype n] : MeasurableSet (Γ.vecsOfSize (n := n) j) :=
  .univ_pi' fun _ ↦ (Γ.isCompact_ofSize j).measurableSet

/-- If the isometry g is near at j for the place datum `F`, each vector e_a (`a : Fin 𝔰.ϱ`) with
a < j is balanced at g for the gauge `Γ` of `F` with exponent 5: some lift of e_a and some dual of
e_a are moved by g⁻¹ to vectors of size 5. -/
lemma isBalanced_of_isNear (h_near : F.IsNear j g) (ha : a < j) : Γ.IsBalanced g a 5 := by
  -- If `ξ g` lies in the box, take the lift `ξ⁻¹ e_a` and the dual `ξ⁻¹ e*_a`; read at `g`, they
  -- are columns of `(ξ g)⁻¹`.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  have h_size : Γ.HasMatrixSize 5 (ξ * g)⁻¹.val.val := (Γ.hasMatrixSize_boxSet h_box).inv
  have h_col (k : 𝔰.BesselIndex) : Γ.LengthLeAt g 5 (ξ⁻¹.val.val *ᵥ Pi.single k 1) := by
    intro i
    rw [mulVec_mulVec]
    simpa using h_size i k
  have h_orth : IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) :=
    isOrthogonalBelow_single_eStar a
  have h_lift : CongrBelow a (Pi.single (inl a) 1) (ξ⁻¹.val.val *ᵥ Pi.single (inl a) 1) := by
    intro k hk
    simpa [Matrix.one_apply, Pi.single_apply] using
      mem_partialUnitriangularGroup.1 (inv_mem hξ) k (inl a) hk (.inl ⟨ha, ha⟩)
  have h_dual : (ξ⁻¹.val.val *ᵥ Pi.single (eStar a) (1 : A)) (eStar a) = 1 := by
    simpa using partialUnitriangularGroup_mulVec_eStar (inv_mem hξ) ha h_orth
  exact ⟨⟨_, h_lift, h_col (inl a)⟩, _, h_orth.mulVec (inv_mem hξ) ha.le, h_dual, h_col (eStar a)⟩

/-- Coordinates of a frame vector. Let g have size i for the gauge `Γ` of the place datum `F`, let σ
lie in G^(b) = `floorGroup b`, and let σ g be near at b + 1. Then `orbitPoint b σ`, the image under
σ⁻¹ of the frame vector number b, has size i + 6. Size i means that all entries lie in
`Γ.ofSize i`. -/
lemma orbitPoint_mem_vecsOfSize (hσ : σ ∈ floorGroup b) (hg : Γ.HasMatrixSize i g.val.val)
    (h_near : F.IsNear (b + 1) (σ * g)) : orbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup (b + 1), ξ * (σ * g) ∈ F.boxSet := h_near
  intro k
  -- The vector is cut from a column of `σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹`, of size `i + 5 + 1`.
  have h_size : Γ.HasMatrixSize (i + 6) (σ⁻¹ * ξ⁻¹).val.val := by
    have h_eq : σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹ := by group
    rw [h_eq, Subgroup.coe_mul, Units.val_mul]
    exact hg.mul (Γ.hasMatrixSize_boxSet h_box).inv
  have h_col : orbitPoint b σ k =
      if floorOf k < b then 0 else (σ⁻¹ * ξ⁻¹).val.val k (𝔰.besselFrame b) := by
    rw [orbitPoint, mulVec_single_one]
    exact floorGroup_apply_besselFrame (inv_mem hσ) (inv_mem hξ) k
  rw [h_col]
  split_ifs
  · simp [zero_one_mem_ofSize]
  · exact h_size k (𝔰.besselFrame b)

/-- The set of close positions of the gauge `Γ` of the place datum `F`, the positions z for which
(z - 1) / M has size 1 with M = `F.levelUnit`, is measurable. -/
lemma measurableSet_positionsOfSize : MeasurableSet Γ.positionsOfSize := by
  have h_positions : MeasurableSet F.positions := F.isCompact_boxSet_and_measurableSet_positions.2
  have h_size : MeasurableSet {z : T.G | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))} :=
    (Γ.isCompact_ofSize 1).matrix.measurableSet.preimage (by fun_prop)
  exact h_positions.inter h_size

end Gauge

end New.Floors

namespace New.Floors.PlaceData

open MeasureTheory Measure ProbabilityTheory FloorGroups Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {g y : T.G} {s : T.G} {k : T.G → T.G → ℂ} {d : T.G}

namespace IsPairingKernel

/-! ### The averaged kernel -/

/-- For a pairing kernel `k`, the correlation from floor `l` on is jointly strongly measurable. -/
@[fun_prop]
lemma stronglyMeasurable_partialCorrelation (hk : F.IsPairingKernel j k d) :
    StronglyMeasurable ↿(F.partialCorrelation l k) := by
  have h_meas : Measurable ↿k := hk.measurable
  exact .integral_prod_right (by fun_prop)

/-- If `k` is a pairing kernel at floor `j`, it is one at every floor `l ≥ j`, with the same `d`. -/
lemma mono (hk : F.IsPairingKernel j k d) (h : j ≤ l) : F.IsPairingKernel l k d :=
  { hk with conj_eq_self := fun s hs ↦ hk.conj_eq_self s (floorGroup_anti h hs) }

/-- For a pairing kernel `k`, the integral over the floors from `l` on that defines
`F.partialCorrelation l k g y` converges absolutely. -/
lemma integrable_quotientMeasureFrom (hk : F.IsPairingKernel j k d) (l : ℕ) (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l) := by
  obtain ⟨c, hc, h_bound⟩ :
      ∃ c < ⊤, ∀ g y : T.G, ∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c :=
    hk.exists_lintegral_le l
  have h_meas : Measurable ↿k := hk.measurable
  exact ⟨Measurable.aestronglyMeasurable (by fun_prop), (h_bound g y).trans_lt hc⟩

/-- For a pairing kernel `k`, the function x ↦ k(x g, x y) is integrable for the convolution of the
measure of the floors from `l + 1` on with the measure of floor `l`. -/
lemma integrable_quotientMeasureFrom_mconv_floorMeasure (hk : F.IsPairingKernel j k d) (l : ℕ)
    (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
  rw [← F.quotientMeasureFrom_eq_succ_mconv]
  exact hk.integrable_quotientMeasureFrom l g y

/-- For a pairing kernel `k`, the correlation `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` from
floor `l + 1` on is integrable in σ for the measure `F.floorMeasure l` of floor `l`. -/
lemma integrable_partialCorrelation_succ (hk : F.IsPairingKernel j k d) :
    Integrable (fun σ : T.G ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y))
      (F.floorMeasure l) := by
  have h_prod : Integrable (fun p : T.G × T.G ↦ k (p.1 * p.2 * g) (p.1 * p.2 * y))
      ((F.quotientMeasureFrom (l + 1)).prod (F.floorMeasure l)) :=
    (hk.integrable_quotientMeasureFrom_mconv_floorMeasure l g y).comp_measurable measurable_mul
  simp only [partialCorrelation, ← mul_assoc]
  exact h_prod.integral_prod_right

/-- For a pairing kernel `k`, the correlation `F.partialCorrelation l k g y` from floor `l` on is
the integral of `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` in σ for the measure
`F.floorMeasure l` of floor `l`. -/
lemma partialCorrelation_eq_integral_floorMeasure (hk : F.IsPairingKernel j k d) :
    F.partialCorrelation l k g y =
      ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  -- `F.quotientMeasureFrom l` is `F.quotientMeasureFrom (l + 1)` convolved with `F.floorMeasure l`;
  -- the claim is Fubini's theorem on the product of the two.
  have h_int : Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) :=
    hk.integrable_quotientMeasureFrom_mconv_floorMeasure l g y
  calc F.partialCorrelation l k g y
    _ = ∫ x : T.G, k (x * g) (x * y) ∂(F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
      rw [partialCorrelation, F.quotientMeasureFrom_eq_succ_mconv (l := l)]
    _ = ∫ x : T.G, ∫ σ : T.G, k (x * σ * g) (x * σ * y)
          ∂F.floorMeasure l ∂F.quotientMeasureFrom (l + 1) := integral_mconv h_int
    _ = ∫ σ : T.G, ∫ x : T.G, k (x * σ * g) (x * σ * y)
          ∂F.quotientMeasureFrom (l + 1) ∂F.floorMeasure l :=
      integral_integral_swap (h_int.comp_measurable measurable_mul)
    _ = ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
      simp only [partialCorrelation, mul_assoc]

/-- For a pairing kernel `k` with element `d` at any floor `j`, the correlation
`F.partialCorrelation l k g y` from floor `l` on is an absolutely convergent integral: that of
`F.partialCorrelation (l + 1) k (σ * g) (σ * y)` over σ against θ_l = `F.floorMeasure l`. -/
lemma partialCorrelation_eq_integral_succ (hk : F.IsPairingKernel j k d) :
    Integrable (fun σ : T.G ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) ∧
    F.partialCorrelation l k g y =
      ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l :=
  ⟨hk.integrable_partialCorrelation_succ, hk.partialCorrelation_eq_integral_floorMeasure⟩

/-- For a pairing kernel `k`, the modulus of the correlation from floor `l` on is at most
`F.pivotL1Norm l k g y`, the integral over floor `l` of the modulus of the correlation from floor
`l + 1` on. -/
lemma enorm_partialCorrelation_le (hk : F.IsPairingKernel j k d) :
    ‖F.partialCorrelation l k g y‖ₑ ≤ F.pivotL1Norm l k g y := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  exact enorm_integral_le_lintegral_enorm _

/-- Let `k` satisfy `F.IsPairingKernel j k d` with `j ≤ l`. Then `F.partialCorrelation l k`, the
integral of k(x g, x y) in x for `F.quotientMeasureFrom l`, is unchanged when both arguments are
left translated by the same `s` in R^(l) ∩ G^(j). -/
lemma partialCorrelation_mul_left (hk : F.IsPairingKernel j k d) (hl : j ≤ l)
    (hs : s ∈ partialUnitriangularGroup l ⊓ floorGroup j) :
    F.partialCorrelation l k (s * g) (s * y) = F.partialCorrelation l k g y := by
  -- Descending induction on the floor `l`.
  induction h_floor : 𝔰.ϱ + 2 - l generalizing l s g y with
  | zero =>
    -- Here no averaging is left; `s` lies in `T.besselU = unipotentBelow 𝔰.n` and commutes with
    -- `d`, so the character in `hk.equivariance` is `1`.
    obtain ⟨hs_unitri, hs_floor⟩ : s ∈ partialUnitriangularGroup l ∧ s ∈ floorGroup j :=
      Subgroup.mem_inf.1 hs
    have hs_U : s ∈ T.besselU := partialUnitriangularGroup_add_two_eq_besselU.le
      (partialUnitriangularGroup_anti (by lia) hs_unitri)
    have hs_N : s ∈ unipotentBelow 𝔰.n := by rwa [unipotentBelow_eq_besselU 𝔰.ϱ.le_succ]
    have h_law : F.partialCorrelation (𝔰.n + 1) k (s * g) (s * y) = F.partialCorrelation (𝔰.n + 1) k
      g y := by
      simpa [hk.conj_eq_self s hs_floor] using hk.equivariance hs_N hs_N g y
    -- from floor `l` on, as from floor `𝔰.n + 1 = 𝔰.ϱ + 2` on, the measure is the unit mass at `1`
    simpa [partialCorrelation, descConv, h_floor] using h_law
  | succ i ih =>
    -- `F.partialCorrelation l` is the integral of `Φ`, which is invariant by induction, so by
    -- `lintegral_floorMeasure_mul_right` the translate of `Φ` by `s` has the law of `Φ`.
    let Φ (σ : T.G) : ℂ := F.partialCorrelation (l + 1) k (σ * g) (σ * y)
    have h_inv : ∀ u ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup j, ∀ σ : T.G,
      Φ (u * σ) = Φ σ := by
      intro u hu σ
      simp only [Φ, mul_assoc]
      exact ih (hl.trans l.le_succ) hu (by lia)
    have h_law : IdentDistrib (fun σ ↦ Φ (σ * s)) Φ (F.floorMeasure l) (F.floorMeasure l) := by
      refine ⟨by fun_prop, by fun_prop, ext_of_lintegral _ fun φ hφ ↦ ?_⟩
      rw [lintegral_map hφ (by fun_prop), lintegral_map hφ (by fun_prop)]
      exact lintegral_floorMeasure_mul_right (f := fun σ ↦ φ (Φ σ)) (floorGroup_anti hl)
        (fun u hu σ ↦ congrArg φ (h_inv u hu σ)) hs
    simpa [hk.partialCorrelation_eq_integral_floorMeasure (l := l), Φ, mul_assoc] using
      h_law.integral_eq

end IsPairingKernel

end New.Floors.PlaceData

end

end GrhPort0

-- New.Spanning.Frames.QuadricVolumes
section GrhPort1

/-!
# Volumes on quadrics and on sections

The equation of a quadric is solved in a block of orthonormal coordinates: the other coordinates
are free, and the points of size j of the fibres have mass bounded in terms of j. A section
⟨e_a, y⟩ = c of an isotropic cone, for a unit c, is an orbit of a Heisenberg group. The letters
G^(l), U_(<l) and Y^(l) are those of the head of `New.Spanning.Frames.Lengths`.

## Main definitions and results

* `New.Floors.Gauge.exists_isSolvedIn`: the quadric of a floor is solved in a block.
* `New.Floors.Gauge.setLIntegral_orthonormalPart_le`: integrals of functions of the orthonormal
  coordinates.
* `New.Floors.Gauge.lintegral_heisenbergMeasure_le`: integrals over a Heisenberg group.
* `New.Floors.sectionPoint`, `New.Floors.PlaceData.lintegral_floorQuadricMeasure_eq`,
  `New.Floors.Gauge.setLIntegral_sectionMeasure_le`: sections and their measures.

Notions from other files:

* `Γ.ofSize j`, `Γ.vecsOfSize j`: the numbers of size j and the vectors whose entries have size j.
  The powers of the number `Γ.loss` bound moduli |u| = `modulus u` and volumes.
* `F.floorBasis b`: a basis of V_b, the span of the basis vectors of floor at least b (a space of
  representatives of Y^(b)), made of hyperbolic pairs and orthonormal vectors indexed by ι. The
  orthonormal vectors whose index lies in the range of `F.freeIndex : F.FreeIndex → ι` span X'.
* `IsSolvedIn blk ρ S B`: the measure ρ is the volume in the coordinates off the block `blk` times
  measures in the block, each of mass at most B on the vectors with coordinates in S.
* `heisenbergElem a (ω, β)`: the element of the Heisenberg group of floor a with vector part ω and
  skew part β.
* `CongrBelow l ω ω'`: the vectors ω and ω' differ by a combination of the e_b with b < l.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {C B I : ℝ≥0∞} {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n}

namespace Gauge

/-- If the vector with coordinates x in the basis `F.floorBasis b` of V_b has size j (all its
entries do), then x has size j + 4. -/
lemma mem_vecsOfSize_of_floorBasis_mulVec {x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A}
    (h : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j) :
    x ∈ Γ.vecsOfSize (j + 4) := by
  -- Each entry of the basis is zero, one or an entry of `F.basisMatrix`, and so has size 1.
  have h_entry (k : 𝔰.BesselIndex) (i : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) :
      F.floorBasis b k i ∈ Γ.ofSize 1 := by
    rw [show F.floorBasis b k i = (F.floorBasis b).col i k from rfl, HyperbolicBasis.col_floorBasis]
    rcases i with i | (c | a) | i | c | a
    · rcases k with k | (k | k) <;>
        simp [middleVector, Γ.hasMatrixSize_basisMatrix _, zero_one_mem_ofSize]
    · rcases k with k | (k | k) <;>
        simp [middleVector, Γ.hasMatrixSize_basisMatrix _, zero_one_mem_ofSize]
    · rcases k with k | (k | k) <;> simp [Pi.single_apply, ite_mem, zero_one_mem_ofSize]
    · rcases k with k | (k | k) <;>
        simp [middleVector, Γ.hasMatrixSize_basisMatrix _, zero_one_mem_ofSize]
    · rcases k with k | (k | k) <;>
        simp [middleVector, Γ.hasMatrixSize_basisMatrix _, zero_one_mem_ofSize]
    · rcases k with k | (k | k) <;> simp [Pi.single_apply, ite_mem, zero_one_mem_ofSize]
  have h_basis : Γ.HasMatrixSize 1 (F.floorBasis b)ᴴ := fun i k ↦ by
    simpa [neg_mem_iff_and_star_mem_iff] using h_entry k i
  have h_dual : Γ.HasMatrixSize 3 ((F.floorBasis b)ᴴ * T.splitGram) :=
    h_basis.mul Γ.splitGram_and_inv_mem.1
  have h_pair : planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ x ∈
      Γ.vecsOfSize (j + 4) := by
    rw [← gram_floorBasis, ← mulVec_mulVec, show j + 4 = 3 + j + 1 by lia]
    exact h_dual.mulVec h
  -- The Gram matrix of the basis swaps the two entries of each pair and fixes the others.
  rintro (i | i | i | i)
  · fin_cases i
    · simpa [fromBlocks_mulVec, dotProduct] using h_pair (inl 1)
    · simpa [fromBlocks_mulVec, dotProduct] using h_pair (inl 0)
  · simpa [fromBlocks_mulVec] using h_pair (inr (inr (inr i)))
  · simpa [fromBlocks_mulVec] using h_pair (inr (inr (inl i)))
  · simpa [fromBlocks_mulVec] using h_pair (inr (inl i))

/-- The orthonormal basis vectors, indexed by ι, contain two blocks `blk₁`, `blk₂` of `F.blockRank`
distinct vectors each, disjoint from each other and from the basis of X', which `F.freeIndex`
indexes: the three index maps together form an injective map. -/
lemma exists_blocks (Γ : Gauge F) :
    ∃ blk₁ blk₂ : Fin F.blockRank → ι,
      Function.Injective (F.freeIndex ⊕ᵥ (blk₁ ⊕ᵥ blk₂)) := by
  have h_room : 2 * F.blockRank ≤ Fintype.card ι := Γ.two_mul_blockRank_le
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨fun i ↦ e ⟨Fintype.card ι - 2 * F.blockRank + i, by lia⟩,
    fun i ↦ e ⟨Fintype.card ι - F.blockRank + i, by lia⟩, ?_⟩
  -- The indices of X' come first and the two blocks fill the last `2 * F.blockRank` places.
  rintro (i | i | i) (k | k | k) h <;> simp [PlaceData.freeIndex, e, Fin.ext_iff] at h ⊢ <;> lia

/-- Let ρ be the volume `FloorGroups.floorVolume b` of V_b or the measure `F.floorQuadricMeasure b`
of a quadric in V_b. In the coordinates of the basis `F.floorBasis b`, ρ is solved in every block of
`F.blockRank` distinct orthonormal basis vectors. That is, the other coordinates are free, and over
each of their values the points of the block with all coordinates in `Γ.ofSize j` have mass at most
Λ^(`F.blockRank` (j+1)), where Λ = `Γ.loss` is the constant of the gauge Γ. -/
lemma exists_isSolvedIn {ρ : Measure (𝔰.BesselIndex → A)}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∃ ρ₀ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A),
      ρ = ρ₀.map (F.floorBasis b *ᵥ ·) ∧
      ∀ blk : Fin F.blockRank → ι, Function.Injective blk → ∀ j : ℕ,
        IsSolvedIn (inr ∘ inr ∘ inl ∘ blk) ρ₀ (Γ.ofSize j) (Γ.loss ^ (F.blockRank * (j + 1))) := by
  obtain rfl | rfl := hρ
  · refine ⟨volume, (F.map_floorBasis_volume b).symm, fun blk h_inj j ↦ ?_⟩
    have h_box : volume (Γ.ofSize j) ^ Fintype.card (Fin F.blockRank) ≤
        Γ.loss ^ (F.blockRank * (j + 1)) := by
      grw [volume_ofSize_le, ← pow_mul, Fintype.card_fin, mul_comm]
    exact isSolvedIn_volume
      (inr_injective.comp (inr_injective.comp (inl_injective.comp h_inj))) h_box
  · obtain ⟨l, hl_finite, hl, h_mass⟩ :
        ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
          ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
            ∀ (β : skewAdjoint A) (j : ℕ),
              l β (Γ.vecsOfSize j) ≤ Γ.loss ^ (F.blockRank * (j + 1)) := Γ.exists_blockKernel
    refine ⟨quadricMeasure (hyperbolicGram (FloorPairs b m) 1) _, rfl, fun blk h_inj j ↦ ?_⟩
    refine hl.isSolvedIn_quadricMeasure (fun β ↦ h_mass β j) ?_
      (inr_injective.comp (inl_injective.comp h_inj)) ?_ _
    · -- the Gram matrix off the first pair is hermitian
      simp [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
    · -- the vectors of the block are orthonormal and orthogonal to the other basis vectors
      rintro i (k | k | k) <;> simp [Matrix.one_apply]

/-- The volume of `Γ.ofSize j` is raised to the number of coordinates of V_b lying outside X' and
outside one block of `F.blockRank` vectors. This power, times the bound Λ^(`F.blockRank` (j+1)) for
the mass in that block, is at most Λ^(99 n (j+2)), where Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma volume_pow_mul_le :
    volume (Γ.ofSize j) ^ (Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
        Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)) *
      Γ.loss ^ (F.blockRank * (j + 1)) ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) := by
  -- There are at most `99 n` coordinates off X', and each costs at most `Λ ^ (j + 1)`.
  have h_pairs : Fintype.card (FloorPairs b m) ≤ m + 𝔰.ϱ := by
    simp [card_finset_fin_le, Fintype.card_subtype]
  have h_card : Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
      Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank) + F.blockRank ≤ 99 * 𝔰.n := by
    have h_le : m ≤ 9 * 𝔰.n := Γ.pairs_le
    simp only [Fintype.card_sum (α := Fin 2), Fintype.card_sum (α := FloorPairs b m),
      Fintype.card_sum (α := ι), Fintype.card_fin]
    lia
  set d : ℕ := Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
    Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)
  calc volume (Γ.ofSize j) ^ d * Γ.loss ^ (F.blockRank * (j + 1))
      ≤ (Γ.loss ^ (j + 1)) ^ d * Γ.loss ^ (F.blockRank * (j + 1)) := by grw [volume_ofSize_le]
    _ = Γ.loss ^ ((d + F.blockRank) * (j + 1)) := by ring
    _ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) :=
        pow_le_pow_right₀ Γ.one_le_loss (Nat.mul_le_mul h_card (by lia))

/-- Passage to coordinates in the basis `F.floorBasis b` of V_b: the integral of `Φ` over
`Γ.vecsOfSize j` against the image of `ρ` under x ↦ `F.floorBasis b *ᵥ x` is at most the integral of
`Φ (F.floorBasis b *ᵥ x)` over x in `Γ.vecsOfSize (j + 4)` against `ρ`. -/
lemma setLIntegral_map_floorBasis_le
    {ρ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A)}
    (Φ : (𝔰.BesselIndex → A) → ℝ≥0∞) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Φ v ∂ρ.map (F.floorBasis b *ᵥ ·) ≤
      ∫⁻ x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A in Γ.vecsOfSize (j + 4),
        Φ (F.floorBasis b *ᵥ x) ∂ρ := by
  simp only [← lintegral_indicator measurableSet_vecsOfSize]
  refine (lintegral_map_le _ (by fun_prop)).trans (lintegral_mono fun x ↦ ?_)
  by_cases hx : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j
  · rw [indicator_of_mem hx, indicator_of_mem (mem_vecsOfSize_of_floorBasis_mulVec hx)]
  · simp [indicator_of_notMem hx]

/-- Let ρ be the volume of V_b, the span of the basis vectors of floor at least b, or the measure
`F.floorQuadricMeasure b` of a quadric in V_b. Let Λ = `Γ.loss`, n = `𝔰.n`, and let X' be the span
of the columns of `F.orthonormalPart`. If φ is measurable and has integral at most B over the
vectors of size j + 4 of X', then φ(y_X) has ρ-integral at most Λ^(99 n (j+6)) B over the vectors y
of size j. Here y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y` is the vector of the products of the
basis vectors of X' with y. -/
lemma setLIntegral_orthonormalPart_le {ρ : Measure (𝔰.BesselIndex → A)}
    {φ : (F.FreeIndex → A) → ℝ≥0∞}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 4), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂ρ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 6)) * B := by
  -- Pairing with the basis of X' reads off coordinates. Solve in a block disjoint from X'.
  have h_cols : F.orthonormalPart =
      (F.floorBasis b).submatrix id (inr ∘ inr ∘ inl ∘ F.freeIndex) := by
    simp [← ext_iff, Matrix.mul_apply, floorBasis, inclMatrix, Matrix.one_apply]
  have h_coord (x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) :
      F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ x =
        x ∘ inr ∘ inr ∘ inl ∘ F.freeIndex :=
    calc _ = ((F.floorBasis b)ᴴ *ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ x) ∘
            inr ∘ inr ∘ inl ∘ F.freeIndex := by
          rw [h_cols]
          rfl
      _ = (planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ x) ∘
            inr ∘ inr ∘ inl ∘ F.freeIndex := by
          rw [← F.gram_floorBasis b, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = _ := by simp [funext_iff, fromBlocks_mulVec]
  obtain ⟨ρ₀, rfl, h_solved⟩ := Γ.exists_isSolvedIn hρ
  obtain ⟨_, blk, h_inj⟩ := Γ.exists_blocks
  have h_blk : Function.Injective blk := h_inj.comp (inr_injective.comp inr_injective)
  have h_disjoint : Function.Injective (F.freeIndex ⊕ᵥ blk) := by
    simpa only [elim_comp_map, Function.comp_id, elim_comp_inr] using
      h_inj.comp (map_injective.2 ⟨Function.injective_id, inr_injective⟩)
  grw [setLIntegral_map_floorBasis_le, ← Γ.volume_pow_mul_le (b := b) (j := j + 4), ← hB]
  simp only [h_coord]
  refine (h_solved blk h_blk (j + 4)).setLIntegral_le (Γ.isCompact_ofSize _).measurableSet ?_ hφ
  simpa only [Function.comp_assoc, comp_elim] using
    inr_injective.comp (inr_injective.comp (inl_injective.comp h_disjoint))

/-- Let S be a set of skew elements and u a unit such that (β - β') / u has size j + 1 for all β, β'
in S. Then S has Haar measure at most |u|^(1/2) Λ^(j+2), where |u| is the modulus of u and
Λ = `Γ.loss`. -/
lemma skewMeasure_le_of_sub_mem_ofSize {S : Set (skewAdjoint A)} (u : Aˣ)
    (h_diff : ∀ β ∈ S, ∀ β' ∈ S, u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1)) :
    skewMeasure S ≤ Place.modulus u.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (j + 2) := by
  -- For such differences `d₁, d₂` the number `(τ δ⁻¹ d₁ + d₂) / u` has size `j + 3`, where `τ` has
  -- trace one and `δ` is the skew unit. Hence the squared mass of `S` is at most `modulus u`
  -- times the volume of the numbers of size `j + 3`.
  refine skewMeasure_le_of_sub_mem u⁻¹ (C := Γ.ofSize (1 + (j + 1) + 1)) ?_ ?_
  · rintro ⟨β₁, β₂⟩ ⟨hβ₁, hβ₂⟩ ⟨β₁', β₂'⟩ ⟨hβ₁', hβ₂'⟩
    have h_eq : u⁻¹ * (element * skewUnit⁻¹.val * (β₁ - β₁').val + (β₂ - β₂').val) =
        element * skewUnit⁻¹.val * (u⁻¹ * (β₁ - β₁').val) - u⁻¹ * (β₂' - β₂).val := by
      push_cast
      ring
    rw [Prod.mk_sub_mk, h_eq]
    exact sub_mem_ofSize (Γ.mul_mem_ofSize Γ.traceOne_div_mem_ofSize (h_diff β₁ hβ₁ β₁' hβ₁'))
      (mem_ofSize_mono (h_diff β₂' hβ₂' β₂ hβ₂))
  · calc (Place.modulus u⁻¹.val)⁻¹ * volume (Γ.ofSize (1 + (j + 1) + 1))
        ≤ Place.modulus u.val * Γ.loss ^ (1 + (j + 1) + 1 + 1) := by
          grw [volume_ofSize_le]
          simp
      _ ≤ Place.modulus u.val * Γ.loss ^ ((j + 2) * 2) := by
          gcongr
          · exact Γ.one_le_loss
          · lia
      _ = (Place.modulus u.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (j + 2)) ^ 2 := by
          simp [mul_pow, ← rpow_mul_natCast, ← pow_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The integral over the skew variable in the Heisenberg group of floor a, with points
n = `heisenbergElem a (ω, β)`; a vector part such as ω is extended by zero to the floors at most a
(`inclMatrix`). Suppose that at each n with Φ(n) ≠ 0, w / u has size j for some w congruent to
(n⁻¹ - 1) e*_a modulo the e_b with b < a, and Φ(n) ≤ C Ψ(ω / u). Then for ω = u v the integral of Φ
over β is at most |u|^(1/2) `Γ.loss`^(j+2) C Ψ(v), and it vanishes unless v has size j. -/
lemma lintegral_heisenbergElem_skewMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞}
    (u : Aˣ)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        (∃ w : 𝔰.BesselIndex → A,
          CongrBelow a
            (((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) w ∧
          u⁻¹.val • w ∈ Γ.vecsOfSize j) ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) :
    ∫⁻ β : skewAdjoint A, Φ (heisenbergElem a (u.val • v, β)) ∂skewMeasure ≤
      Place.modulus u.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 2) *
        (Γ.vecsOfSize j).indicator (C * Ψ ·) (inclMatrix A Subtype.val *ᵥ v)) := by
  let S : Set (skewAdjoint A) := support fun β ↦ Φ (heisenbergElem a (u.val • v, β))
  -- On the support `S` the vector `v` has size `j`, and so has `(c - β) / u`, where `c`
  -- does not depend on `β`.
  let Q (w : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) : A :=
    element * star (inclMatrix A Subtype.val *ᵥ w) ⬝ᵥ T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ w
  let c : A := skewPart (Q (u.val • v)) - Q (-(u.val • v))
  have h_supp (β : skewAdjoint A) (hβ : β ∈ S) :
      inclMatrix A Subtype.val *ᵥ v ∈ Γ.vecsOfSize j ∧
      u⁻¹ * (c - β) ∈ Γ.ofSize j ∧
      Φ (heisenbergElem a (u.val • v, β)) ≤ C * Ψ (inclMatrix A Subtype.val *ᵥ v) := by
    obtain ⟨⟨w, h_congr, h_short⟩, h_le⟩ := hΦ (u.val • v, β) hβ
    rw [heisenbergElem_inv] at h_congr
    obtain ⟨h_vec, h_skew⟩ :
        u⁻¹.val • inclMatrix A Subtype.val *ᵥ (-(u.val • v)) ∈ Γ.vecsOfSize j ∧
        u⁻¹ * ((skewPart (Q (u.val • v)) - β).val - Q (-(u.val • v))) ∈ Γ.ofSize j :=
      mem_vecsOfSize_of_congrBelow_heisenbergElem h_congr h_short
    refine ⟨?_, ?_, ?_⟩
    · simpa [mulVec_neg, vecsOfSize, mulVec_smul, neg_mem_iff_and_star_mem_iff] using h_vec
    · rwa [sub_right_comm]
    · simpa [smul_smul, mulVec_smul] using h_le
  have h_diff (β : skewAdjoint A) (hβ : β ∈ S) (β' : skewAdjoint A) (hβ' : β' ∈ S) :
      u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1) := by
    obtain ⟨-, h_near, -⟩ := h_supp β hβ
    obtain ⟨-, h_near', -⟩ := h_supp β' hβ'
    simpa [mul_sub] using sub_mem_ofSize h_near' h_near
  grw [← setLIntegral_eq_of_support_subset .rfl, ← mul_assoc, mul_comm,
    ← skewMeasure_le_of_sub_mem_ofSize u h_diff, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun β hβ ↦ ?_
  obtain ⟨h_size, -, h_le⟩ := h_supp β hβ
  rwa [indicator_of_mem h_size]

/-- The integral over the Heisenberg group of floor a, with points n = `heisenbergElem a (ω, β)`,
where ω is extended by zero to the floors at most a (`inclMatrix`). Suppose that at each n with
Φ(n) ≠ 0, v / u has size j for some v congruent to (n⁻¹ - 1) e*_a modulo the e_b with b < a, and
Φ(n) ≤ C Ψ(ω / u). Let Ψ be measurable, with integral at most I over the vectors of size j for the
volume of V_(a+1). Then the integral of Φ for `heisenbergMeasure a` is at most C B for any
B ≥ |u|^(r + 1/2) Λ^(j+2) I. Here Λ = `Γ.loss`, r is the number of coordinates of ω, and
|u|^(r + 1/2) is `F.floorModulus a u`. -/
lemma lintegral_heisenbergMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞} (u : Aˣ)
    (hI : ∫⁻ x : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Ψ x ∂FloorGroups.floorVolume a.succ ≤ I)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        (∃ v : 𝔰.BesselIndex → A,
          CongrBelow a
            (((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
          u⁻¹.val • v ∈ Γ.vecsOfSize j) ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (hB : F.floorModulus a u * (Γ.loss ^ (j + 2) * I) ≤ B := by
      simp [floorModulus]
      ring_nf
      gcongr <;> simp)
    (hΨ : Measurable Ψ := by fun_prop) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤ C * B := by
  -- Scale the coordinates `ω` of `V_(a+1)` by `u`, and integrate first over the skew variable.
  let D : Matrix {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k}
    A := u.val • 1
  have hD : IsUnit D.det := by simp [D, IsUnit.pow]
  set r : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))
  have h_jacobian : Place.modulus D.det = Place.modulus u.val ^ r := by
    rw [det_smul, det_one, mul_one, card_subtype_succ_le_floorOf_eq, map_pow]
  let χ : (𝔰.BesselIndex → A) → ℝ≥0∞ := (Γ.vecsOfSize j).indicator (C * Ψ ·)
  have hχ : Measurable χ := .indicator (by fun_prop) measurableSet_vecsOfSize
  have h_integral : ∫⁻ v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A,
      χ (inclMatrix A Subtype.val *ᵥ v) ≤ C * I :=
    calc _ = ∫⁻ x, χ x ∂FloorGroups.floorVolume a.succ := (lintegral_map hχ (by fun_prop)).symm
      _ ≤ C * I := by grw [lintegral_indicator_le, lintegral_const_mul C hΨ, hI]
  calc ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a
      ≤ ∫⁻ ω, ∫⁻ β, Φ (heisenbergElem a (ω, β)) ∂skewMeasure := by
        rw [heisenbergMeasure, dite_eq_left a.isLt]
        grw [lintegral_map_le _ (by fun_prop), lintegral_prod_le]
    _ ≤ Place.modulus u.val ^ r * ∫⁻ v, ∫⁻ β, Φ (heisenbergElem a (D *ᵥ v, β)) ∂skewMeasure := by
        grw [lintegral_eq_mul_lintegral_map (map_mulVec_volume _ D hD) (by simp [h_jacobian])
          (by simp [h_jacobian]), lintegral_map_le _ (by fun_prop), h_jacobian]
    _ ≤ Place.modulus u.val ^ r * ∫⁻ v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A,
          Place.modulus u.val ^ (2⁻¹ : ℝ) *
            (Γ.loss ^ (j + 2) * χ (inclMatrix A Subtype.val *ᵥ v)) := by
        gcongr with v
        simpa [D, smul_mulVec] using lintegral_heisenbergElem_skewMeasure_le u hΦ v
    _ ≤ F.floorModulus a u * (Γ.loss ^ (j + 2) * (C * I)) := by
        grw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp [loss_ne_top]),
          h_integral, floorModulus, mul_assoc]
    _ ≤ C * B := by grw [← hB, mul_left_comm C, mul_left_comm C]

end Gauge

/-! ### Sections of the isotropic cones -/

/-- The vector c n⁻¹ e*_a. For n in the Heisenberg group of floor a it is a point of the section
⟨e_a, y⟩ = c of the isotropic cone of Y^(a). -/
noncomputable def sectionPoint (a : Fin 𝔰.ϱ) (c : A) (n : T.G) : 𝔰.BesselIndex → A :=
  c • n⁻¹.val.val *ᵥ Pi.single (eStar a) 1

/-- The measure dy / dc = |c|^r dn of the section ⟨e_a, y⟩ = c, where r is the rank of Y^(a+1),
|c| = `modulus c`, and dn is `heisenbergMeasure a` carried over by `sectionPoint a c`. -/
noncomputable def sectionMeasure (T : 𝔰.Form A) [IsHermitianUnit T.splitGram] (a : Fin 𝔰.ϱ)
    (c : A) : Measure (𝔰.BesselIndex → A) :=
  modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) •
    (heisenbergMeasure a).map (sectionPoint (T := T) a c)

omit [IsHermitianUnit T.splitGram] in
@[fun_prop]
lemma measurable_sectionPoint (c : A) : Measurable (sectionPoint (T := T) a c) := by
  unfold sectionPoint
  fun_prop

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let w = `floorWeyl a c` be the Weyl element of floor a that sends e_a to c e*_a, for a unit c.
Then the point (w⁻¹ n)⁻¹ e_a of the orbit of e_a is c n⁻¹ e*_a = `sectionPoint a c n`. -/
lemma orbitPoint_floorWeyl_inv_mul (c : Aˣ) (n : T.G) :
    orbitPoint a.castSucc ((floorWeyl a c.val)⁻¹ * n) = sectionPoint a c.val n := by
  have h_weyl : (floorWeyl a c.val : T.G).val.val *ᵥ Pi.single (inl a) 1 =
      c.val • Pi.single (eStar a) 1 := by
    ext k
    simp [floorWeyl, weylOn, BesselIndex.level, Pi.single_apply]
  simp [orbitPoint, sectionPoint, ← mulVec_mulVec, -mulVec_single, h_weyl, mulVec_smul]

/-- The measure `F.floorQuadricMeasure a.castSucc` of the isotropic cone of Y^(a) is dc times the
measures `sectionMeasure T a c` of its sections ⟨e_a, y⟩ = c, where the product is that of the form
`T` over `A` and e_a is the a-th isotropic basis vector. -/
lemma PlaceData.lintegral_floorQuadricMeasure_eq {f : (𝔰.BesselIndex → A) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y : 𝔰.BesselIndex → A, f y ∂F.floorQuadricMeasure a.castSucc =
      ∫⁻ c : A, ∫⁻ y : 𝔰.BesselIndex → A, f y ∂sectionMeasure T a c := by
  -- The measure of the cone is the image under `orbitPoint` of the floor measure, which is the
  -- Weyl law convolved with the Heisenberg measure.
  have h_floor : F.floorMeasure a.castSucc = weylLaw a ∗ₘ heisenbergMeasure a := by
    simp [floorMeasure]
  rw [← (measurePreserving_orbitPoint (F := F) a.castSucc).lintegral_comp hf, h_floor,
    lintegral_mconv (by fun_prop), weylLaw, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  -- Almost every `c` is a unit, and for a unit the inner integrals agree.
  refine lintegral_congr_ae (ae_isUnit.mono ?_)
  rintro _ ⟨c, rfl⟩
  simp only [sectionMeasure, lintegral_smul_measure, lintegral_map hf (measurable_sectionPoint _),
    ← orbitPoint_floorWeyl_inv_mul, Pi.mul_apply, smul_eq_mul]

/-- The coordinates of a point of a section: for the Heisenberg element n = `heisenbergElem a t`
with t = (ω, β), the point c n⁻¹ e*_a is c (e*_a - ω) plus a multiple of c e_a. Here ω is extended
by zero to the floors at most a. -/
lemma exists_sectionPoint_heisenbergElem_eq (c : A)
    (t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A) :
    ∃ μ : A, sectionPoint a c (heisenbergElem (T := T) a t) =
      c • (Pi.single (eStar a) 1 - inclMatrix A Subtype.val *ᵥ t.1 + μ • Pi.single (inl a) 1) := by
  rw [sectionPoint, heisenbergElem_inv, heisenbergElem_mulVec, Pi.single_eq_same, one_smul,
    mulVec_neg, ← sub_eq_add_neg]
  exact ⟨_, rfl⟩

section

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram]

/-- If n fixes the basis vectors of floor below a, the coordinates of floor below a of the vector
c n⁻¹ e*_a = `sectionPoint a c n` vanish. -/
lemma sectionPoint_apply_eq_zero_of_floorOf_lt {c : A} {n : T.G} {k : 𝔰.BesselIndex}
    (hn : n ∈ floorGroup a) (hk : floorOf k < a) : sectionPoint a c n k = 0 := by
  have h_ne : k ≠ eStar a := fun h ↦ by simp [h] at hk
  have h_entry : n⁻¹.val.val k (eStar a) = 0 := by
    rw [apply_eq_one_apply_of_mem_floorGroup (inv_mem hn) k _ (.inl ⟨hk, hk.trans a.isLt⟩),
      one_apply_ne h_ne]
  rw [sectionPoint, mulVec_single_one, Pi.smul_apply, col_apply, h_entry, smul_zero]

/-- Let the isometry n of the form `T` fix the basis vectors of floor below a (`floorGroup a`), and
let z be congruent to the point c n⁻¹ e*_a = `sectionPoint a c n` modulo the e_b with b < a
(`CongrBelow a`). If all entries of z have size j for the scale `S` (`S.vecsOfSize j`), then so
have those of the point, whose coordinates of floor below a vanish. -/
lemma Size.sectionPoint_mem_vecsOfSize {S : Size T} {c : A} {n : T.G} {z : 𝔰.BesselIndex → A}
    (hn : n ∈ floorGroup a) (hz : CongrBelow a (sectionPoint a c n) z)
    (h_size : z ∈ S.vecsOfSize j) : sectionPoint a c n ∈ S.vecsOfSize j := by
  intro k
  by_cases hk : a.val ≤ BesselIndex.level k
  · rw [← hz k hk]
    exact h_size k
  · have h_floor : floorOf k < a := by grind [floorOf_level_cases k]
    simp [sectionPoint_apply_eq_zero_of_floorOf_lt hn h_floor, S.zero_one_mem_ofSize]

open BesselIndex in
/-- Let p be a sequence of units and a < l. The Weyl element w_p = `weylElem l p` sends e_a to
p_a e*_a, so the coordinate of w_p v at e*_a (index `eStar a`) is p_a times the coordinate of v at
e_a (index `inl a`). -/
lemma weylElem_mulVec_eStar {l : ℕ} (ha : a < l) (v : 𝔰.BesselIndex → A) :
    ((weylElem l p : T.G).val.val *ᵥ v) (eStar a) = p a * v (inl a) := by
  -- The row of `w_p` at `e*_a` has its only nonzero entry in the column of `e_a`.
  have h_zero (k : 𝔰.BesselIndex) (hk : k ≠ inl a) :
      (weylElem l p : T.G).val.val (eStar a) k = 0 := by
    have h_ne : eStar a ≠ if floorOf k < l ∧ floorOf k < 𝔰.ϱ then oppositeIndex k else k := by
      split_ifs with h_swap
      · intro h
        have h_opp : oppositeIndex (oppositeIndex k) = oppositeIndex (eStar a) := by rw [← h]
        exact hk (by simpa [oppositeIndex_involutive_and_floorOf_level] using h_opp)
      · exact fun h ↦ h_swap (by simp [← h, ha])
    simp [weylElem, weylOn, h_ne]
  have h_entry : (weylElem l p : T.G).val.val (eStar a) (inl a) = p a := by
    simp [weylElem, weylOn, level, ha]
  rw [mulVec_apply_eq_sum, Fintype.sum_eq_single (inl a) fun k hk ↦ by rw [h_zero k hk, zero_mul],
    h_entry]

open BesselIndex in
/-- For the Weyl element w_p = `weylElem (a + 1) p` of the first a + 1 hyperbolic pairs and an
isometry σ, the point (w_p σ)⁻¹ e_a of the orbit of e_a is (star p_a) σ⁻¹ e*_a. -/
lemma orbitPoint_weylElem_mul (σ : T.G) :
    orbitPoint a.castSucc (weylElem (a + 1) p * σ) =
      star (p a).val • σ⁻¹.val.val *ᵥ Pi.single (eStar a) 1 := by
  have h_weyl : (weylElem (a + 1) p : T.G)⁻¹.val.val *ᵥ Pi.single (inl a) 1 =
      star (p a).val • Pi.single (eStar a) 1 := by
    ext k
    simp [weylElem, weylOn, level, Pi.single_apply]
  simp [orbitPoint, ← mulVec_mulVec, -mulVec_single, mulVec_smul, -Subgroup.coe_inv,
    -InvMemClass.coe_inv, h_weyl]

/-- For n in G^(a) = `floorGroup a`, ν in U_(<a) = `unipotentBelow a` and the Weyl element
w_p = `weylElem (a + 1) p`, the vector (w_p n ν)⁻¹ e_a is congruent to
(star p_a) n⁻¹ e*_a = `sectionPoint a (star p_a) n` modulo the e_b with b < a. -/
lemma congrBelow_sectionPoint_orbitPoint {n ν : T.G} (hn : n ∈ floorGroup a)
    (hν : ν ∈ unipotentBelow a) :
    CongrBelow a (sectionPoint a (star (p a).val) n)
      (orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν))) := by
  have h_lift : orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν)) =
      ν⁻¹.val.val *ᵥ sectionPoint a (star (p a).val) n := by
    simp [orbitPoint_weylElem_mul, sectionPoint, ← mulVec_mulVec, -mulVec_single, mulVec_smul]
  rw [h_lift]
  have h_orth (b : Fin 𝔰.ϱ) (hb : b.val < a.val) :
      sectionPoint a (star (p a).val) n (eStar b) = 0 :=
    sectionPoint_apply_eq_zero_of_floorOf_lt hn (by simpa using hb)
  exact IsOrthogonalBelow.congrBelow_mulVec h_orth (inv_mem hν)

end

open BesselIndex in
/-- If ω and ω' are congruent modulo the e_b with b < l, where l ≤ ϱ, then they have the same
products with the basis vectors of X', the columns of `F.orthonormalPart`. -/
lemma CongrBelow.orthonormalPart_conjTranspose_mulVec_eq {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) :
    F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω' = F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω := by
  have h_middle (k : 𝔰.MiddleIndex) : ω' (inr (inl k)) = ω (inr (inl k)) :=
    h (inr (inl k)) (by simpa [level] using hl)
  ext i
  simp [-mulVec_mulVec, Shape.Form.splitGram, hyperbolicGram, fromBlocks_mulVec,
    mulVec_apply_eq_sum, h_middle]

/-- Let the head p of length a + 1 be adapted to the scale. Let y be in the box `F.boxSet`, n in the
Heisenberg group `floorUnipotent a` of floor a, and ν in U_(<a) = `unipotentBelow a`. Suppose w_p n
ν y is near at a + 1 (`F.IsNear`), that is, R^(a+1) w_p n ν y meets the box. Then the point (star
p_a) n⁻¹ e*_a, which lies in the section of the vectors v with ⟨e_a, v⟩ = star p_a, has size
`20 * 𝔰.n`: all its entries lie in `Γ.ofSize (20 * 𝔰.n)`. Here w_p = `weylElem (a + 1) p`,
R^(a+1) = `partialUnitriangularGroup (a + 1)`, and the point is `sectionPoint a (star p_a) n`. -/
lemma Gauge.sectionPoint_mem_vecsOfSize_of_isNear {y n ν : T.G} (hp : Γ.IsHead (a + 1) p)
    (hy : y ∈ F.boxSet) (hn : n ∈ floorUnipotent a) (hν : ν ∈ unipotentBelow a)
    (h_near : F.IsNear (a + 1) (weylElem (a + 1) p * (n * ν) * y)) :
    sectionPoint a (star (p a).val) n ∈ Γ.vecsOfSize (20 * 𝔰.n) := by
  obtain ⟨hn_floor, hn_unip⟩ : n ∈ floorGroup a ∧ n ∈ unipotentBelow (a + 1) := hn
  -- For the head `star p`, the entry `star (p a)` and `(n ν)⁻¹ e*_a` have size `10 * 𝔰.n`.
  have h_mem : n * ν ∈ partialUnitriangularGroup (a + 1) :=
    mul_mem (unipotentBelow_le_partialUnitriangularGroup hn_unip)
      (unipotentBelow_le_partialUnitriangularGroup hν)
  have h_box : (n * ν)⁻¹ * (n * ν * y) ∈ F.boxSet := by rwa [inv_mul_cancel_left]
  obtain ⟨h_unit, -, h_col⟩ :
      (star p a).val ∈ Γ.ofSize (10 * 𝔰.n) ∧ (star p a)⁻¹.val ∈ Γ.ofSize (10 * 𝔰.n) ∧
        ∀ i : 𝔰.BesselIndex, (n * ν)⁻¹.val.val i (eStar a) ∈ Γ.ofSize (10 * 𝔰.n) :=
    head_entries_mem_ofSize Γ.hasMatrixSize_boxSet a.isLt
      (by simpa [IsNear, mul_assoc] using h_near)
      ⟨inv_mem h_mem, h_box⟩ hp.star_head .refl
  refine sectionPoint_mem_vecsOfSize hn_floor (congrBelow_sectionPoint_orbitPoint hn_floor hν)
    fun k ↦ ?_
  rw [orbitPoint_weylElem_mul, mulVec_single_one]
  exact mem_ofSize_mono (Γ.mul_mem_ofSize h_unit (h_col k))

/-- Integration over a section. If φ is measurable and has integral at most B over the vectors of
size j + 5 of X', then φ(y_X) has integral at most |c|^(-1/2) Λ^(j+3) Λ^(99 n (j+7)) B over the
points y of size j of the section ⟨e_a, y⟩ = c, for a unit c. Here
y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y` is the vector of the products of the basis vectors
of X', which are indexed by `F.FreeIndex`, with y; the section carries `sectionMeasure T a c`;
|c| = `modulus c`, Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma Gauge.setLIntegral_sectionMeasure_le {φ : (F.FreeIndex → A) → ℝ≥0∞} (c : Aˣ)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 5), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂sectionMeasure T a c ≤
      modulus c⁻¹.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 3) * (Γ.loss ^ (99 * 𝔰.n * (j + 7)) * B)) := by
  -- Integrate over the Heisenberg group at the scale `-1 / c`. The power of `|c|` in
  -- `sectionMeasure` cancels against that in `F.floorModulus a c⁻¹`, leaving `|c|^(-1/2)`.
  have h_heisenberg : ∫⁻ n : T.G, (Γ.vecsOfSize j).indicator
      (fun y ↦ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y)) (sectionPoint a c.val n)
        ∂heisenbergMeasure a ≤
      1 * (F.floorModulus a c⁻¹ * (Γ.loss ^ (j + 3) * (Γ.loss ^ (99 * 𝔰.n * (j + 7)) * B))) := by
    refine lintegral_heisenbergMeasure_le (j := j + 1) (-c)⁻¹
      (setLIntegral_orthonormalPart_le (.inl rfl) hB) (fun t h_ne ↦ ?_) (by simp [floorModulus])
    obtain ⟨μ, hμ⟩ := exists_sectionPoint_heisenbergElem_eq (T := T) c.val t
    have h_size : sectionPoint a c.val (heisenbergElem (T := T) a t) ∈ Γ.vecsOfSize j :=
      mem_of_indicator_ne_zero h_ne
    have hc : c.val ∈ Γ.ofSize j := by simpa [hμ, inclMatrix_val_mulVec] using h_size (eStar a)
    have h_coord :
        F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ sectionPoint a c.val (heisenbergElem (T := T) a t) =
          F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ (-c).val • inclMatrix A Subtype.val *ᵥ t.1 := by
      simp [hμ, mulVec_add, mulVec_sub, mulVec_smul, -mulVec_mulVec, mulVec_neg, splitGram_col,
        funext_iff]
    have h_short : (-c)⁻¹⁻¹.val • ((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ
        Pi.single (eStar a) 1 ∈ Γ.vecsOfSize (j + 1) := fun k ↦ by
      simpa [sectionPoint, mul_sub, neg_add_eq_sub] using sub_mem_ofSize
        (Γ.mul_mem_ofSize hc (HasMatrixSize.one (i := 0) k (eStar a))) (h_size k)
    refine ⟨⟨_, .refl _ _, h_short⟩, ?_⟩
    rw [indicator_of_mem h_size, h_coord, one_mul, inv_inv]
  rw [← lintegral_indicator measurableSet_vecsOfSize, sectionMeasure, lintegral_smul_measure,
    lintegral_map (.indicator (by fun_prop) measurableSet_vecsOfSize) (by fun_prop)]
  grw [h_heisenberg]
  simp [floorModulus, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel]

end New.Floors

end GrhPort1

-- New.Spanning.Frames.QuadricPlancherel
section GrhPort2

/-!
# Plancherel's formula on quadrics

Cauchy–Schwarz in the fibres and Plancherel's formula in the orthonormal coordinates bound a Fourier
kernel between two quadrics. Along a Heisenberg group a partial correlation is a Fourier transform
in the next frame vector. The letters G^(l), R^(l), U_(<l), Y^(l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`: the kernel from the quadric of a floor to
  the same quadric or to the whole floor, by solving in two disjoint blocks.
* `New.Floors.Gauge.partialCorrelation_heisenbergElem_eq_integral`: the correlation along a
  Heisenberg group.
* `New.Floors.Gauge.parseval_heisenbergMeasure_le`: Parseval's inequality along a Heisenberg group.

Notions from other files:
* `F.partialCorrelation l k g y`: the correlation from floor l on, an integral of k(σ g, σ y).
* `F.IsPairingKernel l k d`: the rules obeyed by an orbital integral twisted by d.
* `orbitPoint b σ`: the vector σ⁻¹ f_b, for the b-th frame vector f_b; its law on floor b is
  `F.floorQuadricMeasure b`.
* `Γ.vecsOfSize i`, `Γ.HasMatrixSize i`: vectors and matrices all of whose entries have size i.
* `FourierSqNormLe`: a bound for the kernel ψ(ξ ⟨v, y⟩) on square norms.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors.Gauge

open Matrix MeasureTheory BesselIndex ENNReal Fintype FloorGroups ProbabilityTheory Size Set
  PlaceData U
  Place Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

/-! ### Masses on the floors and Fourier kernels -/

/-- Let f be measurable and left invariant under R^(b+1) = `partialUnitriangularGroup (b + 1)`. For
each g ∈ K let f(σ g) be at most Ψ(σ⁻¹ f_b) for σ in `floorGroup b`, with f_b the b-th frame vector,
where σ⁻¹ f_b = `orbitPoint b σ` and the measurable function Ψ has integral at most C over the
vectors of size 7 of the quadric of floor b. Then for every g the integral of f(σ g) over the σ on
floor b with σ g near at b + 1 (that is, R^(b+1) σ g meets K) is at most C. -/
lemma floorMassLe_of_chart {f : T.G → ℝ≥0∞} {C : ℝ≥0∞}
    (hf_inv : (partialUnitriangularGroup (b + 1)).FixesLeft f)
    (h_chart : ∀ g ∈ F.boxSet, ∃ Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞,
      ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure b ≤ C ∧
      Measurable Ψ ∧
      ∀ σ ∈ floorGroup b, f (σ * g) ≤ Ψ (orbitPoint b σ))
    (hf : Measurable f := by fun_prop) :
    F.FloorMassLe b C f := by
  classical
  -- If some `σ * g` is near at `b + 1`, then `ξ * g` lies in K for some `ξ` in
  -- `partialUnitriangularGroup b`, and the integral does not change when `g` is replaced by
  -- `ξ * g`. The vectors `σ⁻¹ f_b` that count then have size `1 + 6`.
  intro g
  let Φ : T.G → ℝ≥0∞ := {z | F.IsNear (b + 1) z}.indicator f
  have hΦ : Measurable Φ := hf.indicator measurableSet_isNear
  refine (lintegral_indicator (measurable_mul_const g measurableSet_isNear) _).ge.trans ?_
  change ∫⁻ σ, Φ (σ * g) ∂F.floorMeasure b ≤ C
  obtain h_far | ⟨ξ, hξ, h_box⟩ := em' (F.IsNear b g)
  · have h_zero (σ : T.G) (hσ : σ ∈ floorGroup b) : Φ (σ * g) = 0 :=
      ite_eq_right fun h_near ↦ h_far (IsNear.of_floorGroup_mul h_near hσ le_self_add)
    grw [lintegral_le_of_ae_imp ae_floorMeasure_mem (g := 0) fun σ hσ ↦ (h_zero σ hσ).le]
    simp
  obtain ⟨Ψ, hΨ_int, hΨ_meas, hΨ_le⟩ : ∃ Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞,
      ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure b ≤ C ∧ Measurable Ψ ∧
      ∀ σ ∈ floorGroup b, f (σ * (ξ * g)) ≤ Ψ (orbitPoint b σ) :=
    h_chart (ξ * g) h_box
  have hΦ_inv : (partialUnitriangularGroup (b + 1) ⊓ ⊤).FixesLeft fun σ : T.G ↦ Φ (σ * g) := by
    simp +contextual [Φ, indicator, hf_inv, mul_assoc]
  have hΦ_le (σ : T.G) (hσ : σ ∈ floorGroup b) :
      Φ (σ * ξ * g) ≤ (Γ.vecsOfSize 7).indicator Ψ (orbitPoint b σ) := by
    rw [mul_assoc]
    refine indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
    have h_size : orbitPoint b σ ∈ Γ.vecsOfSize 7 :=
      orbitPoint_mem_vecsOfSize hσ (Γ.hasMatrixSize_boxSet h_box) h_near
    rw [indicator_of_mem h_size]
    exact hΨ_le σ hσ
  calc ∫⁻ σ, Φ (σ * g) ∂F.floorMeasure b
    _ = ∫⁻ σ, Φ (σ * ξ * g) ∂F.floorMeasure b :=
      (lintegral_floorMeasure_mul_right le_top hΦ_inv ⟨hξ, Subgroup.mem_top ξ⟩).symm
    _ ≤ ∫⁻ σ, (Γ.vecsOfSize 7).indicator Ψ (orbitPoint b σ) ∂F.floorMeasure b :=
      lintegral_le_of_ae_imp ae_floorMeasure_mem hΦ_le
    _ = ∫⁻ v, (Γ.vecsOfSize 7).indicator Ψ v ∂F.floorQuadricMeasure b :=
      (measurePreserving_orbitPoint b).lintegral_comp (hΨ_meas.indicator measurableSet_vecsOfSize)
    _ ≤ C := (lintegral_indicator_le Ψ (Γ.vecsOfSize 7)).trans hΨ_int

/-- Bounded mass. The measure of the quadric of floor b is the image, under the basis
`F.floorBasis b`, of `quadricMeasure` for the hyperbolic pairs `FloorPairs b m` and the orthonormal
vectors ι, at some value β of the form. If the coordinate vectors of size 11 have mass at most M
for every β, then for every g the σ on floor b with σ g near at b + 1 (`F.IsNear`) have mass at
most M. -/
lemma floorMassLe_one_of_le (b : Fin 𝔰.n) {M : ℝ≥0∞}
    (h_mass : ∀ β : skewAdjoint A,
      quadricMeasure (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) β (Γ.vecsOfSize 11) ≤ M) :
    F.FloorMassLe b M 1 := by
  refine Γ.floorMassLe_of_chart (by simp) fun _ _ ↦ ⟨1, ?_, measurable_one, by simp⟩
  -- vectors of size `7` have coordinates of size `7 + 4`
  refine (setLIntegral_map_floorBasis_le (j := 7) 1).trans ?_
  simpa [Set.univ_inter] using h_mass _

/-- For every g, the σ on floor b with σ g near at b + 1 (`F.IsNear`) have mass at most
Λ^(99 · 13 n) times the volume of the vectors of size 11 in X'. Here Λ = `Γ.loss` is the constant of
the gauge, n = `𝔰.n`, and X' is spanned by the orthonormal vectors indexed by `F.FreeIndex`. -/
lemma floorMassLe_one (b : Fin 𝔰.n) :
    F.FloorMassLe b
      (Γ.loss ^ (99 * 𝔰.n * (7 + 6)) * volume (Γ.ofSize 11) ^ Fintype.card F.FreeIndex) 1 := by
  refine Γ.floorMassLe_of_chart (by simp) fun _ _ ↦ ⟨1, ?_, measurable_one, by simp⟩
  have h_vol : ∫⁻ _ : F.FreeIndex → A in Γ.vecsOfSize (7 + 4), 1 ≤
      volume (Γ.ofSize 11) ^ Fintype.card F.FreeIndex :=
    (setLIntegral_one _).le.trans (volume_coordinateBox F.FreeIndex (Γ.ofSize 11)).le
  exact setLIntegral_orthonormalPart_le (φ := 1) (.inr rfl) h_vol measurable_one

/-- Let ρ be the volume `floorVolume b` of Y^(b) or the measure of the quadric of floor b. The
kernel ψ(ξ ⟨v, y⟩), from the vectors y of size j on the quadric to the vectors v of size i with the
measure ρ, multiplies square norms by at most Λ^(99 n (i+6)) Λ^(99 n (j+6)) (c / |ξ|)^(rank X').
Here Λ = `Γ.loss` is the constant of the gauge, n = `𝔰.n`, c = `P.kernelBound`, |ξ| = `P.modulus ξ`
and rank X' = `card F.FreeIndex`. -/
lemma fourierSqNormLe_floorQuadricMeasure (ξ : Aˣ) {ρ : Measure (𝔰.BesselIndex → A)} {i : ℕ}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    FourierSqNormLe T.splitGram ξ ρ (F.floorQuadricMeasure b) (Γ.vecsOfSize i) (Γ.vecsOfSize j)
      (Γ.loss ^ (99 * 𝔰.n * (i + 6)) * Γ.loss ^ (99 * 𝔰.n * (j + 6)) *
        (P.kernelBound / P.modulus ξ) ^ Fintype.card F.FreeIndex) := by
  -- In the coordinates of the basis `F.floorBasis b`, solve for `v` and `y` in different blocks.
  have h_solve {μ : Measure (𝔰.BesselIndex → A)}
      (hμ : μ = FloorGroups.floorVolume b ∨ μ = F.floorQuadricMeasure b) :
      ∃ μ₀ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A),
        μ = μ₀.map (F.floorBasis b *ᵥ ·) ∧
        ∀ blk : Fin F.blockRank → ι, Function.Injective blk → ∀ l : ℕ,
          IsSolvedIn (.inr ∘ .inr ∘ .inl ∘ blk) μ₀ (Γ.ofSize l)
            (Γ.loss ^ (F.blockRank * (l + 1))) :=
    Γ.exists_isSolvedIn hμ
  obtain ⟨ρ', rfl, h_solved'⟩ := h_solve hρ
  obtain ⟨ρ₀, h_eq, h_solved⟩ := h_solve (.inr rfl)
  obtain ⟨blk', blk, h_inj⟩ : ∃ blk' blk : Fin F.blockRank → ι,
      Function.Injective (F.freeIndex ⊕ᵥ (blk' ⊕ᵥ blk)) := Γ.exists_blocks
  have h_inj' : Function.Injective blk' := h_inj.comp (Sum.inr_injective.comp Sum.inl_injective)
  have h_inj₀ : Function.Injective blk := h_inj.comp (Sum.inr_injective.comp Sum.inr_injective)
  have h_phase (v y : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) :
      ξ * star (F.floorBasis b *ᵥ v) ⬝ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ y =
        ξ * star v ⬝ᵥ planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ y := by
    rw [← F.gram_floorBasis b, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
  rw [h_eq]
  refine FourierSqNormLe.map ?_ (by fun_prop) (by fun_prop) h_phase measurableSet_vecsOfSize
    (fun _ ↦ mem_vecsOfSize_of_floorBasis_mulVec) fun _ ↦ mem_vecsOfSize_of_floorBasis_mulVec
  refine (IsSolvedIn.fourierSqNormLe (inner := .inr ∘ .inr ∘ .inl ∘ F.freeIndex)
    (h_solved' blk' h_inj' (i + 4)) (h_solved blk h_inj₀ (j + 4))
    (Γ.isCompact_ofSize (i + 4)).measurableSet ?_ ?_ ξ).mono ?_
  · have h_incl : Function.Injective
        (.inr ∘ .inr ∘ .inl : ι → Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) :=
      Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
    simpa only [Sum.comp_elim, Function.comp_assoc] using h_incl.comp h_inj
  · -- the rows of the Gram matrix at the orthonormal vectors are those of the identity
    rintro (i | i) (k | k | k | k) <;> simp [Matrix.one_apply]
  · -- the outer coordinates and one block cost `Λ ^ (99 n (l + 6))` at size `l + 4`
    grw [volume_pow_mul_le (j := i + 4), volume_pow_mul_le (j := j + 4)]

/-- The support of a correlation. Let k be a pairing kernel for the element d (`IsPairingKernel`),
let t lie in `floorGroup b`, let t⁻¹ q lie in `unipotentBelow b`, and let the matrix q x have
entries of size j. For almost every σ on floor b at which the correlation from floor b + 1 on at (σ
x, σ y) is not zero, the vector t σ⁻¹ f_b has size j + 6. -/
lemma correlation_support (ht : t ∈ floorGroup b)
    (h_size : Γ.HasMatrixSize j ((q * x : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hk : F.IsPairingKernel b k d) (y : T.G) (hq : t⁻¹ * q ∈ unipotentBelow b := by simp) :
    ∀ᵐ σ : T.G ∂F.floorMeasure b, F.partialCorrelation (b + 1) k (σ * x) (σ * y) ≠ 0 →
      (t : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ orbitPoint b σ ∈ Γ.vecsOfSize (j + 6) := by
  filter_upwards [ae_floorMeasure_mem] with σ hσ h_ne
  have h_conj : σ * (t⁻¹ * q) * σ⁻¹ ∈ partialUnitriangularGroup (b + 1) :=
    unipotentBelow_le_partialUnitriangularGroup (conj_mem_unipotentBelow hσ hq)
  have h_near : F.IsNear (b + 1) (σ * t⁻¹ * (q * x)) := by
    simpa [mul_assoc] using (isNear_mul_iff h_conj).2 (hk.isNear_of_partialCorrelation_ne_zero h_ne)
  have h_orbit : (t : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ orbitPoint b σ =
      orbitPoint b (σ * t⁻¹) := by
    rw [orbitPoint, orbitPoint, mulVec_mulVec]
    simp
  rw [h_orbit]
  exact orbitPoint_mem_vecsOfSize (mul_mem hσ (inv_mem ht)) h_size h_near

/-- Plancherel's inequality for the amplitude of floor b, that is, the Fourier transform of a
correlation along the quadric of that floor. Let k be a pairing kernel for the element d at floor b,
let t lie in `floorGroup b`, let t⁻¹ q lie in `unipotentBelow b`, and let the matrix q x have
entries of size j (`Γ.HasMatrixSize j`). Let ρ be the Haar measure `floorVolume b` on the vectors of
floor at least b, or the measure `F.floorQuadricMeasure b` of the quadric of floor b. Integrate the
correlation from floor b + 1 on at (σ x, σ y) against ψ(ξ ⟨v + v₀, t σ⁻¹ f_b⟩) over σ on floor b.
Here ψ is the additive character of the place, ⟨·,·⟩ is the form with Gram matrix `T.splitGram`, and
σ⁻¹ f_b = `orbitPoint b σ`, with f = (e_0, …, e_{ϱ-1}, z) the frame. The integral for ρ of the
squared modulus of this transform over the v of size i (`Γ.vecsOfSize i`) is at most Λ^(99 n (i+6))
Λ^(99 n (j+12)) (c / |ξ|)^(card `F.FreeIndex`) times the squared L² norm of the correlation on floor
b. -/
lemma correlation_plancherel (ht : t ∈ floorGroup b)
    (h_size : Γ.HasMatrixSize j ((q * x : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hk : F.IsPairingKernel b k d) (y : T.G) (hq : t⁻¹ * q ∈ unipotentBelow b) (ξ : Aˣ)
    (v₀ : 𝔰.BesselIndex → A) {ρ : Measure (𝔰.BesselIndex → A)} {i : ℕ}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize i,
        ‖∫ σ : T.G, ψ (ξ * star (v + v₀) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint b σ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b‖ₑ ^ 2 ∂ρ ≤
      Γ.loss ^ (99 * 𝔰.n * (i + 6)) * Γ.loss ^ (99 * 𝔰.n * (j + 12)) *
        (P.kernelBound / P.modulus ξ) ^ Fintype.card F.FreeIndex *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b := by
  -- On `G^(b)` the correlation is a measurable function `f₀` of `σ⁻¹ f_b`, so a function `f` of
  -- `t σ⁻¹ f_b` that vanishes off size `j + 6`. The shift by `v₀` multiplies `f` by a phase.
  let κ (σ : T.G) : ℂ := F.partialCorrelation (b + 1) k (σ * x) (σ * y)
  have hκ_inv : (partialUnitriangularGroup (b + 1) ⊓ floorGroup b).FixesLeft κ := by
    simp +contextual [κ, hk.partialCorrelation_mul_left, mul_assoc]
  obtain ⟨f₀, hf₀_meas, hf₀⟩ : ∃ f₀ : (𝔰.BesselIndex → A) → ℂ, Measurable f₀ ∧
      ∀ σ ∈ floorGroup b, F.partialCorrelation (b + 1) k (σ * x) (σ * y) = f₀ (orbitPoint b σ) :=
    exists_factor_orbitPoint b (Φ := κ) (by fun_prop) hκ_inv
  let f : (𝔰.BesselIndex → A) → ℂ := (Γ.vecsOfSize (j + 6)).indicator fun w ↦ f₀ (t⁻¹ *ᵥ w)
  let φ (w : 𝔰.BesselIndex → A) : ℂ := ψ (ξ * star v₀ ⬝ᵥ T.splitGram *ᵥ w) * f w
  have hf_meas : Measurable f := .indicator (by fun_prop) measurableSet_vecsOfSize
  have hφ_meas : Measurable φ := by
    unfold φ
    fun_prop
  have h_law : MeasurePreserving (fun σ ↦ t *ᵥ orbitPoint b σ) (F.floorMeasure b)
      (F.floorQuadricMeasure b) :=
    measurePreserving_mulVec_orbitPoint b ht
  have h_eq : ∀ᵐ σ ∂F.floorMeasure b,
      F.partialCorrelation (b + 1) k (σ * x) (σ * y) = f (t *ᵥ orbitPoint b σ) := by
    filter_upwards [Γ.correlation_support ht h_size hk y hq, ae_floorMeasure_mem] with σ h_supp hσ
    revert h_supp
    simp +contextual [f, indicator, not_imp_comm, hf₀ σ hσ]
  have hκ_int : Integrable κ (F.floorMeasure b) := hk.integrable_partialCorrelation_succ
  have hf_int : Integrable f (F.floorQuadricMeasure b) :=
    (h_law.integrable_comp hf_meas.aestronglyMeasurable).1 (hκ_int.congr h_eq)
  have hφ_int : Integrable φ (F.floorQuadricMeasure b) :=
    hf_int.bdd_mul (c := 1) (by fun_prop) (by simp)
  have hφ_supp (w : 𝔰.BesselIndex → A) (hw : φ w ≠ 0) : w ∈ Γ.vecsOfSize (j + 6) :=
    mem_of_indicator_ne_zero (right_ne_zero_of_mul hw)
  have h_fourier (v : 𝔰.BesselIndex → A) :
      ∫ σ, ψ (ξ * star (v + v₀) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint b σ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b =
        ∫ w, ψ (ξ * star v ⬝ᵥ T.splitGram *ᵥ w) * φ w ∂F.floorQuadricMeasure b := by
    rw [← h_law.map_eq, integral_map h_law.aemeasurable (by fun_prop)]
    exact integral_congr_ae (h_eq.mono fun σ hσ ↦ by
      simp [φ, hσ, mul_add, mul_assoc, AddChar.map_add_eq_mul])
  have h_norm : ∫⁻ σ, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b =
      ∫⁻ w, ‖φ w‖ₑ ^ 2 ∂F.floorQuadricMeasure b := by
    rw [← h_law.lintegral_comp (by fun_prop)]
    exact lintegral_congr_ae (h_eq.mono fun σ hσ ↦ by simp [φ, hσ, ← ofReal_norm])
  simp only [h_fourier, h_norm]
  exact Γ.fourierSqNormLe_floorQuadricMeasure ξ hρ φ hφ_meas hφ_int hφ_supp

/-! ### Correlations along a Heisenberg group -/

/-- Let k be a pairing kernel (`IsPairingKernel`) from floor a + 1 on for the element d, and let
n = `P.heisenbergElem a t` with t = (ω, β). Suppose that (σ₀(d s d⁻¹) - σ₀(s^ε)) / M = ξ σ₀(s) for s
in the Heisenberg group `floorUnipotent a`, where σ₀ = `simpleRootSum` and M = `F.levelUnit` is the
level. Then the correlation `F.partialCorrelation` from floor a + 1 on at (n^ε x, n y) is the
integral over σ on floor a + 1 of ψ(-ξ ⟨ω, σ⁻¹ f_(a+1)⟩), with f the frame, times the correlation
from floor a + 2 on at (σ x, σ y). -/
lemma partialCorrelation_heisenbergElem_eq_integral {ξ : A} {ε : ℕ}
    (hk : F.IsPairingKernel (a + 1) k d)
    (h_twist : ∀ s ∈ floorUnipotent a,
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε)) = ξ * simpleRootSum
        s)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) (x y : T.G) :
    F.partialCorrelation (a + 1) k (P.heisenbergElem a t ^ ε * x) (P.heisenbergElem a t * y) =
      ∫ σ : T.G,
        ψ (-ξ * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  refine integral_congr_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
  -- move `n` to the left of `σ` and apply the equivariance of the correlation to `s = σ n σ⁻¹`
  set s : T.G := σ * P.heisenbergElem a t * σ⁻¹ with hs_eq
  have hs : s ∈ floorUnipotent a :=
    conj_mem_floorUnipotent (heisenbergElem_mem_floorUnipotent a t) σ hσ
  have hs_unip : s ∈ unipotentBelow (a + 1) := (Subgroup.mem_inf.1 hs).right
  have h_law : F.partialCorrelation (a + 1 + 1) k (s ^ ε * (σ * x)) (s * (σ * y)) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε))) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) :=
    hk.equivariance (pow_mem hs_unip ε) hs_unip (σ * x) (σ * y)
  rw [h_twist s hs, hs_eq, simpleRootSum_conj_heisenbergElem hσ, mul_neg, ← neg_mul,
    conj_pow] at h_law
  simpa only [mul_assoc, inv_mul_cancel_left] using h_law

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let p, q be sequences of units and j ≤ a + 1. Conjugation by the diagonal element
`weylRatio j p q`, with entry p_b / q_b at e_b for b < j, multiplies the character
`simpleRootSum` (the sum of the entries just above the diagonal of the
frame block) on the Heisenberg group `floorUnipotent a` by p_a / q_a if a < j, and by 1
otherwise. -/
lemma simpleRootSum_weylRatio_conj {q : ℕ → Aˣ} {s : T.G} (hs : s ∈ floorUnipotent a)
    (hj : j ≤ a + 1) :
    simpleRootSum (weylRatio j p q * s * (weylRatio j p q)⁻¹) =
      (if a < j then (p a / q a).val else 1) * simpleRootSum s := by
  simp_rw [simpleRootSum, mul_sum]
  congr with b
  -- conjugation by a diagonal matrix scales each entry
  simp only [Subgroup.coe_mul, Units.val_mul, weylRatio_inv, coe_weylRatio,
    diagonal_mul, mul_diagonal]
  obtain rfl | hab := eq_or_ne a b
  · -- the factor is `p a / q a` in row `a` if `a < j`, and `1` in column `a + 1` as `j ≤ a + 1`
    grind
  · -- just above the diagonal only the entry of floor `a` survives
    simp only [floorUnipotent_superdiag_eq_zero b hs (Fin.val_ne_of_ne hab), mul_zero, zero_mul]

/-- Let j ≤ a + 1 and ε ≤ 1, let k satisfy `F.IsPairingKernel (a + 1) k (weylRatio j p q)`, and let
n = `P.heisenbergElem a t` with t = (ω, β). Then `F.partialCorrelation (a + 1) k` at (n^ε x, n y) is
the integral over σ, for `F.floorMeasure (a + 1)`, of ψ(-ξ h(ω, σ⁻¹ f_(a+1))) times
`F.partialCorrelation (a + 2) k` at (σ x, σ y). Here ψ is the additive character of the place `P`, h
is the form with Gram matrix `T.splitGram`, and f = (e_0, …, e_{ϱ-1}, z) is the frame. The frequency
ξ is (p_a / q_a - ε) / M if a < j (that is, j = a + 1), and (1 - ε) / M otherwise. -/
lemma partialCorrelation_weylRatio_heisenbergElem {q : ℕ → Aˣ} {ε : ℕ} (hε : ε ≤ 1) (hj : j ≤ a + 1)
    (hk : F.IsPairingKernel (a + 1) k (weylRatio j p q))
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) (x y : T.G) :
    F.partialCorrelation (a + 1) k (P.heisenbergElem a t ^ ε * x) (P.heisenbergElem a t * y) =
      ∫ σ : T.G,
        ψ (-(F.levelUnit⁻¹.val * ((if a < j then (p a / q a).val else 1) - ε)) *
            star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  refine partialCorrelation_heisenbergElem_eq_integral a hk (fun s hs ↦ ?_) t x y
  have h_pow : simpleRootSum (s ^ ε) = ε * simpleRootSum s := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hε
    · simp [simpleRootSum_eq_zero_of_mem_besselH]
    · simp
  rw [simpleRootSum_weylRatio_conj a hs hj, h_pow]
  ring

/-- Parseval's inequality along the Heisenberg group N = `floorUnipotent a` of floor a. Let k be a
pairing kernel from floor a + 1 on for the element d, and let the characters of the two points
differ by the invertible frequency ξ on N. For n ∈ N with Φ(n) ≠ 0, let n lie in S and let Φ(n) be
at most C times the squared correlation `F.partialCorrelation` from floor a + 1 on at (n^ε x, n y).
For each n₀ ∈ S let there be t in `partialUnitriangularGroup (a + 1) ⊓ floorGroup a` and q in
`unipotentBelow (a + 1)` such that t q x has entries of size i and, for each n ∈ S, v / u has size
j for some v congruent to (t n₀ (t n)⁻¹ - 1) e*_a modulo the e_b with b < a (`CongrBelow`). Then
the integral of Φ over N is at most C (c / |ξ u|)^(rank X') |u|^(ρ+1/2) Λ^(100 n (i+j+31)) times
the integral over σ on floor a + 1 of the squared correlation from floor a + 2 on at (σ x, σ y).
Here c = `P.kernelBound`, rank X' = `card F.FreeIndex`, |u|^(ρ+1/2) = `F.floorModulus a u` with ρ
the rank of the vector part of N, Λ = `Γ.loss` is the constant of the gauge, and the n in its
exponent is `𝔰.n`. -/
lemma parseval_heisenbergMeasure_le {S : Set T.G} {i : ℕ} {Φ : T.G → ℝ≥0∞} (ξ u : Aˣ) (ε : ℕ)
    (C : ℝ≥0∞) (hk : F.IsPairingKernel (a + 1) k d) (x y : T.G)
    (h_twist : ∀ s ∈ floorUnipotent a,
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε)) = ξ * simpleRootSum
        s)
    (hΦ : ∀ n ∈ floorUnipotent a, Φ n ≠ 0 →
      n ∈ S ∧ Φ n ≤ C * ‖F.partialCorrelation (a + 1) k (n ^ ε * x) (n * y)‖ₑ ^ 2)
    (h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a,
      ∃ q ∈ unipotentBelow (a + 1),
      Γ.HasMatrixSize i (t * q * x).val.val ∧
      ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        u⁻¹.val • v ∈ Γ.vecsOfSize j) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤
      C * ((P.kernelBound / P.modulus (ξ * u)) ^ Fintype.card F.FreeIndex * F.floorModulus a u *
        Γ.loss ^ (100 * 𝔰.n * (i + j + 31)) *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (a + 1)) := by
  -- Fix `n₀` in the support of `Φ`, write the element that `h_centre` gives as `t * r`, and
  -- substitute `n = r⁻¹ t⁻¹ n(v) t r n₀`. The correlation at `n` is a Fourier transform read at a
  -- translate of `v.1 / u`, and `h_close` bounds the size of a lift of `(n(v)⁻¹ - 1) e*_a / u`.
  obtain h_zero | h_int := eq_or_ne (∫⁻ n, Φ n ∂heisenbergMeasure a) 0
  · exact h_zero.trans_le zero_le
  obtain ⟨n₀, hn₀, hn₀_ne⟩ : ∃ n₀ ∈ floorUnipotent a, Φ n₀ ≠ 0 :=
    exists_ne_zero_of_ae ae_mem_floorUnipotent h_int
  obtain ⟨hn₀_mem, -⟩ := hΦ n₀ hn₀ hn₀_ne
  obtain ⟨t₀, ht₀, q, hq, h_size, h_close⟩ := h_centre n₀ hn₀_mem
  obtain ⟨t, ht, r, hr, rfl⟩ : ∃ t ∈ floorGroup (a + 1), ∃ r ∈ floorUnipotent a, t₀ = t * r :=
    exists_floorGroup_mul_floorUnipotent ht₀
  obtain ⟨w, rfl⟩ := exists_eq_heisenbergElem_of_mem hr
  obtain ⟨z, rfl⟩ := exists_eq_heisenbergElem_of_mem hn₀
  let N (v : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) : T.G :=
    (P.heisenbergElem a w)⁻¹ * (t⁻¹ * P.heisenbergElem a v * t) *
      (P.heisenbergElem a w * P.heisenbergElem a z)
  have hN (v : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      N v ∈ floorUnipotent a := by
    simp only [N, mul_heisenbergElem (inv_mem ht), inv_mul_cancel_right]
    exact mul_mem (mul_mem (inv_mem hr) (heisenbergElem_mem_floorUnipotent a _)) (mul_mem hr hn₀)
  -- the vector part of `N v` is `t⁻¹ v.1 + z.1`
  have h_fourier (v : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      F.partialCorrelation (a + 1) k (N v ^ ε * x) (N v * y) =
        ∫ σ, ψ ((-ξ * star u).val * star (u⁻¹.val • inclMatrix A Subtype.val *ᵥ v.1 +
            u⁻¹.val • t.val.val *ᵥ inclMatrix A Subtype.val *ᵥ z.1) ⬝ᵥ
              T.splitGram *ᵥ t *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
    simp only [N, mul_heisenbergElem (inv_mem ht), inv_mul_cancel_right, heisenbergElem_inv,
      heisenbergElem_mul, partialCorrelation_heisenbergElem_eq_integral a hk h_twist]
    congr 3 with σ
    simp only [← add_assoc, ← form_mulVec_mulVec t _ (orbitPoint _ _), mulVec_add,
      inclMatrix_mulVec_floor_block a.2, inv_mem, ht]
    simp [← inverse_star_unit, star_mulVec_dotProduct, mul_add, mul_assoc]
  -- the measure is invariant under the group on both sides and under conjugation by `t`
  have h_subst : ∫⁻ n, Φ n ∂heisenbergMeasure a =
      ∫⁻ n, Φ ((P.heisenbergElem a w)⁻¹ * (t⁻¹ * n * t) *
        (P.heisenbergElem a w * P.heisenbergElem a z)) ∂heisenbergMeasure a := by
    obtain ⟨-, h_left⟩ := heisenbergMeasure_mconv_dirac hr
    obtain ⟨h_right, -⟩ := heisenbergMeasure_mconv_dirac (mul_mem hr hn₀)
    rw [lintegral_eq_of_dirac_mconv_eq (h_left.trans h_right.symm),
      lintegral_eq_of_dirac_mconv_eq (dirac_mconv_heisenbergMeasure_comm ht)]
  have h_unip : t⁻¹ * (t * P.heisenbergElem a w * q) ∈ unipotentBelow (a + 1) := by
    simpa [mul_assoc] using mul_mem (Subgroup.mem_inf.1 hr).right hq
  rw [h_subst]
  -- Plancherel's bound on floor `a + 1`, at the frequency `-ξ * star u`
  refine lintegral_heisenbergMeasure_le (j := j) u
    (Γ.correlation_plancherel (b := a.succ) ht h_size hk y h_unip (-ξ * star u)
      (u⁻¹.val • t.val.val *ᵥ inclMatrix A Subtype.val *ᵥ z.1) (.inl rfl))
    fun v h_ne ↦ ?_
  obtain ⟨h_mem, h_le⟩ :
      N v ∈ S ∧ Φ (N v) ≤ C * ‖F.partialCorrelation (a + 1) k (N v ^ ε * x) (N v * y)‖ₑ ^ 2 :=
    hΦ (N v) (hN v) h_ne
  have h_inv : t * P.heisenbergElem a w * P.heisenbergElem a z *
      (t * P.heisenbergElem a w * N v)⁻¹ = (P.heisenbergElem a v)⁻¹ := by
    simp only [N]
    group
  rw [h_fourier v] at h_le
  refine ⟨?_, h_le⟩
  rw [← h_inv]
  exact h_close (N v) h_mem

end New.Floors.Gauge

end GrhPort2

-- New.Spanning.Frames.Depth
section GrhPort3

/-!
# Depth

For a fixed position few frame vectors are deep, and for a fixed frame vector few translates of the
position leave it shallow. Both are read on vectors that look the same from the two points. A
position far from 1 has a deep vector, and a head keeps the first vectors shallow. The letters
G^(l), R^(l), U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those
of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsCommonBound.depth_le`, `New.Floors.Gauge.floorMassLe_depth_pow`,
  `New.Floors.Gauge.lintegral_depth_pow_section_le`: deep vectors are rare, also on a section.
* `New.Floors.Gauge.exists_lift_of_mem_closeBelow`,
  `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`: long coordinates force depth.
* `New.Floors.Gauge.lintegral_invDepthWeight_le`, `New.Floors.Gauge.lintegral_depthWeight_le`: the
  two halves of the weight over all floors of a head.
* `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`,
  `New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`: bounded depths bound the position;
  under a head, each 𝔡_a with a < j contains a unit with bounded inverse.

Notions from other files:
* `F.IsStable l g g' ω`: ω is orthogonal to the e_b, b < l, and (g⁻¹ ω, g'⁻¹ ω') lies in
  `F.closePairs` for some ω' congruent to ω modulo these e_b.
* `F.stableProducts a x y`: the set 𝔡_a of the products ⟨e_a, ω⟩ with the ω stable at x and x y.
* `F.depth a x y`: the inverse of the volume of 𝔡_a.
* `F.depthWeight j x y`: the product over a < j of the depth^(-s), s = `F.volumeExponent`.
* `F.IsNear j g`: ξ g lies in the box `F.boxSet` for some ξ in `partialUnitriangularGroup j`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {g x y σ ξ : T.G}

namespace PlaceData

/-- A vector ω orthogonal to the e_b, b < l, and short from the points g and g' (the pair
(g⁻¹ ω, g'⁻¹ ω) is close) is stable at g and g', with the same lift at both points. -/
lemma IsShortFrom.isStable {l : ℕ} {g' : T.G} {ω : 𝔰.BesselIndex → A} (h : F.IsShortFrom g g' ω)
    (h_orth : IsOrthogonalBelow l ω) : F.IsStable l g g' ω :=
  ⟨h_orth, ω, .refl l ω, h⟩

/-- The sets 𝔡_a = `F.stableProducts a x y` form an open family in (x, y). -/
lemma isOpen_setOf_mem_stableProducts : IsOpen
  {((x, y), c) : (T.G × T.G) × A | c ∈ F.stableProducts a x y} := by
  refine isOpen_iff_eventually.2 ?_
  rintro ⟨⟨x, y⟩, c⟩ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, hc⟩
  -- Keep both lifts but move their coordinate at `e*_a`: being close is an open condition.
  obtain ⟨h_open_pairs, -, -⟩ := F.isOpen_closePairs_and_zero_mem_and_isCompact_closure
  have h_open : IsOpen {r : (T.G × T.G) × A | ((r.1.1⁻¹ : T.G) *ᵥ update w (eStar a) r.2,
      ((r.1.1 * r.1.2)⁻¹ : T.G) *ᵥ update w' (eStar a) r.2) ∈ F.closePairs} :=
    h_open_pairs.preimage (by fun_prop)
  have hc' : w' (eStar a) = c := (h_congr.apply_eStar a.is_lt.le a).trans hc
  have h_mem : ((x⁻¹ : T.G) *ᵥ update w (eStar a) c,
      ((x * y)⁻¹ : T.G) *ᵥ update w' (eStar a) c) ∈ F.closePairs := by
    rwa [update_eq_self_iff.2 hc.symm, update_eq_self_iff.2 hc'.symm]
  filter_upwards [h_open.mem_nhds h_mem] with r hr
  have h_orth_update : IsOrthogonalBelow a (update w (eStar a) r.2) := by
    intro b hb
    have h_ne : (eStar b : 𝔰.BesselIndex) ≠ eStar a := by grind
    rw [update_of_ne h_ne, h_orth b hb]
  have h_congr_update : CongrBelow a (update w (eStar a) r.2) (update w' (eStar a) r.2) := by
    intro k hk
    by_cases h_eq : k = eStar a
    · simp [h_eq]
    · simp [h_eq, h_congr k hk]
  exact ⟨update w (eStar a) r.2, ⟨h_orth_update, _, h_congr_update, hr⟩, by simp⟩

/-- The set 𝔡_a = `F.stableProducts a x y` of the points x and x y does not change when both points
are moved by an element ξ of R^(a+1) = `partialUnitriangularGroup (a + 1)`. -/
lemma stableProducts_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.stableProducts a (ξ * x) y = F.stableProducts a x y := by
  -- Move both lifts of a stable vector by `ξ`.
  have h_subset {ξ x : T.G} (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
      F.stableProducts a x y ⊆ F.stableProducts a (ξ * x) y := by
    rintro _ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, rfl⟩
    have h_close_mul : ((ξ * x)⁻¹.val.val *ᵥ ξ.val.val *ᵥ w,
        (ξ * x * y)⁻¹.val.val *ᵥ ξ.val.val *ᵥ w') ∈ F.closePairs := by
      simpa [mul_assoc] using h_close
    have h_stable : F.IsStable a (ξ * x) (ξ * x * y) (ξ.val.val *ᵥ w) :=
      ⟨h_orth.mulVec hξ a.val.le_succ, ξ.val.val *ᵥ w',
        h_congr.mulVec hξ a.val.le_succ a.is_lt.le, h_close_mul⟩
    exact ⟨_, h_stable, partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth⟩
  refine Subset.antisymm ?_ (h_subset hξ)
  simpa using h_subset (x := ξ * x) (inv_mem hξ)

/-- The set 𝔡_a of the points x and y, which is `F.stableProducts a x (x⁻¹ * y)`, does not change
when y alone is moved by an element ν of U_(<a) = `unipotentBelow a`. -/
lemma stableProducts_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.stableProducts a x (x⁻¹ * (ν * y)) = F.stableProducts a x (x⁻¹ * y) := by
  -- Replace the lift `w'` at the second point by `ν w'`.
  have h_subset {ν y : T.G} (hν : ν ∈ unipotentBelow a) :
      F.stableProducts a x (x⁻¹ * y) ⊆ F.stableProducts a x (x⁻¹ * (ν * y)) := by
    rintro _ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, rfl⟩
    have h_orth' : IsOrthogonalBelow a w' := h_orth.of_congrBelow h_congr a.is_lt.le
    have h_congr_mul : CongrBelow a w (ν *ᵥ w') := h_congr.trans (h_orth'.congrBelow_mulVec hν)
    exact ⟨w, ⟨h_orth, ν *ᵥ w', h_congr_mul, by simpa using h_close⟩, rfl⟩
  refine Subset.antisymm ?_ (h_subset hν)
  simpa using h_subset (y := ν * y) (inv_mem hν)

/-- For all x, y in the unitary group `T.G`, the subset 𝔡_a = `F.stableProducts a x y` of A has
nonzero finite volume. -/
@[simp]
lemma volume_stableProducts_ne_zero_ne_top :
    volume (F.stableProducts a x y) ≠ 0 ∧ volume (F.stableProducts a x y) ≠ ∞ := by
  -- The set is open, contains `0`, and lies in a continuous image of the compact closure of the set
  -- of close pairs.
  obtain ⟨-, h_zero_mem, h_compact_pairs⟩ := F.isOpen_closePairs_and_zero_mem_and_isCompact_closure
  have h_open : IsOpen (F.stableProducts a x y) :=
    isOpen_setOf_mem_stableProducts.preimage (.prodMk_right (x, y))
  have h_zero : F.IsShortFrom x (x * y) 0 := by
    simpa [IsShortFrom, Prod.mk_zero_zero] using h_zero_mem
  have h_nonempty : (F.stableProducts a x y).Nonempty :=
    ⟨0, 0, h_zero.isStable fun _ _ ↦ rfl, rfl⟩
  let f : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) → A :=
    fun w ↦ (x *ᵥ w.1 : 𝔰.BesselIndex → A) (eStar a)
  have h_compact : IsCompact (f '' closure F.closePairs) := h_compact_pairs.image (by fun_prop)
  have h_subset : F.stableProducts a x y ⊆ f '' closure F.closePairs := by
    rintro _ ⟨w, ⟨-, w', -, h_close⟩, rfl⟩
    exact ⟨_, subset_closure h_close, by simp [f]⟩
  exact ⟨h_open.measure_ne_zero _ h_nonempty,
    measure_ne_top_of_subset h_subset h_compact.measure_ne_top⟩

/-- The depth, the inverse of the volume of 𝔡_a, is nonzero. -/
lemma depth_ne_zero : F.depth a x y ≠ 0 :=
  ENNReal.inv_ne_zero.2 volume_stableProducts_ne_zero_ne_top.right

/-- The depth, the inverse of the volume of 𝔡_a, is finite. -/
lemma depth_ne_top : F.depth a x y ≠ ∞ :=
  ENNReal.inv_ne_top.2 volume_stableProducts_ne_zero_ne_top.left

/-- The depth of e_a at the points x and x y does not change when both points are moved by an
element ξ of `partialUnitriangularGroup (a + 1)`. -/
lemma depth_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.depth a (ξ * x) y = F.depth a x y := by
  rw [depth, depth, stableProducts_mul_left hξ]

/-- The depth of e_a at the points x and y does not change when y alone is moved by an element ν
of `unipotentBelow a`. -/
lemma depth_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.depth a x (x⁻¹ * (ν * y)) = F.depth a x (x⁻¹ * y) := by
  rw [depth, depth, stableProducts_unipotentBelow_mul hν]

lemma le_depth_iff {D : ℝ≥0∞} : D ≤ F.depth a x y ↔ volume (F.stableProducts a x y) ≤ D⁻¹ :=
  ENNReal.le_inv_iff_le_inv

/-- The depth of e_a is a measurable function of the pair (x, y). -/
@[fun_prop] lemma measurable_depth : Measurable ↿(F.depth a) :=
  (measurable_measure_prodMk_left isOpen_setOf_mem_stableProducts.measurableSet).inv

open U in
/-- Let X' be the span of the columns of `F.orthonormalPart`, and let W be the set of common vectors
for g, x and v: the w in X' killed by the rows of v and short from g and g x. Let φ(u) bound the
inverse volume of ⟨u, W⟩, and let σ move W to vectors orthogonal to the e_b, b < a. Then the depth
of e_a at σ g and σ g x, the inverse volume of `F.stableProducts a (σ * g) x`, is at most φ(y_X),
where y = σ⁻¹ e_a = `orbitPoint a.castSucc σ` and y_X is the vector of the products of the basis
vectors of X' with y. -/
lemma IsCommonBound.depth_le {v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A}
    {φ : (F.FreeIndex → A) → ℝ≥0∞} {Λ : ℝ≥0∞} {S : Size T}
    (hφ : F.IsCommonBound S Λ (F.commonVectors g x v) φ)
    (h_orth : ∀ w ∈ F.commonVectors g x v,
      IsOrthogonalBelow a (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A)) :
    F.depth a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) := by
  -- For a common vector `w`, the vector `σ w` is stable, and `⟨e_a, σ w⟩ = ⟨y, w⟩`.
  have h_mem (w : F.FreeIndex → A) (hw : w ∈ F.commonVectors g x v) :
      star (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) ⬝ᵥ w ∈
        F.stableProducts a (σ * g) x := by
    have h_short : F.IsShortFrom (σ * g) (σ * g * x) (σ *ᵥ F.orthonormalPart *ᵥ w) := by
      obtain ⟨-, hw_short⟩ := hw
      simpa [IsShortFrom, mul_assoc] using hw_short
    have h_frame : σ *ᵥ orbitPoint a.castSucc σ = Pi.single (𝔰.besselFrame a.castSucc) 1 :=
      orbitPoint_eq_iff.1 rfl
    have h_form : (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A) (eStar a) =
        star (orbitPoint a.castSucc σ) ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ w := by
      rw [← form_mulVec_mulVec σ, h_frame]
      simp [-mulVec_mulVec]
    refine ⟨_, h_short.isStable (h_orth w hw), h_form.trans ?_⟩
    simp only [star_mulVec_dotProduct, conjTranspose_conjTranspose,
      IsHermitianUnit.conjTranspose_eq]
  refine le_trans ?_ (hφ.inv_volume_le _)
  rw [depth]
  gcongr
  rintro _ ⟨w, hw, rfl⟩
  exact h_mem w hw

/-- The weight of length a + 1 is the weight of length a times depth^(-s) of e_a, where
s = `F.volumeExponent`. -/
lemma depthWeight_succ :
    F.depthWeight (a + 1) x y = F.depthWeight a x y * (F.depth a x y)⁻¹ ^ F.volumeExponent := by
  simp [depthWeight, filter_gt_eq_Iio, prod_Iio_mul_eq_prod_Iic, filter_ge_eq_Iic]

/-- The weight of length j, the product of the powers depth^(-s), is nonzero and finite. -/
@[simp] lemma depthWeight_ne_zero_and_ne_top :
    F.depthWeight j x y ≠ 0 ∧ F.depthWeight j x y ≠ ∞ := by
  simp [depthWeight, depth_ne_zero, depth_ne_top, prod_ne_top, prod_eq_zero_iff]

/-- The quotient of the weights of lengths a and a + 1 is the s-th power of the depth of e_a, where
s = `F.volumeExponent`. -/
lemma depthWeight_div_succ :
    F.depthWeight a x y / F.depthWeight (a + 1) x y = F.depth a x y ^ F.volumeExponent := by
  simp [depthWeight_succ, division_def, ENNReal.mul_inv, ENNReal.mul_inv_cancel_left,
    ENNReal.inv_pow]

/-- The weight of length j at the points x and x y does not change when both points are moved by an
element ξ of `partialUnitriangularGroup j`. -/
@[simp] lemma depthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.depthWeight j (ξ * x) y = F.depthWeight j x y := by
  refine prod_congr rfl fun a ha ↦ ?_
  have h_succ : ξ ∈ partialUnitriangularGroup (a + 1) := by grind
  rw [depth_mul_left h_succ]

/-- The function `F.invDepthWeight j x`, the inverse of the weight of length j on the points near at
j and zero elsewhere, is left invariant under `partialUnitriangularGroup j`. -/
@[simp]
lemma invDepthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.invDepthWeight j x (ξ * g) = F.invDepthWeight j x g := by
  classical
  simp [invDepthWeight, indicator, h]

end PlaceData

/-- The weight of length j is a measurable function of the pair (x, y). -/
@[fun_prop] lemma measurable_depthWeight : Measurable ↿(F.depthWeight j) := by
  change Measurable fun r : T.G × T.G ↦
    ∏ a : Fin 𝔰.ϱ with a.val < j, (F.depth a r.1 r.2)⁻¹ ^ F.volumeExponent
  exact measurable_prod _ fun a _ ↦ (F.measurable_depth (a := a)).inv.pow_const _

/-- The function `F.invDepthWeight j x`, the inverse of the weight of length j on the points near at
j and zero elsewhere, is measurable. -/
@[fun_prop]
lemma PlaceData.measurable_invDepthWeight : Measurable (F.invDepthWeight j x) :=
  .indicator (by fun_prop) measurableSet_isNear

end New.Floors

namespace New.Floors.Gauge

open Matrix MeasureTheory BesselIndex ENNReal Fintype FloorGroups ProbabilityTheory Size Set
  PlaceData U
  Place Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x : T.G} (a : Fin 𝔰.ϱ) {p : ℕ → Aˣ}

/-- A combination of the orthonormal vectors, the columns of `F.orthonormalPart`, is orthogonal to
the frame vectors e_b with b < l and b < ϱ. -/
lemma isOrthogonalBelow_orthonormalPart_mulVec {l : ℕ} (w : F.FreeIndex → A) :
    IsOrthogonalBelow l (F.orthonormalPart *ᵥ w) :=
  fun b _ ↦ by simp

/-- Deep vectors are rare. For x in the set `F.positions` and every g, take the s-th power of the
depth of e_a at σ g and σ g x. Integrate it for the measure `F.floorMeasure a` in σ, over the σ with
σ g near at a + 1. The integral is at most Λ^(10⁴ n) (`F.FloorMassLe`), where Λ = `Γ.loss` is the
constant of the gauge and n = `𝔰.n`. -/
lemma floorMassLe_depth_pow (hx : x ∈ F.positions) :
    F.FloorMassLe a (Γ.loss ^ (10 ^ 4 * 𝔰.n)) fun g : T.G ↦ F.depth a g x ^ F.volumeExponent := by
  -- For `g` in the box `F.boxSet` the depth at `σ * g` is at most `φ(y_X)`, where `y = σ⁻¹ e_a`.
  refine Γ.floorMassLe_of_chart (b := a.castSucc) (fun ξ hξ g ↦ ?_) fun g hg ↦ ?_
  · simp only [depth_mul_left hξ]
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors g x 0) φ := Γ.exists_commonBound g hg x hx 0
  have hφ_meas : Measurable φ := hφ.measurable
  have h_depth (σ : T.G) (hσ : σ ∈ floorGroup a) :
      F.depth a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) :=
    hφ.depth_le fun w _ ↦ (isOrthogonalBelow_orthonormalPart_mulVec w).mulVec
      (mem_partialUnitriangularGroup_of_mem_floorGroup hσ) le_rfl
  let Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞ :=
    fun v ↦ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ v) ^ F.volumeExponent
  -- The bound over size `7` on the quadric comes from the bound over size `7 + 4` on X', at the
  -- cost of a factor `Λ ^ (99 n (7 + 6))`.
  have h_free : ∫⁻ u in Γ.vecsOfSize 11, φ u ^ F.volumeExponent ≤ Γ.loss ^ (99 * 𝔰.n * 12) :=
    hφ.lintegral_le 11
  have h_quadric : ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure a.castSucc ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) :=
    calc
      _ ≤ Γ.loss ^ (99 * 𝔰.n * 13) * Γ.loss ^ (99 * 𝔰.n * 12) :=
        setLIntegral_orthonormalPart_le (j := 7) (hρ := .inr rfl) h_free
      _ = Γ.loss ^ (99 * 𝔰.n * 13 + 99 * 𝔰.n * 12) := by rw [pow_add]
      _ ≤ Γ.loss ^ (10 ^ 4 * 𝔰.n) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
  exact ⟨Ψ, h_quadric, by fun_prop, fun σ hσ ↦ pow_le_pow_left' (h_depth σ hσ) _⟩

/-- The bound Λ^(10⁶ n³) for all floors of a head together: at most n floors at Λ^(10⁶ n²) each,
with n = `𝔰.n` and Λ = `Γ.loss`, the constant of the gauge. -/
noncomputable abbrev floorsConst : ℝ≥0∞ := Γ.loss ^ (10 ^ 6 * 𝔰.n ^ 3)

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- An element g of `floorGroup l` does not change the coordinate of a vector at e_c for c < l. -/
lemma mulVec_apply_inl_of_mem_floorGroup {l : ℕ} {g : T.G} {c : Fin 𝔰.ϱ} (hg : g ∈ floorGroup l)
    (hc : c < l) (v : 𝔰.BesselIndex → A) :
    (g *ᵥ v : 𝔰.BesselIndex → A) (Sum.inl c) = v (Sum.inl c) := by
  have h_row (i : 𝔰.BesselIndex) :
      g.val (Sum.inl c) i = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (Sum.inl c) i :=
    apply_eq_one_apply_of_mem_floorGroup hg (Sum.inl c) i (.inl ⟨hc, c.is_lt⟩)
  conv_rhs => rw [← one_mulVec v]
  exact sum_congr rfl fun i _ ↦ congrArg (· * v i) (h_row i)

/-- Let the head p of length a + 1 be adapted (`Γ.IsHead`), x in `F.positions`, y in the box
`F.boxSet` and ν in `unipotentBelow a`, and write w_p for the Weyl element `weylElem (a + 1) p`. The
integral of the s-th power of the depth `F.depth a z x`, the inverse volume of
`F.stableProducts a z x`, at z = w_p n ν y, over the n in the Heisenberg group of floor a with z
near at a + 1, is at most |p_a|^(-r-1/2) Λ^(10⁶ n²). Here Λ = `Γ.loss`, the first factor is
`F.floorModulus a (p a)⁻¹`, and r = k + 1 + 2 (ϱ - a - 1). -/
lemma lintegral_depth_pow_section_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, {z : T.G | F.IsNear (a + 1) z}.indicator
        (fun z : T.G ↦ F.depth a z x ^ F.volumeExponent) (weylElem (a + 1) p * (n * ν) * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by
  -- The vector `(w_p n ν)⁻¹ e_a` is a lift of a point `z` of the section `⟨e_a, z⟩ = star (p a)`.
  -- Its depth is at most `φ(z_X)`, for the common vectors orthogonal to the earlier vectors
  -- `(w_p n ν)⁻¹ e_b`, which are multiples of the `ν⁻¹ e*_b`.
  let forms : Matrix (Fin 𝔰.ϱ) F.FreeIndex A := (ν.val.val * F.orthonormalPart).toRows₁
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors y x forms) φ :=
        Γ.exists_commonBound y hy x hx forms
  have hφ_meas : Measurable φ := hφ.measurable
  let c : Aˣ := star (p a)
  have h_depth (n : T.G) (hn : n ∈ floorUnipotent a) :
      F.depth a (weylElem (a + 1) p * (n * ν) * y) x ≤
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ sectionPoint a c.val n) := by
    have hn_floor : n ∈ floorGroup a := (Subgroup.mem_inf.1 hn).left
    have h_orth (w : F.FreeIndex → A) (hw : w ∈ F.commonVectors y x forms) :
        IsOrthogonalBelow a ((weylElem (a + 1) p * (n * ν) : T.G) *ᵥ F.orthonormalPart *ᵥ w :
          𝔰.BesselIndex → A) := by
      intro b hb
      have hw_ker : forms *ᵥ w = 0 := hw.left
      have h_zero : (ν *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A) (Sum.inl b) = 0 := by
        rw [mulVec_mulVec]
        exact congrFun hw_ker b
      have h_assoc : (weylElem (a + 1) p * (n * ν)).val.val *ᵥ F.orthonormalPart *ᵥ w =
          (weylElem (a + 1) p : T.G).val.val *ᵥ n.val.val *ᵥ ν.val.val *ᵥ
            F.orthonormalPart *ᵥ w := by
        simp only [mulVec_mulVec, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [h_assoc, weylElem_mulVec_eStar (hb.trans a.val.lt_succ_self),
        mulVec_apply_inl_of_mem_floorGroup hn_floor hb, h_zero, mul_zero]
    exact (hφ.depth_le h_orth).trans_eq (congrArg φ
      ((congrBelow_sectionPoint_orbitPoint hn_floor hν).orthonormalPart_conjTranspose_mulVec_eq
        a.is_lt.le))
  let Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞ := (Γ.vecsOfSize (20 * 𝔰.n)).indicator fun z ↦
    φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ z) ^ F.volumeExponent
  have hΨ : Measurable Ψ := .indicator (by fun_prop) measurableSet_vecsOfSize
  have h_point (n : T.G) (hn : n ∈ floorUnipotent a) :
      {z : T.G | F.IsNear (a + 1) z}.indicator (fun z : T.G ↦ F.depth a z x ^ F.volumeExponent)
        (weylElem (a + 1) p * (n * ν) * y) ≤ Ψ (sectionPoint a c.val n) := by
    refine indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
    have h_size : sectionPoint a c.val n ∈ Γ.vecsOfSize (20 * 𝔰.n) :=
      sectionPoint_mem_vecsOfSize_of_isNear hp hy hn hν h_near
    simp only [Ψ, indicator_of_mem h_size]
    exact pow_le_pow_left' (h_depth n hn) _
  have h_section : ∫⁻ z, Ψ z ∂sectionMeasure T a c ≤
      modulus (p a)⁻¹.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by
    have h_modulus : modulus c⁻¹.val = modulus (p a)⁻¹.val := by simp [c]
    have h_exp : 20 * 𝔰.n + 3 + (99 * 𝔰.n * (20 * 𝔰.n + 7) + 99 * 𝔰.n * (20 * 𝔰.n + 5 + 1)) ≤
        10 ^ 6 * (𝔰.n * 𝔰.n) := by
      nlinarith
    grw [lintegral_indicator measurableSet_vecsOfSize,
      setLIntegral_sectionMeasure_le c (hφ.lintegral_le (20 * 𝔰.n + 5)), ← pow_add, ← pow_add,
      h_modulus, pow_le_pow_right₀ Γ.one_le_loss h_exp]
  have h_heisenberg : ∫⁻ n, Ψ (sectionPoint a c.val n) ∂heisenbergMeasure (T := T) a =
      modulus (p a)⁻¹.val ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) * ∫⁻ z, Ψ z ∂sectionMeasure T a c := by
    simp [sectionMeasure, lintegral_map hΨ (measurable_sectionPoint _), c, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel]
  grw [lintegral_le_of_ae_imp ae_mem_floorUnipotent h_point, h_heisenberg, h_section, floorModulus,
    mul_assoc]

/-- For z near at j, `F.invDepthWeight j x z` is the product over the floors l < j of the s-th
powers, s = `F.volumeExponent`, of the depths of e_l at z and z x. Let the head p of length a + 1 be
adapted (`Γ.IsHead`), x in `F.positions`, y in the box `F.boxSet` and ν in `unipotentBelow a`. The
integral over the n in the Heisenberg group of floor a of the inverse weight of length a + 1 at
`weylElem (a + 1) p` n ν y is at most the inverse weight of length a at `weylElem a p` ν y, times
`F.floorModulus a (p a)⁻¹` and the power 10⁶ `𝔰.n`² of the constant `Γ.loss` of the gauge. -/
lemma lintegral_invDepthWeight_succ_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (n * ν * y)) ∂heisenbergMeasure a ≤
      F.invDepthWeight a x (weylElem a p * (ν * y)) *
        (F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n))) := by
  have h_near_meas : MeasurableSet {z : T.G | F.IsNear (a + 1) z} := measurableSet_isNear
  have h_split (n : T.G) (hn : n ∈ floorUnipotent a) :
      F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (n * ν * y)) ≤
        F.invDepthWeight a x (weylElem a p * (ν * y)) * {z : T.G | F.IsNear (a + 1) z}.indicator
          (fun z : T.G ↦ F.depth a z x ^ F.volumeExponent) (weylElem (a + 1) p * (n * ν) * y) := by
    rw [← mul_assoc]
    set z : T.G := weylElem (a + 1) p * (n * ν) * y with hz
    -- the weight of length `a` does not see the new Weyl and Heisenberg factors
    have h_lower : F.invDepthWeight a x z = F.invDepthWeight a x (weylElem a p * (ν * y)) := by
      simp [hz, weylElem_succ, weylElem_mul_left_comm, Subgroup.mem_inf.mp hn, mul_assoc]
    rw [← h_lower]
    obtain h_far | h_near := em' (F.IsNear (a + 1) z)
    · simp [invDepthWeight, h_far]
    · simp [invDepthWeight, h_near, h_near.anti a.val.le_succ, depthWeight_succ, ENNReal.mul_inv,
        ENNReal.inv_pow]
  grw [lintegral_le_of_ae_imp ae_mem_floorUnipotent h_split, lintegral_const_mul _ (by fun_prop),
    Γ.lintegral_depth_pow_section_le a hp hx hy hν]

/-- The integral of the inverse weight. Let the head p of length j ≤ ϱ be adapted (`Γ.IsHead`), x a
position and g near at j (ξ g lies in the box for some ξ in `partialUnitriangularGroup j`). Let
w_p = `weylElem j p`. The integral of the inverse weight `F.invDepthWeight j x` at w_p ν g, for the
convolution of the Heisenberg measures of the floors below j in the variable ν, is at most
`Γ.floorsConst` = Λ^(10⁶ n³) times the product over a < j of the
|p_a|^(-r_a-1/2) = `F.floorModulus a (p a)⁻¹`. -/
lemma lintegral_invDepthWeight_le {g : T.G} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, F.invDepthWeight j x (weylElem j p * (ν * g)) ∂ascConv heisenbergMeasure j ≤
      (∏ a ∈ Finset.range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst := by
  -- Move `g` into the box `F.boxSet`, then use induction on the length of the head.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  obtain ⟨γ, hγ, n, hn, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ n ∈ unipotentBelow j, ξ = γ * n :=
    exists_floorGroup_mul_unipotentBelow hξ
  have h_floors (a : ℕ) (ha : a ≤ j) :
      ∫⁻ ν, F.invDepthWeight a x (weylElem a p * (ν * (γ * n * g))) ∂ascConv heisenbergMeasure a ≤
        (∏ l ∈ .range a, F.floorModulus l (p l)⁻¹) * Γ.loss ^ (10 ^ 6 * (𝔰.n * (𝔰.n * a))) := by
    induction a with
    | zero => simp [invDepthWeight, depthWeight, ascConv, indicator_apply_le']
    | succ a ih =>
      lift a to Fin 𝔰.ϱ using ha.trans hj
      have hp_succ : Γ.IsHead (a + 1) p := fun l hl ↦ hp l (hl.trans ha)
      calc
        _ = ∫⁻ ν, ∫⁻ u, F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (u * ν * (γ * n * g)))
              ∂heisenbergMeasure a ∂ascConv heisenbergMeasure a := by
          rw [ascConv_heisenbergMeasure_succ, lintegral_mconv_symm (by fun_prop)]
        _ ≤ ∫⁻ ν, F.invDepthWeight a x (weylElem a p * (ν * (γ * n * g))) *
              (F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)))
              ∂ascConv heisenbergMeasure a :=
          lintegral_le_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦
            Γ.lintegral_invDepthWeight_succ_le a hp_succ hx h_box hν
        _ ≤ _ := by
          grw [lintegral_mul_const _ (by fun_prop), ih (by lia), prod_range_succ]
          exact le_of_eq (by ring)
  have h_right_inv : ascConv heisenbergMeasure j ∗ₘ .dirac n = ascConv heisenbergMeasure j :=
    (ascConv_heisenbergMeasure_invariant hn).left
  calc ∫⁻ ν, F.invDepthWeight j x (weylElem j p * (ν * g)) ∂ascConv heisenbergMeasure j
    _ = ∫⁻ ν, F.invDepthWeight j x (weylElem j p * (γ⁻¹ * ν * γ * n * g))
          ∂ascConv heisenbergMeasure j := by
      -- the measure is invariant under `n` and under conjugation by `γ`
      conv_lhs => rw [← h_right_inv, lintegral_mconv_dirac,
        lintegral_eq_of_dirac_mconv_eq (ascConv_heisenbergMeasure_dirac_comm γ hγ)]
    _ = ∫⁻ ν, F.invDepthWeight j x (weylElem j p * (ν * (γ * n * g))) ∂ascConv heisenbergMeasure
      j := by
      -- `γ⁻¹` commutes with `weylElem j p` and does not change the weight
      simp [weylElem_mul_left_comm, hγ, mul_assoc]
    _ ≤ (∏ l ∈ .range j, F.floorModulus l (p l)⁻¹) * Γ.loss ^ (10 ^ 6 * (𝔰.n * (𝔰.n * j))) :=
      h_floors j le_rfl
    _ ≤ _ := by
      have hj_le : j ≤ 𝔰.n := hj.step
      grw [floorsConst, pow_three, ← Nat.mul_le_mul_left _ hj_le]
      exact Γ.one_le_loss

/-- Let the head p of length j ≤ ϱ be adapted, x a position and j ≤ b. Let Φ be measurable, left
invariant under `partialUnitriangularGroup b` and zero off the points near at b. Integrate Φ(g)
times the inverse weight at `weylElem j p * g` against the convolution of the Heisenberg measures of
the floors below j with a measure ρ. The result is at most the product over a < j of the
`F.floorModulus a (p a)⁻¹`, times `Γ.floorsConst`, times the integral of Φ against ρ. -/
lemma lintegral_mul_invDepthWeight_le {b : ℕ} {Φ : T.G → ℝ≥0∞} {ρ : Measure T.G} [SFinite ρ]
    (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hx : x ∈ F.positions) (hjb : j ≤ b)
    (hΦ : (partialUnitriangularGroup b).FixesLeft Φ ∧ ∀ g : T.G, ¬F.IsNear b g → Φ g = 0)
    (hΦ_meas : Measurable Φ) :
    ∫⁻ g : T.G, Φ g * F.invDepthWeight j x (weylElem j p * g) ∂ascConv heisenbergMeasure j ∗ₘ ρ ≤
      (∏ a ∈ Finset.range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst * ∫⁻ g : T.G, Φ g ∂ρ := by
  obtain ⟨hΦ_inv, hΦ_zero⟩ := hΦ
  rw [lintegral_mconv_symm (by fun_prop), mul_comm, ← lintegral_mul_const _ hΦ_meas]
  gcongr with y
  have h_pull (ν : T.G) (hν : ν ∈ unipotentBelow j) :
      Φ (ν * y) * F.invDepthWeight j x (weylElem j p * (ν * y)) =
        Φ y * F.invDepthWeight j x (weylElem j p * (ν * y)) := by
    rw [hΦ_inv ν (unipotentBelow_le_partialUnitriangularGroup hν)]
  rw [lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow h_pull,
    lintegral_const_mul _ (by fun_prop)]
  by_cases h_near : F.IsNear b y
  · grw [Γ.lintegral_invDepthWeight_le hj hp hx (h_near.anti hjb)]
  · simp [hΦ_zero y h_near]

/-- The cost of floor l on the position ball: |M|^(r_l+1/2) c^(rank X') Λ^(4900 n), where
|M|^(r_l+1/2) = `F.floorModulus l`, c = `P.kernelBound` and X' has the basis `F.FreeIndex`. -/
noncomputable abbrev floorConst (l : ℕ) : ℝ≥0∞ :=
  F.floorModulus l * P.kernelBound ^ Fintype.card F.FreeIndex * Γ.loss ^ (4900 * 𝔰.n)

/-- An identity for the Heisenberg group of floor a. Let ⟨·, ·⟩ be the form of `T.splitGram`. For
t = (ω, β) let n = `P.heisenbergElem a t`, with ω extended by zero. Let ζ, ζ' be congruent modulo
the e_b, b < a, and let o be orthogonal to the e_b, b ≤ a. Then ⟨ζ, o⟩ - ⟨n⁻¹ ζ', o⟩ is the
conjugate of ⟨e_a, ζ⟩ = `ζ (eStar a)` times ⟨ω, o⟩. -/
lemma form_sub_form_heisenbergElem_inv_mulVec {ζ ζ' o : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a ζ ζ') (ho : IsOrthogonalBelow (a + 1) o)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
    star ζ ⬝ᵥ T.splitGram *ᵥ o -
        star ((P.heisenbergElem (T := T) a t)⁻¹.val.val *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star (ζ (eStar a)) * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ o := by
  set n : T.G := P.heisenbergElem a t with hn
  set ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1 with hω
  have h_move : n *ᵥ o = o - (star ω ⬝ᵥ T.splitGram *ᵥ o) • Pi.single (Sum.inl a) 1 := by
    simp [hn, hω, heisenbergElem_mulVec, ho a a.val.lt_succ_self, sub_eq_add_neg]
  have h_unitary : star ((n⁻¹ : T.G) *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star ζ' ⬝ᵥ T.splitGram *ᵥ n *ᵥ o := by
    simpa using (form_mulVec_mulVec n ((n⁻¹ : T.G) *ᵥ ζ') o).symm
  have h_lift : star ζ' ⬝ᵥ T.splitGram *ᵥ o = star ζ ⬝ᵥ T.splitGram *ᵥ o :=
    h_congr.form_eq_left (fun b hb ↦ ho b (hb.trans a.val.lt_succ_self)) a.isLt.le
  have h_frame : star ζ' ⬝ᵥ T.splitGram *ᵥ Pi.single (Sum.inl a) 1 = star (ζ (eStar a)) := by
    simp [splitGram_col, h_congr.apply_eStar a.isLt.le]
  rw [h_unitary, h_move, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, h_lift, h_frame]
  simp [mul_comm]

/-- The translates under U_(<l) of the points that are close to g: the z for which g⁻¹ ν z is a
close position for some ν in U_(<l). -/
def closeBelow (l : ℕ) (g : T.G) : Set T.G :=
  {z : T.G | ∃ ν ∈ unipotentBelow l, g⁻¹ * (ν * z) ∈ Γ.positionsOfSize}

/-- Two points of the position ball: if g lies in the box K = `F.boxSet` and x, y lie in the
position ball (`Γ.positionsOfSize`), then all entries of (g x (g y)⁻¹ - 1) / M have size 14, where
M = `F.levelUnit` is the level. -/
lemma hasMatrixSize_mul_inv_sub_one {g x y : T.G} (hg : g ∈ F.boxSet) (hx : x ∈ Γ.positionsOfSize)
    (hy : y ∈ Γ.positionsOfSize) :
    Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((g * x * (g * y)⁻¹).val.val - 1)) := by
  have hx_size : Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (x.val.val - 1)) := hx.2
  have hy_size : Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (y.val.val - 1)) := hy.2
  -- `y = M ((y - 1) / M) - (-1)` has size `3`, so `g y` has size `5` and its inverse size `9`.
  have hy_entries : Γ.HasMatrixSize 3 y.val.val := by
    intro a b
    have h_sub_one : F.levelUnit.val * (F.levelUnit⁻¹.val • (y.val.val - 1)) a b ∈ Γ.ofSize 2 :=
      Γ.mul_mem_ofSize Γ.levelUnit_mem_ofSize (hy_size a b)
    have h_neg_one : -(1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) a b ∈ Γ.ofSize 2 :=
      Γ.neg_mem_iff_and_star_mem_iff.1.2 (HasMatrixSize.one a b)
    simpa using sub_mem_ofSize h_sub_one h_neg_one
  have h_inv : Γ.HasMatrixSize 9 (g * y)⁻¹.val.val :=
    HasMatrixSize.inv (x := g * y) ((Γ.hasMatrixSize_boxSet hg).mul hy_entries)
  have h_diff : Γ.HasMatrixSize 4
      (g.val.val * (F.levelUnit⁻¹.val • (x.val.val - 1) - F.levelUnit⁻¹.val • (y.val.val - 1))) :=
    (Γ.hasMatrixSize_boxSet hg).mul (hx_size.sub hy_size)
  -- The matrix is `g ((x - 1) / M - (y - 1) / M) (g y)⁻¹`, of size `4 + 9 + 1`.
  simpa [mul_assoc, smul_sub, mul_sub, sub_mul] using h_diff.mul h_inv

/-- The range of the coordinates on a Heisenberg group. Let g lie in the box `F.boxSet` and let g⁻¹
y lie in the position ball (`Γ.positionsOfSize`). Let n lie in the Heisenberg group
`floorUnipotent a` of floor a, with g⁻¹ ν n y in the position ball for some ν in `unipotentBelow a`
(`Γ.closeBelow`). Then some vector v differs from (n⁻¹ - 1) e*_a by a combination of the e_b, b < a
(`CongrBelow`), and all entries of `F.levelUnit⁻¹ • v`, that is v divided by the level
`F.levelUnit`, have size 17 for the gauge Γ (`Γ.vecsOfSize 17`). -/
lemma exists_lift_of_mem_closeBelow {g y n : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) (hn : n ∈ floorUnipotent a)
    (h_close : n * y ∈ Γ.closeBelow a g) :
    ∃ v : 𝔰.BesselIndex → A, CongrBelow a ((n⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
      F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
  -- Up to a factor in U_(<a), `n⁻¹` is the quotient `y (ν n y)⁻¹` of two points close to `g`.
  obtain ⟨ν, hν, h_pos⟩ : ∃ ν ∈ unipotentBelow a, g⁻¹ * (ν * (n * y)) ∈ Γ.positionsOfSize :=
    h_close
  obtain ⟨hn_floor, -⟩ := Subgroup.mem_inf.1 hn
  set μ : T.G := n⁻¹ * ν⁻¹ * n⁻¹⁻¹ with hμ
  have h_mem : μ ∈ unipotentBelow a := conj_mem_unipotentBelow (inv_mem hn_floor) (inv_mem hν)
  have h_quotient : g * (g⁻¹ * y) * (g * (g⁻¹ * (ν * (n * y))))⁻¹ = μ * n⁻¹ := by
    rw [hμ]
    group
  have h_size : Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((μ * n⁻¹).val.val - 1)) := by
    rw [← h_quotient]
    exact Γ.hasMatrixSize_mul_inv_sub_one hg hy h_pos
  refine ⟨((μ * n⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1,
    congrBelow_sub_one_mulVec (inv_mem hn_floor) h_mem, fun i ↦ ?_⟩
  rw [mulVec_single_one]
  -- this vector is a column of the matrix, and size `14` implies size `17`
  exact mem_ofSize_mono (h_size i (eStar a))

omit [TopologicalSpace A] [MeasureSpace A] [Fintype ι] [DecidableEq ι] P
  [IsHermitianUnit T.splitGram] in
/-- Moving a point and a vector by unitary elements: ⟨(g g⁻¹ n y)⁻¹ ζ, (g g⁻¹ y)⁻¹ o⟩ = ⟨n⁻¹ ζ, o⟩
for the form ⟨·, ·⟩ of `T.splitGram`. -/
lemma form_inv_mulVec_inv_mulVec_cancel (g n y : T.G) (ζ o : 𝔰.BesselIndex → A) :
    star ((g * (g⁻¹ * (n * y)))⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ (g * (g⁻¹ * y))⁻¹.val.val *ᵥ o =
      star (n⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ o := by
  rw [mul_inv_cancel_left, mul_inv_cancel_left, ← form_mulVec_mulVec y]
  simp

/-- The product of c (ω / M)_X with a vector u of X' is c̄ ⟨ω, u⟩ / M, where M = `F.levelUnit` is
the level, u is read as the combination `F.orthonormalPart *ᵥ u` of the orthonormal vectors, and
y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y`. -/
lemma star_smul_orthonormalPart_dotProduct (c : A) (ω : 𝔰.BesselIndex → A) (u : F.FreeIndex → A) :
    star (c • F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • ω) ⬝ᵥ u =
      F.levelUnit⁻¹.val * (star c * star ω ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ u) := by
  -- `mulVec_mulVec` and `fromRows_mulVec` would merge or unfold the products on the right.
  simp [star_mulVec_dotProduct, mulVec_smul, ← inverse_star_unit, star_levelUnit,
    IsHermitianUnit.conjTranspose_eq, -mulVec_mulVec, -fromRows_mulVec, mul_left_comm]

/-- Let g lie in the box `F.boxSet` and let g⁻¹ y lie in the position ball (`Γ.positionsOfSize`).
Consider the integral of depth^(-s) of e_a at the points g and n y, over the n in the Heisenberg
group of floor a (measure `heisenbergMeasure a`) with n y in `Γ.closeBelow a g`. It is at most
|M|^(r+1/2) Λ^(4600 n), where the first factor is `F.floorModulus a`, Λ = `Γ.loss`, and the n in the
exponent is `𝔰.n`. Here M = `F.levelUnit` is the level, s = `F.volumeExponent`, and r is the number
of coordinates of the vector part of that group. The inverse depth `(F.depth a z x)⁻¹` is the volume
of the products of e_a with the vectors that are stable at z and z x. -/
lemma lintegral_heisenbergMeasure_inv_depth_le {g y : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) :
    ∫⁻ n : T.G, (Γ.closeBelow a g).indicator
        (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n) := by
  -- Pair a stable vector with the vectors that are common to `g` and `y`: the inverse depth at `g`
  -- and `n(ω, β) y` is at most `φ(ω_X / M)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors g (g⁻¹ * y) 0) φ :=
        Γ.exists_commonBound g hg _ hy.left 0
  have hφ_meas : Measurable φ := hφ.measurable
  have h_depth (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      (F.depth a g (g⁻¹ * (P.heisenbergElem a t * y)))⁻¹ ≤
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • inclMatrix A Subtype.val *ᵥ
          t.1) := by
    grw [depth, inv_inv, ← hφ.volume_le]
    gcongr
    rintro _ ⟨ζ, ⟨-, ζ', h_congr, h_close⟩, rfl⟩ u ⟨-, h_short⟩
    -- the two close pairs are those of the stable vector `ζ` and of the common vector `u`
    refine ⟨_, h_close, _, h_short, ?_⟩
    -- by unitarity `g` and `y` drop out, and the identity for the Heisenberg group is left
    rw [form_mulVec_mulVec, form_inv_mulVec_inv_mulVec_cancel,
      form_sub_form_heisenbergElem_inv_mulVec a h_congr
        (isOrthogonalBelow_orthonormalPart_mulVec u),
      star_smul_orthonormalPart_dotProduct]
  have h_volume : ∫⁻ ω in Γ.vecsOfSize 17,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω) ^ F.volumeExponent ∂floorVolume a.succ ≤
      Γ.loss ^ (99 * 𝔰.n * (17 + 6)) * Γ.loss ^ (99 * 𝔰.n * (17 + 4 + 1)) :=
    setLIntegral_orthonormalPart_le (.inl rfl) (hφ.lintegral_le (17 + 4))
  -- The skew variable adds `17 + 2` to the exponent, and the sum is at most `4600 n` as `n ≥ 1`.
  rw [← one_mul (F.floorModulus a * _)]
  refine lintegral_heisenbergMeasure_le (j := 17) F.levelUnit h_volume
    fun t h_ne ↦ ?_
  have h_close : P.heisenbergElem a t * y ∈ Γ.closeBelow a g := mem_of_indicator_ne_zero h_ne
  constructor
  · exact Γ.exists_lift_of_mem_closeBelow a hg hy (heisenbergElem_mem_floorUnipotent a t) h_close
  · grw [one_mul, indicator_of_mem h_close, h_depth t]

/-- One floor of the weight `F.depthWeight`. The weight of length j is the product over the first j
vectors e_l of depth^(-s), where s = `F.volumeExponent` and the depth `F.depth` is the inverse
volume of 𝔡_l. Let g lie in the box `F.boxSet`. Suppose that C ≠ ∞ bounds, for all y, the integral
of `Γ.positionsOfSize.indicator (F.depthWeight a g)` at g⁻¹ ν y over ν. The measure in ν is
`ascConv heisenbergMeasure a`, the convolution of the Heisenberg measures of the floors below a.
Then for all y the same integral of length a + 1 is at most C |M|^(r+1/2) Λ^(4600 n). Here
|M|^(r+1/2) = `F.floorModulus a`, M = `F.levelUnit` is the level, r is the rank of the vector part
of the Heisenberg group of floor a, Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma lintegral_depthWeight_succ_le {g : T.G} {C : ℝ≥0∞} (hg : g ∈ F.boxSet) (hC_ne : C ≠ ∞)
    (hC : ∀ y : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight a g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure a ≤ C) (y : T.G) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure (a + 1) ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by
  have h_meas : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  -- Unless the integral is zero, some `g⁻¹ * (τ * y)` is a close position. Translate by `τ`.
  by_cases h_zero : ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
      (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure (a + 1) = 0
  · exact h_zero.trans_le zero_le
  obtain ⟨τ, hτ, h_ne⟩ : ∃ τ ∈ unipotentBelow (a + 1),
      Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (τ * y)) ≠ 0 :=
    exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow h_zero
  have hy : g⁻¹ * (τ * y) ∈ Γ.positionsOfSize := mem_of_indicator_ne_zero h_ne
  -- On a coset `U_(<a) z` the depth of `e_a` is constant, so it leaves the integral.
  have h_coset (z : T.G) :
      ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * z))
        ∂ascConv heisenbergMeasure a ≤ C * (Γ.closeBelow a g).indicator
          (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) z := by
    by_cases hz_zero : ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
        (g⁻¹ * (ν * z)) ∂ascConv heisenbergMeasure a = 0
    · exact hz_zero.trans_le zero_le
    obtain ⟨ν₀, hν₀, h_ne⟩ : ∃ ν₀ ∈ unipotentBelow a,
        Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν₀ * z)) ≠ 0 :=
      exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow hz_zero
    have hz : z ∈ Γ.closeBelow a g := ⟨ν₀, hν₀, mem_of_indicator_ne_zero h_ne⟩
    grw [indicator_of_mem hz, ← hC z, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_le_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
    rw [← indicator_mul_const, ← depth_unipotentBelow_mul hν]
    exact indicator_le_indicator depthWeight_succ.le
  have h_right_inv : ascConv heisenbergMeasure (a + 1) ∗ₘ .dirac τ =
      ascConv heisenbergMeasure (a + 1) :=
    (ascConv_heisenbergMeasure_invariant hτ).left
  calc
    _ = ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * τ * y))
          ∂ascConv heisenbergMeasure (a + 1) := by
      conv_lhs => rw [← h_right_inv, lintegral_mconv_dirac]
    _ = ∫⁻ n : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
          (g⁻¹ * (ν * (n * (τ * y)))) ∂ascConv heisenbergMeasure a ∂heisenbergMeasure a := by
      -- Fubini: the measure of length `a + 1` is that of length `a` convolved with floor `a`
      rw [ascConv, lintegral_mconv_symm (by fun_prop)]
      simp only [mul_assoc]
    _ ≤ ∫⁻ n : T.G, C * (Γ.closeBelow a g).indicator
          (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * (τ * y))
          ∂heisenbergMeasure a :=
      lintegral_mono fun n ↦ h_coset (n * (τ * y))
    _ ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by
      grw [lintegral_const_mul' _ _ hC_ne, Γ.lintegral_heisenbergMeasure_inv_depth_le a hg hy]

/-- The integral of the weight over the position ball. Let j ≤ ϱ and let g be near at j (ξ g lies in
the box for some ξ in `partialUnitriangularGroup j`). The weight `F.depthWeight j` is the product of
the powers depth^(-s), s = `F.volumeExponent`, over the first j frame vectors. Integrate it at the
points g and ν y, over the ν for which g⁻¹ ν y lies in the position ball (`Γ.positionsOfSize`),
against the convolution of the Heisenberg measures of the floors below j. The result is at most the
product of the constants `Γ.floorConst l`, l < j. -/
lemma lintegral_depthWeight_le (hj : j ≤ 𝔰.ϱ) (g y : T.G) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure j ≤ ∏ l ∈ Finset.range j, Γ.floorConst l := by
  -- Move both points by the element `γ * n` of `R^(j)` that takes `g` into the box `F.boxSet`,
  -- then use induction on the length.
  have h_meas : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  obtain ⟨ξ, hξ, hg⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  obtain ⟨γ, hγ, n, hn, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ n ∈ unipotentBelow j, ξ = γ * n :=
    exists_floorGroup_mul_unipotentBelow hξ
  have h_floors (a : ℕ) (ha : a ≤ 𝔰.ϱ) (y : T.G) :
      ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight a (γ * n * g)) ((γ * n * g)⁻¹ * (ν * y))
        ∂ascConv heisenbergMeasure a ≤ ∏ l ∈ .range a,
          F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) := by
    induction a generalizing y with
    | zero => simp [depthWeight, ascConv, indicator_apply_le']
    | succ a ih =>
      have h_ne_top : ∏ l ∈ .range a, F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) ≠ ∞ :=
        prod_ne_top fun l _ ↦ by simp [floorModulus, mul_eq_top, Γ.loss_ne_top]
      rw [prod_range_succ]
      exact Γ.lintegral_depthWeight_succ_le ⟨a, ha⟩ hg h_ne_top (ih (by lia)) y
  have h_left_inv : .dirac n⁻¹ ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j :=
    (ascConv_heisenbergMeasure_invariant (inv_mem hn)).right
  calc
    _ = ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (n⁻¹ * (γ⁻¹ * ν * γ) * y))
          ∂ascConv heisenbergMeasure j := by
      -- the measure is invariant under `n⁻¹` and under conjugation by `γ`
      conv_lhs => rw [← h_left_inv, lintegral_dirac_mconv,
        lintegral_eq_of_dirac_mconv_eq (ascConv_heisenbergMeasure_dirac_comm γ hγ)]
    _ = ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight j (γ * n * g))
        ((γ * n * g)⁻¹ * (ν * (γ * y))) ∂ascConv heisenbergMeasure j := by
      have h_weight : F.depthWeight j (γ * n * g) = F.depthWeight j g :=
        funext fun z ↦ depthWeight_mul_left hξ
      rw [h_weight]
      simp [mul_assoc]
    _ ≤ ∏ l ∈ .range j, F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) := h_floors j hj (γ * y)
    _ ≤ _ := by
      -- `Γ.floorConst l` has a further factor `≥ 1` and a larger exponent
      gcongr
      grw [floorConst, ← Γ.one_le_kernelBound, one_pow, mul_one]
      gcongr
      · exact Γ.one_le_loss
      · norm_num

end New.Floors.Gauge

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {g x y : T.G}

namespace Gauge

/-- One translate bounds the sizes of g and w_p⁻¹ g. Let j ≤ ϱ, let the head p of length j be
adapted (`Γ.IsHead`), and let g and w_p⁻¹ g be near at j (`F.IsNear`: a translate by an element of
`partialUnitriangularGroup j` lies in the box), where w_p = `weylElem j p`. Then for some σ in
`floorGroup j` the entries of σ g have size 60 n² and those of σ w_p⁻¹ g have size 99 n²
(`Γ.HasMatrixSize`), where n = `𝔰.n`. -/
lemma exists_hasMatrixSize_of_isNear (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hg : F.IsNear j g)
    (h_near : F.IsNear j ((weylElem j p)⁻¹ * g)) :
    ∃ σ ∈ floorGroup j,
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (σ * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).val.val := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := hg
  obtain ⟨σ, hσ, ν, hν, rfl⟩ : ∃ σ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, ξ = σ * ν :=
    exists_floorGroup_mul_unipotentBelow hξ
  -- Apply `hasMatrixSize_of_isHead` to `σ * g` and `σ * ν * σ⁻¹`; `σ` commutes with `weylElem j p`.
  have h_comm : σ * ((weylElem j p)⁻¹ * g) = (weylElem j p)⁻¹ * (σ * g) :=
    (weylElem_mul_left_comm hσ).right.symm
  have h_conj : σ * ν * σ⁻¹ ∈ T.unipotentBelow j := conj_mem_unipotentBelow hσ hν
  have h_conj_box : σ * ν * σ⁻¹ * (σ * g) ∈ F.boxSet := by simpa using h_box
  rw [← isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hσ), h_comm] at h_near
  refine ⟨σ, hσ, ?_⟩
  rw [h_comm]
  exact hasMatrixSize_of_isHead Γ.hasMatrixSize_boxSet hj h_near
    ⟨unipotentBelow_le_partialUnitriangularGroup h_conj, h_conj_box⟩ hp h_conj

/-- Let the unit c lie in 𝔡_a = `F.stableProducts a x y`, the set of products ⟨e_a, ω⟩ with the
vectors ω that are stable at x and x y, and let c⁻¹ have size 1. Then e_a has a short dual of size 5
for the points x and x y modulo the level `F.levelUnit` (`Γ.HasShortDual`): divide a stable vector
by its product c with e_a. -/
lemma hasShortDual_of_mem_stableProducts {c : Aˣ} (hc : ↑c ∈ F.stableProducts a x y)
    (hc_size : ↑c⁻¹ ∈ Γ.ofSize 1) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by
  obtain ⟨ω, ⟨h_orth, ω', h_congr, h_close⟩, hω⟩ :
      ∃ ω : 𝔰.BesselIndex → A, F.IsStable a x (x * y) ω ∧ ω (eStar a) = c := hc
  obtain ⟨h_len, h_agree⟩ : x⁻¹.val.val *ᵥ ω ∈ Γ.vecsOfSize 1 ∧
      F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - (x * y)⁻¹.val.val *ᵥ ω') ∈ Γ.vecsOfSize 1 :=
    Γ.mem_vecsOfSize_of_mem_closePairs h_close
  refine ⟨c⁻¹.val • ω, h_orth.smul _, by simp [hω], ?_, c⁻¹.val • ω', h_congr.smul _, ?_⟩
  · simpa only [LengthLeAt, mulVec_smul] using
      mem_vecsOfSize_mono (smul_mem_vecsOfSize hc_size h_len)
  · simpa only [mulVec_smul, ← smul_sub, smul_comm F.levelUnit⁻¹.val] using
      mem_vecsOfSize_mono (smul_mem_vecsOfSize hc_size h_agree)

/-- Let u x and v y lie in the box `F.boxSet`, with u, v in the Bessel unipotent group `T.besselU`,
and let (v y - u x) / `F.levelUnit` have size 2 for Γ (`Γ.HasMatrixSize`). Then the lengths read at
x and y differ by at most size 9 modulo the level `F.levelUnit` (`Γ.GaugesDifferLe`): if ω is
orthogonal to all e_b, b < ϱ, and x⁻¹ ω has size i, then (x⁻¹ ω - y⁻¹ ω') / `F.levelUnit` has size
i + 9 for some ω' congruent to ω modulo the e_b. -/
lemma gaugesDifferLe_last_quotient_of_close {u v : T.G} (hu : u ∈ T.besselU) (hv : v ∈ T.besselU)
    (_hx : u * x ∈ F.boxSet) (hy : v * y ∈ F.boxSet)
    (h_close : Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) :
    Γ.GaugesDifferLe F.levelUnit x y 𝔰.ϱ 9 := by
  -- The lift is `v⁻¹ u ω`, and `x⁻¹ ω - y⁻¹ v⁻¹ u ω = (v y)⁻¹ (v y - u x) x⁻¹ ω`.
  intro i ω hω hω_len
  have h_mem : v⁻¹ * u ∈ unipotentBelow 𝔰.ϱ :=
    (unipotentBelow_eq_besselU .refl).ge (mul_mem (inv_mem hv) hu)
  refine ⟨(v⁻¹ * u).val.val *ᵥ ω, hω.congrBelow_mulVec h_mem, ?_⟩
  have h_eq : F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - y⁻¹.val.val *ᵥ (v⁻¹ * u).val.val *ᵥ ω) =
      ((v * y)⁻¹.val.val * (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) *ᵥ
        x⁻¹.val.val *ᵥ ω := by
    simp [smul_mulVec, sub_mulVec, mul_sub, sub_mul, mul_assoc, smul_sub]
  rw [h_eq]
  have h_size : Γ.HasMatrixSize 1 (v * y).val.val := Γ.hasMatrixSize_boxSet hy
  exact mem_vecsOfSize_mono ((h_size.inv.mul h_close).mulVec hω_len)

/-- Bounded depths bound the position. Let u x and v x y lie in the box `F.boxSet` for some u, v in
the Bessel unipotent group `T.besselU`, with (v x y - u x) / `F.levelUnit` of size 2, where
`F.levelUnit` is the level. If each set 𝔡_a = `F.stableProducts a x y` contains a unit whose inverse
has size 1, then (y - 1) / `F.levelUnit` has size 99 n (`Γ.HasMatrixSize`), where n = `𝔰.n`. -/
lemma hasMatrixSize_sub_one_of_forall_stableProducts
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by
  -- The frame is balanced at both points. Descend from Y^(ϱ) to the whole space.
  obtain ⟨u, hu, v, hv, hx, hy, h_close⟩ := h_pair
  have h_near_x : F.IsNear 𝔰.ϱ x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hx⟩
  have h_near_y : F.IsNear 𝔰.ϱ (x * y) := ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, hy⟩
  have h_dual (a : Fin 𝔰.ϱ) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by
    obtain ⟨c, hc, hc_size⟩ : ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := h_unit a
    exact hasShortDual_of_mem_stableProducts hc hc_size
  have h_top : Γ.GaugesDifferLe F.levelUnit x (x * y) 𝔰.ϱ 9 :=
    gaugesDifferLe_last_quotient_of_close hu hv hx hy h_close
  -- Each floor costs `4 * 5 + 12`, and `9 + 32 ϱ` leaves room below `99 n`.
  have h_differ : Γ.GaugesDifferLe F.levelUnit x (x * y) 0 (9 + (4 * 5 + 12) * 𝔰.ϱ) :=
    h_top.on_whole_space_of_hasShortDual F.star_levelUnit Γ.levelUnit_mem_ofSize le_rfl
      (fun a ha ↦ (isBalanced_of_isNear h_near_x ha).inducedLengthLe)
      (fun a ha ↦ (isBalanced_of_isNear h_near_y ha).inducedLengthLe) fun a _ ↦ h_dual a
  exact (h_differ.hasMatrixSize_sub_one F.star_levelUnit).mono

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let j ≤ ϱ, let the heads p, q of length j be adapted (`Γ.IsHead`), and let the inverse of the
level `F.levelUnit` have size 1 (`Γ.ofSize 1`). Let x, x y, w_p⁻¹ x and w_q⁻¹ x y be near at j
(`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. Then for a < j the set
𝔡_a = `F.stableProducts a x y` contains a unit c whose inverse has size 10 n, that is, lies in
`Γ.ofSize (10 * 𝔰.n)`. -/
lemma exists_unit_mem_stableProducts_of_isHead {q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (hM : ↑F.levelUnit⁻¹ ∈ Γ.ofSize 1) (hx : F.IsNear j x)
    (hy : F.IsNear j (x * y)) (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y))) (ha : a < j) :
    ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize (10 * 𝔰.n) := by
  -- At `z = x` and `z = x y` the vector `z⁻¹ e*_a` has size `8 ϱ + 7`, so a small multiple of
  -- `e*_a` is short from both points.
  have h_len {z : T.G} {r : ℕ → Aˣ} (hr : Γ.IsHead j r) (hz : F.IsNear j z)
      (h_near : F.IsNear j ((weylElem j r)⁻¹ * z)) :
      Γ.LengthLeAt z (8 * 𝔰.ϱ + 7) (Pi.single (eStar a) 1) := by
    obtain ⟨s, hs, h_box⟩ : ∃ s ∈ partialUnitriangularGroup j, s * z ∈ F.boxSet := hz
    have h_col : s.val.val *ᵥ Pi.single (eStar a) 1 ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 1) :=
      dual_mem_vecsOfSize Γ.hasMatrixSize_boxSet hj h_near ⟨hs, h_box⟩ hr ha
    have h_eq : z⁻¹.val.val *ᵥ Pi.single (eStar a) 1 =
        (s * z)⁻¹.val.val *ᵥ s.val.val *ᵥ Pi.single (eStar a) 1 := by
      rw [mulVec_mulVec]
      simp [mul_assoc]
    rw [LengthLeAt, h_eq]
    exact mem_vecsOfSize_mono ((Γ.hasMatrixSize_boxSet h_box).inv.mulVec h_col)
  obtain ⟨c, hc_size, hc⟩ : ∃ c : Aˣ, ↑c⁻¹ ∈ Γ.ofSize (8 * 𝔰.ϱ + 7 + 2) ∧
      ∀ ω₁ ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 7), ∀ ω₂ ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 7),
        (c.val • ω₁, c.val • ω₂) ∈ F.closePairs :=
    Γ.exists_unit_smul_mem_closePairs (8 * 𝔰.ϱ + 7) hM
  let ω : 𝔰.BesselIndex → A := c.val • Pi.single (eStar a) 1
  have h_short : F.IsShortFrom x (x * y) ω := by
    simpa only [ω, IsShortFrom, mulVec_smul] using
      hc _ (h_len hp hx h_near_x) _ (h_len hq hy h_near_y)
  have h_orth : IsOrthogonalBelow a ω := fun b hb ↦ by
    have h_ne : b ≠ a := Fin.ne_of_lt hb
    simp [ω, h_ne]
  exact ⟨c, ⟨ω, h_short.isStable h_orth, by simp [ω]⟩, mem_ofSize_mono hc_size⟩

/-- Let j ≤ `𝔰.ϱ` and let the heads p, q of length j be adapted to the gauge S. If j ≠ 0, let the
inverse of the level M = `F.levelUnit` have size 1 for S (`hM`), and let the numbers of size 10
`𝔰.n` for S have size 1 for Γ (`hS`). Let u x and v x y lie in the box `F.boxSet` for some u, v in
the Bessel unipotent group `T.besselU`, with (v x y - u x) / M of size 2. Let w_p⁻¹ x and w_q⁻¹ x y
be near at j (`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. If each
𝔡_a = `F.stableProducts a x y` with a ≥ j contains a unit whose inverse has size 1, then (y - 1) / M
has size 99 `𝔰.n`. Sizes refer to Γ unless S is named. -/
lemma hasMatrixSize_sub_one_of_stableProducts {q : ℕ → Aˣ} (S : Gauge F) (hj : j ≤ 𝔰.ϱ)
    (hp : S.IsHead j p) (hq : S.IsHead j q) (hM : j ≠ 0 → ↑F.levelUnit⁻¹ ∈ S.ofSize 1)
    (hS : j ≠ 0 → S.ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1)
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, j ≤ a.val →
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by
  -- Below `j` the heads provide the units, from `j` on the hypothesis `h_unit` does.
  refine hasMatrixSize_sub_one_of_forall_stableProducts h_pair fun a ↦ ?_
  by_cases ha : a < j
  · obtain ⟨u, hu, v, hv, hx, hy, -⟩ := h_pair
    have hj_ne : j ≠ 0 := by lia
    have hx_near : F.IsNear j x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hx⟩
    have hy_near : F.IsNear j (x * y) := ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, hy⟩
    obtain ⟨c, hc, hc_size⟩ : ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ S.ofSize (10 * 𝔰.n) :=
      S.exists_unit_mem_stableProducts_of_isHead hj hp hq (hM hj_ne) hx_near hy_near h_near_x
        h_near_y ha
    exact ⟨c, hc, hS hj_ne hc_size⟩
  · exact h_unit a (by lia)

end Gauge

end New.Floors

end GrhPort3

-- New.Spanning.Frames.Densities
section GrhPort4

/-!
# The densities as integrals over pairs of frames

For a cut Bessel function `W` and two heads (sequences of units `p`, `q`), the form of floor `j` is
a density times an integral, over a position `x` and two frames, of a weighted product of two
correlations. The file defines these forms and their majorants, and proves the descent from one
floor to the next.

Notions from other files:
* `F : PlaceData ι T m` is the data of a place: the measures of the floors, the level `F.levelUnit`
  and the compact set `F.boxSet` (the box) of the unitary group `T.G`; a `Gauge F` is a notion of
  size with a number Λ = `Γ.loss` whose powers bound moduli and volumes.
* G^(l) = `floorGroup l` and R^(l) = `partialUnitriangularGroup l` are the subgroups described in
  `New.Spanning.Frames.Lengths`, and 𝖴 = `T.besselU` is the Bessel unipotent group. A point `g` is
  near at `j` (`F.IsNear j g`) if R^(j) g meets the box.
* θ_j = `F.floorMeasure j` is the measure of floor `j`, 𝗆_j = `F.partialGroupMeasure 0 j` the
  convolution of the Heisenberg and floor measures of the floors below `j`, and 𝖬 = `F.groupMeasure`
  that of all floors.
* `F.partialCorrelation j k g y` is the correlation from floor `j` on, the integral of
  `k (σ g) (σ y)` against `F.quotientMeasureFrom j`, the convolution of the θ_l with l ≥ j.
* w_p = `weylElem j p` is the Weyl element of the first `j` hyperbolic pairs with the entries `p a`,
  and `weylRatio j p q` is the diagonal element w_q⁻¹ w_p.

## Main definitions and results

* `New.Floors.PlaceData.IsCut`, `New.Floors.PlaceData.floorForm`,
  `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the forms and
  their majorants.
* `New.Floors.Gauge.inner_besselOrbitalIntegral`: the product of two orbital integrals as a double
  integral.
* `New.Floors.Gauge.isPairingKernel_frameCorrelation`: the rules for correlations.
* `New.Floors.PlaceData.floorForm_zero_eq_integral`: the mass: the form of floor 0 is the integral
  of a square.
* `New.Floors.Gauge.integral_weight_mul_floorForm_succ`,
  `New.Floors.Gauge.integral_psi_mul_floorForm_succ`: descent from one floor to the next.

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
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

section

/-- The density κ_j of two sequences of units `p`, `q`: the product over `a < j` of
`modulus (p a * q a) ^ (d a / 2)` with `d a = 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))`. The power `d a / 2` is
written as the `d a`-th power of a square root. -/
def PlaceData.headDensity (_ : PlaceData ι T m) : ℝ≥0∞ :=
  ∏ a ∈ .range j, (P.modulus (p a * q a) ^ (2⁻¹ : ℝ)) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))

/-- The correlation `⟨W x, W (d y)⟩` of two points, the second translated by `d`. -/
@[simp] abbrev frameCorrelation (d x y : T.G) : ℂ := ⟪W x, W (d * y)⟫_ℂ

/-- W is a Bessel function of frequency η: bounded, measurable, with W(ux) = ψ(η σ(u))W(x) for u in
𝖴 = `T.besselU`, where σ(u) = `simpleRootSum u` is the superdiagonal sum of the frame block. -/
structure Place.IsBessel (η : Aˣ) : Prop extends IsBoundedMeasurable W where
  /-- Left translation by u in the Bessel unipotent group multiplies W by
  ψ(η · `simpleRootSum u`). -/
  map_unipotent_mul : ∀ u ∈ T.besselU, ∀ x : T.G, W (u * x) = ψ (η * simpleRootSum u) • W x

/-- W is a cut Bessel function for the place datum: Bessel of frequency `F.levelUnit⁻¹`, and zero at
x unless ux lies in the box `F.boxSet` for some u in 𝖴 = `T.besselU`. -/
structure PlaceData.IsCut : Prop extends P.IsBessel W F.levelUnit⁻¹ where
  /-- W vanishes off the translates of the box `F.boxSet` by the Bessel unipotent group. -/
  exists_mul_mem_box : ∀ {x : T.G}, W x ≠ 0 → ∃ u ∈ T.besselU, u * x ∈ F.boxSet

/-- The squared L² norm of the correlation ⟪W x, W y⟫ for the measure `F.quotientMeasureFrom 0` in
both variables, which stands for integration over 𝖴∖G. -/
def PlaceData.pairingNormSq : ℝ≥0∞ :=
  ∫⁻ x : T.G, ∫⁻ y : T.G, ‖⟪W x, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0

/-- At the position `x`: the correlation from floor `j` on (`F.partialCorrelation j`) of the kernel
⟨W y, W y'⟩ at the points `g`, `g x`, times the conjugate of that of the kernel ⟨W y, W (d y')⟩ at
`w⁻¹ g`, `w⁻¹ g x`. -/
def PlaceData.partialCorrelationProduct (d w g : T.G) : ℂ :=
  F.partialCorrelation j (frameCorrelation W 1) g (g * x) *
    conj (F.partialCorrelation j (frameCorrelation W d) (w⁻¹ * g) (w⁻¹ * g * x))

/-- At the position x and the point g, the double integral ∬ ω(στ⁻¹) k(σg, σgx)
conj(k'(τw_p⁻¹g, τw_p⁻¹gx)) dθ_j(τ) dθ_j(σ). Here θ_j = `F.floorMeasure j`, w_p = `weylElem j p`,
and k, k' are the correlations from floor j + 1 on of
`New.Floors.PlaceData.partialCorrelationProduct` for the twist `weylRatio j p q`. -/
def PlaceData.formIntegrand (ω : T.G → ℂ) (g : T.G) : ℂ :=
  ∫ σ : T.G, ∫ τ : T.G, ω (σ * τ⁻¹) *
    F.partialCorrelationProduct (j + 1) W x (weylRatio j p q) (σ * weylElem j p * τ⁻¹)
      (σ * g) ∂F.floorMeasure j ∂F.floorMeasure j

/-- The form 𝓘_j(p, q; ω): the density κ_j = `F.headDensity j p q` times the integral of the double
integral `New.Floors.PlaceData.formIntegrand` over the position against 𝖬 = `F.groupMeasure` and
over the point against 𝗆_j = `F.partialGroupMeasure 0 j`. -/
def PlaceData.floorForm (ω : T.G → ℂ) : ℂ :=
  (F.headDensity j p q).toReal *
    ∫ z : T.G × T.G, F.formIntegrand j p q W z.1 ω z.2 ∂F.groupMeasure.prod
      (F.partialGroupMeasure 0 j)

/-- The number 𝖥_j(x; ω): at the position x, the integral against 𝗆_j = `F.partialGroupMeasure 0 j`
of the modulus of the double integral `New.Floors.PlaceData.formIntegrand` that defines
`F.floorForm`. -/
def PlaceData.formIntegrandL1Norm (ω : T.G → ℂ) : ℝ≥0∞ :=
  ∫⁻ g : T.G, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.partialGroupMeasure 0 j

/-- The majorant of the form at the position `x`: the integral against
𝗆_j = `F.partialGroupMeasure 0 j` of the product of two factors `F.pivotL1Norm j`, one for each
kernel, each the integral over floor j of the modulus of the partial correlation from floor j + 1
on. -/
def PlaceData.formMajorant : ℝ≥0∞ :=
  ∫⁻ g : T.G, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
    F.pivotL1Norm j (frameCorrelation W (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
      ((weylElem j p)⁻¹ * g * x) ∂F.partialGroupMeasure 0 j

/-- The product of the second moments `F.weightedSquareIntegral` of the two correlations at `x`,
times the constant made of the squared product of `F.floorModulus a (p a)⁻¹` over a < j and of the
cube of `Γ.floorsConst`. A number has the gain `ς` at `x` if its square is at most `ς ^ 2` times
this product; the density `F.headDensity` is not included. -/
def Gauge.weightedSquareProduct : ℝ≥0∞ :=
  (∏ a ∈ .range j, F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
    F.weightedSquareIntegral 0 (frameCorrelation W 1) x * F.weightedSquareIntegral j
      (frameCorrelation W (weylRatio j p q)) x

/-- At the position `x`, the point `y` is active for the heads `p`, `q`: the correlation of `y` and
`y x` is not zero, and both points are near at `j` after the Weyl elements are undone. -/
structure PlaceData.IsActive (y : T.G) : Prop where
  /-- The correlation of the two points is not zero. -/
  inner_ne_zero : ⟪W y, W (y * x)⟫_ℂ ≠ 0
  /-- The point `w_p⁻¹ y` is near at `j`. -/
  isNear_left : F.IsNear j ((weylElem j p)⁻¹ * y)
  /-- The point `w_q⁻¹ y x` is near at `j`. -/
  isNear_right : F.IsNear j ((weylElem j q)⁻¹ * (y * x))

/-- At the position `x`, every active point `y` has a frame vector e_a with `j ≤ a` whose depth
`F.depth a y x` is at least `D`. -/
def PlaceData.HasDeepVector (D : ℝ≥0∞) : Prop :=
  ∀ y : T.G, F.IsActive j p q W x y → ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ D ≤ F.depth a y x

variable {j p q W x}

/-- Every active point `y` at the position `x` has a frame vector e_a with `j ≤ a` of depth at least
`σ⁻¹` if and only if it has such a vector whose set of products `F.stableProducts a y x` has volume
at most `σ`. -/
lemma PlaceData.hasDeepVector_inv_iff {σ : ℝ≥0∞} : F.HasDeepVector j p q W x σ⁻¹ ↔
    ∀ y : T.G, F.IsActive j p q W x y →
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ volume (F.stableProducts a y x) ≤ σ := by
  simp only [HasDeepVector, le_depth_iff, inv_inv]

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- For b ≤ ϱ, let x be in both R^(b+1) = `partialUnitriangularGroup (b + 1)` and G^(b) =
`floorGroup b`, so that x fixes the frame vector f_b. Then multiplying y by x on the left or on the
right leaves the diagonal entry h(f_b, y f_b) of Z(y) = `T.frameGram y` unchanged. -/
theorem frameGram_diag_mul {x : T.G} {b : Fin 𝔰.n}
    (h : x ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
    T.frameGram (x * y : T.G) b b = T.frameGram y b b ∧
      T.frameGram (y * x : T.G) b b = T.frameGram y b b := by
  set f : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame b) 1
  let mat (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  have h_mul (z z' : T.G) : mat (z * z') *ᵥ f = mat z *ᵥ mat z' *ᵥ f := by
    simp [mat, mulVec_mulVec]
  -- The entry is `h(f, z f)`, and `x` fixes the vector `f`.
  have h_entry (z : T.G) :
      T.frameGram z b b = star f ⬝ᵥ T.splitGram *ᵥ mat z *ᵥ f := by
    simp only [f, mat, Shape.Form.frameGram, ← Pi.single_star, star_one, single_one_dotProduct,
      mulVec_single_one]
    rfl
  obtain ⟨h_unitri, h_floor⟩ : x ∈ partialUnitriangularGroup (b + 1) ∧ x ∈ floorGroup b :=
    Subgroup.mem_inf.1 h
  have h_fix : mat x *ᵥ f = f :=
    orbitPoint_eq_iff.1 ((mem_partialUnitriangularGroup_succ_iff h_floor).1 h_unitri)
  constructor
  · calc T.frameGram (x * y : T.G) b b
        = star (mat x *ᵥ f) ⬝ᵥ T.splitGram *ᵥ mat x *ᵥ mat y *ᵥ f := by
          rw [h_fix, h_entry, h_mul]
      _ = T.frameGram y b b := by rw [U.form_mulVec_mulVec, h_entry]
  · rw [h_entry, h_mul, h_fix, h_entry]

end

variable {j p q W x}

/-- The form of floor `j` with the weight `ω` is bounded by its L¹-norm version:
|𝓘_j(p, q; ω)| ≤ κ_j ∫ 𝖥_j(x; ω) d𝖬(x), where 𝓘_j = `F.floorForm j`, κ_j = `F.headDensity j p q`,
𝖥_j = `F.formIntegrandL1Norm j` and 𝖬 = `F.groupMeasure`. -/
theorem PlaceData.enorm_floorForm_le (ω : T.G → ℂ) :
    ‖F.floorForm j p q W ω‖ₑ ≤
      F.headDensity j p q * ∫⁻ x : T.G, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure := by
  have h_density : ‖((F.headDensity j p q).toReal : ℂ)‖ₑ ≤ F.headDensity j p q := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg toReal_nonneg]
    exact ofReal_toReal_le
  have h_integral : ‖∫ z : T.G × T.G, F.formIntegrand j p q W z.1 ω z.2
      ∂F.groupMeasure.prod (F.partialGroupMeasure 0 j)‖ₑ ≤
      ∫⁻ x : T.G, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure :=
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_prod_le _)
  rw [floorForm, enorm_mul]
  exact mul_le_mul' h_density h_integral

/-- The partial group measure of the last two floors, `ϱ` and `ϱ + 1`, is the convolution of the
Haar measure `F.measureH` of the group H = `besselH`, which is the measure of floor `ϱ + 1`, with
the measure of floor `ϱ`. -/
theorem PlaceData.partialGroupMeasure_top :
    F.partialGroupMeasure 𝔰.ϱ 2 = F.measureH ∗ₘ F.floorMeasure 𝔰.ϱ := by
  simp [descConv]

/-- The elements of the unitary group whose matrix entries have size `j` for the gauge `Γ` form a
compact set. -/
lemma Gauge.isCompact_hasMatrixSize {j : ℕ} (Γ : Gauge F) :
    IsCompact {y : T.G | Γ.HasMatrixSize j (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)} :=
  isClosedEmbedding_unitary_coe.isCompact_preimage (Γ.isCompact_ofSize _).matrix

omit [IsHermitianUnit T.splitGram] in
/-- Let `W` be a Bessel function of frequency `η`, so that `W (u * y) = χ(u) • W y` for `u` in the
unipotent group 𝖴 = `T.besselU`, with `χ(u) = ψ (η * simpleRootSum u)`. For a left invariant measure
`μ`, the orbital integral J(γ) = ∫ W(y) ⊗ W(γ⁻¹y)^* dμ(y) (`besselOrbitalIntegral μ W γ`) satisfies
J(u⁻¹γu') = conj χ(u) · χ(u') · J(γ) for `u`, `u'` in 𝖴. -/
theorem Place.IsBessel.besselOrbitalIntegral_besselU_mul {W : T.G → EuclideanSpace ℂ I} {η : Aˣ}
    (hW : P.IsBessel W η) (μ : Measure T.G) [μ.IsMulLeftInvariant] {u u' : T.G}
    (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU) (γ : T.G) :
    besselOrbitalIntegral μ W (u⁻¹ * γ * u') =
      (conj (P.ψ (η * simpleRootSum u)) * P.ψ (η * simpleRootSum u')) •
        besselOrbitalIntegral μ W γ := by
  let χ (v : T.G) : ℂ := P.ψ (η * simpleRootSum v)
  have h_inv {v : T.G} (hv : v ∈ T.besselU) (y : T.G) : W (v⁻¹ * y) = conj (χ v) • W y := by
    have h_law : W y = χ v • W (v⁻¹ * y) := by
      rw [← hW.map_unipotent_mul v hv, mul_inv_cancel_left]
    rw [h_law, smul_smul, RCLike.conj_mul, P.norm_psi, RCLike.ofReal_one, one_pow, one_smul]
  ext ⟨i, i'⟩
  simp only [besselOrbitalIntegral, PiLp.smul_apply, smul_eq_mul]
  -- Substitute `u⁻¹ * y` for `y`.
  calc ∫ y : T.G, W y i * conj (W ((u⁻¹ * γ * u')⁻¹ * y) i') ∂μ
    _ = ∫ y : T.G, W (u⁻¹ * y) i * conj (W ((u⁻¹ * γ * u')⁻¹ * (u⁻¹ * y)) i') ∂μ :=
      (integral_mul_left_eq_self _ u⁻¹).symm
    _ = ∫ y : T.G, conj (χ u) * χ u' * (W y i * conj (W (γ⁻¹ * y) i')) ∂μ := by
      refine integral_congr_ae (.of_forall fun y : T.G ↦ ?_)
      have h_point : (u⁻¹ * γ * u')⁻¹ * (u⁻¹ * y) = u'⁻¹ * (γ⁻¹ * y) := by group
      simp only [h_point, h_inv hu, h_inv hu', PiLp.smul_apply, smul_eq_mul, map_mul, conj_conj]
      ring
    _ = conj (χ u) * χ u' * ∫ y : T.G, W y i * conj (W (γ⁻¹ * y) i') ∂μ := integral_const_mul _ _

/-- A cut Bessel function `W` vanishes off the points near at `j`, for every `j`: if `W x ≠ 0`, then
`u x` lies in the box `F.boxSet` for some `u` in `partialUnitriangularGroup j`. -/
theorem PlaceData.IsCut.isNear_of_ne_zero (hk : F.IsCut W) (h : W x ≠ 0) : F.IsNear j x := by
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ T.besselU, u * x ∈ F.boxSet := hk.exists_mul_mem_box h
  exact ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hu_box⟩

/-- Let `W` be a cut Bessel function for the place datum `F`. If the orbital integral J(γ) = ∫
W(y) ⊗ W(γ⁻¹y)^* dμ(y) is not zero, then all leading minors of the matrix of the products h(f_a, γ
f_b) of the frame vectors (`T.frameGram γ`) have size `9 * 𝔰.n`, that is lie in the set
`Γ.ofSize (9 * 𝔰.n)`, in every gauge `Γ` for `F`. -/
theorem Gauge.leadingMinor_mem_ofSize_of_besselOrbitalIntegral_ne_zero (Γ : Gauge F)
    {W : T.G → EuclideanSpace ℂ I} (hW : F.IsCut W) {μ : Measure T.G} {γ : T.G}
    (hγ : besselOrbitalIntegral μ W γ ≠ 0) (j : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)) j ∈
      Γ.ofSize (9 * 𝔰.n) := by
  obtain ⟨y, hy, hγy⟩ : ∃ y : T.G, W y ≠ 0 ∧ W (γ⁻¹ * y) ≠ 0 := by
    by_contra! h_zero
    refine hγ (PiLp.ext fun i ↦ integral_eq_zero_of_ae (.of_forall fun y ↦ ?_))
    by_cases hy : W y = 0
    · simp only [hy, PiLp.zero_apply, zero_mul, Pi.zero_apply]
    · simp only [h_zero y hy, PiLp.zero_apply, map_zero, mul_zero, Pi.zero_apply]
  exact Γ.leadingMinor_mem_ofSize_of_isNear (hW.isNear_of_ne_zero hy) (hW.isNear_of_ne_zero hγy)
    le_rfl

/-- Let W be a cut Bessel function and |ω| ≤ 1 everywhere. For every floor `j : ℕ`, all sequences of
units `p q : ℕ → Aˣ` and every point x of the group, the L¹ norm 𝖥_j(x; ω) of the form integrand at
x is at most the majorant `F.formMajorant j p q W x`. -/
theorem PlaceData.IsCut.formIntegrandL1Norm_le_formMajorant {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (hW : F.IsCut W) {ω : T.G → ℂ} (hω_le : ∀ y : T.G, ‖ω y‖ ≤ 1) :
    F.formIntegrandL1Norm j p q W x ω ≤ F.formMajorant j p q W x := by
  have hW_meas : StronglyMeasurable W := hW.stronglyMeasurable
  rw [formIntegrandL1Norm, formMajorant]
  refine lintegral_mono fun g : T.G ↦ ?_
  -- The integrands of the two factors `pivotL1Norm` in `formMajorant`.
  let plain (σ : T.G) : ℝ≥0∞ :=
    ‖F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * g) (σ * (g * x))‖ₑ
  let twisted (τ : T.G) : ℝ≥0∞ :=
    ‖F.partialCorrelation (j + 1) (frameCorrelation W (weylRatio j p q))
      (τ * ((weylElem j p)⁻¹ * g))
      (τ * ((weylElem j p)⁻¹ * g * x))‖ₑ
  have h_integrand (σ τ : T.G) :
      ‖ω (σ * τ⁻¹) * F.partialCorrelationProduct (j + 1) W x (weylRatio j p q)
        (σ * weylElem j p * τ⁻¹)
        (σ * g)‖ₑ ≤ plain σ * twisted τ := by
    have hω : ‖ω (σ * τ⁻¹)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ofReal_le_one.2 (hω_le _)
    grw [enorm_mul, hω, one_mul]
    simp [partialCorrelationProduct, plain, twisted, mul_assoc]
  have h_plain_meas : Measurable plain := by fun_prop [partialCorrelation]
  calc ‖F.formIntegrand j p q W x ω g‖ₑ
    _ ≤ ∫⁻ σ : T.G, ∫⁻ τ : T.G, plain σ * twisted τ ∂F.floorMeasure j ∂F.floorMeasure j :=
      (enorm_integral_le_lintegral_enorm _).trans <| lintegral_mono fun σ ↦
        (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (h_integrand σ))
    _ = ∫⁻ σ : T.G, plain σ * ∫⁻ τ : T.G, twisted τ ∂F.floorMeasure j ∂F.floorMeasure j :=
      lintegral_congr fun σ ↦ lintegral_const_mul' _ _ enorm_ne_top
    _ = (∫⁻ σ : T.G, plain σ ∂F.floorMeasure j) * ∫⁻ τ : T.G, twisted τ ∂F.floorMeasure j :=
      lintegral_mul_const _ h_plain_meas
    _ = F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
        F.pivotL1Norm j (frameCorrelation W (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
          ((weylElem j p)⁻¹ * g * x) := by rw [pivotL1Norm, pivotL1Norm]

/-- Compact support of the orbital integrals, with a bound. Let W be a cut Bessel function, p a head
of length ϱ for the gauge Γ, with Weyl element w_p = `weylElem 𝔰.ϱ p`, and x in
G^(ϱ) = `floorGroup 𝔰.ϱ`. If W(y) ≠ 0 and W((w_p x)⁻¹y) ≠ 0, then the entries of y have size 60 n²,
where n = `𝔰.n` = ϱ + 1: the unipotent factors that move the two points into the box are solved from
the minors of the head. -/
theorem Gauge.hasMatrixSize_of_ne_zero {p : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (Γ : Gauge F) (hW : F.IsCut W) {y : T.G} (hp : Γ.IsHead 𝔰.ϱ p) (hx_top : x ∈ floorGroup 𝔰.ϱ)
    (hy : W y ≠ 0) (hy' : W ((weylElem 𝔰.ϱ p * x)⁻¹ * y) ≠ 0) :
    Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ T.besselU, u * y ∈ F.boxSet := hW.exists_mul_mem_box hy
  -- The factor `x⁻¹` lies in `floorGroup 𝔰.ϱ`, so it does not affect nearness at the floor `𝔰.ϱ`.
  have h_near_mul : F.IsNear 𝔰.ϱ (x⁻¹ * ((weylElem 𝔰.ϱ p)⁻¹ * y)) := by
    simpa [mul_assoc] using hW.isNear_of_ne_zero hy'
  have h_near : F.IsNear 𝔰.ϱ ((weylElem 𝔰.ϱ p)⁻¹ * y) :=
    h_near_mul.of_floorGroup_mul (inv_mem hx_top)
  have hu_below : u ∈ unipotentBelow 𝔰.ϱ := (unipotentBelow_eq_besselU .refl).ge hu
  have hu_unitri : u ∈ partialUnitriangularGroup 𝔰.ϱ :=
    mem_partialUnitriangularGroup_of_mem_besselU hu
  obtain ⟨hy_size, -⟩ :=
    Size.hasMatrixSize_of_isHead Γ.hasMatrixSize_boxSet .refl h_near ⟨hu_unitri, hu_box⟩ hp hu_below
  exact hy_size

/-- The inner product of two orbital integrals as an integral over two copies of the group. Let Γ be
a gauge for the place datum F and μ a Haar measure. Let W be a continuous cut Bessel function, that
is a Bessel function that vanishes off the 𝖴-translates of the box of F. Let p and q be heads of
length ϱ for Γ, with Weyl elements w_p = `weylElem 𝔰.ϱ p` and w_q, and let x be in the subgroup
G^(ϱ) = `floorGroup 𝔰.ϱ`. Write J(γ) = ∫ W(y) ⊗ W(γ⁻¹y)^* dμ(y) for `besselOrbitalIntegral μ W γ`.
Then ⟨J(w_p x), J(w_q x)⟩ is the μ×μ-integral over (y, y') of ⟨Wy, Wy'⟩ times the conjugate of
⟨W((w_p x)⁻¹y), W((w_q x)⁻¹y')⟩. -/
theorem Gauge.inner_besselOrbitalIntegral {p q : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (Γ : Gauge F) (hk : F.IsCut W) {μ : Measure T.G} [IsHaarMeasure μ] (hW : Continuous W)
    (hp : Γ.IsHead 𝔰.ϱ p) (hq : Γ.IsHead 𝔰.ϱ q) (hx_top : x ∈ floorGroup 𝔰.ϱ) :
    ⟪besselOrbitalIntegral μ W (weylElem 𝔰.ϱ p * x),
      besselOrbitalIntegral μ W (weylElem 𝔰.ϱ q * x)⟫_ℂ =
      ∫ z : T.G × T.G, ⟪W z.1, W z.2⟫_ℂ *
        conj ⟪W ((weylElem 𝔰.ϱ p * x)⁻¹ * z.1), W ((weylElem 𝔰.ϱ q * x)⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by
  -- The coordinate `i` of `besselOrbitalIntegral μ W (weylElem 𝔰.ϱ r * x)` is the integral of
  -- `f r i`.
  let f (r : ℕ → Aˣ) (i : I × I) (y : T.G) : ℂ :=
    W y i.1 * conj (W ((weylElem 𝔰.ϱ r * x)⁻¹ * y) i.2)
  -- For a head `r`, `f r i` is continuous by `hW` and lives on the compact set of points of size
  -- 60 n².
  have h_integrable {r : ℕ → Aˣ} (hr : Γ.IsHead 𝔰.ϱ r) (i : I × I) : Integrable (f r i) μ := by
    have h_support : HasCompactSupport (f r i) := by
      refine .intro (Γ.isCompact_hasMatrixSize (j := 60 * 𝔰.n ^ 2)) fun y hy ↦ ?_
      by_contra h_ne
      obtain ⟨h_left, h_right⟩ :
          W y i.1 ≠ 0 ∧ conj (W ((weylElem 𝔰.ϱ r * x)⁻¹ * y) i.2) ≠ 0 := mul_ne_zero_iff.1 h_ne
      refine hy (Γ.hasMatrixSize_of_ne_zero hk hr hx_top (fun h_zero ↦ ?_) fun h_zero ↦ ?_)
      · exact h_left (by rw [h_zero, PiLp.zero_apply])
      · exact h_right (by rw [h_zero, PiLp.zero_apply, map_zero])
    exact h_support.integrable
  have h_integrable_prod (i : I × I) :
      Integrable (fun z : T.G × T.G ↦ conj (f p i z.1) * f q i z.2) (μ.prod μ) :=
    (Complex.conjCLE.integrable_comp_iff.2 (h_integrable hp i)).mul_prod (h_integrable hq i)
  calc ⟪besselOrbitalIntegral μ W (weylElem 𝔰.ϱ p * x),
         besselOrbitalIntegral μ W (weylElem 𝔰.ϱ q * x)⟫_ℂ
    _ = ∑ i : I × I, conj (∫ y : T.G, f p i y ∂μ) * ∫ y : T.G, f q i y ∂μ := by
      simp only [PiLp.inner_apply, inner_apply', besselOrbitalIntegral, f]
    _ = ∑ i : I × I, ∫ z : T.G × T.G, conj (f p i z.1) * f q i z.2 ∂μ.prod μ := by
      simp only [← integral_conj, ← integral_prod_mul]
    _ = ∫ z : T.G × T.G, ∑ i : I × I, conj (f p i z.1) * f q i z.2 ∂μ.prod μ :=
      (integral_finsetSum _ fun i _ ↦ h_integrable_prod i).symm
    _ = ∫ z : T.G × T.G, ⟪W z.1, W z.2⟫_ℂ * conj ⟪W ((weylElem 𝔰.ϱ p * x)⁻¹ * z.1),
        W ((weylElem 𝔰.ϱ q * x)⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by
      refine integral_congr_ae (.of_forall fun z : T.G × T.G ↦ ?_)
      simp only [f, PiLp.inner_apply, inner_apply', sum_prod_type, Finset.sum_mul_sum,
        _root_.map_sum, map_mul, conj_conj]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ by ring

/-- Let `W` be a cut Bessel function for the place datum `F`, which has a gauge, and `p`, `q` two
sequences of units. The kernel `⟪W g, W (w y)⟫`, with `w` = `weylRatio j p q`, satisfies the rules
of `New.Floors.PlaceData.IsPairingKernel`: it is measurable, transforms by a character under the
unipotent groups, its `w` commutes with the group of floor `j`, it has bounded mass, and its partial
correlations vanish unless the first point is near. -/
lemma Gauge.isPairingKernel_frameCorrelation (Γ : Gauge F) (hW : F.IsCut W) (j : ℕ) (p q : ℕ → Aˣ) :
    F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) := by
  have hW_meas : StronglyMeasurable W := hW.stronglyMeasurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : T.G, ‖W y‖ ≤ C := hW.bounded
  refine
    { measurable := by fun_prop
      equivariance := fun {l u v} hu hv g y ↦ ?_
      conj_eq_self := fun σ hσ ↦ ?_
      exists_lintegral_le := fun l ↦ ?_
      isNear_of_partialCorrelation_ne_zero := fun {l g y} h_ne ↦ ?_ }
  · -- The law holds under the integral. Move `u` and `v` to the left by conjugation; they stay in
    -- the Bessel group `besselU`, where `W` transforms by the character
    -- `ψ (simpleRootSum · / F.levelUnit)`.
    simp only [partialCorrelation, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_descConv_mem ae_floorMeasure_mem] with σ hσ
    have hσ' : σ ∈ floorGroup l := floorGroup_anti l.le_succ hσ
    have h_left : W (σ * (u * g)) = ψ (F.levelUnit⁻¹.val * simpleRootSum (σ * u * σ⁻¹)) • W
      (σ * g) := by
      rw [show σ * (u * g) = σ * u * σ⁻¹ * (σ * g) by group]
      exact hW.map_unipotent_mul _ (unipotentBelow_le_besselU (conj_mem_unipotentBelow hσ' hu))
        (σ * g)
    let v' : T.G := (weylRatio j q p)⁻¹ * (σ * v * σ⁻¹) * weylRatio j q p
    have hv' : v' ∈ T.besselU :=
      conj_mem_unitriangular (by simp [coe_weylRatio, blockTriangular_diagonal])
        (unipotentBelow_le_besselU (conj_mem_unipotentBelow hσ' hv))
    have h_right : W (weylRatio j p q * (σ * (v * y))) =
        ψ (F.levelUnit⁻¹.val * simpleRootSum v') • W (weylRatio j p q * (σ * y)) := by
      have h_point : weylRatio j p q * (σ * (v * y)) = v' * (weylRatio j p q * (σ * y)) := by
        simp [v', weylRatio, mul_assoc]
      rw [h_point, hW.map_unipotent_mul v' hv']
    -- Conjugation by `σ` keeps the entries summed by `simpleRootSum`, and `weylRatio` is diagonal.
    have h_sum_left : simpleRootSum (σ * u * σ⁻¹) = simpleRootSum u :=
      sum_congr rfl fun a _ ↦ superdiag_conj_eq hu hσ
    have h_sum_right :
        simpleRootSum v' = simpleRootSum (weylRatio j p q * v * (weylRatio j p q)⁻¹) := by
      -- `besselFrame_castSucc` would rewrite the indices that `superdiag_conj_eq` has to match.
      simp [v', simpleRootSum, ← superdiag_conj_eq hv hσ, -besselFrame_castSucc, weylRatio_inv,
        coe_weylRatio]
    simp only [frameCorrelation, h_left, h_right]
    -- The first scalar leaves the inner product conjugated, that is inverted.
    rw [h_sum_left, h_sum_right, inner_smul_left, inner_smul_right, mul_sub, P.ψ.map_sub_eq_div,
      ← inv_eq_conj (P.norm_psi _), div_eq_mul_inv]
    ring
  · simp [weylRatio, weylElem_mul_left_comm hσ, mul_assoc]
  · -- The kernel is bounded and lives on near points, whose mass on each floor is at most the
    -- finite number `V` given by `floorMassLe_one`.
    obtain ⟨V, hV_ne, hV⟩ : ∃ V : ℝ≥0∞, V ≠ ∞ ∧ ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1 := by
      refine ⟨_, ne_of_lt ?_, Γ.floorMassLe_one⟩
      grw [Γ.volume_ofSize_le]
      finiteness [Γ.loss_ne_top]
    refine ⟨.ofReal (|C| * C) * V ^ (𝔰.n - l), by finiteness, fun g y ↦ ?_⟩
    let near : Set T.G := {σ : T.G | F.IsNear (𝔰.ϱ + 2) (σ * g)}
    let modulus (σ : T.G) : ℝ≥0∞ := ‖⟪W (σ * g), W (weylRatio j p q * (σ * y))⟫_ℂ‖ₑ
    have h_supp : support modulus ⊆ near := fun σ hσ ↦
      hW.isNear_of_ne_zero fun h_zero ↦ hσ (by simp [modulus, h_zero])
    have h_bound (σ : T.G) : modulus σ ≤ .ofReal (|C| * C) := by
      unfold modulus
      grw [← ofReal_norm, norm_inner_le_norm, hC, le_abs_self C, hC]
    calc ∫⁻ σ : T.G, modulus σ ∂F.quotientMeasureFrom l
      _ = ∫⁻ σ : T.G in near, modulus σ ∂F.quotientMeasureFrom l :=
        (setLIntegral_eq_of_support_subset h_supp).symm
      _ ≤ ∫⁻ _ : T.G in near, .ofReal (|C| * C) ∂F.quotientMeasureFrom l := lintegral_mono h_bound
      _ = .ofReal (|C| * C) * F.quotientMeasureFrom l near := setLIntegral_const _ _
      _ ≤ .ofReal (|C| * C) * V ^ (𝔰.n - l) := by
        gcongr
        exact quotientMeasureFrom_isNear_le hV l g
  · -- If `g` is not near, the first factor `W (σ * g)` vanishes for all `σ` in `floorGroup l`.
    by_contra h_far
    refine h_ne (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_descConv_mem ae_floorMeasure_mem] with σ hσ
    have h_zero : W (σ * g) = 0 := by
      by_contra hσg
      exact h_far ((hW.isNear_of_ne_zero hσg).of_floorGroup_mul hσ)
    simp [h_zero]

/-- For a place datum F with a gauge and a cut Bessel function W, the function (x, y) ↦ ⟨W(x), W(y)⟩
is a kernel in the sense of `New.Floors.PlaceData.IsPairingKernel` at floor j, with twisting element
1. -/
theorem Gauge.isPairingKernel_frameCorrelation_one {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (j : ℕ) : F.IsPairingKernel j (frameCorrelation W 1) 1 := by
  simpa [weylRatio] using Γ.isPairingKernel_frameCorrelation hk j 1 1

/-- Let the place datum `F` have a gauge and let `W` be a cut Bessel function. For every floor
`j : ℕ`, all sequences of units `p q : ℕ → Aˣ` and every position `x`, the double integral over
floor `j` with the weight `1`, `F.formIntegrand j p q W x 1`, is the product of two correlations
from floor `j` on, `F.partialCorrelationProduct j W x (weylRatio j p q) (weylElem j p)`. -/
lemma PlaceData.partialCorrelationProduct_eq {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ : Gauge F)
    (hW : F.IsCut W) :
    F.partialCorrelationProduct j W x (weylRatio j p q) (weylElem j p) = F.formIntegrand j p q W x
      1 := by
  -- With weight 1 the double integral splits into the averages of the two kernels over floor `j`.
  have h_plain (y z : T.G) : F.partialCorrelation j (frameCorrelation W 1) y z =
      ∫ σ : T.G, F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * y) (σ * z) ∂F.floorMeasure
        j :=
    (Γ.isPairingKernel_frameCorrelation_one hW j).partialCorrelation_eq_integral_floorMeasure
  have h_twisted (y z : T.G) : F.partialCorrelation j (frameCorrelation W (weylRatio j p q)) y z =
      ∫ σ : T.G, F.partialCorrelation (j + 1) (frameCorrelation W (weylRatio j p q)) (σ * y) (σ * z)
        ∂F.floorMeasure j :=
    (Γ.isPairingKernel_frameCorrelation hW j p q).partialCorrelation_eq_integral_floorMeasure
  funext g
  simp [← h_plain, ← h_twisted, integral_conj, partialCorrelationProduct, mul_assoc, formIntegrand,
    integral_const_mul, integral_mul_const]

/-- The mass. For a place datum `F` with a gauge and a cut Bessel function `W`, the form of floor
`0` for the weight `1` is the integral of `|k₀(1, z)|²` in `z` against `F.groupMeasure`. Here
`k₀ = F.partialCorrelation 0 k` is the correlation from floor `0` on, an integral over all floors,
of the kernel `k = frameCorrelation W 1`. -/
theorem PlaceData.floorForm_zero_eq_integral (Γ : Gauge F) (hW : F.IsCut W) (p q : ℕ → Aˣ) :
    F.floorForm 0 p q W 1 =
      (∫ z : T.G, ‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2 ∂F.groupMeasure : ℝ) := by
  -- Below floor `0` there is only the point `1`, and the Weyl elements of length `0` are trivial.
  have h_point (z : T.G) : F.formIntegrand 0 p q W z 1 1 =
      (‖F.partialCorrelation 0 (frameCorrelation W 1) 1 z‖ ^ 2 : ℝ) := by
    rw [← partialCorrelationProduct_eq Γ hW]
    simp [partialCorrelationProduct, weylRatio, Complex.mul_conj']
  have h_density : F.headDensity 0 p q = 1 := prod_range_zero _
  have h_stack : F.partialGroupMeasure 0 0 = dirac 1 := rfl
  rw [floorForm, h_density, h_stack, prod_dirac,
    (measurableEmbedding_prod_mk_right 1).integral_map, ← integral_complex_ofReal]
  simp only [h_point, toReal_one, Complex.ofReal_one, one_mul]

/-- The form of floor `b` as an integral of products of correlations from floor `b + 1` on. Let the
place datum `F` have a gauge, let `W` be a cut Bessel function whose majorant
`F.formMajorant b p q W`, for sequences of units `p q : ℕ → Aˣ`, has a finite integral against
𝖬 = `F.groupMeasure`, and let φ be measurable with |φ| ≤ 1. Let `F.floorMeasure b` be the image
under `(c, n) ↦ (v c)⁻¹ * n` of the product of `volume.withDensity ρ` and `ζ`, where `v` and `ρ` are
measurable, `ρ` is a.e. finite and `ζ` is carried by
`partialUnitriangularGroup (b + 1) ⊓ floorGroup b`. Write Z(x) for the Gram entry
`T.frameGram x b b`. Let `Ψ c` be, for almost every `c`, the product of `t`, the density
`F.headDensity b p q`, `ρ c`, φ(Z(v c)) and the integral over positions and points of
`F.partialCorrelationProduct (b + 1)` for the twist `weylRatio b p q` and the element
`weylElem b p * v c`. Then `Ψ` is integrable, and its integral is `t` times the form
`F.floorForm b p q W (φ ∘ Z)`. -/
lemma PlaceData.integrable_and_integral_succ_eq_mul_floorForm {W : T.G → EuclideanSpace ℂ I}
    (Γ : Gauge F) (hW : F.IsCut W) (b : Fin 𝔰.n) {ζ : Measure T.G} [SFinite ζ] {v : A → T.G}
    {ρ : A → ℝ≥0∞} {Ψ φ : A → ℂ} {t : ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure ≠ ∞)
    (hζ : ∀ᵐ n : T.G ∂ζ, n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b)
    (hρ : ∀ᵐ c : A, ρ c < ∞)
    (h_conv : F.floorMeasure b = (volume.withDensity ρ).map (fun c : A ↦ (v c)⁻¹) ∗ₘ ζ)
    (hΨ : ∀ᵐ c : A,
      Ψ c = t *
          (F.headDensity b p q * ρ c).toReal •
            (φ (T.frameGram (v c) b b) *
              ∫ z : T.G × T.G, F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q)
                (weylElem b p * v c)
                z.2 ∂F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)))
    (hv : Measurable v := by fun_prop) (hρm : Measurable ρ := by fun_prop) :
    Integrable Ψ ∧ ∫ c : A, Ψ c =
      t * F.floorForm b p q W fun x : T.G ↦ φ (T.frameGram x b b) := by
  -- The substitution `τ = (v c)⁻¹ n σ`, `g' = n σ g` (`n` under `ζ`) shows that the integrand
  -- `succTerm` on floor `b + 1` and the integrand `formTerm` of `formIntegrand` have the same image
  -- measure; Fubini does the rest.
  let χ (x : T.G) : ℂ := φ (T.frameGram x b b)
  have hχ : Measurable χ := by fun_prop [frameGram]
  have hχ_left {n : T.G} (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
      χ (n * y) = χ y := congrArg φ (frameGram_diag_mul hn y).1
  have hχ_right {n : T.G} (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
      χ (y * n) = χ y := congrArg φ (frameGram_diag_mul hn y).2
  have h_plain : F.IsPairingKernel b (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hW b
  have h_twisted : F.IsPairingKernel b (frameCorrelation W (weylRatio b p q)) (weylRatio b p q) :=
    Γ.isPairingKernel_frameCorrelation hW b p q
  let succTerm : (T.G × T.G) × A → ℂ := fun (z, c) ↦
    χ (v c) * F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q) (weylElem b p * v c) z.2
  let formTerm : ((T.G × T.G) × T.G) × T.G → ℂ := fun (((x, g), σ), τ) ↦
    χ (σ * τ⁻¹) * F.partialCorrelationProduct (b + 1) W x (weylRatio b p q) (σ * weylElem b p * τ⁻¹)
      (σ * g)
  have h_succ_meas : Measurable succTerm := by
    unfold succTerm
    fun_prop [partialCorrelationProduct]
  have h_form_meas : Measurable formTerm := by
    unfold formTerm
    fun_prop [partialCorrelationProduct]
  let ν : Measure (T.G × T.G) :=
    F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)
  let μ_succ : Measure ((T.G × T.G) × A) := ν.prod (volume.withDensity ρ)
  let μ_form : Measure (((T.G × T.G) × T.G) × T.G) :=
    ((F.groupMeasure.prod (F.partialGroupMeasure 0 b)).prod (F.floorMeasure b)).prod
      (F.floorMeasure b)
  have h_invariant (x g σ τ : T.G) {s : T.G}
      (hs : s ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) :
      formTerm (((x, g), σ), s * τ) = formTerm (((x, g), σ), τ) := by
    simp [formTerm, partialCorrelationProduct, mul_assoc s, ← mul_assoc σ, hχ_right (inv_mem hs),
      h_twisted.partialCorrelation_mul_left (b : ℕ).le_succ hs]
  have h_subst (x g : T.G) (c : A) {σ n : T.G} (hσ : σ ∈ floorGroup b)
      (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) :
      formTerm (((x, g), σ), (v c)⁻¹ * n * σ) = succTerm ((x, n * σ * g), c) := by
    simp [formTerm, succTerm, partialCorrelationProduct, weylElem_mul_left_comm hn.2,
      weylElem_mul_left_comm hσ, h_plain.partialCorrelation_mul_left (b : ℕ).le_succ hn,
      hχ_left (inv_mem hn), mul_assoc]
  -- For fixed `x`, `g`, `σ`: translate `τ` by `σ`, then expand `F.floorMeasure b` by `h_conv`.
  have h_fiber {f : ℂ → ℝ≥0∞} (hf : Measurable f) (x g : T.G) {σ : T.G} (hσ : σ ∈ floorGroup b) :
      ∫⁻ n : T.G, ∫⁻ c : A, f (succTerm ((x, n * σ * g), c)) ∂volume.withDensity ρ ∂ζ =
        ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ)) ∂F.floorMeasure b :=
    calc
      _ = ∫⁻ n : T.G, ∫⁻ c : A, f (formTerm (((x, g), σ), (v c)⁻¹ * n * σ))
            ∂volume.withDensity ρ ∂ζ :=
        lintegral_congr_of_ae_imp hζ fun n hn ↦ by simp only [h_subst x g _ hσ hn]
      _ = ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ * σ)) ∂F.floorMeasure b := by
        rw [h_conv, lintegral_mconv_symm (by fun_prop)]
        exact lintegral_congr fun n ↦ by rw [lintegral_map (by fun_prop) (by fun_prop)]
      _ = ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ)) ∂F.floorMeasure b :=
        lintegral_floorMeasure_mul_right (f := fun τ : T.G ↦ f (formTerm (((x, g), σ), τ))) le_rfl
          (fun s hs τ ↦ congrArg f (h_invariant x g σ τ hs))
          ⟨mem_partialUnitriangularGroup_of_mem_floorGroup hσ, hσ⟩
  have h_law : ProbabilityTheory.IdentDistrib succTerm formTerm μ_succ μ_form := by
    refine ⟨h_succ_meas.aemeasurable, h_form_meas.aemeasurable, ext_of_lintegral _ fun f hf ↦ ?_⟩
    rw [lintegral_map hf h_succ_meas, lintegral_map hf h_form_meas]
    -- Write both sides as iterated integrals over `x`, `g`, `σ` and the remaining variables.
    -- (As a discharger, `fun_prop` needs `with_unfolding_all` to treat the inner integrals.)
    simp (disch := with_unfolding_all fun_prop) only [μ_succ, μ_form, ν, lintegral_prod,
      lintegral_mconv_symm]
    refine lintegral_congr fun x ↦ lintegral_congr fun g ↦ ?_
    exact lintegral_congr_of_ae_imp ae_floorMeasure_mem fun σ hσ ↦ h_fiber hf x g hσ
  -- As `‖χ‖ ≤ 1`, the integral of `‖formTerm‖` is at most that of `F.formMajorant`.
  have h_form_le : ∫⁻ z : ((T.G × T.G) × T.G) × T.G, ‖formTerm z‖ₑ ∂μ_form ≤
      ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure := by
    have hχ_le (y : T.G) : ‖χ y‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ofReal_le_one.2 (hφ_le _)
    simp (disch := with_unfolding_all fun_prop) only [μ_form, lintegral_prod]
    refine lintegral_mono fun x ↦ lintegral_mono fun g ↦ ?_
    simp only [formTerm, enorm_mul]
    grw [hχ_le]
    -- The remaining double integral over floor `b` splits into the two factors `pivotL1Norm`.
    simp only [one_mul, pivotL1Norm, partialCorrelationProduct, enorm_mul, enorm_conj,
      _root_.mul_inv_rev,
      inv_inv, mul_assoc, inv_mul_cancel_left]
    exact (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).le
  have h_form_int : Integrable formTerm μ_form :=
    ⟨h_form_meas.aestronglyMeasurable, h_form_le.trans_lt h_fin.lt_top⟩
  have h_succ_int : Integrable succTerm μ_succ := h_law.integrable_iff.2 h_form_int
  constructor
  · have h_int : Integrable fun c : A ↦ (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν :=
      (integrable_withDensity_iff_integrable_smul' hρm hρ).1 h_succ_int.integral_prod_right
    simpa [succTerm, χ, ν, integrable_congr hΨ, mul_assoc, integral_const_mul] using
      (h_int.const_mul _).const_mul t
  · -- The integrals of `succTerm` and `formTerm` are equal; Fubini gives the two sides.
    have h_fubini : ∫ c : A, (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν =
        ∫ z : T.G × T.G, ∫ σ : T.G, ∫ τ : T.G, formTerm ((z, σ), τ) ∂F.floorMeasure b
          ∂F.floorMeasure b ∂F.groupMeasure.prod (F.partialGroupMeasure 0 b) := by
      have h_eq : ∫ z, succTerm z ∂μ_succ = ∫ z, formTerm z ∂μ_form := h_law.integral_eq
      rwa [integral_prod_symm _ h_succ_int, integral_prod _ h_form_int,
        integral_prod _ h_form_int.integral_prod_left,
        integral_withDensity_eq_integral_toReal_smul hρm hρ] at h_eq
    calc ∫ c : A, Ψ c
      _ = t * ((F.headDensity b p q).toReal *
          ∫ c : A, (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν) := by
        simp [succTerm, χ, ν, integral_congr_ae hΨ, mul_assoc, integral_const_mul]
      _ = t * F.floorForm b p q W χ := by
        simp only [h_fubini, formTerm, floorForm, formIntegrand]

/-- Descent. Let the place datum F have a gauge, let W be a cut Bessel function, `p q : ℕ → Aˣ`
sequences of units and a < ϱ. Let the majorant `F.formMajorant a p q W` have a finite integral
against 𝖬 = `F.groupMeasure`, and let φ be a measurable function on A with |φ| ≤ 1. Then
c ↦ φ(c) · t · 𝓘_{a+1}((p, c), (q, c); 1) is integrable, with integral t · 𝓘_a(p, q; φ(Z_{a,a})).
Here 𝓘_j(p, q; ω) is `F.floorForm j p q W ω`, (p, c) is p with the entry a replaced by c, and
Z_{a,a}(x) = h(f_a, x f_a) is a diagonal entry of `T.frameGram x`. -/
theorem Gauge.integral_weight_mul_floorForm_succ {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ) {φ : A → ℂ} (hφ : Measurable φ)
    (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      φ c * (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ φ (T.frameGram x a.castSucc a.castSucc) := by
  -- This is `integrable_and_integral_succ_eq_mul_floorForm` for the big cell: `F.floorMeasure a` is
  -- the law of `(floorWeyl a c)⁻¹ * n`, for `c` with the density `ρ` and `n` under
  -- `heisenbergMeasure a`.
  have h_cell : F.floorMeasure a.castSucc =
      (volume.withDensity fun c : A ↦ P.modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))).map
        (fun c : A ↦ (floorWeyl a.castSucc c)⁻¹) ∗ₘ heisenbergMeasure a.castSucc :=
          ite_eq_left a.isLt
  refine integrable_and_integral_succ_eq_mul_floorForm Γ hk a.castSucc hφ hφ_le h_fin
    (ae_mem_floorUnipotent.mono fun n hn ↦ ⟨unipotentBelow_le_partialUnitriangularGroup hn.2, hn.1⟩)
    (ae_isUnit.mono ?_) h_cell (ae_isUnit.mono ?_)
  · rintro _ ⟨c, rfl⟩
    simp [Ne.lt_top]
  · -- At a unit `c` the integrand is the one of `integrable_and_integral_succ_eq_mul_floorForm`:
    -- the Weyl element of floor `a + 1` is `weylElem a p * floorWeyl a c`, the twist `weylRatio` is
    -- unchanged, `floorWeyl a c` has Gram entry `c`, and the new factor of `headDensity` gives the
    -- density `ρ c`.
    rintro _ ⟨c, rfl⟩
    have h_density : F.headDensity (a + 1) (update p a c) (update q a c) =
        F.headDensity a p q * P.modulus (c : A) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) := by
      simp [headDensity, ← sq, LT.lt.ne, ← rpow_two, -rpow_ofNat, field, prod_range,
        Fin.prod_univ_castSucc]
    have h_weyl : (weylElem (a + 1) (update p a c) : T.G) = weylElem a p * floorWeyl a (c : A) := by
      simp [weylElem_succ, (commute_weylElem _).eq]
    have h_ratio : (weylRatio (a + 1) (update p a c) (update q a c) : T.G) = weylRatio a p q := by
      simp [weylRatio, weylElem_succ, mul_assoc]
    have h_form : F.floorForm (a + 1) (update p a c) (update q a c) W 1 =
        (F.headDensity (a + 1) (update p a c) (update q a c)).toReal *
          ∫ z : T.G × T.G, F.partialCorrelationProduct (a + 1) W z.1 (weylRatio a p q)
            (weylElem a p * floorWeyl a (c : A)) z.2
            ∂F.groupMeasure.prod (F.partialGroupMeasure 0 (a + 1)) := by
      simp only [floorForm, ← h_weyl, ← h_ratio, ← partialCorrelationProduct_eq Γ hk]
    have h_stack : F.partialGroupMeasure 0 (a + 1) =
        (heisenbergMeasure a ∗ₘ F.floorMeasure a) ∗ₘ F.partialGroupMeasure 0 a := descConv_succ a
    simp only [Fin.val_castSucc, unitOrOne_val, h_form, h_density, h_stack, frameGram_floorWeyl,
      Complex.real_smul]
    ring

/-- Descent for a character: the case φ(c) = ψ(ηc) of
`New.Floors.Gauge.integral_weight_mul_floorForm_succ`, for a cut Bessel function `W` whose majorant
on floor `a` has a finite integral against `F.groupMeasure`. As a function of the common entry `c`
of `p` and `q` at `a`, ψ(ηc) times `t` times the form of floor `a + 1` with weight `1` is
integrable, and its integral is `t` times the form of floor `a` with the weight ψ(η Z(x)), where
Z(x) is the Gram entry `T.frameGram x a a`. -/
theorem Gauge.integral_psi_mul_floorForm_succ (Γ : Gauge F) (hW : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ)
    (η : A) (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      ψ (η * c) *
        (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ ψ (η * T.frameGram x a.castSucc a.castSucc) :=
  Γ.integral_weight_mul_floorForm_succ hW a t (φ := fun c : A ↦ ψ (η * c)) (by fun_prop)
    (fun c ↦ (P.norm_psi (η * c)).le) h_fin

end New.Floors

end

end GrhPort4

-- Lib.SiegelWeil.OneVector.FinitePlaceDensity
section GrhPort5

/-!
# Local measure bounds and local densities at a finite place

Local measure estimates at a finite place, and Fourier inversion for local densities near a
hermitian quadric. A finite place `New.Floors.IntegralPlace A` is a place `New.Floors.Place A` (a
ring with involution, Haar measure, modulus `modulus`, character `ψ`, an element `τ` with
`τ + star τ = 1`, a skew unit δ = `skewUnit` and a Haar measure ν = `skewMeasure` on the skew
elements) with a compact open ring of integers `R` of volume `1`.

## Main definitions and results

* `New.Floors.IntegralPlace.exists_content`, `New.Floors.IntegralPlace.contentIndex`: the content of
  a vector with a unit entry, and its index.
* `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le`: if `New.idealZeta integers μ ≤ 2` and
  the dimension is large enough, the integral of a power of the index of a block of coordinates over
  the vectors v with βv integral is at most `New.idealZeta integers μ` times a power of
  `(modulus β)⁻¹`.
* `New.Floors.IntegralPlace.topEichler`, `New.Floors.IntegralPlace.orbitPoint_topEichler`: an
  explicit isometry `g` of `T.splitGram` with `FloorGroups.orbitPoint 𝔰.top g` (that is `g⁻¹ z` for
  the last frame vector `z`) equal to `e`. With `l` the index of `z`, it is built from a vector `u`
  such that h(u, y) = `y l` for all `y` and `u l = 0`. The equation holds if h(e, e) = h(z, z) and
  `e l` is a unit.
* `New.Floors.IntegralPlace.ascConv_mconv_unfolding`: the mass of a coset of the congruence subgroup
  `New.unitaryLevel`.
* `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`: orthogonality of characters reduces the cut
  double integral to the mass of a slab, and that mass is an integral of masses of quadrics.
* `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`: let `f ≥ 0` be continuous of compact support.
  Let `J` be hermitian, let the measures `l b` on the quadrics disintegrate Haar measure along
  `x ↦ x* J x` (`New.Floors.Place.IsDisintegration`), and let `ψ` be trivial on traces. If the outer
  integral converges absolutely, the local density of `f` at `δ⁻¹ t` is the integral of `f` against
  `l t`. Its norm is always at most this integral.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Shape.BesselIndex`: The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ.

## Relation to the literature

Known; see `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Adelic.Adeles.Basic` and
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Ring Fintype FloorGroups Place Set Function
  SemilocalField

section Local

variable (A : Type) [SemilocalField A] [StarRing A]

/-- A finite place: a place `A` with its ring of integers `integers`, the subring `O` of the
semilocal field `A`. The subring `integers` is open and compact of volume `1`, is stable under
conjugation and locally a valuation ring (`New.IsAdelic`), and is self-dual for the character `ψ`.
The data of the place are normalised to `integers`: the element `element` of trace `1` is integral,
`skewUnit` is a unit of `integers`, the Plancherel constant `kernelBound` is `1`, and the skew
elements of `integers` have `skewMeasure` `1`. The modulus `modulus x` is the inverse of the
generalised index of `x integers` in `integers`. -/
class IntegralPlace extends Place A, isAdelic : IsAdelic (A := A) O where
  /-- The element `element` of trace `1` is integral. -/
  element_mem : element ∈ O
  /-- The skew unit is integral. -/
  skewUnit_mem : skewUnit.val ∈ O
  /-- The inverse of the skew unit is integral. -/
  skewUnit_inv_mem : skewUnit⁻¹.val ∈ O
  /-- The bound in the Plancherel kernel is `1`. -/
  kernelBound_eq_one : kernelBound = 1
  /-- The integral skew elements have measure `1`. -/
  skewMeasure_setOf_mem : skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1
  /-- The ring of integers `R = O` is self-dual for `ψ`: the character `r ↦ ψ (r * a)` is trivial on
  `R` if and only if `a ∈ R`. -/
  self_dual (a : A) : (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O
  /-- The modulus `modulus x` is the inverse of the generalised index of `x integers` in
  `integers`. -/
  modulus_eq_inv_genIndex (x : A) : modulus x = (ENNReal.ofReal (genIndex x))⁻¹

variable {A}

namespace IntegralPlace

/-- The ring of integers of the finite place: the compact open subring O of A. -/
abbrev integers [IntegralPlace A] : Subring A := O

variable [P : IntegralPlace A]

/-- The data of a finite place are normalised to its ring of integers: `element`, `skewUnit` and its
inverse are integral, `kernelBound` is `1`, and the integral skew elements have measure `1`. -/
theorem data_normalised :
    P.element ∈ O ∧
    P.skewUnit.val ∈ O ∧
    P.skewUnit⁻¹.val ∈ O ∧
    P.kernelBound = 1 ∧
    P.skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1 :=
  ⟨element_mem, skewUnit_mem, skewUnit_inv_mem, kernelBound_eq_one, skewMeasure_setOf_mem⟩

/-! ### Volumes of fractional ideals and lattices -/

/-- For a unit `u` of `A`, the set `u⁻¹ R` has volume `(modulus u)⁻¹`, where `R` is the ring of
integers (the subring `O`) and `modulus` the modulus of the place `P`. -/
@[simp]
theorem volume_setOf_mul_mem (u : Aˣ) : volume {x : A | u.val * x ∈ integers} =
  (P.modulus u)⁻¹ := by
  calc volume {x : A | u.val * x ∈ integers} = Measure.map (u.val * ·) volume
         (P.integers : Set A) :=
        (map_apply (measurable_const_mul u.1) isCompact_O.measurableSet).symm
    _ = (P.modulus u)⁻¹ := by simp [P.map_mul_volume, volume_O]

/-- For a unit `c` of `A` that lies in `R`, the set `c R` is an ideal of `R` of finite index
`(modulus c)⁻¹`. -/
theorem exists_ideal_cardQuot_eq (c : Aˣ) (hc_mem : ↑c ∈ P.integers) :
    ∃ I : Ideal P.integers,
      I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧
      I.cardQuot = (P.modulus c)⁻¹ := by
  -- Take `I = c R`. Its index is `genIndex c`, which is not zero and equals `(P.modulus c)⁻¹`.
  have h_index : (Submodule.cardQuot (Ideal.span {(⟨c, hc_mem⟩ : P.integers)}) : ℝ) = genIndex
    c.1 := by
    simp [genIndex_eq_card isOpen_O, Submodule.cardQuot_apply, hc_mem, isCompact_O]
  refine ⟨.span {⟨c, hc_mem⟩}, mod_cast h_index.trans_ne (genIndex_pos c).ne', ?_, ?_⟩
  · simp [Set.ext_iff, ← range_comp, Submodule.span_singleton_eq_range, ← c.eq_mul_inv_iff_mul_eq,
      mul_comm]
  · rw [modulus_eq_inv_genIndex, inv_inv, ← h_index, ofReal_natCast]

/-- For a self-adjoint unit `u`, the skew elements of `u⁻¹ O` have measure
`modulus u ^ (-1 / 2)`. -/
lemma skewMeasure_setOf_mul_mem (u : Aˣ) (h : star u.val = u) :
    P.skewMeasure {b : skewAdjoint A | u * b.val ∈ integers} = (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ := by
  -- Evaluate `map_skewMeasure_mul_unit` on the integral skew elements, which have measure 1. As
  -- `element + star element = 1`, `star u = u` and `b` is skew, `skewPart` sends `element * u * b`
  -- to `u * b`.
  have h_scale : P.skewMeasure ((fun b ↦ skewPart (P.element * u * b.1)) ⁻¹' {b | b.1 ∈ P.integers})
    =
      ((P.modulus u ^ (2⁻¹ : ℝ))⁻¹ • P.skewMeasure) {b | b.1 ∈ P.integers} := by
    rw [← map_skewMeasure_mul_unit u h]
    exact (map_apply (by fun_prop) isOpen_O.preimage_val.measurableSet).symm
  have h_part (b : skewAdjoint A) : P.element * u * b.1 - star (P.element * u * b.1) = u * b.1 := by
    simp [h, ← add_mul, skewAdjoint.star_val_eq]
  simpa only [preimage, mem_ofPred_eq, SetLike.mem_coe, h_part, Measure.smul_apply,
    skewMeasure_setOf_mem, smul_eq_mul, mul_one] using h_scale

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- The lattice of integral vectors is open and compact, of volume `1`. -/
theorem isOpen_isCompact_volume_intVectors :
    let L : Set (ι → A) := intVectors P.integers ι
    IsOpen L ∧ IsCompact L ∧ volume L = 1 := by
  have h_eq : (intVectors P.integers ι : Set (ι → A)) = univ.pi fun _ : ι ↦
    (P.integers : Set A) := by
    simp [Set.ext_iff, intVectors]
  refine ⟨isOpen_intVectors isOpen_O, ?_, by simp [h_eq, volume_pi_pi, volume_O]⟩
  simpa [h_eq] using isCompact_univ_pi fun _ : ι ↦ isCompact_O

/-- A set that contains `u R` has volume at least `modulus u`. -/
theorem modulus_le_volume {u : Aˣ} {S : Set A} (h_mul_mem : ∀ r ∈ P.integers, u * r ∈ S) :
    P.modulus u ≤ volume S := by
  calc P.modulus u = volume {x | u⁻¹.1 * x ∈ P.integers} := by simp [modulus_inv]
    _ ≤ volume S := measure_mono fun x hx ↦ by simpa using h_mul_mem _ hx

/-- A unit of `A` that lies in `R` has modulus at most `1`. -/
theorem modulus_le_one (u : Aˣ) (hu_mem : u.val ∈ integers) : P.modulus u ≤ 1 := by
  simp [modulus_eq_inv_genIndex, one_le_genIndex hu_mem]

/-- The principal congruence subgroups `unitaryLevel integers g J` (the `k` with `k`, `k⁻¹` and
`g⁻¹ (k - 1)` integral) of the unitary group `U J` of the matrix `J` are open for every unit `g`,
and the one of level `1` is compact. -/
theorem unitaryLevel_open_compact {J : Matrix ι ι A} :
    (∀ {g : Aˣ}, (unitaryLevel integers g J).IsOpen) ∧ IsCompact
      (unitaryLevel integers 1 J : Set (U J)) := by
  -- Both conditions, `k ∈ GL(integers)` and `g⁻¹ • (k - 1)` integral, are open because `integers`
  -- is.
  refine ⟨(isOpen_intGL isOpen_O).preimage_val.and isOpen_O.matrix.preimage_of_continuous, ?_⟩
  -- At level 1 the group is the trace of the compact `GL(O)` on the closed subgroup `U J`.
  rw [unitaryLevel_one]
  exact (isCompact_intGL isCompact_O).preimage_val (isClosed_U J)

/-- The determinant of a matrix in `GL(R)` has modulus `1`. -/
theorem modulus_det_eq_one {V : GL ι A} (hV : V ∈ intGL ι P.integers) : modulus V.val.det = 1 := by
  simp [modulus_eq_inv_genIndex, genIndex_det_eq_one isOpen_O, hV, isCompact_O]

/-! ### The content of a vector -/

/-- Content: if some entry of `p` is a unit of `A`, there are a unit `t` of `A` and a row `r` over
`integers` with `r ⬝ᵥ p = t` such that `c • p` is integral exactly when `t * c ∈ integers`. -/
theorem exists_content {p : ι → A} {i : ι} (h_unit : IsUnit (p i)) :
    ∃ t : Aˣ, ∃ r ∈ intVectors integers ι,
      r ⬝ᵥ p = t ∧
      ∀ c : A, (∀ j : ι, c * p j ∈ integers) ↔ t * c ∈ integers := by
  -- Hermite form of the column `p`: there is `V` in `GL(O)` such that `p` is a scalar times column
  -- `i` of `V`, the scalar being the product of row `i` of `V⁻¹` with `p`.
  obtain ⟨V, (hV : V ∈ intGL ι P.integers), _, -,
      (h_column : replicateCol Unit p = V.val.submatrix id (Embedding.punit i) * _), rfl⟩ :=
    P.isAdelic.isValuationPair.hermite (.punit i) (replicateCol Unit p)
  have h_col (j : ι) : p j = V.1 j i * V⁻¹.1 i ⬝ᵥ p := by
    -- The matrix products are expanded first with `simp only`: inside the default simp set the
    -- `Matrix.mul_apply` rewrite no longer fires, so the old `simpa` left both products alone.
    have h := congrFun₂ h_column j ()
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.replicateCol_apply] at h
    simpa [dotProduct, Embedding.punit] using h
  -- The scalar divides the unit `p i`, so it is a unit `t`.
  have h_prod_unit : IsUnit (V.1 i i * V⁻¹.1 i ⬝ᵥ p) := by rwa [← h_col i]
  obtain ⟨t, ht⟩ : IsUnit (V⁻¹.1 i ⬝ᵥ p) := isUnit_of_mul_isUnit_right h_prod_unit
  refine ⟨t, V⁻¹.1 i, hV.isIntMatrix_inv i, ht.symm, fun c ↦ ⟨fun hc ↦ ?_, fun hc j ↦ ?_⟩⟩
  · have h_apply : (V⁻¹.1 *ᵥ c • p) i = t * c := by
      simp [mulVec, ht, mul_comm c, -coe_units_inv]
    rw [← h_apply]
    exact hV.isIntMatrix_inv.mulVec (v := c • p) hc i
  · have h_int : V.1 j i * (t * c) ∈ integers := mul_mem (hV.isIntMatrix j i) hc
    simpa [h_col j, ht, mul_comm c, mul_assoc] using h_int

/-- The volume of the set of c in A with cp integral if the entry p_i is a unit of A, and ∞
otherwise. -/
noncomputable def contentIndex (i : ι) (p : ι → A) : ℝ≥0∞ :=
  ⨅ _ : IsUnit (p i), volume {c : A | ∀ j : ι, c * p j ∈ integers}

omit [DecidableEq ι] in
/-- The content index at `i` is a measurable function of the vector. -/
@[fun_prop]
theorem measurable_contentIndex {i : ι} : Measurable (P.contentIndex i) := by
  classical
  unfold contentIndex
  simp_rw [iInf_eq_if]
  -- Where `p i` is a unit, the value is the volume of a fibre of the set of `(c, p)` with `c • p`
  -- integral; elsewhere it is constant.
  have h_units : MeasurableSet {p : ι → A | IsUnit (p i)} :=
    measurableEmbedding_units_val.measurableSet_range.preimage (by fun_prop)
  have h_integral : MeasurableSet {q : A × (ι → A) | ∀ j, q.1 * q.2 j ∈ integers} :=
    measurable_smul isOpen_isCompact_volume_intVectors.1.measurableSet
  exact .ite h_units (measurable_measure_prodMk_right h_integral) measurable_const

/-- Let ζ_O(μ) ≤ 2, V ∈ GL_ι(O), β a unit, and single out the coordinates indexed by κ of Vᴴw,
through σ. Suppose |κ| = s + k with k ≥ μ, and put d = |n| + k, so that d = |ι| − s. The integral of
the s-th power of the content index (`New.Floors.IntegralPlace.contentIndex`) of these coordinates
over the w with βw integral is at most ζ_O(μ)·md(β)^(−d), where md is the modulus, O is the ring of
integers, GL_ι(O) is `intGL ι integers` and ζ_O is `New.idealZeta integers`. -/
theorem lintegral_contentIndex_pow_le {s μ : ℕ} (hμ : idealZeta P.integers μ ≤ 2) {n : Type*}
    {k d : ℕ} [Fintype n] (σ : n ⊕ κ ≃ ι) (i : κ) {V : GL ι A} (β : Aˣ) (hV : V ∈ intGL ι integers)
    (hd : card n + k = d ∧ card κ = s + k ∧ μ ≤ k) :
    ∫⁻ w : ι → A in {w : ι → A | ∀ j : ι, β.val * w j ∈ integers},
        contentIndex i (fun j : κ ↦ (V.valᴴ *ᵥ w) (σ (inr j))) ^ s ≤
      idealZeta P.integers μ * (P.modulus β)⁻¹ ^ d := by
  classical
  -- Put `y = Vᴴ w`, a change of variables that keeps the volume. If the singled out coordinates of
  -- `y` have content `t`, those of `β y` lie in the ideal `I = t β O`. Sum over `I`: by
  -- `lintegral_le_idealZeta_mul` it is enough to bound `[O : I] ^ μ` times the integrand times the
  -- volume of the box of `I`.
  obtain ⟨rfl, (hκ_card : card κ = s + k), (hμ_le : μ ≤ k)⟩ := hd
  have h_vol : MeasurePreserving V.1ᴴ.mulVec :=
    ⟨by fun_prop, by simp [P.map_mulVec_volume, modulus_det_eq_one, hV]⟩
  let box (I : Ideal P.integers) : Set (ι → A) :=
    univ.pi fun i ↦ (β.1 * ·) ⁻¹' ite (σ.symm i).isLeft ↑P.integers (integers.subtype '' I)
  refine lintegral_le_idealZeta_mul hμ (fun I ↦ V.1ᴴ.mulVec ⁻¹' box I) ?_
  filter_upwards [h_vol.quasiMeasurePreserving.ae (tendsto_eval_ae_ae.eventually ae_isUnit)]
    with w (hw_unit : IsUnit ((V.1ᴴ *ᵥ w) (σ (inr i)))) hw_int
  obtain ⟨t, -, -, -, (ht : ∀ c : A, (∀ j : κ, c * (V.1ᴴ *ᵥ w) (σ (inr j)) ∈ integers) ↔ t * c ∈
    integers)⟩ :=
    exists_content (p := fun j ↦ (V.1ᴴ *ᵥ w) (σ (inr j))) hw_unit
  have hy_int (j : ι) : β.1 * (V.1ᴴ *ᵥ w) j ∈ P.integers := by
    simpa [mulVec_smul] using hV.isIntMatrix.conjTranspose.mulVec (v := β.1 • w) hw_int j
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ := exists_ideal_cardQuot_eq (t * β) (by simp [← ht, hy_int])
  have h_box_eq : box I = univ.pi fun j : ι ↦
      (β.1 * ·) ⁻¹' ite (σ.symm j).isLeft ↑P.integers {x : A | (t * β)⁻¹.1 * x ∈ integers} := by
    simp only [box, hI_eq]
  refine ⟨I, hI_ne, by simp [h_box_eq, reindex_equiv σ, mul_mul_mul_comm, hy_int, ht], ?_⟩
  have h_index : contentIndex i (fun j ↦ (V.1ᴴ *ᵥ w) (σ (inr j))) = (P.modulus t)⁻¹ := by
    simp only [contentIndex, iInf_pos hw_unit, ht, volume_setOf_mul_mem]
  have h_box : volume (box I) = (P.modulus β)⁻¹ ^ card n * P.modulus t ^ (s + k) := by
    simp [h_box_eq, volume_pi_pi, ← σ.prod_comp, preimage, mul_mul_mul_comm, modulus_inv, hκ_card]
  -- In the product of the indices of `I` and of the content with the volume of the box, the powers
  -- of `modulus t` cancel.
  grw [hμ_le, hI_card, h_vol.measure_preimage_le, h_box, h_index]
  · calc
      _ = ((P.modulus t)⁻¹ * (P.modulus β)⁻¹) ^ k *
          ((P.modulus t)⁻¹ ^ s * ((P.modulus β)⁻¹ ^ card n * P.modulus t ^ (s + k))) := by
        simp [ENNReal.mul_inv]
      _ = (P.modulus β)⁻¹ ^ (card n + k) * (P.modulus t * (P.modulus t)⁻¹) ^ (s + k) := by ring
      _ ≤ (P.modulus β)⁻¹ ^ (card n + k) := by grw [(P.modulus t).mul_inv_le_one, one_pow, mul_one]
  · exact_mod_cast hI_ne.pos

end IntegralPlace

end Local

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/
/-- Let `z` be the last frame vector, `l` its index, `h` the form and `v = e - z`. This is the
matrix of the scaled Eichler map `1 + u h(v, ·) - (e l)⁻¹ (v + s u) h(u, ·)` along `u`, where
`s = h(v, e) - τ (h(e, e) - h(z, z))` and `τ = P.element`. It is the identity if `e l` is not a
unit. -/
noncomputable def topEichlerMatrix (T : 𝔰.Form A) (u e : 𝔰.BesselIndex → A) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
  let l : 𝔰.BesselIndex := 𝔰.besselFrame 𝔰.top
  let z : 𝔰.BesselIndex → A := Pi.single l 1
  let h (x y : 𝔰.BesselIndex → A) : A := star x ⬝ᵥ T.splitGram *ᵥ y
  1 + inverse (e l) • (vecMulVec (e l • u) (star (e - z) ᵥ* T.splitGram) -
    vecMulVec (e - z + (h (e - z) e - P.element * (h e e - h z z)) • u) (star u ᵥ* T.splitGram))

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [IsHermitianUnit T.splitGram]

/-- If pairing with `u` under the Gram matrix `T.splitGram` reads the coordinate at the last frame
vector `z` and this coordinate of `u` is zero, the scaled Eichler map attached to `e` along `u` is
an isometry of `T.splitGram`. -/
lemma gram_topEichlerMatrix {u : 𝔰.BesselIndex → A}
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) (e : 𝔰.BesselIndex → A) :
    (topEichlerMatrix T u e)ᴴ * T.splitGram * topEichlerMatrix T u e = T.splitGram := by
  have pair_left (y : 𝔰.BesselIndex → A) :
      star u ⬝ᵥ T.splitGram *ᵥ y = y (𝔰.besselFrame 𝔰.top) := by
    simp [dotProduct_mulVec, hu_dual]
  have pair_right (y : 𝔰.BesselIndex → A) :
      star y ⬝ᵥ T.splitGram *ᵥ u = star (y (𝔰.besselFrame 𝔰.top)) := by
    rw [← star_dotProduct_mulVec_comm IsHermitianUnit.conjTranspose_eq, pair_left]
  -- It is enough that `h(Mx, My) = h(x, y)` for the matrix `M` of the map, a scalar identity. If
  -- `e l` is not a unit, its inverse is `0` and `M = 1`.
  have h_isometry (x y : 𝔰.BesselIndex → A) :
      star (topEichlerMatrix T u e *ᵥ x) ⬝ᵥ T.splitGram *ᵥ (topEichlerMatrix T u e *ᵥ y) =
        star x ⬝ᵥ T.splitGram *ᵥ y := by
    -- The rules that would evaluate `T.splitGram *ᵥ z` and `star z` are switched off.
    simp [topEichlerMatrix, vecMulVec_mulVec, ← dotProduct_mulVec, ↓op_smul_eq_smul, pair_left,
      pair_right, -mulVec_single, -Pi.star_single, add_mulVec, smul_mulVec, sub_mulVec, mulVec_add,
      mulVec_sub, mulVec_smul]
    grind [star_dotProduct_mulVec_comm, IsHermitianUnit.conjTranspose_eq, inverse_non_unit,
      besselFrame_top]
  ext i j
  have h_row : (topEichlerMatrix T u e)ᴴ i = star ((topEichlerMatrix T u e).col i) := rfl
  rw [mul_mul_apply, h_row]
  simpa [col] using h_isometry (Pi.single i 1) (Pi.single j 1)

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

/-- The scaled Eichler map along `u` attached to `e`, as an element of the unitary group. -/
noncomputable def topEichler (e : 𝔰.BesselIndex → A) : T.G :=
  U.of IsHermitianUnit.isUnit (topEichlerMatrix T u e) (gram_topEichlerMatrix hu_dual hu_last e)

/-- The matrix of `topEichler` is `topEichlerMatrix`. -/
lemma coe_topEichler : (topEichler hu_dual hu_last e).val.val = topEichlerMatrix T u e := rfl

/-- If the entries of `e` of floor below `𝔰.ϱ` vanish, the scaled Eichler map along `u` attached to
`e` fixes every basis vector of floor below `𝔰.ϱ`. -/
lemma topEichler_mem_floorGroup (he : ∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) :
    topEichler hu_dual hu_last e ∈ T.floorGroup 𝔰.ϱ := by
  -- The basis vectors of floor below `𝔰.ϱ` are orthogonal to `e - z` and to `u`, so they are fixed.
  simp +contextual [mem_floorGroup, coe_topEichler, topEichlerMatrix, hu_dual, vecMulVec_apply, he]

/-- The scaled Eichler map takes `e` to `z` if `e` has the norm of `z` and its coordinate at `z` is
a unit. -/
lemma orbitPoint_topEichler (h_norm : star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z)
    (h_unit : IsUnit (e (𝔰.besselFrame 𝔰.top))) :
    orbitPoint 𝔰.top (topEichler hu_dual hu_last e) = e := by
  have pair_left (y : 𝔰.BesselIndex → A) :
      star u ⬝ᵥ T.splitGram *ᵥ y = y (𝔰.besselFrame 𝔰.top) := by simp [dotProduct_mulVec, hu_dual]
  -- Put `v = e - z`. As `h(e, e) = h(z, z)`, the coefficient of `u` in the image of `e` cancels,
  -- and `e` goes to `e - v = z`.
  refine orbitPoint_eq_iff.2 ?_
  have norm_z : star (Pi.single 𝔰.z 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ Pi.single 𝔰.z 1 =
      T.splitGram 𝔰.z 𝔰.z := by simp
  -- The rules that would evaluate `h(·, z)` (`mulVec_single`, `Pi.star_single`) are switched off.
  have h_image : topEichlerMatrix T u e *ᵥ e =
      e + inverse (e 𝔰.z) • e 𝔰.z • (Pi.single 𝔰.z 1 - e) := by
    simp [topEichlerMatrix, vecMulVec_mulVec, ← dotProduct_mulVec, ↓op_smul_eq_smul, pair_left,
      -mulVec_single, -Pi.star_single, add_mulVec, smul_mulVec, sub_mulVec, h_norm, norm_z]
    module
  simp [coe_topEichler, h_image, smul_smul, inverse_mul_cancel _ (by simpa using h_unit)]

/-- The scaled Eichler map attached to the last frame vector `z` itself is the identity. -/
lemma topEichler_single : topEichler hu_dual hu_last (Pi.single (𝔰.besselFrame 𝔰.top) 1) = 1 := by
  ext
  simp [coe_topEichler, topEichlerMatrix]

/-- The scaled Eichler map depends measurably on `e`. -/
lemma measurable_topEichler : Measurable (topEichler hu_dual hu_last) := by
  refine measurable_unitary_of_coe ?_
  simp only [coe_topEichler, topEichlerMatrix]
  fun_prop

/-- The scaled Eichler map along `u` depends continuously on `e` at every point `e` such that
inversion is continuous at its entry at the last frame vector `z`. -/
lemma continuousAt_topEichler (h_inv : ContinuousAt inverse (e (𝔰.besselFrame 𝔰.top))) :
    ContinuousAt (topEichler hu_dual hu_last) e := by
  rw [isClosedEmbedding_unitary_coe.continuousAt_iff]
  simp only [comp_def, coe_topEichler, topEichlerMatrix]
  exact continuousAt_const.add
    ((h_inv.comp_of_eq (continuousAt_apply _ e) rfl).smul (Continuous.continuousAt (by fun_prop)))

end Eichler

/-! ### Cosets of congruence subgroups -/

/-- The group of units of R, as a subset of A. -/
def intUnits : Set A := {u ∈ P.integers | ∃ v : Aˣ, v⁻¹.val ∈ integers ∧ v = u}

omit [IsHermitianUnit T.splitGram] in
lemma measurableSet_unitaryLevel {g : Aˣ} :
    MeasurableSet (unitaryLevel integers g T.splitGram : Set T.G) :=
  unitaryLevel_open_compact.1.measurableSet

omit [IsHermitianUnit T.splitGram] in
/-- For a subgroup `S`, the set `S K c⁻¹` is measurable, where `K` is the congruence subgroup of
level `g`. -/
lemma measurableSet_exists_mul_mem_level {g : Aˣ} {c : T.G} {S : Subgroup T.G} :
    MeasurableSet {y : T.G | ∃ n ∈ S, n * (y * c) ∈ unitaryLevel integers g T.splitGram} := by
  -- It is a union of translates of the open set `K`.
  rw [ofPred_exists]
  exact (isOpen_iUnion fun _ ↦
    .and (by simp) unitaryLevel_open_compact.1.preimage_of_continuous).measurableSet

/-- Unfolding at a finite place: let η be the ascending convolution `ascConv heisenbergMeasure j` of
the measures on the first `j` Heisenberg groups, K the congruence subgroup of level `g`, θ an
s-finite measure and c an element of the unitary group. Then (η∗θ)(K c⁻¹) = η(K)·θ(N K c⁻¹), with
N = `unipotentBelow j` the unipotent group on the floors below `j`. -/
theorem ascConv_mconv_unfolding {g : Aˣ} {c : T.G} {θ : Measure T.G} [SFinite θ] {j : ℕ} :
    (ascConv heisenbergMeasure j ∗ₘ θ) {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel integers g T.splitGram)) *
        θ {y : T.G | ∃ u ∈ unipotentBelow j, u * (y *
          c) ∈ unitaryLevel integers g T.splitGram} := by
  -- Write both sides as integrals over `y` against `θ` and compare the integrands.
  have h_level : MeasurableSet {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} :=
    measurable_mul_const c measurableSet_unitaryLevel
  rw [mconv_apply_eq_lintegral h_level,
    ← lintegral_indicator_const measurableSet_exists_mul_mem_level]
  refine lintegral_congr fun y ↦ ?_
  rw [indicator]
  split_ifs with hy
  · -- The measure is invariant under right translation by `u`, and `x * u * y * c` lies in the
    -- congruence subgroup exactly when `x` does.
    obtain ⟨u, hu_mem, hu_level⟩ := hy
    have h_inv : ascConv heisenbergMeasure j ∗ₘ dirac u = ascConv heisenbergMeasure j :=
      (ascConv_heisenbergMeasure_invariant hu_mem).1
    nth_rw 1 [← h_inv, mconv_dirac]
    simp [(measurableEmbedding_mulRight u).map_apply, mul_assoc, mul_mem_cancel_right hu_level]
  · -- The measure is carried by `unipotentBelow j`, which does not meet the set in question.
    have h_notMem : ∀ x ∈ T.unipotentBelow j, x * y * c ∉ unitaryLevel integers g T.splitGram := by
      simpa [mul_assoc] using hy
    exact compl_mem_ae_iff.1 (ae_ascConv_mem_unipotentBelow.mono h_notMem)

end IntegralPlace

/-! ### Fourier inversion for local densities -/

section Inversion

open Filter Topology NNReal
variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]
  {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- Duality on the skew elements. Let `u` be a hermitian unit, `y` hermitian, and `ψ` trivial on
traces. Then `b ↦ ψ (e b y)` is trivial on the skew `b` with `u b` integral if and only if `u⁻¹ δ y`
is integral, that is, lies in the ring of integers `O` of the place. Here `e = P.element`,
`e + ē = 1` and `δ = P.skewUnit`. -/
lemma IntegralPlace.psi_skew_eq_one_iff {u : Aˣ} (hu : star u.1 = u) {y : A} (hy : star y = y)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) :
    (∀ b : skewAdjoint A, u * b.1 ∈ O → P.ψ (P.element * b * y) = 1) ↔
      u⁻¹.1 * (P.skewUnit * y) ∈ O := by
  have hu' : star u⁻¹.1 = u⁻¹.1 := by simp [← Units.coe_star_inv, (Units.ext hu : star u = u)]
  set v : A := u⁻¹.1 * (P.skewUnit * y) with hv
  have v_skew : star v = -v := by simp [hv, hu', hy, P.star_skewUnit, mul_comm, mul_left_comm]
  refine ⟨fun h ↦ (P.self_dual v).1 fun r hr ↦ ?_, fun hv_int b hb ↦ ?_⟩
  · -- Take `b = u⁻¹ δ (r + r̄)`; then `r v` is `e b y` plus a trace.
    let b : skewAdjoint A := skewPart (u⁻¹.1 * (r * P.skewUnit))
    have hb : b.1 = u⁻¹.1 * ((r + star r) * P.skewUnit) := by
      simp only [b, star_mul', hu', P.star_skewUnit]
      ring
    have b_int : u * b.1 ∈ O := by
      rw [hb, u.mul_inv_cancel_left]
      exact mul_mem (add_mem hr (P.isAdelic.star_mem hr)) P.skewUnit_mem
    have h_split : r * v = P.element * b * y +
      (star P.element * r * v + star (star P.element * r * v)) := by
      rw [hb, star_mul', star_mul', star_star, v_skew, hv]
      linear_combination (-r * (u⁻¹.1 * (P.skewUnit * y))) * P.element_add_star
    rw [h_split, P.ψ.map_add_eq_mul, h b b_int, hψ, mul_one]
  · -- `e b y` is the integral element `e δ⁻¹ (u b)` times `v`.
    have h_split : P.element * b * y = P.element * P.skewUnit⁻¹.1 * (u * b.1) * v := by
      rw [hv]
      linear_combination (-P.element * b * y * (u * u⁻¹.1)) * P.skewUnit.inv_mul -
        P.element * b * y * u.mul_inv
    rw [h_split]
    exact (P.self_dual v).2 hv_int _ (mul_mem (mul_mem P.element_mem P.skewUnit_inv_mem) hb)

/-- Orthogonality of characters. Integrate `∫ f(x) ψ(e b (x* J x − α)) dx` over the skew elements
`b` with `u b` integral, with respect to `P.skewMeasure`. The result is the `P.skewMeasure`-measure
of these `b` times the mass of `f` on the slab where `u⁻¹ δ (x* J x − α)` is integral. Here `f ≥ 0`
is continuous of compact support, `J`, `u` and `α` are hermitian, `ψ` is trivial on traces,
`δ = P.skewUnit` is the skew unit of the place, `e = P.element` with `e + ē = 1`, and integral means
in the ring of integers `O` of the place. -/
lemma IntegralPlace.setIntegral_eq_slab (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (h_supp : HasCompactSupport f) {u : Aˣ}
    (hu : star u.1 = u) {α : A} (hα : star α = α) :
    ∫ b : skewAdjoint A in {b : skewAdjoint A | u * b.1 ∈ O},
        ∫ x : κ → A, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂volume ∂P.skewMeasure =
      (P.skewMeasure {b : skewAdjoint A | u * b.1 ∈ O} *
        ∫⁻ x : κ → A in {x : κ → A | u⁻¹.1 * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O},
          f x).toReal := by
  classical
  let M : AddSubgroup (skewAdjoint A) :=
    P.integers.toAddSubgroup.comap ((AddMonoidHom.mulLeft u.1).comp (skewAdjoint A).subtype)
  have M_open : IsOpen (M : Set (skewAdjoint A)) :=
    isOpen_O.preimage (continuous_subtype_val.const_mul _)
  have coe_M : (M : Set (skewAdjoint A)) = {b : skewAdjoint A | u.1 * b.1 ∈ O} := rfl
  have M_fin : P.skewMeasure M ≠ ∞ := by simp [coe_M, P.skewMeasure_setOf_mul_mem u hu]
  have : IsFiniteMeasure (P.skewMeasure.restrict M) := isFiniteMeasure_restrict.2 M_fin
  let slab : Set (κ → A) := {x | u⁻¹.1 * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O}
  have slab_meas : MeasurableSet slab := isOpen_O.measurableSet.preimage (by fun_prop)
  have f_int : Integrable fun x ↦ (f x : ℝ) :=
    (NNReal.continuous_coe.comp hf).integrable_of_hasCompactSupport (h_supp.comp_left rfl)
  have h_int : Integrable (uncurry fun (b : skewAdjoint A) (x : κ → A) ↦
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)))
        ((P.skewMeasure.restrict M).prod volume) :=
    (f_int.comp_snd _).mono' (by fun_prop) (by simp [uncurry])
  -- For fixed `x` the character of `M` is trivial exactly on the slab.
  have inner (x : κ → A) :
      ∫ b in M, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂P.skewMeasure =
      (P.skewMeasure.real M * slab.indicator (fun x ↦ (f x : ℝ)) x : ℝ) := by
    have hy : star (star x ⬝ᵥ J *ᵥ x - α) = star x ⬝ᵥ J *ᵥ x - α := by
      simp [star_dotProduct_mulVec_comm hJ, hα]
    have h_char (b b' : skewAdjoint A) :
        P.ψ (P.element * ↑(b + b') * (star x ⬝ᵥ J *ᵥ x - α)) =
          P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) *
            P.ψ (P.element * b'.1 * (star x ⬝ᵥ J *ᵥ x - α)) := by
      rw [AddSubgroup.coe_add, mul_add, add_mul, P.ψ.map_add_eq_mul]
    rw [integral_const_mul, setIntegral_char M_open h_char]
    have h_triv : (∀ b ∈ M, P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) = 1) ↔ x ∈ slab :=
      psi_skew_eq_one_iff hu hy hψ
    simp only [h_triv]
    by_cases hx : x ∈ slab <;> simp [hx, mul_comm (f x : ℂ)]
  calc
    _ = ∫ x, ∫ b in M, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂P.skewMeasure :=
      integral_integral_swap h_int
    _ = (P.skewMeasure.real M * ∫ x in slab, (f x : ℝ) : ℝ) := by
      simp only [inner, integral_complex_ofReal, integral_const_mul, integral_indicator slab_meas]
    _ = _ := by
      change _ = ((P.skewMeasure M * ∫⁻ x in slab, (f x : ℝ≥0∞)).toReal : ℂ)
      rw [toReal_mul, lintegral_coe_eq_integral _ f_int.restrict,
        toReal_ofReal (integral_nonneg fun x ↦ (f x).coe_nonneg), Measure.real]

/-- Let the family `l` of measures on the quadrics, indexed by skew elements, disintegrate Haar
measure along `x ↦ x* J x`, let `δ = P.skewUnit` and let `t` be skew. For continuous `f ≥ 0`, the
mass of `f` on the slab where `c δ (x* J x - δ⁻¹ t)` is integral is the integral of the masses of
`f` on the quadrics with index `t + b`, over the skew `b` with `c b` integral. -/
lemma Place.IsDisintegration.setLIntegral_slab (h : P.IsDisintegration volume J l)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (c : A) (t : skewAdjoint A) :
    ∫⁻ x : κ → A in {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t)) ∈ O},
      f x =
      ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | c * b.1 ∈ O},
        ∫⁻ x : κ → A, f x ∂l (b + t) ∂P.skewMeasure := by
  let W : Set A := {a | c * (P.skewUnit * (a - P.skewUnit⁻¹.1 * t)) ∈ O}
  have W_meas : MeasurableSet W := isOpen_O.measurableSet.preimage (by fun_prop)
  have mem_W (b : skewAdjoint A) : P.skewUnit⁻¹.1 * (b.1 + t.1) ∈ W ↔ c * b.1 ∈ O := by
    simp [W, ← mul_sub]
  -- Write both restrictions as indicators; both sets are preimages of the open set `O`.
  have slab_meas : MeasurableSet
      {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t)) ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  have cut_meas : MeasurableSet {b : skewAdjoint A | c * b.1 ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  rw [← lintegral_indicator slab_meas, ← lintegral_indicator cut_meas]
  calc
    _ = ∫⁻ x, W.indicator 1 (star x ⬝ᵥ J *ᵥ x) * f x := by simp [W, indicator]
    _ = ∫⁻ b, ∫⁻ x, W.indicator 1 (P.skewUnit⁻¹.1 * b.1) * f x ∂l b ∂P.skewMeasure :=
      h.lintegral_eq (fun p ↦ W.indicator 1 p.1 * f p.2) (by fun_prop (disch := exact W_meas))
    _ = ∫⁻ b, ∫⁻ x, W.indicator 1 (P.skewUnit⁻¹.1 * (b + t).1) * f x ∂l (b + t) ∂P.skewMeasure :=
      (lintegral_add_right_eq_self _ t).symm
    _ = _ := lintegral_congr fun b ↦ by
      by_cases hb : c * b.1 ∈ O <;> simp [indicator, mem_W, hb]

/-- The mean of a continuous function over the skew elements `t + b` with `b ∈ y ȳ O` tends to its
value at `t` as the unit `y` tends to zero. The factor, the measure of the `b` with `y ȳ b ∈ O`, is
the inverse of the measure of the skew elements of `y ȳ O`. -/
lemma IntegralPlace.tendsto_average_skew {g : skewAdjoint A → ℝ≥0∞} (hg : Continuous g)
    (t : skewAdjoint A) :
    Tendsto (fun y : Aˣ ↦ P.skewMeasure {b : skewAdjoint A | (y * star y).1 * b.1 ∈ O} *
        ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O},
          g (b + t) ∂P.skewMeasure)
      (comap Units.val (𝓝 0)) (𝓝 (g t)) := by
  have u_star (y : Aˣ) : star (y * star y).1 = (y * star y).1 := by simp [mul_comm]
  have u_inv_star (y : Aˣ) : star (y * star y)⁻¹.1 = (y * star y)⁻¹.1 := by
    simp [← Units.coe_star_inv, mul_comm]
  -- The two sets have reciprocal measures, so the mean of a constant is that constant.
  have mean_const (y : Aˣ) (a : ℝ≥0∞) : P.skewMeasure {b | (y * star y).1 * b.1 ∈ O} *
      ∫⁻ _ in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O}, a ∂P.skewMeasure = a := by
    rw [setLIntegral_const, P.skewMeasure_setOf_mul_mem _ (u_star y),
      P.skewMeasure_setOf_mul_mem _ (u_inv_star y), P.modulus_inv, ENNReal.inv_rpow, inv_inv]
    -- The goal is `r⁻¹ * (a * r) = a` with `r = modulus (y * star y) ^ (1 / 2)`.
    rw [mul_left_comm, ENNReal.inv_mul_cancel (by simp) (by simp [mul_eq_top]), mul_one]
  -- The values of `g` on these elements lie in any given neighbourhood of `g t` if `y` is small.
  have near {V : Set ℝ≥0∞} (hV : V ∈ 𝓝 (g t)) : ∀ᶠ y : Aˣ in comap Units.val (𝓝 0),
      ∀ b : skewAdjoint A, (y * star y)⁻¹.1 * b.1 ∈ O → g (b + t) ∈ V := by
    have h_cont : Continuous fun z : A × A ↦
        g (skewPart (P.element * (z.1 * star z.1) * z.2) + t) := by fun_prop
    have small : ∀ᶠ y in 𝓝 (0 : A), ∀ r ∈ (P.integers : Set A),
        g (skewPart (P.element * (y * star y) * r) + t) ∈ V := by
      refine isCompact_O.eventually_forall_of_forall_eventually fun r _ ↦ ?_
      -- At `y = 0` the argument of `g` is `t`.
      exact h_cont.tendsto' (0, r) (g t) (congrArg g (by ext; simp)) hV
    filter_upwards [tendsto_comap small] with y hy b hb
    have b_eq : skewPart (P.element * (y * star y).1 * ((y * star y)⁻¹.1 * b.1)) = b := by
      ext
      rw [mul_assoc, Units.mul_inv_cancel_left]
      simp [skewAdjoint.star_val_eq, ← add_mul]
    rw [← b_eq]
    exact hy _ hb
  have ball_meas (y : Aˣ) : MeasurableSet {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a', ha_lt, ha'_lt⟩ : ∃ a' : ℝ≥0∞, a < a' ∧ a' < g t := exists_between ha
    filter_upwards [near (Ioi_mem_nhds ha'_lt)] with y hy
    refine ha_lt.trans_le ?_
    rw [← mean_const y a']
    exact mul_le_mul_right (setLIntegral_mono' (ball_meas y) fun b hb ↦ (hy b hb).le) _
  · obtain ⟨a', ha'_lt, ha_lt⟩ : ∃ a' : ℝ≥0∞, g t < a' ∧ a' < a := exists_between ha
    filter_upwards [near (Iio_mem_nhds ha'_lt)] with y hy
    refine lt_of_le_of_lt ?_ ha_lt
    rw [← mean_const y a']
    exact mul_le_mul_right (setLIntegral_mono' (ball_meas y) fun b hb ↦ (hy b hb).le) _

/-- Fourier inversion for local densities. Let the measures `l b`, indexed by skew `b`, disintegrate
Haar measure along `x ↦ x* J x` for a hermitian `J`, let `ψ` be trivial on traces, and let `f ≥ 0`
be continuous of compact support. Put `δ = P.skewUnit` and let `t` be skew. If the function
`b ↦ ∫ f(x) ψ(e b (x* J x - δ⁻¹ t)) dx` is integrable on the skew elements, its integral, the
density of `f` at `δ⁻¹ t`, is the integral of `f` against `l t`. Here `e = P.element` and
`e + ē = 1`. -/
theorem IntegralPlace.integral_skewMeasure_eq_toReal_lintegral (h : P.IsDisintegration volume J l)
    (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))) P.skewMeasure) :
    ∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
      ∂volume ∂P.skewMeasure = (∫⁻ x : κ → A, f x ∂l t).toReal := by
  -- Cut the frequency to `y ȳ b ∈ O`. The cut integral is the mean of the masses of the quadrics
  -- with index in `t + y ȳ O`. Let the unit `y` tend to zero.
  obtain ⟨(mass_cont : Continuous fun b : skewAdjoint A ↦ ∫⁻ x, f x ∂l b),
      (mass_fin : ∀ b : skewAdjoint A, ∫⁻ x, f x ∂l b < ∞)⟩ := h.continuous_and_lt_top hf h_supp
  -- Units are dense, so they can tend to zero.
  have units_neBot : (comap Units.val (𝓝 (0 : A))).NeBot := comap_neBot fun s hs ↦ by
    simpa [Set.Nonempty, IsUnit, and_comm] using
      (dense_of_ae P.ae_isUnit).inter_nhds_nonempty hs
  let cut (y : Aˣ) : Set (skewAdjoint A) := {b | (y * star y).1 * b.1 ∈ O}
  have cover : AECover P.skewMeasure (comap Units.val (𝓝 0)) cut := by
    refine ⟨.of_forall fun b ↦ ?_, fun _ ↦ isOpen_O.measurableSet.preimage (by fun_prop)⟩
    have h_small : Tendsto (fun y : A ↦ y * star y * b.1) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact tendsto_comap.eventually (h_small.eventually (isOpen_O.mem_nhds (zero_mem O)))
  have h_cut (y : Aˣ) :
      ∫ b in cut y, ∫ x, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
          ∂volume ∂P.skewMeasure =
        (P.skewMeasure (cut y) * ∫⁻ b in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O},
          ∫⁻ x, f x ∂l (b + t) ∂P.skewMeasure).toReal := by
    rw [← h.setLIntegral_slab hf]
    exact setIntegral_eq_slab hJ hψ hf h_supp (by simp [mul_comm])
      (by simp [skewAdjoint.star_val_eq])
  have h_mean : Tendsto (fun y : Aˣ ↦ (P.skewMeasure (cut y) *
      ∫⁻ b in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O}, ∫⁻ x, f x ∂l (b + t)
        ∂P.skewMeasure).toReal) (comap Units.val (𝓝 0)) (𝓝 (∫⁻ x, f x ∂l t).toReal) :=
    (tendsto_toReal (mass_fin t).ne).comp (tendsto_average_skew mass_cont t)
  -- The cut integrals tend both to the full integral and to the mass of the quadric.
  refine tendsto_nhds_unique (cover.integral_tendsto_of_countably_generated h_int) ?_
  simp only [h_cut]
  exact (Complex.continuous_ofReal.tendsto _).comp h_mean

/-- The density of `f ≥ 0` has norm at most the integral of `f` over the quadric. If the outer
integrand is not integrable, the left side is zero by convention.

This is a one-sided form of Fourier inversion for the fiber integrals of a hermitian form at finite
places: an upper bound in norm, for continuous `f ≥ 0` of compact support, rather than an
equality. -/
lemma IntegralPlace.enorm_localDensity_le (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A) :
    ‖∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
      ∂volume ∂P.skewMeasure‖ₑ ≤ ∫⁻ x : κ → A, f x ∂l t := by
  by_cases h_int : Integrable (fun b : skewAdjoint A ↦ ∫ x, f x *
      P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))) P.skewMeasure
  · simp [integral_skewMeasure_eq_toReal_lintegral h hJ hψ hf h_supp t h_int, ← ofReal_norm,
    ofReal_toReal_le]
  · simp [integral_undef h_int]

end Inversion

/-- For s-finite, translation-invariant measures `μ` on `X` and `ν` on `Y` (additive groups, with
`ν` also invariant under negation), let measurable maps `ι : Y → X` and `p : X → Y` satisfy
`p (ι y + x) = y + p x`, and let `K` be a measurable set with `ν K = 1`. If
`f (ι y + x) = c x * a (y + p x)` whenever `p x ∈ K`, then `∫ f ∂μ` equals the product of `∫ c ∂μ`
over `p ⁻¹' K` and `∫ a ∂ν`. -/
lemma integral_eq_mul_of_section {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableAdd₂ X] [MeasurableNeg X]
    [MeasurableAdd₂ Y] [MeasurableNeg Y] {μ : Measure X} (ν : Measure Y) [SFinite μ] [SFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {ι : Y → X} {p : X → Y}
    (hι : Measurable ι) (hp : Measurable p) (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x)
    {K : Set Y} (hK : MeasurableSet K) (K_one : ν K = 1) {f c : X → ℂ} {a : Y → ℂ}
    (hf : ∀ (y : Y) (x : X), p x ∈ K → f (ι y + x) = c x * a (y + p x)) :
    ∫ x : X, f x ∂μ = (∫ x : X in p ⁻¹' K, c x ∂μ) * ∫ y : Y, a y ∂ν := by
  -- The map `e (x, y) = (ι (y - p x) + x, p x)` preserves `μ × ν` and carries
  -- `f (x) * 𝟙_K (y)` back to `𝟙_(p ⁻¹' K) (x) * c x * a (y)`.
  have h_sub (x : X) (y : Y) : p (x - ι y) = p x - y := by
    simpa [eq_sub_iff_add_eq'] using (h_sec y (x - ι y)).symm
  let e : X × Y ≃ᵐ X × Y :=
    { toFun q := (ι (q.2 - p q.1) + q.1, p q.1)
      invFun q := (q.1 - ι (p q.1 - q.2), p q.1)
      left_inv _ := by simp [h_sec]
      right_inv _ := by simp [h_sub]
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have shear₁ : MeasurePreserving (fun q : X × Y ↦ (q.1, q.2 - p q.1)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ y - p x) (by fun_prop)
      (.of_forall fun x ↦ map_sub_right_eq_self ν (p x))
  have shear₂ : MeasurePreserving (fun q : Y × X ↦ (q.1, ι q.1 + q.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun y x ↦ ι y + x) (by fun_prop)
      (.of_forall fun y ↦ map_add_left_eq_self μ (ι y))
  have shear₃ : MeasurePreserving (fun q : X × Y ↦ (q.1, p q.1 - q.2)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ p x - y) (by fun_prop)
      (.of_forall fun x ↦ ν.map_sub_left_eq_self (p x))
  have he : MeasurePreserving e (μ.prod ν) (μ.prod ν) := by
    have e_eq : ⇑e = (fun q ↦ (q.1, p q.1 - q.2)) ∘ Prod.swap ∘ (fun q ↦ (q.1, ι q.1 + q.2)) ∘
        Prod.swap ∘ fun q ↦ (q.1, q.2 - p q.1) := by
      ext q <;> simp [e, h_sec]
    rw [e_eq]
    exact shear₃.comp (measurePreserving_swap.comp
      (shear₂.comp (measurePreserving_swap.comp shear₁)))
  calc
    _ = ∫ q : X × Y, f q.1 * K.indicator 1 q.2 ∂μ.prod ν := by
      -- `simp` left `ν (univ ∩ K)` (from `Measure.restrict_apply`) and `Set.univ_inter` no longer
      -- fires, so the indicator integral is computed on its own.
      rw [integral_prod_mul f, integral_indicator hK]
      have h1 : ∫ (x : Y) in K, (1 : Y → ℂ) x ∂ν = 1 := by
        have h2 : ∫ (x : Y) in K, (1 : Y → ℂ) x ∂ν = ∫ (_ : Y) in K, (1 : ℂ) ∂ν := rfl
        rw [h2, setIntegral_const]
        simp [Measure.real, K_one]
      rw [h1, mul_one]
    _ = ∫ q : X × Y, (p ⁻¹' K).indicator c q.1 * a q.2 ∂μ.prod ν := by
      rw [← he.integral_comp']
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      by_cases hq : p q.1 ∈ K <;> simp [e, hf, hq]
    _ = _ := by rw [integral_prod_mul, integral_indicator (hp hK)]

end New.Floors

end GrhPort5

-- Lib.SiegelWeil.OneVector.ResidueClasses
section GrhPort6

/-!
# Classes modulo a lattice at a finite place

Let `A` be a finite place, `R` its ring of integers, `κ` an index type, `L` the lattice `R^κ` of
integral vectors in `A^κ` and `g` a unit of `A`.

* `New.Floors.IntegralPlace.latticeMultiple`, `New.Floors.IntegralPlace.residueClass`: the lattice
  `g L` and its classes. They are compact and, for finite `κ`, open of volume `modulus g ^ card κ`.

Notions from other files:

* `New.Floors.IntegralPlace`: the structure `P` that makes `A` a finite place; `P.integers` is the
  ring of integers `R`, and `P.modulus x` is the inverse of the generalised index of `x R` in `R`.
-/

namespace New.Floors.IntegralPlace

open MeasureTheory ENNReal Fintype Place Set Function SemilocalField

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]

variable (κ) in
/-- The lattice `g L`, where `L = R^κ` is the lattice of vectors with entries in the ring of
integers `R` of the finite place `A`: the vectors `y` with every `g⁻¹ * y i` in `R`. -/
def latticeMultiple (g : Aˣ) : AddSubgroup (κ → A) :=
  .pi univ fun _ : κ ↦ P.integers.toAddSubgroup.comap (AddMonoidHom.mulLeft g⁻¹.val)

/-- A vector lies in the lattice `g L`, `L` the lattice of integral vectors, exactly when all its
entries, divided by `g`, lie in the ring of integers `P.integers` of the place. -/
lemma mem_latticeMultiple {g : Aˣ} {y : κ → A} :
    y ∈ latticeMultiple κ g ↔ ∀ i : κ, g⁻¹.val * y i ∈ P.integers := by
  simp [latticeMultiple, AddSubgroup.mem_pi]

/-- The lattice `g L`, `L = R^κ`, is the product of copies of the set `g R`, where `R` is the ring
of integers of the finite place `A`. -/
lemma coe_latticeMultiple (g : Aˣ) :
    (latticeMultiple κ g : Set (κ → A)) = univ.pi fun _ : κ ↦ {x : A | g⁻¹.val * x ∈ P.integers} :=
  rfl

/-- The lattice `g L`, where `L = R^κ` and `R = P.integers` is the ring of integers of the finite
place `A`, is compact. -/
lemma isCompact_latticeMultiple (g : Aˣ) : IsCompact (latticeMultiple κ g : Set (κ → A)) := by
  have h_factor : IsCompact {x : A | g⁻¹.val * x ∈ P.integers} := by
    change IsCompact ((fun x : A ↦ g⁻¹ • x) ⁻¹' (P.integers : Set A))
    exact (Homeomorph.smul g⁻¹).isCompact_preimage.2 isCompact_O
  rw [coe_latticeMultiple]
  exact isCompact_univ_pi fun _ ↦ h_factor

/-- The class `x₀ + g L` of `x₀` modulo the lattice `g L`, where `L` is the lattice of integral
vectors. -/
def residueClass (g : Aˣ) (x₀ : κ → A) : Set (κ → A) :=
  {x : κ → A | x - x₀ ∈ latticeMultiple κ g}

/-- The class `x₀ + g L` of a vector `x₀` modulo `g L`, `L` the lattice of integral vectors, is
compact. -/
lemma isCompact_residueClass (g : Aˣ) (x₀ : κ → A) : IsCompact (residueClass g x₀) :=
  (Homeomorph.subRight x₀).isCompact_preimage.2 (isCompact_latticeMultiple g)

variable [Fintype κ]

/-- For a finite index type `κ`, the lattice `g L` is open, where `L = R^κ` and `R = P.integers` is
the ring of integers of the finite place `A`. -/
lemma isOpen_latticeMultiple (g : Aˣ) : IsOpen (latticeMultiple κ g : Set (κ → A)) := by
  have h_factor : IsOpen {x : A | g⁻¹.val * x ∈ P.integers} :=
    isOpen_O.preimage (continuous_const_mul _)
  rw [coe_latticeMultiple]
  exact isOpen_set_pi finite_univ fun _ _ ↦ h_factor

/-- For a unit `g` of the finite place `A` and the lattice `L = R^κ` of integral vectors, the
lattice `g L` has volume `modulus g ^ card κ`; here `modulus g` is the volume of `g R`. -/
lemma volume_latticeMultiple (g : Aˣ) :
    volume (latticeMultiple κ g : Set (κ → A)) = P.modulus g ^ card κ := by
  rw [coe_latticeMultiple, volume_pi_pi, volume_setOf_mul_mem, modulus_inv, inv_inv,
    Finset.prod_const, Finset.card_univ]

/-- The class `x₀ + g L` of a vector `x₀` modulo `g L`, `L` the lattice of integral vectors, is
open when the index type is finite. -/
lemma isOpen_residueClass (g : Aˣ) (x₀ : κ → A) : IsOpen (residueClass g x₀) :=
  (isOpen_latticeMultiple g).preimage (continuous_sub_right x₀)

/-- For a unit `g` of the finite place `A` and the lattice `L` of integral vectors, each class
`x₀ + g L` has volume `modulus g ^ card κ`; here `modulus g` is the volume of `g R`. -/
lemma volume_residueClass (g : Aˣ) (x₀ : κ → A) :
    volume (residueClass g x₀) = P.modulus g ^ card κ := by
  rw [← volume_latticeMultiple]
  change volume ((fun x : κ → A ↦ x - x₀) ⁻¹' latticeMultiple κ g) = _
  exact (measurePreserving_sub_right volume x₀).measure_preimage
    (isOpen_latticeMultiple g).measurableSet.nullMeasurableSet

end New.Floors.IntegralPlace

end GrhPort6

-- Lib.SiegelWeil.OneVector.ClassGaussSums
section GrhPort7

/-!
# Gauss sums of classes modulo a lattice at a finite place

Let `A` be a finite place (`New.Floors.IntegralPlace`) with ring of integers `R`, modulus `modulus`
and a character `ψ` that is trivial on traces. Let `L` be the lattice of integral vectors and `g` a
unit of `A`.

Notions from other files:

* `New.Floors.IntegralPlace`: a semilocal field with conjugation, a compact open subring `R` of
  volume `1` that is self-dual for `ψ`, an integral `τ` with `τ + τ̄ = 1`, a skew unit
  `δ = skewUnit`, a modulus and a measure `skewMeasure` on the skew elements, those with `b̄ = -b`.
* `New.Floors.IntegralPlace.latticeMultiple κ g`: the lattice `g L` in `κ → A`.
* `New.IsUnimodular R J`: the matrix `J` is hermitian and invertible over `R`.
* `New.Floors.Place.IsDisintegration`: the measures `l t`, indexed by skew `t`, disintegrate a
  measure along `x ↦ x* J x`, with `l t` living over the value `δ⁻¹ t`.

Main definition and results:

* `New.Floors.IntegralPlace.classGaussSum`: the Gauss sum of a hermitian form on a class modulo
  `g L`.
* `New.Floors.IntegralPlace.enorm_classGaussSum_sq_le`: Weyl differencing bounds it, for a
  unimodular form, in terms of the denominator of the frequency.
* `New.Floors.IntegralPlace.integral_classGaussSum`,
  `New.Floors.IntegralPlace.measure_residueClass_le_lintegral`: by Fourier inversion, the mass of a
  class on a quadric is the integral of its Gauss sums over the skew frequencies if they are
  integrable, and it is always at most the integral of their modulus.

## Relation to the literature

Known result: bounds for local densities of hermitian forms by Gauss sums, part of Siegel's formula
for representing a number by a hermitian form. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

namespace New.Floors.IntegralPlace

open Matrix MeasureTheory ENNReal Fintype Place Set Function SemilocalField ComplexConjugate
open scoped NNReal

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

/-- The Gauss sum of the class `x₀ + g L` at the frequency `b`: the integral over the class of
`ψ (τ b (x* J x - α))`, where `τ + τ̄ = 1`. -/
noncomputable def classGaussSum (J : Matrix κ κ A) (g : Aˣ) (x₀ : κ → A) (α b : A) : ℂ :=
  ∫ y : κ → A in latticeMultiple κ g, P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))

/-- If `ψ` is trivial on traces and `b` is skew, then `ψ (τ b (s + s̄)) = ψ (b s)`, where
`τ + τ̄ = 1`. -/
lemma psi_mul_trace (hψ : ∀ x : A, P.ψ (x + star x) = 1) {b : A} (hb : star b = -b) (s : A) :
    P.ψ (P.element * b * (s + star s)) = P.ψ (b * s) := by
  have h_split : P.element * b * (s + star s) =
      b * s + (-(star P.element * b * s) + star (-(star P.element * b * s))) := by
    rw [star_neg, star_mul', star_mul', star_star, hb]
    linear_combination (b * s) * P.element_add_star
  rw [h_split, P.ψ.map_add_eq_mul, hψ, mul_one]

/-- The phase of Weyl differencing. For hermitian `J`, skew `b` and `ψ` trivial on traces, the
quotient of the values of `x ↦ ψ (τ b (x* J x - α))` at `x + d` and `x` is
`ψ (τ b d* J d) ψ (b x* J d)`. -/
lemma conj_psi_mul_psi_add {J : Matrix κ κ A} (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {b : A} (hb : star b = -b) (α : A) (x d : κ → A) :
    conj (P.ψ (P.element * b * (star x ⬝ᵥ J *ᵥ x - α))) *
        P.ψ (P.element * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) =
      P.ψ (P.element * b * (star d ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star x ⬝ᵥ J *ᵥ d)) := by
  classical
  have h_expand : P.element * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α) =
      P.element * b * (star x ⬝ᵥ J *ᵥ x - α) + (P.element * b * (star d ⬝ᵥ J *ᵥ d) +
        P.element * b * (star x ⬝ᵥ J *ᵥ d + star (star x ⬝ᵥ J *ᵥ d))) := by
    rw [star_dotProduct_mulVec_comm hJ, star_add, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add]
    ring
  have h_unit (a : A) : conj (P.ψ a) * P.ψ a = 1 := by simp [Complex.conj_mul', P.norm_psi]
  rw [h_expand, P.ψ.map_add_eq_mul, ← mul_assoc, h_unit, one_mul, P.ψ.map_add_eq_mul,
    psi_mul_trace hψ hb]

section Weyl

variable [DecidableEq κ] {J : Matrix κ κ A}

/-- Duality for a unimodular form `J`: if the character `y ↦ ψ (b y* J d)` is trivial on the lattice
`g L`, where `L` is the lattice of integral vectors, then `b ḡ d` is an integral vector. -/
lemma smul_mem_intVectors_of_psi_eq_one (hJ : IsUnimodular P.integers J) {g : Aˣ} {b : A}
    {d : κ → A} (h_triv : ∀ y ∈ latticeMultiple κ g, P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) = 1) :
    (b * star g.val) • d ∈ intVectors P.integers κ := by
  -- As `J` is invertible over `R`, it suffices that `J (b ḡ d)` is integral. By self-duality of
  -- `R`, test this against `r ∈ R`, using the vector of `g L` with `i`-th entry `g r̄`.
  obtain ⟨-, V, hV, rfl⟩ := hJ
  refine (mulVec_mem_intVectors_iff hV).1 ?_
  intro i
  show (V.val *ᵥ ((b * star g.val) • d)) i ∈ P.integers
  refine (P.self_dual _).1 fun (r : A) (hr : r ∈ P.integers) ↦ ?_
  have h_mem : Pi.single i (g.val * star r) ∈ latticeMultiple κ g := by
    refine mem_latticeMultiple.2 fun j ↦ ?_
    simp [Pi.single_apply, apply_ite (· ∈ P.integers), P.isAdelic.star_mem hr]
  have h_eq : r * (V.val *ᵥ ((b * star g.val) • d)) i =
      b * (star (Pi.single i (g.val * star r) : κ → A) ⬝ᵥ V.val *ᵥ d) := by
    simp [mulVec_smul, mul_assoc, mul_left_comm]
  rw [h_eq]
  exact h_triv _ h_mem
/-- Let `J` be unimodular over the ring of integers `R` and let `w` be a unit such that `w R`
contains every integral `c` for which `g ḡ b c` is integral. If the character `y ↦ ψ (b y* J d)` is
trivial on `g L`, where `L` is the lattice of integral vectors and `d ∈ g L`, then `d ∈ g w L`. -/
lemma mem_latticeMultiple_mul_of_psi_eq_one (hJ : IsUnimodular P.integers J) {g w : Aˣ} {b : A}
    {d : κ → A} (hw : ∀ c ∈ P.integers, (g * star g).val * b * c ∈ P.integers → w⁻¹.val * c ∈
      P.integers)
    (hd : d ∈ latticeMultiple κ g)
    (h_triv : ∀ y ∈ latticeMultiple κ g, P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) = 1) :
    d ∈ latticeMultiple κ (g * w) := by
  refine mem_latticeMultiple.2 fun i ↦ ?_
  have h_mem : (b * star g.val) • d ∈ intVectors P.integers κ :=
    smul_mem_intVectors_of_psi_eq_one hJ h_triv
  have h_eq : (g * star g).val * b * (g⁻¹.val * d i) = b * star g.val * d i := by
    rw [Units.val_mul, Units.coe_star]
    linear_combination (b * star g.val * d i) * g.mul_inv
  have h_int : (g * star g).val * b * (g⁻¹.val * d i) ∈ P.integers := by
    rw [h_eq]
    exact h_mem i
  have h_div : w⁻¹.val * (g⁻¹.val * d i) ∈ P.integers := hw _ (mem_latticeMultiple.1 hd i) h_int
  simpa [mul_assoc] using h_div
/-- Weyl differencing, with the volumes expressed by the modulus `P.modulus`: the lattice `g L` of
vectors has volume `P.modulus g ^ card κ`. Let `J` be unimodular over the ring of integers `R`, `b`
skew and `ψ` trivial on traces. Let `w` be a unit such that `w R` contains every integral `c` for
which `g ḡ b c` is integral. Then the squared modulus of `classGaussSum J g x₀ α b` is at most the
volume of `g L` times the volume of `g w L`, where `L` is the lattice of integral vectors.
`classGaussSum J g x₀ α b` is the integral over the class `x₀ + g L` of `ψ (τ b (x* J x - α))`, with
`τ` the fixed integral element satisfying `τ + τ̄ = 1`. -/
lemma enorm_classGaussSum_sq_le (hJ : IsUnimodular P.integers J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    (g : Aˣ) (x₀ : κ → A) (α : A) {b : A} (hb : star b = -b) {w : Aˣ}
    (hw : ∀ c ∈ P.integers, (g * star g).val * b * c ∈ P.integers → w⁻¹.val * c ∈ P.integers) :
    ‖classGaussSum J g x₀ α b‖ₑ ^ 2 ≤
      P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ := by
  -- The square is the integral over `d ∈ M = g L` of the autocorrelation `corr d`. Up to a phase
  -- this is the integral of a character of `M`, which is trivial only for `d ∈ N = g w L`.
  let M : AddSubgroup (κ → A) := latticeMultiple κ g
  let N : Set (κ → A) := latticeMultiple κ (g * w)
  have M_open : IsOpen (M : Set (κ → A)) := isOpen_latticeMultiple g
  have M_compact : IsCompact (M : Set (κ → A)) := isCompact_latticeMultiple g
  let F (y : κ → A) : ℂ := P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))
  have hψ_cont : Continuous P.ψ := P.continuous_psi
  have F_cont : Continuous F := by fun_prop
  let corr (d : κ → A) : ℂ := ∫ y in M, conj (F y) * F (y + d)
  have h_char (d y y' : κ → A) : P.ψ (b * (star (y + y') ⬝ᵥ J *ᵥ d)) =
      P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star y' ⬝ᵥ J *ᵥ d)) := by
    rw [star_add, add_dotProduct, mul_add, P.ψ.map_add_eq_mul]
  have h_phase (y d : κ → A) : conj (F y) * F (y + d) =
      P.ψ (P.element * b * (star d ⬝ᵥ J *ᵥ d)) *
        (P.ψ (b * (star x₀ ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star y ⬝ᵥ J *ᵥ d))) := by
    simp only [F, ← add_assoc x₀]
    rw [conj_psi_mul_psi_add hJ.left hψ hb, h_char]
  have h_corr (d : κ → A) (hd : d ∈ M) :
      ‖corr d‖ₑ ≤ N.indicator (fun _ ↦ volume (M : Set (κ → A))) d := by
    simp only [corr, h_phase, integral_const_mul]
    rw [setIntegral_char M_open (χ := fun y : κ → A ↦ P.ψ (b * (star y ⬝ᵥ J *ᵥ d))) (h_char d)]
    split_ifs with h_triv
    · have h_mem : d ∈ N := mem_latticeMultiple_mul_of_psi_eq_one hJ hw hd h_triv
      have h_norm (a : A) : ‖P.ψ a‖ₑ = 1 := by simp [← ofReal_norm, P.norm_psi]
      rw [indicator_of_mem h_mem]
      simpa [h_norm, ← ofReal_norm, Measure.real] using ofReal_toReal_le
    · simp
  have h_sq : conj (∫ y in M, F y) * ∫ y in M, F y = ∫ d in M, corr d := by
    have h_cont : Continuous (uncurry fun (y d : κ → A) ↦ conj (F y) * F (y + d)) := by
      fun_prop
    have h_integrable : Integrable (uncurry fun (y d : κ → A) ↦ conj (F y) * F (y + d))
        ((volume.restrict M).prod (volume.restrict M)) := by
      rw [Measure.prod_restrict]
      exact ContinuousOn.integrableOn_compact (μ := volume.prod volume) (M_compact.prod M_compact)
        h_cont.continuousOn
    rw [← integral_conj, ← integral_mul_const, ← integral_integral_swap h_integrable]
    refine setIntegral_congr_fun M_open.measurableSet fun y hy ↦ ?_
    rw [integral_const_mul, setIntegral_add_left_eq_self_of_mem F hy]
  calc ‖classGaussSum J g x₀ α b‖ₑ ^ 2
    _ = ‖∫ d in M, corr d‖ₑ := by rw [← h_sq, enorm_mul, RCLike.enorm_conj, sq, classGaussSum]
    _ ≤ ∫⁻ d in M, ‖corr d‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ d in M, N.indicator (fun _ ↦ volume (M : Set (κ → A))) d :=
      setLIntegral_mono' M_open.measurableSet h_corr
    _ ≤ ∫⁻ d, N.indicator (fun _ ↦ volume (M : Set (κ → A))) d := setLIntegral_le_lintegral _ _
    _ = P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ := by
      rw [lintegral_indicator_const (isOpen_latticeMultiple _).measurableSet,
        volume_latticeMultiple, volume_latticeMultiple, Units.val_mul, map_mul]

end Weyl

variable {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- For a unit `g`, a vector `x₀` and `α : A`, the Gauss sums of the class `x₀ + g L` at level `α`
are integrable in the skew frequency `b` for the measure `P.skewMeasure` as soon as their modulus
has a finite integral. -/
lemma integrable_classGaussSum {g : Aˣ} {x₀ : κ → A} {α : A}
    (h_lt : ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure < ∞) :
    Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b) P.skewMeasure := by
  have hψ_cont : Continuous P.ψ := P.continuous_psi
  have h_cont : Continuous (uncurry fun (b : skewAdjoint A) (y : κ → A) ↦
      P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))) := by
    fun_prop
  have h_meas : AEStronglyMeasurable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b)
      P.skewMeasure := by
    simp only [classGaussSum]
    exact h_cont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  exact ⟨h_meas, h_lt⟩

/-- Fourier inversion for a class. Let the measures `l t` disintegrate Haar measure along the
hermitian form of `J`, and let `ψ` be trivial on traces. If the Gauss sums of the class
`residueClass g x₀ = x₀ + g L` are integrable over the skew frequencies for the measure
`P.skewMeasure`, their integral is the mass of the class on the quadric `x* J x = δ⁻¹ t`, where
`δ = P.skewUnit`. -/
lemma integral_classGaussSum (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b)
      P.skewMeasure) :
    ∫ b : skewAdjoint A, classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b ∂P.skewMeasure =
      (l t (residueClass g x₀)).toReal := by
  classical
  let f : (κ → A) → ℝ≥0 := (residueClass g x₀).indicator 1
  have h_clopen : IsClopen (residueClass g x₀) :=
    ⟨(isCompact_residueClass g x₀).isClosed, isOpen_residueClass g x₀⟩
  have hf : Continuous f := h_clopen.continuous_indicator continuous_one
  have h_supp : HasCompactSupport f :=
    .intro (isCompact_residueClass g x₀) fun x hx ↦ indicator_of_notMem hx 1
  have h_sum (b : skewAdjoint A) :
      ∫ x : κ → A, f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t)) =
        classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b := by
    rw [classGaussSum, ← integral_indicator (isOpen_latticeMultiple g).measurableSet,
      ← integral_add_left_eq_self _ x₀]
    refine integral_congr_ae (.of_forall fun y : κ → A ↦ ?_)
    simp [f, residueClass, indicator_apply, apply_ite NNReal.toReal, apply_ite Complex.ofReal]
  have h_mass : ∫⁻ x, f x ∂l t = l t (residueClass g x₀) := by
    rw [← lintegral_indicator_one h_clopen.isOpen.measurableSet]
    simp [f, ENNReal.coe_indicator, Pi.one_def]
  rw [← h_mass]
  simp only [← h_sum] at h_int ⊢
  exact integral_skewMeasure_eq_toReal_lintegral h hJ hψ hf h_supp t h_int

/-- Let the measures `l t` disintegrate Haar measure along the hermitian form of `J`, and let `ψ` be
trivial on traces. The mass of the class `residueClass g x₀ = x₀ + g L` on the quadric
`x* J x = δ⁻¹ t`, where `δ = P.skewUnit`, is at most the integral of the modulus of its Gauss sums
over the skew frequencies, for the measure `P.skewMeasure`. -/
lemma measure_residueClass_le_lintegral (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A) :
    l t (residueClass g x₀) ≤
      ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b‖ₑ ∂P.skewMeasure := by
  classical
  let α : A := P.skewUnit⁻¹.val * t
  obtain h_top | h_lt :=
    eq_top_or_lt_top (∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure)
  · exact le_top.trans h_top.ge
  have h_int : Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b) P.skewMeasure :=
    integrable_classGaussSum h_lt
  have : IsFiniteMeasureOnCompacts (l t) := h.isFiniteMeasureOnCompacts t
  have h_fin : l t (residueClass g x₀) ≠ ∞ := (isCompact_residueClass g x₀).measure_ne_top
  calc l t (residueClass g x₀)
    _ = ‖∫ b : skewAdjoint A, classGaussSum J g x₀ α b ∂P.skewMeasure‖ₑ := by
      rw [integral_classGaussSum h hJ hψ g x₀ t h_int]
      simp [← ofReal_norm, h_fin]
    _ ≤ _ := enorm_integral_le_lintegral_enorm _

end New.Floors.IntegralPlace

end GrhPort7

-- Lib.SiegelWeil.OneVector.SemilocalDensityBounds
section GrhPort8

/-!
# Bounds for local densities at finitely many finite places

Let `A` be a finite place in the sense of `New.Floors.IntegralPlace`, which may be a product of
several completions, with ring of integers `R` and modulus `modulus`. Let `L` be the lattice of
integral vectors, let the character `ψ` be trivial on traces, and let `ζ_R(μ) = New.idealZeta R μ`
be at most `2`. No uniformizer is assumed: the Gauss sums are summed over the ideals of `R`.

* `New.Floors.IntegralPlace.measure_residueClass_le_idealZeta`: for a unimodular hermitian form of
  rank at least `2 μ + 1`, a class modulo `g L` has mass at most `ζ_R(μ) (modulus g)⁻¹` times its
  volume on each quadric.
* `New.Floors.IntegralPlace.one_add_enorm_measure_intVectors_sub_one_le`: on an integral quadric the
  mass of `L` differs from `1` by at most `ζ_R(μ) - 1`.

Notions from other files:
* `IntegralPlace A`: the data `integers`, `ψ`, `element`, `skewUnit`, `skewMeasure` and `modulus` of
  the place; `element` has trace `1`, and `skewMeasure` is a measure on the skew elements `b`, those
  with `b̄ = -b`. `skewUnit` is a unit of `A` with integral inverse, and
  `(a, b) ↦ element skewUnit⁻¹ a + b` carries `skewMeasure ⊗ skewMeasure` to Haar measure.
* `IsUnimodular R J`: the matrix `J` is hermitian and lies in `GL_n(R)`.
* `IsDisintegration volume J l`: the measures `l t`, on the quadrics `x* J x = skewUnit⁻¹ t`,
  disintegrate the Haar measure.
* `classGaussSum J g x₀ α b`: the integral of `ψ (element b (x* J x - α))` over the class
  `x₀ + g L`.

## Relation to the literature

Known result: bounds for local densities of hermitian forms by Gauss sums, part of Siegel's formula
for representing a number by a hermitian form. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

namespace New.Floors.IntegralPlace

open Matrix MeasureTheory ENNReal Fintype FloorGroups Place Set Function SemilocalField

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {μ : ℕ}

/-- At a finite place `A` with ring of integers `R`, let `u` be a unit of `A`, and let `skewMeasure`
be the measure of the place on the skew `b` (those with `b̄ = -b`). Then the square of the measure
of the set of the skew `b` with `u b ∈ R` is at most `(modulus u)⁻¹`, where `modulus x` is the
factor by which multiplication by `x` scales Haar measure. -/
lemma skewMeasure_setOf_mul_mem_sq_le (u : Aˣ) :
    P.skewMeasure {b : skewAdjoint A | u.val * b.val ∈ P.integers} ^ 2 ≤ (P.modulus u)⁻¹ := by
  -- With `τ = element` and `δ = skewUnit`, the map `(a, b) ↦ τ δ⁻¹ a + b` preserves measure and
  -- sends `S × S` into `u⁻¹ R`.
  let S : Set (skewAdjoint A) := {b : skewAdjoint A | u.val * b.val ∈ P.integers}
  have h_sub : S ×ˢ S ⊆ (fun p : skewAdjoint A × skewAdjoint A ↦
      P.element * P.skewUnit⁻¹ * p.1.val + p.2.val) ⁻¹' {x : A | u.val * x ∈ P.integers} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    -- the goal is membership in the preimage
    change u.val * (P.element * P.skewUnit⁻¹ * a.val + b.val) ∈ P.integers
    rw [mul_add, mul_left_comm]
    exact add_mem (mul_mem (mul_mem P.element_mem P.skewUnit_inv_mem) ha) hb
  calc P.skewMeasure S ^ 2
    _ = (P.skewMeasure.prod P.skewMeasure) (S ×ˢ S) := by rw [Measure.prod_prod, sq]
    _ ≤ volume {x : A | u.val * x ∈ P.integers} :=
      (measure_mono h_sub).trans (P.measurePreserving_split.measure_preimage_le _)
    _ = (P.modulus u)⁻¹ := volume_setOf_mul_mem u

/-- A generator of `R + ν R`. For every `ν` there is a unit `η` of `A` that is congruent to `ν`
modulo the ring of integers `R` and such that `η c` is integral exactly when `c` and `ν c` are. So
`η⁻¹` generates the ideal of the `c ∈ R` with `ν c ∈ R`. -/
lemma exists_unit_sub_mem (ν : A) :
    ∃ η : Aˣ, η.val - ν ∈ P.integers ∧ ∀ c : A,
      η.val * c ∈ P.integers ↔ c ∈ P.integers ∧ ν * c ∈ P.integers := by
  -- Cut `A` by an idempotent `e`. Take `η = ν` on the part of `e`, where `ν⁻¹` is integral, and
  -- `η = 1` on the part of `1 - e`, where `ν` is integral.
  obtain ⟨e, he, h_le⟩ : ∃ e : P.integers, e.val * e = e ∧
      P.integers ∙ (1 : A) ⊔ P.integers ∙ ν ≤ P.integers ∙ (1 - e * (1 - ν)) :=
        P.isAdelic.isValuationPair 1 ν
  have h_dvd : (∃ r : P.integers, r.val * (1 - e * (1 - ν)) = 1) ∧
      ∃ s : P.integers, s.val * (1 - e * (1 - ν)) = ν := by
    simpa [Submodule.mem_span_singleton, Subring.smul_def] using h_le
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := h_dvd
  obtain ⟨η, hη⟩ : IsUnit (1 - e.val * (1 - ν)) := .of_mul_eq_one_right _ hr
  rw [← hη] at hr hs
  have h_sub : η.val - ν ∈ P.integers := by
    have h_eq : η.val - ν = ((1 - e) * (1 - s) : P.integers) := by
      push_cast
      -- from `η = 1 - e (1 - ν)`, `s η = ν` and `e e = e`
      linear_combination (1 - s * (1 - e.val)) * hη + (1 - e.val) * hs - s * (1 - ν) * he
    rw [h_eq]
    exact SetLike.coe_mem _
  refine ⟨η, h_sub, fun c : A ↦ ⟨fun hc ↦ ?_, fun ⟨hc, hνc⟩ ↦ ?_⟩⟩
  · -- Multiply `η c ∈ R` by `r`, where `r η = 1`, and by `s`, where `s η = ν`.
    constructor
    · simpa [← mul_assoc, hr] using mul_mem r.property hc
    · simpa [← mul_assoc, hs] using mul_mem s.property hc
  · -- `η c = (η - ν) c + ν c`
    simpa [sub_mul] using add_mem (mul_mem h_sub hc) hνc

variable [Fintype κ] [DecidableEq κ] {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- Let `ζ_R(μ) ≤ 2`, where `ζ_R(μ) = idealZeta R μ` is the sum of `[R : I] ^ (-μ)` over the ideals
of finite index. Let `J` be unimodular of rank at least `2 μ + 1` and let `ψ` be trivial on traces.
The Gauss sum `classGaussSum J g x₀ α b` is the integral of `ψ (τ b (x* J x - α))` over the class
`x₀ + g L`, where `τ = element` is the place's fixed integral element with `τ + τ̄ = 1` (independent
of `b`) and `L` is the lattice of integral vectors. Over the skew frequencies `b`, its absolute
value has integral at most `ζ_R(μ) (modulus g)⁻¹` times the volume `modulus g ^ card κ` of the
class, where `modulus g` is the factor by which multiplication by `g` scales Haar measure. -/
lemma lintegral_enorm_classGaussSum_le_idealZeta (hJ : IsUnimodular P.integers J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) (g : Aˣ) (x₀ : κ → A) (α : A) :
    ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure ≤
      idealZeta P.integers μ * ((P.modulus g)⁻¹ * P.modulus g ^ card κ) := by
  -- Sort the `b` by the ideal `I = w R` of the `c ∈ R` with `g ḡ b c ∈ R`. In squares, the Gauss
  -- sum saves `[R : I] ^ card κ`, and the set `S I` of the `b` costs `[R : I] (modulus g)⁻¹ ^ 2`.
  let S (I : Ideal P.integers) : Set (skewAdjoint A) :=
    {b : skewAdjoint A | ∀ c ∈ P.integers.subtype '' I, (g * star g).val * b.val * c ∈ P.integers}
  rw [← setLIntegral_univ]
  refine lintegral_le_idealZeta_mul hμ S (.of_forall fun b _ ↦ ?_)
  show ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧ b ∈ S I ∧
    (I.cardQuot : ℝ≥0∞) ^ μ * (‖classGaussSum J g x₀ α b‖ₑ * P.skewMeasure (S I)) ≤
      (P.modulus g)⁻¹ * P.modulus g ^ card κ
  obtain ⟨w, hw⟩ : ∃ w : Aˣ, ∀ c : A,
      w⁻¹.val * c ∈ P.integers ↔ c ∈ P.integers ∧ (g * star g).val * b.val * c ∈ P.integers := by
    obtain ⟨η, -, hη⟩ : ∃ η : Aˣ, η.val - (g * star g).val * b.val ∈ P.integers ∧
        ∀ c : A, η.val * c ∈ P.integers ↔ c ∈ P.integers ∧ (g * star g).val * b.val * c ∈
          P.integers :=
      exists_unit_sub_mem ((g * star g).val * b.val)
    exact ⟨η⁻¹, by simpa only [inv_inv] using hη⟩
  have h_one_mem : w⁻¹.val * w.val ∈ P.integers := by simp
  have hw_int : w.val ∈ P.integers := ((hw w).1 h_one_mem).left
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ : ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧
      P.integers.subtype '' I = {x : A | w⁻¹.val * x ∈ P.integers} ∧ I.cardQuot = (P.modulus w)⁻¹ :=
    exists_ideal_cardQuot_eq w hw_int
  have hb_mem : b ∈ S I := fun c hc ↦ ((hw c).1 (hI_eq.subset hc)).right
  have h_gauss : ‖classGaussSum J g x₀ α b‖ₑ ^ 2 ≤
      P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ :=
    enorm_classGaussSum_sq_le hJ hψ g x₀ α skewAdjoint.star_val_eq fun c hc hc' ↦
      (hw c).2 ⟨hc, hc'⟩
  have h_set : P.skewMeasure (S I) ^ 2 ≤ (P.modulus g)⁻¹ ^ 2 * (P.modulus w)⁻¹ := by
    have h_sub : S I ⊆ {b' : skewAdjoint A | (g * star g * w).val * b'.val ∈ P.integers} := by
      intro b' hb'
      have hw_mem : w.val ∈ P.integers.subtype '' I := hI_eq.superset (by simp)
      simpa [mul_right_comm] using hb' w hw_mem
    calc P.skewMeasure (S I) ^ 2
      _ ≤ (P.modulus (g * star g * w).val)⁻¹ := by
        grw [measure_mono h_sub, skewMeasure_setOf_mul_mem_sq_le]
      _ = (P.modulus g)⁻¹ ^ 2 * (P.modulus w)⁻¹ := by simp [ENNReal.mul_inv, sq]
  refine ⟨I, hI_ne, hb_mem, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, card κ = 2 * μ + 1 + k := Nat.exists_eq_add_of_le h_rank
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hI_card]
  calc ((P.modulus w)⁻¹ ^ μ * (‖classGaussSum J g x₀ α b‖ₑ * P.skewMeasure (S I))) ^ 2
    _ ≤ ((P.modulus w)⁻¹ ^ μ) ^ 2 * (P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ *
        ((P.modulus g)⁻¹ ^ 2 * (P.modulus w)⁻¹)) := by
      grw [mul_pow, mul_pow, h_gauss, h_set]
    _ = ((P.modulus g)⁻¹ * P.modulus g ^ card κ) ^ 2 *
        (P.modulus w * (P.modulus w)⁻¹) ^ (2 * μ + 1) * P.modulus w ^ k := by
      rw [hk]
      ring
    _ ≤ ((P.modulus g)⁻¹ * P.modulus g ^ card κ) ^ 2 := by
      have hw_mul : P.modulus w * (P.modulus w)⁻¹ ≤ 1 := (P.modulus w).mul_inv_le_one
      have hw_le : P.modulus w ≤ 1 := modulus_le_one w hw_int
      grw [hw_mul, hw_le, one_pow, one_pow, mul_one, mul_one]

/-- The mass of a class `x₀ + g L` on a quadric, for any unit `g`, where `L` is the lattice of
integral vectors and `modulus g` is the factor by which multiplication by `g` scales Haar measure.
Let `ζ_R(μ) ≤ 2`, where `ζ_R(μ) = idealZeta R μ` is the sum of `[R : I] ^ (-μ)` over the ideals of
finite index. Let `J` be unimodular of rank at least `2 μ + 1`, let the measures `l t`, on the
quadrics `x* J x = skewUnit⁻¹ t` for skew `t`, disintegrate Haar measure, and let `ψ` be trivial on
traces. Then the class has mass at most `ζ_R(μ) (modulus g)⁻¹` times its volume for every `l t`. -/
theorem measure_residueClass_le_idealZeta (h : P.IsDisintegration volume J l)
    (hJ : IsUnimodular P.integers J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
      (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A) :
    l t (residueClass g x₀) ≤ idealZeta P.integers μ * (P.modulus g)⁻¹ * volume
      (residueClass g x₀) := by
  have hJ_herm : Jᴴ = J := hJ.left
  grw [measure_residueClass_le_lintegral h hJ_herm hψ,
    lintegral_enorm_classGaussSum_le_idealZeta hJ hψ hμ h_rank, volume_residueClass, mul_assoc]

/-- At the unit class, the Gauss sum at an integral frequency is `1`: let `J` be unimodular, let `α`
and `b` be integral, and recall that `classGaussSum J 1 0 α b` is the integral of
`ψ (element b (x* J x - α))` over the integral vectors `x`. Then this integral is `1`. -/
lemma classGaussSum_one_zero_eq_one (hJ : IsUnimodular P.integers J) {α b : A} (hα : α ∈ P.integers)
    (hb : b ∈ P.integers) : classGaussSum J 1 0 α b = 1 := by
  obtain ⟨-, V, hV : V ∈ intGL κ P.integers, rfl⟩ := hJ
  have h_phase (y : κ → A) (hy : y ∈ latticeMultiple κ (1 : Aˣ)) :
      P.ψ (P.element * b * (star (0 + y) ⬝ᵥ V.val *ᵥ (0 + y) - α)) = 1 := by
    have hy_int : y ∈ intVectors P.integers κ := fun i ↦ by simpa using mem_latticeMultiple.1 hy i
    have h_norm : star y ⬝ᵥ V.val *ᵥ y ∈ P.integers :=
      sum_mem fun i _ ↦ mul_mem (P.isAdelic.star_mem (hy_int i)) (hV.isIntMatrix.mulVec hy_int i)
    rw [zero_add]
    exact (P.self_dual _).2 (sub_mem h_norm hα) (P.element * b) (mul_mem P.element_mem hb)
  rw [classGaussSum, setIntegral_congr_fun (isOpen_latticeMultiple 1).measurableSet h_phase]
  simp [Measure.real, volume_latticeMultiple, Set.univ_inter]

/-- The mass of the lattice on an integral quadric. Let `ζ_R(μ) ≤ 2`, where
`ζ_R(μ) = idealZeta R μ` is the sum of `[R : I] ^ (-μ)` over the ideals of finite index. Let `J` be
unimodular of rank at least `2 μ + 1`, let the measures `l t`, on the quadrics
`x* J x = skewUnit⁻¹ t` for skew `t`, disintegrate Haar measure, and let `ψ` be trivial on traces.
For integral `t`, the mass of the lattice `intVectors R κ` of integral vectors for `l t` differs
from `1` by at most `ζ_R(μ) - 1`. -/
theorem one_add_enorm_measure_intVectors_sub_one_le (h : P.IsDisintegration volume J l)
    (hJ : IsUnimodular P.integers J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
      (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) {t : skewAdjoint A} (ht : t.val ∈ P.integers) :
    1 + ‖(l t (intVectors P.integers κ : Set (κ → A))).toReal - 1‖ₑ ≤ idealZeta P.integers μ := by
  -- The mass of the lattice is the integral of its Gauss sums `G b` over all skew `b`. The integral
  -- `b` contribute exactly `1`, both to the mass and to the bound.
  have hJ_herm : Jᴴ = J := hJ.left
  let α : A := P.skewUnit⁻¹.val * t
  let G (b : skewAdjoint A) : ℂ := classGaussSum J 1 0 α b
  let S : Set (skewAdjoint A) := {b : skewAdjoint A | b.val ∈ P.integers}
  have hS : MeasurableSet S := isOpen_O.measurableSet.preimage (by fun_prop)
  have h_total : ∫⁻ b : skewAdjoint A, ‖G b‖ₑ ∂P.skewMeasure ≤ idealZeta P.integers μ := by
    simpa using lintegral_enorm_classGaussSum_le_idealZeta hJ hψ hμ h_rank 1 0 α
  have hG_int : Integrable G P.skewMeasure :=
    integrable_classGaussSum (h_total.trans_lt (hμ.trans_lt ofNat_lt_top))
  have hG_one (b : skewAdjoint A) (hb : b ∈ S) : G b = 1 :=
    classGaussSum_one_zero_eq_one hJ (mul_mem P.skewUnit_inv_mem ht) hb
  have h_head : ∫ b : skewAdjoint A in S, G b ∂P.skewMeasure = 1 := by
    rw [setIntegral_congr_fun hS hG_one]
    simp [Measure.real, S, P.skewMeasure_setOf_mem, Set.univ_inter]
  have h_class : (intVectors P.integers κ : Set (κ → A)) = residueClass 1 0 := by
    simp [residueClass, mem_latticeMultiple, intVectors]
  have h_tail : (((l t (intVectors P.integers κ : Set (κ → A))).toReal - 1 : ℝ) : ℂ) =
      ∫ b : skewAdjoint A in Sᶜ, G b ∂P.skewMeasure := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, h_class,
      ← integral_classGaussSum h hJ_herm hψ 1 0 t hG_int, ← integral_add_compl hS hG_int, h_head,
      add_sub_cancel_left]
  have h_norm_tail : ‖(l t (intVectors P.integers κ : Set (κ → A))).toReal - 1‖ₑ =
      ‖∫ b : skewAdjoint A in Sᶜ, G b ∂P.skewMeasure‖ₑ := by
    rw [← h_tail, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  calc 1 + ‖(l t (intVectors P.integers κ : Set (κ → A))).toReal - 1‖ₑ
    _ = ‖∫ b : skewAdjoint A in S, G b ∂P.skewMeasure‖ₑ +
        ‖∫ b : skewAdjoint A in Sᶜ, G b ∂P.skewMeasure‖ₑ := by
      rw [h_head, enorm_one, h_norm_tail]
    _ ≤ ∫⁻ b : skewAdjoint A, ‖G b‖ₑ ∂P.skewMeasure := by
      grw [enorm_integral_le_lintegral_enorm, enorm_integral_le_lintegral_enorm,
        lintegral_add_compl _ hS]
    _ ≤ idealZeta P.integers μ := h_total

end New.Floors.IntegralPlace

end GrhPort8

-- Lib.SiegelWeil.OneVector.StandardQuadrics
section GrhPort9

/-!
# The quadrics of the standard form at a finite place

At a finite place the standard hermitian form of rank at least two has a basis that begins with a
hyperbolic pair. So the volume disintegrates along the form, and the local density bound applies to
the measures of its quadrics.

* `New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis`: the disintegration.
* `New.Floors.IntegralPlace.exists_kernel_isDisintegration_le`: if ψ is trivial on traces,
  ζ_R(μ) ≤ 2 and the rank is at least 2μ + 2, then some s-finite kernel is a disintegration of the
  volume for which the points y of a quadric with u y integral, for a unit u, have bounded mass.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures on the quadrics of a form, continuous
  in the index, whose integral over the index is a given measure.
* `New.Floors.Place.quadricMeasure`: the measure on a quadric of a hyperbolic plane plus a form.
* `New.idealZeta`: the sum ζ_R(s) of [R : I]^(−s) over the ideals I of finite index in R.
* `New.Floors.coordinateBox`: the vectors with all coordinates in a given set.

## Relation to the literature

Known result: a local density bound for hermitian forms. See
`Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ProbabilityTheory ENNReal Fintype FloorGroups Place SemilocalField
  Function

section Place

variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Let `B` have as many columns as rows, with Gram matrix `planeSumGram S` for the form `T`: a
hyperbolic plane plus `S`. Let `det T` have modulus one (a matrix scales the volume by the modulus
of its determinant) and let `S` be hermitian with `S * S = 1`, so that the columns of `B` are a
basis. Then `B` carries the measures `P.quadricMeasure S b`, on the quadrics of norm `δ⁻¹ b` for
`planeSumGram S` (`δ = P.skewUnit`), to a disintegration of the volume along `T`: they are the fiber
measures of the volume on the quadrics `x* T x = δ⁻¹ b`. -/
lemma Place.isDisintegration_map_quadricMeasure {T : Matrix ι ι A}
    {S : Matrix κ κ A} {B : Matrix ι (Fin 2 ⊕ κ) A} (h_gram : Bᴴ * T * B = planeSumGram S)
    (h_card : card ι = card (Fin 2 ⊕ κ)) (hT : P.modulus T.det = 1) (hS : Sᴴ = S)
    (hS_sq : S * S = 1) :
    P.IsDisintegration volume T
      fun b : skewAdjoint A ↦ (P.quadricMeasure S b).map (B *ᵥ ·) := by
  have h_plane : planeSumGram S * planeSumGram S = 1 := by
    simp [fromBlocks_multiply, hS_sq, ← one_fin_two]
  -- Reindex the columns of `B` to get a square matrix `M`. Its Gram matrix has square one.
  let e : ι ≃ Fin 2 ⊕ κ := equivOfCardEq h_card
  let M : Matrix ι ι A := B * inclMatrix A e
  have gram_sq : (Mᴴ * T * M) ^ 2 = 1 := by
    rw [gram_mul, h_gram, gram_inclMatrix, sq, submatrix_mul_equiv, h_plane, submatrix_one_equiv]
  have h_unit : IsUnit M.det := by
    rw [sq, ← mul_assoc] at gram_sq
    exact isUnit_det_of_left_inverse gram_sq
  -- Taking determinants, `modulus M.det ^ 4 = 1`; so `B` keeps the volume.
  have h_mod : P.modulus M.det = 1 := by
    have h_star : P.modulus (star M.det) = P.modulus M.det := (P.modulus_star_and_neg M.det).left
    have h_pow : P.modulus M.det ^ 4 = 1 :=
      calc
        P.modulus M.det ^ 4 = (P.modulus (star M.det) * P.modulus T.det * P.modulus M.det) ^ 2 := by
          rw [h_star, hT]
          ring
        _ = P.modulus ((Mᴴ * T * M) ^ 2).det := by
          simp only [det_pow, det_mul, det_conjTranspose, map_pow, map_mul]
        _ = 1 := by rw [gram_sq, det_one, map_one]
    exact (ENNReal.pow_right_strictMono four_ne_zero).injective (h_pow.trans (one_pow 4).symm)
  have h_vol : volume.map (B *ᵥ ·) = volume :=
    calc
      volume.map (B *ᵥ ·) = (volume.map (inclMatrix A e *ᵥ ·)).map (B *ᵥ ·) := by
        rw [(measurePreserving_inclMatrix e).map_eq]
      _ = volume.map (M *ᵥ ·) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        simp only [M, comp_def, mulVec_mulVec]
      _ = volume := by rw [P.map_mulVec_volume ι M h_unit, h_mod, inv_one, one_smul]
  have h_left : planeSumGram S * (Bᴴ * T) * B = 1 := by
    rw [Matrix.mul_assoc, h_gram, h_plane]
  rw [← h_vol]
  exact (isDisintegration_quadricMeasure hS).map h_gram h_left

end Place

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

/-- A finite type with at least two elements has the cardinality of a pair plus a rest. -/
lemma card_eq_card_pair_sum (h : 2 ≤ card κ) : card κ = card (Fin 2 ⊕ Fin (card κ - 2)) := by
  rw [card_sum, card_fin, card_fin, Nat.add_sub_cancel' h]

/-- At a finite place, the standard hermitian form of rank at least two has a basis that begins
with a hyperbolic pair and ends with orthonormal vectors: its Gram matrix is `planeSumGram 1`. -/
lemma IntegralPlace.exists_hyperbolic_basis (h : 2 ≤ card κ) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 := by
  -- With `c̄ c = -1` and `τ + τ̄ = 1`, two orthonormal vectors `x`, `y` give the hyperbolic pair
  -- `x + c y`, `τ̄ x - τ c y`.
  obtain ⟨c, -, hc⟩ : ∃ c : A, c ∈ P.integers ∧ star c * c = -1 := P.isAdelic.exists_norm_neg_one
  have hτ : P.element + star P.element = 1 := P.element_add_star
  let e : κ ≃ Fin 2 ⊕ Fin (card κ - 2) := equivOfCardEq (card_eq_card_pair_sum h)
  let C : Matrix (Fin 2) (Fin 2) A := !![1, star P.element; c, -(P.element * c)]
  have hC : Cᴴ * C = !![0, 1; 1, 0] :=
    calc
      Cᴴ * C = !![1 + star c * c, star P.element - P.element * (star c * c);
          P.element - star P.element * (star c * c),
            P.element * star P.element + P.element * star P.element * (star c * c)] := by
        simp [C, ← ext_iff, Matrix.mul_apply, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
      _ = !![0, 1; 1, 0] := by simp [hc, hτ, add_comm (star P.element)]
  -- The basis is `C` on the first two vectors and the identity on the rest.
  let D : Matrix (Fin 2 ⊕ Fin (card κ - 2)) (Fin 2 ⊕ Fin (card κ - 2)) A := fromBlocks C 0 0 1
  have hD : Dᴴ * D = planeSumGram 1 := by
    simp [D, fromBlocks_conjTranspose, fromBlocks_multiply, hC]
  refine ⟨D.submatrix e id, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hD, submatrix_id_id]

variable [DecidableEq κ]

/-- Let `A` be a finite place and let `κ` have at least two elements. Let `B` be a basis for the
standard form on `κ → A` with Gram matrix `planeSumGram 1`: a hyperbolic pair, then orthonormal
vectors. It carries the measures `P.quadricMeasure 1 b`, for skew `b`, on the quadrics of norm
`δ⁻¹ b` for `planeSumGram 1` (`δ = P.skewUnit`), to a disintegration of the volume along
`x ↦ x* x`: they are its fiber measures on the quadrics `x* x = δ⁻¹ b`. -/
lemma IntegralPlace.isDisintegration_of_hyperbolic_basis (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) :
    P.IsDisintegration volume (1 : Matrix κ κ A)
      fun b : skewAdjoint A ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·) :=
  have h_gram : Bᴴ * (1 : Matrix κ κ A) * B = planeSumGram 1 := by rw [Matrix.mul_one, hB]
  have h_det : P.modulus (1 : Matrix κ κ A).det = 1 := by simp
  isDisintegration_map_quadricMeasure h_gram (card_eq_card_pair_sum h_rank) h_det
    conjTranspose_one (mul_one 1)

/-- Let A be a finite place whose additive character ψ is trivial on traces x + x̄, let ζ_R(μ) ≤ 2,
and let κ have r + 1 ≥ 2μ + 2 elements. Then the volume of A^κ disintegrates along the standard
form x ↦ x* x into an s-finite kernel l, with l β on the quadric x* x = δ⁻¹ β for skew β, and for a
unit u the set `coordinateBox` of the points y with all u y_i in R has mass at most ζ_R(μ) |u|^(-r)
for each l β. Here R is the ring of integers of A, δ = `skewUnit`, ζ_R(μ) = `idealZeta R μ` is the
sum of [R : I]^(-μ) over the ideals I of finite index, and |x| = `modulus x` is the factor by which
multiplication by x scales the volume of A. -/
theorem IntegralPlace.exists_kernel_isDisintegration_le {μ r : ℕ}
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (hμ : idealZeta P.integers μ ≤ 2) (h_card : card κ = r + 1)
    (h_rank : 2 * μ + 1 ≤ r) :
    ∃ l : Kernel (skewAdjoint A) (κ → A), IsSFiniteKernel l ∧
      P.IsDisintegration volume (1 : Matrix κ κ A) l ∧
      ∀ (β : skewAdjoint A) (u : Aˣ), l β (coordinateBox κ {x : A | u.val * x ∈ P.integers}) ≤
        idealZeta P.integers μ * (P.modulus u)⁻¹ ^ r := by
  have h_two : 2 ≤ card κ := by lia
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_two
  -- The kernel is the image of the measure of the parameters under the flat chart, followed by B.
  obtain ⟨l, h_sfinite, hl⟩ := exists_kernel_eq_map (volume.prod P.skewMeasure)
    (K := fun q : skewAdjoint A × (A × (Fin (card κ - 2) → A)) × skewAdjoint A ↦
      B *ᵥ flatChart 1 q.1 q.2) (by fun_prop)
  have h_dis : P.IsDisintegration volume (1 : Matrix κ κ A) l := by
    have h_eq : (l : skewAdjoint A → Measure (κ → A)) =
        fun b : skewAdjoint A ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·) := by
      ext1 b
      rw [hl, Measure.map_map (by fun_prop) (by fun_prop), comp_def]
    rw [h_eq]
    exact P.isDisintegration_of_hyperbolic_basis h_two hB
  refine ⟨l, h_sfinite, h_dis, fun β u ↦ ?_⟩
  -- These points are the class of 0 modulo u⁻¹, of volume |u|^(-(r+1)).
  have h_class : coordinateBox κ {x : A | u.val * x ∈ P.integers} = residueClass u⁻¹ 0 := by
    simp [Set.ext_iff, residueClass, mem_latticeMultiple]
  have h_one : IsUnimodular P.integers (1 : Matrix κ κ A) :=
    ⟨conjTranspose_one, 1, one_mem _, Units.val_one⟩
  have h_cancel : P.modulus u * (P.modulus u)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  calc
    l β (coordinateBox κ {x : A | u.val * x ∈ P.integers}) = l β (residueClass u⁻¹ 0) := by
      rw [h_class]
    _ ≤ idealZeta P.integers μ * (P.modulus ↑u⁻¹)⁻¹ * volume (residueClass u⁻¹ (0 : κ → A)) :=
      measure_residueClass_le_idealZeta h_dis h_one hψ hμ (by lia) u⁻¹ 0 β
    _ = idealZeta P.integers μ * (P.modulus u * (P.modulus u)⁻¹) * (P.modulus u)⁻¹ ^ r := by
      rw [volume_residueClass, h_card, modulus_inv, inv_inv, pow_succ']
      ring
    _ = idealZeta P.integers μ * (P.modulus u)⁻¹ ^ r := by rw [h_cancel, mul_one]

end New.Floors

end
end GrhPort9
