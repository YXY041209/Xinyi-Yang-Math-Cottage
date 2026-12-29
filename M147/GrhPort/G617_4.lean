module

public import GrhPort.G598_10
public import GrhPort.G608_9
public import GrhPort.G404_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Unfolding.BesselFormula
section GrhPort0

/-!
# The Bessel function as an integral over `R(F_∞)`

The group `R(F_∞)` is the product of the groups `R` at the infinite places. So the tensor product of
the local Bessel functions, each an integral over `R`, is one integral over `R(F_∞)`.

Notions from other files:
* `GInf E ε` is `G(F_∞)`, one copy of `U(diag ε)` for each infinite place of `E`, and `New.G E ε` is
  the adelic group `G(F_∞) × G(𝔸_f)` of the hermitian space `V`. The group `𝔰.G₁` is the complex
  unitary group of `ϱ` hyperbolic planes, the positive form with basis `𝔰.κ` and a negative vector.
* `S.Fits V l kw Y η`: the grading `Y` of `V` is standardly indexed, the Bessel system of the
  filling data `S` at each infinite place `v` has type `(l v, kw v)`, the kernel `typeKernel l ε` is
  idempotent, and the finite part of `V.x` is described by `S` and the central element `η`.
* `Y.besselGroup` is `R = U ⋊ H`, with `U = Y.unipotent` and `H` the unitary group of `κ`, embedded
  by `Y.inclX`; `Y.leviPart (n * Y.inclX a) = a`, and `Y.besselReal` is the group `R(F_∞)` of the
  real points of `R`.
* `𝔰.besselGraph` is the local group `R`, as pairs `(g, a)` in `G₁ × U(κ)` with `g (embedH a)⁻¹` in
  the local unipotent group `besselU`.
* `S.adelicToInf` takes the components at the infinite places in rescaled bases, and
  `h.realHomeomorph` identifies `G(F_∞)` with the product of copies of `G₁`: at each place it
  changes the basis and multiplies on the left by a fixed element, made from the distinguished
  matrix `V.x` of `V`.
* `𝔰.besselGraphMeasure` is the Haar measure `du dh` on the local group `R`, and
  `(l v).dsCoeffInFrame` is the coefficient of the discrete series of parameter `l v` on `G₁`.
* `S.besselSystem v` is the Bessel system at `v`. Its functions take values in `ℂ^I`, with
  `I = (S.besselSystem v).Index` finite, and `U(κ)` acts on `ℂ^I` by the unitary matrices
  `(S.besselSystem v).rep`. An element of `S.BesselCoord` is a choice of one index in `I` at each
  `v`, so `S.BesselCoord → ℂ` is the tensor product of the spaces `ℂ^I`.
* `WeylIndex 𝔰.κ kw` indexes a basis of the Weyl module of weight `kw`, in which forms take values.
* `h.weylBesselEquiv` is a fixed linear identification of the values of forms with the dual of the
  values of the Bessel function, and `ψ_U` is the generic character of `Y.unipotent`.

## Relation to the literature

Related work on Bessel periods and on second moments is listed in `New.Spanning.Unfolding.Moments`.
-/

open MeasureTheory Measure Matrix ComplexConjugate NumberField

noncomputable section

namespace New

/-- The dot product of a vector `a` with the tensor product of finitely many vector-valued integrals
`∫ f v` is one integral over the product space, if each `f v` is integrable. -/
lemma dotProduct_prod_integral {T X : Type} [Fintype T] [DecidableEq T] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {I : T → Type} [∀ v : T, Fintype (I v)]
    {f : ∀ v : T, X → EuclideanSpace ℂ (I v)} (hf : ∀ v : T, Integrable (f v) μ)
    (a : (∀ v : T, I v) → ℂ) :
    a ⬝ᵥ (fun i : ∀ v : T, I v ↦ ∏ v : T, (∫ s : X, f v s ∂μ) (i v)) =
      ∫ q : T → X, a ⬝ᵥ (fun i : ∀ v : T, I v ↦ ∏ v : T, f v (q v) (i v))
        ∂Measure.pi fun _ : T ↦ μ := by
  have h_coord (v : T) (i : I v) : Integrable (fun s ↦ f v s i) μ := (hf v).eval_piLp i
  simp only [dotProduct, eval_integral_piLp (h_coord _), ← integral_fintype_prod_eq_prod,
    ← integral_const_mul]
  exact (integral_finsetSum _ fun i _ ↦
    (Integrable.fintype_prod_dep fun v ↦ h_coord v (i v)).const_mul (a i)).symm

/-- The unitary group of the standard form, written with signs all equal to one, is isomorphic to
the one written with the unit matrix, by the identity on matrices. -/
def unitSignEquiv (n : Type) [Fintype n] [DecidableEq n] :
    USign (1 : n → ℤˣ) ≃ₜ* U (1 : Matrix n n ℂ) where
  __ := MulEquiv.subgroupCongr (congrArg U signMatrix_one)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The isomorphism `unitSignEquiv` does not change the matrix. -/
lemma coe_unitSignEquiv {n : Type} [Fintype n] [DecidableEq n] (u : USign (1 : n → ℤˣ)) :
    (unitSignEquiv n u : GL n ℂ) = u := rfl

namespace Filling.Fits

open RealPlace DiscreteSeries

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : InfinitePlace E → HCParam ε}
  {kw : InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [UnitarySignFrame 𝔰 ε]

/-! ### The group `R(F_∞)` place by place -/

/-- The homomorphism that takes a real point of the group of `V` to the components at the infinite
places (`S.adelicToInf`) of its image in the adelic group of `S` (`h.adelicEquiv`). At each place it
is a conjugation that carries `U(diag ε)` onto `G₁`. -/
def realCoords (h : S.Fits V l kw Y η) : GInf E ε →* InfinitePlace E → 𝔰.G₁ :=
  S.adelicToInf.comp (h.adelicEquiv.toMonoidHom.comp (MonoidHom.inl _ _))

/-- The homeomorphism `realHomeomorph` turns left translation by `s` into left translation by
`realCoords s`. -/
lemma realCoords_mul_realHomeomorph (h : S.Fits V l kw Y η) (s y : GInf E ε) :
    h.realCoords s * h.realHomeomorph y = h.realHomeomorph (s * y) :=
  (h.realHomeomorph_mul (s, 1) (y, 1)).symm

/-- The map `realCoords` as a homeomorphism: it is `realHomeomorph` followed by right multiplication
by the inverse of its value at one. -/
def realCoordsHomeomorph (h : S.Fits V l kw Y η) : GInf E ε ≃ₜ (InfinitePlace E → 𝔰.G₁) :=
  h.realHomeomorph.trans (Homeomorph.mulRight (h.realHomeomorph 1)⁻¹)

lemma coe_realCoordsHomeomorph (h : S.Fits V l kw Y η) :
    ⇑h.realCoordsHomeomorph = h.realCoords := by
  simp [funext_iff, realCoordsHomeomorph, mul_inv_eq_iff_eq_mul, realCoords_mul_realHomeomorph]

lemma isEmbedding_realCoords (h : S.Fits V l kw Y η) : Topology.IsEmbedding h.realCoords := by
  simpa only [coe_realCoordsHomeomorph] using h.realCoordsHomeomorph.isEmbedding

/-- Let `g` lie in `Y.unipotent`, the adelic unipotent group of the grading `Y` of `V`. Carry `g` to
the adelic unitary group of `S` by `h.adelicEquiv`. Then its component in `G₁` at each infinite
place `v` lies in `besselU`, the block upper unitriangular subgroup of `G₁`. -/
lemma adelicToInf_mem_besselU (h : S.Fits V l kw Y η) {g : New.G E ε} (hg : g ∈ Y.unipotent)
    (v : InfinitePlace E) :
    S.adelicToInf (h.adelicEquiv g) v ∈ besselU :=
  -- The diagonal change of basis at `v` keeps a matrix unitriangular.
  conj_mem_unitriangular (blockTriangular_diagonal _)
    ((h.mem_unipotent_iff_mem_besselU.mp hg).map_mem_agreeWithOneOn _)

/-- Suppose the hermitian space `V` of signs `ε` with grading `Y` fits the filling data `S` (the
hypothesis `h`), so that `h.adelicEquiv` identifies the adelic unitary group `New.G E ε` of `V` with
that of `S`. A point `g` with trivial finite part lies in the unipotent group `Y.unipotent` if, at
each infinite place, the component in `G₁` (`adelicToInf`) of its image under `h.adelicEquiv` lies
in `besselU`, the block upper unitriangular subgroup of `G₁`. -/
lemma mem_unipotent_of_snd_eq_one (h : S.Fits V l kw Y η) {g : New.G E ε} (h_fin : g.2 = 1)
    (h_inf : ∀ v : InfinitePlace E, S.adelicToInf (h.adelicEquiv g) v ∈ besselU) :
    g ∈ Y.unipotent := by
  refine h.mem_unipotent_iff_mem_besselU.mpr (mem_besselU.2 fun a b hab ↦ Prod.ext ?_ ?_)
  · -- The entries at the infinite places.
    ext v
    have h_entry : ((h.adelicEquiv g).val a b).1 v * (S.basisScale v b / S.basisScale v a) =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) a b := by
      simpa only [S.adelicToInf_apply] using mem_besselU.1 (h_inf v) a b hab
    rcases eq_or_ne a b with rfl | h_ne
    · simpa using h_entry
    · simpa [Matrix.one_apply, h_ne] using h_entry
  · -- The entries at the finite places.
    have h_matrix : ((h.adelicEquiv g).val a b).2 = V.ratCoordMatrixFin g.2 a b :=
      (congrFun₂ (V.ratCoordMatrixFin_snd g) a b).symm
    simp [h_matrix, h_fin, Space.ratCoordMatrixFin, Matrix.one_apply, apply_ite]

/-- Let `s` be a real point of the group of `V`, and `a` an adelic point of the unitary group `H` of
the definite form on `𝔰.κ`, embedded by `Y.inclX`. The component in `G₁` at `v` of the adelic point
`(s, 1) * (Y.inclX a)⁻¹` is `realCoords s v`, the component of `(s, 1)`, times the inverse of the
component `a.1 v` of `a`, embedded in `G₁` by `embedH`. -/
lemma adelicToInf_mul_inv_inclX (h : S.Fits V l kw Y η) (s : GInf E ε)
    (a : New.G E (1 : 𝔰.κ → ℤˣ)) (v : InfinitePlace E) :
    S.adelicToInf (h.adelicEquiv ((s, 1) * (Y.inclX a)⁻¹)) v =
      h.realCoords s v * (embedH (unitSignEquiv 𝔰.κ (a.1 v)))⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_inv, h.adelicToInf_inclX]
  -- Both sides put the same matrix into the middle block.
  rfl

/-- The components at the infinite places of an element `s` of `R(F_∞)`: the pair of the component
of `s` in `G₁` and of its Levi part in `U(κ)`. -/
def besselRealToPi (h : S.Fits V l kw Y η) :
    Y.besselReal →* InfinitePlace E → 𝔰.besselGraph :=
  .mk' (fun s v ↦ ⟨(h.realCoords s v, unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v)), by
      rw [Shape.mem_besselGraph_iff_mul_inv_mem, ← h.adelicToInf_mul_inv_inclX]
      exact h.adelicToInf_mem_besselU (Y.mul_inv_inclX_leviPart_mem ⟨(s.1, 1), s.2⟩) v⟩)
    fun s t ↦ by
      have h_levi : Y.leviPart ⟨((s * t).1, 1), (s * t).2⟩ =
          Y.leviPart ⟨(s.1, 1), s.2⟩ * Y.leviPart ⟨(t.1, 1), t.2⟩ := by
        rw [← map_mul]
        exact congrArg _ (Subtype.ext (by simp))
      ext v : 3
      · simp
      · simp only [h_levi]
        exact map_mul _ _ _

/-- The component in `G₁` at `v` of `besselRealToPi s` is that of `s`. -/
lemma besselRealToPi_apply_fst (h : S.Fits V l kw Y η) (s : Y.besselReal) (v : InfinitePlace E) :
    (h.besselRealToPi s v).val.fst = h.realCoords s v := rfl

/-- The component in `U(κ)` at `v` of `besselRealToPi s` is that of the Levi part of `s`. -/
lemma besselRealToPi_apply_snd (h : S.Fits V l kw Y η) (s : Y.besselReal) (v : InfinitePlace E) :
    (h.besselRealToPi s v).val.snd =
      unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.val, 1), s.property⟩).fst v) := rfl

/-- The map `besselRealToPi` is continuous, as both components at each place are. -/
lemma continuous_besselRealToPi (h : S.Fits V l kw Y η) : Continuous h.besselRealToPi := by
  have h_coords : Continuous h.realCoords := h.isEmbedding_realCoords.continuous
  have h_levi : Continuous fun s : Y.besselReal ↦ Y.leviPart ⟨(s.1, 1), s.2⟩ :=
    Y.continuous_leviPart.comp (by fun_prop)
  refine continuous_pi fun v ↦ continuous_induced_rng.2 ?_
  change Continuous fun s : Y.besselReal ↦
    (h.realCoords s v, unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v))
  fun_prop

/-- Suppose the hermitian space `V` with grading `Y` fits the filling data `S`. Then
`besselRealToPi` is surjective: it maps `Y.besselReal`, the real points of the Bessel group
`R = U ⋊ H` of `Y`, onto the product over the infinite places of the local Bessel group
`𝔰.besselGraph`. -/
lemma besselRealToPi_surjective (h : S.Fits V l kw Y η) :
    Function.Surjective h.besselRealToPi := by
  -- Take the real point `s` of `G` and the real point `a` of `H` with the given components. Then
  -- `s a⁻¹` lies in `U` at each place, so `s` lies in `R` and has the Levi part `a`.
  intro q
  obtain ⟨s, hs⟩ : ∃ s : GInf E ε, h.realCoords s = fun v : InfinitePlace E ↦ (q v).val.1 := by
    simpa only [coe_realCoordsHomeomorph] using h.realCoordsHomeomorph.surjective fun v ↦
      (q v).val.1
  let a : GInf E (1 : 𝔰.κ → ℤˣ) := fun v ↦ (unitSignEquiv 𝔰.κ).symm (q v).val.2
  have ha_fin : (Y.inclX (a, 1)).2 = 1 := h.finiteEquiv.injective (by simp [h.finiteEquiv_inclX])
  have h_unip : (s, 1) * (Y.inclX (a, 1))⁻¹ ∈ Y.unipotent := by
    refine h.mem_unipotent_of_snd_eq_one (by simp [ha_fin]) fun v ↦ ?_
    rw [h.adelicToInf_mul_inv_inclX, hs, ContinuousMulEquiv.apply_symm_apply]
    exact Shape.mem_besselGraph_iff_mul_inv_mem.1 (q v).2
  have h_mem : (s, 1) ∈ Y.besselGroup := by
    simpa using mul_mem (Y.unipotent_le_besselGroup h_unip) (Y.inclX_mem_besselGroup (a, 1))
  have h_levi : Y.leviPart ⟨(s, 1), h_mem⟩ = (a, 1) := by
    simpa using Y.leviPart_mul_inclX h_unip (a, 1)
  refine ⟨⟨s, h_mem⟩, ?_⟩
  ext v : 3
  · rw [besselRealToPi_apply_fst, hs]
  · simp [besselRealToPi_apply_snd, h_levi, a]

/-- The group `R(F_∞)` is the product of the groups `R` at the infinite places: `besselRealToPi` as
an isomorphism of topological groups. -/
def besselRealEquiv (h : S.Fits V l kw Y η) :
    Y.besselReal ≃ₜ* (InfinitePlace E → 𝔰.besselGraph) :=
  -- The first components of the image are given by `realCoords`, an embedding of `G(F_∞)`.
  have h_emb : Topology.IsEmbedding h.besselRealToPi :=
    .of_comp h.continuous_besselRealToPi (g := fun q (v : InfinitePlace E) ↦ (q v).val.1)
      (by fun_prop) (h.isEmbedding_realCoords.comp .subtypeVal)
  { h_emb.toHomeomorphOfSurjective h.besselRealToPi_surjective with
    map_mul' := h.besselRealToPi.map_mul }

/-- Suppose the hermitian space `V` with grading `Y` fits the filling data `S` (the hypothesis `h`),
so that `besselRealToPi` identifies `Y.besselReal`, the real points of the Bessel group `R = U ⋊ H`,
with a product of copies of the local Bessel group `𝔰.besselGraph`. The latter has the Haar measure
`𝔰.besselGraphMeasure`, a product of Haar measures on its unipotent and Levi factors. For a real
constant `c`, the integral of any `F` against the product of these measures is `c` times the
integral of `F ∘ besselRealToPi` against the Haar measure `haar` of `Y.besselReal`. -/
lemma exists_integral_pi_eq (h : S.Fits V l kw Y η) :
    ∃ c : ℝ, ∀ F : (InfinitePlace E → 𝔰.besselGraph) → ℂ,
      ∫ q : InfinitePlace E → 𝔰.besselGraph, F q
          ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselGraphMeasure) =
        c * ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar := by
  -- Both sides come from Haar measures on the product of the local groups, so they are
  -- proportional.
  let μ : Measure (InfinitePlace E → 𝔰.besselGraph) := Measure.pi fun _ ↦ 𝔰.besselGraphMeasure
  let ν : Measure (InfinitePlace E → 𝔰.besselGraph) := haar.map h.besselRealEquiv
  have : MeasurableMul 𝔰.besselGraph := ContinuousMul.measurableMul
  have : μ.IsHaarMeasure := Measure.pi.isHaarMeasure _
  have : ν.IsHaarMeasure := h.besselRealEquiv.isHaarMeasure_map haar
  refine ⟨haarScalarFactor μ ν, fun F ↦ ?_⟩
  have h_map : ∫ q, F q ∂ν = ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar :=
    h.besselRealEquiv.toHomeomorph.measurableEmbedding.integral_map F
  calc _ = ∫ q, F q ∂(haarScalarFactor μ ν • ν) := by rw [← isMulLeftInvariant_eq_smul μ ν]
    _ = _ := by rw [integral_smul_nnreal_measure, h_map, NNReal.smul_def, Complex.real_smul]

/-! ### The three factors of the integrand -/

/-- The standard additive character of `E` at `-(M ϖ)⁻¹` times the sum `simpleRootSum` of the
entries at the simple roots of the image of `r` in the adelic group of `S`. Here `M = S.M` is the
product of the two level primes and `ϖ = S.deltaE` is the chosen generator of the different of `E`.
On `R(𝔸)` this is a character that is trivial on `H(𝔸)`; it extends `ψ_U` when the constant
`c = Y.genericConst` of `ψ_U` satisfies `ȷ * c = -(M ϖ)⁻¹`, where `ȷ = WeilData.j` is the purely
imaginary element of `E` fixed by the Weil data. -/
def besselChar (h : S.Fits V l kw Y η) (r : New.G E ε) : ℂ :=
  stdAddChar E (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum (h.adelicEquiv r))

/-- Suppose `V` fits `S`. Let `s` be a point of `GInf E ε = ∏_v U(diag ε)`, so that `(s, 1)` is the
adelic point with infinite part `s` and trivial finite part, and let `g_v = realCoords s v` be its
conjugate in the complex unitary group `G₁` at `v`. The inverse of `besselChar (s, 1)` is the
product over `v` of `wave (-simpleRootSum g_v)`. -/
lemma besselChar_inl_inv (h : S.Fits V l kw Y η) (s : GInf E ε) :
    (h.besselChar (s, 1))⁻¹ = ∏ v : InfinitePlace E, wave (-simpleRootSum (h.realCoords s v)) := by
  set x : S.G (𝔸 E) := h.adelicEquiv (s, 1) with hx
  set z : 𝔸 E := toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x with hz
  have hx_fin : S.adelicToFin x = 1 := by
    simpa [← hx, mul_assoc, eq_inv_mul_iff_mul_eq] using h.finiteEquiv_eq_conj_adelicToFin (s, 1)
  have hz_fin : z.2 = 0 := by
    simp [hz, ← S.simpleRootSum_adelicToFin, hx_fin, simpleRootSum_eq_zero_of_mem_besselH]
  have hz_inf (v : InfinitePlace E) :
      simpleRootSum (h.realCoords s v) = -Real.pi * 2 * Complex.I * z.1 v :=
    S.simpleRootSum_adelicToInf x v
  -- With `c = 2πi z_v` one has `c - c̄ = 2πi · 2 Re z_v`; multiply over the infinite places.
  have h_wave (v : InfinitePlace E) : wave (-simpleRootSum (h.realCoords s v)) =
      Complex.exp (2 * Real.pi * Complex.I * (2 * (z.1 v).re : ℝ)) := by
    rw [wave, hz_inf, Complex.sub_conj]
    exact congrArg Complex.exp (by simp [Complex.ext_iff, mul_assoc, mul_left_comm])
  calc (h.besselChar (s, 1))⁻¹ = (stdAddChar E z : ℂ)⁻¹ := rfl
    _ = Complex.exp (∑ v, 2 * Real.pi * Complex.I * (2 * (z.1 v).re : ℝ)) := by
        simp [stdAddChar, hz_fin, ← Complex.exp_neg, Finset.mul_sum, mul_assoc, mul_comm Complex.I]
    _ = ∏ v, wave (-simpleRootSum (h.realCoords s v)) := by simp only [Complex.exp_sum, h_wave]

/-- Suppose `V` fits `S` (the hypothesis `h`), so that `h.realHomeomorph` gives each point of
`GInf E ε = ∏_v U(diag ε)` a component in the complex unitary group `G₁` at each infinite place `v`.
The kernel `typeKernel l ε` is the product over `v` of the formal degree times the conjugate
coefficient of the discrete series of doubled Harish-Chandra parameter `l v`. Its conjugate at
`g⁻¹ y` is the product of the formal degrees times the product of `(l v).dsCoeffInFrame` at
`g_v⁻¹ y_v`, where `g_v` and `y_v` are the components of `g` and `y`, and `dsCoeffInFrame` is the
coefficient carried from `U(diag ε)` to `G₁` by the fixed unitary matrix `UnitarySignFrame 𝔰 ε`. -/
lemma conj_typeKernel (h : S.Fits V l kw Y η) (g y : GInf E ε) :
    conj (typeKernel l ε (g⁻¹ * y)) = (∏ v : InfinitePlace E, ((l v).formalDegree : ℂ)) *
      ∏ v : InfinitePlace E, (l v).dsCoeffInFrame
        ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph y v) := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have h_frame : frameEquiv ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph y v) = (g⁻¹ * y) v := by
    -- `realHomeomorph` is the inverse frame followed by left multiplication by some `k` at each
    -- place.
    obtain ⟨k, hk⟩ : ∃ k : 𝔰.G₁, ∀ z : GInf E ε, h.realHomeomorph z v = k * frameEquiv.symm (z v) :=
      ⟨_, fun _ ↦ rfl⟩
    simp [hk, mul_assoc]
  simp [HCParam.dsCoeffInFrame, h_frame, HCParam.dsKernel]

/-- Suppose `V` fits `S` (the hypothesis `h`); in particular the Bessel system `S.besselSystem v` at
`v` has weight `kw v`. Let `ζ` be a vector of the Weyl module of weight `kw`, in the basis indexed
by `WeylIndex 𝔰.κ kw`. A point `a` of `GInf E 1`, the product over `v` of the compact unitary group
`U(κ)` on the index set `𝔰.κ`, acts on `ζ` by `conjWeylRep kw 0 a`, the Schur matrix of the complex
conjugate of `a`; the argument `0` is the exponent of the determinant twist. In the coordinates
`weylBesselEquiv` this action is the transpose of the Kronecker product `kroneckerPi` of the unitary
matrices `(S.besselSystem v).rep` by which `a⁻¹` acts on the values of the local Bessel
functions. -/
lemma weylBesselEquiv_conjWeylRep (h : S.Fits V l kw Y η) (a : GInf E (1 : 𝔰.κ → ℤˣ))
    (ζ : WeylIndex 𝔰.κ kw → ℂ) :
    h.weylBesselEquiv (conjWeylRep kw 0 a ζ) = h.weylBesselEquiv ζ ᵥ*
      kroneckerPi fun v : InfinitePlace E ↦
        ((S.besselSystem v).rep (unitSignEquiv 𝔰.κ (a v))⁻¹).val := by
  have h_transpose (v : InfinitePlace E) :
      (unitSignEquiv 𝔰.κ (a v))⁻¹.val.valᵀ = (a v).val.val.map (starRingEnd ℂ) := by
    rw [← map_inv, coe_unitSignEquiv, ← coe_map_conj_inv_eq_transpose, Subgroup.coe_inv, inv_inv,
      GeneralLinearGroup.val_map_apply]
  simp only [weylBesselEquiv_vecMul, h_transpose]
  simp [conjWeylRep, weylRep]

/-- If `V` fits `S`, the product over the infinite places `v` of the formal degrees of the discrete
series of parameters `l v` is not zero. -/
lemma prod_formalDegree_ne_zero (h : S.Fits V l kw Y η) :
    ∏ v : InfinitePlace E, ((l v).formalDegree : ℂ) ≠ 0 := by
  -- It is a factor of the conjugate of the value at one of the idempotent kernel.
  intro h_zero
  apply h.isIdempotentKernel.apply_one_ne_zero
  simpa only [h_zero, zero_mul, inv_mul_cancel, map_eq_zero] using h.conj_typeKernel 1 1

/-- Suppose `V` with grading `Y` fits `S` (the hypothesis `h`). Let `g`, `y` be points of
`GInf E ε = ∏_v U(diag ε)`, carried to `∏_v G₁` by `realHomeomorph`, and let `u v` be a vector of
the value space `ℂ^I` of the Bessel system at `v`, on which `U(κ)` acts by `rep`. The local
integrand `besselIntegrand l rep x u y` at `(r, a)` in the local Bessel group is
`l.dsCoeffInFrame (x⁻¹ r y) • wave (-simpleRootSum r) • rep a⁻¹ u`. Let `s` be a real point of the
Bessel group of `Y`; its components `besselRealToPi s v` are made with `realCoords`, and
`realCoords s * realHomeomorph y = realHomeomorph (s * y)`. At these components the tensor product
of the integrands, in coordinates `S.BesselCoord`, is the product of the coefficients at
`(realHomeomorph g)⁻¹ * realHomeomorph (s * y)`, times the inverse of `besselChar` at `s`, times the
tensor product of the `u v` moved by the Kronecker product `kroneckerPi` of the matrices `rep` of
the inverse of the Levi part of `s`. -/
lemma prod_besselIntegrand (h : S.Fits V l kw Y η) (g y : GInf E ε)
    (u : ∀ v : InfinitePlace E, EuclideanSpace ℂ (S.besselSystem v).Index) (s : Y.besselReal) :
    (fun i : S.BesselCoord ↦ ∏ v : InfinitePlace E,
      besselIntegrand (l v) (S.besselSystem v).rep (h.realHomeomorph g v) (u v)
        (h.realHomeomorph y v) (h.besselRealToPi s v) (i v)) =
      (∏ v : InfinitePlace E,
          (l v).dsCoeffInFrame ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph (s * y) v)) •
        (h.besselChar (s.val, 1))⁻¹ • (kroneckerPi fun v : InfinitePlace E ↦ ((S.besselSystem v).rep
          (unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.val, 1), s.property⟩).fst v))⁻¹).val) *ᵥ
          fun i : S.BesselCoord ↦ ∏ v : InfinitePlace E, u v (i v) := by
  ext i
  simp only [Pi.smul_apply, besselChar_inl_inv, ← realCoords_mul_realHomeomorph,
    kroneckerPi_mulVec_prod _ fun v ↦ (u v).ofLp, smul_eq_mul, ← Finset.prod_mul_distrib]
  -- Factor by factor this is the definition of `besselIntegrand`.
  rfl

/-- **The Bessel function as one integral.** Let `E` be a CM field, fix a unitary matrix that
carries the form of `G₁` to the diagonal form of signs `ε`, and suppose the hermitian space `V` with
grading `Y` and central element `η` fits the filling data `S`; in particular the Bessel system of
`S` at `v` has type `(l v, kw v)`. There are a point `g` of `GInf E ε = ∏_v U(diag ε)` and a linear
form `t` on the Weyl module of weight `kw`, whose basis is indexed by `WeylIndex 𝔰.κ kw`, with the
following property. Evaluate the tensor product `S.besselFn .full` of the local Bessel functions
(not their cuts) at a point `y`, carried to `∏_v G₁` by `realHomeomorph`, and pair it with a vector
`ζ` of the Weyl module, carried to the dual of the values of the Bessel function by
`weylBesselEquiv`. The result is the integral of `conj (typeKernel l ε (g⁻¹ s y)) (besselChar s)⁻¹
t(a ζ)` over `s = n a` in `Y.besselReal`, the real points of the Bessel group `R = U ⋊ H` of `Y`,
against the Haar measure `haar`, whose normalisation is absorbed in `t`. -/
theorem exists_besselFn_eq_integral (h : S.Fits V l kw Y η) :
    ∃ (g : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (y : GInf E ε) (ζ : WeylIndex 𝔰.κ kw → ℂ),
        h.weylBesselEquiv ζ ⬝ᵥ S.besselFn .full (h.realHomeomorph y) =
          ∫ s : Y.besselReal, conj (typeKernel l ε (g⁻¹ * s.val * y)) *
            ((h.besselChar (s.val, 1))⁻¹ *
              t (conjWeylRep kw 0 (Y.leviPart ⟨(s.val, 1), s.property⟩).fst ζ)) ∂haar := by
  -- Take the point with components `x v` and pair with the tensor product of the vectors `u v`;
  -- the constants `a v`, the formal degrees and the ratio `c` of the Haar measures go into `t`.
  have h_avg (v : InfinitePlace E) :
      ∃ (a : ℝ) (x : 𝔰.G₁) (u : EuclideanSpace ℂ (S.besselSystem v).Index), ∀ y : 𝔰.G₁,
        Integrable (besselIntegrand (l v) (S.besselSystem v).rep x u y) 𝔰.besselGraphMeasure ∧
          (S.besselSystem v).besselFn .full y =
            a • besselAverage (l v) (S.besselSystem v).rep x u y :=
    (h.isDiscreteSeriesBessel v).exists_eq_besselAverage
  choose a x u h_int h_eq using h_avg
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ F : (InfinitePlace E → 𝔰.besselGraph) → ℂ,
      ∫ q, F q ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselGraphMeasure) =
        c * ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar :=
    h.exists_integral_pi_eq
  obtain ⟨g, rfl⟩ : ∃ g : GInf E ε, h.realHomeomorph g = x := h.realHomeomorph.surjective x
  let w : S.BesselCoord → ℂ := fun i ↦ ∏ v, u v (i v)
  let C : ℂ := (∏ v, (a v : ℂ)) * c / ∏ v, ((l v).formalDegree : ℂ)
  let t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ :=
    C • (dotProductBilin ℂ ℂ).flip w ∘ₗ h.weylBesselEquiv.toLinearMap
  refine ⟨g, t, fun y ζ ↦ ?_⟩
  let f (v : InfinitePlace E) : 𝔰.besselGraph → EuclideanSpace ℂ (S.besselSystem v).Index :=
    besselIntegrand (l v) (S.besselSystem v).rep (h.realHomeomorph g v) (u v) (h.realHomeomorph y v)
  have h_prod (s : Y.besselReal) :
      (fun i : S.BesselCoord ↦ ∏ v, f v (h.besselRealToPi s v) (i v)) =
        (∏ v, (l v).dsCoeffInFrame ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph (s * y) v)) •
          (h.besselChar (s.1, 1))⁻¹ • (kroneckerPi fun v ↦ ((S.besselSystem v).rep
            (unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v))⁻¹).1) *ᵥ w :=
    h.prod_besselIntegrand g y u s
  have h_besselFn : S.besselFn .full (h.realHomeomorph y) = (∏ v, (a v : ℂ)) •
      fun i ↦ ∏ v, (∫ s, f v s ∂𝔰.besselGraphMeasure) (i v) := by
    simp [funext_iff, Filling.besselFn, f, h_eq, besselAverage, Finset.prod_mul_distrib]
  have ht (ξ : WeylIndex 𝔰.κ kw → ℂ) : t ξ = C * h.weylBesselEquiv ξ ⬝ᵥ w := rfl
  calc _ = (∏ v, (a v : ℂ)) * c * ∫ s : Y.besselReal,
          h.weylBesselEquiv ζ ⬝ᵥ fun i ↦ ∏ v, f v (h.besselRealToPi s v) (i v) ∂haar := by
        rw [h_besselFn, dotProduct_smul, dotProduct_prod_integral _ fun v ↦ h_int v _, hc,
          smul_eq_mul, mul_assoc]
    _ = _ := by
        -- Compare the integrands at `s` by the factorization `h_prod`.
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp only [h_prod, mul_assoc g⁻¹, h.conj_typeKernel, ht, C, weylBesselEquiv_conjWeylRep,
          dotProduct_smul, dotProduct_mulVec, smul_eq_mul]
        field_simp [h.prod_formalDegree_ne_zero]

end Filling.Fits

end New

end

end GrhPort0

-- New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
section GrhPort1

/-!
# Steep parameters of Y₀ and Ỹ^0_0; periods of Poincaré series of deep level

At every infinite place, the parameter of `Y₀` and minus the parameter of `Ỹ^0_0 = Y₀ ⊕ E ẽ` are
steep in the sense of `New.DiscreteSeries.IsSteep`. Separately, at deep level the period over `V`
of a Poincaré series on `V ⊕ ⟨1⟩` is approximated by the term of the identity coset.

## Main definitions and results

* `New.Data.exists_isSteep`: for one numbering of the indices, the parameter of `Y₀` (`z = false`)
  and minus that of `Ỹ^0_0` (`z = true`) satisfy `New.DiscreteSeries.IsSteep` at every infinite
  place `τ`. That is, the highest weight `New.HCParam.lowestKType` of the lowest `K`-type vanishes
  on a block of indices of sign `+`. On the other indices the signs alternate and it decreases
  strictly within `[-3B, -B]`, `B = D.liftWeight 0 τ`. `New.Data.gridSigns` gives the signs and
  `New.Data.gridParam` twice these parameters.
* `New.Exchange.poincareKernel`: the function whose translates a Poincaré series sums. Its real
  factor here is `New.Exchange.translatedCoeff`, a translated product of matrix coefficients.
* `New.Space.IsLastColumn`: a rational vector of `V ⊕ ⟨1⟩` is the last column of a group element
  `γ`, that is, the vector `γ ẽ` for the last basis vector `ẽ`. Last columns index the cosets, and
  `New.Space.IsLastColumn.le_norm_archCoords_sub` separates them.
* `New.Exchange.norm_poincare_period_sub_le`: at deep level the period equals the term of the
  identity coset up to a small error.

Notions from other files:
* `New.Data.Φ`: the set of infinite places of the field `E` of the data `D`. Also, `D.ϱ` is the
  number of hyperbolic planes of `Y₀`, `D.InitIndex 0` the set of basis indices of `X₀` other than
  the last and `D.GridIndex z 0 0` the index set of `Y₀` or `Ỹ^0_0`.
* `Φ w` in the bounds `R ≤ ‖Φ w a‖`: the complex embedding of `E` at the infinite place `w`.
* `V.move x`, `vecAtPoint`, `archCoords`: the space `V` at the point `x` of the adelic group, the
  adelic coordinates of a rational vector there, and their infinite part as a Euclidean vector.
* `New.Data.liftWeight`: the number `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at the infinite place `σ`, where
  `κ` is `D.weight`, `Δ = D.gap` the gap and `D.halfGap` half the gap.
* `New.GInf E s`: the product of one copy `New.USign s` of the complex unitary group `U(diag s)`
  for each infinite place of `E`. For an integer vector `l : New.HCParam s`, read as twice a
  Harish-Chandra parameter, `l.dsCoeff` is the Flensted-Jensen matrix coefficient on `U(diag s)`,
  and `l.HasLargeGap A` says that `l` has gap at least `500 n ^ 3 + A`, for `n` the rank.
* `New.signedSpace E s`: the standard space with matrix `diag(s)`; it needs a primitive root of
  unity of order `5040` in `E` (`New.HasPrimitiveRoot5040`).
* `New.Space.Γ`, `New.Space.quotMeasure`: the rational points of a hermitian space `V` inside the
  adelic unitary group `G E s`, and the measure on a fundamental domain for them.
* `New.principalLevel`: the finite adelic integral points congruent to `1` modulo an element `a`
  of the ring of integers of `E`.
-/

/-! ## Steepness of the discrete series parameters at infinite places -/

section SteepParameters

local grind_pattern New.Data.liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- At an infinite place `τ`, let `ν` number the indices `D.GridIndex z 0 0` of the node `(0, 0)` of
the grid `Y` (`z = false`) or `Ỹ`, sending an index `y` to `i = ν y`. Assume its doubled parameter
`D.gridParam z 0 0 0 τ y` is `2 (D.targetParameter τ i) + z.toNat`. Assume its sign
`D.gridSigns z 0 0 0 y` is `entrySign 0 0 (i + 1 - k)`: `+` on the first `k - 1` entries (the near
entries, `i + 1 < k`; `k = D.k` is the rank of the source) and alternating on the others. Let `L` be
`2 (D.targetParameter τ i) + z.toNat` minus twice the weight of the lowest `K`-type at `y`, and let
`N = D.r + z.toNat` be the number of indices. Then `|L| ≤ N`. At a near entry,
`L + N = N + min N k - 1 - 2 i - (N - k) % 2`. -/
lemma New.Data.abs_targetParameter_sub_lowestKType_le_and_eq {P : Parameters} (D : Data P)
    {z : Bool} {τ : D.Φ} {ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat)}
    (h_entry : ∀ x : D.GridIndex z 0 0,
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat)
    (y : D.GridIndex z 0 0) :
    let L : ℤ := 2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N : ℕ := D.r + z.toNat
    |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
  -- `L` counts the entries below entry `ν y` minus those above, with the opposite count for the
  -- entries of the opposite sign. Induction on `N` computes it: a far entry lies below every near
  -- one, as `D.liftWeight 0 τ` is large against the gap, and far signs alternate.
  intro L N
  let count (a i : ℕ) : ℤ :=
    (if D.targetParameter τ i < D.targetParameter τ a then 1
      else if D.targetParameter τ a < D.targetParameter τ i then -1 else 0) *
    (if (i + 1 - D.k) % 2 = (a + 1 - D.k) % 2 then 1 else -1)
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_count (M a : ℕ) : |∑ i ∈ Finset.range M, count a i| ≤ M ∧ (a + 1 < D.k →
      ∑ i ∈ Finset.range M, count a i + M = ↑(M + M ⊓ D.k - 1 - 2 * a - (M - D.k) % 2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      grind (splits := 20) [targetParameter_eq]
  -- `entrySign 0 0 i` depends only on the parity of `i`
  have h_sign (i i' : ℕ) : entrySign 0 0 i = entrySign 0 0 i' ↔ i % 2 = i' % 2 := by
    have h_ne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [entrySign_eq_ite, entrySign_eq_ite]
    grind
  have h_L : L = ∑ i ∈ Finset.range N, count (ν y) i := by
    simp only [L, two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, h_entry, ν.apply_symm_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [ne_eq, h_sign]
    rw [← Fin.sum_univ_eq_sum_range, sub_sub_eq_add_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by grind
  rw [h_L]
  exact h_count N (ν y)

/-- Let `D` be admissible data for the fixed parameters `P`. The parameter of the object `Y₀`
(`z = false`), of rank `D.r`, and minus that of `Ỹ^0_0 = Y₀ ⊕ E ẽ` (`z = true`, one more index),
whose doubles are `D.gridParam z 0 0 0 τ` (offset `0` at the node `(0, 0)`, lift number `0`), are
steep: for one numbering `e` of their indices, at every infinite place `τ`, the sign is `+` and the
weight of the lowest `K`-type is `0` on the block `D.InitIndex 0` of the basis indices of `X₀`
other than the last. On the other `2 ϱ + 2` (and for `Ỹ^0_0` one more) indices, `ϱ = D.ϱ` being the
number of hyperbolic planes of `Y₀`, the signs alternate and the weight decreases strictly within
`[-3 B, -B]`, where `B = D.liftWeight 0 τ` is the weight `κ + Δ / 2` for the weight `κ` and gap
`Δ` of the data. -/
lemma New.Data.exists_isSteep {P : Parameters} (D : Data P) (z : Bool) :
    ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0,
      ∀ τ : D.Φ, DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) e := by
  -- Number the indices by `ν`. By `two_mul_lowestKType`, `2 * lowestKType` is the doubled parameter
  -- minus a signed count `L` of the entries below and above. The size of `L` is at most the number
  -- `N` of indices, small against the gaps of the far entries, and `L` cancels the doubled
  -- parameter on the first `k - 1` (near) entries.
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  let e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
    finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm)
  have he_inl (x : D.InitIndex 0) : (ν (e (.inl x)) : ℕ) = x := by simp [e]
  have he_inr (i : Fin (2 * D.ϱ + 2 + z.toNat)) : (ν (e (.inr i)) : ℕ) = D.n 0 - 1 + i := by
    simp [e]
  refine ⟨e, fun τ ↦ ?_⟩
  have h_entry (x : D.GridIndex z 0 0) :
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat := by
    cases z <;> aesop (add simp [gridSigns, gridParam, gridNumber])
  -- The far entries of `D.targetParameter τ` are `Δ / 2 - κ_j` with `j ≤ Δ`, and `κ_j` lies between
  -- `B = D.liftWeight 0 τ` and `D.liftWeight D.gap τ ≤ 2 * B`.
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_far : D.liftWeight D.gap τ ≤ 2 * D.liftWeight 0 τ := by grind
  have h_count (y : D.GridIndex z 0 0) :
      let L : ℤ :=
        2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
      let N : ℕ := D.r + z.toNat
      |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) :=
    D.abs_targetParameter_sub_lowestKType_le_and_eq h_entry y
  -- The signs come from `h_entry`. Then `h_count` gives `lowestKType = 0` on the near entries, and
  -- on the far entries `lowestKType` strictly decreasing and within `[-3 * B, -B]`.
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_, fun i i' h_lt ↦ ?_, fun i ↦ ?_⟩
  · grind [entrySign_eq_ite]
  · rw [neg_one_pow_eq_ite]
    grind [entrySign_eq_ite]
  · grind [targetParameter_eq, Bool]
  · grind [targetParameter_eq, Bool]
  · have h_mem : -(3 * D.liftWeight 0 τ : ℤ) ≤ (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ∧
        (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ≤ -(D.liftWeight 0 τ : ℤ) := by
      grind [targetParameter_eq, Bool]
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast h_mem

end SteepParameters

/-!
## Periods of Poincaré series of deep level

The cosets are indexed by their last columns. The last columns of those that meet the level
condition are well separated, so a packing bound controls the sum of the terms other than that of
the identity.
-/

section DeepLevelPeriod

open New MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

/-- Unfolding: the translates by the rational points `V.Γ` of an integrable function on the adelic
group are integrable for the quotient measure, and their integrals sum to its integral. -/
lemma New.Space.hasSum_integral_translates {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (V : Space E n s) {𝕜 : Type*} [RCLike 𝕜]
    {f : G E s → 𝕜} (hf : Integrable f) :
    (∀ δ : V.Γ, Integrable (fun h : G E s ↦ f (δ * h)) V.quotMeasure) ∧
    HasSum (fun δ : V.Γ ↦ ∫ h : G E s, f (δ * h) ∂V.quotMeasure) (∫ g : G E s, f g) := by
  -- `(δ, h) ↦ δ * h` carries `count × quotMeasure` to Haar measure
  obtain ⟨h_int, h_eq⟩ :
      Integrable (fun p : V.Γ × G E s ↦ f (p.1 * p.2)) (Measure.count.prod V.quotMeasure) ∧
      ∫ δ : V.Γ, ∫ h : G E s, f (δ * h) ∂V.quotMeasure ∂Measure.count = ∫ g : G E s, f g :=
    (measurePreserving_orbitMeasure.comp (measurePreserving_swap (ν := V.quotMeasure))).fubini hf
  exact ⟨by simpa using h_int.prod_right_ae,
    by simpa [← h_eq] using! hasSum_integral_measure h_int.integral_prod_left⟩

section RealSlices

/-- The product over the infinite places `w` of the conjugate of the Flensted-Jensen matrix
coefficient `(l w).dsCoeff` of the doubled parameter `l w`, evaluated at `(α w)⁻¹ * g w * ω w`. -/
noncomputable def New.Exchange.translatedCoeff {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (l : NumberField.InfinitePlace E → HCParam s)
    (α ω g : GInf E s) : ℂ :=
  ∏ w : NumberField.InfinitePlace E, conj ((l w).dsCoeff ((α w)⁻¹ * g w * ω w : USign s))

/-- The constant in the decay of the slices of `translatedCoeff l α ω`: the product over the
infinite places `w` of `(2 (‖α w‖ ‖ω w‖)²) ^ A` and `16 ^ A` times the volume of the unit ball
around `1` in `U(s)`. -/
noncomputable def New.Exchange.sliceConst {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (A : ℕ) (α ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) : ℝ :=
  ∏ w : NumberField.InfinitePlace E,
    (2 * (‖(α w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A *
    (16 ^ A * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1})

/-- Decay of a translated matrix coefficient on `U(diag s)`: if `l` has a large gap for `2 A`, then
the norm of `l.dsCoeff` at `α⁻¹ x ω` is at most `(2 (‖α‖ ‖ω‖)²) ^ A * (2 / ‖x‖) ^ A * ‖x‖⁻¹ ^ A`
in the operator norm. -/
lemma New.Exchange.norm_dsCoeff_translate_le {n : Type} {s : n → ℤˣ} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : ℕ} {l : HCParam s} (h_gap : l.HasLargeGap (2 * A)) (α x ω : USign s) :
    ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖ ≤
      (2 * (‖(α : Matrix n n ℂ)‖ * ‖(ω : Matrix n n ℂ)‖) ^ 2) ^ A *
        (2 / ‖(x : Matrix n n ℂ)‖) ^ A * ‖(x : Matrix n n ℂ)‖⁻¹ ^ A := by
  -- `x = α (α⁻¹ x ω) ω⁻¹` bounds the norm of `α⁻¹ x ω` below, and the coefficient decays in it.
  have h_norm : ‖x.val.val‖ ≤ ‖α.val.val‖ * ‖(α⁻¹ * x * ω).val.val‖ * ‖ω.val.val‖ := by
    grw [← U.norm_inv ω, ← norm_mul₃_le]
    simp [mul_assoc]
  have h_div : 2 / ‖(α⁻¹ * x * ω).val.val‖ ≤ 2 * (‖α.val.val‖ * ‖ω.val.val‖) / ‖x.val.val‖ := by
    rw [div_le_div_iff₀ (Units.norm_pos _) (Units.norm_pos _)]
    linarith
  calc ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖
    _ ≤ (2 / ‖(α⁻¹ * x * ω).val.val‖) ^ (2 * A) :=
      DiscreteSeries.norm_dsCoeff_le_pow h_gap le_add_self (α⁻¹ * x * ω)
    _ ≤ (2 * (‖α.val.val‖ * ‖ω.val.val‖) / ‖x.val.val‖) ^ (2 * A) :=
      pow_le_pow_left₀ (by positivity) h_div _
    _ = (2 * (‖α.val.val‖ * ‖ω.val.val‖) ^ 2 * (2 / ‖x.val.val‖) * ‖x.val.val‖⁻¹) ^ A := by
      rw [pow_mul]
      congr 1
      ring
    _ = (2 * (‖α.val.val‖ * ‖ω.val.val‖) ^ 2) ^ A * (2 / ‖x.val.val‖) ^ A * ‖x.val.val‖⁻¹ ^ A := by
      rw [mul_pow _ ‖x.val.val‖⁻¹, mul_pow _ (2 / ‖x.val.val‖)]

/-- Let `E` be a CM field. Let each parameter `l w` have a large gap for `2 A` (gap at least
`500 N ^ 3 + 2 A` for `N = card n + 1`), and let `A > 8 N²`. Let `inl s 1` be the block embedding
`r ↦ diag(r, 1)`. Let `t > 0` bound below the products over the infinite places `w` of the operator
norms of `g w * inl s 1 (r w)`. The function `translatedCoeff l α ω` is the product over the places
of the conjugates of the discrete series matrix coefficients of parameters `l w`, taken at
`(α w)⁻¹ * g w * ω w`. Its slice `r ↦ translatedCoeff l α ω (g * inl s 1 ∘ r)` is integrable on the
real group `GInf E s` (one copy of `U(diag s)` for each place). The integral of its norm is at most
`sliceConst A α ω * t⁻¹ ^ A`. -/
lemma New.Exchange.integrable_translatedCoeff_and_integral_norm_le {E : Type*} {n : Type}
    {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n] {A : ℕ}
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α g : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ r : GInf E s,
      t ≤ ∏ w : NumberField.InfinitePlace E,
        ‖((g w * inl s 1 (r w) : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun r : GInf E s ↦ translatedCoeff l α ω (g * inl s 1 ∘ r)) ∧
    ∫ r : GInf E s, ‖translatedCoeff l α ω (g * inl s 1 ∘ r)‖ ≤ sliceConst A α ω * t⁻¹ ^ A := by
  let ψ (r : GInf E s) : ℂ := ∏ w : NumberField.InfinitePlace E,
    conj ((l w).dsCoeff ((α w)⁻¹ * (g w * inl s 1 (r w)) * ω w : USign (s ⊕ᵥ 1)))
  let B (w : NumberField.InfinitePlace E) : ℝ := (2 * (‖(α w).val.val‖ * ‖(ω w).val.val‖) ^ 2) ^ A
  change Integrable ψ ∧ ∫ r : GInf E s, ‖ψ r‖ ≤ (∏ w : NumberField.InfinitePlace E,
    B w * (16 ^ A * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1})) * t⁻¹ ^ A
  let D (w : NumberField.InfinitePlace E) (r : USign s) : ℝ :=
    (2 / ‖(inl s 1 r * (g w)⁻¹).val.val‖) ^ A
  have decay (w : NumberField.InfinitePlace E) :
      Integrable (D w) ∧
      ∫ r : USign s, D w r ≤
        16 ^ A * volume.real {r : USign s | ‖(inl s (1 : Unit → ℤˣ) r).val.val - 1‖ ≤ 1} :=
    DiscreteSeries.integral_decay_le volume DiscreteSeries.isProperMap_inl (by simpa) (g w)⁻¹
  -- the coefficient decays with exponent `2 A`: one half gives `t⁻¹ ^ A`, the other half `D`
  have pointwise (r : GInf E s) :
      ‖ψ r‖ ≤ (∏ w : NumberField.InfinitePlace E, B w * D w (r w)⁻¹) * t⁻¹ ^ A := by
    grw [ht_le r, ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      norm_prod]
    gcongr with w
    have norm_eq : ‖(inl s 1 (r w)⁻¹ * (g w)⁻¹).val.val‖ = ‖(g w * inl s 1 (r w)).val.val‖ := by
      rw [map_inv, ← _root_.mul_inv_rev, U.norm_inv]
    rw [Complex.norm_conj]
    simp only [B, D, norm_eq]
    exact norm_dsCoeff_translate_le (h_gap w) (α w) (g w * inl s 1 (r w)) (ω w)
  have major_int : Integrable fun r : GInf E s ↦
      (∏ w : NumberField.InfinitePlace E, B w * D w (r w)⁻¹) * t⁻¹ ^ A :=
    (Integrable.fintype_prod fun w ↦ (decay w).1.comp_inv.const_mul (B w)).mul_const _
  refine ⟨major_int.mono' (by fun_prop : Continuous ψ).aestronglyMeasurable
    (ae_of_all _ pointwise), ?_⟩
  grw [integral_mono_of_nonneg (.of_forall (by simp)) major_int (ae_of_all _ pointwise)]
  rw [integral_mul_const, integral_fintype_prod_volume_eq_prod fun w r ↦ B w * D w r⁻¹]
  simp_rw [integral_const_mul, integral_inv_eq_self]
  gcongr with w
  simpa [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add] using (decay w).2

end RealSlices

/-- The embedding `h ↦ h ⊕ 1` of the unitary group of signs `s` in that of signs `s ⊕ 1`. Its
image fixes the last basis vector. -/
noncomputable def New.G.inlLine (E : Type) {n : Type} (s : n → ℤˣ) [Field E] [CMType E]
    [Fintype n] [DecidableEq n] : G E s →* G E (s ⊕ᵥ (1 : Unit → ℤˣ)) :=
  sum.comp (.inl (G E s) (G E 1))

/-- The block matrix `h ⊕ 1` has principal level `a` if and only if `h` has. -/
lemma New.G.inlLine_snd_mem_principalLevel_iff {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (h : G E s) :
    (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a := by
  have zero_dvd (c : 𝔸f E) : ∃ y ∈ Ô E, 0 = c * y := ⟨0, by simp⟩
  simp [principalLevel, mem_stdLevel, ← adeleMatrix_snd, inlLine, zero_dvd, Subgroup.copy,
    Matrix.one_apply]

/-- The rational vector `y` of `V ⊕ ⟨1⟩` is the last column of `γ`: in the coordinates at any point
`u` it is the last column of the adelic matrix of `u⁻¹ γ (k ⊕ 1)`, for every `k`. Here `⟨1⟩` is
the standard line `signedSpace E 1`; it needs a primitive root of unity of order `5040` in `E`. -/
def New.Space.IsLastColumn {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : n ⊕ Unit → E) : Prop :=
  ∀ (k : G E s) (u : G E (s ⊕ᵥ (1 : Unit → ℤˣ))),
    ((V.sum (signedSpace (n := Unit) E 1)).move u).vecAtPoint y =
      (u⁻¹ * γ * inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1

/-- If `E` has a primitive root of unity of order `5040`, every rational point `γ` of `V ⊕ ⟨1⟩`
has a last column: a rational vector whose coordinates are those of the image under `γ` of the
last basis vector. -/
lemma New.Space.exists_isLastColumn {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : (V.sum (signedSpace (n := Unit) E 1)).Γ) : ∃ y : n ⊕ Unit → E, V.IsLastColumn γ y := by
  obtain ⟨_, g, rfl⟩ := γ
  refine ⟨g.val.val *ᵥ (0 ⊕ᵥ 1), fun k u ↦ ?_⟩
  -- `0 ⊕ 1` has as coordinates the last basis vector, which `k ⊕ 1` fixes
  have column_eq : (inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1 =
      (V.sum (signedSpace (n := Unit) E 1)).vecAtPoint (0 ⊕ᵥ 1) := by
    rw [sum_vecAtPoint]
    simp [funext_iff, inlLine, Space.vecAtPoint, signedSpace]
  rw [vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, ← column_eq, mulVec_mulVec, mulVec_mulVec]
  simp [mul_assoc]

/-- If `γ` and `γ'` have the same last column `y` (`V.IsLastColumn`), then `γ⁻¹ * γ'` lies in the
image of `inlLine E s`. -/
lemma New.Space.IsLastColumn.inv_mul_mem_range {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hγ : V.IsLastColumn γ y)
    (hγ' : V.IsLastColumn γ' y) : γ⁻¹ * γ' ∈ (inlLine E s).range := by
  -- both send the last basis vector to the coordinates of `y`
  have fixes : (γ⁻¹ * γ').adeleMatrix *ᵥ Pi.single (.inr ()) 1 = Pi.single (.inr ()) 1 := by
    have h_col : (γ⁻¹ * γ' * inlLine E s 1).adeleMatrix *ᵥ Pi.single (.inr ()) 1 =
        (γ⁻¹ * γ * inlLine E s 1).adeleMatrix *ᵥ Pi.single (.inr ()) 1 :=
      (hγ' 1 γ).symm.trans (hγ 1 γ)
    simpa [-mulVec_single] using h_col
  obtain ⟨g, hg⟩ : ∃ g, U.sum stdForm_sum (g, 1) = G.toUnitary (γ⁻¹ * γ') := by
    refine (mem_range_sum_left stdForm_sum (by simp)).2 ?_
    simpa [adeleMatrix, ← ext_iff, funext_iff, Unique.forall_iff] using fixes
  refine ⟨G.toUnitary.symm g, G.toUnitary.injective ?_⟩
  rw [← hg]
  -- both elements have the block matrix `diag(g, 1)`
  have h_blocks : (G.toUnitary (inlLine E s (G.toUnitary.symm g))).val.val =
      fromBlocks (G.toUnitary.symm g).adeleMatrix 0 0 1 :=
    (adeleMatrix_sum _).trans (by simp)
  exact Subtype.ext (Units.ext h_blocks)

/-- Separation of last columns, for `E` with a primitive root of unity of order `5040`. Let
`y ≠ y'` be the last columns of `γ` and `γ'`, and let `(x ⊕ 1)⁻¹ γ (k ⊕ 1)` and
`(x ⊕ 1)⁻¹ γ' (k' ⊕ 1)` have finite part of level `a ≠ 0`. If `|a| ≥ R ≥ 0` at all infinite
places, the distance of `y` and `y'` at the point `x ⊕ 1` is at least `R` times the first minimum
of `V` at `x`: the least length of a nonzero lattice vector there, cut off at `1`. -/
lemma New.Space.IsLastColumn.le_norm_archCoords_sub {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y y' : n ⊕ Unit → E}
    (hγ : V.IsLastColumn γ y) (hγ' : V.IsLastColumn γ' y') (h_ne : y ≠ y')
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) {x k k' : G E s}
    (hk : ((inlLine E s x)⁻¹ * γ * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a)
    (hk' : ((inlLine E s x)⁻¹ * γ' * inlLine E s k').2 ∈ principalLevel (n ⊕ Unit) a) {R : ℝ}
    (hR_nonneg : 0 ≤ R) (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖) :
    R * (V.move x).firstMinimum ≤
      ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords (y - y')‖ := by
  set Zx := (V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)
  obtain ⟨w, hw⟩ : ∃ w : n ⊕ Unit → E, a.val • w = y - y' :=
    MulAction.surjective₀ (a.ext.mt ha) (y - y')
  have w_ne : w ≠ 0 := fun h_zero ↦ h_ne (sub_eq_zero.1 (by simp [← hw, h_zero]))
  -- both columns are congruent to the last basis vector mod `a`, so `w` is a lattice vector
  have w_mem : w ∈ Zx.baseLattice := by
    intro i
    obtain ⟨t, t_mem, ht⟩ := hk.2 i (.inr ())
    obtain ⟨t', t'_mem, ht'⟩ := hk'.2 i (.inr ())
    convert sub_mem t_mem t'_mem
    apply (isUnit_algebraMap_finAdele ha).mul_left_cancel
    have h_entry : (Zx.vecAtPoint (a.val • w) i).2 = (Zx.vecAtPoint (y - y') i).2 := by rw [hw]
    -- the left side is `a * (vecAtPoint w i)`, the right one the difference of the two entries
    have h_left : (Zx.vecAtPoint (a.val • w) i).2 =
        algebraMap (NumberField.RingOfIntegers E) (𝔸f E) a * (Zx.vecAtPoint w i).2 := by
      simp [↓map_smulₛₗ, IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers E) E (𝔸f E)]
    have h_right : (Zx.vecAtPoint (y - y') i).2 =
        algebraMap (NumberField.RingOfIntegers E) (𝔸f E) a * (t - t') := by
      simp [Zx, hγ k, hγ' k', mul_sub, ← ht, ← ht', -adeleMatrix_mul]
    exact h_left.symm.trans (h_entry.trans h_right)
  -- the definite summand `⟨1⟩` has no short vector, so it does not lower the first minimum
  have firstMinimum_le_sum : (V.move x).firstMinimum ≤ Zx.firstMinimum := by
    refine .trans (le_inf le_rfl ?_) Rows.inf_le_firstMinimum_sum
    exact firstMinimum_le_one.trans (one_le_firstMinimum fun _ _ ↦ rfl)
  -- a nonzero lattice vector has norm at least `firstMinimum`; `a` stretches it by at least `R`
  calc
    R * (V.move x).firstMinimum ≤ R * ‖Zx.archCoords w‖ := by
      grw [firstMinimum_le_sum, firstMinimum_le w_mem w_ne]
    _ ≤ ‖Zx.archCoords (a.val • w)‖ := by
      rw [← norm_smul_of_nonneg hR_nonneg, norm_eq, norm_eq]
      gcongr with p
      -- the coordinates at the place `p.1` are stretched by `|a|`, which is at least `R`
      simpa [archCoords, -algebraMap_smul, abs_of_nonneg hR_nonneg] using
        mul_le_mul_of_nonneg_right (hR_le p.1) (norm_nonneg _)
    _ = ‖Zx.archCoords (y - y')‖ := by rw [hw]

/-- If `y` is the last column of `1` in `V ⊕ ⟨1⟩` (`hy : V.IsLastColumn 1 y`), then in the space
moved to the point `x ⊕ 1` the length of `y` (the norm of `archCoords y`) is at most the number of
infinite places of `E`. -/
lemma New.Space.IsLastColumn.norm_archCoords_one_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {y : n ⊕ Unit → E}
    (hy : V.IsLastColumn 1 y) (x : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      Core.numInfPlaces E := by
  have sqrt_le : √(Core.numInfPlaces E : ℝ) ≤ Core.numInfPlaces E := by
    simp [Real.sqrt_le_self_iff, NeZero.one_le]
  simpa [hy x, archCoords, -adeleMatrix_mul, sum_prod_type, norm_eq] using sqrt_le

/-- At the point `x ⊕ 1`, the last column of `γ` has length at most the number of infinite places
times the product of the local operator norms of `(x ⊕ 1)⁻¹ γ (k ⊕ 1)`, for every `k`. -/
lemma New.Space.IsLastColumn.norm_archCoords_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hy : V.IsLastColumn γ y) (x k : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      (∏ w : NumberField.InfinitePlace E,
        ‖(((inlLine E s x)⁻¹ * γ * inlLine E s k).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) *
        Core.numInfPlaces E := by
  set Zx := (V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)
  set g := (inlLine E s x)⁻¹ * γ * inlLine E s k
  obtain ⟨y₀, hy₀⟩ := V.exists_isLastColumn 1
  -- `g` maps the last column of `1` to that of `γ`
  have vec_eq : Zx.vecAtPoint y = (1 : ℕ) • g.adeleMatrix *ᵥ Zx.vecAtPoint y₀ := by
    rw [hy k, hy₀ x, mulVec_mulVec]
    simp [g]
  have norm_le : ‖Zx.archCoords y‖ ≤
      (1 : ℕ) * (∏ w : NumberField.InfinitePlace E, ‖(g.1 w).val.val‖) * ‖Zx.archCoords y₀‖ :=
    (mem_and_norm_le_of_vecAtPoint y Zx y₀ g.adeleMatrix 1 (le_prod_opNorm g.1).2 vec_eq).2
  grw [norm_le, hy₀.norm_archCoords_one_le x, Nat.cast_one, one_mul]

/-- Let `E` have a primitive root of unity of order `5040`. A sum over the rational points of
`V ⊕ ⟨1⟩` is a sum over the cosets of the rational points of `V`, embedded by
`inlLine E s : h ↦ h ⊕ 1`. Here `C` is a set of representatives, and `W ⊆ C` contains every `σ`
for which `p` is nonzero somewhere on `σ (G E s ⊕ 1)`, in adelic points. -/
lemma New.Space.tsum_eq_tsum_cosets {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    {C : Set (V.sum (signedSpace (n := Unit) E 1)).Γ}
    (hC : Subgroup.IsComplement C
      ((inlLine E s).range.subgroupOf (V.sum (signedSpace (n := Unit) E 1)).Γ))
    {W : Set C} {p : G E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ}
    (h_supp : ∀ (σ : C) (h : G E s), p (σ * inlLine E s h) ≠ 0 → σ ∈ W) :
    ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ, p γ =
      ∑' q : W × V.Γ, p (q.1 * inlLine E s q.2) := by
  set Z := V.sum (signedSpace (n := Unit) E 1)
  let emb (δ : V.Γ) : (inlLine E s).range.subgroupOf Z.Γ :=
    ⟨⟨inlLine E s δ, by simp [Z, inlLine, sum_mem_Gamma]⟩, δ, rfl⟩
  have emb_inj : emb.Injective := fun δ δ' h_eq ↦ by
    simpa [emb, inlLine, isClosedEmbedding_sum.injective.eq_iff] using h_eq
  let mul (q : W × V.Γ) : Z.Γ := q.1 * emb q.2
  have mul_inj : mul.Injective := fun q q' (h_eq : mul q = mul q') ↦
    Subtype.val_injective.prodMap emb_inj (hC.1 h_eq)
  have support_le : Function.support (fun γ : Z.Γ ↦ p γ) ⊆ range mul := by
    -- every rational point is `σ * inlLine E s h` for some `σ` in `C`; as `h` is then rational
    -- and `p` vanishes unless `σ ∈ W`, the point is a value of `mul`
    refine hC.2.forall.2 ?_
    rintro ⟨σ, ⟨_, h_rat⟩, h, ⟨⟩⟩ h_ne
    have h_mem_Γ : h ∈ V.Γ := ((sum_mem_Gamma ..).1 h_rat).1
    have σ_mem : σ ∈ W := h_supp σ h h_ne
    exact ⟨(⟨σ, σ_mem⟩, ⟨h, h_mem_Γ⟩), rfl⟩
  exact (mul_inj.tsum_eq support_le).symm

/-- Unfolding of a countable family `P` of integrable functions whose `L¹` norms are summable: the
integrals of the `P i` over the group sum to the integral over the quotient of the sum of all
translates of all `P i` by `V.Γ`. -/
lemma New.Space.hasSum_integral_of_summable_integral_norm {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (V : Space E n s) {ι : Type*} [Countable ι]
    {P : ι → G E s → ℂ} (hP_int : ∀ i : ι, Integrable (P i))
    (hP_sum : Summable fun i : ι ↦ ∫ h : G E s, ‖P i h‖) :
    HasSum (fun i : ι ↦ ∫ h : G E s, P i h)
      (∫ h : G E s, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) := by
  have unfold_norm (i : ι) : HasSum (fun δ : V.Γ ↦ ∫ h, ‖P i (δ * h)‖ ∂V.quotMeasure)
      (∫ h, ‖P i h‖) := (V.hasSum_integral_translates (hP_int i).norm).2
  have summable_norm : Summable fun q : ι × V.Γ ↦ ∫ h, ‖P q.1 (q.2 * h)‖ ∂V.quotMeasure := by
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨fun i ↦ (unfold_norm i).summable, ?_⟩
    simpa only [fun i ↦ (unfold_norm i).tsum_eq] using hP_sum
  have translate_int (q : ι × V.Γ) : Integrable (fun h ↦ P q.1 (q.2 * h)) V.quotMeasure :=
    (V.hasSum_integral_translates (hP_int q.1)).1 q.2
  -- interchange the sum over all pairs `(i, δ)` with the integral
  have pair_sum : HasSum (fun q : ι × V.Γ ↦ ∫ h, P q.1 (q.2 * h) ∂V.quotMeasure)
      (∫ h, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) :=
    MeasureTheory.hasSum_integral_of_summable_integral_norm translate_int summable_norm
  -- for each `i`, the terms `(i, δ)` sum to the integral of `P i` over the group
  have fiber_sum (i : ι) : HasSum (fun δ : V.Γ ↦ ∫ h, P i (δ * h) ∂V.quotMeasure) (∫ h, P i h) :=
    (V.hasSum_integral_translates (hP_int i)).2
  exact pair_sum.prod_fiberwise fiber_sum

/-- The product of an integrable function on the real group and the indicator function of the level
`a ≠ 0` is integrable on the adelic group. -/
lemma New.Exchange.integrable_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {ψ : GInf E s → ℂ} (hψ : Integrable ψ) :
    Integrable fun h : G E s ↦ ψ h.1 * indicator (principalLevel n a) 1 h.2 := by
  have level_int : Integrable (indicator (principalLevel n a : Set (Gf E n)) (1 : Gf E n → ℂ)) :=
    ((integrableOn_const (by simp)).mono_set principalLevel_le_stdLevel).integrable_indicator
      (isOpen_principalLevel ha).measurableSet
  exact hψ.mul_prod level_int

/-- The `L¹` norm of `ψ` times the indicator function of the level `a ≠ 0` is the `L¹` norm of
`ψ` on the real group times the volume of the level. -/
lemma New.Exchange.integral_norm_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (ψ : GInf E s → ℂ) :
    ∫ h : G E s, ‖ψ h.1 * indicator (principalLevel n a) 1 h.2‖ =
      (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by
  simp_rw [norm_mul, volume_eq_prod, norm_indicator_eq_indicator_norm]
  rw [integral_prod_mul fun r ↦ ‖ψ r‖]
  simp [(isOpen_principalLevel ha).measurableSet]

/-- For `F` of level `a`, the integral of `ψ` times the indicator function of the level against the
translate of `F` by `x` is the volume of the level times `realConv ψ F x`, the integral of
`r ↦ ψ r * F (x * (r, 1))` over the real group (right convolution). -/
lemma New.Exchange.integral_mul_indicator_mul_eq_smul_realConv {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] {F : G E s → ℂ}
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (hF_level : HasLevel F (principalLevel n a))
    (ψ : GInf E s → ℂ) (x : G E s) :
    ∫ h : G E s, ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      volume.real (principalLevel n a : Set (Gf E n)) • realConv ψ F x := by
  have split (h : G E s) : ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      ψ h.1 * F (x * (h.1, 1)) * indicator (principalLevel n a) (fun _ ↦ 1) h.2 := by
    by_cases h_mem : h.2 ∈ principalLevel n a
    · simp [h_mem, ← hF_level _ h_mem (x * (h.1, 1)), mul_assoc]
    · simp [h_mem]
  simp_rw [split, volume_eq_prod]
  rw [integral_prod_mul fun r ↦ ψ r * F (x * (r, 1)),
    integral_indicator_const _ (isOpen_principalLevel ha).measurableSet, mul_smul_one]
  rfl

/-- The kernel of a Poincaré series: the function `φ` of the real part of `g` times the indicator
function of the level `K` at its finite part. -/
noncomputable def New.Exchange.poincareKernel {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E s → ℂ) (K : Subgroup (Gf E n)) (g : G E s) : ℂ :=
  φ g.1 * indicator K 1 g.2

/-- Let `E` be a CM field and let the finite part of `g` have principal level `a`. Then the kernel
of level `a` at `g (h ⊕ 1)` is the value of `φ` at the real part of `g (h ⊕ 1)` times the indicator
function of the level `a` at the finite part of `h`. -/
lemma New.Exchange.poincareKernel_mul_inlLine {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ)
    {a : NumberField.RingOfIntegers E} {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hg : g.2 ∈ principalLevel (n ⊕ Unit) a) (h : G E s) :
    poincareKernel φ (principalLevel (n ⊕ Unit) a) (g * inlLine E s h) =
      φ (g.1 * inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by
  have real_eq : (g * inlLine E s h).1 = g.1 * inl s 1 ∘ h.1 := rfl
  have mem_iff :
      g.2 * (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a :=
    (mul_mem_cancel_left hg).trans (inlLine_snd_mem_principalLevel_iff h)
  by_cases h_mem : h.2 ∈ principalLevel n a <;> simp [poincareKernel, real_eq, h_mem, mem_iff]

/-- Decay of one term of a Poincaré series over a CM field `E`. The kernel `poincareKernel φ K g` is
`φ` at the real part of `g` times the indicator function of `K` at its finite part. Here
`φ = translatedCoeff l α ω` is the product over the infinite places `w` of the conjugated discrete
series coefficients of parameters `l w` at `(α w)⁻¹ * g w * ω w`, and `K` is the principal level
`a`. Let each `l w` have a large gap for `2 A`, with `A > 8 (card n + 1)²`, and let `g (k ⊕ 1)` have
finite part of level `a ≠ 0`. Let `t > 0` bound below the products over the infinite places of the
operator norms of `g (h ⊕ 1)`. Then the kernel at `g (h ⊕ 1)` is integrable in `h`. Its `L¹` norm is
at most the volume of the principal level `a` in `Gf E n` times `sliceConst A α ω * t⁻¹ ^ A`. -/
lemma New.Exchange.integral_norm_poincareKernel_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {A : ℕ} {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {k : G E s}
    (hk : (g * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ h : G E s, t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun h : G E s ↦
      poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)) ∧
    ∫ h : G E s,
        ‖poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by
  -- Translated by `k`, the kernel is the slice `ψ` times the indicator function of the level.
  let kernel (h : G E s) : ℂ :=
    poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)
  let ψ (r : GInf E s) : ℂ := translatedCoeff l α ω ((g * inlLine E s k).1 * inl s 1 ∘ r)
  have kernel_eq (h : G E s) : kernel (k * h) = ψ h.1 * indicator (principalLevel n a) 1 h.2 := by
    simp only [kernel, map_mul, ← mul_assoc]
    exact poincareKernel_mul_inlLine _ hk h
  have slice_ge (r : GInf E s) : t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s k).1 w * inl s 1 (r w)).val.val‖ := by
    have h_le := ht_le (k * (r, 1))
    rwa [map_mul, ← mul_assoc] at h_le
  obtain ⟨ψ_int, ψ_le⟩ : Integrable ψ ∧ ∫ r : GInf E s, ‖ψ r‖ ≤ sliceConst A α ω * t⁻¹ ^ A :=
    integrable_translatedCoeff_and_integral_norm_le hA_sq h_gap ω α _ ht slice_ge
  have shifted_int : Integrable fun h : G E s ↦ kernel (k * h) := by
    simpa only [kernel_eq] using integrable_mul_indicator ha ψ_int
  refine ⟨by simpa using shifted_int.comp_mul_left k⁻¹, ?_⟩
  calc ∫ h : G E s, ‖kernel h‖
    _ = ∫ h : G E s, ‖kernel (k * h)‖ := (integral_mul_left_eq_self (‖kernel ·‖) k).symm
    _ = (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by
      simp_rw [kernel_eq]
      exact integral_norm_mul_indicator ha ψ
    _ ≤ volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by
      grw [ψ_le, mul_comm, mul_assoc]

/-- The packing bound. Let the points `col i` of a real normed space of finite dimension at most
`A - 2` have mutual distances at least `d²`, and let `‖col base‖ ≤ d` with `d ≥ 10`. Then the sum
of `(d / ‖col i‖) ^ A` over `i ≠ base` converges and is at most `10 / d`. -/
lemma New.Exchange.tsum_div_norm_pow_le_of_separated {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {col : ι → X} {base : ι} {d : ℝ} {A : ℕ}
    (hd_ten_le : 10 ≤ d) (h_sep : Pairwise fun i j : ι ↦ d ^ 2 ≤ ‖col i - col j‖)
    (h_base : ‖col base‖ ≤ d) (hA : Module.finrank ℝ X + 2 ≤ A) :
    Summable (fun i : Elem {base}ᶜ ↦ (d / ‖col i‖) ^ A) ∧
    ∑' i : Elem {base}ᶜ, (d / ‖col i‖) ^ A ≤ 10 / d := by
  have d_pos : 0 < d := by linarith
  -- away from `base`, norms and mutual distances are at least `d ^ 2 / 2`
  have norm_ge (i : Elem {base}ᶜ) : d ^ 2 / 2 ≤ ‖col i‖ := by
    nlinarith only [h_sep i.property, norm_sub_le (col i) (col base), h_base, hd_ten_le]
  have dist_ge : Pairwise fun i j : Elem {base}ᶜ ↦ d ^ 2 / 2 ≤ ‖col i - col j‖ :=
    fun i j h_ne ↦ (half_le_self (sq_nonneg d)).trans (h_sep (mt Subtype.ext h_ne))
  obtain ⟨summable, tsum_le⟩ : Summable (fun i : Elem {base}ᶜ ↦ ‖col i‖⁻¹ ^ A) ∧
      ∑' i : Elem {base}ᶜ, ‖col i‖⁻¹ ^ A ≤ (5 / (d ^ 2 / 2)) ^ A :=
    tsum_inv_pow_le_of_separated (by positivity) dist_ge norm_ge hA
  simp_rw [div_eq_mul_inv d, mul_pow]
  refine ⟨summable.mul_left _, ?_⟩
  calc ∑' i : Elem {base}ᶜ, d ^ A * ‖col i‖⁻¹ ^ A
    _ ≤ (d * (5 / (d ^ 2 / 2))) ^ A := by grw [tsum_mul_left, tsum_le, mul_pow]
    _ = (10 / d) ^ A := by
      congr 1
      field
    _ ≤ 10 / d := pow_le_of_le_one (by positivity) ((div_le_one d_pos).2 hd_ten_le) (by omega)

/-- The period of a Poincaré series of deep level is its main term, up to a small error. Let `E`
have a primitive root of unity of order `5040` and let `F` be automorphic on `V` of level `a ≠ 0`
and bounded by `S`. Let the parameters `l w` for `V ⊕ ⟨1⟩` have a large gap for `2 A`, and let
`φ = translatedCoeff l α ω`, the product over the infinite places `w` of their conjugated discrete
series coefficients at `(α w)⁻¹ * g w * ω w`. Let `|a| ≥ R ≥ 0` at all infinite places and
`d² ≤ R λ`, where `λ = (V.move x).firstMinimum` is the least length of a nonzero lattice vector at
the point `x`, cut off at `1`. Let `d ≥ 10` be at least the number `f` of infinite places,
`A ≥ 2 f (N + 1) + 2` and `A > 8 (N + 1)²` for `N = card n`. Then the function `ψ : r ↦ φ (r ⊕ 1)`
on the real group of `V` is integrable. The period against `F` of the series with centre `x ⊕ 1`
differs from the volume of `principalLevel n a` times `realConv ψ F x` by at most that volume times
`sliceConst A α ω * S * (10 / d)`. -/
lemma New.Exchange.norm_poincare_period_sub_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {V : Space E n s} [HasPrimitiveRoot5040 E]
    {F : G E s → ℂ} {S : ℝ} {a : NumberField.RingOfIntegers E} {R : ℝ} {A : ℕ} {d : ℝ}
    (hF : V.IsAutomorphic F) (hS : ∀ g : G E s, ‖F g‖ ≤ S) (ha : a ≠ 0)
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hF_level : HasLevel F (principalLevel n a))
    (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖)
    (hA : 2 * Core.numInfPlaces E * (card n + 1) + 2 ≤ A) (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A)) (hR_nonneg : 0 ≤ R)
    (x : G E s) (h_sep : d ^ 2 ≤ R * (V.move x).firstMinimum) (hd : Core.numInfPlaces E ≤ d)
    (hd_ten_le : 10 ≤ d) (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) ∧
    ‖∫ h : G E s, ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ,
          poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a)
            ((inlLine E s x)⁻¹ * γ * inlLine E s h) * F h ∂V.quotMeasure -
        volume.real (principalLevel n a : Set (Gf E n)) •
          realConv (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) F x‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * S * (10 / d) := by
  -- Unfold the period over the cosets `γ` of `V.Γ` in `Z.Γ`; only those that can meet the level
  -- condition contribute. The coset of `1` is the main term. The others are indexed by their last
  -- columns `col γ`, which are `d ^ 2`-separated, and the term of `γ` decays like `‖col γ‖⁻¹ ^ A`.
  set Z : Space E (n ⊕ Unit) (s ⊕ᵥ 1) := V.sum (signedSpace (n := Unit) E 1)
  set vol : ℝ := volume.real (principalLevel n a : Set (Gf E n))
  let transl (γ : Z.Γ) (h : G E s) : G E (s ⊕ᵥ 1) := (inlLine E s x)⁻¹ * γ.val * inlLine E s h
  let kernel (g : G E (s ⊕ᵥ 1)) : ℂ :=
    poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) g
  let term (γ : Z.Γ) (h : G E s) : ℂ := kernel (transl γ h) * F h
  have slice_int (g : GInf E (s ⊕ᵥ 1)) :
      Integrable fun r : GInf E s ↦ translatedCoeff l α ω (g * inl s 1 ∘ r) :=
    (integrable_translatedCoeff_and_integral_norm_le hA_sq h_gap ω α g one_pos
      fun r ↦ (le_prod_opNorm fun w ↦ g w * inl s 1 (r w)).1).1
  refine ⟨by simpa only [one_mul] using slice_int 1, ?_⟩
  have d_pos : 0 < d := by linarith
  have S_nonneg : 0 ≤ S := (norm_nonneg _).trans (hS x)
  -- `reps` represents the cosets, `supp` those meeting the level condition, `base` is that of `1`
  obtain ⟨reps, hC, one_mem⟩ := ((inlLine E s).range.subgroupOf Z.Γ).exists_isComplement_left 1
  have : Countable reps := reps.to_countable.to_subtype
  let supp : Set reps := {γ : reps | ∃ k : G E s, (transl γ k).2 ∈ principalLevel (n ⊕ Unit) a}
  obtain ⟨k, hk⟩ :
      ∃ k : supp → G E s, ∀ γ : supp, (transl γ (k γ)).2 ∈ principalLevel (n ⊕ Unit) a :=
    Classical.skolem.1 fun γ : supp ↦ γ.property
  let base : supp := ⟨⟨1, one_mem⟩, x, by simp [transl]⟩
  -- `col γ`: the last column of `γ` in the Euclidean coordinates at `x ⊕ 1`
  obtain ⟨y, hy⟩ : ∃ y : Z.Γ → n ⊕ Unit → E, ∀ γ : Z.Γ, V.IsLastColumn γ (y γ) :=
    Classical.skolem.1 V.exists_isLastColumn
  let col (γ : supp) : EuclideanSpace ℂ (NumberField.InfinitePlace E × (n ⊕ Unit)) :=
    (Z.move (inlLine E s x)).archCoords (y γ)
  have separated : Pairwise fun γ γ' : supp ↦ d ^ 2 ≤ ‖col γ - col γ'‖ := by
    intro γ γ' h_ne
    -- if the columns agreed, `γ⁻¹ * γ'` would lie in the image of `inlLine E s`, so `γ = γ'`
    have y_ne : y γ ≠ y γ' := by
      intro y_eq
      have hγ' : V.IsLastColumn γ' (y γ) := by simpa only [y_eq] using hy γ'
      exact h_ne (Subtype.ext (hC.leftQuotientEquiv.symm.injective
        (QuotientGroup.eq.2 ((hy γ).inv_mul_mem_range hγ'))))
    rw [← map_sub]
    exact h_sep.trans
      ((hy γ).le_norm_archCoords_sub (hy γ') y_ne ha (hk γ) (hk γ') hR_nonneg hR_le)
  have norm_base_le : ‖col base‖ ≤ d := ((hy 1).norm_archCoords_one_le x).trans hd
  obtain ⟨summable, tsum_le⟩ : Summable (fun γ : Elem {base}ᶜ ↦ (d / ‖col γ‖) ^ A) ∧
      ∑' γ : Elem {base}ᶜ, (d / ‖col γ‖) ^ A ≤ 10 / d :=
    tsum_div_norm_pow_le_of_separated hd_ten_le separated norm_base_le
      (by simpa [← mul_assoc, finrank_real_of_complex])
  have kernel_int (γ : supp) : Integrable fun h : G E s ↦ kernel (transl γ h) :=
    (integral_norm_poincareKernel_le ha hA_sq h_gap ω α (hk γ) one_pos fun h ↦
      (le_prod_opNorm (transl γ h).1).1).1
  have term_int (γ : supp) : Integrable (term γ) :=
    (kernel_int γ).mul_bdd hF.1.aestronglyMeasurable (.of_forall hS)
  -- the decay: the product of the local operator norms of `transl γ h` is at least `‖col γ‖ / d`
  have term_le (γ : Elem {base}ᶜ) :
      ∫ h, ‖term γ h‖ ≤ vol * sliceConst A α ω * S * (d / ‖col γ‖) ^ A := by
    have col_pos : 0 < ‖col γ‖ := by
      nlinarith only [separated γ.property, norm_sub_le (col γ) (col base), norm_base_le, hd_ten_le]
    have norm_transl_ge (h : G E s) :
        ‖col γ‖ / d ≤ ∏ w, ‖((transl γ h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ := by
      have column_le : ‖col γ‖ ≤
          (∏ w, ‖((transl γ h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) * Core.numInfPlaces E :=
        (hy γ).norm_archCoords_le x h
      grw [div_le_iff₀ d_pos, column_le, hd]
    have kernel_le : ∫ h, ‖kernel (transl γ h)‖ ≤ vol * sliceConst A α ω * (‖col γ‖ / d)⁻¹ ^ A :=
      (integral_norm_poincareKernel_le ha hA_sq h_gap ω α (hk γ) (div_pos col_pos d_pos)
        norm_transl_ge).2
    calc
      ∫ h, ‖term γ h‖ ≤ ∫ h, ‖kernel (transl γ h)‖ * S :=
        integral_mono (term_int γ).norm ((kernel_int γ).norm.mul_const S) fun h ↦ by
          grw [norm_mul, hS]
      _ ≤ vol * sliceConst A α ω * S * (d / ‖col γ‖) ^ A := by
        grw [integral_mul_const, kernel_le, inv_div, mul_right_comm]
  -- the sum over `Z.Γ` is a sum over cosets in `supp` and elements of `V.Γ`
  have tsum_eq (h : G E s) : ∑' γ : Z.Γ, term γ h = ∑' q : supp × V.Γ, term q.1 (q.2 * h) := by
    let p (g : G E (s ⊕ᵥ 1)) : ℂ := kernel ((inlLine E s x)⁻¹ * g * inlLine E s h) * F h
    have p_supp (σ : reps) (δ : G E s) (h_ne : p (σ * inlLine E s δ) ≠ 0) : σ ∈ supp := by
      have level : ((inlLine E s x)⁻¹ * (σ * inlLine E s δ) * inlLine E s h).2 ∈
          principalLevel (n ⊕ Unit) a :=
        mem_of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h_ne))
      exact ⟨δ * h, by simpa [transl, mul_assoc] using level⟩
    have cosets : ∑' γ : Z.Γ, p γ = ∑' q : supp × V.Γ, p (q.1 * inlLine E s q.2) :=
      V.tsum_eq_tsum_cosets hC p_supp
    simpa [hF.2, p, term, transl, mul_assoc] using cosets
  -- unfolding over `V.Γ` turns the period into the sum of the integrals of `term γ` over the group
  have summable_norm : Summable fun γ : supp ↦ ∫ h, ‖term γ h‖ :=
    .compl_add (s := {base}) (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      term_le (summable.mul_left _)) .of_finite
  have period : HasSum (fun γ : supp ↦ ∫ h, term γ h)
      (∫ h, ∑' γ : Z.Γ, term γ h ∂V.quotMeasure) := by
    simp_rw [tsum_eq]
    exact V.hasSum_integral_of_summable_integral_norm term_int summable_norm
  -- at `base`, translate by `x`: as `F` has level `a`, the integral is `vol` times the convolution
  have main_term : ∫ h, term base h =
      vol • realConv (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) F x := by
    have kernel_base (h : G E s) : kernel (transl base (x * h)) =
        translatedCoeff l α ω (inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by
      simpa [kernel, transl, base] using
        poincareKernel_mul_inlLine (translatedCoeff l α ω) (g := 1) (Subgroup.one_mem _) h
    rw [← integral_mul_left_eq_self _ x, ← integral_mul_indicator_mul_eq_smul_realConv ha hF_level]
    simp only [term, kernel_base]
  have rest : HasSum (fun γ : Elem {base}ᶜ ↦ ∫ h, term γ h)
      (∫ h, ∑' γ : Z.Γ, term γ h ∂V.quotMeasure - ∫ h, term base h) :=
    (hasSum_singleton ..).hasSum_iff_compl.1 period
  have const_nonneg : 0 ≤ sliceConst A α ω := Finset.prod_nonneg fun w _ ↦ by positivity
  rw [← main_term]
  calc
    _ ≤ vol * sliceConst A α ω * S * ∑' γ : Elem {base}ᶜ, (d / ‖col γ‖) ^ A :=
      rest.norm_le_of_bounded (summable.hasSum.mul_left _)
        fun γ ↦ (norm_integral_le_integral_norm _).trans (term_le γ)
    _ ≤ vol * sliceConst A α ω * S * (10 / d) := by grw [tsum_le]

end DeepLevelPeriod

end GrhPort1

-- New.Spanning.Bessel.CutTailBound
section GrhPort2

/-!
# The Bessel function at a real place: decay and cut

The file concerns Bessel functions (`New.IsBesselFunction`) on the real unitary group
G₁ = `New.Shape.G₁`: bounded functions to ℂ^I that transform on the left by a character of the
unipotent group 𝖴 = `New.Shape.Form.besselU` and by `rep` under H = U(κ). Throughout, p is a unitary
frame that diagonalises the form, c_λ = `New.HCParam.dsCoeffInFrame` is the discrete series
coefficient of a parameter l = 2λ with large gap (`New.HCParam.HasLargeGap`), v is a unit vector of
ℂ^I, and e = deg·c_λ with deg = `New.HCParam.formalDegree`. F is reproduced by e if F * e = F for
the convolution `New.convolve`: (F * e)(y) = ∫ e(a⁻¹) F(ya) da. The measure of 𝖴∖G₁ is
`New.besselQuotMeasure`. G₁ consists of r × r matrices with r = `𝔰.r`, ‖g‖ is the operator norm, and
n = `𝔰.n` = ϱ + 1 with ϱ the number of hyperbolic planes of the form.
* `New.exists_isDecayMajorant_besselAverage`: the normalised average of c_λ over the Bessel subgroup
  decays in the length, below a bounded integrable weight (`New.IsDecayMajorant`).
* `New.besselCut`: the cut of a function at length b^(6n+2); it is close to the function in L²
  (`New.IsDecayMajorant.lintegral_sq_besselCut_sub_le`).
* `New.exists_isCutPair_besselAverage`: a multiple of the average is reproduced by e and forms a cut
  pair (`New.IsCutPair`) with its cut.

Notions from other files:
* `New.besselLength`: for y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S = 𝖴H
  (`New.Shape.Form.besselS`).
* `New.Shape.besselGraph`: the group 𝖴H as a graph, the pairs (g, k) in G₁ × U(κ) with k⁻¹g in 𝖴.
* `New.DiscreteSeries.besselAverage`: the function y ↦ ∫_S c_λ(x⁻¹ s y) π(s)⁻¹ v ds, where π is the
  character on 𝖴 and `rep` on H.
* `New.scaledBesselLength`: the larger of 1 and the length divided by b^(6n).

## Relation to the literature

A Bessel function at a real place, an average of a discrete series coefficient with a large period
integral, inherits the coefficient's decay. Normalised and multiplied by a scalar cut-off, it gives
a continuous approximant, close in L² and compactly supported modulo the unipotent group, with an
explicit tail bound. Related work: Muić, Fourier coefficients of automorphic forms and integrable
discrete series, 2015; Miličić, Asymptotic behavior of matrix coefficients of the discrete series,
1977; Wallach, Real Reductive Groups II, 1992.

See `New.Spanning.Bessel.FillingData` for related work.
-/

namespace New

open Matrix MeasureTheory ENNReal Norms.L2Operator Fintype CStarRing Set DiscreteSeries

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε}
  {A L : ℕ}

/-- The frame is unitary, so passing to it by `frameEquiv` (g ↦ p⁻¹ g p) keeps the operator
norm. -/
lemma norm_frameEquiv (g : 𝔰.G₁) : ‖(DiscreteSeries.frameEquiv g).val.val‖ = ‖g.val.val‖ := by
  have hp : p.matrix.val ∈ unitary (Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := p.mem_unitary
  simp [DiscreteSeries.frameEquiv, U.conj, inv_eq_left_inv (Unitary.star_mul_self_of_mem hp), hp,
    norm_mul_mem_unitary, norm_mem_unitary_mul]

/-- Let `G₁` be the unitary group of `r × r` matrices of the shape `𝔰`, and `l` a discrete series
parameter of gap `500 r ^ 3 + A`, with entries bounded by `L` and formal degree `deg`. For a natural
number `M > 8 r ^ 2`, `b ≥ 2000` and `r + L + 1 ≤ b ^ 4`, the integral of `deg * (2 / ‖g‖) ^ M`
(operator norm) over `g` in `G₁` is at most `b ^ (50 r ^ 2 + 1) * 2 ^ M`. -/
lemma lintegral_formalDegree_mul_decay_le (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {b : ℝ} (hb_large : 2000 ≤ b)
    (hL_le : 𝔰.r + L + 1 ≤ b ^ 4) {M : ℕ} (hM : 8 * 𝔰.r ^ 2 < M) :
    ∫⁻ g : 𝔰.G₁, ENNReal.ofReal (l.formalDegree * (2 / ‖g.val.val‖) ^ M) ≤
      ENNReal.ofReal (b ^ (50 * 𝔰.r ^ 2 + 1) * 2 ^ M) := by
  -- Transport `integral_tail_le` to G₁ by the frame; then `8` and `2000` are at most `b`.
  have h_deg : 0 < l.formalDegree := formalDegree_pos h_gap
  have hb8 : 8 ≤ b := by linarith
  obtain ⟨h_int, h_le⟩ := integral_tail_le hL M hM
  calc _ = ∫⁻ g : USign ε, ENNReal.ofReal (l.formalDegree * (2 / ‖g.val.val‖) ^ M) := by
        simp_rw [← norm_frameEquiv]
        exact measurePreserving_frameEquiv.lintegral_comp
          (f := fun g ↦ .ofReal (l.formalDegree * (2 / ‖g.val.val‖) ^ M)) (by fun_prop)
    _ = ENNReal.ofReal (∫ g : USign ε, l.formalDegree * (2 / ‖g.val.val‖) ^ M) :=
        (ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun _ ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal (b * (b * (b ^ 4) ^ 6) ^ (2 * 𝔰.r ^ 2) * 2 ^ M) := by
        grw [h_le, hL_le, hb_large, hb8]
    _ ≤ ENNReal.ofReal (b ^ (50 * 𝔰.r ^ 2 + 1) * 2 ^ M) := by
        simp only [← pow_mul, ← pow_succ']
        exact ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by lia)) (by positivity))

/-- Let `G₁` be the unitary group of `r × r` matrices of the shape `𝔰`, and `l` a discrete series
parameter of gap `500 r ^ 3 + A`, with entries bounded by `L` and formal degree `deg`. For
`M = 9 r ^ 2`, `b ≥ 2000` and `r + L + 1 ≤ b ^ 4`, the product of `deg`, the integral of
`(2 / ‖g‖) ^ M` (operator norm) over `g` in `G₁`, and `16 ^ M` is at most `b ^ (99 r ^ 2)`. -/
lemma formalDegree_mul_lintegral_decay_le (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {b : ℝ} (hb_large : 2000 ≤ b)
    (hL_le : 𝔰.r + L + 1 ≤ b ^ 4) {M : ℕ} (hM : M = 9 * 𝔰.r ^ 2) :
    ENNReal.ofReal l.formalDegree * (∫⁻ g : 𝔰.G₁, ENNReal.ofReal ((2 / ‖g.val.val‖) ^ M)) *
        ENNReal.ofReal (16 ^ M) ≤
      ENNReal.ofReal (b ^ (99 * 𝔰.r ^ 2)) := by
  obtain ⟨hb1, hb2, hb16⟩ : 1 ≤ b ∧ 2 ≤ b ∧ 16 ≤ b := by bound
  have hr : 0 < 𝔰.r ^ 2 := by positivity
  calc _ ≤ ENNReal.ofReal (b ^ (50 * 𝔰.r ^ 2 + 1) * 2 ^ M) * ENNReal.ofReal (16 ^ M) := by
        grw [lintegral_const_mul_le]
        simp_rw [← ofReal_mul (formalDegree_pos h_gap).le]
        grw [lintegral_formalDegree_mul_decay_le h_gap hL hb_large hL_le (by lia)]
    _ ≤ ENNReal.ofReal (b ^ (50 * 𝔰.r ^ 2 + 1 + M + M)) := by
        grw [← ofReal_mul (by positivity), hb2, hb16, ← pow_add, ← pow_add]
    _ ≤ ENNReal.ofReal (b ^ (99 * 𝔰.r ^ 2)) :=
        ofReal_le_ofReal (pow_le_pow_right₀ hb1 (by lia))

/-- Let `G₁` be the unitary group of `r × r` matrices of the shape `𝔰`, and `l` a discrete series
parameter of gap `500 r ^ 3 + A`, with entries bounded by `L` and formal degree `deg`. If
`b ≥ 2000`, `r + L + 1 ≤ b ^ 4` and `T ≥ 1`, the set of `g` in `G₁` of operator norm at most `T` has
volume at most `T ^ (9 r ^ 2) * b ^ (99 r ^ 2) / deg`. -/
lemma formalDegree_mul_volume_ball_le (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {b : ℝ}
    (hb_large : 2000 ≤ b) (hL_le : 𝔰.r + L + 1 ≤ b ^ 4) {T : ℝ} (hT : 1 ≤ T) :
    ENNReal.ofReal l.formalDegree * volume {g : 𝔰.G₁ | ‖g.val.val‖ ≤ T} ≤
      ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)) := by
  -- Chebyshev's inequality with `M = 9 r ^ 2`: on the ball `deg ≤ (T / 2) ^ M * φ g` for
  -- `φ g = deg * (2 / ‖g‖) ^ M`.
  have hb1 : 1 ≤ b := by linarith
  have hr : 0 < 𝔰.r ^ 2 := by positivity
  have h_deg : 0 < l.formalDegree := formalDegree_pos h_gap
  let M : ℕ := 9 * 𝔰.r ^ 2
  let φ (g : 𝔰.G₁) : ℝ≥0∞ := .ofReal (l.formalDegree * (2 / ‖g.val.val‖) ^ M)
  have h_tail : ∫⁻ g : 𝔰.G₁, φ g ≤ .ofReal (b ^ (99 * 𝔰.r ^ 2) * 2 ^ M) := by
    grw [lintegral_formalDegree_mul_decay_le h_gap hL hb_large hL_le (by lia),
      show 50 * 𝔰.r ^ 2 + 1 ≤ 99 * 𝔰.r ^ 2 by lia]
  have h_point (g : 𝔰.G₁) (hg_mem : g ∈ {g : 𝔰.G₁ | ‖g.val.val‖ ≤ T}) :
      .ofReal l.formalDegree ≤ .ofReal ((T / 2) ^ M) * φ g := by
    grw [← ofReal_mul (by positivity), mul_left_comm, ← mul_pow,
      div_mul_div_cancel₀ two_ne_zero, ← (one_le_div (one_pos.trans_le (U.one_le_norm g))).2 hg_mem,
      one_pow, mul_one]
  calc _ ≤ ∫⁻ g : 𝔰.G₁, .ofReal ((T / 2) ^ M) * φ g := by
        grw [← setLIntegral_const, setLIntegral_mono (by fun_prop) h_point,
          setLIntegral_le_lintegral]
    _ ≤ .ofReal ((T / 2) ^ M) * .ofReal (b ^ (99 * 𝔰.r ^ 2) * 2 ^ M) := by
        grw [lintegral_const_mul' _ _ ofReal_ne_top, h_tail]
    _ = ENNReal.ofReal (T ^ M * b ^ (99 * 𝔰.r ^ 2)) := by
        rw [← ofReal_mul (by positivity), mul_left_comm, ← mul_pow,
          div_mul_cancel₀ _ two_ne_zero, mul_comm]

/-- Let `s` be in the Bessel subgroup 𝖴H of `G₁` (the first component of a pair in `besselGraph`).
If `b ≥ 2` and the length `besselLength x` is at most `b ^ (5 n)`, with `n = ϱ + 1`, then the length
of `y` divided by `b ^ (6 n)` is at most `‖x⁻¹ s y‖ / 2`. -/
lemma besselLength_div_le_half_norm {b : ℝ} {x : 𝔰.G₁} (hb : 2 ≤ b)
    (hx : besselLength x ≤ b ^ (5 * 𝔰.n)) (s : 𝔰.besselGraph) (y : 𝔰.G₁) :
    besselLength y / b ^ (6 * 𝔰.n) ≤ ‖(x⁻¹ * (s.val.fst * y)).val.val‖ / 2 := by
  have h_pow : b ^ (5 * 𝔰.n + 1) ≤ b ^ (6 * 𝔰.n) := pow_le_pow_right₀ (by linarith) (by lia)
  set g : 𝔰.G₁ := x⁻¹ * (s.val.fst * y)
  rw [div_le_div_iff₀ (by positivity) two_pos]
  calc _ = besselLength (s.val.fst * y) * 2 := by
        rw [besselLength_besselS_mul (besselGraph_fst_mem_besselS s)]
    _ ≤ ‖g.val.val‖ * b ^ (5 * 𝔰.n) * b := by
      grw [besselLength_le_norm_inv_mul_mul_besselLength x, hx, hb]
    _ ≤ ‖g.val.val‖ * b ^ (6 * 𝔰.n) := by grw [mul_assoc, ← pow_succ, h_pow]

/-- Decay of `W = besselAverage l rep x v`, the average `W y = ∫ c_λ(x⁻¹ s y) π(s)⁻¹ v ds` of the
discrete series coefficient of `l = 2λ` over the Bessel subgroup 𝖴H of `G₁`, where π is a character
on 𝖴 and `rep` on H = U(κ). The integrals run over `besselGraph`, the pairs `(s, k)` of an element
`s` of 𝖴H and its component `k` in H. Let `r` be the size of the matrices of `G₁` and `n = ϱ + 1`.
Suppose `l` has gap `500 r ^ 3 + A`, `v` is a unit vector, `b ≥ 2`, `besselLength x ≤ b ^ (5 n)` and
`i ≤ A`. Then `‖W y‖` times the `i`-th power of `max 1 (besselLength y / b ^ (6 n))` (this is
`scaledBesselLength y b`) is at most `∫ (2 / ‖x⁻¹ s y‖) ^ (9 r ^ 2) ds`. -/
lemma scaledBesselLength_pow_mul_enorm_besselAverage_le (h_gap : l.HasLargeGap A) {b : ℝ} {x : 𝔰.G₁}
    {v : EuclideanSpace ℂ I} (hv : ‖v‖ = 1) (hb : 2 ≤ b) (hx : besselLength x ≤ b ^ (5 * 𝔰.n))
    {i : ℕ} (hi : i ≤ A) (y : 𝔰.G₁) :
    ENNReal.ofReal (scaledBesselLength y b ^ i) * ‖besselAverage l rep x v y‖ₑ ≤
      ∫⁻ s : 𝔰.besselGraph,
        ENNReal.ofReal ((2 / ‖(x⁻¹ * (s.val.fst * y)).val.val‖) ^ (9 * 𝔰.r ^ 2))
        ∂𝔰.besselGraphMeasure := by
  grw [enorm_besselAverage_le x hv, lintegral_const_mul_le]
  refine lintegral_mono fun s ↦ ?_
  set g : 𝔰.G₁ := x⁻¹ * (s.val.fst * y)
  have h_decay (j : ℕ) (hj : j ≤ A) :
      ‖l.dsCoeffInFrame g‖ ≤ (2 / ‖g.val.val‖) ^ j * (2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2) := by
    rw [← pow_add, ← norm_frameEquiv g]
    exact norm_dsCoeffInFrame_le h_gap hj g
  -- The length of `y` is that of `x g`, at most `‖g‖ b ^ (5 n) ≤ ‖g‖ b ^ (6 n) / 2`.
  have h_size : besselLength y / b ^ (6 * 𝔰.n) ≤ ‖g.val.val‖ / 2 :=
    besselLength_div_le_half_norm hb hx s y
  rw [← ofReal_norm, ← ofReal_mul (pow_nonneg (zero_le_one.trans (one_le_scaledBesselLength ..)) i)]
  refine ofReal_le_ofReal ?_
  obtain h_small | h_large := le_total (besselLength y / b ^ (6 * 𝔰.n)) 1
  · simpa [scaledBesselLength, h_small] using h_decay 0 (Nat.zero_le A)
  · grw [scaledBesselLength, max_eq_right h_large, h_size, h_decay i hi, ← mul_assoc, ← mul_pow]
    simp [(one_pos.trans_le (U.one_le_norm g)).ne']

/-- A Bessel function `Y` for `rep` is a bounded measurable function with `Y (n y) = ψ(n) Y y` for
`n` in `besselU` and `Y (h y) = rep h (Y y)` for `h` in `U(κ)`. If such `Y` is continuous, and `a`
is a continuous real function with `|a y| ≤ K` that is left invariant under the Bessel subgroup
`besselS`, then `a • Y` is a Bessel function for `rep`. -/
lemma IsBesselFunction.smul_of_invariant {Y : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hY : IsBesselFunction rep Y) (hY_cont : Continuous Y)
    {a : 𝔰.G₁ → ℝ} (ha_cont : Continuous a) {K : ℝ} (ha_le : ∀ y : 𝔰.G₁, |a y| ≤ K)
    (ha_inv : ∀ s ∈ besselS, ∀ y : 𝔰.G₁, a (s * y) = a y) :
    IsBesselFunction rep fun y : 𝔰.G₁ ↦ a y • Y y := by
  obtain ⟨K', hK'⟩ := hY.bounded
  have h_bound (y : 𝔰.G₁) : ‖a y • Y y‖ ≤ K * K' := by
    grw [norm_smul, Real.norm_eq_abs, ha_le, hK']
    exact (abs_nonneg _).trans (ha_le y)
  refine ⟨.of_continuous ⟨K * K', h_bound⟩, fun s hs y ↦ ?_, fun h y ↦ ?_⟩
  · rw [ha_inv s (mem_partialUnitriangularGroup_of_mem_besselU hs), hY.map_unipotent_mul s hs,
    smul_comm]
  · simp [ha_inv (RealPlace.embedH h) (mem_partialUnitriangularGroup_of_mem_floorGroup
    (toBesselH_mem _)),
      hY.map_unitary_mul]

/-- A finite nonzero `q` can be scaled to any natural number by the square of a real number. -/
lemma exists_enorm_sq_mul_eq {q : ℝ≥0∞} (hq_ne : q ≠ 0) (hq_fin : q ≠ ⊤) (k : ℕ) :
    ∃ c : ℝ, ‖c‖ₑ ^ 2 * q = k := by
  have hq_pos : 0 < q.toReal := toReal_pos hq_ne hq_fin
  use √(k / q.toReal)
  rw [← ofReal_norm, ← ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), ofReal_div_of_pos hq_pos, ofReal_natCast, ofReal_toReal hq_fin,
    ENNReal.div_mul_cancel hq_ne hq_fin]

/-- The cutoff of radius `R > 0`: it is `1` up to `R / 2`, `0` from `R` on, and linear in
between. -/
noncomputable def besselCutoff (R t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t / R))

lemma besselCutoff_mem_Icc (R t : ℝ) : besselCutoff R t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma besselCutoff_eq_one {R t : ℝ} (hR : 0 < R) (ht : t ≤ R / 2) : besselCutoff R t = 1 := by
  have h_le : 2 * t / R ≤ 1 := (div_le_one hR).2 (by linarith)
  rw [besselCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma besselCutoff_eq_zero {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) : besselCutoff R t = 0 := by
  have h_ge : 2 ≤ 2 * t / R := (le_div_iff₀ hR).2 (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The cut `F♭` of `F`: the product of `F y` with the cutoff of radius `b ^ (6 n + 2)` evaluated at
the length `besselLength y`, where `n = ϱ + 1`. -/
noncomputable def besselCut (b : ℝ) (F : C(𝔰.G₁, EuclideanSpace ℂ I)) :
    C(𝔰.G₁, EuclideanSpace ℂ I) where
  toFun y := besselCutoff (b ^ (6 * 𝔰.n + 2)) (besselLength y) • F y
  continuous_toFun := by fun_prop [besselCutoff]

section Cut

variable {b : ℝ} {F : C(𝔰.G₁, EuclideanSpace ℂ I)}

section

omit [DecidableEq I]

lemma besselCut_apply (y : 𝔰.G₁) :
    besselCut b F y = besselCutoff (b ^ (6 * 𝔰.n + 2)) (besselLength y) • F y := rfl

/-- `besselCut b F y` is `F y` multiplied by a number in `[0, 1]`, so its norm is at most
`‖F y‖`. -/
lemma enorm_besselCut_le (y : 𝔰.G₁) : ‖besselCut b F y‖ₑ ≤ ‖F y‖ₑ := by
  obtain ⟨h_nonneg, h_le⟩ := besselCutoff_mem_Icc (b ^ (6 * 𝔰.n + 2)) (besselLength y)
  rw [besselCut_apply, enorm_le_iff_norm_le, norm_smul, Real.norm_of_nonneg h_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) h_le

/-- `besselCut b F y` is `F y` multiplied by a number in `[0, 1]` (a cutoff evaluated at
`besselLength y`), so it differs from `F y` by at most `‖F y‖`. -/
lemma enorm_besselCut_sub_le (y : 𝔰.G₁) : ‖besselCut b F y - F y‖ₑ ≤ ‖F y‖ₑ := by
  obtain ⟨h_nonneg, h_le⟩ := besselCutoff_mem_Icc (b ^ (6 * 𝔰.n + 2)) (besselLength y)
  nth_rw 1 [← one_smul ℝ (F y)]
  rw [besselCut_apply, ← sub_smul, enorm_le_iff_norm_le, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Where the cut of `F` is nonzero, the length is at most `b ^ (6 n + 2)` (`InCut`). -/
lemma inCut_of_besselCut_ne_zero (hb : 0 < b) {y : 𝔰.G₁} (hy : besselCut b F y ≠ 0) :
    InCut y b := by
  contrapose! hy with h_large
  rw [besselCut_apply, besselCutoff_eq_zero (by positivity) h_large.le, zero_smul]

/-- Where the cut of `F` differs from `F`, the length exceeds `b ^ (6 n + 2) / 2`. -/
lemma lt_besselLength_of_besselCut_ne (hb : 0 < b) {y : 𝔰.G₁} (hy : besselCut b F y ≠ F y) :
    b ^ (6 * 𝔰.n + 2) / 2 < besselLength y := by
  contrapose! hy with h_small
  rw [besselCut_apply, besselCutoff_eq_one (by positivity) h_small, one_smul]

end

/-- The cut of a continuous Bessel function is a Bessel function, as the length is left invariant
under `besselS`. -/
lemma IsBesselFunction.besselCut (hF : IsBesselFunction rep F) :
    IsBesselFunction rep (besselCut b F) := by
  exact hF.smul_of_invariant F.continuous (by fun_prop [besselCutoff]) (K := 1)
    (fun y ↦ by simp [besselCutoff, abs_le]) fun s hs y ↦ by rw [besselLength_besselS_mul hs]

omit [DecidableEq I] in
/-- Let `F♭ = besselCut b F` be the product of `F : G₁ → ℂ^I` with a cutoff of the length
`besselLength` that is `1` up to `b ^ (6 n + 2) / 2`, where `n = ϱ + 1`, and let `r` be the size of
the matrices of `G₁`. Let `w ≤ a` be a decay majorant (`IsDecayMajorant`) of the pair `F`, `F♭`
(formed by `FullOrCut.select`): `‖F y‖` and `‖F♭ y‖`, each multiplied by
`max 1 (besselLength y / b ^ (6 n)) ^ (3 r ^ 3 f)`, are at most `w y`, and `a ∫ w` is at most
`b ^ (400 r ^ 2) * card I`. If `b ≥ 2`, `r ≥ 100` and `f ≠ 0`, then `‖F♭ - F‖₂ ^ 2` is at most
`b ^ (-2 r ^ 3 f) * card I`. The integrals are over 𝖴∖G₁. -/
lemma IsDecayMajorant.lintegral_sq_besselCut_sub_le {f : ℕ} [NeZero f] {w : 𝔰.G₁ → ℝ≥0∞}
    {a : ℝ≥0∞} (hw : IsDecayMajorant b f (FullOrCut.select F (besselCut b F)) w a)
    (hb : 2 ≤ b) (hr : 100 ≤ 𝔰.r) :
    ∫⁻ y : 𝔰.G₁, ‖besselCut b F y - F y‖ₑ ^ 2 ∂besselQuotMeasure ≤
      .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 * card I := by
  -- Where the cut acts the scaled length is at least `b`, so `b ^ (3 r ^ 3 f) ‖F♭ - F‖ ≤ w ≤ a`.
  -- Multiply the two bounds and integrate.
  have h_point (y : 𝔰.G₁) :
      .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2 * ‖besselCut b F y - F y‖ₑ ^ 2 ≤ a * w y := by
    obtain h_eq | h_ne := eq_or_ne (besselCut b F y) (F y)
    · simp [h_eq]
    have h_gain : .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) * ‖besselCut b F y - F y‖ₑ ≤ w y := by
      grw [enorm_besselCut_sub_le,
        le_scaledBesselLength hb (lt_besselLength_of_besselCut_ne (by positivity) h_ne)]
      exact hw.pow_mul_enorm_le .full y
    rw [← mul_pow, sq]
    exact mul_le_mul' (h_gain.trans (hw.le_bound y)) h_gain
  -- Exponents: `400 r ^ 2 + 2 r ^ 3 f ≤ 6 r ^ 3 f`, as `100 r ^ 2 ≤ r ^ 3 ≤ r ^ 3 f`.
  have h_exponent : 100 * 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 * f := by
    grw [hr, ← pow_succ']
    exact Nat.le_mul_of_pos_right _ (NeZero.pos f)
  have h_power : b ^ (400 * 𝔰.r ^ 2) ≤ (b ^ (3 * 𝔰.r ^ 3 * f) * b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 := by
    simp only [inv_pow, fieldLe, ← pow_mul, ← pow_add] -- clears the negative power
    exact pow_le_pow_right₀ (by linarith) (by linarith)
  rw [← ENNReal.mul_le_mul_iff_right (a := .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2) (by positivity)
    (pow_ne_top ofReal_ne_top)]
  calc .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2 * ∫⁻ y, ‖besselCut b F y - F y‖ₑ ^ 2 ∂besselQuotMeasure
      ≤ ∫⁻ y, a * w y ∂besselQuotMeasure :=
        (lintegral_const_mul_le ..).trans (lintegral_mono h_point)
    _ ≤ .ofReal (b ^ (400 * 𝔰.r ^ 2)) * card I :=
        (lintegral_const_mul _ hw.measurable).trans_le hw.bound_mul_lintegral_le
    _ ≤ .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2 * (.ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 * card I) := by
        grw [h_power, ofReal_pow (by positivity), ofReal_mul (by positivity), mul_pow, mul_assoc]

end Cut

/-- For `t` in the Bessel subgroup `besselS`, the integral of `φ (x⁻¹ s y)` over `s` in that
subgroup does not change when `y` is replaced by `t y`, as the measure on `besselGraph` is right
invariant. -/
lemma lintegral_besselGraph_mul_eq {x : 𝔰.G₁} (φ : 𝔰.G₁ → ℝ≥0∞) {t : 𝔰.G₁} (ht : t ∈ besselS)
    (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph, φ (x⁻¹ * (s.val.fst * (t * y))) ∂𝔰.besselGraphMeasure =
      ∫⁻ s : 𝔰.besselGraph, φ (x⁻¹ * (s.val.fst * y)) ∂𝔰.besselGraphMeasure := by
  obtain ⟨u, hu, k, rfl⟩ := exists_besselU_mul_toBesselH ht isUnit_one
  have h_mem : (u * toBesselH 𝔰 1 k, k) ∈ 𝔰.besselGraph :=
    Shape.mem_besselGraph_iff_mul_inv_mem.2 (by simpa using hu)
  simpa [mul_assoc] using lintegral_mul_right_eq_self (μ := 𝔰.besselGraphMeasure)
    (fun s ↦ φ (x⁻¹ * (s.val.fst * y))) ⟨_, h_mem⟩

/-- Let `r` be the size of the matrices of `G₁`, `n = ϱ + 1`, and `l = 2λ` a discrete series
parameter of gap `500 r ^ 3 + A`, with entries bounded by `L` and formal degree `deg`. Let
`W = besselAverage l rep x v` be the average of its coefficient `c_λ` over the Bessel subgroup 𝖴H at
a unit vector `v` and a point `x` with `besselLength x ≤ b ^ (5 n)`. Suppose that
`b ^ m * deg * ‖W‖₂ ^ 2` is at least `besselBallVolume x` (the volume of the `s` in 𝖴H with
`‖x⁻¹ s x - 1‖ ≤ 1`), that `F = c W` has `‖F‖₂ ^ 2 = card I`, and that `b ≥ 2000`,
`r + L + 1 ≤ b ^ 4`, `m ≤ 301 r ^ 2` and `3 r ^ 3 f ≤ A`. Then `F` and its cut `F♭ = besselCut b F`
have a decay majorant (`IsDecayMajorant`): a left 𝖴H-invariant function `w ≤ a < ∞` such that
`‖F y‖` and `‖F♭ y‖`, each multiplied by `max 1 (besselLength y / b ^ (6 n)) ^ (3 r ^ 3 f)`, are at
most `w y`, and `a ∫ w ≤ b ^ (400 r ^ 2) * card I`. -/
lemma exists_isDecayMajorant_besselAverage {f m : ℕ} {b : ℝ} {x : 𝔰.G₁} {v : EuclideanSpace ℂ I}
    (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) (hv : ‖v‖ = 1)
    (h_volume : besselBallVolume (ε := ε) x ≤ ENNReal.ofReal (b ^ m) *
      (ENNReal.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure))
    (hx : besselLength x ≤ b ^ (5 * 𝔰.n)) (hb_large : 2000 ≤ b)
    (hm : m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2) (hL_le : 𝔰.r + L + 1 ≤ b ^ 4)
    (hf : 3 * 𝔰.r ^ 3 * f ≤ A) {c : ℝ} {F : C(𝔰.G₁, EuclideanSpace ℂ I)}
    (hF : ∀ y : 𝔰.G₁, F y = c • besselAverage l rep x v y)
    (hc : ‖c‖ₑ ^ 2 * ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure = card I) :
    ∃ (w : 𝔰.G₁ → ℝ≥0∞) (a : ℝ≥0∞),
      IsDecayMajorant b f (FullOrCut.select F (besselCut b F)) w a := by
  -- With `φ g = (2 / ‖g‖) ^ M` and `Φ y = ∫ φ (x⁻¹ s y) ds`, the majorant is `|c| Φ`. It is bounded
  -- by `lintegral_decay_le_besselBallVolume`, and unfolding gives its integral; the volume of the
  -- ball cancels against the norm of `W`.
  obtain ⟨hb_one, hb_two⟩ : 1 ≤ b ∧ 2 ≤ b := ⟨by linarith, by linarith⟩
  let M : ℕ := 9 * 𝔰.r ^ 2
  let φ (g : 𝔰.G₁) : ℝ≥0∞ := .ofReal ((2 / ‖g.val.val‖) ^ M)
  let Φ (y : 𝔰.G₁) : ℝ≥0∞ := ∫⁻ s, φ (x⁻¹ * (s.val.fst * y)) ∂𝔰.besselGraphMeasure
  let a : ℝ≥0∞ := ‖c‖ₑ * (.ofReal (16 ^ M) * besselBallVolume (ε := ε) x)
  have h_decay (y : 𝔰.G₁) :
      .ofReal (scaledBesselLength y b ^ (3 * 𝔰.r ^ 3 * f)) * ‖F y‖ₑ ≤ ‖c‖ₑ * Φ y := by
    grw [hF, enorm_smul, mul_left_comm,
      scaledBesselLength_pow_mul_enorm_besselAverage_le h_gap hv hb_two hx hf]
  have h_bound (y : 𝔰.G₁) : Φ y ≤ .ofReal (16 ^ M) * besselBallVolume (ε := ε) x := by
    simpa only [norm_frameEquiv] using lintegral_decay_le_besselBallVolume x y
  have h_integral : a * ∫⁻ y, ‖c‖ₑ * Φ y ∂besselQuotMeasure ≤
      .ofReal (b ^ (400 * 𝔰.r ^ 2)) * card I :=
    calc _ = ‖c‖ₑ ^ 2 * (.ofReal (16 ^ M) * besselBallVolume (ε := ε) x) * ∫⁻ g, φ g := by
          rw [lintegral_const_mul' _ _ enorm_ne_top,
            lintegral_unfold_besselGraphMeasure (x := x⁻¹) φ (by fun_prop)]
          simp only [a]
          ring
      _ ≤ .ofReal (b ^ m) * (.ofReal l.formalDegree * (∫⁻ g, φ g) * .ofReal (16 ^ M)) *
            (‖c‖ₑ ^ 2 * ∫⁻ y, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure) := by
          grw [h_volume]
          exact le_of_eq (by ring)
      _ ≤ .ofReal (b ^ (400 * 𝔰.r ^ 2)) * card I := by
          grw [hc, formalDegree_mul_lintegral_decay_le h_gap hL hb_large hL_le rfl,
            ← ofReal_mul (by positivity), ← pow_add, hm]
  exact ⟨fun y ↦ ‖c‖ₑ * Φ y, a,
    { measurable := by fun_prop
      fixesLeft s hs y := congrArg (‖c‖ₑ * ·) (lintegral_besselGraph_mul_eq φ hs y)
      pow_mul_enorm_le
        | .full, y => h_decay y
        | .cut, y => (mul_le_mul_right (enorm_besselCut_le y) _).trans (h_decay y)
      le_bound y := mul_le_mul_right (h_bound y) _
      bound_ne_top := by finiteness [besselBallVolume_ne_top (ε := ε) x]
      bound_mul_lintegral_le := h_integral }⟩

/-- The Bessel function and its cut. Fix a unitary matrix that takes the form of G₁ to the diagonal
form with signs `ε` (the instance `UnitarySignFrame 𝔰 ε`). Let `l = 2λ` be a parameter for `ε` of
gap `500 r ^ 3 + A` with entries bounded by `L`. Let `c_λ = l.dsCoeffInFrame` be its discrete series
coefficient in this frame, and `deg = l.formalDegree`. Let `rep` be a continuous unitary
representation of U(κ) on ℂ^I, where κ indexes the summand X₀. Let `W = besselAverage l rep x v` be
the average of `c_λ` over the Bessel subgroup at a unit vector `v` and a point `x` with
`besselLength x ≤ b ^ (5 n)`. Assume `deg ‖W‖₂ ^ 2` is at least `b ^ (-m)` times
`besselBallVolume x`. Suppose `b ≥ 2000`, `r + L + 1 ≤ b ^ 4`, `r ≥ 100`, `f ≠ 0`, `m ≤ 301 r ^ 2`
and `3 r ^ 3 f ≤ A`. Then a real multiple `F` of `W` is fixed by convolution with `deg * c_λ`. It
also forms a cut pair with its cut `besselCut b F`. Here `IsCutPair` means Bessel functions, the
first normalised, close in L², with a decay majorant. Here `r` is the size of the matrices of G₁,
`n = ϱ + 1` with ϱ the number of hyperbolic planes, and `‖·‖₂` is the norm of L²(𝖴∖G₁), 𝖴 the Bessel
unipotent group. -/
lemma exists_isCutPair_besselAverage {m : ℕ} {b : ℝ} {x : 𝔰.G₁} {v : EuclideanSpace ℂ I}
    (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) (f : ℕ) [NeZero f]
    (h_cont : Continuous rep) (hv : ‖v‖ = 1)
    (h_volume : besselBallVolume (ε := ε) x ≤ ENNReal.ofReal (b ^ m) *
      (ENNReal.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure))
    (hx : besselLength x ≤ b ^ (5 * 𝔰.n)) (hb_large : 2000 ≤ b) (hr : 100 ≤ 𝔰.r)
    (hm : m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2) (hL_le : 𝔰.r + L + 1 ≤ b ^ 4)
    (hf : 3 * 𝔰.r ^ 3 * f ≤ A) :
    ∃ (c : ℝ) (F : C(𝔰.G₁, EuclideanSpace ℂ I)),
      (∀ y : 𝔰.G₁, F y = c • besselAverage l rep x v y) ∧
      convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair b f rep (FullOrCut.select F (besselCut b F)) := by
  set W : 𝔰.G₁ → EuclideanSpace ℂ I := besselAverage l rep x v
  set e : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  have hW : IsBesselFunction rep W := isBesselFunction_besselAverage x h_cont hv h_gap
  have h_repr : convolve W e = W := convolve_besselAverage x h_cont hv h_gap
  have hW_cont : Continuous W := by
    rw [← h_repr]
    exact hW.continuous_convolve (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  have hW_int : Integrable W besselQuotMeasure := integrable_besselAverage x h_cont hv h_gap
  -- Normalisation: `W` is not zero in L², because the ball has positive volume.
  have h_ne_zero : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≠ 0 :=
    fun h ↦ besselBallVolume_ne_zero x (by simpa [h] using h_volume)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ‖c‖ₑ ^ 2 * ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    exists_enorm_sq_mul_eq h_ne_zero
      ((lintegral_enorm_sq hW_int hW.memLp_top).trans_ne ofReal_ne_top) (card I)
  let F : C(𝔰.G₁, EuclideanSpace ℂ I) := .mk fun y ↦ c • W y
  have hF : IsBesselFunction rep F :=
    hW.smul_of_invariant hW_cont continuous_const (K := |c|) (fun _ ↦ le_rfl) fun _ _ _ ↦ rfl
  have hF_norm : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I := by
    simp [F, enorm_smul, mul_pow, lintegral_const_mul', ← hc]
  have hF_repr : convolve F e = F := by
    funext y
    calc convolve F e y = c • convolve W e y := by
          simp [F, convolve, smul_comm _ c, integral_smul]
      _ = c • W y := by rw [h_repr]
  obtain ⟨w, a, hw⟩ : ∃ (w : 𝔰.G₁ → ℝ≥0∞) (a : ℝ≥0∞),
      IsDecayMajorant b f (FullOrCut.select F (besselCut b F)) w a :=
    exists_isDecayMajorant_besselAverage h_gap hL hv h_volume hx hb_large hm hL_le hf
      (fun _ ↦ rfl) hc
  exact ⟨c, F, fun _ ↦ rfl, hF_repr,
    { isBesselFunction
        | .full => hF
        | .cut => hF.besselCut
      integrable := hW_int.smul c
      lintegral_sq_full_eq := hF_norm
      lintegral_sq_cut_le :=
        (lintegral_mono fun y ↦ pow_le_pow_left' (enorm_besselCut_le y) 2).trans_eq hF_norm
      inCut_of_ne_zero y := inCut_of_besselCut_ne_zero (by positivity)
      lintegral_sq_sub_le := hw.lintegral_sq_besselCut_sub_le (by linarith) hr
      lt_besselLength_of_ne y := lt_besselLength_of_besselCut_ne (by positivity)
      exists_majorant := ⟨w, a, hw⟩ }⟩

end New

end GrhPort2

-- New.Spanning.Bessel.SchurBound
section GrhPort3

/-!
# Schur's bound for a Bessel function and its derivatives

Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap and `c_λ` the coefficient `dsCoeff`
on `U(diag ε)` of its discrete series; the same letter stands for its pullback
`New.HCParam.dsCoeffInFrame` to `G₁` by the frame. Let `deg` be the formal degree
`New.HCParam.formalDegree`. Write `(F * k) y = ∫ k a⁻¹ • F (y a)` and `e = deg · c_λ`; as
`e a⁻¹ = deg · conj (c_λ a)`, the condition `F * e = F` says that `F` is fixed by the idempotent of
the discrete series. Such a bounded function has right derivatives of all orders, and they are
convolutions with kernels of controlled norm. Schur's bound in `L²(𝖴 ∖ G₁)` follows, `𝖴` being the
unipotent group `besselU`.

Notions from other files:
* `l : New.HCParam ε` is twice a Harish-Chandra parameter; `HasLargeGap A` bounds its gaps below.
* `p : UnitarySignFrame 𝔰 ε` is a unitary frame in which the form of `G₁` is `diag ε`.
* `frameEquiv : G₁ ≃ₜ* U(diag ε)` is conjugation by the frame.
* `Bumps ε` are the smooth compactly supported functions on `U(diag ε)`; `smear f` sends a bump `β`
  to the convolution of the continuous function `f` with `β`.
* `bumpDeriv` is the action of matrices on bumps by differentiation, `adTwist g` precomposes it with
  conjugation by `g`, and `word w` applies the action of the matrix units of the word `w`.
* `New.IsBesselFunction rep F`: `F` is bounded, measurable and transforms by a character under
  `besselU` and by `rep` under `U(κ)`.
* `𝔰.r` is the number of indices `BesselIndex` of `G₁`, and `𝔰.n` is one more than the number of
  hyperbolic planes of the shape `𝔰`.
* `RealPlace.HasSchurBound F rep B C`: `F` has right derivatives of all orders that are again Bessel
  functions, those of order `s ≤ 2 n ^ 2` satisfying Schur's `L²` bound with `B ^ (2 s) C`.
* `besselQuotMeasure` is the measure on `G₁` that represents integration over `besselU ∖ G₁`.

## Relation to the literature

Known result: Smoothness and Schur's orthogonality relations for vectors of a discrete series
representation (Harish-Chandra).
-/

namespace New

open Matrix MeasureTheory ENNReal Norms.L2Operator Fintype CStarRing Set DiscreteSeries
  InnerProductSpace

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε]

section Kernels

variable {l : HCParam ε} {A L : ℕ}

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap, `c_λ = l.dsCoeffInFrame` the
coefficient on `G₁` of its discrete series and `deg = l.formalDegree` the formal degree. Then
`deg · c_λ` is bounded and measurable. -/
lemma isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame (h_gap : l.HasLargeGap A) :
    IsBoundedMeasurable fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g := by
  refine .of_continuous ⟨_, fun g ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_dsCoeff_le_one h_gap _) (norm_nonneg _))⟩
      (isIdempotentKernel_dsCoeffInFrame h_gap).continuous

/-- For the unitary frame `p`, each matrix unit `Matrix.single i j 1` conjugated by it,
`p.matrix⁻¹ * Matrix.single i j 1 * p.matrix`, has norm one. -/
lemma norm_frame_conj_single (i j : 𝔰.BesselIndex) :
    ‖p.matrix⁻¹.val * Matrix.single i j (1 : ℂ) * p.matrix.val‖ = 1 := by
  rw [Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem p.mem_unitary),
    norm_mul_mem_unitary _ p.mem_unitary,
    norm_mem_unitary_mul _ (Unitary.star_mem p.mem_unitary)]
  simp [l2_opNorm_single]

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter with `l.HasLargeGap A` (gap `500 r³ + A`) and
entries bounded by `L`. Let `β` be a bump function whose convolution (`smear`) with `c_λ` is `c_λ`,
the generator of `U(𝔤) c_λ = l.DsModule`. Let `w` be a word of length `s` in the matrix units,
acting through `adTwist p.matrix⁻¹`. The convolution of `c_λ` with the derivative of `β` along `w`
is a vector `x` of step `s` of the filtration of `U(𝔤) c_λ`, with
`‖x‖ ≤ ((r + 1) ^ 4 (L + r + 1 + s)) ^ s`. Here `r = 𝔰.r` is the size of the matrices, and `‖x‖` is
the `L²` norm of `x` times the square root of the formal degree. -/
lemma exists_mem_filtration_smear_word (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {β : Bumps ε}
    (hβ : (smear l.dsCoeffSmooth.val) β = (l.dsGenerator : USign ε → ℂ))
    (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
    ∃ x ∈ l.dsAction.filtration ε l.dsGenerator w.length,
      ‖x‖ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ w.length ∧
      (smear l.dsCoeffSmooth.val) ((bumpDeriv.adTwist p.matrix⁻¹).word w β) =
        (x : USign ε → ℂ) := by
  -- A matrix of norm one moves step `s` of the filtration to step `s + 1` and multiplies the norm
  -- by at most `(r + 1) ^ 4 (L + r + 1 + s)`, since `L + r` bounds the lowest `K`-type.
  induction w with
  | nil => exact ⟨_, GlModule.self_mem_filtration, h_gap.norm_dsGenerator.le, hβ⟩
  | cons q w ih =>
    obtain ⟨x, x_mem, x_le, x_eq⟩ := ih
    -- Apply the conjugated matrix unit of the first letter of the word to `x`.
    let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := p.matrix⁻¹.val * .single q.1 q.2 1 * p.matrix
    obtain ⟨step_mem,
      (step_le : ‖l.dsAction M x‖ ≤ (𝔰.r + 1) ^ 4 * ((L + 𝔰.r : ℕ) + 1 + w.length) * ‖M‖ * ‖x‖)⟩ :=
      (isKHighest_dsGenerator h_gap).norm_apply_le_of_mem_filtration h_gap.isUnitaryCasimirGe
        (abs_lowestKType_le h_gap hL) x_mem M
    refine ⟨l.dsAction M x, step_mem, step_le.trans ?_, rightDeriv_smear _ _ x_eq M⟩
    rw [show ‖M‖ = 1 from norm_frame_conj_single q.1 q.2, mul_one, List.length_cons,
      pow_succ' _ w.length]
    push_cast
    grw [x_le]
    gcongr <;> linarith

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap, `c_λ = l.dsCoeffInFrame` the
coefficient on `G₁` of its discrete series and `deg = l.formalDegree` the formal degree. Then
`deg · c_λ` is idempotent under convolution on `G₁`. -/
lemma convolve_formalDegree_mul_dsCoeffInFrame_self (h_gap : l.HasLargeGap A) :
    convolve (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g)
        (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g) =
      fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g := by
  set idem : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  have idem_ker : IsIdempotentKernel idem := isIdempotentKernel_dsCoeffInFrame h_gap
  ext y
  have h_repro : ∫ a : 𝔰.G₁, idem a⁻¹ * idem (y * (a * 1)) = idem y / idem 1 * idem 1 :=
    idem_ker.integral_inv_mul_translate y 1
  rw [div_mul_cancel₀ _ idem_ker.apply_one_ne_zero] at h_repro
  simpa only [mul_one, convolve, smul_eq_mul] using h_repro

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter, `c_λ = l.dsCoeff` its coefficient on
`U(diag ε)`, `deg = l.formalDegree` the inverse of `∫ |c_λ| ^ 2`, and `β` a bump function on
`U(diag ε)`. The convolution on `G₁` of the pullbacks of `deg · c_λ` and `β` by the frame is the
pullback of `deg` times the convolution (`smear`) of `c_λ` with `β` on `U(diag ε)`. -/
lemma convolve_formalDegree_mul_dsCoeffInFrame_comp_frameEquiv (l : HCParam ε) (β : Bumps ε) :
    convolve (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g)
        (fun g : 𝔰.G₁ ↦ (β : USign ε → ℂ) (frameEquiv g)) =
      fun g : 𝔰.G₁ ↦
        (l.formalDegree : ℂ) * (smear l.dsCoeffSmooth.val) β (frameEquiv g) := by
  -- The frame carries the Haar measure of `G₁` to that of `U(diag ε)`.
  let π : 𝔰.G₁ ≃ₜ* USign ε := frameEquiv
  ext y
  calc ∫ a : 𝔰.G₁, (β : USign ε → ℂ) (π a⁻¹) • ((l.formalDegree : ℂ) * l.dsCoeff (π (y * a)))
    _ = l.formalDegree *
        ∫ a : 𝔰.G₁, (β : USign ε → ℂ) (π a)⁻¹ • l.dsCoeff (π y * π a : USign ε) := by
      simp only [← integral_const_mul, map_mul, map_inv, mul_smul_comm]
    _ = l.formalDegree * (smear l.dsCoeffSmooth.val) β (π y) := by
      simp [smear_apply, π, ← integral_comp_frameEquiv (J := 𝔰.J₁)]

omit [UnitarySignFrame 𝔰 ε] in
/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap, `c_λ` the coefficient on
`U(diag ε)` of its discrete series and `deg = l.formalDegree` the formal degree. The squared norm
of a vector `x` of `U(𝔤) c_λ = l.DsModule`, a space of smooth functions on `U(diag ε)`, is `deg`
times the integral of `|x| ^ 2`. -/
lemma HCParam.HasLargeGap.norm_sq_eq_formalDegree_mul_integral (h_gap : l.HasLargeGap A)
    (x : l.DsModule) :
    ‖x‖ ^ 2 = l.formalDegree * ∫ g : USign ε, ‖(x : USign ε → ℂ) g‖ ^ 2 := by
  have h_inner : ⟪h_gap.toL2 x, rightRegularL2 1 (h_gap.toL2 x)⟫_ℂ = l.formalDegree *
      ∫ g : USign ε, (x : USign ε → ℂ) (g * 1) * starRingEnd ℂ ((x : USign ε → ℂ) g) :=
    h_gap.inner_toL2_rightRegularL2 x x 1
  -- The norm of `U(𝔤) c_λ` is by definition that of the image in `L²`.
  show ‖h_gap.toL2 x‖ ^ 2 = _
  simpa [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using
    congrArg Complex.re h_inner

omit [DecidableEq I] in
/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap with entries bounded by `L`,
`c_λ = l.dsCoeffInFrame` the coefficient on `G₁` of its discrete series, `deg = l.formalDegree` the
formal degree, and `r = 𝔰.r` the size of the matrices of `G₁`. To each word `w` in the matrix units
belongs an integrable kernel `X w`, with `X [] = deg · c_λ` and `X [] * X w = X w`. For a word of
length `s` the number `‖X w‖₂ ^ 2 / deg` is at most `((r + 1) ^ 4 (L + r + 1 + s)) ^ (2 s)`. For
every bounded measurable `F` with `F * X [] = F` the functions `F * X w` are the right derivatives
of `F`: along a curve `γ` with `γ' t = γ t · Z`, the derivative of `F * X w` at `t` is
`∑ Z a b • (F * X ((a, b) :: w)) (γ t)`. -/
theorem exists_derivative_kernels (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) :
    ∃ X : List (𝔰.BesselIndex × 𝔰.BesselIndex) → 𝔰.G₁ → ℂ,
      (X [] = fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex), Integrable (X w)) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex), convolve (X []) (X w) = X w) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),
        (∫ g : 𝔰.G₁, ‖X w g‖ ^ 2) / l.formalDegree ≤
          ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ (2 * w.length)) ∧
      ∀ F : 𝔰.G₁ → EuclideanSpace ℂ I, IsBoundedMeasurable F → convolve F (X []) = F →
        ∀ (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) (γ : ℝ → 𝔰.G₁)
          (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * Z) t →
          HasDerivAt (convolve F (X w) ∘ γ)
            (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
              Z a b • convolve F (X ((a, b) :: w)) (γ t)) t := by
  -- A bump `β` reproduces `c_λ`. Let `bump w` be its derivative along `w`, and
  -- `X w = idem * bump w` with `idem = deg · c_λ`. Then `X w / deg` is a vector of `U(𝔤) c_λ`,
  -- whose norm is bounded letter by letter.
  let idem : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  obtain ⟨β, hβ : (smear l.dsCoeffSmooth.val) β = (l.dsGenerator : USign ε → ℂ)⟩ :=
    exists_smear_dsCoeffSmooth_eq h_gap l.dsGenerator
  have idem_int : Integrable idem := (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  have idem_bdd : IsBoundedMeasurable idem :=
    isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap
  let π : 𝔰.G₁ ≃ₜ* USign ε := frameEquiv
  let bump (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) : Bumps ε :=
    (bumpDeriv.adTwist p.matrix⁻¹).word w β
  let smearCoeff : Bumps ε →ₗ[ℂ] USign ε → ℂ := smear l.dsCoeffSmooth.val
  let X (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) (g : 𝔰.G₁) : ℂ :=
    l.formalDegree * smearCoeff (bump w) (π g)
  have bump_int (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
      Integrable ((bump w : USign ε → ℂ) ∘ π) :=
    measurePreserving_frameEquiv.integrable_comp_of_integrable (bump w).prop.integrable
  have X_eq (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
      convolve idem ((bump w : USign ε → ℂ) ∘ π) = X w :=
    convolve_formalDegree_mul_dsCoeffInFrame_comp_frameEquiv l (bump w)
  -- The generator is `dsCoeff`, whose pullback by the frame is `dsCoeffInFrame` by definition.
  have X_nil : X [] = idem := funext fun g ↦ congrArg (_ * ·) (congrFun hβ (π g))
  refine ⟨X, X_nil, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun F hF F_conv w γ Z t hZ ↦ ?_⟩
  · rw [← X_eq]
    exact integrable_convolve idem_int (bump_int w)
  · rw [X_nil, ← X_eq, ← idem_bdd.convolve_assoc idem_int (bump_int w),
      convolve_formalDegree_mul_dsCoeffInFrame_self h_gap]
  · obtain ⟨x, -, x_le, x_eq : smearCoeff (bump w) = (x : USign ε → ℂ)⟩ :=
      exists_mem_filtration_smear_word (p := p) h_gap hL hβ w
    have norm_sq : ‖x‖ ^ 2 = (∫ g : 𝔰.G₁, ‖X w g‖ ^ 2) / l.formalDegree := by
      rw [h_gap.norm_sq_eq_formalDegree_mul_integral, ← integral_comp_frameEquiv (J := 𝔰.J₁)]
      simp [X, π, x_eq, field, mul_pow, integral_const_mul]
    grw [← norm_sq, x_le, pow_mul']
  · -- `F * X w = F * bump w`; differentiate the bump and expand `Z` in matrix units.
    rw [X_nil] at F_conv
    have F_cont : Continuous (F ∘ π.invFun) := by
      simpa only [F_conv] using (hF.continuous_convolve idem_int).comp π.continuous_invFun
    have FX_eq (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
        convolve F (X w) = smear (F ∘ π.invFun) F_cont (bump w) ∘ π := by
      rw [← X_eq, ← hF.convolve_assoc idem_int (bump_int w), F_conv]
      simp [funext_iff, π, convolve, ← integral_comp_frameEquiv]
    rw [FX_eq w]
    refine .congr_deriv (hasDerivAt_smear _ _ F_cont (X := p.matrix⁻¹.val * Z * p.matrix) ?_) ?_
    · simpa [π, frameEquiv, U.conj, mul_assoc] using (hZ.const_mul p.matrix⁻¹.val).mul_const
        p.matrix.val
    · -- Conjugating by the frame twists the action; the letter `(a, b)` acts by a matrix unit.
      show smear _ F_cont (bumpDeriv.adTwist p.matrix⁻¹ Z (bump w)) (π (γ t)) = _
      rw [(bumpDeriv.adTwist p.matrix⁻¹).apply_eq_sum Z]
      simp only [FX_eq, Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply]
      rfl

end Kernels

/-- Let `l = 2λ` satisfy `l.HasLargeGap A` (gap `500 r³ + A`), with coefficient `c_λ` on `G₁` and
formal degree `deg`. Let `rep` be a unitary representation of `U(κ)` on `ℂ^I`. Let `F` be a Bessel
function for `rep`, integrable over `𝖴 ∖ G₁` (`besselQuotMeasure`) and fixed by convolution with
`deg · c_λ`. The squared norm in `L²(G₁)` of the matrix coefficient `g ↦ ∫ ⟪F y, F (y g)⟫` is
`‖F‖₂ ^ 4 / deg`, as this coefficient is `c_λ` times `‖F‖₂ ^ 2`. The integral in `y` and the norm
`‖F‖₂` are taken over `𝖴 ∖ G₁`. -/
theorem IsBesselFunction.lintegral_enorm_sq_integral_inner_translate
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A) {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F) :
    ∫⁻ g : 𝔰.G₁, ‖∫ y : 𝔰.G₁, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure‖ₑ ^ 2 =
      ENNReal.ofReal l.formalDegree⁻¹ *
        (∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) ^ 2 := by
  have h_deg : 0 < l.formalDegree := formalDegree_pos h_gap
  -- The matrix coefficient of `F` is `c_λ` times its squared norm.
  have h_coeff (g : 𝔰.G₁) : ∫ y, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure =
      l.dsCoeffInFrame g * (∫ y, ‖F y‖ ^ 2 ∂besselQuotMeasure : ℝ) := by
    have h_inner : ∫ y, ⟪F (y * 1), F (y * g)⟫_ℂ ∂besselQuotMeasure =
        l.formalDegree * l.dsCoeffInFrame (1⁻¹ * g) / l.formalDegree *
          (∫ y, ‖F y‖ ^ 2 ∂besselQuotMeasure : ℝ) :=
      hF.integral_inner_translate rfl (by simp) hF.map_unipotent_mul F_int
        (isIdempotentKernel_dsCoeffInFrame h_gap) (by simp [HCParam.dsCoeffInFrame]) F_conv 1 g
    simpa [h_deg.ne'] using h_inner
  have h_norm : ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ ^ 2 = .ofReal l.formalDegree⁻¹ := by
    have h_int : Integrable (l.dsCoeffInFrame : 𝔰.G₁ → ℂ) := (integrable_const_mul_iff
      (by simp [h_deg.ne']) _).1 (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
    rw [lintegral_enorm_sq h_int
      (IsBoundedMeasurable.of_continuous ⟨1, fun _ ↦ norm_dsCoeff_le_one h_gap _⟩).memLp_top,
      HCParam.formalDegree, inv_inv, ← integral_comp_frameEquiv (J := 𝔰.J₁)]
    -- `formalDegree` is the inverse of the integral of `‖dsCoeff‖ ^ 2`.
    rfl
  simp_rw [h_coeff, enorm_mul, mul_pow, lintegral_mul_const' _ _ (pow_ne_top enorm_ne_top)]
  rw [h_norm, lintegral_enorm_sq F_int hF.memLp_top, ← ofReal_norm,
    Complex.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Let `F` be a Bessel function on `G₁` for the unitary representation `rep` of `U(κ)`: bounded,
measurable, and transforming on the left by a character under `besselU` and by `rep` under `U(κ)`.
Its convolution with an integrable kernel `k` on `G₁` is again a Bessel function for `rep`. -/
lemma IsBesselFunction.convolve_of_integrable
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) {k : 𝔰.G₁ → ℂ} (k_int : Integrable k) :
    IsBesselFunction rep (convolve F k) := by
  -- Left translations commute with the convolution, and so does each scalar or linear map.
  refine ⟨hF.convolve_right k_int, fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · simp [convolve, mul_assoc, hF.map_unipotent_mul n hn, smul_comm (k _), integral_smul]
  · simp [convolve, mul_assoc, hF.map_unitary_mul, ← ContinuousLinearMap.integral_comp_comm,
      hF.integrable_smul k_int.comp_inv]

/-- **Schur's bound for a Bessel function.** Let `l = 2λ` be a doubled Harish-Chandra parameter with
gap `500 r ^ 3 + A` (`l.HasLargeGap A`) and entries bounded by `L`. Its coefficient is
`c_λ = l.dsCoeffInFrame` on `G₁`, and its formal degree is `deg = l.formalDegree`. Let `rep` be a
unitary representation on `ℂ^I` of `U(κ)`, the unitary group of the positive definite middle part.
Let `F` be a Bessel function for `rep`, integrable over `𝖴 ∖ G₁` and fixed by convolution with
`deg · c_λ`. Let `B ≥ (r + 1) ^ 4 (L + r + 1 + 2 n ^ 2)`. Then `F` has right derivatives `V w` along
the words `w` in the matrix units, which are again Bessel functions for `rep`. Take
`s = |w| ≤ 2 n ^ 2` and `φ` integrable on `G₁`. Then the function `g ↦ ∫ φ y • V w (g y)` has
squared norm at most `B ^ (2 s) ‖F‖₂ ^ 2 ‖φ‖₂ ^ 2 / deg` in `L²(𝖴 ∖ G₁)`, with `‖F‖₂` taken over
`𝖴 ∖ G₁`. -/
theorem IsBesselFunction.hasSchurBound_of_convolve_eq
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε} {A L : ℕ}
    (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L)
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure) (B : ℝ)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (hB : (𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ B) :
    RealPlace.HasSchurBound F rep B
      (ENNReal.ofReal l.formalDegree⁻¹ * ∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  let idem : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  -- The derivatives are the convolutions of `F` with the kernels `X w`.
  obtain ⟨X, (X_nil : X [] = idem), X_int, X_conv, X_norm, X_deriv⟩ :=
    exists_derivative_kernels (I := I) h_gap hL
  have F_conv_nil : convolve F (X []) = F := by rw [X_nil, F_conv]
  refine ⟨fun w ↦ ⟨convolve F (X w), hF.continuous_convolve (X_int w)⟩, F_conv_nil.symm,
    fun w ↦ ⟨?_, X_deriv F hF.toIsBoundedMeasurable F_conv_nil w, fun hw φ φ_int ↦ ?_⟩⟩
  · exact hF.convolve_of_integrable (X_int w)
  · have idem_conv : convolve idem (X w) = X w := by rw [← X_nil, X_conv]
    have norm_le : (∫ g, ‖X w g‖ ^ 2) / l.formalDegree ≤ B ^ (2 * w.length) :=
      calc (∫ g, ‖X w g‖ ^ 2) / l.formalDegree
        _ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ (2 * w.length) := X_norm w
        _ ≤ B ^ (2 * w.length) := by grw [← hB, ← hw]
    -- Schur orthogonality bounds the integral by the norms of `X w`, `F` and `φ`.
    calc ∫⁻ g, ‖∫ y, φ y • convolve F (X w) (g * y)‖ₑ ^ 2 ∂besselQuotMeasure
      _ = ∫⁻ y, ‖convolve (convolve F (X w)) (fun a ↦ φ a⁻¹) y‖ₑ ^ 2 ∂besselQuotMeasure := by
        simp only [convolve.eq_1 (convolve F (X w)), inv_inv]
      _ ≤ .ofReal ((∫ g, ‖X w g‖ ^ 2) / l.formalDegree) *
          (.ofReal l.formalDegree⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) * ∫⁻ y, ‖φ y‖ₑ ^ 2 :=
        hF.lintegral_sq_convolve_convolve_le rfl (by simp) hF.map_unipotent_mul F_int (X_int w)
          (isIdempotentKernel_dsCoeffInFrame h_gap) (by simp [HCParam.dsCoeffInFrame]) F_conv
          (isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap) idem_conv φ_int
      _ ≤ _ := by grw [norm_le]

end New

end GrhPort3
