module

public import GrhPort.G482_10
public import GrhPort.G526_9
public import GrhPort.G550_3
public import GrhPort.G598_10
public import GrhPort.G631_7
public import GrhPort.G441_8
public import Lib.General.NumberTheory.PadicLimitsValuation
public import GrhPort.G411_7
public import Lib.General.NumberTheory.CoefficientRings
public import GrhPort.G418_11
public import GrhPort.G469_8
public import Lib.General.Algebra.FittingIdealsAndLengths
public import GrhPort.G380_9

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.SecondMoment.SpanningTheorem
section GrhPort0

/-!
# The dimension of the target and one good translate of the Poincaré map

For admissible data `D`, the finite group `Ḡ = D.chosenGL` acts on the forms on `Y₀`, and `e₀`
projects them onto the target `D.targetForms`, the good forms, of dimension `D.targetDim`. The
source `D.SourceForm` is the space of the forms that the Poincaré map `P = D.poincare` sends to
forms on `Y₀`. This file supplies the hypotheses of the lemma on one translate,
`New.isSpread_of_second_moment`, for `P` and draws its conclusion. The spanning theorem itself,
`New.Data.enough_forms`, is deduced in `New.Reduction.ShortAndEnough`.

## Main definitions and results

* `New.Data.targetDim_le_card_mul_besselDegree_mul_mass`: the target has dimension at most
  `#Ḡ · deg · mass_r`. It is counted on the definite space `D.spaceW D.m`, where the level is free.
* `New.Data.hasAmplitudeBlocks_scaledPoincare`: the blocks of `P* s P`, once `P` is scaled
  (`New.Data.scaledPoincare`).
* `New.Data.bad_types_rare`: `e₀` is a product of two central idempotents, one for each level prime,
  and their complements have a small coefficient at `1`.
* `New.Data.isNearIsometry_e₀_comp_scaledPoincare`,
  `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`: the two hypotheses of the lemma on one
  translate.
* `New.Data.isSpread_goodPoincare`: for every space of target forms, with share `α` of the
  dimension, some translate `s e₀ P` has a preimage of dimension at most about `(1 + α) / 2` times
  the dimension of the source.

Notions from other files:
* `New.Data.filling`: the data `New.Filling` attached to `D`: the level `N`, the two level primes
  with their chosen places, and Bessel systems chosen from `New.Data.exists_besselSystem`.
* `New.Filling.besselDegree`: the product `deg` of the formal degrees at the infinite places.
* `New.mass`: the mass `mass_r` of the genus of the standard lattice of rank `r`.
* `New.Data.paramW`: twice the parameter `New.Data.targetParameter`, indexed by the basis of `Y₀`.
* `New.Data.RowIndex`: the index set of the basis of `Y₀`.

## Relation to the literature

For every space `F` of target forms, with share `α` of the dimension, some translate `s e₀ P` has
rank modulo `F` at least nearly `(1 - α) / 2` times the dimension of the source. Spanning by
Poincaré series and the link between least second moment and tight frames are known in the
literature. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen,
1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Spectral decomposition of
compactly supported Poincaré series and existence of cusp forms, 2010.
-/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ## The dimension of the target -/

section TargetDimension

/-- At every infinite place `v`, the parameter `D.paramW v` decreases along the numbering
`D.basisNumber` of the basis of `Y₀`: exactly `D.basisNumber i` of its entries exceed the entry at
`i` (`decreasingPosition` is the number of larger entries). -/
lemma decreasingPosition_paramW (v : D.Φ) (i : D.RowIndex) :
    decreasingPosition (D.paramW v) i = D.basisNumber i :=
  D.card_filter_basisNumber (q := fun j : D.RowIndex ↦ D.paramW v i < D.paramW v j) 0
    (D.basisNumber i) (by simp [paramW_lt_iff]) (by simp)

/-- The forms of principal level on the definite space `D.spaceW D.m`, where the level is free, have
dimension `#Ḡ · mass_r` times the product over the infinite places of the formal degrees of the
parameter `D.paramW v` for the definite signs. Here `Ḡ = D.chosenGL` and `mass_r = mass D.E D.r`. -/
lemma finrank_principalForms_spaceW :
    (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ) =
      Nat.card D.chosenGL * mass D.E D.r * ∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree := by
  -- These are algebraic forms of a free level, so their dimension is the class number times the
  -- dimension of the weight `(κ, e)`, which is the product of the compact formal degrees.
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  have h_free (g : Gf D.E D.RowIndex) :
      classAut (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound g
  -- the level has index `Nat.card D.chosenGL` in the maximal one, whose class sum is the mass
  have h_classes :
      classSum (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel 1 =
        (Nat.card D.chosenGL * mass D.E D.r : ℝ) := by
    rw [classSum_one_of_le levelOf_le_stdLevel, relIndex_levelOf, classSum_stdRatPoints_eq_mass,
      Subgroup.index_bot, card_rowIndex]
  calc (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ)
      = Module.finrank ℂ (levelSpace (algFormRep (n := D.RowIndex) κ e) D.chosenLevel) :=
        mod_cast (Space.algFormEquiv _ h_wt _).finrank_eq.symm
    _ = _ := by
      rw [finrank_levelSpace_smoothFormRep h_free, Nat.cast_mul, card_classes_eq_classSum h_free,
        h_classes, Module.finrank_pi, ← h_wt.prod_formalDegree]

/-- **Dimension of the target.** For admissible data `D`, the dimension `D.targetDim` of the space
of good forms on `Y₀` is at most `#Ḡ · deg · mass_r`. -/
theorem targetDim_le_card_mul_besselDegree_mul_mass :
    D.targetDim ≤ Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
  -- The target has the dimension of the good forms on `D.spaceW D.m`, which are among the forms
  -- of principal level there.
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  -- both degrees are given by Weyl's dimension formula
  have h_deg : ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
    simp [Filling.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
      Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
  calc (D.targetDim : ℝ)
      = Module.finrank ℂ (D.goodForms (D.spaceW D.m)) :=
        mod_cast D.targetDim_eq_finrank_goodForms_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
    _ ≤ Module.finrank ℂ (D.principalForms (D.spaceW D.m)) := mod_cast Submodule.finrank_le _
    _ = Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
      rw [D.finrank_principalForms_spaceW, h_deg, mul_right_comm]

end TargetDimension

/-! ## One translate of the Poincaré map -/

section Spreading

open Module Submodule Filling Fintype

/-- The map `#Ḡ · e₀ s P` from all source forms to the target forms. Here `Ḡ = D.chosenGL`, the map
`P = D.poincare` is the unscaled Poincaré map and `e₀ = D.e₀` projects onto the good forms. As `e₀`
is central, it is the translate by `s` of `#Ḡ · e₀ P`. -/
noncomputable def goodPoincare (s : D.chosenGL) : D.SourceForm →ₗ[ℂ] D.targetForms :=
  D.goodProjTranslate s ∘ₗ D.poincare

/-- The action of the finite group `Ḡ` on the forms of principal level, with the chosen places
sorted by the level prime below them. -/
noncomputable def levelRepresentation :
    Representation ℂ D.filling.ResidueGL (D.principalForms (D.spaceY 0)) :=
  .comp (D.principalRep (D.spaceY 0)) (.mk' Sigma.uncurry fun _ _ ↦ rfl)

/-- The representation `D.levelRepresentation` sends an element `s` of `D.filling.ResidueGL`, the
finite group with the chosen places sorted by the level prime below them, to the action under
`D.principalRep (D.spaceY 0)` of its uncurried form `Sigma.uncurry s`. -/
lemma levelRepresentation_apply (s : D.filling.ResidueGL) :
    D.levelRepresentation s = D.principalRep (D.spaceY 0) (Sigma.uncurry s) :=
  rfl

/-- The representation `D.levelRepresentation` is unitary. -/
lemma inner_levelRepresentation (s : D.filling.ResidueGL) (x y : D.principalForms (D.spaceY 0)) :
    inner ℂ (D.levelRepresentation s x) (D.levelRepresentation s y) = inner ℂ x y :=
  Space.inner_formRep ..

/-- The factor `(vol J · ν) ^ (-1/2)` that makes the Poincaré map almost an isometry. Here `J` is
the principal level and `ν` the covolume of its unipotent points. -/
noncomputable def poincareScale : ℝ :=
  √(MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier * D.filling.unipotentCovolume)⁻¹

/-- The scale of the Poincaré map is positive, as the principal level has positive volume. -/
lemma poincareScale_pos : 0 < D.poincareScale :=
  Real.sqrt_pos.2 (inv_pos.2
    (mul_pos (measureReal_pos_of_isLevel (K := D.chosenLevel)) D.filling.unipotentCovolume_pos))

/-- The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source
forms, whose standard inner product serves as the inner product of the source. -/
noncomputable def scaledPoincare :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.principalForms (D.spaceY 0) :=
  (D.poincareScale : ℂ) • D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap

/-- **Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map.
Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at
the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates
`i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The
sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`,
where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the
infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function
`W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same
for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent
group. -/
theorem hasAmplitudeBlocks_scaledPoincare :
    D.filling.HasAmplitudeBlocks D.levelRepresentation D.scaledPoincare := by
  have h_series :
      D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap = D.filling_fits.poincareMap := by
    rw [D.poincare_eq_poincareMap_comp]
    exact LinearMap.ext fun φ ↦
      congrArg D.filling_fits.poincareMap (D.sourceFormCoords.apply_symm_apply φ)
  rw [scaledPoincare, h_series]
  exact hasAmplitudeBlocks_smul_of_inner_eq (measureReal_pos_of_isLevel (K := D.chosenLevel))
    fun _ ⟨c, i⟩ ⟨c', i'⟩ ↦ D.filling_fits.petersson_poincare c c' i i'
      (reduceFamily_liftResidue (w := D.chosenPlace) _)

open scoped Classical in
/-- The idempotent `e_{p_i}` for the level prime `p_i = D.levelPrime i`: the sum of the
`⊗_w e_{c_w}` over the tuples `c` of allowed polynomials of degree `r` at the chosen places above
`p_i` that have a primitive member. -/
noncomputable def goodIdempotentAbove (i : Fin 2) :
    MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) :=
  ∑ c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
    tupleIdem (k := fun w : D.filling.chosenPlaces i ↦ ResField w.val) D.RowIndex c

/-- The element `e_{p_i} = D.goodIdempotentAbove i` is a central idempotent of the group algebra at
the level prime `p_i`. -/
lemma isCentralProj_goodIdempotentAbove (i : Fin 2) : IsCentralProj (D.goodIdempotentAbove i) := by
  classical
  exact isCentralProj_sum_tupleIdem

/-- The tensor product of the two idempotents `D.goodIdempotentAbove i` acts through
`D.levelRepresentation` as the projector `D.e₀` onto the good forms. -/
lemma levelRepresentation_goodIdempotentAbove_eq :
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ := by
  classical
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  -- Both coefficients are the sum over the families of the products over all chosen places.
  have h_tensor (s : D.filling.ResidueGL) : (piTensorElem D.goodIdempotentAbove).coeff s =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.filling.chosenPlaces i,
          (labelIdem D.RowIndex (c i w)).coeff (s i w) := by
    simp [goodIdempotentAbove, tupleIdem, Finset.prod_univ_sum]
  have h_proj (t : D.chosenGL) : D.e₀.coeff t =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.ChosenPlace i,
          (labelIdem D.RowIndex (c i w)).coeff (t ⟨i, w⟩) := by
    simp [e₀, goodTupleFamilies, tupleIdem, prod_sigma, Sigma.uncurry]
  simp_rw [asAlgebraHom_eq_sum]
  refine Fintype.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm _ _ fun s ↦ ?_
  rw [h_tensor, h_proj, levelRepresentation_apply]
  rfl -- the definition of `Sigma.uncurry`

/-- The share of the bad types, those that the idempotent `e_{p_i} = D.goodIdempotentAbove i` kills,
is small at the level prime `p_i = D.levelPrime i`: the coefficient of `1 - e_{p_i}` at the identity
has real part at most `b⁻⁸ / 2`, where `b = D.b` is the weight at the places `D.bPlaces`. -/
lemma re_coeff_one_sub_goodIdempotentAbove_le (i : Fin 2) :
    ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 := by
  classical
  -- The share of the bad types is at most `f ε + b⁻⁹`, with `ε = (1 + q₂ + 2 r) / p_i`.
  have h_small : D.f * ((1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i) +
      Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := D.le_of_hasLogBound
  have h_one_lt_card : 1 < card D.RowIndex := D.nat_lt_of_hasLogBound
  have h_card_lt_prime : card D.RowIndex < D.levelPrime i := D.nat_lt_of_hasLogBound
  have h_ratio_le_one : (1 + P.q₂ D.towerExp + 2 * card D.RowIndex : ℝ) / D.levelPrime i ≤ 1 :=
    D.le_of_hasLogBound
  have h_le_f : 2 * card D.RowIndex *
      (2 * (card D.RowIndex * Real.log (D.levelPrime i)) + 1) * (9 * D.logB) ≤ (D.f : ℝ) :=
    D.le_of_hasLogBound
  exact (re_coeff_one_sub_sum_tupleIdem_le (q := D.levelPrime i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl
    (card_chosenPlaces _ i) h_one_lt_card h_card_lt_prime h_ratio_le_one le_rfl h_le_f).trans
    h_small

/-- **Bad types are rare.** The two elements `e_{p_i} = D.goodIdempotentAbove i` of the group
algebras at the level primes `p_i` are central idempotents. Their tensor product
`piTensorElem D.goodIdempotentAbove` acts through `D.levelRepresentation` as the projector `D.e₀`
onto the good forms. The share of the bad types, those that `e_{p_i}` kills, is small: the
coefficient of `1 - e_{p_i}` at the identity has real part at most `b⁻⁸ / 2`, where `b = D.b`. -/
theorem bad_types_rare :
    (∀ i : Fin 2, IsCentralProj (D.goodIdempotentAbove i)) ∧
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∧
    ∀ i : Fin 2, ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 :=
  ⟨D.isCentralProj_goodIdempotentAbove, D.levelRepresentation_goodIdempotentAbove_eq,
    D.re_coeff_one_sub_goodIdempotentAbove_le⟩

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here
`‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (5 * (D.b ^ 4)⁻¹) := by
  obtain ⟨h_central, h_proj_eq, h_bad⟩ := D.bad_types_rare
  rw [← h_proj_eq]
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    D.inner_levelRepresentation
    h_central h_bad

/-- **Second moment.** For the scaled Poincaré map `P = D.scaledPoincare`, the sum over `s` in
`Ḡ = D.chosenGL` of the squared Hilbert–Schmidt norm `hilbertSchmidtNorm` of `P* s P` is at most
`1 + 9 b⁻⁴` times `D.filling.mainSecondMoment = D_X² / (deg · mass_r)`, where `D_X` is the dimension
of the source. -/
theorem sum_hilbertSchmidtNorm_scaledPoincare_sq_le [Fintype D.chosenGL] :
    ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      (1 + 9 / D.b ^ 4) * D.filling.mainSecondMoment := by
  -- The bound holds for the group with the chosen places sorted by primes; uncurry the index.
  refine le_of_eq_of_le (Eq.symm ?_)
    (D.hasAmplitudeBlocks_scaledPoincare.sum_hilbertSchmidtNorm_sq_le D.inner_levelRepresentation)
  refine Finset.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ ↦ ?_
  rw [levelRepresentation_apply]
  -- `congr` compares only the two group elements; a plain `rfl` unfolds the representation.
  congr 4

/-- The second moment with the bound for the dimension of the target: `D.targetDim` times the sum
over `s` in `D.chosenGL` of `‖L* s L‖²` is at most
`#D.chosenGL (1 + 9 / D.b ^ 4) D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré
map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is
the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source. -/
lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] :
    D.targetDim * ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) * D.filling.sourceDim ^ 2) := by
  -- The factor `deg · mass_r` in the bound for the dimension cancels the denominator of
  -- `mainSecondMoment = D_X² / (deg · mass_r)`.
  have h_deg : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have h_mass : 0 < mass D.E D.r := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        ((1 + 9 / D.b ^ 4) * D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass
        D.sum_hilbertSchmidtNorm_scaledPoincare_sq_le (by positivity) (by positivity)
    _ = _ := by
      rw [mainSecondMoment, Shape.r, card_rowIndex, Nat.card_eq_fintype_card]
      field

/-- The target is not zero, as the almost isometry `e₀ P` from the source has a range of positive
dimension. -/
lemma finrank_targetForms_ne_zero : finrank ℂ D.targetForms ≠ 0 :=
  (D.isNearIsometry_e₀_comp_scaledPoincare.finrank_range_pos D.lt_of_hasLogBound).ne'

/-- Let `s` lie in the finite group `D.chosenGL`, let `e₀ = D.e₀` be the projector onto the target
forms and let `P = D.scaledPoincare` be the scaled Poincaré map. A space `F` of target forms has the
same preimage under `e₀ s P` as under `D.goodPoincare s` read in the coordinates
`D.sourceFormCoords` of the source: the two maps differ only by nonzero factors. -/
lemma comap_scaledPoincare_eq_comap_goodPoincare (s : D.chosenGL) (F : Submodule ℂ D.targetForms) :
    F.comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) =
      (F.comap (D.goodPoincare s)).comap D.sourceFormCoords.symm.toLinearMap := by
  have h_scale : (D.poincareScale : ℂ) ≠ 0 := mod_cast D.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  ext φ
  set e := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict
  let y : D.targetForms := e (D.principalRep (D.spaceY 0) s
    (D.poincare (D.sourceFormCoords.symm φ)))
  have h_scaled : (e ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) φ =
      (D.poincareScale : ℂ) • y := by
    rw [scaledPoincare, LinearMap.comp_smul, LinearMap.comp_smul]
    rfl
  -- by definition `D.goodPoincare s` takes the value `#Ḡ • y` here
  change _ ∈ F ↔ (Nat.card D.chosenGL : ℂ) • y ∈ F
  rw [h_scaled, F.smul_mem_iff h_scale, F.smul_mem_iff h_card]

/-- **One translate.** For `s` in the finite group `Ḡ = D.chosenGL`, the map `D.goodPoincare s` is
`#Ḡ · e₀ s Π`: the unscaled Poincaré map `Π = D.poincare` from the source forms `D.SourceForm` to
the forms on `Y₀`, then the translation by `s`, then the projector `e₀ = D.e₀` onto the target
forms. These maps spread (`IsSpread`): for every space `F` of target forms, with share `α` of the
dimension of the target, the preimage of `F` under one of them has dimension at most
`(1 + α + 3 ε₀) / 2 · D_X`, where `ε₀ = b⁻² / 8`. Here `b = D.b` is the weight at the places
`D.bPlaces`, and `D_X` is the dimension of `D.SourceForm`. -/
theorem isSpread_goodPoincare : IsSpread D.goodPoincare (3 / 2 * (8 * D.b ^ 2)⁻¹) := by
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  -- The two hypotheses of the lemma on one translate, for the scaled map and `ε₀ = b⁻² / 8`.
  have h_isom : IsNearIsometry (ρ.asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) (8 * D.b ^ 2)⁻¹ :=
    D.isNearIsometry_e₀_comp_scaledPoincare.mono D.le_of_hasLogBound
  have h_moment : finrank ℂ (ρ.asAlgebraHom D.e₀).range *
      ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + (8 * D.b ^ 2)⁻¹) *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ^ 2) := by
    have h_error : 9 / D.b ^ 4 ≤ (8 * D.b ^ 2)⁻¹ := D.le_of_hasLogBound
    grw [finrank_source_eq_sourceDim, ← h_error]
    exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
  -- Neither the coordinates nor the nonzero factors change the dimension of a preimage.
  intro F α
  obtain ⟨s, hs⟩ := isSpread_of_second_moment h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm (by positivity) h_isom h_moment F
  refine ⟨s, ?_⟩
  rwa [D.comap_scaledPoincare_eq_comap_goodPoincare s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs

end Spreading

end New.Data

end GrhPort0

-- New.Congruences.GaloisRepresentations.RowsFromEigensystems
section GrhPort1

/-!
# Main summand conditions on Hodge–Tate jumps and existence of main summands for Hecke eigensystems

This file passes from Hecke eigensystems of forms to the main summands (`New.Selmer.IsMainSummand`)
that enter the Selmer groups. The Hodge–Tate jumps occurring for the main summands of the descent
pairs (W_j, V_j) satisfy the numerical conditions `New.Selmer.IsMainSummandWeights`. Each such jump
is small or near `∓ w_j`, and few jumps are small. At a pair of conjugate embeddings at most
rank-many jumps are negative.

## Main definitions and results

* `New.Selmer.isMainSummandWeights_mainPair`: the single jump of a main pair obeys
  `New.Selmer.IsMainSummandWeights` in rank `1`.
* `New.Selmer.isMainSummandWeights_descentPair`: the jumps built from `New.Data.targetParameter` and
  `New.Data.liftWeight` obey `New.Selmer.IsMainSummandWeights` in rank `D.r`.
* `New.Selmer.exists_isMainSummand_of_isRepOfType`: take a representation `R` with admissible labels
  whose shifted jumps obey `New.Selmer.IsMainSummandWeights`. Assume its traces are limits of the
  values of `b`. Then it gives a representation `T` with `New.Selmer.IsMainSummand O b T`.
* `New.Selmer.exists_isMainSummand_descentPair`: a Hecke eigensystem of a good form on
  `D.spaceW D.m` gives a main summand for each descent pair of the trivial twist.

Notions from other files:
* `New.Selmer.IsMainSummandWeights D r t J`: numerical conditions on the jumps `J σ`, a multiset of
  integers for each complex embedding `σ` of the CM field `D.E`.
* `New.Selmer.IsMainSummand O z T`: `T` is like a main summand, and for every twist of the pair `O`
  by a tame character `ϑ` the normalised representation attached to a lift of the system `z` has the
  trace of `T` twisted by `ϑ⁻¹` plus a string of powers of the inverse cyclotomic character.
* `New.Selmer.IsLiftSetting O c ϑ`: the descent pair `O` fits the twist `ϑ` and the labels `c` are
  admissible.
* `New.Selmer.IsRepOfType O k J c S R`: `R` is a conjugate self-dual representation of level `S`
  (`New.Selmer.IsConjSelfDualOfLevel`) with jumps `J`, and inertia at the chosen places acts through
  the roots of the labels `c`.
* `New.Data.goodForms`, `New.Data.eigenPart`: the image of the idempotent e₀ on forms of principal
  level at the chosen places, and the forms on which the Hecke operators act by given scalars.

## Relation to the literature

The Galois representation of each eigenform in a space of theta lifts has the trace of a twisted
block, which does not depend on the twist, plus a string of powers of the inverse cyclotomic
character. This shape follows from the unramified theta correspondence. Related work: Rallis,
Langlands' functoriality and the Weil representation, 1982; Khare–Larsen–Savin, Functoriality and
the inverse Galois problem, 2008; Arias-de-Reyna–Dieulefait–Shin–Wiese, Compatible systems of
symplectic Galois representations III, 2015.
-/

namespace New.Selmer

/-! ## The jumps of descent pairs and of main pairs satisfy the conditions on a main summand -/

section RowJumps

open NumberField Multiset Data Int

variable {P : Parameters} {D : Data P}

/-- The sign `cmSign` of a complex embedding (`1` on the CM type, `-1` off it) changes under complex
conjugation. -/
@[simp]
lemma cmSign_star (σ : D.E →+* ℂ) : cmSign (E := D.E) (star σ) = -cmSign σ := by
  grind [cmSign, neg_neg, Φ_mk_eq_or_star_eq, InfinitePlace.mk_eq_iff]

/-- Let `D` be admissible data (`Data P`) over the CM field `D.E`, with rank `r = D.r`, number of
lifts `m = D.m`, `k = D.k = r + 1 - m` and `t = D.t = 5 r`. At a complex embedding `σ` of `D.E`,
over the infinite place `v`, the `q`-th jump (Hodge–Tate weight) of the `j`-th descent pair is the
integer `u = t / 2 - ε (λ_q + w_j)`. Here `t / 2` is integer division, `ε = cmSign σ` is `1` on the
CM type and `-1` off it, `λ_q = D.targetParameter v q` is the fixed parameter of the rank `r` group
and `w_j = D.liftWeight j v` is minus the weight of the character of the `j`-th lift. For
`q + 1 < k` the jump is high: `|ε u + w_j| ≤ t`. -/
lemma abs_descentPair_weight_add_liftWeight_le (j : ℕ) (σ : D.E →+* ℂ) {q : ℕ} (hq : q + 1 < D.k)
    {u : ℤ}
    (hu : u = D.t / 2 -
      cmSign σ * (D.targetParameter (InfinitePlace.mk σ) q + D.liftWeight j (InfinitePlace.mk σ))) :
    |cmSign σ * u + D.liftWeight j (InfinitePlace.mk σ)| ≤ D.t := by
  -- The left side is `|± t / 2 - targetParameter q|`, with `|targetParameter q| ≤ k / 2` and
  -- `k ≤ t`.
  have hk_le : D.k ≤ D.t := D.k_le_r.trans (Nat.le_of_add_right_le D.r_add_six_le_t)
  have hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
  rw [targetParameter_eq, ite_eq_left hq] at hu
  grind

/-- Let `D` be admissible data over the CM field `D.E`, with `r = D.r`, `m = D.m`, `k = D.k` and
`Δ = D.gap`. Let `1 ≤ j ≤ m` (`D.LiftIndex`). At a complex embedding `σ` over the infinite place
`v`, the `q`-th jump (Hodge–Tate weight) of the `j`-th descent pair is the integer
`u = t / 2 - ε (λ_q + w_j)`, with `t = D.t`, `ε = cmSign σ = ±1` (`1` on the CM type),
`λ_q = D.targetParameter v q` and `w_j = D.liftWeight j v`, minus the weight of the character of
the `j`-th lift. For `k ≤ q + 1 ≤ r` the jump is low: `Δ / 4 ≤ |u| ≤ 2 m Δ`. -/
lemma le_natAbs_descentPair_jump_and_le {j : ℕ} (hj : j ∈ D.LiftIndex) (σ : D.E →+* ℂ) {q : ℕ}
    (hq_ge : D.k ≤ q + 1) (hq_lt : q < D.r) {u : ℤ}
    (hu : u = D.t / 2 -
      cmSign σ * (D.targetParameter (InfinitePlace.mk σ) q + D.liftWeight j (InfinitePlace.mk σ))) :
    D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap := by
  -- With `i = q + 2 - k` in `[1, m]` we have `targetParameter q + w_j = (j - i + 1 / 2) Δ`, of
  -- modulus in `[Δ / 2, m Δ]`, and `t / 2 ≤ Δ / 4`.
  obtain ⟨hj_pos, hj_le⟩ : 1 ≤ j ∧ j ≤ D.m := hj
  obtain ⟨i, hi⟩ : ∃ i : ℕ, q + 2 - D.k = i := ⟨_, rfl⟩
  have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
  have ht_le : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have hi_bound : D.gap ≤ i * D.gap ∧ i * D.gap ≤ D.m * D.gap :=
    ⟨Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
  have hj_bound : D.gap ≤ j * D.gap ∧ j * D.gap ≤ D.m * D.gap :=
    ⟨Nat.le_mul_of_pos_left _ hj_pos, by gcongr⟩
  have h_apart : i * D.gap ≤ j * D.gap ∨ (j + 1) * D.gap ≤ i * D.gap :=
    (le_or_gt i j).imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _)
  rw [targetParameter_eq, ite_eq_right hq_ge.not_gt, hi, liftWeight_eq, liftWeight_eq] at hu
  rw [add_one_mul] at h_apart
  rw [mul_assoc]
  obtain hσ | hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
  all_goals
    rw [hσ] at hu
    omega

/-- Let `D` be admissible data, `1 ≤ j ≤ m = D.m` and `σ` a complex embedding of the CM field `D.E`
over the infinite place `v`. The jumps (Hodge–Tate weights) of the `j`-th descent pair at `σ` are
the `r = D.r` integers `t / 2 - ε (λ_q + w_j)`, `q < r`, where `t = D.t`, `ε = cmSign σ = ±1`,
`λ_q = D.targetParameter v q` and `w_j = D.liftWeight j v` is minus the weight of the character of
the `j`-th lift. If `2 m Δ ≤ B` and `B + t < w_j`, with `Δ = D.gap`, then exactly `m` of them have
modulus at most `B`. -/
lemma countP_low_weights_descentPair {j : ℕ} (hj : j ∈ D.LiftIndex) (σ : D.E →+* ℂ) {B : ℕ}
    (hB_ge : 2 * D.m * D.gap ≤ B) (hB_lt : B + D.t < D.liftWeight j (InfinitePlace.mk σ)) :
    countP (fun u : ℤ ↦ u.natAbs ≤ B) ((Multiset.range D.r).map fun q : ℕ ↦ (D.t / 2 -
      cmSign σ * (D.targetParameter (InfinitePlace.mk σ) q + D.liftWeight j (InfinitePlace.mk σ)) :
        ℤ)) = D.m := by
  set v : D.Φ := InfinitePlace.mk σ
  have h_iff (q : ℕ) (hq : q ∈ Multiset.range D.r) :
      (D.t / 2 - cmSign σ * (D.targetParameter v q + D.liftWeight j v) : ℤ).natAbs ≤ B ↔
        D.k ≤ q + 1 := by
    refine ⟨fun h_le ↦ le_of_not_gt fun h_lt ↦ ?_, fun h_ge ↦ ?_⟩
    · exact (lt_natAbs_of_abs_add_liftWeight_le hB_lt
      (abs_descentPair_weight_add_liftWeight_le j σ h_lt rfl)).not_ge h_le
    · exact (le_natAbs_descentPair_jump_and_le hj σ h_ge (mem_range.1 hq) rfl).2.trans hB_ge
  have h_count (N : ℕ) :
      card ((Multiset.range N).filter fun q : ℕ ↦ D.k ≤ q + 1) = N + 1 - D.k := by
    induction N with
    | zero => simpa using (Nat.sub_eq_zero_of_le D.k_pos).symm
    | succ N ih => grind [range_succ, filter_cons_of_pos, filter_cons_of_neg, card_cons]
  rw [countP_map, filter_congr h_iff, h_count, D.r_add_one, Nat.add_sub_cancel_left]

/-- Let `1 ≤ j ≤ m` (`D.LiftIndex`, `m = D.m`). At a complex embedding `σ`, over the infinite place
`v`, take as jumps (Hodge–Tate weights) the `r = D.r` integers `t / 2 - ε (λ_q + w_j)`, `q < r`, of
the `j`-th descent pair. Here `t = D.t`, `ε = cmSign σ` is `1` on the CM type and `-1` off it,
`λ_q = D.targetParameter v q` is the fixed parameter of the rank `r` group, and
`w_j = D.liftWeight j v` is minus the weight of the character of the lift. These jumps satisfy
`IsMainSummandWeights D r t`. -/
lemma isMainSummandWeights_descentPair {j : ℕ} (hj : j ∈ D.LiftIndex) :
    IsMainSummandWeights D D.r D.t fun σ : D.E →+* ℂ ↦ (Multiset.range D.r).map fun q : ℕ ↦
      D.t / 2 -
      cmSign σ * (D.targetParameter (InfinitePlace.mk σ) q + D.liftWeight j
        (InfinitePlace.mk σ)) := by
  refine
    { rank_mem := ⟨D.nat_le_of_hasLogBound, le_rfl⟩
      t_le := le_rfl
      low_or_high := ⟨j, hj.2, fun σ u hu ↦ ?_⟩
      card_small_le σ := ?_
      card_neg_le σ := ?_ }
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hu
    exact (le_or_gt D.k (q + 1)).imp (le_natAbs_descentPair_jump_and_le hj σ · (mem_range.1 hq) rfl)
      (abs_descentPair_weight_add_liftWeight_le j σ · rfl)
  · rw [countP_low_weights_descentPair hj σ D.nat_le_of_hasLogBound D.nat_lt_of_hasLogBound,
    mul_comm]
    exact Nat.mul_le_mul_right D.m D.k_le_r
  · -- the `q`-th jumps at `σ` and at its conjugate have sum `2 (t/2) ≥ 0`, so at most one is
    -- negative
    rw [InfinitePlace.mk_conjugate_eq σ, cmSign_star, Units.val_neg]
    induction D.r with
    | zero => simp
    | succ N ih => grind [range_succ, map_cons, countP_cons]

/-- Let `p` be a critical pair of the data `D`: an integer `z = p.z` and a character of `U(1)` of
weight `-c`, with `c = p.negWeight`. Let it be a main pair for `j` (`IsMainPair`): in particular
`m < z ≤ r` and `w_j + r - t ≤ c ≤ w_j`, where `m = D.m`, `r = D.r`, `t = D.t = 5 r` and
`w_j = D.liftWeight j` is minus the weight of the character of the `j`-th lift. At a complex
embedding `σ` over the infinite place `v`, with `ε = cmSign σ = ±1`, the jump (Hodge–Tate weight)
of `p` is `u = z - 1 - ε c v`. It is high: `|ε u + w_j v| ≤ t`. -/
lemma abs_mainPair_weight_add_liftWeight_le {p : D.CriticalPair} {j : ℕ} (hp : p.IsMainPair j)
    (σ : D.E →+* ℂ) {u : ℤ} (hu : u = p.z - 1 - (cmSign σ : ℤ) * p.negWeight (InfinitePlace.mk σ)) :
    |cmSign σ * u + D.liftWeight j (InfinitePlace.mk σ)| ≤ D.t := by
  obtain ⟨hz_gt : D.m < p.z, hz_le : p.z ≤ D.r⟩ := hp.z_mem
  set v : D.Φ := InfinitePlace.mk σ
  have hc_le : p.negWeight v ≤ D.liftWeight j v := hp.negWeight_le v
  have hc_ge : D.liftWeight j v + D.r ≤ p.negWeight v + D.t := hp.le_negWeight v
  have ht : D.t = 5 * D.r := rfl
  rw [abs_le]
  obtain hσ | hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
  all_goals
    rw [hσ] at hu ⊢
    omega

/-- Let `p` be a main pair for `j` (`IsMainPair`): an integer `z = p.z` and a character of `U(1)` of
weight `-c`, `c = p.negWeight`, with in particular `m < z ≤ r` and `w_j + r - t ≤ c ≤ w_j`, where
`w_j = D.liftWeight j` is minus the weight of the character of the `j`-th lift. At a complex
embedding `σ` over the infinite place `v`, take the single jump (Hodge–Tate weight)
`z - 1 - ε c v`, with `ε = cmSign σ` equal to `1` on the CM type and `-1` off it. These jumps
satisfy `IsMainSummandWeights D 1 (2 z - 1)`, the conditions on the jumps of a rank one
representation that is paired with `2 z - 1` consecutive powers of the inverse cyclotomic character:
each is low or within `t` of `-ε w_j`, few are small, and at most one at `σ` and its conjugate is
negative. -/
lemma isMainSummandWeights_mainPair {p : D.CriticalPair} {j : ℕ} (hp : p.IsMainPair j) :
    IsMainSummandWeights D 1 (2 * p.z - 1) fun σ : D.E →+* ℂ ↦
      {(p.z - 1 - cmSign σ * p.negWeight (InfinitePlace.mk σ) : ℤ)} := by
  have ht : D.t = 5 * D.r := rfl
  obtain ⟨hz_gt : D.m < p.z, hz_le : p.z ≤ D.r⟩ := hp.z_mem
  refine
    { rank_mem := ⟨le_rfl, by omega⟩
      t_le := by omega
      low_or_high :=
        ⟨j, hp.j_mem.2, fun σ u hu ↦ .inr
          (abs_mainPair_weight_add_liftWeight_le hp σ (mem_singleton.1 hu))⟩
      card_small_le σ := ?_
      card_neg_le σ := ?_ }
  · have hw_large : 2 * D.halfGap ^ 2 + D.t < D.liftWeight j (InfinitePlace.mk σ) :=
      D.nat_lt_of_hasLogBound
    have h_large : 2 * D.halfGap ^ 2 < (p.z - 1 - cmSign σ * p.negWeight (InfinitePlace.mk σ) :
      ℤ).natAbs :=
      lt_natAbs_of_abs_add_liftWeight_le hw_large (abs_mainPair_weight_add_liftWeight_le hp σ rfl)
    simp [countP_eq_zero.2, h_large]
  · -- The jumps at `σ` and at its conjugate have the sum `2 (z - 1) ≥ 0`.
    rw [InfinitePlace.mk_conjugate_eq σ, cmSign_star, Units.val_neg, ← cons_zero, ← cons_zero]
    grind [countP_cons, countP_zero]

end RowJumps

/-! ## One main summand for all twists, and main summands from eigensystems of good forms -/

section RowsExist

open Matrix Polynomial Fintype Filter Data GaloisRep AutChar LinearMap Space Subtype
  SiegelWeil Finset

variable {P : Parameters} {D : Data P}

section DescentPair

variable {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] {O : DescentPair D.E r n} {ℓ : ℕ}
  [ThePrime ℓ]

omit [DecidableEq r] in
/-- Let `r` and `n` be nonempty. Suppose that, for all `X`, the Hecke polynomial at `w` of rank `n`
with eigenvalues `s` equals `qPochhammer q t (α X) = ∏_{l < t} (1 - q ^ l α X)` times the Hecke
polynomial of rank `r` with eigenvalues `z` at `β X`, where `q` is the norm of `w`. Comparing the
linear terms gives `s 1 = β z 1 + (∑_{i < t} q ^ i) α z 0`. -/
lemma apply_one_eq_of_heckePolyEval_eq (r_pos : 0 < Fintype.card r) (n_pos : 0 < Fintype.card n)
    {w : FinPlace D.E} {s z : ℕ → ℂ} {t : ℕ} {α β : ℂ} (h_eq : ∀ X : ℂ,
      heckePolyEval n w s X = qPochhammer w.q t (α * X) * heckePolyEval r w z (β * X)) :
    s 1 = β * z 1 + (∑ i ∈ Finset.range t, (w.q : ℂ) ^ i) * α * z 0 := by
  have deriv_eq : -deriv (fun X ↦ heckePolyEval n w s X) 0 = -deriv (fun X ↦
      qPochhammer w.q t (α * X) * heckePolyEval r w z (β * X)) 0 := by rw [funext h_eq]
  simp (disch := fun_prop) only [heckePolyEval, qPochhammer, smul_eq_mul, deriv_fun_mul,
    deriv_fun_finsetProd, deriv_fun_sum, deriv_fun_pow] at deriv_eq
  simpa [← sum_mul, zero_pow_eq, n_pos, r_pos, sum_range_succ'] using deriv_eq

/-- Let `O` be a descent pair over the CM field `D.E` of the data `D`: two spaces of dimensions
`r < n`, a character `μ = O.u1Char` of `U(1)` of weight `O.weight`, and chosen places
`O.chosenPlace i`. Put `t = O.rankDiff = n - r` and assume `r - t = 2 a`. Let `c` give for each
chosen place a polynomial over its residue field, admissible for `O` and the trivial twist
(`IsLiftSetting`). Let `R` be an `r`-dimensional `ℓ`-adic Galois representation of `D.E` that is
conjugate self-dual, unramified off the places that `O` allows (empty extra level), has jumps
(Hodge–Tate weights) `J`, and whose inertia at the chosen places acts through the roots of `c`
(`IsRepOfType`). Lower the jumps at each embedding `σ` by `a - cmSign σ * O.weight v`, with `v` the
place of `σ` and `cmSign σ = ±1`, and suppose that they obey the numerical conditions
`IsMainSummandWeights`. Then `R` twisted by the avatar of `O.hasWeight.inv.toAlgebraic 0 a`, the
algebraic Hecke character `μ⁻¹(x / x̄) |x| ^ a`, is like a main summand (`IsMainSummandLike`) with
the lowered jumps and string length `t`. -/
lemma IsRepOfType.isMainSummandLike_twistByChar [PadicIso ℓ]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {J : (D.E →+* ℂ) → Multiset ℤ}
    {R : GalRep ℓ D.E r} (hR : IsRepOfType O (Fintype.card r) J c ∅ R)
    (hO : IsLiftSetting O c 1) {a : ℤ} (ha : (Fintype.card r - O.rankDiff : ℤ) = 2 * a)
    (hJ : IsMainSummandWeights D (Fintype.card r) O.rankDiff fun σ : D.E →+* ℂ ↦
      (J σ).map fun u : ℤ ↦ u - (a - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    IsMainSummandLike D O.rankDiff (fun σ : D.E →+* ℂ ↦
        (J σ).map fun u : ℤ ↦ u - (a - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)))
      (twistByChar (O.hasWeight.inv.toAlgebraic 0 a).avatar R) := by
  -- the tame part of `O.u1Char⁻¹` is trivial off the chosen places, as it is a power of `chiMLocal`
  have ψ_inv_eq_one : ∀ w : FinPlace D.E, ¬D.IsChosen w → O.tamePart⁻¹ w = 1 := by
    obtain ⟨j, -, hψ : O.tamePart = D.chiMLocal ^ (j : ℤ) * (1 : D.Twist).tamePart⟩ :=
      hO.exists_tamePart_eq_chiMLocal_zpow_mul
    aesop

  have h_weight_eq : (O.rankDiff - 1 : ℕ) + (2 * a - 0) = (card r - 1 : ℕ) := by
    grind [IsLiftSetting]
  have h_type (σ : D.E →+* ℂ) (u : ℤ) : u + -(O.hasWeight.inv.toAlgebraic 0 a).val.2.toAdd σ =
      u - (a - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
    simp [HasWeight.toAlgebraic, IsHeckeOfType.toAlgebraic, cmSign, apply_ite, sub_eq_add_neg]
    grind
  -- the twist is a representation of a type, its jumps lowered by the infinity type of the
  -- character
  have h_twist_type := hR.twist_avatar O.hasWeight.inv 0 a h_weight_eq hO ψ_inv_eq_one
  simp only [h_type] at h_twist_type
  exact h_twist_type.isMainSummandLike hO hJ

/-- Let the nonzero form `y` of the descent pair `V` of ranks `0 < r < n` lift the system `b` of
Hecke eigenvalues, and let `H` be its Hecke polynomial at a split place `w` of norm `q` away from
the places of `V` and their conjugates. Then minus the coefficient of `X ^ (n - 1)` in `H` is
`q ^ t ν / ν' * b w 1 + (∑_{i < t} q ^ i) ν`. Here `t = n - r`, `ν = V.charW.frobValue r w` and
`ν' = V.charV.frobValue n w`: for a character `χ` of `U(1)` and rank `N`, `χ.frobValue` is the value
at a uniformizer at `w` of the Hecke character `x ↦ χ(x / x̄) υ(x) ^ (-N)`, times `q ^ (N / 2)`. -/
lemma neg_coeff_eq_of_hasLiftHeckePolynomial [DecidableEq n] (r_pos : 0 < Fintype.card r)
    {V : DescentPair D.E r n} {y : V.FormV} {b : FinPlace D.E → ℕ → ℂ}
    (hy_lifts : V.HasLiftHeckePolynomial y b)
    (hy_ne : (y : Gf D.E n → WeylIndex n V.columnCount → ℂ) ≠ 0) {w : FinPlace D.E}
    (hw_split : star w ≠ w) (hw_off : w ∉ V.places.conjClosure) {H : ℂ[X]}
    (hH : HasHeckePolyAt (y : Gf D.E n → WeylIndex n V.columnCount → ℂ) w hw_split H) :
    -H.coeff (Fintype.card n - 1) =
      w.q ^ V.rankDiff * V.charW.frobValue r w / V.charV.frobValue n w * b w 1 +
        (∑ i ∈ Finset.range V.rankDiff, (w.q : ℂ) ^ i) * V.charW.frobValue r w := by

  have monic : H.IsMonicOfDegree (card n) := hH.isMonicOfDegree hy_ne
  -- `y` is spherical at `w` with Hecke eigenvalues `s j`
  obtain ⟨y_sph, s, rfl : H = heckePoly w.q (card n) s, y_hecke⟩ := hH
  obtain ⟨-, poly_s⟩ := hasHeckePolynomial_of_heckeSplit y_sph y_hecke
  obtain ⟨-, poly_lift⟩ := hy_lifts w hw_split hw_off
  set ν : ℂ := V.charW.frobValue r w
  -- `y` is nonzero, so its Hecke polynomial at `w` is that of the lift of `b`
  have hecke_eq (X : ℂ) : heckePolyEval n w s X = qPochhammer w.q V.rankDiff (ν * X) *
      heckePolyEval r w (b w) (w.q ^ V.rankDiff * ν / V.charV.frobValue n w * X) :=
    (smul_left_inj hy_ne).1 ((poly_s X).symm.trans (poly_lift X))
  have s_zero : s 0 = 1 := by simpa using ((isMonicOfDegree_iff _ _).1 monic).2
  have b_zero : b w 0 = 1 := by
    simpa [heckePolyEval, qPochhammer, zero_pow_eq, s_zero] using (hecke_eq 0).symm
  have coeff_eq : -(heckePoly w.q (card n) s).coeff (card n - 1) = s 1 := by
    simp [Nat.sub_sub_self V.rank_lt.pos]
  rw [coeff_eq, apply_one_eq_of_heckePolyEval_eq r_pos V.rank_lt.pos hecke_eq, b_zero, mul_one]

/-- The identity of traces at Frobenius elements. Let `O` be a descent pair over `D.E` of ranks
`r < n` with character `μ = O.u1Char`, let `c` be admissible labels for it and the trivial twist
(`IsLiftSetting`), and let `r - (n - r) = 2 a`. Let the descent pair `V` have character `μ ϑ`, with
`ϑ` tame, and let the eigenform `y` on `V` with Hecke polynomials `H` lift the system `b` of Hecke
eigenvalues. Then for most Frobenius elements `g = x.frob` at places `w = x.place`, minus the
coefficient of `X ^ (n - 1)` in `H w`, times `normalizingAvatar V g`, equals `θ₀(g) θ(g) b w 1`
plus the sum of the first `n - r` powers of the inverse cyclotomic character at `g`. An avatar is
the `ℓ`-adic Galois character of an algebraic Hecke character; `θ₀` and `θ` are those of
`ϑ.hasWeight.inv.toAlgebraic 0 0`, that is `ϑ⁻¹(x / x̄)`, and of `O.hasWeight.inv.toAlgebraic 0 a`,
that is `μ⁻¹(x / x̄) |x| ^ a`; `normalizingAvatar V` is the one made in the same way from the
inverse of the character `V.charW` of the space of rank `r`, with weight `-r`. Complex numbers are
carried to `ℓ`-adic ones by the isomorphism `ι.ιℓ`. -/
lemma eventually_trace_frob_eq_of_hasLiftHeckePolynomial (ι : PadicIso ℓ) [DecidableEq n]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (hO : IsLiftSetting O c 1) {a : ℤ}
    (ha : (Fintype.card r - O.rankDiff : ℤ) = 2 * a) {ϑ : D.TameChar} {V : DescentPair D.E r n}
    (hμ : V.u1Char = O.u1Char * ϑ.toAutChar) {y : V.FormV} {b : FinPlace D.E → ℕ → ℂ}
    (hy_lifts : V.HasLiftHeckePolynomial y b) {H : FinPlace D.E → ℂ[X]}
    (hy_eig : IsEigenform (y : Gf D.E n → WeylIndex n V.columnCount → ℂ) H) :
    ∀ᶠ x : FrobeniusDatum D.E in mostFrobenii D.E,
      -((normalizingAvatar V x.frob).val * ι.ιℓ ((H x.place).coeff (Fintype.card n - 1))) =
        ((ϑ.hasWeight.inv.toAlgebraic 0 0).avatar x.frob).val *
            (((O.hasWeight.inv.toAlgebraic 0 a).avatar x.frob).val * ι.ιℓ (b x.place 1)) +
          ∑ e ∈ Finset.range V.rankDiff, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x.frob ^ e := by
  classical
  have n_even : 2 ∣ card n := by grind [IsLiftSetting]
  obtain ⟨hy_ne, hH⟩ := hy_eig
  set θ₀ : AlgHeckeChar D.E := ϑ.hasWeight.inv.toAlgebraic 0 0
  set θ : AlgHeckeChar D.E := O.hasWeight.inv.toAlgebraic 0 a
  filter_upwards [eventually_mostFrobenii
      (hH.and (eventually_notMem_star_notMem ℓ (.image V.placeAt ⊤))) fun _ ↦ id,
    θ₀.eventually_avatar_frob, θ.eventually_avatar_frob] with
    x ⟨hx_eig, hx_off, hx_star_off, hℓ⟩ avatar_θ₀ avatar_θ
  obtain ⟨hw_split, hx_poly⟩ := hx_eig x.prime_q
  have hw_off : x.place ∉ V.places.conjClosure := by aesop
  -- the values of `θ₀` and `θ` at the place multiply to `q ^ (n - r) / ν'`, where `ν'` is the
  -- `frobValue` of `V.charV`
  have char_eq : (x.place.q : ℂ) ^ V.rankDiff / V.charV.frobValue n x.place =
      heckeCoeff θ₀.val.1 ∅ x.place * heckeCoeff θ.val.1 ∅ x.place := by
    simp [θ₀, θ, HasWeight.toAlgebraic, field, HeckeChar.atUniformizer, heckeCoeff, hμ, ← ha,
      AutChar.frobValue, zpow_sub₀, Exchange.spaceChar_rankTwist n_even, FinPlace.coe_q_eq_sq_sqrt,
      pow_sub₀, O.rank_lt.le]
    have hs : (↑√↑x.place.q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr x.place.q_pos)).ne'
    have hrd : (V.rankDiff : ℤ) = (Fintype.card n : ℤ) - (Fintype.card r : ℤ) :=
      Nat.cast_sub V.rank_lt.le
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_sub₀ hs]
    congr 1
    push_cast
    omega
  have ν_ne : V.charW.frobValue r x.place ≠ 0 := by
    have hs : (√x.place.q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr x.place.q_pos)).ne'
    unfold AutChar.frobValue HeckeChar.atUniformizer
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ hs)
  have normalised_eq : (V.charW.frobValue r x.place)⁻¹ * -(H x.place).coeff (card n - 1) =
      heckeCoeff θ₀.val.1 ∅ x.place * heckeCoeff θ.val.1 ∅ x.place * b x.place 1 +
        ∑ e ∈ .range V.rankDiff, (x.place.q : ℂ) ^ e := by
    rw [neg_coeff_eq_of_hasLiftHeckePolynomial hO.odd.1.pos hy_lifts hy_ne hw_split hw_off hx_poly,
      ← char_eq]
    field
  rw [avatar_θ₀, avatar_θ, cyclotomicInv_frob x hℓ,
    normalizingAvatar_eq_of_isFrob_inv x.isPlaceOver hℓ 1 (by simpa using x.isFrob_inv)]
  simpa [mul_assoc] using congrArg ι.ιℓ normalised_eq

/-- Let `O` be a descent pair of ranks `r < n`, with weight `w` and `t = n - r`. Assume that the
labels `c` are admissible for `O` and the trivial twist (`IsLiftSetting`), and that `R` is a
representation with these labels, jumps `J` and empty level (`IsRepOfType`) whose trace at each `g`
is the limit of the Hecke eigenvalues `b v 1` along most Frobenius elements tending to `g`, at
places `v`, carried to `ℓ`-adic numbers by the isomorphism `ι.ιℓ : ℂ ≃+* ℚ̄_ℓ`. Assume also that the
jumps `J σ`, lowered by `(r - t) / 2 - cmSign σ * w v` with `v` the infinite place of `σ` and
`cmSign σ` equal to `1` on the CM type and `-1` off it, obey the numerical conditions
`IsMainSummandWeights`. Then there is a `T` with `IsMainSummand O b T`: a main summand that gives
the traces of the representations attached to the lifts of `b` for all tame twists of `O`. -/
lemma exists_isMainSummand_of_isRepOfType (ι : PadicIso ℓ) [DecidableEq n]
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (hO : IsLiftSetting O c 1) (b : FinPlace D.E → ℕ → ℂ) (J : (D.E →+* ℂ) → Multiset ℤ)
    (R : GalRep ℓ D.E r) (hR : IsRepOfType O (Fintype.card r) J c ∅ R)
    (h_trace : ∀ g : Gal(Ω/D.E), Tendsto (fun x : FrobeniusDatum D.E ↦ ι.ιℓ (b x.place 1))
      (mostFrobeniiAt D.E g) (nhds (R g).val.trace))
    (hJ : IsMainSummandWeights D (Fintype.card r) O.rankDiff fun σ : D.E →+* ℂ ↦
      (J σ).map fun u : ℤ ↦ u - ((Fintype.card r - O.rankDiff) / 2 -
        cmSign σ * O.weight (NumberField.InfinitePlace.mk σ))) :
    ∃ T : GalRep ℓ D.E r, IsMainSummand O b T := by
  -- `T` is `R` twisted by the avatar of the algebraic character `θ` made from `O.u1Char⁻¹`. The
  -- identity of traces at `g` is the limit of the identities at Frobenius elements tending to `g`.
  obtain ⟨r_odd, t_odd⟩ := hO.odd
  obtain ⟨a, ha⟩ : 2 ∣ (card r - O.rankDiff : ℤ) := by grind
  rw [ha, Int.mul_ediv_cancel_left a two_ne_zero] at hJ
  let θ : AlgHeckeChar D.E := O.hasWeight.inv.toAlgebraic 0 a
  refine ⟨twistByChar θ.avatar R, ⟨_, hR.isMainSummandLike_twistByChar hO ha hJ⟩, ?_⟩
  intro ϑ V y H S hμ hy_lifts hy_eig hS g
  -- the avatar of `θ₀` is `ϑ.invAvatar`
  let θ₀ : AlgHeckeChar D.E := ϑ.hasWeight.inv.toAlgebraic 0 0
  -- `S` is attached to `H`, and `normalizingAvatar V` is continuous
  have lim_lift : Tendsto
      (fun x ↦ -((normalizingAvatar V x.frob).val * ι.ιℓ ((H x.place).coeff (card n - 1))))
      (mostFrobeniiAt D.E g)
      (nhds (-((normalizingAvatar V g).val * (S g).val.charpoly.coeff (card n - 1)))) :=
    ((tendsto_mostFrobeniiAt fun s ↦ (normalizingAvatar V s).val).mul
      (hS.tendsto_charpoly_coeff g (card n - 1))).neg
  have lim_summand : Tendsto
      (fun x ↦ (θ₀.avatar x.frob).val * ((θ.avatar x.frob).val * ι.ιℓ (b x.place 1)))
      (mostFrobeniiAt D.E g) (nhds ((θ₀.avatar g).val * ((θ.avatar g).val * (R g).val.trace))) :=
    (tendsto_mostFrobeniiAt fun s ↦ (θ₀.avatar s).val).mul
      ((tendsto_mostFrobeniiAt fun s ↦ (θ.avatar s).val).mul (h_trace g))
  let string (s : Gal(Ω/D.E)) : PadicAlgCl ℓ :=
    ∑ e ∈ .range V.rankDiff, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) s ^ e
  have lim_string : Tendsto (fun x : FrobeniusDatum D.E ↦ string x.frob) (mostFrobeniiAt D.E g)
      (nhds (string g)) := tendsto_mostFrobeniiAt string
  have trace_eq : -((normalizingAvatar V g).val * (S g).val.charpoly.coeff (card n - 1)) =
      (θ₀.avatar g).val * ((θ.avatar g).val * (R g).val.trace) + string g :=
    tendsto_nhds_unique_of_eventuallyEq lim_lift (lim_summand.add lim_string)
      ((eventually_trace_frob_eq_of_hasLiftHeckePolynomial ι hO ha hμ hy_lifts hy_eig).filter_mono
        inf_le_left)
  -- the trace of `S g` is minus the coefficient of `X ^ (n - 1)` in its characteristic polynomial
  have trace_S : (S g).val.trace = -(S g).val.charpoly.coeff (card n - 1) := by
    simp [trace_eq_neg_charpoly_nextCoeff (S g).val, nextCoeff, O.rank_lt.pos.ne']
  simpa [trace_S, TameChar.invAvatar, Units.smul_def] using trace_eq

/-- Let the weight `(d, κ)` give at each infinite place `v` of the CM field `D.E` (the type `D.Φ`) a
shape `d v` and an integer `κ v`, and suppose that its doubled Harish-Chandra parameter is
`D.paramW`, twice the target parameter `λ_q = D.targetParameter v q` in rank `r = D.r`. Put
`t = D.t`, and at a complex embedding `σ` over `v` let `ε = cmSign σ` be `1` on the CM type and
`-1` off it. Then the jumps (Hodge–Tate weights) of `(d, κ)` at `σ`, lowered by
`(r - t) / 2 + ε w` for any integer `w`, are the numbers `t / 2 - ε (λ_q + w)` for `q < r`. -/
lemma map_jumps_sub_eq_map_targetParameter {d : D.Φ → ℕ → ℕ} {κ : D.Φ → ℤ}
    (hκ : IsHCParam d κ D.paramW) (σ : D.E →+* ℂ) (w : ℤ) :
    (jumps (d, κ) D.r σ).map (fun u : ℤ ↦ u - ((D.r - D.t) / 2 + cmSign σ * w)) =
      (Multiset.range D.r).map fun q : ℕ ↦
        (D.t / 2 - cmSign σ * (D.targetParameter (NumberField.InfinitePlace.mk σ) q + w) : ℤ) := by
  rw [jumps, Multiset.map_map]
  refine Multiset.map_congr rfl fun q hq ↦ ?_
  set v : D.Φ := NumberField.InfinitePlace.mk σ
  have h_param : 2 * D.targetParameter v q =
      2 * (κ v + ∑ h ∈ Finset.Ioo q D.r, (d v h : ℤ)) + D.r - 1 - 2 * q := by
    have h_entry := hκ.eq_hcParameter v (D.rowIndexOfNumber q)
    simp only [card_rowIndex, hcParameter, diagramWeight_apply, Nat.cast_sum] at h_entry
    grind [Data.rowIndexOfNumber, paramW, decreasingPosition_paramW, Multiset.mem_range]
  simp only [Function.comp_apply, cmSign, Nat.cast_sum, apply_ite Units.val, Units.val_neg,
    Units.val_one]
  grind [Data.t, D.r_odd]

/-- A nonzero function with Hecke polynomial `Q w` at every split place `w` off the chosen places
and their conjugates is an eigenform for the system `Q`. -/
theorem _root_.New.Data.isEigenform_of_hasHeckePolyAt [DecidableEq n] (D : Data P) {M : Type}
    {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]}
    (h_eig : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w), HasHeckePolyAt f w hw.isSplit (Q w)) :
    IsEigenform f Q := by
  classical
  -- Almost every `w` has `w` and `star w` off `chosenPlace`; if its norm is prime it is also split.
  refine ⟨hf, (eventually_notMem_star_notMem 1 (Finset.image D.chosenPlace ⊤)).mono ?_⟩
  exact fun w h_off h_prime ↦ ⟨_, h_eig w ⟨isSplit_of_q_prime h_prime, by simp_all⟩⟩

end DescentPair

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let the Hecke eigenvalues `p (w, i)` occur in a nonzero good form on `D.spaceW D.m`: a form of
principal level at the chosen places, in the image of the idempotent `D.e₀`. Let `O` be the `j`-th
descent pair of the trivial twist, `1 ≤ j ≤ m = D.m`: its two spaces have dimensions `r = D.r` and
`r + t`, `t = D.t`, and its character has weight `-D.liftWeight j`. Then some `r`-dimensional
`ℓ`-adic Galois representation `T` of `D.E` has `IsMainSummand O` for `p`. -/
theorem exists_isMainSummand_descentPair {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ)
    {p : FinPlace D.E × ℕ → ℂ}
    (h_ne_bot : D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) p ≠ ⊥) (j : D.LiftIndex) :
    ∃ T : GalRep ℓ D.E D.RowIndex,
      IsMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ p (w, i))
        T := by
  classical
  -- A nonzero good form `z` with system `p` is not killed by the idempotent of some good tuple `c`.
  -- Its algebraic form `L z` is an eigenform with labels `c`; `exists_isMainSummand_of_isRepOfType`
  -- makes the main summand out of the attached representation.
  set W : Space D.E D.RowIndex (D.signsW D.m) := D.spaceW D.m
  obtain ⟨z, ⟨hz_good, hz_eig⟩, hz_ne : z ≠ 0⟩ := (Submodule.ne_bot_iff _).1 h_ne_bot
  obtain ⟨d, κ, hκ : IsHCParam d κ D.paramW⟩ :=
    Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  -- `L` sends a form on `W` to its algebraic form of weight `(d, κ)`, a function on `Gf`
  let L : W.Form (typeKernel D.paramW _) →ₗ[ℂ] Gf D.E D.RowIndex → WeylIndex D.RowIndex d → ℂ :=
    (AlgForm D.RowIndex d κ).subtype ∘ₗ (W.toAlgForm hκ).toLinearMap
  have L_equiv (g : Gf D.E D.RowIndex) (y : W.Form (typeKernel D.paramW _)) :
      L (W.formRep _ g y) = rightRegular ℂ _ _ g (L y) :=
    congrArg Subtype.val (toAlgForm_formRep hκ g y)
  -- the action of the product of the finite groups at the chosen places
  let π : Representation ℂ D.chosenGL (D.principalForms W) := D.principalRep W
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair .one j
  -- `e₀` fixes `z` and is the sum of the `tupleIdem c` over the good tuples `c`
  have h_fixed : π.asAlgebraHom D.e₀ z = z := (D.isCentralProj_e₀.1.map _).mem_range_iff.1 hz_good
  obtain ⟨c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X], hc_good, hcz_ne⟩ :
      ∃ c ∈ D.goodTupleFamilies, π.asAlgebraHom (tupleIdem D.RowIndex c) z ≠ 0 :=
    D.goodTupleFamilies.exists_ne_zero_of_sum_ne_zero (by simpa [e₀] using h_fixed.trans_ne hz_ne)
  have h_setting : IsLiftSetting O c 1 := isLiftSetting_descentPair D 1 j hc_good
  have h_level : L z ∈ levelSpace (rightRegular ℂ (Gf D.E D.RowIndex) _) D.chosenLevel := by
    simp [← L_equiv, mem_levelSpace.1 z.property]
  have h_form : L z ∈ (stdSpace D.E D.RowIndex).forms (d, κ) := (toAlgForm _ hκ z.val).property
  have h_eig : IsEigenform (L z) fun w : FinPlace D.E ↦
      heckePoly w.q (card D.RowIndex) fun i : ℕ ↦ p (w, i) := by
    refine D.isEigenform_of_hasHeckePolyAt (by simpa [L]) fun w hw ↦
      ⟨levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) h_level,
        fun i ↦ p (w, i), rfl, fun i ↦ ?_⟩
    -- `L` commutes with the Hecke operators, and these act on `z` by the scalars `p`
    have h_scalar : heckeSplit (W.formRep _) hw.isSplit i z.val = p (w, i) • z.val := by
      rw [← D.coe_heckeOperator_apply _ hw, (D.mem_eigenPart _).1 hz_eig, Submodule.coe_smul]
    rw [← map_heckeSplit hw.isSplit i L, h_scalar, map_smul]
  obtain ⟨R : GalRep ℓ D.E D.RowIndex, hR⟩ :=
    (sphericalCompat_std Classical.ofNonempty h_form h_eig).1
  -- at a chosen place, `GL_r(O_w)` acts on `L z` through `π`: a parahoric type with one block
  have h_type (i : O.ChosenIndex) : HasParahoricType (L z) (O.isConjApart_chosenPlace.star_ne i i)
      (.refl D.RowIndex) 0 1 (1 : Fin 0 → MulChar (ResField (O.chosenPlace i)) ℂ)
      fun x ↦ L (π (Pi.mulSingle i x) z) := by
    refine ⟨by simp, fun k x hk hx ↦ ?_⟩
    obtain rfl : reduceGL k = x := Units.ext hx
    -- on `z`, the lift of the reduction of `k` that defines `π` acts as `k` itself
    have h_lift := apply_liftResidue_eq z _ (reduceFamily_ofSplitPlace (w := D.chosenPlace) i k)
    simpa [-GeneralLinearGroup.val_det_apply] using!
      ((congrArg L h_lift).trans (L_equiv _ z.val)).symm
  refine exists_isMainSummand_of_isRepOfType ι h_setting _ (jumps (d, κ) (card D.RowIndex)) R ?_
    (fun g ↦ ?_) ?_
  · -- the level is maximal off the chosen places and their conjugates; at the chosen place `i`
    -- the idempotent of the label `c i` does not kill `z`, or else `tupleIdem c` would
    have L_inj : Function.Injective (L.domRestrict (D.principalForms W)) := fun _ ↦ by simp [L]
    have h_label (i : O.ChosenIndex) : HasProductLabel (L z)
        (O.isConjApart_chosenPlace.star_ne i i) (faithfulChar (ResField (O.chosenPlace i)))
        (card D.RowIndex)
        ((c i).scaleRoots (charName (faithfulChar (ResField (O.chosenPlace i))) 1).val) 1 _ :=
      HasParahoricType.hasProductLabel _ L_inj
        (fun h_zero ↦ hcz_ne (piTensorElem_apply_eq_zero i h_zero)) (h_type i) nofun nofun
    convert isRepOfType_of_hasProductLabel h_setting h_form h_eig hR
      (fun v _ hv ↦ levelSpace_anti (maxCompactAt_le_levelOf hv) h_level) h_label
    simp
  · -- the trace and the first Hecke eigenvalue are minus the coefficients of `X ^ (r - 1)`
    have h_trace : (R g).val.trace = -(R g).val.charpoly.coeff (D.r - 1) := by
      rw [trace_eq_neg_charpoly_coeff, card_rowIndex]
    have h_hecke (w : FinPlace D.E) :
        p (w, 1) = -(heckePoly w.q (card D.RowIndex) fun i : ℕ ↦ p (w, i)).coeff (D.r - 1) := by
      rw [card_rowIndex]
      simp [Nat.sub_sub_self D.r_odd.pos]
    simpa only [h_trace, h_hecke, map_neg, id_eq] using
      (hR.tendsto_charpoly_coeff g (D.r - 1)).neg
  · -- the shifted jumps are those of `isMainSummandWeights_descentPair`
    have h_weight (v : D.Φ) : O.weight v = -D.liftWeight j v := rfl
    have h_rankDiff : O.rankDiff = D.t := by simp [DescentPair.rankDiff]
    simpa only [card_rowIndex, h_rankDiff, h_weight, mul_neg, sub_neg_eq_add,
      map_jumps_sub_eq_map_targetParameter hκ] using isMainSummandWeights_descentPair j.property

end RowsExist

end New.Selmer

end GrhPort1

-- Lib.General.NumberTheory.LargeResidueField
section GrhPort2

/-!
# Coefficient rings with a large residue field

Adjoining the roots of unity of order `ℓ ^ k - 1` to a finite extension of `ℚ_ℓ` multiplies the
degree by at most `k` and gives a residue field with at least `ℓ ^ k - 1` elements. The extension is
unramified, but this is not needed: the ramification index is at most the degree, which grows
linearly in `k`, while `ℓ ^ k` grows faster.

* `New.Selmer.frequently_lt_card_residueField`: beyond every coefficient ring there is one whose
  residue field is large compared with the ramification index.

Notions from other files:
* `New.CoeffRing ℓ`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, ordered
  by inclusion;
* `New.ThePrime ℓ`: the class saying that `ℓ` is prime.
-/

namespace New.Selmer

open IsDiscreteValuationRing IsLocalRing IntermediateField Module Polynomial

variable {ℓ : ℕ} [ThePrime ℓ]

/-- An element `x` of `ℚ̄_ℓ` of norm less than `1` and of degree `d` over `ℚ_ℓ` satisfies
`‖x‖ ^ d ≤ ‖ℓ‖`. -/
lemma norm_pow_natDegree_minpoly_le {x : PadicAlgCl ℓ} (hx : ‖x‖ < 1) :
    ‖x‖ ^ (minpoly ℚ_[ℓ] x).natDegree ≤ ‖(ℓ : PadicAlgCl ℓ)‖ := by
  -- `‖x‖ ^ d` is the norm of the constant coefficient, an element of `ℚ_ℓ` of norm less than `1`.
  have h_pos : (minpoly ℚ_[ℓ] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
  have h_coeff : ‖x‖ ^ (minpoly ℚ_[ℓ] x).natDegree = ‖(minpoly ℚ_[ℓ] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) h_pos]
  have h_lt : ‖(minpoly ℚ_[ℓ] x).coeff 0‖ < (ℓ : ℝ) ^ (0 : ℤ) := by
    simpa [← h_coeff] using pow_lt_one₀ (norm_nonneg x) hx h_pos
  rw [h_coeff, ← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends]
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ 0).1 h_lt

/-- If a coefficient ring `O`, the ring of integers of a finite Galois extension of `ℚ_ℓ`, is
contained in a finite extension `K` of `ℚ_ℓ`, then its ramification index, the valuation of `ℓ`
in `O`, is at most the degree of `K`. -/
lemma addVal_ell_le_finrank (O : CoeffRing ℓ) (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] (hK : ∀ x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)), x ∈ K) :
    addVal O (ℓ : ↑O) ≤ finrank ℚ_[ℓ] K := by
  -- For a uniformiser `ϖ` of degree `d`, `ℓ` divides `ϖ ^ d`.
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  let d : ℕ := (minpoly ℚ_[ℓ] ϖ.1).natDegree
  have h_norm : ‖(ϖ : PadicAlgCl ℓ)‖ < 1 :=
    (O.norm_le_one ϖ).lt_of_ne (mt (O.isUnit_iff_norm_eq_one ϖ).2 hϖ.not_isUnit)
  have h_dvd : (ℓ : ↑O) ∣ ϖ ^ d := by
    simpa [O.dvd_iff_norm_le] using norm_pow_natDegree_minpoly_le h_norm
  have h_deg : d ≤ finrank ℚ_[ℓ] K := by
    simpa only [d, K.minpoly_eq] using minpoly.natDegree_le (A := ℚ_[ℓ]) (⟨ϖ.1, hK _ ϖ.2⟩ : K)
  calc addVal O (ℓ : ↑O) ≤ addVal O (ϖ ^ d) := addVal_le_iff_dvd.2 h_dvd
    _ = d := hϖ.addVal_pow _
    _ ≤ finrank ℚ_[ℓ] K := Nat.cast_le.2 h_deg

/-- An element `ζ` of `ℚ̄_ℓ` with `ζ ^ (ℓ ^ k - 1) = 1`, where `k ≠ 0`, has degree at most `k` over
`ℚ_ℓ`. -/
lemma natDegree_minpoly_le_of_pow_eq_one {k : ℕ} [NeZero k] {ζ : PadicAlgCl ℓ}
    (hζ : ζ ^ (ℓ ^ k - 1) = 1) : (minpoly ℚ_[ℓ] ζ).natDegree ≤ k := by
  -- The conjugates of `ζ` are among the `ζ ^ ℓ ^ j`, which depend only on `j` modulo `k`.
  have h_frob : ζ ^ ℓ ^ k = ζ := by
    rw [← Nat.sub_add_cancel (Nat.one_le_pow k ℓ (NeZero.pos ℓ)), pow_succ, hζ, one_mul]
  have h_iter (q : ℕ) : ζ ^ (ℓ ^ k) ^ q = ζ := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ, pow_mul, ih, h_frob]
  have h_roots : (minpoly ℚ_[ℓ] ζ).rootSet (PadicAlgCl ℓ) ⊆
      Set.range fun j : Fin k ↦ ζ ^ ℓ ^ j.1 := by
    intro y hy
    obtain ⟨σ, rfl⟩ : ∃ σ : Gp ℓ, σ ζ = y := minpoly.exists_algEquiv_of_root'
      (Algebra.IsAlgebraic.isAlgebraic ζ) (aeval_eq_zero_of_mem_rootSet hy)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, σ ζ = ζ ^ ℓ ^ j := exists_apply_eq_pow not_dvd_pow_sub_one hζ σ
    refine ⟨⟨j % k, Nat.mod_lt j (NeZero.pos k)⟩, ?_⟩
    calc ζ ^ ℓ ^ (j % k) = (ζ ^ (ℓ ^ k) ^ (j / k)) ^ ℓ ^ (j % k) := by rw [h_iter]
      _ = ζ ^ ℓ ^ j := by rw [← pow_mul ℓ, ← pow_mul, ← pow_add, Nat.div_add_mod]
      _ = σ ζ := hj.symm
  calc (minpoly ℚ_[ℓ] ζ).natDegree = ((minpoly ℚ_[ℓ] ζ).rootSet (PadicAlgCl ℓ)).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
          card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable _ ζ) (IsAlgClosed.splits _)]
    _ ≤ (Set.range fun j : Fin k ↦ ζ ^ ℓ ^ j.1).ncard := Set.ncard_le_ncard h_roots
    _ ≤ k := by simpa [Nat.card_coe_set_eq] using Finite.card_range_le fun j : Fin k ↦ ζ ^ ℓ ^ j.1

/-- If a coefficient ring `O`, the ring of integers of a finite Galois extension of `ℚ_ℓ`, holds a
primitive `m`-th root of unity `ζ` of `ℚ̄_ℓ` and `m` is prime to `ℓ`, then the residue field of
`O` has at least `m` elements. -/
lemma le_card_residueField_of_isPrimitiveRoot {O : CoeffRing ℓ} {m : ℕ} (hm : ¬ℓ ∣ m) {ζ : ↑O}
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl ℓ) m) : m ≤ Nat.card (ResidueField O) := by
  -- The residue of `ζ` has order `m`: if `ζ ^ j ≠ 1`, then `ζ ^ j - 1` divides the unit `m`.
  have : Finite (ResidueField O) := Ring.HasFiniteQuotients.finiteQuotient (not_a_field O)
  have h_norm_m : ‖((m : ↑O) : PadicAlgCl ℓ)‖ = 1 := by
    push_cast
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  have hζ_pow : ζ ^ m = 1 := Subtype.ext hζ.pow_eq_one
  have h_prim : IsPrimitiveRoot (residue O ζ) m := by
    refine ⟨by rw [← map_pow, hζ_pow, map_one], fun j hj ↦ hζ.dvd_of_pow_eq_one j ?_⟩
    by_contra h_ne
    have h_dvd : ζ ^ j - 1 ∣ (m : ↑O) :=
      sub_one_dvd_natCast_of_pow_eq_one (by rw [pow_right_comm, hζ_pow, one_pow])
        fun h ↦ h_ne (congrArg Subtype.val h)
    have h_isUnit : IsUnit (ζ ^ j - 1) :=
      isUnit_of_dvd_unit h_dvd ((O.isUnit_iff_norm_eq_one _).2 h_norm_m)
    exact (h_isUnit.map (residue O)).ne_zero (by simp [hj])
  exact h_prim.eq_orderOf.le.trans orderOf_le_card

variable (ℓ) in
/-- For every natural number `a` there is a positive `k` with `a k + 1 < ℓ ^ k - 1`. -/
lemma exists_mul_add_one_lt_pow_sub_one (a : ℕ) : ∃ k : ℕ, 0 < k ∧ a * k + 1 < ℓ ^ k - 1 := by
  let j : ℕ := 2 * a + 1
  -- The exponent `2 j` works, as `(j + 1) ^ 2 ≤ ℓ ^ (2 j)`.
  refine ⟨j * 2, by positivity, Nat.lt_sub_of_add_lt ?_⟩
  calc a * (j * 2) + 1 + 1 < (j + 1) ^ 2 := by grind
    _ ≤ (ℓ ^ j) ^ 2 := Nat.pow_le_pow_left (Nat.lt_pow_self (Fact.out : ℓ.Prime).one_lt) 2
    _ = ℓ ^ (j * 2) := (pow_mul ℓ j 2).symm

variable (ℓ) in
/-- For every natural number `c` and every coefficient ring, that is, the ring of integers of a
finite Galois extension of `ℚ_ℓ`, there is a coefficient ring containing it whose residue field has
more than `c · e + 1` elements, where `e`, the valuation of `ℓ`, is the ramification index of the
containing ring. -/
lemma frequently_lt_card_residueField (c : ℕ) :
    ∃ᶠ O : CoeffRing ℓ in Filter.atTop,
      c * addVal O (ℓ : ↑O) + 1 < Nat.card (ResidueField O) := by
  -- Adjoin to the field `K₀`, of degree `d`, a primitive root of unity of order `ℓ ^ k - 1`, where
  -- `c d k + 2 < ℓ ^ k`.
  refine Filter.frequently_atTop.2 ?_
  rintro ⟨_, K₀, rfl⟩
  let d : ℕ := finrank ℚ_[ℓ] K₀
  obtain ⟨k, hk_pos, hk⟩ : ∃ k : ℕ, 0 < k ∧ c * (d * k) + 1 < ℓ ^ k - 1 := by
    simpa only [← mul_assoc] using exists_mul_add_one_lt_pow_sub_one ℓ (c * d)
  have : NeZero k := ⟨hk_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) (ℓ ^ k - 1)
  have hζ_int : IsIntegral ℚ_[ℓ] ζ := Algebra.IsIntegral.isIntegral ζ
  have : IsCyclotomicExtension {ℓ ^ k - 1} ℚ_[ℓ] ℚ_[ℓ]⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[ℓ]

  have : FiniteDimensional ℚ_[ℓ] ℚ_[ℓ]⟮ζ⟯ := adjoin.finiteDimensional hζ_int
  have : IsGalois ℚ_[ℓ] ℚ_[ℓ]⟮ζ⟯ := IsCyclotomicExtension.isGalois {ℓ ^ k - 1} _ _
  let K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := ⟨K₀.1 ⊔ ℚ_[ℓ]⟮ζ⟯⟩
  obtain ⟨O, hO⟩ : ∃ O : CoeffRing ℓ, ∀ x : PadicAlgCl ℓ,
      x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) ↔ ‖x‖ ≤ 1 ∧ x ∈ K.1 :=
    ⟨⟨_, K, rfl⟩, fun x ↦ Iff.rfl⟩
  have hζ_mem : ζ ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) := (hO ζ).2
    ⟨(hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one.le,
      (le_sup_right : ℚ_[ℓ]⟮ζ⟯ ≤ K.1) (mem_adjoin_simple_self _ ζ)⟩
  have h_deg : finrank ℚ_[ℓ] K ≤ d * k :=
    (finrank_sup_le _ _).trans <| Nat.mul_le_mul_left d <|
      (adjoin.finrank hζ_int).trans_le (natDegree_minpoly_le_of_pow_eq_one hζ.pow_eq_one)
  refine ⟨O, ?_, ?_⟩
  · rintro x ⟨hx_norm, hx_mem⟩
    exact (hO x).2 ⟨hx_norm, (le_sup_left : K₀.1 ≤ K.1) hx_mem⟩
  have h_addVal : addVal O (ℓ : ↑O) ≤ (d * k : ℕ) :=
    (addVal_ell_le_finrank O K.1 fun x hx ↦ ((hO x).1 hx).2).trans (Nat.cast_le.2 h_deg)
  calc c * addVal O (ℓ : ↑O) + 1 ≤ c * (d * k : ℕ) + 1 := by gcongr
    _ < (ℓ ^ k - 1 : ℕ) := by exact_mod_cast hk
    _ ≤ Nat.card (ResidueField O) := Nat.cast_le.2 <|
      le_card_residueField_of_isPrimitiveRoot not_dvd_pow_sub_one (ζ := ⟨ζ, hζ_mem⟩) hζ

end New.Selmer

end GrhPort2

-- Lib.General.NumberTheory.GaussValuation
section GrhPort3

/-!
# The Gauss valuation of a polynomial over the ring of integers of ℚ̄_ℓ

The function `New.ellVal` agrees with the valuation `v` only on integral elements of `ℚ̄_ℓ`, so
almost everything is stated over their ring `ℤ̄_ℓ`. The first sections collect the rules of `v`
there and show that monic polynomials split, that every nonnegative rational number is the valuation
of some element, and that the residue field is algebraically closed. For a rational number `ρ ≥ 0`,
called the radius, and `g = ∑ y_i Y ^ i` put `v_ρ(g) = min_i (v(y_i) + ρ i)`.

* `New.Selmer.gaussVal`, `New.Selmer.gaussVal_le_eval`: `v(g(y)) ≥ v_ρ(g)` if `v(y) ≥ ρ`.
* `New.Selmer.exists_forall_ellVal_eval_eq_gaussVal`: for finitely many polynomials equality holds
  at one such point.
* `New.Selmer.gaussVal_mul`, `New.Selmer.gaussVal_eq_add_sum_roots`: `v_ρ` is additive on products,
  and it is given by `v₀(g)` and the valuations of the integral roots.
* `New.Selmer.exists_one_add_pow_eq`: a solution of `(1 + x') ^ j = 1 + x` of large valuation.
* `New.Selmer.le_ellVal_geom_sum`, `New.Selmer.ellVal_pow_sub_one_le`: bounds for the valuations of
  geometric sums of elements near `1` and of `ζ ^ j - 1` for roots of unity `ζ` of `ℓ`-power order.

Notions from other files:
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements, and `x.1` is `x` as an element of `ℚ̄_ℓ`.
* `New.ThePrime ℓ`: `ℓ` is prime.

## Relation to the literature

Known result: Gauss norms and Gauss's lemma for polynomials over the integral elements of ℚ̄_ℓ.
Source: Bosch, Güntzer, Remmert, Non-Archimedean Analysis.
-/

noncomputable section

namespace New.Selmer

open Polynomial Finset IsLocalRing

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {ι : Type*} {ρ ρ' : ℚ≥0}

/-! ### The valuation on integral elements -/

lemma norm_coe_le_one (x : intQpBar ℓ) : ‖x.1‖ ≤ 1 := x.2

lemma ellVal_eq_top_iff {x : PadicAlgCl ℓ} : ellVal x = ⊤ ↔ x = 0 := by
  simp [ellVal]

lemma ellVal_zero : ellVal (0 : PadicAlgCl ℓ) = ⊤ := ellVal_eq_top_iff.2 rfl

lemma ellVal_congr_norm {x y : PadicAlgCl ℓ} (h_norm : ‖x‖ = ‖y‖) : ellVal x = ellVal y :=
  le_antisymm (ellVal_le_ellVal h_norm.ge) (ellVal_le_ellVal h_norm.le)

/-- The valuation `v = ellVal` is additive on products of elements of `ℤ̄_ℓ = intQpBar ℓ`. (Outside
this ring it is cut off at `0` and is not additive.) -/
lemma ellVal_val_mul (x y : intQpBar ℓ) : ellVal (x * y).1 = ellVal x.1 + ellVal y.1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal_zero]
  obtain rfl | hy := eq_or_ne y 0
  · simp [ellVal_zero]
  have h_nonneg (z : intQpBar ℓ) : 0 ≤ -Real.logb ℓ ‖z.1‖ := neg_nonneg.2 <| Real.logb_nonpos
    (mod_cast (Fact.out : ℓ.Prime).one_lt) (norm_nonneg z.1) (norm_coe_le_one z)
  simp [ellVal, hx, hy, Real.logb_mul, add_comm, ENNReal.ofReal_add (h_nonneg x) (h_nonneg y)]

/-- The ultrametric inequality for `v = ellVal` on the integral elements `ℤ̄_ℓ = intQpBar ℓ`:
`min(v(x), v(y)) ≤ v(x + y)`. -/
lemma min_ellVal_le_ellVal_add (x y : intQpBar ℓ) :
    min (ellVal x.1) (ellVal y.1) ≤ ellVal (x + y).1 := by
  obtain h | h := le_total (ellVal x.1) (ellVal y.1)
  · have h_dvd : x ∣ x + y := dvd_add dvd_rfl (dvd_iff_ellVal_le.2 h)
    exact min_le_of_left_le (dvd_iff_ellVal_le.1 h_dvd)
  · have h_dvd : y ∣ x + y := dvd_add (dvd_iff_ellVal_le.2 h) dvd_rfl
    exact min_le_of_right_le (dvd_iff_ellVal_le.1 h_dvd)

/-- The valuation `v = ellVal`, with `v(ℓ) = 1`, as an additive valuation on `ℤ̄_ℓ = intQpBar ℓ`,
the ring of integral elements of `ℚ̄_ℓ`. -/
def ellAddVal : AddValuation (intQpBar ℓ) ℝ≥0∞ :=
  .of (fun x : intQpBar ℓ ↦ ellVal x.1) ellVal_zero (by simp [ellVal]) min_ellVal_le_ellVal_add
    ellVal_val_mul

lemma ellAddVal_apply (x : intQpBar ℓ) : ellAddVal x = ellVal x.1 := rfl

lemma ellVal_neg (x : intQpBar ℓ) : ellVal (-x).1 = ellVal x.1 := ellVal_congr_norm (norm_neg x.1)

lemma min_ellVal_le_ellVal_sub (x y : intQpBar ℓ) :
    min (ellVal x.1) (ellVal y.1) ≤ ellVal (x - y).1 := by
  simpa only [ellAddVal_apply] using ellAddVal.map_sub x y

/-- If two integral elements `x`, `y` of `ℚ̄_ℓ` have different valuations, then `v(x + y)` is the
smaller of these. -/
lemma ellVal_add_eq_min_of_ne {x y : intQpBar ℓ} (h_ne : ellVal x.1 ≠ ellVal y.1) :
    ellVal (x + y).1 = min (ellVal x.1) (ellVal y.1) := by
  simpa only [ellAddVal_apply] using ellAddVal.map_add_of_distinct_val h_ne

/-- If two integral elements `x`, `y` of `ℚ̄_ℓ` have different valuations, then `v(x - y)` is the
smaller of these. -/
lemma ellVal_sub_eq_min_of_ne {x y : intQpBar ℓ} (h_ne : ellVal x.1 ≠ ellVal y.1) :
    ellVal (x - y).1 = min (ellVal x.1) (ellVal y.1) := by
  rw [sub_eq_add_neg, ellVal_add_eq_min_of_ne (by rwa [ellVal_neg]), ellVal_neg]

/-- A sum of integral elements of `ℚ̄_ℓ` with valuations at least `c` has valuation at least `c`. -/
lemma le_ellVal_sum {s : Finset ι} {f : ι → intQpBar ℓ} {c : ℝ≥0∞}
    (h_le : ∀ i ∈ s, c ≤ ellVal (f i).1) : c ≤ ellVal (∑ i ∈ s, f i).1 := by
  simpa only [ellAddVal_apply] using ellAddVal.map_le_sum (f := f) h_le

lemma ellVal_eq_zero_iff_isUnit {x : intQpBar ℓ} : ellVal x.1 = 0 ↔ IsUnit x := by
  rw [isUnit_iff_dvd_one, dvd_iff_ellVal_le, ← ellAddVal_apply 1, AddValuation.map_one,
    nonpos_iff_eq_zero]

/-- The valuation `ellVal` of a product of integral elements of `ℚ̄_ℓ` is the sum of their
valuations. -/
lemma ellVal_multiset_prod (s : Multiset (intQpBar ℓ)) :
    ellVal s.prod.1 = (s.map fun x : intQpBar ℓ ↦ ellVal x.1).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ellVal_eq_zero_iff_isUnit.2 isUnit_one
  | cons x s ih =>
    rw [Multiset.prod_cons, ellVal_val_mul, ih, Multiset.map_cons, Multiset.sum_cons]

lemma ellVal_prod (s : Finset ι) (f : ι → intQpBar ℓ) :
    ellVal (∏ i ∈ s, f i).1 = ∑ i ∈ s, ellVal (f i).1 := by
  simpa using ellVal_multiset_prod (s.val.map f)

/-! ### Roots of monic polynomials -/

/-- A monic polynomial over `ℤ̄_ℓ = intQpBar ℓ` splits: its roots in `ℚ̄_ℓ` are integral over this
valuation ring, which is integrally closed. -/
lemma splits_of_monic {g : (intQpBar ℓ)[X]} (hg : g.Monic) : g.Splits := by
  have h_splits : (g.map (algebraMap (intQpBar ℓ) (PadicAlgCl ℓ))).Splits := IsAlgClosed.splits _
  refine h_splits.of_splits_map_of_injective Subtype.val_injective fun α hα ↦ ?_
  exact IsIntegrallyClosed.algebraMap_eq_of_integral
    ⟨g, hg, (eval₂_eq_eval_map _).trans (isRoot_of_mem_roots hα)⟩

/-- A monic polynomial of nonzero degree over `ℤ̄_ℓ = intQpBar ℓ` has a root in this ring. -/
lemma exists_eval_eq_zero_of_monic {g : (intQpBar ℓ)[X]} (hg : g.Monic) (h_deg : g.degree ≠ 0) :
    ∃ α : intQpBar ℓ, g.eval α = 0 :=
  (splits_of_monic hg).exists_eval_eq_zero h_deg

/-- Every nonnegative rational number `ρ` is the valuation `v = ellVal`, normalised by `v(ℓ) = 1`,
of some element `π` of `ℤ̄_ℓ = intQpBar ℓ`. -/
lemma exists_ellVal_eq (ρ : ℚ≥0) : ∃ π : intQpBar ℓ, ellVal π.1 = (ρ : ℝ≥0) := by
  -- for `ρ = a / b` take a root of `Y ^ b - ℓ ^ a`
  obtain ⟨π, hπ⟩ := exists_eval_eq_zero_of_monic
    (monic_X_pow_sub_C ((ℓ : intQpBar ℓ) ^ ρ.num) ρ.den_ne_zero)
    ((degree_X_pow_sub_C ρ.den_pos _).trans_ne (mod_cast ρ.den_ne_zero))
  have h_pow : π.1 ^ ρ.den = (ℓ : PadicAlgCl ℓ) ^ ρ.num := by
    simpa [sub_eq_zero, Subtype.ext_iff] using hπ
  have h_val : (ρ.den : ℝ≥0∞) * ellVal π.1 = ρ.num := by
    rw [← ellVal_pow, h_pow, ellVal_pow, ellVal_ell, mul_one]
  have h_den : (ρ.den : ℝ≥0∞) * (ρ : ℝ≥0) = ρ.num :=
    mod_cast congrArg (NNRat.cast : ℚ≥0 → ℝ≥0) ρ.den_mul_eq_num
  exact ⟨π, (ENNReal.mul_right_inj (by simp) (by simp)).1 (h_val.trans h_den.symm)⟩

/-- The residue field of `ℤ̄_ℓ = intQpBar ℓ`, the ring of integral elements of `ℚ̄_ℓ`, is
algebraically closed. -/
instance isAlgClosed_residueField : IsAlgClosed (ResidueField (intQpBar ℓ)) := by
  refine .of_exists_root _ fun f hf h_irred ↦ ?_
  obtain ⟨g, rfl, h_deg, hg⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective f) hf
  obtain ⟨α, hα⟩ := exists_eval_eq_zero_of_monic hg
    (h_deg.trans_ne (degree_pos_of_irreducible h_irred).ne')
  exact ⟨residue _ α, by rw [eval_map_apply, hα, map_zero]⟩

/-! ### The Gauss valuation -/

/-- The Gauss valuation `v_ρ(g)` of radius `ρ` of a polynomial `g = ∑ y_i Y ^ i` over
`ℤ̄_ℓ = intQpBar ℓ`: the least of the numbers `v(y_i) + ρ i`, where `v = ellVal`. -/
def gaussVal (ρ : ℚ≥0) (g : (intQpBar ℓ)[X]) : ℝ≥0∞ :=
  ⨅ i : ℕ, ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞)

/-- The Gauss valuation `v_ρ(g)` is at most `v(y_i) + ρ i` for each coefficient `y_i` of `g`. -/
lemma gaussVal_le_coeff (g : (intQpBar ℓ)[X]) (i : ℕ) :
    gaussVal ρ g ≤ ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞) :=
  iInf_le _ i

lemma gaussVal_mono (h_le : ρ ≤ ρ') (g : (intQpBar ℓ)[X]) : gaussVal ρ g ≤ gaussVal ρ' g :=
  iInf_mono fun i ↦ by gcongr

/-- At the points `y` with `v(y) ≥ ρ` we have `v(g(y)) ≥ v_ρ(g)`: here `v = ellVal`, and
`v_ρ = gaussVal ρ` is the Gauss valuation of radius `ρ`. -/
lemma gaussVal_le_eval (g : (intQpBar ℓ)[X]) {y : intQpBar ℓ} (hy : (ρ : ℝ≥0) ≤ ellVal y.1) :
    gaussVal ρ g ≤ ellVal (g.eval y).1 := by
  rw [eval_eq_sum_range]
  refine le_ellVal_sum fun i _ ↦ (gaussVal_le_coeff g i).trans ?_
  grw [ellVal_val_mul, SubmonoidClass.coe_pow, ellVal_pow, mul_comm, hy]

/-- For a prime `ℓ`, a radius `ρ ≥ 0` and a polynomial `g` over the valuation ring `intQpBar ℓ` of
ℚ̄_ℓ, the Gauss valuation `gaussVal ρ g` is at most `v(g(0))`, the valuation of the constant term of
`g`. Here `gaussVal ρ g` is the least of `v(y_i) + ρ i` over the coefficients `y_i` of `g`, and
`v = ellVal` is the ℓ-adic valuation normalised by `v(ℓ) = 1`. -/
lemma gaussVal_le_eval_zero (g : (intQpBar ℓ)[X]) : gaussVal ρ g ≤ ellVal (g.eval 0).1 :=
  gaussVal_le_eval g (by simp [ellVal_zero])

/-- If the coefficient of `Y ^ d` in `g` is a unit, then the Gauss valuation `v_ρ(g) = gaussVal ρ g`
is at most `ρ d`. -/
lemma gaussVal_le_of_isUnit_coeff {g : (intQpBar ℓ)[X]} {d : ℕ} (hg : IsUnit (g.coeff d)) :
    gaussVal ρ g ≤ (ρ : ℝ≥0) * (d : ℝ≥0∞) := by
  simpa [ellVal_eq_zero_iff_isUnit.2 hg] using gaussVal_le_coeff (ρ := ρ) g d

/-- Putting `Y = π Y'`, where `π` in `ℤ̄_ℓ = intQpBar ℓ` has valuation `v(π) = ρ` (`v = ellVal`),
turns the Gauss valuation of radius `ρ` into that of radius `0`: `v₀(g(π Y')) = v_ρ(g)`. -/
lemma gaussVal_zero_comp_C_mul_X {π : intQpBar ℓ} (hπ : ellVal π.1 = (ρ : ℝ≥0))
    (g : (intQpBar ℓ)[X]) : gaussVal 0 (g.comp (C π * X)) = gaussVal ρ g := by
  refine iInf_congr fun i ↦ ?_
  rw [comp_C_mul_X_coeff, ellVal_val_mul, SubmonoidClass.coe_pow, ellVal_pow, hπ]
  simp [mul_comm]

/-- Scaling: a polynomial `g` over `ℤ̄_ℓ = intQpBar ℓ` is `c` times a polynomial `q` whose reduction
to the residue field is nonzero, and `v(c)`, where `v = ellVal`, is the Gauss valuation `v₀(g)` of
radius `0`. -/
lemma exists_eq_C_mul_map_residue_ne_zero (g : (intQpBar ℓ)[X]) :
    ∃ (c : intQpBar ℓ) (q : (intQpBar ℓ)[X]),
      g = C c * q ∧ q.map (residue (intQpBar ℓ)) ≠ 0 ∧ ellVal c.1 = gaussVal 0 g := by
  obtain rfl | hg := eq_or_ne g 0
  · exact ⟨0, 1, by simp, by simp, by simp [gaussVal, ellVal_zero]⟩
  -- take for `c` a coefficient of least valuation
  obtain ⟨k, hk, h_min⟩ :=
    g.support.exists_min_image (fun i ↦ ellVal (g.coeff i).1) (support_nonempty.2 hg)
  have h_dvd (i : ℕ) : g.coeff k ∣ g.coeff i := by
    by_cases hi : i ∈ g.support
    · exact dvd_iff_ellVal_le.2 (h_min i hi)
    · simp [notMem_support_iff.1 hi]
  obtain ⟨q, hq⟩ : C (g.coeff k) ∣ g := (C_dvd_iff_dvd_coeff (g.coeff k) g).2 h_dvd
  have h_one : q.coeff k = 1 :=
    mul_left_cancel₀ (mem_support_iff.1 hk) (by rw [← coeff_C_mul, ← hq, mul_one])
  refine ⟨g.coeff k, q, hq, support_nonempty.1 ⟨k, by simp [h_one]⟩, le_antisymm ?_ ?_⟩
  · exact le_iInf fun i ↦ (dvd_iff_ellVal_le.1 (h_dvd i)).trans le_self_add
  · simpa using gaussVal_le_coeff (ρ := 0) g k

/-- Finitely many polynomials over `ℤ̄_ℓ = intQpBar ℓ` with nonzero reductions take unit values at
one point: the reductions have finitely many roots, and the residue field is algebraically closed,
hence infinite. -/
lemma exists_forall_isUnit_eval [Finite ι] {q : ι → (intQpBar ℓ)[X]}
    (hq : ∀ i : ι, (q i).map (residue (intQpBar ℓ)) ≠ 0) :
    ∃ y : intQpBar ℓ, ∀ i : ι, IsUnit ((q i).eval y) := by
  have h_finite : (⋃ i, {z | ((q i).map (residue (intQpBar ℓ))).IsRoot z}).Finite :=
    Set.finite_iUnion fun i ↦ finite_setOfPred_isRoot (hq i)
  obtain ⟨y, hy⟩ := residue_surjective.exists.1 h_finite.exists_notMem
  refine ⟨y, fun i ↦ ?_⟩
  rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply]
  exact fun h_root ↦ hy (Set.mem_iUnion.2 ⟨i, h_root⟩)

/-- Generic points: for finitely many polynomials over `ℤ̄_ℓ = intQpBar ℓ` there is one point `y`
with `v(y) ≥ ρ` at which `v(g(y)) = v_ρ(g)` for all of them; here `v = ellVal`, and
`v_ρ = gaussVal ρ` is the Gauss valuation of radius `ρ`. -/
lemma exists_forall_ellVal_eval_eq_gaussVal [Finite ι] (ρ : ℚ≥0) (g : ι → (intQpBar ℓ)[X]) :
    ∃ y : intQpBar ℓ,
      (ρ : ℝ≥0) ≤ ellVal y.1 ∧
      ∀ i : ι, ellVal ((g i).eval y).1 = gaussVal ρ (g i) := by
  -- Put `Y = π Y'` with `v(π) = ρ`, scale each polynomial, and avoid the roots of the reductions.
  obtain ⟨π, hπ⟩ := exists_ellVal_eq (ℓ := ℓ) ρ
  have h_scale (i : ι) : ∃ (c : intQpBar ℓ) (q : (intQpBar ℓ)[X]),
      (g i).comp (C π * X) = C c * q ∧ q.map (residue (intQpBar ℓ)) ≠ 0 ∧
        ellVal c.1 = gaussVal 0 ((g i).comp (C π * X)) :=
    exists_eq_C_mul_map_residue_ne_zero _
  choose c q h_eq hq hc using h_scale
  obtain ⟨y', hy'⟩ := exists_forall_isUnit_eval hq
  refine ⟨π * y', by simp only [ellVal_val_mul, hπ, le_self_add], fun i ↦ ?_⟩
  have h_eval : (g i).eval (π * y') = c i * (q i).eval y' :=
    calc (g i).eval (π * y') = ((g i).comp (C π * X)).eval y' := by simp
      _ = c i * (q i).eval y' := by rw [h_eq, eval_mul, eval_C]
  rw [h_eval, ellVal_val_mul, ellVal_eq_zero_iff_isUnit.2 (hy' i), add_zero, hc,
    gaussVal_zero_comp_C_mul_X hπ]

lemma gaussVal_one : gaussVal ρ (1 : (intQpBar ℓ)[X]) = 0 := by
  simpa using gaussVal_le_of_isUnit_coeff (ρ := ρ) (g := (1 : (intQpBar ℓ)[X])) (d := 0) (by simp)

/-- Gauss's lemma: the Gauss valuation `v_ρ` of a product of two integral polynomials is the sum of
their Gauss valuations. Evaluate at a point that is generic for `f`, `g` and `f g`. -/
lemma gaussVal_mul (f g : (intQpBar ℓ)[X]) :
    gaussVal ρ (f * g) = gaussVal ρ f + gaussVal ρ g := by
  obtain ⟨y, -, hy⟩ := exists_forall_ellVal_eval_eq_gaussVal ρ ![f, g, f * g]
  calc gaussVal ρ (f * g) = ellVal ((f * g).eval y).1 := (hy 2).symm
    _ = ellVal (f.eval y).1 + ellVal (g.eval y).1 := by rw [eval_mul, ellVal_val_mul]
    _ = gaussVal ρ f + gaussVal ρ g := congrArg₂ (· + ·) (hy 0) (hy 1)

lemma gaussVal_prod (s : Finset ι) (g : ι → (intQpBar ℓ)[X]) :
    gaussVal ρ (∏ i ∈ s, g i) = ∑ i ∈ s, gaussVal ρ (g i) := by
  induction s using Finset.cons_induction <;> simp [gaussVal_one, gaussVal_mul, *]

/-! ### The Gauss valuation and the roots -/

/-- For one integral polynomial `f` there is an integral point `y` with `v(y) ≥ ρ` at which
`v(f(y))` is the Gauss valuation `v_ρ(f)`. -/
lemma exists_ellVal_eval_eq_gaussVal (ρ : ℚ≥0) (f : (intQpBar ℓ)[X]) :
    ∃ y : intQpBar ℓ, (ρ : ℝ≥0) ≤ ellVal y.1 ∧ ellVal (f.eval y).1 = gaussVal ρ f := by
  simpa using exists_forall_ellVal_eval_eq_gaussVal ρ fun _ : Unit ↦ f

/-- For an integral element `α` the Gauss valuation of radius `ρ` of the linear polynomial `Y - α`
is `min(v(α), ρ)`, where `v = ellVal`: evaluation at `0` and the leading coefficient
give `≤`, and a generic point gives `≥`. -/
lemma gaussVal_X_sub_C (α : intQpBar ℓ) :
    gaussVal ρ (X - C α : (intQpBar ℓ)[X]) = min (ellVal α.1) (ρ : ℝ≥0) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · have h_eval : (X - C α : (intQpBar ℓ)[X]).eval 0 = -α := by simp
    rw [← ellVal_neg α, ← h_eval]
    exact gaussVal_le_eval_zero (X - C α)
  · simpa using gaussVal_le_of_isUnit_coeff (ρ := ρ) (g := X - C α) (d := 1) (by simp)
  · obtain ⟨y, hy, h_eq⟩ := exists_ellVal_eval_eq_gaussVal ρ (X - C α : (intQpBar ℓ)[X])
    calc min (ellVal α.1) (ρ : ℝ≥0) ≤ min (ellVal y.1) (ellVal α.1) :=
          (min_comm _ _).trans_le (min_le_min_right _ hy)
      _ ≤ ellVal (y - α).1 := min_ellVal_le_ellVal_sub y α
      _ = gaussVal ρ (X - C α) := by rw [← h_eq, eval_sub, eval_X, eval_C]

/-- For a prime `ℓ`, a radius `ρ ≥ 0` and a multiset `R` of integral elements (elements of the
valuation ring `intQpBar ℓ` of ℚ̄_ℓ), the Gauss valuation `gaussVal ρ` of `∏ (Y - α)` is
`∑ min(v(α), ρ)`, both over `α` in `R`. Here `v = ellVal` is the ℓ-adic valuation normalised by
`v(ℓ) = 1`, and `gaussVal ρ g` is the least of `v(y_i) + ρ i` over the coefficients `y_i` of `g`. -/
lemma gaussVal_prod_X_sub_C (R : Multiset (intQpBar ℓ)) :
    gaussVal ρ (R.map fun α : intQpBar ℓ ↦ X - C α).prod =
      (R.map fun α : intQpBar ℓ ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [gaussVal_one]
  | cons α R ih => simp [gaussVal_mul, ih, gaussVal_X_sub_C]

/-- An integral polynomial `q` without integral roots has the same valuation `ellVal` at all
integral points: if `q ≠ 0`, each root `β` in `ℚ̄_ℓ` has `‖β‖ > 1`, so `‖y - β‖ = ‖β‖` for integral
`y`. -/
lemma ellVal_eval_eq_of_roots_eq_zero {q : (intQpBar ℓ)[X]} (hq : q.roots = 0)
    (y y' : intQpBar ℓ) : ellVal (q.eval y).1 = ellVal (q.eval y').1 := by
  obtain rfl | hq₀ := eq_or_ne q 0
  · simp
  let Q : (PadicAlgCl ℓ)[X] := q.map (algebraMap (intQpBar ℓ) (PadicAlgCl ℓ))
  have h_eval (z : intQpBar ℓ) : (q.eval z).1 = Q.eval z.1 :=
    (eval_map_apply (algebraMap (intQpBar ℓ) (PadicAlgCl ℓ)) z).symm
  have h_large (β : PadicAlgCl ℓ) (hβ : β ∈ Q.roots) : 1 < ‖β‖ := by
    by_contra! h_int
    -- otherwise `β` is an integral root of `q`
    let b : intQpBar ℓ := ⟨β, h_int⟩
    have h_root : b ∈ q.roots :=
      (mem_roots hq₀).2 (Subtype.ext ((h_eval b).trans (isRoot_of_mem_roots hβ)))
    simp [hq] at h_root
  have h_sub (z : intQpBar ℓ) (β : PadicAlgCl ℓ) (hβ : β ∈ Q.roots) : ‖z.1 - β‖ = ‖β‖ := by
    have h_lt : ‖z.1‖ < ‖-β‖ := (norm_coe_le_one z).trans_lt (by simpa using h_large β hβ)
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_lt.ne,
      max_eq_right h_lt.le, norm_neg]
  have h_norm (z : intQpBar ℓ) : ‖(q.eval z).1‖ = ‖Q.leadingCoeff‖ * (Q.roots.map norm).prod :=
    calc ‖(q.eval z).1‖ = ‖Q.leadingCoeff * (Q.roots.map fun β ↦ z.1 - β).prod‖ := by
          rw [h_eval, (IsAlgClosed.splits Q).eval_eq_prod_roots]
      _ = ‖Q.leadingCoeff‖ * (Q.roots.map fun β ↦ ‖z.1 - β‖).prod := by
          simp [← normHom_apply (Multiset.prod _), map_multiset_prod]
      _ = ‖Q.leadingCoeff‖ * (Q.roots.map norm).prod := by rw [Multiset.map_congr rfl (h_sub z)]
  exact ellVal_congr_norm ((h_norm y).trans (h_norm y').symm)

/-- An integral polynomial `g` is `q ∏ (Y - α)` over its integral roots `α` with multiplicity,
where `v(q(y)) = v₀(g)` at all integral points `y`. Here `v` is the valuation `ellVal` and `v₀`
the Gauss valuation of radius `0`. -/
lemma exists_eq_mul_prod_roots (g : (intQpBar ℓ)[X]) :
    ∃ q : (intQpBar ℓ)[X],
      g = q * (g.roots.map fun α : intQpBar ℓ ↦ X - C α).prod ∧
      ∀ y : intQpBar ℓ, ellVal (q.eval y).1 = gaussVal 0 g := by
  obtain ⟨q, h_eq, -, hq⟩ := g.exists_prod_multiset_X_sub_C_mul
  refine ⟨q, by rw [mul_comm, h_eq], fun y ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := exists_ellVal_eval_eq_gaussVal 0 q
  have h_prod : gaussVal 0 (g.roots.map fun α ↦ X - C α).prod = 0 := by
    simp [gaussVal_prod_X_sub_C, min_eq_right zero_le]
  rw [ellVal_eval_eq_of_roots_eq_zero hq y z, hz, ← h_eq, gaussVal_mul, h_prod, zero_add]

/-- The Gauss valuation `v_ρ(g)` of radius `ρ`, the least of the `v(y_i) + ρ i` for the coefficients
`y_i` of `g`, is `v₀(g) + ∑ min(v(α), ρ)`: the sum is over the integral roots `α` of `g` with
multiplicity, `v` is the valuation `ellVal` and `v₀` the Gauss valuation of radius `0`. -/
theorem gaussVal_eq_add_sum_roots (g : (intQpBar ℓ)[X]) :
    gaussVal ρ g =
      gaussVal 0 g + (g.roots.map fun α : intQpBar ℓ ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum := by
  obtain ⟨q, h_eq, hq⟩ := exists_eq_mul_prod_roots g
  obtain ⟨y, -, hy⟩ := exists_ellVal_eval_eq_gaussVal ρ q
  have h_const : gaussVal ρ q = gaussVal 0 g := hy.symm.trans (hq y)
  conv_lhs => rw [h_eq, gaussVal_mul, gaussVal_prod_X_sub_C, h_const]

/-- At an integral point `y` an integral polynomial `g` has `v(g(y)) = v₀(g) + ∑ v(y - α)`, the sum
over the integral roots `α` of `g` with multiplicity; `v` is the valuation `ellVal` and `v₀` the
Gauss valuation of radius `0`. -/
theorem ellVal_eval_eq_add_sum_roots (g : (intQpBar ℓ)[X]) (y : intQpBar ℓ) :
    ellVal (g.eval y).1 =
      gaussVal 0 g + (g.roots.map fun α : intQpBar ℓ ↦ ellVal (y - α).1).sum := by
  obtain ⟨q, h_eq, hq⟩ := exists_eq_mul_prod_roots g
  have h_eval : g.eval y = q.eval y * (g.roots.map fun α : intQpBar ℓ ↦ y - α).prod := by
    simpa [eval_multiset_prod] using congrArg (eval y) h_eq
  rw [h_eval, ellVal_val_mul, hq, ellVal_multiset_prod, Multiset.map_map, Function.comp_def]

/-! ### Powers of elements near `1`, geometric sums and roots of unity -/

/-- Let `x` be integral with `v(x) ≥ ρ`, for the valuation `v` = `ellVal`, and let `1 ≤ j ≤ m`.
Then some integral `x'` with `(1 + x') ^ j = 1 + x` has `v(x') ≥ ρ / m`: the `j` solutions have
the product `± x`. -/
lemma exists_one_add_pow_eq {m j : ℕ} (hj : j ∈ Set.Icc 1 m) {x : intQpBar ℓ}
    (hx : (ρ : ℝ≥0) ≤ ellVal x.1) :
    ∃ x' : intQpBar ℓ, (1 + x') ^ j - 1 = x ∧ (↑(ρ / m) : ℝ≥0) ≤ ellVal x'.1 := by
  obtain ⟨hj_pos, hj_le⟩ := hj
  let g : (intQpBar ℓ)[X] := (X + C 1) ^ j - C (1 + x)
  have hg : g.IsMonicOfDegree j := by
    simpa [g] using ((isMonicOfDegree_X_add_one 1).pow j).sub (q := C (1 + x)) (by simpa)
  have h_splits : g.Splits := splits_of_monic hg.monic
  have h_card : g.roots.card = j := h_splits.natDegree_eq_card_roots.symm.trans hg.natDegree_eq
  have h_prod : -x = (g.roots.map fun α ↦ -α).prod := by
    simpa [g] using h_splits.eval_eq_prod_roots_of_monic hg.monic 0
  have h_sum : ellVal x.1 = (g.roots.map fun α ↦ ellVal α.1).sum := by
    simp only [← ellVal_neg x, h_prod, ellVal_multiset_prod, Multiset.map_map, Function.comp_def,
      ellVal_neg]
  -- take a root of largest valuation
  obtain ⟨x', hx', h_max⟩ := g.roots.exists_max_image (fun α : intQpBar ℓ ↦ ellVal α.1)
    (Multiset.card_pos.1 (hj_pos.trans_eq h_card.symm))
  have h_le : (ρ : ℝ≥0) ≤ ellVal x'.1 * m :=
    calc ((ρ : ℝ≥0) : ℝ≥0∞) ≤ (g.roots.map fun α ↦ ellVal α.1).sum := hx.trans_eq h_sum
      _ ≤ j * ellVal x'.1 := by
        simpa [h_card] using Multiset.sum_map_le_sum_map _ (fun _ ↦ ellVal x'.1) h_max
      _ ≤ ellVal x'.1 * m := by grw [mul_comm, hj_le]
  refine ⟨x', ?_, ?_⟩
  · simpa [g, sub_eq_zero, sub_eq_iff_eq_add', add_comm] using isRoot_of_mem_roots hx'
  · rw [NNRat.cast_div, NNRat.cast_natCast, ENNReal.coe_div (Nat.cast_ne_zero.2 (by omega))]
    exact ENNReal.div_le_of_le_mul h_le

/-- The geometric sum of length `a b` is the geometric sum of length `a` times the geometric sum of
length `b` in `α ^ a`. -/
lemma geom_sum_range_mul {R : Type*} [CommSemiring R] (α : R) (a b : ℕ) :
    ∑ i ∈ range (a * b), α ^ i = (∑ i ∈ range a, α ^ i) * ∑ k ∈ range b, (α ^ a) ^ k := by
  induction b with
  | zero => simp
  | succ b ih => simp [sum_range_add, ih, pow_add, ← sum_mul, pow_mul, mul_add,
      sum_range_succ, mul_comm]

/-- If `v(α - 1) ≥ ρ` with `ρ ≤ 1`, where `v` is the valuation `ellVal`, then `∑_{i < ℓ ^ n} α ^ i`
has valuation at least `n ρ`: it is the product of the factors `∑_{i < ℓ} α ^ (i ℓ ^ h)` for
`h < n`, each congruent to `ℓ` modulo `α - 1`, and `v(ℓ) = 1 ≥ ρ`. -/
lemma le_ellVal_geom_sum (hρ : ρ ≤ 1) {α : intQpBar ℓ} (hα : (ρ : ℝ≥0) ≤ ellVal (α - 1).1)
    (n : ℕ) : (n : ℝ≥0∞) * (ρ : ℝ≥0) ≤ ellVal (∑ i ∈ range (ℓ ^ n), α ^ i).1 := by
  have h_factor (h : ℕ) : (ρ : ℝ≥0) ≤ ellVal (∑ i ∈ range ℓ, (α ^ ℓ ^ h) ^ i).1 := by
    set β : intQpBar ℓ := α ^ ℓ ^ h
    have h_dvd : α - 1 ∣ ∑ i ∈ range ℓ, (β ^ i - 1) :=
      dvd_sum fun i _ ↦ (sub_one_dvd_pow_sub_one α _).trans (sub_one_dvd_pow_sub_one β i)
    have hℓ : (ρ : ℝ≥0) ≤ ellVal (ℓ : intQpBar ℓ).1 := by simpa [ellVal_ell] using hρ
    rw [show ∑ i ∈ range ℓ, β ^ i = ∑ i ∈ range ℓ, (β ^ i - 1) + ℓ by simp]
    exact (le_min (hα.trans (dvd_iff_ellVal_le.1 h_dvd)) hℓ).trans (min_ellVal_le_ellVal_add _ _)
  induction n with
  | zero => simp
  | succ n ih => grw [pow_succ, geom_sum_range_mul, ellVal_val_mul, Nat.cast_succ, add_one_mul,
      ih, h_factor n]

/-- A root of unity `ζ` of order `ℓ ^ (h + 1)` has `v(ζ - 1) = 1 / φ(ℓ ^ (h + 1))`, where `φ` is
Euler's function. -/
lemma ellVal_sub_one_of_isPrimitiveRoot {h : ℕ} {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (h + 1))) :
    ellVal (ζ - 1).1 = (Nat.totient (ℓ ^ (h + 1)) : ℝ≥0∞)⁻¹ := by
  have h_norm : ‖(ζ.1 - 1) ^ Nat.totient (ℓ ^ (h + 1))‖ = ‖(ℓ : PadicAlgCl ℓ)‖ := by
    rw [norm_pow, Period.norm_zeta_sub_one_pow (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ)]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  simpa [ellVal_pow, ellVal_ell, mul_comm] using ellVal_congr_norm h_norm

/-- If `ζ` has order `ℓ ^ (h + 1)`, `j ≠ 0` and the exponent `t = padicValNat ℓ j` of `ℓ` in `j`
is at most `h`, then `v(ζ ^ j - 1) = ℓ ^ t / φ(ℓ ^ (h + 1))`; here `v = ellVal` and `φ` is
Euler's function. -/
lemma ellVal_pow_sub_one_of_isPrimitiveRoot {h j : ℕ} {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (h + 1))) (hj : j ≠ 0) (hjh : padicValNat ℓ j ≤ h) :
    ellVal (ζ ^ j - 1).1 =
      (ℓ ^ padicValNat ℓ j : ℕ) * (Nat.totient (ℓ ^ (h + 1)) : ℝ≥0∞)⁻¹ := by
  -- write `j = ℓ ^ t j'` and `h = t + k`; then `ζ ^ j` has order `ℓ ^ (k + 1)`
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨t, j', hj', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj ℓ hℓ.ne_one
  have ht : padicValNat ℓ (ℓ ^ t * j') = t := by
    simp [Nat.padicValNat_def, Nat.multiplicity_mul, hℓ.ne_zero, right_ne_zero_of_mul hj,
      multiplicity_eq_zero_of_not_dvd hj']
  rw [ht] at hjh ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjh
  have h_order : IsPrimitiveRoot ((ζ ^ ℓ ^ t) ^ j') (ℓ ^ (k + 1)) :=
    (hζ.pow (pow_pos hℓ.pos _) (by ring)).pow_of_coprime j'
      ((hℓ.coprime_iff_not_dvd.2 hj').pow_left _).symm
  have h_totient : Nat.totient (ℓ ^ (t + k + 1)) = ℓ ^ t * Nat.totient (ℓ ^ (k + 1)) := by
    simp only [Nat.totient_prime_pow_succ hℓ, pow_add ℓ t k, mul_assoc]
  rw [pow_mul, ellVal_sub_one_of_isPrimitiveRoot h_order, h_totient, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_inv_cancel_left (by simp [hℓ.ne_zero])]
  simp

/-- Let `ℓ` be a prime and `ζ` an element of the valuation ring of ℚ̄_ℓ with `ζ ^ ℓ ^ h = 1`. Let
`v = ellVal` be the valuation normalised by `v(ℓ) = 1`, which is `-log_ℓ |·|` on integral
elements. If `ρ < 1` and `v(ζ - 1) ≤ ρ / m`, then `v(ζ ^ j - 1) ≤ ρ` for every `j` with
`1 ≤ j ≤ m`. -/
lemma ellVal_pow_sub_one_le (hρ : ρ < 1) {m j h : ℕ} (hj : j ∈ Set.Icc 1 m) {ζ : intQpBar ℓ}
    (hζ : ζ ^ ℓ ^ h = 1) (hζρ : ellVal (ζ - 1).1 ≤ (↑(ρ / m) : ℝ≥0)) :
    ellVal (ζ ^ j - 1).1 ≤ (ρ : ℝ≥0) := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨hj_pos, hj_le⟩ := hj
  -- `ζ` has order `ℓ ^ k`, and `k ≠ 0` because `v(ζ - 1)` is finite
  obtain ⟨k, -, hk⟩ : ∃ k ≤ h, orderOf ζ = ℓ ^ k :=
    (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hζ)
  obtain - | k := k
  · simp [orderOf_eq_one_iff.1 (hk.trans (pow_zero ℓ)), ellVal_zero] at hζρ
  have h_order : IsPrimitiveRoot ζ (ℓ ^ (k + 1)) := by simpa [hk] using IsPrimitiveRoot.orderOf ζ
  have h_ratio : m * (Nat.totient (ℓ ^ (k + 1)) : ℝ≥0∞)⁻¹ ≤ (ρ : ℝ≥0) := by
    rw [ellVal_sub_one_of_isPrimitiveRoot h_order, NNRat.cast_div, NNRat.cast_natCast,
      ENNReal.coe_div (Nat.cast_ne_zero.2 (by omega))] at hζρ
    exact (mul_le_mul_right hζρ _).trans ENNReal.mul_div_le
  have h_lt : m < Nat.totient (ℓ ^ (k + 1)) := by
    have h_lt_one : m / (Nat.totient (ℓ ^ (k + 1)) : ℝ≥0∞) < 1 := h_ratio.trans_lt (mod_cast hρ)
    simpa [ENNReal.div_lt_iff, hℓ.ne_zero] using h_lt_one
  -- `ℓ ^ v(j) ≤ m < φ(ℓ ^ (k + 1)) ≤ ℓ ^ (k + 1)`, so `v(j) ≤ k`
  have h_pow_le : ℓ ^ padicValNat ℓ j ≤ m := (Nat.le_of_dvd hj_pos (by simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd ℓ j)).trans hj_le
  have h_pow_lt : ℓ ^ padicValNat ℓ j < ℓ ^ (k + 1) :=
    h_pow_le.trans_lt (h_lt.trans_le (Nat.totient_le _))
  have h_val_le : padicValNat ℓ j ≤ k :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hℓ.one_lt).1 h_pow_lt)
  calc ellVal (ζ ^ j - 1).1
      = (ℓ ^ padicValNat ℓ j : ℕ) * (Nat.totient (ℓ ^ (k + 1)) : ℝ≥0∞)⁻¹ :=
        ellVal_pow_sub_one_of_isPrimitiveRoot h_order (Nat.ne_zero_of_lt hj_pos) h_val_le
    _ ≤ m * (Nat.totient (ℓ ^ (k + 1)) : ℝ≥0∞)⁻¹ := by gcongr
    _ ≤ (ρ : ℝ≥0) := h_ratio

end New.Selmer

end

end GrhPort3

-- Lib.General.NumberTheory.CoefficientInclusion
section GrhPort4

/-!
# Coefficient rings inside the ring of all integral elements

Elementary facts on the inclusion of a coefficient ring into `ℤ̄_ℓ`, and a divisibility statement
for geometric sums in a ring with a divisibility-reflecting map to `ℤ̄_ℓ`.

* `New.CoeffRing.toIntQpBar`: the inclusion, which reflects divisibility
  (`New.CoeffRing.dvd_of_toIntQpBar_dvd`).
* `New.Selmer.pow_dvd_geom_sum`: for `α` near `1`, a high power of `ℓ` divides `∑ i < ℓ ^ N, α ^ i`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`;
  `New.CoeffRing.normLength` rescales `ℕ∞`-valued lengths over such a ring, a uniformiser `ϖ` having
  length `v(ϖ)`, so that lengths over different rings are comparable.
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements; throughout, the instance `ThePrime ℓ` fixes `ℓ` as the
  prime in play.
-/

noncomputable section

namespace New

open Finset IsDiscreteValuationRing

open scoped NNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

/-- The inclusion of a coefficient ring `O` (the ring of integers of a finite Galois extension of
`ℚ_ℓ` inside `ℚ̄_ℓ`) into the ring `ℤ̄_ℓ` of all integral elements. -/
def CoeffRing.toIntQpBar (O : CoeffRing ℓ) : O.val →+* intQpBar ℓ :=
  (Subalgebra.val O.val).toRingHom.codRestrict (intQpBar ℓ)
    fun x : O.val ↦ CoeffRing.norm_le_one x

@[simp] lemma CoeffRing.coe_toIntQpBar {O : CoeffRing ℓ} (x : O.val) :
    (O.toIntQpBar x).val = x.val := rfl

/-- For coefficient rings `O ≤ O'`, including `O` into `O'` and then into `ℤ̄_ℓ` is the inclusion
of `O` into `ℤ̄_ℓ`. -/
lemma CoeffRing.toIntQpBar_comp_inclusion {O O' : CoeffRing ℓ} (hO : O ≤ O') :
    O'.toIntQpBar.comp (Subalgebra.inclusion hO).toRingHom = O.toIntQpBar := rfl

lemma CoeffRing.dvd_iff_ellVal_le {O : CoeffRing ℓ} {x y : O.val} :
    x ∣ y ↔ ellVal x.val ≤ ellVal y.val := by
  have h_norm : ellVal x.val ≤ ellVal y.val ↔ ‖y.val‖ ≤ ‖x.val‖ := by
    simpa using ellVal_le_add_iff (c := 0) (norm_le_one y)
  rw [dvd_iff_norm_le, h_norm]

/-- The inclusion `toIntQpBar` of a coefficient ring (the integers of a finite Galois extension of
`ℚ_ℓ`) into the ring `ℤ̄_ℓ` of integral elements of `ℚ̄_ℓ` reflects divisibility. -/
lemma CoeffRing.dvd_of_toIntQpBar_dvd (O : CoeffRing ℓ) (z z' : O.val)
    (h_dvd : O.toIntQpBar z ∣ O.toIntQpBar z') : z ∣ z' := by
  rwa [Selmer.dvd_iff_ellVal_le, coe_toIntQpBar, coe_toIntQpBar, ← dvd_iff_ellVal_le] at h_dvd

/-- Let `O ≤ O'` be coefficient rings, `P` a polynomial over `O` and `x` a point with coordinates
in `O'`. The exponent of a uniformiser `ϖ` in `P(x) ∈ O'`, rescaled by `normLength` (that is,
multiplied by `v(ϖ)`), is the normalised valuation `v = ellVal` of the value in `ℤ̄_ℓ` that is
obtained by mapping `P` and `x` there with the inclusions `toIntQpBar`. -/
lemma CoeffRing.normLength_addVal_eval₂ {O O' : CoeffRing ℓ} (hO : O ≤ O') {σ : Type}
    (P : MvPolynomial σ O.val) (x : σ → O'.val) :
    O'.normLength (addVal O'.val (P.eval₂ (Subalgebra.inclusion hO).toRingHom x)) =
      ellVal (MvPolynomial.eval (fun j : σ ↦ O'.toIntQpBar (x j)) (P.map O.toIntQpBar)).val := by
  rw [normLength_addVal, ← coe_toIntQpBar, MvPolynomial.eval₂_comp_left, toIntQpBar_comp_inclusion,
    MvPolynomial.eval_map, Function.comp_def]

/-- Finitely many elements of `ℤ̄_ℓ` lie in all sufficiently large coefficient rings `O` (rings of
integers of finite Galois extensions of `ℚ_ℓ` in `ℚ̄_ℓ`, ordered by inclusion), that is, they are
in the image of the inclusion `O.toIntQpBar`. -/
lemma CoeffRing.eventually_exists_toIntQpBar_eq {σ : Type} [Finite σ] (x : σ → intQpBar ℓ) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ x' : σ → O.val, ∀ j : σ, O.toIntQpBar (x' j) = x j := by
  have h_norm (j : σ) : ‖(x j).val‖ ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).1 (x j).property
  have h_mem : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ j : σ, (x j).val ∈ O.val :=
    Filter.eventually_all.2 fun j : σ ↦ eventually_mem (h_norm j)
  filter_upwards [h_mem] with O hO
  exact ⟨fun j : σ ↦ ⟨(x j).val, hO j⟩, fun j : σ ↦ Subtype.ext (coe_toIntQpBar _)⟩

namespace Selmer

/-- Let `f` be a ring map from `O` to `ℤ̄_ℓ = intQpBar ℓ`, the integral elements of `ℚ̄_ℓ`, that
reflects divisibility. If `r ≤ 1`, `v(f(α - 1)) ≥ r` for the valuation `v = ellVal` with
`v(ℓ) = 1`, and `M ≤ N r`, then `ℓ ^ M` divides `∑ i < ℓ ^ N, α ^ i`. -/
lemma pow_dvd_geom_sum {O : Type*} [CommRing O] (f : O →+* intQpBar ℓ)
    (hf : ∀ z z' : O, f z ∣ f z' → z ∣ z') {r : ℚ≥0} {M N : ℕ} (hr : r ≤ 1)
    (hMN : (M : ℚ≥0) ≤ N * r) {α : O} (hα : (r : ℝ≥0) ≤ ellVal (f (α - 1)).val) :
    (ℓ ^ M : O) ∣ ∑ i ∈ range (ℓ ^ N), α ^ i := by
  rw [map_sub, map_one] at hα
  apply hf
  rw [dvd_iff_ellVal_le]
  calc
    ellVal (f (ℓ ^ M)).val = M := by simp
    _ ≤ N * (r : ℝ≥0) := by exact_mod_cast hMN
    _ ≤ ellVal (∑ i ∈ range (ℓ ^ N), f α ^ i).val := le_ellVal_geom_sum hr hα N
    _ = ellVal (f (∑ i ∈ range (ℓ ^ N), α ^ i)).val := by simp only [map_pow, map_sum]

end Selmer

end New

end

end GrhPort4

-- New.Congruences.Selmer.SelmerData
section GrhPort5

/-!
# Selmer data, tied Selmer groups and classes as functions

A lattice `T` is given by matrices `ρ g` over `O`, and `W = (O / a) ^ n` is its reduction modulo
`a`. The datum includes an element `γ_*` of the Galois group that acts on `T` by a scalar `ζ_*`
with `ζ_* ^ 2 - 1` a unit. A class in `H¹(E, W)` is identified with its cocycle that vanishes at
`γ_*`.

* `New.Selmer.SelmerDatum`: a lattice with modules `Z_w` of local cocycles above `ℓ`;
  `New.Selmer.SelmerDatum.β` is the sum of a global term and local terms.
* `New.Selmer.SelmerDatum.localRelations`,
  `New.Selmer.SelmerDatum.length_localCocycles_le_finrank_mul`: the linear relations that hold on
  the `Z_w`, and the length of the local cocycles that obey them.
* `New.Selmer.SelmerDatum.tiedSelmer`: the classes with ties at auxiliary primes.
* `New.Selmer.IsNewAuxiliaryPrime`: the primes that may be added.
* `New.Selmer.SelmerDatum.sahGroup`, `New.Selmer.SelmerDatum.span_image_sahGroup_eq_top`: the group
  `H` generated by commutators with `γ_*` and `γ_*^c`, on which classes are detected.
* `New.Selmer.congruenceTerm_le`: a bound for the global term from one element that acts by scalars.

Notions from other files:
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes ("tied primes") with places, Frobenius
  elements `φ`, tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, and a first prime
  `P₀ ∈ J`.
* `New.IsAuxPrimeDataAt`: for auxiliary data at a prime `P`, says that they consist of a place
  over `P`, a Frobenius, the tame generator `γ` and a character with value `1` at `γ` that is
  unramified outside `P` and its conjugate and kills the decomposition groups above a given set.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

Known result: Sah's lemma, by which cocycles vanishing at an element that acts by a scalar `ζ` with
`ζ - 1` a unit are detected on commutators.

See `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

namespace New.Selmer

section Data

/-! ### Selmer data and tied Selmer groups -/

open IsDiscreteValuationRing Module Matrix.Module

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

section Terms

variable {O n : Type} [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) →* Matrix n n O)

/-- The module `Hom_G(W, W^{*c})` for `G = Gal(Ω/E)` acting on `W = (O / a) ^ n` by the matrices
`ρ g`. The dual `W^*` is the character module of `W`, on which `g` acts by `y ↦ cyc(g) · y ∘ g⁻¹`
for the `ℓ`-adic cyclotomic character `cyc`; on `W^{*c}` the element `g` acts as its conjugate
`g^c = conjGal g` under complex conjugation. -/
def conjDualHom (a : O) :
    Submodule O ((n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)) where
  carrier := {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a) |
    ∀ (g : Gal(Ω/E)) (u m : n → QuotSpan a),
    η (ρ g • u) m = η u ((cyclotomicCharIn O Ω ℓ (conjGal g) : O) • ρ (conjGal g)⁻¹ • m)}
  zero_mem' _ _ _ := rfl
  add_mem' {η η'} hη hη' g u m := by
    show η (ρ g • u) m + η' (ρ g • u) m = η u _ + η' u _
    rw [hη g u m, hη' g u m]
  smul_mem' t η hη g u m := by simpa [smul_comm t] using hη g u (t • m)

/-- The global term of the lattice `O ^ n` with the action `ρ` of `G = Gal(Ω/E)`: the supremum
over `a ≠ 0` of the lengths of the modules `Hom_G(W, W^{*c})` for `W = (O / a) ^ n`
(`conjDualHom`). -/
def congruenceTerm : ℕ∞ := ⨆ (a : O) (_ : a ≠ 0), length O (conjDualHom ℓ ρ a)

/-- The local term at a place `v` (used for `v` prime to `ℓ`): the supremum over `a ≠ 0` of the
excess of the length of `localCocycles` (restrictions to the decomposition group of global
cocycles, with no condition) over the length of `W = (O / a) ^ n`. For all cocycles of the
decomposition group the excess is the length of `H⁰(E_v, W^*)`, by the local Euler characteristic
formula and local duality. -/
def localTerm (v : FinPlace E) : ℕ∞ :=
  ⨆ (a : O) (_ : a ≠ 0),
    length O (localCocycles ρ ∅ (placeOver v) (QuotSpan a)) - length O (n → QuotSpan a)

open scoped Classical in
/-- The sum of the local terms `localTerm ρ v` over the places `v` of `S` prime to `ℓ`. -/
def placeTerms (S : Finset (FinPlace E)) : ℕ∞ :=
  ∑ v ∈ S with v ∉ placesDividing E ℓ, localTerm ρ v

/-- The sum of `v(det(ρ g - 1))` over `g = g₀` and `g = g₀^{-c} = (conjGal g₀)⁻¹`, where `v` is the
valuation of `O`. -/
def firstPrimeTerms (g₀ : Gal(Ω/E)) : ℕ∞ :=
  ∑ b : Bool, addVal O (ρ (idOrConjInv b g₀) - 1).det

end Terms

/-- A Selmer datum for the set `S₀` of places and the element `g₀`: an action `ρ` on the lattice
`T = O ^ n`, a set `S = places` of places outside which `T` is unramified, a module `Z_w` of local
cocycles for each `w ∣ ℓ`, and an element `γ_*` that acts by a scalar. The set `S` lies in `S₀`, and
`g₀` enters only through the local terms `v(det(ρ g - 1))` for `g = g₀, g₀^{-c}`, which are
finite. -/
structure SelmerDatum (S₀ : Finset (FinPlace E)) (g₀ : Gal(Ω/E)) (O : Type) [CommRing O]
    [PadicIntegerRing O ℓ] (n : Type) [Fintype n] [DecidableEq n] where
  /-- The rank of `T` is at least `1`. -/
  nonempty : Nonempty n
  /-- The action on the lattice `T = O ^ n`. -/
  ρ : Gal(Ω/E) →* Matrix n n O
  /-- The action is continuous: its reductions modulo powers of `ℓ` are locally constant. -/
  isLocallyConstant (M : ℕ) : IsLocallyConstant (reduceModPow ℓ M ρ)
  /-- The set `S` of places where `T` may ramify. -/
  places : Finset (FinPlace E)
  /-- `S` lies in `S₀`. -/
  subset : places ⊆ S₀
  /-- `S` contains the places above `ℓ`. -/
  placesDividing_subset : placesDividing E ℓ ⊆ places
  /-- `T` is unramified outside `S`. -/
  unramified : ∀ g ∈ inertiaAbove placesᶜ, ρ g = 1
  /-- The module `Z_w` of maps from the decomposition group at `w ∣ ℓ` to `T`. -/
  Z (w : placesDividing E ℓ) : Submodule O (decompGroup Gal(Ω/E) (placeOver w.1) → n → O)
  /-- `Z_w` is finitely generated. -/
  finite_Z (w : placesDividing E ℓ) : Module.Finite O (Z w)
  /-- The members of `Z_w` are cocycles. -/
  apply_mul_of_mem_Z (w : placesDividing E ℓ) : ∀ z ∈ Z w,
    ∀ g h : decompGroup Gal(Ω/E) (placeOver w.1), z (g * h) = z g + ρ g • z h
  /-- `Z_w` contains the coboundaries. -/
  coboundary_mem_Z (w : placesDividing E ℓ) (b : n → O) :
    (fun g : decompGroup Gal(Ω/E) (placeOver w.1) ↦ ρ g • b - b) ∈ Z w
  /-- `T / ϖ` is absolutely irreducible, in Burnside's form: the matrices `ρ g` span all
  matrices. -/
  span_range_eq_top : Submodule.span O (Set.range ρ) = ⊤
  /-- `∑ (rk Z_w - r') ≤ f r'`, summed over `w ∣ ℓ`, where `r'` is the rank of `T` and `f` is the
  number of infinite places. -/
  sum_finrank_Z_le : ∑ w : placesDividing E ℓ, finrank O (Z w) ≤
    (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) * Fintype.card n
  /-- The global term is finite. -/
  congruenceTerm_ne_top : congruenceTerm ℓ ρ ≠ ⊤
  /-- The sum of the local terms is finite. -/
  localTerms_ne_top : placeTerms ℓ ρ places + firstPrimeTerms ℓ ρ g₀ ≠ ⊤
  /-- The element `γ_*`. -/
  γ : Gal(Ω/E)
  /-- The scalar `ζ_*`. -/
  ζ : O
  /-- `γ_*` is inertial at a place of `S` prime to `ℓ`. -/
  γ_mem_inertiaAbove : γ ∈ inertiaAbove (places \ placesDividing E ℓ)
  /-- `γ_*` and `γ_*^{-c}` act on `T` by the scalar `ζ_*`. -/
  ρ_eq_smul_one (b : Bool) : ρ (idOrConjInv b γ) = ζ • 1
  /-- `ζ_* ^ 2 - 1` is a unit. -/
  isUnit_sq_sub_one : IsUnit (ζ ^ 2 - 1)

end Data

namespace SelmerDatum

open IsDiscreteValuationRing Module Matrix.Module

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-- The global term of the datum `T`: the supremum over `a ≠ 0` of the lengths of
`Hom_G(W, W^{*c})` for `W = (O / a) ^ n` with the action `T.ρ`. -/
abbrev globalTerm : ℕ∞ := congruenceTerm ℓ T.ρ

/-- The sum of the local terms of the datum `T` at the places of `T.places` prime to `ℓ`. -/
abbrev placesTerm : ℕ∞ := placeTerms ℓ T.ρ T.places

/-- The sum of the valuations of `det(T.ρ g - 1)` over `g = g₀` and `g = g₀^{-c}`. -/
abbrev firstPrimeTerm : ℕ∞ := firstPrimeTerms ℓ T.ρ g₀

/-- The sum of all local terms of the datum `T`: those at places and those from `g₀`. -/
abbrev localTerms : ℕ∞ := T.placesTerm + T.firstPrimeTerm

/-- The number `β_T`: the global term of the datum `T` plus all its local terms. -/
def β : ℕ∞ := T.globalTerm + T.localTerms

lemma β_ne_top : T.β ≠ ⊤ := WithTop.add_ne_top.2 ⟨T.congruenceTerm_ne_top, T.localTerms_ne_top⟩

lemma isUnit_ζ_sub_one : IsUnit (T.ζ - 1) :=
  isUnit_of_mul_isUnit_right (x := T.ζ + 1)
    (by simpa [sq, mul_self_sub_one] using T.isUnit_sq_sub_one)

/-- The local conditions of the datum `T` as linear equations that do not depend on the
coefficients: the relations `∑ j, a j • z (g j) = 0`, with matrices `a j` and with `g j` in the
decomposition group at some `w ∣ ℓ`, that hold for all `z` in `Z_w = T.Z w`. -/
def localRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ w : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (T.Z w)

/-- A function `c` with values in `B ^ n` obeys a relation `f`, a finitely supported function to
matrices over `O`, if `∑ g, f g • c g = 0`, where a matrix multiplies a column vector. It obeys
the local conditions `T.localRelations` if and only if, at each `w ∣ ℓ`, its restriction to the
decomposition group obeys all the relations that the members of `Z_w = T.Z w` obey
(`relationsOn`). -/
lemma mem_obeying_localRelations_iff {B : Type} [AddCommGroup B] [Module O B]
    {c : Gal(Ω/E) → n → B} :
    c ∈ obeying T.localRelations B ↔ ∀ w : placesDividing E ℓ,
      (fun g : decompGroup Gal(Ω/E) (placeOver w.1) ↦ c g) ∈ obeying (relationsOn (T.Z w)) B := by
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [localRelations, obeying, forall_comm (α := _ →₀ _), Function.comp_def]

/-- Let the Galois group act on `(O / a) ^ n` by the matrices `T.ρ g` of the Selmer datum `T`. The
coboundary `g ↦ g b - b` of a vector `b` obeys the local conditions `T.localRelations`, the linear
relations that hold on the modules `Z_w = T.Z w` of local cocycles at `w ∣ ℓ`: it lifts to a
coboundary with values in `O ^ n`, which lies in each `Z_w`. -/
lemma coboundary_mem_obeying_localRelations (a : O) (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈ obeying (O := O) T.localRelations (QuotSpan a) := by
  refine T.mem_obeying_localRelations_iff.2 fun w ↦ ?_
  have h_lift (k : n) : ∃ c : O, Ideal.Quotient.mk _ c = b k := Ideal.Quotient.mk_surjective _
  choose c hc using h_lift
  have h_red (g : decompGroup Gal(Ω/E) (placeOver w.1)) :
      T.ρ g • b - b = fun k : n ↦ (Ideal.span {a}).mkQ ((T.ρ g • c - c) k) := by
    ext k
    simp [Matrix.Module.smul_apply, hc, Algebra.smul_def]
  simpa only [h_red] using mkQ_mem_obeying_relationsOn _ (T.coboundary_mem_Z w c)

/-- Let `T` be a Selmer datum and `w ∣ ℓ` a place. The restrictions to the decomposition group at
`w` of the cocycles for `T.ρ` with values in `(O / a) ^ n` that obey the local conditions
`T.localRelations` form a module of length at most `rk (T.Z w) · len (O / a)`. -/
lemma length_localCocycles_le_finrank_mul (a : O) (w : placesDividing E ℓ) :
    length O (localCocycles T.ρ T.localRelations (placeOver w.1) (QuotSpan a)) ≤
      finrank O (T.Z w) * length O (QuotSpan a) := by
  have : Module.Finite O (T.Z w) := T.finite_Z w
  have : Nonempty n := T.nonempty
  refine (length_mono ?_).trans (length_obeying_relationsOn_le (Z := T.Z w))
  -- A local cocycle that obeys `T.localRelations` obeys the relations that hold on `Z_w`.
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hz
  exact T.mem_obeying_localRelations_iff.1 h_obey w

/-- The local conditions of `T` together with vanishing at `γ_* = T.γ`, which picks one cocycle in
each cohomology class. -/
def classRelations : Set (Gal(Ω/E) →₀ Matrix n n O) := T.localRelations ∪ {Finsupp.single T.γ 1}

/-- The tied Selmer group modulo `a`: the locally constant cocycles `z` with values in
`(O / a) ^ n` that vanish at `γ_*`, are unramified outside `T.places ∪ R ∪ R̄`, obey the local
conditions `T.localRelations`, and satisfy the ties `z(γ_v) = s • z(φ_v)` and
`z(γ_v^{-c}) = s • z(φ_v^{-c})` for `v ∈ J` (`tieRelations`). Here `γ_v` and `φ_v` are the tame
generator and the Frobenius element in the data `(x v).1`, which also hold a character to `ℤ / q`,
and `s = (x v).2 i` is the slope of datum `i`. It is used for `R = J`, and for `R = J ∪ {P}`, where
there is no condition at `P` and `P̄`. -/
def tiedSelmer {ι : Type} {q : ℕ} (R J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (a : O) :
    Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
  selmerModule T.ρ (unionWithConj T.places R) (T.classRelations ∪ tieRelations J x i) (QuotSpan a)

/-- The members of a tied Selmer group, which are cocycles with values in `(O / a) ^ n`, vanish at
the element `γ_*` of `T`: this is one of the defining relations. -/
lemma apply_γ_eq_zero {ι : Type} {q : ℕ} {R J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E q × (ι → O)} {i : ι} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) : z T.γ = 0 := by
  obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hz
  simpa using mem_obeying.1 h_obey (Finsupp.single T.γ 1) (by simp [classRelations])

end SelmerDatum

section Values

/-! ### Values at conjugate elements, and Selmer cocycles -/

open Matrix.Module

variable {E n O B : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [CommRing B] [Algebra O B]

/-- The values of a function at `g` (coordinates `(true, i)`) and at `g^{-c} = (conjGal g)⁻¹`
(coordinates `(false, i)`). -/
def evalConjPair (g : Gal(Ω/E)) : (Gal(Ω/E) → n → B) →ₗ[O] Bool × n → B where
  toFun z p := z (idOrConjInv p.1 g) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalConjPair_apply (g : Gal(Ω/E)) (z : Gal(Ω/E) → n → B) (p : Bool × n) :
    evalConjPair (O := O) g z p = z (idOrConjInv p.1 g) p.2 := rfl

/-- Let `z ∈ selmerModule ρ S L B`: a locally constant cocycle that is unramified outside `S` and
obeys the relations `L`. If `S ⊆ P ∪ Q` and `K ⊆ L`, then `z` is a Selmer cocycle (`New.selmerZ1`)
for the following conditions: unramified outside `P ∪ Q`, and for each `v ∈ P` the restriction to
the decomposition group at the chosen place `A v` is that of a cocycle obeying `K`
(`localCocycles`). -/
lemma mem_selmerZ1_of_mem_selmerModule {E n O B : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B] [DecidableEq n]
    [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O}
    {S P Q : Set (FinPlace E)} {K L : Set (Gal(Ω/E) →₀ Matrix n n O)} {z : Gal(Ω/E) → n → B}
    {A : FinPlace E → ClosurePlace} {hρ : Continuous (Function.uncurry
      fun (g : Gal(Ω/E)) (b : n → B) ↦ actionRep O (n → B) ρ g b)}
    (hz : z ∈ selmerModule ρ S L B) (hKL : K ⊆ L) (hS : S ⊆ P ∪ Q) :
    z ∈ selmerZ1 (.of (actionRep O (n → B) ρ) hρ) P A
      (fun v : FinPlace E ↦ localCocycles ρ K (A v) B) Q := by
  -- `z` is unramified outside `S`, hence outside `P ∪ Q`.
  obtain ⟨h_cocycle, h_unram, -, h_const⟩ :=
    mem_selmerModule_iff.1 (mem_selmerModule_of_subset hz .rfl hS)
  refine ⟨⟨⟨h_const.continuous, h_cocycle⟩, h_unram⟩, fun v _ ↦ ?_, fun g hg ↦ ?_⟩
  · exact ⟨z, mem_selmerModule_of_subset hz hKL (Set.subset_univ S), rfl⟩
  · -- `E` is totally complex, so there is no complex conjugation in `Gal(Ω/E)`.
    exact (IsComplexConj.false_of_isTotallyComplex hg).elim

end Values

section Eligible

/-! ### New auxiliary primes -/

open Matrix Module Set

variable {ℓ : ℕ} {E ι O : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {N : ℕ}
  {P₀ : FinPlace E} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
variable (ℓ S₀ V P₀ J x) in
/-- The prime `P`, with the place, Frobenius element, tame generator and character to `ℤ / ℓ ^ N`
given by `l`, is a new auxiliary prime for datum `i` and the primes `J` chosen so far, of which `P₀`
is the first: it may be added to them with a nonzero slope for datum `i`. Here `(x v).1` are the
data of `v ∈ J`, `S₀` is the set of places to avoid, and `V i` is the property asked of the
Frobenius elements at the primes where datum `i` has a nonzero slope. -/
structure IsNewAuxiliaryPrime (i : ι) (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)) : Prop where
  /-- `P` has degree one: its absolute norm `P.q` is a prime number. -/
  prime_norm : P.q.Prime
  /-- `P` is a new prime. -/
  notMem : P ∉ J
  /-- The conjugate of `P` is a new prime. -/
  star_notMem : star P ∉ J
  /-- `P` lies outside `S₀`. -/
  notMem_bad : P ∉ S₀
  /-- The conjugate of `P` lies outside `S₀`. -/
  star_notMem_bad : star P ∉ S₀
  /-- `P` does not divide the absolute norm `P₀.q` of the first prime. -/
  notMem_placesDividing : P ∉ placesDividing E P₀.q
  /-- The data `l` are auxiliary prime data at `P` (`IsAuxPrimeDataAt`) relative to every set of
  places above `ℓ` and primes of `J` other than `P₀`; so the character of `P` vanishes on their
  decomposition groups. -/
  anticyclotomic : ∀ X : Set (FinPlace E), X ⊆ ↑(J.erase P₀) ∪ placesDividing E ℓ →
    IsAuxPrimeDataAt X P l
  /-- The character of `P` vanishes at the Frobenius element of `P`. -/
  char_frob_eq_one : l.character l.frob = 1
  /-- The Frobenius element has value `1` under the character of `P₀` and `0` under the others. -/
  char_frob_eq_ite : ∀ v ∈ J,
    (x v).1.character l.frob = if v = P₀ then Multiplicative.ofAdd 1 else 1
  /-- `V i` holds at the Frobenius element `φ` and at `φ^{-c}`. -/
  apply_idOrConjInv_frob (b : Bool) : V i (idOrConjInv b l.frob)

open scoped Classical in
/-- Let `J` be a set of tied primes (`IsTiedPrimes`): primes of `E` outside `S₀`, no one of them
conjugate to another or to itself. Then for `v, w ∈ J` the character of `w` takes the value
`1 ∈ ℤ / ℓ ^ N` at the tame generator of `v` if `w = v`, and the value `0` otherwise. -/
lemma IsTiedPrimes.character_tameGenerator_eq_ite (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) (w : FinPlace E) (hw : w ∈ J) :
    (x w).1.character (x v).1.tameGenerator = if w = v then Multiplicative.ofAdd 1 else 1 := by
  obtain ⟨h_inertia, h_char, -⟩ := (hJ.isAuxPrimeDataAt v hv).tame_gen
  split_ifs with h_eq
  · rw [h_eq, h_char]
  · -- The character of `w` is unramified at `v`, as `v` is neither `w` nor its conjugate.
    have h_notMem : v ∈ (Set.conjClosure ({w} : Set (FinPlace E)))ᶜ := by
      grind [IsAuxiliary, star_star, hJ.auxiliary]
    exact (hJ.isAuxPrimeDataAt w hw).eq_one_of_mem_inertiaAbove _
      ⟨v, h_notMem, (x v).1.place, (hJ.isAuxPrimeDataAt v hv).isPlaceOver, h_inertia⟩

open scoped Classical in
/-- A new auxiliary prime `P` with data `l` may be added to a set `J` of tied primes, with slope `t`
for datum `i` and slope `0` for the other data: the result is again a set of tied primes with first
prime `P₀`. -/
lemma IsTiedPrimes.insert_of_isNewAuxiliaryPrime [DecidableEq ι]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {i : ι} {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (t : O) :
    IsTiedPrimes ℓ S₀ V W N P₀ (insert P J) (Function.update x P (l, Pi.single i t)) := by
  have h_old (v : FinPlace E) (hv : v ∈ J) : Function.update x P (l, Pi.single i t) v = x v :=
    Function.update_of_ne (ne_of_mem_of_not_mem hv hl.notMem) _ _
  -- The new character kills the decomposition groups at the old primes other than `P₀`.
  have h_split (v : FinPlace E) (hv : v ∈ J) (hv' : v ≠ P₀) : l.character (x v).1.frob = 1 :=
    (hl.anticyclotomic (J.erase P₀) subset_union_left).eq_one_of_mem_decompGroup (by simp [hv, hv'])
      (hp.isAuxPrimeDataAt v hv).isPlaceOver (hp.isAuxPrimeDataAt v hv).isFrob.mem_decompGroup
  have hP : P ≠ P₀ := (ne_of_mem_of_not_mem hp.first_mem hl.notMem).symm
  constructor
  case auxiliary =>
    have h_star : star P ≠ P := (hl.anticyclotomic _ Set.subset_union_right).star_ne
    grind [star_star, IsNewAuxiliaryPrime, IsAuxiliary, hp.auxiliary]
  case first_mem => exact Finset.mem_insert_of_mem hp.first_mem
  case isAuxPrimeDataAt =>
    refine (Finset.forall_mem_insert ..).2 ⟨?_, fun v hv ↦ ?_⟩
    · simpa using hl.anticyclotomic _ Set.subset_union_right
    · simpa [h_old v hv] using hp.isAuxPrimeDataAt v hv
  case char_frob_eq_ite =>
    intro v hv hvP₀ w hw
    rcases Finset.mem_insert.1 hv with rfl | hv' <;> rcases Finset.mem_insert.1 hw with rfl | hw'
    · simp [hP, hl.char_frob_eq_one]
    · simp [h_old w hw', hl.char_frob_eq_ite w hw']
    · simp [h_old v hv', hP, h_split v hv' hvP₀]
    · simp [h_old v hv', h_old w hw', hp.char_frob_eq_ite v hv' hvP₀ w hw']
  case first_frob_mem => simpa [h_old P₀ hp.first_mem] using hp.first_frob_mem
  case first_slope => simpa [h_old P₀ hp.first_mem] using hp.first_slope
  case notMem_placesDividing => grind [hp.notMem_placesDividing, hl.notMem_placesDividing]
  case frob_of_slope_ne_zero =>
    refine (Finset.forall_mem_insert ..).2 ⟨fun j hj ↦ ?_, fun v hv j hj ↦ ?_⟩
    · -- At the new prime the slope is nonzero for datum `i` only.
      obtain rfl : j = i := of_not_not fun h_ne ↦ by simp [h_ne] at hj
      simpa [idOrConjInv] using And.intro (hl.apply_idOrConjInv_frob true)
        (hl.apply_idOrConjInv_frob false)
    · simpa [h_old v hv] using hp.frob_of_slope_ne_zero v hv j (by simpa [h_old v hv] using hj)

end Eligible

section Sah

/-! ### Classes as functions on the group `H` generated by commutators -/

open Matrix.Module Subgroup commutatorElement

/-- If a matrix maps a set of vectors into its span, it maps the span into itself. -/
lemma smul_mem_span_of_forall_smul_mem {O n B : Type} [CommRing O] [Fintype n] [DecidableEq n]
    [AddCommGroup B] [Module O B] (A : Matrix n n O) {s : Set (n → B)}
    (h : ∀ u ∈ s, A • u ∈ Submodule.span O s) {u : n → B} (hu : u ∈ Submodule.span O s) :
    A • u ∈ Submodule.span O s :=
  (Submodule.span_le (p := (Submodule.span O s).comap (DistribSMul.toLinearMap O _ A))).2 h hu

/-- Let `X` be a submodule of `(O / a) ^ n` that is stable under a set of matrices which spans all
matrices over `O`. If `X` contains a vector with a unit coordinate, it is the whole module. -/
lemma eq_top_of_stable_of_isUnit {O n : Type} [CommRing O] [Fintype n] [DecidableEq n] {a : O}
    {s : Set (Matrix n n O)} (hs : Submodule.span O s = ⊤) {X : Submodule O (n → QuotSpan a)}
    (h_stable : ∀ B ∈ s, ∀ u ∈ X, B • u ∈ X) {u : n → QuotSpan a} (hu : u ∈ X) {j : n}
    (hu_unit : IsUnit (u j)) : X = ⊤ := by
  have h_all (B : Matrix n n O) : B • u ∈ X := by
    induction Submodule.eq_top_iff'.1 hs B using Submodule.span_induction with
    | mem B hB => exact h_stable B hB u hu
    | zero => simp
    | add B C _ _ hB hC => simpa only [add_smul] using X.add_mem hB hC
    | smul t B _ hB => simpa only [smul_assoc] using X.smul_mem t hB
  -- The matrix whose only nonzero column, the `j`-th, lifts `m / u j` takes `u` to `m`.
  refine Submodule.eq_top_iff'.2 fun m ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : QuotSpan a, w * u j = 1 := hu_unit.exists_left_inv
  have h_lift (k : n) : ∃ c : O, Ideal.Quotient.mk _ c = m k * w := Ideal.Quotient.mk_surjective _
  choose c hc using h_lift
  have h_eq : (Matrix.of fun k k' ↦ if k' = j then c k else 0) • u = m := by
    ext k
    simp [Matrix.Module.smul_apply, ite_smul, Algebra.smul_def (c k), hc, mul_assoc, hw]
  rw [← h_eq]
  exact h_all _

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-- The element `γ_* = T.γ` acts on `T` by the scalar `ζ_* = T.ζ`. -/
lemma ρ_γ : T.ρ T.γ = T.ζ • 1 := by simpa [idOrConjInv] using T.ρ_eq_smul_one true

/-- The element `γ_*^{-c} = (conjGal T.γ)⁻¹` acts on `T` by the scalar `ζ_* = T.ζ`. -/
lemma ρ_conjGal_γ_inv : T.ρ (conjGal T.γ)⁻¹ = T.ζ • 1 := by
  simpa [idOrConjInv] using T.ρ_eq_smul_one false

/-- The `ℓ`-adic cyclotomic character is `1` at `γ_* = T.γ`, which lies in an inertia group at a
place prime to `ℓ`. -/
lemma cyclotomicChar_γ : cyclotomicChar Ω ℓ T.γ = 1 := by
  obtain ⟨v, ⟨-, hvℓ⟩, A, hA, hγ⟩ := T.γ_mem_inertiaAbove
  exact cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hvℓ, A, hA, hγ⟩

/-- The group `H` generated, as an abstract group, by the commutators `[g, γ_*]` and
`[g, γ_*^c]`, where `γ_* = T.γ` is the element of the datum that acts by a scalar and
`γ_*^c = conjGal T.γ` is its conjugate. -/
def sahGroup : Subgroup Gal(Ω/E) :=
  closure (Set.range (fun g : Gal(Ω/E) ↦ ⁅g, T.γ⁆) ∪ Set.range fun g : Gal(Ω/E) ↦ ⁅g, conjGal T.γ⁆)

lemma commutator_γ_mem (g : Gal(Ω/E)) : ⁅g, T.γ⁆ ∈ T.sahGroup := subset_closure (.inl ⟨g, rfl⟩)

lemma commutator_conjGal_γ_mem (g : Gal(Ω/E)) : ⁅g, conjGal T.γ⁆ ∈ T.sahGroup :=
  subset_closure (.inr ⟨g, rfl⟩)

/-- A subgroup that contains all commutators with `γ_* = T.γ` and with `γ_*^c = conjGal T.γ`
contains the group `T.sahGroup` that they generate. -/
lemma sahGroup_le {K : Subgroup Gal(Ω/E)} (hγ : ∀ g : Gal(Ω/E), ⁅g, T.γ⁆ ∈ K)
    (hγ' : ∀ g : Gal(Ω/E), ⁅g, conjGal T.γ⁆ ∈ K) : T.sahGroup ≤ K :=
  (closure_le K).2 (Set.union_subset (Set.range_subset_iff.2 hγ) (Set.range_subset_iff.2 hγ'))

/-- The group `H = T.sahGroup` is normal, as `g' [g, δ] g'⁻¹ = [g' g, δ] [g', δ]⁻¹`. -/
instance : T.sahGroup.Normal where
  conj_mem h hh g' := by
    have h_conj (g δ : Gal(Ω/E)) : MulAut.conj g' ⁅g, δ⁆ = ⁅g' * g, δ⁆ * ⁅g', δ⁆⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    refine T.sahGroup_le (K := T.sahGroup.comap (MulAut.conj g').toMonoidHom) (fun g ↦ ?_)
      (fun g ↦ ?_) hh
    all_goals simp only [mem_comap, MulEquiv.coe_toMonoidHom, h_conj]
    · exact mul_mem (T.commutator_γ_mem _) (inv_mem (T.commutator_γ_mem g'))
    · exact mul_mem (T.commutator_conjGal_γ_mem _) (inv_mem (T.commutator_conjGal_γ_mem g'))

variable {T}

/-- The group `T.sahGroup`, generated by the commutators with `T.γ` and its conjugate, is stable
under the conjugation `conjGal` by complex conjugation. -/
lemma conjGal_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : conjGal h ∈ T.sahGroup := by
  refine T.sahGroup_le (K := T.sahGroup.comap conjGal) ?_ ?_ hh <;>
    simp [map_commutatorElement, commutator_γ_mem, commutator_conjGal_γ_mem]

/-- Homomorphisms to commutative groups are trivial on `H = T.sahGroup`, which is generated by
commutators. -/
lemma map_eq_one_of_mem_sahGroup {C : Type*} [CommGroup C] (χ : Gal(Ω/E) →* C) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) : χ h = 1 := by
  refine T.sahGroup_le (K := χ.ker) ?_ ?_ hh <;>
    simp [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- The group `H = T.sahGroup`, generated by commutators with `γ_* = T.γ` and its conjugate
`γ_*^c`, acts trivially through `T.ρ`, because `γ_*` and `γ_*^c` act by scalars. -/
lemma ρ_eq_one_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : T.ρ h = 1 := by
  have h_comm {δ : Gal(Ω/E)} (hδ : T.ρ δ = T.ζ • 1) (g : Gal(Ω/E)) :
      Commute (T.ρ.toHomUnits g) (T.ρ.toHomUnits δ) := Units.ext (by simp [hδ])
  suffices h ∈ T.ρ.toHomUnits.ker by simpa [Units.ext_iff] using this
  refine T.sahGroup_le (fun g ↦ ?_) (fun g ↦ ?_) hh <;>
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  · exact h_comm T.ρ_γ g
  · simpa using (h_comm T.ρ_conjGal_γ_inv g).inv_right

/-- Let `R` contain the places of `T.places` prime to `ℓ` and their conjugates. Then `T.sahGroup`,
the group generated by the commutators with `γ_*` and with its complex conjugate
`γ_*^c = conjGal T.γ`, lies in the normal subgroup generated by `inertiaAbove R`, the union of the
inertia groups at places above `R`. -/
lemma sahGroup_le_normalClosure {T : SelmerDatum ℓ S₀ g₀ O n} {R : Set (FinPlace E)}
    (hR : ∀ v ∈ T.places, v ∉ placesDividing E ℓ → v ∈ R ∧ star v ∈ R) :
    T.sahGroup ≤ normalClosure (inertiaAbove R) := by
  obtain ⟨v, ⟨hv, hvℓ⟩, B, hB, hγ⟩ := T.γ_mem_inertiaAbove
  -- Both `γ_*` and `γ_*^c` lie in this normal subgroup.
  have h_mem (b : Bool) : idOrConjInv b T.γ ∈ normalClosure (inertiaAbove R) :=
    subset_normalClosure (idOrConjInv_mem_inertiaAbove hB hγ (hR v hv hvℓ) b)
  have h_comm {δ : Gal(Ω/E)} (hδ : δ ∈ normalClosure (inertiaAbove R)) (g : Gal(Ω/E)) :
      ⁅g, δ⁆ ∈ normalClosure (inertiaAbove R) :=
    mul_mem (normalClosure_normal.conj_mem δ hδ g) (inv_mem hδ)
  exact T.sahGroup_le (h_comm (by simpa [idOrConjInv] using h_mem true))
    (h_comm (by simpa [idOrConjInv] using h_mem false))

section Cocycles

variable {B : Type} [AddCommGroup B] [Module O B]

/-- The map `b ↦ T.ρ T.γ • b - b` is bijective on `n → B`, since `γ_* = T.γ` acts by the scalar
`ζ_* = T.ζ` and `ζ_* - 1` is a unit. -/
lemma bijective_γ_smul_sub (T : SelmerDatum ℓ S₀ g₀ O n) {B : Type} [AddCommGroup B]
    [Module O B] : Function.Bijective fun b : n → B ↦ T.ρ T.γ • b - b := by
  simpa [T.ρ_γ, sub_smul] using T.isUnit_ζ_sub_one.smul_bijective (β := n → B)

/-- Let `z` be a cocycle with values in `B ^ n` for the action `T.ρ`. If `h` acts trivially, then
`z (g h g⁻¹) = g z(h)`. -/
lemma cocycle_conj_of_fixed {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (g : Gal(Ω/E)) {h : Gal(Ω/E)}
    (hh : ∀ b : n → B, T.ρ h • b = b) : z (g * h * g⁻¹) = T.ρ g • z h := by
  have h_inv : T.ρ g • z g⁻¹ = -z g := by simp [cocycle_apply_inv hz, ← mul_smul, ← map_mul]
  simp [hz, mul_smul, hh, h_inv]

/-- Sah's identity `z [g, γ_*] = (1 - ζ_*) z(g)` for a cocycle `z` that vanishes at `γ_* = T.γ`,
which acts by the scalar `ζ_* = T.ζ`. -/
lemma cocycle_commutator_γ {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0) (g : Gal(Ω/E)) :
    z ⁅g, T.γ⁆ = (1 - T.ζ) • z g := by
  have h_mul : ⁅g, T.γ⁆ * (T.γ * g) = g * T.γ := by simp [commutatorElement_def, mul_assoc]
  have h_val : z ⁅g, T.γ⁆ + T.ζ • z g = z g := by
    simpa [hz, ρ_eq_one_of_mem_sahGroup (T.commutator_γ_mem g), hγ, T.ρ_γ] using congrArg z h_mul
  simp [sub_smul, eq_sub_iff_add_eq, h_val]

/-- A cocycle `z` with values in `B ^ n` that vanishes at `γ_* = T.γ` and on the group
`H = T.sahGroup` is zero, by Sah's identity. -/
lemma cocycle_eq_zero_of_sahGroup {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hH : ∀ h ∈ T.sahGroup, z h = 0) : z = 0 := by
  funext g
  have h_smul : (1 - T.ζ) • z g = 0 := by
    rw [← cocycle_commutator_γ hz hγ, hH _ (T.commutator_γ_mem g)]
  rwa [← neg_sub T.ζ 1, T.isUnit_ζ_sub_one.neg.smul_eq_zero] at h_smul

end Cocycles

/-- Let `O` be the integer ring of a finite extension of `ℚ_ℓ`, and let `O / a` be nonzero. Let `z`
be a cocycle for `T.ρ` with values in `(O / a) ^ n` that vanishes at `γ_*`. If some value of `z` has
a unit coordinate, then so does some value on `H = T.sahGroup`, the group generated by the
commutators with `γ_*` and with its conjugate `conjGal T.γ`. -/
lemma exists_mem_sahGroup_isUnit_apply {T : SelmerDatum ℓ S₀ g₀ O n} {a : O}
    [Nontrivial (QuotSpan a)] {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) :
    ∃ h ∈ T.sahGroup, ∃ j : n, IsUnit (z h j) := by
  have : IsLocalRing (QuotSpan a) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let z₀ : Gal(Ω/E) → n → IsLocalRing.ResidueField (QuotSpan a) :=
    fun g j ↦ IsLocalRing.residue _ (z g j)
  have hz₀ (g h : Gal(Ω/E)) : z₀ (g * h) = z₀ g + T.ρ g • z₀ h := by
    funext j
    simp [z₀, hz, Matrix.Module.smul_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply O (QuotSpan a) (IsLocalRing.ResidueField (QuotSpan a))]
  by_contra! h_nonunit
  have h_zero : z₀ = 0 := by
    refine cocycle_eq_zero_of_sahGroup hz₀ (funext fun j ↦ by simp [z₀, hγ]) fun h hh ↦ ?_
    exact funext fun j ↦ (IsLocalRing.residue_eq_zero_iff _).2 (h_nonunit h hh j)
  obtain ⟨g, j, hj⟩ := hz_unit
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hj (congrFun₂ h_zero g j)

/-- Let `z` be a cocycle for `T.ρ` with values in `W = (O / a) ^ n` that vanishes at `γ_*`. Suppose
some value of `z` has a unit coordinate. Then `z(H)` spans `W`, where `H = T.sahGroup` is the group
generated by the commutators with `γ_*` and with its conjugate `γ_*^c = conjGal T.γ`. -/
lemma span_image_sahGroup_eq_top {T : SelmerDatum ℓ S₀ g₀ O n} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) :
    Submodule.span O (z '' T.sahGroup) = ⊤ := by
  nontriviality QuotSpan a
  set X : Submodule O (n → QuotSpan a) := Submodule.span O (z '' T.sahGroup)
  have h_mem {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : z h ∈ X :=
    Submodule.subset_span (Set.mem_image_of_mem z hh)
  -- The span is stable under `G`, as `g z(h) = z (g h g⁻¹)` and `H` is normal.
  have h_stable (g : Gal(Ω/E)) : ∀ u ∈ X, T.ρ g • u ∈ X := by
    refine fun _ ↦ smul_mem_span_of_forall_smul_mem (T.ρ g) ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [← cocycle_conj_of_fixed hz g (by simp [ρ_eq_one_of_mem_sahGroup hh])]
    exact h_mem (Subgroup.Normal.conj_mem (H := T.sahGroup) h hh g)
  -- It contains a vector with a unit coordinate.
  obtain ⟨h, hh, j, h_unit⟩ := exists_mem_sahGroup_isUnit_apply hz hγ hz_unit
  exact eq_top_of_stable_of_isUnit T.span_range_eq_top (Set.forall_mem_range.2 h_stable)
    (h_mem hh) h_unit

end SelmerDatum

end Sah

section Global

/-! ### A bound for the global term by an element that acts by scalars -/

open IsDiscreteValuationRing Module Matrix.Module Submodule

variable {O n : Type} [CommRing O] [Fintype n] [DecidableEq n]

/-- Over a discrete valuation ring `O`, the `ε`-torsion of `(O / a) ^ n` has length at most
`#n · v(ε)`, for the valuation `v` of `O`. -/
lemma length_torsionBy_pi_quot_le [DVR O] (a ε : O) :
    length O (torsionBy O (n → QuotSpan a) ε) ≤ Fintype.card n * addVal O ε :=
  calc _ ≤ length O (LinearMap.ker ((ε • 1 : Matrix n n O) • 1 : Module.End O (n → QuotSpan a))) :=
        length_mono fun b hb ↦ by simpa using hb
    _ ≤ addVal O (ε • 1 : Matrix n n O).det := length_ker_le_addVal_det _ a
    _ = Fintype.card n * addVal O ε := by simp

/-- If the matrices `ρ g` span all matrices, the translates of a basis vector span `(O / a) ^ n`. -/
lemma span_range_smul_single_eq_top {G : Type} [Monoid G] {ρ : G →* Matrix n n O}
    (hρ : span O (Set.range ρ) = ⊤) (a : O) (i : n) :
    span O (Set.range fun g : G ↦ ρ g • (Pi.single i 1 : n → QuotSpan a)) = ⊤ := by
  set X : Submodule O (n → QuotSpan a) := span O (Set.range fun g : G ↦ ρ g • Pi.single i 1)
  have h_stable (g : G) : ∀ u ∈ X, ρ g • u ∈ X := by
    refine fun _ ↦ smul_mem_span_of_forall_smul_mem (ρ g) ?_
    rintro _ ⟨k, rfl⟩
    exact subset_span ⟨g * k, by simp only [map_mul, mul_smul]⟩
  exact eq_top_of_stable_of_isUnit hρ (Set.forall_mem_range.2 h_stable)
    (subset_span ⟨1, by simp⟩ : Pi.single i 1 ∈ X) (j := i) (by simp)

/-- Let `O` be the integer ring of a finite extension of `ℚ_ℓ`, and let `X` be a finite `O`-module.
The `ε`-torsion of its character module `CharacterModule X` (the dual `Hom(X, ℚ/ℤ)`) has length at
most that of the `ε`-torsion of `X`. -/
lemma length_torsionBy_characterModule_le {ℓ : ℕ} [ThePrime ℓ] [PadicIntegerRing O ℓ] {X : Type}
    [AddCommGroup X] [Module O X] [Finite X] (ε : O) :
    length O (torsionBy O (CharacterModule X) ε) ≤ length O (torsionBy O X ε) := by
  -- A character killed by `ε` is a character of `X / ε X`, which has as many elements as `X[ε]`.
  let δ : X →ₗ[O] X := LinearMap.lsmul O X ε
  have h_range : torsionBy O (CharacterModule X) ε ≤ map (CharacterModule.dual δ.range.mkQ) ⊤ := by
    intro χ hχ
    have h_vanish : δ.range.toAddSubgroup ≤ AddMonoidHom.ker χ := by
      rintro _ ⟨m, rfl⟩
      exact (DFunLike.congr_fun ((mem_torsionBy_iff ε χ).1 hχ) m : χ (ε • m) = 0)
    -- The lift of `χ`, composed with the quotient map, is `χ`.
    exact ⟨QuotientAddGroup.lift δ.range.toAddSubgroup χ h_vanish, mem_top, by ext; rfl⟩
  have : Finite (X ⧸ δ.range) := .of_surjective _ δ.range.mkQ_surjective
  have h_card : Nat.card (CharacterModule (X ⧸ δ.range)) = Nat.card (torsionBy O X ε) :=
    (card_hom_QZ _).trans (AddSubgroup.index_range (f := δ.toAddMonoidHom))
  grw [length_le_of_le_map _ _ h_range, length_top]
  exact length_le_of_card_dvd_or_le ℓ (.inl h_card.dvd)

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIntegerRing O ℓ] {E : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] {ρ : Gal(Ω/E) →* Matrix n n O}

/-- Let `g` act on `T = O ^ n` through `ρ` by the scalar `α` and let `g^{-c} = (conjGal g)⁻¹` act by
`α'`, so that `g` acts on `T^{*c}` by `cyc(g^c) α'`. The difference `α - cyc(g^c) α'` annihilates
every element of `conjDualHom ℓ ρ a`. -/
lemma smul_apply_eq_zero_of_mem_conjDualHom {g : Gal(Ω/E)} {α α' a : O} (hα : ρ g = α • 1)
    (hα' : ρ (conjGal g)⁻¹ = α' • 1)
    {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)} (hη : η ∈ conjDualHom ℓ ρ a)
    (u : n → QuotSpan a) : (α - cyclotomicCharIn O Ω ℓ (conjGal g) * α') • η u = 0 := by
  ext m
  have h_comm : η u (α • m) = η u ((cyclotomicCharIn O Ω ℓ (conjGal g) * α') • m) := by
    simpa only [hα, hα', smul_one_smul, map_smul, CharacterModule.smul_apply, mul_smul]
      using hη g u m
  rw [CharacterModule.smul_apply, sub_smul, map_sub, h_comm, sub_self]
  exact (AddMonoidHom.zero_apply m).symm

/-- Let `g` act on `T = O ^ n` through `ρ` by the scalar `α`, and let `g^{-c} = (conjGal g)⁻¹` act
by `α'`. Suppose the matrices in the range of `ρ` span all matrices. Then `congruenceTerm ℓ ρ` is at
most `#n · addVal O (α - cyclotomicCharIn O Ω ℓ (conjGal g) * α')`. -/
lemma congruenceTerm_le [Nonempty n] (hρ : span O (Set.range ρ) = ⊤) {g : Gal(Ω/E)} {α α' : O}
    (hα : ρ g = α • 1) (hα' : ρ (conjGal g)⁻¹ = α' • 1) :
    congruenceTerm ℓ ρ ≤ Fintype.card n * addVal O
      (α - cyclotomicCharIn O Ω ℓ (conjGal g) * α') := by
  refine iSup₂_le fun a ha ↦ ?_
  have : NeZero a := ⟨ha⟩
  obtain ⟨i⟩ : Nonempty n := inferInstance
  let e : n → QuotSpan a := Pi.single i 1
  let ev : ((n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)) →ₗ[O]
      CharacterModule (n → QuotSpan a) := LinearMap.applyₗ e
  let Δ : O := α - cyclotomicCharIn O Ω ℓ (conjGal g) * α'
  have h_maps : ∀ η ∈ conjDualHom ℓ ρ a, ev η ∈ torsionBy O _ Δ := fun η hη ↦
    (mem_torsionBy_iff Δ (ev η)).2 (smul_apply_eq_zero_of_mem_conjDualHom hα hα' hη e)
  -- A `G`-map that vanishes at `e` vanishes on the translates of `e`, which span `n → QuotSpan a`.
  have h_inj : ∀ η ∈ conjDualHom ℓ ρ a, ev η = 0 → η = 0 := by
    intro η hη (h_e : η e = 0)
    refine LinearMap.ext_on_range (span_range_smul_single_eq_top hρ a i) fun k ↦ ?_
    ext m
    exact (hη k e m).trans (by rw [h_e]; rfl)
  calc _ ≤ length O (torsionBy O (CharacterModule (n → QuotSpan a)) Δ) := by
        rw [← relLength_bot, ← relLength_bot]
        exact relLength_le_of_mapsTo ev h_maps h_inj
    _ ≤ length O (torsionBy O (n → QuotSpan a) Δ) := length_torsionBy_characterModule_le (ℓ := ℓ) Δ
    _ ≤ Fintype.card n * addVal O Δ := length_torsionBy_pi_quot_le a Δ

end Global

end New.Selmer

end

end GrhPort5

-- New.Congruences.Selmer.Count
section GrhPort6

/-!
# The dual of a tied Selmer group and the count

The dual group is a module of relations at split primes, and the count is the Greenberg–Wiles
inequality with the local terms estimated above `ℓ`, at the other places of `S`, and at the ties.

* `New.Selmer.SelmerDatum.dualSelmer`: the dual of the tied Selmer group.
* `New.Selmer.SelmerDatum.exists_length_tiedSelmer_le`: the tied group is no longer than its dual,
  up to the local terms at the places of `S` prime to `ℓ`.

Notions from other files:
* `New.Selmer.SelmerDatum`: a lattice `T = O ^ n` with Galois action `T.ρ`, unramified outside the
  finite set `S = T.places ⊆ S₀`, a module `Z_w = T.Z w` of local cocycles for each `w ∣ ℓ`, and an
  element `γ_* = T.γ` that acts by a scalar. The local conditions `T.localRelations` are the linear
  relations that hold on the modules `Z_w`. The module `T / a` is `n → QuotSpan a`.
* `New.Selmer.SelmerDatum.tiedSelmer T R J x i a`: the cocycles with values in `T / a` that are
  unramified outside `S ∪ R ∪ R̄` and obey `T.classRelations` (the local conditions
  `T.localRelations` and vanishing at `γ_*`) and the ties of index `i` on `J`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J x`: a set `J` of auxiliary primes, which with their
  conjugates lie outside `S₀`. Here `(x v).1` holds a tame generator `γ_v` and a Frobenius element
  `φ_v` at `v ∈ J`, and `(x v).2 i` is the slope at `v` for the index `i`. The first prime `P₀ ∈ J`
  has slope `0` and `φ_{P₀} ∈ W`. Where the slope for `i` is not zero, `φ_v` and `φ_v^{-c}` satisfy
  the condition `V i`.
* `New.Selmer.tieRelations`: the ties `z(γ_w) = s • z(φ_w)` with slope `s` at the primes `w` of `J`
  and of `J̄`; `New.Selmer.unionWithConj S J` is the set `S ∪ J ∪ J̄`.
* `New.Selmer.localCocycles`: the restrictions to a decomposition group of the cocycles that obey
  given relations.
* `New.RelationSetting`: a finite Galois module with local conditions;
  `New.RelationSetting.relations` is the module of relations at split primes, in place of dual
  cocycles.

## Relation to the literature

See `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

namespace New.Selmer.SelmerDatum

open Module Matrix.Module Finset commutatorElement

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

/-- An element that acts trivially on `T / ℓ ^ M` fixes `T / a` for `a ∣ ℓ ^ M`. -/
lemma smul_eq_self_of_reduceModPow_eq_one (ha : a ∣ ℓ ^ M) {g : Gal(Ω/E)}
    (hg : reduceModPow ℓ M T.ρ g = 1) (b : n → QuotSpan a) : T.ρ g • b = b := by
  let : Module (QuotSpan (ℓ ^ M : O)) (QuotSpan a) :=
    IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  change reduceModPow ℓ M T.ρ g • b = b
  rw [hg, one_smul]

/-- For `a ∣ ℓ ^ M` the orbit map `g ↦ g • b` of a vector `b` of `T / a` is locally constant, as it
factors through the action on `T / ℓ ^ M`. -/
lemma isLocallyConstant_smul (ha : a ∣ ℓ ^ M) (b : n → QuotSpan a) :
    IsLocallyConstant fun g : Gal(Ω/E) ↦ T.ρ g • b := by
  let : Module (QuotSpan (ℓ ^ M : O)) (QuotSpan a) :=
    IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  change IsLocallyConstant fun g : Gal(Ω/E) ↦ reduceModPow ℓ M T.ρ g • b
  exact (T.isLocallyConstant M).comp fun B ↦ B • b

/-- The discrete Galois module `T / a`, for `a ∣ ℓ ^ M`. -/
abbrev reductionModule (ha : a ∣ ℓ ^ M) : DiscreteModule O Gal(Ω/E) :=
  letI : TopologicalSpace (QuotSpan a) := ⊥
  haveI : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  .of (actionRep O (n → QuotSpan a) T.ρ)
    (continuous_prod_of_discrete_right.2 fun b ↦ (T.isLocallyConstant_smul ha b).continuous)

/-- The kernel `U` of the action on `T / ℓ ^ M` and on the roots of unity of order `ℓ ^ N`. -/
def reductionKer (M N : ℕ) : OpenNormalSubgroup Gal(Ω/E) where
  toSubgroup := (reduceModPow ℓ M T.ρ).ker ⊓ (cyclotomicCharMod Ω (ℓ ^ N)).ker
  isOpen' := .inter (T.isLocallyConstant M {1}) isOpen_ker_cyclotomicCharMod.1
  isNormal' := inferInstanceAs (Subgroup.Normal (_ ⊓ _))

lemma mem_reductionKer {g : Gal(Ω/E)} :
    g ∈ T.reductionKer M N ↔ reduceModPow ℓ M T.ρ g = 1 ∧ cyclotomicCharMod Ω (ℓ ^ N) g = 1 :=
      Iff.rfl

/-- For `a ∣ ℓ ^ M`, every `g` in the group `T.reductionKer M N` acts trivially through `T.ρ` on
`n → QuotSpan a`, the reduction `T / a` with coordinates in `O / aO`. -/
lemma smul_eq_self_of_mem_reductionKer (ha : a ∣ ℓ ^ M) {g : Gal(Ω/E)} (hg : g ∈ T.reductionKer M N)
    (b : n → QuotSpan a) : T.ρ g • b = b :=
  T.smul_eq_self_of_reduceModPow_eq_one ha (T.mem_reductionKer.1 hg).1 b

/-- The group `T.sahGroup` generated by the commutators `[g, γ_*]` and `[g, γ_*^c]` acts
trivially on `T / ℓ ^ M` and on the roots of unity of order `ℓ ^ N`. -/
lemma mem_reductionKer_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    h ∈ T.reductionKer M N :=
  T.mem_reductionKer.2
    ⟨by simp [reduceModPow, ρ_eq_one_of_mem_sahGroup hh], map_eq_one_of_mem_sahGroup _ hh⟩

/-- Inertia at a prime outside `T.places` acts trivially on `T / ℓ ^ M` and on the roots of unity
of order `ℓ ^ N`. -/
lemma mem_reductionKer_of_mem_inertiaAbove {g : Gal(Ω/E)}
    (hg : g ∈ inertiaAbove (T.places : Set (FinPlace E))ᶜ) : g ∈ T.reductionKer M N := by
  have h_cyc : cyclotomicChar Ω ℓ g = 1 := cyclotomicChar_eq_one_of_mem_inertiaAbove
    (hg.imp fun _ hv ↦ ⟨fun h ↦ hv.1 (T.placesDividing_subset h), hv.2⟩)
  exact ⟨by simp [reduceModPow, T.unramified g hg], by simp [cyclotomicCharMod_prime_pow_eq, h_cyc]⟩

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- A function `c` obeys the ties of index `i` on `J` if and only if `c(γ_v) = s_v • c(φ_v)` and
`c(γ_v^{-c}) = s_v • c(φ_v^{-c})` for all `v ∈ J`. Here `γ_v` is `(x v).1.tameGenerator`, `φ_v` is
`(x v).1.frob`, `s_v = (x v).2 i` is the slope, and `g^{-c}` means `(conjGal g)⁻¹`, the case
`side = false` of `idOrConjInv side g`. -/
lemma mem_obeying_tieRelations_iff {q : ℕ} {x : FinPlace E → AuxPrimeData E q × (ι → O)}
    {c : Gal(Ω/E) → n → QuotSpan a} :
    c ∈ obeying (tieRelations J x i) (QuotSpan a) ↔ ∀ v ∈ J, ∀ side : Bool,
      c (idOrConjInv side (x v).1.tameGenerator) =
        (x v).2 i • c (idOrConjInv side (x v).1.frob) := by
  rw [mem_obeying, tieRelations, Set.forall_mem_range]
  simp [sub_eq_zero]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `a ∣ ℓ ^ M`. Then the coboundary of `b ∈ T / a` obeys the ties on `J`: the tame generators `γ_v`
fix `T / a`, and so do the Frobenius elements `φ_v` at the primes whose slope `s_v` is not zero. -/
lemma coboundary_mem_obeying_tieRelations (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (ha : a ∣ ℓ ^ M)
    (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈ obeying (tieRelations J x i) (QuotSpan a) := by
  refine mem_obeying_tieRelations_iff.2 fun v hvJ side ↦ ?_
  obtain ⟨hv : v ∉ S₀, -, -, hv_conj : star v ∉ S₀⟩ := hp.auxiliary v hvJ
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) v (x v).1 := hp.isAuxPrimeDataAt v hvJ
  have h_mem : idOrConjInv side (x v).1.tameGenerator ∈
      inertiaAbove (T.places : Set (FinPlace E))ᶜ :=
    idOrConjInv_mem_inertiaAbove (S := (T.places : Set (FinPlace E))ᶜ) h_aux.isPlaceOver
      h_aux.tame_gen.1 ⟨fun h ↦ hv (T.subset h), fun h ↦ hv_conj (T.subset h)⟩ side
  have hγ : T.ρ (idOrConjInv side (x v).1.tameGenerator) = 1 := T.unramified _ h_mem
  by_cases h_slope : (x v).2 i = 0
  · simp [hγ, h_slope]
  · have hφ : T.ρ (idOrConjInv side (x v).1.frob) • b = b :=
      T.smul_eq_self_of_reduceModPow_eq_one ha
        ((hV _).1 (hp.apply_idOrConjInv_of_slope_ne_zero hvJ h_slope side)) b
    simp [hγ, hφ]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `a ∣ ℓ ^ M`. Then the coboundary of `b ∈ T / a` is a cocycle unramified outside `T.places` that
obeys the local conditions `T.localRelations` and the ties on `J`. -/
lemma coboundary_mem_selmerModule (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (ha : a ∣ ℓ ^ M)
    (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈
      selmerModule T.ρ T.places (T.localRelations ∪ tieRelations J x i) (QuotSpan a) := by
  refine mem_selmerModule_iff.2 ⟨fun g h ↦ by simp [mul_smul, smul_sub],
    fun g hg ↦ by simp [T.unramified g hg], mem_obeying.2 ?_,
    (T.isLocallyConstant_smul ha b).sub (.const b)⟩
  rintro f (hf | hf)
  · exact mem_obeying.1 (T.coboundary_mem_obeying_localRelations a b) f hf
  · exact mem_obeying.1 (T.coboundary_mem_obeying_tieRelations hp hV ha b) f hf

/-- Let `J` be a set of tied primes with first prime `P₀`, and let `z` be in the Selmer group modulo
`a` that may ramify at `T.places ∪ R ∪ R̄` and obeys the ties on `J`. Then `z` vanishes at the tame
generator `γ_{P₀}` (`side = true`) and at `γ_{P₀}^{-c}` (`side = false`), as `s_{P₀} = 0`. -/
lemma apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a)
    (side : Bool) :
    z (idOrConjInv side (x P₀).1.tameGenerator) = 0 := by
  obtain ⟨-, -, h_obeys, -⟩ := mem_selmerModule_iff.1 hz
  simpa [hp.first_slope] using mem_obeying.1 h_obeys _ (.inr ⟨(⟨P₀, hp.first_mem⟩, side), rfl⟩)

open scoped Classical in
/-- Let `J` be a set of tied primes with first prime `P₀`, let `a ∣ ℓ ^ M`, and let `z` be in the
Selmer group modulo `a` that may ramify at `S ∪ R ∪ R̄`, for `S = T.places`, and obeys the ties on
`J`. Then `P₀` can be removed from `R`: the cocycle `z` is unramified outside `S ∪ I ∪ Ī`, where
`I = R \ {P₀}`, and obeys the same relations, namely the ties and `T.classRelations` (the local
conditions `T.localRelations` and vanishing at `γ_* = T.γ`). -/
lemma mem_selmerModule_erase (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) :
    z ∈ selmerModule T.ρ (unionWithConj T.places (R.erase P₀))
      (T.classRelations ∪ tieRelations J x i) (QuotSpan a) := by
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hz .rfl fun v hv ↦ ?_
  obtain ⟨hvS, hv₀⟩ : v ∉ T.places ∧ (v = P₀ ∨ v = star P₀) := by
    grind only [unionWithConj, = mem_union, = mem_image, = mem_erase, = Set.mem_sdiff, = mem_coe]
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) P₀ (x P₀).1 :=
    hp.isAuxPrimeDataAt P₀ hp.first_mem
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 :=
    fun g ⟨u, hu, h_inertia⟩ ↦ T.unramified g ⟨u, by simp_all, h_inertia⟩
  obtain ⟨-, -, h_tame : h_aux.isPlaceOver.tameGenerator = (x P₀).1.tameGenerator⟩ :=
    h_aux.tame_gen
  obtain ⟨side, B, -, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_aux.isPlaceOver h_aux.notMem h_unr hv₀
  rw [h_tame] at h_side
  exact (h_side z hz (T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz side)).1

open scoped Classical in
/-- The setting of global duality for the tied Selmer group modulo `a`: the module `T / a`, the
primes `T.places ∪ I ∪ Ī` with `I = J \ {P₀}` and the places `A v` above them, and the kernel `U` of
the action on `T / ℓ ^ M` and on the `ℓ ^ N`-th roots of unity. The allowed local cocycles at `v`
are the restrictions of the global cocycles that obey the local conditions `T.localRelations` and
the ties on `J`.

That `J` is a set of tied primes (`hp`) means: `J` is a finite set of primes of `E` that lie, with
their conjugates, outside the finite set `S₀ ⊇ T.places`. At `v ∈ J`, `(x v).1` holds a tame
generator `γ_v` of inertia, a Frobenius element `φ_v` and a character to `ℤ / ℓ ^ N`, and
`s_v = (x v).2 i` in `O` is the slope for the index `i`. The first prime `P₀ ∈ J` has slope `0` and
`φ_{P₀} ∈ W`, and `V i` holds at `φ_v` and `φ_v^{-c}` if `s_v ≠ 0`, where `g^{-c} = (c g c)⁻¹` for
complex conjugation `c`. The ties on `J` are the relations `z(γ_v) = s_v • z(φ_v)` and
`z(γ_v^{-c}) = s_v • z(φ_v^{-c})` for `v ∈ J`. -/
def tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    RelationSetting (T.reductionModule ha) (ℓ ^ N) where
  nsmul_eq_zero b := funext fun j ↦ nsmul_quot_eq_zero (ha.trans (pow_dvd_pow _ hN.le)) (b j)
  subgroup := T.reductionKer M N
  apply_eq_of_mem _ hg := T.smul_eq_self_of_mem_reductionKer ha hg
  cyclotomicCharMod_eq_one _ hg := (T.mem_reductionKer.1 hg).2
  notMem_of_isComplexConj hc := hc.false_of_isTotallyComplex.elim
  ρ_eq_one_of_isComplexConj hc := hc.false_of_isTotallyComplex.elim
  localPrimes := unionWithConj T.places (J.erase P₀)
  unramified g := fun ⟨v, hv, h_inertia⟩ ↦ LinearMap.ext fun b ↦ by
    change T.ρ g • b = b
    rw [T.unramified g ⟨v, fun h ↦ hv (mem_union_left _ h), h_inertia⟩, one_smul]
  place v := A v
  isPlaceOver v := (A v).property
  allowed v := localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v) (QuotSpan a)
  coboundary_le := by
    rintro v - z ⟨b, hb⟩
    exact ⟨fun g ↦ T.ρ g • b - b, mem_selmerModule_of_subset
      (T.coboundary_mem_selmerModule hp hV ha b) .rfl (Set.subset_univ _), hb⟩

open scoped Classical in
/-- Let `J` be a set of tied primes with first prime `P₀`, where `V i g` says that `g` acts
trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over each prime `v`.
Put `S' = T.places ∪ I ∪ Ī` with `I = J \ {P₀}`. Let `c` be a locally constant cocycle with values
in `T / a` that is unramified outside a set `S ⊆ S' ∪ P` and obeys relations `K` containing the
local conditions `T.localRelations` and the ties on `J`. Then `c` lies in the group `Z(P)` of
`T.tiedSetting`: the cocycles unramified outside `S' ∪ P` that agree on the decomposition group at
`A v`, for each `v ∈ S'`, with a cocycle that obeys the local conditions and the ties. -/
lemma mem_cocycles_tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v})
    {S P : Set (FinPlace E)} {K : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {c : Gal(Ω/E) → n → QuotSpan a} (hc : c ∈ selmerModule T.ρ S K (QuotSpan a))
    (hK : T.localRelations ∪ tieRelations J x i ⊆ K)
    (hS : S ⊆ unionWithConj T.places (J.erase P₀) ∪ P) :
    c ∈ (T.tiedSetting hp hV hN ha A).cocycles P :=
  letI : TopologicalSpace (QuotSpan a) := ⊥
  haveI : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  mem_selmerZ1_of_mem_selmerModule hc hK hS

/-- Let `J` be a set of tied primes with first prime `P₀`, where `V i g` says that `g` acts
trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over each prime `v`.
Then the absolute norm `q = P₀.q` of the prime `P₀` can be avoided in the setting `T.tiedSetting`:
it is prime to `ℓ ^ N`, no prime of `T.places ∪ I ∪ Ī` with `I = J \ {P₀}` divides it, and the
inertia groups above the primes of `E` that divide it lie in the kernel `T.reductionKer M N` of the
action on `T / ℓ ^ M` and on the `ℓ ^ N`-th roots of unity. -/
lemma tiedSetting_avoids (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    (T.tiedSetting hp hV hN ha A).Avoids P₀.q := by
  classical
  have h_places_notMem {v : FinPlace E} (hv : v ∈ T.places) : v ∉ placesDividing E P₀.q :=
    hp.notMem_placesDividing v (.inl (T.subset hv))
  have h_later {v : FinPlace E} (hv : v ∈ J.erase P₀) : v ∉ placesDividing E P₀.q :=
    hp.notMem_placesDividing v (.inr (mem_erase.1 hv).symm)
  refine ⟨(hp.isAuxPrimeDataAt P₀ hp.first_mem).norm_modEq.coprime_of_modEq_one.symm,
    fun v (hv : v ∈ unionWithConj T.places (J.erase P₀)) ↦ ?_,
    fun v hv B hB g hg ↦
      T.mem_reductionKer_of_mem_inertiaAbove ⟨v, fun h ↦ h_places_notMem h hv, B, hB, hg⟩⟩
  simp only [unionWithConj, mem_union, mem_image] at hv
  obtain hv | hv | ⟨w, hw, rfl⟩ := hv
  exacts [h_places_notMem hv, h_later hv, mt star_mem_placesDividing.1 (h_later hw)]

open scoped Classical in
/-- The dual `Sel^*(J)` of the tied Selmer group modulo `a`, given as the module of relations off
`R \ {P₀, P̄₀}`, for a finite set `R` of primes. These are the equivariant homomorphisms from
`U = T.reductionKer M N` to the character module of `T / a` that are unramified outside that set, so
at `P₀` and `P̄₀`, and satisfy the reciprocity law at split primes outside it. -/
abbrev dualSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E)) :
    Submodule O (Gal(Ω/E) → CharacterModule (n → QuotSpan a)) :=
  (T.tiedSetting hp hV hN ha A).relations (R \ {P₀, star P₀})

/-- Let `J` be a set of tied primes, let `a ∣ ℓ ^ M`, and let `v ∉ T.places` be a prime of `J` or
the conjugate of one. At a suitable place `B` over `v`, the module of local cocycles that obey the
local conditions `T.localRelations` and the ties on `J` is no longer than `T / a`: such a cocycle is
determined by its value at `φ_v` if `v ∈ J`, or at `φ_w^{-c}` if `v = w̄` with `w ∈ J`. -/
lemma exists_length_localCocycles_tied_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {v : FinPlace E} (hv : v ∈ unionWithConj T.places J) (hvS : v ∉ T.places) :
    ∃ B : ClosurePlace, IsPlaceOver B v ∧
      length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a)) ≤
        length O (n → QuotSpan a) := by
  classical
  obtain ⟨w, hw, hvw⟩ : ∃ w ∈ J, v = w ∨ v = star w := by
    grind only [unionWithConj, = mem_union, = mem_image]
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 :=
    fun g ⟨u, hu, h_inertia⟩ ↦ T.unramified g ⟨u, by simp_all, h_inertia⟩
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) w (x w).1 := hp.isAuxPrimeDataAt w hw
  obtain ⟨-, -, h_tame : h_aux.isPlaceOver.tameGenerator = (x w).1.tameGenerator⟩ :=
    h_aux.tame_gen
  obtain ⟨side, B, hB, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_aux.isPlaceOver h_aux.notMem h_unr hvw
  rw [h_tame] at h_side
  let Z : Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
    selmerModule T.ρ .univ (T.localRelations ∪ tieRelations J x i) (QuotSpan a)
  -- A tied cocycle that vanishes at the Frobenius element vanishes at the tame generator, so on
  -- the whole decomposition group.
  have h_detects : ∀ c ∈ Z, c (idOrConjInv side (x w).1.frob) = 0 →
      ∀ g : decompGroup Gal(Ω/E) B, c g = 0 := by
    intro c hc hφ
    obtain ⟨-, -, h_obeys : c ∈ obeying (tieRelations J x i) (QuotSpan a), -⟩ :=
      mem_selmerModule_iff.1 (mem_selmerModule_of_subset hc Set.subset_union_right .rfl)
    have hγ : c (idOrConjInv side (x w).1.tameGenerator) = 0 := by
      rw [mem_obeying_tieRelations_iff.1 h_obeys w hw side, hφ, smul_zero]
    exact (h_side c hc hγ).2 _ h_aux.isFrob hφ
  refine ⟨B, hB, ?_⟩
  let res : (Gal(Ω/E) → n → QuotSpan a) →ₗ[O] decompGroup Gal(Ω/E) B → n → QuotSpan a :=
    .funLeft O _ (decompGroup Gal(Ω/E) B).subtype
  calc length O (Z.map res) = relLength Z (LinearMap.ker res) := (relLength_ker Z res).symm
    _ ≤ relLength (⊤ : Submodule O (n → QuotSpan a)) ⊥ :=
        relLength_le_of_mapsTo (.proj (idOrConjInv side (x w).1.frob)) (fun _ _ ↦ Submodule.mem_top)
          fun c hc hφ ↦ funext (h_detects c hc hφ)
    _ = length O (n → QuotSpan a) := by rw [relLength_bot, length_top]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `M < N` and `a ∣ ℓ ^ M`. Put `S = T.places`. Let `Sel(J) = T.tiedSelmer J J x i a` be the module
of cocycles with values in `T / a` that are unramified outside `S ∪ J ∪ J̄`, vanish at `γ_* = T.γ`
and obey the local conditions `T.localRelations` and the ties on `J`. Let
`Z(∅) = (T.tiedSetting hp hV hN ha A).cocycles ∅`. Then `len (T / a) + len Sel(J) ≤ len Z(∅)`. -/
lemma length_add_length_tiedSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    length O (n → QuotSpan a) + length O (T.tiedSelmer J J x i a) ≤
      length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) := by
  classical
  let Z : Submodule O (Gal(Ω/E) → n → QuotSpan a) := (T.tiedSetting hp hV hN ha A).cocycles ∅
  let ev : (Gal(Ω/E) → n → QuotSpan a) →ₗ[O] n → QuotSpan a := .proj T.γ
  have h_onto : Z.map ev = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y ↦ ?_
    obtain ⟨b, rfl⟩ := T.bijective_γ_smul_sub.surjective y
    exact Submodule.mem_map_of_mem (f := ev) <| T.mem_cocycles_tiedSetting hp hV hN ha A
      (T.coboundary_mem_selmerModule hp hV ha b) .rfl fun _ hv ↦ .inl (mem_union_left _ hv)
  -- A tied class is unramified at the first prime and its conjugate.
  have h_ker : T.tiedSelmer J J x i a ≤ Z ⊓ LinearMap.ker ev := fun c hc ↦
    ⟨T.mem_cocycles_tiedSetting hp hV hN ha A (T.mem_selmerModule_erase hp ha hc)
      (Set.union_subset_union_left _ Set.subset_union_left) Set.subset_union_left,
      T.apply_γ_eq_zero hc⟩
  calc length O (n → QuotSpan a) + length O (T.tiedSelmer J J x i a)
      ≤ length O (n → QuotSpan a) + length O ↥(Z ⊓ LinearMap.ker ev) :=
        add_le_add_right (length_mono h_ker) _
    _ = relLength Z (LinearMap.ker ev) + length O ↥(Z ⊓ LinearMap.ker ev) := by
        rw [relLength_ker, h_onto, length_top]
    _ = length O Z := relLength_add_length_inf Z (LinearMap.ker ev)

open scoped Classical in
/-- A case of the Greenberg–Wiles inequality. Let `J` be a set of tied primes, where `V i g` says
that `g` acts trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over
each prime `v`. Put `S' = T.places ∪ I ∪ Ī` with `I = J \ {P₀}`. For a suitable finite set `R` of
primes, `len Z(∅) + (#S' + f) len (T / a) ≤ len Sel^* + len (T / a) + ∑_{v ∈ S'} len L_v`. Here
`L_v` is the module of restrictions to the decomposition group at `A v` of the cocycles that obey
the local conditions `T.localRelations` and the ties on `J`, and `Z(∅)` is the module of cocycles
with values in `T / a`, unramified outside `S'`, whose restriction at `A v` lies in `L_v` for all
`v ∈ S'`. Further, `f` is the number of infinite places of `E` and `Sel^*` is the dual Selmer module
`T.dualSelmer` of relations off `R \ {P₀, P̄₀}`. -/
lemma exists_length_cocycles_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    ∃ R : Finset (FinPlace E),
      length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) +
          (#(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E) •
            length O (n → QuotSpan a) ≤
        length O (T.dualSelmer hp hV hN ha A R) + length O (n → QuotSpan a) +
          ∑ v ∈ unionWithConj T.places (J.erase P₀),
            length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v)
              (QuotSpan a)) := by
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  let D : RelationSetting (T.reductionModule ha) (ℓ ^ N) := T.tiedSetting hp hV hN ha A
  let d : ℕ := #(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E
  -- The element `γ_*` fixes the roots of unity, is central modulo `D.subgroup` and fixes no nonzero
  -- vector.
  have h_comm (g : Gal(Ω/E)) : ⁅T.γ, g⁆ ∈ D.subgroup := by
    rw [← commutatorElement_inv]
    exact inv_mem (T.mem_reductionKer_of_mem_sahGroup (T.commutator_γ_mem g))
  have h_fix (b : n → QuotSpan a) (hb : T.ρ T.γ • b = b) : b = 0 :=
    T.bijective_γ_smul_sub.injective (by simp [hb])
  have : NeZero P₀.q := ⟨P₀.one_lt_q.ne_bot⟩
  obtain ⟨R, -, h_avoid, h_card :
      Nat.card (D.cocycles ∅) * Nat.card (n → QuotSpan a) ^ d ≤
        Nat.card (D.relations R) * Nat.card (n → QuotSpan a) *
          ∏ v ∈ D.localPrimes, Nat.card (D.localCocycles v)⟩ :=
    D.exists_card_cocycles_le hN.ne_bot T.cyclotomicChar_γ h_comm h_fix
      (T.tiedSetting_avoids hp hV hN ha A)
  have hP₀ : P₀ ∈ placesDividing E P₀.q := P₀.1.absNorm_mem
  have hR : R \ {P₀, star P₀} = R := by
    simpa using And.intro (mt (h_avoid _) (not_not.2 hP₀))
      (mt (h_avoid _) (not_not.2 (star_mem_placesDividing.2 hP₀)))
  refine ⟨R, ?_⟩
  rw [dualSelmer, hR]
  -- Write both sides as orders of modules and pass to lengths.
  have h_prod : Nat.card (D.cocycles ∅ × (Fin d → n → QuotSpan a)) ≤
      Nat.card ((D.relations R × (n → QuotSpan a)) × ∀ v : D.localPrimes, D.localCocycles v) := by
    rwa [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.card_pi (α := D.localPrimes), prod_coe_sort D.localPrimes fun v ↦
        Nat.card (D.localCocycles v)]
  have : Finite (D.cocycles ∅) :=
    (selmerZ1.finite_unramified_cocycles (T.reductionModule ha)
      (D.localPrimes.finite_toSet.union Set.finite_empty)).subset inf_le_left
  calc length O (D.cocycles ∅) + d • length O (n → QuotSpan a)
      = length O (D.cocycles ∅ × (Fin d → n → QuotSpan a)) := by simp [length_prod]
    _ ≤ length O ((D.relations R × (n → QuotSpan a)) × ∀ v : D.localPrimes, D.localCocycles v) :=
        length_le_of_card_le ℓ h_prod
    _ = length O (D.relations R) + length O (n → QuotSpan a) +
          ∑ v ∈ D.localPrimes, length O (D.localCocycles v) := by
        rw [length_prod, length_prod, length_pi_of_fintype O (ι := D.localPrimes),
          sum_coe_sort D.localPrimes fun v ↦ length O (D.localCocycles v)]
    _ ≤ _ := add_le_add_right (sum_le_sum fun v _ ↦ length_mono inf_le_left) _

/-- The modules of local cocycles with values in `T / a` that obey the local conditions, at the
places above `ℓ`, have total length at most `(#{w ∣ ℓ} + f) len (T / a)`, where `f` is the number of
infinite places. Indeed, the module at `w` has length at most `rk Z_w · len (O / a)` for the module
`Z_w = T.Z w` of the datum, and the datum has `∑_w rk Z_w ≤ (#{w ∣ ℓ} + f) rk T`. -/
lemma sum_length_localCocycles_placesDividing_le (a : O) :
    ∑ w : placesDividing E ℓ, length O (localCocycles T.ρ T.localRelations (placeOver w.1)
      (QuotSpan a)) ≤
      (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) • length O (n → QuotSpan a) :=
  calc ∑ w : placesDividing E ℓ, length O
         (localCocycles T.ρ T.localRelations (placeOver w.1) (QuotSpan a))
      ≤ ∑ w : placesDividing E ℓ, finrank O (T.Z w) * length O (QuotSpan a) :=
        sum_le_sum fun w _ ↦ T.length_localCocycles_le_finrank_mul a w
    _ ≤ ((Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) * Fintype.card n : ℕ) *
          length O (QuotSpan a) := by
        rw [← sum_mul, ← Nat.cast_sum]
        exact mul_le_mul_left (Nat.cast_le.2 T.sum_finrank_Z_le) _
    _ = (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) • length O (n → QuotSpan a) := by
        rw [length_pi_of_fintype, sum_const, card_univ, smul_smul, nsmul_eq_mul]

/-- For `a ≠ 0`, the modules of local cocycles with values in `T / a` that obey the local
conditions, at the fixed places above the primes of `S = T.places`, have total length at most
`(#S + f) len (T / a) + lt_S(T)`. Here `f` is the number of infinite places and
`lt_S(T) = T.placesTerm` is the sum over the places of `S` prime to `ℓ` of the local terms, the
largest excess of the length of the local cocycles over that of `T / a` as `a ≠ 0` varies. -/
lemma sum_length_localCocycles_placeOver_le (ha : a ≠ 0) :
    ∑ v ∈ T.places, length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a)) ≤
      (#T.places + Core.numInfPlaces E) • length O (n → QuotSpan a) + T.placesTerm := by
  classical
  let lenQuot : ℕ∞ := length O (n → QuotSpan a)
  let lenLocal (v : FinPlace E) : ℕ∞ :=
    length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a))
  let Sℓ : Finset (FinPlace E) := {v ∈ T.places | v ∈ placesDividing E ℓ}
  let SPrimeToℓ : Finset (FinPlace E) := {v ∈ T.places | v ∉ placesDividing E ℓ}
  have h_above : ∑ v ∈ Sℓ, lenLocal v ≤ (#Sℓ + Core.numInfPlaces E) • lenQuot := by
    have hSℓ (v : FinPlace E) : v ∈ Sℓ ↔ v ∈ placesDividing E ℓ :=
      mem_filter.trans (and_iff_right_of_imp fun hv ↦ T.placesDividing_subset hv)
    rw [sum_subtype Sℓ hSℓ lenLocal, ← Fintype.card_of_subtype Sℓ hSℓ]
    exact T.sum_length_localCocycles_placesDividing_le a
  -- At a place prime to `ℓ` all classes are allowed, and the local term bounds their excess.
  have h_other : ∑ v ∈ SPrimeToℓ, lenLocal v ≤ #SPrimeToℓ • lenQuot + T.placesTerm := by
    rw [← sum_const, placesTerm, placeTerms, ← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    have h_drop : lenLocal v ≤ length O (localCocycles T.ρ ∅ (placeOver v) (QuotSpan a)) :=
      length_mono (Submodule.map_mono fun _ hc ↦
        mem_selmerModule_of_subset hc (Set.empty_subset _) .rfl)
    refine h_drop.trans (tsub_le_iff_left.1 ?_)
    exact le_iSup₂_of_le a ha le_rfl
  calc ∑ v ∈ T.places, lenLocal v = ∑ v ∈ Sℓ, lenLocal v + ∑ v ∈ SPrimeToℓ, lenLocal v :=
        (sum_filter_add_sum_filter_not T.places _ lenLocal).symm
    _ ≤ (#Sℓ + Core.numInfPlaces E) • lenQuot + (#SPrimeToℓ • lenQuot + T.placesTerm) :=
        add_le_add h_above h_other
    _ = (#T.places + Core.numInfPlaces E) • lenQuot + T.placesTerm := by
        rw [← card_filter_add_card_filter_not (s := T.places) (· ∈ placesDividing E ℓ)]
        simp only [add_nsmul, Sℓ, SPrimeToℓ]
        abel

open scoped Classical in
/-- Let `J` be a set of tied primes with first prime `P₀` and let `a ∣ ℓ ^ M`. Put `S' = S ∪ I ∪ Ī`
with `S = T.places` and `I = J \ {P₀}`. For suitable places `A v` over the primes `v`, the modules
at `A v`, for `v ∈ S'`, of local cocycles that obey the local conditions `T.localRelations` and the
ties on `J` have total length at most `(#S' + f) len (T / a) + lt_S(T)`. Here `f` is the number of
infinite places of `E` and `lt_S(T) = T.placesTerm` is the sum of the local terms at the places of
`S` prime to `ℓ`. -/
lemma exists_sum_length_localCocycles_tied_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (ha : a ∣ ℓ ^ M) :
    ∃ A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v},
      ∑ v ∈ unionWithConj T.places (J.erase P₀),
          length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v) (QuotSpan a)) ≤
        (#(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E) • length O (n → QuotSpan a) +
          T.placesTerm := by
  let lenQuot : ℕ∞ := length O (n → QuotSpan a)
  let lenLocal (B : ClosurePlace) : ℕ∞ :=
    length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a))
  let S' : Finset (FinPlace E) := unionWithConj T.places (J.erase P₀)
  -- Above `S` take the fixed places, and above `I ∪ Ī` the places of the ties.
  have h_places (v : FinPlace E) : ∃ B : {B : ClosurePlace // IsPlaceOver B v},
      (v ∈ T.places → B = placeOver v) ∧ (v ∈ S' \ T.places → lenLocal B ≤ lenQuot) := by
    by_cases hv : v ∈ S' \ T.places
    · obtain ⟨B, hB, h_le⟩ := T.exists_length_localCocycles_tied_le (x := x) (i := i) hp ha
        (v := v) (by grind) (mem_sdiff.1 hv).2
      exact ⟨⟨B, hB⟩, by grind, fun _ ↦ h_le⟩
    · exact ⟨⟨placeOver v, v.isPlaceOver_placeOver⟩, by grind⟩
  choose A hA h_tied using h_places
  refine ⟨A, ?_⟩
  -- On `S` the ties only shrink the modules of local cocycles.
  have h_shrink (v : FinPlace E) (hv : v ∈ T.places) :
      lenLocal (A v) ≤
        length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a)) := by
    rw [hA v hv]
    exact length_mono (Submodule.map_mono fun _ hc ↦
      mem_selmerModule_of_subset hc Set.subset_union_left .rfl)
  have h_S : ∑ v ∈ T.places, lenLocal (A v) ≤
      (#T.places + Core.numInfPlaces E) • lenQuot + T.placesTerm :=
    (sum_le_sum h_shrink).trans
      (T.sum_length_localCocycles_placeOver_le (ne_zero_of_dvd_ne_zero (NeZero.ne _) ha))
  have h_sub : T.places ⊆ S' := subset_union_left
  calc ∑ v ∈ S', lenLocal (A v)
      = ∑ v ∈ S' \ T.places, lenLocal (A v) + ∑ v ∈ T.places, lenLocal (A v) :=
        (sum_sdiff h_sub).symm
    _ ≤ #(S' \ T.places) • lenQuot + ((#T.places + Core.numInfPlaces E) • lenQuot + T.placesTerm) :=
        add_le_add ((sum_le_sum h_tied).trans_eq (sum_const lenQuot)) h_S
    _ = (#S' + Core.numInfPlaces E) • lenQuot + T.placesTerm := by
        simp only [← card_sdiff_add_card_eq_card h_sub, add_nsmul, add_assoc]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `M < N` and `a ∣ ℓ ^ M`. Put `S = T.places`. Let `Sel(J) = T.tiedSelmer J J x i a` be the module
of cocycles with values in `T / a` that are unramified outside `S ∪ J ∪ J̄` (first argument `J`),
vanish at `γ_* = T.γ` and obey the local conditions `T.localRelations` and the ties on `J` (second
argument `J`). For suitable places `A v` of `Ω` over the primes `v` and a finite set `R` of primes,
`Sel(J)` is no longer than its dual `T.dualSelmer`, up to the sum `T.placesTerm` of the local terms
at the places of `S` prime to `ℓ`. -/
theorem exists_length_tiedSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M) :
    ∃ (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E)),
      length O (T.tiedSelmer J J x i a) ≤
        length O (T.dualSelmer hp hV hN ha A R) + T.placesTerm := by
  classical
  -- Bound the local modules in the Greenberg–Wiles inequality and pass from cocycles to classes.
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  let lenQuot : ℕ∞ := length O (n → QuotSpan a)
  let S' : Finset (FinPlace E) := unionWithConj T.places (J.erase P₀)
  let d : ℕ := #S' + Core.numInfPlaces E
  let lenLocal (B : ClosurePlace) : ℕ∞ :=
    length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a))
  obtain ⟨A, h_local : ∑ v ∈ S', lenLocal (A v) ≤ d • lenQuot + T.placesTerm⟩ :=
    T.exists_sum_length_localCocycles_tied_le hp ha
  obtain ⟨R, h_formula⟩ := T.exists_length_cocycles_le hp hV hN ha A
  refine ⟨A, R, ?_⟩
  -- Cancel the finite length of `(T / a) ^ (1 + d)`.
  have h_fin : lenQuot + d • lenQuot ≠ ⊤ := by
    rw [← succ_nsmul', nsmul_eq_mul]
    exact WithTop.mul_ne_top (ENat.natCast_ne_top _) length_ne_top
  refine (ENat.add_le_add_iff_left h_fin).1 ?_
  calc lenQuot + d • lenQuot + length O (T.tiedSelmer J J x i a)
      = lenQuot + length O (T.tiedSelmer J J x i a) + d • lenQuot := by abel
    _ ≤ length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) + d • lenQuot :=
        add_le_add_left (T.length_add_length_tiedSelmer_le hp hV hN ha A) _
    _ ≤ length O (T.dualSelmer hp hV hN ha A R) + lenQuot + ∑ v ∈ S', lenLocal (A v) := h_formula
    _ ≤ length O (T.dualSelmer hp hV hN ha A R) + lenQuot + (d • lenQuot + T.placesTerm) :=
        add_le_add_right h_local _
    _ = lenQuot + d • lenQuot + (length O (T.dualSelmer hp hV hN ha A R) + T.placesTerm) := by abel

end New.Selmer.SelmerDatum

end

end GrhPort6

-- New.Congruences.Selmer.Mirror
section GrhPort7

/-!
# Reciprocity at conjugate primes

Given a tied class `z` of full order whose Frobenius values at all new auxiliary primes are tame
values, one attaches to each member `y` of the dual group a `G`-map `η : T / a → (T / a)^{*c}` with
`η(z(h)) = y(h^c)` on `H`, which determines `y`. Here `G = Gal(Ω/E)`, `T / a` is the lattice modulo
`a`, `g^c = New.conjGal g` is the conjugate of `g` by complex conjugation, and `(T / a)^{*c}` is
the Cartier dual of `T / a` with `g` acting through `g^c`. The proof shows that the form
`Ψ(h, h') = ⟨z(h), y(h')⟩ - ⟨z(h'^c), y(h^c)⟩` vanishes on `H × H`.

* `New.Selmer.SelmerDatum.exists_isNewAuxiliaryPrime`: there are new auxiliary primes whose
  Frobenius element is near any element of `γ₀ H`, where `γ₀` is the tame generator at the first
  prime.
* `New.Selmer.SelmerDatum.mirrorForm_self_eq_zero`: first step, `Ψ(h, h) = 0` by reciprocity.
* `New.Selmer.SelmerDatum.mirrorForm_eq_zero`: second step, `Ψ = 0` by conjugation with `γ_*`.
* `New.Selmer.SelmerDatum.exists_linearMap_apply_eq_dualSelmer_conj`: third step, the map `η`.
* `New.Selmer.SelmerDatum.length_dualSelmer_le`: the dual group has length at most `globalTerm(T)`.

Notions from other files:
* `New.Selmer.SelmerDatum`: a lattice `T = O ^ n` with Galois action `T.ρ`, local conditions and an
  inertial element `γ_* = T.γ` that acts by a scalar; `T.tiedSelmer` is its tied Selmer group.
* `New.Selmer.SelmerDatum.reductionKer`, `New.Selmer.SelmerDatum.sahGroup`: the kernel `U` of the
  action on `T / ℓ ^ M` and `μ_{ℓ ^ N}`, and the group `H` generated by all `[g, γ_*]` and
  `[g, γ_*^c]`.
* `New.Selmer.SelmerDatum.dualSelmer`: the dual of the tied Selmer group, formed for a finite set
  `R` of primes. Its members are equivariant homomorphisms from `U` to the characters
  `T / a → ℚ/ℤ`, extended by zero to `Gal(Ω/E)`, that are unramified outside `R \ {P₀, P̄₀}` and
  satisfy reciprocity at split primes outside that set.
* `New.Selmer.IsTiedPrimes`: says that `J` is a set of auxiliary primes with data `x` (place,
  Frobenius element, tame generator, character, slopes). It has a first prime `P₀`, whose Frobenius
  element lies in `W` and whose slopes are `0`, so that tied classes are unramified there.
-/

noncomputable section

namespace New.Selmer

open Module Matrix.Module Finset Subgroup commutatorElement

/-- Let the place `B` of `Ω` lie over the prime `P` of `E`, and let `δ` be a normalised tame
generator at `B`: it is inertial at `B` and multiplies an `m`-th root of a uniformiser by the fixed
primitive `m`-th root of unity. Then `δ^{-c} = (conjGal δ)⁻¹` is a normalised tame generator at the
conjugate place. -/
lemma isTameGeneratorFor_conjGal_inv {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {m : ℕ} [NeZero m]
    {B : ClosurePlace} {P : FinPlace E} (hB : IsPlaceOver B P) {δ : Gal(Ω/E)}
    (hδ : IsTameGeneratorFor (K := E) m B δ) :
    IsTameGeneratorFor (K := E) m (conjPlace B) (conjGal δ)⁻¹ := by
  obtain ⟨hδ_inertia, ϖ, r, hϖ, hr, hδr⟩ : δ ∈ inertiaGroup Gal(Ω/E) B ∧
      ∃ (ϖ : Eˣ) (r : DiscreteUnits Ω), IsUniformiser B (ϖ : E) ∧
        m • r = DiscreteUnits.ofBase Gal(Ω/E) Ω (Additive.ofMul ϖ) ∧
        unitsRep δ r - r = (rootPowHom Ω m).1 1 := hδ
  -- Conjugate the uniformiser `ϖ` and the root `δ r`, which `δ⁻¹` moves back to `r`; conjugation
  -- inverts the root of unity.
  refine ⟨by simpa using hδ_inertia, star ϖ, unitsRep cmConj (unitsRep δ r), ?_, ?_, ?_⟩
  · simpa [hB.conjPlace_star.isUniformiser_iff, hB.isUniformiser_iff] using hϖ
  · simp [← map_nsmul, hr, DiscreteUnits.ext_iff]
  · have h_back : unitsRep (conjGal δ)⁻¹ (unitsRep cmConj (unitsRep δ r)) = unitsRep cmConj r := by
      rw [← map_inv conjGal]
      simp [DiscreteUnits.ext_iff, conjGal]
    have h_inv : unitsRep cmConj ((rootPowHom Ω m).1 1) = -(rootPowHom Ω m).1 1 := by
      simp [← map_cyclotomicCharMod_mul, isComplexConj_cmConj.cyclotomicCharMod_eq_neg_one]
    rw [h_back, ← neg_sub, ← map_sub, hδr, h_inv, neg_neg]

lemma characterModule_add_apply {X : Type*} [AddCommGroup X] (f f' : CharacterModule X) (u : X) :
    (f + f') u = f u + f' u := rfl

lemma characterModule_zero_apply {X : Type*} [AddCommGroup X] (u : X) :
    (0 : CharacterModule X) u = 0 := rfl

/-- A character `f : X → ℚ/ℤ` of an `O`-module `X` that kills all scalar multiples of the members of
a spanning set is zero. -/
lemma characterModule_eq_zero_of_span {O X : Type*} [CommRing O] [AddCommGroup X] [Module O X]
    {s : Set X} (hs : Submodule.span O s = ⊤) {f : CharacterModule X}
    (hf : ∀ t : O, ∀ u ∈ s, f (t • u) = 0) : f = 0 := by
  have h_all (u : X) : ∀ t : O, f (t • u) = 0 := by
    induction Submodule.eq_top_iff'.1 hs u using Submodule.span_induction with
    | mem u hu => exact fun t ↦ hf t u hu
    | zero => simp
    | add u u' _ _ hu hu' => simp [hu, hu']
    | smul r u _ hu => simp [smul_smul, hu]
  exact DFunLike.ext f 0 fun u ↦ by simpa [characterModule_zero_apply] using h_all u 1

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

/-! ### New auxiliary primes -/

/-- The group `U ∩ U^c` of the elements `g` such that `g` and `g^c = conjGal g` lie in the kernel
`U = T.reductionKer M N` of the action on `T / ℓ ^ M` and on the `ℓ ^ N`-th roots of unity. It
contains `H = T.sahGroup` and the inertia groups at auxiliary primes. -/
def reductionKerInfConj (M N : ℕ) : Subgroup Gal(Ω/E) :=
  (T.reductionKer M N).toSubgroup ⊓ (T.reductionKer M N).toSubgroup.comap conjGal

lemma mem_reductionKerInfConj {g : Gal(Ω/E)} :
    g ∈ T.reductionKerInfConj M N ↔ g ∈ T.reductionKer M N ∧ conjGal g ∈ T.reductionKer M N :=
  Iff.rfl

/-- The group `T.reductionKerInfConj M N = U ∩ U^c` is open. It consists of the `g` such that `g`
and `g^c = conjGal g` lie in `U = T.reductionKer M N`. It is open because `U` is open and
conjugation is continuous. -/
lemma isOpen_reductionKerInfConj : IsOpen (T.reductionKerInfConj M N : Set Gal(Ω/E)) :=
  (T.reductionKer M N).isOpen.inter ((T.reductionKer M N).isOpen.preimage continuous_conjGal)

lemma sahGroup_le_reductionKerInfConj : T.sahGroup ≤ T.reductionKerInfConj M N := fun _ hh ↦
  T.mem_reductionKerInfConj.2
  ⟨T.mem_reductionKer_of_mem_sahGroup hh,
    T.mem_reductionKer_of_mem_sahGroup (conjGal_mem_sahGroup hh)⟩

/-- Let the prime `P` and its conjugate lie outside `S₀`, and let the place `B` of `Ω` lie over `P`.
Then the inertia group of `B` lies in `U ∩ U^c`, where `U = T.reductionKer M N`. -/
lemma mem_reductionKerInfConj_of_mem_inertiaGroup {P : FinPlace E} (hP : P ∉ S₀) (hP' : star P ∉ S₀)
    {B : ClosurePlace} (hB : IsPlaceOver B P) {τ : Gal(Ω/E)} (hτ : τ ∈ inertiaGroup Gal(Ω/E) B) :
    τ ∈ T.reductionKerInfConj M N :=
  T.mem_reductionKerInfConj.2 ⟨T.mem_reductionKer_of_mem_inertiaAbove
    ⟨P, fun h ↦ hP (T.subset h), B, hB, hτ⟩,
    T.mem_reductionKer_of_mem_inertiaAbove
      ⟨star P, fun h ↦ hP' (T.subset h), _, hB.conjPlace_star, hτ.conjPlace_conjGal⟩⟩

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- Let `γ₀ = (x P₀).1.tameGenerator` be the tame generator at the first prime of `J`. Then `γ₀` and
its conjugate lie in `U = T.reductionKer M N`, the kernel of the action on `T / ℓ ^ M` and on the
`ℓ ^ N`-th roots of unity. -/
lemma γ₀_mem_reductionKerInfConj (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) :
    (x P₀).1.tameGenerator ∈ T.reductionKerInfConj M N := by
  obtain ⟨hP₀, -, -, hP₀_star⟩ := hp.auxiliary P₀ hp.first_mem
  have hP₀_data := hp.isAuxPrimeDataAt P₀ hp.first_mem
  exact T.mem_reductionKerInfConj_of_mem_inertiaGroup hP₀ hP₀_star hP₀_data.isPlaceOver
    hP₀_data.tame_gen.1

open scoped Classical in
/-- Let `T` be a Selmer datum: a lattice `O ^ n` over an `ℓ`-adic ring with Galois action `T.ρ`,
unramified outside `T.places ⊆ S₀`, with an inertial element `γ_* = T.γ` that acts by a scalar. Let
`H = T.sahGroup` be generated by all commutators with `γ_*` and with its complex conjugate, let `R`
contain `P₀`, `S₀` and `S̄₀`, and let `γ₀ = (x P₀).1.tameGenerator`. For `h ∈ H` the element `γ₀ h`
lies in the normal closure of the inertia groups at the places of `R` that are prime to `ℓ` and are
not among the primes of `J` other than `P₀` or their conjugates.

Here `J` is a set of auxiliary primes tied to one another (`IsTiedPrimes`): it lies outside `S₀`,
has a first prime `P₀`, whose Frobenius element lies in `W`, and each `v ∈ J` has data `(x v).1` and
a slope `(x v).2 i` for each datum `i`; `V i` is a condition on the Frobenius elements at primes of
nonzero slope. -/
lemma γ₀_mul_mem_normalClosure_inertiaAbove (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) {R : Set (FinPlace E)} (hP₀R : P₀ ∈ R)
    (hS₀R : ∀ v ∈ S₀, v ∈ R ∧ star v ∈ R) :
    (x P₀).1.tameGenerator * h ∈
      normalClosure (inertiaAbove (R \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ))) := by
  set Z : Set (FinPlace E) := R \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ)
  have h_aux (w : FinPlace E) (hw : w ∈ J) : w ∉ S₀ ∧ star w ∉ J ∧ star w ∉ S₀ := by
    grind [hp.auxiliary w hw]
  have hP₀_data := hp.isAuxPrimeDataAt P₀ hp.first_mem
  have hP₀Z : P₀ ∈ Z := by simp [Z, hP₀R, h_aux P₀ hp.first_mem, hP₀_data.notMem]
  have hSZ (v : FinPlace E) (hv : v ∈ T.places) (hvℓ : v ∉ placesDividing E ℓ) :
      v ∈ Z ∧ star v ∈ Z := by
    have hvJ : v ∉ J ∧ star v ∉ J := by grind [T.subset hv, star_star]
    simp [Z, hS₀R v (T.subset hv), hvℓ, hvJ]
  exact mul_mem
    (subset_normalClosure ⟨P₀, hP₀Z, _, hP₀_data.isPlaceOver, hP₀_data.tame_gen.1⟩)
    (sahGroup_le_normalClosure hSZ hh)

/-- Let `T` be a Selmer datum, let `V i g` say that `g` acts trivially on `T / ℓ ^ M`, and let
`γ₀ = (x P₀).1.tameGenerator`. For `h` in the group `H = T.sahGroup` generated by all commutators
with `T.γ` and with its complex conjugate, a finite set `R` and a neighbourhood `X` of `γ₀ h`, some
prime `P` with data `l` is a new auxiliary prime for datum `i`, lies outside `R ∪ R̄`, and has
`l.frob ∈ X`.

So `P` may be added to `J` with a nonzero slope for datum `i`. -/
lemma exists_isNewAuxiliaryPrime (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) (R : Finset (FinPlace E)) {X : Set Gal(Ω/E)}
    (hX : X ∈ nhds ((x P₀).1.tameGenerator * h)) :
    ∃ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l ∧ P ∉ R ∧ star P ∉ R ∧ l.frob ∈ X := by
  classical
  have : NeZero P₀.q := ⟨P₀.one_lt_q.ne_bot⟩
  -- The primes dividing the norm of `P₀` are also avoided.
  let R₀ : Finset (FinPlace E) := (finite_natCast_mem (K := E) P₀.q).toFinset
  let R' : Finset (FinPlace E) := J ∪ (S₀ ∪ (R ∪ (S₀.image star ∪ R₀)))
  -- The target is a product of elements that are inertial at places of the avoided set prime to
  -- `ℓ` and outside the later primes of `J` and their conjugates.
  have h_target : (x P₀).1.tameGenerator * h ∈ normalClosure
      (inertiaAbove (R' \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ))) :=
    T.γ₀_mul_mem_normalClosure_inertiaAbove hp hh (by simp [R', hp.first_mem])
      fun v hv ↦ by simp [R', hv]
  -- Near the target one stays in `X` and in `U ∩ U^c`, and the characters of the primes of `J`
  -- are constant.
  have h_near_char : ∀ᶠ g' in nhds ((x P₀).1.tameGenerator * h),
      ∀ v ∈ J, (x v).1.character g' = (x v).1.character ((x P₀).1.tameGenerator * h) :=
    J.eventually_all.2 fun v hv ↦ (hp.isAuxPrimeDataAt v hv).isLocallyConstant.eventually_eq _
  obtain ⟨P, hP, h_prime, l, ⟨hφX, hφU, hφ_char⟩, h_self, hl⟩ :=
    exists_isAuxPrimeDataAt N (J.erase P₀) R'.finite_toSet h_target <| Filter.Eventually.and hX <|
      (T.isOpen_reductionKerInfConj.eventually_mem <|
        mul_mem (T.γ₀_mem_reductionKerInfConj hp) (T.sahGroup_le_reductionKerInfConj hh)).and
          h_near_char
  obtain ⟨hPJ, hPS, hPR, hPJ', hPS', hPR'⟩ :
      P ∉ J ∧ P ∉ S₀ ∧ P ∉ R ∧ star P ∉ J ∧ star P ∉ S₀ ∧ star P ∉ R := by grind
  have hP₀ : P ∉ placesDividing E P₀.q := fun h_mem ↦
    hP (Or.inl (by simp [R', show P ∈ R₀ from (finite_natCast_mem P₀.q).mem_toFinset.2 h_mem]))
  -- Characters are trivial on `H`, so their values at the target are those at `γ₀`.
  have h_char (v : FinPlace E) (hv : v ∈ J) :
      (x v).1.character l.frob = if v = P₀ then Multiplicative.ofAdd 1 else 1 := by
    rw [hφ_char v hv, map_mul, map_eq_one_of_mem_sahGroup _ hh, mul_one,
      hp.character_tameGenerator_eq_ite hp.first_mem v hv]
  have h_triv (b : Bool) : V i (idOrConjInv b l.frob) := by
    obtain ⟨hφ, hφ_conj⟩ := T.mem_reductionKerInfConj.1 hφU
    refine (hV _).2 (T.mem_reductionKer (N := N).1 ?_).1
    cases b
    exacts [inv_mem hφ_conj, hφ]
  exact ⟨P, l,
    { prime_norm := h_prime, notMem := hPJ, star_notMem := hPJ', notMem_bad := hPS,
      star_notMem_bad := hPS', notMem_placesDividing := hP₀, anticyclotomic := hl,
      char_frob_eq_one := h_self, char_frob_eq_ite := h_char, apply_idOrConjInv_frob := h_triv },
    hPR, hPR', hφX⟩

/-! ### The form `Ψ` and the dual group -/

/-- Let `T` be a Selmer datum: a lattice `O ^ n` over an `ℓ`-adic ring, with action `T.ρ` of
`Gal(Ω/E)` that is unramified outside a subset of the finite set `S₀` of primes, which contains
those above `ℓ`. Let `a ∣ ℓ ^ M` and `M < N`, let the place `B` lie over a prime `P` with
`P, P̄ ∉ S₀`, let `τ` be inertial at `B`, and let `δ` be a normalised tame generator at `B` for
`ℓ ^ N`. The values of a locally constant cocycle `z` with coefficients in `T / a` at `τ, τ^{-c}`
are the same multiple of its values at `δ, δ^{-c}`. -/
lemma exists_apply_pair_eq_nsmul (hN : M < N) (ha : a ∣ ℓ ^ M) {P : FinPlace E} (hP : P ∉ S₀)
    (hP' : star P ∉ S₀) {B : ClosurePlace} (hB : IsPlaceOver B P) {τ δ : Gal(Ω/E)}
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) B) (hδ : IsTameGeneratorFor (K := E) (ℓ ^ N) B δ)
    {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hz_lc : IsLocallyConstant z) :
    ∃ k : ℕ, z τ = k • z δ ∧ z (conjGal τ)⁻¹ = k • z (conjGal δ)⁻¹ := by
  have h_tors (b : n → QuotSpan a) : ℓ ^ N • b = 0 :=
    funext fun j ↦ nsmul_quot_eq_zero (ha.trans (pow_dvd_pow _ hN.le)) (b j)
  let : Module (ZMod (ℓ ^ N)) (n → QuotSpan a) := AddCommGroup.zmodModule h_tors
  have hℓ : ↑(ℓ ^ N) ∉ P.asIdeal := fun h_mem ↦ hP <| T.subset <| T.placesDividing_subset
    (P.isPrime.mem_of_pow_mem N (by simpa using h_mem))
  -- Inertia acts trivially, so `f` is a homomorphism on it.
  let f (g : Gal(Ω/E)) : (n → QuotSpan a) × (n → QuotSpan a) := (z g, z (conjGal g)⁻¹)
  have hf_lc : IsLocallyConstant f := hz_lc.prodMk (hz_lc.comp_continuous continuous_conjGal.inv)
  have hf_add : ∀ g ∈ inertiaGroup Gal(Ω/E) B, ∀ g' ∈ inertiaGroup Gal(Ω/E) B,
      f (g * g') = f g + f g' := fun g hg g' hg' ↦ by
    obtain ⟨hg_fix, -⟩ : g ∈ T.reductionKerInfConj M N :=
      T.mem_reductionKerInfConj_of_mem_inertiaGroup hP hP' hB hg
    obtain ⟨-, hg'_conj⟩ : g' ∈ T.reductionKerInfConj M N :=
      T.mem_reductionKerInfConj_of_mem_inertiaGroup hP hP' hB hg'
    have hg'_fix : (conjGal g')⁻¹ ∈ T.reductionKer M N := inv_mem hg'_conj
    simp only [f, map_mul, mul_inv_rev, hz, T.smul_eq_self_of_mem_reductionKer ha hg_fix,
      T.smul_eq_self_of_mem_reductionKer ha hg'_fix, add_comm (z (conjGal g')⁻¹), Prod.mk_add_mk]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f τ = k • f δ := hδ.exists_apply_eq_nsmul hB hℓ hτ f hf_lc hf_add
  exact ⟨k, Prod.ext_iff.1 hk⟩

/-- The form `Ψ(h, h') = ⟨z(h), y(h')⟩ - ⟨z(h'^c), y(h^c)⟩` attached to functions `z` and `y` on the
Galois group with values in `(O / a) ^ n` and in its character module. The pairing `⟨u, f⟩` is the
character `t ↦ f (t • u)` of `O`; this is the value of `Ψ(h, h')` at `t`. -/
def mirrorForm (z : Gal(Ω/E) → n → QuotSpan a) (y : Gal(Ω/E) → CharacterModule (n → QuotSpan a))
    (t : O) (h h' : Gal(Ω/E)) : AddCircle (1 : ℚ) :=
  y h' (t • z h) - y (conjGal h) (t • z (conjGal h'))

open scoped Classical in
/-- The functions `z` with `ev_φ z ∈ ev_γ (Sel^𝔮(J))` modulo `a`. Here `𝔮 = P` is a new prime with
Frobenius element `φ = l.frob` and tame generator `γ = l.tameGenerator`, `ev_g` (`evalConjPair g`)
takes the values at `g` and `g^{-c}`, and `Sel^𝔮(J)` is the tied Selmer group with ramification also
allowed at `𝔮, 𝔮̄`. -/
abbrev frobInTameImage (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) (i : ι) (a : O) (P : FinPlace E)
    (l : AuxPrimeData E (ℓ ^ N)) : Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
  ((T.tiedSelmer (insert P J) J x i a).map (evalConjPair l.tameGenerator)).comap
    (evalConjPair l.frob)

section Steps

variable {T}

/-- A member `y` of the dual Selmer group is equivariant on `U`: `y (g u g⁻¹) = cyc(g) · y(u) ∘ g⁻¹`
for `u ∈ U`, where `g⁻¹` acts on `T / a` by `T.ρ` and `cyc` is the `ℓ`-adic cyclotomic character
with values in `O`, the coefficient ring of the lattice `T = O ^ n`. -/
lemma apply_conj_of_mem_dualSelmer {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (g : Gal(Ω/E)) {u : Gal(Ω/E)} (hu : u ∈ T.reductionKer M N) (m : n → QuotSpan a) :
    y (g * u * g⁻¹) m = y u ((cyclotomicCharIn O Ω ℓ g : O) • T.ρ g⁻¹ • m) := by
  -- On a module killed by `ℓ ^ N` the cyclotomic character acts through its reduction.
  have h_cyc (b : n → QuotSpan a) :
      (cyclotomicCharIn O Ω ℓ g : O) • b = (cyclotomicCharMod Ω (ℓ ^ N) g : ZMod (ℓ ^ N)).val •
        b := by
    simpa using map_cyclotomicChar_smul (σ := g) (Ω := Ω) (AddMonoidHom.id _) N
      (T.tiedSetting hp hV hN ha A).nsmul_eq_zero b
  rw [h_cyc, map_nsmul]
  exact hy.map_conj g u hu m

/-- A member `y` of the dual Selmer group is unramified at the first prime `P₀` of `J` and at its
conjugate, so it vanishes at the tame generator `γ₀ = (x P₀).1.tameGenerator` and at
`γ₀^c = conjGal γ₀`. -/
lemma apply_first_tameGenerator_eq_zero_of_mem_dualSelmer {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R) :
    y (x P₀).1.tameGenerator = 0 ∧ y (conjGal (x P₀).1.tameGenerator) = 0 := by
  have hP₀_data := hp.isAuxPrimeDataAt P₀ hp.first_mem
  exact ⟨hy.unramified _ ⟨P₀, by simp, _, hP₀_data.isPlaceOver, hP₀_data.tame_gen.1⟩,
    hy.unramified _ ⟨star P₀, by simp, _, hP₀_data.isPlaceOver.conjPlace_star,
      hP₀_data.tame_gen.1.conjPlace_conjGal⟩⟩

/-- Sah's argument for the dual module: a member `y` of the dual Selmer group that vanishes on `H`
is zero everywhere. -/
lemma eq_zero_of_mem_dualSelmer_of_forall_sahGroup {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hH : ∀ h ∈ T.sahGroup, y h = 0) : y = 0 := by
  funext g
  by_cases hg : g ∈ T.reductionKer M N
  · -- As `[g, γ_*] · γ_* g γ_*⁻¹ = g`, we get `y(g) = y(γ_* g γ_*⁻¹) = y(g) ∘ γ_*⁻¹`.
    have h_comm : ⁅g, T.γ⁆ ∈ T.sahGroup := T.commutator_γ_mem g
    have h_conj : T.γ * g * T.γ⁻¹ ∈ T.reductionKer M N :=
      (T.reductionKer M N).isNormal'.conj_mem g hg T.γ
    have h_mul : ⁅g, T.γ⁆ * (T.γ * g * T.γ⁻¹) = g := by simp [commutatorElement_def, mul_assoc]
    have h_same : y g = y (T.γ * g * T.γ⁻¹) :=
      calc y g = y ⁅g, T.γ⁆ + y (T.γ * g * T.γ⁻¹) := by
            rw [← hy.map_mul _ (T.mem_reductionKer_of_mem_sahGroup h_comm) _ h_conj, h_mul]
        _ = y (T.γ * g * T.γ⁻¹) := by rw [hH _ h_comm, zero_add]
    have h_val (m : n → QuotSpan a) : y g (T.ρ T.γ • m) = y g m :=
      calc y g (T.ρ T.γ • m) = y (T.γ * g * T.γ⁻¹) (T.ρ T.γ • m) := by rw [← h_same]
        _ = y g ((cyclotomicCharIn O Ω ℓ T.γ : O) • T.ρ T.γ⁻¹ • T.ρ T.γ • m) :=
          apply_conj_of_mem_dualSelmer hy T.γ hg _
        _ = y g m := by
          rw [← mul_smul (T.ρ T.γ⁻¹), ← map_mul, inv_mul_cancel]
          simp [T.cyclotomicChar_γ]
    -- So `y(g)` kills the image of `γ_* - 1`, which is all of `(O / a) ^ n`.
    refine DFunLike.ext _ _ fun b ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m : n → QuotSpan a, T.ρ T.γ • m - m = b :=
      T.bijective_γ_smul_sub.surjective b
    rw [map_sub, h_val, sub_self, Pi.zero_apply, characterModule_zero_apply]
  · exact hy.eq_zero_of_notMem g hg

/-! ### First step: `Ψ(h, h) = 0` -/

open scoped Classical in
/-- Let `y` lie in the dual Selmer group. Let `P` be a new auxiliary prime for datum `i`, with
`P, P̄ ∉ R`: it has prime norm, lies with `P̄` outside `J ∪ S₀`, and its data `l` (tame generator
`γ`, Frobenius element `φ`, character) meet the conditions `IsNewAuxiliaryPrime` for being added to
`J` with a nonzero slope, among them `V i` at `φ` and `φ^{-c}`. Suppose `φ, φ^c ∈ U`, where
`g^c = conjGal g` is the conjugate of `g` by complex conjugation and `g^{-c} = (g^c)⁻¹`. Every `z`
in the tied Selmer group in which ramification is also allowed at `P, P̄` (with no tie there) has
`y(φ)(t z(γ)) + y(φ^c)(t z(γ^{-c})) = 0` for all `t ∈ O`. -/
lemma dualSelmer_frob_add_conj_frob_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)} (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l)
    (hPR : P ∉ R) (hPR' : star P ∉ R) (hφ : l.frob ∈ T.reductionKer M N)
    (hφ_conj : conjGal l.frob ∈ T.reductionKer M N) {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : z ∈ T.tiedSelmer (insert P J) J x i a) (t : O) :
    y l.frob (t • z l.tameGenerator) + y (conjGal l.frob) (t • z (conjGal l.tameGenerator)⁻¹) =
      0 := by
  have hP_data : IsAuxPrimeDataAt (↑(J.erase P₀) ∪ placesDividing E ℓ) P l :=
    hl.anticyclotomic _ subset_rfl
  obtain ⟨hz_coc, -, -, hz_lc⟩ := mem_selmerModule_iff.1 hz
  -- Reciprocity needs normalised generators `δ` and `δ^{-c}`; pass to a multiple of `z`.
  obtain ⟨δ, hδ⟩ := exists_isTameGeneratorFor Gal(Ω/E) (ℓ ^ N) hP_data.isPlaceOver
  obtain ⟨k, hk, hk'⟩ :
      ∃ k : ℕ, z l.tameGenerator = k • z δ ∧ z (conjGal l.tameGenerator)⁻¹ = k • z (conjGal δ)⁻¹ :=
    T.exists_apply_pair_eq_nsmul hN ha hl.notMem_bad hl.star_notMem_bad hP_data.isPlaceOver
      hP_data.tame_gen.1 hδ hz_coc hz_lc
  let p : SplitPrime (ℓ ^ N) (T.reductionKer M N) :=
    { prime := P, place := l.place, isPlaceOver := hP_data.isPlaceOver, frob := l.frob
      isFrob := hP_data.isFrob, frob_mem := hφ, tameGenerator := δ, isTameGeneratorFor := hδ }
  let p' : SplitPrime (ℓ ^ N) (T.reductionKer M N) :=
    { prime := star P, place := conjPlace l.place, isPlaceOver := hP_data.isPlaceOver.conjPlace_star
      frob := conjGal l.frob, isFrob := by simpa using hP_data.isFrob.conjPlace_conjGal
      frob_mem := hφ_conj, tameGenerator := (conjGal δ)⁻¹
      isTameGeneratorFor := isTameGeneratorFor_conjGal_inv hP_data.isPlaceOver hδ }
  have h_ram : (unionWithConj T.places ((insert P J).erase P₀) : Set (FinPlace E)) ⊆
      unionWithConj T.places (J.erase P₀) ∪ Set.range fun j : Fin 2 ↦ (![p, p'] j).prime := by
    intro v hv
    have hv_cases : v ∈ unionWithConj T.places (J.erase P₀) ∨ v = P ∨ v = star P := by grind
    simpa [p, p', Matrix.range_cons, or_comm, eq_comm] using hv_cases
  have h_mem : t • k • z ∈ (T.tiedSetting hp hV hN ha A).cocycles
      (Set.range fun j : Fin 2 ↦ (![p, p'] j).prime) :=
    T.mem_cocycles_tiedSetting hp hV hN ha A
      (T.mem_selmerModule_erase hp ha (Submodule.smul_mem _ t (nsmul_mem hz k)))
      (Set.union_subset_union_left _ Set.subset_union_left) h_ram
  have h_zero : ∑ j : Fin 2, y (![p, p'] j).frob ((t • k • z) (![p, p'] j).tameGenerator) = 0 :=
    hy.sum_eq_zero ![p, p']
      (by simp [Function.Injective, Fin.forall_fin_two, p, p', hP_data.star_ne,
        hP_data.star_ne.symm])
      (by simp [p, p', hPR, hPR']) _ h_mem
  simpa [p, p', hk, hk'] using h_zero

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Then the form
`Ψ = mirrorForm z y t`, given by `Ψ(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))`, has `Ψ(h, h) = 0`
for `h ∈ H`. -/
lemma mirrorForm_self_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    mirrorForm z y t h h = 0 := by
  classical
  obtain ⟨hz_coc, hz_lc⟩ :
      (∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') ∧ IsLocallyConstant z :=
    (mem_selmerModule_iff.1 hz).imp_right fun ⟨_, _, h_lc⟩ ↦ h_lc
  -- As `z` and `y` vanish at `γ₀` and `γ₀^c`, the form has the same value at `h` and at `g = γ₀ h`.
  let g : Gal(Ω/E) := (x P₀).1.tameGenerator * h
  obtain ⟨hγ₀, hγ₀_conj⟩ : (x P₀).1.tameGenerator ∈ T.reductionKerInfConj M N :=
    T.γ₀_mem_reductionKerInfConj hp
  obtain ⟨hU, hU_conj⟩ : h ∈ T.reductionKerInfConj M N := T.sahGroup_le_reductionKerInfConj hh
  have hz₀ : z (x P₀).1.tameGenerator = 0 :=
    T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz true
  have hz₀_conj : z (conjGal (x P₀).1.tameGenerator) = 0 :=
    (cocycleKer _ hz_coc).inv_mem_iff.1 (T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz
      false)
  obtain ⟨hy₀, hy₀_conj⟩ : y (x P₀).1.tameGenerator = 0 ∧ y (conjGal (x P₀).1.tameGenerator) = 0 :=
    apply_first_tameGenerator_eq_zero_of_mem_dualSelmer hy
  have h_shift : mirrorForm z y t h h = mirrorForm z y t g g := by
    simp only [mirrorForm, g, map_mul, hz_coc, hz₀, hz₀_conj, hy.map_mul _ hγ₀ _ hU,
      hy.map_mul _ hγ₀_conj _ hU_conj, hy₀, hy₀_conj, zero_add,
      T.smul_eq_self_of_mem_reductionKer ha hγ₀, T.smul_eq_self_of_mem_reductionKer ha hγ₀_conj]
  -- Take a new auxiliary prime with Frobenius element `φ` so near `g` that `Ψ(φ, φ) = Ψ(g, g)`.
  have h_lc : IsLocallyConstant fun u : Gal(Ω/E) ↦ mirrorForm z y t u u :=
    have h_pair := hy.isLocallyConstant.comp₂ hz_lc fun f b ↦ f (t • b)
    h_pair.sub (h_pair.comp_continuous continuous_conjGal)
  have h_near : ∀ᶠ u in nhds g,
      mirrorForm z y t u u = mirrorForm z y t g g ∧ u ∈ T.reductionKerInfConj M N :=
    (h_lc.eventually_eq g).and <| T.isOpen_reductionKerInfConj.eventually_mem <|
      mul_mem (T.γ₀_mem_reductionKerInfConj hp) (T.sahGroup_le_reductionKerInfConj hh)
  obtain ⟨P, l, hl, hPR, hPR', h_same, hφ, hφ_conj⟩ :
      ∃ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
        IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l ∧ P ∉ R ∧ star P ∉ R ∧
          mirrorForm z y t l.frob l.frob = mirrorForm z y t g g ∧
            l.frob ∈ T.reductionKerInfConj M N :=
    T.exists_isNewAuxiliaryPrime hp hV hh R h_near
  -- By hypothesis some `z'` has `z'(γ) = z(φ)` and `z'(γ^{-c}) = z(φ^{-c}) = -z(φ^c)`.
  obtain ⟨z', hz', h_ev⟩ : ∃ z' ∈ T.tiedSelmer (insert P J) J x i a,
      evalConjPair (O := O) l.tameGenerator z' = evalConjPair (O := O) l.frob z :=
    hz_frobInTameImage P l hl
  have h_val (b : Bool) : z' (idOrConjInv b l.tameGenerator) = z (idOrConjInv b l.frob) :=
    funext fun j ↦ by simpa only [evalConjPair_apply] using congrFun h_ev (b, j)
  have h_γ : z' l.tameGenerator = z l.frob := h_val true
  have h_γ_conj : z' (conjGal l.tameGenerator)⁻¹ = -z (conjGal l.frob) :=
    calc z' (conjGal l.tameGenerator)⁻¹ = z (conjGal l.frob)⁻¹ := h_val false
      _ = -(T.ρ (conjGal l.frob)⁻¹ • z (conjGal l.frob)) := cocycle_apply_inv hz_coc _
      _ = -z (conjGal l.frob) := by rw [T.smul_eq_self_of_mem_reductionKer ha (inv_mem hφ_conj)]
  calc mirrorForm z y t h h = mirrorForm z y t l.frob l.frob := h_shift.trans h_same.symm
    _ = y l.frob (t • z' l.tameGenerator) + y (conjGal l.frob)
      (t • z' (conjGal l.tameGenerator)⁻¹) := by
      rw [h_γ, h_γ_conj, smul_neg, map_neg, mirrorForm, sub_eq_add_neg]
    _ = 0 := dualSelmer_frob_add_conj_frob_eq_zero hy hl hPR hPR' hφ hφ_conj hz' t

/-! ### Second step: `Ψ = 0` -/

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Then the form
`Ψ(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))` has `Ψ(h, h') + Ψ(h', h) = 0` on `H`. -/
lemma mirrorForm_add_swap_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h h' : Gal(Ω/E)} (hh : h ∈ T.sahGroup) (hh' : h' ∈ T.sahGroup) :
    mirrorForm z y t h h' + mirrorForm z y t h' h = 0 := by
  have hz_mul {g : Gal(Ω/E)} (hg : g ∈ T.reductionKer M N) (g' : Gal(Ω/E)) :
      z (g * g') = z g + z g' := by
    rw [(mem_selmerModule_iff.1 hz).1, T.smul_eq_self_of_mem_reductionKer ha hg]
  obtain ⟨hU, hU_conj⟩ := T.sahGroup_le_reductionKerInfConj (M := M) (N := N) hh
  obtain ⟨hU', hU'_conj⟩ := T.sahGroup_le_reductionKerInfConj (M := M) (N := N) hh'
  -- `Ψ` is biadditive on `H` and vanishes on the diagonal.
  have h_expand : mirrorForm z y t (h * h') (h * h') =
      mirrorForm z y t h h + mirrorForm z y t h' h' +
        (mirrorForm z y t h h' + mirrorForm z y t h' h) := by
    simp only [mirrorForm, map_mul, hz_mul hU, hz_mul hU_conj, hy.map_mul _ hU _ hU',
      hy.map_mul _ hU_conj _ hU'_conj, smul_add, map_add, characterModule_add_apply]
    abel
  simpa [mirrorForm_self_eq_zero hy hz hz_frobInTameImage t, hh, hh', mul_mem] using h_expand.symm

/-- Let `y` lie in the dual Selmer group, let `z` be a cocycle with values in `T / a`, and let
`h, h^c` lie in `U`. In the form `Ψ_t(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))`, conjugating the
first argument `h` by `γ_* = T.γ` multiplies the parameter `t` by `ζ_* = T.ζ`. The element `T.γ` is
the inertial element of the datum: both `T.γ` and `(conjGal T.γ)⁻¹` act on `T` by the scalar
`T.ζ`. -/
lemma mirrorForm_conj_γ_left {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') (t : O) {h : Gal(Ω/E)}
    (hh : h ∈ T.reductionKer M N) (hh_conj : conjGal h ∈ T.reductionKer M N) (h' : Gal(Ω/E)) :
    mirrorForm z y t (T.γ * h * T.γ⁻¹) h' = mirrorForm z y (T.ζ * t) h h' := by
  have hz_conj : z (T.γ * h * T.γ⁻¹) = T.ζ • z h := by
    rw [cocycle_conj_of_fixed hz _ (T.smul_eq_self_of_mem_reductionKer ha hh), T.ρ_γ, smul_one_smul]
  have hy_conj (b : n → QuotSpan a) :
      y (conjGal (T.γ * h * T.γ⁻¹)) b = y (conjGal h) (T.ζ • b) := by
    simp [apply_conj_of_mem_dualSelmer hy _ hh_conj, T.ρ_conjGal_γ_inv, T.cyclotomicChar_γ]
  simp only [mirrorForm, hz_conj, hy_conj, smul_smul, mul_comm t]

/-- Let `y` lie in the dual Selmer group, let `z` be a cocycle with values in `T / a`, and let
`h, h^c` lie in `U = T.reductionKer M N`. In the form
`Ψ_t(h', h) = y(h)(t z(h')) - y(h'^c)(t z(h^c))`, conjugating the
second argument `h` by `γ_* = T.γ` removes a factor `ζ_* = T.ζ` from the parameter. -/
lemma mirrorForm_conj_γ_right {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') (t : O) {h : Gal(Ω/E)}
    (hh : h ∈ T.reductionKer M N) (hh_conj : conjGal h ∈ T.reductionKer M N) (h' : Gal(Ω/E)) :
    mirrorForm z y (T.ζ * t) h' (T.γ * h * T.γ⁻¹) = mirrorForm z y t h' h := by
  have h_inv {g : Gal(Ω/E)} (hg : T.ρ g = T.ζ • 1) (b : n → QuotSpan a) :
      T.ρ g⁻¹ • T.ζ • b = b := by
    rw [← smul_one_smul (Matrix n n O) T.ζ b, ← hg, ← mul_smul, ← map_mul, inv_mul_cancel,
      map_one, one_smul]
  have hy_conj (b : n → QuotSpan a) : y (T.γ * h * T.γ⁻¹) (T.ζ • b) = y h b := by
    calc y (T.γ * h * T.γ⁻¹) (T.ζ • b)
        = y h ((cyclotomicCharIn O Ω ℓ T.γ : O) • T.ρ T.γ⁻¹ • T.ζ • b) :=
          apply_conj_of_mem_dualSelmer hy _ hh _
      _ = y h b := by simp [h_inv T.ρ_γ, T.cyclotomicChar_γ]
  have hz_conj : T.ζ • z (conjGal (T.γ * h * T.γ⁻¹)) = z (conjGal h) :=
    calc T.ζ • z (conjGal (T.γ * h * T.γ⁻¹)) = T.ζ • T.ρ (conjGal T.γ) • z (conjGal h) := by
          rw [map_mul, map_mul, map_inv,
            cocycle_conj_of_fixed hz _ (T.smul_eq_self_of_mem_reductionKer ha hh_conj)]
      _ = T.ρ (conjGal T.γ)⁻¹⁻¹ • T.ζ • z (conjGal h) := by rw [inv_inv, smul_comm]
      _ = z (conjGal h) := h_inv T.ρ_conjGal_γ_inv _
  calc mirrorForm z y (T.ζ * t) h' (T.γ * h * T.γ⁻¹)
      = y (T.γ * h * T.γ⁻¹) (T.ζ • t • z h') -
          y (conjGal h') (t • T.ζ • z (conjGal (T.γ * h * T.γ⁻¹))) := by
        rw [mirrorForm, mul_smul, mul_comm T.ζ, mul_smul]
    _ = mirrorForm z y t h' h := by rw [hy_conj, hz_conj, mirrorForm]

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Then the form
`Ψ(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))` vanishes on `H × H`. -/
lemma mirrorForm_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h h' : Gal(Ω/E)} (hh : h ∈ T.sahGroup) (hh' : h' ∈ T.sahGroup) :
    mirrorForm z y t h h' = 0 := by
  have hz_coc := (mem_selmerModule_iff.1 hz).1
  obtain ⟨hU, hU_conj⟩ := T.sahGroup_le_reductionKerInfConj (M := M) (N := N) hh
  -- Subtract antisymmetry at `h, h'` from antisymmetry at `γ_* h γ_*⁻¹, h'`, where `γ_* = T.γ`
  -- acts by the scalar `ζ_* = T.ζ`; this suffices as `ζ_* ^ 2 - 1` is a unit.
  obtain ⟨s, rfl⟩ : T.ζ ^ 2 - 1 ∣ t := T.isUnit_sq_sub_one.dvd
  have h_swap : mirrorForm z y s h h' + mirrorForm z y s h' h = 0 :=
    mirrorForm_add_swap_eq_zero hy hz hz_frobInTameImage s hh hh'
  have h_swap_conj : mirrorForm z y (T.ζ * (T.ζ * s)) h h' + mirrorForm z y s h' h = 0 := by
    simpa [mirrorForm_conj_γ_left hy hz_coc _ hU hU_conj,
      mirrorForm_conj_γ_right hy hz_coc s hU hU_conj] using
      mirrorForm_add_swap_eq_zero hy hz hz_frobInTameImage (T.ζ * s)
        (Normal.conj_mem (H := T.sahGroup) h hh T.γ) hh'
  calc mirrorForm z y ((T.ζ ^ 2 - 1) * s) h h'
      = mirrorForm z y (T.ζ * (T.ζ * s)) h h' - mirrorForm z y s h h' := by
        simp only [mirrorForm, sub_mul, one_mul, sub_smul, map_sub, sq, mul_assoc]
        abel
    _ = 0 := by linear_combination (norm := abel) h_swap_conj - h_swap

/-! ### Third step: the map `η` -/

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Suppose also that `z(H)` spans
`(O / a) ^ n`. Then there is a linear map `η` from `(O / a) ^ n` to its character module with
`η(z(h)) = y(h^c)` for `h ∈ H`. -/
lemma exists_linearMap_apply_eq_dualSelmer_conj {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (hz_span : Submodule.span O (z '' T.sahGroup) = ⊤) :
    ∃ η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a),
      ∀ h ∈ T.sahGroup, η (z h) = y (conjGal h) := by
  let π : (T.sahGroup →₀ O) →ₗ[O] n → QuotSpan a :=
    Finsupp.linearCombination O fun h : T.sahGroup ↦ z h
  let θ : (T.sahGroup →₀ O) →ₗ[O] CharacterModule (n → QuotSpan a) :=
    Finsupp.linearCombination O fun h : T.sahGroup ↦ y (conjGal h)
  have hπ : Function.Surjective π := by
    simpa [← LinearMap.range_eq_top, π, Finsupp.range_linearCombination, Set.image_eq_range] using
      hz_span
  -- The vanishing of `mirrorForm` on `H × H`, extended linearly in the first argument.
  have h_pair (α : T.sahGroup →₀ O) (t : O) {h' : Gal(Ω/E)} (hh' : h' ∈ T.sahGroup) :
      θ α (t • z (conjGal h')) = y h' (t • π α) := by
    induction α using Finsupp.induction_linear with
    | zero => simp [characterModule_zero_apply]
    | add α β hα hβ => simp [characterModule_add_apply, hα, hβ]
    | single h s =>
      have h_form := mirrorForm_eq_zero hy hz hz_frobInTameImage (t * s) h.property hh'
      rw [mirrorForm, sub_eq_zero] at h_form
      simpa [π, θ, smul_smul, mul_comm s] using h_form.symm
  -- If `π α = 0`, then `θ α` kills all multiples of the `z(h'^c)`, and these span.
  have h_ker : LinearMap.ker π ≤ LinearMap.ker θ := by
    intro α hα
    refine characterModule_eq_zero_of_span hz_span ?_
    rintro t _ ⟨h', hh', rfl⟩
    simpa [LinearMap.mem_ker.1 hα] using h_pair α t (conjGal_mem_sahGroup hh')
  -- So `θ` factors through the surjection `π`.
  let η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a) :=
    (LinearMap.ker π).liftQ θ h_ker ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hη (α : T.sahGroup →₀ O) : η (π α) = θ α := by simp [η]
  exact ⟨η, fun h hh ↦ by simpa [π, θ] using hη (Finsupp.single ⟨h, hh⟩ 1)⟩

/-- Let `y` lie in the dual Selmer group, let `z` be a cocycle such that `z(H)` spans `(O / a) ^ n`,
and let `η` be linear with `η(z(h)) = y(h^c)` on `H`. Then `η` lies in `conjDualHom ℓ T.ρ a`: it
satisfies `η(g u)(m) = η(u)(cyc(g^c) • (g^c)⁻¹ m)` for all `g, u, m`, where `g` acts by `T.ρ` and
`cyc` is the `ℓ`-adic cyclotomic character. -/
lemma mem_conjDualHom_of_apply_eq {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g')
    (hz_span : Submodule.span O (z '' T.sahGroup) = ⊤)
    {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)}
    (hη : ∀ h ∈ T.sahGroup, η (z h) = y (conjGal h)) : η ∈ conjDualHom ℓ T.ρ a := by
  intro g u
  induction Submodule.eq_top_iff'.1 hz_span u using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, hh, rfl⟩ := hu
    intro m
    have h_fix (b : n → QuotSpan a) : T.ρ h • b = b := by simp [ρ_eq_one_of_mem_sahGroup hh]
    calc η (T.ρ g • z h) m = η (z (g * h * g⁻¹)) m := by rw [cocycle_conj_of_fixed hz g h_fix]
      _ = y (conjGal g * conjGal h * (conjGal g)⁻¹) m := by
        rw [hη _ (Normal.conj_mem (H := T.sahGroup) h hh g), map_mul, map_mul, map_inv]
      _ = η (z h) ((cyclotomicCharIn O Ω ℓ (conjGal g) : O) • T.ρ (conjGal g)⁻¹ • m) := by
        rw [apply_conj_of_mem_dualSelmer hy _
          (T.mem_reductionKer_of_mem_sahGroup (conjGal_mem_sahGroup hh)),
          hη h hh]
  | zero => simp [characterModule_zero_apply]
  | add u u' _ _ hu hu' => simp [characterModule_add_apply, hu, hu']
  | smul t u _ hu => simp [smul_comm _ t, hu]

end Steps

/-- The dual Selmer group has length at most the global term of the Selmer datum `T`, the supremum
over `b ≠ 0` of the lengths of the modules of Galois equivariant maps from `(O / b) ^ n` to its dual
twisted by complex conjugation (`globalTerm`). The hypotheses concern a member `z` of the tied
Selmer group, some value of which has a unit coordinate, and ask that at every new auxiliary prime
`P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of a member of the
tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`); here `φ` is the
Frobenius element and `γ` the tame generator at `P`, and `g^{-c} = (conjGal g)⁻¹` is the inverse of
the conjugate of `g` by complex conjugation. -/
theorem length_dualSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E))
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j))
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l) :
    length O (T.dualSelmer hp hV hN ha A R) ≤ T.globalTerm := by
  have hz_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g' :=
    (mem_selmerModule_iff.1 hz).1
  have h_span : Submodule.span O (z '' T.sahGroup) = ⊤ :=
    span_image_sahGroup_eq_top hz_coc (T.apply_γ_eq_zero hz) hz_unit
  have h_map (y : T.dualSelmer hp hV hN ha A R) :
      ∃ η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a),
        ∀ h ∈ T.sahGroup, η (z h) = y.val (conjGal h) :=
    exists_linearMap_apply_eq_dualSelmer_conj y.property hz hz_frobInTameImage h_span
  choose η hη using h_map
  let Φ : T.dualSelmer hp hV hN ha A R →ₗ[O] conjDualHom ℓ T.ρ a :=
    { toFun y := ⟨η y, mem_conjDualHom_of_apply_eq y.property hz_coc h_span (hη y)⟩
      map_add' y y' := Subtype.ext <| LinearMap.ext_on h_span <|
        Set.forall_mem_image.2 fun h hh ↦ by simp [hη _ h hh]
      map_smul' t y := Subtype.ext <| LinearMap.ext_on h_span <|
        Set.forall_mem_image.2 fun h hh ↦ by simp [hη _ h hh] }
  -- If `η y = 0`, then `y` vanishes on `T.sahGroup`, so `y = 0`.
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun y hy ↦
      Subtype.ext (eq_zero_of_mem_dualSelmer_of_forall_sahGroup y.property fun h hh ↦ ?_)
    rw [← conjGal_conjGal h, ← hη y _ (conjGal_mem_sahGroup hh),
      show η y = 0 from congrArg Subtype.val hy, LinearMap.zero_apply]
  calc length O (T.dualSelmer hp hV hN ha A R) ≤ length O (conjDualHom ℓ T.ρ a) :=
        length_le_of_injective Φ hΦ
    _ ≤ ⨆ (b : O) (_ : b ≠ 0), length O (conjDualHom ℓ T.ρ b) :=
        le_iSup₂_of_le a (ne_zero_of_dvd_ne_zero (NeZero.ne _) ha) le_rfl
    _ = T.globalTerm := rfl

end SelmerDatum

end New.Selmer

end

end GrhPort7

-- Lib.General.Algebra.SharpMinors
section GrhPort8

/-!
# Maximal minors and lengths

Let `A` be a matrix over a discrete valuation ring `O` and let `a ≠ 0`. The length of the kernel of
`A` on `(O / a) ^ k` is the least valuation of a maximal minor of the matrix formed by the rows of
`A` and of `a • 1`. The kernel is isomorphic to the module of linear maps to `O / a` from the
quotient of `O ^ k` by these rows, so it has the length of this quotient, which is computed by the
Smith normal form and the multilinearity of the determinant.

* `New.Selmer.maximalMinors`, `New.Selmer.matrixKernel`: the minors and the kernel.
* `New.Selmer.isLeast_length_matrixKernel`: the statement for a matrix over a commutative ring `Λ`
  and a ring homomorphism `ev : Λ →+* O` with `ev a ≠ 0`.

Notions from other files:

* `New.QuotSpan a`: the quotient ring `O / a O`.
* `New.intGL k R`: the invertible matrices that, with their inverses, have entries in the subring
  `R`. The Smith normal form is stated for these, and here `R` is all of `O`.

## Relation to the literature

Known result: Length of a matrix kernel modulo `a` over a discrete valuation ring via maximal
minors. A consequence of the theorem on elementary divisors.
-/

noncomputable section

namespace New.Selmer

open Matrix Module Submodule IsDiscreteValuationRing

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [Fintype k] [DecidableEq k]

/-- The minors of size `card k` of the matrix formed by the rows of `A` and of `a • 1`, where `k`
indexes the columns. The family of rows of `A` may be infinite. A choice of rows with a repetition
is allowed; it contributes the minor `0`. -/
def maximalMinors (A : Matrix r k Λ) (a : Λ) : Set Λ :=
  Set.range fun f : k → r ⊕ k ↦ ((A.fromRows (a • 1)).submatrix f id).det

/-- The kernel of `A` on `B ^ k`, for an `O`-module `B`: the vectors `w` such that
`∑ j, A i j • w j = 0` for every row index `i`. -/
def matrixKernel (A : Matrix r k O) (B : Type*) [AddCommGroup B] [Module O B] :
    Submodule O (k → B) :=
  ⨅ i : r, LinearMap.ker (∑ j : k, A i j • LinearMap.proj j : (k → B) →ₗ[O] B)

/-- The submodule of `O ^ k` spanned by the rows of `A` and of `a • 1`. -/
def rowLattice (A : Matrix r k O) (a : O) : Submodule O (k → O) :=
  span O (Set.range (A.fromRows (a • (1 : Matrix k k O))).row)

/-- A ring homomorphism `ev` maps the maximal minors of the rows of `A` and `a • 1` onto those of
the rows of `A.map ev` and `ev a • 1`. -/
lemma image_maximalMinors (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) :
    ev '' maximalMinors A a = maximalMinors (A.map ev) (ev a) := by
  have h_map : (A.fromRows (a • (1 : Matrix k k Λ))).map ev = (A.map ev).fromRows (ev a • 1) := by
    ext (i | i) j <;> simp [Matrix.one_apply, apply_ite ev]
  simp [maximalMinors, ← Set.range_comp, Function.comp_def, ev.map_det, ← h_map, submatrix_map]

omit [DecidableEq k] in
/-- A vector lies in `matrixKernel A B` exactly if every row of `A` sends it to `0`. -/
lemma mem_matrixKernel {A : Matrix r k O} {B : Type*} [AddCommGroup B] [Module O B] {w : k → B} :
    w ∈ matrixKernel A B ↔ ∀ i : r, ∑ j : k, A i j • w j = 0 := by
  simp [matrixKernel]

lemma smul_mem_rowLattice (A : Matrix r k O) (a : O) (v : k → O) : a • v ∈ rowLattice A a := by
  rw [pi_eq_sum_univ' v, Finset.smul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [smul_comm]
  exact smul_mem _ _ (subset_span ⟨.inr j, by ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]⟩)

/-- The kernel of `A` on `(O / a) ^ k` (`QuotSpan a` is `O / a`) has the length of the module of
linear maps to `O / a` from the quotient of `O ^ k` by `rowLattice A a`, the span of the rows of
`A` and `a • 1`: a map corresponds to its values at the standard basis. -/
lemma length_matrixKernel_eq_length_linearMap (A : Matrix r k O) (a : O) :
    length O (matrixKernel A (QuotSpan a)) =
      length O (((k → O) ⧸ rowLattice A a) →ₗ[O] QuotSpan a) := by
  let val : (((k → O) ⧸ rowLattice A a) →ₗ[O] QuotSpan a) →ₗ[O] k → QuotSpan a :=
    LinearMap.pi fun j ↦ LinearMap.applyₗ ((rowLattice A a).mkQ (Pi.single j 1))
  have h_inj : Function.Injective val := fun g g' h_val ↦
    linearMap_qext _ ((Pi.basisFun O k).ext fun j ↦ by simpa [val] using congrFun h_val j)
  have h_range : val.range = matrixKernel A (QuotSpan a) := by
    ext w
    rw [mem_matrixKernel]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨g, rfl⟩ i
      have h_row : (rowLattice A a).mkQ (A i) = 0 :=
        (Quotient.mk_eq_zero _).2 (subset_span ⟨.inl i, rfl⟩)
      calc ∑ j, A i j • val g j
        _ = g ((rowLattice A a).mkQ (∑ j, A i j • Pi.single j 1)) := by simp [val]
        _ = 0 := by rw [← pi_eq_sum_univ', h_row, map_zero]
    · have h_kill : rowLattice A a ≤ (Fintype.linearCombination O w).ker := span_le.2 <| by
        rintro _ ⟨i | i, rfl⟩
        · exact hw i
        · change ∑ j : k, (a * (1 : Matrix k k O) i j) • w j = 0
          exact Finset.sum_eq_zero fun j _ ↦ smul_quot_eq_zero_of_dvd (dvd_mul_right a _) (w j)
      exact ⟨liftQ _ _ h_kill, funext fun j : k ↦ by simp [val]⟩
  rw [← h_range, (LinearEquiv.ofInjective val h_inj).length_eq]

variable [DVR O]

/-- In a discrete valuation ring let `d ∣ a ≠ 0`. The module of linear maps `O / d → O / a` has
the length of `O / d` (`QuotSpan x` is `O / x`). -/
lemma length_linearMap_quotSpan_of_dvd {a d : O} (ha : a ≠ 0) (hd : d ∣ a) :
    length O (QuotSpan d →ₗ[O] QuotSpan a) = length O (QuotSpan d) := by
  -- The linear maps `O / d → O / a` are the multiples of multiplication by `a / d`.
  obtain ⟨c, rfl⟩ := hd
  have h_mul_le : Ideal.span {d} ≤ Submodule.comap (LinearMap.lsmul O O c) (Ideal.span {d * c}) :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 (by simp [mul_comm]))
  let mulC : QuotSpan d →ₗ[O] QuotSpan (d * c) := mapQ _ _ (LinearMap.lsmul O O c) h_mul_le
  let φ : O →ₗ[O] QuotSpan d →ₗ[O] QuotSpan (d * c) := LinearMap.toSpanSingleton O _ mulC
  -- `φ t` is multiplication by `t * c`.
  have hφ (t : O) : φ t 1 = Ideal.Quotient.mk _ (t * c) :=
    congrArg (Ideal.Quotient.mk _) (by simp)
  have h_ext {g g' : QuotSpan d →ₗ[O] QuotSpan (d * c)} (h_one : g 1 = g' 1) : g = g' :=
    linearMap_qext _ (LinearMap.ext_ring h_one)
  have h_ker : φ.ker = Ideal.span {d} := by
    ext t
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton, ← mul_dvd_mul_iff_right
      (right_ne_zero_of_mul ha), ← Ideal.Quotient.eq_zero_iff_dvd, ← hφ]
    exact ⟨fun h ↦ by rw [h, LinearMap.zero_apply], fun h ↦ h_ext h⟩
  have h_surj : Function.Surjective φ := fun g ↦ by
    -- The value `y` of `g` at `1` is killed by `d`, so `d * c ∣ d * y`.
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g 1)
    have h_zero : Ideal.Quotient.mk (Ideal.span {d * c}) (d * y) = 0 := by
      change d • Ideal.Quotient.mk (Ideal.span {d * c}) y = 0
      rw [hy, ← map_smul, smul_quot_eq_zero_of_dvd dvd_rfl, map_zero]
    obtain ⟨t, rfl⟩ : c ∣ y := by
      rwa [Ideal.Quotient.eq_zero_iff_dvd, mul_dvd_mul_iff_left (left_ne_zero_of_mul ha)] at h_zero
    exact ⟨t, h_ext (by rw [hφ, mul_comm t, hy])⟩
  exact ((quotEquivOfEq _ _ h_ker.symm).trans (φ.quotKerEquivOfSurjective h_surj)).length_eq.symm

/-- Over a discrete valuation ring `O`, a finitely generated module `Q` that `a ≠ 0` annihilates
has the same length as the module of its linear maps to `QuotSpan a`, that is, `O / a`. This
follows from the structure theorem for such modules. -/
lemma length_linearMap_quotSpan {Q : Type*} [AddCommGroup Q] [Module O Q] [Module.Finite O Q]
    {a : O} (ha : a ≠ 0) (h_kill : ∀ x : Q, a • x = 0) :
    length O (Q →ₗ[O] QuotSpan a) = length O Q := by
  classical
  -- `Q` is a product of cyclic modules `O / d i`, and `d i ∣ a` as `a` kills each factor.
  have h_torsion : IsTorsion O Q := fun x ↦ ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h_kill x⟩
  -- The structure theorem: `e` maps `Q` onto the sum of the modules `O / p i ^ n i`.
  obtain ⟨ι, _, p, -, n, ⟨e⟩⟩ := equiv_directSum_of_isTorsion h_torsion
  let d (i : ι) : O := p i ^ n i
  let e' : Q ≃ₗ[O] ∀ i, QuotSpan (d i) := e.trans DFinsupp.linearEquivFunOnFintype
  have h_dvd (i : ι) : d i ∣ a := by
    have h_one : a • (1 : QuotSpan (d i)) = 0 := by
      simpa using congrFun (congrArg e' (h_kill (e'.symm (Pi.single i 1)))) i
    simpa [← Ideal.Quotient.eq_zero_iff_dvd, Algebra.smul_def] using h_one
  calc length O (Q →ₗ[O] QuotSpan a) = length O (∀ i, QuotSpan (d i) →ₗ[O] QuotSpan a) :=
      ((LinearMap.lsum O _ O).trans (e'.symm.congrLeft _ O)).length_eq.symm
    _ = length O Q := by
      simp [e'.length_eq, length_pi_of_fintype, length_linearMap_quotSpan_of_dvd ha (h_dvd _)]

omit [DVR O] in
/-- A vector is a combination of the rows of `U * diagonal d * V`, with `U` and `V` invertible,
exactly if `d i` divides the coordinate `i` of its product with `V⁻¹` for every `i`. -/
lemma mem_span_row_mul_diagonal_mul_iff {U V : GL k O} {d v : k → O} :
    v ∈ span O (Set.range (U.val * diagonal d * V.val).row) ↔
      ∀ i : k, d i ∣ (v ᵥ* (V⁻¹).val) i := by
  simp only [← range_vecMulLinear, LinearMap.mem_range, vecMulLinear_apply]
  constructor
  · rintro ⟨u, rfl⟩ i
    rw [vecMul_vecMul, V.mul_inv_cancel_right, ← vecMul_vecMul, vecMul_diagonal]
    exact dvd_mul_left _ _
  · intro h_dvd
    choose u hu using h_dvd
    have h_diag : u ᵥ* diagonal d = v ᵥ* (V⁻¹).val := funext fun i ↦ by
      rw [vecMul_diagonal, mul_comm, hu i]
    refine ⟨u ᵥ* (U⁻¹).val, ?_⟩
    calc u ᵥ* (U⁻¹).val ᵥ* (U.val * diagonal d * V.val) = u ᵥ* diagonal d ᵥ* V.val := by
          rw [vecMul_vecMul, ← mul_assoc, ← mul_assoc, U.inv_mul, one_mul, ← vecMul_vecMul]
      _ = v := by rw [h_diag, vecMul_vecMul, V.inv_mul, vecMul_one]

/-- Elementary divisors: over a discrete valuation ring `O`, the quotient of `O ^ k` by the rows of
a square matrix `N` has the valuation of `det N` as its length. -/
lemma length_quotient_span_row (N : Matrix k k O) :
    length O ((k → O) ⧸ span O (Set.range N.row)) = addVal O N.det := by
  -- The Smith normal form is stated for the classical decidable equality on `k`.
  obtain rfl : ‹DecidableEq k› = Classical.decEq k := Subsingleton.elim _ _
  let : DecidableEq k := Classical.decEq k
  -- For `N = Q * diagonal d * P` the rows span the kernel of the surjection onto the product of
  -- the `O / d i` that sends `v` to the classes of the coordinates of `v P⁻¹`.
  obtain ⟨Q, -, P, -, d, rfl⟩ : ∃ᵉ (Q ∈ intGL k (⊤ : Subring O)) (P ∈ intGL k (⊤ : Subring O))
      (d : k → O), N = Q.val * diagonal d * P.val := isValuationPair_top.smith_normal_form N
  let π : (k → O) →ₗ[O] ∀ i, QuotSpan (d i) :=
    LinearMap.piMap (fun i ↦ (Ideal.span {d i}).mkQ) ∘ₗ P⁻¹.1.vecMulLinear
  have h_surj : Function.Surjective π :=
    (Function.Surjective.piMap fun _ ↦ mkQ_surjective _).comp fun v ↦ ⟨v ᵥ* P.1, by simp⟩
  have h_ker : π.ker = span O (Set.range (Q.1 * diagonal d * P.1).row) := by
    ext v
    rw [mem_span_row_mul_diagonal_mul_iff, LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i ↦ Ideal.Quotient.eq_zero_iff_dvd (d i) _
  have h_unit (U : GL k O) : addVal O U.1.det = 0 :=
    addVal_eq_zero_iff.2 ((isUnit_iff_isUnit_det _).1 U.isUnit)
  calc length O ((k → O) ⧸ span O (Set.range (Q.1 * diagonal d * P.1).row))
    _ = length O (∀ i, QuotSpan (d i)) := by
        rw [← h_ker, (π.quotKerEquivOfSurjective h_surj).length_eq]
    _ = addVal O (∏ i, d i) := by
        simp only [length_pi_of_fintype, length_quot_span_eq_addVal, addVal_prod]
    _ = addVal O (Q.1 * diagonal d * P.1).det := by simp [h_unit]

/-- Over a discrete valuation ring and for `a ≠ 0` the lattice `rowLattice A a` of the rows of
`A` and `a • 1` is free of full rank, so it is spanned by the rows of a square matrix. -/
lemma exists_span_row_eq_rowLattice (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    ∃ N : Matrix k k O, span O (Set.range N.row) = rowLattice A a := by
  -- Multiplication by `a` embeds `O ^ k` into the lattice, so the lattice has rank `card k`.
  let g : (k → O) →ₗ[O] rowLattice A a :=
    (LinearMap.lsmul O _ a).codRestrict _ (smul_mem_rowLattice A a)
  have h_inj : Function.Injective g := (LinearMap.lsmul_injective ha).codRestrict _
  have h_rank : finrank O (k → O) = finrank O (rowLattice A a) :=
    (g.finrank_le_finrank_of_injective h_inj).antisymm (finrank_le _)
  let b : Basis k O (rowLattice A a) := (Pi.basisFun O k).map (.ofFinrankEq _ _ h_rank)
  refine ⟨of fun i ↦ (b i : k → O), ?_⟩
  change span O (Set.range ((rowLattice A a).subtype ∘ b)) = rowLattice A a
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, map_subtype_top]

omit [DVR O] in
/-- If every row of the square matrix `N` is a combination of the rows of `M`, then `det N` is a
combination of the determinants of choices of rows of `M`, so each common divisor `x` of these
divides it. -/
lemma dvd_det_of_forall_row_mem_span {m : Type*} {M : Matrix m k O} {N : Matrix k k O} {x : O}
    (h_minor : ∀ f : k → m, x ∣ (M.submatrix f id).det)
    (h_row : ∀ i : k, N.row i ∈ span O (Set.range M.row)) : x ∣ N.det := by
  choose c hc using fun i : k ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (h_row i)
  have h_det : N.det =
      detRowAlternating.toMultilinearMap fun i ↦ ∑ t ∈ (c i).support, c i t • M.row t :=
    congrArg det (funext fun i ↦ (hc i).symm)
  simp only [h_det, MultilinearMap.map_sum_finset, MultilinearMap.map_smul_univ]
  exact Finset.dvd_sum fun f _ ↦ (h_minor f).mul_left _

/-- Over a discrete valuation ring and for `a ≠ 0`, the quotient of `O ^ k` by `rowLattice A a`,
the span of the rows of `A` and `a • 1`, has as its length the least valuation of a maximal minor
of these rows. -/
lemma isLeast_length_quotient_rowLattice (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    IsLeast (addVal O '' maximalMinors A a) (length O ((k → O) ⧸ rowLattice A a)) := by
  let M : Matrix (r ⊕ k) k O := A.fromRows (a • 1)
  let v (f : k → r ⊕ k) : ℕ∞ := addVal O (M.submatrix f id).det
  -- The rows chosen by `f` span a sublattice, whose quotient is at least as long.
  have h_lower (f : k → r ⊕ k) : length O ((k → O) ⧸ rowLattice A a) ≤ v f := by
    have h_le : span O (Set.range (M.submatrix f id).row) ≤ rowLattice A a :=
      span_mono (Set.range_comp_subset_range f M.row)
    simpa only [length_quotient_span_row] using length_le_of_surjective _ (factor_surjective h_le)
  -- The length is the valuation of `det N`, for a matrix `N` whose rows span the lattice. These
  -- rows are combinations of the rows of `M`, so `det N` is a combination of minors, and the
  -- minor of least valuation `v (Function.argmin v)` divides it.
  obtain ⟨N, hN⟩ := exists_span_row_eq_rowLattice A ha
  have : Nonempty (k → r ⊕ k) := ⟨.inr⟩
  let f₀ : k → r ⊕ k := Function.argmin v
  have h_dvd : (M.submatrix f₀ id).det ∣ N.det :=
    dvd_det_of_forall_row_mem_span (fun f ↦ addVal_le_iff_dvd.1 (Function.argmin_le v f))
      fun i ↦ hN.le (subset_span ⟨i, rfl⟩)
  have h_upper : v f₀ ≤ length O ((k → O) ⧸ rowLattice A a) :=
    (addVal_le_iff_dvd.2 h_dvd).trans_eq (by rw [← hN, length_quotient_span_row])
  exact ⟨⟨(M.submatrix f₀ id).det, ⟨f₀, rfl⟩, h_upper.antisymm (h_lower f₀)⟩,
    Set.forall_mem_image.2 (Set.forall_mem_range.2 h_lower)⟩

/-- Let `A` be a matrix over `Λ` with columns indexed by `k`, let `ev : Λ →+* O` be a ring
homomorphism to a discrete valuation ring (`[DVR O]`), and let `ev a ≠ 0`. The length of
`matrixKernel (A.map ev) (QuotSpan (ev a))`, the kernel of `A.map ev` on `(O / ev a) ^ k`, is the
least `addVal (ev P)`, where `P` runs over `maximalMinors A a`, the maximal minors of the matrix
formed by the rows of `A` and of `a • 1`. -/
theorem isLeast_length_matrixKernel (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' maximalMinors A a)
      (length O (matrixKernel (A.map ev) (QuotSpan (ev a)))) := by
  have h_kill (x : (k → O) ⧸ rowLattice (A.map ev) (ev a)) : ev a • x = 0 := by
    obtain ⟨v, rfl⟩ := mkQ_surjective _ x
    simpa [← Quotient.mk_smul] using smul_mem_rowLattice _ _ v
  rw [length_matrixKernel_eq_length_linearMap, length_linearMap_quotSpan ha h_kill,
    ← Set.image_image (addVal O) ev, image_maximalMinors]
  exact isLeast_length_quotient_rowLattice _ ha

end New.Selmer

end

end GrhPort8

-- New.Congruences.Selmer.OneSystem
section GrhPort9

/-!
# The universal twist and one system of equations for all twists

For homomorphisms `h_j : G → ℤ / q` let `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`, and let `Sel(x)` be the
Selmer module of the twist of a representation by the value `ψ_x` at a point `x`. The members of all
`Sel(x)` are functions on one finite quotient of the Galois group, and the cocycle rule and the
other conditions are linear equations over `O[X]` for their values.

* `New.Selmer.universalChar`, `New.Selmer.IsTiedPrimes.universalChar_frob`,
  `New.Selmer.IsTiedPrimes.universalChar_tame_gen`: the polynomial `ψ_X` and its values at the
  auxiliary primes.
* `New.Selmer.finite_selmerModule`: for finite `S` and `ρ` locally constant modulo `ℓ ^ M`, the
  Selmer module with coefficients in a finite `O / a`, `a ∣ ℓ ^ M`, is finite.
* `New.Selmer.exists_matrix_selmerAtPoint_equiv`: there is one matrix `A` over `O[X]` such that each
  `Sel(x)` is isomorphic to the kernel of `A(x)` on a power of `O' / ℓ ^ M`.
* `New.Selmer.exists_isLeast_length_selmerAtPoint`, `New.Selmer.exists_sharp_polynomial`: the
  valuations of a set of polynomials (in the proof, maximal minors) bound the lengths of `Sel(x)` at
  all points over discrete valuation rings of characteristic zero, and one is sharp at a given
  point.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the relations `L`.
* `New.obeying`, `New.mapRel`: a relation is a finitely supported `f : Γ →₀ Matrix n n O`; a
  function `c` obeys it if `∑ γ, f γ • c γ = 0`, and `mapRel e f` applies `e` to all entries of `f`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J d`: a finite set `J` of primes that, with their
  conjugates, avoid `S₀`, and a first prime `P₀ ∈ J`. At `v ∈ J`, `(d v).1` holds a place, a
  Frobenius element `φ`, a tame generator `γ` and a character to `ℤ / ℓ ^ N`, and `(d v).2 i ∈ O` is
  the slope for the index `i : ι`. The Frobenius element of `P₀` lies in `W`, and where the slope
  for `i` is not zero, the condition `V i` holds at `φ` and at `(c φ c)⁻¹` for the complex
  conjugation `c`.
* `New.QuotSpan a`, `New.Selmer.reduceModPow ℓ M ρ`: the ring `O / a`, and `ρ` modulo `ℓ ^ M`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

open IsDiscreteValuationRing Module MvPolynomial Matrix.Module

/-- A matrix over `O` acts on `(O / a) ^ n` as its reduction modulo `a` does; `QuotSpan a` is the
ring `O / a`. -/
lemma map_mk_smul {n O : Type} [Fintype n] [DecidableEq n] [CommRing O] {a : O}
    (A : Matrix n n O) (u : n → QuotSpan a) :
    A.map (Ideal.Quotient.mk (Ideal.span {a})) • u = A • u := by
  ext j
  simp [Algebra.smul_def]

section UniversalTwist

open Finset

variable {G R σ : Type} [Monoid G] [CommRing R] [Fintype σ] {q : ℕ}
  (h : σ → G →* Multiplicative (ZMod q))

/-- The polynomial `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)` attached to homomorphisms `h_j : G → ℤ / q`;
for `q ≠ 0` the exponents are taken in the interval `[0, q)`. -/
def universalChar (g : G) : MvPolynomial σ R :=
  ∏ j : σ, (1 + X j) ^ (h j g).toAdd.val

lemma aeval_universalChar {A : Type*} [CommRing A] [Algebra R A] (x : σ → A) (g : G) :
    aeval x (universalChar (R := R) h g) = ∏ j : σ, (1 + x j) ^ (h j g).toAdd.val := by
  simp [universalChar]

lemma eval_universalChar (x : σ → R) (g : G) :
    eval x (universalChar h g) = ∏ j : σ, (1 + x j) ^ (h j g).toAdd.val := by
  simp [universalChar]

/-- At the point `(ζ_j - 1)_j` for `q`-th roots of unity `ζ_j`, the polynomial
`universalChar h g = ∏ (1 + X_j) ^ (h_j g)` takes the value at `g` of the character
`pointChar h ζ hζ = ∏ ζ_j ^ h_j`. -/
lemma aeval_sub_one_universalChar [NeZero q] {A : Type} [CommRing A] [Algebra R A] {ζ : σ → A}
    (hζ : ∀ j : σ, ζ j ^ q = 1) (g : G) :
    aeval (fun j : σ ↦ ζ j - 1) (universalChar (R := R) h g) = pointChar h ζ hζ g := by
  simp [aeval_universalChar]

variable {ℓ : ℕ} [ThePrime ℓ] {E ι O : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ} {P₀ : FinPlace E}
  {S₀ J : Finset (FinPlace E)} {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
/-- Let `ℓ` be prime and `N ≠ 0`. Let `J` be a finite set of primes of the CM field `E` with data
`d` as in `IsTiedPrimes`: each `w ∈ J` carries an anticyclotomic character `h_w = (d w).1.character`
of `Gal(Ω/E)` to `ℤ / ℓ ^ N`. Let `ψ_X = ∏ (1 + X_w) ^ h_w` be the polynomial over a commutative
ring `R` in variables `X_w`, `w ∈ J`. If `h_v(g) = 1 ∈ ℤ / ℓ ^ N` and the other `h_w` vanish at `g`,
then `ψ_X` is `1 + X_v` at `idOrConjInv b g`, that is, at `g` and at `(c g c)⁻¹` for the complex
conjugation `c`. -/
lemma IsTiedPrimes.universalChar_eq_one_add_X (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    {g : Gal(Ω/E)} (v : J)
    (hg : ∀ w ∈ J, (d w).1.character g = if w = v then Multiplicative.ofAdd 1 else 1) (b : Bool) :
    universalChar (R := R) (fun j : J ↦ (d j).1.character) (idOrConjInv b g) = 1 + X v := by
  have : Fact (1 < ℓ ^ N) := ⟨Nat.one_lt_pow hN (Fact.out : ℓ.Prime).one_lt⟩
  -- The characters are anticyclotomic, so they take the same value at `g` and at `(c g c)⁻¹`.
  have h_val (w : J) : (d w).1.character (idOrConjInv b g) = (d w).1.character g :=
    (hJ.isAuxPrimeDataAt w w.property).apply_idOrConjInv b g
  rw [universalChar, prod_eq_single_of_mem v (mem_univ v)]
  · simp [h_val, hg v v.property, ZMod.val_one]
  · intro w _ hw
    simp [h_val, hg w w.property, Subtype.coe_ne_coe.2 hw]

/-- Let `ℓ` be prime and `N ≠ 0`. Let `J` be a finite set of primes of the CM field `E` with data
`d` as in `IsTiedPrimes`: each `w ∈ J` carries an anticyclotomic character
`h_w = (d w).1.character` to `ℤ / ℓ ^ N`, and at the Frobenius element `φ = (d v).1.frob` of a prime
`v ∈ J` other than the distinguished prime `P₀ ∈ J`, the character `h_{P₀}` is `1` and the other
`h_w` vanish; `S₀`, `V`, `W` and the slopes play no part. Then at `φ` and at `(c φ c)⁻¹` for the
complex conjugation `c`, the two values of `idOrConjInv b φ`, the polynomial
`ψ_X = ∏ (1 + X_w) ^ h_w` over `R` in variables `X_w`, `w ∈ J`, is `1 + X_{P₀}`. -/
lemma IsTiedPrimes.universalChar_frob (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    {v : FinPlace E} (hv : v ∈ J) (hv_ne : v ≠ P₀) (b : Bool) :
    universalChar (R := R) (fun j : J ↦ (d j).1.character) (idOrConjInv b (d v).1.frob) =
      1 + X ⟨P₀, hJ.first_mem⟩ :=
  hJ.universalChar_eq_one_add_X hN ⟨P₀, hJ.first_mem⟩ (hJ.char_frob_eq_ite v hv hv_ne) b

/-- Let `ℓ` be prime and `N ≠ 0`. Let `J` be a finite set of primes of the CM field `E` with data
`d` as in `IsTiedPrimes`: each `w ∈ J` carries an anticyclotomic character
`h_w = (d w).1.character` to `ℤ / ℓ ^ N` and a tame generator of inertia; `P₀`, `S₀`, `V`, `W` and
the slopes do not enter the claim. Let `γ = (d v).1.tameGenerator` be the tame generator at a prime
`v` of `J`. At `γ` and at `(c γ c)⁻¹` for the complex conjugation `c`, the two values of
`idOrConjInv b γ`, the polynomial `ψ_X = ∏ (1 + X_w) ^ h_w` over `R` in variables `X_w`, `w ∈ J`, is
`1 + X_v`. -/
lemma IsTiedPrimes.universalChar_tame_gen (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (v : J) (b : Bool) :
    universalChar (R := R) (fun j : J ↦ (d j).1.character) (idOrConjInv b (d v).1.tameGenerator) =
      1 + X v :=
  hJ.universalChar_eq_one_add_X hN v (hJ.character_tameGenerator_eq_ite v.property) b

end UniversalTwist

section Finite

variable {E n O : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [CommRing O]
  {ℓ M : ℕ} {ρ : Gal(Ω/E) →* Matrix n n O} {S : Set (FinPlace E)}

/-- Let `E` be a number field embedded in the algebraic closure `Ω` of `ℚ`, let `ρ` be a
representation of `Gal(Ω/E)` by matrices over `O` that is locally constant modulo `ℓ ^ M`, and let
`S` be a finite set of primes of `E`. Let `a ∣ ℓ ^ M` with `QuotSpan a = O / a` finite, and let `L`
be a set of relations `∑ γ, f γ • c γ = 0` on functions `c`. Then the Selmer module of `ρ` with
coefficients in `O / a` is finite. -/
theorem finite_selmerModule {a : O} [Finite (QuotSpan a)] (ha : a ∣ ℓ ^ M)
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : Finite (selmerModule ρ S L (QuotSpan a)) := by
  let : TopologicalSpace (QuotSpan a) := ⊥
  have : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  -- The ring `O / ℓ ^ M` acts on `O / a`, so `ρ` acts through its reduction, hence continuously.
  let : Module (QuotSpan (ℓ ^ M : O)) (QuotSpan a) :=
    Module.IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  have h_cont (b : n → QuotSpan a) : IsLocallyConstant fun g : Gal(Ω/E) ↦ ρ g • b :=
    hρ.comp fun m : Matrix n n (QuotSpan (ℓ ^ M : O)) ↦ m • b
  let V : DiscreteModule O Gal(Ω/E) := .of (actionRep O (n → QuotSpan a) ρ)
    (continuous_prod_of_discrete_right.2 fun b ↦ (h_cont b).continuous)
  -- The Selmer module lies in the finite set of cocycles in `V` unramified outside `S`.
  change (selmerModule ρ S L (QuotSpan a) : Set (Gal(Ω/E) → n → QuotSpan a)).Finite
  refine (finite_cocycles_unramified_outside V hS).subset fun z hz ↦ ?_
  obtain ⟨h_cocycle, h_unr, -, h_const⟩ := mem_selmerModule_iff.1 hz
  exact ⟨⟨h_const.continuous, h_cocycle⟩, fun v hv A hA g hg ↦ h_unr g ⟨v, hv, A, hA, hg⟩⟩

end Finite

section Relations

variable {Γ 𝒢 n Λ O B : Type} [Fintype 𝒢] [Fintype n] [DecidableEq n] [CommRing Λ] [CommRing O]
  [AddCommGroup B] [Module O B]

lemma mapRel_single (ev : Λ →+* O) (g : Γ) (m : Matrix n n Λ) :
    mapRel ev (.single g m) = .single g (m.map ev) := Finsupp.mapRange_single

/-- Mapping the entries of a relation by `e` and then by `ev` is mapping them by `ev ∘ e`. -/
lemma mapRel_mapRel {Λ' : Type} [CommRing Λ'] (e : Λ' →+* Λ) (ev : Λ →+* O)
    (f : Γ →₀ Matrix n n Λ') : mapRel ev (mapRel e f) = mapRel (ev.comp e) f :=
  Finsupp.ext fun _ ↦ Matrix.map_map

/-- Applying `ev` to all matrix entries carries the relations that express the cocycle identity for
`ρ` onto those that express it for `g ↦ ev (ρ g)`. -/
lemma mapRel_image_cocycleRelations [Mul Γ] (ev : Λ →+* O) (ρ : Γ → Matrix n n Λ) :
    mapRel ev '' cocycleRelations ρ = cocycleRelations fun g : Γ ↦ (ρ g).map ev := by
  have h_rel (g g' : Γ) : mapRel ev (.single (g * g') 1 - .single g 1 - .single g' (ρ g)) =
      .single (g * g') 1 - .single g 1 - .single g' ((ρ g).map ev) := by
    simp [mapRel, Finsupp.mapRange_sub']
  simp only [Set.ext_iff, Set.mem_image, cocycleRelations, Set.mem_ofPred_eq]
  grind

/-- The linear equations that a set `R` of relations imposes on the functions on `Γ` that factor
through `π : Γ → 𝒢`. The unknowns are the coordinates of the values on `𝒢`, and there is one
equation for each relation and each coordinate. -/
def relationMatrix (π : Γ → 𝒢) (R : Set (Γ →₀ Matrix n n Λ)) : Matrix (R × n) (𝒢 × n) Λ :=
  .of fun (f, i) (c, j) ↦ f.1.mapDomain π c i j

lemma relationMatrix_apply {Γ 𝒢 n Λ : Type} [CommRing Λ] (π : Γ → 𝒢)
    (R : Set (Γ →₀ Matrix n n Λ)) (f : R) (i : n) (c : 𝒢 × n) :
    relationMatrix π R (f, i) c = (f : Γ →₀ Matrix n n Λ).mapDomain π c.1 i c.2 := rfl

/-- For `π : Γ → 𝒢`, let `f.mapDomain π` be `f` pushed forward along `π`, adding the matrices over
each fibre. Then `∑ c, ev (f.mapDomain π c.1 i c.2) • w c` is coordinate `i` of
`relEval B (mapRel ev f)` applied to `g ↦ w (π g, ·)`, that is, of `∑ g, ev (f g) • w (π g, ·)`. -/
lemma sum_mapDomain_smul_eq_relEval (π : Γ → 𝒢) (ev : Λ →+* O) (w : 𝒢 × n → B)
    (f : Γ →₀ Matrix n n Λ) (i : n) :
    ∑ c : 𝒢 × n, ev (f.mapDomain π c.1 i c.2) • w c =
      relEval B (mapRel ev f) (fun (g : Γ) (j : n) ↦ w (π g, j)) i := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mapRel]
  | add f f' hf hf' =>
    simp [mapRel, Finsupp.mapRange_add', Finsupp.mapDomain_add, add_smul,
      Finset.sum_add_distrib, hf, hf']
  | single g m =>
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (π g)]
    · simp [mapRel]
    · simp +contextual
    · simp

/-- A vector `w` solves the linear system `relationMatrix π R`, with entries mapped by `ev`, if and
only if the function `g ↦ w (π g, ·)` obeys the relations of `R` mapped by `ev`. -/
lemma mem_matrixKernel_relationMatrix (π : Γ → 𝒢) (R : Set (Γ →₀ Matrix n n Λ)) (ev : Λ →+* O)
    (w : 𝒢 × n → B) :
    w ∈ matrixKernel ((relationMatrix π R).map ev) B ↔
      (fun (g : Γ) (i : n) ↦ w (π g, i)) ∈ obeying (mapRel ev '' R) B := by
  simp only [mem_matrixKernel, mem_obeying, Set.forall_mem_image, Prod.forall, Subtype.forall,
    funext_iff, ← sum_mapDomain_smul_eq_relEval, Matrix.map_apply, relationMatrix_apply,
    Pi.zero_apply]

end Relations

variable {E G n σ Λ O O' : Type} [Field E] [EmbeddedNumberField E] [Monoid G] [Fintype n]
  [DecidableEq n] [Fintype σ] [CommRing Λ] [CommRing O] [CommRing O'] {q : ℕ} {S : Set (FinPlace E)}

/-- Let `B` be an abelian group killed by `m ≠ 0`. An element of `B` that is killed by every
homomorphism `B → ℤ / m` is zero. -/
lemma eq_zero_of_forall_hom_zmod_eq_zero {B : Type} [AddCommGroup B] {m : ℕ} [NeZero m]
    (hm : ∀ b : B, m • b = 0) {b : B} (hb : ∀ χ : B →+ ZMod m, χ b = 0) : b = 0 := by
  refine QZ.eq_zero_of_forall_hom_eq_zero fun u ↦ ?_
  obtain ⟨χ, rfl⟩ := (QZ.bijective_ofZMod_comp hm).surjective u
  simp [hb]

/-- Finitely many locally constant functions on an open subgroup `G'` of `Gal(Ω/E)` are all constant
on some open normal subgroup `G''` of `Gal(Ω/E)` that is contained in `G'`. -/
lemma exists_openNormalSubgroup_forall_apply_eq_apply_one (G' : OpenSubgroup Gal(Ω/E)) {V : Type}
    {Y : Set (G'.toSubgroup → V)} (hY : Y.Finite) (hY_const : ∀ y ∈ Y, IsLocallyConstant y) :
    ∃ G'' : OpenNormalSubgroup Gal(Ω/E),
      ∀ g ∈ G'', ∃ hg : g ∈ G'.toSubgroup, ∀ y ∈ Y, y ⟨g, hg⟩ = y 1 := by
  have h_nhds : {u : G'.toSubgroup | ∀ y ∈ Y, y u = y 1} ∈ nhds 1 :=
    hY.eventually_all.2 fun y hy ↦ (hY_const y hy).eventually_eq 1
  obtain ⟨W, hW_sub, hW_open, hW_one⟩ :=
    mem_nhds_iff.1 (G'.isOpen.isOpenMap_subtype_val.image_mem_nhds h_nhds)
  obtain ⟨G'', hG''⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW_open hW_one
  refine ⟨G'', fun g hg ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hW_sub (hG'' hg)
  exact ⟨u.property, hu⟩

/-- Let `G'` be an open subgroup of `Gal(Ω/E)`, let `m ≠ 0` and let `S` be a finite set of primes of
the number field `E`. There is one open normal subgroup `G''` such that, for every abelian group `B`
killed by `m`, each locally constant `z : Gal(Ω/E) → B` that is additive on `G'` and vanishes on
`inertiaAbove Sᶜ`, the union of the inertia groups above the primes outside `S`, vanishes on
`G''`. -/
lemma exists_openNormalSubgroup_forall_eq_zero (G' : OpenSubgroup Gal(Ω/E)) (m : ℕ) [NeZero m]
    (hS : S.Finite) :
    ∃ G'' : OpenNormalSubgroup Gal(Ω/E),
      ∀ (B : Type) [AddCommGroup B], (∀ b : B, m • b = 0) → ∀ z : Gal(Ω/E) → B,
        IsLocallyConstant z →
        (∀ g ∈ G', ∀ g' ∈ G', z (g * g') = z g + z g') →
        (∀ g ∈ inertiaAbove Sᶜ, z g = 0) →
        ∀ g ∈ G'', z g = 0 := by
  -- The continuous homomorphisms `G' → ℤ / m` that are unramified outside the primes above `S`
  -- form a finite set `Y`.
  let : TopologicalSpace (ZMod m) := ⊥
  have : DiscreteTopology (ZMod m) := ⟨rfl⟩
  let H : Subgroup Gal(Ω/E) := G'.toSubgroup
  let V : DiscreteModule ℤ H := .of (.trivial ℤ H (ZMod m))
  let S' : Set (FinPlace (fixedFieldOf H)) := FinPlace.below E ⁻¹' S
  have hS' : S'.Finite := by
    simpa [S'] using
      tendsto_place_comap_cofinite (algebraMap E (fixedFieldOf H)) hS.compl_mem_cofinite
  let Y : Set (H → V) := {y ∈ Z1 V.ρ | ∀ w ∉ S', ∀ A : ClosurePlace, IsPlaceOver A w →
    ∀ g ∈ inertiaGroup H A, y g = 0}
  -- So they are all constant on an open normal subgroup `G''` of `Gal(Ω/E)`.
  obtain ⟨G'', hG''⟩ := exists_openNormalSubgroup_forall_apply_eq_apply_one G'
    (finite_cocycles_unramified_outside V hS' : Y.Finite)
    fun y ⟨⟨hy_cont, _⟩, _⟩ ↦ (IsLocallyConstant.iff_continuous y).2 hy_cont
  refine ⟨G'', fun B _ hm z hz_const hz_add hz_unr g hg ↦ ?_⟩
  have hz_one : z 1 = 0 := by simpa using hz_add 1 (one_mem G') 1 (one_mem G')
  -- The homomorphisms `χ : B → ℤ / m` separate the points of `B`, and `χ ∘ z` lies in `Y`.
  refine eq_zero_of_forall_hom_zmod_eq_zero hm fun χ ↦ ?_
  have h_cocycle : (fun u : H ↦ χ (z u)) ∈ Z1 V.ρ := by
    refine ⟨(hz_const.comp χ).continuous.comp continuous_subtype_val, fun u u' ↦ ?_⟩
    simp [V, hz_add u u.property u' u'.property]
  have h_mem : (fun u : H ↦ χ (z u)) ∈ Y := by
    refine ⟨h_cocycle, fun w hw A hA u hu ↦ ?_⟩
    have hz_zero : z u = 0 := hz_unr u ⟨w.below E, hw, A, hA.isPlaceOver_below, hu⟩
    simp [hz_zero]
  obtain ⟨hg_mem, h_const⟩ : ∃ hg : g ∈ H, ∀ y ∈ Y, y ⟨g, hg⟩ = y 1 := hG'' g hg
  have h_value : χ (z g) = χ (z 1) := h_const _ h_mem
  rw [h_value, hz_one, map_zero]

/-- Let `ρ` be a function from `Gal(Ω/E)` to matrices over a ring `Λ`, let `L` be a set of relations
`∑ γ, f γ • c γ = 0` with matrix coefficients over `Λ`, let `G'` be an open subgroup, let `m ≠ 0`
and let `S` be a finite set of primes of `E`. There is one matrix `A` over `Λ`, with columns indexed
by a finite type `k`, such that for every `ev : Λ → O'` and every `O'`-module `B` killed by `m`, if
`G'` acts trivially on `B ^ n` through `ev ρ`, the Selmer module of `ev ρ` in `B ^ n` is isomorphic
to the kernel of `ev A` on `B ^ k`. -/
theorem exists_matrix_selmerModule_equiv (ρ : Gal(Ω/E) → Matrix n n Λ)
    (G' : OpenSubgroup Gal(Ω/E)) (m : ℕ) [NeZero m] (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n Λ)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k Λ),
      ∀ (O' : Type) [CommRing O'] (ev : Λ →+* O') (B : Type) [AddCommGroup B] [Module O' B],
        (∀ b : B, m • b = 0) →
        (∀ g ∈ G', ∀ b : n → B, (ρ g).map ev • b = b) →
        Nonempty (selmerModule (fun g : Gal(Ω/E) ↦ (ρ g).map ev) S (mapRel ev '' L) B ≃ₗ[O']
          matrixKernel (A.map ev) B) := by
  -- The cocycles factor through one finite quotient `𝒢` of `Gal(Ω/E)`, and `A` is the matrix of
  -- the equations that define the Selmer module among the functions on `𝒢`.
  obtain ⟨G'', h_zero⟩ := exists_openNormalSubgroup_forall_eq_zero G' m hS
  let H : Subgroup Gal(Ω/E) := G''.toSubgroup
  let 𝒢 : Type := Gal(Ω/E) ⧸ H
  let : Fintype 𝒢 := .ofFinite 𝒢
  let π : Gal(Ω/E) → 𝒢 := QuotientGroup.mk
  -- The equations: the cocycle rule, vanishing on inertia outside `S`, and the relations `L`.
  let R : Set (Gal(Ω/E) →₀ Matrix n n Λ) :=
    cocycleRelations ρ ∪ (fun g ↦ Finsupp.single g 1) '' inertiaAbove Sᶜ ∪ L
  refine ⟨R × n, 𝒢 × n, inferInstance, relationMatrix π R, fun O' _ ev B _ _ hm h_triv ↦ ?_⟩
  let Sel := selmerModule (fun g ↦ (ρ g).map ev) S (mapRel ev '' L) B
  let Ker : Submodule O' (𝒢 × n → B) := matrixKernel ((relationMatrix π R).map ev) B
  -- The members of `Sel` are additive on `G'`, so they vanish on `G''` and are functions on `𝒢`.
  have h_inv (z : Gal(Ω/E) → n → B) (hz : z ∈ Sel) (g : Gal(Ω/E)) (g'' : H) :
      z (g * g'') = z g := by
    obtain ⟨h_cocycle, h_unr, -, h_const⟩ := mem_selmerModule_iff.1 hz
    have h_add : ∀ u ∈ G', ∀ u' ∈ G', z (u * u') = z u + z u' :=
      fun u hu u' _ ↦ by rw [h_cocycle, h_triv u hu]
    have h_vanish : z g'' = 0 :=
      h_zero (n → B) (fun b ↦ funext fun i ↦ hm (b i)) z h_const h_add h_unr g'' g''.property
    rw [h_cocycle, h_vanish, smul_zero, add_zero]
  -- A function on `𝒢` is a vector `w` with coordinates in `B`; it gives a member of `Sel` if and
  -- only if it satisfies the equations.
  let pull : (𝒢 × n → B) →ₗ[O'] Gal(Ω/E) → n → B := .pi fun g ↦ .pi fun i ↦ .proj (π g, i)
  have h_rel : mapRel ev '' R = cocycleRelations (fun g ↦ (ρ g).map ev) ∪
      (fun g ↦ Finsupp.single g 1) '' inertiaAbove Sᶜ ∪ mapRel ev '' L := by
    simp [R, Set.image_union, mapRel_image_cocycleRelations, Set.image_image, mapRel_single]
  have h_mem (w : 𝒢 × n → B) : w ∈ Ker ↔ pull w ∈ Sel := by
    have h_const : IsLocallyConstant (pull w) :=
      (IsLocallyConstant.of_discrete w.curry).comp_continuous QuotientGroup.continuous_mk
    have h_Sel : pull w ∈ Sel ↔
        pull w ∈ obeying (mapRel ev '' R) B ∧ IsLocallyConstant (pull w) := by
      rw [h_rel]
      exact Submodule.mem_inf
    rw [h_Sel, and_iff_left h_const]
    exact mem_matrixKernel_relationMatrix π R ev w
  have h_inj : Function.Injective pull := fun w w' h_eq ↦ funext fun (c, i) ↦ by
    obtain ⟨g, rfl⟩ : ∃ g : Gal(Ω/E), π g = c := QuotientGroup.mk_surjective c
    exact congr_fun₂ h_eq g i
  have h_map : Ker.map pull = Sel := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun w hw ↦ (h_mem w).1 hw) fun z hz ↦ ?_
    have h_pull : pull (fun (c, i) ↦ z c.out i) = z := by
      funext g
      obtain ⟨g'', hg''⟩ : ∃ g'' : H, (π g).out = g * g'' := QuotientGroup.mk_out_eq_mul H g
      change z (π g).out = z g
      rw [hg'', h_inv z hz]
    exact ⟨_, (h_mem _).2 (by rwa [h_pull]), h_pull⟩
  exact ⟨((Submodule.equivMapOfInjective pull h_inj Ker).trans (.ofEq _ Sel h_map)).symm⟩

/-- The matrices `ψ_x(g) ρ(g)` over `O'`, where `ψ_x(g)` is the value of
`ψ_X(g) = universalChar h g` at the point `x` and `ρ(g)` is mapped by `e`. The function `ψ_x` need
not be multiplicative. -/
def pointTwist (h : σ → G →* Multiplicative (ZMod q)) (x : σ → O') (e : O →+* O')
    (ρ : G → Matrix n n O) (g : G) : Matrix n n O' :=
  eval x (universalChar h g) • (ρ g).map e

/-- Let `h j : G → ℤ / q` be finitely many homomorphisms, `ρ` a representation of `G` by matrices
over `O`, `e : O → O'` a ring homomorphism and `x` a point with coordinates `x j ∈ O'`. If all
`h j` vanish at `g` and `ρ g` is the identity modulo `ℓ ^ M`, then the twisted matrix
`pointTwist h x e ρ g = (∏ (1 + x_j) ^ (h_j g)) • e (ρ g)` acts trivially on `(O' / ℓ ^ M) ^ n`. -/
lemma pointTwist_smul_eq_self {ℓ M : ℕ} {h : σ → G →* Multiplicative (ZMod q)}
    {ρ : G →* Matrix n n O} {g : G} (hg_char : ∀ j : σ, h j g = 1)
    (hg_red : reduceModPow ℓ M ρ g = 1) (x : σ → O') (e : O →+* O')
    (b : n → QuotSpan (ℓ ^ M : O')) : pointTwist h x e ρ g • b = b := by
  have h_char : eval x (universalChar h g) = 1 := by simp [eval_universalChar, hg_char]
  -- The reduction of `e (ρ g)` is the image of that of `ρ g` under `O / ℓ ^ M → O' / ℓ ^ M`.
  let ē : QuotSpan (ℓ ^ M : O) →+* QuotSpan (ℓ ^ M : O') := Ideal.quotientMap _ e (by simp)
  have h_red : ((ρ g).map e).map (Ideal.Quotient.mk (.span {(ℓ ^ M : O')})) =
      (reduceModPow ℓ M ρ g).map ē := by
    ext i j
    simp [ē, reduceModPow]
  rw [pointTwist, h_char, one_smul, ← map_mk_smul, h_red, hg_red,
    Matrix.map_one ē ē.map_zero ē.map_one, one_smul]

/-- The module `Sel(x)`: the locally constant cocycles in `(O' / ℓ ^ M) ^ n` for the twist
`pointTwist h x e ρ` of `ρ` by `ψ_x` that are unramified outside `S` and obey the relations `L`,
with coefficients mapped by `e`. -/
def selmerAtPoint (ℓ M : ℕ) (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q))
    (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
    (e : O →+* O') (x : σ → O') : Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) :=
  selmerModule (pointTwist h x e ρ) S (mapRel e '' L) (QuotSpan (ℓ ^ M : O'))

variable {ℓ M : ℕ} [NeZero ℓ] {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)}
  {ρ : Gal(Ω/E) →* Matrix n n O}

/-- Let `ℓ ≠ 0` and `q` be natural numbers, let `h j : Gal(Ω/E) → ℤ / q` be finitely many locally
constant homomorphisms, and let `ρ` be a representation of `Gal(Ω/E)` by matrices over `O` that is
locally constant modulo `ℓ ^ M`. Let `S` be a finite set of finite places of `E`. There is a matrix
`A` over `MvPolynomial σ O`, with finitely many columns and possibly infinitely many rows, such that
`Sel(x)` is isomorphic to the kernel of `A` evaluated at `x` on a power of `O' / ℓ ^ M`. This holds
for all `e : O → O'` and all points `x : σ → O'`. -/
theorem exists_matrix_selmerAtPoint_equiv (h_char_const : ∀ j : σ, IsLocallyConstant (h j))
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial σ O)),
      ∀ (O' : Type) [CommRing O'] (e : O →+* O') (x : σ → O'),
        Nonempty (selmerAtPoint ℓ M h ρ S L e x ≃ₗ[O']
          matrixKernel (A.map (eval₂Hom e x)) (QuotSpan (ℓ ^ M : O'))) := by
  -- On the open subgroup `G'` the characters `h j` are trivial, and so is `ρ` modulo `ℓ ^ M`.
  let G' : OpenSubgroup Gal(Ω/E) := ⟨(⨅ j : σ, (h j).ker) ⊓ (reduceModPow ℓ M ρ).ker, by
    change IsOpen (((⨅ j : σ, (h j).ker : Subgroup Gal(Ω/E)) : Set Gal(Ω/E)) ∩ _)
    rw [Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite fun j ↦ (h_char_const j).isOpen_fiber 1).inter
      (hρ.isOpen_fiber 1)⟩
  let ρX (g : Gal(Ω/E)) : Matrix n n (MvPolynomial σ O) := universalChar (R := O) h g • (ρ g).map C
  obtain ⟨r, k, _, A, hA⟩ := exists_matrix_selmerModule_equiv ρX G' (ℓ ^ M) hS (mapRel C '' L)
  refine ⟨r, k, inferInstance, A, fun O' _ e x ↦ ?_⟩
  -- At `X = x` the matrices `ρX g` and the relations are those of `Sel(x)`.
  have h_twist (g : Gal(Ω/E)) : (ρX g).map (eval₂Hom e x) = pointTwist h x e ρ g := by
    ext i j
    simp [ρX, pointTwist, universalChar]
  rw [selmerAtPoint, ← funext h_twist,
    show mapRel e '' L = mapRel (eval₂Hom e x) '' (mapRel C '' L) by
      simp [Set.image_image, mapRel_mapRel]]
  refine hA O' (eval₂Hom e x) (QuotSpan (ℓ ^ M : O')) (nsmul_quot_eq_zero dvd_rfl) fun g hg b ↦ ?_
  obtain ⟨hg_char, hg_red⟩ := Subgroup.mem_inf.1 hg
  rw [h_twist, pointTwist_smul_eq_self (Subgroup.mem_iInf.1 hg_char) (MonoidHom.mem_ker.1 hg_red)]

/-- Let `ℓ ≠ 0`, let the homomorphisms `h j : Gal(Ω/E) → ℤ / q` and the representation `ρ` over `O`,
taken modulo `ℓ ^ M`, be locally constant, let `S` be a finite set of primes of `E` and let `L` be
any set of relations `∑ γ, f γ • c γ = 0` on cocycles `c`. There is a set `𝓜` of polynomials over
`O` such that, at every point `x` over a discrete valuation ring `O'` of characteristic zero, the
length of `Sel(x)` is the least valuation of a value `P(x)`, `P ∈ 𝓜`. -/
theorem exists_isLeast_length_selmerAtPoint (h_char_const : ∀ j : σ, IsLocallyConstant (h j))
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ 𝓜 : Set (MvPolynomial σ O),
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O'),
        IsLeast ((fun P : MvPolynomial σ O ↦ addVal O' (eval₂ e x P)) '' 𝓜)
          (length O' (selmerAtPoint ℓ M h ρ S L e x)) := by
  classical
  obtain ⟨r, k, _, A, hA⟩ := exists_matrix_selmerAtPoint_equiv h_char_const hρ hS L
  refine ⟨maximalMinors A (ℓ ^ M), fun O' _ _ _ e x ↦ ?_⟩
  obtain ⟨φ⟩ := hA O' e x
  rw [φ.length_eq, ← show eval₂Hom e x (ℓ ^ M : MvPolynomial σ O) = ℓ ^ M by simp]
  exact isLeast_length_matrixKernel A (ℓ ^ M) (eval₂Hom e x) (by simp [NeZero.ne])

/-- Let `ℓ ≠ 0`, let the homomorphisms `h j : Gal(Ω/E) → ℤ / q` and the representation `ρ` over `O`,
taken modulo `ℓ ^ M`, be locally constant, let `S` be a finite set of primes of `E` and let `L` be
any set of relations `∑ γ, f γ • c γ = 0` on cocycles `c`. Let `x₀` be a point over a discrete
valuation ring `O₀` of characteristic zero, with `e₀ : O → O₀`. There is a polynomial `P` over `O`
such that the valuation of `P(x₀)` is the length of `Sel(x₀)`, and the valuation of `P(x)` is at
least the length of `Sel(x)` at every point `x` over a ring of the same kind. -/
theorem exists_sharp_polynomial (h_char_const : ∀ j : σ, IsLocallyConstant (h j))
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) {O₀ : Type} [CommRing O₀] [DVR O₀] [CharZero O₀]
    (e₀ : O →+* O₀) (x₀ : σ → O₀) :
    ∃ P : MvPolynomial σ O,
      addVal O₀ (eval₂ e₀ x₀ P) = length O₀ (selmerAtPoint ℓ M h ρ S L e₀ x₀) ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O'),
        length O' (selmerAtPoint ℓ M h ρ S L e x) ≤ addVal O' (eval₂ e x P) := by
  obtain ⟨𝓜, h_least⟩ := exists_isLeast_length_selmerAtPoint h_char_const hρ hS L
  obtain ⟨P, hP, h_sharp⟩ := (h_least O₀ e₀ x₀).1
  exact ⟨P, h_sharp, fun O' _ _ _ e x ↦ (h_least O' e x).2 (Set.mem_image_of_mem _ hP)⟩

end New.Selmer

end

end GrhPort9

-- New.Congruences.Selmer.Descent
section GrhPort10

/-!
# The descent

Primes are added as long as this makes the tied Selmer groups modulo `ϖ ^ k`, `1 ≤ k ≤ e`, shorter.
When no prime does, reciprocity bounds the dual Selmer group at the level given by the exponent of
the tied group, and the comparison of the lengths of the two groups gives the bound for the tied
group. All data are treated at once: a prime that is added for one datum has slope `0` for the
others, which means that their classes stay unramified there. Lengths count composition factors, so
that each step lowers the sum of the lengths by at least `1`.

* `New.Selmer.tilting`: off few residues of `a`, the kernel of `a • evγ - evφ` is short.
* `New.Selmer.exists_slope_totalTiedLength_lt`: one step of the descent.
* `New.Selmer.SelmerDatum.length_tiedSelmer_pow_le`: the bound when no step is possible.
* `New.Selmer.exists_isTiedPrimes_card_le_and_length_le`: boundedly many new primes with slopes make
  the tied Selmer groups of finitely many data short.

Throughout, `E` is a number field with a chosen embedding into the algebraic closure `Ω` of `ℚ`
(`New.EmbeddedNumberField`). From the first prime on, `E` is a CM field, `ℓ` is a prime
(`New.ThePrime`) and `S₀` is a finite set of finite places of `E`; for the Selmer data, `O` is the
integer ring of a finite extension of `ℚ_ℓ` (`New.PadicIntegerRing`).

Notions from other files:
* `New.selmerModule ρ S K B`: locally constant cocycles for `ρ` with values in `Bⁿ`, unramified
  outside `S` and obeying the linear relations `K`; `New.QuotSpan a` is the ring `O / a`.
* `New.Selmer.SelmerDatum ℓ S₀ g₀ O n`: a Galois lattice `T = Oⁿ` with local conditions, unramified
  outside a set `T.places ⊆ S₀`, on which `det(g - 1) ≠ 0` for `g = g₀, g₀^{-c}`.
  `T.tiedSelmer R J x i a` is its Selmer group modulo `a`, unramified outside `T.places ∪ R ∪ R̄`,
  with the ties `z(γ) = s • z(φ)` at the primes of `J` and their conjugates, `s` the slope of datum
  `i`. It is `Sel(J)` for `R = J` and `Sel^𝔮(J)` for `R = J ∪ {𝔮}`. The global term `T.globalTerm`
  is the supremum over `a ≠ 0` of the lengths of `Hom_G(T / a, (T / a)^{*c})`, and `T.placesTerm` is
  the sum `lt_S(T)` of the local terms at the places of `T.places` prime to `ℓ`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J x`: a set `J` of primes outside `S₀ ∪ S̄₀` with places,
  Frobenius elements `φ`, tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, all recorded in
  `x`. The first prime `P₀ ∈ J` has slope `0` and its Frobenius element in the set `W`, and `V i`
  holds at `φ` and `φ^{-c}` where the slope for datum `i` is not zero.
* `New.Selmer.IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l`: the prime `P` with data `l` may be added to
  `J` with any slope for datum `i`. In particular `P` and `P̄` lie outside `S₀ ∪ J`, and `V i` holds
  at `φ = l.frob` and `φ^{-c}`.
* `New.Selmer.evalConjPair g`: the evaluation `ev_g` of a function at `g` and at `g^{-c}`, the
  inverse of the complex conjugate of `g`.

## Relation to the literature

Lowering Selmer groups mod ℓ^n by new local conditions at Chebotarev primes with trivial Frobenius
is known in the literature. Related work: Fakhruddin–Khare–Patrikis, Relative deformation theory,
relative Selmer groups, and lifting irreducible Galois representations, 2021; Mazur–Rubin,
Diophantine stability, 2018; Darmon–Diamond–Taylor, Fermat's Last Theorem, 1995.
-/

noncomputable section

namespace New.Selmer

open Module IsLocalRing LinearMap

/-! ### Tilting -/

open Fintype Polynomial Submodule in
/-- Tilting. Let `evγ, evφ` be linear maps to `(O / I) ^ m`, of finite length, and let `C` be a
submodule of their source. For `a` outside at most `card m` residue classes, the kernel of
`a • evγ - evφ` on `C` is no longer than the part of the kernel of `evγ` on `C` that `evφ` maps into
`evγ C`. -/
lemma tilting {O m B : Type*} [CommRing O] [DVR O] [Fintype m] [AddCommGroup B]
    [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)] (evγ evφ : B →ₗ[O] m → O ⧸ I)
    (C : Submodule O B) :
    ∃ bad : List (ResidueField O),
      bad.length ≤ card m ∧
      ∀ a : O, residue O a ∉ bad →
        length O ↥(C ⊓ (a • evγ - evφ).ker) ≤ length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) := by
  -- Let `C'` be the sum of all the kernels in `C`; then `evφ C' ≤ evγ C'`. Write `evγ C'` as the
  -- image of a map `π` on a free module `Λ`, and choose `σ : Λ → C'` with `evγ ∘ σ = π` and an
  -- endomorphism `U` of `Λ` with `π ∘ U = evφ ∘ σ`. When `a` is no eigenvalue of `U` modulo the
  -- maximal ideal, `a • evγ - evφ` has no smaller image on `C'` than `evγ`, hence no longer kernel.
  let C' : Submodule O B := ⨆ a : O, C ⊓ (a • evγ - evφ).ker
  have hC' : C' ≤ C := by simp [C']
  have h_image : C' ≤ (C'.map evγ).comap evφ := by
    refine iSup_le fun a z ⟨hzC, hz_ker⟩ ↦ ?_
    have h_val : evγ (a • z) = evφ z := by simpa [sub_eq_zero] using hz_ker
    exact ⟨a • z, C'.smul_mem a (mem_iSup_of_mem a ⟨hzC, hz_ker⟩), h_val⟩
  -- The preimage `Λ` of `evγ C'` in `O ^ m` is free of rank at most `card m`.
  let Λ : Submodule O (m → O) := (C'.map evγ).comap (I.mkQ.compLeft m)
  let π : Λ →ₗ[O] C'.map evγ := (I.mkQ.compLeft m).submoduleComap (C'.map evγ)
  have hπ : Function.Surjective π :=
    submoduleComap_surjective_of_surjective _ _ I.mkQ_surjective.comp_left
  obtain ⟨σ, hσ⟩ : ∃ σ : Λ →ₗ[O] C', evγ.submoduleMap C' ∘ₗ σ = π :=
    projective_lifting_property _ _ (evγ.submoduleMap_surjective C')
  obtain ⟨U, hU⟩ : ∃ U : Λ →ₗ[O] Λ, π ∘ₗ U = evφ.restrict h_image ∘ₗ σ :=
    projective_lifting_property _ _ hπ
  have hσ_apply (u : Λ) : evγ (σ u) = π u := congrArg Subtype.val (LinearMap.congr_fun hσ u)
  have hU_apply (u : Λ) : π (U u) = evφ (σ u) := congrArg Subtype.val (LinearMap.congr_fun hU u)
  refine ⟨(U.charpoly.aroots (ResidueField O)).toList, ?_, fun a ha ↦ ?_⟩
  · grw [Multiset.length_toList, card_roots_map_le_natDegree, charpoly_natDegree, finrank_le,
      finrank_pi]
  -- Off the residual roots of the characteristic polynomial, `det (a - U)` is a unit.
  have h_bij : Function.Bijective (algebraMap O (Λ →ₗ[O] Λ) a - U) := by
    have h_unit : IsUnit (U.charpoly.eval a) := by
      simpa [map_monic_ne_zero, charpoly_monic] using ha
    rwa [eval_charpoly, ← isUnit_iff_isUnit_det, End.isUnit_iff] at h_unit
  -- The map `(a • evγ - evφ) ∘ σ = π ∘ (a - U)` is onto `evγ C'`.
  have h_map : C'.map evγ ≤ C'.map (a • evγ - evφ) := by
    intro x hx
    obtain ⟨u, hu⟩ := hπ.comp h_bij.surjective ⟨x, hx⟩
    refine ⟨σ u, (σ u).property, ?_⟩
    simpa [hσ_apply, hU_apply] using congrArg Subtype.val hu
  have h_ker : C' ⊓ evγ.ker ≤ C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ :=
    le_inf (inf_le_inf_right _ hC')
      (inf_le_left.trans (h_image.trans (comap_mono (map_mono hC'))))
  -- Every map splits the length of `C'` into the lengths of image and kernel.
  have h_split (Φ : B →ₗ[O] m → O ⧸ I) :
      length O (C'.map Φ) + length O ↥(C' ⊓ Φ.ker) = length O C' := by
    rw [← relLength_ker C' Φ, relLength_add_length_inf]
  have h_le : C ⊓ (a • evγ - evφ).ker ≤ C' ⊓ (a • evγ - evφ).ker :=
    le_inf (le_iSup (fun t : O ↦ C ⊓ (t • evγ - evφ).ker) a) inf_le_right
  -- The image has finite length, so it cancels.
  refine (ENat.add_le_add_iff_left (k := length O (C'.map (a • evγ - evφ))) length_ne_top).1 ?_
  calc length O (C'.map (a • evγ - evφ)) + length O ↥(C ⊓ (a • evγ - evφ).ker)
    _ ≤ length O (C'.map (a • evγ - evφ)) + length O ↥(C' ⊓ (a • evγ - evφ).ker) :=
      add_le_add_right (length_mono h_le) _
    _ = length O (C'.map evγ) + length O ↥(C' ⊓ evγ.ker) := by rw [h_split, h_split]
    _ ≤ length O (C'.map (a • evγ - evφ)) + length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) :=
      add_le_add (length_mono h_map) (length_mono h_ker)

/-! ### Levels and the exponent of a Selmer group -/

section Levels

open Submodule Ideal

variable {O : Type} [CommRing O] [DVR O]

/-- Let `b = a c` with `a, c ≠ 0`. Multiplication by `c` identifies `O / a` with the `a`-torsion of
`O / b`. -/
lemma exists_injective_quotSpan_onto_torsion {a b c : O} (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : b = a * c) : ∃ f : QuotSpan a →ₗ[O] QuotSpan b,
      Function.Injective f ∧ ∀ y : QuotSpan b, a • y = 0 → ∃ x : QuotSpan a, f x = y := by
  subst hb
  have h_ker : Ideal.span {a} = ker ((Ideal.span {a * c}).mkQ ∘ₗ (c • 1 : O →ₗ[O] O)) :=
    Ideal.ext (by simp [ker_comp, Ideal.mem_span_singleton, mul_comm c, mul_dvd_mul_iff_right hc])
  refine ⟨(Ideal.span {a}).liftQ _ h_ker.le,
    ker_eq_bot.1 ((Ideal.span {a}).ker_liftQ_eq_bot' _ h_ker), fun y hy ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h_dvd : a * c ∣ a * s := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hy
  obtain ⟨t, rfl⟩ : c ∣ s := (mul_dvd_mul_iff_left ha).1 h_dvd
  exact ⟨Ideal.Quotient.mk _ t, rfl⟩

/-- Let `ϖ` be a uniformizer of `O`. An element of `O / ϖ ^ (i + 1)` that `ϖ ^ i` does not kill is a
unit. -/
lemma isUnit_of_pow_smul_ne_zero {ϖ : O} (hϖ : Irreducible ϖ) {i : ℕ}
    {y : QuotSpan (ϖ ^ (i + 1))} (hy : ϖ ^ i • y ≠ 0) : IsUnit y := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  by_contra h_nonunit
  have h_mem : s ∈ maximalIdeal O := fun h ↦ h_nonunit (h.map _)
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h_mem
  have h_dvd : ϖ ^ (i + 1) ∣ ϖ ^ i * s := by simpa [pow_succ] using mul_dvd_mul_left (ϖ ^ i) h_mem
  exact hy ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h_dvd)

end Levels

open Finset Function

/-- Passage to the exponent. Let `E` be a number field embedded in the algebraic closure `Ω` of `ℚ`,
and let `ϖ` be a uniformizer of `O`. The Selmer module modulo `ϖ ^ k` consists of the locally
constant cocycles `z` for `ρ` with values in `(O / ϖ ^ k) ^ n` that are unramified outside `S` and
obey the relations `K`: for each finite family of matrices `f ∈ K` indexed by `Gal(Ω/E)`, the sum
`∑ g, f g • z g` is zero. For some `i ≤ k` this module is no longer than the module modulo `ϖ ^ i`,
and if `i ≠ 0` the latter has a member with a value with a unit coordinate, that is, a member of
order `ϖ ^ i`. -/
lemma exists_length_selmerModule_pow_le {E O n : Type} [Field E] [EmbeddedNumberField E]
    [CommRing O] [DVR O] [Fintype n] [DecidableEq n] (ρ : Gal(Ω/E) → Matrix n n O) {ϖ : O}
    (hϖ : Irreducible ϖ) (S : Set (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O)) (k : ℕ) :
    ∃ i ≤ k,
      length O (selmerModule ρ S K (QuotSpan (ϖ ^ k))) ≤
        length O (selmerModule ρ S K (QuotSpan (ϖ ^ i))) ∧
      (i ≠ 0 → ∃ z ∈ selmerModule ρ S K (QuotSpan (ϖ ^ i)),
        ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) := by
  classical
  -- Let `ϖ ^ i` be the exponent of the module modulo `ϖ ^ k`.
  let Sel : Submodule O (Gal(Ω/E) → n → QuotSpan (ϖ ^ k)) := selmerModule ρ S K (QuotSpan (ϖ ^ k))
  have hk (z : Sel) : ϖ ^ k • z = 0 :=
    Subtype.ext (funext₂ fun _ _ ↦ smul_quot_eq_zero_of_dvd dvd_rfl _)
  obtain ⟨i, hik, hi, h_min⟩ : ∃ i ≤ k, (∀ z : Sel, ϖ ^ i • z = 0) ∧
      ∀ m < i, ¬∀ z : Sel, ϖ ^ m • z = 0 :=
    have h_ex : ∃ i : ℕ, ∀ z : Sel, ϖ ^ i • z = 0 := ⟨k, hk⟩
    ⟨Nat.find h_ex, Nat.find_min' h_ex hk, Nat.find_spec h_ex, fun _ ↦ Nat.find_min h_ex⟩
  have h_top : Submodule.torsionBy O Sel (ϖ ^ i) = ⊤ := Submodule.eq_top_iff'.2 hi
  -- The module modulo `ϖ ^ i` is the `ϖ ^ i`-torsion of the module modulo `ϖ ^ k`, so all of it.
  obtain ⟨f, hf, h_onto⟩ : ∃ f : QuotSpan (ϖ ^ i) →ₗ[O] QuotSpan (ϖ ^ k), Injective f ∧
      ∀ y : QuotSpan (ϖ ^ k), ϖ ^ i • y = 0 → ∃ x : QuotSpan (ϖ ^ i), f x = y :=
    exists_injective_quotSpan_onto_torsion (pow_ne_zero i hϖ.ne_zero)
      (pow_ne_zero (k - i) hϖ.ne_zero) (pow_mul_pow_sub ϖ hik).symm
  refine ⟨i, hik, ?_, fun hi₀ ↦ ?_⟩
  · rw [← length_torsionBy_selmerModule ρ S K hf h_onto, h_top, length_top]
  -- A member that `ϖ ^ (i - 1)` does not kill has a value with a unit coordinate.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi₀
  obtain ⟨z, hz⟩ : ∃ z : Sel, ϖ ^ m • z ≠ 0 := not_forall.1 (h_min m m.lt_succ_self)
  obtain ⟨z', rfl⟩ : z ∈ (selmerModuleMapOfInjective ρ S K hf).range :=
    Submodule.eq_top_iff'.1 ((range_selmerModuleMapOfInjective ρ S K hf h_onto).trans h_top) z
  have hz' : ϖ ^ m • z' ≠ 0 := fun h ↦ hz (by rw [← map_smul, h, map_zero])
  obtain ⟨g, j, h_val⟩ : ∃ (g : Gal(Ω/E)) (j : n), ϖ ^ m • z'.val g j ≠ 0 := by
    by_contra! h_zero
    exact hz' (Subtype.ext (funext₂ h_zero))
  exact ⟨z', z'.property, g, j, isUnit_of_pow_smul_ne_zero hϖ h_val⟩

/-! ### Room for slopes -/

/-- In a local ring whose residue field has `q` elements, a set of fewer than `q - 1` residues
misses the residue of some unit. -/
lemma exists_unit_residue_notMem {O : Type} [CommRing O] [IsLocalRing O]
    {bad : Finset (ResidueField O)} (h_room : #bad + 1 < Nat.card (ResidueField O)) :
    ∃ s : Oˣ, residue O s ∉ bad := by
  classical
  have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (by lia)
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card (t := (univ : Finset (ResidueField O)))
    ((card_insert_le 0 bad).trans_lt (by simpa using h_room))
  obtain ⟨s, rfl⟩ := residue_surjective r
  obtain ⟨hs_unit, hs_bad⟩ : IsUnit s ∧ residue O s ∉ bad := by simpa using hr
  exact ⟨hs_unit.unit, hs_bad⟩

/-- Strict monotonicity of finite sums in `ℕ∞`: if `f ≤ g` on `s`, the terms of `g` are finite and
`f b < g b` for some `b ∈ s`, then the sum of `f` is smaller than the sum of `g`. -/
lemma sum_lt_sum_of_ne_top {α : Type} {s : Finset α} {f g : α → ℕ∞} (h_le : ∀ a ∈ s, f a ≤ g a)
    (h_fin : ∀ a ∈ s, g a ≠ ⊤) {b : α} (hb : b ∈ s) (h_lt : f b < g b) :
    ∑ a ∈ s, f a < ∑ a ∈ s, g a := by
  classical
  have h_rest : ∑ a ∈ s.erase b, f a ≤ ∑ a ∈ s.erase b, g a :=
    sum_le_sum fun a ha ↦ h_le a (mem_of_mem_erase ha)
  rw [← add_sum_erase s f hb, ← add_sum_erase s g hb]
  refine WithTop.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ?_ h_rest) h_lt h_rest
  exact ENat.sum_ne_top.2 fun a ha ↦ h_fin a (mem_of_mem_erase ha)

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

/-! ### The first prime -/

/-- Let `g₀` be inertial at a place of `S₀` prime to `ℓ`, and let `W` be a neighbourhood of `g₀`.
Then there is a prime `P₀` with data `l`, whose norm no prime of `S₀` divides, such that `{P₀}`,
with all slopes `0`, satisfies `IsTiedPrimes`. That is, `P₀` has prime norm, differs from its
complex conjugate `P̄₀`, both lie outside `S₀`, and the conditions on later primes are empty. The
condition on the norm lets the Greenberg–Wiles count keep its extra primes away from `P₀` and
`P̄₀`. -/
lemma exists_isTiedPrimes_singleton {O ι : Type} [CommRing O] {W : Set Gal(Ω/E)}
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) (hW : W ∈ nhds g₀)
    (V : ι → Gal(Ω/E) → Prop) (N : ℕ) :
    ∃ (P₀ : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsTiedPrimes ℓ S₀ V W N P₀ {P₀} fun _ : FinPlace E ↦ (l, (0 : ι → O)) := by
  -- Avoid the primes that divide the norm of a prime of `S₀`; these include `S₀`.
  let R : Set (FinPlace E) := ⋃ v ∈ S₀, placesDividing E v.q
  have hR : R.Finite := S₀.finite_toSet.biUnion fun v _ ↦
    have : NeZero v.q := ⟨v.one_lt_q.ne_bot⟩
    finite_natCast_mem v.q
  have hS₀ (v : FinPlace E) (hv : v ∈ S₀) : v ∈ R := Set.mem_biUnion hv v.1.absNorm_mem
  have hg₀R : g₀ ∈ inertiaAbove (R \ (.conjClosure (∅ : Finset (FinPlace E)) ∪
      placesDividing E ℓ)) := by
    obtain ⟨v, ⟨hvS, hvℓ⟩, hv⟩ := hg₀
    exact ⟨v, ⟨hS₀ v hvS, by simpa using hvℓ⟩, hv⟩
  obtain ⟨P₀, hP₀, h_prime, l, hl_near, -, hl_anti⟩ :=
    exists_isAuxPrimeDataAt N ∅ hR (Subgroup.subset_normalClosure hg₀R) hW
  obtain ⟨hP₀R, hP₀R'⟩ : P₀ ∉ R ∧ star P₀ ∉ R := not_or.1 hP₀
  -- If `v ∈ S₀` divided the prime number `P₀.q`, then `P₀.q ∣ v.q` and `P₀` would divide `v.q`.
  have h_norm (v : FinPlace E) (hv : v ∈ S₀) : v ∉ placesDividing E P₀.q := fun hvP ↦ by
    obtain h_coprime | h_dvd := Nat.coprime_or_dvd_of_prime h_prime v.q
    · exact natCast_notMem_of_coprime h_coprime hvP v.1.absNorm_mem
    · exact hP₀R (Set.mem_biUnion hv (P₀.1.mem_of_dvd (Nat.cast_dvd_cast h_dvd) P₀.1.absNorm_mem))
  have h_split : star P₀ ≠ P₀ := (hl_anti _ Set.subset_union_right).star_ne
  have h_notMem : P₀ ∉ S₀ ∧ star P₀ ∉ S₀ := ⟨mt (hS₀ P₀) hP₀R, mt (hS₀ (star P₀)) hP₀R'⟩
  have h_aux : IsAuxiliary S₀ {P₀} := by simpa [IsAuxiliary, h_prime, h_split] using h_notMem
  exact ⟨P₀, l,
    { auxiliary := h_aux
      first_mem := mem_singleton_self P₀
      isAuxPrimeDataAt := by simpa using hl_anti _ Set.subset_union_right
      char_frob_eq_ite := by simp +contextual
      first_frob_mem := hl_near
      first_slope := rfl
      notMem_placesDividing := by simpa using h_norm
      frob_of_slope_ne_zero := by simp }⟩

variable {O ι : Type} [CommRing O] [PadicIntegerRing O ℓ]

namespace SelmerDatum

variable {M N : ℕ} {a : O} {n : Type} [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-! ### Adding a prime -/

/-- Let `T` be a Selmer datum over `O`, the integer ring of a finite extension of `ℚ_ℓ`. A tied
Selmer group of `T` modulo a divisor `a` of `ℓ ^ M` is finite. -/
lemma finite_tiedSelmer (ha : a ∣ ℓ ^ M) (R J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) (i : ι) :
    Finite (T.tiedSelmer R J x i a) :=
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  finite_selmerModule ha (T.isLocallyConstant M) (Finset.finite_toSet _) _

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i j : ι}

open scoped Classical in
/-- Let `J` satisfy `IsTiedPrimes ℓ S₀ V W N P₀ J x`: its primes lie outside `S₀ ∪ S̄₀` and come
with a place, a Frobenius element, the tame generator `γ_v = (x v).1.tameGenerator`, a character to
`ℤ / ℓ ^ N` and slopes. Let `a ∣ ℓ ^ M`, let `R` be any finite set of places and `K` any set of
linear relations between the values of a function on `Gal(Ω/E)`. If a locally constant cocycle with
values in `(O / a) ^ n` satisfies the relations `K`, is unramified outside `T.places ∪ J ∪ J̄` and
vanishes at `γ_v` and `γ_v^{-c} = (conjGal γ_v)⁻¹` for all `v ∈ J \ R`, then it is unramified
outside `T.places ∪ R ∪ R̄`. -/
lemma selmerModule_inf_ker_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    (R : Finset (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    selmerModule T.ρ (unionWithConj T.places J) K (QuotSpan a) ⊓
        ker (pi fun v : ↥(J \ R) ↦ evalConjPair (x v).1.tameGenerator) ≤
      selmerModule T.ρ (unionWithConj T.places R) K (QuotSpan a) := by
  rintro c ⟨hc, hc_zero⟩
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hc .rfl fun v hv ↦ ?_
  obtain ⟨hvS, w, hw, hvw⟩ : v ∉ T.places ∧ ∃ w ∈ J \ R, v = w ∨ v = star w := by
    grind only [unionWithConj, = mem_union, = mem_image, = mem_sdiff, = Set.mem_sdiff, = mem_coe]
  have h_anti := hp.isAuxPrimeDataAt w (sdiff_subset hw)
  obtain ⟨-, -, hγ : h_anti.isPlaceOver.tameGenerator = (x w).1.tameGenerator⟩ := h_anti.tame_gen
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 := by
    rintro g ⟨u, rfl, hu⟩
    exact T.unramified g ⟨u, hvS, hu⟩
  have h_zero (b : Bool) : c (idOrConjInv b (x w).1.tameGenerator) = 0 :=
    funext fun k ↦ congrFun₂ hc_zero ⟨w, hw⟩ (b, k)
  -- A cocycle that vanishes at the tame generator on the side of `v` is unramified at `v`.
  obtain ⟨b, _, -, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_anti.isPlaceOver h_anti.notMem h_unr hvw
  rw [hγ] at h_side
  obtain ⟨h_inertia, -⟩ := h_side c hc (h_zero b)
  exact h_inertia

/-- Slope `0` means unramified. Let `T` be a Selmer datum: a lattice `O ^ n` with Galois action
`T.ρ`, unramified outside `T.places`. The relations `T.classRelations` are its local conditions
above `ℓ` and vanishing at `T.γ`, a fixed inertia element acting by a scalar, which picks one
cocycle in each class. Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: `J` is a set of auxiliary primes
outside `S₀` with first prime `P₀`. For each `v ∈ J`, `x v` gives a tame generator `γ_v`, a
Frobenius element `φ_v`, a character to `ℤ / ℓ ^ N` and slopes `(x v).2 i`. Let `a ∣ ℓ ^ M`. The
group `T.tiedSelmer J J x i a` consists of the cocycles `z` modulo `a` that obey `T.classRelations`,
are unramified outside `T.places ∪ J ∪ J̄` (first `J`) and satisfy the ties
`z(γ_v) = slope • z(φ_v)` at the primes `v ∈ J` and their conjugates (second `J`). If the slopes
`(x v).2 i` of datum `i` are all `0`, so that the ties read `z(γ_v) = 0`, then these cocycles are
unramified outside `T.places`: they lie in `selmerModule T.ρ T.places T.classRelations (QuotSpan
a)`, the Selmer group without auxiliary primes. -/
lemma tiedSelmer_le_of_slope_eq_zero (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    (h_slope : ∀ v ∈ J, (x v).2 i = 0) :
    T.tiedSelmer J J x i a ≤ selmerModule T.ρ T.places T.classRelations (QuotSpan a) := by
  classical
  intro c hc
  obtain ⟨-, -, h_ties : c ∈ obeying (tieRelations J x i) (QuotSpan a), -⟩ :=
    mem_selmerModule_iff.1 (mem_selmerModule_of_subset hc Set.subset_union_right .rfl)
  -- The ties at `v` and at its conjugate have slope `0`.
  have h_zero (v : FinPlace E) (hv : v ∈ J) (b : Bool) :
      c (idOrConjInv b (x v).1.tameGenerator) = 0 := by
    rw [mem_obeying_tieRelations_iff.1 h_ties v hv b, h_slope v hv, zero_smul]
  have h_ker : c ∈ ker (pi fun v : ↥(J \ ∅) ↦ evalConjPair (O := O) (x v).1.tameGenerator) := by
    ext ⟨v, hv⟩ ⟨b, k⟩
    exact congrFun (h_zero v (sdiff_subset hv) b) k
  exact mem_selmerModule_of_subset (T.selmerModule_inf_ker_le hp ha ∅ _ ⟨hc, h_ker⟩)
    Set.subset_union_left (by simp [unionWithConj])

open scoped Classical in
/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: `J` is a set of primes outside `S₀` with data and
slopes `x` to level `ℓ ^ N`, first prime `P₀` of slope `0` with Frobenius element in `W`, and `V j`
true at Frobenius elements where the slope for `j` is not zero. Let `P` with data `l` be a new
auxiliary prime for a datum `i`: it may be added to `J` with any slope for `i`. Let `a ∣ ℓ ^ M` and
`γ = l.tameGenerator`. Consider a cocycle modulo `a` with the local conditions of `T` and the ties
`z(γ_v) = slope • z(φ_v)` of datum `j` at `v ∈ J` and `v̄`, unramified outside
`T.places ∪ J ∪ J̄ ∪ {P, P̄}`. If it vanishes at `γ` and at `γ^{-c} = (conjGal γ)⁻¹`, then it is
unramified at `P` and `P̄`, hence lies in the tied Selmer group of `J`. -/
lemma tiedSelmer_insert_inf_ker_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {P : FinPlace E}
    {l : AuxPrimeData E (ℓ ^ N)} (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (ha : a ∣ ℓ ^ M) :
    T.tiedSelmer (insert P J) J x j a ⊓ ker (evalConjPair l.tameGenerator) ≤
      T.tiedSelmer J J x j a := by
  -- Add `P` with slope `0` to the set of tied primes; it is the only member of `insert P J \ J`.
  have h_ker : ker (pi fun v : ↥(insert P J \ J) ↦
        evalConjPair (update x P (l, Pi.single i 0) v).1.tameGenerator) =
      (ker (evalConjPair l.tameGenerator) : Submodule O (Gal(Ω/E) → n → QuotSpan a)) := by
    simp [hl.notMem, ker_pi, iInf_subtype]
  rw [tiedSelmer, tiedSelmer, ← h_ker]
  exact T.selmerModule_inf_ker_le (hp.insert_of_isNewAuxiliaryPrime hl 0) ha J
    (T.classRelations ∪ tieRelations J x j)

open scoped Classical in
/-- Add a prime `𝔮 = P` outside `J`, with Frobenius element `l.frob`, tame generator
`l.tameGenerator` and slopes `s`. The tied Selmer group `Sel(J)` of the Selmer datum `T` modulo
`a` for the index `j` consists of the cocycles with the local conditions of `T`, unramified outside
`T.places ∪ J ∪ J̄`, with `z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. A member `z` of the new
group `Sel(J ∪ {𝔮})` lies in `Sel^𝔮(J)` (ties only at `J`, ramification allowed also at `𝔮` and
`𝔮̄`) and satisfies the tie `ev_γ z = s j • ev_φ z`, where `ev_g = evalConjPair g` evaluates at `g`
and at `g^{-c} = (conjGal g)⁻¹`, the inverse of its complex conjugate. -/
lemma tiedSelmer_update_le {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)} (hP : P ∉ J) (s : ι → O) :
    T.tiedSelmer (insert P J) (insert P J) (update x P (l, s)) j a ≤
      T.tiedSelmer (insert P J) J x j a ⊓
        ker (evalConjPair l.tameGenerator - s j • evalConjPair l.frob) := by
  intro c hc
  have h_old : tieRelations (n := n) J x j ⊆ tieRelations (insert P J) (update x P (l, s)) j := by
    rintro r ⟨⟨⟨v, hv⟩, b⟩, rfl⟩
    exact ⟨(⟨v, mem_insert_of_mem hv⟩, b), by simp [ne_of_mem_of_not_mem hv hP]⟩
  have h_new (b : Bool) : c (idOrConjInv b l.tameGenerator) = s j • c (idOrConjInv b l.frob) := by
    have h_rel : Finsupp.single (idOrConjInv b l.tameGenerator) 1 -
        Finsupp.single (idOrConjInv b l.frob) (s j • 1) ∈
          tieRelations (n := n) (insert P J) (update x P (l, s)) j :=
      ⟨(⟨P, mem_insert_self P J⟩, b), by simp⟩
    obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hc
    simpa [sub_eq_zero, funext_iff, Matrix.one_apply] using mem_obeying.1 h_obey _ (.inr h_rel)
  refine ⟨mem_selmerModule_of_subset hc (Set.union_subset_union_right _ h_old) .rfl, ?_⟩
  ext ⟨b, k⟩
  simp [evalConjPair_apply, h_new b]

open scoped Classical in
/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold. Let `𝔮 = P` with data `l` be a new auxiliary prime
for datum `i`: it can be added to `J` with any slope for `i`. Let `φ = l.frob`,
`γ = l.tameGenerator`, `g^{-c}` the inverse of the complex conjugate of `g`, and `a ∣ ℓ ^ M`. For
units `u` outside at most `2 · rank T` (`= 2 · card n`) residue classes, adding `𝔮` with slope `u⁻¹`
gives a tied Selmer group no longer than the part of the old group `Sel(J)` in `T.frobInTameImage`:
the `z` whose values at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of a class with the ties of `J`
that may ramify also at `𝔮` and `𝔮̄`. -/
lemma exists_length_tiedSelmer_insert_le [DecidableEq ι] (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (ha : a ∣ ℓ ^ M) :
    ∃ bad : Finset (ResidueField O), #bad ≤ 2 * Fintype.card n ∧
      ∀ u : Oˣ, residue O u ∉ bad →
        length O (T.tiedSelmer (insert P J) (insert P J) (update x P (l, Pi.single i ↑u⁻¹)) i a) ≤
          length O ↥(T.tiedSelmer J J x i a ⊓ T.frobInTameImage J x i a P l) := by
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  let C : Submodule O (Gal(Ω/E) → n → QuotSpan a) := T.tiedSelmer (insert P J) J x i a
  obtain ⟨bad, h_card, h_bad⟩ := tilting (m := Bool × n) (I := Ideal.span {a})
    (evalConjPair l.tameGenerator) (evalConjPair l.frob) C
  refine ⟨bad.toFinset, bad.toFinset_card_le.trans (by simpa using h_card), fun u hu ↦ ?_⟩
  -- The tie with slope `u⁻¹` says that `u • ev_γ = ev_φ`.
  calc
    _ ≤ length O ↥(C ⊓ ker ((u : O) • evalConjPair l.tameGenerator - evalConjPair l.frob)) := by
      refine length_mono ((T.tiedSelmer_update_le hl.notMem _).trans (inf_le_inf_left C ?_))
      simp +contextual [smul_smul, IsConcreteLE.le_iff, sub_eq_zero]
    _ ≤ length O ↥(C ⊓ ker (evalConjPair l.tameGenerator) ⊓ T.frobInTameImage J x i a P l) :=
      h_bad u (mt List.mem_toFinset.2 hu)
    _ ≤ length O ↥(T.tiedSelmer J J x i a ⊓ T.frobInTameImage J x i a P l) :=
      length_mono (inf_le_inf_right _ (T.tiedSelmer_insert_inf_ker_le hp hl ha))

/-! ### The end of the descent -/

/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀` with data and slopes to level
`ℓ ^ N`, the first one `P₀` with slope `0` and Frobenius element in `W`, and `V i` at Frobenius
elements with nonzero slope for `i`; here `V i g` says that `g` acts trivially on `T / ℓ ^ M`. Let
`M < N` and `a ∣ ℓ ^ M`. The tied Selmer group `Sel(J)` consists of the cocycles modulo `a` with the
local conditions of `T`, unramified outside `T.places ∪ J ∪ J̄`, with the ties
`z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. Suppose that some member has a value with a unit
coordinate, and that for every new auxiliary prime `P` (one that can be added to `J` with any slope
for `i`), with Frobenius element `φ` and tame generator `γ`, each member lies in
`T.frobInTameImage`: its values at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of a class with the
ties of `J` that may ramify also at `P` and `P̄`. Then `Sel(J)` has length at most `T.globalTerm`
plus `T.placesTerm`. -/
lemma length_tiedSelmer_le_of_isUnit (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (h_unit : ∃ z ∈ T.tiedSelmer J J x i a, ∃ (g : Gal(Ω/E)) (k : n), IsUnit (z g k))
    (h_le_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      T.tiedSelmer J J x i a ≤ T.frobInTameImage J x i a P l) :
    length O (T.tiedSelmer J J x i a) ≤ T.globalTerm + T.placesTerm := by
  obtain ⟨z, hz, hz_unit⟩ := h_unit
  -- Counting compares `Sel(J)` with its dual, and reciprocity bounds the dual.
  obtain ⟨A, R, h_count⟩ := T.exists_length_tiedSelmer_le hJ hV hN ha
  calc length O (T.tiedSelmer J J x i a)
    _ ≤ length O (T.dualSelmer hJ hV hN ha A R) + T.placesTerm := h_count
    _ ≤ T.globalTerm + T.placesTerm := add_le_add_left
      (T.length_dualSelmer_le hJ hV hN ha A R hz hz_unit
        fun P l hl ↦ h_le_frobInTameImage P l hl hz) _

/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀` with data and slopes to level
`ℓ ^ N`, the first one `P₀` with slope `0` and Frobenius element in `W`, and `V i` at Frobenius
elements with nonzero slope for `i`; here `V i g` says that `g` acts trivially on `T / ℓ ^ M`. Let
`M < N` and let `ϖ` be a uniformizer with `ϖ ^ e ∣ ℓ ^ M`. The tied Selmer group `Sel(J)` consists
of the cocycles with the local conditions of `T`, unramified outside `T.places ∪ J ∪ J̄`, with the
ties `z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. Suppose that modulo `ϖ ^ k`, for all `1 ≤ k ≤ e`
and all new auxiliary primes `P` (those that can be added to `J` with any slope for `i`), each
member lies in `T.frobInTameImage`: its values at the Frobenius element `φ` and at `φ^{-c}` are the
values at the tame generator `γ` and at `γ^{-c}` of a class with the ties of `J` that may ramify
also at `P` and `P̄`. Then `Sel(J)` modulo `ϖ ^ e` has length at most `T.globalTerm` plus
`T.placesTerm`. -/
lemma length_tiedSelmer_pow_le {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ}
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1)
    (hN : M < N) (he : ϖ ^ e ∣ ℓ ^ M)
    (h_le_frobInTameImage : ∀ k ∈ Icc 1 e, ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
        T.tiedSelmer J J x i (ϖ ^ k) ≤ T.frobInTameImage J x i (ϖ ^ k) P l) :
    length O (T.tiedSelmer J J x i (ϖ ^ e)) ≤ T.globalTerm + T.placesTerm := by
  -- Pass to a level `ϖ ^ k` where the group is no shorter and, unless `k = 0`, has a unit value.
  obtain ⟨k, hk, h_le, h_unit⟩ := exists_length_selmerModule_pow_le T.ρ hϖ
    (unionWithConj T.places J) (T.classRelations ∪ tieRelations J x i) e
  refine h_le.trans ?_
  obtain rfl | hk₀ := eq_or_ne k 0
  · have : Subsingleton (QuotSpan (ϖ ^ 0)) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact length_eq_zero.trans_le zero_le
  · exact T.length_tiedSelmer_le_of_isUnit hJ hV hN ((pow_dvd_pow ϖ hk).trans he) (h_unit hk₀)
      (h_le_frobInTameImage k (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk₀, hk⟩))

end SelmerDatum

variable {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O (n i))

/-! ### The loop over all data and levels -/

/-- The sum of the lengths of the tied Selmer groups `Sel(J)` of `T i` modulo `ϖ ^ k`, over all data
`i` and all levels `1 ≤ k ≤ i₀`. -/
def totalTiedLength [Fintype ι] (ϖ : O) (i₀ : ℕ) (J : Finset (FinPlace E)) {N : ℕ}
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) : ℕ∞ :=
  ∑ p ∈ univ ×ˢ Icc 1 i₀, length O ((T p.1).tiedSelmer J J x p.1 (ϖ ^ p.2))

section Steps

variable {M N : ℕ} {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E}
  {J : Finset (FinPlace E)} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀`, the first one `P₀` with
Frobenius element in `W`, with slopes and with data in `AuxPrimeData E (ℓ ^ N)`. Let `P` with data
`l` be a new auxiliary prime for `i`: one that can be added to `J` with any slope for `i`, so
`P, P̄ ∉ S₀ ∪ J` and `V i` holds at `l.frob`. Let `ϖ ^ e ∣ ℓ ^ M` and let the residue field be
finite with more than `2 · card (n i) · e + 1` elements. Suppose that, for some `1 ≤ k ≤ e`, some
member of the tied Selmer group of `T i` modulo `ϖ ^ k` does not lie in `frobInTameImage`: its
values at `φ, φ^{-c}` (`φ = l.frob`) are not the values at `γ, γ^{-c}` (`γ = l.tameGenerator`) of a
class with the ties of `J` that may ramify also at `P` and `P̄`. Then `P` can be added, with a unit
slope for datum `i` and slope `0` for the others, so that `totalTiedLength`, the sum over all data
and all levels `ϖ ^ m`, `1 ≤ m ≤ e`, of the lengths of the tied Selmer groups, drops. -/
lemma exists_slope_totalTiedLength_lt [Fintype ι] [DecidableEq ι] {ϖ : O} {e k : ℕ} {i : ι}
    (h_room : 2 * Fintype.card (n i) * e + 1 < Nat.card (ResidueField O))
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (he : ϖ ^ e ∣ ℓ ^ M) (hk : k ∈ Icc 1 e)
    (h_fail : ¬(T i).tiedSelmer J J x i (ϖ ^ k) ≤ (T i).frobInTameImage J x i (ϖ ^ k) P l) :
    ∃ s : Oˣ, totalTiedLength T ϖ e (insert P J) (update x P (l, Pi.single i ↑s)) <
      totalTiedLength T ϖ e J x := by
  have h_dvd (m : ℕ) (hm : m ∈ Icc 1 e) : ϖ ^ m ∣ ℓ ^ M :=
    (pow_dvd_pow ϖ (mem_Icc.1 hm).2).trans he
  let x' (u : Oˣ) : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O) :=
    update x P (l, Pi.single i ↑u⁻¹)
  -- At each level `m`, at most `2 · card (n i)` residues in `bad m` are to be avoided, so some unit
  -- `u` is good for all levels.
  choose! bad h_card h_bad using fun (m : ℕ) (hm : m ∈ Icc 1 e) ↦
    (T i).exists_length_tiedSelmer_insert_le hJ hl (h_dvd m hm)
  have h_all : #((Icc 1 e).biUnion bad) ≤ 2 * Fintype.card (n i) * e := by
    simpa [mul_comm] using card_biUnion_le_card_mul (Icc 1 e) bad _ h_card
  obtain ⟨u, hu⟩ := exists_unit_residue_notMem ((Nat.add_le_add_right h_all 1).trans_lt h_room)
  have h_row (m : ℕ) (hm : m ∈ Icc 1 e) :
      length O ((T i).tiedSelmer (insert P J) (insert P J) (x' u) i (ϖ ^ m)) ≤
        length O ↥((T i).tiedSelmer J J x i (ϖ ^ m) ⊓ (T i).frobInTameImage J x i (ϖ ^ m) P l) :=
    h_bad m hm u fun h ↦ hu (mem_biUnion.2 ⟨m, hm, h⟩)
  -- No group grows: for the other data the slope is `0`, so the new group lies in the old one.
  have h_le (j : ι) (m : ℕ) (hm : m ∈ Icc 1 e) :
      length O ((T j).tiedSelmer (insert P J) (insert P J) (x' u) j (ϖ ^ m)) ≤
        length O ((T j).tiedSelmer J J x j (ϖ ^ m)) := by
    obtain rfl | hj := eq_or_ne j i
    · exact (h_row m hm).trans (length_mono inf_le_left)
    · refine length_mono (((T j).tiedSelmer_update_le hl.notMem _).trans ?_)
      simpa [hj] using (T j).tiedSelmer_insert_inf_ker_le hJ hl (h_dvd m hm)
  have h_fin (j : ι) (m : ℕ) (hm : m ∈ Icc 1 e) :
      length O ((T j).tiedSelmer J J x j (ϖ ^ m)) ≠ ⊤ :=
    have := (T j).finite_tiedSelmer (h_dvd m hm) J J x j
    length_ne_top
  -- Where the inclusion fails, the group gets shorter.
  have h_lt : length O ((T i).tiedSelmer (insert P J) (insert P J) (x' u) i (ϖ ^ k)) <
      length O ((T i).tiedSelmer J J x i (ϖ ^ k)) := by
    refine (h_row k hk).trans_lt ?_
    rw [← relLength_add_length_inf ((T i).tiedSelmer J J x i (ϖ ^ k))
      ((T i).frobInTameImage J x i (ϖ ^ k) P l)]
    exact ENat.lt_add_left (ne_top_of_le_ne_top (h_fin i k hk) (length_mono inf_le_left))
      (pos_iff_ne_zero.2 (mt relLength_eq_zero.1 h_fail))
  exact ⟨u⁻¹, sum_lt_sum_of_ne_top (fun (j, m) h_mem ↦ h_le j m (mem_product.1 h_mem).2)
    (fun (j, m) h_mem ↦ h_fin j m (mem_product.1 h_mem).2) (mk_mem_product (mem_univ i) hk) h_lt⟩

/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀` with data and slopes to level
`ℓ ^ N`, the first one `P₀` with slope `0` and Frobenius element in `W`, and `V i` at Frobenius
elements with nonzero slope for `i`; here `V i g` says that `g` acts trivially on `T i / ℓ ^ M`. Let
`M < N`, let `ϖ` be a uniformizer with `ϖ ^ e ∣ ℓ ^ M`, and let the residue field be finite with
more than `2 · card (n i) · e + 1` elements for all `i`. Then there are tied primes `J'` with data
`x'` and the same `P₀` whose number is at most `#J + totalTiedLength`, the latter summing the
lengths of the tied Selmer groups for `J` over all data and all levels `ϖ ^ k`, `1 ≤ k ≤ e`, and
whose tied Selmer groups modulo `ϖ ^ e` have length at most `globalTerm` plus `placesTerm`. -/
lemma exists_isTiedPrimes_length_tiedSelmer_le [Fintype ι] {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ}
    (h_room : ∀ i : ι, 2 * Fintype.card (n i) * e + 1 < Nat.card (ResidueField O))
    (hV : ∀ (i : ι) (g : Gal(Ω/E)), V i g ↔ reduceModPow ℓ M (T i).ρ g = 1) (hN : M < N)
    (he : ϖ ^ e ∣ ℓ ^ M) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) :
    ∃ (J' : Finset (FinPlace E)) (x' : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)),
      IsTiedPrimes ℓ S₀ V W N P₀ J' x' ∧
      (#J' : ℕ∞) ≤ #J + totalTiedLength T ϖ e J x ∧
      ∀ i : ι,
        length O ((T i).tiedSelmer J' J' x' i (ϖ ^ e)) ≤ (T i).globalTerm + (T i).placesTerm := by
  classical
  -- Among the sets of tied primes whose size plus sum of lengths is at most that of `(J, x)`, take
  -- one with the least sum of lengths.
  let Good : Set (Finset (FinPlace E) × (FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O))) :=
    {p | IsTiedPrimes ℓ S₀ V W N P₀ p.1 p.2 ∧
      #p.1 + totalTiedLength T ϖ e p.1 p.2 ≤ #J + totalTiedLength T ϖ e J x}
  obtain ⟨⟨J', x'⟩, ⟨hJ', h_total⟩, h_min⟩ :=
    (InvImage.wf (fun p ↦ totalTiedLength T ϖ e p.1 p.2) wellFounded_lt).has_min Good
      ⟨(J, x), hJ, le_rfl⟩
  refine ⟨J', x', hJ', le_of_add_le_left h_total, fun i ↦
    (T i).length_tiedSelmer_pow_le hϖ hJ' (hV i) hN he fun k hk P l hl ↦ ?_⟩
  -- If an inclusion failed, a further step would be possible.
  by_contra h_fail
  obtain ⟨s, h_lt⟩ := exists_slope_totalTiedLength_lt T (h_room i) hJ' hl he hk h_fail
  let x'' : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O) := update x' P (l, Pi.single i ↑s)
  -- One more prime is paid for by the drop of the sum.
  have h_total' : #(insert P J') + totalTiedLength T ϖ e (insert P J') x'' ≤
      #J' + totalTiedLength T ϖ e J' x' := by
    rw [card_insert_of_notMem hl.notMem, Nat.cast_succ, add_assoc, add_comm 1]
    exact add_le_add_right (Order.add_one_le_of_lt h_lt) _
  exact h_min (insert P J', x'') ⟨hJ'.insert_of_isNewAuxiliaryPrime hl s, h_total'.trans h_total⟩
    h_lt

end Steps

/-- Let `ϖ ^ e ∣ ℓ ^ M`, and fix any `V` and `W`. `IsTiedPrimes ℓ S₀ V W N P₀ J x` says that the
primes of `J` lie outside `S₀` and carry slopes `(x v).2` and data in `AuxPrimeData E (ℓ ^ N)`
(place, Frobenius element `φ_v`, tame generator `γ_v`, character to `ℤ / ℓ ^ N`), with `φ_v ∈ W`
for `v = P₀` and `V i` at `φ_v` where the slope for `i` is not zero. A tied Selmer group consists of
the cocycles with the local conditions of its datum, unramified outside its places, `J` and `J̄`,
with `z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. If all slopes are `0`, the sum
`totalTiedLength` of the lengths of these groups for all data `T i` modulo `ϖ ^ k`, `1 ≤ k ≤ e`,
has a finite bound `b` that depends neither on `N` nor on `P₀`, `J` and `x`. The proof takes the
sum of the lengths of the groups `Sel(∅)` without auxiliary primes. -/
lemma exists_totalTiedLength_le [Fintype ι] (V : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) {ϖ : O}
    {e M : ℕ} (he : ϖ ^ e ∣ ℓ ^ M) :
    ∃ b : ℕ, ∀ {N : ℕ} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
      {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)},
      IsTiedPrimes ℓ S₀ V W N P₀ J x → (∀ v ∈ J, (x v).2 = 0) → totalTiedLength T ϖ e J x ≤ b := by
  have h_dvd (k : ℕ) (hk : k ∈ Icc 1 e) : ϖ ^ k ∣ ℓ ^ M :=
    (pow_dvd_pow ϖ (mem_Icc.1 hk).2).trans he
  -- The groups `Sel(∅)` are finite.
  have h_fin (i : ι) (k : ℕ) (hk : k ∈ Icc 1 e) :
      length O (selmerModule (T i).ρ (T i).places (T i).classRelations (QuotSpan (ϖ ^ k))) ≠ ⊤ :=
    have : NeZero (ϖ ^ k) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) (h_dvd k hk)⟩
    have := finite_selmerModule (h_dvd k hk) ((T i).isLocallyConstant M) (T i).places.finite_toSet
      (T i).classRelations
    length_ne_top
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ∑ p ∈ (univ : Finset ι) ×ˢ Icc 1 e,
      length O (selmerModule (T p.1).ρ (T p.1).places (T p.1).classRelations
        (QuotSpan (ϖ ^ p.2))) :=
    ENat.ne_top_iff_exists.1
      (ENat.sum_ne_top.2 fun (i, k) h_mem ↦ h_fin i k (mem_product.1 h_mem).2)
  refine ⟨b, fun hJ h_slope ↦ ?_⟩
  rw [totalTiedLength, hb]
  exact sum_le_sum fun (i, k) h_mem ↦ length_mono <| (T i).tiedSelmer_le_of_slope_eq_zero hJ
    (h_dvd k (mem_product.1 h_mem).2) fun v hv ↦ congrFun (h_slope v hv) i

open IsDiscreteValuationRing in
/-- Descent. Let `E` be a CM field, `Gal(Ω/E)` the Galois group of the algebraic closure `Ω` of
`ℚ` over it, `ℓ` a prime, `O` the integer ring of a finite extension of `ℚ_ℓ`, and `T i` finitely
many Selmer data: Galois lattices `O ^ (n i)` of rank `card (n i)` with local conditions, unramified
outside the finite set `S₀` of places, on which `det(g - 1) ≠ 0` for `g = g₀, g₀^{-c}`, where
`g^{-c}` is the inverse of the complex conjugate of `g`. Let `g₀` be inertial at a place of `S₀`
prime to `ℓ`, let `W` be a neighbourhood of `g₀`, and let the residue field have more than
`2 · card (n i) · v(ℓ ^ M) + 1` elements for all `i`. There is an integer `s` such that for every
`N > M` there is a set `J` of at most `s` primes that satisfies `IsTiedPrimes` and whose tied
Selmer groups modulo `ℓ ^ M` have length at most `globalTerm + placesTerm`.

`IsTiedPrimes` says that the primes `v ∈ J` have prime norm, that they and their conjugates are
distinct and outside `S₀`, and that each carries slopes `(x v).2` and data `(x v).1` (place,
Frobenius element `φ_v`, tame generator `γ_v`, character to `ℤ / ℓ ^ N`); the first prime `P₀` has
slope `0` and `φ_v ∈ W`, no other prime of `J` or `S₀` divides its norm, the characters take
prescribed values at the Frobenius elements of the later primes, and `φ_v` and `φ_v^{-c}` act
trivially on `T i / ℓ ^ M` where the slope for `i` is not zero.

The tied Selmer group `(T i).tiedSelmer J J x i (ℓ ^ M)` consists of the classes `z` modulo `ℓ ^ M`
that satisfy the local conditions, are unramified outside `(T i).places ∪ J ∪ J̄`, and satisfy the
ties `z(γ_v) = (x v).2 i • z(φ_v)` between tame generator and Frobenius element at the primes
`v ∈ J` and their conjugates. For a datum `T`, `T.globalTerm` is the supremum over `a ≠ 0` of the
lengths of `Hom_G(T / a, (T / a)^{*c})`, with `*c` the dual twisted by complex conjugation, and
`T.placesTerm` is the sum, over the places of `T.places` prime to `ℓ`, of the supremum over
`a ≠ 0` of the excess length of the local cocycles over `T / a`. -/
theorem exists_isTiedPrimes_card_le_and_length_le [Finite ι]
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) (M : ℕ)
    (h_room : ∀ i : ι,
      2 * Fintype.card (n i) * addVal O (ℓ ^ M) + 1 < Nat.card (ResidueField O))
    {W : Set Gal(Ω/E)} (hW : W ∈ nhds g₀) :
    ∃ s : ℕ, ∀ N > M, ∃ (P₀ : FinPlace E) (J : Finset (FinPlace E))
      (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)),
      IsTiedPrimes ℓ S₀ (fun (i : ι) (g : Gal(Ω/E)) ↦ reduceModPow ℓ M (T i).ρ g = 1) W N P₀ J x ∧
      #J ≤ s ∧
      ∀ i : ι,
        length O ((T i).tiedSelmer J J x i (ℓ ^ M)) ≤ (T i).globalTerm + (T i).placesTerm := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨e, he⟩ : ∃ e : ℕ, Associated ((ℓ : O) ^ M) (ϖ ^ e) :=
    associated_pow_irreducible (NeZero.ne _) hϖ
  rw [(addVal_eq_iff_associated _ _).2 he, hϖ.addVal_pow] at h_room
  let V (i : ι) (g : Gal(Ω/E)) : Prop := reduceModPow ℓ M (T i).ρ g = 1
  obtain ⟨b, hb⟩ := exists_totalTiedLength_le T V W he.symm.dvd
  refine ⟨1 + b, fun N hN ↦ ?_⟩
  -- Start from the first prime alone, with slopes `0`, and descend.
  obtain ⟨P₀, l, hJ⟩ := exists_isTiedPrimes_singleton (O := O) hg₀ hW V N
  obtain ⟨J, x, hJ', h_card, h_short⟩ := exists_isTiedPrimes_length_tiedSelmer_le T hϖ
    (fun i ↦ mod_cast h_room i) (fun _ _ ↦ Iff.rfl) hN he.symm.dvd hJ
  refine ⟨P₀, J, x, hJ', ?_, fun i ↦ ?_⟩
  · exact_mod_cast h_card.trans (add_le_add_right (hb hJ fun _ _ ↦ rfl) _)
  · -- The ideals `(ℓ ^ M)` and `(ϖ ^ e)` are equal.
    refine le_of_eq_of_le ?_ (h_short i)
    unfold SelmerDatum.tiedSelmer QuotSpan
    rw [Ideal.span_singleton_eq_span_singleton.2 he]

end New.Selmer

end

end GrhPort10
