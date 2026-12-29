module

public import GrhPort.G545_5
public import GrhPort.G441_8
public import Lib.Adelic.Unitary.Defs
public import Lib.General.Analysis.FiniteFourier
public import Lib.General.LinearAlgebra.IntegralLattices
public import Lib.Shimura.Uniformisation.HolomorphicFamilies

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Multiplicities.EqualMultiplicities
section GrhPort0

/-!
# Equality of multiplicities

The spaces `Y_0, W_1, …, W_m` share the group `G_fin`, the level and the parameter, and differ only
in their signs at the real places. Let `V`, `V'` be two hermitian spaces for whose signs the
parameter `New.Data.paramW` has gap `D.gap`. Then a spherical Hecke operator away from the level `M`
has the same trace on their good forms. The equality of traces is deduced from the comparison of
traces for a test function that is cuspidal at one split place (`New.trace_eq_of_isCuspidalAt`).

## Main definitions and results

* `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm`: the sums of scalar multiples of
  the Rallis series on two spaces are the same multiples of matrix coefficients of one element of
  the Hecke algebra.
* `New.Data.trace_heckeOnGood_eq`, `New.Data.charpoly_heckeOnGood_eq`,
  `New.Data.det_heckeOnGood_eq`: equal traces, characteristic polynomials and determinants.
* `New.Data.rallisOnGood`, `New.Data.det_rallisOnGood_eq`: the Rallis series preserves the good
  forms and has the same determinant on the good forms of both spaces.
* `New.Data.finrank_goodForms_inf_eigenPart_eq`: each eigensystem has the same multiplicity.
* `New.Data.targetDim_eq_finrank_goodForms_spaceW`: the good forms on `Y_0` and on `W_j` have the
  same dimension.

Notions from other files:
* `New.Data.principalForms`: the forms fixed by the principal level `D.chosenLevel` at the chosen
  places above `M`.
* `New.Data.principalRep`: the action on them of `D.chosenGL = ∏ GL_r(𝔽_w)`, over the chosen places
  w.
* `New.Data.goodForms`: the image of the idempotent `D.e₀` on these forms.
* `New.Data.heckeAlgebra`, `New.Data.eigenPart`: the spherical Hecke operators away from `M`, and
  the part with a given eigensystem.
* `New.HCParam.HasGap`: entries of the parameter with different signs are at least `h` apart.

## Relation to the literature

The equality of traces is the analogue of the Jacquet–Langlands correspondence for a quaternion
algebra that is ramified exactly at the real places. Related work: Harris–Labesse, Conditional base
change for unitary groups, 2004; Labesse, Changement de base CM et séries discrètes, 2011.
-/

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

/-- A family `c` in `D.goodTupleFamilies` consists of a polynomial `c x` over the residue field of
each chosen place `x`. Above each of the primes `p₀`, `p₁` these polynomials are monic of degree
`r = card D.RowIndex`, all allowed (`New.IsAllowedPolynomial`), and one of them is primitive. In
particular, some `c x` is primitive: irreducible, with a root that generates the units of the
extension of degree `r` of the residue field. -/
lemma exists_isPrimitivePolynomial
    {c : ∀ x : (i : Fin 2) × D.ChosenPlace i, Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    ∃ x : (i : Fin 2) × D.ChosenPlace i, IsPrimitivePolynomial (Fintype.card D.RowIndex) (c x) := by
  classical
  rw [goodTupleFamilies, Finset.mem_map_equiv, Fintype.mem_piFinset] at hc
  obtain ⟨-, -, w, h_prim⟩ := Finset.mem_filter.1 (hc 0)
  exact ⟨⟨0, w⟩, h_prim⟩

/-- Let `γ` be a finite point of the unitary group whose component is `1` at each place
`D.chosenPlace x`. There is a spherical Hecke operator `p` away from these places with
`⟪z, p y⟫ = ⟪z, γ y⟫` for every space `W` and all forms `z`, `y` on `W` of principal level. -/
lemma exists_heckeAlgebra_inner_eq_inner_translate {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) :
    ∃ p : D.heckeAlgebra, ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.principalForms W),
      inner ℂ z (p.val W y) = inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by
  -- The operator is the mean of the translations by `k γ` over the cosets `k H` in
  -- `K = K₀ ∩ G^M`. The group `H = K ∩ γ K γ⁻¹` is open in the compact group `K`.
  let g : D.offLevelGroup := ⟨γ, hγ⟩
  let K : Subgroup D.offLevelGroup := (stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup
  let H : Subgroup K := (K.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K
  have h_closed : IsClosed (D.offLevelGroup : Set (Gf D.E D.RowIndex)) := by
    have h_eq : (D.offLevelGroup : Set (Gf D.E D.RowIndex)) =
        ⋂ w ∈ Set.range D.chosenPlace, {k | k.atPlace w = 1} := Set.ext fun k ↦ by
          simp [mem_trivialOn]
    rw [h_eq]
    exact isClosed_biInter fun w _ ↦ isClosed_eq (continuous_atPlace w) continuous_const
  have h_compact : IsCompact (K : Set D.offLevelGroup) :=
    h_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_stdLevel
  have h_open : IsOpen (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set D.offLevelGroup) :=
    (IsTopologicalGroup.continuous_conj g⁻¹).isOpen_preimage _
      (isOpen_stdLevel.preimage continuous_subtype_val)
  have h_fin := H.fintypeOfIndexNeZero (h_compact.relIndex_ne_zero h_open)
  let a : ℂ[D.offLevelGroup] := ∑ q : K ⧸ H, .single (q.out * g) 1
  have h_act {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ D.offLevelGroup M)
      (y : M) : ρ.asAlgebraHom a y = ∑ q : K ⧸ H, ρ (q.out * g) y := by
    simp [a]
  -- As `k γ y` depends only on the coset `k H`, left translation by `K` permutes the terms.
  have ha : a ∈ D.sphericalAlgebra := by
    refine D.mem_sphericalAlgebra_of_mem_universalLevelAlgebra (mem_universalLevelAlgebra.2
      fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_)
    have h_inv (k h : K) (hh : h ∈ H) : ρ ((k * h).val * g) y = ρ (k.val * g) y := by
      have h_mem : g⁻¹ * h * g ∈ K := by simpa [H, Subgroup.mem_subgroupOf] using hh
      have h_fix : ρ (g⁻¹ * h * g) y = y := by simpa using mem_levelSpace.1 hy ⟨g⁻¹ * h * g, h_mem⟩
      have h_mul : (k * h).val * g = k.val * g * (g⁻¹ * h * g) := by simp [mul_assoc]
      rw [h_mul, map_mul, End.mul_apply, h_fix]
    rw [h_act]
    simpa using sum_mul_out H (fun k : K ↦ ρ (k * g) y) h_inv
  -- The operator `p` acts as `a` on the forms of every space.
  obtain ⟨p, hp⟩ := D.exists_heckeAlgebra_eq_asAlgebraHom ha
  refine ⟨(h_fin.card : ℂ)⁻¹ • p, fun {s} W z y ↦ ?_⟩
  -- All terms have the same inner product with `z`, as `K` acts unitarily and fixes `z`.
  set π := W.formRep (typeKernel D.paramW s)
  have h_term (k : K) (u : W.Form (typeKernel D.paramW s)) :
      inner ℂ z.val (π k.val u) = inner ℂ z.val u := by
    have h_fix : π k.val z.val = z.val := mem_levelSpace_iff_forall_apply_eq.1 z.prop _
      (inf_trivialOn_le_levelOf ⟨k.prop, k.val.prop⟩)
    rw [← W.inner_formRep k.val z.val u, h_fix]
  have h_sum : inner ℂ z (p.val W y) = h_fin.card * inner ℂ z.val (π γ y) := by
    rw [coe_inner, hp, asAlgebraHom_mapDomain, h_act, inner_sum]
    simp [π, g, h_term]
  exact (inner_smul_right z (p.val W y) _).trans <| by simp [h_sum, Fintype.card_ne_zero]

/-- A term `D.rallisTerm ϑ j W z y i` of Rallis' inner product formula is a vacuum coefficient of
the Weil representation times `⟪z, γ y⟫`, for a representative `γ` of `i`, over the number of
matrices modulo the modulus of the twist. It is a matrix coefficient `⟪z, p y⟫` of a spherical Hecke
operator `p` away from the level `D.M`, the same for all spaces `W`. -/
lemma exists_rallisTerm_eq_inner (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) :
    ∃ p : D.heckeAlgebra, ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.principalForms W), D.rallisTerm ϑ j W z y i = inner ℂ z (p.val W y) := by
  -- The term is a scalar times a matrix coefficient of a representative `γ`, which is supported
  -- away from the places of the modulus, so trivial above `M`.
  let γ : Gf D.E D.RowIndex := SiegelWeil.cosetRep i
  have h_off : γ ∈ D.offLevelGroup := mem_trivialOn.2 fun w ⟨x, hx⟩ ↦ by
    have hw : w ∈ (D.twistModulus ϑ 1).places := (Rows.places_levelModulus ..).ge ⟨.inl x, hx⟩
    simp [γ, mem_supportedOn.1 (SiegelWeil.cosetRep i).prop, hw]
  obtain ⟨p, hp⟩ := D.exists_heckeAlgebra_inner_eq_inner_translate h_off
  let coeff : ℂ := SiegelWeil.vacuumCoeff (Fintype.card (D.Y 1)) (D.descentPair ϑ j).charV γ /
    Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  refine ⟨coeff • p, fun {s} W z y ↦ ?_⟩
  calc D.rallisTerm ϑ j W z y i
      = coeff * inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by
        rw [rallisTerm, SiegelWeil.cosetTerm, mul_div_right_comm]
    _ = inner ℂ z (coeff • p.val W y) := by rw [← hp, inner_smul_right]

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each
infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries
with different signs are at least `2 * D.gap` apart. Let `D.rallisTerm ϑ j` be the terms of Rallis'
inner product formula for the tame character `ϑ` and the descent pair `D.descentPair ϑ j`. Suppose
that for all forms `z`, `y` of principal level the series of these terms times `a` sums to `B z y`
on `V`, and times `a'` sums to `B' z y` on `V'`. Then one spherical Hecke operator `p` gives
`B z y = a ⟪z, p y⟫` on `V` and `B' z y = a' ⟪z, p y⟫` on `V'`. -/
lemma exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) {a a' : ℂ}
    {B : D.principalForms V → D.principalForms V → ℂ}
    {B' : D.principalForms V' → D.principalForms V' → ℂ}
    (hB : ∀ z y : D.principalForms V, HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a * D.rallisTerm ϑ j V z y i) (B z y))
    (hB' : ∀ z y : D.principalForms V', HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a' * D.rallisTerm ϑ j V' z y i) (B' z y)) :
    ∃ p : D.heckeAlgebra,
      (∀ z y : D.principalForms V, B z y = a * inner ℂ z (p.val V y)) ∧
      ∀ z y : D.principalForms V', B' z y = a' * inner ℂ z (p.val V' y) := by
  -- The pairs `(a ⟪z, p y⟫, a' ⟪z, p y⟫)` of functions of `z`, `y` with one `p` in `D.heckeAlgebra`
  -- make a finite-dimensional, hence closed, subspace `N`; it contains every pair of terms of the
  -- two series, so it contains the pair of sums.
  -- `matrixCoeff W` sends an operator `T` to its matrix coefficients `(z, y) ↦ ⟪z, T y⟫`.
  let matrixCoeff {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) :
      End ℂ (D.principalForms W) →ₗ[ℂ] D.principalForms W → D.principalForms W → ℂ :=
    .pi fun z ↦ .pi fun y ↦ innerₛₗ ℂ z ∘ₗ applyₗ y
  let ev {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) :
      D.heckeAlgebra →ₗ[ℂ] End ℂ (D.principalForms W) :=
    { toFun p := p.val W, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let pairs := range ((ev V).prod (ev V'))
  let N := pairs.map ((a • matrixCoeff V).prodMap (a' • matrixCoeff V'))
  -- Finiteness is given explicitly, as instance search for it is too slow on these types.
  have : Module.Finite ℂ (End ℂ (D.principalForms V)) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ (End ℂ (D.principalForms V')) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ pairs := FiniteDimensional.finiteDimensional_submodule pairs
  have : Module.Finite ℂ N := Module.Finite.map pairs _
  have h_term (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
    (D.twistModulus ϑ 1).places.conjClosureᶜ) :
      (fun z y ↦ a * D.rallisTerm ϑ j V z y i, fun z y ↦ a' * D.rallisTerm ϑ j V' z y i) ∈ N := by
    obtain ⟨p, hp⟩ := D.exists_rallisTerm_eq_inner ϑ j i
    refine mem_map.2 ⟨(p.val V, p.val V'), mem_range.2 ⟨p, by simp [ev]⟩, ?_⟩
    ext <;> simp [matrixCoeff, hp]
  have h_sum : HasSum (fun i ↦ (fun z y ↦ a * D.rallisTerm ϑ j V z y i,
      fun z y ↦ a' * D.rallisTerm ϑ j V' z y i)) (B, B') :=
    (Pi.hasSum.2 fun z ↦ Pi.hasSum.2 (hB z)).prodMk (Pi.hasSum.2 fun z ↦ Pi.hasSum.2 (hB' z))
  have h_mem : (B, B') ∈ N := N.closed_of_finiteDimensional.mem_of_tendsto h_sum
    (.of_forall fun t ↦ sum_mem fun i _ ↦ h_term i)
  obtain ⟨T, h_hecke, h_image⟩ := h_mem
  obtain ⟨p, hp⟩ : ∃ p : D.heckeAlgebra, (ev V).prod (ev V') p = T := mem_range.1 h_hecke
  obtain ⟨hB_eq, hB'_eq⟩ :
      a • matrixCoeff V (p.val V) = B ∧ a' • matrixCoeff V' (p.val V') = B' := by
    rw [← hp] at h_image
    simpa [ev] using h_image
  refine ⟨p, fun z y ↦ ?_, fun z y ↦ ?_⟩
  · simp [← hB_eq, matrixCoeff]
  · simp [← hB'_eq, matrixCoeff]

open scoped Classical in
/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V`. As `e₀` projects onto the
good forms and is the sum of the idempotents `e_c = tupleIdem D.RowIndex c` of the good families `c`
of labels, the trace of a spherical Hecke operator `T` on good forms is the sum of the traces of
`T e_c` on all forms of principal level. -/
lemma trace_heckeOnGood_eq_sum [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (T : D.heckeAlgebra) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) = ∑ c ∈ D.goodTupleFamilies,
      trace ℂ (D.principalForms V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) := by
  set e : End ℂ (D.principalForms V) := (D.principalRep V).asAlgebraHom D.e₀ with he
  have he_idem : IsIdempotentElem e := D.isCentralProj_e₀.1.map (D.principalRep V).asAlgebraHom
  -- The good forms are the range of `e`, so `T e` agrees with `T` on them.
  have h_maps (y : D.principalForms V) : (T.val V * e) y ∈ D.goodForms V :=
    (D.heckeOnGood V T ⟨e y, mem_range_self e y⟩).prop
  have h_restrict : D.heckeOnGood V T = (T.val V * e).restrict fun y _ ↦ h_maps y := by
    ext y : 2
    simp [coe_heckeOnGood_apply, he_idem.mem_range_iff.mp y.prop]
  rw [h_restrict, trace_restrict_eq_of_forall_mem _ _ h_maps]
  simp [he, e₀, Finset.mul_sum]

open scoped Classical in
/-- Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each
infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries
with different signs are at least `2 * D.gap` apart. Let `c` be a good family of
labels: a polynomial `c x` of degree `r = card D.RowIndex` over the residue field of each chosen
place `x`, subject to the conditions of `D.goodTupleFamilies`. The product of the label idempotents
of the `c x` is an idempotent `e_c = tupleIdem D.RowIndex c` in the group algebra of the product of
the finite groups `GL_r`. For a spherical Hecke operator `T`, the operator `T e_c` has the same
trace on the forms of principal level of `V` and of `V'`: its test function is cuspidal at a place
`x` where the polynomial `c x` is primitive. -/
lemma trace_mul_tupleIdem_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra)
    {c : ∀ x : (i : Fin 2) × D.ChosenPlace i, Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    trace ℂ (D.principalForms V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) =
      trace ℂ (D.principalForms V')
        (T.val V' * (D.principalRep V').asAlgebraHom (tupleIdem D.RowIndex c)) := by
  obtain ⟨a, ha, hT⟩ : ∃ a ∈ D.sphericalAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (y : D.principalForms W),
        (T.val W y).val = (W.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := T.prop
  obtain ⟨x, h_label, h_irr, -⟩ := D.exists_isPrimitivePolynomial hc
  -- The element `f` of the group algebra of the finite points acts as `T e_c` on every space.
  let f : ℂ[Gf D.E D.RowIndex] :=
    mapDomain D.offLevelGroup.subtype a * D.liftGroupAlgebra (tupleIdem D.RowIndex c)
  have hf_mem : f ∈ universalLevelAlgebra D.chosenLevel :=
    mul_mem (D.mem_sphericalAlgebra.1 ha) (D.liftGroupAlgebra_mem_universalLevelAlgebra _)
  have hf_acts {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (y : D.principalForms W) :
      ((T.val W * (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c)) y).val =
        (W.formRep (typeKernel D.paramW s)).asAlgebraHom f y := by
    rw [End.mul_apply, hT, coe_principalRep_asAlgebraHom_apply, map_mul, End.mul_apply]
  have h_rank : 2 ≤ Fintype.card D.RowIndex := D.nat_le_of_hasLogBound
  have h_gap : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap :=
    D.nat_le_of_hasLogBound
  have h_cusp : IsCuspidalAt (D.isConjApart_chosenPlace.star_ne x x)
      (convIndicator isOpen_levelOf (IsLevel.isCompact (K := D.chosenLevel)) f) :=
    isCuspidalAt_convIndicator_tupleIdem h_label h_irr _
  exact trace_eq_of_isCuspidalAt D.f_even h_rank V V' (fun v ↦ (hs v).mono h_gap)
    (fun v ↦ (hs' v).mono h_gap) hf_mem _ h_cusp (hf_acts V) (hf_acts V')

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`. -/
theorem trace_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) =
      trace ℂ (D.goodForms V') (D.heckeOnGood V' T) := by
  simp only [trace_heckeOnGood_eq_sum]
  exact Finset.sum_congr rfl fun c hc ↦ D.trace_mul_tupleIdem_eq V V' T hc

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same characteristic polynomial on the good forms of `V` and of
`V'`, as the traces of all its powers agree. -/
theorem charpoly_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).charpoly = (D.heckeOnGood V' T).charpoly := by
  exact charpoly_eq_of_trace_pow_eq fun l ↦ by
    rw [← map_pow, ← map_pow, D.trace_heckeOnGood_eq V V']

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same determinant on the good forms of `V` and of `V'`. -/
theorem det_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).det = (D.heckeOnGood V' T).det := by
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, ← charpoly_natDegree,
    ← charpoly_natDegree, D.charpoly_heckeOnGood_eq V V']

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. One spherical
Hecke operator acts on the forms of principal level of both spaces as `D.rallisOperator ϑ j`, the
operator whose matrix coefficient `⟪z, R y⟫` is the series of Rallis' formula for the tame
character `ϑ` and the descent pair `D.descentPair ϑ j` without its normalisation: the sum over the
cosets `i` of `N` times `D.rallisTerm ϑ j V z y i`, where `N` is the number of matrices over the
residue ring of `D.twistModulus ϑ 1` with rows `D.Y 1` and columns `D.RowIndex`. -/
theorem exists_hecke_eq_rallisOperator [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    ∃ p : D.heckeAlgebra,
      p.val V = D.rallisOperator ϑ j V ∧ p.val V' = D.rallisOperator ϑ j V' := by
  let N : ℂ := Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  -- The terms `rallisTerm` are those of the series divided by `N`.
  have h_sum {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (z y : D.principalForms W) :
      HasSum (fun i ↦ N * D.rallisTerm ϑ j W z y i) (inner ℂ z (D.rallisOperator ϑ j W y)) :=
    (D.hasSum_inner_rallisOperator ϑ j W z y).congr_fun fun i ↦ mul_div_cancel₀ _ NeZero.out
  obtain ⟨p, hp, hp'⟩ := D.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm V V' ϑ j (h_sum V)
    (h_sum V')
  refine ⟨N • p, LinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_,
    LinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_⟩
  · exact (inner_smul_right z (p.val V y) N).trans (hp z y).symm
  · exact (inner_smul_right z (p.val V' y) N).trans (hp' z y).symm

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V`. The series of Rallis'
formula (`New.Data.rallisOperator`) preserves the good forms of `V`, as it acts as a spherical Hecke
operator. This is its restriction to the good forms. -/
noncomputable def rallisOnGood [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) : End ℂ (D.goodForms V) :=
  (D.rallisOperator ϑ j V).restrict fun y hy ↦ by
    obtain ⟨p, hp, -⟩ := D.exists_hecke_eq_rallisOperator V V ϑ j
    rw [← hp]
    exact (D.heckeOnGood V p ⟨y, hy⟩).prop

lemma coe_rallisOnGood_apply [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (y : D.goodForms V) :
    (D.rallisOnGood V ϑ j y : D.principalForms V) = D.rallisOperator ϑ j V y :=
  rfl

/-- Let `V`, `V'` be hermitian spaces with signs `s`, `s'`, and let the parameter `D.paramW` have
gap `D.gap` for both. Let `D.rallisOnGood V ϑ j` be the series of Rallis' formula for the tame
character `ϑ` and the descent pair `D.descentPair ϑ j`, restricted to the good forms of `V`. It has
the same determinant as the corresponding operator on the good forms of `V'`. -/
theorem det_rallisOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    (D.rallisOnGood V ϑ j).det = (D.rallisOnGood V' ϑ j).det := by
  obtain ⟨p, hp, hp'⟩ := D.exists_hecke_eq_rallisOperator V V' ϑ j
  have h_good {t : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex t)
      [ht : ∀ v : D.Φ, (toHCParam t (D.paramW v)).HasGap D.gap]
      (hW : p.val W = D.rallisOperator ϑ j W) : D.rallisOnGood W ϑ j = D.heckeOnGood W p := by
    ext y : 2
    rw [coe_rallisOnGood_apply, coe_heckeOnGood_apply, hW]
  rw [h_good V hp, h_good V' hp', D.det_heckeOnGood_eq V V']

open scoped Classical in
/-- Let `V` be a hermitian space with signs `s`, such that for each `v : D.Φ` the doubled parameter
`toHCParam s (D.paramW v)` has gap `D.gap` (`HasGap`). If `T` in `D.heckeAlgebra`, a spherical Hecke
operator away from the level, is `1` on `D.eigenPart V q` and `0` on `D.eigenPart V d` for `d ≠ q`,
then its trace on the good forms is the dimension of the good forms in `D.eigenPart V q`. -/
lemma trace_heckeOnGood_eq_finrank [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    {T : D.heckeAlgebra} {q : FinPlace D.E × ℕ → ℂ}
    (hT : ∀ d : FinPlace D.E × ℕ → ℂ, ∀ y ∈ D.eigenPart V d, T.val V y = if d = q then y else 0) :
    trace ℂ (D.goodForms V) (D.heckeOnGood V T) =
      finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) := by
  -- `T` maps each eigenpart into the `q`-part, and the eigenparts span.
  have h_le : ⨆ d, D.eigenPart V d ≤ (D.eigenPart V q).comap (T.val V) := by
    refine iSup_le fun d y hy ↦ ?_
    rw [mem_comap, hT d y hy]
    aesop
  have h_proj : IsProj ((D.goodForms V ⊓ D.eigenPart V q).comap (D.goodForms V).subtype)
      (D.heckeOnGood V T) := by
    refine ⟨fun y ↦ mem_inf.2 ⟨(D.heckeOnGood V T y).prop,
      h_le ((D.iSup_eigenPart_eq_top V).ge mem_top)⟩,
      fun y ⟨_, hy_eigen⟩ ↦ Subtype.ext ?_⟩
    rw [coe_heckeOnGood_apply, hT q y hy_eigen, ite_eq_left rfl]
  rw [h_proj.trace, (comapSubtypeEquivOfLe inf_le_left).finrank_eq]

/-- Let `V`, `V'` be hermitian spaces with signs `s`, `s'`, which may differ, and let the parameter
`D.paramW` have gap `D.gap` for both. For each eigensystem `q`, the good forms with eigensystem `q`
on `V` and on `V'` make up spaces of the same dimension. -/
theorem finrank_goodForms_inf_eigenPart_eq
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (q : FinPlace D.E × ℕ → ℂ) :
    finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) =
      finrank ℂ (D.goodForms V' ⊓ D.eigenPart V' q : Submodule ℂ (D.principalForms V')) := by
  classical
  -- Finitely many eigensystems occur for `V` or `V'`, and one Hecke operator projects both spaces
  -- of forms onto their `q`-parts.
  let F : Finset (FinPlace D.E × ℕ → ℂ) :=
    ((D.finite_setOf_inf_eigenPart_ne_bot V ⊤).union
      (D.finite_setOf_inf_eigenPart_ne_bot V' ⊤)).toFinset
  obtain ⟨T, hT⟩ := D.exists_hecke_proj_eigenPart q F
  -- `T` acts as the projection also on the eigenparts outside `F`, as these are zero.
  have h_proj {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (hF : ∀ d ∉ F, D.eigenPart W d = ⊥) (d : FinPlace D.E × ℕ → ℂ) :
      ∀ y ∈ D.eigenPart W d, T.val W y = if d = q then y else 0 := fun y hy ↦ by
    by_cases hd : d ∈ F
    · exact hT d (Finset.mem_insert_of_mem hd) y hy
    · simp [(Submodule.mem_bot ℂ).1 ((hF d hd).le hy)]
  have h_trace := D.trace_heckeOnGood_eq V V' T
  rw [D.trace_heckeOnGood_eq_finrank V (h_proj V (by simp +contextual [F, top_inf_eq])),
    D.trace_heckeOnGood_eq_finrank V' (h_proj V' (by simp +contextual [F, top_inf_eq]))] at h_trace
  exact_mod_cast h_trace

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. An eigensystem
`q` that does not occur in the good forms of `V'` does not occur in those of `V`. -/
lemma goodForms_inf_eigenPart_eq_bot_of_eq_bot
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] {q : FinPlace D.E × ℕ → ℂ}
    (h_bot : D.goodForms V' ⊓ D.eigenPart V' q = ⊥) : D.goodForms V ⊓ D.eigenPart V q = ⊥ := by
  rw [← finrank_eq_zero, D.finrank_goodForms_inf_eigenPart_eq V V', h_bot, finrank_bot]

/-- For `1 ≤ j ≤ m` the good forms on `W_j = D.spaceW j` have dimension `D.targetDim`, which is the
dimension of the good forms on `Y_0 = D.spaceY 0`: the identity has the same trace on both. -/
theorem targetDim_eq_finrank_goodForms_spaceW (j : D.LiftIndex) :
    D.targetDim = finrank ℂ (D.goodForms (D.spaceW j)) := by
  simpa [trace_one] using D.trace_heckeOnGood_eq (D.spaceY 0) (D.spaceW j) 1

end Data

end New

end GrhPort0

-- New.Spanning.SecondMoment.PositiveType
section GrhPort1

/-!
# Functions of positive type and singular minors

A function `Θ` on a finite group `G` is of positive type if `Θ (a⁻¹ * b) = ⟪u a, u b⟫` for some
vectors `u a` of a complex inner product space.

Notions from other files:

* `New.invTransposeGL` is the automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`.

## Main definitions and results

* `New.card_mul_sum_det_eq_zero_le`: let `k` be a field with `q` elements, `π` a representation by
  `n × n` matrices over `k`, `A₀` and `A₁` two `n × m` matrices and `Θ ≥ 0` of positive type.
  Suppose that, for `v ≠ 0`, the stabilisers of `A₀ v` under `π` and of `A₁ v` under the
  contragredient of `π` have `Θ`-mass at most `Y ≥ 0`. Then the set where `det (A₁ᵀ π(s) A₀)`
  vanishes has mass at most `(2 Θ(G) + q ^ (|m| + |n| / 2) Y) / q`. The proof counts the kernel with
  an additive character and uses Cauchy–Schwarz.

## Relation to the literature

See `New.Spanning.Unfolding.Moments` for related work.
-/

open scoped BigOperators
open InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar

namespace New

variable {G H k n m : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Field k] [Fintype n] [DecidableEq n] [Fintype m] {u : G → H}

/-- If the inner product of two families of vectors indexed by a finite group `G` has the form
`⟪u a, v b⟫ = f (a⁻¹ * b)`, then `⟪∑ a, u a, ∑ a, v a⟫ = |G| · ∑ s, f s`. -/
lemma inner_sum_sum_eq_card_mul {v : G → H} (f : G → ℂ)
    (h : ∀ a b : G, ⟪u a, v b⟫_ℂ = f (a⁻¹ * b)) :
    ⟪∑ a : G, u a, ∑ a : G, v a⟫_ℂ = Fintype.card G * ∑ s : G, f s := by
  -- For each `a` the map `b ↦ a⁻¹ * b` is a bijection of `G`.
  have h_row (a : G) : ⟪u a, ∑ b : G, v b⟫_ℂ = ∑ s : G, f s := by
    simpa [inner_sum, h] using (Group.mulLeft_bijective a⁻¹).sum_comp f
  rw [sum_inner]
  simp [h_row]

/-- Let `Θ` be of positive type, `Θ (a⁻¹ * b) = ⟪u a, u b⟫`, let `ρ` be a matrix representation of
`G`, and let `c` be an orthonormal family indexed by the vectors of `kⁿ`. Then the squared norm of
`∑ a, c (ρ a x) ⊗ u a` is `|G|` times the sum of `Θ` over the `s` with `ρ s` fixing `x`. -/
lemma norm_sq_sum_tmul_eq_card_mul_sum [DecidableEq k] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* GL n k) {Θ : G → ℝ}
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) {c : (n → k) → E} (hc : Orthonormal ℂ c)
    (x : n → k) :
    ‖∑ a : G, c (ρ a • x) ⊗ₜ[ℂ] u a‖ ^ 2 = Fintype.card G * ∑ s : G with x = ρ s • x, Θ s := by
  let f (s : G) : ℝ := if x = ρ s • x then Θ s else 0
  have h_inner (a b : G) :
      ⟪c (ρ a • x) ⊗ₜ[ℂ] u a, c (ρ b • x) ⊗ₜ[ℂ] u b⟫_ℂ = f (a⁻¹ * b) := by
    simp [f, hu, orthonormal_iff_ite.1 hc, apply_ite ofReal, mul_smul, eq_inv_smul_iff]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_sum_eq_card_mul (fun s ↦ f s) h_inner, sum_filter]
  simp [f]

/-- Orthogonality of characters as a mean: for a primitive additive character `ψ` of a finite field,
the mean of `ψ (z ⬝ᵥ x)` over `x` is `1` if `z = 0` and `0` otherwise. -/
lemma expect_addChar_dotProduct [DecidableEq m] [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) (z : m → k) :
    𝔼 x : m → k, ψ (z ⬝ᵥ x) = if z = 0 then 1 else 0 := by
  simp [Fintype.expect_eq_sum_div_card, sum_addChar_dotProduct hψ, ite_div]

/-- For a primitive additive character `ψ` of a finite field with `q` elements, the functions
`ζ ↦ ψ (-x ⬝ᵥ ζ) / √(q ^ |n|)`, one for each `x : kⁿ`, are orthonormal. -/
lemma orthonormal_addChar_div_sqrt [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) :
    Orthonormal ℂ fun x : n → k ↦ (toLp 2 fun ζ : n → k ↦
      ψ (-x ⬝ᵥ ζ) / √((Fintype.card k : ℝ) ^ Fintype.card n) : EuclideanSpace ℂ (n → k)) := by
  rw [orthonormal_iff_ite]
  intro x y
  have h_mul (ζ : n → k) :
      ψ (-(y ⬝ᵥ ζ)) * starRingEnd ℂ (ψ (-(x ⬝ᵥ ζ))) = ψ ((x - y) ⬝ᵥ ζ) := by
    rw [← map_neg_eq_conj, ← map_add_eq_mul, sub_dotProduct, neg_neg, neg_add_eq_sub]
  -- The character sum is `q ^ |n|` for `x = y` and `0` otherwise.
  have h_sum : ∑ ζ : n → k, ψ (-(y ⬝ᵥ ζ)) * starRingEnd ℂ (ψ (-(x ⬝ᵥ ζ))) =
      if x = y then (Fintype.card k : ℂ) ^ Fintype.card n else 0 := by
    simp [h_mul, sum_addChar_dotProduct hψ, sub_eq_zero, -sub_dotProduct]
  simp [PiLp.inner_apply, div_mul_div_comm, ← ofReal_mul, ← sum_div, h_sum, ite_div]

/-- For an additive character `ψ`, the inner product of the function
`ζ ↦ ψ (-((gᵀ)⁻¹ x) ⬝ᵥ ζ) / r` with the indicator of `g' z` is `ψ (x ⬝ᵥ g⁻¹ g' z) / r`. -/
lemma inner_addChar_invTranspose_smul_single [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ)
    (r : ℝ) (g g' : GL n k) (x z : n → k) :
    ⟪(toLp 2 fun ζ : n → k ↦ ψ (-((invTransposeGL g • x) ⬝ᵥ ζ)) / r : EuclideanSpace ℂ (n → k)),
      EuclideanSpace.single (g' • z) (1 : ℂ)⟫_ℂ = ψ (x ⬝ᵥ (g⁻¹ * g') • z) / r := by
  have h_dot : (invTransposeGL g • x) ⬝ᵥ (g' • z) = x ⬝ᵥ (g⁻¹ * g') • z := by
    simp [invTransposeGL, transposeGL, Units.smul_def, mulVec_transpose, dotProduct_mulVec,
      vecMul_vecMul]
  simp [EuclideanSpace.inner_single_right, ← map_neg_eq_conj, h_dot]

/-- Let `π` be a representation of `G` by `n × n` matrices over a field with `q` elements, `π' s`
the inverse transpose of `π s`, `ψ` a primitive additive character, and `Θ` of positive type,
`Θ (a⁻¹ * b) = ⟪u a, u b⟫`. If the `Θ`-mass of the stabiliser of `x` under `π'` and that of
`z` under `π` are at most `Y`, then `Re ∑ s, ψ (x ⬝ᵥ π(s) z) Θ s ≤ q ^ (|n| / 2) Y`. -/
lemma re_sum_addChar_dotProduct_mul_le [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) (π : G →* GL n k) {Θ : G → ℝ}
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) {x z : n → k} {Y : ℝ}
    (hx : ∑ s : G with x = invTransposeGL (π s) • x, Θ s ≤ Y)
    (hz : ∑ s : G with z = π s • z, Θ s ≤ Y) :
    (∑ s : G, ψ (x ⬝ᵥ (π s • z)) * Θ s).re ≤
      √((Fintype.card k : ℝ) ^ Fintype.card n) * Y := by
  -- Up to the factor `r / |G|` the sum is an inner product `⟪X₁, X₀⟫`, and
  -- `2 ‖X₁‖ ‖X₀‖ ≤ ‖X₁‖² + ‖X₀‖²`, where the squares are `|G|` times the masses of the stabilisers.
  set r : ℝ := √((card k : ℝ) ^ card n)
  let π' : G →* GL n k := invTransposeGL.toMonoidHom.comp π
  let c (v : n → k) : EuclideanSpace ℂ (n → k) := toLp 2 fun ζ ↦ ψ (-v ⬝ᵥ ζ) / r
  let e (v : n → k) : EuclideanSpace ℂ (n → k) := EuclideanSpace.single v 1
  have hc : Orthonormal ℂ c := orthonormal_addChar_div_sqrt hψ
  have he : Orthonormal ℂ e := orthonormal_single
  let X₁ : TensorProduct ℂ (EuclideanSpace ℂ (n → k)) H := ∑ a, c (π' a • x) ⊗ₜ[ℂ] u a
  let X₀ : TensorProduct ℂ (EuclideanSpace ℂ (n → k)) H := ∑ a, e (π a • z) ⊗ₜ[ℂ] u a
  let w (s : G) : ℂ := ψ (x ⬝ᵥ (π s • z)) * Θ s / r
  have h_inner (a b : G) :
      ⟪c (π' a • x) ⊗ₜ[ℂ] u a, e (π b • z) ⊗ₜ[ℂ] u b⟫_ℂ = w (a⁻¹ * b) := by
    simp [c, e, π', w, hu, inner_addChar_invTranspose_smul_single, div_mul_eq_mul_div]
  have h_X : ⟪X₁, X₀⟫_ℂ = card G * ∑ s, w s := inner_sum_sum_eq_card_mul w h_inner
  have hX₁ : ‖X₁‖ ^ 2 ≤ card G * Y :=
    (norm_sq_sum_tmul_eq_card_mul_sum π' hu hc x).trans_le (by gcongr; exact hx)
  have hX₀ : ‖X₀‖ ^ 2 ≤ card G * Y :=
    (norm_sq_sum_tmul_eq_card_mul_sum π hu he z).trans_le (by gcongr)
  have h_cs : 2 * (⟪X₁, X₀⟫_ℂ).re ≤ ‖X₁‖ ^ 2 + ‖X₀‖ ^ 2 := by
    have h_re : (⟪X₁, X₀⟫_ℂ).re ≤ ‖X₁‖ * ‖X₀‖ := re_inner_le_norm (𝕜 := ℂ) X₁ X₀
    linarith [two_mul_le_add_sq ‖X₁‖ ‖X₀‖]
  have hr_pos : 0 < r := by positivity
  calc (∑ s, ψ (x ⬝ᵥ (π s • z)) * Θ s).re
      = r * (2 * (⟪X₁, X₀⟫_ℂ).re / card G) / 2 := by simp [h_X, w, ← sum_div, field]
    _ ≤ r * ((‖X₁‖ ^ 2 + ‖X₀‖ ^ 2) / card G) / 2 := by gcongr
    _ ≤ r * ((card G * Y + card G * Y) / card G) / 2 := by gcongr
    _ = r * Y := by field

/-- The left kernel of a singular matrix over a field with `q` elements has at least `q`
elements. -/
lemma card_le_card_filter_vecMul_eq_zero [DecidableEq m] [Fintype k] [DecidableEq k]
    {Z : Matrix m m k} (hZ : Z.det = 0) : Fintype.card k ≤ #{y : m → k | y ᵥ* Z = 0} := by
  -- The kernel holds the `q` multiples of some `y ≠ 0`.
  obtain ⟨y, hy, hyZ⟩ : ∃ y : m → k, y ≠ 0 ∧ y ᵥ* Z = 0 := exists_vecMul_eq_zero_iff.2 hZ
  exact card_le_card_of_injOn (fun t : k ↦ t • y) (by simp [smul_vecMul, hyZ])
    (smul_left_injective k hy).injOn

/-- Let `π` be a representation of a finite group `G` by `n × n` matrices over a field with `q`
elements, and let `π' s` be the inverse transpose of `π s`. Let `A₀` and `A₁` be two `n × m`
matrices, and let `Θ ≥ 0` be of positive type: `Θ (a⁻¹ * b) = ⟪u a, u b⟫`. Suppose that, for every
`v ≠ 0`, each of two sums of `Θ` is at most `Y ≥ 0`: the sum over the `s` with `π s` fixing `A₀ v`,
and the sum over the `s` with `π' s` fixing `A₁ v`. Then `q · Θ {s | det (A₁ᵀ π(s) A₀) = 0} ≤ 2
Θ(G) + q ^ (|m| + |n| / 2) Y`. -/
lemma card_mul_sum_det_eq_zero_le [DecidableEq m] [Fintype k] [DecidableEq k] (π : G →* GL n k)
    (A₀ A₁ : Matrix n m k) {Θ : G → ℝ} (hΘ : ∀ s : G, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) (Y : ℝ) (hY : 0 ≤ Y)
    (h_fix₀ : ∀ v : m → k, v ≠ 0 → ∑ s : G with A₀ *ᵥ v = π s • A₀ *ᵥ v, Θ s ≤ Y)
    (h_fix₁ : ∀ v : m → k, v ≠ 0 →
      ∑ s : G with A₁ *ᵥ v = invTransposeGL (π s) • A₁ *ᵥ v, Θ s ≤ Y) :
    Fintype.card k * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
      2 * ∑ s : G, Θ s +
        Fintype.card k ^ Fintype.card m * √(Fintype.card k ^ Fintype.card n) * Y := by
  -- With `ψ` a primitive additive character, `∑ y, 𝔼 v, ψ (yᵀ Z v)` counts the left kernel of
  -- `Z = A₁ᵀ π(s) A₀`, which has at least `q` elements if `det Z = 0`. Sum against `Θ` over `s`
  -- first: the terms with `y = 0` or `v = 0` give `Θ(G)`, the others are at most `q^(|n|/2) Y`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar k ℂ, ψ.IsPrimitive :=
    ⟨_, FiniteField.primitiveChar_to_Complex_isPrimitive k⟩
  set r : ℝ := √((card k : ℝ) ^ card n)
  let Z (s : G) : Matrix m m k := A₁ᵀ * (π s).val * A₀
  let W (y v : m → k) (s : G) : ℂ := ψ (y ᵥ* Z s ⬝ᵥ v) * Θ s
  -- For `y, v ≠ 0` the sum of `W y v` is bounded by means of the two stabilisers.
  have off_axes (y v : m → k) (hy : y ≠ 0) (hv : v ≠ 0) : (∑ s, W y v s).re ≤ r * Y := by
    have h_dot (s : G) : y ᵥ* Z s ⬝ᵥ v = (A₁ *ᵥ y) ⬝ᵥ (π s • A₀ *ᵥ v) := by
      simp [Z, Units.smul_def, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]
    simp only [W, h_dot]
    exact re_sum_addChar_dotProduct_mul_le hψ π hu (h_fix₁ y hy) (h_fix₀ v hv)
  -- On the axes `y = 0` and `v = 0` the character is `1`, so the sum is `Θ(G)`.
  have on_axes (y v : m → k) (h : y = 0 ∨ v = 0) : (∑ s, W y v s).re = ∑ s, Θ s := by
    rcases h with rfl | rfl <;> simp [W]
  have h_rY : 0 ≤ r * Y := by positivity
  have h_total : 0 ≤ ∑ s, Θ s := sum_nonneg fun s _ ↦ hΘ s
  have term_le (y v : m → k) : (∑ s, W y v s).re ≤
      (if y = 0 then ∑ s, Θ s else 0) + (if v = 0 then ∑ s, Θ s else 0) + r * Y := by
    split_ifs with hy hv hv
    · linarith [on_axes y v (.inl hy)]
    · linarith [on_axes y v (.inl hy)]
    · linarith [on_axes y v (.inr hv)]
    · linarith [off_axes y v hy hv]
  -- By orthogonality of characters, the mean over `v` is the mass of the `s` with `y` in the left
  -- kernel of `Z s`.
  have mean_eq (y : m → k) : 𝔼 v : m → k, (∑ s, W y v s).re = ∑ s with y ᵥ* Z s = 0, Θ s := by
    rw [← re_expect, expect_sum_comm]
    simp [W, ← expect_mul, expect_addChar_dotProduct hψ, sum_filter, apply_ite Complex.re]
  calc card k * ∑ s with (Z s).det = 0, Θ s
      ≤ ∑ s, #{y | y ᵥ* Z s = 0} * Θ s := by
        rw [mul_sum, sum_filter]
        gcongr with s
        split_ifs with hs
        · exact mul_le_mul_of_nonneg_right (mod_cast card_le_card_filter_vecMul_eq_zero hs) (hΘ s)
        · exact mul_nonneg (Nat.cast_nonneg _) (hΘ s)
    _ = ∑ y : m → k, ∑ s with y ᵥ* Z s = 0, Θ s := by
      simp only [sum_filter, natCast_card_filter, sum_mul, boole_mul]
      exact sum_comm
    _ = ∑ y : m → k, 𝔼 v : m → k, (∑ s, W y v s).re := by simp only [mean_eq]
    _ ≤ ∑ y : m → k, 𝔼 v : m → k,
        ((if y = 0 then ∑ s, Θ s else 0) + (if v = 0 then ∑ s, Θ s else 0) + r * Y) :=
      sum_le_sum fun y _ ↦ expect_le_expect fun v _ ↦ term_le y v
    _ = 2 * ∑ s, Θ s + card k ^ card m * r * Y := by
      -- Each axis gives `Θ(G)`: one `y` in the sum, and `q ^ |m|` times a mean `Θ(G) / q ^ |m|`.
      simp [expect_add_distrib, NNRat.smul_def, field, two_mul, sum_add_distrib]

end New

end GrhPort1

-- New.Spanning.SecondMoment.FewTranslates
section GrhPort2

/-!
# Few translates fill

Let a finite group act unitarily on `T`, let `pr₀` be the projection onto a stable subspace `T₀`,
and let `B : S → T` be linear. Suppose that `pr₀ B` is almost an isometry from below in mean square
and that the second moment of the operators `B* s B` is nearly as small as Cauchy–Schwarz allows.
Then a few translates `s pr₀ B` span almost all of `T₀`. In this file `‖A‖`, written of a linear map
`A`, is its Hilbert–Schmidt norm.

* `New.hilbertSchmidtNorm`, `New.IsNearIsometry`: the Hilbert–Schmidt norm, and the first
  hypothesis.
* `New.isSpread_of_second_moment`: for any subspace `W` of `T₀`, the preimage of `W` under some
  translate `s pr₀ B` is small, in terms of the share of `W` in `T₀` (`New.IsSpread`).
* `New.IsSpread.exists_few_le_finrank_iSup_range`: a logarithm times `dim T₀ / dim S` translates
  span almost all of `T₀`.

## Relation to the literature

Rank bounds from second moments: Welch 1974. Greedy covering with a logarithmic loss: Wolsey, Greedy
algorithm for the submodular set covering problem, 1982.
-/

open Module LinearMap Finset

open scoped InnerProductSpace

namespace New

section Spread

open Submodule

variable {Θ V : Type} [AddCommGroup V] [Module ℂ V]

/-- The maps `B s` spread: for every subspace `F` of `W`, with share `α` of the dimension, the
preimage of `F` under one of them has dimension at most `((1 + α) / 2 + η) dim V`. The share is the
quotient of the two values of `finrank`, so it is `0` if `finrank W = 0`. -/
def IsSpread {W : Type*} [AddCommMonoid W] [Module ℂ W] (B : Θ → V →ₗ[ℂ] W) (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, let α : ℝ := finrank ℂ F / finrank ℂ W
  ∃ s : Θ, finrank ℂ (comap (B s) F) ≤ ((1 + α) / 2 + η) * finrank ℂ V

end Spread

section HilbertSchmidt

open Complex

variable {S T T' : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [FiniteDimensional ℂ T']

/-- The values of a linear map on an orthonormal basis of the source, as one vector of a Hilbert
space. Its inner product is the Hilbert–Schmidt inner product of maps. -/
noncomputable def hilbertSchmidtVector : (S →ₗ[ℂ] T) →ₗ[ℂ] PiLp 2 fun _ : Fin (finrank ℂ S) ↦
  T where
  toFun A := WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hilbert–Schmidt norm of a linear map. -/
noncomputable def hilbertSchmidtNorm (A : S →ₗ[ℂ] T) : ℝ := ‖hilbertSchmidtVector A‖

omit [FiniteDimensional ℂ T] in
lemma hilbertSchmidtNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hilbertSchmidtNorm A := norm_nonneg _

/-- The inner product of `hilbertSchmidtVector A` and `hilbertSchmidtVector B`, the vectors of the
values of `A` and `B` on an orthonormal basis, is the trace of `A* B`: the Hilbert–Schmidt inner
product. -/
lemma inner_hilbertSchmidtVector (A B : S →ₗ[ℂ] T) :
    ⟪hilbertSchmidtVector A, hilbertSchmidtVector B⟫_ℂ = trace ℂ S (A.adjoint ∘ₗ B) := by
  rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℂ S), PiLp.inner_apply]
  exact sum_congr rfl fun i _ ↦ (adjoint_inner_right A _ _).symm

lemma hilbertSchmidtNorm_sq_eq_trace (A : S →ₗ[ℂ] T) :
    ((hilbertSchmidtNorm A ^ 2 : ℝ) : ℂ) = trace ℂ S (A.adjoint ∘ₗ A) := by
  simp [← inner_hilbertSchmidtVector, hilbertSchmidtNorm, inner_self_eq_norm_sq_to_K]

/-- The squared Hilbert–Schmidt norm of `A` is the sum of `‖A (b i)‖ ^ 2` over the vectors `b i` of
any orthonormal basis `b` of `S`. -/
lemma hilbertSchmidtNorm_sq_eq_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : ι, ‖A (b i)‖ ^ 2 := by
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, trace_eq_sum_inner _ b, ofReal_sum]
  simp [inner_self_eq_norm_sq_to_K, adjoint_inner_right]

/-- The squared Hilbert–Schmidt norm is the sum of the squared moduli of the matrix entries. -/
lemma hilbertSchmidtNorm_sq_eq_sum_entries {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ S) (c : OrthonormalBasis κ ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ j : κ, ∑ i : ι, ‖⟪A (b i), c j⟫_ℂ‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq_eq_sum b, sum_comm]
  exact sum_congr rfl fun i _ ↦ (c.sum_sq_norm_inner_left _).symm

lemma hilbertSchmidtNorm_adjoint (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  rw [← sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _), ← ofReal_inj,
    hilbertSchmidtNorm_sq_eq_trace,
    hilbertSchmidtNorm_sq_eq_trace, adjoint_adjoint, trace_comp_comm']

/-- If `‖A x‖ ≤ ‖B x‖` for all `x`, then the Hilbert–Schmidt norm of `A` is at most that of `B`. -/
lemma hilbertSchmidtNorm_le_of_norm_le {A : S →ₗ[ℂ] T} {B : S →ₗ[ℂ] T'}
    (h_le : ∀ x : S, ‖A x‖ ≤ ‖B x‖) :
    hilbertSchmidtNorm A ≤ hilbertSchmidtNorm B := by
  rw [← sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S),
      hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S)]
  exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_le _) 2

/-- The orthogonal projection onto a subspace, as the linear map under `starProjection`. -/
noncomputable def orthoProj (U : Submodule ℂ S) : S →ₗ[ℂ] S := U.starProjection

lemma adjoint_orthoProj (U : Submodule ℂ S) : (orthoProj U).adjoint = orthoProj U :=
  U.starProjection_isSymmetric.adjoint_eq

lemma orthoProj_comp_self (U : Submodule ℂ S) : orthoProj U ∘ₗ orthoProj U = orthoProj U :=
  LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)

/-- The squared Hilbert–Schmidt norm of the orthogonal projection onto `U` is `dim U`. -/
lemma hilbertSchmidtNorm_orthoProj_sq (U : Submodule ℂ S) :
    hilbertSchmidtNorm (orthoProj U) ^ 2 = finrank ℂ U := by
  have h_proj : IsProj U (orthoProj U) :=
    ⟨U.starProjection_apply_mem, fun _ ↦ Submodule.starProjection_eq_self_iff.2⟩
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, adjoint_orthoProj, orthoProj_comp_self, h_proj.trace,
    ofReal_natCast]

lemma hilbertSchmidtNorm_comp_orthoProj_le (A : S →ₗ[ℂ] T) (U : Submodule ℂ S) :
    hilbertSchmidtNorm (A ∘ₗ orthoProj U) ≤ hilbertSchmidtNorm A := by
  rw [← hilbertSchmidtNorm_adjoint (A ∘ₗ orthoProj U), ← hilbertSchmidtNorm_adjoint A, adjoint_comp,
    adjoint_orthoProj]
  exact hilbertSchmidtNorm_le_of_norm_le fun x ↦ U.norm_starProjection_apply_le (A.adjoint x)

/-- The squared Hilbert–Schmidt norm of `pr_W A` is the real part of the inner product of
`pr_W` with `A A*`, where `hilbertSchmidtVector` carries the Hilbert–Schmidt inner product of
maps. -/
lemma hilbertSchmidtNorm_orthoProj_comp_sq (W : Submodule ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm (orthoProj W ∘ₗ A) ^ 2 = re ⟪hilbertSchmidtVector (orthoProj W),
      hilbertSchmidtVector (A ∘ₗ A.adjoint)⟫_ℂ := by
  set p : T →ₗ[ℂ] T := orthoProj W
  have h_adjoint : (p ∘ₗ A).adjoint ∘ₗ (p ∘ₗ A) = A.adjoint ∘ₗ p ∘ₗ A := by
    rw [adjoint_comp, adjoint_orthoProj, comp_assoc, ← comp_assoc A p, orthoProj_comp_self]
  rw [inner_hilbertSchmidtVector, adjoint_orthoProj, ← comp_assoc, trace_comp_comm', ← h_adjoint,
    ← hilbertSchmidtNorm_sq_eq_trace, ofReal_re]

/-- `A` is almost an isometry from below in mean square, with the error `ε`: on every subspace `U`
its squared Hilbert–Schmidt norm `‖A pr_U‖²` is at least `dim U - ε dim S`. -/
def IsNearIsometry (A : S →ₗ[ℂ] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S, finrank ℂ U - ε * finrank ℂ S ≤ hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2

/-- If the squared Hilbert–Schmidt norm of `A* A - 1` is at most `ε² dim S`, then
`IsNearIsometry A ε`: on every subspace `U` the squared Hilbert–Schmidt norm of `A` is at least
`dim U - ε dim S`. -/
lemma isNearIsometry_of_hilbertSchmidtNorm_le {A : S →ₗ[ℂ] T} {ε : ℝ} (hε : 0 ≤ ε)
    (h_defect : hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ^ 2 ≤ ε ^ 2 * finrank ℂ S) :
      IsNearIsometry A ε := by
  intro U
  set p : S →ₗ[ℂ] S := orthoProj U
  have h_norm : hilbertSchmidtNorm (A ∘ₗ p) ^ 2 = re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (A.adjoint ∘ₗ A)⟫_ℂ := by
    rw [← hilbertSchmidtNorm_adjoint, adjoint_comp, adjoint_orthoProj,
      hilbertSchmidtNorm_orthoProj_comp_sq,
      adjoint_adjoint]
  have h_dim : (finrank ℂ U : ℝ) = re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (1 : S →ₗ[ℂ] S)⟫_ℂ := by
    simpa [hilbertSchmidtNorm_orthoProj_sq, End.one_eq_id] using
      hilbertSchmidtNorm_orthoProj_comp_sq U (1 : S →ₗ[ℂ] S)
  have h_diff : hilbertSchmidtNorm (A ∘ₗ p) ^ 2 - finrank ℂ U =
      re ⟪hilbertSchmidtVector p, hilbertSchmidtVector (A.adjoint ∘ₗ A - 1)⟫_ℂ := by
    rw [map_sub, inner_sub_right, sub_re, h_norm, h_dim]
  have h_bound : hilbertSchmidtNorm p * hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ≤ ε * finrank ℂ
    S := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (hilbertSchmidtNorm p * hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1)) ^ 2
        ≤ finrank ℂ S * (ε ^ 2 * finrank ℂ S) := by
          rw [mul_pow, hilbertSchmidtNorm_orthoProj_sq]
          gcongr
          exact U.finrank_le
      _ = (ε * finrank ℂ S) ^ 2 := by ring
  have h_cs : |re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (A.adjoint ∘ₗ A - 1)⟫_ℂ| ≤ ε * finrank ℂ S :=
    (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans h_bound)
  linarith [(abs_le.1 h_cs).1]

omit [FiniteDimensional ℂ T] in
/-- A near isometry with the error `ε` is one with any larger error. -/
lemma IsNearIsometry.mono {A : S →ₗ[ℂ] T} {ε ε' : ℝ} (hA : IsNearIsometry A ε) (h_le : ε ≤ ε') :
    IsNearIsometry A ε' :=
  fun U ↦ le_trans (by gcongr) (hA U)

/-- Let `pr₀` be any endomorphism. If `pr₀ B` is almost an isometry from below in mean square, with
an error `ε` below `1`, and the source `S` is not zero, then the range of `pr₀` is not zero. -/
lemma IsNearIsometry.finrank_range_pos [Nontrivial S] {pr₀ : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T} {ε : ℝ}
    (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε) (hε : ε < 1) : 0 < finrank ℂ (range pr₀) := by
  -- Otherwise `pr₀ = 0`, and the hypothesis for the whole of `S` reads `(1 - ε) dim S ≤ 0`.
  refine Nat.pos_of_ne_zero fun h_zero ↦ ?_
  obtain rfl : pr₀ = 0 := range_eq_bot.1 (Submodule.finrank_eq_zero.1 h_zero)
  have h_top : finrank ℂ S - ε * finrank ℂ S ≤ 0 := by simpa [hilbertSchmidtNorm] using h_isom ⊤
  have h_pos : (0 : ℝ) < finrank ℂ S := by exact_mod_cast finrank_pos
  nlinarith

omit [FiniteDimensional ℂ T] in
/-- An orthogonal projection `pr` splits `y` orthogonally: `‖y‖² = ‖pr y‖² + ‖(1 - pr) y‖²`. -/
lemma norm_sq_eq_add_of_isSymmetricProjection {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (y : T) : ‖y‖ ^ 2 = ‖pr y‖ ^ 2 + ‖(1 - pr) y‖ ^ 2 := by
  have h_orth : ⟪pr y, (1 - pr) y⟫_ℂ = 0 := by
    rw [hpr.isSymmetric, ← End.mul_apply, hpr.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth

/-- For an orthogonal projection `p` and any `q`: in squared Hilbert–Schmidt norm, the part
`(1 - p q) A` that `p q` misses is at most the sum of the parts that `p` and `q` miss. -/
lemma hilbertSchmidtNorm_one_sub_mul_comp_sq_le {p : T →ₗ[ℂ] T} (hp : p.IsSymmetricProjection)
    (q : T →ₗ[ℂ] T) (A : S →ₗ[ℂ] T) : hilbertSchmidtNorm ((1 - p * q) ∘ₗ A) ^ 2 ≤
      hilbertSchmidtNorm ((1 - p) ∘ₗ A) ^ 2 + hilbertSchmidtNorm ((1 - q) ∘ₗ A) ^ 2 := by
  simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), ← sum_add_distrib, comp_apply]
  refine sum_le_sum fun i _ ↦ ?_
  -- The inequality holds for the value `y` of `A` at each basis vector.
  generalize A (stdOrthonormalBasis ℂ S i) = y
  -- Split `1 - p q` into the orthogonal parts `p (1 - q)` and `1 - p`.
  have h_range : p * (1 - p * q) = p * (1 - q) := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.eq]
  have h_ker : (1 - p) * (1 - p * q) = 1 - p := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.one_sub_mul_self]
  have h_split : ‖(1 - p * q) y‖ ^ 2 = ‖p ((1 - q) y)‖ ^ 2 + ‖(1 - p) y‖ ^ 2 := by
    rw [norm_sq_eq_add_of_isSymmetricProjection hp, ← End.mul_apply, ← End.mul_apply (1 - p),
      h_range, h_ker, End.mul_apply]
  have h_contract : ‖p ((1 - q) y)‖ ^ 2 ≤ ‖(1 - q) y‖ ^ 2 := by
    linarith [norm_sq_eq_add_of_isSymmetricProjection hp ((1 - q) y),
      sq_nonneg ‖(1 - p) ((1 - q) y)‖]
  linarith

/-- Let `IsNearIsometry A ε`: `dim U - ε dim S ≤ ‖A pr_U‖²` in Hilbert–Schmidt norm for all
subspaces `U`. If an orthogonal projection `pr` misses at most `δ dim S` of the squared norm of
`A`, then `IsNearIsometry (pr A) (ε + δ)`. -/
lemma IsNearIsometry.proj_comp {A : S →ₗ[ℂ] T} {ε δ : ℝ} (hA : IsNearIsometry A ε)
    {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (h_rest : hilbertSchmidtNorm ((1 - pr) ∘ₗ A) ^ 2 ≤ δ * finrank ℂ S) :
    IsNearIsometry (pr ∘ₗ A) (ε + δ) := by
  intro U
  have h_split : hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2 = hilbertSchmidtNorm
    ((pr ∘ₗ A) ∘ₗ orthoProj U) ^ 2 +
      hilbertSchmidtNorm (((1 - pr) ∘ₗ A) ∘ₗ orthoProj U) ^ 2 := by
    simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), ← sum_add_distrib,
      comp_apply]
    exact sum_congr rfl fun i _ ↦ norm_sq_eq_add_of_isSymmetricProjection hpr _
  have h_cut : hilbertSchmidtNorm (((1 - pr) ∘ₗ A) ∘ₗ orthoProj U) ^ 2 ≤ hilbertSchmidtNorm
    ((1 - pr) ∘ₗ A) ^ 2 :=
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_comp_orthoProj_le _ U) 2
  linarith [hA U]

variable {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T}

lemma adjoint_rep_of_unitary (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ := by
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← hρ s, ρ.self_inv_apply]

/-- Let `ρ` be a unitary representation of `Γ` on `T`. The vector `hilbertSchmidtVector X` lists the
values of a map `X` on an orthonormal basis, so `⟪hilbertSchmidtVector X, hilbertSchmidtVector Y⟫`
is the Hilbert–Schmidt inner product `tr (X* Y)`. This product of `s B B* s⁻¹` and `t B B* t⁻¹` is
the squared Hilbert–Schmidt norm of `B* s⁻¹ t B`. So `s ↦ ‖B* s B‖²` has positive type in this
norm. -/
lemma inner_hilbertSchmidtVector_translate (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      (hilbertSchmidtNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) := by
  set X : S →ₗ[ℂ] T := ρ s ∘ₗ B with hX
  set Y : S →ₗ[ℂ] T := ρ t ∘ₗ B with hY
  have h_factor : B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B = X.adjoint ∘ₗ Y := by
    simp [hX, hY, adjoint_comp, adjoint_rep_of_unitary hρ, End.mul_eq_comp, comp_assoc]
  rw [h_factor, hilbertSchmidtNorm_sq_eq_trace, inner_hilbertSchmidtVector]
  calc trace ℂ T ((X ∘ₗ X.adjoint).adjoint ∘ₗ Y ∘ₗ Y.adjoint)
      = trace ℂ T (((X ∘ₗ X.adjoint) ∘ₗ Y) ∘ₗ Y.adjoint) := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc _ Y]
    _ = trace ℂ S (Y.adjoint ∘ₗ (X ∘ₗ X.adjoint) ∘ₗ Y) := trace_comp_comm' _ _
    _ = trace ℂ S ((X.adjoint ∘ₗ Y).adjoint ∘ₗ X.adjoint ∘ₗ Y) := by
        simp only [adjoint_comp, adjoint_adjoint, comp_assoc]

/-- Cauchy–Schwarz for the projection onto `W` and the sum of the operators `s B B* s⁻¹`, where
`s` runs through a finite group that acts unitarily: the sum of the squared Hilbert–Schmidt norms
`‖pr_W s B‖²` has square at most `dim W` times the order of the group times the sum of
`‖B* s B‖²`. -/
lemma sq_sum_hilbertSchmidtNorm_orthoProj_comp_le [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (B : S →ₗ[ℂ] T) (W : Submodule ℂ T) :
    (∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2) ^ 2 ≤
      finrank ℂ W * (Fintype.card Γ * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) := by
  set sumBB : PiLp 2 fun _ : Fin (finrank ℂ T) ↦ T :=
    ∑ s : Γ, hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)
  have h_norm : ‖sumBB‖ ^ 2 = Fintype.card Γ * ∑ s,
    hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_sum_eq_card_mul
      (fun s ↦ ((hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 : ℝ) : ℂ))
        (inner_hilbertSchmidtVector_translate hρ B),
      ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
    exact ofReal_re _
  have h_inner : ∑ s, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 =
      re ⟪hilbertSchmidtVector (orthoProj W), sumBB⟫_ℂ := by
    simp only [sumBB, hilbertSchmidtNorm_orthoProj_comp_sq, inner_sum, re_sum]
  have h_cs : re ⟪hilbertSchmidtVector (orthoProj W),
    sumBB⟫_ℂ ≤ hilbertSchmidtNorm (orthoProj W) * ‖sumBB‖ :=
    (re_le_norm _).trans (norm_inner_le_norm _ _)
  calc (∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2) ^ 2
      ≤ (hilbertSchmidtNorm (orthoProj W) * ‖sumBB‖) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) (h_inner.trans_le h_cs) 2
    _ = finrank ℂ W * (Fintype.card Γ * ∑ s : Γ,
      hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) := by
        rw [mul_pow, hilbertSchmidtNorm_orthoProj_sq, h_norm]

/-- **One translate.** Let a finite group `Γ` act unitarily on `T` by `ρ`, and let `pr₀` be the
orthogonal projection onto a stable subspace `T₀`, so that `pr₀ s = s pr₀`. Suppose that `pr₀ B` is
almost an isometry in mean square with the error `ε`, and that `dim T₀` times the mean of
`‖B* s B‖²` is at most `(1 + ε) (dim S)²`. Then the maps `pr₀ s B` spread (`IsSpread`): for every
subspace `W` of `T₀`, of dimension `α dim T₀`, the preimage of `W` under some `pr₀ s B` has
dimension at most `(1 + α + 3 ε) / 2 · dim S`. -/
theorem isSpread_of_second_moment [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    IsSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3 / 2 * ε) := by
  -- Cauchy–Schwarz bounds the mean of `‖pr_W s B‖²`, so for some `s` this squared norm is within
  -- that bound. For this `s` the near isometry, applied to the preimage of `W`, bounds the
  -- dimension of that preimage. Here `W₀` is `W` inside `T₀`, and `α = dim W / dim T₀`.
  intro W₀ α
  set W : Submodule ℂ T := W₀.map (range pr₀).subtype
  have hα : 0 ≤ α := by positivity
  have h_dim : (finrank ℂ W : ℝ) = α * finrank ℂ (range pr₀) := by
    rw [Submodule.finrank_map_subtype_eq]
    have h_zero (h : (finrank ℂ (range pr₀) : ℝ) = 0) : (finrank ℂ W₀ : ℝ) = 0 :=
      mod_cast Nat.eq_zero_of_le_zero (W₀.finrank_le.trans_eq (mod_cast h))
    exact (div_mul_cancel_of_imp h_zero).symm
  set moment : ℝ := ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2
  have h_mean : ∑ s, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((α + 1 + ε) / 2 * finrank ℂ S) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (∑ s, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2) ^ 2
        ≤ finrank ℂ W * (Fintype.card Γ * moment) :=
          sq_sum_hilbertSchmidtNorm_orthoProj_comp_le hρ B W
      _ = α * Fintype.card Γ * (finrank ℂ (range pr₀) * moment) := by
          rw [h_dim]
          ring
      _ ≤ α * Fintype.card Γ * (Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) := by gcongr
      _ = α * (1 + ε) * (Fintype.card Γ * finrank ℂ S) ^ 2 := by ring
      _ ≤ ((α + 1 + ε) / 2) ^ 2 * (Fintype.card Γ * finrank ℂ S) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (α - (1 + ε))]
      _ = (Fintype.card Γ * ((α + 1 + ε) / 2 * finrank ℂ S)) ^ 2 := by ring
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤ (α + 1 + ε) / 2 * finrank ℂ S :=
    exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
  refine ⟨s, ?_⟩
  set W' : Submodule ℂ S := W₀.comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
  -- On the preimage `W'` of `W` the maps `s pr₀ B` and `pr_W s B` agree.
  have h_agree (x : S) (hx : x ∈ W') : ρ s (pr₀ (B x)) = orthoProj W (ρ s (B x)) := by
    have h_mem : pr₀ (ρ s (B x)) ∈ W :=
      Submodule.mem_map_of_mem (f := (range pr₀).subtype) hx
    have h_orth (w : T) (hw : w ∈ W) : ⟪ρ s (B x) - pr₀ (ρ s (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ : w ∈ range pr₀ := Submodule.map_subtype_le _ W₀ hw
      simp [← hpr₀.isSymmetric _ y, ← End.mul_apply pr₀ pr₀, hpr₀.isIdempotentElem.eq]
    rw [← End.mul_apply, ← (h_comm s).eq, End.mul_apply]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h_mem h_orth).symm
  have h_preimage : hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ≤ hilbertSchmidtNorm
    (orthoProj W ∘ₗ ρ s ∘ₗ B) := by
    refine (hilbertSchmidtNorm_le_of_norm_le fun x ↦ ?_).trans
      (hilbertSchmidtNorm_comp_orthoProj_le _ W')
    have h_isometry (y : T) : ‖ρ s y‖ = ‖y‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
    calc ‖pr₀ (B (orthoProj W' x))‖
        = ‖ρ s (pr₀ (B (orthoProj W' x)))‖ := (h_isometry _).symm
      _ ≤ ‖orthoProj W (ρ s (B (orthoProj W' x)))‖ := by
          rw [h_agree (orthoProj W' x) (W'.starProjection_apply_mem x)]
  have h_near : finrank ℂ W' - ε * finrank ℂ S ≤ hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ^
    2 :=
    h_isom W'
  linarith [pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h_preimage 2]

end HilbertSchmidt

section FewTranslates

open Submodule Real

variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- The image of `A` adds `dim V - dim A⁻¹ F` dimensions to `F`. -/
lemma finrank_sup_range_add_finrank_comap (A : V →ₗ[ℂ] W) (F : Submodule ℂ W) :
    finrank ℂ ↥(F ⊔ range A) + finrank ℂ (F.comap A) = finrank ℂ F + finrank ℂ V := by
  have h_comap : finrank ℂ ↥(F ⊓ range A) + finrank ℂ (ker A) = finrank ℂ (F.comap A) := by
    rw [← (A.domRestrict (F.comap A)).finrank_range_add_finrank_ker, range_domRestrict,
      map_comap_eq, inf_comm, ker_domRestrict,
      (comapSubtypeEquivOfLe (ker_le_comap A : ker A ≤ F.comap A)).finrank_eq]
  have h_sup := finrank_sup_add_finrank_inf_eq F (range A)
  linarith [A.finrank_range_add_finrank_ker]

variable {B : Θ → V →ₗ[ℂ] W} {ε : ℝ}

/-- One step of the greedy choice. Let `W` be nonzero and suppose that the maps `B s` spread with
the error `3 ε / 2`. If `F` misses more than a share `16 ε` of the dimensions of `W`, then adding
some image `range (B s)` to `F` multiplies the codimension by at most `1 - 2 dim V / (5 dim W)`. -/
lemma IsSpread.exists_codim_le (h_spread : IsSpread B (3 / 2 * ε)) (F : Submodule ℂ W)
    (hW : 0 < finrank ℂ W) (hF : 16 * ε * finrank ℂ W < (finrank ℂ W - finrank ℂ F : ℝ)) :
    ∃ s : Θ, (finrank ℂ W - finrank ℂ ↥(F ⊔ range (B s)) : ℝ) ≤
      (1 - 2 * finrank ℂ V / (5 * finrank ℂ W)) * (finrank ℂ W - finrank ℂ F) := by
  obtain ⟨s, hs⟩ := h_spread F
  refine ⟨s, ?_⟩
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  set α : ℝ := finrank ℂ F / finrank ℂ W
  have hα : (finrank ℂ F : ℝ) = α * finrank ℂ W := (div_mul_cancel₀ _ hW'.ne').symm
  have hα_le : α ≤ 1 := (div_le_one hW').2 (by exact_mod_cast F.finrank_le)
  have h_share : 16 * ε < 1 - α := lt_of_mul_lt_mul_right (by linarith) hW'.le
  have h_added : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + finrank ℂ (F.comap (B s)) =
      finrank ℂ F + finrank ℂ V := by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) F
  -- The image adds at least `(1/2 - 3/32) (1 - α) dim V ≥ (2/5) (1 - α) dim V` dimensions.
  have h_gain : ((1 + α) / 2 + 3 / 2 * ε) * finrank ℂ V ≤ (1 - 2 / 5 * (1 - α)) * finrank ℂ V := by
    gcongr
    linarith
  have h_factor : (1 - 2 * finrank ℂ V / (5 * finrank ℂ W)) * (finrank ℂ W - finrank ℂ F : ℝ) =
      finrank ℂ W - finrank ℂ F - 2 / 5 * (1 - α) * finrank ℂ V := by
    rw [hα]
    field
  rw [h_factor]
  linarith

/-- The greedy choice after `l` steps. Let `W` be nonzero and let the maps `B s : V → W` spread with
the error `3 ε / 2`. Then the span of the images of at most `l` of them misses at most a share
`max (16 ε) (exp (-l rate))` of the dimensions of `W`, where `rate = 2 dim V / (5 dim W)`: each step
removes at least that share of what is missing. -/
lemma IsSpread.exists_codim_le_max (h_spread : IsSpread B (3 / 2 * ε)) (hW : 0 < finrank ℂ W)
    (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧ (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
      max (16 * ε) (exp (-(l * (2 * finrank ℂ V / (5 * finrank ℂ W))))) * finrank ℂ W := by
  classical
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  set rate : ℝ := 2 * finrank ℂ V / (5 * finrank ℂ W)
  let codim (t : Finset Θ) : ℝ := finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s))
  change ∃ t : Finset Θ, #t ≤ l ∧ codim t ≤ max (16 * ε) (exp (-(l * rate))) * finrank ℂ W
  induction l with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    calc codim ∅ ≤ finrank ℂ W := sub_le_self _ (Nat.cast_nonneg _)
      _ ≤ max (16 * ε) (exp (-((0 : ℕ) * rate))) * finrank ℂ W :=
          le_mul_of_one_le_left hW'.le (le_max_of_le_right (by simp))
  | succ l ih =>
    obtain ⟨t, h_card, h_codim⟩ := ih
    obtain h_done | h_more := le_or_gt (codim t) (16 * ε * finrank ℂ W)
    · exact ⟨t, h_card.trans l.le_succ,
        h_done.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW'.le)⟩
    obtain ⟨s, h_step⟩ := h_spread.exists_codim_le _ hW h_more
    have h_exp : codim t ≤ exp (-(l * rate)) * finrank ℂ W := by
      rw [max_mul_of_nonneg _ _ hW'.le, le_max_iff] at h_codim
      exact h_codim.resolve_left h_more.not_ge
    refine ⟨insert s t, (card_insert_le s t).trans (by omega), ?_⟩
    have h_insert : ⨆ i ∈ insert s t, range (B i) = (⨆ i ∈ t, range (B i)) ⊔ range (B s) := by
      rw [Finset.iSup_insert, sup_comm]
    calc codim (insert s t)
        ≤ (1 - rate) * codim t := by rwa [← h_insert] at h_step
      _ ≤ exp (-rate) * (exp (-(l * rate)) * finrank ℂ W) := by
          gcongr
          · exact sub_nonneg.2 (by exact_mod_cast Submodule.finrank_le _)
          · exact one_sub_le_exp_neg rate
      _ = exp (-((l + 1 : ℕ) * rate)) * finrank ℂ W := by
          rw [← mul_assoc, ← exp_add]
          push_cast
          ring_nf
      _ ≤ max (16 * ε) (exp (-((l + 1 : ℕ) * rate))) * finrank ℂ W :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hW'.le

/-- **Few maps span almost everything.** Let `V` and `W` be nonzero finite-dimensional spaces, let
`0 < ε < 1 / 16`, and let the maps `B s : V → W` spread with the error `3 ε / 2`. Then the images of
at most `(5/2) (1 + log (1 / (16 ε))) dim W / dim V` of them span a subspace of dimension at least
`(1 - 16 ε) dim W`. -/
theorem IsSpread.exists_few_le_finrank_iSup_range [Nontrivial V] (h_spread : IsSpread B (3 / 2 * ε))
    (hW : 0 < finrank ℂ W) (hε : 0 < ε) (hε_lt : ε < 1 / 16) :
    ∃ t : Finset Θ,
      #t * finrank ℂ V ≤ 5 / 2 * (1 + log (16 * ε)⁻¹) * finrank ℂ W ∧
      (1 - 16 * ε) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  -- Choose the maps greedily. While more than a share `16 ε` is missing, each step multiplies the
  -- missing share by at most `1 - rate ≤ exp (-rate)`; about `log (1 / (16 ε)) / rate` steps do.
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  have hV : (0 : ℝ) < finrank ℂ V := by exact_mod_cast finrank_pos
  set rate : ℝ := 2 * finrank ℂ V / (5 * finrank ℂ W) with h_rate
  have h_rate_pos : 0 < rate := by positivity
  -- The first step shows `rate ≤ 1`.
  have h_rate_le : rate ≤ 1 := by
    have h_start : 16 * ε * finrank ℂ W < finrank ℂ W - finrank ℂ (⊥ : Submodule ℂ W) := by
      simpa using mul_lt_of_lt_one_left hW' (by linarith : 16 * ε < 1)
    obtain ⟨s, h_step⟩ := h_spread.exists_codim_le ⊥ hW h_start
    have h_codim_nonneg : (0 : ℝ) ≤ finrank ℂ W - finrank ℂ ↥(⊥ ⊔ range (B s)) :=
      sub_nonneg.2 (by exact_mod_cast Submodule.finrank_le _)
    have h_nonneg : 0 ≤ (1 - rate) * finrank ℂ W := by simpa using h_codim_nonneg.trans h_step
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h_nonneg hW')
  -- Stop at the least `l` with `l rate ≥ log (1 / (16 ε))`; then `l rate ≤ 1 + log (1 / (16 ε))`.
  have h_log : 0 ≤ log (16 * ε)⁻¹ :=
    log_nonneg ((one_le_inv₀ (by positivity)).2 (by linarith))
  set l : ℕ := ⌈log (16 * ε)⁻¹ / rate⌉₊
  have hl_ge : log (16 * ε)⁻¹ ≤ l * rate := (div_le_iff₀ h_rate_pos).1 (Nat.le_ceil _)
  have hl_le : l * rate ≤ 1 + log (16 * ε)⁻¹ :=
    calc l * rate ≤ (log (16 * ε)⁻¹ / rate + 1) * rate := by
          gcongr
          exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = rate + log (16 * ε)⁻¹ := by field
      _ ≤ 1 + log (16 * ε)⁻¹ := by gcongr
  obtain ⟨t, h_card, h_codim⟩ : ∃ t : Finset Θ, #t ≤ l ∧
      (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
        max (16 * ε) (exp (-(l * rate))) * finrank ℂ W := h_spread.exists_codim_le_max hW l
  have h_exp : exp (-(l * rate)) ≤ 16 * ε := by
    rwa [← le_log_iff_exp_le (by positivity), _root_.neg_le, ← log_inv]
  rw [max_eq_left h_exp] at h_codim
  refine ⟨t, ?_, by linarith⟩
  calc (#t * finrank ℂ V : ℝ) ≤ l * finrank ℂ V := by gcongr
    _ = 5 / 2 * (l * rate) * finrank ℂ W := by rw [h_rate]; field
    _ ≤ 5 / 2 * (1 + log (16 * ε)⁻¹) * finrank ℂ W := by gcongr

/-- The images of a subspace `C` under `#t` maps span at most `#t dim C` dimensions. -/
lemma finrank_biSup_map_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (C : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, C.map (B s)) ≤ #t * finrank ℂ C := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert s t hs ih =>
    rw [t.iSup_insert, card_insert_of_notMem hs]
    calc finrank ℂ ↥(C.map (B s) ⊔ ⨆ s ∈ t, C.map (B s))
        ≤ finrank ℂ (C.map (B s)) + finrank ℂ ↥(⨆ s ∈ t, C.map (B s)) :=
          finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank ℂ C + #t * finrank ℂ C := add_le_add (finrank_map_le (B s) C) ih
      _ = (#t + 1) * finrank ℂ C := by ring

/-- Restricting finitely many maps to a subspace `U` lowers the dimension of the span of their
images by at most the codimension of `U` for each map. -/
lemma finrank_biSup_range_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (U : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, (B s).range) ≤
      finrank ℂ ↥(⨆ s ∈ t, U.map (B s)) + #t * (finrank ℂ V - finrank ℂ U : ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℂ V, IsCompl U C := U.exists_isCompl
  have h_dim : (finrank ℂ V - finrank ℂ U : ℝ) = finrank ℂ C := by
    rw [← finrank_add_eq_of_isCompl hC, Nat.cast_add, add_sub_cancel_left]
  have h_split : ⨆ s ∈ t, (B s).range = (⨆ s ∈ t, U.map (B s)) ⊔ ⨆ s ∈ t, C.map (B s) := by
    simp only [← iSup_sup_eq, ← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  rw [h_dim, h_split]
  exact_mod_cast (finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add_right (finrank_biSup_map_le B t C) _)

end FewTranslates

end New

end GrhPort2
