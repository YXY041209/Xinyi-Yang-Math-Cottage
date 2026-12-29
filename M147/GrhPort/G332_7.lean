module

public import Lib.General.Geometry.SerreTheorem
public import GrhPort.G324_8
public import GrhPort.G313_7
public import Lib.GLn.SchurModule.SchurOrthogonality
public import Lib.General.LinearAlgebra.Eigenvalues
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import GrhPort.G288_8
public import Lib.Shimura.HeckeTower.Model
public import Lib.Shimura.Transfer.MarkedPairs
public import GrhPort.G222_8
public import Lib.GLn.SchurModule.SchurNorm
public import GrhPort.G213_6

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Shimura.ThetaModuli.FamilyFromPoints
section GrhPort0

/-!
# Linear systems and theta families from dense complex points carrying theta tori

This file builds objects from their values at a dense family of complex points. A linear system is a
line bundle whose transition functions are the ratios `s j / s i`, that is, a map to projective
space. `New.Variety.ThetaNull.exists_isLinearSystem` extends coordinates given at a dense family `ξ`
of complex points of a reduced scheme (`New.IsSeparatingFamily`) to a linear system. It needs a
linear system `M` with homogeneous coordinates `m a` at each `ξ a`. It also needs each of `w`, `m`
to be locally a regular function times sums of the other. The result has the Picard class of `M`.
The second part builds a family of theta-embedded abelian schemes `New.ThetaFamily D` over a base
`S` from complex points `η k` of `S` that carry theta tori `x k`. The scheme `A` is the closure of
the theta points. The group law, the action and all identities extend from these points by density,
using Riemann's relation for theta functions.

## Main definitions and results

* `New.exists_isAbelianScheme`: group and module axioms pass from dense families of vector spaces to
  `A`.
* `New.Variety.exists_maps_of_riemann_relation`: the extension step along Riemann's relation.
* `New.Variety.exists_add_and_intAction`: the addition and the action of `𝓞 E` extend to `A`.
* `New.Variety.exists_isThetaStructure`: the theta law on base changes to local rings.
* `New.Variety.exists_thetaFamily_of_points`: the family exists, modelled on `x i` at each `η i`.
  The remaining lemmas of the second part are steps of its proof.

Notions from other files:
* `New.LineBundle.IsHomogeneousCoords`: a vector `v` gives homogeneous coordinates of a point `t`
  for a line bundle: `v j` is a unit exactly when `t` lands in chart `j`, and there the transitions
  from chart `j` are the ratios `v k / v j`.
* `New.LineBundle.IsLinearSystem`: a line bundle whose transitions are regular on their charts,
  vanish off them, and are homogeneous coordinates of every point of the chart.
* `New.PointFn.IsRegularOn`: a function `f` is regular on an open `U`: at points `t : Spec A → X`
  that land in `U`, its value commutes with all ring maps `φ : A → B`.
* `New.Variety.AllSpecializeTo S Q`: every point of `S` specialises to the image of a point over an
  algebraically closed field with the property `Q`.
* `New.ThetaTori.ThetaTorus.IsRiemannTuple`: coefficient tuples for Riemann's relation.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

/-! ## Linear systems from coordinates at dense points -/

section LinearSystemExtension

open AlgebraicGeometry New PointFn LineBundle Finset CategoryTheory

/-- The family `w` is a local combination of the family `m`: for every index `j` and every point
`s` of `Z` there are an open `U` containing `s`, indices `e : Q → J` and a function `c` regular
on `U` such that `w a j = c (ξ a) * ∑ q, m a (e q)` at every complex point `ξ a` that lands in `U`.
Here `w a` and `m a` are vectors of complex coordinates attached to the point `ξ a`. -/
def New.Variety.ThetaNull.IsLocalCombination {Z : Scheme} {J X : Type} (Q : Type*) [Fintype Q]
    (ξ : X → (Spec (CommRingCat.of ℂ) ⟶ Z)) (w m : X → J → ℂ) : Prop :=
  ∀ (j : J) (s : Z), ∃ U : Z.Opens, s ∈ U ∧ ∃ (e : Q → J) (c : PointFn Z), IsRegularOn c U ∧
    ∀ a : X, LandsIn (ξ a) U → c (CommRingCat.of ℂ) (ξ a) * ∑ q : Q, m a (e q) = w a j

/-- Let the points `ξ a` separate `Z`, with homogeneous coordinates `m a` for the linear system
`M`. If each of the families `w` and `m` is a local combination of the other, then the `w a` are
homogeneous coordinates of the `ξ a` for a linear system `N` in the class of `M`. -/
lemma New.Variety.ThetaNull.exists_isLinearSystem {Z : Scheme} {J X : Type} {Q : Type*}
    [Fintype J] [Fintype Q] {M : LineBundle Z J} {ξ : X → (Spec (CommRingCat.of ℂ) ⟶ Z)}
    {m w : X → J → ℂ} (hξ : IsSeparatingFamily ξ) (hM : M.IsLinearSystem)
    (hm : ∀ a : X, M.IsHomogeneousCoords (ξ a) (m a))
    (h_wm : IsLocalCombination Q ξ w m) (h_mw : IsLocalCombination Q ξ m w) :
    ∃ N : LineBundle Z J,
      N.IsLinearSystem ∧ (∀ a : X, N.IsHomogeneousCoords (ξ a) (w a)) ∧
        N.picClass = M.picClass := by
  -- Each `w · j` defines a section `σ j` of `M` on a finer cover. By `h_mw` these sections have
  -- no common zero, so they are the coordinates of a map `f` to projective space, and the
  -- pull-back of the hyperplane bundle along `f` is the required linear system.
  choose U hU e c hc h_sum using h_wm
  have h_cover (j : J) : ⨆ s : Z, U j s = ⊤ := top_unique fun s _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hU j s⟩
  -- `L` is `M` on the cover by the sets `M.opens k ⊓ ⨅ j, U j (s j)`.
  let L : LineBundle Z (J × (J → Z)) := M.mul (pi (fun j : J ↦ mk (U j) 1 (h_cover j)) ∅)
  have L_opens {A : CommRingCat} {t : Spec A ⟶ Z} (k : J × (J → Z)) :
      LandsIn t (L.opens k) ↔ LandsIn t (M.opens k.fst) ∧ ∀ j : J, LandsIn t (U j (k.snd j)) := by
    simp [L, landsIn_iInf]
  have L_transition (i k : J × (J → Z)) : L.transition i k = M.transition i.fst k.fst := by
    simp [L, LineBundle.mul]
  let σ (j : J) (k : J × (J → Z)) : PointFn Z :=
    c j (k.snd j) * ∑ q : Q, M.transition k.fst (e j (k.snd j) q)
  have σ_reg (j : J) (k : J × (J → Z)) : (σ j k).IsRegularOn (L.opens k) := by
    intro A B φ t ht
    obtain ⟨ht_M, ht_U⟩ := (L_opens k).mp ht
    have h_trans (l : J) :
        M.transition k.fst l B (Spec.map φ ≫ t) = φ (M.transition k.fst l A t) :=
      hM.isRegularOn_transition k.fst l φ t ht_M
    simp [σ, h_trans, hc j (k.snd j) φ t (ht_U j)]
  -- In the chart `k` the coordinate `m a k.fst` is nonzero and the transitions are ratios.
  have m_ne (k : J × (J → Z)) (a : X) (ha : LandsIn (ξ a) (L.opens k)) : m a k.fst ≠ 0 :=
    (((hm a).landsIn_iff_isUnit k.fst).mp ((L_opens k).mp ha).left).ne_zero
  have M_transition (k : J × (J → Z)) (l : J) (a : X) (ha : LandsIn (ξ a) (L.opens k)) :
      M.transition k.fst l (CommRingCat.of ℂ) (ξ a) = m a l / m a k.fst := by
    simpa [div_eq_mul_inv] using (hm a).transition_eq_mul_inverse (m_ne k a ha).isUnit l
  have σ_val (j : J) (k : J × (J → Z)) (a : X) (ha : LandsIn (ξ a) (L.opens k)) :
      σ j k (CommRingCat.of ℂ) (ξ a) = w a j / m a k.fst := by
    obtain ⟨-, ha_U⟩ := (L_opens k).mp ha
    simp [σ, M_transition k _ a ha, ← sum_div, ← mul_div_assoc, ← h_sum j _ a (ha_U j)]
  -- The local expressions `σ j k` are compatible because they are so at the points `ξ a`.
  have σ_section (j : J) : L.IsSection (σ j) := by
    refine ⟨σ_reg j, fun i k A t hi hk ↦ ?_⟩
    have h_agree (a : X) (ha : LandsIn (ξ a) (L.opens i ⊓ L.opens k)) :
        σ j i (CommRingCat.of ℂ) (ξ a) =
          (L.transition i k * σ j k) (CommRingCat.of ℂ) (ξ a) := by
      obtain ⟨ha_i, ha_k⟩ := landsIn_inf.mp ha
      simp [L_transition, M_transition, σ_val, m_ne, ha_i, ha_k, field]
    exact hξ.pointFn_ext ((σ_reg j i).mono inf_le_left)
      (((L.regular i k).mul (σ_reg j k)).mono (by simp)) h_agree A t (landsIn_inf.mpr ⟨hi, hk⟩)
  -- No common zero: near a point of `L.opens k`, the function `1` is a combination of the `σ j k`.
  have σ_ne (k : J × (J → Z)) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ Z)
      (ht : LandsIn t (L.opens k)) : ∃ j : J, σ j k (CommRingCat.of K) t ≠ 0 := by
    obtain ⟨V, hV, e', c', hc', h_sum'⟩ := h_mw k.fst (t (IsLocalRing.closedPoint K))
    have h_reg : (c' * ∑ q : Q, σ (e' q) k).IsRegularOn (L.opens k ⊓ V) := by
      intro A B φ u hu
      obtain ⟨hu_L, hu_V⟩ := landsIn_inf.mp hu
      simp [hc' φ u hu_V, σ_reg _ k φ u hu_L]
    -- At `ξ a` the combination is `(c' * ∑ q, w a (e' q)) / m a k.fst`, and `h_sum'` says that the
    -- numerator is `m a k.fst`.
    have h_agree (a : X) (ha : LandsIn (ξ a) (L.opens k ⊓ V)) :
        (c' * ∑ q : Q, σ (e' q) k) (CommRingCat.of ℂ) (ξ a) = 1 := by
      obtain ⟨ha_L, ha_V⟩ := landsIn_inf.mp ha
      simpa [σ_val, ← sum_div, ← mul_div_assoc, m_ne, ha_L, div_eq_one_iff_eq] using h_sum' a ha_V
    have h_one : (c' * ∑ q : Q, σ (e' q) k) (CommRingCat.of K) t = 1 :=
      hξ.pointFn_ext (g := 1) h_reg (by simp [IsRegularOn]) h_agree _ t
        (landsIn_inf.mpr ⟨ht, landsIn_iff_mem.mpr hV⟩)
    by_contra! h_zero
    simp [h_zero] at h_one
  obtain ⟨f, h_class, h_coords⟩ :
      ∃ f : Z ⟶ ProjSpace J, L.picClass = ((ProjSpace.hyperplaneBundle J).pull f).picClass ∧
        ∀ (k : J × (J → Z)) (A : CommRingCat) (t : Spec A ⟶ Z), LandsIn t (L.opens k) →
          ((ProjSpace.hyperplaneBundle J).pull f).IsHomogeneousCoords t fun j : J ↦ σ j k A t :=
    L.exists_picClass_eq_pull_hyperplane (𝟙 Z) σ_section fun k K _ t ↦ σ_ne k K (t ≫ 𝟙 Z)
  refine ⟨_, ProjSpace.isLinearSystem_hyperplaneBundle.pull f, fun a ↦ ?_,
    by simpa [L] using h_class.symm⟩
  -- In a chart `k` containing `ξ a` the vector `w a / m a k.fst` gives coordinates; scale it by
  -- the unit `m a k.fst`.
  obtain ⟨k, hk⟩ := L.exists_landsIn (ξ a)
  have h_div : ((ProjSpace.hyperplaneBundle J).pull f).IsHomogeneousCoords (ξ a)
      fun j : J ↦ w a j / m a k.fst := by simpa only [σ_val _ k a hk] using h_coords k _ _ hk
  have h_scale : w a = m a k.fst • fun j : J ↦ w a j / m a k.fst :=
    funext fun j ↦ (mul_div_cancel₀ (w a j) (m_ne k a hk)).symm
  rw [h_scale]
  exact h_div.smul (m_ne k a hk).isUnit

end LinearSystemExtension

/-!
## Theta families from dense complex points carrying theta tori

Smoothness and the group axioms by density, the level coordinates of a theta torus, padding tuples,
and the extension of the group law and of the theta structure from the points `η i` to `A`.
-/

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  ThetaObject Obj LineBundle PointFn AddObj Variety ThetaNull Scheme ThetaTori ThetaTorus PeriodMap
  Category Over Spec IsLocalRing

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

omit [Finite ι] in
/-- Homogeneous coordinates for a product of line bundles: if for each factor `l : K` the values
`θ k (w l)`, `k : ι`, are homogeneous coordinates of `t` for `M l`, then the products
`∏ l, θ (μ l) (w l)`, indexed by `μ : K → ι`, are homogeneous coordinates of `t` for the product
bundle `LineBundle.pi M`. Here `V` is any type. -/
lemma LineBundle.IsHomogeneousCoords.pi {K : Type} {X : Scheme} {t : Spec (CommRingCat.of ℂ) ⟶ X}
    {V : Sort*} [Fintype K] {M : K → LineBundle X ι} {θ : ι → V → ℂ} {w : K → V}
    (h : ∀ l : K, (M l).IsHomogeneousCoords t fun k : ι ↦ θ k (w l)) :
    (LineBundle.pi M).IsHomogeneousCoords t fun μ : K → ι ↦ ∏ l : K, θ (μ l) (w l) := by
  simp_all [IsHomogeneousCoords, landsIn_iInf, Finset.prod_ne_zero_iff, Finset.prod_mul_distrib]

open HasRingHomProperty MorphismProperty Hom in
omit [IsReduced S] in
/-- A flat proper commutative group scheme A over a locally noetherian S is smooth if every point of
S specialises to the image of a point over an algebraically closed field along which the fibre of A
is reduced. -/
lemma smooth_of_allSpecializeTo_isReduced {A : Over S} [AddObj A] [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ AlgebraicGeometry.IsReduced (Limits.pullback A.hom t)) :
    Smooth A.hom := by
  -- The smooth locus is open, so it suffices that every y specialises to a point x in it.
  let π : A.left ⟶ S := A.hom
  refine smoothLocus_eq_top_iff.mp (top_unique fun y _ ↦ ?_)
  obtain ⟨k, _, _, t, h_spec : π y ⤳ t (closedPoint k), h_red⟩ : ∃ (k : Type) (_ : Field k)
    (_ : IsAlgClosed k) (t : Spec (CommRingCat.of k) ⟶ S), π y ⤳ t (closedPoint k) ∧
    AlgebraicGeometry.IsReduced (Limits.pullback A.hom t) := h_reduced (π y)
  obtain ⟨x, hyx, hx⟩ : ∃ x : A.left, y ⤳ x ∧ π x = t (closedPoint k) :=
    π.isClosedMap.specializingMap h_spec
  refine hyx.mem_open π.smoothLocus.is_open' ?_
  -- The fibre along t is a reduced group over an algebraically closed field: its smooth locus is
  -- dense, hence non-empty, and translations spread smoothness to the whole group.
  have h_geom : Smooth (pullback.snd π t) := by
    have h_dense : Dense ((pullback.snd π t).smoothLocus : Set ↥(Limits.pullback π t)) :=
      (pullback.snd π t).dense_smoothLocus_of_perfectField
    -- The fibre is non-empty: it contains a point over `x`.
    have h_nonempty : Nonempty (pullback.snd π t).smoothLocus :=
      (h_dense.nonempty_iff.mpr (Pullback.exists_preimage_pullback x _ hx).nonempty).to_subtype
    refine (pullbackAddObj t).property_of_isOpenImmersion _ (Opens.ι _) h_nonempty ?_
    simp [π, ← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq]
  obtain ⟨U, hU, htU⟩ : ∃ V : S.Opens, IsAffineOpen V ∧ LandsIn t V := exists_isAffineOpen_landsIn t
  have hxU : π x ∈ U := by
    rw [hx]
    exact landsIn_iff_mem.mp htU
  obtain ⟨W, hW, hxW, hWU⟩ : ∃ W : A.left.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ π ⁻¹ᵁ U :=
    exists_isAffineOpen_mem_and_subset (π.mem_preimage.mpr hxU)
  -- Smoothness descends from k to the residue field of the image of t.
  have h_fibre : Smooth ((hW.fromSpec ≫ π).fiberToSpecResidueField (t (closedPoint k))) := by
    -- `id (closedPoint k)`: in this form the surjectivity instance below is found.
    refine of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (isPullback_fiberToSpecResidueField_of_isPullback
        (.paste_vert (.of_hasPullback ..) (.of_hasPullback _ t)) (id (closedPoint k))).flip ?_ ?_
    · and_intros <;> infer_instance
    · exact of_isPullback (.of_hasPullback ..) (comp_mem _ _ _ inferInstance h_geom)
  -- Fibre criterion: Γ(U) → Γ(W) is flat, finitely presented, and has a smooth fibre through x.
  let : Algebra Γ(S, U) Γ(A.left, W) := (π.appLE U W hWU).hom'.toAlgebra
  have : Module.Flat Γ(S, U) Γ(A.left, W) := π.flat_appLE hU hW hWU
  have : Algebra.FinitePresentation Γ(S, U) Γ(A.left, W) := π.finitePresentation_appLE hU hW hWU
  let 𝔮 : Ideal Γ(A.left, W) := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  let 𝔭 : Ideal Γ(S, U) := 𝔮.under Γ(S, U)
  suffices Algebra.FormallySmooth 𝔭.ResidueField (𝔭.Fiber Γ(A.left, W)) from
    (formallySmooth_stalkMap_iff U hU W hW hWU hxW).mpr (.of_formallySmooth_fiber 𝔭 𝔮)
  -- Restate the fibre through Spec Γ(W) → Spec Γ(U), at the prime under the prime of x.
  have h_point :
      hU.fromSpec (Spec.map (π.appLE U W hWU) (hW.primeIdealOf ⟨x, hxW⟩)) = t (closedPoint k) := by
    -- `erw`: `primeIdealOf` is a point of the prime spectrum, which is the carrier of
    -- `Spec Γ(A.left, W)` only after unfolding.
    erw [← Hom.comp_apply, hU.SpecMap_appLE_fromSpec _ hW, Hom.comp_apply, hW.fromSpec_primeIdealOf,
      hx]
  rw [← h_point, ← hU.SpecMap_appLE_fromSpec π hW hWU] at h_fibre
  -- The ring-theoretic fibre at that prime is isomorphic to it, so it is smooth.
  have h_alg_smooth : Algebra.Smooth 𝔭.ResidueField (𝔭.Fiber Γ(A.left, W)) :=
    RingHom.smooth_algebraMap.mp (Spec_iff.mp (of_isPullback
      (.paste_horiz (.of_horiz_isIso ⟨(fiberToSpecResidueFieldIso ..).inv.w⟩)
        (isPullback_fiberToSpecResidueField_of_isPullback (.of_horiz_isIso_mono ⟨id_comp _⟩)
          (Spec.map (π.appLE U W hWU) _))) h_fibre))
  exact h_alg_smooth.formallySmooth

/-- Group and module laws by density. Let `V` be a finite-dimensional complex space, `O` a
commutative ring and `S` reduced and locally noetherian with complex points `η i`, the finite
subfamily `η ∘ j` being dense. Let `A` be flat and proper over `S` with a reduced geometric fibre at
a specialisation of every point, and let maps `e i : V → A(η i)` be such that all points `e i z`
separate `A` and, for each `i`, the `e i v` separate the fibre of `A` over `η i`. If the addition,
the zero and the action `F i` of `O` on `V` extend to morphisms `m`, `o` and `f c` of `A`, then `A`
is an abelian scheme with an `O`-module structure, each `e i` is additive, and
`c • e i z = e i (F i c z)`. -/
lemma exists_isAbelianScheme (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i)) {O : Type}
    [CommRing O] {A : Over S} {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_sep : ∀ i : κ, IsSeparatingFamily fun v : V ↦ (lift (e i v) (𝟙 (Over.mk (η i)))).left)
    (h_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left) [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t))
    {f : O → (A ⟶ A)} {F : κ → O →+* V →L[ℂ] V}
    (hf : ∀ (d : O) (i : κ) (z : V), e i z ≫ f d = e i (F i d z))
    (m : A ⊗ A ⟶ A) (o : 𝟙_ (Over S) ⟶ A)
    (hm : ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ m)
    (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    ∃ (_ : IsAbelianScheme A) (_ : ModuleObj O A) (ε : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)),
      (e = fun (i : κ) (z : V) ↦ ε i z) ∧ ∀ (c : O) (i : κ) (z : V), c • e i z = e i (F i c z) := by
  -- Every axiom is an equality of morphisms out of A, A ⊗ A or A ⊗ A ⊗ A. The points e, their
  -- pairs and their triples separate these schemes, so each axiom reduces to the same law in V.
  -- `IsSeparatingFamily` is the conjunction of reducedness and density.
  have h_red : IsReduced A.left := And.left h_sep
  have h_pairs : IsSeparatingFamily fun z : (κ × V) × V ↦
      (lift (e z.1.1 z.2) (e z.1.1 z.1.2)).left :=
    h_sep.prod (y := fun s : κ × V ↦ e s.1 s.2) (e := fun s : κ × V ↦ e s.1) hη h_red
      fun s : κ × V ↦ (he_sep s.1).right
  have h_flat : Flat (A ⊗ A).hom := Flat.comp (pullback.fst ..) _
  have h_triples : IsSeparatingFamily fun z : ((κ × V) × V) × V ↦
      (lift (e z.1.1.1 z.2) (lift (e z.1.1.1 z.1.2) (e z.1.1.1 z.1.1.2))).left :=
    h_pairs.prod (y := fun s : (κ × V) × V ↦ lift (e s.1.1 s.2) (e s.1.1 s.1.2))
      (e := fun s : (κ × V) × V ↦ e s.1.1) hη h_red fun s : (κ × V) × V ↦ (he_sep s.1.1).right
  have h_left : (λ_ A).inv = lift (toUnit A) (𝟙 A) := by aesop
  have h_right : (ρ_ A).inv = lift (𝟙 A) (toUnit A) := by aesop
  let _ : AddGrpObj A :=
    { zero := o
      add := m
      neg := f (-1)
      zero_add := (λ_ A).inv_comp_eq_id.1 (h_sep.hom_ext (by simp [← hm, ho, ← assoc, h_left]))
      add_zero := (ρ_ A).inv_comp_eq_id.1 (h_sep.hom_ext (by simp [← hm, ho, ← assoc, h_right]))
      add_assoc :=
        (α_ A A A).inv_comp_eq.1 (h_triples.hom_ext (by simp [← hm, ← assoc, add_assoc]))
      left_neg := h_sep.hom_ext (by simp [← hm, ho, hf, ← assoc])
      right_neg := h_sep.hom_ext (by simp [← hm, ho, hf, ← assoc]) }
  let _ : AddObj A :=
    { add_comm := h_pairs.hom_ext (by simp +zetaDelta [← hm, ← assoc, AddMonObj.add, add_comm]) }
  have h_add (T : Over S) (x y : T ⟶ A) : x + y = lift x y ≫ m := rfl
  -- The endomorphisms f c are additive and depend on c as a ring action.
  have hf_hom (c : O) : IsAdditive (f c) :=
    isAdditive_of_universal (h_pairs.hom_ext (by simp [h_add, ← hm, hf, ← assoc]))
  have hf_add (c d : O) : f (c + d) = f c + f d :=
    h_sep.hom_ext (by simp [h_add, ← hm, hf, ← assoc])
  have hf_mul (c d : O) : f (c * d) = f d ≫ f c := h_sep.hom_ext (by simp [hf, ← assoc])
  have hf_one : f 1 = 𝟙 A := h_sep.hom_ext (by simp [hf])
  let module (T : Over S) : Module O (T ⟶ A) :=
    letI : SMul O (T ⟶ A) := ⟨fun c x ↦ x ≫ f c⟩
    Module.ofMinimalAxioms (fun c x y ↦ add_comp x y (f c))
      (fun c d x ↦ (x ≫= hf_add c d).trans (comp_add ..)) (fun c d x ↦ x ≫= hf_mul c d)
      fun x ↦ x ≫= hf_one
  let moduleObj : ModuleObj O A := { comp_smul _ _ _ := (assoc ..).symm }
  -- Multiplication by N ≠ 0 is f N. It sends e i (N⁻¹ • z) to e i z, so its closed image is dense.
  have h_onto (N : ℕ) (hN : N ≠ 0) : Surjective (N • 𝟙 A).left := by
    rw [← N.cast_smul_eq_nsmul O (𝟙 A)]
    have h_dense : IsDenseFamily fun s : κ × V ↦ (e s.1 s.2).left := And.right h_sep
    refine h_dense.surjective _ (fun z : κ × V ↦ (e z.1 ((N⁻¹ : ℂ) • z.2)).left) fun z ↦ ?_
    have h_comp_left :
        (e z.1 ((N⁻¹ : ℂ) • z.2) ≫ f N).left = (e z.1 (F z.1 N ((N⁻¹ : ℂ) • z.2))).left :=
      congrArg CommaMorphism.left (hf N z.1 ((N⁻¹ : ℂ) • z.2))
    refine h_comp_left.trans ?_
    simp [← N.cast_smul_eq_nsmul ℂ, hN]
  exact ⟨{ toSmooth := smooth_of_allSpecializeTo_isReduced h_reduced, nsmul_surjective := h_onto },
    moduleObj, fun i ↦ .mk' (e i) (hm i), rfl, hf⟩

section LevelCoordinates

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

/-- The index `a` of the subgroup `D.dualTorsion` of level torsion does not vanish at the point `t`
of `S`: `c` gives a line bundle on `S` with charts indexed by `D.dualTorsion` for each level torsion
point, and for all `l k : D.dualTorsion` with `l + k = a` the point `t` lies in chart `k` of the
bundle `c l`. -/
def Variety.ThetaNull.IsNonvanishingIndex {S : Scheme}
    (c : D.levelTorsion → LineBundle S D.dualTorsion) (t : S) (a : D.dualTorsion) : Prop :=
  ∀ l k : D.dualTorsion, l + k = a → t ∈ (c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).opens k

/-- The fibre of the theta family `X` at the complex point `t` is modelled on the theta torus `x`:
it has a torus model (a uniformisation by `V` along `t` with theta coordinates) for the period map
of `x`, whose theta coordinates are the theta functions of `x`. -/
def ThetaFamily.IsModelledOn {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 E))}
    (X : ThetaFamily D S τ) (t : Spec (CommRingCat.of ℂ) ⟶ S) {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) : Prop :=
  ∃ m : TorusModel (X := X) t x.toPeriodMap, m.θ = fun z k ↦ x.thetaCoord k z

section Torus

variable {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)

/-- Let `t` be a complex point of `S` at which, for each level torsion point `ω`, the theta values
of `x` at the lift of `ω` are homogeneous coordinates for the line bundle `c ω`. Then at `t` the
bundles `c ω` cut out the set of all theta vectors of `x`: in every choice of charts through `t`,
the rank conditions `thetaRanks` on the transition values define that set (`IsCutOutAt`). -/
lemma ThetaTori.ThetaTorus.isCutOutAt_range_thetaCoord {S : Scheme}
    {t : Spec (CommRingCat.of ℂ) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (hx : ∀ ω : D.levelTorsion,
      (c ω).IsHomogeneousCoords t fun k : D.dualTorsion ↦ x.thetaCoord k (x.torsionLift ω)) :
    IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) c t
      (Set.range fun (z : V) (k : D.dualTorsion) ↦ x.thetaCoord k z) := by
  -- For the trivial valuation on ℂ every theta vector is its own reduction.
  have h_le (z : ℂ) : (1 : Valuation ℂ NNReal) z ≤ 1 := Valuation.one_apply_le_one z
  have h_aff (z : V) :
      IsIntegralCoords (fun k : D.dualTorsion ↦ x.thetaCoord k z)
        fun k : D.dualTorsion ↦ ⟨x.thetaCoord k z, h_le _⟩ :=
    -- Scale by `1`; a theta value at `z` that is nonzero has valuation `1`.
    ⟨1, by simpa [funext_iff] using x.thetaCoord_vector_ne_zero z⟩
  exact x.isCutOutAt_reduction (φ := algebraMap ..) (fun z ↦ ⟨⟨z, h_le z⟩, rfl⟩)
    x.hasGoodReduction_one h_aff
    (fun ω : D.levelTorsion ↦ h_aff (x.torsionLift ω)) hx

/-- Translation by the lift to `V` of `l ∈ D.dualTorsion` shifts the index `k` of a theta function
of `x` by `l`, up to an exponential factor, the multiplier of `x` and the value at `k` of the
bicharacter (the additive character of `D.dualTorsion` attached to the lift of `l`). -/
lemma ThetaTori.ThetaTorus.thetaCoord_add_torsionLift (l k : D.dualTorsion) (z : V) :
    x.thetaCoord k (z + x.torsionLift l) =
      (x.automorphyForm (x.torsionLift l) z + x.automorphyForm (x.torsionLift l) (x.torsionLift l) /
        2).exp *
        (x.multiplier (x.torsionLift l) * x.bicharacter
          (torsionLift_mem_latticeOver x.toPeriodMap l) k *
          x.thetaCoord (l + k) z) := by
  -- This is the Heisenberg law for the period point of the representative of `l`, at `z`.
  have h_lift : x.periodPoint (ratLift g (l : AdelicTorsion E D.Index)) = x.torsionLift l := rfl
  simpa [thetaShift_apply, ← eq_inv_mul_iff_mul_eq₀, h_lift, ← Complex.exp_neg] using
    congrFun (x.thetaShift_thetaCoord (frameTorsionClass_ratLift (l : AdelicTorsion E D.Index)) k) z

/-- For `s` in `D.dualTorsion` outside the Lagrangian subgroup, the square of the bicharacter of `s`
(an additive character of `D.dualTorsion`) sums to zero over the Lagrangian, as it is a non-trivial
character there. -/
lemma ThetaTori.ThetaTorus.sum_bicharacter_sq_eq_zero
    [Fintype (D.lagrangian.addSubgroupOf D.dualTorsion)] {s : D.dualTorsion}
    (hs : s ∉ D.lagrangian.addSubgroupOf D.dualTorsion) :
    ∑ l : D.lagrangian.addSubgroupOf D.dualTorsion,
      x.bicharacter (torsionLift_mem_latticeOver x.toPeriodMap s) l ^ 2 =
      0 := by
  -- The square, restricted to the Lagrangian, is a non-trivial additive character there.
  let ψ : AddChar (D.lagrangian.addSubgroupOf D.dualTorsion) ℂ :=
    (x.bicharacter (torsionLift_mem_latticeOver x.toPeriodMap s) ^ 2).compAddMonoidHom
      (D.lagrangian.addSubgroupOf D.dualTorsion).subtype
  have h_nontrivial : ψ ≠ 0 := fun h_trivial ↦
    hs (x.mem_lagrangian_of_bicharacter_sq s (DFunLike.congr_fun h_trivial))
  change ∑ l : D.lagrangian.addSubgroupOf D.dualTorsion, ψ l = 0
  exact ψ.sum_eq_zero_iff_ne_zero.mpr h_nontrivial

/-- Let `b` be an integer. There is a nonzero `Y : V` on which `𝓞 E` acts through `ρ`, that is,
through the embedding `Φ v₀`, such that the map `w ↦ x.intAction (star β - b) w - ρ (β - b) • w`
takes its values in the line through `Y`: it is `w ↦ ξ w • Y` for a linear form `ξ`. -/
lemma ThetaTori.ThetaTorus.exists_eigenline (b : ℤ) {ρ : 𝓞 E →+* ℂ}
    (hρ : ∀ d : 𝓞 E, ρ d = Φ v₀ d.val) :
    ∃ Y : V, Y ≠ 0 ∧ (∀ d : 𝓞 E, x.intAction d Y = ρ d • Y) ∧
      ∃ ξ : V →ₗ[ℂ] ℂ, ∀ w : V, x.intAction (star D.β - b) w - ρ (D.β - b) • w = ξ w • Y := by
  -- Coordinates `ε` in which `d : 𝓞 E` acts diagonally: by `Φ v₀ d` on the first axis, by its
  -- conjugate on the second, and by `Φ w d` at each other place `w`.
  obtain ⟨ε, hε⟩ := x.exists_std_equiv
  have h_std (d : 𝓞 E) (z : V) : ε (x.intAction d z) =
      ((Φ v₀ d.val * (ε z).fst.fst, star (Φ v₀ d.val) • (ε z).fst.snd),
        fun w ↦ Φ w.1 d.val • (ε z).snd w) := by
    -- `using!`: the last component comes out as `Pi.map` of the diagonal maps, which is the
    -- stated function only after unfolding.
    simpa using! LinearMap.congr_fun (hε d) (ε z)
  -- The line is the first coordinate axis; on the other coordinates `star β` acts by `Φ v₀ β`.
  refine ⟨ε.symm ((1, 0), 0), ?_, fun d ↦ ?_,
    Φ v₀ (star D.β.val - D.β) • .fst .. ∘ₗ .fst .. ∘ₗ ε.toLinearMap, fun w ↦ ?_⟩
  · simp [← ε.injective.eq_iff]
  · simp [hρ, ← ε.injective.eq_iff, h_std, map_smul, funext_iff]
  · simp +contextual [hρ, ← ε.injective.eq_iff, D.emb_beta_eq_of_ne, h_std, Prod.ext_iff, sub_mul,
      map_smul, funext_iff]

/-- Let `N` embed `A` in projective space over `S`, and let `e : V →+ A(t)` be an additive map to
the points of `A` over the complex point `t` whose coordinates for `N` are the theta vectors of `x`.
Then `e` vanishes on the period lattice of `x`. -/
lemma ThetaTori.ThetaTorus.map_eq_zero_of_mem_periodLattice {S : Scheme}
    {t : Spec (CommRingCat.of ℂ) ⟶ S} {A : Over S} [AddObj A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : V →+ (Over.mk t ⟶ A)}
    (he_coords : ∀ z : V, N.IsHomogeneousCoords (e z).left fun k : D.dualTorsion ↦ x.thetaCoord k z)
    {l : V} (hl : l ∈ x.periodLattice) : e l = 0 := by
  -- The coordinates at `0 + l` are those at `0` times the factor of automorphy at the period `l`,
  -- which is nonzero; so they are also coordinates of `e 0`.
  have h_zero : N.IsHomogeneousCoords (e 0).left fun k : D.dualTorsion ↦
    x.thetaCoord k (0 + l) := by
    rw [funext fun k ↦ (x.thetaCoord_mem_thetaSpace k).2 l hl 0]
    exact (he_coords 0).smul (by simp [x.isAppellHumbert_periodLattice.ne_zero hl])
  -- Both points lie over `t` and have the same coordinates, so they are equal.
  have h_left : (e (0 + l)).left = (e 0).left :=
    hN.eq_of_isHomogeneousCoords (by simp) (he_coords (0 + l)) h_zero (N.exists_landsIn _)
  simpa using OverMorphism.ext h_left

end Torus

/-- The padding tuple of `a` and `d` (two pairs `(1, 0)`, the pairs `(d, 1)` and `(1, - star d)`,
and the pairs `(a l, 0)`) is a Riemann tuple for `D` when
`star d * d + 3 + ∑ l, star (a l) * a l = D.paddedNorm`. -/
lemma isRiemannTuple_paddingTuple {a : Fin (D.paddedNorm - 3) → 𝓞 E} {d : 𝓞 E}
    (ha : star d * d + 3 + ∑ l : Fin (D.paddedNorm - 3), star (a l) * a l = D.paddedNorm) :
    IsRiemannTuple (paddingTuple a d) D := by
  -- Both sums run over two pairs `(1, 0)`, the pairs `(d, 1)` and `(1, - star d)`, and the
  -- pairs `(a l, 0)`: the first is `D.paddedNorm` by `ha`, and in the second `star d - star d`
  -- cancels.
  simp [IsRiemannTuple, ← ha, paddingTuple]
  ring

lemma isRiemannTuple_paddingTuple_one_zero :
    IsRiemannTuple (paddingTuple (1 : Fin (D.paddedNorm - 3) → 𝓞 E) 0) D :=
  isRiemannTuple_paddingTuple (by simp [D.three_le_paddedNorm])

/-- Let `A` over `S` be a commutative group scheme with an action of `𝓞 E`, and `c` a class in
`Pic A.left` satisfying Riemann's relation: for all `d` and `a : Fin (D.paddedNorm - 3) → 𝓞 E` with
`d̄ d + 3 + ∑ ā_l a_l = D.paddedNorm`, and all `T`-points `y`, `z`, the pull-backs satisfy
`c(d y + z) + c(y - d̄ z) + ∑ c(a_l y) + c(0) = c(z) + c(-d̄ z) + c(y) + (D.paddedNorm - 3) c(y)`.
Then `c` satisfies the class laws `D.HasClassLaws`: (a) the parallelogram law;
(b) `⟨β x, y⟩ = ⟨x, (1 - β) y⟩` for the pairing `Pic.pairing`, where `β` is the integer of `D` with
`star β = 1 - β`; and (c) the pull-back of `c` along `y` is `⟨β y, y⟩` plus its pull-back along
`0`. -/
lemma PEL.hasClassLaws_of_riemann_relation {S : Scheme} {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {c : Pic A.left}
    (h_riemann : ∀ (a : Fin (D.paddedNorm - 3) → 𝓞 E) (d : 𝓞 E),
      star d * d + 3 + ∑ l : Fin (D.paddedNorm - 3),
        star (a l) * a l = D.paddedNorm → ∀ (T : Over S) (y z : T ⟶ A),
        c.atPoint (d • y + z) + c.atPoint (y - star d • z) +
          ∑ l : Fin (D.paddedNorm - 3), c.atPoint (a l • y) +
            c.atPoint (0 : T ⟶ A) =
          c.atPoint z + c.atPoint (-(star d • z)) + c.atPoint y + (D.paddedNorm - 3) • c.atPoint
            y) :
    D.HasClassLaws c := by
  -- `a` and `b` are paddings of `1` and `β`.
  obtain ⟨a, -, ha⟩ := D.hasPadding_one
  obtain ⟨b, -, hb⟩ := D.hasPadding_beta
  -- Subtract the relation at `(y, 0)` for a `d'` of the same norm: the padding terms cancel.
  have h_diff {a : Fin (D.paddedNorm - 3) → 𝓞 E} {d' : 𝓞 E}
      (ha : star d' * d' + 3 + ∑ l : Fin (D.paddedNorm - 3), star (a l) * a l = D.paddedNorm)
        (d : 𝓞 E)
      (hd : star d * d = star d' * d') {T : Over S} (y z : T ⟶ A) :
      c.atPoint (d • y + z) + c.atPoint (y - star d • z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (d' • y) + c.atPoint y + c.atPoint z + c.atPoint (-(star d • z)) := by
    have h_at_zero : c.atPoint (d' • y) + c.atPoint y +
          ∑ l : Fin (D.paddedNorm - 3), c.atPoint (a l • y) + c.atPoint (0 : T ⟶ A) =
        c.atPoint (0 : T ⟶ A) + c.atPoint (0 : T ⟶ A) + c.atPoint y + (D.paddedNorm - 3) • c.atPoint
          y := by
      simpa only [add_zero, smul_zero, sub_zero, neg_zero] using h_riemann a d' ha T y 0
    linear_combination (norm := abel) h_riemann a d (by rw [hd, ha]) T y z - h_at_zero
  refine ⟨fun T y z ↦ ?_, fun T y z ↦ ⟨?_, ?_⟩⟩
  · -- The parallelogram law is the case `d = -1`, `d' = 1` at the point `(z, y)`.
    have h_par : c.atPoint (y - z) + c.atPoint (y + z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint z + c.atPoint z + c.atPoint y + c.atPoint y := by
      simpa [neg_add_eq_sub, add_comm z y] using h_diff ha (-1) (by simp) z y
    linear_combination (norm := abel) h_par
  · -- Take `d = β` at `(y, z)` and `d = 1` at `(y, z - β • z)`. As `star β = 1 - β`, both
    -- relations contain the point `y - (z - β • z)`.
    have h_β : c.atPoint (D.β • y + z) + c.atPoint (y - (z - D.β • z)) +
          2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (D.β • y) + c.atPoint y + c.atPoint z + c.atPoint (-(z - D.β • z)) := by
      simpa [D.star_beta, sub_smul] using h_diff hb D.β rfl y z
    have h_one : c.atPoint (y + (z - D.β • z)) + c.atPoint (y - (z - D.β • z)) +
          2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint y + c.atPoint y + c.atPoint (z - D.β • z) + c.atPoint (-(z - D.β • z)) := by
      simpa using h_diff ha 1 rfl y (z - D.β • z)
    simp only [Pic.pairing, sub_smul, one_smul]
    linear_combination (norm := abel) h_β - h_one
  · -- Take `d = -star β` at `(z, z)`: as `star β = 1 - β`, `-star β • z + z = β • z`.
    have h_ev : c.atPoint (D.β • z) + c.atPoint (z + D.β • z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (D.β • z) + c.atPoint z + c.atPoint z + c.atPoint (D.β • z) := by
      simpa [D.star_beta, sub_smul, add_comm z] using
        h_diff hb (-star D.β) (by simp [mul_comm]) z z
    rw [Pic.pairing, add_comm (D.β • z) z]
    linear_combination (norm := abel) -h_ev

variable {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {R : CommRingCat}
  {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
  {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V} {c : D.levelTorsion → LineBundle S D.dualTorsion}

/-- Suppose `c` attaches to each class `ω` in `D.levelTorsion` a linear system on `S` with charts
indexed by `D.dualTorsion`, whose homogeneous coordinates at each `η i` are the theta coordinates of
`x i` at the torsion lift of `ω`, and that for each point `t` and each `s : D.dualTorsion` some `a`
makes `a`, `-a` and `s - a` nonvanishing indices at `t` (`IsNonvanishingIndex c t a`: `t` lies in
the chart `k` of `c l` whenever `l + k = a`). Then the bicharacters of the theta tori are regular
functions near each point. A point `t` of `S` with values in a local ring lands in an open `W` with
regular functions `r l m`, whose value at each `η i` in `W` is the bicharacter of `x i` at the
torsion lift of `l`, evaluated at `m`. -/
lemma Variety.exists_isRegularOn_bicharacter
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ S) :
    ∃ (W : S.Opens) (r : D.dualTorsion → D.dualTorsion → PointFn S), LandsIn t W ∧
      (∀ l m : D.dualTorsion, IsRegularOn (r l m) W) ∧
      ∀ (l m : D.dualTorsion) (i : κ), LandsIn (η i) W →
        r l m (CommRingCat.of ℂ) (η i) =
          (x i).bicharacter (torsionLift_mem_latticeOver (x i).toPeriodMap l) m := by
  -- `t` factors through the open set `W` where the coordinates chosen by `o` are units.
  choose o _ho ho_neg ho_sub using h_index (t (closedPoint B))
  let W : S.Opens :=
    ⨅ (l : D.dualTorsion) (m : D.dualTorsion),
      ((c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).mul (c 0)).opens (-o m - l, m - o m)
  have hW : LandsIn t W := (landsIn_iInf _).2 fun l ↦ (landsIn_iInf _).2 fun m ↦
    landsIn_iff_mem.2 ⟨ho_neg m l _ (by simp), ho_sub m 0 _ (by simp)⟩
  -- Write `X k l` for the coordinate `k` of `c l` and `o` for `o m`. The function is
  -- `X (m - o - l) l * X (-o) 0 / (X (-o - l) l * X (m - o) 0)`: by `thetaCoord_add_torsionLift`
  -- at `z = 0` the theta constants cancel.
  have h_cocycle (l m : D.dualTorsion) : ∃ r : PointFn S, IsRegularOn r W ∧ ∀ i : κ,
    LandsIn (η i) W →
      r (CommRingCat.of ℂ) (η i) =
        (x i).bicharacter (torsionLift_mem_latticeOver (x i).toPeriodMap l) m := by
    -- The product bundle of `c l` and `c 0`, and the chart of it that contains `W`.
    let M : LineBundle S (D.dualTorsion × D.dualTorsion) :=
      (c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).mul (c 0)
    have hW_le : W ≤ M.opens (-o m - l, m - o m) := (iInf_le _ l).trans (iInf_le _ m)
    have hM : M.IsLinearSystem := (hc _).mul (hc 0)
    refine ⟨M.transition (-o m - l, m - o m) (m - o m - l, -o m),
      (hM.isRegularOn_transition _ _).mono hW_le, fun i hi ↦ ?_⟩
    -- At `z = 0`, the shift by the lift of `l` turns the index `k` into `l + k`.
    have h_shift (k : D.dualTorsion) : (x i).thetaCoord k ((x i).torsionLift l) =
        ((x i).automorphyForm ((x i).torsionLift l) 0 +
            (x i).automorphyForm ((x i).torsionLift l) ((x i).torsionLift l) / 2).exp *
          ((x i).multiplier ((x i).torsionLift l) *
            (x i).bicharacter (torsionLift_mem_latticeOver (x i).toPeriodMap l) k *
            (x i).thetaCoord (l + k) 0) := by
      simpa only [zero_add] using (x i).thetaCoord_add_torsionLift l k 0
    -- By `hx` the transition is a ratio of theta constants; `h_shift` leaves the bicharacter.
    have hi_chart : LandsIn (η i) (M.opens (-o m - l, m - o m)) := hi.mono hW_le
    revert hi_chart
    simp +contextual [M, hx .., sub_eq_add_neg, field, h_shift, AddChar.map_add_eq_mul]
  choose r hr hr_val using h_cocycle
  exact ⟨W, r, hW, hr, hr_val⟩

variable {V κ : Type} [FinComplexSpace V] {E : Type} [Field E] [CMBase E] {D : PEL E} {S : Scheme}
  {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {R : CommRingCat} {g : κ → GL D.Index (𝔸f E)}
  {ℓ : κ → Matrix D.Index D.Index ℂ} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
  {c : D.levelTorsion → LineBundle S D.dualTorsion}

/-- Riemann's relation has regular coefficients near every point `t` of `S`. Let `c` have
nonvanishing indices, let `#D.dualTorsion` be a unit in `R`, and let `p`, `q` be Riemann tuples (`q`
starting with `(1, 0), (1, 0)`). Then there are indices `μ' s` and a function `r` regular near `t`
with the following property at each `η i` near `t`. The theta product of `x i` (the product of theta
coordinates `θ_{μ l}(a_l z + b_l y)`) for the pairs `doubledCoeffs p q` (the `(0, b)` of `q`, then
`p`) is `r` times the sum over `s` of those for `doubledCoeffs q p` at `μ' s`. -/
lemma Variety.exists_isRegularOn_riemann_coefficient
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    {K : Type} [Fintype K] {p q : Bool ⊕ K → 𝓞 E × 𝓞 E} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card D.dualTorsion : R)) (hp : IsRiemannTuple p D) (hq : IsRiemannTuple q D)
    (hq_inl : ∀ l : Bool, q (Sum.inl l) = (1, 0)) (μ : (Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion)
      (t : S) :
    ∃ U : S.Opens, t ∈ U ∧ ∃ (μ' : D.dualTorsion → (Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion)
      (r : PointFn S),
      IsRegularOn r U ∧ ∀ (i : κ) (y z : V), LandsIn (η i) U →
        r (CommRingCat.of ℂ) (η i) * ∑ s : D.dualTorsion,
          (x i).thetaProduct (doubledCoeffs q p) (μ' s) y z =
          (x i).thetaProduct (doubledCoeffs p q) μ y z := by
  -- The first two factors are theta constants. Replace their indices by `k - o` and `o`, where
  -- `k` makes the index sums in `riemann_relation` agree and these constants are units near `t`.
  let k : D.dualTorsion := ∑ l : Bool ⊕ K, star (p l).1 • μ (.inr l) -
    ∑ l : K, star (q (.inr l)).1 • μ (.inl (.inr l))
  obtain ⟨o, ho, -, ho_sub⟩ := h_index t k
  let ν : Bool ⊕ K → D.dualTorsion := Sum.elim (fun b ↦ cond b (k - o) o) (μ ∘ .inl ∘ .inr)
  let μ' (s : D.dualTorsion) : (Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion :=
    Sum.elim (fun l ↦ μ (.inr l) - (p l).1 • s) fun l ↦ ν l + (q l).1 • s
  -- The coefficient `r` is the ratio of the old to the new constants, a transition of
  -- `c 0 ⊗ c 0`, times the coefficient `τ` of `riemann_relation`.
  let τ : Γ(S, ⊤) :=
    ↑(hT.map (toSpecΓ R ≫ π.appTop).hom).unit⁻¹ * ↑(D.rTorsion.relIndex D.dualTorsion).sqrt
  let M : LineBundle S (D.dualTorsion × D.dualTorsion) := (c 0).mul (c 0)
  let r : PointFn S :=
    M.transition (o, k - o) (μ (.inl (.inl true)), μ (.inl (.inl false))) * ofSection τ
  have hr : IsRegularOn r (M.opens (o, k - o) ⊓ ⊤) :=
    (((hc 0).mul (hc 0)).isRegularOn_transition _ _).mul (isRegularOn_ofSection τ)
  have ht_mem : t ∈ M.opens (o, k - o) ⊓ ⊤ := ⟨⟨ho 0 _ (by simp), ho_sub 0 _ (by simp)⟩, ⟨⟩⟩
  refine ⟨_, ht_mem, μ', r, hr, fun i y z hi ↦ ?_⟩
  have h_unit : (x i).thetaCoord o 0 ≠ 0 ∧ (x i).thetaCoord (k - o) 0 ≠ 0 := by
    simpa [M, hx ..] using hi
  have h_riemann := (x i).riemann_relation (w := y) hp rfl hq (μ := μ ∘ .inr) (μ' := ν)
    (by simp [ν, k, hq_inl]) z
  simp [ν, hq_inl, mul_assoc, thetaProduct] at h_riemann
  simp [r, M, ofSection_eq, hx .., h_unit, τ, ν, μ', hq_inl, mul_assoc, ← h_riemann,
    mul_left_comm ((x i).thetaCoord o 0)⁻¹, thetaProduct, doubledCoeffs]

/-- Maps of a projective scheme extend along Riemann's relation: if for each pair `(a, b)` of
`doubledCoeffs q p` the map `(z, y) ↦ a z + b y` of the tori extends to `ψ l : A ⊗ A ⟶ A`, then the
maps for `doubledCoeffs p q` extend to morphisms `G l`, and the pull-backs of `N` along the `G l`
and along the `ψ l` have products of the same class. -/
lemma Variety.exists_maps_of_riemann_relation
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    {K : Type} [Fintype K] {p q : Bool ⊕ K → 𝓞 E × 𝓞 E} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card D.dualTorsion : R)) (hp : IsRiemannTuple p D) (hq : IsRiemannTuple q D)
    (hp_inl : ∀ l : Bool, p (Sum.inl l) = (1, 0)) (hq_inl : ∀ l : Bool, q (Sum.inl l) = (1, 0))
    {A : Over S} {N : LineBundle A.left D.dualTorsion} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    (ψ : (Bool ⊕ K) ⊕ Bool ⊕ K → (A ⊗ A ⟶ A))
    (hψ : ∀ (l : (Bool ⊕ K) ⊕ Bool ⊕ K) (i : κ) (y z : V), lift (e i z) (e i y) ≫ ψ l =
      e i ((x i).intAction (doubledCoeffs q p l).1 z + (x i).intAction (doubledCoeffs q p l).2 y)) :
    ∃ G : (Bool ⊕ K) ⊕ Bool ⊕ K → (A ⊗ A ⟶ A),
      (∀ (l : (Bool ⊕ K) ⊕ Bool ⊕ K) (i : κ) (y z : V), lift (e i z) (e i y) ≫ G l =
        e i ((x i).intAction (doubledCoeffs p q l).1 z +
          (x i).intAction (doubledCoeffs p q l).2 y)) ∧
      (pi fun l : (Bool ⊕ K) ⊕ Bool ⊕ K ↦ N.pull (G l).left).picClass =
        (pi fun l : (Bool ⊕ K) ⊕ Bool ⊕ K ↦ N.pull (ψ l).left).picClass := by
  have h_proper : IsProper A.hom := hN.isProper
  let comb (i : κ) (a : 𝓞 E × 𝓞 E) (z y : V) : V := (x i).intAction a.1 z + (x i).intAction a.2 y
  have hψ_coords (s : (κ × V) × V) (l : (Bool ⊕ K) ⊕ Bool ⊕ K) :
      (N.pull (ψ l).left).IsHomogeneousCoords (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left
        fun k : D.dualTorsion ↦ (x s.1.1).thetaCoord k
          (comb s.1.1 (doubledCoeffs q p l) s.2 s.1.2) := by
    rw [IsHomogeneousCoords.pull_iff, ← comp_left, hψ]
    exact he_coords s.1.1 _
  -- Each side is locally a regular combination of the other, so the side of `G` gives a linear
  -- system `M` as well.
  let w (a b : Bool ⊕ K → 𝓞 E × 𝓞 E) (s : (κ × V) × V) (μ : (Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion) :
    ℂ :=
    (x s.1.1).thetaProduct (doubledCoeffs a b) μ s.1.2 s.2
  have h_local {a b : Bool ⊕ K → 𝓞 E × 𝓞 E} (ha : IsRiemannTuple a D) (hb : IsRiemannTuple b D)
      (hb_inl : ∀ l, b (Sum.inl l) = (1, 0)) : IsLocalCombination D.dualTorsion
        (fun s : (κ × V) × V ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left) (w a b) (w b a) := by
    intro μ t
    obtain ⟨U, hU, μ', r, hr, h_sum⟩ :=
      exists_isRegularOn_riemann_coefficient hc hx h_index π hT ha hb hb_inl μ ((A ⊗ A).hom t)
    refine ⟨_, hU, μ', _, hr.pull (A ⊗ A).hom, fun s hs ↦ ?_⟩
    have h_base : (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left ≫ (A ⊗ A).hom = η s.1.1 := Over.w _
    rw [landsIn_preimage, h_base] at hs
    -- `↓`: `Over.w` must rewrite before `simp` unfolds the point `lift`.
    simpa [w, ↓Over.w] using h_sum s.1.1 s.1.2 s.2 hs
  obtain ⟨M, hM, hM_coords, hM_class⟩ :
      ∃ M : LineBundle (A ⊗ A).left ((Bool ⊕ K) ⊕ Bool ⊕ K → D.dualTorsion), IsLinearSystem M ∧
      (∀ s : (κ × V) × V,
        M.IsHomogeneousCoords (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left (w p q s)) ∧
      M.picClass = (pi fun l ↦ N.pull (ψ l).left).picClass :=
    exists_isLinearSystem he_pairs (.pi fun l ↦ hN.isLinearSystem.pull _)
      (fun s ↦ .pi (hψ_coords s)) (h_local hp hq hq_inl) (h_local hq hp hp_inl)
  -- `M` defines a map `G` into a power of `A`, which is embedded by the Segre product of `N`.
  obtain ⟨G, hG, hG_pull⟩ := he_pairs.exists_map_of_coords
    (p := fun s ↦ Pi.lift fun l ↦ e s.1.1 (comb s.1.1 (doubledCoeffs p q l) s.2 s.1.2))
    hM (isProjEmbedding_pi (Pi.π _) (fun _ ↦ hN) (Pi.hom_ext _ _)) hM_coords
    fun s ↦ .pi fun l ↦ by simpa [← comp_left, IsHomogeneousCoords.pull_iff] using he_coords _ _
  refine ⟨fun l ↦ G ≫ Pi.π _ l, fun l i y z ↦ ?_, ?_⟩
  · rw [← assoc, hG ((i, y), z), Pi.lift_comp_π]
  · rw [← hM_class, ← hG_pull]
    simp [← pull_comp, pull_pi]

/-- The first two pairs of a padding tuple are `(1, 0)`. -/
lemma paddingTuple_inl (a : Fin (D.paddedNorm - 3) → 𝓞 E) (d : 𝓞 E) (l : Bool) :
    paddingTuple a d (Sum.inl l) = (1, 0) := by
  simp [paddingTuple]
/-- The addition of `V` and the action of `𝓞 E` on the tori `x i` extend to `A`. Assume the linear
systems `c ω` have the theta values of `x i` at the torsion lifts as coordinates at `η i`, that
nonvanishing indices exist at every point of `S`, and that `#D.dualTorsion` is a unit in `R`. Let
`A` over `S` be embedded by `N`, and let `e i z` be points of `A` over `η i` whose homogeneous
coordinates are the theta functions of `x i` at `z` and whose pairs separate `A ⊗ A`. Let the zero
extend to a section `o` of `A`. Then there are a morphism `add : A ⊗ A ⟶ A` with `e i (y + z)` equal
to `add` applied to `(e i y, e i z)`, and for each `d : 𝓞 E` an endomorphism `f` of `A` with
`e i z ≫ f = e i ((x i).intAction d z)`, where `intAction d` is the action of `d` on the torus. -/
lemma Variety.exists_add_and_intAction
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R)) {A : Over S}
      {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {o : 𝟙_ (Over S) ⟶ A} (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    (∃ add : A ⊗ A ⟶ A, ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ add) ∧
      ∀ d : 𝓞 E, ∃ f : A ⟶ A, ∀ (i : κ) (z : V), e i z ≫ f = e i ((x i).intAction d z) := by
  classical
  -- `a` is a padding of `1`, and the `a l` span `𝓞 E`.
  obtain ⟨a, ha_span, ha⟩ : HasPadding E D.paddedNorm 1 := D.hasPadding_one
  have h_tuple : IsRiemannTuple (paddingTuple a (-1)) D :=
    isRiemannTuple_paddingTuple (by simp [← ha])
  -- For `d = -1` only the projections and zero are needed as `ψ`.
  let ψ (q : 𝓞 E × 𝓞 E) : A ⊗ A ⟶ A :=
    if q.1 = 1 then fst A A else if q.2 = 1 then snd A A else toUnit _ ≫ o
  let b := doubledCoeffs (paddingTuple (1 : Fin (D.paddedNorm - 3) → 𝓞 E) 0) (paddingTuple a (-1))
  have hψ : ∀ l i y z, lift (e i z) (e i y) ≫ ψ (b l) =
      e i ((x i).intAction (b l).1 z + (x i).intAction (b l).2 y) := by
    simp [b, ψ, ho, doubledCoeffs, paddingTuple]
  obtain ⟨G, hG, -⟩ := exists_maps_of_riemann_relation hc hx h_index π hT h_tuple
    isRiemannTuple_paddingTuple_one_zero (paddingTuple_inl a _) (paddingTuple_inl 1 0) hN
    he_coords he_pairs (fun l ↦ ψ (b l)) hψ
  -- The pairs `(1, 1)`, `(-1, 1)`, `(a l, 0)` give addition, subtraction and the action of `a l`.
  refine ⟨⟨G (.inr (.inr (.inl false))), by simp [hG, doubledCoeffs, paddingTuple]⟩, fun d ↦ ?_⟩
  have h_sub (i : κ) (y z : V) :
      lift (e i z) (e i y) ≫ G (.inr (.inr (.inl true))) = e i (y - z) := by
    simp [hG, sub_eq_neg_add, doubledCoeffs, paddingTuple]
  have h_act (l : Fin (D.paddedNorm - 3)) (i : κ) (z : V) :
      e i z ≫ lift (𝟙 A) (𝟙 A) ≫ G (.inr (.inr (.inr l))) = e i ((x i).intAction (a l) z) := by
    simp [hG, ← assoc, doubledCoeffs, paddingTuple]
  -- The `d` whose action extends to `A` contain `1` and are closed under subtraction, so they
  -- form a subgroup that contains the `a l`.
  let P : Set (𝓞 E) := {d | ∃ f : A ⟶ A, ∀ i z, e i z ≫ f = e i ((x i).intAction d z)}
  have hP_sub : ∀ d ∈ P, ∀ d' ∈ P, d + -d' ∈ P := by
    rintro d ⟨f, hf⟩ d' ⟨f', hf'⟩
    refine ⟨lift f' f ≫ G (.inr (.inr (.inl true))), fun i z ↦ ?_⟩
    simp [hf, hf', h_sub, ← assoc, ← sub_eq_add_neg]
  let O : AddSubgroup (𝓞 E) := .ofSub P ⟨1, 𝟙 A, by simp⟩ hP_sub
  have h_le : Submodule.span ℤ (Set.range a) ≤ O.toIntSubmodule :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦ ⟨_, h_act l⟩)
  exact ha_span.ge.trans h_le Submodule.mem_top

/-- Let the `c ω` be linear systems on `S` with the theta constants of `x i` at `ω` as coordinates
of `η i` and the index condition `h_index`, and let #`D.dualTorsion` be a unit in `R`. Let `A` over
`S` be a commutative group scheme with an action of `𝓞 E`, embedded by `N`. Let `e i` be additive
maps from `V` to the points of `A` over `η i` that respect the action (`he_smul`), whose homogeneous
coordinates are the theta functions of `x i` and whose pairs separate `A ⊗ A`. Then the class of `N`
satisfies `D.HasClassLaws`: the parallelogram law and the two pairing laws for `β`. -/
lemma Variety.hasClassLaws_picClass
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R)) {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z)) :
    D.HasClassLaws N.picClass := by
  have h_proper : IsProper A.hom := hN.isProper
  refine D.hasClassLaws_of_riemann_relation fun a d ha T y z ↦ ?_
  -- With the group law every map `(z, y) ↦ q.1 z + q.2 y` exists, and the maps `G` of the
  -- extension step are of this form.
  let ψ (q : 𝓞 E × 𝓞 E) : A ⊗ A ⟶ A := q.1 • fst A A + q.2 • snd A A
  have hψ (q : 𝓞 E × 𝓞 E) (i : κ) (y z : V) : lift (e i z) (e i y) ≫ ψ q =
      e i ((x i).intAction q.1 z + (x i).intAction q.2 y) := by
    simp [ψ, he_smul, comp_add]
  obtain ⟨G, hG, hG_class⟩ := exists_maps_of_riemann_relation hc hx h_index π hT
    (isRiemannTuple_paddingTuple ha) isRiemannTuple_paddingTuple_one_zero (paddingTuple_inl a d)
    (paddingTuple_inl 1 0) hN (e := fun i z ↦ e i z) he_coords he_pairs
    (fun l ↦ ψ (doubledCoeffs (paddingTuple 1 0) (paddingTuple a d) l)) fun l ↦ hψ _
  have hGψ (l) : G l = ψ (doubledCoeffs (paddingTuple a d) (paddingTuple 1 0) l) :=
    he_pairs.hom_ext (by simp [hG, hψ])
  -- Pull the identity of classes back along the point `(y, z)` of `A ⊗ A`.
  let cl (u : T ⟶ A) : Pic T.left := N.picClass.atPoint u
  have h_sum : ∑ l, cl (lift y z ≫ ψ (doubledCoeffs (paddingTuple a d) (paddingTuple 1 0) l)) =
      ∑ l, cl (lift y z ≫ ψ (doubledCoeffs (paddingTuple 1 0) (paddingTuple a d) l)) := by
    simpa [-lift_left, ← pull_comp, cl, Pic.atPoint, hGψ] using
      congrArg (Pic.pull (lift y z).left) hG_class
  -- Term by term this is the required relation, with the same extra terms on both sides.
  simp [cl, ψ, doubledCoeffs, paddingTuple, comp_add, ← sub_eq_add_neg] at h_sum
  linear_combination (norm := abel) h_sum

/-- The theta law on base changes to local rings. Assume the following: the linear systems `c ω` on
`S` have, at the separating complex points `η i`, the theta coordinates of `x i` at lifts of `ω`;
they satisfy `h_index`; and `#D.dualTorsion` is a unit in `R`. Also `N` embeds the `𝓞 E`-group `A`
projectively with theta coordinates at the separating points `e i z`, and `σ` lifts the level
torsion. Then for a base change `T` of `A` along `t : Spec B ⟶ S`, `B` local, the pull-backs of `N`
and `σ` on `D.dualTorsion` form a theta structure (`IsThetaStructure`) for the Lagrangian, with some
characters `C s`. -/
lemma Variety.exists_isThetaStructure
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R))
    (hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left)
    {σ : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A)} (hσ : ∀ (l : D.levelTorsion) (i : κ),
      toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l))
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ S)
    {T : Over (Spec (CommRingCat.of B))} [AddObj T] [ModuleObj (𝓞 E) T]
    {q : (Over.map t).obj T ⟶ A} (hq : IsGroupBaseChange t (B := T) q) :
    ∃ C : D.dualTorsion → AddChar D.dualTorsion B,
      IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (.comp (hq.pullSection ∘ₗ σ) (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      (hN.isLinearSystem.pull q.left) C := by
  -- The bicharacters of the `x i` are the values of regular functions `r s m` near `t`.
  obtain ⟨W, r, hW, hr, hr_val⟩ := exists_isRegularOn_bicharacter hc hx h_index t
  -- Two functions regular on `W` that agree at the dense points `η i` agree at `t`.
  have h_ext {r₁ r₂ : PointFn S} (h₁ : IsRegularOn r₁ W) (h₂ : IsRegularOn r₂ W)
      (h : ∀ i, LandsIn (η i) W → r₁ (.of ℂ) (η i) = r₂ (.of ℂ) (η i)) :
      r₁ (.of B) t = r₂ (.of B) t :=
    hη_sep.pointFn_ext h₁ h₂ h _ t hW
  -- The value of `r s m` at `t` is again a character in `m`.
  have hC_zero (s : D.dualTorsion) : r s 0 (.of B) t = (1 : PointFn S) (.of B) t :=
    h_ext (hr s 0) (by simp [IsRegularOn]) (by simp +contextual [hr_val])
  have hC_add (s m m' : D.dualTorsion) : r s (m + m') (.of B) t = (r s m * r s m') (.of B) t :=
    h_ext (hr s (m + m')) (by simp +contextual [IsRegularOn, hr _ _ _])
      (by simp +contextual [hr_val, AddChar.map_add_eq_mul])
  let C (s : D.dualTorsion) : AddChar D.dualTorsion B :=
    .mk (fun m ↦ r s m (.of B) t) (hC_zero s) (hC_add s)
  -- The five conditions: the identity `C s (-m) = C m s`, the theta law, equal coordinates on the
  -- Lagrangian, the order of `D.dualTorsion` is a unit, and the vanishing sums off the Lagrangian.
  refine ⟨C, fun s m ↦ ?_, fun ε s ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · exact h_ext (hr s _) (hr m s) (by simp +contextual [hr_val, bicharacter_neg_eq_swap])
  · refine exists_isSectionLift_coordSection _ _ fun l m _ y hl hm ↦
      ⟨⟨(ε : ℤ) • l - s, ?_⟩, fun k ↦ ?_⟩
    · simp [N.transition_self, landsIn_preimage.1 hl, ↓H0_smul, smul_smul, AddChar.val_isUnit,
        IsUnit.map, -AddChar.coe_mk, coordSection]
    -- The map `y ↦ ε y + σ s` of `T` is the base change of `(ε • 𝟙 A) ≫ tr`.
    let s' : D.levelTorsion := ⟨s, D.dualTorsion_le_levelTorsion s.property⟩
    let tr : A ⟶ A := translation (σ s')
    have h_comm : ((ε : ℤ) • 𝟙 T).left ≫ (translation (hq.pullSection (σ s'))).left ≫ q.left =
        q.left ≫ ((ε : ℤ) • 𝟙 A).left ≫ tr.left := by
      simpa [tr, ← hq.translation_comp, Int.cast_smul_eq_zsmul] using
        hq.smul_id_comp (ε : ℤ) =≫ tr.left
    have h_reg (m : D.dualTorsion) : (PointFn.pull A.hom (r s m) *
        N.transition l ((ε : ℤ) • (s + m))).IsRegularOn (A.hom ⁻¹ᵁ W ⊓ N.opens l) :=
      ((hr s m).pull A.hom).mul (hN.isLinearSystem.isRegularOn_transition l _)
    -- The sign `ε` acts on theta functions up to a constant `ρ i`.
    choose ρ h_neg using fun i ↦ (x i).exists_thetaCoord_sign_smul ε
    -- The law on `A`: at theta points it is `thetaCoord_add_torsionLift` and `h_neg`.
    have h_law : (PointFn.pull A.hom (r s k) * N.transition l ((ε : ℤ) • (s + k))) _ (y ≫ q.left) =
        (PointFn.pull A.hom (r s m) * N.transition l ((ε : ℤ) • (s + m)) *
          PointFn.pull (((ε : ℤ) • 𝟙 A) ≫ tr).left (N.transition m k)) _ (y ≫ q.left) := by
      refine he_sep.pointFn_ext ((h_reg k).mono inf_le_left) ((h_reg m).mul
        ((hN.isLinearSystem.isRegularOn_transition m k).pull (((ε : ℤ) • 𝟙 A) ≫ tr).left)) ?_ _ _ ?_
      · simp +contextual [hr_val, he_coords .., thetaCoord_add_torsionLift, h_neg, ← comp_left,
          field, tr, s', hσ, ← map_zsmul, ← map_add, comp_add, AddGrpObj.comp_zsmul]
      · simpa [tr, ← h_comm, LandsIn.comp, hW] using! ⟨hl, hm⟩
    -- `using!`: the coordinate sections of the pull-back of `N` are its transitions only up to
    -- unfolding `coordSection`.
    simpa [↓H0_smul, ← hr _ _ _ _ hW, C, tr, ← h_comm] using! h_law
  · -- On the Lagrangian the two sections have the same transitions: checked at the points `e i z`.
    exact H0_ext fun _ _ B' u hu ↦ he_sep.pointFn_ext
      (hN.isLinearSystem.isRegularOn_transition _ _) (hN.isLinearSystem.isRegularOn_transition _ _)
      (by simp +contextual [he_coords .., thetaCoord_eq_of_mem_lagrangian _ s hs]) B' _ hu
  · simpa using hT.map (preimage (t ≫ π)).hom
  · -- For `s` outside the Lagrangian the sum is zero at each `η i`.
    -- `using!`: the sum of the functions `r s l ^ 2` agrees with the sum of their values only up to
    -- unfolding.
    simpa using! h_ext (r₁ := ∑ l : D.lagrangian.addSubgroupOf D.dualTorsion, r s l ^ 2) (r₂ := 0)
      (by simp +contextual [IsRegularOn, hr _ _ _]) (by simp [IsRegularOn])
      fun i hi ↦ by simpa [hr_val _ _ _ hi] using! (x i).sum_bicharacter_sq_eq_zero hs

/-- Sections of `A` that restrict at each `η i` to `e i` of the lift of the level point are the
function of an `𝓞 E`-linear map `ς`, when the `e i` respect the action of `𝓞 E` and vanish on the
period lattices. -/
lemma Variety.exists_linearMap_coe_eq_of_comp_eq_torsionLift {E : Type} [Field E] [CMBase E]
    {D : PEL E} {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] [IsSeparated A.hom]
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z))
    (he_lattice : ∀ (i : κ) (l : V), l ∈ (x i).periodLattice → e i l = 0)
    {σ : D.levelTorsion → (𝟙_ (Over S) ⟶ A)} (hσ : ∀ (l : D.levelTorsion) (i : κ),
      toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l)) :
    ∃ ς : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A), ⇑ς = σ := by
  -- At each `η i` both sides are `e i` of lifts that differ by an element of the period lattice.
  have hσ_add (l m : D.levelTorsion) : σ (l + m) = σ l + σ m := by
    refine hη_sep.hom_ext fun i ↦ sub_eq_zero.1 ?_
    simp [hσ, PeriodMap.torsionLift, ← map_add, ← map_sub, comp_add]
    exact he_lattice i _ ⟨_, by simp, rfl⟩
  have hσ_smul (d : 𝓞 E) (l : D.levelTorsion) : σ (d • l) = d • σ l := by
    refine hη_sep.hom_ext fun i ↦ sub_eq_zero.1 ?_
    simp [hσ, he_smul, PeriodMap.torsionLift, intAction, ← toRealVectors_smul, ← map_sub]
    exact he_lattice i _ ⟨_, by simp, rfl⟩
  exact ⟨⟨⟨σ, hσ_add⟩, hσ_smul⟩, rfl⟩

/-- The points of `A` over a point `η` of `S`, seen as points of the fibre of `A` over `η`; the map
is `𝓞 E`-linear. -/
noncomputable def Variety.fibrePointMap {E : Type} [Field E] [CMBase E] {S : Scheme}
    (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A] (η : Spec (CommRingCat.of ℂ) ⟶ S) :
    (Over.mk η ⟶ A) →ₗ[𝓞 E] (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (Over.pullback η).obj A) :=
  ((isGroupBaseChange_counit (O := 𝓞 E) (A := A) η).pointEquiv (T := 𝟙_ _)).symm.toLinearMap

/-- The point of the fibre given by `fibrePointMap A η u` is the pair of `u` and the point `η`. -/
lemma Variety.fibrePointMap_left {E : Type} [Field E] [CMBase E] {S : Scheme}
    {η : Spec (CommRingCat.of ℂ) ⟶ S} (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A]
    (u : Over.mk η ⟶ A) :
    (fibrePointMap (E := E) A η u).left = (lift u (𝟙 (Over.mk η))).left :=
  -- `using!`: `fibrePointMap` is the pull-back lift only after unfolding `pointEquiv`.
  pullback.hom_ext (by simpa [pullback.lift_fst] using!
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) η).isPullback.lift_fst ..)
    (by simpa [pullback.lift_snd] using (fibrePointMap (E := E) A η u).w)

/-- The torus `x` uniformises the fibre of `A` over the complex point `η`: the fibre has a
uniformisation `u` with exponential map `e` followed by `fibrePointMap A η`, lattice the period
lattice of `x`, and the theta functions of `x` as theta coordinates of the pull-back of `N`; and
its relative dimension `d` is `abelianDim E D.Index`. -/
lemma Variety.exists_uniformisation_pullback_of_isSeparatingFamily {E : Type} [Field E] [CMBase E]
    {D : PEL E} {S : Scheme} {η : Spec (CommRingCat.of ℂ) ⟶ S} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)
    {A : Over S} [IsAbelianScheme A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) (h_par : N.picClass.ParallelogramLaw) {e : V →+ (Over.mk η ⟶ A)}
    (he_coords : ∀ z : V, N.IsHomogeneousCoords (e z).left fun k : D.dualTorsion ↦ x.thetaCoord k z)
    (he_fibre : IsSeparatingFamily fun z : V ↦ (lift (e z) (𝟙 (Over.mk η))).left)
    (he_lattice : ∀ l : V, l ∈ x.periodLattice → e l = 0)
    (d : ℕ) (h_smooth : SmoothOfRelativeDimension d ((Over.pullback η).obj A).hom) :
    ∃ u : Uniformisation ((Over.pullback η).obj A) V,
      HasThetaCoords u.lattice (atGeneric u.expMap) (N.pull ((mapPullbackAdj η).counit.app A).left)
        x.automorphyForm x.multiplier (flip x.thetaCoord) ∧
      u.expMap = .comp (fibrePointMap (E := E) A η) e ∧ u.lattice = x.periodLattice ∧
      d = abelianDim E D.Index := by
  have h_fibre := isGroupBaseChange_counit (O := 𝓞 E) (A := A) η
  refine x.exists_uniformisation_of_isSeparatingFamily d h_smooth
    (hN.of_isPullback h_fibre.isPullback) ?_ _ ?_
    ?_ ?_
  · -- the pull-back of `N` to the fibre satisfies the parallelogram law
    simp [Pic.ParallelogramLaw, ↓h_fibre.atPoint_picClass_pull, h_par _]
  · -- the points of `e` separate the fibre
    simpa [fibrePointMap_left] using he_fibre
  · -- the theta functions of `x` are homogeneous coordinates along `e`
    simp [fibrePointMap_left, he_coords, IsHomogeneousCoords.pull_iff]
  · -- `e` kills the period lattice
    simp +contextual [he_lattice]

end LevelCoordinates

omit [IsLocallyNoetherian S] in
/-- The signature condition for `A`: at every point `s` of `S` with values in a local ring there are
coordinates of `A` at `0` in which `𝓞 E` acts on the Lie algebra by matrices `m` with the signature
given by `β` and `b` (`HasSignature`). `Φ v₀` is the embedding of `E` into `ℂ` at the base place
`v₀`. -/
lemma Variety.exists_isLieChart_hasSignature (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R} {φ : 𝓞 E →+* R}
    (hη_base : ∀ (i : κ) (d : 𝓞 E), (preimage (η i ≫ π ≫ specMap φ)).hom d = Φ v₀ d.val)
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V} (hβ : IsUnit (φ (star D.β - D.β)))
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    (h_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom)
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z))
    {u : ∀ i : κ, Uniformisation ((Over.pullback (η i)).obj A) V}
    (hu_e : ∀ i : κ, (u i).expMap = .comp (fibrePointMap (E := E) A (η i)) (e i))
    (b : ℤ) {B : CommRingCat} (s : Spec B ⟶ S) [IsLocalRing B] :
    ∃ (U : A.left.Opens) (z : Fin (abelianDim E D.Index) → Γ(A.left, U))
      (m : 𝓞 E → Matrix (Fin (abelianDim E D.Index)) (Fin (abelianDim E D.Index)) B),
      IsLieChart A (ι := Fin (abelianDim E D.Index)) s U z m ∧
      HasSignature (preimage (s ≫ π ≫ specMap φ)).hom (star D.β - b) (D.β - b) m := by
  -- Work over the stalk at the closed point of `s`; there `HasSignature` is checked at the dense
  -- points `η (j i)`, where it becomes a statement on the action on `V` (`hasSignature_iff`).
  rw [← Spec_stalkClosedPointTo_fromSpecStalk s]
  simp only [assoc, preimage_comp, preimage_map, CommRingCat.hom_comp]
  obtain ⟨U, z, m, h_jac⟩ :=
    exists_isLieChart (O := 𝓞 E) h_dim (S.fromSpecStalk (s (closedPoint _)))
  refine ⟨U, z, _, h_jac rfl, .of_points (stalk_eq_zero_of_dense hη) ?_ _ (.map _ ?_)⟩
  · rintro ⟨i, ψ, hψ⟩
    exact ((u _).hasSignature_iff (F := (x (j i)).intAction) (by simp [hu_e, ← he_smul])
      (h_jac hψ) (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (η (j i)))
      (x (j i)).isPeriodMap.finrank_eq_abelianDim).2
      ((x (j i)).exists_eigenline b fun d ↦ by simpa [← hψ] using hη_base (j i) d)
  · simpa [← assoc] using hβ.map (preimage (S.fromSpecStalk (s (closedPoint _)) ≫ π)).hom

unseal ThetaObject.groupScheme ThetaObject.toFamily in
/-- A theta family from dense complex points: if `S` is embedded by the linear systems `c ω` whose
coordinates at the complex points `η i` are the theta functions of the theta tori `x i`, then `S`
is, under the further hypotheses of the statement, the base of a theta family whose object at each
`η i` is modelled on `x i`. Here `S` is reduced and locally noetherian, `V` is a finite-dimensional
complex space, and `Φ v₀` is the embedding of `E` into `ℂ` at the base place `v₀`. -/
theorem Variety.exists_thetaFamily_of_points (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R}
    {φ : 𝓞 E →+* R} (hφ : Mono (specMap φ))
    (hη_base : ∀ (i : κ) (d : 𝓞 E), (preimage (η i ≫ π ≫ specMap φ)).hom d = Φ v₀ d.val)
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {c : D.levelTorsion → LineBundle S D.dualTorsion} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem) [Fintype D.levelTorsion]
    (hπ : (LineBundle.pi c).IsProjEmbedding π)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (hβ : IsUnit (φ (star D.β - D.β))) (hT : IsUnit (Nat.card D.dualTorsion : R))
    (h_closed : AllSpecializeTo S fun {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ S) ↦
      ∃ Z : Set (D.dualTorsion → k), IsCutOutAt D.paddedNorm D.exponentBound
        (thetaRanks D.dualTorsion D.paddedNorm) c t Z)
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a)) :
    ∃ X : ThetaFamily D S (π ≫ specMap φ), ∀ i : κ, X.IsModelledOn (η i) (x i) := by
  -- `A` is the closure of the theta points over `S`. Riemann's relation extends the maps
  -- `(z, y) ↦ a z + b y` from the theta points to `A ⊗ A`; this makes `A` an abelian scheme with
  -- an action of `𝓞 E` and gives the class identities. The other fields of `ThetaFamily` are
  -- mostly identities of regular functions, checked at the dense complex points.
  obtain ⟨A, N, e, h_closure⟩ : ∃ (A : Over S) (N : LineBundle A.left D.dualTorsion)
      (e : ∀ i, V → (Over.mk (η i) ⟶ A)), IsFlatClosure (fun i z k ↦ (x i).thetaCoord k z) N e :=
    exists_isFlatClosure j hη hc (Nat.le_of_lt D.three_le_paddedNorm) D.isCutDegree
      (fun i ↦ (x i).thetaCoord_vector_ne_zero)
      (fun i ↦ (x i).isCutOutAt_range_thetaCoord (hx i)) h_closed
  obtain ⟨hN, h_flat, he_coords, he_fibre, h_reduced, he_sep⟩ := h_closure
  replace he_fibre (i : κ) :
      IsSeparatingFamily fun z : V ↦ (lift (e i z) (𝟙 (Over.mk (η i)))).left := he_fibre i
  have h_proper : IsProper A.hom := hN.isProper
  have hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left :=
    ⟨(inferInstance : IsReduced S), hη.of_comp⟩
  have he_pairs :
      IsSeparatingFamily fun s : (κ × V) × V ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left :=
    he_sep.prod (y := fun s : κ × V ↦ e s.1 s.2) (e := fun s ↦ e s.1) hη he_sep.1
      fun s ↦ (he_fibre s.1).right
  -- The linear systems `c l` are the coordinates of sections `σ l` of `A`.
  have h_section (l : D.levelTorsion) : ∃ σ : 𝟙_ (Over S) ⟶ A,
      (∀ i : κ, toUnit (Over.mk (η i)) ≫ σ = e i ((x i).torsionLift l)) ∧ N.pull σ.left = c l :=
    hη_sep.exists_map_of_coords (hc l) hN (fun i ↦ hx i l) fun i ↦ he_coords i _
  choose σ hσ hσ_pull using h_section
  -- The group law and the action of `𝓞 E`; from here on the `e i` are homomorphisms.
  have h_zero (i : κ) : toUnit (Over.mk (η i)) ≫ σ 0 = e i 0 := by simp [hσ]
  obtain ⟨⟨add, h_add⟩, h_act⟩ :=
    exists_add_and_intAction hc hx h_index π hT hN he_coords he_pairs h_zero
  choose f hf using h_act
  obtain ⟨_, _, e, rfl, he_smul⟩ :=
    exists_isAbelianScheme j hη he_fibre he_sep h_reduced hf add (σ 0) h_add h_zero
  -- The `rfl` above replaced `e` by a family of additive maps; put the facts back in plain form.
  beta_reduce at he_coords he_fibre he_sep he_pairs hσ he_smul
  have h_class : D.HasClassLaws N.picClass :=
    hasClassLaws_picClass hc hx h_index π hT hN he_coords he_pairs he_smul
  have he_lattice (i : κ) (l : V) (hl : l ∈ (x i).periodLattice) : e i l = 0 :=
    (x i).map_eq_zero_of_mem_periodLattice hN (he_coords i) hl
  -- `σ` is linear: the lifts `(x i).torsionLift l` are linear in `l` modulo the lattice.
  obtain ⟨ς, rfl⟩ := exists_linearMap_coe_eq_of_comp_eq_torsionLift hη_sep he_smul he_lattice hσ
  -- `e i` uniformises the fibre over `η i`, and this forces the dimension.
  have h_unif (i : κ) := exists_uniformisation_pullback_of_isSeparatingFamily (x i) hN h_class.1
    (he_coords i)
    (he_fibre i) (he_lattice i)
  have h_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom := by
    refine smoothOfRelativeDimension_of_fibres he_sep.2 fun s d h_smooth ↦ ?_
    obtain ⟨-, -, -, -, hd⟩ := h_unif s.1 d h_smooth
    exact hd
  -- The fibre over `η i` is the base change of `A` along `η i`, so it has the same dimension.
  choose u hu_theta hu_e hu_L _ using fun i : κ ↦
    h_unif i _ ((smoothOfRelativeDimension_isStableUnderBaseChange _).1
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (η i)).isPullback h_dim)
  refine ⟨{ total := A, lineBundle := N, embeds := hN, levelPoints := ς, class_laws := h_class
            relative_dim := h_dim
            theta_law t T _ _ q hq :=
              exists_isThetaStructure hc hx h_index π hT hη_sep hN he_coords he_sep hσ t hq
            signature b _ s _ :=
              exists_isLieChart_hasSignature j hη hη_base hβ h_dim he_smul hu_e b s
            eq_of_level_coords_eq t t' h_base h_coord := ?ext }, fun i ↦ ?model⟩
  case ext =>
    -- The lists agree, so do the pull-backs of the product of the `c l`.
    have h_pi : pi (fun l : D.levelTorsion ↦ N.pull (t ≫ (ς l).left)) =
        pi (fun l : D.levelTorsion ↦ N.pull (t' ≫ (ς l).left)) := congrArg pi (funext h_coord)
    exact hπ.ext (by simpa [← hσ_pull, pull_pi] using h_pi) (hφ.right_cancellation _ _ h_base)
  case model =>
    refine ⟨⟨hη_base i, u i, _, _, hu_theta i, fun d w ↦ ?_, fun l ↦ ?_, hu_L i⟩, rfl⟩
    -- `using!`: the exponential map `u i` matches `fibrePointMap A (η i)` only up to unfolding.
    · simpa [hu_e, he_smul, intAction] using!
        (fibrePointMap (E := E) A (η i)).map_smul d (e i ((x i).realEquiv w))
    · simpa [hu_e] using! congr(fibrePointMap (E := E) A (η i) $(hσ l i))

end New

end GrhPort0

-- Lib.Shimura.ThetaModuli.UniversalFamily
section GrhPort1

/-!
# Existence of the universal theta family over a smooth projective base

`New.Variety.ThetaNull.nonempty_universalFamily` shows, when `R` is a localization of `𝓞 E` at a
submonoid of non-zero-divisors and every maximal ideal of `R` lies over a good prime for `D`
(`IsGoodOver D R`), that the type `New.Variety.UniversalFamily D R` of universal objects is
nonempty. A universal object is a family of theta-embedded abelian schemes for the PEL data `D`
(`New.ThetaFamily`) over a projective `R`-scheme that is smooth of relative dimension
`card D.Index - 1`. Its fibres at a dense set of complex points are the theta tori
(`New.ThetaTori.ThetaTorus`) of all analytic families (`New.Variety.AnalyticFamily`). Its
uniformisations are holomorphic in the parameter and in the fibre.

The base is the reduced closure of the theta coordinates of the level points in a product of
projective spaces. `New.Variety.exists_thetaFamily_of_points` puts a family on it, using good
reduction at the level points. Smoothness comes from the immersion of the balls and the tangent
bound.

Notions from other files:
* `New.ThetaObject.TorusModel`: a model of a fibre of the family on the complex torus of a polarised
  period map, with its uniformisation and its theta functions `θ`.
* `LineBundle.IsHomogeneousCoords L t v`: `v` are homogeneous coordinates of the point `t` for `L`:
  `t` lies in the chart `j` of `L` exactly when `v j` is a unit, and there the transition function
  to the chart `k` is `v k / v j`. For a linear system (`IsLinearSystem`), the transition functions
  are regular on the charts and give homogeneous coordinates.
* `ReducedClosure`: the reduced Zariski closure `W` of a family of tuples of complex points in a
  product of schemes, with its complex points `point a`, which are dense.
* `PEL.IsGoodAt D w`: the prime `w` of `𝓞 E` is good for the data `D`: it contains neither
  `D.paddedNorm` nor the order of `D.dualTorsion`, and it contains a prime number `p` and `D.β - b`
  for an integer `b` with `D.β - b` coprime to `star D.β - b`, and two further conditions hold
  (see its definition).

## Relation to the literature

Known result: Moduli of abelian varieties by theta values via theta-null embedding and universal
family. Here the base is the closure of the theta values at the level points of PEL tori, not a
locus cut out by quartic relations; the family on it comes from
`New.Variety.exists_thetaFamily_of_points`. Source: D. Mumford, On the equations defining abelian
varieties II, Invent. Math. 3 (1967) 75-135; theta groups in part I, Invent. Math. 1 (1966) 287-354.
-/

open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing RingHom New ThetaObject Obj
  LineBundle ThetaTori Over ProjSpace FaithfulSMul Ideal IsPrime PeriodMap And

noncomputable section

namespace New.Variety.ThetaNull

/-- The datum `D` is good at every closed point of `Spec R`: for each maximal ideal `m` of the
`𝓞 E`-subalgebra `R` of `E`, the datum `D` is good at the contraction of `m` to `𝓞 E`. -/
def IsGoodOver {E : Type} [Field E] [CMBase E] (D : PEL E) (R : Subalgebra (𝓞 E) E) : Prop :=
  ∀ m : Ideal R, m.IsMaximal → D.IsGoodAt (m.comap (algebraMap (𝓞 E) R))

/-- If the maximal ideals of the `𝓞 E`-subalgebra `R` of `E` lie over good primes, then `β̄ - β`
and the order of `D.dualTorsion` are units of `R`. -/
lemma isUnit_star_sub_and_card_of_isGoodOver {E : Type} [Field E] [CMBase E] {D : PEL E}
    {R : Subalgebra (𝓞 E) E} (hR_good : IsGoodOver D R) :
    IsUnit (algebraMap (𝓞 E) R (star D.β - D.β)) ∧ IsUnit (Nat.card D.dualTorsion : R) := by
  -- Otherwise the product lies in a maximal ideal `m`, whose contraction `w` to `𝓞 E` is good.
  refine IsUnit.mul_iff.mp (by_contra fun h_nonunit ↦ ?_)
  obtain ⟨m, hm, h_mem⟩ := exists_max_ideal_of_mem_nonunits h_nonunit
  obtain ⟨⟨-, hT⟩, p, b, -, -, hβ, h_coprime, -⟩ := hR_good m hm
  -- As `#T ∉ w`, the factor `β̄ - β` is in `m`; adding `β - b` puts `β̄ - b` in `w`, against
  -- coprimality.
  have h_diff : algebraMap (𝓞 E) R (star D.β - D.β) ∈ m :=
    (hm.isPrime.mem_or_mem h_mem).resolve_right (by simpa using hT)
  have h_conj : star D.β - b ∈ m.comap (algebraMap (𝓞 E) R) := by
    simpa using add_mem h_diff hβ
  exact notMem_of_isCoprime_of_mem h_coprime hβ h_conj

/-- The charts of the bundles `c l`, for `l` in `D.dualTorsion` seen inside the larger
`D.levelTorsion` that indexes the level points, cover the point `t` in the pattern of the largest
theta constants: for each `s` there is `o` such that `t` lands in the chart `k` of `c l` whenever
`l + k` is `o`, `-o` or `s - o`. -/
def HasPeakCharts {E : Type} [Field E] [CMBase E] {D : PEL E} {S : Scheme} {A : CommRingCat}
    (c : D.levelTorsion → LineBundle S D.dualTorsion) (t : Spec A ⟶ S) : Prop :=
  ∀ s : D.dualTorsion, ∃ o : D.dualTorsion, ∀ l k : D.dualTorsion,
    l + k ∈ [o, -o, s - o] → LandsIn t ((c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).opens k)

/-- The peak pattern at the closed point of an arc. Let `x` have good reduction for `v`, with
`v (#T) = 1`. Let `p ω` be the theta coordinates of the level point `ω` of `x`, taken at its lift
`x.torsionLift ω` to `V`, divided by the nonzero coordinate `i ω`, and let their residues be
homogeneous coordinates, for `c ω`, of the closed point of `α`. Then the charts of the `c ω` cover
that point in the pattern of the largest theta constants (`New.Variety.ThetaNull.HasPeakCharts`). -/
private lemma hasPeakCharts_of_hasGoodReduction {E V : Type} [Field E] [CMBase E]
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
      (hvT : v (Nat.card D.dualTorsion) = 1) {S : Scheme}
    {α : Spec (.of v.valuationSubring) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (i : D.levelTorsion → D.dualTorsion) (p : D.levelTorsion → D.dualTorsion → v.valuationSubring)
    (h_ne : ∀ ω : D.levelTorsion, x.thetaCoord (i ω) (x.torsionLift ω) ≠ 0)
    (hp : ∀ (ω : D.levelTorsion) (j : D.dualTorsion),
      (p ω j : ℂ) = x.thetaCoord j (x.torsionLift ω) / x.thetaCoord (i ω) (x.torsionLift ω))
    (h_red : ∀ ω : D.levelTorsion,
      (c ω).IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j : D.dualTorsion ↦ residue v.valuationSubring (p ω j)) :
    HasPeakCharts c (specMap (residue v.valuationSubring) ≫ α) := by
  intro s
  -- The theta constants at `o`, `-o` and `s - o` have the largest valuation.
  obtain ⟨o, ho⟩ := x.exists_forall_valuation_thetaCoord_zero_le h_good hvT s
  refine ⟨o, fun l k hk ↦ ?_⟩
  set ω : D.levelTorsion := ⟨l, D.dualTorsion_le_levelTorsion l.property⟩
  -- Up to a factor `e` that does not depend on `j`, the coordinate `j` of the level point `ω = l`
  -- has the size of the theta constant at `l + j`: the shift formula, evaluated at `0`, under `v`.
  let e : ℂ := Complex.exp (-(x.automorphyForm (x.torsionLift ω) (x.torsionLift ω) / 2))
  have h_law (j : D.dualTorsion) :
      v e * v (x.thetaCoord j (x.torsionLift ω)) = v (x.thetaCoord (l + j) 0) := by
    simpa [e, ω, thetaShift, valuation_multiplier_mul_bicharacter_eq_one, PeriodMap.torsionLift]
      using
      congrArg (fun f ↦ v (f 0)) (x.thetaShift_thetaCoord (frameTorsionClass_ratLift l.val) j)
  -- Hence the coordinate `k` is at least as large as the coordinate `i ω`, so that their quotient
  -- `p ω k` is a unit of the valuation ring.
  have h_le :
      v (x.thetaCoord (i ω) (x.torsionLift ω)) ≤ v (x.thetaCoord k (x.torsionLift ω)) := by
    rw [← mul_le_mul_iff_right₀ (a := v e) (by simp [e, pos_iff_ne_zero]), h_law, h_law]
    exact ho (l + k) hk (l + i ω)
  refine (h_red ω k).left.mpr ?_
  simpa [v.mem_maximalIdeal_iff, hp, one_le_div₀, h_ne, pos_iff_ne_zero] using h_le

/-- Good reduction along an arc. Let `α` be a map to `S` from the spectrum of the valuation ring of
`v`, where `ρ : 𝓞 E → v.valuationSubring` agrees with the complex embedding `Φ v₀` of `E` and the
prime of `𝓞 E` below the maximal ideal is good for `D`. Let each bundle `c ω` be a linear system,
and let the theta coordinates of the level point `ω` of `x` be homogeneous coordinates of the
generic point of `α` for `c ω`. Then at the closed point of `α` the bundles `c` cut out some set `Z`
(`New.Variety.ThetaNull.IsCutOutAt`): in each chart, the ideal of `Z` is cut out by the affine
coordinates there, with ranks `thetaRanks`. Also, their charts cover that point in the pattern of
the largest theta constants (`New.Variety.ThetaNull.HasPeakCharts`): for each `s` some `o` puts it
in chart `k` of `c l` whenever `l + k` is `o`, `-o` or `s - o`. -/
lemma exists_isCutOutAt_and_hasPeakCharts {E V : Type} [Field E] [CMBase E] [FinComplexSpace V]
    {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)
    {v : Valuation ℂ NNReal} {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (h_goodAt : D.IsGoodAt (comap ρ (maximalIdeal v.valuationSubring))) {S : Scheme}
    {α : Spec (.of v.valuationSubring) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ ω : D.levelTorsion, (c ω).IsHomogeneousCoords (specMap v.valuationSubring.subtype ≫ α)
      fun j : D.dualTorsion ↦ x.thetaCoord j (x.torsionLift ω)) :
    (∃ Z : Set (D.dualTorsion → ResidueField v.valuationSubring),
      IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) c
        (specMap (residue v.valuationSubring) ≫ α) Z) ∧
    HasPeakCharts c (specMap (residue v.valuationSubring) ≫ α) := by
  -- Over the local ring each level point lies in one chart `i ω`. Its transition functions `p ω`
  -- are integral coordinates of the theta vector and reduce to coordinates of the closed point.
  obtain ⟨h_good, hvT⟩ := x.hasGoodReduction_and_val_card_eq_one hρ h_goodAt
  choose i hi using fun ω : D.levelTorsion ↦ (c ω).exists_landsIn α
  let p (ω : D.levelTorsion) (j : D.dualTorsion) : v.valuationSubring :=
    (c ω).transition (i ω) j (.of _) α
  -- the complex point of the arc lands in the chart `i ω`, so its coordinate `i ω` is a unit
  have h_ne (ω : D.levelTorsion) : x.thetaCoord (i ω) (x.torsionLift ω) ≠ 0 :=
    ((hx ω (i ω)).left.mp ((hi ω).comp _)).ne_zero
  have hp (ω : D.levelTorsion) (j : D.dualTorsion) :
      (p ω j : ℂ) = x.thetaCoord j (x.torsionLift ω) / x.thetaCoord (i ω) (x.torsionLift ω) := by
    -- `p ω j`, seen in `ℂ`, is the transition function at the complex point of the arc
    have h_value :
        (c ω).transition (i ω) j (.of ℂ) (specMap v.valuationSubring.subtype ≫ α) = (p ω j : ℂ) :=
      (hc ω).isRegularOn_transition (i ω) j (CommRingCat.ofHom v.valuationSubring.subtype) α (hi ω)
    simp [← h_value, (hx ω (i ω)).right j (h_ne ω).isUnit, div_eq_mul_inv]
  have h_red (ω : D.levelTorsion) :
      (c ω).IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j ↦ residue v.valuationSubring (p ω j) := by
    -- at the closed point the transition functions are the residues of `p ω`
    have h_value (j : D.dualTorsion) : residue v.valuationSubring (p ω j) =
        (c ω).transition (i ω) j (.of _) (specMap (residue v.valuationSubring) ≫ α) :=
      ((hc ω).isRegularOn_transition (i ω) j (CommRingCat.ofHom (residue _)) α (hi ω)).symm
    rw [funext h_value]
    exact (hc ω).isHomogeneousCoords_transition ((hi ω).comp _)
  -- Any theta vector is made integral by dividing by a coordinate `m z` of largest valuation.
  have h_max (z : V) : ∃ m : D.dualTorsion, ∀ t : D.dualTorsion,
    v (x.thetaCoord t z) ≤ v (x.thetaCoord m z) :=
    Finite.exists_max _
  choose m hm using h_max
  -- otherwise every coordinate has valuation at most `v 0 = 0`, so the theta vector is zero
  have hm_ne (z : V) : x.thetaCoord (m z) z ≠ 0 := fun h_zero ↦
    x.thetaCoord_vector_ne_zero z (by simpa [h_zero, funext_iff] using hm z)
  let q (z : V) (j : D.dualTorsion) : v.valuationSubring :=
    ⟨x.thetaCoord j z / x.thetaCoord (m z) z, by simp [div_le_one_of_le₀, hm]⟩
  have hq (z : V) : IsIntegralCoords (fun t : D.dualTorsion ↦ x.thetaCoord t z) (q z) :=
    ⟨x.thetaCoord (m z) z, fun j ↦ rfl, m z, by simp [q, hm_ne]⟩
  have hp_integral (ω : D.levelTorsion) :
      IsIntegralCoords (fun t : D.dualTorsion ↦ x.thetaCoord t (x.torsionLift ω)) (p ω) :=
    ⟨x.thetaCoord (i ω) (x.torsionLift ω), hp ω, i ω, by simp [hp, h_ne]⟩
  exact ⟨⟨_, x.isCutOutAt_reduction residue_surjective h_good hq hp_integral h_red⟩,
    hasPeakCharts_of_hasGoodReduction x h_good hvT i p h_ne hp h_red⟩
variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : Subalgebra (𝓞 E) E}

/-- A parameter is an analytic family together with a point of the space containing its domain. -/
abbrev FamilyParameter (D : PEL E) : Type := AnalyticFamily D × BallBase D.Index

/-- The theta torus of the family `a.1` at the point `a.2`. -/
abbrev FamilyParameter.torus (a : FamilyParameter D) :
    ThetaTorus D a.1.frame (a.1.reflection a.2) (BallFibre E D.Index) :=
  a.1.torus a.2

/-- The theta coordinates of the level point `ω` of the theta torus at the parameter `a`. -/
abbrev FamilyParameter.levelCoords (a : FamilyParameter D) (ω : D.levelTorsion)
    (j : D.dualTorsion) : ℂ :=
  a.torus.thetaCoord j (a.torus.torsionLift ω)

/-- For a parameter `a` and a level point `ω`, some complex point `t` of projective space over `R`
lies over the complex point `specOver R ℂ` of `Spec R` and has the theta coordinates of `ω` at `a`
as homogeneous coordinates for the hyperplane bundle. -/
lemma exists_isHomogeneousCoords_levelCoords (R : Subalgebra (𝓞 E) E) (ω : D.levelTorsion)
    (a : FamilyParameter D) :
    ∃ t : Spec (.of ℂ) ⟶ ProjSpace D.dualTorsion ⨯ Spec (.of R), t ≫ prod.snd = (specOver R ℂ).hom ∧
      ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords t (a.levelCoords ω) := by
  obtain ⟨j, hj⟩ : ∃ j : D.dualTorsion, a.levelCoords ω j ≠ 0 :=
    Function.ne_iff.mp (a.torus.thetaCoord_vector_ne_zero _)
  exact exists_isHomogeneousCoords (specOver R ℂ).hom hj.isUnit

/-- The complex point of projective space over `R` whose homogeneous coordinates are the theta
coordinates of the level point `ω` at the parameter `a`. -/
def levelPoint (R : Subalgebra (𝓞 E) E) (ω : D.levelTorsion) (a : FamilyParameter D) :
    specOver R ℂ ⟶ Over.mk (prod.snd : ProjSpace D.dualTorsion ⨯ Spec (.of R) ⟶ Spec (.of R)) :=
  homMk (exists_isHomogeneousCoords_levelCoords R ω a).choose
    (exists_isHomogeneousCoords_levelCoords R ω a).choose_spec.1

/-- The theta coordinates of the level point `ω` at `a` are homogeneous coordinates of
`levelPoint R ω a`. -/
lemma isHomogeneousCoords_levelPoint (ω : D.levelTorsion) (a : FamilyParameter D) :
    ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords (levelPoint R ω a).left
      (a.levelCoords ω) :=
  (exists_isHomogeneousCoords_levelCoords R ω a).choose_spec.2

/-- The reduced closure, in a product of projective spaces over `R` indexed by the level torsion,
of the theta coordinates of the level points at the parameters `y b`. -/
abbrev ThetaClosure [Fintype D.levelTorsion] (R : Subalgebra (𝓞 E) E) {B : Type}
    (y : B → FamilyParameter D) : Type 1 :=
  ReducedClosure fun (ω : D.levelTorsion) (b : B) ↦ levelPoint R ω (y b)

namespace ThetaClosure

section AnyParameters

variable [Fintype D.levelTorsion] {B : Type} {y : B → FamilyParameter D} (C : ThetaClosure R y)

/-- The hyperplane bundle of the factor `ω`, pulled back to the closure. -/
abbrev coordBundle (ω : D.levelTorsion) : LineBundle C.scheme.left D.dualTorsion :=
  ((hyperplaneBundle D.dualTorsion).pull prod.fst).pull (C.proj ω).left

/-- The complex point of the closure at the parameter `y b`. -/
abbrev complexPoint (b : B) : Spec (.of ℂ) ⟶ C.scheme.left := (C.point b).left

/-- The structure map of the closure to `Spec (𝓞 E)`. -/
abbrev toIntegers : C.scheme.left ⟶ Spec (.of (𝓞 E)) := C.scheme.hom ≫ specMap (algebraMap (𝓞 E) R)

lemma isLinearSystem_coordBundle (ω : D.levelTorsion) : (C.coordBundle ω).IsLinearSystem :=
  (isLinearSystem_hyperplaneBundle.pull _).pull _

/-- The theta coordinates of the level point `ω` at the parameter `y b` are homogeneous
coordinates of the complex point at `b` for the bundle of the factor `ω`. -/
lemma isHomogeneousCoords_complexPoint (b : B) (ω : D.levelTorsion) :
    (C.coordBundle ω).IsHomogeneousCoords (C.complexPoint b) ((y b).levelCoords ω) := by
  -- The bundle is pulled back along the projection to the factor `ω`, which sends the point at `b`
  -- to `levelPoint R ω (y b)`.
  rw [IsHomogeneousCoords.pull_iff, ← comp_left, C.point_comp_proj]
  exact isHomogeneousCoords_levelPoint ω (y b)

/-- The morphism `C.scheme.hom` has a projective embedding, obtained via `C.incl` into a product of
projective spaces. -/
instance hasProjEmbedding : HasProjEmbedding C.scheme.hom :=
  HasProjEmbedding.of_isClosedImmersion_pi C.incl (h := fun _ ↦ ⟨isProjEmbedding_projSpace⟩)

/-- The product of the bundles `C.coordBundle ω` over all `ω` embeds the closure in projective
space over `R`. -/
lemma isProjEmbedding_pi_coordBundle : (pi C.coordBundle).IsProjEmbedding C.scheme.hom :=
  isProjEmbedding_pi C.proj (fun _ ↦ isProjEmbedding_projSpace) C.hom_ext

variable [IsNoetherianRing R] {κ : Type} [Finite κ] {j : κ → B}

/-- Let `R` be a noetherian `𝓞 E`-subalgebra of the CM field `E`, with the PEL data `D` good at its
maximal ideals. If finitely many points `j i` are dense in the closure `C`, then every point `z`
specialises to the centre of an arc through one of them, and the arc lies over a good prime. -/
lemma exists_arc_isGoodAt (hR_good : IsGoodOver D R)
    (h_dense : IsDenseFamily fun i : κ ↦ C.complexPoint (j i)) (z : C.scheme.left) :
    ∃ (i : κ) (v : Valuation ℂ NNReal) (α : Spec (.of v.valuationSubring) ⟶ C.scheme.left),
      specMap v.valuationSubring.subtype ≫ α = C.complexPoint (j i) ∧
      z ⤳ α (closedPoint v.valuationSubring) ∧
      D.IsGoodAt
        ((maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom) := by
  -- By properness `z` specialises to a point `w` over a maximal ideal `m` of `R`.
  have h_noeth : IsLocallyNoetherian C.scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  obtain ⟨m, hm, hzm⟩ := (C.scheme.hom z).asIdeal.exists_le_maximal (C.scheme.hom z).isPrime.ne_top
  obtain ⟨w, hzw, hw⟩ : ∃ w : C.scheme.left, z ⤳ w ∧ C.scheme.hom w = ⟨m, hm.isPrime⟩ :=
    C.scheme.hom.isClosedMap.specializingMap
      ((PrimeSpectrum.le_iff_specializes _ ⟨m, hm.isPrime⟩).mp hzm)
  -- An arc from one of the dense complex points `j i` has `w` as its closed point.
  obtain ⟨i, v, α, hα, rfl⟩ := exists_valuative_arc_of_isDenseFamily _ h_dense w
  refine ⟨i, v, α, hα, hzw, ?_⟩
  -- The ideal in question is the prime of `𝓞 E` below `m`.
  have h_ideal :
      (maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom =
        (C.scheme.hom (α (closedPoint v.valuationSubring))).asIdeal.comap (algebraMap (𝓞 E) R) :=
    congrArg (fun f ↦ (f (closedPoint _)).asIdeal) (Spec.map_preimage (α ≫ C.toIntegers))
  rw [h_ideal, hw]
  exact hR_good m hm

/-- The family `X` over the closure has the theta tori as fibres: at each point `b` there is a model
of the fibre on the torus at `y b` whose theta coordinates are those of the torus. -/
def HasThetaFibres (X : ThetaFamily D C.scheme.left C.toIntegers) : Prop :=
  ∀ b : B, X.IsModelledOn (C.complexPoint b) (y b).torus

/-- Let `R` be a noetherian `𝓞 E`-subalgebra of the CM field `E`, the localisation of `𝓞 E` at `M`,
with the PEL data `D` good at its maximal ideals. Let `C` be the reduced closure, in a product over
the level torsion of projective spaces over `R`, of the theta coordinates of the level points at the
parameters `y b`. If the complex points of `C` at finitely many parameters `y (j i)` are dense, then
there is a theta family `X` over `C` (via its structure map to `Spec 𝓞 E`) such that for every `b`
the fibre at the complex point `b` has a model on the theta torus at `y b` with the same theta
coordinates. -/
lemma exists_hasThetaFibres (M : Submonoid (𝓞 E)) [IsLocalization M R] (hR_good : IsGoodOver D R)
    (h_dense : IsDenseFamily fun i : κ ↦ C.complexPoint (j i)) :
    ∃ X : ThetaFamily D C.scheme.left C.toIntegers, C.HasThetaFibres X := by
  -- Apply `exists_thetaFamily_of_points`, using good reduction along the arcs `α z`, whose closed
  -- points are `t z`.
  have h_noeth : IsLocallyNoetherian C.scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  have h_base (b : B) (c : 𝓞 E) :
      (Spec.preimage (C.complexPoint b ≫ C.toIntegers)).hom c = Φ v₀ c.val := by
    -- after unfolding, both sides are the embedding of `𝓞 E` in `ℂ` through `R`
    simp [complexPoint, toIntegers]
    rfl
  choose i v α hα h_spec h_good using C.exists_arc_isGoodAt hR_good h_dense
  let t (z : C.scheme.left) : Spec (.of (ResidueField (v z).valuationSubring)) ⟶ C.scheme.left :=
    specMap (residue (v z).valuationSubring) ≫ α z
  have h_red (z : C.scheme.left) :
      (∃ Z, IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm)
        C.coordBundle (t z) Z) ∧
        HasPeakCharts C.coordBundle (t z) := by
    refine exists_isCutOutAt_and_hasPeakCharts (y (j (i z))).torus ?_ (h_good z)
      C.isLinearSystem_coordBundle ?_
    · simpa [← hα z] using h_base (j (i z))
    · simpa only [hα z] using C.isHomogeneousCoords_complexPoint (j (i z))
  have h_closed (z : C.scheme.left) :
      z ⤳ t z (closedPoint (ResidueField (v z).valuationSubring)) := by
    have h_spec_z : z ⤳ α z (closedPoint (v z).valuationSubring) := h_spec z
    rwa [← comap_closedPoint (residue _)] at h_spec_z
  obtain ⟨hβ_unit, hT_unit⟩ := isUnit_star_sub_and_card_of_isGoodOver hR_good
  refine exists_thetaFamily_of_points j h_dense
    (IsPreimmersion.of_isLocalization M).instMonoScheme h_base C.isLinearSystem_coordBundle
    C.isProjEmbedding_pi_coordBundle C.isHomogeneousCoords_complexPoint hβ_unit hT_unit
    (fun z ↦ ⟨_, inferInstance, inferInstance, t z, h_closed z, (h_red z).left⟩) fun z s ↦ ?_
  -- A chart is open, so it holds `z` once it holds the closed point of the arc.
  obtain ⟨o, ho⟩ : ∃ o : D.dualTorsion, ∀ l k : D.dualTorsion, l + k ∈ [o, -o, s - o] →
      LandsIn (t z) ((C.coordBundle ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).opens k) :=
    (h_red z).right s
  have h_index (a : D.dualTorsion) (ha : a ∈ [o, -o, s - o]) :
    IsNonvanishingIndex C.coordBundle z a :=
    fun l k hk ↦ (h_closed z).mem_open (LineBundle.opens ..).isOpen
      (landsIn_iff_mem.mp (ho l k (by rwa [hk])))
  exact ⟨o, h_index o (by simp), h_index (-o) (by simp), h_index (s - o) (by simp)⟩

end AnyParameters

variable [Fintype D.levelTorsion] (C : ThetaClosure R (id : FamilyParameter D → FamilyParameter D))

/-- In an analytic family `F` the point of the closure depends holomorphically on the parameter. -/
lemma holomorphicAt_complexPoint {F : AnalyticFamily D} ⦃b : BallBase D.Index⦄ (hb : b ∈ F.domain) :
    HolomorphicAt (fun b' : BallBase D.Index ↦ C.complexPoint (F, b')) b := by
  -- After scaling by `u b' ≠ 0` the theta coordinates are analytic in `b'`.
  obtain ⟨u, hu, hu_ne⟩ := F.exists_analytic_thetaCoord hb
  -- The coordinates of the point at `b'` in the product of the bundles are the products over `ω`
  -- of the scaled theta coordinates of the level points `ω`.
  let coords (b' : BallBase D.Index) (k : D.levelTorsion → D.dualTorsion) : ℂ :=
    ∏ ω : D.levelTorsion, (u b' • FamilyParameter.levelCoords (F, b') ω) (k ω)
  have h_analytic (k : D.levelTorsion → D.dualTorsion) : AnalyticAt ℂ (fun b' ↦ coords b' k) b :=
    Finset.analyticAt_fun_prod _ fun ω _ ↦
      (hu ..).comp₂ analyticAt_id (F.analyticAt _ hb (toRealVectors (ratLift F.frame ω.1)))
  refine .of_isHomogeneousCoords C.isProjEmbedding_pi_coordBundle h_analytic
    (hu_ne.mono fun b' h_unit ↦ ?_) fun _ ↦ Over.w _
  exact .pi (w := (·)) fun ω ↦ (C.isHomogeneousCoords_complexPoint (F, b') ω).smul h_unit

/-- Let `m a` be a model of the fibre of `X` at the parameter `a` on the theta torus at `a`, whose
theta functions `(m a).θ` are those of the torus (`hθ`). Then for a point `b` of the domain of an
analytic family `F`, the uniformisations `(m (F, b')).uniformisation` of the fibres, followed by the
maps to the total space, are holomorphic in the parameter `b'` and the fibre variable together. -/
lemma holomorphicAt_uniformisation {X : ThetaFamily D C.scheme.left C.toIntegers}
    (m : ∀ a : FamilyParameter D, TorusModel (X := X) (C.complexPoint a) a.torus.toPeriodMap)
    (hθ : ∀ a : FamilyParameter D,
      (m a).θ = fun (z : BallFibre E D.Index) (μ : D.dualTorsion) ↦ a.torus.thetaCoord μ z)
    (F : AnalyticFamily D) (b : BallBase D.Index) (hb : b ∈ F.domain) (z : BallFibre E D.Index) :
    HolomorphicAt (fun q : BallBase D.Index × BallFibre E D.Index ↦
      atGeneric (m (F, q.1)).uniformisation.expMap q.2 ≫
        (ThetaObject.toFamily (X := X) (C.complexPoint (F, q.1))).left) (b, z) := by
  -- Both the theta coordinates on the fibre and the coordinates of the base point are holomorphic.
  obtain ⟨u, hu, hu_ne⟩ := F.exists_analytic_thetaCoord hb
  obtain ⟨q, hq, hq_lifts⟩ := (C.holomorphicAt_complexPoint hb).exists_isHomogeneousCoords
    C.isProjEmbedding_pi_coordBundle.isLinearSystem
  refine .of_isHomogeneousCoords (b := (specOver R ℂ).hom)
    (X.embeds.mul C.isProjEmbedding_pi_coordBundle)
    (fun _ ↦ (hu ..).mul ((hq _).comp analyticAt_fst))
    (((hq_lifts.and hu_ne).prod_inl_nhds _).mono fun w ⟨h_base, h_unit⟩ ↦ .mul ?_ ?_)
    fun _ ↦ by simp [complexPoint]
  · -- the bundle of a fibre is `X.lineBundle` pulled back along the map of the fibre to the total
    -- space
    simpa [hθ, lineBundle, IsHomogeneousCoords.pull_iff] using
      ((m _).hasThetaCoords.hasFieldCoords _).smul h_unit
  · simpa [IsHomogeneousCoords.pull_iff] using h_base

variable [IsDedekindDomain R] (M : Submonoid (𝓞 E)) [IsLocalization M R]

include M in
/-- Let `R` be a Dedekind domain, the localisation of `𝓞 E` at `M`, with `D` good at its maximal
ideals. Parameters `x = (F, b)` and `x'` whose moduli points `F.ballPoint 0 (b, 0)` are isomorphic
at level `D.level` (by `z`, which lies in the level group `levelGU D.Index D.level` and matches
their reflections) have the same point in the closure. -/
lemma point_eq_of_isLevelIso (hR_good : IsGoodOver D R) {x x' : FamilyParameter D}
    {z : GL D.Index E}
    (h_iso : (x.fst.ballPoint 0 (x.snd, 0) : ModuliPoint E D.Index 0).IsLevelIso
      (levelGU D.Index D.level) z (x'.fst.ballPoint 0 (x'.snd, 0))) :
    C.point x = C.point x' := by
  -- Compare the models of the two fibres in the family over the closure of these two parameters.
  obtain ⟨C'⟩ : Nonempty (ThetaClosure R ![x, x']) := inferInstance
  obtain ⟨X, hX⟩ := C'.exists_hasThetaFibres (j := id) M hR_good C'.isSeparatingFamily.right
  choose m _ using hX
  have h_eq : C'.point 0 = C'.point 1 := by
    -- `h_pt`: by the level isomorphism, the models `m 0` and `m 1` give the same point of the
    -- fibre power.
    have h_pt : pointOf _ _ = pointOf _ _ :=
      (ThetaFamily.IsPointOf.eq_iff (𝔪 := 1) ⟨m 0, rfl⟩ ⟨m 1, rfl⟩).mpr
        ⟨z, levelGU_inf_one.ge h_iso.mem_level, h_iso.reflection_eq, h_iso.sub_mem_lattice⟩
    -- The two points are the images in the base of one point of the fibre power.
    have h_base : C'.complexPoint 0 = C'.complexPoint 1 := by
      simpa only [pointOf_hom] using h_pt =≫ Over.hom _
    exact OverMorphism.ext h_base
  -- `C` and `C'` have the same factors, and the points of `C` are determined by their projections
  have h_proj (ω : D.levelTorsion) : C.point x ≫ C.proj ω = C.point x' ≫ C.proj ω := by
    simpa using h_eq =≫ C'.proj ω
  exact C.hom_ext h_proj

/-- The point `b` of the domain of `F` is generic: the point of the closure at `b` specialises to
the points at all parameters in the domain of `F`. -/
def IsGenericParameter (F : AnalyticFamily D) (b : BallBase D.Index) : Prop :=
  b ∈ F.domain ∧
    ∀ b' ∈ F.domain, C.complexPoint (F, b) (closedPoint ℂ) ⤳ C.complexPoint (F, b') (closedPoint ℂ)

include M in
/-- The generic points of finitely many analytic families are dense in the closure. -/
lemma exists_finite_isDenseFamily (hR_good : IsGoodOver D R) :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → FamilyParameter D),
      (∀ i : ι, C.IsGenericParameter (a i).fst (a i).snd) ∧
      IsDenseFamily fun i : ι ↦ C.complexPoint (a i) := by
  -- Every moduli point is isomorphic at level `D.level` to a point of one of finitely many
  -- families.
  obtain ⟨ι, f, hι, h_rep⟩ := ModuliPoint.exists_finite_analyticFamily_isLevelIso D 0
    D.level_ne_zero
  choose b hb h_generic using fun i : ι ↦ exists_generic_member C.scheme.hom (f i).domain.isOpen
    (f i).isConnected C.holomorphicAt_complexPoint
  refine ⟨ι, hι, fun i ↦ (f i, b i), fun i ↦ ⟨hb i, h_generic i⟩, fun p ↦ ?_⟩
  refine C.isSeparatingFamily.right.induction_on p isClosed_closure fun x ↦ ?_
  obtain ⟨i, a, ha, z, h_iso⟩ := h_rep (x.fst.ballPoint 0 (x.snd, 0))
  have h_pt : C.point x = C.point (f i, a.1) :=
    C.point_eq_of_isLevelIso M hR_good (z := z) ⟨h_iso.mem_level, h_iso.reflection_eq, nofun⟩
  simpa [h_pt] using closure_mono (by simp) (h_generic i _ ha.1).mem_closure

/-- Let `X` have the theta tori as fibres and `a` be a generic parameter. Let `α` be an arc whose
generic point is the complex point at `a` and whose closed point lies over a prime good for `D`.
Then some open `U` through which `α` factors is smooth of relative dimension `card D.Index - 1`
over `Spec R`. -/
lemma exists_smooth_near_arc {X : ThetaFamily D C.scheme.left C.toIntegers}
    (hX : C.HasThetaFibres X)
    {a : FamilyParameter D} (ha : C.IsGenericParameter a.fst a.snd) {v : Valuation ℂ NNReal}
    {α : Spec (.of v.valuationSubring) ⟶ C.scheme.left}
    (hα : specMap v.valuationSubring.subtype ≫ α = C.complexPoint a)
    (h_good : D.IsGoodAt
      ((maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom)) :
    ∃ U : C.scheme.left.Opens, LandsIn α U ∧
      SmoothOfRelativeDimension (Fintype.card D.Index - 1) (U.ι ≫ C.scheme.hom) := by
  -- The family is an immersion at the generic point, and `card D.Index - 1` bounds the dimension
  -- of the tangent space at the closed point.
  obtain ⟨F, b⟩ := a
  obtain ⟨hb, h_generic⟩ := ha
  choose m hθ using hX
  have h_imm : IsHolomorphicImmersionAt (fun b' : BallBase D.Index ↦ C.complexPoint (F, b')) b :=
    F.isHolomorphicImmersionAt_of_holomorphicAt (fun b' ↦ m (F, b')) hb
      (C.holomorphicAt_uniformisation m hθ F b hb)
  -- near `b`, the points along `F` are specialisations of the point at `b` (`h_generic`)
  refine exists_landsIn_smoothOfRelativeDimension (ϑ := residue _) C.scheme.hom h_imm hα
    (fun _ ↦ Over.w _)
    (algebraMap_injective ..) ((F.domain.isOpen.eventually_mem hb).mono h_generic)
    fun _ τ h_reduction h_over ↦ ?_
  -- The model of the generic fibre extends along the arc, so
  -- `finrank_tangent_le_card_index_sub_one` applies.
  obtain ⟨m', -⟩ := (m (F, b)).exists_torusModel_of_isPullbackAlong hα
  refine finrank_tangent_le_card_index_sub_one h_reduction ?_ m'.fullStructure
    (m'.hasSpanningCoords_of_specMap_comp_eq (residue _) rfl) rfl ?_
  · simpa [← comap_ker, ker_residue, ThetaObject.baseHom] using h_good
  · simp [ThetaObject.baseHom, toIntegers, reassoc_of% h_over, comp_assoc]

end ThetaClosure

/-- Existence of the universal family. Let `R` be the localisation of `𝓞 E` at a submonoid of
non-zero-divisors, and let `D` be good (`New.PEL.IsGoodAt`) at the contraction to `𝓞 E` of every
maximal ideal of `R`. Then there is a theta family (an abelian scheme with `𝓞 E`-action, a line
bundle with point-separating coordinates and level points) over an `R`-scheme `S`, projective and
smooth of relative dimension `card D.Index - 1`. It comes with a dense set of complex points indexed
by pairs of an analytic family of tori `f` and a parameter `b`, at which the fibres are uniformised
by the tori, holomorphically in `b` on the domain of `f`. -/
theorem nonempty_universalFamily {M : Submonoid (𝓞 E)} [IsLocalization M R]
    (hM_le : M ≤ nonZeroDivisors (𝓞 E)) (hR_good : IsGoodOver D R) :
    Nonempty (UniversalFamily D R) := by
  -- The base is the closure `C` of the theta coordinates of the level points at all parameters.
  -- Finitely many generic points are dense in it, so it carries a family `X`. It is smooth near
  -- each of the arcs `α z`, and these neighbourhoods cover it.
  have h_finite : Finite D.levelTorsion := finite_torsionBy ⟨_, by simp [D.level_ne_zero]⟩
  have h_fintype := Fintype.ofFinite D.levelTorsion
  have h_dedekind : IsDedekindDomain R := IsLocalization.isDedekindDomain (𝓞 E) hM_le R
  obtain ⟨C⟩ : Nonempty (ThetaClosure (D := D) R id) := inferInstance
  obtain ⟨ι, hι, a, h_generic, h_dense⟩ := C.exists_finite_isDenseFamily M hR_good
  obtain ⟨X, hX⟩ := C.exists_hasThetaFibres M hR_good h_dense
  choose i v α hα h_spec h_good using C.exists_arc_isGoodAt hR_good h_dense
  choose U hU hU_smooth using fun z : C.scheme.left ↦
    C.exists_smooth_near_arc hX (h_generic (i z)) (hα z) (h_good z)
  have h_cover : ⨆ z, U z = ⊤ :=
    top_unique fun z _ ↦ le_iSup U z ((h_spec z).mem_open (U z).isOpen (hU z ⟨⟩))
  have h_smooth : SmoothOfRelativeDimension (Fintype.card D.Index - 1) C.scheme.hom :=
    HasRingHomProperty.instIsZariskiLocalAtSource.of_iSup_eq_top U h_cover hU_smooth
  choose m hθ using hX
  exact ⟨{ isDedekindDomain := h_dedekind
           base := C.scheme
           family := X
           hasProjEmbedding := C.hasProjEmbedding
           smooth := h_smooth
           obj := C.point
           model := m
           holomorphic := C.holomorphicAt_uniformisation m hθ
           dense := C.isSeparatingFamily.right }⟩

end New.Variety.ThetaNull

end

end GrhPort1

-- Lib.DiscreteSeries.Character.WeylCharacterFormula
section GrhPort2

/-!
# Laurent polynomials on the torus and Weyl's character and dimension formulas

Let `ε : n → ℤˣ` be a family of signs and `K = New.maxCompactU ε` the group of unitary matrices in
the unitary group of `New.signMatrix ε`. Its Weyl group consists of the permutations `w` with
`ε ∘ w = ε`. Laurent polynomials are the elements of `ℂ[n → ℤ]`; they are evaluated on the diagonal
torus by `New.Orbital.torusEval`.

## Main definitions and results

* `New.HCParam.rootProd l r`: the product `∏ (x_a - x_b)` over the pairs with `r (ε a) (ε b)` and
  `l b < l a`, where `r` is `Eq` for the compact roots and `Ne` for the noncompact roots.
  `New.Orbital.rootProd_mem_leadingMonomials` finds its top monomial, whose exponent
  `New.HCParam.lowerCount l r a` counts such `b`.
* `New.Orbital.alternant`, `New.Orbital.IsWeylAntisymm`: the alternants `∑ sgn(w) x ^ (μ ∘ w)` over
  the Weyl group, and functions of the exponent that are antisymmetric.
* `New.HCParam.kTypeChar`: the average over conjugation of the matrix coefficient
  `New.weightMinors ν` (a product of principal minors), divided by `New.HCParam.kTypeNormSq ν`.
* `New.Orbital.weyl_character_kTypeChar`, `New.Orbital.weyl_denominator`: Weyl's character and
  denominator formulas for `K`. The first joins
  `New.Orbital.exists_kTypeChar_diagTorusK_eq_torusEval` (the character is a Laurent polynomial) and
  `New.Orbital.torusEval_rootProd_mul_kTypeChar_eq_alternant` (the formula).
* `New.weyl_dimension_formula`: Weyl's dimension formula for `U(n)`.
* `New.Variety.trace_weylRep`: Weyl's character formula at a tuple `g` of invertible matrices with
  distinct eigenvalues, reduced to the diagonal case `New.weyl_character` by conjugation.

Notions from other files:
* `New.HCParam ε`: integer vectors `n → ℤ`, used as weights and as doubled parameters `l = 2λ`.
* `New.HCParam.lowestKType`: the integer vector `Λ = λ + ρ - 2ρ_c` for a parameter `l = 2λ`, the
  highest weight of the lowest `K`-type. With all signs `1` one has `ρ_c = ρ`.
* `New.weylRep κ e`: the representation of `∏_τ GL(n_τ)` sending `g` to `∏_τ det(g_τ) ^ e_τ` times
  the Schur matrix `New.schur κ g`.

## Relation to the literature

Known result: Weyl character formula for U(n) and products of unitary groups. Here the formula for
`K` is deduced from the one for Schur modules at diagonal matrices (`New.weyl_character`): by
Schur's lemma, normalised means over conjugation of products of principal minors are traces of
twisted Schur modules. The dimension formula is obtained by a limit at 1, and the formula for
`∏_τ GL_a(ℂ)` at elements with distinct eigenvalues by diagonalisation. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

See also `Lib.DiscreteSeries.Character.FormalDegree`.
-/

noncomputable section

namespace New.Orbital

/-!
## Laurent polynomials on the torus, Weyl denominators and alternants

`New.IsKDominant ε (-l) ν` says `ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. `δ` is
`New.HCParam.lowerCount l Eq`, the top exponent of the product over the compact roots.
-/

section LaurentAlternants

open Matrix Finset Int AddMonoidAlgebra UnitAddTorus AddCircle Equiv Function HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

/-- For a tuple `x` of unit complex numbers, the algebra homomorphism from Laurent polynomials to
`ℂ` sending the monomial of exponent `γ` to `∏ x_a ^ γ_a`. -/
def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ :=
  lift ℂ ℂ (n → ℤ)
    { toFun (γ : Multiplicative (n → ℤ)) := ∏ a : n, (x a : ℂ) ^ γ.toAdd a
      map_one' := by simp
      map_mul' := by simp [zpow_add₀, prod_mul_distrib] }

omit [DecidableEq n] in
/-- The value of a Laurent polynomial `P` at `x` is the sum over the exponents `γ` of the
coefficient at `γ` times the monomial `∏ x_a ^ γ_a`. -/
lemma torusEval_eq_sum (x : n → Circle) (P : ℂ[n → ℤ]) :
    torusEval x P = P.coeff.sum fun (γ : n → ℤ) (c : ℂ) ↦ c * ∏ a : n, (x a : ℂ) ^ γ a := by
  simp [torusEval, lift_apply']

/-- The finite set of pairs of indices `(a, b)` with `ε a = 1` and `ε b = -1`. -/
def oppositePairs (ε : n → ℤˣ) : Finset (n × n) :=
  univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)

omit [DecidableEq n] in
lemma mem_oppositePairs {ε : n → ℤˣ} {p : n × n} :
    p ∈ oppositePairs ε ↔ ε p.1 = 1 ∧ ε p.2 ≠ 1 := by
  simp [oppositePairs]

/-- The Laurent polynomial `∑ sgn(w) x ^ (l ∘ w)`, summed over the permutations `w` that preserve
the signs `ε` (the Weyl group of `K`). -/
def alternant (ε : n → ℤˣ) (l : n → ℤ) : ℂ[n → ℤ] :=
  ∑ w : Perm n, if ε ∘ w = ε then AddMonoidAlgebra.single (l ∘ w) w.sign else 0

/-- The function `t` on `ℤⁿ` is antisymmetric under the Weyl group of `K`:
`t (γ ∘ w) = sgn(w) t γ` for the permutations `w` preserving the signs `ε`. -/
def IsWeylAntisymm (ε : n → ℤˣ) (t : (n → ℤ) → ℂ) : Prop :=
  ∀ w : Perm n, ε ∘ w = ε → ∀ γ : n → ℤ, t (γ ∘ w) = w.sign * t γ

/-- The monoid of pairs `(a, P)`, where `P` is a Laurent polynomial with coefficient `1` at `x ^ a`,
all exponents `γ` of `P` are nonnegative, and every `γ` other than `a` has a lower level:
`l ⬝ᵥ γ < l ⬝ᵥ a`. -/
def leadingMonomials (l : n → ℤ) : Submonoid (Multiplicative (n → ℤ) × ℂ[n → ℤ]) where
  carrier :=
    {p : Multiplicative (n → ℤ) × ℂ[n → ℤ] |
      p.2.coeff p.1.toAdd = 1 ∧
      ∀ γ : n → ℤ, p.2.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = p.1.toAdd ∨ l ⬝ᵥ γ < l ⬝ᵥ p.1.toAdd)}
  mul_mem' {a b} := by
    -- An exponent of the product is a sum of exponents of the factors. Levels add, so the sum of
    -- the two top exponents arises in one way only and every other sum has a lower level.
    have h_supp (γ : n → ℤ) (hγ : (a.2 * b.2).coeff γ ≠ 0) :
        ∃ y : n → ℤ, a.2.coeff y ≠ 0 ∧ ∃ z : n → ℤ, b.2.coeff z ≠ 0 ∧ y + z = γ := by
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    simp
    grind [UniqueAdd, add_nonneg, coeff_mul_add_of_uniqueAdd, dotProduct_add,
      dotProduct_add l a.1.toAdd b.1.toAdd]
  one_mem' := by simp [← Finsupp.mem_support_iff]

omit [DecidableEq n] in
lemma mem_leadingMonomials_iff (l : n → ℤ) {a : n → ℤ} {P : ℂ[n → ℤ]} :
    (Multiplicative.ofAdd a, P) ∈ leadingMonomials l ↔
      P.coeff a = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = a ∨ l ⬝ᵥ γ < l ⬝ᵥ a) :=
  Iff.rfl

/-- If `l b < l a`, then `x_a` is the monomial of highest level `l ⬝ᵥ γ` of the binomial
`x_a - x_b`. -/
lemma single_sub_single_mem_leadingMonomials (l : n → ℤ) {a b : n} (h_lt : l b < l a) :
    (Multiplicative.ofAdd (Pi.single a 1),
      (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1 : ℂ[n → ℤ])) ∈ leadingMonomials l := by
  have h_level : l ⬝ᵥ Pi.single b 1 < l ⬝ᵥ Pi.single a 1 := by simpa using h_lt
  refine (mem_leadingMonomials_iff l).2
    ⟨by simp [ne_of_apply_ne (l ⬝ᵥ ·) h_level.ne], fun γ hγ ↦ ?_⟩
  obtain rfl | rfl : γ = Pi.single a 1 ∨ γ = Pi.single b 1 := by
    contrapose! hγ
    simp [hγ.1.symm, hγ.2.symm]
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inl rfl⟩
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inr h_level⟩

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

/-- The Laurent polynomial `∏ (x_a - x_b)` over the pairs `(a, b)` with `r (ε a) (ε b)` and
`l b < l a`. It is a partial Weyl denominator (Vandermonde product) for the order given by `l`. -/
def _root_.New.HCParam.rootProd : ℂ[n → ℤ] :=
  ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a,
    (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)

/-- The number of `b` with `r (ε a) (ε b)` and `l b < l a`. As a function of `a`, it is the exponent
of the product of the first terms `x_a` of the factors of `New.HCParam.rootProd l r`. -/
def _root_.New.HCParam.lowerCount (a : n) : ℤ := (#{b : n | r (ε a) (ε b) ∧ l b < l a} : ℤ)

omit [DecidableEq n] in
lemma _root_.New.HCParam.lowerCount_nonneg (a : n) : 0 ≤ l.lowerCount r a :=
  Nat.cast_nonneg _

omit [DecidableEq n] in
lemma _root_.New.HCParam.lowerCount_le_card (a : n) : l.lowerCount r a ≤ Fintype.card n :=
  Nat.cast_le.2 (card_le_univ _)

/-! ### Top monomials, alternants and class functions -/

/-- Let the level `o` keep the strict order of `l`. Then `l.rootProd r`, the product of
`x_a - x_b` over `r (ε a) (ε b)` and `l b < l a`, is a polynomial whose only monomial of highest
level `o ⬝ᵥ γ` has exponent `l.lowerCount r` (the number of such `b`) and coefficient `1`. -/
lemma rootProd_mem_leadingMonomials (o : n → ℤ) (h_order : ∀ a b : n, l b < l a → o b < o a) :
    (Multiplicative.ofAdd (l.lowerCount r), l.rootProd r) ∈ leadingMonomials o := by
  -- `l.rootProd r` is a product of binomials `x_a - x_b` with `o b < o a`, each with top monomial
  -- `x_a`. The exponents of the `x_a` add up to `l.lowerCount r`, and `leadingMonomials o` is
  -- closed under products.
  have h_exponent : l.lowerCount r =
      ∑ a : n, ∑ b : n with r (ε a) (ε b) ∧ l b < l a, (Pi.single a 1 : n → ℤ) := by
    simp [pi_eq_sum_univ' (l.lowerCount r), lowerCount]
  rw [h_exponent, rootProd]
  simp_rw [ofAdd_sum, prod_mk_prod]
  refine prod_mem fun a _ ↦ prod_mem fun b hb ↦ ?_
  obtain ⟨-, -, h_lt⟩ := mem_filter.1 hb
  exact single_sub_single_mem_leadingMonomials o (h_order a b h_lt)

/-- The value at `x` of `l.rootProd r` is the product of `x a - x b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`. -/
lemma torusEval_rootProd (x : n → Circle) :
    torusEval x (l.rootProd r) =
      ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a, (x a - x b : ℂ) := by
  simp [torusEval, rootProd, Pi.single_apply]

/-- The product `l.rootProd r` of binomials `x_a - x_b` with `l b < l a` does not vanish at a point
of the torus with distinct coordinates. -/
lemma torusEval_rootProd_ne_zero {x : n → Circle} (hx : Injective x) :
    torusEval x (l.rootProd r) ≠ 0 := by
  -- The value is a product of differences `x a - x b` with `l b < l a`, so `a ≠ b`.
  rw [torusEval_rootProd]
  exact prod_ne_zero_iff.2 fun a _ ↦ prod_ne_zero_iff.2 fun b hb ↦
    sub_ne_zero.2 (Circle.coe_injective.ne (hx.ne (by grind)))

/-- The coefficient of `x ^ γ` in the alternant of `ν` is the sum of the signs of the permutations
`w` that preserve `ε` and satisfy `ν ∘ w = γ`. -/
lemma alternant_apply (γ : n → ℤ) :
    (alternant ε ν).coeff γ = ∑ w : Perm n, if ε ∘ w = ε ∧ ν ∘ w = γ then (w.sign : ℂ) else 0 := by
  simp [alternant, ite_and, Finsupp.single_apply, sum_ite]

/-- At a point `x` of the torus, the alternant of `ν` is the determinant of the matrix with
`(a, b)` entry `x a ^ ν b` if `ε a = ε b` and `0` otherwise. -/
lemma torusEval_alternant (x : n → Circle) :
    torusEval x (alternant ε ν) =
      det (Matrix.of fun a b : n ↦ if ε a = ε b then (x a : ℂ) ^ ν b else 0) := by
  calc torusEval x (alternant ε ν)
    _ = ∑ w : Perm n, if ε ∘ w = ε then (w.sign : ℂ) * ∏ a : n, (x a : ℂ) ^ ν (w a) else 0 := by
      simp [alternant, torusEval, apply_ite (lift ℂ ℂ (n → ℤ) _)]
    _ = ∑ w : Perm n, (w.sign : ℂ) * ∏ a : n, if ε a = ε (w a) then (x a : ℂ) ^ ν (w a) else 0 := by
      simp [prod_ite_zero, funext_iff, eq_comm]
    _ = _ := by
      have hdet := Matrix.det_transpose
        (Matrix.of fun a b : n ↦ if ε a = ε b then (x a : ℂ) ^ ν b else 0)
      rw [← hdet, Matrix.det_apply']
      simp only [Matrix.transpose_apply, Matrix.of_apply]

section

omit [DecidableEq n]

@[fun_prop]
lemma continuous_torusEval : Continuous fun x : n → Circle ↦ torusEval x P := by continuity

/-- A Laurent polynomial is determined by its values on the torus. -/
lemma eq_of_torusEval_eq (h_eval : ∀ x : n → Circle, torusEval x P = torusEval x Q) : P = Q := by
  -- On the unit torus the monomials are the characters `mFourier`, which are orthonormal in `L²`,
  -- hence linearly independent.
  have h_indep : LinearIndependent ℂ (mFourier (d := n)) :=
    orthonormal_mFourier.linearIndependent.of_comp _
  have h_value (R : ℂ[n → ℤ]) (t : UnitAddTorus n) :
      Finsupp.linearCombination ℂ mFourier R.coeff t = torusEval (fun a ↦ (t a).toCircle) R := by
    simp [torusEval_eq_sum, Finsupp.sum, Finsupp.linearCombination, mFourier, toCircle_zsmul]
  exact ext (h_indep (ContinuousMap.ext fun t ↦ by rw [h_value, h_value, h_eval]))

/-- Weierstrass approximation on a torus: Laurent polynomials are uniformly dense in the
continuous complex functions on (S¹)ⁿ. -/
lemma denseRange_torusEval :
    DenseRange fun P : ℂ[n → ℤ] ↦ ContinuousMap.mk fun x : n → Circle ↦ torusEval x P := by
  -- Transport the density of the span of the characters `mFourier` on `UnitAddTorus n` along
  -- the homeomorphism with `n → Circle`.
  let φ : UnitAddTorus n ≃ₜ (n → Circle) := .piCongrRight fun _ ↦ homeomorphCircle (by simp)
  let Φ : C(UnitAddTorus n, ℂ) ≃ₜ C(n → Circle, ℂ) := φ.arrowCongr (.refl ℂ)
  -- The characters `mFourier` span a dense subspace.
  refine (Φ.isDenseEmbedding.dense_image.2 fun _ ↦ span_mFourier_closure_eq_top.ge ⟨⟩).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  -- The combination of characters with coefficients `c` becomes the Laurent polynomial `⟨c⟩`.
  refine ⟨⟨c⟩, ContinuousMap.ext fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := φ.surjective x
  have h_apply (g : C(UnitAddTorus n, ℂ)) : Φ g (φ t) = g t := by simp [Φ, Homeomorph.arrowCongr]
  rw [h_apply]
  simp [φ, homeomorphCircle_apply, torusEval_eq_sum, Finsupp.sum, mFourier, toCircle_zsmul]

/-- Permuting the coordinates of the point is the same as permuting the exponents of `P`. -/
lemma torusEval_comp_perm (x : n → Circle) :
    torusEval (x ∘ w) P = torusEval x ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩ := by
  have h_monomial (γ : n → ℤ) : ∏ a : n, (x (w a) : ℂ) ^ γ a = ∏ a : n, (x a : ℂ) ^ γ (w.symm a) :=
    Fintype.prod_equiv w _ _ (by simp)
  simp [torusEval_eq_sum, h_monomial]

/-- Permuting the variables by `w` multiplies the values of `P` on the torus by `c` exactly when
permuting the exponents by `w` multiplies the coefficients of `P` by `c`. -/
lemma torusEval_comp_eq_mul_iff {c : ℂ} :
    (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P) ↔
      ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by
  -- Both sides say that `P` with its exponents permuted by `w` is `c • P`: the left side by
  -- `torusEval_comp_perm` and `eq_of_torusEval_eq`, the right side coefficient by coefficient.
  let P' : ℂ[n → ℤ] := ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩
  have h_coeff (ν : n → ℤ) : P'.coeff ν = P.coeff (ν ∘ w) := rfl
  calc (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P)
    _ ↔ ∀ x : n → Circle, torusEval x P' = torusEval x (c • P) := by simp [torusEval_comp_perm, P']
    _ ↔ P' = c • P := ⟨eq_of_torusEval_eq, fun h _ ↦ by rw [h]⟩
    _ ↔ ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by
      simp [← coeff_inj, Finsupp.ext_iff, h_coeff]

end

/-- Alternants are antisymmetric under the Weyl group of `K`: the coefficient of `x ^ γ` in
`alternant ε ν` is antisymmetric as a function of `γ`. -/
lemma isWeylAntisymm_alternant : IsWeylAntisymm ε (alternant ε ν).coeff := by
  -- By `torusEval_comp_eq_mul_iff` it is enough to permute `x`. This permutes the rows of the
  -- determinant in `torusEval_alternant`, which multiplies it by `w.sign`.
  intro w hw
  refine (torusEval_comp_eq_mul_iff w).1 fun x ↦ ?_
  rw [torusEval_alternant, torusEval_alternant, ← det_permute]
  congr with a b
  simp [show ε (w a) = ε a from congrFun hw a]

/-- Let `K = maxCompactU ε`, and let `diagTorusK x` be the diagonal matrix with entries `x`. If `f`
on the torus and `d` on `K` satisfy `d (y * diagTorusK x * y⁻¹) = f x` for all `y` and `x`, then `f`
is invariant under every permutation `w` of the coordinates that preserves the signs `ε`. -/
lemma apply_comp_perm_of_conj_invariant {w : Perm n} (x : n → Circle) (hw : ε ∘ w = ε)
    {d : maxCompactU ε → ℂ} {f : (n → Circle) → ℂ}
    (h_inv : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = f x) :
    f (x ∘ w) = f x := by
  -- The permutation matrix `y` of `w` lies in `maxCompactU ε` and conjugates `diagTorusK (x ∘ w)`
  -- to `diagTorusK x`.
  let g : GL n ℂ := permMatrixHom.toHomUnits w
  have hw_apply (a : n) : ε (w a) = ε a := congrFun hw a
  have h_form : (g : Matrix n n ℂ)ᴴ * signMatrix ε * g = signMatrix ε := by
    simp [g, ← Matrix.ext_iff, signMatrix, diagonal, Matrix.mul_apply, sum_ite, hw_apply]
  have h_unitary : (g : Matrix n n ℂ)ᴴ * 1 * g = 1 := by
    simp [g, ← Matrix.ext_iff, Matrix.mul_apply, sum_ite, Matrix.one_apply]
  let y : maxCompactU ε := ⟨⟨g, h_form⟩, h_unitary⟩
  have h_conj : y * diagTorusK (x ∘ w) * y⁻¹ = diagTorusK x := by
    ext
    simp [y, g, diagTorus, ← map_inv, diagonal, Matrix.mul_apply, sum_ite]
  rw [← h_inv y, h_conj, ← h_inv 1, one_mul, inv_one, mul_one]

/-- For injective `l`, the product `l.rootProd Ne` of `x a - x b` over `ε a ≠ ε b` and `l b < l a`
(the positive noncompact roots) is, up to a sign that does not depend on `x`, the product of
`x a - x b` over the pairs `oppositePairs ε` with `ε a = 1`, `ε b = -1`. -/
lemma torusEval_rootProd_noncompact {l : HCParam ε} (hl : l.Injective) (x : n → Circle) :
    torusEval x (l.rootProd Ne) =
      (∏ p ∈ oppositePairs ε, if l p.2 < l p.1 then 1 else -1) *
        ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) := by
  -- A pair `(a, b)` with `ε a ≠ ε b` and `l b < l a` lies in `oppositePairs ε` or does so after a
  -- swap, and the swap changes the sign of `x a - x b`.
  let roots : Finset (n × n) := {p | ε p.1 ≠ ε p.2 ∧ l p.2 < l p.1}
  have h_opp (a b : n) : ε a ≠ ε b ↔ (ε a = 1 ↔ ε b ≠ 1) := by
    grind [units_eq_one_or (ε a), units_eq_one_or (ε b)]
  calc torusEval x (l.rootProd Ne)
    _ = ∏ p ∈ roots, (x p.1 - x p.2 : ℂ) :=
      (torusEval_rootProd l _ x).trans (prod_finset_product' roots univ _ (by simp [roots])).symm
    _ = ∏ p ∈ oppositePairs ε, (if l p.2 < l p.1 then 1 else -1) * (x p.1 - x p.2 : ℂ) := by
      refine prod_nbij' (fun p ↦ if ε p.1 = 1 then p else p.swap)
        (fun p ↦ if l p.2 < l p.1 then p else p.swap) ?_ ?_ ?_ ?_ ?_
      -- Each of the five conditions is a case split on the signs and on the order of `l a`, `l b`.
      all_goals
        rintro ⟨a, b⟩
        grind [mem_oppositePairs]
    _ = _ := prod_mul_distrib

/-- For injective `l`, the values of the product `l.rootProd Ne` over the positive noncompact roots
are invariant under the permutations `w` of the coordinates that preserve the signs `ε`. -/
lemma torusEval_rootProd_noncompact_comp {l : HCParam ε} {w : Perm n} (hl : l.Injective)
    (hw : ε ∘ w = ε) (x : n → Circle) :
    torusEval (x ∘ w) (l.rootProd Ne) = torusEval x (l.rootProd Ne) := by
  -- In the formula `torusEval_rootProd_noncompact` the signs do not depend on `x`, and `w` permutes
  -- the pairs of `oppositePairs ε`.
  have hw_apply (a : n) : ε (w a) = ε a := congrFun hw a
  have h_perm : ∏ p ∈ oppositePairs ε, ((x ∘ w) p.1 - (x ∘ w) p.2 : ℂ) =
      ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) :=
    prod_equiv (w.prodCongr w) (by simp [mem_oppositePairs, hw_apply]) (by simp)
  rw [torusEval_rootProd_noncompact hl, torusEval_rootProd_noncompact hl, h_perm]

/-! ### Antisymmetric functions and dominant weights -/

/-- Let `l` be injective and let `δ = l.lowerCount Eq` count, at `a`, the `b` with `ε a = ε b` and
`l b < l a`. For weights `ν` and `ν'` that are monotone in `l` on each class of `ε` (dominant), the
coefficient of the alternant of `ν + δ` at `ν' + δ` is `1` if `ν' = ν` and `0` otherwise. -/
lemma alternant_coeff_of_isKDominant {l : HCParam ε} {ν ν' : n → ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (hν' : IsKDominant ε (-l) ν') :
    (alternant ε (ν + l.lowerCount Eq)).coeff (ν' + l.lowerCount Eq) = if ν' = ν then 1 else 0 := by
  -- Both `ν + δ` and `ν' + δ` are strictly dominant, so `(ν + δ) ∘ w = ν' + δ` forces `w = 1`.
  set δ : n → ℤ := l.lowerCount Eq
  have h_strict {μ : n → ℤ} {i j : n} (hμ : IsKDominant ε (-l) μ) (hε : ε i = ε j)
      (hji : l j < l i) : (μ + δ) j < (μ + δ) i := by
    -- `δ j < δ i`: the indices below `j` are below `i`, and `j` is below `i` but not below itself.
    exact add_lt_add_of_le_of_lt (hμ i j hε (neg_lt_neg hji)) (ofNat_lt.2 (card_lt_card
      ((ssubset_iff_of_subset (by grind)).2 ⟨j, by simp [hε, hji], by simp⟩)))
  rw [alternant_apply, sum_eq_single 1 (fun w _ h_ne ↦ ite_eq_right ?_) (by simp)]
  · simp [comm]
  rintro ⟨hw, h_eq⟩
  -- Let `i` be the moved index of largest `l`, and `w j = i`; `w i` and `j` are moved too.
  obtain ⟨i, hi, h_max⟩ := w.support.exists_max_image l
    (nonempty_of_ne_empty (mt Perm.support_eq_empty_iff.1 h_ne))
  obtain ⟨j, hj⟩ := w.surjective i
  have hwi_ne : w i ≠ i := Perm.mem_support.1 hi
  have hwi : l (w i) < l i :=
    (h_max (w i) (Perm.apply_mem_support.2 hi)).lt_of_ne (hl.ne hwi_ne)
  have hji : l j < l i := (h_max j (by grind [Perm.mem_support])).lt_of_ne (hl.ne (by grind))
  apply lt_irrefl ((ν' + δ) i)
  calc (ν' + δ) i = (ν + δ) (w i) := (congrFun h_eq i).symm
    _ < (ν + δ) i := h_strict hν (congrFun hw i).symm hwi
    _ = (ν' + δ) j := by rw [← h_eq, Function.comp_apply, hj]
    _ < (ν' + δ) i := h_strict hν' (by simpa [hj] using congrFun hw j) hji

/-- Let `l` be injective. Every exponent `γ` can be sorted by a permutation `w` that preserves the
signs `ε`: the exponent `γ ∘ w` is monotone in `l` on each class of `ε`. -/
lemma exists_perm_comp_eq_and_apply_le_apply {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ w : Perm n, ε ∘ w = ε ∧ ∀ a b : n, ε a = ε b → l a ≤ l b → γ (w a) ≤ γ (w b) := by
  -- Order the indices by `l` and let `w` make `γ ∘ w` lexicographically least. An inversion
  -- could be removed by a swap, which makes `γ ∘ w` smaller.
  let : LinearOrder n := LinearOrder.lift' l hl
  obtain ⟨w, hw, h_min⟩ := exists_min_image {w : Perm n | ε ∘ w = ε} (fun w ↦ toLex (γ ∘ w))
    ⟨1, by simp⟩
  simp only [mem_filter_univ] at hw h_min
  refine ⟨w, hw, fun a b hε hab ↦ not_lt.1 fun h_lt ↦ ?_⟩
  have h_swap : ε ∘ ⇑(w * swap a b) = ε := by
    rw [Perm.coe_mul, ← comp_assoc, hw, comp_swap_eq_update]
    simp [hε]
  exact (h_min _ h_swap).not_gt (Pi.lex_desc (f := γ ∘ w) hab h_lt)

omit [DecidableEq n] in
/-- Let `l` be injective and `γ` strictly monotone in `l` on each class of `ε`. Then
`γ - l.lowerCount Eq` is still monotone in `l` on each class (dominant); here `l.lowerCount Eq a`
counts the `b` with `ε a = ε b` and `l b < l a`. -/
lemma isKDominant_sub_lowerCount {l : HCParam ε} (hl : l.Injective) {γ : n → ℤ}
    (h_strict : ∀ a b : n, ε a = ε b → l a < l b → γ a < γ b) :
    IsKDominant ε (-l) (γ - l.lowerCount Eq) := by
  classical
  intro i j hε hji
  -- The indices `b` of the class with `l j ≤ l b < l i` have distinct values `γ b` in
  -- `[γ j, γ i)`, so there are at most `γ i - γ j` of them.
  let below (a : n) : Finset n := {b | ε a = ε b ∧ l b < l a}
  replace hji : l j < l i := by simpa using hji
  have h_maps : Set.MapsTo γ ↑(below i \ below j) ↑(Ico (γ j) (γ i)) := fun _ ↦ by grind
  have h_injOn : Set.InjOn γ ↑(below i \ below j) := fun _ ↦ by grind
  have h_card : #(below i \ below j) ≤ #(Ico (γ j) (γ i)) :=
    card_le_card_of_injOn γ h_maps h_injOn
  have h_sdiff : (#(below i \ below j) : ℤ) = #(below i) - #(below j) := cast_card_sdiff (by grind)
  have h_Ico : (#(Ico (γ j) (γ i)) : ℤ) = γ i - γ j :=
    card_Ico_of_le _ _ (h_strict j i hε.symm hji).le
  change γ j - #(below j) ≤ γ i - #(below i)
  lia

/-- Let `l` be injective and let `l.lowerCount Eq a` count the `b` with `ε a = ε b` and `l b < l a`.
For every exponent `γ` there are an integer `s` and a weight `ν`, monotone in `l` on each class of
`ε` (dominant), such that `t γ = s * t (ν + l.lowerCount Eq)` for every function `t` that is
antisymmetric under the permutations preserving `ε`. -/
lemma exists_sign_isKDominant {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ (s : ℤ) (ν : n → ℤ), IsKDominant ε (-l) ν ∧
      ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq) := by
  by_cases! h_inj : ∃ i j : n, ε i = ε j ∧ γ i = γ j ∧ i ≠ j
  · -- An odd element of the Weyl group fixes `γ`, so `t γ = -t γ`.
    obtain ⟨i, j, hε, hγ, hij⟩ := h_inj
    refine ⟨0, 0, by simp [IsKDominant], fun t ht ↦ ?_⟩
    have h_neg : t γ = -t γ := by
      simpa [show γ ∘ swap i j = γ from funext (apply_swap_eq_self hγ), hij] using
        ht (swap i j) (funext (apply_swap_eq_self hε)) γ
    simpa using self_eq_neg.1 h_neg
  -- Otherwise `γ` is injective on each class of `ε`, and sorting makes it strictly monotone.
  obtain ⟨w, hw, h_mono⟩ := exists_perm_comp_eq_and_apply_le_apply hl γ
  have h_strict (a b : n) (hε : ε a = ε b) (hab : l a < l b) : (γ ∘ w) a < (γ ∘ w) b := by
    refine (h_mono a b hε hab.le).lt_of_ne fun h_eq ↦ hab.ne (congrArg l (w.injective ?_))
    exact h_inj (w a) (w b) ((congrFun hw a).trans (hε.trans (congrFun hw b).symm)) h_eq
  refine ⟨w.sign, γ ∘ w - l.lowerCount Eq, isKDominant_sub_lowerCount hl h_strict, fun t ht ↦ ?_⟩
  rw [sub_add_cancel, ht w hw]
  simp [← mul_assoc, ← cast_mul]

end LaurentAlternants

/-! ## Characters of K-types and Weyl's character formula for K -/

section WeylCharacterK

open Matrix Finset Complex DiscreteSeries Equiv HCParam BlockTriangular

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l ν : HCParam (n := n) ε}

/-- The continuous function `g ↦ (∫ y, New.weightMinors ν (y⁻¹ g y)) / ∫ k, |New.weightMinors ν k|²`
on `K`, for Haar measure of mass one. It is defined for every `ν`. If `l` is injective and `ν` is
dominant for the order of `l`, it is the character of highest weight `ν` on the torus (see
`New.Orbital.weyl_character_kTypeChar`). -/
noncomputable def _root_.New.HCParam.kTypeChar (ν : HCParam ε) : C(maxCompactU ε, ℂ) where
  toFun g := (∫ y : maxCompactU ε, weightMinors ν (y⁻¹ * g * y).1 ∂haarK ε) / ν.kTypeNormSq
  continuous_toFun := by
    -- an integral over the compact group `maxCompactU ε` depends continuously on the parameter `g`
    rw [← (haarK ε).restrict_univ]
    exact (continuous_parametric_integral_of_continuous (by fun_prop (disch :=
      simp [GeneralLinearGroup.det_ne_zero]))
        isCompact_univ).div_const _

/-- Given unitary matrices `g τ` on the blocks `{i | ε i = τ}`, there is an element `y` of `K` whose
matrix is the block diagonal matrix of the `g τ`, reindexed by `n`. Its diagonal blocks are the
`g τ`. -/
lemma exists_maxCompactU_of_blocks
    (g : ∀ τ : ℤˣ, Matrix {i : n // ε i = τ} {i : n // ε i = τ} ℂ)
    (h : ∀ τ : ℤˣ, (g τ)ᴴ * g τ = 1) :
    ∃ y : maxCompactU ε,
      (y : Matrix n n ℂ) = reindex (sigmaFiberEquiv ε) (sigmaFiberEquiv ε) (blockDiagonal' g) ∧
        (y : Matrix n n ℂ).toSquareBlock ε = g := by
  let e : (Σ τ : ℤˣ, {i : n // ε i = τ}) ≃ n := sigmaFiberEquiv ε
  let y : Matrix n n ℂ := reindex e e (blockDiagonal' g)
  have h_block : y ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.2 (by simp +contextual [y, e, sigmaFiberEquiv, blockDiagonal'_apply_ne])
  -- `y` is unitary and commutes with `signMatrix ε`, so it preserves the form
  have h_unitary : yᴴ * y = 1 := by simp [y, ← blockDiagonal'_mul, h, ← Pi.one_def]
  have h_form : yᴴ * signMatrix ε * y = signMatrix ε := by
    rw [Commute.right_comm (h_block _ rfl), h_unitary, one_mul]
  refine ⟨⟨U.of IsHermitianInvolution.isUnit y h_form, mem_maxCompactU.2 h_block⟩, rfl, ?_⟩
  change (y.submatrix e e).blockDiag' = g
  simp [y]

omit [DecidableEq n] in
/-- Let `q τ` enumerate the block `{i | ε i = τ}` by increasing `l`, and let `ν` be dominant:
`ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. Then on each block, read by decreasing `l`, the weight
`ν` is a constant `e τ` plus the partition `New.diagramWeight` of `κ`: its value at `(τ, k)` is the
sum of `κ τ h` for `k < h < N τ`, where `N τ = rankAt _ τ` is the size of the block. -/
lemma exists_eq_const_add_partition (hν : IsKDominant ε (-l) ν)
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b) :
    ∃ (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      ∀ (τ : ℤˣ) (k : ℕ) (hk : k < Fintype.card {i : n // ε i = τ}),
        ν (q τ (Fin.rev ⟨k, hk⟩)) =
          e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, k) := by
  -- `g τ` lists the values of `ν` on the block, and `κ τ` their successive differences.
  let g (τ : ℤˣ) (k : ℕ) : ℤ := (List.ofFn fun i ↦ ν (q τ i.rev)).getD k 0
  let κ (τ : ℤˣ) (k : ℕ) : ℕ := (g τ (k - 1) - g τ k).toNat
  let μ : ℤˣ × ℕ →₀ ℕ := diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ
  -- `μ (τ, k)` is the sum of the later differences, which telescopes by induction on `k`.
  refine ⟨κ, fun τ ↦ g τ 0 - μ (τ, 0), fun τ k hk ↦ ?_⟩
  have h_value (j : ℕ) (hj : j < Fintype.card {i : n // ε i = τ}) :
      g τ j = ν (q τ (Fin.rev ⟨j, hj⟩)) := by simp [g, hj]
  rw [← h_value k hk]
  induction k with
  | zero => ring
  | succ k ih =>
    have hk' : k < Fintype.card {i : n // ε i = τ} := by omega
    have h_sign : ε (q τ (Fin.rev ⟨k + 1, hk⟩)) = ε (q τ (Fin.rev ⟨k, hk'⟩)) :=
      (q τ _).2.trans (q τ _).2.symm
    have h_lt : l (q τ (Fin.rev ⟨k + 1, hk⟩)) < l (q τ (Fin.rev ⟨k, hk'⟩)) :=
      (hq τ _ _).2 (Fin.rev_lt_rev.2 k.lt_succ_self)
    have h_antitone : g τ (k + 1) ≤ g τ k := by
      simpa [h_value, hk, hk'] using hν _ _ h_sign.symm (neg_lt_neg h_lt)
    have h_succ : μ (τ, k) = μ (τ, k + 1) + κ τ (k + 1) := by
      simp [μ, GL.diagramWeight_eq_succ_add _ τ k, rankAt, hk]
    have h_step : (μ (τ, k) : ℤ) = μ (τ, k + 1) + (g τ k - g τ (k + 1)) := by
      simp [h_succ, κ, h_antitone]
    linarith [ih hk']

/-- On an element `k` of `K`, which is block diagonal for `ε`, the function `New.weightMinors ν`
(the product of determinant powers and principal minors with highest weight `ν`) is the product of
the same functions on the diagonal blocks of `k`. -/
lemma prod_weightMinors_toSquareBlock (k : maxCompactU ε) :
    ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i)
        ((k : Matrix n n ℂ).toSquareBlock ε τ) = weightMinors ν (k : Matrix n n ℂ) := by
  set A : Matrix n n ℂ := (k : Matrix n n ℂ)
  have h_tri : A.BlockTriangular ε :=
    fun i j hij ↦ mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2) i j hij.ne'
  have h_det : A.det = ∏ τ : ℤˣ, (A.toSquareBlock ε τ).det := h_tri.det_fintype
  have h_ne (τ : ℤˣ) : (A.toSquareBlock ε τ).det ≠ 0 :=
    prod_ne_zero_iff.1 (h_det.symm.trans_ne k.1.1.det_ne_zero) τ (mem_univ τ)
  -- each minor of `A` is the product of the corresponding minors of the blocks
  have h_minor (t : ℤ) : principalMinor A (t ≤ ν ·) =
      ∏ τ : ℤˣ, principalMinor (A.toSquareBlock ε τ) (fun i ↦ t ≤ ν i.1) := by
    have h_minor_tri :
        (1 - diagonal (fun i : n ↦ if t ≤ ν i then (1 : ℂ) else 0) * (1 - A)).BlockTriangular ε :=
      blockTriangular_one.sub ((blockTriangular_diagonal _).mul (blockTriangular_one.sub h_tri))
    simp only [principalMinor_eq_det, h_minor_tri.det_fintype]
    congr! 2 with τ
    ext i j
    simp [toSquareBlock_def, Matrix.one_apply, Subtype.ext_iff]
  let N : ℤ := ∑ j : n, |ν j|
  have h_bounds : ∀ i : n, -N ≤ ν i ∧ ν i ≤ N := neg_sum_abs_le_and_le_sum_abs ν
  calc ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i) (A.toSquareBlock ε τ)
    _ = (∏ τ : ℤˣ, (A.toSquareBlock ε τ).det) ^ (-N) *
          ∏ t ∈ Ioc (-N) N, ∏ τ : ℤˣ,
            principalMinor (A.toSquareBlock ε τ) (fun i ↦ t ≤ ν i.1) := by
      simp_rw [weightMinors_eq_det_zpow_mul_prod (h_ne _) _ _ (h_bounds ·.1), prod_mul_distrib,
        prod_zpow]
      rw [prod_comm]
    _ = A.det ^ (-N) * ∏ t ∈ Ioc (-N) N, principalMinor A (t ≤ ν ·) := by simp_rw [h_det, h_minor]
    _ = weightMinors ν A :=
      (weightMinors_eq_det_zpow_mul_prod k.1.1.det_ne_zero _ _ h_bounds).symm

/-- Suppose that, with respect to numberings `p τ` of the blocks `{i | ε i = τ}`, the weight `ν` is
a constant `e τ` plus the partition `New.diagramWeight` of `κ` (whose `k`th part is the sum of the
`κ τ h` with `k < h < #block`). Here `New.HCParam.kTypeChar ν` is the function `g ↦ (∫ y,
weightMinors ν (y⁻¹ g y)) / ∫ k, |weightMinors ν k|²` on `K = U(diag ε) ∩ U(n)`, for Haar measure of
mass one; for dominant `ν` it is the character of highest weight `ν`. The claim is that at the
diagonal matrix `diagTorusK x` with entries `x`, `kTypeChar ν` is the trace of `New.schur κ` (the
matrix of the Schur module of `κ`), twisted on each block by the power `e τ` of the determinant. -/
lemma kTypeChar_diagTorusK_eq_trace_schur {κ : ℤˣ → ℕ → ℕ} {e : ℤˣ → ℤ}
    (p : ∀ τ : ℤˣ, {i : n // ε i = τ} ≃ Fin (Fintype.card {i : n // ε i = τ}))
    (hν : ∀ (τ : ℤˣ) (i : {i : n // ε i = τ}),
      ν i = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, p τ i))
    (x : n → Circle) :
    ν.kTypeChar (diagTorusK x) = (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
      (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by
  -- On `K = ∏ U(m τ)`, `weightMinors ν` is a matrix coefficient of the irreducible representation
  -- `R`, a product of twisted Schur modules. By Schur's lemma `kTypeChar` is the trace of `R`.
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  -- `blocks k` is the family of the diagonal blocks of `k`
  let toParabolic : maxCompactU ε →* parabolic (R := ℂ) ε :=
    .mk' (fun k ↦ ⟨k.1.1, fun i j hij ↦ mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2) i j hij.ne'⟩)
      fun _ _ ↦ rfl
  let blocks : maxCompactU ε →* ∀ τ, GL (m τ) ℂ :=
    .pi fun τ ↦ (blockHom ε τ).comp toParabolic
  let R : maxCompactU ε →* Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ :=
    (weylRep κ e).comp blocks
  obtain ⟨v, w, h_coeff⟩ : ∃ v w : WeylIndexFamily m κ → ℂ,
      ∀ k : maxCompactU ε, w ⬝ᵥ R k *ᵥ v = weightMinors ν k := by
    let u : WeylIndexFamily m κ → ℂ := weylEval m κ (permArray fun τ i ↦ (p τ i : ℕ))
    refine ⟨u, u ᵥ* weylGramOver, fun k ↦ ?_⟩
    rw [← dotProduct_mulVec, ← prod_weightMinors_toSquareBlock k]
    refine (weylRep_coeff_eq_prod_weightMinors p (blocks k)).trans (prod_congr rfl fun τ _ ↦ ?_)
    exact congrArg₂ weightMinors (funext fun i ↦ (hν τ i).symm) rfl
  have h_cont : Continuous fun k : maxCompactU ε ↦ R k := by
    simp [R, blocks, toParabolic, weylRep, Units.smul_def, blockHom, toSquareBlock_def]
    -- `try` is needed as the discharger is run on other side conditions as well
    fun_prop (disch := try exact fun k ↦ .inl (blocks k _).det_ne_zero)
  -- The mean `A` of `R g (v wᵀ) R g⁻¹` over `K` commutes with `R`, hence is a scalar `z`;
  -- `h_mean L` says that `L A` is the mean of `L (R g (v wᵀ) R g⁻¹)` for a linear map `L`.
  obtain ⟨A, hA, h_mean⟩ :=
    exists_intertwining_mean (haarK ε) R R (vecMulVec v w) (by fun_prop)
  obtain ⟨z, rfl⟩ : A ∈ Set.range (scalar (WeylIndexFamily m κ)) :=
    mem_range_scalar_of_commute_schur fun g hg ↦ by
      obtain ⟨y, -, rfl⟩ := exists_maxCompactU_of_blocks g hg
      -- the two sides differ from those of `A * R y = R y * A` by a nonzero scalar
      simpa [R, weylRep, Units.smul_def, GeneralLinearGroup.det_ne_zero, zpow_ne_zero] using! hA y
  have h_one : w ⬝ᵥ v = 1 := by simpa using h_coeff 1
  -- Apply the functionals `X ↦ tr (X R k)` and `X ↦ wᵀ X v` to the mean; the second takes the
  -- value `z` on the scalar, because `wᵀ v = weightMinors ν 1 = 1`.
  have h_integral (k : maxCompactU ε) :
      ∫ g, weightMinors ν (g⁻¹ * k * g).1 ∂haarK ε = z * (R k).trace := by
    have h_trace_conj (g : maxCompactU ε) :
        (R g * vecMulVec v w * R g⁻¹ * R k).trace = weightMinors ν (g⁻¹ * k * g).1 := by
      rw [← h_coeff]
      simp [mul_vecMulVec, vecMulVec_mul, ← dotProduct_mulVec, dotProduct_comm (_ *ᵥ _)]
    simpa [h_trace_conj, ← smul_one_eq_diagonal] using
      h_mean (traceLinearMap _ ℂ ℂ ∘ₗ .mulRight ℂ (R k))
  have h_norm : ν.kTypeNormSq = z := by
    -- the functional `X ↦ wᵀ X v`
    let coeffMap : Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ →ₗ[ℂ] ℂ :=
      (dotProductBilin ℂ ℂ w).comp ((mulVecBilin ℂ ℂ).flip v)
    have h_normSq (g : maxCompactU ε) :
        coeffMap (R g * vecMulVec v w * R g⁻¹) = (‖weightMinors ν g‖ ^ 2 : ℝ) := by
      simp [coeffMap, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, ← dotProduct_mulVec,
        weightMinors_unitary_inv, conj_mul', h_coeff]
    rw [kTypeNormSq, ← integral_complex_ofReal,
      ← show coeffMap (scalar _ z) = z by simp [coeffMap, ← smul_one_eq_diagonal, h_one],
      ← h_mean coeffMap]
    simp [h_normSq]
  have h_trace (k : maxCompactU ε) : ν.kTypeChar k = (R k).trace := by
    simp [↓h_integral, ← h_norm, ne_of_gt, kTypeChar]
  have h_blocks (τ : ℤˣ) :
      (blocks (diagTorusK x) τ : Matrix (m τ) (m τ) ℂ) = diagonal fun a : m τ ↦ (x a : ℂ) := by
    ext
    simp [m, blocks, toParabolic, blockHom, toSquareBlock_def, diagTorus, diagonal_apply,
      Subtype.val_inj]
  rw [h_trace]
  simp [R, weylRep, Units.smul_def, GeneralLinearGroup.val_det_apply, h_blocks, m, prod_zpow]

omit [DecidableEq n] in
/-- If `q τ` enumerates the block of sign `τ` by increasing `l`, then the indices of this block at
which `l` is below `l (q τ j)` are the `q τ i` with `i < j`. -/
lemma filter_lt_eq_map_Iio
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})) :
    ({b : n | τ = ε b ∧ l b < l (q τ j)} : Finset n) = (Iio j).map (q τ).asEmbedding := by
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨rfl, h_lt⟩
    exact ⟨(q (ε b)).symm ⟨b, rfl⟩, by simpa [← hq] using h_lt, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(q τ i).2.symm, (hq τ i j).2 (mem_Iio.1 hi)⟩

/-- If `q τ` enumerates the block of sign `τ` by increasing `l`, then on the torus the product over
the compact roots is the product over the blocks of Vandermonde determinants. -/
lemma torusEval_rootProd_eq_prod_vandermonde
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (x : n → Circle) :
    torusEval x (l.rootProd Eq) =
      ∏ τ : ℤˣ, (vandermonde ((fun a : {i : n // ε i = τ} ↦ (x a : ℂ)) ∘ q τ)).det := by
  rw [torusEval_rootProd, ← Fintype.prod_fiberwise ε]
  congr with τ
  calc ∏ a : {i : n // ε i = τ}, ∏ b : n with ε a = ε b ∧ l b < l a, (x a - x b : ℂ)
    _ = ∏ j : Fin (Fintype.card {i : n // ε i = τ}), ∏ i ∈ Iio j,
          (x (q τ j) - x (q τ i) : ℂ) := by
      rw [← (q τ).prod_comp]
      simp [(q τ _).2, filter_lt_eq_map_Iio q hq]
    _ = ∏ i : Fin (Fintype.card {i : n // ε i = τ}), ∏ j ∈ Ioi i,
          (x (q τ j) - x (q τ i) : ℂ) := prod_comm' (by simp)
    _ = _ := (det_vandermonde _).symm

/-- Let `l` be injective and `ν` dominant for the order of `l`. Enumerate each block `{i | ε i = τ}`
by increasing `l`, through `q τ`. Then on the block, read by decreasing `l`, the weight `ν` is a
constant `e τ` plus the partition `New.diagramWeight` of some `κ` (value at `(τ, k)`: the sum of
`κ τ h` for `k < h < rankAt _ τ`, the block size), and on the torus `New.HCParam.kTypeChar ν` is the
trace of `New.schur κ` twisted by the powers `e τ` of the determinants of the blocks. -/
lemma exists_kTypeChar_diagTorusK_eq_trace_schur (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
      (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      (∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})), l (q τ a) < l (q τ b) ↔ a < b) ∧
      (∀ (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})),
        ν (q τ j) = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, j.rev)) ∧
      ∀ x : n → Circle, ν.kTypeChar (diagTorusK x) =
        (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
          (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  have h_enum (τ : ℤˣ) : ∃ q : Fin (Fintype.card (m τ)) ≃ m τ,
      ∀ a b : Fin (Fintype.card (m τ)), l (q a).1 < l (q b).1 ↔ a < b :=
    exists_equiv_fin_lt_iff (l := fun i : m τ ↦ l i.1) (hl.comp Subtype.val_injective)
  choose q hq using h_enum
  obtain ⟨κ, e, h_partition⟩ := exists_eq_const_add_partition hν q hq
  have hν_q (τ : ℤˣ) (j : Fin (Fintype.card (m τ))) :
      ν (q τ j).1 = e τ + diagramWeight (rankAt m) κ (τ, j.rev) := by
    simpa only [Fin.eta, Fin.rev_rev] using h_partition τ j.rev j.rev.2
  -- `(q τ).symm.trans Fin.revPerm` numbers the block by decreasing `l`.
  exact ⟨q, κ, e, hq, hν_q, kTypeChar_diagTorusK_eq_trace_schur
    (fun τ ↦ (q τ).symm.trans Fin.revPerm) fun τ i ↦ by simpa using hν_q τ ((q τ).symm i)⟩

/-- If `l` is injective and `ν` is dominant for the order of `l`, then on the diagonal torus
`New.HCParam.kTypeChar ν` is given by a Laurent polynomial. -/
lemma exists_kTypeChar_diagTorusK_eq_torusEval (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P := by
  -- The character is a twisted trace of `schur κ`, which on diagonal matrices is diagonal with
  -- monomial entries.
  obtain ⟨-, κ, e, -, -, h_char⟩ := exists_kTypeChar_diagTorusK_eq_trace_schur hl hν
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  let P : AddMonoidAlgebra ℂ (n → ℤ) :=
    ∑ i : WeylIndexFamily m κ, ∏ τ, ∏ a : m τ, .single (Pi.single a.1 (e τ + tableauWeight i τ a)) 1
  refine ⟨P, fun x ↦ ?_⟩
  have h_single (a : n) (c : ℤ) : torusEval x (.single (Pi.single a c) 1) = (x a : ℂ) ^ c := by
    simp [torusEval, Pi.single_apply]
  have h_value : torusEval x P =
      ∑ i : WeylIndexFamily m κ, ∏ τ, ∏ a : m τ, (x a.1 : ℂ) ^ (e τ + tableauWeight i τ a) := by
    simp only [P, map_sum, map_prod, h_single]
  rw [h_char, h_value, schur_diagonal, trace_diagonal, mul_sum]
  simp only [zpow_add₀ (Circle.coe_ne_zero _), zpow_natCast, prod_mul_distrib, m]

/-- Weyl's character formula for `K` at a point `x` of the torus. Let `l` be injective and `ν`
dominant for the order of `l`. The product of `x a - x b` over `ε a = ε b`, `l b < l a`, times
`New.HCParam.kTypeChar ν` at the diagonal matrix with entries `x`, is
`∑ sgn(w) x ^ ((ν + δ) ∘ w)`, where `δ a` is the number of such `b` and `w` runs over the
permutations preserving `ε`. -/
lemma torusEval_rootProd_mul_kTypeChar_eq_alternant (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (x : n → Circle) :
    torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
      torusEval x (alternant ε (ν + l.lowerCount Eq)) := by
  -- The character is a twisted trace of Schur modules, and `weyl_character` (the formula for
  -- Schur modules of `GL`) applies to each block.
  set δ : n → ℤ := l.lowerCount Eq
  obtain ⟨q, κ, e, hq, hν_q, h_char⟩ := exists_kTypeChar_diagTorusK_eq_trace_schur hl hν
  -- The alternant over the Weyl group of `K` is the determinant of a block diagonal matrix `Z`,
  -- and the denominator is a product of Vandermonde determinants.
  let Z : Matrix n n ℂ := of fun a b ↦ if ε a = ε b then (x a : ℂ) ^ (ν + δ) b else 0
  have h_tri : Z.BlockTriangular ε := fun a b hab ↦ ite_eq_right hab.ne'
  have h_alt : torusEval x (alternant ε (ν + δ)) = ∏ τ : ℤˣ, (Z.toSquareBlock ε τ).det :=
    (torusEval_alternant x).trans h_tri.det_fintype
  rw [torusEval_rootProd_eq_prod_vandermonde q hq, h_char, mul_rotate', weyl_character q,
    ← prod_mul_distrib, h_alt]
  -- In each block, move the factor `∏ a, x a ^ e τ` into the determinant and compare entries.
  congr with τ
  rw [← det_submatrix_equiv_self (q τ), ← (q τ).prod_comp, ← det_mul_column]
  have hδ_q (j : Fin (Fintype.card {i : n // ε i = τ})) : δ (q τ j) = (j : ℤ) := by
    simp [δ, lowerCount, (q τ j).2, filter_lt_eq_map_Iio q hq]
  congr with i j
  simp [toSquareBlock_def, Z, (q τ _).2, hν_q, hδ_q, zpow_add₀, pow_add, mul_assoc]

/-- Weyl's character formula for `K`. Let `l` be injective and `ν` dominant for `K` in the order of
`l`: `ν b ≤ ν a` if `ε a = ε b` and `l b < l a` (this is `New.IsKDominant ε (-l) ν`). Let `χ x` be
`New.HCParam.kTypeChar ν` at the diagonal matrix with entries `x`. (a) `χ` is given by a Laurent
polynomial in `x`; (b) `∏ (x a - x b) * χ x = ∑ sgn(w) x ^ ((ν + δ) ∘ w)`, the product over
`ε a = ε b`, `l b < l a`, with `δ a` the number of such `b`, the sum over the permutations
preserving `ε`. -/
lemma weyl_character_kTypeChar (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    (∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P) ∧
    ∀ x : n → Circle,
      torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
        torusEval x (alternant ε (ν + l.lowerCount Eq)) :=
  ⟨exists_kTypeChar_diagTorusK_eq_torusEval hl hν,
    torusEval_rootProd_mul_kTypeChar_eq_alternant hl hν⟩

/-- Weyl's denominator formula for `K`: for injective `l`, the product of `x a - x b` over
`ε a = ε b`, `l b < l a` is `∑ sgn(w) x ^ (δ ∘ w)` over the permutations `w` that preserve
`ε`, where `δ a` is the number of such `b`. -/
lemma weyl_denominator (hl : l.Injective) : l.rootProd Eq = alternant ε (l.lowerCount Eq) := by
  -- the case `ν = 0` of the character formula, where the character is `1`
  refine eq_of_torusEval_eq fun x ↦ ?_
  have h_char : kTypeChar (0 : HCParam ε) (diagTorusK x) = 1 := by
    simp [kTypeNormSq, kTypeChar, GeneralLinearGroup.det_ne_zero, Pi.zero_def]
  simpa [h_char] using
    torusEval_rootProd_mul_kTypeChar_eq_alternant (ν := 0) hl (by simp [IsKDominant]) x

/-- Every element of the compact group `K` is conjugate in `K` to an element of the diagonal
torus. -/
lemma exists_conj_diagTorusK (k : maxCompactU ε) :
    ∃ (y : maxCompactU ε) (x : n → Circle), y * diagTorusK x * y⁻¹ = k := by
  -- Write `k = exp X` with `X` block diagonal, and diagonalise the Hermitian blocks of `-I • X`
  -- by unitary matrices; these assemble to the conjugating element `y`.
  obtain ⟨X, hXk, hX⟩ := exists_expU_eq_maxCompactU k
  set H : Matrix n n ℂ := -Complex.I • X.1 with hH
  have h_herm (t : ℤˣ) : (H.toSquareBlock ε t).IsHermitian := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simpa [hH, hi, hj, signMatrix, add_eq_zero_iff_eq_neg, field, toSquareBlock_def] using
      congrFun (congrFun (X.2 : X.1ᴴ * signMatrix ε + signMatrix ε * X.1 = 0) i) j
  let U (t : ℤˣ) : Matrix {i // ε i = t} {i // ε i = t} ℂ := (h_herm t).eigenvectorUnitary.1
  obtain ⟨y, hy, -⟩ := exists_maxCompactU_of_blocks U
    fun t ↦ Unitary.coe_star_mul_self (h_herm t).eigenvectorUnitary
  -- `θ i` is the eigenvalue with index `i` of the block that contains `i`
  let θ (i : n) : ℝ := (h_herm (ε i)).eigenvalues ⟨i, rfl⟩
  let e : Matrix (Σ t : ℤˣ, {i // ε i = t}) (Σ t : ℤˣ, {i // ε i = t}) ℂ ≃+* Matrix n n ℂ :=
    reindexRingEquiv ℂ (sigmaFiberEquiv ε)
  have h_spectral : H.toSquareBlock ε =
      fun t ↦ U t * diagonal (fun i ↦ ((h_herm t).eigenvalues i : ℂ)) * star (U t) :=
    funext fun t ↦ (h_herm t).spectral_theorem
  -- `H` is block diagonal, as `X` is, so it is recovered from its blocks
  have h_recover : e (blockDiagonal' (H.toSquareBlock ε)) = H := by
    refine e.eq_symm_apply.1 (ext fun ⟨s, i, hi⟩ ⟨t, j, hj⟩ ↦ ?_)
    by_cases hst : s = t
    · subst hst
      simp [e, sigmaFiberEquiv, toSquareBlock_def]
    · have h_off : X.1 i j = 0 := mem_blockDiagAlg.1 hX i j (by rwa [hi, hj])
      simp [e, hH, sigmaFiberEquiv, blockDiagonal'_apply_ne, hst, h_off]
  have h_eigenvalues : e (blockDiagonal' fun t ↦ diagonal fun i ↦ ((h_herm t).eigenvalues i : ℂ)) =
      diagonal fun i ↦ (θ i : ℂ) := by
    simp [e, θ, submatrix_diagonal_equiv, blockDiagonal'_diagonal]
    -- on both sides the index of `i` within its block is `⟨i, rfl⟩`
    exact fun i ↦ rfl
  have hy_eq : e (blockDiagonal' U) = (y : Matrix n n ℂ) := hy.symm
  have hy_star : e (blockDiagonal' fun t ↦ star (U t)) = (y : Matrix n n ℂ)⁻¹ := by
    simp [e, hy, ↓maxCompactU.coe_inv, star_eq_conjTranspose]
  have h_conj : H =
      (y : Matrix n n ℂ) * diagonal (fun i ↦ (θ i : ℂ)) * (y : Matrix n n ℂ)⁻¹ := by
    rw [← h_recover, h_spectral, blockDiagonal'_mul, blockDiagonal'_mul, map_mul, map_mul, hy_eq,
      h_eigenvalues, hy_star]
  have h_diag : (X : Matrix n n ℂ) =
      (y : Matrix n n ℂ) * diagonal (fun i ↦ θ i * Complex.I) * (y : Matrix n n ℂ)⁻¹ := by
    rw [show (X : Matrix n n ℂ) = Complex.I • H by simp [hH, smul_smul], h_conj, ← smul_mul_assoc,
      ← mul_smul_comm, ← diagonal_smul]
    simp [Pi.smul_def, mul_comm Complex.I]
  -- exponentiate: `exp` commutes with conjugation and acts entrywise on a diagonal matrix
  refine ⟨y, fun i ↦ Circle.exp (θ i), (Subtype.ext (Subtype.ext (Units.ext ?_))).symm⟩
  simp [← hXk, h_diag, exp_eq_exp_ℂ, ← Pi.exp_def, ← exp_diagonal, ← Matrix.exp_conj, diagTorus]

end WeylCharacterK

end New.Orbital

/-!
## Weyl's dimension formula for U(n)

`New.weyl_dimension_formula` evaluates `Λ.kTypeNormSq = ∫ |New.weightMinors Λ k|² dk` over `U(n)`
(all signs `1`). In the classical theory this is the reciprocal of the dimension of the
representation of highest weight `Λ = λ - ρ`, where `ρ` is half the sum of the positive roots.
-/

section WeylDimension

open Finset Complex Nat New Orbital AddCircle HCParam Matrix
/-- For an injective `l` with all signs `1`, the numbers `δ i = l.lowerCount Eq i` of the `j` with
`l j < l i` run through `0, …, n - 1`, so their Vandermonde product, taken in the order of `l`, is
`∏_{i < n} i !`. -/
lemma New.HCParam.prod_prod_lowerCount_sub {n : Type} [Fintype n] [DecidableEq n]
    {l : HCParam (1 : n → ℤˣ)} (hl : l.Injective) :
    ∏ i : n, ∏ j : n with l j < l i, ((l.lowerCount Eq i : ℂ) - l.lowerCount Eq j) =
      ∏ i ∈ range (Fintype.card n), (i ! : ℂ) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_lt_iff hl
  have h_map (a : Fin (Fintype.card n)) :
      ({b | l b < l (e a)} : Finset n) = (Iio a).map e.toEmbedding := by
    ext b
    obtain ⟨c, rfl⟩ := e.surjective b
    simp [he]
  have h_count (a : Fin (Fintype.card n)) : l.lowerCount Eq (e a) = (a : ℤ) := by
    simp [lowerCount, h_map]
  have h_factorial (a : ℕ) : ∏ k ∈ range a, ((a : ℂ) - k) = a ! := by
    rw [prod_range_natCast_sub, ← descFactorial_eq_prod_range, descFactorial_self]
  calc _ = ∏ a : Fin (Fintype.card n), ∏ k ∈ range (a : ℕ), ((a : ℂ) - k) := by
        simp [← e.prod_comp, h_map, h_count, ← Iio_eq_range, ← Fin.map_valEmbedding_Iio]
    _ = _ := by simp only [h_factorial, Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (i ! : ℂ))]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Weyl's dimension formula for `U(n)`. Let `l = 2λ` be a parameter for all signs `1` (distinct
entries congruent to `n - 1` mod 2; the gap `h` plays no role as all signs are equal) and
`Λ = l.lowestKType = λ - ρ`. The number `Λ.kTypeNormSq` is the integral of `|New.weightMinors Λ k|²`
over `U(n)` for Haar measure of mass one, and `New.weylDimensionPoly l` is the product of `λᵢ - λⱼ`
over `λⱼ < λᵢ`, divided by `∏_{i < n} i !`. The statement says that the inverse of the former is
the latter. By Schur orthogonality the inverse of the former is the dimension of the representation
of highest weight `Λ` (compare `New.IsHCParam.prod_formalDegree`). -/
lemma New.weyl_dimension_formula {n : Type} [Fintype n] [DecidableEq n] {l : HCParam (1 : n → ℤˣ)}
    {h : ℕ} (h_gap : l.HasGap h) :
    l.lowestKType.kTypeNormSq⁻¹ = weylDimensionPoly l := by
  -- Compare the denominator formula and the character formula for `Λ` along two one-parameter
  -- subgroups of the torus, divide by a power of `t` and let `t → 0`.
  -- `δ i` counts the `j` with `l j < l i`; `x a t` has entries `exp (I t aᵢ)`; `χ ν` is the
  -- character on the torus; `Δ` is the Vandermonde product in the order of `l`.
  set Λ : HCParam (1 : n → ℤˣ) := l.lowestKType
  let δ : n → ℤ := l.lowerCount Eq
  let x (a : n → ℤ) (t : ℝ) (i : n) : Circle := Circle.exp t ^ a i
  let χ (ν : HCParam (1 : n → ℤˣ)) (y : n → Circle) : ℂ := ν.kTypeChar (diagTorusK y)
  let Δ (a : n → ℂ) : ℂ := ∏ i, ∏ j with l j < l i, (a i - a j)
  have hΔ (y : n → Circle) : Orbital.torusEval y (l.rootProd Eq) = Δ (y ·) := by
    simp [torusEval_rootProd, Δ]
  -- Both sides are the determinant of `exp (I t (Λ + δ)ᵢ δⱼ)`, one of them transposed: the left by
  -- the denominator formula, the right by the character formula.
  have h_swap (t : ℝ) : Δ (x (Λ + δ) t ·) = Δ (x δ t ·) * χ Λ (x δ t) := by
    rw [← hΔ, ← hΔ,
      torusEval_rootProd_mul_kTypeChar_eq_alternant h_gap.injective h_gap.isKDominant_lowestKType,
      weyl_denominator h_gap.injective, torusEval_alternant, torusEval_alternant, ← det_transpose]
    simp [x, δ, Λ, transpose, zpow_comm]
  -- Each factor `exp (I t aᵢ) - exp (I t aⱼ)`, divided by `t`, tends to `I (aᵢ - aⱼ)`.
  have h_lim (a : n → ℤ) : Filter.Tendsto (fun t : ℝ ↦ (∏ i, (t : ℂ) ^ #{j | l j < l i})⁻¹ *
      Δ (x a t ·)) (nhdsWithin 0 {0}ᶜ) (nhds ((∏ i, Complex.I ^ #{j | l j < l i}) * Δ (a ·))) := by
    have h_exp (c : ℂ) : HasDerivAt (fun t : ℝ ↦ cexp (c * (t * Complex.I))) (c * Complex.I) 0 := by
      simpa using (((hasDerivAt_id 0).ofReal_comp.mul_const Complex.I).const_mul c).cexp
    have h_slope (i j : n) : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (x a t i - x a t j))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I * (a i - a j))) := by
      simpa [exp_int_mul, mul_comm _ Complex.I, ← mul_sub, x] using
        ((h_exp (a i)).sub (h_exp (a j))).tendsto_slope_zero
    simpa [Δ, prod_mul_distrib] using
      tendsto_finsetProd univ fun i _ ↦ tendsto_finsetProd {j | l j < l i} fun j _ ↦ h_slope i j
  -- The limits of the two sides of `h_swap` agree, and at the identity `χ Λ 1 = Λ.kTypeNormSq⁻¹`.
  have h_cont : Continuous fun t ↦ χ Λ (x δ t) := by fun_prop
  have h_scaled : Filter.Tendsto
      (fun t : ℝ ↦ (∏ i, (t : ℂ) ^ #{j | l j < l i})⁻¹ * Δ (x δ t ·) * χ Λ (x δ t))
      (nhdsWithin 0 {0}ᶜ) (nhds ((∏ i, Complex.I ^ #{j | l j < l i}) * Δ ((Λ + δ) ·))) :=
    (h_lim (Λ + δ)).congr fun t ↦ by rw [h_swap, mul_assoc]
  have h_limit_eq : Δ (δ ·) * (Λ.kTypeNormSq : ℂ)⁻¹ = Δ ((Λ + δ) ·) := by
    have h_id : χ Λ (x δ 0) = (Λ.kTypeNormSq : ℂ)⁻¹ := by
      simp [χ, kTypeChar, x, diagTorusK, diagTorus]
    -- cancel the powers of `I`
    simpa [h_id, prod_eq_zero_iff, mul_assoc] using
      tendsto_nhds_unique ((h_lim δ).mul h_cont.continuousWithinAt) h_scaled
  -- `Λ + δ` differs from `l / 2` by the constant `(n - 1) / 2`.
  have h_shift (i : n) : (2 * (Λ + δ) i + 1 : ℂ) = l i + Fintype.card n := by
    have h_two : 2 * Λ i = l i - (#{j | l j < l i} - #{j | l i < l j}) := by
      simpa [twoRho] using two_mul_lowestKType h_gap i
    norm_cast
    rw [Pi.add_apply, show δ i = #{j | l j < l i} by simp [δ, lowerCount],
      ← card_lt_add_card_gt_add_one h_gap.injective i]
    omega
  -- `δ` is a permutation of `0, …, n - 1`, so its Vandermonde product is `∏ i !`.
  rw [weylDimensionPoly, eq_div_iff (by positivity), ← ofReal_inj, mul_comm]
  push_cast [← HCParam.prod_prod_lowerCount_sub h_gap.injective]
  refine h_limit_eq.trans (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_)
  linear_combination (h_shift i - h_shift j) / 2

end WeylDimension

/-!
## Weyl's character formula at regular elements via Vandermonde determinants

* `New.Variety.det_zpow_add`: a common integer shift of the exponents comes out of a generalised
  Vandermonde determinant in nonzero numbers.
* `New.Variety.trace_weylRep`: the character formula at elements with distinct eigenvalues.
-/

section WeylTrace

open Matrix Finset

namespace New.Variety

variable {a : ℕ} {ι : Type} [Fintype ι]

/-- If the `r i` are nonzero, a common integer shift `d` of the exponents comes out of
`det (r i ^ (d + k j))` as the factor `(∏ r i) ^ d`. -/
lemma det_zpow_add {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0) (d : ℤ) (k : Fin a → ℤ) :
    (of fun i j : Fin a ↦ r i ^ (d + k j)).det =
      univ.prod r ^ d * (of fun i j : Fin a ↦ r i ^ k j).det := by
  -- Row `i` has the factor `r i ^ d`.
  simp only [zpow_add₀ (h_ne _), ← prod_zpow]
  exact det_mul_column _ _

/-- Weyl's character formula: if each g_v in GL_a(ℂ) has distinct eigenvalues x_{v,i}, the trace of
`New.weylRep κ e` (the Schur module of κ twisted by the powers e_v of the determinants) at g times
∏_v det(x_{v,i}^j) equals ∏_v det(x_{v,i}^(e_v + λ_{v,a−1−j} + j)), with 0 ≤ i, j < a, λ_{v,k} the
sum of the κ v h for k < h < a (`rankAt fun _ ↦ Fin a` gives every block the size a), and λ the
weight `New.diagramWeight` of κ.

Known result: Weyl's character formula for GL_a. -/
lemma trace_weylRep [DecidableEq ι] (κ : ι → ℕ → ℕ) (e : ι → ℤ) {g : ι → GL (Fin a) ℂ}
    {x : ι → Fin a ↪ ℂ} (hg : ∀ (v : ι) (i : Fin a), (g v).val.charpoly.IsRoot (x v i)) :
    (weylRep κ e g).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (e v + ↑(diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j))).det := by
  -- diagonalise each `g v`; the trace is invariant under conjugation
  have h_eigen (v : ι) : ∃ h : GL (Fin a) ℂ, h.1 * diagonal (x v) = (g v).1 * h.1 :=
    isConj_diagonal_of_isRoot_charpoly (hg v)
  choose h h_diag using h_eigen
  have h_trace : (weylRep κ e g).trace =
      (∏ v : ι, (univ.prod (x v)) ^ e v) * (schur κ fun v ↦ diagonal (x v)).trace := by
    have h_conj (v : ι) : ((h⁻¹ * (g * h)) v).1 = diagonal (x v) := by simp [← h_diag]
    rw [← mul_inv_cancel_right g h, map_mul, trace_mul_comm, ← map_mul]
    generalize h⁻¹ * (g * h) = g' at h_conj ⊢
    simp [weylRep, Units.smul_def, h_conj]
  -- the formula for diagonal matrices, and the shift by `e v` in each determinant
  have h_diagonal : (schur κ fun v : ι ↦ diagonal (x v)).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j)).det :=
    weyl_character (fun _ : ι ↦ Equiv.refl (Fin a)) _
  rw [h_trace, mul_assoc, h_diagonal, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [det_zpow_add fun i ↦
    spectrum.ne_zero_of_mem_of_unit (mem_spectrum_of_isRoot_charpoly (hg v i))]
  norm_cast

end New.Variety

end WeylTrace

end

end GrhPort2

-- Lib.General.LinearAlgebra.IdempotentRadical
section GrhPort3

/-!
# The unipotent radical attached to an idempotent matrix

For an idempotent matrix `ε`, the matrices `1 + ε Y (1 - ε)` form the unipotent radical of the
parabolic subgroup that keeps the image of `ε`. If a polynomial in `g` is a projection onto the
image of `ε`, then every translate of `g` by the radical is conjugate to `g` under the radical
(`semiconjBy_radicalHom_aeval_sub`).
-/

open Matrix Polynomial Multiplicative

namespace New

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k}

variable (ε) in
/-- The upper right blocks with respect to `ε`: the matrices `Z` with `ε Z = Z` and `Z ε = 0`. For
an idempotent `ε` these are the maps that kill the image of `ε` and send everything into it. -/
def upperBlocks : Submodule k (Matrix n n k) where
  carrier := {Z : Matrix n n k | ε * Z = Z ∧ Z * ε = 0}
  add_mem' := by
    rintro Y Z ⟨hεY, hYε⟩ ⟨hεZ, hZε⟩
    exact ⟨by rw [mul_add, hεY, hεZ], by rw [add_mul, hYε, hZε, add_zero]⟩
  zero_mem' := ⟨mul_zero ε, zero_mul ε⟩
  smul_mem' := by
    rintro c Z ⟨hεZ, hZε⟩
    exact ⟨by rw [mul_smul_comm, hεZ], by rw [smul_mul_assoc, hZε, smul_zero]⟩

lemma mem_upperBlocks_iff {Z : Matrix n n k} :
    Z ∈ upperBlocks ε ↔ ε * Z = Z ∧ Z * ε = 0 :=
  Iff.rfl

lemma mul_mul_one_sub_mem_upperBlocks (hε : IsIdempotentElem ε) (Y : Matrix n n k) :
    ε * Y * (1 - ε) ∈ upperBlocks ε :=
  mem_upperBlocks_iff.mpr ⟨by rw [← mul_assoc, ← mul_assoc, hε.eq],
    by rw [mul_assoc, hε.one_sub_mul_self, mul_zero]⟩

/-- An upper right block `Y` (that is, `ε Y = Y` and `Y ε = 0`) satisfies `Y Z = 0` for every matrix
`Z` with `ε Z = Z`. -/
lemma mul_eq_zero_of_mem_upperBlocks {Y Z : Matrix n n k} (hY : Y ∈ upperBlocks ε)
    (hZ : ε * Z = Z) : Y * Z = 0 := by
  rw [← hZ, ← mul_assoc, (mem_upperBlocks_iff.mp hY).2, zero_mul]

/-- The upper right blocks, the matrices `Z` with `ε Z = Z` and `Z ε = 0`, are stable under left
multiplication by a matrix `g` with `ε g ε = g ε` (for an idempotent `ε`: `g` keeps the image of
`ε`). -/
lemma mul_mem_upperBlocks_left {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : g * Z ∈ upperBlocks ε := by
  obtain ⟨hεZ, hZε⟩ := mem_upperBlocks_iff.mp hZ
  exact mem_upperBlocks_iff.mpr ⟨by rw [← hεZ, ← mul_assoc g, ← mul_assoc, hg],
    by rw [mul_assoc, hZε, mul_zero]⟩

/-- The upper right blocks, the matrices `Z` with `ε Z = Z` and `Z ε = 0`, are stable under right
multiplication by a matrix `g` with `ε g ε = g ε`. -/
lemma mul_mem_upperBlocks_right {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : Z * g ∈ upperBlocks ε := by
  obtain ⟨hεZ, -⟩ := mem_upperBlocks_iff.mp hZ
  exact mem_upperBlocks_iff.mpr
    ⟨by rw [← mul_assoc, hεZ], by rw [mul_assoc, mul_eq_zero_of_mem_upperBlocks hZ hg]⟩

/-- The homomorphism `Y ↦ 1 + ε Y (1 - ε)` from the additive group of matrices to `GL n k`. Its
image is the unipotent radical of the parabolic subgroup that keeps the image of the idempotent
`ε`. -/
noncomputable def radicalHom (hε : IsIdempotentElem ε) :
    Multiplicative (Matrix n n k) →* GL n k :=
  MonoidHom.toHomUnits
    { toFun Y := 1 + ε * Y.toAdd * (1 - ε)
      map_one' := by rw [toAdd_one, mul_zero, zero_mul, add_zero]
      map_mul' Y Z := by
        have h_zero : ε * Y.toAdd * (1 - ε) * (ε * Z.toAdd * (1 - ε)) = 0 :=
          mul_eq_zero_of_mem_upperBlocks (mul_mul_one_sub_mem_upperBlocks hε Y.toAdd)
            (mem_upperBlocks_iff.mp (mul_mul_one_sub_mem_upperBlocks hε Z.toAdd)).1
        rw [toAdd_mul]
        linear_combination (norm := noncomm_ring) -h_zero }

lemma coe_radicalHom (hε : IsIdempotentElem ε) (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) = 1 + ε * Y.toAdd * (1 - ε) := rfl

/-- If `ε Z = Z` and `Z ε = 0`, that is, if `Z` is an upper right block, then the matrix
`1 + ε Z (1 - ε)` of `radicalHom` is `1 + Z`. -/
lemma coe_radicalHom_of_mem (hε : IsIdempotentElem ε) {Z : Matrix n n k}
    (hZ : Z ∈ upperBlocks ε) : (radicalHom hε (ofAdd Z) : Matrix n n k) = 1 + Z := by
  obtain ⟨hεZ, hZε⟩ := mem_upperBlocks_iff.mp hZ
  rw [coe_radicalHom, toAdd_ofAdd, hεZ, mul_sub, mul_one, hZε, sub_zero]

/-- The elements `1 + ε Y (1 - ε)` of the radical fix the image of `ε` pointwise. -/
lemma coe_radicalHom_mul_idempotent (hε : IsIdempotentElem ε) (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * ε = ε := by
  rw [coe_radicalHom, add_mul, one_mul, mul_assoc (ε * Y.toAdd), hε.one_sub_mul_self, mul_zero,
    add_zero]

/-- Over a topological ring, the map `Y ↦ 1 + ε Y (1 - ε)` into `GL n k` is continuous. -/
lemma continuous_radicalHom [TopologicalSpace k] [IsTopologicalRing k] (hε : IsIdempotentElem ε) :
    Continuous (radicalHom hε) := by
  refine Continuous.of_coeHom_comp ?_
  show Continuous fun Y : Multiplicative (Matrix n n k) ↦ 1 + ε * Y.toAdd * (1 - ε)
  exact continuous_const.add ((continuous_const.mul continuous_toAdd).mul continuous_const)

/-- Let `ε g ε = g ε` and let `x - g` be an upper right block (a matrix `Z` with `ε Z = Z` and
`Z ε = 0`). Then `p(x) - p(g)` is an upper right block for every polynomial `p`. -/
lemma aeval_sub_aeval_mem_upperBlocks {g x : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hx : x - g ∈ upperBlocks ε) (p : k[X]) : aeval x p - aeval g p ∈ upperBlocks ε := by
  -- `x` and `g` induce the same map on the image of `ε`, and the same map on the quotient by it.
  obtain ⟨hx_range, hx_ker⟩ := mem_upperBlocks_iff.mp hx
  -- By `aeval_semiconj`, `a b = c a` gives `a p(b) = p(c) a`; here `a` is `ε` or `1 - ε`.
  have hx_image : ε * (g * ε) = x * ε := by
    linear_combination (norm := noncomm_ring) hg - hx_ker
  have hg_quot : (1 - ε) * g = (1 - ε) * g * (1 - ε) := by
    linear_combination (norm := noncomm_ring) -hg
  have hx_quot : (1 - ε) * x = (1 - ε) * g * (1 - ε) := by
    linear_combination (norm := noncomm_ring) hg_quot - hx_range
  have h_image : aeval x p * ε = aeval g p * ε :=
    (aeval_semiconj hx_image p).symm.trans (aeval_semiconj hg p)
  have h_quot : (1 - ε) * aeval x p = (1 - ε) * aeval g p :=
    (aeval_semiconj hx_quot p).trans (aeval_semiconj hg_quot p).symm
  refine mem_upperBlocks_iff.mpr ⟨?_, by rw [sub_mul, h_image, sub_self]⟩
  linear_combination (norm := noncomm_ring) -h_quot

/-- If `ε p(g) = p(g)` and `p(g) ε = ε` (that is, `ε` is idempotent and `p(g)` is a projection onto
the image of `ε`), then `ε g ε = g ε` (`g` keeps the image of `ε`). -/
lemma mul_mul_eq_mul_of_aeval {g : Matrix n n k} {p : k[X]} (h_range : ε * aeval g p = aeval g p)
    (h_fix : aeval g p * ε = ε) : ε * (g * ε) = g * ε := by
  have h_comm : g * aeval g p = aeval g p * g := aeval_semiconj rfl p
  have h_eq : g * ε = aeval g p * (g * ε) := by
    rw [← mul_assoc, ← h_comm, mul_assoc, h_fix]
  rw [h_eq, ← mul_assoc, h_range]

/-- Let `p(g)` be a projection onto the image of `ε` (`ε p(g) = p(g)` and `p(g) ε = ε`), and let
`x - g` be an upper right block (a matrix `Z` with `ε Z = Z` and `Z ε = 0`). Then
`D = p(x) - p(g)` satisfies `(1 + D) x = g (1 + D)`. -/
lemma semiconjBy_one_add_aeval_sub {g x : Matrix n n k} {p : k[X]}
    (h_range : ε * aeval g p = aeval g p) (h_fix : aeval g p * ε = ε)
    (hx : x - g ∈ upperBlocks ε) : SemiconjBy (1 + (aeval x p - aeval g p)) x g := by
  obtain ⟨hεD, -⟩ := mem_upperBlocks_iff.mp
    (aeval_sub_aeval_mem_upperBlocks (mul_mul_eq_mul_of_aeval h_range h_fix) hx p)
  obtain ⟨hεZ, -⟩ := mem_upperBlocks_iff.mp hx
  have hg_comm : g * aeval g p = aeval g p * g := aeval_semiconj rfl p
  have hx_comm : x * aeval x p = aeval x p * x := aeval_semiconj rfl p
  -- Write `Z = x - g`, `D = p(x) - p(g)` and `e = p(g)`. The claim is `Z = g D - D x`, and
  -- `g D - D x = e Z - Z (e + D)`, where `Z e = 0`, `Z D = 0` and `e Z = Z`.
  have hZe : (x - g) * aeval g p = 0 := mul_eq_zero_of_mem_upperBlocks hx h_range
  have hZD : (x - g) * (aeval x p - aeval g p) = 0 := mul_eq_zero_of_mem_upperBlocks hx hεD
  have heZ : aeval g p * (x - g) = x - g := by rw [← hεZ, ← mul_assoc, h_fix]
  rw [SemiconjBy]
  linear_combination (norm := noncomm_ring) hg_comm - hx_comm + hZe + hZD - heZ

/-- If `ε g ε = g ε`, then, with `u = radicalHom hε Y` and `u' = radicalHom hε Z`, the difference
`u g u' - g` is an upper right block: it is unchanged by `ε` on the left and killed by `ε` on the
right. -/
lemma radicalHom_mul_mul_sub_mem_upperBlocks (hε : IsIdempotentElem ε) {g : Matrix n n k}
    (hg : ε * (g * ε) = g * ε) (Y Z : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * g * radicalHom hε Z - g ∈ upperBlocks ε := by
  rw [coe_radicalHom, coe_radicalHom]
  set A : Matrix n n k := ε * Y.toAdd * (1 - ε)
  set B : Matrix n n k := ε * Z.toAdd * (1 - ε)
  have hA : A ∈ upperBlocks ε := mul_mul_one_sub_mem_upperBlocks hε Y.toAdd
  have hgB : g * B ∈ upperBlocks ε :=
    mul_mem_upperBlocks_left hg (mul_mul_one_sub_mem_upperBlocks hε Z.toAdd)
  have h_zero : A * (g * B) = 0 :=
    mul_eq_zero_of_mem_upperBlocks hA (mem_upperBlocks_iff.mp hgB).1
  have h_diff : (1 + A) * g * (1 + B) - g = A * g + g * B := by
    linear_combination (norm := noncomm_ring) h_zero
  rw [h_diff]
  exact add_mem (mul_mem_upperBlocks_right hg hA) hgB

/-- Let `ε` be idempotent, let `p(g)` be a projection onto its image (`ε p(g) = p(g)` and
`p(g) ε = ε`), and let `x = u g u'` with `u, u'` in the image of `radicalHom`, the group of the
matrices `1 + ε Y (1 - ε)`. Then the element of that group with parameter `D = p(x) - p(g)`
conjugates `x` to `g`. -/
lemma semiconjBy_radicalHom_aeval_sub (hε : IsIdempotentElem ε) {g x : GL n k} {p : k[X]}
    (h_range : ε * aeval (g : Matrix n n k) p = aeval (g : Matrix n n k) p)
    (h_fix : aeval (g : Matrix n n k) p * ε = ε)
    (Y Z : Multiplicative (Matrix n n k)) (hx : x = radicalHom hε Y * g * radicalHom hε Z) :
    SemiconjBy (radicalHom hε (ofAdd (aeval (x : Matrix n n k) p - aeval (g : Matrix n n k) p)))
      x g := by
  have hg : ε * ((g : Matrix n n k) * ε) = g * ε := mul_mul_eq_mul_of_aeval h_range h_fix
  have h_mem : (x : Matrix n n k) - g ∈ upperBlocks ε := by
    rw [hx, Units.val_mul, Units.val_mul]
    exact radicalHom_mul_mul_sub_mem_upperBlocks hε hg Y Z
  rw [← SemiconjBy.units_val_iff,
    coe_radicalHom_of_mem hε (aeval_sub_aeval_mem_upperBlocks hg h_mem p)]
  exact semiconjBy_one_add_aeval_sub h_range h_fix h_mem

end New

end GrhPort3

-- Lib.Shimura.TraceFormula.MarkedDefiniteSums
section GrhPort4

/-!
# For a function with a cuspidal type at one place, marked and definite orbit sums agree

* `New.Variety.finsum_orbits_eq_zero_of_free_of_blocks`: a sum over orbits vanishes if it vanishes
  on each block of a partition that the group permutes, with finite support there, and the
  stabiliser of each point where it is non-zero is trivial.
* `New.Variety.finsum_markedTerm_eq_finsum_definiteTerm`: the marked and the definite sums agree for
  every weight; `New.Variety.finsum_countTerm_marked_eq_definite` says this in terms of `countTerm`.

Idea: both sums run over the classes of triples `(xK, y, μ)` under `GL n E`. Classes with
irreducible characteristic polynomial are matched by a change of signs. For a reducible one, an
idempotent at the split place gives a unipotent group, whose orbits cut the triples into blocks;
translation along it multiplies the terms by a value of the character that is not 1, so they sum to
zero on each block.

Notions from other files:
* `New.Variety.MarkedTriple`: triples `(xK, y, μ)` of an adelic coset, an element `y` of `GL n E`
  and an index `μ` of an eigenvalue of `y`.
* `New.Variety.countTerm`: the term `f(x⁻¹ y⁻¹ x K) * u(charpoly y, μ)` of the class of
  `(xK, y, μ)` if `IsSignedFrame x (eigenReflection ε y μ)` holds (the sign condition), else `0`;
  `ε = True` gives the marked count and `ε = False` the definite count.
* `New.Variety.conjAtSplit`: places an element of `GL n` over the completion at a split place `w₀`
  in the adelic similitude group; `New.Variety.dualComponent` is a left inverse.
* `New.Variety.IsRegularHecke`: `f(x⁻¹ y⁻¹ x K) ≠ 0` forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsCuspidalType`: for every idempotent matrix `e ≠ 0, 1`, the character `χ` is
  non-trivial on the elements of `J` in the unipotent group `1 + e M_n (1 - e)`.

## Relation to the literature

Known result: Simple trace formula on a definite group, with vanishing non-elliptic terms. This
file proves the comparison of orbit sums that is used, for unitary similitudes at a neat level, with
Haar integrals replaced by finite sums over cosets. The non-elliptic terms cancel for a regular test
function with a cuspidal type at one split place; the elliptic terms match for n odd.
Source: Dummigan, A simple trace formula for algebraic modular forms, Exp. Math. 22 (2013); Arthur
and Clozel, Simple algebras, base change and the advanced theory of the trace formula (1989), ch. 1
§2, after Deligne and Kazhdan.
-/

open Function NumberField Matrix Polynomial Set MulAction Pointwise Multiplicative

noncomputable section

namespace New.Variety

/-! ### Sums over blocks and cosets -/

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

lemma orbit_mk_smul (z : Γ) (p : X) : (⟦z • p⟧ : orbitRel.Quotient Γ X) = ⟦p⟧ :=
  Quotient.sound (mem_orbit p z)

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. If the stabiliser of `p` is trivial,
the points of its block that lie in its orbit are as many as the elements of the stabiliser of
the block. -/
lemma card_block_inter_orbit {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) {p : X} (hp : stabilizer Γ p = ⊥) :
    Nat.card {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} = Nat.card (stabilizer Γ (π p)) := by
  have h_inj : Injective fun z : Γ ↦ z • p := fun a b (hab : a • p = b • p) ↦ by
    have h_mem : a⁻¹ * b ∈ stabilizer Γ p := by simp [mul_smul, ← hab]
    rwa [hp, Subgroup.mem_bot, inv_mul_eq_one] at h_mem
  have h_image : (fun z : Γ ↦ z • p) '' stabilizer Γ (π p) =
      {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} := by
    refine subset_antisymm ?_ fun s ⟨hs, h_orbit⟩ ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(h_block _ p).2 ((h_smul z p).trans hz), orbit_mk_smul z p⟩
    · obtain ⟨z, rfl⟩ : s ∈ orbit Γ p := Quotient.exact h_orbit
      exact ⟨z, (h_smul z p).symm.trans ((h_block _ p).1 hs), rfl⟩
  rw [← h_image, Nat.card_image_of_injective h_inj, SetLike.coe_sort_coe]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. An orbit `a` meets the block of `s` if
and only if the block of the chosen point of `a` is a translate of the block of `s`. -/
lemma mem_image_block_iff {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) (s : X) (a : orbitRel.Quotient Γ X) :
    a ∈ Quotient.mk (orbitRel Γ X) '' π s ↔ π a.out ∈ orbit Γ (π s) := by
  rw [mem_orbit_symm]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Γ, z • (⟦p⟧ : orbitRel.Quotient Γ X).out = p :=
      mem_orbit_symm.1 (Quotient.mk_out (s := orbitRel Γ X) p)
    exact ⟨z, by simpa only [← h_smul, hz] using (h_block p s).1 hp⟩
  · rintro ⟨z, hz⟩
    exact ⟨z • a.out, (h_block _ s).2 ((h_smul z _).trans hz), by simp⟩

/-- Let `Γ` permute the blocks `π p` of a partition of `X`, and let `F` be a function on the orbits.
Suppose that at every point where `F` is not zero the stabiliser is trivial, and that the block of
such a point has finite intersection with the support of `F` and sum zero. Then the sum of `F` over
the orbits is zero. -/
lemma finsum_orbits_eq_zero_of_free_of_blocks {F : orbitRel.Quotient Γ X → ℂ} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_free : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥)
    (h_finite : ∀ s : X, F ⟦s⟧ ≠ 0 → (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite)
    (h_sum : ∀ s : X, F ⟦s⟧ ≠ 0 → ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 := by
  classical
  -- Group the classes `c` by the orbit of the block `π c.out` and show each group sums to zero.
  have h_block (p q : X) : p ∈ π q ↔ π p = π q :=
    ⟨fun h ↦ by simpa using h_equivariant 1 h, fun h ↦ by simpa only [← h] using h_self p⟩
  have h_smul (z : Γ) (p : X) : π (z • p) = z • π p := h_equivariant z (h_self p)
  obtain hF | hF := F.support.finite_or_infinite.symm
  · exact finsum_of_infinite_support hF
  rw [finsum_eq_sum F hF]
  refine Finset.sum_cancels_of_partition_cancels
    ((orbitRel Γ (Set X)).comap fun c ↦ π c.out) fun c hc ↦ ?_
  have hc_ne : F ⟦c.out⟧ ≠ 0 := by rwa [Quotient.out_eq, ← mem_support, ← hF.mem_toFinset]
  set T : Set X := π c.out ∩ {p : X | F ⟦p⟧ ≠ 0}
  -- The action is free on `T`, so all fibres of the map from `T` to the orbits have one size.
  have h_card (p : X) (hp : p ∈ T) : Nat.card {s ∈ T | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} =
      Nat.card (stabilizer Γ (π c.out)) := by
    obtain ⟨hp_mem : p ∈ π c.out, hp_ne : F ⟦p⟧ ≠ 0⟩ := hp
    have h_fibre : {s ∈ T | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} =
        {s ∈ π c.out | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} :=
      Set.ext fun s ↦ and_congr_left fun hs ↦ and_iff_left (by rwa [mem_ofPred_eq, hs])
    rw [h_fibre, ← (h_block p c.out).1 hp_mem,
      card_block_inter_orbit h_block h_smul (h_free p hp_ne)]
  have h_sum_T : ∑ᶠ p ∈ T, F ⟦p⟧ = 0 :=
    (finsum_mem_inter_support (fun p ↦ F ⟦p⟧) (π c.out)).trans (h_sum c.out hc_ne)
  have h_sum_image : ∑ᶠ a ∈ Quotient.mk (orbitRel Γ X) '' T, F a = 0 :=
    finsum_image_eq_zero_of_fibers (h_finite c.out hc_ne) _ h_sum_T fun p hp ↦ by rw [h_card p hp]
  -- On the support of `F`, the image of `T` is the group of `c`.
  have h_image (a : orbitRel.Quotient Γ X) (ha : F a ≠ 0) :
      a ∈ Quotient.mk (orbitRel Γ X) '' T ↔ π a.out ∈ orbit Γ (π c.out) := by
    rw [← mem_image_block_iff h_block h_smul]
    exact ⟨fun h ↦ image_mono inter_subset_left h,
      fun ⟨p, hp, h⟩ ↦ ⟨p, ⟨hp, by rwa [mem_ofPred_eq, h]⟩, h⟩⟩
  rw [← h_sum_image]
  refine (finsum_cond_eq_sum_of_cond_iff F fun {a} ha ↦ ?_).symm
  rw [Finset.mem_filter, hF.mem_toFinset, mem_support, and_iff_right ha]
  exact h_image a ha

/-- The form of `finsum_orbits_eq_zero_of_free_of_blocks` with one hypothesis `h_cancel`: at a point
where `F` is not zero the stabiliser is trivial, and `F` has finite support and sum zero on the
block. -/
lemma finsum_orbits_eq_zero_of_blocks {F : orbitRel.Quotient Γ X → ℂ} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_cancel : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥ ∧
      (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite ∧ ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 :=
  finsum_orbits_eq_zero_of_free_of_blocks π h_self h_equivariant (fun s hs ↦ (h_cancel s hs).1)
    (fun s hs ↦ (h_cancel s hs).2.1) (fun s hs ↦ (h_cancel s hs).2.2)

end Orbits

section Cosets

variable {M X : Type*} [Group M] {L : Subgroup M} {r : M → X} {F : X → ℂ}

/-- Let the fibres of `r` be the cosets of `L`. If translation by `a` multiplies `F ∘ r` by a
constant other than `1`, the sum of `F` over the image of `r` is zero. -/
lemma finsum_mem_range_eq_zero_of_translate (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L)
    {a : M} {c : ℂ} (hc : c ≠ 1) (h_translate : ∀ m : M, F (r (a * m)) = c * F (r m)) :
    ∑ᶠ p ∈ range r, F p = 0 := by
  let r' : M ⧸ L → X :=
    Quotient.lift r fun m m' h ↦ (hr m m').2 (QuotientGroup.leftRel_apply.1 h)
  have h_inj : Injective r' :=
    Quotient.ind₂ fun m m' h ↦ QuotientGroup.eq.2 ((hr m m').1 h)
  have h_sum : c * ∑ᶠ q : M ⧸ L, F (r' q) = ∑ᶠ q : M ⧸ L, F (r' q) := by
    rw [mul_finsum]
    exact finsum_eq_of_bijective (toPerm a) (toPerm a).bijective
      (Quotient.ind fun m ↦ (h_translate m).symm)
  rw [show range r = range r' from QuotientGroup.mk_surjective.range_comp r',
    finsum_mem_range h_inj]
  exact eq_zero_of_mul_eq_self_left hc h_sum

/-- Let the fibres of `r` be the cosets of an open subgroup `L`. If every point of the image of `r`
where `F` is not zero comes from a compact set `C`, there are finitely many such points. -/
lemma finite_range_inter_support [TopologicalSpace M] [IsTopologicalGroup M]
    (hL : IsOpen (L : Set M)) (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) {C : Set M}
    (hC : IsCompact C) (h_supp : ∀ m : M, F (r m) ≠ 0 → ∃ m' ∈ C, r m' = r m) :
    (range r ∩ {p : X | F p ≠ 0}).Finite := by
  let r' : M ⧸ L → X :=
    Quotient.lift r fun m m' h ↦ (hr m m').2 (QuotientGroup.leftRel_apply.1 h)
  refine ((finite_quotient_image_of_isCompact hL hC).image r').subset ?_
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  obtain ⟨m', hm', h_eq⟩ := h_supp m hm
  exact ⟨m', ⟨m', hm', rfl⟩, h_eq⟩

end Cosets

/-! ### An idempotent that is a polynomial in the element, and its radical -/

section Splitting

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Every polynomial `P` over a field has an idempotent `p` modulo `P` such that, if `P` is
separable, not irreducible and not a unit, neither `p` nor `1 - p` is coprime to `P`. -/
lemma exists_idempotent_mod (P : F[X]) :
    ∃ p : F[X], P ∣ p * p - p ∧
      (P.Separable → ¬Irreducible P → ¬IsUnit P → ¬IsCoprime P (1 - p) ∧ ¬IsCoprime P p) := by
  by_cases hP : P.Separable ∧ ¬Irreducible P ∧ ¬IsUnit P
  · -- Factor `P = A * B` into coprime non-units, `u * A + v * B = 1`, and take `p = u * A`.
    obtain ⟨h_sep, h_red, h_unit⟩ := hP
    obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B : F[X], ¬IsUnit A ∧ ¬IsUnit B ∧ P = A * B :=
      (irreducible_or_factor h_unit).resolve_left h_red
    obtain ⟨u, v, huv⟩ : IsCoprime A B := h_sep.isCoprime
    have h_dvd : A * B ∣ u * A * (u * A) - u * A := ⟨-u * v, by linear_combination u * A * huv⟩
    have h_one_sub : ¬IsCoprime (A * B) (1 - u * A) := fun h ↦ by
      rw [← huv, add_sub_cancel_left] at h
      exact hB (isCoprime_self.1 h.of_mul_left_right.of_mul_right_right)
    have h_self : ¬IsCoprime (A * B) (u * A) := fun h ↦
      hA (isCoprime_self.1 h.of_mul_left_left.of_mul_right_right)
    exact ⟨u * A, h_dvd, fun _ _ _ ↦ ⟨h_one_sub, h_self⟩⟩
  · exact ⟨0, by simp, fun h_sep h_red h_unit ↦ absurd ⟨h_sep, h_red, h_unit⟩ hP⟩

/-- A fixed choice of the idempotent modulo `P` of `exists_idempotent_mod`. -/
def splittingPoly (P : F[X]) : F[X] := (exists_idempotent_mod P).choose

/-- The idempotent `p(g)`, where `p` is the chosen idempotent modulo the characteristic polynomial
of `g`. -/
def splittingIdempotent (g : GL n F) : Matrix n n F := aeval g.val (splittingPoly g.val.charpoly)

/-- The matrix `splittingIdempotent g = p(g)` is idempotent, by the Cayley-Hamilton theorem. -/
lemma isIdempotentElem_splittingIdempotent (g : GL n F) :
    IsIdempotentElem (splittingIdempotent g) := by
  have h_dvd := aeval_dvd g.1 (exists_idempotent_mod g.1.charpoly).choose_spec.1
  rwa [aeval_self_charpoly, zero_dvd_iff, map_sub, map_mul, sub_eq_zero] at h_dvd

/-- If the characteristic polynomial of `g` is separable and not irreducible, the idempotent
`splittingIdempotent g` is neither `0` nor `1`. -/
lemma splittingIdempotent_ne_zero_and_ne_one [Nonempty n] {g : GL n F}
    (h_sep : g.val.charpoly.Separable) (h_red : ¬Irreducible g.val.charpoly) :
    splittingIdempotent g ≠ 0 ∧ splittingIdempotent g ≠ 1 := by
  have h_unit : ¬IsUnit g.1.charpoly := not_isUnit_of_natDegree_pos _ (by simp [Fintype.card_pos])
  obtain ⟨h_one_sub, h_self⟩ : ¬IsCoprime g.1.charpoly (1 - splittingPoly g.1.charpoly) ∧
      ¬IsCoprime g.1.charpoly (splittingPoly g.1.charpoly) :=
    (exists_idempotent_mod g.1.charpoly).choose_spec.2 h_sep h_red h_unit
  rw [splittingIdempotent]
  exact ⟨fun h ↦ h_one_sub (isUnit_aeval_iff_isCoprime.1 (by simp [h])),
    fun h ↦ h_self (isUnit_aeval_iff_isCoprime.1 (by simp [h]))⟩

lemma aeval_units_conj (b g : GL n F) (p : F[X]) :
    aeval (b⁻¹ * g * b).val p = b⁻¹.val * aeval g.val p * b.val := by
  have h_semiconj : b.1 * (b⁻¹ * g * b).1 = g.1 * b.1 := by simp [← mul_assoc]
  rw [mul_assoc b⁻¹.1, ← aeval_semiconj h_semiconj p, Units.inv_mul_cancel_left]

/-- Conjugating `g` conjugates its idempotent. -/
lemma splittingIdempotent_conj (b g : GL n F) :
    splittingIdempotent (b⁻¹ * g * b) = b⁻¹.val * splittingIdempotent g * b.val := by
  rw [splittingIdempotent, aeval_units_conj, Units.val_mul, Units.val_mul, coe_units_inv,
    charpoly_units_conj', splittingIdempotent]

/-- The parametrisation `Y ↦ 1 + e Y (1 - e)` of the unipotent radical attached to the idempotent
`e = splittingIdempotent g`. Its range is called the radical of `g`. -/
def splittingRadical (g : GL n F) : Multiplicative (Matrix n n F) →* GL n F :=
  radicalHom (isIdempotentElem_splittingIdempotent g)

/-- Conjugating `g` conjugates its radical: if `a` lies in the radical of `g`, then `b⁻¹ a b` lies
in the radical of `b⁻¹ g b`. -/
lemma mem_range_splittingRadical_conj {b g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    b⁻¹ * a * b ∈ (splittingRadical (b⁻¹ * g * b)).range := by
  obtain ⟨Y, rfl⟩ := ha
  refine ⟨ofAdd (b⁻¹.1 * Y.toAdd * b.1), Units.ext ?_⟩
  simp only [splittingRadical, Units.val_mul, coe_radicalHom, splittingIdempotent_conj, toAdd_ofAdd]
  simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]

/-- An element `a` of the radical of `g` is recovered from the conjugate `a⁻¹ g a`: its parameter
can be taken to be `p(a⁻¹ g a)`, for the polynomial `p` that gives the idempotent of `g`. -/
lemma splittingRadical_aeval_conj {g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    splittingRadical g (ofAdd (aeval (a⁻¹ * g * a).val (splittingPoly g.val.charpoly))) = a := by
  obtain ⟨Y, hY⟩ := ha
  have he : IsIdempotentElem (splittingIdempotent g) := isIdempotentElem_splittingIdempotent g
  set e : Matrix n n F := splittingIdempotent g
  have h_coe : a.val = 1 + e * Y.toAdd * (1 - e) := by rw [← hY, splittingRadical, coe_radicalHom]
  have h_fix : a⁻¹.val * e = e := by rw [← hY, ← map_inv, splittingRadical,
    coe_radicalHom_mul_idempotent]
  have h_aeval : aeval (a⁻¹ * g * a).val (splittingPoly g.val.charpoly) = e * a.val := by
    rw [aeval_units_conj, ← splittingIdempotent, h_fix]
  -- As `a⁻¹ e = e`, the parameter of the left side is `e a`, and `e (e a) (1 - e) = e Y (1 - e)`.
  have h_param : e * (e * a.val) * (1 - e) = e * Y.toAdd * (1 - e) := by
    simp [h_coe, mul_add, add_mul, mul_assoc, he.mul_self_mul, he.one_sub.eq, he.mul_one_sub_self]
  exact Units.ext (by rw [h_aeval, splittingRadical, coe_radicalHom, toAdd_ofAdd, h_param, h_coe])

/-- A translate `j g` of `g` by an element `j` of its radical is conjugate to `g` under the
radical. -/
lemma exists_splittingRadical_conj {g j : GL n F} (hj : j ∈ (splittingRadical g).range) :
    ∃ D : Multiplicative (Matrix n n F),
      (splittingRadical g D)⁻¹ * g * splittingRadical g D = j * g := by
  -- With `x = j g` and `p(g)` the idempotent of `g`, the parameter `D = p(x) - p(g)` works, by
  -- `semiconjBy_radicalHom_aeval_sub` for the factorisation `x = j g 1`.
  obtain ⟨Y, rfl⟩ := hj
  have he : IsIdempotentElem (splittingIdempotent g) := isIdempotentElem_splittingIdempotent g
  set p : F[X] := splittingPoly g.1.charpoly
  set x : GL n F := splittingRadical g Y * g
  set D : Multiplicative (Matrix n n F) := ofAdd (aeval x.1 p - aeval g.1 p)
  have h_semiconj : SemiconjBy (splittingRadical g D) x g :=
    semiconjBy_radicalHom_aeval_sub he (h_range := he.eq) (h_fix := he.eq) Y 1
      (by simp [x, splittingRadical])
  exact ⟨D, by rw [mul_assoc, ← h_semiconj.eq, inv_mul_cancel_left]⟩

/-- Conjugating `g` by an element `b` of its radical does not change the radical, as this group is
commutative. -/
lemma range_splittingRadical_conj_self {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
    (splittingRadical (b⁻¹ * g * b)).range = (splittingRadical g).range := by
  have h_le {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
      (splittingRadical g).range ≤ (splittingRadical (b⁻¹ * g * b)).range := by
    intro a ha
    have h_comm : Commute a b := by
      obtain ⟨Y, rfl⟩ := ha
      obtain ⟨Z, rfl⟩ := hb
      exact (Commute.all Y Z).map (splittingRadical g)
    have h_fix : b⁻¹ * a * b = a := by rw [mul_assoc, h_comm.eq, inv_mul_cancel_left]
    simpa only [h_fix] using mem_range_splittingRadical_conj (b := b) ha
  -- For the other inclusion, conjugate back by `b⁻¹`, which lies in the radical of `b⁻¹ * g * b`.
  have h_back : b⁻¹⁻¹ * (b⁻¹ * g * b) * b⁻¹ = g := by group
  exact le_antisymm (by simpa only [h_back] using h_le (inv_mem (h_le hb hb))) (h_le hb)

end Splitting

/-- If the characteristic polynomial of `g` is separable and reducible, a cuspidal type `(J, χ)`
has an element `j` in the radical of `g` with `χ j ≠ 1`. -/
lemma IsCuspidalType.exists_mem_range_splittingRadical {F : Type*} {n : Type} [Field F]
    [Fintype n] [DecidableEq n] [Nonempty n] {J : Subgroup (GL n F)} {χ : J →* ℂ}
    (hχ : IsCuspidalType J χ) {g : GL n F} (h_sep : g.1.charpoly.Separable)
    (h_red : ¬Irreducible g.1.charpoly) :
    ∃ j : J, j.1 ∈ (splittingRadical g).range ∧ χ j ≠ 1 := by
  obtain ⟨h_ne_zero, h_ne_one⟩ := splittingIdempotent_ne_zero_and_ne_one h_sep h_red
  obtain ⟨j, Y, hj, hχj⟩ : ∃ (j : J) (Y : Matrix n n F),
      1 + splittingIdempotent g * Y * (1 - splittingIdempotent g) = j.1 ∧ χ j ≠ 1 :=
    hχ _ (isIdempotentElem_splittingIdempotent g) h_ne_zero h_ne_one
  exact ⟨j, ⟨ofAdd Y, Units.ext hj⟩, hχj⟩

/-! ### The blocks of triples -/

section Blocks

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {K : Subgroup (GL n (𝔸f E))}
  (w₀ : SplitFinPlace E)

variable (K) in
/-- The triple `(xK, y, μ)`. -/
def markedTriple (x : GL n (𝔸f E)) (y : GL n E) (μ : n) : MarkedTriple K n := (↑x, y, μ)

/-- A triple `p = (q, y, μ)` is the triple of the chosen representative of its coset `q`. -/
lemma markedTriple_out (p : MarkedTriple K n) : markedTriple K p.1.out p.2.1 p.2.2 = p :=
  Prod.ext (QuotientGroup.out_eq' p.1) rfl

/-- The triples `(xK, y, μ)` and `(x'K, y', μ)` are equal if and only if `xK = x'K` and `y = y'`. -/
lemma markedTriple_eq_iff {x x' : GL n (𝔸f E)} {y y' : GL n E} {μ : n} :
    markedTriple K x y μ = markedTriple K x' y' μ ↔ x⁻¹ * x' ∈ K ∧ y = y' := by
  simp [markedTriple, MarkedTriple, QuotientGroup.eq]

/-- An element `z` of `GL n E` sends `(xK, y, μ)` to `(z x K, z y z⁻¹, μ)`. -/
lemma smul_markedTriple (z : GL n E) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    z • markedTriple K x y μ = markedTriple K (toFinGL z * x) (z * y * z⁻¹) μ := rfl

/-- Moving the frame `x` to `x k` conjugates `invAutInFrame y x = x⁻¹ y⁻¹ x` by `k`. -/
lemma invAutInFrame_mul (y : GL n E) (x k : GL n (𝔸f E)) :
    invAutInFrame y (x * k) = k⁻¹ * invAutInFrame y x * k := by
  simp [invAutInFrame, mul_assoc]

/-- The element `invAutInFrame y x = x⁻¹ y⁻¹ x` does not change under `(y, x) ↦ (z y z⁻¹, z x)`. -/
lemma invAutInFrame_conj (z y : GL n E) (x : GL n (𝔸f E)) :
    invAutInFrame (z * y * z⁻¹) (toFinGL z * x) = invAutInFrame y x := by
  simp [invAutInFrame, mul_assoc]

/-- The automorphism `y` in the frame `x` at the split place `w₀`: the inverse transpose of the
component of `x⁻¹ y⁻¹ x` at `w₀`. -/
def localAut (y : GL n E) (x : GL n (𝔸f E)) : GL n (LocField w₀.1) :=
  dualComponent w₀ (invAutInFrame y x)

/-- Moving the frame `x` to `x k` conjugates `localAut w₀ y x` by the inverse transpose of the
component of `k` at `w₀`. -/
lemma localAut_mul (y : GL n E) (x k : GL n (𝔸f E)) :
    localAut w₀ y (x * k) = (dualComponent w₀ k)⁻¹ * localAut w₀ y x * dualComponent w₀ k := by
  simp [localAut, invAutInFrame_mul]

/-- Moving the frame `x` by an element `a` placed at `w₀` conjugates `localAut w₀ y x` by `a`. -/
lemma localAut_mul_conjAtSplit (y : GL n E) (x : GL n (𝔸f E)) (a : GL n (LocField w₀.1)) :
    localAut w₀ y (x * conjAtSplit w₀ a) = a⁻¹ * localAut w₀ y x * a := by
  rw [localAut_mul, dualComponent_conjAtSplit]

/-- The matrix of `dualComponent w₀ a` is the transpose of the component of `a⁻¹` at `w₀`. -/
lemma coe_dualComponent (a : GL n (𝔸f E)) :
    (dualComponent w₀ a).val = (a⁻¹.val.map (evalAt w₀.1))ᵀ := rfl

/-- The characteristic polynomial of `localAut w₀ y x` is that of `y`, read in the completion of
`E` at `w₀`. -/
lemma charpoly_localAut (y : GL n E) (x : GL n (𝔸f E)) :
    (localAut w₀ y x).val.charpoly =
      y.val.charpoly.map ((evalAt w₀.1).comp (algebraMap E (𝔸f E))) := by
  have h_inv : (invAutInFrame y x)⁻¹ = x⁻¹ * toFinGL y * x := by simp [invAutInFrame, mul_assoc]
  have h_conj :
      (x⁻¹ * toFinGL y * x).val.charpoly = y.val.charpoly.map (algebraMap E (𝔸f E)) := by
    rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', ← charpoly_map]
    rfl
  rw [localAut, coe_dualComponent, charpoly_transpose, charpoly_map, h_inv, h_conj,
    Polynomial.map_map]

variable (K) in
/-- The block of `(xK, y, μ)`: the triples `(x a K, y, μ)`, where `a` runs over the radical of
`localAut w₀ y x`, placed at `w₀`. -/
def tripleBlock (x : GL n (𝔸f E)) (y : GL n E) (μ : n) : Set (MarkedTriple K n) :=
  range fun Y : Multiplicative (Matrix n n (LocField w₀.1)) ↦
    markedTriple K (x * conjAtSplit w₀ (splittingRadical (localAut w₀ y x) Y)) y μ

/-- The points of the block of `(xK, y, μ)` are the triples `(x a K, y, μ)` with `a` in the radical
of `localAut w₀ y x`. -/
lemma mem_tripleBlock {x : GL n (𝔸f E)} {y : GL n E} {μ : n} {p : MarkedTriple K n} :
    p ∈ tripleBlock K w₀ x y μ ↔ ∃ a ∈ (splittingRadical (localAut w₀ y x)).range,
      markedTriple K (x * conjAtSplit w₀ a) y μ = p := by
  simp [tripleBlock]

/-- If `K` consists of unitary similitudes, the block of `(xK, y, μ)` does not depend on the
representative `x` of the coset `xK`. -/
lemma tripleBlock_mul_of_mem (hK : K ≤ GU E n) (x : GL n (𝔸f E)) (y : GL n E) (μ : n)
    {k : GL n (𝔸f E)} (hk : k ∈ K) : tripleBlock K w₀ (x * k) y μ = tripleBlock K w₀ x y μ := by
  -- One inclusion suffices, for `x`, `k` and for `x * k`, `k⁻¹`.
  suffices h_subset : ∀ (x k : GL n (𝔸f E)), k ∈ K →
      tripleBlock K w₀ x y μ ⊆ tripleBlock K w₀ (x * k) y μ by
    refine subset_antisymm ?_ (h_subset x k hk)
    simpa only [mul_inv_cancel_right] using h_subset (x * k) k⁻¹ (inv_mem hk)
  intro x k hk p hp
  obtain ⟨a, ha, rfl⟩ := (mem_tripleBlock w₀).1 hp
  set b : GL n (LocField w₀.1) := dualComponent w₀ k with hb
  have h_mem : b⁻¹ * a * b ∈ (splittingRadical (localAut w₀ y (x * k))).range := by
    simpa only [localAut_mul] using mem_range_splittingRadical_conj ha
  have h_conj : k * conjAtSplit w₀ (b⁻¹ * a * b) * k⁻¹ = conjAtSplit w₀ a := by
    rw [conj_conjAtSplit (hK hk), ← hb]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  refine (mem_tripleBlock w₀).2 ⟨b⁻¹ * a * b, h_mem, markedTriple_eq_iff.2 ⟨?_, rfl⟩⟩
  rw [← h_conj]
  simpa only [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] using inv_mem hk

/-- All points of a block have the same block: for `b` in the radical of `localAut w₀ y x`, the
triples `(x b K, y, μ)` and `(xK, y, μ)` have the same block. -/
lemma tripleBlock_mul_conjAtSplit (x : GL n (𝔸f E)) (y : GL n E) (μ : n)
    {b : GL n (LocField w₀.1)} (hb : b ∈ (splittingRadical (localAut w₀ y x)).range) :
    tripleBlock K w₀ (x * conjAtSplit w₀ b) y μ = tripleBlock K w₀ x y μ := by
  -- Both blocks have the same radical, which contains `b`; so `a ↦ b * a` is a change of parameter.
  ext p
  rw [mem_tripleBlock, mem_tripleBlock, localAut_mul_conjAtSplit,
    range_splittingRadical_conj_self hb]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨b * a, mul_mem hb ha, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨b⁻¹ * a, mul_mem (inv_mem hb) ha, by rw [mul_assoc, ← map_mul, mul_inv_cancel_left]⟩

/-- An element `z` of `GL n E` carries the block of `(xK, y, μ)` to the block of
`(z x K, z y z⁻¹, μ)`. -/
lemma smul_tripleBlock (z : GL n E) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    z • tripleBlock K w₀ x y μ = tripleBlock K w₀ (toFinGL z * x) (z * y * z⁻¹) μ := by
  simp only [tripleBlock, smul_set_range, smul_markedTriple, localAut, invAutInFrame_conj,
    mul_assoc (toFinGL z)]

/-- The block of a triple `p = (q, y, μ)`, read at the chosen representative of the coset `q`. -/
def blockOf (p : MarkedTriple K n) : Set (MarkedTriple K n) :=
  tripleBlock K w₀ p.1.out p.2.1 p.2.2

/-- If `K` consists of unitary similitudes, the block of `(xK, y, μ)` can be read at `x`. -/
lemma blockOf_markedTriple (hK : K ≤ GU E n) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    blockOf w₀ (markedTriple K x y μ) = tripleBlock K w₀ x y μ := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  change tripleBlock K w₀ (x : GL n (𝔸f E) ⧸ K).out y μ = tripleBlock K w₀ x y μ
  rw [hk, tripleBlock_mul_of_mem w₀ hK x y μ k.2]

lemma mem_blockOf_self (p : MarkedTriple K n) : p ∈ blockOf w₀ p :=
  (mem_tripleBlock w₀).2 ⟨1, one_mem _, by rw [map_one, mul_one, markedTriple_out]⟩

/-- If `K` consists of unitary similitudes, then for `p` in the block of `q` the block of `z • p` is
the translate by `z` of the block of `q`. -/
lemma blockOf_smul (hK : K ≤ GU E n) (z : GL n E) {p q : MarkedTriple K n}
    (hp : p ∈ blockOf w₀ q) : blockOf w₀ (z • p) = z • blockOf w₀ q := by
  obtain ⟨a, ha, rfl⟩ := (mem_tripleBlock w₀).1 hp
  rw [smul_markedTriple, blockOf_markedTriple w₀ hK, ← smul_tripleBlock,
    tripleBlock_mul_conjAtSplit (hb := ha), blockOf]

end Blocks

/-! ### The classes with reducible polynomial -/

section Reducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}
  {f : heckeAlgebra n ℂ 𝔑} {w₀ : SplitFinPlace E} {ε : Prop} {u : E[X] → n → ℂ} {x : GL n (𝔸f E)}
  {y : GL n E} {μ : n}

/-- If the level `𝔑` is neat (it is non-zero, and an automorphism of a signed frame that lies in the
level is trivial), a triple `(xK, y, μ)` with `K = levelGU n 𝔑` whose frame `x` satisfies the sign
condition `h_sign` has trivial stabiliser in `GL n E`. -/
lemma stabilizer_markedTriple (hN : IsNeat n 𝔑)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) :
    stabilizer (GL n E) (markedTriple (levelGU n 𝔑) x y μ) = ⊥ := by
  refine eq_bot_iff.2 fun z hz ↦ ?_
  rw [mem_stabilizer_iff, smul_markedTriple, eq_comm, markedTriple_eq_iff] at hz
  obtain ⟨h_level, h_comm : y = z * y * z⁻¹⟩ := hz
  have h_mem : x⁻¹ * toFinGL z * x ∈ levelGU n 𝔑 := by rwa [mul_assoc]
  have h_fix : ratConj z (eigenReflection ε y μ) = eigenReflection ε y μ := by
    rw [ratConj_eigenReflection, ← h_comm]
  exact hN.2 h_sign h_mem h_fix

/-- Let the Hecke function `f` have type `(J, χ)` at `w₀`: it sends vectors of level `𝔑` to
`χ`-eigenvectors of `J`. Then left translation by `j ∈ J`, placed at `w₀`, multiplies the function
`heckeCosetFn f` on cosets of the level by `χ j⁻¹`. -/
lemma heckeCosetFn_conjAtSplit_mul {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ}
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (j : J) (t : GL n (𝔸f E)) :
    heckeCosetFn f (conjAtSplit w₀ j * t : GL n (𝔸f E)) = χ j⁻¹ * heckeCosetFn f t := by
  -- The values of `heckeCosetFn f` are the coefficients of `v`, the image under `f` of the trivial
  -- coset, which is a vector of level `levelGU n 𝔑`; evaluate the eigenvector equation at `t`.
  let π := Representation.ofMulAction ℂ (GL n (𝔸f E)) (GL n (𝔸f E) ⧸ levelGU n 𝔑)
  let v : MonoidAlgebra ℂ (GL n (𝔸f E) ⧸ levelGU n 𝔑) :=
    π.asAlgebraHom f (MonoidAlgebra.single (QuotientGroup.mk 1) 1)
  have h_eigen : π (conjAtSplit w₀ j.val⁻¹) v = χ j⁻¹ • v := hJ single_one_mem_levelSpace j⁻¹
  rw [show heckeCosetFn f = v.coeff from rfl]
  calc _ = v.coeff ((conjAtSplit w₀ j.val⁻¹)⁻¹ • (t : GL n (𝔸f E) ⧸ levelGU n 𝔑)) := by
        rw [map_inv, inv_inv, Quotient.smul_mk, smul_eq_mul]
    _ = (π (conjAtSplit w₀ j.val⁻¹) v).coeff t := (Representation.coeff_ofMulAction _ _ _).symm
    _ = χ j⁻¹ * v.coeff t := by
        rw [h_eigen, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- If the Hecke function `f` is not zero on the coset of `t`, the inverse transpose of the
component of `t` at `w₀` is an integral matrix. -/
lemma dualComponent_mem_matrix {t : GL n (𝔸f E)} (ht : heckeCosetFn f t ≠ 0) :
    (dualComponent w₀ t).val ∈ (LocInt w₀.1 : Set (LocField w₀.1)).matrix :=
  fun i j ↦ mem_Ô.1 ((heckeAlgebra.mem_GUPlus_of_ne_zero ht).2 j i) w₀.1

/-- Moving a frame `x` that satisfies the sign condition by an element `a` at `w₀` keeps the sign
condition and the weight, so the term of `(x a K, y, μ)` is the value of `f` times the weight. -/
lemma countTerm_mul_conjAtSplit (h_sign : IsSignedFrame x (eigenReflection ε y μ))
    (a : GL n (LocField w₀.1)) :
    countTerm ε f u ⟦markedTriple (levelGU n 𝔑) (x * conjAtSplit w₀ a) y μ⟧ =
      heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ a)) * u y.val.charpoly μ := by
  have h_sign' : IsSignedFrame (x * conjAtSplit w₀ a) (eigenReflection ε y μ) := by
    simpa [isSignedFrame_mul_iff 1 (conjAtSplit_mem_GU a), ratConj_eigenReflection] using h_sign
  exact countTerm_mk.trans (ite_eq_left h_sign')

/-- Let `x⁻¹ y⁻¹ x` be a unitary similitude. Moving the frame `x` by an element `a` at `w₀`
conjugates its factor `localAut w₀ y x` at `w₀` by `a` and leaves the rest alone. -/
lemma invAutInFrame_mul_conjAtSplit (h_mem : invAutInFrame y x ∈ GU E n)
    (a : GL n (LocField w₀.1)) :
    invAutInFrame y (x * conjAtSplit w₀ a) = conjAtSplit w₀ (a⁻¹ * localAut w₀ y x * a) *
      ((conjAtSplit w₀ (localAut w₀ y x))⁻¹ * invAutInFrame y x) := by
  have h_comm : invAutInFrame y x * conjAtSplit w₀ a =
      conjAtSplit w₀ (localAut w₀ y x * a * (localAut w₀ y x)⁻¹) * invAutInFrame y x :=
    eq_mul_of_mul_inv_eq (conj_conjAtSplit h_mem a)
  rw [invAutInFrame_mul, mul_assoc, h_comm]
  simp only [map_mul, map_inv, mul_assoc]

variable (𝔑 w₀ x y μ) in
/-- The point of the block of `(xK, y, μ)` with parameter `Y`, for the principal level
`K = levelGU n 𝔑`. -/
abbrev blockPoint (Y : Multiplicative (Matrix n n (LocField w₀.1))) :
    MarkedTriple (levelGU n 𝔑) n :=
  markedTriple (levelGU n 𝔑) (x * conjAtSplit w₀ (splittingRadical (localAut w₀ y x) Y)) y μ

lemma tripleBlock_eq_range_blockPoint :
    tripleBlock (levelGU n 𝔑) w₀ x y μ = range (blockPoint 𝔑 w₀ x y μ) := rfl

/-- Two parameters `Y`, `Y'` give the same point of the block if and only if the element of the
radical with parameter `Y⁻¹ * Y'`, placed at `w₀`, lies in the level `levelGU n 𝔑`. -/
lemma blockPoint_eq_iff (Y Y' : Multiplicative (Matrix n n (LocField w₀.1))) :
    blockPoint 𝔑 w₀ x y μ Y = blockPoint 𝔑 w₀ x y μ Y' ↔ Y⁻¹ * Y' ∈
      ((levelGU n 𝔑).comap (conjAtSplit w₀)).comap (splittingRadical (localAut w₀ y x)) := by
  simp only [markedTriple_eq_iff, and_true, Subgroup.mem_comap, map_mul, map_inv,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- If `𝔑 ≠ 0` and the frame `x` satisfies the sign condition `h_sign`, then `countTerm ε f u`
(the value of `f` times the weight `u`, at classes with the sign condition) is non-zero at only
finitely many points `(x a K, y, μ)` of the block of `(xK, y, μ)`. Here `K = levelGU n 𝔑` and `a`
runs over the radical `1 + e M_n (1 - e)` of `localAut w₀ y x`, placed at `w₀` by `conjAtSplit w₀`;
`localAut w₀ y x` is the inverse transpose of the component of `x⁻¹ y⁻¹ x` at `w₀`, and `e` is its
chosen idempotent. -/
lemma finite_tripleBlock_inter_support (h𝔑 : 𝔑 ≠ 0)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) :
    (tripleBlock (levelGU n 𝔑) w₀ x y μ ∩
      {p : MarkedTriple (levelGU n 𝔑) n | countTerm ε f u ⟦p⟧ ≠ 0}).Finite := by
  -- Let `g = localAut w₀ y x` have idempotent `p(g)`. If the term at `a` is not zero then
  -- `a⁻¹ g a` is integral, and `p(a⁻¹ g a)` is a parameter of `a`; these lie in a compact set.
  set g : GL n (LocField w₀.1) := localAut w₀ y x
  set p : (LocField w₀.1)[X] := splittingPoly g.1.charpoly
  have h_compact : IsCompact ((fun M : Matrix n n (LocField w₀.1) ↦ ofAdd (aeval M p)) ''
      (LocInt w₀.1 : Set (LocField w₀.1)).matrix) :=
    (isCompact_LocInt w₀.1).matrix.image (continuous_ofAdd.comp p.continuous_aeval)
  rw [tripleBlock_eq_range_blockPoint]
  refine finite_range_inter_support (F := fun q ↦ countTerm ε f u ⟦q⟧) ?_ blockPoint_eq_iff
    h_compact fun Y hY ↦ ?_
  · exact (isOpen_comap_conjAtSplit h𝔑).preimage (continuous_radicalHom _)
  set a : GL n (LocField w₀.1) := splittingRadical g Y
  have h_int : (a⁻¹ * g * a).1 ∈ (LocInt w₀.1 : Set (LocField w₀.1)).matrix := by
    rw [countTerm_mul_conjAtSplit h_sign] at hY
    rw [← localAut_mul_conjAtSplit]
    exact dualComponent_mem_matrix (left_ne_zero_of_mul hY)
  -- This parameter gives the same element `a` of the radical, so the same point of the block.
  exact ⟨ofAdd (aeval (a⁻¹ * g * a).1 p), mem_image_of_mem _ h_int,
    by rw [blockPoint, splittingRadical_aeval_conj ⟨Y, rfl⟩]⟩

/-- Let `f` have type `(J, χ)` at the split place `w₀` (it turns vectors fixed by the level into
`χ`-eigenvectors of `J`), let the frame `x` satisfy the sign condition and let `x⁻¹ y⁻¹ x` be a
unitary similitude. The block of `(xK, y, μ)` consists of the `(x a K, y, μ)` with `a` in the
radical of `localAut w₀ y x`, placed at `w₀`. If `χ` is not trivial at some `j ∈ J` in this radical,
the sum over the block of `countTerm ε f u` (the value of `f` times the weight `u`) is zero. -/
lemma finsum_tripleBlock_eq_zero {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ}
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) (h_mem : invAutInFrame y x ∈ GU E n)
    {j : J} (hj : j.val ∈ (splittingRadical (localAut w₀ y x)).range) (hχ : χ j ≠ 1) :
    ∑ᶠ p ∈ tripleBlock (levelGU n 𝔑) w₀ x y μ, countTerm ε f u ⟦p⟧ = 0 := by
  -- Write `j g = d⁻¹ g d` with `d` in the radical. Translation by `d` permutes the block and
  -- multiplies each term by `χ j⁻¹ ≠ 1`.
  set g : GL n (LocField w₀.1) := localAut w₀ y x
  obtain ⟨D, hD⟩ := exists_splittingRadical_conj hj
  rw [tripleBlock_eq_range_blockPoint]
  refine finsum_mem_range_eq_zero_of_translate (F := fun p ↦ countTerm ε f u ⟦p⟧) (a := D)
    (c := χ j⁻¹) blockPoint_eq_iff (by simpa using hχ) fun Y ↦ ?_
  set d : GL n (LocField w₀.1) := splittingRadical g D
  set a : GL n (LocField w₀.1) := splittingRadical g Y
  have h_comm : Commute a⁻¹ j.1 := by
    obtain ⟨Z, hZ⟩ := hj
    simpa only [hZ] using ((Commute.all Y Z).map (splittingRadical g)).inv_left
  have h_conj : (d * a)⁻¹ * g * (d * a) = j * (a⁻¹ * g * a) :=
    calc _ = a⁻¹ * (d⁻¹ * g * d) * a := by group
      _ = j * (a⁻¹ * g * a) := by simp only [hD, mul_assoc, h_comm.left_comm]
  have h_value : heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ (d * a))) =
      χ j⁻¹ * heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ a)) := by
    rw [invAutInFrame_mul_conjAtSplit h_mem, invAutInFrame_mul_conjAtSplit h_mem, h_conj, map_mul,
      mul_assoc (conjAtSplit w₀ j.1), heckeCosetFn_conjAtSplit_mul hJ]
  rw [countTerm_mul_conjAtSplit h_sign, countTerm_mul_conjAtSplit h_sign,
    map_mul (splittingRadical g), h_value, mul_assoc]

/-- Let `𝔑` be neat (non-zero, with only trivial automorphisms of signed frames) and let `f` be a
regular Hecke function of level `𝔑` (its terms vanish unless the characteristic polynomial is
separable) with the cuspidal type `(J, χ)` at the split place `w₀` (`f` turns vectors fixed by the
level into `χ`-eigenvectors of `J`, and `χ` is non-trivial on `J` in each proper unipotent
radical). If the weight `u` vanishes on irreducible polynomials, so that only classes with reducible
characteristic polynomial contribute, then `countTerm ε f u` (the value of `f` times `u`, at classes
with the sign condition of `ε`) has sum zero over all classes, for the marked count (`ε` true) and
for the definite count (`ε` false). -/
lemma finsum_countTerm_eq_zero_of_reducible (hN : IsNeat n 𝔑) (h_regular : IsRegularHecke f)
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ)
    (hu : ∀ P : E[X], Irreducible P → u P = 0) (ε : Prop) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm ε f u c = 0 := by
  classical
  have hK : levelGU n 𝔑 ≤ GU E n := inf_le_left
  refine finsum_orbits_eq_zero_of_blocks (blockOf w₀) (mem_blockOf_self w₀) (blockOf_smul w₀ hK)
    fun s hs ↦ ?_
  obtain ⟨x, y, μ, rfl⟩ : ∃ x y μ, markedTriple (levelGU n 𝔑) x y μ = s :=
    ⟨_, _, _, markedTriple_out s⟩
  obtain ⟨h_sign, hf_ne, hu_ne⟩ : IsSignedFrame x (eigenReflection ε y μ) ∧
      heckeCosetFn f (invAutInFrame y x) ≠ 0 ∧ u y.val.charpoly μ ≠ 0 := by
    rwa [markedTriple, countTerm_mk, ite_ne_right_iff, mul_ne_zero_iff] at hs
  -- The characteristic polynomial of `g = localAut w₀ y x` is that of `y`: separable as `f` is
  -- regular, and not irreducible as the weight `u` is not zero at it. So the idempotent of `g` is
  -- not `0` or `1`, and `χ` is not trivial on the radical of `g`.
  have h_sep : (localAut w₀ y x).val.charpoly.Separable := by
    simpa only [charpoly_localAut] using (h_regular hf_ne).map
  have h_red : ¬Irreducible (localAut w₀ y x).val.charpoly := fun h ↦ by
    rw [charpoly_localAut] at h
    exact hu_ne (congrFun (hu _ ((charpoly_monic y.val).irreducible_of_irreducible_map _ _ h)) μ)
  have : Nonempty n := ⟨μ⟩
  obtain ⟨j, hj, hχj⟩ := hχ.exists_mem_range_splittingRadical h_sep h_red
  rw [blockOf_markedTriple w₀ hK]
  exact ⟨stabilizer_markedTriple hN h_sign, finite_tripleBlock_inter_support hN.1 h_sign,
    finsum_tripleBlock_eq_zero hJ h_sign (heckeAlgebra.mem_GUPlus_of_ne_zero hf_ne).1 hj hχj⟩

end Reducible

/-! ### The classes with irreducible polynomial -/

section Irreducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}

open Classical in
/-- The signs of `eigenReflection ε y μ` at the roots of `y`, place by place: `-1` at the place
`v₀` and the roots other than `μ` if `ε` holds, and `1` in all other cases. -/
def reflectionSigns (ε : Prop) (μ : n) (v : InfinitePlace E) (i : n) : ℤˣ :=
  if v = v₀ ∧ ε ∧ i ≠ μ then -1 else 1

omit [Fintype n] in
/-- In the definite case all signs are `1`. -/
lemma reflectionSigns_false (μ : n) : reflectionSigns (E := E) False μ = 1 :=
  funext₂ fun v i ↦ by simp [reflectionSigns]

/-- In odd rank the marked signs have product one: `-1` occurs `card n - 1` times. -/
lemma prod_reflectionSigns (hn : Odd (Fintype.card n)) (μ : n) :
    ∏ v : InfinitePlace E, ∏ i : n, reflectionSigns True μ v i = 1 := by
  refine Finset.prod_eq_one fun v _ ↦ ?_
  by_cases hv : v = v₀
  · simpa [reflectionSigns, hv, Finset.prod_ite, Finset.filter_ne'] using
      (hn.tsub_odd odd_one).neg_one_pow (α := ℤˣ)
  · simp [reflectionSigns, hv]

/-- The matrix that enters the sign condition at the infinite place `v` is `p(y)` under the
embedding `Φ v`, where `p` takes the values `reflectionSigns ε μ v` at the numbered roots of the
characteristic polynomial of `y`. -/
lemma ite_eigenReflection_eq (ε : Prop) (y : GL n E) (μ : n) (v : InfinitePlace E) :
    (if v = v₀ then eigenReflection ε y μ else 1) =
      aeval (y.val.map (Φ v)) (Lagrange.interpolate Finset.univ (numberedRoots (Φ v) y.val.charpoly)
        fun i : n ↦ (reflectionSigns ε μ v i : ℂ)) := by
  by_cases h : v = v₀ ∧ ε
  · obtain ⟨rfl, hε⟩ := h
    have h_signs : (fun i : n ↦ (reflectionSigns ε μ (v₀ : InfinitePlace E) i : ℂ)) =
        fun i : n ↦ if i = μ then 1 else -1 := by
      ext i
      by_cases hi : i = μ <;> simp [reflectionSigns, hε, hi]
    rw [ite_eq_left rfl, eigenReflection, ite_eq_left hε, h_signs]
  · -- All signs are `1`, and both sides are the identity matrix.
    have h_signs : (fun i : n ↦ (reflectionSigns ε μ v i : ℂ)) = 1 := by
      ext i; simp [reflectionSigns, ← and_assoc, h]
    rw [h_signs, Lagrange.interpolate_one (numberedRoots (Φ v) y.1.charpoly).injective.injOn
      ⟨μ, Finset.mem_univ μ⟩, map_one]
    refine ite_eq_right_iff.2 fun hv ↦ ?_
    rw [eigenReflection, ite_eq_right fun hε ↦ h ⟨hv, hε⟩, map_one]

/-- Let `y` have irreducible characteristic polynomial, and let `x⁻¹ y⁻¹ x` be a frame for the
scalar form `ν • 1`. Then `x` is a signed frame for `eigenReflection ε y μ` (a frame for some
hermitian form with the positivity that this matrix prescribes at `v₀`) if and only if `y` is an
elliptic similitude of multiplier `ν`, with the signs `reflectionSigns ε μ` at its roots, of a form
whose Gram matrix in the frame `x` is `c • 1` for a unit `c` of the integral adeles `Ô ℚ`. -/
lemma isSignedFrame_iff_hasSignType {x : GL n (𝔸f E)} {y : GL n E} {ν : ℚ}
    (h_irr : Irreducible y.val.charpoly) (hν : IsScalarFrame (invAutInFrame y x) ν) (ε : Prop)
    (μ : n) :
    IsSignedFrame x (eigenReflection ε y μ) ↔ HasSignType (reflectionSigns ε μ) ν y
      {m : Matrix n n (𝔸f E) | ∃ c : (Ô ℚ)ˣ, m = finAdeleIncl ℚ E c • 1} x := by
  have : Nonempty n := ⟨μ⟩
  have h_inv : (x⁻¹ * toFinGL y * x)⁻¹ = invAutInFrame y x := by simp [invAutInFrame, mul_assoc]
  have h_fix : ratConj y (eigenReflection ε y μ) = eigenReflection ε y μ := by
    rw [ratConj_eigenReflection, mul_inv_cancel_right]
  -- For a form `β`, both sides have the same frame condition and the same positivity conditions.
  constructor
  · rintro ⟨β, h_frame, h_pos⟩
    obtain ⟨h_form, h_root⟩ :=
      IsSignedFrameFor.similitude_and_root_norm ⟨h_frame, h_pos⟩ (by rwa [h_inv]) h_fix
    exact ⟨β, ⟨h_irr, hν.1.ne', h_form, h_root⟩, h_frame,
      by simpa only [ite_eigenReflection_eq] using h_pos⟩
  · rintro ⟨β, -, h_frame, h_pos⟩
    exact ⟨β, h_frame, by simpa only [ite_eigenReflection_eq] using h_pos⟩

/-- The term of the marked count: `countTerm` with the sign condition on the class of
`(xK, y, μ)` taken for the reflection attached to the marked root `μ` of `y`. -/
abbrev markedTerm (f : heckeAlgebra n ℂ 𝔑) (w : E[X] → n → ℂ) :
    orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) → ℂ :=
  countTerm True f w

/-- The term of the definite count: `countTerm` with the sign condition on the class of
`(xK, y, μ)` taken with all signs `+1`. -/
abbrev definiteTerm (f : heckeAlgebra n ℂ 𝔑) (w : E[X] → n → ℂ) :
    orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) → ℂ :=
  countTerm False f w

/-- Let the rank be odd and let `f` be a Hecke function of level `𝔑`. If the weight `u` vanishes on
the polynomials that are not irreducible, so that only classes with irreducible characteristic
polynomial contribute, the sum over all classes of `markedTerm f u` (`f` times `u`, with the signs
of the marked root) is that of `definiteTerm f u` (the same with all signs `+1`): a change of signs
of the frame matches the classes. -/
lemma finsum_markedTerm_eq_of_irreducible (hn : Odd (Fintype.card n)) (f : heckeAlgebra n ℂ 𝔑)
    {u : E[X] → n → ℂ} (hu : ∀ P : E[X], ¬Irreducible P → u P = 0) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), markedTerm f u c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), definiteTerm f u c := by
  classical
  -- The marked signs have product one, so they give a permutation `σ` of the classes, induced on
  -- the triples `(xK, y, μ)` by a move `x ↦ U * x` of the frame, with `U` depending on `y`, `μ`.
  obtain ⟨σ, hσ⟩ :=
    exists_hasSignType_mul_iff (reflectionSigns True) (prod_reflectionSigns hn) (levelGU n 𝔑)
  refine finsum_eq_of_bijective σ σ.bijective ?_
  rintro ⟨⟨x⟩, y, μ⟩
  -- `U` changes the signs, commutes with the centraliser of `y`, and induces `σ` on this orbit.
  obtain ⟨U, hU_type, hU_comm, hU_move⟩ : ∃ U : GL n (𝔸f E),
      (∀ (ν : ℚ) (η : InfinitePlace E → n → ℤˣ) (S : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (η * reflectionSigns True μ) ν y S x ↔ HasSignType η ν y S (U * x)) ∧
      (∀ z : GL n E, Commute y z → Commute (toFinGL z) U) ∧
      ∀ q : GL n (𝔸f E) ⧸ levelGU n 𝔑, σ ⟦(q, y, μ)⟧ = ⟦(U • q, y, μ)⟧ := hσ y μ
  have h_move : σ ⟦markedTriple (levelGU n 𝔑) x y μ⟧ =
      ⟦markedTriple (levelGU n 𝔑) (U * x) y μ⟧ := hU_move x
  -- The move keeps the argument of `f`; it remains to match the two sign conditions.
  have h_aut : invAutInFrame y (U * x) = invAutInFrame y x := by
    have h_comm : Commute (toFinGL y)⁻¹ U := by
      simpa using hU_comm y⁻¹ (Commute.refl y).inv_right
    simp [invAutInFrame, mul_assoc, h_comm.left_comm]
  change countTerm True f u ⟦markedTriple (levelGU n 𝔑) x y μ⟧ =
    countTerm False f u (σ ⟦markedTriple (levelGU n 𝔑) x y μ⟧)
  rw [h_move, markedTriple, markedTriple, countTerm_mk, countTerm_mk, h_aut]
  by_cases h_zero : heckeCosetFn f (invAutInFrame y x) * u y.val.charpoly μ = 0
  · rw [h_zero, ite_self, ite_self]
  have h_irr : Irreducible y.val.charpoly :=
    by_contra fun h ↦ right_ne_zero_of_mul h_zero (congrFun (hu _ h) μ)
  obtain ⟨ν, hν : IsScalarFrame (invAutInFrame y x) ν⟩ :=
    (heckeAlgebra.mem_GUPlus_of_ne_zero (left_ne_zero_of_mul h_zero)).1
  refine if_congr ?_ rfl rfl
  rw [isSignedFrame_iff_hasSignType h_irr hν,
    isSignedFrame_iff_hasSignType (ν := ν) h_irr (by rwa [h_aut]),
    ← hU_type, reflectionSigns_false, one_mul]

end Irreducible

/-! ### The comparison -/

section Comparison

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}

/-- The marked and the definite orbit sums agree. Assume that `𝔑` is neat and the rank is odd; that
`f` is a regular Hecke function of level `levelGU n 𝔑`; that in every representation `f` sends
vectors of that level to `χ`-eigenvectors of `J`, acting through `conjAtSplit` at the split place
`w₀`, where `(J, χ)` is a cuspidal type (`χ` is non-trivial on `J` within each proper unipotent
radical); and that with weight `1` finitely many classes have a non-zero marked term and finitely
many a non-zero definite term. Then for every weight `w` the sums over all classes of the marked and
of the definite terms are equal. -/
lemma finsum_markedTerm_eq_finsum_definiteTerm (hN : IsNeat n 𝔑) (hn : Odd (Fintype.card n))
    {f : heckeAlgebra n ℂ 𝔑} (h_regular : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (w : E[X] → n → ℂ)
    (h_marked : (markedTerm f 1).support.Finite)
    (h_definite : (definiteTerm f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), markedTerm f w c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), definiteTerm f w c := by
  classical
  -- Split `w` into the part `u` on the polynomials that are not irreducible, for which both sums
  -- vanish, and the rest `w - u`, for which a change of signs matches the classes.
  let u (P : E[X]) : n → ℂ := if Irreducible P then 0 else w P
  have h_split (ε : Prop) (h_finite : (countTerm ε f 1).support.Finite) :
      ∑ᶠ c, countTerm ε f w c = ∑ᶠ c, countTerm ε f (w - u) c := by
    have h_red : ∑ᶠ c, countTerm ε f u c = 0 :=
      finsum_countTerm_eq_zero_of_reducible hN h_regular hχ hJ (fun P hP ↦ ite_eq_left hP) ε
    rw [finsum_countTerm_eq_sum u h_finite] at h_red
    simp only [finsum_countTerm_eq_sum _ h_finite, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      h_red, sub_zero]
  calc ∑ᶠ c, markedTerm f w c = ∑ᶠ c, markedTerm f (w - u) c := h_split True h_marked
    _ = ∑ᶠ c, definiteTerm f (w - u) c :=
      finsum_markedTerm_eq_of_irreducible hn f fun P hP ↦ sub_eq_zero.2 (ite_eq_right hP).symm
    _ = ∑ᶠ c, definiteTerm f w c := (h_split False h_definite).symm

/-- The sums of `countTerm ε f w` over all classes agree for `ε = True` (the marked count) and
`ε = False` (the definite count): the level `𝔑` is neat, the rank is odd, `f` is a regular Hecke
function (its terms vanish unless the characteristic polynomial is separable) of cuspidal type
`(J, χ)` at the split place `w₀`, and with weight `1` finitely many classes have a non-zero term.

Known result: the comparison of orbit sums in the simple trace formula on a definite group. -/
lemma finsum_countTerm_marked_eq_definite (hN : IsNeat n 𝔑) (hn : Odd (Fintype.card n))
    {f : heckeAlgebra n ℂ 𝔑} (h_regular : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (w : E[X] → n → ℂ)
    (h_finite : ∀ ε : Prop, (countTerm ε f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm True f w c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm False f w c :=
  finsum_markedTerm_eq_finsum_definiteTerm hN hn h_regular hχ hJ w (h_finite True) (h_finite False)

end Comparison

end New.Variety

end

end GrhPort4

-- Lib.Shimura.TraceFormula.TestFunction
section GrhPort5

/-!
# Test vectors, and the regular Hecke element that does not kill them

A test vector has a cuspidal type at one split place and is spherical at another.

* `New.Variety.exists_local_hecke_element`: a Hecke element that averages against a character at one
  place.
* `New.Variety.exists_test_function`: the test function `b₁ b₀`, with `b₀` averaging against the
  type at `w₀` and `b₁` acting as a central translate of an injective operator `U_t` at `w₁`.

Conventions: `New.Variety.levelGU` is the principal level `K(𝔑)`, `New.Variety.conjAtSplit` embeds
`GL(E_w)` at a split place `w` into the adelic group, `New.Variety.GU` is the group of similitudes
of the standard form, `New.proIwahori` is the pro-p Iwahori subgroup, and `New.Variety.heckeAlgebra`
is the Hecke algebra inside the group ring, acting through `asAlgebraHom`.

Notions from other files:
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.IsRegularHecke`: f is regular if f(x⁻¹y⁻¹x) ≠ 0, with y in GL_n(E) and x adelic,
  forces the characteristic polynomial of y to be separable.
* `New.Variety.dualComponent`: The inverse transpose of the component at a split place; a left
  inverse of `New.Variety.conjAtSplit`.
* `New.iwahoriHeckeHom`: t ↦ U_t, the mean over `New.proIwahori` composed with the action of a
  dominant diagonal t, on the vectors fixed by `New.proIwahori`.
* `New.Variety.GUPlus`: The monoid of similitudes `g` whose inverse has integral entries, that is,
  which enlarge the standard lattice.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` for sources.
-/

open NumberField Matrix Polynomial Submodule Set Subgroup Valued

namespace New.Variety

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {𝔑 : 𝓞 E}
  {W : Type} [AddCommGroup W] [Module ℂ W]

/-- `v` is a test vector for `π` at the split places `w₀` and `w₁`: it is nonzero, has the
cuspidal type `(J, χ)` at `w₀` and is spherical at `w₁`. The local groups act through
`conjAtSplit`, and the level at `w` is the preimage of `levelGU (Fin a) 𝔑` under
`conjAtSplit w`. -/
structure IsTestVector (𝔑 : 𝓞 E) (π : Representation ℂ (GL (Fin a) (𝔸f E)) W) (v : W)
    (w₀ w₁ : SplitFinPlace E) {J : Subgroup (GL (Fin a) (LocField w₀.val))} (χ : J →* ℂ) :
    Prop where
  /-- The two places are distinct. -/
  place_ne : w₀.val ≠ w₁.val
  /-- `𝔑` does not lie in the conjugate of `w₀`. -/
  notMem_star_fst : 𝔑 ∉ (star w₀.val).asIdeal
  /-- `𝔑` lies in `w₁`. -/
  mem_snd : 𝔑 ∈ w₁.val.asIdeal
  /-- `𝔑` does not lie in the conjugate of `w₁`. -/
  notMem_star_snd : 𝔑 ∉ (star w₁.val).asIdeal
  /-- The level at `w₀` lies in `J`. -/
  level_le : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₀) ≤ J
  /-- `J` lies in the maximal compact subgroup at `w₀`. -/
  le_localIntGL : J ≤ localIntGL (Fin a) w₀.val
  /-- `χ` is non-trivial on the part of `J` in every unipotent radical. -/
  isCuspidalType : IsCuspidalType J χ
  /-- The level at `w₁` lies in the pro-`p` Iwahori subgroup. -/
  level_le_proIwahori : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₁) ≤ proIwahori
  /-- The vector is nonzero. -/
  ne_zero : v ≠ 0
  /-- `J` acts on `v` by `χ`. -/
  isEigenvector : v ∈ levelSpace (π.comp (conjAtSplit w₀)) J χ
  /-- The maximal compact subgroup at `w₁` fixes `v`. -/
  fixed : v ∈ levelSpace (π.comp (conjAtSplit w₁)) (localIntGL (Fin a) w₁.val)

/-- Averaging at one split place `w` of the CM field `E` whose conjugate does not contain `𝔑`, for a
representation `π` of `GL_a(𝔸f E)` on `W`, with the local group `GL_a(E_w)` acting through
`conjAtSplit w`. Let `J ≤ GL_a(O_w)` contain the local level, let `χ` be a character of `J` trivial
on it, let `t ∈ GL_a(E_w)`, and let `z` be central with `z · conjAtSplit w t` in `GUPlus`. Then some
Hecke element `b` is supported on the elements `conjAtSplit w j * z * conjAtSplit w t` for `j ∈ J`,
sends vectors of level `𝔑` to vectors on which `J` acts by `χ`, and satisfies `(T * π z⁻¹)(b x) = y`
for every endomorphism `T` of `W` and all `x`, `y` with `T(π(conjAtSplit w (j t)) x) = χ j • y` for
all `j ∈ J`. -/
lemma exists_local_hecke_element (π : Representation ℂ (GL (Fin a) (𝔸f E)) W)
    {w : SplitFinPlace E} {J : Subgroup (GL (Fin a) (LocField w.val))} {z : GL (Fin a) (𝔸f E)}
    (hJ : J ≤ localIntGL (Fin a) w.val) (χ : J →* ℂ)
    (hχ : ∀ g : GL (Fin a) (LocField w.val), conjAtSplit w g ∈ levelGU (Fin a) 𝔑 →
      ∃ hg : g ∈ J, χ ⟨g, hg⟩ = 1)
    (hw : 𝔑 ∉ (star w.val).asIdeal) (t : GL (Fin a) (LocField w.val))
    (hz : ∀ g : GL (Fin a) (𝔸f E), Commute g z) (hzt : z * conjAtSplit w t ∈ GUPlus E (Fin a)) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑,
      b.val ∈ spanOn ℂ (range fun j : J ↦ conjAtSplit w j * (z * conjAtSplit w t)) ∧
      b.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) J χ ∧
      ∀ {x : W} (T : Module.End ℂ W) (y : W),
        (∀ j : J, T (π (conjAtSplit w (j.val * t)) x) = χ j • y) →
          (T * π z⁻¹) (π.asAlgebraHom b x) = y := by
  -- Let `U ≤ J` be the open subgroup of the `j` with `j` and `t⁻¹ j t` both of level `𝔑`. The
  -- element `b` is the average of `(χ j)⁻¹ • [r j]` over representatives `j` of `J ⧸ U`.
  let r (j : J) : GL (Fin a) (𝔸f E) := conjAtSplit w j * (z * conjAtSplit w t)
  have hχ_ne (j : J) : χ j ≠ 0 := (χ.toHomUnits j).ne_zero
  have h𝔑_ne : 𝔑 ≠ 0 := (ne_of_mem_of_not_mem (zero_mem _) hw).symm
  let L : OpenSubgroup (GL (Fin a) (LocField w.val)) :=
    ⟨(levelGU (Fin a) 𝔑).comap (conjAtSplit w), isOpen_comap_conjAtSplit h𝔑_ne⟩
  let L' : OpenSubgroup (GL (Fin a) (LocField w.val)) :=
    L ⊓ L.comap (MulAut.conj t⁻¹) (IsTopologicalGroup.continuous_conj _)
  let U : Subgroup J := L'.subgroupOf J
  -- An open subgroup has finite index in the compact group `localIntGL`, hence in `J`.
  have h_fin : Fintype (J ⧸ U) := U.fintypeOfIndexNeZero fun h_index ↦
    (isCompact_localIntGL _).relIndex_ne_zero L'.isOpen' (relIndex_eq_zero_of_le_right hJ h_index)
  let f (j : J) : ℂ := (χ j * Fintype.card (J ⧸ U))⁻¹
  let b : MonoidAlgebra ℂ (GL (Fin a) (𝔸f E)) := ∑ q : J ⧸ U, f q.out • .single (r q.out) 1
  have h_supp : b ∈ spanOn ℂ (range r) :=
    sum_smul_mem _ _ fun q _ ↦ subset_span ⟨r q.out, mem_range_self q.out, rfl⟩
  -- On a vector `x` of level `𝔑` of any representation `ρ`, `b` acts as the operator `heckeFun`
  -- of `f` on `J` applied to `ρ (r 1) x`, which `U` fixes because `z` is central and `t⁻¹ U t`
  -- has level `𝔑`.
  have h_eigen : b ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) J χ := by
    intro V _ _ ρ x hx
    have h_fix : ρ (r 1) x ∈ levelSpace (ρ.comp ((conjAtSplit w).domRestrict J)) U := by
      refine mem_levelSpace.mpr fun k ↦ ?_
      -- `t⁻¹ k t` has level `𝔑`, so it fixes `x`
      have h_fix_k :
          ρ (conjAtSplit w (MulAut.conj t⁻¹ ((k : J) : GL (Fin a) (LocField w.val)))) x = x := by
        simpa using mem_levelSpace.mp hx ⟨_, k.property.right⟩
      simpa [r, ← Module.End.mul_apply, ← map_mul, mul_assoc, (hz _).left_comm] using
        congrArg (ρ (r 1)) h_fix_k
    have h_right (j : J) (k : U) : f (j * k) = f j := by
      obtain ⟨hk_J, hχ_k⟩ := hχ _ k.property.left
      simp [f, show χ k = 1 from hχ_k]
    have h_left (j : J) (k : (⊤ : Subgroup J)) : χ.domRestrict ⊤ k * f (k * j) = f j := by
      have hk_ne : χ k ≠ 0 := hχ_ne k
      simp [f, field]
    simpa [b, r, heckeFun, finsum_eq_sum_of_fintype] using
      heckeFun_mem_levelSpace (toFinite _) h_right h_left h_fix
  -- `b` is in the Hecke algebra by `mem_heckeAlgebra_of_mem_fixedToEigen`. Each `r j` lies in
  -- `GUPlus` (from `hJ` and `hzt`) and commutes with every `d` that commutes with the image of
  -- `conjAtSplit w` (from `hz`). Invariance under the level at `w` is `h_eigen`, since `χ` is
  -- trivial on that level.
  have h_terms : ∀ g ∈ range r, g ∈ GUPlus E (Fin a) ∧
      ∀ d : GL (Fin a) (𝔸f E), (∀ m : GL (Fin a) (LocField w.val), Commute d (conjAtSplit w m)) →
        Commute d g := by
    rintro _ ⟨j, rfl⟩
    refine ⟨mul_mem ⟨by simp, ?_⟩ hzt, fun d hd ↦ by simp [r, hd _, hz]⟩
    exact (conjAtSplit_mem_intGL_iff.mpr (hJ j.property)).isIntMatrix_inv
  have h_hecke : b ∈ heckeAlgebra (Fin a) ℂ 𝔑 := by
    refine mem_heckeAlgebra_of_mem_fixedToEigen hw h_supp h_terms fun V _ _ ρ x hx l ↦ ?_
    obtain ⟨hl, hχl⟩ := hχ _ l.property
    simpa [hχl] using h_eigen hx ⟨l, hl⟩
  refine ⟨⟨b, h_hecke⟩, h_supp, h_eigen, fun {x} T y hT ↦ ?_⟩
  -- The central `z` cancels, and each term of the average contributes `y / #(J ⧸ U)`.
  have h_card : (Fintype.card (J ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_term (j : J) :
      f j • T (π z⁻¹ (π (r j) x)) = (Fintype.card (J ⧸ U) : ℂ)⁻¹ • y := by
    have h_cancel : z⁻¹ * r j = conjAtSplit w (j.val * t) := by simp [r, (hz _).left_comm]
    have h_act : π z⁻¹ (π (r j) x) = π (conjAtSplit w (j.val * t)) x := by
      rw [← h_cancel, map_mul π z⁻¹ (r j), Module.End.mul_apply]
    have h_coeff : f j * χ j = (Fintype.card (J ⧸ U) : ℂ)⁻¹ := by simp [f, hχ_ne]
    rw [h_act, hT j, smul_smul, h_coeff]
  calc (T * π z⁻¹) (π.asAlgebraHom (⟨b, h_hecke⟩ : heckeAlgebra (Fin a) ℂ 𝔑) x)
      = ∑ q : J ⧸ U, f q.out • T (π z⁻¹ (π (r q.out) x)) := by simp [b]
    _ = ∑ _q : J ⧸ U, (Fintype.card (J ⧸ U) : ℂ)⁻¹ • y :=
        Finset.sum_congr rfl fun q _ ↦ h_term q.out
    _ = y := by simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h_card]

/-- `I t I · I s I ⊆ I (t s) I` for the pro-`p` Iwahori subgroup `I = proIwahori` and dominant
diagonal `t`, `s`. -/
lemma dominant_doubleCoset_mul {w : SplitFinPlace E} {t s : Fin a → (LocField w.val)ˣ}
    (ht : t ∈ dominantTorus) (hs : s ∈ dominantTorus) (k l k' l' : proIwahori) :
    ∃ k'' l'' : proIwahori,
      k.val * diagGL t * l.val * (k'.val * diagGL s * l'.val) =
        k''.val * diagGL (t * s) * l''.val := by
  -- Write `l k' = u · (u⁻¹ l k')`, move `u` left across `t` and the rest right across `s`.
  obtain ⟨u, hu, h_rest⟩ : ∃ u ∈ unitriangular id (LocField w.val) ⊓ proIwahori,
      (diagGL s)⁻¹ * (u⁻¹ * (l * k').val) * diagGL s ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori hs (l * k').property
  refine ⟨k * ⟨_, conj_unitriangular_mem_proIwahori ht hu⟩, ⟨_, h_rest⟩ * l', ?_⟩
  simp [mul_assoc]

/-- The adelic elements `g` such that `dualComponent w g`, the inverse transpose of the component
of `g` at `w`, lies in a double coset `I s I`, where `I = proIwahori` and `s` is diagonal and
strictly dominant. -/
def strictlyDominantAt (w : SplitFinPlace E) : Set (GL (Fin a) (𝔸f E)) :=
  {g : GL (Fin a) (𝔸f E) | ∃ s : Fin a → (LocField w.val)ˣ, StrictMono (fun i ↦ v (s i).val) ∧
    ∃ k l : proIwahori, dualComponent w g = k.val * diagGL s * l.val}

/-- The set `New.Variety.strictlyDominantAt w` is closed under products. -/
lemma mul_mem_strictlyDominantAt {w : SplitFinPlace E} {g g' : GL (Fin a) (𝔸f E)}
    (hg : g ∈ strictlyDominantAt w) (hg' : g' ∈ strictlyDominantAt w) :
    g * g' ∈ strictlyDominantAt w := by
  obtain ⟨s, hs, k, l, hg⟩ := hg
  obtain ⟨s', hs', k', l', hg'⟩ := hg'
  refine ⟨s * s', by simpa [Pi.mul_def] using hs.mul hs', ?_⟩
  simpa only [map_mul, hg, hg'] using dominant_doubleCoset_mul hs.monotone hs'.monotone k l k' l'

/-- Let `f` be a Hecke element of level `𝔑` that is a combination of basis elements [g] with
`dualComponent w g` in some `I s I`, for `I = proIwahori` and `s` diagonal strictly dominant.
Suppose `𝔑 ∉ w̄` and the pullback of `levelGU` under `conjAtSplit w` lies in `I`. Then `f` is
regular: for `y ∈ GL_a(E)` and adelic `x`, if f(x⁻¹y⁻¹x) ≠ 0 then the characteristic polynomial of
`y` is separable. -/
lemma isRegularHecke_of_strictlyDominantAt {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) {f : heckeAlgebra (Fin a) ℂ 𝔑}
    (hf : f.val ∈ spanOn ℂ (strictlyDominantAt w)) :
    IsRegularHecke f := by
  intro y x hy
  obtain ⟨g, ⟨s, hs, k, l, hg⟩, h_coset⟩ := spanOn.exists_mem_of_cosetFn_ne_zero hf hy
  -- `x⁻¹ y⁻¹ x` differs from `g` by an element of the level, so at `w` it lies in the same double
  -- coset of `proIwahori` as `s`.
  obtain ⟨h_loc, -⟩ := conjAtSplit_dualComponent hw (QuotientGroup.eq.mp h_coset)
  -- As `s` is strictly dominant, such a point is conjugate to a diagonal `s d` with `d` in
  -- `proIwahori`.
  have h_double : k.val * diagGL s * (l.val * dualComponent w (g⁻¹ * (x⁻¹ * toFinGL y⁻¹ * x))) ∈
      iwahoriDoubleCoset s :=
    mul_mem_mul (mul_mem_mul k.prop rfl) (mul_mem l.prop (h_lev h_loc))
  have h_map_one (c : GL (Fin a) (LocField w.val)) :
      GeneralLinearGroup.map (1 : LocField w.val →+* LocField w.val) c = c := rfl
  obtain ⟨c, -, d, hd, h_conj⟩ := exists_inv_mul_mul_map_eq_diagGL_mul hs 1 (by simp) continuous_id
    (fun g ↦ ⟨g, h_map_one g⟩) h_double
  have h_diag :
      (dualComponent w x * c)⁻¹ * dualComponent w (toFinGL y⁻¹) * (dualComponent w x * c) =
        diagGL (s * d) := by
    simpa [← mul_assoc, ← hg, h_map_one] using h_conj
  -- `dualComponent w (toFinGL y⁻¹)` is by definition the transpose of `y` over `LocField w`.
  have h_charpoly : y.val.charpoly.map (algebraMap E (LocField w.val)) =
      ∏ i : Fin a, (X - C ((s * d) i).val) := by
    rw [← charpoly_map, ← charpoly_transpose,
      show (y.val.map (algebraMap E (LocField w.val)))ᵀ = (dualComponent w (toFinGL y⁻¹)).val
        from rfl,
      ← charpoly_units_conj' (dualComponent w x * c), ← charpoly_diagonal]
    congr 1
    simpa [Matrix.mul_inv_rev] using congrArg Units.val h_diag
  rw [← separable_map (algebraMap E (LocField w.val)), h_charpoly, separable_prod_X_sub_C_iff]
  have h_val_eq : (v ∘ fun i ↦ ((s * d) i).val) = fun i ↦ v (s i).val :=
    funext fun i ↦ by simpa using v_diag_eq_one_of_mem_proIwahori hd i
  exact .of_comp (f := v) (by simpa only [h_val_eq] using hs.injective)

/-- The positive powers of a Hecke element whose terms are strictly dominant at `w` are regular, if
the level at `w` lies in `proIwahori` and `𝔑` does not lie in the conjugate of `w`. -/
lemma isRegularHecke_pow_succ_of_strictlyDominantAt {w : SplitFinPlace E}
    (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) {f : heckeAlgebra (Fin a) ℂ 𝔑}
    (hf : f.val ∈ spanOn ℂ (strictlyDominantAt w)) (m : ℕ) :
    IsRegularHecke (f ^ (m + 1)) := by
  refine isRegularHecke_of_strictlyDominantAt hw h_lev ?_
  rw [SubmonoidClass.coe_pow]
  induction m with
  | zero => rwa [zero_add, pow_one]
  | succ m ih => exact spanOn.mul ih hf fun _ hg _ hg' ↦ mul_mem_strictlyDominantAt hg hg'

/-- Let the level at `w` lie in `proIwahori` and let `𝔑` not lie in the conjugate of `w`. Then some
Hecke element `b` sends vectors of level `𝔑` to vectors fixed by `proIwahori`, kills no nonzero
vector fixed by `proIwahori`, and commutes with every `c` whose terms are similitudes trivial at
`w`; the terms of `b * c` are strictly dominant at `w`. -/
lemma exists_iwahori_hecke_element (π : Representation ℂ (GL (Fin a) (𝔸f E)) W)
    {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑,
      b.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) proIwahori 1 ∧
      (∀ x ∈ levelSpace (π.comp (conjAtSplit w)) proIwahori, x ≠ 0 → π.asAlgebraHom b x ≠ 0) ∧
      ∀ c ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w).ker).carrier,
        Commute c b.val ∧ b.val * c ∈ spanOn ℂ (strictlyDominantAt w) := by
  -- On `proIwahori`-fixed vectors `b` is a central translate of an injective operator `U_t`.
  -- `ρ` is the local group at `w` on the smooth vectors of `π`; `t` is strictly dominant (`ht`).
  let ρ : Rep ℂ (GL (Fin a) (LocField w.val)) := Rep.of (smoothVectorRep (π.comp (conjAtSplit w)))
  obtain ⟨t, ht, hU_inj⟩ := exists_iwahoriHeckeHom_injective ρ (v_uniformizer _)
  -- A central `z = N⁻¹` makes the inverse of `z t` integral.
  obtain ⟨N, hN, h_int⟩ := exists_forall_mul_mem_Ô (conjAtSplit w (diagGL t)).inv.uncurry
  let z : GL (Fin a) (𝔸f E) :=
    (GeneralLinearGroup.scalar _ (principalIdele (.mk0 N (mod_cast hN))))⁻¹
  have z_central (g : GL (Fin a) (𝔸f E)) : Commute g z := (commute_scalar_GL _ g).inv_right
  -- `z` is a similitude, since its inverse, the scalar `N`, scales the standard form by `N * N`
  have hz : z ∈ GU E (Fin a) := by
    refine ⟨N * N, by simpa, 1, gram_inv_of_gram_eq ?_⟩
    simp [smul_one_eq_diagonal, ← Matrix.diagonal_natCast, Matrix.diagonal_mul_diagonal]
  have h_int_ij (i j : Fin a) : (N : 𝔸f E) * (conjAtSplit w (diagGL t))⁻¹ i j ∈ Ô E := h_int (i, j)
  have hzt : z * conjAtSplit w (diagGL t) ∈ GUPlus E (Fin a) :=
    ⟨mul_mem hz (by simp), fun i j ↦ by simpa [z, ← nsmul_eq_mul'] using h_int_ij i j⟩
  obtain ⟨b, hb_supp, hb_type, hb⟩ := exists_local_hecke_element π (J := proIwahori)
    (sep_subset _ _) 1 (fun _ hg ↦ ⟨h_lev hg, rfl⟩) hw (diagGL t) z_central hzt
  refine ⟨b, hb_type, fun x hx hx_ne h_zero ↦ ?_, fun c hc ↦ ⟨?_, ?_⟩⟩
  · have hx_fix (g : GL (Fin a) (LocField w.val)) (hg : g ∈ proIwahori) :
        π (conjAtSplit w g) x = x := by simpa using hx ⟨g, hg⟩
    let x' : levelSpace ρ.ρ proIwahori :=
      ⟨⟨x, .mono (OpenSubgroup.mem_nhds_one
          (⟨proIwahori, isOpen_proIwahori⟩ : OpenSubgroup (GL (Fin a) (LocField w.val)))) hx_fix⟩,
        fun k ↦ Subtype.ext (hx k)⟩
    -- Extend the `proIwahori`-average to a linear map `T` on `W`; then `T z⁻¹ b x = U_t x ≠ 0`.
    obtain ⟨T, hT⟩ := (Submodule.subtype _ ∘ₗ compactMean ρ.ρ proIwahori).exists_extend
    -- `ρ` acts on the smooth vectors of `π` through `conjAtSplit w`, and `U_t` is the mean
    -- over `proIwahori` of the action of `t`.
    have h_smooth (g : GL (Fin a) (LocField w.val)) (y : ρ) :
        ((ρ.ρ g y : ρ) : W) = π (conjAtSplit w g) y := rfl
    have hU_def : (iwahoriHeckeHom ρ ⟨t, ht.monotone⟩ x' : ρ) =
        compactMean ρ.ρ proIwahori (ρ.ρ (diagGL t) (x' : ρ)) := rfl
    have h_eq : (T * π z⁻¹) (π.asAlgebraHom b x) =
        ((iwahoriHeckeHom ρ ⟨t, ht.monotone⟩ x' : ρ) : W) :=
      hb T _ fun j ↦ by
        simpa [x', h_smooth, hU_def] using LinearMap.congr_fun hT (ρ.ρ (j * diagGL t) x')
    have hU : iwahoriHeckeHom ρ ⟨t, ht.monotone⟩ x' = 0 :=
      Subtype.ext (Subtype.ext (by simpa [h_zero] using h_eq.symm))
    have hx'_zero : x' = 0 := (injective_iff_map_eq_zero _).mp hU_inj x' hU
    -- `x` is the vector underlying `x'`
    exact hx_ne (congrArg (fun u : levelSpace ρ.ρ proIwahori ↦ ((u : ρ) : W)) hx'_zero)
  · refine Commute.span_left (forall_mem_image.mpr fun g hg ↦ .span_right ?_ _ hb_supp) _ hc
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have h_comm : Commute g (conjAtSplit w j * (z * conjAtSplit w (diagGL t))) := by
      simp [commute_conjAtSplit hg, z_central]
    exact h_comm.map _
  · refine spanOn.mul hb_supp hc (forall_mem_range.mpr fun j g hg ↦ ?_)
    have hg_one : dualComponent w g = 1 := MonoidHom.mem_ker.mp hg.2
    -- `dualComponent w (j z t g)` is `j · N t`, since `dualComponent` inverts the scalar `z`; `N t`
    -- is strictly dominant like `t`
    refine ⟨fun i ↦ .mk0 N (mod_cast hN) * t i, by simpa [StrictMono, zero_lt_iff, hN], j, 1, ?_⟩
    rw [map_mul, map_mul, map_mul, dualComponent_conjAtSplit, dualComponent_conjAtSplit, hg_one]
    simp [z, dualComponent, invTransposeGL, Equiv.symm, Units.ext_iff, Matrix.map_natCast,
      map_zero]

/-- An element of the Hecke algebra of level `𝔑` sends vectors of level `𝔑` to vectors of level
`𝔑`. -/
private lemma asAlgebraHom_mem_levelSpace_of_mem_levelSpace
    {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} (f : heckeAlgebra (Fin a) ℂ 𝔑) {x : W}
    (hx : x ∈ levelSpace π (levelGU (Fin a) 𝔑)) :
    π.asAlgebraHom f.val x ∈ levelSpace π (levelGU (Fin a) 𝔑) :=
  f.property.2 hx

/-- The test function. Let `π` be a representation of `GL_a(𝔸f E)` on `W`, and let `φ` be a test
vector of level `𝔑` (nonzero, of cuspidal type `(J, χ)` at `w₀` and spherical at `w₁`). Suppose `φ`
is fixed by a Hecke element `c` supported on unitary similitudes whose component at `w₁` is `1`.
Then there is a Hecke element `b` such that no power of `b * c` kills `φ`, and every positive power
is regular (nonzero at `x⁻¹y⁻¹x`, `y ∈ GL_a(E)`, only if `y` has separable characteristic
polynomial). Every positive power also sends vectors of level `𝔑` to vectors on which `J`, through
`conjAtSplit w₀`, acts by `χ`. -/
theorem exists_test_function {w₀ w₁ : SplitFinPlace E}
    {J : Subgroup (GL (Fin a) (LocField w₀.val))} {χ : J →* ℂ}
    {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} {φ : W}
    (hφ_lev : φ ∈ levelSpace π (levelGU (Fin a) 𝔑)) (hφ_test : IsTestVector 𝔑 π φ w₀ w₁ χ)
    {c : heckeAlgebra (Fin a) ℂ 𝔑}
    (hc : c.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier)
    (hcφ : π.asAlgebraHom c φ = φ) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑, ∀ m : ℕ,
      π.asAlgebraHom ((b * c) ^ m).val φ ≠ 0 ∧
      IsRegularHecke ((b * c) ^ (m + 1)) ∧
      ((b * c) ^ (m + 1)).val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ := by
  -- Take `b = b₁ b₀`, where `b₀` averages against `χ` over `J` at `w₀` and `b₁` is the element
  -- of `exists_iwahori_hecke_element` at `w₁`.
  -- `χ` is trivial on the level, because the level fixes `φ ≠ 0`.
  have hχ (g : GL (Fin a) (LocField w₀.val)) (hg : conjAtSplit w₀ g ∈ levelGU (Fin a) 𝔑) :
      ∃ h : g ∈ J, χ ⟨g, h⟩ = 1 := by
    refine ⟨hφ_test.level_le hg, smul_left_injective ℂ hφ_test.ne_zero ?_⟩
    -- both `χ ⟨g, _⟩ • φ` and `1 • φ` are the image of `φ` under `conjAtSplit w₀ g`
    exact (mem_levelSpace.mp hφ_test.isEigenvector ⟨g, _⟩).symm.trans
      (mem_levelSpace.mp hφ_lev ⟨_, hg⟩)
  obtain ⟨b₀, hb₀_supp, hb₀_type, hb₀⟩ := exists_local_hecke_element π hφ_test.le_localIntGL χ hχ
    hφ_test.notMem_star_fst 1 Commute.one_right (by simp)
  obtain ⟨b₁, hb₁_type, hb₁_ne, hb₁⟩ :=
    exists_iwahori_hecke_element π hφ_test.notMem_star_snd hφ_test.level_le_proIwahori
  -- `w₁` is neither `w₀` nor its conjugate, so the terms of `b₀ c` are trivial at `w₁`.
  have hw_star : star w₁.val ≠ w₀.val := fun h_eq ↦
    hφ_test.notMem_star_fst (by simpa [← h_eq] using hφ_test.mem_snd)
  have h_term_mem (j : J) :
      conjAtSplit w₀ j * (1 * conjAtSplit w₀ 1) ∈ GU E (Fin a) ⊓ (dualComponent w₁).ker := by
    simp [dualComponent, evalAt_conjAtSplit_of_ne _ hφ_test.place_ne.symm hw_star]
  have hb₀c : b₀.val * c.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier :=
    spanOn.mul hb₀_supp hc (forall_mem_range.mpr fun j g hg ↦ Subgroup.mul_mem _ (h_term_mem j) hg)
  obtain ⟨h_comm_val, h_supp⟩ := hb₁ _ hb₀c
  have h_comm : Commute (b₀ * c) b₁ := Subtype.ext h_comm_val
  have hb₀φ : π.asAlgebraHom b₀ φ = φ := by
    simpa using hb₀ 1 φ (by simpa using hφ_test.isEigenvector)
  -- By induction every power of `b₁ b₀ c` sends `φ` to a nonzero `proIwahori`-fixed vector.
  have h_vec (m : ℕ) :
      π.asAlgebraHom ((b₁ * (b₀ * c)) ^ m).val φ ∈
          levelSpace (π.comp (conjAtSplit w₁)) proIwahori ∧
        π.asAlgebraHom ((b₁ * (b₀ * c)) ^ m).val φ ≠ 0 := by
    induction m with
    | zero => simpa [hφ_test.ne_zero] using fun g hg ↦ hφ_test.fixed ⟨g, hg.1⟩
    | succ m ih =>
      -- `b₀ c` commutes past the power and fixes `φ`.
      have h_succ : π.asAlgebraHom ((b₁ * (b₀ * c)) ^ (m + 1)).val φ =
          π.asAlgebraHom b₁ (π.asAlgebraHom ((b₁ * (b₀ * c)) ^ m).val φ) := by
        simp [pow_succ', ((h_comm.mul_right rfl).pow_right m).right_comm, hcφ, hb₀φ]
      rw [h_succ]
      exact ⟨hb₁_type (asAlgebraHom_mem_levelSpace_of_mem_levelSpace _ hφ_lev), hb₁_ne _ ih.1 ih.2⟩
  refine ⟨b₁ * b₀, fun m ↦ ?_⟩
  rw [mul_assoc]
  refine ⟨(h_vec m).right, isRegularHecke_pow_succ_of_strictlyDominantAt hφ_test.notMem_star_snd
    hφ_test.level_le_proIwahori h_supp m, ?_⟩
  -- The power begins with `b₀`, which produces `χ`-eigenvectors.
  intro V _ _ ρ x hx
  have h_begin : (b₁ * (b₀ * c)) ^ (m + 1) = b₀ * (c * (b₁ * (b₁ * (b₀ * c)) ^ m)) := by
    rw [pow_succ', ← h_comm, mul_assoc, mul_assoc]
  rw [h_begin, MulMemClass.coe_mul, map_mul]
  exact hb₀_type (asAlgebraHom_mem_levelSpace_of_mem_levelSpace _ hx)

end New.Variety

end GrhPort5

-- Lib.Shimura.Transfer.WeightOccurs
section GrhPort6

/-!
# Coefficient systems from weights and the degrees where Hecke eigensystems occur

A weight `κ` gives a coefficient system on `GL_a(E)`. Its Hecke eigensystems occur in the degrees
given by the jumps of `κ`, in the sense of `New.Variety.OccursInWeight`: the local terms of the
Lefschetz side do not all cancel.

`Φ v` is the embedding that the CM type chooses at `v`, and `v₀` is the base infinite place fixed by
`New.CMBase E`.

* `New.Variety.occursInWeight_of_isTestEigenform`: the Hecke eigenvalues of a test eigenform occur,
  if the character of the coefficients is given by a Schur polynomial and powers of the determinant.
* `New.Variety.exists_isCoefficientSystem`: the coefficient system attached to a weight, and the
  occurrence of the eigensystems of its test vectors.

Notions from other files:
* `New.Weight`: For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.Variety.entryConj`: The endomorphism of the unitary group {g : gᴴg = 1} of matrices over R
  indexed by `n` that applies the involution of R to each entry.
* `New.jumps`: The multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + a − j}, 1 ≤ j ≤ a,
  with λ the highest weight of κ at σ.
* `New.Space.weightRep`: The representation of the rational unitary group on coordinate vectors of
  weight `(κ.1, κ.2)`, through its components at the infinite places and `New.conjWeylRep`.

## Relation to the literature

Known result: Transfer of eigensystems between unitary inner forms differing at a real place. Only
the occurrence is proved here, namely that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), with n odd and a cuspidal type at one split
place. It is proved by comparing two finite counts, without stabilisation. Source: Harris and
Labesse, Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse,
Changement de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The
topological trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math.
132 (1974).
-/

open NumberField Matrix Polynomial Fintype Finset IsAlgClosed LinearMap Submodule New.QuadField Fin

/-- An endomorphism of a finite-dimensional complex vector space all of whose positive powers have
trace zero is nilpotent. -/
lemma New.Variety.isNilpotent_of_trace_pow_succ_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {f : Module.End ℂ V} (hf : ∀ k : ℕ, (f ^ (k + 1)).trace ℂ V = 0) :
    IsNilpotent f := by
  -- The powers of `f` have the traces of the powers of zero, so the characteristic polynomials
  -- agree.
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℂ V) ℂ V := Module.Free.chooseBasis ℂ V
  have h_trace (k : ℕ) : (toMatrix b b f ^ k).trace =
      (toMatrix b b 0 ^ k).trace + ∑ e ∈ (∅ : Finset ℂ), e ^ k := by
    rw [toMatrix_pow, toMatrix_pow, ← trace_eq_matrix_trace, ← trace_eq_matrix_trace]
    cases k <;> simp [hf]
  rw [isNilpotent_iff_charpoly, ← charpoly_toMatrix f b,
    charpoly_eq_mul_of_trace_pow_add _ ∅ _ h_trace, charpoly_toMatrix, LinearMap.charpoly_zero,
    Finset.prod_empty, mul_one]

/-- For `a` odd, `rootCoeffEval` sends the variable `X 0` to minus the product of the `a` roots. -/
lemma New.Variety.rootCoeffEval_X_zero_of_odd {a : ℕ} [NeZero a] (ha : Odd a) {R : Type}
    [CommRing R] (r : Fin a → R) :
    rootCoeffEval (a := a) (univ.val.map r) (MvPolynomial.X 0) = -univ.prod r := by
  simp [rootCoeffEval, coeff_zero_eq_eval_zero, eval_prod, prod_neg, ha.neg_one_pow, -univ_val_map]

/-- Let `E` be a CM field containing ℚ(i√d₀), and let `w₁` be a finite place of `E` that is split
over the maximal real subfield and divides the level `𝔑`. Any product of the Hecke elements
`τ_{w,j}` (`tauHecke`, in the Hecke algebra of level `K(𝔑)`) at places `w` safe for `𝔑` (among other
things, `𝔑 ∉ w` and `𝔑` lies in no place over the conjugate of the place below `w`) lies in the span
of the group elements `[g]` with `g` a unitary similitude (`gᴴ g` a scalar finite idele of ℚ) whose
component at `w₁` is trivial. Here the component is taken via `dualComponent w₁`, the inverse
transpose of the `w₁`-component in `GL_a(E_{w₁})`. -/
lemma New.Variety.prod_map_tauHecke_mem_spanOn {E : Type} [Field E] [NumberField E] [IsCMField E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {w₁ : SplitFinPlace E} (hw₁ : 𝔑 ∈ w₁.val.asIdeal)
    (L : List (SafePlace 𝔑 × ℕ)) :
    (L.map tauHecke).prod.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier := by
  induction L with
  | nil => exact subset_span ⟨1, Subgroup.one_mem _, by simp [MonoidAlgebra.one_def]⟩
  | cons s L ih =>
    obtain ⟨⟨v, hv_safe⟩, j⟩ := s
    refine spanOn.mul heckeSum_mem_spanOn ih ?_
    rintro _ ⟨U, rfl⟩ g
    have h_GU : invHeckeIsogeny (v : SplitFinPlace E) U ∈ GU E (Fin a) :=
      And.left (invHeckeIsogeny_mem_GUPlus _ U)
    refine Subgroup.mul_mem _ ⟨h_GU, ?_⟩
    -- Both factors of `invHeckeIsogeny` are trivial at `w₁`, because `w₁` divides `𝔑`, whereas a
    -- safe place and the places over the conjugate of the place below it do not.
    -- (`h_notMem` says that `𝔑 ∉ v`, and `h_notMem_conj` that `𝔑` lies in no place over the
    -- conjugate of the place below `v`.)
    obtain ⟨-, h_notMem, h_notMem_conj⟩ := hv_safe
    have h_below_ne : (w₁ : FinPlace E).below (QuadField d₀) ≠
        star ((v : FinPlace E).below (QuadField d₀)) :=
      fun h_below ↦ h_notMem_conj _ h_below hw₁
    have h_ne : (w₁ : FinPlace E) ≠ (v : FinPlace E) :=
      fun h_eq ↦ h_notMem (by rwa [← h_eq])
    have h_star_ne : star (w₁ : FinPlace E) ≠ (v : FinPlace E) :=
      fun h_eq ↦ h_below_ne (by rw [← h_eq, below_star, star_star])
    suffices h_triv :
        (invHeckeIsogeny (v : SplitFinPlace E) U).map (evalAt (w₁ : FinPlace E)) = 1 by
      simp [dualComponent, h_triv]
    rw [invHeckeIsogeny, map_mul, evalAt_conjAtSplit_of_ne (hu := h_ne) (hu' := h_star_ne),
      mul_one]
    -- `uniformizerNorm v` is a norm of a local idele at `v`, so the central scalar is trivial
    -- at `w₁`.
    rw [uniformizerNorm, ← map_pow, ← map_inv, ← map_pow, ← map_inv]
    exact evalAt_centralScalar_of_ne h_below_ne _

/-- A word `L` in the Hecke operators `tauHecke` at safe places acts on a common eigenvector `φ`
of the operators `heckeSum`, with eigenvalues `θ`, by the product of the eigenvalues of its
letters. -/
lemma New.Variety.asAlgebraHom_prod_map_tauHecke_apply {E : Type} [Field E] [NumberField E]
    [IsCMField E] {a d₀ : ℕ} [HasQuadSubfield d₀ E] {W : Type} [AddCommGroup W] [Module ℂ W]
    {𝔑 : 𝓞 E} {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} {φ : W} {θ : SafePlace 𝔑 → ℕ → ℂ}
    (h_eig : ∀ (w : SafePlace 𝔑) (j : ℕ), π.asAlgebraHom (heckeSum (Fin a) ℂ w.val j) φ = θ w j • φ)
    (L : List (SafePlace 𝔑 × ℕ)) :
    π.asAlgebraHom (L.map tauHecke).prod.val φ = (L.map ↿θ).prod • φ := by
  induction L with
  | nil => simp
  | cons s L ih =>
    have h_head : π.asAlgebraHom (tauHecke s).val φ = ↿θ s • φ := h_eig s.1 s.2
    simp [ih, h_head, smul_smul, mul_comm, -SubmonoidClass.coe_list_prod]

/-- The local terms of a regular element `y`, summed over the marked eigenvalue. Let `q` be the
Schur polynomial of `l` at `Φ v₀`, and `(-X 0) ^ m` (for `a` odd, the `m`-th power of the product of
the roots) at the conjugate of `Φ v₀` and at the `Φ v` with `v ≠ v₀`. Let `μ k` be the numbered
roots of `y` at `Φ v₀`. The `k`-th term is the `k`-th Lagrange basis polynomial of the `μ` at
`μ k * X`, times the product over `σ` of `q σ` at `lieRoots`. These are the roots `r` of `σ y`,
taken as `r X` if the eigenline of `r` lies in the Lie algebra and as `r` otherwise: at `Φ v₀` only
the marked root, at its conjugate all but one, at the other `Φ v` all, at their conjugates none.
Then the sum is the product over `σ` of the values of `q σ` at the eigenvalues of `σ y`, times
`∑ k, X ^ l k` shifted by a fixed power of `X`. -/
lemma New.Variety.sum_basis_comp_mul_prod_rootCoeffEval_eq {E : Type} [Field E] [CMBase E] {a : ℕ}
    [NeZero a] (ha : Odd a) {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {y : GL (Fin a) E} (hy : y.val.charpoly.Separable) :
    ∑ k : Fin a,
        (Lagrange.basis univ (numberedRoots (Φ v₀) y.val.charpoly) k).comp
            (X * C (numberedRoots (Φ v₀) y.val.charpoly k)) *
          ∏ σ : E →+* ℂ, rootCoeffEval
            (lieRoots y.val.charpoly (numberedRoots (Φ v₀) y.val.charpoly k) σ) (q σ) =
      C (∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ)) *
        ∑ k : Fin a, X ^ (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l k) := by
  -- Evaluate the factor at each embedding. Only the one at `Φ v₀` depends on the marked root `r k`,
  -- and there the sum over `k` is `sum_lagrange_smul_rootCoeffEval`; the others are constants
  -- times powers of `X`.
  set P : E[X] := y.val.charpoly
  set r : Fin a ↪ ℂ := numberedRoots (Φ v₀) P
  let s (σ : E →+* ℂ) : ℂ := rootCoeffEval (P.map σ).roots (q σ)
  have h_roots (σ : E →+* ℂ) : (P.map σ).roots = univ.val.map (numberedRoots σ P : Fin a ↪ ℂ) :=
    roots_eq_map_numberedRoots hy σ
  -- At `Φ v₀` only the marked root is multiplied by `X`.
  have h_marked (k : Fin a) : lieRoots P (r k) (Φ v₀) =
      univ.val.map fun k' : Fin a ↦ (if k' = k then X else 1) * C (r k') := by
    simp [lieRoots, IsLieRoot, h_roots, r, -ite_mul, -univ_val_map]
  -- At its conjugate `a - 1` roots are multiplied by `X`.
  have h_conj (k : Fin a) : rootCoeffEval (lieRoots P (r k) (star (Φ v₀))) (q (star (Φ v₀))) =
      X ^ (m * (a - 1)) * C (s (star (Φ v₀))) := by
    simp only [s, lieRoots, hq_conj, roots_map_conjugate]
    -- `ite_mul` is left out so that the factors `if … then X else 1` stay whole for `prod_ite`
    simp [IsLieRoot, h_roots, rootCoeffEval_X_zero_of_odd ha, -ite_mul,
      (RingHom.injective _).eq_iff,
      prod_ite, filter_ne', mul_pow, r, ← pow_mul', prod_mul_distrib, -univ_val_map]
  -- At another place `v` all `a` roots at `Φ v` are multiplied by `X`, and none at its conjugate.
  have h_other (k : Fin a) (v : {v // v ≠ v₀}) :
      rootCoeffEval (lieRoots P (r k) (Φ v.val)) (q (Φ v.val)) = X ^ (m * a) * C (s (Φ v.val)) := by
    simp [s, hq_other v v.prop, lieRoots, IsLieRoot, v.prop, h_roots,
      rootCoeffEval_X_zero_of_odd ha,
      mul_pow, prod_mul_distrib, -univ_val_map]
    -- what is left is `A ^ m * (X ^ a) ^ m = X ^ (m * a) * A ^ m`
    ring
  have h_other_conj (k : Fin a) (v : {v // v ≠ v₀}) :
      rootCoeffEval (lieRoots P (r k) (star (Φ v.val))) (q (star (Φ v.val))) =
        C (s (star (Φ v.val))) := by
    simp [s, lieRoots, IsLieRoot, v.prop, ← rootCoeffEval_map]
  have h_sum_marked : ∑ k : Fin a, (Lagrange.basis univ r k).comp (X * C (r k)) *
      rootCoeffEval (lieRoots P (r k) (Φ v₀)) (q (Φ v₀)) = C (s (Φ v₀)) * ∑ k : Fin a, X ^ l k := by
    simpa only [h_marked, s, h_roots, hq, smul_eq_mul, comp_eq_aeval] using
      sum_lagrange_smul_rootCoeffEval l r
  -- The factors at the embeddings other than `Φ v₀` do not depend on `k`: they give `X ^ N * C c`.
  set N : ℕ := m * (a - 1 + a * (Core.numInfPlaces E - 1)) with hN
  set c : ℂ := s (star (Φ v₀)) * ∏ v : {v // v ≠ v₀}, s (Φ v.val) * s (star (Φ v.val)) with hc
  have h_prod (k : Fin a) : ∏ σ : E →+* ℂ, rootCoeffEval (lieRoots P (r k) σ) (q σ) =
      X ^ N * C c * rootCoeffEval (lieRoots P (r k) (Φ v₀)) (q (Φ v₀)) := by
    simp [hN, hc, prod_embeddings_eq_prod_pairs, prod_eq_mul_prod_subtype_ne _ v₀, h_conj, h_other,
      h_other_conj, prod_mul_distrib]
    ring
  have h_const : ∏ σ : E →+* ℂ, s σ = s (Φ v₀) * c := by
    rw [hc, prod_embeddings_eq_prod_pairs, prod_eq_mul_prod_subtype_ne _ v₀, mul_assoc]
  calc _ = X ^ N * C c * ∑ k : Fin a, (Lagrange.basis univ r k).comp (X * C (r k)) *
        rootCoeffEval (lieRoots P (r k) (Φ v₀)) (q (Φ v₀)) := by
        simp only [h_prod, mul_sum, mul_left_comm]
    _ = C (∏ σ : E →+* ℂ, s σ) * ∑ k : Fin a, X ^ (N + l k) := by
        simp only [h_sum_marked, h_const, pow_add, ← mul_sum, map_mul]
        ring

/-- Comparison of trace formulas, for `a` odd and `𝔑` neat. Let the trace of `ξ y⁻¹` at regular `y`
be the product of the values of `q σ` at the eigenvalues of `σ y` (`q` as in
`sum_basis_comp_mul_prod_rootCoeffEval_eq`), and let `f` be regular of cuspidal type `χ` at `w₀`. If
`f` is null (`New.Variety.IsNullHecke`) in the weight `l j + m (a - 1 + a (n - 1))`, `n` the number
of infinite places of `E`, then `f` has trace zero on the definite forms with coefficients in
`ξ`. -/
lemma New.Variety.trace_definiteForms_rep_eq_zero_of_isNullHecke {E : Type} [Field E] [CMBase E]
    {a : ℕ} [NeZero a] (ha : Odd a) {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {ξ : Representation ℂ (GL (Fin a) E) W} {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ}
    {l : Fin a → ℕ} {m : ℕ}
    (h_char : ∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ))
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑)
    {f : heckeAlgebra (Fin a) ℂ 𝔑} (h_reg : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL (Fin a) (LocField w₀.val))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (h_type : f.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ) {j : Fin a}
    (h_null : IsNullHecke (∑ σ : E →+* ℂ, (q σ).totalDegree + 1)
      (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j) f) :
    (definiteForms.rep 𝔑 ξ f).trace ℂ (definiteForms 𝔑 ξ) = 0 := by
  classical
  -- The definite trace formula writes the trace as an orbit sum weighted by the `X ^ d`
  -- coefficients of the local terms, divided by `mult`. By `finsum_countTerm_marked_eq_definite`
  -- this equals the marked orbit sum, which `h_null` kills.
  set d : ℕ := m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j
  have h_fin : (countTerm True f 1).support.Finite := (h_null h_reg 1).left
  have h_sum (α : Fin (∑ σ, (q σ).totalDegree + 1) → 𝓞 E) :
      ∑ᶠ c, countTerm True f (fun P μ ↦ (localTerm (2 * α) P μ).coeff d) c = 0 :=
    (h_null h_reg α).right
  -- `X ^ d` occurs `mult` times in the sum of powers of `X` in
  -- `sum_basis_comp_mul_prod_rootCoeffEval_eq`.
  let mult : ℕ := #{k | l j = l k}
  have h_mult : (mult : ℂ) ≠ 0 := by simp [mult]
  let lagrange (P : E[X]) (k : Fin a) : ℂ[X] :=
    (Lagrange.basis univ (numberedRoots (Φ v₀) P) k).comp (X * C (numberedRoots (Φ v₀) P k))
  let w (P : E[X]) (k : Fin a) : ℂ :=
    (lagrange P k * ∏ σ, rootCoeffEval (lieRoots P (numberedRoots (Φ v₀) P k) σ) (q σ)).coeff d /
      mult
  have h_weight (y : GL (Fin a) E) (hy : y.val.charpoly.Separable) :
      (ξ y⁻¹).trace ℂ W = ∑ k, w y.val.charpoly k := by
    rw [← sum_div, ← finsetSum_coeff, sum_basis_comp_mul_prod_rootCoeffEval_eq ha hq hq_conj
      hq_other hy, ← h_char y hy,
      eq_div_iff h_mult]
    simp [d, mult]
  have h_both : ∀ ε : Prop, (countTerm ε f 1).support.Finite :=
    Prop.forall.mpr ⟨finite_support_countTerm_definite hN f 1, h_fin⟩
  have h_trace : (definiteForms.rep 𝔑 ξ f).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ c, countTerm True f w c := by
    calc _ = ∑ᶠ c, countTerm False f w c :=
          trace_definiteForms_eq_finsum_countTerm ξ hN h_reg h_weight
      _ = _ :=
          (finsum_countTerm_marked_eq_definite hN (by simpa using ha) h_reg hχ h_type w h_both).symm
  rw [h_trace]
  -- Both sums run over the finite set `h_fin.toFinset`, and the constant `mult` cancels.
  simp_rw [finsum_countTerm_eq_sum _ h_fin, ← sum_coe_sort h_fin.toFinset, w, mul_div_assoc',
    ← sum_div, div_eq_zero_iff, h_mult, or_false] at h_sum ⊢
  -- A class `c` has a characteristic polynomial `P c` and a marked root, numbered `μ c`. Now
  -- `h_sum` says that the linear form `L` (multiply by the Lagrange factor, take the `X ^ d`
  -- coefficient, sum over classes) kills the products `∏ (1 - σ (2 α) t)`, `t` in `lieRoots`, for
  -- all `α`; by `map_prod_rootCoeffEval_eq_zero` it then kills the products of the `q σ`.
  -- `c.val.out` is a triple (frame, element `y`, marked index), as in `countTerm`
  let P (c : h_fin.toFinset) : E[X] := c.val.out.snd.fst.val.charpoly
  let μ (c : h_fin.toFinset) : Fin a := c.val.out.snd.snd
  let L : (h_fin.toFinset → ℂ[X]) →ₗ[ℂ] ℂ :=
    dotProductBilin ℂ ℂ (fun c : h_fin.toFinset ↦ countTerm True f 1 c) ∘ₗ
      (lcoeff ℂ d).compLeft h_fin.toFinset ∘ₗ mulLeft ℂ fun c ↦ lagrange (P c) (μ c)
  have h_card (c : h_fin.toFinset) (σ : E →+* ℂ) :
      (lieRoots (P c) (numberedRoots (Φ v₀) (P c) (μ c)) σ).card = a := by
    simp [P, lieRoots, card_roots_eq_natDegree]
  have h_degree (σ : E →+* ℂ) :
      (q σ).totalDegree ≤ Fintype.card (Fin (∑ τ, (q τ).totalDegree + 1)) := by
    simp [sum_eq_add_sum_subtype_ne _ σ, add_assoc]
  change L (fun c ↦ ∏ σ, rootCoeffEval
    (lieRoots (P c) (numberedRoots (Φ v₀) (P c) (μ c)) σ) (q σ)) = 0
  exact map_prod_rootCoeffEval_eq_zero h_degree algebraicIndependent_embedding_two_mul h_card L
    h_sum

/-- `φ` is a definite form of level `𝔑` with coefficients in `ξ`, a test vector, and an
eigenvector of the Hecke operators at the safe places with eigenvalues `θ`. -/
structure New.Variety.IsTestEigenform {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {W : Type} [AddCommGroup W] [Module ℂ W] (𝔑 : 𝓞 E)
    (ξ : Representation ℂ (GL (Fin a) E) W) (φ : GL (Fin a) (𝔸f E) → W)
    (θ : SafePlace 𝔑 → ℕ → ℂ) : Prop where
  /-- `φ` is a form on the definite frames. -/
  mem_definiteForms : φ ∈ definiteForms 𝔑 ξ
  /-- `φ` is a test vector at some split places `w₀`, `w₁`, for some type `(J, χ)` at `w₀`. -/
  exists_isTestVector : ∃ (w₀ w₁ : SplitFinPlace E)
    (J : Subgroup (GL (Fin a) (LocField w₀.val))) (χ : J →* ℂ),
    IsTestVector 𝔑 (rightRegular ℂ (GL (Fin a) (𝔸f E)) W) φ w₀ w₁ χ
  /-- The `j`-th Hecke operator at `w` multiplies `φ` by `θ w j`. -/
  heckeSum_apply (w : SafePlace 𝔑) (j : ℕ) :
    (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom (heckeSum (Fin a) ℂ w.val j) φ =
      θ w j • φ

/-- Let `a` be odd and `𝔑` neat. Suppose the trace of `ξ y⁻¹` at regular `y` is the product over `σ`
of the values of `q σ` at the eigenvalues of `σ y`, where `q` is the Schur polynomial of `l` at
`Φ v₀` and `(-X 0) ^ m` at the other `Φ v` and at the conjugate of `Φ v₀`. Let `θ` be the Hecke
eigenvalues at the safe places of a test eigenform of level `𝔑` with coefficients in `ξ`. Then `θ`
occurs (`New.Variety.OccursInWeight`, with parameter `∑ σ, deg (q σ) + 1`) in the weight
`l j + m (a - 1 + a (n - 1))` for every `j`, where `n` is the number of infinite places of `E`:
every combination `p` of `tauHecke` words with `p θ = 1` has a Hecke multiple `b p` that is not null
in that weight. -/
lemma New.Variety.occursInWeight_of_isTestEigenform {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] [NeZero a] (ha : Odd a) {W : Type} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] {ξ : Representation ℂ (GL (Fin a) E) W}
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (h_char : ∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ))
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑)
    {φ : GL (Fin a) (𝔸f E) → W} {θ : SafePlace 𝔑 → ℕ → ℂ} (h_form : IsTestEigenform 𝔑 ξ φ θ)
    (j : Fin a) :
    OccursInWeight a (∑ σ : E →+* ℂ, (q σ).totalDegree + 1) θ
      (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j) := by
  -- Suppose all `b * p` are null in this weight, where the polynomial `p` in the Hecke operators
  -- fixes `φ`. For the test function `b` all positive powers of `b * p` then have trace zero, so
  -- `b * p` acts nilpotently on forms; but none of its powers kills `φ`.
  have hφ : φ ∈ definiteForms 𝔑 ξ := h_form.mem_definiteForms
  obtain ⟨w₀, w₁, J, χ, h_test⟩ := h_form.exists_isTestVector
  -- `p` is the combination `∑ c L • L` of words `L ∈ s` in the Hecke operators, with
  -- `∑ c L * θ(L) = 1` (`hc`); `h_null` says that every `b * p` is null in this weight
  intro s c hc h_null
  set p : heckeAlgebra (Fin a) ℂ 𝔑 := ∑ L ∈ s, c L • (L.map tauHecke).prod with hp
  -- `coe_list_prod` is left out of the two `simp` calls: it would rewrite the coerced products to
  -- `List.map (Subtype.val ∘ tauHecke)`, which the lemmas on words no longer match
  have h_supp : p.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier := by
    simp [hp, prod_map_tauHecke_mem_spanOn h_test.mem_snd, sum_mem, smul_mem,
      -SubmonoidClass.coe_list_prod]
  have h_fix : (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom p.val φ = φ := by
    simp [hp, asAlgebraHom_prod_map_tauHecke_apply h_form.heckeSum_apply, hc, smul_smul,
      ← Finset.sum_smul, -SubmonoidClass.coe_list_prod]
  -- No power of `b * p` kills `φ`; the positive ones are regular and of type `χ` at `w₀`.
  obtain ⟨b, hb⟩ : ∃ b : heckeAlgebra (Fin a) ℂ 𝔑, ∀ m : ℕ,
      (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom ((b * p) ^ m).val φ ≠ 0 ∧
        IsRegularHecke ((b * p) ^ (m + 1)) ∧
        ((b * p) ^ (m + 1)).val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ :=
    exists_test_function (Submodule.mem_inf.mp hφ).right h_test h_supp h_fix
  have h_finite_forms : Module.Finite ℂ (definiteForms 𝔑 ξ) := finite_definiteForms ξ hN
  have h_nilpotent : IsNilpotent (definiteForms.rep 𝔑 ξ (b * p)) := by
    refine isNilpotent_of_trace_pow_succ_eq_zero fun k ↦ ?_
    obtain ⟨-, h_reg, h_type⟩ := hb k
    rw [← map_pow]
    refine trace_definiteForms_rep_eq_zero_of_isNullHecke ha h_char hq hq_conj hq_other hN h_reg
      h_test.isCuspidalType h_type
      (j := j) ?_
    rw [pow_succ, ← mul_assoc]
    exact h_null _
  obtain ⟨k, hk⟩ := h_nilpotent
  have h_kill : definiteForms.rep 𝔑 ξ ((b * p) ^ k) ⟨φ, hφ⟩ = 0 := by
    rw [map_pow, hk, LinearMap.zero_apply]
  exact (hb k).left (congrArg Subtype.val h_kill)

/-- Inverting nonzero numbers `r i` and reversing their order in a generalized Vandermonde
determinant amounts to replacing the exponents `w j` by `a - 1 - w j.rev`, up to the factor
`(∏ r) ^ (1 - a)`. -/
lemma New.Variety.det_inv_rev_zpow {a : ℕ} {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0)
    (w : Fin a → ℤ) :
    (of fun i j : Fin a ↦ (r i.rev)⁻¹ ^ w j).det =
      univ.prod r ^ (1 - a : ℤ) * (of fun i j : Fin a ↦ r i ^ (a - 1 - w j.rev)).det := by
  rw [← det_zpow_add h_ne, ← det_submatrix_equiv_self revPerm
    (of fun i j : Fin a ↦ r i ^ ((1 - a : ℤ) + (a - 1 - w j.rev)))]
  simp [← add_sub_assoc, submatrix]

/-- The bialternant formula with integer exponents: if `l = m + k`, then the Schur polynomial of `l`
at nonzero numbers `r i`, times the Vandermonde determinant, is `(∏ r) ^ m * det (r i ^ k j)`. -/
lemma New.Variety.rootCoeffEval_genericSchur_mul_det_zpow {a : ℕ} {r : Fin a → ℂ}
    (h_ne : ∀ i : Fin a, r i ≠ 0)
    {l : Fin a → ℕ} {m : ℕ} {k : Fin a → ℤ} (hl : ∀ j : Fin a, (l j : ℤ) = m + k j) :
    rootCoeffEval (univ.val.map r) (genericSchur l) * (of fun i j : Fin a ↦ r i ^ (j : ℤ)).det =
      univ.prod r ^ m * (of fun i j : Fin a ↦ r i ^ k j).det := by
  have h_exponents :
      (of fun i j : Fin a ↦ r i ^ l j) = of fun i j : Fin a ↦ r i ^ ((m : ℤ) + k j) := by
    simp_rw [← zpow_natCast, hl]
  have h_vandermonde : vandermonde r = of fun i j : Fin a ↦ r i ^ (j : ℤ) := by
    simp [vandermonde]
  rw [← h_vandermonde, rootCoeffEval_genericSchur_mul_det, h_exponents, det_zpow_add h_ne,
    zpow_natCast]

open scoped Classical in
/-- Weyl's character formula for a twist of `weylRep κ.1 κ.2`, for `a` odd. At the places `v` with
`p v` the regular element `y` enters through `Φ v y⁻¹`, at the others through the transpose of
its conjugate. The character, times the `m`-th power of the norm of `det y`, is the product of the
values of `q σ` at the eigenvalues of `σ y`. Above each place one `q σ` gives `det ^ m`; the other
is a Schur polynomial whose exponents come from those, `u v`, of Weyl's formula. -/
lemma New.Variety.mul_trace_weylRep_eq_prod_rootCoeffEval {E : Type} [Field E] [CMType E] {a : ℕ}
    [NeZero a]
    (ha : Odd a) (κ : Weight E) (p : InfinitePlace E → Prop) {u : InfinitePlace E → Fin a → ℤ}
    (hu : ∀ (v : InfinitePlace E) (j : Fin a),
      u v j = κ.2 v + ↑(diagramWeight (rankAt fun _ : InfinitePlace E ↦ Fin a) κ.1 (v, j.rev) + j))
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : (E →+* ℂ) → Fin a → ℕ} {m : ℕ}
    (hl_pos : ∀ v : InfinitePlace E, p v → ∀ j : Fin a, (l (Φ v) j : ℤ) = m + (a - 1 - u v j.rev))
    (hq_pos : ∀ v : InfinitePlace E, p v → q (Φ v) = genericSchur (l (Φ v)))
    (hq_conj_pos : ∀ v : InfinitePlace E, p v → q (star (Φ v)) = (-.X 0) ^ m)
    (hl_neg : ∀ v : InfinitePlace E, ¬p v → ∀ j : Fin a, (l (star (Φ v)) j : ℤ) = m + u v j)
    (hq_neg : ∀ v : InfinitePlace E, ¬p v → q (Φ v) = (-.X 0) ^ m)
    (hq_conj_neg : ∀ v : InfinitePlace E, ¬p v → q (star (Φ v)) = genericSchur (l (star (Φ v))))
    {y : GL (Fin a) E} (hy : y.val.charpoly.Separable) :
    (∏ σ : E →+* ℂ, σ y.val.det) ^ m *
        (weylRep κ.1 κ.2 fun v : InfinitePlace E ↦
          if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).trace =
      ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ) := by
  -- Number the eigenvalues `r σ` of `σ y`, and the eigenvalues `x v` of the component at `v`.
  let r (σ : E →+* ℂ) : Fin a ↪ ℂ := numberedRoots σ y.val.charpoly
  have h_roots (σ : E →+* ℂ) : (y.val.charpoly.map σ).roots = univ.val.map (r σ) :=
    roots_eq_map_numberedRoots hy σ
  have h_ne (σ : E →+* ℂ) (i : Fin a) : r σ i ≠ 0 :=
    spectrum.ne_zero_of_mem_of_unit (mem_spectrum_of_isRoot_charpoly (isRoot_numberedRoots hy σ i))
  have h_det (σ : E →+* ℂ) : σ y.val.det = univ.prod (r σ) := by
    simp [RingHom.map_det, det_eq_prod_roots_charpoly, charpoly_map, h_roots, List.prod_ofFn]
  have hx_inj (v : InfinitePlace E) :
      Function.Injective fun i : Fin a ↦ if p v then (r (Φ v) i.rev)⁻¹ else r (star (Φ v)) i := by
    intro i j
    by_cases hv : p v <;> simp [hv]
  let x (v : InfinitePlace E) : Fin a ↪ ℂ :=
    ⟨fun i ↦ if p v then (r (Φ v) i.rev)⁻¹ else r (star (Φ v)) i, hx_inj v⟩
  have hx_root (v : InfinitePlace E) (i : Fin a) : IsRoot
      (if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).val.charpoly (x v i) := by
    by_cases hv : p v
    · -- `coe_units_inv` and `IsRoot.def` are erased because with them simp rewrites the goal past
      -- `mem_spectrum_iff_isRoot_charpoly`.
      simpa [x, hv, -coe_units_inv, -IsRoot.def, ← mem_spectrum_iff_isRoot_charpoly] using
        isRoot_numberedRoots hy (Φ v) i.rev
    · simpa [x, hv] using isRoot_numberedRoots hy (star (Φ v)) i
  -- Multiply by the Vandermonde determinants of the `x v`, apply Weyl's formula, and compare the
  -- factors place by place.
  apply mul_right_cancel₀
    (prod_ne_zero_iff.mpr fun v (_hv : v ∈ univ) ↦ det_vandermonde_ne_zero_iff.mpr (x v).injective)
  -- Weyl's formula turns the trace times the Vandermonde determinants into a product over the
  -- places `v` of determinants in the `x v`, with the exponents `u v`.
  simp_rw [mul_assoc, trace_weylRep _ _ hx_root, ← hu]
  -- The other side is a product over the embeddings; they come in pairs `Φ v`, `star (Φ v)`.
  simp_rw [h_det, h_roots, prod_embeddings_eq_prod_pairs, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [show vandermonde (x v) = of fun i j : Fin a ↦ x v i ^ (j : ℤ) by simp [vandermonde]]
  by_cases hv : p v
  · -- Both determinants in the inverted eigenvalues give the same factor `(∏ r) ^ (1 - a)`.
    have h_bialternant : rootCoeffEval (univ.val.map (r (Φ v))) (genericSchur (l (Φ v))) *
        (of fun i j : Fin a ↦ r (Φ v) i ^ (j : ℤ)).det = univ.prod (r (Φ v)) ^ m *
        (of fun i j : Fin a ↦ r (Φ v) i ^ (a - 1 - u v j.rev)).det :=
      rootCoeffEval_genericSchur_mul_det_zpow (h_ne (Φ v)) (hl_pos v hv)
    have h_rev (j : Fin a) : (a - 1 - j.rev : ℤ) = j := by simp [Fin.val_rev]
    simp only [hq_pos v hv, hq_conj_pos v hv, x, hv, ite_true, Function.Embedding.coeFn_mk, h_rev,
      map_pow, map_neg, det_inv_rev_zpow (h_ne (Φ v)), rootCoeffEval_X_zero_of_odd ha, neg_neg,
      prod_mul_distrib]
    -- What is left is `h_bialternant` times the factors that the two sides share.
    linear_combination
      -univ.prod (r (star (Φ v))) ^ m * univ.prod (r (Φ v)) ^ (1 - a : ℤ) * h_bialternant
  · have h_bialternant :
        rootCoeffEval (univ.val.map (r (star (Φ v)))) (genericSchur (l (star (Φ v)))) *
        (of fun i j : Fin a ↦ r (star (Φ v)) i ^ (j : ℤ)).det = univ.prod (r (star (Φ v))) ^ m *
        (of fun i j : Fin a ↦ r (star (Φ v)) i ^ u v j).det :=
      rootCoeffEval_genericSchur_mul_det_zpow (h_ne (star (Φ v))) (hl_neg v hv)
    simp only [hq_neg v hv, hq_conj_neg v hv, x, hv, ite_false, Function.Embedding.coeFn_mk,
      map_pow, map_neg, rootCoeffEval_X_zero_of_odd ha, neg_neg, prod_mul_distrib]
    linear_combination -univ.prod (r (Φ v)) ^ m * h_bialternant

/-- In the representation `weylRep κ.1 κ.2` of weight `κ` (`New.weylRep`), a family whose component
at `v` is the scalar `t ^ ε v` acts by a power of `t`: the exponent is the sum of the `ε v` times
the degree of the weight at `v`. -/
lemma New.Variety.weylRep_of_scalar {E : Type} [Field E] [NumberField E] {a : ℕ} (κ : Weight E)
    {t : ℂ} (ht : t ≠ 0) {ε : InfinitePlace E → ℤ} {g : InfinitePlace E → GL (Fin a) ℂ}
    (hg : ∀ v : InfinitePlace E, (g v).val = t ^ ε v • 1) :
    weylRep κ.1 κ.2 g =
      t ^ (∑ v : InfinitePlace E, ε v * (a * κ.2 v + ∑ h ∈ Finset.range a, h * κ.1 v h)) • 1 := by
  -- On each component the scalar `t ^ ε v` acts through the Schur functor by its degree; the
  -- exponents add up.
  simp [weylRep, hg, schur_smul, Units.smul_def, smul_smul, ← zpow_natCast, ← _root_.zpow_mul,
    ← DiscreteSeries.zpow_sum_of_ne_zero ht, ← zpow_add₀ ht, mul_add, sum_add_distrib, mul_assoc]

open scoped Classical in
/-- The complex embeddings of `QuadField d₀` are `s₀` and its conjugate. -/
lemma New.Variety.pair_star_eq_univ {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s₀ : QuadField d₀ →+* ℂ) :
    ({star s₀, s₀} : Finset (QuadField d₀ →+* ℂ)) = univ := by
  exact eq_univ_of_card _ (by simp [Embeddings.card, finrank_eq_two])

private lemma New.Variety.eq_star_or_eq {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s s₀ : QuadField d₀ →+* ℂ) :
    s = star s₀ ∨ s = s₀ := by
  classical
  simpa [← pair_star_eq_univ s₀] using mem_univ s

/-- Exactly one of `s` and its conjugate is `s₀`. -/
lemma New.Variety.conjugate_eq_iff_ne {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s s₀ : QuadField d₀ →+* ℂ) :
    ComplexEmbedding.conjugate s = s₀ ↔ s ≠ s₀ := by
  change star s = s₀ ↔ s ≠ s₀
  rcases eq_star_or_eq s s₀ with rfl | rfl <;> simp

open scoped Classical in
/-- An embedding of `E` restricts to `s₀` or to its conjugate. -/
lemma New.Variety.apply_eq_ite_comp_eq {E : Type} [Field E] {d₀ : ℕ} [Fact (d₀ % 4 = 3)]
    (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (σ : E →+* ℂ) (x : QuadField d₀) :
    σ (i x) = if σ.comp i = s₀ then s₀ x else star s₀ x := by
  have h_ne : star s₀ ≠ s₀ := by simp
  rw [← RingHom.comp_apply σ i x]
  rcases eq_star_or_eq (σ.comp i) s₀ with h_star | h_self
  · simp [h_star, h_ne]
  · simp [h_self]

open scoped Classical in
/-- An extension to `GL (Fin a) E` of the embedding of the unitary group at the infinite places:
`z` goes to `Φ v z` if `p v` holds, and to the inverse transpose of its conjugate if not. -/
noncomputable def New.Variety.extendedEmbedding {E : Type} [Field E] [CMType E] {a : ℕ}
    (p : InfinitePlace E → Prop) : GL (Fin a) E →* InfinitePlace E → GL (Fin a) ℂ :=
  MonoidHom.mk' (fun z v ↦ if p v then z.map (Φ v) else transposeGL (z⁻¹.map (star (Φ v))))
    (by simp +contextual [funext_iff, apply_ite, Units.ext_iff])

/-- The matrices of weight `κ` along `extendedEmbedding p`, twisted by the `-m`-th power of the
norm of the determinant. -/
noncomputable def New.Variety.twistedWeylMatrix {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) :
    GL (Fin a) E →* Matrix (WeylIndex (Fin a) κ.1) (WeylIndex (Fin a) κ.1) ℂ where
  toFun z := (∏ σ : E →+* ℂ, σ z⁻¹.val.det) ^ m • weylRep κ.1 κ.2 (extendedEmbedding p z)
  map_one' := by simp
  map_mul' := by simp [prod_mul_distrib, smul_smul, mul_pow]

/-- The representation given by the matrices `twistedWeylMatrix κ p m`. -/
noncomputable def New.Variety.twistedWeylRep {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) :
    Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ) :=
  toLinAlgEquiv'.toMonoidHom.comp (twistedWeylMatrix κ p m)

/-- For unitary `y`, `twistedWeylRep κ p m y` is the action of `ȳ` in weight `κ`. -/
lemma New.Variety.weightRep_entryConj_eq_twistedWeylRep {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) (y : U (1 : Matrix (Fin a) (Fin a) E)) :
    (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = twistedWeylRep κ p m y.val := by
  -- The determinant has norm one, and both branches of the embedding at `v` are `Φ v y`; on the
  -- other side `entryConj` and `stdSpace_weightRep_apply` each conjugate the entries once.
  have h_unitary : y.val.valᴴ * 1 * y.val.val = 1 := y.prop
  have h_norm (v : InfinitePlace E) :
      Φ v y.val.val.det * starRingEnd ℂ (Φ v y.val.val.det) = 1 := by
    simpa [mul_comm] using congrArg (fun M : Matrix (Fin a) (Fin a) E ↦ Φ v M.det) h_unitary
  have h_embedding : extendedEmbedding p y.val =
      fun v ↦ .map ((Φ v).comp (starRingEnd E)) (entryConj y).val := by
    ext v
    simp [extendedEmbedding, entryConj, invTransposeGL, transposeGL, starRingEnd_apply (R := E),
      apply_ite, Matrix.ite_apply, ← map_inv, inv_eq_left_inv y.prop]
  refine LinearMap.ext fun w ↦ (stdSpace_weightRep_apply (entryConj y) w).trans ?_
  simp [twistedWeylRep, twistedWeylMatrix, prod_embeddings_eq_prod_pairs, h_norm, h_embedding]

/-- Let `E` be a CM field with chosen embeddings `Φ v`, let `i : ℚ(i√d₀) →+* E`, and let `s₀` be a
complex embedding of ℚ(i√d₀). Let `p v` mean that `Φ v` extends `s₀`, and consider the
representation `twistedWeylRep κ p m` of `GL_a(E)` given by the matrices `twistedWeylMatrix κ p m`
for the weight `κ`. Then there is one integer `A` such that, for every `x` in `(QuadField d₀)ˣ`, the
scalar matrix `i(x̄)` acts by `s̄₀ x ^ (-A) * s₀ x ^ (-μ)`, where `μ` is `m * a` times the number of
infinite places of `E`. -/
lemma New.Variety.exists_twistedWeylRep_scalar {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [Fact (d₀ % 4 = 3)] (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (κ : Weight E) (m : ℕ) :
    ∃ A : ℤ, ∀ x : (QuadField d₀)ˣ,
      twistedWeylRep κ (fun v : InfinitePlace E ↦ (Φ v).comp i = s₀) m
          (GeneralLinearGroup.scalar (Fin a) (star (x.map i))) =
        (star s₀ x ^ (-A) * s₀ x ^ (-(m * a * Core.numInfPlaces E : ℕ) : ℤ)) • 1 := by
  classical
  -- The twist gives `(s₀ x * star s₀ x)⁻¹ ^ μ`, and the weight gives `star s₀ x ^ B`.
  let p (v : InfinitePlace E) : Prop := (Φ v).comp i = s₀
  let ε (v : InfinitePlace E) : ℤ := if p v then 1 else -1
  let B : ℤ := ∑ v, ε v * (a * κ.2 v + ∑ h ∈ range a, h * κ.1 v h)
  set μ : ℕ := m * a * Core.numInfPlaces E with hμ
  refine ⟨μ - B, fun x ↦ ?_⟩
  set z : GL (Fin a) E := GeneralLinearGroup.scalar (Fin a) (star (x.map i)) with hz
  have h_embedding (v : InfinitePlace E) :
      (extendedEmbedding p z v).val = star s₀ x ^ ε v • 1 := by
    by_cases hv : (Φ v).comp i = s₀ <;>
      simp [extendedEmbedding, hz, ε, p, hv, apply_eq_ite_comp_eq i s₀, conjugate_eq_iff_ne,
        smul_one_eq_diagonal, ← map_inv]
  have h_weight : weylRep κ.1 κ.2 (extendedEmbedding p z) = star s₀ x ^ B • 1 :=
    weylRep_of_scalar κ (by simp) h_embedding
  have h_pair (v : InfinitePlace E) :
      starRingEnd ℂ (Φ v (i x)) * starRingEnd ℂ (star (Φ v) (i x)) = s₀ x * star s₀ x := by
    by_cases hv : (Φ v).comp i = s₀ <;>
      simp [hv, apply_eq_ite_comp_eq i s₀, conjugate_eq_iff_ne, mul_comm]
  have h_norm : ∏ σ : E →+* ℂ, starRingEnd ℂ (σ (i x)) =
      (s₀ x * star s₀ x) ^ Core.numInfPlaces E := by
    simp only [prod_embeddings_eq_prod_pairs, h_pair, Finset.prod_const, card_univ]
  have h_twist : (∏ σ : E →+* ℂ, σ z⁻¹.val.det) ^ m = (s₀ x * star s₀ x)⁻¹ ^ μ := by
    -- With `mul_inv_rev`, simp inverts the product in the other order, against the right side.
    simp [hz, prod_pow, h_norm, hμ, -_root_.mul_inv_rev, ← pow_mul, mul_comm, mul_left_comm,
      mul_assoc]
  have h_exponent :
      (s₀ x * star s₀ x)⁻¹ ^ μ * star s₀ x ^ B = star s₀ x ^ (-(μ - B)) * s₀ x ^ (-μ : ℤ) := by
    simp [zpow_sub₀, div_eq_mul_inv, mul_pow, mul_comm, mul_assoc]
  simp only [twistedWeylRep, twistedWeylMatrix, MonoidHom.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, p, h_weight, h_twist, smul_smul, h_exponent]
  simp

/-- Let `i` embed the imaginary quadratic field `QuadField d₀` in `E`, and let `s₀` be a complex
embedding of `QuadField d₀`. The representation `ξ` extends the weight `κ` to `GL (Fin a) E`. The
centre acts through the exponents `A`, with `A s₀ = μ`. The eigenvalues of the test eigenforms with
coefficients in `ξ` occur in the weights `z + μ`, for `z` a jump of `κ` at an embedding over `s₀`
(`New.Variety.OccursInWeight` with the parameter `N + 1`). -/
structure New.Variety.IsCoefficientSystem {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (κ : Weight E)
    (ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)) (μ N : ℕ)
    (A : (QuadField d₀ →+* ℂ) → ℤ) : Prop where
  /-- The central exponent at `s₀` is `μ`. -/
  exponent_self : A s₀ = μ
  /-- For unitary `y`, `ξ y` is the action of `ȳ` in weight `κ`. -/
  weightRep_entryConj (y : U (1 : Matrix (Fin a) (Fin a) E)) :
    (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = ξ y.val
  /-- For `x` in `(QuadField d₀)ˣ`, the scalar `x̄` acts by `∏ s, s x ^ (-A s)`. -/
  map_scalar (x : (QuadField d₀)ˣ) :
    ξ (GeneralLinearGroup.scalar (Fin a) (star (x.map i))) =
      (∏ s : QuadField d₀ →+* ℂ, s x ^ (-A s)) • 1
  /-- The jumps of `κ` at embeddings over `s₀` are at least `-μ`. -/
  jump_add_nonneg {σ : E →+* ℂ} (hσ : σ.comp i = s₀) {z : ℤ} (hz : z ∈ jumps κ a σ) : 0 ≤ z + μ
  /-- Let `z` be a jump of `κ` at `σ` over `s₀`, for the given CM type. Let `Ψ` be any CM type with
  base place `v₀` whose only embedding over `s₀` is `σ`, at `v₀`. Then the eigenvalues of every
  test eigenform of neat level for `Ψ` occur in weight `z + μ`. -/
  occursInWeight {σ : E →+* ℂ} (hσ : σ.comp i = s₀) {z : ℤ} (hz : z ∈ jumps κ a σ)
    [Ψ : CMBase E] (hv₀ : Ψ.Φ v₀ = σ) (hΨ : ∀ v : InfinitePlace E, v ≠ v₀ → (Ψ.Φ v).comp i ≠ s₀)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑) {φ : GL (Fin a) (𝔸f E) → WeylIndex (Fin a) κ.1 → ℂ}
    {θ : SafePlace 𝔑 → ℕ → ℂ} (h_form : IsTestEigenform 𝔑 ξ φ θ) :
    OccursInWeight a (N + 1) θ (z + μ).toNat

open scoped Classical in
/-- The trace of `twistedWeylRep κ p m` at `y⁻¹` is the left side of
`mul_trace_weylRep_eq_prod_rootCoeffEval`: the `m`-th power of the norm of `det y` times the trace
of `weylRep κ.1 κ.2` at the family that is `Φ v y⁻¹` where `p v` holds and the transpose of the
conjugate of `y` elsewhere. -/
private lemma New.Variety.trace_twistedWeylRep_inv {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) (y : GL (Fin a) E) :
    (twistedWeylRep κ p m y⁻¹).trace ℂ (WeylIndex (Fin a) κ.1 → ℂ) =
      (∏ σ : E →+* ℂ, σ y.val.det) ^ m *
        (weylRep κ.1 κ.2 fun v : InfinitePlace E ↦
          if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).trace := by
  change (Matrix.toLin' ((∏ σ : E →+* ℂ, σ y.val.det) ^ m • weylRep κ.1 κ.2 fun v ↦
    if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v))))).trace ℂ _ = _
  rw [trace_toLin'_eq, trace_smul, smul_eq_mul]

/-- Let `a` be odd, `i` an embedding of the imaginary quadratic field `QuadField d₀` in `E` and `s₀`
a complex embedding of `QuadField d₀`. A weight `κ` extends to a representation `ξ` of
`GL (Fin a) E` on which the scalars from `(QuadField d₀)ˣ` (through `i`) act through exponents `A`
with `A s₀ = μ`, and whose test eigenforms occur in the weights `z + μ` for `z` a jump of `κ` at an
embedding over `s₀`, for some `N` (`New.Variety.IsCoefficientSystem`). The proof compares traces
directly and does not pass through automorphic representations of `GL_n`.

In the literature the same occurrence follows from the description, due to Labesse and to
Moeglin–Waldspurger, of automorphic representations of unitary groups via `GL_n`. -/
lemma New.Variety.exists_isCoefficientSystem {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] (ha : Odd a) (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ)
    (κ : Weight E) :
    ∃ (ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)) (μ N : ℕ)
      (A : (QuadField d₀ →+* ℂ) → ℤ), IsCoefficientSystem i s₀ κ ξ μ N A := by
  classical
  -- Twist the representation of weight `κ` so that its character is a product over all embeddings
  -- `σ` of polynomials `q σ` in the eigenvalues: a Schur polynomial with natural exponents `l σ` if
  -- `σ` extends `s₀`, and `det ^ m` if not. Then `occursInWeight_of_isTestEigenform` applies.
  have ha_ne : NeZero a := NeZero.of_pos ha.pos
  -- `u v` are the exponents in Weyl's formula, `k σ` the exponents for the eigenvalues at `σ`;
  -- adding a large `m` turns them into natural numbers `l σ`.
  let u (v : InfinitePlace E) (j : Fin a) : ℤ :=
    κ.2 v + ↑(diagramWeight (rankAt fun _ : InfinitePlace E ↦ Fin a) κ.1 (v, j.rev) + j)
  let k (σ : E →+* ℂ) (j : Fin a) : ℤ :=
    if σ = Φ (.mk σ) then a - 1 - u (.mk σ) j.rev else u (.mk σ) j
  obtain ⟨m, hm_bound⟩ := Finite.exists_le (Int.natAbs ∘ k.uncurry)
  let l (σ : E →+* ℂ) (j : Fin a) : ℕ := (m + k σ j).toNat
  have hl (σ : E →+* ℂ) (j : Fin a) : (l σ j : ℤ) = m + k σ j := by
    have h_abs : (k σ j).natAbs ≤ m := hm_bound (σ, j)
    exact Int.toNat_of_nonneg (by omega)
  let p (v : InfinitePlace E) : Prop := (Φ v).comp i = s₀
  let q (σ : E →+* ℂ) : MvPolynomial (Fin a) ℤ :=
    if σ.comp i = s₀ then genericSchur (l σ) else (-.X 0) ^ m
  let ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ) := twistedWeylRep κ p m
  -- The exponents and polynomials at `Φ v` and at its conjugate, as
  -- `mul_trace_weylRep_eq_prod_rootCoeffEval` needs them.
  have hl_pos (v : InfinitePlace E) (_hv : p v) (j : Fin a) :
      (l (Φ v) j : ℤ) = m + (a - 1 - u v j.rev) := by simp [hl, k]
  have hq_conj_pos (v : InfinitePlace E) (hv : p v) : q (star (Φ v)) = (-.X 0) ^ m := by
    simp [q, show (Φ v).comp i = s₀ from hv]
  have hl_neg (v : InfinitePlace E) (_hv : ¬p v) (j : Fin a) :
      (l (star (Φ v)) j : ℤ) = m + u v j := by simp [hl, k]
  have hq_conj_neg (v : InfinitePlace E) (hv : ¬p v) :
      q (star (Φ v)) = genericSchur (l (star (Φ v))) := by
    simp [q, show ¬(Φ v).comp i = s₀ from hv, conjugate_eq_iff_ne]
  have h_char (y : GL (Fin a) E) (hy : y.val.charpoly.Separable) :
      (ξ y⁻¹).trace ℂ (WeylIndex (Fin a) κ.1 → ℂ) =
        ∏ σ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ) := by
    rw [trace_twistedWeylRep_inv κ p m y]
    exact mul_trace_weylRep_eq_prod_rootCoeffEval ha κ p (u := u) (l := l) (fun _ _ ↦ rfl) hl_pos
      (fun _ hv ↦ ite_eq_left hv) hq_conj_pos hl_neg (fun _ hv ↦ ite_eq_right hv) hq_conj_neg hy
  let μ : ℕ := m * a * Core.numInfPlaces E
  obtain ⟨A, h_scalar⟩ := exists_twistedWeylRep_scalar (a := a) i s₀ κ m
  -- Each jump at `σ` is some `k σ j = l σ j - m`, so adding `μ` gives the weight in
  -- `occursInWeight_of_isTestEigenform`.
  have h_jump (σ : E →+* ℂ) : ∀ z ∈ jumps κ a σ, ∃ j : Fin a,
      z + μ = (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l σ j : ℕ) := by
    refine Multiset.forall_mem_map_iff.mpr fun n hn ↦ ?_
    let n' : Fin a := ⟨n, Multiset.mem_range.mp hn⟩
    refine ⟨if σ = Φ (.mk σ) then n' else n'.rev, ?_⟩
    simp [hl, k, u, μ, n', diagramWeight_apply, Fintype.card_pos]
    -- What is left is index arithmetic with products of casts, which `omega` cannot expand;
    -- `grind` closes it once the context is cleared, and does not finish with the whole context.
    clear * - hn
    grind
  refine ⟨ξ, μ, ∑ σ, (q σ).totalDegree, fun s ↦ if s = s₀ then μ else A,
    { exponent_self := ite_eq_left rfl
      weightRep_entryConj := weightRep_entryConj_eq_twistedWeylRep κ _ m
      map_scalar := fun x ↦ ?_
      jump_add_nonneg := fun _hσ z hz ↦ ?_
      occursInWeight := fun hσ z hz ↦ ?_ }⟩
  · rw [h_scalar, ← pair_star_eq_univ s₀]
    simp [μ, mul_comm]
  · obtain ⟨j, hj⟩ := h_jump _ z hz
    omega
  · obtain ⟨j, hj⟩ := h_jump _ z hz
    rintro Ψ rfl hΨ 𝔑 hN φ θ h_form
    rw [hj, Int.toNat_natCast]
    refine occursInWeight_of_isTestEigenform ha h_char (ite_eq_left hσ) (ite_eq_right ?_)
      (fun v hv ↦ ite_eq_right (hΨ v hv)) hN
      h_form j
    simpa [conjugate_eq_iff_ne] using hσ

end GrhPort6
