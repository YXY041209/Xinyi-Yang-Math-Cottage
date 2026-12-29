module

public import GrhPort.G313_7
public import GrhPort.G213_6
public import GrhPort.G288_8
public import Lib.General.Analysis.HolomorphicIntegrals
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Lib.General.Geometry.SerreTheorem
public import Lib.Shimura.GoodReduction.TorsionSizes
public import Lib.General.NumberTheory.SUnitsAndClassNumber
public import Lib.Shimura.ThetaModuli.PELThetaTori

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Shimura.IntegralModel.BallImmersion
section GrhPort0

/-!
# Balls immerse; holomorphy, arcs and complex points of the covers

This file gives a local and global description of the covers
`New.Variety.UniversalFamily.GraphClosure`. These are reduced closures `C.scheme` of the complex
points `C.point a`. Here `a = (x, ℓ, P)` (`New.Variety.ModuliPoint`) is an adelic frame, a
reflection (1 on a line, −1 on a complement) and marked vectors.

* `New.Variety.AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt`: let the objects `x b'`
  have models of the tori of an analytic family. Let `b` be in its domain. Suppose the uniformised
  points are holomorphic at `(b, z)` for every `z`. Then `x` is a holomorphic immersion at `b`.
* `New.Variety.ModuliPoint.exists_finite_analyticFamily_isLevelIso`: at each nonzero level, finitely
  many analytic families reach every point up to isomorphism.
* `New.Variety.UniversalFamily.isHolomorphicImmersionAt_datumPoint`,
  `New.Variety.UniversalFamily.GraphClosure.holomorphicAt_point`: the points of an analytic family
  depend holomorphically, and immersively, on the parameter.
* `New.Variety.UniversalFamily.GraphClosure.exists_arc`,
  `New.Variety.UniversalFamily.GraphClosure.exists_arc_centre_eq`: every point of `C.scheme`, and
  every complex point, is the centre of an arc of objects.
* `New.Variety.UniversalFamily.GraphClosure.point_surjective`: suppose some map `c` sends each
  `C.point a` to `U.datumPoint 1 a`. Then every complex point of `C.scheme` is some `C.point a`.

`New.HolomorphicAt φ w` says that regular functions pull back along `φ` to functions analytic at
`w`.

Notions from other files:
* `New.Variety.AnalyticFamily`: tori with a fixed frame over a domain `f.domain` in ℂⁿ⁻¹, with
  period maps `Q_b` analytic in `b`; the derivative of `Q` along `v` is ℂ-linear for the complex
  structure given by `Q_b` only if `v = 0` (`eq_zero_of_linear`).
* `New.Variety.ModuliPoint.act`: `a.act g α = (x g, ℓ, α i • P i)` for `a = (x, ℓ, P)`.
* `New.Variety.UniversalFamily.datumPoint`: for `a = (x, ℓ, P)`, a chosen complex point over `R` of
  the fibre power of the family: an object modelled on `(x, ℓ)`, with its non-zero `𝔪`-torsion
  points and the points `P`.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

open Filter in
/-- Let `g` be a function on a complex normed space whose derivative has the derivative `D₂` at
`w₀`. Suppose that, for all large `k`, the derivative of `g` at `w₀ + k⁻¹ • a` vanishes in the
direction `u + k⁻¹ • c`. Then the derivative of `g` at `w₀` sends `c` to `-D₂ a u`. -/
lemma fderiv_apply_eq_neg_of_eventually_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {g : F → ℂ} {D₂ : F →L[ℂ] F →L[ℂ] ℂ} {w₀ a u c : F}
    (hD₂ : HasFDerivAt (fderiv ℂ g) D₂ w₀)
    (h_zero : ∀ᶠ k : ℕ in atTop, fderiv ℂ g (w₀ + (k : ℂ)⁻¹ • a) (u + (k : ℂ)⁻¹ • c) = 0) :
    fderiv ℂ g w₀ c = -D₂ a u := by
  -- `δ t` is the derivative of `g` at `w₀ + t • a` in the direction `u + t • c`. It vanishes at
  -- `t = k⁻¹` for large `k`, so its derivative at `0` is zero.
  let δ (t : ℂ) : ℂ := fderiv ℂ g (w₀ + t • a) (u + t • c)
  have hδ : HasDerivAt δ (D₂ a u + fderiv ℂ g w₀ c) 0 :=
    ((hD₂.hasLineDerivAt a).clm_apply ((hasFDerivAt_id u).hasLineDerivAt c)).congr_deriv (by simp)
  -- Otherwise `δ` has no zero in a punctured neighbourhood of `0`.
  by_contra h_ne
  have h_ne_seq : ∀ᶠ k : ℕ in atTop, δ (↑k)⁻¹ ≠ 0 :=
    tendsto_natCast_atTop_cobounded
      (tendsto_inv₀_cobounded' (hδ.eventually_ne (by rwa [Ne, add_eq_zero_iff_eq_neg'])))
  exact h_zero.frequently h_ne_seq

namespace New.Variety

open CategoryTheory Over OverMorphism AlgebraicGeometry NumberField IsLocalRing ThetaObject Obj
  TorusModel Filter Cardinal IsGroupBaseChange LocallyOfFiniteType Set Submodule
  ModuliPoint

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {R : Subalgebra (𝓞 E) E} {ν : ℕ} [NeZero ν] {U : UniversalFamily D R} {J : Type} [Finite J]
  {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}

/-- Two invertible finite adelic matrices that induce the same map on torsion classes are equal. -/
lemma eq_of_forall_torsionClass_mulVec_eq {A B : GL D.Index (𝔸f E)}
    (h_tors : ∀ w : D.Index → 𝔸f E, torsionClass (A.val.mulVec w) = torsionClass (B.val.mulVec w)) :
    A = B := by
  refine Units.ext (funext₂ fun k l ↦ sub_eq_zero.mp (eq_zero_of_forall_mul_integral fun a ↦ ?_))
  -- Compare the classes of the torsion points of `a` times the `l`-th basis vector.
  simpa [mul_comm, mul_sub] using torsionClass_eq_iff.mp (h_tors (Pi.single l a)) k

omit [NeZero ν] in
/-- Let `a`, `a'` be points and `g` an element of `GUPlus E D.Index`. Suppose `z` carries the
reflection of `a` to that of `a'` and the marked points of `a` to those of `a'`, and
`g⁻¹ = a'.frame⁻¹ * z * a.frame`. Then `z` is an isomorphism from `a.act g` to `a'` at every level
`K`: it matches reflections and marked points, and `a'.frame⁻¹ * z * (a.act g).frame ∈ K`. -/
lemma ModuliPoint.isLevelIso_act_of_inv_eq {a a' : ModuliPoint E D.Index ν} {g : GUPlus E D.Index}
    {z : GL D.Index E} (K : Subgroup (GL D.Index (𝔸f E)))
    (h_x : g.val⁻¹ = a'.frame⁻¹ * toFinGL z * a.frame)
      (h_refl : ratConj z a.reflection = a'.reflection)
    (h_P : ∀ j : Fin ν, a'.markedPoint j = realVecAction z (a.markedPoint j)) :
      (a.act g).IsLevelIso K z a' := by
  refine ⟨?_, by simpa [act] using h_refl, fun j ↦ by simp [act, h_P]⟩
  -- The level part `a'.frame⁻¹ * z * (a.frame * g)` is `g⁻¹ * g = 1`.
  show a'.frame⁻¹ * toFinGL z * (a.frame * g.val) ∈ K
  simp [← mul_assoc, ← h_x]

/-- Balls immerse. Let `f` be an analytic family of theta tori over `f.domain`, and `X` a theta
family (an abelian scheme with `𝓞 E`-action and theta coordinates) over `Z`. Let each `x b'` be a
complex point of `Z` with a model `m b'`, a uniformisation of the fibre of `X` at `x b'` by the
torus `f.torus b'`. Let `ψ (b', z)` be the image of `z` under this uniformisation, a complex point
of `X`. If `b ∈ f.domain` and `ψ` is holomorphic at every `(b, z)`, then `x` is a holomorphic
immersion at `b` as a family of complex points of `Z`: it is holomorphic there, and constant to
first order only in the direction `0`. -/
lemma AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt {f : AnalyticFamily D} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
    {X : ThetaFamily D Z τ} {x : BallBase D.Index → ThetaObject X (Spec (CommRingCat.of ℂ))}
    (m : ∀ b : BallBase D.Index, (x b).TorusModel (f.torus b).toPeriodMap) {b : BallBase D.Index}
    (hb : b ∈ f.domain) :
    let ψ (q : BallBase D.Index × BallFibre E D.Index) :=
      atGeneric (m q.1).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left
    (∀ z : BallFibre E D.Index, HolomorphicAt ψ (b, z)) → IsHolomorphicImmersionAt x b := by
  intro ψ h_hol
  refine ⟨?_, fun v hv ↦ ?_⟩
  · -- The point `x b'` of the base is the image of `ψ (b', 0)`.
    simpa [ψ] using ((h_hol 0).comp (g := fun b' ↦ (b', 0)) (by fun_prop)).comp_hom X.total.hom
  -- Let the base point be still in the direction `v`. Follow `y` along the family as
  -- `T y b' = Q_b' Q_b⁻¹ y`, with derivative `T' y` along `v`. By `f.eq_zero_of_linear` it is
  -- enough that `T'` commutes with `I`.
  let T (y : BallFibre E D.Index) (b' : BallBase D.Index) : BallFibre E D.Index :=
    (f.torus b').realEquiv ((f.torus b).realEquiv.symm y)
  let T' (y : BallFibre E D.Index) : BallFibre E D.Index := fderiv ℂ (T y) b v
  have h_an (w : RealVectors E D.Index) : AnalyticAt ℂ (fun b' ↦ (f.torus b').realEquiv w) b :=
    f.analyticAt b hb w
  -- The torsion sections `b' ↦ ψ (b', k⁻¹ • T l b')`, `l` in the lattice, are still: their `k`-th
  -- multiple is the zero section over the base point, and multiplication by `k` is an immersion.
  have h_torsion (l : BallFibre E D.Index) (hl : l ∈ (m b).uniformisation.lattice) (k : ℕ)
    (hk : k ≠ 0) :
      IsFirstOrderConst ψ (b, (k : ℂ)⁻¹ • T l b) (v, (k : ℂ)⁻¹ • T' l) := by
    have h_curve : HasFDerivAt (fun b' : BallBase D.Index ↦ (b', (k : ℂ)⁻¹ • T l b'))
        ((ContinuousLinearMap.id ℂ (BallBase D.Index)).prod ((k : ℂ)⁻¹ • fderiv ℂ (T l) b)) b :=
      (hasFDerivAt_id b).prodMk
        ((h_an ((f.torus b).realEquiv.symm l)).differentiableAt.hasFDerivAt.const_smul (k : ℂ)⁻¹)
    -- `T l b'` lies in the lattice of the member `b'`: the period maps carry the lattices onto
    -- each other.
    have h_lattice (b' : BallBase D.Index) : T l b' ∈ (m b').uniformisation.lattice := by
      simp_all [T, TorusModel.lattice_eq, mem_classLattice, (f.torus _).realEquiv.eq_symm_apply]
    -- So the `k`-th multiple of the section is the zero section over `x b'`.
    have h_mul_eq (b' : BallBase D.Index) :
        ψ (b', (k : ℂ)⁻¹ • T l b') ≫ (k • 𝟙 X.total).left = x b' ≫ (X.levelPoints 0).left := by
      have h_exp_zero : (m b').uniformisation.expMap (T l b') = 0 :=
        ((m b').uniformisation.eq_zero_iff (T l b')).mp (h_lattice b')
      simp_all [← (x _).isGroupBaseChange.nsmul_id_comp, ← comp_left_assoc, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℂ, ψ, ← (x _).isGroupBaseChange.pullSection_comp, comp_nsmul]
    have h_still :
        IsFirstOrderConst (fun b' ↦ ψ (b', (k : ℂ)⁻¹ • T l b') ≫ (k • 𝟙 X.total).left) b v := by
      simpa only [h_mul_eq, Category.assoc] using hv.comp_hom (X.levelPoints 0).left
    exact (h_hol _).isFirstOrderConst_of_nsmul X.relative_dim hk
      ((isJet_comp_iff h_curve ((h_hol _).comp_hom _)).mp h_still)
  -- On the fibre over `b`, `ψ` is a uniformisation, hence an immersion; so it is enough to test
  -- `T' (I • y) - I • T' y` on functions `r` regular near `ψ (b, 0)`.
  obtain ⟨-, h_fibre_still⟩ :=
    (m b).uniformisation.isHolomorphicImmersionAt_of_isPullback (x b).isGroupBaseChange.isPullback 0
  refine f.eq_zero_of_linear b hb v fun y ↦ sub_eq_zero.mp (h_fibre_still _ ?_)
  refine (isJet_comp_iff (hasFDerivAt_prodMk_right b 0) (h_hol 0)).mpr
    (isFirstOrderConst_iff.mpr fun U r hU ↦ ?_)
  -- `r ∘ ψ` is analytic at `(b, 0)`; `D₂` is its second derivative there.
  obtain ⟨h_near, h_analytic⟩ : (∀ᶠ w in nhds (b, 0), LandsIn (ψ w) U) ∧
      AnalyticAt ℂ (fun w ↦ PointFn.ofSection r (CommRingCat.of ℂ) (ψ w)) (b, 0) :=
    h_hol 0 (PointFn.isRegularOn_ofSection r) hU
  obtain ⟨D₂, hD₂⟩ := h_analytic.fderiv.differentiableAt
  set i : BallFibre E D.Index →L[ℂ] BallBase D.Index × BallFibre E D.Index := .inr ℂ _ _
  -- The derivative of `r ∘ ψ` along `T' y` is given by the second derivative `D₂`, linearly in `y`.
  have h_fderiv_T'_eq (y : BallFibre E D.Index) :
      fderiv ℂ (fun q ↦ PointFn.ofSection r _ (ψ q)) (b, 0) (i (T' y)) = -D₂ (i y) (v, 0) := by
    -- Both sides are real-linear in `y`, and the lattice spans.
    have h_span : y ∈ span ℝ ((m b).uniformisation.lattice : Set (BallFibre E D.Index)) := by
      simp [IsZLattice.span_top]
    induction h_span using span_induction with
    | mem l hl =>
      -- By `h_torsion`, the derivative of `r ∘ ψ` at `(b, k⁻¹ • l)` in the direction
      -- `(v, k⁻¹ • T' l)` vanishes for all large `k`.
      refine fderiv_apply_eq_neg_of_eventually_eq_zero hD₂ ?_
      have h_curve_lim : Tendsto (fun k : ℕ ↦ (b, (k : ℂ)⁻¹ • T l b)) atTop (nhds (b, 0)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_nhds_zero_nat.zero_smul_const _)
      filter_upwards [eventually_ne_atTop 0, h_curve_lim.eventually h_near] with k hk h_in
      simpa [i, T] using isFirstOrderConst_iff.mp (h_torsion l hl k hk) U r h_in
    | zero => simp [T, T']
    | add y y' _ _ hy hy' =>
      -- `T'` is additive and real-linear, because the periods are.
      have h_T'_add : T' (y + y') = T' y + T' y' := by
        simp (disch := fun_prop) [T', T, fderiv_fun_add]
      simp only [h_T'_add, map_add, add_apply, neg_add, hy, hy']
    | smul a y _ hy =>
      have h_T'_smul : T' (a • y) = a • T' y := by
        simp (disch := fun_prop) [T', T, fderiv_fun_const_smul]
      simp [h_T'_smul, hy]
  -- The right side of `h_fderiv_T'_eq` is `ℂ`-linear in `y`.
  dsimp only [T, T'] at h_fderiv_T'_eq
  simp [h_fderiv_T'_eq]

/-- For `𝔪 ≠ 0` there are finitely many analytic families `f k`, `k : κ`, with this property: every
point `a : ModuliPoint E D.Index ν` is isomorphic at level `levelGU D.Index 𝔪`, by some
`z : GL D.Index E`, to a point `(f k).ballPoint 0 p` (the member of `f k` at `p.1`, with marked
points `p.2`) with `p.1` in the domain of `f k`. -/
lemma ModuliPoint.exists_finite_analyticFamily_isLevelIso (D : PEL E) (ν : ℕ) {𝔪 : 𝓞 E}
    (h𝔪 : 𝔪 ≠ 0) :
    ∃ (κ : Type) (f : κ → AnalyticFamily D),
      Finite κ ∧
      ∀ a : ModuliPoint E D.Index ν, ∃ k : κ, ∃ p ∈ (f k).domain.1 ×ˢ .univ, ∃ z : GL D.Index E,
        a.IsLevelIso (levelGU D.Index 𝔪) z ((f k).ballPoint 0 p) := by
  -- Index by the double cosets of the frames `a.frame`, and take the ball at a chosen point of
  -- each.
  let φ (a : ModuliPoint E D.Index ν) :
      DoubleCoset.Quotient
        ((toFinGL : GL D.Index E →* GL D.Index (𝔸f E)).range : Set (GL D.Index (𝔸f E)))
        (levelGU D.Index 𝔪 : Set (GL D.Index (𝔸f E))) :=
    DoubleCoset.mk toFinGL.range (levelGU D.Index 𝔪) a.frame
  -- For each coset `c`, a family through its chosen point meets every point with that frame.
  choose f hf using fun c : range φ ↦ exists_isBallFamily (rangeSplitting φ c)
  -- Signed frames meet finitely many double cosets.
  have h_finite : (range φ).Finite := by
    exact (finite_isSignedFrame_classes (isOpen_congruenceGL_span h𝔪)).subset <|
      range_subset_iff.mpr fun a ↦ ⟨a.frame, ⟨a.reflection, a.isSignedFrame⟩, rfl⟩
  refine ⟨range φ, f, h_finite, fun a ↦ ?_⟩
  -- The chosen point of the coset of `a` has the frame `toFinGL z * a.frame * k`; move `a` there.
  let c : range φ := ⟨φ a, a, rfl⟩
  obtain ⟨-, ⟨z, rfl⟩, k, hk, hz⟩ := (DoubleCoset.eq ..).mp (apply_rangeSplitting φ c).symm
  obtain ⟨hk_GU, -⟩ := Subgroup.mem_inf.mp hk
  let a' : ModuliPoint E D.Index ν :=
    { frame := toFinGL z * a.frame * k
      reflection := ratConj z a.reflection
      markedPoint := realVecAction z ∘ a.markedPoint
      isSignedFrame := a.isSignedFrame.mul z hk_GU
      isReflection := a.isReflection.conj _ }
  obtain ⟨p, hp, h_pt⟩ := (hf c).exists_ballPoint_eq a' hz.symm
  refine ⟨c, p, hp, z, ?_⟩
  -- `z` carries `a` to `a'`, with level part `k⁻¹`.
  rw [h_pt]
  simpa [a', isLevelIso_iff, mul_assoc]

/-- Let `f` be an analytic family and `P` marked vectors. The map sending a parameter `p` to the
point `U.datumPoint 𝔪 (f.ballPoint P p)` of the fibre power of the universal family `U` (the member
of `f` at `p`, with its non-zero `𝔪`-torsion points and the points `P` translated by `p.2`) is a
holomorphic immersion at every `p` whose base coordinate `p.1` lies in the domain of `f`. -/
lemma UniversalFamily.isHolomorphicImmersionAt_datumPoint {f : AnalyticFamily D}
    {P : Fin ν → RealVectors E D.Index} {𝔪 : nonZeroDivisors (𝓞 E)}
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    IsHolomorphicImmersionAt (fun q ↦ (U.datumPoint 𝔪 (f.ballPoint P q)).left) p := by
  obtain ⟨h_base_hol, h_base_imm⟩ : IsHolomorphicImmersionAt (fun b ↦ (U.obj (f, b)).left) p.1 :=
    f.isHolomorphicImmersionAt_of_holomorphicAt (U.model ⟨f, ·⟩) hp (U.holomorphic f _ hp)
  have h_an (w : RealVectors E D.Index) : ContDiffAt ℂ ⊤ (fun q ↦ (f.torus q.1).realEquiv w) p :=
    (f.analyticAt _ hp w).contDiffAt.fst''
  -- The uniformisation of the family at an analytic fibre coordinate `k` is holomorphic.
  have h_unif (k : BallBase D.Index × (Fin ν → BallFibre E D.Index) → BallFibre E D.Index)
      (hk : ContDiffAt ℂ ⊤ k p) :
      HolomorphicAt (fun q ↦ atGeneric (U.model (f, q.1)).uniformisation.expMap (k q) ≫
        (ThetaObject.toFamily (U.obj (f, q.1)).left).left) p :=
    (U.holomorphic f _ hp _).comp (v₀ := p) (g := fun q ↦ (q.1, k q))
      (ContDiffAt.analyticAt (by fun_prop))
  -- Describe the points by the models of the family `f`; holomorphy is tested on the projections
  -- to the factors of the fibre power.
  have h_hol : HolomorphicAt (fun q ↦ (U.datumPoint 𝔪 (f.ballPoint P q)).left) p := by
    simp_rw [← IsPointOf.eq_datumPoint (a := f.ballPoint P _) ⟨U.model (f, _), rfl⟩]
    refine HasGermAt.of_jointly_mono (fun l ↦ (Over.map U.base.hom).map (Limits.Pi.π _ l))
      (fun h_eq ↦ ext (fibrePower_ext_iff.mpr ⟨?_, fun l ↦ congrArg (·.left) (h_eq l)⟩)) ?_
      -- over the base point: `simp` leaves `Spec.map _ = ?b`, and `rfl` fixes the implicit `b`
      (by simp; rfl)
    · -- The projections separate points: there is at least one factor, and it sees the base.
      simpa using congrArg (·.left ≫ U.family.total.hom) (h_eq Classical.ofNonempty)
    · -- The torsion points and the marked points have analytic fibre coordinates.
      rintro (l | i)
      · -- `using!`: a torsion point is the exponential of its period only after unfolding.
        simpa using! h_unif
          (fun q ↦ (f.torus q.1).realEquiv (toRealVectors (ThetaTori.ratLift f.frame l.val.val)))
            (h_an _)
      · simpa [π] using h_unif (fun q ↦ q.2 i + (f.torus q.1).realEquiv (P i)) (by fun_prop)
  refine ⟨h_hol, fun (v, y) hv ↦ ?_⟩
  -- Project to the base to get `v = 0`, then to the `i`-th marked point to get `y i = 0`.
  have h_base_still : IsFirstOrderConst (fun b ↦ (U.obj (f, b)).left) p.1
      (ContinuousLinearMap.fst ℂ (BallBase D.Index) (Fin ν → BallFibre E D.Index) (v, y)) := by
    refine (isJet_comp_iff hasFDerivAt_fst h_base_hol).mp ?_
    simp_rw [← IsPointOf.eq_datumPoint (a := f.ballPoint P _) ⟨U.model (f, _), rfl⟩] at hv
    simpa using hv.comp_hom (U.family.fibrePower _).hom
  obtain rfl : v = 0 := h_base_imm v h_base_still
  suffices h_fibre_zero : ∀ i, y i = 0 by simpa [funext_iff] using h_fibre_zero
  intro i
  -- Along the fibre over `p.1`, the `i`-th marked point is still in the direction `y`.
  have h_fibre : IsFirstOrderConst
      (fun w ↦ (U.datumPoint 𝔪 (f.ballPoint P (p.1, w))).left ≫ U.family.proj (.inr i)) p.2 y := by
    simpa only [Category.assoc] using
      ((isJet_comp_iff (hasFDerivAt_prodMk_right p.1 p.2) h_hol).mpr hv).comp_hom
        (U.family.proj (.inr i))
  simp_rw [← IsPointOf.eq_datumPoint (a := f.ballPoint P _) ⟨U.model (f, _), rfl⟩] at h_fibre
  obtain ⟨h_fibre_hol, h_imm⟩ := (U.model
    (f, p.1)).uniformisation.isHolomorphicImmersionAt_of_isPullback
      (ThetaObject.isGroupBaseChange (X := U.family) _).isPullback
        (p.2 i + (f.torus p.1).realEquiv (P i))
  refine h_imm (y i) ((isJet_comp_iff
    ((hasFDerivAt_apply (𝕜 := ℂ) i p.2).add_const _) h_fibre_hol).mp ?_)
  simpa [π] using h_fibre

namespace UniversalFamily.GraphClosure

/-- Let `C` be the cover (the reduced closure of the points `C.point a`, whose component `j` is
`U.datumPoint (γ j).1 (a.act (γ j).2)`), `f` an analytic family and `P` marked vectors. The map
sending a parameter `p` to the complex point `C.point (f.ballPoint P p)` of `C` is holomorphic at
every `p` whose base coordinate `p.1` lies in the domain of `f`. -/
lemma holomorphicAt_point (C : U.GraphClosure γ ν) {f : AnalyticFamily D}
    (P : Fin ν → RealVectors E D.Index)
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    HolomorphicAt (fun q ↦ (C.point (f.ballPoint P q)).left) p := by
  -- Test on the components of the cover; each is given by a translated family, so
  -- `isHolomorphicImmersionAt_datumPoint` applies.
  refine .of_jointly_mono _ C.hom_ext (fun j ↦ ?_) fun q ↦ Over.w (C.point (f.ballPoint P q))
  -- The translate by `(γ j).2` of a point of `f` is the point of the translated family.
  have h_act (q : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      (f.ballPoint P q).act (γ j).2 = (f.heckeTranslate (γ j).2).ballPoint P q := by
    simp [act, AnalyticFamily.heckeTranslate, funext_iff]
  have h_component (q : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      (C.point (f.ballPoint P q)).left ≫ (ReducedClosure.proj C j).left =
        (U.datumPoint (γ j).1 ((f.heckeTranslate (γ j).2).ballPoint P q)).left := by
    rw [← comp_left, C.point_comp_proj, h_act]
  obtain ⟨h_hol, -⟩ := isHolomorphicImmersionAt_datumPoint (U := U) (𝔪 := (γ j).1)
    (f := f.heckeTranslate (γ j).2) (P := P) p hp
  simpa only [h_component] using h_hol

/-- Let `C` be the cover (the reduced closure of the points `C.point a`) and `z` a point of
`C.scheme`. There are a valuation subring `V` of `ℂ`, an arc `α : Spec V ⟶ C.scheme`, a point `b`
and a map `ρ` from the residue field of `z` to the residue field of `V` with two properties. (a) The
closed point of `α` is `z`, through `ρ`. (b) Whenever `C.point b ≫ u` is the point
`U.datumPoint 𝔪 a`, the composite of `α` and `u` is a point of the universal family for `a` at level
`𝔪`. -/
lemma exists_arc (C : U.GraphClosure γ ν) (z : C.scheme.left) :
    ∃ᵉ (V : ValuationSubring ℂ) (α : Spec (CommRingCat.of V) ⟶ C.scheme.left)
      (b : ModuliPoint E D.Index ν) (ρ : C.scheme.left.residueField z →+* ResidueField V),
      -- (a)
      specMap ρ ≫ C.scheme.left.fromSpecResidueField z = specMap (residue V) ≫ α ∧
      -- (b)
      ∀ {𝔪 : nonZeroDivisors (𝓞 E)}
        {u : C.scheme ⟶
          (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν))}
        {a : ModuliPoint E D.Index ν},
        C.point b ≫ u = U.datumPoint 𝔪 a → U.family.IsPointOf 𝔪 a (α ≫ u.left) := by
  have := U.isDedekindDomain
  have := isLocallyNoetherian C.scheme.hom
  -- At the level `𝔫` that determines the points `C.point a`, finitely many families `f k` meet all
  -- of them; in each, one point `C.point ((f k).ballPoint 0 (b k))` specialises to all points of
  -- the family.
  obtain ⟨𝔫, h_level⟩ := C.exists_level_point_eq
  obtain ⟨κ, f, hκ, h_meet⟩ := exists_finite_analyticFamily_isLevelIso D ν
    (nonZeroDivisors.coe_ne_zero 𝔫)
  -- In each family some member `b k` is generic: its point specialises to those of all members.
  -- The holomorphy is stated with its type written out: as an anonymous `fun p hp ↦` argument of
  -- `exists_generic_member` it is elaborated before the implicit set `U` is known, and `hp.1` then
  -- fails with an invalid projection on `?U p`.
  have h_hol (k : κ) :
      ∀ p ∈ (f k).domain.1 ×ˢ (Set.univ : Set (Fin ν → BallFibre E D.Index)),
        HolomorphicAt (fun q ↦ (C.point ((f k).ballPoint 0 q)).left) p := by
    intro p hp
    exact C.holomorphicAt_point (f := f k) 0 p (Set.mem_prod.mp hp).1
  choose b hb_mem hb using fun k ↦ exists_generic_member C.scheme.hom
    ((f k).domain.isOpen.prod isOpen_univ)
    ((f k).isConnected.prod isConnected_univ) (h_hol k)
  have h_dense : IsDenseFamily fun k ↦ (C.point ((f k).ballPoint 0 (b k))).left := by
    intro w
    refine C.isSeparatingFamily.right.induction_on w isClosed_closure fun a ↦ ?_
    obtain ⟨k, q, hq, z_iso, h_rel⟩ := h_meet a
    simpa only [h_level h_rel] using
      (hb k q hq).mem_closed isClosed_closure (subset_closure (mem_range_self k))
  -- So an arc `α` starts at one of these points and has its centre at `z`.
  obtain ⟨k, V, α, h_start, rfl⟩ := New.exists_valuative_arc_of_isDenseFamily _ h_dense z
  -- The closed point of `V` is the image of the point of its residue field.
  rw [← comap_closedPoint (residue V.valuationSubring)]
  refine ⟨_, α, (f k).ballPoint 0 (b k), _,
    (C.scheme.left.SpecToEquivOfField _).left_inv (specMap _ ≫ α), ?_⟩
  intro 𝔪 u a h_u
  -- The generic point of `α ≫ u` is the point of `a`.
  refine .of_generic (?_ : U.family.IsPointOf 𝔪 a
    (specMap V.valuationSubring.subtype ≫ α ≫ u.left))
  rw [reassoc_of% h_start, ← comp_left, h_u]
  exact isPointOf_datumPoint

/-- Let `C` be the cover (the reduced closure of the points `C.point a`) and `t` a complex point of
`C.scheme` over `R`. There are a valuation subring `V` of `ℂ`, an arc `α : Spec V ⟶ C.scheme`, a
point `b` and a ring map `φ` from the residue field of `V` to `ℂ` with two properties. (a) The
closed point of `α`, seen through `φ`, is `t`. (b) Whenever `C.point b ≫ u` is the point
`U.datumPoint 𝔪 a`, the composite of `α` and `u` is a point of the universal family for `a` at level
`𝔪`. -/
lemma exists_arc_centre_eq (C : U.GraphClosure γ ν)
    (t : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R ℂ))) ⟶ C.scheme) :
    ∃ᵉ (V : ValuationSubring ℂ) (α : Spec (CommRingCat.of V) ⟶ C.scheme.left)
      (b : ModuliPoint E D.Index ν) (φ : ResidueField V →+* ℂ),
      -- (a)
      specMap (φ.comp (residue V)) ≫ α = t.left ∧
      -- (b)
      ∀ {𝔪 : nonZeroDivisors (𝓞 E)} {u : C.scheme ⟶
          (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν))}
        {a : ModuliPoint E D.Index ν},
        C.point b ≫ u = U.datumPoint 𝔪 a → U.family.IsPointOf 𝔪 a (α ≫ u.left) := by
  -- Take an arc `α` over a valuation ring `V` centred at the image `s` of `t`. The residue field of
  -- `s` is countable, so `t` is the centre of `α` under an embedding `φ` of the residue field of
  -- `V`, whose cardinality is at most that of `ℂ`.
  obtain ⟨s, φ₀, hφ₀, h_countable⟩ := exists_countable_residue_point C.scheme.hom t.left
  obtain ⟨V, α, b, ρ, h_centre_ρ, h_arc⟩ := C.exists_arc s
  obtain ⟨φ, rfl⟩ := exists_ringHom_complex_extend ρ.injective φ₀.injective
    (mk_quotient_le.trans (mk_set_le _) : #(ResidueField V) ≤ #ℂ)
  -- Through `φ`, the closed point of `α` is that of the residue field of `s`, which is `t`.
  refine ⟨V, α, b, φ, ?_, h_arc⟩
  calc specMap (φ.comp (residue V)) ≫ α = specMap φ ≫ specMap (residue V) ≫ α := by
        simp [specMap]
    _ = specMap φ ≫ specMap ρ ≫ C.scheme.left.fromSpecResidueField s := by rw [h_centre_ρ]
    _ = t.left := by simpa [specMap] using hφ₀

/-- Let `C` be the graph closure for the pairs γ_j = (𝔪_j, g_j) and ν. Here `C.scheme` is the
reduced closure, in a product of fibre powers of the universal family `U`, of the tuples over j of
`U.datumPoint 𝔪_j (a.act g_j)`, and `C.point a` is its complex point for a point a = (x, ℓ, P) at
infinite level: an adelic matrix x, a reflection ℓ for which x is a signed frame, and marked
vectors P i in (E ⊗ ℝ)ⁿ.
Suppose a morphism `c` from `C.scheme` to the fibre power of the abelian scheme of `U` indexed by
the nonzero 1-torsion and `Fin ν` sends each `C.point a` to `U.datumPoint 1 a`, the chosen complex
point given by an object modelled on (x, ℓ) with the images of the P i. Then every complex point
over `R` of `C.scheme` is `C.point a` for some a. -/
lemma point_surjective (C : U.GraphClosure γ ν)
    {c : C.scheme ⟶
      (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) :
    C.point.Surjective := by
  -- Follow an arc from a point `C.point b` to `t`; at its centre the object has a model `(g, ℓ)`,
  -- and the isogenies between components identify `t` with `C.point (g, ℓ, P ∘ b.markedPoint)`.
  intro t
  obtain ⟨V, α, b, φ, h_centre, h_arc⟩ := C.exists_arc_centre_eq t
  -- Along the arc `α ≫ c` is the point of an object `y` with a model `e`.
  obtain @⟨y, V_y, h_V_y, Y_y, e, he⟩ := h_arc (hc b)
  -- Pull objects and full structures back to the centre; there `y` is modelled on some `(g, ℓ)`.
  choose x h_pb using fun y' : ThetaObject U.family (Spec (CommRingCat.of V)) ↦
    exists_isPullbackAlong (X := U.family) (specMap (φ.comp (residue V))) y'
  have h_full (y' : ThetaObject U.family (Spec (CommRingCat.of V))) (e' : y'.FullLevelStructure) :
      ∃ f' : (x y').FullLevelStructure,
        f'.torsionPoint = (h_pb y').isGroupBaseChange.pullSection ∘ₗ e'.torsionPoint :=
    FullLevelStructure.exists_pullback (h_pb y') e'
  choose f hf using h_full
  -- The structure map of `x y` on `𝓞 E` is that of `R` followed by the embedding `Φ v₀` in `ℂ`.
  have h_struct (r : 𝓞 E) : (x y).baseHom r = Φ v₀ r.val := by
    calc (x y).baseHom r = algebraMap R ℂ (algebraMap (𝓞 E) R r) := by
          have h_base : y ≫ U.base.hom = α ≫ C.scheme.hom := by simp [← c.w, reassoc_of% he]
          simp [baseHom, ← h_pb y, reassoc_of% h_centre, reassoc_of% h_base]
      -- The embedding of `R` in `ℂ` is `Φ v₀` by definition.
      _ = Φ v₀ r.val := rfl
  obtain ⟨g, ℓ, d, Y, m, hm, h_refl⟩ := exists_torusModel (f y e.fullStructure) h_struct
  have h_onto : m.π.Surjective := m.uniformisation.surjective.comp Y.realEquiv.surjective
  have h_lift (w : RealVectors E D.Index) :
      ∃ P' : RealVectors E D.Index, m.π P' = (h_pb y).isGroupBaseChange.pullSection (e.π w) :=
    h_onto _
  choose P hP using h_lift
  -- The candidate is `(g, ℓ, P ∘ b.markedPoint)`; compare it with `t` on each component `i`.
  refine ⟨{ frame := g, reflection := ℓ, markedPoint := P ∘ b.markedPoint,
            isSignedFrame := ⟨_, Y.isSignedFrameFor⟩, isReflection := h_refl },
    C.hom_ext fun i ↦ ?_⟩
  -- `(γ i).2` is a frame for a positive scalar `μ`, an integer since `(γ i).2⁻¹` is integral.
  obtain ⟨⟨c₀, h_pos, h_frame⟩, h_inv_int⟩ :
      (γ i).2.val ∈ GU E D.Index ∧ ∀ k l : D.Index, (γ i).2.val⁻¹ k l ∈ Ô E :=
    (γ i).2.prop
  obtain ⟨μ, rfl⟩ := h_frame.exists_intCast_eq (γ i).2.prop
  lift μ to ℕ using mod_cast h_pos.le
  -- Along the arc an isogeny `χ` inducing `(γ i).2⁻¹` on torsion maps `y` to the component `y'`.
  -- Its pull-back `ψ` comes from a rational matrix `z` between the models.
  obtain @⟨y', V_y', h_V_y', Y_y', e', he'⟩ := h_arc (C.point_comp_proj b i)
  have h_refl_b : ratConj (1 : GL D.Index E) b.reflection = (b.act (γ i).2).reflection := by
    simp [ratConj, act]
  have h_level : (b.act (γ i).2).frame⁻¹ * toFinGL 1 * b.frame = (γ i).2.val⁻¹ := by simp [act]
  have h_scalar : IsScalarFrame (γ i).2.val⁻¹⁻¹ μ := by simpa using And.intro h_pos h_frame
  obtain ⟨hρ, χ, hχ_isog, hχ_lin, h_cls, h_tor, hχ⟩ :=
    exists_isogeny (μ := μ) 1 h_refl_b e e' h_level h_inv_int h_scalar
  obtain ⟨ψ, hψ_pt, hψ_lin, hψ_sec⟩ :=
    (h_pb y).isGroupBaseChange.exists_hom_baseChange (h_pb y').isGroupBaseChange (𝟙 _) χ
  have h_struct' (r : 𝓞 E) : (x y').baseHom r = Φ v₀ r.val := by
    simp [(h_pb _).baseHom_eq_comp, hρ, ← m.baseHom_eq]
  obtain ⟨g', ℓ', d', Y', m', hm', h_refl'⟩ := exists_torusModel (f y' e'.fullStructure) h_struct'
  have hψ_cls : (x y').lineBundle.picClass.pull ψ.left = μ • (x y).lineBundle.picClass := by
    -- `using!`: the point of `ψ` over the centre is its pull-back only after unfolding
    -- `pointEquiv`.
    simpa [(h_pb _).lineBundle_eq_pull] using!
      congr(y'.lineBundle.picClass.pull $(hψ_pt (𝟙 _)).1).trans congr(($h_cls).pull _)
  obtain ⟨z, hz_π, -, hz_ℓ⟩ := exists_matrix_of_hom m m' ψ (mod_cast h_pos.ne') hψ_cls
  -- Both descriptions of `ψ` on torsion agree, and torsion determines an adelic matrix.
  have h_matrix : (γ i).2.val⁻¹ = g'⁻¹ * toFinGL z * g := by
    refine eq_of_forall_torsionClass_mulVec_eq fun w ↦ m'.fullStructure.injective ?_
    refine .trans ?_ (torsionPoint_comp _ _ hz_π w)
    simp [hm, hm', hf, h_tor, hψ_sec]
  -- The component `i` of `t` is the point with frame `g'`, reflection `ℓ'` and the images under `z`
  -- of the marked vectors `P ∘ b.markedPoint`. By `z` it is isomorphic to the translate of our
  -- candidate by `(γ i).2`.
  have h_pt :
      U.family.IsPointOf (γ i).1
        ⟨g', ℓ', fun j ↦ realVecAction z (P (b.markedPoint j)), ⟨_, Y'.isSignedFrameFor⟩, h_refl'⟩
        (t ≫ ReducedClosure.proj C i).left := by
    refine ⟨m', ?_⟩
    rw [comp_left, ← reassoc_of% h_centre, he']
    -- `↓`: `hz_π` must rewrite before the other lemmas
    simp [fibrePower_ext_iff, ← (h_pb _).comp_toFamily, ↓← hz_π, pullSection_comp_assoc, act,
      hm', hf, hP, hψ_sec, hχ, h_pb]
  refine (C.point_comp_proj _ i).trans (ext ((isPointOf_datumPoint.eq_iff h_pt).mpr ⟨z, ?_⟩))
  exact isLevelIso_act_of_inv_eq _ h_matrix hz_ℓ fun j ↦ rfl

end UniversalFamily.GraphClosure

end New.Variety

end GrhPort0

-- Lib.Shimura.IntegralModel.TowerExistence
section GrhPort1

/-!
# Existence of the model: the tower of Kuga–Sato covers with its congruence relation

The end of the construction of the moduli tower. It goes from a universal family of PEL type
(`New.Variety.UniversalFamily`) to the structure `New.Variety.Model`, which is all that the point
counts use.

* `New.Variety.exists_model`: the model exists.
* `New.Variety.UniversalFamily.GraphClosure.congruenceRelation`,
  `New.Variety.UniversalFamily.GraphClosure.isTangentPoly_localTerm_of_translate`: the congruence
  relation and the tangent map at a fixed point, for the legs of a cover.

Notions from other files:
* `New.Variety.UniversalFamily`: a universal family of PEL type over `R`: a base scheme with an
  abelian scheme over it and its standing hypotheses. `New.Variety.UniversalFamily.GraphClosure` is
  the reduced closure of the graph of finitely many translations `a ↦ a·(g_j, 1)` of complex points;
  `C.proj j` projects it to the factor `j`, sending `C.point a` to `U.datumPoint 𝔪 (a.act g)`, the
  complex point of level `𝔪`, when `γ j = (𝔪, g)`.
* `New.Variety.Model`: the tower of Kuga–Sato varieties over `R`, given by a list of properties.
* `New.Variety.Cancels`: The integers `m i` add up to zero on every fibre of `v`, that is,
  `∑ m i • [v i] = 0` in the free abelian group on `V`.
* `New.Variety.IsSafe`: Safe places w of E: the place u of ℚ(√−d₀) below w satisfies
  `New.GaloisRep.IsSplitPrimeToDisc`, and 𝔑 lies neither in w nor in any place above ū.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` (the
  subgroup of level 𝔑 of GL_n(𝔸f E), inside `GUPlus E n`, whose elements translate moduli points by
  `a.act`) that fixes ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and the congruence relation.
Here the smooth proper base is a closure of theta values with no moduli property. The covers are
reduced projective closures of tuples of isogenous points. The model asks for smoothness of the base
only, and of the covers that they are Galois on points in characteristic zero. The congruence
relation at good split places is part of the statement.
Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties, 2001, III.4;
Kottwitz, Points on some Shimura varieties over finite fields, JAMS 5 (1992), §5.
-/

open NumberField CategoryTheory AlgebraicGeometry IsLocalRing CommRingCat New.Variety Spec
  ULift QuotientGroup Category Function ReducedClosure Finset IncidenceAlgebra Filter Algebra
  RingHom Over Finsupp ModuliPoint UniversalFamily

/-- The Möbius coefficients `(-1) ^ r * q ^ (r.choose 2)`, with `r = Module.finrank (ResField w) A`
the dimension of `A`, of the subspaces `A` of `k ^ n`, `k` the residue field of `w`, cancel along
every map that depends only on `A ⊔ W` for some `W ≠ ⊥`. -/
lemma New.Variety.cancels_moebius_of_factorsThrough_sup {E n : Type} {X : Type*} [Field E]
    [NumberField E] [Fintype n] {w : FinPlace E} {W : Submodule (ResField w) (n → ResField w)}
    (hW : W ≠ ⊥) {v : Submodule (ResField w) (n → ResField w) → X} (hv : v.FactorsThrough (· ⊔ W)) :
    Cancels
      (fun A : Submodule (ResField w) (n → ResField w) ↦
        (-1) ^ Module.finrank (ResField w) A * w.q ^ (Module.finrank (ResField w) A).choose 2)
      v := by
  classical
  let μ (A : Submodule (ResField w) (n → ResField w)) : ℤ :=
    (-1) ^ Module.finrank (ResField w) A * w.q ^ (Module.finrank (ResField w) A).choose 2
  let F (B : Submodule (ResField w) (n → ResField w)) : ℤ := ∑ A with A ⊔ W = B, μ A
  -- Summing `F` below `B` sums `μ` over the `A` with `A ⊔ W ≤ B`. This is empty unless `W ≤ B`;
  -- then it is the product in `q_binomial_submodule` at `X = 1`, whose first factor `1 - q ^ 0` is
  -- zero.
  let : LocallyFiniteOrder (Submodule (ResField w) (n → ResField w)) := Fintype.toLocallyFiniteOrder
  have sum_F (B : Submodule (ResField w) (n → ResField w)) : 0 = ∑ B' ∈ Finset.Iic B, F B' := by
    refine .trans ?_ (sum_fiberwise_eq_sum_filter ..).symm
    by_cases h : W ≤ B
    · simp [h, μ, ← Int.cast_inj (α := ℂ), prod_eq_zero (i := 0), q_binomial_submodule,
        ← card_ResField, zero_lt_iff, ne_bot_of_le_ne_bot hW]
    · simp [h]
  have F_eq_zero (B : Submodule (ResField w) (n → ResField w)) : F B = 0 := by
    simpa using moebius_inversion_bot F 0 sum_F B
  -- `F B` is the coefficient of `B` in the formal sum of the `μ A • [A ⊔ W]`
  refine .mono ((FreeAbelianGroup.equivFinsupp _).injective (ext fun B ↦ ?_)) hv
  simpa [sum_ite, single_apply, filter_filter, -zsmul_eq_mul] using F_eq_zero B

/-- Suppose `D.β` is the image of (1 + √−d₀)/2, and `c` sends the complex point of each `a` in the
closure `C` to `U.datumPoint 1 a`. Let `w` be a split finite place that is safe for `D.level` and at
which `D` is good, with residue field `k` of order `q = l ^ f`, and let `𝔭 ⊆ R` contain the image of
`w`. Let `u A`, for each subspace `A` of `k ^ n`, be maps from `C` to the base that translate the
complex points by the Hecke element `invHeckeIsogeny w A`. Then `u` satisfies the congruence
relation modulo `𝔭` (`New.Variety.CongruenceRelation`) with coefficients
`(-1) ^ r * q ^ (r.choose 2)` and `l`-power Frobenius exponents `(n - r) * f`, where `r` is the
dimension of `A`. -/
lemma New.Variety.UniversalFamily.GraphClosure.congruenceRelation {E : Type} [Field E] [CMBase E]
    {d₀ : ℕ} [HasQuadSubfield d₀ E] {R : Subalgebra (𝓞 E) E} {D : PEL E}
    {U : UniversalFamily D R} (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (QuadField.betaK d₀))
    {ν : ℕ} [NeZero ν] {J : Type} [Finite J] {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}
    (C : U.GraphClosure γ ν)
    {c : C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) {w : SplitFinPlace E}
    (hw : IsSafe D.level w.val) (hD : D.IsGoodAt w.val.asIdeal) {𝔭 : Set R}
    (h𝔭 : ∀ a ∈ w.val.asIdeal, algebraMap (𝓞 E) R a ∈ 𝔭)
    {u : Submodule (ResField (E := E) w) (D.Index → ResField (E := E) w) →
      (C.scheme ⟶ (Over.map U.base.hom).obj
        (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν)))}
    (hu : ∀ (A : Submodule (ResField (E := E) w) (D.Index → ResField (E := E) w))
        (a : ModuliPoint E D.Index ν),
      C.point a ≫ u A = U.datumPoint 1 (a.act
        ⟨invHeckeIsogeny w A, invHeckeIsogeny_mem_GUPlus w A⟩))
    {l f : ℕ} [Fact l.Prime] (hq : w.val.q = l ^ f) :
    let r (A : Submodule (ResField w.val) (D.Index → ResField w.val)) : ℕ :=
      Module.finrank (ResField w.val) A
    CongruenceRelation (fun A ↦ (-1) ^ r A * w.val.q ^ (r A).choose 2) 𝔭 l
      (fun A ↦ (Fintype.card D.Index - r A) * f) u := by
  intro r k h_field h_charP x hx
  -- `x` comes from the residue field of a point `z`, and `z` is the centre of an arc `α` over a
  -- valuation ring `V` of `ℂ`. By `along`, a map that sends the complex point of `b` to that of
  -- `a` sends `α` to the `V`-point of `a`.
  obtain ⟨z, ρ, rfl, -⟩ := exists_countable_residue_point C.scheme.hom x
  obtain ⟨V, α, b, ρ', centre, along⟩ := C.exists_arc z
  have hz_charP : CharP (C.scheme.left.residueField z) l := ρ.charP ρ.injective l
  have hV_charP : CharP (ResidueField V) l := charP_of_injective_ringHom ρ'.injective l
  -- the Frobenius twists of the reduced Hecke neighbours depend only on `A ⊔ W`, for some `W ≠ ⊥`
  let twist (A : Submodule (ResField w.val) (D.Index → ResField w.val)) :=
    specMap ((iterateFrobenius (ResidueField V) l ((Fintype.card D.Index - r A) * f)).comp
      (residue V)) ≫ α ≫ (u A).left
  obtain ⟨W, hW, reduction⟩ : ∃ W ≠ ⊥, FactorsThrough twist (· ⊔ W) := by
    -- the Frobenius exponents: `l ^ ((n - r A) * f) = q ^ (n - r A)`
    refine U.exists_ne_bot_factorsThrough_sup hβ (along (hc b)) residue_surjective rfl ?_ hD hw
      (fun A ↦ by simp [hq, pow_mul', r]) fun A ↦ along (hu A b)
    -- the centre of the arc lies above `w`
    refine w.val.isMaximal.eq_of_le (ker_ne_top _) fun a ha ↦ ?_
    -- `erw`: the goal `a ∈ ker (ThetaObject.baseHom …)` matches `hx` only after unfolding.
    erw [ThetaObject.baseHom, ← assoc, preimage_comp]
    simpa [← reassoc_of% centre, ← c.w] using hx _ (h𝔭 a ha)
  refine (cancels_moebius_of_factorsThrough_sup hW reduction).mono fun A B hAB ↦ ?_
  -- Frobenius commutes with `ρ` and `ρ'`, and `Spec` of a field embedding is an epimorphism: the
  -- equation descends from the residue field of `V` to that of `z` and goes up to `k`.
  simp [twist, specMap] at hAB
  -- both sides of `hAB` become the twists at `z`, followed by the field embedding `ρ'`
  simp [← reassoc_of% centre, ← map_comp_assoc, ← ofHom_comp, ← iterateFrobenius_comm] at hAB ⊢
  simpa [cancel_epi] using hAB


/-- The tangent map at a fixed point. Let `c` send the complex point of `a` in the closure `C` to
that of `a` in the base (`U.datumPoint 1 a`), and let `v` send it to that of the translate
`a.act g α`. Suppose `z` in GL_n(E) relates this translate to `a` at level `D.level` (`IsLevelIso`),
the characteristic polynomial of `z` is separable, and `a.reflection` is the marked reflection
`markedReflection z μ` for the index `μ`. Then `localTerm α z.val.charpoly μ` is
`det (1 - X (dc)⁻¹ dv)` on the tangent space at the point of `a`, which has dimension
`card D.Index - 1 + ν * abelianDim E D.Index`, up to a constant factor
(`New.Variety.IsTangentPoly`). -/
lemma New.Variety.UniversalFamily.GraphClosure.isTangentPoly_localTerm_of_translate
    {E : Type} [Field E] [CMBase E] {R : Subalgebra (𝓞 E) E}
    {D : PEL E} {U : UniversalFamily D R} {ν : ℕ} [NeZero ν] {J : Type} [Finite J]
    {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index} (C : U.GraphClosure γ ν)
    {c v : C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) {g : GUPlus E D.Index}
    {α : Fin ν → 𝓞 E} (hv : ∀ a : ModuliPoint E D.Index ν,
      C.point a ≫ v = U.datumPoint 1 (a.act g α))
    {a : ModuliPoint E D.Index ν} {z : GL D.Index E} {μ : D.Index}
    (hz : z.val.charpoly.Separable) (h_reflection : a.reflection = markedReflection z μ)
    (hrel : (a.act g α).IsLevelIso (levelGU D.Index D.level) z a) :
    IsTangentPoly (Fintype.card D.Index - 1 + ν * abelianDim E D.Index)
      ((algPoints (ℂ) (of R)).map c) ((algPoints (ℂ) (of R)).map v) ⟨C.point a⟩
      (localTerm α z.val.charpoly μ) := by
  -- An analytic family `q ↦ f.ballPoint a.markedPoint q` passes through `a` at `q = 0`, and `z`
  -- acts on it near `0` by a linear map `K`. The tangent space is the parameter space, by the
  -- universal jet `σ`.
  obtain ⟨f, hf⟩ := exists_isBallFamily a
  obtain ⟨K, hK, hdet⟩ := hf.exists_linear_isLevelIso hz h_reflection hrel
  obtain ⟨σ, hσ⟩ := (C.holomorphicAt_point a.markedPoint 0 hf.zero_mem).exists_isJet .id
  -- `τ x` is the jet `σ` in the direction `x`
  let τ (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      Spec (of (TrivSqZeroExt ℂ ℂ)) ⟶ C.scheme.left :=
    specMap (TrivSqZeroExt.map (.applyₗ x)).toRingHom ≫ σ
  have jet (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      IsJet (fun q ↦ (C.point (f.ballPoint a.markedPoint q)).left) 0 (LinearMap.applyₗ x) (τ x) :=
    fun V s hV ↦ by
      simp [τ, PointFn.isRegularOn_ofSection _ _, hσ V s hV, LandsIn.comp]
  -- followed by `c`, it is the jet of the family in the base (`hc`)
  have jet_c (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      IsJet (fun q ↦ (U.datumPoint 1 (f.ballPoint a.markedPoint q)).left) 0 (LinearMap.applyₗ x)
        (τ x ≫ c.left) :=
    ((jet x).comp_hom c.left).congr
      (.of_forall fun q ↦ congrArg Hom.left (hc (f.ballPoint a.markedPoint q)))
  -- followed by `v`, it is the jet of the family moved by `K` (`hv`, and `z` near `0` by `hK`)
  have jet_v (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      IsJet (fun q ↦ (U.datumPoint 1 (f.ballPoint a.markedPoint (K q))).left) 0 (LinearMap.applyₗ x)
        (τ x ≫ v.left) :=
    ((jet x).comp_hom v.left).congr <| hK.mono fun q hq ↦ by
      have h_pt : C.point (f.ballPoint a.markedPoint q) ≫ v = U.datumPoint 1
        (f.ballPoint a.markedPoint (K q)) :=
        (hv _).trans (datumPoint_eq_iff.mpr ⟨z, by simpa using hq⟩)
      exact congrArg Hom.left h_pt
  -- the tangent space at the point of `a` is the parameter space of the family, embedded by `σ`;
  -- it remains to check its dimension and its base point, that `dc` is injective, and `dv = dc K`
  refine ⟨.of ℂ _, ⟨homMk σ ((hσ.comp_base_eq fun _ ↦ w _).trans (map_comp ..).symm)⟩, K, ?_, ?_,
    fun x y hxy ↦ ?_, fun x ↦ up_inj.mpr (OverMorphism.ext ?_), hdet⟩
  · simp [(f.torus 0).isPeriodMap.finrank_eq_abelianDim, Module.finrank_pi_fintype]
  · -- the jet `σ` lies over the point of `f.ballPoint a.markedPoint 0 = a`
    refine congrArg ULift.up (OverMorphism.ext (hσ.fst_comp.trans ?_))
    rw [hf.ballPoint_zero]
  · -- Equal jets give equal derivatives, so the family is constant to first order in the
    -- direction `x - y`; it is immersed in the base.
    have same : τ x ≫ c.left = τ y ≫ c.left := congr($hxy.1.left)
    have imm : IsHolomorphicImmersionAt (fun q ↦
      (U.datumPoint 1 (f.ballPoint a.markedPoint q)).left) 0 :=
      U.isHolomorphicImmersionAt_datumPoint 0 hf.zero_mem
    refine sub_eq_zero.mp (imm.2 _ (isFirstOrderConst_iff.mpr fun V s hV ↦ ?_))
    have value_x := (jet_c x V s hV).2
    rw [same, (jet_c y V s hV).2] at value_x
    -- `using!`: the derivative parts match the goal only up to unfolding the maps of points.
    simpa [sub_eq_zero] using! congrArg TrivSqZeroExt.snd value_x.symm
  · -- By the chain rule, both sides are the jet of `q ↦ f.ballPoint a.markedPoint (K q)` in the
    -- direction `x`.
    have chain : IsJet (fun q ↦ (U.datumPoint 1 (f.ballPoint a.markedPoint (K q))).left) 0
        (LinearMap.applyₗ x) (τ (K x) ≫ c.left) :=
      (isJet_comp_iff (ContinuousLinearMap.mk K).hasFDerivAt
        (U.isHolomorphicImmersionAt_datumPoint _ (by simpa using hf.zero_mem)).1).mpr
        -- `using!`: `jet_c (K x)` matches this goal only up to unfolding
        (by simpa using! jet_c (K x))
    exact (jet_v x).unique chain

/-- Two moduli points `a` and `b` with the same complex point in the base (`hab`) have the same
complex point in the closure `C` after `a` is translated by `κ⁻¹` for some `κ` in
`levelGU D.Index D.level`. -/
lemma New.Variety.UniversalFamily.GraphClosure.exists_point_act_eq {E : Type} [Field E] [CMBase E]
    {R : Subalgebra (𝓞 E) E} {D : PEL E} {U : UniversalFamily D R} {ν : ℕ}
    [NeZero ν] {J : Type} [Finite J] {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}
    (C : U.GraphClosure γ ν) {a b : ModuliPoint E D.Index ν}
    (hab : U.datumPoint 1 a = U.datumPoint 1 b) :
    ∃ κ : levelGU D.Index D.level,
      C.point (a.act ⟨↑κ⁻¹, mem_GUPlus_of_mem_levelGU κ⁻¹.property⟩) = C.point b := by
  -- `z` is an isomorphism of level `D.level` from `a` to `b`. Its level condition gives `κ`; after
  -- translating `a` by `κ⁻¹`, `z` is an isomorphism of every level, in particular of the level
  -- `𝔫` at which the points of `C` are determined.
  obtain ⟨z, hz⟩ := datumPoint_eq_iff.mp hab
  obtain ⟨𝔫, h_point_eq⟩ := C.exists_level_point_eq
  exact ⟨⟨_, hz.mem_level.1⟩, h_point_eq
    { mem_level := by simp [act]
      reflection_eq := hz.reflection_eq
      sub_mem_lattice := by simpa [act] using hz.sub_mem_lattice }⟩

/-- A map `f` from the closure `C` to the base that translates the complex points by `g` is
determined by the coset of `g` modulo `levelGU D.Index D.level`: there is one map `u` on all cosets
with `f = u ⟦g⟧` for every such `f`. The map `c` serves only (the hypothesis `_hc` is unused) to
show that maps to the base exist. -/
lemma New.Variety.UniversalFamily.GraphClosure.exists_forall_eq_apply_mk_of_translate {E : Type}
    [Field E] [CMBase E] {R : Subalgebra (𝓞 E) E} {D : PEL E} {U : UniversalFamily D R} {ν : ℕ}
    [NeZero ν] {J : Type} [Finite J] {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}
    (C : U.GraphClosure γ ν)
    {c : C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (_hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) :
    ∃ u : (GL D.Index (𝔸f E) ⧸ levelGU D.Index D.level) →
        (C.scheme ⟶ (Over.map U.base.hom).obj
          (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))),
      ∀ {g : GL D.Index (𝔸f E)}
        {f : C.scheme ⟶ (Over.map U.base.hom).obj
          (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
        (hg : g ∈ GUPlus E D.Index),
      (∀ a : ModuliPoint E D.Index ν, C.point a ≫ f = U.datumPoint 1 (a.act ⟨g, hg⟩)) →
      f = u ⟦g⟧ := by
  -- the legs: maps `f` that translate complex points by some `g`
  let Leg := Σ' (g : GUPlus E D.Index)
    (f : C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))),
    ∀ a : ModuliPoint E D.Index ν, C.point a ≫ f = U.datumPoint 1 (a.act g)
  -- two legs whose `g` have the same coset agree on all complex points, hence are equal
  have factors :
      FactorsThrough (fun p : Leg ↦ p.snd.fst) fun p : Leg ↦
        (p.fst.val : GL D.Index (𝔸f E) ⧸ levelGU D.Index D.level) := by
    rintro ⟨⟨g, hg⟩, f, hf⟩ ⟨⟨g', hg'⟩, f', hf'⟩ hpq
    refine C.isSeparatingFamily.hom_ext fun a ↦ ?_
    -- the isomorphism is `1`; its level condition is the equality of cosets `hpq`
    simpa [hf, hf', act, datumPoint_eq_iff, isLevelIso_iff, ratConj] using ⟨1, by
      simpa [QuotientGroup.eq] using hpq.symm⟩
  have h_nonempty : Nonempty (C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))) := ⟨c⟩
  obtain ⟨u, hu⟩ := (factorsThrough_iff _).mp factors
  exact ⟨u, fun hg h ↦ congrFun hu ⟨⟨_, hg⟩, _, h⟩⟩

/-- Maps from a subring `R` of a number field that contains the integers to fields of
characteristic zero are injective, as `R` is algebraic over `ℤ`. -/
lemma New.Variety.injective_of_subalgebra_of_charZero {E : Type*} [Field E] [NumberField E]
    (R : Subalgebra (𝓞 E) E) (k : Type*) [Field k] [CharZero k] (f : R →+* k) :
    Function.Injective f := by
  -- `E` is algebraic over `ℤ` through `𝓞 E`, hence so is its subring `R`; a map from an algebraic
  -- `ℤ`-algebra to a field of characteristic zero is injective
  let algebra_R_k : Algebra R k := f.toAlgebra
  have h_alg_E : Algebra.IsAlgebraic ℤ E := IsAlgebraic.trans ℤ (𝓞 E) E
  have h_alg_R : Algebra.IsAlgebraic ℤ R := h_alg_E.tower_bot_of_injective Subtype.val_injective
  exact h_alg_R.injective_tower_top R Int.cast_injective

namespace New.Variety

section TowerHelpers

variable {E : Type} [Field E] [CMBase E] {R : Subalgebra (𝓞 E) E}
  {D : PEL E} {U : UniversalFamily D R} {ν : ℕ}

/-- The finite quotient of `levelGU D.Index D.level` by the normal core of its subgroup of level
`M`: the deck group of a cover of the tower in `New.Variety.exists_model`. -/
private abbrev TowerQuot (D : PEL E) (M : nonZeroDivisors (𝓞 E)) : Type :=
  levelGU D.Index D.level ⧸ ((levelGU D.Index (M : 𝓞 E)).subgroupOf
    (levelGU D.Index D.level)).normalCore

open scoped Classical in
/-- The pairs `(𝔪, κ * g)` that define the cover of level `i` in `New.Variety.exists_model`: `κ`
runs over `New.Variety.TowerQuot D M` (through the chosen representative `out`) and `(𝔪, g)` over
`i`, `(1, 1)` and `(M, 1)`. -/
private noncomputable abbrev towerPairs (D : PEL E) (M : nonZeroDivisors (𝓞 E))
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index))
    (j : TowerQuot D M × ↥(insert (M, 1) (insert 1 i))) :
    nonZeroDivisors (𝓞 E) × GUPlus E D.Index :=
  (j.2.1.1, ⟨_, mem_GUPlus_of_mem_levelGU j.1.out.2⟩ * j.2.1.2)

open scoped Classical in
/-- On the cover `C` of level `i` with pairs `New.Variety.towerPairs D M i`, the factor `(⟦κ⟧, x)`
of the point of `a` may be computed with the representative `κ` instead of the chosen one: the two
differ by an element of level `M`, which `hM` conjugates into the level of every pair. -/
private lemma UniversalFamily.GraphClosure.point_comp_proj_towerPairs
    {M : nonZeroDivisors (𝓞 E)} {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index)}
    (hM : ∀ x ∈ insert (M, 1) (insert 1 i), ∀ k ∈ levelGU D.Index (M : 𝓞 E),
      (x.2 : GL D.Index (𝔸f E))⁻¹ * k * x.2 ∈ levelGU D.Index D.level ⊓ levelGU D.Index x.1)
    (C : U.GraphClosure (towerPairs D M i) ν) {a : ModuliPoint E D.Index ν}
    (x : ↥(insert (M, 1) (insert 1 i))) (κ : levelGU D.Index D.level) :
    C.point a ≫ C.proj (⟦κ⟧, x) =
      U.datumPoint x.1.1 (a.act (⟨κ, mem_GUPlus_of_mem_levelGU κ.2⟩ * x.1.2)) := by
  -- `κ⁻¹` times the chosen representative of `⟦κ⟧` has level `M`
  have h_deep : (κ.1⁻¹ * (κ : TowerQuot D M).out) ∈ levelGU D.Index (M : 𝓞 E) := by
    simpa using! QuotientGroup.eq.1 (κ : TowerQuot D M).out_eq.symm 1
  rw [point_comp_proj]
  exact datumPoint_eq_iff.2 ⟨1, by
    simpa [towerPairs, act, isLevelIso_iff, mul_assoc, ratConj] using! hM _ x.2 _ h_deep⟩

open scoped Classical in
/-- The element `κ` of `levelGU D.Index D.level` acts on the cover `C` of level `i` by a map `p`
that permutes the factors, `(q, x) ↦ (κ⁻¹ q, x)`, and translates complex points by `κ⁻¹`. -/
private lemma UniversalFamily.GraphClosure.exists_deck_towerPairs
    {M : nonZeroDivisors (𝓞 E)} {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index)}
    (hM : ∀ x ∈ insert (M, 1) (insert 1 i), ∀ k ∈ levelGU D.Index (M : 𝓞 E),
      (x.2 : GL D.Index (𝔸f E))⁻¹ * k * x.2 ∈ levelGU D.Index D.level ⊓ levelGU D.Index x.1)
    (C : U.GraphClosure (towerPairs D M i) ν) (κ : levelGU D.Index D.level) :
    ∃ p : C.scheme ⟶ C.scheme,
      (∀ j : TowerQuot D M × ↥(insert (M, 1) (insert 1 i)),
        p ≫ C.proj j = C.proj (κ⁻¹ * j.1, j.2)) ∧
        ∀ a : ModuliPoint E D.Index ν,
          C.point a ≫ p = C.point (a.act ⟨↑κ⁻¹, mem_GUPlus_of_mem_levelGU κ⁻¹.2⟩) :=
  C.exists_lift _ _ fun a j ↦ by
    rw [← j.1.out_eq]
    exact (C.point_comp_proj_towerPairs hM _ _).trans (by simp [towerPairs, act, mul_assoc])

open scoped Classical in
/-- The deck maps `p κ` act freely on complex points: if `p κ` and `p κ'` agree at the point of `x`,
then `κ` and `κ'` have the same class in `New.Variety.TowerQuot D M`. Compare the factors
`(⟦κ * q⁻¹⟧, (M, 1))`: the isomorphism between the two translates is an automorphism of level
`D.level`, hence trivial as the level is neat. -/
private lemma UniversalFamily.GraphClosure.eq_of_point_comp_deck_eq
    (hN : IsNeat D.Index D.level) {M : nonZeroDivisors (𝓞 E)}
    {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index)}
    (hM : ∀ x ∈ insert (M, 1) (insert 1 i), ∀ k ∈ levelGU D.Index (M : 𝓞 E),
      (x.2 : GL D.Index (𝔸f E))⁻¹ * k * x.2 ∈ levelGU D.Index D.level ⊓ levelGU D.Index x.1)
    (C : U.GraphClosure (towerPairs D M i) ν) {p : levelGU D.Index D.level → (C.scheme ⟶ C.scheme)}
    (hp : ∀ (κ : levelGU D.Index D.level) (a : ModuliPoint E D.Index ν),
      C.point a ≫ p κ = C.point (a.act ⟨↑κ⁻¹, mem_GUPlus_of_mem_levelGU κ⁻¹.2⟩))
    {x : ModuliPoint E D.Index ν} {κ κ' : levelGU D.Index D.level}
    (h_eq : C.point x ≫ p κ = C.point x ≫ p κ') :
    (κ : TowerQuot D M) = κ' := by
  refine QuotientGroup.eq.2 fun q ↦ ?_
  rw [hp, hp] at h_eq
  obtain ⟨z, hz⟩ := datumPoint_eq_iff.1
    (by simpa only [C.point_comp_proj_towerPairs hM] using
      h_eq =≫ C.proj ⟨⟦κ * q⁻¹⟧, _, mem_insert_self ..⟩)
  obtain ⟨h_level_𝔑, h_level_M⟩ := hz.mem_level
  have h_aut : x.frame⁻¹ * toFinGL z * x.frame ∈ levelGU D.Index D.level := by
    simpa [mul_mem_cancel_left, mul_assoc, act] using mul_mem h_level_𝔑 q.2
  obtain rfl : z = 1 := hN.eq_one_of_mem_levelGU x.isSignedFrame h_aut hz.reflection_eq
  simpa [mul_assoc, Subgroup.mem_subgroupOf, act] using h_level_M

end TowerHelpers

end New.Variety

/-- Let `U` be a universal family over `R` for the PEL data `D` (`New.Variety.UniversalFamily`),
where `E` contains ℚ(√−d₀) with d₀ ≡ 3 mod 4. Suppose that `D.level` is neat and that `D.β` is the
image of (1 + √−d₀)/2. Suppose also that `D` is good (`New.PEL.IsGoodAt`) at every finite place `w`
that is safe for `D.level`, meaning that the place of ℚ(√−d₀) below `w` is split and prime to the
discriminant, and that `D.level` lies neither in `w` nor in any place above its conjugate. Then for
every ν ≠ 0 there is a model `New.Variety.Model D.Index d₀ D.level ν R`, that is, a tower of
Kuga–Sato varieties over `R` with base `base`, schemes `cover i` and legs `leg` to the base, finite
deck groups `deckGroup i`, maps `mulMap` and complex points, satisfying the listed properties. -/
lemma New.Variety.exists_model {E : Type} [Field E] [CMBase E]
    {d₀ : ℕ} [HasQuadSubfield d₀ E] {R : Subalgebra (𝓞 E) E} {D : PEL E} (U : UniversalFamily D R)
    (hN : IsNeat D.Index D.level) (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E)
      (QuadField.betaK d₀))
    (hG : ∀ w : FinPlace E, IsSafe D.level w → D.IsGoodAt w.asIdeal) (ν : ℕ) [NeZero ν] :
    Nonempty (Model D.Index d₀ D.level ν R) := by
  classical
  -- The cover of level `i` is the closure `C i` of the tuples of complex points translated by
  -- `κ * g`, with `κ` in the finite quotient `New.Variety.TowerQuot D (M i)` of
  -- `levelGU D.Index D.level` and `(𝔪, g)` in `i` or equal to `(1, 1)` or `(M i, 1)`
  -- (`New.Variety.towerPairs`). All maps between covers are lifts of translations of points, and
  -- are determined by them. `M i` is chosen so that `g⁻¹ K(M i) g ⊆ K(𝔑) ∩ K(𝔪)` for all these
  -- `(𝔪, g)`.
  choose M hM using exists_level_conj_mem (n := D.Index) hN.ne_zero
  -- The base is the fibre power at level `1`: smooth, with dense complex points, and `m α`
  -- multiplies the marked points by `α`.
  obtain ⟨smooth, dense, m, hm⟩ := U.smooth_and_isDenseFamily_and_exists_comp_eq_act ν
  obtain ⟨C⟩ : Nonempty (∀ i, U.GraphClosure (towerPairs D (M i) i) ν) := inferInstance
  -- `κ` acts on `C i` by permuting the factors: this is the deck transformation `p κ`
  choose p p_proj pt_p using fun {i} ↦ (C i).exists_deck_towerPairs (hM i)
  -- the legs `u i`, and the set `s i` of the `g` for which `u i ⟦g⟧` translates points by `g`
  have pt_base (i) (a : ModuliPoint E D.Index ν) :
      (C i).point a ≫ (C i).proj ⟨⟦1⟧, 1, by simp⟩ = U.datumPoint 1 a := by
    simp [↓(C i).point_comp_proj_towerPairs (hM i), act]
  choose u eq_u using fun i ↦ (C i).exists_forall_eq_apply_mk_of_translate (pt_base i)
  let s i := {g | ∃ hg, ∀ a, (C i).point a ≫ u i ⟦g⟧ = U.datumPoint 1 (a.act ⟨g, hg⟩)}
  have mem_s {i g f} (hg : g ∈ GUPlus E D.Index)
      (h : ∀ a, (C i).point a ≫ f = U.datumPoint 1 (a.act ⟨g, hg⟩)) : g ∈ s i :=
    ⟨hg, by rwa [← eq_u i hg h]⟩
  have one_mem_s i : 1 ∈ s i := mem_s (one_mem _) (by simpa [act] using pt_base i)
  have pt_u_one {i} a : (C i).point a ≫ u i ⟦1⟧ = U.datumPoint 1 a := by
    simpa [act] using (one_mem_s i).2 a
  have comp_u {g hg i j f} (h : ∀ a, (C i).point a ≫ f = (C j).point (a.act ⟨g, hg⟩)) q
      (hq : q ∈ s j) : f ≫ u j ⟦q⟧ = u i ⟦g * q⟧ :=
    eq_u i (mul_mem hg hq.1) (by simp [reassoc_of% h, hq.2, act, mul_assoc])
  -- `p` is a homomorphism, trivial on the normal core, so the finite group `TowerQuot D (M i)` acts
  let deck i : TowerQuot D (M i) →* End (C i).scheme := QuotientGroup.lift _
    ⟨⟨fun κ ↦ .of (p κ), End.ext ((C i).isSeparatingFamily.hom_ext (by simp [pt_p, act]))⟩,
      fun _ _ ↦ End.ext
        ((C i).isSeparatingFamily.hom_ext (by simp [pt_p, ← assoc, act, mul_assoc]))⟩
    fun κ hκ ↦ End.ext <| ReducedClosure.hom_ext _ fun j ↦ by
      erw [p_proj, mul_eq_right.2]
      · simp
      · simpa
  exact ⟨{ base := _
           cover i := (C i).scheme
           legIndices := s
           leg := u
           one_mem := one_mem_s
           eventually_translate {g} j hg := by
             -- translation by `g` lifts once `i` contains the `g`-translates of all pairs
             refine (eventually_all.2 fun x ↦ eventually_finset_mem_atTop
                 ((towerPairs D (M j) j x).1, (⟨g, hg⟩ * (towerPairs D (M j) j x).2 :))).mono
               fun i hi ↦ ?_
             obtain ⟨f, -, hf⟩ :=
               (C j).exists_lift (C' := C i) (·.act ⟨g, hg⟩)
                 (fun x ↦ (C i).proj ⟨⟦1⟧, _, mem_insert_of_mem (mem_insert_of_mem (hi x))⟩)
                 (by simp [↓(C i).point_comp_proj_towerPairs (hM i), towerPairs, act, mul_assoc])
             exact ⟨mem_s (f := f ≫ u j ⟦1⟧) hg (by simp [← assoc, hf, pt_u_one]), f, comp_u hf⟩
           deckGroup i := .of (TowerQuot D (M i))
           deck := deck
           deck_comp_leg i := Quot.ind fun κ ↦ ⟨κ⁻¹, comp_u (pt_p κ)⟩
           mulMap := m
           point i := (C i).point
           point_surjective i := (C i).point_surjective pt_u_one
           point_eq_iff := by simp [pt_u_one, datumPoint_eq_iff]
           point_leg g α a h := by simp [reassoc_of% h.2, pt_u_one, hm]
           dimension := _
           smooth := smooth
           covering i := by
             refine isGaloisCovering_of_complex_points (injective_of_subalgebra_of_charZero R)
               (Quot.ind fun κ ↦ ?_) ?_ ?_
             · -- `u i ⟦1⟧` is invariant under the deck group
               exact (comp_u (pt_p κ) 1 (one_mem_s i)).trans (congrArg (u i) (by simp
                 [QuotientGroup.eq]))
             · -- its image is closed and contains the dense points `U.datumPoint 1 a`
               exact dense.surjective _ _ fun a ↦ congr($(pt_u_one a).1)
             · -- simply transitive on fibres; every complex point is some `(C i).point x`
               refine ((C i).point_surjective pt_u_one).forall₂.2 fun x y h ↦ ?_
               rw [pt_u_one, pt_u_one] at h
               obtain ⟨κ, hκ⟩ := (C i).exists_point_act_eq h
               rw [← pt_p] at hκ
               exact ⟨⟦κ⟧, hκ, Quot.ind fun κ' hκ' ↦
                 (C i).eq_of_point_comp_deck_eq hN (hM i) (fun κ a ↦ pt_p κ a) (hκ'.trans hκ.symm)⟩
           tangent i g α a z μ h :=
             (C i).isTangentPoly_localTerm_of_translate pt_u_one fun a ↦ by
               simp [reassoc_of% h.2, hm]
           congruence w hw i 𝔭 h𝔭 hs l f _ hq :=
             (C i).congruenceRelation hβ pt_u_one hw (hG _ hw) h𝔭 (fun A ↦ (hs A).2) hq }⟩

end GrhPort1

-- Lib.General.Geometry.SmoothnessCriterion
section GrhPort2

/-!
# Smoothness near an arc from an immersive generic family and a bound on the tangent space

A criterion for smoothness of a scheme `X` over a normal domain `R` near an arc `Spec V ⟶ X`, where
`V` is a valuation subring of `ℂ`.

* `New.Variety.exists_landsIn_smoothOfRelativeDimension`: the criterion.

Idea: by the tangent bound, `d` functions map `X` to affine `d`-space over `R`, unramified at the
closed point of the arc. The holomorphic family makes this map dominant, so it is étale there.

Notions from other files:
* `New.LandsIn`: The morphism t: Y → X lands in the open U, that is, t⁻¹U is all of Y.
* `New.IsHolomorphicImmersionAt`: A family of complex points is holomorphic at a parameter and
  constant to first order only in the direction 0.
* `New.specMap`: The morphism of spectra given by a ring homomorphism.
* `New.Variety.sqZeroReduction`: The morphism from Spec R to Spec (R ⊕ M) given by the projection
  of the trivial square-zero extension.
* `New.PointFn.ofSection`: The function on ring-valued points given by a section s over U: its value
  at t is t*s if t lands in U, and 0 otherwise.
-/

open CategoryTheory AlgebraicGeometry Spec Set IsLocalRing CommRingCat TrivSqZeroExt Algebra Module
  TensorProduct MvPolynomial KaehlerDifferential IsLocalization.Away Localization LinearMap RingHom
  Cardinal New.PointFn HasRingHomProperty IsStandardSmoothOfRelativeDimension

/-- Let `S` be a quotient of a standard étale algebra over a normal domain `A`, with a map to a
domain `V` in which `A` embeds. Then `S` is étale over `A` after inverting some `g` whose image in
`V` is a unit. -/
lemma New.Variety.exists_etale_away_of_faithful {A S V : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing S] [CommRing V] [IsDomain V] [Algebra A S] [Algebra A V]
    [Algebra S V] [IsScalarTower A S V] [FaithfulSMul A V] (C : StandardEtalePair A)
    (π : C.Ring →ₐ[A] S) (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧ Algebra.Etale A (Away g) := by
  -- The image `y` in `V` of the generator `P.x` is a simple root of the monic `P.f`. By normality
  -- `P.f = minpoly A y * q`, and inverting `q(P.x)` kills the kernel of `π`.
  obtain ⟨⟨P⟩⟩ : IsStandardEtale A C.Ring := instIsStandardEtaleRing C
  let y : V := algHom A S V (π P.x)
  have hy : P.HasMap y := (P.hasMap.map π).map (algHom A S V)
  have root_iff (a : Polynomial A) : a.aeval y = 0 ↔ minpoly A y ∣ a :=
    minpoly.isIntegrallyClosed_dvd_iff ⟨P.f, P.monic_f, hy.1⟩ a
  obtain ⟨q, hq⟩ : minpoly A y ∣ P.f := (root_iff P.f).mp hy.1
  obtain ⟨-, q_unit⟩ : IsUnit ((minpoly A y).derivative.aeval y) ∧ IsUnit (q.aeval y) := by
    simpa [hq] using hy.isUnit_derivative_f
  have ker_killed (c : C.Ring) (hc : π c = 0) : q.aeval P.x * c = 0 := by
    -- up to a unit, `c` is a polynomial `a(P.x)`; here `a(y) = 0`, so `P.f` divides `q * a`
    obtain ⟨a, n, ha⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x c
    obtain ⟨b, rfl⟩ : minpoly A y ∣ a := by simp [← root_iff, y, a.aeval_algHom_apply, ← ha, hc]
    rw [← (P.hasMap.2.pow n).mul_left_eq_zero]
    calc
      _ = (P.f * b).aeval P.x := by rw [mul_assoc, ha, hq, ← map_mul, mul_left_comm, mul_assoc]
      _ = 0 := by simp [P.hasMap.1]
  have bij : Function.Bijective (awayMapₐ π (q.aeval P.x)) :=
    ⟨awayMap_injective_iff.mpr fun c hc ↦ ⟨1, by simpa using ker_killed c hc⟩,
      mapₐ_surjective_of_surjective _ hπ⟩
  -- the image of `π (q.aeval P.x)` in `V` is `q(y)`, a unit
  refine ⟨π (q.aeval P.x), ?_, .of_equiv (.ofBijective _ bij)⟩
  change IsUnit (algHom A S V (π (q.aeval P.x)))
  simpa [y, Polynomial.aeval_algHom_apply] using q_unit

/-- The differentials of elements of `B` span the relative cotangent space at a `k`-point. -/
lemma New.Variety.span_tmul_differential {R B : Type*} (k : Type*) [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] :
    Submodule.span k (Set.range (TensorProduct.mk B k Ω[B⁄R] 1 ∘ D R B)) = ⊤ := by
  simp [Set.range_comp, ← Submodule.baseChange_span, span_range_derivation]

/-- If the relative cotangent space at a `k`-point has dimension at most `d`, the differentials
of `d` elements span it. -/
lemma New.Variety.exists_span_differentials {R k : Type*} {B : Type} [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] [Algebra.FiniteType R B] {d : ℕ}
    (h_le : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ z : Fin d → B, Submodule.span k
      (Set.range fun i : Fin d ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (z i))) = ⊤ := by
  -- Choose a basis among the differentials; it has at most `d` elements, so pad it to `Fin d`.
  let diff : B → k ⊗[B] Ω[B⁄R] := fun y ↦ 1 ⊗ₜ[B] D R B y
  obtain ⟨ι, x, -, span_x, indep⟩ : ∃ (ι : Type) (x : ι → B), Function.Injective x ∧
      Submodule.span k (Set.range (diff ∘ x)) = Submodule.span k (Set.range diff) ∧
      LinearIndependent k (diff ∘ x) :=
    exists_linearIndependent' k diff
  have card_le : #ι ≤ #(Fin d) := by grw [indep.cardinalMk_le_finrank, h_le, Cardinal.mk_fin]
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) := (Cardinal.le_def _ _).1 card_le
  obtain ⟨z, rfl⟩ : ∃ z : Fin d → B, z ∘ e = x := e.injective.surjective_comp_right x
  refine ⟨z, top_unique ((span_x.trans (span_tmul_differential k)).ge.trans ?_)⟩
  exact Submodule.span_mono (range_subset_iff.mpr fun i ↦ ⟨e i, rfl⟩)

/-- Let `B` be of finite type over `A`. If the differentials of elements coming from `A` span the
cotangent space of `B` over `R` at a `k`-point, then `B` is unramified over `A` at that point. -/
lemma New.Variety.isUnramifiedAt_of_span_differentials {R A B k : Type*} {ι : Sort*} [CommRing R]
    [CommRing A] [CommRing B] [Field k] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra B k] [Algebra.FiniteType A B] (x : ι → A)
    (hx : Submodule.span k
      (Set.range fun i : ι ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (algebraMap A B (x i)))) = ⊤) :
    IsUnramifiedAt A (PrimeSpectrum.comap (algebraMap B k) ⊥).asIdeal := by
  set p : PrimeSpectrum B := PrimeSpectrum.comap (algebraMap B k) ⊥
  -- `k` is an algebra over the residue field of `p`, as `p` is the kernel of `B → k`
  let toK : p.asIdeal.ResidueField →ₐ[B] k :=
    Ideal.ResidueField.liftₐ p.asIdeal (ofId B k) le_rfl fun _ ↦ .mk0 _
  algebraize [toK.toRingHom]
  refine unramifiedLocus_eq_compl_support.superset fun hp : p ∈ Module.support B Ω[B⁄A] ↦ ?_
  -- then `k ⊗ Ω[B⁄A]` is non-zero, but it is the image of `k ⊗ Ω[B⁄R]` under the zero map
  rw [mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  have : Nontrivial (k ⊗[B] Ω[B⁄A]) :=
    (AlgebraTensorModule.cancelBaseChange B p.asIdeal.ResidueField k k Ω[B⁄A]).symm.nontrivial
  let pr : k ⊗[B] Ω[B⁄R] →ₗ[k] k ⊗[B] Ω[B⁄A] := (KaehlerDifferential.map R A B B).baseChange k
  have pr_zero : pr = 0 := ext_on_range hx (by simp [pr])
  exact ne_zero_of_surjective (baseChange_surjective k (map_surjective R A B)) pr_zero

/-- A polynomial ring in finitely many variables over a normal domain is normal. -/
lemma New.Variety.isIntegrallyClosed_mvPolynomial_fin {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact .of_equiv (isEmptyRingEquiv R (Fin 0)).symm
  | succ n ih => exact .of_equiv (finSuccEquiv R n).symm.toRingEquiv

/-- An algebra that is standard smooth of relative dimension `0` over the polynomial ring in `d`
variables over `R` is standard smooth of relative dimension `d` over `R`. -/
lemma New.Variety.isStandardSmoothOfRelativeDimension_of_mvPolynomial {R S : Type*} {d : ℕ}
    [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S] [Algebra (MvPolynomial (Fin d) R) S]
    [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin d) R) S] :
    Algebra.IsStandardSmoothOfRelativeDimension d R S := by
  have : Algebra.IsStandardSmooth R (MvPolynomial (Fin d) R) :=
    .of_basis_kaehlerDifferential (mvPolynomialBasis R (Fin d)) (by simp [subset_def])
  have : Algebra.IsStandardSmoothOfRelativeDimension d R (MvPolynomial (Fin d) R) := by
    simp [IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
      rank_eq_card_basis (mvPolynomialBasis R (Fin d))]
  simpa using IsStandardSmoothOfRelativeDimension.trans d 0 R (MvPolynomial (Fin d) R) S

/-- Let `A = R[X₁, …, X_d]` with `R` a normal domain, and let `S` be a quotient of a standard étale
`A`-algebra, with a map to a domain `V` in which `A` embeds. Then `S` is standard smooth of relative
dimension `d` over `R` after inverting some `g` whose image in `V` is a unit. -/
lemma New.Variety.exists_isStandardSmoothOfRelativeDimension_away {R S V : Type*} {d : ℕ}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [CommRing V] [IsDomain V]
    [Algebra R S] [Algebra (MvPolynomial (Fin d) R) S] [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [Algebra (MvPolynomial (Fin d) R) V] [Algebra S V] [IsScalarTower (MvPolynomial (Fin d) R) S V]
    (h_inj : Function.Injective (algebraMap (MvPolynomial (Fin d) R) V))
    (C : StandardEtalePair (MvPolynomial (Fin d) R)) (π : C.Ring →ₐ[MvPolynomial (Fin d) R] S)
    (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d R (Away g) := by
  have : FaithfulSMul (MvPolynomial (Fin d) R) V :=
    (faithfulSMul_iff_algebraMap_injective _ V).2 h_inj
  have : IsIntegrallyClosed (MvPolynomial (Fin d) R) := isIntegrallyClosed_mvPolynomial_fin d
  obtain ⟨g, g_unit, g_etale⟩ := exists_etale_away_of_faithful (V := V) C π hπ
  rw [Etale.iff_isStandardSmoothOfRelativeDimension_zero] at g_etale
  exact ⟨g, g_unit, isStandardSmoothOfRelativeDimension_of_mvPolynomial⟩

/-- Two points of `X` that factor through a monomorphism `j : Spec B ⟶ X` are equal if and only if
the ring maps on `B` agree. -/
lemma New.Variety.specMap_comp_mono_eq_iff {X : Scheme} {B : CommRingCat} {S : Type} [CommRing S]
    (j : Spec B ⟶ X) [Mono j] (φ ψ : B →+* S) :
    specMap φ ≫ j = specMap ψ ≫ j ↔ ∀ x : B, φ x = ψ x := by
  simp [cancel_mono, map_inj, ConcreteCategory.hom_ext_iff]

/-- Let `Spec B ⟶ X` be a monomorphism over `Spec R`, and `t` the `k`-point of `X` given by
`B → k`. Suppose that `finrank k M ≤ d` whenever a deformation of `t` over `k ⊕ M*`, constant in
`Spec R`, pulls back to the constant point along `l : M` only for `l = 0`. Then the relative
cotangent space of `B` at `t` has dimension at most `d`. -/
lemma New.Variety.finrank_cotangent_le {d : ℕ} {X : Scheme} {R B : CommRingCat} {k : Type}
    [Field k] [Algebra R B] [Algebra B k] (s : X ⟶ Spec R) (j : Spec B ⟶ X) [Mono j]
    (hj : j ≫ s = specMap (algebraMap R B))
    (h_tangent : ∀ (M : ModuleCat k) (τ : Spec (of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      sqZeroReduction k (Dual k M) ≫ τ = specMap (algebraMap B k) ≫ j →
      τ ≫ s =
        specMap (algebraMap k (TrivSqZeroExt k (Dual k M))) ≫ specMap (algebraMap B k) ≫ j ≫ s →
      (∀ l : M,
        specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ τ =
          specMap (algebraMap k (TrivSqZeroExt k k)) ≫ specMap (algebraMap B k) ≫ j →
        l = 0) →
      Module.finrank k M ≤ d) :
    Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d := by
  -- Apply `h_tangent` to the dual of the cotangent space and the first-order point `x ↦ x(t) + dx`.
  let diff : B → k ⊗[B] Ω[B⁄R] := fun y ↦ 1 ⊗ₜ[B] D R B y
  have diff_mul (x y : B) :
      diff (x * y) = algebraMap B k x • diff y + algebraMap B k y • diff x := by
    simp [diff, tmul_add, smul_tmul']
  let τ : B →+* TrivSqZeroExt k (Dual k (Dual k (k ⊗[B] Ω[B⁄R]))) :=
    { toFun x := .inl (algebraMap B k x) + .inr (Dual.eval k _ (diff x))
      map_one' := by simp [diff]
      map_mul' x y := by ext <;> simp [diff_mul]
      map_zero' := by simp [diff]
      map_add' := by simp [diff, TrivSqZeroExt.ext_iff, tmul_add] }
  rw [← Subspace.dual_finrank_eq]
  refine h_tangent (.of k _) (specMap τ ≫ j) ?_ ?_ fun l hl ↦
    ext_on_range (span_tmul_differential (R := R) (B := B) k) ?_
  · -- the constant part of `τ` is `t`; `-Spec.map_comp` keeps the two composites combined
    simp [τ, ← map_comp_assoc, -Spec.map_comp, ← ofHom_comp, specMap_comp_mono_eq_iff]
  · -- `τ` is constant on `R`, as `D` is `R`-linear
    simp [τ, diff, hj, ← Spec.map_comp, algebraMap_eq_inl, map_inj, ConcreteCategory.hom_ext_iff]
  · -- if the pull-back along `l` is constant, `l` kills every `dx`, and these span
    change ∀ y : B, l (diff y) = 0
    simpa [τ, ← map_comp_assoc, -Spec.map_comp, ← ofHom_comp, specMap_comp_mono_eq_iff,
      TrivSqZeroExt.ext_iff, algebraMap_eq_inl] using hl

/-- A ring map `θ` from a formally unramified `A`-algebra to `K ⊕ K` (square zero) whose
infinitesimal part vanishes on `A` has zero infinitesimal part. -/
lemma New.Variety.inl_fst_eq_of_formallyUnramified {A B K : Type*} [CommRing A] [CommRing B]
    [CommRing K] [Algebra A B] [FormallyUnramified A B] (θ : B →+* TrivSqZeroExt K K)
    (hθ : ∀ a : A, (θ (algebraMap A B a)).snd = 0) (x : B) :
    TrivSqZeroExt.inl (θ x).fst = θ x := by
  algebraize [θ.comp (algebraMap A B)]
  let θ₀ : B →ₐ[A] TrivSqZeroExt K K := ⟨(inlHom K K).comp ((fstHom K K K).toRingHom.comp θ),
    fun a ↦ TrivSqZeroExt.ext rfl (hθ a).symm⟩
  have θ_eq : θ₀ = ⟨θ, fun _ ↦ rfl⟩ :=
    FormallyUnramified.ext' _ ⟨2, kerIdeal_sq K K⟩ _ _ (fun y ↦ by simp [θ₀])
  exact DFunLike.congr_fun θ_eq x

/-- Let `φ` be a holomorphic immersion at `b`, let `W` be an affine open and `f` a function on it
such that `Γ(X, W)[1/f]` is formally unramified over `A`, and let `φ b` land in the locus where `f`
is invertible. If the functions coming from `A` are constant to first order on the family along
`v`, then `v = 0`. -/
lemma New.Variety.eq_zero_of_fderiv_ofSection_eq_zero {A : Type*} [CommRing A] {d : ℕ} {X : Scheme}
    {W : X.Opens} [Algebra A Γ(X, W)] {f : Γ(X, W)} [FormallyUnramified A (Away f)]
    {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b v : Fin d → ℂ} (hW : IsAffineOpen W)
    (h_imm : IsHolomorphicImmersionAt φ b) (hb : LandsIn (φ b) W)
    (hb_f : LandsIn (φ b) (specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec).opensRange)
    (hA : ∀ a : A, fderiv ℂ
      (fun w : Fin d → ℂ ↦ PointFn.ofSection (algebraMap A Γ(X, W) a) (of ℂ) (φ w)) b v = 0) :
    v = 0 := by
  -- The jet `τ` along `v` (the `ℂ[ε]`-point with values `h(φ b) + ε d(h ∘ φ)(v)`) is given by
  -- `θ : Γ(X, W)[1/f] → ℂ[ε]`, which is constant on `A`.
  obtain ⟨φ_hol, φ_immersive⟩ := h_imm
  obtain ⟨τ, hτ : IsJet φ b (applyₗ v) τ⟩ := φ_hol.exists_isJet (applyₗ v)
  suffices τ_const : τ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ b from
    φ_immersive v (by rwa [τ_const] at hτ)
  obtain ⟨θ, rfl⟩ : ∃ θ : of (Away f) ⟶ of (TrivSqZeroExt ℂ ℂ),
      Spec.map θ ≫ specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec = τ :=
    landsIn_opensRange.1 (hτ.landsIn hb_f)
  have θ_snd (a : A) : (θ (algebraMap A (Away f) a)).snd = 0 := by
    have jet : θ (algebraMap Γ(X, W) (Away f) (algebraMap A Γ(X, W) a)) =
        .inl (PointFn.ofSection (algebraMap A Γ(X, W) a) (of ℂ) (φ b)) + .inr (fderiv ℂ
          (fun w ↦ PointFn.ofSection (algebraMap A Γ(X, W) a) (of ℂ) (φ w)) b v) := by
      refine .trans ?_ (hτ.ofSection_eq hb (algebraMap A Γ(X, W) a))
      rw [← map_comp_assoc, ofSection_map_fromSpec]
      simp
    simp [IsScalarTower.algebraMap_apply A Γ(X, W) (Away f), jet, hA]
  have θ_eq : θ = ofHom ((inlHom ℂ ℂ).comp ((fstHom ℂ ℂ ℂ).toRingHom.comp θ.hom)) :=
    hom_ext (RingHom.ext fun x ↦ (inl_fst_eq_of_formallyUnramified θ.hom θ_snd x).symm)
  rw [← hτ.fst_comp]
  conv_lhs => rw [θ_eq]
  simp [specMap, Spec.map_comp]

/-- Let `Q` be a polynomial over a ring embedded in `ℂ` by `u`, and `Z` a map that is strictly
differentiable with surjective derivative at `b`. If `Q(Z w) = 0` for `w` near `b`, then
`Q = 0`. -/
lemma New.Variety.eq_zero_of_eventually_eval_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {Z : (Fin d → ℂ) → Fin d → ℂ} {Z' : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} {b : Fin d → ℂ} {u : R →+* ℂ}
    (hu : Function.Injective u) (hZ : HasStrictFDerivAt Z Z' b) (hZ' : Z'.range = ⊤)
    {Q : MvPolynomial (Fin d) R}
    (hQ : ∀ᶠ w : Fin d → ℂ in nhds b, MvPolynomial.eval (Z w) (Q.map u) = 0) : Q = 0 := by
  have poly_zero : ∀ y : Fin d → ℂ, MvPolynomial.eval y (Q.map u) = 0 :=
    eq_zero_of_submersion (.eval_mvPolynomial _) hZ hZ' hQ
  exact MvPolynomial.map_injective _ hu (MvPolynomial.funext (by simpa using poly_zero))

/-- In an affine chart `W`, let `A = R[X₁, …, X_d]` act, let `u : R → ℂ` be injective, and let
the function coming from each `P` in `A` have the value `P(Z w)` at `φ w` for `w` near `b`, with
coefficients moved by `u`, where `Z` is analytic. Let `Γ(X, W)[1/f]` be formally unramified over
`A`, let `φ b` land in the locus of `W` where `f` is invertible, and let `φ` be a holomorphic
immersion at `b`. If the function of `Q` vanishes on the family near `b`, then `Q = 0`. -/
lemma New.Variety.eq_zero_of_eventually_ofSection_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {X : Scheme} {W : X.Opens} [Algebra (MvPolynomial (Fin d) R) Γ(X, W)] {f : Γ(X, W)}
    [FormallyUnramified (MvPolynomial (Fin d) R) (Away f)]
    {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b : Fin d → ℂ} {u : R →+* ℂ}
    {Z : (Fin d → ℂ) → Fin d → ℂ} (hW : IsAffineOpen W) (h_imm : IsHolomorphicImmersionAt φ b)
    (hb : LandsIn (φ b) W)
    (hb_f : LandsIn (φ b) (specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec).opensRange)
    (hu : Function.Injective u) (hZ : AnalyticAt ℂ Z b)
    (h_eval : ∀ P : MvPolynomial (Fin d) R,
      (fun w : Fin d → ℂ ↦
          PointFn.ofSection (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) P) (of ℂ) (φ w))
        =ᶠ[nhds b] (fun y : Fin d → ℂ ↦ MvPolynomial.eval y (P.map u)) ∘ Z)
    {Q : MvPolynomial (Fin d) R}
    (hQ : ∀ᶠ w : Fin d → ℂ in nhds b,
      PointFn.ofSection (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) (of ℂ) (φ w) = 0) :
    Q = 0 := by
  -- The derivative of `Z` is injective, hence onto, so `Z` is a submersion at `b`.
  have Z_imm (v : Fin d → ℂ) (hv : fderiv ℂ Z b v = 0) : v = 0 := by
    refine eq_zero_of_fderiv_ofSection_eq_zero hW h_imm hb hb_f
      fun P : MvPolynomial (Fin d) R ↦ ?_
    rw [(h_eval P).fderiv_eq, fderiv_comp b
      (AnalyticOnNhd.eval_mvPolynomial _ _ ⟨⟩).differentiableAt hZ.differentiableAt]
    simp [hv]
  refine eq_zero_of_eventually_eval_eq_zero hu hZ.hasStrictFDerivAt
    (ker_eq_bot_iff_range_eq_top.1 (bot_unique Z_imm)) ?_
  filter_upwards [h_eval Q, hQ] with w hev hw using hev.symm.trans hw

/-- If a section over `U` vanishes at a complex point `x` in `U`, it vanishes at every complex
point in `U` to which `x` specialises. -/
lemma New.Variety.ofSection_eq_zero_of_specializes {X : Scheme} {U : X.Opens} {q : Γ(X, U)}
    {x y : Spec (of ℂ) ⟶ X} (hx : LandsIn x U) (hy : LandsIn y U)
    (hxy : x (closedPoint ℂ) ⤳ y (closedPoint ℂ))
    (hq : PointFn.ofSection q (of ℂ) x = 0) : PointFn.ofSection q (of ℂ) y = 0 := by
  have generise : LandsIn y (X.basicOpen q) → LandsIn x (X.basicOpen q) := by
    simpa [landsIn_iff_mem] using hxy.mem_open (X.basicOpen q).2
  simpa [landsIn_basicOpen, hx, hy, hq] using generise

/-- Let `Spec ρ` be the structure map of an affine chart `W` of `X` over `Spec R`, and let the
points `φ w` lie in `W` near `b`, all over `u : R → ℂ`. Then a polynomial in functions `z i` on
`W` restricts on the family to the polynomial, with coefficients moved by `u`, in the values of
the `z i`. -/
lemma New.Variety.ofSection_eval₂Hom_eventuallyEq {d : ℕ} {X : Scheme} {R : CommRingCat}
    {W : X.Opens} {s : X ⟶ Spec R} {ρ : R ⟶ Γ(X, W)} {u : R ⟶ of ℂ}
    {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b : Fin d → ℂ} (hW : IsAffineOpen W)
    (hρ : Spec.map ρ = hW.fromSpec ≫ s) (hs : ∀ w : Fin d → ℂ, φ w ≫ s = Spec.map u)
    (h_near : ∀ᶠ w : Fin d → ℂ in nhds b, LandsIn (φ w) W) (z : Fin d → Γ(X, W))
    (Q : MvPolynomial (Fin d) R) :
    (fun w : Fin d → ℂ ↦ PointFn.ofSection (eval₂Hom ρ.hom z Q) (of ℂ) (φ w)) =ᶠ[nhds b]
      (fun y : Fin d → ℂ ↦ MvPolynomial.eval y (Q.map u.hom)) ∘
        fun (w : Fin d → ℂ) (i : Fin d) ↦ PointFn.ofSection (z i) (of ℂ) (φ w) := by
  filter_upwards [h_near] with w hw
  -- `evalSection` is the ring map `Γ(X, W) → ℂ` of the point `φ w`, which lies over `u`
  have u_eq : ρ ≫ evalSection _ hw = u :=
    map_injective (by simp [hρ, hs, reassoc_of% map_evalSection_fromSpec])
  simp [ofSection_eq hw, ← u_eq, hom_eval₂]

/-- In an affine chart `W` of `X` over `Spec R`, let `A = R[X₁, …, X_d]` act by `X i ↦ z i` and
let `Γ(X, W)[1/f]` be formally unramified over `A`. Let all `φ w` lie over an injective
`u : R → ℂ`, let `φ` be a holomorphic immersion at `b`, let `φ b` land in the locus where `f`
is invertible, and let `φ b` specialise to `φ w` for `w` near `b`. If `Q(z)` vanishes at `φ b`,
then `Q = 0`: it vanishes at the specialisations, so on the image of a submersion. -/
lemma New.Variety.eq_zero_of_ofSection_eq_zero {d : ℕ} {X : Scheme} {R : CommRingCat}
    {W : X.Opens} [Algebra (MvPolynomial (Fin d) R) Γ(X, W)] {f : Γ(X, W)}
    [FormallyUnramified (MvPolynomial (Fin d) R) (Away f)] {s : X ⟶ Spec R} {ρ : R ⟶ Γ(X, W)}
    {u : R ⟶ of ℂ} {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {b : Fin d → ℂ}
    {z : Fin d → Γ(X, W)} (hW : IsAffineOpen W)
    (hz : ∀ Q : MvPolynomial (Fin d) R,
      algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q = eval₂Hom ρ.hom z Q)
    (hρ : Spec.map ρ = hW.fromSpec ≫ s) (hs : ∀ w : Fin d → ℂ, φ w ≫ s = Spec.map u)
    (hu : Function.Injective u) (h_imm : IsHolomorphicImmersionAt φ b) (hb : LandsIn (φ b) W)
    (hb_f : LandsIn (φ b) (specMap (algebraMap Γ(X, W) (Away f)) ≫ hW.fromSpec).opensRange)
    (h_spec : ∀ᶠ w : Fin d → ℂ in nhds b, φ b (closedPoint ℂ) ⤳ φ w (closedPoint ℂ))
    {Q : MvPolynomial (Fin d) R}
    (hQ : PointFn.ofSection (algebraMap (MvPolynomial (Fin d) R) Γ(X, W) Q) (of ℂ) (φ b) = 0) :
    Q = 0 := by
  have φ_hol : HolomorphicAt φ b := h_imm.1
  have h_near : ∀ᶠ w : Fin d → ℂ in nhds b, LandsIn (φ w) W :=
    (φ_hol (isRegularOn_ofSection 0) hb).1
  have Z_an : AnalyticAt ℂ (fun (w : Fin d → ℂ) i ↦ PointFn.ofSection (z i) (of ℂ) (φ w)) b :=
    .pi fun i ↦ (φ_hol (isRegularOn_ofSection (z i)) hb).2
  refine eq_zero_of_eventually_ofSection_eq_zero hW h_imm hb hb_f hu Z_an
    (fun P ↦ by simpa only [hz] using ofSection_eval₂Hom_eventuallyEq hW hρ hs h_near z P) ?_
  filter_upwards [h_near, h_spec] with w hw hspec
  exact ofSection_eq_zero_of_specializes hb hw hspec hQ

/-- Let `j : Spec B ⟶ X` be an open immersion over `Spec R` and `g : B` such that `B[1/g]` is
standard smooth of relative dimension `d` over `R`. If `β : B → V` maps `g` to a unit, then the
point given by `β` lands in an open set of `X` that is smooth of relative dimension `d` over
`Spec R`. -/
lemma New.Variety.exists_smooth_open_of_standardSmooth_away {d : ℕ} {X : Scheme}
    {R B V : CommRingCat} [Algebra R B] (s : X ⟶ Spec R) (j : Spec B ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ s = specMap (algebraMap R B)) (g : B)
    (h_smooth : Algebra.IsStandardSmoothOfRelativeDimension d R (Away g)) (β : B ⟶ V)
    (hβ : IsUnit (β.hom g)) :
    ∃ U : X.Opens, LandsIn (Spec.map β ≫ j) U ∧ SmoothOfRelativeDimension d (U.ι ≫ s) := by
  let c : Spec (of (Away g)) ⟶ X := specMap (algebraMap B (Away g)) ≫ j
  have c_smooth : SmoothOfRelativeDimension d (c ≫ s) := by
    simp only [c, Category.assoc, hj, ← Spec.map_comp]
    exact Spec_iff.2 (locally_of isStandardSmoothOfRelativeDimension_respectsIso _
      ((isStandardSmoothOfRelativeDimension_algebraMap d).2 h_smooth))
  refine ⟨c.opensRange, landsIn_opensRange.2 ⟨ofHom (awayLift β.hom g hβ), ?_⟩, ?_⟩
  · -- `-Spec.map_comp` keeps the composites combined, so that they are compared as ring maps
    simp [c, ← map_comp_assoc, -Spec.map_comp, cancel_mono, map_inj, ConcreteCategory.hom_ext_iff]
  · rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    exact comp_of_isOpenImmersion _ _ _ c_smooth

/-- Let `s : X ⟶ Spec R` be locally of finite type, `R` a normal domain, `φ` a family of complex
points of `X` and `arc` a point with values in a valuation subring `V` of `ℂ`. Assume:
(a) `arc` extends `φ w₀`;
(b) all `φ w` lie over one embedding `emb : R → ℂ`;
(c) `φ w₀` specialises to `φ w` for `w` near `w₀`;
(d) `φ` has `d` parameters and is a holomorphic immersion at `w₀`, that is, it is holomorphic
there and constant to first order only in the direction `0`;
(e) `ϑ : V → k` is a local map to a field, so it gives a `k`-point `t` at the closed point of
`arc`;
(f) if `τ` is a deformation of `t` over the square-zero extension `k ⊕ M*`, constant in `Spec R`,
whose pull-back to `k[ε]` along `l : M` is constant only for `l = 0`, then `finrank k M ≤ d`.
Then `s` is smooth of relative dimension `d` on an open set through which `arc` factors. -/
lemma New.Variety.exists_landsIn_smoothOfRelativeDimension {d : ℕ} {X : Scheme} {R : CommRingCat}
    {w₀ : Fin d → ℂ}
    {emb : R ⟶ of ℂ} {k : Type} {φ : (Fin d → ℂ) → (Spec (of ℂ) ⟶ X)} {V : ValuationSubring ℂ}
    {arc : Spec (of V) ⟶ X} [Field k] {ϑ : V →+* k} [IsLocalHom ϑ] (s : X ⟶ Spec R)
    [LocallyOfFiniteType s] [IsDomain R] [IsIntegrallyClosed R]
    (h_imm : IsHolomorphicImmersionAt φ w₀)
    (h_arc_extends : specMap V.subtype ≫ arc = φ w₀)
    (h_over : ∀ w : Fin d → ℂ, φ w ≫ s = Spec.map emb) (h_emb_inj : Function.Injective emb)
    (h_spec : ∀ᶠ w : Fin d → ℂ in nhds w₀, φ w₀ (closedPoint ℂ) ⤳ φ w (closedPoint ℂ))
    (h_tangent : ∀ (M : ModuleCat k) (τ : Spec (of (TrivSqZeroExt k (Dual k M))) ⟶ X),
      let t := specMap ϑ ≫ arc
      sqZeroReduction k (Dual k M) ≫ τ = t →
      τ ≫ s = specMap (algebraMap k (TrivSqZeroExt k (Dual k M))) ≫ t ≫ s →
      (∀ l : M,
        specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ τ =
          specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t →
        l = 0) →
      Module.finrank k M ≤ d) :
    ∃ U : X.Opens, LandsIn arc U ∧ SmoothOfRelativeDimension d (U.ι ≫ s) := by
  -- In an affine chart `Spec B`, `d` functions `z` give a map to affine `d`-space over `R` that is
  -- unramified at the closed point of the arc. On the family `φ` it is a submersion at `w₀`, hence
  -- it is dominant, hence étale near the arc because `R` is normal.
  obtain ⟨W, hW, arc_W⟩ := exists_isAffineOpen_landsIn arc
  let B : CommRingCat := Γ(X, W)
  -- On the chart, `s` and the arc are given by ring maps `ρ : R ⟶ B` and `α : B ⟶ V`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R ⟶ B, Spec.map ρ = hW.fromSpec ≫ s := map_surjective _
  obtain ⟨α, rfl⟩ : ∃ α : B ⟶ of V, Spec.map α ≫ hW.fromSpec = arc :=
    landsIn_opensRange.1 (by rwa [hW.opensRange_fromSpec])
  have finite_type : ρ.hom.FiniteType := by
    rw [← Spec_iff (P := @LocallyOfFiniteType), hρ]
    infer_instance
  algebraize [ρ.hom, ϑ.comp α.hom]
  -- The cotangent space at the closed point has dimension at most `d`.
  have t_eq : specMap (algebraMap B k) ≫ hW.fromSpec = specMap ϑ ≫ Spec.map α ≫ hW.fromSpec := by
    rw [← Spec.map_comp_assoc]
    rfl
  have cotangent_le : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d := finrank_cotangent_le s hW.fromSpec
    hρ.symm (by simpa only [reassoc_of% t_eq, t_eq, Category.assoc] using h_tangent)
  -- So `B` is unramified there over `A = R[X₁, …, X_d]`, `X i ↦ z i`, and some `B[1/f]` through
  -- which the arc factors is a quotient of a standard étale `A`-algebra.
  obtain ⟨z, z_span⟩ : ∃ z : Fin d → B, Submodule.span k
      (Set.range fun i : Fin d ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (z i))) = ⊤ :=
    exists_span_differentials cotangent_le
  let A : Type := MvPolynomial (Fin d) R
  let q : MvPolynomial (Fin d) R →ₐ[R] B := aeval z
  algebraize [q.toRingHom]
  have : FiniteType A B := .of_restrictScalars_finiteType R A B
  have unram : IsUnramifiedAt A (PrimeSpectrum.comap (algebraMap B k) ⊥).asIdeal :=
    isUnramifiedAt_of_span_differentials (R := R) MvPolynomial.X
      (by simpa [A, q, algebraMap_toAlgebra] using z_span)
  obtain ⟨f, f_ne_zero, C, π, π_surj⟩ : ∃ f : B, algebraMap B k f ≠ 0 ∧
      ∃ (C : StandardEtalePair A) (π : C.Ring →ₐ[A] Away f), Function.Surjective π :=
    unram.exists_hasStandardEtaleSurjectionOn
  obtain ⟨β, rfl⟩ : ∃ β : of (Away f) ⟶ of V, ofHom (algebraMap B (Away f)) ≫ β = α := by
    -- `f` is nonzero at the closed point and `ϑ` is local, so `α f` is a unit of `V`
    have αf_unit : IsUnit (α.hom f) := .of_map ϑ (α.hom f) (.mk0 _ f_ne_zero)
    exact ⟨ofHom (IsLocalization.Away.lift f αf_unit), hom_ext (lift_comp f αf_unit)⟩
  algebraize [β.hom, β.hom.comp (algebraMap A (Away f))]
  have : FormallyUnramified A (Away f) := .of_surjective π π_surj
  have w₀_W : LandsIn (φ w₀) W := by
    simpa only [h_arc_extends] using arc_W.comp (specMap V.subtype)
  have w₀_f : LandsIn (φ w₀) (specMap (algebraMap B (Away f)) ≫ hW.fromSpec).opensRange :=
    landsIn_opensRange.2 ⟨β ≫ ofHom V.subtype, by simpa using h_arc_extends⟩
  -- `A` embeds in `V`: a `Q` that vanishes at `φ w₀` vanishes at its specialisations `φ w`, so
  -- on the image of the submersion given by the values of the `z i`, so `Q = 0`.
  have A_inj : Function.Injective (algebraMap A V) := by
    refine (injective_iff_map_eq_zero _).2 fun (Q : A) hQ ↦ ?_
    have Q_arc : β.hom (algebraMap B (Away f) (q Q)) = 0 := hQ
    have Q_w₀ : PointFn.ofSection (q Q) (of ℂ) (φ w₀) = 0 := by
      rw [← h_arc_extends, ← map_comp_assoc, ofSection_map_fromSpec]
      simp [Q_arc]
    exact eq_zero_of_ofSection_eq_zero hW (fun _ ↦ rfl) hρ h_over h_emb_inj h_imm w₀_W w₀_f
      h_spec Q_w₀
  -- By normality some `B[1/f][1/g]` is étale over `A`, so smooth of dimension `d` over `R`.
  obtain ⟨g, g_unit, g_smooth⟩ : ∃ g : Away f, IsUnit (algebraMap (Away f) V g) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d R (Away g) :=
    exists_isStandardSmoothOfRelativeDimension_away A_inj C π π_surj
  have chart_over : (specMap (algebraMap B (Away f)) ≫ hW.fromSpec) ≫ s =
      specMap (algebraMap R (Away f)) := by
    rw [Category.assoc, ← hρ, ← Spec.map_comp]
    rfl
  simpa using exists_smooth_open_of_standardSmooth_away s _ chart_over g g_smooth β g_unit

end GrhPort2

-- Lib.Shimura.Deformation.TangentCount
section GrhPort3

/-!
# Counting w-torsion points bounds a space of natural semilinear functions by n − 1

`x` is a `k`-point of a family of abelian schemes with `𝓞 E`-action (`New.ThetaObject`).
`x.groupScheme` is its abelian variety, `x.baseHom : 𝓞 E → k` is the structure map and `w` its
kernel. A morphism `specOver k C ⟶ x.groupScheme` is a `C`-point, and `placeTorsion x C` is the
`𝓞 E`-module of the `C`-points killed by `w`; `placeTorsionMap ψ` carries such points along
`ψ : C → C'`, composing with `specOver.map ψ`. The main result is
`New.Variety.finrank_le_of_placeTorsion`; there `n = Fintype.card D.Index`.

## Relation to the literature

Known; see `Lib.Shimura.Deformation.TangentBound` for sources.
-/

namespace New.Variety

open Algebra Polynomial AlgebraicGeometry CategoryTheory Fintype IsAlgClosed LinearMap minpoly
  specOver Module Submodule RingHom TrivSqZeroExt Ideal Quotient FiniteField IsLocalRing
  CartesianMonoidalCategory

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {k : Type} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

attribute [local instance low] Fintype.ofFinite in
/-- If x ↦ x^i, for a natural number i, is F-linear on an algebraically closed extension k of a
finite field F, then i is a power of |F|. -/
lemma mem_powers_card_of_isLinearMap_pow (F : Type*) {i : ℕ} [Field F] [Finite F] [Algebra F k]
    (h_lin : IsLinearMap F fun a : k ↦ a ^ i) :
    i ∈ Submonoid.powers (Nat.card F) := by
  -- Let `q = card F`. The fixed points of the `F`-linear map `x ↦ x ^ (q * i)` are the `q * i`
  -- roots of a separable polynomial, and a finite `F`-space has a power of `q` elements.
  let P : F[X] := X ^ (Fintype.card F * i) - X
  have h_sep : P.Separable := galois_poly_separable _ _ (ringChar.dvd (by simp))
  -- `x ↦ x ^ i` sends `0` to `0`, so `i ≠ 0`, and `card F > 1`.
  have h_ne : Fintype.card F * i ≠ 0 ∧ Fintype.card F * i ≠ 1 := by
    simpa [one_lt_card.ne'] using h_lin.map_zero
  have h_two : 2 ≤ Fintype.card F * i := (Nat.two_le_iff _).mpr h_ne
  let Φ : k →ₗ[F] k := h_lin.mk' _ ∘ₗ frobeniusAlgHom F k
  -- the fixed points of `Φ` are the roots of `P`
  have h_roots : rootSet P k = (Φ.fixedSubmodule : Set k) := by
    simp [Φ, P, Set.ext_iff, mem_rootSet, h_sep.ne_zero, sub_eq_zero, ← pow_mul]
  let V : Submodule F k := Φ.fixedSubmodule.copy (rootSet P k) h_roots
  let V_fintype : Fintype V := rootSetFintype _ k
  have h_card : Fintype.card F * i = Fintype.card F ^ finrank F V := calc
    _ = P.natDegree := (Polynomial.natDegree_X_pow_sub_X (R := F) h_two).symm
    _ = Fintype.card V := (card_rootSet_eq_natDegree h_sep (splits _)).symm
    _ = _ := card_eq_pow_finrank
  -- The exponent is not `0`, so one factor `q` cancels.
  have h_pos : finrank F V ≠ 0 := fun h_zero ↦ by simp [h_card, h_zero] at h_two
  have h_pow : Fintype.card F * Fintype.card F ^ (finrank F V - 1) = Fintype.card F * i :=
    (mul_pow_sub_one h_pos _).trans h_card.symm
  exact ⟨finrank F V - 1, by simpa using h_pow⟩

/-- Suppose that the kernel of `x.baseHom` contains some `p ≠ 0`. Then `placeTorsion x k` is finite,
and there is a local ring `B` (that of the finite group scheme `placeTorsion x` at the origin) with
a universal point `u`: a homomorphism out of `B` is determined by the image of `u`, and every point
with values in a local ring `C` that reduces to `0` along some `C → k` is such an image. -/
lemma exists_local_universal_point {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) :
    _root_.Finite (placeTorsion x k) ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B),
      (∀ {C : Type} [CommRing C] [Algebra k C],
        Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u) ∧
      ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
          (y : placeTorsion x C),
        placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y := by
  -- With `ker x.baseHom = (p, c)` the points form the kernel of the finite map `κ = (p, c)`.
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_eq_span_pair (mem_ker.mpr hp) hp₀
  let κ : x.groupScheme ⟶ MonoidalCategoryStruct.tensorObj x.groupScheme x.groupScheme :=
    lift (p • 𝟙 x.groupScheme) (c • 𝟙 x.groupScheme)
  have hκ_fin : IsFinite κ.left := by
    -- `κ` followed by the first projection is `p • 𝟙`, which is finite.
    have : IsFinite (κ.left ≫ (fst x.groupScheme x.groupScheme).left) := by
      simpa only [κ, ← Over.comp_left, lift_fst] using
        (x.isIsogeny_smul_id hp₀).toIsFinite
    exact IsFinite.of_comp κ.left (fst x.groupScheme x.groupScheme).left
  have hκ {C : Type} [CommRing C] [Algebra k C] {y : specOver k C ⟶ x.groupScheme} :
      y ∈ placeTorsion x C ↔ y ≫ κ = 0 := by
    simp [κ, placeTorsion, hc, CartesianMonoidalCategory.hom_ext_iff,
      ← torsionBySet_eq_torsionBySet_span]
  -- The kernel of `κ` is a closed subscheme `ι : Spec Γ ⟶ x.groupScheme` with `Γ` finite over `k`.
  obtain ⟨Γ, ι, _, -, _, hι, h_lift⟩ := exists_finite_kernel_ring hκ_fin
  let u₀ : placeTorsion x Γ := ⟨ι, hκ.mpr hι⟩
  -- The points with values in `C` are the algebra maps `Γ → C`.
  have h_bij (C : Type) [CommRing C] [Algebra k C] :
      Function.Bijective fun ψ : Γ →ₐ[k] C ↦ placeTorsionMap ψ u₀ := by
    constructor
    · -- `ι` is a monomorphism and `specOver.map` is injective
      intro ψ₁ ψ₂ h_eq
      have h_val : specOver.map ψ₁ ≫ ι = specOver.map ψ₂ ≫ ι := congrArg Subtype.val h_eq
      exact map_bijective.injective ((Over.mono_of_mono_left ι).right_cancellation _ _ h_val)
    · -- a point killed by `κ` factors through `ι`
      intro y
      obtain ⟨ψ, hψ⟩ := map_bijective.surjective.exists.mp (h_lift _ (hκ.mp y.prop))
      exact ⟨ψ, Subtype.ext hψ⟩
  -- Localize `Γ` at the origin `o`.
  obtain ⟨o, ho : placeTorsionMap o u₀ = 0⟩ := (h_bij k).surjective 0
  let B : Type := Localization.AtPrime (comap o ⊥)
  -- A map out of `B` is determined by its restriction to `Γ`.
  have h_inj_B {C : Type} [CommRing C] [Algebra k C] :
      Function.Injective fun ψ : B →ₐ[k] C ↦
        placeTorsionMap ψ (placeTorsionMap (algHom k Γ B) u₀) := by
    intro ψ₁ ψ₂ h_eq
    have h_comp : placeTorsionMap (ψ₁.comp (algHom k Γ B)) u₀ =
        placeTorsionMap (ψ₂.comp (algHom k Γ B)) u₀ := by simpa using h_eq
    exact Localization.algHom_ext _ ((h_bij _).injective h_comp)
  refine ⟨.of_surjective _ (h_bij k).surjective, B, _, _, inferInstance,
    placeTorsionMap (algHom k Γ B) u₀, fun h_eq ↦ h_inj_B h_eq, fun π y hy ↦ ?_⟩
  obtain ⟨ψ, rfl : placeTorsionMap ψ u₀ = y⟩ := (h_bij _).surjective y
  -- As `π ∘ ψ = o`, the map `ψ` sends elements outside the kernel of `o` to units.
  have hψ : π.comp ψ = o := (h_bij k).injective (by simp [ho, hy])
  have hπ_surj : Function.Surjective π.toRingHom := fun c ↦ ⟨_, π.commutes c⟩
  have h_unit (g : primeCompl (Ideal.comap o ⊥)) : IsUnit (ψ g) := by
    have h_ne : π (ψ g) ≠ 0 := (AlgHom.congr_fun hψ g).trans_ne g.prop
    exact (IsLocalHom.of_surjective π.toRingHom hπ_surj).map_nonunit _ h_ne.isUnit
  refine ⟨IsLocalization.liftAlgHom h_unit, ?_⟩
  rw [← placeTorsionMap_comp]
  congr with g
  exact IsLocalization.lift_eq h_unit g

/-- If a nilpotent `τ` divides every element of the kernel of `z : B → k`, then `τ` generates the
`k`-algebra `B`, and each scaling `τ ↦ a • τ` extends to an endomorphism of `B`. -/
lemma adjoin_eq_top_and_exists_algHom_eq_smul {B : Type*} [CommRing B] [Algebra k B] (z : B →ₐ[k] k)
    {τ : B} {N : ℕ} (hN : τ ^ N = 0) (h_dvd : ∀ b : B, z b = 0 → τ ∣ b) :
    k[τ] = ⊤ ∧ ∀ a : k, ∃ σ : B →ₐ[k] B, σ τ = a • τ := by
  -- Descending induction: write `b = τ * d + z b`.
  have h_desc (m : ℕ) (h_mem : ∀ b : B, τ ^ m * b ∈ k[τ]) : k[τ] = ⊤ := by
    induction m with
    | zero => simpa [SetLike.ext_iff] using h_mem
    | succ m ih =>
      refine ih fun b ↦ ?_
      obtain ⟨d, hd⟩ := h_dvd (b - z b • 1) (by simp)
      rw [eq_add_of_sub_eq hd]
      simp [mul_add, ← mul_assoc, ← pow_succ, add_mem_cancel_left, h_mem, Subalgebra.smul_mem,
        pow_mem]
  have h_top : k[τ] = ⊤ := h_desc N (by simp [hN])
  -- The minimal polynomial of `τ` is a power of `X`, so it also kills `a • τ`.
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow prime_X N).mp (dvd k τ (by simp [hN]))
  have h_minpoly_ne : minpoly k τ ≠ 0 := by simp [hm.eq_zero_iff]
  let pb : PowerBasis k B := PowerBasis.ofAdjoinEqTop (ne_zero_iff.mp h_minpoly_ne) h_top
  have hτ : τ ^ m = 0 := by simpa [dvd_iff] using hm.dvd
  refine ⟨h_top, fun a ↦ ?_⟩
  have h_aeval : aeval (a • τ) (X ^ m : k[X]) = 0 := by simp [_root_.smul_pow, hτ]
  exact ⟨pb.lift (a • τ) (aeval_eq_zero_of_dvd_aeval_eq_zero hm.dvd' h_aeval), pb.lift_gen _ _⟩

omit [IsAlgClosed k] in
/-- In a local `k`-algebra `B` with a `k`-point `z`, every `t ≠ 0` has a linear form `γ` with
`γ (t * b) = z b` for all `b`. -/
lemma exists_dual_mul_eq {B : Type*} [CommRing B] [Algebra k B] [IsLocalRing B] (z : B →ₐ[k] k)
    {t : B} (ht : t ≠ 0) :
    ∃ γ : Dual k B, ∀ b : B, γ (t * b) = z b := by
  -- `z` kills the annihilator of `t`, so it factors through multiplication by `t`.
  have hz_surj : Function.Surjective z.toRingHom := fun c ↦ ⟨algebraMap k B c, z.commutes' c⟩
  have h_ann (a : B) (ha : t * a = 0) : z a = 0 :=
    (ker_eq_maximalIdeal z.toRingHom hz_surj).ge fun ha_unit ↦ ht (ha_unit.mul_left_eq_zero.mp ha)
  -- so `z` lies in the range of the dual of multiplication by `t`
  have h_mem : z.toLinearMap ∈ LinearMap.range (mulLeft k t).dualMap :=
    (mulLeft k t).range_dualMap_eq_dualAnnihilator_ker.ge
      ((mem_dualAnnihilator z.toLinearMap).mpr h_ann)
  obtain ⟨γ, hγ⟩ : ∃ γ : Dual k B, (mulLeft k t).dualMap γ = z.toLinearMap := h_mem
  exact ⟨γ, fun b ↦ DFunLike.congr_fun hγ b⟩

/-- Let `τ ^ N = 0`. If for every factorisation `b = τ ^ i * g` with `τ ^ i ≠ 0` the cofactor `g` is
divisible by `τ`, then `b = 0`. -/
lemma eq_zero_of_dvd_cofactor {B : Type*} [CommRing B] {τ b : B} {N : ℕ} (hN : τ ^ N = 0)
    (h_dvd : ∀ (i : ℕ) (g : B), b = τ ^ i * g → τ ^ i ≠ 0 → τ ∣ g) :
    b = 0 := by
  have h_pow (i : ℕ) : τ ^ i ∣ b := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      by_cases hi : τ ^ i = 0
      · simp [hg, hi]
      · simpa only [hg, pow_succ] using mul_dvd_mul_left _ (h_dvd i g hg hi)
  simpa [hN] using h_pow N

/-- Facts on a `k`-algebra `B` with a point `u` of `placeTorsion x`, a map `s : B → k[ε]` and
an element `τ`, relative to a line `L` of tangent vectors of `x.groupScheme` at `0`: `u` is
universal (as in `exists_local_universal_point`), `s` sends `u` to `L 1`, and `τ` is a nilpotent
local parameter of `B` that `s` sends to a nonzero multiple of `ε`. -/
structure IsLocalParameter (L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)) (N : ℕ)
    {B : Type} [CommRing B] [Algebra k B] (u : placeTorsion x B) (s : B →ₐ[k] TrivSqZeroExt k k)
    (τ : B) : Prop where
  /-- A homomorphism out of `B` is determined by the image of `u`. -/
  injective : ∀ {C : Type} [CommRing C] [Algebra k C],
    Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u
  /-- A point over a local `C` that reduces to `0` along `π : C → k` is an image of `u`. -/
  exists_map_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
    (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y
  /-- `s` sends `u` to the tangent vector `L 1`. -/
  val_eq : (placeTorsionMap s u).val = L 1
  /-- Scaling `ε` by `a` then sends `u` to `L a`. -/
  val_map_eq : ∀ a : k,
    (placeTorsionMap (TrivSqZeroExt.map (a • LinearMap.id)) (placeTorsionMap s u)).val = L a
  /-- `s τ` has no constant term. -/
  fst_eq_zero : (s τ).fst = 0
  /-- `s τ` has a nonzero `ε`-term. -/
  snd_ne_zero : (s τ).snd ≠ 0
  /-- `τ` is nilpotent of order at most `N`. -/
  pow_eq_zero : τ ^ N = 0
  /-- `τ` divides every element of `B` that `s` sends to a multiple of `ε`. -/
  dvd_of_fst_eq_zero : ∀ b : B, (s b).fst = 0 → τ ∣ b
  /-- Every tangent vector `L a` is the image under `s` of a point over `B`. -/
  exists_lift : ∀ a : k, ∃ y : placeTorsion x B, (placeTorsionMap s y).val = L a

/-- Let `ker x.baseHom` contain `p ≠ 0`, and let `L` be a line of tangent vectors of `x.groupScheme`
at `0` (`L 1 ≠ 0`, each `L m` reduces to `0`) on which `𝓞 E` acts through `x.baseHom`, scaled by
the maps `ε ↦ m ε`. Let `ν` map a type `T` to the `k`-points of `placeTorsion x` such that every
point `z` over a local `k`-algebra with a `k`-point `π` has a parameter `t` with `π t = 0` and
`t ^ N = 0`, `N` the size of the fibre of `ν` over the reduction of `z`, and with `z` zero
modulo `t` when its reduction is `0` (`h_param`). Then some local `k`-algebra `B`, point `u`, map
`s : B → k[ε]` and element `τ` satisfy `IsLocalParameter` for `L` and the fibre of `ν` over `0`. -/
lemma exists_isLocalParameter {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)} (hL_ne : L 1 ≠ 0)
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    (hL_map : ∀ m : k,
      specOver.map (AlgHom.restrictScalars k (TrivSqZeroExt.map (m • LinearMap.id))) ≫ L 1 = L m)
    {T : Type} (ν : T → placeTorsion x k)
    (h_param : ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
      (π : B →ₐ[k] k), ∃ t : B, π t = 0 ∧ t ^ Nat.card {t' : T // ν t' = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B)
      (s : B →ₐ[k] TrivSqZeroExt k k) (τ : B),
      IsLocalParameter L (Nat.card {t' : T // ν t' = 0}) u s τ := by
  obtain ⟨-, B, _, _, _, u, h_inj, h_fac⟩ := exists_local_universal_point hp hp₀
  -- The tangent vector `L 1` is given by `s : B → k[ε]`, and `z` is the origin.
  have hL_mem : L 1 ∈ placeTorsion x (TrivSqZeroExt k k) := by simp +contextual [hL_smul]
  obtain ⟨s, hs⟩ : ∃ s : B →ₐ[k] TrivSqZeroExt k k, (placeTorsionMap s u).val = L 1 :=
    (h_fac _ ⟨L 1, hL_mem⟩ (Subtype.ext (hL_fst 1))).imp fun _ ↦ congrArg Subtype.val
  have hs_map (a : k) :
      (placeTorsionMap (TrivSqZeroExt.map (a • .id)) (placeTorsionMap s u)).val = L a := by
    rw [← hL_map a, ← hs]; rfl
  let z : B →ₐ[k] k := (fstHom k k k).comp s
  have h_fst_u : specOver.map (fstHom k k k) ≫ (placeTorsionMap s u).val = 0 := by rw [hs, hL_fst]
  have hz : placeTorsionMap z u = 0 := (placeTorsionMap_comp ..).trans (Subtype.ext h_fst_u)
  -- `τ` vanishes at the origin, `u ≡ 0` modulo `τ`, and `τ ^ N = 0` where `N` is the size of the
  -- fibre of `ν` over `0`.
  obtain ⟨τ, hτ_fst : (s τ).fst = 0, hN, hτ_zero⟩ := h_param B u z
  rw [hz] at hN
  replace hτ_zero : ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
      G τ = 0 → placeTorsionMap G u = 0 := hτ_zero hz
  -- Modulo `τ` the universal point is `0`, so `τ` generates the maximal ideal.
  have h_dvd (b : B) (hb : (s b).fst = 0) : τ ∣ b := by
    have h_pts : placeTorsionMap (mkₐ k (.span {τ})) u =
        placeTorsionMap ((ofId k (B ⧸ Ideal.span {τ})).comp z) u := by
      simp [hz, hτ_zero]
    have h_eq : mkₐ k (.span {τ}) = .comp (ofId k (B ⧸ Ideal.span {τ})) z := h_inj h_pts
    simpa [z, hb, eq_zero_iff_dvd] using AlgHom.congr_fun h_eq b
  obtain ⟨h_top, h_scale⟩ := adjoin_eq_top_and_exists_algHom_eq_smul z hN h_dvd
  have hτ_snd : (s τ).snd ≠ 0 := fun h_snd ↦
    -- otherwise `s τ = 0`, so `s` kills `u` and `L 1 = 0`
    hL_ne (by simp [← hs, hτ_zero _ s (ext hτ_fst h_snd)])
  -- Scaling `τ` lifts every tangent vector `L a` to a point over `B`.
  have h_lift (a : k) : ∃ y : placeTorsion x B, (placeTorsionMap s y).val = L a := by
    obtain ⟨σ, hσ⟩ := h_scale a
    have h_gen : ∀ b ∈ ({τ} : Set B), s.comp σ b = (TrivSqZeroExt.map (a • .id)).comp s b := by
      simp [TrivSqZeroExt.ext_iff, hσ, hτ_fst]
    have h_eq : s.comp σ = (TrivSqZeroExt.map (a • .id)).comp s :=
      AlgHom.ext_of_adjoin_eq_top h_top h_gen
    refine ⟨placeTorsionMap σ u, ?_⟩
    rw [← placeTorsionMap_comp, h_eq, placeTorsionMap_comp, hs_map]
  exact ⟨B, inferInstance, inferInstance, inferInstance, u, s, τ,
    { injective := fun h_eq ↦ h_inj h_eq, exists_map_eq := h_fac, val_eq := hs,
      val_map_eq := hs_map, fst_eq_zero := hτ_fst, snd_ne_zero := hτ_snd, pow_eq_zero := hN,
      dvd_of_fst_eq_zero := h_dvd, exists_lift := h_lift }⟩

/-- Let `u`, `s`, `τ` satisfy `IsLocalParameter` for the tangent line `L`, and let `f` be natural
in `C` (`hf`). On a point `y` over `B` that `s` sends to the tangent vector `L a`, the coefficient
of `τ ^ i` is multiplied by `a ^ i`: if `f B u l = τ ^ i * g`, `γ` reads the coefficient of
`τ ^ i` (`hγ`) and `(s g).fst ≠ 0`, then `a ^ i = γ (f B y l) / (s g).fst`. -/
lemma pow_eq_div_of_isLocalParameter {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ) {i : ℕ}
    {γ : Dual k B} (hγ : ∀ b : B, γ (τ ^ i * b) = (s b).fst)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    {l : W} {g : B} (h_factor : f B u l = τ ^ i * g) (hg : (s g).fst ≠ 0) {y : placeTorsion x B}
    {a : k} (hy : (placeTorsionMap s y).val = L a) :
    a ^ i = γ (f B y l) / (s g).fst := by
  let z : B →ₐ[k] k := (fstHom k k k).comp s
  have hy_fst : specOver.map (fstHom k k k) ≫ (placeTorsionMap s y).val = 0 := by rw [hy, hL_fst]
  obtain ⟨ψ, rfl⟩ := hT.exists_map_eq z y ((placeTorsionMap_comp ..).trans (Subtype.ext hy_fst))
  -- `ψ` scales `ε` by `a`.
  have h_comp : s.comp ψ = (TrivSqZeroExt.map (a • .id)).comp s := by
    simpa only [← placeTorsionMap_comp, ← hT.val_map_eq, SetLike.coe_eq_coe, hT.injective.eq_iff]
      using hy
  have hψ (b : B) : s (ψ b) = TrivSqZeroExt.map (a • .id) (s b) := AlgHom.congr_fun h_comp b
  obtain ⟨b, hb⟩ : τ ∣ ψ τ := hT.dvd_of_fst_eq_zero _ (by simp [hψ, hT.fst_eq_zero])
  have hb_fst : (s b).fst = a := by
    simpa [hb, hT.fst_eq_zero, hT.snd_ne_zero, mul_comm] using congrArg TrivSqZeroExt.snd (hψ τ)
  -- `ψ` sends `τ ^ i * g` to `τ ^ i * (b ^ i * ψ g)`, whose coefficient of `τ ^ i` is
  -- `a ^ i * (s g).fst`.
  have h_apply : f B (placeTorsionMap ψ u) l = τ ^ i * (b ^ i * ψ g) := by
    rw [hf, h_factor, map_mul, map_pow, hb, mul_pow, mul_assoc]
  rw [h_apply, hγ, eq_div_iff hg]
  simp [hψ, hb_fst]

/-- Let `u` be a point over the local `k`-algebra `B` through which every point that reduces to `0`
factors (`h_fac`), and let `f` be natural in `C` (`hf`). If `f B u l = 0` and `l` gives `0` at every
`k`-point, then `l` gives `0` at every point over a finite local `k`-algebra `C`: such a point is a
constant point plus one that factors through `u`. -/
lemma apply_eq_zero_of_apply_universal_eq_zero {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B]
    {u : placeTorsion x B}
    (h_fac : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
      (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    {l : W} (h_zero : f B u l = 0) (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
    (y : placeTorsion x C) :
    f C y l = 0 := by
  let π : C →ₐ[k] k := lift.comp (mkₐ k (maximalIdeal C))
  have h_red : placeTorsionMap π (y - placeTorsionMap (ofId k C) (placeTorsionMap π y)) = 0 := by
    -- `↓`: after `map_sub` splits the difference, simp must form `π ∘ ofId` before the inner
    -- `ofId ∘ π`.
    simp [↓map_sub, ↓← placeTorsionMap_comp]
  obtain ⟨ψ, hψ⟩ := h_fac π _ h_red
  -- `y` is the image of `u` plus a constant point, and `l` gives `0` at both.
  have h_split : f C y l = f C (placeTorsionMap ψ u) l +
      f C (placeTorsionMap (ofId k C) (placeTorsionMap π y)) l := by
    rw [hψ, map_sub, LinearMap.sub_apply, sub_add_cancel]
  have h_const_π : π (f C y l) = 0 := by rw [← hf π y l, h_const]
  rw [h_split]
  simp [hf, h_zero, h_const_π]

/-- The main step of `finrank_le_of_placeTorsion`. Let `u`, `s`, `τ` satisfy `IsLocalParameter`
for the tangent line `L`, let `γ i` read the coefficient of `τ ^ i` (`hγ`), and let `f` be as in
`finrank_le_of_placeTorsion`. If `l` gives `0` at every `k`-point and the coefficient of
`τ ^ q ^ j` in `f B u l` is `0` for every `j > 0` with `τ ^ q ^ j ≠ 0`, with `q` the norm of
`w = ker x.baseHom`, then `l = 0`: a lowest term of `f B u l` would have degree `q ^ j` with
`j > 0`. -/
lemma eq_zero_of_isLocalParameter (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ)
    {γ : ℕ → Dual k B} (hγ : ∀ i : ℕ, τ ^ i ≠ 0 → ∀ b : B, γ i (τ ^ i * b) = (s b).fst)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0)
    {l : W} (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (h_coeff_zero : ∀ j : ℕ, 0 < j →
      τ ^ Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j ≠ 0 →
      γ (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j) (f B u l) = 0) :
    l = 0 := by
  -- `pt a` lifts the tangent vector `L a` to `B`.
  choose pt h_pt using hT.exists_lift
  let F : Type := NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom
  have h_max : (ker x.baseHom).IsMaximal := (ker_isPrime x.baseHom).isMaximal h_ker
  let F_field : Field F := Quotient.field _
  algebraize [x.baseHom.kerLift]
  set q : ℕ := Nat.card F
  -- The key step: `f B u l` has no lowest term `τ ^ i * g` with `g` a unit.
  have h_lowest (i : ℕ) (g : B) (h_factor : f B u l = τ ^ i * g) (hi : τ ^ i ≠ 0) :
      (s g).fst = 0 := by
    by_contra hg
    -- On a lift of `L a` the coefficient of `τ ^ i` is multiplied by `a ^ i`.
    have h_pow_eq_div (y : placeTorsion x B) (a : k) (hy : (placeTorsionMap s y).val = L a) :
        a ^ i = γ i (f B y l) / (s g).fst :=
      pow_eq_div_of_isLocalParameter hL_fst hT (hγ i hi) f hf h_factor hg hy
    -- `f` vanishes on tangent vectors, which excludes a linear term.
    have hi_ne : i ≠ 1 := by
      rintro rfl
      have h_zero : f (TrivSqZeroExt k k) (placeTorsionMap s u) = 0 :=
        hf_tangent _ (by rw [hT.val_eq, hL_fst])
      simpa [h_zero, h_factor, hT.fst_eq_zero, hT.snd_ne_zero, hg] using
        congrArg TrivSqZeroExt.snd (hf s u l)
    -- Semilinearity of `f` makes `a ↦ a ^ i` linear over `F`, so `i` is a power of `q`.
    have h_lin : IsLinearMap F fun a : k ↦ a ^ i := by
      refine ⟨fun a b ↦ ?_, Quot.ind fun a b ↦ ?_⟩
      · rw [h_pow_eq_div (pt a + pt b) (a + b) (by simp [h_pt])]
        simp [h_pow_eq_div _ _ (h_pt _), add_div]
      · -- the scalar `a` of `F` acts on `k` through `x.baseHom`
        show (x.baseHom a * b) ^ i = x.baseHom a * b ^ i
        rw [h_pow_eq_div (a • pt b) (x.baseHom a * b) (by simp [h_pt, hL_smul]),
          h_pow_eq_div _ _ (h_pt b)]
        simp [mul_div_assoc, smul_eq_mul]
    obtain ⟨j, rfl⟩ : i ∈ Submonoid.powers q := mem_powers_card_of_isLinearMap_pow F h_lin
    have hj : 0 < j := j.pos_of_ne_zero fun hj_zero ↦ hi_ne (by simp [hj_zero])
    exact hg (by rw [← hγ _ hi, ← h_factor, h_coeff_zero j hj hi])
  -- As `τ` is nilpotent and generates the maximal ideal, `f B u l` vanishes.
  have h_zero : f B u l = 0 :=
    eq_zero_of_dvd_cofactor hT.pow_eq_zero fun i g hg hi ↦
      hT.dvd_of_fst_eq_zero g (h_lowest i g hg hi)
  -- A point over a finite local `C` is a constant point plus one that factors through `u`.
  exact h_sep l (apply_eq_zero_of_apply_universal_eq_zero hT.exists_map_eq f hf h_zero h_const)

/-- Let `x` over `k` be the reduction, at a good place `w = ker x.baseHom` (which gives some `p ≠ 0`
in `w` and a tangent line at `0` on which `𝓞 E` acts through `x.baseHom`), of an object `y` over a
valuation subring of `ℂ` with a full structure. Let `f` attach to each `l ∈ W` a function
`y ↦ f C y l` from the `w`-torsion points over a local `k`-algebra `C` to `C`, semilinear in `y`
along `x.baseHom` and linear in `l`, such that (a) `f` is natural in `C`; (b) `f` vanishes on the
points over `k[ε]` that reduce to `0`; (c) only `l = 0` gives zero on all finite local `C`. Then
`dim W ≤ n - 1`, where `n = Fintype.card D.Index` is the number of indices of the PEL datum `D`. -/
lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (RingHom.ker x.baseHom)) {V : ValuationSubring ℂ}
    {φ : V →+* k} {y : ThetaObject Y (Spec (CommRingCat.of V))}
    (hy : x.IsPullbackAlong (specMap φ) y) (h_full : y.FullLevelStructure) {W : Type*}
    [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0) :
    Module.finrank k W ≤ Fintype.card D.Index - 1 := by
  -- The local ring `B` of `placeTorsion x` at the origin is `k[τ]` with `τ` nilpotent. The lowest
  -- term of `f B u l`, if any, has degree a power `q ^ j` of the norm `q` of `w = ker x.baseHom`,
  -- with `0 < j < n - dim (placeTorsion x k)`, where `n = card D.Index`. These coefficients and the
  -- values on `k`-points determine `l`, which bounds the dimension of `W`.
  obtain ⟨-, ⟨h_ker, p, hp, hp₀, -⟩, _, hβ, -⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  -- `ν` reduces `w`-torsion sections to `k`-points. For a `w`-torsion point over a local `B` with a
  -- `k`-point, `h_card` gives a local parameter `τ` whose nilpotency is bounded by a fibre of `ν`.
  obtain ⟨ν, -, h_card⟩ := exists_param_pow_card_eq_zero hw h_full hy
  -- `L` is a line of tangent vectors at `0` on which `𝓞 E` acts through `x.baseHom`.
  obtain ⟨L, hL_ne, hL_fst, hL_smul, hL_map, -⟩ := exists_isLieLine x rfl hβ
  obtain ⟨h_finite, -⟩ := exists_local_universal_point hp hp₀
  obtain ⟨B, _, _, _, u, s, τ, hT⟩ :=
    exists_isLocalParameter hp hp₀ hL_ne hL_fst hL_smul hL_map ν h_card
  -- For `τ ^ i ≠ 0` the functional `γ i` reads the coefficient of `τ ^ i` in a multiple of `τ ^ i`.
  have h_coeff (i : ℕ) (hi : τ ^ i ≠ 0) : ∃ γ : Dual k B, ∀ b : B, γ (τ ^ i * b) = (s b).fst :=
    exists_dual_mul_eq ((fstHom k k k).comp s) hi
  choose! γ hγ using h_coeff
  -- `F` is the residue field at `w`, with `q` elements.
  let F : Type := NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom
  have h_max : (ker x.baseHom).IsMaximal := (ker_isPrime x.baseHom).isMaximal h_ker
  let F_field : Field F := Quotient.field _
  algebraize [x.baseHom.kerLift]
  set q : ℕ := Nat.card F
  -- The `q ^ n` torsion sections map onto the `k`-points, so `q ^ (n - dim)` pass through `0`.
  have hν : Function.Surjective ν := by
    intro z
    -- `h_card` gives `t ^ N = 0` in `k`, so `N ≠ 0`: the fibre of `ν` over `z` is not empty.
    obtain ⟨t, -, ht, -⟩ := h_card k z (AlgHom.id k k)
    obtain ⟨-, h_card_ne⟩ := pow_eq_zero_iff'.mp ht
    obtain ⟨h_nonempty, -⟩ := Nat.card_ne_zero.mp h_card_ne
    simpa [placeTorsionMap] using h_nonempty
  have h_count : q ^ card D.Index = Nat.card ν.ker * q ^ finrank F (placeTorsion x k) := by
    have h_index : ν.ker.index = Nat.card (placeTorsion x k) := by
      rw [AddSubgroup.index_ker, ν.range_eq_top.mpr hν, AddSubgroup.card_top]
    rw [← natCard_eq_pow_finrank (K := F) (V := placeTorsion x k), ← h_index, ν.ker.card_mul_index]
    have hq : (ker x.baseHom).absNorm = q := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [← hq]
    exact (card_torsionBySet_adelicTorsion (n := D.Index) h_ker).symm
  have h_lt {i : ℕ} (hi : τ ^ q ^ i ≠ 0) : i < card D.Index - finrank F (placeTorsion x k) := by
    have h_lt_card : q ^ i < Nat.card ν.ker := by
      simpa using (fun h_le ↦ pow_eq_zero_of_le h_le hT.pow_eq_zero).mt hi
    rw [lt_tsub_iff_right, ← pow_lt_pow_iff_right₀ (Finite.one_lt_card (α := F)), pow_add, h_count]
    exact Nat.mul_lt_mul_of_pos_right h_lt_card (pow_pos Nat.card_pos _)
  have h_pos : 0 < card D.Index - finrank F (placeTorsion x k) :=
    h_lt fun h_zero ↦ hT.snd_ne_zero (by rw [pow_zero, pow_one] at h_zero; simp [h_zero])
  -- `Φ l` lists the values of `l` on `k`-points and the coefficients of the `τ ^ q ^ j`, `j > 0`.
  let Φ : W →ₗ[k] (placeTorsion x k →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k) :=
    -- the `F`-linear map `z ↦ f k z`; semilinearity along `x.baseHom` is linearity over `F`
    (⟨(f k).toAddHom, Quot.ind fun a z ↦ (f k).map_smul' a z⟩ :
      placeTorsion x k →ₗ[F] W →ₗ[k] k).flip.prod
      (.pi fun j : Set.Ioi (Fin.mk 0 h_pos) ↦ γ (q ^ (j.val : ℕ)) ∘ₗ f B u)
  -- The target has dimension `d + (n - d - 1)`, with `d` the dimension of `placeTorsion x k`.
  have h_dim : finrank k ((placeTorsion x k →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k)) ≤
      card D.Index - 1 := calc
    _ = finrank F (placeTorsion x k) + (card D.Index - finrank F (placeTorsion x k) - 1) := by
      simp [finrank_linearMap]
    _ ≤ _ := by omega
  refine (Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).mpr fun l hl ↦ ?_)).trans
    h_dim
  -- `Φ l = 0`: `l` gives `0` at every `k`-point, and the coefficients of the `τ ^ q ^ j` vanish.
  have h_const (y : placeTorsion x k) : f k y l = 0 := LinearMap.congr_fun (congrArg Prod.fst hl) y
  exact eq_zero_of_isLocalParameter h_ker hL_fst hL_smul hT hγ f hf hf_tangent h_sep h_const
    fun j hj hi ↦ congrFun (congrArg Prod.snd hl) ⟨⟨j, h_lt hi⟩, hj⟩

end New.Variety

end GrhPort3

-- Lib.Shimura.Deformation.TangentBound
section GrhPort4

/-!
# Drinfeld lifting over k[ε] and a bound on the tangent space of the moduli scheme

In the first two sections, `x` and `x'` are first-order deformations over `k[ε]` of one object `x₀`
over a field `k`, in a family `New.ThetaFamily` of abelian schemes. In the third section, `x` is a
first-order deformation of `x₀` over `k ⊕ M*`. `New.Variety.sqZeroReduction k k` is
`Spec k ⟶ Spec k[ε]`, and `New.ThetaObject.IsPullbackAlong b x₀ x` exhibits `x₀` as the pull-back of
`x` along `b`. In the second section, `k` is algebraically closed of prime characteristic. There,
`f : x.groupScheme ⟶ x'.groupScheme` is a homomorphism that reduces to multiplication by `a` on
`x₀.groupScheme`. If `a ≠ 0`, a homomorphism `F` that reduces to `c * a` and kills the kernel of `f`
yields a homomorphism out of `x'.groupScheme` that reduces to `c`. These tools give the tangent
bound for deformations without constant directions.

## Main definitions and results

* `New.Variety.AgreeModEps`: points of `x.groupScheme` and `x'.groupScheme` with the same reduction
  modulo `ε`. The points that agree with `0` are those that vanish modulo `ε`.
  `New.Variety.AgreeModEps.ringChar_smul_and_smul_eq_zero` gives elements that kill them.
* `New.Variety.drinfeld_lift`: if `c` kills the points of `x'.groupScheme` that vanish modulo `ε`,
  then multiplication by `c` on `x₀.groupScheme` lifts to a homomorphism
  `x.groupScheme ⟶ x'.groupScheme`.
* `New.Variety.isLinear_and_pairing_eq_of_reduction`: such an `f` is linear, and `a` kills its
  kernel modulo `ε`. The lemma also describes its effect on the pairing.
* `New.Variety.finrank_tangent_le_card_index_sub_one`: under the hypotheses stated in its docstring,
  if a first-order deformation `x` over `k ⊕ M*` of `x₀` has no constant direction in `M`, then
  `finrank k M ≤ Fintype.card D.Index - 1`.

Notions from other files:
* `New.ThetaObject`: An object of the family X over a scheme T: a morphism from T to the base of X.
* `New.ThetaObject.groupScheme`: The group scheme with O_E-action of an object x over S: the
  pull-back of the abelian scheme of the family along x : S → base.
* `New.Pic.pairing`: For c in Pic A and T-points x, y of A, the class ⟨x,
  y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T (`New.Pic.atPoint` is x ↦ x^*c).
* `New.IsGroupBaseChange.pointEquiv`: For an O-compatible base change p : A' → A and an S'-scheme T,
  the O-linear bijection x ↦ p∘x from T-points of A' over S' to T-points of A over S.

## Relation to the literature

Known result: Deformations of the PEL object have at most n - 1 parameters, where n is the size of
the index set `D.Index`. Only the upper bound for first-order deformations is proved here, at every
good place, working on the finite group scheme of w-torsion with Drinfeld's lifting lemma and
without p-divisible groups or crystals. Source: N. Katz, Serre–Tate local moduli, LNM 868 (1981), §1
(Drinfeld's lemma); J. Lubin, J. Tate, Formal moduli for one-parameter formal Lie groups, Bull. SMF
94 (1966); M. Harris, R. Taylor, The Geometry and Cohomology of Some Simple Shimura Varieties
(2001), III.4.1.
-/

noncomputable section

namespace New.Variety

/-! ## Drinfeld's lifting lemma for homomorphisms of deformations over k[ε] -/

section DrinfeldLifting

open CategoryTheory AlgebraicGeometry CommRingCat Over Spec Ideal.Quotient Scheme DualNumber
  NumberField ThetaObject Obj IsGroupBaseChange

variable {E k : Type} [Field E] [CMBase E] {D : PEL E} [Field k]
  {Z : Scheme} {σ : Z ⟶ Spec (of (𝓞 E))} {Y : ThetaFamily D Z σ} {x₀ : ThetaObject Y (Spec (of k))}
  {x x' : ThetaObject Y (Spec (of (TrivSqZeroExt k k)))}
  (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
  (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x')

/-- The T-points y of `x.groupScheme` and y' of `x'.groupScheme` agree modulo ε: on every affine
k-scheme Spec B mapping to T through the closed point of `Spec k[ε]`, their restrictions are the
same point of the abelian scheme of the family. The arguments `hq` and `hq'` fix the two
deformations `x` and `x'` of `x₀`; `pointEquiv` sends a point of `x.groupScheme` to the
corresponding point of the abelian scheme of the family. -/
@[local simp]
def AgreeModEps (T : Over (Spec (of (TrivSqZeroExt k k)))) (y : T ⟶ x.groupScheme)
    (y' : T ⟶ x'.groupScheme) : Prop :=
  ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (of k))
      (t : Over.map (sqZeroReduction k k) (Over.mk b) ⟶ T),
    x.isGroupBaseChange.pointEquiv (t ≫ y) =
      homMk (𝟙 (Spec B)) ≫ x'.isGroupBaseChange.pointEquiv (t ≫ y')

/-- `ψ : C ⟶ B`, with `b : Spec B ⟶ Spec k`, is the reduction modulo `ε` of the affine scheme
`s : Spec C ⟶ Spec k[ε]`. Here `preimage s : k[ε] ⟶ C` is the ring map of which `s` is the
spectrum. -/
structure IsReductionModEps {C B : CommRingCat} (s : Spec C ⟶ Spec (of (TrivSqZeroExt k k)))
    (ψ : C ⟶ B) (b : Spec B ⟶ Spec (of k)) : Prop where
  /-- `Spec B` lies over the closed point of `Spec k[ε]`. -/
  comp_eq : Spec.map ψ ≫ s = b ≫ sqZeroReduction k k
  /-- `ψ` is onto, and the product of any two elements of its kernel is zero. -/
  isSqZeroExt : IsSqZeroExt ψ
  /-- The kernel of `ψ` is generated by the image of `ε`. -/
  eq_zero_iff_dvd : ∀ a : C, ψ a = 0 ↔ preimage s ε ∣ a
  /-- Every affine point over the closed point factors through `Spec B`. -/
  exists_factor : ∀ {B' : CommRingCat} {t : Spec B' ⟶ Spec C} {b' : Spec B' ⟶ Spec (of k)},
    t ≫ s = b' ≫ sqZeroReduction k k → ∃ l : Spec B' ⟶ Spec B, l ≫ Spec.map ψ = t

/-- Every affine scheme `s : Spec C ⟶ Spec k[ε]` has a reduction modulo `ε`
(`New.Variety.IsReductionModEps`). -/
lemma exists_isReductionModEps {C : CommRingCat} (s : Spec C ⟶ Spec (of (TrivSqZeroExt k k))) :
    ∃ (B : CommRingCat) (ψ : C ⟶ B) (b : Spec B ⟶ Spec (of k)), IsReductionModEps s ψ b := by
  -- `B` is `C` modulo the image of `ε`, and `π` is the quotient map.
  let π := ofHom (mk (Ideal.span {preimage s ε}))
  have h_sq : IsSqZeroExt π := by
    refine ⟨mk_surjective, ?_⟩
    -- A product of two multiples of `ε` is a multiple of `ε * ε = 0`.
    simp +contextual [π, eq_zero_iff_dvd, dvd_def, mul_mul_mul_comm _ _ (preimage s ε), ← map_mul]
  refine ⟨_, π, map (ofHom (algebraMap k _) ≫ preimage s ≫ π), ?_, h_sq, eq_zero_iff_dvd _,
    fun {B' t b'} h_t ↦ ?_⟩
  · -- Compare the two ring maps out of `k[ε]`.
    apply homEquiv.injective
    aesop
  · -- A point `t` that lies over `sqZeroReduction k k` kills `ε`, so it factors through the
    -- quotient.
    have h_eps : preimage t (preimage s ε) = 0 :=
      calc preimage t (preimage s ε)
          _ = preimage (t ≫ s) ε := by simp
          _ = preimage (b' ≫ sqZeroReduction k k) ε := by rw [h_t]
          _ = 0 := by simp
    rw [← map_preimage t]
    exact le_ker_iff_factors.mp ((Ideal.span_singleton_le_iff_mem _).mpr h_eps)

/-- Let `x` deform `x₀` over `k[ε]` (`hq`) and let y be a T-point of `x.groupScheme` that vanishes
modulo ε. Then y is killed by the characteristic of k. Suppose further that the base homomorphism
`x.baseHom : 𝓞 E →+* k[ε]` factors as some ψ : k → k[ε] after `x₀.baseHom`. Then y is also killed
by (β* − b)·c, for every integer b and every c in 𝓞 E such that β − b and c both map to 0 under
`x₀.baseHom`; here `D.β` is the integer β of `E` that the PEL datum `D` carries. -/
lemma AgreeModEps.ringChar_smul_and_smul_eq_zero (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
    {T : Over (Spec (of (TrivSqZeroExt k k)))}
    {y : T ⟶ x.groupScheme} (h_agree : AgreeModEps hq hq T y 0) :
    ringChar k • y = 0 ∧
    ∀ {ψ : k →+* TrivSqZeroExt k k},
      x.baseHom = RingHom.comp ψ x₀.baseHom →
      ∀ ⦃b : ℤ⦄ ⦃c : 𝓞 E⦄, x₀.baseHom (D.β - b) = 0 → x₀.baseHom c = 0 →
        ((Star.star D.β - b) * c) • y = 0 := by
  -- Vanishing is tested on affine points `τ` of `T`, and on those `y` is infinitesimal for the
  -- reduction modulo `ε`.
  have h_test {y' : T ⟶ x.groupScheme}
      (hy' : ∀ {C B : CommRingCat} (s : Spec C ⟶ Spec (of (TrivSqZeroExt k k))) (ψ : C ⟶ B)
        [IsSqZeroExt ψ] (τ : mk s ⟶ T), IsInfinitesimal ψ (τ ≫ y) → τ ≫ y' = 0) :
      y' = 0 := by
    refine OverMorphism.ext (hom_ext_of_cover .one fun _ A t _ ↦ ?_)
    obtain ⟨B, ψ, b, h_over, h_sq, -⟩ := exists_isReductionModEps (t ≫ T.hom)
    let τ : mk (t ≫ T.hom) ⟶ T := homMk t
    have h_tiny : IsInfinitesimal ψ (τ ≫ y) := by
      simpa [IsInfinitesimal, eq_zero_iff_factors_zero_section] using
        h_agree B b (homMk _ h_over ≫ τ)
    show (τ ≫ y').left = (τ ≫ 0).left
    rw [hy' _ ψ τ h_tiny, AddMonObj.comp_zero]
  constructor
  · refine h_test fun {C B} s ψ _ τ h_tiny ↦ ?_
    -- On a smooth group scheme, an integer that is zero in the ring of an infinitesimal point
    -- kills the point; the characteristic of `k` is such an integer.
    have h_char : ((ringChar k : ℕ) : C) = 0 :=
      natCast_eq_zero_of_over_charP (s ≫ (specOver k _).hom)
    simpa [comp_nsmul] using
      h_tiny.nsmul_eq_zero x.smoothOfRelativeDimension (mkIdTerminal.from _) h_char
  · intro ρ hρ b c hb hc
    refine h_test fun s ψ _ τ h_tiny ↦ ?_
    -- On infinitesimal points the logarithm `ω` of `exists_isTangentLog` turns `c •` into
    -- multiplication by `x.baseHom c = 0`, and the points with `ω = 0` are killed by
    -- `star D.β - b`.
    obtain ⟨ω, hω⟩ := x.exists_isTangentLog (b := b) (by simp [hρ, hb])
    have h_log : ω (c • (τ ≫ y)) = 0 := by simp [(hω h_tiny).map_smul, hρ, hc]
    simpa [mul_smul] using (hω (h_tiny.smul c)).smul_eq_zero_of_eq_zero h_log

/-- Drinfeld's lifting lemma. Let `x`, `x'` deform `x₀` over `k[ε]`, and let `c` in `𝓞 E` kill all
points of `x'.groupScheme` that vanish modulo `ε`. Then some homomorphism
`F : x.groupScheme ⟶ x'.groupScheme` reduces to multiplication by `c`: composed with the inclusion
`hq.schemeMap` of the reduction `x₀.groupScheme` into `x.groupScheme`, it is `c` times the
inclusion `hq'.schemeMap`. Also `y ≫ F = c • y'` whenever `y` and `y'` agree modulo `ε`. -/
lemma drinfeld_lift (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
    (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x') {c : 𝓞 E}
    (hc : ∀ (T : Over (Spec (of (TrivSqZeroExt k k)))) (y : T ⟶ x'.groupScheme),
      AgreeModEps hq' hq' T y 0 → c • y = 0) :
    ∃ F : x.groupScheme ⟶ x'.groupScheme,
      IsAdditive F ∧
      hq.schemeMap ≫ F = c • hq'.schemeMap ∧
      ∀ (T : Over (Spec (of (TrivSqZeroExt k k)))) (y' : T ⟶ x'.groupScheme)
        (y : T ⟶ x.groupScheme),
        AgreeModEps hq' hq T y' y → y ≫ F = c • y' := by
  -- Descend multiplication by `c` along the relation `AgreeModEps`. The relation is additive, `c`
  -- kills the points related to `0`, and it is locally total because points of a smooth scheme lift
  -- along `ε`. Cover `x.groupScheme` by affine opens `j a`, each mapping into an étale chart of the
  -- family.
  have h_chart : ∀ a : Y.total.left, ∃ (V : Y.total.left.Opens)
      (z : Fin (abelianDim E D.Index) → Γ(Y.total.left, V)), a ∈ V ∧ IsEtaleChart Y.total.hom V z :=
    fun a ↦ exists_isEtaleChart a Y.relative_dim
  choose V z hV_mem hV using h_chart
  have h_affine : ∀ a : ((Over.map x).obj x.groupScheme).left, ∃ (C : CommRingCat)
      (j : Spec C ⟶ ((Over.map x).obj x.groupScheme).left), IsOpenImmersion j ∧
        a ∈ Set.range j ∧ Set.range j ⊆ ↑(x.toFamily.left ⁻¹ᵁ V (x.toFamily.left a)) :=
    fun a ↦ exists_affine_mem_range_and_range_subset (x := a)
      (U := x.toFamily.left ⁻¹ᵁ V _) (hV_mem _)
  choose C j hj_open hj_mem hj_sub using h_affine
  have h_local (a : x.groupScheme.left) : ∃ y' : mk (j a ≫ x.groupScheme.hom) ⟶ x'.groupScheme,
      AgreeModEps hq' hq _ y' ((mk (j a ≫ x.groupScheme.hom)).homMk (j a)) := by
    obtain ⟨B, ψ, b, h_sq, hψ, -, h_fac⟩ := exists_isReductionModEps (j a ≫ x.groupScheme.hom)
    -- Reduce `j a` modulo `ε` and lift the result in the chart to a point of the family over `x'`,
    -- with any lifts of its coordinates.
    have hψ_onto : Function.Surjective ψ := hψ.coe_surjective
    have h_base : (map ψ ≫ j a ≫ x.toFamily.left) ≫ Y.total.hom =
        Spec.map ψ ≫ (j a ≫ x.groupScheme.hom) ≫ x' := by
      simp [reassoc_of% h_sq, hq, hq']
    obtain ⟨y, ⟨hy_red, -⟩, -⟩ :=
      hV _ (t := (j a ≫ x.groupScheme.hom) ≫ x') (map ψ ≫ j a ≫ x.toFamily.left) _
        (fun _ _ ↦ hj_sub a ⟨_, rfl⟩) h_base (hψ_onto.comp_left _).choose_spec
    refine ⟨x'.isGroupBaseChange.pointEquiv.symm y, fun _ _ t ↦ ?_⟩
    obtain ⟨l, hl⟩ := h_fac t.w
    ext
    simp [pointEquiv, ← hl, hy_red]
  have h_sub {T : Over (Spec (of (TrivSqZeroExt k k)))} {y₁' : T ⟶ x'.groupScheme}
      {y₁ : T ⟶ x.groupScheme} {y₂' : T ⟶ x'.groupScheme} {y₂ : T ⟶ x.groupScheme}
      (h₁ : AgreeModEps hq' hq T y₁' y₁) (h₂ : AgreeModEps hq' hq T y₂' y₂) :
      AgreeModEps hq' hq T (y₁' - y₂') (y₁ - y₂) := by
    intro B b t
    simp [h₁ B b t, h₂ B b t, AddGrpObj.comp_sub]
  have h_ker {T : Over (Spec (of (TrivSqZeroExt k k)))} (y' : T ⟶ x'.groupScheme)
      (h_agree : AgreeModEps hq' hq T y' 0) : y' ≫ (c • 𝟙 x'.groupScheme) = 0 := by
    simpa [comp_nsmul] using hc T y' (by simpa using h_agree)
  -- `AgreeModEps` is stable under pull-back, and the affine opens `j a` cover `x.groupScheme`.
  have h_nat {T' T : Over (Spec (of (TrivSqZeroExt k k)))} {y' : T ⟶ x'.groupScheme}
      {y : T ⟶ x.groupScheme} (g : T' ⟶ T) (h_agree : AgreeModEps hq' hq T y' y) :
      AgreeModEps hq' hq T' (g ≫ y') (g ≫ y) :=
    fun B b t ↦ h_agree B b (t ≫ g)
  have h_cover : Presieve.ofArrows (fun a ↦ Spec (C a)) j ∈
      Scheme.fpqcPrecoverage x.groupScheme.left :=
    zariskiPrecoverage_le_fpqcPrecoverage _ (by aesop)
  obtain ⟨F, hF_add, hF⟩ := exists_hom_of_rel (c • 𝟙 _) (AgreeModEps hq' hq _) h_nat h_sub h_ker
    (.ofArrows _ j) h_cover fun _ _ ⟨a⟩ ↦ h_local a
  have h_val (T : Over (Spec (of (TrivSqZeroExt k k)))) (y' : T ⟶ x'.groupScheme)
      (y : T ⟶ x.groupScheme) (h_agree : AgreeModEps hq' hq T y' y) : y ≫ F = c • y' := by
    simpa using hF T y' y h_agree
  -- The two inclusions of the reduction `x₀.groupScheme` agree modulo `ε`.
  have h_incl : AgreeModEps hq' hq ((Over.map (sqZeroReduction k k)).obj x₀.groupScheme)
      hq'.schemeMap hq.schemeMap := by
    intro B b t
    ext
    simp [pointEquiv, IsPullbackAlong.comp_toFamily]
  exact ⟨F, hF_add, h_val _ hq'.schemeMap hq.schemeMap h_incl, h_val⟩

end DrinfeldLifting

/-! ## Homomorphisms of deformations that reduce to multiplication by `a` -/

section LiftedIsogenies

open CategoryTheory Over AlgebraicGeometry NumberField Category ThetaObject Obj Spec DualNumber
  IsGroupBaseChange Algebra MorphismProperty IsArtinianRing IsClosedImmersion

variable {E k : Type} [Field E] [CMBase E]
  {D : PEL E} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {Y : ThetaFamily D Z σ}
  {x₀ : ThetaObject Y (Spec (CommRingCat.of k))}
  {x x' : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x}
  {hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x'}
  (f : x.groupScheme ⟶ x'.groupScheme) [IsAdditive f] {a : 𝓞 E}
  (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

/-- The dual numbers `k[ε] = k × k` are a finite `k`-module. -/
instance : Module.Finite k k[ε] := .prod

include hf

/-- Let `f : x.groupScheme ⟶ x'.groupScheme` be a homomorphism of deformations of `x₀.groupScheme`
over `k[ε]`, `k` algebraically closed of prime characteristic, that reduces to multiplication by `a`
(`hf : hq.schemeMap ≫ f = a • hq'.schemeMap`). Then (a) `f` is linear over `𝓞 E`; (b) if `f` kills
`y`, then `a y` agrees with `0` modulo `ε`; (c) if `x` is a pull-back of `x₀`, then
`⟨f y, f z⟩ = ⟨a y, a z⟩` for the pairings (`New.Pic.pairing`) of the Pic classes
`lineBundle.picClass` of the line bundles of `x'` and `x`. -/
lemma isLinear_and_pairing_eq_of_reduction :
    IsLinear f ∧
    (∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ x.groupScheme),
      y ≫ f = 0 → AgreeModEps hq hq T (a • y) 0) ∧
    ∀ {s : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ Spec (CommRingCat.of k)},
      x.IsPullbackAlong s x₀ →
      ∀ ⦃T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))⦄ (y z : T ⟶ x.groupScheme),
      x'.lineBundle.picClass.pairing (y ≫ f) (z ≫ f) =
        x.lineBundle.picClass.pairing (y ≫ (a • 𝟙 x.groupScheme)) (z ≫ (a • 𝟙 x.groupScheme)) := by
  -- On points whose base lies in `ε = 0`, the map `f` is multiplication by `a` on `x₀.groupScheme`.
  have h_red {T : Over (Spec (CommRingCat.of k))}
      (v : (map (sqZeroReduction k k)).obj T ⟶ x.groupScheme) :
      v ≫ f = hq'.isGroupBaseChange.pointEquiv (hq.isGroupBaseChange.pointEquiv.symm (a • v)) ∧
      x'.lineBundle.picClass.atPoint (v ≫ f) = x.lineBundle.picClass.atPoint (a • v) := by
    obtain ⟨w, rfl⟩ := hq.isGroupBaseChange.pointEquiv.surjective v
    rw [← map_smul, LinearEquiv.symm_apply_apply]
    simp [pointEquiv_apply, ← (IsPullbackAlong.isGroupBaseChange _).linear.map_smul, Pic.atPoint,
      ← IsPullbackAlong.lineBundle_eq_pull, hf]
  have h_isog_char : IsIsogeny (ringChar k • 𝟙 x.groupScheme) :=
    mod_cast x.isIsogeny_smul_id (a := ringChar k) NeZero.out
  -- For the pairing, `pairing_eq_of_fpqc_cover` lets us assume that the first point is a multiple
  -- of `ringChar k`, since multiplication by it is a flat cover of `x.groupScheme`.
  refine ⟨⟨fun c ↦ ?_⟩, fun y hy B b t ↦ ?_, fun hs ↦ ?_⟩
  · -- The defect of linearity vanishes modulo `ε`, so `ringChar k` kills it; cancel this isogeny.
    have h_agree : AgreeModEps hq' hq' x.groupScheme ((c • 𝟙 x.groupScheme) ≫ f - c • f) 0 := by
      simp [AgreeModEps, ← assoc, h_red, smul_comm c, AddGrpObj.comp_sub]
    obtain ⟨h_char_kills, -⟩ := h_agree.ringChar_smul_and_smul_eq_zero hq'
    refine (epi_of_epi_left (ringChar k • 𝟙 _)).left_cancellation _ _ (eq_of_sub_eq_zero ?_)
    simpa [← smul_sub, nsmul_comp] using h_char_kills
  · -- `t` lies over `ε = 0`, where `h_red` turns `f` into `a`. `map_smul` is left out: with it
    -- `simp` moves `a` across `pointEquiv` and the fact no longer matches the goal.
    have h_zero : t ≫ y ≫ f = t ≫ 0 := t ≫= hy
    simpa [← assoc, h_red, -map_smul] using h_zero
  · refine pairing_eq_of_fpqc_cover hs.isGroupBaseChange.isPullback (ringChar k • 𝟙 _) f f _ _
      fun T y z ↦ ?_
    -- So we compare the pairings times `ringChar k`. That multiple of a class is its pull-back
    -- along the absolute Frobenius `Fr` of `T`, which factors through `ε = 0`, where `h_red`
    -- applies.
    let X : Over (Spec (CommRingCat.of k)) := Over.mk (T.hom ≫ (specOver k _).hom)
    let Fr :
        (map (sqZeroReduction k k)).obj
          (mk (X.hom ≫ specMap (frobPow (natCast_eq_zero_of_over_charP (𝟙 _)) 1))) ⟶ T :=
      homMk (absFrobenius 1 X) <| by
        rw [absFrobenius_comm 1 X (specOver ..), ← id_comp (absFrobenius ..), comp_absFrobenius]
        -- On `k[ε]` the Frobenius kills `ε`, so it factors through `k`.
        simpa [X] using _ ≫= homEquiv.injective (by aesop (add simp CharP.cast_eq_zero))
    have h_frob {x : ThetaObject Y _} (y : T ⟶ x.groupScheme) :
        ringChar k • x.lineBundle.picClass.atPoint y = x.lineBundle.picClass.atPoint (Fr ≫ y) := by
      have h_lin_sys : x.lineBundle.IsLinearSystem := x.isProjEmbedding.isLinearSystem
      have h_pull : ringChar k ^ 1 • (x.lineBundle.pull y.left).picClass =
          ((x.lineBundle.pull y.left).pull (absFrobenius 1 X)).picClass :=
        picClass_pull_absFrobenius 1 X (h_lin_sys.pull y.left)
      rw [pow_one] at h_pull
      -- Both sides are pull-backs of the line bundle of `x`; they match the lemma up to unfolding.
      exact h_pull
    suffices h_mul : ringChar k • x'.lineBundle.picClass.pairing (y ≫ f) (z ≫ f) =
        ringChar k • x.lineBundle.picClass.pairing (a • y) (a • z) by
      simpa [(ThetaObject.hasClassLaws _).1.pairing_nsmul_left, nsmul_comp, comp_nsmul] using h_mul
    simp [Pic.pairing, smul_sub, h_frob, ← add_comp, ← assoc, (h_red _).right, comp_add]

/-- Let `f : x.groupScheme ⟶ x'.groupScheme` and `F : x.groupScheme ⟶ x₁.groupScheme` be
homomorphisms of deformations of `x₀.groupScheme` over `k[ε]` (`k` algebraically closed of prime
characteristic) that reduce to multiplication by `a ≠ 0` (`hf`) and by `c a`. If `F` kills every
point `y` over a finite local noetherian `k[ε]`-algebra with `f y = 0` and `a² y = 0`, then some
homomorphism `x'.groupScheme ⟶ x₁.groupScheme` reduces to multiplication by `c`. -/
lemma exists_isAdditive_schemeMap_comp_eq_smul (ha : a ≠ 0)
    {x₁ : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    (hq₁ : IsPullbackAlong (sqZeroReduction k k) x₀ x₁) (F : x.groupScheme ⟶ x₁.groupScheme)
    [IsAdditive F] (c : 𝓞 E) (hF : hq.schemeMap ≫ F = (c * a) • hq₁.schemeMap)
    (h_ker :
      ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k[ε] S] [Module.Finite k[ε] S]
          [IsNoetherianRing S] (y : specOver (TrivSqZeroExt k k) S ⟶ x.groupScheme),
        y ≫ f = 0 → a • a • y = 0 →
        y ≫ F = 0) :
    ∃ μ : x'.groupScheme ⟶ x₁.groupScheme,
      IsAdditive μ ∧ hq'.schemeMap ≫ μ = c • hq₁.schemeMap := by
  -- `f` is an isogeny whose kernel is killed by `a ^ 2`, so `F` factors as `f ≫ μ`; then `μ`
  -- reduces to `c` because `f` reduces to `a`.
  obtain ⟨h_lin, h_ker_agree, -⟩ := isLinear_and_pairing_eq_of_reduction f hf
  have h_artinian : IsArtinianRing k[ε] := of_finite k k[ε]
  have h_isog_a : IsIsogeny (a • 𝟙 x₀.groupScheme) := x₀.isIsogeny_smul_id ha
  -- The reductions do not change the underlying spaces, so `f` is quasi-finite and onto as `a` is.
  have h_surj : Surjective hq.schemeMap.left :=
    of_isPullback hq.isGroupBaseChange.isPullback.flip isSqZeroExt_fstHom.surjective_specMap
  have h_surj' : Surjective hq'.schemeMap.left :=
    of_isPullback hq'.isGroupBaseChange.isPullback.flip isSqZeroExt_fstHom.surjective_specMap
  have h_closed' : IsClosedImmersion hq'.schemeMap.left :=
    of_isPullback hq'.isGroupBaseChange.isPullback.flip
      (spec_of_surjective _ isSqZeroExt_fstHom.coe_surjective)
  -- Multiplication by `a` commutes with the inclusion of the reduction.
  have h_sq : (a • 𝟙 x₀.groupScheme).left ≫ hq'.schemeMap.left = hq.schemeMap.left ≫ f.left := by
    simpa [← hf] using
      congr_arg CommaMorphism.left (hq'.isGroupBaseChange.linear.map_smul a (𝟙 x₀.groupScheme))
  have h_quasi : LocallyQuasiFinite f.left := by
    refine .of_finite_preimage_singleton _ fun z ↦ ?_
    have h_fin := ((a • 𝟙 x₀.groupScheme).left ≫ hq'.schemeMap.left).finite_preimage_singleton z
    rw [h_sq] at h_fin
    exact .of_preimage h_fin h_surj.surj
  have h_surj_comp : Surjective (hq.schemeMap.left ≫ f.left) := by
    rw [← h_sq]
    infer_instance
  have h_isog : IsIsogeny f := isIsogeny_of_locallyQuasiFinite f h_quasi
    (.of_comp hq.schemeMap.left _)
  -- The kernel of `f` is killed by `a ^ 2`.
  have h_kill {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ x.groupScheme)
      (hy : y ≫ f = 0) : a • a • y = 0 := by
    -- The kernel of `f` is `Spec S`. On it, multiplication by `a` is a ring map `γ`, the zero
    -- section is `o`, and `γ ≡ o` modulo `ε` by `h_ker_agree`.
    obtain ⟨S, ι, -, -, hι_closed, hι, h_univ⟩ := exists_finite_kernel_ring h_isog.toIsFinite
    obtain ⟨z, rfl⟩ := h_univ y hy
    obtain ⟨γ, hγ⟩ : ∃ γ : S →ₐ[k[ε]] S, specOver.map γ ≫ ι = a • ι :=
      specOver.map_bijective.surjective.exists.mp (h_univ (a • ι) (by simp [hι]))
    obtain ⟨o, ho⟩ : ∃ o : S →ₐ[k[ε]] k[ε], specOver.map o ≫ ι = 0 :=
      specOver.map_bijective.surjective.exists.mp (h_univ 0 (by simp))
    -- `ψ` is the quotient map of `S` modulo `ε`, and `u` the closed immersion it defines.
    obtain ⟨B, ψ, b, hψ, -, hψ_ker, -⟩ := exists_isReductionModEps (specOver k[ε] S).hom
    let u : (map (sqZeroReduction k k)).obj (mk b) ⟶ specOver _ S := homMk _ hψ
    have hu : u ≫ specOver.map γ = u ≫ specOver.map (.comp (ofId ..) o) :=
      (mono_of_mono_left ι).right_cancellation _ _ <| by
        -- `map_smul` is left out: with it `simp` moves `a` out of `pointEquiv`, off the goal.
        simpa [← specOver.map_comp_assoc, -map_smul, hγ, ho] using h_ker_agree ι hι _ _ u
    have h_split (s : S) :
        ∃ d : S, γ s = preimage (specOver k[ε] S).hom ε * d + ofId _ S (o s) := by
      have h_eq : preimage (u ≫ specOver.map γ).left s =
          preimage (u ≫ specOver.map ((ofId _ S).comp o)).left s := by rw [hu]
      have h_dvd : preimage (specOver k[ε] S).hom ε ∣ γ s - ofId _ S (o s) :=
        (hψ_ker _).mp (by simpa [specOver.map, u, sub_eq_zero] using h_eq)
      exact Exists.imp (fun _ ↦ eq_add_of_sub_eq) h_dvd
    choose d hd using h_split
    -- With `γ s = ε * d s + o s` and `ε * ε = 0`, both sides below are `ε * o (d s) + o s`.
    -- On points: applying `a` twice factors through the zero section, so `a • a • ι = 0`.
    have hγγ : γ.comp γ = .comp (.comp (ofId ..) o) γ := by
      ext s
      simp [hd s, hd (d s), ← smul_def, smul_smul]
    have h_comp : z ≫ specOver.map (γ.comp γ) ≫ ι =
        z ≫ specOver.map (((ofId _ S).comp o).comp γ) ≫ ι := by rw [hγγ]
    simpa [← specOver.map_comp_assoc, hγ, ho] using h_comp
  -- Hence `F` kills the kernel of the isogeny `f`, and `F = f ≫ μ`.
  obtain ⟨μ, hμ_add, hμ⟩ := exists_isAdditive_comp_eq_of_isIsogeny f F
    fun S _ _ _ _ _ y hy ↦ h_ker S y hy (h_kill y hy)
  refine ⟨μ, hμ_add, ?_⟩
  -- Modulo `ε` this is the claim multiplied by `a`; cancel the isogeny `a` of `x₀.groupScheme`.
  have h_epi : Epi (a • 𝟙 x₀.groupScheme) := epi_of_epi_left _
  simp [← cancel_epi ((map (sqZeroReduction k k)).map (a • 𝟙 x₀.groupScheme)), ← assoc,
    (IsPullbackAlong.isGroupBaseChange _).linear.map_smul, smul_smul, ← hF, ← hμ, hf]

end LiftedIsogenies

end New.Variety

/-!
## The tangent bound for deformations with no constant direction

An object `x` has the abelian scheme `x.groupScheme` and the ring map `x.baseHom` from `𝓞 E`.

Idea: lift the `𝔭`-torsion points of `x₀.groupScheme` (`𝔭 = ker x₀.baseHom`) with values in a local
`k`-algebra `C` to points of `x.groupScheme` over `C ⊕ Hom(M, C)`, multiply by an element of `𝔭` and
take logarithms. These maps bound the dimension, and a direction that they all kill is constant.
-/

namespace New.Variety.TangentBound

open CategoryTheory AlgebraicGeometry TrivSqZeroExt ThetaObject Obj IsGroupBaseChange CommRingCat
  DualNumber Module Dual Spec Over OverMorphism RingHom Algebra

variable {E k M : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z : Scheme}
  {σ : Z ⟶ Spec (of (NumberField.RingOfIntegers E))} [AddCommGroup M] [Module k M]
  {X : ThetaFamily D Z σ} {x₀ : ThetaObject X (Spec (of k))}
  {x : ThetaObject X (Spec (of (TrivSqZeroExt k (M →ₗ[k] k))))}
  (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k] k)) x₀ x) ⦃C : Type⦄ {C' : Type _} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

instance : CommRing (TrivSqZeroExt C (M →ₗ[k] C)) := inferInstance

/-- `k ⊕ M*` is a local ring: an element is a unit exactly when its first component is not zero. -/
instance : IsLocalRing (TrivSqZeroExt k (M →ₗ[k] k)) :=
  .of_nonunits_add fun a b _ _ ↦ by simp_all [isUnit_iff_isUnit_fst]

/-! ### The rings `C ⊕ Hom(M, C)` and lifts of points -/

/-- For a k-algebra map φ: C → C', the ring homomorphism C ⊕ Hom_k(M,C) → C' ⊕ Hom_k(M,C') of
trivial square-zero extensions given by φ and composition with φ. -/
@[simps]
def sqZeroMap : TrivSqZeroExt C (M →ₗ[k] C) →+* TrivSqZeroExt C' (M →ₗ[k] C') where
  toFun x := inl (φ x.fst) + inr (φ ∘ₗ x.snd)
  map_one' := by aesop
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop

/-- The reduction `Spec C ⟶ Spec (C ⊕ Hom(M, C))` induced by the first projection, as a morphism
over `Spec (k ⊕ M*)`. -/
def toSqZeroSpec (C : Type) [CommRing C] [Algebra k C] :
    Over.map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶
      Over.mk (specMap (sqZeroMap (ofId k C))) :=
  homMk (sqZeroReduction C (M →ₗ[k] C)) <| by
    simp [← map_comp, ↓map_inj]
    cat_disch

/-- Every point `y` of `x₀.groupScheme` with values in a local `k`-algebra `C` lifts to a point `Z`
of `x.groupScheme` with values in `C ⊕ Hom(M, C)`: the reduction of `Z` is `y`, seen in
`x.groupScheme` through `hp.isGroupBaseChange.pointEquiv`. -/
lemma exists_point_lift [IsLocalRing C] (y : specOver k C ⟶ x₀.groupScheme) :
    ∃ Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme,
      toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y := by
  -- In a chart around the image of the closed point, lift the point along the square-zero
  -- extension, keeping its coordinates.
  let y' : Over.map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶ x.groupScheme :=
    hp.isGroupBaseChange.pointEquiv y
  obtain ⟨V, z, h_mem, h_chart⟩ :=
    exists_isEtaleChart (y'.left (IsLocalRing.closedPoint C)) x.smoothOfRelativeDimension
  obtain ⟨Z, ⟨hZ_red, -⟩, -⟩ := h_chart (t := specMap (sqZeroMap (ofId k C))) y'.left (inl ∘ _)
    (landsIn_iff_mem.2 h_mem) ((Over.w y').trans (toSqZeroSpec C).w.symm) rfl
  exact ⟨Z, ext hZ_red⟩

/-- For a k-algebra map φ: C → C', the induced morphism Spec(C' ⊕ Hom_k(M,C')) → Spec(C ⊕
Hom_k(M,C)) over Spec(k ⊕ M*), M* the dual of M. -/
def sqZeroSpecMap :
    Over.mk (specMap (sqZeroMap (ofId k C'))) ⟶ Over.mk (specMap (sqZeroMap (M := M) (ofId k C))) :=
  homMk (specMap (sqZeroMap φ)) <| by
    simp [← map_comp, ↓map_inj]
    cat_disch

/-- Lifts are natural in the algebra: if `Z` lifts the `C`-point `y`, then the image of `Z` along
`φ : C → C'` lifts the image of `y`. -/
lemma sqZeroSpecMap_point_lift {y : specOver k C ⟶ x₀.groupScheme}
    {Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme}
    (hZ : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y) :
    toSqZeroSpec C' ≫ sqZeroSpecMap φ ≫ Z =
      hp.isGroupBaseChange.pointEquiv (specOver.map φ ≫ y) := by
  simp [pointEquiv_apply] at *
  ext
  simp [← hZ, toSqZeroSpec, sqZeroSpecMap, specOver.map, ← map_comp_assoc, ← ofHom_comp]
  -- on rings, `sqZeroMap φ` followed by the reduction `fstHom` is the reduction followed by `φ`
  congr 2
  aesop

/-- A point of `x.groupScheme` with values in `C ⊕ Hom(M, C)` whose reduction to `C` is zero is
infinitesimal for the first projection. -/
lemma isInfinitesimal_of_comp_eq_zero
    (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme) :
    toSqZeroSpec C ≫ Z = 0 → IsInfinitesimal (ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) Z := by
  -- without `↓` this `simp` leaves a goal that `tauto` does not close
  simp [IsInfinitesimal, ↓eq_zero_iff_factors_zero_section]
  tauto

/-! ### The bound -/

open NumberField in
/-- Let `k` be an algebraically closed field of prime characteristic `p`, and let `x₀` be a rigid
(`HasSpanningCoords`) object of the family `X` over `k`. Let `z`, `z₀` be objects over `k[ε]` that
both reduce to `x₀`, with `z₀` the constant deformation (the pull-back of `x₀` along `k → k[ε]`) and
with `𝓞 E → k[ε]` for `z` factoring through `k`. Let `b : ℤ` satisfy: `D.β - b` (for the PEL integer
`D.β`) lies in `ker x₀.baseHom`; `D.β - b` and `star D.β - b` are coprime; and the ideal of the
level `D.level` together with `ker x₀.baseHom` times the ideal of `p` and `star D.β - b` is the unit
ideal. If an additive map `f` from the group scheme of `z₀` to that of `z` restricts over `x₀` to
`star D.β - b`, then `z₀ = z`. -/
lemma eq_of_lift_star_sub [IsAlgClosed k] [Fact (ringChar k).Prime] (h_rig : x₀.HasSpanningCoords)
    {z z₀ : ThetaObject X (Spec (of (TrivSqZeroExt k k)))}
    (hq : IsPullbackAlong (sqZeroReduction k k) x₀ z)
    (hq₀ : IsPullbackAlong (sqZeroReduction k k) x₀ z₀)
    (hz₀ : IsPullbackAlong (specMap (algebraMap k k[ε])) z₀ x₀)
    (hρ : z.baseHom = (algebraMap k k[ε]).comp x₀.baseHom) {b : ℤ} (hb : x₀.baseHom (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (Star.star D.β - b))
    (h_level :
      Ideal.span {D.level} ⊔ ker x₀.baseHom * Ideal.span {↑(ringChar k), Star.star D.β - b} = ⊤)
    (f : z₀.groupScheme ⟶ z.groupScheme) [IsAdditive f]
    (hf : hq₀.schemeMap ≫ f = (Star.star D.β - b) • hq.schemeMap) :
    z₀ = z := by
  -- Divide twice to get a map `z₀.groupScheme ⟶ z.groupScheme` that reduces to the identity. It
  -- respects the pairing and the level points, so rigidity (`eq_and_comp_toFamily_eq_of_hom`)
  -- applies.
  obtain ⟨u, v, huv⟩ := h_coprime
  -- if `star D.β - b = 0`, then `huv` maps to `0 = 1` in `k`, as `x₀.baseHom (D.β - b) = 0`
  have h_ne : Star.star D.β - b ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, hb] using congrArg x₀.baseHom huv
  -- The kernel of `f` is killed by `a = star β - b`, so `a • 𝟙` factors through `f`.
  obtain ⟨μ, _, hμ⟩ :
      ∃ μ : z.groupScheme ⟶ z₀.groupScheme,
        IsAdditive μ ∧ hq.schemeMap ≫ μ = (1 : 𝓞 E) • hq₀.schemeMap := by
    refine exists_isAdditive_schemeMap_comp_eq_smul f hf h_ne hq₀ ((star D.β - b) • 𝟙 _) 1 (by simp)
      fun S _ _ _ _ _ y hy hyy ↦ ?_
    -- `(β - b) a y` is killed by the characteristic and pairs to zero with every point, so it is
    -- zero by rigidity; the adjoint of `β - b` for the pairing is `a`
    have h_zero : (D.β - b) • (Star.star D.β - b) • y = 0 := by
      refine h_rig.eq_zero_of_pairing_eq_zero hz₀ _ 1 (𝟙 _) ?_ fun T t y' ↦ ?_
      · simp [smul_comm _ (D.β - _), AgreeModEps.ringChar_smul_and_smul_eq_zero hq₀,
          isLinear_and_pairing_eq_of_reduction f hf, hy]
      · calc
          z₀.lineBundle.picClass.pairing (t ≫ ((D.β - b) • (star D.β - b) • y)) y'
          _ = z₀.lineBundle.picClass.pairing ((star D.β - b) • t ≫ y) ((star D.β - b) • y') := by
            simpa using z₀.pairing_pow_smul_adjoint b 1 ((star D.β - b) • t ≫ y) y'
          _ = z.lineBundle.picClass.pairing ((t ≫ y) ≫ f) (y' ≫ f) := by
            obtain ⟨-, -, f_pair⟩ := isLinear_and_pairing_eq_of_reduction f hf
            simpa using (f_pair hz₀ (t ≫ y) y').symm
          _ = 0 := by simp [hy, Pic.pairing.eq_1 _ 0]
    -- now use `u (β - b) + v a = 1` and `a² y = 0`
    suffices (1 : 𝓞 E) • (Star.star D.β - b) • y = 0 by simpa using this
    simp [← huv, add_smul, h_zero, hyy, ← smul_smul]
  -- As `μ` reduces to `1`, the identity of `z.groupScheme` factors through it.
  obtain ⟨ν, _, hν⟩ :
      ∃ ν : z₀.groupScheme ⟶ z.groupScheme,
        IsAdditive ν ∧ hq₀.schemeMap ≫ ν = (1 : 𝓞 E) • hq.schemeMap :=
    exists_isAdditive_schemeMap_comp_eq_smul μ hμ one_ne_zero hq (𝟙 _) 1 (by simp) (by simp)
  obtain ⟨ν_lin, -, ν_pair⟩ := isLinear_and_pairing_eq_of_reduction ν hν
  have h_base : z₀.baseHom = z.baseHom := hz₀.baseHom_eq_comp.trans hρ.symm
  have h_pair : ∀ ⦃T : Over (Spec (of (TrivSqZeroExt k k)))⦄ (y y' : T ⟶ z₀.groupScheme),
      z₀.lineBundle.picClass.pairing y y' = z.lineBundle.picClass.pairing (y ≫ ν) (y' ≫ ν) := by
    simp [ν_pair hz₀]
  refine (h_rig.eq_and_comp_toFamily_eq_of_hom hz₀ h_base ν h_pair fun l ↦ ?_).1
  -- The difference `d` of the level points is killed by `𝔑`; being infinitesimal, it is also killed
  -- by the second ideal of `h_level`. The two ideals are coprime, so `d = 0`.
  set d := z₀.levelPoints l ≫ ν - z.levelPoints l
  have d_inf : AgreeModEps hq hq _ d 0 := by
    intro _ _ t
    -- `t.w` says that the test point lies over the closed point of `Spec k[ε]`
    have h_t := by simpa using t.w
    simp [d, hq.levelPoints_eq_pullSection, ← hq₀.levelPoints_eq_pullSection, hν,
      OverMorphism.ext_iff, h_t, ← hq.isGroupBaseChange.pullSection_comp,
      ← hq₀.isGroupBaseChange.pullSection_comp_assoc, ← comp_left _ _ _ hq₀.schemeMap,
      AddGrpObj.comp_sub, sub_eq_zero]
  have d_char : ringChar k • d = 0 := d_inf.ringChar_smul_and_smul_eq_zero.left
  have d_star {a : 𝓞 E} (ha : x₀.baseHom a = 0) : ((Star.star D.β - b) * a) • d = 0 :=
    d_inf.ringChar_smul_and_smul_eq_zero.right hρ hb ha
  have h_lev : Ideal.span {D.level} ≤ Ideal.torsionOf (𝓞 E) _ d := by
    have h_torsion : D.level • l = 0 := Subtype.ext l.prop
    simp [d, smul_sub, ← IsLinear.smul_comp, h_torsion, ← map_smul]
  have h_inf :
      ker x₀.baseHom * Ideal.span {↑(ringChar k), Star.star D.β - b} ≤
        Ideal.torsionOf (𝓞 E) _ d := by
    simpa [mul_comm, Ideal.span_insert, Ideal.sup_mul, Ideal.span_singleton_mul_le_iff,
      Nat.cast_smul_eq_nsmul, d_char, ← smul_smul] using fun _ ↦ d_star
  exact eq_of_sub_eq_zero ((Ideal.torsionOf_eq_top_iff ..).mp (eq_top_mono (sup_le h_lev h_inf)
    h_level))

open scoped Pointwise in
open NumberField in
/-- The data that the proof of the tangent bound fixes before its last step, for the lift `x` of
`x₀` given by `hp`, with `𝔭 = ker x₀.baseHom`: the elements `generator`, `localizer`, `residueInt`
with their conditions modulo `𝔭`, the `logarithm` of `New.ThetaObject.exists_tangent_log` (on points
`z` with `IsInfinitesimal ψ z`: `z` restricts to `0` over `Spec C'`, for `ψ : C ⟶ C'` onto with
square-zero kernel) with its properties, lifts `liftPoint y` of points of `x₀.groupScheme`
(`exists_point_lift`), and the fact that `logarithm (generator • Z)` does not depend on the lift `Z`
of a `𝔭`-torsion point. -/
private structure TangentBoundData where
  /-- An element of `𝔭` that generates it locally. -/
  generator : 𝓞 E
  /-- `generator` lies in `𝔭`. -/
  map_generator : x₀.baseHom generator = 0
  /-- `generator` is not zero. -/
  generator_ne_zero : generator ≠ 0
  /-- An element congruent to `1` modulo `𝔭` that multiplies `𝔭` into `(generator)`. -/
  localizer : 𝓞 E
  /-- `localizer ≡ 1` modulo `𝔭`. -/
  sub_one_mem : localizer - 1 ∈ ker x₀.baseHom
  /-- `localizer • 𝔭 ⊆ (generator)`. -/
  smul_ker_le_span : localizer • ker x₀.baseHom ≤ Ideal.span {generator}
  /-- An integer congruent to `D.β` modulo `𝔭`. -/
  residueInt : ℤ
  /-- `D.β - residueInt` lies in `𝔭`. -/
  map_β_sub_int : x₀.baseHom (D.β - residueInt) = 0
  /-- `D.β - residueInt` and `star D.β - residueInt` are coprime. -/
  isCoprime : IsCoprime (D.β - residueInt) (star D.β - residueInt)
  /-- The level condition: `(𝔑) + 𝔭 (p, star D.β - residueInt) = 𝓞 E`, `p` the characteristic
  of `k`. -/
  level_eq_top : Ideal.span {D.level} ⊔
    ker x₀.baseHom * Ideal.span {↑(ringChar k), star D.β - residueInt} = ⊤
  /-- The logarithm of a point of `x.groupScheme` with values in `C`. -/
  logarithm : ∀ ⦃C : CommRingCat⦄ ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄,
    (Over.mk s ⟶ x.groupScheme) → C
  /-- On infinitesimal points, `a • z` has logarithm `x₀.baseHom a` times that of `z`. -/
  logarithm_smul : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    ∀ a : 𝓞 E, logarithm (a • z) = preimage s (inl (x₀.baseHom a)) * logarithm z
  /-- An infinitesimal point with logarithm `0` is killed by `star D.β - residueInt`. -/
  smul_eq_zero_of_logarithm : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    logarithm z = 0 → (star D.β - residueInt) • z = 0
  /-- The logarithm of an infinitesimal point lies in the kernel of `ψ`. -/
  map_logarithm_eq_zero : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z → ψ (logarithm z) = 0
  /-- On infinitesimal points, the logarithm is natural in the ring of values. -/
  logarithm_comp : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    ∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃s₁ : Spec C₁ ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄
      (a : Over.mk s₁ ⟶ Over.mk s),
      a.left = Spec.map χ → logarithm (a ≫ z) = χ (logarithm z)
  /-- A lift of a point `y` of `x₀.groupScheme` to `x.groupScheme` over `C ⊕ Hom(M, C)`. -/
  liftPoint : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C],
    (specOver k C ⟶ x₀.groupScheme) →
      (Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme)
  /-- `liftPoint y` reduces to `y`. -/
  comp_liftPoint_eq : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : specOver k C ⟶ x₀.groupScheme),
    toSqZeroSpec C ≫ liftPoint y = hp.isGroupBaseChange.pointEquiv y
  /-- For a `𝔭`-torsion point `y`, `logarithm (generator • Z)` is the same for every lift `Z`
  of `y`. -/
  logarithm_smul_liftPoint_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : placeTorsion x₀ C) (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme),
    toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y →
      logarithm (generator • liftPoint y.val) = logarithm (generator • Z)

/-- The last step of the tangent bound. Let `k` be algebraically closed of prime characteristic,
`x₀` rigid (`h_rig`), `𝓞 E` map to `k ⊕ M*` through `k` (`hρ`), and let `l ∈ M` be `0` as soon as
the pull-back of `x` along `(a, φ) ↦ a + φ(l) ε` is constant (`h_const`). If for every `𝔭`-torsion
point `y` (`𝔭 = ker x₀.baseHom`) with values in a finite local `k`-algebra the logarithm of
`S.generator • S.liftPoint y` has second component `0` at `l`, then `l = 0`. -/
private lemma eq_zero_of_forall_snd_logarithm_eq_zero [IsAlgClosed k] [Fact (ringChar k).Prime]
    (h_rig : x₀.HasSpanningCoords)
    (hρ : x.baseHom = (algebraMap k (TrivSqZeroExt k (M →ₗ[k] k))).comp x₀.baseHom)
    (S : TangentBoundData hp) {l : M}
    (h_const : specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ x =
      specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ → l = 0)
    (hl : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
      (y : placeTorsion x₀ C), snd (S.logarithm (S.generator • S.liftPoint y.val)) l = 0) :
    l = 0 := by
  -- Write `c`, `t`, `b`, `ω`, `Y` for the generator, localizer, residue integer, logarithm and
  -- lifts of `S`.
  obtain ⟨c, hc, hc_ne, t, ht, hct, b, hb, h_coprime, h_level, ω, ω_smul, ω_ker, ω_red, ω_comp, Y,
    hY, ω_lift⟩ := S
  -- Let all `snd (ω (c • Y y))` kill `l` (`hl`). Compare the pull-back `z` of `x` along `l` with
  -- the constant deformation `z₀`, both over `k[ε]` and reducing to `x₀`.
  let m : Spec (of (TrivSqZeroExt k k)) ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k))) :=
    specMap (map (eval k M l)).toRingHom
  obtain ⟨z, hz⟩ := x.exists_isPullbackAlong m
  obtain ⟨z₀, hz₀⟩ := x₀.exists_isPullbackAlong (specMap (algebraMap k k[ε]))
  have hzρ : z.baseHom = (algebraMap k k[ε]).comp x₀.baseHom := by
    simpa [hρ, ← comp_assoc] using hz.baseHom_eq_comp
  have hq : IsPullbackAlong (sqZeroReduction k k) x₀ z := by
    -- `using!`: `hp` names the reduction `sqZeroReduction`, which the simplified goal unfolds
    simpa [m, ← hz, IsPullbackAlong, ← map_comp_assoc, ← ofHom_comp, ← AlgHom.comp_toRingHom]
      using! hp
  have hq₀ : IsPullbackAlong (sqZeroReduction k k) x₀ z₀ := by
    simp [← hz₀, IsPullbackAlong, ← map_comp_assoc, ← ofHom_comp]
  -- Put `β' = star D.β`. Drinfeld's lemma lifts `(β' - b) c` to
  -- `G : z₀.groupScheme ⟶ z.groupScheme`. If `G` kills the kernel of `c`, it can be divided by `c`.
  -- A lift of `β' - b` forces `z₀ = z`, so `l = 0`.
  obtain ⟨G, _, hG, G_agree⟩ := drinfeld_lift (c := (star D.β - b) * c) hq₀ hq
    fun _ _ h_inf ↦ (h_inf.ringChar_smul_and_smul_eq_zero).right hzρ hb hc
  suffices G_ker : ∀ (C : Type) [CommRing C] [IsLocalRing C] [Algebra k[ε] C] [Module.Finite k[ε] C]
      (y : specOver _ C ⟶ z₀.groupScheme), y ≫ (c • 𝟙 _) = 0 → y ≫ G = 0 by
    obtain ⟨g, _, hg⟩ := exists_isAdditive_schemeMap_comp_eq_smul (hq' := hq₀) (c • 𝟙 _) (by simp)
      hc_ne hq G _ hG fun C _ _ _ _ _ y hy _ ↦ G_ker C y hy
    have h_eq : z₀ = z := eq_of_lift_star_sub h_rig hq hq₀ hz₀ hzρ hb h_coprime h_level g hg
    exact h_const (hz.trans (h_eq.symm.trans hz₀.symm))
  intro C _ _ _ _ y hy
  -- View `y` as a point `v` of `x₀.groupScheme`, and pull `Y v` back along `(a, φ) ↦ a + ε φ(l)` to
  -- a point `y'` of `z.groupScheme`, which agrees with `y` modulo `ε`.
  algebraize [(algebraMap k[ε] C).comp (inlHom k k)]
  have : Module.Finite k C := .trans k[ε] C
  -- `θ` is the ring map `(a, φ) ↦ a + ε φ(l)` on `C ⊕ Hom(M, C)`, `d` the morphism of spectra.
  let θ := (liftEquivOfComm (A := C) ⟨(ε : k[ε]) • .applyₗ' (R := k) C l, by simp [smul_smul]⟩).1
  let d : (map m) (specOver _ C) ⟶ .mk (specMap (sqZeroMap (ofId k C))) :=
    homMk (specMap θ) (homEquiv.injective (by
      ext
      simp [m, θ, TrivSqZeroExt.map, smul_def, algebraMap_toAlgebra, mul_comm, ↓ lift_def,
        ↓ algebraMap_eq_inl']))
  let v : specOver k C ⟶ x₀.groupScheme :=
    homMk (V := (Over.map _).obj (specOver k[ε] C)) (𝟙 (Spec _))
      (by simp [← map_comp, ← ofHom_comp]) ≫ hz₀.isGroupBaseChange.pointEquiv y
  have hv : c • v = 0 := by simpa [map_smul] using congr(_ ≫ hz₀.isGroupBaseChange.pointEquiv $hy)
  let y' : specOver k[ε] C ⟶ z.groupScheme := hz.isGroupBaseChange.pointEquiv.symm (d ≫ Y v)
  obtain ⟨_, ψ, _, -, _, ψ_ker, ψ_univ⟩ := exists_isReductionModEps (specOver k[ε] C).hom
  have θ_red : ofHom θ ≫ ψ = ofHom (fstHom C C _).1 ≫ ψ := by
    ext
    simp [θ, smul_def, ψ_ker, -map_mul, ↓ lift_def]
  have h_agree : AgreeModEps hq hq₀ _ y' y := by
    intro _ _ s
    obtain ⟨s', hs'⟩ := ψ_univ s.w
    ext
    simpa [← hs', hp.comp_toFamily, hz₀.comp_toFamily, ← hz.comp_toFamily, y', d, v, toSqZeroSpec,
      θ_red, pointEquiv, ← map_comp_assoc, -map_comp] using
      s' ≫= map ψ ≫= congr($(hY v).1 ≫ x.toFamily.1)
  -- So `y ≫ G = (β' - b) c • y'`, which by `ω_ker` is zero once
  -- `ω (d ≫ c • Y v)`, which is `θ (ω (c • Y v))`, is zero.
  refine (G_agree _ y' y h_agree).trans (hz.isGroupBaseChange.pointEquiv.injective ?_)
  have v_tiny : IsInfinitesimal (ofHom (fstHom C C _).1) (c • Y v) :=
    isInfinitesimal_of_comp_eq_zero _ (by simp [hY, hv, ← map_smul])
  -- `t • v` is killed by `𝔭`, and `t ≡ 1` modulo `𝔭`, so `hl` for `t • v` computes `ω (c • Y v)`.
  have htv : t • v ∈ placeTorsion x₀ C := by
    simpa [← smul_smul] using fun a ha ↦
      (Ideal.torsionOf _ _ v).span_singleton_le_iff_mem.mpr hv (hct ⟨a, ha, mul_comm ..⟩)
  have h_snd : snd (ω (c • Y v)) l = 0 := by
    simpa [smul_comm c, ω_smul v_tiny, (sub_mem_ker_iff _).mp ht] using
      congr(snd $(ω_lift ⟨t • v, htv⟩ (t • Y v) (by simp [hY])) l).symm.trans (hl C _)
  -- the first component of `ω (c • Y v)` vanishes by `ω_red`, the second at `l` by `h_snd`
  have h_log : ω (d ≫ (c • Y v)) = 0 := by
    simpa [↓ω_comp v_tiny d rfl, h_snd, θ, ↓ lift_def] using ω_red v_tiny
  simpa [y', ← smul_smul] using ω_ker (v_tiny.precomp d rfl ψ θ_red) h_log

include hp in
/-- **Tangent bound.** Let `M` be a `k`-vector space over an algebraically closed field `k`, let
`x₀` be an object of the family `X` over `k`, and let `x` be an object over the square-zero
extension `k ⊕ M*`, where `M*` is the dual of `M`. Assume: (a) `D` is good at `ker x₀.baseHom`
(`PEL.IsGoodAt`, which via `ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker` gives the
generator, localizer and residue integer of `TangentBoundData`); `x₀` is rigid
(`New.ThetaObject.HasSpanningCoords`) and is the fibre of an object `w` over a valuation subring of
`ℂ` that carries a `FullLevelStructure`; (b) `x` reduces to `x₀`, and `𝓞 E` maps to `k ⊕ M*` through
`k`;
(c) for `l ≠ 0` in `M`, the pull-back of `x` along `k ⊕ M* → k[ε]`, `(a, φ) ↦ a + φ(l) ε`, is not
the constant deformation of `x₀`. Then `finrank k M ≤ Fintype.card D.Index - 1`, where
`D.Index = Fin D.rank` indexes the coordinates, so the bound is `D.rank - 1`. -/
lemma _root_.New.Variety.finrank_tangent_le_card_index_sub_one [IsAlgClosed k]
    (hw : D.IsGoodAt (ker x₀.baseHom))
    {V : ValuationSubring ℂ} {w : ThetaObject X (Spec (of V))} (h_full : FullLevelStructure w)
    (h_rig : x₀.HasSpanningCoords) {χ : V →+* k} (h_spec : x₀.IsPullbackAlong (specMap χ) w)
    (hρ : x.baseHom = (algebraMap k (TrivSqZeroExt k (M →ₗ[k] k))).comp x₀.baseHom)
    (h_const : ∀ l : M,
      specMap (TrivSqZeroExt.map (Dual.eval k M l)).toRingHom ≫ x =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ →
      l = 0) :
    Module.finrank k M ≤ Fintype.card D.Index - 1 := by
  -- For a point `y` of `x₀.groupScheme` killed by `𝔭 = ker x₀.baseHom` with values in a local
  -- algebra `C`, lift it to a point `Y y` of `x.groupScheme` over `C ⊕ Hom(M, C)`. Then `c • Y y`
  -- is infinitesimal for `c ∈ 𝔭`, and its logarithm `ω` gives maps `f C y : M → C`. By
  -- `finrank_le_of_placeTorsion` it is enough that they are natural in `C`, vanish on tangent
  -- vectors `y` and separate `M`.
  -- As `𝔭` is good, there are `c ≠ 0` in `𝔭` and `t ≡ 1` modulo `𝔭` with `t 𝔭 ⊆ (c)`, and an
  -- integer `b` with `D.β - b ∈ 𝔭` coprime to `star D.β - b`.
  obtain ⟨_, ⟨-, c, hc, hc_ne, t, ht, hct⟩, b, hb, h_coprime, h_level⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  -- On points `y` infinitesimal for `ψ` the logarithm `ω` is additive and natural, takes values in
  -- the kernel of `ψ` (`ω_red`), turns the action of `a` into multiplication by
  -- `x₀.baseHom a` (`ω_smul`), and `ω y = 0` forces `(star D.β - b) • y = 0` (`ω_ker`).
  choose ω ω_smul ω_ker ω_add ω_red ω_comp using by
    simpa [hρ, ↓ algebraMap_eq_inl'] using x.exists_tangent_log (b := b) (by simp [hρ, hb])
  have h_lifts : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : specOver k C ⟶ x₀.groupScheme),
      ∃ Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme,
        toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y :=
    exists_point_lift hp
  choose Y hY using h_lifts
  have c_Y_infinitesimal {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : placeTorsion x₀ C) : IsInfinitesimal (ofHom (fstHom C C _).1) (c • Y y.1) := by
    obtain ⟨y, hy⟩ := y
    have h_torsion : c • y = 0 := by simp_all
    exact isInfinitesimal_of_comp_eq_zero _ (by simp [hY, h_torsion, ← map_smul])
  -- `ω (c • Z)` is the same for all lifts `Z` of `y`: their difference is infinitesimal, and
  -- `x₀.baseHom c = 0`.
  have ω_lift {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (y : placeTorsion x₀ C)
      (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme)
      (hZ : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y) :
      ω (c • Y y.1) = ω (c • Z) := by
    have h_diff : IsInfinitesimal (ofHom (fstHom C C _).1) (Z - Y y.1) :=
      isInfinitesimal_of_comp_eq_zero _ (by simp [hY, hZ, AddGrpObj.comp_sub])
    simpa [← smul_add, ω_smul h_diff, hc] using
      (ω_add (h_diff.smul c) (c_Y_infinitesimal y)).symm
  let f (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] :
      placeTorsion x₀ C →ₛₗ[x₀.baseHom] M →ₗ[k] C :=
    { toFun y := snd (ω (c • Y y.1))
      map_add' y z := by
        simp [↓ω_lift (y + z) (Y y + Y z) (by simp [hY, comp_add]),
          ω_add (c_Y_infinitesimal y) (c_Y_infinitesimal z)]
      map_smul' a y := by
        simp [↓ω_lift (a • y) (a • Y y) (by simp [hY]), smul_comm c,
          ω_smul (c_Y_infinitesimal y)] }
  refine finrank_le_of_placeTorsion hw h_spec h_full f (fun φ y ↦ ?_) (fun y hy ↦ ?_) fun l hl ↦ ?_
  · -- Naturality: `sqZeroSpecMap φ ≫ Y y` is a lift of `placeTorsionMap φ y`.
    simp [f, ω_lift (placeTorsionMap φ y) _ (sqZeroSpecMap_point_lift hp φ (hY _)),
      ← ModuleObj.comp_smul, ω_comp (c_Y_infinitesimal y) (sqZeroSpecMap φ) rfl]
  · -- Tangent vectors: as `y` is `0` at `ε = 0`, the point `Z'` below also lifts `y`. It vanishes
    -- at `ε = 0`, so `ω (c • Z')` is `x₀.baseHom c = 0` times `ω Z'`.
    let Z' := Y y.1 - sqZeroSpecMap ((ofId k k[ε]).comp (fstHom k k k)) ≫ Y y.1
    have hZ' : toSqZeroSpec _ ≫ Z' = hp.isGroupBaseChange.pointEquiv y := by
      simp [Z', sqZeroSpecMap_point_lift hp, ← specOver.map_comp_assoc, hY, hy, AddGrpObj.comp_sub]
    have : IsSqZeroExt (ofHom (sqZeroMap (M := M) (fstHom k k k))) :=
      ⟨fun a ↦ ⟨sqZeroMap (ofId k k[ε]) a, by ext <;> simp⟩,
        by simp +contextual [TrivSqZeroExt.ext_iff, DFunLike.ext_iff]⟩
    have Z'_infinitesimal : IsInfinitesimal (ofHom (sqZeroMap (fstHom k k k))) Z' := by
      simp [Z', IsInfinitesimal, OverMorphism.ext_iff, sqZeroSpecMap, AddGrpObj.comp_sub,
        sub_eq_zero, ← map_comp_assoc, ← ofHom_comp]
      congr
      ext <;> simp
    simp [f, (ω_lift y Z' hZ').trans (ω_smul Z'_infinitesimal c), hc]
  -- Let all `f C y` kill `l`; then `l = 0` by the last step.
  exact eq_zero_of_forall_snd_logarithm_eq_zero hp h_rig hρ
    { generator := c, map_generator := hc, generator_ne_zero := hc_ne
      localizer := t, sub_one_mem := ht, smul_ker_le_span := hct
      residueInt := b, map_β_sub_int := hb, isCoprime := h_coprime, level_eq_top := h_level
      logarithm := ω, logarithm_smul := ω_smul, smul_eq_zero_of_logarithm := ω_ker
      map_logarithm_eq_zero := ω_red, logarithm_comp := ω_comp
      liftPoint := Y, comp_liftPoint_eq := hY, logarithm_smul_liftPoint_eq := ω_lift }
    (h_const l) hl

end New.Variety.TangentBound

end

end GrhPort4

-- Lib.Shimura.GoodReduction.GaussSums
section GrhPort5

/-!
# Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel

Let `V / L` be a complex torus with multiplications `F` by a ring `R` with involution and a
polarising hermitian form `B`. The hypothesis `New.ThetaTori.IsHermitianAction` gives the
compatibilities between these data.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction`: `B` is positive hermitian, its Riemann form is integral on `L`,
  `F (star a)` is adjoint to `F a`, and `star β = 1 - β`.
* `New.ThetaTori.IsHermitianAction.isAppellHumbert`: the canonical multiplier
  `New.ThetaTori.IsHermitianAction.multiplier` of `F β` gives Appell–Humbert data.
* `New.ThetaTori.IsHermitianAction.MulKernel`, `New.ThetaTori.IsHermitianAction.card_mulKernel`: the
  kernel `a⁻¹ L / L` of `a ≠ 0` on the torus has order `|det (F a)|²`.
* `New.ThetaTori.IsHermitianAction.normShift_sum_eq_char_smul`: averaging normalised translates over
  this kernel against a character gives an eigenvector.
* `New.ThetaTori.IsHermitianAction.sum_conj_pow_four_eq_sum_pow_four`: a quadratic Gauss sum over
  `κ⁻¹ L / L` has a real fourth power.
* `New.ThetaTori.IsHermitianAction.isSelfAdjoint_quotMean_pow`: the mean of `x ↦ K(c̄ x, c x)` times
  `conj (det c̄)` has a real fourth power; unfolding writes the mean as a Gauss sum times a Gaussian
  integral.

Notions from other files:
* `New.RealComplexForm.riemannForm`: The Riemann form of B: the alternating real form
  E(u, v) = Im(B(u,v) − B(v,u))/(2π).
* `New.ThetaTori.normalizedShift`: The twisted translation `New.RealComplexForm.thetaShift`,
  f ↦ (z ↦ exp(−B(x, z) − B(x, x)/2) f(z + x)), divided by the canonical multiplier at x.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.IsAppellHumbert.poincareSeries`:
  K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l), the sum of the terms
  `New.IsAppellHumbert.poincareTerm`.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

noncomputable section

section HermitianAction

open Complex ComplexConjugate QuotientAddGroup LinearMap LinearEquiv NeZero Algebra.IsAlgebraic

namespace New.ThetaTori

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  (L : Submodule ℤ V) (B : LatticeForm L) (F : R →+* V →L[ℂ] V)
  (β : R) [IsDomain R] [Module.Finite ℤ R]

/-! ### Hermitian data and invertibility of multiplications -/

/-- B : LatticeForm L is a positive definite hermitian form on V, ℂ-valued and ℂ-linear in its
second argument, with Riemann form integral on L, the action F of R on the finite-dimensional
complex space V (`FinComplexSpace V`) preserves L with ā adjoint to a, and β̄ = 1 − β. -/
structure IsHermitianAction where
  /-- Every multiplication `F a` maps the lattice `L` into itself. -/
  map_mem (a : R) : ∀ l ∈ L, F a l ∈ L
  /-- The form `B` is hermitian. -/
  conj_symm (x y : V) : B x y = conj (B y x)
  /-- The form `B` is positive definite. -/
  pos : ∀ x ≠ (0 : V), 0 < (B x x).re
  /-- The adjoint of `F a` for `B` is `F (star a)`. -/
  adjoint (a : R) (x y : V) : B (F a x) y = B x (F (star a) y)
  /-- The Riemann form of `B` takes integer values on `L`. -/
  riemannForm_integral : ∀ᵉ (l ∈ L) (m ∈ L), ∃ n : ℤ, B.riemannForm l m = n
  /-- The element `β` and its conjugate add up to `1`. -/
  star_eq_one_sub : star β = 1 - β

variable {L B F β} {x y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R) [NeZero a]

/-- `star a` is nonzero when `a` is. -/
instance : NeZero (star a) := ⟨by simp [NeZero.ne a]⟩

omit [StarRing R] [IsDomain R] [Module.Finite ℤ R] in
/-- The multiplications `F r` and `F s` commute, as `R` is commutative. -/
lemma action_comm (r s : R) (x : V) : F r (F s x) = F s (F r x) := by
  simpa using DFunLike.congr_fun (congrArg F (mul_comm r s)) x

omit [StarRing R] in
/-- A nonzero element of the domain `R`, finite over `ℤ`, acts injectively on `V`. -/
lemma action_injective : (⇑(F a)).Injective := by
  -- `a` divides a nonzero integer `r`, and `F r` is multiplication by `r` on a complex space.
  obtain ⟨b, r, hr, hab⟩ := exists_smul_eq_mul ℤ 1 (NeZero.ne a)
  intro x y hxy
  have h_key : F (r • 1) (x - y) = F (a * b) (x - y) := by rw [hab]
  -- the left side is `r • (x - y)` and the right side is `F b (F a x - F a y) = 0`
  have h_smul : (r : ℂ) • (x - y) = 0 := by
    simpa [hxy, action_comm a, ← Int.cast_smul_eq_zsmul ℂ] using h_key

  exact sub_eq_zero.mp ((smul_eq_zero.mp h_smul).resolve_left (Int.cast_ne_zero.mpr hr))

omit [StarRing R] in
/-- A nonzero element of `R` acts invertibly on the finite-dimensional space `V`. -/
@[simp]
lemma action_isInvertible : (F a).IsInvertible :=
  ⟨(ofInjectiveEndo _ (action_injective a)).toContinuousLinearEquiv, rfl⟩

namespace IsHermitianAction

/-! ### Multiplier, normalised translations and kernels -/

/-- The canonical multiplier x ↦ exp(πi E(βx, x)) of the hermitian data, where E is the Riemann
form of B. The hermitian data only fix `B`, `F` and `β`. -/
@[simp]
abbrev multiplier (_ : IsHermitianAction L B F β) : V → ℂ := canonicalMultiplier B (F β)

/-- Normalised translation by x, acting on functions V → ℂ: the twisted translation
`New.RealComplexForm.thetaShift` for B, divided by exp(πi E(βx, x)), E the Riemann form of B. The
hermitian data only fix `B`, `F` and `β`. -/
@[simp]
abbrev normShift (_ : IsHermitianAction L B F β) : V → (V → ℂ) →ₗ[ℂ] V → ℂ :=
  normalizedShift B (F β)

/-- The lattice a⁻¹L: the additive subgroup of the vectors y of V with ay in L, where a acts
through F. The hermitian data only fix `L` and `F`. -/
def divLattice (_ : IsHermitianAction L B F β) (a : R) : AddSubgroup V :=
  L.toAddSubgroup.comap (F a).toAddMonoidHom

/-- The kernel a⁻¹L / L of multiplication by a on the torus V/L. -/
abbrev MulKernel : Type := h.divLattice a ⧸ L.toAddSubgroup.addSubgroupOf (h.divLattice a)

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in
@[simp]
lemma map_divLattice_mem (z : h.divLattice a) : F a z ∈ L := z.prop

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in
/-- The chosen representative of a class in a⁻¹L / L lies in L only for the zero class. -/
lemma out_mem_iff_eq_zero (z : h.MulKernel a) : z.out.val ∈ L ↔ z = 0 := by
  conv_rhs => rw [← out_eq' z, eq_zero_iff]
  rfl

section

omit [IsDomain R] [Module.Finite ℤ R]

/-- For hermitian data `h` and the Riemann form `E` of `B`: `E(β u, w) = E(u, w) - E(u, β w)`, so
that `F β` behaves as one half of the identity. -/
lemma riemannForm_apply_beta_eq_sub (h : IsHermitianAction L B F β) (u w : V) :
    B.riemannForm (F β u) w = B.riemannForm u w - B.riemannForm u (F β w) := by
  -- Move `F β` across the form by adjointness, and use `star β = 1 - β`.
  simp [riemannForm, h.adjoint, h.star_eq_one_sub]
  ring

/-- For hermitian data `h`, the canonical multiplier of `F β` (`h.multiplier`) and `B` are
Appell–Humbert data (`New.IsAppellHumbert`). -/
lemma isAppellHumbert (h : IsHermitianAction L B F β) : IsAppellHumbert B h.multiplier := by
  grind [isAppellHumbert_canonicalMultiplier, riemannForm_apply_beta_eq_sub, IsHermitianAction,
    conj_re]

/-- Let `x` lie in the dual lattice of `B` (`E(x, l)` is an integer for `l ∈ L`, `E` the Riemann
form) and let `F (star a) y ∈ L`. Then the phase `exp (2πi E(F a x, y))` is `1`. -/
lemma riemannPhase_eq_one (h : IsHermitianAction L B F β) {a : R} (hx : x ∈ B.dualLattice)
    (hy : F (star a) y ∈ L) :
    B.riemannPhase (F a x) y = 1 := by
  -- By adjointness the exponent is `2πi` times the integer `B.riemannForm x (F (star a) y)`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, B.riemannForm x (F (star a) y) = n := hx _ hy
  have h_adj : B.riemannForm (F a x) y = n := by grind [riemannForm_def, h.adjoint, star_star]
  simp [h_adj, mul_comm _ (n : ℂ)]

/-- For `u, w ∈ L` the normalised translations by `u` and `w` compose to that by `u + w`: on `L`
the phase in their composition law is `1`. -/
lemma normShift_normShift_of_mem (h : IsHermitianAction L B F β) {u w : V} (hu : u ∈ L)
    (hw : w ∈ L) (g : V → ℂ) : h.normShift u (h.normShift w g) = h.normShift (u + w) g := by
  rw [h.isAppellHumbert.normalizedShift_normalizedShift h.riemannForm_apply_beta_eq_sub,
    h.riemannPhase_eq_one (h.riemannForm_integral u hu) (h.map_mem _ w hw), one_smul]

/-- Let `f` be fixed by the normalised translations by `a l`, `l ∈ L`. For `z ∈ a⁻¹ L`, the chosen
representative of the class of `z` in `a⁻¹ L / L` gives the same translate of `f` as `z`. -/
lemma normShift_map_out (h : IsHermitianAction L B F β) {a : R}
    (hf : ∀ l ∈ L, h.normShift (F a l) f = f) (z : h.divLattice a) :
    h.normShift (F a ((z : h.MulKernel a).out : V)) f = h.normShift (F a (z : V)) f := by
  -- the representative is `z + l` with `l ∈ L`, and the translation by `a l` fixes `f`
  obtain ⟨l, hl⟩ : ∃ l : L.toAddSubgroup.addSubgroupOf (h.divLattice a),
      (z : h.MulKernel a).out = z + l := mk_out_eq_add (L.toAddSubgroup.addSubgroupOf _) z
  have hz_mem : F a (z : V) ∈ L := z.property
  have hl_mem : ((l : h.divLattice a) : V) ∈ L := l.property
  rw [hl, AddSubgroup.coe_add, map_add,
    ← normShift_normShift_of_mem h hz_mem (h.map_mem a _ hl_mem), hf _ hl_mem]

/-- The canonical multiplier written with `B` and `F (star β)`, without the Riemann form: it equals
`exp (B x (F (star β) x) - B x x / 2)`. -/
lemma multiplier_eq_exp (h : IsHermitianAction L B F β) :
    h.multiplier x = exp (B x (F (star β) x) - B x x / 2) := by
  grind [canonicalMultiplier, h.isAppellHumbert.sub_eq_riemannForm, h.star_eq_one_sub, h.adjoint]

/-- Hermitian data stay hermitian data when `B` is multiplied by a positive integer `m`. -/
lemma nsmul (h : IsHermitianAction L B F β) {m : ℕ} (hm : m ≠ 0) :
    IsHermitianAction L (m • B) F β := by
  refine ⟨h.map_mem, fun x y ↦ ?_, fun x hx ↦ ?_, fun a x y ↦ ?_,
    (h.isAppellHumbert.nsmul m).le_dualLattice, h.star_eq_one_sub⟩
  · -- `m • B` is hermitian
    simp [← h.conj_symm]
  · -- `m • B` is positive definite
    simp [hm.pos, h.pos x hx]
  · -- `F (star a)` is adjoint to `F a` for `m • B`
    simp [h.adjoint]

end

variable [IsFullRankLattice L]

include h

/-! ### Finite kernels and their eigenvectors -/

/-- For hermitian data `h` and a full-rank lattice `L`, the kernel `a⁻¹ L / L` of multiplication by
`a ≠ 0` has order `det (F a) * conj (det (F a))`. -/
lemma card_mulKernel : Nat.card (h.MulKernel a) = (F a).det * conj (F a).det :=
  relIndex_comap_eq_det_mul_conj_det (h.map_mem a) (action_injective a)

instance : Fintype (h.MulKernel a) :=
  -- The index is `|det (F a)|²`, which is not zero as `F a` is injective.
  AddSubgroup.fintypeOfIndexNeZero (ne_of_apply_ne _ ((h.card_mulKernel a).trans_ne
    (by simp [det_eq_zero_iff_ker_ne_bot, ker_eq_bot, action_injective])))

/-- Let `h` be hermitian data and `a ≠ 0`. Let `f` be fixed by the normalised translations by `a l`,
`l ∈ L`, let `ξ` be a character of the finite kernel `a⁻¹ L / L`, and let
`s = ∑_k ξ(−k) • (normalised translate of f by a k.out)`, where `k.out` is the chosen
representative of the class `k`; the terms do not depend on that choice. For `y ∈ a⁻¹ L`, the
normalised translation by `a y` multiplies `s` by `ξ(y)`. -/
lemma normShift_sum_eq_char_smul (hf : ∀ l ∈ L, h.normShift (F a l) f = f)
    (ξ : AddChar (h.MulKernel a) ℂ) (y : h.divLattice a) {s : V → ℂ}
    (hs : s = ∑ k : h.MulKernel a, ξ (-k) • h.normShift (F a k.out) f) :
    h.normShift (F a y) s = ξ y • s := by
  -- Reindex the sum by `k ↦ y + k` and compare term by term.
  rw [hs, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (.addLeft ↑y) _ _ fun k ↦ ?_
  -- `y + k.out` represents `y + k`; its translate is that by `k.out` followed by that by `y`.
  have h_class : ((y + k.out : h.divLattice a) : h.MulKernel a) = y + k := by simp
  have h_term : h.normShift (F a ((y : h.MulKernel a) + k).out) f =
      h.normShift (F a y) (h.normShift (F a k.out) f) := by
    rw [← h_class, normShift_map_out h hf, AddSubgroup.coe_add, map_add,
      normShift_normShift_of_mem h (h.map_divLattice_mem a y) (h.map_divLattice_mem a k.out)]
  show h.normShift (F a y) (ξ (-k) • h.normShift (F a k.out) f) =
    ξ y • ξ (-(y + k)) • h.normShift (F a ((y : h.MulKernel a) + k).out) f
  rw [h_term, _root_.map_smul, smul_smul, ← ξ.map_add_eq_mul, neg_add, add_neg_cancel_left]

end IsHermitianAction

end New.ThetaTori

end HermitianAction

/-!
## Gauss sums and the mean of the Poincaré kernel

Here `K = h.isAppellHumbert.poincareSeries` is the Poincaré kernel for the multiplier
`h.multiplier`, and `New.quotMean` is the mean over `V / L` (total mass one).
-/

namespace New.ThetaTori.IsHermitianAction

open Complex ComplexConjugate Matrix Module MeasureTheory ComplexOrder QuotientAddGroup Fintype Fock

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
  (h : IsHermitianAction L B F β) {x y : V}

/-- The fourth power of a Gauss sum is real. Let `h` be hermitian data, `κ ≠ 0`, and let `q` be a
function on the finite group `κ⁻¹ L / L` with `q z = exp (B x (F r x))` for every lift `x ∈ κ⁻¹ L`
of `z`. Then the sums of `q` and of its complex conjugate have the same fourth power. -/
lemma sum_conj_pow_four_eq_sum_pow_four [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]
    {κ r : R} [NeZero κ] (q : h.MulKernel κ → ℂ)
    (hq : ∀ x : h.divLattice κ, q x = exp (B x (F r x))) :
    (∑ z : h.MulKernel κ, conj (q z)) ^ 4 = (∑ z : h.MulKernel κ, q z) ^ 4 := by
  -- With `N` the order of the group, `q z ^ N ^ 2 = 1`, so `conj (q z) = q z ^ (N ^ 2 - 1)`. Write
  -- `N ^ 2 - 1` as a sum of four squares; the quaternion matrix `M` with `M Mᵀ = N ^ 2 - 1`
  -- permutes the quadruples `p`, and it turns the product of the `q (p i)` into its
  -- `(N ^ 2 - 1)`-th power.
  set N : ℕ := card (h.MulKernel κ) with hN
  have q_pow (z : h.MulKernel κ) : q z ^ N ^ 2 = 1 := by
    obtain ⟨x, rfl⟩ := mk_surjective z
    -- Both `N • x` and `0` are lifts of `0`.
    have h_one : exp (B (N • x) (F r (N • x))) = 1 := by
      simpa [hN, hq, ← mk_zero] using (hq (N • x)).symm
    simpa [hq, sq, ← exp_nsmul, pow_mul] using h_one
  have q_conj (z : h.MulKernel κ) : conj (q z) = q z ^ (N ^ 2 - 1) := by
    -- `q z` is a root of unity, so its conjugate is its inverse `q z ^ (N ^ 2 - 1)`
    have h_mul : q z ^ (N ^ 2 - 1) * q z = 1 := by simpa [pow_sub_one_mul, hN] using q_pow z
    rw [← inv_eq_conj (norm_eq_one_of_pow_eq_one (q_pow z) (by simp [hN])),
      inv_eq_of_mul_eq_one_left h_mul]
  obtain ⟨a, b, c, d, h_sq⟩ := (N ^ 2 - 1).sum_four_squares
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![(a : ℤ), b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]
  -- On a group killed by `N`, `M Mᵀ = N ^ 2 - 1` acts as `-1`, so `-Mᵀ` is a right inverse of `M`.
  have M_surj : Function.Surjective fun p : Fin 4 → h.MulKernel κ ↦ M • p := by
    refine fun p ↦ ⟨-Mᵀ • p, funext fun j ↦ ?_⟩
    calc (M • -Mᵀ • p) j = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • -p j := by
          fin_cases j <;> simp [M, Fin.sum_univ_four] <;> module
      -- `↓`: rewrite by `h_sq` before simp takes the sum of squares apart
      _ = p j := by simp [↓h_sq, hN, sq, sub_nsmul, NeZero.one_le, mul_smul]
  have prod_M (p : Fin 4 → h.MulKernel κ) : ∏ i, q (p i) ^ (N ^ 2 - 1) = ∏ i, q ((M • p) i) := by
    obtain ⟨y, rfl⟩ := mk_surjective.comp_left p
    -- Expand both exponents; since `Mᵀ M = N ^ 2 - 1` as well, the mixed terms cancel.
    simp [← mk_zsmul, ← mk_add, hq, ← h_sq, ← Complex.exp_nsmul, ← exp_sum, M, Fin.sum_univ_four]
    grind
  simp only [q_conj, sum_pow, prod_M]
  exact Finset.sum_bijective (fun p ↦ M • p) (Finite.surjective_iff_bijective.mp M_surj)
    (by simp) (by simp)

include h

/-- For hermitian data `h` and `x, y ∈ L`, the number `B x y - B y x` lies in `2 π i ℤ`, so adding
it does not change an exponential: `s = t + B x y - B y x` gives `exp s = exp t`. -/
lemma exp_eq_of_mem_lattice {s t : ℂ} (hx : x ∈ L) (hy : y ∈ L) (hst : s = t + B x y - B y x) :
    exp s = exp t := by
  grind [exp_eq_exp_iff_exists_int, h.riemannForm_integral, h.isAppellHumbert.sub_eq_riemannForm,
    ofReal_intCast]

/-- For hermitian data `h`, the Poincaré kernel `K` (`h.isAppellHumbert.poincareSeries`) under
translation of its first argument by a lattice vector `l`:
`K(x + l, y) = χ(l)⁻¹ exp (-(B l x + B l l / 2)) K(x, y)`, with `χ = h.multiplier`. -/
lemma poincareSeries_add (l : V) (hl : l ∈ L) :
    h.isAppellHumbert.poincareSeries (x + l) y =
      (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareSeries x y := by
  -- Shift the summation index by `l`; each term then changes by the same factor.
  calc
    _ = ∑' m : L, h.isAppellHumbert.poincareTerm (x + l) y (m + ⟨l, hl⟩) :=
      ((Equiv.addRight (⟨l, hl⟩ : L)).tsum_eq _).symm
    _ = ∑' m : L,
        (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareTerm x y m := by
      refine tsum_congr fun m ↦ ?_
      simp [IsAppellHumbert.poincareTerm, h.isAppellHumbert.semicharacter, hl, ← exp_add, field]
      -- what remains is an identity of exponents, with `B u v - B v u` written by the Riemann form
      grind [h.isAppellHumbert.sub_eq_riemannForm]
    _ = _ := tsum_mul_left

/-- For hermitian data `h`, the function `x ↦ K(ā (x + w), a (x + w))` is continuous and
`L`-periodic, where `K` is the Poincaré kernel and `ā = star a`. -/
lemma isContPeriodic_poincareSeries [IsFullRankLattice L] (a : R) (w : V) :
    IsContPeriodic L.toAddSubgroup fun x : V ↦
      h.isAppellHumbert.poincareSeries (F (star a) (x + w)) (F a (x + w)) := by
  obtain ⟨-, h_cont, h_theta, -⟩ := h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    h.pos
  refine ⟨by fun_prop, fun l hl x ↦ ?_⟩
  -- Both arguments move by lattice vectors: use `poincareSeries_add` in the first, the theta
  -- relation in the second. As `star a` is adjoint to `a`, the two factors of automorphy cancel.
  simp only [add_rotate l, map_add _ (x + w), h.poincareSeries_add, (h_theta _).2, h.map_mem _ l hl]
  simp [canonicalMultiplier, riemannForm, action_comm, h.adjoint, exp_neg, exp_add, field]

/-- For hermitian data `h` and `κ = c - star c`, let `α = star β * κ - c`. On `κ⁻¹ L` the number
`exp (B x (F (κ * α) x))` depends only on the class of `x` modulo `L`. -/
private lemma exp_mul_sub_eq_of_sub_mem {c κ : R} (hκ : κ = c - star c) (x : h.divLattice κ)
    (y : V) (hxy : (x : V) - y ∈ L) :
    exp (B x (F (κ * (star β * κ - c)) x)) = exp (B y (F (κ * (star β * κ - c)) y)) := by
  -- the two exponents differ by `B u v - B v u` for two lattice vectors `u`, `v`
  have h_mem : F (star β * κ - c) (F κ x - F (β * κ) ((x : V) - y)) ∈ L :=
    h.map_mem _ _ (sub_mem x.property (h.map_mem (β * κ) _ hxy))
  refine h.exp_eq_of_mem_lattice hxy h_mem ?_
  simp [hκ, h.adjoint, action_comm, h.star_eq_one_sub]
  ring

variable [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]

-- `seal Finset.sum` keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For hermitian data `h` and `κ = c - star c ≠ 0`, with `α = star β * κ - c`: the Poincaré
kernel `K(c̄ x, c x)` is the sum over `l ∈ L` of the Gauss sums
`∑ z, exp (B z (F (κ α) z)) * exp (B w (F (κ c) w))`, `w = l + x + z`, over representatives `z` of
`κ⁻¹ L / L`. -/
private lemma hasSum_poincareSeries_mulKernel {c κ : R} [NeZero κ] (hκ : κ = c - star c) (x : V) :
    HasSum (fun l : L ↦ ∑ z : h.MulKernel κ,
        exp (B z.out (F (κ * (star β * κ - c)) z.out)) *
          exp (B ((l : V) + x + z.out) (F (κ * c) ((l : V) + x + z.out))))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) := by
  obtain ⟨h_summable, -, -, -, -⟩ := h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    h.pos
  -- `(l, z) ↦ z.out + l` identifies `L × κ⁻¹ L / L` with `κ⁻¹ L` (representatives of the classes)
  let e_rep : L × h.MulKernel κ ≃ h.divLattice κ :=
    ((preimageMkEquivAddSubgroupProdSet (L.toAddSubgroup.addSubgroupOf (h.divLattice κ))
        Set.univ).trans
      (.prodCongr (L.toAddSubgroup.addSubgroupOfEquivOfLe (h.map_mem κ)).toEquiv
        (Equiv.Set.univ _))).symm.trans (Equiv.Set.univ _)
  -- and multiplication by `κ` identifies `κ⁻¹ L` with `L`
  let e_mul : h.divLattice κ ≃ L :=
    (LinearEquiv.ofInjectiveEndo _ (action_injective κ)).subtypeEquivOfSubtype
  -- the series of `K(c̄ x, c x)`, reindexed by `(l, z) ↦ κ (z.out + l)`, summed over the fibres
  have h_reindexed : HasSum (fun p : L × h.MulKernel κ ↦
      h.isAppellHumbert.poincareTerm (F (star c) x) (F c x) (e_mul (e_rep p)))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) :=
    (e_rep.trans e_mul).hasSum_iff.mpr (h_summable _ _).hasSum
  refine h_reindexed.prod_fiberwise fun l ↦ (hasSum_fintype _).congr_fun fun z ↦ ?_
  -- The term of index `κ w`, `w = z.out + l`, is `exp (B w (F (κ α) w)) * exp (B v (F (κ c) v))`,
  -- `v = w + x`: compare the exponents.
  change h.isAppellHumbert.poincareTerm _ _ ⟨F κ (z.out + l), _⟩ = _
  -- `↓`: apply the class invariance of the Gauss factor before simp unfolds the exponentials
  simp [↓h.exp_mul_sub_eq_of_sub_mem hκ _ (z.out + l), ← exp_add, h.multiplier_eq_exp, ← exp_sub,
    hκ, h.adjoint, action_comm, IsAppellHumbert.poincareTerm]
  grind

/-- Let `h` say that `B` is a positive definite hermitian form whose Riemann form is integral on the
full-rank lattice `L`, and that `F` is an action of `R` preserving `L` with `F (star a)` adjoint to
`F a` and `star β = 1 - β`. Let `K(x, y) = ∑_{l ∈ L} exp(B(x, y - x + l) - B(l, y) - B(l,
l)/2) / χ(l)` be the Poincaré series of the Appell–Humbert data `h.isAppellHumbert`, and let
`κ = c - star c` be non-zero. Then the mean over `V / L` of `x ↦ K(c̄ x, c x)`, where `c̄ = star c`,
times the complex conjugate of the determinant of `F c̄` on `V`, has a real fourth power. -/
lemma isSelfAdjoint_quotMean_pow (c : R) {κ : R} [NeZero κ] (hκ : κ = c - star c) :
    IsSelfAdjoint
      ((quotMean L.toAddSubgroup
          (fun x : V ↦ h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) *
        conj (F (star c)).det) ^ 4) := by
  -- Write the terms of the series as `l = κ z`, `z ∈ κ⁻¹ L`. Unfolding turns the mean into a Gauss
  -- sum over `h.MulKernel κ` times a Gaussian integral over `V`, divided by the covolume of `L`.
  -- The integral is `1 / conj (det (M κ) * det c̄)`, with `M κ` the matrix of `B x (κ y)`; the
  -- Gauss sum and `det (M κ)` have real fourth powers.
  borelize V
  -- `μ` is Lebesgue measure on `V` in the coordinates `e` of a basis `b`, divided by `π ^ dim V`.
  let b : Basis (Fin (finrank ℂ V)) ℂ V := finBasis ℂ V
  let e : (Fin (finrank ℂ V) → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
  let μ : Measure V := (normalizedVolume _).map e
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have : IsFiniteMeasure (L.toAddSubgroup.quotMeasure μ) :=
    isFiniteMeasure_addOrbitMeasure μ isCocompact_of_isFullRankLattice
  -- `M a` is the matrix of the form `(x, y) ↦ B x (a y)` in the basis `b`.
  let M (a : R) : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    (.pi (fun i ↦ B (b i)) ∘ₗ (F a).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).toMatrix'
  have M_adj (a : R) : (M a)ᴴ = M (star a) := by ext; simp [M, e, ← h.conj_symm, h.adjoint]
  have M_form (a : R) (x : Fin (finrank ℂ V) → ℂ) :
      star x ⬝ᵥ M a *ᵥ x = conj (B (F a (e x)) (e x)) := by
    simp [M, e, dotProduct, ← h.conj_symm]
  have M_mul : M (κ * star c) = M κ * (F (star c)).toMatrix b b := by
    -- `F (κ c̄) = F κ ∘ F c̄`, and the matrix of a composite is the product
    refine .trans ?_ (LinearMap.toMatrix'_mul ..)
    ext; simp [M, e]
  -- Since `κ c̄ + κ̄ c = κ̄ κ`, this hermitian form is `B (κ x) (κ x)`.
  have h_pos : ((M (κ * star c))ᴴ + (M (κ * star c))ᴴᴴ).PosDef := by
    refine .of_dotProduct_mulVec_pos (isHermitian_add_transpose_self _) fun x _ ↦ ?_
    have hx : F κ (e x) ≠ 0 := by simpa [map_eq_zero_iff, action_injective]
    refine (zero_lt_real.mpr (h.pos _ hx)).trans_eq ?_
    simp [re_eq_add_conj, h.adjoint, ← h.conj_symm, M_adj, M_form, hκ, add_mulVec]
    ring
  obtain ⟨h_det_M, h_det_c⟩ : (M κ).det ≠ 0 ∧ (F (star c)).det ≠ 0 := by
    simpa [M_mul, and_comm] using IsAccretive.det_ne_zero h_pos
  -- `M κ` is skew-hermitian, as `κ̄ = -κ`.
  have h_real : conj (M κ).det ^ 4 = (M κ).det ^ 4 := by
    have h_star : star κ = -κ := by rw [hκ, star_sub, star_star, neg_sub]
    have h_skew : (M κ)ᴴ = -M κ := by rw [M_adj, h_star]; ext; simp [M]
    have h_four : (M κ)ᴴ ^ 4 = M κ ^ 4 := by rw [h_skew, Even.neg_pow (by decide)]
    simpa [det_pow] using congrArg det h_four
  -- `g c` is the Gaussian, and `g α` below gives the terms of the Gauss sum.
  let g (a : R) (x : V) : ℂ := exp (B x (F (κ * a) x))
  have h_gauss : ∫ x, g c x ∂μ = (conj (M κ).det)⁻¹ * (conj (F (star c)).det)⁻¹ := by
    -- This is `integral_gauss` for `(M (κ * star c))ᴴ = -M (κ * c)`.
    refine .trans ?_ ((integral_gauss h_pos 0).trans (by simp [M_mul]))
    simp (disch := fun_prop) [μ, integral_map, g, ← h.conj_symm, M_adj, M_form, hκ]
  have h_gauss_ne : ∫ x, g c x ∂μ ≠ 0 := by simp [h_gauss, h_det_M, h_det_c]
  have h_intg (z : V) (c' : ℂ) : Integrable (fun x ↦ c' * g c (x + z)) μ :=
    ((Integrable.of_integral_ne_zero h_gauss_ne).comp_add_right z).const_mul c'
  let α : R := star β * κ - c
  have h_sum (x : V) : HasSum (fun l : L ↦ ∑ z : h.MulKernel κ, g α z.out * g c (l + x + z.out))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) :=
    h.hasSum_poincareSeries_mulKernel hκ x
  -- Unfold: the mean of a sum over `L` is the integral over `V` divided by the covolume.
  rw [quotMean_tsum_eq_integral _ μ (integrable_finsetSum _ fun _ _ ↦ h_intg ..)
    (by simpa using h.isContPeriodic_poincareSeries c 0) h_sum]
  have h_sum_real :
      (∑ z : h.MulKernel κ, conj (g α z.out)) ^ 4 = (∑ z : h.MulKernel κ, g α z.out) ^ 4 :=
    -- on `κ⁻¹ L` the factor `g α` depends only on the class modulo `L`
    h.sum_conj_pow_four_eq_sum_pow_four (fun z ↦ g α z.out) fun x ↦
      h.exp_mul_sub_eq_of_sub_mem hκ _ x (eq_iff_sub_mem.mp (out_eq' (x : h.MulKernel κ)))
  -- Each translated Gaussian has the integral `h_gauss`, so the integral of the sum is the Gauss
  -- sum times that integral.
  have h_int_sum : ∫ x, ∑ z : h.MulKernel κ, g α z.out * g c (x + z.out) ∂μ =
      (∑ z : h.MulKernel κ, g α z.out) * ∫ x, g c x ∂μ := by
    rw [integral_finsetSum _ fun z _ ↦ h_intg z.out (g α z.out), Finset.sum_mul]
    simp [integral_const_mul, integral_add_right_eq_self (g c)]
  -- `conj (det c̄)` cancels; the covolume is real, and the Gauss sum and `det (M κ)` have real
  -- fourth powers.
  rw [h_int_sum, h_gauss, smul_mul_assoc, mul_assoc, inv_mul_cancel_right₀ (by simpa using h_det_c)]
  simp [IsSelfAdjoint, mul_pow, h_sum_real, h_real]

end New.ThetaTori.IsHermitianAction

end

end GrhPort5

-- Lib.Shimura.GoodReduction.MultiplicativeNorm
section GrhPort6

/-!
# Good reduction of theta tori from shift bounds on kernels of multiplications

The file gives a criterion for the main condition of good reduction of a torus `V / L` with
multiplications `New.ThetaTori.IsHermitianAction`. The condition
(`New.ThetaTori.HasMultiplicativeNorm`) is that the sup norm of sizes of theta functions is
multiplicative at the valuation `v`. The tool is a shift bound: `A.HasShiftBound v w C` (`w` has
the constant `C` in degree `A`) says `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of theta
functions of degree `A` and all torsion points `y`. Constants are obtained on the kernels of
multiplications `c` and descend along `c`, which gives multiplicativity.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction.hasShiftBound_one_of_ker`: under arithmetic conditions on `c`,
  its kernel has the constant `1`.
* `New.ThetaTori.IsHermitianAction.hasShiftBound_of_torsionAction`,
  `New.ThetaTori.IsHermitianAction.eventually_hasShiftBound`: a constant descends along `c`; some
  constant exists.
* `New.ThetaTori.IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound`: if such `c`
  have arbitrarily small inverses, `New.ThetaTori.HasMultiplicativeNorm` holds.
* `New.ThetaTori.hasMultiplicativeNorm_of_expanding`: the multiplicative norm from arithmetic
  conditions on `R`, `B` and `p`.
* `New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one`: let `v` be a valuation on `ℂ`
  whose valuation ring receives `𝓞 E` compatibly with `Φ v₀`, over a prime that is good for `D`.
  Then a theta torus has good reduction for `v`, and the order of `D.dualTorsion` is a unit.

Notions from other files:
* `New.ThetaTori.IsHermitianAction.multiplier`: The canonical multiplier x ↦ exp(πi E(βx, x)) of the
  hermitian data, where E is the Riemann form of B.
* `New.ThetaTori.HasGoodReduction`: a polarisation whose dual lattice is mapped into the lattice by
  a `v`-unit, a level `r > 1` that is a `v`-unit, and a multiplicative sup norm of theta functions
  on the torsion points.

## Relation to the literature

Known result: Good reduction of unitary PEL abelian varieties, in analytic form without toric
degeneration. Suppose a torus with polarisation prime to p has non-unit multipliers that expand
arbitrarily, divide a power of p and are prime to their conjugates, and whose conjugates have unit
determinant on the Lie algebra. Then the supremum of a valuation of theta values at torsion points
is multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res.
Lett. 18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math.
Soc. 5 (1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for
abelian varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).
-/

/-!
## Shift bounds on kernels of multiplications and the multiplicative norm

Conventions: `h.normShift x` is translation of functions by `x` with the factor of automorphy of
`B`, divided by the multiplier `h.multiplier x`; `h.MulKernel c` is `c⁻¹ L / L`. The size
`New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is `v (exp (-B x x / 2) * f x)`.
`New.ThetaTori.LatticeForm.sizes` is the set of sizes of theta functions of a given degree `B`, for
every multiplier `χ` such that `(B, χ)` is of ample type (`New.ThetaTori.IsAmpleType`:
Appell–Humbert data with positive Riemann form, `χ` of finite order on `L`).
-/

namespace New.ThetaTori.IsHermitianAction

open MeasureTheory Complex NNReal Function Finset LinearMap Ideal Filter FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

/-- The action of `a` on the points of `V` of finite order modulo `L`: `x ↦ F a x`, again of finite
order because `F a` preserves `L`. -/
abbrev torsionAction (a : R) (x : torsionPoints L) : torsionPoints L :=
  ⟨F a x, x.2.imp (by grind [IsHermitianAction])⟩

include h

/-! ### Normalised translations, sizes and torsion points -/

section

omit [IsDomain R] [IsFullRankLattice L]

/-- The commutator of the normalised translations by `x` and `y` is `exp (2 π i E(x, y))`, where
`E` is the Riemann form of `B`. -/
lemma normShift_comm (x y : V) :
    h.normShift x (h.normShift y f) = B.riemannPhase x y • h.normShift y (h.normShift x f) := by
  -- unfolded, both sides are the phase and two multipliers times `thetaShift y (thetaShift x f)`
  simp [normalizedShift, h.isAppellHumbert.thetaShift_comm x]
  module

lemma multiplier_sq (l : V) (hl : l ∈ L) : h.multiplier l ^ 2 = 1 :=
  h.isAppellHumbert.exp_riemannForm_pow_eq_one (nsmul_mem (h.map_mem β l hl) 1) (nsmul_mem hl 1)

lemma isAmpleType : IsAmpleType B h.multiplier where
  isAppellHumbert := h.isAppellHumbert
  isPosRiemann := isPosRiemann_of_re_pos h.pos
  finite_order := ⟨2, two_ne_zero, h.multiplier_sq⟩

/-- The size of `f` at the sum of torsion points `x` and `w` is the valuation of the value at `0` of
the normalised translate of `f` by `w` and then by `x`. -/
lemma sizeAt_add (x w : torsionPoints L) :
    B.sizeAt v f (x + w) = v (h.normShift x (h.normShift w f) 0) := by
  -- The normalising factors `h.multiplier x` and `h.multiplier w` have valuation 1 by
  -- `valuation_exp_riemannForm`.
  rw [← h.isAppellHumbert.sizeAt_thetaShift]
  simp [normalizedShift, LatticeForm.sizeAt,
    h.isAppellHumbert.valuation_exp_riemannForm (h.torsionAction β _), canonicalMultiplier]

lemma sizeAt_eq_normShift (x : torsionPoints L) : B.sizeAt v f x = v (h.normShift x f 0) := by
  simpa [normalizedShift, canonicalMultiplier] using h.sizeAt_add x 0

end

variable [Module.Finite ℤ R]

/-- A point `a` of `c⁻¹ L` (the vectors that `F c` maps into `L`) has finite order modulo `L`. -/
lemma mem_torsionPoints (a : h.divLattice c) : (a : V) ∈ torsionPoints L := by
  -- the index of `L` in `c⁻¹ L` is the order of the finite group `c⁻¹ L / L`
  exact ⟨L.toAddSubgroup.relIndex (h.divLattice c), (Nat.card_pos (α := h.MulKernel c)).ne',
    L.toAddSubgroup.nsmul_relIndex_mem a.prop⟩

/-- For `c ≠ 0`, multiplication by `c` maps the points of finite order modulo `L` onto
themselves. -/
lemma torsionAction_surjective (c : R) [NeZero c] : Surjective (h.torsionAction c) := by
  rintro ⟨y, n, hn, hy⟩
  -- The preimage is `x = (F c).inverse y`. Since `F c (n • x) = n • y ∈ L`, the point `n • x` is
  -- torsion by `mem_torsionPoints`, and hence so is `x`.
  have hnx : n • (F c).inverse y ∈ h.divLattice c := by simp_all [divLattice]
  obtain ⟨m, hm, hmx⟩ : ∃ m ≠ (0 : ℕ), m • n • (F c).inverse y ∈ L :=
    h.mem_torsionPoints ⟨n • (F c).inverse y, hnx⟩
  have hmnx : (m * n) • (F c).inverse y ∈ L := by rwa [mul_smul]
  exact ⟨⟨(F c).inverse y, m * n, mul_ne_zero hm hn, hmnx⟩, Subtype.ext (by simp)⟩

omit [IsFullRankLattice L] [NeZero d] in
/-- Let `d = star c`. Translating `f ∘ F c ∘ (F d)⁻¹` by `d w` gives the translate of `f` by `c w`,
composed with `F c ∘ (F d)⁻¹`. -/
lemma normShift_comp_inverse_eq (hd : star c = d) (w : V) (f : V → ℂ) :
    h.normShift (F d w) (f ∘ F c ∘ (F d).inverse) =
      h.normShift (F c w) f ∘ F c ∘ (F d).inverse := by
  ext
  simp [normalizedShift, riemannForm, h.adjoint, action_comm, ← hd, canonicalMultiplier,
    thetaShift_apply]

/-! ### The theta identity and the kernel of a multiplication -/

/-- The averaged pull-back along `c` and `d`: the operator sending `t : V → ℂ` to the sum, over the
classes `z` of `d⁻¹ L / L` (with chosen representatives `z.out`), of the normalised translates of
`t ∘ F c ∘ (F d)⁻¹` by `d z`. -/
private noncomputable def averagedPullback (c d : R) [NeZero d] : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (∑ z : h.MulKernel d, h.normShift (F d z.out)) ∘ₗ funLeft ℂ ℂ (F c ∘ (F d).inverse)

private lemma averagedPullback_apply {c d : R} [NeZero d] (t : V → ℂ) :
    h.averagedPullback c d t =
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) :=
  rfl

/-- Let `d = star c`. The averaged pull-back of a theta function with the canonical multiplier is
again one. -/
private lemma averagedPullback_mem_thetaSpace (hd : star c = d) {t : V → ℂ}
    (ht : t ∈ B.thetaSpace h.multiplier) :
    h.averagedPullback c d t ∈ B.thetaSpace h.multiplier := by
  -- The pull-back `t ∘ F c ∘ (F d)⁻¹` is fixed by the normalised translations by `d L`, so a
  -- translation by `d x ∈ L` only permutes the terms of the sum over the kernel of `d`.
  obtain ⟨t_diff, t_fixed⟩ : Differentiable ℂ t ∧ ∀ l ∈ L, h.normShift l t = t :=
    mem_thetaSpace_iff_normalizedShift.mp ht
  have pullback_fixed (l : V) (hl : l ∈ L) :
      h.normShift (F d l) (t ∘ F c ∘ (F d).inverse) = t ∘ F c ∘ (F d).inverse := by
    rw [h.normShift_comp_inverse_eq hd l t, t_fixed _ (h.map_mem c l hl)]
  rw [mem_thetaSpace_iff_normalizedShift]
  constructor
  · simp [averagedPullback, normalizedShift, canonicalMultiplier, funLeft]
    fun_prop
  · refine (action_isInvertible (F := F) d).surjective.forall.mpr fun x hx ↦ ?_
    simpa [averagedPullback, funLeft] using
      h.normShift_sum_eq_char_smul d pullback_fixed 1 ⟨x, hx⟩ rfl

/-- Let `d = star c`, and let `c` and `d` act as the identity on the dual lattice modulo `L`. For
`a` in the dual lattice and a theta function `t` with the canonical multiplier, the averaged
pull-back of the normalised translate of `t` by `a` is the normalised translate by `a` of the
averaged pull-back of `t`. -/
private lemma averagedPullback_normShift_of_mem_dualLattice (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    {a : V} (ha : a ∈ B.dualLattice) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) :
    h.averagedPullback c d (h.normShift a t) = h.normShift a (h.averagedPullback c d t) := by
  -- On theta functions `normShift y` equals `normShift a` whenever `y - a ∈ L`, as for `y = c a`
  -- and `y = d a`. In between, `normShift (c a)` passes through the pull-back as `normShift (d a)`,
  -- which commutes with the terms of the sum.
  have shift_eq (y : V) (hy : y - a ∈ L) {s : V → ℂ} (hs : s ∈ B.thetaSpace h.multiplier) :
      h.normShift y s = h.normShift a s := by
    have s_fixed : h.normShift (y - a) s = s :=
      (mem_thetaSpace_iff_normalizedShift.mp hs).2 _ hy
    have phase : B.riemannPhase (F β a) (y - a) = 1 :=
      h.riemannPhase_eq_one ha (h.map_mem (star β) _ hy)
    calc h.normShift y s = h.normShift (a + (y - a)) s := by rw [add_sub_cancel]
      _ = h.normShift a (h.normShift (y - a) s) := by
        simp only [normShift, h.isAppellHumbert.normalizedShift_normalizedShift
          h.riemannForm_apply_beta_eq_sub,
          phase, one_smul]
      _ = h.normShift a s := by rw [s_fixed]
  have phase_one (z : h.MulKernel d) : B.riemannPhase (F d a) (F d z.out) = 1 := by
    refine h.riemannPhase_eq_one ha ?_
    rw [star_eq_iff_star_eq.mp hd]
    exact h.map_mem c _ (h.map_divLattice_mem d z.out)
  set s : V → ℂ := t ∘ F c ∘ (F d).inverse
  have pull : h.normShift (F c a) t ∘ F c ∘ (F d).inverse = h.normShift (F d a) s :=
    (h.normShift_comp_inverse_eq hd a t).symm
  have term_comm (z : h.MulKernel d) :
      h.normShift (F d z.out) (h.normShift (F d a) s) =
        h.normShift (F d a) (h.normShift (F d z.out) s) := by
    rw [h.normShift_comm (F d a), phase_one z, one_smul]
  calc h.averagedPullback c d (h.normShift a t)
    _ = h.averagedPullback c d (h.normShift (F c a) t) := by rw [shift_eq _ (hc_dual a ha) ht]
    _ = h.normShift (F d a) (h.averagedPullback c d t) := by
      rw [averagedPullback_apply, averagedPullback_apply, LinearMap.sum_apply, LinearMap.sum_apply,
        map_sum, pull]
      exact Finset.sum_congr rfl fun z _ ↦ term_comm z
    _ = h.normShift a (h.averagedPullback c d t) :=
      shift_eq _ (hd_dual a ha) (h.averagedPullback_mem_thetaSpace hd ht)

/-- Let `d = star c`, and let `c` and `d` act as the identity on the dual lattice modulo `L`. The
averaged pull-back acts on the theta functions with the canonical multiplier as a scalar. -/
private lemma exists_averagedPullback_eq_smul (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L) :
    ∃ μ : ℂ, ∀ t ∈ B.thetaSpace h.multiplier, h.averagedPullback c d t = μ • t := by
  -- Schur's lemma: on theta functions the operator commutes with the twisted translations by the
  -- dual lattice, because `h.normShift a` is a non-zero multiple of the twisted translation by `a`.
  let Q : Module.End ℂ (B.thetaSpace h.multiplier) :=
    (h.averagedPullback c d).restrict fun _ ht ↦ h.averagedPullback_mem_thetaSpace hd ht
  have Q_commute : ∀ a : B.dualLattice, Commute (h.isAppellHumbert.thetaShiftEnd a) Q := by
    rintro ⟨a, ha⟩
    refine LinearMap.ext fun t ↦ Subtype.ext ?_
    show B.thetaShift a (h.averagedPullback c d t) = h.averagedPullback c d (B.thetaShift a t)
    have shift_eq_smul (s : V → ℂ) : h.normShift a s = (h.multiplier a)⁻¹ • B.thetaShift a s := rfl
    have multiplier_ne : (h.multiplier a)⁻¹ ≠ 0 := by simp [canonicalMultiplier]
    have scaled : (h.multiplier a)⁻¹ • h.averagedPullback c d (B.thetaShift a t) =
        (h.multiplier a)⁻¹ • B.thetaShift a (h.averagedPullback c d t) := by
      have commutes : h.averagedPullback c d (h.normShift a t) =
          h.normShift a (h.averagedPullback c d t) :=
        h.averagedPullback_normShift_of_mem_dualLattice hd hc_dual hd_dual ha t.prop
      rwa [shift_eq_smul, shift_eq_smul, map_smul] at commutes
    exact (smul_right_injective (V → ℂ) multiplier_ne scaled).symm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, Q = μ • 1 :=
    h.isAppellHumbert.schur_lemma (hp := h.isAmpleType.isPosRiemann) Q_commute
  refine ⟨μ, fun t ht ↦ ?_⟩
  have Q_apply : Q ⟨t, ht⟩ = μ • ⟨t, ht⟩ := by
    rw [hμ, LinearMap.smul_apply, Module.End.one_apply]
  simpa [Q] using congrArg Subtype.val Q_apply

/-- Let `d = star c` with `c` and `d` non-zero, and let `c` and `d` act as the identity on the dual
lattice modulo `L`. There is a number `μ` such that (a) `μ` is the order of `d⁻¹ L / L` times the
mean over `V / L` of `x ↦ K(d x, c x)`, with `K` the Poincaré kernel (a sum over `L`, a theta
function with the canonical multiplier in its second variable, of mean `1` on the diagonal); (b) for
every theta function `t` with the canonical multiplier, the sum over `z ∈ d⁻¹ L / L` (with chosen
representatives `z.out`) of the normalised translates of `t ∘ F c ∘ (F d)⁻¹` by `d z` is `μ • t`. -/
lemma exists_sum_normShift_eq_smul (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L) :
    ∃ μ : ℂ,
      (Nat.card (h.MulKernel d) : ℂ) *
          quotMean L.toAddSubgroup (fun x : V ↦ h.isAppellHumbert.poincareSeries (F d x) (F c x)) =
          μ ∧
      ∀ t ∈ B.thetaSpace h.multiplier,
        (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  -- The averaged pull-back is a scalar `μ` on theta functions. Testing it on the Poincaré series
  -- and taking the mean over `V / L` computes `μ`.
  obtain ⟨μ, pullback_eq⟩ := h.exists_averagedPullback_eq_smul hd hc_dual hd_dual
  have identity (t : V → ℂ) (ht : t ∈ B.thetaSpace h.multiplier) :
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t :=
    pullback_eq t ht
  refine ⟨μ, ?_, identity⟩
  subst hd
  -- the kernel is a theta function of its second variable, with mean `(h.multiplier 0)⁻¹` on the
  -- diagonal
  obtain ⟨-, -, kern_mem, kern_mean, -⟩ :=
    h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean h.pos
  set K : V → V → ℂ := h.isAppellHumbert.poincareSeries
  let G : V → ℂ := fun x ↦ K (F (star c) x) (F c x)
  -- for `t = K (d x)`, at the point `d x`, the term `z` of the sum is `G (x + z)`
  have sum_G (x : V) :
      ∑ z : h.MulKernel (star c), G (x + z.out) = μ * K (F (star c) x) (F (star c) x) := by
    have term (z : h.MulKernel (star c)) :
        h.normShift (F (star c) z.out) (K (F (star c) x) ∘ F c ∘ (F (star c)).inverse)
          (F (star c) x) = G (x + z.out) := by
      simp [G, K, normalizedShift, h.poincareSeries_add, h.adjoint, mul_assoc, thetaShift_apply]
    simpa [term] using congrFun (identity _ (kern_mem (F (star c) x))) (F (star c) x)
  -- the mean of the diagonal does not change under pull-back along `d`
  have diag_pullback : quotMean L.toAddSubgroup (fun x ↦ K (F (star c) x) (F (star c) x)) =
      quotMean L.toAddSubgroup (fun x ↦ K x x) := by
    simpa using quotMean_comp L.toAddSubgroup (F (star c)) (h.isContPeriodic_poincareSeries 1 0)
      (h.map_mem _) (action_isInvertible _).surjective
  -- and `h.multiplier 0 = 1`
  have diag_mean : quotMean L.toAddSubgroup (fun x ↦ K x x) = 1 := by
    simpa [canonicalMultiplier] using kern_mean
  have G_periodic : IsContPeriodic L.toAddSubgroup G := by
    simpa [G, K] using h.isContPeriodic_poincareSeries c 0
  calc (Nat.card (h.MulKernel (star c)) : ℂ) * quotMean L.toAddSubgroup G
    _ = ∑ _ : h.MulKernel (star c), quotMean L.toAddSubgroup G := by simp
    _ = ∑ z : h.MulKernel (star c), quotMean L.toAddSubgroup fun x ↦ G (x + z.out) :=
      sum_congr rfl fun z _ ↦ (quotMean_translate G_periodic _).symm
    _ = quotMean L.toAddSubgroup fun x ↦ ∑ z : h.MulKernel (star c), G (x + z.out) :=
      (integral_finsetSum _ fun z _ ↦ (h.isContPeriodic_poincareSeries c z.out).integrable_out).symm
    _ = μ := by simp [sum_G, diag_pullback, diag_mean]

/-- Let `h` be a hermitian action of `R` on `V/L` (`B` positive definite hermitian with Riemann form
E integral on `L`, `F` preserving `L` with `star` giving adjoints, `star β = 1 - β`). Let `c` and
`d = star c` be coprime and non-zero, with `F d a - a ∈ L` for every `a` in the dual lattice of `B`.
Let `t` be a theta function of type (`B`, χ), where χ is the canonical multiplier x ↦ exp(πi E(βx,
x)), and let `z ≠ 0` lie in the kernel of `d` on `V/L`. Write `normShift x` for the twisted
translation by `x` divided by exp(πi E(βx, x)). Then the sum of
`normShift (F c k.out) (normShift (F c z.out) t)` over `k` in the kernel of `c` on `V/L` vanishes at
every point `x`. -/
lemma sum_normShift_eq_zero (hd : star c = d) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc : IsCoprime c d) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) {z : h.MulKernel d}
    (hz : z ≠ 0) (x : V) :
    ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) x = 0 := by
  -- If the sum is not zero, then `c z` lies in the dual lattice, hence in `L`; as `d z ∈ L` and
  -- `c`, `d` are coprime, `z` lies in `L`, that is `z = 0`.
  subst hd
  by_contra hne
  have killed : F (star c) (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have t_periodic : ∀ l ∈ L, h.normShift l t = t := (mem_thetaSpace_iff_normalizedShift.mp ht).2
  have fixed (l : V) (hl : l ∈ L) :
      h.normShift (F c l) (h.normShift (F c z.out) t) = h.normShift (F c z.out) t := by
    rw [h.normShift_comm, h.riemannPhase_eq_one (h.riemannForm_integral l hl) killed, one_smul,
      t_periodic _ (h.map_mem _ _ hl)]
  -- Translation by `l ∈ L` fixes the sum (`normShift_sum_eq_char_smul`) and multiplies it by the
  -- commutator of `l` and `c z`. As the sum is not zero, the commutator is `1`: `c z` lies in the
  -- dual lattice.
  have dual_mem : F c z.out ∈ B.dualLattice := by
    intro l hl
    have sum_fixed : h.normShift l (∑ k : h.MulKernel c,
        h.normShift (F c k.out) (h.normShift (F c z.out) t)) =
          ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) := by
      simpa using h.normShift_sum_eq_char_smul c fixed 1
        ⟨(F c).inverse l, by simpa [divLattice]⟩ rfl
    -- every term of the sum is the phase `B.riemannPhase (c k) (c z)` times
    -- `u = normShift (c z) t`, so the sum is a multiple of `u`, and translation by `l` multiplies
    -- `u` by `B.riemannPhase l (c z)`
    have sum_fixed' : ∀ y : V,
        B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t y = h.normShift (F c z.out) t y ∨
          ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) = 0 := by
      simpa [← sum_mul, funext_iff, h.normShift_comm _ (F c z.out),
        mem_thetaSpace_iff_normalizedShift.mp ht, hl] using sum_fixed
    obtain ⟨h_sum_ne, h_val_ne⟩ :
        ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) ≠ 0 ∧
          h.normShift (F c z.out) t x ≠ 0 := by
      simpa [← sum_mul, mem_thetaSpace_iff_normalizedShift.mp ht, h.normShift_comm _ (F c z.out)]
        using hne
    have phase_mul : B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t x =
        h.normShift (F c z.out) t x := (sum_fixed' x).resolve_right h_sum_ne
    have phase_eq_one : B.riemannPhase l (F c z.out) = 1 := (mul_eq_right₀ h_val_ne).mp phase_mul
    simpa [riemannForm_swap l, exp_neg, ← fourierChar_eq_one_iff, Circle.ext_iff] using phase_eq_one
  have h_dual_star : F (star c) (F c z.out) - F c z.out ∈ L := hd_dual _ dual_mem
  have cz_mem : F c z.out ∈ L := (L.sub_mem_iff_right killed).mp h_dual_star
  -- `z = a (c z) + b (star c z)` lies in `L`
  obtain ⟨a, b, hab⟩ : ∃ a b : R, a * c + b * star c = 1 := hc
  have comb : F (a * c + b * star c) z.out ∈ L := by
    simpa using add_mem (h.map_mem a _ cz_mem) (h.map_mem b _ (h.map_divLattice_mem _ z.out))
  have z_mem : (z.out : V) ∈ L := by simpa [hab] using comb
  exact hz ((h.out_mem_iff_eq_zero _ z).mp z_mem)

omit [IsDomain R] [IsFullRankLattice L] [Module.Finite ℤ R] in
/-- The Poincaré kernel `K` of the canonical multiplier (`poincareSeries`, a sum of `poincareTerm`
over the lattice) at `(c x, star c x)` is the complex conjugate of its value at
`(star c x, c x)`. -/
lemma poincareSeries_eq_conj_poincareSeries_star (c : R) (x : V) :
    h.isAppellHumbert.poincareSeries (F c x) (F (star c) x) =
      starRingEnd ℂ (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) := by
  -- Conjugate term by term and substitute `l ↦ -l` in the sum over the lattice.
  simp only [IsAppellHumbert.poincareSeries, conj_tsum]
  rw [← tsum_comp_neg]
  refine tsum_congr fun l ↦ ?_
  rw [IsAppellHumbert.poincareTerm, IsAppellHumbert.poincareTerm, h.multiplier_eq_exp,
    h.multiplier_eq_exp]
  simp [← exp_sub, ← exp_conj]
  -- the exponents differ by `B x y - B y x` for lattice vectors, by adjointness and symmetry
  grind [h.exp_eq_of_mem_lattice l.prop (h.map_mem β _ l.prop), action_comm, adjoint, conj_symm]

/-- The theta identity. Let `d = star c` with `c` and `d` non-zero and `c ≠ d`, let `c` and `d` be
coprime, and let both act as the identity on the dual lattice modulo `L`. Then there is `μ` with
`μ ^ 8 = det (F d) ^ 8`, that is, `μ` is the determinant of `d` up to an eighth root of unity, such
that for every theta function `t` with the canonical multiplier the sum over `z ∈ d⁻¹ L / L` of the
normalised translates of `t ∘ F c ∘ (F d)⁻¹` by `d z` is `μ • t`. -/
lemma exists_theta_identity (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) (hc : IsCoprime c d) :
    ∃ μ : ℂ,
      μ ^ 8 = (F d).det ^ 8 ∧
      ∀ t ∈ B.thetaSpace h.multiplier,
        (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  -- The averaged pull-backs for `(c, star c)` and `(star c, c)` are the scalars `μ` and `ν`. The
  -- means give `ν = #(c⁻¹ L / L) * conj m` and `μ = δ * conj δ * m`, with `δ = det (star c)`;
  -- composing the two identities gives `conj m * μ = 1`, and `m * conj δ` has a real fourth power.
  have h_sub_ne : NeZero (c - d) := ⟨sub_ne_zero.mpr hc_ne_d⟩
  subst hd
  obtain ⟨μ, hμ, identity⟩ := h.exists_sum_normShift_eq_smul rfl hc_dual hd_dual
  obtain ⟨ν, hν, identity_star⟩ := h.exists_sum_normShift_eq_smul (star_star c) hd_dual hc_dual
  set K : V → V → ℂ := h.isAppellHumbert.poincareSeries with hK
  set m : ℂ := quotMean L.toAddSubgroup fun x ↦ K (F (star c) x) (F c x) with hm
  set δ : ℂ := (F (star c)).det
  refine ⟨μ, ?_, identity⟩
  have ν_eq : ν = Fintype.card (h.MulKernel c) * starRingEnd ℂ m := by
    simp [← hν, hm, hK, h.poincareSeries_eq_conj_poincareSeries_star c, quotMean, integral_conj,
      Nat.card_eq_fintype_card]
  have μ_eq : μ = δ * starRingEnd ℂ δ * m := by rw [← hμ, h.card_mulKernel]
  -- Compose the two identities. In the double sum only the terms with `z = 0` survive.
  have conj_m_mul_μ : starRingEnd ℂ m * μ = 1 := by
    obtain ⟨t, ht, x, hx⟩ : ∃ t ∈ B.thetaSpace h.multiplier, ∃ x : V, t x ≠ 0 := by
      simpa [funext_iff] using
        h.isAppellHumbert.exists_mem_thetaSpace_ne_zero (hp := h.isAmpleType.isPosRiemann)
    have double_sum_eq :
        ∑ k : h.MulKernel c, ∑ z : h.MulKernel (star c),
            h.normShift (F c k.out) (h.normShift (F c z.out) t) x =
          ν * (μ * t x) := by
      have at_x : (∑ z : h.MulKernel c, h.normShift (F c z.out))
          ((μ • t) ∘ F (star c) ∘ (F c).inverse) x = ν * (μ * t x) :=
        congrFun (identity_star _ (Submodule.smul_mem _ μ ht)) x
      simpa [smul_smul, ← identity _ ht, h.normShift_comp_inverse_eq, mul_assoc] using at_x
    rw [sum_comm, Fintype.sum_eq_single 0 fun z hz ↦
      h.sum_normShift_eq_zero rfl hd_dual hc ht hz _] at double_sum_eq
    simpa [mem_thetaSpace_iff_normalizedShift.mp ht, h.map_mem, ν_eq, hx, field,
      out_mem_iff_eq_zero] using double_sum_eq.symm
  -- `μ = δ * a` with `a = m * conj δ`; `a * conj a = 1` and `a ^ 4` is real, so `a ^ 8 = 1`
  have conj_pow_four_eq : starRingEnd ℂ m ^ 4 * δ ^ 4 = (m * starRingEnd ℂ δ) ^ 4 := by
    simpa [IsSelfAdjoint, mul_pow] using h.isSelfAdjoint_quotMean_pow c rfl
  have a_mul_conj : m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ) = 1 := by
    rw [← conj_m_mul_μ, μ_eq, map_mul, Complex.conj_conj]
    ring
  calc μ ^ 8
    _ = δ ^ 8 * ((m * starRingEnd ℂ δ) ^ 4 * (starRingEnd ℂ m ^ 4 * δ ^ 4)) := by
      rw [conj_pow_four_eq, μ_eq]
      ring
    _ = δ ^ 8 * (m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ)) ^ 4 := by
      rw [map_mul, Complex.conj_conj]
      ring
    _ = δ ^ 8 := by rw [a_mul_conj, one_pow, mul_one]

omit h in
/-- Let `v` be a valuation on `ℂ` with values in `ℝ≥0`, let `p` be a prime and `ζ` a `p ^ n`-th root
of unity. Then `v (ζ - 1) ^ p ^ n ≤ v p`. -/
theorem _root_.Valuation.map_sub_one_pow_le_of_pow_eq_one {v : Valuation ℂ ℝ≥0} {p n : ℕ}
    (hp : p.Prime) {ζ : ℂ} (hζ : ζ ^ p ^ n = 1) : v (ζ - 1) ^ p ^ n ≤ v p := by
  -- In the valuation ring, the binomial theorem gives `ζ ^ p ^ n = 1 + (ζ - 1) ^ p ^ n + p * r`,
  -- so `p` divides `(ζ - 1) ^ p ^ n`.
  let ζ₀ : v.integer := ⟨ζ, (valuation_eq_one_of_pow_eq_one (pow_ne_zero n hp.ne_zero) hζ).le⟩
  have h_pow : ζ₀ ^ p ^ n = 1 := Subtype.ext (by simpa [ζ₀] using hζ)
  obtain ⟨r, hr⟩ : ∃ r : v.integer,
      (1 + (ζ₀ - 1)) ^ p ^ n = 1 ^ p ^ n + (ζ₀ - 1) ^ p ^ n + p * r :=
    ⟨_, add_pow_prime_pow_eq' hp 1 (ζ₀ - 1) n⟩
  have dvd : (p : v.integer) ∣ (ζ₀ - 1) ^ p ^ n := by
    rw [add_sub_cancel, h_pow, one_pow] at hr
    exact ⟨-r, by linear_combination -hr⟩
  simpa [ζ₀, Algebra.algebraMap_ofSubring] using (Valuation.integer.integers v).le_of_dvd dvd

omit h in
/-- If `S ≤ max (√T) (ρ * S)` in `ℝ≥0` with `ρ < 1`, then `S ^ 2 ≤ T`. -/
theorem _root_.NNReal.sq_le_of_le_max_sqrt_mul {S T ρ : ℝ≥0} (hρ : ρ < 1)
    (h_le : S ≤ max (NNReal.sqrt T) (ρ * S)) : S ^ 2 ≤ T := by
  rw [← NNReal.le_sqrt_iff_sq_le, ← not_lt]
  intro h_lt
  exact (max_lt h_lt (mul_lt_of_lt_one_left (pos_of_gt h_lt) hρ)).not_ge h_le

/-- Let `d = star c`, let `μ` be the scalar of the theta identity `identity`, let `f` be a theta
function with the canonical multiplier and let `c g ∈ L`. Write `T(x, y)` for the value at `0` of
the normalised translate of `f` by `x` and then by `y`. Then `μ` times the value at `0` of the
normalised translate of `f` by `d q` equals `μ * T(d g, d q)` minus the sum over `z ∈ d⁻¹ L / L`
(with chosen representatives `z.out`) of `(B.riemannPhase (c g) (c z) - 1) * T(c z, c q)`. -/
lemma mul_normShift_eq_mul_normShift_sub_sum (hd : star c = d) {μ : ℂ}
    (identity : ∀ t ∈ B.thetaSpace h.multiplier,
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t)
    {f : V → ℂ} (hf : f ∈ B.thetaSpace h.multiplier) {g : V} (hg : F c g ∈ L) (q : V) :
    μ * h.normShift (F d q) f 0 =
      μ * h.normShift (F d q) (h.normShift (F d g) f) 0 -
        ∑ z : h.MulKernel d, (B.riemannPhase (F c g) (F c z.out) - 1) *
          h.normShift (F c q) (h.normShift (F c z.out) f) 0 := by
  have plain : ∑ z : h.MulKernel d, h.normShift (F c q) (h.normShift (F c z.out) f) 0 =
      μ * h.normShift (F d q) f 0 := by
    simpa [h.normShift_comp_inverse_eq hd, mem_thetaSpace_iff_normalizedShift.mp hf]
      using congrArg (fun s : V → ℂ ↦ h.normShift (F d q) s 0) (identity f hf)
  have moved : ∑ z : h.MulKernel d, B.riemannPhase (F c g) (F c z.out) *
      h.normShift (F c q) (h.normShift (F c z.out) f) 0 =
        μ * h.normShift (F d q) (h.normShift (F d g) f) 0 := by
    simpa [h.normShift_comp_inverse_eq hd, h.normShift_comm (F c g),
      mem_thetaSpace_iff_normalizedShift.mp hf, hg]
      using congrArg (fun s : V → ℂ ↦ h.normShift (F d q) (h.normShift (F d g) s) 0) (identity f hf)
  simp [← plain, ← moved, sub_mul]

/-- The constant `1` on the kernel of `c`. Let `c ≠ 0` and `d = star c` be distinct and coprime and
act as the identity on the dual lattice of `B` modulo `L`; let `p` be a prime with `v p < 1`, let
`det d` have valuation `1`, and let `B - A` have a positive Riemann form. Then every torsion point
`w` with `c w ∈ L` and `p ^ n w ∈ L` has the constant `1` in degree `A`, meaning
`(sup φ) ^ 2 ≤ ⨆ x, φ x * φ (x + w)` (`x` over torsion points) for the size function `φ`, taken with
`v`, of every twisted theta function of degree `A`. -/
lemma hasShiftBound_one_of_ker {A : LatticeForm L} {w : torsionPoints L} (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) {p n : ℕ} (hp : p.Prime) (hv : v p < 1) (h_det : v (F d).det = 1)
    (h_pos : IsPosRiemann (B + -A)) (hw : F c w ∈ L) (hc : IsCoprime c d)
    (hpw : p ^ n • (w : V) ∈ L) :
    A.HasShiftBound v w 1 := by
  -- By `LatticeForm.HasShiftBound.of_isPosRiemann_sub` it is enough to treat the size `φ` of a
  -- theta function `f` of degree `B`. Write `w ≡ d g` with `c g ∈ L`. Translating the theta
  -- identity by `d g` multiplies each term by a `p ^ n`-th root of unity, so the ultrametric
  -- inequality gives `φ y ≤ max (φ (y + w)) (ρ * iSup φ)` with `ρ < 1`, and the first term decides.
  refine .of_isPosRiemann_sub h.isAmpleType h_pos fun f hf y ↦ ?_
  obtain ⟨μ, hμ, identity⟩ := h.exists_theta_identity hd hc_dual hd_dual hc_ne_d hc
  have v_μ : v μ = 1 := by simpa [h_det] using congrArg v hμ
  have hφ : B.sizeAt v f ∈ B.sizes v := .of_mem_thetaSpace h.isAmpleType hf
  set φ : torsionPoints L → ℝ≥0 := B.sizeAt v f with φ_def
  have hP : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  -- `ρ` is the `p ^ n`-th root of `v p`
  let ρ : ℝ≥0 := (powOrderIso _ hP).symm (v p)
  have hρ : ρ < 1 := (powOrderIso _ hP).symm_apply_lt.mpr ((one_pow _).trans_gt hv)
  have v_sub_one {ζ : ℂ} (hζ : ζ ^ p ^ n = 1) : v (ζ - 1) ≤ ρ :=
    (OrderIso.le_symm_apply _).mpr (v.map_sub_one_pow_le_of_pow_eq_one hp hζ)
  obtain ⟨α, γ, hαγ⟩ : ∃ α γ : R, α * c + γ * d = 1 := hc
  let T : torsionPoints L → torsionPoints L := h.torsionAction d
  let g : torsionPoints L := h.torsionAction γ w
  -- `γ d = 1 - α c`, so `w - d g = α (c w)`, which lies in `L` as `c w` does
  have g_eq : (w : V) - T g ∈ L := by
    have h_apply : F d (F γ w) = (w : V) - F α (F c w) := by
      calc F d (F γ w)
        _ = F (γ * d) w := by
          rw [action_comm d γ]
          simp
        _ = F (1 - α * c) w := by rw [eq_sub_of_add_eq' hαγ]
        _ = (w : V) - F α (F c w) := by simp
    show (w : V) - F d (F γ w) ∈ L
    simpa only [T, g, torsionAction, h_apply, sub_sub_cancel] using h.map_mem α _ hw
  have g_mem : F c g ∈ L := by simpa [g, action_comm c] using h.map_mem _ _ hw
  have killed (z : h.MulKernel d) : F d (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have step (q : torsionPoints L) : φ (T q) ≤ max (φ (T q + w)) (ρ * iSup φ) := by
    let ζ (z : h.MulKernel d) : ℂ := B.riemannPhase (F c g) (F c z.out)
    have root (z : h.MulKernel d) : ζ z ^ p ^ n = 1 := by
      subst hd
      simpa [ζ, g, action_comm c, ← exp_nsmul, mul_left_comm] using
        h.riemannPhase_eq_one (h.riemannForm_integral _ (h.map_mem γ _ hpw)) (killed z)
    -- compare the identity translated by `d q` with the one translated by `d g` and then `d q`
    let E : ℂ := ∑ z, (ζ z - 1) * h.normShift (F c q) (h.normShift (F c z.out) f) 0
    have diff :
        μ * h.normShift (F d q) f 0 = μ * h.normShift (F d q) (h.normShift (F d g) f) 0 - E :=
      h.mul_normShift_eq_mul_normShift_sub_sum hd identity hf g_mem q
    have error : v E ≤ ρ * iSup φ := by
      refine v.map_sum_le fun z _ ↦ (v.map_mul _ _).trans_le (mul_le_mul' (v_sub_one (root z)) ?_)
      -- the term is the size of `f` at the torsion point `c q + c z`
      let cz : torsionPoints L := ⟨F c z.out, h.mem_torsionPoints (c := d) ⟨F c z.out, killed z⟩⟩
      calc v (h.normShift (F c q) (h.normShift (F c z.out) f) 0)
        _ = φ (h.torsionAction c q + cz) := (h.sizeAt_add (h.torsionAction c q) cz).symm
        _ ≤ iSup φ := le_iSup_of_mem_sizes hφ _
    have h_sub : ((T q + w : torsionPoints L) : V) - (T q + T g : torsionPoints L) ∈ L := by
      simpa using g_eq
    calc φ (T q)
      _ = v (μ * h.normShift (F d q) f 0) := by simp [φ_def, h.sizeAt_eq_normShift, v_μ, T]
      _ ≤ max (v (μ * h.normShift (F d q) (h.normShift (F d g) f) 0)) (ρ * iSup φ) := by
        grw [diff, v.map_sub, error]
      _ = max (φ (T q + w)) (ρ * iSup φ) := by
        rw [factorsThrough_mkQ_of_mem_sizes hφ (a := T q + w) (b := T q + T g)
            (SModEq.sub_mem.mpr h_sub), φ_def, h.sizeAt_add]
        simp [v_μ, T]
  -- Every torsion point is of the form `d q`, so `step` bounds the supremum; in the case
  -- `φ (T q) ≤ φ (T q + w)` use `φ (T q) ^ 2 ≤ φ (T q) * φ (T q + w)`.
  have sup_le : iSup φ ≤ max (NNReal.sqrt (⨆ x, φ x * φ (x + w))) (ρ * iSup φ) := by
    refine ciSup_le ((h.torsionAction_surjective d).forall.mpr fun q ↦ ?_)
    rcases le_max_iff.mp (step q) with hle | hle
    · grw [← le_max_left, le_sqrt_iff_sq_le,
      ← le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hφ w) (T q),
        ← hle, sq]
    · exact le_max_of_le_right hle
  calc φ y ^ 2
    _ ≤ iSup φ ^ 2 := by grw [le_iSup_of_mem_sizes hφ y]
    _ ≤ ⨆ x, φ x * φ (x + w) := NNReal.sq_le_of_le_max_sqrt_mul hρ sup_le
    _ = 1 * ⨆ x, φ x * φ (x + w) := (one_mul _).symm

variable {w : torsionPoints L}

/-! ### The contraction argument -/

omit [IsFullRankLattice L] in
/-- The pull-back `c^* B` of `B` along the action of `c ≠ 0` (the form `B.pullForm (F c)`) is again
a hermitian form for the action of `R`, with the same `β`. -/
private lemma isHermitianAction_pullForm : IsHermitianAction L (B.pullForm (F c)) F β := by
  refine ⟨h.map_mem, ?_, ?_, ?_, ?_, h.star_eq_one_sub⟩
  · intro x y
    simpa only [pullForm_apply_apply] using h.conj_symm (F c x) (F c y)
  · intro x hx
    have hcx : F c x ≠ 0 := by
      simpa only [map_zero] using (action_injective (F := F) c).ne hx
    simpa only [pullForm_apply_apply] using h.pos (F c x) hcx
  · intro a x y
    simp only [pullForm_apply_apply]
    rw [action_comm c a, action_comm c (star a)]
    exact h.adjoint a (F c x) (F c y)
  · intro l hl m hm
    simpa only [riemannForm_def, pullForm_apply_apply] using
      h.riemannForm_integral (F c l) (h.map_mem c l hl) (F c m) (h.map_mem c m hm)

/-- Descent along `c ≠ 0`. Say that a torsion point `x` has the constant `C` in degree `A` (a form
on `V`) when `A.HasShiftBound v x C` holds: for the size function `φ` (taken with `v`) of every
twisted theta function of degree `A`, `(sup φ)² ≤ C · sup_y φ(y) φ(y + x)`, with `y` running over
the torsion points. Suppose the torsion points `y` with `c y ∈ L` have the constant `1` in every
degree, and `c^* B - A` has a positive Riemann form, where `c^* B` is the pull-back
`B.pullForm (F c)`; then for a torsion point `w`, if `c w` (that is `h.torsionAction c w`) has the
constant `D` in degree `B`, `w` has the constant `D / v (#(c⁻¹ L / L)) ^ 2` in degree `A`. -/
lemma hasShiftBound_of_torsionAction
    (h_ker : ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1)
    (h_pos : IsPosRiemann (B.pullForm (F c) + -A)) {D : ℝ≥0}
    (h_cw : B.HasShiftBound v (h.torsionAction c w) D) :
    A.HasShiftBound v w (D * (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2) := by
  classical
  -- As `c^* B - A` is positive, it is enough to bound the size `φ` of a theta function `t` of
  -- degree `c^* B`. Split `t ∘ c⁻¹` into eigensums `s ξ` for the characters `ξ` of the kernel of
  -- `c`. These are theta functions of degree `B`, so `h_cw` bounds each of them, and `h_ker`
  -- compares their sizes with `φ`.
  have h_pull : IsHermitianAction L (B.pullForm (F c)) F β := isHermitianAction_pullForm h
  refine .of_isPosRiemann_sub h_pull.isAmpleType h_pos fun t ht x ↦ ?_
  have t_diff : Differentiable ℂ t := (mem_thetaSpace_iff_normalizedShift.mp ht).left
  set φ : torsionPoints L → ℝ≥0 := LatticeForm.sizeAt v (B.pullForm (F c)) t with φ_def
  have hφ : φ ∈ LatticeForm.sizes v (B.pullForm (F c)) :=
    .of_mem_thetaSpace h_pull.isAmpleType ht
  have h_transl (a : V) (t : V → ℂ) :
      h.normShift (F c a) (t ∘ (F c).inverse) = h_pull.normShift a t ∘ (F c).inverse := by
    ext
    simp [normalizedShift, riemannForm, action_comm, canonicalMultiplier, thetaShift_apply]
  have h_fixed : ∀ l ∈ L, h.normShift (F c l) (t ∘ (F c).inverse) = t ∘ (F c).inverse := by
    grind [mem_thetaSpace_iff_normalizedShift.mp ht]
  -- The eigensum `s ξ` for a character `ξ` of the kernel of `c` has degree `B` and the multiplier
  -- `χ l = h.multiplier l * ξ (c⁻¹ l)`, of finite order.
  let s (ξ : AddChar (h.MulKernel c) ℂ) : V → ℂ :=
    ∑ k : h.MulKernel c, ξ (-k) • h.normShift (F c k.out) (t ∘ (F c).inverse)
  have hs_mem (ξ : AddChar (h.MulKernel c) ℂ) : B.sizeAt v (s ξ) ∈ B.sizes v := by
    let χ (l : V) : ℂ :=
      h.multiplier l * if hl : l ∈ L then ξ ⟦⟨(F c).inverse l, by simpa [divLattice]⟩⟧ else 1
    have h_ah : IsAppellHumbert B χ := by
      refine ⟨h.isAppellHumbert.re_symm, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
      · simp [χ, hl, h.isAppellHumbert.norm_eq_one l hl]
      · simp [χ, h.isAppellHumbert.semicharacter, field, hl, hm, ← ξ.map_add_eq_mul, mul_assoc,
          add_mem]
        -- the class of a sum is the sum of the classes, by definition of the quotient
        exact Or.inl (Or.inl rfl)
    have h_order : ∀ l ∈ L, χ l ^ (2 * Nat.card (h.MulKernel c)) = 1 := by
      simp +contextual [χ, mul_pow, pow_mul, h.multiplier_sq, ← ξ.map_nsmul_eq_pow]
    have h_ample : IsAmpleType B χ :=
      ⟨h_ah, h.isAmpleType.isPosRiemann, 2 * Nat.card (h.MulKernel c), by simp, h_order⟩
    refine .of_mem_thetaSpace h_ample ⟨?_, fun l hl z ↦ ?_⟩
    · simp [s, normalizedShift, canonicalMultiplier]
      fun_prop
    -- translation by `l ∈ L` multiplies `s ξ` by `ξ (c⁻¹ l)`
    let y : h.divLattice c := ⟨(F c).inverse l, by simpa [divLattice]⟩
    have h_eigen_z : h.normShift (F c y) (s ξ) z = ξ y * s ξ z :=
      congrFun (h.normShift_sum_eq_char_smul c h_fixed ξ y rfl) z
    simpa [y, χ, normalizedShift, ← neg_add_rev, exp_neg, field, mul_right_comm _ (ξ _), hl,
      canonicalMultiplier, thetaShift_apply] using h_eigen_z
  -- The size of `s ξ` at `c y` is at most a maximum of the `φ (y + k)`, `k` in the kernel of `c`;
  -- these translations do not raise the norm of `φ · φ (· + w)`.
  set T : torsionPoints L → torsionPoints L := h.torsionAction c
  have hs_le (ξ : AddChar (h.MulKernel c) ℂ) (y : torsionPoints L) :
      B.sizeAt v (s ξ) (T y) * B.sizeAt v (s ξ) (T y + T w) ≤ ⨆ z, φ z * φ (z + w) := by
    simp only [h.sizeAt_eq_normShift, ← map_mul, s, map_sum, univ.sum_apply, sum_mul_sum]
    refine v.map_sum_le fun i _ ↦ v.map_sum_le fun j _ ↦ ?_
    let a : torsionPoints L := ⟨i.out, h.mem_torsionPoints i.out⟩
    let b : torsionPoints L := ⟨j.out, h.mem_torsionPoints j.out⟩
    have h_one : LatticeForm.HasShiftBound v (B.pullForm (F c) + B.pullForm (F c))
        (y + w + b - (y + a) - w) 1 :=
      h_ker _ _ (by simp [a, b, sub_sub, add_right_comm, sub_mem])
    refine (mul_le_iSup_of_hasShiftBound hφ hφ h_one).trans_eq' ?_
    simp [a, b, ← map_add, T, φ_def, h_transl, h_pull.sizeAt_add,
      valuation_eq_one_of_pow_eq_one (orderOf_pos ξ).ne', ← ξ.pow_apply]
  have h_card_pos : 0 < v (Nat.card (h.MulKernel c)) := by simp [v.pos_iff]
  -- Take square roots and move the order of the kernel to the left.
  suffices h_main : φ x * v (Nat.card (h.MulKernel c)) ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) by
    rwa [← le_sqrt_iff_sq_le, mul_right_comm, sqrt_mul, sqrt_sq, le_mul_inv_iff₀ h_card_pos]
  -- The eigensums add up to the order of the kernel times `t ∘ c⁻¹`.
  calc φ x * v (Nat.card (h.MulKernel c))
    _ = v (∑ ξ, h.normShift (T x) (s ξ) 0) := by
      simp [s, T, φ_def, sum_comm, ← sum_mul, h_transl, mem_thetaSpace_iff_normalizedShift.mp ht,
        AddChar.sum_apply_eq_ite, field, h_pull.sizeAt_eq_normShift, out_mem_iff_eq_zero]
    _ ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) := by
      refine v.map_sum_le fun ξ _ ↦ ?_
      -- Each term is bounded by the hypothesis at `c w`; `c` is onto the torsion points.
      grw [← h.sizeAt_eq_normShift, le_sqrt_iff_sq_le, h_cw _ (hs_mem ξ),
        ← (h.torsionAction_surjective c).iSup_comp, ciSup_le' (hs_le ξ)]

/-- Let `h` be a hermitian action of `R` on `V/L`: `B` is positive definite hermitian with Riemann
form integral on the full lattice `L`, each `F a` preserves `L` with `F (star a)` adjoint to `F a`,
and `star β = 1 - β`. Here `A.HasShiftBound v y C` means that for the size function φ of every
twisted theta function of degree `A`, (sup φ)² ≤ `C` · sup_x φ(x) φ(x + `y`), with x over the
torsion points. Suppose that arbitrarily close to `0` there are continuous linear maps `e` with
`F c (e x) = x` for some `c ≠ 0` in `R`, such that `A.HasShiftBound v y 1` holds for every form `A`
and every torsion point `y` with `F c y ∈ L`; then for every torsion point `w`,
`B.HasShiftBound v w C` holds for all sufficiently large `C`. -/
lemma eventually_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    ∀ᶠ C : ℝ≥0 in atTop, B.HasShiftBound v w C := by
  -- The evaluation forms `ev y` on the finite-dimensional space `Θ` of theta functions of type
  -- `(2 B, multiplier²)`, taken at the points `y` such that `2 y - w` has the constant `1` in
  -- degree `2 B`, have no common zero that is not a zero of `ev 0`. So `ev 0` is a finite
  -- combination of them, and the sizes of the coefficients give the constant.
  let Θ : Submodule ℂ (V → ℂ) := (2 • B).thetaSpace (h.multiplier ^ 2)
  have h_findim : FiniteDimensional ℂ Θ :=
    (h.isAppellHumbert.nsmul 2).finite_thetaSpace
      (hp := h.isAmpleType.isPosRiemann.nsmul two_ne_zero)
  let ev (x : V) : Θ →ₗ[ℂ] ℂ := proj 0 ∘ₗ ((2 • B).thetaShift x).domRestrict Θ
  let Y : Type := {y : torsionPoints L // (B + B).HasShiftBound v (y + y - w) 1}
  have h_ker : ⨅ y : Y, LinearMap.ker (ev y) ≤ LinearMap.ker (ev 0) := by
    intro f hf
    have hf_zero (y : Y) : (f : V → ℂ) y = 0 := by
      simpa [ev, thetaShift_apply] using (Submodule.mem_iInf _).mp hf y
    have hf_diff : Differentiable ℂ (f : V → ℂ) := f.property.1
    -- The midpoints of `w` and the points of the lattices `c⁻¹ L` lie in `Y`, and these lattices
    -- have arbitrarily small mesh.
    have hf_mid : (f : V → ℂ) ∘ midpoint ℝ (w : V) = 0 := by
      refine eq_zero_of_small_mesh (L := L) (hf_diff.continuous.comp (by fun_prop [midpoint]))
        (h_frequently.mono fun e ⟨c, hc_ne, h_inv, h_one⟩ ↦ ⟨F c, h_inv, fun z hz ↦ ?_⟩)
      have hc_inst : NeZero c := ⟨hc_ne⟩
      have h_sum : (w : V) + z ∈ torsionPoints L := add_mem w.property (h.mem_torsionPoints ⟨z, hz⟩)
      have mid_tors : midpoint ℝ (w : V) z ∈ torsionPoints L := by
        refine h_sum.imp' (fun n ↦ n * 2) fun n hn ↦ ?_
        simpa [two_smul, mul_smul] using hn
      let m : torsionPoints L := ⟨midpoint ℝ (w : V) z, mid_tors⟩
      exact hf_zero ⟨m, h_one _ _ (by simpa [m] using hz)⟩
    simpa [ev] using congrFun hf_mid (-w)
  obtain ⟨g, hg⟩ : ∃ g : Y →₀ ℂ, (g.sum fun y a ↦ a • ev y) = ev 0 :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_of_iInf_ker_le_ker h_ker)
  filter_upwards [mem_atTop (g.support.sup (v ∘ g))] with C hC φ hφ x
  obtain @⟨χ, f, h_ample, hf⟩ := hφ
  have hφ : B.sizeAt v f ∈ B.sizes v := .of_mem_thetaSpace h_ample hf
  obtain ⟨hf_diff, hf_per⟩ : Differentiable ℂ f ∧
      ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * Complex.exp (B l z + B l l / 2) * f z := hf
  -- `y ↦ f (x - y) f (x + y)` lies in `Θ` whatever the multiplier of `f`, and once normalised its
  -- size at `y` is `φ (x - y) φ (x + y)`, where `φ` is the size of `f`.
  have hP_mem : (fun y : V ↦ (-B x x).exp * f (x - y) * f (x + y)) ∈ Θ := by
    refine ⟨by fun_prop, fun l hl z ↦ ?_⟩
    have hf_back :
        f (x - z) = χ l * Complex.exp (B l (x - z - l) + B l l / 2) * f (x - z - l) := by
      rw [← hf_per l hl (x - z - l), sub_add_cancel]
    simp [← add_assoc, ← sub_sub, hf_back, hf_per, hl, exp_add, exp_sub, two_mul, field,
      h.multiplier_sq l hl]
  let P : Θ := ⟨fun y ↦ (-B x x).exp * f (x - y) * f (x + y), hP_mem⟩
  have hP (y : torsionPoints L) : v (ev y P) = B.sizeAt v f (x - y) * B.sizeAt v f (x + y) := by
    simp [LatticeForm.sizeAt, ev, P, ← map_mul, mul_mul_mul_comm _ (f _), ← exp_add, ← mul_assoc,
      thetaShift_apply]
    ring_nf
  calc B.sizeAt v f x ^ 2 = v (ev 0 P) := by simpa [sq] using (hP 0).symm
    _ = v (∑ y ∈ g.support, g y * ev y P) := by simp [← hg, Finsupp.sum]
    _ ≤ C * ⨆ z, B.sizeAt v f z * B.sizeAt v f (z + w) := by
      refine v.map_sum_le fun y hy ↦ ?_
      rw [map_mul, hP]
      exact mul_le_mul' ((le_sup hy).trans hC)
        (mul_le_iSup_of_hasShiftBound hφ hφ (by simpa using y.property))

/-- The contraction. Suppose that arbitrarily close to `0` there are linear maps `e` with (a) `e`
right inverse to the action `F c` of some `c ≠ 0` in `R`, and (b) every torsion point `y` with
`c y ∈ L` has the constant `1` in every degree (`A.HasShiftBound v y 1` for every form `A`: for the
size function `φ` of each twisted theta function of degree `A`, `(sup φ)² ≤ sup_x φ(x) φ(x + y)`
over torsion points `x`). Then `HasMultiplicativeNorm v L` holds: for any two forms and twisted
theta functions `f`, `g` of those degrees, the sup norm (with respect to `v`) of `f g` is the
product of the sup norms of `f` and `g`. -/
lemma hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    HasMultiplicativeNorm v L := by
  -- Fix `c` so large that `c^* B - 2 B` is positive. It is enough to show that no torsion point
  -- distorts sizes: `A.HasShiftBound v w 1` for all `A` and `w`.
  have h_tendsto : Tendsto (fun e : V →L[ℂ] V ↦ pullForm e (B + B)) (nhds 0) (nhds 0) := by
    refine Continuous.tendsto' ?_ 0 0 (by aesop)
    simp [continuous_clm_apply]
    fun_prop
  obtain ⟨e, ⟨c, hc_ne, hce, h_ker⟩, h_pos⟩ : ∃ e : V →L[ℂ] V,
      (∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
        ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) ∧
      IsPosRiemann (B + -pullForm e (B + B)) :=
    (h_frequently.and_eventually
      (h_tendsto.eventually h.isAmpleType.isPosRiemann.eventually_add_neg)).exists
  have hc_inst : NeZero c := ⟨hc_ne⟩
  let C : ℝ≥0 := (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2
  have h_const (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w C := by
    obtain ⟨n, hn, hw⟩ : ∃ n : ℕ, n ≠ 0 ∧ n • (w : V) ∈ L := w.property
    -- It is enough to treat a degree `a • B` that exceeds `A`.
    obtain ⟨a, ha, h_exceeds⟩ := (h.isAmpleType.eventually_isPosRiemann_smul_sub A).exists
    have h_mul : IsHermitianAction L (a • B) F β := h.nsmul ha
    suffices h_aB : (a • B).HasShiftBound v w C from
      .of_isPosRiemann_sub h_mul.isAmpleType h_exceeds fun f hf ↦
        h_aB _ (.of_mem_thetaSpace h_mul.isAmpleType hf)
    -- Apply `LatticeForm.HasShiftBound.of_doubling` to the group `W` of `y` with `n • y ∈ L`: if
    -- some constant works on `W` and a constant `D` gives `D * C` in twice the degree, then `C`
    -- works on `W`.
    let W : Submodule ℤ (torsionPoints L) := L.comap (n • (torsionPoints L).subtype)
    refine LatticeForm.HasShiftBound.of_doubling (const W (a • B)) Subtype.val ?_ (fun D hD y ↦ ?_)
      ⟨w, hw⟩
    · -- Some constant works on `W`: each point has one by `eventually_hasShiftBound`, and `W` is
      -- finite modulo `L`.
      let consts (y : torsionPoints L) : Set ℝ≥0 := {D | (a • B).HasShiftBound v y D}
      have h_factors : (fun y : torsionPoints L ↦ consts y).FactorsThrough
          fun x : torsionPoints L ↦ L.mkQ x := by
        intro y y' h_eq
        have shift_eq (φ : torsionPoints L → ℝ≥0) (hφ : φ ∈ (a • B).sizes v)
            (z : torsionPoints L) : φ (z + y) = φ (z + y') :=
          factorsThrough_mkQ_of_mem_sizes hφ (by simpa using h_eq)
        exact Set.ext fun _ ↦ forall₂_congr fun φ hφ ↦ by simp only [shift_eq φ hφ]
      have h_fin : (Set.range fun y : W ↦ consts y).Finite :=
        finite_range_nsmul_torsion hn h_factors
      have h_mem : ⋂ y : W, consts y ∈ atTop :=
        (sInter_mem h_fin).mpr
          (Set.forall_mem_range.mpr fun y ↦ h_mul.eventually_hasShiftBound h_frequently)
      exact Set.nonempty_iInter.mp (nonempty_of_mem h_mem)
    · -- `c` keeps `W`, so a constant on `W` descends along `c` to twice the degree.
      have h_pos' : IsPosRiemann ((a • B).pullForm (F c) + -(a • B + a • B)) := by
        refine ⟨fun z ↦ ?_⟩
        simpa [riemannForm, action_injective c (hce _), map_eq_zero_iff, action_injective] using
          (h_pos.nsmul ha).riemannForm_pos (F c z)
      exact h_mul.hasShiftBound_of_torsionAction h_ker h_pos'
        (hD ⟨h.torsionAction c y, by simpa [W] using h.map_mem c _ y.property⟩)
  -- A constant valid in all degrees improves to `1`, by `LatticeForm.HasShiftBound.of_doubling` for
  -- the family of all degrees.
  have h_one (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w 1 := by
    exact .of_doubling (fun A ↦ A) (fun _ ↦ w) ⟨C, h_const w⟩
      (fun D hD A ↦ by simpa using hD (A + A)) A
  -- One inequality is general; the other is `mul_le_iSup_of_hasShiftBound` with `w = 0`.
  intro A A' φ ψ hφ hψ
  refine (ciSup_mul_le_ciSup_mul_ciSup (bddAbove_of_mem_sizes hφ)
    (bddAbove_of_mem_sizes hψ)).antisymm (iSup_mul_iSup_le fun x y ↦ ?_)
  simpa using mul_le_iSup_of_hasShiftBound hφ hψ (h_one (y - x - 0) (A + A'))

/-- The multiplicative norm from expanding multiplications. Let `R`, a domain of characteristic zero
and finite over ℤ, act on `V / L` with the hermitian data `h`. Let `p` be a prime with `v p < 1`,
and let `n`, prime to `p`, map the dual lattice of `B` into `L`. Suppose every neighbourhood of `0`
holds a right inverse of `F c` for some `c ∈ R` that is not a unit, is prime to `star c`, divides a
power of `p` and has `v (det (F (star c))) = 1`. Then `V / L` has good reduction at `v` in analytic
form. For any degrees and any sizes φ, ψ of twisted theta functions f, g of those degrees, the sup
norm (on torsion points) of φψ, the size of fg, is the product of the sup norms. -/
lemma _root_.New.ThetaTori.hasMultiplicativeNorm_of_expanding [CharZero R] {n p : ℕ} (hn : ¬p ∣ n)
    (h_dual : ∀ a ∈ B.dualLattice, n • a ∈ L) (hp : p.Prime) (hv : v p < 1)
    (h_expand : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ (c : R) (k : ℕ),
      (∀ x : V, F c (e x) = x) ∧
      ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
      v (F (star c)).det = 1) :
    HasMultiplicativeNorm v L := by
  -- By `IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound` it is enough to show
  -- `HasShiftBound` with constant `1`, in any degree `A`, for the points `y` killed by `c`. Take
  -- `i ≡ n mod p` with `i • B - A` positive and apply `hasShiftBound_one_of_ker` to `i • B` and a
  -- power of `c`.
  refine h.hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_expand.mono fun e ⟨c, k, h_inv, h_nonunit, h_cop, h_dvd, h_det⟩ ↦ ?_)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [IsCoprime, hc0] at h_cop
  have hc_inst : NeZero c := ⟨hc_ne⟩
  refine ⟨c, hc_ne, h_inv, fun A y hy ↦ ?_⟩
  obtain ⟨i, hi, hi0, h_pos⟩ : ∃ i : ℕ, i ≡ n [MOD p] ∧ i ≠ 0 ∧ IsPosRiemann (i • B + -A) :=
    ((Nat.frequently_modEq hp.ne_zero n).and_eventually
      (h.isAmpleType.eventually_isPosRiemann_smul_sub A)).exists
  -- `n i` is prime to `p`, hence to `c`; so `c` is a unit of the finite ring `R / n i`, and
  -- `c ^ (j + 1) ≡ 1 mod n i` for some `j`.
  have hpi : ¬p ∣ n * i := hp.not_dvd_mul hn (mt (hi.dvd_iff dvd_rfl).mp hn)
  have h_cop_pow_p : IsCoprime ((p : R) ^ k) ((n * i : ℕ) : R) :=
    (hp.coprime_iff_not_dvd.mpr hpi).cast.pow_left
  have h_cop_ni : IsCoprime c (n * i) := by
    exact_mod_cast h_cop_pow_p.mono h_dvd dvd_rfl
  have h_finite : Finite (R ⧸ span {(n * i : R)}) := finiteQuotientOfFreeOfNeBot _ (by aesop)
  have h_unit : IsUnit (Ideal.Quotient.mk (span {(n * i : R)}) c) :=
    (h_cop_ni.map _).isUnit_of_dvd (by simp)
  obtain ⟨m, hm_pos, h_pow⟩ := h_unit.isOfFinOrder.exists_pow_eq_one
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm_pos
  obtain ⟨t, ht⟩ : (n * i : R) ∣ c ^ (j + 1) - 1 := mk_span_eq_iff_dvd_sub.mp h_pow
  have h_cop_pow : IsCoprime (c ^ (j + 1)) (star (c ^ (j + 1))) := by simpa using h_cop.pow
  -- A non-unit prime to its conjugate differs from it.
  have h_ne_star : c ^ (j + 1) ≠ star (c ^ (j + 1)) := by
    intro h_eq
    exact h_nonunit (by simpa using h_cop_pow.isUnit_of_dvd h_eq.dvd)
  -- `c ^ (j + 1) - 1` and its conjugate are multiples of `n i`, which maps the dual lattice of
  -- `i • B` into `L`.
  have h_tor (a : V) (ha : a ∈ (i • B).dualLattice) : n • i • a ∈ L :=
    h_dual _ (mem_dualLattice_nsmul.mp ha)
  have h_dual_pow : ∀ a ∈ (i • B).dualLattice, F (c ^ (j + 1)) a - a ∈ L := fun a ha ↦ by
    simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (h_tor a ha)
  have h_dual_pow_star : ∀ a ∈ (i • B).dualLattice, F (star (c ^ (j + 1))) a - a ∈ L :=
    fun a ha ↦ by simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (h_tor a ha)
  -- `p ^ k` is a multiple of `c`
  have hy_p : p ^ k • (y : V) ∈ L := by
    obtain ⟨r, hr⟩ := h_dvd
    have h_mem : F ((p ^ k : ℕ) : R) y ∈ L := by grind [action_comm, map_mem]
    simpa only [map_natCast, ContinuousLinearMap.natCast_apply] using h_mem
  have h_det_pow : v (LinearMap.det (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V)) = 1 := by simp [h_det]
  exact (h.nsmul hi0).hasShiftBound_one_of_ker rfl h_dual_pow h_dual_pow_star h_ne_star hp hv
    h_det_pow h_pos (by grind [map_mem]) h_cop_pow hy_p

end New.ThetaTori.IsHermitianAction

/-! ## Good reduction of a theta torus over a good prime -/

section ArcReduction

open NumberField IsLocalRing Valuation LinearMap Ideal IsPrime valuationSubring
  New.ThetaTori.PeriodMap

/-- The average `(x.automorphyForm + i^* x.automorphyForm) / 2` of the form of the theta torus `x`
over multiplication by `i` has the same Riemann form as `x.automorphyForm`. -/
private lemma New.ThetaTori.ThetaTorus.riemannForm_smul_add_pullForm {E : Type} [Field E]
    [CMBase E] {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    riemannForm ((2⁻¹ : ℂ) • (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))) =
      x.automorphyForm.riemannForm := by
  ext
  simp [riemannForm, re_symm]
  ring

/-- The average `(x.automorphyForm + i^* x.automorphyForm) / 2` of the form of the theta torus `x`
over multiplication by `i` is a hermitian form for the action `x.intAction` of `𝓞 E`, with
`β = D.β`. -/
private lemma New.ThetaTori.ThetaTorus.isHermitianAction_smul_add_pullForm {E : Type} [Field E]
    [CMBase E] {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    IsHermitianAction x.periodLattice ((2⁻¹ : ℂ) •
      (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1)))
      x.intAction D.β where
  map_mem := x.intAction_mem_periodLattice
  conj_symm y z := by
    simpa [Complex.ext_iff, re_symm, add_comm] using x.re_symm (Complex.I • y) (Complex.I • z)
  pos y hy := by simpa [riemannForm, field] using x.isPosRiemann.riemannForm_pos y hy
  adjoint := by simp [← adjoint]
  riemannForm_integral := by
    rw [x.riemannForm_smul_add_pullForm]
    exact x.isAppellHumbert_periodLattice.le_dualLattice
  star_eq_one_sub := D.star_beta

/-- Let `ρ` map `𝓞 E` into the valuation ring of `v`, agreeing with `Φ v₀`, and let the prime of
`𝓞 E` below the maximal ideal of the valuation ring be good for `D`. Then the theta torus `x` has
good reduction for `v` (`New.ThetaTori.HasGoodReduction` for `x.automorphyForm`, `x.multiplier` and
`D.paddedNorm`), and the order of `D.dualTorsion` has valuation `1`. -/
lemma New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one {E : Type} [Field E] [CMBase E]
    {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}
    {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (hw : D.IsGoodAt (Ideal.comap ρ (maximalIdeal v.valuationSubring))) :
    HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm ∧ v (Nat.card D.dualTorsion) =
      1 := by
  -- Apply `hasMultiplicativeNorm_of_expanding` with `c = star a`, where `a` generates a high power
  -- of the second prime `w` that contains `p` and `β - b`, and is large at all complex embeddings.
  obtain ⟨⟨hr, hT⟩, p, b, hp, hp_mem, hb_mem, h_coprime, -, h_second⟩ := hw
  obtain ⟨w, hw_ne, hp_w, hb_w⟩ := h_second
  have v_eq_one {y : 𝓞 E} (hy : y ∉ comap ρ (maximalIdeal v.valuationSubring)) :
      v (Φ v₀ y.val) = 1 := by
    rw [← hρ]
    exact (integers v).one_of_isUnit (of_not_not hy)
  have hvT : v (Nat.card D.dualTorsion) = 1 := by simpa using v_eq_one hT
  have hvr : v D.paddedNorm = 1 := by simpa using v_eq_one hr
  have hvp : v p < 1 := by simpa [v.mem_maximalIdeal_iff] using hp_mem
  have hvβ : v (starRingEnd ℂ (Φ v₀ D.β.val) - b) = 1 := by
    simpa using v_eq_one (notMem_of_isCoprime_of_mem h_coprime hb_mem)
  -- As `w` is maximal and differs from the prime of `ρ`, some `t ∈ w` is a unit at `Φ v₀`.
  obtain ⟨t, ht_w, ht_not⟩ : ∃ t ∈ w.asIdeal, t ∉ comap ρ (maximalIdeal v.valuationSubring) :=
    Set.not_subset.mp fun h_le ↦ hw_ne (w.isMaximal.eq_of_le ne_top' h_le)
  -- The dual lattice lies over `D.dualTorsion`, so multiplying by `Nat.card D.dualTorsion` carries
  -- it into `x.periodLattice`.
  have h_tor : ∀ a ∈ x.automorphyForm.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice :=
    fun a ha ↦
    x.card_nsmul_mem_periodLattice (x.dualLattice_periodLattice.le ha)
  suffices h_norm : HasMultiplicativeNorm v x.periodLattice from
    ⟨{ x.hasGoodReduction_one with
       dual_torsion := ⟨Nat.card D.dualTorsion, hvT, h_tor⟩
       val_eq_one := hvr
       hasMultiplicativeNorm := h_norm }, hvT⟩
  -- Averaging `x.automorphyForm` over multiplication by `i` gives a hermitian form with the same
  -- Riemann form.
  let H : LatticeForm x.periodLattice := (2⁻¹ : ℂ) •
    (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))
  have hp_ndvd : ¬p ∣ Nat.card D.dualTorsion := fun h_dvd ↦ hT (mem_of_dvd _ h_dvd.natCast hp_mem)
  have h_dual_H : ∀ a ∈ H.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice := fun a ha ↦
    h_tor a (by grind [RealComplexForm.dualLattice, x.riemannForm_smul_add_pullForm])
  have h_herm : IsHermitianAction x.periodLattice H x.intAction D.β :=
    x.isHermitianAction_smul_add_pullForm
  refine hasMultiplicativeNorm_of_expanding h_herm hp_ndvd h_dual_H hp hvp ?_
  -- The inverse of `x.intAction c` is `complexMul` of a small vector, and `complexMul` is
  -- continuous at `0`.
  have h_cont : Continuous x.isPeriodMap.complexMul := by
    simp [continuous_clm_apply]
    fun_prop
  refine (h_cont.tendsto' 0 _ (map_zero _)).frequently
    (Metric.nhds_basis_ball.frequently_iff.mpr fun r hr_pos ↦ ?_)
  obtain ⟨a, ⟨k, ha⟩, ha_unit, ha_large⟩ :
      ∃ a : 𝓞 E, (∃ k : ℕ, w.asIdeal ^ k = span {a}) ∧ ¬IsUnit a ∧ ∀ σ : E →+* ℂ, ‖σ a‖⁻¹ < r :=
    exists_pow_eq_span_inv_lt w.one_lt_q hr_pos
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    exact pow_ne_zero k w.ne_bot (by simpa [ha_zero] using ha)
  have dvd_pow {y : 𝓞 E} (hy : y ∈ w.asIdeal) : a ∣ y ^ k := by
    simpa [ha, mem_span_singleton] using pow_mem_pow hy k
  -- If `w` contains a unit at `σ`, then `a` divides a unit among `v`-integers, so it is a unit.
  have unit_at (σ : E →+* ℂ) {y : 𝓞 E} (hy : y ∈ w.asIdeal) (hvy : v (σ y) = 1) : v (σ a) = 1 := by
    obtain ⟨c, hc⟩ := dvd_pow hy
    have v_le (z : 𝓞 E) : v (σ z) ≤ 1 :=
      (integers (v.comap σ)).mem_of_integral (RingOfIntegers.isIntegral_coe z).tower_top
    have h_prod : 1 ≤ v (σ a) * v (σ c) := by
      simpa [hvy] using (congrArg (fun z : 𝓞 E ↦ v (σ z)) hc).le
    exact eq_one_of_one_le_mul_left (v_le a) (v_le c) h_prod
  have h_star_nonunit : ¬IsUnit (star a) := by simpa using ha_unit
  have h_star_dvd : star a ∣ (p : 𝓞 E) ^ k := by simpa using map_dvd starRingAut (dvd_pow hp_w)
  refine ⟨fun u ↦ (Φ u (star a))⁻¹, by simp [pi_norm_lt_iff, hr_pos, ha_large], star a, k, ?_,
    h_star_nonunit, ?_, h_star_dvd, ?_⟩
  · simp [intAction, ← x.realEquiv.eq_symm_apply, funext_iff, ha_ne]
  · -- `a` divides a power of `β - b`, and `star a` a power of its conjugate.
    have h_star : star a ∣ (star D.β - b) ^ k := by simpa using map_dvd starRingAut (dvd_pow hb_w)
    simpa using (h_coprime.pow.mono (dvd_pow hb_w) h_star).symm
  · -- In the standard form of the action the determinant is a product of powers of `Φ v₀ a` (a unit
    -- by `t`), its conjugate and `Φ u a`, `u ≠ v₀` (units by `β - b`, using `D.emb_beta_eq_of_ne`).
    obtain ⟨ε, hε⟩ := x.exists_std_equiv
    have h_v₀ : v (Φ v₀ a.val) = 1 := unit_at _ ht_w (v_eq_one ht_not)
    have h_conj : v (star (Φ v₀) a.val) = 1 := unit_at _ hb_w (by simpa)
    have h_other u (hu : u ≠ v₀) : v (Φ u a.val) = 1 :=
      unit_at _ hb_w (by simpa [D.emb_beta_eq_of_ne u hu])
    simpa [← det_conj _ ε, det_prodMap, piMap, det_pi, hε, h_v₀,
      Subtype.forall'.mp h_other] using Or.inl h_conj

end ArcReduction

end GrhPort6

-- Lib.Shimura.ThetaNormality.RiemannRelation
section GrhPort7

/-!
# Riemann's theta relation and the reduction of theta functions at a valuation

Theta functions `θ_s = x.thetaCoord s` (`s ∈ D.dualTorsion`) of a theta torus
`x : New.ThetaTori.ThetaTorus` and their reduction at a valuation `v` of `ℂ`.

* `New.ThetaTori.ThetaTorus.isCutOutAt_reduction`: under good reduction, the ideal of the reductions
  of all theta vectors `(θ_s z)_s` has the expected ranks and is cut out by the level points.
* `New.ThetaTori.ThetaTorus.riemann_relation`: Riemann's theta relation of degree `D.paddedNorm` in
  one variable.
* `New.ThetaTori.ThetaTorus.exists_forall_valuation_thetaCoord_zero_le`: each `s` is `u + (s - u)`
  with theta constants of largest valuation.
* `New.ThetaTori.ThetaTorus.IsRiemannTuple`, `New.paddingTuple`: the systems of coefficients
  used in Riemann's relation.

Conventions: `x.torsionLift s` is a chosen lift of the torsion class `s`, `x.latticeOver S` the
lattice over a group `S` of classes, `x.intAction a` multiplication by `a ∈ 𝓞 E`, `x.multiplier` the
multiplier χ of the `θ_s`, and e(t) = exp(2πi t); `IsIntegralCoords w p` says that `p` are integral
homogeneous coordinates of a complex vector `w`, one of them a unit.

Notions from other files:
* `New.ThetaTori.ThetaTorus`: a polarised period map to `V`, with reflection matrix `ℓ`, such that
  multiplication by `star a` is adjoint to multiplication by `a ∈ 𝓞 E` for the form
  `x.automorphyForm`. In suitable coordinates `a` acts on `V` diagonally, through the complex
  embeddings of `E`.
* `New.ThetaTori.PeriodMap.thetaCoord`: The theta coordinate `θ_t`, `t ∈ T`: the normalised
  translate (`New.ThetaTori.normalizedShift`) of
  `New.ThetaTori.PeriodMap.exists_generator_thetaSpace` by the chosen lift `a_t` of `t`.
* `New.RealComplexForm.thetaShift` B a: the twisted translation f ↦ (z ↦ exp(−B(a,z) − B(a,a)/2)
  f(z + a)).
* `New.ThetaTori.LatticeForm.thetaNorm`: the supremum over torsion points x of the sizes
  `New.ThetaTori.LatticeForm.sizeAt` v(exp(−B(x,x)/2) f(x)). `New.ThetaTori.HasGoodReduction` asks,
  for an ample type on the lattice L, that this norm be multiplicative, that r > 1 and v(r) = 1, and
  that some N with v(N) = 1 multiply the dual lattice into L.

## Relation to the literature

Known result: Normal generation of sections on abelian varieties, kept under good reduction. Only
degrees that are powers of one integer r are treated, over a rank-one valuation ring of the complex
numbers, where powers of the sup-norm ball of theta functions are the balls and reduction keeps the
ranks. No cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. Here they are stated in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. They are proved by Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.
-/

noncomputable section

namespace New.ThetaTori.ThetaTorus

open Module Submodule NNReal Variety ThetaNull MvPolynomial Complex Function NumberField Finset
  Fintype thetaSpace Finite LatticeForm PeriodMap

attribute [local instance low] Fintype.ofFinite

variable {V E k K : Type} [FinComplexSpace V]
  {v : Valuation ℂ ℝ≥0} [Field E] [CMBase E]
  {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
  (x : ThetaTorus D g ℓ V) [Fintype K]
  (a : K → 𝓞 E) {μ μ' : K → D.dualTorsion} {w : V} {t : D.dualTorsion} (p : K → 𝓞 E × 𝓞 E)

/-- The ring of integers `𝓞 E` acts on the torsion group `D.dualTorsion`: the action of `𝓞 E` on
adelic torsion classes preserves `D.dualTorsion`. -/
instance : Module (𝓞 E) D.dualTorsion :=
  module ⟨_, by
    -- Move `a` across the form: it becomes `star a`, which preserves the kernel of `torsionClass`.
    rintro a ⟨y⟩ hy
    refine (D.mem_dualTorsion _).mpr fun z hz ↦ ?_
    simpa [xiForm, ↓star_smul] using
      (D.mem_dualTorsion y).mp hy (algebraMap E (𝔸f E) (star a) • z)
        (torsionClass.ker.smul_mem (star a) hz)⟩

/-! ### Systems of coefficients -/

/-- The pairs `p l = (a_l, b_l)` in `𝓞 E` satisfy `∑ ā_l a_l = r` and `∑ ā_l b_l = 0`, where
`r = D.paddedNorm` is the degree attached to the PEL datum `D` and `ā` is the complex conjugate
(`star`). -/
def IsRiemannTuple (D : PEL E) : Prop :=
  ∑ l : K, star (p l).1 * (p l).1 = D.paddedNorm ∧ ∑ l : K, star (p l).1 * (p l).2 = 0

/-- For a Riemann tuple `p` with `p l = (a_l, b_l)`, `∑ ā_l a_l = D.paddedNorm`. -/
lemma IsRiemannTuple.sum_star_fst_mul_fst {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D) :
    ∑ l : K, star (p l).1 * (p l).1 = D.paddedNorm :=
  And.left hp

/-- For a Riemann tuple `p` with `p l = (a_l, b_l)`, `∑ ā_l b_l = 0`. -/
lemma IsRiemannTuple.sum_star_fst_mul_snd {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D) :
    ∑ l : K, star (p l).1 * (p l).2 = 0 :=
  And.right hp

/-- The family of coefficient pairs on two copies of the index set `K`: `(0, b_l)` on the first
copy, where `k l = (a_l, b_l)`, and `p l` on the second. -/
def doubledCoeffs (k : K → 𝓞 E × 𝓞 E) : K ⊕ K → 𝓞 E × 𝓞 E := Sum.elim (fun l ↦ (0, (k l).2)) p

/-! ### Products of theta functions and Riemann's relation -/

/-- The function `z ↦ ∏_k θ_{μ_k}(a_k z + b_k w)` on `V`, where `p k = (a_k, b_k)`, `θ_s` is the
theta coordinate `x.thetaCoord s` and `x.intAction a` is multiplication by `a ∈ 𝓞 E` on `V`. -/
def thetaProduct (μ : K → D.dualTorsion) (w z : V) : ℂ :=
  ∏ k : K, x.thetaCoord (μ k) (x.intAction (p k).1 z + x.intAction (p k).2 w)

/-- Let `p k = (a_k, b_k)` with `∑ ā_k a_k = r` and `∑ ā_k b_k = 0` (`hp`), let `∑ ā_k μ_k = t`
(`ht`), and let `y` lie in the lattice over `D.dualTorsion`. Write `x.thetaProduct p μ w` for the
function `z ↦ ∏_k θ_{μ_k}(a_k z + b_k w)`, where `θ_s` is `x.thetaCoord s`. If the twisted
translation (`New.RealComplexForm.thetaShift`) by `a_k u` sends `θ_{μ_k}` to
`χ(a_k u) e(⟨a_k y, μ_k⟩) θ_{μ'_k}` for every `k`, then the twisted translation by `u` for `r B`
sends `x.thetaProduct p μ w` to `χ(u)^r e(⟨y, t⟩)` times `x.thetaProduct p μ' w`. Here `χ` is
`x.multiplier`, and `e(⟨y, s⟩)` (`riemannPhase`) is `exp(2πi E(y, ·))` of the chosen lift of `s`,
with `E` the Riemann form of `B = x.automorphyForm`, and `r` is `D.paddedNorm`. -/
lemma thetaShift_thetaProduct {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D)
    (ht : ∑ k : K, star (p k).1 • μ k = t) {u y : V} (hy_mem : y ∈ x.latticeOver D.dualTorsion)
    (h_shift : ∀ k : K, x.automorphyForm.thetaShift (x.intAction (p k).1 u) (x.thetaCoord (μ k)) =
      (x.multiplier (x.intAction (p k).1 u) * x.automorphyForm.riemannPhase (x.intAction (p k).1 y)
        (x.torsionLift (μ k))) • x.thetaCoord (μ' k)) (z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift u (x.thetaProduct p μ w) z =
      x.multiplier u ^ D.paddedNorm * x.automorphyForm.riemannPhase y (x.torsionLift t) *
        x.thetaProduct p μ' w z := by
  -- Multiply the hypotheses `h_shift k` at `a z + b w` over all `k`; the exponents add up by four
  -- identities. `ht` holds for the lifts only modulo `x.periodLattice`, which pairs integrally
  -- with `y`.
  obtain ⟨hp_norm, hp_orth⟩ := hp
  have h_class : frameTorsionClass g (∑ k, star (p k).1 • ratLift g (μ k)) =
      frameTorsionClass g (ratLift g t) := by
    have h_coe_smul (a : 𝓞 E) (m : D.dualTorsion) :
        ((a • m : D.dualTorsion) : AdelicTorsion E D.Index) = a • (m : AdelicTorsion E D.Index) :=
          rfl
    simpa [map_smul, h_coe_smul] using congrArg Subtype.val ht
  have h_mem : ∑ k, x.intAction (star (p k).1) (x.torsionLift (μ k)) - x.torsionLift t ∈
      x.periodLattice := by
    have h_smul (c : 𝓞 E) (y : D.Index → E) :
        x.intAction c (x.periodPoint y) = x.periodPoint (c • y) := by
      simp [intAction, ← toRealVectors_smul]
    simp only [torsionLift, h_smul, ← map_sum]
    exact x.sub_mem_periodLattice_iff.mpr h_class
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x.automorphyForm.riemannForm y
      (∑ k, x.intAction (star (p k).1) (x.torsionLift (μ k)) - x.torsionLift t) = m :=
    x.dualLattice_periodLattice.ge hy_mem _ h_mem
  -- Moving each coefficient across `x.automorphyForm` by adjunction turns `hp` into identities of
  -- sums.
  have h_norm (z : V) :
      ∑ k, x.automorphyForm u (x.intAction (star (p k).1) (x.intAction (p k).1 z)) = D.paddedNorm *
        x.automorphyForm u z := by
    simpa [map_sum, mul_sum, adjoint] using congrArg
      (fun c : 𝓞 E ↦ x.automorphyForm u (x.intAction c z)) hp_norm
  have h_orth : ∑ k, x.automorphyForm u (x.intAction (star (p k).1) (x.intAction (p k).2 w)) =
    0 := by
    simpa [map_sum, mul_sum, adjoint] using congrArg
      (fun c : 𝓞 E ↦ x.automorphyForm u (x.intAction c w)) hp_orth
  have h_chi : x.automorphyForm.riemannForm
    (x.intAction (D.rescaledBeta * ∑ k, star (p k).1 * (p k).1) u) u =
      x.automorphyForm.riemannForm (x.intAction (D.rescaledBeta * D.paddedNorm) u) u := by
        rw [hp_norm]
  -- `exp (π i r c) = exp (π i c) ^ r`, and `exp (2 π i m) = 1` drops out.
  have h_pow (c : ℂ) : cexp (Real.pi * I * (D.paddedNorm * c)) = cexp (Real.pi * I * c) ^
    D.paddedNorm := by
    simp [← exp_nat_mul, mul_left_comm]
  have h_int (c : ℂ) : cexp (2 * Real.pi * I * (c + m)) = cexp (2 * Real.pi * I * c) := by
    simp [mul_add, exp_add, mul_comm _ (m : ℂ)]
  -- By adjunction and `h_chi` the multipliers give `χ(u) ^ r`; by `hm` the phases give
  -- `e(⟨y, t⟩)`, since `e(m) = 1`.
  have h_multiplier : ∏ k, x.multiplier (x.intAction (p k).1 u) = x.multiplier u ^
    D.paddedNorm := by
    simp [← ofReal_inj, riemannForm_def, mul_sum, mul_left_comm, adjoint, div_eq_inv_mul,
      canonicalMultiplier] at h_chi ⊢
    simp only [← mul_sum] at h_chi
    simp only [← exp_sum, ← mul_sum, h_chi, h_pow]
  have h_phase : ∏ k, x.automorphyForm.riemannPhase (x.intAction (p k).1 y) (x.torsionLift (μ k)) =
      x.automorphyForm.riemannPhase y (x.torsionLift t) := by
    simp [← ofReal_inj, sub_eq_iff_eq_add', map_sub, riemannForm_def,
      torsionLift, periodPoint, adjoint, div_eq_inv_mul] at hm ⊢
    simp only [← mul_sum] at hm
    simp only [← exp_sum, ← mul_sum, hm, h_int]
  -- The twisted translation of the product is the product of the twisted translations: their
  -- exponents add up by `h_norm` and `h_orth`.
  have h_translate : (D.paddedNorm • x.automorphyForm).thetaShift u (x.thetaProduct p μ w) z =
      ∏ k, x.automorphyForm.thetaShift (x.intAction (p k).1 u) (x.thetaCoord (μ k))
        (x.intAction (p k).1 z + x.intAction (p k).2 w) := by
    simp [mul_left_comm, adjoint, div_eq_inv_mul, thetaShift_apply, exp_add,
      exp_neg, thetaProduct]
    simp only [prod_mul_distrib, prod_inv_distrib, ← exp_sum, ← mul_sum, h_orth, h_norm, exp_zero,
      inv_one, one_mul, mul_left_comm (2⁻¹ : ℂ), add_right_comm]
  rw [h_translate, prod_congr rfl fun k _ ↦ congrFun (h_shift k) _]
  simp only [Pi.smul_apply, smul_eq_mul, thetaProduct, ← h_multiplier, ← h_phase, prod_mul_distrib]

/-- Translation by a rational point shifts the indices of a theta product. Let `y` be a rational
vector whose class `[y]` lies in `D.dualTorsion` (`hy`), let `u = x.periodPoint y` be its image in
`V`, and let `p` be a Riemann tuple (`hp`). Then the twisted translation by `u` for `r B` sends
`x.thetaProduct p μ w` to `χ(u)^r e(⟨β u, ∑ ā_k μ_k⟩)` times the product for `μ + a [y]`, where `χ`
is `x.multiplier`, `β = D.rescaledBeta ∈ 𝓞 E`, for which `β u` lies in
`x.latticeOver D.dualTorsion`, `p k = (a_k, b_k)`, `r = D.paddedNorm` and
`B = x.automorphyForm`. -/
lemma thetaShift_periodPoint_thetaProduct {y : D.Index → E}
    (hy : frameTorsionClass g y ∈ D.dualTorsion)
    {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D) (μ : K → D.dualTorsion) (z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift (x.periodPoint y) (x.thetaProduct p μ w) z =
      x.multiplier (x.periodPoint y) ^ D.paddedNorm *
        x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
          (x.torsionLift ↑(∑ k : K, star (p k).1 • μ k)) *
        x.thetaProduct p (μ + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • ⟨frameTorsionClass g y, hy⟩) ∘ p) w z := by
  -- Apply `thetaShift_thetaProduct` with `t = ∑ ā_k μ_k` itself (so `ht` is `rfl`) and the point
  -- `β u`, which lies in the lattice over `D.dualTorsion`.
  refine x.thetaShift_thetaProduct hp (t := ∑ k, star (p k).1 • μ k) rfl
    (x.intAction_rescaledBeta_mem_latticeOver le_rfl (x.mem_latticeOver.mpr hy)) (fun k ↦ ?_) z
  -- `a_k u` is the image of the rational vector `a_k • y`, whose class is `a_k [y]`; the theta law
  -- (`PeriodMap.thetaShift_thetaCoord`) for it gives the factor for `k`.
  have h_act : x.intAction (p k).1 (x.periodPoint y) = x.periodPoint ((p k).1 • y) := by
    simp [intAction, ← toRealVectors_smul]
  have h_class : frameTorsionClass g ((p k).1 • y) =
      (((p k).1 • ⟨frameTorsionClass g y, hy⟩ : D.dualTorsion) : AdelicTorsion E D.Index) :=
        map_smul ..
  rw [h_act]
  simpa [intAction, smul_comm (cmEmbedding (p k).1.val), add_comm, periodPoint, bicharacter] using
    x.thetaShift_thetaCoord h_class (μ k)

/-- Riemann's theta relation in one variable. Here x is a theta torus on V for the PEL datum `D`.
T = `D.dualTorsion` is the finite group of classes pairing trivially with all integral vectors, r =
`D.paddedNorm` ≥ 3, and T[r] = `D.rTorsion` is the r-torsion of T. For a tuple p = (a, b) with
values in 𝓞 E, `x.thetaProduct p μ w` is P(μ; z) = ∏_k θ_{μ_k}(a_k z + b_k w), where θ_s =
`x.thetaCoord s`.

Let p = (a, b) satisfy ∑ ā a = r, ∑ ā b = 0 (`hp`) and ∑ ā μ = t. Let q = (a', b') satisfy the same
with μ' in place of μ, and write P' for the product attached to q. Then |T| P'(μ'; 0) P(μ; z) = √[T
: T[r]] ∑_{s ∈ T} P(μ − a s; 0) P'(μ' + a' s; z), with both products taken at the same point w. -/
lemma riemann_relation {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D)
    (ht : ∑ k : K, star (p k).1 • μ k = t) {q : K → 𝓞 E × 𝓞 E} (hq : IsRiemannTuple q D)
    (ht' : ∑ k : K, star (q k).1 • μ' k = t) [Fintype D.dualTorsion] (z : V) :
    Fintype.card D.dualTorsion * x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z =
      (D.rTorsion.relIndex D.dualTorsion).sqrt *
        ∑ s : D.dualTorsion,
          x.thetaProduct p (μ - (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ p) w 0 *
            x.thetaProduct q (μ' + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ q) w z := by
  -- Both products are theta functions of degree `r` for `x.latticeOver D.rTorsion`, whose dual
  -- lattice is `x.latticeOver D.dualTorsion`; apply Schur orthogonality over the lifts of
  -- `D.dualTorsion`.
  have hr : D.paddedNorm ≠ 0 := x.hasGoodReduction_one.one_lt.ne_bot
  have h_le : x.latticeOver D.rTorsion ≤ x.latticeOver D.lagrangian :=
    x.latticeOver_mono D.torsion_mem_lagrangian
  have h_dual : (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion) =
    x.latticeOver D.dualTorsion := by
    rw [← x.dualLattice_periodLattice]
    refine le_antisymm (dualLattice_nsmul_le hr fun _ ↦ (x.nsmul_mem_latticeOver hr).mp) ?_
    intro u hu l hl
    -- `r • l` lies in `x.periodLattice`, which pairs integrally with `u`.
    simpa using hu _ ((x.nsmul_mem_latticeOver hr).mpr hl)
  have h_discrete : DiscreteTopology (x.latticeOver D.rTorsion) :=
    x.discreteTopology_latticeOver_lagrangian.of_subset h_le
  have h_theta {p : K → 𝓞 E × 𝓞 E} {μ : K → D.dualTorsion} (hp : IsRiemannTuple p D)
      (hμ : ∑ k, star (p k).1 • μ k = t) :
      x.thetaProduct p μ w ∈
        (D.paddedNorm • x.automorphyForm).thetaSpace (L := x.latticeOver D.rTorsion) fun l ↦
          (x.multiplier ^ D.paddedNorm) l * x.automorphyForm.riemannPhase l (x.torsionLift t) := by
    have h_diff (s : D.dualTorsion) : Differentiable ℂ (x.thetaCoord s) :=
      (x.thetaCoord_mem_thetaSpace s).1
    refine ⟨by fun_prop [thetaProduct], fun l hl z ↦ ?_⟩
    -- Each factor is a theta function for `x.latticeOver D.lagrangian`, which contains the
    -- multiples of `l`.
    have h_mem (k : K) : x.intAction (p k).1 l ∈ x.latticeOver D.lagrangian := h_le <| by
      grind [=_ nsmul_mem_latticeOver, PEL.rTorsion, intAction_mem_periodLattice, =_ map_nsmul]
    simp only [Pi.pow_apply]
    rw [mul_right_comm,
      ← x.thetaShift_thetaProduct hp hμ (x.latticeOver_mono D.lagrangian_le_dualTorsion (h_le hl))
        fun k ↦
      thetaShift_of_mem (x.thetaCoord_mem_thetaSpace_lagrangian _) (h_mem k)]
    simp [field, thetaShift_apply, exp_add, exp_neg]
  let pt (s : D.dualTorsion) : (D.paddedNorm • x.automorphyForm).dualLattice
    (L := x.latticeOver D.rTorsion) :=
    ⟨x.torsionLift s, h_dual.ge (x.torsionLift_mem_latticeOver s)⟩
  -- Adding `u` permutes the lifts `pt s` modulo `x.latticeOver D.rTorsion`: `u` is the image of a
  -- rational vector `y`, and `s` goes to the class of `y` plus `s`.
  have h_perm (u : (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion)) :
      ∃ e : D.dualTorsion ≃ D.dualTorsion, ∀ s : D.dualTorsion,
        ↑(u + pt s - pt (e s)) ∈ x.latticeOver D.rTorsion := by
    obtain ⟨y, hy, hyu⟩ : ∃ y : D.Index → E,
      frameTorsionClass g y ∈ D.dualTorsion ∧ x.periodPoint y = u :=
      h_dual.le u.property
    use .addLeft ⟨_, hy⟩
    have h_class_zero (a : AdelicTorsion E D.Index) :
        frameTorsionClass g (y + ratLift g a - ratLift g (frameTorsionClass g y + a)) = 0 := by simp
    simp [pt, ← hyu, ← map_add, ← map_sub, torsionLift, h_class_zero]
  -- The Appell–Humbert datum of degree `r` for which both products are theta functions.
  have h_datum : IsAppellHumbert (L := x.latticeOver D.rTorsion) (D.paddedNorm • x.automorphyForm)
      fun l ↦ (x.multiplier ^ D.paddedNorm) l * x.automorphyForm.riemannPhase l (x.torsionLift t) :=
    ((x.isAppellHumbert_of_le h_le).nsmul _).mul_riemannPhase (x.torsionLift t) x.automorphyForm
  -- Schur orthogonality for the translates by the lifts `pt s`.
  have h_appell :
      ((D.rTorsion.relIndex D.dualTorsion).sqrt : ℂ) *
          ∑ s : D.dualTorsion, (D.paddedNorm • x.automorphyForm).thetaShift (-(pt s : V))
            (x.thetaProduct p μ w) 0 *
            (D.paddedNorm • x.automorphyForm).thetaShift (pt s) (x.thetaProduct q μ' w) z =
        Fintype.card D.dualTorsion * x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z := by
    rw [← x.relIndex_latticeOver, ← h_dual]
    exact h_datum.sum_shift_mul_shift (hp := x.isPosRiemann.nsmul hr) D.dualTorsion pt h_perm
      ⟨_, h_theta hq ht'⟩ ⟨_, h_theta hp ht⟩ 0 z
  rw [← h_appell]
  congr with s
  -- The factors for `-s` and `s` cancel: the multiplier at the lift of `s`, written as an
  -- exponential, has `2 r`-th power `1` (`PeriodMap.riemannPhase_rescaledBeta_eq`).
  have h_phase : x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.torsionLift s))
        (x.periodPoint (ratLift g s)) =
      x.automorphyForm.riemannPhase (x.periodPoint (ratLift g s))
        ((Nat.card D.dualTorsion / 2) • x.torsionLift s) :=
    x.riemannPhase_rescaledBeta_eq (x.torsionLift_mem_latticeOver s)
      (x.torsionLift_mem_latticeOver s) rfl
  have h_multiplier_sq :
      (cexp (Real.pi * I *
        (x.automorphyForm.riemannForm (x.intAction D.rescaledBeta
          (x.realEquiv (toRealVectors (ratLift g s))))
          (x.realEquiv (toRealVectors (ratLift g s))) : ℂ)) ^ D.paddedNorm) ^ 2 = 1 := by
    simpa [two_mul, add_mul, sq, torsionLift, periodPoint, canonicalMultiplier, exp_add, mul_pow]
      using congrArg (fun c : ℂ ↦ c ^ D.paddedNorm) h_phase
  have h_neg : -x.torsionLift s = x.periodPoint (-ratLift g s) := by simp [torsionLift, periodPoint]
  have h_neg_s : (⟨-s.val, neg_mem s.property⟩ : D.dualTorsion) = -s := rfl
  change (D.paddedNorm • x.automorphyForm).thetaShift (-x.torsionLift s) (x.thetaProduct p μ w) 0 *
      (D.paddedNorm • x.automorphyForm).thetaShift (x.torsionLift s) (x.thetaProduct q μ' w) z = _
  -- Translation by `∓` the lift of `s` shifts the indices (`thetaShift_periodPoint_thetaProduct`).
  rw [h_neg, torsionLift, x.thetaShift_periodPoint_thetaProduct (y := -ratLift g s) (by simp) hp,
    x.thetaShift_periodPoint_thetaProduct (y := ratLift g s) (by simp) hq]
  simp [ht, ht', field, sub_eq_add_neg, ← smul_neg, periodPoint, canonicalMultiplier, exp_neg,
    thetaProduct, h_neg_s, h_multiplier_sq]

/-- Let `θ_o(0)` have the largest valuation among the theta constants `θ_t(0)` (`ho`), and let that
valuation be at most those of `θ_{s-u}(0)` and `θ_{-u}(0)` (`h_best`). Then each of `θ_u(0)`,
`θ_{-u}(0)`, `θ_{s-u}(0)` has the largest valuation. -/
private lemma valuation_thetaCoord_le_of_le_inf {s u o : D.dualTorsion}
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (h_best : v (x.thetaCoord o 0) ≤ v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) :
    ∀ i ∈ [u, -u, s - u], ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
  -- The symmetry `PeriodMap.exists_thetaCoord_sign_smul`, used twice at `0`, carries the bound
  -- from `-u` to `u`.
  obtain ⟨η, hη⟩ := x.exists_thetaCoord_sign_smul (-1)
  have h_symm (t : D.dualTorsion) : x.thetaCoord t 0 = η * x.thetaCoord (-t) 0 := by
    simpa using hη 0 t
  -- For `-u` and `s - u` the bound is `h_best` with `ho`.
  have h_rest : ∀ i ∈ [-u, s - u], ∀ t : D.dualTorsion,
    v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
    grind
  refine List.forall_mem_cons.mpr ⟨fun t ↦ ?_, h_rest⟩
  calc v (x.thetaCoord t 0) = v η * v (x.thetaCoord (-t) 0) := by rw [h_symm, map_mul]
    _ ≤ v η * v (x.thetaCoord (-u) 0) := by grw [ho (-t), h_best.trans inf_le_right]
    _ = v (x.thetaCoord u 0) := by rw [h_symm u, map_mul]

/-- The bound on the values of the size function in the proof of
`exists_forall_valuation_thetaCoord_zero_le`. Let `r = D.paddedNorm = k + 3` and `v |T| = 1` (`hv`),
let `θ_o(0) ≠ 0` have the largest valuation `top` among the theta constants (`ho`), and let `u`
maximise `min (v θ_{s-t}(0)) (v θ_{-t}(0))` over `t`, with maximum `best` (`hu`). If every
`v θ_t(z)` is at most `v (exp (B(z, z) / 2)) ρ` (`h_le`), `ρ` the norm of `θ_0`, then at each
torsion point `z` the product of the sizes (`New.ThetaTori.LatticeForm.sizeAt`) of `θ_s`,
`θ_{r o - s}` and `θ_0 ^ (k + 1)`, times `top`, is at most `best ρ ^ r`. The proof applies Riemann's
relation and the ultrametric inequality. Here `T = D.dualTorsion` and `B = x.automorphyForm`. -/
private lemma mul_sizeAt_le_inf_mul_thetaNorm_pow [Fintype D.dualTorsion] {s o u : D.dualTorsion}
    {k : ℕ} (hr_eq : D.paddedNorm = 2 + k + 1) (hv : v (Fintype.card D.dualTorsion) = 1)
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (hu : ∀ t : D.dualTorsion, v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0) ≤
      v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0))
    (h_top : x.thetaCoord o 0 ≠ 0)
    (h_le : ∀ (t : D.dualTorsion) (z : torsionPoints x.periodLattice),
      v (x.thetaCoord t z) ≤ v (exp (x.automorphyForm z z / 2)) * x.automorphyForm.thetaNorm v
        (x.thetaCoord 0))
    (z : torsionPoints x.periodLattice) :
    v (x.thetaCoord o 0) *
        (x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
          (x.thetaCoord (D.paddedNorm • o - s)) *
          ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))) z ≤
      (v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) *
        x.automorphyForm.thetaNorm v (x.thetaCoord 0) ^ D.paddedNorm := by
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  set ρ : ℝ≥0 := x.automorphyForm.thetaNorm v (x.thetaCoord 0)
  set φ := x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) *
    ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))
  let κ : Type := Option (Fin 2 ⊕ Fin k)
  let μ : κ → D.dualTorsion := fun i ↦ i.elim (D.paddedNorm • o - s) (Sum.elim ![s, 0] 0)
  let oneZero : κ → 𝓞 E × 𝓞 E := const κ (1, 0)
  have h_one : IsRiemannTuple oneZero D := by simp [IsRiemannTuple, oneZero, κ, hr_eq]
  -- `|T| θ_o(0) ^ r P(μ; z) = √index ∑ t, P(μ - t; 0) θ_{o + t}(z) ^ r`, where `P(μ; ·)` is the
  -- product of the `θ_{μ i}`.
  have h_sum : ∑ i : κ, star (oneZero i).1 • μ i = ∑ i : κ, star (oneZero i).1 • const κ o i := by
    simp [oneZero, κ, μ, hr_eq]
  let term (t : D.dualTorsion) : ℂ :=
    x.thetaProduct oneZero (μ - (fun c : 𝓞 E × 𝓞 E ↦ c.1 • t) ∘ oneZero) 0 0 *
      x.thetaProduct oneZero (const κ o + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • t) ∘ oneZero) 0 z
  have h_rel :
      (Fintype.card D.dualTorsion : ℂ) * x.thetaProduct oneZero (const κ o) 0 0 *
          x.thetaProduct oneZero μ 0 z = (D.rTorsion.relIndex D.dualTorsion).sqrt * ∑ t :
            D.dualTorsion, term t :=
    x.riemann_relation (w := 0) h_one h_sum h_one rfl z
  have h_bound :
      v (card D.dualTorsion * x.thetaProduct oneZero (const κ o) 0 0 * x.thetaProduct oneZero μ 0 z)
        ≤
        best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^ D.paddedNorm := by
    -- Bound each term on the right of `h_rel` (ultrametric inequality): one constant is at most
    -- `best`, the others at most `top`. `v.leSubmodule c` is the set of `y` with `v y ≤ c`.
    rw [h_rel]
    suffices h_terms : ∑ t : D.dualTorsion, term t ∈
          v.leSubmodule (best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^
            D.paddedNorm) from
      (v.leSubmodule _).smul_mem (Nat.cast (D.rTorsion.relIndex D.dualTorsion).sqrt) h_terms
    refine sum_mem fun t _ ↦ ?_
    have h_pair : v (x.thetaCoord (s - t) 0) * v (x.thetaCoord (-t) 0) ≤ best * top := by
      grw [← min_mul_max, hu t, max_le (ho (s - t)) (ho (-t))]
    calc v _ = v (x.thetaCoord (D.paddedNorm • o - s - t) 0) *
          (v (x.thetaCoord (s - t) 0) * v (x.thetaCoord (-t) 0) * v (x.thetaCoord (-t) 0) ^ k) *
          v (x.thetaCoord (o + t) z) ^ D.paddedNorm := by
            simp [term, oneZero, κ, μ, hr_eq, thetaProduct]
      _ ≤ top * (best * top * top ^ k) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^
        D.paddedNorm := by
        grw [h_pair, ho (D.paddedNorm • o - s - t), ho (-t), h_le]
      _ = _ := by ring
  -- Compare `h_bound` with the goal: with `e = v (exp (B(z, z) / 2))`, the product for `μ` has
  -- valuation `φ z * e ^ r`, and the constant factor has valuation `top ^ r`.
  have h_φ : φ z * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm = v
    (x.thetaProduct oneZero μ 0 z) := by
    simp only [φ, Pi.mul_apply, sizeAt_pow, Pi.pow_apply]
    simp [sizeAt, thetaProduct, oneZero, κ, μ, hr_eq, thetaShift_apply, exp_neg, field, pow_add,
      mul_pow]
  have h_const :
      v ((Fintype.card D.dualTorsion : ℂ) * x.thetaProduct oneZero (const κ o) 0 0) = top ^
        D.paddedNorm := by
    simp [thetaProduct, oneZero, κ, hv, hr_eq, top]
  have h_e_pos : 0 < v (exp (x.automorphyForm z z / 2)) := by simp [Valuation.pos_iff, exp_ne_zero]
  have h_top_pos : 0 < top := by simpa [top, Valuation.pos_iff] using h_top
  refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos h_top_pos (k + 2))
    (pow_pos h_e_pos D.paddedNorm))
  calc top ^ (k + 2) * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm * (top * φ z)
      = v ((Fintype.card D.dualTorsion : ℂ) * x.thetaProduct oneZero (const κ o) 0 0 *
          x.thetaProduct oneZero μ 0 z) := by
        rw [map_mul, h_const, ← h_φ, hr_eq]
        ring
    _ ≤ best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^ D.paddedNorm := h_bound
    _ = top ^ (k + 2) * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm *
      (best * ρ ^ D.paddedNorm) := by ring

/-- Under good reduction at `v` (`h_good`, see `New.ThetaTori.HasGoodReduction`) and
`v |T| = 1` (`hv`), for every `s` in `T = D.dualTorsion` there is `u` such that each of the theta
constants `θ_u(0)`, `θ_{-u}(0)`, `θ_{s-u}(0)` has the largest valuation among all `θ_t(0)`. So `s`
is both a sum `u + (s - u)` and a difference `(s - u) - (-u)` of such indices. -/
lemma exists_forall_valuation_thetaCoord_zero_le (h_good : HasGoodReduction x.automorphyForm
  x.multiplier v D.paddedNorm) (hv : v (Nat.card D.dualTorsion) = 1)
    (s : D.dualTorsion) :
    ∃ u : D.dualTorsion, ∀ i ∈ [u, -u, s - u], ∀ t : D.dualTorsion,
      v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
  -- Let `top` be the largest of the `v (θ_t 0)`, taken at `o`, and `best` the largest of the minima
  -- of `v (θ_{s - t} 0)` and `v (θ_{-t} 0)`, taken at `u`. Riemann's relation for
  -- `θ_{r o - s} θ_s θ_0 ^ (r - 2)` and `θ_o ^ r`, with the multiplicative norm, gives
  -- `top ≤ best`. Here `r = D.paddedNorm`.
  cases nonempty_fintype D.dualTorsion
  obtain ⟨k, hr_eq⟩ : ∃ k : ℕ, D.paddedNorm = 2 + k + 1 :=
    Nat.exists_eq_add_of_lt D.three_le_paddedNorm
  obtain ⟨o, ho⟩ := exists_max fun t : D.dualTorsion ↦ v (x.thetaCoord t 0)
  obtain ⟨u, hu⟩ := exists_max fun t : D.dualTorsion ↦
    v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0)
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  suffices h_best : top ≤ best from ⟨u, x.valuation_thetaCoord_le_of_le_inf ho h_best⟩
  -- All `x.thetaCoord t` have the same norm `ρ > 0`, and they do not all vanish at `0`.
  set ρ : ℝ≥0 := x.automorphyForm.thetaNorm v (x.thetaCoord 0)
  have hρ : 0 < ρ := h_good.thetaNorm_pos (x.thetaCoord_mem_thetaSpace 0) (x.thetaCoord_ne_zero 0)
  have h_top : x.thetaCoord o 0 ≠ 0 := fun h_zero ↦ x.thetaCoord_vector_ne_zero 0 <|
    funext fun t ↦ by simpa [top, h_zero] using ho t
  have h_size_mem (t : D.dualTorsion) : x.automorphyForm.sizeAt v (x.thetaCoord t) ∈
    x.automorphyForm.sizes v :=
    .of_mem_thetaSpace h_good.toIsAmpleType (x.thetaCoord_mem_thetaSpace t)
  have h_le (t : D.dualTorsion) (z : torsionPoints x.periodLattice) :
      v (x.thetaCoord t z) ≤ v (exp (x.automorphyForm z z / 2)) * ρ := by
    simpa [sizeAt, field, thetaNorm_thetaCoord, thetaShift_apply, exp_neg, Valuation.pos_iff] using
      le_iSup_of_mem_sizes (h_size_mem t) z
  -- The norm is multiplicative, so the size `φ` of the product has norm `ρ ^ r`.
  set φ := x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) *
    ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))
  have h_sz_mul : x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) ∈
      (x.automorphyForm + x.automorphyForm).sizes v := by
    simpa [Pi.mul_def] using mul_shift_mem_sizes (h_size_mem s) (h_size_mem (D.paddedNorm • o - s))
      0
  have h_norm : iSup φ = ρ ^ D.paddedNorm := by
    rw [h_good.hasMultiplicativeNorm h_sz_mul
        (.of_mem_thetaSpace (h_good.nsmul k.succ_ne_zero) (pow (x.thetaCoord_mem_thetaSpace 0) _)),
      h_good.hasMultiplicativeNorm (h_size_mem _) (h_size_mem _)]
    grind [thetaNorm_pow, thetaNorm_thetaCoord]
  -- It suffices to bound the values of `φ`: take the supremum and cancel `ρ ^ r`.
  suffices h_value : ∀ z : torsionPoints x.periodLattice, top * φ z ≤ best * ρ ^ D.paddedNorm by
    have h_sup : top * ρ ^ D.paddedNorm ≤ best * ρ ^ D.paddedNorm := by
      simpa [h_norm] using mul_iSup_le h_value
    exact le_of_mul_le_mul_right h_sup (pow_pos hρ D.paddedNorm)
  exact x.mul_sizeAt_le_inf_mul_thetaNorm_pow hr_eq (by simpa using hv) ho hu h_top h_le

/-- Along a surjective ring map `φ : A →+* B`, every form of degree `d` over `B` is the image of a
form of degree `d` over `A`: mapping coefficients by `φ` is surjective on homogeneous
polynomials of degree `d`. -/
lemma surjective_map_homogeneous {σ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Surjective φ) (d : ℕ) :
    Surjective fun f : homogeneousSubmodule σ A d ↦
      (⟨f.val.map φ, f.property.map φ⟩ : homogeneousSubmodule σ B d) := by
  rintro ⟨g, hg⟩
  -- Lift `g` coefficient by coefficient along a right inverse of `φ`.
  let f : MvPolynomial σ A := ∑ m ∈ g.support, monomial m (surjInv hφ (g.coeff m))
  have hf_hom : f ∈ homogeneousSubmodule σ A d :=
    sum_mem fun m hm ↦ isHomogeneous_monomial _ (hg.degree_eq_sum_deg_support hm).symm
  exact ⟨⟨f, hf_hom⟩, Subtype.ext (by simp [f, surjInv_eq])⟩

/-- A form `f` of degree `r ^ j` in the theta coordinates is small at the chart `c` if the theta
function `f(θ)` has norm (`New.ThetaTori.LatticeForm.thetaNorm` at `v` for `r ^ j • B`) below
`‖θ_c‖ ^ (r ^ j)`, the norm of `θ_c ^ (r ^ j)`. Here `r = D.paddedNorm` and
`B = x.automorphyForm`. -/
private def IsSmallForm (c : D.dualTorsion) (j : ℕ)
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) : Prop :=
  (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v
    (aeval x.thetaCoord (f : MvPolynomial D.dualTorsion v.valuationSubring)) <
    x.automorphyForm.thetaNorm v (x.thetaCoord c) ^ D.paddedNorm ^ j

/-- Under good reduction, the forms of degree `r ^ j` in the theta coordinates with integral
coefficients give exactly the norm ball of `θ_c ^ (r ^ j)`: the theta functions of `r ^ j • B` with
norm at most that of `θ_c ^ (r ^ j)` (`h_good.pow j` is good reduction for `r ^ j • B`). Here
`r = D.paddedNorm` and `B = x.automorphyForm`. -/
private lemma range_aeval_thetaCoord_eq_normBall
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) :
    ((aeval x.thetaCoord).toLinearMap.domRestrict
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))).range =
      (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) := by
  rw [LinearMap.range_domRestrict, map_homogeneousSubmodule_eq_formSpan,
    x.formSpan_eq_normBall v h_good]

/-- Smallness is read off from reductions at points that represent the dual lattice. Let `x` have
good reduction at `v` (`h_good`) and let `φ` map the valuation ring of `v` onto a field `k`. Let the
points `a b` represent the dual lattice of `r ^ j • B` modulo `x.periodLattice` (`ha`), and let
`p b` be integral coordinates of the theta vector at `a b` (`hp`). Then a form `f` of degree
`r ^ j` is small at `c` iff its reduction by `φ` vanishes at every point `φ ∘ p b`. Here
`r = D.paddedNorm` and `B = x.automorphyForm`. -/
private lemma isSmallForm_iff_forall_eval_map_eq_zero [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Surjective φ) (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) {I : Type} {a : I → V} {p : I → D.dualTorsion → v.valuationSubring}
    (ha : ∀ u : (D.paddedNorm ^ j • x.automorphyForm).dualLattice, ∃ b : I,
      a b - u ∈ x.periodLattice)
    (hp : ∀ b : I, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (a b)) (p b))
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    x.IsSmallForm c j f ↔ ∀ b : I, (f.val.map φ).eval (φ ∘ p b) = 0 := by
  let ev : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)
    →ₗ[v.valuationSubring] V → ℂ :=
    (aeval x.thetaCoord).toLinearMap.domRestrict
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))
  have h_max (y : v.valuationSubring) : φ y = 0 ↔ v y < 1 := by
    simp [← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
  -- By homogeneity the values of the forms at `p b` are integral coordinates of their values at
  -- `a b`; the power of a unit coordinate is a unit.
  have h_aff (b : I) : IsIntegralCoords (fun g ↦ ev g (a b)) fun g ↦ g.val.eval (p b) := by
    obtain ⟨s, hs_eq, i, hi_unit⟩ : ∃ s : ℂ,
      (∀ t : D.dualTorsion, (p b t : ℂ) = x.thetaCoord t (a b) / s) ∧
        ∃ i : D.dualTorsion, v (p b i) = 1 := hp b
    refine ⟨s ^ D.paddedNorm ^ j, fun g ↦ ?_, ⟨_, isHomogeneous_X_pow i _⟩, by simp [hi_unit]⟩
    simpa [ev, eval_eq, aeval_def, eval₂_eq, hs_eq, div_eq_inv_mul] using
      eval₂_mul_of_isHomogeneous g.property (algebraMap ..) s⁻¹ _
  have h_ball : ev.range = (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) :=
    x.range_aeval_thetaCoord_eq_normBall h_good c j
  show (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (ev f) < x.automorphyForm.thetaNorm v
    (x.thetaCoord c) ^ D.paddedNorm ^ j ↔ _
  simpa [thetaNorm_pow, ← h_max, map_eval] using
    (h_good.pow j).thetaNorm_lt_iff_coords (pow (x.thetaCoord_mem_thetaSpace c) _)
      (pow_ne_zero _ (x.thetaCoord_ne_zero c)) h_ball ha h_aff f

/-- Smallness is read off at the points of the chart `c`. Under good reduction (`h_good`), with
`φ` onto a field and `q z` integral coordinates of the theta vector at every `z ∈ V` (`hq`), a
form `f` of degree `r ^ j` is small at `c` iff its reduction vanishes at each point `φ ∘ q z`
whose coordinate `c` is nonzero. Here `r = D.paddedNorm`. -/
private lemma isSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero [Field k]
    {φ : v.valuationSubring →+* k} (hφ : Surjective φ)
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z : V, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s z) (q z))
      (c : D.dualTorsion) (j : ℕ)
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    x.IsSmallForm c j f ↔ ∀ z : V, φ (q z c) ≠ 0 → (f.val.map φ).eval (φ ∘ q z) = 0 := by
  -- Multiplying `f` by `X c ^ e` to reach degree `r ^ (j + 1)` multiplies norm and radius by the
  -- same factor. In that degree all points of `V` may be used, and `X c ^ e` vanishes exactly
  -- where the coordinate `c` does.
  obtain ⟨e, he_pos, h_deg⟩ : ∃ e > 0, D.paddedNorm ^ (j + 1) = D.paddedNorm ^ j + e :=
    lt_iff_exists_add.mp (Nat.pow_lt_pow_succ (n := j) h_good.one_lt)
  have hρ : 0 < x.automorphyForm.thetaNorm v (x.thetaCoord c) :=
    h_good.thetaNorm_pos (x.thetaCoord_mem_thetaSpace c) (x.thetaCoord_ne_zero c)
  have h_hom : IsHomogeneous (f.val * X c ^ e) (D.paddedNorm ^ (j + 1)) := by
    simpa [h_deg] using f.property.mul (isHomogeneous_X_pow c e)
  let f' : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ (j + 1)) :=
    ⟨f.val * X c ^ e, h_hom⟩
  have h_mul : (D.paddedNorm ^ (j + 1) • x.automorphyForm).thetaNorm v
    (aeval x.thetaCoord (f.val * X c ^ e)) =
      (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (aeval x.thetaCoord f.val) *
        x.automorphyForm.thetaNorm v (x.thetaCoord c) ^ e := by
    have h_mem_ball : aeval x.thetaCoord f.val ∈
        (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) :=
      (x.range_aeval_thetaCoord_eq_normBall h_good c j).le ⟨f, rfl⟩
    rw [map_mul, map_pow, aeval_X, h_deg, add_smul, ← thetaNorm_pow, LatticeForm.thetaNorm,
      sizeAt_mul]
    exact h_good.hasMultiplicativeNorm
      (.of_mem_thetaSpace (h_good.pow j).toIsAmpleType (Submodule.mem_inf.mp h_mem_ball).left)
      (.of_mem_thetaSpace (h_good.nsmul he_pos.ne') (pow (x.thetaCoord_mem_thetaSpace c) e))
  have h_small : x.IsSmallForm c (j + 1) f' ↔ x.IsSmallForm c j f := by
    simp_rw [IsSmallForm, f', h_mul, h_deg, pow_add, mul_lt_mul_iff_left₀ (pow_pos hρ e)]
  rw [← h_small, x.isSmallForm_iff_forall_eval_map_eq_zero hφ h_good c (j + 1)
    (fun u ↦ ⟨(u : V), by simp⟩) hq f']
  simp [f', he_pos.ne', or_iff_not_imp_right]

/-- Under good reduction at `v` (`h_good`), with `φ` onto a field `k`, `q z` integral coordinates of
the theta vector `(θ_s(z))_s` at every `z ∈ V` and `p l` those at the lift of each level point `l`:
if each `N l` has the coordinates `φ ∘ p l` at `t`, then `N` cuts out at `t` the reduced vectors
`φ ∘ q z` (`New.Variety.ThetaNull.IsCutOutAt`). That is: in all charts of the `N l` at `t` and each
chart `c`, the ideal of those vectors with `c`-coordinate ≠ 0, scaled to 1, satisfies
`IsCutOut D.paddedNorm D.exponentBound` with ranks `thetaRanks D.dualTorsion D.paddedNorm` (the
dimensions of the theta spaces of `r ^ j • x.automorphyForm`; for `j ≤ D.exponentBound` the level
points `D.levelTorsion` represent its dual lattice mod `x.periodLattice`) for the affine coordinates
of the `N l` at `t`. Here `r = D.paddedNorm`. -/
lemma isCutOutAt_reduction [Field k] {φ : v.valuationSubring →+* k} (hφ : Surjective φ)
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    {q : V → D.dualTorsion → v.valuationSubring}
      {p : D.levelTorsion → D.dualTorsion → v.valuationSubring}
    (hq_coords : ∀ z : V, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s z) (q z))
    (hp_coords : ∀ l : D.levelTorsion,
      IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (x.torsionLift l)) (p l))
    {S : AlgebraicGeometry.Scheme} {t : AlgebraicGeometry.Spec (CommRingCat.of k) ⟶ S}
    {N : D.levelTorsion → LineBundle S D.dualTorsion}
    (hN_coords : ∀ l : ↥D.levelTorsion, (N l).IsHomogeneousCoords t fun s : D.dualTorsion ↦
      φ (p l s)) :
    IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) N t
      (Set.range fun z : V ↦ φ ∘ q z) := by
  -- In the chart `c` the forms of degree `r ^ j` vanishing at the reduced points are the small
  -- ones, so the ranks are those of the reduced norm balls and may be read at the level points.
  intro chart h_chart c
  have h_dual (j : ℕ) :
      (D.paddedNorm ^ j • x.automorphyForm).dualLattice = x.latticeOver
        (D.dualTorsion.comap (nsmulAddMonoidHom (D.paddedNorm ^ j))) := by
    ext u
    rw [mem_dualLattice_nsmul, x.dualLattice_periodLattice,
      x.nsmul_mem_latticeOver (pow_ne_zero j h_good.one_lt.ne_bot)]
  -- `J` is the ideal of the reduced points in the chart `c`.
  let J : Ideal (MvPolynomial D.dualTorsion k) :=
    ⨅ pt ∈ {pt ∈ Set.range (fun z : V ↦ φ ∘ q z) | pt c ≠ 0},
      RingHom.ker (MvPolynomial.eval fun s : D.dualTorsion ↦ pt s / pt c)
  have h_ideal (j : ℕ) (f : homogeneousSubmodule D.dualTorsion v.valuationSubring
    (D.paddedNorm ^ j)) :
      f.val.map φ ∈ J ↔ x.IsSmallForm c j f := by
    simp +contextual [J, x.isSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero hφ h_good hq_coords,
      eval₂_mul_of_isHomogeneous f.property, div_eq_inv_mul]
  have h_lift (d : ℕ) : Surjective fun f : homogeneousSubmodule D.dualTorsion v.valuationSubring d ↦
      (⟨f.val.map φ, f.property.map φ⟩ : homogeneousSubmodule D.dualTorsion k d) :=
    surjective_map_homogeneous hφ d
  refine ⟨by simp +contextual, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · -- The rank is the dimension of the theta space, whose square is an index of lattices.
    let red : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j) →ₛₗ[φ]
      MvPolynomial D.dualTorsion k ⧸ J :=
      { toFun f := Ideal.Quotient.mk J (f.val.map φ)
        map_add' := by simp
        map_smul' c f := by
          have h_alg :
              algebraMap k (MvPolynomial D.dualTorsion k ⧸ J) (φ c) = Ideal.Quotient.mk J
                (C (φ c)) := rfl
          simp [Algebra.smul_def, h_alg] }
    have h_range : imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j)) = span k
      (Set.range red) := by
      rw [← (imageMod ..).span_eq, map_coe, Set.image_eq_range, ← (h_lift _).range_comp]
      rfl
    have h_zero (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
        red f = 0 ↔ (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (aeval x.thetaCoord f.val) <
          (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v
            (x.thetaCoord c ^ D.paddedNorm ^ j) := by
      rw [thetaNorm_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.trans (h_ideal j f)

    -- The rank is the dimension of the theta space of degree `r ^ j` ...
    have h_ball : ((aeval x.thetaCoord).toLinearMap.domRestrict
          (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))).range =
        (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) :=
      x.range_aeval_thetaCoord_eq_normBall h_good c j
    change finrank k (imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j))) =
      thetaRanks D.dualTorsion D.paddedNorm j
    rw [h_range, (h_good.pow j).finrank_reduction_eq (pow (x.thetaCoord_mem_thetaSpace c) _)
      (pow_ne_zero _ (x.thetaCoord_ne_zero c)) h_ball hφ h_zero]
    -- ... whose square is the index of `x.periodLattice` in the dual lattice.
    rw [← Nat.sqrt_eq' (finrank ..),
      (h_good.pow j).finrank_thetaSpace_sq (hp := (h_good.pow j).isPosRiemann), h_dual,
      x.relIndex_latticeOver]
    simp [thetaRanks]
  · -- For `j ≤ D.exponentBound` the level points represent the dual lattice in degree `r ^ j`
    -- modulo `x.periodLattice`: its classes are killed by the level (`D.mem_torsionBy_level`).
    have h_repr : ∀ u : (D.paddedNorm ^ j • x.automorphyForm).dualLattice, ∃ l : D.levelTorsion,
        x.torsionLift l - u ∈ x.periodLattice := by
      rw [h_dual]
      rintro ⟨_, y, hy_class, rfl⟩
      use ⟨_, D.mem_torsionBy_level _ hj _ hy_class⟩
      simp [torsionLift, sub_mem_periodLattice_iff]
    intro f₀ hf₀
    -- `f₀` is the reduction of a form `f` over the valuation ring.
    obtain ⟨f, hf⟩ := h_lift (D.paddedNorm ^ j) ⟨f₀, hf₀⟩
    obtain rfl : f.val.map φ = f₀ := congrArg Subtype.val hf
    refine (h_ideal j f).trans
      ((x.isSmallForm_iff_forall_eval_map_eq_zero hφ h_good c j h_repr hp_coords f).trans ?_)
    -- The coordinates at `t` are those of `φ ∘ p b` divided by a nonzero one, the coordinate of the
    -- chart `chart b`.
    have h_unit (b : D.levelTorsion) : φ (p b (chart b)) ≠ 0 :=
      ((hN_coords b (chart b)).left.mp (h_chart b)).ne_zero
    simp [hN_coords _ _, h_unit, eval₂_mul_of_isHomogeneous f.property, comp_def, mul_comm (φ _)]

/-- The family of coefficient pairs in `𝓞 E` consisting of `(1, 0)` twice (on the first copy of
`Bool`), `(c, 1)` and `(1, −c̄)` (at `true` and `false` of the second copy), and `(a l, 0)` for
every `l : K`. -/
def _root_.New.paddingTuple (c : 𝓞 E) : Bool ⊕ Bool ⊕ K → 𝓞 E × 𝓞 E :=
  Sum.elim (fun _ : Bool ↦ (1, 0)) (Sum.elim (fun b ↦ cond b (c, 1) (1, -star c)) fun l ↦ (a l, 0))

end New.ThetaTori.ThetaTorus

end

end GrhPort7
