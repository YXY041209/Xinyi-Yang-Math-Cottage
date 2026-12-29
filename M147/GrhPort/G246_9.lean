module

public import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
public import Lib.General.NumberTheory.PadicLimitsValuation
public import Lib.PadicHodge.Kisin.PeriodMatrixFrame
public import Lib.PadicHodge.RadiusLemma
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.PadicHodge.Characters
public import Lib.GaloisRep.Main.Defs
public import Lib.Base
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Cohomology.PointClass.ProjectiveNonvanishing

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.PadicHodge.Limit.CrystallineLimit
section GrhPort0

/-!
# Uniform period bounds and limits of crystalline lattices with bounded jumps

Let `A = New.Period.Amax` and `B = New.Period.Bmax`, with tensor products over `ℤ_p`. A continuous,
trace-nondegenerate `p`-adic limit of continuous crystalline representations with jumps in `[0, h]`
is crystalline. The limit is formulated through representations of the group ring `ℤ_p[G]`,
restricted along a multiplicative map from a local Galois group.

## Main definitions and results

* `New.Period.IsCrystallineUpTo`: crystalline with all Hodge–Tate jumps (`New.Period.jump`) in [0,
  h].
* `New.Period.PadicRep`: a matrix representation of Γ over Q̄_p, bundled with its index set.
* `New.Lift.uniform_period_bound`: one element `a` of the period ring `A = New.Period.Amax` bounds
  the denominators of the periods of all crystalline `ℤ_p`-lattices with Hodge–Tate jumps in
  `[0, h]` (`New.Period.IsCrystallineUpTo`). The element `a` is chosen for the given `Γ`, with its
  `OverGp Γ p` instance (the map `toGp` to `G_p`), and for the given `h`.
* `New.Period.exists_finite_groupRing_quotient`: the image of `ℤ_p[G]` in finitely many continuous
  representations is a finite free `ℤ_p`-algebra with the properties
  `New.Period.IsFiniteGroupRingQuotient`.
* `New.Period.isCrystalline_of_trace_limit`: the limit theorem.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, used in place of Fontaine's
  B_cris), over which crystalline representations are defined; B^+ = A[1/p] is `New.Period.BPlus`.
* `New.IsTraceNondeg`: for a representation r, any x in the span of r(G) with tr(x r(g)) = 0 for all
  g is zero.
* `OverGp Γ p`: a group Γ with a homomorphism `toGp` to G_p = Gal(Q̄_p/Q_p) whose image is open.
* `New.Period.fixedPeriods ρ B F`: the elements of B ⊗ T fixed by `toGp g ⊗ ρ g` for F-almost all g.
* `New.Lift.Chart` c with `c.IsChartOf j`: a chart W(F_q)⟦X⟧ → A_inf with coefficients `WittFq c.f`,
  sending X to z; `IsChartOf j` says that every g in G_p that fixes `WittFq c.f` pointwise and fixes
  θ(z) lies in j(Γ).
* `New.Lift.AdicBasis I A`: for an ideal I of a ring Λ and a Λ-module A, a topological basis of A
  for the I-adic topology, with coordinate forms.

## Relation to the literature

Known; see `Lib.PadicHodge.Limit.TraceLimit` and `Lib.PadicHodge.RadiusLemma` for sources.
-/

/-! ## Crystalline modules with Hodge–Tate jumps in [0, h] -/

namespace New.Period

open TensorProduct Module

variable {p : ℕ} [ThePrime p]
  {Γ T R : Type} [Group Γ] [OverGp Γ p] [AddCommGroup T] [Module ℤ_[p] T] [CommRing R] [Module R T]
  [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] R T]

/-- For `T` flat over `ℤ_p`, the map `A ⊗ T → B ⊗ T` (`periodTensorMap`) induced by the inclusion
of `A = Amax` in `B = Bmax` and the identity of `T` is injective. -/
lemma periodTensorMap_injective [Flat ℤ_[p] T] :
    Function.Injective (periodTensorMap Amax Bmax (LinearMap.id : T →ₗ[ℤ_[p]] T)) :=
  Flat.rTensor_preserves_injective_linearMap (Algebra.algHom ℤ_[p] Amax Bmax).toLinearMap
    (injective_BPlus_Bmax.comp injective_Amax_BPlus)

/-- The representation is crystalline and all its Hodge–Tate jumps, at every γ: R → C_p, lie in
[0, h]. -/
def IsCrystallineUpTo (h : ℕ) (ρ : Representation R Γ T) : Prop :=
  IsCrystalline ρ ∧ ∀ (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (k : ℤ), jump ρ γ k ≠ 0 → 0 ≤ k ∧ k ≤ h

/-- A finite index type m with a group homomorphism Γ → GL_m(ℚ̄_p): a matrix representation of
unspecified dimension. -/
structure PadicRep (Γ : Type*) [Group Γ] (p : ℕ) [ThePrime p] where
  /-- The index set of the rows and columns. -/
  {Index : Type}
  /-- The index set is finite. -/
  [fintypeIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]
  /-- The homomorphism from `Γ` to invertible matrices over the algebraic closure of `ℚ_p`. -/
  rep : Γ →* GL Index (PadicAlgCl p)

attribute [instance] PadicRep.fintypeIndex PadicRep.decEqIndex

/-- For a Z_p-linear map u from T to square matrices over Q̄_p and a vector v, the Z_p-linear
map sending x to u(x)v. -/
noncomputable abbrev applyVec {m : Type*} [Fintype m] (u : T →ₗ[ℤ_[p]] Matrix m m (PadicAlgCl p))
    (v : m → PadicAlgCl p) : T →ₗ[ℤ_[p]] m → PadicAlgCl p :=
  (Matrix.mulVecBilin ℤ_[p] ℤ_[p]).flip v ∘ₗ u

end New.Period

/-! ## The uniform period bound -/

section UniformBound

open New.Period TensorProduct Matrix Module Submodule MulSemiringAction Function algebraMap

/-- **Uniform period bound.** For `Γ` over `G_p` with open image (instance `OverGp Γ p`) and `h : ℕ`
there is `a` in `A = Amax`, a unit in `B = Bmax`, such that for every crystalline `ρ` on `T` with
basis `e` and jumps in `[0, h]`: (a) each `a ⊗ t` lies in the `A`-span of the invariants of `A ⊗ T`;
(b) some `U`, `U'` over `A` have `U U' = a · 1` and `ρ(g) · g(U) = U`, with `ρ(g)` the matrix of
`ρ g` in `e`: the columns of `U` are invariant vectors.
Known result: Dwork's trick (an integral crystalline comparison with a uniform denominator). -/
lemma New.Lift.uniform_period_bound {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ] [OverGp Γ p] (h : ℕ) :
    ∃ a : Amax, IsUnit (a : Bmax) ∧
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] [DecidableEq ι]
        (e : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T}, IsCrystallineUpTo h ρ →
        -- (a)
        (∀ t : T, a ⊗ₜ t ∈ span Amax (fixedPeriods ρ Amax ⊤)) ∧
        -- (b)
        ∃ U U' : Matrix ι ι Amax,
          U * U' = a • 1 ∧
          ∀ g : Γ,
            ((ρ g).toMatrix e e).map ((↑) : ℤ_[p] → Amax) * U.map (fun x : Amax ↦ toGp g • x) =
              U := by
  -- A period matrix `U` of `ρ` has entries in `BPlus = Amax [1/p]`. After a Frobenius power `m`
  -- that depends on `Γ` only, a change of basis fixed by `toGp Γ` brings it into `Amax`. The Kummer
  -- chart `k` of the fixed field of `toGp Γ` has a coordinate `z` and an Eisenstein element `E` of
  -- degree `k.e`; `toGp Γ` fixes its constants `Λ` and `θ z` (`h_fix`).
  obtain ⟨k, h_fix, -⟩ := exists_kummerChart Γ
  -- `m` is `φ ^ l` with `3 k.e ≤ p ^ l` (as the radius lemma asks), `α : Ainf → Amax` is `m`
  -- followed by the structure map, and `a = α (E τ) ^ h`, a unit of `Bmax` as `E τ ∣ μ`.
  let m : FrobGal := (.ofAdd (p.clog (3 * k.e)), 1)
  let α : Ainf →+* Amax := (algebraMap Ainf Amax).comp (toRingHom FrobGal Ainf m)
  have h_unit : IsUnit ((α (k.E * tau) ^ h : Amax) : Bmax) := by
    simpa [α, ← IsScalarTower.algebraMap_apply] using
      (isUnit_smul_of_dvd_mu m k.associated_E_mul_tau_mu.dvd).pow h
  refine ⟨α (k.E * tau) ^ h, h_unit, ?_⟩
  intro T ι _ _ _ _ e ρ hρ
  -- It suffices to prove (b), from which (a) follows.
  refine (and_iff_right_of_imp fun h_matrix t ↦ ?_).mpr ?_
  · -- Claim (a) follows from (b): if `u` is the linear map with matrix `U`, then
    -- `a ⊗ t = U U' (1 ⊗ t)` is a combination of the columns `u (b n)` of `U`, which are invariant.
    let b : Basis ι Amax (Amax ⊗[ℤ_[p]] T) := e.baseChange Amax
    obtain ⟨u, U', h_mul, h_inv⟩ := (toLinAlgEquiv b).symm.surjective.exists.mp h_matrix
    -- apply both sides of `h_mul`, as maps, to `1 ⊗ t`
    have h_comb : (α (k.E * tau) ^ h) ⊗ₜ t = ∑ n, (U' *ᵥ b.repr (1 ⊗ₜ t)) n • u (b n) := by
      simpa [toLinAlgEquiv_apply, smul_tmul'] using
        (congrArg (toLinAlgEquiv b · (1 ⊗ₜ t)) h_mul).symm
    refine Set.mem_of_eq_of_mem h_comb (sum_smul_mem _ _ fun n _ ↦ subset_span fun g ↦ ?_)
    have h_coord : b.equivFun (u (b n)) = ((toLinAlgEquiv b).symm u).col n :=
      funext fun _ ↦ by simp [LinearMap.toMatrixAlgEquiv_apply]
    refine b.equivFun.injective ((equivFun_tensorAction ..).trans ?_)
    rw [h_coord]
    exact congrArg (fun X : Matrix ι ι Amax ↦ X.col n) (h_inv g)
  -- Take a period matrix `U` over `BPlus`, equal over `Bmax` to a matrix `M` with invariant
  -- columns, and its frame: `Q L = τ ^ h` over `Ainf`, `U Z = E ^ h Q`, `Z' Z = E ^ h`, and
  -- `g Z = Z G` with `G` over `Ainf` for `g` fixing `Λ` and `θ z` (`Z_gal`).
  obtain ⟨hρ_crys, hρ_jumps⟩ := hρ
  obtain ⟨M, U, v, M_inv, -, hU, hUM⟩ :=
    k.chart_isChartOf.exists_isPeriodMatrixOf 0 h hρ_crys e (hρ_jumps _)
  rw [zero_add, pow_zero] at hU
  rw [pow_zero, one_smul] at hUM
  obtain ⟨Q, L, Z, Z', -, hQL, hZ, hUZ, hZ', -, Z_gal⟩ := hU.exists_frame
  -- The radius lemma, for `t` with `t z = [ε] z`, gives `m Z = C V` with `V` invertible over
  -- `Amax` and `C` fixed by whatever fixes `Λ`, so by `toGp Γ`.
  obtain ⟨t, ht⟩ := k.exists_smul_z 1
  obtain ⟨G, hG⟩ := Z_gal _ (h_fix t.val)
  obtain ⟨V, C, hC, hV, -⟩ :=
    k.radius_lemma (h_fix t.val) (by simpa using ht) hZ hZ' hG (p.le_pow_clog Fact.out _) 0
  -- on matrices: `act x` is the action of `x`, and `incl` the inclusion of `Amax` in `BPlus`
  let act (x : FrobGal) : Matrix ι ι BPlus →+* Matrix ι ι BPlus :=
    (toRingHom FrobGal BPlus x).mapMatrix
  let incl : Matrix ι ι Amax →+* Matrix ι ι BPlus := (algebraMap Amax BPlus).mapMatrix
  have h_act_Z : act m Z = C * incl V.val := by
    simpa [← ext_iff, act, m, incl, FrobGal.smul_def] using hV
  -- The new matrix is `α (E ^ h Q) V⁻¹`, over `Amax`; over `BPlus` it equals `(m U) C`.
  have h_new_matrix : incl ((k.E.1 ^ h • Q).map α * V.val⁻¹) = act m U * C := by
    -- multiplied by `incl V`, both sides become `m (U Z) = m (E ^ h Q)`
    have h_mul_V : incl ((k.E.1 ^ h • Q).map α) = act m U * C * incl V.val := by
      rw [mul_assoc, ← h_act_Z, ← map_mul]
      simp [← ext_iff, hUZ, incl, act, α, Algebra.smul_def (A := BPlus),
        ← IsScalarTower.algebraMap_apply]
    rw [map_mul, ← coe_units_inv, h_mul_V, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  refine ⟨(k.E.1 ^ h • Q).map α * V.val⁻¹, V * L.map α, ?_, fun g ↦ ?_⟩
  · -- `α (E ^ h Q) V⁻¹ · V α L = α (E ^ h τ ^ h)`, as `Q L = τ ^ h`
    simpa [mul_assoc, Matrix.map_smul', mul_pow, mul_smul] using
      congrArg (fun X : Matrix ι ι Ainf ↦ α (k.E.1 ^ h) • X.map α) hQL
  · -- Invariance can be checked over `BPlus`: `U` is invariant, `m` commutes with `toGp g`, and
    -- `toGp g` fixes `C`.
    -- `using!`: the coercions from `ℤ_p` and `Amax` to `Bmax` agree with the composite maps only
    -- after unfolding
    have U_inv : (repMatrix ρ e g).map (↑) * act (1, toGp g) U = U :=
      map_injective injective_BPlus_Bmax (by simpa [← hUM, comp_def] using! M_inv g)
    have incl_gal (X : Matrix ι ι Amax) :
        incl (X.map fun x ↦ toGp g • x) = act (1, toGp g) (incl X) :=
      ext fun _ _ ↦ (smul_algebraMap_eq_algebraMap_smul (A := Amax) (toGp g) _).symm
    have C_fix : act (1, toGp g) C = C := hC _ (h_fix g).left
    apply map_injective injective_Amax_BPlus
    change incl _ = incl _
    -- `using!`: the matrix of `ρ g` with entries cast to `Amax` and then to `BPlus` matches the one
    -- in `U_inv` only after unfolding the casts
    simpa [map_mul, incl_gal, ↓h_new_matrix, mul_assoc, C_fix, act, m, comp_def, smul_smul] using!
      congrArg (act m · * C) U_inv

end UniformBound

/-!
## Limits of crystalline representations in group-ring form

A continuous, trace-nondegenerate `p`-adic limit of continuous crystalline representations with
jumps in `[0, h]` is crystalline.

Representations of a compact group `G` are extended to the group ring (`New.Period.groupRingHom`)
and restricted along a multiplicative map `w : Δ →* ℤ_p[G]` from a local Galois group
(`New.Period.viaGroupRing`).
-/

section CrystallineLimit

namespace New.Period

open TensorProduct Matrix MonoidAlgebra Submodule Finset LinearMap Algebra Module Lift nsmulRange
  NeZero ContinuousMap Set Metric IsLocalRing PadicInt WittVector

variable {p : ℕ} [ThePrime p]
  {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G] [CompactSpace G]
  {ι : I → Type} [∀ η, Finite (ι η)]
  (w : Δ →* ℤ_[p][G]) (σ : PadicRep G p) {R : PadicRep G p}

/-- For a matrix representation σ: G→GL_m(Q̄_p), the Z_p-algebra homomorphism from the group
ring Z_p[G] to m×m matrices over Q̄_p extending σ. -/
noncomputable abbrev groupRingHom : ℤ_[p][G] →ₐ[ℤ_[p]] Matrix σ.Index σ.Index (PadicAlgCl p) :=
  MonoidAlgebra.lift ℤ_[p] (Matrix σ.Index σ.Index (PadicAlgCl p)) G
    ((Units.coeHom (Matrix σ.Index σ.Index (PadicAlgCl p))).comp σ.rep)

/-- For a multiplicative map w: Δ→Z_p[G] and a matrix representation σ of G over Q̄_p, the matrix
representation of Δ sending g to σ(w(g)), σ extended linearly. -/
noncomputable abbrev viaGroupRing : Representation (PadicAlgCl p) Δ (σ.Index → PadicAlgCl p) :=
  matrixRep ((groupRingHom σ).toMonoidHom.comp w).toHomUnits

variable (Δ) in
/-- `q : ℤ_p[G] → T` and the maps `u s` from `T` to matrices over `Q̄_p` indexed by `(τ s).Index`
present `T` as a finite free quotient of the group ring `ℤ_p[G]` through which the representations
`τ s` factor; along any multiplicative map `w : Δ → ℤ_p[G]`, `T` is crystalline with jumps in
`[0, h]` if all `τ s`, read along `w`, are. -/
structure IsFiniteGroupRingQuotient (τ : κ → PadicRep G p) (T : AlgCat ℤ_[p])
    (q : ℤ_[p][G] →ₐ[ℤ_[p]] T)
    (u : ∀ s : κ, T →ₐ[ℤ_[p]] Matrix (τ s).Index (τ s).Index (PadicAlgCl p)) : Prop where
  /-- `T` is free as a `ℤ_p`-module. -/
  free : Free ℤ_[p] T
  /-- `T` is finitely generated as a `ℤ_p`-module. -/
  finite : Module.Finite ℤ_[p] T
  /-- `T` is a quotient of the group ring. -/
  surjective : (⇑q).Surjective
  /-- The extension of `τ s` to the group ring (`groupRingHom`) is `u s ∘ q`. -/
  factors : ∀ (s : κ) (y : ℤ_[p][G]), u s (q y) = groupRingHom (τ s) y
  /-- The kernel of `q` is the common kernel of these extensions. -/
  apply_eq_zero_iff : ∀ y : ℤ_[p][G], q y = 0 ↔ ∀ s : κ, groupRingHom (τ s) y = 0
  /-- If every `τ s`, read along `w`, is crystalline with jumps in `[0, h]`, so is `Δ` acting on `T`
  by left multiplication with `q (w g)`. -/
  isCrystallineUpTo : ∀ {h : ℕ} {w : Δ →* ℤ_[p][G]},
    (∀ s : κ, IsCrystallineUpTo h (viaGroupRing w (τ s))) →
      IsCrystallineUpTo h (actionRep ℤ_[p] T (q.toMonoidHom.comp w))

set_option synthInstance.maxHeartbeats 400000 in
variable (Δ) in
/-- For finitely many continuous representations `τ s` of the compact group `G` over `Q̄_p`, there
exist a `ℤ_p`-algebra `T`, a map `q : ℤ_p[G] → T` and maps `u s` from `T` to matrices over `Q̄_p`
indexed by `(τ s).Index`. These present `T` as a finite free quotient of the group ring `ℤ_p[G]`
through which every `τ s` factors (`IsFiniteGroupRingQuotient`). Moreover, for the group `Δ` with
its map to `Gal(Q̄_p/Q_p)` and any multiplicative map `w : Δ → ℤ_p[G]`, `T` is crystalline with
jumps in `[0, h]` whenever all `τ s`, read along `w`, are. -/
lemma exists_finite_groupRing_quotient [IsTopologicalGroup G] [Finite κ] {τ : κ → PadicRep G p}
    (hτ : ∀ s : κ, Continuous (τ s).rep) :
    ∃ (T : AlgCat ℤ_[p]) (q : ℤ_[p][G] →ₐ[ℤ_[p]] T)
        (u : ∀ s : κ, T →ₐ[ℤ_[p]] Matrix (τ s).Index (τ s).Index (PadicAlgCl p)),
      IsFiniteGroupRingQuotient Δ τ T q u := by
  -- `T` is the image of `ℤ_[p][G]` in the product of the matrix algebras.
  let Φ : ℤ_[p][G] →ₐ[ℤ_[p]] ∀ s, Matrix (τ s).Index (τ s).Index (PadicAlgCl p) :=
    AlgHom.pi fun s ↦ groupRingHom (τ s)
  -- Each `τ s` is conjugate by `P s` to a representation `ν s` over the integers `O s` of a finite
  -- extension of `ℚ_[p]`. So the image lies in the product of the finite modules
  -- `P s * M(O s) * (P s)⁻¹`.
  choose O ν P hP using fun s ↦ (eventually_exists_isLatticeIn (hτ s)).exists
  have h_finite : Module.Finite ℤ_[p] Φ.range := by
    let L (s : κ) : Matrix (τ s).Index (τ s).Index (O s) →ₗ[ℤ_[p]]
        Matrix (τ s).Index (τ s).Index (PadicAlgCl p) :=
      mulLeftRight ℤ_[p] ((P s).val, (P s).inv) ∘ₗ (O s).1.val.toLinearMap.mapMatrix
    refine Finite.of_fg ((fg_pi fun s ↦ fg_range (L s)).of_le (S := Φ.range.toSubmodule) ?_)
    rintro _ ⟨y, rfl⟩ s -
    refine ⟨y.lift _ _ _ (ν s), ?_⟩
    have h_conj (g : G) :
        (ν s g).map Subtype.val = (P s).val⁻¹ * (τ s).rep g * (P s).val := by
      simpa using (hP s g).symm
    simp [L, Φ, lift_apply, Finsupp.sum, h_conj, mul_assoc]
  -- It is torsion free, being inside matrices over `Q̄_p`, hence free. `h_torsionFree`, a statement
  -- about all modules over `Q̄_p`, serves as the instance.
  have h_torsionFree := IsTorsionFree.trans_faithfulSMul ℤ_[p] (PadicAlgCl p)
  let u (s : κ) : Φ.range →ₐ[ℤ_[p]] Matrix (τ s).Index (τ s).Index (PadicAlgCl p) :=
    (Pi.evalAlgHom _ _ s).comp Φ.range.val
  refine ⟨.of _ Φ.range, Φ.rangeRestrict, u,
    { free := inferInstance
      finite := h_finite
      surjective := Φ.rangeRestrict_surjective
      factors := fun s y ↦ by simp [u, Φ] -- the maps `u s` recover the `τ s`
      apply_eq_zero_iff := fun y ↦ by simp [Φ, Subtype.ext_iff, funext_iff]
      isCrystallineUpTo := fun {h w} h_crys ↦ ?_ }⟩
  -- The columns of the `u s` are jointly injective equivariant maps from `T` to the `τ s`.
  let f (s : Σ s, (τ s).Index) : Φ.range →ₗ[ℤ_[p]] (τ s.fst).Index → PadicAlgCl p :=
    applyVec (u s.fst).toLinearMap (Pi.single s.snd 1)
  have h_inj (t : Φ.range) (ht : ∀ s : Σ s, (τ s).Index, f s t = 0) : t = 0 := by
    ext s i l
    -- the entry `(i, l)` of `u s t` is the `i`-th coordinate of `f ⟨s, l⟩ t`, which is zero
    simpa [f, u] using congrFun (ht ⟨s, l⟩) i
  have h_equiv (s : Σ s, (τ s).Index) (g : Δ) (t : Φ.range) :
      f s (actionRep ℤ_[p] Φ.range (Φ.rangeRestrict.toMonoidHom.comp w) g t) =
        viaGroupRing w (τ s.fst) g (f s t) := by
    simp [f, u, Φ, -mulVec_single]
  refine ⟨.of_jointly_injective le_top (fun s ↦ (h_crys _).left) f
    (fun s ↦ .of_forall (h_equiv s)) h_inj, fun γ k h_jump ↦ ?_⟩
  -- Every jump of `T` is a jump of some `τ s` (`γ` is the only `ℤ_[p]`-algebra map to `ℂ_[p]`).
  obtain rfl : γ = ofId _ _ := ext_id _ _ _
  obtain ⟨s, hs⟩ :=
    exists_jump_of_linearIndependent (fun s ↦ (h_crys _).left.isPotentiallyCrystalline) _
      (asSemilinear f) (fun s ↦ .of_forall (h_equiv s.fst))
      (linearIndependent_algHom_coord f (finBasis ℤ_[p] Φ.range) h_inj) h_jump
  exact (h_crys s.fst.fst).right _ _ hs

/-- Let `R` be a continuous matrix representation of the compact group `G` whose trace form is
non-degenerate. Let `T` be a finite free `ℤ_p`-algebra, a quotient `q` of `ℤ_p[G]` whose kernel
contains that of `groupRingHom R`, and let `u` map `T` to matrices with `u ∘ q = groupRingHom R`.
Traces define the `p`-adic topology on `T`: for every `k` there is `ε > 0` such that `t ∈ p ^ k T`
as soon as the traces of all `u t * R g` have norm at most `ε`. -/
lemma exists_pos_mem_pow_of_norm_trace_le (hR : Continuous R.rep) (hR_nondeg : IsTraceNondeg R.rep)
    {T : Type*} [Ring T] [Algebra ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {q : ℤ_[p][G] →ₐ[ℤ_[p]] T} {u : T →ₐ[ℤ_[p]] Matrix R.Index R.Index (PadicAlgCl p)}
    (hq : (⇑q).Surjective) (hu : ∀ y : ℤ_[p][G], u (q y) = groupRingHom R y)
    (hq_ker : ∀ y : ℤ_[p][G], groupRingHom R y = 0 → q y = 0) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R.rep g).trace‖ ≤ ε) → t ∈ nsmulRange (p ^ k) T := by
  -- In coordinates `F`, `t ↦ (g ↦ trace (u t * R g))` is a continuous map `Φ` from a compact space
  -- to `C(G, Q̄_p)`, hence closed, and only `0` is sent to `0`.
  let F : T ≃ₗ[ℤ_[p]] Fin (finrank ℤ_[p] T) → ℤ_[p] := (finBasis ℤ_[p] T).equivFun
  have h_cont : Continuous fun x : (Fin (finrank ℤ_[p] T) → ℤ_[p]) × G ↦
      (u (F.symm x.fst) * R.rep x.snd).trace :=
    ((u.toLinearMap ∘ₗ F.symm.toLinearMap).continuous_on_pi.fst'.mul
      (Units.continuous_val.comp hR).snd').matrix_trace
  let Φ : C(Fin (finrank ℤ_[p] T) → ℤ_[p], C(G, PadicAlgCl p)) := curry ⟨_, h_cont⟩
  have hΦ (t : T) (g : G) : Φ (F t) g = (u t * R.rep g).trace :=
    congrArg (fun s ↦ (u s * R.rep g).trace) (F.symm_apply_apply t)
  have hfibre (t : T) (ht : Φ (F t) = 0) : t = 0 := by
    obtain ⟨z, rfl⟩ := hq t
    have h_trace_zero (g : G) : (groupRingHom R z * R.rep g).trace = 0 := by
      simp [← hu, ← hΦ, ht]
    refine hq_ker _ (hR_nondeg _ (span_subset_span ℤ_[p] _ _ ?_) h_trace_zero)
    simp [Finsupp.mem_span_range_iff_exists_finsupp, lift_apply]
  -- So the open set of points whose coordinates all lie in `p ^ k ℤ_p` is a neighbourhood of the
  -- fibre, and it contains the preimage of a ball.
  have hnear : ∀ᶠ φ : C(G, PadicAlgCl p) in nhds 0,
      ∀ x ∈ Φ ⁻¹' {φ}, ∀ i ∈ Set.univ, x i ∈ maximalIdeal ℤ_[p] ^ k := by
    refine Φ.continuous.isClosedMap.eventually_nhds_fiber 0 (F.surjective.forall.mpr fun t ht ↦ ?_)
    refine (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_maximalIdeal_pow _ k).mem_nhds ?_
    simp [hfibre t ht]
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h_ball : Φ (F t) ∈ closedBall 0 ε := by simpa [hΦ, norm_le_of_nonempty] using ht
  have hcoord (i : Fin (finrank ℤ_[p] T)) : F t i ∈ Ideal.span {(p : ℤ_[p])} ^ k := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact hball h_ball (F t) rfl i (Set.mem_univ i)
  rw [← (finBasis ℤ_[p] T).sum_equivFun t]
  exact mem_span_pow_smul_top_iff.mp (sum_mem fun i _ ↦ smul_mem_smul (hcoord i) Submodule.mem_top)

/-- Let `c` be a chart (a Λ-algebra map Λ[[X]] → `A_inf`, Λ = `WittFq c.f`, sending X to z = [ϖ^♭])
for `Δ`: every g in Gal(Q̄_p/Q_p) fixing Λ pointwise and fixing θ(z) lies in the image of `Δ`. Let
`A = Amax` and `W = WittFq c.f`, with an algebra map `W → A` that agrees with `W → Ainf` after both
are mapped to `Bmax` (`halg`), and let `T` be flat over `ℤ_p` with a representation `ρ` of `Δ`.
Finitely many elements of `A ⊗ T` fixed by `Δ` that are linearly independent over `W` stay so over
`A`. -/
lemma linearIndependent_of_mem_fixedPeriods {c : Chart} (hc : c.IsChartOf (Γ := Δ) OverGp.toGp)
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bmax (algebraMap (WittFq c.f) Ainf a))
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Flat ℤ_[p] T] {ρ : Representation ℤ_[p] Δ T}
    {n : Type} [Fintype n] {y : n → Amax ⊗[ℤ_[p]] T} (hy : ∀ i : n, y i ∈ fixedPeriods ρ Amax ⊤)
    (hy_indep : LinearIndependent (WittFq c.f) y) :
    LinearIndependent Amax y := by
  -- It suffices to show independence over `B = Bmax` of the images in `B ⊗ T`.
  suffices hB : LinearIndependent Bmax (periodTensorMap Amax Bmax LinearMap.id ∘ y) by
    -- `Amax → Bmax` is injective, so independence over `Bmax` restricts to `Amax`.
    have h_inj_smul : Function.Injective fun r : Amax ↦ r • (1 : Bmax) := by
      simpa [Algebra.smul_def] using! injective_BPlus_Bmax.comp injective_Amax_BPlus
    exact .of_comp (periodTensorMap Amax Bmax .id) (hB.restrict_scalars h_inj_smul)
  -- The identity of `T` commutes with `ρ`, so the images of the `y i` stay fixed.
  have hfix (i : n) : (periodTensorMap Amax Bmax LinearMap.id ∘ y) i ∈ fixedPeriods ρ Bmax ⊤ :=
    fixedPeriods.periodTensorMap_mem (by simp) (hy i)
  let φ : (n →₀ Bmax) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T :=
    Finsupp.linearCombination Bmax (periodTensorMap Amax Bmax .id ∘ y)
  -- The relations are saturated: if a nonzero multiple of a vector is a relation, so is the vector.
  have h_sat : ∀ b ≠ (0 : Bmax), ∀ v : n →₀ Bmax, b • v ∈ ker φ → v ∈ ker φ := by
    simp +contextual
  -- The relations over `B` form a saturated stable submodule, so invariant relations span it:
  -- it is enough that these vanish.
  refine ker_eq_bot.mp (bot_unique
    (le_of_fixed_mem_of_saturated (Γ := Δ) le_top h_sat (fun a ha g ↦ ?_) fun a ha hinv ↦ ?_))
  · -- The relations are stable under `Δ`, as the `y i` are fixed.
    show toGp g • a ∈ ker φ
    rw [mem_ker, ← eventually_tensorAction_eq hfix a g, mem_ker.mp ha, map_zero]
  -- The coefficients of an invariant relation lie in `W[1/p]`.
  have hcoef (t : n) : ∃ (m : ℕ) (b : WittFq c.f),
      p ^ m * a t = algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax b) := by
    have h_fixed_t (g : Δ) : (1 : Bmax) * toGp g • a t = toGp g • (1 : Bmax) * a t := by
      simpa using DFunLike.congr_fun (hinv g) t
    simpa [halg] using exists_pow_mul_eq_wittFq_mul_of_isChartOf hc one_ne_zero h_fixed_t
  choose m b hb using hcoef
  -- Clearing denominators gives a relation over `W`, which is trivial.
  have hrel : ∑ t : n, (p ^ (univ.sup m - m t) • b t) • y t = 0 := by
    -- the image of this sum in `B ⊗ T` is `p ^ M • φ a = 0`, with `M` the largest exponent
    have h_image : periodTensorMap Amax Bmax .id
        (∑ t : n, (p ^ (univ.sup m - m t) • b t) • y t) = p ^ univ.sup m • φ a := by
      simp [φ, ← algebraMap_smul (R := Amax) Bmax, ← hb, le_sup, smul_sum,
        ← algebraMap_smul (R := WittFq c.f) Amax, ← smul_assoc, ← pow_add, Finsupp.sum_fintype,
        ← mul_assoc, Finsupp.linearCombination]
    exact periodTensorMap_injective (by rw [h_image, mem_ker.mp ha, smul_zero, map_zero])
  have hb₀ (t : n) : b t = 0 := by
    simpa [WittVector.p_nonzero] using Fintype.linearIndependent_iff.mp hy_indep _ hrel t
  ext t
  have hp : (p : Bmax) ≠ 0 := (NeZero.of_faithfulSMul ℚ_[p] Bmax p).out
  simpa [hp, hb₀] using hb t

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `A = Amax`, and let `W = WittFq c.f` be the coefficient ring of a chart `c` for `Δ`, with
an algebra map `W → A` that agrees with `W → Ainf` after both are mapped to `Bmax` (`halg`). Let
`T` be finite free over `ℤ_p` with a representation `ρ` of `Δ`. A `W`-submodule `D` of invariant
elements of `A ⊗ T` is finite free, and `A ⊗_W D → A ⊗ T` is injective. -/
lemma finite_free_of_fixed_periods {c : Chart} (hc : c.IsChartOf (Γ := Δ) OverGp.toGp)
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bmax (algebraMap (WittFq c.f) Ainf a)) {T : Type} [AddCommGroup T]
    [Module ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] {ρ : Representation ℤ_[p] Δ T}
    {D : Submodule (WittFq c.f) (Amax ⊗[ℤ_[p]] T)} (hD : ∀ y ∈ D, y ∈ fixedPeriods ρ Amax ⊤) :
    (⇑(D.subtype.liftBaseChange Amax)).Injective ∧
      Free (WittFq c.f) D ∧ Module.Finite (WittFq c.f) D := by
  have : HasUniqueDiv (Amax ⊗[ℤ_[p]] T) := .of_isTorsionFree Amax _
  have hindep {n : Type} [Fintype n] {y : n → D} (hy : LinearIndependent (WittFq c.f) y) :
      LinearIndependent Amax fun i : n ↦ (y i).val :=
    linearIndependent_of_mem_fixedPeriods hc halg (fun i ↦ hD _ (y i).prop)
      (hy.map' _ D.ker_subtype)
  -- `D` is `p`-adically separated and `p`-torsion free, of rank at most the rank of `A ⊗ T`.
  have hsep : IsHausdorff (Ideal.span {(p : WittFq c.f)}) D :=
    isHausdorff_of_injective_pi _
      (.restrictScalars _ (finBasis Amax _).equivFun.toLinearMap ∘ₗ D.subtype)
      ((finBasis Amax _).equivFun.injective.comp D.injective_subtype)
  have hrank : Module.rank (WittFq c.f) D ≤ finrank Amax (Amax ⊗[ℤ_[p]] T) :=
    rank_le fun s hs ↦ by simpa using (hindep hs).fintype_card_le_finrank
  -- So it is finite free by `free_finite_of_rank_le` (a criterion over a ring complete for a
  -- maximal ideal with two generators), with the ideal `(p)` written as `(0, p)`.
  have : (Ideal.span {(p : WittFq c.f)}).IsMaximal :=
    (isMaximal_iff _).mpr (irreducible p).maximalIdeal_eq.symm
  obtain ⟨hfree, hfinite⟩ : Free (WittFq c.f) D ∧ Module.Finite (WittFq c.f) D :=
    free_finite_of_rank_le span_insert_zero.symm hsep (by simp [ne, Nat.cast_smul_eq_nsmul]) _ hrank
      (by simp)
  -- A basis of `D` stays independent over `A`.
  refine ⟨injective_of_linearIndependent ((finBasis ..).baseChange _).span_eq ?_, hfree, hfinite⟩
  simpa [Function.comp_def] using hindep (finBasis ..).linearIndependent

/-- A finite free module over `Amax` is `p`-adically separated and complete: the bundle of
`eq_zero_of_forall_mem_nsmulRange` and `exists_forall_sub_mem_nsmulRange_of_sub_mem`. -/
lemma separated_and_complete_of_free (M : Type) [AddCommGroup M] [Module Amax M] [Free Amax M]
    [Module.Finite Amax M] :
    (∀ x : M, (∀ k : ℕ, x ∈ nsmulRange (p ^ k) M) → x = 0) ∧
    ∀ s : ℕ → M, (∀ {k m : ℕ}, k ≤ m → s k - s m ∈ nsmulRange (p ^ k) M) →
      ∃ x : M, ∀ k : ℕ, s k - x ∈ nsmulRange (p ^ k) M := by
  simpa only [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff, SModEq.sub_mem, sub_zero,
    mem_span_pow_smul_top_iff] using isAdicComplete_of_free (S := Amax) (M := M) (.span {↑p})

/-- In a finite free `Amax`-module, an element that lies in `p ^ k M` for every `k` is zero. -/
lemma eq_zero_of_forall_mem_nsmulRange {M : Type} [AddCommGroup M] [Module Amax M] [Free Amax M]
    [Module.Finite Amax M] {x : M} (hx : ∀ k : ℕ, x ∈ nsmulRange (p ^ k) M) : x = 0 :=
  (separated_and_complete_of_free M).left x hx

/-- In a finite free `Amax`-module, a sequence `s` with `s k - s m ∈ p ^ k M` for `k ≤ m` has a
limit `x`: `s k - x ∈ p ^ k M` for every `k`. -/
lemma exists_forall_sub_mem_nsmulRange_of_sub_mem {M : Type} [AddCommGroup M] [Module Amax M]
    [Free Amax M] [Module.Finite Amax M] {s : ℕ → M}
    (hs : ∀ {k m : ℕ}, k ≤ m → s k - s m ∈ nsmulRange (p ^ k) M) :
    ∃ x : M, ∀ k : ℕ, s k - x ∈ nsmulRange (p ^ k) M :=
  (separated_and_complete_of_free M).right s hs

/-- For finite families `b k` in a module with topological basis `c` there are increasing finite
sets `S k` of indices that give every `b k i` modulo `I ^ k`; the other coordinates of `b k i` lie
in `I ^ k`. -/
lemma exists_monotone_coord_support {Λ A : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    {I : Ideal Λ} (c : AdicBasis I A) {n : ℕ → ℕ} (b : ∀ k : ℕ, Fin (n k) → A) :
    ∃ S : ℕ → Finset c.Index, Monotone S ∧
      (∀ (k : ℕ) (i : Fin (n k)),
        b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule Λ A)) ∧
      ∀ (k : ℕ) (i : Fin (n k)) (s : c.Index), s ∉ S k → c.coord s (b k i) ∈ I ^ k := by
  classical
  -- For each `k`, every large enough finite set of indices approximates all `b k i`; the partial
  -- unions of such sets are increasing.
  choose S hS using fun k : ℕ ↦ show ∃ S₀ : Finset c.Index, ∀ S' ⊇ S₀, ∀ i : Fin (n k),
      b k i - ∑ s ∈ S', c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule Λ A) from
    (Filter.eventually_all.mpr fun i ↦ c.eventually_sub_sum_mem (b k i) k).exists_forall_of_atTop
  refine ⟨partialSups S, (partialSups S).mono, fun k ↦ hS k _ (le_partialSups S k), ?_⟩
  -- The coordinate `s ∉ S k` of the approximating sum is `0`, so that of `b k i` lies in `I ^ k`.
  intro k i s hs
  have h_approx : b k i - Finsupp.linearCombination Λ c.b (∑ s' ∈ partialSups S k,
      Finsupp.single s' (c.coord s' (b k i))) ∈ I ^ k • (⊤ : Submodule Λ A) := by
    simpa using hS k _ (le_partialSups S k) i
  simpa [Finsupp.single_apply, hs] using c.coord_sub_mem_pow h_approx s

/-- Passage to the limit. Let `A = Amax` be an algebra over a `p`-adically complete ring `Λ` with
`(p)` maximal. Let `Q : M → N` and `Q' k : M → N' k` be `A`-linear, with `Q` zero modulo `p ^ k` on
the kernel of `Q' k`, and let `D ⊆ N`, `D' k ⊆ N' k` be `Λ`-submodules (`N` finite free over `A`,
`D` finite free over `Λ` and `p`-saturated, `A ⊗_Λ D' k → N' k` injective) such that the preimages
`Q' k ⁻¹' D' k` decrease and `D` holds the limits of their images. If `x` lies in the `A`-span of
every preimage, then `Q x` lies in the `A`-span of `D`. -/
lemma mem_span_of_forall_mem_span_preimage {Λ : Type} [CommRing Λ] [Algebra Λ Amax]
    [(Ideal.span {(p : Λ)}).IsMaximal] [IsAdicComplete (Ideal.span {(p : Λ)}) Λ] {M N : Type}
    {N' : ℕ → Type} [AddCommGroup M] [Module Amax M] [Module Λ M] [IsScalarTower Λ Amax M]
    [AddCommGroup N] [Module Amax N] [Module Λ N] [IsScalarTower Λ Amax N] [Free Amax N]
    [Module.Finite Amax N] [∀ k : ℕ, AddCommGroup (N' k)] [∀ k : ℕ, Module Amax (N' k)]
    [∀ k : ℕ, Module Λ (N' k)] [∀ k : ℕ, IsScalarTower Λ Amax (N' k)] {Q : M →ₗ[Amax] N}
    {Q' : ∀ k : ℕ, M →ₗ[Amax] N' k} {D : Submodule Λ N} [Free Λ D] [Module.Finite Λ D]
    {D' : ∀ k : ℕ, Submodule Λ (N' k)}
    (hker : ∀ (k : ℕ) (v : M), Q' k v = 0 → Q v ∈ nsmulRange (p ^ k) N)
    (hinj : ∀ k : ℕ, (⇑((D' k).subtype.liftBaseChange Amax)).Injective)
    (hanti : ∀ (k m : ℕ) (v : M), k ≤ m → Q' m v ∈ D' m → Q' k v ∈ D' k)
    (hclosed : ∀ z : N, (∀ k : ℕ, ∃ v : M, Q' k v ∈ D' k ∧ Q v - z ∈ nsmulRange (p ^ k) N) → z ∈ D)
    (hsat : ∀ (k : ℕ) (v : N), p ^ k • v ∈ D → v ∈ D) {x : M}
    (hx : ∀ k : ℕ, x ∈ span Amax (Q' k ⁻¹' D' k)) : Q x ∈ span Amax (D : Set N) := by
  classical
  -- Write `x = ∑ i, b k i • y k i` with `Q' k (y k i) ∈ D' k`. `U s k` is this sum with each
  -- `b k i` replaced by its `s`-th coordinate in a topological basis `c` of `A` over `Λ`.
  choose n b y hy using fun k ↦ mem_span_set'.mp (hx k)
  obtain ⟨c⟩ : Nonempty (AdicBasis (Ideal.span {(p : Λ)}) Amax) := Amax.nonempty_adicBasis Λ rfl
  let U (s : c.Index) (k : ℕ) : M := ∑ i, c.coord s (b k i) • (y k i).val
  have hU (s : c.Index) (k : ℕ) : Q' k (U s k) ∈ D' k := by
    simpa [U] using sum_mem fun i _ ↦ (D' k).smul_mem (c.coord s (b k i)) (y k i).prop
  -- For `k ≤ m` both sums give elements of `A ⊗_Λ D' k` with image `Q' k x`; by injectivity they
  -- agree, and so do their coordinates.
  have hU_compat (s : c.Index) {k m : ℕ} (hkm : k ≤ m) : Q' k (U s k - U s m) = 0 := by
    let v (m : ℕ) (hkm : k ≤ m) : Amax ⊗[Λ] D' k :=
      ∑ i, b m i ⊗ₜ[Λ] (⟨_, hanti k m _ hkm (y m i).prop⟩ : D' k)
    have hv : v k le_rfl = v m hkm := hinj k (by simpa [v, ← hy m] using congrArg (Q' k) (hy k))
    -- Apply the `s`-th coordinate to both sides of `hv`.
    simpa [U, v, sub_eq_zero] using
      congrArg (fun t ↦ (lift (lsmul Λ (D' k) ∘ₗ c.coord s) t).val) hv
  -- So `Q (U s k)` converges to some `z s`, which lies in `D`.
  choose z hz using fun s ↦ exists_forall_sub_mem_nsmulRange_of_sub_mem (s := fun k ↦ Q (U s k))
    fun hkm ↦ by simpa using hker _ _ (hU_compat s hkm)
  lift z to c.Index → D using fun s ↦ hclosed _ fun k ↦ ⟨U s k, hU s k, hz s k⟩
  -- Outside `S k` the coordinates of the `b k i` are divisible by `p ^ k`, hence so is `z s`, also
  -- in `D` because `D` is saturated.
  obtain ⟨S, hS_mono, hS, hcoord⟩ := exists_monotone_coord_support c b
  have hz_small (k : ℕ) (s : c.Index) (hs : s ∉ S k) : z s ∈ nsmulRange (p ^ k) D := by
    have hU_small : U s k ∈ nsmulRange (p ^ k) M :=
      sum_mem fun i _ ↦ mem_span_pow_smul_top_iff.mp (smul_mem_smul (hcoord k i s hs) mem_top)
    obtain ⟨v, hv : p ^ k • v = (z s : N)⟩ : (z s).val ∈ nsmulRange (p ^ k) N := by
      simpa using sub_mem (nsmulRange.map_mem Q hU_small) (hz s k)
    exact ⟨⟨v, hsat k v (by simp [hv])⟩, Subtype.ext hv⟩
  -- So the partial sums of `∑ s, c.b s ⊗ z s` form a Cauchy sequence: the terms added between
  -- `S k` and `S m` lie in `p ^ k (A ⊗_Λ D)`.
  have h_cauchy {k m : ℕ} (hkm : k ≤ m) : ∑ s ∈ S k, c.b s ⊗ₜ[Λ] z s - ∑ s ∈ S m, c.b s ⊗ₜ[Λ] z s ∈
      nsmulRange (p ^ k) (Amax ⊗[Λ] ↥D) := by
    rw [sub_mem_comm_iff, ← sum_sdiff_eq_sub (hS_mono hkm)]
    exact sum_mem fun s hs ↦
      nsmulRange.map_mem (mk Λ Amax _ _) (hz_small k s (Finset.mem_sdiff.mp hs).right)
  -- It converges to some `ω` in `A ⊗_Λ D`.
  obtain ⟨ω, hω⟩ : ∃ ω, ∀ k, ∑ s ∈ S k, c.b s ⊗ₜ[Λ] z s - ω ∈ nsmulRange (p ^ k) (Amax ⊗[Λ] ↥D) :=
    exists_forall_sub_mem_nsmulRange_of_sub_mem h_cauchy
  -- Modulo `p ^ k` the image of `ω` is `∑ s ∈ S k, c.b s • z s ≡ ∑ s ∈ S k, c.b s • Q (U s k)`,
  -- which is `∑ i, (∑ s ∈ S k, c.coord s (b k i) • c.b s) • Q (y k i) ≡ Q x`.
  suffices hω_eq : Q x = D.subtype.liftBaseChange Amax ω by
    simpa using (D.subtype.range_liftBaseChange Amax).le ⟨ω, hω_eq.symm⟩
  refine eq_of_sub_eq_zero (eq_zero_of_forall_mem_nsmulRange fun k ↦ ?_)
  have hb_close : ∑ i, (b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s) • Q (y k i) ∈
      nsmulRange (p ^ k) N :=
    sum_mem fun i _ ↦
      nsmulRange.map_mem (toSpanSingleton _ _ (Q (y k i))) (mem_span_pow_smul_top_iff.mp (hS k i))
  have hz_close : ∑ s ∈ S k, c.b s • (Q (U s k) - z s) ∈ nsmulRange (p ^ k) N :=
    sum_mem fun s _ ↦ nsmulRange.map_mem (lsmul _ _ (c.b s)) (hz s k)
  have hω_close :
      D.subtype.liftBaseChange Amax (∑ s ∈ S k, c.b s ⊗ₜ[Λ] z s - ω) ∈ nsmulRange (p ^ k) N :=
    nsmulRange.map_mem _ (hω k)
  -- The sum of these three differences telescopes to `Q x` minus the image of `ω`.
  simpa [U, ← hy k, sub_smul, sum_smul, smul_sum, smul_sub, univ.sum_comm, smul_comm (c.b _)] using
    add_mem (add_mem hb_close hz_close) hω_close

omit [TopologicalSpace G] [CompactSpace G] [∀ η : I, Finite (ι η)] in
/-- The kernel step of `isCrystalline_of_trace_limit`, for `R: PadicRep G p` (any group `G`) and
families `X η` (`η: I`) indexed by `ι η`; `groupRingHom` extends a representation linearly to
`ℤ_p[G]`. Let `u (q y)` extend `R` (`hu`), let traces of `R` bound `p`-divisibility in `T`
(`htrace`), let the trace of `R` be small on the common kernel of each family `X (η k)` (`hη`), and
let each surjection `π k` have as kernel the common kernel of the `X (η l)`, `l ≤ k` (`hπ_ker`).
Then over `Amax` an element killed by `π k` is sent by `q` into `p ^ k (Amax ⊗ T)` and killed by
every `π l`, `l ≤ k`. -/
private lemma baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero {T : AlgCat ℤ_[p]}
    {q : ℤ_[p][G] →ₐ[ℤ_[p]] T} {u : T →ₐ[ℤ_[p]] Matrix R.Index R.Index (PadicAlgCl p)}
    (hu : ∀ y : ℤ_[p][G], u (q y) = groupRingHom R y) {ε : ℕ → ℝ}
    (htrace : ∀ (k : ℕ) (t : T),
      (∀ g : G, ‖(u t * R.rep g).trace‖ ≤ ε k) → t ∈ nsmulRange (p ^ k) T)
    {X : ∀ η : I, ι η → PadicRep G p} {η : ℕ → I}
    (hη : ∀ (k : ℕ) (y : ℤ_[p][G]),
      (∀ x : ι (η k), groupRingHom (X (η k) x) y = 0) → ‖(groupRingHom R y).trace‖ ≤ ε k)
    {T' : ℕ → AlgCat ℤ_[p]} {π : ∀ k : ℕ, ℤ_[p][G] →ₐ[ℤ_[p]] T' k}
    (hπ : ∀ k : ℕ, Function.Surjective (π k))
    (hπ_ker : ∀ (k : ℕ) (y : ℤ_[p][G]), π k y = 0 ↔
      ∀ s : Σ l : Set.Iic k, ι (η l.val), groupRingHom (X (η s.fst.val) s.snd) y = 0)
    {k : ℕ} {v : Amax ⊗[ℤ_[p]] ℤ_[p][G]} (hv : (π k).toLinearMap.baseChange Amax v = 0) :
    q.toLinearMap.baseChange Amax v ∈ nsmulRange (p ^ k) (Amax ⊗[ℤ_[p]] T) ∧
      ∀ l ≤ k, (π l).toLinearMap.baseChange Amax v = 0 := by
  -- First for `z` in `ℤ_p[G]`: the traces of `R` on `z` are small, and `z` lies in the kernel of
  -- `π l` for every `l ≤ k`.
  have hker_π (z : ℤ_[p][G]) (hz : π k z = 0) :
      q z ∈ nsmulRange (p ^ k) T ∧ ∀ l ≤ k, π l z = 0 := by
    have hX₀ (l : ℕ) (hl : l ≤ k) (x : ι (η l)) : groupRingHom (X (η l) x) z = 0 :=
      (hπ_ker k z).mp hz ⟨⟨l, hl⟩, x⟩
    refine ⟨htrace k _ fun g ↦ ?_, fun l hl ↦ (hπ_ker l z).mpr fun s ↦ ?_⟩
    · simpa [hu] using hη k (z * .single g 1) (by simp [hX₀ k le_rfl])
    · exact hX₀ _ (s.fst.prop.trans hl) _
  -- Then after base change: `v` is a sum of elements `a ⊗ z` with `π k z = 0`.
  obtain ⟨v, rfl⟩ : v ∈ Set.range (lTensor Amax (ker (π k).toLinearMap).subtype) :=
    (lTensor_exact Amax (exact_subtype_ker_map (π k).toLinearMap) (hπ k) v).mp hv
  clear hv
  induction v with
  | tmul a z =>
    exact (hker_π z z.prop).imp (nsmulRange.map_mem (mk ℤ_[p] Amax T a)) (by simp +contextual)
  | add x y hx hy =>
    exact ⟨by simpa using add_mem hx.1 hy.1, fun l hl ↦ by simp [hx.2 l hl, hy.2 l hl]⟩

/-- Let `G` be a compact group, `Δ` a group with a homomorphism `j : Δ → G_p` of open image
(`OverGp Δ p`), `w : Δ → ℤ_p[G]` multiplicative, and `R : G → GL_m(ℚ̄_p)` continuous with trace form
non-degenerate on the span of the matrices `R(g)`. Let `X η` be finite families of continuous
representations of `G` over `ℚ̄_p` whose pullbacks `g ↦ X(w(g))` along `w` (`viaGroupRing`, through
the linear extension `groupRingHom` to `ℤ_p[G]`; `η : I`, members indexed by finite `ι η`) are
crystalline (with respect to `j`) with Hodge–Tate jumps in `[0, h]`. If for each `ε > 0` some `X η`
has `‖tr R(y)‖ ≤ ε` for all `y ∈ ℤ_p[G]` killed by every member of `X η`, then the pullback of `R`
along `w` is crystalline. -/
lemma isCrystalline_of_trace_limit [IsTopologicalGroup G]
    {h : ℕ} (hR : Continuous R.rep) (hR_nondeg : IsTraceNondeg R.rep)
    {X : ∀ η : I, ι η → PadicRep G p}
    (hX_crys : ∀ (η : I) (x : ι η), IsCrystallineUpTo h (viaGroupRing w (X η x)))
    (hX : ∀ (η : I) (x : ι η), Continuous (X η x).rep)
    (happrox : ∀ ε > (0 : ℝ), ∃ η : I, ∀ y : ℤ_[p][G],
      (∀ x : ι η, groupRingHom (X η x) y = 0) → ‖(groupRingHom R y).trace‖ ≤ ε) :
    IsCrystalline (viaGroupRing w R) := by
  -- Let `T` be the image of `ℤ_p[G]` under `R`, and `T' k` its image under families `0, …, k`,
  -- chosen so that the kernel of `ℤ_p[G] → T' k` dies in `T / p ^ k`. One period `δ` puts `δ ⊗ 1`
  -- in the `A`-span (`A = Amax`) of the invariants of every `A ⊗ T' k`, hence, in the limit, of
  -- those of `A ⊗ T`. `Λ` is the coefficient ring of a chart for `Δ`, fixed by `Δ` (`hfix`).
  obtain ⟨chart, hfix, -⟩ := exists_kummerChart Δ
  -- `δ ∈ A` is a unit in `Bmax`, and `δ ⊗ t` lies in the `A`-span of the invariants of `A ⊗ L`
  -- for every crystalline lattice `L` with jumps in `[0, h]` and every `t ∈ L`.
  obtain ⟨δ, hδ_unit, hδ⟩ := uniform_period_bound Δ h
  let A : Type := Amax
  let Λ : Type := WittFq chart.f
  -- `Λ` acts on `A` through `Ainf`.
  let h_algebra : Algebra Λ A := Algebra.compHom A (algebraMap Λ Ainf)
  have h_max : (Ideal.span {(p : Λ)}).IsMaximal :=
    (isMaximal_iff _).mpr (irreducible p).maximalIdeal_eq.symm
  -- Torsion-free `A`-modules have no additive torsion (used below as an instance).
  have h_torsionFree := HasUniqueDiv.of_isTorsionFree.{0, 0} A
  -- The invariants of `A ⊗ T` form a `Λ`-module, as the group fixes `Λ`.
  let D {T : AlgCat ℤ_[p]} (q : ℤ_[p][G] →ₐ[ℤ_[p]] T) : Submodule Λ (A ⊗[ℤ_[p]] T) :=
    { carrier := fixedPeriods (actionRep ℤ_[p] T (q.toMonoidHom.comp w)) A ⊤
      add_mem' := by simp +contextual [fixedPeriods]
      zero_mem' := by tauto
      smul_mem' a _ hy g := by
        erw [← algebraMap_smul A, mem_ofPred, tensorAction_smul, hy,
          smul_algebraMap_eq_algebraMap_smul (A := Ainf), (hfix _).1]
        rfl }
  have hD {T : AlgCat ℤ_[p]} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (q : ℤ_[p][G] →ₐ[ℤ_[p]] T) :
      (⇑((D q).subtype.liftBaseChange A)).Injective ∧ Free Λ (D q) ∧ Module.Finite Λ (D q) :=
    finite_free_of_fixed_periods chart.chart_isChartOf (fun _ ↦ rfl) fun _ hy ↦ hy
  -- The lattices `q : ℤ_p[G] → T` and `π k : ℤ_p[G] → T' k`.
  obtain ⟨T, q, u, hT_free, hT_finite, hq, hu, hq_ker, -⟩ :=
    exists_finite_groupRing_quotient Δ fun _ : Unit ↦ hR
  obtain ⟨-, hDq_free, hDq_finite⟩ := hD q
  -- Traces control divisibility by `p ^ k` in `T`, and the trace of `R` is small on the common
  -- kernel of some family `X (η k)`.
  choose ε hε htrace using
    exists_pos_mem_pow_of_norm_trace_le hR hR_nondeg hq (hu ()) fun y hy ↦ (hq_ker y).mpr fun _ ↦ hy
  choose η hη using fun k ↦ happrox (ε k) (hε k)
  -- `T' k` is the image of `ℤ_p[G]` in the families `X (η l)`, `l ≤ k`.
  choose T' π _u' hT' using fun k ↦
    exists_finite_groupRing_quotient Δ fun s : Σ l : Set.Iic k, ι (η l.val) ↦ hX _ s.snd
  have hT'_free (k : ℕ) : Free ℤ_[p] (T' k) := (hT' k).free
  have hT'_finite (k : ℕ) : Module.Finite ℤ_[p] (T' k) := (hT' k).finite
  let Q : A ⊗[ℤ_[p]] ℤ_[p][G] →ₗ[A] A ⊗[ℤ_[p]] T := q.toLinearMap.baseChange A
  let Q' (k : ℕ) : A ⊗[ℤ_[p]] ℤ_[p][G] →ₗ[A] A ⊗[ℤ_[p]] T' k := (π k).toLinearMap.baseChange A
  -- The kernel of `Q' k` dies in `(A ⊗ T) / p ^ k` and in `A ⊗ T' l` for `l ≤ k`.
  have hker {k : ℕ} {v : A ⊗[ℤ_[p]] ℤ_[p][G]} (hv : Q' k v = 0) :
      Q v ∈ nsmulRange (p ^ k) _ ∧ ∀ l ≤ k, Q' l v = 0 :=
    baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero (hu ()) htrace hη (fun k ↦ (hT' k).surjective)
      (fun k ↦ (hT' k).apply_eq_zero_iff) hv
  -- Invariance of `Q' k v`, read in `A ⊗ ℤ_p[G]`.
  have hinv {k : ℕ} {v : A ⊗[ℤ_[p]] ℤ_[p][G]} : Q' k v ∈ D (π k) ↔
      ∀ g : Δ, Q' k (tensorAction A (OverGp.toGp g) (mulLeft ℤ_[p] (w g)) v - v) = 0 :=
    forall_congr' fun g ↦ (tensorAction_periodTensorMap (g := mulLeft ℤ_[p] (w g))
      (by simp) (OverGp.toGp g) v).congr_left.trans sub_mem_ker_iff.symm
  -- The uniform period: `δ ⊗ 1` is in the `A`-span of the `v` with `Q' k v` invariant.
  have hspan (k : ℕ) : δ ⊗ₜ 1 ∈ span A (Q' k ⁻¹' D (π k)) := by
    rw [span_preimage_eq (f := Q' k) (D _).nonempty
      fun x _hx ↦ lTensor_surjective A (hT' k).surjective x]
    exact (hδ (finBasis ℤ_[p] (T' k)) ((hT' k).isCrystallineUpTo fun s ↦ hX_crys _ s.snd)).left _
  -- An element that is invariant modulo every `p ^ k` is invariant.
  have hclosed (z : A ⊗[ℤ_[p]] T)
      (hz : ∀ k : ℕ, ∃ v, Q' k v ∈ D (π k) ∧ Q v - z ∈ nsmulRange (p ^ k) _) : z ∈ D q := by
    refine fun g ↦ eq_of_sub_eq_zero (eq_zero_of_forall_mem_nsmulRange fun k ↦ ?_)
    obtain ⟨v, hv, hvz⟩ := hz k
    let σ := tensorAction A (OverGp.toGp g) (actionRep ℤ_[p] T (q.toMonoidHom.comp w) g)
    have h₁ : σ (Q v) - Q v ∈ nsmulRange (p ^ k) _ := by
      -- `erw`: `σ` is the action on `A ⊗ T` written through `q`, which `rw` does not unfold.
      erw [tensorAction_periodTensorMap (g := mulLeft ℤ_[p] (w g)) (by simp), ← map_sub]
      exact (hker (hinv.mp hv g)).left
    -- `σ z - z = (σ (Q v) - Q v) - σ (Q v - z) + (Q v - z)`
    simpa [σ] using add_mem (sub_mem h₁ (nsmulRange.map_mem σ hvz)) hvz
  -- `D q` is saturated because `A ⊗ T` is torsion free.
  have hsat (k : ℕ) (v : A ⊗[ℤ_[p]] T) (hv : p ^ k • v ∈ D q) : v ∈ D q :=
    fun g ↦ by simpa [NeZero.ne, -nsmul_eq_mul] using hv g
  -- In the limit, `δ ⊗ 1` is in the `A`-span of the invariants of `A ⊗ T`.
  have hδ_span : Q (δ ⊗ₜ 1) ∈ span A (D q : Set (A ⊗[ℤ_[p]] T)) :=
    mem_span_of_forall_mem_span_preimage (fun _ _ hv ↦ (hker hv).left) (fun k ↦ (hD (π k)).left)
      (fun k _ _ hkm hv ↦ hinv.mpr fun g ↦ (hker (hinv.mp hv g)).right k hkm) hclosed hsat hspan
  -- The equivariant map `t ↦ u () t * v` carries this to `δ ⊗ v`, and `δ` is a unit in `Bmax`.
  refine isAdmissible_of_one_tmul_mem_span fun v ↦
    (smul_mem_iff_of_isUnit _ hδ_unit).mp (span_subset_span A _ _ ?_)
  simpa [Q, periodTensorMap, Algebra.smul_def] using
    mapsTo_span (f := periodTensorMap A Bmax (applyVec (u ()).toLinearMap v))
      (fun y hy ↦ fixedPeriods.periodTensorMap_mem (by simp [hu]) hy) hδ_span

end New.Period

end CrystallineLimit

end GrhPort0

-- Lib.ClassField.Avatar.HeckeBaseChange
section GrhPort1

/-!
# Base change of U(1) and Hecke characters, their L-functions and parallel twists

Let `E` be a CM field with CM type `Φ`. A character `ν` of `U(1)(𝔸)` trivial on rational points
gives by base change the Hecke character `x ↦ ν(x / x̄)` of `E`. For `e ≠ 0` and `S` finite, its
`L`-function without the factors at `S ∪ S̄` does not vanish at real `s ≥ 1`. Algebraic Hecke
characters are also base changed along the norm.

## Main definitions and results

* `New.AutChar.L`: the Euler product of the base change, without the factors at `S ∪ S̄`.
* `New.AutChar.HasWeight.L_ne_zero`: for `e ≠ 0` and `S` finite, this `L`-function does not vanish
  at real `s ≥ 1`.
* `New.AutChar.HasWeight.toAlgebraic`: the algebraic Hecke character
  `ν(x / x̄) υ(x)^{-k} |x|^{j - k/2}`, with `υ` the splitting character of `New.SplittingChar`.
* `New.Variety.exists_twist_algHeckeChar`: twisting ρ by ω, controlled at the places w where ω is
  unramified and its type is one natural number d. The twist is by χ^d·μ, with χ the cyclotomic
  character and μ the ℓ-adic avatar of ω|·|^(−d), whose type vanishes over w.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.HeckeChar`: The group of unitary Hecke characters of E: continuous circle-valued characters
  of the idele group trivial on principal ideles.
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.heckeCoeff` φ S: the value of φ at the chosen uniformiser at v for v outside S, and 0 for v
  in S; `New.eulerProd` a is the Euler product ∏_v (1 - a_v q_v^(-s))⁻¹.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne`,
`Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Global.CMSplittingCharacters`
for sources.
-/

noncomputable section

namespace New

/-!
## Base change of U(1) characters: L-function and algebraicity

Conventions: `ν.HasWeight e ψ` says that `ν` has weight `e` at infinity and tame part `ψ` (one
character `ψ w` of each residue field). `star` is complex conjugation, also on places. `χ.finPart`
is the restriction to finite ideles, and `χ.atUniformizer w` is the value at the chosen uniformiser
at `w`.
-/

section AutCharLFunction

open WeilData Finset Complex Real Variety

variable {E : Type _} [Field E] [CMType E] {e : NumberField.InfinitePlace E → ℤ} (ν : AutChar E)

lemma WeilData.charUnramifiedAt_upsilon [SplittingChar E] (v : FinPlace E) :
    CharUnramifiedAt υ.finPart v := by
  simp_all [CharUnramifiedAt, HeckeChar.finPart, upsilon_eq_atUniformizer_zpow v]

/-- The Euler product of the character `x ↦ ν (x / x̄)` of `E`, without the factors at `S ∪ S̄`.
It is the partial Hecke `L`-function if `S ∪ S̄` contains the ramified places. -/
def AutChar.L (S : Set (FinPlace E)) : ℝ → ℂ :=
  eulerProd (heckeCoeff ν.baseChange.finPart (Set.conjClosure S))

namespace AutChar.HasWeight

variable {ν} {S : Set (FinPlace E)}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} [h : ν.HasWeight e ψ]
  {w : FinPlace E} (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1)

include h

/-- Let `ν` have weight `e`. At an idele `y` with finite part `1`, the Hecke character
`y ↦ ν(y / ȳ) υ(y) ^ (-k)` takes the value `∏ w, (y_w / |y_w|) ^ (2 e_w - k)`. -/
lemma baseChange_mul_upsilon_zpow_inv_apply [WeilData E] (k : ℤ) (y : (𝔸 E)ˣ)
    (hy_fin : (y : 𝔸 E).2 = 1) :
    ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ) =
      ∏ w : NumberField.InfinitePlace E, ((y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ^ (2 * e w - k) := by
  let z : (NumberField.InfinitePlace E → ℂ)ˣ := y.map (MonoidHom.fst _ (𝔸f E))
  have hy : y = z.map (MonoidHom.inl _ (𝔸f E)) := Units.ext (Prod.ext rfl hy_fin)
  let u (w : NumberField.InfinitePlace E) : ℂ := z.val w / ‖z.val w‖
  have hu_ne (w : NumberField.InfinitePlace E) : u w ≠ 0 := by
    simpa [u] using (z.isUnit.apply w).ne_zero
  -- At infinity the base change has type `2 e` and `υ` has type `1`.
  have h_base : (ν.baseChange.val y : ℂ) = ∏ w, u w ^ (2 * e w) := by
    simpa [hy] using h.baseChange_apply_inf z
  have h_upsilon : (υ.val y : ℂ) = ∏ w, u w :=
    υ_unit y (by simp [show y.map (MonoidHom.snd _ (𝔸f E)) = 1 from Units.ext hy_fin])
  calc ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ)
      = (ν.baseChange.val y : ℂ) / (υ.val y : ℂ) ^ k := by
        cases k <;> simp [div_eq_mul_inv]
    _ = ∏ w, u w ^ (2 * e w) / u w ^ k := by
        rw [h_base, h_upsilon, ← prod_zpow, prod_div_distrib]
    _ = ∏ w, u w ^ (2 * e w - k) := prod_congr rfl fun w _ ↦ (zpow_sub₀ (hu_ne w) ..).symm

/-- Let `ν` be a character of `U(1)(𝔸)` of weight `e` with tame part `ψ`, and let `υ` be the
splitting character in the Weil data on `E`, whose component at each infinite place `w` is
`z ↦ z / |z|` in the chosen embedding. At an idele `y` with finite part `1`, the rank-`r` space
character `ν.spaceChar r : y ↦ ν(y / ȳ) υ(y) ^ (-r)` takes the value
`∏ w, (y_w / |y_w|) ^ (2 e_w - r)`, where `y_w` is the complex component of `y` at the infinite
place `w`. In this sense it has the weight `e - r / 2`. -/
theorem spaceChar_apply_of_snd_eq_one [WeilData E] (r : ℕ) (y : (𝔸 E)ˣ) (hy_fin : (y : 𝔸 E).2 = 1) :
    ((ν.spaceChar r).val y : ℂ) =
      ∏ w : NumberField.InfinitePlace E, ((y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ^ (2 * e w - r) := by
  rw [AutChar.spaceChar, inv_pow, ← zpow_natCast]
  exact h.baseChange_mul_upsilon_zpow_inv_apply r y hy_fin

/-- Let `ν` have weight `e ≠ 0` and some tame part, and let `S` be finite. Then the `L`-function of
`x ↦ ν(x / x̄)` without the factors at `S ∪ S̄` does not vanish at any real `s ≥ 1` (at `s = 1`
its value is the limit from the right, see `New.eulerProd`). -/
lemma L_ne_zero (hS : S.Finite) (he : e ≠ 0) {s : ℝ} (hs : 1 ≤ s) : ν.L S s ≠ 0 := by
  -- The square of the base change has a nonzero type at infinity, so it is not trivial.
  exact h.isHeckeOfType.eulerProd_ne_zero hS.conjClosure
    ((h.isHeckeOfType.pow 2).ne_one (by positivity)) hs

/-- If the tame part `ψ` of `ν` is trivial at `w` and at `w̄`, the base change of `ν` is unramified
at `w`. -/
lemma charUnramifiedAt (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    CharUnramifiedAt ν.baseChange.finPart w := by
  -- By `exists_baseChange_finPart_locIdele` the value at a local unit `x` is `ψ w` at the reduction
  -- of `x / x̄`, a unit.
  intro x hx
  obtain ⟨h_int, h_eq⟩ := h.exists_baseChange_finPart_locIdele hψ_star x fun _ ↦ hx
  ext
  simp [h_eq, MulChar.one_apply, hψ_w]

/-- Let `ν` have weight `e` and tame part `ψ`, with `ψ w` and `ψ w̄` trivial. Then the Hecke
character `x ↦ ν (x / x̄)` takes mutually inverse values at the chosen uniformisers at `w̄` and at
`w`. -/
lemma atUniformizer_star (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    ν.baseChange.atUniformizer (star w) = (ν.baseChange.atUniformizer w)⁻¹ := by
  have h_unr : CharUnramifiedAt ν.baseChange.finPart (star w) :=
    h.charUnramifiedAt hψ_star (by rwa [star_star])
  -- Conjugation inverts `x / x̄`, so it inverts the value of the base change.
  have h_div (x : (𝔸f E)ˣ) :
      divStar (.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) (star x) : (𝔸 E)ˣ) =
        (divStar (.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) x))⁻¹ :=
    Subtype.ext (Prod.ext (star_mul_star _ _) (star_mul' _ _)).symm
  have h_star (x : (𝔸f E)ˣ) : ν.baseChange.finPart (star x) = (ν.baseChange.finPart x)⁻¹ := by
    simp [HeckeChar.finPart, baseChange_apply_coe_toFun, h_div, Units.ext_iff]
  -- The conjugate of the uniformiser at `w` is a uniformiser at `star w`, where `ν.baseChange` is
  -- unramified.
  simpa [star_locIdele, h_unr.apply_locIdele_eq_zpow (.map _ _), HeckeChar.atUniformizer,
    Units.ext_iff]
    using h_star (locIdele w (uniformizer w))

/-- Let ν be a continuous circle-valued character of the norm-one adeles of the CM field E that is
trivial on E. Suppose ν has weight `e` and tame part `ψ`: almost all residue characters ψ_w are
trivial, and ν(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part. If
ψ_v = 1 for all v ∉ S, then `ν⁻¹` and `ν` have the same `L`-function without the factors at
`S ∪ S̄`. -/
theorem L_inv (hS : ∀ v : FinPlace E, v ∉ S → ψ v = 1) : ν⁻¹.L S = ν.L S := by
  -- The Euler factor of `ν⁻¹` at `v` is that of `ν` at `star v`: both coefficients are `0` on
  -- `S ∪ S̄`, and outside it conjugation of the prime inverts the value of the base change.
  let c : FinPlace E → ℂ := heckeCoeff ν.baseChange.finPart S.conjClosure
  have h_coeff (v : FinPlace E) :
      heckeCoeff ν⁻¹.baseChange.finPart S.conjClosure v = c (star v) := by
    have hv_star : star v ∈ S.conjClosure ↔ v ∈ S.conjClosure := by simp [Set.conjClosure, or_comm]
    unfold c heckeCoeff
    by_cases hv : v ∈ S.conjClosure
    · rw [Set.indicator_of_notMem (not_not.mpr hv),
        Set.indicator_of_notMem (not_not.mpr (hv_star.mpr hv))]
    · obtain ⟨hv_out, hv_star_out⟩ : v ∉ S ∧ star v ∉ S := by
        simpa [Set.conjClosure, not_or] using hv
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem (mt hv_star.mp hv)]
      simpa [HeckeChar.atUniformizer] using
        (h.atUniformizer_star (hS v hv_out) (hS (star v) hv_star_out)).symm
  -- Reindex the sum over the primes by conjugation, which preserves the norm `q`.
  have h_sum (s : ℝ) :
      ∑' v : FinPlace E, Complex.log (1 + -(c (star v) * (v.q : ℂ) ^ (-s : ℂ))) =
        ∑' v : FinPlace E, Complex.log (1 + -(c v * (v.q : ℂ) ^ (-s : ℂ))) := by
    simpa [q_star] using (Function.Involutive.toPerm star star_involutive).tsum_eq
      fun v : FinPlace E ↦ Complex.log (1 + -(c v * (v.q : ℂ) ^ (-s : ℂ)))
  unfold AutChar.L eulerProd
  simp only [h_coeff, h_sum]
  rfl

include hψ_w hψ_star

variable [WeilData E] (k j : ℤ)

open scoped Classical in
/-- For a character ν of U(1)(𝔸) of weight e, the algebraic Hecke character ν(x/x̄) υ(x)^{−k}
|x|^{j−k/2}, of infinity type j + e − k on the CM type, j − e on its conjugate. -/
def toAlgebraic : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := 2 * j - k)
    (m :=
      fun σ ↦
        j +
          if σ = Φ (NumberField.InfinitePlace.mk σ) then
            e (NumberField.InfinitePlace.mk σ) - k
          else
            -e (NumberField.InfinitePlace.mk σ))
    (by simp +arith)
    ((ν.baseChange * (υ ^ k)⁻¹).isHeckeOfType_finPart fun z ↦ by
      -- The type at infinity is `2 * e w - k = (j + (e w - k)) - (j - e w)`.
      rw [h.baseChange_mul_upsilon_zpow_inv_apply k _ rfl]
      refine prod_congr rfl fun w _ ↦ ?_
      congr 1
      simp +arith)

/-- The algebraic character made from `ν` is unramified at `w` if the tame part of `ν` is trivial at
`w` and at `w̄` (the section hypotheses `hψ_w`, `hψ_star`). -/
lemma charUnramifiedAt_toAlgebraic : CharUnramifiedAt (h.toAlgebraic k j).val.fst w := by
  -- The three factors `baseChange ν`, `υ` and the absolute value are each trivial on a local unit
  -- `u`.
  intro u hu
  ext
  simp [toAlgebraic, h.charUnramifiedAt hψ_w hψ_star u hu, charUnramifiedAt_upsilon w u hu, hu]

end AutChar.HasWeight

end AutCharLFunction

/-!
## Base change of algebraic Hecke characters and twists of parallel type

An element ω of `New.AlgHeckeChar` E is a pair (θ, n). Here θ = ω.1.1 is a character of the finite
ideles with open kernel, n = ω.1.2.toAdd is its type, and θ(x) = ∏_σ σ(x)^(−n_σ) on E^×.
`New.GaloisRep.IsSphericalAbove` ρ R J w P says that above w, ρ is unramified or crystalline, its
jump multiplicities are related to J by R, and P kills every geometric Frobenius.
-/

section HeckeTwist

variable {E K₀ : Type _}
  {ℓ : ℕ} [Field E] [EmbeddedNumberField E] [Field K₀] [NumberField K₀] [ThePrime ℓ]

open Polynomial GaloisRep Units Fintype Period

/-- For the norm from `E` to `K₀`: `∏ s, s (N x) ^ n s = ∏ σ, σ x ^ n (σ|K₀)`, the products running
over the complex embeddings of `K₀` and of `E`. -/
lemma prod_norm_zpow [Algebra K₀ E] (x : E) (n : (K₀ →+* ℂ) → ℤ) :
    ∏ s : K₀ →+* ℂ, s (Algebra.norm K₀ x) ^ n s =
      ∏ σ : E →+* ℂ, σ x ^ n (σ.comp (algebraMap K₀ E)) := by
  classical
  -- Group the `σ` by their restriction `s`; the norm is the product over the `σ` that extend `s`.
  rw [← prod_fiberwise fun σ : E →+* ℂ ↦ σ.comp (algebraMap K₀ E)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  let s_algebra : Algebra K₀ ℂ := s.toAlgebra
  let extensions : {σ : E →+* ℂ // σ.comp (algebraMap K₀ E) = s} ≃ (E →ₐ[K₀] ℂ) :=
    { toFun σ := ⟨σ.val, RingHom.congr_fun σ.prop⟩
      invFun τ := ⟨τ, τ.comp_algebraMap⟩ }
  rw [show s (Algebra.norm K₀ x) = ∏ τ : E →ₐ[K₀] ℂ, τ x from Algebra.norm_eq_prod_embeddings ..,
    ← Finset.prod_zpow]
  exact (prod_equiv extensions _ (fun τ ↦ τ x ^ n s)
    fun σ ↦ congrArg (fun t ↦ σ.val x ^ n t) σ.prop).symm

/-- Base change `ω ∘ N` to `E` of an algebraic Hecke character `ω` of `K₀`; its exponent at an
embedding `σ` of `E` is that of `ω` at `σ|K₀`. -/
noncomputable def AlgHeckeChar.baseChange [Algebra K₀ E] (ω : AlgHeckeChar K₀) :
    AlgHeckeChar E where
  val :=
    (ω.1.1.comp (Units.map (adeleNorm K₀ E)),
      Multiplicative.ofAdd fun σ ↦ ω.1.2.toAdd (σ.comp (algebraMap K₀ E)))
  property := by
    refine ⟨ω.2.1.preimage (by fun_prop), fun x ↦ ?_⟩
    -- On a principal idele the norm of ideles is the norm of the fields.
    calc
      (ω.1.1 (map (adeleNorm K₀ E) (principalIdele x)) : ℂ)
      _ = ω.1.1 (principalIdele (x.map (Algebra.norm K₀))) :=
        congrArg (fun y ↦ (ω.1.1 y : ℂ)) (map_adeleNorm_principalIdele x)
      _ = ∏ s : K₀ →+* ℂ, s (Algebra.norm K₀ x.1) ^ (-ω.1.2.toAdd s) := ω.2.2 _
      _ = _ := prod_norm_zpow x.1 _

@[fun_prop]
lemma Selmer.continuous_cyclotomicCharIn :
  Continuous (cyclotomicCharIn (Γ := Gal(Ω/E)) (PadicAlgCl ℓ) Ω ℓ) :=
  (continuous_algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).units_map.comp (continuous_cyclotomicChar ℓ)

/-- The one-dimensional representation of `Gal(Ω/E)` by the scalars `μ g`. -/
def scalarRep (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) : Gal(Ω/E) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp μ

/-- In a chart `L : PadicPlaceEmbedding E A ℓ` at `A` above `ℓ` (`decompRep` restricts to the
decomposition group at `A`; `cyclotomicGp` is the cyclotomic character of its image `L.toGp g`),
twisting the scalar representation of `μ` by the `d`-th power of the cyclotomic character is its
Tate twist by `d`. -/
private lemma decompRep_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) [L : PadicPlaceEmbedding E A ℓ] (g : decompGroup Gal(Ω/E) A)
    (x : Fin 1 → PadicAlgCl ℓ) :
    decompRep (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A g x =
      (cyclotomicGp (L.toGp g) ^ (d : ℤ)).val • decompRep (scalarRep μ) A g x := by
  simp [scalarRep, PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar, mul_smul, ← map_pow,
    ← smul_def]

/-- In a chart at `A` above `ℓ`, the scalar representation of `μ` is the Tate twist by `-d` of its
twist by the `d`-th power of the cyclotomic character. -/
private lemma decompRep_scalarRep_eq_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (A : ClosurePlace) (d : ℕ) [L : PadicPlaceEmbedding E A ℓ]
    (g : decompGroup Gal(Ω/E) A) (x : Fin 1 → PadicAlgCl ℓ) :
    decompRep (scalarRep μ) A g x =
      (cyclotomicGp (L.toGp g) ^ (-d : ℤ)).val •
        decompRep (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A g x := by
  rw [decompRep_scalarRep_cyclotomicCharIn_pow_mul]
  simp [smul_smul, ← mul_pow]

/-- Twisting a character by the `d`-th power of the cyclotomic character keeps it unramified or
crystalline at `A`. -/
lemma isGoodAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ] (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) (h : IsGoodAt (scalarRep μ) A) :
    IsGoodAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A := by
  obtain ⟨h_inertia, h_crys⟩ := h
  -- The cyclotomic character is trivial on inertia away from `ℓ`; the crystalline part passes to
  -- the Tate twist.
  refine ⟨?_, h_crys.tate_twist d (decompRep_scalarRep_cyclotomicCharIn_pow_mul μ A d)⟩
  simpa +contextual [scalarRep, cyclotomicChar_eq_one_of_mem_inertiaGroup (A := A)] using h_inertia

/-- Twisting a character by the `d`-th power of the cyclotomic character lowers its jumps at `A`
by `d`. -/
lemma hasJumpsAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ] (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) (n : (E →+* ℂ) → ℤ)
    (h : HasJumpsAt (scalarRep μ) A fun τ : E →+* ℂ ↦ {n τ + d}) :
    HasJumpsAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A fun τ : E →+* ℂ ↦
      {n τ} := by
  -- The jump `u` of the twist has the multiplicity of the jump `u + d` of `μ`.
  intro L γ τ hτ u
  simp [← jump_twist_cyclotomicGp (-d) (decompRep_scalarRep_eq_cyclotomicCharIn_pow_mul μ A d),
    ← h hτ,
    Multiset.count_singleton]

/-- Let μ be a character of Gal(Ω/E) with values in the algebraic closure of ℚ_ℓ, let A be a place
of Ω, and let s be such that s⁻¹ stabilises A and acts as x ↦ x^q modulo its maximal ideal, with
q ≠ 0. If X − q^d c kills s at A for the one-dimensional representation μ, then X − c kills s at A
for χ_ℓ^d · μ, where χ_ℓ is the ℓ-adic cyclotomic character. "P kills s at A" (`PolyKillsAt`) means
P(r(s)) = 0 when ℓ is a unit at A, and otherwise the Weil-pair condition `New.Period.IsKilledBy`
along every local datum at A. -/
lemma polyKillsAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (A : ClosurePlace) (d : ℕ) (s : Gal(Ω/E)) (q : ℕ)
    (c : PadicAlgCl ℓ) (hq : q ≠ 0) (hs : IsFrob A q s⁻¹)
    (h : PolyKillsAt (scalarRep μ) A s (X - C (q ^ d * c))) :
    PolyKillsAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A s (X - C c) := by
  -- It suffices to show that `q ^ d * (X - c)` kills `s`.
  obtain ⟨h_away, h_above⟩ :
      (A.valuation ℓ = 1 → aeval (scalarRep μ s).val (X - C ((q : PadicAlgCl ℓ) ^ d * c)) = 0) ∧
        ∀ [L : PadicPlaceEmbedding E A ℓ] ⦃hs : s ∈ decompGroup Gal(Ω/E) A⦄ ⦃k : ℕ⦄,
          IsWeilPair (L.toGp ⟨s, hs⟩) k →
            IsKilledBy (decompRep (scalarRep μ) A) ⟨s, hs⟩ k (X - C ((q : PadicAlgCl ℓ) ^ d * c)) :=
    h
  have hq_ne : (q : PadicAlgCl ℓ) ^ d ≠ 0 := by simp [hq]
  -- (the second field binds the chart `L` implicitly, hence `@fun`)
  refine .of_dvd (P := C ((q : PadicAlgCl ℓ) ^ d) * (X - C c))
    ⟨fun hℓ ↦ ?_, @fun L hs_dec k hk ↦ ?_⟩ ((C_mul_dvd hq_ne).mpr dvd_rfl)
  · -- Away from `ℓ` the cyclotomic character takes the value `q` at `s⁻¹`.
    have h_cyc : (q : PadicAlgCl ℓ) = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicChar Ω ℓ s⁻¹) := by
      rw [hs.cyclotomicChar_eq ℓ hℓ]
      simp
    have h_val : aeval (scalarRep μ s).val (X - C (q ^ d * c)) = 0 := h_away hℓ
    -- `simp_all` unfolds the scalar representations and uses `h_cyc` and `h_val`.
    simp_all [sub_eq_zero, Matrix.algebraMap_eq_diagonal, scalarRep, Matrix.diagonal_pow,
      funext_iff]
  · -- Above `ℓ` we have `q = ℓ ^ k`, and the linear Frobenius of `μ` is `ℓ ^ (k * d)` times that
    -- of the twist.
    have h_frob : IsFrob (intQpBar ℓ) q (L.toGp ⟨s, hs_dec⟩)⁻¹ := by
      rwa [← map_inv, L.isFrob_iff]
    have hq_pow : q = ℓ ^ k := hk.eq_pow_of_isFrob h_frob
    obtain ⟨h_pcr, h_killed⟩ :
        IsKilledBy (decompRep (scalarRep μ) A) ⟨s, hs_dec⟩ k (X - C (q ^ d * c)) :=
      h_above hk
    have h_pcr_twist := h_pcr.tate_twist d (decompRep_scalarRep_cyclotomicCharIn_pow_mul μ A d)
    refine ⟨h_pcr_twist, ?_⟩
    rw [C_mul', eval₂_smul, ← h_killed, eq_comm, linearFrob_twist_cyclotomicGp h_pcr_twist hk d
      (decompRep_scalarRep_eq_cyclotomicCharIn_pow_mul μ A d)]
    rw [eval₂_sub, eval₂_C]
    simp [hq_pow, pow_mul, Algebra.smul_def, mul_sub]

/-- Mapping the Hecke polynomial of `t` by a ring homomorphism `f` gives the Hecke polynomial of
`f ∘ t`. -/
lemma map_heckePoly {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q N : ℕ) (t : ℕ → R) :
    (heckePoly q N t).map f = heckePoly q N (f ∘ t) := by
  simp [heckePoly, Polynomial.map_sum]

/-- Let ω be an algebraic Hecke character of the CM field E of type n, and let ι = ιℓ be the fixed
isomorphism of ℂ with the algebraic closure of ℚ_ℓ. For continuous ρ there is a continuous ρ' (in
the proof, a twist of ρ) with the following property at every finite place w where ω is unramified
and n_σ = d for all σ with ισ inducing w. Put c = ω(ϖ_w), with ϖ_w the chosen uniformiser
`uniformizer w` at w. If `IsSphericalAbove` holds for ρ with jump data J and `heckePoly q a` of the
ι(t_j c^(−j)), it holds for ρ' with jump data J(τ) − n_τ and `heckePoly q a` of the ι(t_j). Here
`IsSphericalAbove ρ R J w P` means that at each place of Ω over w, ρ is good, its jump
multiplicities are R-related to J, and P kills geometric Frobenius. Also `heckePoly q a t = Σ_{j≤a}
(−1)^j q^{j(j−1)/2} t_j X^{a−j}`. -/
lemma Variety.exists_twist_algHeckeChar [PadicIso ℓ] [CMType E] (ω : AlgHeckeChar E) (d : ℕ)
    {ρ : PadicRep Gal(Ω/E) ℓ} (hρ : Continuous ρ.rep) :
    ∃ ρ' : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ'.rep ∧
      -- at a place `w` where `ω` is unramified and of type `d` at all embeddings over `w`
      ∀ w : FinPlace E,
        (∀ σ : E →+* ℂ, inducedPrime σ = w → ω.val.2.toAdd σ = d) →
        CharUnramifiedAt ω.val.1 w →
        ∀ {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ} {q a : ℕ} {t : ℕ → ℂ},
          IsSphericalAbove ρ.rep R J w
            (heckePoly q a
              (ιℓ ∘ fun j : ℕ ↦ t j * (ω.val.1 (locIdele w (uniformizer w)) : ℂ)⁻¹ ^ j)) →
          IsSphericalAbove ρ'.rep R (fun τ : E →+* ℂ ↦ (J τ).map fun u : ℤ ↦ u - ω.val.2.toAdd τ) w
            (heckePoly q a (ιℓ ∘ t)) := by
  -- Twist by `ν = cyclotomicCharIn ^ d * μ`, with `μ` the avatar of `θ = ω |·| ^ (-d)`. The type of
  -- `θ` vanishes over `w`, so `avatarCompatAt_of_type_eq_zero` describes `μ` at `w`. The character
  -- `|·| ^ d`, of type `d`, is `IsHeckeOfType.toAlgebraic` of the trivial character with weight
  -- `k = 2 d`.
  have one_hecke : IsHeckeOfType (K := E) 1 fun _ ↦ (d - d : ℤ) := by
    simp [IsHeckeOfType, isOpen_iff_eventually]
  let θ : AlgHeckeChar E := ω / one_hecke.toAlgebraic (m := d) (k := d + d) (fun _ ↦ rfl)
  let μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ := θ.avatar
  let ν : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ := cyclotomicCharIn _ Ω ℓ ^ d * μ
  refine ⟨⟨twistByChar ν ρ.rep⟩, .of_coeHom_comp (.smul (by fun_prop) (by fun_prop)), ?_⟩
  intro w hd hω R J q a t hρ_sph A hA
  set c : ℂ := ((ω.val.1 (locIdele w (uniformizer w)) : ℂˣ) : ℂ) with hc
  have θ_val : heckeCoeff θ.val.fst ∅ w = w.q ^ d * c := by
    simp [heckeCoeff, θ, c, v_uniformizer, ← two_mul, zpow_mul, ← Complex.ofReal_pow, field]
  -- `θ` is unramified at `w`: `ω` is, and `|·| ^ d` is trivial on local units.
  have hθ_unr : ∀ x : (LocField w)ˣ, Valued.v x.val = 1 → θ.val.fst (locIdele w x) = 1 :=
    fun x hx ↦ by simp [θ, hω x hx, hx, Units.ext_iff]
  -- At `A`, `μ` is unramified or crystalline, has minus the type of `θ` as its jumps, and
  -- `X - ιℓ (θ ϖ_w)` kills every geometric Frobenius.
  obtain ⟨μ_unr, μ_jump, μ_frob⟩ :
      IsGoodAt (scalarRep μ) A ∧
        JumpsRelAt (scalarRep μ) A Eq (fun τ : E →+* ℂ ↦ {-θ.val.snd.toAdd τ}) ∧
        ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ →
          PolyKillsAt (scalarRep μ) A s (X - C (ιℓ (heckeCoeff θ.val.fst ∅ w))) :=
    (avatarCompatAt_of_type_eq_zero θ
        fun σ hσ ↦ sub_eq_zero.mpr (hd σ hσ)).isSphericalAbove_of_unramified hθ_unr hA
  -- Being unramified or crystalline passes to the twist, jumps are shifted by the jump of `ν`, and
  -- `Q` kills `s` for the twist if `Q (c X)` kills it for `ρ` and `X - c` for `ν`.
  have h_twist (g : Gal(Ω/E)) : (twistByChar ν ρ.rep g).val = (ν g).val • (ρ.rep g).val := rfl
  obtain ⟨ρ_unr, ρ_jump, ρ_frob⟩ := hρ_sph hA
  refine ⟨ρ_unr.twist h_twist (isGoodAt_scalarRep_cyclotomicCharIn_pow_mul μ A d μ_unr),
    ρ_jump.twist h_twist (hasJumpsAt_scalarRep_cyclotomicCharIn_pow_mul μ A d _ ?_), fun s hs ↦ ?_⟩
  · simpa [μ, θ, IsHeckeOfType.toAlgebraic, neg_add_eq_sub] using μ_jump
  refine .twist (c := ιℓ c) ((ρ_frob s hs).of_dvd ⟨C (ιℓ c ^ a), ?_⟩) h_twist
    (polyKillsAt_scalarRep_cyclotomicCharIn_pow_mul μ A d s w.q _ w.one_lt_q.ne_zero hs ?_)
  · -- Substituting `ιℓ c * X` multiplies the term of `t j` by `ιℓ c ^ a / ιℓ c ^ j`.
    ext
    rw [← map_pow, coeff_mul_C]
    simp +contextual [coeff_heckePoly, c, apply_ite, pow_sub₀, field]
  · simpa [θ_val] using μ_frob s hs

end HeckeTwist

end New

end

end GrhPort1

-- Lib.GaloisRep.KillingPolynomials
section GrhPort2

/-!
# Free cocharacter weights force rank n and identify killing polynomials

A Galois representation that is only known to be killed, for most Frobenius elements (the filter
`New.mostFrobenii`), by monic polynomials of degree `n` is shown to have rank `n`, given that the
span of its image contains the diagonal matrices and that a one-parameter torus with `n` free
weights (`New.HasNoSmallRelations`) lies in the Zariski closure of a conjugate of the image of every
neighbourhood of `1`.

* `New.powMinor y m a`: a minor of order `m` of the matrix whose column `j < m` lists the entries of
  `y ^ j`. Over a field all of them vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
  dependent.
* `New.exists_factor_charpoly`: over an integrally closed domain, if these minors all vanish, a
  factor of degree less than `m` of the characteristic polynomial of `y` kills `y`.
* `New.HasNoSmallRelations.inv_scalar_on_blocks`: if these minors vanish, with `m ≤ n + 1` and `c`
  surjective, for `diagonal (T ∘ e ∘ c) * x` over the Laurent polynomials, then `n < m` and on each
  fibre of `c` the block of `x⁻¹` is a scalar matrix.
* `New.card_eq_and_charpoly_eq`: the rank is `n` and the polynomials are the characteristic
  polynomials.

Notions from other files:
* `New.Ω`: the field `Ω` is an algebraic closure of `ℚ`: it has characteristic zero, is
  algebraically closed and is algebraic over `ℚ`.
* `New.HasNoSmallRelations e`: for `e : Fin n → ℤ`, distinct exponent vectors `α` of the same total
  degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`.
* `New.FrobeniusDatum E`: a place of degree one of `E` with a Frobenius element `frob` above it.
* `New.mostFrobenii E`: the filter of sets of such data that, inside every nonempty open set of
  `Gal(Ω/E)`, contain all data at almost all places whose Frobenius lies in a smaller nonempty open
  set.
* `T i`: the monomial of degree `i` in the Laurent polynomials `k[T;T⁻¹]`.

## Relation to the literature

Known result: Rank n and characteristic polynomials from Frobenius polynomial relations. Let a
continuous representation have image spanning the diagonal matrices, and let monic degree-n
polynomials kill it at most Frobenius elements. If a cocharacter with free (very different)
exponents constrains it, then its rank is n and the polynomials are its characteristic polynomials
at most Frobenius elements. This is one step inside the known construction of Galois representations
for definite unitary groups. In the literature, Frobenius polynomial relations on a dense set
determine a representation when the n-dimensional one is known and large. Related work:
Boston–Lenstra–Ribet 1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018;
Fayad–Nekovář 2019; Harris–Taylor 2001, VII.1.8.

See also `Lib.GaloisRep.Main.OddRank`.
-/

namespace New

open Matrix MvPolynomial Polynomial Finset Algebra Fintype Submodule Function ConjAct
  LaurentPolynomial Fin Filter

variable {k K N R S A : Type} [NormedField k] [Fintype N] [DecidableEq N] [CommRing R] [CommRing S]
  {m n : ℕ} {e : Fin n → ℤ}
  (y : Matrix N N R) [NormedField K] [NormedAlgebra K k] [CommRing A] [Algebra A R] [Algebra A S]

/-- The minor of order `m`, at the rows `a 0, …, a (m - 1)`, of the matrix with rows indexed by
`N × N` whose column `j < m` lists the entries of the square matrix `y ^ j`: its entry at `(i, j)`
is the entry of `y ^ j` at the place `a i`. -/
noncomputable abbrev powMinor (m : ℕ) (a : Fin m → N × N) : R :=
  (of (flip (fun j : Fin m ↦ uncurry (y ^ j.1)) ∘ a)).det

@[simp]
lemma map_powMinor (a : Fin m → N × N) (φ : R →ₐ[A] S) :
    φ (powMinor y m a) = powMinor (φ.mapMatrix y) m a := by
  have h_pow (j : ℕ) : y.map φ ^ j = (y ^ j).map φ := (map_pow φ.mapMatrix y j).symm
  rw [powMinor, powMinor, φ.map_det]
  congr 1
  ext i j
  simp [h_pow, flip, uncurry]

/-- Let `y` be a square matrix over an integrally closed domain `R`. If all minors `powMinor y m a`
of its first `m` powers vanish, then `y.charpoly = p * q` with `p` of degree less than `m` and
`p(y) = 0`. -/
lemma exists_factor_charpoly [IsDomain R] [IsIntegrallyClosed R]
    (h_minor : ∀ a : Fin m → N × N, powMinor y m a = 0) :
    ∃ p q : R[X], y.charpoly = p * q ∧ p.natDegree < m ∧ p.aeval y = 0 := by
  -- Over the fraction field the first `m` powers of `y` are dependent.
  let F : Type := FractionRing R
  let z : Matrix N N F := (ofId R F).mapMatrix y
  have h_lt : (minpoly F z).natDegree < m := by
    by_contra! h_le
    have hz_minor (a : Fin m → N × N) : powMinor z m a = 0 := by
      rw [← map_powMinor y a (ofId R F), h_minor a, map_zero]
    have h_pow : LinearIndependent F fun j : Fin m ↦ z ^ (j : ℕ) :=
      (linearIndependent_pow z).comp (castLE h_le) (castLE_injective h_le)
    exact det_eval_eq_zero_iff_not_linearIndependent.mp hz_minor
      (h_pow.of_comp (LinearEquiv.curry (R := F) (M := F) (V := N) (V₂ := N)).toLinearMap)
  -- By Gauss's lemma the minimal polynomial comes from a monic factor `p` of `y.charpoly`.
  have h_monic : (minpoly F z).Monic := minpoly.monic z.isIntegral
  have h_dvd : minpoly F z ∣ y.charpoly.map (algebraMap R F) :=
    z.minpoly_dvd_charpoly.trans (charpoly_map y (algebraMap R F)).dvd
  have h_lifts : minpoly F z ∈ lifts (algebraMap R F) := by
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F y.charpoly_monic h_dvd
    exact (mem_lifts _).mpr ⟨g, by simpa [h_monic.leadingCoeff] using hg⟩
  obtain ⟨p, hp, hp_deg, hp_monic⟩ := lifts_and_natDegree_eq_and_monic h_lifts h_monic
  obtain ⟨q, hq⟩ : p ∣ y.charpoly :=
    (map_dvd_map (algebraMap R F) (IsFractionRing.injective R F) hp_monic).mp (by rwa [hp])
  -- The image of `p(y)` over `F` is `p(z)`, a value of the minimal polynomial of `z`.
  have hz_root : (ofId R F).mapMatrix (p.aeval y) = 0 := by
    rw [← aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap F, hp, minpoly.aeval]
  exact ⟨p, q, hq, by lia, Matrix.map_injective (IsFractionRing.injective R F)
    (by simpa [ofId] using hz_root)⟩

/-- Let the weights `e : Fin n → ℤ` be free (`HasNoSmallRelations e`: distinct exponent vectors of
one total degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`), let `c : N → Fin n`,
let `x` be an invertible matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m`
of the product of the diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish,
then so do those of the product of the diagonal matrix with entries `X (c a)` and `x` over the
polynomials in the variables `X i`. -/
private lemma powMinor_diagonal_X_mul_eq_zero {c : N → Fin n} (he : HasNoSmallRelations e)
    {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0)
    (a : Fin m → N × N) :
    powMinor (diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C) m a = 0 := by
  set y : Matrix N N (MvPolynomial (Fin n) k) :=
    diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C
  -- Each entry of `y ^ j` is homogeneous of degree `j`.
  have hy (j : ℕ) : ∀ a b : N, ((y ^ j) a b).IsHomogeneous j := by
    induction j with
    | zero => simp [← totalDegree_zero_iff_isHomogeneous, Matrix.one_apply, apply_ite]
    | succ j ih =>
      simp_all [y, pow_add, Matrix.mul_apply, diagonal, mul_comm (X _), isHomogeneous_C_mul_X,
        IsHomogeneous.mul, IsHomogeneous.sum]
  -- The substitution `X i ↦ T (e i)` sends the minor to zero.
  let ψ : MvPolynomial (Fin n) k →ₐ[k] k[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainAlgHom k k (Finsupp.weight e)
  have hψ_X (i : Fin n) : ψ (X i) = T (e i) := by
    simp [ψ, MvPolynomial.X, ← MvPolynomial.single_eq_monomial, Finsupp.weight_single]
  have h_subst : ψ.mapMatrix y =
      diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C := by
    ext i j
    simp [y, Matrix.mul_apply, diagonal_apply, hψ_X, LaurentPolynomial.algebraMap_apply]
  have h_zero : ψ (powMinor y m a) = 0 := by rw [map_powMinor, h_subst, h_vanish a]
  -- The monomials of the minor have one degree `≤ (n + 1) ^ 2`, so by freeness the substitution
  -- keeps them apart.
  have h_hom : (powMinor y m a).IsHomogeneous (∑ i : Fin m, (i : ℕ)) := by
    -- In the Leibniz formula each product `∏ i, (y ^ i) (a (σ i))` has degree `∑ i, i`.
    rw [powMinor, det_apply']
    refine IsHomogeneous.sum (h := fun σ _ ↦ ?_)
    rw [← map_intCast (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)]
    exact (IsHomogeneous.prod (h := fun (i : Fin m) _ ↦ hy i (a (σ i)).fst (a (σ i)).snd)).C_mul _
  have h_deg : ∑ i : Fin m, (i : ℕ) ≤ (n + 1) ^ 2 := by
    grw [isLt, ← hm_le]
    simp [sq]
  have h_inj : Set.InjOn (Finsupp.weight e) (powMinor y m a).support :=
    (he (∑ i : Fin m, (i : ℕ)) h_deg).mono
      ((homogeneousSubmodule_eq_finsupp_supported (Fin n) k (∑ i : Fin m, (i : ℕ))).le h_hom)
  -- As `ψ` is injective on the monomials of the minor, the minor is zero.
  have h_support : (ψ (powMinor y m a)).coeff.support =
      (powMinor y m a).support.image (Finsupp.weight e) :=
    Finsupp.mapDomain_support_of_injOn _ h_inj
  rw [h_zero] at h_support
  simpa using h_support.symm

/-- Let the weights `e : Fin n → ℤ` be free (`HasNoSmallRelations e`: distinct exponent vectors of
one total degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`), let `c : N → Fin n`
be onto, let `x` be an invertible matrix over `k`, let `m ≤ n + 1`, and let `y` be the product, over
the Laurent polynomials `k[T;T⁻¹]`, of the diagonal matrix with entries `T (e (c a))` and `x`.
Suppose every `powMinor y m a` vanishes, where `powMinor y m a` is the `m × m` minor at rows
`a 0, …, a (m - 1)` of the matrix with rows indexed by `N × N` whose column `j < m` lists the
entries of `y ^ j`. Then `n < m`, and for `a ≠ b` with `c a = c b` the inverse `x⁻¹` has entry `0`
at `(a, b)` and equal entries at `(a, a)` and `(b, b)`. -/
lemma HasNoSmallRelations.inv_scalar_on_blocks {c : N → Fin n} (he : HasNoSmallRelations e)
    (hc : Surjective c) {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0) :
    n < m ∧
      ∀ {a b : N}, c a = c b → a ≠ b → x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b := by
  -- Replace `T (e i)` by variables `X i`. The minors still vanish, so a factor `p` of the
  -- characteristic polynomial of the resulting matrix `y` has degree `< m` and kills `y`.
  -- Its constant term is divisible by every `X i`, which forces the degree `n` and the monomial
  -- `∏ i, X i`; the coefficient of this monomial in `p(y) x⁻¹ = 0` gives the entries of `x⁻¹`.
  let y : Matrix N N (MvPolynomial (Fin n) k) :=
    diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C
  obtain ⟨p, q, hq, hp_deg, hp_root⟩ :=
    exists_factor_charpoly y (powMinor_diagonal_X_mul_eq_zero he hm_le h_vanish)
  -- As `det y ≠ 0`, the constant term of `p` contains a monomial `α`.
  have h_det : y.det ≠ 0 := by simpa [y, prod_eq_zero_iff] using (x.map _).det_ne_zero
  obtain ⟨hp_const, hq_const⟩ : p.coeff 0 ≠ 0 ∧ q.coeff 0 ≠ 0 := by
    simpa [det_eq_sign_charpoly_coeff, hq] using h_det
  obtain ⟨α, hα⟩ := ne_zero_iff.mp hp_const
  -- In its own variable and the `X i` together, `y.charpoly` has total degree at most `card N`,
  -- its degree in its own variable.
  have h_total : ((optionEquivLeft k (Fin n)).symm y.charpoly).totalDegree ≤ card N := by
    simp [charpoly, det_apply, y, charmatrix, diagonal_apply, apply_ite]
    -- In the Leibniz formula each of the `card N` factors has total degree at most one.
    show MvPolynomial.totalDegree (∑ σ : Equiv.Perm N, Equiv.Perm.sign σ • ∏ i : N,
        ((if σ i = i then MvPolynomial.X none else 0) -
          MvPolynomial.X (some (c (σ i))) * MvPolynomial.C ((x : Matrix N N k) (σ i) i))) ≤ card N
    grw (transparency := .default) [totalDegree_finsetSum, totalDegree_smul_le,
      totalDegree_finsetProd, totalDegree_sub, totalDegree_mul]
    simp [ite_apply, apply_ite]
  set Φ : (MvPolynomial (Fin n) k)[X] ≃ₐ[k] MvPolynomial (Option (Fin n)) k :=
    (optionEquivLeft k (Fin n)).symm with hΦ
  have hp_ne : Φ p ≠ 0 := by aesop
  have hq_ne : Φ q ≠ 0 := by aesop
  -- Total degrees add, that of `α` is at most that of `p`, and that of `q` is at least
  -- `q.natDegree`; so `α` has degree at most `p.natDegree`.
  have hα_p : ∑ i, α i ≤ (Φ p).totalDegree := calc
    ∑ i, α i ≤ (p.coeff 0).totalDegree := by
      simpa [α.sum_fintype] using le_totalDegree (mem_support_iff.mpr hα)
    _ ≤ (Φ p).totalDegree := by
      simpa [hΦ] using totalDegree_coeff_optionEquivLeft_le (p := Φ p) (i := 0)
  have hq_le : q.natDegree ≤ (Φ q).totalDegree := by
    simpa [hΦ, ← natDegree_optionEquivLeft] using degreeOf_le_totalDegree (Φ q) none
  have hα_le : ∑ i, α i ≤ p.natDegree := by
    have h_add : (Φ p).totalDegree + (Φ q).totalDegree ≤ p.natDegree + q.natDegree := by
      rw [← totalDegree_mul_of_isDomain hp_ne hq_ne, ← map_mul, ← hq]
      grw [h_total, ← y.charpoly_natDegree_eq_dim, hq, natDegree_mul_le]
    lia
  -- Write `0 = p(y) = y * (r(y) * y + p₁) + p₀` with `r = p.divX.divX`. Row `a` of `y` is
  -- divisible by `X (c a)`, so `p₀` is, and every variable occurs in `α`.
  have hp_split : p = Polynomial.X * (p.divX.divX * Polynomial.X + Polynomial.C (p.divX.coeff 0)) +
      Polynomial.C (p.coeff 0) := by rw [p.divX.divX_mul_X_add, p.X_mul_divX_add]
  have hα_pos : 1 ≤ ⇑α := by
    refine hc.forall.mpr fun a ↦ Nat.pos_of_ne_zero fun hα_zero ↦ hα ?_
    -- If `α` missed the variable `X (c a)`, only `p₀` would contribute to the coefficient of `α`.
    have h_coeff : ((p.aeval y) a a).coeff α = 0 := by simp [hp_root]
    rw [hp_split] at h_coeff
    simpa [y, algebraMap, comp_def, mul_assoc, coeff_X_mul', hα_zero] using h_coeff
  -- Now `n ≤ ∑ i, α i ≤ p.natDegree < m ≤ n + 1`, so each variable occurs once.
  have h_card : n ≤ ∑ i, α i := by simpa using sum_mono hα_pos
  have hα_one : ⇑α = 1 := by
    by_contra h_ne
    have : n < ∑ i, α i := by simpa using sum_strictMono (hα_pos.lt_of_ne' h_ne)
    lia
  refine ⟨by lia, fun {a b} hab hne ↦ ?_⟩
  -- The entry `(a, b)` of `y * r(y) * y * x⁻¹` is divisible by `X (c a) * X (c b)`, so it does not
  -- contain `α` if `c a = c b`; the term `y * p₁ * x⁻¹` is diagonal and depends only on `c a`;
  -- the last term is `p₀ * x⁻¹`, and `α` occurs in `p₀`.
  have h_entry (a b : N) : ((p.aeval y * (x : Matrix N N k)⁻¹.map MvPolynomial.C :
      Matrix N N (MvPolynomial (Fin n) k)) a b).coeff α = 0 := by simp [hp_root]
  rw [hp_split] at h_entry
  -- Two passes normalize the coefficient equation (they use `mul_assoc` in opposite directions);
  -- its normal form is unreadable, so the three entries used are stated just below.
  simp [y, add_mul, mul_add, algebraMap, map_add, comp_def, mul_assoc, coeff_X_mul'] at h_entry
  simp [← mul_assoc, coeff_mul_X', mul_comm (p.coeff _), hα_one] at h_entry
  have h_ab : (x : Matrix N N k)⁻¹ a b = 0 ∨ (p.coeff 0).coeff α = 0 := by
    simpa [hab, hne] using h_entry a b
  have h_diag (a' : N) (ha' : c a' = c b) : (MvPolynomial.X (c b) * p.coeff 1).coeff α +
      (x : Matrix N N k)⁻¹ a' a' * (p.coeff 0).coeff α = 0 := by
    simpa [ha'] using h_entry a' a'
  rw [Matrix.coe_units_inv]
  exact ⟨h_ab.resolve_right hα,
    mul_right_cancel₀ hα (by linear_combination h_diag a hab - h_diag b rfl)⟩

/-- Let the weights `e : Fin n → ℤ` be free, let `c : N → Fin n` be onto, let `x` be an invertible
matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m` of the product of the
diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish, then `n < m`. -/
private lemma HasNoSmallRelations.lt_of_powMinor_eq_zero {c : N → Fin n}
    (he : HasNoSmallRelations e) (hc : Surjective c) {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0) :
    n < m :=
  (he.inv_scalar_on_blocks hc hm_le h_vanish).left

/-- Let the weights `e : Fin n → ℤ` be free, let `c : N → Fin n` be onto, let `x` be an invertible
matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m` of the product of the
diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish, then for `a ≠ b` with
`c a = c b` the inverse `x⁻¹` has entry `0` at `(a, b)` and equal entries at `(a, a)` and `(b, b)`.
-/
private lemma HasNoSmallRelations.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero {c : N → Fin n}
    (he : HasNoSmallRelations e) (hc : Surjective c) {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0)
    {a b : N} (hab : c a = c b) (hne : a ≠ b) : x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b :=
  (he.inv_scalar_on_blocks hc hm_le h_vanish).2 hab hne

/-- If a nonzero polynomial `p` of degree less than `m` kills the matrix `M` over `K`, then all
minors `powMinor (φ M) m a` vanish, for any `K`-algebra map `φ` into the matrices over `k`. -/
private lemma powMinor_eq_zero_of_aeval_eq_zero (φ : Matrix N N K →ₐ[K] Matrix N N k)
    {M : Matrix N N K} {p : K[X]} (hp : p ≠ 0) (h_root : p.aeval M = 0)
    (h_deg : p.natDegree < m) : powMinor (φ M) m = 0 := by
  -- The coefficients of `p` give a relation among the first `m` powers of `φ M`.
  have h_sum : ∑ i : Fin m, p.coeff i • φ M ^ (i : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i • φ M ^ i), ← aeval_eq_sum_range' h_deg,
      aeval_algHom_apply, h_root, map_zero]
  have h_dep : ¬LinearIndependent K fun i : Fin m ↦ uncurry (φ M ^ (i : ℕ)) := by
    refine not_linearIndependent_iff.mpr
      ⟨fun i ↦ p.coeff i, funext fun ⟨a, b⟩ ↦ ?_, ⟨p.natDegree, h_deg⟩, by simpa using hp⟩
    simpa [uncurry, Matrix.sum_apply] using congrFun₂ h_sum a b
  exact funext (det_eval_eq_zero_iff_not_linearIndependent.mpr fun h_ind ↦
    h_dep (h_ind.restrict_scalars' K))

/-- Let `N` have `n ≥ 1` elements and let a monic polynomial `P` of degree `n` kill the matrix `M`
over `K`. If some minor `powMinor (φ M) n a` is nonzero, for a `K`-algebra map `φ` into the
matrices over `k`, then `P` is the characteristic polynomial of `M`: otherwise `M.charpoly - P`
would be a nonzero polynomial of degree less than `n` that kills `M`. -/
private lemma charpoly_eq_of_powMinor_ne_zero [NeZero n] (φ : Matrix N N K →ₐ[K] Matrix N N k)
    (hN : card N = n) {M : Matrix N N K} {P : K[X]} (h_root : P.aeval M = 0)
    (h_monic : P.IsMonicOfDegree n) (h_minor : powMinor (φ M) n ≠ 0) : M.charpoly = P := by
  have h_char : M.charpoly.IsMonicOfDegree n :=
    ⟨by rw [charpoly_natDegree_eq_dim, hN], charpoly_monic M⟩
  by_contra hne
  have h_sub_root : (M.charpoly - P).aeval M = 0 := by simp [h_root, aeval_self_charpoly]
  exact h_minor (powMinor_eq_zero_of_aeval_eq_zero φ (sub_ne_zero.mpr hne) h_sub_root
    (h_char.natDegree_sub_lt NeZero.out h_monic))

/-- Free weights `e : Fin n → ℤ` are pairwise distinct: apply freeness to the exponent vectors of
degree one. -/
private lemma HasNoSmallRelations.injective (he : HasNoSmallRelations e) : e.Injective := by
  intro i j h_eq
  have h_deg (i : Fin n) : Finsupp.single i 1 ∈ {α : Fin n →₀ ℕ | Finsupp.degree α = 1} := by simp
  exact Finsupp.single_left_injective one_ne_zero
    (he 1 (Nat.one_le_pow 2 (n + 1) n.succ_pos) (h_deg i) (h_deg j)
      (by simpa [Finsupp.weight_single] using h_eq))

/-- Let `e : Fin n → ℤ` be injective, `κ : N → ℤ` and `l : Fin n → N` with `κ (l i) = e i`. If all
minors of order `n + 1` of the first `n + 1` powers of the diagonal matrix with entries `T (κ j)`
vanish, then every `κ j` is one of the `e i`: otherwise the minor at the diagonal places
`j, l 0, …, l (n - 1)` would be a Vandermonde determinant of distinct monomials. -/
private lemma exists_eq_of_powMinor_diagonal_eq_zero (he_inj : e.Injective) {κ : N → ℤ}
    {l : Fin n → N} (hl : ∀ i : Fin n, κ (l i) = e i)
    (h_minor : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) : Matrix N N k[T;T⁻¹]) (n + 1) a = 0)
    (j : N) : ∃ i : Fin n, e i = κ j := by
  let a : Fin (n + 1) → N := cons j l
  obtain ⟨i, i', h_T_eq, h_ne⟩ : ∃ i i', (T (κ (a i)) : k[T;T⁻¹]) = T (κ (a i')) ∧ i ≠ i' := by
    apply det_vandermonde_eq_zero_iff.mp
    simpa [powMinor, diagonal_pow, flip_def, uncurry, vandermonde, comp_def] using
      h_minor (Function.diag ∘ a)
  -- `T` is unfolded to compare monomials; `single_eq_C_mul_T` would fold it back, a loop.
  have hκ_eq : κ (a i) = κ (a i') := by
    simpa [T, AddMonoidAlgebra.single_inj, -single_eq_C_mul_T] using h_T_eq
  -- The equal weights are at `j` and some `l i`, or at two `l i`, which `e` injective rules out.
  cases i using Fin.cases <;> cases i' using Fin.cases
  case zero.zero => exact absurd rfl h_ne
  case zero.succ i' => exact ⟨i', by simpa [a, hl] using hκ_eq.symm⟩
  case succ.zero i => exact ⟨i, by simpa [a, hl] using hκ_eq⟩
  case succ.succ i i' =>
    have h_e_eq : e i = e i' := by simpa [a, hl] using hκ_eq
    exact absurd (congrArg Fin.succ (he_inj h_e_eq)) h_ne

/-- Let `Q` be an invertible matrix over `k`, let `φ` send a matrix `M` over `K` to `Q * M * Q⁻¹`
over `k`, and let the `K`-subspace `V` contain every diagonal matrix. Then the matrices `φ x`,
`x ∈ V`, do not all have entry `0` at `(a, b)` and equal entries at `(a, a)` and `(b, b)`: for the
diagonal units `Eₜₜ` this would make each `Q a t * Q⁻¹ t a` zero, while their sum over `t` is
`1`. -/
private lemma not_forall_conj_entries_of_diagonal_mem (Q : GL N k)
    {φ : Matrix N N K →ₐ[K] Matrix N N k}
    (hφ : ∀ M : Matrix N N K,
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹))
    {V : Submodule K (Matrix N N K)} (h_diag : ∀ v : N → K, diagonal v ∈ V) (a b : N) :
    ¬∀ x ∈ V, φ x a b = 0 ∧ φ x a a = φ x b b := by
  intro h_block
  have h_unit (t : N) : Q a t * (Q : Matrix N N k)⁻¹ t a = 0 := by
    obtain ⟨h_off, h_diag_eq⟩ := h_block (diagonal (Pi.single t 1)) (h_diag (Pi.single t 1))
    have h_entry (i j : N) :
        φ (diagonal (Pi.single t 1)) i j = Q i t * (Q : Matrix N N k)⁻¹ t j := by
      rw [hφ, Matrix.diagonal_map (map_zero (algebraMap K k)), Matrix.mul_apply]
      simp [Matrix.diagonal_mul, Pi.single_apply, apply_ite, ite_mul]
    have h_off' : (Q : Matrix N N k) a t = 0 ∨ (Q : Matrix N N k)⁻¹ t b = 0 := by
      simpa only [h_entry, mul_eq_zero] using h_off
    have h_diag' : (Q : Matrix N N k) a t * (Q : Matrix N N k)⁻¹ t a =
        (Q : Matrix N N k) b t * (Q : Matrix N N k)⁻¹ t b := by
      simpa only [h_entry] using h_diag_eq
    rcases h_off' with h_Q | h_Qinv
    · rw [h_Q, zero_mul]
    · rw [h_diag', h_Qinv, mul_zero]
  have h_one := congrFun₂ Q.val_inv a a
  change ((Q : Matrix N N k) * (↑(Q⁻¹) : Matrix N N k)) a a = (1 : Matrix N N k) a a at h_one
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.mul_apply,
    Finset.sum_eq_zero (fun t _ => h_unit t), Matrix.one_apply_eq] at h_one
  exact zero_ne_one h_one

/-- Let `E` be a number field inside `Ω` (`EmbeddedNumberField E`), and let `p` be a property of the
elements of `Gal(Ω/E)`. If every nonempty open set `V` contains a nonempty open set on which `p`
holds, then `p` holds at the Frobenius elements of most Frobenius data. -/
private lemma eventually_mostFrobenii_of_open {E : Type} [Field E] [EmbeddedNumberField E]
    {p : Gal(Ω/E) → Prop}
    (h : ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty →
      ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧ ∀ g ∈ O, p g) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, p y.frob := by
  intro V hV hV_ne
  obtain ⟨O, hOV, hO, hO_ne, h_O⟩ := h V hV hV_ne
  refine ⟨O, hOV, hO, hO_ne, .of_forall ?_⟩
  rintro - - s - - - hs_O
  exact h_O s hs_O

/-- Let `e : Fin n → ℤ` be injective and let every `e i` be a value of `κ : N → ℤ`. If all minors
of order `n + 1` of the powers of `diagonal (T ∘ κ)` vanish, then `κ = e ∘ c` for an onto `c`. -/
private lemma exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero (he_inj : e.Injective)
    {κ : N → ℤ} (hκ : ∀ i : Fin n, e i ∈ Set.range κ)
    (h_minor : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) : Matrix N N k[T;T⁻¹]) (n + 1) a = 0) :
    ∃ c : N → Fin n, Surjective c ∧ e ∘ c = κ := by
  choose l hl using hκ
  choose c hc using exists_eq_of_powMinor_diagonal_eq_zero he_inj hl h_minor
  exact ⟨c, fun i ↦ ⟨l i, he_inj ((hc (l i)).trans (hl i))⟩, funext hc⟩

omit [Fintype N] [DecidableEq N] in
/-- The matrix of variables `X (i, j)`, evaluated at the entries of a matrix `M` over `k`, is
`M`. -/
private lemma mvPolynomialX_map_eval_uncurry (M : Matrix N N k) :
    (mvPolynomialX N N k).map (MvPolynomial.eval (uncurry M)) = M :=
  mvPolynomialX_map_eval₂ (RingHom.id k) M

omit [Fintype N] [DecidableEq N] in
/-- The matrix of variables `X (i, j)`, evaluated at the entries of a matrix `M` over a
`k`-algebra `S`, is `M`. -/
private lemma mvPolynomialX_map_aeval_uncurry {S : Type} [CommRing S] [Algebra k S]
    (M : Matrix N N S) : (mvPolynomialX N N k).map (MvPolynomial.aeval (uncurry M)) = M :=
  mvPolynomialX_map_eval₂ (algebraMap k S) M

/-- Let `E` be a number field inside `Ω`, a fixed algebraic closure of `ℚ`, let `r` be a continuous
representation of `Gal(Ω/E)` on `K ^ N`, and let `k` be a normed field over `K`. Suppose:
* the span of the image of `r` contains every diagonal matrix;
* for most Frobenius data `v` (the filter `mostFrobenii E`) the polynomial `P v` is monic of degree
  `n ≥ 1` and kills `r v.frob`;
* the free integers `e i` (`HasNoSmallRelations e`: distinct exponent vectors of one total degree at
  most `(n + 1) ^ 2` have distinct weights) all occur among the integers `κ j`;
* for an invertible matrix `Q` over `k`, every polynomial in the entries that vanishes at `Q * r g`
  for all `g` near `1` also vanishes at `diagonal (T ∘ κ) * Q` over `k[T;T⁻¹]`.

Then `N` has `n` elements and `P v` is the characteristic polynomial of `r v.frob` for most
Frobenius data `v`. -/
lemma card_eq_and_charpoly_eq [NeZero n] {E : Type} [Field E] [NumberField E] [Algebra E Ω]
    (r : Gal(Ω/E) →* GL N K) (hr : Continuous r)
    (h_span : ∀ v : N → K, diagonal v ∈ span K (Set.range fun g : Gal(Ω/E) ↦ (r g : Matrix N N K)))
    {P : FrobeniusDatum E → K[X]}
    (hP : ∀ᶠ v : FrobeniusDatum E in mostFrobenii E,
      (P v).aeval (r v.frob : Matrix N N K) = 0 ∧ (P v).IsMonicOfDegree n)
    (Q : GL N k) (κ : N → ℤ) (he : HasNoSmallRelations e) (hκ : ∀ i : Fin n, e i ∈ Set.range κ)
    (h_torus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g : Gal(Ω/E) in nhds 1,
        h.aeval ((Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k)).uncurry = 0) →
      h.aeval (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0) :
    Fintype.card N = n ∧
      ∀ᶠ v : FrobeniusDatum E in mostFrobenii E, (r v.frob : Matrix N N K).charpoly = P v := by
  -- Work with the conjugate `φ (r g) = Q * r g * Q⁻¹` over `k` and the minors of its powers.
  let φ : Matrix N N K →ₐ[K] Matrix N N k :=
    (MulSemiringAction.toAlgHom K (Matrix N N k) (toConjAct Q)).comp (ofId K k).mapMatrix
  have h_φ (M : Matrix N N K) :
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹) := by
    simp [φ, units_smul_def, mul_assoc, ofId]
  let ρ (g : Gal(Ω/E)) : GL N k := Units.map φ (r g)
  have h_closed (m : ℕ) : IsClosed {g : Gal(Ω/E) | powMinor (φ (r g)) m = 0} := by
    refine isClosed_eq ?_ continuous_zero
    simp only [h_φ]
    fun_prop [flip]
  -- Minors that vanish near `x` vanish on the translate of the torus: apply `h_torus` to the
  -- polynomial `Y ↦ powMinor (Y * Q⁻¹ * ρ x) m a`.
  have h_near {m : ℕ} (x : Gal(Ω/E)) (h : ∀ᶠ g : Gal(Ω/E) in nhds x, powMinor (φ (r g)) m = 0)
      (a : Fin m → N × N) :
      powMinor (diagonal (T ∘ κ) * (ρ x : Matrix N N k).map LaurentPolynomial.C) m a = 0 := by
    set M : Matrix N N (MvPolynomial (N × N) k) :=
      mvPolynomialX N N k * ((Q⁻¹ * ρ x : GL N k) : Matrix N N k).map MvPolynomial.C
    rw [← map_mul_right_nhds_one x, eventually_map] at h
    have h_poly : (powMinor M m a).aeval
        (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0 :=
      h_torus (powMinor M m a) <| h.mono fun g hg ↦ by
        simpa [M, φ, ρ, mvPolynomialX_map_eval_uncurry, units_smul_def, mul_assoc, ofId,
          comp_def] using congrFun hg a
    simp only [M, map_powMinor, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map, comp_def,
      mvPolynomialX_map_aeval_uncurry, MvPolynomial.aeval_C] at h_poly
    simpa [mul_assoc, ← Matrix.map_mul, LaurentPolynomial.algebraMap_apply, comp_def] using h_poly
  -- The minors of order `n + 1` vanish at most Frobenius elements, hence everywhere.
  have h_all (g : Gal(Ω/E)) : powMinor (φ (r g)) (n + 1) = 0 := by
    refine (h_closed (n + 1)).closure_subset (dense_of_mostFrobenii (hP.mono ?_) g)
    intro v ⟨h_root, h_monic⟩
    have h_deg : (P v).natDegree < n + 1 := by simp [h_monic.natDegree_eq]
    exact powMinor_eq_zero_of_aeval_eq_zero φ h_monic.ne_zero h_root h_deg
  have h_top (x : Gal(Ω/E)) : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) * (ρ x : Matrix N N k).map LaurentPolynomial.C) (n + 1) a = 0 :=
    h_near x (.of_forall h_all)
  -- The weights `κ` are exactly the `e i`: write `κ = e ∘ c` with `c` onto.
  obtain ⟨c, hc_surj, rfl⟩ := exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero
    (HasNoSmallRelations.injective he) hκ fun a ↦ by simpa [ρ] using h_top 1 a
  -- If `c a = c b` with `a ≠ b`, then by
  -- `HasNoSmallRelations.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero` all `φ (r g)`, and so all
  -- elements of their span, have entry `0` at `(a, b)` and equal entries at `(a, a)`, `(b, b)`.
  have hc_inj : Injective c := by
    intro a b hab
    by_contra hne
    refine not_forall_conj_entries_of_diagonal_mem Q h_φ h_span a b fun x hx ↦ ?_
    refine span_induction (p := fun x _ ↦ φ x a b = 0 ∧ φ x a a = φ x b b) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      simpa [ρ] using
        he.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero hc_surj le_rfl (h_top g⁻¹) hab hne
    all_goals simp +contextual
  have hN : card N = n := by simpa using card_of_bijective ⟨hc_inj, hc_surj⟩
  -- The minors of order `n` do not all vanish on a nonempty open set `V`, since
  -- `HasNoSmallRelations.lt_of_powMinor_eq_zero` would give `n < n`; so `V` meets the open set
  -- where they do not.
  have h_most : ∀ᶠ v : FrobeniusDatum E in mostFrobenii E, powMinor (φ (r v.frob)) n ≠ 0 := by
    refine eventually_mostFrobenii_of_open (p := fun g ↦ powMinor (φ (r g)) n ≠ 0) ?_
    rintro V hV ⟨x, hx⟩
    set Z : Set Gal(Ω/E) := {g | powMinor (φ (r g)) n = 0}
    have hV_not_sub : ¬V ⊆ Z := fun h_sub ↦ lt_irrefl n <| he.lt_of_powMinor_eq_zero hc_surj
      n.le_succ (h_near x (mem_nhds_iff.mpr ⟨V, h_sub, hV, hx⟩))
    exact ⟨V \ Z, Set.sdiff_subset, hV.sdiff (h_closed n), Set.sdiff_nonempty.mpr hV_not_sub,
      fun _ ⟨_, hg_Z⟩ ↦ hg_Z⟩
  refine ⟨hN, ?_⟩
  filter_upwards [hP, h_most] with v ⟨h_root, h_monic⟩ hv
  exact charpoly_eq_of_powMinor_ne_zero φ hN h_root h_monic hv

end New

end GrhPort2

-- Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
section GrhPort3

/-!
# Spanning criteria, limits of traces and pseudorepresentations

This file gives a criterion for the image of a lattice to span the matrix algebra over the
coefficient ring `O`, using a tame pair with incongruent eigenvalues. It studies uniform
approximation of eigensystems through `New.IsApproximatingMonoid`, and Newton's identities through
`New.newtonPoly`. It proves that over an algebraically closed field of characteristic `0`, a
function obeying every polynomial identity among traces is the trace of a representation. It also
proves that a limit of traces of continuous representations is such a trace.

## Main definitions and results

* `New.exists_rep_of_trace_identities`: over an algebraically closed field of characteristic `0`, a
  function on `G` that obeys every polynomial identity among traces of homomorphisms `G → GL n k` is
  the trace of such a homomorphism with non-degenerate trace form (`New.IsTraceNondeg`).
* `New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace`: a limit, in the sense of
  `IsApproximatingMonoid` (uniform approximation by linear combinations), of traces of continuous
  representations is the trace of a continuous representation.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.
* `New.Selmer.IsLatticeIn`: an `O`-valued representation `u` is conjugate in `GL n ℚ̄_ℓ` to a given
  ℓ-adic representation `r`.

## Relation to the literature

Known result: a function obeying the trace identities is the trace of a representation
(pseudocharacters), and the lattice stable under a family spanning the matrix algebra is unique up
to scalars. Here all polynomial identities among traces are assumed, not only the Frobenius
identity, so no invariant theory is needed.
Semisimple means a non-degenerate trace form on the span of the image, in characteristic 0. The file
also proves that a limit of traces of continuous representations is the trace of a continuous
representation. Source: R. Taylor, Galois representations associated to Siegel modular forms of low
weight, Duke Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et
pseudo-caractères, J. Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).

See also `Lib.GaloisRep.WeightCongruence`.
-/

noncomputable section

/-!
## A spanning criterion from a tame pair with incongruent eigenvalues

A criterion for residual absolute irreducibility, in the strong form that the image of the group
spans the matrix algebra over the coefficient ring
(`New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj`). In the application `γ` and `φ`
come from tame inertia and Frobenius at an auxiliary place. A spanning family has an absolutely
irreducible reduction (`New.Selmer.eq_bot_or_eq_top_of_span_eq_top`), and its stable lattice is
unique up to scalars (`New.Selmer.exists_eq_smul_of_conj_eq`).
-/

section ResidualIrreducibility

open Matrix IsLocalRing Fintype Module Submodule Set End

/-- The coordinates of a matrix in the standard basis are its entries. -/
private lemma Matrix.stdBasis_repr_apply {R m : Type*} [CommRing R] [Fintype m]
    (M : Matrix m m R) (i j : m) : (stdBasis R m m).repr M (i, j) = M i j :=
  rfl

/-- In a group, if `x ^ q = y⁻¹ * x * y`, then `x * y ^ k = y ^ k * x ^ q ^ k` for every `k`. -/
private lemma mul_pow_eq_pow_mul_pow_pow_of_pow_eq_inv_mul_mul {M : Type*} [Group M] {x y : M}
    {q : ℕ} (h : x ^ q = y⁻¹ * x * y) (k : ℕ) : x * y ^ k = y ^ k * x ^ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc x * y ^ (k + 1) = y ^ k * x ^ q ^ k * y := by rw [pow_succ, ← mul_assoc, ih]
      _ = y ^ (k + 1) * (y⁻¹ * x ^ q ^ k * y) := by simp [pow_succ, mul_assoc]
      _ = y ^ (k + 1) * (y⁻¹ * x * y) ^ q ^ k := by simpa using (conj_pow (a := y⁻¹)).symm
      _ = y ^ (k + 1) * x ^ q ^ (k + 1) := by rw [← h, ← pow_mul, ← pow_succ']

/-- Let `R : G →* M` be a homomorphism of groups and `R (γ * φ ^ d) = R (φ ^ d * γ)`. Then every
`R (φ ^ a * γ ^ b)` commutes with `R (φ⁻¹ ^ d)`. -/
private lemma commute_map_pow_mul_pow_map_inv_pow {G M : Type*} [Group G] [Group M] (R : G →* M)
    {γ φ : G} {d : ℕ} (h_comm : R (γ * φ ^ d) = R (φ ^ d * γ)) (a b : ℕ) :
    Commute (R (φ ^ a * γ ^ b)) (R (φ⁻¹ ^ d)) := by
  have h_γ : Commute (R γ) (R (φ ^ d)) := by simpa only [map_mul, commute_iff_eq] using h_comm
  simp only [map_mul, map_pow, map_inv, inv_pow] at h_γ ⊢
  exact ((Commute.pow_pow_self (R φ) a d).mul_left (h_γ.pow_left b)).inv_right

/-- If the differences `ζ ^ q ^ i - ζ ^ q ^ j` for distinct `i, j < d` have norm `1`, then the
residues of the `ζ ^ q ^ i`, `i < d`, are pairwise distinct: a difference of norm `1` is a unit of
`O`, so its residue is not zero. -/
private lemma New.injective_residue_pow_pow_of_norm_sub_eq_one {ℓ : ℕ} [ThePrime ℓ]
    {O : CoeffRing ℓ} {ζ : ↑O} {q d : ℕ}
    (h_dist : ∀ i < d, ∀ j < d, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1) :
    Function.Injective fun j : Fin d ↦ residue O ζ ^ q ^ (j : ℕ) := by
  refine .of_lt_imp_ne fun i j h_lt ↦ ?_
  have h_unit : IsUnit (ζ ^ q ^ (i : ℕ) - ζ ^ q ^ (j : ℕ)) := by
    rw [O.isUnit_iff_norm_eq_one]
    simpa using h_dist i i.isLt j j.isLt (Fin.val_ne_of_ne h_lt.ne)
  simpa [sub_ne_zero] using (residue_ne_zero_iff_isUnit _).2 h_unit

/-- A square matrix that commutes with every member of a family spanning all matrices is a scalar
multiple of `1`. -/
private lemma Matrix.exists_eq_smul_one_of_commute_of_span_eq_top {R n ι : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {v : ι → Matrix n n R} (h_span : Submodule.span R (range v) = ⊤)
    {M : Matrix n n R} (h_comm : ∀ i : ι, Commute (v i) M) : ∃ α : R, M = α • 1 := by
  have h_scalar : M ∈ range (scalar n) := by
    refine mem_range_scalar_of_commute_single fun i j _ ↦ ?_
    exact .span_left (forall_mem_range.mpr h_comm) _ (h_span.ge Submodule.mem_top)
  simpa [eq_comm, smul_one_eq_diagonal] using h_scalar

/-- A tame pair with incongruent conjugate eigenvalues spans all matrices. Let `u` be an
`O`-lattice in `R`, `d = card n`, let conjugation by `φ` raise `R γ` to the power `q`, let
`R (γ ^ q ^ d) = R γ`, and let `R γ` have an eigenvalue `ζ ∈ O` whose powers `ζ ^ q ^ i`, `i < d`,
differ by elements of norm `1`. Then (a) `u` spans all matrices over `O` and (b) `u (φ⁻¹ ^ d)` is
a scalar: a case of Burnside's theorem, lifted to `O` by Nakayama's lemma. -/
lemma New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj {G n : Type} [Group G]
    [Fintype n] [DecidableEq n] {γ φ : G} {q ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
    {R : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O} {ζ : ↑O} (h_lattice : IsLatticeIn R u)
    (h_tame : R γ ^ q = R (φ⁻¹ * γ * φ))
    (h_dist : ∀ i < card n, ∀ j < card n, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1)
    (h_root : (R γ).val.charpoly.IsRoot ζ) (h_fix : R (γ ^ q ^ card n) = R γ) :
    -- (a) the image of `u` spans all matrices
    span O (range u) = ⊤ ∧
    -- (b) `φ⁻¹ ^ card n` acts by a scalar
    ∃ α : ↑O, u (φ⁻¹ ^ card n) = α • 1 := by
  -- Modulo the maximal ideal, `γ` has the eigenvectors `φ ^ j v` with the distinct eigenvalues
  -- `ζ ^ q ^ j`. A Vandermonde argument makes the `(card n)²` matrices of `φ ^ a * γ ^ b`
  -- independent, so they form a basis over `O`; and `φ⁻¹ ^ card n` commutes with all of them.
  have hζ_u : ((u γ).charpoly.map O.val.val).IsRoot (ζ : PadicAlgCl ℓ) := by
    rwa [h_lattice.charpoly_eq_map γ] at h_root
  obtain ⟨P, hP⟩ := h_lattice
  -- `u` is determined by `R`: `u a` is `R a` conjugated by `P`, read in `O`.
  have u_congr {a b : G} (hab : R a = R b) : u a = u b :=
    map_injective (f := O.val.val) Subtype.val_injective (by simp only [← hP, hab])
  -- `τ` is the residual representation, `v` an eigenvector of `τ γ`.
  let τ : G →* End (ResidueField O) (n → ResidueField O) :=
    (toLinAlgEquiv'.toRingHom.comp (residue _).mapMatrix).toMonoidHom.comp u
  obtain ⟨v, hv⟩ : ∃ v : n → ResidueField O, HasEigenvector (τ γ) (residue O ζ) v := by
    refine ((hasEigenvalue_iff_isRoot_charpoly (τ γ) _).2 ?_).exists_hasEigenvector
    show (toLin' ((u γ).map (residue O))).charpoly.IsRoot (residue O ζ)
    rw [charpoly_toLin', charpoly_map]
    exact Polynomial.IsRoot.map (residue O)
      (Polynomial.IsRoot.of_map hζ_u O.val.subtype_injective)
  -- Iterating `h_tame`: conjugation by `φ ^ k` raises `R γ` to the power `q ^ k`.
  have h_conj (k : ℕ) : R (γ * φ ^ k) = R (φ ^ k * γ ^ q ^ k) := by
    simpa [map_mul, map_pow] using mul_pow_eq_pow_mul_pow_pow_of_pow_eq_inv_mul_mul
      (x := R γ) (y := R φ) (h_tame.trans (by simp)) k
  have hφ_inj (j : ℕ) : Function.Injective (τ φ ^ j) := by
    simpa [← map_pow] using (Representation.apply_bijective τ (φ ^ j)).injective
  let μ (j : ℕ) : ResidueField O := residue O ζ ^ q ^ j
  have h_eig (j : ℕ) : HasEigenvector (τ γ) (μ j) ((τ φ ^ j) v) := by
    have h_act : τ (γ * φ ^ j) v = τ (φ ^ j * γ ^ q ^ j) v := by
      simp only [τ, MonoidHom.comp_apply, u_congr (h_conj j)]
    refine ⟨?_, (map_ne_zero_iff _ (hφ_inj j)).2 hv.right⟩
    simpa [hv.pow_apply] using h_act
  -- A difference of norm `1` is a unit of `O`, so it has non-zero residue.
  have hμ_inj : Function.Injective fun j : Fin (card n) ↦ μ j :=
    injective_residue_pow_pow_of_norm_sub_eq_one h_dist
  let w (p : Fin (card n) × Fin (card n)) : G := φ ^ (p.fst : ℕ) * γ ^ (p.snd : ℕ)
  have h_indep (c : Fin (card n) × Fin (card n) → ResidueField O)
      (hc : ∑ p, c p • τ (w p) = 0) (a b : Fin (card n)) : c (a, b) = 0 := by
    -- Apply the relation to the eigenvector `φ ^ l v` and cancel `φ ^ l`.
    have h_rel (l : Fin (card n)) :
        ∑ a : Fin (card n), (∑ k, c (a, k) * μ l ^ (k : ℕ)) • (τ φ ^ (a : ℕ)) v = 0 := by
      apply hφ_inj l
      simpa [w, sum_prod_type, Finset.sum_smul, mul_smul, (h_eig l).pow_apply,
        ← (mul_apply_eq_comp : ∀ (f g : Module.End (ResidueField O) (n → ResidueField O))
            (x : n → ResidueField O), (f * g) x = f (g x)) (_ ^ (l : ℕ)),
        pow_mul_comm _ l] using
        LinearMap.congr_fun hc ((τ φ ^ (l : ℕ)) v)
    -- The eigenvectors are independent, so a polynomial of degree `< card n` vanishes at all `μ l`.
    have h_poly (l : Fin (card n)) : ∑ k, c (a, k) * μ l ^ (k : ℕ) = 0 := linearIndependent_iff.mp
      (eigenvectors_linearIndependent' (τ γ) _ hμ_inj _ fun l ↦ h_eig l) _ (h_rel l) a
    exact congrFun (eq_zero_of_forall_index_sum_mul_pow_eq_zero hμ_inj h_poly) b
  -- The determinant of the `u (w p)` in the standard basis is a unit, as its residue is not zero.
  let e : Basis (Fin (card n) × Fin (card n)) O (Matrix n n O) :=
    (stdBasis O n n).reindex ((equivFin n).prodCongr (equivFin n))
  have h_det : IsUnit (e.det (u ∘ w)) := by
    have h_col : LinearIndependent (ResidueField O) ((e.toMatrix (u ∘ w)).map (residue O)).col := by
      refine linearIndependent_iff.mpr fun c hc (a, b) ↦ h_indep c ?_ a b
      ext i j
      simpa [τ, e, Basis.toMatrix_apply, Matrix.stdBasis_repr_apply] using
        congrFun hc (equivFin n j, equivFin n i)
    rw [← isUnit_map_iff (residue O), Basis.det_apply, RingHom.map_det]
    exact (linearIndependent_col_iff_isUnit.mp h_col).map detMonoidHom
  have h_span : Submodule.span O (range (u ∘ w)) = ⊤ := (e.is_basis_iff_det.mpr h_det).right
  refine ⟨eq_top_mono (span_mono (range_comp_subset_range w u)) h_span, ?_⟩
  -- By `h_conj` and `h_fix`, `R γ` commutes with `R φ ^ card n`, so `R (φ⁻¹ ^ card n)` commutes
  -- with every `R (w p)`. As `u` is `R` conjugated by `P`, read in `O`, also `u (φ⁻¹ ^ card n)`
  -- commutes with every `u (w p)`.
  have h_comm_φ : R (γ * φ ^ card n) = R (φ ^ card n * γ) := by
    rw [h_conj, map_mul, map_mul, h_fix]
  have h_comm (p : Fin (card n) × Fin (card n)) : Commute (u (w p)) (u (φ⁻¹ ^ card n)) := by
    have h_R : R (w p * φ⁻¹ ^ card n) = R (φ⁻¹ ^ card n * w p) := by
      simpa only [w, map_mul] using (commute_map_pow_mul_pow_map_inv_pow R h_comm_φ _ _).eq
    simpa only [map_mul, commute_iff_eq] using u_congr h_R
  exact Matrix.exists_eq_smul_one_of_commute_of_span_eq_top h_span h_comm

/-- If the matrices `T g` span all of `M_n(O)` over a commutative ring `O`, then for every ring map
`f` from `O` to a field `k`, the only subspaces of `kⁿ` stable under all `f (T g)` are `0` and `kⁿ`.
For a local ring `O` this says that the reduction of `T` is absolutely irreducible. -/
theorem New.Selmer.eq_bot_or_eq_top_of_span_eq_top {X n O k : Type} [Fintype n] [DecidableEq n]
    [CommRing O] [Field k] (f : O →+* k) {T : X → Matrix n n O}
    (h_span : span O (range T) = ⊤) (U : Submodule k (n → k))
    (h_stable : ∀ g : X, ∀ v ∈ U, (T g).map f *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  -- Every matrix over `O` is a combination of the `T g`, so its image under `f` also preserves `U`.
  have h_all (x : Matrix n n O) : ∀ v ∈ U, x.map f *ᵥ v ∈ U := by
    induction eq_top_iff'.1 h_span x using span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact h_stable g
    | zero => simp
    | add x y _ _ hx hy =>
      intro v hv
      simpa [Matrix.map_add, add_mulVec] using U.add_mem (hx v hv) (hy v hv)
    | smul c x _ hx =>
      intro v hv
      simpa [Matrix.map_smul', smul_mulVec] using U.smul_mem (f c) (hx v hv)
  -- If `v ∈ U` has `v j ≠ 0`, the matrix units move `v` to multiples of all basis vectors.
  refine or_iff_not_imp_left.2 fun h_ne ↦ eq_top_iff'.2 fun w ↦ ?_
  obtain ⟨v, hv, hv_ne⟩ := U.ne_bot_iff.1 h_ne
  obtain ⟨j, hj⟩ : ∃ j : n, v j ≠ 0 := Function.ne_iff.1 hv_ne
  have h_single (i : n) : Pi.single i (w i) =
      (w i / v j) • ((Matrix.single i j 1 : Matrix n n O).map f *ᵥ v) := by
    ext l
    simp [single_mulVec, Pi.single_apply, Function.update_apply, hj]
  rw [← Finset.univ_sum_single w]
  simp only [h_single]
  exact sum_mem fun i _ ↦ U.smul_mem _ (h_all _ v hv)

/-- Let the matrices `T g` span all of `M_n(O)` over a coefficient ring `O`, and let `a` in
`GL_n(ℚ̄_ℓ)` conjugate each `T g` to a matrix `T' g` over `O`. Then `a` is a scalar times an element
of `GL_n(O)`. So the lattice `a Oⁿ` is a multiple of `Oⁿ`. -/
theorem New.Selmer.exists_eq_smul_of_conj_eq {X n : Type} [Fintype n] [DecidableEq n] {ℓ : ℕ}
    [ThePrime ℓ] {O : CoeffRing ℓ} {T T' : X → Matrix n n O} (h_span : span O (range T) = ⊤)
    (a : GL n (PadicAlgCl ℓ))
    (h_conj : ∀ g : X, a⁻¹.val * (T g).map O.val.val * a.val = (T' g).map O.val.val) :
    ∃ (α : (PadicAlgCl ℓ)ˣ) (k : GL n O), a.val = α.val • k.val.map O.val.val := by
  -- All products of an entry of `a⁻¹` with an entry of `a` lie in `O`. For an entry `α` of `a` of
  -- largest norm, both `α⁻¹ a` and its inverse `α a⁻¹` then have entries in `O`.
  rcases isEmpty_or_nonempty n with h_empty | h_nonempty
  · exact ⟨1, 1, Subsingleton.elim _ _⟩
  -- Conjugation by `a` preserves `M_n(O)`, which is spanned by the `T g`.
  have h_int (x : Matrix n n O) :
      ∃ y : Matrix n n O, a⁻¹.val * x.map O.val.val * a.val = y.map O.val.val := by
    induction eq_top_iff'.1 h_span x using span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨T' g, h_conj g⟩
    | zero => exact ⟨0, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨y', hy'⟩ := hx'
      exact ⟨y + y', by rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), mul_add,
        add_mul, hy, hy']⟩
    | smul c x _ hx =>
      obtain ⟨y, hy⟩ := hx
      have h_map (z : Matrix n n O) : (c • z).map O.val.val = c.val • z.map O.val.val := rfl
      exact ⟨c • y, by rw [h_map, h_map, Matrix.mul_smul, Matrix.smul_mul, hy]⟩
  -- The product `a⁻¹ p i * a j q` is an entry of the conjugate of a matrix unit.
  have h_prod (p i j q : n) : a⁻¹.val p i * a.val j q ∈ O.val := by
    obtain ⟨y, hy⟩ := h_int (Matrix.single i j 1)
    convert (y p q).prop
    simpa [Matrix.mul_apply, Matrix.single_apply, ite_and, apply_ite Subtype.val] using
      congrFun (congrFun hy p) q
  obtain ⟨⟨j, q⟩, h_max⟩ := Finite.exists_max fun x : n × n ↦ ‖a.val x.1 x.2‖
  have h_ne : a.val j q ≠ 0 := fun h_zero ↦
    a.ne_zero (Matrix.ext fun u v ↦ by simpa [h_zero] using h_max (u, v))
  obtain ⟨p, i, h_inv_ne⟩ : ∃ p i : n, a⁻¹.val p i ≠ 0 := by
    by_contra! h_zero
    exact a⁻¹.ne_zero (Matrix.ext h_zero)
  -- In `O`, the product with the largest entry divides the products with the other entries.
  have h_quot (u v : n) : (a.val j q)⁻¹ * a.val u v ∈ O.val := by
    have h_le : ‖a⁻¹.val p i * a.val u v‖ ≤ ‖a⁻¹.val p i * a.val j q‖ := by
      simpa only [norm_mul] using mul_le_mul_of_nonneg_left (h_max (u, v)) (norm_nonneg _)
    obtain ⟨c, hc⟩ := (O.dvd_iff_norm_le ⟨_, h_prod p i j q⟩ ⟨_, h_prod p i u v⟩).2 h_le
    have h_mul : a.val u v = a.val j q * c :=
      mul_left_cancel₀ h_inv_ne ((congrArg Subtype.val hc).trans (mul_assoc _ _ _))
    simp [h_mul, h_ne]
  let k : Matrix n n O := .of fun u v ↦ ⟨(a.val j q)⁻¹ * a.val u v, h_quot u v⟩
  let k' : Matrix n n O := .of fun u v ↦ ⟨a⁻¹.val u v * a.val j q, h_prod u v j q⟩
  have hk : k.map O.val.val = (a.val j q)⁻¹ • a.val := rfl
  have hk' : k'.map O.val.val = a.val j q • a⁻¹.val := Matrix.ext fun _ _ ↦ mul_comm _ _
  have h_inv : k * k' = 1 := by
    refine Matrix.map_injective (f := O.val.val) Subtype.val_injective ?_
    change (k * k').map O.val.val = (1 : Matrix n n O).map O.val.val
    rw [Matrix.map_mul, hk, hk', Matrix.map_one _ (map_zero _) (map_one _), smul_mul_smul_comm,
      inv_mul_cancel₀ h_ne, one_smul, a.mul_inv]
  refine ⟨Units.mk0 (a.val j q) h_ne, ⟨k, k', h_inv, mul_eq_one_comm.1 h_inv⟩, ?_⟩
  rw [hk, Units.val_mk0, smul_inv_smul₀ h_ne]

end ResidualIrreducibility

/-!
## Uniform approximation of eigensystems and pseudorepresentations

* `New.IsApproximatingMonoid`: a closed submonoid of pairs of a value and a family of values, in
  which each value is a uniform limit of linear combinations of the family.
* `New.exists_isApproximatingMonoid_of_mem_uniformClosure`: an eigenfunction in the closure of the
  span of eigenfunctions of operators that do not increase the sup norm gives such an approximation
  of its eigenvalues.
-/

section Pseudorepresentation

open Filter MvPolynomial Finset Submodule Metric Matrix MonoidAlgebra Ideal.Quotient LinearMap
  Module IsAlgClosed IsUniformAddGroup

namespace New

variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] [DecidableEq n]

/-- For a set `S` of functions `ι → K`, `K` a normed field, the closure of the `K`-span of `S` in
the topology of uniform convergence. -/
def uniformClosure (S : Set (ι → K)) : Submodule K (ι → K) :=
  (topologicalClosure (M := UniformFun ι K) (span K S) :)

variable {S : Set (ι → K)} {f : ι → K}

/-- A function lies in the uniform closure of the span of `S` exactly when, for every `ε > 0`, some
element of the span is within `ε` of it at all points. -/
lemma mem_uniformClosure :
    f ∈ uniformClosure S ↔ ∀ ε > (0 : ℝ), ∃ g ∈ span K S, ∀ x : ι, ‖f x - g x‖ ≤ ε := by
  -- The closure in `UniformFun ι K`, read through the basis of entourages `‖a - b‖ ≤ ε`.
  simpa [dist_eq_norm] using!
    mem_closure_iff_nhds_basis (UniformFun.hasBasis_nhds_of_basis _ _ f uniformity_basis_dist_le)

/-- Approximation of a submonoid `N` of pairs `(t, φ)`, with `t` in `K` and `φ` a family indexed by
pairs `(η, i)` with `i < s η`. The set `N` is closed. As `η > 0` tends to `0`, the sum over `i` of
`c η i * φ (η, i)` tends to `t`, uniformly over `(t, φ) ∈ N`. -/
def IsApproximatingMonoid (s : Set.Ioi (0 : ℝ) → ℕ) (c : ∀ η : Set.Ioi (0 : ℝ), Fin (s η) → K)
    (N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K))) :
    Prop :=
  IsClosed N.carrier ∧
  TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
    (fun p : N ↦ p.val.fst) atBot

/-- The monoid `N` of an approximation `New.IsApproximatingMonoid s c N` is closed. -/
lemma IsApproximatingMonoid.isClosed_carrier {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) : IsClosed N.carrier :=
  And.left h_apx

/-- In an approximation `New.IsApproximatingMonoid s c N`, the sum over `i` of
`c η i * p.val.snd (η, i)` tends to `p.val.fst` as `η > 0` tends to `0`, uniformly over `p ∈ N`. -/
lemma IsApproximatingMonoid.tendstoUniformly {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) :
    TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
      (fun p : N ↦ p.val.fst) atBot :=
  And.right h_apx

/-- Let `S` be a set of functions `ι → K`, with `K` a normed field, and let `f ≠ 0` lie in the
closure of the `K`-span of `S` for uniform convergence. Then there exist `s : (η > 0) → ℕ`,
coefficients `c η i ∈ K`, a closed submonoid `N` of pairs `(t, φ)` (with `t ∈ K` and `φ` a family
indexed by pairs `(η, i)`, `i < s η`) such that `∑_i c η i * φ (η, i) → t` as `η → 0` uniformly on
`N`, and functions `y (η, i)` in `S`, with the following property. If a linear operator that does
not increase the sup norm has `f` as eigenfunction with eigenvalue `t` and each `y (η, i)` as
eigenfunction with eigenvalue `φ (η, i)`, then `(t, φ) ∈ N`. -/
lemma exists_isApproximatingMonoid_of_mem_uniformClosure (hf : f ≠ 0)
    (hf_mem : f ∈ uniformClosure S) :
    ∃ (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K)
        (N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))),
      IsApproximatingMonoid s c N ∧
      ∃ y : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → S,
        ∀ p : K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K),
        (∃ T : End K (ι → K),
          -- (a) `T` is a contraction for the supremum norm
          (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
          -- (b) `f` and the `y i` are eigenvectors, with eigenvalues `p.fst` and `p.snd i`
          T f = p.fst • f ∧
          ∀ i : (η : Set.Ioi (0 : ℝ)) × Fin (s η), T (y i) = p.snd i • y i) →
        p ∈ N := by
  -- Normalise `f z = 1` and approximate `f` within `η` by a combination of vectors of `S`. A
  -- contraction `T` keeps the error `≤ η`; evaluating at `z` puts the eigenvalue at `f` within
  -- `η` of a combination of the other eigenvalues. The bound passes to the closure of the monoid
  -- `N` of such eigenvalue systems.
  obtain ⟨z, hz : f z ≠ 0⟩ := Function.ne_iff.mp hf
  have h_approx (η : Set.Ioi (0 : ℝ)) : ∃ (m : ℕ) (a : Fin m → K) (y : Fin m → S),
      ∀ w : ι, ‖((f z)⁻¹ • f - ∑ j, a j • (y j).val) w‖ ≤ η := by
    simpa [mem_span_set'] using mem_uniformClosure.1 (smul_mem _ (f z)⁻¹ hf_mem) η η.prop
  choose s a y hy using h_approx
  -- `N`: the eigenvalue systems of contractions with eigenvectors `f` and all `y η j`.
  let N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K)) :=
    { carrier := {p | ∃ T : End K (ι → K),
        (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
        T f = p.fst • f ∧ ∀ i, T (y i.fst i.snd) = p.snd i • y i.fst i.snd}
      mul_mem' := by
        rintro p p' ⟨T, hT_le, hT_f, hT_y⟩ ⟨T', hT'_le, hT'_f, hT'_y⟩
        exact ⟨T' * T, fun g r hg x ↦ hT'_le _ _ (hT_le g r hg) x,
          by simp [hT_f, hT'_f, mul_smul], fun i ↦ by simp [hT_y, hT'_y, mul_smul]⟩
      one_mem' := ⟨1, by simp⟩ }
  -- Evaluating at `z` the image under `T` of the approximation of `f / f z`.
  have h_dist (η : Set.Ioi (0 : ℝ)) :
      ∀ p ∈ N, dist p.fst (∑ j, a η j * (y η j).val z * p.snd ⟨η, j⟩) ≤ η := by
    rintro p ⟨T, hT, hTf, hTy⟩
    have h_bound : ‖T ((f z)⁻¹ • f - ∑ j, a η j • (y η j).val) z‖ ≤ η := hT _ _ (hy η) z
    simpa [hTy ⟨η, _⟩, hTf, hz, ← dist_eq_norm, mul_comm, ← mul_assoc] using h_bound
  refine ⟨s, fun η j ↦ a η j * (y η j).val z, N.topologicalClosure,
    ⟨isClosed_closure, tendstoUniformly_iff.2 fun ε hε ↦ ?_⟩, fun i ↦ y i.fst i.snd,
    fun _ hp ↦ N.le_topologicalClosure hp⟩
  filter_upwards [eventually_lt_atBot (⟨ε, hε⟩ : Set.Ioi (0 : ℝ))] with η hη p
  exact (le_on_closure (h_dist η) (by fun_prop) (by fun_prop) p.prop).trans_lt hη

/-- Given `New.IsApproximatingMonoid s c N`, let `B` be a polynomial in the variables `ι`, and let
`f p x` be elements of `N`. Then the sum over `i` of `c η i` times the value of `B` at the `(η, i)`
components of the `f p x` tends to the value of `B` at their first components, uniformly in `p`. -/
lemma IsApproximatingMonoid.tendstoUniformly_eval {P : Type*} {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (B : MvPolynomial ι K) (f : P → ι → N) :
    TendstoUniformly
      (fun (η : Set.Ioi (0 : ℝ)) (p : P) ↦
        ∑ i : Fin (s η), c η i * B.eval fun x : ι ↦ (f p x).val.snd ⟨η, i⟩)
      (fun p : P ↦ B.eval fun x : ι ↦ (f p x).val.fst) atBot := by
  induction B using MvPolynomial.induction_on' with
  | monomial m a =>
    -- the monomial `m` is evaluated at a product of points of the monoid `N`; scale by `a`
    have h_prod : TendstoUniformly
        (fun (η : Set.Ioi (0 : ℝ)) (p : P) ↦
          ∑ i : Fin (s η), c η i * (m.prod fun x e ↦ f p x ^ e).val.snd ⟨η, i⟩)
        (fun p : P ↦ (m.prod fun x e ↦ f p x ^ e).val.fst) atBot :=
      h_apx.tendstoUniformly.comp fun p ↦ m.prod fun x e ↦ f p x ^ e
    simpa [mul_left_comm, eval_monomial, Finsupp.prod, Function.comp_def, Prod.snd_prod, mul_sum,
      Prod.fst_prod] using (uniformContinuous_mul_left' a).comp_tendstoUniformly h_prod
  | add B B' hB hB' => simpa [mul_add, sum_add_distrib, Pi.add_def] using hB.add hB'

/-- The polynomials `newtonPoly j m` over k in X_0, X_1, … are defined by `newtonPoly 0 m = 1` and
`newtonPoly (j + 1) m = X m * newtonPoly j 1 - j • newtonPoly j (m + 1)`. At the power sums,
`newtonPoly j 1` equals j! times the j-th elementary symmetric function. -/
noncomputable def newtonPoly : ℕ → ℕ → MvPolynomial ℕ k :=
  Nat.rec 1 fun j b m ↦ X m * b 1 - j • b (m + 1)

private lemma newtonPoly_zero (m : ℕ) : newtonPoly 0 m = (1 : MvPolynomial ℕ k) := rfl

/-- The recursion that defines `newtonPoly`. -/
private lemma newtonPoly_succ (j m : ℕ) :
    newtonPoly (j + 1) m = (X m * newtonPoly j 1 - j • newtonPoly j (m + 1) : MvPolynomial ℕ k) :=
  rfl

/-- The polynomials `newtonPoly j m` over `k` in variables X_0, X_1, … are defined by
`newtonPoly 0 m = 1` and `newtonPoly (j + 1) m = X m * newtonPoly j 1 - j • newtonPoly j (m + 1)`.
Newton's identities: for a multiset `s` in `k`, evaluating `newtonPoly j 1` at X_m ↦ ∑_{a ∈ s} a ^ m
(the power sums of `s`) gives `j!` times the `j`-th elementary symmetric function of `s`. -/
lemma eval_newtonPoly (s : Multiset k) :
    ∀ j : ℕ, eval (fun m : ℕ ↦ (s.map fun a : k ↦ a ^ m).sum) (newtonPoly j 1) =
      j.factorial * s.esymm j := by
  -- Newton's identities, by induction on `s`: `add_pow_eval` says how `newtonPoly` changes when a
  -- new element `a` adds `a ^ m` to each power sum `p m`.
  have add_pow_eval (a : k) (p : ℕ → k) (j m : ℕ) :
      eval (fun m ↦ a ^ m + p m) (newtonPoly (j + 1) m) =
        eval p (newtonPoly (j + 1) m) + j * a * eval p (newtonPoly j m) +
          a ^ m * eval p (newtonPoly j 1) := by
    induction j generalizing m with
    | zero => simp [newtonPoly_succ, newtonPoly_zero, add_comm]
    | succ j ih =>
      -- unfold `newtonPoly (j + 2) m` and apply `ih` at `1` and at `m + 1`
      simp only [newtonPoly_succ (j + 1), map_sub, map_mul, map_nsmul, eval_X, ih]
      -- unfold `newtonPoly (j + 1) m` from the right-hand side
      simp only [newtonPoly_succ j, map_sub, map_mul, eval_X, nsmul_eq_mul, map_natCast]
      push_cast
      ring
  have const_coeff (j m : ℕ) : (newtonPoly (j + 1) m).constantCoeff = (0 : k) := by
    induction j generalizing m <;> simp_all [newtonPoly_succ]
  intro j
  induction s using Multiset.induction generalizing j with
  | empty =>
    -- all power sums are zero, so only the constant coefficient is left
    cases j <;>
      simp [newtonPoly_zero, const_coeff, Multiset.powersetCard_zero_right, Multiset.esymm]
  | cons a s ih =>
    rcases j with _ | j
    · simp [newtonPoly_zero, Multiset.esymm]
    -- The power sums of `a ::ₘ s` are `a ^ m` plus those of `s`; `add_pow_eval` and `ih` expand
    -- the left side, and `esymm (j + 1)` of `a ::ₘ s` is `esymm (j + 1) + a * esymm j` of `s`.
    simp only [Multiset.map_cons, Multiset.sum_cons, add_pow_eval, ih]
    simp [Nat.factorial_succ, Multiset.sum_map_mul_left, Multiset.esymm, mul_assoc]
    ring

/-- Let `τ` be a linear form on a `k`-algebra `A` and `y : A` with `y ^ (m + 1) = l ^ m • y` for all
`m`. At the values `τ (y ^ i)`, the Newton polynomial `newtonPoly (j + 1) (m + 1)` takes the value
`l ^ m` times the product of `τ y - i * l` over `i ≤ j`. -/
private lemma eval_newtonPoly_eq_pow_mul_prod_of_pow_succ_eq_smul {A : Type*} [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : ∀ m : ℕ, y ^ (m + 1) = l ^ m • y) (j : ℕ) :
    ∀ m : ℕ, eval (fun i : ℕ ↦ τ (y ^ i)) (newtonPoly (j + 1) (m + 1)) =
      l ^ m * ∏ i ∈ range (j + 1), (τ y - i * l) := by
  induction j with
  | zero => simp [newtonPoly_succ, newtonPoly_zero, hy]
  | succ j ih =>
    intro m
    -- unfold one step: `X (m + 1) * newtonPoly (j + 1) 1 - (j + 1) • newtonPoly (j + 1) (m + 2)`;
    -- `ih` at `0` and at `m + 1` turns both into products
    rw [newtonPoly_succ (j + 1), map_sub, map_mul, map_nsmul, eval_X, ih 0, ih (m + 1), hy,
      map_smul, prod_range_succ _ (j + 1), smul_eq_mul, nsmul_eq_mul]
    ring

/-- Let `τ` be a linear form on a `k`-algebra `A` and `y : A` with `y ^ (m + 1) = l ^ m • y` for all
`m`. If the Newton polynomial `newtonPoly (d + 1) 1` vanishes at the values `τ (y ^ i)`, then
`τ y = j * l` for some natural number `j`. -/
private lemma exists_eq_nat_mul_of_eval_newtonPoly_eq_zero {A : Type*} [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : ∀ m : ℕ, y ^ (m + 1) = l ^ m • y) {d : ℕ}
    (h_zero : eval (fun i : ℕ ↦ τ (y ^ i)) (newtonPoly (d + 1) 1) = 0) :
    ∃ j : ℕ, τ y = j * l := by
  -- at `m = 0` the Newton polynomial is the product of the `τ y - i * l`, `i ≤ d`, so one vanishes
  have h_prod : ∏ i ∈ range (d + 1), (τ y - i * l) = 0 := by
    simpa using (eval_newtonPoly_eq_pow_mul_prod_of_pow_succ_eq_smul τ hy d 0).symm.trans h_zero
  obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp h_prod
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- More than `card n ^ 2` linear forms `A ↦ trace (M i * A)` on the `n × n` matrices over a
field are linearly dependent. -/
private lemma _root_.Matrix.not_linearIndependent_trace_mul_of_card_lt {k n N : Type*} [Field k]
    [Fintype n] [DecidableEq n] [Fintype N] (M : N → Matrix n n k)
    (h_card : Fintype.card n * Fintype.card n < Fintype.card N) :
    ¬LinearIndependent k fun (i : N) (A : Matrix n n k) ↦ (M i * A).trace := by
  intro h_ind
  -- the `M i` would be independent in a space of dimension `card n * card n`
  have h_le : Fintype.card N ≤ Module.finrank k (Matrix n n k) :=
    (LinearIndependent.of_comp (v := M) (pi fun A ↦ traceLinearMap n k k ∘ₗ mulRight k A)
      h_ind).fintype_card_le_finrank
  simp only [finrank_matrix, Module.finrank_self, mul_one] at h_le
  lia

/-- The linear form on `k[G]` that extends `T : G → k`. -/
private noncomputable def linearExtension (T : G → k) : k[G] →ₗ[k] k :=
  (aeval T).toLinearMap ∘ₗ Finsupp.lift _ k G X ∘ₗ (coeffLinearEquiv k).toLinearMap

/-- If `T : G → k` obeys every polynomial identity among traces of homomorphisms `G →* GL n k`, then
its linear extension to `k[G]` obeys every polynomial identity among traces of algebra maps
`k[G] →ₐ[k] Matrix n n k`. -/
private lemma eval_linearExtension_eq_zero {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0)
    (B : MvPolynomial k[G] k)
    (hB : ∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) :
    eval (linearExtension T) B = 0 := by
  -- Apply `h_identities` to `B` with each variable `X (∑ c g • g)` replaced by `∑ c g • X g`.
  refine (B.aeval_bind₁ T _).symm.trans (h_identities _ fun ρ ↦ (aeval_bind₁ ..).trans ?_)
  simpa [Finsupp.sum, lift_apply] using
    hB (MonoidAlgebra.lift k (Matrix n n k) G ((Units.coeHom (Matrix n n k)).comp ρ))

/-- The kernel of the pairing `(x, y) ↦ t (x * y)` on `k[G]`, for a linear form `t` with
`t (x * y) = t (y * x)`; this symmetry makes the kernel a left ideal. -/
private def pairingKernel (t : k[G] →ₗ[k] k) (t_comm : ∀ x y : k[G], t (x * y) = t (y * x)) :
    Ideal k[G] :=
  { toAddSubmonoid := ((mul k k[G]).compr₂ t).ker.toAddSubmonoid
    smul_mem' := fun a x hx ↦ by simp_all [t_comm a, DFunLike.ext_iff, mul_assoc] }

/-- Let `t` be a linear form on `k[G]` that obeys every polynomial identity among traces of algebra
maps `k[G] → Matrix n n k`. Then the quotient of `k[G]` by the kernel of the pairing `t (x * y)` is
finite-dimensional: for `card n ^ 2 + 1` elements `s i`, independent modulo the kernel, the forms
`y ↦ t (s i * y)` would be independent, but their minors `det (t (s i * b j))` are polynomial
identities among traces, and these vanish since the `ρ (s i)` are dependent in every `ρ`. -/
private lemma finite_quotient_pairingKernel (t : k[G] →ₗ[k] k)
    (t_comm : ∀ x y : k[G], t (x * y) = t (y * x)) [hI : (pairingKernel t t_comm).IsTwoSided]
    (h_alg : ∀ B : MvPolynomial k[G] k,
      (∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    Module.Finite k (k[G] ⧸ pairingKernel t t_comm) := by
  let N : ℕ := Fintype.card n * Fintype.card n + 1
  refine rank_lt_aleph0_iff.mp (not_le.mp fun h_inf ↦ ?_)
  obtain ⟨s, hs⟩ : ∃ s : Fin N → k[G], LinearIndependent k (mk (pairingKernel t t_comm) ∘ s) :=
    mk_surjective.comp_left.exists.mp (le_rank_iff.mp (Cardinal.aleph0_le.mp h_inf N))
  have h_ltoFun : LinearMap.ker (ltoFun k k[G] k k) = ⊥ := by aesop
  have h_indep : LinearIndependent k fun (i : Fin N) (y : k[G]) ↦ t (s i * y) :=
    (hs.map' _ (ker_liftQ_eq_bot' _ _ rfl)).map' (ltoFun k k[G] k k) h_ltoFun
  have h_dep (ρ : k[G] →ₐ[k] Matrix n n k) :
      ¬LinearIndependent k fun (i : Fin N) (A : Matrix n n k) ↦ (ρ (s i) * A).trace :=
    Matrix.not_linearIndependent_trace_mul_of_card_lt _ (by simp [N])
  refine det_eval_eq_zero_iff_not_linearIndependent.mp (fun b ↦ ?_) h_indep
  -- the minor `det (t (s i * b j))` is `t` at a polynomial that vanishes on traces
  have h_det_zero : eval t (of fun i j ↦ X (s i * b j) : Matrix (Fin N) (Fin N) _)ᵀ.det = 0 := by
    refine h_alg _ fun ρ ↦ ?_
    simpa [det_apply, Function.flip_def] using det_eval_eq_zero_iff_not_linearIndependent.mpr
      (h_dep ρ) (ρ ∘ b)
  simpa [det_apply, Function.flip_def] using h_det_zero

/-- A weak form of the Procesi–Taylor theorem: over an algebraically closed field `k` of
characteristic `0`, a function `T : G → k` that satisfies every polynomial identity holding among
the traces of homomorphisms `G →* GL n k` is the trace of such a homomorphism `r` with
non-degenerate trace form (`New.IsTraceNondeg`). -/
lemma exists_rep_of_trace_identities [IsAlgClosed k] [CharZero k] {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ r : G →* GL n k, IsTraceNondeg (n := n) r ∧ ∀ g : G, (r g).val.trace = T g := by
  -- Extend `T` to a linear form `t` on `k[G]` and divide by the kernel `I` of the pairing
  -- `t (x * y)`. Identities of traces show that the quotient is finite-dimensional, has no
  -- nonzero ideal of square zero, and that `t` takes natural values on idempotents;
  -- Wedderburn's theorem then gives the representation.
  let t : k[G] →ₗ[k] k := linearExtension T
  have h_alg : ∀ B : MvPolynomial k[G] k,
      (∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) → eval t B = 0 :=
    eval_linearExtension_eq_zero h_identities
  have t_comm (x y : k[G]) : t (x * y) = t (y * x) := by
    simpa [trace_mul_comm (m := n) (n := n), sub_eq_zero] using h_alg (X (x * y - y * x))
  let I : Ideal k[G] := pairingKernel t t_comm
  have hI_twoSided : I.IsTwoSided := ⟨by simp_all [I, pairingKernel, mul_assoc, DFunLike.ext_iff]⟩
  let τ : k[G] ⧸ I →ₗ[k] k := liftQ _ t fun x hx ↦ by simpa using LinearMap.congr_fun hx 1
  -- If `x ^ (m + 1) = l ^ m • x`, then `τ x ∈ ℕ l`: the Newton polynomial for the elementary
  -- symmetric function of degree `card n + 1` vanishes on traces, and here it equals
  -- `∏ (τ x - i * l)` over `i ≤ card n`.
  have τ_nat (l : k) (x : k[G] ⧸ I) (hx : ∀ m : ℕ, x ^ (m + 1) = l ^ m • x) :
      ∃ j : ℕ, τ x = j * l := by
    obtain ⟨x, rfl⟩ := mk_surjective (I := I) x
    have h_zero : eval t (rename (fun i : ℕ ↦ x ^ i) (newtonPoly (Fintype.card n + 1) 1)) = 0 := by
      refine h_alg _ fun ρ ↦ ?_
      -- at the traces of the powers of `ρ x` the Newton polynomial is `(card n + 1)!` times the
      -- elementary symmetric function of degree `card n + 1` of the `card n` eigenvalues: `0`
      simp [eval_rename, eval_newtonPoly, trace_pow_eq_sum_roots, card_roots_eq_natDegree,
        Function.comp_def, Multiset.esymm]
    rw [eval_rename] at h_zero
    exact exists_eq_nat_mul_of_eval_newtonPoly_eq_zero τ hx h_zero
  have h_finite : Module.Finite k (k[G] ⧸ I) :=
    finite_quotient_pairingKernel t t_comm h_alg (hI := hI_twoSided)
  -- If `x g x = 0` for all `g`, each `x g` has square zero, so `t (x g) = 0` (`τ_nat` with `l = 0`)
  -- and `x ∈ I`.
  let π : G →* k[G] ⧸ I := (mk I).toMonoidHom.comp (of k G)
  have h_semisimple (x : k[G] ⧸ I) (_hx_span : x ∈ span k (Set.range π))
      (hx : ∀ g : G, x * π g * x = 0) : x = 0 := by
    obtain ⟨x, rfl⟩ := mk_surjective (I := I) x
    refine eq_zero_iff_mem.mpr ?_
    ext g
    have h_sq (m : ℕ) : (mk I x * π g) ^ (m + 1) = (0 : k) ^ m • (mk I x * π g) := by
      cases m <;> simp_all [pow_succ', ← mul_assoc]
    obtain ⟨j, hj⟩ := τ_nat 0 (mk I x * π g) h_sq
    simpa [show τ (mk I x * π g) = t (x * .single g 1) from rfl] using hj
  -- Wedderburn: `π = F ∘ s`, where `s G` spans a product of matrix algebras and `F` is an algebra
  -- map from it to the quotient.
  obtain ⟨b, d, hd, s, F, -, hs_span, hF⟩ :=
    exists_wedderburn (k := k) π (.id G) h_semisimple ⟨by simp⟩
  -- On the product of matrix algebras `τ ∘ₗ F` is a trace, natural on the idempotents
  -- `piMatrixUnit i` (`τ_nat` with `l = 1`) and `card n` at `1`; so `exists_rep_of_trace` applies.
  have hτF_comm (x y : PiMatrix k d) :
      (τ ∘ₗ F.toLinearMap) (x * y) = (τ ∘ₗ F.toLinearMap) (y * x) := by
    simpa using (F x).ind₂ t_comm (F y)
  have hτF_nat (i : Fin b) : ∃ m : ℕ, (τ ∘ₗ F.toLinearMap) (piMatrixUnit i) = m := by
    simpa using τ_nat 1 (F (piMatrixUnit i)) fun m ↦ by
      simp [(isIdempotentElem_map_piMatrixUnit F i).pow_succ_eq]
  have hτF_one : (τ ∘ₗ F.toLinearMap) 1 = Fintype.card n := by
    -- the identity `X 1 - card n` holds among traces, as the trace of `1` is `card n`
    have h_one : eval t (X 1 - ∑ _ : n, 1) = 0 := h_alg _ fun ρ ↦ by simp
    simpa [show τ 1 = t 1 from rfl, sub_eq_zero] using h_one
  obtain ⟨r, hr, hr_trace⟩ :=
    exists_rep_of_trace (n := n) hs_span (τ ∘ₗ F.toLinearMap) hτF_comm hτF_nat hτF_one
  refine ⟨r, hr, fun g ↦ ?_⟩
  calc (r g).val.trace = τ (F (s g)) := hr_trace g
    _ = τ (π g) := congrArg τ (hF g)
    _ = t (.single g 1) := rfl
    _ = T g := by simp [t, linearExtension]

/-- A limit of traces is a trace. Let `N` be a closed submonoid of pairs `(t, φ)` on which
`∑ i, c η i * φ (η, i)` tends to `t` uniformly as `η → 0` (`IsApproximatingMonoid s c N`). For each
`g` let `F g` be a nontrivial filter on `N` along which `t` eventually lies in the complete set `L`
and each `φ x` tends to the trace of `r x g`, with each `r x` continuous. Then some continuous `R`,
whose trace form is non-degenerate on the span of its matrices, has `(tr (R g), (tr (r x g))_x) ∈ N`
for all `g`. -/
lemma GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace [TopologicalSpace G]
    [IsTopologicalGroup G] [IsAlgClosed K]
    [CharZero K] {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (F : G → Filter N) [∀ g : G, (F g).NeBot] {L : Set K}
    (hL : IsComplete L) (h_mem : ∀ g : G, ∀ᶠ p : N in F g, p.val.fst ∈ L)
    {r : (η : Set.Ioi (0 : ℝ)) × Fin (s η) → G →* GL n K}
    (hr_cont : ∀ x : (η : Set.Ioi (0 : ℝ)) × Fin (s η), Continuous (r x))
    (h_tendsto : ∀ (g : G) (x : (η : Set.Ioi (0 : ℝ)) × Fin (s η)),
      (F g).Tendsto (fun p : N ↦ p.val.snd x) (nhds (r x g).val.trace)) :
    ∃ R : G →* GL n K,
      Continuous R ∧ IsTraceNondeg R ∧
      ∀ g : G,
        ((R g).val.trace, fun x : (η : Set.Ioi (0 : ℝ)) × Fin (s η) ↦ (r x g).val.trace) ∈ N := by
  -- Along `F g` the first components have a limit `T g`. The approximation passes to the limit,
  -- so `T` is continuous and obeys the trace identities: it is a trace.
  have fst_cauchy (g : G) : Cauchy ((F g).map fun p : N ↦ p.val.fst) := by
    -- For each `η` the approximating sums converge along `F g`: their differences tend to `0`.
    -- A uniform limit of such families is again Cauchy.
    have sum_diff (η : Set.Ioi (0 : ℝ)) :
        Tendsto (fun q : N × N ↦
            ∑ i, c η i * q.fst.val.snd ⟨η, i⟩ - ∑ i, c η i * q.snd.val.snd ⟨η, i⟩)
          (F g ×ˢ F g) (nhds 0) :=
      ((cauchy_map_iff_tendsto (F g) _).mp
        (tendsto_finsetSum _ fun i _ ↦ (h_tendsto g _).const_mul _).cauchy_map).right
    refine (cauchy_map_iff_tendsto (F g) fun p : N ↦ p.val.fst).mpr ⟨map_neBot, ?_⟩
    exact ((h_apx.tendstoUniformly.comp Prod.fst).sub
      (h_apx.tendstoUniformly.comp Prod.snd)).tendsto_of_eventually_tendsto
        (.of_forall sum_diff) tendsto_const_nhds
  have h_lim (g : G) : ∃ t : K, (F g).Tendsto (fun p : N ↦ p.val.fst) (nhds t) :=
    (hL _ (fst_cauchy g) (tendsto_principal.mpr (h_mem g))).imp fun _ ht ↦ ht.2
  choose T hT using h_lim
  -- The limit system at `g`, as a point of the closed monoid `N`.
  let point (g : G) : N := ⟨(T g, fun x ↦ (r x g).val.trace), h_apx.isClosed_carrier.mem_of_tendsto
    (.prodMk_nhds (hT g) (tendsto_pi_nhds.2 (h_tendsto g))) (by simp)⟩
  have T_cont : Continuous T := by
    have sum_cont (η : Set.Ioi (0 : ℝ)) :
        Continuous fun g : G ↦ ∑ i : Fin (s η), c η i * (r ⟨η, i⟩ g).val.trace := by fun_prop
    exact (h_apx.tendstoUniformly.comp point).continuous (.of_forall sum_cont)
  -- A polynomial `D` that vanishes on all traces vanishes on their limit `T`.
  have T_identities (D : MvPolynomial G K)
      (hD : ∀ x : G →* GL n K, eval (fun g : G ↦ (x g).val.trace) D = 0) : eval T D = 0 := by
    have h_lim : Tendsto (fun η : Set.Ioi (0 : ℝ) ↦
        ∑ i : Fin (s η), c η i * D.eval fun g : G ↦ (r ⟨η, i⟩ g).val.trace) atBot
          (nhds (D.eval T)) :=
      (h_apx.tendstoUniformly_eval D ![point]).tendsto_at 0
    simpa [hD, eq_comm] using h_lim
  obtain ⟨R, hR, trace_R⟩ := exists_rep_of_trace_identities T_identities
  obtain rfl : (fun g ↦ (R g).val.trace) = T := funext trace_R
  exact ⟨R, hR.continuous_of_trace T_cont, hR, fun g ↦ (point g).prop⟩

end New

end Pseudorepresentation

end

end GrhPort3

-- Lib.General.LinearAlgebra.TensorChains
section GrhPort4

/-!
# Chains of linear maps, tensor products of their data, and separation by forms

The file composes initial segments of a chain of linear maps and computes the index of the
stabiliser of a nonzero vector in a finite general linear group. It extends a chain of bilinear
steps from pure data to arbitrary tensors of the data.

## Main definitions and results

* `New.index_stabilizer_GL_vector`: over a finite field `F`, the stabiliser in `GL n F` of a nonzero
  vector has index `|F| ^ |n| - 1`, by orbit-stabiliser.
* `New.TensorChain`: the tensor product `S (j-1) ⊗ (⋯ ⊗ (S 0 ⊗ ℂ))`, which is `ℂ` for `j = 0`.
* `New.TensorChain.lift`, `New.TensorChain.lift_pure`: for `x` in `M 0`, the linear map to `M j`
  that sends a pure tensor to the composite (`New.compUpTo`) of the maps `b i (f i)`, `i < j`,
  applied to `x`.
* `New.TensorChain.ofPairs`, `New.TensorChain.lift_ofPairs`: data of double steps regrouped into
  single factors.
* `New.tensor_eq_zero_of_separating`: over a principal ideal domain, if the forms `f i` on `U` have
  no common zero but `0` and `V` is torsion-free, then the maps `U ⊗ V → V`,
  `u ⊗ v ↦ f i u • v`, have no common zero but `0`.
-/

noncomputable section

/-!
## Composites of chains and the stabiliser of a vector in a finite GL

* `New.exists_GL_smul_single`: a vector with a unit entry is a column of an invertible matrix.
-/

section CompositionChain

variable {R n : Type _} [CommRing R] [Fintype n] [DecidableEq n]

/-- For linear maps `L i : M i → M (i + 1)`, the composite `L (j-1) ∘ ⋯ ∘ L 0 : M 0 → M j`; the
identity for `j = 0`. -/
def New.compUpTo {M : ℕ → Type _} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ j : ℕ, M 0 →ₗ[R] M j
  | 0 => LinearMap.id
  | j + 1 => L j ∘ₗ compUpTo L j

section

variable {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
  (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1))

lemma New.compUpTo_zero_apply (x : M 0) : compUpTo L 0 x = x :=
  rfl

lemma New.compUpTo_succ_apply (j : ℕ) (x : M 0) : compUpTo L (j + 1) x = L j (compUpTo L j x) :=
  rfl

end

open Matrix MulAction

/-- Over a commutative ring, a vector with a unit entry is, for any `i`, the `i`-th column
`g • Pi.single i 1` of an invertible matrix `g`. -/
lemma New.exists_GL_smul_single {v : n → R} (hv : ∃ j : n, IsUnit (v j)) (i : n) :
    ∃ g : GL n R, g • Pi.single i 1 = v := by
  -- Put `v` in the `j`-th column of the identity (determinant `v j`), then swap columns `i` and
  -- `j`.
  obtain ⟨j, hj⟩ := hv
  have h_det : IsUnit (updateCol 1 j v).det := by simpa [← cramer_apply] using hj
  exact ⟨.mk'' _ h_det * .swap R j i, funext fun _ ↦ by simp [Units.smul_def]⟩

/-- Over a finite field `F`, the stabiliser in `GL n F` of a nonzero vector has index
`|F| ^ |n| - 1`, the number of nonzero vectors. -/
lemma New.index_stabilizer_GL_vector {F : Type*} [Field F] [Finite F] {u : n → F} (hu : u ≠ 0) :
    (stabilizer (GL n F) u).index = Nat.card F ^ Fintype.card n - 1 := by
  -- By orbit-stabiliser the index is the size of the orbit, which is the set of nonzero vectors.
  -- Any index `j` will do (one exists as `u ≠ 0`): compute the orbit of the basis vector `e_j`.
  obtain ⟨j, -⟩ := Function.ne_iff.1 hu
  have h_mem_orbit (v : n → F) (hv : v ≠ 0) : v ∈ orbit (GL n F) (Pi.single j 1 : n → F) :=
    exists_GL_smul_single (by simpa [Function.ne_iff] using hv) j
  have h_orbit : orbit (GL n F) u = {0}ᶜ := by
    rw [orbit_eq_iff.2 (h_mem_orbit u hu)]
    -- An invertible matrix does not send `e_j` to `0`.
    exact subset_antisymm (by simp [mem_orbit_iff, smul_eq_zero_iff_eq]) h_mem_orbit
  rw [index_stabilizer, h_orbit, Set.ncard_compl]
  simp [Nat.card_fun]

end CompositionChain

/-!
## Iterated tensor products of data and the multilinear chain of maps

A chain of bilinear steps `b j : S j → M j → M (j + 1)` is multilinear in its data, so it factors
through the tensor product of the spaces `S j`, and so extends from pure data to arbitrary tensors.
-/

section TensorChain

open TensorProduct LinearMap Finset

variable (S : ℕ → Type)
  {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (S j)] [∀ j : ℕ, Module ℂ (S j)]
  [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module ℂ (M j)]
  (b : ∀ j : ℕ, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1)) (t : ∀ j : ℕ, S j →ₗ[ℂ] S j) (f : ∀ j : ℕ, S j)

/-- The complex tensor product `S (j-1) ⊗ (⋯ ⊗ (S 0 ⊗ ℂ))`, equal to `ℂ` for `j = 0`. Below it is
written `S (j-1) ⊗ ⋯ ⊗ S 0`, the last factor `ℂ` (and `1` in pure tensors) being left out. -/
def New.TensorChain : ℕ → ModuleCat ℂ
  | 0 => ModuleCat.of ℂ ℂ
  | j + 1 => ModuleCat.of ℂ (S j ⊗[ℂ] TensorChain j)

namespace New.TensorChain

variable {S}

/-- For a family of vectors `f i` in `S i`, the pure tensor `f (j-1) ⊗ ⋯ ⊗ f 0` in
`S (j-1) ⊗ ⋯ ⊗ S 0`; it is `1 : ℂ` for `j = 0`. -/
def pure (j : ℕ) : TensorChain S j :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) (f i)) j (1 : ℂ)

lemma pure_zero : pure f 0 = (1 : ℂ) :=
  rfl

lemma pure_succ (j : ℕ) : pure f (j + 1) = f j ⊗ₜ[ℂ] pure f j :=
  rfl

/-- Two steps at once: the linear map from `S (2 * i) ⊗ S (2 * i + 1)` to
`Hom (M (2 * i), M (2 * i + 2))` sending `s ⊗ s'` to `b (2 * i + 1) s' ∘ b (2 * i) s`. -/
def liftInPairs (i : ℕ) : S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] M (2 * i) →ₗ[ℂ] M (2 * (i + 1)) :=
  lift ((llcomp ℂ (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂ (b (2 * i + 1))
    (b (2 * i))).flip

/-- For bilinear maps `b i : S i → M i → M (i + 1)` and `x` in `M 0`, the linear map from
`S (j-1) ⊗ ⋯ ⊗ S 0` to `M j` that sends `f (j-1) ⊗ ⋯ ⊗ f 0` to
`(b (j-1) (f (j-1)) ∘ ⋯ ∘ b 0 (f 0)) x`. -/
def lift (x : M 0) : ∀ j : ℕ, TensorChain S j →ₗ[ℂ] M j
  | 0 => toSpanSingleton ℂ (M 0) x
  | j + 1 => TensorProduct.lift ((b j).compl₂ (lift x j))

lemma lift_zero_apply (x : M 0) (c : ℂ) : lift b x 0 c = c • x :=
  rfl

/-- On `s ⊗ z`, the lift of length `j + 1` applies the step `b j s` to the lift of `z`. -/
lemma lift_succ_tmul (x : M 0) (j : ℕ) (s : S j) (z : TensorChain S j) :
    lift b x (j + 1) (s ⊗ₜ[ℂ] z) = b j s (lift b x j z) :=
  rfl

/-- On the pure tensor `f (j-1) ⊗ ⋯ ⊗ f 0`, the map `lift b x j` takes the value
`(b (j-1) (f (j-1)) ∘ ⋯ ∘ b 0 (f 0)) x`, the composite `compUpTo` of the steps applied to `x`. -/
@[simp] lemma lift_pure (x : M 0) (j : ℕ) :
    lift b x j (pure f j) = compUpTo (fun i : ℕ ↦ b i (f i)) j x := by
  induction j with
  | zero => rw [pure_zero, lift_zero_apply, one_smul, compUpTo_zero_apply]
  | succ j ih => rw [pure_succ, lift_succ_tmul, ih, compUpTo_succ_apply]

/-- The lift is additive in the starting vector: at `x - y` it is the difference of the lifts at `x`
and at `y`. -/
lemma lift_sub (x y : M 0) (m : ℕ) (s : TensorChain S m) :
    lift b (x - y) m s = lift b x m s - lift b y m s := by
  induction m with
  | zero => exact smul_sub (show ℂ from s) x y
  | succ m ih =>
    -- Both sides are linear in `s`, so it is enough to compare them on `u ⊗ r`.
    refine LinearMap.congr_fun (g := lift b x (m + 1) - lift b y (m + 1))
      (TensorProduct.ext' (M := S m) (N := TensorChain S m) fun u r ↦ ?_) s
    change b m u (lift b (x - y) m r) = b m u (lift b x m r) - b m u (lift b y m r)
    rw [ih r, map_sub]

/-- For endomorphisms `t i` of `S i`, the endomorphism `t (j-1) ⊗ ⋯ ⊗ t 0` of
`S (j-1) ⊗ ⋯ ⊗ S 0`; the identity of `ℂ` for `j = 0`. -/
def map : (j : ℕ) → TensorChain S j →ₗ[ℂ] TensorChain S j :=
  lift (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) ∘ₗ t i) (1 : ℂ)

/-- The map `t (j-1) ⊗ ⋯ ⊗ t 0` sends the pure tensor `f (j-1) ⊗ ⋯ ⊗ f 0` to the pure tensor
with factors `t i (f i)`. -/
@[simp] lemma map_pure (j : ℕ) : map t j (pure f j) = pure (fun i : ℕ ↦ t i (f i)) j :=
  lift_pure (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) ∘ₗ t i) f (1 : ℂ) j

/-- Scaling the factor `f j` by `c j` for each `j < m` scales the pure tensor
`f (m-1) ⊗ ⋯ ⊗ f 0` by the product of the `c j`. -/
lemma pure_smul {g : ∀ j : ℕ, S j} (c : ℕ → ℂ) (m : ℕ) (hg : ∀ j : ℕ, j < m → g j = c j • f j) :
    pure g m = (∏ j ∈ range m, c j) • pure f m := by
  induction m with
  | zero => rw [prod_range_zero, one_smul, pure_zero, pure_zero]
  | succ m ih =>
    simp only [pure_succ, hg m m.lt_succ_self, ih fun j hj ↦ hg j (hj.trans m.lt_succ_self),
      prod_range_succ_comm]
    exact smul_tmul_smul (c m) (∏ j ∈ range m, c j) (f m) (pure f m)

/-- The pure tensor `g (m-1) ⊗ ⋯ ⊗ g 0` depends only on the factors of index less than `m`. -/
@[congr] lemma pure_congr {g h : ∀ j : ℕ, S j} {m : ℕ} (hgh : ∀ j : ℕ, j < m → g j = h j) :
    pure g m = pure h m := by
  simpa using pure_smul h (g := g) 1 m (by simpa using hgh)

/-- Multilinearity: the pure tensor of the finite sums `∑ a, g j a`, `j < n`, is the sum over the
tuples of indices `y` of the pure tensors of the terms `g j (y j)`. Here `F y` is any family with
`F y j = g j (y j)` for `j < n`. -/
lemma pure_sum {Y : ℕ → Type*} [∀ j : ℕ, Fintype (Y j)] (g : ∀ j : ℕ, Y j → S j) {n : ℕ}
    (F : (∀ i : Fin n, Y i) → ∀ j : ℕ, S j)
    (hF : ∀ (y : ∀ i : Fin n, Y i) (i : Fin n), F y i = g i (y i)) :
    pure (fun j : ℕ ↦ ∑ a : Y j, g j a) n = ∑ y : (∀ i : Fin n, Y i), pure (F y) n := by
  induction n with
  | zero => rw [Fintype.sum_unique, pure_zero, pure_zero]
  | succ n ih =>
    -- A tuple of length `n + 1` is a last index `a` and a tuple `z` of length `n`.
    let e : Y n × (∀ i : Fin n, Y i) ≃ ∀ i : Fin (n + 1), Y i := Fin.snocEquiv fun i ↦ Y i
    have h_last (a : Y n) (z : ∀ i : Fin n, Y i) : F (e (a, z)) n = g n a := by
      simpa [e, Fin.snocEquiv] using hF (e (a, z)) (Fin.last n)
    have h_init (a : Y n) :
        pure (fun j : ℕ ↦ ∑ a' : Y j, g j a') n = ∑ z : (∀ i : Fin n, Y i), pure (F (e (a, z))) n :=
      ih _ fun z i ↦ by simpa [e, Fin.snocEquiv] using hF (e (a, z)) i.castSucc
    rw [← e.sum_comp, Fintype.sum_prod_type, pure_succ, sum_tmul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [h_init a, tmul_sum]
    exact sum_congr rfl fun z _ ↦ by rw [pure_succ, h_last]

/-- The double step with datum `s ⊗ s'` is the step `b (2 * i) s` followed by
`b (2 * i + 1) s'`. -/
lemma liftInPairs_tmul (i : ℕ) (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ s') y = b (2 * i + 1) s' (b (2 * i) s y) :=
  rfl

/-- Let `b j : S j →ₗ M j →ₗ M (j + 1)` be bilinear steps and `f j : S j`. Composing the double
steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` gives the same value at `x` as
composing the single steps `b j (f j)` for `j < 2 * p`. -/
lemma compUpTo_liftInPairs_tmul (p : ℕ) (x : M 0) :
    compUpTo (M := fun i : ℕ ↦ M (2 * i))
        (fun i : ℕ ↦ liftInPairs b i (f (2 * i) ⊗ₜ[ℂ] f (2 * i + 1))) p x =
      compUpTo (fun j : ℕ ↦ b j (f j)) (2 * p) x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    -- The right side has `2 * (p + 1) = 2 * p + 1 + 1` steps.
    rw [compUpTo_succ_apply, ih, liftInPairs_tmul]
    rfl

/-- For data `τ i` in `S (2 * i) ⊗ S (2 * i + 1)` of `p` double steps, the tensor
`τ (p-1) ⊗ ⋯ ⊗ τ 0` regrouped into `2 * p` single factors. -/
def ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) : TensorChain S (2 * p) :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S (2 * i))
    (fun i : ℕ ↦ liftInPairs (M := fun j : ℕ ↦ TensorChain S j)
      (fun j : ℕ ↦ TensorProduct.mk ℂ (S j) (TensorChain S j)) i (τ i)) p (1 : ℂ)

/-- The chain of `2 * p` steps with the regrouped tensor `ofPairs τ p` as data is the composite of
the `p` double steps with data `τ i`. -/
lemma lift_ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (ofPairs τ p) =
      compUpTo (M := fun i : ℕ ↦ M (2 * i)) (fun i : ℕ ↦ liftInPairs b i (τ i)) p x := by
  induction p with
  | zero => exact one_smul ℂ x
  | succ p ih =>
    have h_step (s : S (2 * p) ⊗[ℂ] S (2 * p + 1)) (r : TensorChain S (2 * p)) :
        lift b x (2 * (p + 1)) (liftInPairs (M := fun j : ℕ ↦ TensorChain S j)
            (fun j : ℕ ↦ TensorProduct.mk ℂ (S j) (TensorChain S j)) p s r) =
          liftInPairs b p s (lift b x (2 * p) r) := by
      induction s with
      | tmul s s' => rfl
      | add s s' hs hs' => simp [hs, hs']
    rw [compUpTo_succ_apply, ← ih]
    exact h_step (τ p) (ofPairs τ p)

/-- Acting by `t j` on each factor of the regrouped tensor `ofPairs τ p` is acting by
`t (2 * i) ⊗ t (2 * i + 1)` on each `τ i`. -/
lemma map_ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) :
    map t (2 * p) (ofPairs τ p) =
      ofPairs (fun i : ℕ ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  let mkChain (j : ℕ) : S j →ₗ[ℂ] TensorChain S j →ₗ[ℂ] TensorChain S (j + 1) :=
    TensorProduct.mk ℂ (S j) (TensorChain S j)
  have h_pair (i : ℕ) : liftInPairs (fun j : ℕ ↦ mkChain j ∘ₗ t j) i =
      liftInPairs mkChain i ∘ₗ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) :=
    TensorProduct.ext' fun s s' ↦ rfl
  refine (lift_ofPairs (fun j : ℕ ↦ mkChain j ∘ₗ t j) τ p (1 : ℂ)).trans ?_
  simp only [h_pair, comp_apply, ofPairs, mkChain]

end New.TensorChain

end TensorChain

/-! ## Linear forms separating the points of a tensor product -/

section TensorSeparation

open LinearMap TensorProduct Module

variable {k U V W : Type*} [AddCommGroup U] [AddCommGroup V]

/-- Let `R` be a principal ideal domain, `V` a torsion-free `R`-module and `f i` linear forms on
`U` whose only common zero is `0`. An element of `U ⊗ V` killed by all the maps
`u ⊗ v ↦ f i u • v` is `0`. -/
lemma New.tensor_eq_zero_of_separating {R : Type*} {ι : Sort*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Module R U] [Module R V] [IsTorsionFree R V] {f : ι → Dual R U}
    (hf : ∀ {a : U}, (∀ i : ι, f i a = 0) → a = 0) (Z : U ⊗[R] V)
    (hZ : ∀ i : ι, lift (lsmul R V ∘ₗ f i) Z = 0) :
    Z = 0 := by
  -- `Z` comes from `U ⊗ S` for a finitely generated `S ≤ V`, which is free; write
  -- `Z = ∑ j, c j ⊗ e j` in a basis `e` of `S`. Applying `u ⊗ v ↦ f i u • v` gives a relation among
  -- the `e j`, so every `f i (c j)` vanishes, hence every `c j` does.
  obtain ⟨S, hS, Z', rfl⟩ :
      ∃ S : Submodule R V, Module.Finite R S ∧ ∃ Z' : U ⊗[R] S, lTensor U S.subtype Z' = Z := by
    simpa using exists_finite_submodule_right_of_setFinite {Z}
  let e : Basis (Fin (finrank R S)) R S := finBasis R S
  obtain ⟨c, rfl⟩ := Z'.eq_repr_basis_right e
  have h_relation (i : ι) : ∑ j : Fin (finrank R S), f i (c j) • e j = 0 := by
    simpa [c.sum_fintype, Subtype.ext_iff] using hZ i
  have hc : c = 0 := Finsupp.ext fun j ↦
    hf fun i ↦ Fintype.linearIndependent_iff.1 e.linearIndependent _ (h_relation i) j
  simp [hc]

end TensorSeparation

end

end GrhPort4

-- Lib.PadicHodge.Limit.TraceLimit
section GrhPort5

/-!
# Hodge–Tate jumps with bounded denominators and local conditions at limits of traces

The multiplicities of Hodge–Tate jumps can be read from traces with uniformly bounded denominators,
which lets jumps pass to `p`-adic limits of representations. These bounded denominators are used to
prove `New.GaloisRep.local_clauses_of_trace_limit`.

## Overview of this theory

One period ring `B = New.Period.Bmax` defines crystalline and potentially crystalline
representations `T` of a group `Γ` mapping to `G_p = Gal(ℚ̄_p/ℚ_p)`, such as `G_K` with `K/ℚ_p`
finite. This ring is Colmez's `B_max`, not Fontaine's `B_cris`, and their comparison is not
formalised. `B` also gives a linear Frobenius and the crystalline cocycles `Z_f(T)`. The Hodge–Tate
jumps of `T` form a multiset of integers, defined via `ℂ_p ⊗ T`.

* `New.Period.ax_mem_closure_fixedField`, `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: for a
  subgroup `J` of `G_p`, `ℂ_p^J` lies in the closure of `ℚ̄_p^J`. An element of `ℂ_p(i)`, `i ≠ 0`,
  fixed by an open subgroup is `0`.
* `New.Period.IsAdmissible.of_jointly_injective`: being crystalline, or potentially crystalline,
  passes to subrepresentations of finite direct sums.
* `New.Period.crysCocycles.finrank_eq`: let `T` be a potentially crystalline `ℤ_p`-lattice with
  jumps `J`. Then `Z_f(T)` is finitely generated of rank `rk T + n · #(negative jumps)`, where `n`
  is the index of the image of `Γ` in `G_p`.
* `New.GaloisRep.local_clauses_of_trace_limit`: let `r` be a continuous Galois representation with
  non-degenerate trace form. Let its trace be a uniform limit of linear combinations of traces of
  continuous representations unramified or crystalline at a place `A`. Require finitely many
  approximations, or the same jumps for all terms. Then `r` is unramified or crystalline at `A`. Its
  jumps follow if their multiplicities are compatible with the limit. A polynomial killing an
  element `s` at `A` passes to `r`, given bounded degrees and convergence weighted by each
  coefficient.

The development proves only the parts of the standard theory that it uses: of the Ax–Sen–Tate
theorem only Ax's weaker form, and of Tate's theorem only the statement on `H⁰`. The notions below
take the place of Fontaine's admissible representations, of the Weil–Deligne representation and of
the Bloch–Kato rank formula. For local–global compatibility of automorphic Galois representations,
only the passage to limits is proved, with `r` given. Crystalline means that the invariants span
`B ⊗ T`.

In place of the Weil–Deligne representation stands `New.Period.linearFrob`. For `s ∈ Γ` and `m ∈ ℕ`,
it is a chosen `B`-linear endomorphism of `B ⊗ T`. It agrees with `φ^m s ⊗ s` on `D_pcris(T)` when
one exists, where `φ` is the Frobenius of `B`. In place of `H¹_f` stands the rank of `Z_f(T)`.

Organisation of `Lib.PadicHodge`. (1) `PeriodRings`: Ax's theorem, `A_inf`, Fontaine's map `θ`,
`B`, the period `t` of `ℤ_p(1)`, `B_dR`. (2) `TateSen`: Tate's theorem, invariants of `B_dR`.
(3) `Crystalline`: `Basic` (definitions, twists), `HodgeTateJumps`, `Regularity` (regularity of
`B`, using `Kisin`). (4) `BlochKato`: the rank, by the fundamental exact sequence; duality is in
`Lib.ClassField.LocalDuality.CrystallineDuality`. (5) `Limit`: the trace-limit theorem.

## Main definitions and results

* `New.Period.exists_uniform_trace_sum_eq_jump`: the multiplicity of one jump is `t` times a sum of
  traces with coefficients of norm at most `1`, where `t` is the same for every crystalline lattice
  with jumps in `[0, n]` and depends only on `Γ`, `n` and the jump.

Notions from other files:
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e` and each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate jumps of `r` at `g`, with multiplicity, are `J` at the embedding
  `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: the form of `PolyKillsAt` above ℓ. For a Weil pair (s, k), with s acting
  on residues as x ↦ x^(1/ℓ^k), it says that the representation T is potentially crystalline. It
  also says that P kills the operator β = `linearFrob` on `Bmax ℓ` ⊗ T, which acts as φ^k s on the
  elements fixed by all g near 1.
* `New.Period.IsPotentiallyCrystalline`: the elements of B⊗T fixed by all g with j(g) near 1 span
  B⊗T over B.

## Relation to the literature

Known result: Limits of crystalline representations with bounded weights are crystalline. Here the
hypothesis is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is
Liu's theorem applied to the image of the group ring. The file also proves limit formulas for the
multiplicities of jumps and for killing polynomials. Source: T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004) 1473–1498; for the passage from traces to
the image of the group ring, P. Wake, C. Wang-Erickson, Deformation conditions for
pseudorepresentations, Forum Math. Sigma 7 (2019).
-/

/-!
## Bounded denominators of Hodge–Tate projectors for jumps in [0, n]

Here the instance `𝒥 : OverGp Γ p` gives a map from `Γ` to the absolute Galois group of `ℚ_p`.
`New.Period.IsCrystallineUpTo n ρ` says that `ρ` is crystalline with all jumps in `[0, n]`.
`New.Period.jump` is the multiplicity of a jump.
-/

section HodgeTateProjectors

open Module Matrix IsScalarTower RingHom Function Algebra Submodule.Quotient New.Period.BdRPlus
  algebraMap

/-- Bounded denominators in `BdRPlus`. Let `R` be a coefficient ring (the integers of a finite
Galois extension of `ℚ_p` in `ℚ̄_p`) and let `e ∈ Amax` be nonzero in `BdR`. Then some
`κ ∈ BdRPlus` with `θ κ ≠ 0`, where `θ = thetaBdR : BdRPlus → ℂ_p`, has `‖θ (κ * z)‖ ≤ 1` for
every `z` such that `e • z` is the image of some `y` under the map `Amax ⊗ R → BdRPlus`. -/
lemma New.Period.exists_norm_thetaBdR_mul_le {p : ℕ} [ThePrime p] (R : CoeffRing p) {e : Amax}
    (he_ne_zero : algebraMap Amax BdR e ≠ 0) :
    ∃ κ : BdRPlus,
      thetaBdR κ ≠ 0 ∧
      ∀ {z : BdRPlus} {y : TensorProduct ℤ_[p] Amax R},
        (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus y = e • z →
          ‖thetaBdR (κ * z)‖ ≤ 1 := by
  -- Write `e = ξ ^ m * δ` with `δ` a unit of `BdRPlus` and `ξ = xi`.
  obtain ⟨m, δ, hδ⟩ : ∃ m : ℕ, Associated ((xi : BdRPlus) ^ m) (algebraMap Amax BdRPlus e) :=
    exists_associated_xi_pow
      (ne_zero_of_map ((algebraMap_apply Amax BdRPlus BdR e).symm.trans_ne he_ne_zero))
  set O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus :=
    (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus
  -- `N` is `A + ξ ^ (m + 1) B`, for `A` the image of `Amax` in `B = BdRPlus`.
  let N : Submodule Amax BdRPlus :=
    (((toAlgHom Amax BPlus BdRPlus).toLinearMap ∘ₗ Algebra.linearMap Amax BPlus).coprod
      (.mulLeft Amax (xi ^ (m + 1) • 1))).range
  -- A power of `p` moves each `O y` into `N`; by finite generation one power `p ^ c` serves all.
  obtain ⟨c, hc⟩ :
      IsNilpotent (p : End Amax (TensorProduct ℤ_[p] Amax R ⧸ N.comap O.toLinearMap)) := by
    refine End.isNilpotent_iff_of_finite.mpr (Quot.ind fun y ↦ ?_)
    obtain ⟨l, a, v, h⟩ := exists_Ainf_approx (O y) (m + 1)
    exact ⟨l, mod_cast (mk_eq_zero _).mpr ⟨(a, v), by simp [← h, smul_def, ← algebraMap_apply]⟩⟩
  have hκ : thetaBdR ((p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c)) ≠ 0 := by
    simp [← isUnit_iff, NeZero.ne]
  refine ⟨(p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c), hκ, fun {z y} h ↦ ?_⟩
  -- So `p ^ c * e * z = a + ξ ^ (m + 1) * v`, and `ξ ^ m` divides `a` since `e = ξ ^ m * δ`.
  -- `p ^ c` kills the class of `y` modulo the preimage of `N`.
  have h_pow_y : ((p ^ c : ℕ) : End Amax (_ ⧸ N.comap O.toLinearMap)) ⟦y⟧ = 0 := by
    rw [p.cast_pow c, hc, LinearMap.zero_apply]
  obtain ⟨a, v, ha⟩ : ∃ (a : Amax) (v : BdRPlus),
      ((a : BPlus) : BdRPlus) = (xi : BdRPlus) ^ m * (δ * (p ^ c * z) - xi * v) := by
    simpa [N, h, smul_def, ← hδ, pow_succ, mul_assoc, mul_left_comm (_ ^ c), ← mul_sub,
      ← eq_sub_iff_add_eq] using (mk_eq_zero _).mp h_pow_y
  obtain ⟨a', ha'⟩ : (xi : BPlus) ^ m ∣ (a : BPlus) := xi_pow_dvd_iff.mp ⟨_, ha⟩
  -- The quotient `a'` lies in `BPlus`, and `p ^ (2 * m) * a'` comes from some `a'' ∈ Amax`, because
  -- `ξ` divides `mu` (`amaxImage.p_pow_mul_mem_of_dvd_mu`).
  obtain ⟨a'', ha''⟩ : p ^ (2 * m) * a' ∈ amaxImage :=
    amaxImage.p_pow_mul_mem_of_dvd_mu ⟨_, xi_mul_tau.symm⟩ ⟨a, by simpa [smul_def]⟩
  -- Cancel `ξ ^ m` and apply `θ`, which kills `ξ`: the element in question is `θ a''`.
  have h_theta : thetaBdR ((p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c) * z) =
      (thetaAmax a'' : ℂ_[p]) := by
    clear he_ne_zero hc hκ
    simp_all [← thetaBPlus_algebraMap_Amax, ← thetaBdR_algebraMap_BPlus, ← algebraMap_apply,
      prime_xi.ne_zero, mul_assoc]
  rw [h_theta, ← mem_valRingCp]
  exact (thetaAmax a'').prop

/-- The diagonal matrix with entry `1` at the indices `i` with `k i = w` and `0` elsewhere: the
projector onto the coordinates of Hodge–Tate weight `w`. -/
private def New.Period.jumpProjector {α A : Type*} [DecidableEq α] [Ring A] (w : ℤ) (k : α → ℤ) :
    Matrix α α A :=
  diagonal fun i ↦ if w = k i then 1 else 0
/-- Trace formula for the multiplicity of a jump. Let `W · diag (t ^ k)` be a Hodge frame of `T`,
basis `ε` (`IsHodgeFrame` for `⊤`: fixed by the twisted action of `Γ`, `W` a unit over `BdRPlus`),
and `z = W · P · W⁻¹ · x`, where `P = jumpProjector w k` keeps the coordinates of weight `w`. For
`r` potentially crystalline and `ℤ_p`-linear `u` with `u (g y) = r g * u y`, `u x = 1`, the sum over
`s` of `thetaBdR (z s) * γ (trace (u (ε s)))` is the multiplicity of the jump `w` of `r` at `γ`. -/
private lemma New.Period.sum_thetaBdR_mul_trace_eq_jump_of_isHodgeFrame {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [OverGp Γ p] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι]
    [DecidableEq ι] (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} (x : T) (w : ℤ)
    {U : Matrix ι ι BdR} {Y : SpecialLinearGroup ι (PadicAlgCl p)} {W : (Matrix ι ι BdRPlus)ˣ}
    {k : ι → ℤ} (hF : IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε) U Y W k)
    {z : ι → BdRPlus} (hz : z = ↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x)
    (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
    (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p))
    (hu : ∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) (hx : u x = 1)
    (h_pcr : IsPotentiallyCrystalline (matrixRep r.rep)) :
    ∑ s : ι, thetaBdR (z s) * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by
  -- Hodge–Tate bases: `b` from a frame `P` of `r`, and `β` from the rows of `(θ W)⁻¹` for `T`.
  -- The matrix `F y = P⁻¹ (γ (u y))` satisfies `∑ s, θ (z s) • F (ε s) = jumpProjector w k₁ * F x`,
  -- a projector onto the jump `w` of `r`; taking traces gives the multiplicity.
  have : Module.Finite ℤ_[p] T := Finite.of_basis ε
  obtain ⟨P, k₁, -, h_jumps, b, hb, hbP⟩ :=
    h_pcr.exists_isHodgeTateFrame (Pi.basisFun (PadicAlgCl p) r.Index) γ
  -- `β l` has weight `k l`, and its values on `ε` are the row `l` of `(θ W)⁻¹`.
  obtain ⟨β, hβ, hβW⟩ := (hasJumps_of_rows (ρ := ρ) (γ := ofId ℤ_[p] ℂ_[p]) ε
    (W.map thetaBdR.toRingHom.mapMatrix.toMonoidHom)⁻¹ k
    -- (`by exact` waits for the expected type; elaborated at once this times out)
    (by exact .of_forall fun g ↦ inv_mul_apply_of_isHodgeTateFrame
          (isHodgeTateFrame_of_hodgeMatrix (hF.eventually_mul_smul_eq g)))).right
  let F (y : T) : Matrix r.Index r.Index ℂ_[p] :=
    (↑P⁻¹ : Matrix r.Index r.Index ℂ_[p]) * (u y).map γ
  suffices h_proj : ∑ s, thetaBdR (z s) • F (ε s) = jumpProjector w k₁ * F x by
    -- Multiply by `P` and take traces; `u x = 1` leaves the trace of the projector.
    have h_trace : ((P : Matrix r.Index r.Index ℂ_[p]) * ∑ s, thetaBdR (z s) • F (ε s)).trace =
        ((P : Matrix r.Index r.Index ℂ_[p]) * (jumpProjector w k₁ * F x)).trace := by
      rw [h_proj]
    simpa [F, Finset.mul_sum, mul_assoc, Matrix.trace_mul_comm (P : Matrix r.Index r.Index ℂ_[p]),
      jumpProjector, hx, h_jumps w, Multiset.count_map, AddMonoidHom.map_trace, ← Finset.filter_val,
      Finset.card_val] using h_trace
  ext i c
  -- The entry `(i, c)` of `F` is a map `φ` of weight `k₁ i` on `T`, hence a combination of the
  -- `β l` with `k l = k₁ i` with algebraic coefficients (`hodgeTateMaps.mem_span_same_weight`).
  have h_entry (y : T) : F y i c = b i (u y *ᵥ Pi.single c 1) := by
    -- `hbP` is stated with `↑(P⁻¹)` while the goal gets `(↑P)⁻¹`; `coe_inv` bridges them, and the
    -- variant `hbP'` is stated in the shape the goal actually reaches.
    have hbP' (i' l : r.Index) : (b i') (Pi.single l 1) =
        ((P : Matrix r.Index r.Index ℂ_[p]))⁻¹ i' l := by
      rw [← Matrix.GeneralLinearGroup.coe_inv P]
      simpa using hbP i' l
    simp [pi_eq_sum_univ' (col _ c), F, ← hbP', Matrix.mul_apply, mul_comm]
  -- `φ` pulls `b i` back along the equivariant map `y ↦ u y *ᵥ Pi.single c 1`.
  let φ : hodgeTateMaps ρ (ofId ℤ_[p] ℂ_[p]) (k₁ i) :=
    hodgeTateMaps.pull (φ := algebraMap ℤ_[p] (PadicAlgCl p)) ⟨applyVec u (Pi.single c 1), by simp⟩
      (by simp [hu, -mulVec_single]) ⟨b i, hb i⟩
  -- The coordinates of `W⁻¹ z` are those of `W⁻¹ x` of weight `w`.
  have h_coord : (↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ z =
      jumpProjector w k *ᵥ (↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ (↑) ∘ ε.repr x :=
    (congrArg _ hz).trans (inv_smul_smul W _)
  -- Both sides of the claim are linear in the map, so it passes from these `β l` to their span.
  have h_span (ψ : T →ₛₗ[(ofId ℤ_[p] ℂ_[p] : ℤ_[p] →+* ℂ_[p])] ℂ_[p])
      (hψ : ψ ∈ Submodule.span (PadicAlgCl p) (β '' {l | k l = k₁ i})) :
      ∑ s, thetaBdR (z s) * ψ (ε s) = (if w = k₁ i then 1 else 0) * ψ x := by
    induction hψ using Submodule.span_induction with
    | mem _ h =>
      -- For `β l` the claim is `θ` of coordinate `l` of `h_coord`.
      obtain ⟨l, hl : k l = k₁ i, rfl⟩ := h
      have h_coord_l : thetaBdR (((↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ z) l) =
          thetaBdR ((jumpProjector w k *ᵥ (↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ (↑) ∘ ε.repr x) l) := by
        rw [h_coord]
      rw [← ε.sum_repr x, map_sum]
      simpa [-toRingHom_ofId, hβW, hl, jumpProjector, mulVec, dotProduct, smul_def, diagonal,
        apply_ite, ite_apply, mul_comm] using h_coord_l
    | zero => simp only [LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]
    | add ψ₁ ψ₂ _ _ h₁ h₂ =>
      simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂]
    | smul a ψ' _ h =>
      simp only [LinearMap.smul_apply, mul_smul_comm, ← Finset.smul_sum, h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, h_entry, smul_eq_mul, diagonal_mul, jumpProjector]
  exact h_span φ (hodgeTateMaps.mem_span_same_weight hβ φ.prop (β.mem_span _))

/-- Integrality of the projection onto one jump. Let `U * Y = W · diag (t ^ k)` be a Hodge frame
(`IsHodgeFrame`) with `det Y = 1` and `U * U' = e • 1`, and let `y` over `Amax ⊗ R` map to `Y`
under `O`. Then `e` times the projection `W · P · W⁻¹ · x` onto the coordinates of weight `w`
(`P = jumpProjector w k`) is the image under `O` of `M x`, with `M = U · y · P · adj y · U'`. -/
private lemma New.Period.map_mulVec_apply_eq_smul_of_isHodgeFrame {p : ℕ} [ThePrime p] {Γ : Type}
    [Group Γ] [OverGp Γ p] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι]
    [DecidableEq ι] (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} (x : T) (w : ℤ)
    {R : CoeffRing p} (O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus) {e : Amax}
    {U U' : Matrix ι ι Amax} (hUU' : U * U' = e • 1) {Y : Matrix ι ι (PadicAlgCl p)}
    (hY_det : Y.det = 1) {W : (Matrix ι ι BdRPlus)ˣ} {k : ι → ℤ}
    (hF : IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε)
      ((algebraMap Amax BdR).mapMatrix U) ⟨Y, hY_det⟩ W k)
    {y : Matrix ι ι (TensorProduct ℤ_[p] Amax R)}
    (hy : O.mapMatrix y = (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y) (s : ι) :
    O (((U.map (↑) * y * jumpProjector w k * y.adjugate * U'.map (↑)) *ᵥ (↑) ∘ ε.repr x) s) =
      e • (↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x) s := by
  set M : Matrix ι ι (TensorProduct ℤ_[p] Amax R) :=
    U.map (↑) * y * jumpProjector w k * y.adjugate * U'.map (↑)
  -- Diagonal matrices commute, so `U * Y` conjugates the projector as `W` does.
  have h_conj : SemiconjBy (U.map (↑) * (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y)
      ((jumpProjector w k).map O)
      ((W : Matrix ι ι BdRPlus) * jumpProjector w k * (↑W⁻¹ : Matrix ι ι BdRPlus)) := by
    refine map_injective (IsFractionRing.injective _ BdR) ?_
    -- The frame equation `U * Y = W * diag (t ^ k)`, written with the maps that appear below.
    have hUY : U.map (algebraMap BdRPlus BdR ∘ ((↑) : Amax → BdRPlus)) *
        Y.map (algebraMap BdRPlus BdR ∘ algebraMap (PadicAlgCl p) BdRPlus) = hodgeMatrix W k :=
      hF.mul_map_eq
    -- `simp` distributes the map over the products, which leaves `U * Y` in the form of `hUY`.
    simp
    rw [hUY, hodgeMatrix, ← mul_assoc]
    simp [jumpProjector, mul_assoc]
  -- `O` commutes with the product `M *ᵥ x`.
  rw [show O _ = (O.mapMatrix M *ᵥ O ∘ (↑) ∘ ε.repr x) s from O.toRingHom.map_mulVec M _ s]
  -- Hence `O M = e • W P W⁻¹`, because `Y.det = 1` and `U * U' = e • 1`. The flags
  -- `-mapMatrix_apply` and `-TensorProduct.algebraMap_apply` keep `O.mapMatrix` and `algebraMap`
  -- folded so that `hy` and `h_conj` apply; without them `simp` unfolds both first.
  simp [↓map_mul, O.map_adjugate, comp_def, ← map_det, hy, hY_det, hUU', M, h_conj.eq,
    mul_assoc, mul_adjugate, -mapMatrix_apply, ← U.map_mul, map_smul',
    -TensorProduct.algebraMap_apply, smul_mulVec]
/-- Hodge–Tate projectors of lattices with jumps in `[0, n]` have bounded denominators (`𝒥` maps `Γ`
to `Gp p` with open image). Some `t ∈ ℂ_p`, depending on `Γ`, `n`, `w` only, serves each crystalline
`T` with jumps in `[0, n]`, basis `ε`, `x ∈ T`. Some `z` has (a) `‖z s‖ ≤ 1` and (b) for potentially
crystalline `r` and `ℤ_p`-linear `u` with `u (g y) = r g * u y`, `u x = 1`,
`t * ∑ s, z s * γ (trace (u (ε s)))` is the multiplicity of the jump `w` of `r` at `γ`. -/
lemma New.Period.exists_uniform_trace_sum_eq_jump {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ]
    [𝒥 : OverGp Γ p] (n : ℕ) (w : ℤ) :
    ∃ t : ℂ_[p],
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (ε : Basis ι ℤ_[p] T)
        {ρ : Representation ℤ_[p] Γ T} (x : T),
      IsCrystallineUpTo (R := ℤ_[p]) n ρ →
      ∃ z : ι → ℂ_[p],
        (∀ s : ι, ‖z s‖ ≤ 1) ∧
        ∀ (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
          (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p)),
          (∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) →
          u x = 1 →
          IsPotentiallyCrystalline (matrixRep r.rep) →
          t * ∑ s : ι, z s * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by
  classical
  -- In a Hodge frame `W` of `T` take the projector `W * jumpProjector w k * W⁻¹` onto the jump
  -- `w`. The vector `z` it makes of `x` has denominators bounded by one `κ`, and `u` takes `θ z`
  -- to the projector onto the jump `w` of `r`, whose trace is the multiplicity.
  -- `e` is a uniform denominator: every such `T` has a period matrix `U` over `Amax`, with
  -- invariant columns, and `U'` with `U * U' = e • 1`.
  obtain ⟨e, he_unit, h_unif⟩ := Lift.uniform_period_bound Γ n
  -- `R` contains the integers of `localFieldOf Γ`, a finite extension of `ℚ_p`.
  obtain ⟨R, hR⟩ : ∃ R : CoeffRing p,
      ∀ x ∈ localFieldOf Γ, ‖x‖ ≤ 1 → x ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)) := by
    obtain ⟨s, hs⟩ := (localFieldOf Γ).essFiniteType_iff.mp inferInstance
    rw [← hs]
    exact CoeffRing.exists_mem_of_mem_adjoin s
  have he_ne_zero : algebraMap Amax BdR e ≠ 0 :=
    (algebraMap_apply _ Bmax BdR e).trans_ne (he_unit.map _).ne_zero
  -- `O` is the map `Amax ⊗ R → BdRPlus`; `κ` bounds the denominators of preimages under `O`.
  set O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus :=
    (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus
  obtain ⟨κ, hκ, h_bound⟩ := exists_norm_thetaBdR_mul_le R he_ne_zero
  refine ⟨(thetaBdR κ)⁻¹, fun {T ι} _ _ _ ε ρ x h_crys ↦ ?_⟩
  obtain ⟨U, U', hUU', hU⟩ := (h_unif ε h_crys).right
  -- The invariant matrix `U` becomes a Hodge frame: `U * Y = hodgeMatrix W k = W * diag (t ^ k)`,
  -- with `W` invertible over `BdRPlus` and `Y` algebraic, fixed, integral, of determinant `1`.
  have hU_unit : IsUnit ((algebraMap Amax BdR).mapMatrix U) :=
    isUnit_of_mul_isUnit_left (y := (algebraMap Amax BdR).mapMatrix U')
      (by simp [← Matrix.map_mul, hUU', smul_eq_diagonal_mul, he_ne_zero, Pi.isUnit_iff])
  -- `U` is invariant over `BdR` too, being invariant over `Amax` (`hU`).
  obtain ⟨⟨Y, hY_det⟩, W, k, hF⟩ := exists_isHodgeFrame Γ le_top hU_unit fun g ↦ by
    simpa [comp_def, ← algebraMap_apply] using congrArg (algebraMap Amax BdR).mapMatrix (hU g)
  obtain ⟨W, rfl⟩ := hF.isUnit
  -- `Y` is fixed and integral, so its entries lie in `R`.
  have hY_mem (i l : ι) : Y i l ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)) :=
    hR _ (by simpa using fun g ↦ congrFun₂ (hF.eventually_map_eq g) i l) (hF.norm_le_one i l)
  obtain ⟨y, hy⟩ : ∃ y : Matrix ι ι (TensorProduct ℤ_[p] Amax R),
      O.mapMatrix y = (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y :=
    ⟨of fun i l ↦ 1 ⊗ₜ ⟨Y i l, hY_mem i l⟩, by ext; simp [O]⟩
  -- `jumpProjector w k` keeps the coordinates of weight `w`; `z` is the projection of `x`.
  let z : ι → BdRPlus := ↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x
  refine ⟨fun s ↦ thetaBdR (κ * z s), fun s ↦ ?_, fun γ r u hu hx h_pcr ↦ ?_⟩
  · -- (a) `e • z s` is the image under `O` of an element of `Amax ⊗ R`, so `κ` bounds it.
    exact h_bound (map_mulVec_apply_eq_smul_of_isHodgeFrame ε x w O hUU' hY_det hF hy s)
  · -- (b) Cancel `κ`; the remaining sum is the multiplicity.
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, inv_mul_cancel_left₀ hκ]
    exact sum_thetaBdR_mul_trace_eq_jump_of_isHodgeFrame ε x w hF rfl γ r u hu hx h_pcr

end HodgeTateProjectors

/-!
## Goodness, jumps and killing polynomials at limits of traces

The conditions are `New.GaloisRep.IsGoodAt` (unramified off ℓ, crystalline above ℓ),
`New.GaloisRep.JumpsRelAt` (a relation on the multiplicities of the Hodge–Tate jumps) and
`New.GaloisRep.PolyKillsAt` (a polynomial kills a given element). Off ℓ these are linear relations
in the group ring, which pass to the limit because the trace form is non-degenerate
(`New.IsTraceNondeg`). Above ℓ one first bounds all jumps, so that the periods have bounded
denominators, and then reduces to such relations.
-/

section LocalLimit

open Matrix Polynomial MonoidAlgebra Finset Module Metric IsUltrametricDist Submodule Set New.Period
  hodgeTateMaps TensorProduct Function LinearMap Amax Filter

/-- If the combinations of the traces of the `ρ η x` with coefficients `a η x` tend uniformly on `G`
to `b` times the trace of `r`, they do so uniformly on the group ring `ℤ_ℓ[G]`: for each `ε > 0`,
eventually along `F` the error is at most `ε` at every `y`. Representations act on the group ring
by `groupRingHom`, their linear extension; `⟨r⟩` is `r` as a `PadicRep`. -/
lemma New.GaloisRep.eventually_trace_sub_sum_mem_closedBall {ℓ : ℕ} [ThePrime ℓ] {G m I : Type}
    [Group G] [Fintype m] [DecidableEq m] {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type}
    [∀ η : I, Fintype (ι η)] {F : Filter I} {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep G ℓ} {b : PadicAlgCl ℓ}
    (h_conv : TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, a η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b * (r g).val.trace) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][G],
      b * (groupRingHom ⟨r⟩ y).trace - ∑ x : ι η, a η x * (groupRingHom (ρ η x) y).trace ∈
        closedBall 0 ε := by
  -- The coefficients of y have norm at most 1, and the norm is ultrametric. (`using!`: the
  -- coefficients act through their coercion to `ℚ̄_ℓ`, which plain `using` does not match.)
  filter_upwards [tendstoUniformly_iff.mp h_conv ε hε] with η hη y
  simpa [lift_apply, Finsupp.sum, mul_sum, univ.sum_comm, smul_sub, smul_sum] using!
    norm_sum_le_of_forall_le_of_nonneg hε.le fun g _ ↦ (norm_smul ..).trans_le
      ((mul_le_of_le_one_left (by simp) (y.coeff g).prop).trans
        (mem_ball_iff_norm.mp (Metric.mem_ball.mpr (hη g))).le)

/-- Linear relations pass to the limit. Let `r` have non-degenerate trace form, `F` be a proper
filter, `S` a finite set of indices `l`, and let the traces of the `ρ η x` weighted by `a * c l`
tend uniformly to `b l` times the trace of `r`. If the group ring elements `y θ l` satisfy the
relation with coefficients `c l θ x` in each `ρ θ x`, and their combination with coefficients `b l`
has a value `M` in `r` that does not depend on `θ`, then `M = 0`. -/
lemma New.GaloisRep.matrix_eq_zero_of_relation_of_limit {ℓ : ℕ} [ThePrime ℓ] {G m I : Type}
    [Group G] [Fintype m] [DecidableEq m] {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type}
    [∀ η : I, Fintype (ι η)] (F : Filter I) [NeBot F] (hr_nondeg : IsTraceNondeg r)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep G ℓ) (S : Finset ℕ)
    {b : ℕ → PadicAlgCl ℓ} {c : ℕ → (η : I) → ι η → PadicAlgCl ℓ}
    (h_conv : ∀ l : ℕ, TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, (a * c l) η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][G])
    (hy_rel : ∀ (θ : I) (x : ι θ), ∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I, (∑ l ∈ S, b l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 := by
  obtain ⟨t₀⟩ : Nonempty I := F.nonempty_of_neBot
  refine hr_nondeg _ ?_ fun g ↦ ?_
  · simp (maxDischargeDepth := 9) [← hM_eq t₀, lift_apply, Finsupp.sum, sum_mem, smul_of_tower_mem,
      mem_span_of_mem]
  -- The trace of M r g is a sum of errors that tend to 0.
  let err (θ : I) (l : ℕ) : PadicAlgCl ℓ := b l * (groupRingHom ⟨r⟩ (y θ l * .single g 1)).trace -
    ∑ x, (a * c l) θ x * (groupRingHom (ρ θ x) (y θ l * .single g 1)).trace
  have h_lim : Tendsto (fun θ ↦ ∑ l ∈ S, err θ l) F (nhds (∑ l ∈ S, 0)) :=
    tendsto_finsetSum S fun l _ ↦ nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε ↦
      (eventually_trace_sub_sum_mem_closedBall (h_conv l) hε).mono fun θ h ↦ h _
  have h_const (θ : I) : ∑ l ∈ S, err θ l = (M * r g).trace := by
    -- Each `ρ θ x` satisfies the relation, so the sum of its error terms vanishes.
    have h_rel : ∑ x : ι θ, a θ x *
        ((∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l)) * ((ρ θ x).rep g).val).trace = 0 := by
      simp [hy_rel]
    simpa [err, ← hM_eq θ, sum_mul, mul_sum, mul_assoc, S.sum_comm] using h_rel
  exact (tendsto_const_nhds_iff.mp (h_lim.congr h_const)).trans sum_const_zero

/-- Let the maps `x ↦ u o x *ᵥ v` intertwine a lattice `lat` with potentially crystalline `σ o`,
let `(toGp s, k)` be a Weil pair (`s` acts on residues as `x ↦ x ^ (1 / ℓ ^ k)`), and let `y` lie in
the `Amax`-span of the invariant periods of `lat` (elements of `Amax ⊗ T` fixed by `Γ`). Then one
`y' ∈ Amax ⊗ T` represents `linearFrob` of `s` on the image of `y` in every `σ o`; here
`periodTensorMap Amax Bmax f` is the map `a ⊗ x ↦ a ⊗ f x` into `Bmax ⊗ _`. -/
lemma New.GaloisRep.exists_periodTensorMap_eq_linearFrob {ℓ : ℕ} [ThePrime ℓ] {Γ T κ : Type}
    [Group Γ] [OverGp Γ ℓ] [AddCommGroup T] [Module ℤ_[ℓ] T] {n : κ → Type} [∀ o : κ, Fintype (n o)]
    {lat : Representation ℤ_[ℓ] Γ T}
    {σ : (o : κ) → Representation (PadicAlgCl ℓ) Γ (n o → PadicAlgCl ℓ)}
    (hσ : ∀ o : κ, IsPotentiallyCrystalline (σ o))
    {u : (o : κ) → T →ₗ[ℤ_[ℓ]] Matrix (n o) (n o) (PadicAlgCl ℓ)}
    (h_equiv : ∀ (o : κ) (v : n o → PadicAlgCl ℓ) (g : Γ) (x : T),
      applyVec (u o) v (lat g x) = σ o g (applyVec (u o) v x))
    {s : Γ} {k : ℕ} (hs : IsWeilPair (toGp s) k) {y : Amax ⊗[ℤ_[ℓ]] T}
    (hy : y ∈ span Amax (fixedPeriods lat Amax ⊤)) :
    ∃ y' : Amax ⊗[ℤ_[ℓ]] T, ∀ (o : κ) (v : n o → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax (applyVec (u o) v) y' =
        linearFrob (σ o) s k (periodTensorMap Amax Bmax (applyVec (u o) v) y) := by
  -- On invariant elements `linearFrob` acts by φ ^ k s on periods and by s on `T`, which keeps
  -- `Amax ⊗ T`; extend by linearity.
  induction hy using span_induction with
  | mem y hy =>
    exact ⟨_, fun o v ↦ .symm <| (linearFrob_apply (hσ o) hs
      (fixedPeriods.periodTensorMap_mem (.of_forall (h_equiv o v))
        ((nearOne _).univ_mem' hy))).trans
      (tensorAction_periodTensorMap (h_equiv o v _) ..)⟩
  | zero => exact ⟨0, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨⟨y₁', h₁'⟩, ⟨y₂', h₂'⟩⟩ := And.intro h₁ h₂
    exact ⟨y₁' + y₂', fun o v ↦ by simp [h₁', h₂']⟩
  | smul t y₀ _ h =>
    obtain ⟨y₀', h'⟩ := h
    exact ⟨t • y₀', fun o v ↦ by simp [h', map_smul_of_tower]⟩

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m I : Type} [Field E] [EmbeddedNumberField E] [Fintype m]
  [DecidableEq m] {ι : I → Type} [∀ η : I, Fintype (ι η)]

section Chart

/-- The map `g ↦ χ(g) ^ (-d) · [g]` from the decomposition group at `A` to the group ring, where `χ`
is the cyclotomic character. A representation read along it is its Tate twist by `χ ^ (-d)`. -/
noncomputable def tateTwistHom (A : ClosurePlace) [PadicPlaceEmbedding E A ℓ] (d : ℕ) :
    decompGroup Gal(Ω/E) A →* ℤ_[ℓ][Gal(Ω/E)] :=
  singleHom.comp (((Units.coeHom ℤ_[ℓ]).comp (χ⁻¹ ^ d)).prod (decompGroup Gal(Ω/E) A).subtype)

variable {A : ClosurePlace} [PadicPlaceEmbedding E A ℓ]

/-- Read along `tateTwistHom A d`, an element `g` acts as `χ(g) ^ (-d)` times its action in `σ`. -/
lemma viaGroupRing_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ} (g : decompGroup Gal(Ω/E) A)
    (x : σ.Index → PadicAlgCl ℓ) :
    viaGroupRing (tateTwistHom A d) σ g x = (χ g ^ (-d : ℤ)).val • decompRep σ.rep A g x := by
  simp [tateTwistHom]

/-- A continuous representation `σ` has finitely many Hodge–Tate jumps at `A`: the integers `k`
of nonzero multiplicity at some `γ : ℚ̄_ℓ → ℂ_ℓ`, for the restriction of `σ` to the decomposition
group at `A`, form a finite set. -/
lemma finite_setOf_jump_ne_zero {σ : PadicRep Gal(Ω/E) ℓ} (hσ : Continuous σ.rep) :
    {k : ℤ | ∃ γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ], jump (decompRep σ.rep A) γ k ≠ 0}.Finite := by
  -- The image `L` of the group ring is a lattice, so its jumps are bounded. A jump of `σ` is a jump
  -- of `L`, by pulling back along y ↦ y v.
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  obtain ⟨L, q, u, _, _, -, hu, -⟩ :=
    exists_finite_groupRing_quotient Δ (τ := fun _ : Unit ↦ σ) fun _ ↦ hσ
  obtain ⟨n, h_bound⟩ := exists_jump_bound (γ := Algebra.ofId ℤ_[ℓ] ℂ_[ℓ])
    (ρ := actionRep _ L (q.toMonoidHom.comp (.comp (of ℤ_[ℓ] Gal(Ω/E)) Δ.subtype)))
  refine (finite_Icc (-(n : ℤ)) n).subset fun k ⟨γ, hk⟩ ↦
    h_bound k fun h_jump_zero ↦ hk <| jump_eq_zero_iff.mpr fun f hf ↦ f.ext fun v ↦ ?_
  -- A form `f` of weight `k` for `σ` gives, for each vector `v`, the form `y ↦ f (y v)` of
  -- weight `k` for `L`; that one is zero, so `f v = 0`.
  have h_pull := jump_eq_zero_iff.mp h_jump_zero _ (pull (asSemilinear (applyVec (u ())) (v, γ))
    (by simp [hu, asSemilinear]) ⟨_, hf⟩).prop
  -- At `y = 1` the pulled-back form is `f v`; `simp` does not unfold `pull`.
  exact (congrArg f (by simp [asSemilinear])).trans (LinearMap.congr_fun h_pull 1)

/-- If the twist of `σ` by `χ ^ (-d)` is crystalline and every jump of `σ` at `A` has absolute
value at most `d`, then the twist is crystalline with jumps in `[0, 2 d]`: the twist adds `d` to
every jump. -/
lemma isCrystallineUpTo_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystalline (viaGroupRing (tateTwistHom A d) σ))
    (h_bound : ∀ (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (k : ℤ),
      jump (decompRep σ.rep A) γ k ≠ 0 → k.natAbs ≤ d) :
    IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ) := by
  refine ⟨h_twist, fun γ k hk ↦ ?_⟩
  have h_shift : (k - d).natAbs ≤ d := h_bound γ _ <| by
    rw [← jump_twist_cyclotomicGp _ (viaGroupRing_tateTwistHom (d := d))]
    simpa using hk
  omega

end Chart

/-- The trace of `r` is the uniform limit along `F` of the sums ∑ᵢ a η i · tr ρ η i, where the
`ρ η i` are unramified or crystalline at `A`, and are finitely many or share their jumps. -/
structure IsTraceLimit [PadicIso ℓ] (r : GalRep ℓ E m) (A : ClosurePlace) (F : Filter I)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ) : Prop where
  /-- The limit is continuous. -/
  continuous_limit : Continuous r
  /-- The trace form of the limit is non-degenerate. -/
  isTraceNondeg : IsTraceNondeg r
  /-- Each `ρ η i` is continuous. -/
  continuous_approx (η : I) (i : ι η) : Continuous (ρ η i).rep
  /-- Each `ρ η i` is unramified or crystalline at `A`. -/
  isGoodAt_approx (η : I) (i : ι η) : IsGoodAt (ρ η i).rep A
  /-- There are finitely many `η`, or all `ρ η i` have the same jumps. -/
  finite_or_hasJumpsAt : Finite I ∨
    ∃ J : (E →+* ℂ) → Multiset ℤ, ∀ (η : I) (i : ι η), HasJumpsAt (ρ η i).rep A J
  /-- The combinations of traces converge uniformly along `F` to the trace of `r`. -/
  tendstoUniformly_trace :
    TendstoUniformly (fun (η : I) (g : Gal(Ω/E)) ↦ ∑ i : ι η, a η i * ((ρ η i).rep g).val.trace)
      (fun g : Gal(Ω/E) ↦ (r g).val.trace) F

namespace IsTraceLimit

variable [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace} {F : Filter I}
  {a : (η : I) → ι η → PadicAlgCl ℓ} {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}

/-- `Amax` has a `p`-adic basis, for the ideal of `ℤ_p` generated by `p`. -/
lemma _root_.New.Period.nonempty_adicBasis_span_natCast (p : ℕ) [ThePrime p] :
    Nonempty (Lift.AdicBasis (Ideal.span {(p : ℤ_[p])}) Amax) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact nonempty_adicBasis _ PadicInt.maximalIdeal_eq_span_p

/-- The convergence of traces is uniform on the group ring: for every `ε > 0`, eventually along
`F`, the trace of every `y ∈ ℤ_ℓ[Gal(Ω/E)]` on `r` differs by at most `ε` from the combination
∑ᵢ a η i · (trace of `y` on `ρ η i`). -/
lemma eventually_norm_trace_sub_le (h : IsTraceLimit r A F a ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][Gal(Ω/E)],
      ‖(groupRingHom ⟨r⟩ y).trace - ∑ i : ι η, a η i * (groupRingHom (ρ η i) y).trace‖ ≤ ε := by
  simpa using eventually_trace_sub_sum_mem_closedBall (b := 1) (r := r) (ρ := ρ)
    (by simpa using h.tendstoUniformly_trace) hε

/-- In a chart at `A` (an embedding `PadicPlaceEmbedding E A ℓ`), the integers that occur as jumps
of some `ρ η i` at some `γ : ℚ̄_ℓ → ℂ_ℓ` form a finite set. -/
lemma finite_setOf_jump_approx_ne_zero (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ] :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
      jump (decompRep (ρ η i).rep A) γ k ≠ 0}.Finite := by
  rcases h.finite_or_hasJumpsAt with h_fin | ⟨J, h_same⟩
  · simpa only [ofPred_exists] using finite_iUnion fun η ↦
      finite_iUnion fun i ↦ finite_setOf_jump_ne_zero (h.continuous_approx η i)
  · -- Every `γ : Q̄_ℓ → ℂ_ℓ` is an element `g γ` of `Gp ℓ` followed by the inclusion.
    choose g hg using exists_gp_eq_algHom (p := ℓ)
    refine (finite_iUnion fun τ ↦ (J τ).finite_toSet).subset ?_
    rintro k ⟨η, i, γ, hk⟩
    exact mem_iUnion.mpr ⟨_, Multiset.count_ne_zero.mp ((h_same η i (hg γ) k).trans_ne hk)⟩

variable [NeBot F]

/-- In a chart at `A`, one Tate twist, by `χ ^ (-d)` (`tateTwistHom A d`), makes `r` and all
`ρ η i` crystalline with jumps in `[0, 2 d]` (`IsCrystallineUpTo (2 * d)`). -/
lemma exists_isCrystallineUpTo_tateTwistHom (h : IsTraceLimit r A F a ρ)
    [PadicPlaceEmbedding E A ℓ] :
    ∃ d : ℕ, IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) ⟨r⟩) ∧
      ∀ (η : I) (i : ι η), IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (ρ η i)) := by
  -- Take `d` above all jumps. The twist of `r` is crystalline as a limit.
  have h_fin : ({k : ℤ | ∃ γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ], jump (decompRep r A) γ k ≠ 0} ∪
      {k : ℤ | ∃ (η : I) (i : ι η) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
        jump (decompRep (ρ η i).rep A) γ k ≠ 0}).Finite :=
    (finite_setOf_jump_ne_zero (A := A) (σ := ⟨r⟩) h.continuous_limit).union
      h.finite_setOf_jump_approx_ne_zero
  obtain ⟨d, hd_bound⟩ := (h_fin.image Int.natAbs).bddAbove
  have h_approx (η : I) (i : ι η) :
      IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (ρ η i)) := by
    obtain ⟨-, h_crys⟩ := h.isGoodAt_approx η i
    exact isCrystallineUpTo_tateTwistHom (h_crys.tate_twist _ viaGroupRing_tateTwistHom)
      fun γ k hk ↦ hd_bound ⟨k, .inr ⟨η, i, γ, hk⟩, rfl⟩
  -- for each `ε > 0` there is an `η` such that the trace on `r` of every `y` killed by all `ρ η i`
  -- has norm at most `ε`
  have h_close : ∀ ε > (0 : ℝ), ∃ η : I, ∀ y : ℤ_[ℓ][Gal(Ω/E)],
      (∀ i : ι η, groupRingHom (ρ η i) y = 0) → ‖(groupRingHom ⟨r⟩ y).trace‖ ≤ ε := fun ε hε ↦
    (h.eventually_norm_trace_sub_le hε).exists.imp fun η hη y hy ↦ by simpa [hy] using hη y
  have h_limit : IsCrystalline (viaGroupRing (tateTwistHom A d) ⟨r⟩) :=
    isCrystalline_of_trace_limit _ h.continuous_limit h.isTraceNondeg h_approx h.continuous_approx
      h_close
  exact ⟨d, isCrystallineUpTo_tateTwistHom h_limit fun γ k hk ↦ hd_bound ⟨k, .inl ⟨γ, hk⟩, rfl⟩,
    h_approx⟩

/-- In a chart at `A` (an embedding `PadicPlaceEmbedding E A ℓ`), the restriction of `r` to the
decomposition group at `A` is crystalline. -/
lemma isCrystalline (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ] :
    IsCrystalline (decompRep r A) := by
  obtain ⟨d, ⟨h_twist_crys, -⟩, -⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  -- the twist by `χ ^ d` undoes `tateTwistHom A d`
  have h_untwist (g : decompGroup Gal(Ω/E) A) (x : m → PadicAlgCl ℓ) :
      decompRep r A g x = (χ g ^ (d : ℤ)).val • viaGroupRing (tateTwistHom A d) ⟨r⟩ g x := by
    rw [viaGroupRing_tateTwistHom]
    simp [smul_smul, ← mul_pow]
  exact h_twist_crys.tate_twist d h_untwist

/-- A limit of traces of representations that are unramified or crystalline at `A` is unramified or
crystalline at `A`. -/
theorem isGoodAt (h : IsTraceLimit r A F a ρ) : IsGoodAt r A := by
  refine ⟨fun hA s hs ↦ ?_, h.isCrystalline⟩
  -- Off ℓ, the relation s - 1 = 0 on inertia passes to the limit.
  have h_unram (θ : I) (x : ι θ) : (ρ θ x).rep s = 1 := (h.isGoodAt_approx θ x).left hA s hs
  have h_rel : (r s).val - 1 = 0 :=
    matrix_eq_zero_of_relation_of_limit F h.isTraceNondeg a ρ {0} (b := fun _ ↦ 1)
      (c := fun _ ↦ 1) (fun _ ↦ by simpa using h.tendstoUniformly_trace)
      (fun _ _ ↦ .single s 1 - 1) (by simp [h_unram]) (by simp)
  exact Units.ext (sub_eq_zero.mp h_rel)

/-- Suppose the trace of `r` is the uniform limit along the nontrivial filter `F` of the sums
∑ᵢ a η i · tr (ρ η i), where the `ρ η i` are unramified or crystalline at the place `A` and are
either finitely many or share their jumps (`IsTraceLimit r A F a ρ`). Suppose also that we fix an
embedding of Ω into ℚ̄_ℓ inducing `A`, with a compatible map from the decomposition group to
Gal(ℚ̄_ℓ/ℚ_ℓ) (`PadicPlaceEmbedding E A ℓ`). Then for every `γ` and `w`, the multiplicity of the
Hodge–Tate jump `w` at `γ` of `r` restricted to the decomposition group at `A` is the limit along
`F` of ∑ᵢ a η i · (the multiplicity of `w` at `γ` for the corresponding restriction of `ρ η i`). -/
theorem tendsto_jump (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ]
    (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (w : ℤ) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * jump (decompRep (ρ η i).rep A) γ w) F
      (nhds (jump (decompRep r A) γ w)) := by
  -- After a common twist the image `L θ` of the group ring in r and the `ρ θ x`, listed as `X θ o`,
  -- is a crystalline lattice. `exists_uniform_trace_sum_eq_jump` reads the multiplicity of w in
  -- `X θ o` as `t * ∑ s, z θ s * γ (trace at y θ s)`, with `t` independent of θ and `‖z θ s‖ ≤ 1`.
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  let X (η : I) : Option (ι η) → PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨r⟩ (ρ η)
  obtain ⟨d, h_limit, h_approx⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  have h_in (θ : I) : ∀ o : Option (ι θ),
      IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (X θ o))
    | none => h_limit
    | some x => h_approx θ x
  have h_cont (η : I) : ∀ o : Option (ι η), Continuous (X η o).rep
    | none => h.continuous_limit
    | some x => h.continuous_approx η x
  choose L q u hL using fun η ↦ exists_finite_groupRing_quotient Δ (τ := X η) (h_cont η)
  have hL_free (η : I) : Free ℤ_[ℓ] (L η) := (hL η).free
  have hL_finite (η : I) : Module.Finite ℤ_[ℓ] (L η) := (hL η).finite
  have hq (η : I) : (⇑(q η)).Surjective := (hL η).surjective
  have hu (η : I) (o : Option (ι η)) (y : ℤ_[ℓ][Gal(Ω/E)]) :
      u η o (q η y) = groupRingHom (X η o) y :=
    (hL η).factors o y
  have h_iso {x : PadicAlgCl ℓ} : ‖γ x‖ = ‖x‖ := by
    obtain ⟨g, hg⟩ := exists_gp_eq_algHom γ
    simp [hg, ← smul_coe_Cp]
  -- In the twist the jump w is w - (-d).
  obtain ⟨t, ht⟩ := exists_uniform_trace_sum_eq_jump Δ (2 * d) (w - -d)
  choose z hz h_proj using fun θ ↦ ht (finBasis ℤ_[ℓ] (L θ)) 1 ((hL θ).isCrystallineUpTo (h_in θ))
  choose y hy using fun θ s ↦ hq θ (finBasis ℤ_[ℓ] _ s)
  let err (θ : I) (s : Fin (finrank ℤ_[ℓ] (L θ))) : PadicAlgCl ℓ :=
    (groupRingHom ⟨r⟩ (y θ s)).trace - ∑ x, a θ x * (groupRingHom (ρ θ x) (y θ s)).trace
  have h_dist (θ : I) : dist (∑ x, a θ x * jump (decompRep (ρ θ x).rep A) γ w)
      (jump (decompRep r A) γ w) = ‖t * ∑ s, z θ s * γ (err θ s)‖ := by
    have h_read (o : Option (ι θ)) :=
      h_proj θ γ ⟨.toHomUnits _⟩ (u θ o) (by simp [hu]) (by simp)
        (h_in θ o).left.isPotentiallyCrystalline
    -- `using!`: `h_read` is stated for `X θ o`, which is `r` or `ρ θ x` only up to unfolding of
    -- instances
    simpa [err, ← hy, hu, mul_sub, mul_sum, sum_comm (γ := ι _), mul_left_comm (γ _),
      dist_eq_norm', ← h_iso, ↓jump_twist_cyclotomicGp _ viaGroupRing_tateTwistHom] using!
      congr(‖$(h_read none) - ∑ x, γ (a θ x) * $(h_read x)‖).symm
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖t‖ * δ < ε := exists_pos_mul_lt hε ‖t‖
  filter_upwards [h.eventually_norm_trace_sub_le hδ] with θ hθ
  have h_term (s : Fin (finrank ℤ_[ℓ] (L θ))) : ‖z θ s * γ (err θ s)‖ ≤ δ := by
    have h_err : ‖err θ s‖ ≤ δ := hθ (y θ s)
    exact (norm_mul_le_of_le (hz θ s) (h_iso.trans_le h_err)).trans_eq (one_mul δ)
  calc dist (∑ x, a θ x * jump (decompRep (ρ θ x).rep A) γ w) (jump (decompRep r A) γ w)
      = ‖t * ∑ s, z θ s * γ (err θ s)‖ := h_dist θ
    _ ≤ ‖t‖ * δ :=
      norm_mul_le_of_le le_rfl (norm_sum_le_of_forall_le_of_nonneg hδ.le fun s _ ↦ h_term s)
    _ < ε := hδε

/-- Let the jump multiplicities of `ρ η i` be `R'`-related to `J' η i`. Suppose that `n` is
`R`-related to the multiplicity in `J` whenever numbers `x η i` are `R'`-related to the
multiplicities in `J' η i` and ∑ᵢ a η i · x η i tends to `n`. Then the jump multiplicities of `r`
are `R`-related to `J`. -/
theorem jumpsRelAt (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    JumpsRelAt r A R J :=
  fun _ γ _ hg u ↦ h_rel _ u _ _ (fun η i ↦ h_jump η i hg u) (h.tendsto_jump γ u)

/-- Relations in the group ring pass to the limit. Let the traces weighted by the coefficients of
the `Q η i` and of `P` converge (`h_coeff`). If the group ring elements `y θ l` satisfy, in each
`ρ θ x`, the relation with the coefficients of `Q θ x`, and their combination with the
coefficients of `P` has in `r` a value `M` that does not depend on `θ`, then `M = 0`. -/
lemma eq_zero_of_relation (h : IsTraceLimit r A F a ρ) {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]}
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy_rel : ∀ (θ : I) (x : ι θ),
      ∑ l ∈ range n, (Q θ x).coeff l • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I,
      (∑ l ∈ range n, P.coeff l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 :=
  matrix_eq_zero_of_relation_of_limit F h.isTraceNondeg a ρ (range n)
    (c := fun l η x ↦ (Q η x).coeff l) h_coeff y hy_rel hM_eq

omit [PadicIso ℓ] in
/-- Untwisting the powers of a Weil element. Let the twist of `σ` by `χ ^ (-d)` be crystalline with
jumps in `[0, 2 d]`, `σ` crystalline at `A`, `(s, k)` a Weil pair, and `Y N ∈ Amax ⊗ T` represent
(`hY`) the linear Frobenius of `s ^ N` (degree `N k`) of the twist on `ℓ ^ (k d (n - N)) δ ⊗ 1`. For
`deg Q < n`, `periodTensorMap` sends `∑ N, lTensor Amax (Q.coeff N • applyVec u v) (Y N)` to
`(δ • (ℓ ^ (k d)) ^ n) • Q(β) (1 ⊗ v)`, `β = linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k`. -/
private lemma periodTensorMap_sum_lTensor_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ)) (δ : Amax)
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (v : σ.Index → PadicAlgCl ℓ)
    (hY : ∀ N : ℕ, periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
      linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
        (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
          ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) :
    periodTensorMap Amax Bmax id (∑ N ∈ range n, lTensor Amax (Q.coeff N • applyVec u v) (Y N)) =
      (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
        (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) := by
  -- Untwisting gives a factor ℓ ^ (k d N), which completes the exponent n - N to n.
  have h_pow (N : ℕ) : linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k) =
      ((ℓ ^ (k * d) : Bmax) • linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) ^ N := by
    rw [linearFrob_pow h_twist.left.isPotentiallyCrystalline hw,
      linearFrob_twist_cyclotomicGp h_crys.isPotentiallyCrystalline hw d viaGroupRing_tateTwistHom]
  choose G hG using fun N ↦ (Y N).exists_finset
  -- apply `Q.coeff N` to `hY N`, untwist by `h_pow`, and sum over `N < n`
  have h_sum : ∑ N ∈ range n, coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ) (Q.coeff N)
        (periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N)) =
      ∑ N ∈ range n, coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ) (Q.coeff N)
        ((((ℓ ^ (k * d) : Bmax) • linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) ^ N)
          ((ℓ ^ (k * d)) ^ (n - N) •
            periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (δ ⊗ₜ[ℤ_[ℓ]] 1))) :=
    Finset.sum_congr rfl fun N _ ↦ by rw [hY N, h_pow N, map_nsmul]
  -- `pow_add` with `mem_range_le` (`N ≤ n`) merges `ℓ ^ (k d N)` and `ℓ ^ (k d (n - N))`
  simpa +contextual [eval₂_eq_sum_range' _ hQ, smul_sum, periodTensorMap, hG, smul_comm _ δ,
    tmul_eq_smul_one_tmul δ, ← Nat.cast_smul_eq_nsmul Bmax, smul_smul, ← pow_add,
    mem_range_le, _root_.smul_pow] using h_sum

omit [PadicIso ℓ] in
/-- Integral representatives. In the setting of `periodTensorMap_sum_lTensor_eq`, let `u ∘ q` be the
action of the group ring on `σ` (`hu`), and let `q (y f N)` be the element that the linear form `f`
reads off `Y N` (`hy`). Write `V` for the space `σ.Index → ℚ̄_ℓ` of `σ`. Then one `M ∈ Amax ⊗ V`
has image `(δ • (ℓ ^ (k d)) ^ n) • Q(β) (1 ⊗ v)` in `Bmax ⊗ V`, and every `f` reads `M` as
`(∑ N < n, Q.coeff N • y f N) *ᵥ v` on `σ`. -/
private lemma exists_periodTensorMap_eq_and_lift_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T) (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ))
    (hu : ∀ z : ℤ_[ℓ][Gal(Ω/E)], u (q z) = groupRingHom σ z) (δ : Amax) (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T)
    (hY : ∀ (N : ℕ) (v : σ.Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
        linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
          (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
            ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    (y : (Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy : ∀ (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (N : ℕ), q (y f N) = lift (lsmul ℤ_[ℓ] T ∘ₗ f) (Y N))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) (v : σ.Index → PadicAlgCl ℓ) :
    ∃ M : Amax ⊗[ℤ_[ℓ]] (σ.Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax id M =
        (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
          (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) ∧
      ∀ f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ], lift (lsmul ℤ_[ℓ] (σ.Index → PadicAlgCl ℓ) ∘ₗ f) M =
        (∑ N ∈ range n, Q.coeff N • groupRingHom σ (y f N)) *ᵥ v := by
  refine ⟨∑ N ∈ range n, lTensor Amax (Q.coeff N • applyVec u v) (Y N), ?_, fun f ↦ ?_⟩
  · exact periodTensorMap_sum_lTensor_eq hs hw h_twist h_crys u δ Y v (fun N ↦ hY N v) hQ
  · choose G hG using fun N ↦ (Y N).exists_finset
    simp [← hu, hy, hG, sum_mulVec, smul_mulVec, smul_sum, smul_comm (Q.coeff _)]

/-- The case of `polyKillsAt` at a place `A` above `ℓ`, given by an embedding `L` of Ω in ℚ̄_ℓ.
Assume the trace of `r` is the uniform limit along `F` of ∑ᵢ `a η i`·tr `ρ η i` (`h`). Let `Q η i`
kill `s` on `ρ η i`, let all degrees be below `n`, and let the traces also converge when weighted by
each coefficient of `Q η i` and of `P` (`h_coeff`). If `(s, k)` is a Weil pair through `L` (`s⁻¹` is
a Frobenius for `ℓ ^ k`), then the restriction of `r` to the decomposition group is potentially
crystalline and `P` kills its linearized Frobenius in degree `k` (`IsKilledBy`). -/
theorem isKilledBy (h : IsTraceLimit r A F a ρ) [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F)
    (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs⟩ k P := by
  -- The powers of the Weil element have bounded denominators on the twisted lattices `T θ`, and
  -- linear forms on `Amax` turn relations between them into group ring relations.
  refine ⟨h.isCrystalline.isPotentiallyCrystalline, (isBaseChange ..).algHom_ext _ _ fun v ↦ ?_⟩
  obtain ⟨t₀⟩ : Nonempty I := F.nonempty_of_neBot
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  let X (η : I) : Option (ι η) → PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨r⟩ (ρ η)
  obtain ⟨d, h_limit, h_approx⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  let α : decompGroup Gal(Ω/E) A →* ℤ_[ℓ][Gal(Ω/E)] := tateTwistHom A d
  have h_in (θ : I) (o : Option (ι θ)) : IsCrystallineUpTo (2 * d) (viaGroupRing α (X θ o)) :=
    o.rec h_limit (h_approx θ)
  have h_crys (θ : I) (o : Option (ι θ)) : IsCrystalline (decompRep (X θ o).rep A) :=
    o.rec h.isCrystalline fun x ↦ (h.isGoodAt_approx θ x).right
  have h_cont (η : I) (o : Option (ι η)) : Continuous (X η o).rep :=
    o.rec h.continuous_limit (h.continuous_approx η)
  -- The lattice `T θ` is the image of the group ring in r and the `ρ θ x`, listed as `X θ o`.
  choose T q u hT using fun η ↦ exists_finite_groupRing_quotient Δ (τ := X η) (h_cont η)
  have hT_free (η : I) : Free ℤ_[ℓ] (T η) := (hT η).free
  have hT_finite (η : I) : Module.Finite ℤ_[ℓ] (T η) := (hT η).finite
  have hq (η : I) : (⇑(q η)).Surjective := (hT η).surjective
  have hu (η : I) (o : Option (ι η)) (z : ℤ_[ℓ][Gal(Ω/E)]) :
      u η o (q η z) = groupRingHom (X η o) z :=
    (hT η).factors o z
  -- `δ : Amax` is a unit in `Bmax`, and `δ ⊗ t` lies in the span of the invariants for every
  -- crystalline lattice with jumps in [0, 2 d]; `c` is an ℓ-adic basis of `Amax`.
  obtain ⟨δ, hδ, h_unif⟩ := Lift.uniform_period_bound Δ (2 * d)
  obtain ⟨c⟩ := nonempty_adicBasis_span_natCast ℓ
  have h_span (θ : I) (N : ℕ) : (ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] (1 : T θ) ∈
      span Amax (fixedPeriods (actionRep ℤ_[ℓ] (T θ) ((q θ).toMonoidHom.comp α)) Amax ⊤) :=
    nsmul_mem ((h_unif (finBasis ℤ_[ℓ] (T θ)) ((hT θ).isCrystallineUpTo (h_in θ))).left 1) _
  -- `frobPow θ N` represents `linearFrob` of s ^ N on the element of `h_span`.
  choose frobPow h_frobPow using fun θ N ↦ exists_periodTensorMap_eq_linearFrob
    (fun o ↦ (h_in θ o).left.isPotentiallyCrystalline) (u := fun o ↦ (u θ o).toLinearMap)
    (by simp [hu]) (hw.pow N) (h_span θ N)
  -- The group ring elements that a linear form f reads off `frobPow θ N`.
  let relElt (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (θ : I) (N : ℕ) : ℤ_[ℓ][Gal(Ω/E)] :=
    surjInv (hq θ) (lift (lsmul ℤ_[ℓ] (T θ) ∘ₗ f) (frobPow θ N))
  -- δ ℓ ^ (k d n) Q' (β) (1 ⊗ v) is the image of some `M θ o hQ' v ∈ Amax ⊗ _` (`hM`), and
  -- `h_read` says how each f reads that element as a relation in the `relElt f θ N`.
  have h_int (θ : I) (o : Option (ι θ)) {Q' : (PadicAlgCl ℓ)[X]} (hQ' : Q'.natDegree < n)
      (v : (X θ o).Index → PadicAlgCl ℓ) :=
    exists_periodTensorMap_eq_and_lift_eq hs hw (h_in θ o) (h_crys θ o) (q θ) (u θ o) (hu θ o) δ
      (frobPow θ) (fun N v ↦ h_frobPow θ N o v) (fun f N ↦ relElt f θ N)
      (fun f N ↦ surjInv_eq (hq θ) _) hQ' v
  choose M hM h_read using h_int
  have h_zero (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
      ∑ N ∈ range n, P.coeff N • groupRingHom ⟨r⟩ (relElt f t₀ N) = 0 := by
    refine h.eq_zero_of_relation (n := n) h_coeff (relElt f)
      (fun θ x ↦ ext_iff_mulVec.mpr fun v ↦ ?_) fun θ ↦ ext_iff_mulVec.mpr fun v ↦ ?_
    · -- `Q θ x` kills s on `ρ θ x`.
      have hMx : M θ x (hQ θ x) v = 0 := by
        obtain ⟨-, h_Q_zero⟩ := (h_kill θ x).right hw
        have h_Q : (δ • (ℓ ^ (k * d) : Bmax) ^ n) • (Q θ x).eval₂
            (coeffEnd (PadicAlgCl ℓ) ((ρ θ x).Index → PadicAlgCl ℓ))
            (linearFrob (decompRep (ρ θ x).rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) = 0 := by
          rw [h_Q_zero, LinearMap.zero_apply, smul_zero]
        refine periodTensorMap_injective ((hM θ x (hQ θ x) v).trans ?_)
        rw [map_zero]
        exact h_Q
      -- `M θ x = 0`, so the value read off it is `0`
      have h_read_x := h_read θ x (hQ θ x) v f
      rw [hMx, map_zero] at h_read_x
      rw [zero_mulVec]
      exact h_read_x.symm
    · -- For r the element M does not depend on θ.
      have h_indep : M θ none hP v = M t₀ none hP v :=
        periodTensorMap_injective ((hM θ none hP v).trans (hM t₀ none hP v).symm)
      exact (h_read θ none hP v f).symm.trans
        ((congrArg _ h_indep).trans (h_read t₀ none hP v f))
  -- The coordinates of `Amax` separate points, so M vanishes; δ and ℓ are cancelled.
  have hMr : M t₀ none hP v = 0 := by
    refine tensor_eq_zero_of_separating c.eq_zero_of_coord _ fun i ↦ ?_
    -- each coordinate reads `M` as the relation `h_zero` applied to `v`
    exact (h_read t₀ none hP v _).trans
      ((congrArg (· *ᵥ v) (h_zero _)).trans (zero_mulVec v))
  -- `hM` at `t₀` for `r` (`X t₀ none` unfolds to `r`): the scaled value is `0`
  have h_scaled : (δ • (ℓ ^ (k * d) : Bmax) ^ n) •
      P.eval₂ (coeffEnd (PadicAlgCl ℓ) (m → PadicAlgCl ℓ)) (linearFrob (decompRep r A) ⟨s, hs⟩ k)
        (1 ⊗ₜ v) = 0 := by
    have h_t₀ := hM t₀ none hP v
    rw [hMr, map_zero] at h_t₀
    exact h_t₀.symm
  simpa [hδ.ne_zero, Algebra.smul_def δ, (NeZero.of_faithfulSMul ℚ_[ℓ] _ ℓ).out,
    -map_eq_zero, -isUnit_map_iff] using h_scaled

/-- If `Q η i` kills `s` on `ρ η i`, all degrees are below `n`, and the traces also converge when
weighted by each coefficient of `Q η i` and of `P`, then `P` kills `s` on `r`. -/
theorem polyKillsAt (h : IsTraceLimit r A F a ρ) {s : Gal(Ω/E)} {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F) :
    PolyKillsAt r A s P := by
  refine ⟨fun hA ↦ ?_, @fun chart hs k hw ↦ h.isKilledBy hs hP hQ h_kill h_coeff hw⟩
  -- Off ℓ, the relations `Q θ x (s) = 0` in the `ρ θ x` pass to `P (s) = 0` in `r`.
  exact h.eq_zero_of_relation (n := n) h_coeff (fun _ l ↦ .single s 1 ^ l)
    (by simp [← aeval_eq_sum_range', (h_kill _ _).left hA, hQ]) (by simp [aeval_eq_sum_range' hP])

end IsTraceLimit

/-- Limits of traces keep the local clauses: unramified or crystalline, the jumps, and the
polynomials that kill a Weil element (`IsTraceLimit.isGoodAt`, `.jumpsRelAt`, `.polyKillsAt`). -/
lemma local_clauses_of_trace_limit [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace}
    {F : Filter I} [NeBot F] {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}
    (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    IsGoodAt r A ∧
    JumpsRelAt r A R J ∧
    ∀ ⦃s : Gal(Ω/E)⦄ ⦃n : ℕ⦄ ⦃P : (PadicAlgCl ℓ)[X]⦄ ⦃Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]⦄,
      P.natDegree < n →
      (∀ (η : I) (i : ι η), (Q η i).natDegree < n ∧ PolyKillsAt (ρ η i).rep A s (Q η i)) →
      (∀ l : ℕ, TendstoUniformly
          (fun (η : I) (g : Gal(Ω/E)) ↦
            ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
          (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F) →
      PolyKillsAt r A s P :=
  ⟨h.isGoodAt, h.jumpsRelAt h_jump h_rel, fun _ _ _ _ hP hQ h_coeff ↦
    h.polyKillsAt hP (fun η i ↦ (hQ η i).left) (fun η i ↦ (hQ η i).right) h_coeff⟩

end New.GaloisRep

end LocalLimit

end GrhPort5

-- Lib.GaloisRep.Main.CuspidalTypes
section GrhPort6

/-!
# Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter

The file proves four results on unitary groups and Galois representations. Here `O_w` is the ring of
integers at a place `w` of `E` with uniformiser `ϖ`, and `χ` is the cyclotomic character.

## Main definitions and results

* `New.Variety.exists_isCuspidalType`: a character of `1 + ϖ M_N(O_w)`, trivial on
  `1 + ϖ² M_N(O_w)`, that is nontrivial on every unipotent radical. It is
  `k ↦ exp (2πi u (tr (b (k - 1))))` for an integral matrix `b` with irreducible characteristic
  polynomial modulo `w` and an additive character `u : E_w / ϖ² → ℚ/ℤ` with `u ϖ ≠ 0`.
* `New.Variety.exists_levelGU_invTransposeGL_le`: an open subgroup that contains the integral points
  trivial at a finite set `S` of places contains a principal level `𝔑` (up to inverse transpose).
  The primes of `𝔑` are those of a given `N` and of a set `B` meeting each pair `w, w̄` of `S`.
* `New.GaloisRep.exists_rep_span_diagonal`: Galois representations `ρ τ`, one for each embedding `τ`
  of `E` in `ℂ`, combine into one representation `r`. This `r` is multiplicity free (the span of its
  image contains the diagonal matrices) and has the prescribed integers among its Hodge–Tate jumps
  at every `τ`. It is built from the semisimplification of the sum of the `ρ τ`, keeping each
  irreducible constituent once.
* `New.Period.aeval_cocharacter_eq_zero`: let `x i ∈ ℂ_p` and integers `κ i` be given. A polynomial
  over `ℂ_p` that vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all `g ∈ G_p` near `1` also vanishes at
  `(T ^ (κ i) x i)_i`, with `T` the variable of the Laurent polynomials over `ℂ_p`.

Notions from other files:
* `New.localCongruence n w m`: the subgroup of `GL_n(E_w)` of integral matrices congruent to `1`
  modulo `ϖ ^ (m + 1)`; so `m = 0` gives `1 + ϖ M_n(O_w)` and `m = 1` gives `1 + ϖ² M_n(O_w)`.
* `New.stdLevel E n`: the integral points of the finite adelic unitary group, the stabiliser of
  `Ô ^ n`.
* `New.Variety.IsCuspidalType`: for every idempotent matrix ε ≠ 0, 1, the character is nontrivial on
  the elements of its group that lie in 1 + εM_n(1 − ε).
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.Gf.trivialOn n S` is the subgroup of elements with component 1 at every place of `S`.
* `New.Period.hodgeTateMaps`: The γ-semilinear maps f : T → ℂ_ℓ with f(gx) = χ(g)^(−u)·g f(x) for g
  near 1; their dimension is the multiplicity `New.Period.jump` of the jump u at γ.

## Relation to the literature

Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. It is stated on
coordinates in C_p as the fact that a polynomial that vanishes at the cyclotomically twisted Galois
translates of a point, near the identity, vanishes along the one-parameter torus. No algebraic
groups or Tannakian categories are used. Source: Serre, Groupes algébriques associés aux modules de
Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

See also `Lib.GaloisRep.WeightCongruence`, `Lib.Adelic.Unitary.CongruenceLevels` and
`Lib.GaloisRep.Main.OddRank`.
-/

/-! ## Existence of a cuspidal type and of a principal level -/

namespace New.Variety

open Matrix IsLocalRing Valued Gf FiniteField IsDedekindDomain.HeightOneSpectrum QuotientAddGroup QZ
  Polynomial Ideal Fintype IsPrime NumberField

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E)

/-- Some `N × N` matrix over `LocInt w` (the integers `O_w` of the completion `LocField w = E_w`)
has irreducible characteristic polynomial modulo `w`: lift the matrix of multiplication by a
generator of the extension of degree `N` of the residue field. -/
lemma exists_irreducible_charpoly_residue (N : ℕ) [NeZero N] :
    ∃ b : Matrix (Fin N) (Fin N) (LocInt w), Irreducible (b.map (residue (LocInt w))).charpoly := by
  have h_char_prime : Fact (ringChar (ResField w)).Prime := ⟨CharP.prime_ringChar (ResField w)⟩
  let basis : PowerBasis (ResField w) (Extension (ResField w) (ringChar (ResField w)) N) :=
    Field.powerBasisOfFiniteOfSeparable (ResField w)
      (Extension (ResField w) (ringChar (ResField w)) N)
  rw [← show basis.dim = N from basis.finrank.symm.trans (finrank_extension ..)]
  -- Lift the matrix of multiplication by the generator entry by entry.
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin basis.dim) (Fin basis.dim) (LocInt w),
      b.map (residue (LocInt w)) = Algebra.leftMulMatrix basis.basis basis.gen :=
    residue_surjective.comp_left.comp_left _
  refine ⟨b, ?_⟩
  rw [hb, charpoly_leftMulMatrix basis]
  exact minpoly.irreducible basis.isIntegral_gen

/-- A matrix with irreducible characteristic polynomial is not block triangular: if `p` holds for
some indices but not for all, some entry in a row with `p` and a column without `p` is nonzero. -/
lemma exists_ne_zero_of_irreducible_charpoly {F : Type*} [Field F] {A : Matrix n n F}
    (hA : Irreducible A.charpoly) {p : n → Prop} (h₁ : ∃ j : n, p j) (h₂ : ∃ i : n, ¬p i) :
    ∃ j i : n, p j ∧ ¬p i ∧ A j i ≠ 0 := by
  classical
  let := Prop.linearOrder
  by_contra! h_zero
  have h_block : A.BlockTriangular p := by
    -- On `Prop`, `p i' < p j'` says that `p j'` holds and `p i'` does not.
    intro j' i' (h_lt : p i' < p j')
    obtain ⟨hj', hi'⟩ : p j' ∧ ¬p i' := Classical.not_imp.mp h_lt.not_ge
    exact h_zero j' i' hj' hi'
  -- The characteristic polynomial factors along the two blocks, and neither block is empty.
  -- `h_factor`: `det (charmatrix A)` is the product of the determinants of its blocks on and off
  -- `p`. Untyped: a written type gets other decidability instances than `det_fintype`.
  have h_factor := h_block.charmatrix.det_fintype.trans (Fintype.prod_Prop _)
  -- A block with at least one row has a characteristic polynomial of positive degree, not a unit.
  rcases hA.isUnit_or_isUnit h_factor with h_unit | h_unit <;>
    simp_all [← charmatrix_toSquareBlock, ← charpoly.eq_1, card_subtype, isUnit_iff_degree_eq_zero]

/-- Let `b` be an integral `N × N` matrix whose characteristic polynomial modulo `w` is
irreducible, and let `u` be an additive map from `E_w / ϖ² O_w` to `QZ = ℚ/ℤ` with `u a ≠ 0` for
some `a` whose valuation `v a` is `exp (-1)`. Then for every idempotent matrix `ε ≠ 0, 1` over
`E_w`, some `k` in `1 + ϖ M_N(O_w)` has the form `1 + ε Y (1 - ε)` and satisfies
`u (tr (b (k - 1))) ≠ 0`. -/
lemma exists_eq_one_add_mul_mul_and_map_trace_ne_zero (N : ℕ) {a : LocField w}
    (ha : v a = .exp (-1)) {b : Matrix (Fin N) (Fin N) (LocInt w)}
    (hb : Irreducible (b.map (residue (LocInt w))).charpoly)
    {u : LocField w ⧸ v.leAddSubgroup (.exp (-2)) →+ QZ} (hu : u a ≠ 0)
    {ε : Matrix (Fin N) (Fin N) (LocField w)} (h_idem : IsIdempotentElem ε) (hε₀ : ε ≠ 0)
    (hε₁ : ε ≠ 1) :
    ∃ (k : localCongruence (Fin N) w 0) (Y : Matrix (Fin N) (Fin N) (LocField w)),
      1 + ε * Y * (1 - ε) = (k : GL (Fin N) (LocField w)).val ∧
      u (b.map Subtype.val * ((k : GL (Fin N) (LocField w)).val - 1)).trace ≠ 0 := by
  -- Smith normal form `ε = K * diagonal d * q`, with `K` the image of an integral `k`.
  obtain ⟨K, ⟨k, hk⟩, q, -, d, rfl⟩ : ∃ K ∈ intGL (Fin N) (LocInt w).toSubring,
      ∃ q ∈ intGL (Fin N) (LocInt w).toSubring, ∃ d : Fin N → LocField w,
        ε = K.val * diagonal d * q.val :=
    (isValuationPair_valuationSubring (LocInt w)).smith_normal_form ε
  rw [charpoly_map, ← charpoly_units_conj' k, ← charpoly_map] at hb
  -- As `ε ≠ 0, 1`, some but not all `d i` vanish (an idempotent unit is `1`), so `k⁻¹ b k` has a
  -- unit entry across the blocks.
  have h_some : ∃ j : Fin N, d j = 0 := by
    by_contra! h_ne
    simp_all [Pi.isUnit_iff, IsIdempotentElem.iff_eq_one_of_isUnit]
  obtain ⟨j, i, hj, hi, h_entry_ne⟩ := exists_ne_zero_of_irreducible_charpoly hb h_some <| by
    by_contra! h_eq
    simp_all [funext h_eq]
  have h_unit_val : v ((k⁻¹ * b * k) j i : LocField w) = 1 := by
    simpa [adicCompletionIntegers.isUnit_iff_valued_eq_one] using h_entry_ne
  -- Write `a = (k⁻¹ b k) j i * d i * t` in the field `LocField w`; then `d i * t` has the
  -- valuation of `a`. The test element is `K (1 + single i j (d i * t)) K⁻¹`, where the
  -- trace is `a`.
  have h_entry_val_ne : ((k⁻¹ * b * k) j i : LocField w) ≠ 0 :=
    v.ne_zero_iff.mp (ne_of_eq_of_ne h_unit_val one_ne_zero)
  obtain ⟨t, rfl⟩ : ∃ t : LocField w, a = (k⁻¹ * b * k) j i * d i * t :=
    ⟨_, (mul_inv_cancel_left₀ (mul_ne_zero h_entry_val_ne hi) a).symm⟩
  have h_ne : i ≠ j := ne_of_apply_ne d fun h ↦ hi (h.trans hj)
  have h_dt_val : v (d i * t) = .exp (-1) := by
    rwa [mul_assoc, map_mul, h_unit_val, one_mul] at ha
  have h_dt_int : d i * t ∈ v.integer := by simp +decide [v.mem_integer_iff, h_dt_val]
  have h_transv_mem : transvectionGL h_ne (d i * t) ∈ localCongruence (Fin N) w 0 := by
    refine ⟨transvectionGL_mem_intGL h_ne h_dt_int, fun i' j' ↦ ?_⟩
    aesop (add simp [transvection, single_apply])
  obtain ⟨h_int', h_red⟩ := mem_localCongruence_zero.mp h_transv_mem
  have h_conj : K * transvectionGL h_ne (d i * t) * K⁻¹ ∈ localCongruence (Fin N) w 0 :=
    mem_localCongruence_zero.mpr ⟨_, reduceGL.normal_ker.conj_mem _ h_red ⟨K, k, hk⟩⟩
  let s : Matrix (Fin N) (Fin N) (LocField w) := Matrix.single i j t
  have hs_mul_diag : s * diagonal d = 0 := by aesop (add simp single_apply)
  have hs_single : Matrix.single i j (d i * t) = diagonal d * s := by aesop (add simp single_apply)
  -- With `Y = q⁻¹ * s * K⁻¹` one has `ε * Y * (1 - ε) = K * (diagonal d * s) * K⁻¹`, as
  -- `s * diagonal d = 0`.
  refine ⟨⟨_, h_conj⟩, q⁻¹ * s * K⁻¹, ?_, ?_⟩
  · simp [mul_add, add_mul, mul_sub, mul_assoc, ← s.mul_assoc, -coe_units_inv, hs_mul_diag,
      hs_single, transvection]
  · -- At the test element `k - 1 = K * (diagonal d * s) * K⁻¹`, and the trace against `b` is `a`.
    suffices h_ne_zero : u (b.map Subtype.val * (K.val * (diagonal d * (s * K⁻¹.val)))).trace ≠ 0 by
      simpa [mul_add, add_mul, mul_assoc, -coe_units_inv, hs_mul_diag, hs_single, transvection]
        using h_ne_zero
    have h_trace : (b.map Subtype.val * (K.val * (diagonal d * (s * K⁻¹.val)))).trace =
        (k⁻¹ * b * k) j i * d i * t := by
      simp [s, ← hk, ← mul_assoc, trace_mul_cycle _ s, trace_mul_single, Matrix.mul_apply, ← map_inv,
        diagonal]
    rwa [h_trace]

/-- For N ≥ 1 and a finite place w, some character of 1 + ϖM_N(O_w) is nontrivial on every
unipotent radical (`New.Variety.IsCuspidalType`) and trivial on 1 + ϖ²M_N(O_w). -/
lemma exists_isCuspidalType (N : ℕ) [NeZero N] :
    ∃ θ : localCongruence (Fin N) w 0 →* ℂ,
      IsCuspidalType (localCongruence (Fin N) w 0) θ ∧
      ∀ k : localCongruence (Fin N) w 0, k.val ∈ localCongruence (Fin N) w 1 → θ k = 1 := by
  -- Put `θ k = expUnit (u (tr (b (k - 1))))`, where `b` is integral with irreducible characteristic
  -- polynomial modulo `w`, and `u` is an additive character of `E_w / ϖ²` nontrivial at `a = ϖ`.
  obtain ⟨a, ha⟩ : ∃ a : LocField w, v a = .exp (-1) := ⟨_, v_uniformizer w⟩
  obtain ⟨b, hb⟩ := exists_irreducible_charpoly_residue w N
  -- `a` is not in `ϖ² O_w`, so some additive character of `E_w / ϖ²` does not vanish at `a`.
  obtain ⟨u, hu⟩ : ∃ u : LocField w ⧸ v.leAddSubgroup (.exp (-2)) →+ QZ, u a ≠ 0 := by
    have h_a_ne : (a : LocField w ⧸ v.leAddSubgroup (.exp (-2))) ≠ 0 := by simp -dsimp +decide [ha]
    by_contra! h_zero
    exact h_a_ne (eq_zero_of_forall_hom_eq_zero h_zero)
  -- `u` kills the trace of `b * Z` when every entry of `Z` lies in `ϖ² O_w`.
  have h_small {Z : Matrix (Fin N) (Fin N) (LocField w)}
      (hZ : ∀ i j : Fin N, v (Z i j) ≤ .exp (-2)) : u (b.map Subtype.val * Z).trace = 0 := by
    have h_mem : (b.map Subtype.val * Z).trace ∈ v.leAddSubgroup (.exp (-2)) :=
      sum_mem fun i _ ↦ (v_matrix_mul_le (fun i j ↦ (b i j).prop) hZ i i).trans_eq (one_mul _)
    rw [(eq_zero_iff _).2 h_mem, map_zero]
  -- `mat k` is the matrix of `k`.
  let mat (k : localCongruence (Fin N) w 0) : Matrix (Fin N) (Fin N) (LocField w) :=
    (k : GL (Fin N) (LocField w))
  refine ⟨(Units.coeHom ℂ).comp (expUnit.comp
      (.mk' (fun k ↦ .ofAdd (u (b.map Subtype.val * (mat k - 1)).trace)) fun x y ↦ ?_)),
    fun ε h_idem hε₀ hε₁ ↦ ?_, fun k hk ↦ ?_⟩
  · -- Multiplicativity: `xy - 1 = (x - 1) + (y - 1) + (x - 1)(y - 1)`, the last term being `O(ϖ²)`.
    have hx : ∀ i j : Fin N, v ((mat x - 1) i j) ≤ .exp (-1) := x.prop.right
    have hy : ∀ i j : Fin N, v ((mat y - 1) i j) ≤ .exp (-1) := y.prop.right
    have h_xy : mat (x * y) - 1 = (mat x - 1) + (mat y - 1) + (mat x - 1) * (mat y - 1) := by
      simp only [mat, Subgroup.coe_mul, Units.val_mul]
      noncomm_ring
    have h_cross : u (b.map Subtype.val * ((mat x - 1) * (mat y - 1))).trace = 0 :=
      h_small (v_matrix_mul_le hx hy)
    simp only [h_xy, mul_add, trace_add, mk_add, map_add, h_cross, add_zero, ofAdd_add]
  · -- Cuspidality: the test element for `ε` has `θ ≠ 1`.
    obtain ⟨k, Y, hY, h_trace_ne⟩ :=
      exists_eq_one_add_mul_mul_and_map_trace_ne_zero w N ha hb hu h_idem hε₀ hε₁
    exact ⟨k, Y, hY, by simpa [expUnit_eq_one_iff] using h_trace_ne⟩
  · -- On `1 + ϖ² M_N(O_w)` the entries of `k - 1` lie in `ϖ² O_w`, so the trace term vanishes.
    have hk_entries : ∀ i j : Fin N, v ((mat k - 1) i j) ≤ .exp (-2) := hk.right
    simpa [expUnit_eq_one_iff] using h_small hk_entries

/-- Let `H` be an open subgroup of the finite adelic unitary group `Gf E n` that contains every
element of `stdLevel E n` (the stabiliser of the standard lattice) that is trivial at each place of
`S`, and suppose each `w ∈ S` has `w` or its conjugate in `B`. Then for every `N : 𝓞 E` there is a
multiple `𝔑` of `N` that (a) lies in exactly the primes that contain `N` or belong to `B`, and (b)
satisfies `u ∈ H` whenever the inverse transpose of `u` lies in `levelGU n 𝔑`, the group of
similitudes in `GL_n(Ô E)` congruent to `1` modulo `𝔑`. -/
lemma exists_levelGU_invTransposeGL_le [IsCMField E] {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S B : Finset (FinPlace E)} (hS : stdLevel E n ⊓ trivialOn n S ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ star w ∈ B) (N : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E,
      N ∣ 𝔑 ∧
      (∀ w : FinPlace E, 𝔑 ∈ w.asIdeal ↔ N ∈ w.asIdeal ∨ w ∈ B) ∧
      ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ H := by
  -- By compactness there are exponents `k w` such that an integral point lying in
  -- `localCongruence n w (k w)` at every `w ∈ B` belongs to `H`: the compact image of
  -- `stdLevel ∖ H` in the components at `B` misses `1`, hence misses a box of neighbourhoods of
  -- `1`.
  obtain ⟨k, hk⟩ :
      ∃ k : B → ℕ, ∀ g ∈ stdLevel E n,
        (∀ w : B, g.atPlace w.val ∈ localCongruence n w.val (k w)) → g ∈ H := by
    let comp (g : Gf E n) (w : B) : GL n (LocField w.val) := g.atPlace w
    have h_closed : IsClosed (comp '' (stdLevel E n \ H)) :=
      ((isCompact_stdLevel.diff hH).image
        (continuous_pi fun w : B ↦ continuous_atPlace w.val)).isClosed
    -- An integral point that is `1` at every place of `B` is `1` at every place of `S`, since `w`
    -- or `star w` lies in `B`; so it lies in `stdLevel E n ⊓ trivialOn n S ≤ H`.
    have h_one : 1 ∉ comp '' (stdLevel E n \ H) := by
      rintro ⟨g, ⟨hg_int, hg_not⟩, hg_one⟩
      have hg_B (w : FinPlace E) (hw : w ∈ B) : g.atPlace w = 1 := congrFun hg_one ⟨w, hw⟩
      refine hg_not (hS ⟨hg_int, ?_⟩)
      suffices hg_S : ∀ w ∈ S, g.atPlace w = 1 by simpa [trivialOn] using hg_S
      intro w hw
      rcases hB w hw with hw_B | hw_star
      · exact hg_B w hw_B
      · grind [atPlace_star_eq_one_iff]
    obtain ⟨t, ht, h_box⟩ : ∃ t : (w : B) → Set (GL n (LocField w.val)),
        (∀ w : B, IsOpen (t w) ∧ (1 : (w : B) → GL n (LocField w.val)) w ∈ t w) ∧
        Set.univ.pi t ⊆ (comp '' (stdLevel E n \ H))ᶜ :=
      isOpen_pi_iff'.mp h_closed.isOpen_compl 1 h_one
    have h_exists_k (w : B) :
        ∃ m : ℕ, (localCongruence n w.val m : Set (GL n (LocField w.val))) ⊆ t w :=
      (eventually_localCongruence_subset ((ht w).1.mem_nhds (ht w).2)).exists
    choose k hk using h_exists_k
    refine ⟨k, fun g hg h_near ↦ ?_⟩
    by_contra hg_not
    exact h_box (fun w _ ↦ hk w (h_near w)) ⟨g, ⟨hg, hg_not⟩, rfl⟩
  -- A positive power of `∏ w ^ (k w + 1)` is principal, generated by `y`; take `𝔑 = N * y`.
  obtain ⟨m, hm, y, hy⟩ :
      ∃ m ≠ 0, ∃ y : 𝓞 E, (∏ w : B, w.val.asIdeal ^ (k w + 1)) ^ m = span {y} :=
    exists_ideal_pow_eq_span_singleton _
  have hy_mem (w : FinPlace E) : y ∈ w.asIdeal ↔ w ∈ B := by
    simp [← span_singleton_le_iff_mem, ← hy, prod_le, pow_le_iff, hm,
      IsMaximal.out.le_iff_eq ne_top', asIdeal_injective.eq_iff]
  have hy_val (w : B) : v (algebraMap E (LocField w.val) y) ≤ .exp (-(k w).succ) := by
    rw [v_algebraMap_eq_intValuation, intValuation_le_pow_iff_dvd, ← hy]
    exact (Finset.dvd_prod_of_mem (fun w' : B ↦ w'.val.asIdeal ^ (k w' + 1))
      (Finset.mem_univ w)).pow hm
  refine ⟨N * y, dvd_mul_right N y, fun w ↦ ?_, ?_⟩
  · -- The primes of `N * y` are those of `N` and those of `y`.
    simp [mul_mem_iff_mem_or_mem, hy_mem]
  · -- `invTransposeGL u` is the transpose of `u⁻¹`, so we show `u⁻¹ ∈ H`.
    intro u hu
    obtain ⟨-, hu_int, hu_cong⟩ : invTransposeGL u.val ∈ GU E n ∧ u.val ∈ intGL n (Ô E) ∧
        ∀ (i j : n) (w : FinPlace E),
          v ((invTransposeGL u.val).val i j w - (if i = j then (1 : 𝔸f E) else 0) w) ≤
            v (algebraMap (𝓞 E) (𝔸f E) N w) * v (algebraMap (𝓞 E) (𝔸f E) y w) := by
      simpa [levelGU, congruenceGL, Subgroup.ofDiv, Matrix.one_apply, exists_eq_mul_iff_v_le]
        using hu
    have h_int : u⁻¹ ∈ stdLevel E n := inv_mem (show u ∈ stdLevel E n from hu_int)
    refine inv_mem_iff.mp (hk _ h_int fun w ↦ ⟨mem_stdLevel_iff.mp h_int w, fun i j ↦ ?_⟩)
    calc v (((u⁻¹.atPlace w).val - 1) i j)
      _ ≤ v (algebraMap E (LocField w.val) N) * v (algebraMap E (LocField w.val) y) := by
        -- the entry of `u⁻¹` at `w` is that of `(u at w)⁻¹` only after unfolding `atPlace`
        simpa [← evalAt_apply, eq_comm, -coe_units_inv] using! hu_cong j i w
      _ ≤ .exp (-(k w).succ) := mul_le_of_le_one_of_le (coe_algebraMap_mem ..) (hy_val w)

end New.Variety

/-!
## Multiplicity-free sums of irreducible constituents with all jumps

`New.GaloisRep.IsSphericalAbove r R J w P` says three things at every place over `w`. The
representation `r` is unramified (crystalline above `ℓ`). `R` relates the multiplicity of each
integer in `J τ` to its multiplicity as a jump at `τ`. `P` kills geometric Frobenius. With
`R = OccursIn` the middle condition reads: every element of `J τ` occurs as a jump.
-/

section MultiplicityFreeSum

open Matrix New Period Metric Filter Submodule Polynomial

/-- Let `f` and `f'` be algebra maps from a product of matrix algebras `∏ M_{d i}(k)` to matrix
algebras, with `k` algebraically closed of characteristic `0`. If `f` kills no block unit
`piMatrixUnit i` (the matrix unit `E₀₀` in factor `i`, zero in the other factors) and every
`f' (piMatrixUnit i)` has trace `1`, then `f'` is a retract of `f`: some `B` with a left inverse `C`
satisfies `f z * B = B * f' z` for all `z`. -/
lemma New.exists_retract_of_trace_map_piMatrixUnit_eq_one {k N n : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n] {b : ℕ}
    {d : Fin b → ℕ} [∀ i : Fin b, NeZero (d i)] (f : PiMatrix k d →ₐ[k] Matrix N N k)
    (f' : PiMatrix k d →ₐ[k] Matrix n n k) (f_ne : ∀ i : Fin b, f (piMatrixUnit i) ≠ 0)
    (f'_trace : ∀ i : Fin b, (f' (piMatrixUnit i)).trace = 1) :
    ∃ (B : Matrix N n k) (C : Matrix n N k), C * B = 1 ∧ ∀ z : PiMatrix k d,
      f z * B = B * f' z := by
  -- The rank of an idempotent is its trace, so each block has rank `1` under `f'` and positive
  -- rank under `f`.
  refine exists_piMatrix_retract f f' fun i ↦ ?_
  -- `trace_of_idempotent`: the trace of an idempotent is its rank, and is `0` only for `0`.
  obtain ⟨h_trace', -⟩ := trace_of_idempotent (isIdempotentElem_map_piMatrixUnit f' i)
  obtain ⟨h_trace, h_zero_iff⟩ := trace_of_idempotent (isIdempotentElem_map_piMatrixUnit f i)
  have rank_one : (f' (piMatrixUnit i)).rank = 1 := mod_cast h_trace'.symm.trans (f'_trace i)
  have rank_ne_zero : (f (piMatrixUnit i)).rank ≠ 0 := fun h_rank ↦
    f_ne i (by rw [h_zero_iff, h_trace, h_rank, Nat.cast_zero])
  omega

/-- If the image of `s` spans the product of matrix algebras `∏ M_{d i}(k)`, then every diagonal
matrix lies in the span of the image of `s` under the block diagonal embedding, whose rows
`Σ i, Fin (d i)` are renumbered as `Fin (∑ i, d i)`. -/
lemma New.diagonal_mem_span_range_blockDiagonal {k G : Type} [Field k] [Monoid G] {b : ℕ}
    {d : Fin b → ℕ} (s : G →* PiMatrix k d) (s_span : span k (Set.range s) = ⊤)
    (v : Fin (∑ i, d i) → k) :
    diagonal v ∈ span k (Set.range fun g : G ↦
      (reindexAlgEquiv k k (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
        (s g)) := by
  let f' : PiMatrix k d →ₐ[k] Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) k :=
    (reindexAlgEquiv k k (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
  -- A diagonal matrix is block diagonal, so it is the image under `f'` of an element of the span.
  have h_block : f' (fun i ↦ diagonal fun x ↦ v (finSigmaFinEquiv ⟨i, x⟩)) = diagonal v := by
    simp [f']
  rw [show (Set.range fun g : G ↦ f' (s g)) = f'.toLinearMap '' Set.range s from
    Set.range_comp f'.toLinearMap s, span_image, s_span, ← h_block]
  exact mem_map_of_mem mem_top

/-- Let `ρ τ` be continuous representations of `Gal(Ω/E)` by matrices over `ℚ̄_ℓ = PadicAlgCl ℓ`
(`(ρ τ).rep`, rows indexed by `(ρ τ).Index`), one for each index `τ` of a finite type. Some
continuous representation `σ` with non-degenerate trace form has as trace the sum of the traces of
the `ρ τ`; it acts on the rows `Σ τ, (ρ τ).Index` of their block diagonal sum. -/
lemma New.GaloisRep.exists_continuous_isTraceNondeg_trace_eq_sum {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {E ι : Type} [Field E] [EmbeddedNumberField E] [Fintype ι] [DecidableEq ι]
    (ρ : ι → PadicRep Gal(Ω/E) ℓ) (ρ_cont : ∀ τ : ι, Continuous (ρ τ).rep) :
    ∃ σ : GalRep ℓ E (Σ τ : ι, (ρ τ).Index),
      Continuous σ ∧
      IsTraceNondeg σ ∧
      ∀ g : Gal(Ω/E), (σ g).val.trace = ∑ τ : ι, ((ρ τ).rep g).val.trace := by
  -- `ρ_sum g` is the block diagonal matrix with the blocks `ρ τ g`. Its trace satisfies all trace
  -- identities, so it is the trace of a semisimple `σ`.
  let ρ_sum : GalRep ℓ E (Σ τ : ι, (ρ τ).Index) := .toHomUnits
    (.comp blockDiagonalAlgHom.toRingHom.toMonoidHom (.pi fun τ ↦ (Units.coeHom _).comp (ρ τ).rep))
  obtain ⟨σ, σ_ss, σ_trace⟩ : ∃ σ : GalRep ℓ E (Σ τ : ι, (ρ τ).Index),
      IsTraceNondeg σ ∧ ∀ g : Gal(Ω/E), (σ g).val.trace = (ρ_sum g).val.trace :=
    exists_rep_of_trace_identities fun _ h_vanish ↦ h_vanish ρ_sum
  replace σ_trace (g : Gal(Ω/E)) : (σ g).val.trace = ∑ τ, ((ρ τ).rep g).val.trace := by
    simp [σ_trace, ρ_sum, trace_blockDiagonal']
  refine ⟨σ, σ_ss.continuous_of_trace ?_, σ_ss, σ_trace⟩
  simp only [σ_trace]
  fun_prop

/-- Let `s` be a homomorphism from `Gal(Ω/E)` to a product `∏ᵢ M_{d i}(ℚ̄_ℓ)` of matrix algebras,
and let `f` and `f'` be `ℚ̄_ℓ`-algebra maps out of this product with `σ = f ∘ s`, where `f'` lands
in square matrices of size `∑ i, d i`. Suppose each `f' (piMatrixUnit i)` has trace `1`, where
`piMatrixUnit i` is the matrix unit `E₀₀` in factor `i` and zero elsewhere. If `u` is not a
Hodge–Tate jump at `γ` of the representation `f' ∘ s` restricted to the decomposition group of `A`,
then it is not a jump at `γ` of `σ` restricted to that group. -/
lemma New.GaloisRep.jump_eq_zero_of_jump_eq_zero_of_trace_eq_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E m : Type} [Field E] [EmbeddedNumberField E] [Fintype m] [DecidableEq m] {b : ℕ}
    {d : Fin b → ℕ} [∀ i : Fin b, NeZero (d i)] {σ : GalRep ℓ E m}
    {s : Gal(Ω/E) →* PiMatrix (PadicAlgCl ℓ) d}
    (f : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ] Matrix m m (PadicAlgCl ℓ))
    (f' : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ]
      Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) (PadicAlgCl ℓ))
    (hf : ∀ g : Gal(Ω/E), f (s g) = (σ g).val)
    (f'_trace : ∀ i : Fin b, (f' (piMatrixUnit i)).trace = 1) {A : ClosurePlace}
    [PadicPlaceEmbedding E A ℓ] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    (h_jump : jump (decompRep (.toHomUnits (.comp f' s) : GalRep ℓ E (Fin (∑ i, d i))) A) γ u = 0) :
    jump (decompRep σ A) γ u = 0 := by
  -- Let `r = f' ∘ s`. As `r` has no jump `u`, a period map `ψ` of `σ` vanishes on the images of all
  -- intertwiners from `r` to `σ`, and these images span.
  let r : GalRep ℓ E (Fin (∑ i, d i)) := .toHomUnits (.comp f' s)
  rw [jump_eq_zero_iff] at h_jump ⊢
  intro ψ hψ
  refine ψ.ext fun v ↦ ?_
  let I (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) :
      Matrix _ (Fin (∑ i, d i)) (PadicAlgCl ℓ) :=
    intertwiner f f' fun _ ↦ vecMulVec (f (piMatrixUnit i 0 c) *ᵥ v) (Pi.single x 1)
  have I_equiv (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) :
      ∀ᶠ g in nearOne (decompGroup Gal(Ω/E) A), ∀ y : Fin (∑ i, d i) → PadicAlgCl ℓ,
        (I i c x).toLin' (decompRep r A g y) = decompRep σ A g ((I i c x).toLin' y) := by
    simp [I, r, ← hf, ← mul_intertwiner]
  -- `ψ` after an intertwiner `I i c x` from `r` to `σ` is a period map of `r`, hence `0`.
  have ψ_I (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) (y : Fin (∑ i, d i) → PadicAlgCl ℓ) :
      ψ (I i c x *ᵥ y) = 0 :=
    LinearMap.congr_fun
      (h_jump _ (hodgeTateMaps.pull (I i c x).toLin' (I_equiv i c x) ⟨ψ, hψ⟩).prop) y
  have v_eq : ∑ i, ∑ c, ∑ x, I i c x *ᵥ f' (piMatrixUnit i c) *ᵥ Pi.single x 1 = v := by
    -- Each term is `f' (piMatrixUnit i) x x • f (piMatrixUnit i c c) *ᵥ v`. The sum over `x` is the
    -- trace `1`, and the units `piMatrixUnit i c c` add up to `1`.
    have term_eq (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) :
        I i c x *ᵥ f' (piMatrixUnit i c) *ᵥ Pi.single x 1 =
          f' (piMatrixUnit i) x x • f (piMatrixUnit i c c) *ᵥ v := by
      simp [I, -mulVec_single, intertwiner_mul_piMatrixUnit, mul_vecMulVec, vecMulVec_mul,
        vecMulVec_mulVec, ← map_mul, ← Pi.single_mul]
    simp [-mulVec_single, term_eq, ← Finset.sum_smul,
      fun i ↦ show ∑ x, f' (piMatrixUnit i) x x = 1 from f'_trace i, ← sum_mulVec, ← map_sum,
      sum_piMatrixUnit]
  simp only [← v_eq, map_sum, ψ_I, Finset.sum_const_zero, LinearMap.zero_apply]

/-- Suppose that for each embedding `τ` there is a continuous `ρ` which, at `F`-almost all places
`w`, is unramified or crystalline, has every member of `J τ` among its jumps at `τ`, and has
geometric Frobenius killed by `P w`. (`Set.indicator {τ} J` is `J τ` at `τ` and the empty multiset,
no condition, elsewhere.) Then there is one continuous `r` such that (a) every diagonal matrix is
in the span of its image, and (b) the same conditions hold at `F`-almost all `w`, with the jumps
`J τ` at all `τ` at once. -/
lemma New.GaloisRep.exists_rep_span_diagonal {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E]
    [EmbeddedNumberField E] (F : Filter (FinPlace E)) (J : (E →+* ℂ) → Multiset ℤ)
    (P : FinPlace E → (PadicAlgCl ℓ)[X])
    (h_each : ∀ τ : E →+* ℂ, ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w in F, IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ} J) w (P w)) :
    ∃ (b : ℕ) (r : GalRep ℓ E (Fin b)),
      Continuous r ∧
      -- (a)
      (∀ v : Fin b → PadicAlgCl ℓ,
        diagonal v ∈ span (PadicAlgCl ℓ) (Set.range fun g : Gal(Ω/E) ↦ (r g).val)) ∧
      -- (b)
      ∀ᶠ w in F, IsSphericalAbove r OccursIn J w (P w) := by
  classical
  -- Let `σ` be semisimple with the trace of the sum of the `ρ τ`; the clauses pass to `σ` by
  -- `local_clauses_of_trace_limit`. Take for `r` the sum of the distinct irreducible constituents
  -- of `σ`, each once: a retract of `σ`, in which all the jumps of `σ` still occur.
  choose ρ ρ_cont hρ using h_each
  obtain ⟨σ, σ_cont, σ_ss, σ_trace⟩ := exists_continuous_isTraceNondeg_trace_eq_sum ρ ρ_cont
  -- By Wedderburn, `σ = f ∘ s`, where the image of `s` spans a product of matrix algebras and `f`
  -- kills no block unit `piMatrixUnit i`.
  obtain ⟨b, d, d_ne_zero, s, f, f_ne, s_span, hf : ∀ g : Gal(Ω/E), f (s g) = (σ g).val⟩ :=
    exists_wedderburn _ (MonoidHom.id Gal(Ω/E)) σ_ss.hasSemiprimeSpan ⟨by simp⟩
  -- `f'` is the block diagonal embedding of the product.
  let f' : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ]
      Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) (PadicAlgCl ℓ) :=
    (reindexAlgEquiv _ (PadicAlgCl ℓ) (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
  have f'_trace (i : Fin b) : trace (f' (piMatrixUnit i)) = 1 := by
    simp +contextual [f', -coe_reindexAlgEquiv, Fintype.sum_eq_single i, trace_blockDiagonal']
  -- Each factor occurs in `f` and occurs once in `f'`, so `f'` is a retract of `f`.
  obtain ⟨incl, proj, h_proj_incl, h_incl⟩ :=
    exists_retract_of_trace_map_piMatrixUnit_eq_one f f' f_ne f'_trace
  let r : GalRep ℓ E (Fin (∑ i, d i)) := .toHomUnits (.comp f' s)
  have intertwine (g : Gal(Ω/E)) : (σ g).val * incl = incl * (r g).val :=
    (congrArg (· * incl) (hf g).symm).trans (h_incl (s g))
  refine ⟨_, r, .of_coeHom_comp ?_, diagonal_mem_span_range_blockDiagonal s s_span, ?_⟩
  · -- `r g = proj * σ g * incl`
    refine .congr (f := fun g ↦ proj * ((σ g).val * incl)) (by fun_prop) fun g ↦ ?_
    simp [intertwine, ← proj.mul_assoc, h_proj_incl]
  -- Fix `w` where the clauses hold for every `ρ τ`, and a place `A` over `w`.
  filter_upwards [eventually_all.mpr hρ] with w h_spherical A hA
  -- The clauses for each `ρ τ` at `A`.
  have hρ_at (τ : E →+* ℂ) :
      IsGoodAt (ρ τ).rep A ∧
      JumpsRelAt (ρ τ).rep A OccursIn (Set.indicator {τ} J) ∧
      ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ → PolyKillsAt (ρ τ).rep A s (P w) :=
    h_spherical τ hA
  choose hρ_good hρ_jumps hρ_poly using hρ_at
  -- The clauses for `σ`, by `local_clauses_of_trace_limit` for a family with one member: an element
  -- of `J τ` is a jump of `ρ τ`, so the sum of the multiplicities is not `0`.
  have σ_limit : IsTraceLimit σ A (pure ()) 1 fun _ ↦ ρ :=
    { continuous_limit := σ_cont
      isTraceNondeg := σ_ss
      continuous_approx := fun _ ↦ ρ_cont
      isGoodAt_approx := fun _ τ ↦ hρ_good τ
      finite_or_hasJumpsAt := .inl inferInstance
      tendstoUniformly_trace := by simp [σ_trace, tendstoUniformly_iff] }
  obtain ⟨σ_good, (σ_jump : JumpsRelAt σ A OccursIn J), σ_poly⟩ :=
    local_clauses_of_trace_limit σ_limit (R := OccursIn) (J := J) (fun _ τ ↦ hρ_jumps τ)
    fun τ u x n h_occ h_tendsto hu_count hn_zero ↦ by
      have h_count_ne : (Set.indicator {τ} J τ).count u ≠ 0 := by simpa using hu_count
      -- the limit `n = 0` is the sum of the natural numbers `x () τ'`, so each of them is `0`
      have hx_zero : x () τ = 0 := by simp_all [Tendsto, ← Nat.cast_sum]
      exact h_occ () τ h_count_ne hx_zero
  -- Finite type and killing polynomials pass to the retract `r`.
  obtain ⟨(r_finite : IsFiniteTypeAt σ A → IsFiniteTypeAt r A), -, r_poly⟩ :=
    local_clauses_of_retract (A := A) (c := 1) (i := 1) (φ := .id _) (hi := by simp) (hφ := by simp)
      (hφ_open := .id) (hS := univ_mem) (h_comm := fun g _ ↦ intertwine g) (hP := h_proj_incl)
  replace r_poly (s : Gal(Ω/E)) (Q : (PadicAlgCl ℓ)[X]) :
      PolyKillsAt σ A s Q → PolyKillsAt r A s Q :=
    r_poly s ⟨⟩
  refine ⟨?_, ?_, fun s hs ↦ ?_⟩
  · obtain ⟨σ_finite, σ_inertia⟩ := (isGoodAt_iff ..).mp σ_good
    exact (isGoodAt_iff ..).mpr ⟨r_finite σ_finite, fun s hs ↦ r_poly s _ (σ_inertia s hs)⟩
  · -- A jump of `σ` is a jump of its retract `r`.
    intro L γ g hg u hu
    exact mt (jump_eq_zero_of_jump_eq_zero_of_trace_eq_one f f' hf f'_trace) (σ_jump hg u hu)
  · refine r_poly s _ (σ_poly .refl (fun _ τ ↦ ⟨.refl, hρ_poly τ s hs⟩) ?_)
    simp [σ_trace, Finset.mul_sum, tendstoUniformly_iff]

end MultiplicityFreeSum

/-! ## The Hodge–Tate cocharacter and the Zariski closure of the image -/

section HodgeTateCocharacter

open Finset Matrix LaurentPolynomial

/-- Let `p` be a prime, `x i ∈ ℂ_p` and `κ i` integers. The absolute Galois group `G_p = Gp p` of
`ℚ_p` (that is, Gal(Q̄_p/Q_p)) acts on `ℂ_p` by `g • ·`, and `χ = cyclotomicGp` is its p-adic
cyclotomic character. If a polynomial `F` over `ℂ_p` vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all
`g ∈ G_p` near `1`, then `F` vanishes at `(T ^ (κ i) x i)_i` in the Laurent polynomials over
`ℂ_p`. -/
lemma New.Period.aeval_cocharacter_eq_zero {p : ℕ} [ThePrime p] {n : Type _} [Fintype n] (κ : n → ℤ)
    (x : n → ℂ_[p]) (F : MvPolynomial n ℂ_[p])
    (h : ∀ᶠ g : Gp p in nhds 1, F.aeval (fun i : n ↦ (cyclotomicGp g ^ (-κ i)).val • g • x i) = 0) :
    F.aeval (fun i : n ↦ T (κ i) * C (x i)) = 0 := by
  -- View `F` as the vector of its coefficients, indexed by its monomials `ν`. The vectors that
  -- vanish at the twisted translates form a space `W` stable under the twisted Galois action, so
  -- by `le_of_hodgeTate_stable` it suffices to treat vectors of pure weight.
  suffices h_sum : ∑ ν : F.support, F.coeff ν • ∏ i, (T (κ i) * C (x i)) ^ ν.1 i = 0 by
    simpa only [F.aeval_def, F.eval₂_eq', ← F.support.sum_coe_sort, ← Algebra.smul_def] using h_sum
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup (Gp p), (V : Set (Gp p)) ⊆ {g : Gp p | ∑ ν : F.support,
      F.coeff ν • ∏ i, ((cyclotomicGp g ^ (-κ i)).val • g • x i) ^ ν.1 i = 0} :=
    NonarchimedeanGroup.is_nonarchimedean _ <| show ∀ᶠ g in nhds 1, _ by
      simpa only [F.aeval_def, F.eval₂_eq', ← F.support.sum_coe_sort, ← Algebra.smul_def] using h
  -- `u ν` is the weight of the monomial `ν`; `W` consists of the vectors that vanish at the
  -- translates by all `g` in the open subgroup `V`, and `W'` of those that vanish at `T ^ κ * x`.
  let u (ν : F.support) : ℤ := ∑ i, ν.1 i * κ i
  let W : Submodule ℂ_[p] (F.support → ℂ_[p]) := (of fun (ν : F.support) (g : V) ↦
    ∏ i, ((cyclotomicGp g ^ (-κ i)).val • (g : Gp p) • x i) ^ ν.1 i).vecMulLinear.ker
  let W' : Submodule ℂ_[p] (F.support → ℂ_[p]) := (Fintype.linearCombination ℂ_[p]
    fun ν : F.support ↦ ∏ i, (T (κ i) * C (x i)) ^ ν.1 i).ker
  have hF : (fun ν : F.support ↦ F.coeff ν) ∈ W := funext fun g ↦ hV g.prop
  refine le_of_hodgeTate_stable le_rfl u W W'
    (fun a ha ↦ ?_) (fun v ν hv _hv_int h_supp _hv_one _hv_fix ↦ ?_) hF
  · -- Stability: for `k ∈ V`, apply `k` to the equation of `W` at `k⁻¹ * g`.
    filter_upwards [V.mem_nhds_one] with k hk
    refine LinearMap.mem_ker.mpr (funext fun g ↦ ?_)
    have zpow_sum (f : n → ℤ) : cyclotomicGp k ^ ∑ i, f i = ∏ i, cyclotomicGp k ^ f i := by
      simpa [-map_prod] using map_prod (zpowersHom _ (cyclotomicGp k)) (.ofAdd ∘ f) univ
    -- `h_at`: the equation of `W` for `a` at `k⁻¹ * g`, with `k` applied to both sides.
    have h_at := congrArg (k • ·) (congrFun (LinearMap.mem_ker.mp ha) (⟨k, hk⟩⁻¹ * g))
    simpa [u, mul_pow, smul_smul, smul_prod', dotProduct, _root_.zpow_mul', vecMul, smul_sum,
      zpow_sum, mul_zpow, smul_pow, prod_smul, smul_comm k, prod_mul_distrib] using h_at
  · -- For `v` of pure weight `u ν`, the equation of `W'` is that of `W` at `1`, times `T (u ν)`.
    have h_one : ∑ l, (v l : ℂ_[p]) * ∏ i, x i ^ (l : n →₀ ℕ) i = 0 := by
      simpa [vecMul, dotProduct] using congrFun (LinearMap.mem_ker.mp hv) 1
    calc ∑ l, (v l : ℂ_[p]) • ∏ i, (T (κ i) * C (x i)) ^ (l : n →₀ ℕ) i
        = ∑ l, ((v l : ℂ_[p]) * ∏ i, x i ^ (l : n →₀ ℕ) i) • T (u ν) := by
          refine sum_congr rfl fun l _ ↦ ?_
          rcases h_supp l with hl | hl
          · simp [← hl, u, T, C, -single_eq_C_mul_T]
          · simp [hl]
      _ = 0 := by rw [← sum_smul, h_one, zero_smul]

end HodgeTateCocharacter

end GrhPort6

-- Lib.Cohomology.PointClass.LinearIndependence
section GrhPort7

/-!
# The Hodge–Tate map keeps classes of points on a projective variety linearly independent

Let `k` be an algebraically closed field with a map to `Q̄_p`, and let `Y` be a projectively
embedded scheme whose points over `k`-algebras (`New.Variety.algPointsOf`; `PointsIn Y A` is the set
of points of `Y` with values in a `k`-algebra `A`, and `structureMap` is the map `k ⟶ A`) are
covered by charts with `d` étale coordinates (`New.Variety.HasAtlas`). The Hodge–Tate map
`New.Variety.hodgeTateMap d` sends the distinct classes of `k`-points of `Y` to linearly independent
elements.

* `New.Variety.linearIndepOn_hodgeTateMap_pointClass`: the main result.
* `New.Variety.exists_map_separating_class`: for a `k`-point `z₀` and finitely many other points, a
  map `j` to `Y` whose pull-back kills the classes that differ from that of `z₀` and keeps the
  Hodge–Tate image of the class of `z₀` non-zero.

The map `j` is an open part of the graph of a linear projection of the component of `z₀` to
projective space, chosen by Noether normalisation (`New.Variety.exists_generic_chart`,
`New.Variety.exists_etale_projection`). Over a suitable `k`-point `Q` of projective space the
projection is étale and its fibre consists of points with the class of `z₀`. Pull-back along the
projection is injective and the Hodge–Tate image of the class of `Q` is non-zero, so the Hodge–Tate
image of the class of `z₀` is non-zero too.

Notions from other files:
* `New.Variety.pointClass d z`: the class of the `k`-point `z` in the Hodge cohomology of degree
  `d`.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates of the point `x`
  for the embedding `L`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`, that is, `v` lies on the cone cut out at `g`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values `evalForms Λ g` of the linear
  forms `Λ j` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.EtaleChart d X`: a `k`-algebra `c.coordRing` with `d` étale coordinates and a point
  `c.point` of `X` with values in `c.coordRing`, whose images `c.locus` (the points
  `X.map φ c.point`) make its spectrum an open subfunctor of `X`.

## Relation to the literature

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
This file proves only that the Hodge–Tate images of the distinct point classes are linearly
independent, without duality or a trace map. Non-vanishing on projective space is imported
(`New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`) and carried to a smooth projective variety
by transfer along a finite linear projection. Source: Faltings, p-adic Hodge theory, JAMS 1 (1988)
(compatibility with traces and cycle classes); for transfer, Suslin–Voevodsky, Singular homology of
abstract algebraic varieties, Invent. Math. 123 (1996), §§4–6.
-/

open CategoryTheory Function CommAlgCat New.Variety CutsOutLocus IsCoordsWithUnit projSpace
  MvPolynomial Finset RingHom Fin CommAlg IsLocalization Away Field Submodule Algebra Ideal
  EtaleChart CartesianMonoidalCategory MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

/-- The chart `c` with coordinates `w`, embedded in a field by `κ`, is a generic point of the
component of the `k`-point `z` (coordinates `v`), with a Noether normalisation `Λ` of `κ ∘ w`. -/
structure New.Variety.IsGenericChart {k : Type} [Field k] {R : CommRingCat} [Algebra R k]
    {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    (z : PointsIn Y (of k k)) (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F]
    [Algebra k F] (κ : c.coordRing ⟶ of k F) (w : ι → c.coordRing) {n : ℕ}
    (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1) (v : ι → k) : Prop where
  /-- `κ` is injective. -/
  injective : Function.Injective κ
  /-- `w` are homogeneous coordinates of the point of the chart, with a unit entry. -/
  isCoordsWithUnit_point : IsCoordsWithUnit L c.point w
  /-- The form `Λ 0` takes the value `1` at `w`. -/
  evalForms_zero : evalForms Λ w 0 = 1
  /-- `Λ` is a Noether normalisation of the image of `w` in the field. -/
  isNoetherNormalization : IsNoetherNormalization Λ (κ ∘ w)
  /-- `v` are homogeneous coordinates of `z`, with a unit entry. -/
  isCoordsWithUnit_z : IsCoordsWithUnit L z v
  /-- `z` lies on the cone of the generic point. -/
  isHomogeneousSolution : IsHomogeneousSolution k (κ ∘ w) v

/-- Let `k` be a field of characteristic zero and an `R`-algebra, and let `Y` be a scheme over
`Spec R` with an atlas of dimension `d` on its points (`HasAtlas`), projectively embedded by the
line bundle `L` with sections indexed by the finite type `ι` (`IsProjEmbedding`, which includes
that `Y → Spec R` is proper). For every `k`-point `z` of `Y` there are an étale chart `c`, a field
extension `F` of `k` with a map `κ : c.coordRing ⟶ F`, coordinates `w : ι → c.coordRing`, linear
forms `Λ 0`, …, `Λ n` over `k` in the variables `ι` and coordinates `v : ι → k` of `z` with
`IsGenericChart L z c κ w Λ v`: the map `κ` is a generic point of a component of `Y` containing
`z`, and `Λ` is a Noether normalisation of `κ ∘ w`. -/
lemma New.Variety.exists_generic_chart {k : Type} [Field k] [CharZero k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] (z : PointsIn Y (of k k)) :
    ∃ (c : EtaleChart d (algPointsOf k R Y)) (F : Type) (_ : Field F) (_ : Algebra k F)
      (κ : c.coordRing ⟶ of k F) (w : ι → c.coordRing) (n : ℕ)
        (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1)
      (v : ι → k), IsGenericChart L z c κ w Λ v := by
  obtain ⟨a, ζ, w₀, rfl, hw₀⟩ := exists_chart_coords (d := d) L z (toIsField _)
  -- `a.coordRing` is reduced and noetherian: a minimal prime `q` below `ζ` is the annihilator of
  -- some `γ`.
  have h_reduced : IsReduced a.coordRing := isReduced_of_etale a.etale
  have h_noetherian : IsNoetherianRing a.coordRing := FiniteType.isNoetherianRing k a.coordRing
  have h_ker_prime : (ker ζ.hom').IsPrime := ker_isPrime ζ.hom'
  obtain ⟨q, hq, hζ⟩ : ∃ q ∈ (colon (⊥ : Ideal a.coordRing) {1}).minimalPrimes, q ≤ ker ζ.hom' :=
    exists_minimalPrimes_le fun x hx ↦ by simp_all
  have h_q_prime : q.IsPrime := Ideal.IsMinimalPrime.isPrime hq
  obtain ⟨γ, hγ⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hq
  obtain ⟨ψ, hψ⟩ : ∃ ψ : a.coordRing →ₐ[k] q.ResidueField, q = ker ψ :=
    ⟨algHom .., q.ker_algebraMap_residueField.symm⟩
  have hψ_iff (x : a.coordRing) : ψ x = 0 ↔ x * γ = 0 := by simpa [hψ] using Ideal.ext_iff.mp hγ x
  rw [hψ] at hζ
  have ⟨_, i, hi⟩ := hw₀
  have h_ψw_ne : (fun i : ι ↦ ψ (w₀ i)) ≠ 0 := ne_iff.mpr ⟨i, (hi.map ψ).ne_zero⟩
  obtain ⟨n, Λ, hΛ_ne, hΛ⟩ := exists_isNoetherNormalization (k := k) h_ψw_ne
  -- Invert `β`, the product of `γ` and the value of `Λ 0`. Neither factor is in `q` (`γ * γ ≠ 0`),
  -- so `ψ` factors through a map `κ`, which is injective since inverting `γ` kills `q`.
  let β : a.coordRing := γ * evalForms Λ w₀ 0
  have hψγ : ψ γ ≠ 0 := by simpa [hψ_iff, ← sq] using hψ_iff 1
  have h_unit_β : IsUnit (ψ β) := by simp [β, comp_aeval_apply, hΛ_ne, hψγ]
  obtain ⟨κ, hκψ⟩ : ∃ κ : of k (Localization.Away β) ⟶ of k q.ResidueField,
      toAway β ≫ κ = ofHom ψ := (exists_toAway_comp_iff β (ofHom ψ)).mpr h_unit_β
  cases hκψ
  have h_unit_γ : IsUnit (algebraMap a.coordRing (Localization.Away β) γ) :=
    isUnit_of_dvd β ⟨_, rfl⟩
  have hκ : Function.Injective κ :=
    injective_of_map_algebraMap_zero (M := .powers β) _ κ.hom'.toRingHom fun r hr ↦
      h_unit_γ.mul_right_cancel (by rw [← map_mul, (hψ_iff r).mp hr, map_zero, zero_mul])
  -- The value of `Λ 0` is now a unit `u`; divide the coordinates by it.
  let u : (Localization.Away β)ˣ := (isUnit_of_dvd β (Dvd.intro_left γ rfl)).unit
  let w : ι → Localization.Away β := u⁻¹ • toAway β ∘ w₀
  have hw : IsCoordsWithUnit L (a.away β).point w := hw₀.map_unit_smul (toAway β) u⁻¹
  have hw₁ : evalForms Λ w 0 = 1 := by
    simp only [w, Units.smul_def]
    rw [evalForms_smul, evalForms_map]
    exact u.inv_mul
  -- In the residue field the old and the new coordinates differ by a unit `t`.
  obtain ⟨t, ht⟩ : ∃ t : (of k q.ResidueField)ˣ, t • κ ∘ w = κ ∘ toAway β ∘ w₀ :=
    (hw.comp κ).exists_unit_smul_eq ((hw₀.comp _).comp κ)
  have hΛw : IsNoetherNormalization Λ (κ ∘ w) := by
    rw [← inv_smul_smul t (κ ∘ w), ht]
    exact hΛ t⁻¹
  have h_cone : IsHomogeneousSolution k (κ ∘ w) (κ ∘ toAway β ∘ w₀) := by
    rw [← ht]
    exact IsHomogeneousSolution.smul (AlgHom.id k _) _ .refl
  exact ⟨a.away β, q.ResidueField, inferInstance, inferInstance, κ, w, n, Λ, ζ ∘ w₀, hκ, hw, hw₁,
    hΛw, hw₀.comp ζ, .of_ker _ _ hζ h_cone⟩

/-- If `Λ` is a Noether normalisation of the image of `w` in a field and `Λ 0` is `1` at `w`, then
the values of `Λ 1`, …, `Λ n` at `w` are algebraically independent. -/
lemma New.Variety.injective_aeval_of_isNoetherNormalization {k A F ι : Type} [Field k] [CommRing A]
    [Algebra k A] [Field F] [Algebra k F] (κ : A →ₐ[k] F) {w : ι → A} {n : ℕ}
    {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1} (hw₁ : evalForms Λ w 0 = 1)
    (hΛ : IsNoetherNormalization Λ (κ ∘ w)) :
    Function.Injective (aeval (R := k) (evalForms Λ w ∘ succ)) := by
  refine algebraicIndependent_iff.mpr fun P hP ↦ ?_
  obtain ⟨h_indep, -⟩ := hΛ
  -- Homogenise the relation `P` to a form `G`, which agrees with `P` wherever `X 0` is `1`.
  obtain ⟨G, hG, h_eval⟩ : ∃ G : MvPolynomial (Fin (n + 1)) k,
      G.IsHomogeneous (rename succ P).totalDegree ∧
      ∀ {B : Type} [CommRing B] [Algebra k B] (φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] B),
        φ (X 0) = 1 → φ G = φ (rename succ P) :=
    exists_homogenization (isHomogeneous_X k 0) (P.rename succ) le_rfl
  have hGw : aeval (evalForms Λ (κ ∘ w)) G = 0 := by
    rw [evalForms_map, Function.comp_def, ← comp_aeval_apply]
    simp [aeval_rename, h_eval, hw₁, hP]
  -- By `hΛ` the form `G` is zero; setting `X 0 = 1` in it gives back `P`.
  simpa [h_eval, comp_def, bind₁_rename] using
    h_indep.map (aeval (cons (1 : MvPolynomial (Fin n) k) X)) hG hGw

/-- The fibre of a linear projection over a general point lies in a given open set. Let `L` embed
`Y` (over `Spec R`) in projective space, and let the field point `η` of `Y` have `L`-coordinates
`κ ∘ w`, where `κ` embeds `A` in a field. Let `Λ 0` be `1` at `w`, and let every non-zero element of
`A` be a root of a polynomial over `k[X₁, …, Xₙ]` (`Xᵢ` acting as `Λ i` at `w`) with non-zero
constant term. If an open `V` contains `η`, then for some `q`, every field point `x` of `Y` lies in
`V` when its `L`-coordinates `v` lie on the cone of `κ ∘ w` (homogeneous polynomials vanishing at
`κ ∘ w` vanish at `v`) and satisfy `Λ v = [1 : q]`. -/
lemma New.Variety.exists_fibre_mem_of_isOpenSubfunctor {k : Type} [Field k] [CharZero k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type}
    [Finite ι] {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {A : CommAlg k} {F : Type}
    [Field F] [Algebra k F] {κ : A ⟶ of k F} (hκ : Function.Injective κ) {w : ι → A} {n : ℕ}
    {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1} (hw₁ : evalForms Λ w 0 = 1)
    (h_root : ∀ r : A, r ≠ 0 → ∃ P : Polynomial (MvPolynomial (Fin n) k),
      P.coeff 0 ≠ 0 ∧ P.eval₂ (aeval (R := k) (evalForms Λ w ∘ succ)).toRingHom r = 0)
    {η : PointsIn Y (of k F)} (hη : IsCoordsWithUnit L η (κ ∘ w))
    {V : Subfunctor (algPointsOf k R Y)} (hV : IsOpenSubfunctor V) (hηV : η ∈ V.obj (of k F)) :
    ∃ q : Fin n → k, ∀ K : CommAlg k, IsField K → ∀ (x : PointsIn Y K) (v : ι → K),
      IsHomogeneousSolution k (κ ∘ w) v → evalForms Λ v = structureMap ∘ Fin.cons 1 q →
      IsCoordsWithUnit L x v → x ∈ V.obj K := by
  -- Where some polynomial `b` is a unit, the cone lies in `V`; take a relation `P` of `b(w)`.
  obtain ⟨b, hb, h_unit⟩ := hη.exists_mem_open_of_isUnit hV hηV
  have hbw : aeval w b ≠ 0 := by simpa [← hκ.ne_iff, comp_aeval_apply, comp_def] using hb
  obtain ⟨P, hP₀, hP⟩ := h_root (aeval w b) hbw
  obtain ⟨q, hq⟩ : ∃ q : Fin n → k, MvPolynomial.eval q (P.coeff 0) ≠ 0 := by
    contrapose! hP₀
    exact MvPolynomial.funext (by simpa using hP₀)
  refine ⟨q, fun K hK x v hv hΛv hx ↦ ?_⟩
  let h_field : Field K := hK.toField
  -- Homogenised by `Λ 0`, the relation `P(b)` gives a form `G` with its value wherever `Λ 0` is `1`
  -- (`h_eval`); `G` vanishes at `w`, hence at `v`. If `b` vanished at `v`, so would the constant
  -- term of `P` at `q`.
  obtain ⟨G, hG, h_eval⟩ :=
    exists_homogenization (Λ 0).prop (P.eval₂ (bind₁ (Λ ·.succ)).toRingHom b) le_rfl
  have hGw : aeval w G = 0 := by
    simpa [h_eval, hw₁, P.eval₂_eq_sum_range, aeval_bind₁ w, comp_def, evalForms] using hP
  have hGκw : aeval (κ ∘ w) G = 0 := (IsHomogeneousSolution.refl.map κ.hom') hG hGw
  have hbv : aeval v b ≠ 0 := by
    intro hbv
    have hGv : aeval v G = algebraMap k K (MvPolynomial.eval q (P.coeff 0)) := by
      simp [aeval_bind₁ v, h_eval, hbv, congrFun hΛv, ← comp_def, aeval_algebraMap_apply,
        P.eval₂_eq_sum_range, sum_range_succ']
    exact hq ((map_eq_zero _).mp (hGv.symm.trans (hv hG hGκw)))
  obtain ⟨x', hx'V, hx'⟩ : ∃ z ∈ V.obj K, IsCoordsWithUnit L z v := h_unit hv (.mk0 _ hbv)
  rwa [← hx'.ext hx]

/-- Let `w` be coordinates, with a unit entry, of the point of the chart `c`, and `κ` a map of its
ring to a field. The values `κ r` lie in any intermediate field `M` that contains every `κ (w i)`:
the point of `c` over the field comes from a point of `c` over `M`. -/
lemma New.Variety.EtaleChart.apply_mem_of_coords_mem {k : Type} [Field k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι]
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F] [Algebra k F]
      {κ : c.coordRing ⟶ of k F}
    {w : ι → c.coordRing} (hw : IsCoordsWithUnit L c.point w) (M : IntermediateField k F)
    (h_mem : ∀ i : ι, κ (w i) ∈ M) (r : c.coordRing) : κ r ∈ M := by
  have hg : IsCoordsWithUnit L (PointsIn.map κ c.point) (κ ∘ w) := hw.comp κ
  -- Where a polynomial `b`, non-zero at `κ ∘ w`, is a unit, the cone gives points of `c`.
  obtain ⟨b, hb, h_lift⟩ := hg.exists_mem_open_of_isUnit c.isOpenSubfunctor ⟨_, rfl⟩
  -- The coordinates read in `M` lie on the cone and make `b` a unit, so they come from a point `φ`
  -- of `c` over `M`.
  let v : ι → M := fun i ↦ ⟨κ (w i), h_mem i⟩
  have h_unit : IsUnit (aeval v b) := by
    simpa [v, ← map_ne_zero M.val, comp_aeval_apply, comp_def] using hb
  obtain ⟨z, ⟨⟨φ⟩, rfl⟩, hφ⟩ : ∃ z ∈ c.locus.obj (of k M), IsCoordsWithUnit L z v :=
    h_lift (.of_ker M.val 1 (by simp) .refl) h_unit
  -- `φ` followed by `M → F` and `κ` both give the point with coordinates `κ ∘ w`.
  have hφκ : φ ≫ ofHom M.val = κ := c.injective (of k F) <| by
    simp only [Functor.map_comp_apply]
    exact (hφ.comp (ofHom M.val)).ext hg
  rw [← hφκ]
  exact (φ.hom' r).prop

/-- `U` is an étale projection chart for `Λ` on the cone of `g`: its étale coordinates are the
values of `Λ 1`, …, `Λ n`, and it contains the field points of the cone over `[1 : q]`. -/
structure New.Variety.IsEtaleProjection {k : Type} [Field k] {R : CommRingCat} [Algebra R k]
    {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    {F : Type} [Field F] [Algebra k F] (g : ι → F) {n : ℕ}
    (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1) (U : EtaleChart n (algPointsOf k R Y))
    (w' : ι → U.coordRing) (q : Fin n → k) : Prop where
  /-- `w'` are homogeneous coordinates of the point of `U`, with a unit entry. -/
  isCoordsWithUnit : IsCoordsWithUnit L U.point w'
  /-- `w'` lies on the cone cut out by the homogeneous equations of `g`. -/
  isHomogeneousSolution : IsHomogeneousSolution k g w'
  /-- The form `Λ 0` takes the value `1` at `w'`. -/
  evalForms_zero : evalForms Λ w' 0 = 1
  /-- The étale coordinates of `U` are the values of `Λ 1`, …, `Λ n` at `w'`. -/
  coordinate_eq : U.coordinate = evalForms Λ w' ∘ succ
  /-- `U` contains the field points on the cone of `g` that `Λ` sends to `[1 : q]`. -/
  mem_locus : ∀ K : CommAlg k, IsField K → ∀ (x : PointsIn Y K) (v : ι → K),
    IsHomogeneousSolution k g v → evalForms Λ v = structureMap ∘ Fin.cons 1 q →
    IsCoordsWithUnit L x v → x ∈ U.locus.obj K

/-- Let `k` have characteristic zero and let `Y` over Spec `R` be embedded in projective space by
`L`. Let `c` be an étale chart of `Y` (a `k`-algebra `c.coordRing` with `d` étale coordinates and a
point of `Y` with values in it that embeds Spec `c.coordRing` as an open subfunctor). Let `κ` embed
`c.coordRing` in a field, let `w` be homogeneous coordinates for `L` of the chart's point with some
entry a unit, and let `Λ` be a Noether normalisation of `κ ∘ w` with `Λ 0` equal to `1` at `w`. Then
`n = d`, and there is an `n`-dimensional chart `U` whose étale coordinates are the values of `Λ 1`,
…, `Λ n` (at coordinates `w'` of its point) and which contains the field points of the cone of
`κ ∘ w` over some point `[1 : q]` (`IsEtaleProjection`). -/
lemma New.Variety.exists_etale_projection {k : Type} [Field k] [CharZero k] {R : CommRingCat}
    [Algebra R k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι]
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F] [Algebra k F]
    {κ : c.coordRing ⟶ of k F}
    {w : ι → c.coordRing} {n : ℕ} {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1}
    (hκ : Function.Injective κ) (hw : IsCoordsWithUnit L c.point w) (hw₁ : evalForms Λ w 0 = 1)
    (hΛ : IsNoetherNormalization Λ (κ ∘ w)) :
    n = d ∧ ∃ (U : EtaleChart n (algPointsOf k R Y)) (w' : ι → U.coordRing) (q : Fin n → k),
      IsEtaleProjection L (κ ∘ w) Λ U w' q := by
  have h_domain : IsDomain c.coordRing := hκ.isDomain κ.hom'.toRingHom
  -- Make `c.coordRing` an algebra over the polynomial ring `S` by the values of `Λ 1`, …, `Λ n`,
  -- and make `F` an algebra over `c.coordRing` and `S` by `κ`.
  let S : Type := MvPolynomial (Fin n) k
  let y : MvPolynomial (Fin n) k →ₐ[k] c.coordRing := aeval (evalForms Λ w ∘ succ)
  algebraize [y.toRingHom, (κ.hom.comp y).toRingHom, κ.hom'.toRingHom,
    κ.hom'.toRingHom.comp y.toRingHom]
  have h_faithful : FaithfulSMul S c.coordRing :=
    (faithfulSMul_iff_algebraMap_injective S c.coordRing).mpr
      (injective_aeval_of_isNoetherNormalization κ.hom' hw₁ hΛ)
  obtain ⟨-, h_integral⟩ := hΛ
  -- The coordinates are integral over `S`, so `c.coordRing` lands in the algebraic closure `M` of
  -- `S`.
  let M : IntermediateField k F :=
    { (Subalgebra.algebraicClosure S F).restrictScalars k with inv_mem' := fun _ h ↦ h.inv }
  have h_forms : evalForms Λ (κ ∘ w) = (κ.hom.comp y) ∘ cons 1 X := by
    simp [funext_iff, forall_fin_succ, y, hw₁]
  have h_mem (i : ι) : κ (w i) ∈ M := IsIntegral.isAlgebraic (h_integral _ _ _ .refl h_forms i)
  have h_alg : Algebra.IsAlgebraic S c.coordRing :=
    ⟨fun r ↦ (isAlgebraic_algebraMap_iff hκ).mp (c.apply_mem_of_coords_mem hw M h_mem r)⟩
  -- In characteristic zero `c.coordRing` is generically étale over `S`, so it becomes étale after
  -- inverting some `δ ≠ 0`.
  have h_fp : Algebra.FinitePresentation S c.coordRing :=
    .of_restrict_scalars_finitePresentation k ..
  have h_etaleAt : IsEtaleAt S (⊥ : Ideal c.coordRing) := by
    -- The localisation at `⊥` is the fraction field, which is separable over that of `S`.
    change Algebra.FormallyEtale S (Localization (⊥ : Ideal c.coordRing).primeCompl)
    rw [primeCompl_bot]
    exact .comp S (FractionRing S) (FractionRing c.coordRing)
  obtain ⟨δ, hδ, h_etale⟩ : ∃ δ ∉ (⊥ : Ideal c.coordRing), Algebra.Etale S (Localization.Away δ) :=
    exists_etale_of_isEtaleAt ⊥
  let w' : ι → Localization.Away δ := (toAway δ).hom' ∘ w
  have h_etale' : (aeval (R := k) (evalForms Λ w' ∘ succ)).toRingHom.Etale := by
    rw [evalForms_map, Function.comp_assoc, Function.comp_def, ← comp_aeval]
    exact etale_algebraMap.mpr h_etale
  let U : EtaleChart n (algPointsOf k R Y) :=
    { c.away δ with coordinate := evalForms Λ w' ∘ succ, etale := h_etale' }
  obtain ⟨⟨χ⟩, hχ⟩ : PointsIn.map κ c.point ∈ (c.away δ).locus.obj (of k F) :=
    (c.mem_locus_away δ κ).mpr (by simpa using hκ.ne (a₂ := 0) hδ)
  have h_nontrivial : Nontrivial (c.away δ).coordRing := χ.hom'.domain_nontrivial
  -- Both families of coordinates give a basis of the differentials, so `n = d`.
  obtain ⟨b_U⟩ := U.nonempty_basis_kaehler
  obtain ⟨b_c⟩ := (c.away δ).nonempty_basis_kaehler
  have h_dim : n = d := equiv_iff_eq.mp ⟨b_U.indexEquiv b_c⟩
  -- Algebraicity over `S` puts the fibre over a general point `[1 : q]` into `U`.
  have h_root (r : c.coordRing) (hr : r ≠ 0) : ∃ P : Polynomial S, P.coeff 0 ≠ 0 ∧ P.aeval r = 0 :=
    (h_alg.isAlgebraic r).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hr)
  have h_memU : PointsIn.map κ c.point ∈ U.locus.obj (of k F) := ⟨⟨χ⟩, hχ⟩
  obtain ⟨q, h_fibre⟩ :=
    exists_fibre_mem_of_isOpenSubfunctor hκ hw₁ h_root (hw.comp κ) U.isOpenSubfunctor h_memU
  -- As `κ` is injective, `w` satisfies the equations of `κ ∘ w`.
  have hw_hom : IsHomogeneousSolution k (κ ∘ w) w :=
    .of_ker κ.hom' 1 (fun r hr ↦ (map_eq_zero_iff κ.hom' hκ).mp hr) .refl
  have hw'₁ : evalForms Λ w' 0 = 1 := by rw [evalForms_map, Function.comp_apply, hw₁, map_one]
  exact ⟨h_dim, U, w', q, hw.comp _, hw_hom.map _, hw'₁, rfl, h_fibre⟩

/-- Points on one component have one class. Let `g` be the coordinates of a point `η` over a
field, `k` algebraically closed. Let `z₀` be a `k`-point with coordinates `v₀` on the cone of `g`,
and `y` a `k`-point whose image over a non-zero `k`-algebra `K` has coordinates `v` on that cone.
Then `y` and `z₀` have the same class, since global functions are constant on the cone. -/
lemma New.Variety.pointClass_eq_of_isHomogeneousSolution {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {F : Type} [Field F] [Algebra k F] {η : PointsIn Y (of k F)}
    {g : ι → F} (hg : IsCoordsWithUnit L η g) {z₀ : PointsIn Y (of k k)} {v₀ : ι → k}
    (hz₀ : IsCoordsWithUnit L z₀ v₀) (hv₀ : CutsOutLocus.IsHomogeneousSolution k g v₀)
    {K : CommAlg k} [Nontrivial K] {y : PointsIn Y (of k k)} {v : ι → K}
    (hy : IsCoordsWithUnit L ((algPointsOf k R Y).map structureMap y) v)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) :
    pointClass (X := algPointsOf k R Y) d y = pointClass (X := algPointsOf k R Y) d z₀ := by
  refine pointClass_eq_of_functions_eq fun f ↦ ?_
  obtain ⟨a, h_const⟩ :
      ∃ a : k, ∀ {A : CommAlg k} [Nontrivial A] {x : PointsIn Y A} {v : ι → A},
        IsCoordsWithUnit L x v →
        CutsOutLocus.IsHomogeneousSolution k g v → (f.app A x).down 0 = algebraMap k A a :=
    hg.exists_app_eq_algebraMap_of_isHomogeneousSolution f
  rw [h_const hz₀ hv₀]
  -- At the image of `y` in `K`, the function takes the image in `K` of its value at `y`.
  have h_y : (structureMap (A := K)).hom' ((f.app (of k k) y).down 0) =
      (structureMap (A := K)).hom' (algebraMap k k a) := by
    simpa using! h_const hy hv
  exact (structureMap (A := K)).hom'.injective h_y

/-- Let `W` be separated and covered by charts of dimension `d`. If `s` is the finite reduced fibre
of `u : W ⟶ X` over the `k`-point `x` (`IsCoincidenceSet` of `u` and the constant map at `x`: the
points of `s` lie over `x`, every field point over `x` comes from `s`, and every `k[ε]`-point over
`x` comes from its `k`-point), then `u` pulls the class of `x` back to the sum of the classes of the
points of `s`. -/
lemma New.Variety.map_pointClass_eq_sum {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (x : X.obj (of k k)) (u : W ⟶ X) (s : Finset (W.obj (of k k)))
    (hs : IsCoincidenceSet (constMap x) u s) :
    HodgeH.map (freeAb.map u) (pointClass d x) = ∑ y ∈ s, pointClass d y :=
  map_pointClass_eq_sum_of_isCoincidenceSet u s hs

/-- Let `Γ` be the graph of the projection of `Y` to projective space by the linear forms `Λ`:
the pairs `(x, [Λ(v)])` where `v` are coordinates of `x` with a unit entry and the values `Λ(v)`
generate the unit ideal (`hΓ`). If the first projection `Γ → Y` is a monomorphism, then `Γ` is
covered by charts of the dimension `d` of `Y`. -/
lemma New.Variety.isChartCovered_graph_projection {k : Type} [Field k] [CharZero k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d n : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1}
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k n)}
    (hΓ : ∀ (A : CommAlg k) (x : (algPointsOf k R Y ⊗ projSpace k n).obj A),
      x ∈ Γ.obj A ↔
        ∃ (v : ι → A) (h : Ideal.span (Set.range (evalForms Λ v)) = ⊤),
          IsCoordsWithUnit L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h)
    [Mono (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n))] :
    IsChartCovered d Γ.toFunctor := by
  refine ⟨fun K hK ⟨⟨x, _⟩, hx⟩ ↦ ?_⟩
  obtain ⟨v, h_span, hv, -⟩ := (hΓ K _).mp hx
  let h_field : Field K := hK.toField
  -- Shrink a chart of `Y` at `x` to where some value `g` of `Λ` is a unit.
  obtain ⟨a, ζ, v', rfl, hv'⟩ := exists_chart_coords (d := d) L x hK
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, u • ζ ∘ v' = v := (hv'.comp ζ).exists_unit_smul_eq hv
  obtain ⟨i, hi⟩ := exists_isUnit_of_span_eq_top h_span
  let g : a.coordRing := evalForms Λ v' i
  have h_unit : IsUnit (evalForms Λ (CommAlg.toAway g ∘ v') i) := by
    rw [show evalForms Λ (CommAlg.toAway g ∘ v') = (toAway g).hom' ∘ evalForms Λ v' from
      evalForms_map Λ (toAway g).hom' v']
    exact (exists_toAway_comp_iff g (toAway g)).mp ⟨𝟙 _, rfl⟩
  -- The chart `a.away g` lifts to `Γ`, and it contains `x` since `ζ g` is a unit.
  refine ⟨(a.away g).comap (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n))
      ⟨(_, _), (hΓ ..).mpr ⟨_, span_eq_top_of_isUnit i h_unit, hv'.comp _, rfl⟩⟩ rfl,
    (range_pointMap_eq_preimage_locus _ (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n)) rfl).ge _
      ((a.mem_locus_away g ζ).mpr ?_)⟩
  simpa [u.smul_def] using hi

/-- Let `u` and `u'` be maps to a separated `X` and `V` an open subfunctor of `W`. The points `x` of
`W` whose values in fields lie in `V` wherever `u` and `u'` agree (the `fieldLocus` of this
condition: points all of whose images in fields satisfy it) form an open subfunctor. -/
lemma New.Variety.isOpenSubfunctor_fieldLocus_eq_imp_mem {k : Type} [CommRing k]
    {W X : CommAlg k ⥤ Type 1}
    [IsSeparatedFunctor X] (u u' : W ⟶ X) {V : Subfunctor W} (hV : IsOpenSubfunctor V) :
    IsOpenSubfunctor
      (fieldLocus fun (K : CommAlg k) (x : W.obj K) ↦ u.app K x = u'.app K x → x ∈ V.obj K) := by
  refine isOpenSubfunctor_fieldLocus fun A x ↦ ?_
  obtain ⟨J, hJ⟩ : ∃ J : Ideal A, ∀ (B : CommAlg k) (φ : A ⟶ B),
      X.map φ (u.app A x) = X.map φ (u'.app A x) ↔ J ≤ ker φ.hom :=
    IsSeparatedFunctor.exists_ideal A (u.app A x) (u'.app A x)
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, ∀ (B : CommAlg k) (φ : A ⟶ B),
      W.map φ x ∈ V.obj B ↔ I.map φ.hom = ⊤ := hV A x
  -- Over a field: `φ` kills `J` exactly at a coincidence, and does not kill `I` exactly on `V`.
  refine ⟨I ⊔ J, fun K φ hK ↦ ?_⟩
  let h_field : Field K := hK.toField
  have h_coin : u.app K (W.map φ x) = u'.app K (W.map φ x) ↔ J ≤ ker φ.hom := by
    rw [u.naturality_apply, u'.naturality_apply]
    exact hJ K φ
  have h_mem : W.map φ x ∈ V.obj K ↔ ¬I ≤ ker φ.hom := by
    rw [hI K φ, ← isAtom_top.ne_bot_iff_eq le_top, Ne, I.map_eq_bot_iff_le_ker]
  rw [h_coin, h_mem, sup_le_iff, not_and]
  exact imp_not_comm

/-- A point `x` with coordinates `v` on the cone of `g`, the coordinates of a field point `η`,
avoids the `k`-points of `T` whose class differs from that of `z₀`, if `z₀` has coordinates `v₀` on
that cone: no value of `x` in a field comes from such a point. -/
lemma New.Variety.mem_offPoints_of_isHomogeneousSolution {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    {d : ℕ} [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {F : Type} [Field F] [Algebra k F] {η : PointsIn Y (of k F)}
    {g : ι → F} (hg : IsCoordsWithUnit L η g) {z₀ : PointsIn Y (of k k)} {v₀ : ι → k}
    (hz₀ : IsCoordsWithUnit L z₀ v₀) (hv₀ : CutsOutLocus.IsHomogeneousSolution k g v₀)
    {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} (hx : IsCoordsWithUnit L x v)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) (T : Set (PointsIn Y (of k k))) :
    x ∈ (offPoints (T \ pointClass d ⁻¹' {pointClass d z₀})).obj A := by
  rintro K φ hK ⟨y, ⟨-, hy_class⟩, hxy⟩
  let h_field : Field K := hK.toField
  have hy_coords : IsCoordsWithUnit L ((algPointsOf k R Y).map structureMap y) (φ ∘ v) := by
    rw [← hxy]
    exact hx.comp φ
  exact hy_class (pointClass_eq_of_isHomogeneousSolution hg hz₀ hv₀ hy_coords (hv.map φ.hom'))

/-- Pull-back along a map `u` injective on points sends the class of `x` to the sum of the classes
of the points of `s`, if `u` sends the points of `s` to `x` and every field point over `x` comes
from a point of `s`. -/
lemma New.Variety.map_pointClass_eq_sum_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (x : X.obj (of k k)) (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A))
    (s : Finset (W.obj (of k k))) (hs_mem : ∀ y ∈ s, u.app (of k k) y = (constMap x).app (of k k) y)
    (hs_all : ∀ K : CommAlg k, IsField K → ∀ y : W.obj K,
      u.app K y = (constMap x).app K y → ∃ y₀ ∈ s, y = W.map structureMap y₀) :
    HodgeH.map (freeAb.map u) (pointClass d x) = ∑ y ∈ s, pointClass d y := by
  -- The fibres of `u` are reduced, as `u` is injective on `k[ε]`-points.
  refine map_pointClass_eq_sum x u s ⟨fun y h_coin ↦ hu _ ?_, hs_mem, hs_all⟩
  rw [u.naturality_apply, h_coin]
  exact (map_map_structureMap _ x).symm

/-- Pull-back along a map `u` that is injective on points sends the class of the image `u y` of a
`k`-point `y` to the class of `y`. -/
lemma New.Variety.map_pointClass_app_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A)) (y : W.obj (of k k)) :
    HodgeH.map (freeAb.map u) (pointClass d (u.app (of k k) y)) = pointClass d y := by
  have h_fibre : ∀ K : CommAlg k, IsField K → ∀ y' : W.obj K,
      u.app K y' = (constMap (u.app (of k k) y)).app K y' →
      ∃ y₀ ∈ ({y} : Finset (W.obj (of k k))), y' = W.map structureMap y₀ := by
    intro K hK y' hy'
    refine ⟨y, Finset.mem_singleton_self y, hu K ?_⟩
    rw [hy', u.naturality_apply]
    rfl
  rw [map_pointClass_eq_sum_of_injective _ u hu {y} (by simp [constMap]) h_fibre, sum_singleton]

/-- Pull-back along a map `u` that is injective on points kills the class of a `k`-point `z` over
which `u` has no field point. -/
lemma New.Variety.map_pointClass_eq_zero_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A)) (z : X.obj (of k k))
    (h_none : ∀ K : CommAlg k, IsField K → ∀ y : W.obj K, u.app K y ≠ (constMap z).app K y) :
    HodgeH.map (freeAb.map u) (pointClass d z) = 0 := by
  simpa using map_pointClass_eq_sum_of_injective z u hu ∅ (by simp)
    fun K hK y hy ↦ absurd hy (h_none K hK y)

/-- Let `O` be separated and covered by charts of dimension `n`, with a map `proj` to projective
space `ℙⁿ` such that pull-back along `proj` is injective on the `genericCoeff` classes of degree
`n + n` (`h_inj`). If the fibre of `proj` over a `k`-point `Q` is a finite reduced set `t` of points
whose classes all equal `c`, then the Hodge–Tate map does not kill `c`. -/
lemma New.Variety.hodgeTateMap_ne_zero_of_isCoincidenceSet {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {n : ℕ} {O : CommAlg k ⥤ Type 1} [IsSeparatedFunctor O]
    [IsChartCovered n O] (proj : O ⟶ projSpace k n)
    (h_inj : Function.Injective
      (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map proj)) (n + n)))
    (Q : (projSpace k n).obj (of k k)) (t : Finset (O.obj (of k k)))
    (ht : IsCoincidenceSet (constMap Q) proj t) (c : HodgeH (freeAb.obj O) n)
    (h_class : ∀ y ∈ t, pointClass n y = c) :
    hodgeTateMap n c ≠ 0 := by
  intro h_zero
  -- The Hodge–Tate image of the class of `Q` is `restrictToPairs η`. Its pull-back along `proj` is
  -- the sum over `t` of `hodgeTateMap n c`, which is zero; so `η = 0`, against the non-vanishing
  -- on `ℙⁿ`.
  obtain ⟨η, hη⟩ := IsChartCovered.pairRestrictBijective.exists_hodgeTateMap_eq n (pointClass n Q)
  have h_sum : hodgeTateMap n (∑ y ∈ t, pointClass n y) = 0 := by
    simp [sum_congr rfl h_class, h_zero]
  have hη₀ : η = 0 := by
    refine h_inj (IsChartCovered.pairRestrictBijective.injective_restrictToPairs ?_)
    rw [restrictToPairs_map, ← hη, ← hodgeTateMap_map, map_pointClass_eq_sum Q proj t ht, h_sum,
      map_zero, map_zero]
  exact hodgeTateMap_pointClass_ne_zero Q (by rw [hη, hη₀, map_zero])

/-- A functor with a map `j` to a separated functor `X` that is injective on points is separated. -/
lemma New.Variety.isSeparatedFunctor_of_injective {k : Type} [CommRing k] {W X : CommAlg k ⥤ Type 1}
    [hX : IsSeparatedFunctor X] (j : W ⟶ X) (hj : ∀ A : CommAlg k, Function.Injective (j.app A)) :
    IsSeparatedFunctor W :=
  ⟨fun A y y' ↦ by
    simpa only [← (hj _).eq_iff, j.naturality_apply] using
      hX.exists_ideal A (j.app A y) (j.app A y')⟩

/-- Let `k` be algebraically closed of characteristic zero with an embedding in Q̄_p, and let `Y` be
a scheme over Spec `R`, embedded in projective space by `L` and having an atlas of étale charts of
dimension `d`. Let `pointClass d z` denote the class of a `k`-point `z` of `Y` in degree-`d` Hodge
cohomology. Then for a `k`-point `z₀` and a finite set `T` of `k`-points, there are a functor `W`
from `k`-algebras to sets and a map `j : W ⟶ Y` with two properties: pull-back along `j` kills the
class of every point of `T` whose class differs from that of `z₀`, and the Hodge–Tate map
`hodgeTateMap d` does not kill the pull-back of the class of `z₀`. -/
lemma New.Variety.exists_map_separating_class {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]
    [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    {d : ℕ} [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] (z₀ : PointsIn Y (of k k)) {T : Set (PointsIn Y (of k k))}
    (hT : T.Finite) :
    ∃ (W : CommAlg k ⥤ Type 1) (j : W ⟶ algPointsOf k R Y),
      hodgeTateMap d (HodgeH.map (freeAb.map j) (pointClass d z₀)) ≠ 0 ∧
      ∀ z ∈ T,
        pointClass d z ≠ pointClass d z₀ → HodgeH.map (freeAb.map j) (pointClass d z) = 0 := by
  -- Project the component of `z₀` by a Noether normalisation `Λ`. Over a point `Q` the class of
  -- `Q` pulls back to points with the class of `z₀`; pull-back along the projection is injective.
  obtain ⟨c, F, _, _, κ, w₀, n, Λ, v₀, ⟨hκ, hw₀, hw₀₁, hΛ, hz₀, hv₀⟩⟩ :=
    exists_generic_chart (d := d) L z₀
  obtain ⟨rfl, U, w, q, hw, hw_hom, hw₁, hU, h_fibre⟩ := exists_etale_projection c hκ hw₀ hw₀₁ hΛ
  have hg : IsCoordsWithUnit L (PointsIn.map κ c.point) (κ ∘ w₀) := hw₀.comp κ
  let Q : (projSpace k n).obj (of k k) := projSpace.affinePoint 0 q
  -- `Γ` is the graph of the projection; its first projection `π` is injective.
  let Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k n) :=
    ⟨fun A ↦ {x : (algPointsOf k R Y ⊗ projSpace k n).obj A |
      ∃ v h, IsCoordsWithUnit L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h},
      fun φ _ ⟨v, _, hv, e⟩ ↦ ⟨φ ∘ v, evalForms_map Λ φ.hom' _ ▸ ⟨_, hv.comp φ, congrArg _ e⟩⟩⟩
  let π : Γ.toFunctor ⟶ algPointsOf k R Y := Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n)
  have h_mono : Mono π := mono_of_app_injective <| by
    rintro A ⟨⟨⟩, v, _, hv, ⟨⟩⟩ ⟨⟨⟩, v', _, hv', ⟨⟩⟩ ⟨⟩
    obtain ⟨u, rfl⟩ : ∃ u : Aˣ, u • v = v' := hv.exists_unit_smul_eq hv'
    congrm ⟨(_, $(mk_eq_mk_iff_exists_unit.mpr ⟨u, (evalForms_smul _).symm⟩)), _⟩
  -- `O` is `Γ` without the points of `T` of another class and the points over `Q` outside `U`.
  let O : Subfunctor Γ.toFunctor :=
    (offPoints (T \ pointClass n ⁻¹' {pointClass n z₀})).preimage π ⊓
      fieldLocus fun K x ↦ (constMap Q).app K x = x.val.2 → x.val.1 ∈ U.locus.obj K
  let j : O.toFunctor ⟶ algPointsOf k R Y := O.ι ≫ π
  have hj (A : CommAlg k) : Function.Injective (j.app A) := injective_of_mono _
  have hΓ : IsChartCovered n Γ.toFunctor := isChartCovered_graph_projection (Λ := Λ) fun _ _ ↦ .rfl
  -- `O` is open in `Γ`, as `T` is finite, projective space is separated and `U` is open.
  have h_open : IsOpenSubfunctor (Subfunctor.range O.ι) := by
    rw [O.range_ι]
    have h_finite : _root_.Finite ↑(T \ pointClass n ⁻¹' {pointClass n z₀}) := hT.sdiff
    exact .inf (isOpenSubfunctor_offPoints.preimage _)
      (isOpenSubfunctor_fieldLocus_eq_imp_mem (constMap Q)
        (Γ.ι ≫ SemiCartesianMonoidalCategory.snd (algPointsOf k R Y) (projSpace k n))
        (U.isOpenSubfunctor.preimage π))
  have hO : IsChartCovered n O.toFunctor := IsChartCovered.comap O.ι h_open
  -- `U` is also a chart `C` of `O`, and it contains all points of `O` over `Q`.
  let C : EtaleChart n O.toFunctor :=
    U.comap j ⟨⟨(_, _), _, span_eq_top_of_isUnit 0 (by simp [hw₁]), hw, rfl⟩,
      mem_offPoints_of_isHomogeneousSolution hg hz₀ hv₀ hw hw_hom T,
      fun _ φ _ _ ↦ ⟨⟨φ⟩, rfl⟩⟩ rfl
  have h_over {A : CommAlg k} {y : O.toFunctor.obj A}
      (hy : y.val.val.2 = (projSpace k n).map structureMap Q) : y ∈ C.locus.obj A :=
    (U.range_pointMap_eq_preimage_locus j rfl).ge _ <|
      U.isOpenSubfunctor.fieldLocus_le _ fun K φ hK ↦
      y.prop.2 K φ hK (show (projSpace k n).map structureMap Q = (projSpace k n).map φ y.val.val.2
        by rw [hy, map_map_structureMap])
  -- The fibre over `Q` is finite and reduced: a tangent vector in it fixes the coordinates of `U`.
  let proj : O.toFunctor ⟶ projSpace k n :=
    O.ι ≫ Γ.ι ≫ SemiCartesianMonoidalCategory.snd (algPointsOf k R Y) (projSpace k n)
  obtain ⟨t, ht⟩ :
      ∃ t : Finset (O.toFunctor.obj (of k k)), IsCoincidenceSet (constMap Q) proj t := by
    refine exists_isCoincidenceSet _ _ (fun y hy ↦ ?_) ![C] fun _ _ _ hy ↦ ⟨0, h_over hy⟩
    obtain ⟨⟨ψ : U.coordRing ⟶ _⟩, ⟨⟩⟩ : y ∈ C.locus.obj (of k (DualNumber k)) := h_over hy
    have hψ : (ψ ≫ SqZeroExt.fst) ≫ structureMap = ψ := by
      refine U.lift_unique (π := SqZeroExt.fst) fst_surjective_and_kerIdeal_sq_eq_bot (by rfl)
        fun i ↦ ?_
      have h_coord := mk_eq_mk_iff_cross_mul (v := ψ ∘ _).mp hy i.succ 0
      simp [hw₁, hU] at h_coord ⊢
      erw [h_coord]
      rfl
    erw [← Functor.map_comp_apply, hψ]
    rfl
  have h_sep : IsSeparatedFunctor O.toFunctor := isSeparatedFunctor_of_injective j hj
  -- Pull-back along `proj` is injective, by the Noether normalisation `Λ`.
  have h_inj :
      Function.Injective
        (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map proj)) (n + n)) :=
    hΛ.pullback_injective hg (O := O) fun hv hx ↦
      ⟨⟨_, _, hx, rfl⟩, mem_offPoints_of_isHomogeneousSolution hg hz₀ hv₀ hx hv _, fun K φ hK e ↦ by
        obtain ⟨u, hu⟩ := mk_eq_mk_iff_exists_unit.mp e.symm
        exact h_fibre K hK _ _ (hv.smul _ _) (by simpa using! hu) (hx.map_unit_smul φ u)⟩
  refine ⟨O.toFunctor, j, ?_, fun z hz h_ne ↦ ?_⟩
  · -- A point `y` of `t` lies in `U`, so `j y` has the class of `z₀`. The fibre of `j` over
    -- `j y` is `{y}`, so the class of `y` is the pull-back of the class of `z₀`.
    refine hodgeTateMap_ne_zero_of_isCoincidenceSet proj h_inj Q t ht _ fun y hy ↦ ?_
    obtain ⟨-, h_t_mem, -⟩ := ht
    obtain ⟨ζ, hζ⟩ : y ∈ C.locus.obj (of k k) := h_over (h_t_mem y hy)
    -- `ζ` sends the point of `U` to `j y`, so `j y` avoids the points of another class.
    have h_point : (algPointsOf k R Y).map ζ.down U.point =
        (algPointsOf k R Y).map structureMap (j.app (of k k) y) := by
      simp [← hζ]
      rfl
    have h_eq : pointClass n (j.app (of k k) y) = pointClass n z₀ := by
      by_contra h_ne
      exact mem_offPoints_of_isHomogeneousSolution hg hz₀ hv₀ hw hw_hom {j.app _ y} _ ζ.down
        (toIsField k) ⟨_, ⟨rfl, h_ne⟩, h_point⟩
    rw [← h_eq, map_pointClass_app_of_injective j hj y]
  · -- No point of `O` lies over `z`, as `O` avoids the points of `T` of another class.
    refine map_pointClass_eq_zero_of_injective j hj z fun K hK y hy ↦ ?_
    obtain ⟨h_off, -⟩ := y.prop
    exact (mem_offPoints_iff hK).mp h_off ⟨z, ⟨hz, h_ne⟩, hy⟩

/-- Let `k` be an algebraically closed field with a map to `Q̄_p` and `Y` a projectively embedded
scheme over `R` whose points in `k`-algebras have an atlas of dimension `d`. Then the Hodge–Tate
map of weight `d` sends the distinct classes of `k`-points to linearly independent elements. -/
lemma New.Variety.linearIndepOn_hodgeTateMap_pointClass {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k]
    {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} [hX : HasAtlas d (algPointsOf k R Y)]
    (hE : HasProjEmbedding Y.hom) :
    LinearIndepOn k (hodgeTateMap d) (Set.range (pointClass (X := algPointsOf k R Y) d)) := by
  obtain @⟨ι, L, h_finite, hL⟩ := hE
  have h_fact : Fact (L.IsProjEmbedding Y.hom) := ⟨hL⟩
  -- Suppose that the image of the class of `z` is a combination of the images of other classes.
  simp_rw [linearIndepOn_iff_notMem_span, ← Set.image_compl_preimage, Set.image_image,
    mem_span_image_iff_exists_fun]
  rintro _ ⟨z, rfl⟩ ⟨t, ht, n, h_sum⟩
  -- Pull the relation `h_sum` back along `j`: its left side dies, its right side does not.
  obtain ⟨W, j, h_ne, h_kill⟩ := exists_map_separating_class (d := d) L z t.finite_toSet
  have h_zero (i : t) : HodgeH.map (freeAb.map j) (pointClass d i.val) = 0 :=
    h_kill i i.prop (ht i.prop)
  have h_pull : PairH.map (freeAb.map j) (hodgeTateMap d (pointClass d z)) = 0 := by
    simp [← h_sum, ← hodgeTateMap_map, h_zero]
  exact h_ne ((hodgeTateMap_map ..).trans h_pull)

end GrhPort7

-- Lib.Cohomology.WoodsHole
section GrhPort8

/-!
# Woods Hole (half of Atiyah–Bott): maps killed under λ_h on Hodge classes are h-null

The main theorem, `New.Variety.ellAdicCohom.woods_hole`: if a combination `∑ b_i u_i` of maps
`W → Y` kills all Hodge classes of `Y` under the Hodge–Tate map `λ_h` (`New.Variety.hodgeTateMap`),
then for every `c : W → Y` the local terms of weight `h` at the coincidences of `c` and the `u_i`
add up to zero (`New.Variety.IsNullFamily`). The proof pulls back the diagonal class of
`New.Variety.exists_diagonal_local_terms`, writes it as a sum of cross products
(`New.Variety.kunneth`) and takes the coefficient of `t ^ h` in the scaling parameter `t`: a linear
form does this (`Polynomial.exists_dual_eval_mul_eq_coeff_mul`), the pull-back of a cross product is
`New.Variety.map_scaledGraph_baseChange_cross`, and
`New.Variety.sum_mul_hodgeTateMap_scaledGraph_eq_zero` is the vanishing of the weighted sum.
`New.Variety.HodgeH` is Hodge cohomology, `New.Variety.algPoints` the functor of points, and
`New.Variety.HasAtlas` a finite cover by charts with `d` étale coordinates.

## Overview of this theory

Throughout, `ℓ` is a fixed prime. Cohomology of a functor `X` to sets, with coefficients in a
functor `F` to abelian groups, is `Extⁿ(ℤ[X], F)`. Here `ℤ[X]` is the free abelian group functor on
`X`, and the Ext is taken in functors on test objects: rings, or pairs of a ring and a module.

On absolutely integrally closed rings `A` (every monic polynomial of positive degree has a root),
locally constant functions on `Spec A` give `𝔽_ℓ`-cohomology. Their Witt vectors give
`ℤ_ℓ`-cohomology. `New.Variety.ellAdicCohom` is `X ↦ ℚ_ℓ ⊗ Hⁿ(X ×_R Ω, ℤ_ℓ)`, for `X` over a ring
`R` and an `R`-algebra `Ω`. Test objects may also be pairs `(B, M)` of a `k`-algebra `B` and a
`B`-module `M`. On these, `New.Variety.HodgeH` of a functor `N` in degree `q` is `Ext^q` from
`(B, M) ↦ N(B ⊕ M)` to `(B, M) ↦ ⋀_B M`.

* `New.Variety.IsProperOver.proper_base_change`: let `A` be an absolutely integrally closed local
  domain that is a valuation ring, with `ℓ` a unit in `A`. Let `Y` be proper over `Spec A`. Then
  restriction from `Y` to its closed fibre is bijective on `𝔽_ℓ`-cohomology in every degree.
* `New.Variety.isTestCohomEquiv_baseChangeTransition`: let `A` be a valuation ring of an algebraic
  closure `ℚ̄` of `ℚ`, with a prime `p` in its maximal ideal and `ℓ` a unit. Let `A` be an algebra
  over a ring `R`, and let `Y` over `R` be built from charts étale over tori
  (`New.Variety.IsCharted`). Then pull-back `Hⁿ(Y_A, 𝔽_ℓ) → Hⁿ(Y_ℚ̄, 𝔽_ℓ)` is bijective for all `n`.
* `New.Variety.ellAdicCohom.woods_hole`: let `R ⊆ E → k ⊆ ℚ̄_p`, with `E` a field of characteristic
  0 and `k` algebraically closed. Let `Y` be proper and `W` projective over `R`. Let `Y` over `E`
  and `W` over `k` have atlases of dimension `d`. Let `uᵢ : W ⟶ Y` be maps, and let `bᵢ ∈ k` be
  almost all zero. Let `λ_h` be the Hodge–Tate map `New.Variety.hodgeTateMap h`. Assume that
  `h > d`, or that `∑ bᵢ λ_h(uᵢ^* x) = 0`, read over `k`, for all `x` of degree at most `d` in
  `HodgeH` of `Y` over `E`. Then `New.Variety.IsNullFamily` holds: for `c : W ⟶ Y`, if each
  coincidence `c y = uᵢ y`, `y ∈ W(k)`, has a tangent polynomial `P` with `P(1) ≠ 0`, the terms
  `bᵢ · (coefficient of degree h of P) / P(1)` add up to zero.

These replace proper base change (SGA 4, XII) and smooth base change (SGA 4), here with coefficients
`𝔽_ℓ` over such rings. They also replace half of the holomorphic Lefschetz (Woods Hole) formula of
Atiyah and Bott, for `h`-forms and correspondences. No comparison with étale or coherent cohomology
is stated.

Structure of the development. `Etale`: descent, Mayer–Vietoris, limits, `ℓ`-adic coefficients.
`ProperBaseChange`: cover `X` by points with values in valuation rings, and reduce to the valuation
rings of a single field. `LerayHirsch`, `TorsionTheories`, `ProjectiveLine`: `1` and the first Chern
class of `O(1)` form a basis of the cohomology of `ℙ¹`. With duality from `Lib.PadicComparison`,
`SmoothBaseChange` follows. `Hodge`: point classes, the Künneth formula, local terms of the
diagonal. `PointClass`: the Hodge–Tate map of `Lib.PadicComparison` keeps distinct point classes
independent, by reduction to `ℙᵈ` and `ℙ¹`.

## This file

Notions from other files:
* `New.Variety.HodgeH.baseChange`: Base change: for an E-algebra k, the additive map from the Hodge
  cohomology over E of N to that over k of N restricted to k-algebras.

## Relation to the literature

Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
correspondences. No trace is computed here. The statement is that if a combination of pull-backs
kills the Hodge classes of degree at most the dimension d under the Hodge–Tate map λ_h, then the z^h
coefficients of the local terms det(1−zA)/det(1−A) at simple coincidences add up to zero. Source:
M. F. Atiyah, R. Bott, A Lefschetz fixed point formula for elliptic complexes II, Ann. of Math. 88
(1968) 451-491; G. Kondyrev, A. Prikhodko, Holomorphic Atiyah-Bott formula for correspondences,
Arnold Math. J. (2022); SGA5 III 6.12.
-/

open CategoryTheory AlgebraicGeometry Polynomial Finset CartesianMonoidalCategory Functor
  MonoidalCategory

set_option backward.isDefEq.respectTransparency false

/-- Let `k` be an infinite field and `h` a natural number. Some linear form `L` on the functions
`k → k` reads off the coefficient of `X ^ h` on polynomial functions: for every polynomial `Q` and
`a` in `k`, `L` sends `t ↦ Q(t) * a` to the coefficient of `X ^ h` in `Q`, times `a`. -/
lemma Polynomial.exists_dual_eval_mul_eq_coeff_mul (k : Type) [Field k] [Infinite k] (h : ℕ) :
    ∃ L : Module.Dual k (k → k),
      ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a := by
  -- Over an infinite field a polynomial is determined by its values, so the coefficient functional
  -- extends from polynomial functions to all functions.
  have h_inj : Function.Injective (LinearMap.pi (leval (R := k)) : k[X] →ₗ[k] k → k) :=
    fun Q Q' h_eq ↦ Polynomial.funext (congrFun h_eq)
  obtain ⟨L, hL⟩ := (LinearMap.pi (leval (R := k))).dualMap_surjective_of_injective h_inj
    (lcoeff k h)
  refine ⟨L, fun Q a ↦ ?_⟩
  simpa [LinearMap.pi] using LinearMap.congr_fun hL (Q * C a)

/-- Let `f g : W ⟶ X` be maps from a functor on `k`-algebras to a functor on `E`-algebras restricted
to `k`-algebras, and `t` in `k`. Pulling the cross product `x × y` of two Hodge classes of `X` back
along `scaledGraph t f g` (`w ↦ (f (s_t w), g w)`, where `s_t : (a, m) ↦ (a, t m)` scales the module
part of `A ⊕ M`), after base change to `k`, gives the cup product of the scaled pull-back
`s_t f^* x` and of `g^* y`, restricted to the diagonal of `W`. -/
lemma New.Variety.map_scaledGraph_baseChange_cross {E k : Type} [Field E] [CharZero E] [Field k]
    [CharZero k] [Algebra E k] {X : CommAlg E ⥤ Type 1} {W : CommAlg k ⥤ Type 1}
    (f g : W ⟶ restrictAlg E k ⋙ X) (t : k) {d q q' : ℕ} (e : q' + q = d)
    (x : HodgeH (freeAb X) q) (y : HodgeH (freeAb X) q') :
    H.map hodgeCoeff (freeAb.map (scaledGraph t f g)) d
        (HodgeH.baseChange (HodgeH.map (freeAb.prod X X) (cup exteriorAlg.mulPairing x y e :))) =
      HodgeH.map (freeAb.map (lift (𝟙 W) (𝟙 W)) ≫ freeAb.prod W W)
        (cup exteriorAlg.mulPairing (HodgeH.scale t (HodgeH.map (freeAbMap f) x.baseChange))
          (HodgeH.map (freeAbMap g) y.baseChange) e :) := by
  -- base change commutes with the cross product; then the pull-back of a cup product is the cup
  -- product of the pull-backs (`cup_map`)
  have h_bc :
      (HodgeH.map (freeAb.prod X X) (cup exteriorAlg.mulPairing x y e :)).baseChange (k := k) =
      .map (whiskerLeft _ (freeAb.prod X X))
        (cup (exteriorAlg (k := k)).mulPairing x.baseChange y.baseChange e :) :=
    (HodgeH.baseChange_map (freeAb.prod X X) (cup exteriorAlg.mulPairing x y e :)).trans
      (congrArg _ ((HodgeTest.baseComparison (k := k) (E := E)).pull_cup
        (abTensor_hom_ext fun _ _ _ ↦ by rfl) x y _))
  refine (congrArg (H.map _ _ d) h_bc).trans ?_
  -- `using!`: the pull-back along `scaledGraph` matches the composite `γ` of `cup_map` only up to
  -- unfolding
  simpa only [H.map_comp] using!
    cup_map (γ := _ ≫ _) exteriorAlg.mulPairing x.baseChange y.baseChange e
    (HodgeTest.scaleModule t _ ≫ whiskerLeft _ (freeAbMap f))
      (whiskerLeft _ (freeAbMap g)) freeAb.hom_ext

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- The vanishing half of the Woods Hole argument. Let `u i : W ⟶ Y` be maps over `R` and `b i ∈ k`
almost all zero. Assume that `Y` over `E` (`algPointsOf E R Y`, the functor of `E`-algebra points of
`Y`) has an atlas of dimension `d`, and that `h > d` or the sum of the `b i • λ_h ((u i)^* x)` is
zero for the Hodge classes `x` of `Y` of degree at most `d`, where `λ_h` is the Hodge–Tate map
`hodgeTateMap`. Let `c : W ⟶ Y`, and let `φ` be a linear form on `PairH` of `W`, the target of
`λ_d`: total cohomology on pairs `(S, M)` of `Z[W](B_{S,M})` with coefficients `S[1/p]`. Let `L` be
a linear form on `k → k` that reads off the coefficient of `t ^ h` on polynomial functions. Then for
every class `z` of `Y × Y`, the sum over `i` of `b i` times `L` of `t ↦ φ (λ_d (Φ t i z))` is zero.
Here `Φ t i z` is `z` pulled back along `(u i ∘ s_t, c)` (`New.Variety.scaledGraph`), with
`s_t : (a, m) ↦ (a, t m)` on the square-zero extension `B ⊕ M` of a `k`-algebra `B`. -/
lemma New.Variety.sum_mul_hodgeTateMap_scaledGraph_eq_zero {p : ℕ} {A : Type*} {E k : Type}
    {d h : ℕ} {I : Type} [CommRing A] [Field E] [CharZero E] [Algebra A E] [Field k]
    [IsAlgClosed k] [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E}
    {W Y : Over (Spec (CommRingCat.of R))} {u : I → (W ⟶ Y)} {b : I →₀ k}
    (hY_atlas : HasAtlas d (algPointsOf E (CommRingCat.of R) Y))
    (h_null : h ≤ d → ∀ q : ℕ, q ≤ d →
      ∀ x : HodgeH (freeAb.obj ((algPoints E (CommRingCat.of R)).obj Y)) q,
        (b.linearCombination k fun i : I ↦
          hodgeTateMap h (x.map (freeAb.map
            ((algPoints E (CommRingCat.of R)).map (u i)))).baseChange) = 0)
    (c : W ⟶ Y) (φ : Module.Dual k (PairH (freeAb (algPointsOf k (CommRingCat.of R) W))))
    (L : Module.Dual k (k → k))
    (hL : ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a)
    (z : HodgeH (freeAb.obj
      (algPointsOf E (CommRingCat.of R) Y ⊗ algPointsOf E (CommRingCat.of R) Y)) d) :
    ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d
      (H.map hodgeCoeff (freeAb.map (scaledGraph t ((algPoints k (CommRingCat.of R)).map (u i))
        ((algPoints k (CommRingCat.of R)).map c))) d (HodgeH.baseChange z)))) = 0 := by
  let XY : CommAlg E ⥤ Type 1 := algPointsOf E (CommRingCat.of R) Y
  let XW : CommAlg k ⥤ Type 1 := algPointsOf k (CommRingCat.of R) W
  let D (f : W ⟶ Y) : XW ⟶ restrictAlg E k ⋙ XY := (algPoints k (CommRingCat.of R)).map f
  -- `Φ t i` is base change to `k` followed by pull-back along `(u i ∘ s_t, c)`.
  let Φ (t : k) (i : b.support) : HodgeH (freeAb.obj (XY ⊗ XY)) d →+ HodgeH (freeAb XW) d :=
    (H.map hodgeCoeff (freeAb.map (scaledGraph t (D (u i)) (D c))) d).comp HodgeH.baseChange
  -- restate the goal with `Φ`, and `φ`, `z` in terms of `XW`, `XY`
  revert φ z
  intro (φ : Module.Dual k (PairH (freeAb XW))) (z : HodgeH (freeAb.obj (XY ⊗ XY)) d)
  show ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d (Φ t i z))) = 0
  -- the diagonal of `W`, followed by the map to the tensor square
  let diag := freeAb.map (lift (𝟙 _) (𝟙 _)) ≫ freeAb.prod XW XW
  -- `z` is a finite sum of cross products (`kunneth`); on each, `L` keeps the part of weight `h`.
  induction kunneth z using AddSubmonoid.closure_induction_left with
  | zero => simp [← Pi.zero_def]
  | add_left g hg z _ ih =>
    obtain ⟨q, q', e, x, y, rfl⟩ := hg
    -- on a cross product `x × y` the pull-back is `s_t (u i)^* x × c^* y` restricted to the
    -- diagonal (`map_scaledGraph_baseChange_cross`), and `hodgeTateMap_cup` expands its `λ_d`
    have h_lam (t : k) (i : b.support) :
        hodgeTateMap d
            (Φ t i (HodgeH.map (freeAb.prod XY XY) (cup exteriorAlg.mulPairing x y e :))) =
          PairH.map diag (∑ j ∈ range (d + 1),
            (d.choose j • (-1 : k) ^ ((q + j) * (d - j)) • HodgeTatePair.cross
              (hodgeTateMap (d - j) (.map (freeAbMap (D c)) y.baseChange)))
              (hodgeTateMap j (.scale t (.map (freeAbMap (D (u i))) x.baseChange)))) := by
      -- `refine` sees through `Φ`, which `rw` does not
      refine (congrArg (hodgeTateMap d)
        (map_scaledGraph_baseChange_cross (D (u i)) (D c) t e x y)).trans ?_
      rw [hodgeTateMap_map, hodgeTateMap_cup]
    -- the sum of `h_null`, read through the pull-backs along `D (u i)`
    have h_wt (hd : h ≤ d) :
        ∑ i : b.support, b i • hodgeTateMap h (.map (freeAbMap (D (u i))) x.baseChange) = 0 := by
      -- `using!`: `h_null` pulls back along `algPoints E` then restricts, `D` along `algPoints k`;
      -- the two agree only by unfolding
      simpa using! (sum_attach b.support _).trans (h_null hd q (by omega) x)
    -- By `hodgeTateMap_scale` the term of weight `j` carries `t ^ j`, so `L` keeps the term of
    -- weight `h` of the sum over `i` (none if `h > d`): the image under `M` of the sum in `h_wt`,
    -- with `M = φ ∘ diag ∘ (cross with λ_{d - h} (c^* y))` scaled as in `hodgeTateMap_cup`
    let M : PairH (freeAb XW) →ₗ[k] k := φ ∘ₗ PairH.map diag ∘ₗ
      (d.choose h • (-1 : k) ^ ((q + h) * (d - h)) • HodgeTatePair.cross
        (hodgeTateMap (d - h) (HodgeH.map (freeAbMap (D c)) y.baseChange)))
    -- `using!`: the two sides agree only up to unfolding in implicit arguments
    simpa [M, h_lam, ih, hL, hodgeTateMap_scale, ← Pi.add_def, ← sum_fn, mul_add, sum_add_distrib,
      -univ_eq_attach, -LinearMap.smul_apply, -LinearMap.coe_smul, ← eval_X_pow (R := k),
      -eval_pow] using! fun hd ↦ congrArg M (h_wt hd)

/-- Half of the Atiyah–Bott formula. Let `Y` be proper and `W` projective over `R`, a subalgebra of
`E`; let `R → E → k → ℚ̄_p` with `E`, `k` fields of characteristic 0 and `k` algebraically closed
(`EmbeddedInQpBar p k`); let `Y` over `E` and `W` over `k` have atlases of dimension `d`
(`New.Variety.HasAtlas`: finitely many charts with `d` étale coordinates). Let `u i : W ⟶ Y` be maps
and `b i ∈ k` almost all zero. Assume that `h > d`, or that `∑ b i • λ_h ((u i)^* x) = 0` for every
Hodge class `x` of `Y` over `E` of degree `q ≤ d`, read over `k`, with `λ_h` the Hodge–Tate map
`New.Variety.hodgeTateMap h`. Then `∑ b i [u i]` is `h`-null: for every `c : W ⟶ Y`, the local terms
of weight `h` at the coincidences of `c` and the `u i` add up to zero (`New.Variety.IsNullFamily`).
-/
lemma New.Variety.ellAdicCohom.woods_hole {p : ℕ} {A : Type*} {E k : Type} {d h : ℕ} {I : Type}
    [CommRing A] [Field E] [CharZero E] [Algebra A E] [Field k] [IsAlgClosed k]
    [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E}
    {W Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] {u : I → (W ⟶ Y)} {b : I →₀ k}
    (hY_atlas : HasAtlas d (algPointsOf E (CommRingCat.of R) Y))
    (hW_atlas : HasAtlas d (algPointsOf k (CommRingCat.of R) W))
    (h_proj : HasProjEmbedding W.hom)
    (h_null : h ≤ d → ∀ q : ℕ, q ≤ d →
      ∀ x : HodgeH (freeAb.obj ((algPoints E (CommRingCat.of R)).obj Y)) q,
        (b.linearCombination k fun i : I ↦
          hodgeTateMap h (x.map (freeAb.map
            ((algPoints E (CommRingCat.of R)).map (u i)))).baseChange) = 0) :
    IsNullFamily u b d h := by
  -- Pull the diagonal class `δ` back along `(u i ∘ s_t, c)`, apply a linear form
  -- `φ ∘ hodgeTateMap d` that is `1` on point classes, take the coefficient of `t ^ h` and sum with
  -- weights `b i`. By `exists_diagonal_local_terms` this is the sum of the local terms; `kunneth`
  -- and `h_null` make it zero.
  let XY : CommAlg E ⥤ Type 1 := algPointsOf E (CommRingCat.of R) Y
  let XW : CommAlg k ⥤ Type 1 := algPointsOf k (CommRingCat.of R) W
  let D (f : W ⟶ Y) : XW ⟶ restrictAlg E k ⋙ XY := (algPoints k (CommRingCat.of R)).map f
  -- `IsNullFamily`: given `c`, the set `S` of pairs `(i, y)` with `c y = u i y` at a `k`-point
  -- `y`, and tangent polynomials `P` with `P(1) ≠ 0` at them (`hP`), the local terms add up to zero
  intro (c : W ⟶ Y) S (P : (Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) → k[X])
    (hP : ∀ y ∈ S, IsTangentPoly d (D c) (D (u y.fst)) y.snd (P y) ∧ (P y).eval 1 ≠ 0)
  -- `δ` is the class of the diagonal; `hδ` computes its pull-backs (`exists_diagonal_local_terms`)
  obtain ⟨δ, hδ⟩ := exists_diagonal_local_terms hY_atlas
  obtain ⟨φ, hφ⟩ :
      ∃ φ : Module.Dual k (PairH (freeAb XW)), ∀ z ∈ Set.range (pointClass d),
        φ (hodgeTateMap d z) = 1 :=
    Module.exists_dual_forall_apply_eq_one (linearIndepOn_hodgeTateMap_pointClass h_proj)
  -- a linear form on functions `k → k` that gives the coefficient of `t ^ h` on polynomial ones
  obtain ⟨L, hL⟩ : ∃ L : Module.Dual k (k → k),
      ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a :=
    Polynomial.exists_dual_eval_mul_eq_coeff_mul k h
  -- `Φ t i` is base change to `k` followed by pull-back along `(u i ∘ s_t, c)`.
  let Φ (t : k) (i : b.support) : HodgeH (freeAb.obj (XY ⊗ XY)) d →+ HodgeH (freeAb XW) d :=
    (H.map hodgeCoeff (freeAb.map (scaledGraph t (D (u i)) (D c))) d).comp HodgeH.baseChange
  -- A coincidence `y` has Jacobian ratio `P y t / P y 1` and is reduced, so the coincidences of `c`
  -- and `u i` form a finite set `s i` of `k`-points.
  have h_ratio (y : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) (hy : y ∈ S) (t : k) :
      HasJacobianRatio (D (u y.fst)) (D c) d t ((P y).eval t / (P y).eval 1) y.snd :=
    IsTangentPoly.hasJacobianRatio_eval_div (c := D c) (hP y hy).left hW_atlas.isChartCovered
      (hP y hy).right t
  have h_const (y : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) (hy : y ∈ S)
      (x : XW.obj (CommAlgCat.of k (DualNumber k))) (hx : XW.map SqZeroExt.fst x = y.snd) :
      ConstIfCoincident (D (u y.fst)) (D c) x :=
    IsTangentPoly.constIfCoincident (c := D c) (hP y hy).left hW_atlas.isChartCovered
      (hP y hy).right hx
  have h_coin (i : b.support) :
      ∃ s : Finset (XW.obj (CommAlgCat.of k k)), IsCoincidenceSet (D (u i)) (D c) s := by
    obtain ⟨r, chart, h_cover⟩ := hW_atlas.exists_finite_charts
    -- a `k[ε]`-valued coincidence reduces to a `k`-valued one, a point of `S`
    have h_mem_red (x : XW.obj (CommAlgCat.of k (DualNumber k)))
        (e : (D c).app _ x = (D (u i)).app _ x) :
        (⟨i, XW.map SqZeroExt.fst x⟩ : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) ∈ S := by
      congrm _ ≫ $e.1
    exact exists_isCoincidenceSet _ _ (hX := isSeparatedFunctor_algPointsOf)
      (fun x e ↦ h_const ⟨i, XW.map SqZeroExt.fst x⟩ (h_mem_red x e) x rfl e) chart
      fun K hK x _ ↦ h_cover K hK x
  choose s hs using h_coin
  have h_mem (i : b.support) (w : XW.obj (CommAlgCat.of k k)) (hw : w ∈ s i) :
      (⟨i, w⟩ : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) ∈ S := by
    obtain ⟨-, hs_coin, -⟩ := hs i
    exact congrArg ULift.down (hs_coin w hw)
  have hS : S = univ.sigma s := by
    refine Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ h_mem _ _ (by simpa using hw)⟩
    -- a coincidence at a `k`-point comes from a point of `s`
    obtain ⟨-, -, hs_all⟩ := hs w.fst
    simpa using hs_all _ (Field.toIsField k) _ (ULift.down_inj.1 hw)
  have h_fix (i : b.support) (t : k) :
      Φ t i δ = ∑ w ∈ s i, ((P ⟨i, w⟩).eval t / (P ⟨i, w⟩).eval 1) • pointClass d w :=
    (hδ (D (u i)) (D c) (s i) t (fun w ↦ (P ⟨i, w⟩).eval t / (P ⟨i, w⟩).eval 1) (hs i)
      fun w hw ↦ h_ratio ⟨i, w⟩ (h_mem i w hw) t).right
  -- The weighted sum of the pull-backs of the diagonal class `δ` vanishes.
  have h_zero : ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d (Φ t i δ))) = 0 :=
    sum_mul_hodgeTateMap_scaledGraph_eq_zero hY_atlas h_null c φ L hL δ
  rw [hS]
  refine ⟨finite_toSet _, .trans ?_ h_zero⟩
  -- By `h_fix`, `hφ` and `hL` the `i`-th term for `δ` is the sum of the local terms over `s i`.
  rw [finsum_mem_coe_finset, sum_sigma]
  simp [h_fix, hL, hφ, ← sum_fn, mul_sum, division_def, mul_assoc]

end GrhPort8
