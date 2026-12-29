module

public import GrhPort.G222_8
public import GrhPort.G372_8
public import Lib.GaloisRep.Main.Defs
public import Lib.Weil.Unramified.HeckeGL
public import GrhPort.G010_9
public import Lib.CM.FormalGroup.IntegralParameter
public import Lib.General.Algebra.AbsIntegrallyClosed
public import GrhPort.G213_6
public import Lib.GaloisRep.Main.SelmerModules

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.GaloisRep.TaylorWiles
section GrhPort0

/-!
# Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places

Base data `D` consist of a finite set `D.places` of places and a space `D.forms` of forms of a fixed
type at `D.places`. The forms of principal level at finitely many further places make up a
finite-dimensional space with an integral lattice. Functions on the systems of eigenvalues act on
this space, by a scalar on the forms of each system. Those that keep integral forms make up a closed
integral Hecke algebra. At the auxiliary places, translations and the action of `GL_N` over the
residue fields give operators that commute with this algebra.

## Main definitions and results

* `New.Patching.TaylorWilesPlaces`: Frobenius data at places `w j` whose residue fields have
  order ≡ 1 mod m.
* `New.Patching.BaseLevel.formsOfLevel`: the forms of that type and principal level at `L`, with the
  lattice `New.Patching.BaseLevel.ellIntegralForms` of integral forms and the algebra
  `New.Patching.BaseLevel.integralEnd` that keeps it.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the functions whose
  operator keeps integral forms, and their action; `New.Patching.BaseLevel.isClosed_heckeAlgebra`:
  they form a closed set for the product topology on functions from systems to `PadicAlgCl ℓ`.
* `New.Patching.BaseLevel.localOperators`: the operators that come from translations at one place
  `w j`. They commute with the Hecke algebra.
* `New.Patching.BaseLevel.residueRep`: the action of the groups `GL_N` over the residue fields,
  `N = |n|`; its fixed forms are those of base level
  (`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`).
* `New.Patching.BaseLevel.exists_higman_operator`: for a finite group `Δ` embedded in the product of
  the groups `GL_N` over the residue fields at the places `w j` (all off level), an operator `Ψ`
  with `∑ g⁻¹ Ψ g = c`.

Notions from other files:
* `New.levelOf`: The elements of K₀ = `stdLevel E n` whose reductions modulo the places w_i lie in a
  subgroup H of ∏_i GL_n(k_{w_i}); for H = ⊥ this is the principal level at these places.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Patching.Isotypic`: An isotypic space of forms: for a system t of Hecke eigenvalues at the
  finite places, the forms that are Hecke eigenforms with eigenvalues t at almost all places.
* `New.Patching.localFormRep`: The action of GL_N(E_w), N = |n|, on forms at a split place w.

## Relation to the literature

Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers. Here
the setting is integral forms of principal level on a definite unitary group, with any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness holds
only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles, Ann. Math.
141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008), §3.
-/

noncomputable section

/-!
## Auxiliary places, base level and integral forms

* `New.Patching.TaylorWilesPlaces`, `New.Patching.BaseLevel`: the auxiliary places and the base
  data.
* `New.Patching.BaseLevel.ellIntegralForms`, `New.Patching.BaseLevel.formsOfLevel`,
  `New.Patching.BaseLevel.integralEnd`: the integral forms, the forms of level `L`, and the
  endomorphisms of the latter that keep integral forms.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of
  eigenvalues that occur, and the places at which all of them have their eigenvalues.
-/

namespace New.Patching

open Gf NumberField Module Algebra NormedField

variable {ℓ : ℕ} (E J : Type)
  {n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (V : Space E n 1) (κ : Weight E) (m : ℕ)

/-- Auxiliary places as in the Taylor–Wiles method: for each index `j` a Frobenius datum at a
finite place `w j` of `E`, such that no two of these places are equal or conjugate and `m` divides
`q_j − 1`, where `q_j` is the order of the residue field at `w j`. -/
structure TaylorWilesPlaces (E J : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ)
    [Algebra E Ω] where
  /-- For each index `j`, the Frobenius datum at the place `w j`. -/
  frobData : J → FrobeniusDatum E
  /-- No two of the places `w j` are equal or conjugate. -/
  apart : IsConjApart (frobData · |>.place)
  /-- `m` divides `q_j − 1` for each `j`. -/
  dvd_q_sub_one (j : J) : m ∣ (frobData j).place.q - 1

variable {E J}

/-- The place `w j` of `Q`: the finite place of its Frobenius datum with index `j`. -/
abbrev TaylorWilesPlaces.place {E : Type} [Field E] [NumberField E] [IsCMField E]
    {m : ℕ} [Algebra E Ω] (Q : TaylorWilesPlaces E J m) (j : J) :
    FinPlace E :=
  (Q.frobData j).place

attribute [instance] TaylorWilesPlaces.apart

/-! ### The base level and deeper levels -/

/-- Base data: a finite set `places` of places; a space `forms` of forms of fixed type at `places`;
a common multiple m of the orders of all stabilisers Γ ∩ gK₀g⁻¹. Here Γ is the group of rational
points and K₀ = `stdLevel E n`. -/
structure BaseLevel where
  /-- The finite set of places of the level. -/
  places : Finset (FinPlace E)
  /-- The space of forms of weight `κ` that have the given type at `places`. -/
  forms : Submodule ℂ (V.forms κ)
  /-- `forms` is kept by every operator that commutes with the maximal level at the places of
  `places` and their conjugates. -/
  map_mem_forms (T : V.forms κ →ₗ[ℂ] V.forms κ) :
    (∀ k : stdLevel E n, Commute (V.formTranslation κ (componentOn n places k)) T) → forms ≤
      forms.comap T
  /-- Some open subgroup acts on `forms` by a character, through its components at the places of
  `places` and their conjugates. -/
  exists_level :
    ∃ (K : Subgroup (Gf E n)) (χ : K →* ℂ),
      K.IsOpen ∧ forms ≤ levelSpace ((V.formTranslation κ).comp (componentOn n places)) K χ
  /-- `m` is a multiple of the order of each stabiliser `Γ ∩ g K₀ g⁻¹`, where `Γ` is the group of
  rational points and `K₀ = stdLevel E n`. -/
  card_aut_dvd (g : Gf E n) : Nat.card (classAut V.Γf (stdLevel E n) g) ∣ m

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

/-- Integral forms: the `New.Patching.EllAdicIntegers`-module of forms whose values at all points g
integral above ℓ (the components of g at the places above ℓ lie in the local level) have coordinates
that ιℓ sends to ℓ-adic integers. -/
def ellIntegralForms [ThePrime ℓ] [PadicIso ℓ] : Submodule EllAdicIntegers (V.forms κ) where
  carrier :=
    {f : ↥(V.forms κ) |
      ∀ g ∈ integralAbove n ℓ, ∀ i : WeylIndex n κ.1, ιℓ (f.1 g i) ∈ valuation.integer}
  add_mem' := by simp_all [add_mem]
  zero_mem' := by simp
  -- `ιℓ` sends the image of `c` in `ℂ` back to `c`, an `ℓ`-adic integer
  smul_mem' c f hf g hg i := by
    have h_val :
        ιℓ ((c • f).1 g i) = algebraMap EllAdicIntegers (PadicAlgCl ℓ) c * ιℓ (f.1 g i) := by
      simp [smul_def, iota_ell_algebraMap]
    rw [h_val]
    exact mul_mem c.2 (hf g hg i)

/-- For a finite place `w` not above `ℓ`, the operators generated by the translations supported at
`w` and `w̄` keep the integral forms. -/
lemma localGroupAlgebra_le_endPreserving [ThePrime ℓ] [PadicIso ℓ] {w : FinPlace E}
    (hw : ↑ℓ ∉ w.asIdeal) :
    localGroupAlgebra w ≤ endPreserving (W := V.forms κ) ellIntegralForms := by
  refine adjoin_le ?_
  rintro _ ⟨a, ha, rfl⟩ f hf g hg i
  have h_ne (v : FinPlace E) (hv : ↑ℓ ∈ v.asIdeal) : v ≠ w := by
    rintro rfl
    exact hw hv
  -- `a` has component `1` at the places above `ℓ`, which differ from `w` and `star w`.
  have h_a_one (v : FinPlace E) (hv : ↑ℓ ∈ v.asIdeal) : a.atPlace v = 1 := by
    have hv_star : ↑ℓ ∈ (star v).asIdeal := by rwa [mem_star_place, star_natCast]
    exact mem_supportedOn.mp ha v (h_ne v hv) (h_ne (star v) hv_star)
  have h_mul : g * a ∈ integralAbove n ℓ := by
    refine mem_localLevel.mpr fun v hv ↦ ?_
    rw [map_mul, h_a_one v hv, mul_one]
    exact mem_localLevel.mp hg v hv
  exact hf (g * a) h_mul i

/-- The action of G_f on forms of weight κ on V by right translation through the components at the
places outside `D.places` and its conjugates. -/
abbrev repOff : Gf E n →* V.forms κ →ₗ[ℂ] V.forms κ :=
  (V.formTranslation κ).comp (componentOn n (Set.conjClosure D.places)ᶜ)

/-- The forms in `D.forms` that are fixed by the components off `D.places` and its conjugates of the
principal level subgroup of K₀ at the places L. -/
abbrev formsOfLevel : Submodule ℂ ↥(V.forms κ) :=
  D.forms ⊓ levelSpace D.repOff (levelOf L ⊥)

/-- Systems of eigenvalues of level L: the isotypic spaces that contain a nonzero form of
`New.Patching.BaseLevel.formsOfLevel`. -/
def Eigensystem : Set (Isotypic V κ) :=
  {x : Isotypic V κ | ∃ f ∈ x.val ⊓ D.formsOfLevel L, f ≠ 0}

/-- The places off the level `L`: (a) neither `w` nor its conjugate is in `D.places`, and `w` is not
above `ℓ`; (b) for each system `x` of level `L`, the forms of `x` in `D.formsOfLevel L` lie in
`eigenformsAt V κ w (t w)`, where `t = x.heckeEigenvalues` is the chosen system of eigenvalues that
defines `x`. If `w` splits, (b) says that these forms are spherical at `w` with Hecke eigenvalues
`t w`; otherwise it is no condition. -/
def IsOffLevel [ThePrime ℓ] (w : FinPlace E) : Prop :=
  -- (a) `w` and its conjugate are off `D.places`, and `w` is not above `ℓ`
  w ∉ D.places ∧
  star w ∉ D.places ∧
  ↑ℓ ∉ w.asIdeal ∧
  -- (b) the forms of level `L` in each system have its eigenvalues at `w`
  ∀ x ∈ D.Eigensystem L, x.val ⊓ D.formsOfLevel L ≤ eigenformsAt V κ w (x.heckeEigenvalues w)

/-- An element `k` with component `1` at the places of `D.places` acts through `D.repOff`, the
action through the components off `D.places` and its conjugates, as the plain translation by `k`. -/
lemma repOff_eq_of_mem_trivialOn (k : Gf E n) (hk : k ∈ trivialOn n D.places) :
    D.repOff k = V.formTranslation κ k := by
  -- Cutting off the components at `D.places` and its conjugates leaves `k` unchanged.
  have h_cut : componentOn n (.conjClosure D.places)ᶜ k = k :=
    Gf.ext fun w ↦ by simp_all [← supportedOn_compl]
  rw [repOff, MonoidHom.comp_apply, h_cut]

/-- The `New.Patching.EllAdicIntegers`-algebra of ℂ-linear endomorphisms of the space of forms
`New.Patching.BaseLevel.formsOfLevel` attached to the base data D and the family of finite places
L. -/
@[reducible]
def FormEnd [ThePrime ℓ] [PadicIso ℓ] : Type := End ℂ (D.formsOfLevel L)
  deriving Semiring, Ring, Algebra EllAdicIntegers

/-- The `New.Patching.EllAdicIntegers`-algebra of ℂ-linear endomorphisms of the space of forms
`New.Patching.BaseLevel.formsOfLevel` that preserve its integral forms. -/
abbrev integralEnd [ThePrime ℓ] [PadicIso ℓ] : Subalgebra EllAdicIntegers (D.FormEnd L) :=
  endPreserving (ellIntegralForms.comap ((formsOfLevel L).subtype.restrictScalars EllAdicIntegers))

/-- The forms of the base level, with no auxiliary places, are forms of every level `L`. -/
lemma formsOfLevel_base_le : D.formsOfLevel ![] ≤ D.formsOfLevel L := by
  -- The principal level at the places `L` lies in the level of the empty family of places.
  have h_le : (levelOf L ⊥ : Subgroup (Gf E n)) ≤ levelOf (![] : Fin 0 → FinPlace E) ⊥ :=
    -- The product of the groups over the empty family is trivial.
    fun g hg ↦ mem_levelOf.mpr
      ⟨levelOf_le_stdLevel hg, Subgroup.mem_bot.mpr (Subsingleton.elim _ _)⟩
  exact inf_le_inf_left D.forms (levelSpace_anti h_le)

end BaseLevel

end New.Patching

/-!
## Scalar action of systems and the integral Hecke algebra

For base data `D` (`New.Patching.BaseLevel`) and finitely many places `L`,
`New.Patching.BaseLevel.formsOfLevel` is the space of forms in `V.forms κ` with two properties. At
`D.places` they satisfy the level condition of `D`. Off `D.places` and its conjugates they have
principal level at `L` and maximal level elsewhere.

* The space has finite dimension and is spanned by its isotypic parts
  (`New.Patching.BaseLevel.formsOfLevel_le_of_eigensystem`), so operators can be compared there
  (`New.Patching.BaseLevel.formEnd_ext`).
* The space has only finitely many systems, and almost every place is off the level
  (`New.Patching.BaseLevel.eventually_isOffLevel`).
* `New.Patching.BaseLevel.diagOp`, `New.Patching.BaseLevel.systemAction`: a function `t` from
  systems to `PadicAlgCl ℓ` acts on the part `x` by the scalar `ιℓ.symm (t x)`.
-/

namespace New.Patching.BaseLevel

open NumberField Module Filter LinearMap Submodule Gf DFinsupp

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {c : ℕ} {D : BaseLevel (n := n) V κ c} {J : Type} [Finite J]
  {L : J → FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

open scoped Classical in
/-- The forms of level `L` make up a finite-dimensional space: an open subgroup acts on them by a
character. -/
instance : FiniteDimensional ℂ (D.formsOfLevel L) := by
  -- The group `K ⊓ levelOf L ⊥` is open and acts on `D.formsOfLevel L` through the character `χ`.
  obtain ⟨K, χ, hK, hY⟩ := D.exists_level
  let χ' : ↥(K ⊓ levelOf L ⊥) →* ℂ := χ.comp (Subgroup.inclusion inf_le_left)
  have h_fin : Module.Finite ℂ (levelSpace (V.formTranslation κ) (K ⊓ levelOf L ⊥) χ') :=
    V.finite_formTranslation_levelSpace κ (hK.and isOpen_levelOf) χ'
  have h_le : D.formsOfLevel L ≤ levelSpace (V.formTranslation κ) (K ⊓ levelOf L ⊥) χ' := by
    refine fun f ⟨hf_Y, hf_lev⟩ ↦ mem_levelSpace.mpr fun ⟨k, hk_K, hk_lev⟩ ↦ ?_
    -- `k` is its part at `D.places`, which acts by `χ`, times its part off `D.places`, which fixes
    -- `f`
    have h_split : componentOn n D.places k * componentOn n (.conjClosure D.places)ᶜ k = k := by
      refine Gf.ext fun w ↦ ?_
      -- At `w` one factor keeps the component of `k` and the other is `1`.
      simp only [map_mul, atPlace_componentOn, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff,
        Finset.mem_coe, star_star]
      grind
    have h_fix : V.formTranslation κ (componentOn n (.conjClosure D.places)ᶜ k) f = f := by
      simpa using mem_levelSpace.mp hf_lev ⟨k, hk_lev⟩
    have h_char : V.formTranslation κ (componentOn n D.places k) f = χ ⟨k, hk_K⟩ • f :=
      mem_levelSpace.mp (hY hf_Y) ⟨k, hk_K⟩
    calc
      V.formTranslation κ k f =
          V.formTranslation κ (componentOn n D.places k * componentOn n (.conjClosure D.places)ᶜ k)
            f := by
        rw [h_split]
      _ = χ ⟨k, hk_K⟩ • f := by rw [map_mul, End.mul_apply, h_fix, h_char]
  exact .of_fg ((Finite.iff_fg.mp h_fin).of_le h_le)

/-- Only finitely many systems of eigenvalues have level `L`. -/
instance : Fintype (D.Eigensystem L) := by
  -- Choose a nonzero form of level `L` in each system. These forms are linearly independent in
  -- `D.formsOfLevel L`, which has finite dimension.
  refine Set.Finite.fintype ?_
  have h_exists : ∀ x : D.Eigensystem L,
      ∃ f ∈ (x : Isotypic V κ).val ⊓ D.formsOfLevel L, f ≠ 0 :=
    fun x ↦ x.prop
  choose f hf hf_ne using h_exists
  have h_indep : LinearIndependent ℂ fun x : Eigensystem L ↦ (⟨f x, (hf x).2⟩ : D.formsOfLevel L) :=
    .of_comp (formsOfLevel L).subtype
      (Isotypic.iSupIndep_val.linearIndependent _ (fun x ↦ (hf x).1) hf_ne)
  exact h_indep.finite

/-- A finitely generated space `U` of forms inside an isotypic space `x` lies in
`eigenformsAt V κ w (x.heckeEigenvalues w)` for almost every finite place `w`: its forms are
eigenforms at `w` with the eigenvalues of `x`. -/
lemma _root_.New.Patching.Isotypic.eventually_le_eigenformsAt_of_fg (x : Isotypic V κ)
    (U : Submodule ℂ (V.forms κ)) (hU : U.FG) :
    U ≤ x.val → ∀ᶠ w : FinPlace E in cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w) := by
  -- Each generator is such an eigenform at almost every place, and so is a finite sum.
  refine fg_induction
    (motive := fun U _ ↦
      U ≤ x.val → ∀ᶠ w : FinPlace E in cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w))
    ?_ ?_ U hU
  · intro f h_le
    filter_upwards [Isotypic.mem_iff_eventually.mp (h_le (mem_span_singleton_self f))] with w hw
    exact (span_singleton_le_iff_mem f _).mpr hw
  · intro U₁ U₂ hU₁ hU₂ ih₁ ih₂ h_le
    filter_upwards [ih₁ (le_sup_left.trans h_le), ih₂ (le_sup_right.trans h_le)] with w h₁ h₂
    exact sup_le h₁ h₂

omit [PadicIso ℓ] in
/-- Almost every finite place is off the level `L`: it avoids `D.places`, its conjugates and the
places above `ℓ`, and each system of level `L` has its eigenvalues there. -/
lemma eventually_isOffLevel : ∀ᶠ w : FinPlace E in cofinite, D.IsOffLevel L w := by
  -- Each of the finitely many systems `x` of level `L` has its eigenvalues at almost all places on
  -- `x.val ⊓ D.formsOfLevel L`, a space of finite dimension.
  have h_systems : ∀ᶠ w : FinPlace E in cofinite, ∀ x ∈ D.Eigensystem L,
      x.val ⊓ D.formsOfLevel L ≤ eigenformsAt V κ w (x.heckeEigenvalues w) := by
    refine (Set.toFinite (D.Eigensystem L)).eventually_all.mpr fun x _hx ↦ ?_
    exact x.eventually_le_eigenformsAt_of_fg _ (Finite.iff_fg.mp inferInstance) inf_le_left
  filter_upwards [GaloisRep.eventually_notMem_star_notMem ℓ D.places, h_systems]
    with w ⟨hw_S, hw_star, hw_ell⟩ hw_eig
  exact ⟨hw_S, hw_star, hw_ell, hw_eig⟩

open scoped Classical in
/-- Forms of level `L` are fixed by the elements of K₀ = `stdLevel E n` whose components at the
places of `L` and of `D.places` are `1`. -/
lemma formsOfLevel_le_levelSpace :
    D.formsOfLevel L ≤
      levelSpace (V.formTranslation κ)
        (stdLevel E n ⊓ trivialOn n ↑((Set.finite_range L).toFinset ∪ D.places)) := by
  -- An integral element trivial at `L` and `D.places` lies in the level, where `D.repOff` is the
  -- plain translation.
  refine fun f ⟨_, hf_lev⟩ ↦ mem_levelSpace.mpr fun ⟨k, hk⟩ ↦ ?_
  -- Both facts follow from `hk`.
  have hk_off : k ∈ trivialOn n D.places := by simp_all [trivialOn]
  have hk_lev : k ∈ levelOf L ⊥ := inf_trivialOn_le_levelOf (by simp_all [trivialOn])
  have h_fix : D.repOff k f = f := by simpa using mem_levelSpace.mp hf_lev ⟨k, hk_lev⟩
  -- The level acts through the trivial character: the right side is `1 • f`.
  calc
    V.formTranslation κ k f = D.repOff k f := by rw [D.repOff_eq_of_mem_trivialOn k hk_off]
    _ = f := h_fix
    _ = _ := by simp

/-! ### Functions on systems as operators -/

open scoped Classical in
/-- For a function `t` from systems to `PadicAlgCl ℓ`, a chosen endomorphism of the space of forms
acting on the isotypic space of each system `x` by the scalar `ιℓ.symm (t x)`. -/
@[irreducible]
def diagOp : End ℂ (V.forms κ) :=
  DFinsupp.lsum ℕ (fun x ↦ ιℓ.symm (t x) • x.1.1.subtype) ∘ₗ
    (DFinsupp.lsum ℕ fun x : D.Eigensystem L ↦ x.1.1.subtype).leftInverse

omit [Finite J] in
/-- On the isotypic space of a system `x`, the operator `diagOp t` is the scalar `ιℓ⁻¹ (t x)`. -/
lemma diagOp_apply (x : Eigensystem L) {f : ↥(V.forms κ)} (hf : f ∈ (x : Isotypic V κ).val) :
    diagOp t f = ιℓ.symm (t x) • f := by
  classical
  -- The isotypic spaces are independent, so the sum map is injective and its left inverse sends
  -- `f` to the family supported at `x`.
  have h_inv :
      (lsum ℕ fun y : D.Eigensystem L ↦ (y : Isotypic V κ).val.subtype).leftInverse f =
        .single x ⟨f, hf⟩ := by
    simpa using
      leftInverse_apply_of_inj (ker_eq_bot.mpr Isotypic.iSupIndep_val.dfinsupp_lsum_injective)
        (.single x ⟨f, hf⟩)
  simp [diagOp, h_inv]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The space `New.Patching.BaseLevel.formsOfLevel` is spanned by its eigenforms: a subspace N
containing its intersection with every isotypic space of level L contains all of it. -/
lemma formsOfLevel_le_of_eigensystem {N : Submodule ℂ (V.forms κ)}
    (hN : ∀ x : D.Eigensystem L, (x : Isotypic V κ).val ⊓ D.formsOfLevel L ≤ N) :
    D.formsOfLevel L ≤ N := by
  -- `D.formsOfLevel L` is stable under the Hecke operators at the split places off `L` and
  -- `D.places`, so it is spanned by their common eigenforms (`le_span_isSphericalOff`), each of
  -- which lies in an isotypic space.
  refine (le_span_isSphericalOff _ formsOfLevel_le_levelSpace ?_).trans ?_
  · intro w hw hw_off hw_off' j f hf
    obtain ⟨hf_Y, hf_lev⟩ := Submodule.mem_inf.mp hf
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · -- The type `D.forms` is kept: the operator at `w` commutes with the components at `D.places`.
      have h_comm (k : stdLevel E n) : Commute (V.formTranslation κ (componentOn n D.places k))
          (heckeSplit (V.formTranslation κ) hw j) := by
        -- The component of `k` at `D.places` is trivial at `w`, as `w` and `star w` are off
        -- `D.places`.
        have hk_triv : componentOn n D.places (k : Gf E n) ∈ trivialOn n {w} := by
          simp_all [mem_trivialOn, atPlace_componentOn]
        refine LinearMap.ext fun x ↦ ?_
        rw [End.mul_apply, End.mul_apply]
        exact heckeSplit_comm_of_trivialOn hw j hk_triv
      exact D.map_mem_forms _ h_comm hf_Y
    · -- The level is kept: `f` is spherical at `w`, where the level elements are integral.
      have hf_sph : f ∈ sphericalAt (V.formTranslation κ) w :=
        levelSpace_le_sphericalAt hw_off hw_off' (formsOfLevel_le_levelSpace hf)
      refine mem_levelSpace.mpr fun k ↦ ?_
      have h_comp_int :
          (componentOn n (.conjClosure D.places)ᶜ (k : Gf E n)).atPlace w ∈ localIntGL n w := by
        simp_all [mem_stdLevel_iff.mp (levelOf_le_stdLevel k.prop)]
      have h_fix : D.repOff k f = f := by simpa using mem_levelSpace.mp hf_lev k
      calc
        D.repOff k (heckeSplit (V.formTranslation κ) hw j f) =
            heckeSplit (V.formTranslation κ) hw j (D.repOff k f) :=
          (heckeSplit_comm_of_atPlace_mem hw j hf_sph h_comp_int).symm
        _ = (1 : ↥(levelOf L ⊥) →* ℂ) k • heckeSplit (V.formTranslation κ) hw j f := by
          rw [h_fix, MonoidHom.one_apply, one_smul]
  · refine span_le.mpr ?_
    rintro f ⟨hf, P, hP⟩
    obtain ⟨x, hfx, hf_ne⟩ : ∃ x : Isotypic V κ, f ∈ x.val ∧ f ≠ 0 :=
      exists_isotypic_of_isSphericalOff hP
    have hx : x ∈ D.Eigensystem L := ⟨f, ⟨hfx, hf⟩, hf_ne⟩
    exact hN ⟨x, hx⟩ ⟨hfx, hf⟩

/-- Two endomorphisms of the space `New.Patching.BaseLevel.formsOfLevel` L are equal if they agree
on every form that lies in an isotypic space of a system of level L. -/
lemma formEnd_ext {a b : D.FormEnd L}
    (h_agree :
      ∀ (x : D.Eigensystem L) (y : D.formsOfLevel L), ↑y ∈ (x : Isotypic V κ).val → a y = b y) :
    a = b := by
  -- The forms on which `a` and `b` agree contain the isotypic parts, hence everything.
  have h_le : D.formsOfLevel L ≤ (eqLocus a b).map (formsOfLevel L).subtype :=
    formsOfLevel_le_of_eigensystem fun x y ⟨hy_iso, hy_lev⟩ ↦
      ⟨⟨y, hy_lev⟩, h_agree x ⟨y, hy_lev⟩ hy_iso, rfl⟩
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨z, hz, hz_y⟩ := Submodule.mem_map.mp (h_le y.prop)
  obtain rfl : z = y := Subtype.ext hz_y
  exact hz

/-- The `EllAdicIntegers`-algebra map that sends a function t from the systems of eigenvalues of
level L (`New.Patching.BaseLevel.Eigensystem`) to `PadicAlgCl ℓ` to the operator (in `D.FormEnd L`,
the ℂ-linear endomorphisms; ιℓ : ℂ → `PadicAlgCl ℓ` is the identification fixed by `PadicIso ℓ`) on
`New.Patching.BaseLevel.formsOfLevel` L that multiplies the forms of each system x by the scalar
`ιℓ.symm (t x)`. -/
def systemAction : (D.Eigensystem L → PadicAlgCl ℓ) →ₐ[EllAdicIntegers] D.FormEnd L where
  toFun t :=
    (diagOp t).restrict <|
      formsOfLevel_le_of_eigensystem fun x _ ⟨hf_iso, hf⟩ ↦
        Submodule.mem_comap.2 (diagOp_apply t x hf_iso ▸ smul_mem (formsOfLevel (m := c) (D := D) L)
          (ιℓ.symm (t x)) hf)
  -- Each law is checked on the isotypic spaces, where `diagOp t` is the scalar `ιℓ.symm (t x)`.
  map_one' := formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf])
  map_mul' _ _ :=
    formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf, smul_smul, mul_comm])
  map_zero' := formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf])
  map_add' _ _ := formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf, add_smul])
  commutes' _ :=
    formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf, ← iota_ell_algebraMap])

/-! ### The Hecke algebra -/

/-- The Hecke algebra: the functions t from the systems of level L to `PadicAlgCl ℓ` whose
operator `systemAction t` (multiplication of the forms of each system x by `ιℓ.symm (t x)`) keeps
the integral forms of `New.Patching.BaseLevel.formsOfLevel` L integral. -/
def heckeAlgebra (L : J → FinPlace E) :
    Subalgebra EllAdicIntegers (Eigensystem (m := c) (D := D) L → PadicAlgCl ℓ) :=
  (D.integralEnd (J := J) L).comap systemAction

/-- The `EllAdicIntegers`-algebra map that sends t in the Hecke algebra to its operator
`systemAction t`, which multiplies the forms of each system x by `ιℓ.symm (t x)` and keeps the
integral forms. -/
def heckeAction : D.heckeAlgebra L →ₐ[EllAdicIntegers] D.integralEnd L :=
  (systemAction.comp (heckeAlgebra L).val).codRestrict (D.integralEnd L) fun t ↦ t.2

/-- The Hecke algebra is closed in the space of functions from the systems of level `L` to
`PadicAlgCl ℓ`. -/
lemma isClosed_heckeAlgebra :
    IsClosed (D.heckeAlgebra L : Set (D.Eigensystem L → PadicAlgCl ℓ)) := by
  classical
  -- Membership of `t` says: for every integral form `f` in `D.formsOfLevel L`, point `g` integral
  -- above `ℓ` and coordinate `i`, the value of `systemAction t f` at `g` and `i` is integral.
  change IsClosed {t : D.Eigensystem L → PadicAlgCl ℓ |
    ∀ f ∈ ellIntegralForms.comap ((formsOfLevel L).subtype.restrictScalars EllAdicIntegers),
      ∀ g ∈ integralAbove n ℓ, ∀ i : WeylIndex n κ.fst,
        NormedField.valuation
          (ιℓ (((systemAction t f : V.forms κ) : Gf E n → WeylIndex n κ.fst → ℂ) g i)) ≤ 1}
  -- an intersection over `f`, `hf`, `g`, `hg` and `i` of sets given by one inequality each
  simp only [Set.ofPred_forall]
  iterate 5 refine isClosed_iInter fun _ ↦ ?_
  refine isClosed_le ?_ continuous_const
  -- the value is a finite sum over the systems `x` of `t x` times a constant, continuous in `t`
  simp [systemAction, diagOp, sumAddHom_apply]
  fun_prop

end New.Patching.BaseLevel

/-!
## Operators at the auxiliary places

Fix base data `D : New.Patching.BaseLevel` (a type of forms at a finite set of places, a multiple
`c` of the orders of all stabilisers) and auxiliary split places `w j` given by
`Q : New.Patching.TaylorWilesPlaces`.
-/

section AuxPlaceOperators

namespace New.Patching.BaseLevel

open Pi Fintype Polynomial Algebra Gf stdLevel MonoidHom Subgroup MulAction Module

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] {ν c : ℕ}
  (D : BaseLevel V κ c) [Algebra E Ω]
  (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (j : J)

/-- The isomorphism ∏_j GL_N(k_{w_j}) ≅ ∏_j GL_n(k_{w_j}), N = |n|, that relabels rows and
columns along a chosen ordering of the index set n. -/
abbrev reindexResidueGL {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    (Q : TaylorWilesPlaces E J (ℓ ^ ν)) :
    ((j : J) → GL (Fin (card n)) (ResField (Q.place j))) ≃*
      ((j : J) → GL n (ResField (Q.place j))) :=
  MulEquiv.piCongrRight fun j ↦ (reindexGL (R := ResField (Q.place j)) (equivFin n)).symm

/-! ### Operators at one place and the action of the finite groups -/

/-- The operators at `w j`: the endomorphisms of the forms of principal level at the places
`Q.place` that keep the integral forms and agree there with an element of
`localGroupAlgebra (Q.place j)`, the `EllAdicIntegers`-combinations of translations by elements of
G_f supported at `w j` and its conjugate. -/
def localOperators : Subalgebra EllAdicIntegers (D.integralEnd Q.place) where
  carrier :=
    {a : integralEnd Q.place |
      ∃ b : localGroupAlgebra (Q.place j), ∀ y : ↥(formsOfLevel Q.place), (a.1 y).1 = b.1 y}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by simp [ha, hb]⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨r • 1, by simp⟩

/-- The action of ∏_j GL_N(k_{w_j}), with k_{w_j} = `ResField (Q.place j)` and N = |n|, on forms of
principal level at the places `Q.place`: an element acts by `D.repOff` of a lift to `stdLevel E n`
(`liftResidue`), the translation by its components off `D.places` and its conjugates. It keeps the
integral forms. -/
def residueRep : (∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) →* D.integralEnd Q.place :=
  -- `g` acts through its lift to `stdLevel`, as in the representation `R` on all forms of principal
  -- level
  let R := levelRep (H := ⊥) D.repOff 1 (reindexResidueGL Q).toMonoidHom (by simp)
  { toFun g :=
      ⟨(D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g))).restrict fun y hy ↦
          -- the type `D.forms` is kept, as `D.repOff` commutes with the components at `D.places`
          ⟨D.map_mem_forms _ (fun _ ↦ Commute.map (Gf.ext (by aesop)) (V.formTranslation κ)) hy.1,
            (R g ⟨y, hy.2⟩).2⟩,
        -- integral forms are kept, as the lift is integral above `ℓ`
        fun y hy x hx ↦ hy _ (mul_mem hx (stdLevel_le_localLevel
          (componentOn_mem_stdLevel (by simp))))⟩
    map_one' := by
      ext y : 3
      exact (congrArg Subtype.val (LinearMap.congr_fun R.map_one ⟨_, y.2.2⟩) :)
    map_mul' g h := by
      ext y : 3
      exact (congrArg Subtype.val (LinearMap.congr_fun (R.map_mul g h) ⟨_, y.2.2⟩) :) }

variable {D Q j}

private lemma residueRep_apply_coe (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j)))
    (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q g).val y : V.forms κ) =
      D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g)) y :=
  rfl

/-- A form of principal level at the auxiliary places has the maximal level `stdLevel` off
`D.places` and its conjugates exactly when it is fixed by the group ∏_j GL_N(k_{w_j}), N = |n|. -/
lemma mem_formsOfLevel_empty_iff_residueRep_fixed {y : ↥(formsOfLevel Q.place)} :
    ↑y ∈ D.formsOfLevel ![] ↔
      ∀ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), (D.residueRep Q g).val y = y := by
  obtain ⟨hy_Y, hy_level⟩ := Submodule.mem_inf.1 y.prop
  refine ⟨fun hy g ↦ Subtype.ext ?_, fun hy ↦ ⟨hy_Y, ?_⟩⟩
  · -- `D.residueRep Q g` acts through an element `k` of `stdLevel`, which is in the level of no
    -- places and so fixes a form of base level
    have hk_level : (liftResidue ((reindexResidueGL Q).toMonoidHom g) : Gf E n) ∈ levelOf ![] ⊥ :=
      mem_levelOf.2 ⟨(liftResidue _).prop, Subgroup.mem_bot.2 (funext nofun)⟩
    simpa [residueRep_apply_coe] using
      mem_levelSpace.1 (Submodule.mem_inf.1 hy).2 ⟨_, hk_level⟩
  · -- an element `k` of `stdLevel` acts on `y` as its reduction at the auxiliary places does
    rintro ⟨_, k, hk, rfl⟩
    have h_red : (D.residueRep Q ((reindexResidueGL Q).symm (reduceFamily Q.place k))).val y =
      D.repOff k y :=
      apply_liftResidue_eq (χ := 1) ⟨_, hy_level⟩ k ((reindexResidueGL Q).right_inv _).symm
    simpa [hy] using h_red.symm

/-- An operator at `w j` commutes with the operator of every element t of the Hecke algebra. -/
lemma localOperators.commute_heckeAction {a : integralEnd Q.place} (ha : a ∈ D.localOperators Q j)
    (t : heckeAlgebra Q.place) :
    Commute (heckeAction t) a := by
  -- test on forms `y` of one system `x`: `a` keeps these, and `heckeAction t` acts on them by a
  -- scalar
  obtain ⟨b, hb⟩ := ha
  refine Subtype.ext (formEnd_ext fun x y hy ↦ Subtype.ext ?_)
  have hby : b.val y ∈ (x : Isotypic V κ).val := Isotypic.map_mem b.prop hy
  simp [BaseLevel.heckeAction, systemAction, diagOp_apply _ x, hb, hy, hby]

/-! ### Auxiliary places off the level

In the results below, the hypothesis `hQ`, where it is assumed, says that every place `w j` is off
the base level: `w j` and its conjugate are not in `D.places`, `w j` is not above `ℓ`, and the forms
of base level in each system have its eigenvalues at `w j` (`New.Patching.BaseLevel.IsOffLevel`).
-/

/-- Let the places `w j` be off the base level. For an integral matrix `k` at `w j`, its reduction
placed at the index `j` acts on a form `y` of principal level as `k` does in the representation
`New.Patching.localFormRep` of GL_N(E_{w j}) on forms. -/
lemma residueRep_mulSingle [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (k : localIntGL (Fin (card n)) (Q.place j)) (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q (Pi.mulSingle j (reduceGL k))).val y).val =
      localFormRep V κ (Q.apart.star_ne j j) k y := by
  -- `k'` is `k` with indices in `n`; `x` has component `k'` at `w j` and is `1` off `w j` and
  -- its conjugate, so `D.repOff` does not cut it
  have hk'_int : (reindexGL (equivFin n)).symm (k : GL (Fin (card n)) (LocField (Q.place j))) ∈
      localIntGL n (Q.place j) := by
    obtain ⟨m, hm⟩ := k.prop
    exact ⟨reindexGL (equivFin n).symm m, by rw [← hm]; rfl⟩
  let k' : localIntGL n (Q.place j) := ⟨(reindexGL (equivFin n)).symm k, hk'_int⟩
  let x : stdLevel E n := ⟨ofSplitPlace (Q.apart.star_ne j j) k', by simp⟩
  have x_red : reduceFamily Q.place x = reindexResidueGL Q (mulSingle j (reduceGL k)) :=
    (reduceFamily_ofSplitPlace j k').trans (Function.update_eq_iff.2 (by aesop))
  obtain ⟨h_w_notMem, h_star_w_notMem, -, -⟩ := hQ j
  have x_off : (x : Gf E n) ∈ trivialOn n D.places :=
    supportedOn_compl.le (supportedOn_mono (by simp [h_w_notMem, h_star_w_notMem])
      (ofSplitPlace_mem_supportedOn _ _))
  calc _ = D.repOff x y :=
        apply_liftResidue_eq (χ := 1) ⟨_, (Submodule.mem_inf.1 y.prop).2⟩ x x_red
    _ = V.formTranslation κ x y := by rw [repOff_eq_of_mem_trivialOn _ x_off]

/-- Let the places `w j` be off the base level. An element `g` of GL_N(k_{w j}), placed at the
index `j`, acts by an operator at `w j`. -/
lemma residueRep_mem_localOperators [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (g : GL (Fin (card n)) (ResField (Q.place j))) :
    D.residueRep Q (Pi.mulSingle j g) ∈ D.localOperators Q j := by
  -- `g` is the reduction of an integral `k`, and acts as the translation by `k` at `w j`
  obtain ⟨k, rfl⟩ := reduceGL_surjective g
  exact ⟨⟨localFormRep V κ (Q.apart.star_ne j j) k, subset_adjoin ⟨_, by simp, rfl⟩⟩,
    residueRep_mulSingle hQ k⟩

omit [ThePrime ℓ] [PadicIso ℓ] [Fintype J] in
/-- An element `k` of the principal level at the places `Q.place` has its component at `w j`,
reindexed along the chosen ordering of `n`, in the pro-p Iwahori group: it is integral and reduces
to `1`. -/
private lemma reindexGL_atPlace_mem_proIwahori_of_mem_levelOf {k : Gf E n}
    (hk : k ∈ levelOf Q.place ⊥) : reindexGL (equivFin n) (k.atPlace (Q.place j)) ∈ proIwahori := by
  obtain ⟨m, hm⟩ := mem_stdLevel_iff.1 (levelOf_le_stdLevel hk) (Q.place j)
  obtain ⟨hk_Kf, hk_red⟩ := mem_levelOf.1 hk
  have h_red_one : reduceFamily Q.place ⟨k, hk_Kf⟩ = 1 := Subgroup.mem_bot.1 hk_red
  refine ⟨⟨reindexGL (equivFin n) m, by rw [← hm]; rfl⟩, ?_⟩
  -- `reduceAt_eq_zero` is applied by hand: as a `simp` lemma it makes the kernel check very slow
  have h_entries := fun a b ↦ reduceAt_eq_zero.1 ((map_eq_one n).1 (congrFun h_red_one j) a b)
  simp [reindex_equiv (equivFin n), Gf.atPlace, apply_ite, ite_apply,
    Matrix.one_apply] at h_entries ⊢
  grind

omit [Fintype J] in
/-- Let `w j = Q.place j` be the Taylor–Wiles places, all off the base level (`D.IsOffLevel ![]`).
Let `a` be an operator at `w j`, i.e. an element of `D.localOperators Q j`: an endomorphism of the
forms `formsOfLevel Q.place` that keeps the integral forms and agrees with an
`EllAdicIntegers`-combination of translations supported at `w j` and its conjugate. If the values of
`a` are fixed by the pro-p Iwahori group I₁ = `proIwahori` in the representation
ρ = `New.Patching.localFormRep` of GL_N(E_{w j}), N = |n|, then for g in GL_N(E_{w j}) (stated over
`(Q.frobData j).place`, which is `Q.place j` by definition) and G in `EllAdicIntegers[X]` there is
an operator `b` at `w j` with b(y) = G([I₁gI₁])(a(y)) for all y, where
[I₁gI₁] = `heckeCoset ρ.ρ proIwahori g` is the Hecke operator of the double coset I₁gI₁. -/
lemma exists_localOperators_aeval_hecke (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {a : D.integralEnd Q.place} (ha : a ∈ D.localOperators Q j)
    (g : GL (Fin (card n)) (LocField (Q.frobData j).place)) (G : EllAdicIntegers[X]) :
    let ρ := localFormRep V κ (Q.apart.star_ne j j)
    (∀ y : ↥(formsOfLevel Q.place), (a.val y).val ∈ levelSpace ρ.ρ proIwahori) →
    ∃ b ∈ D.localOperators Q j,
      ∀ y : ↥(formsOfLevel Q.place),
        (b.val y).val = aeval (heckeCoset ρ.ρ proIwahori g) G (a.val y).val := by
  -- The operator `T = G([I₁gI₁])` lies in the algebra of operators at `w j`. It keeps the type
  -- `D.forms`, and on forms fixed by I₁ at `w j` it commutes with the principal level; so `T ∘ a`
  -- keeps the forms of principal level, and it is an operator at `w j`.
  intro ρ ha_fix
  obtain ⟨h_w_notMem, h_star_w_notMem, h_ell_notMem, -⟩ := hQ j
  -- a polynomial in the Hecke operator comes from the group at `w j` and keeps the forms fixed
  -- by `proIwahori`, since the Hecke operator does
  obtain ⟨T_local, T_fix⟩ :
      aeval (heckeCoset ρ.ρ proIwahori g) G ∈
        localGroupAlgebra (Q.place j) ⊓
          endPreserving (.restrictScalars EllAdicIntegers (levelSpace ρ.ρ proIwahori)) := by
    refine adjoin_singleton_le ?_ (G.aeval_mem_adjoin_singleton EllAdicIntegers _)
    exact ⟨heckeFun_mem_localGroupAlgebra (Q.apart.star_ne j j) _, fun _ ↦
      (isHeckeFunction_doubleCoset isOpen_proIwahori g).heckeFun_mem⟩
  -- The operator is abstracted with `generalize`: otherwise the kernel unfolds the Hecke operator.
  generalize aeval (heckeCoset ρ.ρ proIwahori g) G = T at *
  -- `T` commutes with the components at `D.places`, which are trivial at `w j`: it keeps the type
  -- `D.forms`
  have mem_type (y : D.formsOfLevel Q.place) : T (a.val y).val ∈ D.forms := by
    obtain ⟨hy_Y, -⟩ := Submodule.mem_inf.1 (a.val y).prop
    have h_comm_S (k : stdLevel E n) : Commute (V.formTranslation κ (componentOn n D.places k)) T :=
      commute_of_mem_localGroupAlgebra T_local (by simp [h_w_notMem, h_star_w_notMem])
    exact D.map_mem_forms T h_comm_S hy_Y
  have mem_level (y : D.formsOfLevel Q.place) :
      T (a.val y).val ∈ levelSpace D.repOff (levelOf Q.place ⊥) := by
    obtain ⟨-, hy_level⟩ := Submodule.mem_inf.1 (a.val y).prop
    refine mem_levelSpace.2 fun k ↦ ?_
    have k_iwahori : reindexGL (equivFin n) ((k : Gf E n).atPlace (Q.place j)) ∈ proIwahori :=
      reindexGL_atPlace_mem_proIwahori_of_mem_levelOf k.prop
    -- `x` has the component of `k⁻¹` at `w j`; it fixes `a y` and `T (a y)`
    let x : Gf E n := ofSplitPlace (Q.apart.star_ne j j) ((k : Gf E n)⁻¹.atPlace _)
    have x_fix (z : V.forms κ) (hz : z ∈ levelSpace ρ.ρ proIwahori) :
        V.formTranslation κ x z = z := by
      simpa [ρ, x] using hz ⟨_, k_iwahori⟩⁻¹
    -- the part of `k` off `D.places`, times `x`, is trivial at `w j`, so it commutes with `T`
    have h_comm : Commute (D.repOff k * V.formTranslation κ x) T := by
      rw [comp_apply, ← map_mul]
      exact commute_of_mem_localGroupAlgebra T_local (by simp [x, h_w_notMem, h_star_w_notMem])
    calc D.repOff k (T (a.val y).val)
      _ = D.repOff k (V.formTranslation κ x (T (a.val y).val)) := by
        rw [x_fix _ (T_fix _ (ha_fix y))]
      _ = T (D.repOff k (V.formTranslation κ x (a.val y).val)) := LinearMap.congr_fun h_comm.eq _
      _ = _ := by rw [x_fix _ (ha_fix y), mem_levelSpace.1 hy_level k, map_smul]
  -- the operator is `T ∘ a`; it keeps integral forms, as `w j` is not above `ℓ`
  obtain ⟨a', ha'⟩ := ha
  let b : D.integralEnd Q.place :=
    ⟨(T ∘ₗ (D.formsOfLevel Q.place).subtype ∘ₗ a.val).codRestrict _ fun y ↦
      ⟨mem_type y, mem_level y⟩,
      fun y hy ↦ localGroupAlgebra_le_endPreserving h_ell_notMem T_local _ (a.prop y hy)⟩
  refine ⟨b, ⟨⟨T, T_local⟩ * a', fun y ↦ ?_⟩, fun y ↦ rfl⟩
  exact congrArg T (ha' y)

/-- Let `Γ`, `K` be subgroups of `G`, let `π` map `K` and let `ψ` embed a finite group `Δ` into
`H`, and let `c` be a multiple of the orders of all the groups `classAut Γ K g` = Γ ∩ gKg⁻¹. Then
there are weights `u q d` in ℕ, for `q` in `G ⧸ Γ` and `d` in `Δ`, such that
`u (y⁻¹ • q) 1 = u q d` whenever `y` in `K` has `π y = ψ d⁻¹`, and the weights `u q d` add up to
`c` over `d` for each `q`. -/
lemma exists_orbit_weight {G H Δ : Type*} [Group G] [Group H] [Group Δ] [Fintype Δ]
    {Γ K : Subgroup G} (π : K →* H) {ψ : Δ →* H} (hψ : Function.Injective ψ) {c : ℕ}
    (h_aut : ∀ g : G, Nat.card (classAut Γ K g) ∣ c) :
    ∃ u : G ⧸ Γ → Δ → ℕ,
      (∀ (q : G ⧸ Γ) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : G ⧸ Γ, ∑ d : Δ, u q d = c := by
  classical
  -- The preimage of `ψ.range` in `K` acts on `G ⧸ Γ`. Choose `x q` that moves `q` to the chosen
  -- point of its orbit, and let `A q` be the image of the stabiliser of that point. The weight is
  -- `c / #(ψ⁻¹ (A q))` on the coset of the `d` with `π (x q) / ψ d ∈ A q`, and `0` elsewhere.
  have h_out : ∀ a : G ⧸ Γ, orbitRel (comap π ψ.range) (G ⧸ Γ) ⟦a⟧.out a :=
    Quotient.mk_out (s := orbitRel (ψ.range.comap π) (G ⧸ Γ))
  choose x hx using h_out
  let A (q : G ⧸ Γ) : Subgroup H := (stabilizer K ((x q).val • q)).map π
  refine ⟨fun q d ↦ if π (x q) / ψ d ∈ A q then c / card ((A q).comap ψ) else 0, fun q y d hy ↦ ?_,
    fun q ↦ ?_⟩
  · -- `y⁻¹ • q` and `q` lie in one orbit, so they have the same chosen point
    have h_point : (x (y⁻¹ • q)).val • y⁻¹ • q = (x q).val • q := by
      simp only [← Subgroup.smul_def, hx]
      have hy_mem : y ∈ comap π ψ.range := ⟨d⁻¹, hy.symm⟩
      exact congrArg Quotient.out (Quotient.sound ⟨(⟨y, hy_mem⟩ : comap π ψ.range)⁻¹, rfl⟩)
    have h_stab_mem :
        (↑(x (y⁻¹ • q)) * y⁻¹ / ↑(x q) : K) ∈ stabilizer K ((x q).val • q) := by
      simp [mul_smul, h_point, division_def]
    have h_mem : π (x (y⁻¹ • q) * y⁻¹ / x q) ∈ A q := mem_map_of_mem π h_stab_mem
    simp [hy, h_point, A, ← mul_mem_cancel_left (y := π (x q) / ψ d) h_mem]
  · -- the stabiliser of the point `g Γ` in `K` embeds in `classAut Γ K g⁻¹` by conjugation
    have h_stab (p : G ⧸ Γ) : Nat.card (stabilizer K p) ∣ c := by
      obtain ⟨g, rfl⟩ : ∃ a : G, (a : G ⧸ Γ) = p := QuotientGroup.mk_surjective p
      let f : K →* G := (MulAut.conj g⁻¹).toMonoidHom.comp K.subtype
      have h_le : stabilizer K (g : G ⧸ Γ) ≤ (classAut Γ K g⁻¹).comap f := fun k hk ↦ by
        simpa [f, classAut, mul_assoc] using QuotientGroup.eq.mp hk.symm
      calc _ ∣ Nat.card ((classAut Γ K g⁻¹).comap f) := card_dvd_of_le h_le
        _ ∣ Nat.card (classAut Γ K g⁻¹) := card_comap_dvd_of_injective _ f (by simp [f])
        _ ∣ c := h_aut g⁻¹
    have h_dvd : Nat.card ((A q).comap ψ) ∣ c :=
      calc Nat.card ((A q).comap ψ)
        _ ∣ Nat.card (A q) := (A q).card_comap_dvd_of_injective _ hψ
        _ ∣ Nat.card (stabilizer K ((x q).val • q)) := (stabilizer K _).card_map_dvd π
        _ ∣ c := h_stab _
    -- with `ψ k = π (x q)`, substitute `d⁻¹ * k` for `d`: the coset becomes `ψ⁻¹ (A q)`
    obtain ⟨k, hk⟩ : ∃ k : Δ, ψ k = π (x q) := (x q).prop
    have h_cond (d : Δ) : π (x q) / ψ ((Equiv.divLeft k).symm d) ∈ A q ↔ d ∈ (A q).comap ψ := by
      simp [← hk]
    rw [← (Equiv.divLeft k).symm.sum_comp]
    simp_rw [h_cond]
    -- the weight `c / #(ψ⁻¹ (A q))` is summed over `ψ⁻¹ (A q)`, which has order dividing `c`
    simpa [Finset.sum_ite, Fintype.card_subtype] using Nat.mul_div_cancel' h_dvd

/-- Higman's criterion up to c, for auxiliary places `w j` off the base level: for a finite group Δ
embedded by φ in ∏_j GL_N(k_{w_j}), N = |n|, some operator Ψ on forms of principal level that keeps
the integral forms has ∑_{g∈Δ} g⁻¹Ψg = c, with g acting by `New.Patching.BaseLevel.residueRep` and c
the common multiple of the stabiliser orders fixed in `D`. -/
lemma exists_higman_operator (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {Δ : Type*} [Group Δ] [Fintype Δ]
    (φ : Δ →* ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) (hφ : Function.Injective φ) :
    ∃ Ψ : D.integralEnd Q.place, ∑ g : Δ,
      D.residueRep Q (φ g⁻¹) * Ψ * D.residueRep Q (φ g) = c := by
  -- `Ψ` multiplies a form by the weight `g ↦ u g⁻¹ 1` of `exists_orbit_weight`. Conjugated by
  -- `φ d` it multiplies by `u g⁻¹ d`, and these numbers add up to `c`.
  obtain ⟨u, h_shift, h_sum⟩ := exists_orbit_weight (reduceFamily Q.place)
    (ψ := (reindexResidueGL Q).toMonoidHom.comp φ) ((reindexResidueGL Q).injective.comp hφ)
    D.card_aut_dvd
  -- cutting off the components at `D.places` does not change the reductions at the auxiliary places
  have h_cut (x : stdLevel E n) :
      reduceFamily Q.place ⟨_, componentOn_mem_stdLevel (S := (.conjClosure D.places)ᶜ) x.prop⟩ =
        reduceFamily Q.place x :=
    funext fun j ↦ (div_mem_ker_iff _).1 (reduceAt_eq_one_of_atPlace (by simp [forall_and.1 hQ]))
  -- the weight is invariant under the principal level
  have h_inv (q : Gf E n ⧸ V.Γf) (x : Gf E n) (hx : x ∈ levelOf Q.place ⊥) :
      u (x⁻¹ • q) 1 = u q 1 :=
    h_shift q ⟨x, (mem_levelOf.1 hx).1⟩ 1 (by simpa using (mem_levelOf.1 hx).2)
  -- for `x` in the principal level that fixes `f`, the weighted `f` has at `g x` its value at `g`
  have h_weight_mul (f : Gf E n → WeylIndex n κ.fst → ℂ) (x : Gf E n)
      (hx_stab : ∀ g : Gf E n, f (g * x) = f g) (hx_level : x ∈ levelOf Q.place ⊥) (g : Gf E n) :
      u (x⁻¹ • ↑g⁻¹) 1 • f (g * x) = u ↑g⁻¹ 1 • f g := by
    rw [h_inv ↑g⁻¹ x hx_level, hx_stab g]
  -- multiplication by the weight keeps forms: the weight ignores rational points, and the product
  -- is fixed by the stabiliser of `f` intersected with the principal level, which is open
  let T : End ℂ (V.forms κ) :=
    .restrict ((fun g : Gf E n ↦ u ↑g⁻¹ 1) • 1) fun f hf ↦
      ⟨(rightStabilizer _ ⊓ levelOf Q.place ⊥).isOpen_mono
          (fun x hx g ↦ h_weight_mul f x hx.left hx.right g) (.and hf.left isOpen_levelOf),
        by simp [hf.right _, -nsmul_eq_mul]⟩
  have h_comm (k : Gf E n) (hk : k ∈ levelOf Q.place ⊥) : Commute (V.formTranslation κ k) T := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ ?_)
    -- at `g` the sides are the weights at `g k` and at `g` times `f (g k)`; they agree by `h_inv`
    exact congrArg (fun w : ℕ ↦ w • (f : Gf E n → WeylIndex n κ.fst → ℂ) (g * k)) (h_inv ↑g⁻¹ k hk)
  -- so `T` keeps the type at `D.places` and the principal level
  have hT : ∀ f ∈ D.formsOfLevel Q.place, T f ∈ D.formsOfLevel Q.place := by
    intro f hf
    obtain ⟨hf_Y, hf_level⟩ := Submodule.mem_inf.1 hf
    refine ⟨D.map_mem_forms T (fun k ↦ h_comm _ ?_) hf_Y, map_mem_levelSpace_of_commute hf_level ?_⟩
    · -- the part of `k` at `D.places` is trivial at the places `w j`, which are off `D.places`
      exact inf_trivialOn_le_levelOf ⟨componentOn_mem_stdLevel k.prop, by simp [forall_and.1 hQ]⟩
    · rintro ⟨_, x, hx, rfl⟩
      exact h_comm _ ⟨_, (h_cut x).trans hx, rfl⟩
  -- at `g`, `T f` agrees with an integer multiple of `f`, so `T` keeps the integral forms
  use ⟨T.restrict hT, fun f hf g ↦ nsmul_mem hf (u ↑g⁻¹ 1) g⟩
  ext y g i
  -- evaluate at `y`, `g`, `i`, write `c` as `∑ d, u g⁻¹ d`, and compare term by term
  let f : Gf E n → WeylIndex n κ.fst → ℂ := (y : V.forms κ)
  suffices h_terms : ∑ d : Δ,
      (((D.residueRep Q (φ d⁻¹)).val (T.restrict hT ((D.residueRep Q (φ d)).val y)) : V.forms κ) :
        Gf E n → WeylIndex n κ.fst → ℂ) g i = ∑ d : Δ, u ↑g⁻¹ d • f g i by
    simpa [f, ← h_sum ↑g⁻¹, -CharP.cast_eq_zero] using h_terms
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h_cancel : D.residueRep Q (φ d⁻¹) * D.residueRep Q (φ d) = 1 := map_mul_eq_one _ (by simp)
  -- `D.residueRep Q (φ d⁻¹)` translates by `k`, the part off `D.places` of a lift of `φ d⁻¹`; this
  -- turns the weight into `u g⁻¹ d`
  let k : stdLevel E n := ⟨_, componentOn_mem_stdLevel (S := (.conjClosure D.places)ᶜ)
    (liftResidue (((reindexResidueGL Q).toMonoidHom.comp φ) d⁻¹)).prop⟩
  have h_weight : u (k⁻¹ • ↑g⁻¹) 1 = u ↑g⁻¹ d :=
    h_shift ↑g⁻¹ k d ((h_cut _).trans (reduceFamily_liftResidue _))
  -- by definition of `T` the left side is the weight at `g k` times the value of the composite
  calc _ = u (k⁻¹ • ↑g⁻¹) 1 • ((((D.residueRep Q (φ d⁻¹) * D.residueRep Q (φ d)).val y :
          V.forms κ) : Gf E n → WeylIndex n κ.fst → ℂ) g i) := rfl
    _ = u ↑g⁻¹ d • f g i := by
      rw [h_weight, h_cancel]
      rfl

end New.Patching.BaseLevel

end AuxPlaceOperators

end

end GrhPort0

-- Lib.LocalGL.SphericalChainLemma
section GrhPort1

/-!
# Chains of roots of the Hecke polynomial of a spherical vector

Let ρ be a smooth representation of GL_N(E_w) with an invariant scalar product B, q = `w.q` the norm
of w, and x ≠ 0 a vector fixed by GL_N(O_w) = `localIntGL` with eigenvalues t_j for the Hecke
operators `heckeGL ρ j`. Its Hecke polynomial is P = `heckePoly q N t`, where
`heckePoly q m t` = Σ_{j ≤ m} (−1)^j q^(j(j−1)/2) t_j X^(m−j).

* `New.Patching.HasRootChain`: P(dX) is (X − 1)(X − q)⋯(X − q^(t−1)) times a divisor of a given
  polynomial.
* `New.Patching.isRoot_chain_of_norm`: a root c with |c|² q^k = q^N starts a chain c, cq, …,
  cq^(k−1) of roots.
* `New.Patching.pairing_aeval_heckeCoset_eq_zero`: of a chain of roots, the operator U of diag(ϖ, 1,
  …, 1) at the level `proIwahori` sees only the top one. If P is a chain with top root c' times S,
  then x is orthogonal to (U − c') S(U) y for every y fixed by `proIwahori`.
* `New.Patching.chain_lemma`: the common source of both results, with a lower bound for the top root
  of a chain (`New.Patching.le_norm_sq_of_isRoot_of_not_isRoot_mul`).

Notions from other files:
* `New.heckeGL`: The j-th Hecke operator on a representation π of GL_n(E_w): the action
  (`New.heckeFun`) of the indicator function of `New.basicDoubleCoset` j, for K = GL_n(O_w).
* `New.proIwahori`: The pro-p Iwahori subgroup of GL_n(O_w): matrices that are upper triangular with
  ones on the diagonal modulo the maximal ideal. `New.partialHecke ρ r m x` is a partial Hecke sum
  of translates of x, with `partialHecke ρ 0 m x = heckeGL ρ m x` and `partialHecke ρ r 0 x = x`.

## Relation to the literature

Known result: the Satake parameters of unitary unramified representations of GL_N come in chains.
Both statements follow from Tadić's classification of the unitary dual and the geometric lemma of
Bernstein and Zelevinsky. The file proves them directly, by two counts of hyperplanes: a root c with
cq not a root has |c|² ≥ q^(N−2), and with the symmetry y ↦ q^(N−1)/ȳ of the roots this gives the
chain; the same counts let the roots of a chain below the top one be cancelled one at a time.
Source: Tadić, Classification of unitary representations in irreducible representations of general
linear group (non-archimedean case), Ann. ENS 19 (1986); Bernstein, P-invariant distributions on
GL(N), LNM 1041 (1983) for the inequality at the ends of segments.
-/

open ComplexOrder Finset Module New Pi Polynomial Valued Complex

/-- P has the chain of roots d, dq, …, dq^{t−1}, and the other factor divides e after scaling:
P(dX) equals (X − 1)(X − q)⋯(X − q^{t−1}) times a divisor of the polynomial e. -/
def New.Patching.HasRootChain (P e : ℂ[X]) (q d : ℂ) (t : ℕ) : Prop :=
  ∃ S : ℂ[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

variable {E : Type _} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {ρ : Rep ℂ (GL (Fin N) (LocField w))} [IsSmoothRep ρ.ρ]
  {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ} {P : ℂ[X]} {t : ℕ → ℂ}

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- If `U'` is adjoint to `U` on a set `S` that `U` keeps, then on `S` the conjugate of `G`,
evaluated at `U'`, is adjoint to `G (U)`. -/
lemma New.Patching.adjoint_aeval_map_starRingEnd {U U' : End ℂ ρ} (S : Set ρ)
    (adj : ∀ y ∈ S, U y ∈ S ∧ ∀ a : ρ, B (U' a) y = B a (U y)) (G : ℂ[X]) (a : ρ) :
    ∀ y ∈ S, B (aeval U' (G.map (starRingEnd ℂ)) a) y = B a (aeval U G y) := by
  induction G using recOnHorner generalizing a with
  | M0 => simp
  | MC G c _ _ ih => simp_all
  | MX G _ ih => simp_all [mul_comm]

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. Then `x` is the translate by
`diag(ϖ⁻¹, …, ϖ⁻¹)` of the top partial Hecke sum `partialHecke ρ 0 N x`. -/
private lemma New.Patching.eq_apply_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    x = ρ.ρ (diagGL fun _ : Fin N ↦ ϖ⁻¹) (partialHecke ρ.ρ 0 N x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  have h_sum : 0 + (N + 0) = N := by simp
  have h_dual :
      partialHecke ρ' 0 0 x = ρ.ρ (diagGL fun _ : Fin N ↦ ϖ⁻¹) (partialHecke ρ.ρ 0 N x) := by
    simpa [ρ'] using partialHecke_dual hϖ hx N h_sum
  rw [← h_dual, partialHecke_zero_right hx']

omit [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. Then `x` is the translate by
`diag(1, ϖ⁻¹, …, ϖ⁻¹)` of the top partial Hecke sum `partialHecke ρ 1 (N - 1) x`. -/
private lemma New.Patching.eq_apply_partialHecke_one_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    x = ρ.ρ (diagGL fun i : Fin N ↦ if i = 0 then 1 else ϖ⁻¹)
      (partialHecke ρ.ρ 1 (N - 1) x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  have h_sum : 1 + (N - 1 + 0) = N := by grind [NeZero.ne N]
  have h_dual : partialHecke ρ' 1 0 x =
      ρ.ρ (diagGL fun i : Fin N ↦ if i = 0 then 1 else ϖ⁻¹) (partialHecke ρ.ρ 1 (N - 1) x) := by
    simpa [ρ', Nat.lt_one_iff, Fin.val_eq_zero_iff] using partialHecke_dual hϖ hx (N - 1) h_sum
  rw [← h_dual, partialHecke_zero_right hx']

/-- Let `x` be fixed by `GL_N(O_w)`, let `ϖ` be a uniformiser (valuation `exp (-1)`), and let `a` be
the inverse of `ρ(diag(ϖ, 1, …, 1))`. Write `M(y)` for the mean of `ρ` over `proIwahori` applied to
`y`, and let `partialHecke ρ r m x` be the partial Hecke sum of `ρ g x` over the cosets in
`New.partialCosets r m`. If `1 + (i + 1 + j) = N`, the count of `New.partialHecke_hyperplane_count`,
read in the dual representation, gives `q^(N-1) • M(a (partialHecke ρ 1 (i+1) x)) = q^j • (M(a
(partialHecke ρ 0 (i+1) x)) - partialHecke ρ 1 i x)`, where `q = w.q`. -/
lemma New.Patching.compactMean_apply_inv_partialHecke_one_succ
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {i j : ℕ} (h_sum : 1 + (i + 1 + j) = N) :
    (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori
        (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 1 (i + 1) x)) =
      (w.q ^ j : ℂ) • (compactMean ρ.ρ proIwahori
          (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 (i + 1) x)) -
        partialHecke ρ.ρ 1 i x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  -- `diagGL c₀` and `diagGL c₁` are the matrices of `partialHecke_dual` for `m = 0` and `m = 1`
  let c₀ (_ : Fin N) : (LocField w)ˣ := ϖ⁻¹
  let c₁ (i : Fin N) : (LocField w)ˣ := if i = 0 then 1 else ϖ⁻¹
  have single_eq : mulSingle 0 ϖ = c₀⁻¹ * c₁ := by aesop
  have dual₀ (i : ℕ) {j : ℕ} (h_sum : 0 + (i + j) = N) :
      partialHecke ρ' 0 j x = ρ.ρ (diagGL c₀) (partialHecke ρ.ρ 0 i x) := by
    simpa [ρ', c₀] using partialHecke_dual hϖ hx i h_sum
  have dual₁ (i : ℕ) {j : ℕ} (h_sum : 1 + (i + j) = N) :
      partialHecke ρ' 1 j x = ρ.ρ (diagGL c₁) (partialHecke ρ.ρ 1 i x) := by
    simpa [ρ', c₁, Nat.lt_one_iff, Fin.val_eq_zero_iff] using partialHecke_dual hϖ hx i h_sum
  -- the map `φ` is admissible because `diagGL c₁` conjugates `invTransposeGL k⁻¹` into
  -- `proIwahori`
  let φ : End ℂ ρ := compactMean ρ.ρ proIwahori * ρ.ρ (diagGL c₁⁻¹)
  have hφ (k : GL (Fin N) (LocField w)) (h_row : ∀ i ≠ (0 : Fin N), ∀ l ≠ i, k.val i l = 0)
      (hk : k⁻¹ ∈ proIwahori) (z : ρ) : φ (ρ' k⁻¹ z) = φ z := by
    have conj_mem :
        (permGL 1 * diagGL c₁)⁻¹ * invTransposeGL k⁻¹ * (permGL 1 * diagGL c₁) ∈ proIwahori := by
      obtain ⟨-, -, hk_diag⟩ := mem_proIwahori.mp (inv_mem hk)
      obtain ⟨hk_int, -⟩ := hk
      have hk_dual : invTransposeGL k⁻¹ ∈ localIntGL (Fin N) w :=
        (invTransposeGL_mem_intGL _).mpr hk_int
      refine mem_proIwahori_iff_blockParahoric.mpr
        (conj_monomial_mem_blockParahoric c₁ 1 _ (d := 0) ⟨⟨hk_dual, nofun⟩, hk_diag⟩ ?_)
      -- the valuation condition on the entries, row by row
      suffices h_log : ∀ a b : Fin N, k.val b a = 0 ∨
          ((if b = 0 then (0 : ℤ) else 1) + if b < a then 1 else 0) ≤ if a = 0 then 0 else 1 by
        simpa [c₁, invTransposeGL, transposeGL,
          apply_ite fun u : (LocField w)ˣ ↦ WithZero.log (v u.val), hϖ] using h_log
      grind
    simpa [φ, ρ'] using compactMean_apply (ρ := ρ.ρ) conj_mem (ρ.ρ (diagGL c₁⁻¹) z)
  have h_count : (w.q : ℂ) ^ (Fin.rev (0 : Fin N)).val •
        φ (ρ' (diagGL (mulSingle 0 ϖ)) (partialHecke ρ' ((0 : Fin N).val + 1) j x)) =
      φ ((w.q : ℂ) ^ j • (partialHecke ρ' (0 : Fin N).val (j + 1) x -
        partialHecke ρ' ((0 : Fin N).val + 1) (j + 1) x)) :=
    partialHecke_hyperplane_count hϖ hx' 0 hφ j
  rw [Fin.val_zero, dual₁ _ h_sum, dual₀ (i + 1) (by lia : 0 + (i + 1 + (j + 1)) = N),
    dual₁ i (by lia : 1 + (i + (j + 1)) = N)] at h_count
  have inv_diag (t : Fin N → (LocField w)ˣ) :
      invTransposeGL (diagGL t) = diagGL (t⁻¹ : Fin N → (LocField w)ˣ) :=
    Units.ext (Matrix.diagonal_transpose _)
  -- `partialHecke ρ.ρ 1 i x` is fixed by `proIwahori`, so the mean leaves it unchanged
  have h_fixed : compactMean ρ.ρ proIwahori (partialHecke ρ.ρ 1 i x) = partialHecke ρ.ρ 1 i x :=
    compactMean_eq_self _ (levelSpace_anti (proIwahori_le_blockParahoric fun _ _ h ↦ by omega)
      (partialHecke_mem_levelSpace hx))
  simpa [φ, ρ', single_eq, inv_diag, h_fixed] using h_count

omit [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. The inverse of `ρ(diag(ϖ, 1, …, 1))`
carries the top partial Hecke sum `partialHecke ρ 0 N x` to `partialHecke ρ 1 (N - 1) x`. -/
lemma New.Patching.apply_inv_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x := by
  -- both sides are translates of `x`
  let c₀ (_ : Fin N) : (LocField w)ˣ := ϖ⁻¹
  let c₁ (i : Fin N) : (LocField w)ˣ := if i = 0 then 1 else ϖ⁻¹
  have single_eq : mulSingle 0 ϖ = c₀⁻¹ * c₁ := by aesop
  have h_top : ρ.ρ (diagGL c₀) (partialHecke ρ.ρ 0 N x) =
      ρ.ρ (diagGL c₁) (partialHecke ρ.ρ 1 (N - 1) x) :=
    (eq_apply_partialHecke_zero_top hx hϖ).symm.trans (eq_apply_partialHecke_one_top hx hϖ)
  simpa [single_eq, ρ.ρ.inv_apply_eq_iff] using h_top

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. The top partial Hecke sum
`partialHecke ρ 0 N x` vanishes only for `x = 0`. -/
lemma New.Patching.eq_zero_of_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (h_top : partialHecke ρ.ρ 0 N x = 0) : x = 0 := by
  rw [eq_apply_partialHecke_zero_top hx hϖ, h_top, map_zero]

variable (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) in
include hx in
/-- Let x be fixed by GL_N(O_w) (`hx`) and ϖ a uniformiser, and let a be the inverse of ρ(diag(ϖ, 1,
…, 1)). Then (a) the count of `New.partialHecke_hyperplane_count`, read in the dual representation,
gives, for i + 1 + j = N − 1, a recursion between the mean over `proIwahori` of a applied to the
partial Hecke sums `partialHecke ρ 0` and `partialHecke ρ 1`; (b) a carries `partialHecke ρ 0 N x`
to `partialHecke ρ 1 (N - 1) x`; (c) `partialHecke ρ 0 N x` vanishes only for x = 0. -/
lemma New.Patching.partialHecke_hyperplane_count_dual {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    let a : ρ →ₗ[ℂ] ρ := ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹
    -- (a)
    (∀ i j : ℕ, 1 + (i + 1 + j) = N →
      (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 1 (i + 1) x)) =
        (w.q ^ j : ℂ) •
          (compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 0 (i + 1) x)) -
            partialHecke ρ.ρ 1 i x)) ∧
    -- (b)
    a (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x ∧
    -- (c)
    (partialHecke ρ.ρ 0 N x = 0 → x = 0) := by
  intro a
  exact ⟨fun i j h_sum ↦ compactMean_apply_inv_partialHecke_one_succ hx hϖ h_sum,
    apply_inv_partialHecke_zero_top hx hϖ, eq_zero_of_partialHecke_zero_top hx hϖ⟩

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Suppose that `P (U)` kills `y`, and that `(P / (X - c)) (U)` still kills `y` for every root
`c ≠ 0` of `P` for which `q * c` is also a root. Let `P = (∏ i < k, (d X - q ^ i)) * R`. If
`q ^ k / d` is a root of `P`, then `R (U)` kills `y`: the chain `q ^ i / d`, `i < k`, cancels. -/
lemma New.Patching.aeval_cofactor_eq_zero {U : End ℂ ρ} {y : ρ} {P : ℂ[X]} {q d : ℂ} (hq : 1 < q)
    (aeval_P : aeval U P y = 0)
    (two_roots :
      ∀ {c : ℂ} (F : ℂ[X]), (X - C c) * F = P → P.IsRoot (q * c) → c ≠ 0 → aeval U F y = 0)
    (hd : d ≠ 0) (k : ℕ) (R : ℂ[X]) (hroot : P.IsRoot (q ^ k / d))
    (hP : P = (∏ i ∈ range k, (C d * X - C (q ^ i))) * R) :
    aeval U R y = 0 := by
  induction k generalizing R with
  | zero => simpa [hP] using aeval_P
  | succ k ih =>
    simp only [prod_range_succ, mul_assoc, pow_succ', mul_div_assoc] at hP hroot
    -- `U` scales `R (U) y` by `q ^ k / d`, and the shorter product `Q` at `U` kills it.
    have h_root_k : P.IsRoot (q ^ k / d) := by simp [hP, field]
    have eigen_R : U (aeval U R y) = (d⁻¹ * q ^ k) • aeval U R y := by
      -- `-map_pow` is needed: without it the normal forms of `ih` and of the goal differ.
      simpa [sub_eq_zero, ← eq_inv_smul_iff₀ hd, smul_smul, -map_pow] using ih _ h_root_k hP
    set Q : ℂ[X] := ∏ i ∈ range k, (C d * X - C (q ^ i))
    have cancel : (X - C (q ^ k / d)) * (d • Q * R) = P :=
      Polynomial.funext fun a ↦ by simp [hP, field]
    have killed : aeval U Q (aeval U R y) = 0 := by
      simpa [hd] using two_roots _ cancel hroot (by simp [(one_pos.trans hq).ne', hd])
    -- `Q` does not vanish at that scalar, as `1 < q`.
    have eval_ne : Q.eval (d⁻¹ * q ^ k) ≠ 0 := by
      simp +contextual [Q, eval_prod, prod_eq_zero_iff, hd, sub_eq_zero,
        (pow_lt_pow_right₀ hq _).ne']
    rwa [End.aeval_apply_of_mem_apply_eq_smul eigen_R, smul_eq_zero_iff_right eval_ne] at killed

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- If `R (U)` kills every `T j` and the adjoint `U'` of `U` keeps the span of `T 0, …, T n`, then
the conjugate of `R`, evaluated at `U'`, kills `T 0`. -/
lemma New.Patching.aeval_conj_eq_zero {U U' : End ℂ ρ} {T : ℕ → ρ} {R : ℂ[X]} {n : ℕ} {a : ℂ}
    {b c : ℕ → ℂ} (hB : ∀ f ≠ (0 : ρ), 0 < B f f) (adj : ∀ y z : ρ, B (U' y) z = B y (U z))
    (kills_T : ∀ j : ℕ, aeval U R (T j) = 0) (U'_first : U' (T 0) = a • T n)
    (rec_U' : ∀ i < n, U' (T i.succ) = b i • (c i • U' (T 0) - T i)) :
    aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by
  have kills_span (F : ℂ[X]) : ∀ j ≤ n, aeval U R (aeval U' F (T j)) = 0 := by
    induction F using recOnHorner with
    | M0 => simp
    | MC F a _ _ ih => simp +contextual [ih, kills_T]
    | MX F _ ih =>
      rintro (_ | j) hj
      · simp [U'_first, ih]
      · simp [rec_U' j hj, U'_first, ih n, ih j (by lia)]
  -- The vector of the statement lies in that span, so it is orthogonal to itself.
  refine by_contra fun hne ↦ (hB _ hne).ne' ?_
  rw [adjoint_aeval_map_starRingEnd ⊤ (fun y _ ↦ ⟨trivial, fun z ↦ adj z y⟩) R _ _ trivial,
    kills_span _ 0 (Nat.zero_le n), map_zero]

/-- The Hecke polynomial of degree `m + 1` is `X` times that of degree `m`, plus the constant
`(-1) ^ (m + 1) * q ^ ((m + 1).choose 2) * t (m + 1)`. -/
private lemma New.Patching.heckePoly_succ (q m : ℕ) :
    heckePoly q (m + 1) t =
      X * heckePoly q m t + ((-1) ^ (m + 1) * q ^ (m + 1).choose 2 * t (m + 1)) • 1 := by
  ext k
  cases k with
  | zero => simp [coeff_one]
  | succ k => simp [coeff_one]

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let `U (T j) = q ^ j • (t (j + 1) • T 0 - T (j + 1))` for all `j`, and `t 0 • T 0 = T 0`. Then
the Hecke polynomial of degree `m`, evaluated at `U`, sends `T 0` to
`(-1) ^ m * q ^ (m.choose 2)` times `T m`. -/
private lemma New.Patching.aeval_heckePoly_apply (U : End ℂ ρ) (T : ℕ → ρ) {q : ℕ}
    (ht_zero : t 0 • T 0 = T 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ)) (m : ℕ) :
    aeval U (heckePoly q m t) (T 0) = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m := by
  induction m with
  | zero => simpa [heckePoly] using ht_zero
  | succ m ih =>
    -- write the next polynomial by `heckePoly_succ`; `U (T m)` is given by `rec_U`
    suffices h_lin :
        ((-1) ^ m * (q : ℂ) ^ m.choose 2) • (q : ℂ) ^ m • (t (m + 1) • T 0 - T (m + 1)) +
        ((-1) ^ (m + 1) * (q : ℂ) ^ (m + m.choose 2) * t (m + 1)) • T 0 =
        ((-1) ^ (m + 1) * (q : ℂ) ^ (m + m.choose 2)) • T (m + 1) by
      simpa [heckePoly_succ, ih, rec_U, Nat.choose] using h_lin
    module

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- The action of `U'` on the quotient of a Hecke polynomial by `X - c`. Let `p m` be the Hecke
polynomial of degree `m`, with `p m (U) (T 0) = (-1) ^ m * q ^ (m.choose 2) • T m`, let
`T (n + 1) = 0`, and let `U' (T (i + 1)) = q ^ (n - i - 1) • ((t (i + 1) / q ^ n) • U' (T 0) - T i)`
for `i < n` and `U' (T 0) = q ^ n • (t (n + 1))⁻¹ • T n`, as in
`New.Patching.chain_lemma_of_adjoint`. For `m ≤ n + 1` and `c : ℂ` there is a polynomial `D` with
`(X - c) * D = p m - p m (c)` and `U' ((c • D + p m) (U) (T 0)) = (p m (q * c) / q ^ m) • U' (T 0) +
(q ^ n / q) • D (U) (T 0)`. -/
private lemma New.Patching.exists_mul_eq_sub_eval_and_apply (U U' : End ℂ ρ) (T : ℕ → ρ) {q n : ℕ}
    (q_ne : (q : ℂ) ≠ 0) (ht_last : t n.succ ≠ 0) (T_last : T (n + 1) = 0)
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (aeval_p : ∀ m : ℕ, aeval U (heckePoly q m t) (T 0) = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m)
    (m : ℕ) (hm : m ≤ n.succ) (c : ℂ) :
    ∃ D : ℂ[X], (X - C c) * D = heckePoly q m t - C ((heckePoly q m t).eval c) ∧
      U' (aeval U (c • D + heckePoly q m t) (T 0)) =
        ((heckePoly q m t).eval (q * c) / q ^ m) • U' (T 0) +
          (q ^ n / q : ℂ) • aeval U D (T 0) := by
  induction m with
  | zero => exact ⟨0, by simp [heckePoly]⟩
  | succ m ih =>
    obtain ⟨D, hD, hU'⟩ := ih (Nat.lt_of_succ_le hm).le
    refine ⟨c • D + heckePoly q m t, ?_, ?_⟩
    · suffices h_poly : (X - C c) * (C c * D + heckePoly q m t) =
          X * heckePoly q m t - C c * C (eval c (heckePoly q m t)) by
        simpa [heckePoly_succ, smul_eq_C_mul] using h_poly
      linear_combination C c * hD
    · -- express everything by the `T j` and use the recursion for `U'`, or its end if `m = n`
      rw [map_add, LinearMap.add_apply, aeval_p]
      obtain rfl | hm : m = n ∨ m < n := by lia
      · simp [heckePoly_succ, T_last, U'_first, aeval_p, Nat.choose] at hU' ⊢
        linear_combination (norm := match_scalars <;> field) c • hU'
      · simp [heckePoly_succ, rec_U' m hm, aeval_p, Nat.choose, pow_sub₀ _ q_ne hm] at hU' ⊢
        linear_combination (norm := match_scalars <;> field) c • hU'

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- The root bound behind `New.Patching.chain_lemma_of_adjoint`. Let `B` be positive definite, `U'`
adjoint to `U`, `x ≠ 0`, `1 < q` and `a ≠ 0`. Let `z` be an eigenvector of `U` for `c` with
`c • U' z = (a / q ^ (n + 1)) • U' x + (q ^ n / q) • z` and
`c * B x z * (q ^ (n + 1) - 1) = a * B x x`. Then `q ^ (n + 1) / q ^ 2 ≤ ‖c‖ ^ 2`. -/
private lemma New.Patching.le_norm_sq_of_pairing {U U' : End ℂ ρ} {x z : ρ} {c a : ℂ} {q n : ℕ}
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f) (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) (hq : 1 < (q : ℂ))
    (hx_ne : x ≠ 0) (ha : a ≠ 0) (U_z : U z = c • z)
    (U'_z : c • U' z = (a / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z)
    (pair_x : c * B x z * (q ^ (n + 1) - 1) = a * B x x) :
    (q : ℝ) ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2 := by
  have pow_sub_pos : 0 < (q : ℂ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq n.succ_ne_zero)
  have x_pos : 0 < B x x := hB x hx_ne
  -- `z ≠ 0`, as `a ≠ 0`
  have z_pos : 0 < B z z := hB z fun hz ↦ ha (by simpa [hz, x_pos.ne'] using pair_x)
  -- Pair the formula for `U' z` with `z`.
  have pair_z : (‖c‖ ^ 2 - q ^ n / q) * B z z = starRingEnd ℂ a / q ^ (n + 1) * (c * B x z) := by
    have paired : starRingEnd ℂ c * (c * B z z) =
        starRingEnd ℂ a / q ^ (n + 1) * (c * B x z) + q ^ n / q * B z z := by
      simpa [adj, U_z] using congrArg (fun y : ρ ↦ B y z) U'_z
    linear_combination paired - B z z * mul_conj' c
  have gap : (‖c‖ ^ 2 - q ^ (n + 1) / q ^ 2 : ℂ) =
      ‖a‖ ^ 2 * B x x / q ^ (n + 1) / ((q ^ (n + 1) - 1) * B z z) := by
    rw [eq_div_iff (mul_pos pow_sub_pos z_pos).ne', ← mul_conj' a]
    linear_combination (norm := field) (q ^ (n + 1) - 1) * pair_z +
      starRingEnd ℂ a / q ^ (n + 1) * pair_x
  have gap_nonneg : 0 ≤ (‖c‖ ^ 2 - q ^ (n + 1) / q ^ 2 : ℂ) := gap.ge.trans' (by positivity)
  exact real_le_real.mp (by simpa using gap_nonneg)

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- The linear algebra of the chain lemma. Let `B` be a positive definite sesquilinear form, and let
`U`, `U'` be mutually adjoint for `B`. Let `P = heckePoly q (n+1) t` with `1 < q`, `T 0 ≠ 0`,
`t 0 • T 0 = T 0` and `t (n+1) ≠ 0`, and suppose `U (T j) = q^j • (t (j+1) • T 0 - T (j+1))`, `U' (T
(i+1)) = q^(n-i-1) • ((t (i+1) / q^n) • U' (T 0) - T i)` for `i < n`,
`U' (T 0) = q^n • t (n+1)⁻¹ • T n` and `U (T n) = q^n • t (n+1) • T 0`. Then (a) every root `c` of
`P` such that `q * c` is not a root satisfies `q^(n+1) / q^2 ≤ ‖c‖^2`; and (b) if `d ≠ 0`, `q^k / d`
is a root of `P`, and `P = (∏_{i<k} (d X - q^i)) * R`, then `R` with complex-conjugated
coefficients, evaluated at `U'`, kills `T 0`. -/
lemma New.Patching.chain_lemma_of_adjoint (U U' : End ℂ ρ) (T : ℕ → ρ)
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f)
    (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) (adj' : ∀ a y : ρ, B (U a) y = B a (U' y)) {q n : ℕ}
    (hP_def : P = heckePoly q n.succ t) (hq : 1 < (q : ℂ)) (hT_ne : T 0 ≠ 0)
    (ht_zero : t 0 • T 0 = T 0) (ht_last : t n.succ ≠ 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ))
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (U_last : U (T n) = (q : ℂ) ^ n • t n.succ • T 0) :
    -- the top root of a chain is large
    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (q * c) → q ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2) ∧
    -- a chain that goes on by one more root can be cancelled
    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]), P.IsRoot (q ^ k / d) →
      P = (∏ i ∈ range k, (C d * X - C (q ^ i : ℂ))) * R →
      aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by
  -- Write `x = T 0` and `p m` for the Hecke polynomial cut at degree `m`. Each `p m (U) x` is a
  -- multiple of `T m`. For a root `c` of `P`, the vector `z c = (P / (X - c))(U) x` satisfies
  -- `U (z c) = c • z c`, and the recursion for `U'` computes `U' (z c)`; pairing it with `U' x` and
  -- with `z c` gives the bound, and shows `z c = 0` when `q c` is a root too.
  have q_ne : (q : ℂ) ≠ 0 := (one_pos.trans hq).ne'
  have pow_sub_pos : 0 < (q : ℂ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq n.succ_ne_zero)
  have T_last : T (n + 1) = 0 := by simpa [rec_U, q_ne] using U_last
  set x : ρ := T 0
  have aeval_p (m : ℕ) : aeval U (heckePoly q m t) x = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m :=
    aeval_heckePoly_apply U T ht_zero rec_U m
  have aeval_P : aeval U P x = 0 := by simpa [← hP_def, T_last] using aeval_p n.succ
  -- The formula for `U'` on the quotient `D c` of `P - P (c)` by `X - c`.
  have quot (c : ℂ) : ∃ D : ℂ[X], (X - C c) * D = P - C (P.eval c) ∧
      U' (aeval U (c • D + P) x) =
        (P.eval (q * c) / q ^ n.succ) • U' x + (q ^ n / q : ℂ) • aeval U D x := by
    simpa only [← hP_def] using exists_mul_eq_sub_eval_and_apply U U' T q_ne ht_last T_last rec_U'
      U'_first aeval_p n.succ le_rfl c
  choose D hD hU' using quot
  let z (c : ℂ) : ρ := aeval U (D c) x
  have U'_z (c : ℂ) :
      c • U' (z c) = (P.eval (q * c) / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z c := by
    simpa [aeval_P] using hU' c
  have U_z (c : ℂ) (hc : P.IsRoot c) : U (z c) = c • z c := by
    simpa [aeval_P, hc.eq_zero, sub_eq_zero] using congrArg (aeval U · x) (hD c)
  -- Pair the formula for `U' (z c)` with `U' x`, and use `U (U' x) = q ^ (2 n) x`.
  have pair_U' (y : ρ) : B (U' x) (U' y) = q ^ n * q ^ n * B x y := by
    simp [← adj', U'_first, U_last]
    field_simp [ht_last]
  have pair_x (c : ℂ) (hc : P.IsRoot c) :
      c * B x (z c) * (q ^ (n + 1) - 1) = P.eval (q * c) * B x x := by
    have paired : B (U' x) (c • U' (z c)) =
        B (U' x) ((P.eval (q * c) / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z c) := by rw [U'_z c]
    simp only [map_add, map_smul, pair_U', adj _ (z c), U_z c hc, smul_eq_mul] at paired
    linear_combination (norm := field) q / q ^ n * paired
  refine ⟨fun c hc hqc ↦
    -- Pair the formula for `U' (z c)` with `z c`, which is not `0` as `P (q c) ≠ 0`.
    le_norm_sq_of_pairing hB adj hq hT_ne hqc (U_z c hc) (U'_z c) (pair_x c hc), ?_⟩
  -- If `c ≠ 0` and `q c` are roots, then `U' (z c)` is a multiple of `z c`, and `z c` is
  -- orthogonal to `x`, hence to every `G (U) x`, itself included.
  have two_roots {c : ℂ} (F : ℂ[X]) (hF : (X - C c) * F = P) (hqc : P.IsRoot (q * c)) (hc : c ≠ 0) :
      aeval U F x = 0 := by
    have root : P.IsRoot c := by simp [← hF]
    obtain rfl : F = D c :=
      mul_left_cancel₀ (X_sub_C_ne_zero c) (by simp [hF, hD, root.eq_zero])
    have eigen_z : U' (z c) = c⁻¹ • (q ^ n / q : ℂ) • z c := by
      simpa [eq_inv_smul_iff₀ hc, hqc.eq_zero] using U'_z c
    have orth_x : B x (z c) = 0 := by simpa [hqc.eq_zero, hc, pow_sub_pos.ne'] using pair_x c root
    have orth (G : ℂ[X]) : B (aeval U G x) (z c) = 0 := by
      induction G using recOnHorner with
      | M0 => simp
      | MC G a _ _ ih => simp [ih, orth_x]
      | MX G _ ih => simp [← X_mul, adj', eigen_z, ih]
    exact by_contra fun hz ↦ (hB _ hz).ne' (orth _)
  intro d hd k R hroot hP
  have kills_x : aeval U R x = 0 := aeval_cofactor_eq_zero hq aeval_P two_roots hd k R hroot hP
  refine aeval_conj_eq_zero hB adj (fun j ↦ ?_) (U'_first.trans (smul_smul _ _ (T n))) rec_U'
  -- `T j` is a multiple of `p j (U) x` for the Hecke polynomial `p j` of degree `j`, and `R (U)`
  -- commutes with `p j (U)`.
  simpa [aeval_p, kills_x, q_ne] using congrArg (aeval U · x) (mul_comm R (heckePoly q j t))

/-- Let x ≠ 0 be a spherical eigenvector with Hecke polynomial P in a smooth unitary representation
of GL_N(E_w), q the norm of w, ϖ a uniformiser.
* Root bound: if P(c) = 0 and P(qc) ≠ 0, then |c|² ≥ q^(N−2), written q^N / q² to avoid subtraction.
* Orthogonality: let U be the Hecke operator of diag(ϖ, 1, …, 1) for the group `proIwahori`. If
d ≠ 0 and P(X/d) = ∏_{i ≤ k} (X − q^i) · S with S dividing R, so that c, cq, …, cq^k are roots for
c = 1/d, then x is orthogonal to ((dX − q^k) · R(dX))(U) y for every y fixed by `proIwahori`.

The root bound also follows from Tadić's classification of unitary spherical representations of
GL_N; the proof here is direct and does not use the classification. -/
lemma New.Patching.chain_lemma (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w))
    (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t) (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1)) :
    -- root bound: the top root of a chain is large
    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (w.q * c) → w.q ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2) ∧
    -- orthogonality to `x`, once all roots but the top one of a chain of `k + 1` are cancelled
    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]),
      HasRootChain P R w.q d⁻¹ (k + 1) →
      ∀ y ∈ levelSpace ρ.ρ proIwahori,
        B x
          (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
            (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by
  -- Apply `chain_lemma_of_adjoint` to `T j = partialHecke ρ.ρ 1 j x`, `U = u ϖ` and `U' = u ϖ⁻¹`,
  -- where `u g` is `q ^ (N - 1)` times `ρ (diag (g, 1, …, 1))` between two means over `proIwahori`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let u (g : (LocField w)ˣ) : End ℂ ρ :=
    (w.q : ℂ) ^ n •
      (compactMean ρ.ρ proIwahori * ρ.ρ (diagGL (mulSingle 0 g)) * compactMean ρ.ρ proIwahori)
  let T (j : ℕ) : ρ := partialHecke ρ.ρ 1 j x
  have avg_T (j : ℕ) : compactMean ρ.ρ proIwahori (T j) = T j :=
    compactMean_eq_self _
      (levelSpace_anti (proIwahori_le_blockParahoric fun _ _ h ↦ by omega)
        (partialHecke_mem_levelSpace hx))
  have T_zero : T 0 = x := partialHecke_zero_right hx
  have avg_x : compactMean ρ.ρ proIwahori x = x := by simpa only [T_zero] using avg_T 0
  have adj (g : (LocField w)ˣ) (y z : ρ) : B (u g⁻¹ y) z = B y (u g z) := by
    simp [u, mulSingle_inv, hB.adjoint_eq_inv, hB.compactMean_adjoint]
  -- The count of hyperplanes (row `0`, tested by the mean) is the recursion for `U`.
  have rec_U (j : ℕ) : u ϖ (T j) = (w.q : ℂ) ^ j • (t j.succ • x - T j.succ) := by
    simpa [u, T, partialHecke_zero_eq_heckeGL, ht, avg_T, avg_x] using
      partialHecke_hyperplane_count hϖ hx 0 (fun _ _ ↦ compactMean_apply) j
  -- The dual count gives the recursion for `U'`, its top degree, and `t N ≠ 0`.
  obtain ⟨dual, dual_last, dual_ne⟩ := partialHecke_hyperplane_count_dual hx hϖ
  have t_last : t n.succ ≠ 0 := by simpa [partialHecke_zero_eq_heckeGL, ht, hx_ne] using dual_ne
  replace dual_last : t n.succ • ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ x = T n := by
    simpa [partialHecke_zero_eq_heckeGL, ht] using dual_last
  have rec_U' (i : ℕ) (hi : i < n) :
      u ϖ⁻¹ (T i.succ) = (w.q : ℂ) ^ (n - i.succ) • ((t i.succ / w.q ^ n) • u ϖ⁻¹ x - T i) := by
    have hq : (w.q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr w.q_ne_zero)
    simpa [u, T, mulSingle_inv, partialHecke_zero_eq_heckeGL, ht, avg_T, avg_x, smul_smul,
      div_mul_cancel₀ _ hq] using
      dual i (n - i.succ) (by lia)
  have U'_x : u ϖ⁻¹ x = (w.q : ℂ) ^ n • (t n.succ)⁻¹ • T n := by
    rw [← avg_T, ← dual_last]
    simp [u, mulSingle_inv, avg_x, t_last]
  have U_last : u ϖ (T n) = (w.q : ℂ) ^ n • t n.succ • x := by
    simp only [u, LinearMap.smul_apply, End.mul_apply, avg_T]
    simp [← dual_last, avg_x]
  have ht_zero : t 0 • x = x := by rw [← ht, heckeGL_zero hx]
  have linear := chain_lemma_of_adjoint (u ϖ) (u ϖ⁻¹) T hB.pos (adj ϖ) (adj ϖ⁻¹) hP_eq (by simp)
  rw [T_zero] at linear
  obtain ⟨root_bound, kills⟩ := linear hx_ne ht_zero t_last rec_U rec_U' U'_x U_last
  refine ⟨root_bound, ?_⟩
  rintro d hd k _ ⟨S, hS, F, rfl⟩ y hy
  have hP : P = (∏ i ∈ range (k + 1), (C d * X - C (w.q ^ i : ℂ))) * S.comp (C d * X) :=
    Polynomial.funext fun a ↦ by simpa [hd, eval_prod] using congrArg (eval (d * a)) hS
  -- On `proIwahori`-fixed vectors the Hecke operator `H` is `U`, so its adjoint is `U'`.
  set H : End ℂ ρ := heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ))
  have hecke_adj (z : ρ) (hz : z ∈ levelSpace ρ.ρ proIwahori) :
      H z ∈ levelSpace ρ.ρ proIwahori ∧ ∀ a, B (u ϖ⁻¹ a) z = B a (H z) := by
    have hecke_z : H z = u ϖ z := by
      simp [H, u, (heckeCoset_mulSingle_zero_eq hϖ hz).right, hz]
    rw [hecke_z]
    exact ⟨by simp [u], fun a ↦ adj ϖ a z⟩
  -- The cofactor of the first `k` roots, conjugated and evaluated at `U'`, kills `x`.
  set G : ℂ[X] := (C d * X - C (w.q ^ k : ℂ)) * S.comp (C d * X)
  have h_root : P.IsRoot ((w.q : ℂ) ^ k / d) := by simp [hP, prod_range_succ, field]
  have h_factor : P = (∏ i ∈ range k, (C d * X - C (w.q ^ i : ℂ))) * G := by
    rw [hP, prod_range_succ, mul_assoc]
  have killed : aeval (u ϖ⁻¹) (G.map (starRingEnd ℂ)) x = 0 := kills d hd k G h_root h_factor
  have factor : ((X - C (w.q ^ k : ℂ)) * (S * F)).comp (C d * X) = F.comp (C d * X) * G := by
    simp [G]
    ring
  rw [factor, ← adjoint_aeval_map_starRingEnd _ hecke_adj _ x y hy]
  simp [killed]

/-- The top root of a chain is large. Let x ≠ 0 be a spherical Hecke eigenvector in a smooth unitary
representation of GL_N(E_w), with Hecke polynomial P. If P(c) = 0 and P(qc) ≠ 0, then
|c|² ≥ q^(N−2), written q^N / q² to avoid subtraction. -/
lemma New.Patching.le_norm_sq_of_isRoot_of_not_isRoot_mul (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {c : ℂ} (hc : P.IsRoot c)
    (hqc : ¬P.IsRoot (w.q * c)) :
    (w.q : ℝ) ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2 := by
  obtain ⟨h_bound, -⟩ := chain_lemma hB hx hx_ne hP_eq ht (v_uniformizer w)
  exact h_bound c hc hqc

/-- Let x ≠ 0 be a spherical Hecke eigenvector in a smooth unitary representation of GL_N(E_w), with
Hecke polynomial P. If P(c) = 0 and |c|² q^k = q^N, then c, cq, …, cq^(k−1) are all roots of P.

This also follows from Tadić's classification of the unitary spherical representations of GL_N; the
proof here is direct, from `le_norm_sq_of_isRoot_of_not_isRoot_mul` and the symmetry y ↦ q^(N−1)/ȳ
of the roots of P. -/
lemma New.Patching.isRoot_chain_of_norm (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {c : ℂ} {k : ℕ} (hc : P.IsRoot c)
    (h_norm : ‖c‖ ^ 2 * w.q ^ k = w.q ^ N) {i : ℕ} (hi : i < k) :
    P.IsRoot (c * w.q ^ i) := by
  -- The roots of `P` are symmetric under `y ↦ q ^ (N - 1) / star y`, which exchanges `c * q ^ i`
  -- and `c * q ^ (k - 1 - i)`. The lower half of the chain comes from
  -- `le_norm_sq_of_isRoot_of_not_isRoot_mul` by induction.
  have hq0 : (w.q : ℂ) ≠ 0 := by simp [w.q_bounds]
  set z : ℂ := B (ρ (.scalar _ (uniformizer w)) x) x
  -- Up to the centre, the adjoint of the `d`-th Hecke operator is the `(N - d)`-th.
  have h_dual (d b : ℕ) (hN : N = d + b) : star (t d) * B x x = t b * z :=
    calc
      _ = B (heckeGL ρ.ρ d x) x := by simp [ht]
      _ =
        B x (heckeFun ρ.ρ (localIntGL (Fin N) w)
          (fun g ↦ (basicDoubleCoset (Fin N) w d).indicator 1 g⁻¹) x) := by
        simpa [Set.indicator, heckeGL] using
          ((isHeckeFunction_basicDoubleCoset d).heckeFun_adjoint B hx hB.map_map_eq hx).right
      _ = B (ρ (.scalar _ (uniformizer w)) x) (heckeGL ρ.ρ b x) := by
        rw [← heckeGL_dual hx (v_uniformizer w) (by simpa using hN), hB.map_map_eq]
      _ = t b * z := by simp [ht, z]
  -- The symmetry of the roots: compare `star (P y)` with `P y'` term by term.
  have h_reflect (y y' : ℂ) (hy : star y * y' * w.q = w.q ^ N)
      (hy' : P.IsRoot y') : P.IsRoot y := by
    have h_star_eval :
        star (P.eval y) * (B x x * w.q ^ N.choose 2) = (-star y) ^ N * z * P.eval y' := by
      simp only [hP_eq, heckePoly, eval_finsetSum, mul_sum, star_sum, sum_mul]
      -- Term `d` on the left is term `b = N - d` on the right: multiply by `q ^ d`, use `h_dual`.
      conv_rhs => rw [← sum_flip]
      refine sum_congr rfl fun d hd ↦ mul_right_cancel₀ (pow_ne_zero d hq0) ?_
      obtain ⟨b, hN⟩ : ∃ b : ℕ, N = d + b := exists_add_of_le (mem_range_succ_iff.mp hd)
      have h_exp : N.choose 2 + d.choose 2 + d = b.choose 2 + N * d := by
        qify [hN, Nat.cast_choose_two]
        ring
      simp only [show N - d = b by lia, show N - b = d by lia]
      calc
        _ = (-1) ^ d * star y ^ b * (star (t d) * B x x) * w.q ^ (N.choose 2 + d.choose 2 + d) := by
          simp
          ring
        _ = (-1) ^ d * star y ^ b * (t b * z) * (w.q ^ b.choose 2 * (star y * y' * w.q) ^ d) := by
          rw [h_dual d b hN, h_exp, hy, pow_add, pow_mul]
        _ = _ := by
          -- the signs: `(-1) ^ (d + b) * (-1) ^ b = (-1) ^ d`
          have h_sign : (-1 : ℂ) ^ b * (-1) ^ b = 1 := by simp [← mul_pow]
          rw [hN, eval_mul, eval_C, eval_pow, eval_X, neg_pow (star y)]
          linear_combination -((-1) ^ d * star y ^ (b + d) * t b * z * (w.q : ℂ) ^ b.choose 2 *
            y' ^ d * (w.q : ℂ) ^ d) * h_sign
    simpa [hy'.eq_zero, hq0, (hB.pos x hx_ne).ne'] using h_star_eval
  induction i using Nat.strongRec with | ind i ih => ?_
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i + 1 + j = k := Nat.le.dest hi
  -- If `j < i`, then `c * q ^ j` is a root by induction, and so is its mirror image `c * q ^ i`.
  obtain hji | hij : j < i ∨ i ≤ j := lt_or_ge j i
  · refine h_reflect _ _ ?_ (ih j hji (by lia))
    have hC : (‖c‖ : ℂ) ^ 2 * w.q ^ (i + 1 + j) = w.q ^ N := mod_cast h_norm
    simp [← hC, ← Complex.conj_mul']
    ring
  -- Let `0 < i ≤ j`. If `c * q ^ i` is not a root, while `c * q ^ (i - 1)` is,
  -- `le_norm_sq_of_isRoot_of_not_isRoot_mul` bounds `‖c * q ^ (i - 1)‖ ^ 2` below by
  -- `q ^ N / q ^ 2`; with `h_norm` this says `j < i`.
  obtain _ | i := i
  · simpa using hc
  by_contra h_not
  have h_not' : ¬P.IsRoot (w.q * (c * w.q ^ i)) := by grind
  have h_prev : P.IsRoot (c * w.q ^ i) := ih i (Nat.lt_succ_self i) (by lia)
  have h_big : (w.q : ℝ) ^ N / w.q ^ 2 ≤ ‖c * w.q ^ i‖ ^ 2 :=
    le_norm_sq_of_isRoot_of_not_isRoot_mul hB hx hx_ne hP_eq ht h_prev h_not'
  -- multiply by `q ^ k`, use `h_norm`, and compare exponents
  have h_pow : (w.q : ℝ) ^ N * w.q ^ (i + 1 + 1 + j) ≤ w.q ^ N * w.q ^ (2 * i + 2) := by
    rw [div_le_iff₀ (by simp [w.q_bounds]), norm_mul, norm_pow, Complex.norm_natCast] at h_big
    grw [h_big, ← h_norm]
    exact le_of_eq (by ring)
  have hji : j < i + 1 := by
    have h_exp : i + 1 + 1 + j ≤ 2 * i + 2 := (pow_le_pow_iff_right₀ (mod_cast w.one_lt_q)).mp
      (le_of_mul_le_mul_left h_pow (by simp [pow_pos, w.q_bounds]))
    lia
  lia

/-- Of a chain of roots, U sees only the top root. Let x ≠ 0 be a spherical Hecke eigenvector in a
smooth unitary representation of GL_N(E_w), with Hecke polynomial P, and let U be the Hecke operator
of diag(ϖ, 1, …, 1) for the group `proIwahori`. If d ≠ 0 and P(X/d) = ∏_{i ≤ k} (X − q^i) · S with S
dividing R, then x is orthogonal to ((dX − q^k) · R(dX))(U) y for every y fixed by `proIwahori`. -/
lemma New.Patching.pairing_aeval_heckeCoset_eq_zero (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {d : ℂ} (hd : d ≠ 0) {k : ℕ} {R : ℂ[X]}
    (h_chain : HasRootChain P R w.q d⁻¹ (k + 1)) {y : ρ} (hy : y ∈ levelSpace ρ.ρ proIwahori) :
    B x (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
      (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by
  obtain ⟨-, orthogonal⟩ := chain_lemma hB hx hx_ne hP_eq ht hϖ
  exact orthogonal d hd k R h_chain y hy

end GrhPort1

-- New.Congruences.FirstOrder.OnePrime
section GrhPort2

/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.familyCoeff`, `New.Patching.exists_empty_eq_sum_and_insert_eq_mul`: the coefficients
  of `∏ (Nm j + α j ∂ j)` and their properties.
* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`,
  `New.Patching.exists_map_pow_mul_family_eq_mul_norm`: this product times any multiple of
  `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`, and suitable
  multiples of the coefficients factor through the norm.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`,
  `New.Patching.exists_map_valMinAbs_mul_sub_one`: three congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

/-!
## Congruences, norms and the family
-/

section NormsAndFamily

open Finset Subgroup IsComplement MulAction leftTransversals ZMod

namespace New.Patching

universe u

section Congruence

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {m k : ℕ}

/-- A ring map `σ` is a reduction modulo `m / k` if it kills every `x` with `k x ∈ m R`. Then a
congruence `a ≡ b` modulo `m / k` implies `σ a = σ b`; `exists_isReductionMod` gives a `σ` for which
the converse holds. -/
def IsReductionMod (σ : R →+* S) (m k : ℕ) : Prop :=
  ∀ x y : R, k • x = m • y → σ x = 0

lemma IsReductionMod.natCast_eq_zero (hσ : IsReductionMod σ m k) : (m : S) = 0 := by
  rw [← map_natCast σ]
  exact hσ m k (by rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_comm])

/-- Let `R` be an `O`-algebra that has no `k`-torsion, and let `μ ∈ O` satisfy `k μ = m`. There is a
ring map `σ` on `R` that is a reduction modulo `m / k` (it kills `x` if `k x ∈ m R`) and whose
kernel lies in `μ R`. -/
lemma exists_isReductionMod {O : Type*} {R : Type u} [CommRing O] [Ring R] [Algebra O R] {μ : O}
    (hμ : (k : O) * μ = (m : O)) (hk : IsSMulRegular R k) :
    ∃ (S : Type u) (_ : Ring S) (σ : R →+* S),
      IsReductionMod σ m k ∧ ∀ a b : R, σ a = σ b → ∃ y : R, a - b = μ • y := by
  -- Take the quotient map `R → R / μ R`.
  let I : Ideal R := Ideal.span {algebraMap O R μ}
  have mem_I (x : R) : x ∈ I ↔ ∃ y : R, x = μ • y := by
    simp only [I, Ideal.mem_span_singleton', ← Algebra.commutes, ← Algebra.smul_def, eq_comm]
  have : I.IsTwoSided := ⟨fun {x} y hx ↦ by
    obtain ⟨x', rfl⟩ : ∃ x' : R, x = μ • x' := (mem_I x).1 hx
    exact (mem_I _).2 ⟨x' * y, smul_mul_assoc μ x' y⟩⟩
  refine ⟨R ⧸ I, inferInstance, Ideal.Quotient.mk I, fun x y hxy ↦ ?_,
    fun a b hab ↦ (mem_I _).1 (Ideal.Quotient.eq.1 hab)⟩
  have k_smul : k • x = k • μ • y := by
    rw [hxy, ← Nat.cast_smul_eq_nsmul O m, ← Nat.cast_smul_eq_nsmul O k, smul_smul, hμ]
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_I x).2 ⟨y, hk k_smul⟩)

end Congruence

section Norms

variable {Γ R : Type*} [Group Γ] [Fintype Γ] [Ring R] (ρ : Γ →* R) {Ψ : R} {n : ℕ}

/-- The norm `∑ ρ h` is fixed by left multiplication with `ρ g`. -/
lemma mul_sum_monoidHom (g : Γ) : ρ g * ∑ h : Γ, ρ h = ∑ h : Γ, ρ h := by
  simp only [mul_sum, ← map_mul]
  exact Equiv.sum_comp (.mulLeft g) ρ

/-- The norm `∑ ρ h` is fixed by right multiplication with `ρ g`. -/
lemma sum_monoidHom_mul (g : Γ) : (∑ h : Γ, ρ h) * ρ g = ∑ h : Γ, ρ h := by
  simp only [sum_mul, ← map_mul]
  exact Equiv.sum_comp (.mulRight g) ρ

/-- If `∑ g⁻¹ Ψ g = n` and `g A = A` for all `g`, then `n A = Nm Ψ A`, where `g` stands for `ρ g`
and `Nm = ∑ g`. -/
lemma nsmul_eq_norm_mul (hΨ : ∑ g : Γ, ρ g⁻¹ * Ψ * ρ g = n) {A : R} (hA : ∀ g : Γ, ρ g * A = A) :
    n • A = (∑ g : Γ, ρ g) * Ψ * A := by
  have sum_inv : ∑ g, ρ g⁻¹ = ∑ g, ρ g := Equiv.sum_comp (.inv Γ) ρ
  calc n • A = (∑ g, ρ g⁻¹ * Ψ * ρ g) * A := by rw [hΨ, nsmul_eq_mul]
    _ = (∑ g, ρ g⁻¹) * Ψ * A := by simp only [sum_mul, mul_assoc, hA]
    _ = (∑ g, ρ g) * Ψ * A := by rw [sum_inv]

/-- If `∑ g⁻¹ Ψ g = n` and `A g = A` for all `g`, then `n A = A Ψ Nm`, where `g` stands for `ρ g`
and `Nm = ∑ g`. -/
lemma nsmul_eq_mul_norm (hΨ : ∑ g : Γ, ρ g⁻¹ * Ψ * ρ g = n) {A : R} (hA : ∀ g : Γ, A * ρ g = A) :
    n • A = A * Ψ * ∑ g : Γ, ρ g :=
  calc n • A = A * ∑ g, ρ g⁻¹ * Ψ * ρ g := by rw [hΨ, nsmul_eq_mul']
    _ = A * Ψ * ∑ g, ρ g := by simp only [mul_sum, ← mul_assoc, hA]

end Norms

section Family

variable {J R R' : Type*} [Fintype J] [DecidableEq J] [Ring R] [Ring R'] {σ : R →+* R'}
  {Γ : J → Type*} [∀ j : J, Group (Γ j)] [∀ j : J, Fintype (Γ j)]

/-- Let `ρ` map the product of the finite groups `Γ j` to the ring `R`, and let `σ : R → R'` be a
ring map. Write `g` for `ρ g`, `Nm = ∑ g`, and `a ≡ b` for `σ a = σ b`. If `∑ g⁻¹ Ψ g = n` and
`A (g - 1) ≡ 0` for all `g` in each factor `Γ j`, then `n A ≡ A Ψ Nm`. -/
lemma map_nsmul_eq_mul_norm (ρ : (∀ j : J, Γ j) →* R) {Ψ A : R} {n : ℕ}
    (hΨ : ∑ g : (j : J) → Γ j, ρ g⁻¹ * Ψ * ρ g = n)
    (hA : ∀ (j : J) (g : Γ j), σ (A * (ρ (Pi.mulSingle j g) - 1)) = 0) :
    σ (n • A) = σ (A * Ψ * ∑ g : (j : J) → Γ j, ρ g) := by
  -- The hypothesis extends to the whole group, which the factors generate.
  have invariant (g : ∀ j, Γ j) : σ A * σ (ρ g) = σ A := by
    let H : Submonoid (∀ j, Γ j) :=
      { carrier := {g | σ A * σ (ρ g) = σ A}
        mul_mem' := fun {g h} hg hh ↦ by simp_all [← mul_assoc]
        one_mem' := by simp }
    refine Submonoid.pi_mem_of_mulSingle_mem (H := H) g fun j ↦ ?_
    change σ A * σ (ρ (Pi.mulSingle j (g j))) = σ A
    rw [← map_mul, ← sub_eq_zero, ← map_sub, ← mul_sub_one, hA]
  rw [map_nsmul, map_mul, map_mul, map_sum]
  exact nsmul_eq_mul_norm (σ.toMonoidHom.comp ρ) (by simpa using congrArg σ hΨ) invariant

/-- The product `x ↦ ∏ x j` of elements `x j ∈ 𝒜 j` of pairwise commuting subrings of `R`. -/
noncomputable def commutingProd {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) : (∀ j : J, 𝒜 j) →* R :=
  MonoidHom.noncommPiCoprod (fun j ↦ (𝒜 j).subtype.toMonoidHom)
    fun i j hij a b ↦ h𝒜 i j hij a a.property b b.property

/-- In a product of elements of pairwise commuting subrings, any one factor can be written last. -/
lemma commutingProd_update {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) (x : ∀ j : J, 𝒜 j) (j : J)
    (a : 𝒜 j) :
    commutingProd h𝒜 (Function.update x j a) = commutingProd h𝒜 (Function.update x j 1) * a := by
  have split : Function.update x j a = Function.update x j 1 * Pi.mulSingle j a := by
    simpa [← Pi.mulSingle.eq_1] using Function.update_mul x 1 j 1 a
  rw [split, map_mul]
  simp [commutingProd]

/-- A product of sums of elements of pairwise commuting subrings expands as a sum of products:
`∏_j ∑_i x j i = ∑_f ∏_j x j (f j)`. -/
lemma commutingProd_sum {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) {ι : J → Type*}
    [∀ j : J, Fintype (ι j)] (x : ∀ j : J, ι j → 𝒜 j) :
    commutingProd h𝒜 (fun j : J ↦ ∑ i : ι j, x j i) =
      ∑ f : (j : J) → ι j, commutingProd h𝒜 fun j : J ↦ x j (f j) := by
  -- The product is multilinear, because any one factor can be written last.
  let Φ : (∀ j : J, 𝒜 j) →* R := commutingProd h𝒜
  have last (y : ∀ j : J, 𝒜 j) (j : J) (a : 𝒜 j) :
      Φ (Function.update y j a) = Φ (Function.update y j 1) * a := commutingProd_update h𝒜 y j a
  have Φ_add (y : ∀ j : J, 𝒜 j) (j : J) (a b : 𝒜 j) : Φ (Function.update y j (a + b)) =
      Φ (Function.update y j a) + Φ (Function.update y j b) := by
    rw [last y j (a + b), last y j a, last y j b, Subring.coe_add, mul_add]
  have Φ_smul (y : ∀ j : J, 𝒜 j) (j : J) (r : ℕ) (a : 𝒜 j) :
      Φ (Function.update y j (r • a)) = r • Φ (Function.update y j a) := by
    rw [last y j (r • a), last y j a, AddSubgroupClass.coe_nsmul, mul_smul_comm]
  let M : MultilinearMap (RingHom.id ℕ) (fun j : J ↦ 𝒜 j) R := .mk' Φ Φ_add Φ_smul
  exact M.map_sum x

/-- The coefficient `∏_{j ∈ S} ∂ j ∏_{j ∉ S} Nm j` of `∏_{j ∈ S} α j` in the family
`∏ (Nm j + α j ∂ j)` in commuting variables `α j`, where `Nm j` and `∂ j = der j` lie in the `j`-th
of the pairwise commuting subrings `𝒜 j`. -/
noncomputable def familyCoeff {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) (Nm der : ∀ j : J, 𝒜 j)
    (S : Finset J) : R :=
  commutingProd h𝒜 (S.piecewise der Nm)

/-- An element that commutes with all the subrings `𝒜 j` commutes with every product
`familyCoeff h𝒜 Nm der S = ∏_{j ∈ S} der j ∏_{j ∉ S} Nm j` of elements `der j`, `Nm j` of `𝒜 j`. -/
lemma commute_familyCoeff {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) (Nm der : ∀ j : J, 𝒜 j)
    {t : R} (ht : ∀ j : J, ∀ a ∈ 𝒜 j, Commute t a) (S : Finset J) :
    Commute t (familyCoeff h𝒜 Nm der S) :=
  MonoidHom.commute_noncommPiCoprod _ (fun j (a : 𝒜 j) ↦ ht j a a.property) (S.piecewise der Nm)

/-- Let `𝒜 j` be pairwise commuting subrings of `R`, with elements `Nm j` and `der j`, so that
`familyCoeff h𝒜 Nm der S` is the product `∏_{j ∈ S} der j ∏_{j ∉ S} Nm j`. Let `ρ` map the product
of the finite groups `Γ j` to `R`, with `Γ j` going into `𝒜 j`. If `Nm j` is the sum of `ρ` over
`Γ j`, then the product `∏ Nm j` at `S = ∅`, in which no `der j` occurs, is the sum of `ρ` over the
whole group. -/
lemma familyCoeff_empty (ρ : (∀ j : J, Γ j) →* R) {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b)
    (hρ : ∀ (j : J) (g : Γ j), ρ (Pi.mulSingle j g) ∈ 𝒜 j) {Nm : ∀ j : J, 𝒜 j}
    (h_norm : ∀ j : J, (Nm j : R) = ∑ g : Γ j, ρ (Pi.mulSingle j g)) (der : ∀ j : J, 𝒜 j) :
    familyCoeff h𝒜 Nm der ∅ = ∑ g : (j : J) → Γ j, ρ g := by
  let r (j : J) (g : Γ j) : 𝒜 j := ⟨ρ (Pi.mulSingle j g), hρ j g⟩
  have norm_eq : Nm = fun j ↦ ∑ g : Γ j, r j g := funext fun j ↦ Subtype.ext (by simp [h_norm, r])
  have prod_single (g : ∀ j : J, Γ j) : commutingProd h𝒜 (fun j ↦ r j (g j)) = ρ g :=
    DFunLike.congr_fun (MonoidHom.noncommPiCoprodEquiv.right_inv ρ) g
  calc familyCoeff h𝒜 Nm der ∅ = commutingProd h𝒜 fun j ↦ ∑ g : Γ j, r j g := by
        rw [familyCoeff, piecewise_empty, norm_eq]
    _ = ∑ g : (j : J) → Γ j, commutingProd h𝒜 fun j ↦ r j (g j) := commutingProd_sum h𝒜 r
    _ = ∑ g : (j : J) → Γ j, ρ g := sum_congr rfl fun g _ ↦ prod_single g

/-- Let `Nm j` and `∂ j = der j` lie in the `j`-th of the pairwise commuting subrings `𝒜 j` of `R`.
Then `familyCoeff h𝒜 Nm der S` is the coefficient of `∏_{i ∈ S} α i` in the product
`∏ (Nm i + α i ∂ i)` in commuting variables `α i`. For `j ∉ S` the coefficients at `S` and at
`insert j S` differ only in the factor at `j`: they are `N' Nm j` and `N' ∂ j` for one `N'`. -/
lemma exists_familyCoeff_eq_mul {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) (Nm der : ∀ j : J, 𝒜 j)
    {j : J} {S : Finset J} (hj : j ∉ S) :
    ∃ N' : R,
      familyCoeff h𝒜 Nm der S = N' * Nm j ∧
      familyCoeff h𝒜 Nm der (insert j S) = N' * der j := by
  refine ⟨commutingProd h𝒜 (Function.update (S.piecewise der Nm) j 1), ?_, ?_⟩
  · rw [← commutingProd_update, ← piecewise_eq_of_notMem S der Nm hj, Function.update_eq_self,
      familyCoeff]
  · rw [← commutingProd_update, familyCoeff, piecewise_insert]

/-- Let `ρ` map the product of the finite groups `Γ j` to the ring `R`. Let `𝒜 j` be pairwise
commuting subrings that contain `der j` and the image of `Γ j`. Let `Nm j` be the sum of `ρ` over
`Γ j`. There are elements `N S` that commute with every `t` commuting with all `𝒜 j`, such that
`N ∅` is the sum of `ρ` over the whole group and, for `j ∉ S`, `N S = N' * Nm j` and
`N (insert j S) = N' * der j` for some `N'`. One may take `N S` to be the coefficient of
`∏_{j ∈ S} α j` in `∏ (Nm j + α j * der j)`. -/
lemma exists_empty_eq_sum_and_insert_eq_mul (ρ : (∀ j : J, Γ j) →* R) (𝒜 : J → Subring R)
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b)
    (hρ : ∀ (j : J) (g : Γ j), ρ (Pi.mulSingle j g) ∈ 𝒜 j) {der : J → R}
    (h_der : ∀ j : J, der j ∈ 𝒜 j) :
    ∃ N : Finset J → R,
      (∀ t : R, (∀ j : J, ∀ a ∈ 𝒜 j, Commute t a) → ∀ S : Finset J, Commute t (N S)) ∧
      N ∅ = ∑ g : (j : J) → Γ j, ρ g ∧
      ∀ (j : J) (S : Finset J), j ∉ S → ∃ N' : R,
        N S = N' * ∑ g : Γ j, ρ (Pi.mulSingle j g) ∧ N (insert j S) = N' * der j := by
  let Nm (j : J) : 𝒜 j := ⟨∑ g : Γ j, ρ (Pi.mulSingle j g), sum_mem fun g _ ↦ hρ j g⟩
  let der' (j : J) : 𝒜 j := ⟨der j, h_der j⟩
  exact ⟨familyCoeff h𝒜 Nm der', fun t ht ↦ commute_familyCoeff h𝒜 Nm der' ht,
    familyCoeff_empty ρ h𝒜 hρ (fun j ↦ rfl) der',
    fun j S hj ↦ exists_familyCoeff_eq_mul h𝒜 Nm der' hj⟩

/-- For `j ∉ S`, the coefficient of `∏_{i ∈ S} X i` in `G (t - X j r)` is `t` times that in `G`. -/
lemma coeff_mul_C_sub_X_mul_C_of_notMem {J T : Type*} [CommRing T] (G : MvPolynomial J T)
    (t r : T) {j : J} {S : Finset J} (hj : j ∉ S) :
    (G * (.C t - .X j * .C r)).coeff (∑ i ∈ S, .single i 1) =
      t * G.coeff (∑ i ∈ S, .single i 1) := by
  classical
  simp [mul_sub, ← mul_assoc, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_mul_X',
    Finsupp.finsetSum_apply, Finsupp.single_apply, hj]

/-- For `j ∉ S`, the coefficient of `X j ∏_{i ∈ S} X i` in `G (t - X j r)` is `t` times that in `G`
minus `r` times the coefficient of `∏_{i ∈ S} X i` in `G`. -/
lemma coeff_mul_C_sub_X_mul_C_insert {J T : Type*} [DecidableEq J] [CommRing T]
    (G : MvPolynomial J T) (t r : T) {j : J} {S : Finset J} (hj : j ∉ S) :
    (G * (.C t - .X j * .C r)).coeff (∑ i ∈ insert j S, .single i 1) =
      t * G.coeff (∑ i ∈ insert j S, .single i 1) - r * G.coeff (∑ i ∈ S, .single i 1) := by
  rw [mul_sub, mul_left_comm G, MvPolynomial.coeff_sub, sum_insert hj, MvPolynomial.coeff_X_mul]
  simp [mul_comm G]

/-- Let `σ : R → R'` be a ring map, write `a ≡ b` for `σ a = σ b` and `∂ j = der j`, and let the
commutative ring `T` map to `R` by `ac`. Let `𝒩 = ∑_S N S ∏_{i ∈ S} X i` be the polynomial over `R`
with coefficients `N S`, of degree at most one in each of the variables `X i`, which commute with
each other and with `R`. For a polynomial `P` over `T`, the coefficient of `∏_{i ∈ J} X i` in
`𝒩 P` is then the sum over `S` of `N Sᶜ` times the coefficient of `∏_{i ∈ S} X i` in `P`. Suppose
that for `j ∉ S` there is `N'` with `N S = N' Nm j` and `N (insert j S) = N' ∂ j`. If `Nm j t = 0`
and `∂ j t ≡ Nm j r`, then this coefficient is `≡ 0` for every multiple `P = G (t - X j r)`. -/
lemma map_top_coeff_mul_C_sub_X_mul_C_eq_zero {N : Finset J → R} {der : J → R} {T : Type*}
    [CommRing T] (ac : T →+* R) {Nm : J → R}
    (h_factor : ∀ (j : J) (S : Finset J), j ∉ S →
      ∃ N' : R, N S = N' * Nm j ∧ N (insert j S) = N' * der j)
    {j : J} {t r : T} (h_norm : Nm j * ac t = 0) (h_tie : σ (der j * ac t) = σ (Nm j * ac r))
    (G : MvPolynomial J T) :
    σ (∑ S : Finset J,
      N Sᶜ * ac ((G * (.C t - .X j * .C r)).coeff (∑ i ∈ S, .single i 1))) = 0 := by
  -- Pair each `S` without `j` with `insert j S`; the coefficients of `N` at the two complements
  -- differ only in the factor at `j`.
  rw [← powerset_univ, ← insert_erase (mem_univ j), sum_powerset_insert (notMem_erase j _),
    ← sum_add_distrib, map_sum]
  refine sum_eq_zero fun S hS ↦ ?_
  have hj : j ∉ S := fun h ↦ notMem_erase j _ (mem_powerset.1 hS h)
  obtain ⟨N', h_insert, h_S⟩ : ∃ N' : R, N (insert j S)ᶜ = N' * Nm j ∧ N Sᶜ = N' * der j := by
    simpa only [insert_compl_insert hj] using h_factor j (insert j S)ᶜ (by simp)
  have kill (b : T) : N' * Nm j * ac (t * b) = 0 := by
    simp [mul_assoc, ← mul_assoc (Nm j), h_norm]
  have tie (b : T) : σ (N' * der j * ac (t * b)) = σ (N' * Nm j * ac (r * b)) := by
    simpa only [map_mul, mul_assoc] using congrArg (σ N' * · * σ (ac b)) h_tie
  let b : T := G.coeff (∑ i ∈ S, .single i 1)
  let b' : T := G.coeff (∑ i ∈ insert j S, .single i 1)
  rw [map_add, coeff_mul_C_sub_X_mul_C_of_notMem G t r hj, coeff_mul_C_sub_X_mul_C_insert G t r hj,
    h_S, h_insert]
  calc σ (N' * der j * ac (t * b)) + σ (N' * Nm j * ac (t * b' - r * b))
      = σ (N' * Nm j * ac (r * b)) + σ (-(N' * Nm j * ac (r * b))) := by
        rw [tie, map_sub, mul_sub, kill, zero_sub]
    _ = 0 := by rw [map_neg, add_neg_cancel]

/-- Let `ρ` map the product of the finite groups `Γ j` to the ring `R`, and let `σ : R → R'` be a
ring map. Write `g` for `ρ g`, `Nm = ∑ g` for the norm, `Nm j` for the sum over `Γ j`,
`∂ j = der j`, and `a ≡ b` for `σ a = σ b`. Let `N S ∈ R` be indexed by the subsets `S` of `J`, with
`N ∅ = Nm`, and for `j ∉ S` let `N S = N' Nm j` and `N (insert j S) = N' ∂ j` for some `N'`, as for
the coefficients of `∏ (Nm j + α j ∂ j)` in variables `α j`. Let `∑ g⁻¹ Ψ g = n` and `δ = n² δ'`,
where `δ'` commutes with the group and with all `N S`. Suppose that each `g ∈ Γ j` has a `Z` with
`n ∂ j (g - 1) ≡ Nm j Z` and `δ' Nm Z = 0`. Then for `i ≥ #S` there is a `Y` with
`δ ^ i N S ≡ Y Nm`, and `Y = δ ^ i` if `S` is empty. -/
lemma exists_map_pow_mul_family_eq_mul_norm {ρ : (∀ j : J, Γ j) →* R} {N : Finset J → R}
    {der : J → R} {Ψ δ' : R} {n : ℕ} (hΨ : ∑ g : (j : J) → Γ j, ρ g⁻¹ * Ψ * ρ g = n)
    (hδ'ρ : ∀ g : (j : J) → Γ j, Commute δ' (ρ g)) (hδ'N : ∀ S : Finset J, Commute δ' (N S))
    (h_empty : N ∅ = ∑ g : (j : J) → Γ j, ρ g)
    (h_factor : ∀ (j : J) (S : Finset J), j ∉ S → ∃ N' : R,
      N S = N' * ∑ g : Γ j, ρ (Pi.mulSingle j g) ∧ N (insert j S) = N' * der j)
    (h_der : ∀ (j : J) (g : Γ j), ∃ Z : R,
      σ (n • (der j * (ρ (Pi.mulSingle j g) - 1))) = σ ((∑ k : Γ j, ρ (Pi.mulSingle j k)) * Z) ∧
        δ' * (∑ k : (j : J) → Γ j, ρ k) * Z = 0)
    (S : Finset J) {i : ℕ} (hi : #S ≤ i) :
    ∃ Y : R,
      σ ((n ^ 2 • δ') ^ i * N S) = σ (Y * ∑ g : (j : J) → Γ j, ρ g) ∧
      (S = ∅ → Y = (n ^ 2 • δ') ^ i) := by
  -- Induction on `S`. For nonempty `S` write `i = e + 1`; the operator `A = n δ' δ ^ e N S` has
  -- `A (g - 1) ≡ 0`, and `n A = δ ^ (e + 1) N S` factors through the norm.
  set δ : R := n ^ 2 • δ'
  have hδ'δ : Commute δ' δ := (Commute.refl δ').smul_right (n ^ 2)
  have hδ'_norm : Commute δ' (∑ g, ρ g) := .sum_right univ ρ δ' fun g _ ↦ hδ'ρ g
  induction S using Finset.strongInduction generalizing i with | _ S ih
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨δ ^ i, by rw [h_empty], fun _ ↦ rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, i = e + 1 := ⟨i - 1, by grind [Finset.card_pos]⟩
  set A : R := n • (δ' * δ ^ e * N S) with hA
  have invariant (j : J) (g : Γ j) : σ (A * (ρ (Pi.mulSingle j g) - 1)) = 0 := by
    by_cases hj : j ∈ S
    · -- Write `N S = N' ∂ j`, so that `N' Nm j = N (S.erase j)`, to which the induction applies.
      obtain ⟨N', h_erase, h_S⟩ : ∃ N' : R,
          N (S.erase j) = N' * ∑ k : Γ j, ρ (Pi.mulSingle j k) ∧ N S = N' * der j := by
        simpa only [insert_erase hj] using h_factor j (S.erase j) (notMem_erase j S)
      obtain ⟨Z, hZ, hZ_zero⟩ := h_der j g
      obtain ⟨Y, hY⟩ : ∃ Y : R, σ (δ ^ e * N (S.erase j)) = σ (Y * ∑ g, ρ g) :=
        (ih (S.erase j) (erase_ssubset hj) (i := e) (by grind [card_erase_of_mem])).imp
          fun Y ↦ And.left
      -- `δ'` moves to the right of `N (S.erase j)` first: `Y` need not commute with it.
      have h_move : δ' * δ ^ e * N (S.erase j) = δ ^ e * N (S.erase j) * δ' := by
        rw [mul_assoc, ((hδ'δ.pow_right e).mul_right (hδ'N _)).eq]
      calc σ (A * (ρ (Pi.mulSingle j g) - 1))
          = σ (δ' * δ ^ e * N') * σ (n • (der j * (ρ (Pi.mulSingle j g) - 1))) := by
            simp only [hA, h_S, ← map_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = σ (δ' * δ ^ e * N (S.erase j)) * σ Z := by
            simp only [hZ, h_erase, map_mul, mul_assoc]
        _ = σ (Y * (δ' * (∑ g, ρ g) * Z)) := by
            rw [h_move, map_mul, hY, ← map_mul, ← map_mul, mul_assoc Y, ← hδ'_norm.eq]
            simp only [mul_assoc]
        _ = 0 := by rw [hZ_zero, mul_zero, map_zero]
    · -- The norm at `j` is a factor of `N S`.
      obtain ⟨N', h_S⟩ : ∃ N' : R, N S = N' * ∑ k : Γ j, ρ (Pi.mulSingle j k) :=
        (h_factor j S hj).imp fun N' ↦ And.left
      have norm_inv : (∑ k : Γ j, ρ (Pi.mulSingle j k)) * ρ (Pi.mulSingle j g) =
          ∑ k : Γ j, ρ (Pi.mulSingle j k) :=
        sum_monoidHom_mul (ρ.comp (MonoidHom.mulSingle Γ j)) g
      simp only [hA, h_S, smul_mul_assoc, mul_assoc, mul_sub_one, norm_inv, sub_self, map_zero]
  have pow_mul_eq : δ ^ (e + 1) * N S = n • A := by
    rw [hA, smul_smul, ← sq, pow_succ', ← smul_mul_assoc, ← smul_mul_assoc]
  refine ⟨A * Ψ, ?_, fun h ↦ absurd h hS.ne_empty⟩
  rw [pow_mul_eq, map_nsmul_eq_mul_norm ρ hΨ invariant]

end Family

end New.Patching

end NormsAndFamily

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open Valued Finset IsLocalRing Matrix GeneralLinearGroup SpecialLinearGroup

namespace New.Patching

section FiniteField

variable (F : Type) [Field F] (N : ℕ) [NeZero N]

/-- The stabiliser in `GL_N(F)` of the line of the first basis vector. -/
def residueLineStabilizer : Subgroup (GL (Fin N) F) := parabolic fun i : Fin N ↦ min 1 i.val

variable {F N}

/-- A matrix stabilises the line of the first basis vector if and only if its first column
vanishes below the first entry. -/
lemma mem_residueLineStabilizer {g : GL (Fin N) F} :
    g ∈ residueLineStabilizer F N ↔ ∀ i ≠ 0, g i 0 = 0 := by
  change (∀ i j : Fin N, min 1 j.val < min 1 i.val → g i j = 0) ↔ ∀ i ≠ 0, g i 0 = 0
  refine ⟨fun hg i hi ↦ hg i 0 (by grind), fun hg i j hij ↦ ?_⟩
  obtain ⟨rfl, hi⟩ : j = 0 ∧ i ≠ 0 := by grind
  exact hg i hi

/-- If `p` stabilises the line of the first basis vector, then the first column of `h p` is the
first column of `h` times the first entry of `p`. -/
lemma mul_apply_zero_of_mem_residueLineStabilizer (h : GL (Fin N) F) {p : GL (Fin N) F}
    (hp : p ∈ residueLineStabilizer F N) (i : Fin N) : (h * p) i 0 = h i 0 * p 0 0 :=
  calc (h * p) i 0 = ∑ j : Fin N, h i j * p j 0 := Matrix.mul_apply
    _ = h i 0 * p 0 0 := Fintype.sum_eq_single 0 fun j hj ↦ by
        rw [mem_residueLineStabilizer.1 hp j hj, mul_zero]

/-- The first entry `g ↦ g 0 0`, a character of the stabiliser of the line of the first basis
vector: the scalar by which `g` acts on that line. -/
noncomputable def firstEntry : residueLineStabilizer F N →* Fˣ :=
  MonoidHom.toHomUnits
    { toFun g := (g : GL (Fin N) F) 0 0
      map_one' := by simp
      map_mul' g h := mul_apply_zero_of_mem_residueLineStabilizer (g : GL (Fin N) F) h.property 0 }

lemma coe_firstEntry (g : residueLineStabilizer F N) :
    (firstEntry g : F) = (g : GL (Fin N) F) 0 0 := rfl

/-- Let `d = diagGL t` be the diagonal matrix with entries `t i`. If `h⁻¹ d h` stabilises the line
of the first basis vector, then the first column of `h` is an eigenvector of `d`, so the first entry
of `h⁻¹ d h` is `t i` whenever the `i`-th entry of that column is nonzero. -/
lemma firstEntry_conj_diagGL {t : Fin N → Fˣ} {h d : GL (Fin N) F} (hd : d = diagGL t)
    (h_mem : h⁻¹ * d * h ∈ residueLineStabilizer F N) {i : Fin N} (hi : h i 0 ≠ 0) :
    firstEntry ⟨h⁻¹ * d * h, h_mem⟩ = t i := by
  refine Units.ext (mul_left_cancel₀ hi ?_)
  calc h i 0 * firstEntry ⟨h⁻¹ * d * h, h_mem⟩ = (h * (h⁻¹ * d * h)) i 0 :=
        (mul_apply_zero_of_mem_residueLineStabilizer h h_mem i).symm
    _ = (diagGL t * h) i 0 := by rw [mul_assoc, mul_inv_cancel_left, hd]
    _ = h i 0 * t i := by simp [mul_comm]

variable [Finite F]

/-- Let `F` be a finite field, and let `firstEntry` be the character `g ↦ g 0 0` of the stabiliser
in `GL_N(F)` of the line of the first basis vector. Its transfer to `GL_N(F)` takes the value `x` at
the diagonal matrix `diag (x, 1, …, 1)`. -/
lemma transfer_firstEntry_diagGL (x : Fˣ) :
    (firstEntry (F := F) (N := N)).transfer (diagGL (Pi.mulSingle 0 x)) = x := by
  -- The transfer is a product over the orbits of `g = diag (x, 1, …, 1)` on the lines: an orbit of
  -- length `f` through the line of `v` contributes the factor by which `g ^ f` multiplies `v`. The
  -- line of the first basis vector contributes `x`; every other `v` has a nonzero entry that `g`
  -- fixes.
  let H : Subgroup (GL (Fin N) F) := residueLineStabilizer F N
  set g : GL (Fin N) F := diagGL (Pi.mulSingle 0 x) with hg
  let Ω : Type := Quotient (MulAction.orbitRel (Subgroup.zpowers g) (GL (Fin N) F ⧸ H))
  have : Fintype Ω := Fintype.ofFinite Ω
  have g_pow (f : ℕ) : g ^ f = diagGL (Pi.mulSingle 0 (x ^ f)) := by simp [hg, Pi.mulSingle_pow]
  have g_mem : g ∈ H := mem_residueLineStabilizer.2 fun i hi ↦ by simp [g, hi]
  let η₀ : GL (Fin N) F ⧸ H := ↑(1 : GL (Fin N) F)
  have eq_iff (η : GL (Fin N) F ⧸ H) : η₀ = η ↔ η.out ∈ H := by
    conv_lhs => rw [← η.out_eq', QuotientGroup.eq, inv_one, one_mul]
  have fixed (k : GL (Fin N) F) (hk : k ∈ H) : k • η₀ = η₀ := by
    simpa [η₀, QuotientGroup.eq] using hk
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot,
    Fintype.prod_eq_single (⟦η₀⟧ : Ω)]
  · -- The orbit of `η₀` is the single point `η₀`.
    have out_eq : η₀ = (⟦η₀⟧ : Ω).out := by
      obtain ⟨k, hk⟩ :=
        Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers g) (GL (Fin N) F ⧸ H)) η₀
      change (k : GL (Fin N) F) • η₀ = (⟦η₀⟧ : Ω).out at hk
      rw [← hk, fixed k (Subgroup.zpowers_le.2 g_mem k.property)]
    have out_mem : (⟦η₀⟧ : Ω).out.out ∈ H := (eq_iff _).1 out_eq
    have entry_ne : (⟦η₀⟧ : Ω).out.out 0 0 ≠ 0 := (firstEntry ⟨_, out_mem⟩).ne_zero
    have period : Function.minimalPeriod (g • ·) (⟦η₀⟧ : Ω).out = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by rw [← out_eq]; exact fixed g g_mem)
    rw [firstEntry_conj_diagGL (g_pow _) _ entry_ne, period, pow_one, Pi.mulSingle_eq_same]
  · intro q hq
    have not_mem : q.out.out ∉ H := fun h ↦ hq (by rw [(eq_iff q.out).2 h, q.out_eq])
    obtain ⟨i, hi, entry_ne⟩ : ∃ i ≠ 0, q.out.out i 0 ≠ 0 := by
      simpa [H, mem_residueLineStabilizer] using not_mem
    rw [firstEntry_conj_diagGL (g_pow _) _ entry_ne, Pi.mulSingle_eq_of_ne hi]

/-- A character `τ` of `GL n F` with values in `Fˣ`, for a finite field `F`, is trivial on
transvections: `τ` sends the image of each transvection `t` to `1`. -/
lemma map_toGL_transvection_eq_one {n : Type*} [Fintype n] [DecidableEq n] (τ : GL n F →* Fˣ)
    (t : TransvectionStruct n F) : τ (toGL t.toSpecialLinearGroup) = 1 := by
  -- `c ↦ τ (transvection c)` is a homomorphism from a group of order `q` to one of order `q - 1`.
  have : Fintype F := Fintype.ofFinite F
  let ψ : F →+ Additive Fˣ :=
    .mk' (fun c ↦ .ofMul (τ (toGL (transvection t.hij c)))) (by simp [transvection_add])
  have pow_card : τ (toGL t.toSpecialLinearGroup) ^ Fintype.card F = 1 :=
    congrArg Additive.toMul (show Fintype.card F • ψ t.c = 0 by
      rw [← map_nsmul, card_nsmul_eq_zero, map_zero])
  exact Units.ext (by rw [← FiniteField.pow_card (τ (toGL t.toSpecialLinearGroup) : F),
    ← Units.val_pow_eq_pow_val, pow_card])

/-- Let `F` be a finite field, and let `firstEntry` be the character `g ↦ g 0 0` of the stabiliser
in `GL_N(F)` of the line of the first basis vector. Its transfer to `GL_N(F)` takes the value `x` at
the diagonal matrix with `x` in place `i` and `1` elsewhere. -/
lemma transfer_firstEntry_diagGL_mulSingle (i : Fin N) (x : Fˣ) :
    (firstEntry (F := F) (N := N)).transfer (diagGL (Pi.mulSingle i x)) = x := by
  -- Conjugate by the permutation matrix `s` of the transposition of `0` and `i`.
  set τ : GL (Fin N) F →* Fˣ := (firstEntry (F := F) (N := N)).transfer
  let s : GL (Fin N) F := permGL (.swap 0 i)
  have conj : diagGL (Pi.mulSingle i x) * s = s * diagGL (Pi.mulSingle 0 x) := by
    rw [diagGL_mul_permGL, Pi.mulSingle_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
  have τ_conj : τ (diagGL (Pi.mulSingle i x)) = τ (diagGL (Pi.mulSingle 0 x)) :=
    mul_right_cancel (b := τ s) (by rw [← map_mul, conj, map_mul, mul_comm])
  rw [τ_conj, transfer_firstEntry_diagGL]

/-- Let `F` be a finite field, and let `firstEntry` be the character `g ↦ g 0 0` of the stabiliser
in `GL_N(F)` of the line of the first basis vector, the scalar by which `g` acts on that line. Its
transfer to `GL_N(F)` is the determinant. -/
lemma transfer_firstEntry (g : GL (Fin N) F) :
    (firstEntry (F := F) (N := N)).transfer g = GeneralLinearGroup.det g := by
  -- Both sides are characters of `GL_N(F)`, and they agree on diagonal matrices and transvections.
  set τ : GL (Fin N) F →* Fˣ := (firstEntry (F := F) (N := N)).transfer
  have det_single (i : Fin N) (x : Fˣ) :
      GeneralLinearGroup.det (diagGL (Pi.mulSingle i x) : GL (Fin N) F) = x :=
    Units.ext (by simp [← Units.coe_prod])
  have τ_diag : τ.comp diagGL = GeneralLinearGroup.det.comp diagGL :=
    MonoidHom.pi_ext fun i x ↦
      (transfer_firstEntry_diagGL_mulSingle i x).trans (det_single i x).symm
  let P (M : Matrix (Fin N) (Fin N) F) : Prop :=
    ∃ g' : GL (Fin N) F, (g' : Matrix (Fin N) (Fin N) F) = M ∧ τ g' = GeneralLinearGroup.det g'
  suffices P g by simpa [P, Units.val_inj]
  refine diagonal_transvection_induction_of_det_ne_zero P _ g.det_ne_zero ?_ ?_ ?_
  · intro D hD
    have hD_ne (i : Fin N) : D i ≠ 0 := by simp_all [prod_ne_zero_iff]
    exact ⟨diagGL fun i ↦ Units.mk0 (D i) (hD_ne i), rfl, DFunLike.congr_fun τ_diag _⟩
  · exact fun t ↦ ⟨toGL t.toSpecialLinearGroup, rfl, by simp [map_toGL_transvection_eq_one]⟩
  · rintro _ _ - - ⟨g₁, rfl, h₁⟩ ⟨g₂, rfl, h₂⟩
    exact ⟨g₁ * g₂, rfl, by rw [map_mul, map_mul, h₁, h₂]⟩

/-- Let `F` be a finite field, `l` a homomorphism from `Fˣ` to a commutative group, and `firstEntry`
the character `g ↦ g 0 0` of the stabiliser in `GL_N(F)` of the line of the first basis vector. The
transfer of `l ∘ firstEntry` to `GL_N(F)` is `l ∘ det`. -/
lemma transfer_comp_firstEntry {A : Type*} [CommGroup A] (l : Fˣ →* A) :
    (l.comp (firstEntry (N := N))).transfer = l.comp GeneralLinearGroup.det := by
  -- The transfer is a product over the cosets, and `l` commutes with products.
  ext g
  rw [MonoidHom.comp_apply, ← transfer_firstEntry, MonoidHom.transfer_def _ default,
    MonoidHom.transfer_def _ default]
  simp [Subgroup.leftTransversals.diff, map_prod]

end FiniteField

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

open scoped Classical in
/-- The reduction of a unit of `O_w` as a unit of the residue field, and `1` for the other elements
of `E_w`. -/
noncomputable def residueUnit (x : LocField w) : (ResField w)ˣ :=
  if h : IsUnit (residueOrZero x) then h.unit else 1

/-- A unit `x` of the residue field `ResField w` that is the reduction of a local integer
`y : LocInt w` equals `residueUnit z`, where `z : LocField w` is `y` seen in `E_w`. -/
lemma eq_residueUnit {x : (ResField w)ˣ} {y : LocInt w} {z : LocField w}
    (hx : x = residue (LocInt w) y) (hy : (y : LocField w) = z) : x = residueUnit z := by
  have x_eq : (x : ResField w) = residueOrZero z := by rw [hx, ← hy, residueOrZero_coe]
  rw [residueUnit, dite_eq_left (by simp [← x_eq])]
  exact Units.ext x_eq

/-- The reduction of `g ∈ GL_N(O_w)` lies in a subgroup `H` if and only if `g` lies in the open
subgroup `residuePreimage P H hP`, for any property `P` that describes the preimage of `H`. -/
lemma reduceGL_mem_iff_mem_residuePreimage {N : ℕ} {P : GL (Fin N) (LocField w) → Prop}
    {H : Subgroup (GL (Fin N) (ResField w))}
    {hP : ∀ k : localIntGL (Fin N) w, reduceGL k ∈ H ↔ P k} {g : localIntGL (Fin N) w} :
    reduceGL g ∈ H ↔ (g : GL (Fin N) (LocField w)) ∈ residuePreimage P H hP :=
  (hP g).trans (and_iff_right g.property).symm

/-- The reduction of `g ∈ GL_N(O_w)` stabilises the line of the first basis vector if and only if
`g` lies in the parahoric subgroup with blocks of sizes `1` and `N - 1`. -/
lemma reduceGL_mem_residueLineStabilizer_iff {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w} :
    reduceGL g ∈ residueLineStabilizer (ResField w) N ↔
      (g : GL (Fin N) (LocField w)) ∈ blockParahoric (min 1) := by
  unfold residueLineStabilizer blockParahoric
  exact reduceGL_mem_iff_mem_residuePreimage

/-- If the reduction of `g ∈ GL_N(O_w)` stabilises the line of the first basis vector, then its
first entry is the reduction of the first entry of `g`. -/
lemma firstEntry_reduceGL {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : reduceGL g ∈ residueLineStabilizer (ResField w) N) :
    firstEntry ⟨reduceGL g, hg⟩ = residueUnit ((g : GL (Fin N) (LocField w)) 0 0) :=
  eq_residueUnit rfl rfl

/-- The determinant of the reduction of `g ∈ GL_N(O_w)` is the reduction `residueUnit` of the
determinant of `g`, a unit of `O_w`. -/
lemma det_reduceGL {N : ℕ} (g : localIntGL (Fin N) w) :
    GeneralLinearGroup.det (reduceGL g) =
      residueUnit (g : GL (Fin N) (LocField w)).val.det :=
  eq_residueUnit (RingHom.map_det ..).symm (𝒪[LocField w].subtype.map_det _)

/-- If `g ∈ GL_N(O_w)` lies in the pro-`p` Iwahori subgroup (its reduction is upper triangular with
ones on the diagonal), then the reduction has determinant `1` and first entry `1`. -/
lemma det_firstEntry_reduceGL_eq_one_of_mem_proIwahori {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : (g : GL (Fin N) (LocField w)) ∈ proIwahori) :
    GeneralLinearGroup.det (reduceGL g) = 1 ∧
      ∀ h_mem : reduceGL g ∈ residueLineStabilizer (ResField w) N,
        firstEntry ⟨reduceGL g, h_mem⟩ = 1 := by
  have entries : ∀ i j : Fin N, j ≤ i →
      reduceGL g i j = (1 : Matrix (Fin N) (Fin N) (ResField w)) i j :=
    (reduceGL_mem_iff_mem_residuePreimage.2 hg : reduceGL g ∈ unitriangular id (ResField w))
  exact ⟨Units.ext (det_eq_one_of_unitriangular entries),
    fun _ ↦ Units.ext ((entries 0 0 le_rfl).trans (one_apply_eq 0))⟩

/-- Let `q = w.q` be the order of the residue field at `w`, let `m ∣ q - 1`, and let `z` generate
the residue units. There is a logarithm modulo `m` to the base `z`: a homomorphism from the residue
units to `ℤ/m` that sends `z` to `1`. -/
lemma exists_residue_log {m : ℕ} (hm : m ∣ w.q - 1) {z : (ResField w)ˣ}
    (hz : ∀ x : (ResField w)ˣ, x ∈ Subgroup.zpowers z) :
    ∃ ind : (ResField w)ˣ →* Multiplicative (ZMod m), ind z = .ofAdd 1 := by
  have order_z : orderOf z = w.q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hz, Nat.card_units, card_ResField]
  have order_dvd : orderOf (Multiplicative.ofAdd (1 : ZMod m)) ∣ orderOf z := by
    rwa [order_z, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  exact ⟨monoidHomOfForallMemZpowers hz order_dvd,
    monoidHomOfForallMemZpowers_apply_gen hz order_dvd⟩

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/

section Logarithms

open Finset Subgroup IsComplement MulAction leftTransversals ZMod

namespace New.Patching

variable {Γ R S : Type*} [Group Γ] [Fintype Γ] [Ring R] [Ring S]

/-- If `m = 0` in `S`, then only the weights modulo `m` matter: an additive map `B` on integer
weights takes weights that are congruent modulo `m` to elements with the same image under `σ`. -/
lemma map_eq_of_weights_modEq {m : ℕ} {σ : R →+* S} (hm : (m : S) = 0) {ι : Type*}
    (B : (ι → ℤ) →+ R) (f g : ι → ℤ) (h_congr : ∀ x : ι, (g x : ZMod m) = f x) :
    σ (B f) = σ (B g) := by
  choose d hd using fun x ↦ (intCast_eq_intCast_iff_dvd_sub (g x) (f x) m).1 (h_congr x)
  have h_sub : f = m • d + g := funext fun x ↦ by simp [← hd x]
  rw [h_sub, map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, hm, zero_mul, zero_add]

variable {m : ℕ} (ρ : Γ →* R) {σ : R →+* S}

/-- The weighted norm `∑ f (c g) ρ g` for a homomorphism `c : Γ → ℤ/m`, as an additive function of
the weight `f : ℤ/m → ℤ`. The weight `1` gives the norm; the weight `valMinAbs`, which lifts
`ℤ/m` to `ℤ`, gives the logarithm of `c`. -/
def weightedSum (c : Γ →* Multiplicative (ZMod m)) : (ZMod m → ℤ) →+ R :=
  .mk' (fun f ↦ ∑ g : Γ, f (c g).toAdd • ρ g) (by simp [add_smul, sum_add_distrib])

lemma weightedSum_apply (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) :
    weightedSum ρ c f = ∑ g : Γ, f (c g).toAdd • ρ g := rfl

lemma weightedSum_one (c : Γ →* Multiplicative (ZMod m)) : weightedSum ρ c 1 = ∑ g : Γ, ρ g := by
  simp [weightedSum_apply]

/-- Left multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma mul_weightedSum (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    ρ g * weightedSum ρ c f = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  have shift (h : Γ) :
      ρ g * f (c h).toAdd • ρ h = f ((c (g * h)).toAdd - (c g).toAdd) • ρ (g * h) := by
    rw [map_mul c, map_mul ρ, toAdd_mul, add_sub_cancel_left, mul_smul_comm]
  rw [weightedSum_apply, weightedSum_apply, mul_sum]
  exact Fintype.sum_equiv (.mulLeft g) _ _ shift

/-- Right multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma weightedSum_mul (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    weightedSum ρ c f * ρ g = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  have shift (h : Γ) :
      f (c h).toAdd • ρ h * ρ g = f ((c (h * g)).toAdd - (c g).toAdd) • ρ (h * g) := by
    rw [map_mul c, map_mul ρ, toAdd_mul, add_sub_cancel_right, smul_mul_assoc]
  rw [weightedSum_apply, weightedSum_apply, sum_mul]
  exact Fintype.sum_equiv (.mulRight g) _ _ shift

open scoped Classical in
/-- The sum `∑ ρ h` over the fixed representatives `h` of `Γ / H`, namely the elements `η.out` that
`Quotient.out` chooses in the cosets `η`. -/
noncomputable def cosetNorm (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out

open scoped Classical in
/-- The sum `∑ ρ h⁻¹` over the fixed representatives `h` of `Γ / H`. A sum `∑ f p ρ p` over `H`,
times this sum, is the sum over `Γ` in which `ρ (p h⁻¹)` has the weight `f p`. -/
noncomputable def cosetNormInv (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out⁻¹

/-- The derivative `∂ = -(∑ ρ h) B(valMinAbs) (∑ ρ h⁻¹)` attached to an additive map `B` on weights
`ℤ/m → ℤ`, where `h` runs over the fixed representatives of `Γ / H`. For the weighted norm `B` of a
homomorphism `a : H → ℤ/m`, the middle factor is the logarithm of `a`. -/
noncomputable def cosetDerivative (H : Subgroup Γ) (B : (ZMod m → ℤ) →+ R) : R :=
  -(cosetNorm ρ H * B valMinAbs * cosetNormInv ρ H)

/-- The element `p ∈ H` with `g x = h p`, where `h` is the fixed representative of the coset
`g x H`. -/
noncomputable def cosetComponent (H : Subgroup Γ) (g x : Γ) : H :=
  ⟨(g • x : Γ ⧸ H).out⁻¹ * (g * x), QuotientGroup.eq.1 (g • x : Γ ⧸ H).out_eq⟩

variable {H : Subgroup Γ} [Fintype H]

/-- Let `ρ` be a multiplicative map from a finite group `Γ` to a ring `R`, let `H` be a subgroup,
and let `h` run over the representatives `η.out` that `Quotient.out` chooses for the cosets
`η ∈ Γ / H`, so that `cosetNorm ρ H = ∑ ρ h`. For a weight `f : H → ℤ` and `x ∈ Γ`, the product
`(∑ ρ h) (∑_{p ∈ H} f p ρ p) ρ x⁻¹` is the sum over `g ∈ Γ` of `f p ρ g` with
`p = cosetComponent H g x`, the element of `H` in the unique factorisation `g = h p x⁻¹`. -/
lemma cosetNorm_mul_sum_mul (f : H → ℤ) (x : Γ) :
    cosetNorm ρ H * (∑ p : H, f p • ρ p) * ρ x⁻¹ = ∑ g : Γ, f (cosetComponent H g x) • ρ g := by
  have component_eq (η : Γ ⧸ H) (p : H) : cosetComponent H (η.out * p * x⁻¹) x = p := by
    simp [cosetComponent]
  rw [cosetNorm, sum_mul_sum, ← sum_product', sum_mul]
  refine sum_nbij' (fun (η, p) ↦ η.out * p * x⁻¹) (fun g ↦ (↑(g * x), cosetComponent H g x))
    (by simp) (by simp) (by simp [component_eq]) (by simp [cosetComponent]) ?_
  rintro ⟨η, p⟩ -
  simp only [component_eq, map_mul, mul_smul_comm, smul_mul_assoc]

lemma cosetNorm_mul_norm : cosetNorm ρ H * ∑ p : H, ρ p = ∑ g : Γ, ρ g := by
  simpa using cosetNorm_mul_sum_mul ρ (H := H) 1 1

omit [Fintype H] in
open scoped Classical in
/-- The transfer of `a : H → A` at `g` is the product, over the fixed representatives `h` of
`Γ / H`, of the values of `a` at the components `p ∈ H` of `g h = h' p`. -/
lemma transfer_eq_prod_cosetComponent {A : Type*} [CommGroup A] (a : H →* A) (g : Γ) :
    a.transfer g = ∏ η : Γ ⧸ H, a (cosetComponent H g η.out) := by
  have default_apply (η : Γ ⧸ H) :
      ((default : H.LeftTransversal).property.leftQuotientEquiv η : Γ) = η.out :=
    leftQuotientEquiv_apply Quotient.out_eq η
  -- Compute the transfer with the transversals `g⁻¹ • default` and `default`.
  rw [a.transfer_def (g⁻¹ • default), diff]
  -- The factor at `η` comes from the representatives `(g • η).out` and `g * η.out` of `g • η`.
  congr! 3 with η
  simp [cosetComponent, smul_apply_eq_smul_apply_inv_smul, default_apply, mul_assoc]

/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. For a homomorphism `c` to `ℤ/m` let `L c = ∑ valMinAbs (c g) ρ g` be its logarithm, the
`weightedSum` for the lift `valMinAbs : ℤ/m → ℤ`. For `a : H → ℤ/m` on a subgroup `H`, the elements
`(∑ ρ h) (L a) (∑ ρ h⁻¹)` and `L a.transfer` have the same image under `σ`, where `h` runs over the
fixed representatives of `Γ / H` and `a.transfer` is the transfer of `a` from `H` to `Γ`. -/
lemma map_cosetNorm_mul_weightedSum_mul_cosetNormInv (hm : (m : S) = 0)
    (a : H →* Multiplicative (ZMod m)) :
    σ (cosetNorm ρ H * weightedSum (ρ.comp H.subtype) a valMinAbs * cosetNormInv ρ H) =
      σ (weightedSum ρ a.transfer valMinAbs) := by
  classical
  -- The coefficient of `g` on the left is the sum over the representatives `h` of the logarithms of
  -- the components of `g h`, which is congruent modulo `m` to the logarithm of the transfer.
  let C : (Γ → ℤ) →+ R := (Fintype.linearCombination ℤ ρ).toAddMonoidHom
  let weight (η : Γ ⧸ H) (g : Γ) : ℤ := valMinAbs (a (cosetComponent H g η.out)).toAdd
  have h_term (η : Γ ⧸ H) :
      cosetNorm ρ H * weightedSum (ρ.comp H.subtype) a valMinAbs * ρ η.out⁻¹ = C (weight η) :=
    cosetNorm_mul_sum_mul ρ (fun p ↦ valMinAbs (a p).toAdd) η.out
  have h_weights (g : Γ) :
      (valMinAbs (a.transfer g).toAdd : ZMod m) = (∑ η : Γ ⧸ H, weight η) g := by
    simp [weight, transfer_eq_prod_cosetComponent, toAdd_prod]
  calc σ (cosetNorm ρ H * weightedSum (ρ.comp H.subtype) a valMinAbs * cosetNormInv ρ H)
      = σ (C (∑ η : Γ ⧸ H, weight η)) := by
        simp only [cosetNormInv, map_sum C, mul_sum, h_term]
    _ = σ (weightedSum ρ a.transfer valMinAbs) := map_eq_of_weights_modEq hm C _ _ h_weights

/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. Let `L = ∑ valMinAbs (c g) ρ g` be the logarithm of a homomorphism `c : Γ → ℤ/m` that sends
`γ` to the generator `1`. Then `(ρ γ - 1) L` and `-∑ ρ g` have the same image under `σ`. -/
lemma map_sub_one_mul_weightedSum_valMinAbs (hm : (m : S) = 0) (c : Γ →* Multiplicative (ZMod m))
    {γ : Γ} (hγ : c γ = .ofAdd 1) :
    σ ((ρ γ - 1) * weightedSum ρ c valMinAbs) = -σ (∑ g : Γ, ρ g) := by
  calc σ ((ρ γ - 1) * weightedSum ρ c valMinAbs)
      = σ (weightedSum ρ c ((fun x : ZMod m ↦ valMinAbs (x - 1)) - valMinAbs)) := by
        rw [sub_one_mul, mul_weightedSum, ← map_sub, hγ, toAdd_ofAdd]
    _ = σ (weightedSum ρ c (-1)) := map_eq_of_weights_modEq hm _ _ _ (by simp)
    _ = -σ (∑ g : Γ, ρ g) := by rw [map_neg, map_neg, weightedSum_one]

omit [Fintype H] in
/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. Let `a : H → ℤ/m` be a homomorphism on a subgroup `H`. Let `B` be an additive map on weights
`ℤ/m → ℤ` such that right multiplication by `ρ p` shifts the weight by `a p`, as for the weighted
norm over `H` or a fixed left multiple of it. Then `B valMinAbs * (∑ ρ h⁻¹) * (ρ g - 1)` has the
same image under `σ` as a right multiple `B 1 * Q` of the value of `B` at the constant weight `1`.
Here `valMinAbs` is the weight sending `x` to its representative in `ℤ` of least absolute value, and
`h` runs over the fixed representatives of `Γ / H`. -/
lemma exists_map_valMinAbs_mul_sub_one (hm : (m : S) = 0) (a : H →* Multiplicative (ZMod m))
    (B : (ZMod m → ℤ) →+ R)
    (hB : ∀ (f : ZMod m → ℤ) (p : H), B f * ρ p = B fun x : ZMod m ↦ f (x - (a p).toAdd)) (g : Γ) :
    ∃ Q : R, σ (B valMinAbs * cosetNormInv ρ H * (ρ g - 1)) = σ (B 1 * Q) := by
  classical
  -- Right multiplication by `g` permutes the `h⁻¹` up to factors in `H`, which shift the weight
  -- by a constant.
  let k (η : Γ ⧸ H) : ZMod m := (a (cosetComponent H g η.out)).toAdd
  have permute : cosetNormInv ρ H * ρ g =
      ∑ η : Γ ⧸ H, ρ (cosetComponent H g η.out) * ρ η.out⁻¹ := by
    have term_eq (η : Γ ⧸ H) :
        ρ (cosetComponent H g η.out) * ρ η.out⁻¹ = ρ (toPerm g η).out⁻¹ * ρ g := by
      simp [cosetComponent, mul_assoc, ← map_mul]
    rw [cosetNormInv, sum_mul]
    exact (Fintype.sum_equiv (toPerm g) _ _ term_eq).symm
  have shift (y : ZMod m) :
      σ (B fun x ↦ valMinAbs (x - y)) = σ (B valMinAbs - valMinAbs y • B 1) := by
    rw [← map_zsmul, ← map_sub]
    exact map_eq_of_weights_modEq hm B _ _ (by simp)
  have term_congr (η : Γ ⧸ H) :
      σ (B valMinAbs * (ρ (cosetComponent H g η.out) * ρ η.out⁻¹ - ρ η.out⁻¹)) =
        σ (B 1 * -(valMinAbs (k η) • ρ η.out⁻¹)) :=
    calc σ (B valMinAbs * (ρ (cosetComponent H g η.out) * ρ η.out⁻¹ - ρ η.out⁻¹))
        = (σ (B fun x ↦ valMinAbs (x - k η)) - σ (B valMinAbs)) * σ (ρ η.out⁻¹) := by
          rw [mul_sub, ← mul_assoc, hB, ← sub_mul, map_mul, map_sub]
      _ = σ (-(valMinAbs (k η) • B 1) * ρ η.out⁻¹) := by
          rw [shift, ← map_sub, sub_sub_cancel_left, map_mul]
      _ = σ (B 1 * -(valMinAbs (k η) • ρ η.out⁻¹)) := by
          rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
  refine ⟨∑ η : Γ ⧸ H, -(valMinAbs (k η) • ρ η.out⁻¹), ?_⟩
  rw [mul_assoc, mul_sub_one, permute, cosetNormInv, ← sum_sub_distrib, mul_sum, mul_sum,
    map_sum, map_sum]
  exact sum_congr rfl fun η _ ↦ term_congr η

/-- Let `σ` be a reduction modulo `m / (2 k)`, that is, let it kill every `x` with `2 k x ∈ m R`.
If an additive map `C` on weights `ℤ/m → ℤ` kills every `f (· - k) - f`, then `σ` kills its value
at the weight `valMinAbs`. -/
lemma map_valMinAbs_eq_zero_of_shift {k : ℕ} (hσ : IsReductionMod σ m (2 * k))
    (C : (ZMod m → ℤ) →+ R) (hC : ∀ f : ZMod m → ℤ, C ((fun x : ZMod m ↦ f (x - k)) - f) = 0) :
    σ (C valMinAbs) = 0 := by
  -- For `f x = x (x + k)` we have `f (x - k) - f x ≡ -2 k x` modulo `m`.
  let f (x : ZMod m) : ℤ := valMinAbs x * (valMinAbs x + k)
  have f_dvd (x : ZMod m) : ∃ d : ℤ, f (x - k) - f x + 2 * k * valMinAbs x = m * d :=
    (intCast_zmod_eq_zero_iff_dvd _ m).1 (by push_cast [f, coe_valMinAbs]; ring)
  choose d hd using f_dvd
  have f_diff : (fun x ↦ f (x - k)) - f + (2 * k) • valMinAbs = m • d :=
    funext fun x ↦ by simpa using hd x
  refine hσ (C valMinAbs) (C d) ?_
  rw [← map_nsmul, ← map_nsmul, ← f_diff, map_add, hC, zero_add]

/-- Let `ρ` map the finite group `Γ` to the ring `R`, and let `σ : R → S` be a ring map with `m = 0`
in `S`. Let `a : H → ℤ/m` be a homomorphism on a subgroup `H`, let `B` be an additive map on weights
`ℤ/m → ℤ` such that right multiplication by `p ∈ H` shifts the weight by `a p`, and let
`∂ = cosetDerivative ρ H B` be `-(∑ h) B(valMinAbs) (∑ h⁻¹)`, with `h` running over the fixed
representatives of `Γ / H`. Let `H` fix `B 1` from the left, let `∑ p⁻¹ Ψ p = n` over `H`, and let
`L g = L` for all `g` and `L (B 1) = 0`. If `R` has no `#H`-torsion, then `n ∂ (g - 1) ≡ Nm Z` for
some `Z` with `L Z = 0`. -/
lemma exists_map_nsmul_mul_sub_one_eq_sum_mul (hm : (m : S) = 0) (a : H →* Multiplicative (ZMod m))
    (B : (ZMod m → ℤ) →+ R)
    (hB : ∀ (f : ZMod m → ℤ) (p : H), B f * ρ p = B fun x : ZMod m ↦ f (x - (a p).toAdd))
    (hB_fixed : ∀ p : H, ρ p * B 1 = B 1) {Ψ L : R} {n : ℕ}
    (hΨ : ∑ p : H, ρ ↑p⁻¹ * Ψ * ρ p = n) (hL : ∀ g : Γ, L * ρ g = L) (hLB : L * B 1 = 0)
    (h_regular : IsSMulRegular R (Fintype.card H)) (g : Γ) :
    ∃ Z : R,
      σ (n • (cosetDerivative ρ H B * (ρ g - 1))) = σ ((∑ k : Γ, ρ k) * Z) ∧
      L * Z = 0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : R, σ (B valMinAbs * cosetNormInv ρ H * (ρ g - 1)) = σ (B 1 * Q) :=
    exists_map_valMinAbs_mul_sub_one ρ hm a B hB g
  have nsmul_B_one : n • B 1 = (∑ p : H, ρ p) * Ψ * B 1 :=
    nsmul_eq_norm_mul (ρ.comp H.subtype) hΨ hB_fixed
  refine ⟨-(Ψ * B 1 * Q), ?_, ?_⟩
  · calc σ (n • (cosetDerivative ρ H B * (ρ g - 1)))
        = -(σ (cosetNorm ρ H) * n • σ (B valMinAbs * cosetNormInv ρ H * (ρ g - 1))) := by
          simp only [cosetDerivative, neg_mul, smul_neg, map_neg, map_nsmul, map_mul,
            mul_smul_comm, mul_assoc]
      _ = σ (-(cosetNorm ρ H * (n • B 1 * Q))) := by
          simp only [hQ, map_neg, map_nsmul, map_mul, smul_mul_assoc]
      _ = σ ((∑ g, ρ g) * -(Ψ * B 1 * Q)) := by
          simp only [nsmul_B_one, ← cosetNorm_mul_norm ρ (H := H), mul_neg, mul_assoc]
  · have L_mul_eq_zero : L * (Ψ * B 1) = 0 := h_regular.right_eq_zero_of_smul <|
      calc Fintype.card H • (L * (Ψ * B 1)) = L * ((∑ p : H, ρ p) * Ψ * B 1) := by
            simp only [sum_mul, mul_sum, ← mul_assoc, hL, sum_const, card_univ]
        _ = 0 := by rw [← nsmul_B_one, mul_smul_comm, hLB, smul_zero]
    rw [mul_neg, ← mul_assoc, L_mul_eq_zero, zero_mul, neg_zero]

end New.Patching

end Logarithms

end GrhPort2

-- New.Congruences.FirstOrder.TiedTraces
section GrhPort3

/-!
# Tied traces and the dictionary at one auxiliary place

Forms of the base data `D` are taken at principal level at the auxiliary places `Q.place j`. Each
isotypic space `x` has a Galois representation `N x`. This is the twist of `x.galRep` by a character
`a` that is trivial at the tame generators. This file shows that the coefficients of the
characteristic polynomials of the `N x` lie in the Hecke algebra, and so does the indicator function
of the systems congruent to a given one. It defines traces as members of the Hecke algebra, and the
ideal of the tied relations. At one place it gives the dictionary between Galois elements and
operators on forms: the tame generator acts as a diamond operator, and the Frobenius element acts
through the polynomial `p(Ũ)` in a normalised Hecke operator.

## Main definitions and results

* `New.Patching.BaseLevel.charpoly_coeff_mem_heckeAlgebra`,
  `New.Patching.BaseLevel.exists_indicator_isCongruent`: the coefficients of characteristic
  polynomials, and the indicator function of the systems congruent to a given one, lie in the Hecke
  algebra.
* `New.Patching.BaseLevel.traceElement`, `New.Patching.BaseLevel.tiedIdeal`: traces as members of
  the Hecke algebra, and the ideal generated by the traces of the tied relations.
* `New.Patching.BaseLevel.tameTrace_smul_eq_diamond_sub_one`,
  `New.Patching.BaseLevel.tameTrace_smul_eq_aevalHecke`: operators on forms for the tame generator
  and for Frobenius.

Notions from other files:
* `New.Patching.BaseLevel.formsOfLevel`: the forms of the type fixed by `D` that have principal
  level at the places `L j` and maximal level at other places off `D.places` and its conjugate. The
  empty family `L = ![]` gives the base level.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of level
  `L`, that is, the isotypic spaces (`New.Patching.Isotypic`, spaces of forms with given Hecke
  eigenvalues at almost all places) that contain a nonzero form of level `L`. For such an `x`,
  `(x : Isotypic V κ).val` is the space of forms. `w` is off level `L` if it lies off `D.places`,
  its conjugate and `ℓ`, and the forms of level `L` in each system are Hecke eigenforms at `w`.
* `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.localOperators`: the endomorphisms
  of the forms of level `L` that preserve the integral forms, and those among them that come from
  integral combinations of translations supported at `Q.place j` and its conjugate.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the `ℓ`-adic
  functions `t` on systems such that scaling each system `x` by `ιℓ.symm (t x)` preserves the
  integral forms, and the operator that such a function defines.
* `New.Patching.weightedSum`: `weightedSum ρ ind g = ∑ γ, g (ind γ) • ρ γ` for `g : ZMod m → ℤ`.

## Relation to the literature

See `New.Congruences.FirstOrder.AuxiliaryPrimeTie` for related work.
-/

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

-- Ring homomorphisms are additive and multiplicative: the direct instances are tried first.
attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.TaylorWilesPlaces

open Valued

variable {E J : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω] {m : ℕ}

/-- A local choice at one auxiliary place `w = Q.place j`: a uniformiser `ϖ`, a unit `tameUnit` and
a logarithm `ind` on the units of the residue field, fitted to the Frobenius element `φ` and the
tame generator `γ` of the Frobenius datum `Q.frobData j`. Here `Q` is a family of places, no two
equal or conjugate, with `m ∣ q - 1` for the order `q` of each residue field. -/
structure LocalChoice (Q : TaylorWilesPlaces E J m) (j : J) where
  /-- A uniformiser that the local Artin map sends to the class of `φ`. -/
  ϖ : (LocField (Q.place j))ˣ
  /-- A unit that the local Artin map sends to the class of `γ`. -/
  tameUnit : (LocField (Q.place j))ˣ
  /-- The logarithm modulo `m` on the units of the residue field, to the base the residue of
  `tameUnit`. -/
  ind : (ResField (Q.place j))ˣ →* Multiplicative (ZMod m)
  /-- `ϖ` is a uniformiser. -/
  v_ϖ : v ϖ.1 = .exp (-1)
  /-- `tameUnit` is a unit of the ring of integers. -/
  v_tameUnit : v tameUnit.1 = 1
  /-- The Artin symbol of `ϖ` is the class of `φ`. -/
  localArtin_ϖ : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) ϖ =
    ⟦⟨(Q.frobData j).frob, inv_mem_iff.1 (Q.frobData j).isFrob_inv.1⟩⟧
  /-- The Artin symbol of `tameUnit` is the class of `γ`. -/
  localArtin_tameUnit : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) tameUnit =
    ⟦⟨(Q.frobData j).isPlaceOver.tameGenerator, (Q.frobData j).isPlaceOver.tameGenerator.2.1⟩⟧
  /-- The logarithm of the residue of `tameUnit` is `1`. -/
  ind_tameUnit : ind (residueUnit tameUnit) = .ofAdd 1

/-- Let `Q` be a family of auxiliary places: Frobenius data at finite places of `E`, no two places
equal or conjugate, with `m ∣ q - 1` for the order `q` of each residue field. Each place
`Q.place j` admits a local choice: a uniformiser and a unit whose Artin symbols are the classes of
the Frobenius element and of the tame generator, and a logarithm modulo `m` on the units of the
residue field, to the base the residue of that unit. -/
lemma nonempty_localChoice (Q : TaylorWilesPlaces E J m) (j : J) : Nonempty (Q.LocalChoice j) := by
  obtain ⟨z, z_tame⟩ : ∃ z : (LocField (Q.place j))ˣ, (Q.frobData j).isPlaceOver.IsTameUnit z :=
    (Q.frobData j).isPlaceOver.exists_isTameUnit
  obtain ⟨hz, art_z, gen_z, v_z⟩ := z_tame
  obtain ⟨ϖ, v_ϖ, art_ϖ⟩ := (Q.frobData j).isPlaceOver.exists_localArtin_eq
    (Q.frobData j).isFrob_inv 1
  obtain ⟨ind, h_ind⟩ : ∃ ind : (ResField (Q.place j))ˣ →* Multiplicative (ZMod m),
      ind (residueUnit z.1) = .ofAdd 1 := by
    have residue_eq : (LocInt (Q.place j)).unitGroupToResidueFieldUnits ⟨z, hz⟩ =
        residueUnit z.1 :=
      eq_residueUnit rfl rfl
    rw [← residue_eq]
    exact exists_residue_log (Q.dvd_q_sub_one j) gen_z
  exact ⟨ϖ, z, ind, v_ϖ, v_z, art_ϖ, art_z, h_ind⟩

namespace LocalChoice

variable {Q : TaylorWilesPlaces E J m} {j : J} (P : Q.LocalChoice j) {N : ℕ} [NeZero N]

/-- The logarithm `ind₁ g = ind g₁₁` of the first entry, on the stabiliser in `GL_N(𝔽_w)` of the
line of the first basis vector. -/
noncomputable abbrev indLine :
    residueLineStabilizer (ResField (Q.place j)) N →* Multiplicative (ZMod m) :=
  P.ind.comp firstEntry

/-- The logarithm `indDet = ind ∘ det` on `GL_N(𝔽_w)`. -/
noncomputable abbrev indDet : GL (Fin N) (ResField (Q.place j)) →* Multiplicative (ZMod m) :=
  P.ind.comp Matrix.GeneralLinearGroup.det

/-- The element `⟨γ⟩ = diag (z, 1, …, 1)` of `GL_N(𝔽_w)`, where `z` is the residue of
`P.tameUnit`. -/
noncomputable def diamond : GL (Fin N) (ResField (Q.place j)) :=
  diagGL (Pi.mulSingle 0 (residueUnit P.tameUnit))

/-- The transfer of `ind₁` from the stabiliser of the line to `GL_N(𝔽_w)` is `ind ∘ det`. -/
lemma transfer_indLine : (P.indLine (N := N)).transfer = P.indDet :=
  transfer_comp_firstEntry P.ind

lemma indDet_diamond : P.indDet (P.diamond (N := N)) = .ofAdd 1 := by
  rw [MonoidHom.comp_apply, show Matrix.GeneralLinearGroup.det (P.diamond (N := N)) =
    residueUnit P.tameUnit.1 from Units.ext (by simp [diamond, ← Units.coe_prod]), P.ind_tameUnit]

end LocalChoice

end New.Patching.TaylorWilesPlaces

namespace New.Patching.BaseLevel

set_option synthInstance.maxHeartbeats 200000

section BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))

variable (D) in
/-- The action of the group `GL_n(𝔽_w)` at the auxiliary place `w = Q.place j` on the forms of
principal level. -/
noncomputable def placeRep (j : J) :
    GL (Fin (card n)) (ResField (Q.place j)) →* D.integralEnd Q.place :=
  (D.residueRep Q).comp (.mulSingle (fun i : J ↦ GL (Fin (card n)) (ResField (Q.place i))) j)

variable (D) in
/-- The action of the stabiliser of a line in `GL_n(𝔽_w)` at the auxiliary place `w = Q.place j`. -/
noncomputable def lineRep (j : J) :
    residueLineStabilizer (ResField (Q.place j)) (card n) →* D.integralEnd Q.place :=
  (D.placeRep Q j).comp (residueLineStabilizer (ResField (Q.place j)) (card n)).subtype

omit [Nonempty n] in
/-- If the auxiliary places `w j = Q.place j` are off the base level, the Hecke algebra commutes
with `D.residueRep Q`, the action of `∏ GL_n(𝔽_{w j})` on the forms of principal level. -/
lemma commute_heckeAction_residueRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] (s : D.heckeAlgebra Q.place)
      (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) :
    Commute (heckeAction s) (D.residueRep Q g) := by
  -- The elements that commute with `s` form a submonoid that contains each factor.
  suffices g ∈ (Submonoid.centralizer {heckeAction s}).comap (D.residueRep Q) by
    simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using this
  refine Submonoid.pi_mem_of_mulSingle_mem g fun j ↦ ?_
  simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using
    localOperators.commute_heckeAction (residueRep_mem_localOperators hQ (g j)) s

section Parahoric

variable {Q}

/-- Let the auxiliary places be off the base level. An element `k` of the parahoric subgroup
of the line in `GL_n(E_w)`, `w = Q.place j` (blocks of sizes `1` and `n - 1`), acts on forms of
principal level through its reduction, which stabilises the line. On the left, `localFormRep` is
the action of `GL_n(E_w)` on all forms; on the right, `lineRep` is that of the stabiliser. -/
lemma localFormRep_apply_eq_lineRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] {j : J} {k : GL (Fin (card n)) (LocField (Q.place j))}
    (hk : k ∈ blockParahoric (min 1)) (y : D.formsOfLevel Q.place) :
    localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.lineRep Q j ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩).1 y :=
  (residueRep_mulSingle hQ ⟨k, hk.1⟩ y).symm

/-- Let `V` be the standard hermitian space (`IsStd`), let `E` carry Weil representation data
(`WeilData`), and let the auxiliary places be off the base level. If the elements of the stabiliser
of the line in `GL_n(𝔽_w)`, `w = Q.place j`, with first entry and determinant `1` fix a form `y` of
weight `κ`, then the pro-unipotent Iwahori subgroup `proIwahori` of `GL_n(E_w)` fixes it: `y` lies
in the space `levelSpace` of its fixed vectors for the action `localFormRep` of `GL_n(E_w)` on
forms. -/
lemma mem_levelSpace_proIwahori (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd] [WeilData E]
    {j : J} {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      firstEntry k = 1 → Matrix.GeneralLinearGroup.det k.1 = 1 →
      (D.lineRep Q j k).1 y = y) :
    y.1 ∈ levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori := by
  rintro ⟨g, hg_iw⟩
  have hg : g ∈ blockParahoric (min 1) := proIwahori_le_blockParahoric (by omega) hg_iw
  obtain ⟨det_one, entry_one⟩ :=
    det_firstEntry_reduceGL_eq_one_of_mem_proIwahori (g := ⟨g, hg.1⟩) hg_iw
  have fixed : localFormRep V κ (Q.apart.star_ne j j) g y = y :=
    (localFormRep_apply_eq_lineRep hQ hg y).trans
      (congrArg Subtype.val (hy _ (entry_one _) det_one))
  simpa using fixed

/-- Let `V` be the standard hermitian space, let `E` carry Weil representation data, let the
auxiliary places be off the base level, and let `P` be a local choice at `w = Q.place j`: it has a
logarithm `P.ind` modulo `ℓ ^ ν` on `𝔽_wˣ`, and `P.indLine g = P.ind g₁₁`. A form `y` of weight `κ`
on which the stabiliser of the line in `GL_n(𝔽_w)` acts by `ψ ∘ P.indLine` is fixed by `proIwahori`,
and the parahoric subgroup of the line in `GL_n(E_w)` acts on it by `k ↦ ψ (P.ind k₁₁)`. -/
lemma mem_parahoricEigenspace_line (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E]
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).1 y = ψ (P.indLine k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1)
      ((fun s : LocField (Q.place j) ↦ ψ (P.ind (residueUnit s)).toAdd) ∘
        fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ k 0 0) := by
  refine ⟨mem_levelSpace_proIwahori hQ fun k entry_one _ ↦ by simp [hy, entry_one],
    fun k hk ↦ ?_⟩
  have entry : firstEntry ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩ =
      residueUnit (k 0 0) :=
    firstEntry_reduceGL (g := ⟨k, hk.1⟩) _
  rw [localFormRep_apply_eq_lineRep hQ hk, hy, MonoidHom.comp_apply, entry]
  simp

/-- Let `V` be the standard hermitian space, let `E` carry Weil representation data, let the
auxiliary places be off the base level, and let `P` be a local choice at `w = Q.place j`: it has a
logarithm `P.ind` modulo `ℓ ^ ν` on `𝔽_wˣ`, and `P.indDet = P.ind ∘ det`. A form `y` of weight `κ`
on which `GL_n(𝔽_w)` acts by `ψ ∘ P.indDet` is fixed by `proIwahori`, and the maximal compact
subgroup of `GL_n(E_w)` (level function `0`) acts on it by `k ↦ ψ (P.ind (det k))`. -/
lemma mem_parahoricEigenspace_det (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E]
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hy : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
      (D.placeRep Q j k).1 y = ψ (P.indDet k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) 0
      fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ ψ (P.ind (residueUnit k.1.det)).toAdd := by
  refine ⟨mem_levelSpace_proIwahori hQ fun k _ det_one ↦ by simp [lineRep, hy, det_one],
    fun k hk ↦ ?_⟩
  have h_red : localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.placeRep Q j (reduceGL ⟨k, hk.1⟩)).1 y :=
    (residueRep_mulSingle hQ ⟨k, hk.1⟩ y).symm
  have det_eq : Matrix.GeneralLinearGroup.det (reduceGL ⟨k, hk.1⟩) = residueUnit k.1.det :=
    det_reduceGL ⟨k, hk.1⟩
  rw [h_red, hy, MonoidHom.comp_apply, det_eq]
  simp

end Parahoric

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/
section Traces

variable {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

omit [Nonempty n] [DecidableEq J] [V.IsStd] in
/-- Let `w.place` be a place of prime norm that is off the level `L` of the base data `D`. The
function that sends a system of level `L` to its `j`-th Hecke eigenvalue at `w.place`, a complex
number moved to `PadicAlgCl ℓ` by the fixed isomorphism `ιℓ`, lies in the Hecke algebra, which is
a ring of such `ℓ`-adic functions on systems. -/
lemma heckeEigenvalues_mem_heckeAlgebra (w : FrobeniusDatum E) (hw : D.IsOffLevel L w.place)
    (j : ℕ) :
    (fun x : D.Eigensystem L ↦ ιℓ (x.val.heckeEigenvalues w.place j)) ∈ D.heckeAlgebra L := by
  obtain ⟨-, -, hℓ, h_sys⟩ := hw
  have h_split : w.place.IsSplit := isSplit_of_q_prime w.prime_q
  let T : Module.End ℂ (V.forms κ) := heckeSplit (V.formTranslation κ) h_split j
  let t (x : D.Eigensystem L) : PadicAlgCl ℓ := ιℓ (x.1.heckeEigenvalues w.place j)
  have h_op : D.formsOfLevel L ≤ T.eqLocus (diagOp t) := by
    refine formsOfLevel_le_of_eigensystem fun x f hf ↦ ?_
    have hf_eigen : f ∈ eigenformsAt V κ w.place (x.1.heckeEigenvalues w.place) := h_sys _ x.2 hf
    simp only [eigenformsAt, mem_iInf, mem_inf] at hf_eigen
    have hT : T f = x.1.heckeEigenvalues w.place j • f := (hf_eigen h_split).2 j
    simp [diagOp_apply t x hf.1, hT, t]
  -- `T` is supported at a place that is not above `ℓ`, so it keeps the integral forms.
  intro y hy
  have h_int : T y ∈ ellIntegralForms :=
    localGroupAlgebra_le_endPreserving hℓ (heckeFun_mem_localGroupAlgebra _ (.id _)) _ hy
  rwa [h_op y.2] at h_int

/-- For every isotypic space `x`, the representation `N x` is the twist of the Galois representation
`x.galRep` by the character `a` with values in the ℓ-adic integers. -/
def IsGalRepTwist (N : Isotypic V κ → GalRep ℓ E n) (a : Gal(Ω/E) →* EllAdicIntegers) : Prop :=
  ∀ (x : Isotypic V κ) (g : Gal(Ω/E)),
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).val

omit [Nonempty n] [V.IsStd] [WeilData E] in
lemma IsGalRepTwist.coe_apply (hN : IsGalRepTwist N a) (x : Isotypic V κ) (g : Gal(Ω/E)) :
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).val :=
  hN x g

omit [DecidableEq J] in
/-- Let `N x` be the twist of `x.galRep` by a character `a` with values in the ℓ-adic integers. Then
for every `g` and `i` the function sending a system `x` of level `L` to the `i`-th coefficient of
the characteristic polynomial of `N x g` lies in the Hecke algebra. -/
lemma charpoly_coeff_mem_heckeAlgebra (hN : IsGalRepTwist N a) (g : Gal(Ω/E)) (i : ℕ) :
    (fun x : D.Eigensystem L ↦ (N x g).val.charpoly.coeff i) ∈ D.heckeAlgebra L := by
  -- The twist multiplies the coefficient by a power of `a g`.
  simp_rw [hN.coe_apply, charpoly_smul_coeff]
  refine mul_mem (pow_mem (algebraMap_mem _ (a g)) _) ?_
  -- The untwisted coefficients are limits, along Frobenius elements near `g`, of coefficients of
  -- Hecke polynomials, and these are integers times eigenvalues.
  have h_lim (x : D.Eigensystem L) :
      (mostFrobeniiAt E g).Tendsto (fun w : FrobeniusDatum E ↦
        ιℓ ((x.1.heckePolyAt w.place).coeff i))
        (nhds ((x.1.galRep g).1.charpoly.coeff i)) := by
    obtain ⟨f, ⟨hf_mem, -⟩, hf_ne⟩ := x.2
    exact (Isotypic.attached_galRep hf_mem hf_ne).tendsto_charpoly_coeff g i
  suffices h_good : ∀ w : FrobeniusDatum E, D.IsOffLevel L w.place →
      (fun x : D.Eigensystem L ↦ ιℓ ((x.1.heckePolyAt w.place).coeff i)) ∈ D.heckeAlgebra L from
    isClosed_heckeAlgebra.mem_of_tendsto (tendsto_pi_nhds.2 h_lim)
      (Filter.mem_inf_of_left (eventually_mostFrobenii (D.eventually_isOffLevel (L := L)) h_good))
  intro w hw
  let m : ℤ := if i ≤ card n then (-1) ^ (card n - i) * w.place.q ^ (card n - i).choose 2 else 0
  have h_coeff (x : D.Eigensystem L) : ιℓ ((x.1.heckePolyAt w.place).coeff i) =
      m * ιℓ (x.1.heckeEigenvalues w.place (card n - i)) := by
    rw [coeff_heckePoly, map_mul, map_intCast]
  simp only [h_coeff]
  exact mul_mem (intCast_mem _ m) (heckeEigenvalues_mem_heckeAlgebra w hw (card n - i))

variable (N) in
/-- Two systems are congruent if the characteristic polynomials of their representations `N` agree
modulo the maximal ideal at every element of the Galois group. -/
def IsCongruent (x x' : Isotypic V κ) : Prop :=
  ∀ (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).1.charpoly.coeff i - (N x' g).1.charpoly.coeff i‖ < 1

open Finset in
omit [DecidableEq J] in
/-- If `N` is the twist of the Galois representations by `a` (`IsGalRepTwist`) and the
characteristic polynomials of `N x` are integral for all systems `x` of level `L`, then the
indicator function of the systems congruent to `π` lies in the Hecke algebra. A case of the
decomposition of a finite algebra over a henselian local ring as a product of local rings (Stacks,
Tag 04GG), in which the idempotent of one congruence class is written down. -/
lemma exists_indicator_isCongruent (hN : IsGalRepTwist N a)
    (h_int : ∀ (x : D.Eigensystem L) (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).val.charpoly.coeff i‖ ≤ 1)
    (π : Isotypic V κ) :
    ∃ A : D.heckeAlgebra L,
      (∀ x : D.Eigensystem L, IsCongruent N x π → A.val x = 1) ∧
      ∀ x : D.Eigensystem L, ¬IsCongruent N x π → A.val x = 0 := by
  -- For each `x'` not congruent to `π` choose a coefficient with incongruent values at `x'` and
  -- `π`, and subtract it from its value at `x'`. The product `sepProd` of these differences
  -- vanishes at all `x'` and has norm at least `1` at each congruent `x`. The indicator is
  -- `1 - ∏ (1 - sepProd / sepProd x)`.
  have separate (x' : {x : D.Eigensystem L // ¬IsCongruent N x.1 π}) : ∃ u : D.heckeAlgebra L,
      u.1 x'.1 = 0 ∧ ∀ x : D.Eigensystem L, IsCongruent N x.1 π → 1 ≤ ‖u.1 x‖ := by
    obtain ⟨g, i, h_far⟩ : ∃ (g : Gal(Ω/E)) (i : ℕ),
        1 ≤ ‖(N x'.1.1 g).1.charpoly.coeff i - (N π g).1.charpoly.coeff i‖ := by
      simpa [IsCongruent] using x'.2
    let b : EllAdicIntegers := ⟨(N x'.1.1 g).1.charpoly.coeff i, h_int x'.1 g i⟩
    let val : D.heckeAlgebra L :=
      ⟨fun x ↦ (N x.1 g).1.charpoly.coeff i, charpoly_coeff_mem_heckeAlgebra hN g i⟩
    have h_apart (x : D.Eigensystem L) (hx : IsCongruent N x.1 π) :
        1 ≤ ‖(N x'.1.1 g).1.charpoly.coeff i - (N x.1 g).1.charpoly.coeff i‖ := by
      by_contra! h_near
      refine h_far.not_gt ?_
      rw [← sub_add_sub_cancel _ ((N x.1 g).1.charpoly.coeff i)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h_near (hx g i))
    exact ⟨algebraMap EllAdicIntegers (D.heckeAlgebra L) b - val, sub_self _, h_apart⟩
  choose u u_zero u_unit using separate
  let sepProd : D.heckeAlgebra L := ∏ x', u x'
  have h_zero (x : D.Eigensystem L) (hx : ¬IsCongruent N x.1 π) : sepProd.1 x = 0 := by
    simpa [sepProd] using prod_eq_zero (mem_univ ⟨x, hx⟩) (u_zero _)
  have h_unit (x : D.Eigensystem L) (hx : IsCongruent N x.1 π) : 1 ≤ ‖sepProd.1 x‖ := by
    simpa [sepProd] using one_le_prod₀ fun x' _ ↦ u_unit x' x hx
  let Cong : Type := {x : D.Eigensystem L // IsCongruent N x.1 π}
  let inv (x : Cong) : EllAdicIntegers :=
    ⟨(sepProd.1 x.1)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ (h_unit x.1 x.2))⟩
  let A : D.heckeAlgebra L := 1 - ∏ y : Cong, (1 - inv y • sepProd)
  have A_apply (x : D.Eigensystem L) :
      A.1 x = 1 - ∏ y : Cong, (1 - (sepProd.1 y.1)⁻¹ * sepProd.1 x) := by
    simp [A, inv]
    rfl
  refine ⟨A, fun x hx ↦ ?_, fun x hx ↦ by simp [A_apply, h_zero x hx]⟩
  rw [A_apply, prod_eq_zero (mem_univ (⟨x, hx⟩ : Cong))
    (by simp [norm_pos_iff.1 (one_pos.trans_le (h_unit x hx))]), sub_zero]

/-- The trace `tr[P(h) g]`, the function `x ↦ tr (P(N x h) N x g)` on systems of level `L`, as a
member of the Hecke algebra. Here `N x` is the twist of `x.galRep` by the character `a`. -/
noncomputable def traceElement (hN : IsGalRepTwist N a) (P : EllAdicIntegers[X]) (h g : Gal(Ω/E)) :
    D.heckeAlgebra L :=
  ⟨fun x : D.Eigensystem L ↦ (aeval (N x.1 h).1 P * (N x.1 g).1).trace, by
    -- The trace is, up to sign, a coefficient of the characteristic polynomial.
    have trace_mem (g : Gal(Ω/E)) : (fun x : D.Eigensystem L ↦ (N x.1 g).1.trace) ∈
        D.heckeAlgebra L := by
      simpa [neg_def, ← Matrix.trace_eq_neg_charpoly_coeff] using
        neg_mem (charpoly_coeff_mem_heckeAlgebra hN g (card n - 1))
    -- Expand `P` in monomials: a linear combination of the traces at `h ^ k * g`.
    simpa [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_fn] using
      sum_mem fun k _ ↦ (heckeAlgebra L).smul_mem (trace_mem (h ^ k * g)) (P.coeff k)⟩

/-- The trace `tr[(γ - 1) g P(φ)]` for the tame generator `γ` and the Frobenius element `φ` at
`Q.place j`, as a member of the Hecke algebra. -/
noncomputable def tameTrace (hN : IsGalRepTwist N a) (j : J) (P : EllAdicIntegers[X])
    (g : Gal(Ω/E)) : D.heckeAlgebra Q.place :=
  traceElement hN P (Q.frobData j).frob ((Q.frobData j).isPlaceOver.tameGenerator * g) -
    traceElement hN P (Q.frobData j).frob g

omit [DecidableEq J] in
/-- `tameTrace Q hN j 1 g` equals `traceElement hN (X - 1) γ g`: both are the trace `tr[(γ - 1) g]`
as a member of the Hecke algebra, where `γ` is the tame generator at `Q.place j`. -/
lemma tameTrace_one (hN : IsGalRepTwist N a) (j : J) (g : Gal(Ω/E)) :
    tameTrace (D := D) Q hN j 1 g =
      traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g := by
  ext
  simp [tameTrace, traceElement, sub_mul]

/-- The ideal `𝔞` of `𝕋[α]` generated by the `ℓ ^ ν tr[g]` and the traces `tr[r j g]` of the tied
relations `r j = γ j - 1 - α j P j (φ j)`, where `𝕋` is the Hecke algebra, `P j = (X - 1) H j` and
`α j` are polynomial variables. Reading only the coefficients of the square-free monomials
`α_S = ∏_{j ∈ S} α j` has the effect of `α j ^ 2 = 0`. -/
noncomputable def tiedIdeal (hN : IsGalRepTwist N a) (H : J → EllAdicIntegers[X]) :
    Ideal (MvPolynomial J (D.heckeAlgebra Q.place)) :=
  Ideal.span {z : MvPolynomial J (D.heckeAlgebra Q.place) |
    ∃ g : Gal(Ω/E), z = ℓ ^ ν • .C (traceElement hN 1 1 g) ∨
    ∃ j : J, z = .C (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) -
      .X j * .C (traceElement hN ((X - 1) * H j) (Q.frobData j).frob g)}

/-! ### One place: the dictionary between Galois elements and operators on forms -/

omit [Nonempty n] [DecidableEq J] [V.IsStd] [WeilData E] in
/-- Let a finite group `Γ` act through `ρ` by operators supported at the place `Q.place j`, let
`W = ∑ γ, weight (χ γ) • ρ γ` and `BW = B ∘ W`, and let `r`, `s` lie in the Hecke algebra. Suppose
that the weight is `f (· - shift) - root f`, and that `r x • z = s x • B z` for every form `z` of a
system `x` on which `Γ` acts by `ψ ∘ χ` for a character `ψ` with `ψ shift ≠ root`. Then
`W r = BW s`. -/
lemma weightedSum_mul_heckeAction_eq_of_eigen {j : J} {r s : D.heckeAlgebra Q.place} {Γ : Type*}
    [Group Γ] [Fintype Γ] {ρ : Γ →* D.integralEnd Q.place} {χ : Γ →* Multiplicative (ZMod (ℓ ^ ν))}
    {weight : ZMod (ℓ ^ ν) → ℤ} {BW : D.integralEnd Q.place}
    (shift : ZMod (ℓ ^ ν)) (root : ℂ) (B : D.formsOfLevel Q.place →ₗ[ℂ] V.forms κ)
    (hρ : ∀ γ : Γ, ρ γ ∈ D.localOperators Q j)
    (h_BW : ∀ y : D.formsOfLevel Q.place,
      (BW.val y : V.forms κ) = B ((weightedSum ρ χ weight).val y))
    (f : ZMod (ℓ ^ ν) → ℂ)
    (h_eigen : ∀ (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ)
      (z : D.formsOfLevel Q.place), (z : V.forms κ) ∈ (x : Isotypic V κ).val →
      (∀ γ : Γ, (ρ γ).val z = ψ (χ γ).toAdd • z) → ψ shift ≠ root →
      ιℓ.symm (r.val x) • (z : V.forms κ) = ιℓ.symm (s.val x) • B z)
    (h_weight : ∀ x : ZMod (ℓ ^ ν), f (x - shift) - root * f x = weight x) :
    weightedSum ρ χ weight * heckeAction r = BW * heckeAction s := by
  -- Test on a form `y` of one system `x`. For F : Z/ℓ^ν → ℂ let T F be the sum of the terms
  -- (F (χ γ - shift) - root F (χ γ)) • ρ γ y; T f is the weighted sum applied to `y`. The claim is
  -- linear in F, so it may be checked on characters ψ, where T ψ is an eigenvector or zero.
  refine Subtype.ext (formEnd_ext fun x y hy ↦ Subtype.ext ?_)
  let T : (ZMod (ℓ ^ ν) → ℂ) →ₗ[ℂ] D.formsOfLevel Q.place :=
    ∑ γ : Γ, LinearMap.smulRight (.proj ((χ γ).toAdd - shift) - root • .proj (χ γ).toAdd :
      (ZMod (ℓ ^ ν) → ℂ) →ₗ[ℂ] ℂ) ((ρ γ).1 y)
  have hT (F : ZMod (ℓ ^ ν) → ℂ) :
      T F = ∑ γ : Γ, (F ((χ γ).toAdd - shift) - root * F (χ γ).toAdd) • (ρ γ).1 y := by simp [T]
  have hT_mem (F : ZMod (ℓ ^ ν) → ℂ) : (T F : V.forms κ) ∈ (x : Isotypic V κ).val := by
    have hρ_mem (γ : Γ) : ((ρ γ).val y : V.forms κ) ∈ (x : Isotypic V κ).val := by
      obtain ⟨⟨A, hA_local⟩, hA⟩ := hρ γ
      simpa [hA] using Isotypic.map_mem hA_local hy
    simp [hT, sum_mem, smul_mem, hρ_mem]
  -- Shifting the summation index by γ: T ψ is an eigenvector with character ψ⁻¹ ∘ χ.
  have hT_eigen (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) (γ : Γ) :
      (ρ γ).1 (T ψ) = ψ⁻¹ (χ γ).toAdd • T ψ := by
    rw [hT, map_sum, Finset.smul_sum]
    refine sum_equiv (.mulLeft γ) _ _ fun δ ↦ ?_
    simp [← ψ.map_add_eq_mul, smul_smul, mul_left_comm, mul_sub, add_sub]
  -- The weights of T ψ carry the factor ψ (-shift) - root.
  have hT_zero (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) (hψ : ψ⁻¹ shift = root) : T ψ = 0 := by
    simp [← hψ, hT, sub_eq_neg_add, ψ.map_add_eq_mul]
  -- The characters are a basis of the functions on Z/ℓ^ν.
  have key : ιℓ.symm (r.1 x) • (formsOfLevel Q.place).subtype ∘ₗ T = ιℓ.symm (s.1 x) • B ∘ₗ T := by
    refine (AddChar.complexBasis _).ext fun ψ ↦ ?_
    by_cases h₀ : T ψ = 0
    · simp [h₀]
    · simpa using h_eigen x ψ⁻¹ _ (hT_mem ψ) (hT_eigen ψ) (mt (hT_zero ψ) h₀)
  have hT_f : T f = (weightedSum ρ χ weight).1 y := by
    simp [hT, weightedSum, h_weight, Int.cast_smul_eq_zsmul]
  -- Both Hecke operators act on `y` by scalars.
  have h_scalar (t : D.heckeAlgebra Q.place) : (heckeAction t).val y = ιℓ.symm (t.val x) • y :=
    Subtype.ext (diagOp_apply t.val x hy)
  simpa [h_BW, hT_f, h_scalar] using LinearMap.congr_fun key f

end Traces

variable {Q} in
/-- The tame generator `γ` at `w = Q.place j` acts as a diamond operator. Let the auxiliary places
be off the base level, let `N x` be the twist of `x.galRep` by a character `a` trivial at the tame
generators, and let `P` be a local choice at `w`: a unit `P.tameUnit` of residue `z̄` and a
logarithm `P.ind` modulo `ℓ ^ ν` on `𝔽_wˣ` with `P.ind z̄ = 1`; put `P.indDet = P.ind ∘ det` and
`⟨γ⟩ = P.diamond = diag (z̄, 1, …, 1)`. On a form `y` of the system `x` on which `GL_n(𝔽_w)` acts by
`ψ ∘ P.indDet`, we have `tr[(γ - 1) g p(φ)] = (⟨γ⟩ - 1) tr[g p(φ)]`, where `φ` is the Frobenius
element and the traces are those of `N x`. -/
lemma tameTrace_smul_eq_diamond_sub_one (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {N : Isotypic V κ → GalRep ℓ E n} [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {j : J} (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hx : (y : V.forms κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
      (D.placeRep Q j k).val y = ψ (P.indDet k).toAdd • y) :
    ιℓ.symm ((tameTrace Q hN j p g).val x) • (y : V.forms κ) =
      ιℓ.symm ((traceElement hN p (Q.frobData j).frob g : D.heckeAlgebra Q.place).val x) •
        ((D.placeRep Q j P.diamond - 1).val y : V.forms κ) := by
  rcases eq_or_ne y 0 with rfl | y_ne
  · simp
  let θ : FrobeniusDatum E := Q.frobData j
  let γ : Gal(Ω/E) := θ.isPlaceOver.tameGenerator
  obtain ⟨-, -, hℓ, -⟩ := hQ j
  -- The matrix of `γ` is semisimple with the only eigenvalue `ιℓ (ψ 1)`, so it is scalar.
  have eigen : y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) 0
      fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦
        ψ (P.ind (residueUnit k.1.det)).toAdd :=
    mem_parahoricEigenspace_det hQ P ψ hy
  have compat : IsParahoricCompatible (localFormRep V κ (Q.apart.star_ne j j)) y.1 P.ϖ
      (fun i : Fin (card n) ↦
        ψ (P.ind (residueUnit (diagGL (mulSingle i P.tameUnit)).1.det)).toAdd)
      (x.1.galRep θ.frob).1 (x.1.galRep γ).1 :=
    isParahoricCompatible_galRep θ.isPlaceOver P.v_ϖ P.localArtin_ϖ θ.isFrob_inv P.v_tameUnit
      P.localArtin_tameUnit (by simp) hℓ hx (coe_eq_zero.not.2 y_ne) 0 eigen (by simp)
  have killed : aeval (x.1.galRep γ).1 (X - C (ιℓ (ψ 1))) = 0 :=
    compat.aeval_inertia_eq_zero _ fun i ↦ by simp [← Units.coe_prod, P.ind_tameUnit]
  have scalar : (N x.1 γ).1 = ιℓ (ψ 1) • 1 := by
    simpa [hN.coe_apply, ha, γ, θ, sub_eq_zero, Algebra.algebraMap_eq_smul_one] using killed
  have trace_eq : (tameTrace Q hN j p g).1 x =
      (ιℓ (ψ 1) - 1) * (traceElement hN p θ.frob g : D.heckeAlgebra Q.place).1 x := by
    simp [tameTrace, traceElement, scalar, sub_mul, θ, γ]
  simp [trace_eq, hy, P.indDet_diamond, smul_sub, sub_smul, smul_smul, mul_sub, mul_comm, θ]

variable (V κ) {Q} in
/-- The polynomial `p(Ũ)` in the normalised operator `Ũ = a(φ) U`, where `U` is the Hecke operator
of `diag (ϖ, 1, …, 1)` for `proIwahori` at `Q.place j`, `ϖ = P.ϖ`, and `φ` is the Frobenius
element. -/
noncomputable abbrev aevalHecke {j : J} (P : Q.LocalChoice j) (a : Gal(Ω/E) →* EllAdicIntegers)
    (p : EllAdicIntegers[X]) : Module.End ℂ (V.forms κ) :=
  aeval
    (heckeCoset (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori (diagGL (mulSingle 0 P.ϖ)))
    (p.comp (C (a (Q.frobData j).frob) * X))

end BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section OnePlace

variable {Q} {j : J}

/-- Dictionary for the Frobenius element `φ`. Let the auxiliary places be off the base level (`hQ`),
let `N x` be the twist of `x.galRep` by `a` (`hN`), let `a` be `1` at the tame generators (`ha`),
and let `P` be a local choice at `w = Q.place j`, with uniformiser `ϖ` and logarithm `P.ind` modulo
`ℓ ^ ν` on `𝔽_wˣ`; put `P.indLine g = P.ind g₁₁`. If the stabiliser of a line in `GL_n(𝔽_w)` acts on
a form `y` of the system `x` through `ψ ∘ P.indLine`, where `ψ ((card n)!) ≠ 1`, then
`tr[(γ - 1) g p(φ)] = p(Ũ) tr[(γ - 1) g]` on `y`. Here `γ` is the tame generator at `w`,
`tr[(γ - 1) g p(φ)]` is `tameTrace`, and `p(Ũ)` is `aevalHecke`, for `Ũ = a(φ) U` with `U` the Hecke
operator of `diag (ϖ, 1, …, 1)` for the pro-unipotent Iwahori subgroup. -/
lemma tameTrace_smul_eq_aevalHecke (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} {ψ : AddChar (ZMod (ℓ ^ ν)) ℂ} (hψ : ψ (card n)! ≠ 1)
    {y : D.formsOfLevel Q.place} (hx : (y : V.forms κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).val y = ψ (P.indLine k).toAdd • y) :
    ιℓ.symm ((tameTrace Q hN j p g).val x) • (y : V.forms κ) =
      ιℓ.symm ((tameTrace Q hN j 1 g).val x) • aevalHecke V κ P a p (y : V.forms κ) := by
  let θ : FrobeniusDatum E := Q.frobData j
  obtain ⟨-, -, hℓ, -⟩ := hQ j
  have large_order : ψ (P.ind (residueUnit P.tameUnit)).toAdd ^ (card n)! ≠ 1 := by
    simp [P.ind_tameUnit, hψ, ← ψ.map_nsmul_eq_pow]
  let pTwist : EllAdicIntegers[X] := p.comp (C (a θ.frob) * X)
  let T : Matrix n n (PadicAlgCl ℓ) := (x.1.galRep θ.isPlaceOver.tameGenerator).1 - 1
  have iota_comp : ιℓ.toRingHom.comp (algebraMap EllAdicIntegers ℂ) = algebraMap _ _ :=
    RingHom.ext iota_ell_algebraMap
  -- In traces against `T`, polynomials in `U` on `y` act like those in the Frobenius matrix.
  have frob : ιℓ.symm (T * (N x.1 g).1).trace • aevalHecke V κ P a p y.1 =
      ιℓ.symm (aeval (x.1.galRep θ.frob).1 pTwist * T * (N x.1 g).1).trace • y.1 := by
    simpa only [map_map, iota_comp, aeval_map_algebraMap] using
      hecke_eq_frob_on_parahoricEigenspace θ.isPlaceOver P.v_ϖ P.localArtin_ϖ θ.isFrob_inv
        P.v_tameUnit
        P.localArtin_tameUnit (by simp) hℓ hx (fun s ↦ ψ (P.ind (residueUnit s)).toAdd)
        (ψ.val_isUnit _).ne_zero large_order (pTwist.map (algebraMap _ ℂ))
        (mem_parahoricEigenspace_line hQ P ψ hy)
  have hN_tame : (N x.1 θ.isPlaceOver.tameGenerator).1 = T + 1 := by simp [hN.coe_apply, ha, θ, T]
  simpa [θ, pTwist, tameTrace, traceElement, hN_tame, hN.coe_apply x.1 θ.frob, mul_add, add_mul,
    mul_assoc, aeval_comp, ← Algebra.smul_def] using frob.symm

/-- The dictionary for the tame generator `γ` at `w = Q.place j` on weighted norms. Let the
auxiliary places be off the base level (`hQ`), let `N x` be the twist of `x.galRep` by `a` (`hN`),
let `a` be `1` at the tame generators (`ha`), and let `P` be a local choice at `w`, whose
logarithm `P.ind` on `𝔽_wˣ` gives `P.indDet = P.ind ∘ det` with values modulo `ℓ ^ ν`. If `L` is
the norm over `GL_n(𝔽_w)` with weight `f ∘ P.indDet`, then
`L tr[(γ - 1) g p(φ)] = (⟨γ⟩ - 1) L tr[g p(φ)]`, where `φ` is the Frobenius element at `w`,
`⟨γ⟩ = P.diamond`, and the traces are `tameTrace` and `traceElement`. -/
lemma weightedSum_indDet_mul_tameTrace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E)) (f : ZMod (ℓ ^ ν) → ℤ) :
    weightedSum (D.placeRep Q j) P.indDet f * heckeAction (tameTrace Q hN j p g) =
      (D.placeRep Q j P.diamond - 1) * weightedSum (D.placeRep Q j) P.indDet f *
        heckeAction (traceElement hN p (Q.frobData j).frob g) := by
  have placeRep_mem (k : GL (Fin (card n)) (ResField (Q.place j))) :
      D.placeRep Q j k ∈ D.localOperators Q j :=
    residueRep_mem_localOperators hQ _
  let B : D.formsOfLevel Q.place →ₗ[ℂ] V.forms κ :=
    (formsOfLevel _).subtype ∘ₗ (D.placeRep Q j P.diamond - 1).1
  -- It suffices to compare the traces on eigenvectors, where `γ` acts as the diamond element.
  have dict (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ)
      (z : D.formsOfLevel Q.place) (hz : (z : V.forms κ) ∈ (x : Isotypic V κ).val)
      (hz_eigen : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
        (D.placeRep Q j k).val z = ψ (P.indDet k).toAdd • z) :
      ιℓ.symm ((tameTrace Q hN j p g).val x) • (z : V.forms κ) =
        ιℓ.symm ((traceElement hN p (Q.frobData j).frob g : D.heckeAlgebra Q.place).val x) • B z :=
    tameTrace_smul_eq_diamond_sub_one hQ hN ha P p g ψ hz hz_eigen
  exact weightedSum_mul_heckeAction_eq_of_eigen Q (shift := 0) (root := 0) (B := B) placeRep_mem
    (fun _ ↦ rfl) (f := fun s ↦ (f s : ℂ))
    (fun x ψ z hz hz_eigen _ ↦ dict x ψ z hz hz_eigen) (by simp)

/-- Let the auxiliary places be off the base level (`hQ`), and let `N x` be the twist of `x.galRep`
by `a`, which is `1` at the tame generators (`hN`, `ha`). The norm over `GL_n(𝔽_w)` at
`w = Q.place i` kills `tr[(γ - 1) g]`, where `γ` is the tame generator at `w` and `traceElement` is
the trace of the `N x` as an element of the Hecke algebra. -/
lemma norm_mul_traceElement_tameGenerator_eq_zero (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (i : J) (g : Gal(Ω/E)) :
    (∑ k : GL (Fin (card n)) (ResField (Q.place i)), D.residueRep Q (mulSingle i k)) *
      heckeAction (traceElement hN (X - 1) (Q.frobData i).isPlaceOver.tameGenerator g) = 0 := by
  obtain ⟨P⟩ := Q.nonempty_localChoice i
  -- The dictionary for `p = 1` and the weight `1`; the diamond element fixes the norm.
  have dict := weightedSum_indDet_mul_tameTrace hQ hN ha P 1 g 1
  rwa [weightedSum_one, sub_one_mul, mul_sum_monoidHom, sub_self, zero_mul, tameTrace_one] at dict

/-- Let the auxiliary places be off the base level and `w = Q.place j`. The norm over the stabiliser
of a line in `GL_n(𝔽_w)` (acting by `lineRep`) with weight `f ∘ P.indLine` has values fixed by the
pro-unipotent Iwahori subgroup of `GL_n(E_w)`. -/
lemma weightedSum_indLine_mem_levelSpace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (P : Q.LocalChoice j) (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place) :
    ((weightedSum (D.lineRep Q j) P.indLine f).val y : V.forms κ) ∈
      levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori :=
  mem_levelSpace_proIwahori hQ fun k hk _ ↦ by
    change (D.lineRep Q j k * weightedSum (D.lineRep Q j) P.indLine f).1 y = _
    rw [mul_weightedSum]
    simp [hk]

/-- Let the auxiliary places be off the base level and let `P` be a local choice at
`w = Q.place j`, with uniformiser `P.ϖ` and a logarithm modulo `ℓ ^ ν` on `𝔽_wˣ`, read on the first
entry as `P.indLine`. Let `L f` be the norm over the stabiliser of a line in `GL_n(𝔽_w)` with weight
`f ∘ P.indLine`, and let `a` be a character of the Galois group with values in the ℓ-adic integers.
There is an additive map `B` from weights to integral operators made of translates at `w`
(`localOperators`) with `B f = p(Ũ) L f`. Here `p(Ũ)` is `aevalHecke`, with `Ũ = a(φ) U` for the
Frobenius element `φ` and the Hecke operator `U` of `diag (P.ϖ, 1, …, 1)`. -/
lemma exists_aevalHecke_weightedSum (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) :
    ∃ B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place,
      (∀ f : ZMod (ℓ ^ ν) → ℤ, B f ∈ D.localOperators Q j) ∧
      ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
        aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y) := by
  have exists_op (f : ZMod (ℓ ^ ν) → ℤ) : ∃ b ∈ D.localOperators Q j, ∀ y : D.formsOfLevel Q.place,
      (b.1 y).1 = aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).1 y).1 := by
    have norm_mem : weightedSum (D.lineRep Q j) P.indLine f ∈ D.localOperators Q j :=
      sum_mem fun k _ ↦ zsmul_mem (residueRep_mem_localOperators hQ k.1) _
    exact exists_localOperators_aeval_hecke hQ norm_mem (diagGL (mulSingle 0 P.ϖ))
      (p.comp (C (a (Q.frobData j).frob) * X)) (weightedSum_indLine_mem_levelSpace hQ P f)
  choose B B_mem B_apply using exists_op
  have B_add (f f' : ZMod (ℓ ^ ν) → ℤ) : B (f + f') = B f + B f' := by
    ext
    simp [B_apply]
  exact ⟨.mk' B B_add, B_mem, B_apply⟩

variable {P : Q.LocalChoice j} {p : EllAdicIntegers[X]}
  {B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place}

/-- Let the auxiliary places be off the base level (`hQ`), and let `N x` be the twist of `x.galRep`
by `a`, which is `1` at the tame generators (`hN`, `ha`). Fix an index `j` and a local choice `P`
at `Q.place j`, with tame generator `γ` and Frobenius element `φ`. Let `B f` be `p(Ũ)`
(`aevalHecke V κ P a p`: forms on `V` of weight `κ`, `Ũ = a(φ) U`, `U` the Hecke operator of
`diag (P.ϖ, 1, …, 1)`) after the norm over the stabiliser of the line with weight `f ∘ P.indLine`
(`hB`). Then `p(Ũ) L tr[(γ - 1) g]` and `L tr[(γ - 1) g p(φ)]` have the same image under a ring map
`σ` on `𝒜 = D.integralEnd Q.place` that kills each `T` with `2 (card n)! T ∈ ℓ ^ ν 𝒜` (`hσ`).
The traces are `tameTrace`, and `L` is the norm whose weight is the logarithm `P.indLine` lifted to
`ℤ` by `valMinAbs`. -/
lemma map_aevalHecke_valMinAbs_mul_tameTrace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (card n)!)) (g : Gal(Ω/E)) :
    σ (B ZMod.valMinAbs * heckeAction (tameTrace Q hN j 1 g)) =
      σ (weightedSum (D.lineRep Q j) P.indLine ZMod.valMinAbs *
        heckeAction (tameTrace Q hN j p g)) := by
  -- `ℰ f` is the difference of the two operators, taken at the weight `f`. The operator
  -- `p(Ũ) tr[(γ - 1) g] - tr[(γ - 1) g p(φ)]` vanishes on the eigenforms of the stabiliser for the
  -- characters `ψ ∘ P.indLine` with `ψ (n!) ≠ 1`. Their sum contains the values of the weighted
  -- norms for the weights `f (· - n!) - f`, so `ℰ` vanishes at these weights.
  let ℰ : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place :=
    (AddMonoidHom.mulRight (heckeAction (tameTrace Q hN j 1 g))).comp B -
      (AddMonoidHom.mulRight (heckeAction (tameTrace Q hN j p g))).comp
        (weightedSum (D.lineRep Q j) P.indLine)
  rw [← sub_eq_zero, ← σ.map_sub]
  refine map_valMinAbs_eq_zero_of_shift hσ ℰ fun f ↦ sub_eq_zero.2 (Eq.symm ?_)
  -- The eigenvectors to be tested are those with `ψ (n!) ≠ 1`, where the dictionary applies.
  have lineRep_mem (k : residueLineStabilizer (ResField (Q.place j)) (card n)) :
      D.lineRep Q j k ∈ D.localOperators Q j :=
    residueRep_mem_localOperators hQ _
  let U : D.formsOfLevel Q.place →ₗ[ℂ] V.forms κ :=
    LinearMap.domRestrict (aevalHecke V κ P a p) _
  have dict (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ)
      (z : D.formsOfLevel Q.place) (hz : (z : V.forms κ) ∈ (x : Isotypic V κ).val)
      (hz_eigen : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
        (D.lineRep Q j k).val z = ψ (P.indLine k).toAdd • z)
      (hψ : ψ ((card n)! : ZMod (ℓ ^ ν)) ≠ 1) :
      ιℓ.symm ((tameTrace Q hN j p g).val x) • (z : V.forms κ) =
        ιℓ.symm ((tameTrace Q hN j 1 g).val x) • U z :=
    tameTrace_smul_eq_aevalHecke hQ hN ha P p g hψ hz hz_eigen
  exact weightedSum_mul_heckeAction_eq_of_eigen Q (shift := ((card n)! : ZMod (ℓ ^ ν))) (root := 1)
    (B := U) lineRep_mem (hB _) (f := fun s ↦ (f s : ℂ)) dict (by simp)

/-- Let the auxiliary places be off the base level (`hQ`), let `P` be a local choice at
`w = Q.place j` for an index `j`, `p` a polynomial and `a` a character. Let `B f` be
`p(Ũ) = aevalHecke V κ P a p` after the norm over the stabiliser of the line in `GL_n(𝔽_w)` with
weight `f ∘ P.indLine` (`hB`). Then the stabiliser fixes the values of `B 1`. -/
lemma lineRep_mul_eq_self (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (k : residueLineStabilizer (ResField (Q.place j)) (card n)) : D.lineRep Q j k * B 1 = B 1 := by
  obtain ⟨k₀, hk⟩ := k
  obtain ⟨g₀, rfl⟩ := reduceGL_surjective k₀
  have hg₀ : g₀.1 ∈ blockParahoric (min 1) := reduceGL_mem_residueLineStabilizer_iff.1 hk
  ext y : 3
  have norm_fixed : ((weightedSum (D.lineRep Q j) P.indLine 1).1 y).1 ∈
      parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1) 1 := by
    refine ⟨weightedSum_indLine_mem_levelSpace hQ P 1 y, fun g hg ↦ ?_⟩
    rw [localFormRep_apply_eq_lineRep hQ hg, ← Module.End.mul_apply, ← Subalgebra.coe_mul,
      mul_weightedSum]
    simp [Pi.one_def]
  -- `U` preserves the forms fixed by the parahoric subgroup, hence so does `p(Ũ)`.
  obtain ⟨-, B_fixed⟩ : ((B 1).1 y).1 ∈
      parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1) 1 := by
    rw [hB, aevalHecke, ← aeval_map_algebraMap ℂ]
    exact aeval_apply_smul_mem_of_le_comap norm_fixed _ _
      (parahoricEigenspace_mem_invtSubmodule (localFormRep V κ (Q.apart.star_ne j j)) P.v_ϖ
        (χ := 1))
  -- On forms, an element of the stabiliser acts through any of its lifts to the parahoric subgroup.
  simpa [← localFormRep_apply_eq_lineRep hQ hg₀] using B_fixed g₀ hg₀

/-- Let the auxiliary places `w i = Q.place i` be off the base level (`hQ`), and let `P` be a local
choice at `w j` for an index `j`, with uniformiser `ϖ` and Frobenius element `φ`, and let `q` be the
order of the residue field at `w j`. Let `U' = B 1` be `p(Ũ)` after the norm over the stabiliser of
the line (`hB`), where `p = (X - q ^ t) H`, `Ũ = a(φ) U` and `U` is the Hecke operator of
`diag (ϖ, 1, …, 1)`, and let `U'` be made of translates at `w j` (`hB_mem`). Let `δ` be in the Hecke
algebra, and suppose that the Hecke polynomial at `w j` of every base system where `δ` does not
vanish is, after scaling by `1 / a(φ)`, a chain of `t + 1` roots `1, q, …, q ^ t` times a divisor of
`H` (`HasRootChain`). Then `δ Nm U' = 0`, where `Nm` is the sum over `∏ GL_n(𝔽_{w i})`. -/
lemma heckeAction_mul_norm_mul_eq_zero (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (hB_mem : B 1 ∈ D.localOperators Q j) {H : EllAdicIntegers[X]} {t : ℕ}
    (hp : p = (X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H) (δ : D.heckeAlgebra Q.place)
    (h_chain : ∀ x : D.Eigensystem Q.place, x.val ∈ D.Eigensystem ![] → δ.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) (H.map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ (t + 1)) :
    heckeAction δ * (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
      B 1 = 0 := by
  obtain ⟨-, -, -, h_sys⟩ := hQ j
  obtain ⟨F, F_pos, F_inv⟩ := V.exists_isUnitary_formTranslation κ
  have unitary : IsUnitary (localFormRep V κ (Q.apart.star_ne j j)).ρ F :=
    ⟨F_pos, fun _ _ _ ↦ F_inv ..⟩
  -- The values of `S = Nm U'` have base level. We show that `δ S y` is orthogonal to all `δ w` with
  -- `w` of base level, hence to itself.
  let S : D.integralEnd Q.place := (∑ g, D.residueRep Q g) * B 1
  have S_base (y : D.formsOfLevel Q.place) : (S.1 y).1 ∈ D.formsOfLevel ![] := by
    refine mem_formsOfLevel_empty_iff_residueRep_fixed.2 fun g ↦ ?_
    rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, ← mul_assoc, mul_sum_monoidHom]
  -- A form `w` of base level in a system where `δ` does not vanish is orthogonal to the values of
  -- `U'` by the chain lemma, and the finite groups fix it.
  have orth (x : D.Eigensystem Q.place) (hx : x.1 ∈ D.Eigensystem ![]) (hδ : δ.1 x ≠ 0)
      (w : V.forms κ) (hw : w ∈ x.1.1 ⊓ D.formsOfLevel ![]) (y : D.formsOfLevel Q.place) :
      F w (S.1 y).1 = 0 := by
    rcases eq_or_ne w 0 with rfl | w_ne
    · simp
    obtain ⟨w_sph, ev, poly_eq, w_eigen⟩ := hasHeckePolyAt_iff_localFormRep.1
      (hasHeckePolyAt_of_mem_eigenformsAt (h_sys _ hx hw) (Q.apart.star_ne j j))
    have orth_B : F w ((B 1).1 y).1 = 0 := by
      rw [hB, aevalHecke, ← aeval_map_algebraMap ℂ]
      simpa [hp, H.map_comp] using pairing_aeval_heckeCoset_eq_zero unitary w_sph w_ne poly_eq
        w_eigen P.v_ϖ (((isUnit _).map a).map _).ne_zero (h_chain x hx hδ)
        (weightedSum_indLine_mem_levelSpace hQ P 1 y)
    have term (g : ∀ j, GL (Fin (card n)) (ResField (Q.place j))) :
        F w ((D.residueRep Q g).1 ((B 1).1 y)).1 = 0 := by
      have w_fixed : ((D.residueRep Q g).1 ⟨w, formsOfLevel_base_le _ hw.2⟩).1 = w :=
        congrArg Subtype.val (mem_formsOfLevel_empty_iff_residueRep_fixed.1 hw.2 g)
      rw [← w_fixed]
      exact (F_inv ..).trans orth_B
    simp [S, term]
  have comm : Commute (heckeAction δ) S :=
    .mul_right (.sum_right _ _ _ fun g _ ↦ commute_heckeAction_residueRep Q hQ δ g)
      (localOperators.commute_heckeAction hB_mem δ)
  rw [mul_assoc]
  ext y : 3
  have orth_base :
      D.formsOfLevel ![] ≤ (F.flip ((heckeAction δ * S).1 y).1 ∘ₛₗ diagOp δ.1).ker := by
    refine formsOfLevel_le_of_eigensystem ?_
    rintro ⟨x, f, ⟨hf, hf_base⟩, hf_ne⟩ w hw
    -- The system `x` of base level, read at the auxiliary level.
    let ξ : D.Eigensystem Q.place := ⟨x, f, ⟨hf, formsOfLevel_base_le _ hf_base⟩, hf_ne⟩
    by_cases hδ : δ.1 ξ = 0
    · simp [diagOp_apply _ ξ hw.1, hδ]
    · simp [diagOp_apply _ ξ hw.1, comm.eq, orth ξ ⟨f, ⟨hf, hf_base⟩, hf_ne⟩ hδ w hw]
  by_contra δS_ne
  exact (F_pos _ δS_ne).ne' (orth_base (S_base y))

end OnePlace

end New.Patching.BaseLevel

end GrhPort3

-- New.Congruences.FirstOrder.AuxiliaryPrimeTie
section GrhPort4

/-!
# The family of operators at the auxiliary places

Forms of the base data `D` are taken at principal level at the auxiliary places `Q.place j`. Each
isotypic space `x` has a Galois representation `N x`. This is the twist of `x.galRep` by a character
`a` that is trivial at the tame generators. This file builds the first-order term `∂` at one place.
It then builds the family `∏ (Nm j + α j ∂ j)` that kills the ideal of the tied relations. Finally
it shows that the top coefficient of Ribet's element clears the denominator of the projection to the
lifts.

## Main definitions and results

* `New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob`: the first-order term `∂`
  at one place.
* `New.Patching.BaseLevel.exists_deformed_norm_family`: the family `∏ (Nm j + α j ∂ j)`, with `Nm j`
  the sum over `GL_n` of the residue field of `Q.place j` and `α j` variables, kills the ideal of
  the tied relations and, up to powers of a Hecke operator `δ`, factors through the base level; both
  hold modulo `ℓ ^ ν / (2 n!)`.
* `New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms`,
  `New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms`: the top coefficient of Ribet's
  element clears the denominator of the projection to the lifts.

Notions from other files:
* `New.Patching.BaseLevel.formsOfLevel`, `New.Patching.BaseLevel.Eigensystem`: the forms of the type
  fixed by `D` that have principal level at the places `L j` and maximal level at the other places
  off `D.places` and its conjugate. The empty family `L = ![]` gives the base level. Systems of
  level `L` are the isotypic spaces (`New.Patching.Isotypic`, spaces of forms with given Hecke
  eigenvalues at almost all places) that contain a nonzero form of level `L`.
* `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.localOperators`: the endomorphisms
  of the forms of level `L` that preserve the integral forms, and those among them that come from
  integral combinations of translations supported at `Q.place j` and its conjugate.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the `ℓ`-adic
  functions `t` on systems such that scaling each system `x` by `ιℓ.symm (t x)` preserves the
  integral forms, and the operator that such a function defines.
* `New.Patching.BaseLevel.traceElement` (in `New.Congruences.FirstOrder.TiedTraces`): the trace
  `x ↦ tr (P(N x h) N x g)` on systems of level `L`, as a member of the Hecke algebra.
* `New.Patching.BaseLevel.tiedIdeal` (in `New.Congruences.FirstOrder.TiedTraces`): the ideal of
  `𝕋[α]` generated by the `ℓ ^ ν tr[g]` and the traces of the tied relations
  `r j = γ j - 1 - α j (φ j - 1) H j (φ j)`.

## Relation to the literature

The norm map from one deep auxiliary level to the base level is deformed in parameters, one per
place, that tie tame inertia to Frobenius. The top coefficient of Ribet's Hecke element, a
polynomial in these parameters, clears the denominator of the projection to lifts up to a known
factor; the orders of the even classes do not enter the bound. Auxiliary tame level and first-order
derivatives in diamond operators occur in the literature in other settings. Related work: Wiles, The
Iwasawa conjecture for totally real fields, 1990; Lecouturier, Mazur–Tate conjecture for prime
conductor, 2019; Dotto–Thorne, Residually reducible representations of rank 2, 2026.

At a suitable Frobenius element, the Hecke polynomial of a weak lift is a full chain of roots times
a factor that is integral once normalised. With the chain lemma this gives, at each added place, an
integral operator on forms under which the tie of inertia to Frobenius holds and weak lifts do not
move. In the literature the chain lemma follows from the spherical unitary dual and Jacquet modules.
Related work: Tadić, Spherical unitary dual of GL(n), 1986; Casselman, Unramified principal series
of p-adic groups I, 1980; Clozel–Harris–Taylor, Automorphy for some l-adic lifts (Lemma 3.1.3,
§3.4), 2008.
-/

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.BaseLevel

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

/-! ### One place: the operator `∂` -/

set_option synthInstance.maxHeartbeats 200000

omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
lemma integralEnd_mul_apply (s s' : D.integralEnd Q.place) (y : D.formsOfLevel Q.place) :
    (s * s').val y = s.val (s'.val y) := rfl

omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
lemma isSMulRegular_integralEnd {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular (D.integralEnd Q.place) k := by
  intro s s' h
  refine Subtype.ext (LinearMap.ext fun y ↦ ?_)
  have h_apply : k • s.val y = k • s'.val y := congr(($h).val y)
  simp only [← cast_smul_eq_nsmul ℂ] at h_apply
  exact smul_right_injective _ (cast_ne_zero.2 hk) h_apply

omit [DecidableEq J] in
/-- Let `N x` be the twist of `x.galRep` by `a` (`hN`), and let `frob` be the Frobenius element and
`q` the order of the residue field at `Q.place j`. If `q = 1` in the target of `σ`, then the traces
`tr[(frob - q ^ t) H(frob) g]` and `tr[(frob - 1) H(frob) g]` of the `N x` (`traceElement`) act by
operators with the same image under `σ`. -/
lemma map_traceElement_sub_pow_mul (hN : IsGalRepTwist N a) {R : Type*} [Ring R]
    (σ : D.integralEnd Q.place →+* R) {j : J} (q_one : ((Q.place j).q : R) = 1)
    (H : EllAdicIntegers[X]) (t : ℕ) (g : Gal(Ω/E)) :
    σ (heckeAction
      (traceElement hN ((X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H) (Q.frobData j).frob g)) =
      σ (heckeAction (traceElement hN ((X - 1) * H) (Q.frobData j).frob g)) := by
  let tr : EllAdicIntegers[X] →+ D.heckeAlgebra Q.place :=
    .mk' (traceElement hN · (Q.frobData j).frob g) (by simp [traceElement, add_mul, add_def])
  -- The two polynomials differ by a multiple of `q ^ t - 1`, and `σ` sends `q` to `1`.
  change σ (heckeAction (tr ((X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H))) =
    σ (heckeAction (tr ((X - 1) * H)))
  have p_eq : (X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H =
      X * H - (Q.place j).q ^ t • H := by
    simp [sub_mul]
  have one_eq : (X - 1) * H = X * H - H := sub_one_mul X H
  rw [p_eq, one_eq, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub, map_nsmul, map_nsmul,
    map_nsmul]
  simp [q_one]

/-- Let the auxiliary places `w i = Q.place i` be off the base level, let `N x` be the twist of
`x.galRep` by `a`, which is `1` at the tame generators, and let `δ` be in the Hecke algebra. Write
`γ` and `φ` for the tame generator and the Frobenius element at `w j`, and `q` for the order of the
residue field there. Suppose that the Hecke polynomial at `w j` of every base system where `δ` does
not vanish is, after scaling by `1 / a(φ)`, a chain of roots `1, q, …, q ^ (t - 1)`, with `t ≠ 0`,
times a divisor of `H` (`HasRootChain`). Write `Nm` for the sum over `∏ GL_n(𝔽_{w i})`, `c` for the
common multiple of the stabiliser orders in `D`, and `≡` for equality after the reduction `σ` modulo
`ℓ ^ ν / (2 n!)`. Then there is an integral operator `∂` (`der`) in `D.localOperators Q j`, made of
translates at `w j`, such that for all `g` in the Galois group, `Nm_j tr[(γ - 1) g] = 0` and
`∂ tr[(γ - 1) g] ≡ Nm_j tr[(φ - 1) H(φ) g]`, where `Nm_j` is the sum over `GL_n(𝔽_w)` at `w = w j`,
and such that each `g ∈ GL_n(𝔽_w)` has an integral operator `Z` with `c ∂ (g - 1) ≡ Nm_j Z` and
`δ Nm Z = 0`. -/
theorem exists_mul_traceElement_tameGenerator_eq_frob (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (j : J) {H : EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (δ : D.heckeAlgebra Q.place)
    (h_chain : ∀ x : D.Eigensystem Q.place, x.val ∈ D.Eigensystem ![] → δ.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) (H.map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (card n)!)) :
    ∃ der ∈ D.localOperators Q j,
      (∀ g : Gal(Ω/E),
        (∑ k : GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q (mulSingle j k)) *
          heckeAction (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) = 0) ∧
      (∀ g : Gal(Ω/E), σ (der * heckeAction
          (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g)) =
        σ ((∑ k : GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q (mulSingle j k)) *
          heckeAction (traceElement hN ((X - 1) * H) (Q.frobData j).frob g))) ∧
      ∀ g : GL (Fin (card n)) (ResField (Q.place j)),
        ∃ Z : D.integralEnd Q.place, σ (c • (der * (D.residueRep Q (mulSingle j g) - 1))) =
          σ ((∑ k : GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q (mulSingle j k)) * Z) ∧
        heckeAction δ *
          (∑ k : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q k) * Z = 0 := by
  -- Put `∂ = -Tr p(Ũ) L Tr'` with `p = (X - q ^ t') H` and `t = t' + 1`, where `L` is the norm
  -- over the stabiliser of a line weighted by the logarithm and `Tr`, `Tr'` are the sums over
  -- representatives of its cosets and over their inverses.
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  obtain ⟨P⟩ := Q.nonempty_localChoice j
  have hσ_char : ((ℓ ^ ν : ℕ) : R) = 0 := hσ.natCast_eq_zero
  let ρ : GL (Fin (card n)) (ResField (Q.place j)) →* D.integralEnd Q.place := D.placeRep Q j
  let K : Subgroup _ := residueLineStabilizer (ResField (Q.place j)) (card n)
  let p : EllAdicIntegers[X] := (X - C ((Q.place j).q ^ t' : EllAdicIntegers)) * H
  obtain ⟨B, B_mem, hB⟩ := exists_aevalHecke_weightedSum (a := a) hQ P p
  have ρ_mem (k : GL (Fin (card n)) (ResField (Q.place j))) : ρ k ∈ D.localOperators Q j :=
    residueRep_mem_localOperators hQ k
  have Tr_mem : cosetNorm ρ K ∈ D.localOperators Q j := sum_mem fun _ _ ↦ ρ_mem _
  have Tr'_mem : cosetNormInv ρ K ∈ D.localOperators Q j := sum_mem fun _ _ ↦ ρ_mem _
  have der_mem : cosetDerivative ρ K B ∈ D.localOperators Q j :=
    neg_mem (mul_mem (mul_mem Tr_mem (B_mem _)) Tr'_mem)
  refine ⟨cosetDerivative ρ K B, der_mem,
    norm_mul_traceElement_tameGenerator_eq_zero hQ hN ha j, fun g ↦ ?_, fun g ↦ ?_⟩
  · -- Replace `p(Ũ)` by `p(φ)`, sum the logarithms over the lines to that of the determinant,
    -- and read `γ` as the diamond element.
    have comm (s : D.heckeAlgebra Q.place) : Commute (σ (cosetNormInv ρ K)) (σ (heckeAction s)) :=
      (localOperators.commute_heckeAction Tr'_mem s).symm.map σ
    have q_one : ((Q.place j).q : R) = 1 := by
      simpa [(FinPlace.one_lt_q _).le, sub_eq_zero]
        using hσ_char.symm.dvd.trans (Q.dvd_q_sub_one j).natCast
    rw [← tameTrace_one]
    calc _ = -(σ (cosetNorm ρ K) * σ (B ZMod.valMinAbs * heckeAction (tameTrace Q hN j 1 g)) *
            σ (cosetNormInv ρ K)) := by
          simp only [cosetDerivative, neg_mul, map_neg, map_mul, mul_assoc, (comm _).eq]
      _ = -(σ (cosetNorm ρ K * weightedSum (D.lineRep Q j) P.indLine ZMod.valMinAbs *
            cosetNormInv ρ K) * σ (heckeAction (tameTrace Q hN j p g))) := by
          rw [map_aevalHecke_valMinAbs_mul_tameTrace hQ hN ha hB hσ]
          simp only [map_mul, mul_assoc, (comm _).eq]
      _ = -σ (weightedSum ρ P.indDet ZMod.valMinAbs * heckeAction (tameTrace Q hN j p g)) := by
          rw [lineRep, map_cosetNorm_mul_weightedSum_mul_cosetNormInv ρ hσ_char, P.transfer_indLine,
            map_mul]
      _ = -(σ ((ρ P.diamond - 1) * weightedSum ρ P.indDet ZMod.valMinAbs) *
            σ (heckeAction (traceElement hN p (Q.frobData j).frob g))) := by
          rw [weightedSum_indDet_mul_tameTrace hQ hN ha, map_mul]
      _ = _ := by
          rw [map_sub_one_mul_weightedSum_valMinAbs ρ hσ_char _ P.indDet_diamond,
            map_traceElement_sub_pow_mul Q hN σ q_one H t' g, neg_mul, neg_neg, map_mul]
          rfl
  · -- The stabiliser of the line fixes `U' = B 1`, so `c U'` is a norm, and `δ Nm U' = 0`.
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D.integralEnd Q.place, ∑ k : K, ρ ↑k⁻¹ * Ψ * ρ k = c :=
      exists_higman_operator hQ (.comp (.mulSingle _ j) K.subtype) fun _ ↦ by simp
    have B_shift (f : ZMod (ℓ ^ ν) → ℤ) (k : K) :
        B f * ρ k = B fun s ↦ f (s - (P.indLine k).toAdd) := by
      ext y : 3
      rw [hB, ← weightedSum_mul]
      exact hB f _
    have norm_inv (k : GL (Fin (card n)) (ResField (Q.place j))) :
        heckeAction δ * (∑ g, D.residueRep Q g) * ρ k = heckeAction δ * ∑ g, D.residueRep Q g :=
      (mul_assoc ..).trans (congrArg _ (sum_monoidHom_mul (D.residueRep Q) (mulSingle j k)))
    have B_fixed (k : K) : ρ k * B 1 = B 1 := lineRep_mul_eq_self hQ hB k
    have norm_B_zero : heckeAction δ * (∑ g, D.residueRep Q g) * B 1 = 0 :=
      heckeAction_mul_norm_mul_eq_zero hQ hB (B_mem 1) rfl δ h_chain
    have no_torsion : IsSMulRegular (D.integralEnd Q.place) (Fintype.card K) :=
      isSMulRegular_integralEnd Q card_ne_zero
    exact exists_map_nsmul_mul_sub_one_eq_sum_mul ρ hσ_char P.indLine B B_shift B_fixed hΨ
      norm_inv norm_B_zero no_torsion g

open Algebra in
omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
/-- Integral operators made of translates at two different auxiliary places (`localOperators`)
commute. -/
lemma commute_of_mem_localOperators_of_ne (i j : J) (hij : i ≠ j) (s : D.integralEnd Q.place)
    (hs : s ∈ D.localOperators Q i)
    (s' : D.integralEnd Q.place) (hs' : s' ∈ D.localOperators Q j) : Commute s s' := by
  obtain ⟨g, hg⟩ := hs
  obtain ⟨g', hg'⟩ := hs'
  have h_comm : Commute g.1 g'.1 := by
    refine commute_of_mem_adjoin_of_forall_mem_commute g'.2 ?_
    rintro _ ⟨h, hh, rfl⟩
    exact (commute_of_mem_localGroupAlgebra g.2
      (by simp [Gf.mem_supportedOn.1 hh, Q.apart.1.ne hij, Q.apart.2])).symm
  ext y : 3
  simpa [hg, hg'] using LinearMap.congr_fun h_comm.eq y.1

open Finset in
/-- The family. Let the auxiliary places `w j = Q.place j` be off the base level (`hQ`), and let
`N x` be the twist of `x.galRep` by `a`, which is `1` at the tame generators (`hN`, `ha`). Let `𝕋`
be the Hecke algebra, `c` the common multiple of the stabiliser orders in `D`, `Nm` the sum over the
finite group `∏ GL_n(𝔽_{w j})`, and `𝔞 = tiedIdeal` the ideal of `𝕋[α]` (polynomials over `𝕋` in
variables `α j`, `j ∈ J`) spanned by the `ℓ ^ ν tr[g]` and the
`tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]`. Here `tr[…]` is the trace of `N x`, read as an element
of `𝕋`. These generators tie the tame generators `γ j` to the Frobenius elements `φ j`. Write `≡`
for equality after a ring map `σ` that kills every operator `T` with `2 n! T` divisible by `ℓ ^ ν`
(`IsReductionMod`). Let `δ = c² δ'` with `δ' ∈ 𝕋`. Suppose that at each `w j`, with residue field of
order `q`, the following holds for every system of the base level where `δ'` does not vanish: its
Hecke polynomial, after scaling by `1 / a(φ j)`, is a chain of roots `1, q, …, q ^ (t - 1)`, with
`t ≠ 0`, times a divisor of `H j` (`HasRootChain`). Then there are integral operators `𝒩 S`, the
coefficients of `𝒩 = ∑ 𝒩 S α_S` with `α_S = ∏_{j ∈ S} α j`, that commute with `𝕋` and have
`𝒩 ∅ = Nm`. They satisfy `𝒩 𝔞 ≡ 0` and `δ ^ #J 𝒩 ≡ Y Nm`, where `Y = ∑ Y S α_S` is integral and
`Y ∅ = δ ^ #J`: one factor `δ` for each place. The first congruence is stated for the coefficient of
`∏ α j`. As `𝔞` is an ideal, this covers all square-free monomials (multiply by `α_{Sᶜ}`), which are
all that count where `α j ^ 2 = 0`. -/
theorem exists_deformed_norm_family (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (δ' : D.heckeAlgebra Q.place)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] → δ'.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (Fintype.card n)!)) :
    ∃ 𝒩 Y : Finset J → D.integralEnd Q.place,
      (∀ (s : D.heckeAlgebra Q.place) (S : Finset J), Commute (heckeAction s) (𝒩 S)) ∧
      𝒩 ∅ = ∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g ∧
      (∀ G ∈ tiedIdeal Q hN H,
        σ (∑ S : Finset J, 𝒩 Sᶜ * heckeAction (G.coeff (∑ j ∈ S, .single j 1))) = 0) ∧
      (∀ S : Finset J, σ ((c ^ 2 • heckeAction δ') ^ card J * 𝒩 S) =
        σ (Y S * ∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g)) ∧
      Y ∅ = (c ^ 2 • heckeAction δ') ^ card J := by
  -- Multiply the factors `Nm j + α j ∂ j`, one for each place.
  choose der der_mem norm_kills tie der_mul_sub_one using fun j : J ↦
    exists_mul_traceElement_tameGenerator_eq_frob Q hQ hN ha j ht δ' (h_chain j) hσ
  obtain ⟨𝒩, comm, h_empty, h_last⟩ := exists_empty_eq_sum_and_insert_eq_mul (D.residueRep Q)
    (fun j ↦ (D.localOperators Q j).toSubring) (commute_of_mem_localOperators_of_ne Q)
    (fun _ ↦ residueRep_mem_localOperators hQ) der_mem
  have hecke_comm (s : D.heckeAlgebra Q.place) (S : Finset J) : Commute (heckeAction s) (𝒩 S) :=
    comm _ (fun _ _ h ↦ localOperators.commute_heckeAction h s) S
  obtain ⟨Ψ, hΨ⟩ := exists_higman_operator hQ (.id _) Function.injective_id
  choose Y factor Y_empty using fun S : Finset J ↦ exists_map_pow_mul_family_eq_mul_norm hΨ
    (commute_heckeAction_residueRep Q hQ δ') (hecke_comm δ') h_empty h_last der_mul_sub_one S
    S.card_le_univ
  refine ⟨𝒩, Y, hecke_comm, h_empty, fun G hG ↦ ?_, factor, Y_empty ∅ rfl⟩
  -- Prove the claim for all multiples `G' G`; induction over the span reduces it to the multiples
  -- `G' z` of the generators `z`.
  suffices multiples : ∀ G' : MvPolynomial J (D.heckeAlgebra Q.place),
      σ (∑ S, 𝒩 Sᶜ * heckeAction ((G' * G).coeff (∑ j ∈ S, .single j 1))) = 0 by
    simpa only [one_mul] using multiples 1
  intro G'
  induction hG using Submodule.span_induction generalizing G' with
  | zero => simp
  | add G₁ G₂ _ _ h₁ h₂ =>
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, sum_add_distrib, h₁,
      h₂, add_zero]
  | smul G₁ G₂ _ h =>
    rw [smul_eq_mul, ← mul_assoc]
    exact h _
  | mem z hz =>
    obtain ⟨g, rfl | ⟨j, rfl⟩⟩ := hz
    · -- The multiples of `ℓ ^ ν` are killed by `σ`.
      simp only [mul_smul_comm, MvPolynomial.coeff_smul, map_nsmul, ← smul_sum]
      rw [nsmul_eq_mul, hσ.natCast_eq_zero, zero_mul]
    · -- The tie at `w j` cancels the two terms of a tied relation.
      exact map_top_coeff_mul_C_sub_X_mul_C_eq_zero (heckeAction (D := D) (L := Q.place)).toRingHom
        h_last
        (norm_kills j g) (tie j g) G'

section

omit [Nonempty n] [V.IsStd] [WeilData E]

/-- Assume that the auxiliary places `Q.place j` are off the level of the base data `D`. Then `c`
times a form of base level `![]` is a norm: an integral operator `Ψ` has `Nm (Ψ y) = c y` for all
such forms `y`, where `Nm` is the sum of the action `residueRep` of the finite group
`∏ GL_n(𝔽_{w j})` and `c` is the common multiple of the stabiliser orders in `D`. -/
lemma exists_norm_apply_eq_smul (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) :
    ∃ Ψ : D.integralEnd Q.place, ∀ y : D.formsOfLevel Q.place, y.val ∈ D.formsOfLevel ![] →
      ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) * Ψ).val y =
        c • y := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D.integralEnd Q.place, ∑ g,
    D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g = c :=
    exists_higman_operator hQ (.id _) Function.injective_id
  refine ⟨Ψ, fun y hy ↦ ?_⟩
  have fixed (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) : (D.residueRep Q g).1 y = y :=
    mem_formsOfLevel_empty_iff_residueRep_fixed.1 hy g
  rw [← Equiv.sum_comp (.inv _) (D.residueRep Q)]
  calc _ = (∑ g, D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g).1 y := by simp [fixed]
    _ = c • y := by
        rw [hΨ, SubringClass.coe_natCast, Module.End.natCast_apply]

/-! ### From the top coefficient to the denominator -/

omit [DecidableEq J] in
/-- For `A` and `δ₀` in the Hecke algebra, an integral scalar `n₀` and the constant `c` of the base
data, `δ₀ - n₀` divides `(c² A δ₀) ^ k - (n₀ c²) ^ k A ^ k` in the Hecke algebra. -/
lemma sub_dvd_pow_sub_smul_pow (A δ₀ : D.heckeAlgebra Q.place) (n₀ : EllAdicIntegers) (k : ℕ) :
    δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀ ∣
      (c ^ 2 • (A * δ₀)) ^ k - (n₀ * c ^ 2) ^ k • A ^ k := by
  have h_base : c ^ 2 • (A * δ₀) - (n₀ * c ^ 2) • A =
      (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * c ^ 2 • A := by
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, eq_natCast]
    ring
  rw [← _root_.smul_pow]
  exact (Dvd.intro _ h_base.symm).trans (sub_dvd_pow_sub_pow ..)

omit [DecidableEq J] in
/-- Let `A`, `δ₀` and `s` be in the Hecke algebra, which acts on forms through `heckeAction`, and
let `c` be the common multiple of the stabiliser orders in the base data `D`. If `δ₀ y = n₀ y` for
a form `y`, then `(c² A δ₀) ^ i s y = (n₀ c²) ^ i A ^ i s y`. -/
lemma heckeAction_pow_apply {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers}
    {y : D.formsOfLevel Q.place} (hy : (heckeAction δ₀).val y = n₀ • y) (i : ℕ)
    (s : D.heckeAlgebra Q.place) :
    (heckeAction ((c ^ 2 • (A * δ₀)) ^ i * s)).val y =
      (n₀ * c ^ 2) ^ i • (heckeAction (A ^ i * s)).val y := by
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_smul_pow Q A δ₀ n₀ i
  have split : (c ^ 2 • (A * δ₀)) ^ i * s = (n₀ * c ^ 2) ^ i • (A ^ i * s) +
      v * s * (δ₀ - algebraMap _ _ n₀) := by
    rw [eq_add_of_sub_eq hv]
    simp only [Algebra.smul_def]
    ring
  have kill : (heckeAction (v * s * (δ₀ - algebraMap _ _ n₀))).1 y = 0 := by
    simp [map_mul, hy, Algebra.algebraMap_eq_smul_one]
  rw [split, map_add, map_smul, AddMemClass.coe_add, LinearMap.add_apply, kill, add_zero]
  rfl

end

omit [Nonempty n] in
/-- Assume that the auxiliary places are off the level of `D`. Let `Nm` be the sum of the action
`residueRep` of the finite group `∏ GL_n(𝔽_{w j})` and `δ = c² A δ₀`, with `A`, `δ₀` in the Hecke
algebra. If the forms `u`, `l`, `y` satisfy `Nm u = d c l` and `A δ₀ l = n₀ A y`, then
`Nm δ s u = n₀ c² d c A s y` for all `s` in the Hecke algebra. -/
lemma norm_mul_heckeAction_apply (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.formsOfLevel Q.place} {d : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g).val u =
      d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (s : D.heckeAlgebra Q.place) :
    ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
        heckeAction (c ^ 2 • (A * δ₀) * s)).val u =
      (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).val y := by
  have comm : Commute (heckeAction (c ^ 2 • (A * δ₀) * s)) (∑ g, D.residueRep Q g) :=
    .sum_right _ _ _ fun g _ ↦ commute_heckeAction_residueRep Q hQ _ g
  calc ((∑ g, D.residueRep Q g) * heckeAction (c ^ 2 • (A * δ₀) * s)).1 u
      = (heckeAction (c ^ 2 • (A * δ₀) * s)).1 (d • c • l) := by
        rw [← comm.eq, integralEnd_mul_apply, hu]
    _ = d • c • c ^ 2 • (heckeAction s).1 ((heckeAction (A * δ₀)).1 l) := by
        rw [map_nsmul, map_nsmul, smul_mul_assoc, mul_comm _ s, map_nsmul, map_mul _ s,
          AddSubmonoidClass.coe_nsmul, LinearMap.smul_apply, integralEnd_mul_apply]
    _ = d • c • c ^ 2 • n₀ • (heckeAction (A * s)).1 y := by
        rw [h_proj, LinearMap.map_smul_of_tower, mul_comm A, map_mul, integralEnd_mul_apply]
    _ = (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).1 y := by
        simp only [← cast_smul_eq_nsmul EllAdicIntegers, smul_smul]
        push_cast
        ring_nf

omit [Nonempty n] in
open Finset in
/-- A sum in which only the top term survives. Assume that the auxiliary places are off the level of
`D`, whose common multiple of stabiliser orders is `c`. Let `Nm` be the sum of `residueRep`,
`δ = c² A δ₀`, and let `Y ∅ = δ ^ i`. If `Nm u = d c l`, `A δ₀ l = n₀ A y`, `δ₀ y = n₀ y` and the
Hecke elements `coef S` kill `y` for `S ≠ J`, then `∑ S, Y Sᶜ Nm δ (coef S)` sends `u` to
`(n₀ c²) ^ (i + 1) d c A ^ (i + 1) (coef J) y`. -/
lemma sum_mul_residueRep_apply_eq_smul (h_offLevel : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.formsOfLevel Q.place}
    {d i : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)),
      D.residueRep Q g).val u = d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y) {Y : Finset J → D.integralEnd Q.place}
    (Y_empty : Y ∅ = heckeAction (c ^ 2 • (A * δ₀)) ^ i) {coef : Finset J → D.heckeAlgebra Q.place}
    (h_low : ∀ S : Finset J, S ≠ univ → (heckeAction (coef S)).val y = 0) :
    (∑ S : Finset J, Y Sᶜ *
        ((∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g) *
          heckeAction (c ^ 2 • (A * δ₀) * coef S))).val u =
      (n₀ * c ^ 2) ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).val y := by
  let δ : D.heckeAlgebra Q.place := c ^ 2 • (A * δ₀)
  let n₁ : EllAdicIntegers := n₀ * c ^ 2
  have term (S : Finset J) :
      (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))).1 u =
        n₁ • d • c • (Y Sᶜ).1 ((heckeAction (A * coef S)).1 y) := by
    rw [integralEnd_mul_apply, norm_mul_heckeAction_apply Q h_offLevel hu h_proj,
      LinearMap.map_smul_of_tower, map_nsmul, map_nsmul]
  -- `Y ∅ = δ ^ i` acts as `(n₁ A) ^ i` on `y`.
  have on_y : (Y ∅).1 ((heckeAction (A * coef univ)).1 y) =
      n₁ ^ i • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by
    rw [Y_empty, _root_.pow_succ A, mul_assoc, ← heckeAction_pow_apply Q h_lift,
      map_mul _ (δ ^ i), map_pow, integralEnd_mul_apply]
  have lower_zero (S : Finset J) (_ : S ∈ univ) (hS : S ≠ univ) :
      (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))).1 u = 0 := by
    rw [term, map_mul, integralEnd_mul_apply, h_low S hS]
    simp only [map_zero, smul_zero]
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply,
    sum_eq_single_of_mem univ (mem_univ _) lower_zero]
  calc _ = n₁ • d • c • (Y ∅).1 ((heckeAction (A * coef univ)).1 y) := by rw [term, compl_univ]
    _ = n₁ • d • c • n₁ ^ i • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by rw [on_y]
    _ = n₁ ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by
      rw [smul_comm c, smul_comm d, smul_smul, ← _root_.pow_succ']

open Finset in
/-- The top coefficient `𝒟_J` clears denominators. Assume that the places `Q.place j` are off the
level of `D`, and `N x` is the twist of `x.galRep` by a character `a` that is trivial at the tame
generators. Let `c` be the common multiple of the stabiliser orders in `D`, let `ℓ ^ ν` divide
`q - 1` at each place (part of `Q`), and let `𝔞 ⊆ 𝕋[α]` be the ideal `tiedIdeal` over the Hecke
algebra `𝕋`, generated by the `ℓ ^ ν tr[g]` and `tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]` for the
tame generators `γ j` and Frobenius elements `φ j`, where `g` runs over the Galois group and
`tr[g]` is the function `x ↦ tr (N x g)`. Let `𝒟 ∈ 𝕋[α]`, with coefficients `𝒟_S` at
`∏_{j ∈ S} α j`, satisfy `(δ₀ - n₀) 𝒟 ∈ 𝔞`, and suppose that at each `Q.place j`, with residue
field of order `q`, the Hecke polynomial of every system of base level where `A δ₀` does not vanish
is, after scaling by `1 / a(φ j)`, a chain of roots `1, q, …, q ^ (t - 1)`, with `t ≠ 0`, times a
divisor of `H j` (`HasRootChain`). Let `l` be a form of base level with `d l` integral, and let `y`
satisfy `A δ₀ l = n₀ A y`, `δ₀ y = n₀ y` and `𝒟_S y = 0` for `S ≠ J`. If `2 n! (n₀ c²) ^ i₀`
divides `ℓ ^ ν`, where `i₀ = #J + 1`, then `d c A ^ i₀ 𝒟_J y` is integral. In the application `𝒟`
is Ribet's element, `A` is the indicator function of the congruent systems (so `A ^ i₀ = A`), and
`y` is the projection of `l` to the lifts. -/
theorem smul_top_coeff_mem_ellIntegralForms (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (A δ₀ : D.heckeAlgebra Q.place)
    (n₀ : EllAdicIntegers)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      (A * δ₀).val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (Fintype.card n)! : ℕ) * (n₀ * c ^ 2) ^ (Fintype.card J + 1) ∣ ℓ ^ ν)
    {𝒟 : MvPolynomial J (D.heckeAlgebra Q.place)}
    (h𝒟 : .C (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * 𝒟 ∈ tiedIdeal Q hN H)
    {l y : D.formsOfLevel Q.place} (hl : l.val ∈ D.formsOfLevel ![]) {d : ℕ}
    (hd : d • l.val ∈ ellIntegralForms)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y)
    (h_low : ∀ S : Finset J, S ≠ univ →
      (heckeAction (𝒟.coeff (∑ j ∈ S, .single j 1))).val y = 0) :
    d • c • ((heckeAction (A ^ (Fintype.card J + 1) * 𝒟.coeff (∑ j : J, .single j 1))).val y :
      V.forms κ) ∈ ellIntegralForms := by
  -- Put `δ = c² A δ₀`, `n₁ = n₀ c²` and `i₀ = i + 1`, and let `G` be the coefficient of `∏ α j` in
  -- `𝒩 𝒟`. Modulo `ℓ ^ ν / (2 n!)`, a multiple of `n₁ ^ i₀`, we have
  -- `n₁ ^ i₀ A ^ i₀ G ≡ δ ^ i₀ G = (δ ^ i 𝒩) (δ 𝒟) ≡ ∑ Y Sᶜ Nm δ 𝒟_S`. Apply both sides to
  -- the integral form `u = Ψ (d l)`, whose norm is `d c l`, and cancel `n₁ ^ i₀`.
  set i : ℕ := Fintype.card J
  let δ : D.heckeAlgebra Q.place := c ^ 2 • (A * δ₀)
  let n₁ : EllAdicIntegers := n₀ * c ^ 2
  let coef (S : Finset J) : D.heckeAlgebra Q.place := 𝒟.coeff (∑ j ∈ S, .single j 1)
  obtain ⟨μ', hμ'⟩ := h_dvd
  have modulus : (2 * (Fintype.card n)! : ℕ) * (n₁ ^ (i + 1) * μ') = (ℓ ^ ν : ℕ) := by
    rw [← mul_assoc, cast_pow, hμ']
  obtain ⟨R, _, σ, hσ, ker⟩ : ∃ (R : Type) (_ : Ring R) (σ : D.integralEnd Q.place →+* R),
      IsReductionMod σ (ℓ ^ ν) (2 * (Fintype.card n)!) ∧ ∀ a b : D.integralEnd Q.place, σ a = σ b →
        ∃ W : D.integralEnd Q.place, a - b = (n₁ ^ (i + 1) * μ') • W :=
    exists_isReductionMod modulus (isSMulRegular_integralEnd (D := D) Q (by positivity))
  -- The family `𝒩` kills `𝔞` under `σ`, with `δ ^ i 𝒩 S ≡ Y S Nm` and `Y ∅ = δ ^ i`.
  obtain ⟨𝒩, Y, comm, -, tied, factor, Y_empty⟩ :=
    exists_deformed_norm_family Q hQ hN ha ht (A * δ₀) h_chain hσ
  rw [← map_nsmul] at factor Y_empty
  let G : D.integralEnd Q.place := ∑ S, 𝒩 Sᶜ * heckeAction (coef S)
  let G' : D.integralEnd Q.place := ∑ S, Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))
  have mul_G (s : D.heckeAlgebra Q.place) : heckeAction s * G =
      ∑ S, 𝒩 Sᶜ * heckeAction ((.C s * 𝒟).coeff (∑ j ∈ S, .single j 1)) := by
    simp only [G, coef, mul_sum, MvPolynomial.coeff_C_mul, map_mul, ← mul_assoc, (comm _ _).eq]
  have congr_ideal : σ (n₁ ^ (i + 1) • (heckeAction (A ^ (i + 1)) * G)) =
      σ (heckeAction δ ^ (i + 1) * G) := by
    obtain ⟨v, hv⟩ := sub_dvd_pow_sub_smul_pow Q A δ₀ n₀ (i + 1)
    have mem : .C (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * 𝒟 ∈ tiedIdeal Q hN H := by
      rw [hv, mul_comm _ v, map_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ h𝒟
    have kill : σ (heckeAction (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * G) = 0 := by
      rw [mul_G, tied _ mem]
    rw [map_sub, sub_mul, map_sub, sub_eq_zero, map_smul, smul_mul_assoc, map_pow _ δ] at kill
    exact kill.symm
  have congr_factor : σ (heckeAction δ ^ (i + 1) * G) = σ G' := by
    rw [mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    calc σ (heckeAction δ ^ (i + 1) * (𝒩 Sᶜ * heckeAction (coef S)))
        = σ (heckeAction δ ^ i * 𝒩 Sᶜ * heckeAction (δ * coef S)) := by
          rw [pow_succ, map_mul _ δ, mul_assoc, ← mul_assoc (heckeAction δ), (comm δ Sᶜ).eq]
          simp only [mul_assoc]
      _ = σ (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))) := by
          rw [σ.map_mul, factor, ← σ.map_mul, mul_assoc]
  obtain ⟨W, hW⟩ := ker _ _ (congr_ideal.trans congr_factor)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D.integralEnd Q.place, ∀ z : D.formsOfLevel Q.place,
    z.1 ∈ D.formsOfLevel ![] →
      ((∑ g, D.residueRep Q g) * Ψ).1 z = c • z :=
    exists_norm_apply_eq_smul Q hQ
  let u : D.formsOfLevel Q.place := Ψ.1 (d • l)
  have norm_u : (∑ g, D.residueRep Q g).1 u = d • c • l := by
    rw [← integralEnd_mul_apply, map_nsmul, hΨ l hl]
  -- Only the term for `S = J` remains.
  have top : G'.1 u = n₁ ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y :=
    sum_mul_residueRep_apply_eq_smul Q hQ norm_u h_proj h_lift Y_empty h_low
  have n₁_ne : algebraMap EllAdicIntegers ℂ (n₁ ^ (i + 1)) ≠ 0 := fun h ↦ by
    simpa [n₁, h, (Fact.out : ℓ.Prime).ne_zero] using congrArg (algebraMap EllAdicIntegers ℂ) hμ'
  have integral : d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y =
      (heckeAction (A ^ (i + 1)) * G - μ' • W).1 u := by
    refine smul_right_injective _ n₁_ne ?_
    simp only [algebraMap_smul]
    rw [← top, ← sub_sub_cancel (n₁ ^ (i + 1) • _) G', hW, mul_smul, ← smul_sub, SetLike.val_smul,
      LinearMap.smul_apply]
  change (d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y).1 ∈ ellIntegralForms
  rw [integral]
  exact (heckeAction (A ^ (i + 1)) * G - μ' • W).2 u (Ψ.2 (d • l) hd)

omit [Fintype J] [DecidableEq J] in
/-- If `f` multiplies every `β i` into the ideal `I`, it multiplies
`∏ k, (value k - β (g k)) - ∏ k, value k` into `I`: that difference lies in the ideal spanned by
the `β i`. -/
lemma C_prod_sub_prod_mul_mem {R : Type*} [CommRing R] {ι K : Type*} [Fintype K]
    {I : Ideal (MvPolynomial J R)} {f : MvPolynomial J R} {β : ι → R}
    (hI : ∀ i : ι, .C (β i) * f ∈ I) (g : K → ι) (value : K → R) :
    .C (∏ k, (value k - β (g k)) - ∏ k, value k) * f ∈ I := by
  -- The elements that `f` multiplies into `I` form an ideal modulo which every `β i` is zero.
  suffices h_mem : ∏ k, (value k - β (g k)) - ∏ k, value k ∈ (I.colon {f}).comap MvPolynomial.C by
    simpa [Submodule.mem_colon_singleton] using h_mem
  have h_zero_mod (i : ι) : Ideal.Quotient.mk ((I.colon {f}).comap MvPolynomial.C) (β i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [Submodule.mem_colon_singleton] using hI i)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp [map_prod, h_zero_mod]

omit [DecidableEq J] in
open Function Finset Selmer in
/-- A trace ideal (`IsTraceIdeal`) is a module `𝒥` of families of polynomials, one for each system,
over an algebra `S` that contains the variables `α j` and the coefficients of the characteristic
polynomials of the `N x`, such that `𝒥` contains, for all `g` in the Galois group, the families
`x ↦ ℓ ^ ν tr (N x g)` and the tied relations `tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]` for the
tame generators `γ j` and Frobenius elements `φ j`. A common Ribet element (`IsCommonRibetElement`)
for the `δ i` is an `f ∈ S` that multiplies every `δ i` into `𝒥` and has no term below `∏ α j` on
`𝓧`, where the `δ i` lie in `S` and vanish on `𝓧`; `r` is its coefficient of `∏ α j` at `π`.

Let `N x` be the twist of `x.galRep` by the character `a` (`hN`), let `m` be any fixed scalar in
`PadicAlgCl ℓ`, and suppose that every trace ideal has a common Ribet element with
`v (m r) ≤ bound`, where `v = ellVal`. Then each `δ i` is the function of some `β i` of the Hecke
algebra `𝕋`, and one polynomial `f` over `𝕋` multiplies every `β i` into `tiedIdeal`, the ideal of
`𝕋[α]` spanned by the same two kinds of traces. On `𝓧` the `δ i` and the coefficients of `f` below
`∏ α j` vanish, and the top coefficient of `f` at `π` satisfies the same bound. -/
lemma exists_heckeAlgebra_ribetElement (hN : IsGalRepTwist N a) {ι : Type}
    (δ : ι → D.Eigensystem Q.place → PadicAlgCl ℓ)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {m : PadicAlgCl ℓ}
    {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (ℓ ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl ℓ, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ (β : ι → D.heckeAlgebra Q.place) (f : MvPolynomial J (D.heckeAlgebra Q.place)),
      (∀ i : ι, (β i).val = δ i) ∧
      (∀ i : ι, .C (β i) * f ∈ tiedIdeal Q hN H) ∧
      (∀ (i : ι) (x : D.Eigensystem Q.place), x ∈ 𝓧 → δ i x = 0) ∧
      (∀ x ∈ 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.coeff d).val x = 0) ∧
      ellVal (m * (f.coeff (∑ j : J, Finsupp.single j 1)).val π) ≤ bound := by
  -- Read polynomials over the Hecke algebra as families of polynomials, one for each system.
  let ψ : MvPolynomial J (D.heckeAlgebra Q.place) →ₐ[EllAdicIntegers]
      D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ) :=
    AlgHom.pi fun x ↦
      MvPolynomial.mapAlgHom ((evalAlgHom _ _ x).comp (D.heckeAlgebra Q.place).val)
  let 𝒥 : Submodule ψ.range (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)) :=
    ⟨(tiedIdeal Q hN H).1.map ψ, by
      rintro ⟨_, s, rfl⟩ _ ⟨F, hF, rfl⟩
      exact ⟨s * F, smul_mem _ s hF, map_mul ..⟩⟩
  have h_ideal : IsTraceIdeal 𝒥 (fun (x : D.Eigensystem Q.place) (g : Gal(Ω/E)) ↦ (N x.1 g).1)
      (ℓ ^ ν : EllAdicIntegers) (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
      (fun j : J ↦ (Q.frobData j).frob) (fun j : J ↦ j) H := by
    refine ⟨fun j ↦ ?_, fun g i ↦ ?_, fun g ↦ ?_, fun g j ↦ ?_⟩
    · exact ⟨.X j, by simp [ψ, funext_iff]⟩
    · let val : D.heckeAlgebra Q.place :=
        ⟨fun x ↦ (N x.1 g).1.charpoly.coeff i, charpoly_coeff_mem_heckeAlgebra hN g i⟩
      exact ⟨.C val, by simp [ψ, val, funext_iff]⟩
    · -- The images of the two kinds of generators of `tiedIdeal`.
      exact ⟨_, subset_span ⟨g, .inl rfl⟩,
        by simp [ψ, traceElement, map_pow, Algebra.smul_def, funext_iff]⟩
    · exact ⟨_, subset_span ⟨g, .inr ⟨j, rfl⟩⟩,
        by simp [ψ, traceElement, funext_iff]⟩
  obtain ⟨_, ⟨h_mem, h_zero, ⟨_, f, rfl⟩, hf_mem, h_low, rfl⟩, h_top⟩ :=
    h_ribet ψ.range 𝒥 h_ideal
  -- Each `δ i` is the constant coefficient of an element of `ψ.range`.
  have h_each (i : ι) : ∃ β : D.heckeAlgebra Q.place, β.1 = δ i ∧ .C β * f ∈ tiedIdeal Q hN H := by
    obtain ⟨β, hβ⟩ := h_mem i
    obtain ⟨F, hF, hF_map⟩ := hf_mem i
    have hb : β.constantCoeff.1 = δ i := funext fun x ↦ by
      simpa [ψ] using congrArg MvPolynomial.constantCoeff (congrFun hβ x)
    have hF_eq : F = .C β.constantCoeff * f := by
      refine MvPolynomial.ext _ _ fun d ↦ Subtype.ext (funext fun x ↦ ?_)
      have h_at : (ψ F x).coeff d = (.C (δ i x) * ψ f x).coeff d := by
        rw [mul_comm]
        exact congrArg (·.coeff d) (congrFun hF_map x)
      simpa [ψ, MvPolynomial.coeff_map, hb] using h_at
    rw [hF_eq] at hF
    exact ⟨β.constantCoeff, hb, hF⟩
  choose β hβ hI using h_each
  exact ⟨β, f, hβ, hI, fun i x hx ↦ h_zero i ⟨x, hx⟩, fun x hx ↦ h_low ⟨x, hx⟩, h_top⟩

open Finset Selmer in
/-- Assume that the places `Q.place j` are off the level of `D`, and `N x` is the twist of
`x.galRep` by a character `a` that is trivial at the tame generators. Let `c` be the common multiple
of the stabiliser orders in `D` and `n` the index type of `V`, of cardinality also written `n`. Take
functions `δ i` on the systems, finitely many of them `δ (sel k)` and ℓ-adic integers `liftValue k`,
and put `δ₀ = ∏ k, (liftValue k - δ (sel k))` and `n₀ = ∏ k, liftValue k`. Suppose that the `N x`
have integral characteristic polynomials; that at each `Q.place j`, with residue field of order `q`,
every system `x` of base level congruent to `π` with `δ₀ x ≠ 0` has a Hecke polynomial that, after
scaling by `1 / a(φ)` with `φ` the Frobenius element at `Q.place j`, is a chain of roots
`1, q, …, q ^ (t - 1)`, with `t ≠ 0`, times a divisor of `H j` (`HasRootChain`); that
`2 n! (n₀ c²) ^ (#J + 1)` divides `ℓ ^ ν`; and that, for a fixed scalar `m`, every trace ideal of
the `N x` has a common Ribet element for the `δ i` at `π` whose coefficient `r` has
`v (m r) ≤ bound` (`v = ellVal`; both notions are described at `exists_heckeAlgebra_ribetElement`).
Then there is a function `s` on systems with `v (m s π) ≤ bound` such that, for every natural number
`d`, the form `d c s y` is integral whenever `l` and `y` are forms of base level, `d l` is integral,
`y` is supported on `𝓧` and agrees with `l` at the systems where `δ₀ ≠ 0`. -/
lemma exists_diagOp_mem_ellIntegralForms (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {ι : Type} (δ : ι → D.Eigensystem Q.place → PadicAlgCl ℓ)
    {K : Type} [Fintype K] (sel : K → ι) (liftValue : K → EllAdicIntegers)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {t : ℕ} (ht : t ≠ 0)
    (h_int : ∀ (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) (i : ℕ),
      ‖(N x σ).val.charpoly.coeff i‖ ≤ 1)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) ≠ 0 →
      IsCongruent N x ((π : D.Eigensystem Q.place) : Isotypic V κ) →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (card n)! : ℕ) * ((∏ k, liftValue k) * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν)
    {m : PadicAlgCl ℓ} {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (ℓ ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl ℓ, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ s : D.Eigensystem Q.place → PadicAlgCl ℓ, ellVal (m * s π) ≤ bound ∧
      ∀ l ∈ D.formsOfLevel ![], ∀ d : ℕ, d • l ∈ ellIntegralForms → ∀ y ∈ D.formsOfLevel ![],
        -- `y` is supported on `𝓧`
        (∀ u : D.Eigensystem Q.place → PadicAlgCl ℓ, (∀ x ∈ 𝓧, u x = 0) → diagOp u y = 0) →
        -- `y` agrees with `l` at the systems where `δ₀` is not zero
        (∀ u : D.Eigensystem Q.place → PadicAlgCl ℓ, (∀ x : D.Eigensystem Q.place,
          ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) = 0 →
          u x = 0) →
          diagOp u l = diagOp u y) →
        d • c • diagOp s y ∈ ellIntegralForms := by
  -- Apply `smul_top_coeff_mem_ellIntegralForms` with `δ₀ = ∏ k, (liftValue k - β (sel k))`, `n₀`,
  -- where `β i` in the Hecke algebra has the values `δ i`, and with the indicator function `A` of
  -- the systems congruent to `π`.
  obtain ⟨A, A_one, A_zero⟩ :=
    exists_indicator_isCongruent hN h_int ((π : D.Eigensystem Q.place) : Isotypic V κ)
  -- Ribet's element `f`, read as a polynomial over the Hecke algebra.
  obtain ⟨β, f, hβ, hI, h_zero, h_low, h_top⟩ :=
    exists_heckeAlgebra_ribetElement Q hN δ 𝓧 π H h_ribet
  let δ₀ : D.heckeAlgebra Q.place := ∏ k, (algebraMap EllAdicIntegers _ (liftValue k) - β (sel k))
  let n₀ : EllAdicIntegers := ∏ k, liftValue k
  have hδ₀_apply (x : D.Eigensystem Q.place) :
      δ₀.1 x = ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) := by
    simp [δ₀, hβ, Finset.prod_apply]
  -- `δ₀ - n₀` lies in the ideal spanned by the `β i`, which `f` multiplies into the tied ideal.
  have h_mul_mem : .C (δ₀ - algebraMap _ _ n₀) * f ∈ tiedIdeal Q hN H := by
    simpa [δ₀, n₀, map_prod] using
      C_prod_sub_prod_mul_mem hI sel fun k ↦ algebraMap EllAdicIntegers _ (liftValue k)
  refine ⟨(A ^ (Fintype.card J + 1) * f.coeff (∑ j, .single j 1) :),
    (ellVal_le_ellVal ?_).trans h_top, fun l hl d hd y hy y_supp y_eq ↦ ?_⟩
  · simp [A_one π fun g i ↦ by simp]
  lift l to D.formsOfLevel Q.place using formsOfLevel_base_le _ hl
  lift y to D.formsOfLevel Q.place using formsOfLevel_base_le _ hy
  have kill_y (s : D.heckeAlgebra Q.place) (hs : ∀ x ∈ 𝓧, s.1 x = 0) : (heckeAction s).1 y = 0 :=
    Subtype.ext (y_supp s hs)
  -- Every `δ i` vanishes on `𝓧`, so `δ₀` acts on `y` as `n₀`.
  have h_lift : (heckeAction δ₀).1 y = n₀ • y := by
    simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one] using kill_y (δ₀ - algebraMap _ _ n₀)
      fun x hx ↦ by simp [hδ₀_apply, h_zero _ x hx, n₀, map_prod]
  have h_proj : (heckeAction (A * δ₀)).1 l = n₀ • (heckeAction A).1 y :=
    calc _ = (heckeAction (A * δ₀)).1 y := Subtype.ext (y_eq _ fun x hx ↦ by simp [hδ₀_apply, hx])
      _ = n₀ • (heckeAction A).1 y := by
          rw [map_mul, integralEnd_mul_apply, h_lift, LinearMap.map_smul_of_tower]
  have h_lt_top (S : Finset J) (hS : S ≠ univ) :
      ∑ j ∈ S, Finsupp.single j 1 < ∑ j : J, Finsupp.single j 1 := by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by simpa [eq_univ_iff_forall] using hS
    exact sum_lt_sum_of_subset (subset_univ S) (mem_univ j) hj (by simp [pos_iff_ne_zero]) (by simp)
  refine smul_top_coeff_mem_ellIntegralForms Q hQ hN ha ht A δ₀ n₀ (fun j x hx h_ne ↦ ?_) h_dvd
    h_mul_mem hl hd h_proj h_lift fun S hS ↦ kill_y _ fun x hx ↦ h_low x hx _ (h_lt_top S hS)
  obtain ⟨hA_ne, hδ₀_ne⟩ := mul_ne_zero_iff.1 h_ne
  exact h_chain j x hx (by rwa [← hδ₀_apply]) (by_contra fun h_far ↦ hA_ne (A_zero x h_far))

end New.Patching.BaseLevel

end GrhPort4

-- Lib.General.Algebra.SeriesBounds
section GrhPort5

/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

/-!
## A general integral point

Each polynomial is a constant times a polynomial with nonzero reduction. As the residue field is
infinite, there is a point at which none of the reductions vanishes.
-/

section IntegralityPrinciple

open Finset IsLocalRing MvPolynomial New.Variety.IsAbsIntegrallyClosed

/-- Over an algebraically closed valued field there is an integral point at which each of finitely
many polynomials takes a value at least as large as all its coefficients. -/
lemma New.exists_val_coeff_le_val_eval {K σ : Type*} {n : ℕ} [Field K] [IsAlgClosed K]
    (v : Valuation K NNReal) (f : Fin n → MvPolynomial σ K) :
    ∃ y : σ → v.valuationSubring,
      ∀ (i : Fin n) (m : σ →₀ ℕ),
        v ((f i).coeff m) ≤ v (eval (algebraMap v.valuationSubring K ∘ y) (f i)) := by
  classical
  -- Write `f i = c i • g i` with `g i` over `V` of nonzero reduction. The residue field is
  -- algebraically closed, hence infinite, so at some `y` no reduction vanishes: each `g i` takes
  -- a unit value at `y`.
  set V : ValuationSubring K := v.valuationSubring
  have h_scale (q : MvPolynomial σ K) :
      ∃ (c : K) (g : MvPolynomial σ V), map (residue V) g ≠ 0 ∧ q = c • g.map (algebraMap V K) := by
    -- A coefficient `q.coeff k` of largest valuation divides the others, with quotients `w m`.
    obtain ⟨k, hk⟩ : ∃ k : σ →₀ ℕ, ∀ m ∈ q.support,
        V.valuation (q.coeff m) ≤ V.valuation (q.coeff k) :=
      Set.exists_upper_bound_image q.support (V.valuation ∘ q.coeff) (Set.toFinite _)
    have h_dvd : ∀ m ∈ q.support, ∃ w : V, (w : K) * q.coeff k = q.coeff m :=
      fun m hm ↦ (V.valuation_le_iff _ _).1 (hk m hm)
    choose! w hw using h_dvd
    let g : MvPolynomial σ V := monomial k 1 + ∑ d ∈ q.support.erase k, monomial d (w d)
    have h_coeff (d : σ →₀ ℕ) :
        g.coeff d = if k = d then 1 else if d ∈ q.support then w d else 0 := by
      obtain rfl | hkd := eq_or_ne k d <;> simp [g, coeff_monomial, eq_comm, *]
    refine ⟨q.coeff k, g, ne_of_apply_ne (·.coeff k) (by simp [coeff_map, h_coeff]), ?_⟩
    ext d
    rw [coeff_smul, coeff_map, h_coeff]
    split_ifs with hkd hd
    · simp [hkd]
    · simp [← hw d hd, mul_comm]
    · simpa using hd
  -- Now `f i = c i • g i`, and the reduction of each `g i` is not zero.
  choose c g hg hfg using fun i : Fin n ↦ h_scale (f i)
  have : IsAlgClosed (ResidueField V) :=
    ((of_isIntegrallyClosedIn K).of_surjective residue_surjective).isAlgClosed
  -- Over an infinite field a nonzero polynomial has a nonzero value.
  obtain ⟨y₀, hy₀⟩ :
      ∃ y₀ : σ → ResidueField V, eval y₀ (∏ i : Fin n, map (residue V) (g i)) ≠ eval y₀ 0 :=
    not_forall.1 fun h_eq ↦ prod_ne_zero_iff.2 (fun i _ ↦ hg i) (MvPolynomial.funext h_eq)
  obtain ⟨y, rfl⟩ : ∃ y : σ → V, residue V ∘ y = y₀ := residue_surjective.comp_left y₀
  have h_unit (i : Fin n) : IsUnit (eval y (g i)) := by
    rw [map_prod, map_zero, prod_ne_zero_iff] at hy₀
    rw [← residue_ne_zero_iff_isUnit]
    simpa [eval_map, ← eval₂_comp] using hy₀ i (mem_univ i)
  refine ⟨y, fun i m ↦ ?_⟩
  -- The factor `c i` is common, and the unit `eval y (g i)` divides every coefficient of `g i`.
  have h_le : v (algebraMap V K ((g i).coeff m)) ≤ v (algebraMap V K (eval y (g i))) :=
    (Valuation.integer.integers v).le_of_dvd (h_unit i).dvd
  grw [hfg i, coeff_smul, coeff_map, smul_eval, eval_map, ← eval₂_comp, smul_eq_mul, map_mul,
    map_mul, h_le]

end IntegralityPrinciple

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/

section SeriesBounds

open PowerSeries IsUltrametricDist

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `g(0) = 0`, then `(exp g)' = exp g * g'`, where `exp g` is `expSubst g`. -/
lemma derivative_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    d⁄dX (expSubst g) = expSubst g * d⁄dX g := by
  rw [expSubst, derivative_subst (.of_constantCoeff_zero' hg_zero), derivative_exp]

/-- If `g(0) = 0`, then `exp g` has constant term `1`. -/
lemma constantCoeff_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    constantCoeff (expSubst g) = 1 :=
  (constantCoeff_subst_eq hg_zero).trans constantCoeff_exp

/-- If `g(0) = 0`, then `s g(X) - g(δ X)` has constant term `0`. -/
lemma constantCoeff_smul_sub_rescale {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (s δ : ℂ_[p]) : constantCoeff (s • g - rescale δ g) = 0 := by
  simp [constantCoeff_rescale, hg_zero]

/-- The logarithmic derivative: `f (log f)' = f'` if `f(0) = 1`. -/
lemma mul_derivative_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX (logOf f) = d⁄dX f := by
  have hs : HasSubst (f - 1) := .of_constantCoeff_zero' (by simp [hf])
  have h_geom : (1 + X) * d⁄dX (log ℂ_[p]) = 1 := by
    ext (_ | n) <;> simp [derivative_log, add_mul, coeff_succ_X_mul, pow_succ, coeff_one]
  -- Substitute `X = f - 1` in `(1 + X) log' (1 + X) = 1`.
  have h_subst : f * (d⁄dX (log ℂ_[p])).subst (f - 1) = 1 := by
    simpa [← coe_substAlgHom hs, substAlgHom_X] using congrArg (substAlgHom hs) h_geom
  simp [logOf_eq, derivative_subst hs, ← mul_assoc, h_subst]

/-- If `g(0) = 0`, then `log (exp g) = g`, where `exp g` is `expSubst g`. -/
lemma logOf_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    logOf (expSubst g) = g := by
  have h_one : constantCoeff (expSubst g) = 1 := constantCoeff_expSubst hg_zero
  have h_ne : (expSubst g : ℂ_[p]⟦X⟧) ≠ 0 := fun h ↦ by simp [h] at h_one
  -- The constant terms agree, and so do the derivatives after multiplication by `exp g`.
  refine derivative.ext (mul_left_cancel₀ h_ne ?_) (by rw [constantCoeff_logOf h_one, hg_zero])
  rw [mul_derivative_logOf h_one, derivative_expSubst hg_zero]

/-- If `f(0) = 1`, then `exp (log f) = f`, where `exp` is `expSubst` and `log f` is `logOf f`. -/
lemma expSubst_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) : expSubst (logOf f) = f := by
  have h_log : constantCoeff (logOf f) = 0 := constantCoeff_logOf hf
  have h_neg : constantCoeff (-logOf f) = 0 := by simp [h_log]
  -- Both sides are inverse to `exp (-log f)`: the product with `f` has derivative zero.
  have h_mul : expSubst (-logOf f) * f = 1 := by
    refine derivative.ext ?_ (by simp [constantCoeff_expSubst h_neg, hf])
    rw [Derivation.leibniz, derivative_expSubst h_neg, map_neg, derivative_one, smul_eq_mul,
      smul_eq_mul, ← mul_derivative_logOf hf]
    ring
  have h_expSubst : expSubst (logOf f) * expSubst (-logOf f) = 1 := by
    simp [← expSubst_add _ h_log h_neg, expSubst.eq_1 0, subst_zero_eq_C_constantCoeff]
  exact left_inv_eq_right_inv h_expSubst h_mul

section Bounds

/-- Let `g` be a series in any variables and `r ≥ 0`. If the coefficients of `g` in degrees `≤ l`
have norm at most `r`, those of `g ^ j` in these degrees have norm at most `r ^ j`. -/
lemma norm_coeff_pow_le {σ : Type} {g : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r) (j : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(g ^ j).coeff m‖ ≤ r ^ j := by
  classical
  induction j generalizing m with
  | zero => by_cases hm_zero : m = 0 <;> simp [MvPowerSeries.coeff_one, hm_zero]
  | succ j ih =>
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦ ?_
    have h_deg : x.1.degree + x.2.degree ≤ l := by
      rwa [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    grw [norm_mul, ih (m := x.1) (by omega), hg x.2 (by omega)]

/-- Let `g` be a series in any variables with `g(0) = 0`, with coefficients in degrees `≤ l` of
norm at most `r`, where `r ≥ 0`, and let `f = ∑ f_j X ^ j` satisfy `‖f_j‖ r ^ j ≤ s` for all `j`.
Then the coefficients of `f(g)` in degrees `≤ l` have norm at most `s`. -/
lemma norm_coeff_subst_le {σ : Type} {g : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r s : ℝ}
    {f : ℂ_[p]⟦X⟧} (hg_zero : g.constantCoeff = 0) (hr : 0 ≤ r)
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r) (hf : ∀ j : ℕ, ‖coeff j f‖ * r ^ j ≤ s)
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(f.subst g).coeff m‖ ≤ s := by
  have hs : 0 ≤ s := le_trans (by positivity) (hf 0)
  rw [coeff_subst (.of_constantCoeff_zero hg_zero)]
  -- The norm is ultrametric, so it suffices to bound each term `f_j (g ^ j)_m`.
  refine finsum_induction (‖·‖ ≤ s) (by rwa [norm_zero])
    (fun x y hx hy ↦ (norm_add_le_max x y).trans (max_le hx hy)) fun j ↦ ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff j f‖ * ‖(g ^ j).coeff m‖ ≤ ‖coeff j f‖ * r ^ j := by
        grw [norm_coeff_pow_le hr hg j hm]
    _ ≤ s := hf j

/-- Let `g(0) = 0`. If the coefficients of `g` in degrees `≤ l` have norm at most
`p ^ (-1 / (p - 1))`, that is, valuation at least `1 / (p - 1)`, then `exp g`, written `expSubst g`,
is integral in these degrees.

A consequence of the upper bound `v(j!) ≤ j / (p - 1)` given by Legendre's formula, applied to the
terms `g ^ j / j!` of the exponential series. -/
lemma norm_coeff_expSubst_le_one {σ : Type} {g : MvPowerSeries σ ℂ_[p]}
    (hg_zero : g.constantCoeff = 0) {l : ℕ}
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(expSubst g).coeff m‖ ≤ 1 := by
  refine norm_coeff_subst_le hg_zero (by positivity) hg (fun j ↦ ?_) hm
  -- The coefficients of `g ^ j` have valuation at least `j / (p - 1) ≥ v(j!)`.
  have h_fac : ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ j ≤ ‖(j.factorial : ℂ_[p])‖ := by
    rw [← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div]
    exact rpow_le_norm_factorial
  simpa [coeff_exp, inv_mul_eq_div] using div_le_one_of_le₀ h_fac (norm_nonneg _)

end Bounds

/-- If the coefficients of the series `g` in one variable below the degree `l` have norm at most
`r`, where `r ≥ 0`, those of `g ^ j` below the degree `l` have norm at most `r ^ j`. -/
lemma norm_coeff_pow_le_of_lt {g : ℂ_[p]⟦X⟧} {l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ n < l, ‖coeff n g‖ ≤ r) (j : ℕ) {n : ℕ} (hn : n < l) : ‖coeff n (g ^ j)‖ ≤ r ^ j := by
  refine norm_coeff_pow_le (l := n) hr (fun m hm ↦ ?_) j (Finsupp.degree_single () n).le
  rw [Finsupp.unique_single m] at hm ⊢
  exact hg _ (by simpa using hm.trans_lt hn)

/-- Let `g` be a series in one variable with `g(0) = 0`, with coefficients below the degree `l`
of norm at most `r`, where `r ≥ 0`, and let `f = ∑ f_j X ^ j` satisfy `‖f_j‖ r ^ j ≤ s` for all
`j`. Then the coefficients of `f(g)` below the degree `l` have norm at most `s`. -/
lemma norm_coeff_subst_le_of_lt {f g : ℂ_[p]⟦X⟧} {l : ℕ} {r s : ℝ}
    (hg_zero : constantCoeff g = 0) (hr : 0 ≤ r) (hg : ∀ n < l, ‖coeff n g‖ ≤ r)
    (hf : ∀ j : ℕ, ‖coeff j f‖ * r ^ j ≤ s) {n : ℕ} (hn : n < l) : ‖coeff n (f.subst g)‖ ≤ s := by
  refine norm_coeff_subst_le (l := n) hg_zero hr (fun m hm ↦ ?_) hf (Finsupp.degree_single () n).le
  rw [Finsupp.unique_single m] at hm ⊢
  exact hg _ (by simpa using hm.trans_lt hn)

/-- A triangular system: let `x = X ^ 2 + ⋯` be integral below the degree `l` and `R` a polynomial.
If the coefficients of `R(x)` below the degree `l` have norm at most `s`, then so do the
coefficients `R_i` of `R` with `2 i < l`. -/
lemma norm_coeff_le_of_aeval {x : ℂ_[p]⟦X⟧} {l : ℕ} {s : ℝ} (h_dvd : X ^ 2 ∣ x)
    (h_two : coeff 2 x = 1) (hx : ∀ n < l, ‖coeff n x‖ ≤ 1) {R : Polynomial ℂ_[p]}
    (hR : ∀ n < l, ‖coeff n (R.aeval x)‖ ≤ s) {i : ℕ} (hi : 2 * i < l) : ‖R.coeff i‖ ≤ s := by
  -- Induction on `i`: in degree `2 i` only the powers `x ^ j` with `j ≤ i` contribute to `R(x)`,
  -- and `x ^ i` has the coefficient `1` there.
  obtain ⟨u, rfl⟩ := h_dvd
  have hu : constantCoeff u = 1 := by simpa [coeff_X_pow_mul'] using h_two
  have hs : HasSubst (X ^ 2 * u) := .of_constantCoeff_zero' (by simp)
  have h_pow (j n : ℕ) :
      coeff n ((X ^ 2 * u) ^ j) = if 2 * j ≤ n then coeff (n - 2 * j) (u ^ j) else 0 := by
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul']
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  have h_lead : coeff (2 * i) ((X ^ 2 * u) ^ i) = 1 := by simp [h_pow i, hu]
  have h_zero (j : ℕ) (hj : i < j) : coeff (2 * i) ((X ^ 2 * u) ^ j) = 0 := by
    rw [h_pow, ite_eq_right (by omega)]
  have h_sum : coeff (2 * i) (R.aeval (X ^ 2 * u)) =
      ∑ j ∈ Finset.range i, R.coeff j * coeff (2 * i) ((X ^ 2 * u) ^ j) + R.coeff i := by
    rw [← subst_coe hs, coeff_subst' hs,
      finsum_eq_sum_of_support_subset (s := Finset.range (i + 1)) _ fun j hj ↦ ?_,
      Finset.sum_range_succ, h_lead]
    · simp
    · by_contra h_not
      exact hj (by simp [h_zero j (by simpa using h_not)])
  have h_lower : ‖∑ j ∈ Finset.range i, R.coeff j * coeff (2 * i) ((X ^ 2 * u) ^ j)‖ ≤ s := by
    refine norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hR _ hi)) fun j hj ↦ ?_
    have hj_lt : j < i := Finset.mem_range.1 hj
    have h_int : ‖coeff (2 * i) ((X ^ 2 * u) ^ j)‖ ≤ 1 :=
      (norm_coeff_pow_le_of_lt zero_le_one hx j hi).trans_eq (one_pow j)
    grw [norm_mul, h_int, mul_one, ih j hj_lt (by omega)]
  rw [eq_sub_of_add_eq' h_sum.symm, sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le (hR _ hi) (by rwa [norm_neg]))

/-- If `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, then `c ^ j / (j + 1)!` is
integral, as `v((j + 1)!) ≤ j / (p - 1)`. -/
lemma norm_pow_le_norm_factorial_succ {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (j : ℕ) :
    ‖c‖ ^ j ≤ ‖((j + 1).factorial : ℂ_[p])‖ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h_val : (p - 1) * padicValNat p (j + 1).factorial ≤ j :=
    by simpa only [Nat.padicValNat_def] using
      Nat.le_of_lt_succ (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p j.succ_ne_zero)
  have h_real : (padicValNat p (j + 1).factorial : ℝ) ≤ j / (p - 1) := by
    rw [le_div_iff₀' (sub_pos.2 hp), ← Nat.cast_pred (Fact.out : p.Prime).pos]
    exact_mod_cast h_val
  calc ‖c‖ ^ j ≤ (p : ℝ) ^ (-(j / (p - 1)) : ℝ) := by
        grw [hc, ← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div]
    _ ≤ (p : ℝ) ^ (-(padicValNat p (j + 1).factorial : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg h_real)
    _ = ‖((j + 1).factorial : ℂ_[p])‖ := by
      simp [norm_natCast_eq_inv_pow_padicValNat (j + 1).factorial_ne_zero, Real.rpow_neg]

/-- If `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, then `c ^ j / (j + 1)` is
integral. -/
lemma norm_pow_le_norm_succ {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (j : ℕ) :
    ‖c‖ ^ j ≤ ‖((j + 1 : ℕ) : ℂ_[p])‖ := by
  grw [norm_pow_le_norm_factorial_succ hc j, Nat.factorial_succ, Nat.cast_mul, norm_mul,
    norm_natCast_le_one ℂ_[p] j.factorial, mul_one]

/-- Let `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `c` divides
the coefficients of `g` below the degree `l`, that is, they have norm at most `‖c‖`, then it also
divides those of `exp g - 1`, where `exp g` is `expSubst g`. -/
lemma norm_coeff_expSubst_sub_one_le {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) {l : ℕ} (hg : ∀ n < l, ‖coeff n g‖ ≤ ‖c‖)
    {n : ℕ} (hn : n < l) : ‖coeff n (expSubst g - 1)‖ ≤ ‖c‖ := by
  have hs : HasSubst g := .of_constantCoeff_zero' hg_zero
  have h_subst : expSubst g - 1 = (exp ℂ_[p] - 1).subst g := by
    rw [subst_sub hs, ← coe_substAlgHom hs, map_one, coe_substAlgHom]
  rw [h_subst]
  refine norm_coeff_subst_le_of_lt hg_zero (norm_nonneg c) hg ?_ hn
  rintro (_ | j)
  · simp
  calc ‖coeff (j + 1) (exp ℂ_[p] - 1)‖ * ‖c‖ ^ (j + 1)
      = ‖c‖ ^ j / ‖((j + 1).factorial : ℂ_[p])‖ * ‖c‖ := by
        simp [coeff_one, coeff_exp, pow_succ, div_eq_inv_mul, mul_assoc]
    _ ≤ ‖c‖ := mul_le_of_le_one_left (norm_nonneg c)
      (div_le_one_of_le₀ (norm_pow_le_norm_factorial_succ hc j) (norm_nonneg _))

/-- If `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, the series `log (1 + c X) / c`
is integral: it lies in the range of `seriesToCp`, the inclusion of the integral series. -/
lemma inv_smul_rescale_log_mem {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) :
    c⁻¹ • rescale c (log ℂ_[p]) ∈ seriesToCp.range := by
  rw [mem_range_seriesToCp]
  rintro (_ | j)
  · simp
  calc ‖coeff (j + 1) (c⁻¹ • rescale c (log ℂ_[p]))‖
      = ‖c‖⁻¹ * ‖c‖ * (‖c‖ ^ j / ‖((j + 1 : ℕ) : ℂ_[p])‖) := by
        simp [coeff_rescale, coeff_log, pow_succ, div_eq_mul_inv, mul_assoc, mul_left_comm]
    _ ≤ ‖c‖ ^ j / ‖((j + 1 : ℕ) : ℂ_[p])‖ :=
        mul_le_of_le_one_left (by positivity) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg c))
    _ ≤ 1 := div_le_one_of_le₀ (norm_pow_le_norm_succ hc j) (norm_nonneg _)

/-- For `m` prime to `p` the series `1 + X` has an `m`-th root with constant term `1` and integral
coefficients (it lies in the range of `seriesToCp`): the binomial series with exponent `1 / m`, as
its coefficients lie in `ℤ_p`. -/
lemma exists_pow_eq_one_add_X {m : ℕ} (hm : p.Coprime m) :
    ∃ b : ℂ_[p]⟦X⟧, b ∈ seriesToCp.range ∧ constantCoeff b = 1 ∧ b ^ m = 1 + X := by
  -- The exponent `r = 1 / m` lies in `ℤ_p`.
  obtain ⟨r, hr⟩ : ∃ r : ℤ_[p], m * r = 1 :=
    (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hm)).exists_right_inv
  let φ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have h_pow (k : ℕ) : binomialSeries ℤ_[p] r ^ k = binomialSeries ℤ_[p] (k * r) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_one_mul, binomialSeries_add]
  have h_norm (x : ℤ_[p]) : ‖φ x‖ ≤ 1 :=
    (norm_algebraMap' ℂ_[p] (x : ℚ_[p])).trans_le x.norm_le_one
  refine ⟨(binomialSeries ℤ_[p] r).map φ, mem_range_seriesToCp.2 fun n ↦ h_norm _, ?_, ?_⟩
  · simp [← coeff_zero_eq_constantCoeff_apply]
  · simpa [← map_pow, h_pow, hr] using congrArg (map φ) (binomialSeries_nat (A := ℤ_[p]) 1)

/-- Two series with constant term `1` and the same `m`-th power, `m ≠ 0`, are equal. -/
lemma eq_of_pow_eq_pow_of_constantCoeff_eq_one {f g : ℂ_[p]⟦X⟧} {m : ℕ} (hm : m ≠ 0)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h_pow : f ^ m = g ^ m) : f = g := by
  set S : ℂ_[p]⟦X⟧ := ∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i) with hS
  have h_geom : S * (f - g) = 0 := by rw [hS, (Commute.all f g).geom_sum₂_mul, h_pow, sub_self]
  have h_const : constantCoeff S = m := by simp [hS, hf, hg]
  have h_sum_ne : S ≠ 0 := fun h ↦ hm (by simpa [h, eq_comm] using h_const)
  simpa [h_sum_ne, sub_eq_zero] using h_geom

namespace IsSeriesGenerator

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), let `f` be a series with integral coefficients (an element of the range of
`seriesToCp`) and `h ∈ B` without constant term. Then `f(h) ∈ B`. -/
lemma subst_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧} (hB : IsSeriesGenerator B T)
    {f h : ℂ_[p]⟦X⟧} (hf : f ∈ seriesToCp.range) (hh : h ∈ B) (hh_zero : constantCoeff h = 0) :
    f.subst h ∈ B := by
  -- With `Z` inverse to `T`, a series lies in `B` if and only if its value at `Z` is integral.
  obtain ⟨Z, hZ_zero, -, -, h_mem⟩ : ∃ Z : ℂ_[p]⟦X⟧, constantCoeff Z = 0 ∧ T.subst Z = X ∧
      Z.subst T = X ∧ ∀ {u : ℂ_[p]⟦X⟧}, u ∈ B ↔ u.subst Z ∈ seriesToCp.range :=
    hB.exists_subst_inverse
  have hZh_zero : constantCoeff (h.subst Z) = 0 := (constantCoeff_subst_eq hZ_zero).trans hh_zero
  have hZh_int (k : ℕ) : ‖coeff k (h.subst Z)‖ ≤ 1 := mem_range_seriesToCp.1 (h_mem.1 hh) k
  have hf_int (j : ℕ) : ‖coeff j f‖ * 1 ^ j ≤ 1 := by simpa using mem_range_seriesToCp.1 hf j
  rw [h_mem, subst_comp_subst_apply (.of_constantCoeff_zero' hh_zero)
    (.of_constantCoeff_zero' hZ_zero), mem_range_seriesToCp]
  exact fun n ↦ norm_coeff_subst_le_of_lt hZh_zero zero_le_one (fun k _ ↦ hZh_int k) hf_int
    n.lt_succ_self

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`), `c ≠ 0`, `v(c) ≥ 1 / (p - 1)`, that is,
`‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `exp (c g) = 1 + c H` with `H ∈ B`, where `exp` is
`expSubst`, then `g ∈ B`. -/
lemma mem_of_expSubst_smul_eq {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {c : ℂ_[p]} (hc_ne : c ≠ 0)
    (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {g H : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (hH : H ∈ B) (h_exp : expSubst (c • g) = 1 + c • H) : g ∈ B := by
  -- Taking logarithms gives `g = (log (1 + c X) / c)(H)`, an integral series in `H`.
  have hcg : constantCoeff (c • g) = 0 := by simp [hg_zero]
  have hH_zero : constantCoeff H = 0 := by simpa [h_exp, hc_ne] using constantCoeff_expSubst hcg
  have hs : HasSubst H := .of_constantCoeff_zero' hH_zero
  have h_log : (c⁻¹ • rescale c (log ℂ_[p])).subst H = g :=
    calc _ = c⁻¹ • logOf (1 + c • H) := by
          rw [subst_smul hs, subst_rescale_eq_subst_smul _ hs, logOf_eq, add_sub_cancel_left]
      _ = g := by rw [← h_exp, logOf_expSubst hcg, inv_smul_smul₀ hc_ne]
  rw [← h_log]
  exact hB.subst_mem (inv_smul_rescale_log_mem hc) hH hH_zero

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), `m` prime to `p` and `g(0) = 0`. If `(exp g) ^ m ∈ B`, where `exp g` is
`expSubst g`, then `exp g ∈ B`. -/
lemma expSubst_mem_of_pow_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {m : ℕ} (hm : p.Coprime m) {g : ℂ_[p]⟦X⟧}
    (hg_zero : constantCoeff g = 0) (h_pow : expSubst g ^ m ∈ B) : expSubst g ∈ B := by
  -- If `b(0) = 1` and `b ^ m = 1 + X`, then `exp g` is `b` at `(exp g) ^ m - 1`.
  obtain ⟨b, hb_mem, hb_one, hb_pow⟩ := exists_pow_eq_one_add_X hm
  have hm_ne : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  set u : ℂ_[p]⟦X⟧ := expSubst g ^ m - 1 with hu
  have hu_zero : constantCoeff u = 0 := by simp [hu, constantCoeff_expSubst hg_zero]
  have hs : HasSubst u := .of_constantCoeff_zero' hu_zero
  have h_root : b.subst u = expSubst g := by
    refine eq_of_pow_eq_pow_of_constantCoeff_eq_one hm_ne
      ((constantCoeff_subst_eq hu_zero).trans hb_one)
      (constantCoeff_expSubst hg_zero) ?_
    rw [← subst_pow hs, hb_pow, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X, hu]
    ring
  rw [← h_root]
  exact hB.subst_mem hb_mem (sub_mem h_pow (one_mem B)) hu_zero

end IsSeriesGenerator

end New

end SeriesBounds

end GrhPort5

-- Lib.GaloisRep.BaseChange.ShintaniLift
section GrhPort6

/-!
# Base change at an inert place carries a label to its Shintani lift

Base change along a step `E'/E` (`New.IsStep E' μ`, which among other things makes `[E' : E]` prime)
at a place `w` of `E` that is split over `E⁺` and inert in `E'`: the local matching comes from
Shintani lifting for `GL n` over the residue fields.

* `New.inflateConj`: the conjugate of a function on `GL n` of the residue field, pulled back along
  reduction to `GL n 𝒪_w` and extended by zero to `GL n` of the completion.
* `New.exists_representation_heckeFun_inflateConj`: on forms of principal level at `w`, its Hecke
  operator is the action of a group algebra element of the finite group.
* `New.isLocalMatching_shintani`: inflated `Ξ` and, for some `φ`, inflated `g ↦ S ⟨g, φ⟩` are
  matching local data, where `S` is a class function on the semidirect product that descends to `Ξ`.
* `New.exists_baseChange_hasLabel`: a form with label `Ξ` at `w` has a weak base change with the
  lift `Ξ'` as label at the place `u` above `w`.

`New.localCongruence n w 0` is the kernel of reduction of `GL n 𝒪_w`; `New.HasLabel f hw χ` says
that this kernel fixes `f` and that `∑ conj (χ x) x` does not kill `f`.

Notions from other files:
* `New.Lift`: F lifts to F' over Z if, for every m, one Z-combination of characters of GL_m(k') ⋊
  Gal(k'/k) descends to both F (over k) and F' (over k').
* `New.IsLocalMatching`: Retracts G, G' of the adelic groups above a finite set of places,
  compatible levels, and bi-invariant functions that form matching pairs at a level where σ-cocycles
  split.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

namespace New

open NumberField Representation Function ComplexConjugate FiniteField Module
  SemidirectProduct algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

open scoped Classical in
/-- The inflation of `χ`, conjugated: the function on `GL n (LocField w)` that sends `g` in
`GL n 𝒪_w` (`intGL n Valued.v.integer`) to `conj (χ (reduceGL g))`, the complex conjugate of `χ`
at the reduction of `g` modulo `w`, and is `0` outside `GL n 𝒪_w`. -/
noncomputable def inflateConj (χ : GL n (ResField w) → ℂ) (g : GL n (LocField w)) : ℂ :=
  if h : g ∈ intGL n Valued.v.integer then conj (χ (reduceGL ⟨g, h⟩)) else 0

/-- Let `K` be the forms of weight `κ` in `stdSpace E n` that are fixed by the kernel of reduction
at the split place `w`. On `K ⊓ W`, for each subrepresentation `W`, the finite group
`GL n (ResField w)` acts by some `ρ` such that the following holds for every `χ` and `v`, with `x`
the action of `∑ conj (χ g) g` on `v`. (a) The Hecke operator of `inflateConj χ` (which is
`conj (χ (g mod w))` on `GL n 𝒪_w` and `0` elsewhere) sends `v` to `x`. (b) `v` has label `χ`
(`New.HasLabel`: `v` is fixed by the reduction kernel and `∑ conj (χ g)` times the translates of `v`
by lifts of `g` is nonzero) exactly when `x ≠ 0`. -/
lemma exists_representation_heckeFun_inflateConj (hw : w.IsSplit) {κ : Weight E} :
    let π := ((stdSpace E n).formTranslation κ).comp (ofSplitPlace hw)
    let K := levelSpace π (localCongruence n w 0)
    ∀ W : Subrepresentation π, ∃ ρ : Representation ℂ (GL n (ResField w)) ↥(K ⊓ W.toSubmodule),
      ∀ (χ : GL n (ResField w) → ℂ) (v : ↥(K ⊓ W.toSubmodule)),
      let x := ρ.asAlgebraHom (groupAlgElem fun g : GL n (ResField w) ↦ conj (χ g)) v
      -- (a)
      heckeFun π (localCongruence n w 0) (inflateConj χ) v = x ∧
      -- (b)
      (HasLabel v.val.val hw χ ↔ x ≠ 0) := by
  classical
  -- `GL n 𝒪_w` acts on `K ⊓ W` and the kernel of reduction acts trivially, so the action descends
  -- to `ρ`. Both claims unfold to sums over lifts of the elements of `GL n (ResField w)`.
  intro π K W
  let π₀ : Representation ℂ (intGL n Valued.v.integer) _ :=
    π.comp (intGL n Valued.v.integer).subtype
  have hK : K = invariants (π₀.comp reduceGL.ker.subtype) := by
    aesop (add simp mem_localCongruence_zero)
  have h_stable (k : intGL n Valued.v.integer) : K ⊓ W.1 ≤ (K ⊓ W.1).comap (π₀ k) :=
    fun v ⟨hv_K, hv_W⟩ ↦ ⟨hK.ge (le_comap_invariants _ _ k (hK.le hv_K)), W.2 _ hv_W⟩
  let π₁ : intGL n Valued.v.integer →* (↥(K ⊓ W.1) →ₗ[ℂ] ↥(K ⊓ W.1))ˣ :=
    (subrepresentation π₀ _ h_stable).asGroupHom
  -- the kernel of reduction acts trivially on `K`
  have h_ker : reduceGL.ker ≤ π₁.ker := fun k hk ↦ by
    ext v : 3
    exact hK.le v.2.1 ⟨k, hk⟩
  let ρ : Representation ℂ (GL n (ResField w)) ↥(K ⊓ W.1) :=
    (Units.coeHom _).comp (reduceGL.liftOfSurjective reduceGL_surjective ⟨π₁, h_ker⟩)
  let lift : GL n (ResField w) → GL n (LocField w) := Subtype.val ∘ surjInv reduceGL_surjective
  refine ⟨ρ, fun χ v ↦ ?_⟩
  obtain ⟨hv_K, -⟩ := Submodule.mem_inf.mp v.prop
  have h_sum : (ρ.asAlgebraHom (groupAlgElem fun g ↦ conj (χ g)) v).1 =
      ∑ x, conj (χ x) • π (lift x) v := by
    simp [asAlgebraHom_eq_sum, Subtype.ext_iff]
    -- `ρ x v` is `π (lift x) v` by the definition of `ρ`
    rfl
  -- the kernel of reduction fixes `v`, so the first half of `HasLabel` holds
  have h_fixed : ∀ k : intGL n Valued.v.integer, reduceGL k = 1 →
      rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ) (ofSplitPlace hw k.val) v.val.val = v.val.val :=
    fun k hk ↦ congrArg Subtype.val (hK.le hv_K ⟨k, hk⟩)
  refine ⟨?_, (and_iff_right h_fixed).trans ?_⟩
  · -- The cosets of the lifts modulo `localCongruence n w 0` are distinct and cover `GL n 𝒪_w`,
    -- off which `inflateConj χ` is zero.
    have h_right : ∀ (g : GL n (LocField w)) (k : localCongruence n w 0),
        inflateConj χ (g * k) = inflateConj χ g := by
      simp +contextual [inflateConj, mem_localCongruence_zero, mul_mem_cancel_right,
        ← MulMemClass.mk_mul_mk]
    have h_inj : Set.InjOn (fun x ↦ (lift x : GL n (LocField w) ⧸ localCongruence n w 0))
        (SetLike.coe (⊤ : Finset (GL n (ResField w)))) := by
      simp +contextual [lift, surjInv_eq, Set.InjOn, inv_mul_eq_one, QuotientGroup.eq,
        ← InvMemClass.coe_inv, -Subgroup.coe_inv, mem_localCongruence_zero, ← MulMemClass.mk_mul_mk,
        mul_mem_cancel_left]
    have h_cover : ∀ g : GL n (LocField w), inflateConj χ g ≠ 0 →
        ∃ x ∈ (⊤ : Finset (GL n (ResField w))),
          (lift x : GL n (LocField w) ⧸ localCongruence n w 0) = g := by
      simp +contextual [lift, surjInv_eq, inv_mul_eq_one, QuotientGroup.eq,
        ← InvMemClass.coe_inv, -Subgroup.coe_inv, mem_localCongruence_zero, ← MulMemClass.mk_mul_mk,
        mul_mem_cancel_left, inflateConj]
    obtain ⟨-, h_eq⟩ := heckeFun_eq_sum (r := lift) (s := ⊤) h_right hv_K h_inj h_cover
    simp [h_eq, lift, surjInv_eq, h_sum, inflateConj]
  · simp [Subtype.ext_iff, h_sum, finsum_eq_sum_of_fintype]
    -- `π (lift x)` is right translation by `ofSplitPlace hw (lift x)` (definition of
    -- `formTranslation`)
    rfl

/-- Reduction commutes with the map of completions induced by `ι`, if `ψ` is the map of residue
fields that `ι` induces on global integers. -/
lemma reduceGL_map_locMap [CMType E'] {u : FinPlace E'} {ι : E →+* E'} (he : u.comap ι = w)
    (ψ : ResField w →+* ResField u)
    (hψ : ∀ x : 𝓞 E, ψ (algebraMap (𝓞 E) (ResField w) x) = ↑(RingOfIntegers.mapRingHom ι x : 𝓞 E'))
    (g : GL n (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w))
    (hg : (Matrix.GeneralLinearGroup.map (locMap ι he)) g ∈ intGL n Valued.v.integer) :
    reduceGL ⟨Matrix.GeneralLinearGroup.map (n := n) (locMap ι he) g, hg⟩ =
      (reduceGL ⟨g, (map_locMap_mem_intGL_iff he).mp hg⟩).map ψ := by
  -- Take a global integer `x` congruent to the entry `g i j` at `w`. Both sides are the class of
  -- the image of `x` at `u`, since `locMap` pulls the valuation at `u` back to one equivalent to
  -- the valuation at `w`.
  ext i j
  obtain ⟨x, hx⟩ := algebraMap_ResField_surjective w
    (reduceGL ⟨g, (map_locMap_mem_intGL_iff he).1 hg⟩ i j)
  have h_ψx : ψ (reduceGL ⟨g, (map_locMap_mem_intGL_iff he).1 hg⟩ i j) =
      ↑(RingOfIntegers.mapRingHom ι x : 𝓞 E') := (congrArg ψ hx).symm.trans (hψ x)
  refine (h_ψx.trans ?_).symm
  erw [residue_eq_iff_valuation_sub_lt_one] at hx ⊢
  simpa using! ((isEquiv_comap_locMap ι he).lt_one_iff_lt_one (x := (x : E) - _)).2 hx

variable [Algebra E E'] [CMTypeOver E E'] {u : FinPlace E'}
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep E' μ]
  (hw : star w ≠ w) (hu : star u ≠ u)
  (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = w ↔ u' = u)
  (hμ_trivial : ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) [Algebra (ResField w) (ResField u)]
  (h_residue : ∀ x : 𝓞 E, ((x : ResField w) : ResField u) = (x : 𝓞 E'))
  (h_degree : finrank (ResField w) (ResField u) = finrank E E') {Ξ : Hall (ResField w)}

include h_unique hμ_trivial h_residue h_degree

omit h_unique hμ_trivial h_residue h_degree in
/-- The Galois action on `GL n` of the residue field applies the automorphism to the entries. -/
private lemma galActionGL_apply {k k' : Type} [Field k] [Field k'] [Algebra k k'] [Finite k]
    [Finite k'] (φ : Gal(k'/k)) (x : GL n k') :
    galActionGL k k' n φ x = Matrix.GeneralLinearGroup.map (φ : k' →+* k') x :=
  rfl

omit h_unique hμ_trivial h_residue h_degree in
/-- Let `σ` in `Gal(E'/E)` fix the finite place `u` of `E'` and induce `φ` on the residue field of
`u`, where `φ` is an automorphism over the residue field of the place `w` of `E`. Let `a` be an
element of the finite adelic unitary group over `E'` whose component at `u` lies in `GL n 𝒪_u`.
Then the twisted norm `N = a · σ(a) ⋯ σ^{m-1}(a)` also has its component at `u` in `GL n 𝒪_u`, and
in `GL n (ResField u) ⋊ Gal(ResField u/ResField w)` the `m`-th power of (reduction of `a`, `φ`) is
(reduction of `N`, `φ ^ m`). -/
lemma exists_mk_reduceGL_pow_eq_mk_reduceGL_twistedNorm {σ : Gal(E'/E)} (hσ_u : u.comap σ = u)
    {φ : Gal(ResField u/ResField w)}
    (hσ : ∀ x : 𝓞 E', φ (algebraMap (𝓞 E') (ResField u) x) = algebraMap (𝓞 E') (ResField u) (σ • x))
    (a : Gf E' n) (ha : a.atPlace u ∈ intGL n Valued.v.integer) (m : ℕ) :
    ∃ h_norm : (twistedNorm (galoisGf σ) m a).atPlace u ∈ intGL n Valued.v.integer,
      (⟨reduceGL ⟨a.atPlace u, ha⟩, φ⟩ : GalSemidirect (ResField w) (ResField u) n) ^ m =
        ⟨reduceGL ⟨(twistedNorm (galoisGf σ) m a).atPlace u, h_norm⟩, φ ^ m⟩ := by
  -- The norm of length `m + 1` is `a · σ(N)`, with `N` the norm of length `m`. Reduction at `u`
  -- turns `σ` into `φ`, and `⟨x, φ⟩ * ⟨y, φ ^ m⟩ = ⟨x * φ y, φ ^ (m + 1)⟩`.
  induction m with
  | zero =>
    have h_one : (twistedNorm (galoisGf σ) 0 a).atPlace u = 1 := by simp [twistedNorm]
    have h_int : (twistedNorm (galoisGf σ) 0 a).atPlace u ∈ intGL n Valued.v.integer := by
      rw [h_one]
      exact one_mem _
    have h_reduce : reduceGL ⟨(twistedNorm (galoisGf σ) 0 a).atPlace u, h_int⟩ = 1 :=
      (congrArg reduceGL (Subtype.ext h_one)).trans (map_one reduceGL)
    refine ⟨h_int, ?_⟩
    rw [pow_zero, pow_zero, h_reduce]
    rfl
  | succ m ih =>
    obtain ⟨hN_int, h_pow⟩ := ih
    set N : GL n (LocField u) := (twistedNorm (galoisGf σ) m a).atPlace u
    let σN : GL n (LocField u) := Matrix.GeneralLinearGroup.map (locMap σ hσ_u) N
    have hσN_int : σN ∈ intGL n Valued.v.integer := (map_locMap_mem_intGL_iff hσ_u).2 hN_int
    have hσN_reduce : reduceGL ⟨σN, hσN_int⟩ = (reduceGL ⟨N, hN_int⟩).map φ :=
      reduceGL_map_locMap hσ_u φ hσ N hσN_int
    have h_succ : (twistedNorm (galoisGf σ) (m + 1) a).atPlace u = a.atPlace u * σN := by
      rw [twistedNorm_succ', map_mul, atPlace_galoisGf (h := hσ_u)]
    have h_int : (twistedNorm (galoisGf σ) (m + 1) a).atPlace u ∈ intGL n Valued.v.integer := by
      rw [h_succ]
      exact mul_mem ha hσN_int
    have h_reduce : reduceGL ⟨(twistedNorm (galoisGf σ) (m + 1) a).atPlace u, h_int⟩ =
        reduceGL ⟨a.atPlace u, ha⟩ * (reduceGL ⟨N, hN_int⟩).map φ := by
      rw [← hσN_reduce, ← map_mul]
      exact congrArg reduceGL (Subtype.ext h_succ)
    refine ⟨h_int, ?_⟩
    rw [pow_succ', h_pow, h_reduce, pow_succ', SemidirectProduct.mul_def, galActionGL_apply]

omit hμ_trivial h_residue h_degree in
include hμ in
/-- Let `u` be the only place of `E'` above `w`, and let `φ`, the Frobenius of the residue
extension at `u`, be nontrivial. Then some `σ ≠ 1` in `Gal(E'/E)` fixes `u`, lies outside the
inertia group of `u`, and induces `φ` on the residue field of `u`. -/
private lemma exists_ne_one_and_frobeniusAlgEquivOfAlgebraic_apply_eq
    {φ : Gal(ResField u/ResField w)}
    (hφ : φ = frobeniusAlgEquivOfAlgebraic (ResField w) (ResField u)) (hφ_ne : φ ≠ 1) :
    ∃ σ : Gal(E'/E), σ ≠ 1 ∧ u.comap σ = u ∧ σ ∉ Ideal.inertia Gal(E'/E) u.asIdeal ∧
      ∀ x : 𝓞 E', φ (algebraMap (𝓞 E') (ResField u) x) =
        algebraMap (𝓞 E') (ResField u) (σ • x) := by
  obtain rfl : FinPlace.below E u = w := (h_unique u).2 rfl
  obtain ⟨σ, h_frob⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) Gal(E'/E) u.1
  have hσ (x : 𝓞 E') : φ (algebraMap _ _ x) = algebraMap _ _ (σ • x) := by
    rw [hφ, eq_comm]
    have hq : (FinPlace.below E u).q = Nat.card (𝓞 E ⧸ Ideal.under (𝓞 E) u.asIdeal) := by
      rw [FinPlace.q, Ideal.absNorm_eq_natCard]; rfl
    simpa [card_ResField, ← Nat.card_eq_fintype_card, ← algebraMap_ResField_eq_zero,
      sub_eq_zero, hq] using! h_frob x
  -- `φ ≠ 1`, so `σ` moves some residue class
  have h_moves : ∃ x : 𝓞 E', algebraMap _ (ResField u) (σ • x) ≠ algebraMap _ _ x := by
    simpa [hσ, AlgEquiv.ext_iff, (algebraMap_ResField_surjective u).forall] using hφ_ne
  have hσ_ne : σ ≠ 1 := by
    rintro rfl
    simp at h_moves
  have h_inertia : σ ∉ Ideal.inertia Gal(E'/E) u.asIdeal := by
    simpa [sub_eq_zero, ← algebraMap_ResField_eq_zero]
  exact ⟨σ, hσ_ne, (h_unique _).1 (below_comap σ u), h_inertia, hσ⟩

/-- Let `E'/E` be a step with `μ` (`New.IsStep`) and let `w` be split with `μ` trivial on its
ideles. Let `u` be the only place above `w`, split, with residue field of degree `[E' : E]` over
that of `w`, and let `Ξ` be a function on similarity classes of matrices over `ResField w`
(`New.Hall`). If `S` on `GalSemidirect (ResField w) (ResField u) n` is a class function that
descends to `Ξ` (so `S ⟨a, φ⟩ = Ξ.evalGL b` when `φ ≠ 1` and `⟨a, φ⟩ ^ orderOf φ` is `inl` of `b`
mapped to `ResField u`), then for some `φ` in the residue Galois group the inflations of the complex
conjugates of `Ξ` and of `S ⟨·, φ⟩` are matching local data (`New.IsLocalMatching`) above `{w}`.
Here `GL n` at `w` and at `u` is embedded by `New.ofSplitPlace`, at level `≡ 1` mod the maximal
ideal. -/
lemma isLocalMatching_shintani {S : GalSemidirect (ResField w) (ResField u) n → ℂ}
    (hS : IsClassFunction S) (h_lf : DescendsTo S Ξ) :
    ∃ φ : Gal(ResField u/ResField w),
      IsLocalMatching μ {w} (ofSplitPlace hw) (ofSplitPlace hu) (localCongruence n w 0)
        (localCongruence n u 0) {()} (fun _ ↦ inflateConj Ξ.evalGL)
        fun _ ↦ inflateConj fun g : GL n (ResField u) ↦ S ⟨g, φ⟩ := by
  classical
  -- Take for `φ` the Frobenius of the residue extension and for `σ` a Frobenius at `u` lifting
  -- it. Reduction carries twisted conjugation and twisted norms to conjugation and powers in the
  -- coset of `φ`, where `S` is a class function that lifts `Ξ`.
  obtain rfl : FinPlace.below E u = w := (h_unique u).2 rfl
  let φ := frobeniusAlgEquivOfAlgebraic (ResField (u.below E)) (ResField u)
  have h_order : orderOf φ = finrank E E' :=
    (orderOf_frobeniusAlgEquivOfAlgebraic _ _).trans h_degree
  have hφ_ne : φ ≠ 1 := by simpa [← h_order] using hμ.out.ne_one
  obtain ⟨σ, hσ_ne, hσ_u, h_inertia, hσ⟩ :=
    exists_ne_one_and_frobeniusAlgEquivOfAlgebraic_apply_eq h_unique (φ := φ) rfl hφ_ne
  obtain ⟨h_retr, h_retr', h_level⟩ := isLocalRetraction_ofSplitPlace n h_unique hu hw
  -- The place is unramified, so the level `m` of `exists_isBaseChangeLevel` is the maximal level
  -- `K` at `u`. Hence cocycles split at `K` (`h_coh`), and the indicator functions of `K` form a
  -- matching pair (`h_pair`).
  let K : Subgroup (Gf E' n) := (intGL n Valued.v.integer).comap (Gf.atPlace u)
  have h_unram : IsStepUnramifiedAt E' μ (u.below E) := fun u' hu' ↦ by
    obtain rfl : u' = u := (h_unique u').1 hu'
    exact ⟨⟨σ, h_inertia⟩, fun x hx ↦ by simp [hμ_trivial]⟩
  obtain ⟨m, hm⟩ := exists_isBaseChangeLevel (n := n) hσ_ne isOpen_stdLevel
  have hK : K = localLevel n (placesAbove E' {u.below E}) m := by
    refine h_level.symm.trans (Subgroup.ext fun g ↦ forall₂_congr fun u' hu' ↦ ?_)
    rw [hm.eq_localIntGL _ h_unram (by simp) u' hu']
  obtain ⟨-, -, h_coh, -, h_pair⟩ := hm.isMatchingLevel {u.below E}
  rw [← hK] at h_coh h_pair
  refine ⟨φ, σ, hσ_ne, Gf.atPlace _, Gf.atPlace u,
    ⟨fun _ ↦ ?_, h_retr, h_retr', Set.finite_singleton _, ?_⟩, ?_,
    isOpen_localCongruence.preimage_of_continuous, K, ⟨fun _ hk ↦ hk.1, h_level.ge⟩, h_coh,
    fun _ _ ↦ ⟨fun (k : Gf E' n) hk (δ : Gf E' n) ↦ ?_, fun P hP hPσ ↦ ?_⟩⟩
  · -- Inflated functions are bi-invariant under the principal level, with compact support.
    constructor <;>
      exact ⟨(finite_quotient_image_of_isCompact isOpen_localCongruence
        (isCompact_localIntGL _)).subset
        fun q _ ↦ ⟨_, by aesop (add simp inflateConj), q.out_eq⟩,
        by simp +contextual [mem_localCongruence_zero, inflateConj,
          mul_mem_cancel_right, ← MulMemClass.mk_mul_mk, mul_mem_cancel_left]⟩
  · -- The principal level at `u` is stable under `σ`,
    simp +contextual [hσ_u, reduceGL_map_locMap hσ_u φ hσ, EmbeddingLike.map_eq_one_iff, eq_ite_iff,
      Matrix.GeneralLinearGroup.ext_iff, Matrix.one_apply, atPlace_galoisGf,
      mem_localCongruence_zero, map_locMap_mem_intGL_iff]
  · -- and its preimage over `E` is the principal level below.
    simp +contextual [SetLike.ext_iff, reduceGL_map_locMap _ _ h_residue, eq_ite_iff,
      Matrix.GeneralLinearGroup.ext_iff, Matrix.one_apply, atPlace_baseChangeGf,
      mem_localCongruence_zero, map_locMap_mem_intGL_iff]
  · -- Twisted conjugation by `x` is conjugation by `inl x⁻¹` on the coset of `φ`.
    have h_conj (δ x : GL n (ResField u)) : S ⟨x⁻¹ * δ * x.map φ, φ⟩ = S ⟨δ, φ⟩ := hS ⟨δ, φ⟩ (inl _)
    have h_inv (a : GL n (LocField u)) ha : reduceGL ⟨a⁻¹, inv_mem ha⟩ = (reduceGL ⟨a, ha⟩)⁻¹ :=
      reduceGL.map_inv ⟨a, ha⟩
    have hk_int : k.atPlace u ∈ intGL n Valued.v.integer := hk
    change (inflateConj (fun g ↦ S ⟨g, φ⟩) ∘ Gf.atPlace u) (k⁻¹ * δ * galoisGf σ k) = _
    simp +contextual [hk_int, hσ_u, reduceGL_map_locMap hσ_u φ hσ, h_conj, h_inv,
      -SemidirectProduct.mk_eq_inl_mul_inr, inflateConj, atPlace_galoisGf, mul_mem_cancel_left,
      map_locMap_mem_intGL_iff, mul_mem_cancel_right, ← MulMemClass.mk_mul_mk]
  · -- Both functions vanish off `K`, so the root `z` for the indicator functions of `K` serves.
    refine (h_pair P ?_ hPσ).elim fun z ⟨hz, h_root⟩ ↦
      ⟨z, hz, fun γ (a : Gf E' n) hγ h_rt ↦ ⟨fun g hg h_eq ↦ ?_, fun δ hδ h_ne ↦ ?_⟩⟩
    · -- `P` comes from the supports of the indicators of `K`, which contain those of the inflations
      revert hP
      gcongr <;> simp +contextual [K, inflateConj, atPlace_baseChangeGf, map_locMap_mem_intGL_iff]
    · -- The indicator functions of `K` agree at `g` and `a`.
      obtain ⟨h_value_eq, -⟩ := h_root γ a hγ h_rt
      have h_int : g.atPlace (u.below E) ∈ intGL n Valued.v.integer ↔
          a.atPlace u ∈ intGL n Valued.v.integer := by
        simpa [K, atPlace_baseChangeGf, map_locMap_mem_intGL_iff] using congrArg (· ≠ 0)
          (h_value_eq g hg h_eq)
      by_cases ha : a.atPlace u ∈ intGL n Valued.v.integer
      · -- The norm of `a` is `g`, so `⟨a, φ⟩ ^ orderOf φ` is `g` after reduction; `S` lifts `Ξ`.
        have h_pow : (⟨reduceGL ⟨_, ha⟩, φ⟩ : GalSemidirect _ _ n) ^ orderOf φ =
            inl ((reduceGL ⟨_, h_int.mpr ha⟩).map (algebraMap _ _)) := by
          obtain ⟨hm, h_reduce⟩ := exists_mk_reduceGL_pow_eq_mk_reduceGL_twistedNorm hσ_u hσ a ha
            (orderOf φ)
          refine h_reduce.trans ?_
          rw [← h_order, ← hg] at h_eq
          simp [h_eq, reduceGL_map_locMap _ _ h_residue,
            atPlace_baseChangeGf]
        have h_prime : (finrank (ResField (u.below E)) (ResField u)).Prime := by
          simpa [h_degree] using hμ.out
        have h_value : S ⟨reduceGL ⟨_, ha⟩, φ⟩ = Ξ.evalGL (reduceGL ⟨_, h_int.mpr ha⟩) :=
          h_lf φ ((hasFixedField_iff_ne_one h_prime).mpr hφ_ne) _ _ rfl h_pow
        simp [h_int, ha, h_value, -SemidirectProduct.mk_eq_inl_mul_inr, inflateConj]
      · simp [h_int, ha, inflateConj]
    · obtain ⟨-, h_coset⟩ := h_root γ a hγ h_rt
      have hδ_int : Gf.atPlace u δ ∈ intGL n Valued.v.integer := by
        by_contra h_not
        simp [h_not, inflateConj] at h_ne
      exact h_coset δ hδ (by simpa [K] using hδ_int)

/-- Let `E'` contain a primitive 5040th root of unity, `w` be split with `μ` trivial on its ideles,
and `u` the only place above `w`, split, of residue degree `[E' : E]`. If the form `f` has the
character `Ξ` as label at `w` and `Ξ'` is a lift of `Ξ` (`New.Lift ℕ`), then some eigenform `f'`
(nonzero, with polynomials `P` at the places of `E'`) over `E'` of weight `κ.baseChange` is a weak
base change of `f` off `w` and `w̄`, with label `Ξ'` at `u`. -/
lemma exists_baseChange_hasLabel [HasPrimitiveRoot5040 E'] {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hf : f ∈ (stdSpace E n).forms κ)
    (hΞ : IsChar (Ξ.evalGL (n := n))) {Ξ' : Hall (ResField u)} (h_shintani : Lift ℕ Ξ Ξ')
    (h_label : HasLabel f hw Ξ.evalGL) :
    ∃ f' ∈ (stdSpace E' n).forms κ.baseChange, ∃ P : FinPlace E' → Polynomial ℂ,
      IsEigenform f' P ∧ IsWeakBaseChange μ {w} f f' ∧ HasLabel f' hu Ξ'.evalGL := by
  -- Transfer `f` along the matching functions of `isLocalMatching_shintani`. The label of `f` gives
  -- the non-zero trace that `exists_isWeakBaseChange_of_matching` asks for; the transfer lies in
  -- the image of the operator of `S ⟨·, φ⟩`, which gives its label.
  obtain ⟨S, hS, h_lift, h_lift'⟩ := h_shintani.hasCommonLift n
  have hS_char : IsChar S := isChar_of_mem_virtualChars hS
  obtain ⟨φ, h_match⟩ := isLocalMatching_shintani hw hu h_unique hμ_trivial h_residue h_degree
    hS_char.isClassFunction h_lift
  let π := ((stdSpace E n).formTranslation κ).comp (ofSplitPlace hw)
  let K := levelSpace π (localCongruence n w 0)
  let T := heckeFun π (localCongruence n w 0) (inflateConj Ξ.evalGL)
  -- The trace is `classInner Ξ.evalGL ρ.character` up to a factor; if it vanished, the group
  -- algebra element of `conj Ξ` would kill `f`.
  have h_trace (V : Subrepresentation π) (hV : ⟨f, hf⟩ ∈ V) (_ : Module.Finite ℂ ↥(K ⊓ V.1))
      (h_maps : ∀ x ∈ K ⊓ V.1, T x ∈ K ⊓ V.1) : (T.restrict h_maps).trace ℂ ↥(K ⊓ V.1) ≠ 0 := by
    intro h_zero
    obtain ⟨ρ, hρ⟩ := exists_representation_heckeFun_inflateConj hw V
    have hf_fixed : ⟨f, hf⟩ ∈ K := mem_levelSpace.2 fun k ↦ by
      obtain ⟨hk_int, hk_red⟩ := mem_localCongruence_zero.mp k.prop
      obtain ⟨h_fix, -⟩ := h_label
      simpa [π, Subtype.ext_iff] using h_fix ⟨k, hk_int⟩ hk_red
    have h_op : T.restrict h_maps = ρ.asAlgebraHom (groupAlgElem fun g ↦ conj (Ξ.evalGL g)) :=
      LinearMap.ext fun x ↦ Subtype.ext (hρ _ x).1
    have h_orth : classInner Ξ.evalGL ρ.character = 0 := by
      simpa [h_op, classInner, character, asAlgebraHom_eq_sum, finMean,
        ↓ finsum_eq_sum_of_fintype] using h_zero
    have h_kill : ρ.asAlgebraHom (groupAlgElem (starRingEnd ℂ ∘ Ξ.evalGL)) = 0 :=
      hΞ.asAlgebraHom_groupAlgElem_eq_zero_iff.2 h_orth
    obtain ⟨-, h_label_iff⟩ := hρ _ ⟨_, hf_fixed, hV⟩
    exact h_label_iff.mp h_label (LinearMap.congr_fun h_kill _)
  obtain ⟨f', P, h_eig, h_same, -, y, hy, h_image⟩ :=
    exists_isWeakBaseChange_of_matching ⟨f, hf⟩ h_match ![] 0 () rfl (by simp) nofun (by
      rw [heckeGenEigenspace, iInf_of_empty, inf_top_eq]
      exact h_trace)
  obtain ⟨ρ, hρ⟩ := exists_representation_heckeFun_inflateConj (n := n) hu (κ := κ.baseChange) ⊤
  let x := ρ.asAlgebraHom (groupAlgElem fun g ↦ conj (S ⟨g, φ⟩)) ⟨y, hy, trivial⟩
  obtain rfl : f' = x := h_image.symm.trans (hρ _ ⟨y, hy, trivial⟩).1
  obtain ⟨-, h_label_iff⟩ := hρ Ξ'.evalGL x
  refine ⟨_, x.val.prop, P, h_eig, h_same, h_label_iff.mpr fun h_zero ↦ h_eig.1 ?_⟩
  -- The group algebra element `a` of `conj (S ⟨·, φ⟩)` acts as zero in every representation whose
  -- character is orthogonal to `S ∘ inl`. So `a = c * b * a`, with `b` the element of
  -- `conj (S ∘ inl) = conj Ξ'.evalGL` (third part of
  -- `isIrreducibleChar_and_mem_virtualChars_and_exists_mul`). If `b` killed `x = a y`, then
  -- `x = 0`.
  obtain ⟨-, -, h_absorb⟩ :=
    isIrreducibleChar_and_mem_virtualChars_and_exists_mul ℤ (hS_char.comp inl).star.isClassFunction
  obtain ⟨c, hc⟩ := h_absorb _ fun _ hV ↦
    hS_char.star.asAlgebraHom_groupAlgElem_eq_zero inl (inr φ)
      ((hS_char.comp inl).asAlgebraHom_groupAlgElem_eq_zero_iff.1 hV)
  rw [← DescendsTo.iff_comp_inl_eq_evalGL.1 h_lift'] at h_zero
  simpa [x, ← mk_eq_inl_mul_inr, h_zero] using
    congrArg (fun a ↦ ρ.asAlgebraHom a ⟨y, hy, trivial⟩) hc

end New

end GrhPort6

-- Lib.GaloisRep.LocalGlobal.LabelCompatibility
section GrhPort7

/-!
# Tame exponents of inertia and local-global compatibility for labelled forms

Let `w` be a finite place of `E` whose residue field `k_w` has order `q`, let `A` be a valuation
subring of an algebraic closure `Ω` lying over `w`, and let `T` be an injective complex-valued
multiplicative character of an algebraically closed extension `K` of `k_w`.

## Main definitions and results

* `New.GaloisRep.IsTameExponent w A T f s a`: the inertial element `s` moves a `(q ^ f - 1)`-th root
  of a uniformiser by the root of unity that `T` reads as `exp (2πi a / (q ^ f - 1))`.
* `New.GaloisRep.IsLabelledAt`: for a polynomial `c` over the residue field, the polynomial with
  roots `ιℓ ((T ^ a) x)` satisfies a given condition at each such `s`. Here `x` runs over the roots
  of `c`, `ιℓ` is the fixed map from `ℂ` to `PadicAlgCl ℓ`, and `T ^ a` is the `a`-th power of the
  character `T`.
* `New.GaloisRep.IsTameExponent.pow_apply_charName`: comparison with the local Artin map, for
  characters of `k_wˣ`.
* `New.GaloisRep.exists_isTameExponent`: exponents exist when `f` is a factorial.
* `New.GaloisRep.Attached.isLabelledAt`: if an eigenform has, at a split place `w`, a type for
  `GL n` of the residue field given by a label (`New.HasProductLabel`: a polynomial `c` of degree
  `d` and characters `χ l` with multiplicities `t l`, where `d + ∑ l, t l` is the rank and the roots
  of `c` and the names of the `χ l` are all distinct), then inertia at `w` acts on the attached
  Galois representation through the tame characters given by the roots of the polynomial of the
  label (`New.GaloisRep.IsLabelledAt`, `New.GaloisRep.IsTameExponent`). The proof uses base changes
  of prime degree in which `w` is inert to reduce to the case where `c` splits into linear factors.
  That case follows from `New.GaloisRep.Attached.local_global_of_eigencharacter` applied to local
  units.

Notions from other files:
* `New.IsPlaceOver A w`: the valuation subring `A` of `Ω` lies over `w`, that is, an integer of `E`
  is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.Cohomology.centrePrime Ω A`: the integers of `Ω` that lie in the maximal ideal of `A`.
* `New.charName T χ`: the unit of `k_w` that names the character `χ` of `k_wˣ`; the map `χ ↦ x_χ` is
  an isomorphism from the character group of `k_wˣ` to `k_wˣ` that depends on `T`.
* `New.GaloisRep.PolyKillsAt r A s Q`: the polynomial `Q` kills `r s` if `ℓ` is a unit at `A`, and
  kills the action of `s` on the periods of `r` if `A` lies above `ℓ`.

## Relation to the literature

Known result: Local-global compatibility at tame level, away from ℓ and at ℓ. Here it is proved only
at split places, for depth-zero types induced from a squarefree type and characters of the
determinant. It is stated as polynomials that kill inertia elements, without the local Langlands
correspondence, and it is reduced by cyclic base change to the case of sorted tame Iwahori
eigencharacters. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura
varieties (2001); Taylor, Yoshida, J. Amer. Math. Soc. 20 (2007); Barnet-Lamb, Gee, Geraghty,
Taylor, Local-global compatibility for l = p, II (2014), Thm 1.1.

See also `Lib.ClassField.Local.ArtinMap`.
-/

/-! ## Tame exponents of inertial elements and inertia acting through labels -/

namespace New.GaloisRep

open NumberField Polynomial Cohomology Ideal Quotient IsAlgClosed IsLocalRing
  RingHom algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [EmbeddedNumberField E]
  (w : FinPlace E) (A : ClosurePlace)
  {K : Type} [Field K] [Algebra (ResField w) K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] (f : ℕ) (s : Gal(Ω/E)) (a : ℕ)

/-- A ring homomorphism `g` from `𝓞 E` to a field that kills the prime `w` factors through the
residue field of `w`. -/
lemma exists_resField_hom {R : Type*} [Field R] (g : 𝓞 E →+* R) (h_le_ker : w.asIdeal ≤ ker g) :
    ∃ j : ResField w →+* R, ∀ x : 𝓞 E, j (algebraMap (𝓞 E) (ResField w) x) = g x :=
  ⟨liftOfSurjective _ (algebraMap_ResField_surjective w)
    ⟨g, fun _ hx ↦ h_le_ker (algebraMap_ResField_eq_zero.1 hx)⟩, liftOfSurjective_comp_apply _ _ _⟩

/-- The automorphism `s` has tame exponent `a` at level `f`. With `q = w.q` the order of the residue
field `k_w` and `Q = q ^ f`: (a) `A` lies over `w`; (b) `f ≠ 0`; (c) `s` lies in the inertia group
of `A`; and there are (d) a ring homomorphism `φ : 𝓞 Ω →+* K` that kills the centre of `A` and
extends the map `𝓞 E → k_w → K`, (e) a uniformiser `π ∈ E` and `z ∈ Ω` with `z ^ (Q - 1) = π`, and
(f) an integer `t` of `Ω` equal to `s z / z` with `T (φ t) = exp (2πi / (Q - 1)) ^ a`. -/
def IsTameExponent : Prop :=
  IsPlaceOver A w ∧ f ≠ 0 ∧
  s ∈ inertiaGroup Gal(Ω/E) A ∧
  ∃ (φ : 𝓞 Ω →+* K) (π : E) (z : Ω) (t : 𝓞 Ω),
    centrePrime Ω A ≤ ker φ ∧
    (∀ x : 𝓞 E,
      φ (algebraMap (𝓞 E) (𝓞 Ω) x) = algebraMap (ResField w) K (algebraMap (𝓞 E) (ResField w) x)) ∧
    IsUniformiser A π ∧
    z ^ (w.q ^ f - 1) = algebraMap E Ω π ∧
    (t : Ω) = s z / z ∧
    T (φ t) = Complex.exp (2 * Real.pi * Complex.I / (w.q ^ f - 1 : ℕ)) ^ a

variable {w A f s a}

open Nat

-- Without this, `IsDomain K` is found through the faithful character of the section variables.
attribute [-instance] New.Variety.IsAbsIntegrallyClosedLocal.toIsDomain in
/-- Inertia acts through the tame characters of level `f` given by the roots of `c`. This is in the
sense of the relation `P` between automorphisms and polynomials (such as "the polynomial kills the
image of `s`"). Whenever `s` has tame exponent `a` (`New.GaloisRep.IsTameExponent`), `P` holds for
`s` and `∏ x, (X - ιℓ ((T ^ a) x))`. The product is over the roots `x` of `c` in `K`, with
multiplicity. Here `T ^ a` is the `a`-th power of the character `T`. -/
def IsLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] (A : ClosurePlace) (T : MulChar K ℂ) (f : ℕ)
    (P : Gal(Ω/E) → (PadicAlgCl ℓ)[X] → Prop) (c : (ResField w)[X]) :
    Prop :=
  ∀ ⦃s : Gal(Ω/E)⦄ ⦃a : ℕ⦄,
    IsTameExponent w A T f s a → P s ((c.aroots K).map fun x : K ↦ X - C (ιℓ ((T ^ a) x))).prod

omit [IsFaithfulMulChar K T] in
lemma IsTameExponent.mem_inertiaGroup (h_exp : IsTameExponent w A T f s a) :
    s ∈ inertiaGroup Gal(Ω/E) A :=
  let ⟨_, _, hs, _⟩ := h_exp; hs

/-- Let `s` have tame exponent `a` at `A` over `w` (`New.GaloisRep.IsTameExponent`), let `K` be
algebraically closed and `T` injective, and let `u` be a local unit whose local Artin symbol is the
class of `s`. Then for every character `χ` of `k_wˣ`, the value of `T ^ a` at the image in `K` of
the unit `charName T χ` of `k_w` that names `χ` is the value of `χ` at the residue of `u`. -/
lemma IsTameExponent.pow_apply_charName {hs_dec : s ∈ decompGroup Gal(Ω/E) A}
    (h_exp : IsTameExponent w A T f s a)
    {u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ}
    (hu : Valued.v u.val = 1) (h_artin : localArtin Gal(Ω/E) A w u = ⟦⟨s, hs_dec⟩⟧)
    (χ : MulChar (ResField w) ℂ) :
    (T ^ a) ((charName T χ).val : ResField w) = χ (residue (LocInt w) ⟨u, hu.le⟩) := by
  -- Write `q ^ f - 1 = (q - 1) * k`, `ρ` for the reduction map and `θ` for `thetaChar T q x_χ`.
  -- Then `θ` is `χ` on the residue field and `θ (ρ t ^ k) = (T ^ a) x_χ`, so it is enough that
  -- `ρ t ^ k` is the residue of `u`. This is the tame symbol congruence: if `y ^ (q - 1)` is a
  -- uniformiser, then `u ≡ x` at `w` if and only if `s y / y ≡ x` at `A`.
  obtain ⟨hA, hf, -, ρ, π, z, t, hρ_cen, hρ_int, hπ, hz, ht, hT⟩ := h_exp
  obtain ⟨k, hk⟩ : w.q - 1 ∣ w.q ^ f - 1 := w.q.sub_one_dvd_pow_sub_one f
  obtain ⟨x, hx⟩ := algebraMap_ResField_surjective w (residue (LocInt w) ⟨u, hu.le⟩)
  -- as `z ^ k` is a `(q - 1)`-th root of the uniformiser and `u ≡ x` at `w`,
  -- `t ^ k = s (z ^ k) / z ^ k` is congruent to `x` at `A`
  have hzk : (z ^ k) ^ (w.q - 1) = algebraMap E Ω π := by rw [← pow_mul', ← hk, hz]
  have h_cong : t ^ k - algebraMap (𝓞 E) (𝓞 Ω) x ∈ centrePrime Ω A := by
    have h_symbol : A.valuation (s (z ^ k) / z ^ k - algebraMap E Ω x) < 1 :=
      (hA.valuation_sub_lt_one_iff_of_localArtin_eq hπ hu h_artin hzk).1
        (residue_eq_iff_valuation_sub_lt_one.1 hx.symm)
    rw [map_pow, ← div_pow, ← ht] at h_symbol
    exact mem_centrePrime.2 h_symbol
  have h_res : ρ t ^ k = algebraMap (ResField w) K (residue (LocInt w) ⟨u, hu.le⟩) := by
    simpa [← hx, hρ_int, sub_eq_zero] using hρ_cen h_cong
  calc
    _ = thetaChar T (Nat.card (ResField w)) (algebraMap _ K (charName T χ).val) (ρ t ^ k) :=
      (thetaChar_apply_pow T Finite.one_lt_card (algebraMap_pow_card_pred_eq_one _)
        (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf w.one_lt_q)) (by rwa [card_ResField]) hT).symm
    _ = χ (residue (LocInt w) ⟨u, hu.le⟩) := by rw [h_res, thetaChar_charName]

/-- Let `c` be a label of degree `r` over the residue field `k_w` of order `q` (monic, squarefree,
`c(0) ≠ 0`) and `x` a root of `c` in `K`. Then `x ^ (q ^ r! - 1) = 1`, and `x ^ (q ^ d - 1) = 1` for
some `d` with `1 ≤ d ≤ r`. -/
lemma _root_.New.IsLabel.root_pow_eq_one {c : (ResField w)[X]} {r : ℕ} (h_label : IsLabel r c)
    {x : K} (hx : aeval x c = 0) :
    x ^ (w.q ^ (r)! - 1) = 1 ∧ ∃ d ∈ Set.Icc (1 : ℕ) r, x ^ (w.q ^ d - 1) = 1 := by
  -- Take for `d` the degree of the minimal polynomial `P` of `x`: the nonzero element `x` lies in
  -- the field with `q ^ n` elements when `d ∣ n`, and `d ∣ r !` as `1 ≤ d ≤ r`.
  obtain ⟨hmonic, -, hdeg, hc0⟩ := h_label
  set P : (ResField w)[X] := minpoly (ResField w) x
  have hP : Irreducible P := minpoly.irreducible ⟨c, hmonic, hx⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hc0 (by simpa [h0, aeval_def, eval₂_at_zero] using hx)
  have hd_pos : 0 < P.natDegree := hP.natDegree_pos
  have hd_le : P.natDegree ≤ r :=
    (natDegree_le_natDegree (minpoly.min _ _ hmonic hx)).trans_eq hdeg
  have h_pow {n : ℕ} (hn : n ≠ 0) (hd : P.natDegree ∣ n) : x ^ (w.q ^ n - 1) = 1 := by
    rw [pow_pred_eq_one_iff (one_lt_pow₀ w.one_lt_q hn), ← card_ResField,
      root_pow_card_pow_eq_self_iff hP (minpoly.aeval _ x)]
    exact ⟨hx0, hd⟩
  exact ⟨h_pow r.factorial_ne_zero (dvd_factorial hd_pos hd_le),
    P.natDegree, ⟨hd_pos, hd_le⟩, h_pow hd_pos.ne' dvd_rfl⟩

/-- If `A` lies over `w` and `K` is algebraically closed, the embedding of the residue field of `w`
in `K` extends to a homomorphism `𝓞 Ω →+* K` that kills the centre of `A`. -/
lemma exists_ringHom_centrePrime_le_ker [IsAlgClosed K] (hA : IsPlaceOver A w) :
    ∃ ρ : 𝓞 Ω →+* K, centrePrime Ω A ≤ ker ρ ∧ ∀ x : 𝓞 E,
      ρ (algebraMap (𝓞 E) (𝓞 Ω) x) =
        algebraMap (ResField w) K (algebraMap (𝓞 E) (ResField w) x) := by
  have : (centrePrime Ω A).LiesOver w.asIdeal := hA.centrePrime_liesOver
  let : Field (𝓞 E ⧸ w.asIdeal) := Quotient.field w.asIdeal
  let : Algebra (𝓞 E ⧸ w.asIdeal) K :=
    Algebra.compHom K (Ideal.Quotient.lift w.asIdeal (algebraMap (𝓞 E) (ResField w)) (by simp))
  let j : (𝓞 Ω ⧸ centrePrime Ω A) →ₐ[𝓞 E ⧸ w.asIdeal] K := IsAlgClosed.lift
  exact ⟨j.toRingHom.comp (Ideal.Quotient.mk _), fun t ht ↦ by simp [eq_zero_iff_mem.2 ht],
    fun x ↦ j.commutes (Ideal.Quotient.mk w.asIdeal x)⟩

/-- Let `A` lie over `w`, let `K` be algebraically closed and `T` injective (both are asked by
`IsFaithfulMulChar K T`), and take the level `f !`. Then (a) some element of the inertia group has
tame exponent `1`; (b) every element `s` of the inertia group has a tame exponent `a`, and if `s` is
the chosen generator `hA.tameGenerator` of tame inertia, this `a` is prime to `q ^ f ! - 1`, where
`q = w.q` is the order of the residue field. -/
lemma exists_isTameExponent (hA : IsPlaceOver A w) (f : ℕ) :
    -- (a)
    (∃ s : inertiaGroup Gal(Ω/E) A, IsTameExponent w A T (f)! s.val 1) ∧
    -- (b)
    ∀ s ∈ inertiaGroup Gal(Ω/E) A, ∃ a : ℕ,
      IsTameExponent w A T (f)! s a ∧ (s = hA.tameGenerator → a.Coprime (w.q ^ (f)! - 1)) := by
  -- With `N = q ^ f! - 1` and `z ^ N` a uniformiser, the tame generator `γ` gives a primitive
  -- `N`-th root of unity `ζ = γ z / z`. For some `j` prime to `N`, `T` sends the residue of `ζ ^ j`
  -- to `exp (2πi / N)`; the exponent of `s` is the `a` with `s z / z = (ζ ^ j) ^ a`.
  let N : ℕ := w.q ^ f.factorial - 1
  have hN_res : NeZero (N : ResField w) :=
    ⟨by simp [N, ← card_ResField, f.factorial_ne_zero, NeZero.pos]⟩
  have : NeZero (N : K) := .of_faithfulSMul (ResField w) K N
  have hN : NeZero N := hN_res.of_neZero_natCast
  have hN_val : A.valuation N = 1 := hA.valuation_natCast_eq_one_iff.2 fun hmem ↦
    hN_res.1 (mod_cast algebraMap_ResField_eq_zero.2 hmem)
  obtain ⟨ρ, hρ_cen, hρ_int⟩ := exists_ringHom_centrePrime_le_ker (K := K) hA
  obtain ⟨π, z, hπ, hz, hζ⟩ := hA.exists_isPrimitiveRoot_tameGenerator_smul_div hN_val
  -- `ρ ζ` is again primitive, being a root of the cyclotomic polynomial; `T` is injective
  have hρζ : IsPrimitiveRoot (ρ hζ.toInteger) N := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic N ρ]
    exact IsRoot.map ρ (isRoot_cyclotomic_iff.2 hζ.toInteger_isPrimitiveRoot)
  obtain ⟨j, -, hj, hTj⟩ :
      ∃ j < N, j.Coprime N ∧ T (ρ hζ.toInteger) ^ j = Complex.exp (2 * Real.pi * Complex.I / N) :=
    (hρζ.map_of_injective IsFaithfulMulChar.injective).isPrimitiveRoot_iff.1
      (Complex.isPrimitiveRoot_exp N hN.1)
  have hζj : IsPrimitiveRoot ((hA.tameGenerator • z / z) ^ j) N := hζ.pow_of_coprime j hj
  have tame_of_eq (s : inertiaGroup Gal(Ω/E) A) (a : ℕ)
      (hsa : ((hA.tameGenerator • z / z) ^ j) ^ a = s.val z / z) :
      IsTameExponent w A T f.factorial s a :=
    ⟨hA, f.factorial_ne_zero, s.2, ρ, π, z, (hζ.toInteger ^ j) ^ a, hρ_cen, hρ_int, hπ, hz, hsa,
      by simp only [map_pow, hTj, N]⟩
  refine ⟨⟨hA.tameGenerator ^ j, tame_of_eq _ 1 <|
    (pow_one _).trans (inertia_pow_smul_div hA.tameGenerator.2 hN_val hz j).symm⟩, fun s hs ↦ ?_⟩
  -- `s z / z` is an `N`-th root of unity, so a power of `ζ ^ j`
  obtain ⟨a, -, ha⟩ := hζj.eq_pow_of_pow_eq_one (ξ := s z / z) (by simp [div_pow, ← map_pow, hz])
  refine ⟨a, tame_of_eq ⟨s, hs⟩ a ha, fun hs_gen ↦ (hζj.pow_iff_coprime hN.pos a).1 ?_⟩
  rwa [ha, hs_gen]

omit [IsFaithfulMulChar K T] in
/-- Tame exponents after an unramified base change. Let `u` be a place of `L / E` above `w` and
below `A`, unramified and with `q_u = q_w ^ p`. If `σ ∈ Gal(Ω/L)` has tame exponent `a` at level
`p * g` over `E`, then the residue fields form a tower `k_w → k_u → K`, whose first step has degree
`p` and is induced by `𝓞 E → 𝓞 L`, and `σ` has tame exponent `a` at level `g` over `L`. -/
lemma IsTameExponent.exists_tower_of_unramified {L : Type} [Field L] [EmbeddedNumberField L]
    [Algebra E L] [IsScalarTower E L Ω] {u : FinPlace L} {p g : ℕ} {σ : Gal(Ω/L)}
    (h_exp : IsTameExponent w A T (p * g) (σ.restrictScalars E) a) (h_below : u.below E = w)
    (hAu : IsPlaceOver A u) (h_ram : u.asIdeal.ramificationIdx (𝓞 E) = 1) (hq : w.q ^ p = u.q) :
    ∃ (_ : Algebra (ResField w) (ResField u)) (_ : Algebra (ResField u) K),
      IsScalarTower (ResField w) (ResField u) K ∧
      Module.finrank (ResField w) (ResField u) = p ∧
      (∀ x : 𝓞 E, algebraMap (ResField w) (ResField u) (algebraMap (𝓞 E) (ResField w) x) =
        algebraMap (𝓞 L) (ResField u) (algebraMap (𝓞 E) (𝓞 L) x)) ∧
      IsTameExponent u A T g σ a := by
  subst h_below
  obtain ⟨hA, h_level, hσ, ρ, π, z, t, hρ_cen, hρ_int, hπ, hz, ht, hT⟩ := h_exp
  rw [pow_mul, hq] at hz hT
  obtain ⟨j, hj⟩ := exists_resField_hom (u.below E)
    ((algebraMap (𝓞 L) (ResField u)).comp (algebraMap (𝓞 E) (𝓞 L)))
    fun x hx ↦ algebraMap_ResField_eq_zero.2 hx
  obtain ⟨i, hi⟩ := exists_resField_hom u (ρ.comp (algebraMap (𝓞 L) (𝓞 Ω))) <| by
    rw [hAu.centrePrime_liesOver.over]
    exact fun x hx ↦ hρ_cen hx
  algebraize [j, i]
  have h_tower (y : ResField (u.below E)) : algebraMap (ResField (u.below E)) K y = i (j y) := by
    obtain ⟨x, rfl⟩ := algebraMap_ResField_surjective _ y
    rw [hj, comp_apply, hi, comp_apply, ← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L), hρ_int]
  have h_rank : Module.finrank (ResField (u.below E)) (ResField u) = p := by
    refine Nat.pow_right_injective (u.below E).one_lt_q (?_ : (u.below E).q ^ _ = (u.below E).q ^ p)
    rw [hq, ← card_ResField, ← card_ResField, ← Module.natCard_eq_pow_finrank]
  -- as `u` is unramified, `π` is still a uniformiser over `L`
  have hπ' : IsUniformiser A (algebraMap E L π) := by
    rw [hAu.isUniformiser_iff, ← (u.below E).valuation_liesOver L, hA.isUniformiser_iff.1 hπ,
      h_ram,
      pow_one]
  exact ⟨j.toAlgebra, i.toAlgebra, .of_algebraMap_eq h_tower, h_rank, hj, hAu,
    right_ne_zero_of_mul h_level, hσ, ρ, algebraMap E L π, z, t, hρ_cen, fun x ↦ (hi x).symm, hπ',
    hz.trans (IsScalarTower.algebraMap_apply E L Ω π), ht, hT⟩

end New.GaloisRep

/-! ## Local-global compatibility at a split place for a labelled form -/

section LabelCompatibility

open NumberField Polynomial Ideal Finset Function Module Fin New QZChar

attribute [local instance low] Fintype.ofFinite

/-- Local-global compatibility at level `1`. Let the Galois representation `r` be attached to the
Hecke polynomials `P` of the eigenform `f` of weight `κ`. At the split place `w`, `f` has the label
`labelChar T c * ∏ l, (χ l ∘ det on GL (t l))` (`New.HasProductLabel`: `c` of degree `d`,
`d + ∑ l, t l = card n`), where `T` embeds `Kˣ` in `ℂˣ` and `K` is algebraically closed. Let `A` lie
above `w`, and suppose the roots of `c` in `K` satisfy `x ^ (q - 1) = 1`, with `q = w.q`. Then
inertia at `A` is labelled (`New.GaloisRep.IsLabelledAt`) at level `1` by
`c * ∏ l, (X - charName T (χ l)) ^ t l`, in the following sense. For `σ` of tame exponent `a`, `r`
is of finite type at `A` (trivial on inertia near `1` if `ℓ` is a unit at `A`, and potentially
crystalline along embeddings inducing `A`) and has the Hodge–Tate jumps of `κ`. Also
`Q = ∏ x, (X - ιℓ ((T ^ a) x))` kills the action of `σ`, the product being over the roots `x` in `K`
of the label. -/
lemma New.GaloisRep.Attached.isLabelledAt_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type}
    [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n}
    {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type} [Field K]
    [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (hA : IsPlaceOver A w) (h_prod_label : HasProductLabel f hw T d c χ t)
    (h_roots : ∀ x : K, aeval x c = 0 → x ^ (w.q ^ 1 - 1) = 1) :
    IsLabelledAt A T 1
      (fun (σ : Gal(Ω/E)) (Q : (PadicAlgCl ℓ)[X]) ↦
        IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (Fintype.card n)) ∧ PolyKillsAt r A σ Q)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by
  -- Here `c` splits, so the label is a product of characters of determinants, and the claims
  -- follow from `Attached.local_global_of_eigencharacter`.
  obtain ⟨h_label, h_sep, h_deg, h_fix, h_sum_ne⟩ := h_prod_label
  intro σ a h_tame
  -- the class of `σ` is the Artin symbol of a local unit `x`
  have hσ : σ ∈ inertiaGroup Gal(Ω/E) A := h_tame.mem_inertiaGroup T
  obtain ⟨x, hx, hxσ⟩ := hA.exists_localArtin_eq (inv_mem hσ) 0
  have hx_unit : Valued.v x.val = 1 := by simpa using hx
  have h_fixed (y : K) (hy : aeval y c = 0) : y ^ Nat.card (ResField w) = y := by
    rw [card_ResField]
    exact ((pow_pred_eq_one_iff w.one_lt_q).1 (by simpa using h_roots y hy)).2
  -- so `c` is `∏ i, (X - charName T (ψ i))` for some characters `ψ i`
  obtain ⟨ψ, rfl⟩ := h_label.exists_eq_prod_charName_of_root_pow_card_eq T h_fixed
  -- The names of the `ψ i` and the `χ l` are the roots of a separable polynomial, so are distinct.
  have h_inj : Injective (append ψ χ) := .of_comp (f := fun η ↦ (charName T η).val) <| by
    simpa [Function.comp_def, ← separable_prod_X_sub_C_iff, prod_univ_add] using h_sep

  -- The span of the translates of `f` contains an Iwahori eigenvector `z` with a sorted `ξ`,
  -- whose values on units are those of the `ψ i` (once each) and the `χ l` (`t l` times).
  obtain ⟨z, hz, ξ, lab, h_eig, h_sorted, h_card, h_val⟩ :
      ∃ z ∈ cyclicSpan (Patching.localFormRep (stdSpace E n) κ hw).ρ ⟨f, hf⟩,
        ∃ ξ : Fin (Fintype.card n) → (LocField w)ˣ →* ℂˣ,
        ∃ lab : Fin (Fintype.card n) → Fin (d + s),
          IsIwahoriEigen (Patching.localFormRep (stdSpace E n) κ hw) (torusChar ξ) z ∧
          (Antitone fun i ↦ ‖(ξ i (uniformizer w) : ℂ)‖) ∧
          (∀ b, Fintype.card {i // lab i = b} = append 1 t b) ∧
          ∀ (y : (LocField w)ˣ) (hy : Valued.v y.val = 1) (i : Fin (Fintype.card n)),
            (ξ i y : ℂ) = append ψ χ (lab i) (IsLocalRing.residue (LocInt w) ⟨y, hy.le⟩) :=
    -- `h_fix` and `h_sum_ne` are read in `localFormRep`, which acts by right translation at `w`
    exists_sorted_of_detChar (v_uniformizer w) isUnitary_localFormRep (Fintype.equivFin n) h_inj
      (m := append 1 t) (by simpa [sum_univ_add] using h_deg)
      (by simpa [Subtype.ext_iff] using! h_fix) (surjInv_eq _)
      (by simpa [labelChar_X_sub_C, ↓finsum_eq_sum_of_fintype, prod_univ_add, Subtype.ext_iff]
        using! h_sum_ne)
  -- `T ^ a` sends the name of a character `η` to `η` of the residue of `x`, so the polynomial of
  -- the claim has the roots `ιℓ (ψ i x)`, and `ιℓ (χ l x)` with multiplicity `t l`.
  have h_poly :
      ((((∏ i : Fin d, (X - C (charName T (ψ i)).val)) *
          ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l).aroots K).map
        fun y : K ↦ X - C (ιℓ ((T ^ a) y))).prod =
      (∏ b, (X - C (append ψ χ b (IsLocalRing.residue (LocInt w) ⟨x, hx_unit.le⟩))) ^
        append 1 t b).map ιℓ.toRingHom := by
    simp [aroots, h_tame.pow_apply_charName T hx_unit hxσ, Multiset.map_bind, Multiset.map_nsmul,
      Polynomial.map_prod, prod_eq_zero_iff, sub_eq_zero, X_ne_C, roots_mul, roots_prod, prod_ofFn,
      prod_univ_add, Multiset.prod_nsmul]
  rw [h_poly, ← prod_X_sub_C_eq_prod_pow_of_card_fiber h_card (h_val x hx_unit)]
  simpa [Polynomial.map_prod] using hr.local_global_of_eigencharacter h_eig
    (he.of_mem_cyclicSpan hz h_eig.1) h_sorted hA ⟨σ, hσ.1⟩ x 0 (inv_mem hσ) hxσ hx

/-- Let `w` be a split place of the CM field `E` with Weil data, let `A` lie above `w`, and let `p`
be prime. There are a character `η` of `E_wˣ`, a continuous character `μ : Gal(Ω/E) → ℚ/ℤ` and a
place `u` of `stepField μ` (the field cut out by the symmetrised character `symmetrise μ`) such that
(a) these form a step of degree `p` with local character `η` (`New.GaloisRep.IsStepOfLocalChar`; in
particular `symmetrise μ` sends the local Artin symbol at `A` of each `x` to `η x`, and `u` is the
only place above `w`), and (b) `w` is inert in the step: `symmetrise μ` kills the inertia group of
`A`, the place `u` is unramified, and `q_u = q_w ^ p`. -/
lemma New.GaloisRep.exists_isStepOfLocalChar_inert {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [WeilData E] {w : FinPlace E} {A : ClosurePlace} {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) :
    ∃ (η : (LocField w)ˣ →* Multiplicative QZ) (μ : QZChar Gal(Ω/E)) (u : FinPlace (stepField μ)),
      IsStepOfLocalChar A η p μ u ∧
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise μ) ∧
      u.asIdeal.ramificationIdx (𝓞 E) = 1 ∧
      w.q ^ p = u.q := by
  -- Apply Grunwald's theorem to the unramified character `-ord mod p` of order `p`.
  have : Fact p.Prime := ⟨hp⟩
  let η : (LocField w)ˣ →* Multiplicative QZ :=
    .mk' (fun x ↦ .ofAdd (.ofZMod p (Valued.v x.val).log)) (by simp)
  have hη_ne : η ≠ 1 := DFunLike.ne_iff.2 ⟨uniformizer w, by simp [η, map_eq_zero_iff]⟩
  have hη_pow (x : (LocField w)ˣ) : η x ^ p = 1 := by
    simp [η, ← ofAdd_nsmul, ← map_nsmul, ZMod.natCast_self]
  have hη_unit (x : (LocField w)ˣ) (hx : Valued.v x.val = 1) : η x = 1 := by simp [η, hx]
  obtain ⟨μ, u, h_step⟩ := exists_isStepOfLocalChar hw hA hp η hη_ne hη_pow
    fun x hx ↦ by rw [map_pow, hη_unit x hx, one_pow]
  have h_unram : inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise μ) :=
    (hA.artinAt_units_trivial_iff_inertiaGroup_le (symmetrise μ)).1
      fun x hx ↦ (h_step.abelianLift_symmetrise_artinAt x).trans (hη_unit x hx)
  obtain ⟨-, h_ram_of_le, -⟩ := hA.ramification_in_tower (ker (symmetrise μ)) h_step.isPlaceOver
  have h_ram : u.asIdeal.ramificationIdx (𝓞 E) = 1 := h_ram_of_le h_unram
  -- one place above `w` and `e = 1` give the residue degree `p`
  have h_below : u.below E = w := (h_step.below_eq_iff u).2 rfl
  have h_inertia : u.asIdeal.inertiaDeg (𝓞 E) = p := by
    simpa [h_below, h_step.below_eq_iff, h_ram, h_step.finrank_eq] using
      u.ncard_mul_ramificationIdx_mul_inertiaDeg (K := E)
  exact ⟨η, μ, u, h_step, h_unram, h_ram, by simp [← h_below, ← h_inertia, absNorm_pow_inertiaDeg]⟩

/-- Let `k' / k` be finite fields inside `K`. If `F : Hall k` lifts to `F' : Hall k'` (`New.Lift ℕ`:
for every `m`, one `ℕ`-combination of characters of `GL_m(k') ⋊ Gal(k'/k)` descends to both) and the
name of `χ' l` is the image of the name of `χ l`, then the lift extends to the products with the
`χ l ∘ det` and `χ' l ∘ det` in size `t l`. -/
lemma New.Lift.mul_prod_rankPart_detChar {k k' K : Type*} [Field k] [Field k'] [Algebra k k']
    [Finite k] [Finite k'] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    (T : MulChar K ℂ) [IsFaithfulMulChar K T] {F : Hall k} {F' : Hall k'} (h_lift : Lift ℕ F F')
    {s : ℕ} {χ : Fin s → MulChar k ℂ} {χ' : Fin s → MulChar k' ℂ} (t : Fin s → ℕ)
    (h_name : ∀ l : Fin s, (charName T (χ' l) : k') = algebraMap k k' (charName T (χ l))) :
    Lift ℕ (F * ∏ l : Fin s, (detChar (χ l)).rankPart (t l))
      (F' * ∏ l : Fin s, (detChar (χ' l)).rankPart (t l)) :=
  -- the pairs related by a lift contain `(1, 1)` and those of each factor, and are closed under
  -- products
  h_lift.mul (prod_hom_rel .one fun l _ _ h_rest ↦
    .mul (.rankPart_of_hasCommonLift (lift_detChar T (h_name l) (t l))) h_rest)

/-- Local-global compatibility at level `g`. Let `r` be attached to the Hecke polynomials of the
eigenform `f` of weight `κ`, which has the label `c`, `χ l`, `t l` at the split place `w`, and let
`A` lie above `w`. If the roots `x` of `c` in `K` satisfy `x ^ (q ^ g - 1) = 1`, where `q = w.q`,
then, as in `New.GaloisRep.Attached.isLabelledAt_one`, whenever `σ` has tame exponent `a` at level
`g`, `r` is of finite type at `A`, has the jumps of `κ`, and `∏ x, (X - ιℓ ((T ^ a) x))` kills the
action of `σ`, over the roots `x` of `c * ∏ l, (X - charName T (χ l)) ^ t l`. -/
lemma New.GaloisRep.Attached.isLabelledAt_of_root_pow_eq_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E n : Type} [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n]
    [DecidableEq n] {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]}
    {r : GalRep ℓ E n} {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type}
    [Field K] [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d g : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (hA : IsPlaceOver A w) (h_prod_label : HasProductLabel f hw T d c χ t)
    (h_roots : ∀ x : K, aeval x c = 0 → x ^ (w.q ^ g - 1) = 1) :
    IsLabelledAt A T g
      (fun (σ : Gal(Ω/E)) (Q : (PadicAlgCl ℓ)[X]) ↦
        IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (Fintype.card n)) ∧ PolyKillsAt r A σ Q)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by
  -- Induction on the level. A prime factor `p` of the level is removed by base change to an
  -- extension of degree `p` in which `w` is inert.
  induction g using induction_on_primes generalizing E with
  | zero => exact fun σ a ⟨_, h_level, _⟩ ↦ absurd rfl h_level
  | one => exact hr.isLabelledAt_one hf he hA h_prod_label h_roots
  | prime_mul p g hp ih =>
    obtain ⟨h_label, h_sep, h_deg, h_has⟩ := h_prod_label
    intro σ a h_tame
    have hσ : σ ∈ inertiaGroup Gal(Ω/E) A := h_tame.mem_inertiaGroup T
    obtain ⟨η, μ, u, h_step, h_unram, h_ram, hq⟩ := exists_isStepOfLocalChar_inert hw hA hp
    obtain ⟨_⟩ := h_step.nonempty_weilData
    have : IsStep (stepField μ) (ideleChar μ) := h_step.isStep
    have hAu : IsPlaceOver A u := h_step.isPlaceOver
    -- As `u` is unramified, `σ` fixes `stepField μ`, and there it has exponent `a` at level `g`.
    let σ' : Gal(Ω/stepField μ) := { σ with commutes' := fun x ↦ x.2 ⟨σ, h_unram hσ⟩ }
    obtain ⟨_, _, _, h_res_rank, h_res, h_tame'⟩ := IsTameExponent.exists_tower_of_unramified T
      (σ := σ') h_tame ((h_step.below_eq_iff u).2 rfl) hAu h_ram hq
    let j : ResField w →+* ResField u := algebraMap (ResField w) (ResField u)
    -- The characters `χ' l` of `ResField u` with the same names as the `χ l`
    let χ' (l : Fin s) : MulChar (ResField u) ℂ :=
      (charName T).symm (Units.map j.toMonoidHom (charName T (χ l)))
    have hχ' (l : Fin s) : (charName T (χ' l)).val = j (charName T (χ l)).val := by simp [χ']
    -- The label `Ξ` of `f` lifts to itself, so it is a character. Shintani lifting gives an
    -- eigenform `f'` over `stepField μ`, a weak base change of `f`, with the lifted label.
    let Ξ : Hall (ResField w) := New.labelChar T c * ∏ l, (detChar (χ l)).rankPart (t l)
    have h_char : Lift ℕ Ξ Ξ :=
      (lift_labelChar_self T h_label).mul_prod_rankPart_detChar T t fun _ ↦ rfl
    let Ξ' : Hall (ResField u) := New.labelChar T (c.map j) * ∏ l, (detChar (χ' l)).rankPart (t l)
    have h_shintani : Lift ℕ Ξ Ξ' :=
      (shintani_lift_labelChar (by rwa [h_res_rank]) T h_label).mul_prod_rankPart_detChar T t hχ'
    -- `f'` has weight `κ.baseChange`, Hecke polynomials `P'` and the label `Ξ'`
    obtain ⟨f', hf', P', he', h_bc, h_has'⟩ := exists_baseChange_hasLabel hw h_step.isSplit
      h_step.below_eq_iff (fun _ ↦ by simp [h_step.abelianLift_artinAt]) h_res
      (h_res_rank.trans h_step.finrank_eq.symm) hf
      (isChar_of_mem_virtualChars h_char.evalGL_mem_virtualChars) h_shintani h_has
    have h_sep' : (c.map j * ∏ l, (X - C (charName T (χ' l)).val)).Separable := by
      simpa [hχ', Polynomial.map_prod] using h_sep.map (f := j)
    have h_roots' (x : K) (hx : aeval x (c.map j) = 0) : x ^ (u.q ^ g - 1) = 1 := by
      rw [← hq, ← pow_mul]
      exact h_roots x ((c.aeval_map_algebraMap (ResField u) x).symm.trans hx)
    have h_map : c.map j * ∏ l, (X - C (charName T (χ' l)).val) ^ t l =
        (c * ∏ l, (X - C (charName T (χ l)).val) ^ t l).map j := by simp [hχ', Polynomial.map_prod]
    -- A representation `r'` is attached to `f'`. The induction hypothesis applies to it, and the
    -- three properties descend from `r'` to `r`.
    obtain ⟨r', hr'⟩ : ∃ r' : GalRep ℓ (stepField μ) n, Attached P' r' :=
      (sphericalCompat_std u hf' he').1
    obtain ⟨h_fin, h_jump, h_kill⟩ :=
      ih hf' he' hr' hAu ⟨h_label.map _, h_sep', h_deg, h_has'⟩ h_roots' h_tame'
    rw [h_map, aroots_map] at h_kill
    have hσ_mem : σ ∈ stepKer μ :=
      ⟨h_unram hσ, (hA.artinAt_trivial_iff_decompGroup_le μ).1 h_step.abelianLift_artinAt hσ.1⟩
    have h_down : DescendsAt μ r' r A := h_bc.descendsAt hr' he' he hr A
    exact ⟨h_down.isFiniteTypeAt h_fin, h_down.hasJumpsAt _ h_jump,
      h_down.polyKillsAt ⟨σ, hσ_mem⟩ _ h_kill⟩

/-- Let the Galois representation `r` be attached to the Hecke polynomials `P` of the eigenform `f`
of weight `κ`, which has the label `c` (of degree `d`), `χ l`, `t l` at the split place `w`
(`New.HasProductLabel`), and let `A` lie above `w`. Then (a) `r` is of finite type at `A` (finite on
inertia, or potentially crystalline above `ℓ`), (b) it has the Hodge–Tate jumps of `κ`, and (c) if
`σ` has tame exponent `a` at level `d!` (`New.GaloisRep.IsTameExponent`), then
`∏ x, (X - ιℓ ((T ^ a) x))` kills the action of `σ` (`New.GaloisRep.PolyKillsAt`), the product being
over the roots `x` in `K` of `c * ∏ l, (X - x_l) ^ t l`, where `x_l = New.charName T (χ l)`.

This is local-global compatibility at tame level, away from `ℓ` and at `ℓ`, restricted to inertia at
a split place and to depth-zero types.

Clause (c) is a weak form of what this compatibility (Barnet-Lamb–Gee–Geraghty–Taylor, Caraiani)
gives together with the description of the inertial parameters of depth-zero representations of
`GL_n` (see Emerton–Gee–Herzig). -/
lemma New.GaloisRep.Attached.isLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type}
    [Nonempty n] [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
    {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {P : FinPlace E → ℂ[X]} {r : GalRep ℓ E n}
    {w : FinPlace E} {A : ValuationSubring Ω} {hw : star w ≠ w} {K : Type} [Field K]
    [Algebra (ResField w) K] {T : MulChar K ℂ} [IsFaithfulMulChar K T] {s d : ℕ}
    {c : (ResField w)[X]} {χ : Fin s → MulChar (ResField w) ℂ} {t : Fin s → ℕ} [WeilData E]
    (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (hr : Attached P r)
    (h_prod_label : HasProductLabel f hw T d c χ t) (hA : IsPlaceOver A w) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (Fintype.card n)) ∧
    IsLabelledAt A T d.factorial (PolyKillsAt r A)
      (c * ∏ l : Fin s, (X - C (charName T (χ l)).val) ^ t l) := by
  have key : IsLabelledAt A T d.factorial
      (fun σ Q ↦
        IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (Fintype.card n)) ∧ PolyKillsAt r A σ Q)
      (c * ∏ l, (X - C (charName T (χ l)).val) ^ t l) :=
    hr.isLabelledAt_of_root_pow_eq_one hf he hA h_prod_label
      fun x hx ↦ (h_prod_label.1.root_pow_eq_one hx).1
  -- The first two claims do not depend on `σ`, and some `σ₀` has a tame exponent.
  obtain ⟨⟨σ₀, hσ₀⟩, -⟩ := exists_isTameExponent T hA d
  obtain ⟨h_fin, h_jump, -⟩ := key hσ₀
  exact ⟨h_fin, h_jump, fun σ a h_tame ↦ let ⟨_, _, h_kill⟩ := key h_tame; h_kill⟩

end LabelCompatibility

end GrhPort7

-- Lib.GaloisRep.Main.DivisibleSelmerModules
section GrhPort8

/-!
# Selmer modules with divisible coefficients

`O` is a discrete valuation ring and `New.Selmer.DivisibleQuot O` is the module `Frac(O) / O`. For a
matrix-valued function `ρ` on the Galois group `Gal(Ω/E)` of `Ω` over the number field `E`
(`EmbeddedNumberField E`) with entries in `O` and `a ≠ 0`, the Selmer module with coefficients in
`O / a` is identified with the `a`-torsion of the Selmer module with coefficients in `Frac(O) / O`,
so it is no longer than the latter.

## Main definitions and results

* `New.Selmer.comp_mem_selmerModule_iff`, `New.Selmer.selmerModuleMapOfInjective`: an injective map
  of coefficient modules preserves and reflects the Selmer conditions, and so maps Selmer modules
  injectively.
* `New.Selmer.length_torsionBy_selmerModule`: if the map identifies `O / a` with the `a`-torsion of
  the coefficients, the Selmer module with coefficients in `O / a` has the length of the `a`-torsion
  of the other.
* `New.Selmer.divisibleSelmerLength`, `New.Selmer.length_le_divisibleSelmerLength`: the length of
  the Selmer module with coefficients in `Frac(O) / O` (for `E` with `CMFieldWithRoot5040 E`), which
  bounds the lengths of those with coefficients in `O / a`.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the linear relations `L`.

## Relation to the literature

Known. The comparison of Selmer groups with coefficients in `O / a` and in `Frac(O) / O` is
standard; here it is immediate, because cocycles are counted and not classes.
-/

noncomputable section

namespace New.Selmer

section SelmerLevels

open Module Submodule Ideal IsDiscreteValuationRing LinearMap

variable {O : Type} [CommRing O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  {B B' : Type} [AddCommGroup B] [Module O B] [AddCommGroup B'] [Module O B']

/-- An injective map `f` of coefficient modules preserves and reflects the Selmer conditions:
`f ∘ z` is in the Selmer module (the locally constant cocycles for `ρ` that are unramified outside
the set `S` of finite places and obey the relations `L`) if and only if `z` is. -/
lemma comp_mem_selmerModule_iff {f : B →ₗ[O] B'} (hf : Function.Injective f)
    {z : Gal(Ω/E) → n → B} :
    (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ selmerModule ρ S L B' ↔
      z ∈ selmerModule ρ S L B := by
  have h_obeying (R : Set (Gal(Ω/E) →₀ Matrix n n O)) :
      (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ obeying R B' ↔ z ∈ obeying R B := by
    simp only [comp_mem_obeying_iff, mem_obeying (c := z), map_eq_zero_iff f hf, funext_iff,
      Pi.zero_apply]
  have h_locallyConstant :
      IsLocallyConstant (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ↔ IsLocallyConstant z :=
    ⟨fun h ↦ IsLocallyConstant.desc z (fun v : n → B ↦ f ∘ v) h hf.comp_left,
      fun h ↦ h.comp fun v : n → B ↦ f ∘ v⟩
  -- The Selmer module is cut out by a set of relations and by local constancy.
  simp only [selmerModule, Submodule.mem_inf]
  exact and_congr (h_obeying _) h_locallyConstant

/-- The map of Selmer modules `z ↦ f ∘ z` induced by an injective map `f` of coefficient
modules. -/
def selmerModuleMapOfInjective {f : B →ₗ[O] B'} (hf : Function.Injective f) :
    selmerModule ρ S L B →ₗ[O] selmerModule ρ S L B' :=
  ((f.compLeft n).compLeft Gal(Ω/E)).restrict fun (_ : Gal(Ω/E) → n → B) hz ↦
    (comp_mem_selmerModule_iff ρ S L hf).2 hz

/-- The value at `g` and `i` of the image of a Selmer cocycle `z` under the map induced by `f` is
`f (z g i)`. -/
lemma selmerModuleMapOfInjective_apply {f : B →ₗ[O] B'} (hf : Function.Injective f)
    (z : selmerModule ρ S L B) (g : Gal(Ω/E)) (i : n) :
    (selmerModuleMapOfInjective ρ S L hf z : Gal(Ω/E) → n → B') g i =
      f ((z : Gal(Ω/E) → n → B) g i) :=
  rfl

/-- An injective map of coefficient modules induces an injective map of Selmer modules. -/
lemma selmerModuleMapOfInjective_injective {f : B →ₗ[O] B'} (hf : Function.Injective f) :
    Function.Injective (selmerModuleMapOfInjective ρ S L hf) := by
  intro z w h_eq
  ext g i
  apply hf
  rw [← selmerModuleMapOfInjective_apply ρ S L hf z, h_eq, selmerModuleMapOfInjective_apply]

/-- If `f` identifies `O / a` (that is, `QuotSpan a`) with the `a`-torsion of `B`, then composition
with `f` maps the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` onto the `a`-torsion of the one with coefficients in `B`. -/
lemma range_selmerModuleMapOfInjective {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    (selmerModuleMapOfInjective ρ S L hf).range = torsionBy O (selmerModule ρ S L B) a := by
  ext ⟨y, hy_mem⟩
  constructor
  · rintro ⟨z, hz⟩
    have hz_smul : a • z = 0 := by
      ext g i
      exact smul_quot_eq_zero_of_dvd dvd_rfl _
    rw [mem_torsionBy_iff, ← hz, ← map_smul, hz_smul, map_zero]
  · intro hy
    have hy_smul : a • y = 0 := by simpa [Subtype.ext_iff] using hy
    have h_lift (g : Gal(Ω/E)) (i : n) : ∃ x : QuotSpan a, f x = y g i :=
      h_onto (y g i) (congrFun₂ hy_smul g i)
    choose z hz using h_lift
    have hfz_mem : (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ selmerModule ρ S L B := by
      simpa only [hz] using hy_mem
    refine ⟨⟨z, (comp_mem_selmerModule_iff ρ S L hf).1 hfz_mem⟩, ?_⟩
    ext g i
    rw [selmerModuleMapOfInjective_apply]
    exact hz g i

/-- If `f` identifies `O / a` (that is, `QuotSpan a`) with the `a`-torsion of `B`, then the Selmer
module (cocycles for `ρ` unramified outside `S` that obey the relations `L`, not classes) with
coefficients in `O / a` has the length of the `a`-torsion of the one with coefficients in `B`. -/
lemma length_torsionBy_selmerModule {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    length O (torsionBy O (selmerModule ρ S L B) a) =
      length O (selmerModule ρ S L (QuotSpan a)) := by
  rw [← range_selmerModuleMapOfInjective ρ S L hf h_onto,
    ← (LinearEquiv.ofInjective _ (selmerModuleMapOfInjective_injective ρ S L hf)).length_eq]

variable [DVR O]

/-- For `a ≠ 0`, the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` has the length of the `a`-torsion of the Selmer module with
coefficients in `DivisibleQuot O = Frac(O) / O`. -/
lemma length_torsionBy_selmerModule_divisibleQuot {a : O} (ha : a ≠ 0) :
    length O (torsionBy O (selmerModule ρ S L (DivisibleQuot O)) a) =
      length O (selmerModule ρ S L (QuotSpan a)) :=
  length_torsionBy_selmerModule ρ S L (divQuot_injective ha) fun _ hy ↦ exists_divQuot_eq ha hy

/-- For `a ≠ 0`, the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` is no longer than the one with coefficients in
`DivisibleQuot O = Frac(O) / O`. -/
lemma length_selmerModule_le_divisibleQuot {a : O} (ha : a ≠ 0) :
    length O (selmerModule ρ S L (QuotSpan a)) ≤
      length O (selmerModule ρ S L (DivisibleQuot O)) :=
  (length_torsionBy_selmerModule_divisibleQuot ρ S L ha).symm.trans_le
    (length_le_of_injective _ (subtype_injective _))

end SelmerLevels

section DivisibleLength

variable {E O n : Type} [Field E] [CMFieldWithRoot5040 E] [CommRing O] [DVR O] [Fintype n]
  [DecidableEq n]
  {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}

variable (ρ S L) in
/-- For `E` a CM field containing the 5040th roots of unity (`CMFieldWithRoot5040`), the length over
`O` of the Selmer module with coefficients in `Frac(O) / O`: the locally constant cocycles for `ρ`
that are unramified outside `S` and obey the relations `L`. -/
noncomputable def divisibleSelmerLength : ℕ∞ :=
  Module.length O (selmerModule ρ S L (DivisibleQuot O))

/-- Let `E` be a CM field containing the 5040th roots of unity (`CMFieldWithRoot5040`) and `a ≠ 0`.
The Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations `L`) with
coefficients in `O / a` has length at most `divisibleSelmerLength ρ S L`, the length of the one with
coefficients in `Frac(O) / O`. -/
lemma length_le_divisibleSelmerLength {a : O} (ha : a ≠ 0) :
    Module.length O (selmerModule ρ S L (QuotSpan a)) ≤ divisibleSelmerLength ρ S L :=
  length_selmerModule_le_divisibleQuot ρ S L ha

end DivisibleLength

end New.Selmer

end

end GrhPort8
