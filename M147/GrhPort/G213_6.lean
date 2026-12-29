module

public import Lib.ClassField.Global.CMSplittingCharacters
public import Lib.ClassField.Global.ExistenceTheorem
public import Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
public import Lib.General.NumberTheory.CMFields
public import Lib.Adelic.Reduction.FiniteVolume
public import Lib.Shimura.AbelianScheme.Basic
public import Lib.Shimura.Transfer.MarkedPairs
public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Lib.Adelic.Landherr
public import GrhPort.G010_9
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Lib.Weil.DualPair.Defs
public import Lib.Weil.Unramified.HeckeGL
public import Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Lib.LocalGL.Green.CuspidalFunctions
public import Lib.LocalGL.Shintani.CosetRootChoice

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.GaloisRep.BaseChange.GlobalRoot
section GrhPort0

/-!
# Idele Hasse principle, unitary roots and rationality of adelic roots up to coboundary

The main setting is a cyclic extension `E'/E` of CM fields of prime degree with character `μ`
(`New.IsStep`: `μ` kills `Eˣ`, and each idele `t` of `E` with `μ (t * star t) = 1` is a norm from
`E'` times an element of `Eˣ`) and Galois automorphism `σ`. For a unitary matrix `γ` and a
polynomial `z`, `New.IsRootQuotient γ z a` means `a * z(γ)ᴴ = z(γ)`. The file proves a Hasse
principle for ideles in a single CM field `L` and develops the calculus of this relation. It
combines the two to show that an adelic root for a `σ`-fixed characteristic polynomial is rational
up to a coboundary.

## Main definitions and results

* `New.exists_isSelfAdjoint_principalIdele_mul`: an adele `w` with `w = x * star w`, `x` in `L`,
  becomes conjugation invariant after multiplication by an element of `Lˣ`.
* `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm`: the twisted form, for an idele in
  `kerCompNorm L μ` whose norm under a Galois automorphism `g` has this property, where `x` is fixed
  by `g` and `E'[x] = ⊤`. It uses the Artin map, Hasse's norm theorem and Hilbert 90 for ideles.
* `New.U.existsUnique_isRootQuotient`: if `z(γ)` is invertible there is exactly one unitary `a`.
* `New.exists_global_root`: let `z` be a root for `P`, where `P` is the characteristic polynomial of
  a unitary matrix over `E'` and is fixed by `σ`. Then there are a rational `w` and an adelic `c`
  with the following property. Let `x = w * z * σ c`. At every adelic unitary `γ` killed by the
  radical of `P`, `x(γ)` is invertible, and `a = x(γ) / x(γ)ᴴ` satisfies `a * c(γ)ᴴ = c(γ)`.

Notions from other files:
* `New.adeleMap`: For an embedding f: K → L of number fields, the induced ring homomorphism from the
  finite adeles of K to those of L.
* `New.kerCompNorm`: The group of finite ideles of E' whose norm to E is killed by μ.
* `New.U.mapEnd`: The endomorphism of the unitary group {g : gᴴg = 1} over R given by applying
  entrywise a ring endomorphism σ commuting with the involution.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## The Hasse principle for ideles in one CM field

The Hasse principle behind `New.exists_global_root`, in a single CM field `L`.
-/

section IdeleHassePrinciple

open Subgroup NumberField Algebra IntermediateField New.Cohomology IsGalois ComplexEmbedding Finset

/-- Let `L` be a CM field. If the finite adele `w` satisfies `w = x * star w` with `x` in `L`, then
`y * w` is invariant under conjugation for some `y` in `Lˣ`. -/
lemma New.exists_isSelfAdjoint_principalIdele_mul {L : Type*} [Field L] [NumberField L]
    [IsCMField L] (x : L) {w : 𝔸f L} (hw : w = (x : 𝔸f L) * star w) :
    ∃ y : Lˣ, IsSelfAdjoint ((principalIdele y : (𝔸f L)ˣ) * w) := by
  -- Take `y = star (z + x * star z)` with `z + x * star z ≠ 0`. Since `star x * w = star w`,
  -- `y * w = star z * w + z * star w`, which is invariant under conjugation.
  have h_star : algebraMap L (𝔸f L) (star x) * w = star w := by simpa using (congrArg star hw).symm
  obtain ⟨z, hz⟩ : ∃ z : L, IsUnit (z + x * star z) := by
    -- `z = 1` works unless `x = -1`, and then any `z ≠ star z` works
    by_cases hx : x = -1
    · simpa [hx, sub_eq_add_neg] using exists_isUnit_sub_star (E := L)
    · refine ⟨1, Ne.isUnit fun h ↦ hx ?_⟩
      rw [star_one, mul_one] at h
      exact eq_neg_of_add_eq_zero_right h
  have h_mul : (principalIdele hz.star.unit : (𝔸f L)ˣ) * w =
      star (z : 𝔸f L) * w + (z : 𝔸f L) * star w := by
    -- with `star w = star x * w`, both sides are `(star z + star x * z) * w`
    have h_ring : (algebraMap L (𝔸f L) (star z) +
          algebraMap L (𝔸f L) (star x) * algebraMap L (𝔸f L) z) * w =
        algebraMap L (𝔸f L) (star z) * w +
          algebraMap L (𝔸f L) z * (algebraMap L (𝔸f L) (star x) * w) := by
      ring
    simpa [← h_star] using h_ring
  refine ⟨hz.star.unit, ?_⟩
  rw [h_mul]
  simp [IsSelfAdjoint, add_comm, mul_comm]

/-- The norm from `L` to the fixed field of `g` is the product of the conjugates under the powers
of `g`. -/
lemma New.finAdeleIncl_adeleNorm_fixedField_zpowers {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] (g : Gal(L/E)) (w : 𝔸f L) :
    finAdeleIncl (fixedField (zpowers g)) L (adeleNorm (fixedField (zpowers g)) L w) =
      ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) w := by
  have : IsGalois (fixedField (zpowers g)) L := of_fixed_field L (zpowers g)
  let e : Fin (orderOf g) ≃ Gal(L/fixedField (zpowers g)) :=
    (finEquivZPowers (isOfFinOrder_of_finite g)).trans (subgroupEquivAlgEquiv (zpowers g)).toEquiv
  rw [finAdeleIncl_adeleNorm, prod_range]
  exact (e.prod_comp fun σ ↦ adeleMap (σ : L →+* L) w).symm

/-- Let `K` be the fixed field of `g ∈ Gal(L/E)`, and let `t` be a finite idele of `L` whose norm to
`K` is the principal idele of a totally positive `k`. Then `z / t * g c = c` for some `z` in `Lˣ`
and some invertible finite adele `c`. -/
lemma New.exists_principalIdele_div_mul_adeleMap_eq {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] {g : Gal(L/E)} {t : (𝔸f L)ˣ} {k : (fixedField (zpowers g))ˣ}
    (hk_pos : IsTotallyPositive (k : fixedField (zpowers g)))
    (hk : principalIdele k = t.map (adeleNorm (fixedField (zpowers g)) L)) :
    ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      ↑(principalIdele z / t) * adeleMap (g : L →+* L) c = c := by
  let K : IntermediateField E L := fixedField (zpowers g)
  have : IsGalois K L := of_fixed_field L (zpowers g)
  have : IsCyclic Gal(L/K) := (subgroupEquivAlgEquiv (zpowers g)).isCyclic.mp (isCyclic_zpowers g)
  -- `k` is the norm of an idele of `L`, so a local norm everywhere, so a norm from `L`
  obtain ⟨z, rfl⟩ : ∃ z : Lˣ, z.map (norm K) = k := by
    refine hasse_norm k (fun v ↦ ?_) hk_pos
    have hk_v : algebraMap K (LocField v) k = adeleNorm K L t v :=
      congrArg (fun x : (𝔸f K)ˣ ↦ (x : 𝔸f K) v) hk
    rw [hk_v]
    exact adeleNorm_mem_closure
  -- `z / t` has norm one, so Hilbert 90 for ideles applies
  refine ⟨z, hilbert90_finite_idele ?_⟩
  rw [← finAdeleIncl_adeleNorm_fixedField_zpowers, ← Units.coe_map, map_div, ← hk,
    map_adeleNorm_principalIdele, div_self', Units.val_one, map_one]

/-- Let `L` be a CM field and `g` an automorphism of `L` over the CM field `E`. Then the fixed field
of `g` is a CM field: it is stable under conjugation, which commutes with `g`. -/
lemma New.isCMField_fixedField_zpowers {E L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field L] [NumberField L] [IsCMField L] [Algebra E L] (g : Gal(L/E)) :
    IsCMField (fixedField (zpowers g)) := by
  refine isCMField_of_forall_exists_conj E fun y : fixedField (zpowers g) ↦
    ⟨⟨star y.val, fun a ↦ ?_⟩, fun φ ↦ ?_⟩
  · -- `star y` is fixed by `g`, as `y` is and conjugation commutes with `g`
    exact (map_star_CM a.val.toRingHom y).trans (congrArg star (y.property a))
  · simp [← lift_algebraMap_apply L φ]

/-- Hasse principle in one CM field. Let `E'/E` be a step with character `μ` (`IsStep`): `E`
contains a primitive 5040th root of unity, `E'` is a CM field Galois over `E` of prime degree, and
`μ` is a finite idele character of `E` with open kernel, trivial on `Eˣ`. Let `L = E'[x]` be a CM
field, and let `g ∈ Gal(L/E)` fix `x` and have order `n`. Let `u` be a finite idele of `L` with
`μ (N_{L/E} u) = 1` whose norm `N = ∏_{i < n} g ^ i u` satisfies `N = x * star N`. Then
`star c * (z * u * g c)` is self-adjoint for `star` for some `z` in `Lˣ` and some invertible finite
adele `c`. -/
lemma New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm {E E' L : Type} [Field E] [NumberField E]
    [IsCMField E] [Field E'] [NumberField E'] [IsCMField E'] [Field L] [NumberField L] [IsCMField L]
    [Algebra E E'] [Algebra E' L] [Algebra E L] [IsScalarTower E E' L]
    {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep E' μ) {g : Gal(L/E)} {x : L}
    (hx : g x = x) (hL : E'[x] = ⊤) (u : (𝔸f L)ˣ) (hu : u ∈ kerCompNorm L μ)
    (hN :
      let N : 𝔸f L := ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) u
      N = (x : 𝔸f L) * star N) :
    ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      IsSelfAdjoint (star c * (↑(principalIdele z * u) * adeleMap (g : L →+* L) c)) := by
  -- Let `K` be the fixed field of `g`. The norm of `u` to `K` is `a / y * (w * star w)`; class
  -- field theory shows that `w` is a norm from `L` up to `Kˣ`, say of `s`. Hasse's norm theorem
  -- and Hilbert 90 for ideles then write `z * u / (s * star s)` as a coboundary.
  let K : IntermediateField E L := fixedField (zpowers g)
  -- an embedding of `L` into `Ω` places all four fields inside `Ω`
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap E L),
    (Ω.fieldEmb L).comp (algebraMap E' L)]
  have : IsScalarTower E E' Ω := IsScalarTower.to₁₂₄ E E' L Ω
  lift x to K using fun a ↦ smul_eq_self_of_mem_zpowers a.property hx
  have : IsGalois K L := of_fixed_field L (zpowers g)
  have h_cyc : IsCyclic Gal(L/K) :=
    (subgroupEquivAlgEquiv (zpowers g)).isCyclic.mp (isCyclic_zpowers g)
  have : IsCMField K := isCMField_fixedField_zpowers g
  have h_norm : finAdeleIncl K L (adeleNorm K L u) =
      ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) u :=
    finAdeleIncl_adeleNorm_fixedField_zpowers g u
  -- the hypothesis on the norm, pulled back from `L` to `K`
  have hN_map : adeleMap (algebraMap K L) (adeleNorm K L u) =
      adeleMap (algebraMap K L) (x * star (adeleNorm K L u)) := by
    simpa [adeleMap_star, h_norm] using hN
  have hN' : adeleNorm K L u = x * star (adeleNorm K L u) :=
    adeleMap_injective (algebraMap K L) hN_map
  -- `y` times the norm of `u` is invariant under conjugation, and such an idele of the CM field `K`
  -- has the form `a * (w * star w)` (`exists_eq_principalIdele_mul_mul_star_of_star_eq`)
  obtain ⟨y, hy⟩ := exists_isSelfAdjoint_principalIdele_mul x hN'
  let : CMType K := {}
  obtain ⟨a, w, hw⟩ : ∃ (a : Kˣ) (w : (𝔸f K)ˣ),
      principalIdele y * u.map (adeleNorm K L) = principalIdele a * (w * star w) :=
    exists_eq_principalIdele_mul_mul_star_of_star_eq hy
  -- the characters `χ`, `ψ` cut out `E' / E` and `L / K`
  obtain ⟨χ, hχ⟩ : ∃ χ : QZChar Gal(Ω/E), IsProGalois (QZChar.ker χ) E' Ω :=
    exists_isProGalois_ker_of_isCyclic (isCyclic_of_prime_card (card_aut_eq_finrank E E'))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : QZChar Gal(Ω/K), IsProGalois (QZChar.ker ψ) L Ω :=
    exists_isProGalois_ker_of_isCyclic h_cyc
  -- `μ` kills `Eˣ` and the norm of `u`, hence the norm of `w * star w`; by the definition of a step
  -- the norm of `w` to `E` is then a norm from `E'` up to `Eˣ`
  have h_step : ∃ (b : Eˣ) (v : (𝔸f E')ˣ), IsTotallyPositive (b : E) ∧
      w.map (adeleNorm E K) = principalIdele b * v.map (adeleNorm E E') := by
    have h_tower : (adeleNorm E K).comp (adeleNorm K L) = adeleNorm E L :=
      MonoidHom.ext adeleNorm_adeleNorm
    -- the norm of `u` to `E` is that of `w * star w` times principal ideles, which `μ` kills
    have h_ww : μ (w.map (adeleNorm E K) * star (w.map (adeleNorm E K))) = 1 := by
      simpa [← h_tower, hμ.apply_principal, map_adeleNorm_principalIdele,
        units_map_adeleNorm_star, eq_inv_mul_of_mul_eq hw] using hu
    obtain ⟨b, v, hbv⟩ := (hμ.apply_norm_eq_one_iff _).mp h_ww
    exact ⟨b, v, isTotallyPositive_of_isTotallyComplex _, hbv⟩
  -- the Artin symbol `f` of `w` fixes `E'` and `x`, hence all of `L = E'[x]`
  have h_art : New.QZChar.abelianLift ψ (artinMap Gal(Ω/K) w) = 1 := by
    obtain ⟨f, hf⟩ := Quot.exists_rep (artinMap Gal(Ω/K) w)
    -- `f` is also the symbol of the norm of `w` to `E`, so it lies in the kernel of `χ`, the
    -- subgroup that fixes `E'`
    have hf_norm : artinMap Gal(Ω/E) (w.map (adeleNorm E K)) = f.restrictScalars E :=
      artinMap_map_adeleNorm hf.symm 1 (fun _ ↦ rfl) fun _ ↦ rfl
    have hf_ker : New.QZChar.abelianLift χ ↑(f.restrictScalars E) = 1 := by
      rwa [← hf_norm, abelianLift_artinMap_eq_one_iff]
    obtain ⟨χ_ker, -⟩ : QZChar.ker χ = fixingSubgroup Gal(Ω/E) (Set.range (algebraMap E' Ω)) ∧
        (QZChar.ker χ).index = Module.finrank E E' :=
      eq_fixingSubgroup_of_isProGalois (J := hχ)
    obtain ⟨ψ_ker, -⟩ : QZChar.ker ψ = fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) ∧
        (QZChar.ker ψ).index = Module.finrank K L :=
      eq_fixingSubgroup_of_isProGalois (J := hψ)
    have hf_E' (t : E') : f (algebraMap E' Ω t) = algebraMap E' Ω t :=
      χ_ker.le hf_ker ⟨algebraMap E' Ω t, Set.mem_range_self t⟩
    let f' : L →ₐ[E'] Ω := ⟨f.toRingHom.comp (algebraMap L Ω), hf_E'⟩
    have hf_L (t : L) : f (algebraMap L Ω t) = algebraMap L Ω t :=
      AlgHom.adjoin_le_equalizer f' (algHom E' L Ω) (Set.eqOn_singleton.mpr (f.commutes x)) (hL.ge trivial)
    rw [← hf]
    exact ψ_ker.ge fun ⟨_, t, rfl⟩ ↦ hf_L t
  -- so `w = b * N s` with `b` in `Kˣ` and `s` an idele of `L`, and `N (s * star s / u)` is in `Kˣ`
  obtain ⟨b, s, -, rfl⟩ := (abelianLift_artinMap_eq_one_iff ψ w).mp h_art
  obtain ⟨k, hk⟩ : ∃ k : Kˣ, principalIdele k = (s * star s / u).map (adeleNorm K L) := by
    refine ⟨y / (a * b * star b), ?_⟩
    -- after substituting `hw`, the two sides in `𝔸f K` differ by the order of the factors
    have h_vals : algebraMap K (𝔸f K) a * (algebraMap K (𝔸f K) b * adeleNorm K L s *
        (algebraMap K (𝔸f K) (star (b : K)) * star (adeleNorm K L s))) =
        adeleNorm K L s * star (adeleNorm K L s) *
          (algebraMap K (𝔸f K) a * algebraMap K (𝔸f K) b * algebraMap K (𝔸f K) (star (b : K))) := by
      ring
    simpa [div_eq_div_iff_mul_eq_mul, hw, Units.ext_iff] using h_vals
  obtain ⟨z, c, hc, h_cob⟩ : ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      ↑(principalIdele z / (s * star s / u)) * adeleMap (g : L →+* L) c = c :=
    exists_principalIdele_div_mul_adeleMap_eq (isTotallyPositive_of_isTotallyComplex _) hk
  -- `z * u * g c = s * star s * c`, so the product is `star c * (s * star s * c)`
  have h_split : principalIdele z * u = s * star s * (principalIdele z / (s * star s / u)) := by
    rw [div_div_eq_mul_div, mul_div_cancel]
  refine ⟨z, c, hc, ?_⟩
  rw [h_split, Units.val_mul, mul_assoc, h_cob]
  -- `star c * (s * star s * c)` is its own adjoint, as `𝔸f L` is commutative
  simp only [IsSelfAdjoint, star_mul, star_star, Units.val_mul, Units.coe_star]
  ring

end IdeleHassePrinciple

/-! ## Unitary roots, twisted norms and products of matching pairs -/

namespace New

open Matrix Polynomial U

variable {R : Type*} {S : Type*}
  {n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {γ γ' a c : U (1 : Matrix n n R)} {σ : R →+* R} {z w : R[X]} {p : ℕ} {u v : R} {D : Subgroup Rˣ}
  {x y : Matrix n n R} [CommRing S] [StarRing S]
  {hσ : ∀ (x : R), σ (star x) = star (σ x)}

/-- A unitary matrix commutes with its adjoint, which is its inverse. -/
instance : IsStarNormal γ.val.val where
  star_comm_self := by simp [commute_iff_eq, star, ← inv_val_eq_conjTranspose]

/-! ### Roots -/

/-- Suppose `γ * c = c * γ'` in the unitary group and `a` satisfies `a * z(γ')ᴴ = z(γ')`
(`New.IsRootQuotient`). Then the conjugate `c * a * c⁻¹` satisfies the same relation for `γ`
and `z`. -/
lemma U.isRootQuotient_conj (hc : γ * c = c * γ') (ha : IsRootQuotient γ' z a) :
    IsRootQuotient γ z ↑(c * a * c⁻¹) := by
  have h_semiconj : SemiconjBy c.val.val γ'.val.val γ.val.val :=
    congrArg (fun g : U (1 : Matrix n n R) ↦ g.val.val) hc.symm
  have h_conj : c.val.val * aeval γ'.val.val z * c.val⁻¹.val = aeval γ.val.val z :=
    c.val.mul_inv_eq_iff_eq_mul.mpr (aeval_semiconj h_semiconj z)
  have ha_conj : c.val.val * (a.val.val * (aeval γ'.val.val z)ᴴ) * c.val⁻¹.val =
      c.val.val * aeval γ'.val.val z * c.val⁻¹.val :=
    congrArg (fun M : Matrix n n R ↦ c.val.val * M * c.val⁻¹.val) ha
  -- As `c` is unitary, `cᴴ = c⁻¹` and the inner factors `c⁻¹ * c` cancel.
  simpa [← h_conj, ← inv_val_eq_conjTranspose, IsRootQuotient, mul_assoc,
    conjTranspose_nonsing_inv] using ha_conj

/-- Let `f` be a ring homomorphism commuting with the involutions. If `a * z(γ)ᴴ = z(γ)`, then
applying `f` to `γ`, to `a` and to the coefficients of `z` preserves this relation. -/
lemma U.isRootQuotient_map {f : R →+* S} (hf : ∀ x : R, f (star x) = star (f x))
    (h_root : IsRootQuotient γ z a) :
    IsRootQuotient (map f hf (one_map_ringHom f) γ) (z.map f)
      (map f hf (one_map_ringHom f) a : U (1 : Matrix n n S)) := by
  have h_map : (a.val.val * (aeval γ.val.val z)ᴴ).map f = (aeval γ.val.val z).map f :=
    congrArg (fun M : Matrix n n R ↦ M.map f) h_root
  show (a.val.val).map f * (aeval ((γ.val.val).map f) (z.map f))ᴴ =
    aeval ((γ.val.val).map f) (z.map f)
  simpa [conjTranspose_map _ hf, map_aeval_matrix] using h_map

/-- If `z(γ)` is invertible, exactly one unitary `a` satisfies `a * z(γ)ᴴ = z(γ)`
(`New.IsRootQuotient`), namely `z(γ) * (z(γ)ᴴ)⁻¹`. -/
lemma U.existsUnique_isRootQuotient (h_unit : IsUnit (aeval γ.val.val z)) :
    ∃! a : U 1, IsRootQuotient γ z a.val.val := by
  have h_invertible : Invertible (aeval γ.val.val z) := h_unit.invertible
  -- The root is `z(γ) / z(γ)ᴴ`, which is unitary as `z(γ)` commutes with its adjoint.
  have h_unitary :
      (aeval γ.val.val z * ⅟(aeval γ.val.val z)ᴴ)ᴴ * 1 *
        (aeval γ.val.val z * ⅟(aeval γ.val.val z)ᴴ) = 1 := by
    simp [commute_conjTranspose_aeval, Commute.left_comm, conjTranspose_nonsing_inv, mul_assoc]
  refine ⟨of isUnit_one _ h_unitary,
    invOf_mul_cancel_right (aeval γ.val.val z) (aeval γ.val.val z)ᴴ, fun b hb ↦ ?_⟩
  exact Subtype.ext (Units.ext (mul_right_eq_iff_eq_mul_invOf.mp hb))

/-- If `x * z(γ)ᴴ = z(γ)` and `y * w(γ)ᴴ = w(γ)`, then `(x * y) * (z * w)(γ)ᴴ = (z * w)(γ)`: the
values of polynomials at `γ` commute with their adjoints. -/
lemma IsRootQuotient.mul (hx : IsRootQuotient γ z x) (hy : IsRootQuotient γ w y) :
    IsRootQuotient γ (z * w) (x * y) := by
  have h_comm :
      (aeval γ.val.val z)ᴴ * aeval γ.val.val w = aeval γ.val.val w * (aeval γ.val.val z)ᴴ :=
    (commute_conjTranspose_aeval γ.val.val).eq
  grind [conjTranspose_mul]

/-! ### Matching pairs and norms -/

/-- Let `u`, `v` be orthogonal self-adjoint idempotents. If `(f, φ)` is a matching pair for `u` and
level `K` and `(f', φ')` one for `v` and level `L`, then the products `(f * f', φ * φ')` form a
matching pair for `u + v` and level `K ⊓ L`. -/
lemma IsMatchingPair.mul {A : Type*} {j : A → U (1 : Matrix n n R)}
    {K L : Subgroup (U (1 : Matrix n n R))} {f f' : A → ℂ} {φ φ' : U (1 : Matrix n n R) → ℂ}
    (h : IsMatchingPair hσ p u D j K f φ) (h' : IsMatchingPair hσ p v D j L f' φ')
    (huv : u * v = 0) (hu_idem : u * u = u) (hv_idem : v * v = v) (hu_star : star u = u)
    (hv_star : star v = v) :
    IsMatchingPair hσ p (u + v) D j (K ⊓ L) (f * f') (φ * φ') := by
  -- For orthogonal idempotents `u`, `v` the product `z * w` of the two roots is a root for `u + v`:
  -- it is `z` on the part cut out by `u`, `w` on the part cut out by `v`, and `1` elsewhere.
  obtain ⟨h_inv, h_match⟩ := h
  obtain ⟨h'_inv, h'_match⟩ := h'
  refine ⟨fun k hk δ ↦ ?_, fun P hP hPσ ↦ ?_⟩
  · -- Invariance under `K ⊓ L` holds factor by factor.
    obtain ⟨hk_K, hk_L⟩ : k ∈ K ∧ k ∈ L := Subgroup.mem_inf.mp hk
    simp only [Pi.mul_apply, h_inv k hk_K δ, h'_inv k hk_L δ]
  -- The supports of the products lie in those of the factors.
  have hP_of_support {f₀ : A → ℂ} {φ₀ : U (1 : Matrix n n R) → ℂ}
      (hf : (f * f').support ⊆ f₀.support) (hφ : (φ * φ').support ⊆ φ₀.support) :
      P ∈ (fun g : U (1 : Matrix n n R) ↦ g.val.val.charpoly) ''
        (j '' f₀.support ∪ twistedNorm (mapEnd hσ) p '' φ₀.support) :=
    Set.image_mono (Set.union_subset_union (Set.image_mono hf) (Set.image_mono hφ)) hP
  obtain ⟨z, ⟨hz_off, hz_root⟩, hz_match⟩ := h_match P (hP_of_support
    (Function.support_mul_subset_left f f') (Function.support_mul_subset_left φ φ')) hPσ
  obtain ⟨w, ⟨hw_off, hw_root⟩, hw_match⟩ := h'_match P (hP_of_support
    (Function.support_mul_subset_right f f') (Function.support_mul_subset_right φ φ')) hPσ
  refine ⟨z * w, ⟨?_, fun γ hγ ↦ ⟨?_, ?_⟩⟩, fun γ r hγ hr ↦ ?_⟩
  · -- `(1 - u) (1 - v) = 1 - (u + v)`.
    have h_off_mul : (1 - u) • z * (1 - v) • w = (1 - u) • (1 : R[X]) * (1 - v) • (1 : R[X]) := by
      rw [hz_off, hw_off]
    grind [smul_mul_smul]
  · -- The determinant of `(z * w)(γ)` is a product of two elements of `D`.
    grind [mul_mem, det_mul]
  · -- `(1 + u (γ - 1)) (1 + v (γ - 1)) = 1 + (u + v) (γ - 1)`.
    obtain ⟨-, hz_norm⟩ := hz_root γ hγ
    obtain ⟨-, hw_norm⟩ := hw_root γ hγ
    have h_norm_mul : twistedNorm (Polynomial.map σ) p (z * w) =
        twistedNorm (Polynomial.map σ) p z * twistedNorm (Polynomial.map σ) p w := by
      simp [twistedNorm_map_eq_prod, Finset.prod_mul_distrib]
    have h_factor : (1 + u • (γ.val.val - 1)) * (1 + v • (γ.val.val - 1)) =
        1 + (u + v) • (γ.val.val - 1) := by
      simp [add_mul, mul_add, smul_smul, huv, mul_comm v u, add_smul, add_assoc]
    rw [h_norm_mul, ← h_factor]
    exact hz_norm.mul hw_norm
  · -- A quotient `r` for `(u + v) z w` is one for `u z` and one for `v w`.
    have hw_off_u : z * u • ((1 - v) • w) = z * u • ((1 - v) • (1 : R[X])) := by
      rw [hw_off]
    have hz_off_v : v • ((1 - u) • z) * w = v • ((1 - u) • (1 : R[X])) * w := by
      rw [hz_off]
    have huzw : u • (z * w) = u • z := by
      simpa [smul_smul, mul_sub, huv] using hw_off_u
    have hvzw : v • (z * w) = v • w := by
      simpa [smul_smul, mul_sub, mul_comm v u, huv] using hz_off_v
    -- multiply the relation for `(u + v) • (z * w)` by `e = u`, and by `e = v`
    have hr_part {e : R} {f₀ : R[X]} (he : e * (u + v) = e) (he_star : star e = e)
        (h_part : e • (z * w) = e • f₀) : IsRootQuotient γ (e • f₀) r.val := by
      rw [← h_part]
      simpa [smul_smul, he, he_star, hu_star, hv_star, IsRootQuotient] using
        congrArg (fun M : Matrix n n R ↦ e • M) hr
    have hu_sum : u * (u + v) = u := by rw [mul_add, hu_idem, huv, add_zero]
    have hv_sum : v * (u + v) = v := by rw [mul_add, mul_comm v u, huv, hv_idem, zero_add]
    have hr_u : IsRootQuotient γ (u • z) r.val := hr_part hu_sum hu_star huzw
    have hr_v : IsRootQuotient γ (v • w) r.val := hr_part hv_sum hv_star hvzw
    simp +contextual [hz_match γ r hγ hr_u, hw_match γ r hγ hr_v]

/-- Let `z(γ)` be invertible, and let `a * z(γ)ᴴ = z(γ)`. Let `γ * N(γ)ᴴ = N(γ)` for
`N = twistedNorm (.map σ) p z = z * σ(z) * ⋯ * σ^(p-1)(z)` (likewise `twistedNorm (mapEnd hσ) p
c = c * σ(c) * ⋯ * σ^(p-1)(c)`), and let `c` conjugate `σ γ` to `γ`. Then the twisted norm of `c` is
`γ` times that of `a⁻¹ * c`. -/
lemma IsRootQuotient.twistedNorm_eq_mul
    (h_norm : IsRootQuotient γ (twistedNorm (Polynomial.map σ) p z) γ)
    (h_conj : γ * c = c * mapEnd hσ γ) (h_root_a : IsRootQuotient γ z a)
    (h_isUnit : IsUnit (aeval γ.val.val z)) :
    twistedNorm (mapEnd hσ) p c = γ * twistedNorm (mapEnd hσ) p (a⁻¹ * c) := by
  -- By induction on `q`, the quotient of the two norms of length `q` is the root for the norm
  -- of `z` of length `q`, whose value at `γ` is a unit. For `q = p` roots are unique.
  have h_quotient_root (q : ℕ) :
      IsUnit (aeval γ.val.val (twistedNorm (.map σ) q z)) ∧
      IsRootQuotient γ (twistedNorm (.map σ) q z)
        ↑(twistedNorm (mapEnd hσ) q c * (twistedNorm (mapEnd hσ) q (a⁻¹ * c))⁻¹) := by
    induction q with
    | zero => simp [twistedNorm, IsRootQuotient]
    | succ q ih =>
      obtain ⟨ih_unit, ih_root⟩ := ih
      -- Apply `σ`, conjugate by `c` back to `γ`, and multiply by the root `a` of `z`.
      have h_unit : IsUnit (c.val.val * σ.mapMatrix (aeval γ.val.val (twistedNorm (.map σ) q z))) :=
        c.val.isUnit.mul (ih_unit.map σ.mapMatrix)
      have h_root :
          IsRootQuotient γ ((twistedNorm (.map σ) q z).map σ * z)
            ((c *
              mapEnd hσ (twistedNorm (mapEnd hσ) q c * (twistedNorm (mapEnd hσ) q (a⁻¹ * c))⁻¹) *
              c⁻¹).val.val * a.val.val) :=
        (isRootQuotient_conj h_conj (isRootQuotient_map hσ ih_root)).mul h_root_a
      have h_succ : twistedNorm (Polynomial.map σ) (q + 1) z =
          (twistedNorm (Polynomial.map σ) q z).map σ * z :=
        (twistedNorm_succ' (mapRingHom σ).toMonoidHom q z).trans (mul_comm _ _)
      rw [h_succ]
      have h_semiconj : SemiconjBy c.val.val (γ.val.val.map σ) γ.val.val :=
        congrArg (fun g : U (1 : Matrix n n R) ↦ g.val.val) h_conj.symm
      simpa [h_isUnit, aeval_semiconj h_semiconj, twistedNorm_succ', mul_assoc,
        map_aeval_matrix] using And.intro h_unit h_root
  obtain ⟨h_unit_p, h_root_p⟩ := h_quotient_root p
  exact eq_mul_of_mul_inv_eq ((existsUnique_isRootQuotient h_unit_p).unique h_root_p h_norm)

end New

/-!
## Rationality of adelic roots up to a coboundary

The global step of the comparison of traces for a cyclic extension `E'/E` of prime degree
(`New.IsStep`, with its character `μ`). A root (`New.IsNormRoot`) for a polynomial `P` is an adelic
polynomial `z` whose `σ`-norm `N` satisfies `γ = N(γ) / N(γ)ᴴ` at unitary `γ` with characteristic
polynomial `P`, with a determinant condition given by `μ`.

The proof of `New.exists_global_root` works in the CM fields `E'[X] / (q)` for the prime factors `q`
of `P`, applies the Hasse principle `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm` at each
prime factor fixed by `σ`, and glues along the orbits of `σ`.
-/

section GlobalRoot

open NumberField Matrix Polynomial UniqueFactorizationMonoid AdjoinRoot MulAction Function
  Norms.L2Operator Algebra AlgEquiv MulDistribMulAction Ideal ComplexConjugate Ring

/-- If `v(γ)` inverts the unitary matrix `γ`, the adjoint of `f(γ)` is obtained by conjugating the
coefficients of `f` and substituting `v` for `X`. -/
lemma New.U.conjTranspose_aeval {R n : Type} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
    {γ : U (1 : Matrix n n R)} {v : R[X]}
    (hv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1) (f : R[X]) :
    (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R) ((f.map conj).comp v) := by
  have h_inv : (γ : Matrix n n R)ᴴ = aeval (γ : Matrix n n R) v := by
    simpa using left_inv_eq_left_inv γ.property hv
  calc (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R)ᴴ (f.map conj) :=
        star_aeval (R := R) (γ : Matrix n n R) f
    _ = aeval (γ : Matrix n n R) ((f.map conj).comp v) := by rw [h_inv, aeval_comp]

/-- The complex eigenvalues of a unitary matrix over a CM field have absolute value `1`. -/
lemma New.U.mul_star_eq_one_of_isRoot_charpoly {K n : Type} [Field K] [NumberField K]
    [IsCMField K] [Fintype n] [DecidableEq n] (γ : U (1 : Matrix n n K)) (φ : K →+* ℂ) {x : ℂ}
    (hx : ((γ : Matrix n n K).charpoly.map φ).IsRoot x) : x * star x = 1 := by
  have h_eigen : x ∈ spectrum ℂ ((γ : Matrix n n K).map φ) := by
    rw [← charpoly_map] at hx
    exact mem_spectrum_of_isRoot_charpoly hx
  have h_unitary : (γ : Matrix n n K).map φ ∈ unitaryGroup n ℂ :=
    U_one_mem_unitaryGroup (U.map φ (by simp) (one_map_ringHom φ) γ)
  exact Unitary.mul_star_self_of_mem (spectrum_subset_unitary_of_mem_unitary h_unitary h_eigen)

open scoped Classical in
/-- The Chinese remainder theorem for the prime factors of `P`, after a change of coefficients. -/
lemma New.exists_forall_map_dvd_sub {K S : Type} [Field K] [CommRing S] (f : K →+* S) (P : K[X])
    (x : primeFactors P → S[X]) : ∃ r : S[X], ∀ q : primeFactors P, q.val.map f ∣ r - x q := by
  have h_coprime : Pairwise fun q q' : primeFactors P ↦
      IsCoprime (span {q.val.map f}) (span {q'.val.map f}) := by
    intro q q' h_ne
    have h_rel : IsRelPrime q.val q'.val :=
      pairwise_primeFactors_isRelPrime q.property q'.property (Subtype.coe_injective.ne h_ne)
    rw [isCoprime_span_singleton_iff]
    exact h_rel.isCoprime.map (mapRingHom f)
  obtain ⟨r, hr⟩ : ∃ r : S[X], ∀ q : primeFactors P, r - x q ∈ span {q.val.map f} :=
    exists_forall_sub_mem_ideal h_coprime x
  exact ⟨r, fun q ↦ mem_span_singleton.mp (hr q)⟩

open scoped Classical in
/-- Polynomials congruent modulo every prime factor of `P` agree at an element killed by the
radical of `P`. -/
lemma New.aeval_eq_of_forall_map_dvd_sub {K S A : Type} [Field K] [CommRing S] [Ring A]
    [Algebra S A] (f : K →+* S) {P : K[X]} {a : A}
    (ha : aeval a ((UniqueFactorizationMonoid.radical P).map f) = 0) {g g' : S[X]}
    (hg : ∀ q ∈ primeFactors P, q.map f ∣ g - g') : aeval a g = aeval a g' := by
  have h_coprime : (primeFactors P : Set K[X]).Pairwise fun q q' ↦ IsCoprime (q.map f) (q'.map f) :=
    pairwise_primeFactors_isRelPrime.imp fun q q' h_rel ↦ h_rel.isCoprime.map (mapRingHom f)
  have h_dvd : ∏ q ∈ primeFactors P, q.map f ∣ g - g' := Finset.prod_dvd_of_coprime h_coprime hg
  -- the radical of `P` is the product of its prime factors
  have h_rad_dvd : (radical P).map f ∣ g - g' := by
    rw [UniqueFactorizationMonoid.radical, Polynomial.map_prod]
    exact h_dvd
  have h_zero : aeval a (g - g') = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero h_rad_dvd ha
  rwa [map_sub, sub_eq_zero] at h_zero

/-- Each orbit of a permutation `τ` of a finite type has a representative `r a`, and the position
`j a` of `a` on its orbit, counted from `r a`, grows by one modulo the period under `τ`. -/
lemma New.exists_orbit_representatives {α : Type} [Finite α] (τ : α ≃ α) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (τ a) = r a) ∧
      (∀ a : α, j a < minimalPeriod τ (r a)) ∧
      (∀ a : α, a = τ^[j a] (r a)) ∧
      ∀ a : α, j (τ a) = (j a + 1) % minimalPeriod τ (r a) := by
  let r (a : α) : α :=
    haveI : Nonempty α := ⟨a⟩
    invFun (periodicOrbit τ) (periodicOrbit τ a)
  have h_mem (a : α) : r (τ a) = r a ∧ a ∈ periodicOrbit τ (r a) := by
    simp [r, τ.injective.mem_periodicPts, invFun_eq, periodicOrbit_apply_eq]
  have h_orbit (a : α) : r (τ a) = r a ∧ ∃ j < minimalPeriod τ (r a), a = τ^[j] (r a) := by
    simpa [periodicOrbit] using h_mem a
  choose r_τ j j_lt hr using h_orbit
  refine ⟨r, j, r_τ, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_τ a]
  -- both sides are the position of `τ a` on the orbit of `r (τ a)`
  have h_iter : τ^[j (τ a)] (r (τ a)) = τ^[(j a + 1) % minimalPeriod τ (r (τ a))] (r (τ a)) := by
    rw [← hr (τ a), iterate_mod_minimalPeriod_eq, r_τ, iterate_succ_apply', ← hr a]
  exact iterate_injOn_Iio_minimalPeriod (j_lt (τ a)) (Nat.mod_lt _ (j_lt (τ a)).pos) h_iter

/-- Transport along the orbits of `τ`. Let `θ a` read `B` in a star ring `A a`, with
`θ (τ a) (T b) = u (τ a) * g a (θ a b)` for units `u`. If at each `a` some `b` with `θ a b` a unit
and `y` in `Y a` make `star (θ a b) * (ι a y * θ a (T^[period of a] b))` self-adjoint, then some
`y a`, `c a` make `ι a (y a) * θ a (T b)` a unit and `star (θ a b)` times it self-adjoint, at every
`a`, whenever `θ a b = θ a (c a)` for all `a`. -/
lemma New.exists_isSelfAdjoint_along_orbits {α B : Type} [Finite α] {A Y : α → Type}
    [∀ a : α, CommRing (A a)] [∀ a : α, StarRing (A a)] [∀ a : α, Monoid (Y a)] (τ : α ≃ α)
    (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ) (g : ∀ a : α, A a →+* A (τ a))
    {u : ∀ a : α, A a} (hu : ∀ a : α, IsUnit (u a)) {T : B → B}
    (hT : ∀ (a : α) (b : B), θ (τ a) (T b) = u (τ a) * g a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod τ a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) := by
  -- With `a = τ^[j a] (r a)`, take `c a = T^[j a] (b₀ (r a))`, and the given factor at the
  -- representatives of the orbits, `1` elsewhere.
  choose y b₀ b₀_unit b₀_adj using h_period
  obtain ⟨r, j, r_τ, j_lt, hr, j_succ⟩ := exists_orbit_representatives τ
  refine ⟨fun a ↦ if j a = 0 then y a else 1, fun a ↦ T^[j a] (b₀ (r a)), fun b hb a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := τ.surjective a
  have T_unit (i : ℕ) : IsUnit (θ (τ^[i] (r a)) (T^[i] (b₀ (r a)))) := by
    induction i with
    | zero => exact b₀_unit _
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hT]
      exact (hu _).mul (ih.map _)
  have τ_eq : τ a = τ^[j a + 1] (r a) := by rw [iterate_succ_apply', ← hr]
  have T_eq : θ (τ a) (T b) = θ (τ a) (T^[j a + 1] (b₀ (r a))) := by
    rw [hT, hb, ← hT, iterate_succ_apply']
  have T_succ_unit : IsUnit (θ (τ a) (T^[j a + 1] (b₀ (r a)))) := by
    rw [τ_eq]
    exact T_unit _
  beta_reduce at hb ⊢
  rw [T_eq, hb, r_τ]
  refine ⟨(Units.isUnit _).mul T_succ_unit, ?_⟩
  obtain h_eq | h_lt := Nat.eq_or_lt_of_le (j_lt a)
  · -- `τ a` is the representative
    have hj : j (τ a) = 0 := by rw [j_succ, Nat.add_one, h_eq, Nat.mod_self]
    have h_back : τ a = r a := by rw [τ_eq, Nat.add_one, h_eq, iterate_minimalPeriod]
    rw [ite_eq_left hj, hj, Nat.add_one, h_eq, h_back]
    exact b₀_adj (r a)
  · -- elsewhere the element has the form `star t * t`
    have hj : j (τ a) = j a + 1 := by rw [j_succ, Nat.mod_eq_of_lt h_lt]
    rw [hj, ite_eq_right (Nat.succ_ne_zero _), map_one, Units.val_one, one_mul]
    exact .star_mul_self _

/-- An automorphism of `E'[X] / (q)` that extends `σ` and fixes the root has the prime order
of `σ`. -/
lemma New.orderOf_eq_of_semiconj {E E' : Type} [Field E] [Field E'] [Algebra E E'] {p : ℕ}
    (hp : p.Prime) {σ : Gal(E'/E)} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {q : E'[X]}
    [Fact (Irreducible q)] {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Semiconj (of q) σ g)
    (hg_root : g (root q) = root q) : orderOf g = p := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have g_pow : g ^ p = 1 := by
    apply coe_toAlgHom_injective
    ext
    · simp [← coe_pow σ, ← hg.iterate_right p _, hσ_pow]
    · simp [iterate_fixed hg_root]
  have g_ne : g ≠ 1 := by
    intro h_one
    apply hσ
    ext x
    have h_of : of q (σ x) = of q x := by simpa [h_one] using hg x
    exact coe_injective' h_of
  exact orderOf_eq_prime g_pow g_ne

/-- If `γ * N(γ)ᴴ = N(γ)` and `v(γ)` inverts `γ`, the same relation holds for the polynomial `N`
up to nilpotents modulo the characteristic polynomial of `γ`. -/
lemma New.IsRootQuotient.charpoly_dvd_pow {R n : Type} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {γ : U (1 : Matrix n n R)} {v N : R[X]}
    (hv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1)
    (hN : IsRootQuotient γ N (γ : Matrix n n R)) :
    (γ : Matrix n n R).charpoly ∣ (X * (N.map conj).comp v - N) ^ Fintype.card n := by
  let D : R[X] := X * (N.map conj).comp v - N
  have h_vanish : aeval (γ : Matrix n n R) D = 0 := by
    rw [map_sub, map_mul, aeval_X, ← U.conjTranspose_aeval hv, hN, sub_self]
  -- `charpoly γ` divides `(charpoly D(γ)).comp D`, and `charpoly 0 = X ^ Fintype.card n`
  have h_dvd : (γ : Matrix n n R).charpoly ∣ (aeval (γ : Matrix n n R) D).charpoly.comp D :=
    charpoly_dvd_charpoly_aeval_comp D
  rwa [h_vanish, charpoly_zero, X_pow_comp] at h_dvd

/-- Let the maps `θ i` detect equality of values at `γ`, and let `β` represent both the adjoint at
`γ` and `star` under each `θ i`. If `x` has an inverse `x'` and `star c * x` is self-adjoint
under every `θ i`, then `x(γ)` is invertible, and every `a` with `a * x(γ)ᴴ = x(γ)` also has
`a * c(γ)ᴴ = c(γ)`. -/
lemma New.isUnit_and_isRootQuotient_of_isSelfAdjoint {R n ι : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {A : ι → Type} [∀ i : ι, CommRing (A i)]
    [∀ i : ι, StarRing (A i)] [∀ i : ι, Algebra R (A i)] {γ : U (1 : Matrix n n R)}
    (θ : ∀ i : ι, R[X] →ₐ[R] A i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i : ι, θ i f = θ i f') →
      aeval (γ : Matrix n n R) f = aeval (γ : Matrix n n R) f')
    {β : R[X] → R[X]}
    (hβ_adjoint : ∀ f : R[X], (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R) (β f))
    (hβ_star : ∀ (i : ι) (f : R[X]), θ i (β f) = star (θ i f)) {x x' c : R[X]}
    (h_inv : ∀ i : ι, θ i x * θ i x' = 1)
    (h_adj : ∀ i : ι, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval (γ : Matrix n n R) x) ∧
      ∀ a : Matrix n n R, IsRootQuotient γ x a → IsRootQuotient γ c a := by
  have h_inv_glued : aeval (γ : Matrix n n R) (x * x') = aeval (γ : Matrix n n R) (1 : R[X]) := by
    refine h_glue fun i ↦ ?_
    rw [map_mul, h_inv, map_one]
  have h_inv_γ : aeval (γ : Matrix n n R) x * aeval (γ : Matrix n n R) x' = 1 := by
    rwa [map_mul, map_one] at h_inv_glued
  refine ⟨.of_mul_eq_one _ h_inv_γ, fun a ha ↦ ?_⟩
  have β_eq : aeval (γ : Matrix n n R) (β c) = aeval (γ : Matrix n n R) (β x * (c * x')) := by
    refine h_glue fun i ↦ ?_
    have h_swap : star (θ i x) * θ i c = star (θ i c) * θ i x := by
      rw [← (h_adj i).star_eq, star_mul, star_star]
    rw [map_mul, map_mul, hβ_star, hβ_star, ← mul_assoc, h_swap, mul_assoc, h_inv, mul_one]
  calc
    a * (aeval (γ : Matrix n n R) c)ᴴ =
        a * (aeval (γ : Matrix n n R) x)ᴴ * aeval (γ : Matrix n n R) (c * x') := by
      rw [hβ_adjoint, hβ_adjoint, β_eq, map_mul, mul_assoc]
    _ = aeval (γ : Matrix n n R) (c * (x * x')) := by rw [ha, ← map_mul, mul_left_comm]
    _ = aeval (γ : Matrix n n R) c := by
      refine h_glue fun i ↦ ?_
      rw [map_mul, map_mul, h_inv, mul_one]

/-- The complex roots of a factor `q` of the characteristic polynomial `P` of a unitary matrix over
a CM field have absolute value `1`. -/
lemma New.U.mul_star_eq_one_of_mem_roots_of_dvd {K n : Type} [Field K] [NumberField K]
    [IsCMField K] [Fintype n] [DecidableEq n] (γ : U (1 : Matrix n n K)) (φ : K →+* ℂ)
    {P q : K[X]} (hP : (γ : Matrix n n K).charpoly = P) (hq : q ∣ P) {x : ℂ}
    (hx : x ∈ (q.map φ).roots) :
    x * star x = 1 := by
  have h_root : ((γ : Matrix n n K).charpoly.map φ).IsRoot x := by
    rw [hP]
    exact (isRoot_of_mem_roots hx).dvd (map_dvd φ hq)
  exact U.mul_star_eq_one_of_isRoot_charpoly γ φ h_root

open scoped Classical in
/-- An automorphism `σ` of `E'` over `E` that fixes the nonzero polynomial `P` maps each prime
factor of `P` to a prime factor of `P`. -/
lemma New.smul_mem_primeFactors_of_smul_eq {E E' : Type} [Field E] [Field E'] [Algebra E E']
    {σ : Gal(E'/E)} {P q : E'[X]} (hP_ne : P ≠ 0) (hP_fix : σ • P = P) (hq : q ∈ primeFactors P) :
    σ • q ∈ primeFactors P := by
  have mem_fac {f : E'[X]} : f ∈ primeFactors P ↔ Irreducible f ∧ f.Monic ∧ f ∣ P :=
    mem_primeFactors.trans (Polynomial.mem_normalizedFactors_iff hP_ne)
  obtain ⟨h_irred, h_monic, h_dvd⟩ := mem_fac.mp hq
  refine mem_fac.mpr ⟨h_irred.map (toMulEquiv _ σ), ?_, ?_⟩
  · simpa [smul_eq_map] using h_monic
  · exact (_root_.map_dvd (toMulEquiv _ σ) h_dvd).trans hP_fix.dvd

/-- Let `z` be a norm root for `P` over `R` with `u = 1` (`New.IsNormRoot`), let `γ` be a unitary
matrix with characteristic polynomial `P`, and let `v' * P + v * X = 1`. Then `P` divides a power
of `X * N̄(v) - N`, where `N` is the twisted norm of `z` under `σ` and `N̄` has conjugated
coefficients. -/
lemma New.IsNormRoot.dvd_pow_of_charpoly_eq {R n : Type} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {σ : R →+* R} {p : ℕ} {D : Subgroup Rˣ} {P z : R[X]}
    (hz : IsNormRoot n σ p 1 D P z) {γ : U (1 : Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P)
    {v v' : R[X]} (hv : v' * P + v * X = 1) :
    P ∣ (X * ((twistedNorm (.map σ) p z).map conj).comp v - twistedNorm (.map σ) p z) ^
      Fintype.card n := by
  obtain ⟨-, hz_roots⟩ := hz
  obtain ⟨-, h_quot⟩ := hz_roots γ hγ
  have cayley : aeval (γ : Matrix n n R) P = 0 := by rw [← hγ, aeval_self_charpoly]
  have v_inv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1 := by
    have h_bezout : aeval (γ : Matrix n n R) (v' * P + v * X) = 1 := by rw [hv, map_one]
    simpa [cayley] using h_bezout
  have h_quot_γ : IsRootQuotient γ (twistedNorm (.map σ) p z) (γ : Matrix n n R) := by
    simpa using h_quot
  rw [← hγ]
  exact IsRootQuotient.charpoly_dvd_pow v_inv h_quot_γ

/-- Let `A` be a finite free algebra over `R` and `D` a subgroup of `Rˣ`. If `det z(M)` lies in `D`
for every square matrix `M` over `R` with `P(M) = 0`, then the norm of `z(a)` from `A` to `R` lies
in `D` for every `a` in `A` with `P(a) = 0`. -/
theorem exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem {R A : Type*} [CommRing R]
    [Nontrivial R] [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A] {P z : R[X]}
    {D : Subgroup Rˣ}
    (hz : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) R), aeval M P = 0 →
      (aeval M z).det ∈ D.toSubmonoid.map (Units.coeHom R))
    {a : A} (ha : aeval a P = 0) : ∃ d ∈ D, (d : R) = Algebra.norm R (aeval a z) := by
  -- apply the hypothesis to the matrix of multiplication by `a` in a basis of `A`
  let b : Module.Basis (Fin (Module.finrank R A)) R A := Module.finBasis R A
  have h_P : aeval (leftMulMatrix b a) P = 0 := by rw [aeval_algHom_apply, ha, map_zero]
  obtain ⟨d, hd, hd_det⟩ := hz _ (leftMulMatrix b a) h_P
  refine ⟨d, hd, ?_⟩
  rw [Algebra.norm_eq_matrix_det b, ← aeval_algHom_apply]
  exact hd_det

/-- The `i`-th power of `Polynomial.mapRingHom f` maps the coefficients by `f ^ i`. -/
theorem Polynomial.mapRingHom_pow_apply {R : Type*} [Semiring R] (f : R →+* R) (i : ℕ)
    (p : R[X]) : (mapRingHom f ^ i) p = p.map (f ^ i) := by
  induction i with
  | zero => simp [RingHom.one_def]
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, coe_mapRingHom, Polynomial.map_map,
      pow_succ', RingHom.mul_def]

/-- The finite idele of `y` in `Lˣ` is the image of `y` in the finite adeles. -/
private lemma New.coe_principalIdele {L : Type*} [Field L] [NumberField L] (y : Lˣ) :
    ((principalIdele y : (𝔸f L)ˣ) : 𝔸f L) = algebraMap L (𝔸f L) y :=
  rfl

/-- The Hasse principle at one prime factor `q`, for the step `E'/E` with character `μ` and `σ` of
prime order `p`. Here `θ` presents the adeles of the CM field `L = E'[X] / (q)` as adelic
polynomials modulo `q`, and `T c = z * σ c`. Here `θ (f̄(v)) = star (θ f)`, `θ z` is a unit with
norm in `kerCompNorm E' μ`, and `q` divides `(X * N̄(v) - N) ^ m` for the twisted norm `N` of `z`.
For `l = p`, or `l = 1` when `σ` fixes `q`, some `y` in `Lˣ` and `c` with `θ c` a unit make
`star (θ c) * (y * θ (T^[l] c))` self-adjoint. -/
private lemma New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow {E E' : Type} [Field E]
    [CMType E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] {p : ℕ}
    {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hp : p.Prime) (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {q v : E'[X]}
    [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)]
    {θ : (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q)} (hθ : θ = aeval (root q : 𝔸f (AdjoinRoot q)))
    (hθ_surj : Surjective θ)
    (hθ_dvd : ∀ f : (𝔸f E')[X], q.map (algebraMap E' (𝔸f E')) ∣ f → θ f = 0)
    (hθ_star : ∀ f : (𝔸f E')[X],
      θ ((f.map conj).comp (v.map (algebraMap E' (𝔸f E')))) = star (θ f))
    {z : (𝔸f E')[X]} (hz_unit : IsUnit (θ z))
    (hz_norm : ∃ d ∈ kerCompNorm E' μ, d.val = Algebra.norm (𝔸f E') (θ z))
    {T : (𝔸f E')[X] → (𝔸f E')[X]}
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c) {m : ℕ}
    (h_dvd : q.map (algebraMap E' (𝔸f E')) ∣
      (X * ((twistedNorm (.map (adeleMap σ)) p z).map conj).comp
        (v.map (algebraMap E' (𝔸f E'))) - twistedNorm (.map (adeleMap σ)) p z) ^ m)
    {l : ℕ} (hl : σ • q = q ∧ l = 1 ∨ l = p) :
    ∃ (y : (AdjoinRoot q)ˣ) (c : (𝔸f E')[X]), IsUnit (θ c) ∧
      IsSelfAdjoint (star (θ c) * ((principalIdele y).val * θ (T^[l] c))) := by
  -- the twisted norm `N` of `z` is `T^[p] 1`
  have norm_eq : T^[p] 1 = twistedNorm (.map (adeleMap σ)) p z := by
    rw [hT, iterate_mul_apply, map_one, mul_one, twistedNorm_map_eq_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Polynomial.mapRingHom_pow_apply _ i z
  -- the adeles of `L` have no nilpotents, so `N = root * star N` holds in them
  have h_reduced : IsReduced (𝔸f (AdjoinRoot q)) :=
    isReduced_of_injective (RingHom.pi (evalAt (E := AdjoinRoot q))) DFunLike.coe_injective
  have θ_X : θ X = root q := by rw [hθ, aeval_X]
  set D : (𝔸f E')[X] :=
    X * ((T^[p] 1).map conj).comp (v.map (algebraMap E' (𝔸f E'))) - T^[p] 1 with hD
  have h_pow : θ D ^ m = 0 := by
    rw [← map_pow, hD, norm_eq]
    exact hθ_dvd _ h_dvd
  have h_zero : θ D = 0 := IsNilpotent.eq_zero ⟨m, h_pow⟩
  have h_norm : root q * star (θ (T^[p] 1)) = θ (T^[p] 1) := by
    rwa [hD, map_sub, map_mul, θ_X, hθ_star, sub_eq_zero] at h_zero
  obtain ⟨h_fix, rfl⟩ | rfl := hl
  · -- `σ` fixes `q`: it extends to an automorphism `g` of `L` of order `p` that fixes the root,
    -- and the Hasse principle for `g` applies to the idele `θ z`
    rw [smul_eq_map E' σ] at h_fix
    let g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q := mapAlgEquiv σ q q (.of_eq h_fix)
    have g_conj : Semiconj (of q) σ g := by simp [g, Semiconj]
    have g_root : g (root q) = root q := by simp [g]
    have g_ord : orderOf g = p := orderOf_eq_of_semiconj hp hσ_pow hσ g_conj g_root
    obtain ⟨d, hd, hd_norm⟩ := hz_norm
    -- the norm of `θ z` from `L` to `E` is that of `d` from `E'` to `E`
    have h_norm_eq : Units.map (adeleNorm E (AdjoinRoot q)) hz_unit.unit =
        Units.map (adeleNorm E E') d := by
      ext
      simp [hd_norm]
    have z_mem : hz_unit.unit ∈ kerCompNorm (AdjoinRoot q) μ := (congrArg μ h_norm_eq).trans hd
    have T_conj : Semiconj θ T fun a ↦ θ z * adeleMap g a := by
      intro f
      simp [hθ, hT, g, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
    have T_iterate : θ (T^[p] 1) = ∏ i ∈ Finset.range (orderOf g),
        adeleMap (↑(g ^ i) : AdjoinRoot q →+* AdjoinRoot q) (θ z) := by
      rw [g_ord, T_conj.iterate_right p 1, map_one, iterate_mul_apply, map_one, mul_one]
      simp only [adeleMap_gal_pow]
    set N : 𝔸f (AdjoinRoot q) := ∏ i ∈ Finset.range (orderOf g),
      adeleMap (↑(g ^ i) : AdjoinRoot q →+* AdjoinRoot q) (hz_unit.unit : 𝔸f (AdjoinRoot q))
      with hN
    have h_prod : N = (root q : 𝔸f (AdjoinRoot q)) * star N := by
      rw [hN, IsUnit.unit_spec, ← T_iterate]
      exact h_norm.symm
    obtain ⟨y, c, hc, h_adj⟩ :=
      hμ.exists_isSelfAdjoint_of_mem_kerCompNorm g_root adjoinRoot_eq_top _ z_mem h_prod
    obtain ⟨c, rfl⟩ := hθ_surj c
    refine ⟨y, c, hc, ?_⟩
    have h_eq : (principalIdele y).val * θ (T^[1] c) =
        (principalIdele y * hz_unit.unit).val * adeleMap g (θ c) := by
      rw [iterate_one, T_conj c, Units.val_mul, IsUnit.unit_spec, mul_assoc]
    rw [h_eq]
    exact h_adj
  · -- `l = p`, and `θ (T^[p] 1)` is the norm `N`: take `c = 1`, and `y` from `N = root * star N`
    -- alone
    obtain ⟨y, hy⟩ := exists_isSelfAdjoint_principalIdele_mul _ h_norm.symm
    refine ⟨y, 1, by simp, ?_⟩
    rw [map_one, star_one, one_mul]
    exact hy

open scoped Classical in
/-- Transport along the orbits of `σ` (as `τ` on the prime factors `q` of `P`). `θ q` evaluates at
the root of `q` in `𝔸f (E'[X] / (q))`, and `T c = z * σ c` with all `θ q z` units. If at each `q`
some unit `y` and `c` with `θ q c` a unit make `star (θ q c) * (y * θ q (T^[period of q] c))`
self-adjoint, then some `y q`, `c₀ q` make `y q * θ q (T c)` a unit and `star (θ q c)` times it
self-adjoint at all `q`, for every `c` with `θ q c = θ q (c₀ q)` for all `q`. -/
private lemma New.exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod {E E' : Type}
    [Field E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] {P : E'[X]}
    [∀ q : primeFactors P, Fact (Irreducible q.val)]
    [∀ q : primeFactors P, IsCMField (AdjoinRoot q.val)]
    (θ : ∀ q : primeFactors P, (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val))
    (hθ : ∀ q : primeFactors P, θ q = aeval (root q.val : 𝔸f (AdjoinRoot q.val)))
    {σ : Gal(E'/E)} (τ : primeFactors P ≃ primeFactors P)
    (hτ : ∀ q : primeFactors P, σ • q.val = (τ q).val)
    {z : (𝔸f E')[X]} (hz_unit : ∀ q : primeFactors P, IsUnit (θ q z)) {T : (𝔸f E')[X] → (𝔸f E')[X]}
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c)
    (h_hasse : ∀ q : primeFactors P, ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]),
      IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c)))) :
    ∃ (y : ∀ q : primeFactors P, (AdjoinRoot q.val)ˣ) (c₀ : primeFactors P → (𝔸f E')[X]),
      ∀ c : (𝔸f E')[X], (∀ q : primeFactors P, θ q c = θ q (c₀ q)) → ∀ q : primeFactors P,
        IsUnit ((principalIdele (y q)).val * θ q (T c)) ∧
          IsSelfAdjoint (star (θ q c) * ((principalIdele (y q)).val * θ q (T c))) := by
  -- `σ` induces `g q : L q ≃ L (τ q)`, which carries `T` to a twisted multiplication by `z`
  have τ_map (q : primeFactors P) : Associated (q.val.map σ) (τ q).val := by
    have h_smul : σ • q.val = (τ q).val := hτ q
    rw [smul_eq_map E' σ] at h_smul
    exact .of_eq h_smul
  let g (q : primeFactors P) : AdjoinRoot q.val ≃ₐ[E] AdjoinRoot (τ q).val :=
    mapAlgEquiv σ q (τ q) (τ_map q)
  have θ_T (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ (τ q) (T f) = θ (τ q) z * adeleMap (g q) (θ q f) := by
    simp [hθ, g, hT, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
  exact exists_isSelfAdjoint_along_orbits τ (fun q f ↦ θ q f) (fun _ ↦ principalIdele)
    (fun q ↦ adeleMap (g q)) hz_unit θ_T h_hasse

open scoped Classical in
/-- From solutions on the orbits to one global solution: transport along the orbits of `σ`, which
permutes the prime factors `q` of `P` as `τ`, then glue by the Chinese remainder theorem. Here
`v * X ≡ 1` mod `P`, and `θ q` presents the adeles of `E'[X] / (q)` as adelic polynomials modulo
`q`. Also `z` is a unit mod each `q` and `T c = z * σ c`. For each `q`, some unit `y` of `E'[X]/(q)`
and some `c` that is a unit mod `q` make `star c · y · T^[k] c` self-adjoint mod `q`, where `k` is
the length of the `τ`-orbit of `q`. Then some `w` over `E'` and adelic `c` make `x = w * T c`
satisfy, at each adelic unitary `γ` killed by the radical of `P`: `x(γ)` is a unit, and
`a * x(γ)ᴴ = x(γ)` implies `a * c(γ)ᴴ = c(γ)`. -/
private lemma New.exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint {E E' n : Type} [Field E]
    [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n]
    {P v v' : E'[X]} (hv : v' * P + v * X = 1) [∀ q : primeFactors P, Fact (Irreducible q.val)]
    [∀ q : primeFactors P, IsCMField (AdjoinRoot q.val)]
    (θ : ∀ q : primeFactors P, (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val))
    (hθ : ∀ q : primeFactors P, θ q = aeval (root q.val : 𝔸f (AdjoinRoot q.val)))
    (hθ_surj : ∀ q : primeFactors P, Surjective (θ q))
    (hθ_ker : ∀ (q : primeFactors P) (f : (𝔸f E')[X]),
      θ q f = 0 ↔ q.val.map (algebraMap E' (𝔸f E')) ∣ f)
    (hθ_rat : ∀ (q : primeFactors P) (f : E'[X]),
      θ q (f.map (algebraMap E' (𝔸f E'))) = AdjoinRoot.mk q.val f)
    (hθ_star : ∀ (q : primeFactors P) (f : (𝔸f E')[X]),
      θ q ((f.map conj).comp (v.map (algebraMap E' (𝔸f E')))) = star (θ q f))
    {σ : Gal(E'/E)} (τ : primeFactors P ≃ primeFactors P)
    (hτ : ∀ q : primeFactors P, σ • q.val = (τ q).val)
    {z : (𝔸f E')[X]} (hz_unit : ∀ q : primeFactors P, IsUnit (θ q z)) (T : (𝔸f E')[X] → (𝔸f E')[X])
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c)
    (h_hasse : ∀ q : primeFactors P, ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]),
      IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c)))) :
    ∃ (w : E'[X]) (c : (𝔸f E')[X]), ∀ γ : Gf E' n,
      aeval γ.val.val ((radical P).map (algebraMap E' (𝔸f E'))) = 0 →
      IsUnit (aeval γ.val.val (w.map (algebraMap E' (𝔸f E')) * T c)) ∧
        ∀ a : Matrix n n (𝔸f E'), IsRootQuotient γ (w.map (algebraMap E' (𝔸f E')) * T c) a →
          IsRootQuotient γ c a := by
  -- transport along the orbits of `τ`
  obtain ⟨y, c₀, h_local⟩ :=
    exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod θ hθ τ hτ hz_unit hT h_hasse
  -- choose `c` and `w` by the Chinese remainder theorem, and an inverse `x'` of `x` modulo each `q`
  obtain ⟨c, hc⟩ : ∃ c : (𝔸f E')[X], ∀ q : primeFactors P,
      q.val.map (algebraMap E' (𝔸f E')) ∣ c - c₀ q :=
    exists_forall_map_dvd_sub (algebraMap E' (𝔸f E')) P c₀
  obtain ⟨w, hw⟩ : ∃ w : E'[X], ∀ q : primeFactors P,
      q.val.map (RingHom.id E') ∣ w - (y q).val.out :=
    exists_forall_map_dvd_sub (RingHom.id E') P fun q ↦ (y q).val.out
  refine ⟨w, c, fun γ hγ ↦ ?_⟩
  set x : (𝔸f E')[X] := w.map (algebraMap E' (𝔸f E')) * T c with hx
  obtain ⟨x', hx'⟩ : ∃ x' : (𝔸f E')[X], ∀ q : primeFactors P,
      q.val.map (algebraMap E' (𝔸f E')) ∣ x' - surjInv (hθ_surj q) (θ q x)⁻¹ʳ :=
    exists_forall_map_dvd_sub (algebraMap E' (𝔸f E')) P fun q ↦ surjInv (hθ_surj q) (θ q x)⁻¹ʳ
  -- read the congruences modulo `q` as equalities in `AdjoinRoot q.val` and its adeles
  have hc_eq (q : primeFactors P) : θ q c = θ q (c₀ q) := by
    simpa only [← hθ_ker, map_sub, sub_eq_zero] using hc q
  have hw_eq (q : primeFactors P) : AdjoinRoot.mk q.val w = (y q).val := by
    have h_mk : AdjoinRoot.mk q.val w = AdjoinRoot.mk q.val (y q).val.out := by
      simpa only [Polynomial.map_id, ← mk_eq_mk] using hw q
    exact h_mk.trans (Quot.out_eq _)
  have hx'_eq (q : primeFactors P) : θ q x' = (θ q x)⁻¹ʳ := by
    simpa only [← hθ_ker, map_sub, sub_eq_zero, surjInv_eq] using hx' q
  have local_prop (q : primeFactors P) :
      IsUnit (θ q x) ∧ IsSelfAdjoint (star (θ q c) * θ q x) := by
    have θ_x : θ q x = (principalIdele (y q)).val * θ q (T c) := by
      rw [hx, map_mul, hθ_rat, hw_eq, coe_principalIdele]
    rw [θ_x]
    exact h_local c hc_eq q
  choose x_unit x_adj using local_prop
  -- an identity under all `θ q` holds modulo the radical of `P`, hence at `γ`
  have glue {f f' : (𝔸f E')[X]} (h_eq : ∀ q : primeFactors P, θ q f = θ q f') :
      aeval γ.val.val f = aeval γ.val.val f' := by
    refine aeval_eq_of_forall_map_dvd_sub _ hγ fun q hq ↦ (hθ_ker ⟨q, hq⟩ _).mp ?_
    rw [map_sub, h_eq, sub_self]
  -- `P` is a multiple of its radical, so `γ` is a root of `P`
  have hγP : aeval γ.val.val (P.map (algebraMap E' (𝔸f E'))) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.map_dvd _ (radical_dvd_self (a := P))) hγ
  -- `v` inverts `X` modulo `P`, so `f ↦ f̄(v)` represents the adjoint at `γ`
  have v_inv : aeval γ.val.val (v.map (algebraMap E' (𝔸f E'))) * γ.val.val = 1 := by
    have h_bezout : aeval γ.val.val ((v' * P + v * X).map (algebraMap E' (𝔸f E'))) = 1 := by
      rw [hv, Polynomial.map_one, map_one]
    simpa [hγP] using h_bezout
  have h_inv (q : primeFactors P) : θ q x * θ q x' = 1 := by
    rw [hx'_eq, mul_inverse_cancel _ (x_unit q)]
  exact isUnit_and_isRootQuotient_of_isSelfAdjoint θ glue (U.conjTranspose_aeval v_inv) hθ_star
    h_inv x_adj

open scoped Classical in
/-- Let `E'/E` be a step with character `μ`, `σ ≠ 1` with `σ ^ p = 1`, `p` prime, `P` the `σ`-fixed
characteristic polynomial of a unitary matrix over `E'`, and `z` a norm root for `P` (its twisted
norm `N` has `γ * N(γ)ᴴ = N(γ)` at adelic unitary `γ` with charpoly `P`;
`det z(A) ∈ kerCompNorm E' μ` if `P(A) = 0`). Then some `w` over `E'` and adelic `c` make
`x = w * z * σ c` satisfy, at each `γ` killed by the radical of `P`: `x(γ)` is a unit, and
`a * x(γ)ᴴ = x(γ)` gives `a * c(γ)ᴴ = c(γ)`. -/
lemma New.exists_global_root {E E' n : Type} [Field E] [CMType E] [Field E'] [NumberField E']
    [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n] {p : ℕ} {μ : (𝔸f E)ˣ →* ℂˣ}
    [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hp : p.Prime) (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {P : E'[X]}
    (hP : ∃ γ' : U (1 : Matrix n n E'), γ'.val.val.charpoly = P) (hP_fix : σ • P = P)
    {z : (𝔸f E')[X]}
    (hz : IsNormRoot n (adeleMap σ) p 1 (kerCompNorm E' μ) (P.map (algebraMap E' (𝔸f E'))) z) :
    ∃ (w : E'[X]) (c : (𝔸f E')[X]),
      let x : (𝔸f E')[X] := w.map (algebraMap E' (𝔸f E')) * (z * c.map (adeleMap σ))
      ∀ γ : Gf E' n,
        aeval γ.val.val ((UniqueFactorizationMonoid.radical P).map (algebraMap E' (𝔸f E'))) = 0 →
        IsUnit (aeval γ.val.val x) ∧
          ∀ a : Matrix n n (𝔸f E'), IsRootQuotient γ x a → IsRootQuotient γ c a := by
  -- Work in the CM fields `L q = E'[X] / (q)` for the prime factors `q` of `P`, permuted by `σ`.
  -- At each `q` the Hasse principle gives a rational `y` and an adelic `c` making
  -- `y * T^[period] c / c` invariant under conjugation; transport these along the orbits of `σ`,
  -- and glue by the Chinese remainder theorem.
  obtain ⟨γ', hγ'⟩ := hP
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let k : E' →+* 𝔸f E' := algebraMap E' (𝔸f E')
  let T (c : (𝔸f E')[X]) : (𝔸f E')[X] := z * mapRingHom (adeleMap σ.toRingHom) c
  -- `γ₀`, the image of `γ'`, is an adelic unitary element with characteristic polynomial `P`
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Gf E' n, γ₀.val.val.charpoly = P.map k :=
    ⟨U.map k (fun x : E' ↦ (star_algebraMap_finAdele x).symm) (one_map_ringHom k) γ',
      (charpoly_map γ'.val.val k).trans (congrArg (Polynomial.map k) hγ')⟩
  -- `γ'` is invertible, so `v' * P + v * X = 1` for some `v'` and `v`
  obtain ⟨v', v, hv⟩ : IsCoprime P X := by
    rw [← hγ']
    exact isUnit_aeval_iff_isCoprime.mp (by simp)
  have P_ne : P ≠ 0 := by
    rw [← hγ']
    exact (charpoly_monic _).ne_zero
  have fac (q : primeFactors P) : Fact (Irreducible q.val) ∧ q.val.Monic ∧ q.val ∣ P := by
    have h_mem : q.val ∈ normalizedFactors P := mem_primeFactors.mp q.property
    exact ((Polynomial.mem_normalizedFactors_iff P_ne).mp h_mem).imp_left Fact.mk
  choose irred monic dvd_P using fac
  -- `σ` permutes the prime factors of `P`
  let τ : primeFactors P ≃ primeFactors P :=
    (toPerm σ).subtypePermOfFintype fun q hq ↦ smul_mem_primeFactors_of_smul_eq P_ne hP_fix hq
  -- the twisted norm `N` of `z` has `N = X * N̄(v)` at `γ₀`; `P` divides a power of the difference
  have hv_map : v'.map k * P.map k + v.map k * X = 1 := by
    simpa using congrArg (Polynomial.map k) hv
  have norm_dvd : P.map k ∣ (X * ((twistedNorm (.map (adeleMap σ)) p z).map conj).comp (v.map k) -
      twistedNorm (.map (adeleMap σ)) p z) ^ Fintype.card n :=
    IsNormRoot.dvd_pow_of_charpoly_eq hz hγ₀ hv_map
  -- the roots of `P` have absolute value `1`, so each `L q` is a CM field
  have unit_root (q : primeFactors P) (φ : E' →+* ℂ) (x : ℂ) (hx : x ∈ (q.val.map φ).roots) :
      x * star x = ((1 : ℚ) : ℂ) := by
    exact_mod_cast U.mul_star_eq_one_of_mem_roots_of_dvd γ' φ hγ' (dvd_P q) hx
  -- `θ q` is evaluation at the root of `q`, an adele of `L q`; it presents the adeles of `L q` as
  -- the adelic polynomials modulo `q`
  let θ (q : primeFactors P) : (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val) :=
    aeval (root q.val : 𝔸f (AdjoinRoot q.val))
  have h_presentation (q : primeFactors P) : ∃ _ : IsCMField (AdjoinRoot q.val),
      root q.val * star (root q.val) = ((1 : ℚ) : AdjoinRoot q.val) ∧
      IsFinAdelePresentation q.val (θ q) :=
    adjoinRoot_cm_presentation (monic q) (unit_root q)
  choose isCM root_star θ_presents using h_presentation
  have surj (q : primeFactors P) : Surjective (θ q) := (θ_presents q).surjective
  have ker (q : primeFactors P) (f : (𝔸f E')[X]) : θ q f = 0 ↔ q.val.map k ∣ f :=
    (θ_presents q).eq_zero_iff f
  have θ_rat (q : primeFactors P) (f : E'[X]) : θ q (f.map k) = mk q.val f :=
    (θ_presents q).apply_map f
  have θ_comp_v_eq_star (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ q ((f.map conj).comp (v.map k)) = star (θ q f) := by
    have h_bezout : mk q.val (v' * P + v * X) = 1 := by rw [hv, map_one]
    have h_inv : mk q.val v * root q.val = 1 := by
      simpa [mk_eq_zero.mpr (dvd_P q)] using h_bezout
    have h_star : root q.val * star (root q.val) = 1 := by simpa using root_star q
    exact (θ_presents q).apply_map_conj_comp (left_inv_eq_right_inv h_inv h_star) f
  -- `θ q z` is an idele of `L q` whose norm to the ideles of `E'` lies in `kerCompNorm E' μ`
  have z_norm (q : primeFactors P) :
      ∃ d ∈ kerCompNorm E' μ, d.val = Algebra.norm (𝔸f E') (θ q z) := by
    obtain ⟨-, hz_roots⟩ := hz
    obtain ⟨h_det, -⟩ := hz_roots γ₀ hγ₀
    exact exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem h_det
      ((ker q _).mpr (map_dvd k (dvd_P q)))
  have z_unit (q : primeFactors P) : IsUnit (θ q z) := by
    obtain ⟨d, -, hd_norm⟩ := z_norm q
    exact lmul_isUnit_iff.mp ((LinearMap.isUnit_iff_isUnit_det _).mpr ⟨d, hd_norm⟩)
  -- the Hasse principle at `q`, for `T` iterated once round the orbit of `q`
  have hasse (q : primeFactors P) : ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]), IsUnit (θ q c) ∧
      IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c))) := by
    have τ_pow : (τ ^ p) q = q := by simp [τ, ← toPermHom_apply, ← map_pow, hσ_pow]
    have h_period : σ • q.val = q.val ∧ minimalPeriod τ q = 1 ∨ minimalPeriod τ q = p := by
      obtain h_fix | h_move := eq_or_ne (τ q) q
      · exact .inl ⟨congrArg Subtype.val h_fix, minimalPeriod_eq_one_iff_isFixedPt.mpr h_fix⟩
      · exact .inr (minimalPeriod_eq_prime τ_pow h_move)
    exact IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow hp hσ_pow hσ rfl (surj q)
      (fun f hf ↦ (ker q f).mpr hf) (θ_comp_v_eq_star q) (z_unit q) (z_norm q) rfl
      ((map_dvd k (dvd_P q)).trans norm_dvd) h_period
  -- transport along the orbits of `τ`, and glue by the Chinese remainder theorem
  exact exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint (n := n) hv θ (fun _ ↦ rfl) surj
    ker θ_rat θ_comp_v_eq_star τ (fun _ ↦ rfl) z_unit T rfl hasse

end GlobalRoot

end GrhPort0

-- Lib.Shimura.TraceFormula.DefiniteTrace
section GrhPort1

/-!
# Trace formula for algebraic forms, finiteness of signed frame classes, the definite side

This file gives a trace formula for a Hecke operator on a finite-dimensional space of algebraic
forms, computed from class representatives with weights. It also shows that only finitely many
double cosets GL_n(E) x (GU ∩ V), with V an open subgroup, contain a signed frame. These results
serve the definite side of the comparison of traces. There the trace of a regular Hecke element on
forms supported on definite frames is written as a sum over orbits of triples.

## Main definitions and results

* `New.trace_eq_weighted_sum`: the trace of the twisted Hecke operator `T` on a finite-dimensional
  space of algebraic forms, from representatives `r i` with weights `w i`.
* `New.Variety.finite_isSignedFrame_classes`: for an open subgroup V, only finitely many double
  cosets GL_n(E) x (GU ∩ V) contain a signed frame.
* `New.Variety.definiteForms`: the forms with values in a representation `ξ` of `GL n E` that
  are left `GL n E`-equivariant, vanish off the definite frames and are right invariant under the
  level.
* `New.Variety.definiteForms.rep`: the action of the Hecke algebra `New.Variety.heckeAlgebra` on it.
* `New.Variety.finite_definiteForms`, `New.Variety.finite_support_countTerm_definite`,
  `New.Variety.trace_definiteForms_eq_finsum_countTerm`: finite dimension, finite support and the
  trace formula.

Notions from other files:
* `New.levelSpace π K`: The vectors fixed by the subgroup `K` under the representation `π`; here
  `π` is `New.rightRegular`, the action of `G` on functions `G → W` by right translation.
* `New.Variety.GU`: The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some
  rational `c > 0` and unit `ε` of `Ẑ`, that is, the frames of the forms `c • 1`.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.IsRegularHecke`: a(x⁻¹y⁻¹xK) ≠ 0 forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## Trace of a Hecke operator from weighted class representatives

The identity of a space `M` of equivariant forms is written as a weighted sum of maps that factor
through `W` by evaluation at representatives `r i`; the trace then moves over to `W`.
-/

section TraceFormula

open Function LinearMap New Finset Variety

/-- Let `S g` be finite sets of elements of `Γ` with `γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K`, empty for
`g ∈ D`. Then for every `v ∈ W` the function `g ↦ ∑ γ ∈ S g, ρ γ v` is equivariant along `e`
(it lies in `ρ.coindV e`), vanishes on `D` and is right `K`-invariant. -/
private lemma New.pi_sum_apply_mem_coindV_inf_levelSpace {A G Γ W : Type*} [Field A] [Group G]
    [Group Γ] [AddCommGroup W] [Module A W] {e : Γ →* G} {ρ : Representation A Γ W}
    {K : Subgroup G} {D : Set G} (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K) (h_empty : ∀ g ∈ D, S g = ∅)
    (v : W) :
    LinearMap.pi (fun g : G ↦ ∑ γ ∈ S g, ρ γ) v ∈
      ρ.coindV e ⊓ Submodule.pi D ⊥ ⊓ levelSpace (rightRegular A G W) K := by
  -- equivariance: multiplication by `γ⁻¹` matches `S (e γ * g)` with `S g`
  have equivariant (γ : Γ) (g : G) : ∑ δ ∈ S (e γ * g), ρ δ v = ∑ δ ∈ S g, ρ γ (ρ δ v) :=
    Finset.sum_equiv (.mulLeft γ⁻¹) (by simp [h_mem_S, mul_assoc]) (by simp)
  have invariant (k : K) (g : G) : S (g * k) = S g := by
    ext γ
    simp [h_mem_S, mul_assoc, mul_mem_cancel_left]
  refine ⟨⟨fun γ g ↦ ?_, fun g hg ↦ ?_⟩, fun k ↦ funext fun g ↦ ?_⟩
  · simpa using equivariant γ g
  · simp [h_empty g hg]
  · simp [invariant]

/-- The trace of one term of the trace formula `New.trace_eq_weighted_sum`. Let `J : W → M` be
linear with `ι (J v) g = ∑ γ ∈ S g, ρ γ v`, where `γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K`; let `σ` be an
automorphism of `G` preserving `K`, and let `T` send `F` to the right translate of `s ∘ F ∘ σ⁻¹` by
the group ring element `a`. Then the trace of `T ∘ J ∘ (F ↦ F r) ∘ ι` on `M` is `∑ᶠ γ, cosetFn K a
(r⁻¹ * σ (e γ) * σ r) * trace (s * ρ γ)`. Here `cosetFn K a x` is the sum of the coefficients `a g`
over the `g` with `g K = x K`. -/
private lemma New.trace_mul_comp_proj_comp_eq_finsum_cosetFn {A G Γ W M : Type*} [Field A]
    [Group G] [Group Γ] [AddCommGroup W] [Module A W] [Module.Finite A W] [AddCommGroup M]
    [Module A M] [Module.Finite A M] {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G}
    (ι : M →ₗ[A] G → W) (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K)
    {s : Module.End A W} {a : MonoidAlgebra A G} {T : Module.End A M}
    (hT : ∀ ψ : M,
      ι (T ψ) = (rightRegular A G W).asAlgebraHom a fun g : G ↦ s (ι ψ (σ.symm g)))
    (J : W →ₗ[A] M) (ι_J : ∀ (v : W) (g : G), ι (J v) g = ∑ γ ∈ S g, ρ γ v) :
    trace A M (T * J ∘ₗ proj r ∘ₗ ι) =
      ∑ᶠ γ : Γ, cosetFn K a (r⁻¹ * σ (e γ) * σ r) * trace A W (s * ρ γ) := by
  classical
  -- Moved over to `W`, the map is `v ↦ ι (T (J v)) r`, which `hT` computes.
  let S' (g : G) : Finset Γ := S (σ.symm (r * g))
  have on_W :
      (proj r ∘ₗ ι) ∘ₗ T ∘ₗ J = ∑ g ∈ a.coeff.support, ∑ γ ∈ S' g, a.coeff g • (s * ρ γ) := by
    ext v
    simp [hT, ι_J, S', asAlgebraHom_eq_sum_support, smul_sum]
  -- `γ` occurs in `S' g` exactly for the `g` of one coset, as `σ` preserves `K`.
  have mem_S' (γ : Γ) (g : G) : γ ∈ S' g ↔ (g : G ⧸ K) = (r⁻¹ * σ (e γ) * σ r : G) := by
    rw [h_mem_S, ← hσ, Subgroup.mem_comap, hσ]
    simp [QuotientGroup.eq, mul_assoc]
  calc
    trace A M ((T ∘ₗ J) ∘ₗ proj r ∘ₗ ι) = trace A W ((proj r ∘ₗ ι) ∘ₗ T ∘ₗ J) :=
      trace_comp_comm' _ _
    _ = ∑ x ∈ a.coeff.support.sigma S', a.coeff x.fst * trace A W (s * ρ x.snd) := by
      simp [on_W, sum_sigma]
    _ = ∑ᶠ γ : Γ, cosetFn K a (r⁻¹ * σ (e γ) * σ r) * trace A W (s * ρ γ) := by
      -- group the pairs `(g, γ)` by `γ`
      rw [← finsum_sum_filter fun x ↦ x.snd]
      refine finsum_congr fun γ ↦ ?_
      simp +contextual [sum_filter, sum_sigma, mem_S', cosetFn, asAlgebraHom_eq_sum_support,
        sum_mul, Finsupp.single_apply]

/-- Let `ι` identify `M` with the `F : G → W` with `F (e γ * g) = ρ γ (F g)`, zero on `D` and right
`K`-invariant; `T` sends `F` to the right translate of `s ∘ F ∘ σ⁻¹` by `a`, and `σ` preserves `K`.
For points `r i` of `G` and weights `w i` such that `S i g = {γ | e γ * r i ∈ g K}` is empty on `D`
and `∑ i, w i * #(S i g) = 1` off `D`, `M` is finite-dimensional and `tr T` is the sum over `i` of
`w i * ∑ᶠ γ, cosetFn K a ((r i)⁻¹ * σ (e γ) * σ (r i)) * tr (s * ρ γ)`; `cosetFn` = `∑ a_g [gK]`. -/
lemma New.trace_eq_weighted_sum {A G Γ W M I : Type*} [Field A] [Group G] [Group Γ]
    [AddCommGroup W] [Module A W] [Module.Finite A W] [AddCommGroup M] [Module A M] [Fintype I]
    {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G} {D : Set G}
    (ι : M →ₗ[A] G → W) (hι_injective : Injective ι)
    (hι_range : ι.range = ρ.coindV e ⊓ Submodule.pi D ⊥ ⊓ levelSpace (rightRegular A G W) K)
    (r : I → G) (w : I → A) (S : I → G → Finset Γ)
    (h_mem_S : ∀ (i : I) (g : G) (γ : Γ), γ ∈ S i g ↔ g⁻¹ * (e γ * r i) ∈ K)
    (h_empty : ∀ g ∈ D, ∀ i : I, S i g = ∅)
    (h_count : ∀ g ∉ D, ∑ i : I, w i * #(S i g) = 1)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K)
    {s : Module.End A W} {a : MonoidAlgebra A G} {T : Module.End A M}
    (hT : ∀ ψ : M,
      ι (T ψ) = (rightRegular A G W).asAlgebraHom a fun g : G ↦ s (ι ψ (σ.symm g))) :
    Module.Finite A M ∧
    trace A M T =
      ∑ i : I, w i *
        ∑ᶠ γ : Γ, cosetFn K a ((r i)⁻¹ * σ (e γ) * σ (r i)) * trace A W (s * ρ γ) := by
  classical
  -- For `v : W` the function `g ↦ ∑ γ ∈ S i g, ρ γ v` lies in `M`; call it `J i v`. The maps
  -- `ψ ↦ J i (ι ψ (r i))`, weighted by `w i`, add up to the identity of `M`. So `M` is a quotient
  -- of `I → W`, and the trace of `T` is a weighted sum of traces that can be moved over to `W`.
  have mem_range (i : I) (v : W) : pi (fun g ↦ ∑ γ ∈ S i g, ρ γ) v ∈ ι.range :=
    hι_range.ge (pi_sum_apply_mem_coindV_inf_levelSpace (r i) (S i) (h_mem_S i)
      (fun g hg ↦ h_empty g hg i) v)
  let J (i : I) : W →ₗ[A] M :=
    codRestrictOfInjective (pi fun g ↦ ∑ γ ∈ S i g, ρ γ) ι hι_injective (mem_range i)
  have ι_J (i : I) (v : W) (g : G) : ι (J i v) g = ∑ γ ∈ S i g, ρ γ v := by simp [J]
  have sum_J (ψ : M) : ∑ i, w i • J i (ι ψ (r i)) = ψ := by
    refine hι_injective (funext fun g ↦ ?_)
    obtain ⟨⟨equivariant, vanishes⟩, invariant⟩ := hι_range.le (mem_range_self ι ψ)
    -- Each `γ ∈ S i g` contributes `ρ γ (ι ψ (r i)) = ι ψ (e γ * r i) = ι ψ g`.
    have h_rho_apply_eq (i : I) (γ : Γ) (hγ : γ ∈ S i g) : ρ γ (ι ψ (r i)) = ι ψ g := by
      rw [← equivariant]
      -- right invariance under `k = g⁻¹ * (e γ * r i)`, evaluated at `g`
      simpa using congrFun (invariant ⟨g⁻¹ * (e γ * r i), (h_mem_S i g γ).mp hγ⟩) g
    calc
      ι (∑ i, w i • J i (ι ψ (r i))) g = (∑ i, w i * #(S i g)) • ι ψ g := by
        simp +contextual [ι_J, h_rho_apply_eq, sum_smul, mul_smul, Nat.cast_smul_eq_nsmul]
      _ = ι ψ g := by
        by_cases hg : g ∈ D
        · rw [show ι ψ g = 0 from vanishes g hg, smul_zero]
        · rw [h_count g hg, one_smul]
  have h_finite : Module.Finite A M :=
    .of_surjective (lsum A (fun _ : I ↦ W) A J) fun ψ ↦
      ⟨fun i ↦ w i • ι ψ (r i), by simpa using sum_J ψ⟩
  have T_eq : T = ∑ i, w i • (T * J i ∘ₗ proj (r i) ∘ₗ ι) := by
    ext ψ
    simpa using congrArg T (sum_J ψ).symm
  have trace_T : trace A M T = ∑ i, w i * trace A M (T * J i ∘ₗ proj (r i) ∘ₗ ι) := by
    conv_lhs => rw [T_eq]
    simp
  refine ⟨h_finite, trace_T.trans (sum_congr rfl fun i _ ↦ ?_)⟩
  rw [trace_mul_comp_proj_comp_eq_finsum_cosetFn ι (r i) (S i) (h_mem_S i) σ hσ hT (J i) (ι_J i)]

end TraceFormula

/-!
## Finiteness of double cosets carrying signed frames

An element `x` is a frame for a rational matrix β (`New.Variety.IsFrameFor`) if xᴴ β x is a unit of
Ẑ times the identity. `New.Variety.IsSignedFrame x ℓ` asks for such a β that is positive definite at
all infinite places other than the base place v₀ given by `CMBase E`, and such that β ℓ is positive
definite at v₀.
-/

section FiniteClasses

open Matrix ComplexOrder QuotientGroup Units DoubleCoset Set New.Core

/-- An invertible self-adjoint complex matrix `B` is congruent to a unitary one: for
`a = √|B⁻¹|`, built by the continuous functional calculus, the matrix `aᴴ B a` is unitary. -/
lemma New.Variety.exists_star_mul_mul_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (B : GL n ℂ) (hB : IsSelfAdjoint B.val) :
    ∃ a : GL n ℂ, (star a * B * a).val ∈ unitary (Matrix n n ℂ) := by
  -- The spectrum of `B` is finite, real and misses `0`, so every function on it is continuous, and
  -- `aᴴ B a` is the function `x / |x| = ±1` of `B`.
  have h_sq_one : ∀ x ∈ spectrum ℝ B.val,
      star (√|x⁻¹| * x * √|x⁻¹|) * (√|x⁻¹| * x * √|x⁻¹|) = 1 := by
    grind [star_trivial, zero_notMem_spectrum]
  have h_root_ne_zero : ∀ x ∈ spectrum ℝ B.val, √|x⁻¹| ≠ 0 := by grind [zero_notMem_spectrum]
  let a : GL n ℂ := cfcUnits (fun x : ℝ ↦ √|x⁻¹|) B h_root_ne_zero
  -- `a` is self-adjoint, so `aᴴ B a` is the function `√|x⁻¹| * x * √|x⁻¹|` of `B`.
  have h_conj_eq : (star a * B * a).val = cfc (fun x : ℝ ↦ √|x⁻¹| * x * √|x⁻¹|) B.val := by
    simp [a, star_trivial, cfc_mul, cfc_id', ← cfc_star, finite_real_spectrum.continuousOn, hB]
  exact ⟨a, by rwa [h_conj_eq, cfc_unitary_iff _ B.val]⟩

/-- There is a compact set `B` of adelic matrices such that every frame `x` for an invertible
rational form `J` (that is, `xᴴ J x` is a unit of `Ẑ` times `1`) can be completed by archimedean
components `a` to an adelic matrix `g = (a, x)` whose Gram matrix `gᴴ J g` lies in `B`. -/
private lemma New.Variety.exists_isCompact_gram_mkAdelicGL_mem (E n : Type) [Field E] [CMBase E]
    [Fintype n] [DecidableEq n] :
    ∃ B : Set (GL n (𝔸 E)), IsCompact B ∧
      ∀ (J : GL n E) (x : GL n (𝔸f E)), IsFrameFor J.val x →
        ∃ a : NumberField.InfinitePlace E → GL n ℂ,
          star (mkAdelicGL (a, x)) * .map toAdele J * mkAdelicGL (a, x) ∈ B := by
  -- `B` consists of the `g` such that `g` and `g⁻¹` have entries that are integral and of norm at
  -- most `1` at infinity.
  let box : Set (Matrix n n (𝔸 E)) :=
    (Metric.closedBall (0 : NumberField.InfinitePlace E → ℂ) 1 ×ˢ (Ô E : Set (𝔸f E))).matrix
  have h_box : IsCompact box := isCompact_closedBall_prod_integral.matrix
  refine ⟨embedProduct (Matrix n n (𝔸 E)) ⁻¹' (box ×ˢ (MulOpposite.op '' box)),
    isClosedEmbedding_embedProduct.isCompact_preimage
      (h_box.prod (h_box.image_of_continuous MulOpposite.op)), fun J x h_frame ↦ ?_⟩
  -- Choose `a` making `J` unitary. The Gram matrix is then unitary at infinity and a unit scalar
  -- at the finite places.
  have h_unitary (w : NumberField.InfinitePlace E) :
      ∃ a : GL n ℂ, star a.val * J.val.map (Φ w) * a.val ∈ unitary (Matrix n n ℂ) := by
    simpa using exists_star_mul_mul_mem_unitary (.map (Φ w) J) h_frame.isHermitian_map
  choose a ha using h_unitary
  obtain ⟨ν, hν⟩ : ∃ ν : (Ô ℚ)ˣ,
      x.valᴴ * J.val.map (algebraMap E (𝔸f E)) * x.val = finAdeleIncl ℚ E ν • 1 := h_frame
  have h_gram : star (mkAdelicGL (a, x)) * .map toAdele J * mkAdelicGL (a, x) =
      mkAdelicGL (fun w ↦ Unitary.toUnits ⟨_, ha w⟩,
        ν.map ((finAdeleIncl ℚ E).domRestrict (Ô ℚ)).toMonoidHom • 1) := by
    refine ext (matrix_ext_𝔸 (fun w ↦ ?_) ?_)
    · push_cast [Matrix.map_mul]
      rfl
    · push_cast [Matrix.map_mul]
      exact hν
  use a
  rw [h_gram]
  simp [box, matrix, ← map_inv, entry_norm_bound_of_unitary, ha, ite_mem,
    pi_norm_le_iff_of_nonneg, smul_def, Matrix.one_apply]

/-- If `r` and `y` are frames for the same rational form `β` and lie in one coset of `V`, then
`r` and `Y y`, for `Y` in `GL_n(E)`, lie in one double coset `GL_n(E) r (GU E n ⊓ V)`. -/
private lemma New.Variety.doubleCoset_mk_eq_of_isFrameFor {E n : Type} [Field E] [CMBase E]
    [Fintype n] [DecidableEq n] {V : Subgroup (GL n (𝔸f E))} {β : Matrix n n E}
    {r y : GL n (𝔸f E)} (hr : IsFrameFor β r) (hy : IsFrameFor β y)
    (h_coset : (r : GL n (𝔸f E) ⧸ V) = (y : GL n (𝔸f E) ⧸ V)) (Y : GL n E) :
    DoubleCoset.mk toFinGL.range (GU E n ⊓ V) r =
      DoubleCoset.mk toFinGL.range (GU E n ⊓ V) (toFinGL Y * y) := by
  have h_GU : r⁻¹ * y ∈ GU E n := ⟨1, one_pos, hr.mul_iff.mp (by simpa using hy)⟩
  have h_V : r⁻¹ * y ∈ V := QuotientGroup.eq.mp h_coset
  exact (DoubleCoset.eq ..).mpr ⟨toFinGL Y, ⟨Y, rfl⟩, r⁻¹ * y, ⟨h_GU, h_V⟩, by simp [mul_assoc]⟩

/-- Let `V` be an open subgroup of `GL_n(𝔸f E)`. The elements `x` that are signed frames for some
complex matrix `ℓ` (`New.Variety.IsSignedFrame`: `x` is a frame for some form `β` over `E` with
positivity conditions) lie in finitely many double cosets `GL_n(E) x (GU E n ⊓ V)`. Here `GU E n` is
the unitary similitudes `g` with `gᴴ g` a scalar finite idele of `ℚ`, and `GL_n(E)` acts on the left
through its diagonal embedding `toFinGL`. -/
lemma New.Variety.finite_isSignedFrame_classes {E n : Type} [Field E] [CMBase E] [Fintype n]
    [DecidableEq n] {V : Subgroup (GL n (𝔸f E))} (hV : V.IsOpen) :
    (DoubleCoset.mk toFinGL.range (GU E n ⊓ V) ''
      {x : GL n (𝔸f E) | ∃ ℓ : Matrix n n ℂ, IsSignedFrame x ℓ}).Finite := by
  -- Mahler's criterion moves a frame by a rational matrix so that its form lies in a finite set
  -- `F`, and the frame lies in a compact set, which meets finitely many cosets of `V`. Two frames
  -- for one form in one coset of `V` differ by an element of `GU E n ⊓ V`. `rep β q` is a frame
  -- for `β` in the coset `q`, if there is one.
  let rep (β : Matrix n n E) (q : GL n (𝔸f E) ⧸ V) : GL n (𝔸f E) :=
    Classical.epsilon fun x : GL n (𝔸f E) ↦ IsFrameFor β x ∧ (x : GL n (𝔸f E) ⧸ V) = q
  obtain ⟨B, hB, h_gram_mem⟩ := exists_isCompact_gram_mkAdelicGL_mem E n
  obtain ⟨F, C, Cf, hF, -, hCf, h_mahler⟩ := exists_isBoundedDualBasis hB
  refine (hF.image2 (fun β q ↦ ⟦rep β q⟧) (finite_quotient_image_of_isCompact hV hCf)).subset ?_
  -- `x` is a signed frame for the rational form `J₀`
  rintro _ ⟨x, ⟨_ℓ, J₀, h_frame, h_sig⟩, rfl⟩
  -- The form `J₀` is positive definite at a place `v ≠ v₀`, so it is an invertible matrix `J`.
  obtain ⟨v, hv⟩ : ∃ v : NumberField.InfinitePlace E, v ≠ v₀ := exists_ne v₀
  have h_pos : (J₀.map (Φ v)).PosDef := by simpa [hv] using h_sig v
  obtain ⟨J, rfl⟩ : IsUnit J₀ := isUnit_of_mapMatrix _ h_pos.isUnit
  -- Mahler's criterion applies to the adelic frame `g = (a, x)`, whose Gram matrix lies in `B`.
  obtain ⟨a, ha⟩ := h_gram_mem J x h_frame
  let g : GL n (𝔸 E) := mkAdelicGL (a, x)
  obtain ⟨Z, s, hZ⟩ : ∃ (Z : GL n E) (s : Finset n), IsBoundedDualBasis F C Cf J g Z s :=
    h_mahler J g ha
  -- As `Zᴴ J Z` is positive definite at `v`, no vector of `Z` is isotropic, so `s = ∅`.
  have h_conj : ((Z.val.map (Φ v))ᴴ * J.val.map (Φ v) * Z.val.map (Φ v)).PosDef :=
    (Z.map (Φ v)).isUnit.posDef_star_left_conjugate_iff.mpr h_pos
  obtain rfl : s = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi ↦ (h_conj.diag_pos (i := i)).ne' ?_
    rw [← map_conjTranspose_mul_mul (Φ v) (map_star_complex (Φ v)) Z.val J.val,
      Matrix.map_apply, hZ.isotropic i hi i hi, map_zero]
  -- With the dual basis `Y`, `y = Y⁻¹ x` lies in `Cf` and is a frame for the form `β ∈ F`, and so
  -- is the representative `r = rep β y` of its coset.
  let Y : GL n E := formDual J Z
  let β : Matrix n n E := Y.valᴴ * J.val * Y.val
  let y : GL n (𝔸f E) := toFinGL Y⁻¹ * x
  have hβ_mem : β ∈ F := by simpa [formDualOff, projectionOff] using hZ.gram_mem
  have h_finite_part : finitePartGL (Y⁻¹.map toAdele * g) = y := by aesop
  have hy_mem : y ∈ Cf := by
    rw [← h_finite_part]
    exact hZ.finitePart_mem
  have hy : IsFrameFor β y := (IsFrameFor.conj_iff y Y).mpr (by simpa [y] using h_frame)
  obtain ⟨hr, hr_coset⟩ :
      IsFrameFor β (rep β y) ∧ (rep β y : GL n (𝔸f E) ⧸ V) = (y : GL n (𝔸f E) ⧸ V) :=
    Classical.epsilon_spec (p := fun x ↦ IsFrameFor β x ∧ (x : GL n (𝔸f E) ⧸ V) = y) ⟨y, hy, rfl⟩
  -- `x = Y y`, so `x` and `r` lie in one double coset.
  refine ⟨β, hβ_mem, y, ⟨y, hy_mem, rfl⟩, ?_⟩
  have hx : x = toFinGL Y * y := by simp [y]
  rw [hx]
  exact doubleCoset_mk_eq_of_isFrameFor hr hy hr_coset Y

end FiniteClasses

/-!
## Definite forms, their Hecke action and their trace

Conventions: `New.Variety.IsSignedFrame x 1` says that `x` is a frame for a rational form that is
positive definite at every infinite place (a definite frame).
-/

section DefiniteTrace

open Set DoubleCoset Quotient Submodule

open scoped NumberField

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] (𝔑 : 𝓞 E) {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

/-- Forms on the definite frames: the functions `φ` from `GL n` of the finite adeles to `W`
such that `φ (y x) = ξ y (φ x)` for `y` in `GL n E`; `φ x = 0` unless
`New.Variety.IsSignedFrame x 1` holds, that is, unless `x` is a frame for a totally positive
definite rational form (the submodule `pi S ⊥` asks for vanishing on `S`); and `φ (x k) = φ x`
for `k` in the principal level `levelGU n 𝔑`. -/
abbrev definiteForms : Submodule ℂ (GL n (𝔸f E) → W) :=
  -- left equivariance under `GL n E`
  ξ.coindV toFinGL ⊓
    -- vanishing at every `x` that is not a definite frame
    Submodule.pi {x : GL n (𝔸f E) | ¬IsSignedFrame x 1} ⊥ ⊓
    -- right invariance under the level
    levelSpace (rightRegular ℂ (GL n (𝔸f E)) W) (levelGU n 𝔑)

/-- The action of the Hecke algebra of level `𝔑` on definite forms by right translation. Its
elements `a` are supported on `GUPlus E n`, and their coset function is left
`levelGU n 𝔑`-invariant. -/
def definiteForms.rep : Representation ℂ (heckeAlgebra n ℂ 𝔑) (definiteForms 𝔑 ξ) :=
  Representation.subrepresentation
    ((rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom.comp (heckeAlgebra n ℂ 𝔑).val).toMonoidHom
    (definiteForms 𝔑 ξ) fun a φ hφ ↦ by
      -- `a` is supported on `GUPlus E n` (`ha_span`) and its coset function is left
      -- `K`-invariant (`ha_fixed`).
      obtain ⟨ha_span, ha_fixed⟩ := a.prop
      obtain ⟨hφ_equivariant_support, hφ_level⟩ := hφ
      refine ⟨?_, ha_fixed hφ_level⟩
      -- Equivariance and support are preserved by each right translation by an element of `GUPlus`,
      -- hence by their linear combinations.
      refine (comap ((rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom.toLinearMap.flip φ)
        (ξ.coindV toFinGL ⊓ Submodule.pi {x : GL n (𝔸f E) | ¬IsSignedFrame x 1} ⊥)).span_le.mpr ?_
        ha_span
      -- `↓` rewrites the image inclusion first, before the rest unfolds.
      simp_all [↓image_subset_iff, isSignedFrame_mul_iff 1, GUPlus, mul_assoc, subset_def, ratConj]

variable (n) in
/-- The definite classes: the double cosets `GL n E \ GL n (𝔸f E) / K`, with `K = levelGU n 𝔑`,
whose chosen representative is a definite frame. -/
abbrev DefiniteClass : Type :=
  {c : DoubleCosets toFinGL.range (levelGU n 𝔑) // IsSignedFrame c.out 1}

end New.Variety

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

private lemma mem_GU_of_mem_levelGU {k : GL n (𝔸f E)} (hk : k ∈ levelGU n 𝔑) : k ∈ GU E n :=
  levelGU_le_GU hk

/-- At a neat level `𝔑` there are only finitely many definite classes. -/
lemma finite_definiteClass (hN : IsNeat n 𝔑) : Finite (DefiniteClass n 𝔑) := by
  -- The definite classes are among the classes of signed frames, which are finitely many.
  have h_classes_finite : (DoubleCoset.mk toFinGL.range (levelGU n 𝔑) ''
      {x : GL n (𝔸f E) | ∃ ℓ : Matrix n n ℂ, IsSignedFrame x ℓ}).Finite :=
    finite_isSignedFrame_classes (isOpen_congruenceGL_span hN.ne_zero)
  have h_sub : {c : DoubleCosets toFinGL.range (levelGU n 𝔑) | IsSignedFrame c.out 1} ⊆
      DoubleCoset.mk toFinGL.range (levelGU n 𝔑) ''
        {x : GL n (𝔸f E) | ∃ ℓ : Matrix n n ℂ, IsSignedFrame x ℓ} := by
    rintro c hc
    exact ⟨c.out, ⟨1, hc⟩, c.out_eq⟩
  exact (h_classes_finite.subset h_sub).to_subtype

namespace DefiniteClass

/-- The chosen representative `x_j` of the definite class `j`. -/
def frame (j : DefiniteClass n 𝔑) : GL n (𝔸f E) := j.val.out

/-- The representative of a definite class is a definite frame. -/
lemma isSignedFrame_frame (j : DefiniteClass n 𝔑) : IsSignedFrame j.frame 1 := j.property

/-- The coset `y x_j K`. -/
def coset (j : DefiniteClass n 𝔑) (y : GL n E) : GL n (𝔸f E) ⧸ levelGU n 𝔑 :=
  QuotientGroup.mk (toFinGL y * j.frame)

/-- The coset `y x_j K` is `g K` if and only if `g⁻¹ y x_j` lies in `K = levelGU n 𝔑`. -/
lemma coset_eq_mk_iff {j : DefiniteClass n 𝔑} {y : GL n E} {g : GL n (𝔸f E)} :
    j.coset y = QuotientGroup.mk g ↔ g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 :=
  eq_comm.trans QuotientGroup.eq

/-- At a neat level the coset `y x_j K` determines the class `j` and the rational matrix `y`. -/
lemma eq_and_eq_of_coset_eq (hN : IsNeat n 𝔑) {i j : DefiniteClass n 𝔑} {y z : GL n E}
    (h_coset : i.coset y = j.coset z) : i = j ∧ y = z := by
  have h_mem : i.frame⁻¹ * toFinGL (y⁻¹ * z) * j.frame ∈ levelGU n 𝔑 := by
    simpa [mul_assoc] using QuotientGroup.eq.mp h_coset
  -- By neatness only `1` fixes the coset of a definite frame.
  have h_free (γ : GL n E) (hγ : j.frame⁻¹ * toFinGL γ * j.frame ∈ levelGU n 𝔑) : γ = 1 :=
    hN.eq_one_of_mem_levelGU j.isSignedFrame_frame hγ (by simp [ratConj])
  obtain ⟨h_class, h_one⟩ : i.val = j.val ∧ y⁻¹ * z = 1 :=
    eq_and_eq_one_of_doubleCoset_rep out_eq h_free (y⁻¹ * z) h_mem
  exact ⟨Subtype.ext h_class, inv_mul_eq_one.mp h_one⟩

/-- The definite frames are the elements of the cosets `y x_j K`. -/
lemma isSignedFrame_one_iff (g : GL n (𝔸f E)) :
    IsSignedFrame g 1 ↔
      ∃ (j : DefiniteClass n 𝔑) (y : GL n E), j.coset y = QuotientGroup.mk g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, y, k, rfl⟩ := exists_eq_map_mul_rep_mul toFinGL (levelGU n 𝔑) out_eq g
    -- Here `g = y x k` with `x = c.out`; moving it by `y⁻¹` and `k⁻¹` gives `x`.
    have hc : IsSignedFrame c.out 1 := by
      simpa [mul_assoc, ratConj] using hg.mul y⁻¹ (inv_mem (mem_GU_of_mem_levelGU k.prop))
    exact ⟨⟨c, hc⟩, y, (QuotientGroup.mk_mul_of_mem _ k.prop).symm⟩
  · rintro ⟨j, y, h_coset⟩
    -- `g = y x_j k⁻¹` with `k = g⁻¹ y x_j` in the level.
    have h_mem : g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 := coset_eq_mk_iff.mp h_coset
    simpa [mul_assoc, ratConj] using
      j.isSignedFrame_frame.mul y (inv_mem (mem_GU_of_mem_levelGU h_mem))

/-- The orbit under `GL n E` of the marked triple `(x_j K, y⁻¹, μ)`. A triple is a coset of
`levelGU n 𝔑`, an element of `GL n E` and an index in `n`; `γ` sends `(x K, z, μ)` to
`(γ x K, γ z γ⁻¹, μ)`. -/
def orbit : DefiniteClass n 𝔑 × GL n E × n →
    MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) :=
  fun (j, y, μ) ↦ ⟦(QuotientGroup.mk j.frame, y⁻¹, μ)⟧

/-- At a neat level distinct triples `(j, y, μ)` give distinct orbits `orbit (j, y, μ)`. -/
lemma orbit_injective (hN : IsNeat n 𝔑) : (orbit (n := n) (𝔑 := 𝔑)).Injective := by
  rintro ⟨i, y, μ⟩ ⟨j, z, ν⟩ h_orbit
  -- `hγ` says `γ • (x_j K, z⁻¹, ν) = (x_i K, y⁻¹, μ)`.
  obtain ⟨γ, hγ⟩ := Quotient.exact h_orbit
  -- `γ` moves `x_j K` to `x_i K`, so `i = j` and `γ = 1`.
  have h_coset : j.coset γ = i.coset 1 := (congrArg Prod.fst hγ).trans (by simp [coset])
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_coset_eq hN h_coset
  have h_marks : (1 * z⁻¹ * 1⁻¹, ν) = (y⁻¹, μ) := congrArg Prod.snd hγ
  obtain ⟨rfl, rfl⟩ : z = y ∧ ν = μ := by simpa using h_marks
  rfl

variable (a : heckeAlgebra n ℂ 𝔑) (w : Polynomial E → n → ℂ)

/-- The definite term of the orbit of `(x_j K, y⁻¹, μ)`: the coefficient of `a` at `x_j⁻¹ y x_j K`
times the weight `w` at the characteristic polynomial of `y⁻¹` and `μ`. -/
lemma countTerm_orbit (j : DefiniteClass n 𝔑) (y : GL n E) (μ : n) :
    countTerm False a w (orbit (j, y, μ)) =
      heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * w (y⁻¹).val.charpoly μ := by
  simp [orbit, countTerm_mk, eigenReflection, j.isSignedFrame_frame, mul_assoc]

/-- An orbit with a nonzero definite term is the orbit of some `(x_j K, y⁻¹, μ)`. -/
lemma support_countTerm_subset_range_orbit : (countTerm False a w).support ⊆ range orbit := by
  rintro ⟨⟨x⟩, y, μ⟩ (h_ne : countTerm False a w ⟦(QuotientGroup.mk x, y, μ)⟧ ≠ 0)
  have hx : IsSignedFrame x 1 := by
    by_contra hx
    simp [countTerm_mk, eigenReflection, hx] at h_ne
  -- If `x K = γ x_j K`, then `γ⁻¹` moves the triple to one with first entry `x_j K`.
  obtain ⟨j, γ, h_coset⟩ := (isSignedFrame_one_iff (𝔑 := 𝔑) x).mp hx
  have h_mem : (toFinGL γ⁻¹ * x)⁻¹ * j.frame ∈ levelGU n 𝔑 := by
    simpa [mul_assoc] using coset_eq_mk_iff.mp h_coset
  exact ⟨(j, (γ⁻¹ * y * γ)⁻¹, μ), sound ⟨γ⁻¹, Prod.ext (QuotientGroup.eq.mpr h_mem) rfl⟩⟩

end DefiniteClass

open DefiniteClass

/-- At a neat level only finitely many orbits of triples have a nonzero definite term
`countTerm False a w` (the flag `False` selects the orbits whose frame is definite). -/
lemma finite_support_countTerm_definite (hN : IsNeat n 𝔑) (a : heckeAlgebra n ℂ 𝔑)
    (w : Polynomial E → n → ℂ) : (countTerm False a w).support.Finite := by
  have h_finite_classes : Finite (DefiniteClass n 𝔑) := finite_definiteClass hN
  -- For each `j` the cosets `x_j⁻¹ y x_j K` are distinct, so only finitely many of them lie in the
  -- finite support of `heckeCosetFn a`.
  have h_fibre (j : DefiniteClass n 𝔑) :
      {y : GL n E | heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) ≠ 0}.Finite := by
    refine (heckeCosetFn a).hasFiniteSupport.preimage fun y _ z _ hyz ↦ ?_
    have h_coset : j.coset y = j.coset z :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hyz)
    exact (eq_and_eq_of_coset_eq hN h_coset).right
  have h_triples : (orbit ⁻¹' (countTerm False a w).support).Finite := by
    refine (finite_iUnion fun j ↦ ((h_fibre j).prod finite_univ).image (Prod.mk j)).subset ?_
    rintro ⟨j, y, μ⟩ h_ne
    rw [mem_preimage, Function.mem_support, countTerm_orbit] at h_ne
    exact mem_iUnion.mpr ⟨j, (y, μ), ⟨left_ne_zero_of_mul h_ne, mem_univ μ⟩, rfl⟩
  exact finite_of_finite_preimage h_triples (support_countTerm_subset_range_orbit a w)

variable [Module.Finite ℂ W]

/-- Let `ξ` be a representation of `GL_n(E)` on a finite-dimensional complex space `W`, and let the
level `𝔑` be neat (`hN`). The definite forms are the functions `φ : GL_n(𝔸f E) → W` with
`φ(yx) = ξ(y) φ(x)` for `y ∈ GL_n(E)`, which vanish off definite frames and are right-invariant
under `K = levelGU n 𝔑`. This space is finite-dimensional, and the trace on it of a Hecke element
`a` acting by right translation equals `∑_j ∑_{y ∈ GL_n(E)} f_a(x_j⁻¹ y x_j) · tr ξ(y)`. In this sum
`j` runs over the definite classes in `GL_n(E) \ GL_n(𝔸f E) / K` with chosen representatives
`x_j = j.frame`, and `f_a = heckeCosetFn a` is the function `∑ a_g 1_{gK}` for `a = ∑ a_g [g]`. -/
lemma finite_definiteForms_and_trace_eq_finsum_definiteClass (hN : IsNeat n 𝔑)
    (a : heckeAlgebra n ℂ 𝔑) :
    Module.Finite ℂ (definiteForms 𝔑 ξ) ∧
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E),
        heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W := by
  classical
  -- This is `trace_eq_weighted_sum` with all weights equal to `1`: a definite frame `g` lies in
  -- exactly one coset `y x_j K`, and any other `g` lies in none.
  have h_finite_classes : Finite (DefiniteClass n 𝔑) := finite_definiteClass hN
  have h_fintype_classes : Fintype (DefiniteClass n 𝔑) := .ofFinite _
  have h_finite (j : DefiniteClass n 𝔑) (g : GL n (𝔸f E)) :
      {y : GL n E | j.coset y = QuotientGroup.mk g}.Finite :=
    Set.Subsingleton.finite fun y hy z hz ↦ (eq_and_eq_of_coset_eq hN (hy.trans hz.symm)).right
  let S (j : DefiniteClass n 𝔑) (g : GL n (𝔸f E)) : Finset (GL n E) := (h_finite j g).toFinset
  have h_mem_S (j : DefiniteClass n 𝔑) (g : GL n (𝔸f E)) (y : GL n E) :
      y ∈ S j g ↔ g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 := by
    simp [S, coset_eq_mk_iff]
  have h_S_eq_empty (g : GL n (𝔸f E)) (hg : ¬IsSignedFrame g 1) (j : DefiniteClass n 𝔑) :
      S j g = ∅ := by
    ext y
    simpa [S] using fun h_coset ↦ hg ((isSignedFrame_one_iff g).mpr ⟨j, y, h_coset⟩)
  have h_count (g : GL n (𝔸f E)) (hg : IsSignedFrame g 1) :
      ∑ j : DefiniteClass n 𝔑, (1 : ℂ) * (S j g).card = 1 := by
    obtain ⟨i, y, h_coset⟩ := (isSignedFrame_one_iff (𝔑 := 𝔑) g).mp hg
    have h_mem (j : DefiniteClass n 𝔑) (z : GL n E) : z ∈ S j g ↔ j = i ∧ z = y := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred, ← h_coset]
      exact ⟨eq_and_eq_of_coset_eq hN, fun ⟨hj, hz⟩ ↦ by rw [hj, hz]⟩
    have h_S (j : DefiniteClass n 𝔑) : S j g = if j = i then {y} else ∅ := by
      ext z
      by_cases hj : j = i <;> simp [h_mem, hj]
    simp [h_S, apply_ite Finset.card]
  -- The representatives are the frames `x_j`; the twists `σ` and `s` are identities.
  let σ : GL n (𝔸f E) ≃* GL n (𝔸f E) := 1
  have h_weighted : Module.Finite ℂ (definiteForms 𝔑 ξ) ∧
      (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
        ∑ j : DefiniteClass n 𝔑, 1 * ∑ᶠ y : GL n E, cosetFn (levelGU n 𝔑) a.val
          (j.frame⁻¹ * σ (toFinGL y) * σ j.frame) * (1 * ξ y).trace ℂ W :=
    trace_eq_weighted_sum (definiteForms 𝔑 ξ).subtype (subtype_injective _) (range_subtype _)
      frame (fun _ ↦ 1) S h_mem_S h_S_eq_empty (fun g hg ↦ h_count g (not_not.mp hg)) σ rfl
      fun _ ↦ rfl
  rw [finsum_eq_sum_of_fintype]
  simpa [σ] using h_weighted

/-- At a neat level the space of definite forms with values in `ξ` is finite-dimensional. -/
lemma finite_definiteForms (hN : IsNeat n 𝔑) : Module.Finite ℂ (definiteForms 𝔑 ξ) :=
  (finite_definiteForms_and_trace_eq_finsum_definiteClass ξ hN 1).left

/-- At a neat level the trace of a Hecke element `a` on the definite forms is the sum, over the
definite classes `j` and the rational matrices `y`, of `heckeCosetFn a` (the function `∑ a_g [gK]`
of `a` on cosets) at `x_j⁻¹ y x_j`, where `x_j = j.frame` is the frame of `j`, times `tr (ξ y)`. -/
lemma trace_definiteForms_eq_finsum_definiteClass (hN : IsNeat n 𝔑) (a : heckeAlgebra n ℂ 𝔑) :
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E),
        heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W :=
  (finite_definiteForms_and_trace_eq_finsum_definiteClass ξ hN a).right

/-- The trace formula on the definite side. Let `W` be finite-dimensional, `𝔑` neat and `a` a
regular Hecke element. Suppose `tr ξ(y⁻¹) = ∑ i, w P i` whenever the characteristic polynomial `P`
of `y` is separable. Then the trace of `a` on definite forms is the sum, over all orbits of triples,
of the definite terms `countTerm False a w` (the flag `False` selects definite frames). On the orbit
of `(x_j K, y⁻¹, μ)` this term is `heckeCosetFn a (x_j⁻¹ y x_j) * w (y⁻¹).charpoly μ`
(`countTerm_orbit`). -/
lemma trace_definiteForms_eq_finsum_countTerm (hN : IsNeat n 𝔑) {a : heckeAlgebra n ℂ 𝔑}
    {w : Polynomial E → n → ℂ} (ha : IsRegularHecke a)
    (hw : ∀ y : GL n E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∑ i : n, w y.val.charpoly i) :
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n),
        countTerm False a w c := by
  -- Only the orbits of the triples `(x_j K, y⁻¹, μ)` count, and these orbits are distinct.
  have h_orbits : ∑ᶠ c, countTerm False a w c =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E) (μ : n), countTerm False a w (orbit (j, y, μ)) := by
    rw [← finsum_curry₃ (fun p ↦ countTerm False a w (orbit p))
        ((finite_support_countTerm_definite hN a w).preimage (orbit_injective hN).injOn),
      ← finsum_mem_range (orbit_injective hN), finsum_mem_def,
      indicator_eq_self.mpr (support_countTerm_subset_range_orbit a w)]
  -- Either the coefficient of `a` vanishes, or `y` is regular and `hw` applies.
  have h_term (j : DefiniteClass n 𝔑) (y : GL n E) :
      heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W =
        ∑ᶠ μ : n, countTerm False a w (orbit (j, y, μ)) := by
    simp_rw [finsum_eq_sum_of_fintype, countTerm_orbit, ← Finset.mul_sum]
    by_cases h_coeff : heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) = 0
    · rw [h_coeff, zero_mul, zero_mul]
    · have h_separable : (y⁻¹).val.charpoly.Separable :=
        ha (x := j.frame) (by simpa only [invAutInFrame, inv_inv] using h_coeff)
      rw [← hw y⁻¹ h_separable, inv_inv]
  rw [trace_definiteForms_eq_finsum_definiteClass ξ hN a, h_orbits]
  simp_rw [h_term]

end New.Variety

end DefiniteTrace

end

end GrhPort1

-- Lib.GaloisRep.BaseChange.TwistedTraceIdentity
section GrhPort2

/-!
# Twisted trace identity for a step E'/E of CM fields of prime degree

The main result is `New.twisted_trace_identity`. For a step `E'/E` (`New.IsStep`) of prime degree,
it compares a `σ`-twisted trace on forms over `E'` with a trace on forms over `E`, on the definite
unitary groups of `New.stdSpace`, for matching pairs of test functions. Both sides are expanded by
`New.Space.isSampleTotal_twisted_trace` as weighted sums over samples of pairs
(`New.IsSampleTotal`).

## Main definitions and results

* `New.IsSampleTotal`: a number `a` is a weighted sum of `F` over finitely many points, and the
  weighted number of moves from these points to each relevant point is `c`.
* `New.IsSampleTotal.mul_eq_mul_of_bijOn`: two such sums `a`, `b` with weights `c`, `d` satisfy
  `b * c = d * a` when a map between the point sets matches values and moves.
* `New.Weight.baseChange`: the weight of `E'` that has at each infinite place the data of `κ` at the
  place below.
* `New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq`: the twisted character of `κ.baseChange` at
  `δ` is the character of `κ` at the norm of `δ`.

Notions from other files:
* `New.Space.forms V κ`: the forms of weight `κ` on a space `V`, smooth functions `ψ` on the finite
  adelic unitary group `Gf E n` (`U (1 : Matrix n n (𝔸f E))`; `U V.J` is the rational one) with
  `ψ (V.embFin γ * g) = ρ γ (ψ g)` for rational `γ`, where `ρ` is `V.weightRep κ.fst κ.snd` and
  `V.embFin` embeds the rational unitary group; `V.formTranslation κ` is right translation on them.
* `levelSpace π L`: the vectors fixed by `π k` for every `k ∈ L`.
* `New.IsOperatorOf π L T φ`: `T` is the Hecke operator of `φ` on the `L`-fixed vectors.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.twistedNorm τ p δ`: the product `δ * τ δ * ⋯ * τ^[p - 1] δ`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-! ## Double counting of moves between weighted samples of pairs -/

section MoveCounting

open Set Finsupp

/-- There are finitely many points `p i` with complex weights `w i` such that
`a = ∑ w i * F (p i)`, and `∑ w i * #(M (p i) y) = c` for every point `y` such that `F x ≠ 0`
whenever there is a move in `M x y`. Here `M x y` is thought of as the set of moves from `x` to
`y`, and `Set.ncard` is `0` on infinite sets. -/
def New.IsSampleTotal {P A : Type*} (M : P → P → Set A) (F : P → ℂ) (c a : ℂ) : Prop :=
  ∃ w : P →₀ ℂ,
    a = lift ℂ ℂ P F w ∧
    ∀ y : P, (∀ x : P, ∀ g ∈ M x y, F x ≠ 0) → lift ℂ ℂ P (fun x ↦ (M x y).ncard) w = c

/-- Double counting of moves. `IsSampleTotal M F c a` says that, for finitely many points `p i` with
complex weights `w i`, `a = ∑ w i * F (p i)` and `∑ w i * #(M (p i) y) = c` for every `y` such that
`F x ≠ 0` whenever `M x y` (the set of moves from `x` to `y`, with `#` equal to `0` if infinite) is
nonempty. Let `a`, `b` be such totals of `F`, `F'` with weights `c`, `d` for the moves `M`, `N`, and
suppose: `F` vanishes off `S`; `F' y = F x` when `x ∈ S` and `y` has a move to `m x`; and for each
`y` with `F' y ≠ 0`, some `z` and `J` map, for every `x`, the moves from `x` to `z` bijectively onto
the moves from `y` to `m x` (onto `∅` if `x ∉ S`). Then `b * c = d * a`. -/
lemma New.IsSampleTotal.mul_eq_mul_of_bijOn {P Q A B : Type*} {c d a b : ℂ} {M : P → P → Set A}
    {N : Q → Q → Set B} {F : P → ℂ} (F' : Q → ℂ) (h_tot : IsSampleTotal M F c a)
    (h_tot' : IsSampleTotal N F' d b) (m : P → Q) (S : Set P)
    (hF_supp : ∀ x : P, F x ≠ 0 → x ∈ S)
    (hF'_eq : ∀ x ∈ S, ∀ y : Q, ∀ g ∈ N y (m x), F' y = F x)
    (h_bij : ∀ y : Q, F' y ≠ 0 →
      ∃ (z : P) (J : A → B), ∀ x : P, BijOn J (M x z) {g ∈ N y (m x) | x ∈ S}) :
    b * c = d * a := by
  -- Count twice the moves from the points `y` of the second sample to the images `m x` of the
  -- first: summing over `x` first gives `b * c`, summing over `y` first gives `d * a`.
  obtain ⟨w, rfl, hw⟩ := h_tot
  obtain ⟨u, rfl, hu⟩ := h_tot'
  simp only [lift_apply, Finsupp.sum, smul_eq_mul] at hw hu ⊢
  -- If `F' y ≠ 0`, the moves from `y` are counted by the moves to the point `z` of `h_bij`.
  have sum_from (y : Q) :
      F' y * c = F' y * ∑ x ∈ w.support, w x * {g ∈ N y (m x) | x ∈ S}.ncard := by
    by_cases hy : F' y = 0
    · simp [hy]
    obtain ⟨z, J, hJ⟩ := h_bij y hy
    -- a move from `x` to `z` gives one from `y` to `m x` with `x ∈ S`, so `F x = F' y ≠ 0`
    have hF_ne_zero : ∀ x : P, ∀ g ∈ M x z, F x ≠ 0 := fun x g hg ↦ by
      obtain ⟨hg_move, hx_mem⟩ := (hJ x).mapsTo hg
      rwa [← hF'_eq x hx_mem y (J g) hg_move]
    simp only [← hw z hF_ne_zero, (hJ _).ncard_eq]
  -- If `F x ≠ 0`, then `F'` is nonzero at every point with a move to `m x`.
  have sum_to (x : P) : d * F x = F x * ∑ y ∈ u.support, u y * (N y (m x)).ncard := by
    by_cases hx : F x = 0
    · simp [hx]
    rw [← hu (m x) fun y g hg ↦ by rwa [hF'_eq x (hF_supp x hx) y g hg], mul_comm]
  -- The terms agree: a move from `y` to `m x`, `x ∈ S`, gives `F' y = F x`, and `F x = 0` off `S`.
  have term_eq (x : P) (y : Q) :
      F' y * {g ∈ N y (m x) | x ∈ S}.ncard = F x * (N y (m x)).ncard := by
    by_cases hx : x ∈ S
    · obtain h_empty | ⟨g, hg⟩ := (N y (m x)).eq_empty_or_nonempty
      · simp [h_empty]
      · simp [hx, hF'_eq x hx y g hg]
    · simp [hx, not_imp_comm.mp (hF_supp x) hx]
  calc
    _ = ∑ y ∈ u.support, u y * (F' y * c) := by simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ y ∈ u.support, ∑ x ∈ w.support,
          w x * u y * (F' y * {g ∈ N y (m x) | x ∈ S}.ncard) := by
      simp only [sum_from, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ x ∈ w.support, ∑ y ∈ u.support, w x * u y * (F x * (N y (m x)).ncard) := by
      simp only [term_eq]
      exact Finset.sum_comm
    _ = ∑ x ∈ w.support, w x * (d * F x) := by
      simp only [sum_to, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = _ := by simp only [Finset.mul_sum, mul_left_comm]

end MoveCounting

/-!
## The twisted trace of a Hecke operator as a sum over a sample

The moves from a pair `(x, γ)` to a pair `(y, δ)` are the rational `g` with `y⁻¹ * j g * x ∈ K`
and `g⁻¹ * δ * τ g = γ`, where `j` is `V.embFin`.
-/

section TwistedTraceSum

open Subgroup LinearMap New.Variety DoubleCoset New.HasFiniteType Finset

variable {E n : Type} [Field E] [New.CMType E] [Fintype n] [DecidableEq n]
  (V : New.Space E n 1) (κ : New.Weight E)

/-- The twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` maps forms of weight `κ` on `V` to forms. Here `σ` is an
automorphism of the finite adelic group with continuous inverse, `τ` an automorphism of the
rational unitary group with `V.embFin (τ γ) = σ (V.embFin γ)`, and `s` a linear map of the
coefficient space with `s * ρ γ = ρ (τ γ) * s` for `ρ = V.weightRep κ.fst κ.snd`. -/
private lemma New.Space.compLeft_comp_funLeft_mem_forms (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (τ : U V.J ≃* U V.J)
    (hτ : ∀ γ : U V.J, V.embFin (τ γ) = σ (V.embFin γ))
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (hs : ∀ γ : U V.J, s * V.weightRep κ.fst κ.snd γ = V.weightRep κ.fst κ.snd (τ γ) * s)
    {ψ : Gf E n → WeylIndex n κ.fst → ℂ} (hψ : ψ ∈ V.forms κ) :
    (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ ∈ V.forms κ := by
  obtain ⟨hψ_smooth, hψ_equivariant⟩ := hψ
  refine ⟨?_, ?_⟩
  · -- the twist is fixed by the preimage under `σ⁻¹` of the right stabiliser of `ψ`, which is open
    have h_stab : (rightStabilizer ψ).comap σ.symm.toMonoidHom ≤
        rightStabilizer ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ) := by
      intro k (hk : ∀ g : Gf E n, ψ (g * σ.symm k) = ψ g)
      simp [hk]
    exact Subgroup.isOpen_mono h_stab (hσ_cont.isOpen_preimage _ hψ_smooth)
  · -- equivariance under `τ γ` follows from that of `ψ` under `γ`, by `hτ` and `hs`
    refine τ.toEquiv.forall_congr_right.mp fun γ g ↦ ?_
    simp_all [DFunLike.ext_iff]

/-- The twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` of forms of weight `κ` (a map of `V.forms κ` by `h_forms`) maps
forms fixed by `L` to forms fixed by `L`, when the automorphism `σ` maps `L` onto itself. -/
private lemma New.Space.restrict_compLeft_comp_funLeft_mem_levelSpace {L : Subgroup (Gf E n)}
    (σ : Gf E n ≃* Gf E n) (hσ : L.comap σ = L)
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (h_forms : ∀ x ∈ V.forms κ,
      (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.forms κ)
    {ψ : V.forms κ} (hψ : ψ ∈ levelSpace (V.formTranslation κ) L) :
    ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h_forms) ψ ∈
      levelSpace (V.formTranslation κ) L := by
  intro k
  -- `ψ` is fixed by `σ⁻¹ k ∈ L`, and the twist turns right translation by `σ⁻¹ k` into that by `k`
  have h_fixed (g : Gf E n) :
      (ψ : Gf E n → WeylIndex n κ.fst → ℂ) (g * σ.symm k) =
        (ψ : Gf E n → WeylIndex n κ.fst → ℂ) g := by
    simpa using congrFun (congrArg Subtype.val (hψ ⟨σ.symm k, hσ.le (by simp)⟩)) g
  ext g i
  simp [LinearMap.restrict, h_fixed]

open Classical in
/-- A weighted count of transporters. Let `L ≤ J` be subgroups of `Gf E n` of finite type for the
rational points `V.Γf`, and let `S g h` be finite sets with `#(S g h) = #(classAut V.Γf J g)` if `g`
and `h` lie in one double coset (`Γ g J = Γ h J`), and `0` otherwise. Then for every `x` the sum
over the double cosets `i` in `Γ \ G / L` of `#(S x i.out) / #(classAut V.Γf L i.out)` is the
index `[J : L]`. -/
private lemma New.Space.sum_inv_card_classAut_mul_card_eq_relIndex {L J : Subgroup (Gf E n)}
    [HasFiniteType V.Γf L] [HasFiniteType V.Γf J] (hJ : L ≤ J)
    (S : Gf E n → Gf E n → Finset (U V.J))
    (h_card : ∀ g h : Gf E n, #(S g h) =
      if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then Nat.card (classAut V.Γf J g) else 0)
    (x : Gf E n) :
    ∑ i : DoubleCoset.Quotient V.Γf L,
      (((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = L.relIndex J := by
  -- The sum is the class sum of `#(S x ·)` at level `L`, which is `[J : L]` times that at level
  -- `J`; to the latter only the class of `x` contributes, with value `1`.
  have h_sum : classSum V.Γf L (fun y ↦ (#(S x y) : ℂ)) =
      (L.relIndex J : ℚ) • classSum V.Γf J fun y ↦ (#(S x y) : ℂ) :=
    classSum_eq_relIndex_smul hJ 1 (Subgroup.ext (by simp)) fun y ↦ by
      rw [h_card, h_card, out_eq', mul_one]
  -- `-mem_classAut` and `-MonoidHom.coe_range` keep `classAut` folded, and `↓` moves its order to
  -- the representative of the class of `x` before the sum is split
  have h_one : ∑ i : DoubleCoset.Quotient V.Γf J,
      (((Nat.card (classAut V.Γf J i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = 1 := by
    simp [h_card, out_eq', ↓card_classAut_out x, -mem_classAut, -MonoidHom.coe_range]
  simp_rw [classSum, finsum_eq_sum_of_fintype, Rat.smul_def] at h_sum
  rw [h_sum, h_one]
  simp

/-- The `L`-fixed forms of weight `κ` on `V`, seen as functions on `Gf E n`, are the functions that
are equivariant for `ρ = V.weightRep κ.fst κ.snd` (`ψ (V.embFin γ * g) = ρ γ (ψ g)`) and right
invariant under the open subgroup `L`. The factor `Submodule.pi ∅ ⊥` (no vanishing condition) is
the form in which `New.trace_eq_weighted_sum` takes this space. -/
private lemma New.Space.range_domRestrict_levelSpace_eq_coindV_inf {L : Subgroup (Gf E n)}
    (hL_open : L.IsOpen) :
    LinearMap.range ((V.forms κ).subtype.domRestrict (levelSpace (V.formTranslation κ) L)) =
      (V.weightRep κ.fst κ.snd).coindV V.embFin ⊓ Submodule.pi (∅ : Set (Gf E n)) ⊥ ⊓
        levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.fst → ℂ)) L := by
  refine le_antisymm ?_ fun F hF ↦ ?_
  · rintro _ ⟨⟨⟨ψ, hψ_smooth, hψ_equivariant⟩, hψ_fixed⟩, rfl⟩
    exact ⟨⟨hψ_equivariant, by simp⟩, fun k ↦ congrArg Subtype.val (hψ_fixed k)⟩
  · obtain ⟨⟨hF_equivariant, _⟩, hF_fixed⟩ := hF
    exact ⟨⟨⟨F, mem_smoothFunctions_of_eigen _ hL_open hF_fixed, hF_equivariant⟩,
        fun k ↦ Subtype.ext (hF_fixed k)⟩, rfl⟩

/-- Twisted trace formula on a definite space `V`. Let `σ` be an automorphism of `Gf E n` with
continuous inverse, `L ≤ K ≤ stdLevel E n` with `L` open and `σ`-stable, `τ` a lift of `σ` to the
rational unitary group along `j = V.embFin`, and `s * ρ γ = ρ (τ γ) * s` for
`ρ = V.weightRep κ.fst κ.snd`. Then `ψ ↦ s ∘ ψ ∘ σ⁻¹` preserves forms and `L`-fixed forms, and for
some `c ≠ 0` the trace of each Hecke operator `T` of `φ` at level `L` composed with it is a sample
sum of weight `c` over pairs. -/
lemma New.Space.isSampleTotal_twisted_trace {K L : Subgroup (Gf E n)} (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (hK : K ≤ stdLevel E n) (hL : L ≤ K) (hL_open : L.IsOpen)
    (hσ : L.comap σ = L) (τ : U V.J ≃* U V.J) :
    let j := V.embFin
    let ρ := V.weightRep κ.fst κ.snd
    (∀ γ : U V.J, j (τ γ) = σ (j γ)) →
    ∀ s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ,
      (∀ γ : U V.J, s * ρ γ = ρ (τ γ) * s) →
      ∃ c ≠ (0 : ℂ), ∃ (h : ∀ x ∈ V.forms κ,
        (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.forms κ)
        (h' : ∀ x ∈ levelSpace (V.formTranslation κ) L,
          ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h)
            x ∈ levelSpace (V.formTranslation κ) L),
        ∀ {φ : Gf E n → ℂ} {T : Module.End ℂ (levelSpace (V.formTranslation κ) L)},
        IsOperatorOf (V.formTranslation κ) L T φ →
        IsSampleTotal
          -- the moves from the pair `p` to the pair `q`
          (fun p q : Gf E n × U V.J ↦
            {g : U V.J | q.fst⁻¹ * j g * p.fst ∈ K ∧ g⁻¹ * q.snd * τ g = p.snd})
          -- the term of a pair
          (fun y : Gf E n × U V.J ↦
            φ (y.fst⁻¹ * j y.snd * σ y.fst) * (ρ y.snd * s).trace ℂ (WeylIndex n κ.fst → ℂ)) c
          -- the trace of `T` composed with `ψ ↦ s ∘ ψ ∘ σ⁻¹`
          ((T *
              ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict
                h).restrict h').trace ℂ (levelSpace (V.formTranslation κ) L)) := by
  classical
  -- The twist preserves forms and `L`-fixed forms by the two lemmas above. By
  -- `trace_eq_weighted_sum` the trace is a sum over the classes `i` of `Γ \ G / L`, with weights
  -- `1 / #classAut`, and over `γ`. The pairs `(i.out, γ)` with nonzero term form the sample; the
  -- moves from it to a given pair are counted by transporters, whose weighted number is
  -- `c = [K : L]`.
  intro j ρ hτ s hs
  have hK_fin : HasFiniteType V.Γf K := V.hasFiniteType_of_isLevel.of_le hK (isOpen_mono hL hL_open)
  have hL_fin : HasFiniteType V.Γf L := hK_fin.of_le hL hL_open
  refine ⟨L.relIndex K, Nat.cast_ne_zero.2 (hK_fin.isCompact.relIndex_ne_zero hL_open),
    fun ψ hψ ↦ V.compLeft_comp_funLeft_mem_forms κ σ hσ_cont τ hτ s hs hψ,
    fun ψ hψ ↦ V.restrict_compLeft_comp_funLeft_mem_levelSpace κ σ hσ s _ hψ, ?_⟩
  rintro φ T ⟨a, rfl, hT⟩
  -- the transporter `S J g h` is the finite set of rational `γ` with `g⁻¹ * j γ * h ∈ J` (`hS`);
  -- it has `#(classAut V.Γf J g)` elements if `Γ g J = Γ h J` and is empty otherwise (`h_card`)
  have h_transporter (J : Subgroup (Gf E n)) [HasFiniteType V.Γf J] (g h : Gf E n) :
      ∃ S : Finset (U V.J), (∀ γ : U V.J, γ ∈ S ↔ V.embFin γ ∈ V.Γf ∧ g⁻¹ * V.embFin γ * h ∈ J) ∧
        #S = if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then
          Nat.card (classAut V.Γf J g) else 0 :=
    exists_transporter V.Γf Fact.out .rfl J g h
  choose S hS h_card using h_transporter
  let wt (i : DoubleCoset.Quotient V.Γf L) : ℂ := ((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ)
  -- `cosetFn L a` lives on finitely many cosets `q`, and each is met by finitely many `γ`
  have h_fin (x : Gf E n) :
      (fun γ : U V.J ↦ cosetFn L a (x⁻¹ * j γ * σ x) *
        (ρ γ * s).trace ℂ (WeylIndex n κ.fst → ℂ)).HasFiniteSupport := by
    refine .mul_left ((cosetFn L a).hasFiniteSupport.preimage' fun q _ ↦
      .ofFinset (S L (x * q.out) (σ x)) ?_) _
    simp [j, hS, mul_assoc, ← QuotientGroup.eq, eq_comm]
  refine ⟨∑ i, ∑ γ ∈ (h_fin i.out).toFinset, .single (i.out, γ) (wt i), ?_, ?_⟩
  · -- apply `trace_eq_weighted_sum` to the forms of level `L`, seen as functions on the group
    refine (trace_eq_weighted_sum (e := j) (ρ := ρ) (s := s) (D := ∅) (a := a)
      (domRestrict (Submodule.subtype _) _) (Subtype.val_injective.comp Subtype.val_injective)
      (V.range_domRestrict_levelSpace_eq_coindV_inf κ hL_open) (fun i ↦ i.out) wt
      (fun i g ↦ S L g i.out)
      -- the side condition stays inline, since it elaborates only against the expected type that
      -- `trace_eq_weighted_sum` supplies
      (by simp [j, hS, mul_assoc]) (by simp) (fun g _ ↦ ?_) σ hσ fun ψ ↦ ?_).2.trans ?_
    · -- at level `L` the weighted number of transporters is `1`
      simpa [wt] using V.sum_inv_card_classAut_mul_card_eq_relIndex le_rfl (S L) (h_card L) g
    · -- `T` acts on the `L`-fixed forms through the group ring element `a`
      have h_T_val (v : levelSpace (V.formTranslation κ) L) :
          ((T v : V.forms κ) : Gf E n → WeylIndex n κ.fst → ℂ) =
            ((V.formTranslation κ).asAlgebraHom a v : V.forms κ) :=
        congrArg Subtype.val (hT v)
      -- `using!`: the twist of `ψ` is `g ↦ s (ψ (σ⁻¹ g))` only by unfolding `restrict`
      simpa [-map_mul, asAlgebraHom_eq_sum_support] using! h_T_val _
    · -- reindex by `τ`, using `hτ` and `hs`
      have h_reindex (x : Gf E n) :
          ∑ᶠ γ : U V.J, cosetFn L a (x⁻¹ * j (τ γ) * σ x) *
              (ρ (τ γ) * s).trace ℂ (WeylIndex n κ.fst → ℂ) =
            ∑ γ ∈ (h_fin x).toFinset,
              cosetFn L a (x⁻¹ * j γ * σ x) * (ρ γ * s).trace ℂ (WeylIndex n κ.fst → ℂ) :=
        (finsum_comp _ τ.bijective).trans (finsum_eq_sum _ (h_fin x))
      simp [j, ρ, ← hτ, hs, h_reindex, mul_sum]
  · -- sort the transporter from `x` to `y` by the second coordinate `g⁻¹ * δ * τ g`
    rintro ⟨y, δ⟩ hy
    have h_fibre (x : Gf E n) : #(S K y x) =
        ∑ γ ∈ (h_fin x).toFinset, #{g ∈ S K y x | g⁻¹ * δ * τ g = γ} := by
      exact card_eq_sum_card_fiberwise fun g hg ↦ (h_fin x).mem_toFinset.2
        (hy (x, g⁻¹ * δ * τ g) g ⟨((hS K y x g).mp hg).right, rfl⟩)
    -- `↓`: `h_fibre` must rewrite the card before `← Set.ncard_coe_finset` turns it into an ncard
    calc _ = ∑ i, wt i * (#(S K y i.out) : ℂ) := by
          simp [j, hS, mul_sum, ← Set.ncard_coe_finset, ↓h_fibre]
      _ = L.relIndex K := V.sum_inv_card_classAut_mul_card_eq_relIndex hL (S K) (h_card K) y

end TwistedTraceSum

/-!
## Base change of weights and twisted characters at the norm

A weight `κ` (`New.Weight`) is a Young diagram `κ.fst` and a power `κ.snd` of the determinant at
each infinite place, and `New.Space.weightRep` is the representation of the rational unitary
group that it defines.
-/

section BaseChangeWeight

open NumberField Matrix ComplexEmbedding ComplexConjugate Finset Module Fin RingHom Equiv Function

variable {E E' n : Type} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n]
    {σ : Gal(E'/E)}

/-- The base change of a weight: at an infinite place of `E'`, the diagram and the power of the
determinant that `κ` has at the place of `E` below it. -/
noncomputable def New.Weight.baseChange (κ : Weight E) : Weight E' :=
  (fun u ↦ κ.1 (u.comap (algebraMap E E')), fun u ↦ κ.2 (u.comap (algebraMap E E')))

/-- Twisted characters of a base changed weight. For `E'/E` Galois of prime degree `p` with
compatible CM types and `σ ≠ 1` in its Galois group, let `ω` apply `σ` to entries and `ρ` be the
representation of the base change of `κ`. Some `s` satisfies `s * ρ δ = ρ (ω δ) * s`, and when the
twisted norm `δ * ω δ * ⋯ * ω^[p - 1] δ` is the image `j γ` of `γ` over `E`, the trace of `s * ρ δ`
is the character of `κ` at `γ`. -/
lemma New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq [DecidableEq n] (hσ : σ ≠ 1)
    [hp : Fact (finrank E E').Prime] [CMType E] [hCM : CMTypeOver E E'] (κ : Weight E) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let ρ : Representation ℂ (U (stdSpace E' n).J) (WeylIndex n κ.baseChange.fst → ℂ) :=
      (stdSpace E' n).weightRep κ.baseChange.fst κ.baseChange.snd
    ∃ s : (WeylIndex n κ.baseChange.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.baseChange.fst → ℂ,
      -- (a) `s` intertwines `ρ` and its twist by `σ`
      (∀ δ : U (stdSpace E' n).J, s * ρ δ = ρ (ω δ) * s) ∧
      -- (b) the twisted character at `δ` is the character of the weight at the norm of `δ`
      ∀ (δ : U (1 : Matrix n n E')) (γ : U (1 : Matrix n n E)),
        twistedNorm ω (Module.finrank E E') δ = j γ →
        (s * ρ δ).trace ℂ (WeylIndex n κ.baseChange.fst → ℂ) =
          ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) := by
  -- The places of `E'` are pairs (power of `σ`, place of `E`), so `ρ` is the tensor product of the
  -- twists `G l` of the weight `κ` by `σ ^ l`. The operator `s` rotates the factors, and the trace
  -- of `s * ρ δ` is a sum over cycles, the trace of the product of the `G l δ`.
  obtain ⟨k, hE⟩ : ∃ k : ℕ, finrank E E' = k + 1 := Nat.exists_eq_add_one.2 hp.out.pos
  intro j ω ρ
  -- `φ v` extends `(Φ v).comp conj` to `E'`; so does `(Φ u).comp conj` for `u` above `v`.
  let φ (v : InfinitePlace E) : E' →+* ℂ := lift E' ((Φ v).comp conj)
  have h_agree (u : InfinitePlace E') : (φ (u.comap (algebraMap E E'))).comp (algebraMap E E') =
      ((Φ u).comp conj).comp (algebraMap E E') := by
    have hΦ : ∀ x : E, Φ u (algebraMap E E' x) = Φ (u.comap (algebraMap E E')) x := by
      simpa [RingHom.ext_iff] using hCM.eq_chosen_iff (Φ u)
    ext x
    simp [φ, hΦ, starRingEnd_apply (R := E), starRingEnd_apply (R := E')]
  -- Two embeddings that agree on `E` differ by a power of `σ`: `(Φ u).comp conj = φ v ∘ σ ^ i u`.
  have h_pow_bij : Bijective fun l : Fin (k + 1) ↦ σ ^ (l : ℕ) := by
    simpa [← hE] using bijective_pow_of_ne_one_of_prime_finrank hσ
  have h_exists (u : InfinitePlace E') : ∃ l : Fin (k + 1),
      (φ (u.comap (algebraMap E E'))).comp ((σ ^ (l : ℕ) : Gal(E'/E)) : E' →+* E') =
        (Φ u).comp conj :=
    (AlgEquiv.symm_bijective.comp h_pow_bij).surjective.exists.mp
      (exists_comp_symm_eq_of_comp_eq _ _ (h_agree u))
  choose i hi using h_exists
  -- `u ↦ (i u, v)` is injective, so bijective by counting: the infinite places are unramified.
  have h_unram : IsUnramifiedAtInfinitePlaces E E' := ⟨by simp [InfinitePlace.IsUnramified]⟩
  have h_bij : Bijective fun u ↦
      (⟨i u, u.comap (algebraMap E E')⟩ : Σ _ : Fin (k + 1), InfinitePlace E) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · -- equal pairs give `(Φ u).comp conj = (Φ u').comp conj` by `hi`; cancel `conj`, then `mk_Φ`
      intro u u' h_pair
      grind [mk_Φ, cancel_right, surjective]
    · simp [mul_comm, hE, h_unram.card_infinitePlace]
  let e : InfinitePlace E' ≃ Σ _ : Fin (k + 1), InfinitePlace E := ofBijective _ h_bij
  -- A basis index of `ρ` is a family of `k + 1` basis indices of the weight `κ`.
  let A : WeylIndex n (κ.baseChange : Weight E').fst ≃ (Fin (k + 1) → WeylIndex n κ.fst) :=
    .trans (.symm (.piCongrLeft' _ e.symm)) (.piCurry _)
  -- `G l` is the weight `κ` at the embeddings `φ v ∘ σ ^ l`.
  let G (l : ℕ) : GL n E' →* Matrix (WeylIndex n κ.fst) (WeylIndex n κ.fst) ℂ :=
    (weylRep κ.fst κ.snd).comp (.pi fun v ↦ GeneralLinearGroup.map ((φ v).comp (σ ^ l).toRingHom))
  have h_G_succ (l : ℕ) (δ : U (1 : Matrix n n E')) : G l (ω δ) = G (l + 1) δ := rfl
  have h_tensor (δ : U (1 : Matrix n n E')) :
      ρ δ = toLin' (of fun a b ↦ ∏ l : Fin (k + 1), G l δ (A a l) (A b l)) := by
    refine (LinearMap.ext (stdSpace_weightRep_apply δ)).trans (congrArg _ (ext ?_))
    -- Schur matrices and determinants are products over the places, reindexed by `e`; the two
    -- sides then agree entrywise by the definitions of `e`, `A` and `κ.baseChange`.
    simp [A.forall_congr_left, ← hi, G, weylRep, schur_apply_eq_prod (Φ := InfinitePlace _),
      prod_smul, ← Fintype.prod_sigma', ← e.prod_comp]
    exact fun _ _ ↦ rfl
  have h_norm (m : ℕ) (δ : U (1 : Matrix n n E')) :
      twistedNorm ω (m + 1) δ = δ * twistedNorm ω m (ω δ) := by simp [twistedNorm]
  -- Summing over the inner vertices of a cycle multiplies the matrices.
  have h_cycle (m : ℕ) (δ : U (1 : Matrix n n E'))
      (M : Matrix (WeylIndex n κ.fst) (WeylIndex n κ.fst) ℂ) :
      trace (M * G 0 ((twistedNorm ω m (ω δ) : U (1 : Matrix n n E')) : GL n E')) =
        ∑ x : Fin (m + 1) → WeylIndex n κ.fst,
          M (x (last m)) (x 0) * ∏ l : Fin m, G (l + 1) δ (x l.castSucc) (x l.succ) := by
    induction m generalizing δ M with
    | zero =>
      simp [twistedNorm, trace, reindex_equiv (consEquiv _), Fintype.sum_prod_type_right,
        univ_eq_empty]
    | succ m ih =>
      -- Use `ih` for `ω δ` and `M * G 0 (ω δ)`; by definition `G l (ω δ) = G (l + 1) δ`.
      simp [h_norm, ← (consEquiv fun _ : Fin (m + 2) ↦ _).sum_comp, ← mul_assoc, Matrix.mul_apply, sum_mul,
        Fintype.sum_prod_type_right, prod_univ_succ, ih]
      rfl
  -- `s` permutes the basis by rotating the index `Fin (k + 1)`.
  refine ⟨(submatrix 1 (A.trans ((finRotate _).piCongrLeft' _)) A).toLin',
    fun (δ : U (1 : Matrix n n E')) ↦ ?_, fun δ γ h_norm_eq ↦ ?_⟩
  · -- Rotate the product; the last factor returns to the first because `σ ^ (k + 1) = 1`.
    simp_rw [h_tensor, End.mul_eq_comp, ← toLin'_mul, mul_submatrix_one, one_submatrix_mul]
    refine congrArg _ (ext fun a b ↦ (Equiv.prod_comp (finRotate _) _).symm.trans ?_)
    simp only [h_G_succ]
    simp [G, val_add, ← hE, ← IsGalois.card_aut_eq_finrank]
  · -- Both traces are the sum of `h_cycle` for `M = G 0 δ`.
    have h_char : ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) =
        trace (G 0 (j γ)) := by
      simp [LinearMap.ext (g := toLin' _) (stdSpace_weightRep_apply γ), G, φ, j, U.map, weylRep,
        Units.smul_def, comp_def]
    -- by `h_norm_eq`, `j γ = δ * twistedNorm ω k (ω δ)`
    rw [h_char, ← h_norm_eq, hE, h_norm, Subgroup.coe_mul, (G 0).map_mul, h_cycle k δ (G 0 δ)]
    -- the trace of `s * ρ δ` unfolds to the same cycle sum
    simp_rw [h_tensor, End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq, one_submatrix_mul]
    simp [trace, ← A.symm.sum_comp, prod_univ_succ, ← cycleRange_last]

end BaseChangeWeight

/-!
## The twisted trace identity for matching pairs

Conventions: `New.galoisGf σ` is the action of `σ` on `New.Gf E' n`, `New.baseChangeGf` the
inclusion of `New.Gf E n` into `New.Gf E' n`, and `New.IsMatchingPair` the matching condition
between a function `f` over `E` and a function `φ` over `E'` (on `New.Gf E' n`, written `U 1`).
-/

section TwistedTraceIdentity

open Matrix Polynomial Module Function New U Space

attribute [local implicit_reducible] stdSpace

/-- Let `x` and `δ` be finite adelic unitary points over `E'`. The twisted norm (for the action
`galoisGf σ` of `σ`, with `[E' : E]` factors) of the twisted conjugate `x⁻¹ * δ * σ x` is the
conjugate `x⁻¹ * N δ * x` of the twisted norm `N δ` of `δ`. This uses `σ ^ [E' : E] = 1`. -/
lemma New.twistedNorm_inv_mul_mul_galoisGf {E E' n : Type*} [Field E] [CMType E] [Field E']
    [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} [CMTypeOver E E'] [IsGalois E E'] (x δ : Gf E' n) :
    twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * δ * galoisGf σ x) =
      x⁻¹ * twistedNorm (galoisGf σ) (finrank E E') δ * x := by
  -- `galoisGf σ` applies `adeleMap σ` to the entries, so its `k`-th iterate applies
  -- `adeleMap σ ^ k`.
  have h_iter (k : ℕ) (y : Gf E' n) :
      ((galoisGf σ)^[k] y).val = y.val.map (adeleMap ↑σ ^ k) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => exact ih (galoisGf σ y)
  refine twistedNorm_conj _ _ (Subtype.ext ?_) _
  rw [h_iter, adeleMap_pow_finrank_eq_one]
  rfl

/-- A global completion of a norm root `z` of the characteristic polynomial `P` of a rational
unitary `δ` over `E'`, when `σ` fixes `P`: for some rational `z₀` and adelic `b`,
`x = z₀ * σ b * z` is invertible at `e ν` for every rational `ν` of characteristic polynomial `P`,
and every root quotient `r` of `x` at `e ν` (`r * x(e ν)ᴴ = x(e ν)`) is one of `b` (`e` the
inclusion of rational into adelic points). -/
private lemma New.exists_isUnit_aeval_and_isRootQuotient_le {E E' n : Type} [Field E] [CMType E]
    [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
    {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E'] [IsStep (E := E) E' μ] {δ : U (1 : Matrix n n E')}
    (h_fixed : σ • (δ : Matrix n n E').charpoly = (δ : Matrix n n E').charpoly)
    {z : (𝔸f E')[X]} (hz : IsNormRoot n (adeleMap σ) (finrank E E') 1 (kerCompNorm E' μ)
      ((δ : Matrix n n E').charpoly.map (algebraMap E' (𝔸f E'))) z) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    ∃ (z₀ : E'[X]) (b : (𝔸f E')[X]), ∀ ν : U (1 : Matrix n n E'),
      (ν : Matrix n n E').charpoly = (δ : Matrix n n E').charpoly →
        let x : (𝔸f E')[X] := z₀.map (algebraMap E' (𝔸f E')) * (b.map (adeleMap ↑σ) * z)
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) x) ∧
          IsRootQuotient (e ν) x ≤ IsRootQuotient (e ν) b := by
  intro e
  have hσ_pow : σ ^ finrank E E' = 1 := by simp [← IsGalois.card_aut_eq_finrank]
  obtain ⟨z₀, b, hb⟩ := exists_global_root Fact.out hσ_pow hσ ⟨δ, rfl⟩ h_fixed hz
  rw [mul_comm z] at hb
  refine ⟨z₀, b, fun ν hν ↦ hb (e ν) ?_⟩
  -- A unitary matrix is normal, so the radical of its characteristic polynomial kills it.
  exact (map_aeval_matrix _ _ _).symm.trans (by simp [← hν])

/-- Let `C` be a class of `σ`-fixed polynomials over `E'` with norm roots `z P` (`IsNormRoot`: among
other things, the twisted norm `z * σ z * ⋯` of `z P` has root quotient `g` at each adelic `g` of
characteristic polynomial `P`). To each rational `ν` with characteristic polynomial `q ν` in `C`
belong a rational `A ν` and an adelic `B ν`, compatible with conjugation, such that for `δ` with
`δ * ω ν = ν * δ` (`ω` the action of `σ`) a root quotient `r` of `z (q ν)` at `e ν`
(`r * z(e ν)ᴴ = z(e ν)`) makes `r⁻¹ * e δ` the twisted conjugate of `e (A ν * δ)` by `B ν`; `e`
includes rational into finite adelic unitary points, and `U 1` is the rational unitary group
`U (1 : Matrix n n E')`. -/
lemma New.exists_isRootQuotient_of_isNormRoot {E E' n : Type} [Field E] [CMType E] [Field E']
  [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E']
    [IsStep (E := E) E' μ] {C : E'[X] → Prop} {z : E'[X] → (𝔸f E')[X]}
    (hC : ∀ P : E'[X], C P → σ • P = P) (hz : ∀ P : E'[X], C P →
      IsNormRoot n (adeleMap σ) (finrank E E') 1 (kerCompNorm E' μ) (P.map (algebraMap E' (𝔸f E')))
        (z P)) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let q (δ : U (1 : Matrix n n E')) : E'[X] := (δ : Matrix n n E').charpoly
    ∃ (A : U (1 : Matrix n n E') → U (1 : Matrix n n E')) (B : U (1 : Matrix n n E') → Gf E' n),
      (∀ {ν ν' : U (1 : Matrix n n E')} (g : U (1 : Matrix n n E')), C (q ν) → SemiconjBy g ν ν' →
        C (q ν') ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹) ∧
      ∀ {ν δ : U (1 : Matrix n n E')}, C (q ν) → SemiconjBy δ (ω ν) ν → ∃ r : Gf E' n,
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z (q ν))) ∧
        IsRootQuotient (e ν) (z (q ν)) r ∧
        r⁻¹ * e δ = (B ν)⁻¹ * e (A ν * δ) * galoisGf σ (B ν) := by
  intro e ω q
  have e_ω (δ : U 1) : e (ω δ) = galoisGf σ (e δ) := by
    simp +zetaDelta [U.map, Gf.val_ext_iff, Units.ext_iff, ← ext_iff]
  -- `exists_isUnit_aeval_and_isRootQuotient_le` completes `z P` to `x = z₀ * σ b * z P` with `z₀`
  -- rational and `x` invertible at `e ν` when `P = q ν`. Put `A ν = z₀(ν) / z₀(ν)ᴴ` and
  -- `B ν = x(ν) / x(ν)ᴴ`, the roots (`IsRootQuotient`) for `z₀` and `x`; `B ν` is also a root for
  -- `b`.
  have h_global (P : E'[X]) (hP : ∃ δ : U 1, q δ = P ∧ C (q δ)) :
      ∃ (z₀ : E'[X]) (b : (𝔸f E')[X]), ∀ ν : U 1, q ν = P →
        let x : (𝔸f E')[X] := z₀.map (algebraMap E' (𝔸f E')) * (b.map (adeleMap ↑σ) * z P)
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) x) ∧
          IsRootQuotient (e ν) x ≤ IsRootQuotient (e ν) b := by
    obtain ⟨δ, rfl, hδ⟩ := hP
    exact New.exists_isUnit_aeval_and_isRootQuotient_le hσ (hC _ hδ) (hz _ hδ)
  choose! z₀ b hb using h_global
  replace hb {ν : U 1} (hν_C : C (q ν)) := hb (q ν) ⟨ν, rfl, hν_C⟩ ν rfl
  -- `x(e ν)` is a product of commuting matrices, so each factor is invertible.
  have h_unit {ν : U 1} (hν_C : C (q ν)) :
      IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z₀ (q ν))) ∧
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) ((b (q ν)).map (adeleMap (σ : E' →+* E')))) ∧
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z (q ν))) := by
    simpa using (hb hν_C).left
  have h_unit_rat {ν : U 1} (hν_C : C (q ν)) : IsUnit (aeval (ν : Matrix n n E') (z₀ (q ν))) := by
    -- `e ν` is `ν` with `algebraMap E' (𝔸f E')` applied to the entries.
    refine isUnit_of_mapMatrix (algebraMap E' (𝔸f E')) ?_
    rw [RingHom.mapMatrix_apply, map_aeval_matrix]
    simpa [e, U.map] using (h_unit hν_C).left
  -- `A ν` and `B ν` are the unique roots for `z₀` at `ν` and for `x` at `e ν`.
  choose! A hA hA_uniq using fun ν (hν_C : C (q ν)) ↦ existsUnique_isRootQuotient (h_unit_rat hν_C)
  choose! B hB hB_uniq using fun ν (hν_C : C (q ν)) ↦ existsUnique_isRootQuotient (hb hν_C).left
  refine ⟨A, B, fun {ν ν'} g hν_C hg ↦ ?_, fun {ν δ} hν_C hν ↦ ?_⟩
  · -- Conjugate elements have the same `q`, and roots are unique.
    have hq : q ν = q ν' := by simp [q, ← mul_inv_eq_of_eq_mul hg]
    have hν'_C : C (q ν') := by rwa [← hq]
    refine ⟨hν'_C, (hA_uniq _ hν'_C _ ?_).symm, (hB_uniq _ hν'_C _ ?_).symm⟩
    · simpa [← hq] using isRootQuotient_conj hg.symm (hA ν hν_C)
    · simpa [← hq] using isRootQuotient_conj (hg.map e).symm (hB ν hν_C)
  · -- Roots multiply: the roots for the three factors of `x` have product `B ν`.
    obtain ⟨-, -, h_unit_z⟩ := h_unit hν_C
    obtain ⟨r, hr, -⟩ := existsUnique_isRootQuotient h_unit_z
    have h_comm : e ν * e δ = e δ * galoisGf σ (e ν) := by
      simpa only [map_mul, e_ω] using congrArg e hν.symm
    have h_σb :
        IsRootQuotient (e ν) ((b (q ν)).map (adeleMap ↑σ)) ↑(e δ * galoisGf σ (B ν) * (e δ)⁻¹) :=
      isRootQuotient_conj h_comm (isRootQuotient_map _ ((hb hν_C).right _ (hB ν hν_C)))
    have h_prod : e (A ν) * (e δ * galoisGf σ (B ν) * (e δ)⁻¹ * r) = B ν :=
      hB_uniq _ hν_C _ ((isRootQuotient_map _ (hA ν hν_C)).mul (h_σb.mul hr))
    refine ⟨r, h_unit_z, hr, ?_⟩
    rw [map_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
    nth_rw 1 [← h_prod]
    group

section MatchingRoots

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n]
  [CMTypeOver E E']

/-- Facts about the maps between unitary points over `E` and `E'` in `New.twisted_trace_identity`:
`j` is base change of rational points from `E` to `E'`, `ω` the action of `σ` on rational points
over `E'`, `e` the inclusion of rational into finite adelic points. The maps `j` and `e` are
injective, the three maps are compatible with `σ` and with base change, Galois descent holds for
adelic and for rational points, and a rational cocycle of twisted norm one that splits adelically
splits (Hasse principle). -/
private structure New.IsBaseChangeMaps (σ : Gal(E'/E))
    (j : U (1 : Matrix n n E) →* U (1 : Matrix n n E'))
    (ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')) (e : U (1 : Matrix n n E') →* Gf E' n) :
    Prop where
  j_injective : Injective j
  e_injective : Injective e
  map_apply_eq_galoisGf (δ : U (1 : Matrix n n E')) : e (ω δ) = galoisGf σ (e δ)
  map_apply_eq_baseChangeGf (γ : U (1 : Matrix n n E)) :
    e (j γ) = baseChangeGf ((stdSpace E n).embFin γ)
  map_apply_eq_self (γ : U (1 : Matrix n n E)) : ω (j γ) = j γ
  galoisGf_baseChangeGf (g : Gf E n) : galoisGf σ (baseChangeGf g) = baseChangeGf g
  /-- Galois descent for finite adelic points. -/
  exists_baseChangeGf_eq (g : Gf E' n) : galoisGf σ g = g → ∃ k : Gf E n, baseChangeGf k = g
  /-- Galois descent for rational points. -/
  exists_j_eq (δ : U (1 : Matrix n n E')) : ω δ = δ → ∃ γ : U (1 : Matrix n n E), j γ = δ
  /-- The Hasse principle: a rational cocycle of twisted norm one that splits adelically splits. -/
  exists_ω_eq_inv_mul (s : U (1 : Matrix n n E')) (u : Gf E' n) :
    e s = u * (galoisGf σ u)⁻¹ → twistedNorm ω (finrank E E') s = 1 →
      ∃ g : U (1 : Matrix n n E'), ω g = s⁻¹ * g

/-- Facts about a matching pair `(f, φ)` used by the double counting in
`New.twisted_trace_identity`. `Good ν` marks the rational `ν` over `E'` whose characteristic
polynomial occurs in the matching condition, with a rational root quotient `A ν` and an adelic one
`B ν`. The fields: twisted invariance of `φ` under `K`, goodness at non-zero terms, compatibility
with conjugation, the twisted norm through `A ν` and `B ν`, and matching of values and of `K`. -/
private structure New.IsMatchingRoots (σ : Gal(E'/E)) (K : Subgroup (Gf E' n)) (f : Gf E n → ℂ)
    (φ : U (1 : Matrix n n (𝔸f E')) → ℂ) (j : U (1 : Matrix n n E) →* U (1 : Matrix n n E'))
    (ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')) (e : U (1 : Matrix n n E') →* Gf E' n)
    (Good : U (1 : Matrix n n E') → Prop) (A : U (1 : Matrix n n E') → U (1 : Matrix n n E'))
    (B : U (1 : Matrix n n E') → Gf E' n) : Prop where
  apply_inv_mul_mul_galoisGf (k : Gf E' n) (hk : k ∈ K) (δ : Gf E' n) :
    φ (k⁻¹ * δ * galoisGf σ k) = φ δ
  good_of_apply_ne_zero (x : Gf E n) (γ : U (1 : Matrix n n E)) :
    f (x⁻¹ * (stdSpace E n).embFin γ * x) ≠ 0 → Good (j γ)
  good_twistedNorm (x : Gf E' n) (δ : U (1 : Matrix n n E')) :
    φ (x⁻¹ * e δ * galoisGf σ x) ≠ 0 → Good (twistedNorm ω (finrank E E') δ)
  good_and_conj_of_semiconjBy {ν ν' : U (1 : Matrix n n E')} (g : U (1 : Matrix n n E')) :
    Good ν → SemiconjBy g ν ν' →
    Good ν' ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹
  map_twistedNorm_eq {ν δ : U (1 : Matrix n n E')} : Good ν → SemiconjBy δ (ω ν) ν →
    e (twistedNorm ω (finrank E E') δ) =
      e ν * ((B ν)⁻¹ * e (twistedNorm ω (finrank E E') (A ν * δ)) * B ν)
  exists_inv_mul_eq {ν δ : U (1 : Matrix n n E')} : Good ν → SemiconjBy δ (ω ν) ν →
    ∃ r : Gf E' n, r⁻¹ * e δ = (B ν)⁻¹ * e (A ν * δ) * galoisGf σ (B ν) ∧
      ∀ y : Gf E' n,
        (∀ g : Gf E n, baseChangeGf g = y⁻¹ * e ν * y →
          twistedNorm (galoisGf σ) (finrank E E') (y⁻¹ * r * y) = y⁻¹ * e ν * y →
          f g = φ (y⁻¹ * r * y)) ∧
        ∀ δ' : Gf E' n, twistedNorm (galoisGf σ) (finrank E E') δ' = y⁻¹ * e ν * y → φ δ' ≠ 0 →
          (y⁻¹ * r * y)⁻¹ * δ' ∈ K

variable {σ : Gal(E'/E)} {j : U (1 : Matrix n n E) →* U (1 : Matrix n n E')}
  {ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')} {e : U (1 : Matrix n n E') →* Gf E' n}
  {K : Subgroup (Gf E' n)} {f : Gf E n → ℂ} {φ : U (1 : Matrix n n (𝔸f E')) → ℂ}
  {Good : U (1 : Matrix n n E') → Prop} {A : U (1 : Matrix n n E') → U (1 : Matrix n n E')}
  {B : U (1 : Matrix n n E') → Gf E' n}

/-- If `δ * ω ν = ν * δ` for the action `ω` of `σ` on rational points over `E'`, then the
characteristic polynomial of `ν` is fixed by `σ`. -/
private lemma New.smul_charpoly_eq_of_semiconjBy {ν δ : U (1 : Matrix n n E')}
    (hν : SemiconjBy δ (U.mapEnd (map_star_CM σ) ν) ν) :
    σ • (ν : Matrix n n E').charpoly = (ν : Matrix n n E').charpoly := by
  -- `ω ν` is conjugate to `ν` by `δ`, and its matrix is that of `ν` with `σ` on the entries.
  have h_map : ((ν : Matrix n n E').map σ).charpoly = (ν : Matrix n n E').charpoly := by
    simpa [U.map, ← mul_assoc] using
      congrArg (fun g : U (1 : Matrix n n E') ↦ ((δ⁻¹ * g : U 1) : Matrix n n E').charpoly) hν.eq
  rwa [smul_eq_map, ← charpoly_map]

/-- The maps of `New.twisted_trace_identity` satisfy `IsBaseChangeMaps` for `σ ≠ 1` over a step
`E'/E`: base change `j` of rational points, the action `ω` of `σ` on rational points over `E'`, and
the inclusion `e` of rational into finite adelic points. -/
private lemma New.isBaseChangeMaps (μ : (𝔸f E)ˣ →* ℂˣ) [IsStep (E := E) E' μ] (hσ : σ ≠ 1) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    New.IsBaseChangeMaps σ j ω e := by
  intro j ω e
  have ⟨j_inj, e_inj, e_ω, e_j, ω_j, σ_bc⟩ :
      Injective j ∧ Injective e ∧ (∀ δ : U (1 : Matrix n n E'), e (ω δ) = galoisGf σ (e δ)) ∧
      (∀ γ : U (1 : Matrix n n E), e (j γ) = baseChangeGf ((stdSpace E n).embFin γ)) ∧
      (∀ γ : U (1 : Matrix n n E), ω (j γ) = j γ) ∧
      ∀ g : Gf E n, galoisGf σ (baseChangeGf g) = baseChangeGf g := by
    simp +zetaDelta [baseChangeGf, U.map, DFunLike.ext_iff, Gf.val_ext_iff, Units.ext_iff,
      ← ext_iff, Function.Injective, RingHom.comp]
  refine ⟨j_inj, e_inj, e_ω, e_j, ω_j, σ_bc, fun g hg ↦ ?_, fun δ hδ ↦ ?_,
    fun s u hs hN ↦ hasse_principle_coboundary hσ u hs hN⟩
  · -- Galois descent for adelic points, entry by entry.
    have h_entry (a b : n) : adeleMap (σ : E' →+* E') ((g : Matrix n n (𝔸f E')) a b) =
        (g : Matrix n n (𝔸f E')) a b :=
      congr_fun₂ (congrArg (fun h : Gf E' n ↦ (h : Matrix n n (𝔸f E'))) hg) a b
    have h_desc (a b : n) : (g : Matrix n n (𝔸f E')) a b ∈ (finAdeleIncl E E').range :=
      mem_range_finAdeleIncl_of_adeleMap_eq hσ (h_entry a b)
    choose M hM using h_desc
    obtain ⟨k, -, hk⟩ := mem_range_map (adeleMap_star (algebraMap E E')) (adeleMap_injective _)
      isUnit_one _ (M := M) (ext hM)
    exact ⟨k, hk⟩
  · -- Galois descent for rational points, entry by entry.
    have h_entry (a b : n) : σ ((δ : Matrix n n E') a b) = (δ : Matrix n n E') a b :=
      congr_fun₂ (congrArg (fun h : U (1 : Matrix n n E') ↦ (h : Matrix n n E')) hδ) a b
    have h_desc (a b : n) : (δ : Matrix n n E') a b ∈ (algebraMap E E').range :=
      mem_range_algebraMap_of_fixed_of_prime hσ (h_entry a b)
    choose M hM using h_desc
    obtain ⟨γ, -, hγ⟩ :=
      mem_range_map _ (algebraMap E E').injective isUnit_one _ (M := M) (ext hM)
    exact ⟨γ, hγ⟩

/-- The twisted norm for `galoisGf σ` of a twisted conjugate `x⁻¹ * e δ * σ x` of a rational point
`δ` over `E'` is the conjugate by `x` of `e` applied to the twisted norm of `δ` for `ω`. -/
private lemma New.IsBaseChangeMaps.twistedNorm_conj [IsGalois E E']
    (H : New.IsBaseChangeMaps σ j ω e) (x : Gf E' n) (δ : U (1 : Matrix n n E')) :
    twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * e δ * galoisGf σ x) =
      x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x := by
  rw [map_twistedNorm e H.map_apply_eq_galoisGf, twistedNorm_inv_mul_mul_galoisGf]

/-- A rational point `δ` over `E'` and its twisted norm `ν` for `ω` satisfy `δ * ω ν = ν * δ`. -/
private lemma New.IsBaseChangeMaps.semiconjBy_twistedNorm [IsGalois E E']
    (H : New.IsBaseChangeMaps σ j ω e) (δ : U (1 : Matrix n n E')) :
    SemiconjBy δ (ω (twistedNorm ω (finrank E E') δ)) (twistedNorm ω (finrank E E') δ) := by
  apply H.e_injective
  -- Conjugate the twisted norm of `e δ` by `e δ` itself.
  have h_conj : e δ * twistedNorm (galoisGf σ) (finrank E E') ((e δ)⁻¹ * e δ * galoisGf σ (e δ)) =
      e δ * ((e δ)⁻¹ * e (twistedNorm ω (finrank E E') δ) * e δ) := by
    rw [H.twistedNorm_conj]
  simpa [← H.map_apply_eq_galoisGf, ← map_twistedNorm e H.map_apply_eq_galoisGf,
    map_twistedNorm ω (fun _ ↦ rfl), mul_assoc] using h_conj

/-- `(A ν)⁻¹` commutes with a good `ν`: take `g = ν' = ν` in
`IsMatchingRoots.good_and_conj_of_semiconjBy`. -/
private lemma New.IsMatchingRoots.commute_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    {ν : U (1 : Matrix n n E')} (h_good : Good ν) : Commute (A ν)⁻¹ ν := by
  obtain ⟨-, hA, -⟩ := R.good_and_conj_of_semiconjBy ν h_good rfl
  exact Commute.inv_left (mul_eq_of_eq_mul_inv hA)

/-- For a good base change `j γ`, `(A (j γ))⁻¹ * ω (j γ) = j γ * (A (j γ))⁻¹` (`ω` fixes `j γ`). -/
private lemma New.IsMatchingRoots.semiconjBy_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (H : New.IsBaseChangeMaps σ j ω e) {γ : U (1 : Matrix n n E)} (h_good : Good (j γ)) :
    SemiconjBy (A (j γ))⁻¹ (ω (j γ)) (j γ) := by
  rw [H.map_apply_eq_self]
  exact R.commute_inv h_good

/-- `B ν` commutes with `e ν` for a good `ν`: take `g = ν' = ν` in
`IsMatchingRoots.good_and_conj_of_semiconjBy`. -/
private lemma New.IsMatchingRoots.commute_map (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    {ν : U (1 : Matrix n n E')} (h_good : Good ν) : Commute (B ν) (e ν) := by
  obtain ⟨-, -, hB⟩ := R.good_and_conj_of_semiconjBy ν h_good rfl
  exact mul_eq_of_eq_mul_inv hB

/-- For a good base change `j γ`, the twisted norm of `(A (j γ))⁻¹` is `j γ`. -/
private lemma New.IsMatchingRoots.twistedNorm_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (H : New.IsBaseChangeMaps σ j ω e) {γ : U (1 : Matrix n n E)} (h_good : Good (j γ)) :
    twistedNorm ω (finrank E E') (A (j γ))⁻¹ = j γ := by
  apply H.e_injective
  rw [R.map_twistedNorm_eq h_good (R.semiconjBy_inv H h_good)]
  simp [twistedNorm]

/-- For a good base change `j γ` and `x` over `E`, the value of `f` at `x⁻¹ * γ * x` is the value of
`φ` at the twisted conjugate of `e (A (j γ))⁻¹` by `y = (B (j γ))⁻¹ * baseChangeGf x`. -/
private lemma New.IsMatchingRoots.apply_inv_mul_embFin_mul_eq [IsGalois E E']
    (R : New.IsMatchingRoots σ K f φ j ω e Good A B) (H : New.IsBaseChangeMaps σ j ω e)
    (x : Gf E n) (γ : U (1 : Matrix n n E)) (h_good : Good (j γ)) :
    f (x⁻¹ * (stdSpace E n).embFin γ * x) =
      φ (((B (j γ))⁻¹ * baseChangeGf x)⁻¹ * e (A (j γ))⁻¹ *
        galoisGf σ ((B (j γ))⁻¹ * baseChangeGf x)) := by
  -- Take `δ = (A (j γ))⁻¹` in `exists_inv_mul_eq`; its twisted norm is `j γ`.
  have h_semi : SemiconjBy (A (j γ))⁻¹ (ω (j γ)) (j γ) := R.semiconjBy_inv H h_good
  obtain ⟨r, hrδ, h_match⟩ := R.exists_inv_mul_eq h_good h_semi
  have h_comm_B : Commute (B (j γ)) (e (j γ)) := R.commute_map h_good
  set y : Gf E' n := (B (j γ))⁻¹ * baseChangeGf x
  have hr_eq : r = e (A (j γ))⁻¹ * (galoisGf σ (B (j γ)))⁻¹ * B (j γ) := by
    simpa [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_assoc] using congrArg Inv.inv hrδ
  have h_eq : y⁻¹ * r * y = y⁻¹ * e (A (j γ))⁻¹ * galoisGf σ y := by
    simp [y, hr_eq, H.galoisGf_baseChangeGf, mul_assoc]
  have h_norm : twistedNorm (galoisGf σ) (finrank E E') (y⁻¹ * r * y) = y⁻¹ * e (j γ) * y := by
    rw [h_eq, H.twistedNorm_conj, R.twistedNorm_inv H h_good]
  have h_bc : baseChangeGf (x⁻¹ * (stdSpace E n).embFin γ * x) = y⁻¹ * e (j γ) * y := by
    simp [y, ← H.map_apply_eq_baseChangeGf, h_comm_B.left_comm, mul_assoc]
  obtain ⟨h_value, -⟩ := h_match y
  rw [h_value _ h_bc h_norm, h_eq]

/-- For a matching pair `(f, φ)` (`IsMatchingPair`) over a step `E'/E`, with `e` the inclusion of
rational into finite adelic unitary points over `E'`, `ω` the action of `σ` on rational points
and `j` base change from `E` (`IsBaseChangeMaps`), there are a class `Good` of rational points and
root quotients `A`, `B` with the properties of `IsMatchingRoots`. -/
private lemma New.exists_isMatchingRoots (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [IsStep (E := E) E' μ]
    (h_pair : IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K f
      φ) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    ∀ _h_maps : New.IsBaseChangeMaps σ j ω e,
      ∃ (Good : U (1 : Matrix n n E') → Prop) (A : U (1 : Matrix n n E') → U (1 : Matrix n n E'))
        (B : U (1 : Matrix n n E') → Gf E' n), New.IsMatchingRoots σ K f φ j ω e Good A B := by
  intro e ω H
  obtain ⟨h_inv, h_pair⟩ := h_pair
  -- `C P`: the rational polynomial `P` is `σ`-fixed and is one of those that `IsMatchingPair`
  -- speaks of; `q δ` is the characteristic polynomial of a rational `δ`.
  let q (δ : U (1 : Matrix n n E')) : E'[X] := (δ : Matrix n n E').charpoly
  have charpoly_e (δ : U (1 : Matrix n n E')) :
      (e δ : Matrix n n (𝔸f E')).charpoly = (q δ).map (algebraMap E' (𝔸f E')) := charpoly_map _ _
  have charpoly_conj (x : Gf E' n) (ν : U (1 : Matrix n n E')) :
      ((x⁻¹ * e ν * x : Gf E' n) : Matrix n n (𝔸f E')).charpoly =
        (q ν).map (algebraMap E' (𝔸f E')) := by simp [charpoly_e]
  let supp : Set (Gf E' n) :=
    baseChangeGf '' support f ∪ twistedNorm (galoisGf σ) (finrank E E') '' support φ
  let C (P : E'[X]) : Prop := P.map (algebraMap E' (𝔸f E')) ∈
    (fun g : Gf E' n ↦ (g : Matrix n n (𝔸f E')).charpoly) '' supp ∧ σ • P = P
  have fixed_of_C (P : E'[X]) (hP : C P) : σ • P = P := hP.right
  have h_C {ν : U (1 : Matrix n n E')} (δ : U (1 : Matrix n n E')) (hν : SemiconjBy δ (ω ν) ν)
      (x : Gf E' n) (hx : x⁻¹ * e ν * x ∈ supp) : C (q ν) :=
    ⟨⟨x⁻¹ * e ν * x, hx, charpoly_conj x ν⟩, New.smul_charpoly_eq_of_semiconjBy hν⟩
  -- `z P` is the adelic polynomial that `IsMatchingPair` gives for `P`: a norm root (`hz`) whose
  -- root quotients match the values of `f` and `φ` (`hz_match`).
  have h_fixed (P : E'[X]) (hP : C P) :
      (P.map (algebraMap E' (𝔸f E'))).map (adeleMap (σ : E' →+* E')) =
        P.map (algebraMap E' (𝔸f E')) := by
    ext i
    simpa using congrArg (fun Q : E'[X] ↦ Q.coeff i) (fixed_of_C P hP)
  choose! z hz hz_match using fun (P : E'[X]) (hP : C P) ↦ h_pair _ hP.left (h_fixed P hP)
  -- `A ν` is a rational and `B ν` an adelic root quotient at `ν`.
  obtain ⟨A, B, h_conj, h_root⟩ := exists_isRootQuotient_of_isNormRoot hσ fixed_of_C hz
  refine ⟨fun ν ↦ C (q ν), A, B,
    { apply_inv_mul_mul_galoisGf := h_inv
      good_of_apply_ne_zero := fun x γ hf ↦ ?_
      good_twistedNorm := fun x δ hφ ↦ ?_
      good_and_conj_of_semiconjBy := h_conj
      map_twistedNorm_eq := fun {ν δ} hν_C hν ↦ ?_
      exists_inv_mul_eq := fun {ν δ} hν_C hν ↦ ?_ }⟩
  · -- `j γ` is fixed by `ω`, and `e (j γ)` is conjugate to the base change of `x⁻¹ * γ * x`.
    have h_mem : (baseChangeGf x)⁻¹ * e (j γ) * baseChangeGf x ∈ supp :=
      Or.inl ⟨x⁻¹ * (stdSpace E n).embFin γ * x, hf, by simp [H.map_apply_eq_baseChangeGf]⟩
    exact h_C 1 (by simp [H.map_apply_eq_self]) (baseChangeGf x) h_mem
  · have h_mem : x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x ∈ supp :=
      Or.inr ⟨x⁻¹ * e δ * galoisGf σ x, hφ, H.twistedNorm_conj x δ⟩
    exact h_C δ (H.semiconjBy_twistedNorm δ) x h_mem
  · -- `IsRootQuotient.twistedNorm_eq_mul` splits off the root `r` for `z`, which contributes `e ν`
    -- to the norm.
    obtain ⟨r, h_unit, hr, hrδ⟩ := h_root hν_C hν
    obtain ⟨-, h_norm_root⟩ := hz (q ν) hν_C
    obtain ⟨-, h_root_norm⟩ := h_norm_root (e ν) (charpoly_e ν)
    have h_pol : IsRootQuotient (e ν)
        (twistedNorm (Polynomial.map (adeleMap ↑σ)) (finrank E E') (z (q ν))) (e ν) := by
      simpa using h_root_norm
    have h_comm : e ν * e δ = e δ * galoisGf σ (e ν) := by
      rw [← H.map_apply_eq_galoisGf, (hν.map e).eq]
    rw [← H.twistedNorm_conj, ← hrδ, map_twistedNorm e H.map_apply_eq_galoisGf]
    exact IsRootQuotient.twistedNorm_eq_mul h_pol h_comm hr h_unit
  · -- What `IsMatchingPair` says at a conjugate `y⁻¹ * e ν * y`, whose root for `z` is
    -- `y⁻¹ * r * y`.
    obtain ⟨r, -, hr, hrδ⟩ := h_root hν_C hν
    refine ⟨r, hrδ, fun y ↦ ?_⟩
    have hr_conj : IsRootQuotient (y⁻¹ * e ν * y) ((1 : 𝔸f E') • z (q ν))
        ((y⁻¹ * r * y : Gf E' n) : Matrix n n (𝔸f E')) := by
      simpa only [one_smul, inv_inv] using
        isRootQuotient_conj (mul_inv_cancel_right (y⁻¹ * e ν) y) hr
    exact hz_match _ hν_C _ _ (charpoly_conj y ν) hr_conj

/-- The bijection of moves in `New.twisted_trace_identity`. Let `m` send a pair `(y, γ)` over `E`
to the pair `((B (j γ))⁻¹ * y, (A (j γ))⁻¹)` over `E'`. For a pair `(x, δ)` over `E'` with
`φ (x⁻¹ * e δ * σ x) ≠ 0` there are a pair `z` over `E` and a map `J` on rational points such that,
for every pair `p` over `E`, `J` takes the moves from `p` to `z` bijectively onto the moves from
`(x, δ)` to `m p` (onto `∅` if `j p.2` is not good). A move over `E'` from `(x₀, γ)` to `(x₁, γ₁)`
is a rational `a` with `x₁⁻¹ * a * x₀ ∈ K` and `a⁻¹ * γ₁ * τ a = γ`; `hK_split` says that every
`s ∈ K` of twisted norm one splits in `K`. -/
private lemma New.IsMatchingRoots.exists_bijOn_of_ne_zero [IsGalois E E']
    (hK_split : ∀ s ∈ K,
      twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t)
    (H : New.IsBaseChangeMaps σ j ω e) (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (τ : U (1 : Matrix n n E') ≃* U (1 : Matrix n n E'))
    (hτ : ∀ g : U (1 : Matrix n n E'), τ g = ω g)
    (m : Gf E n × U (1 : Matrix n n E) → Gf E' n × U (1 : Matrix n n E'))
    (hm : ∀ p : Gf E n × U (1 : Matrix n n E),
      m p = ((B (j p.snd))⁻¹ * baseChangeGf p.fst, (A (j p.snd))⁻¹))
    {x : Gf E' n} {δ : U (1 : Matrix n n E')} (hφ : φ (x⁻¹ * e δ * galoisGf σ x) ≠ 0) :
    ∃ (z : Gf E n × U (1 : Matrix n n E)) (J : U (1 : Matrix n n E) → U (1 : Matrix n n E')),
      ∀ p : Gf E n × U (1 : Matrix n n E),
        Set.BijOn J
          {a : U (1 : Matrix n n E) |
            z.fst⁻¹ * (stdSpace E n).embFin a * p.fst ∈ K.comap baseChangeGf ∧
              a⁻¹ * z.snd * a = p.snd}
          {g ∈ {g : U (1 : Matrix n n E') |
            (m p).fst⁻¹ * e g * x ∈ K ∧ g⁻¹ * (m p).snd * τ g = δ} | Good (j p.snd)} := by
  -- The twisted norm `ν` of `δ` is good, and the cocycle `A ν * δ` has twisted norm one.
  set ν : U (1 : Matrix n n E') := twistedNorm ω (finrank E E') δ with hν_def
  have hν : SemiconjBy δ (ω ν) ν := H.semiconjBy_twistedNorm δ
  have hν_good : Good ν := R.good_twistedNorm x δ hφ
  have norm_one : twistedNorm ω (finrank E E') (A ν * δ) = 1 := by
    apply H.e_injective
    simpa [inv_mul_eq_one, mul_assoc] using left_eq_mul.mp (R.map_twistedNorm_eq hν_good hν)
  -- A twisted conjugate of `A ν * δ` lies in `K`, by the matching condition at `x`.
  have mem_K : (B ν * x)⁻¹ * e (A ν * δ) * galoisGf σ (B ν * x) ∈ K := by
    obtain ⟨r, hrδ, h_match⟩ := R.exists_inv_mul_eq hν_good hν
    have h_eq : (x⁻¹ * r * x)⁻¹ * (x⁻¹ * e δ * galoisGf σ x) =
        (B ν * x)⁻¹ * e (A ν * δ) * galoisGf σ (B ν * x) :=
      calc _ = x⁻¹ * (r⁻¹ * e δ) * galoisGf σ x := by group
        _ = _ := by simp [hrδ, mul_assoc]
    simpa only [h_eq] using (h_match x).right _ (H.twistedNorm_conj x δ) hφ
  -- It splits in `K` by `hK_split`, hence adelically, hence rationally by the Hasse principle.
  obtain ⟨k, hk, hk_eq⟩ := hK_split _ mem_K <| by
    simpa [norm_one] using H.twistedNorm_conj (B ν * x) (A ν * δ)
  have h_split_ad : e (A ν * δ) = B ν * x * k * (galoisGf σ (B ν * x * k))⁻¹ := by
    rw [map_mul (galoisGf σ) (B ν * x) k, hk_eq]
    group
  obtain ⟨g, hg⟩ := H.exists_ω_eq_inv_mul (A ν * δ) (B ν * x * k) h_split_ad norm_one
  -- Twisting by `g` gives `σ`-fixed elements, which descend to a pair `(y, γ)` over `E`.
  obtain ⟨y, hy⟩ : ∃ y : Gf E n, baseChangeGf y = e g⁻¹ * B ν * x * k :=
    H.exists_baseChangeGf_eq _ (by simp [← H.map_apply_eq_galoisGf, hg, hk_eq, mul_assoc])
  obtain ⟨γ, hγ⟩ : ∃ γ : U (1 : Matrix n n E), j γ = g⁻¹ * ν * g := H.exists_j_eq _ <| by
    simp [eq_inv_mul_of_mul_eq hν, hg, ← (R.commute_inv hν_good).left_comm, mul_assoc]
  -- `a ↦ (g * j a)⁻¹` matches the moves from `p` to `(y, γ)` with those from `(x, δ)` to `m p`.
  refine ⟨(y, γ), fun a ↦ (g * j a)⁻¹, fun p ↦
    ⟨fun a ⟨ha_mem, ha_conj⟩ ↦ ?_, ?_, fun a ⟨⟨ha_mem, ha_conj⟩, hp_good⟩ ↦ ?_⟩⟩
  · -- Well defined: `(g * j a)⁻¹` conjugates `ν` to `j p.2`, and `A`, `B` follow the conjugation.
    have h_semi : SemiconjBy (g * j a)⁻¹ ν (j p.2) := by
      simp [SemiconjBy, ← ha_conj, hγ, mul_assoc]
    obtain ⟨hp_good, hA, hB⟩ := R.good_and_conj_of_semiconjBy (g * j a)⁻¹ hν_good h_semi
    refine ⟨⟨?_, ?_⟩, hp_good⟩
    · simpa [hm, hB, hy, H.map_apply_eq_baseChangeGf, mul_assoc] using inv_mem (mul_mem hk ha_mem)
    · simp [hm, hτ, hA, hg, H.map_apply_eq_self, mul_assoc]
  · simp [H.j_injective.eq_iff]
  · -- Surjective: `a` twists `(A (j p.2))⁻¹`, of twisted norm `j p.2`, to `δ`, so it conjugates
    -- `j p.2` to `ν`; then `(a * g)⁻¹` is `σ`-fixed and descends to a move `a'` over `E`.
    have ha_δ : a⁻¹ * (A (j p.2))⁻¹ * ω a = δ := by simpa only [hm, hτ] using ha_conj
    have h_semi : a⁻¹ * j p.2 = ν * a⁻¹ := H.e_injective <| by
      -- `-map_inv` with `e.map_inv a`: of the inverses under `e`, only that of `a` is pulled out.
      simp [hν_def, ← ha_δ, H.map_apply_eq_galoisGf, H.twistedNorm_conj, -map_inv, e.map_inv a,
        map_twistedNorm e H.map_apply_eq_galoisGf, R.twistedNorm_inv H hp_good]
    obtain ⟨-, hA, hB⟩ := R.good_and_conj_of_semiconjBy _ hp_good h_semi
    obtain ⟨a', ha'_j⟩ : ∃ a' : U (1 : Matrix n n E), j a' = (a * g)⁻¹ :=
      H.exists_j_eq _ (by simp [hg, ← ha_δ, hA, mul_assoc])
    refine ⟨a', ⟨?_, H.j_injective ?_⟩, by simp [ha'_j]⟩
    · simpa [hm, hB, hy, ← H.map_apply_eq_baseChangeGf, ha'_j, mul_assoc] using
        inv_mem (mul_mem ha_mem hk)
    · simp [ha'_j, hγ, ← h_semi, mul_assoc]

end MatchingRoots

/-- Twisted trace identity for a step `E'/E` (`IsStep`) and `σ ≠ 1` in its Galois group. Let
`L ≤ K ≤ stdLevel E' n` with `L` open and `σ`-stable, and let every `s ∈ K` of twisted norm one be
`t * (σ t)⁻¹` with `t ∈ K` (`hK_split`). Then for some `c ≠ 0`, an operator `t` on forms of weight
`κ.baseChange` over `E'` (a) turns translation by `g` into that by `σ g`, (b) keeps `L`-fixed forms,
and (c) has `tr (T' * t) = c * tr T` for Hecke operators `T'`, `T` of a matching pair `(φ, f)`. -/
lemma New.twisted_trace_identity {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E']
    [IsStep (E := E) E' μ] (κ : Weight E) {K L : Subgroup (Gf E' n)} (hK : K ≤ stdLevel E' n)
    (hL : L ≤ K) (hL_open : L.IsOpen) (hL_σ : L.comap (galoisGf σ) = L)
    (hK_split : ∀ s ∈ K,
      twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t) :
    ∃ c ≠ (0 : ℂ), ∃ t : End ℂ ((stdSpace E' n).forms κ.baseChange),
      -- (a) the operator `t` on forms over `E'` turns translation by `g` into translation by `σ g`
      (∀ (g : Gf E' n) (ψ : (stdSpace E' n).forms κ.baseChange),
        t ((stdSpace E' n).formTranslation κ.baseChange g ψ) =
          (stdSpace E' n).formTranslation κ.baseChange (galoisGf σ g) (t ψ)) ∧
      -- (b) `ht`: `t` preserves the `L`-fixed forms
      ∃ ht : ∀ x ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L,
        t x ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L,
        -- (c) for a matching pair of functions, the twisted trace is `c` times the trace
        ∀ (f : Gf E n → ℂ) (φ : U (1 : Matrix n n (𝔸f E')) → ℂ),
        IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K f φ →
        ∀ (T : End ℂ (levelSpace ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf)))
          (T' : End ℂ (levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L)),
          IsOperatorOf ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf) T f →
          IsOperatorOf ((stdSpace E' n).formTranslation κ.baseChange) L T' φ →
          (T' * t.restrict ht).trace ℂ
              (levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L) =
            c * T.trace ℂ
              (levelSpace ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf)) := by
  -- Both traces are weighted sums of orbital terms (`isSampleTotal_twisted_trace`), over pairs
  -- `(y, γ)` for `E` and `(x, δ)` for `E'`. A rational `A ν` and an adelic `B ν`, built from the
  -- roots in `IsMatchingPair`, send `(y, γ)` to a pair `(B⁻¹ y, A⁻¹)` with the same term, `A⁻¹`
  -- having twisted norm `j γ`. By `hK_split` and the Hasse principle every non-zero term over `E'`
  -- is reached up to a move; `IsSampleTotal.mul_eq_mul_of_bijOn` counts the moves.
  have h_wt := exists_trace_mul_weightRep_eq_of_twistedNorm_eq (n := n) hσ κ
  extract_lets j ω ρ at h_wt
  obtain ⟨s, hs, h_wt⟩ := h_wt
  -- `s` intertwines `ρ δ` with `ρ (ω δ)` (`hs`), and `tr (s * ρ δ)` is the character of weight `κ`
  -- at `γ` when `δ` has twisted norm `j γ` (`h_wt`).
  let e : U (1 : Matrix n n E') →* Gf E' n :=
    U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
      (map_one (algebraMap E' (𝔸f E')).mapMatrix)
  have h_emb : (stdSpace E' n).embFin = e := by simp [e, U.map, DFunLike.ext_iff, Gf.val_ext_iff]
  have h_maps : New.IsBaseChangeMaps σ j ω e := New.isBaseChangeMaps μ hσ
  -- The trace formula over `E` (untwisted) and over `E'` (twisted by `σ`, as an automorphism).
  -- `τ` and `θ` are data built by tactics; `erw`: `simp` leaves `σ⁻¹` and `σ` composed as an
  -- unnamed identity ring hom, which `adeleMap_id` matches only up to unfolding.
  let τ : U 1 ≃* U 1 := by
    apply ω.toMulEquiv (mapEnd (map_star_CM ↑σ⁻¹)) <;> ext <;> simp [ω, U.map]
  let θ : Gf E' n ≃* Gf E' n := by
    apply (galoisGf σ).toMulEquiv (galoisGf σ⁻¹) <;> ext <;> simp [U.map, Gf.atPlace,
      RingHom.comp] <;> erw [adeleMap_id]
  have hK_E : K.comap baseChangeGf ≤ stdLevel E n := fun _ h ↦ baseChangeGf_mem_stdLevel.1 (hK h)
  obtain ⟨c, hc, h_forms, h_level, h_tr⟩ :=
    (stdSpace E n).isSampleTotal_twisted_trace κ 1 continuous_id hK_E (L.comap_mono hL)
      (hL_open.preimage continuous_baseChangeGf) rfl 1 (by simp) 1 (by simp)
  have h_tr'_of := (stdSpace E' n).isSampleTotal_twisted_trace κ.baseChange θ
    (continuous_map : Continuous (galoisGf σ⁻¹)) hK hL hL_open hL_σ τ
  rw [h_emb] at h_tr'_of
  obtain ⟨c', hc', ht, ht', h_tr'⟩ := h_tr'_of h_maps.map_apply_eq_galoisGf s hs
  refine ⟨c' / c, div_ne_zero hc' hc,
    (s.compLeft (Gf E' n) ∘ₗ LinearMap.funLeft ℂ (WeylIndex n κ.baseChange.1 → ℂ) θ.symm).restrict
      ht, fun g ψ ↦ ?_, ht', fun f φ h_pair T T' hT hT' ↦ ?_⟩
  · -- The operator precomposes with `σ⁻¹`, which turns translation by `g` into that by `σ g`.
    ext
    simp [show θ.symm (galoisGf σ g) = g from θ.symm_apply_apply g]
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  obtain ⟨Good, A, B, h_roots : New.IsMatchingRoots σ K f φ j ω e Good A B⟩ :=
    New.exists_isMatchingRoots hσ h_pair h_maps
  -- `m` sends a pair over `E` to the pair over `E'` with the same term.
  let m (p : Gf E n × U (1 : Matrix n n E)) : Gf E' n × U (1 : Matrix n n E') :=
    ((B (j p.snd))⁻¹ * baseChangeGf p.fst, (A (j p.snd))⁻¹)
  let F (p : Gf E n × U 1) : ℂ := f (p.fst⁻¹ * (stdSpace E n).embFin p.snd * p.fst) *
    ((stdSpace E n).weightRep κ.1 κ.2 p.snd).trace ℂ _
  let F' (p : Gf E' n × U 1) : ℂ :=
    φ (p.fst⁻¹ * e p.snd * galoisGf σ p.fst) * (ρ p.snd * s).trace ℂ _
  refine IsSampleTotal.mul_eq_mul_of_bijOn (B := U 1) (F := F) F' (h_tr hT) (h_tr' hT') m
    {p | Good (j p.snd)} (fun p hp ↦ ?_) (fun p hp y g ⟨hk, hg⟩ ↦ ?_) fun (x, δ) hx ↦ ?_
  · -- A non-zero term over `E` has a good `j γ`.
    exact h_roots.good_of_apply_ne_zero p.fst p.snd (left_ne_zero_of_mul hp)
  · -- A move from `y` to `m p` keeps the value of `φ`, by twisted `K`-invariance, and the trace.
    have h_val : φ (y.fst⁻¹ * e y.snd * galoisGf σ y.fst) =
        f (p.fst⁻¹ * (stdSpace E n).embFin p.snd * p.fst) := by
      rw [h_roots.apply_inv_mul_embFin_mul_eq h_maps p.fst p.snd hp,
        ← h_roots.apply_inv_mul_mul_galoisGf _ hk ((m p).fst⁻¹ * _ * _)]
      simp [m, ← hg, h_maps.map_apply_eq_galoisGf, τ, mul_assoc]
    have h_trace :
        (ρ y.snd * s).trace ℂ _ = ((stdSpace E n).weightRep κ.1 κ.2 p.snd).trace ℂ _ := by
      simp [m, τ, ← hg, ← h_wt _ _ (h_roots.twistedNorm_inv h_maps hp), ← hs,
        (ρ g⁻¹).trace_mul_comm, s.trace_mul_comm, ← ρ.map_mul g, mul_assoc]
    simp only [F, F', h_val, h_trace]
  -- A non-zero term `(x, δ)` over `E'` is reached from a pair over `E`.
  exact h_roots.exists_bijOn_of_ne_zero hK_split h_maps τ (fun _ ↦ rfl) m (fun _ ↦ rfl)
    (left_ne_zero_of_mul hx)

end TwistedTraceIdentity

end GrhPort2

-- Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
section GrhPort3

/-!
# Base change in prime degree for definite U(n): a weak base change eigenform

Base change of algebraic modular forms on the definite unitary group along a step E'/E of prime
degree (`New.IsStep`), from the twisted trace identity `New.twisted_trace_identity`.

* `New.IsWeakBaseChange`: f' is a weak base change of f off a finite set of places.
* `New.IsLocalMatching`: matching test functions over E and E' above a finite set Z of places.
* `New.exists_isWeakBaseChange_of_matching`: an eigenform over E' that is a weak base change of f
  and has prescribed eigenvalues for the local operators.

Notions from other files that the statements use:
* `New.IsStep E' μ`: `E` contains a primitive 5040th root of unity, `E'` is a CM field, Galois of
  prime degree over `E`, with an integer of trace `1`, and `μ` is a character of the finite ideles
  of `E` with open kernel, trivial on `E^×`, such that `μ (z z̄) = 1` exactly when `z` is an element
  of `E^×` times the norm of a finite idele of `E'`.
* `Z.conjClosure` is `Z ∪ Z̄`, and `New.placesAbove E' Z` is the set of places of `E'` above it.
* `New.sphericalAt π w`: the vectors fixed by the integral elements supported at `w` and `w̄`.
  `New.HasHeckePolyAt f w hw P`: `f` is spherical at `w` and an eigenvector of each `New.heckeSplit`
  there, and `P` is built from the eigenvalues and the norm of `w`.
* `New.IsMatchingPairAbove σ μ Z K f φ`: `(f, φ)` is a matching pair of test functions for the
  twisted trace identity at the places above `Z`, at level `K`.
* `New.heckeFun ρ L F` is the Hecke operator `∑_{g ∈ G/L} F g • ρ g`, `New.levelSpace ρ L` is the
  `L`-fixed space, and `New.Weight.baseChange` is the weight pulled back to `E'`.

## Relation to the literature

Known result: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). Here the lift goes from U(n) over E to U(n) over E' rather than to GL_n, with E'/E tame
and E containing enough roots of unity, and only existence is proved. Hecke polynomials match where
the place splits completely and an auxiliary character is trivial, tame types are kept, and class
sums are compared directly, without stabilisation. Source: J.-P. Labesse, Changement de base CM et
séries discrètes, in On the stabilization of the trace formula, 2011, Cor. 5.3, and Cohomologie,
stabilisation et changement de base, Astérisque 257, 1999; J. Arthur and L. Clozel, Simple algebras,
base change, and the advanced theory of the trace formula, Ann. Math. Studies 120, 1989; local
matching after P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Prop. 2.1 (norms inverted inside O[γ]) and J.-P. Labesse, Fonctions élémentaires et lemme
fondamental pour le changement de base stable, Duke Math. J. 61, 1990.
-/

namespace New

open NumberField Filter Module End Gf Submodule Set

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E']
  [Fintype n] [DecidableEq n]

/-- `f'` is a weak base change of `f` off the set `Z` of places of `E`: `Z` is finite, and for every
place `w` of `E` outside `Z ∪ Z̄` and every place `u` of `E'` above `w`,
* if `w` is unramified in the step (`New.IsStepUnramifiedAt`) and `f` is spherical at `w`, then
`f'` is spherical at `u`;
* if `w` is matched (`New.IsMatched`: `μ` is trivial on `E_w^×`, and each place above `w` has the
  norm of `w` and is moved by every `σ ≠ 1`) and split, then for every Hecke polynomial `P` of `f`
  at `w` (`New.HasHeckePolyAt`) the place `u` is split and `P` is a Hecke polynomial of `f'` at
  `u`. -/
def IsWeakBaseChange (μ : (𝔸f E)ˣ →* ℂˣ) {M M' : Type} (Z : Set (FinPlace E))
    (f : Gf E n → M → ℂ) (f' : Gf E' n → M' → ℂ) : Prop :=
  Z.Finite ∧ ∀ w : FinPlace E, w ∉ Z.conjClosure → ∀ u : FinPlace E', u.below E = w →
    (IsStepUnramifiedAt E' μ w → f ∈ sphericalAt (rightRegular ℂ (Gf E n) (M → ℂ)) w →
      f' ∈ sphericalAt (rightRegular ℂ (Gf E' n) (M' → ℂ)) u) ∧
    (IsMatched E' μ w → ∀ (hw : w.IsSplit) (P : Polynomial ℂ), HasHeckePolyAt f w hw P →
      ∃ hu : u.IsSplit, HasHeckePolyAt f' u hu P)

/-- Matching local data above a set `Z` of places of `E`, for groups `G`, `G'` mapped into the
finite adelic unitary groups over `E` and `E'` by `a`, `a'`. There are `σ ≠ 1` in `Gal(E'/E)` and
retractions `r`, `r'` (`New.IsLocalRetraction`: `a` lands in the elements supported on `Z ∪ Z̄`,
`r ∘ a = id`, and the kernel of `r` is the elements trivial on `Z`; likewise for `a'`, `r'` and the
places of `E'` above `Z`) such that
* each `F j` is bi-invariant under `L`, and each `F' j` under `L'`;
* `Z` is finite, and `L'` is stable under `σ` (through `r'`);
* the preimage of `L'` in `Gf E' n` is open, and its preimage under base change is the preimage
  of `L` in `Gf E n`;
* some level `K` between the preimage of `L'` and the integral level above `Z` has split
  `σ`-cocycles (`New.CocyclesSplit`), and for `j ∈ P` the pair `(F j ∘ r, F' j ∘ r')` matches above
  `Z` at level `K`. -/
def IsLocalMatching (μ : (𝔸f E)ˣ →* ℂˣ) (Z : Set (FinPlace E)) {G G' J : Type*} [Group G]
    [Group G'] (a : G →* Gf E n) (a' : G' →* Gf E' n) (L : Subgroup G) (L' : Subgroup G')
    (P : Set J) (F : J → G → ℂ) (F' : J → G' → ℂ) : Prop :=
  ∃ σ ≠ (1 : Gal(E'/E)), ∃ (r : Gf E n →* G) (r' : Gf E' n →* G'),
    ((∀ j : J, IsHeckeFunction L (F j) ∧ IsHeckeFunction L' (F' j)) ∧
      IsLocalRetraction a r Z ∧
      IsLocalRetraction a' r' (placesAbove E' Z) ∧
      Z.Finite ∧
      ∀ k : Gf E' n, r' (galoisGf σ k) ∈ L' ↔ r' k ∈ L') ∧
    (L'.comap r').comap baseChangeGf = L.comap r ∧
    (L'.comap r').IsOpen ∧
    ∃ K ∈ Icc (L'.comap r') (localLevel n (placesAbove E' Z)),
      CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ) ∧
      P ⊆ {j : J | IsMatchingPairAbove σ μ Z K (F j ∘ r) (F' j ∘ r')}

variable {μ : (𝔸f E)ˣ →* ℂˣ}

/-- For the empty set of places and trivial local groups, the constant functions 1 are matching
local data (`New.IsLocalMatching`). -/
lemma isLocalMatching_empty [hμ : IsStep (E := E) E' μ] :
    IsLocalMatching μ ∅ (1 : Unit →* Gf E n) (1 : Unit →* Gf E' n) ⊤ ⊤ {()} 1 1 := by
  -- Take the whole group for `K`; the idempotent of the empty set of places is `0`.
  have h_idem : idem ∅ = (0 : 𝔸f E') := by
    ext u
    simp
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E'/E), σ ≠ 1 := hμ.exists_gal_ne_one
  -- Take some `σ ≠ 1` and the trivial retractions. The empty set is finite, and `⊤` is open and
  -- `σ`-stable, with pull-back `⊤` under base change.
  refine ⟨σ, hσ, 1, 1, ⟨?_, ?_, ?_, toFinite _, by simp⟩, by simp, isOpen_univ, ⊤, ?_, ?_, ?_⟩
  · simp [IsHeckeFunction, toFinite]
  · simp [IsLocalRetraction, trivialOn]
  · simp [IsLocalRetraction, trivialOn, placesAbove]
  · -- The level above no place is the whole group.
    exact ⟨le_top, fun g _ ↦ mem_localLevel.mpr (by simp [placesAbove])⟩
  · -- Above no place every cocycle splits, with `t = 1`.
    exact fun s _ _ ↦ ⟨1, Subgroup.mem_top 1, by simp [placesAbove, h_idem]⟩
  · -- With the idempotent `0`, the matching conditions for the constant functions `1` hold.
    simp [placesAbove, IsMatchingPair, IsNormRoot, IsRootQuotient, twistedNorm_map_eq_prod, h_idem]

/-- Let `S` be a `σ`-stable set of places of `E'`. Suppose that `K` contains the elements trivial on
`S` and that its `σ`-cocycles split on `S` (`New.CocyclesSplit`: each `s ∈ K` of twisted norm
`s · σ s ⋯ σ^{q-1} s = 1` has some `t ∈ K` that is `1` off `S` with `t⁻¹ * s * σ t = 1` on `S`), and
that `N` does the same with `S` and `Sᶜ` exchanged. Then every `s ∈ K ⊓ N` of twisted norm `1` is a
coboundary: `σ t = s⁻¹ * t` for some `t ∈ K ⊓ N`. -/
lemma exists_mem_inf_galoisGf_eq_inv_mul_of_cocyclesSplit {σ : Gal(E'/E)} {S : Set (FinPlace E')}
    {K N : Subgroup (Gf E' n)}
    {q : ℕ} (S_σ : ∀ w : FinPlace E', w.comap σ ∈ S ↔ w ∈ S) (hK : trivialOn n S ≤ K)
    (hN : trivialOn n Sᶜ ≤ N) (K_coh : CocyclesSplit q (idem S) K (galoisGf σ))
    (N_coh : CocyclesSplit q (idem Sᶜ) N (galoisGf σ)) (s : Gf E' n) (hs : s ∈ K ⊓ N)
    (hs_norm : twistedNorm (galoisGf σ) q s = 1) : ∃ t ∈ K ⊓ N, galoisGf σ t = s⁻¹ * t := by
  obtain ⟨hs_K, hs_N⟩ := Subgroup.mem_inf.mp hs
  obtain ⟨t, t_mem, t_off, ht⟩ := K_coh s hs_K hs_norm
  obtain ⟨t', t'_mem, t'_off, ht'⟩ := N_coh s hs_N hs_norm
  -- Place by place: `t` is `1` off `S` and satisfies `σ t = s⁻¹ * t` on `S`; `t'` is `1` on `S`
  -- and satisfies `σ t' = s⁻¹ * t'` off `S`. So `t * t'` solves the equation everywhere.
  have t_triv : t ∈ trivialOn n Sᶜ := by rwa [← idem_compl, idem_smul_eq_iff_mem_trivialOn] at t_off
  have t'_triv : t' ∈ trivialOn n S := by
    rwa [idem_compl, sub_sub_cancel, idem_smul_eq_iff_mem_trivialOn] at t'_off
  have ht_triv : t⁻¹ * s * galoisGf σ t ∈ trivialOn n S := idem_smul_eq_iff_mem_trivialOn.mp ht
  have ht'_triv : t'⁻¹ * s * galoisGf σ t' ∈ trivialOn n Sᶜ := idem_smul_eq_iff_mem_trivialOn.mp ht'
  -- At a place where `r⁻¹ * s * σ r` is `1`, the component of `σ r` is that of `s⁻¹ * r`.
  have galoisGf_atPlace_eq (r : Gf E' n) (w : FinPlace E')
      (hr : (r⁻¹ * s * galoisGf σ r).atPlace w = 1) :
      (galoisGf σ r).atPlace w = (s.atPlace w)⁻¹ * r.atPlace w := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at hr
    rw [hr, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨t * t', mul_mem ⟨t_mem, hN t_triv⟩ ⟨hK t'_triv, t'_mem⟩, Gf.ext fun w ↦ ?_⟩
  by_cases hw : w ∈ S
  · -- `t'` is `1` at `w` and at `w.comap σ`.
    have h_t' : atPlace w t' = 1 := mem_trivialOn.mp t'_triv w hw
    have h_σt' : atPlace w (galoisGf σ t') = 1 := by
      rw [atPlace_galoisGf σ t' rfl, mem_trivialOn.mp t'_triv _ ((S_σ w).mpr hw), map_one]
    have h_σt : atPlace w (galoisGf σ t) = (atPlace w s)⁻¹ * atPlace w t :=
      galoisGf_atPlace_eq t w (mem_trivialOn.mp ht_triv w hw)
    simp only [map_mul, map_inv, h_t', h_σt', h_σt, mul_one]
  · -- `t` is `1` at `w` and at `w.comap σ`.
    have h_t : atPlace w t = 1 := mem_trivialOn.mp t_triv w hw
    have h_σt : atPlace w (galoisGf σ t) = 1 := by
      rw [atPlace_galoisGf σ t rfl, mem_trivialOn.mp t_triv _ (fun h ↦ hw ((S_σ w).mp h)), map_one]
    have h_σt' : atPlace w (galoisGf σ t') = (atPlace w s)⁻¹ * atPlace w t' :=
      galoisGf_atPlace_eq t' w (mem_trivialOn.mp ht'_triv w hw)
    simp only [map_mul, map_inv, h_t, h_σt, h_σt', one_mul]

/-- Let `t` be a linear map with `t (π g x) = π (σ g) (t x)`, and let `u` and `u.comap σ` be split.
On a vector `x` such that `t x` is spherical at `u`, `t` carries the Hecke operator `T_j` at
`u.comap σ` (`New.heckeSplit`) to the one at `u`. -/
lemma map_heckeSplit_comap {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf E' n) W} {σ : Gal(E'/E)} {t : End ℂ W}
    (ht : ∀ (g : Gf E' n) (x : W), t (π g x) = π (galoisGf σ g) (t x)) {u : FinPlace E'}
    (hσu : (u.comap σ).IsSplit) (hu : u.IsSplit) (j : ℕ) {x : W} (hx : t x ∈ sphericalAt π u) :
    t (heckeSplit π hσu j x) = heckeSplit π hu j (t x) := by
  -- View `E'` as an extension of itself through `σ`: `u.comap σ` is the place below `u`.
  let algebra_σ : Algebra E' E' := σ.toAlgHom.toAlgebra
  refine (map_heckeSplit hσu j t fun g _hg ↦ ht g x).trans
    (heckeSplit_comp_baseChangeGf hu hσu (fun y ↦ ?_) hx fun k hk ↦ ?_)
  · -- Through `σ`, the adele `σ⁻¹ (singleAdele u y)` has component `y` at `u`.
    refine ⟨adeleMap ↑σ⁻¹ (singleAdele u y) _, ?_⟩
    have h_comp : (algebraMap E' E').comp (↑σ⁻¹ : E' →+* E') = RingHom.id E' :=
      σ.toRingEquiv.comp_symm
    have h_eval : adeleMap (algebraMap E' E') (adeleMap ↑σ⁻¹ (singleAdele u y)) u = y := by
      rw [adeleMap_adeleMap, h_comp, adeleMap_id, singleAdele_same]
    rwa [adeleMap_apply (algebraMap E' E') rfl] at h_eval
  · -- Only `u` lies above `u.comap σ` for the map `σ`, so `k = 1`.
    have only_u (v : FinPlace E') (hv_below : v.below E' = u.below E') : v = u :=
      v.ext (Ideal.comap_injective_of_surjective _ (MulAction.surjective σ)
        (congrArg (·.asIdeal) hv_below))
    have k_eq : k = 1 := eq_of_supportedOn hk (one_mem _) fun v ⟨hv_below, hv_ne⟩ ↦
      absurd (only_u v hv_below) (notMem_singleton_iff.mp hv_ne)
    simp [k_eq]

section LocalOperators

variable {G M ι : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

/-- The `L`-fixed vectors that are generalised eigenvectors of the Hecke operator of `F i` for
the eigenvalue `θ i`, for every `i`. -/
noncomputable def heckeGenEigenspace (L : Subgroup G) (F : ι → G → ℂ) (θ : ι → ℂ) :
    Submodule ℂ M :=
  levelSpace ρ L ⊓ ⨅ i : ι, (heckeFun ρ L (F i)).maxGenEigenspace (θ i)

@[simp]
lemma mem_heckeGenEigenspace {ρ : Representation ℂ G M} {L : Subgroup G} {F : ι → G → ℂ}
    {θ : ι → ℂ} {x : M} :
    x ∈ heckeGenEigenspace ρ L F θ ↔
      x ∈ levelSpace ρ L ∧ ∀ i : ι, x ∈ (heckeFun ρ L (F i)).maxGenEigenspace (θ i) := by
  simp only [heckeGenEigenspace, Submodule.mem_inf, Submodule.mem_iInf]

/-- `T` has non-zero trace on `Y ⊓ W` for every subrepresentation `W` containing `f` such that
`Y ⊓ W` is finite-dimensional and preserved by `T`. -/
def HasNonzeroTraceAround (T : Module.End ℂ M) (Y : Submodule ℂ M) (f : M) : Prop :=
  ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite ℂ ↥(Y ⊓ W.toSubmodule) →
    ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
      (T.restrict h_maps).trace ℂ ↥(Y ⊓ W.toSubmodule) ≠ 0

/-- `g` is fixed by `L`, and the Hecke operator of each `F i` multiplies it by `θ i`. The vector
`g` may be zero. -/
structure IsHeckeEigenvector (L : Subgroup G) (F : ι → G → ℂ) (θ : ι → ℂ) (g : M) : Prop where
  /-- `g` is fixed by `L`. -/
  mem_levelSpace : g ∈ levelSpace ρ L
  /-- The operator of `F i` multiplies `g` by `θ i`. -/
  heckeFun_apply (i : ι) : heckeFun ρ L (F i) g = θ i • g

end LocalOperators

/-- A group `G` with a map `a` to the finite adelic unitary group acts on the forms of weight `κ`
by right translation through `a`. -/
noncomputable abbrev localFormTranslation (κ : Weight E) {G : Type*} [Group G]
    (a : G →* Gf E n) : Representation ℂ G ((stdSpace E n).forms κ) :=
  ((stdSpace E n).formTranslation κ).comp a

/-- Let `w` be a place of `E` off `Z ∪ Z̄`, let `M` contain the elements trivial above `Z ∪ Z̄`, and
let the local level `m u` be the maximal compact subgroup `localIntGL n u` at each place `u` above
`w` or `w̄`. Then the integral elements supported on a set `S` of such places lie in `M` and in the
level given by `m` at the places not above `Z ∪ Z̄`. -/
lemma inf_supportedOn_le_inf_localLevel {Z : Set (FinPlace E)} {M : Subgroup (Gf E' n)}
    {m : (u : FinPlace E') → Subgroup (GL n (LocField u))}
    (hM : trivialOn n (placesAbove E' Z) ≤ M) {w : FinPlace E} (hw : w ∉ Z.conjClosure)
    (hm : ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) :
    stdLevel E' n ⊓ supportedOn n S ≤ M ⊓ localLevel n (placesAbove E' Z)ᶜ m := by
  rintro g ⟨g_int, g_supp⟩
  have g_one (u : FinPlace E') (hu : u ∉ placesAbove E' {w}) : g.atPlace u = 1 :=
    mem_supportedOn.mp g_supp u (fun h ↦ hu (hS h))
      (fun h ↦ hu (star_mem_placesAbove.mp (hS h)))
  have h_disjoint (u : FinPlace E') (huZ : u ∈ placesAbove E' Z) : u ∉ placesAbove E' {w} := by
    intro hu_w
    have h_Z : u.below E ∈ Z ∨ star (u.below E) ∈ Z := by simpa [placesAbove] using huZ
    apply hw
    obtain rfl | rfl : u.below E = w ∨ star (u.below E) = w := by simpa [placesAbove] using hu_w
    all_goals simpa [or_comm] using h_Z
  refine ⟨hM (mem_trivialOn.mpr fun u hu ↦ g_one u (h_disjoint u hu)),
    mem_localLevel.mpr fun u _ ↦ ?_⟩
  by_cases hu : u ∈ placesAbove E' {w}
  · rw [hm u hu]
    exact mem_stdLevel_iff.mp g_int u
  · simp [g_one u hu]

/-- A non-zero function `f` is an eigenform (`New.IsEigenform`) as soon as it has a Hecke polynomial
at every split place `w` outside `S` at which the open subgroup `H` contains the maximal compact
subgroup, provided almost all places are outside `S`. -/
lemma exists_isEigenform_of_hasHeckePolyAt [HasPrimitiveRoot5040 E] {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf E n → M → ℂ} (hf : f ≠ 0) {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S : Set (FinPlace E)} (hS : ∀ᶠ w : FinPlace E in cofinite, w ∉ S)
    (h_poly : ∀ (w : FinPlace E) (hw : w.IsSplit), w ∉ S → maxCompactAt n w ≤ H →
      ∃ P : Polynomial ℂ, HasHeckePolyAt f w hw P) :
    ∃ P : FinPlace E → Polynomial ℂ, IsEigenform f P := by
  have h_exists (w : FinPlace E) : ∃ P : Polynomial ℂ,
      ∀ hw : w.IsSplit, w ∉ S → maxCompactAt n w ≤ H → HasHeckePolyAt f w hw P := by
    by_cases hw : w.IsSplit ∧ w ∉ S ∧ maxCompactAt n w ≤ H
    · obtain ⟨h_split, h_off, h_max⟩ := hw
      exact (h_poly w h_split h_off h_max).imp fun P hP _ _ _ ↦ hP
    · exact ⟨0, fun h_split h_off h_max ↦ absurd ⟨h_split, h_off, h_max⟩ hw⟩
  choose P hP using h_exists
  have h_eventually : ∀ᶠ w : FinPlace E in cofinite,
      w.q.Prime → ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (P w) := by
    filter_upwards [eventually_maxCompactAt_le hH, hS] with w h_max h_off h_prime
    exact ⟨isSplit_of_q_prime h_prime, hP w (isSplit_of_q_prime h_prime) h_off h_max⟩
  exact ⟨P, hf, h_eventually⟩

/-- Let `g` be trivial on `Z`. If its image over `E'` lies in the level `m` at the places not above
`Z`, it lies in the level `m` at all places, since its components above `Z ∪ Z̄` are `1`. -/
lemma baseChangeGf_mem_localLevel_univ {Z : Set (FinPlace E)}
    {m : (u : FinPlace E') → Subgroup (GL n (LocField u))} {g : Gf E n} (g_off : g ∈ trivialOn n Z)
    (g_level : baseChangeGf g ∈ localLevel n (placesAbove E' Z)ᶜ m) :
    baseChangeGf g ∈ localLevel n univ m := by
  refine mem_localLevel.mpr fun u _ ↦ ?_
  by_cases hu : u ∈ placesAbove E' Z
  · -- Above `Z ∪ Z̄` the image has the component of `g` at a place of `Z ∪ Z̄`, which is `1`.
    have hg_below : g.atPlace (u.below E) = 1 := by
      obtain h | h : u.below E ∈ Z ∨ star (u.below E) ∈ Z := by simpa [placesAbove] using hu
      · exact mem_trivialOn.mp g_off _ h
      · exact atPlace_star_eq_one_iff.mp (mem_trivialOn.mp g_off _ h)
    simp [atPlace_baseChangeGf, hg_below]
  · exact mem_localLevel.mp g_level u hu

/-- Let `(f₁, φ₁)`, `(f₂, φ₂)`, `(f₃, φ₃)` be matching pairs above `Z`, `X`, `Y` at levels `K`, `B`,
`C`. If the places of `E'` above `X` and above `Y` are disjoint and together are the places not
above `Z` (said with their idempotents), the products form a matching pair at all places, at level
`K ⊓ (B ⊓ C)`. -/
lemma IsMatchingPairAbove.mul_mul {σ : Gal(E'/E)} {Z X Y : Set (FinPlace E)}
    {K B C : Subgroup (Gf E' n)} {f₁ f₂ f₃ : Gf E n → ℂ} {φ₁ φ₂ φ₃ : Gf E' n → ℂ}
    (pair_Z : IsMatchingPairAbove σ μ Z K f₁ φ₁) (pair_X : IsMatchingPairAbove σ μ X B f₂ φ₂)
    (pair_Y : IsMatchingPairAbove σ μ Y C f₃ φ₃)
    (idem_mul : idem (placesAbove E' X) * idem (placesAbove E' Y) = 0)
    (idem_add : idem (placesAbove E' X) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' Z)) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf (K ⊓ (B ⊓ C))
      (f₁ * (f₂ * f₃)) (φ₁ * (φ₂ * φ₃)) := by
  have star_idem_above (S : Set (FinPlace E)) :
      star (idem (placesAbove E' S)) = idem (placesAbove E' S) := by simp [star_idem, preimage]
  have pair_XY : IsMatchingPair (adeleMap_star σ) (finrank E E') (1 - idem (placesAbove E' Z))
      (kerCompNorm E' μ) baseChangeGf (B ⊓ C) (f₂ * f₃) (φ₂ * φ₃) := by
    rw [← idem_add]
    exact IsMatchingPair.mul pair_X pair_Y idem_mul (idem_mul_self _) (idem_mul_self _)
      (star_idem_above X) (star_idem_above Y)
  -- Split `1` as the idempotent of the places above `Z` plus its complement.
  have h_orth : idem (placesAbove E' Z) * (1 - idem (placesAbove E' Z)) = 0 := by
    simp [mul_sub, idem_mul_self]
  have h_compl_idem : (1 - idem (placesAbove E' Z)) * (1 - idem (placesAbove E' Z)) =
      1 - idem (placesAbove E' Z) := by simp [mul_sub, sub_mul, idem_mul_self]
  have h_compl_star : star (1 - idem (placesAbove E' Z)) = 1 - idem (placesAbove E' Z) := by
    simp [star_idem_above]
  rw [← add_sub_cancel (idem (placesAbove E' Z)) (1 : 𝔸f E')]
  exact IsMatchingPair.mul pair_Z pair_XY h_orth (idem_mul_self _) h_compl_idem (star_idem_above Z)
    h_compl_star

/-- A matched place (`New.IsMatched`) is unramified in the step (`New.IsStepUnramifiedAt`): some
`σ ≠ 1` moves each place above it, so it is not in the inertia group, and `μ` is trivial on
`E_w^×`. -/
lemma IsMatched.isStepUnramifiedAt [hμ : IsStep (E := E) E' μ]
    {w : FinPlace E} (hw : IsMatched E' μ w) :
    IsStepUnramifiedAt E' μ w := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E'/E), σ ≠ 1 := hμ.exists_gal_ne_one
  -- `μ` is trivial on `E_w^×`, and every `τ ≠ 1` moves each place above `w`.
  obtain ⟨μ_trivial, h_above⟩ := hw
  rintro u rfl
  obtain ⟨-, h_moved⟩ := h_above u rfl
  exact { exists_notMem_inertia := ⟨σ, notMem_inertia_of_comap_ne (h_moved σ hσ)⟩
          apply_localNorm_eq_one := fun x _hx ↦ μ_trivial (localNorm E u x) }

/-- In prime degree, let `σ ≠ 1` be in the Galois group and let `p` be a property of places of
`E'` that passes from each place `u` to `u.comap σ`. Then `p` passes from `v` to every place `u`
above the same place of `E`. -/
lemma FinPlace.induction_on_comap [IsGalois E E'] [Fact (finrank E E').Prime] {σ : Gal(E'/E)}
    (hσ : σ ≠ 1) {p : FinPlace E' → Prop} (h_comap : ∀ u : FinPlace E', p u → p (u.comap σ))
    {u v : FinPlace E'} (h_below : v.below E = u.below E) (hv : p v) : p u := by
  -- `σ` generates the Galois group, which is transitive on the places above a given place.
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(E'/E), v.comap τ = u := FinPlace.exists_gal_comap_eq h_below
  obtain ⟨i, hi⟩ : ∃ i : Fin (finrank E E'), σ ^ i.val = τ :=
    (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective τ
  have h_pow (k : ℕ) : p (v.comap (σ ^ k : Gal(E'/E))) := by
    induction k with
    | zero => exact hv
    | succ k ih => exact h_comap _ ih
  rw [← hτ, ← hi]
  exact h_pow i.val

/-- Let the operators of the `F j` and the spherical operators at the places `u x` commute on the
finite-dimensional `L`-fixed vectors (`New.IsCommutingHeckeFamily`); let `f` be fixed by
`trivialOn n S ⊓ L`, with eigenvalue `ev y` for the spherical operator `op y`; and inside every
subrepresentation through `f` let the operator of `F j₀` have non-zero trace on the generalised
`θ`-eigenspace of the `F (o i)` (`New.HasNonzeroTraceAround`). Then it has non-zero trace on the
`L`-fixed joint generalised eigenspace for `θ` on the `F (o i)` and `ev` on the `op y`. -/
lemma trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround {W A : Type*}
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W} [Group A] {a : A →* Gf E n}
    {S : Set (FinPlace E)} {L : Subgroup (Gf E n)} {L₀ : Subgroup A} {J X ι Y : Type*}
    {F : J → A → ℂ} {u : X → FinPlace E} {hu : ∀ x : X, (u x).IsSplit}
    (h_family : IsCommutingHeckeFamily π S a L L₀ F hu) [Module.Finite ℂ (levelSpace π L)]
    {f : W} (hf_fixed : f ∈ levelSpace π (trivialOn n S ⊓ L)) {op : Y → X × ℕ} {ev : Y → ℂ}
    (hf_eigen : ∀ y : Y, f ∈ eigenspace (heckeSplit π (hu (op y).1) (op y).2) (ev y))
    {o : ι → J} {θ : ι → ℂ} {j₀ : J}
    (h_trace : HasNonzeroTraceAround (π.comp a) (heckeFun (π.comp a) L₀ (F j₀))
      (heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ) f)
    (h_maps : ∀ x ∈ levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
        (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i),
      heckeFamily π a L₀ F hu (.inl j₀) x ∈ levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
        (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i)) :
    LinearMap.trace ℂ _ ((heckeFamily π a L₀ F hu (.inl j₀)).restrict h_maps) ≠ 0 := by
  -- The vectors fixed by the part of `L` trivial on `S` that are generalised eigenvectors of the
  -- spherical operators form a subrepresentation `V` through `f`; the space of the conclusion
  -- is the generalised `θ`-eigenspace inside `V`.
  let V : Submodule ℂ W := levelSpace π (trivialOn n S ⊓ L) ⊓
    ⨅ y : Y, (heckeSplit π (hu (op y).1) (op y).2).maxGenEigenspace (ev y)
  have hf_mem : f ∈ V :=
    ⟨hf_fixed, (mem_iInf _).mpr fun y ↦ eigenspace_le_maxGenEigenspace (hf_eigen y)⟩
  have V_stable : ∀ (k : A), ∀ x ∈ V, π.comp a k x ∈ V := fun k x ⟨hx_fixed, hx_eigen⟩ ↦
    ⟨h_family.apply_mem k x hx_fixed, (mem_iInf _).mpr fun y ↦ mapsTo_maxGenEigenspace_of_comm
      (h_family.commute_heckeSplit k _ _) _ ((mem_iInf _).mp hx_eigen y)⟩
  have h_space : levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
      (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i) =
        heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ ⊓ V := by
    rw [h_family.levelSpace_eq, iInf_sum, inf_inf_inf_comm]
    rfl
  have h_finite : Module.Finite ℂ ↥(heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ ⊓ V) :=
    finiteDimensional_of_le ((inf_le_inf inf_le_left inf_le_left).trans h_family.levelSpace_eq.ge)
  revert h_maps
  rw [h_space]
  exact h_trace ⟨V, V_stable⟩ hf_mem h_finite

/-- A form is fixed by `K` under the translation of forms iff its underlying function is fixed by
`K` under right translation of functions. -/
private lemma mem_levelSpace_formTranslation_iff {κ : Weight E} {K : Subgroup (Gf E n)}
    {f : (stdSpace E n).forms κ} :
    f ∈ levelSpace ((stdSpace E n).formTranslation κ) K ↔
      f.val ∈ levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) K := by simp
      [mem_levelSpace, Subtype.ext_iff]

/-- Let `f` be a form of weight `κ` over `E`, `g` a form of weight `κ.baseChange` over `E'`, and
`Z` a finite set of places of `E`. Suppose that for every place `w ∉ Z ∪ Z̄` at which `f` is
spherical: if `w` is unramified in the step, `g` is spherical at every place above `w`
(`h_spherical`); and if `w` is split and matched and `f` has eigenvalue `t i` for the `i`-th
spherical operator at `w`, then `g` has eigenvalue `t i` for the `i`-th spherical operator at
every split place above `w` (`h_eigen`). Then `g` is a weak base change of `f` off `Z`. -/
lemma isWeakBaseChange_of_forall_heckeSplit_eq_smul [hμ : IsStep (E := E) E' μ]
    {κ : Weight E} {f : (stdSpace E n).forms κ}
    {g : (stdSpace E' n).forms κ.baseChange} {Z : Set (FinPlace E)} (hZ : Z.Finite)
    (h_spherical : ∀ w : FinPlace E, w ∉ Z.conjClosure → IsStepUnramifiedAt E' μ w →
      f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w → ∀ u : FinPlace E', u.below E = w →
        g ∈ sphericalAt ((stdSpace E' n).formTranslation κ.baseChange) u)
    (h_eigen : ∀ w : FinPlace E, w ∉ Z.conjClosure → ∀ hw : w.IsSplit, IsMatched E' μ w →
      f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w → ∀ t : ℕ → ℂ,
      (∀ i : ℕ, heckeSplit ((stdSpace E n).formTranslation κ) hw i f = t i • f) →
      ∀ (u : FinPlace E') (hu : u.IsSplit), u.below E = w → ∀ i : ℕ,
        heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g) :
    IsWeakBaseChange μ Z f.val g.val := by
  refine ⟨hZ, fun w hw u hu_below ↦ ⟨fun h_unram hf ↦ ?_, fun h_matched hw_split P hP ↦ ?_⟩⟩
  · exact mem_levelSpace_formTranslation_iff.mp
      (h_spherical w hw h_unram (mem_levelSpace_formTranslation_iff.mpr hf) u hu_below)
  · obtain ⟨hf, t, rfl, ht⟩ := (hasHeckePolyAt_iff hw_split).mp hP
    -- `u` is split because `w` is, and has the same norm as `w` because `w` is matched.
    have hu_split : u.IsSplit :=
      ne_of_apply_ne (FinPlace.below E) (by rwa [below_star, hu_below])
    obtain ⟨-, h_above⟩ := id h_matched
    have h_norm : u.q = w.q := (h_above u hu_below).left
    exact ⟨hu_split, (hasHeckePolyAt_iff hu_split).mpr
      ⟨h_spherical w hw h_matched.isStepUnramifiedAt hf u hu_below, t, by rw [h_norm],
        h_eigen w hw hw_split h_matched hf t ht u hu_split hu_below⟩⟩

/-- Let `m` be a base change level below the stabiliser of the form `f` (`New.IsBaseChangeLevel`).
For a place `w` that is unramified in the step and at which `f` is spherical, each `m u` with `u`
above `w` or `w̄` is the maximal compact subgroup `localIntGL n u`. -/
private lemma IsBaseChangeLevel.eq_localIntGL_of_mem_sphericalAt {σ : Gal(E'/E)} {κ : Weight E}
    {f : (stdSpace E n).forms κ} {m : (u : FinPlace E') → Subgroup (GL n (LocField u))}
    (hm : IsBaseChangeLevel σ μ (rightStabilizer f.val) m) {w : FinPlace E}
    (hw_unram : IsStepUnramifiedAt E' μ w)
    (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) :
    ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u := by
  refine hm.eq_localIntGL w hw_unram ?_
  simpa [LE.le, funext_iff] using mem_levelSpace_formTranslation_iff.mp hf

/-- Facts about a level `𝓛` over `E'` used in the proof of
`New.exists_isWeakBaseChange_of_matching`, for a form `f` over `E` and sets `Z`, `X` of places of
`E`. The level `𝓛` is `L₁` intersected with the maximal level above the split matched places of
`X` and with a subgroup `C` for the remaining places, and `𝓛 ≤ K₁ ≤ New.stdLevel E' n`; matching
pairs above `Z` have level `K`. -/
private structure IsTransferLevel (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {κ : Weight E}
    (f : (stdSpace E n).forms κ) (Z X : Set (FinPlace E)) (K L₁ K₁ C 𝓛 : Subgroup (Gf E' n)) :
    Prop where
  /-- `K₁` consists of integral elements. -/
  le_stdLevel : K₁ ≤ stdLevel E' n
  /-- `𝓛` lies in `K₁`. -/
  le : 𝓛 ≤ K₁
  /-- `𝓛` is open. -/
  isOpen : 𝓛.IsOpen
  /-- `𝓛` is stable under `σ`. -/
  comap_galoisGf : 𝓛.comap (galoisGf σ) = 𝓛
  /-- The elements of `K₁` of twisted norm `1` are coboundaries in `K₁`. -/
  exists_coboundary (s : Gf E' n) (hs : s ∈ K₁)
    (hs_norm : twistedNorm (galoisGf σ) (finrank E E') s = 1) : ∃ t ∈ K₁, galoisGf σ t = s⁻¹ * t
  /-- `𝓛` is `L₁`, intersected with the maximal level above `X` and with `C`. -/
  eq_inf : 𝓛 = L₁ ⊓ (localLevel n (placesAbove E' X) ⊓ C)
  /-- Elements supported above `Z ∪ Z̄` lie in the maximal level above `X` and in `C`. -/
  supportedOn_le : supportedOn n (placesAbove E' Z) ≤ localLevel n (placesAbove E' X) ⊓ C
  /-- Elements supported above `X ∪ X̄` lie in `C`. -/
  supportedOn_placesAbove_le : supportedOn n (placesAbove E' X) ≤ C
  /-- The places of `X` are split. -/
  isSplit (w : FinPlace E) (hw : w ∈ X) : w.IsSplit
  /-- The places of `X` are matched. -/
  isMatched (w : FinPlace E) (hw : w ∈ X) : IsMatched E' μ w
  /-- The places of `X` lie off `Z ∪ Z̄`. -/
  notMem_conjClosure (w : FinPlace E) (hw : w ∈ X) : w ∉ Z.conjClosure
  /-- For `w ∈ X`, `𝓛` contains the integral elements supported above `w` and `w̄`. -/
  kf_inf_supportedOn_le (w : FinPlace E) (hw : w ∈ X) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) : stdLevel E' n ⊓ supportedOn n S ≤ 𝓛
  /-- A product of a matching pair above `Z` of level `K`, a matching pair above `X` of maximal
  level and the indicator function of `C` is a matching pair of level `K₁`. -/
  isMatchingPair_mul {f₁ f₂ : Gf E n → ℂ} {φ₁ φ₂ : Gf E' n → ℂ}
    (h₁ : IsMatchingPairAbove σ μ Z K f₁ φ₁)
    (h₂ : IsMatchingPairAbove σ μ X (localLevel n (placesAbove E' X)) f₂ φ₂) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K₁
      (f₁ * (f₂ * (indicator C 1 ∘ baseChangeGf (E' := E')))) (φ₁ * (φ₂ * indicator C 1))
  /-- `f` is fixed by the elements of `𝓛` over `E` that are trivial on `Z`. -/
  mem_levelSpace :
    f ∈ levelSpace ((stdSpace E n).formTranslation κ) (trivialOn n Z ⊓ 𝓛.comap baseChangeGf)
  /-- For a place `w` off `Z ∪ Z̄` that is unramified in the step and at which `f` is spherical,
  `𝓛` contains the integral elements supported above `w` and `w̄`. -/
  kf_inf_supportedOn_le_of_mem_sphericalAt (w : FinPlace E) (hw : w ∉ Z.conjClosure)
    (hw_unram : IsStepUnramifiedAt E' μ w)
    (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) : stdLevel E' n ⊓ supportedOn n S ≤ 𝓛
  /-- A split matched place off `Z ∪ Z̄` at which `f` is spherical lies in `X`. -/
  mem_of_isMatched (w : FinPlace E) (hw : w ∉ Z.conjClosure) (hw_split : w.IsSplit)
    (hw_matched : IsMatched E' μ w) (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) :
    w ∈ X

/-- Let `σ ≠ 1`, let `f` be a form of weight `κ` over `E`, and let `Z` be a set of places of `E`.
Let `L₁` be an open `σ`-stable subgroup over `E'` that contains the elements trivial above
`Z ∪ Z̄`, and let `K ⊇ L₁` consist of elements integral above `Z ∪ Z̄`, with `σ`-cocycles that
split above `Z ∪ Z̄`. Then there is a level `𝓛` with the properties of `IsTransferLevel`. -/
private lemma exists_isTransferLevel [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z : Set (FinPlace E)} {K L₁ : Subgroup (Gf E' n)}
    (h_off : trivialOn n (placesAbove E' Z) ≤ L₁) (hL₁_open : L₁.IsOpen)
    (hL₁_σ : ∀ k : Gf E' n, galoisGf σ k ∈ L₁ ↔ k ∈ L₁) (hL₁_le : L₁ ≤ K)
    (hK_le : K ≤ localLevel n (placesAbove E' Z))
    (hK_coh : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ)) :
    ∃ (X : Set (FinPlace E)) (K₁ C 𝓛 : Subgroup (Gf E' n)),
      IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛 := by
  -- The level `𝓛` is `L₁` above `Z ∪ Z̄` and `N` elsewhere, where `N` is cut out by the local
  -- levels `m u` that `exists_isBaseChangeLevel` gives for the stabiliser of `f`. `X` is the set
  -- of split matched places off `Z ∪ Z̄` above which the `m u` are maximal, and `Y` the remaining
  -- places.
  obtain ⟨f_open, -⟩ := f.property
  obtain ⟨m, hm⟩ := exists_isBaseChangeLevel hσ f_open
  let X : Set (FinPlace E) := {w | w ∉ Z.conjClosure ∧
    (∀ u ∈ placesAbove E' {w}, m u = localIntGL n u) ∧ w.IsSplit ∧ IsMatched E' μ w}
  have X_notMem (w : FinPlace E) : w ∈ X → w ∉ Z.conjClosure :=
    fun ⟨hw_off, _hw_max, _hw_split, _hw_matched⟩ ↦ hw_off
  have X_eq_Kw (w : FinPlace E) : w ∈ X → ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u :=
    fun ⟨_hw_off, hw_max, _hw_split, _hw_matched⟩ ↦ hw_max
  let N : Subgroup (Gf E' n) := localLevel n (placesAbove E' Z)ᶜ m

  obtain ⟨Y, idem_XY, on_X_le, XY_eq, idem_sum, N_eq⟩ : ∃ Y : Set (FinPlace E),
      idem (placesAbove E' X) * idem (placesAbove E' Y) = 0 ∧
      supportedOn n (placesAbove E' X) ≤ localLevel n (placesAbove E' Y) m ∧
      placesAbove E' (X ∪ Y) = (placesAbove E' Z)ᶜ ∧
      idem (placesAbove E' X) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' Z) ∧
      N = localLevel n (placesAbove E' X) ⊓ localLevel n (placesAbove E' Y) m :=
    exists_remaining_places (fun w hw ↦ not_or.mp (X_notMem w hw)) fun x ↦ X_eq_Kw x x.property
  have N_level : IsMatchingLevel σ μ (X ∪ Y) N := by
    simpa [N, ← XY_eq] using hm.isMatchingLevel (X ∪ Y)
  have N_coh : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)ᶜ) N (galoisGf σ) := by
    simpa [← XY_eq] using N_level.cocyclesSplit
  have Z_σ (u : FinPlace E') : u.comap σ ∈ placesAbove E' Z ↔ u ∈ placesAbove E' Z := by
    simp [placesAbove]
  refine ⟨X, K ⊓ N, localLevel n (placesAbove E' Y) m, L₁ ⊓ N,
    { le_stdLevel := ?_
      le := inf_le_inf_right N hL₁_le
      isOpen := hL₁_open.inter N_level.isOpen
      comap_galoisGf := ?_
      -- `K` has no `σ`-cohomology above `Z ∪ Z̄` and `N` none elsewhere.
      exists_coboundary := exists_mem_inf_galoisGf_eq_inv_mul_of_cocyclesSplit Z_σ
        (h_off.trans hL₁_le)
        trivialOn_le_localLevel hK_coh N_coh
      eq_inf := by rw [← N_eq]
      supportedOn_le := ?_
      supportedOn_placesAbove_le := on_X_le
      isSplit := fun _w ⟨_hw_off, _hw_max, hw_split, _hw_matched⟩ ↦ hw_split
      isMatched := fun _w ⟨_hw_off, _hw_max, _hw_split, hw_matched⟩ ↦ hw_matched
      notMem_conjClosure := X_notMem
      kf_inf_supportedOn_le := fun w hw _ hS ↦
        inf_supportedOn_le_inf_localLevel h_off (X_notMem w hw) (X_eq_Kw w hw) hS
      isMatchingPair_mul := ?_
      mem_levelSpace := ?_
      kf_inf_supportedOn_le_of_mem_sphericalAt := fun w hw hw_unram hf _ hS ↦
        inf_supportedOn_le_inf_localLevel h_off hw (hm.eq_localIntGL_of_mem_sphericalAt hw_unram hf)
          hS
      mem_of_isMatched := fun w hw hw_split hw_matched hf ↦
        ⟨hw, hm.eq_localIntGL_of_mem_sphericalAt hw_matched.isStepUnramifiedAt hf, hw_split,
          hw_matched⟩ }⟩
  · -- `K` is integral above `Z ∪ Z̄`, and `N` elsewhere.
    rintro g ⟨hg_K, hg_N⟩
    refine mem_stdLevel_iff.mpr fun u ↦ ?_
    by_cases hu : u ∈ placesAbove E' Z
    exacts [hK_le hg_K u hu, hm.le_localIntGL u (hg_N u hu)]
  · ext k
    simp [hL₁_σ, N_level.galoisGf_mem_iff]
  · rw [← N_eq]
    exact (supportedOn_le_trivialOn (by simp)).trans trivialOn_le_localLevel
  · intro f₁ f₂ φ₁ φ₂ h₁ h₂
    rw [N_eq]
    exact h₁.mul_mul h₂ (hm.isMatchingLevel Y).isMatchingPairAbove_indicator idem_XY idem_sum
  · -- An element of `𝓛` over `E` that is trivial on `Z` lies in every `m u`, so it fixes `f`.
    rw [mem_levelSpace]
    rintro ⟨g, g_off, -, g_N⟩
    have hg_stab : g ∈ rightStabilizer f.val :=
      hm.comap_le (baseChangeGf_mem_localLevel_univ g_off g_N)
    simpa [Subtype.ext_iff, funext_iff] using hg_stab

section TransferLevel

variable {σ : Gal(E'/E)} {κ : Weight E} {f : (stdSpace E n).forms κ} {Z X : Set (FinPlace E)}
  {K L₁ K₁ C 𝓛 : Subgroup (Gf E' n)}

/-- A place of `E'` above a place of `X` is split. -/
private lemma IsTransferLevel.isSplit_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    u.IsSplit := by
  refine ne_of_apply_ne (FinPlace.below E) ?_
  simpa only [below_star] using h_level.isSplit (u.below E) hu

/-- At a place of `E'` above a place of `X`, `𝓛` contains the maximal compact subgroup. -/
private lemma IsTransferLevel.maxCompactAt_le_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    maxCompactAt n u ≤ 𝓛 := by
  exact h_level.kf_inf_supportedOn_le (u.below E) hu (by simp [placesAbove])

/-- The elements over `E` supported at a place of `X` and its conjugate map into `C`. -/
private lemma IsTransferLevel.supportedOn_le_comap
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {w : FinPlace E} (hw : w ∈ X) :
    supportedOn n {w} ≤ C.comap baseChangeGf := by
  exact fun g hg ↦ h_level.supportedOn_placesAbove_le
    (baseChangeGf_mem_supportedOn (supportedOn_mono (singleton_subset_iff.mpr hw) hg))

/-- The elements supported at a place of `E'` above `X` and at its conjugate lie in `C`. -/
private lemma IsTransferLevel.supportedOn_le_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    supportedOn n {u} ≤ C := by
  exact (supportedOn_mono (by simp [placesAbove, hu])).trans h_level.supportedOn_placesAbove_le

/-- Let `G` be a retract at `Z` whose level `L` has preimage the pull-back of `L₁` to `E`, and let
`F j` be `L`-bi-invariant functions with commuting operators. At the pull-back of `𝓛` to `E`, the
operators of the `F j` and the spherical operators at the places of `X` form a commuting family
with a relation to functions, as in `New.exists_isHeckeFunctionRelation`. -/
private lemma IsTransferLevel.exists_isCommutingHeckeFamily_comap
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {W G J : Type*} [AddCommGroup W]
    [Module ℂ W] (π : Representation ℂ (Gf E n) W) [Group G] {a : G →* Gf E n} {r : Gf E n →* G}
    {L : Subgroup G} {F : J → G → ℂ} (ha : IsLocalRetraction a r Z)
    (hL : L₁.comap baseChangeGf = L.comap r) (hF : ∀ j : J, IsHeckeFunction L (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L (F i) (F j))
    (hX : ∀ x : X, x.val.IsSplit) :
    ∃ h : IsCommutingHeckeFamily π Z a (𝓛.comap baseChangeGf) L F hX,
      ∃ R : J → End ℂ (levelSpace π (𝓛.comap baseChangeGf)) → (Gf E n → ℂ) → Prop,
        IsHeckeFunctionRelation π a r (𝓛.comap baseChangeGf) L
          ((localLevel n (placesAbove E' X)).comap baseChangeGf) (C.comap baseChangeGf) F hX
          (fun i : J ⊕ X × ℕ ↦ (heckeFamily π a L F hX i).restrict (h.heckeFamily_mem i)) R := by
  have 𝓛_comap : 𝓛.comap baseChangeGf =
      L.comap r ⊓
        ((localLevel n (placesAbove E' X)).comap baseChangeGf ⊓ C.comap baseChangeGf) := by
    rw [h_level.eq_inf, Subgroup.comap_inf, Subgroup.comap_inf, hL]
  have 𝓛_comap_le : 𝓛.comap baseChangeGf ≤ stdLevel E n := fun g hg ↦
    baseChangeGf_mem_stdLevel.mp (h_level.le_stdLevel (h_level.le hg))
  have a_mem (g : G) :
      a g ∈ (localLevel n (placesAbove E' X)).comap baseChangeGf ⊓ C.comap baseChangeGf :=
    h_level.supportedOn_le (baseChangeGf_mem_supportedOn (ha.left g))
  have X_max (x : X) : maxCompactAt n x.val ≤ 𝓛.comap baseChangeGf := fun g hg ↦
    h_level.kf_inf_supportedOn_le x x.property subset_rfl
      (hg.imp baseChangeGf_mem_stdLevel.mpr baseChangeGf_mem_supportedOn)
  exact exists_isHeckeFunctionRelation a r (𝓛.comap baseChangeGf) hX ha 𝓛_comap 𝓛_comap_le a_mem hF
    h_comm (fun x ↦ h_level.notMem_conjClosure x x.property) X_max

end TransferLevel

/-- In prime degree, let `σ ≠ 1`, and let `t` preserve the `L`-fixed vectors and turn the action of
`g` into that of `σ g`. Let all places above `w` be split with `L` maximal there, and let `A u` be
the `i`-th spherical operator at `u` on the `L`-fixed vectors. If `Θ u = Θ v` whenever
`t * A u = A v * t`, then `Θ` takes the same value at all places above `w`. -/
private lemma apply_eq_of_twist_heckeSplit [IsGalois E E'] [Fact (finrank E E').Prime]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf E' n) W} {L : Subgroup (Gf E' n)} {t : End ℂ W}
    (t_twist : ∀ (g : Gf E' n) (x : W), t (π g x) = π (galoisGf σ g) (t x))
    (t_mem : ∀ x ∈ levelSpace π L, t x ∈ levelSpace π L) {w : FinPlace E}
    (h_split : ∀ u : {u : FinPlace E' // u.below E = w}, u.val.IsSplit)
    (h_max : ∀ u : {u : FinPlace E' // u.below E = w}, maxCompactAt n u.val ≤ L) {i : ℕ}
    {A : {u : FinPlace E' // u.below E = w} → End ℂ (levelSpace π L)}
    (hA : ∀ (u : {u : FinPlace E' // u.below E = w}) (x : levelSpace π L),
      (A u x : W) = heckeSplit π (h_split u) i x)
    {Θ : {u : FinPlace E' // u.below E = w} → ℂ}
    (hΘ : ∀ u v : {u : FinPlace E' // u.below E = w},
      t.restrict t_mem * A u = A v * t.restrict t_mem → Θ u = Θ v)
    (u v : {u : FinPlace E' // u.below E = w}) : Θ u = Θ v := by
  -- `t` carries the spherical operator at `u'.comap σ` to the one at `u'`, so `Θ` agrees at these
  -- two places; `σ` generates the Galois group.
  have Θ_comap (u' v' : {u : FinPlace E' // u.below E = w}) (h_comap : v'.val = u'.val.comap σ) :
      Θ v' = Θ u' := by
    refine hΘ v' u' (LinearMap.ext fun x ↦ Subtype.ext ?_)
    have hx_spherical : t x ∈ sphericalAt π u'.val :=
      levelSpace_anti (h_max u') (t_mem x x.property)
    have h_carry : ∀ hv' : v'.val.IsSplit,
        t (heckeSplit π hv' i x) = heckeSplit π (h_split u') i (t x) := by
      rw [h_comap]
      exact fun hv' ↦ map_heckeSplit_comap t_twist hv' (h_split u') i hx_spherical
    calc t (A v' x) = t (heckeSplit π (h_split v') i x) := by rw [hA]
      _ = heckeSplit π (h_split u') i (t x) := h_carry (h_split v')
      _ = A u' (t.restrict t_mem x) := (hA u' (t.restrict t_mem x)).symm
  let Agree (u' : FinPlace E') : Prop := ∀ hu' : u'.below E = w, Θ ⟨u', hu'⟩ = Θ v
  have agree_comap (u' : FinPlace E') (h_agree : Agree u') : Agree (u'.comap σ) := by
    intro hσu'
    have hu' : u'.below E = w := by rwa [below_comap] at hσu'
    rw [← h_agree hu']
    exact Θ_comap ⟨u', hu'⟩ _ rfl
  exact FinPlace.induction_on_comap (p := Agree) hσ agree_comap
    (v.property.trans u.property.symm) (fun _hv ↦ rfl) u.property

/-- The eigenvector step of `New.exists_isWeakBaseChange_of_matching`, for local data as in
`New.IsLocalMatching` (`hF`: each `F j` is `L`- and each `F' j` is `L'`-bi-invariant; `h_comm`: the
operators of the `F j` commute, and so do those of the `F' j`) and a level `𝓛` as in
`IsTransferLevel`. There is a form `g ≠ 0` over `E'` fixed by `𝓛` and `L'`: a `θ`-eigenvector of the
`F' (o i)` in the image of `F' j₀`, a spherical eigenvector at split places off `Z ∪ Z̄` where `𝓛`
is maximal, and with the eigenvalues of `f` at `w` at every split place above a place `w ∈ X`. -/
private lemma exists_eigenvector_of_isTransferLevel [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z X : Set (FinPlace E)} {K K₁ C 𝓛 : Subgroup (Gf E' n)}
    {G G' : Type*} [Group G] [Group G'] {a : G →* Gf E n} {a' : G' →* Gf E' n}
    {r : Gf E n →* G} {r' : Gf E' n →* G'} {L : Subgroup G} {L' : Subgroup G'} {ι J : Type}
    {P : Set J} {F : J → G → ℂ} {F' : J → G' → ℂ}
    (hF : ∀ j : J, IsHeckeFunction L (F j) ∧ IsHeckeFunction L' (F' j))
    (ha : IsLocalRetraction a r Z) (ha' : IsLocalRetraction a' r' (placesAbove E' Z))
    (hL : (L'.comap r').comap baseChangeGf = L.comap r)
    (hP : P ⊆ {j : J | IsMatchingPairAbove σ μ Z K (F j ∘ r) (F' j ∘ r')})
    (h_level : IsTransferLevel σ μ f Z X K (L'.comap r') K₁ C 𝓛) (o : ι → J) (θ : ι → ℂ)
    (j₀ : J) (hj₀ : j₀ ∈ P)
    (h_comm : ∀ i j : J,
      HeckeCommute (localFormTranslation κ a) L (F i) (F j) ∧
      HeckeCommute (localFormTranslation κ.baseChange a') L' (F' i) (F' j))
    (h_stable : ∀ i : ι, ∀ j ∈ P, ∃ k ∈ P,
      IsHeckeProduct (localFormTranslation κ a) L (F (o i)) (F j) (F k) ∧
      IsHeckeProduct (localFormTranslation κ.baseChange a') L' (F' (o i)) (F' j) (F' k))
    (h_trace : HasNonzeroTraceAround (localFormTranslation κ a)
      (heckeFun (localFormTranslation κ a) L (F j₀))
      (heckeGenEigenspace (localFormTranslation κ a) L (F ∘ o) θ) f) :
    ∃ g : (stdSpace E' n).forms κ.baseChange,
      g ≠ 0 ∧ g ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) 𝓛 ∧
      IsHeckeEigenvector (localFormTranslation κ.baseChange a') L' (F' ∘ o) θ g ∧
      g ∈ (levelSpace (localFormTranslation κ.baseChange a') L').map
        (heckeFun (localFormTranslation κ.baseChange a') L' (F' j₀)) ∧
      (∀ (u : FinPlace E') (hu : u.IsSplit), u ∉ placesAbove E' Z → maxCompactAt n u ≤ 𝓛 →
        ∃ t : ℕ → ℂ, ∀ i : ℕ,
          heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g) ∧
      ∀ w ∈ X, ∀ (hw : w.IsSplit) (t : ℕ → ℂ),
        (∀ i : ℕ, heckeSplit ((stdSpace E n).formTranslation κ) hw i f = t i • f) →
        ∀ (u : FinPlace E') (hu : u.IsSplit), u.below E = w → ∀ i : ℕ,
          heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g := by
  -- At `𝓛` and its pull-back to `E` the local and the spherical Hecke operators commute, and the
  -- twisted trace identity holds on a set `Q` of pairs of operators that is stable under matching
  -- generators. So `exists_eigenvector_of_trace_identity` gives an eigenvector `g` with the
  -- eigenvalues `θ` and those of `f`; the twist by `σ` carries the latter to every place above.
  let π : Representation ℂ (Gf E n) ((stdSpace E n).forms κ) := (stdSpace E n).formTranslation κ
  let π' : Representation ℂ (Gf E' n) ((stdSpace E' n).forms κ.baseChange) :=
    (stdSpace E' n).formTranslation κ.baseChange
  -- `X'`: the split places of `E'` not above `Z ∪ Z̄` at which `𝓛` is maximal; it contains the
  -- places above `X`.
  let X' : Type _ := {u : FinPlace E' // u.IsSplit ∧ u ∉ placesAbove E' Z ∧ maxCompactAt n u ≤ 𝓛}
  have X'_split (x : X') : x.val.IsSplit := x.property.left
  have X'_off (x : X') : x.val ∉ (placesAbove E' Z).conjClosure := by
    simpa using x.property.right.left
  have X'_max (x : X') : maxCompactAt n x.val ≤ 𝓛 := x.property.right.right
  let above (u : FinPlace E') (hu : u.below E ∈ X) : X' :=
    ⟨u, h_level.isSplit_of_below_mem hu, h_level.notMem_conjClosure (u.below E) hu,
      h_level.maxCompactAt_le_of_below_mem hu⟩
  have X_split (x : X) : x.val.IsSplit := h_level.isSplit x x.property
  -- The commuting operators over `E` and `E'`. `R k t φ` implies that `t` is the operator of the
  -- product of `F k ∘ r`, of `φ` (above `X`) and of the indicator of `C.comap baseChangeGf`.
  obtain ⟨h_fam, R, hR⟩ :=
    h_level.exists_isCommutingHeckeFamily_comap π ha hL (fun j ↦ (hF j).left)
      (fun i j ↦ (h_comm i j).left) X_split
  obtain ⟨h_fam', R', hR'⟩ :=
    exists_isHeckeFunctionRelation (π := π') a' r' 𝓛 X'_split ha' h_level.eq_inf
      (h_level.le.trans h_level.le_stdLevel) (fun g ↦ h_level.supportedOn_le (ha'.left g))
      (fun j ↦ (hF j).right) (fun i j ↦ (h_comm i j).right) X'_off X'_max
  -- `t₀` intertwines `g` with `σ g`, and `tr (T' * t₀) = z * tr T` for the operators of a matching
  -- pair.
  obtain ⟨z, z_ne, t₀, t₀_twist, t₀_stab, trace_eq⟩ :=
    twisted_trace_identity hσ κ h_level.le_stdLevel h_level.le h_level.isOpen
      h_level.comap_galoisGf h_level.exists_coboundary
  have finite_level : Module.Finite ℂ (levelSpace π (𝓛.comap baseChangeGf)) :=
    (stdSpace E n).finite_formTranslation_levelSpace κ
      (continuous_baseChangeGf.isOpen_preimage _ h_level.isOpen)
  have finite_level' : Module.Finite ℂ (levelSpace π' 𝓛) :=
    (stdSpace E' n).finite_formTranslation_levelSpace κ.baseChange h_level.isOpen
  -- Matching pairs of functions above `X`, stable under the spherical operators at `w` and at
  -- `U w`, a place above `w`.
  obtain ⟨D, hD⟩ := exists_isHeckeStableMatching (n := n) (S := X) hσ h_level.isSplit
    h_level.isMatched
  choose U hU D_stable using fun w : X ↦ hD.exists_isHeckeStableAt (E' := E') w w.property
  have U_mem (x : X) : (U x).below E ∈ X := by simpa only [hU x] using x.property
  -- The generators: the local operators of index `o i`, and those spherical operators at places
  -- of `X` of which `f` is an eigenvector. An element of `Eig` is such an operator `op y` with its
  -- eigenvalue `ev y`.
  let B : J ⊕ X × ℕ → End ℂ ((stdSpace E n).forms κ) := heckeFamily π a L F X_split
  let B' : J ⊕ X' × ℕ → End ℂ ((stdSpace E' n).forms κ.baseChange) :=
    heckeFamily π' a' L' F' X'_split
  let T (i : J ⊕ X × ℕ) : End ℂ (levelSpace π (𝓛.comap baseChangeGf)) :=
    (B i).restrict (h_fam.heckeFamily_mem i)
  let T' (i : J ⊕ X' × ℕ) : End ℂ (levelSpace π' 𝓛) := (B' i).restrict (h_fam'.heckeFamily_mem i)
  let Eig := {y : (X × ℕ) × ℂ // f ∈ eigenspace (B (.inr y.fst)) y.snd}
  let op (y : Eig) : X × ℕ := (y : (X × ℕ) × ℂ).fst
  let ev (y : Eig) : ℂ := (y : (X × ℕ) × ℂ).snd
  let gen : ι ⊕ Eig → J ⊕ X × ℕ := Sum.map o op
  let gen' : ι ⊕ Eig → J ⊕ X' × ℕ :=
    Sum.map o fun y ↦ (above (U (op y).fst) (U_mem (op y).fst), (op y).snd)
  -- `Q`: the pairs of operators that come from an index in `P` and a pair of functions in `D`. Such
  -- a pair comes from a product of matching pairs above `Z`, above `X` and the indicator of `C`.
  let Q : Set (End ℂ (levelSpace π (𝓛.comap baseChangeGf)) × End ℂ (levelSpace π' 𝓛)) :=
    {q | ∃ k ∈ P, ∃ d ∈ D, R k q.fst d.fst ∧ R' k q.snd d.snd}
  have Q_trace : ∀ q ∈ Q,
      LinearMap.trace ℂ _ (q.snd * t₀.restrict t₀_stab) = z * LinearMap.trace ℂ _ q.fst := by
    rintro q ⟨k, hk, d, hd, hq, hq'⟩
    exact trace_eq _ _ (h_level.isMatchingPair_mul (hP hk) (hD.isMatchingPairAbove d hd)) _ _
      (hR.isOperatorOf hq) (hR'.isOperatorOf hq')
  have Q_stable : ∀ q ∈ Q, ∀ i, (T (gen i), T' (gen' i)) * q ∈ Q := by
    rintro q ⟨k, hk, d, hd, hq, hq'⟩ (i | ⟨⟨⟨w, j⟩, c⟩, -⟩)
    · obtain ⟨k', hk', h_prod, h_prod'⟩ := h_stable i k hk
      exact ⟨k', hk', d, hd, hR.local_mul hq h_prod, hR'.local_mul hq' h_prod'⟩
    · -- The spherical operators act at `w ∈ X` and at `U w`, where `C` contains the supported
      -- elements.
      let u' : X' := above (U w) (U_mem w)
      exact ⟨k, hk, _, D_stable w d hd (X_split w) (X'_split u') j,
        hR.spherical_mul hq w j (h_level.supportedOn_le_comap w.property),
        hR'.spherical_mul hq' u' j (h_level.supportedOn_le_of_below_mem (U_mem w))⟩
  -- `Y`: the joint generalised eigenspace of the generators at the pulled-back level. The operator
  -- of `F j₀` preserves it and has non-zero trace on it.
  let Y : Submodule ℂ ((stdSpace E n).forms κ) := levelSpace π (𝓛.comap baseChangeGf) ⊓
    ⨅ i : ι ⊕ Eig, maxGenEigenspace (B (gen i)) (Sum.elim θ ev i)
  have Y_stable : ∀ x ∈ Y, B (.inl j₀) x ∈ Y :=
    apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict
      (fun i ↦ h_fam.heckeFamily_mem (gen i)) (h_fam.heckeFamily_mem (.inl j₀))
      (fun i ↦ h_fam.commute_restrict (.inl j₀) (gen i)) (Sum.elim θ ev)
  have h_trace_ne : LinearMap.trace ℂ Y ((B (.inl j₀)).restrict Y_stable) ≠ 0 :=
    trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround h_fam h_level.mem_levelSpace
      (fun y : Eig ↦ y.property) h_trace Y_stable
  have base_mem : (T (.inl j₀), T' (.inl j₀)) ∈ Q :=
    ⟨j₀, hj₀, _, hD.indicator_mem, hR.base _, hR'.base _⟩
  -- The eigenvector lemma gives eigenvalues `Θ` that agree on operators that `t₀` intertwines
  -- (`Θ_twist`) and extend `θ` and the eigenvalues of `f` (`Θ_gen`), and `g = T' (.inl j₀) v`
  -- (`g_eq`), non-zero, with `T' i g = Θ i • g` for every `i` (`g_eig`).
  obtain ⟨Θ, g, v, Θ_twist, Θ_gen, g_eq, g_ne, g_eig⟩ :=
    exists_eigenvector_of_trace_identity (A' := T') h_fam.heckeFamily_mem h_fam.commute_restrict
      h_fam'.commute_restrict gen gen' (.inl j₀) (.inl j₀) (Sum.elim θ ev) Y_stable h_trace_ne z_ne
      base_mem Q_trace Q_stable
  have g_eig' (i : J ⊕ X' × ℕ) : B' i g.val = Θ i • g.val := congrArg Subtype.val (g_eig i)
  have fixed_of_level (x : levelSpace π' 𝓛) :
      x.val ∈ levelSpace (localFormTranslation κ.baseChange a') L' :=
    (Submodule.mem_inf.mp (h_fam'.levelSpace_eq.le x.property)).left
  have g_local (i : ι) :
      heckeFun (localFormTranslation κ.baseChange a') L' (F' (o i)) g.val = θ i • g.val :=
    (g_eig' (.inl (o i))).trans (congrArg (· • g.val) (congrFun Θ_gen (.inl i)))
  refine ⟨g.val, by simpa using g_ne, g.property, ⟨fixed_of_level g, g_local⟩,
    ⟨v.val, fixed_of_level v, congrArg Subtype.val g_eq.symm⟩, ?_, ?_⟩
  · intro u hu hu_off hu_max
    let x' : X' := ⟨u, hu, hu_off, hu_max⟩
    exact ⟨fun i ↦ Θ (.inr (x', i)), fun i ↦ g_eig' (.inr (x', i))⟩
  -- At `U x` the eigenvalues of `g` are those of `f` at `x` by construction; the twist by `σ`
  -- carries this to every place above `x`.
  intro w hw hw_split t ht u hu hu_below i
  let x : X := ⟨w, hw⟩
  let lift (u' : {u' : FinPlace E' // u'.below E = w}) : X' :=
    above u'.val (mem_of_eq_of_mem u'.property hw)
  have Θ_U : Θ (.inr (lift ⟨U x, hU x⟩, i)) = t i :=
    congrFun Θ_gen (.inr ⟨((x, i), t i), Module.End.mem_eigenspace_iff.mpr (ht i)⟩)
  have Θ_u : Θ (.inr (lift ⟨u, hu_below⟩, i)) = Θ (.inr (lift ⟨U x, hU x⟩, i)) :=
    apply_eq_of_twist_heckeSplit hσ t₀_twist t₀_stab (fun u' ↦ X'_split (lift u'))
      (fun u' ↦ X'_max (lift u')) (A := fun u' ↦ T' (.inr (lift u', i))) (fun _u' _x ↦ rfl)
      (Θ := fun u' ↦ Θ (.inr (lift u', i)))
      (fun u' v' ↦ Θ_twist (.inr (lift u', i)) (.inr (lift v', i))) ⟨u, hu_below⟩ ⟨U x, hU x⟩
  exact (g_eig' (.inr (lift ⟨u, hu_below⟩, i))).trans (by rw [Θ_u, Θ_U])

/-- Base change in prime degree for definite U(n) along the step `E'/E` (`New.IsStep`), with `E'`
containing a primitive 5040th root of unity. Let `f` be a form of weight `κ` over `E`, and `F`, `F'`
matching local data above `Z` with levels `L`, `L'` (`New.IsLocalMatching`), acting on forms by
right translation through `a` and `a'`, that is through `New.localFormTranslation`; let `o : ι → J`,
`θ : ι → ℂ`, `j₀ ∈ P`. Suppose the operators of the `F j` commute, and so do those of the `F' j`
(`h_comm`); for `j ∈ P` the operator of `F (o i)` times that of `F j` is that of some `F k` with
`k ∈ P`, the same `k` serving for `F'` (`h_stable`); and (`h_trace`) the operator of `F j₀` has
nonzero trace on `Y ⊓ W`, where `Y` is the `L`-fixed generalised eigenvectors of each `F (o i)` for
`θ i`, for every subrepresentation `W ∋ f` with `Y ⊓ W` finite-dimensional and stable. Then some
form `g` over `E'` of weight `κ.baseChange` is an eigenform with Hecke polynomials `H` (`g ≠ 0`, and
at almost all places `u` of prime norm, `u` is split and `H u` is a Hecke polynomial of `g` at `u`),
a weak base change of `f` off `Z` (`New.IsWeakBaseChange`), fixed by `L'` with eigenvalue `θ i` for
`F' (o i)`, and the image under the operator of `F' j₀` of a vector fixed by `L'`. -/
lemma exists_isWeakBaseChange_of_matching {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ]
    [HasPrimitiveRoot5040 E'] {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z : Set (FinPlace E)} {G G' : Type*} [Group G] [Group G']
    {a : G →* Gf E n} {a' : G' →* Gf E' n} {L : Subgroup G} {L' : Subgroup G'} {ι J : Type}
    {P : Set J} {F : J → G → ℂ} {F' : J → G' → ℂ}
    (h_match : IsLocalMatching μ Z a a' L L' P F F') (o : ι → J) (θ : ι → ℂ) (j₀ : J) (hj₀ : j₀ ∈ P)
    (h_comm : ∀ i j : J,
      HeckeCommute (localFormTranslation κ a) L (F i) (F j) ∧
      HeckeCommute (localFormTranslation κ.baseChange a') L' (F' i) (F' j))
    (h_stable : ∀ i : ι, ∀ j ∈ P, ∃ k ∈ P,
      IsHeckeProduct (localFormTranslation κ a) L (F (o i)) (F j) (F k) ∧
      IsHeckeProduct (localFormTranslation κ.baseChange a') L' (F' (o i)) (F' j) (F' k))
    (h_trace : HasNonzeroTraceAround (localFormTranslation κ a)
      (heckeFun (localFormTranslation κ a) L (F j₀))
      (heckeGenEigenspace (localFormTranslation κ a) L (F ∘ o) θ) f) :
    ∃ (g : (stdSpace E' n).forms κ.baseChange) (H : FinPlace E' → Polynomial ℂ),
      IsEigenform g.val H ∧
      IsWeakBaseChange μ Z f.val g.val ∧
      IsHeckeEigenvector (localFormTranslation κ.baseChange a') L' (F' ∘ o) θ g ∧
      g ∈ (levelSpace (localFormTranslation κ.baseChange a') L').map
        (heckeFun (localFormTranslation κ.baseChange a') L' (F' j₀)) := by
  -- Build the transfer level `𝓛` over `E'` (`exists_isTransferLevel`) and an eigenvector `g` at it
  -- (`exists_eigenvector_of_isTransferLevel`). Then `g` is an eigenform, and it is a weak base
  -- change of `f`: above an unramified place `w ∉ Z ∪ Z̄` at which `f` is spherical, `𝓛` is
  -- maximal, and at such a split matched `w`, `g` has the eigenvalues of `f` at every place above
  -- `w`.
  obtain ⟨σ, hσ, r, r', ⟨hF, ha, ha', hZ, L'_σ⟩, hL, L'_open, K, ⟨L'_le_K, K_le⟩, K_coh, hP⟩ :=
    h_match
  have h_off : trivialOn n (placesAbove E' Z) ≤ L'.comap r' := by
    obtain ⟨-, -, r'_ker⟩ := ha'
    rw [← r'_ker]
    exact L'.ker_le_comap r'
  obtain ⟨X, K₁, C, 𝓛, h_level⟩ := exists_isTransferLevel hσ f h_off L'_open L'_σ L'_le_K K_le K_coh
  obtain ⟨g, g_ne, g_fixed, g_local, g_image, g_eigen, g_agree⟩ :=
    exists_eigenvector_of_isTransferLevel hσ f hF ha ha' hL hP h_level o θ j₀ hj₀ h_comm h_stable
      h_trace
  have g_poly (u : FinPlace E') (hu : u.IsSplit) (hu_off : u ∉ placesAbove E' Z)
      (hu_max : maxCompactAt n u ≤ 𝓛) : ∃ P : Polynomial ℂ, HasHeckePolyAt g.val u hu P :=
    let ⟨t, ht⟩ := g_eigen u hu hu_off hu_max
    ⟨_, (hasHeckePolyAt_iff hu).mpr ⟨levelSpace_anti hu_max g_fixed, t, rfl, ht⟩⟩
  have h_off' : ∀ᶠ w : FinPlace E' in cofinite, w ∉ placesAbove E' Z := by
    have hT : (FinPlace.below (L := E') E) ⁻¹' Z.conjClosureᶜ ∈ cofinite :=
      Filter.mem_map.mp (tendsto_place_comap_cofinite (algebraMap E E')
        hZ.conjClosure.compl_mem_cofinite)
    filter_upwards [hT] with w hw
    simpa [placesAbove] using hw
  obtain ⟨H, g_eigenform⟩ :=
    exists_isEigenform_of_hasHeckePolyAt (S := placesAbove E' Z) (by simpa using g_ne)
      h_level.isOpen h_off' g_poly
  refine ⟨g, H, g_eigenform, isWeakBaseChange_of_forall_heckeSplit_eq_smul hZ ?_ ?_, g_local,
    g_image⟩
  · intro w hw hw_unram hf u hu_below
    have hu_above : {u} ⊆ placesAbove E' {w} := by simp [placesAbove, ← hu_below]
    have hu_max : maxCompactAt n u ≤ 𝓛 :=
      h_level.kf_inf_supportedOn_le_of_mem_sphericalAt w hw hw_unram hf hu_above
    exact levelSpace_anti hu_max g_fixed
  · intro w hw hw_split hw_matched hf t ht
    exact g_agree w (h_level.mem_of_isMatched w hw hw_split hw_matched hf) hw_split t ht

end New

end GrhPort3

-- Lib.General.LinearAlgebra.BlockEmbeddings
section GrhPort4

/-!
# Extending columns, block matrices and block embeddings

For an embedding `ι : r ↪ n` of index sets, `New.inclMatrix k ι` has the standard basis vectors
`e (ι j)` as columns. Such a map splits `n` into two blocks, and the file studies the corresponding
block matrices. Over a field, independent columns extend to an invertible matrix. The embedding
`a ↦ diag(a, 1)` of unitary groups of sign matrices is a proper map, and the norm of a block
diagonal matrix is the larger of those of its blocks, for the L² operator norm.

## Main definitions and results

* `New.extendGL`: the embedding g ↦ diag(g, 1); `New.submatrix_extendGL` and
  `New.extendGL_apply_of_notMem_range` give its block g and its rows outside that block.
* `New.rangeParabolic`, `New.mem_rangeParabolic_iff`: the opposite parabolic for the two blocks, and
  its description in entries.
* `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`: the index of the
  opposite parabolic times |GL_r(R)| is the index of the group that fixes the basis vectors of
  the first block, and over a finite field the latter index is computed.
* `New.residueDatum`: a function of adelic matrices given by their reductions at a family of
  places.
* `New.DiscreteSeries.isProperMap_inl`: the embedding `a ↦ diag(a, 1)` is a proper map.

Notions from other files:
* `New.parabolic`: the subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.U`, `New.U.sum`: U(J) is the group of g with gᴴJg = J; for a block diagonal sum J'' of J
  and J', `New.U.sum` is the homomorphism U(J) × U(J') → U(J'') sending (g,h) to diag(g,h).
-/

noncomputable section

/-!
## Extension of independent columns to an invertible matrix
-/

section ExtendColumns

open Matrix LinearEquiv Submodule

namespace New

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n] (ι : r ↪ n)

lemma inclMatrix_mulVecLin_injective (k : Type*) [Field k] :
    Function.Injective (inclMatrix k ι).mulVecLin :=
  mulVec_injective_iff.2 ((linearIndependent_cols_of_isUnit isUnit_one).comp ι ι.injective)

/-- A matrix b over a field with linearly independent columns extends to an invertible matrix u:
column ι(j) of u is column j of b. -/
lemma exists_GL_mul_inclMatrix {k : Type*} [Field k] {b : Matrix n r k}
    (h : Function.Injective b.mulVecLin) :
    ∃ u : GL n k, u.val * inclMatrix k ι = b := by
  -- Both matrices are injective as linear maps, so their ranges are isomorphic. Extend this
  -- isomorphism to an automorphism `g` of `n → k` and take its matrix.
  let e : (r → k) ≃ₗ[k] LinearMap.range (inclMatrix k ι).mulVecLin :=
    ofInjective _ (inclMatrix_mulVecLin_injective ι k)
  obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq (e.symm ≪≫ₗ ofInjective b.mulVecLin h)
  have h_apply (v : r → k) : g (inclMatrix k ι *ᵥ v) = b *ᵥ v := by
    simpa [e] using (hg (e v)).symm
  refine ⟨.mk'' g.toMatrix' (by simp [← coe_det]), ?_⟩
  simp [ext_iff_mulVec, ← mulVec_mulVec, h_apply]

end New

end ExtendColumns

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

namespace New

open Matrix Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

lemma map_inclMatrix (f : R →+* S) (u : r → n) [DecidableEq n] :
    (inclMatrix R u).map f = inclMatrix S u := by
  rw [inclMatrix, ← submatrix_map, Matrix.map_one f f.map_zero f.map_one, inclMatrix]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

/-- For an embedding u of index sets, multiplying T on the left by the transpose of
`inclMatrix R u` selects the rows of T indexed by u. -/
lemma inclMatrix_transpose_mul (u : r ↪ n) :
    (inclMatrix R u)ᵀ * T = T.submatrix u id := by
  ext i j
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]

@[simp]
lemma inclMatrix_transpose_mul_self [DecidableEq r] (u : r ↪ n) :
    (inclMatrix R u)ᵀ * inclMatrix R u = 1 := by
  rw [inclMatrix_transpose_mul, inclMatrix, submatrix_submatrix]
  exact submatrix_one_embedding u

variable [Fintype r]

/-- The transpose of `inclMatrix R u` cancels `inclMatrix R u` on the left of a product. -/
lemma inclMatrix_transpose_mul_cancel_left [DecidableEq r] (u : r ↪ n) (A : Matrix r n' R) :
    (inclMatrix R u)ᵀ * (inclMatrix R u * A) = A := by
  rw [← Matrix.mul_assoc, inclMatrix_transpose_mul_self, Matrix.one_mul]

open scoped Classical in
/-- For a family of places `w i` of E, the function on finite adelic matrices x
(given as vectors on index pairs) equal to f of the family of the reductions of x at the places
`w i` if x is integral at all of them, and 0 otherwise. -/
def residueDatum (w : ι → FinPlace E) (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ)
    (x : n' × n → 𝔸f E) : ℂ :=
  if ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) then
    f fun i ↦ (vecToMatrix x : Matrix n' n (𝔸f E)).map (residueOrZero ∘ evalAt (w i))
  else 0

/-- For an embedding u of index sets, the homomorphism GL_r(R) → GL_n(R), g ↦ diag(g, 1), with g
acting on the indices in the image of u. -/
@[local simp]
def extendGL [DecidableEq r] (u : r ↪ n) : GL r R →* GL n R :=
  Units.map
    { toFun g := 1 + inclMatrix R u * (g - 1) * (inclMatrix R u)ᵀ
      map_one' := by simp
      map_mul' g h := by
        -- With `P = inclMatrix R u`, the product is `1 + P * X * Pᵀ` for this `X = g * h - 1`.
        have h_sum : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
        rw [h_sum]
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc,
          inclMatrix_transpose_mul_cancel_left] }

/-- For the embedding g ↦ diag(g, 1), the columns indexed by u of the image of g are the columns
of g, extended by zero. -/
@[simp]
lemma extendGL_mul_inclMatrix [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val * inclMatrix R u = inclMatrix R u * g.val := by
  simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_sub]

/-- The block of diag(g, 1) with rows and columns in the image of u is g. -/
lemma submatrix_extendGL [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val := by
  ext i j
  simp [extendGL, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- Outside the image of u, the rows of diag(g, 1) are those of the identity matrix. -/
lemma extendGL_apply_of_notMem_range [DecidableEq r]
    (u : r ↪ n) (g : GL r R) {i : n} (hi : i ∉ range u) (j : n) :
    extendGL u g i j = (1 : Matrix n n R) i j := by
  have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
  simp [extendGL, inclMatrix, Matrix.mul_apply, Matrix.one_apply, h_ne]

/-- The matrix `extendGL u g` has block g on the image of u and agrees with the identity matrix at
every entry whose row index is outside that image. -/
lemma submatrix_extendGL_and_apply_of_notMem_range [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val ∧
    ∀ i ∉ range u, ∀ j : n, extendGL u g i j = (1 : Matrix n n R) i j :=
  ⟨submatrix_extendGL u g, fun _ hi ↦ extendGL_apply_of_notMem_range u g hi⟩

lemma extendGL_injective [DecidableEq r]
    (u : r ↪ n) : Function.Injective (extendGL (R := R) u) := by
  intro g h h_eq
  rw [Units.ext_iff, ← submatrix_extendGL u g, h_eq, submatrix_extendGL]

/-- An invertible matrix x fixes every column of T, seen as the family `T.col`, if and only if
xT = T. -/
lemma mem_stabilizer_col_iff {x : GL n R} :
    x ∈ MulAction.stabilizer (GL n R) T.col ↔ x.val * T = T := by
  -- the columns of `x * T` are the images of those of `T` under `x`
  change (x.val * T)ᵀ = Tᵀ ↔ _
  exact transpose_inj

omit [Fintype n] in
/-- A matrix T is the extension by zero of its rows indexed by u exactly when its other rows
vanish. -/
lemma eq_inclMatrix_mul_iff [DecidableEq r] (u : r ↪ n) :
    T = inclMatrix R u * T.submatrix u id ↔ ∀ i ∉ range u, ∀ j : n', T i j = 0 := by
  -- row `i` of the product is row `i` of `T` if `i` is in the image of `u`, and zero otherwise
  rw [← ext_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ range u
  · obtain ⟨k, rfl⟩ := hi
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  · have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
    simp [inclMatrix, Matrix.mul_apply, hi, h_ne]

/-- For the order `False < True` on propositions, the level `· ∉ s` of `j` is below that of `i`
exactly when `j` is in `s` and `i` is not. -/
lemma notMem_lt_notMem_iff {α : Type*} {s : Set α} {i j : α} :
    (j ∉ s) < (i ∉ s) ↔ j ∈ s ∧ i ∉ s := by
  grind [lt_iff_le_not_ge, le_Prop_eq]

attribute [local instance] Prop.linearOrder

/-- An invertible matrix is block upper triangular, for the image of `u` as first block, exactly
when it keeps the span of the basis vectors indexed by `u`, the columns of `inclMatrix R u`. -/
lemma mem_parabolic_iff_mul_inclMatrix [DecidableEq r] (u : r ↪ n) {x : GL n R} :
    x ∈ parabolic (· ∉ range u) ↔
      x.val * inclMatrix R u = inclMatrix R u * ((inclMatrix R u)ᵀ * (x.val * inclMatrix R u)) := by
  have h_entry (i : n) (j : r) : (x.val * inclMatrix R u) i j = x.val i (u j) := by
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  simp only [inclMatrix_transpose_mul, eq_inclMatrix_mul_iff, h_entry]
  refine ⟨fun hx i hi j ↦ hx (notMem_lt_notMem_iff.2 ⟨mem_range_self j, hi⟩), fun hx i j hij ↦ ?_⟩
  obtain ⟨⟨j, rfl⟩, hi⟩ := notMem_lt_notMem_iff.1 hij
  exact hx i hi j

/-- The opposite parabolic: the image under g ↦ (gᵀ)⁻¹ of the block upper triangular group
`New.parabolic` for the level function that is false on the image of u and true elsewhere. -/
def rangeParabolic (u : r ↪ n) : Subgroup (GL n R) :=
  (parabolic (· ∉ range u)).map invTransposeGL.toMonoidHom

omit [Fintype r] in
/-- The opposite parabolic `rangeParabolic u` consists of the invertible matrices x whose entries
with row in the image of u and column outside it vanish. -/
lemma mem_rangeParabolic_iff (u : r ↪ n) {x : GL n R} :
    x ∈ rangeParabolic u ↔ ∀ i : r, ∀ j ∉ range u, x (u i) j = 0 := by
  rw [rangeParabolic, Subgroup.mem_map_equiv, ← inv_mem_iff, ← map_inv]
  -- the inverse transpose of `x⁻¹` is `xᵀ`, and `xᵀ` is to be block upper triangular
  have h_val : (invTransposeGL.symm x⁻¹).val = x.valᵀ :=
    congrArg (fun y : GL n R ↦ y.valᵀ) (inv_inv x)
  change (invTransposeGL.symm x⁻¹).val.BlockTriangular (· ∉ range u) ↔ _
  rw [h_val]
  refine ⟨fun hx i j hj ↦ hx (notMem_lt_notMem_iff.2 ⟨mem_range_self i, hj⟩), fun hx k j hjk ↦ ?_⟩
  obtain ⟨⟨i, rfl⟩, hk⟩ := notMem_lt_notMem_iff.1 hjk
  exact hx i k hk

/-- For x in the opposite parabolic (entries with row in the image of u and column outside it
vanish), the rows of x T indexed by u are the u-block of x times the rows of T indexed by u; here
f selects columns of T. -/
lemma submatrix_mul_of_mem_rangeParabolic (u : r ↪ n) {x : GL n R} {f : ι → n'}
    (hx : x ∈ rangeParabolic u) :
    (x.val * T).submatrix u f = x.val.submatrix u u * T.submatrix u f := by
  ext i j
  -- in `∑ k, x (u i) k * T k (f j)` the terms with `k` outside the image of `u` vanish
  have h_zero (k : n) (hk : k ∉ range u) : x (u i) k * T k (f j) = 0 := by
    simp [(mem_rangeParabolic_iff u).1 hx i k hk]
  exact (Fintype.sum_of_injective u u.injective _ _ h_zero fun _ ↦ rfl).symm

omit [Fintype r] in
/-- The opposite parabolic `New.rangeParabolic u` has the same index in GL_n(R) as the block upper
triangular group for the two blocks given by the image of u and its complement. -/
lemma index_rangeParabolic (u : r ↪ n) :
    (rangeParabolic (R := R) u).index = (parabolic (R := R) (· ∉ range u)).index := by
  simp [rangeParabolic]

/-- In `GL_n(R)`, the index of `rangeParabolic u` times the order of `GL_r(R)` equals the index of
the stabilizer of the basis vectors `e_{u j}`, i.e. of the matrices fixing each basis vector indexed
by the image of `u`. Here `rangeParabolic u` is the image under `g ↦ (gᵀ)⁻¹` of the block upper
triangular group `parabolic` for the level function that is false on the image of `u` and true
elsewhere. (An infinite index or order counts as `0`.) -/
lemma index_rangeParabolic_mul_card_GL [DecidableEq r] (u : r ↪ n) :
    (rangeParabolic (R := R) u).index * Nat.card (GL r R) =
      (MulAction.stabilizer (GL n R) (inclMatrix R u).col).index := by
  -- Replace the opposite parabolic by the group `P` of the matrices that keep the span of the
  -- columns of `A`; it has the same index. The first diagonal block is a homomorphism of `P` onto
  -- `GL_r(R)`, and its kernel is the stabiliser.
  let A : Matrix n r R := inclMatrix R u
  let P : Subgroup (GL n R) := parabolic (· ∉ range u)
  have h_mem (x : GL n R) : x ∈ P ↔ x.val * A = A * (Aᵀ * (x.val * A)) :=
    mem_parabolic_iff_mul_inclMatrix u
  let block : P →* Matrix r r R :=
    { toFun x := Aᵀ * ((x : GL n R).val * A)
      map_one' := by simp [A]
      map_mul' x y := by
        rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, (h_mem y).1 y.property,
          inclMatrix_transpose_mul_cancel_left]
        simp only [Matrix.mul_assoc] }
  have h_onto : Function.Surjective block.toHomUnits := fun g ↦ by
    have h_block : Aᵀ * ((extendGL u g).val * A) = g := by
      rw [extendGL_mul_inclMatrix, inclMatrix_transpose_mul_cancel_left]
    have hg : extendGL u g ∈ P := by rw [h_mem, h_block, extendGL_mul_inclMatrix]
    exact ⟨⟨extendGL u g, hg⟩, Units.ext h_block⟩
  have h_le : MulAction.stabilizer (GL n R) A.col ≤ P := fun x hx ↦ by
    rw [h_mem, mem_stabilizer_col_iff.1 hx, inclMatrix_transpose_mul_self, Matrix.mul_one]
  have h_ker : (MulAction.stabilizer (GL n R) A.col).subgroupOf P = block.toHomUnits.ker := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, mem_stabilizer_col_iff, MonoidHom.mem_ker, Units.ext_iff]
    change x.val * A = A ↔ Aᵀ * (x.val * A) = 1
    exact ⟨fun h ↦ by simp [h, A], fun h ↦ by rw [(h_mem x).1 hx, h, Matrix.mul_one]⟩
  rw [index_rangeParabolic, ← Subgroup.relIndex_mul_index h_le, Subgroup.relIndex, h_ker,
    Subgroup.index_ker, MonoidHom.range_eq_top.2 h_onto, Subgroup.card_top, mul_comm]

/-- Over a field, the orbit under `GL_n` of the family of the basis vectors indexed by `u` is the
set of all linearly independent families indexed by `r`. -/
lemma orbit_col_inclMatrix (k : Type*) [Field k] (u : r ↪ n) :
    MulAction.orbit (GL n k) (inclMatrix k u).col = {s : r → n → k | LinearIndependent k s} := by
  have h_smul (g : GL n k) : g • (inclMatrix k u).col = (g.val * inclMatrix k u).col := rfl
  ext s
  simp only [MulAction.mem_orbit_iff, h_smul, mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    rw [← mulVec_injective_iff, ← coe_mulVecLin, mulVecLin_mul]
    exact (mulVec_injective_iff_isUnit.2 g.isUnit).comp (inclMatrix_mulVecLin_injective u k)
  · intro hs
    obtain ⟨g, hg⟩ := exists_GL_mul_inclMatrix u (b := (of s)ᵀ) (mulVec_injective_iff.2 hs)
    exact ⟨g, congrArg col hg⟩

variable {k : Type*} [Field k] [Finite k]

/-- Over a finite field with `q` elements, the group of the matrices in `GL_n` that fix the `r`
basis vectors indexed by `u` has index `∏_{i < r} (q ^ n - q ^ i)`, the number of independent
families of `r` vectors. -/
lemma index_stabilizer_inclMatrix (u : r ↪ n) :
    (MulAction.stabilizer (GL n k) (inclMatrix k u).col).index =
      ∏ i ∈ Finset.range (Fintype.card r), (Nat.card k ^ Fintype.card n - Nat.card k ^ i) := by
  cases nonempty_fintype k
  -- The index is the number of independent families; reindex them by `Fin (card r)` to count them.
  have h_card : Nat.card {s : r → n → k | LinearIndependent k s} =
      Nat.card {s : Fin (Fintype.card r) → n → k // LinearIndependent k s} :=
    Nat.card_congr (((Fintype.equivFin r).arrowCongr (.refl (n → k))).subtypeEquiv fun s ↦
      (linearIndependent_equiv (Fintype.equivFin r).symm).symm)
  have h_le : Fintype.card r ≤ Module.finrank k (n → k) := by
    simpa using Fintype.card_le_of_embedding u
  rw [MulAction.index_stabilizer, orbit_col_inclMatrix, ← Nat.card_coe_set_eq, h_card,
    card_linearIndependent h_le, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card,
    Fin.prod_univ_eq_prod_range fun i ↦ Fintype.card k ^ Fintype.card n - Fintype.card k ^ i]

/-- Over a finite field with `q` elements, the index of the group of the matrices in `GL_n` that fix
the `r` basis vectors indexed by `u` is the complex number
`q ^ (n r) ∏_{n - r < i ≤ n} (1 - q⁻¹ ^ i)`. -/
lemma cast_index_stabilizer_inclMatrix (u : r ↪ n) :
    ((MulAction.stabilizer (GL n k) (inclMatrix k u).col).index : ℂ) =
      Nat.card k ^ (Fintype.card n * Fintype.card r) *
        ∏ i ∈ Finset.Icc (Fintype.card n - Fintype.card r + 1) (Fintype.card n),
          (1 - (Nat.card k : ℂ)⁻¹ ^ i) := by
  rw [index_stabilizer_inclMatrix]
  have h_le : Fintype.card r ≤ Fintype.card n := Fintype.card_le_of_embedding u
  have hq_pos : 0 < Nat.card k := Nat.card_pos
  set q := Nat.card k
  set N := Fintype.card n
  set M := Fintype.card r
  have h_factor (i : ℕ) (hi : i ∈ Finset.range M) :
      ((q ^ N - q ^ i : ℕ) : ℂ) = q ^ N * (1 - (q : ℂ)⁻¹ ^ (N - i)) := by
    have hi_le : i ≤ N := (Finset.mem_range.1 hi).le.trans h_le
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq_pos.ne'
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos hi_le), inv_pow, pow_sub₀ _ hq_ne hi_le]
    push_cast
    field_simp
  have h_reindex : ∏ i ∈ Finset.range M, (1 - (q : ℂ)⁻¹ ^ (N - i)) =
      ∏ i ∈ Finset.Icc (N - M + 1) N, (1 - (q : ℂ)⁻¹ ^ i) :=
    Finset.prod_nbij' (N - ·) (N - ·) (by grind) (by grind) (by grind) (by grind) fun _ _ ↦ rfl
  rw [Nat.cast_prod, Finset.prod_congr rfl h_factor, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, pow_mul, h_reindex]

end New

/-!
## The block embedding of unitary groups

`New.U.inl` embeds `New.U (New.signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε`, into the group `New.U (New.signMatrix (Sum.elim ε η))` of the concatenated signs, by
`a ↦ diag(a, 1)`.
-/

/-- The block embedding a ↦ diag(a, 1) of U(diag ε) into the unitary group of the concatenated
signs (ε, η). -/
@[simps! apply_coe_val]
noncomputable def New.U.inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ε : n → ℤˣ) (η : m → ℤˣ) :
    U (signMatrix ε) →* U (signMatrix (Sum.elim ε η)) :=
  (sum (signMatrix_sum ε η)).comp (MonoidHom.inl (U (signMatrix ε)) (U (signMatrix η)))

/-!
## Norms of block diagonal matrices and properness of block embeddings

Two facts on block diagonal matrices; all norms are `L²` operator norms.
-/

section BlockEmbeddingNorm

open Matrix Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {ε' : m → ℤˣ}

/-- The L² operator norm of diag(x, b) is the larger of the norms of x and b. -/
@[simp]
theorem New.norm_fromBlocks_zero_zero (x : Matrix n n ℂ) (b : Matrix m m ℂ) :
    ‖fromBlocks x 0 0 b‖ = ‖x‖ ⊔ ‖b‖ := by
  -- `(x, b) ↦ fromBlocks x 0 0 b` is an injective star homomorphism of C⋆-algebras, so an isometry
  let φ : Matrix n n ℂ × Matrix m m ℂ →⋆ₙₐ[ℂ] Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    { toFun p := fromBlocks p.1 0 0 p.2
      map_smul' := by simp [fromBlocks_smul]
      map_zero' := fromBlocks_zero
      map_add' := by simp [fromBlocks_add]
      map_mul' := by simp [fromBlocks_multiply]
      map_star' := by simp [star_eq_conjTranspose, fromBlocks_conjTranspose] }
  exact NonUnitalStarAlgHom.norm_map φ (fun p q h ↦ by simpa [φ, Prod.ext_iff] using h) (x, b)

/-- For families of signs ε and ε', the embedding a ↦ diag(a, 1) of U(diag ε) into
U(diag(ε, ε')) is a proper map. -/
@[fun_prop]
theorem New.DiscreteSeries.isProperMap_inl : IsProperMap (U.inl ε ε') := by
  -- Followed by the continuous map "upper left block", `U.inl` is the closed embedding of the
  -- unitary group in the matrices.
  have h_val (g : U (signMatrix ε)) : (U.inl ε ε' g).val.val = fromBlocks g.val.val 0 0 1 := by
    simp
  have h_cont : Continuous (U.inl ε ε') := by
    simp only [continuous_U_iff_matrix, h_val]
    fun_prop
  exact isProperMap_of_comp_of_t2 h_cont (g := fun g ↦ g.val.val.submatrix .inl .inl)
    (by fun_prop) isClosedEmbedding_U.isProperMap

end BlockEmbeddingNorm

end

end GrhPort4

-- Lib.LocalGL.Shintani.CosetDescent
section GrhPort5

/-!
# Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k)

This file applies descent along a coset to `GL_n(k') ⋊ Gal(k'/k)` for an extension `k'/k` of finite
fields. Here functions on similarity classes of matrices (`New.Hall k`) are multiplied by parabolic
induction. It defines lifts of such functions from `k` to `k'` and proves that they are stable under
differences and products. It then shows that the eigenvalue sums `New.Hall.brauerLift k θ` have
virtual lifts.

## Main definitions and results

* `New.DescendsTo Φ X`: a function Φ on GL_n(k') ⋊ Gal(k'/k) (`New.GalSemidirect`) descends to X,
  that is, Φ(s) = X(s^{ord σ}) on the coset of each σ whose fixed field is the field of X.
* `New.Lift Z F F'`: in each rank, some `Z`-combination of characters of `GL_n(k') ⋊ Gal(k'/k)`
  descends to `F` over `k` and to `F'` over `k'`.
* `New.Lift.sub`, `New.Lift.mul`, `New.Lift.mulMoebius`,
  `New.Lift.rankPart_mulMoebius_mul_constOne`: lifts are stable under differences, under the
  product, and under pointwise multiplication by the inverse μ (`moebius`; `F.mulMoebius` is F·μ) of
  the constant function 1.
* `New.exists_torus_induced_descendsTo`: the character induced from (k' ⊗ L)ˣ ⋊ Gal(k'/k), for
  [L:k] = m, descends to C_θ·μ over k, where C_θ = `New.Hall.greenCuspidal` k θ.
* `New.exists_lift_brauerLift`: the eigenvalue sum `β_θ = New.Hall.brauerLift k θ` has a virtual
  lift. It is obtained from `New.exists_torus_induced_descendsTo` by recursion on the rank and
  `β_θ = −C_θ ∗ 𝟙`.

Notions from other files:
* `New.Hall.constOne`: The complex-valued function on classes of endomorphisms that takes the value
  1 on every class, in every dimension.
* `New.Hall.rankPart`: The function on similarity classes equal to F on classes of dimension n and
  zero on the others.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsRootChoice` (`Lib.LocalGL.Shintani.CosetRootChoice`): a conjugation-equivariant choice of
  `(ord σ)`-th roots over `σ`.
* `New.induceClassFn` (`Lib.LocalGL.Shintani.CosetRootChoice`): induction of class functions
  along `ρ` over `Γ`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

/-!
## Descent from GL_n(k') ⋊ Gal(k'/k) and lifts under products

`F.evalGL` is the restriction of a function `F` in `New.Hall k` to one `GL_n(k)`, and
`New.virtualChars Z G` is the `Z`-span of the characters of `G`. For levels `b : n → ι`,
`parabolic b` is the subgroup of block upper triangular matrices and `blockHom b i` takes the
diagonal block of level `i`.
-/

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable (k k' Z : Type*)
  {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Finite k] [Algebra k₀ k']
  [Finite k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)}
  (n : Type*) [Fintype n] [DecidableEq n]

/-- The action of Gal(k'/k) on GL_n(k') by group automorphisms, applying the field automorphism
to each matrix entry. -/
noncomputable def galActionGL : Gal(k'/k) →* MulAut (GL n k') :=
  MonoidHom.mk' (fun σ ↦ Units.mapEquiv σ.mapMatrix.toMulEquiv) (by tauto)

/-- The semidirect product GL_n(k') ⋊ Gal(k'/k), the Galois group acting on matrix entries. -/
abbrev GalSemidirect : Type _ := GL n k' ⋊[galActionGL k k' n] Gal(k'/k)

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (k₀) in
/-- The fixed field of σ ∈ Gal(k'/k) is k₀: the image of k₀ in k' is exactly the set of elements
fixed by σ. -/
abbrev HasFixedField (σ : Gal(k'/k)) : Prop := Set.range (algebraMap k₀ k') = fixedPoints σ

/-- For each σ ∈ Gal(k'/k) with fixed field k₀ and each s over σ in GL_n(k')⋊Gal(k'/k) whose
power s^{ord σ} is γ ∈ GL_n(k₀), Φ(s) = X(γ). -/
def DescendsTo : Prop :=
  ∀ σ : Gal(k'/k), HasFixedField k₀ σ →
    DescendsOnCoset rightHom σ (fun γ : GL n k₀ ↦ inl (γ.map (algebraMap k₀ k'))) Φ X.evalGL

variable (F F' n)

/-- Some Z-combination Φ of characters of GL_n(k') ⋊ Gal(k'/k) descends, in the sense of
`New.DescendsTo`, both to F over k and to F' over k'. -/
def HasCommonLift : Prop :=
  ∃ Φ ∈ virtualChars Z (GalSemidirect k k' n), DescendsTo Φ F ∧ DescendsTo Φ F'

/-- F lifts to F' over Z: for every m, one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k)
satisfies `New.DescendsTo` for both F (over k) and F' (over k'). -/
def Lift : Prop := ∀ m : ℕ, HasCommonLift Z F F' (Fin m)

end CharacterLifts

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

/-- Renumbering the rows and columns along `e` commutes with the action of `τ` on the entries. -/
private lemma reindexGL_comp_galActionGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    (τ : Gal(k'/k)) :
    (reindexGL e).toMonoidHom.comp (galActionGL k k' n τ).toMonoidHom =
      (galActionGL k k' n' (MonoidHom.id Gal(k'/k) τ)).toMonoidHom.comp (reindexGL e).toMonoidHom :=
  rfl

omit [Finite k₀] in
/-- Renumbering the rows and columns along `e` keeps the relation `DescendsTo` with `X`. -/
lemma descendsTo_comp_reindexGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    {Ψ : GalSemidirect k k' n' → ℂ} {X : Hall k₀} (hΨ : DescendsTo Ψ X) :
    DescendsTo
    (Ψ ∘ SemidirectProduct.map (reindexGL e).toMonoidHom (MonoidHom.id Gal(k'/k))
      (reindexGL_comp_galActionGL e))
      X := by
  intro σ hσ s γ hs hγ
  set ρ : GalSemidirect k k' n →* GalSemidirect k k' n' :=
    map (reindexGL e).toMonoidHom (.id _) (reindexGL_comp_galActionGL e)
  -- `ρ s` is a root of the renumbered `γ`, which is similar to `γ`.
  have h_pow : ρ s ^ orderOf σ = inl ((reindexGL e γ).map (algebraMap k₀ k')) := by
    rw [← map_pow, hγ]
    -- `ρ` renumbers the matrix part, which commutes with applying `algebraMap k₀ k'` to the entries
    rfl
  calc Ψ (ρ s) = X.evalGL (reindexGL e γ) := hΨ σ hσ (ρ s) (reindexGL e γ) hs h_pow
    _ = X.evalGL γ := by
      show X (simClassOf (γ.val.submatrix e.symm e.symm).toLin') = X (simClassOf γ.val.toLin')
      rw [simClassOf_submatrix]

/-- If (F, F') is a lift with coefficients in Z, then for every finite index set n some
Z-combination of characters of GL_n(k')⋊Gal(k'/k) descends (`New.DescendsTo`) to F over k and to F'
over k'. -/
lemma Lift.hasCommonLift [Finite k'] (h : Lift Z F F') (n : Type*) [Fintype n] [DecidableEq n] :
    HasCommonLift Z F F' n := by
  -- Take the lift in rank `card n` and renumber `n` as `Fin (card n)`.
  obtain ⟨Φ, hΦ, hF, hF'⟩ := h (card n)
  exact ⟨_, comp_mem_virtualChars hΦ _, descendsTo_comp_reindexGL (equivFin n) hF,
    descendsTo_comp_reindexGL (equivFin n) hF'⟩

/-- The restriction `F.evalGL` of a function on similarity classes to `GL n k` is a class
function. -/
lemma isClassFunction_evalGL : IsClassFunction (F.evalGL (n := n)) := by
  intro g x
  -- Multiplication by `x` intertwines `g` with `x * g * x⁻¹`.
  have h_sim : simClassOf g.val.toLin' = simClassOf (x * g * x⁻¹).val.toLin' :=
    simClassOf_eq_of_equiv x.toLin.toLinearEquiv fun v ↦ by simp
  exact congrArg F h_sim.symm

private lemma evalGL_sub (X Y : Hall k₀) (γ : GL n k₀) :
    (X - Y).evalGL γ = X.evalGL γ - Y.evalGL γ := rfl

private lemma evalGL_mulMoebius (X : Hall k₀) (γ : GL n k₀) :
    X.mulMoebius.evalGL γ = X.evalGL γ * moebius.evalGL γ := rfl

omit [Finite k₀] in
/-- If `Φ` descends to `X` (`New.DescendsTo`) and `Y` takes the same values as `X` on
`GL n k₀`, then `Φ` descends to `Y`. -/
private lemma DescendsTo.of_evalGL_eq {X Y : Hall k₀} (h_desc : DescendsTo Φ X)
    (h_eq : ∀ γ : GL n k₀, X.evalGL γ = Y.evalGL γ) : DescendsTo Φ Y :=
  fun σ hσ s γ hs hγ ↦ (h_desc σ hσ s γ hs hγ).trans (h_eq γ)

/-- On `GL_m(k₀)`, the function `moebius + (1 - constOne) ^ (m + 1) * -moebius` agrees with
`moebius`: its second term vanishes on classes of dimension at most `m`. -/
private lemma evalGL_moebius_add_one_sub_constOne_pow_mul {m : ℕ} (γ : GL (Fin m) k₀) :
    (moebius + (1 - constOne) ^ (m + 1) * -moebius : Hall k₀).evalGL γ =
      (moebius : Hall k₀).evalGL γ := by
  have h_zero : ((1 - constOne) ^ (m + 1) * -moebius : Hall k₀) (simClassOf γ.val.toLin') = 0 :=
    mul_apply_eq_zero_of_dim_lt (n := 0) (one_sub_constOne_pow_apply_eq_zero (m + 1)) (by simp) _
      (by simp [dim_simClassOf])
  rw [evalGL, evalGL, Hall.add_apply, h_zero, add_zero]

/-- One step `J ↦ J - (constOne * J - 1)` of the iteration that approaches `moebius` takes
`moebius + (1 - constOne) ^ N * -moebius` to the same expression with exponent `N + 1`. -/
private lemma moebius_add_one_sub_constOne_pow_succ_mul (N : ℕ) :
    (moebius + (1 - constOne) ^ (N + 1) * -moebius : Hall k₀) =
      (moebius + (1 - constOne) ^ N * -moebius) -
        (constOne * (moebius + (1 - constOne) ^ N * -moebius) - 1) := by
  grind [isUnit_constOne]

/-! ### First properties and examples of lifts -/

/-- Let σ have fixed field k₀. Then the matrices γ in GL_n(k₀) have (a) a natural choice of
(ord σ)-th roots r(γ) over σ in GL_n(k') ⋊ Gal(k'/k) (`New.IsRootChoice`) such that (b) the matrix
part of r(γ) lies in every k'-subalgebra of matrices that contains the image of γ. -/
lemma exists_isRootChoice_GL [Finite k'] (hσ : HasFixedField k₀ σ) :
    ∃ r : GL n k₀ → GalSemidirect k k' n,
      -- (a) `r` is a natural choice of roots in the coset of `σ`
      IsRootChoice rightHom σ (inl.comp (GeneralLinearGroup.map (algebraMap k₀ k'))) r ∧
      -- (b) the matrix part of `r γ` lies in every subalgebra that contains `γ`
      ∀ (B : Subalgebra k' (Matrix n n k')) (γ : GL n k₀),
        (γ.map (algebraMap k₀ k')).val ∈ B → (r γ).left.val ∈ B := by
  let j : GL n k₀ →* GL n k' := map (algebraMap k₀ k')
  -- A matrix over `k'` is fixed by `σ` exactly when its entries lie in `k₀`.
  have h_fixed (u : GL n k') : u ∈ j.range ↔ galActionGL k k' n σ u = u := by
    refine ⟨?_, exists_gl_map_eq_of_fixed (σ := σ.toRingHom) (RingHom.injective _) hσ.ge⟩
    rintro ⟨g, rfl⟩
    ext
    exact hσ.le ⟨_, rfl⟩
  -- `σ` acts on `GL n k'` through the ring map that applies `σ` to each entry.
  have h_act (u : GL n k') :
      (galActionGL k k' n σ u : Matrix n n k') = RingHom.mapMatrix (σ : k' →+* k') u := rfl
  have h_semiconj :
      Semiconj (algebraMap k' (Matrix n n k')) σ (RingHom.mapMatrix (σ : k' →+* k')) := by
    simp [algebraMap, Semiconj]
  exact exists_isRootChoice _ h_act h_semiconj
    (by simp [Injective, GeneralLinearGroup.ext_iff]) h_fixed

/-- Φ descends to a class function F' over k' itself exactly when F' is the restriction of Φ to
GL_n(k'). -/
@[simp]
lemma DescendsTo.iff_comp_inl_eq_evalGL :
    DescendsTo Φ F' ↔ (fun g : GL n k' ↦ Φ (inl g)) = F'.evalGL := by
  constructor
  · -- The fixed field of `σ = 1` is `k'`, and `inl g` is its own root over `1`.
    intro h_desc
    funext g
    have h_fix : HasFixedField k' (1 : Gal(k'/k)) := by
      ext x
      simp [Function.IsFixedPt]
    exact h_desc 1 h_fix (inl g) g (by simp) (by simp)
  · -- The only automorphism whose fixed field is `k'` is `σ = 1`, of order one, so
    -- `s ^ orderOf σ = inl γ` says that `s` is `inl γ`.
    intro h_eq σ hσ s γ hs hγ
    obtain rfl : σ = 1 := σ.ext fun x ↦ hσ.le ⟨x, rfl⟩
    have hs_eq : s = inl (γ.map (algebraMap k' k')) := by simpa using hγ
    simp [hs_eq, ← h_eq]

/-- If in every rank some Z-combination of characters descends to F, then F lifts to some class
function G over k'. -/
lemma Lift.exists_lift_of_descendsTo [Finite k']
    (h : ∀ m : ℕ, ∃ Φ ∈ virtualChars Z (GalSemidirect k k' (Fin m)), DescendsTo Φ F) :
    ∃ G : Hall k', Lift Z F G := by
  choose Φ h_virt h_desc using h
  -- The restriction of `Φ m` to `GL m k'` is a class function, so it comes from some `X m`.
  have h_exists (m : ℕ) : ∃ X : Hall k', (fun g : GL (Fin m) k' ↦ Φ m (inl g)) = X.evalGL :=
    exists_eq_evalGL (isClassFunction_of_mem_virtualChars (comp_mem_virtualChars (h_virt m) inl))
  choose X hX using h_exists
  -- Use `X m` on the classes of dimension `m`.
  refine ⟨fun c ↦ X c.dim c, fun m ↦ ⟨Φ m, h_virt m, h_desc m, ?_⟩⟩
  rw [DescendsTo.iff_comp_inl_eq_evalGL, hX m]
  funext g
  simp [evalGL, dim_simClassOf]

/-- Suppose Gal(k'/k) is trivial, F' on GL_n(k') is a Z-combination of characters, and F' agrees
with F on GL_n(k). Then some Z-combination of characters of GL_n(k') ⋊ Gal(k'/k) descends
(`New.DescendsTo`) to both F and F'. -/
lemma hasCommonLift_of_gal_trivial [Finite k'] (h_triv : ∀ σ : Gal(k'/k), σ = 1)
    (h : F'.evalGL ∈ virtualChars Z (GL n k'))
    (h_ev : ∀ g : GL n k, F'.evalGL (g.map (algebraMap k k')) = F.evalGL g) :
    HasCommonLift Z F F' n := by
  -- With trivial Galois group, `left` is a homomorphism; pull `F'.evalGL` back along it.
  have h_left_mul (a b : GalSemidirect k k' n) : (a * b).left = a.left * b.left := by
    rw [mul_left, h_triv a.right, map_one, MulAut.one_apply]
  let π : GalSemidirect k k' n →* GL n k' := .mk' left h_left_mul
  -- The only `σ` is `1`, of order one, so `s ^ orderOf σ = inl γ` says that `s` is `inl` of the
  -- image of `γ`, and `π s` is that image; `h_ev` gives the value over `k`.
  have h_desc_k : DescendsTo (F'.evalGL ∘ π) F := by simp_all [π, DescendsTo, DescendsOnCoset]
  have h_desc_k' : DescendsTo (F'.evalGL ∘ π) F' := by simp_all [π, DescendsTo, DescendsOnCoset]
  exact ⟨F'.evalGL ∘ π, comp_mem_virtualChars h π, h_desc_k, h_desc_k'⟩

/-- If one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k) descends (`New.DescendsTo`) to F over
k and to F' over k', then the dimension m parts of F and F' form a lift over Z in all ranks. -/
lemma Lift.rankPart_of_hasCommonLift {m : ℕ} (h : HasCommonLift Z F F' (Fin m)) :
    Lift Z (rankPart m F) (rankPart m F') := by
  intro n
  obtain rfl | hn := eq_or_ne n m
  · -- In dimension `n` the two parts are `F` and `F'` themselves.
    simpa [HasCommonLift, DescendsTo, DescendsOnCoset, evalGL]
  · -- Both parts vanish in dimension `n`, and so does the zero function.
    refine ⟨0, zero_mem _, ?_, ?_⟩ <;> simp [hn, DescendsTo, DescendsOnCoset, evalGL]

/-- The constant function 1 lifts to itself, through the trivial character. -/
lemma Lift.lift_constOne : Lift Z (constOne : Hall k) (constOne : Hall k') := by
  intro m
  -- The trivial character takes the value `1` everywhere.
  refine ⟨1, one_mem _, ?_, ?_⟩ <;> simp [DescendsTo, DescendsOnCoset, evalGL]

/-- The unit of the product, the dimension 0 part of the constant function, lifts to itself. -/
@[simp]
lemma Lift.one : Lift (k := k) (k' := k') Z 1 1 := rankPart_of_hasCommonLift (lift_constOne 0)

variable [Finite k] [Finite k']

/-- If `F` lifts to `G` with coefficients in `Z` (`New.Lift`, here with both functions over
`k`, so along the trivial extension `k/k`), then the restriction of `F` to `GL_n(k)` is a
`Z`-combination of characters of `GL_n(k)`. -/
lemma Lift.evalGL_mem_virtualChars (h : Lift Z F G) : F.evalGL ∈ virtualChars Z (GL n k) := by
  obtain ⟨Φ, hΦ, hF, -⟩ := h.hasCommonLift n
  -- The restriction of `Φ` to `GL n k` is `F.evalGL`.
  rw [← DescendsTo.iff_comp_inl_eq_evalGL.mp hF]
  exact comp_mem_virtualChars hΦ inl

/-- If F lifts to F' and G lifts to G' with coefficients in a commutative ring R (`New.Lift`), then
F - G lifts to F' - G'. -/
lemma Lift.sub (h : Lift R F F') (h' : Lift R G G') : Lift R (F - G) (F' - G') := by
  intro m
  obtain ⟨Φ, hΦ, hΦ_F, hΦ_F'⟩ := h m
  obtain ⟨Ψ, hΨ, hΨ_G, hΨ_G'⟩ := h' m
  -- On the coset of each `σ` with fixed field `k`, `Φ - Ψ` takes the value `F γ - G γ`; where the
  -- fixed field is `k'`, it takes the value of `F' - G'`.
  refine ⟨Φ - Ψ, sub_mem hΦ hΨ, fun σ hσ s γ hs hγ ↦ ?_, fun σ hσ s γ hs hγ ↦ ?_⟩
  · rw [Pi.sub_apply, hΦ_F σ hσ s γ hs hγ, hΨ_G σ hσ s γ hs hγ, evalGL_sub]
  · rw [Pi.sub_apply, hΦ_F' σ hσ s γ hs hγ, hΨ_G' σ hσ s γ hs hγ, evalGL_sub]

omit [Finite k] in
/-- Let `b` split the indices `n` into ordered blocks. Let `P` be the subgroup of
`GL_n(k') ⋊ Gal(k'/k)` whose matrix part is block upper triangular for `b`, and let `β i` send an
element of `P` to its `i`-th diagonal block together with its Galois part. If each `Ψ i` is a
`Z`-combination of characters of its block's group that descends to `Y i` (its value at `s` over `σ`
with fixed field `k₀` is `Y i` at `s ^ orderOf σ`), then the function induced along `P`
(`induceClassFn`; it conjugates only by matrices, since `rightHom` is the Galois part) from the
product of the `Ψ i ∘ β i` descends to the induction product of the `Y i`, each `Y i` taken in the
dimension of its block. -/
lemma DescendsTo.induceClassFn_parabolic {ι : Type*} [Fintype ι] [LinearOrder ι] {b : n → ι}
    {P : Subgroup (GalSemidirect k k' n)}
    (hP : ∀ s : GalSemidirect k k' n, s ∈ P ↔ s.left ∈ parabolic b)
    (β : ∀ i : ι, P →* GalSemidirect k k' {j // b j = i})
    (hβ : ∀ (i : ι) (s : P),
      β i s = ⟨blockHom b i ⟨(s : GalSemidirect k k' n).left, (hP s).mp s.property⟩,
        (s : GalSemidirect k k' n).right⟩)
    {Ψ : ∀ i : ι, GalSemidirect k k' {j // b j = i} → ℂ}
    (hΨ : ∀ i : ι, Ψ i ∈ virtualChars Z (GalSemidirect k k' {j // b j = i})) {Y : ι → Hall k₀}
    (hY : ∀ i : ι, DescendsTo (Ψ i) (Y i)) :
    DescendsTo (induceClassFn rightHom P.subtype (∏ i : ι, Ψ i ∘ β i))
      (∏ i : ι, (Y i).rankPart (Nat.card {j // b j = i})) := by
  intro σ hσ
  simp only [Nat.card_eq_fintype_card]
  obtain ⟨r, hr, hr_sub⟩ := exists_isRootChoice_GL (n := n) hσ
  -- Block triangular matrices form a subalgebra, so the roots of elements of the parabolic
  -- subgroup lie in `P`, and `r` restricts to a choice of roots for the two subgroups.
  have hr_mem : ∀ γ ∈ parabolic b, r γ ∈ P := fun γ hγ ↦ (hP _).mpr
    (hr_sub (blockTriangularSubalgebra k' k' b) γ (mem_blockTriangularSubalgebra.mpr (.map _ hγ)))
  -- The preimage of `P` in `GL n k₀` is the parabolic subgroup.
  have h_comap :
      Subgroup.comap (MonoidHom.comp inl (GeneralLinearGroup.map (algebraMap k₀ k'))) P =
        parabolic b := by
    simp [Subgroup.ext_iff, hP, parabolic, BlockTriangular]
  have h_class : IsClassFunction (∏ i : ι, Ψ i ∘ β i) :=
    isClassFunction_of_mem_virtualChars (prod_mem fun i _ ↦ comp_mem_virtualChars (hΨ i) _)
  -- Descent commutes with induction (`DescendsOnCoset.induce`), and the product of the `Y i` is
  -- induced from the parabolic subgroup (`classInner_evalGL_prod`). This reduces the claim to `P`,
  -- where it holds block by block.
  refine DescendsOnCoset.induce hr h_class (fun γ : parabolic (R := k₀) b ↦ (γ : GL n k₀))
    (fun _ ↦ rfl) (hr.restrict_subgroup P h_comap hr_mem) (fun s γ hs hpow ↦ ?_)
      isClassFunction_evalGL
    (classInner_evalGL_prod b Y fun j ↦ mem_univ (b j))
  simp only [Finset.prod_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  have h_pow : β i s ^ orderOf σ = inl ((blockHom b i γ).map (algebraMap k₀ k')) := by
    rw [← map_pow, hpow, hβ]
    -- the diagonal block of the image of `γ` is the image of the diagonal block of `γ`
    rfl
  exact hY i σ hσ (β i s) (blockHom b i γ) (by simpa [hβ] using hs) h_pow

/-- The value of the product `F * G` at `γ` in `GL_m(k)`, sorted by the dimension `a` of the stable
subspace: it is the sum over `a ≤ m` of the value at `γ` of the product of the part of `F` of
dimension `#{j < a} = a` and the part of `G` of dimension `#{j ≥ a} = m - a`. -/
lemma sum_evalGL_prod_rankPart {m : ℕ} (γ : GL (Fin m) k) :
    ∑ a ∈ Iic m,
        (∏ i : Bool, rankPart (Nat.card {j : Fin m // decide (j.val < a) = i}) (cond i F G)).evalGL
          γ =
      (F * G).evalGL γ := by
  -- Expand both products over the stable subspaces `W` and exchange the sums: only `a = dim W`
  -- contributes, and then the quotient has dimension `m - a`.
  -- (`mul_ite` and `not_lt` are erased: without that this simp runs out of steps)
  simp +contextual [mul_simClassOf, -not_lt, -mul_ite, -Nat.not_lt, sum_comm,
    card_fin_lt_of_le ∘ mem_Iic.mp, finrank_quotient, (finrank_le _).trans, evalGL,
    finsum_eq_sum_of_fintype]

/-- `F` lifts to `F'` over `Z` (`New.Lift`) when, for every `m`, one `Z`-combination of characters
of `GL_m(k') ⋊ Gal(k'/k)` descends (`New.DescendsTo`) both to `F` over `k` and to `F'` over `k'`.
Lifting is multiplicative: if `F` lifts to `F'` and `G` lifts to `G'` over `Z`, then the
parabolic-induction product `F * G` lifts to `F' * G'`. -/
lemma Lift.mul (h : Lift Z F F') (h' : Lift Z G G') : Lift Z (F * G) (F' * G') := by
  -- For each `a ≤ m` split `Fin m` into blocks of sizes `a` and `m - a`, pull the characters of the
  -- two lifts back along the blocks, induce from the parabolic subgroup, and sum over `a`.
  intro m
  let b (a : ℕ) (j : Fin m) : Bool := decide (j.val < a)
  have hblock : ∀ i : Bool, Lift Z (cond i F G) (cond i F' G') := Bool.forall_bool.mpr ⟨h', h⟩
  have h_lifts (a : ℕ) (i : Bool) :
      HasCommonLift Z (cond i F G) (cond i F' G') {j // b a j = i} :=
    (hblock i).hasCommonLift _
  choose Φ hΦ hΦ_k hΦ_k' using h_lifts
  -- `P a`: the elements whose matrix part is block upper triangular for the levels `b a`.
  let P (a : ℕ) : Subgroup (GalSemidirect k k' (Fin m)) :=
    { carrier := {s | s.left ∈ parabolic (b a)}
      mul_mem' := fun {x _} hx hy ↦ hx.mul (hy.map x.right)
      one_mem' := by simp
      inv_mem' := fun {x} hx ↦ .map x.right⁻¹ ((parabolic _).inv_mem hx) }
  -- `β a i`: the diagonal block of level `i`, with the same Galois part.
  let β (a : ℕ) (i : Bool) : P a →* GalSemidirect k k' {j // b a j = i} :=
    .mk' (fun s ↦ ⟨blockHom (b a) i ⟨(s : GalSemidirect k k' (Fin m)).left, s.property⟩,
        (s : GalSemidirect k k' (Fin m)).right⟩) fun x y ↦ by
      refine SemidirectProduct.ext ?_ rfl
      -- Taking a diagonal block is multiplicative and commutes with the Galois action on entries.
      exact (blockHom (b a) i).map_mul ⟨(x : GalSemidirect k k' (Fin m)).left, x.property⟩
        ⟨galActionGL k k' _ (x : GalSemidirect k k' (Fin m)).right
            (y : GalSemidirect k k' (Fin m)).left,
          y.property.map (x : GalSemidirect k k' (Fin m)).right⟩
  -- `P a` meets the coset of `GL_m(k')` over each `σ` in the Galois group, in `inr σ`.
  have h_surj (a : ℕ) : Surjective (rightHom.comp (P a).subtype) :=
    fun σ ↦ ⟨⟨inr σ, blockTriangular_one⟩, rfl⟩
  have h_virt (a : ℕ) :
      induceClassFn rightHom (P a).subtype (∏ i, Φ a i ∘ β a i) ∈
        virtualChars Z (GalSemidirect k k' (Fin m)) :=
    induceClassFn_mem_virtualChars (h_surj a)
      (prod_mem fun i _ ↦ comp_mem_virtualChars (hΦ a i) _)
  refine ⟨∑ a ∈ Iic m, induceClassFn rightHom (P a).subtype (∏ i, Φ a i ∘ β a i),
    sum_mem fun a _ ↦ h_virt a, fun σ hσ s γ hs hpow ↦ ?_, fun σ hσ s γ hs hpow ↦ ?_⟩
  -- Over `k` and over `k'` alike, `sum_evalGL_prod_rankPart` splits the product by `a`, and each
  -- term is `DescendsTo.induceClassFn_parabolic` for the blocks of `b a`.
  all_goals
    rw [Finset.sum_apply, ← sum_evalGL_prod_rankPart]
    refine sum_congr rfl fun a _ ↦
      DescendsTo.induceClassFn_parabolic (fun _ ↦ .rfl) (β a) (fun _ _ ↦ rfl) (hΦ a) ?_ σ hσ s γ hs
        hpow
  exacts [hΦ_k a, hΦ_k' a]

/-! ### The inverse of the constant function, and characters of degree one -/

/-- If F lifts to F' with coefficients in a commutative ring R, then F·μ lifts to F'·μ. Here μ is
the inverse of the constant function 1 for the parabolic-induction product. -/
lemma Lift.mulMoebius (h : Lift R F F') : Lift R F.mulMoebius F'.mulMoebius := by
  -- Iterating `J ↦ J - (constOne * J - 1)` from `J = 0` gives these lifts.
  have hJ (N : ℕ) :
      Lift (k := k) (k' := k') R (moebius + (1 - constOne) ^ N * -moebius)
        (moebius + (1 - constOne) ^ N * -moebius) := by
    induction N with
    | zero => simpa using one.sub one
    | succ N ih =>
      rw [moebius_add_one_sub_constOne_pow_succ_mul, moebius_add_one_sub_constOne_pow_succ_mul]
      exact ih.sub ((lift_constOne.mul ih).sub one)
  -- The `N`-th one agrees with `moebius` in dimension less than `N`, where `(1 - constOne) ^ N`
  -- vanishes.
  have hμ : Lift (k := k) (k' := k') R moebius moebius := by
    intro m
    obtain ⟨Φ, hΦ, hΦ_k, hΦ_k'⟩ := hJ (m + 1) m
    exact ⟨Φ, hΦ, hΦ_k.of_evalGL_eq evalGL_moebius_add_one_sub_constOne_pow_mul,
      hΦ_k'.of_evalGL_eq evalGL_moebius_add_one_sub_constOne_pow_mul⟩
  -- `F.mulMoebius` is the pointwise product of `F` and `moebius`, so `Φ * Ψ` takes the value
  -- `F γ * moebius γ` on the coset of each `σ`.
  intro m
  obtain ⟨Φ, hΦ, hΦ_F, hΦ_F'⟩ := h m
  obtain ⟨Ψ, hΨ, hΨ_k, hΨ_k'⟩ := hμ m
  refine ⟨Φ * Ψ, mul_mem hΦ hΨ, fun σ hσ s γ hs hγ ↦ ?_, fun σ hσ s γ hs hγ ↦ ?_⟩
  · rw [Pi.mul_apply, hΦ_F σ hσ s γ hs hγ, hΨ_k σ hσ s γ hs hγ, evalGL_mulMoebius]
  · rw [Pi.mul_apply, hΦ_F' σ hσ s γ hs hγ, hΨ_k' σ hσ s γ hs hγ, evalGL_mulMoebius]

/-- If F lifts to F', then (−1)^m times the dimension m part of `F.mulMoebius * constOne` lifts to
the same expression for F'. Here `F.mulMoebius` is the pointwise product F·μ, with μ the inverse of
`constOne`. -/
lemma Lift.rankPart_mulMoebius_mul_constOne {m : ℕ} (h : Lift R F F') :
    Lift R ((-1 : ℂ) ^ m • rankPart m (F.mulMoebius * constOne))
      ((-1 : ℂ) ^ m • rankPart m (F'.mulMoebius * constOne)) := by
  have h_part : Lift R (rankPart m (F.mulMoebius * constOne))
      (rankPart m (F'.mulMoebius * constOne)) :=
    rankPart_of_hasCommonLift (h.mulMoebius.mul lift_constOne m)
  -- Lifts are closed under negation, since `-X = X - X - X`.
  obtain h_even | h_odd := m.even_or_odd
  · simpa [h_even] using h_part
  · simpa [h_odd] using (h_part.sub h_part).sub h_part

omit [Finite k] in
/-- Let S be a finite monoid, α an action of Gal(k'/k) on its unit group Sˣ, and ν : S → ℂ a monoid
homomorphism. Then there is a function ϑ on Sˣ ⋊ Gal(k'/k) such that (a) ϑ is a character, (b)
ϑ(s) = ∏_τ ν(α(τ) s₁), with s₁ the component of s in Sˣ, and (c) for σ with fixed field k,
ϑ(s) = ν(γ) whenever s lies over σ and s^{ord σ} = γ. -/
lemma exists_norm_char_semidirect {S : Type*} [Monoid S] [Finite S] (α : Gal(k'/k) →* MulAut Sˣ)
    (ν : S →* ℂ) :
    ∃ ϑ : Sˣ ⋊[α] Gal(k'/k) → ℂ,
      -- (a) `ϑ` is a character
      IsChar ϑ ∧
      -- (b) its value is the product of `ν` over the Galois conjugates
      (∀ s : Sˣ ⋊[α] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), ν (α τ s.left)) ∧
      -- (c) on the cosets of the `σ` with fixed field `k` it is `ν` of the norm
      ∀ σ : Gal(k'/k), HasFixedField k σ →
        DescendsOnCoset rightHom σ inl ϑ fun u : Sˣ ↦ ν u.val := by
  classical
  -- `ϑ s = ∏ τ, ν (α τ s.left)` is multiplicative: in `(a * b).left = a.left * α a.right b.left`
  -- the twist by `a.right` only permutes the factors.
  let ϑ : Sˣ ⋊[α] Gal(k'/k) →* ℂ :=
    { toFun s := ∏ τ, ν (α τ s.left)
      map_one' := by simp
      map_mul' a b := by
        simp [← Equiv.prod_comp (.mulRight a.right) fun τ ↦ ν (α τ b.left), prod_mul_distrib] }
  refine ⟨ϑ, isChar_monoidHom ϑ, fun _ ↦ rfl, fun σ hσ s γ hs hγ ↦ ?_⟩
  -- The fixed field of `σ` is `k`, so `σ` generates the Galois group.
  have h_gen (τ : Gal(k'/k)) : τ ∈ Subgroup.zpowers σ := by
    refine (IntermediateField.fixingSubgroup_fixedField (.zpowers σ)).le fun x ↦ ?_
    obtain ⟨y, hy⟩ : (x : k') ∈ Set.range (algebraMap k k') :=
      hσ.ge (x.property ⟨σ, Subgroup.mem_zpowers σ⟩)
    simp [← hy]
  -- The first component of `s ^ i` is the product of the `α (σ ^ l) s.left`, `l < i`, in order.
  have h_pow (i : ℕ) : ∏ l ∈ range i, ν ((α σ ^ l) s.left) = ν (s ^ i).left := by
    subst hs
    induction i with
    | zero => simp
    | succ i ih =>
      -- the Galois part of `s ^ i` is the `i`-th power of that of `s`
      have h_right : (s ^ i).right = s.right ^ i := map_pow rightHom s i
      simp_all [pow_succ, prod_range_succ, ← map_pow]
  -- As `σ` generates the Galois group, `l ↦ σ ^ l` maps `range (orderOf σ)` bijectively onto it.
  calc ϑ s = ∏ τ : Gal(k'/k), ν (α τ s.left) := rfl
    _ = ∏ l ∈ range (orderOf σ), ν ((α σ ^ l) s.left) := by
      simp [← IsCyclic.image_range_orderOf h_gen, prod_image, pow_injOn_Iio_orderOf]
    _ = ν (s ^ orderOf σ).left := h_pow _
    _ = ν γ := by rw [hγ, left_inl]

end CharacterLifts

/-!
## Green's theorem with Galois action for Brauer functions

Let `k'/k` be an extension of finite fields and `θ` a multiplicative character of an algebraically
closed field `K` over `k'`.
-/

section GreenLift

open Module Hall ComplexConjugate SemidirectProduct Algebra TensorProduct LinearMap FiniteField

attribute [local instance low] Fintype.ofFinite

variable (k k' : Type*) {K L : Type*}
  {m : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k'] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (θ : MulChar K ℂ) [Field L] [Finite L] [Algebra k L]

/-- For a basis `b` of a finite `k`-algebra `A` and an element `t` of `A`, the matrix of left
multiplication by `t` in the basis `b` and left multiplication by `t` on `A` have the same
similarity class. -/
lemma simClassOf_leftMulMatrix {A : Type*} [Ring A] [Algebra k A] [Finite A] (b : Basis (Fin m) k A)
    (t : A) :
    simClassOf (leftMulMatrix b t).toLin' = simClassOf (mulLeft k t) := by
  -- The coordinates in `b` turn multiplication by `t` into its matrix.
  have h_coords (x : A) :
      b.equivFun (mulLeft k t x) = Matrix.toLin' (leftMulMatrix b t) (b.equivFun x) := by
    simp [leftMulMatrix_mulVec_repr]
  exact (simClassOf_eq_of_equiv b.equivFun h_coords).symm

omit [Finite k'] [Finite L] in
/-- Let `b` be a basis of `L` over `k`, and `σ ∈ Gal(k'/k)`. Applying `σ` to the factor `k'` of
`k' ⊗[k] L` applies `σ` to the coordinates in the basis of `k' ⊗[k] L` over `k'` induced by `b`. -/
private lemma basis_repr_congr_one_apply (b : Basis (Fin m) k L) (σ : Gal(k'/k))
    (x : k' ⊗[k] L) (j : Fin m) :
    (basis k' b).repr (Algebra.TensorProduct.congr σ (1 : Gal(L/k)) x) j =
      σ ((basis k' b).repr x j) := by
  induction x with
  | tmul a l => aesop
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Let `σ ∈ Gal(k'/k)` have fixed field `k` and act on `k' ⊗[k] L` through the factor `k'`. A unit
of `k' ⊗[k] L` is `1 ⊗ y` for a unit `y` of `L` exactly when `σ` fixes it. -/
private lemma mem_range_unitsMap_includeRight_iff {σ : Gal(k'/k)} (hσ : HasFixedField k σ)
    (x : (k' ⊗[k] L)ˣ) :
    x ∈ (Units.map (includeRight : L →ₐ[k] k' ⊗[k] L).toRingHom.toMonoidHom).range ↔
      Algebra.TensorProduct.congr σ (1 : Gal(L/k)) x.val = x.val := by
  let b : Basis (Fin (finrank k L)) k L := Module.finBasis k L
  let B : Basis (Fin (finrank k L)) k' (k' ⊗[k] L) := basis k' b
  constructor
  · rintro ⟨y, rfl⟩
    simp
  intro hx
  -- the coordinates of `x` in `B` are fixed by `σ`, so they lie in `k`
  have h_coord_mem (j : Fin (finrank k L)) : ∃ c : k, algebraMap k k' c = B.repr x j :=
    hσ.ge <| show σ (B.repr x j) = B.repr x j by
      rw [← basis_repr_congr_one_apply k k' b σ x j, hx]
  choose c hc using h_coord_mem
  have h_tmul_eq : (1 : k') ⊗ₜ[k] b.equivFun.symm c = x.val :=
    B.ext_elem fun j ↦ by simp [B, hc, Finsupp.single_apply]
  have h_ne : b.equivFun.symm c ≠ 0 := fun h_zero ↦ x.ne_zero (by simp [← h_tmul_eq, h_zero])
  exact ⟨Units.mk0 _ h_ne, Units.ext h_tmul_eq⟩

omit [IsAlgClosed K] in
/-- Let `L` be an extension of `k` of degree `m` with basis `b`. Let `β` be the action of
`Gal(k'/k)` on `(k' ⊗[k] L)ˣ` through the factor `k'`, and let `ρ` map `(k' ⊗[k] L)ˣ ⋊ Gal(k'/k)` to
`GL_m(k') ⋊ Gal(k'/k)` by sending a unit to its multiplication matrix in the basis induced by `b`;
by `h_comp` this map turns `β` into the entrywise action `galActionGL`. Suppose `ϑ` is a character
of `(k' ⊗[k] L)ˣ ⋊ Gal(k'/k)` with `ϑ s = θ (φ u)` whenever `s` lies over some `σ` with fixed field
`k` and `s ^ orderOf σ = u`. Then the induction of `ϑ` along `ρ` descends over `k` to
`(New.Hall.greenCuspidal k θ).mulMoebius`, that is, to `((β_θ·μ) ∗ 𝟙)·μ`, where `μ` is the inverse
of `𝟙` for the induction product: its value at each such `s` equals that class function at
`s ^ orderOf σ ∈ GL_m(k)`. -/
private lemma descendsTo_induceClassFn_greenCuspidal_mulMoebius [Finite k] (hrank : finrank k L = m)
    (φ : k' ⊗[k] L →ₐ[k'] K) (b : Basis (Fin m) k L) {β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ}
    (hβ_val : ∀ (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ),
      (β τ u : k' ⊗[k] L) = Algebra.TensorProduct.congr τ (1 : Gal(L/k)) u)
    (h_comp : ∀ τ : Gal(k'/k),
      (Units.map (leftMulMatrix (basis k' b)).toMonoidHom).comp (β τ).toMonoidHom =
        (galActionGL k k' (Fin m) τ).toMonoidHom.comp
          (Units.map (leftMulMatrix (basis k' b)).toMonoidHom))
    {ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m)}
    (hρ : ρ = SemidirectProduct.map (Units.map (leftMulMatrix (basis k' b)).toMonoidHom)
      (MonoidHom.id Gal(k'/k)) h_comp)
    {ϑ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) → ℂ} (hϑ_char : IsChar ϑ)
    (hϑ_descends : ∀ σ : Gal(k'/k), HasFixedField k σ →
      DescendsOnCoset rightHom σ inl ϑ fun u : (k' ⊗[k] L)ˣ ↦ θ (φ u.val)) :
    DescendsTo (induceClassFn rightHom ρ ϑ) (greenCuspidal k θ).mulMoebius := by
  subst hρ
  intro σ hσ
  let B : Basis (Fin m) k' (k' ⊗[k] L) := basis k' b
  have : Fintype (k' ⊗[k] L) := fintypeOfFintype B
  -- The units of `k' ⊗[k] L` fixed by `σ` are those of `L`.
  let ι : Lˣ →* (k' ⊗[k] L)ˣ :=
    Units.map (includeRight : L →ₐ[k] k' ⊗[k] L).toRingHom.toMonoidHom
  have hfix (x : (k' ⊗[k] L)ˣ) : x ∈ ι.range ↔ β σ x = x := by
    simpa [ι, Units.ext_iff, hβ_val] using mem_range_unitsMap_includeRight_iff k k' hσ x
  -- Descent commutes with induction (`DescendsOnCoset.induce`), so it remains to see by inner
  -- products that `(greenCuspidal k θ).mulMoebius` is induced from `Lˣ`: this is
  -- `rankInner_greenCuspidal_mulMoebius`.
  obtain ⟨r_GL, hr_GL, -⟩ := exists_isRootChoice_GL (n := Fin m) hσ
  -- `σ` acts on the units through a `σ`-semilinear ring map: both sides send `x` to `σ x ⊗ 1`
  have hg_semiconj : Function.Semiconj (algebraMap k' (k' ⊗[k] L)) σ
      (Algebra.TensorProduct.congr σ (1 : Gal(L/k)) : k' ⊗[k] L →+* k' ⊗[k] L) := fun _ ↦ rfl
  obtain ⟨r_units, hr_units, -⟩ := exists_isRootChoice (β := β)
    (Algebra.TensorProduct.congr σ (1 : Gal(L/k))) (hβ_val σ) hg_semiconj
    (Units.map_injective (RingHom.injective _)) hfix
  -- `ρ` sends a unit of `L` to its matrix in the basis `b`, seen over `k'`
  have h_comm (y : Lˣ) :
      SemidirectProduct.map (Units.map (leftMulMatrix B).toMonoidHom) (MonoidHom.id Gal(k'/k))
          h_comp ((SemidirectProduct.inl.comp ι) y) =
        (SemidirectProduct.inl.comp (Matrix.GeneralLinearGroup.map (algebraMap k k')))
          (Units.map (leftMulMatrix b).toMonoidHom y) := by
    ext i j
    · simp [B, ι, leftMulMatrix_eq_repr_mul]
    · rfl
  refine .induce hr_GL hϑ_char.isClassFunction (Units.map (leftMulMatrix b).toMonoidHom) h_comm
    hr_units (fun s γ ↦ hϑ_descends σ hσ s (ι γ)) isClassFunction_evalGL fun χ hχ ↦ ?_
  obtain ⟨Y, rfl⟩ := exists_eq_evalGL hχ
  -- `μ` is real, so it moves to the other side of the inner product
  have h_rank_eq : rankInner m (greenCuspidal k θ).mulMoebius Y =
      rankInner (finrank k L) (greenCuspidal k θ) Y.mulMoebius := by
    simp [← hrank, rankInner.eq_1, mul_right_comm, mul_assoc]
  -- the latter is a mean over `Lˣ` (`rankInner_greenCuspidal_mulMoebius`)
  rw [classInner_evalGL, Fintype.card_fin, h_rank_eq,
    rankInner_greenCuspidal_mulMoebius θ ((AlgHom.liftEquiv k k' L K).symm φ) Y]
  -- the matrix of `z` in `b` has the class of multiplication by `z`
  simp [ι, classInner, evalGL, simClassOf_leftMulMatrix]

omit [IsAlgClosed K] [Algebra k K] [IsScalarTower k k' K] in
/-- Descent over `k'` in `exists_torus_induced_descendsTo`. Let `B` be a `k'`-basis of `k' ⊗[k] L`,
let `β` be the action of `Gal(k'/k)` on `(k' ⊗[k] L)ˣ` through the factor `k'`, and let
`ρ : (k' ⊗[k] L)ˣ ⋊ Gal(k'/k) → GL_m(k') ⋊ Gal(k'/k)` send a unit to its matrix in `B`. If `ϑ` is a
character with `ϑ(s) = ∏_τ θ(φ(τ s₁))`, where `s₁` is the unit part of `s`, then the class function
induced from `ϑ` along `ρ` over `Gal(k'/k)` satisfies `DescendsTo` (equals `X` on `GL_m(k')`) for
every `X : Hall k'` whose rank-`m` inner product with every `Y` is the mean over units `t` of
`conj θ(φ(∏_τ τ t))` times `Y` at the class of multiplication by `t`. -/
private lemma descendsTo_induceClassFn_of_rankInner_eq (φ : k' ⊗[k] L →ₐ[k'] K)
    (B : Basis (Fin m) k' (k' ⊗[k] L)) {β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ}
    (hβ_val : ∀ (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ),
      (β τ u : k' ⊗[k] L) = Algebra.TensorProduct.congr τ (1 : Gal(L/k)) u)
    (h_comp : ∀ τ : Gal(k'/k),
      (Units.map (leftMulMatrix B).toMonoidHom).comp (β τ).toMonoidHom =
        (galActionGL k k' (Fin m) τ).toMonoidHom.comp (Units.map (leftMulMatrix B).toMonoidHom))
    {ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m)}
    (hρ : ρ = SemidirectProduct.map (Units.map (leftMulMatrix B).toMonoidHom)
      (MonoidHom.id Gal(k'/k)) h_comp)
    {ϑ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) → ℂ} (hϑ_char : IsChar ϑ)
    (hϑ_eq_prod : ∀ s : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), θ (φ (β τ s.left)))
    (X : Hall k')
    (hX : ∀ Y : Hall k',
      rankInner m X Y =
        finMean fun t : (k' ⊗[k] L)ˣ ↦
          conj (θ (φ (∏ τ : Gal(k'/k),
              Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
            Y (simClassOf (mulLeft k' t.val))) :
    DescendsTo (induceClassFn rightHom ρ ϑ) X := by
  have : Fintype (k' ⊗[k] L) := fintypeOfFintype B
  -- Here `σ = 1`, and every unit of `k' ⊗[k] L` is its own root.
  intro σ hσ
  obtain rfl : σ = 1 := σ.ext fun x ↦ hσ.le ⟨x, rfl⟩
  obtain ⟨r_GL, hr_GL, -⟩ := exists_isRootChoice_GL (n := Fin m) hσ
  have hr_units : IsRootChoice (rightHom.comp ρ) 1 inl inl :=
    { injective := inl_injective
      -- `inl γ` lies over `1`, whose order is one
      map_apply := by simp [hρ]
      pow_orderOf := by simp
      map_conj := by simp [← map_inv, ← map_mul]
      -- the kernel of `rightHom` is the image of `inl`
      mem_range_of_conj := by simp +contextual [hρ, range_inl_eq_ker_rightHom] }
  have h_comm (t : (k' ⊗[k] L)ˣ) :
      ρ (inl t) = (SemidirectProduct.inl.comp (Matrix.GeneralLinearGroup.map (algebraMap k' k')))
        (t.map (leftMulMatrix B)) := by simp [hρ]
  have h_lift : DescendsOnCoset (rightHom.comp ρ) 1 inl ϑ (ϑ ∘ inl) := by simp_all [DescendsOnCoset]
  -- Descent commutes with induction; the inner products with class functions are those of `hX`.
  refine .induce hr_GL hϑ_char.isClassFunction (fun t ↦ t.map (leftMulMatrix B)) h_comm hr_units
    h_lift isClassFunction_evalGL fun χ hχ ↦ ?_
  obtain ⟨Y, rfl⟩ := exists_eq_evalGL hχ
  have h_summand (t : (k' ⊗[k] L)ˣ) :
      ϑ (inl t) =
        θ (φ (∏ τ : Gal(k'/k), Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val)) := by
    aesop (add simp [hϑ_eq_prod, hβ_val, map_prod])
  rw [classInner_evalGL, Fintype.card_fin, hX Y]
  -- the matrix of `t` in `B` has the class of multiplication by `t`
  simp [classInner, evalGL, simClassOf_leftMulMatrix, h_summand]

variable [Finite k]

omit [IsAlgClosed K] in
/-- Let `k ⊆ k'` be finite fields, `K` a field over `k'` with a multiplicative character `θ`, `L` an
extension of `k` of degree `m`, and `φ : k' ⊗[k] L → K` a `k'`-algebra map. (a) There is a character
`Φ` of `GL_m(k') ⋊ Gal(k'/k)` that (b) descends over `k` to `C_θ·μ`, and (c) descends over `k'` to
every `X : Hall k'` whose rank-`m` inner product with every `Y` is the mean over `t ∈ (k' ⊗[k] L)ˣ`
of `conj θ(φ(∏_τ τ t))` times `Y` at the class of multiplication by `t`. Here
`C_θ = greenCuspidal k θ = (β_θ·μ) ∗ 1`, `μ` is the inverse of the constant function 1 for parabolic
induction, `τ ∈ Gal(k'/k)` acts on the factor `k'`, and `DescendsTo Φ X` means `Φ(s) = X(s^{ord σ})`
whenever `s` lies over a `σ` whose fixed field is the field of `X`. -/
lemma exists_torus_induced_descendsTo (hrank : finrank k L = m) (φ : k' ⊗[k] L →ₐ[k'] K) :
    ∃ Φ : GalSemidirect k k' (Fin m) → ℂ,
      -- (a)
      IsChar Φ ∧
      -- (b)
      DescendsTo Φ (greenCuspidal k θ).mulMoebius ∧
      -- (c)
      ∀ X : Hall k',
        (∀ Y : Hall k',
          rankInner m X Y =
            finMean fun t : (k' ⊗[k] L)ˣ ↦
              conj (θ (φ (∏ τ : Gal(k'/k),
                  Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
                Y (simClassOf (mulLeft k' t.val))) →
        DescendsTo Φ X := by
  -- A basis of `L` embeds `Aˣ ⋊ Gal(k'/k)`, `A = k' ⊗ L`, in `GalSemidirect` (the map `ρ`);
  -- induce from there the character `ϑ (a, σ) = ∏ τ, θ (φ (τ a))`.
  let b : Basis (Fin m) k L := finBasisOfFinrankEq k L hrank
  let B : Basis (Fin m) k' (k' ⊗[k] L) := basis k' b
  have : Fintype (k' ⊗[k] L) := fintypeOfFintype B
  -- `σ` acts on `A` through the first factor, hence on coordinates in the basis `B`
  let g (σ : Gal(k'/k)) : k' ⊗[k] L ≃ₐ[k] k' ⊗[k] L := Algebra.TensorProduct.congr σ (1 : Gal(L/k))
  have hrepr (σ : Gal(k'/k)) (x : k' ⊗[k] L) (j : Fin m) : B.repr (g σ x) j = σ (B.repr x j) :=
    basis_repr_congr_one_apply k k' b σ x j
  let β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ :=
    .mk' (fun σ ↦ Units.mapEquiv (g σ).toMulEquiv) (by aesop (add simp B.ext_elem_iff))
  -- the matrix of `g σ x` in `B` is the matrix of `x` with `σ` applied to its entries
  have hβ_matrix (σ : Gal(k'/k)) :
      (Units.map (leftMulMatrix B).toMonoidHom).comp (β σ).toMonoidHom =
        (galActionGL k k' (Fin m) σ).toMonoidHom.comp
          (Units.map (leftMulMatrix B).toMonoidHom) := by
    ext
    simp [galActionGL, β, ← hrepr, B, g, Units.mapEquiv, leftMulMatrix_eq_repr_mul]
  let ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m) :=
    map (Units.map (leftMulMatrix B).toMonoidHom) (MonoidHom.id Gal(k'/k)) hβ_matrix
  obtain ⟨ϑ, hϑ_char, hϑ_eq_prod, hϑ_descends⟩ := exists_norm_char_semidirect β (θ.comp φ)
  have hΦ_char : IsChar (induceClassFn rightHom ρ ϑ) :=
    isChar_of_mem_virtualChars
      (induceClassFn_mem_virtualChars rightHom_surjective hϑ_char.mem_virtualChars)
  have hβ_val (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ) : (β τ u : k' ⊗[k] L) = g τ u := rfl
  refine ⟨induceClassFn rightHom ρ ϑ, hΦ_char, ?_, fun X hX ↦ ?_⟩
  · exact descendsTo_induceClassFn_greenCuspidal_mulMoebius k k' θ hrank φ b hβ_val hβ_matrix rfl
      hϑ_char hϑ_descends
  · exact descendsTo_induceClassFn_of_rankInner_eq k k' θ φ B hβ_val hβ_matrix rfl
      hϑ_char hϑ_eq_prod X hX

/-- For a multiplicative character `θ` of `K`, let `β_θ = New.Hall.brauerLift k θ` send a matrix
over `k` to the sum of `θ` over the roots of its characteristic polynomial, with multiplicity. Then
some class function `B : Hall k'` lifts `β_θ` over `ℤ` (`New.Lift`). That is, for each `m` one
ℤ-combination of characters of `GL_m(k') ⋊ Gal(k'/k)` descends to both. -/
lemma exists_lift_brauerLift : ∃ B : Hall k', Lift ℤ (brauerLift k θ) B := by
  -- `(greenCuspidal k θ).mulMoebius` has a lift `I`, by `exists_torus_induced_descendsTo` in each
  -- positive dimension.
  obtain ⟨I, hI⟩ : ∃ I : Hall k', Lift ℤ (greenCuspidal k θ).mulMoebius I := by
    refine Lift.exists_lift_of_descendsTo ?_
    rintro (_ | m)
    · -- in dimension `0` the function `greenCuspidal k θ` vanishes, and `0` descends to it
      exact ⟨0, zero_mem _,
        by simp [greenCuspidal_eq_zero_of_dim_lt_one, DescendsTo, DescendsOnCoset, evalGL]⟩
    · -- in dimension `m + 1`, use the extension of `k` of degree `m + 1`
      obtain ⟨Φ, hΦ_char, hΦ_descends, -⟩ := exists_torus_induced_descendsTo k k' θ
        (finrank_extension k (ringChar k) (m + 1)) (AlgHom.liftEquiv k k' _ K IsAlgClosed.lift)
      exact ⟨Φ, hΦ_char.mem_virtualChars, hΦ_descends⟩
  -- Recursion on the dimension: liftable `J` that agree with `-greenCuspidal k θ` below `N`.
  have h_approx (N : ℕ) : ∃ (J : Hall k) (J' : Hall k'),
      Lift ℤ J J' ∧ ∀ c : SimClass k, c.dim < N → (greenCuspidal k θ + J : Hall k) c = 0 := by
    induction N with
    | zero => exact ⟨constOne, constOne, .lift_constOne, nofun⟩
    | succ N ih =>
      obtain ⟨J, J', hJ, hJ_vanish⟩ := ih
      refine ⟨((greenCuspidal k θ).mulMoebius - (J * constOne - J).mulMoebius) * constOne,
        (I - (J' * constOne - J').mulMoebius) * constOne,
        (hI.sub ((hJ.mul .lift_constOne).sub hJ).mulMoebius).mul .lift_constOne, ?_⟩
      -- `(greenCuspidal k θ + J) * (1 - constOne)` vanishes one dimension further, and
      -- `greenCuspidal k θ * constOne` is `-brauerLift k θ`.
      have hstep (c : SimClass k) (hc : c.dim < N + 1) :
          greenCuspidal k θ c + J c = (J * constOne : Hall k) c - brauerLift k θ c := by
        have h_prod_zero : ((greenCuspidal k θ + J) * (1 - constOne) ^ 1 : Hall k) c = 0 :=
          Hall.mul_apply_eq_zero_of_dim_lt hJ_vanish (one_sub_constOne_pow_apply_eq_zero 1) c hc
        have h_expand : ((greenCuspidal k θ + J) * (1 - constOne) ^ 1 : Hall k) =
            greenCuspidal k θ + J + brauerLift k θ - J * constOne := by
          rw [pow_one, mul_sub, mul_one, add_mul, greenCuspidal_mul_constOne]
          abel
        rw [h_expand] at h_prod_zero
        simp only [sub_eq_add_neg, Hall.add_apply, Hall.neg_apply] at h_prod_zero
        linear_combination h_prod_zero
      -- So `(brauerLift k θ + greenCuspidal k θ - (J * constOne - J)).mulMoebius` vanishes below
      -- `N + 1`, and its product with `constOne` is `greenCuspidal k θ` plus the next function.
      nth_rw 1 [greenCuspidal, ← add_mul]
      refine Hall.mul_apply_eq_zero_of_dim_lt (n := 0) (fun c hc ↦ ?_) nofun
      simp only [sub_eq_add_neg, Hall.add_apply, Hall.neg_apply, mulMoebius]
      linear_combination moebius c * hstep c hc
  obtain ⟨C, hC⟩ : ∃ C : Hall k', Lift ℤ (-greenCuspidal k θ) C := by
    refine Lift.exists_lift_of_descendsTo fun m ↦ ?_
    obtain ⟨J, J', hJ, hJ_vanish⟩ := h_approx (m + 1)
    obtain ⟨Φ, hΦ_virt, hΦ_J, -⟩ := hJ m
    refine ⟨Φ, hΦ_virt, hΦ_J.of_evalGL_eq fun γ ↦ ?_⟩
    -- `J` agrees with `-greenCuspidal k θ` at the class of `γ`, whose dimension is `m < m + 1`
    have h_sum_zero :
        greenCuspidal k θ (simClassOf (Matrix.toLin' γ.val)) +
          J (simClassOf (Matrix.toLin' γ.val)) = 0 :=
      hJ_vanish _ (by simp)
    rw [Hall.evalGL, Hall.evalGL, Hall.neg_apply]
    linear_combination h_sum_zero
  -- `brauerLift k θ = -greenCuspidal k θ * constOne`
  have h_brauer : brauerLift k θ = -greenCuspidal k θ * constOne := by
    rw [neg_mul, greenCuspidal_mul_constOne, neg_neg]
  exact ⟨C * constOne, by simpa only [h_brauer] using hC.mul .lift_constOne⟩

end GreenLift

end New

end GrhPort5
