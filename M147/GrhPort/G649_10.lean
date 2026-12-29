module

public import GrhPort.G222_8
public import GrhPort.G638_11
public import GrhPort.G418_11
public import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
public import GrhPort.G364_8
public import GrhPort.G477_5
public import Lib.GLn.SchurModule.SchurOrthogonality
public import GrhPort.G351_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Congruences.Selmer.StickelbergerSystems
section GrhPort0

/-!
# Stickelberger systems

A Stickelberger system consists of elements `Θ_Q` of the group rings over `ℤ̄_ℓ` of the class groups
`Cl_Q` of norm-one finite ideles, one for each finite set `Q` of places. Their values under
characters for `Q` change by Euler factors when `Q` grows to an auxiliary set. A character for
`Q` is a Galois character with `IsFromU1 (placesDividing E ℓ) Q`; it is read on `Cl_Q` through
`y / ȳ ↦ Art y`. Its order is not assumed to be a power of `ℓ`.

* `New.Selmer.U1ClassGroup`, `New.Selmer.groupRingEval`: the group `Cl_Q`, and the value of a
  function on the Galois group at an element of its group ring.
* `New.Selmer.StickelbergerSystem`, `New.Selmer.StickelbergerSystem.β`: the systems and their
  constant.

Notions from other files:
* `New.Ω`: the algebraic closure of `ℚ` into which every number field in this file is embedded;
  `Gal(Ω/E)` is the absolute Galois group of `E`, and `New.ClosurePlace` is the type of places
  (valuation subrings) of `Ω`.
* `New.IsFromU1 S I χ`, for sets `S` and `I` of finite places of a CM field `E`: the Galois
  character `χ` is locally constant and satisfies `χ(Art y) = η(y / ȳ)` for an idele class
  character `η` that is trivial on the local components at `S` and its conjugates and has
  modulus `I` away from these places.
* `New.IsAuxiliary S Q`: the places of `Q` have prime norm, neither they nor their conjugates lie in
  `S`, and their conjugates lie outside `Q`.
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements.
* `New.artinMap`: the Artin map from the finite ideles to the abelianised Galois group.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New

open Finset

open scoped ENNReal

section Characters

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C C' : Type*}
  [CommMonoid C] [CommMonoid C'] {S I I' : Set (FinPlace E)} {χ χ' : Gal(Ω/E) →* C}

/-- Enlarging the modulus: let the character `χ` of the absolute Galois group `Gal(Ω/E)` satisfy
`χ(Art y) = η(y / ȳ)` for an idele class character `η` of modulus `I` that is trivial at the places
of `S` and their conjugates (`IsFromU1 S I χ`). Then the same holds for any modulus `I'` that
contains `I`. -/
lemma IsFromU1.mono (hχ : IsFromU1 S I χ) (h_subset : I ⊆ I') : IsFromU1 S I' χ := by
  obtain ⟨η, η_principal, η_unit, η_artin⟩ := hχ.exists_ideleChar
  exact ⟨hχ.isLocallyConstant, η, η_principal,
    fun a ha h_one ↦ η_unit a ha fun w ⟨hw_mem, hw⟩ ↦ h_one w ⟨h_subset hw_mem, hw⟩, η_artin⟩

/-- Let the Galois character `χ` with values in a commutative monoid `C` satisfy
`χ(Art y) = η(y / ȳ)` for an idele class character `η` of modulus `I` that is trivial at the places
of `S` and their conjugates (`IsFromU1 S I χ`). For a homomorphism `f : C → C'` the same holds for
`f ∘ χ`, with `f ∘ η` in place of `η`. -/
lemma IsFromU1.map (hχ : IsFromU1 S I χ) (f : C →* C') : IsFromU1 S I (f.comp χ) := by
  obtain ⟨η, η_principal, η_unit, η_artin⟩ := hχ.exists_ideleChar
  exact ⟨hχ.isLocallyConstant.comp f, f.comp η, fun x ↦ by simp [η_principal],
    fun a ha h_one ↦ by simp [η_unit a ha h_one], fun x g hx ↦ by simp [η_artin x g hx]⟩

/-- The trivial Galois character comes from the trivial idele class character, so it satisfies
`IsFromU1 S I` for all sets `S` and `I` of places. -/
lemma IsFromU1.one : IsFromU1 S I (1 : Gal(Ω/E) →* C) :=
  ⟨IsLocallyConstant.const 1, 1, by simp⟩

/-- If the Galois characters `χ` and `χ'` of `Gal(Ω/E)` both satisfy `IsFromU1 S I`, that is, they
come by `y ↦ y / ȳ` from idele class characters of modulus `I` that are trivial at the places of `S`
and their conjugates, then so does their product `χ * χ'`; it comes from the product of these idele
class characters. -/
lemma IsFromU1.mul (hχ : IsFromU1 S I χ) (hχ' : IsFromU1 S I χ') : IsFromU1 S I (χ * χ') := by
  obtain ⟨η, η_principal, η_unit, η_artin⟩ := hχ.exists_ideleChar
  obtain ⟨η', η'_principal, η'_unit, η'_artin⟩ := hχ'.exists_ideleChar
  exact ⟨hχ.isLocallyConstant.mul hχ'.isLocallyConstant, η * η', by simp [*],
    fun a ha h_one ↦ by simp [η_unit a ha h_one, η'_unit a ha h_one],
    fun x g hx ↦ by simp [η_artin x g hx, η'_artin x g hx]⟩

end Characters

/-- Let `I'` be a finite set of places of a CM field that is auxiliary for `S`: its places have
prime norm, neither they nor their conjugates lie in `S`, and their conjugates lie outside `I'`.
Then every subset `I` of `I'` is auxiliary for `S`. -/
lemma IsAuxiliary.mono {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {S I I' : Finset (FinPlace E)} (h_aux : IsAuxiliary S I') (h_subset : I ⊆ I') :
    IsAuxiliary S I := by
  intro v hv
  obtain ⟨hvS, h_prime, h_star_notMem, h_starS⟩ := h_aux v (h_subset hv)
  exact ⟨hvS, h_prime, fun h_mem ↦ h_star_notMem (h_subset h_mem), h_starS⟩

namespace Selmer

section ClassGroup

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  (Q : Finset (FinPlace E))

/-- The group `Cl_Q`: finite ideles `u` with `u ū = 1`, modulo those in `Eˣ` and the units that
are `≡ 1` at the primes of `Q`. -/
abbrev U1ClassGroup : Type :=
  unitary (𝔸f E) ⧸ Subgroup.closure {u : unitary (𝔸f E) |
    Unitary.toUnits u ∈ principalIdele.range ∨ Unitary.toUnits u ∈ idelesUnitOff ∅ ∧
      ∀ w ∈ Q, Valued.v ((ideleAt w (Unitary.toUnits u)).1 - 1) < 1}

/-- The class of `y / ȳ` in `Cl_Q`, for a finite idele `y`. -/
def divStarClass : (𝔸f E)ˣ →* U1ClassGroup Q := (QuotientGroup.mk' _).comp divStar.toMonoidHom

/-- Let `E` be a CM field, with complex conjugation `y ↦ ȳ`, and `Q` a finite set of finite places
of `E`. The map `divStarClass Q`, which sends a finite idele `y` to the class of `y / ȳ` in `Cl_Q`,
is surjective, by Hilbert's Theorem 90 for finite ideles. -/
lemma divStarClass_surjective (Q : Finset (FinPlace E)) :
    Function.Surjective (divStarClass Q : (𝔸f E)ˣ → U1ClassGroup Q) := by
  refine QuotientGroup.mk_surjective.forall.2 fun u ↦ ?_
  let σ : Gal(E/NumberField.maximalRealSubfield E) := NumberField.IsCMField.complexConj E
  -- The adele map of complex conjugation is, by definition, the involution `star`.
  have h_star_mul : adeleMap σ u.1 * u.1 = 1 := Unitary.coe_star_mul_self u
  have h_norm : ∏ i ∈ range (orderOf σ), adeleMap (↑(σ ^ i) : E →+* E) u.1 = 1 := by
    simpa [σ, NumberField.IsCMField.orderOf_complexConj, range, AlgEquiv.aut_one] using h_star_mul
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hilbert90_finite_idele h_norm
  have h_eq : u.1 * star y.1 = y.1 := hy
  have h_divStar : y.1 * star y⁻¹.1 = u.1 := by
    nth_rw 1 [← h_eq, mul_assoc, ← star_mul', Units.mul_inv, star_one, mul_one]
  exact ⟨y, congrArg QuotientGroup.mk (Subtype.ext h_divStar)⟩

variable {Q}

/-- A chosen element of the Galois group that lifts `Art y`, for a chosen finite idele `y` with
`y / ȳ` in the class `c`. -/
def galoisLift (c : U1ClassGroup Q) : Gal(Ω/E) :=
  (artinMap Gal(Ω/E) (Function.surjInv (divStarClass_surjective Q) c)).out

/-- Let `E` be a CM field, `Gal(Ω/E)` its absolute Galois group, and `Q` a finite set of places of
`E`. Let the character `χ` of `Gal(Ω/E)` satisfy `χ(Art y) = η(y / ȳ)` for an idele class character
`η` of modulus `Q` that is trivial at the places of `S` and their conjugates (`IsFromU1 S Q χ`). If
the image of `g` in the abelianised Galois group is the Artin symbol of the idele `y`, then `χ` has
the same value at `g` and at `galoisLift (divStarClass Q y)`, the chosen Galois element for the
class of `y / ȳ` in `Cl_Q`. -/
lemma _root_.New.IsFromU1.apply_galoisLift {C : Type*} [CommMonoid C] {S : Set (FinPlace E)}
    {χ : Gal(Ω/E) →* C} (hχ : IsFromU1 S Q χ) {y : (𝔸f E)ˣ} {g : Gal(Ω/E)}
    (hy : artinMap Gal(Ω/E) y = g) : χ (galoisLift (divStarClass Q y)) = χ g := by
  -- On norm-one ideles the idele character of `χ` factors through a homomorphism `η'` on `Cl_Q`;
  -- both sides are the value of `η'` at the class of `y / ȳ`.
  obtain ⟨η, η_principal, η_unit, η_artin⟩ : ∃ η : (𝔸f E)ˣ →* C,
      (∀ x : Eˣ, η (principalIdele x) = 1) ∧ (∀ a ∈ idelesUnitOff (Set.conjClosure S),
        (∀ w ∈ (Q : Set _) \ S.conjClosure, Valued.v ((ideleAt w a).val - 1) < 1) → η a = 1) ∧
      ∀ (x : (𝔸f E)ˣ) (h : Gal(Ω/E)), artinMap Gal(Ω/E) x = h → χ h = η (x / star x) :=
    hχ.exists_ideleChar
  let η' : U1ClassGroup Q →* C := QuotientGroup.lift _ (η.comp Unitary.toUnits) <| by
    refine (Subgroup.closure_le (MonoidHom.ker _)).2 ?_
    rintro u (⟨x, hx⟩ | ⟨h_unit, h_one⟩)
    · simpa [← hx] using η_principal x
    · exact η_unit _ (idelesUnitOff_mono bot_le h_unit) fun w ⟨hw, _⟩ ↦ h_one w hw
  have hη' (x : (𝔸f E)ˣ) : η' (divStarClass Q x) = η (x / star x) :=
    congrArg η (Units.ext rfl : Unitary.toUnits (divStar x) = x / star x)
  -- By definition, `galoisLift` lifts the Artin symbol of a chosen preimage `z` of the class.
  let z : (𝔸f E)ˣ := Function.surjInv (divStarClass_surjective Q) (divStarClass Q y)
  have h_lift : artinMap Gal(Ω/E) z = galoisLift (divStarClass Q y) := (Quotient.out_eq _).symm
  calc χ (galoisLift (divStarClass Q y)) = η (z / star z) := η_artin z _ h_lift
    _ = η' (divStarClass Q y) := by rw [← hη', Function.surjInv_eq (divStarClass_surjective Q)]
    _ = χ g := by rw [hη', η_artin y g hy]

variable {O R R' : Type*} [CommSemiring O] [AddCommMonoid R] [Module O R] [AddCommMonoid R']
  [Module O R']

/-- The value of a function `f` on the Galois group, read on `Cl_Q` through `galoisLift` and
extended linearly, at an element of the group ring of `Cl_Q`. -/
def groupRingEval (f : Gal(Ω/E) → R) (a : MonoidAlgebra O (U1ClassGroup Q)) : R :=
  Finsupp.linearCombination O (fun c ↦ f (galoisLift c)) a.coeff

/-- A linear map `L` commutes with the evaluation of group-ring elements: applying it to the value
of `f` gives the value of `L ∘ f`. -/
lemma map_groupRingEval (L : R →ₗ[O] R') (f : Gal(Ω/E) → R)
    (a : MonoidAlgebra O (U1ClassGroup Q)) :
    L (groupRingEval f a) = groupRingEval (fun g : Gal(Ω/E) ↦ L (f g)) a :=
  Finsupp.apply_linearCombination O L _ a.coeff

/-- The value of `f` at an element `∑ i ∈ s, c i • [u i]` of the group ring of `Cl_Q` is the sum
of the `c i • f (galoisLift (u i))`. -/
lemma groupRingEval_sum_single {α : Type*} (s : Finset α) (f : Gal(Ω/E) → R)
    (u : α → U1ClassGroup Q) (c : α → O) :
    groupRingEval f (∑ i ∈ s, MonoidAlgebra.single (u i) (c i)) =
      ∑ i ∈ s, c i • f (galoisLift (u i)) := by simp [groupRingEval, map_sum]

end ClassGroup

section EulerFactor

variable {K : Type*} [Field K] (exps : List ℤ) (a : K) (q : ℕ)

/-- The product of the factors `1 - a ^ (±1) q ^ (-e)` over a list of integers `e` and both
signs. -/
def eulerFactor : K :=
  (exps.map fun e ↦ ∏ ε : ℤˣ, (1 - a ^ (ε : ℤ) * (q : K) ^ (-e))).prod

lemma eulerFactor_nil : eulerFactor [] a q = 1 := rfl

lemma eulerFactor_cons (e : ℤ) : eulerFactor (e :: exps) a q =
    (1 - a * (q : K) ^ (-e)) * (1 - a⁻¹ * (q : K) ^ (-e)) * eulerFactor exps a q := by
  simp [eulerFactor]

/-- The product of Euler factors at `a` is symmetric in `a` and `a⁻¹`. -/
lemma eulerFactor_zpow_units (δ : ℤˣ) :
    eulerFactor exps (a ^ (δ : ℤ)) q = eulerFactor exps a q := by
  rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [eulerFactor, mul_comm]

end EulerFactor

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

open scoped Classical in
/-- A Stickelberger system for a finite set `S₀` of places of the CM field `E` and an element `g₀`
of `Gal(Ω/E)` consists of a character `ϑ = twistChar` unramified outside `S₀` with `ϑ g₀ ≠ 1`, a
list of integers `exponents`, and an element `Θ_Q = element Q` of the group ring of `Cl_Q` over
`ℤ̄_ℓ` for every finite set `Q` of places, whose values under characters for `Q` change by Euler
factors when a place is added to `Q` such that the enlarged set is auxiliary for `S₀`. -/
structure StickelbergerSystem (S₀ : Finset (FinPlace E)) (g₀ : Gal(Ω/E)) where
  /-- The character `ϑ` by which the characters `ψ` are twisted in the Euler factors. -/
  twistChar : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ
  /-- `ϑ` is continuous; so its values are `ℓ`-adic units. -/
  continuous_twistChar : Continuous twistChar
  /-- `ϑ` is unramified outside `S₀`. -/
  unramified : ∀ g ∈ inertiaAbove (S₀ : Set (FinPlace E))ᶜ, twistChar g = 1
  /-- `ϑ` is not trivial at `g₀`. -/
  twistChar_apply_ne_one : twistChar g₀ ≠ 1
  /-- The list of exponents `e` of `(N P)⁻¹` in the Euler factors. -/
  exponents : List ℤ
  /-- The element `Θ_Q` of the group ring of `Cl_Q` attached to a finite set `Q` of places. -/
  element (Q : Finset (FinPlace E)) : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)
  /-- The trivial character does not vanish at the element for the empty set. -/
  one_element_empty_ne_zero : groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (element ∅) ≠ 0
  /-- The norm relation: for a character `ψ` for `Q`, adding a prime `P` to `Q` multiplies the
  value of `ψ` by the factors `1 - (ϑ ψ)(φ) ^ (±1) (N P) ^ (-e)`, where `φ` is any Frobenius
  element at `P`. As both signs occur, arithmetic and geometric Frobenius elements give the same
  product. -/
  element_insert (Q : Finset (FinPlace E)) (P : FinPlace E) (hP : P ∉ Q)
    (hQ : IsAuxiliary S₀ (insert P Q)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (hψ : IsFromU1 (placesDividing E ℓ) Q ψ) (A : ClosurePlace) (hA : IsPlaceOver A P)
    (φ : Gal(Ω/E)) (hφ : IsFrob A P.q φ) :
    groupRingEval ψ (element (insert P Q)) =
      groupRingEval ψ (element Q) * eulerFactor exponents ((twistChar φ : PadicAlgCl ℓ) * ψ φ) P.q

namespace StickelbergerSystem

variable {ℓ} {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (Y : StickelbergerSystem ℓ S₀ g₀)

/-- For a Stickelberger system `Y`, the number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)`. Here `v` is
the `ℓ`-adic valuation `ellVal`, `ϑ = Y.twistChar`, `g₀` is the Galois element at which the system
has `ϑ(g₀) ≠ 1`, `e` runs over the list `Y.exponents`, and `1(Θ_∅)` is the value of the trivial
character at the group-ring element `Θ_∅ = Y.element ∅`. -/
def β : ℝ≥0∞ :=
  ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element ∅)) +
    Y.exponents.length * (2 * ellVal (Y.twistChar g₀ - 1 : PadicAlgCl ℓ))

/-- The values of the character `Y.twistChar` (written `ϑ`), read in `PadicAlgCl ℓ`, have norm one,
as `ϑ` is continuous on a compact group. -/
lemma norm_twistChar (g : Gal(Ω/E)) : ‖(Y.twistChar g : PadicAlgCl ℓ)‖ = 1 :=
  norm_eq_one_of_continuous Y.continuous_twistChar g

/-- Let `Y` be a Stickelberger system, so `Θ_Q = Y.element Q` is an element of the group ring over
`ℤ̄_ℓ` of the group `Cl_Q` of norm-one idele classes. The value of the trivial character at `Θ_Q`
has norm at most one, as it is the image of an element of `ℤ̄_ℓ`. -/
lemma norm_groupRingEval_one_element_le_one (Q : Finset (FinPlace E)) :
    ‖groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element Q)‖ ≤ 1 := by
  have h_coe : ((groupRingEval (fun _ ↦ 1) (Y.element Q) : intQpBar ℓ) : PadicAlgCl ℓ) =
      groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element Q) :=
    map_groupRingEval (Algebra.linearMap (intQpBar ℓ) (PadicAlgCl ℓ)) (fun _ ↦ 1) (Y.element Q)
  rw [← h_coe]
  exact norm_coe_le_one _

/-- For a Stickelberger system `Y` for `S₀` and `g₀`, the number
`β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)` is finite. Here `v` is the `ℓ`-adic valuation, infinite only
at `0`, `ϑ = Y.twistChar`, `e` runs over `Y.exponents`, and `1(Θ_∅)` is the value of the trivial
character at the group-ring element `Y.element ∅`; by the axioms of the system this value is not
`0` and `ϑ(g₀) ≠ 1`. -/
lemma β_ne_top : Y.β ≠ ⊤ := by
  have h_ϑ : (Y.twistChar g₀ - 1 : PadicAlgCl ℓ) ≠ 0 :=
    sub_ne_zero.2 (Units.val_eq_one.not.2 Y.twistChar_apply_ne_one)
  simp [β, ENNReal.mul_eq_top, ellVal_eq_top_iff, Y.one_element_empty_ne_zero, h_ϑ]

open scoped Classical in
/-- The norm relation for several primes. Let `E` be a CM field with absolute Galois group
`Gal(Ω/E)`, and `Y` a Stickelberger system for a finite set `S₀` of places and `g₀ ∈ Gal(Ω/E)`: a
character `ϑ = Y.twistChar` unramified outside `S₀` with `ϑ g₀ ≠ 1`, a list `Y.exponents` of
integers, and group-ring elements `Θ_Q = Y.element Q` with a norm relation. Let `Q` and `I` be
disjoint with `Q ∪ I` auxiliary for `S₀`, let the Galois character `ψ` come from an idele class
character of modulus `Q` trivial above `ℓ` (`IsFromU1`), and for `v` in `I`, of norm `v.q`, let
`φ v` be a Frobenius element at a place (valuation subring) `A v : ClosurePlace` of `Ω` over `v`.
Then the value of `ψ` at `Θ_{Q ∪ I}` is its value at `Θ_Q` times the factors
`1 - (ϑ ψ)(φ v) ^ (±1) (v.q) ^ (-e)` for `v` in `I`, `e` in the list and both signs. -/
lemma groupRingEval_element_union (Y : StickelbergerSystem ℓ S₀ g₀)
    {Q I : Finset (FinPlace E)} (h_disj : Disjoint Q I) (h_aux : IsAuxiliary S₀ (Q ∪ I))
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsFromU1 (placesDividing E ℓ) Q ψ)
    {A : FinPlace E → ClosurePlace} (hA : ∀ v ∈ I, IsPlaceOver (A v) v)
    {φ : FinPlace E → Gal(Ω/E)} (hφ : ∀ v ∈ I, IsFrob (A v) v.q (φ v)) :
    groupRingEval ψ (Y.element (Q ∪ I)) = groupRingEval ψ (Y.element Q) *
      ∏ v ∈ I, eulerFactor Y.exponents ((Y.twistChar (φ v) : PadicAlgCl ℓ) * ψ (φ v)) v.q := by
  induction I using Finset.induction_on with
  | empty => rw [union_empty, prod_empty, mul_one]
  | insert v I hv ih =>
    obtain ⟨hvQ, h_disj'⟩ := disjoint_insert_right.1 h_disj
    obtain ⟨hAv, hA⟩ := (forall_mem_insert ..).1 hA
    obtain ⟨hφv, hφ⟩ := (forall_mem_insert ..).1 hφ
    rw [union_insert] at h_aux ⊢
    have h_insert : groupRingEval ψ (Y.element (insert v (Q ∪ I))) =
        groupRingEval ψ (Y.element (Q ∪ I)) *
          eulerFactor Y.exponents ((Y.twistChar (φ v) : PadicAlgCl ℓ) * ψ (φ v)) v.q :=
      Y.element_insert (Q ∪ I) v (notMem_union.2 ⟨hvQ, hv⟩) h_aux ψ
        (hψ.mono (coe_subset.2 subset_union_left)) (A v) hAv (φ v) hφv
    rw [h_insert, prod_insert hv, ih h_disj' (h_aux.mono (subset_insert _ _)) hA hφ]
    ring

end StickelbergerSystem

end Selmer

end New

end

end GrhPort0

-- New.Congruences.Selmer.StickelbergerLine
section GrhPort1

/-!
# Stickelberger systems on a line

Let `P = ψ_X(Θ_J)` be the value of the polynomial character `ψ_X = ∏_j (1 + X_j) ^ h_j` at the
element `Θ_J` of a Stickelberger system, where `J` is a set of tied auxiliary primes, the first
prime `P₀` included. On the line on which all variables but the one of `P₀` vanish, `P` is a
polynomial `P(X, 0)` in one variable. Up to a power of `1 + X` it is congruent to `R₀ R₁` modulo
`(1 + X) ^ ℓ ^ N - 1`. Here `R₀` comes from the element for `{P₀}` and has `v(R₀(0)) ≤ β` if
`ϑ(φ_{P₀})` is close enough to `ϑ(g₀)` and `N` is large, and `R₁` comes from the Euler factors at
the other primes and has small Gauss valuation. If `ρ ≤ 1` and `v_ρ(R₀ R₁) < N ρ`, the congruence
bounds the valuation of `P` at a point where `R₀ R₁` attains its Gauss valuation.

* `New.Selmer.StickelbergerSystem.exists_congruence_lineChar_element`: the congruence.
* `New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le`: an upper bound for the
  valuation of `P` at some point whose coordinates have valuation at least `ρ`.

Notions from other files:
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of class groups `Cl_Q` with a
  norm relation, a character `ϑ`, a list of integers `e`, and the number `β`.
* `New.Selmer.IsTiedPrimes`: an auxiliary set `J` of primes with places, Frobenius elements `φ`,
  tame generators `γ`, characters `h` to `ℤ / ℓ ^ N` and slopes, and a first prime `P₀ ∈ J`; for
  primes `v, w ≠ P₀` of `J` one has `h_{P₀}(φ_v) = 1` and `h_w(φ_v) = 0`.
* `New.Selmer.groupRingEval`: the value of a function on `Gal(Ω/E)`, read on `Cl_Q` and extended
  linearly, at an element of the group ring of `Cl_Q`.
* `New.ellVal`: the valuation `v` of `ℚ̄_ℓ` with `v(ℓ) = 1`, cut off at `0` from below;
  `New.intQpBar` is its valuation ring.
* `New.Selmer.gaussVal`: the Gauss valuation `v_ρ(g) = min_i (v(y_i) + ρ i)` of `g = ∑ y_i Y ^ i`.
-/

noncomputable section

namespace New.Selmer

open Finset Filter Polynomial

open scoped NNReal ENNReal NNRat

/-- Let `E` be a CM number field embedded in the algebraic closure `Ω` of `ℚ`, let `ζ_j` be `q`-th
roots of unity in `R`, and `h_j` characters of `Gal(Ω/E)` to `ℤ / q`. If each `h_j` with `ζ_j ≠ 1`
comes from the norm-one torus with modulus `I` and is trivial at `S`, then so does the character
`g ↦ ∏ ζ_j ^ h_j(g)` (`pointChar`). -/
lemma isFromU1_pointChar {E σ R : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing R] [Fintype σ] {q : ℕ} [NeZero q] {S I : Set (FinPlace E)}
    {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ζ : σ → R} (hζ : ∀ j : σ, ζ j ^ q = 1)
    (h_fromU1 : ∀ j : σ, ζ j ≠ 1 → IsFromU1 S I (h j)) : IsFromU1 S I (pointChar h ζ hζ) := by
  let factor (j : σ) : Gal(Ω/E) →* R := (AddChar.zmodChar q (hζ j)).toMonoidHom.comp (h j)
  have h_prod : pointChar h ζ hζ = ∏ j : σ, factor j :=
    MonoidHom.ext fun g ↦ by simp [factor, AddChar.zmodChar_apply]
  rw [h_prod]
  refine prod_induction factor _ (fun _ _ ↦ IsFromU1.mul) IsFromU1.one fun j _ ↦ ?_
  by_cases hj : ζ j = 1
  · rw [show factor j = 1 from MonoidHom.ext fun g ↦ by simp [factor, AddChar.zmodChar_apply, hj]]
    exact IsFromU1.one
  · exact (h_fromU1 j hj).map _

/-- Let `E` be a CM number field embedded in the algebraic closure `Ω` of `ℚ`, let `h_j` be
characters of `Gal(Ω/E)` to `ℤ / q`, and `ζ_j` `q`-th roots of unity in the valuation ring of
`ℚ̄_ℓ`. Let `a` be in the group ring over that valuation ring of `Cl_Q = U1ClassGroup Q`, the finite
ideles `u` with `u ū = 1` modulo those in `Eˣ` and the units that are `≡ 1` at the primes in `Q`.
Then the value of `ψ_X = ∏ (1 + X_j) ^ h_j` (`universalChar`) on `a`, at the point `(ζ_j - 1)_j`, is
the value of the character `∏ ζ_j ^ h_j` (`pointChar`) on `a`. -/
lemma coe_eval_groupRingEval_universalChar {ℓ : ℕ} [ThePrime ℓ] {E σ : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [Fintype σ] {q : ℕ} [NeZero q]
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) {ζ : σ → intQpBar ℓ}
    (hζ : ∀ j : σ, (ζ j : PadicAlgCl ℓ) ^ q = 1) {Q : Finset (FinPlace E)}
    (a : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)) :
    ((MvPolynomial.eval (fun j : σ ↦ ζ j - 1) (groupRingEval (universalChar h) a) : intQpBar ℓ) :
        PadicAlgCl ℓ) =
      groupRingEval (pointChar h (fun j : σ ↦ (ζ j : PadicAlgCl ℓ)) hζ) a := by
  let L : MvPolynomial σ (intQpBar ℓ) →ₐ[intQpBar ℓ] PadicAlgCl ℓ :=
    MvPolynomial.aeval fun j ↦ (ζ j : PadicAlgCl ℓ) - 1
  have hL (P : MvPolynomial σ (intQpBar ℓ)) :
      (MvPolynomial.eval (fun j ↦ ζ j - 1) P : intQpBar ℓ) = L P :=
    (MvPolynomial.aeval_algebraMap_apply (PadicAlgCl ℓ) (fun j ↦ ζ j - 1) P).symm
  have h_char : (fun g ↦ L (universalChar h g)) = pointChar h (fun j ↦ (ζ j : PadicAlgCl ℓ)) hζ :=
    funext (aeval_sub_one_universalChar h hζ)
  rw [hL, ← h_char]
  exact map_groupRingEval L.toLinearMap (universalChar h) a

section Valuation

variable {ℓ : ℕ} [ThePrime ℓ] {a b c : PadicAlgCl ℓ} {M : ℝ≥0∞}

/-- The ultrametric inequality for the valuation `v = ellVal` of `ℚ̄_ℓ`. -/
lemma le_ellVal_add (ha : M ≤ ellVal a) (hb : M ≤ ellVal b) : M ≤ ellVal (a + b) := by
  obtain h | h := le_max_iff.1 (IsUltrametricDist.norm_add_le_max a b)
  · exact ha.trans (ellVal_le_ellVal h)
  · exact hb.trans (ellVal_le_ellVal h)

lemma ellVal_eq_of_lt_ellVal_sub (h_lt : ellVal b < ellVal (a - b)) : ellVal a = ellVal b := by
  have h_norm : ‖a - b‖ < ‖b‖ := lt_of_not_ge fun h_le ↦ h_lt.not_ge (ellVal_le_ellVal h_le)
  refine ellVal_congr_norm ?_
  simpa [max_eq_right h_norm.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_norm.ne

/-- For units `a` and `b`, the differences `a⁻¹ - b⁻¹` and `a - b` have the same valuation. -/
lemma ellVal_inv_sub_inv (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ellVal (a⁻¹ - b⁻¹) = ellVal (a - b) := by
  refine ellVal_congr_norm ?_
  rw [inv_sub_inv (norm_ne_zero_iff.1 (by simp [ha])) (norm_ne_zero_iff.1 (by simp [hb])),
    norm_div, norm_mul, ha, hb, mul_one, div_one, norm_sub_rev]

/-- For a unit `a`, the valuation of `a ^ k - 1` is at least that of `a - 1`, for every integer
`k`. -/
lemma ellVal_sub_one_le_ellVal_zpow_sub_one (ha : ‖a‖ = 1) (k : ℤ) :
    ellVal (a - 1) ≤ ellVal (a ^ k - 1) := by
  have h_nat (n : ℕ) : ellVal (a - 1) ≤ ellVal (a ^ n - 1) := by
    simpa using dvd_iff_ellVal_le.1 (sub_one_dvd_pow_sub_one (⟨a, ha.le⟩ : intQpBar ℓ) n)
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, k = n ∨ k = -n := k.eq_nat_or_neg
  · simpa using h_nat n
  · calc ellVal (a - 1) ≤ ellVal (a ^ n - 1) := h_nat n
      _ = ellVal (a ^ (-n : ℤ) - 1) := by
        simpa using (ellVal_inv_sub_inv (a := a ^ n) (by simp [ha]) norm_one).symm

/-- If `‖a‖ = 1`, and `a ≡ b` and `c ≡ 1` up to valuation `M > v(b - 1)`, where `v = ellVal`, then
`v(1 - a * c) = v(b - 1)`. -/
lemma ellVal_one_sub_mul_eq (ha : ‖a‖ = 1) (hab : M ≤ ellVal (a - b)) (hc : M ≤ ellVal (c - 1))
    (hb : ellVal (b - 1) < M) : ellVal (1 - a * c) = ellVal (b - 1) := by
  have h_congr : M ≤ ellVal (a * c - 1 - (b - 1)) := by
    rw [show a * c - 1 - (b - 1) = a * (c - 1) + (a - b) by ring]
    exact le_ellVal_add (hc.trans_eq (ellVal_congr_norm (by simp [ha]))) hab
  rw [ellVal_congr_norm (norm_sub_rev 1 (a * c)), ellVal_eq_of_lt_ellVal_sub (hb.trans_le h_congr)]

/-- Let `a`, `b` and `q` be `ℓ`-adic units with `a ≡ b` and `q ≡ 1` up to valuation
`M > v(b - 1)`. Then `(1 - a q ^ k) (1 - a⁻¹ q ^ k)` has valuation at most `2 v(b - 1)`, since each
factor has the valuation of `b - 1`. -/
lemma ellVal_one_sub_mul_one_sub_inv_le {q : PadicAlgCl ℓ} (k : ℤ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hq_norm : ‖q‖ = 1) (hab : M ≤ ellVal (a - b)) (hq : M ≤ ellVal (q - 1))
    (hM : ellVal (b - 1) < M) :
    ellVal ((1 - a * q ^ k) * (1 - a⁻¹ * q ^ k)) ≤ 2 * ellVal (b - 1) := by
  have hq_zpow : M ≤ ellVal (q ^ k - 1) :=
    hq.trans (ellVal_sub_one_le_ellVal_zpow_sub_one hq_norm k)
  have hab_inv : M ≤ ellVal (a⁻¹ - b⁻¹) := hab.trans (ellVal_inv_sub_inv ha hb).ge
  have hb_inv : ellVal (b⁻¹ - 1) = ellVal (b - 1) := by
    rw [← ellVal_inv_sub_inv hb norm_one, inv_one]
  calc ellVal ((1 - a * q ^ k) * (1 - a⁻¹ * q ^ k))
      ≤ ellVal (1 - a * q ^ k) + ellVal (1 - a⁻¹ * q ^ k) := ellVal_mul_le
    _ = ellVal (b - 1) + ellVal (b⁻¹ - 1) := by
        rw [ellVal_one_sub_mul_eq ha hab hq_zpow hM,
          ellVal_one_sub_mul_eq (by simp [ha]) hab_inv hq_zpow (hb_inv.trans_lt hM)]
    _ = 2 * ellVal (b - 1) := by rw [hb_inv, two_mul]

/-- Let `a`, `b` and `q` be `ℓ`-adic units with `a ≡ b` and `q ≡ 1` up to valuation `M`, and let
`M > 2 r v(b - 1)`, where `r` is the length of the list `exps`. Then the product
`eulerFactor exps a q` of the factors `1 - a ^ (±1) q ^ (-e)`, `e ∈ exps`, has valuation at most
`2 r v(b - 1)`. -/
lemma ellVal_eulerFactor_le {q : ℕ} (exps : List ℤ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hq_norm : ‖(q : PadicAlgCl ℓ)‖ = 1) (hab : M ≤ ellVal (a - b))
    (hq : M ≤ ellVal (q - 1 : PadicAlgCl ℓ)) (hM : exps.length * (2 * ellVal (b - 1)) < M) :
    ellVal (eulerFactor exps a q) ≤ exps.length * (2 * ellVal (b - 1)) := by
  induction exps with
  | nil => simp [ellVal, eulerFactor_nil]
  | cons e exps ih =>
    rw [List.length_cons, Nat.cast_succ, add_one_mul] at hM ⊢
    have hb_lt : ellVal (b - 1) < M :=
      calc ellVal (b - 1) ≤ 2 * ellVal (b - 1) := le_self_add.trans_eq (two_mul _).symm
        _ < M := le_add_self.trans_lt hM
    have h_tail : ellVal (eulerFactor exps a q) ≤ exps.length * (2 * ellVal (b - 1)) :=
      ih (le_self_add.trans_lt hM)
    have h_head : ellVal ((1 - a * (q : PadicAlgCl ℓ) ^ (-e)) *
        (1 - a⁻¹ * (q : PadicAlgCl ℓ) ^ (-e))) ≤ 2 * ellVal (b - 1) :=
      ellVal_one_sub_mul_one_sub_inv_le (-e) ha hb hq_norm hab hq hb_lt
    rw [eulerFactor_cons, add_comm]
    exact ellVal_mul_le.trans (add_le_add h_head h_tail)

end Valuation

section Congruence

variable {ℓ : ℕ} [ThePrime ℓ]

/-- Let `α` and `c` be `ℓ`-adic units. There is an integral polynomial `R` whose Gauss valuation of
radius `ρ` is at most `2 ρ`, with `R(ζ - 1) = ζ (1 - α ζ c) (1 - (α ζ)⁻¹ c)` for all integral
`ζ ≠ 0`. It is the product of `1 - α c (1 + X)` and `1 + X - α⁻¹ c`. -/
lemma exists_polynomial_one_sub_mul_one_sub_inv (ρ : ℚ≥0) {α c : PadicAlgCl ℓ} (hα : ‖α‖ = 1)
    (hc : ‖c‖ = 1) :
    ∃ R : (intQpBar ℓ)[X], gaussVal ρ R ≤ 2 * (ρ : ℝ≥0) ∧
      ∀ ζ : intQpBar ℓ, ζ ≠ 0 → ((R.eval (ζ - 1) : intQpBar ℓ) : PadicAlgCl ℓ) =
        ζ * ((1 - α * ζ * c) * (1 - (α * ζ)⁻¹ * c)) := by
  let a : intQpBar ℓ := ⟨α * c, by simp [hα, hc, ← NNReal.coe_le_coe]⟩
  let b : intQpBar ℓ := ⟨α⁻¹ * c, by simp [hα, hc, ← NNReal.coe_le_coe]⟩
  have ha_unit : IsUnit a := ellVal_eq_zero_iff_isUnit.1 (by simp [a, ellVal, hα, hc])
  have h_linear (g : (intQpBar ℓ)[X]) (hg : IsUnit (g.coeff 1)) : gaussVal ρ g ≤ (ρ : ℝ≥0) := by
    simpa using gaussVal_le_of_isUnit_coeff (ρ := ρ) hg
  refine ⟨(1 - C a * (1 + X)) * (1 + X - C b), ?_, fun ζ hζ ↦ ?_⟩
  · rw [gaussVal_mul, two_mul]
    exact add_le_add (h_linear _ (by simpa [coeff_one] using ha_unit))
      (h_linear _ (by simp [coeff_one]))
  · have hζ_ne : (ζ : PadicAlgCl ℓ) ≠ 0 := by simpa using hζ
    calc ((((1 - C a * (1 + X)) * (1 + X - C b)).eval (ζ - 1) : intQpBar ℓ) : PadicAlgCl ℓ)
        = (1 - α * c * ζ) * (ζ - α⁻¹ * c) := by simp [a, b]
      _ = ζ * ((1 - α * ζ * c) * (1 - (α * ζ)⁻¹ * c)) := by field_simp

/-- Let `α` and `q` be `ℓ`-adic units and `r` the length of the list `exps`. There is an integral
polynomial `R` whose Gauss valuation of radius `ρ` is at most `2 r ρ`, with `R(ζ - 1) = ζ ^ r ∏_e
∏_± (1 - (α ζ) ^ (±1) q ^ (-e))` for all integral `ζ ≠ 0`. The double product, over `e ∈ exps`, is
`eulerFactor exps (α ζ) q`. -/
lemma exists_polynomial_eulerFactor (ρ : ℚ≥0) (exps : List ℤ) {α : PadicAlgCl ℓ} (hα : ‖α‖ = 1)
    {q : ℕ} (hq : ‖(q : PadicAlgCl ℓ)‖ = 1) :
    ∃ R : (intQpBar ℓ)[X], gaussVal ρ R ≤ exps.length * (2 * (ρ : ℝ≥0)) ∧
      ∀ ζ : intQpBar ℓ, ζ ≠ 0 → ((R.eval (ζ - 1) : intQpBar ℓ) : PadicAlgCl ℓ) =
        (ζ : PadicAlgCl ℓ) ^ exps.length * eulerFactor exps (α * (ζ : PadicAlgCl ℓ)) q := by
  induction exps with
  | nil =>
    refine ⟨1, ?_, fun ζ _ ↦ by simp [eulerFactor_nil]⟩
    simpa using gaussVal_le_of_isUnit_coeff (ρ := ρ) (g := (1 : (intQpBar ℓ)[X])) (d := 0) (by simp)
  | cons e exps ih =>
    obtain ⟨R, hR_le, hR_eval⟩ := ih
    obtain ⟨S, hS_le, hS_eval⟩ :=
      exists_polynomial_one_sub_mul_one_sub_inv ρ hα (c := (q : PadicAlgCl ℓ) ^ (-e)) (by simp [hq])
    refine ⟨R * S, ?_, fun ζ hζ ↦ ?_⟩
    · rw [gaussVal_mul, List.length_cons, Nat.cast_succ, add_one_mul]
      exact add_le_add hR_le hS_le
    · rw [eval_mul, MulMemClass.coe_mul, hR_eval ζ hζ, hS_eval ζ hζ, eulerFactor_cons,
        List.length_cons]
      ring

/-- A polynomial that vanishes at all `ζ - 1` with `ζ ^ q = 1` is divisible by `(1 + X) ^ q - 1`,
since these are the `q` distinct roots of this monic polynomial. -/
lemma one_add_X_pow_sub_one_dvd {q : ℕ} [NeZero q] {D : (intQpBar ℓ)[X]}
    (hD : ∀ ζ : intQpBar ℓ, ζ ^ q = 1 → D.eval (ζ - 1) = 0) : (1 + X) ^ q - 1 ∣ D := by
  obtain ⟨η, hη⟩ : ∃ η : PadicAlgCl ℓ, IsPrimitiveRoot η q := HasEnoughRootsOfUnity.prim
  let ζ : intQpBar ℓ := ⟨η, (hη.isOfFinOrder (NeZero.ne q)).norm_eq_one.le⟩
  have hζ : IsPrimitiveRoot ζ q := IsPrimitiveRoot.coe_submonoidClass_iff.1 hη
  have h_monic : IsMonicOfDegree ((1 + X) ^ q - 1 : (intQpBar ℓ)[X]) q := by
    simpa [add_comm] using ((isMonicOfDegree_X_add_one (1 : intQpBar ℓ)).pow q).sub
      (natDegree_one.trans_lt (by simpa using NeZero.pos q))
  have h_inj : Set.InjOn (fun i : ℕ ↦ ζ ^ i - 1) (range q) :=
    fun i hi j hj h_eq ↦ hζ.injOn_pow hi hj (sub_left_injective h_eq)
  have h_degree : (D %ₘ ((1 + X) ^ q - 1)).degree < #(range q) :=
    (degree_modByMonic_lt D h_monic.monic).trans_eq <| by
      simp [degree_eq_natDegree h_monic.monic.ne_zero, h_monic.natDegree_eq]
  have h_eval (i : ℕ) : (D %ₘ ((1 + X) ^ q - 1)).eval (ζ ^ i - 1) = 0 := by
    have h_root : (ζ ^ i) ^ q = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    simp [modByMonic_eq_sub_mul_div, hD _ h_root, h_root]
  rw [← modByMonic_eq_zero_iff_dvd h_monic.monic]
  exact eq_zero_of_degree_lt_of_eval_index_eq_zero (range q) h_inj h_degree fun i _ ↦ h_eval i

/-- If `v(y) ≥ ρ` for the valuation `v = ellVal`, with `ρ ≤ 1`, then `(1 + y) ^ ℓ ^ N - 1` has
valuation at least `N * ρ`. -/
lemma le_ellVal_one_add_pow_sub_one {ρ : ℚ≥0} (hρ : ρ ≤ 1) {y : intQpBar ℓ}
    (hy : (ρ : ℝ≥0) ≤ ellVal (y : PadicAlgCl ℓ)) (N : ℕ) :
    (N : ℝ≥0∞) * (ρ : ℝ≥0) ≤ ellVal ((1 + y) ^ ℓ ^ N - 1 : intQpBar ℓ).val :=
  calc (N : ℝ≥0∞) * (ρ : ℝ≥0) ≤ ellVal (∑ i ∈ range (ℓ ^ N), (1 + y) ^ i).val :=
      le_ellVal_geom_sum hρ (by rwa [add_sub_cancel_left]) N
    _ ≤ ellVal ((1 + y) ^ ℓ ^ N - 1).val :=
      dvd_iff_ellVal_le.1 (Dvd.intro _ (geom_sum_mul (1 + y) (ℓ ^ N)))

/-- Let `(1 + X) ^ j P ≡ R` modulo `(1 + X) ^ ℓ ^ N - 1`, where the Gauss valuation `v_ρ(R)` is less
than `N ρ` and `ρ ≤ 1`. Then `v(P(y)) ≤ v_ρ(R)` at some point `y` with `v(y) ≥ ρ`. -/
lemma exists_ellVal_eval_le_gaussVal {ρ : ℚ≥0} (hρ : ρ ≤ 1) {N j : ℕ} {P R : (intQpBar ℓ)[X]}
    (h_congr : (1 + X) ^ ℓ ^ N - 1 ∣ (1 + X) ^ j * P - R) (hR : gaussVal ρ R < N * (ρ : ℝ≥0)) :
    ∃ y : intQpBar ℓ, (ρ : ℝ≥0) ≤ ellVal (y : PadicAlgCl ℓ) ∧
      ellVal (P.eval y).val ≤ gaussVal ρ R := by
  obtain ⟨y, hy, h_generic⟩ : ∃ y : intQpBar ℓ, (ρ : ℝ≥0) ≤ ellVal (y : PadicAlgCl ℓ) ∧
      ellVal (R.eval y).val = gaussVal ρ R := by
    simpa only [forall_const] using exists_forall_ellVal_eval_eq_gaussVal ρ fun _ : Unit ↦ R
  have h_dvd : (1 + y) ^ ℓ ^ N - 1 ∣ (1 + y) ^ j * P.eval y - R.eval y := by
    simpa using eval_dvd (x := y) h_congr
  have h_lt : ellVal (R.eval y).val < ellVal ((1 + y) ^ j * P.eval y - R.eval y).val :=
    calc ellVal (R.eval y).val = gaussVal ρ R := h_generic
      _ < N * (ρ : ℝ≥0) := hR
      _ ≤ ellVal ((1 + y) ^ ℓ ^ N - 1).val := le_ellVal_one_add_pow_sub_one hρ hy N
      _ ≤ ellVal ((1 + y) ^ j * P.eval y - R.eval y).val := dvd_iff_ellVal_le.1 h_dvd
  refine ⟨y, hy, ?_⟩
  calc ellVal (P.eval y).val
      ≤ ellVal ((1 + y) ^ j * P.eval y).val := dvd_iff_ellVal_le.1 (dvd_mul_left _ _)
    _ = ellVal (R.eval y).val := ellVal_eq_of_lt_ellVal_sub (by rwa [← AddSubgroupClass.coe_sub])
    _ = gaussVal ρ R := h_generic

end Congruence

section Line

variable {ℓ : ℕ} [ThePrime ℓ] {E σ : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] {q : ℕ} {Q : Finset (FinPlace E)}

/-- The polynomial `(1 + X) ^ (h g)`, with the exponent `h g ∈ ℤ / q` read as a natural number. It
is the restriction of `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)` to the line on which all variables but the
one belonging to `h` vanish. -/
def lineChar (h : Gal(Ω/E) →* Multiplicative (ZMod q)) (g : Gal(Ω/E)) : (intQpBar ℓ)[X] :=
  (1 + X) ^ (h g).toAdd.val

/-- Let the `h_i` be characters `Gal(Ω/E) → ℤ / q`, let `Q` be a finite set of primes of `E`, and
let `a` be an element of the group ring of `Cl_Q = U1ClassGroup Q`, the finite ideles `u` with
`u ū = 1` modulo those in `Eˣ` and the units that are `≡ 1` at the primes of `Q`. The value of
`ψ_X = ∏ (1 + X_i) ^ h_i` (`universalChar`) on `a`, at the point with `j`-th coordinate `y` and all
others `0`, is the value of `(1 + X) ^ h_j` (`lineChar`) on `a` at `X = y`. -/
lemma eval_single_groupRingEval_universalChar [Fintype σ] [DecidableEq σ]
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (j : σ) (y : intQpBar ℓ)
    (a : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)) :
    MvPolynomial.eval (Pi.single j y) (groupRingEval (universalChar h) a) =
      (groupRingEval (lineChar (h j)) a : (intQpBar ℓ)[X]).eval y := by
  have h_line (g : Gal(Ω/E)) :
      MvPolynomial.eval (Pi.single j y) (universalChar h g) = (lineChar (h j) g).eval y := by
    rw [eval_universalChar, prod_eq_single_of_mem j (mem_univ j) fun i _ hi ↦ by simp [hi]]
    simp [lineChar]
  calc MvPolynomial.eval (Pi.single j y) (groupRingEval (universalChar h) a)
      = groupRingEval (fun g ↦ MvPolynomial.eval (Pi.single j y) (universalChar h g)) a :=
        map_groupRingEval (MvPolynomial.aeval (Pi.single j y)).toLinearMap (universalChar h) a
    _ = groupRingEval (fun g ↦ (lineChar (h j) g).eval y) a := by rw [funext h_line]
    _ = (groupRingEval (lineChar (h j)) a : (intQpBar ℓ)[X]).eval y :=
        (map_groupRingEval (leval y) (lineChar (h j)) a).symm

/-- For a function `f` on `Gal(Ω/E)` with polynomial values, extended linearly to the group ring of
`Cl_Q = U1ClassGroup Q` (`groupRingEval`), evaluation of the polynomials at a point `y` commutes
with this extension. -/
lemma coe_eval_groupRingEval (f : Gal(Ω/E) → (intQpBar ℓ)[X]) (y : intQpBar ℓ)
    (a : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)) :
    (((groupRingEval f a).eval y : intQpBar ℓ) : PadicAlgCl ℓ) =
      groupRingEval (fun g : Gal(Ω/E) ↦ (((f g).eval y : intQpBar ℓ) : PadicAlgCl ℓ)) a :=
  map_groupRingEval (Algebra.linearMap (intQpBar ℓ) (PadicAlgCl ℓ) ∘ₗ leval y) f a

/-- At `X = ζ - 1` with `ζ ^ q = 1`, the value of `(1 + X) ^ h` (`lineChar`) on an element `a` of
the group ring of `Cl_Q` is the value of the character `ζ ^ h` on `a`. -/
lemma coe_eval_groupRingEval_lineChar [NeZero q] (h : Gal(Ω/E) →* Multiplicative (ZMod q))
    {ζ : intQpBar ℓ} (hζ : (ζ : PadicAlgCl ℓ) ^ q = 1)
    (a : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)) :
    (((groupRingEval (lineChar h) a : (intQpBar ℓ)[X]).eval (ζ - 1) : intQpBar ℓ) : PadicAlgCl ℓ) =
      groupRingEval ((AddChar.zmodChar q hζ).toMonoidHom.comp h) a := by
  rw [coe_eval_groupRingEval]
  exact congrArg (groupRingEval · a) (funext fun g ↦ by simp [lineChar, AddChar.zmodChar_apply])

/-- At `X = 0`, the value of `(1 + X) ^ h` (`lineChar`) on an element `a` of the group ring of
`Cl_Q` is the value of the trivial character on `a`. -/
lemma coe_eval_zero_groupRingEval_lineChar (h : Gal(Ω/E) →* Multiplicative (ZMod q))
    (a : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)) :
    (((groupRingEval (lineChar h) a : (intQpBar ℓ)[X]).eval 0 : intQpBar ℓ) : PadicAlgCl ℓ) =
      groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) a := by
  rw [coe_eval_groupRingEval]
  exact congrArg (groupRingEval · a) (funext fun g ↦ by simp [lineChar])

end Line

/-- A natural number `q ≡ 1` modulo a positive power of `ℓ` is an `ℓ`-adic unit. -/
lemma norm_natCast_eq_one_of_modEq {ℓ : ℕ} [ThePrime ℓ] {q N : ℕ} (hN : N ≠ 0)
    (hq : q ≡ 1 [MOD ℓ ^ N]) : ‖(q : PadicAlgCl ℓ)‖ = 1 :=
  have h_coprime : q.Coprime ℓ :=
    Nat.coprime_of_mul_modEq_one 1 <| by simpa using hq.of_dvd (dvd_pow_self ℓ hN)
  h_coprime.symm.norm_natCast_eq_one _

/-- If `q ≡ 1` modulo `ℓ ^ N`, then `q - 1` has valuation (`ellVal`) at least `N`. -/
lemma le_ellVal_natCast_sub_one {ℓ : ℕ} [ThePrime ℓ] {q N : ℕ} (hq : q ≡ 1 [MOD ℓ ^ N]) :
    (N : ℝ≥0∞) ≤ ellVal (q - 1 : PadicAlgCl ℓ) := by
  simpa using dvd_iff_ellVal_le.1 ((Int.castRingHom (intQpBar ℓ)).map_dvd hq.symm.dvd)

namespace StickelbergerSystem

variable {ℓ : ℕ} [ThePrime ℓ] {E ι O : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (Y : StickelbergerSystem ℓ S₀ g₀)

/-- Near `g₀` the values of the continuous character `ϑ = Y.twistChar` of the Stickelberger system
`Y` are congruent to `ϑ(g₀)` modulo `ℓ ^ M`. -/
lemma eventually_le_ellVal_sub (M : ℕ) :
    ∀ᶠ g : Gal(Ω/E) in nhds g₀, (M : ℝ≥0∞) ≤ ellVal
      (Y.twistChar g - Y.twistChar g₀ : PadicAlgCl ℓ) := by
  have h_pos : 0 < ‖(ℓ : PadicAlgCl ℓ) ^ M‖ := norm_pos_iff.2 (pow_ne_zero M (NeZero.ne _))
  filter_upwards [(Units.continuous_val.comp Y.continuous_twistChar).continuousAt.eventually
    (Metric.closedBall_mem_nhds _ h_pos)] with g hg using
    by simpa using ellVal_le_ellVal (mem_closedBall_iff_norm.1 hg)

variable {U : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ} {P₀ : FinPlace E}
  {J : Finset (FinPlace E)} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
/-- The norm relation of a Stickelberger system along tied primes. If `ζ ^ ℓ ^ N = 1`, the value of
the character `ζ ^ h_{P₀}` at `Θ_J` is its value at `Θ_{P₀}` times the product, over `v ≠ P₀` in `J`
and all `e`, of `(1 - a q ^ (-e)) (1 - a⁻¹ q ^ (-e))` (`eulerFactor`), where `a = ϑ(φ_v) ζ` and `q`
is the norm of `v`. -/
lemma groupRingEval_element_eq_mul_prod_eulerFactor (h_tied : IsTiedPrimes ℓ S₀ U W N P₀ J x)
    {ζ : PadicAlgCl ℓ} (hζ : ζ ^ ℓ ^ N = 1) :
    groupRingEval ((AddChar.zmodChar (ℓ ^ N) hζ).toMonoidHom.comp (x P₀).1.character)
        (Y.element J) =
      groupRingEval ((AddChar.zmodChar (ℓ ^ N) hζ).toMonoidHom.comp (x P₀).1.character)
          (Y.element {P₀}) *
        ∏ v ∈ J.erase P₀,
          eulerFactor Y.exponents ((Y.twistChar (x v).1.frob : PadicAlgCl ℓ) * ζ) v.q := by
  set ψ : Gal(Ω/E) →* PadicAlgCl ℓ :=
    (AddChar.zmodChar (ℓ ^ N) hζ).toMonoidHom.comp (x P₀).1.character with hψ_def
  have hψ : IsFromU1 (placesDividing E ℓ) ({P₀} : Finset (FinPlace E)) ψ := by
    simpa using (h_tied.isAuxPrimeDataAt P₀ h_tied.first_mem).toIsFromU1.map _
  have hψ_frob (v : FinPlace E) (hv : v ∈ J.erase P₀) : ψ (x v).1.frob = ζ := by
    simpa [hψ_def, h_tied.char_frob_eq_ite v (mem_of_mem_erase hv) (ne_of_mem_erase hv) P₀
      h_tied.first_mem] using AddChar.zmodChar_apply' hζ 1
  have h_union : {P₀} ∪ J.erase P₀ = J := by rw [← insert_eq, insert_erase h_tied.first_mem]
  calc groupRingEval ψ (Y.element J)
      = groupRingEval ψ (Y.element {P₀}) * ∏ v ∈ J.erase P₀,
          eulerFactor Y.exponents ((Y.twistChar (x v).1.frob : PadicAlgCl ℓ) * ψ (x v).1.frob)
            v.q := by
        conv_lhs => rw [← h_union]
        exact Y.groupRingEval_element_union (disjoint_singleton_left.2 (notMem_erase P₀ J))
          (h_tied.auxiliary.mono h_union.subset) hψ
          (fun v hv ↦ (h_tied.isAuxPrimeDataAt v (mem_of_mem_erase hv)).isPlaceOver)
          (fun v hv ↦ (h_tied.isAuxPrimeDataAt v (mem_of_mem_erase hv)).isFrob)
    _ = groupRingEval ψ (Y.element {P₀}) * ∏ v ∈ J.erase P₀,
          eulerFactor Y.exponents ((Y.twistChar (x v).1.frob : PadicAlgCl ℓ) * ζ) v.q :=
        congrArg _ (prod_congr rfl fun v hv ↦ by rw [hψ_frob v hv])

open scoped Classical in
/-- The congruence `(1 + X) ^ j₀ P(X, 0) ≡ R₀(X) R(X)` modulo `(1 + X) ^ ℓ ^ N - 1`, for `N ≠ 0`.
The polynomials `P(X, 0)` and `R₀(X)` are the values of `(1 + X) ^ h₀` (`lineChar`) at `Θ_J` and
`Θ_{P₀}`, where `h₀ = (x P₀).1.character`, and `j₀ = #(J \ {P₀}) * r` with `r` the length of
`Y.exponents`. The polynomial `R` collects the Euler factors at the primes other than `P₀`, and its
Gauss valuation of radius `ρ` is at most `2 j₀ ρ`. -/
lemma exists_congruence_lineChar_element (h_tied : IsTiedPrimes ℓ S₀ U W N P₀ J x) (hN : N ≠ 0)
    (ρ : ℚ≥0) :
    ∃ R : (intQpBar ℓ)[X],
      gaussVal ρ R ≤ #(J.erase P₀) * (Y.exponents.length * (2 * (ρ : ℝ≥0))) ∧
      (1 + X) ^ ℓ ^ N - 1 ∣
        (1 + X) ^ (Y.exponents.length * #(J.erase P₀)) *
            groupRingEval (lineChar (x P₀).1.character) (Y.element J) -
          groupRingEval (lineChar (x P₀).1.character) (Y.element {P₀}) * R := by
  -- `R` is the product of the polynomials for the Euler factors at the primes `v ≠ P₀`. The
  -- congruence is checked at the roots `ζ - 1` of the modulus, where it is the norm relation.
  let euler (v : FinPlace E) (ζ : intQpBar ℓ) : PadicAlgCl ℓ :=
    eulerFactor Y.exponents ((Y.twistChar (x v).1.frob : PadicAlgCl ℓ) * (ζ : PadicAlgCl ℓ)) v.q
  have h_poly (v : FinPlace E) (hv : v ∈ J.erase P₀) : ∃ R : (intQpBar ℓ)[X],
      gaussVal ρ R ≤ Y.exponents.length * (2 * (ρ : ℝ≥0)) ∧ ∀ ζ : intQpBar ℓ, ζ ≠ 0 →
        (R.eval (ζ - 1) : intQpBar ℓ) = (ζ : PadicAlgCl ℓ) ^ Y.exponents.length * euler v ζ :=
    exists_polynomial_eulerFactor ρ Y.exponents (Y.norm_twistChar _)
      (norm_natCast_eq_one_of_modEq hN (h_tied.isAuxPrimeDataAt v (mem_of_mem_erase hv)).norm_modEq)
  choose! R hR_le hR_eval using h_poly
  refine ⟨∏ v ∈ J.erase P₀, R v, ?_, one_add_X_pow_sub_one_dvd fun ζ hζ ↦ ?_⟩
  · rw [gaussVal_prod, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hR_le
  have hζ_coe : (ζ : PadicAlgCl ℓ) ^ ℓ ^ N = 1 := mod_cast hζ
  have hζ_ne : ζ ≠ 0 := (IsUnit.of_pow_eq_one hζ (NeZero.ne _)).ne_zero
  have h_prod : ((∏ v ∈ J.erase P₀, R v).eval (ζ - 1) : intQpBar ℓ) =
      (ζ : PadicAlgCl ℓ) ^ (Y.exponents.length * #(J.erase P₀)) * ∏ v ∈ J.erase P₀, euler v ζ := by
    rw [eval_prod, SubmonoidClass.coe_finsetProd, prod_congr rfl fun v hv ↦ hR_eval v hv ζ hζ_ne,
      prod_mul_distrib, prod_const, pow_mul]
  have h_norm_rel :
      ((groupRingEval (lineChar (x P₀).1.character) (Y.element J)).eval (ζ - 1) : intQpBar ℓ) =
        ((groupRingEval (lineChar (x P₀).1.character) (Y.element {P₀})).eval (ζ - 1) : intQpBar ℓ) *
          ∏ v ∈ J.erase P₀, euler v ζ := by
    rw [coe_eval_groupRingEval_lineChar _ hζ_coe, coe_eval_groupRingEval_lineChar _ hζ_coe,
      Y.groupRingEval_element_eq_mul_prod_eulerFactor h_tied hζ_coe]
  rw [eval_sub, sub_eq_zero, eval_mul, eval_mul, Subtype.ext_iff, MulMemClass.coe_mul,
    MulMemClass.coe_mul, h_norm_rel, h_prod]
  simp [mul_left_comm]

/-- A Stickelberger system `Y` for a set `S₀` of places and an element `g₀ ∈ Gal(Ω/E)` gives
elements `Θ_Q = Y.element Q` of the group rings of class groups `Cl_Q` with a norm relation, a
character `ϑ = Y.twistChar` with `ϑ(g₀) ≠ 1` and a list of `r` integers `e` (`Y.exponents`). Let
`β = v(1(Θ_∅)) + 2 r v(ϑ(g₀) - 1)`, where `1` is the trivial character and `v = ellVal`. Let `J` be
tied auxiliary primes with first prime `P₀`, so the norm `q` of `P₀` is `≡ 1` modulo `ℓ ^ N`, and
let `φ = (x P₀).1.frob` be its Frobenius element. If `β < M ≤ N` and `ϑ(φ) ≡ ϑ(g₀)` modulo `ℓ ^ M`,
then `v(1(Θ_{P₀})) ≤ β`, since each factor `1 - ϑ(φ) ^ (±1) q ^ (-e)` is congruent to
`1 - ϑ(g₀) ^ (±1)` modulo `ℓ ^ M`. -/
lemma ellVal_one_element_singleton_le (h_tied : IsTiedPrimes ℓ S₀ U W N P₀ J x) {M : ℕ}
    (hM : Y.β < M) (hMN : M ≤ N)
    (h_frob : (M : ℝ≥0∞) ≤ ellVal (Y.twistChar (x P₀).1.frob - Y.twistChar g₀ : PadicAlgCl ℓ)) :
    ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element {P₀})) ≤ Y.β := by
  classical
  have h_data : IsAuxPrimeDataAt (placesDividing E ℓ) P₀ (x P₀).1 :=
    h_tied.isAuxPrimeDataAt P₀ h_tied.first_mem
  have hM_pos : 0 < M := Nat.cast_pos.1 hM.pos
  have hN : N ≠ 0 := (hM_pos.trans_le hMN).ne'
  have h_norm_rel : groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element {P₀}) =
      groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element ∅) *
        eulerFactor Y.exponents (Y.twistChar (x P₀).1.frob : PadicAlgCl ℓ) P₀.q := by
    rw [← insert_empty_eq P₀]
    have h_aux := h_tied.auxiliary.mono (singleton_subset_iff.2 h_tied.first_mem)
    simpa only [MonoidHom.one_apply, mul_one] using Y.element_insert ∅ P₀ (notMem_empty P₀)
      h_aux 1 IsFromU1.one _ h_data.isPlaceOver _ h_data.isFrob
  have hq : (M : ℝ≥0∞) ≤ ellVal (P₀.q - 1 : PadicAlgCl ℓ) :=
    (Nat.cast_le.2 hMN).trans (le_ellVal_natCast_sub_one h_data.norm_modEq)
  have h_euler : ellVal (eulerFactor Y.exponents (Y.twistChar (x P₀).1.frob : PadicAlgCl ℓ) P₀.q) ≤
      Y.exponents.length * (2 * ellVal (Y.twistChar g₀ - 1 : PadicAlgCl ℓ)) :=
    ellVal_eulerFactor_le Y.exponents (Y.norm_twistChar _) (Y.norm_twistChar _)
      (norm_natCast_eq_one_of_modEq hN h_data.norm_modEq) h_frob hq (le_add_self.trans_lt hM)
  rw [h_norm_rel, β]
  exact ellVal_mul_le.trans (add_le_add le_rfl h_euler)

/-- The system `Y`, for a set `S₀` of places and `g₀ ∈ Gal(Ω/E)`, gives elements `Θ_Q = Y.element Q`
of the group rings of class groups `Cl_Q` with a norm relation, a character `ϑ = Y.twistChar` and
`r` integers (`Y.exponents`); `β = v(1(Θ_∅)) + 2 r v(ϑ(g₀) - 1)`, with `v = ellVal`. Suppose
`ϑ(φ_{P₀}) ≡ ϑ(g₀)` modulo `ℓ ^ M`, `β + 1 < M ≤ N ρ`, and a natural number `s₀ ≥ 1` satisfies
`2 r #J ≤ s₀` and `s₀ ρ < 1`. Then `v(P(y)) ≤ β + s₀ ρ` at some point `y` whose coordinates have
valuation at least `ρ`. -/
theorem exists_point_ellVal_universalChar_le (h_tied : IsTiedPrimes ℓ S₀ U W N P₀ J x)
    {M s₀ : ℕ} {ρ : ℚ≥0} (hM : Y.β + 1 < M)
    (h_frob : (M : ℝ≥0∞) ≤ ellVal (Y.twistChar (x P₀).1.frob - Y.twistChar g₀ : PadicAlgCl ℓ))
    (hs₀ : 1 ≤ s₀) (h_card : 2 * Y.exponents.length * #J ≤ s₀) (hρ : s₀ * ρ < 1)
    (h_level : M ≤ N * ρ) :
    ∃ y : J → intQpBar ℓ, (∀ j : J, (ρ : ℝ≥0) ≤ ellVal (y j : PadicAlgCl ℓ)) ∧
      ellVal (MvPolynomial.eval y
          (groupRingEval (universalChar fun j : J ↦ (x j).1.character) (Y.element J))).val ≤
        Y.β + s₀ * (ρ : ℝ≥0) := by
  -- The point lies on the line on which all variables but the one of `P₀` vanish. There `P` is
  -- congruent to `R₀ R₁` up to a power of `1 + X`, and `v_ρ(R₀ R₁) ≤ β + s₀ ρ < N ρ`.
  classical
  have hρ_le : ρ ≤ 1 := (le_mul_of_one_le_left zero_le (mod_cast hs₀)).trans hρ.le
  have hMN : M ≤ N := mod_cast h_level.trans (mul_le_of_le_one_right zero_le hρ_le)
  let R₀ : (intQpBar ℓ)[X] := groupRingEval (lineChar (x P₀).1.character) (Y.element {P₀})
  have hN : N ≠ 0 := ((Nat.cast_pos.1 hM.pos : 0 < M).trans_le hMN).ne'
  obtain ⟨R₁, hR₁_le, h_congr⟩ : ∃ R₁ : (intQpBar ℓ)[X],
      gaussVal ρ R₁ ≤ #(J.erase P₀) * (Y.exponents.length * (2 * (ρ : ℝ≥0))) ∧
      (1 + X) ^ ℓ ^ N - 1 ∣ (1 + X) ^ (Y.exponents.length * #(J.erase P₀)) *
        groupRingEval (lineChar (x P₀).1.character) (Y.element J) - R₀ * R₁ :=
    Y.exists_congruence_lineChar_element h_tied hN ρ
  have hR₀ : gaussVal ρ R₀ ≤ Y.β := by
    refine (gaussVal_le_eval_zero R₀).trans ?_
    rw [coe_eval_zero_groupRingEval_lineChar]
    exact Y.ellVal_one_element_singleton_le h_tied (le_self_add.trans_lt hM) hMN h_frob
  have hR₁ : gaussVal ρ R₁ ≤ s₀ * (ρ : ℝ≥0) := by
    have h_count : #(J.erase P₀) * (Y.exponents.length * 2) ≤ s₀ :=
      calc #(J.erase P₀) * (Y.exponents.length * 2) ≤ #J * (Y.exponents.length * 2) :=
          Nat.mul_le_mul_right _ card_erase_le
        _ = 2 * Y.exponents.length * #J := by ring
        _ ≤ s₀ := h_card
    calc gaussVal ρ R₁ ≤ #(J.erase P₀) * (Y.exponents.length * 2) * (ρ : ℝ≥0) := by
          rwa [mul_assoc, mul_assoc]
      _ ≤ s₀ * (ρ : ℝ≥0) := mul_le_mul_left (mod_cast h_count) _
  have hR : gaussVal ρ (R₀ * R₁) ≤ Y.β + s₀ * (ρ : ℝ≥0) :=
    (gaussVal_mul _ _).trans_le (add_le_add hR₀ hR₁)
  have hR_lt : gaussVal ρ (R₀ * R₁) < N * (ρ : ℝ≥0) :=
    calc gaussVal ρ (R₀ * R₁) ≤ Y.β + s₀ * (ρ : ℝ≥0) := hR
      _ ≤ Y.β + 1 := add_le_add le_rfl (mod_cast hρ.le)
      _ < M := hM
      _ ≤ N * (ρ : ℝ≥0) := mod_cast h_level
  obtain ⟨y, hy, hP⟩ : ∃ y : intQpBar ℓ, (ρ : ℝ≥0) ≤ ellVal (y : PadicAlgCl ℓ) ∧
      ellVal ((groupRingEval (lineChar (x P₀).1.character) (Y.element J)).eval y).val ≤
        gaussVal ρ (R₀ * R₁) :=
    exists_ellVal_eval_le_gaussVal hρ_le h_congr hR_lt
  refine ⟨Pi.single ⟨P₀, h_tied.first_mem⟩ y, fun j ↦ ?_, ?_⟩
  · obtain rfl | hj := eq_or_ne j ⟨P₀, h_tied.first_mem⟩
    · simpa using hy
    · simp [hj, ellVal_zero]
  · rw [eval_single_groupRingEval_universalChar]
    exact hP.trans hR

end StickelbergerSystem

end New.Selmer

end

end GrhPort1

-- New.Congruences.Selmer.Untied
section GrhPort2

/-!
# The failure to be tied

At a prime of norm `≡ 1` modulo `ℓ ^ N`, a Frobenius element `φ` and an inertial element `γ` commute
up to wild inertia and `ℓ ^ N`-th powers of inertia. If these act trivially and a cocycle `z`
vanishes on them, then `z(γ φ) = z(φ γ)`, which is the relation `(φ - 1) z(γ) = (γ - 1) z(φ)`.

Let `𝔮₀` be the first auxiliary prime and `s_𝔮` the slopes at the others. At a point of the line
`X_{𝔮₀} = Y`, `X_𝔮 = s_𝔮 Y` the relation puts `tie_w(z) = z(γ_w) - s_𝔮 z(φ_w)`, for `w = 𝔮, 𝔮̄`, in
the kernel of `φ_w - 1` for the twisted action. At `Y = 0` it does the same for `z(γ_w)`,
`w = 𝔮₀, 𝔮̄₀`. The valuation of a determinant bounds the length of the kernel.

* `New.Selmer.sub_one_smul_eq_of_tame`: the relation.
* `New.Selmer.selmerOnLine`: the Selmer module of the twist at a point of the line.
* `New.Selmer.IsTiedPrimes.relLength_tied_le`: the failure to be tied at the primes other than the
  first is at most `v(P¹(y))`, where `P¹ = New.Selmer.tiePolynomial`.
* `New.Selmer.IsTiedPrimes.relLength_tieRelations_le_sum_addVal_det`: the cost of dropping the ties
  at the first prime and its conjugate, at the point `0`.

Letters: `J` is the set of all auxiliary primes, `P₀ ∈ J` is the first prime `𝔮₀`, and `d` attaches
to `v ∈ J` the elements `φ_v = (d v).1.frob` and `γ_v = (d v).1.tameGenerator`, the homomorphism
`λ_v = (d v).1.character` to `ℤ / ℓ ^ N` and, for each index `i : ι`, the slope `(d v).2 i`.
Coefficients are taken modulo `ℓ ^ M`.

Notions from other files:
* `New.Selmer.IsTiedPrimes`: an auxiliary set `J` of primes with places, Frobenius elements `φ`,
  tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, and a first prime `P₀ ∈ J`.
* `New.Selmer.tieRelations`: the ties `z(γ) = s z(φ)` at the primes of a set and at their
  conjugates.
* `New.Selmer.universalChar`: the polynomial `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`;
  `New.Selmer.selmerAtPoint` is the Selmer module `Sel(x)` of the twist by `ψ_x`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

open Finset

open scoped Polynomial

variable {ℓ : ℕ}

section Affine

open Matrix.Module

variable {E O n B : Type} [Field E] [EmbeddedNumberField E] [CommRing O] [Fintype n] [DecidableEq n]
  [AddCommGroup B] [Module O B] {ρ : Gal(Ω/E) →* Matrix n n O} {c : Gal(Ω/E) → n → B}

lemma affineAction_apply (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (g : Gal(Ω/E))
    (u : n → B) : affineAction hc g u = c g + ρ g • u := rfl

/-- If `g` acts through `ρ` by the scalar `α`, then the affine action `u ↦ c(g) + g u` of the
cocycle `c` has `k`-th iterate `u ↦ α ^ k u + ∑ i < k, α ^ i c(g)` at `g`. At `u = 0` this says
`c(g ^ k) = ∑ i < k, α ^ i c(g)`. -/
lemma affineAction_pow_apply (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    {g : Gal(Ω/E)} {α : O} (hg : ρ g = α • 1) (k : ℕ) (u : n → B) :
    (affineAction hc g ^ k) u = α ^ k • u + (∑ i ∈ range k, α ^ i) • c g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, affineAction_apply, hg, smul_assoc, one_smul,
      geom_sum_succ]
    module

/-- If `g` acts through `ρ` by the scalar `α` and `∑ i < k, α ^ i = 0`, then the affine action
`u ↦ c(g) + g u` of the cocycle `c` at `g` has `k`-th power `1`: the element `g ^ k` acts trivially
and `c` vanishes at it. -/
lemma affineAction_pow_eq_one (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    {g : Gal(Ω/E)} {α : O} (hg : ρ g = α • 1) {k : ℕ} (hα : ∑ i ∈ range k, α ^ i = 0) :
    affineAction hc g ^ k = 1 := by
  have h_pow : α ^ k = 1 := by rw [← sub_eq_zero, ← geom_sum_mul, hα, zero_mul]
  exact Equiv.ext fun u ↦ by simp [affineAction_pow_apply hc hg, hα, h_pow]

/-- Let `c` be a locally constant cocycle for `ρ`, let `A` be a place of `Ω` over the prime `v`, and
let `ρ` be trivial on the elements of inertia at `A` near `1`. Each `g` acts by the affine map
`u ↦ c(g) + ρ(g) u` (`affineAction`). Suppose that this map has `q`-th power `1` for every `g` in
inertia at `A`, with `q` prime to `A`. Then the affine maps of a Frobenius element `φ` at `A` of
norm `k ≡ 1` modulo `q` and of an element `γ` of inertia at `A` commute. -/
lemma commute_affineAction (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    {A : ClosurePlace} {v : FinPlace E} (hA : IsPlaceOver A v) (hc_lc : IsLocallyConstant c)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1) {q k : ℕ}
    (hq : A.valuation (q : ℕ) = 1)
    (h_pow : ∀ g ∈ inertiaGroup Gal(Ω/E) A, affineAction hc g ^ q = 1) (hk : k ≡ 1 [MOD q])
    {φ γ : Gal(Ω/E)} (hφ : IsFrob A k φ) (hγ : γ ∈ inertiaGroup Gal(Ω/E) A) :
    Commute (affineAction hc φ) (affineAction hc γ) := by
  have h_one : c 1 = 0 := by simpa using hc 1 1
  have h_near : ∀ᶠ g : Gal(Ω/E) in nhds 1,
      g ∈ inertiaGroup Gal(Ω/E) A → affineAction hc g = 1 := by
    filter_upwards [hc_lc.eventually_eq 1, h_open] with g hcg hρg hg
    exact Equiv.ext fun u ↦ by simp [affineAction_apply, hcg, h_one, hρg hg]
  -- On inertia the action is tame, so conjugation by `φ` is the power `k ≡ 1` modulo `q`.
  have h_conj : affineAction hc (φ * γ * φ⁻¹) = affineAction hc γ := by
    rw [(hA.tame_inertia (affineAction hc) h_near hq h_pow ⟨γ, hγ⟩).right k φ hφ,
      pow_eq_pow_of_modEq hk (h_pow γ hγ), pow_one]
  rw [commute_iff_eq, ← map_mul, ← h_conj, ← map_mul, inv_mul_cancel_right]

/-- If the affine maps `u ↦ c(g) + g u` of the cocycle `c` at `g = φ` and `g = γ` commute, then
`c(γ φ) = c(φ γ)`, which is `(φ - 1) c(γ) = (γ - 1) c(φ)` by the cocycle rule. -/
lemma sub_one_smul_eq_of_commute (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    {φ γ : Gal(Ω/E)} (h_comm : Commute (affineAction hc φ) (affineAction hc γ)) :
    (ρ φ - 1) • c γ = (ρ γ - 1) • c φ := by
  have h_swap : c φ + ρ φ • c γ = c γ + ρ γ • c φ := by
    simpa [affineAction_apply] using DFunLike.congr_fun h_comm.eq 0
  rw [sub_smul, sub_smul, one_smul, one_smul]
  linear_combination (norm := abel) h_swap

/-- The relation `(φ - 1) c(γ) = (γ - 1) c(φ)` for a cocycle `c` passes from `φ` to `φ⁻¹` if `γ`
acts by a scalar: multiply it by `-φ⁻¹` and use `c(φ⁻¹) = -φ⁻¹ c(φ)`. -/
lemma inv_sub_one_smul_eq (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    {φ γ : Gal(Ω/E)} {α : O} (hγ : ρ γ = α • 1) (h_rel : (ρ φ - 1) • c γ = (ρ γ - 1) • c φ) :
    (ρ φ⁻¹ - 1) • c γ = (ρ γ - 1) • c φ⁻¹ := by
  have h_inv : ρ φ⁻¹ * ρ φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h_comm : ρ φ⁻¹ * (ρ γ - 1) = (ρ γ - 1) * ρ φ⁻¹ := by simp [hγ, mul_sub, sub_mul]
  calc
    (ρ φ⁻¹ - 1) • c γ = -(ρ φ⁻¹ • (ρ φ - 1) • c γ) := by
      rw [← mul_smul, mul_sub, h_inv, mul_one, ← neg_smul, neg_sub]
    _ = -(ρ φ⁻¹ • (ρ γ - 1) • c φ) := by rw [h_rel]
    _ = (ρ γ - 1) • c φ⁻¹ := by
      rw [cocycle_apply_inv hc, smul_neg, ← mul_smul, h_comm, mul_smul]

/-- The relation from tame inertia. Let `q` be prime to the place `A`, let `ρ` be trivial on
inertia near `1`, and let each inertial element act by a scalar `α` with `∑ i < q, α ^ i = 0`. If
`φ` or `φ⁻¹` is a Frobenius element of norm `k ≡ 1` modulo `q` and `γ` is inertial, every locally
constant cocycle `c` has `(φ - 1) c(γ) = (γ - 1) c(φ)`. -/
lemma sub_one_smul_eq_of_tame (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    {A : ClosurePlace} {v : FinPlace E} (hA : IsPlaceOver A v) (hc_lc : IsLocallyConstant c)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1) {q k : ℕ}
    (hq : A.valuation (q : ℕ) = 1)
    (h_scalar : ∀ g ∈ inertiaGroup Gal(Ω/E) A, ∃ α : O, ρ g = α • 1 ∧ ∑ i ∈ range q, α ^ i = 0)
    (hk : k ≡ 1 [MOD q]) {φ γ : Gal(Ω/E)} (hφ : IsFrob A k φ ∨ IsFrob A k φ⁻¹)
    (hγ : γ ∈ inertiaGroup Gal(Ω/E) A) : (ρ φ - 1) • c γ = (ρ γ - 1) • c φ := by
  have h_frob {φ' : Gal(Ω/E)} (hφ' : IsFrob A k φ') : (ρ φ' - 1) • c γ = (ρ γ - 1) • c φ' := by
    refine sub_one_smul_eq_of_commute hc
      (commute_affineAction hc hA hc_lc h_open hq (fun g hg ↦ ?_) hk hφ' hγ)
    obtain ⟨α, hα, h_sum⟩ := h_scalar g hg
    exact affineAction_pow_eq_one hc hα h_sum
  obtain hφ | hφ := hφ
  · exact h_frob hφ
  · obtain ⟨α, hα, -⟩ := h_scalar γ hγ
    simpa only [inv_inv] using inv_sub_one_smul_eq hc hα (h_frob hφ)

end Affine

section Line

open Matrix.Module Module IsDiscreteValuationRing Polynomial

variable {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [Fintype n] [DecidableEq n]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {M N : ℕ}
  {P₀ : FinPlace E} {ρ : Gal(Ω/E) →* Matrix n n O}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
/-- The direction of the line `X_{P₀} = Y`, `X_v = s_v Y` in the space with coordinates `X_v`,
`v ∈ J`: the entry at the prime `P₀` is `1`, and the entry at `v ≠ P₀` is the slope
`s_v = (d v).2 i` that `d` attaches to `v` and the index `i`. -/
def lineDirection {q : ℕ} (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (v : J) : O :=
  if ↑v = P₀ then 1 else (d v).2 i

/-- The Selmer module at the point `Y = y` of the line with index `i`. The point `x` has coordinates
`x_{P₀} = y` and `x_v = e(s_v) y` for `v ≠ P₀` in `J`, where `s_v = (d v).2 i` (`lineDirection`).
The module is `Sel(x)` (`selmerAtPoint`) for the characters that `d` attaches to the primes of `J`:
the locally constant cocycles in `(O' / ℓ ^ M) ^ n` for the twist of `ρ` at `x` that are unramified
outside `S` and obey the linear relations `L`. -/
def selmerOnLine (ℓ M : ℕ) {q : ℕ} (ρ : Gal(Ω/E) →* Matrix n n O) (P₀ : FinPlace E)
    (J : Finset (FinPlace E)) (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι)
    {O' : Type} [CommRing O'] (e : O →+* O') (y : O') (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) :=
  selmerAtPoint ℓ M (fun v : J ↦ (d v).1.character) ρ S L e fun v : J ↦
    e (lineDirection P₀ J d i v) * y

/-- The polynomial `det ((1 + Y) A - 1)`. -/
def shiftedDet (A : Matrix n n O) : O[X] := ((1 + X : O[X]) • A.map C - 1).det

/-- Evaluating `shiftedDet A` at `y`, with coefficients mapped by `e`, gives
`det ((1 + y) e(A) - 1)`. -/
lemma eval₂_shiftedDet {O' : Type} [CommRing O'] (e : O →+* O') (y : O') (A : Matrix n n O) :
    (shiftedDet A).eval₂ e y = ((1 + y) • A.map e - 1).det := by
  rw [shiftedDet, ← coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (eval₂ e y)]

lemma coeff_shiftedDet_card (A : Matrix n n O) :
    (shiftedDet A).coeff (Fintype.card n) = A.det := by
  have h_split : (1 + X : O[X]) • A.map C - 1 = (X : O[X]) • A.map C + (A - 1).map C := by
    rw [add_smul, one_smul, Matrix.map_sub _ (map_sub C), Matrix.map_one _ C_0 C_1]
    abel
  rw [shiftedDet, h_split, coeff_det_X_add_C_card]

/-- The polynomial `P¹(Y) = ∏_w det ((1 + Y) ρ(φ_w) - 1)`, over the primes `w` of `I` and their
conjugates; here `φ_w` is the Frobenius element of the data `d` at `v ∈ I` for `w = v`, and its
conjugate inverse for the conjugate prime. -/
def tiePolynomial {q : ℕ} (ρ : Gal(Ω/E) →* Matrix n n O) (I : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) : O[X] :=
  ∏ p : I × Bool, shiftedDet (ρ (idOrConjInv p.2 (d p.1).1.frob))

omit [NumberField.IsCMField E] in
/-- For a family `h` of characters to `ℤ / q`, the twist of `ρ` by the function
`ψ_x(g) = ∏ (1 + x_j) ^ (h_j g)` is trivial at `x = 0`. So the Selmer module at the point `0`, with
the places `S` of allowed ramification and the relations `L`, is the Selmer module of `ρ` with
values in `(O / ℓ ^ M) ^ n`. -/
lemma selmerAtPoint_zero {σ : Type} [Fintype σ] {q : ℕ}
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    selmerAtPoint ℓ M h ρ S L (RingHom.id O) (fun _ : σ ↦ 0) =
      selmerModule ρ S L (QuotSpan (ℓ ^ M : O)) := by
  have h_twist : pointTwist h (fun _ ↦ 0) (.id O) ρ = ρ := funext fun g ↦ by
    simp [pointTwist, universalChar]
  rw [selmerAtPoint, h_twist, show mapRel (.id O) '' L = L by simp [mapRel.eq_def]]

/-- For the line with index `i` (the points `x_{P₀} = Y` and `x_v = s_v Y` for `v ≠ P₀`, with
`s_v = (d v).2 i`), the point at `Y = 0` is `0`. So the Selmer module `selmerOnLine` at
`Y = 0` is the Selmer module of `ρ` with values in `(O / ℓ ^ M) ^ n`. -/
lemma selmerOnLine_zero {q : ℕ} (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : selmerOnLine ℓ M ρ P₀ J d i (RingHom.id O) 0 S L =
      selmerModule ρ S L (QuotSpan (ℓ ^ M : O)) := by
  simp only [selmerOnLine, mul_zero, selmerAtPoint_zero]

omit [NumberField.IsCMField E] in
/-- If `ρ(g)` and `ρ(g')` agree modulo `ℓ ^ M`, then their images under `e : O →+* O'` act in the
same way on `(O' / ℓ ^ M) ^ n`. -/
lemma map_smul_eq_of_reduceModPow_eq {g g' : Gal(Ω/E)}
    (h_eq : reduceModPow ℓ M ρ g = reduceModPow ℓ M ρ g') {O' : Type} [CommRing O'] (e : O →+* O')
    (u : n → QuotSpan (ℓ ^ M : O')) : (ρ g).map e • u = (ρ g').map e • u := by
  let red : QuotSpan (ℓ ^ M : O) →+* QuotSpan (ℓ ^ M : O') := Ideal.quotientMap _ e (by simp)
  have h_red (g : Gal(Ω/E)) :
      ((ρ g).map e).map (Ideal.Quotient.mk _) = (reduceModPow ℓ M ρ g).map red := by
    ext i j
    simp [reduceModPow, red]
  rw [← map_mk_smul, ← map_mk_smul ((ρ g').map e), h_red, h_red, h_eq]

/-- If `y` divides all coordinates of the point `x`, then it divides `ψ_x(g) - 1`, where `ψ_x(g)` is
the value at `x` of the polynomial `universalChar h g = ∏ (1 + X_j) ^ (h_j g)`. -/
lemma dvd_eval_universalChar_sub_one {G σ O' : Type} [Monoid G] [Fintype σ] [CommRing O'] {q : ℕ}
    (h : σ → G →* Multiplicative (ZMod q)) {y : O'} {x : σ → O'} (hx_dvd : ∀ j : σ, y ∣ x j)
    (g : G) : y ∣ MvPolynomial.eval x (universalChar h g) - 1 := by
  rw [← Ideal.Quotient.eq_zero_iff_dvd]
  simp [eval_universalChar, (Ideal.Quotient.eq_zero_iff_dvd y _).2 (hx_dvd _)]

omit [NumberField.IsCMField E] in
/-- Let `h` be a finite family of characters `h_j` to `ℤ / q`, let `e : O →+* O'` be a change of
coefficients, and let `ψ_x(g) = ∏ (1 + x_j) ^ (h_j g)` be the value of `universalChar h g` at a
point `x` with coordinates in `O'`. If the `1 + x_j` are `q`-th roots of unity modulo `ℓ ^ M`, then
the twisted matrices `pointTwist h x e ρ g = ψ_x(g) e(ρ(g))` act on `(O' / ℓ ^ M) ^ n` through a
representation `R` over `O' / ℓ ^ M`, and `R(g)` is the scalar `ψ_x(g)` wherever `ρ(g) ≡ 1` modulo
`ℓ ^ M`. -/
lemma exists_monoidHom_smul_eq_pointTwist_smul {σ O' : Type} [Fintype σ] [CommRing O'] {q : ℕ}
    [NeZero q] (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (e : O →+* O') {x : σ → O'}
    (hx_pow : ∀ j : σ, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1) :
    ∃ R : Gal(Ω/E) →* Matrix n n (QuotSpan (ℓ ^ M : O')),
      (∀ (g : Gal(Ω/E)) (u : n → QuotSpan (ℓ ^ M : O')), R g • u = pointTwist h x e ρ g • u) ∧
      ∀ g : Gal(Ω/E), reduceModPow ℓ M ρ g = 1 →
        R g = algebraMap O' (QuotSpan (ℓ ^ M : O')) (MvPolynomial.eval x (universalChar h g)) •
          1 := by
  -- Modulo `ℓ ^ M`, `ψ_x` is a character `χ`; take `R = χ • ρ`.
  let B : Type := QuotSpan (ℓ ^ M : O')
  let χ : Gal(Ω/E) →* B := pointChar h (fun j ↦ algebraMap O' B (1 + x j)) hx_pow
  have hχ (g : Gal(Ω/E)) : χ g = algebraMap O' B (MvPolynomial.eval x (universalChar h g)) := by
    simp [χ, eval_universalChar]
  let red : QuotSpan (ℓ ^ M : O) →+* B := Ideal.quotientMap _ e (by simp)
  let R : Gal(Ω/E) →* Matrix n n B := twistRep red χ (reduceModPow ℓ M ρ)
  have hR (g : Gal(Ω/E)) : R g = χ g • (reduceModPow ℓ M ρ g).map red := rfl
  refine ⟨R, fun g u ↦ ?_, fun g hg ↦ by simp [hR, hχ, hg, B]⟩
  rw [← map_mk_smul]
  congr 1
  ext j k
  simp [hR, hχ, pointTwist, reduceModPow, red, B]

/-- Let `v ∤ ℓ` be a prime of the CM field `E` of norm `≡ 1` modulo `ℓ ^ N`, and let `a` consist of
a place over `v`, a Frobenius element `φ`, the tame generator `γ` and a character
(`IsAuxPrimeDataAt`). Let `S` contain `v` and its complex conjugate `star v`, let `ρ` be trivial
on inertia above `S` near `1`, and let each element of inertia above `S` act by a scalar `α` with
`∑ j < ℓ ^ N, α ^ j = 0`. Then every locally constant cocycle `c` has
`(φ_b - 1) c(γ_b) = (γ_b - 1) c(φ_b)`. Here `g_b = idOrConjInv b g` is `g` for `b = true` and
`(τ g τ)⁻¹` for `b = false`, where `τ = cmConj` is the chosen complex conjugation of `Ω`. -/
lemma sub_one_smul_eq_of_isAuxPrimeDataAt {B : Type} [AddCommGroup B] [Module O B]
    {c : Gal(Ω/E) → n → B} (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (hc_lc : IsLocallyConstant c) {S : Set (FinPlace E)}
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaAbove S → ρ g = 1)
    (h_scalar : ∀ g ∈ inertiaAbove S, ∃ α : O, ρ g = α • 1 ∧ ∑ j ∈ range (ℓ ^ N), α ^ j = 0)
    {v : FinPlace E} {a : AuxPrimeData E (ℓ ^ N)}
    (ha : IsAuxPrimeDataAt (placesDividing E ℓ) v a) (hv : v ∈ S) (hv_star : star v ∈ S)
    (b : Bool) :
    (ρ (idOrConjInv b a.frob) - 1) • c (idOrConjInv b a.tameGenerator) =
      (ρ (idOrConjInv b a.tameGenerator) - 1) • c (idOrConjInv b a.frob) := by
  have h_tame {w : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hw : w ∈ S)
      (hℓ : w ∉ placesDividing E ℓ) {φ γ : Gal(Ω/E)} (hφ : IsFrob A v.q φ ∨ IsFrob A v.q φ⁻¹)
      (hγ : γ ∈ inertiaGroup Gal(Ω/E) A) : (ρ φ - 1) • c γ = (ρ γ - 1) • c φ :=
    sub_one_smul_eq_of_tame hc hA hc_lc (h_open.mono fun g hg hgA ↦ hg ⟨w, hw, A, hA, hgA⟩)
      (q := ℓ ^ N) (by simp [hA.valuation_natCast_eq_one_iff.2 hℓ])
      (fun g hgA ↦ h_scalar g ⟨w, hw, A, hA, hgA⟩) ha.norm_modEq hφ hγ
  cases b
  · -- At the conjugate prime, `φ_w` is the inverse of a Frobenius element.
    exact h_tame ha.isPlaceOver.conjPlace_star hv_star (by simpa using ha.notMem)
      (.inr (by simpa [idOrConjInv] using ha.isFrob.conjPlace_conjGal))
      (inv_mem (conjGal_mem_inertiaGroup_iff.2 ha.tame_gen.left))
  · exact h_tame ha.isPlaceOver hv ha.notMem (.inl ha.isFrob) ha.tame_gen.left

/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`, and let `d` attach to each `u ∈ J` a Frobenius element `φ_u`, a tame generator `γ_u` of
inertia and a character `λ_u` to `ℤ / ℓ ^ N`. This is the part of `hp` (`IsTiedPrimes`) that is
used; its conditions on the first prime `P₀`, the set `W`, the properties `V` and the slopes play no
role. Let `ρ` modulo `ℓ ^ M` (`reduceModPow`) be trivial on inertia outside `S₀`. Let `e : O →+* O'`
be a ring map, let `x` be a point over `O'` with coordinates divisible by `y`, and let
`∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Let `g` act through the
twist `pointTwist`, the matrix `ψ_x(g) e(ρ(g))` with `ψ_x(g) = ∏_{u ∈ J} (1 + x_u) ^ (λ_u g)`, and
let `z` be a locally constant cocycle in `(O' / ℓ ^ M) ^ n` for this twist, unramified outside `S`
and obeying the linear relations `L` (`selmerAtPoint`). Then `(φ_w - 1) z(γ_w) = (γ_w - 1) z(φ_w)`
for `w` a prime `v` of `J` (`b = true`) or its conjugate (`b = false`), where `φ_w`, `γ_w` are
`φ_v`, `γ_v` or their conjugate inverses (`idOrConjInv`). -/
lemma IsTiedPrimes.frob_sub_one_smul_eq [ThePrime ℓ] (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1) {O' : Type} [CommRing O']
    (e : O →+* O') {y : O'}
    (h_geom_sum : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j)
    {x : J → O'} (hx_dvd : ∀ w : J, y ∣ x w)
    {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {z : Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')}
    (hz : z ∈ selmerAtPoint ℓ M (fun v : J ↦ (d v).1.character) ρ S L e x) (v : J) (b : Bool) :
    (pointTwist (fun u : J ↦ (d u).1.character) x e ρ (idOrConjInv b (d v).1.frob) - 1) •
        z (idOrConjInv b (d v).1.tameGenerator) =
      (pointTwist (fun u : J ↦ (d u).1.character) x e ρ (idOrConjInv b (d v).1.tameGenerator) - 1) •
        z (idOrConjInv b (d v).1.frob) := by
  -- Modulo `ℓ ^ M` the twist is a representation `R`. Inertia off `S₀` acts by scalars `≡ 1`
  -- modulo `y`, and trivially near the identity.
  let B : Type := QuotSpan (ℓ ^ M : O')
  let lam (w : J) : Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N)) := (d w).1.character
  have h_sum {α : O'} (hα : y ∣ α - 1) : ∑ j ∈ range (ℓ ^ N), algebraMap O' B α ^ j = 0 := by
    simpa [B] using (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (h_geom_sum α hα)
  have hx_pow (w : J) : algebraMap O' B (1 + x w) ^ ℓ ^ N = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, h_sum (by simp [hx_dvd]), zero_mul]
  obtain ⟨R, hR_smul, hR_scalar⟩ : ∃ R : Gal(Ω/E) →* Matrix n n B,
      (∀ (g : Gal(Ω/E)) (u : n → B), R g • u = pointTwist lam x e ρ g • u) ∧
      ∀ g : Gal(Ω/E), reduceModPow ℓ M ρ g = 1 →
        R g = algebraMap O' B (MvPolynomial.eval x (universalChar lam g)) • 1 :=
    exists_monoidHom_smul_eq_pointTwist_smul lam e hx_pow
  obtain ⟨hz_cocycle, -, -, hz_lc⟩ := mem_selmerModule_iff.1 hz
  have hc (g g' : Gal(Ω/E)) : z (g * g') = z g + R g • z g' := by rw [hR_smul, hz_cocycle]
  have h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaAbove S₀ᶜ → R g = 1 := by
    have h_near : ∀ᶠ g : Gal(Ω/E) in nhds 1, ∀ u : J, lam u g = lam u 1 :=
      Filter.eventually_all.2 fun u ↦ (hp.isAuxPrimeDataAt u u.2).isLocallyConstant.eventually_eq 1
    filter_upwards [h_near] with g hg hg_inertia
    simp [hR_scalar g (h_unr g hg_inertia), eval_universalChar, hg]
  have h_scalar (g : Gal(Ω/E)) (hg : g ∈ inertiaAbove S₀ᶜ) :
      ∃ α : B, R g = α • 1 ∧ ∑ j ∈ range (ℓ ^ N), α ^ j = 0 :=
    ⟨_, hR_scalar g (h_unr g hg), h_sum (dvd_eval_universalChar_sub_one lam hx_dvd g)⟩
  obtain ⟨hv_off, -, -, hv_star_off⟩ := hp.auxiliary v v.2
  -- Tame inertia at `v` or at its conjugate, both off `S₀`, gives the relation for `R`.
  simpa only [sub_smul, one_smul, hR_smul] using
    sub_one_smul_eq_of_isAuxPrimeDataAt hc hz_lc h_open h_scalar (hp.isAuxPrimeDataAt v v.2)
      hv_off hv_star_off b

/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`. Let `d` attach to each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v` of inertia, a
character `λ_v` to `ℤ / ℓ ^ N` and a slope `s_v = (d v).2 i` in `O` for the index `i : ι`. The
hypothesis `hp` (`IsTiedPrimes`) says this, and further that `P₀ ∈ J` is a first prime, that for
`v ≠ P₀` the value `λ_u(φ_v)` is `1` for `u = P₀` and `0` otherwise, and that the property `V i`
holds at `φ_v` and its conjugate inverse if `s_v ≠ 0`.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, and let `∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Let `z` be a
locally constant cocycle for the twist of `ρ` at the point `x_{P₀} = y`, `x_v = e(s_v) y`,
unramified outside `S` and obeying the linear relations `L` (`selmerOnLine`). Then the matrix
`(1 + y) e(ρ(φ_w)) - 1` kills `z(γ_w) - e(s_v) z(φ_w)`. Here `w` is a prime `v` of `J` (`b = true`)
or its conjugate (`b = false`), where `φ_w`, `γ_w` are `φ_v`, `γ_v` or their conjugate inverses
(`idOrConjInv`), and `v` may be `P₀` only if `y = 0`. -/
lemma IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine [ThePrime ℓ]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0) (i : ι)
    (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1)
    (h_triv_of_V : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M ρ g = 1) {O' : Type} [CommRing O']
    (e : O →+* O') {y : O'}
    (h_geom_sum : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j)
    {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {z : Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')}
    (hz : z ∈ selmerOnLine ℓ M ρ P₀ J d i e y S L) (v : J)
    (hy_zero_of_eq_first : ↑v = P₀ → y = 0) (b : Bool) :
    ((1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1) •
      (z (idOrConjInv b (d v).1.tameGenerator) - e ((d v).2 i) • z (idOrConjInv b (d v).1.frob)) =
        0 := by
  let x (w : J) : O' := e (lineDirection P₀ J d i w) * y
  let lam (w : J) : Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N)) := (d w).1.character
  let φ : Gal(Ω/E) := idOrConjInv b (d v).1.frob
  let γ : Gal(Ω/E) := idOrConjInv b (d v).1.tameGenerator
  -- We have `ψ_x(γ) = 1 + s y` and `ψ_x(φ) = 1 + y`. At the first prime `y = 0`, and both values
  -- are `1`.
  have hψγ : MvPolynomial.eval x (universalChar lam γ) = 1 + e ((d v).2 i) * y := by
    by_cases hvP : ↑v = P₀
    · simp [universalChar, x, hy_zero_of_eq_first hvP]
    · simp [γ, lam, hp.universalChar_tame_gen hN v, x, lineDirection, hvP]
  have hψφ : MvPolynomial.eval x (universalChar lam φ) = 1 + y := by
    by_cases hvP : ↑v = P₀
    · simp [universalChar, x, hy_zero_of_eq_first hvP]
    · simp [φ, lam, hp.universalChar_frob hN v.2 hvP, x, lineDirection]
  have h_trivial {g : Gal(Ω/E)} (hg : reduceModPow ℓ M ρ g = 1) (u : n → QuotSpan (ℓ ^ M : O')) :
      (ρ g).map e • u = u := by
    simpa using map_smul_eq_of_reduceModPow_eq (hg.trans (map_one _).symm) e u
  obtain ⟨hv_off, -, -, hv_star_off⟩ := hp.auxiliary v v.2
  have hγ : reduceModPow ℓ M ρ γ = 1 :=
    have hd : IsAuxPrimeDataAt (placesDividing E ℓ) v (d v).1 := hp.isAuxPrimeDataAt v v.2
    h_unr γ (idOrConjInv_mem_inertiaAbove hd.isPlaceOver hd.tame_gen.left
      ⟨hv_off, hv_star_off⟩ b)
  let Φ : Matrix n n O' := (1 + y) • (ρ φ).map e
  have hγ_act (u : n → QuotSpan (ℓ ^ M : O')) :
      pointTwist lam x e ρ γ • u = (1 + e ((d v).2 i) * y) • u := by
    rw [pointTwist, hψγ, smul_assoc, h_trivial hγ]
  have hφ_twist : pointTwist lam x e ρ φ = Φ := by rw [pointTwist, hψφ]
  have h_commute : (Φ - 1) • z γ = (e ((d v).2 i) * y) • z φ := by
    have h_eq : (pointTwist lam x e ρ φ - 1) • z γ = (pointTwist lam x e ρ γ - 1) • z φ :=
      hp.frob_sub_one_smul_eq h_unr e h_geom_sum (fun w : J ↦ dvd_mul_left y _) hz v b
    simpa [hφ_twist, sub_smul, hγ_act, add_smul] using h_eq
  -- Moreover `s (φ - 1)` acts on `z φ` as `s y`, as `γ - 1` does: if `s ≠ 0` then `ρ(φ) ≡ 1`
  -- modulo `ℓ ^ M`.
  have h_slope : (e ((d v).2 i) * y) • z φ = e ((d v).2 i) • (Φ - 1) • z φ := by
    by_cases hs : (d v).2 i = 0
    · simp [hs]
    · simp [Φ, sub_smul, add_smul, mul_smul,
        h_trivial (h_triv_of_V φ (hp.apply_idOrConjInv_of_slope_ne_zero v.2 hs b))]
  show (Φ - 1) • (z γ - e ((d v).2 i) • z φ) = 0
  rw [smul_sub, h_commute, smul_comm, h_slope, sub_self]

/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`. Let `d` attach to each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v` of inertia, a
character to `ℤ / ℓ ^ N` and a slope `s_v = (d v).2 i` in `O` for the index `i : ι`. The hypothesis
`hp` (`IsTiedPrimes`) says this, singles out a first prime `P₀ ∈ J` with Frobenius element in `W`,
fixes the values of the characters at the `φ_v` with `v ≠ P₀`, and gives the property `V i` at `φ_v`
and its conjugate inverse if `s_v ≠ 0`.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, and let `∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Consider the
locally constant cocycles `z` for the twist of `ρ` at the point `x_{P₀} = y`, `x_v = e(s_v) y`,
unramified outside `S` and obeying the linear relations `L` (`selmerOnLine`). Let `I ⊆ J` contain
`P₀` only if `y = 0`, and let `w` run over the primes `v` of `I` and their conjugates, where `φ_w`,
`γ_w` are `φ_v`, `γ_v` or conjugate inverses (`idOrConjInv`). The quotient by the cocycles with
`z(γ_w) = e(s_v) z(φ_w)` for all `w` (`tieRelations`) has length (`relLength`) at most the sum of
the lengths of the kernels of the `(1 + y) e(ρ(φ_w)) - 1` on `(O' / ℓ ^ M) ^ n`. -/
lemma IsTiedPrimes.relLength_tied_le_sum_ker [ThePrime ℓ]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (i : ι) (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1)
    (h_triv_of_V : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M ρ g = 1) {O' : Type} [CommRing O']
    [DVR O'] (e : O →+* O') {y : O'}
    (h_geom_sum : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
    {I : Finset (FinPlace E)} (hI : I ⊆ J) (hy_zero_of_first_mem : P₀ ∈ I → y = 0) :
    relLength (selmerOnLine ℓ M ρ P₀ J d i e y S L)
        (selmerOnLine ℓ M ρ P₀ J d i e y S (L ∪ tieRelations I d i)) ≤
      ∑ v : I, ∑ b : Bool, length O' (LinearMap.ker
        (((1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1) • 1 :
          End O' (n → QuotSpan (ℓ ^ M : O')))) := by
  let B : Type := QuotSpan (ℓ ^ M : O')
  let Sel (L' : Set (Gal(Ω/E) →₀ Matrix n n O)) : Submodule O' (Gal(Ω/E) → n → B) :=
    selmerOnLine ℓ M ρ P₀ J d i e y S L'
  let φ (p : I × Bool) : Gal(Ω/E) := idOrConjInv p.2 (d p.1).1.frob
  let γ (p : I × Bool) : Gal(Ω/E) := idOrConjInv p.2 (d p.1).1.tameGenerator
  let tie (p : I × Bool) : (Gal(Ω/E) → n → B) →ₗ[O'] n → B :=
    LinearMap.proj (γ p) - e ((d p.1).2 i) • LinearMap.proj (φ p)
  have h_tied : Sel L ⊓ ⨅ p, (tie p).ker ≤ Sel (L ∪ tieRelations I d i) := by
    rintro z ⟨hz, hz_tie⟩
    obtain ⟨h_cocycle, h_unram, hL, h_lc⟩ := mem_selmerModule_iff.1 hz
    refine mem_selmerModule_iff.2 ⟨h_cocycle, h_unram, mem_obeying.2 ?_, h_lc⟩
    rintro _ ⟨f, hf | ⟨p, rfl⟩, rfl⟩
    · exact mem_obeying.1 hL _ ⟨f, hf, rfl⟩
    · simpa [tie, mapRel, Finsupp.mapRange_sub', Matrix.map_smul'] using
        (Submodule.mem_iInf _).1 hz_tie p
  calc
    relLength (Sel L) (Sel (L ∪ tieRelations I d i)) ≤ relLength (Sel L) (⨅ p, (tie p).ker) :=
      relLength_le_of_mapsTo LinearMap.id (fun _ hz ↦ hz) fun z hz hz' ↦ h_tied ⟨hz, hz'⟩
    _ ≤ ∑ p : I × Bool, relLength (Sel L) (tie p).ker := relLength_iInf_le _ _
    _ = ∑ v : I, ∑ b : Bool, relLength (Sel L) (tie (v, b)).ker := Fintype.sum_prod_type _
    _ ≤ _ := sum_le_sum fun v _ ↦ sum_le_sum fun b _ ↦ by
      -- The image of `Sel L` under `tie (v, b)` lies in the kernel.
      have hy_zero_of_eq_first (h_first : ↑v = P₀) : y = 0 :=
        hy_zero_of_first_mem (by simp [← h_first])
      rw [relLength_ker]
      refine length_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hp.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine hN i h_unr h_triv_of_V e h_geom_sum hz
        ⟨v, hI v.property⟩ hy_zero_of_eq_first b

open scoped Classical in
/-- Let `J` be a finite set of primes of the CM field `E` that lie, with their conjugates, outside
`S₀`. Let `d` attach to each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v` of inertia, a
character to `ℤ / ℓ ^ N` and a slope `s_v = (d v).2 i` in `O` for the index `i : ι`. The hypothesis
`hp` (`IsTiedPrimes`) says this, singles out a first prime `P₀ ∈ J` with Frobenius element in `W`,
fixes the values of the characters at the `φ_v` with `v ≠ P₀`, and gives the property `V i` at `φ_v`
and its conjugate inverse if `s_v ≠ 0`.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, and let `∑ j < ℓ ^ N, α ^ j` vanish modulo `ℓ ^ M` whenever `α ≡ 1` modulo `y`. Consider the
locally constant cocycles `z` for the twist of `ρ` at the point `x_{P₀} = y`, `x_v = e(s_v) y`,
unramified outside `S` and obeying the linear relations `L` (`selmerOnLine`). Adding the ties
`z(γ_w) = e(s_v) z(φ_w)` for `w` a prime `v ≠ P₀` of `J` or its conjugate (`tieRelations`) lowers
the length by at most the normalised valuation `addVal` of `tiePolynomial ρ (J.erase P₀) d`, with
coefficients mapped by `e`, evaluated at `y`. -/
lemma IsTiedPrimes.relLength_tied_le [ThePrime ℓ]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0) (i : ι)
    (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1)
    (h_triv_of_V : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M ρ g = 1) {O' : Type} [CommRing O']
    [DVR O'] (e : O →+* O') {y : O'}
    (h_geom_sum : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    relLength (selmerOnLine ℓ M ρ P₀ J d i e y S L)
        (selmerOnLine ℓ M ρ P₀ J d i e y S (L ∪ tieRelations (J.erase P₀) d i)) ≤
      addVal O' ((tiePolynomial ρ (J.erase P₀) d).eval₂ e y) := by
  let Φ (v : J.erase P₀) (b : Bool) : Matrix n n O' :=
    (1 + y) • (ρ (idOrConjInv b (d v).1.frob)).map e - 1
  calc
    _ ≤ ∑ v, ∑ b, length O' (LinearMap.ker (Φ v b • 1 : End O' (n → QuotSpan (ℓ ^ M : O')))) :=
      hp.relLength_tied_le_sum_ker hN i h_unr h_triv_of_V e h_geom_sum S L (J.erase_subset P₀)
        fun h ↦ absurd h (J.notMem_erase P₀)
    _ ≤ ∑ v, ∑ b, addVal O' (Φ v b).det :=
      sum_le_sum fun v _ ↦ sum_le_sum fun b _ ↦ length_ker_le_addVal_det (Φ v b) _
    _ = addVal O' ((tiePolynomial ρ (J.erase P₀) d).eval₂ e y) := by
      simp only [tiePolynomial, eval₂_finsetProd, eval₂_shiftedDet, addVal_prod,
        Fintype.sum_prod_type, Φ]

/-- Release of the first prime. Let `J` be a finite set of primes of the CM field `E` that lie, with
their conjugates, outside `S₀`. Let `d` attach to each `v ∈ J` a Frobenius element, a tame generator
of inertia, a character to `ℤ / ℓ ^ N` and a slope `(d v).2 i` in `O` for the index `i : ι`. The
hypothesis `hp` (`IsTiedPrimes`) says this, singles out a first prime `P₀ ∈ J` of slope `0` with
Frobenius element `φ₀` in `W`, and gives the property `V i` at the Frobenius elements of the primes
with nonzero slope.

Let `ρ` modulo `ℓ ^ M` be trivial on inertia outside `S₀` and at the elements with the property
`V i`, let `M ≤ N`, and let `φ₀` and its conjugate inverse `φ₀^{-c}` (`idOrConjInv`) act modulo
`ℓ ^ M` as `g₀` and `g₀^{-c}`. Consider the locally constant cocycles `z` for `ρ` in
`(O / ℓ ^ M) ^ n`, unramified outside `S` and obeying the linear relations `L` (`selmerModule`). The
relations `tieRelations {P₀} d i` say `z(γ₀) = 0 = z(γ₀^{-c})` for the tame generator `γ₀` at `P₀`.
Adding them lowers the length by at most `∑ v(det (ρ(g) - 1))`, over `g = g₀, g₀^{-c}` (`relLength`
is the length of the quotient, `v = addVal` the normalised valuation). -/
lemma IsTiedPrimes.relLength_tieRelations_le_sum_addVal_det [ThePrime ℓ] [DVR O]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (i : ι) (h_unr : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1)
    (h_triv_of_V : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M ρ g = 1) (hMN : M ≤ N) {g₀ : Gal(Ω/E)}
    (h_frob_first : ∀ b : Bool, reduceModPow ℓ M ρ (idOrConjInv b (d P₀).1.frob) =
      reduceModPow ℓ M ρ (idOrConjInv b g₀))
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    relLength (selmerModule ρ S L (QuotSpan (ℓ ^ M : O)))
        (selmerModule ρ S (L ∪ tieRelations {P₀} d i) (QuotSpan (ℓ ^ M : O))) ≤
      ∑ b : Bool, addVal O (ρ (idOrConjInv b g₀) - 1).det := by
  have h_geom_sum (α : O) (hα : 0 ∣ α - 1) : (ℓ ^ M : O) ∣ ∑ j ∈ range (ℓ ^ N), α ^ j := by
    obtain rfl : α = 1 := sub_eq_zero.1 (zero_dvd_iff.1 hα)
    simpa using pow_dvd_pow (ℓ : O) hMN
  let K (A : Matrix n n O) : Submodule O (n → QuotSpan (ℓ ^ M : O)) :=
    LinearMap.ker ((A - 1) • 1 : End O (n → QuotSpan (ℓ ^ M : O)))
  let Φ (b : Bool) : Matrix n n O :=
    (1 + 0 : O) • (ρ (idOrConjInv b (d P₀).1.frob)).map (RingHom.id O)
  have h_ker (b : Bool) : K (Φ b) ≤ K (ρ (idOrConjInv b g₀)) := by
    intro u hu
    have h_eq : ρ (idOrConjInv b (d P₀).1.frob) • u = ρ (idOrConjInv b g₀) • u := by
      simpa using map_smul_eq_of_reduceModPow_eq (h_frob_first b) (RingHom.id O) u
    simpa [K, Φ, sub_smul, h_eq] using hu
  calc
    _ ≤ ∑ b : Bool, length O (K (Φ b)) := by
      -- At `y = 0`, where the point of the line is `0`, the two tie maps take their values in the
      -- kernels of `ρ(φ₀) - 1` and `ρ(φ₀^{-c}) - 1`.
      simpa [K, Φ, selmerOnLine_zero] using
        hp.relLength_tied_le_sum_ker hN i h_unr h_triv_of_V (RingHom.id O) h_geom_sum S L
          (singleton_subset_iff.2 hp.first_mem) fun _ ↦ rfl
    _ ≤ ∑ b : Bool, length O (K (ρ (idOrConjInv b g₀))) :=
      sum_le_sum fun b _ ↦ length_mono (h_ker b)
    _ ≤ _ := sum_le_sum fun b _ ↦ length_ker_le_addVal_det _ _

end Line

end New.Selmer

end

end GrhPort2

-- New.Congruences.Selmer.Line
section GrhPort3

/-!
# Restriction to a line

For Selmer data and Stickelberger systems there is an integer `s₀` such that, for each radius `r`
with `0 < r` and `s₀ r < 1` and each large `N`, we find auxiliary primes `𝔮` and, for each datum and
each system, a polynomial `P` in variables `X_𝔮`. At a point `x = (ζ_𝔮 - 1)_𝔮` given by `ℓ ^ N`-th
roots of unity, `v(P(x))` bounds the length of the twisted Selmer group of a datum `T` if it is less
than `β_T + 1`, and `P(x)` is the twisted value of a system. At some point with coordinates of
valuation at least `r`, the valuation of `P` is at most `β + s₀ r`, where `β` is the number of the
datum or system. For a datum this point is taken on the line `X_{𝔮₀} = Y`, `X_𝔮 = s_𝔮 Y`, where `𝔮₀`
is the first prime and the `s_𝔮` are the slopes of the datum at the other primes.

For a datum, `v(P(x))` is bounded by `v(P⁰(y)) + v(P¹(y))` at the point `x` of the line with
`Y = y`. Here `P⁰` is the restriction to the line of a minor for the tied module that is sharp at
`0`, so that `v(P⁰(0)) ≤ β_T`, the polynomial `P¹` bounds the failure to be tied, and `y` is generic
for both.

* `New.Selmer.SelmerDatum.TwistedLengthLe`: a bound for the length of the twisted Selmer group.
* `New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd`,
  `New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le`: the choice of `P⁰`, of `y` and of the
  polynomial `P` of a datum.
* `New.Selmer.IsTorsionLevel`: the power `ℓ ^ M` modulo which the Selmer modules are computed.
* `New.Selmer.TwistPolynomials`, `New.Selmer.exists_twistPolynomials`: the primes, polynomials and
  points.

Letters: for a set of tied primes (`New.Selmer.IsTiedPrimes`), `J` is the set `Q` of all auxiliary
primes, `P₀ ∈ J` is the first prime `𝔮₀`, and `d` attaches to `v ∈ J` a Frobenius element, a tame
generator, the homomorphism `λ_v = (d v).1.character` to `ℤ / ℓ ^ N` and the slopes `(d v).2 i`.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the linear relations `L`. The coefficients `B` are
  `New.QuotSpan a = O / a` or `New.Selmer.DivisibleQuot O = Frac(O) / O`.
* `New.Selmer.SelmerDatum`: a lattice `T` with local conditions and the number `β_T`;
  `New.Selmer.SelmerDatum.tiedSelmer` is its tied Selmer group.
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of class groups `Cl_Q` with a
  norm relation, and the number `β`.
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`;
  `New.CoeffRing.normLength` scales lengths so that `O / ℓ` has length `1`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

section Levels

open Module Submodule Ideal IsDiscreteValuationRing

variable {O : Type} [CommRing O] [DVR O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]

/-- The Selmer group of locally constant cocycles for `ρ` that are unramified outside `S` and obey
`L`, with coefficients in `DivisibleQuot O = Frac(O) / O`, is a torsion module: a member `z` takes
finitely many values, so a common denominator kills it. -/
lemma exists_smul_eq_zero_of_mem_selmerModule (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (z : selmerModule ρ S L (DivisibleQuot O)) :
    ∃ a : O, a ≠ 0 ∧ a • z = 0 := by
  obtain ⟨z, hz⟩ := z
  choose d hd_ne hd using exists_smul_eq_zero_divisibleQuot (O := O)
  obtain ⟨-, -, -, h_const⟩ := mem_selmerModule_iff.1 hz
  -- The product of the denominators `d y` of all coordinates `y` of all values of `z`.
  let a : O := ∏ u ∈ h_const.range_finite.toFinset, ∏ i : n, d (u i)
  have ha : a ≠ 0 := by simp [a, Finset.prod_ne_zero_iff, hd_ne]
  have h_smul (g : Gal(Ω/E)) (i : n) : a • z g i = 0 := by
    obtain ⟨c, hc⟩ : d (z g i) ∣ a :=
      calc d (z g i) ∣ ∏ j : n, d (z g j) := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        _ ∣ a := Finset.dvd_prod_of_mem (fun u : n → DivisibleQuot O ↦ ∏ j : n, d (u j)) (by simp)
    rw [hc, mul_comm, mul_smul, hd, smul_zero]
  exact ⟨a, ha, Subtype.ext (funext₂ h_smul)⟩

/-- Let `O` be a discrete valuation ring with valuation `v = addVal O` and let `a ∈ O` be nonzero.
Consider the Selmer groups of locally constant cocycles for `ρ` that are unramified outside `S` and
obey the relations `L`. If the group with coefficients in `QuotSpan a = O / a` has length less than
`v(a)`, then the group with coefficients in `DivisibleQuot O = Frac(O) / O` is no longer than it,
because `a` kills the second group. -/
lemma length_selmerModule_divisibleQuot_le (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) {a : O} (ha : a ≠ 0)
    (h_lt : length O (selmerModule ρ S L (QuotSpan a)) < addVal O a) :
    length O (selmerModule ρ S L (DivisibleQuot O)) ≤
      length O (selmerModule ρ S L (QuotSpan a)) := by
  rw [← length_torsionBy_selmerModule_divisibleQuot ρ S L ha] at h_lt ⊢
  have h_top : torsionBy O (selmerModule ρ S L (DivisibleQuot O)) a = ⊤ := by_contra fun h_ne ↦
    h_lt.not_ge (addVal_le_length_torsionBy (exists_smul_eq_zero_of_mem_selmerModule ρ S L) h_ne)
  rw [h_top, length_top]

end Levels

open Finset Filter Module MvPolynomial Subalgebra

open scoped NNReal ENNReal NNRat

section Choice

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

namespace SelmerDatum

/-- The Selmer group `Sel_Q(T ψ)` modulo `a` of a Selmer datum `T`, for a character `ψ` with values
in a ring `O'` over `O` (by the map `e`): the cocycles in `T ψ ⊗ O' / a` that vanish at the element
`γ_* = T.γ`, are unramified outside `S ∪ Q ∪ Q̄`, where `S = T.places`, and satisfy the
local conditions of `T`. If `ψ(γ_*) = 1`, each class has exactly one cocycle that vanishes at
`γ_*`. -/
def twistedSelmer {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [Fintype n]
    [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E)) (e : O →+* O')
    (ψ : Gal(Ω/E) →* O') (a : O') : Submodule O' (Gal(Ω/E) → n → QuotSpan a) :=
  selmerModule (twistRep e ψ T.ρ) (unionWithConj T.places Q) (mapRel e '' T.classRelations)
    (QuotSpan a)

/-- The Selmer group `Sel_Q(T ψ)` of a Selmer datum `T` with divisible coefficients, for a character
`ψ` with values in a discrete valuation ring `O'` over `O` (by the map `e`): the cocycles in
`T ψ ⊗ Frac(O') / O'` that vanish at `γ_* = T.γ`, are unramified outside `S ∪ Q ∪ Q̄`,
where `S = T.places`, and satisfy the local conditions of `T`. -/
def divisibleSelmer {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [DVR O']
    [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E))
    (e : O →+* O') (ψ : Gal(Ω/E) →* O') : Submodule O' (Gal(Ω/E) → n → DivisibleQuot O') :=
  selmerModule (twistRep e ψ T.ρ) (unionWithConj T.places Q) (mapRel e '' T.classRelations)
    (DivisibleQuot O')

/-- The length over `O'` of the Selmer group `Sel_Q(T ψ)` with coefficients in `Frac(O') / O'`. -/
def divisibleLength {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [DVR O']
    [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E))
    (e : O →+* O') (ψ : Gal(Ω/E) →* O') : ℕ∞ :=
  length O' (T.divisibleSelmer Q e ψ)

/-- For all large coefficient rings `O' ⊇ O`, the character `ψ` has values in `O'` and the group
`Sel_Q(T ψ)` with coefficients in `Frac(O') / O'` has length at most `b`, normalised by
`len O' / ℓ = 1`. -/
def TwistedLengthLe {O : CoeffRing ℓ} {n : Type} [Fintype n] [DecidableEq n]
    (T : SelmerDatum ℓ S₀ g₀ O.val n) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (b : ℝ≥0∞) : Prop :=
  ∀ᶠ O' : CoeffRing ℓ in atTop, ∃ hO : O ≤ O', ∃ ψ' : Gal(Ω/E) →* O'.val,
    (∀ g : Gal(Ω/E), (ψ' g : PadicAlgCl ℓ) = ψ g) ∧
    O'.normLength (T.divisibleLength Q (inclusion hO).toRingHom ψ') ≤ b

/-- A bound for the length of the twisted Selmer group may be weakened. -/
lemma TwistedLengthLe.mono {O : CoeffRing ℓ} {n : Type} [Fintype n] [DecidableEq n]
    {T : SelmerDatum ℓ S₀ g₀ O.val n} {Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl ℓ}
    {b b' : ℝ≥0∞} (h : T.TwistedLengthLe Q ψ b) (hb : b ≤ b') : T.TwistedLengthLe Q ψ b' := by
  filter_upwards [h] with O' ⟨hO, ψ', hψ', h_le⟩ using ⟨hO, ψ', hψ', h_le.trans hb⟩

end SelmerDatum

open IsDiscreteValuationRing Polynomial

open scoped Classical in
/-- Let `d` attach to each prime `w` a tame generator `γ_w` and a Frobenius element `φ_w` (first
component) and slopes `s` indexed by `ι` (second component). The ties `z(γ_w) = s • z(φ_w)` with the
slopes of index `i`, as relations by `n × n` matrices, at the primes of `I ∪ I'` are the ties at
the primes of `I` together with those at the primes of `I'`. -/
lemma tieRelations_union {O n ι : Type} [CommRing O] [Fintype n] [DecidableEq n] {q : ℕ}
    (I I' : Finset (FinPlace E)) (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) :
    tieRelations (n := n) (I ∪ I') d i = tieRelations I d i ∪ tieRelations I' d i := by
  ext f
  simp only [tieRelations, Set.mem_union, Set.mem_range, Prod.exists, Subtype.exists, mem_union,
    exists_prop, or_and_right, exists_or]

/-- The polynomial `P` bounds the length of `Sel(x)`, the Selmer module modulo `ℓ ^ M` of the twist
of `ρ` by `ψ_x(g) = ∏ (1 + x_j) ^ (h_j g)`: we have `len Sel(x) ≤ v(P(x))` at all points `x` over
all discrete valuation rings of characteristic zero over `O`, not only where `ψ_x` is a
character. -/
def BoundsSelmer (ℓ : ℕ) {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {O n σ : Type} [CommRing O] [Fintype n] [DecidableEq n] [Fintype σ] {q : ℕ} (M : ℕ)
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) →* Matrix n n O)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (P : MvPolynomial σ O) : Prop :=
  ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O'),
    length O' (selmerAtPoint ℓ M h ρ S L e x) ≤ addVal O' (P.eval₂ e x)

/-- The restriction of a polynomial to the line `X_j = a_j Y`. -/
def restrictToLine {O σ : Type} [CommRing O] (a : σ → O) (P : MvPolynomial σ O) : O[X] :=
  MvPolynomial.aeval (fun j : σ ↦ Polynomial.C (a j) * Polynomial.X) P

/-- The value at `y` of the restriction of `P` to the line `X_j = a_j Y` is the value of `P` at the
point `(a_j y)_j`, with coefficients mapped by `e`. -/
lemma eval₂_restrictToLine {O O' σ : Type} [CommRing O] [CommRing O'] (a : σ → O)
    (P : MvPolynomial σ O) (e : O →+* O') (y : O') :
    (restrictToLine a P).eval₂ e y = P.eval₂ e fun j : σ ↦ e (a j) * y := by
  induction P using MvPolynomial.induction_on <;> simp_all [restrictToLine]

/-- Let `d` attach a Frobenius element `φ_v` to each prime `v`, and let `P¹ = tiePolynomial ρ I d`
be the product of the polynomials `det ((1 + Y) ρ(g) - 1)` over `g = φ_v` and its conjugate inverse
`g = φ_v^{-c}` for `v ∈ I`. If `2 n #I ≤ s₀`, where `n` is the rank of `ρ`, then the Gauss valuation
of radius `r` satisfies `v_r(P¹) ≤ s₀ r`, because each of the `2 #I` factors has a unit coefficient
in degree `n`. -/
lemma gaussVal_tiePolynomial_le {O n ι : Type} [CommRing O] [Fintype n] [DecidableEq n] {q : ℕ}
    (ρ : Gal(Ω/E) →* Matrix n n O) (I : Finset (FinPlace E))
    (d : FinPlace E → AuxPrimeData E q × (ι → O)) (f : O →+* intQpBar ℓ) (r : ℚ≥0) {s₀ : ℕ}
    (hs₀ : 2 * Fintype.card n * #I ≤ s₀) :
    gaussVal r ((tiePolynomial ρ I d).map f) ≤ s₀ * (r : ℝ≥0) := by
  have h_factor (g : Gal(Ω/E)) :
      gaussVal r ((shiftedDet (ρ g)).map f) ≤ (r : ℝ≥0) * (Fintype.card n : ℝ≥0∞) := by
    refine gaussVal_le_of_isUnit_coeff ?_
    rw [Polynomial.coeff_map, coeff_shiftedDet_card]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit g).map ρ)).map f
  -- The Frobenius element at the prime `v` of `I`, or its conjugate inverse.
  let φ : I × Bool → Gal(Ω/E) := fun (v, b) ↦ idOrConjInv b (d v).1.frob
  have h_prod : tiePolynomial ρ I d = ∏ p : I × Bool, shiftedDet (ρ (φ p)) := rfl
  calc gaussVal r ((tiePolynomial ρ I d).map f)
    _ ≤ ∑ _p : I × Bool, (r : ℝ≥0) * (Fintype.card n : ℝ≥0∞) := by
      rw [h_prod, Polynomial.map_prod, gaussVal_prod]
      exact sum_le_sum fun p _ ↦ h_factor (φ p)
    _ = (2 * Fintype.card n * #I : ℕ) * (r : ℝ≥0) := by simp [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ s₀ * (r : ℝ≥0) := by gcongr

omit [NumberField.IsCMField E] in
/-- Let `λ_j = lam j` be homomorphisms to `ℤ / q` and `ζ_j` be `q`-th roots of unity. The twist of
`ρ` by the character `g ↦ ∏ ζ_j ^ (λ_j g)` is the twist by the value of
`ψ_X(g) = ∏ (1 + X_j) ^ (λ_j g)` at the point `x = (ζ_j - 1)_j`. -/
lemma coe_twistRep_pointChar {O O' n σ : Type} [CommRing O] [CommRing O'] [Fintype n]
    [DecidableEq n] [Fintype σ] {q : ℕ} [NeZero q] (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q))
    {ζ : σ → O'} (hζ : ∀ j : σ, ζ j ^ q = 1) (e : O →+* O') (ρ : Gal(Ω/E) →* Matrix n n O) :
    ⇑(twistRep e (pointChar lam ζ hζ) ρ) = pointTwist lam (fun j : σ ↦ ζ j - 1) e ρ := by
  ext1 g
  simp [twistRep, pointTwist, eval_universalChar]

namespace SelmerDatum

variable {ι n : Type} [Fintype n] [DecidableEq n] {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {J : Finset (FinPlace E)} {M N s₀ : ℕ} {P₀ : FinPlace E} {r : ℚ≥0}

/-- The action on the lattice of a Selmer datum `T`, reduced modulo `ℓ ^ M`, is trivial on the
inertia groups above the places outside `S₀`. -/
lemma reduceModPow_eq_one {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove S₀ᶜ) :
    reduceModPow ℓ M T.ρ g = 1 := by
  obtain ⟨v, hv, hg_v⟩ := hg
  simp [reduceModPow, T.unramified g ⟨v, fun h_mem ↦ hv (T.subset h_mem), hg_v⟩]

open scoped Classical in
/-- Let `J` be a set of tied primes (`IsTiedPrimes`): auxiliary primes with a first prime `P₀ ∈ J`,
whose Frobenius element `(d P₀).1.frob` lies in `W`, and with Frobenius elements `φ_w`, tame
generators `γ_w` and slopes given by `d`. Let `M < N`. Suppose that the elements with the property
`V i` act trivially on `T` modulo `ℓ ^ M`, and that the Frobenius element of `P₀` and its conjugate
inverse act modulo `ℓ ^ M` as `g₀` and `g₀^{-c}` (`idOrConjInv`). If the Selmer group modulo `ℓ ^ M`
tied at all primes of `J` has length at most `globalTerm + placesTerm`, then the group tied only at
the primes other than `P₀` has length at most `β_T = globalTerm + placesTerm + firstPrimeTerm`. -/
lemma length_tiedSelmer_erase_le {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    (h_primes : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hMN : M < N) (i : ι)
    (hV : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M T.ρ g = 1)
    (h_first : ∀ b : Bool, reduceModPow ℓ M T.ρ (idOrConjInv b (d P₀).1.frob) =
      reduceModPow ℓ M T.ρ (idOrConjInv b g₀))
    (h_tied : length O (T.tiedSelmer J J d i (ℓ ^ M)) ≤ T.globalTerm + T.placesTerm) :
    length O (T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)) ≤ T.β := by
  let Z := T.tiedSelmer J J d i (ℓ ^ M)
  let Z₀ := T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)
  -- Dropping the ties at `P₀` and its conjugate costs at most `T.firstPrimeTerm`.
  have h_release : relLength Z₀ Z ≤ T.firstPrimeTerm := by
    have h_ties : tieRelations (n := n) J d i =
        tieRelations (J.erase P₀) d i ∪ tieRelations {P₀} d i := by
      rw [← tieRelations_union, union_comm, ← insert_eq, insert_erase h_primes.first_mem]
    simp only [Z₀, Z, tiedSelmer, h_ties, ← Set.union_assoc]
    exact h_primes.relLength_tieRelations_le_sum_addVal_det (Nat.ne_zero_of_lt hMN) i
      (fun _ hg ↦ T.reduceModPow_eq_one hg) hV hMN.le h_first (unionWithConj T.places J)
      (T.classRelations ∪ tieRelations (J.erase P₀) d i)
  calc length O Z₀
    _ = relLength Z₀ Z + length O ↥(Z₀ ⊓ Z) := (relLength_add_length_inf Z₀ Z).symm
    _ ≤ T.firstPrimeTerm + (T.globalTerm + T.placesTerm) :=
      add_le_add h_release ((length_mono inf_le_right).trans h_tied)
    _ = T.β := by rw [β, localTerms, add_comm, add_assoc]

open scoped Classical in
/-- Let `O` be the ring of integers of a finite extension of `ℚ_ℓ` and `T` a Selmer datum: a lattice
`O ^ n` with an action `ρ` of `Gal(Ω/E)`, unramified outside `T.places ⊆ S₀`, with the relations
`T.classRelations`. Its number `β_T = T.β` is the sum of a global term, local terms at `T.places`
and a term for the element `g₀`. Let `J` be a set of auxiliary primes with first prime `P₀`
(`IsTiedPrimes`), where `d` gives each `v ∈ J` a Frobenius element `φ_v`, a tame generator `γ_v`, a
character to `ℤ / ℓ ^ N` and the slope `s_v = (d v).2 i` for the index `i` of `T`. A cocycle `z` is
tied at `v` if `z(γ_v) = s_v • z(φ_v)`, and likewise at the conjugate prime. Let `T` modulo `ℓ ^ M`
be trivial at the elements with the property `V i`, and let `N ≠ 0`, `r ≤ 1` and `M ≤ N r`. Suppose
that the Selmer group of `T` modulo `ℓ ^ M` that is tied at the primes of `J` other than `P₀` has
length at most `β_T`. Then there is a polynomial `P⁰ = lineBound` with `v(P⁰(0)) ≤ β_T` and the
following property. Let `e : O → O'` be a discrete valuation ring of characteristic zero over `O`
with a map `f` to `ℤ̄_ℓ = intQpBar ℓ` that reflects divisibility, let `y ∈ O'` with
`ellVal (f y) ≥ r`, and let `x = (a_v y)_{v ∈ J}`, where `a = lineDirection P₀ J d i` has
`a_{P₀} = 1` and `a_v = s_v` otherwise. Then some polynomial `P` bounds the length of the Selmer
module of the characters `(d v).1.character` at all points (`BoundsSelmer`), and `P(x)` divides
`P⁰(y) P¹(y)` in `ℤ̄_ℓ`. Here `P¹ = tiePolynomial` is the product of the `det ((1 + Y) ρ(g) - 1)`
over the Frobenius elements `g = φ_v` of the primes `v` of `J` other than `P₀` and their conjugate
inverses. -/
lemma exists_boundsSelmer_and_eval_dvd {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    (h_primes : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN₀ : N ≠ 0) (i : ι)
    (hV : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M T.ρ g = 1)
    (h_tied : length O (T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)) ≤ T.β) (hr : r ≤ 1)
    (hN : M ≤ N * r) :
    ∃ lineBound : O[X], addVal O (lineBound.coeff 0) ≤ T.β ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (f : O' →+* intQpBar ℓ)
        (y : O') (_hf_reflects : ∀ z z' : O', f z ∣ f z' → z ∣ z')
        (_hy_val : (r : ℝ≥0) ≤ ellVal (f y).val),
        ∃ P : MvPolynomial J O,
          BoundsSelmer ℓ M (fun v : J ↦ (d v).1.character) T.ρ (unionWithConj T.places J)
            T.classRelations P ∧
          MvPolynomial.eval (fun v : J ↦ f.comp e (lineDirection P₀ J d i v) * f y)
              (P.map (f.comp e)) ∣
            (lineBound.map (f.comp e)).eval (f y) *
              ((tiePolynomial T.ρ (J.erase P₀) d).map (f.comp e)).eval (f y) := by
  let lam (v : J) : Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N)) := (d v).1.character
  let S : Set (FinPlace E) := unionWithConj T.places J
  let L₀ : Set (Gal(Ω/E) →₀ Matrix n n O) := T.classRelations ∪ tieRelations (J.erase P₀) d i
  let a : J → O := lineDirection P₀ J d i
  have h_lam (v : J) : IsLocallyConstant (lam v) :=
    (h_primes.isAuxPrimeDataAt v v.2).isLocallyConstant
  -- A polynomial `G` for the tied module that is sharp at `0`; `P⁰` is its restriction to the line.
  obtain ⟨G, hG_sharp, hG_bound⟩ : ∃ G : MvPolynomial J O,
      addVal O (G.eval₂ (.id O) fun _ ↦ 0) =
        length O (selmerAtPoint ℓ M lam T.ρ S L₀ (.id O) fun _ ↦ 0) ∧
      BoundsSelmer ℓ M lam T.ρ S L₀ G :=
    exists_sharp_polynomial h_lam (T.isLocallyConstant M) (finite_toSet _) L₀ (.id O) fun _ ↦ 0
  refine ⟨restrictToLine a G, ?_, fun O' _ _ _ e f y hf_reflects hy_val ↦ ?_⟩
  · have h_zero : (restrictToLine a G).coeff 0 = G.eval₂ (.id O) fun _ ↦ 0 := by
      simpa using eval₂_restrictToLine a G (.id O) 0
    rwa [h_zero, hG_sharp, selmerAtPoint_zero]
  -- A polynomial `P` for the module without ties that is sharp at the point `x` of the line.
  let x (v : J) : O' := e (a v) * y
  let Sel (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
      Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) := selmerAtPoint ℓ M lam T.ρ S L e x
  obtain ⟨P, hP_sharp, hP_bound⟩ : ∃ P : MvPolynomial J O,
      addVal O' (P.eval₂ e x) = length O' (Sel T.classRelations) ∧
      BoundsSelmer ℓ M lam T.ρ S T.classRelations P :=
    exists_sharp_polynomial h_lam (T.isLocallyConstant M) (finite_toSet _) T.classRelations e x
  have h_norm (α : O') (hα : y ∣ α - 1) : (ℓ ^ M : O') ∣ ∑ j ∈ range (ℓ ^ N), α ^ j :=
    pow_dvd_geom_sum f hf_reflects hr hN (hy_val.trans (dvd_iff_ellVal_le.1 (map_dvd f hα)))
  have h_untie : relLength (Sel T.classRelations) (Sel L₀) ≤
      addVal O' ((tiePolynomial T.ρ (J.erase P₀) d).eval₂ e y) :=
    h_primes.relLength_tied_le hN₀ i (fun _ ↦ T.reduceModPow_eq_one) hV e h_norm S T.classRelations
  have h_dvd : P.eval₂ e x ∣
      (restrictToLine a G).eval₂ e y * (tiePolynomial T.ρ (J.erase P₀) d).eval₂ e y := by
    rw [← addVal_le_iff_dvd, addVal_mul, eval₂_restrictToLine, hP_sharp,
      ← relLength_add_length_inf (Sel T.classRelations) (Sel L₀), add_comm]
    exact add_le_add ((length_mono inf_le_right).trans (hG_bound O' e x)) h_untie
  -- The claim is the image of `h_dvd` under `f`.
  refine ⟨P, hP_bound, ?_⟩
  simpa only [map_mul, Polynomial.hom_eval₂, MvPolynomial.eval₂_comp_left, Polynomial.eval_map,
    MvPolynomial.eval_map, Function.comp_def, RingHom.comp_apply, x, a] using map_dvd f h_dvd

/-- Let `P` bound, at all points `x`, the length of the Selmer module `Sel(x)` modulo `ℓ ^ M` of the
twist of `T` at `x`, unramified outside `S ∪ J ∪ J̄` and with the relations `T.classRelations`
(`BoundsSelmer`), for characters `λ_v = lam v` to `ℤ / q`. Let `e : O → O'` be a ring map to a
discrete valuation ring `O'` of characteristic zero, with valuation `v = addVal O'`, and let the
`ζ_v ∈ O'` be `q`-th roots of unity. At `x = (ζ_v - 1)_v` the module `Sel(x)` is the Selmer group
`Sel_J(T ψ)` modulo `ℓ ^ M` for `ψ = ∏ ζ_v ^ λ_v` (`pointChar`). So if `v(P(x)) < v(ℓ ^ M)`, where
`P(x)` is `P` evaluated through `e`, then `v(P(x))` bounds the length of `Sel_J(T ψ)` with
coefficients in `Frac(O') / O'` (`divisibleLength`). -/
lemma divisibleLength_pointChar_le {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {σ O' : Type} [Fintype σ] [CommRing O'] [DVR O'] [CharZero O']
    {q : ℕ} [NeZero q] {lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {P : MvPolynomial σ O}
    (hP : BoundsSelmer ℓ M lam T.ρ (unionWithConj T.places J) T.classRelations P) (e : O →+* O')
    {ζ : σ → O'} (hζ : ∀ v : σ, ζ v ^ q = 1)
    (h_lt : addVal O' (P.eval₂ e fun v : σ ↦ ζ v - 1) < addVal O' (ℓ ^ M)) :
    T.divisibleLength J e (pointChar lam ζ hζ) ≤
      addVal O' (P.eval₂ e fun v : σ ↦ ζ v - 1) := by
  have h_level : length O' (T.twistedSelmer J e (pointChar lam ζ hζ) (ℓ ^ M)) ≤
      addVal O' (P.eval₂ e fun v ↦ ζ v - 1) := by
    rw [twistedSelmer, coe_twistRep_pointChar]
    exact hP O' e _
  rw [twistedSelmer] at h_level
  exact (length_selmerModule_divisibleQuot_le _ _ _ (NeZero.ne _)
    (h_level.trans_lt h_lt)).trans h_level

open scoped Classical in
/-- The choice of the polynomial `P` of a Selmer datum `T` over a coefficient ring `O`, the ring of
integers of a finite Galois extension of `ℚ_ℓ`, included in `ℤ̄_ℓ` by `O.toIntQpBar`. The datum is
a lattice `O ^ n` with Galois action, unramified outside `T.places ⊆ S₀`, with the relations
`T.classRelations` (local conditions above `ℓ` and vanishing at `T.γ`); `β_T = T.β` is the sum of a
global term, local terms at `T.places` and a term for the element `g₀`. Let `J` be a set of
auxiliary primes with first prime `P₀` (`IsTiedPrimes`), where `d` gives each `w ∈ J` a Frobenius
element `φ_w`, a tame generator `γ_w`, a character to `ℤ / ℓ ^ N` and the slope `s_w = (d w).2 i`
for the index `i` of `T`; a cocycle `z` is tied at `w` if `z(γ_w) = s_w • z(φ_w)`, and likewise at
the conjugate prime. Let `T` modulo `ℓ ^ M` be trivial at the elements with the property `V i`, and
let `N ≠ 0`, `2 rank(T) #J ≤ s₀`, `r ≤ 1` and `M ≤ N r`. If the Selmer group modulo `ℓ ^ M` that is
tied at the primes of `J` other than `P₀` has length at most `β_T`, then some `P` bounds the length
of the Selmer module of these characters at all points (`BoundsSelmer`), and
`v(P(x₀)) ≤ β_T + s₀ r` at a point `x₀` over `ℤ̄_ℓ` whose coordinates have valuation at least `r`.
Here `v = ellVal` has `v(ℓ) = 1`, and `normLength` multiplies the length `β_T` by the valuation of a
uniformiser of `O`. -/
theorem exists_boundsSelmer_ellVal_eval_le {O : CoeffRing ℓ} (T : SelmerDatum ℓ S₀ g₀ O.val n)
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O.val)}
    (h_primes : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN₀ : N ≠ 0) (i : ι)
    (hV : ∀ g : Gal(Ω/E), V i g → reduceModPow ℓ M T.ρ g = 1)
    (h_tied : length O.val (T.tiedSelmer J (J.erase P₀) d i (ℓ ^ M)) ≤ T.β)
    (hs₀ : 2 * Fintype.card n * #J ≤ s₀) (hr : r ≤ 1) (hN : M ≤ N * r) :
    ∃ (P : MvPolynomial J O.val) (x₀ : J → intQpBar ℓ),
      (∀ v : J, (r : ℝ≥0) ≤ ellVal (x₀ v).val) ∧
      ellVal (MvPolynomial.eval x₀ (P.map O.toIntQpBar)).val ≤
        O.normLength T.β + s₀ * (r : ℝ≥0) ∧
      BoundsSelmer ℓ M (fun v : J ↦ (d v).1.character) T.ρ (unionWithConj T.places J)
        T.classRelations P := by
  -- Take `x₀` on the line at a parameter `y` that is generic for `p₀ = P⁰` and `p₁ = P¹`: they
  -- attain their Gauss valuations of radius `r` at `y`. Then `v(P(x₀)) ≤ v_r(P⁰) + v_r(P¹)`.
  obtain ⟨lineBound, h_coeff_zero, h_bound_dvd⟩ :=
    T.exists_boundsSelmer_and_eval_dvd h_primes hN₀ i hV h_tied hr hN
  set p₀ : (intQpBar ℓ)[X] := lineBound.map O.toIntQpBar with hp₀
  set p₁ : (intQpBar ℓ)[X] := (tiePolynomial T.ρ (J.erase P₀) d).map O.toIntQpBar with hp₁
  have h_zero : ellVal (p₀.eval 0).val ≤ O.normLength T.β := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hp₀, Polynomial.coeff_map, CoeffRing.coe_toIntQpBar,
      ← CoeffRing.normLength_addVal]
    exact CoeffRing.normLength_mono h_coeff_zero
  have h_tie : gaussVal r p₁ ≤ s₀ * (r : ℝ≥0) :=
    gaussVal_tiePolynomial_le T.ρ _ d O.toIntQpBar r
      ((Nat.mul_le_mul_left _ card_erase_le).trans hs₀)
  obtain ⟨y, hy, h_generic⟩ := exists_forall_ellVal_eval_eq_gaussVal r ![p₀, p₁]
  have hy₀ : ellVal (p₀.eval y).val = gaussVal r p₀ := h_generic 0
  have hy₁ : ellVal (p₁.eval y).val = gaussVal r p₁ := h_generic 1
  obtain ⟨O', hO, hy_mem⟩ := ((eventually_ge_atTop O).and (CoeffRing.eventually_mem y.2)).exists
  let y' : O'.val := ⟨y, hy_mem⟩
  have hy' : O'.toIntQpBar y' = y := rfl
  let x₀ (v : J) : intQpBar ℓ := O.toIntQpBar (lineDirection P₀ J d i v) * y
  obtain ⟨P, hP, h_dvd⟩ : ∃ P : MvPolynomial J O.val,
      BoundsSelmer ℓ M (fun v : J ↦ (d v).1.character) T.ρ (unionWithConj T.places J)
        T.classRelations P ∧
      MvPolynomial.eval x₀ (P.map O.toIntQpBar) ∣ p₀.eval y * p₁.eval y := by
    simpa only [CoeffRing.toIntQpBar_comp_inclusion, hy', ← hp₀, ← hp₁] using h_bound_dvd O'.val
      (inclusion hO).toRingHom O'.toIntQpBar y' O'.dvd_of_toIntQpBar_dvd (by rwa [hy'])
  refine ⟨P, x₀, fun v ↦ hy.trans (dvd_iff_ellVal_le.1 (dvd_mul_left y _)), ?_, hP⟩
  calc
    _ ≤ ellVal (p₀.eval y).val + ellVal (p₁.eval y).val := by
      simpa only [ellVal_val_mul] using dvd_iff_ellVal_le.1 h_dvd
    _ = gaussVal r p₀ + gaussVal r p₁ := by rw [hy₀, hy₁]
    _ ≤ O.normLength T.β + s₀ * (r : ℝ≥0) :=
      add_le_add ((gaussVal_le_eval_zero p₀).trans h_zero) h_tie

/-- Let `T` be a Selmer datum over a coefficient ring `O`, for the set `S₀` of places and the
element `g₀`: a lattice with Galois action, unramified outside `S = T.places ⊆ S₀`. Let `P` bound,
at all points, the length of the Selmer module modulo `ℓ ^ M` of the twist of `T` by the characters
`λ_v = lam v` to `ℤ / q`, unramified outside `S ∪ J ∪ J̄` and with the relations `T.classRelations`,
the local conditions above `ℓ` and vanishing at `T.γ` (`BoundsSelmer`). Let the `ζ_v ∈ ℤ̄_ℓ` be
`q`-th roots of unity, `x = (ζ_v - 1)_v` and `ψ = ∏ ζ_v ^ λ_v` (`pointChar`). If `v(P(x)) < M`,
where `v = ellVal` has `v(ℓ) = 1`, then over all large coefficient rings the normalised length of
`Sel_J(T ψ)` with divisible coefficients is at most `v(P(x))` (`TwistedLengthLe`). -/
lemma twistedLengthLe_pointChar {O : CoeffRing ℓ} (T : SelmerDatum ℓ S₀ g₀ O.val n)
    {σ : Type} [Fintype σ] {q : ℕ} [NeZero q]
    {lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {P : MvPolynomial σ O.val}
    (hP : BoundsSelmer ℓ M lam T.ρ (unionWithConj T.places J) T.classRelations P)
    (ζ : σ → intQpBar ℓ) (hζ : ∀ v : σ, (ζ v : PadicAlgCl ℓ) ^ q = 1)
    (h_lt : ellVal (MvPolynomial.eval (fun v : σ ↦ ζ v - 1) (P.map O.toIntQpBar)).val < M) :
    T.TwistedLengthLe J (pointChar lam (fun v : σ ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      (ellVal (MvPolynomial.eval (fun v : σ ↦ ζ v - 1) (P.map O.toIntQpBar)).val) := by
  filter_upwards [eventually_ge_atTop O, CoeffRing.eventually_exists_toIntQpBar_eq ζ]
    with O' hO ⟨ζ', hζ'⟩
  obtain rfl : (fun v ↦ O'.toIntQpBar (ζ' v)) = ζ := funext hζ'
  have hζ'_pow (v : σ) : ζ' v ^ q = 1 := Subtype.ext (by simpa using hζ v)
  let value : O'.val := P.eval₂ (inclusion hO).toRingHom fun v ↦ ζ' v - 1
  have h_val : O'.normLength (addVal O'.val value) =
      ellVal (MvPolynomial.eval (fun v ↦ O'.toIntQpBar (ζ' v) - 1) (P.map O.toIntQpBar)).val := by
    simp only [value, CoeffRing.normLength_addVal_eval₂ hO, map_sub, map_one]
  have h_level : O'.normLength (addVal O'.val (ℓ ^ M)) = M := by simp
  have h_lt' : addVal O'.val value < addVal O'.val (ℓ ^ M) :=
    (CoeffRing.normLength_mono (O := O')).reflect_lt (by rwa [h_val, h_level])
  have h_len : T.divisibleLength J (inclusion hO).toRingHom (pointChar lam ζ' hζ'_pow) ≤
      addVal O'.val value :=
    T.divisibleLength_pointChar_le hP _ hζ'_pow h_lt'
  -- The character with values in `O'` has the given values in `ℚ̄_ℓ`.
  exact ⟨hO, pointChar lam ζ' hζ'_pow, fun g ↦ by simp,
    (CoeffRing.normLength_mono h_len).trans_eq h_val⟩

end SelmerDatum

end Choice

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

/-- For `g` near `g₀`, the element `g` (for `b = true`) or its conjugate inverse `g^{-c}` (for
`b = false`) acts on the lattice of a Selmer datum `T` modulo `ℓ ^ M` as `g₀` or `g₀^{-c}` does. -/
lemma SelmerDatum.eventually_reduceModPow_idOrConjInv_eq {O n : Type} [CommRing O]
    [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (M : ℕ)
    (b : Bool) :
    ∀ᶠ g : Gal(Ω/E) in nhds g₀,
      reduceModPow ℓ M T.ρ (idOrConjInv b g) = reduceModPow ℓ M T.ρ (idOrConjInv b g₀) := by
  have h_cont : Continuous (idOrConjInv b : Gal(Ω/E) → Gal(Ω/E)) := by
    cases b
    exacts [continuous_conjGal.inv, continuous_id]
  exact ((T.isLocallyConstant M).comp_continuous h_cont).eventually_eq g₀

variable {ι κ : Type} {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  {O : CoeffRing ℓ}

/-- `ℓ ^ M` is a suitable level of torsion for the Selmer data `T i`: the exponent `M` exceeds the
normalised numbers `β_T` by more than `1`, and the residue field of `O` is large. -/
structure IsTorsionLevel (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)) (M : ℕ) : Prop where
  /-- `M > β_T + 1` for each datum, with `β_T` scaled so that `O / ℓ` has length `1`. -/
  β_lt (i : ι) : O.normLength (T i).β + 1 < M
  /-- The residue field has more than `2 rank(T i) len(O / ℓ ^ M) + 1` elements, which leaves room
  for the choice of slopes. -/
  lt_card_residueField (i : ι) :
    2 * Fintype.card (n i) * IsDiscreteValuationRing.addVal O.val (ℓ ^ M) + 1 <
      Nat.card (IsLocalRing.ResidueField O.val)

/-- Auxiliary primes, homomorphisms to `ℤ / ℓ ^ N`, and polynomials with points for Selmer data
`T i` and Stickelberger systems `Y k`, for an integer `s₀` and a radius `r`. Valuations are those
of `ellVal`, with `v(ℓ) = 1`. -/
structure TwistPolynomials (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) (s₀ : ℕ) (r : ℚ≥0) (N : ℕ) where
  /-- The set `Q` of primes. -/
  auxPrimes : Finset (FinPlace E)
  /-- `Q` is auxiliary for `S₀`. -/
  auxiliary : IsAuxiliary S₀ auxPrimes
  /-- `Q` has at most `s₀ / 2` primes. -/
  two_mul_card_le : 2 * #auxPrimes ≤ s₀
  /-- The homomorphisms `λ_𝔮` to `ℤ / ℓ ^ N`, one for each prime `𝔮` of `Q`. -/
  primeChar : auxPrimes → Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N))
  /-- `λ_𝔮` is continuous and `λ_𝔮(Art y) = η(y / ȳ)` for an idele class character `η` of tame
  level `𝔮` that is trivial above `ℓ`. So it is anticyclotomic, unramified outside `𝔮` and `𝔮̄`, and
  zero on the decomposition groups above `ℓ`. -/
  isFromU1_primeChar (v : auxPrimes) : IsFromU1 (placesDividing E ℓ) {v.val} (primeChar v)
  /-- `λ_𝔮` is onto on inertia at `𝔮`. -/
  exists_eq_ofAdd_one (v : auxPrimes) : ∃ g ∈ inertiaAbove {v.val},
    primeChar v g = Multiplicative.ofAdd 1
  /-- The polynomials of the data. -/
  datumPoly : ι → MvPolynomial auxPrimes (intQpBar ℓ)
  /-- The polynomials of the systems. -/
  systemPoly : κ → MvPolynomial auxPrimes (intQpBar ℓ)
  /-- The points of the data. -/
  datumPoint : ι → auxPrimes → intQpBar ℓ
  /-- The points of the systems. -/
  systemPoint : κ → auxPrimes → intQpBar ℓ
  /-- The coordinates of the point of a datum have valuation at least `r`. -/
  le_ellVal_datumPoint (i : ι) (v : auxPrimes) : (r : ℝ≥0) ≤ ellVal (datumPoint i v).val
  /-- The coordinates of the point of a system have valuation at least `r`. -/
  le_ellVal_systemPoint (k : κ) (v : auxPrimes) : (r : ℝ≥0) ≤ ellVal (systemPoint k v).val
  /-- At the point of a datum, `v(P) ≤ β_T + s₀ r`. -/
  ellVal_datumPoly_le (i : ι) :
    ellVal (eval (datumPoint i) (datumPoly i)).val ≤ O.normLength (T i).β + s₀ * (r : ℝ≥0)
  /-- At the point of a system, `v(P) ≤ β + s₀ r`. -/
  ellVal_systemPoly_le (k : κ) :
    ellVal (eval (systemPoint k) (systemPoly k)).val ≤ (Y k).β + s₀ * (r : ℝ≥0)
  /-- For `ℓ ^ N`-th roots of unity `ζ_𝔮`, `ψ = ∏ ζ_𝔮 ^ λ_𝔮` and `x = (ζ_𝔮 - 1)_𝔮`, the value of `ψ`
  at the element `Θ_Q` of a system is `P(x)`. -/
  groupRingEval_eq_eval (ζ : auxPrimes → intQpBar ℓ)
    (hζ : ∀ v : auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (k : κ) :
    groupRingEval (pointChar primeChar (fun v : auxPrimes ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      ((Y k).element auxPrimes) =
      (eval (fun v : auxPrimes ↦ ζ v - 1) (systemPoly k) : intQpBar ℓ)
  /-- For the same `ψ` and `x`, the group `Sel_Q(T ψ)` has length at most `v(P(x))` if
  `v(P(x)) < β_T + 1`. -/
  length_le (ζ : auxPrimes → intQpBar ℓ) (hζ : ∀ v : auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (i : ι)
    (h_lt : ellVal (eval (fun v : auxPrimes ↦ ζ v - 1) (datumPoly i)).val <
      O.normLength (T i).β + 1) :
    (T i).TwistedLengthLe auxPrimes
      (pointChar primeChar (fun v : auxPrimes ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      (ellVal (eval (fun v : auxPrimes ↦ ζ v - 1) (datumPoly i)).val)

/-- Let `T i` be Selmer data over a coefficient ring `O` and `Y k` Stickelberger systems. Let `J` be
a set of tied auxiliary primes with elements and slopes given by `d` and with a first prime `P₀`
whose Frobenius element lies in the set `W`, otherwise unused (`IsTiedPrimes`); where the slope for
`T i` is nonzero, the Frobenius element and its conjugate inverse act trivially on `T i` modulo
`ℓ ^ M`. Let the Selmer group of each `T i` modulo `ℓ ^ M` tied at all primes of `J` (`tiedSelmer`)
have length at most `globalTerm + placesTerm`, the global term of `T i` plus its local terms at the
places of `(T i).places` prime to `ℓ`; adding the term for `g₀` gives the number `β` of `T i`. Let
the Frobenius element `φ = (d P₀).1.frob` of `P₀` and its conjugate inverse act on each `T i` modulo
`ℓ ^ M` as `g₀` and its conjugate inverse do, and let `ϑ(φ) ≡ ϑ(g₀)` modulo `ℓ ^ M'` for the
character `ϑ = twistChar` of each `Y k`. Let `M > O.normLength β + 1` for each `T i` and
`M' > β + 1` for each `Y k`, where `β = v(1(Θ_∅)) + 2 m v(ϑ(g₀) - 1)`, `1(Θ_∅)` is the value of the
trivial character at the element `(Y k).element ∅` and `m` is the length of the list
`(Y k).exponents`. Let `c ≥ 1` bound the ranks of the `T i` and the lengths `m`, and let `s₀ ≥ 1`,
`2 c #J ≤ s₀`, `s₀ r < 1`, `M < N` and `M, M' ≤ N r`. Then `TwistPolynomials` is inhabited: there
are auxiliary primes (the proof takes `J`), homomorphisms to `ℤ / ℓ ^ N`, and for each datum and
system a polynomial `P` that controls its twists at roots of unity, with a point of valuation at
least `r` where `v(P) ≤ β + s₀ r`, with `O.normLength β` in place of `β` for the `T i`. -/
lemma nonempty_twistPolynomials_of_isTiedPrimes (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) {M M' N c s₀ : ℕ} {r : ℚ≥0} {W : Set Gal(Ω/E)}
    {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O.val)}
    (h_primes : IsTiedPrimes ℓ S₀
      (fun (i : ι) (g : Gal(Ω/E)) ↦ reduceModPow ℓ M (T i).ρ g = 1) W N P₀ J d)
    (h_tied : ∀ i : ι,
      length O.val ((T i).tiedSelmer J J d i (ℓ ^ M)) ≤ (T i).globalTerm + (T i).placesTerm)
    (h_frob_datum : ∀ (i : ι) (b : Bool), reduceModPow ℓ M (T i).ρ (idOrConjInv b (d P₀).1.frob) =
      reduceModPow ℓ M (T i).ρ (idOrConjInv b g₀))
    (h_frob_system : ∀ k : κ,
      (M' : ℝ≥0∞) ≤ ellVal ((Y k).twistChar (d P₀).1.frob - (Y k).twistChar g₀ : PadicAlgCl ℓ))
    (hM : ∀ i : ι, O.normLength (T i).β + 1 < M) (hM' : ∀ k : κ, (Y k).β + 1 < M')
    (hc : 1 ≤ c) (h_rank : ∀ i : ι, Fintype.card (n i) ≤ c)
    (h_exps : ∀ k : κ, (Y k).exponents.length ≤ c) (hs₀ : 1 ≤ s₀) (h_card_le : 2 * c * #J ≤ s₀)
    (hr : s₀ * r < 1) (hMN : M < N) (hN : M ≤ N * r) (hN' : M' ≤ N * r) :
    Nonempty (TwistPolynomials T Y s₀ r N) := by
  let lam (v : J) : Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N)) := (d v).1.character
  have hr_one : r ≤ 1 := (le_mul_of_one_le_left zero_le (mod_cast hs₀)).trans hr.le
  have h_card {c' : ℕ} (hc' : c' ≤ c) : 2 * c' * #J ≤ s₀ := le_trans (by gcongr) h_card_le
  have h_datum (i : ι) : ∃ (P : MvPolynomial J O.val) (x : J → intQpBar ℓ),
      (∀ v : J, (r : ℝ≥0) ≤ ellVal (x v).val) ∧
      ellVal (eval x (P.map O.toIntQpBar)).val ≤ O.normLength (T i).β + s₀ * (r : ℝ≥0) ∧
      BoundsSelmer ℓ M lam (T i).ρ (unionWithConj (T i).places J) (T i).classRelations P :=
    (T i).exists_boundsSelmer_ellVal_eval_le h_primes (Nat.ne_zero_of_lt hMN) i (fun _ hg ↦ hg)
      ((T i).length_tiedSelmer_erase_le h_primes hMN i (fun _ hg ↦ hg) (h_frob_datum i) (h_tied i))
      (h_card (h_rank i)) hr_one hN
  have h_system (k : κ) : ∃ x : J → intQpBar ℓ, (∀ v : J, (r : ℝ≥0) ≤ ellVal (x v).val) ∧
      ellVal (eval x (groupRingEval (universalChar lam) ((Y k).element J))).val ≤
        (Y k).β + s₀ * (r : ℝ≥0) :=
    (Y k).exists_point_ellVal_universalChar_le h_primes (hM' k) (h_frob_system k) hs₀
      (h_card (h_exps k)) hr hN'
  have h_inertia (v : J) : ∃ g ∈ inertiaAbove {v.val}, lam v g = Multiplicative.ofAdd 1 := by
    obtain ⟨hγ_inertia, hγ_one, -⟩ := (h_primes.isAuxPrimeDataAt v v.2).tame_gen
    exact ⟨(d v).1.tameGenerator,
      ⟨v, rfl, _, (h_primes.isAuxPrimeDataAt v v.2).isPlaceOver, hγ_inertia⟩, hγ_one⟩
  choose P x hx hP_val hP_bound using h_datum
  choose x' hx' hx'_val using h_system
  exact ⟨{
    auxPrimes := J
    auxiliary := h_primes.auxiliary
    two_mul_card_le := by simpa using h_card hc
    primeChar := lam
    isFromU1_primeChar v := (h_primes.isAuxPrimeDataAt v v.2).toIsFromU1
    exists_eq_ofAdd_one := h_inertia
    datumPoly i := (P i).map O.toIntQpBar
    systemPoly k := groupRingEval (universalChar lam) ((Y k).element J)
    datumPoint := x
    systemPoint := x'
    le_ellVal_datumPoint := hx
    le_ellVal_systemPoint := hx'
    ellVal_datumPoly_le := hP_val
    ellVal_systemPoly_le := hx'_val
    groupRingEval_eq_eval ζ hζ k := (coe_eval_groupRingEval_universalChar lam hζ _).symm
    length_le ζ hζ i h_lt :=
      (T i).twistedLengthLe_pointChar (hP_bound i) ζ hζ (h_lt.trans (hM i)) }⟩

/-- Let finitely many Selmer data `T i` and Stickelberger systems `Y k` be given, and let `g₀` lie
in an inertia group above a place of `S₀` prime to `ℓ`. Let `M > β_T + 1` for all data and let the
residue field of `O` have more than `2 rank(T i) len(O / ℓ ^ M) + 1` elements (`IsTorsionLevel`).
There is an integer `s₀ ≥ 1` such that for every rational `r > 0` with `s₀ r < 1` and every large
`N` the following exist (`TwistPolynomials`), where `v(ℓ) = 1` and `β_T` and the lengths of Selmer
groups are scaled so that `O / ℓ` has length `1`.
* A set `Q` of at most `s₀ / 2` primes of prime norm that lie outside `S₀`, with conjugates outside
  `S₀` and `Q` (`IsAuxiliary`).
* For each `𝔮 ∈ Q` a homomorphism `λ_𝔮` to `ℤ / ℓ ^ N` that is onto on inertia at `𝔮` and comes by
  `y ↦ y / ȳ` from an idele class character of modulus `𝔮` trivial above `ℓ` (`IsFromU1`).
* For each datum and each system a polynomial `P` over `ℤ̄_ℓ` in variables `X_𝔮`, and a point with
  coordinates of valuation at least `r` at which `v(P) ≤ β + s₀ r`, for the number `β` of that datum
  or system.

For `ℓ ^ N`-th roots of unity `ζ_𝔮` put `ψ = ∏ ζ_𝔮 ^ λ_𝔮` and `x = (ζ_𝔮 - 1)_𝔮`. For a system,
`P(x)` is the value of `ψ` at its element `Θ_Q`. For a datum `T` with `v(P(x)) < β_T + 1`, the
Selmer group `Sel_Q(T ψ)` with divisible coefficients has length at most `v(P(x))`. -/
theorem exists_twistPolynomials (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) [Finite ι] [Finite κ]
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) {M : ℕ} (hM : IsTorsionLevel T M) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ r : ℚ≥0, 0 < r → s₀ * r < 1 →
      ∀ᶠ N : ℕ in atTop, Nonempty (TwistPolynomials T Y s₀ r N) := by
  -- Descend all data at once, with the Frobenius element of the first prime near `g₀`, and take the
  -- polynomials and points of the resulting set of tied primes.
  obtain ⟨c, hc, h_rank, h_exps⟩ : ∃ c : ℕ,
      1 ≤ c ∧ (∀ i : ι, Fintype.card (n i) ≤ c) ∧ ∀ k : κ, (Y k).exponents.length ≤ c :=
    ((eventually_ge_atTop 1).and <| (eventually_all.2 fun _ ↦ eventually_ge_atTop _).and <|
      eventually_all.2 fun _ ↦ eventually_ge_atTop _).exists
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, ∀ k : κ, (Y k).β + 1 < M' :=
    (eventually_all.2 fun k ↦ ENNReal.tendsto_nat_nhds_top.eventually
      (lt_mem_nhds (by simp [(Y k).β_ne_top.lt_top]))).exists
  have h_near : ∀ᶠ g : Gal(Ω/E) in nhds g₀,
      (∀ (i : ι) (b : Bool), reduceModPow ℓ M (T i).ρ (idOrConjInv b g) =
        reduceModPow ℓ M (T i).ρ (idOrConjInv b g₀)) ∧
      ∀ k : κ, (M' : ℝ≥0∞) ≤ ellVal ((Y k).twistChar g - (Y k).twistChar g₀ : PadicAlgCl ℓ) :=
    (eventually_all.2 fun i ↦ eventually_all.2 ((T i).eventually_reduceModPow_idOrConjInv_eq M)).and
      (eventually_all.2 fun k ↦ (Y k).eventually_le_ellVal_sub M')
  obtain ⟨W, hW, h_frob⟩ := h_near.exists_mem
  obtain ⟨s, h_descent⟩ : ∃ s : ℕ, ∀ N > M, ∃ (P₀ : FinPlace E) (J : Finset (FinPlace E))
      (d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O.val)),
      IsTiedPrimes ℓ S₀ (fun i g ↦ reduceModPow ℓ M (T i).ρ g = 1) W N P₀ J d ∧ #J ≤ s ∧
      ∀ i : ι, length O.val ((T i).tiedSelmer J J d i (ℓ ^ M)) ≤ (T i).globalTerm +
        (T i).placesTerm :=
    exists_isTiedPrimes_card_le_and_length_le T hg₀ M hM.lt_card_residueField hW
  -- The bound `s` includes the first prime; the summand `1` only makes `s₀` positive.
  have hs₀ : 1 ≤ 2 * c * (1 + s) := Nat.succ_le_of_lt (by positivity)
  refine ⟨2 * c * (1 + s), hs₀, fun r hr₀ hr ↦ ?_⟩
  have h_large (K : ℕ) : ∀ᶠ N : ℕ in atTop, K ≤ N * r :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hr₀).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop M, h_large M, h_large M'] with N hMN hN hN'
  obtain ⟨P₀, J, d, h_primes, h_card, h_tied⟩ := h_descent N hMN
  obtain ⟨h_frob_datum, h_frob_system⟩ := h_frob _ h_primes.first_frob_mem
  exact nonempty_twistPolynomials_of_isTiedPrimes T Y h_primes h_tied h_frob_datum h_frob_system
    hM.β_lt hM' hc h_rank h_exps hs₀ (Nat.mul_le_mul_left _ (by omega)) hr hMN hN hN'

end New.Selmer

end

end GrhPort3

-- New.Congruences.Selmer.RootsOfUnity
section GrhPort4

/-!
# Roots of unity `ζ` with polynomials hardly more divisible at `ζ - 1` than at given points

For `ρ > 0`, `ε > 0`, finitely many integral polynomials `P_i` in at most `s₀` variables and points
`x_i` whose coordinates have valuation at least `ρ`, with a bound on `∑ v(P_i(x_i))`, we find roots
of unity `ζ_j` of `ℓ`-power order with `v(ζ_j - 1) ≤ ρ` such that `v(P_i((ζ_j - 1)_j))` exceeds
`v(P_i(x_i))` by at most `ε`. The orders of the `ζ_j` are bounded before the polynomials are given.

* `New.Selmer.exists_rootOfUnity_eval_le_gaussVal_add`: the step in one variable, by counting roots.
* `New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add`: several variables, by moving one coordinate
  of all points at a time.

Notions from other files:
* `New.ThePrime ℓ`: the class saying that `ℓ` is prime and is the prime in scope.
* `New.ellVal`: the valuation `v(x) = max (-log_ℓ |x|) 0` on `ℚ̄_ℓ`, with `v ℓ = 1` and `v 0 = ∞`;
  `New.intQpBar ℓ` is the ring `ℤ̄_ℓ` of integral elements.
* `New.Selmer.gaussVal`: the Gauss valuation `v_ρ(g) = min_i (v(y_i) + ρ i)` of `g = ∑ y_i Y ^ i`.

## Relation to the literature

Finitely many integral polynomials of any degree that are little divisible at given points of
positive valuation remain so at a single tuple of `ζ - 1`, with `ζ` roots of unity of `ℓ`-power
order. A degree-free bound at some `ℓ`-power root of unity for one element is known in the
literature. Related work: Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Serban, An
infinitesimal p-adic multiplicative Manin–Mumford conjecture, 2018; Kurihara, The structure of
Selmer groups of elliptic curves and modular symbols, 2014.
-/

noncomputable section

namespace New.Selmer

open Finset Polynomial Filter

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

/-! ### The radii `ρ_h` and the harmonic sum -/

variable (ℓ) in
/-- The number `ρ_h = 1 / φ(ℓ ^ h)`, where `φ` is Euler's totient. For `h ≥ 1` it is the valuation
`v(ζ - 1)`, normalised by `v ℓ = 1`, for `ζ` of order `ℓ ^ h`. -/
def rootRadius (h : ℕ) : ℚ≥0 := (Nat.totient (ℓ ^ h) : ℚ≥0)⁻¹

lemma totient_pow_pos (h : ℕ) : 0 < Nat.totient (ℓ ^ h) :=
  Nat.totient_pos.2 (pow_pos (Fact.out : ℓ.Prime).pos h)

lemma coe_rootRadius (h : ℕ) :
    ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞) = (Nat.totient (ℓ ^ h) : ℝ≥0∞)⁻¹ := by
  rw [rootRadius, NNRat.cast_inv, NNRat.cast_natCast,
    ENNReal.coe_inv (Nat.cast_ne_zero.2 (totient_pow_pos h).ne'), ENNReal.coe_natCast]

/-- For `h ≥ 1` and a primitive `ℓ ^ h`-th root of unity `ζ` in `ℤ̄_ℓ = intQpBar ℓ`, the valuation
`v(ζ - 1)`, where `v = ellVal` is normalised by `v ℓ = 1`, is the radius `ρ_h = 1 / φ(ℓ ^ h)`. -/
lemma ellVal_sub_one_eq_rootRadius {h : ℕ} (hh : 1 ≤ h) {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ h)) : ellVal (ζ - 1).val = (rootRadius ℓ h : ℝ≥0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 1 := Nat.exists_eq_add_of_le' hh
  rw [ellVal_sub_one_of_isPrimitiveRoot hζ, coe_rootRadius]

lemma strictMono_totient_pow_succ : StrictMono fun k : ℕ ↦ Nat.totient (ℓ ^ (k + 1)) := by
  have hℓ : ℓ.Prime := Fact.out
  simp only [Nat.totient_prime_pow_succ hℓ]
  exact (pow_right_strictMono₀ hℓ.one_lt).mul_const (Nat.sub_pos_of_lt hℓ.one_lt)

/-- The radii `rootRadius ℓ h` with `h ≥ 1` are distinct. -/
lemma rootRadius_injOn : Set.InjOn (rootRadius ℓ) (Set.Ici 1) := by
  intro h hh h' hh' h_eq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hh'
  exact congrArg (· + 1)
    (strictMono_totient_pow_succ.injective (by simpa [rootRadius] using h_eq))

/-- For `ρ > 0`, all large `h` have `rootRadius ℓ h = 1 / φ(ℓ ^ h) ≤ ρ`. -/
lemma eventually_rootRadius_le {ρ : ℚ≥0} (hρ : 0 < ρ) :
    ∀ᶠ h : ℕ in atTop, rootRadius ℓ h ≤ ρ := by
  filter_upwards [eventually_ge_atTop (⌈ρ⁻¹⌉₊ + 1)] with h hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hh)
  have h_totient : ⌈ρ⁻¹⌉₊ ≤ Nat.totient (ℓ ^ (k + 1)) :=
    (Nat.le_of_succ_le_succ hh).trans strictMono_totient_pow_succ.le_apply
  exact inv_le_of_inv_le₀ hρ ((Nat.le_ceil _).trans (Nat.cast_le.2 h_totient))

variable (ℓ) in
/-- The exponents `h` with `1 ≤ h ≤ h₀` and `ρ_h ≤ ρ`, where `ρ_h = rootRadius ℓ h`. -/
def radiusExponents (ρ : ℚ≥0) (h₀ : ℕ) : Finset ℕ := {h ∈ Icc 1 h₀ | rootRadius ℓ h ≤ ρ}

omit [ThePrime ℓ] in
lemma mem_radiusExponents {ρ : ℚ≥0} {h h₀ : ℕ} :
    h ∈ radiusExponents ℓ ρ h₀ ↔ 1 ≤ h ∧ h ≤ h₀ ∧ rootRadius ℓ h ≤ ρ := by
  rw [radiusExponents, mem_filter, mem_Icc, and_assoc]

/-- Let `ρ > 0` and `δ > 0`. As the harmonic series diverges, there is an `h₀` such that `δ` times
the sum of `1 / (h + 1)` over `radiusExponents ℓ ρ h₀` (the `h` with `1 ≤ h ≤ h₀` and
`rootRadius ℓ h = 1 / φ(ℓ ^ h) ≤ ρ`) exceeds `B`. -/
lemma exists_lt_mul_sum_radiusExponents {ρ : ℚ≥0} {δ : ℝ≥0} (hρ : 0 < ρ) (B : ℝ≥0) (hδ : 0 < δ) :
    ∃ h₀ : ℕ, B < δ * ∑ h ∈ radiusExponents ℓ ρ h₀, ((h : ℝ≥0) + 1)⁻¹ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ h ≥ N, 1 ≤ h ∧ rootRadius ℓ h ≤ ρ :=
    eventually_atTop.1 ((eventually_ge_atTop 1).and (eventually_rootRadius_le hρ))
  have h_diverges : ∀ᶠ n : ℕ in atTop,
      (B : ℝ) / δ + ∑ h ∈ range N, 1 / ((h : ℝ) + 1) < ∑ h ∈ range n, 1 / ((h : ℝ) + 1) :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop _
  obtain ⟨h₀, h_large, hNh₀⟩ := (h_diverges.and (eventually_ge_atTop N)).exists
  have h_tail : B / δ < ∑ h ∈ Ico N h₀, ((h : ℝ≥0) + 1)⁻¹ := by
    rw [← sum_range_add_sum_Ico _ hNh₀, add_comm, add_lt_add_iff_left] at h_large
    simpa [← NNReal.coe_lt_coe] using h_large
  have h_subset : Ico N h₀ ⊆ radiusExponents ℓ ρ h₀ := fun h hh ↦ by
    obtain ⟨hNh, hh₀⟩ := mem_Ico.1 hh
    exact mem_radiusExponents.2 ⟨(hN h hNh).1, hh₀.le, (hN h hNh).2⟩
  exact ⟨h₀, (div_lt_iff₀' hδ).1 (h_tail.trans_le (sum_le_sum_of_subset h_subset))⟩

/-! ### One variable -/

open Classical in
/-- The multiset of roots of `g` in `ℤ̄_ℓ = intQpBar ℓ` of valuation `r`, counted with multiplicity,
where the valuation `ellVal` is normalised by `v ℓ = 1`. For `r = ρ_h` it is written `R_h` in the
docstrings. -/
def rootsOfValuation (g : (intQpBar ℓ)[X]) (r : ℚ≥0) : Multiset (intQpBar ℓ) :=
  g.roots.filter fun α : intQpBar ℓ ↦ ellVal α.1 = (r : ℝ≥0)

/-- A member of `rootsOfValuation g r`, the roots of `g` in `ℤ̄_ℓ` of valuation `r`, has valuation
`r`. -/
lemma ellVal_of_mem_rootsOfValuation {g : (intQpBar ℓ)[X]} {r : ℚ≥0} {α : intQpBar ℓ}
    (hα : α ∈ rootsOfValuation g r) : ellVal α.val = (r : ℝ≥0) :=
  (Multiset.mem_filter.1 hα).2

open Classical in
/-- For the valuation `v = ellVal` on `ℚ̄_ℓ`, normalised by `v ℓ = 1`, the number of roots of `g` in
`ℤ̄_ℓ = intQpBar ℓ` with `v(α) = r`, counted with multiplicity, times `c` is the sum, over all roots
`α` in `ℤ̄_ℓ` with multiplicity, of `c` if `v(α) = r` and `0` otherwise. -/
lemma card_rootsOfValuation_mul (g : (intQpBar ℓ)[X]) (r : ℚ≥0) (c : ℝ≥0∞) :
    (rootsOfValuation g r).card * c =
      (g.roots.map fun α : intQpBar ℓ ↦ if ellVal α.val = (r : ℝ≥0) then c else 0).sum := by
  rw [rootsOfValuation]
  induction g.roots using Multiset.induction_on with
  | empty => simp
  | cons α s ih => by_cases hα : ellVal α.1 = (r : ℝ≥0) <;> simp [hα, ← ih, add_mul, add_comm]

/-- Let `v = ellVal` be the valuation on `ℚ̄_ℓ` with `v ℓ = 1`, let `g = ∑ y_i Y ^ i` be a
polynomial over the valuation ring `ℤ̄_ℓ = intQpBar ℓ`, and let `v_r(g) = gaussVal r g` be its Gauss
valuation `min_i (v(y_i) + r i)`. At a point `y` of valuation `r` only the roots `α` of `g` in
`ℤ̄_ℓ` of valuation `r` matter: `v(g(y)) - v_r(g) = ∑ (v(y - α) - r)` over the multiset
`rootsOfValuation g r` of these roots, counted with multiplicity, stated here without
subtraction. -/
lemma ellVal_eval_add_card_mul (g : (intQpBar ℓ)[X]) {r : ℚ≥0} {y : intQpBar ℓ}
    (hy : ellVal y.val = (r : ℝ≥0)) :
    ellVal (g.eval y).val + (rootsOfValuation g r).card * ((r : ℝ≥0) : ℝ≥0∞) =
      gaussVal r g +
        ((rootsOfValuation g r).map fun α : intQpBar ℓ ↦ ellVal (y - α).val).sum := by
  classical
  set R : Multiset (intQpBar ℓ) := rootsOfValuation g r
  set R' : Multiset (intQpBar ℓ) := g.roots.filter fun α ↦ ¬ellVal α.1 = (r : ℝ≥0)
  have h_split : g.roots = R + R' := (Multiset.filter_add_not _ g.roots).symm
  have h_other : ∀ α ∈ R', ellVal (y - α).1 = min (ellVal α.1) (r : ℝ≥0) := fun α hα ↦ by
    rw [ellVal_sub_eq_min_of_ne (hy.trans_ne (Ne.symm (Multiset.mem_filter.1 hα).2)), hy, min_comm]
  have h_same : ∀ α ∈ R, min (ellVal α.1) (r : ℝ≥0) = (r : ℝ≥0) :=
    fun α hα ↦ min_eq_right (ellVal_of_mem_rootsOfValuation hα).ge
  rw [ellVal_eval_eq_add_sum_roots, gaussVal_eq_add_sum_roots (ρ := r), h_split]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_congr rfl h_other,
    Multiset.map_congr rfl h_same, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  ring

open Classical in
/-- Let `α` be in the valuation ring `ℤ̄_ℓ = intQpBar ℓ` of `ℚ̄_ℓ` and `v = ellVal` the valuation
with `v ℓ = 1`. At most one radius `ρ_h = rootRadius ℓ h = 1 / φ(ℓ ^ h)` with `h` in
`radiusExponents ℓ ρ h₀` equals `v(α)`, so the sum of these radii is at most `min (v(α)) ρ`. -/
lemma sum_rootRadius_filter_le_min {ρ : ℚ≥0} {h₀ : ℕ} (α : intQpBar ℓ) :
    ∑ h ∈ radiusExponents ℓ ρ h₀ with ellVal α.1 = (rootRadius ℓ h : ℝ≥0),
      ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞) ≤ min (ellVal α.1) (ρ : ℝ≥0) := by
  obtain h_empty | ⟨k, hk⟩ :=
    {h ∈ radiusExponents ℓ ρ h₀ | ellVal α.1 = (rootRadius ℓ h : ℝ≥0)}.eq_empty_or_nonempty
  · simp [h_empty]
  · obtain ⟨hk_mem, hk_val⟩ := mem_filter.1 hk
    obtain ⟨hk_one, -, hk_radius⟩ := mem_radiusExponents.1 hk_mem
    rw [sum_eq_single_of_mem k hk, hk_val]
    · exact le_min le_rfl (mod_cast hk_radius)
    · intro h hh h_ne
      obtain ⟨hh_mem, hh_val⟩ := mem_filter.1 hh
      have h_radii : rootRadius ℓ h = rootRadius ℓ k := mod_cast hh_val.symm.trans hk_val
      exact absurd (rootRadius_injOn (mem_radiusExponents.1 hh_mem).1 hk_one h_radii) h_ne

/-- Let `v = ellVal` be the valuation on `ℚ̄_ℓ` with `v ℓ = 1`, and let `g = ∑ y_i Y ^ i` be a
polynomial over `ℤ̄_ℓ = intQpBar ℓ`. Let `ρ_h = rootRadius ℓ h = 1 / φ(ℓ ^ h)`, and let
`R_h = rootsOfValuation g ρ_h` be the multiset of roots of `g` in `ℤ̄_ℓ` of valuation `ρ_h`, counted
with multiplicity. The sum of `#R_h ρ_h` over `radiusExponents ℓ ρ h₀` is at most the Gauss
valuation `gaussVal ρ g = min_i (v(y_i) + ρ i)`. -/
lemma sum_card_rootsOfValuation_mul_le {ρ : ℚ≥0} {h₀ : ℕ} (g : (intQpBar ℓ)[X]) :
    ∑ h ∈ radiusExponents ℓ ρ h₀, (rootsOfValuation g (rootRadius ℓ h)).card *
      ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞) ≤ gaussVal ρ g := by
  classical
  -- A root lies in at most one `R_h`, and its summand `min (v(α)) ρ` in `v_ρ(g)` is then `ρ_h`.
  calc _ = (g.roots.map fun α ↦
          ∑ h ∈ radiusExponents ℓ ρ h₀ with ellVal α.1 = (rootRadius ℓ h : ℝ≥0),
            ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞)).sum := by
        simp only [sum_filter, Multiset.sum_map_sum, card_rootsOfValuation_mul]
    _ ≤ (g.roots.map fun α ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun α _ ↦ sum_rootRadius_filter_le_min α
    _ ≤ gaussVal ρ g := le_add_self.trans_eq (gaussVal_eq_add_sum_roots g).symm

/-- Let `v = ellVal` be the valuation on `ℚ̄_ℓ` with `v ℓ = 1`, and let `g = ∑ y_i Y ^ i` be a
polynomial over `ℤ̄_ℓ = intQpBar ℓ`. Let `ρ_h = rootRadius ℓ h = 1 / φ(ℓ ^ h)`, and let
`R_h = rootsOfValuation g ρ_h` be the multiset of roots of `g` in `ℤ̄_ℓ` of valuation `ρ_h`, counted
with multiplicity. Suppose that the Gauss valuation `gaussVal ρ g = min_i (v(y_i) + ρ i)` is at most
`B`. Suppose also that `B` is less than `δ` times the sum of `1 / (h + 1)` over
`radiusExponents ℓ ρ h₀`. Then one of these `h` has `#R_h ρ_h ≤ δ / (h + 1)`. -/
lemma exists_card_rootsOfValuation_mul_le {ρ : ℚ≥0} {h₀ : ℕ} {B δ : ℝ≥0}
    (h_harmonic : B < δ * ∑ h ∈ radiusExponents ℓ ρ h₀, ((h : ℝ≥0) + 1)⁻¹)
    {g : (intQpBar ℓ)[X]} (hg : gaussVal ρ g ≤ B) :
    ∃ h ∈ radiusExponents ℓ ρ h₀,
      (rootsOfValuation g (rootRadius ℓ h)).card * (rootRadius ℓ h : ℝ≥0) ≤ δ / (h + 1) := by
  by_contra! h_many
  have h_count : ∑ h ∈ radiusExponents ℓ ρ h₀,
      (rootsOfValuation g (rootRadius ℓ h)).card * (rootRadius ℓ h : ℝ≥0) ≤ B :=
    mod_cast (sum_card_rootsOfValuation_mul_le g).trans hg
  refine h_harmonic.not_ge (le_trans ?_ h_count)
  simpa [mul_sum, div_eq_mul_inv] using sum_le_sum fun h hh ↦ (h_many h hh).le

/-- An integral `α` is close to few `ζ - 1`: if `1 + α` is a unit of `ℤ̄_ℓ`, then the sum of
`min (v(ζ - 1 - α)) 1` over the primitive `ℓ ^ h`-th roots of unity `ζ` is at most `h + 1`, where
`v = ellVal` is the valuation with `v ℓ = 1`. -/
lemma sum_min_ellVal_sub_le {α : intQpBar ℓ} (hα : IsUnit (1 + α)) (h : ℕ) :
    ∑ ζ ∈ primitiveRoots (ℓ ^ h) (intQpBar ℓ), min (ellVal (ζ - 1 - α).val) 1 ≤ h + 1 := by
  -- The numbers `ζ - 1 - α` are roots of `f = (1 + α + Y) ^ ℓ ^ h - 1`, whose coefficient of `Y` is
  -- `ℓ ^ h` times a unit. Both sides are compared with `v₁(f)`.
  set f : (intQpBar ℓ)[X] := (X + C (1 + α)) ^ ℓ ^ h - 1 with hf
  have h_coeff : f.coeff 1 = (1 + α) ^ (ℓ ^ h - 1) * ℓ ^ h := by
    rw [hf, coeff_sub, coeff_X_add_C_pow, coeff_one, ite_eq_right one_ne_zero, sub_zero,
      Nat.choose_one_right, Nat.cast_pow]
  have h_val : ellVal (f.coeff 1).1 = h := by
    rw [h_coeff, ellVal_val_mul, ellVal_eq_zero_iff_isUnit.2 (hα.pow _), zero_add]
    simp [ellVal_pow, ellVal_ell]
  have hf_ne : f ≠ 0 := fun h_zero ↦ ENNReal.natCast_ne_top h
    (h_val.symm.trans (ellVal_eq_top_iff.2 (by simp [h_zero])))
  have h_roots :
      (primitiveRoots (ℓ ^ h) (intQpBar ℓ)).val.map (fun ζ ↦ ζ - 1 - α) ≤ f.roots := by
    have h_inj : Function.Injective fun ζ : intQpBar ℓ ↦ ζ - 1 - α :=
      sub_left_injective.comp sub_left_injective
    refine (Multiset.le_iff_subset ((primitiveRoots _ _).nodup.map h_inj)).2 fun y hy ↦ ?_
    obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hy
    have h_point : ζ - 1 - α + (1 + α) = ζ := by ring
    rw [mem_roots hf_ne, IsRoot.def, hf, eval_sub, eval_pow, eval_add, eval_X, eval_C, eval_one,
      h_point, (isPrimitiveRoot_of_mem_primitiveRoots hζ).pow_eq_one, sub_self]
  calc _ ≤ (f.roots.map fun y ↦ min (ellVal y.1) 1).sum := by
        obtain ⟨rest, h_rest⟩ := Multiset.le_iff_exists_add.1 h_roots
        simp [h_rest]
    _ ≤ gaussVal 1 f := by simp [gaussVal_eq_add_sum_roots (ρ := 1)]
    _ ≤ h + 1 := by simpa [h_val] using gaussVal_le_coeff (ρ := 1) f 1

/-- The valuation ring `ℤ̄_ℓ = intQpBar ℓ` of `ℚ̄_ℓ` contains a primitive `ℓ ^ h`-th root of
unity. -/
lemma exists_isPrimitiveRoot_pow (h : ℕ) : ∃ ζ : intQpBar ℓ, IsPrimitiveRoot ζ (ℓ ^ h) := by
  have : NeZero (ℓ ^ h) := ⟨pow_ne_zero h (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) (ℓ ^ h)
  -- Membership in the valuation ring is by definition the bound `‖ζ‖ ≤ 1`.
  have h_int : ζ ∈ intQpBar ℓ := (hζ.isOfFinOrder NeZero.out).norm_eq_one.le
  exact ⟨⟨ζ, h_int⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ⟩

/-- Averaging over the roots of unity of order `ℓ ^ h`. Let `v = ellVal` be the valuation on `ℚ̄_ℓ`
with `v ℓ = 1` and `ρ_h = rootRadius ℓ h = 1 / φ(ℓ ^ h)`, so that there are `1 / ρ_h` such roots in
`ℤ̄_ℓ = intQpBar ℓ`. Let `R` be a multiset in `ℤ̄_ℓ` with `1 + α` a unit for all `α ∈ R`. Then for
one such root of unity `ζ` the numbers `min (v(ζ - 1 - α)) 1`, `α ∈ R`, add up to at most
`#R ρ_h (h + 1)`. -/
lemma exists_sum_min_ellVal_sub_le (h : ℕ) {R : Multiset (intQpBar ℓ)}
    (hR : ∀ α ∈ R, IsUnit (1 + α)) :
    ∃ ζ : intQpBar ℓ, IsPrimitiveRoot ζ (ℓ ^ h) ∧
      (R.map fun α : intQpBar ℓ ↦ min (ellVal (ζ - 1 - α).val) 1).sum ≤
        R.card * ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞) * (h + 1) := by
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_pow (ℓ := ℓ) h
  set μ : Finset (intQpBar ℓ) := primitiveRoots (ℓ ^ h) (intQpBar ℓ)
  set c : ℝ≥0∞ := ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞) with hc
  have h_card : #μ * c = 1 := by
    simp [μ, hζ₀.card_primitiveRoots, hc, coe_rootRadius, ENNReal.mul_inv_cancel,
      (totient_pow_pos h).ne']
  have h_total : ∑ ζ ∈ μ, (R.map fun α ↦ min (ellVal (ζ - 1 - α).val) 1).sum ≤
      ∑ _ζ ∈ μ, R.card * c * (h + 1) :=
    calc _ = (R.map fun α ↦ ∑ ζ ∈ μ, min (ellVal (ζ - 1 - α).val) 1).sum :=
          Multiset.sum_map_sum.symm
      _ ≤ (R.map fun _ ↦ (h + 1 : ℝ≥0∞)).sum :=
          Multiset.sum_map_le_sum_map _ _ fun α hα ↦ sum_min_ellVal_sub_le (hR α hα) h
      _ = R.card * (#μ * c) * (h + 1) := by simp [h_card, mul_add]
      _ = ∑ _ζ ∈ μ, R.card * c * (h + 1) := by rw [sum_const, nsmul_eq_mul]; ring
  obtain ⟨ζ, hζ, h_average⟩ := ENNReal.exists_le_of_sum_le
    ⟨ζ₀, (mem_primitiveRoots (pow_pos (Fact.out : ℓ.Prime).pos h)).2 hζ₀⟩ h_total
  exact ⟨ζ, isPrimitiveRoot_of_mem_primitiveRoots hζ, h_average⟩

/-- An element `1 + α` of `ℤ̄_ℓ = intQpBar ℓ` is a unit if the valuation `ellVal` of `α` is
positive. -/
lemma isUnit_one_add_of_ellVal_pos {α : intQpBar ℓ} (hα : 0 < ellVal α.val) : IsUnit (1 + α) := by
  have h_one : ellVal (1 : intQpBar ℓ).val = 0 := ellVal_eq_zero_iff_isUnit.2 isUnit_one
  rw [← ellVal_eq_zero_iff_isUnit, ellVal_add_eq_min_of_ne (h_one.trans_ne hα.ne), h_one,
    min_eq_left hα.le]

/-- Write `v = ellVal` for the valuation on `ℚ̄_ℓ` with `v ℓ = 1`, and
`v_r(g) = gaussVal r g = min_i (v(y_i) + r i)` for the Gauss valuation of a polynomial
`g = ∑ y_i Y ^ i` over the ring `ℤ̄_ℓ = intQpBar ℓ` of integral elements. Let `δ < 1`, and let `δ`
times the sum of `1 / (h + 1)` over the exponents `1 ≤ h ≤ h₀` with `ρ_h ≤ ρ` exceed `B`, where
`ρ_h = rootRadius ℓ h = 1 / φ(ℓ ^ h)`. If `v_ρ(g) ≤ B`, then for one of these exponents `h` and some
`ζ` of order `ℓ ^ h` we have `v(g(ζ - 1)) ≤ v_{ρ_h}(g) + δ`. -/
theorem exists_rootOfUnity_eval_le_gaussVal_add {ρ : ℚ≥0} {h₀ : ℕ} {B δ : ℝ≥0} (hδ : δ < 1)
    (h_harmonic : B < δ * ∑ h ∈ radiusExponents ℓ ρ h₀, ((h : ℝ≥0) + 1)⁻¹)
    {g : (intQpBar ℓ)[X]} (hg : gaussVal ρ g ≤ B) :
    ∃ h ∈ radiusExponents ℓ ρ h₀, ∃ ζ : intQpBar ℓ, IsPrimitiveRoot ζ (ℓ ^ h) ∧
      ellVal (g.eval (ζ - 1)).val ≤ gaussVal (rootRadius ℓ h) g + δ := by
  -- Choose `h` with few roots `α` of valuation `ρ_h`, then `ζ` with `ζ - 1` far from them.
  obtain ⟨h, hh, h_few⟩ := exists_card_rootsOfValuation_mul_le h_harmonic hg
  obtain ⟨h_one, -, -⟩ := mem_radiusExponents.1 hh
  set R : Multiset (intQpBar ℓ) := rootsOfValuation g (rootRadius ℓ h)
  have h_unit : ∀ α ∈ R, IsUnit (1 + α) := fun α hα ↦ isUnit_one_add_of_ellVal_pos <| by
    simp [ellVal_of_mem_rootsOfValuation hα, coe_rootRadius]
  obtain ⟨ζ, hζ, h_average⟩ := exists_sum_min_ellVal_sub_le h h_unit
  have h_min : (R.map fun α ↦ min (ellVal (ζ - 1 - α).val) 1).sum ≤ δ :=
    h_average.trans (mod_cast (le_div_iff₀ (by positivity)).1 h_few)
  -- As `δ < 1`, no minimum is `1`.
  have h_not_one : ∀ α ∈ R, ellVal (ζ - 1 - α).val = min (ellVal (ζ - 1 - α).val) 1 := by
    intro α hα
    have h_le : min (ellVal (ζ - 1 - α).val) 1 ≤ δ :=
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hα)).trans h_min
    have h_lt : ellVal (ζ - 1 - α).val < 1 := by
      simpa using h_le.trans_lt (ENNReal.coe_lt_one_iff.2 hδ)
    exact (min_eq_left h_lt.le).symm
  refine ⟨h, hh, ζ, hζ, ?_⟩
  calc ellVal (g.eval (ζ - 1)).val
      ≤ ellVal (g.eval (ζ - 1)).val + R.card * ((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞) := le_self_add
    _ = gaussVal (rootRadius ℓ h) g + (R.map fun α ↦ ellVal (ζ - 1 - α).val).sum :=
        ellVal_eval_add_card_mul g (ellVal_sub_one_eq_rootRadius h_one hζ)
    _ = gaussVal (rootRadius ℓ h) g + (R.map fun α ↦ min (ellVal (ζ - 1 - α).val) 1).sum := by
        rw [Multiset.map_congr rfl h_not_one]
    _ ≤ gaussVal (rootRadius ℓ h) g + δ := add_le_add_right h_min _

/-! ### Several variables -/

variable {σ ι : Type*}

/-- If `b i ≤ a i` for all `i`, the sum `∑ b i` is finite and `∑ a i ≤ ∑ b i + c`, then
`a i ≤ b i + c` for each `i`. -/
lemma le_add_of_sum_le_sum_add [Fintype ι] {a b : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (hba : ∀ i : ι, b i ≤ a i) (hb : ∑ i : ι, b i ≠ ⊤) (h_sum : ∑ i : ι, a i ≤ ∑ i : ι, b i + c)
    (i : ι) : a i ≤ b i + c := by
  classical
  refine ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top hb (sum_le_sum_of_subset (subset_univ (univ.erase i)))) ?_
  calc a i + ∑ k ∈ univ.erase i, b k
      ≤ a i + ∑ k ∈ univ.erase i, a k := add_le_add_right (sum_le_sum fun k _ ↦ hba k) _
    _ = ∑ k : ι, a k := add_sum_erase univ a (mem_univ i)
    _ ≤ ∑ k : ι, b k + c := h_sum
    _ = b i + c + ∑ k ∈ univ.erase i, b k := by
        rw [← add_sum_erase univ b (mem_univ i), add_right_comm]

/-- For a point `x` with coordinates in `ℤ̄_ℓ = intQpBar ℓ` and a coordinate index `j`, the
polynomial `P` at `x` with one variable `Y` in place of `x j`. -/
def freeCoordinate [DecidableEq σ] (x : σ → intQpBar ℓ) (j : σ)
    (P : MvPolynomial σ (intQpBar ℓ)) : (intQpBar ℓ)[X] :=
  MvPolynomial.aeval (Function.update (fun k : σ ↦ C (x k)) j X) P

/-- The value of `freeCoordinate x j P` at `y` is the value of `P` at the point `x` with its
coordinate `x j` replaced by `y`. -/
lemma eval_freeCoordinate [DecidableEq σ] (x : σ → intQpBar ℓ) (j : σ)
    (P : MvPolynomial σ (intQpBar ℓ)) (y : intQpBar ℓ) :
    (freeCoordinate x j P).eval y = MvPolynomial.eval (Function.update x j y) P := by
  have h_point : (fun k : σ ↦ (Function.update (fun k : σ ↦ C (x k)) j X k).eval y) =
      Function.update x j y := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  have h_const : (evalRingHom y).comp (algebraMap (intQpBar ℓ) (intQpBar ℓ)[X]) =
      RingHom.id (intQpBar ℓ) := RingHom.ext fun _ ↦ by simp
  rw [freeCoordinate, MvPolynomial.aeval_def, MvPolynomial.polynomial_eval_eval₂, h_point, h_const,
    MvPolynomial.eval₂_id]

/-- Moving one coordinate `j`. Let `δ < 1`, and let `δ` times the sum of `1 / (h + 1)` over the
exponents `1 ≤ h ≤ h₀` with `1 / φ(ℓ ^ h) ≤ ρ` exceed `B`. Let `P i` be polynomials and `x i` points
over the valuation ring `ℤ̄_ℓ = intQpBar ℓ` of `ℚ̄_ℓ` with `v(x i j) ≥ ρ` and
`∑ i, v(P i (x i)) ≤ B`. Then all `x i j` can be replaced by one number `ζ - 1`, with
`ζ ^ ℓ ^ h₀ = 1` and `v(ζ - 1) ≤ ρ`, so that each `v(P i (x i))`, and also their sum, grows by at
most `δ`. -/
lemma exists_ellVal_eval_update_le_add [DecidableEq σ] [Fintype ι] {ρ : ℚ≥0} {h₀ : ℕ} {B δ : ℝ≥0}
    (hδ : δ < 1) (h_harmonic : B < δ * ∑ h ∈ radiusExponents ℓ ρ h₀, ((h : ℝ≥0) + 1)⁻¹)
    (P : ι → MvPolynomial σ (intQpBar ℓ)) {x : ι → σ → intQpBar ℓ} {j : σ}
    (hx : ∀ i : ι, (ρ : ℝ≥0) ≤ ellVal (x i j).val)
    (hP : ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val ≤ B) :
    ∃ ζ : intQpBar ℓ,
      ζ ^ ℓ ^ h₀ = 1 ∧
      ellVal (ζ - 1).val ≤ (ρ : ℝ≥0) ∧
      (∀ i : ι, ellVal (MvPolynomial.eval (Function.update (x i) j (ζ - 1)) (P i)).val ≤
        ellVal (MvPolynomial.eval (x i) (P i)).val + δ) ∧
      ∑ i : ι, ellVal (MvPolynomial.eval (Function.update (x i) j (ζ - 1)) (P i)).val ≤
        ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val + δ := by
  -- Apply the case of one variable to the product of the `g i`.
  set g : ι → (intQpBar ℓ)[X] := fun i ↦ freeCoordinate (x i) j (P i)
  have h_eval (i : ι) (y : intQpBar ℓ) :
      (g i).eval y = MvPolynomial.eval (Function.update (x i) j y) (P i) := eval_freeCoordinate ..
  have h_old (i : ι) : gaussVal ρ (g i) ≤ ellVal (MvPolynomial.eval (x i) (P i)).val := by
    simpa [h_eval] using gaussVal_le_eval (g i) (hx i)
  have h_prod : gaussVal ρ (∏ i : ι, g i) ≤ B := by
    simpa [gaussVal_prod] using (sum_le_sum fun i _ ↦ h_old i).trans hP
  obtain ⟨h, hh, ζ, hζ, h_prod_eval⟩ :
      ∃ h ∈ radiusExponents ℓ ρ h₀, ∃ ζ : intQpBar ℓ, IsPrimitiveRoot ζ (ℓ ^ h) ∧
        ellVal ((∏ i : ι, g i).eval (ζ - 1)).val ≤ gaussVal (rootRadius ℓ h) (∏ i : ι, g i) + δ :=
    exists_rootOfUnity_eval_le_gaussVal_add hδ h_harmonic h_prod
  obtain ⟨h_one, hh₀, h_radius⟩ := mem_radiusExponents.1 hh
  have hζ_val : ellVal (ζ - 1).val = (rootRadius ℓ h : ℝ≥0) :=
    ellVal_sub_one_eq_rootRadius h_one hζ
  have h_compare (i : ι) :
      gaussVal (rootRadius ℓ h) (g i) ≤ ellVal (MvPolynomial.eval (x i) (P i)).val :=
    (gaussVal_mono h_radius (g i)).trans (h_old i)
  have h_compare_sum : ∑ i : ι, gaussVal (rootRadius ℓ h) (g i) ≤
      ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val := sum_le_sum fun i _ ↦ h_compare i
  have h_sum :
      ∑ i : ι, ellVal ((g i).eval (ζ - 1)).val ≤ ∑ i : ι, gaussVal (rootRadius ℓ h) (g i) + δ := by
    rwa [gaussVal_prod, eval_prod, ellVal_prod] at h_prod_eval
  have h_each (i : ι) : ellVal ((g i).eval (ζ - 1)).val ≤ gaussVal (rootRadius ℓ h) (g i) + δ :=
    le_add_of_sum_le_sum_add (fun k ↦ gaussVal_le_eval (g k) hζ_val.ge)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (h_compare_sum.trans hP)) h_sum i
  simp only [h_eval] at h_sum h_each
  refine ⟨ζ, (hζ.pow_eq_one_iff_dvd _).2 (pow_dvd_pow ℓ hh₀),
    hζ_val.trans_le (mod_cast h_radius), fun i ↦ ?_, ?_⟩
  · exact (h_each i).trans (add_le_add_left (h_compare i) _)
  · exact h_sum.trans (add_le_add_left h_compare_sum _)

/-- Moving the coordinates in a finite set `t` in turn. Let `δ < 1` and `#σ δ ≤ 1`, and let `δ`
times the sum of `1 / (h + 1)` over the exponents `1 ≤ h ≤ h₀` with `1 / φ(ℓ ^ h) ≤ ρ` exceed
`β + 1`. Let `P i` be polynomials and `x i` points over the valuation ring `ℤ̄_ℓ = intQpBar ℓ` of
`ℚ̄_ℓ` with `v(x i j) ≥ ρ` for all `j` and `∑ i, v(P i (x i)) ≤ β`. Then the coordinates `x i j`
with `j ∈ t` can be replaced by numbers `ζ j - 1`, the same for all `i`, with `ζ j ^ ℓ ^ h₀ = 1` and
`v(ζ j - 1) ≤ ρ`, so that each `v(P i (x i))` grows by at most `#t δ` and their sum stays at most
`β + #t δ`. -/
lemma exists_ellVal_eval_piecewise_le_add [DecidableEq σ] [Fintype σ] [Fintype ι] {ρ : ℚ≥0} {h₀ : ℕ}
    {δ β : ℝ≥0} (hδ : δ < 1)
    (h_harmonic : β + 1 < δ * ∑ h ∈ radiusExponents ℓ ρ h₀, ((h : ℝ≥0) + 1)⁻¹)
    (hσ_card : Fintype.card σ * δ ≤ 1) (P : ι → MvPolynomial σ (intQpBar ℓ))
    {x : ι → σ → intQpBar ℓ} (hx : ∀ (i : ι) (j : σ), (ρ : ℝ≥0) ≤ ellVal (x i j).val)
    (hP : ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val ≤ β) (t : Finset σ) :
    ∃ ζ : σ → intQpBar ℓ,
      (∀ j ∈ t, ζ j ^ ℓ ^ h₀ = 1) ∧
      (∀ j ∈ t, ellVal (ζ j - 1).val ≤ (ρ : ℝ≥0)) ∧
      (∀ i : ι, ellVal (MvPolynomial.eval (t.piecewise (fun j : σ ↦ ζ j - 1) (x i)) (P i)).val ≤
        ellVal (MvPolynomial.eval (x i) (P i)).val + #t * δ) ∧
      ∑ i : ι, ellVal (MvPolynomial.eval (t.piecewise (fun j : σ ↦ ζ j - 1) (x i)) (P i)).val ≤
        β + #t * δ := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp, by simpa using hP⟩
  | insert j t hj ih =>
    obtain ⟨ζ, h_pow, h_val, h_each, h_sum⟩ := ih
    -- The points `y i` have the coordinates in `t` moved; now move the coordinate `j`.
    set y : ι → σ → intQpBar ℓ := fun i ↦ t.piecewise (fun k ↦ ζ k - 1) (x i)
    have h_loss : (#t * δ : ℝ≥0) ≤ 1 :=
      (mul_le_mul_left (Nat.cast_le.2 (card_le_univ t)) δ).trans hσ_card
    have h_below : ∑ i : ι, ellVal (MvPolynomial.eval (y i) (P i)).val ≤ (β + 1 : ℝ≥0) :=
      h_sum.trans (mod_cast add_le_add_right h_loss β)
    obtain ⟨ξ, hξ_pow, hξ_val, h_each_step, h_sum_step⟩ :=
      exists_ellVal_eval_update_le_add (j := j) hδ h_harmonic P
        (fun i ↦ by simpa [y, hj] using hx i j) h_below
    have h_old : ∀ k ∈ t, Function.update ζ j ξ k = ζ k :=
      fun k hk ↦ Function.update_of_ne (ne_of_mem_of_not_mem hk hj) ξ ζ
    have h_point (i : ι) : (insert j t).piecewise (fun k ↦ Function.update ζ j ξ k - 1) (x i) =
        Function.update (y i) j (ξ - 1) := by
      rw [piecewise_insert, Function.update_self,
        piecewise_congr t (fun k hk ↦ by rw [h_old k hk]) fun _ _ ↦ rfl]
    have h_card_insert : (#(insert j t) * δ : ℝ≥0∞) = #t * δ + δ := by simp [hj, add_one_mul]
    refine ⟨Function.update ζ j ξ, ?_, ?_, fun i ↦ ?_, ?_⟩
    · simp +contextual [h_old, hξ_pow, h_pow]
    · rw [forall_mem_insert, Function.update_self]
      exact ⟨hξ_val, fun k hk ↦ by simpa only [h_old k hk] using h_val k hk⟩
    · rw [h_point, h_card_insert, ← add_assoc]
      exact (h_each_step i).trans (add_le_add_left (h_each i) _)
    · simp only [h_point, h_card_insert, ← add_assoc]
      exact h_sum_step.trans (add_le_add_left h_sum _)

/-- Let a natural number `s₀`, a rational `ρ > 0`, `β ≥ 0` and `ε > 0` be given. There is an `h₀`
with the following property. Let `P i` be finitely many polynomials over `ℤ̄_ℓ = intQpBar ℓ` in one
set of at most `s₀` variables, and `x i` points whose coordinates have valuation at least `ρ`, with
`∑ i, v(P i (x i)) ≤ β`. Then there are roots of unity `ζ j` of orders dividing `ℓ ^ h₀` with
`v(ζ j - 1) ≤ ρ` for all `j` and `v(P i ((ζ j - 1)_j)) ≤ v(P i (x i)) + ε` for all `i`. -/
theorem exists_rootsOfUnity_ellVal_eval_le_add (s₀ : ℕ) {ρ : ℚ≥0} (hρ : 0 < ρ) (β : ℝ≥0) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ (σ ι : Type) [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ (intQpBar ℓ))
      (x : ι → σ → intQpBar ℓ),
      Fintype.card σ ≤ s₀ →
      (∀ (i : ι) (j : σ), (ρ : ℝ≥0) ≤ ellVal (x i j).val) →
      ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val ≤ β →
      ∃ ζ : σ → intQpBar ℓ,
        (∀ j : σ, ζ j ^ ℓ ^ h₀ = 1) ∧
        (∀ j : σ, ellVal (ζ j - 1).val ≤ (ρ : ℝ≥0)) ∧
        ∀ i : ι, ellVal (MvPolynomial.eval (fun j : σ ↦ ζ j - 1) (P i)).val ≤
          ellVal (MvPolynomial.eval (x i) (P i)).val + ε := by
  classical
  -- Take `h₀` from the harmonic sum and move all coordinates, each with the loss
  -- `δ = min ε 1 / (s₀ + 2)`, so that `δ < 1` and the total loss is at most `min ε 1`.
  set δ : ℝ≥0 := min ε 1 / (s₀ + 2)
  have h_pos : (0 : ℝ≥0) < s₀ + 2 := by positivity
  have hδ_lt : δ < 1 :=
    (div_lt_one h_pos).2 ((min_le_right ε 1).trans_lt (one_lt_two.trans_le le_add_self))
  obtain ⟨h₀, h_harmonic⟩ :
      ∃ h₀ : ℕ, β + 1 < δ * ∑ h ∈ radiusExponents ℓ ρ h₀, ((h : ℝ≥0) + 1)⁻¹ :=
    exists_lt_mul_sum_radiusExponents hρ (β + 1) (by positivity)
  refine ⟨h₀, fun σ ι _ _ P x hσ_card hx hP ↦ ?_⟩
  have h_loss : (Fintype.card σ * δ : ℝ≥0) ≤ min ε 1 :=
    calc (Fintype.card σ * δ : ℝ≥0) ≤ (s₀ + 2) * δ :=
          mul_le_mul_left (le_add_right (mod_cast hσ_card)) δ
      _ = min ε 1 := mul_div_cancel₀ (min ε 1) h_pos.ne'
  obtain ⟨h_loss_ε, h_loss_one⟩ := le_min_iff.1 h_loss
  obtain ⟨ζ, h_pow, h_val, h_each, -⟩ :=
    exists_ellVal_eval_piecewise_le_add hδ_lt h_harmonic h_loss_one P hx hP univ
  refine ⟨ζ, fun j ↦ h_pow j (mem_univ j), fun j ↦ h_val j (mem_univ j), fun i ↦ ?_⟩
  calc ellVal (MvPolynomial.eval (fun j : σ ↦ ζ j - 1) (P i)).val
      = ellVal (MvPolynomial.eval (univ.piecewise (fun j : σ ↦ ζ j - 1) (x i)) (P i)).val := by
        rw [piecewise_univ]
    _ ≤ ellVal (MvPolynomial.eval (x i) (P i)).val + Fintype.card σ * δ := h_each i
    _ ≤ ellVal (MvPolynomial.eval (x i) (P i)).val + ε := add_le_add_right (mod_cast h_loss_ε) _

end New.Selmer

end

end GrhPort4

-- New.Congruences.Selmer.GeneralTheorem
section GrhPort5

/-!
# Twisting, general form

For finitely many Selmer data and Stickelberger systems (under the hypotheses of
`New.Selmer.exists_anticyclotomic_twist`) there is one anticyclotomic character whose first `m`
powers have short Selmer groups, values of small valuation at the elements of the systems, and
values far from `1` at the tame generators. The character is `∏ ζ_𝔮 ^ λ_𝔮`, with the `λ_𝔮` of
`New.Selmer.exists_twistPolynomials` and roots of unity `ζ_𝔮` from
`New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add`.

* `New.Selmer.IsSmallTwist`: the bounds for one character.
* `New.Selmer.exists_rootsOfUnity_ellVal_eval_le`: roots of unity that serve all powers up to `m`.
* `New.Selmer.exists_anticyclotomic_twist`: one twist that works for all powers up to `m`.

Notions from other files:
* `New.Selmer.SelmerDatum ℓ S₀ g₀ O n`: a lattice `T = O ^ n` with an action of `Gal(Ω/E)`
  unramified outside `S₀`, local conditions above `ℓ`, and the number `β_T`, which includes the
  valuations of `det(ρ g - 1)` for `g = g₀` and its conjugate inverse. `TwistedLengthLe Q ψ b`
  says that its Selmer group `Sel_Q(T ψ)` has normalised length at most `b` over all large
  coefficient rings (`CoeffRing.normLength`: `len (O / ℓ) = 1`).
* `New.Selmer.StickelbergerSystem ℓ S₀ g₀`: a character `ϑ` unramified outside `S₀` with
  `ϑ g₀ ≠ 1`, elements `Θ_Q` of the group rings of class groups `Cl_Q` with a norm relation, and
  the number `β`.
* `New.Selmer.TwistPolynomials T Y s₀ r N`: an auxiliary set `Q` of at most `s₀ / 2` primes,
  homomorphisms `λ_𝔮` to `ℤ / ℓ ^ N` for `𝔮 ∈ Q`, and for each datum and system a polynomial in
  variables indexed by `Q` with a point whose coordinates have valuation at least `r`.
* `New.ellVal`: the valuation `v` on `PadicAlgCl ℓ` with `v(ℓ) = 1`, read in `[0, ∞]`.
-/

noncomputable section

namespace New.Selmer

open Finset Filter Module MvPolynomial IsDiscreteValuationRing IsLocalRing

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)}
  {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  {O : CoeffRing ℓ} (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.1 (n i))
  (Y : κ → StickelbergerSystem ℓ S₀ g₀)

open scoped Classical in
/-- The conclusions of the general twisting theorem for Selmer data `T i`, Stickelberger systems
`Y k`, a bound `ε`, a set of primes `Q` and one character `ψ`. The datum `T i` is a lattice
`O ^ n i` with a Galois action unramified outside `S₀`, local conditions above `ℓ` and a finite
number `β_T = (T i).β`, a sum of lengths of `O`-modules. The system `Y k` has elements
`Θ_Q = (Y k).element Q` of the group rings of class groups `Cl_Q` and a finite number
`β = (Y k).β`, a sum of valuations. The element `g₀` enters the bounds through `β_T` and `β`.
Below, `v` is the valuation `ellVal` with `v(ℓ) = 1`. -/
structure IsSmallTwist (ε : ℝ≥0) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ) :
    Prop where
  /-- `ψ` comes by `y ↦ y / ȳ` from an idele class character of tame level `Q` trivial above `ℓ`;
  so it is locally constant, anticyclotomic, unramified outside `Q ∪ Q̄` and trivial on the
  decomposition groups above `ℓ`. -/
  isFromU1 : IsFromU1 (placesDividing E ℓ) Q ψ
  /-- The order of `ψ` is a power of `ℓ`. -/
  exists_pow_eq_one : ∃ h : ℕ, ψ ^ ℓ ^ h = 1
  /-- `ψ` is ramified at every prime of `Q`. -/
  ramified : ∀ v ∈ Q, ∃ g ∈ inertiaAbove {v}, ψ g ≠ 1
  /-- (a) `len Sel_Q(T ψ) ≤ β_T + ε` for each datum, with lengths scaled so that
  `len (O / ℓ) = 1`. -/
  length_le (i : ι) : (T i).TwistedLengthLe Q ψ (O.normLength (T i).β + ε)
  /-- (b) `v(ψ(Θ_Q)) ≤ β + ε` for each system. -/
  ellVal_value_le (k : κ) : ellVal (groupRingEval ψ ((Y k).element Q)) ≤ (Y k).β + ε
  /-- (c) `∑ v(ψ(γ_w) - 1) ≤ ε`, over `w ∈ Q ∪ Q̄`, for any tame generators `γ_w` at any places
  `A w` above `w`. -/
  sum_le_of_isTameGenerator (A : FinPlace E → ClosurePlace)
    (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    (γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w))
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (γ w) - 1) ≤ ε

/-- If `ψ` satisfies `IsSmallTwist T Y ε Q ψ` (the conclusions of the general twisting theorem with
bound `ε`), then it satisfies `IsSmallTwist T Y ε' Q ψ` for every `ε' ≥ ε`. -/
lemma IsSmallTwist.mono {ε ε' : ℝ≥0} {Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl ℓ}
    (hψ : IsSmallTwist T Y ε Q ψ) (hε : ε ≤ ε') : IsSmallTwist T Y ε' Q ψ :=
  { hψ with
    length_le i := (hψ.length_le i).mono (by gcongr)
    ellVal_value_le k := (hψ.ellVal_value_le k).trans (by gcongr)
    sum_le_of_isTameGenerator A hA γ hγ :=
      (hψ.sum_le_of_isTameGenerator A hA γ hγ).trans (by gcongr) }

variable {T Y} in
open scoped Classical in
/-- If `ψ` is a small twist (`IsSmallTwist T Y ε Q ψ`), then the sum of `ellVal (ψ γ_w - 1)` over
`w ∈ Q ∪ Q.image star` is at most `ε`. Here `γ_w` is the chosen tame generator
(`(hA w).tameGenerator`) at the place `A w` above `w`. -/
lemma IsSmallTwist.sum_ellVal_tameGenerator_sub_one_le {ε : ℝ≥0} {Q : Finset (FinPlace E)}
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsSmallTwist T Y ε Q ψ) (A : FinPlace E → ClosurePlace)
    (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w) :
    ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (hA w).tameGenerator - 1) ≤ ε :=
  hψ.sum_le_of_isTameGenerator A hA _ fun w ↦ (hA w).isTameGenerator_tameGenerator

open Pointwise in
omit [NumberField.IsCMField E] in
/-- Let `ψ` be a locally constant character of `Gal(Ω/E)` with `ψ ^ q = 1`. Let `A` be a place of
`Ω` (a valuation subring) above `w` at which `q` is a unit. Let `γ` be a tame generator of the
inertia group of `A`: for each `n` that is a unit at `A`, it multiplies an `n`-th root of some
uniformiser of `E` by a primitive `n`-th root of unity. Then `ψ` maps every element of an inertia
group above `w` to a power of `ψ γ`. -/
lemma exists_map_eq_map_pow_of_isTameGenerator {C : Type} [CommMonoid C] {ψ : Gal(Ω/E) →* C}
    (hψ : IsLocallyConstant ψ) {q : ℕ} (hq : ψ ^ q = 1) {w : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A w) (hqA : A.valuation q = 1) {γ : inertiaGroup Gal(Ω/E) A}
    (hγ : IsTameGenerator γ) {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove {w}) :
    ∃ a : ℕ, ψ g = ψ γ ^ a := by
  -- The inertia groups above `w` are conjugate, and `ψ` is constant on conjugacy classes.
  obtain ⟨w', rfl, A', hA', hg⟩ := hg
  obtain ⟨s, rfl⟩ : ∃ s : Gal(Ω/E), s • A' = A := hA'.exists_smul Gal(Ω/E) hA
  have h_conj : ψ (s * g * s⁻¹) = ψ g := by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have h_near : ∀ᶠ u : Gal(Ω/E) in nhds 1, u ∈ inertiaGroup Gal(Ω/E) (s • A') → ψ u = 1 :=
    (hψ.eventually_eq 1).mono fun u hu _ ↦ hu.trans (map_one ψ)
  have h_power : ∃ a : ℕ, ψ (s * g * s⁻¹) = ψ γ ^ a :=
    (hA.exists_eq_pow_and_apply_conj_eq_pow hγ ψ h_near hqA (fun u _ ↦ DFunLike.congr_fun hq u)
      ⟨s * g * s⁻¹, hg.conj s⟩).left
  rwa [h_conj] at h_power

/-- Evaluation at `x` of `P` with `f j` put for the variable `j` is evaluation of `P` at the values
of the `f j` at `x`. -/
lemma eval_aeval {σ R : Type*} [CommSemiring R] (x : σ → R) (f : σ → MvPolynomial σ R)
    (P : MvPolynomial σ R) :
    eval x (aeval f P) = eval (fun j : σ ↦ eval x (f j)) P := by
  rw [map_aeval, algebraMap_eq, show (eval x).comp C = RingHom.id R from RingHom.ext eval_C]
  rfl

/-- A finite length `b` has finite normalised length `O.normLength b` (the multiple of `b` by the
valuation of a uniformiser of `O`). -/
lemma normLength_ne_top {b : ℕ∞} (hb : b ≠ ⊤) : O.normLength b ≠ ⊤ := by
  lift b to ℕ using hb
  exact ENNReal.coe_ne_top

/-- For a natural number `s` and `ε > 0` there is a rational `r > 0` with `s r ≤ ε`. -/
lemma exists_nnrat_mul_le (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r : ℚ≥0, 0 < r ∧ s * (r : ℝ≥0) ≤ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_mul_lt hε (s : ℝ≥0)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  have h_le : ((1 / (k + 1) : ℚ≥0) : ℝ≥0) ≤ δ := by simpa using hk.le
  exact ⟨1 / (k + 1), by positivity, le_trans (by gcongr) hδ.le⟩

namespace TwistPolynomials

variable {T Y} {s₀ N : ℕ} {r : ℚ≥0} (X : TwistPolynomials T Y s₀ r N) {ζ : X.auxPrimes → intQpBar ℓ}

/-- The character `ψ = ∏ ζ_𝔮 ^ λ_𝔮`, a product over the primes `𝔮` of `X.auxPrimes`, for twist
polynomials `X` with homomorphisms `λ_𝔮 = X.primeChar 𝔮` to `ℤ / ℓ ^ N`, and for roots of unity
`ζ_𝔮` of order dividing `ℓ ^ N` in the ring `intQpBar ℓ` of integers of `PadicAlgCl ℓ`. The
parameters `s₀` (at least twice the number of primes) and `r` (a lower bound for the valuations of
the points of `X`) play no part in the definition. -/
abbrev twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    Gal(Ω/E) →* PadicAlgCl ℓ :=
  pointChar X.primeChar (fun v ↦ (ζ v : PadicAlgCl ℓ)) hζ

/-- The value of the twist at `g` is `∏ ζ_𝔮 ^ λ_𝔮(g)`, with `λ_𝔮(g)` read in `[0, ℓ ^ N)`. -/
lemma twist_apply (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (g : Gal(Ω/E)) :
    X.twist hζ g = ∏ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ (X.primeChar v g).toAdd.val :=
  rfl

/-- If each `ζ_𝔮` has order dividing `ℓ ^ N`, then so does each `ζ_𝔮 ^ j`. -/
lemma coe_pow_apply_pow_eq_one (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (j : ℕ)
    (v : X.auxPrimes) : ((ζ ^ j) v : PadicAlgCl ℓ) ^ ℓ ^ N = 1 := by
  rw [Pi.pow_apply, SubmonoidClass.coe_pow, pow_right_comm, hζ v, one_pow]

/-- The power `ψ ^ j` of the twist `ψ = ∏ ζ_𝔮 ^ λ_𝔮` by roots of unity `ζ_𝔮` of order dividing
`ℓ ^ N` is the twist by the `ζ_𝔮 ^ j`, which again have order dividing `ℓ ^ N`. -/
lemma twist_pow (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (j : ℕ) :
    X.twist hζ ^ j = X.twist (ζ := ζ ^ j) (X.coe_pow_apply_pow_eq_one hζ j) := by
  ext g
  simp [← prod_pow, pow_right_comm]

/-- The twist by roots of unity of order dividing `ℓ ^ N` has order dividing `ℓ ^ N`. -/
lemma twist_pow_eq_one (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    X.twist hζ ^ ℓ ^ N = 1 := by
  ext g
  simp [← prod_pow, pow_right_comm, hζ]

/-- Let `Q = X.auxPrimes` be the auxiliary primes of the twist polynomials `X`, and let
`ψ = X.twist hζ` be the twist by `ℓ ^ N`-th roots of unity `ζ v`, for `v ∈ Q`. Then `ψ` is locally
constant and `ψ(Art y) = η(y / ȳ)` for a character `η` of the finite ideles of `E` that is trivial
on `Eˣ` and on the ideles that are units away from `ℓ`, arbitrary above `ℓ` and congruent to `1` at
the primes of `Q` not above `ℓ`. -/
lemma isFromU1_twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    IsFromU1 (placesDividing E ℓ) X.auxPrimes (X.twist hζ) :=
  isFromU1_pointChar hζ fun v _ ↦ (X.isFromU1_primeChar v).mono (by simp)

/-- Let `X` be twist polynomials for the Selmer data `T` and the Stickelberger systems `Y`. Of `X`
only two parts enter: the set of primes `X.auxPrimes` of `E` and, for each prime `u` in it, a
homomorphism `λ_u = X.primeChar u` from `Gal(Ω/E)` to `ℤ / ℓ ^ N` that is onto on inertia at `u`
and unramified outside `u` and its conjugate. Let `ζ u` be `ℓ ^ N`-th roots of unity in the ring
`intQpBar ℓ` of integers of `PadicAlgCl ℓ`, and let `ψ = X.twist hζ = ∏ (ζ u) ^ λ_u`. For a prime
`v` of `X.auxPrimes` and `w` equal to `v` or to its conjugate `star v`, the character `ψ` takes
the value `ζ v` on some element of an inertia group above `w`. -/
lemma exists_mem_inertiaAbove_twist_eq (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (v : X.auxPrimes) {w : FinPlace E} (hw : w = v ∨ w = star (v : FinPlace E)) :
    ∃ g ∈ inertiaAbove {w}, X.twist hζ g = ζ v := by
  obtain ⟨g, ⟨v', rfl, A, hA, hg⟩, h_one⟩ :
      ∃ g ∈ inertiaAbove {v.val}, X.primeChar v g = Multiplicative.ofAdd 1 :=
    X.exists_eq_ofAdd_one v
  -- The other `X.primeChar u` are unramified at `v`, because `v` is neither `u` nor its conjugate.
  have h_other (u : X.auxPrimes) (hu : u ≠ v) : X.primeChar u g = 1 := by
    refine (X.isFromU1_primeChar u).eq_one_of_mem_inertiaAbove g ⟨v, ?_, A, hA, hg⟩
    obtain ⟨-, -, hv_star : star v.val ∉ X.auxPrimes, -⟩ := X.auxiliary v v.property
    have h_star : star v.val ≠ u.val := (ne_of_mem_of_not_mem u.property hv_star).symm
    simp [Set.conjClosure, Subtype.coe_ne_coe.2 hu.symm, h_star]
  have h_value : X.twist hζ g = ζ v := by
    rw [twist_apply, Fintype.prod_eq_single v fun u hu ↦ by simp [h_other u hu], h_one, toAdd_ofAdd,
      ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (hζ v), pow_one]
  obtain rfl | rfl := hw
  · exact ⟨g, ⟨v, rfl, A, hA, hg⟩, h_value⟩
  · -- The element `idOrConjInv false g = (c g c)⁻¹`, for complex conjugation `c`, is inertial at
    -- the conjugate of `v`, and `ψ` takes the same value on it.
    have h_mem : idOrConjInv false g ∈ inertiaAbove {star v.val} :=
      ⟨star v.val, rfl, conjPlace A, hA.conjPlace_star, inv_mem hg.conjPlace_conjGal⟩
    have h_conj : X.twist hζ (idOrConjInv false g) = X.twist hζ g :=
      (X.isFromU1_twist hζ).apply_idOrConjInv false g
    exact ⟨idOrConjInv false g, h_mem, h_conj.trans h_value⟩

/-- Let `X` be twist polynomials, with auxiliary primes `X.auxPrimes` and homomorphisms `λ_u` from
`Gal(Ω/E)` to `ℤ / ℓ ^ N`, one for each prime `u` of `X.auxPrimes`. Let `ζ u` be `ℓ ^ N`-th roots of
unity and `ψ = X.twist hζ = ∏ (ζ u) ^ λ_u`. Let `S₀` contain the places above `ℓ`, let `v` be an
auxiliary prime and `w` be `v` or its conjugate. For a generator `γ` of tame inertia at a place `A`
of `Ω` above `w`, the valuation of `ψ γ - 1` is at most that of `ζ v - 1`, since `ζ v` is a power of
`ψ γ`. -/
lemma ellVal_twist_tameGenerator_sub_one_le
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (v : X.auxPrimes) {w : FinPlace E}
    (hw : w = v ∨ w = star (v : FinPlace E)) {A : ClosurePlace} (hA : IsPlaceOver A w)
    {γ : inertiaGroup Gal(Ω/E) A} (hγ : IsTameGenerator γ) :
    ellVal (X.twist hζ γ - 1) ≤ ellVal (ζ v - 1).val := by
  have hwℓ : w ∉ placesDividing E ℓ := by
    obtain ⟨hv : v.val ∉ S₀, -, -, hv_star : star v.val ∉ S₀⟩ := X.auxiliary v v.property
    obtain rfl | rfl := hw
    exacts [fun hvℓ ↦ hv (hS₀ hvℓ), fun hvℓ ↦ hv_star (hS₀ hvℓ)]
  obtain ⟨g, hg, h_value⟩ : ∃ g ∈ inertiaAbove {w}, X.twist hζ g = ζ v :=
    X.exists_mem_inertiaAbove_twist_eq hζ v hw
  obtain ⟨a, ha⟩ : ∃ a : ℕ, X.twist hζ g = X.twist hζ γ ^ a :=
    exists_map_eq_map_pow_of_isTameGenerator (X.isFromU1_twist hζ).isLocallyConstant
      (X.twist_pow_eq_one hζ) hA (by simp [hA.valuation_natCast_eq_one_iff.2 hwℓ]) hγ hg
  have h_fin : IsOfFinOrder (X.twist hζ γ) := isOfFinOrder_iff_pow_eq_one.2
    ⟨ℓ ^ N, NeZero.pos _, DFunLike.congr_fun (X.twist_pow_eq_one hζ) _⟩
  refine ellVal_le_ellVal ?_
  calc
    ‖(ζ v - 1).val‖ = ‖X.twist hζ γ ^ a - 1‖ := by
      rw [← ha, h_value, AddSubgroupClass.coe_sub, OneMemClass.coe_one]
    _ ≤ ‖X.twist hζ γ - 1‖ :=
      Period.norm_pow_sub_one_le_norm_sub_one h_fin.norm_eq_one.le a

open scoped Classical in
/-- Let `X` be twist polynomials, with a set `X.auxPrimes` of at most `s₀ / 2` auxiliary primes and
homomorphisms `λ_v` from `Gal(Ω/E)` to `ℤ / ℓ ^ N`, one for each prime `v` of `X.auxPrimes`. Let
`ζ v` be `ℓ ^ N`-th roots of unity and `ψ = X.twist hζ = ∏ (ζ v) ^ λ_v`. Let `S₀` contain the
places above `ℓ`, and let all `ζ v - 1` have valuation at most `r`, for the valuation `ellVal`
that is `1` at `ℓ`. For any generators `γ w` of tame inertia at places `A w` of `Ω` above `w`, the
sum of the valuations of `ψ (γ w) - 1`, over the primes `w` of `X.auxPrimes` and their conjugates,
is at most `s₀ r`. -/
lemma sum_ellVal_twist_tameGenerator_sub_one_le
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (h_far : ∀ v : X.auxPrimes, ellVal (ζ v - 1).val ≤ (r : ℝ≥0))
    {A : FinPlace E → ClosurePlace} (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    {γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w)}
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    ∑ w ∈ X.auxPrimes ∪ X.auxPrimes.image star, ellVal (X.twist hζ (γ w) - 1) ≤ s₀ * (r : ℝ≥0) := by
  have h_term : ∀ w ∈ X.auxPrimes ∪ X.auxPrimes.image star,
      ellVal (X.twist hζ (γ w) - 1) ≤ (r : ℝ≥0) := by
    intro w hw
    obtain ⟨v, hv⟩ : ∃ v : X.auxPrimes, w = v ∨ w = star v.val := by
      obtain hw | hw := mem_union.1 hw
      · exact ⟨⟨w, hw⟩, .inl rfl⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
        exact ⟨⟨v, hv⟩, .inr rfl⟩
    exact (X.ellVal_twist_tameGenerator_sub_one_le hζ hS₀ v hv (hA w) (hγ w)).trans (h_far v)
  have h_card : #(X.auxPrimes ∪ X.auxPrimes.image star) ≤ s₀ := by
    grw [card_union_le, card_image_le, ← two_mul, X.two_mul_card_le]
  grw [sum_le_card_nsmul _ _ _ h_term, h_card, nsmul_eq_mul]

open scoped Classical in
/-- Let `T i` be Selmer data and `Y k` Stickelberger systems. Let `X` be twist polynomials with
primes `Q = X.auxPrimes`, let `ζ v` be `ℓ ^ N`-th roots of unity for `v ∈ Q`, let `ψ = X.twist hζ`
and let `x` be the point `(ζ v - 1)_v`. The valuation of `X.datumPoly i` at `x` bounds the length of
the Selmer group of `T i` twisted by `ψ` when it is below `O.normLength (T i).β + 1`, and the value
of `X.systemPoly k` at `x` is `ψ(Θ_Q)`. Suppose that `S₀` contains the places above `ℓ`, that all
`ζ v - 1` have valuation at most `r`, with `s₀ r ≤ ε < 1`, and that these polynomials have at `x`
valuation at most `O.normLength (T i).β + ε` and `(Y k).β + ε`. Then `ψ` satisfies `IsSmallTwist`:
it is anticyclotomic of tame level `Q`, of `ℓ`-power order and ramified at every prime of `Q`; the
Selmer lengths are at most `O.normLength (T i).β + ε`; the valuations of the `ψ(Θ_Q)` are at most
`(Y k).β + ε`; and the valuations of `ψ(γ_w) - 1`, for generators `γ_w` of tame inertia above the
primes `w` of `Q` and their conjugates, have sum at most `ε`. -/
lemma isSmallTwist_twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) {ε : ℝ≥0} (hε : ε < 1) (hr : s₀ * (r : ℝ≥0) ≤ ε)
    (h_far : ∀ v : X.auxPrimes, ellVal (ζ v - 1).val ≤ (r : ℝ≥0))
    (h_datum : ∀ i : ι,
      ellVal (eval (fun v : X.auxPrimes ↦ ζ v - 1) (X.datumPoly i)).val ≤ O.normLength (T i).β + ε)
    (h_system : ∀ k : κ,
      ellVal (eval (fun v : X.auxPrimes ↦ ζ v - 1) (X.systemPoly k)).val ≤ (Y k).β + ε) :
    IsSmallTwist T Y ε X.auxPrimes (X.twist hζ) where
  isFromU1 := X.isFromU1_twist hζ
  exists_pow_eq_one := ⟨N, X.twist_pow_eq_one hζ⟩
  ramified v hv := by
    obtain ⟨g, hg, h_value⟩ : ∃ g ∈ inertiaAbove {v}, X.twist hζ g = ζ ⟨v, hv⟩ :=
      X.exists_mem_inertiaAbove_twist_eq hζ ⟨v, hv⟩ (.inl rfl)
    have h_finite : ellVal (ζ ⟨v, hv⟩ - 1).val ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (h_far _)
    exact ⟨g, hg, by simpa [h_value, ellVal_eq_top_iff, sub_eq_zero] using h_finite⟩
  length_le i := by
    have h_lt : O.normLength (T i).β + ε < O.normLength (T i).β + 1 :=
      ENNReal.add_lt_add_left (normLength_ne_top (T i).β_ne_top) (mod_cast hε)
    exact (X.length_le ζ hζ i ((h_datum i).trans_lt h_lt)).mono (h_datum i)
  ellVal_value_le k := (congrArg ellVal (X.groupRingEval_eq_eval ζ hζ k)).trans_le (h_system k)
  sum_le_of_isTameGenerator _ hA _ hγ :=
    (X.sum_ellVal_twist_tameGenerator_sub_one_le hζ hS₀ h_far hA hγ).trans (mod_cast hr)

end TwistPolynomials

/-- Let natural numbers `s₀` and `m ≥ 1`, a rational `r > 0`, finitely many finite bounds `β i` and
`ε > 0` be given, and write `v` for the valuation `ellVal` on the ring `intQpBar ℓ` of integers of
`PadicAlgCl ℓ`. There is an `h₀` with the following property. If the `P i` are integral polynomials
in at most `s₀` variables and the coordinates of the points `x i` have valuation at least `r`, with
`v(P i (x i)) ≤ β i`, then there are roots of unity `ζ_u` of order dividing `ℓ ^ h₀`, one for each
variable `u`, with `v(ζ_u - 1) ≤ r / m` and `v(P i ((ζ_u ^ j - 1)_u)) ≤ v(P i (x i)) + ε` for
`1 ≤ j ≤ m`. -/
lemma exists_rootsOfUnity_ellVal_eval_le (s₀ : ℕ) {m : ℕ} (hm : 1 ≤ m) {r : ℚ≥0} (hr : 0 < r)
    [Finite ι] {β : ι → ℝ≥0∞} (hβ : ∀ i : ι, β i ≠ ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ (σ : Type) [Fintype σ] (P : ι → MvPolynomial σ (intQpBar ℓ))
      (x : ι → σ → intQpBar ℓ), Fintype.card σ ≤ s₀ →
      (∀ (i : ι) (u : σ), (r : ℝ≥0) ≤ ellVal (x i u).val) →
      (∀ i : ι, ellVal (eval (x i) (P i)).val ≤ β i) →
      ∃ ζ : σ → intQpBar ℓ,
        (∀ u : σ, ζ u ^ ℓ ^ h₀ = 1) ∧
        (∀ u : σ, ellVal (ζ u - 1).val ≤ (↑(r / m) : ℝ≥0)) ∧
        ∀ i : ι, ∀ j ∈ Set.Icc 1 m,
          ellVal (eval (fun u : σ ↦ ζ u ^ j - 1) (P i)).val ≤
            ellVal (eval (x i) (P i)).val + ε := by
  -- Apply the case of one exponent to the polynomials `P^{(j)}` that arise from `P` by putting
  -- `(1 + X) ^ j - 1` for each variable `X`, with points `x'` such that `(1 + x') ^ j = 1 + x`.
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ≥0∞) = ∑ p : ι × Set.Icc 1 m, β p.1 :=
    ENNReal.canLift.prf _ (ENNReal.sum_ne_top.2 fun p _ ↦ hβ p.1)
  obtain ⟨h₀, h_roots⟩ :=
    exists_rootsOfUnity_ellVal_eval_le_add (ℓ := ℓ) s₀ (show 0 < r / m by positivity) B hε
  refine ⟨h₀, fun σ _ P x h_card hx hP ↦ ?_⟩
  let Ppow (p : ι × Set.Icc 1 m) : MvPolynomial σ (intQpBar ℓ) :=
    aeval (fun u : σ ↦ ((1 + X u) ^ (p.2 : ℕ) - 1 : MvPolynomial σ (intQpBar ℓ))) (P p.1)
  have eval_Ppow (p : ι × Set.Icc 1 m) (y : σ → intQpBar ℓ) :
      eval y (Ppow p) = eval (fun u : σ ↦ (1 + y u) ^ (p.2 : ℕ) - 1) (P p.1) := by
    simp only [Ppow, eval_aeval, map_sub, map_pow, map_add, map_one, eval_X]
  have h_point : ∀ (p : ι × Set.Icc 1 m) (u : σ), ∃ x' : intQpBar ℓ,
      (1 + x') ^ (p.2 : ℕ) - 1 = x p.1 u ∧ (↑(r / m) : ℝ≥0) ≤ ellVal x'.val :=
    fun p u ↦ exists_one_add_pow_eq p.2.property (hx p.1 u)
  choose x' hx'_pow hx'_val using h_point
  have h_eq (p : ι × Set.Icc 1 m) : eval (x' p) (Ppow p) = eval (x p.1) (P p.1) := by
    simp only [eval_Ppow, hx'_pow]
  have h_sum : ∑ p : ι × Set.Icc 1 m, ellVal (eval (x' p) (Ppow p)).val ≤ B := by
    simpa only [hB, h_eq] using sum_le_sum fun p _ ↦ hP p.1
  obtain ⟨ζ, hζ, hζ_far, hζ_val⟩ : ∃ ζ : σ → intQpBar ℓ,
      (∀ u : σ, ζ u ^ ℓ ^ h₀ = 1) ∧
      (∀ u : σ, ellVal (ζ u - 1).val ≤ (↑(r / m) : ℝ≥0)) ∧
      ∀ p : ι × Set.Icc 1 m, ellVal (eval (fun u : σ ↦ ζ u - 1) (Ppow p)).val ≤
        ellVal (eval (x' p) (Ppow p)).val + ε :=
    h_roots σ (ι × Set.Icc 1 m) Ppow x' h_card hx'_val h_sum
  refine ⟨ζ, hζ, hζ_far, fun i j hj ↦ ?_⟩
  simpa only [h_eq, eval_Ppow, add_sub_cancel] using hζ_val (i, ⟨j, hj⟩)

/-- The twisting theorem, general form. Let `E` be a CM number field inside the algebraic closure
`Ω` of `ℚ`, let `ℓ` be a prime, `v` the valuation of `PadicAlgCl ℓ` with `v(ℓ) = 1`, and `O` the
ring of integers of a finite Galois extension of `ℚ_ℓ`; lengths are scaled so that
`len (O / ℓ) = 1`. Let `S₀` be a finite set of places of `E` that contains those above `ℓ`, and let
`g₀` be inertial at a place of `S₀` prime to `ℓ`. Finitely many objects of two kinds are given.
* A Selmer datum `T i` is a lattice over `O` with an action `ρ` of `Gal(Ω/E)` unramified outside
  `S₀` and local conditions above `ℓ`. Its number `β_T` is a finite sum of lengths: a global term,
  local terms at places of `S₀` prime to `ℓ`, and the valuations of `det(ρ g - 1)` for `g = g₀` and
  for the inverse of its complex conjugate.
* A Stickelberger system `Y k` has a character `ϑ` and elements `Θ_Q` of the group rings of class
  groups `Cl_Q` with a norm relation. Its number `β` is the valuation of the trivial character at
  `Θ_∅` plus a multiple of `v(ϑ g₀ - 1)`.

The ring `O` is large enough: `IsTorsionLevel T M` says that `M > β_T + 1` for each datum and that
the residue field of `O` has more than `2 rank(T i) a + 1` elements, where `a` is the unscaled
length of `O / ℓ ^ M` (`frequently_lt_card_residueField` gives such rings). Let `m ≥ 1` and `ε > 0`.
Then there are an auxiliary set `Q` (primes of prime norm such that neither they nor their
conjugates lie in `S₀` and their conjugates lie outside `Q`) and a character `ψ` of `Gal(Ω/E)` such
that each `χ` among `ψ, …, ψ ^ m` satisfies `IsSmallTwist`. That is, `χ` comes by `y ↦ y / ȳ` from
an idele class character of tame level `Q` trivial above `ℓ`, has `ℓ`-power order, is ramified at
every prime of `Q`, and
* the Selmer group of each `T i` twisted by `χ` has length at most `β_T + ε`;
* `v(χ(Θ_Q)) ≤ β + ε` for each `Y k`;
* `∑ v(χ(γ_w) - 1) ≤ ε`, over the primes `w` of `Q` and their conjugates, for any generators `γ_w`
  of tame inertia above `w`. -/
theorem exists_anticyclotomic_twist [Finite ι] [Finite κ] (hS₀ : placesDividing E ℓ ⊆ S₀)
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) {M : ℕ} (hM : IsTorsionLevel T M)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ),
      IsAuxiliary S₀ Q ∧ ∀ j ∈ Set.Icc 1 m, IsSmallTwist T Y ε Q (ψ ^ j) := by
  -- The polynomials of the twists come with points at which they have small valuation. Roots of
  -- unity `ζ` are found such that, for all data, systems and exponents `j ≤ m` at once, the
  -- valuations at `ζ ^ j - 1` exceed these by at most `ε / 2`.
  wlog hε_one : ε < 1 generalizing ε with h_small
  · obtain ⟨Q, ψ, hQ, hψ⟩ := h_small one_half_pos one_half_lt_one
    exact ⟨Q, ψ, hQ, fun j hj ↦ (hψ j hj).mono T Y (one_half_lt_one.le.trans (not_lt.1 hε_one))⟩
  -- Choose `s₀`, then `r`, then `h₀`, and only then the level `N ≥ h₀` and the polynomials.
  obtain ⟨s₀, hs₀, h_eventually⟩ : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ r : ℚ≥0, 0 < r → s₀ * r < 1 →
      ∀ᶠ N : ℕ in atTop, Nonempty (TwistPolynomials T Y s₀ r N) :=
    exists_twistPolynomials T Y hg₀ hM
  obtain ⟨r, hr_pos, hr_ε⟩ : ∃ r : ℚ≥0, 0 < r ∧ s₀ * (r : ℝ≥0) ≤ ε / 2 :=
    exists_nnrat_mul_le s₀ (half_pos hε)
  have hr_one : s₀ * r < 1 := mod_cast (hr_ε.trans (half_le_self hε.le)).trans_lt hε_one
  let β : ι ⊕ κ → ℝ≥0∞ := Sum.elim (fun i ↦ O.normLength (T i).β) fun k ↦ (Y k).β
  have hβ : ∀ s : ι ⊕ κ, β s ≠ ⊤ :=
    Sum.forall.2 ⟨fun i ↦ normLength_ne_top (T i).β_ne_top, fun k ↦ (Y k).β_ne_top⟩
  obtain ⟨h₀, h_roots⟩ := exists_rootsOfUnity_ellVal_eval_le (ℓ := ℓ) s₀ hm hr_pos
    (β := fun s ↦ β s + 1) (fun s ↦ ENNReal.add_ne_top.2 ⟨hβ s, ENNReal.one_ne_top⟩) (half_pos hε)
  obtain ⟨N, ⟨X⟩, hN⟩ : ∃ N : ℕ, Nonempty (TwistPolynomials T Y s₀ r N) ∧ h₀ ≤ N :=
    ((h_eventually r hr_pos hr_one).and (eventually_ge_atTop h₀)).exists
  let P : ι ⊕ κ → MvPolynomial X.auxPrimes (intQpBar ℓ) := Sum.elim X.datumPoly X.systemPoly
  let x : ι ⊕ κ → X.auxPrimes → intQpBar ℓ := Sum.elim X.datumPoint X.systemPoint
  have hx : ∀ (s : ι ⊕ κ) (v : X.auxPrimes), (r : ℝ≥0) ≤ ellVal (x s v).val :=
    Sum.forall.2 ⟨X.le_ellVal_datumPoint, X.le_ellVal_systemPoint⟩
  have hP : ∀ s : ι ⊕ κ, ellVal (eval (x s) (P s)).val ≤ β s + s₀ * (r : ℝ≥0) :=
    Sum.forall.2 ⟨X.ellVal_datumPoly_le, X.ellVal_systemPoly_le⟩
  have h_card : Fintype.card X.auxPrimes ≤ s₀ := by
    simpa using (Nat.le_mul_of_pos_left _ two_pos).trans X.two_mul_card_le
  have hP_one (s : ι ⊕ κ) : ellVal (eval (x s) (P s)).val ≤ β s + 1 :=
    (hP s).trans (add_le_add_right (mod_cast hr_one.le) (β s))
  obtain ⟨ζ, hζ, hζ_far, hζ_val⟩ : ∃ ζ : X.auxPrimes → intQpBar ℓ,
      (∀ v : X.auxPrimes, ζ v ^ ℓ ^ h₀ = 1) ∧
      (∀ v : X.auxPrimes, ellVal (ζ v - 1).val ≤ (↑(r / m) : ℝ≥0)) ∧
      ∀ s : ι ⊕ κ, ∀ j ∈ Set.Icc 1 m, ellVal (eval (fun v : X.auxPrimes ↦ ζ v ^ j - 1) (P s)).val ≤
        ellVal (eval (x s) (P s)).val + (ε / 2 : ℝ≥0) :=
    h_roots X.auxPrimes P x h_card hx hP_one
  have hζ_N (v : X.auxPrimes) : (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1 := by
    rw [← Nat.add_sub_of_le hN, pow_add, pow_mul, ← SubmonoidClass.coe_pow, hζ]
    simp
  have h_value (s : ι ⊕ κ) {j : ℕ} (hj : j ∈ Set.Icc 1 m) :
      ellVal (eval (fun v ↦ (ζ ^ j) v - 1) (P s)).val ≤ β s + ε :=
    calc
      ellVal (eval (fun v ↦ (ζ ^ j) v - 1) (P s)).val
          ≤ ellVal (eval (x s) (P s)).val + (ε / 2 : ℝ≥0) := hζ_val s j hj
      _ ≤ β s + s₀ * (r : ℝ≥0) + (ε / 2 : ℝ≥0) := by grw [hP]
      _ ≤ β s + (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) := by
        gcongr
        exact_mod_cast hr_ε
      _ = β s + ε := by rw [add_assoc, ← ENNReal.coe_add, add_halves]
  have hr_lt : r < 1 := (le_mul_of_one_le_left hr_pos.le (mod_cast hs₀)).trans_lt hr_one
  refine ⟨X.auxPrimes, X.twist hζ_N, X.auxiliary, fun j hj ↦ ?_⟩
  have h_far : ∀ v : X.auxPrimes, ellVal ((ζ ^ j) v - 1).val ≤ (r : ℝ≥0) :=
    fun v ↦ ellVal_pow_sub_one_le hr_lt hj (hζ v) (hζ_far v)
  rw [X.twist_pow hζ_N j]
  exact X.isSmallTwist_twist _ hS₀ hε_one (hr_ε.trans (half_le_self hε.le)) h_far
    (fun i ↦ h_value (.inl i) hj) fun k ↦ h_value (.inr k) hj

end New.Selmer

end

end GrhPort5

-- Lib.DiscreteSeries.Holomorphic.ModelFunction
section GrhPort6

/-!
# The holomorphic model function and discrete series coefficients in the holomorphic chamber

For signs `ε` on the indices and weights `u τ`, the model function `New.holMinorsPi ε u` is a
product over τ of quotients of products of principal minors `New.weightMinors` with weights
`u τ + c τ` and `c τ`. Here `c τ` is a large constant on the indices of sign `1` and zero elsewhere.
In the main results the order `o` puts the signs `1` first and each weight `u τ` is K-dominant for
it. With the indices numbered `1, …, n` along `o` and `u τ (n + 1) = 0`, each quotient is then the
product of the leading minors of size `i` to the powers `u τ i - u τ (i + 1)`, and the model
function is holomorphic of weight `u` (`New.IsHolOfWeight`). Let `w` be a K-dominant weight that
jumps up by at least `γ > 500 n³ + A + n + 1` from the first block to the second, where `n` stands
for the number of indices and `A` is a given natural number. Then the discrete series coefficient of
the parameter `2 w + 2 ρ` (`New.twoRho`) is the model function `New.holMinors ε w`.

## Main definitions and results

* `New.isHolOfWeight_holMinorsPi`: `New.holMinorsPi ε u` is holomorphic of weight `u`.
* `New.IsHolOfWeight.circle_mean_holMinorsPi`: for `F` holomorphic of weight `u`, the mean over
  `|s| = 1` of `F (diag (s ^ o) * h)` divided by the character of weight `u` is
  `New.holMinorsPi ε u h * F 1`.
* `New.IsHolOfWeight.integral_mul_conj_holMinorsPi`: the reproducing formula
  `∫ F * conj m = (∫ |m|²) * F 1` for `m = New.holMinorsPi ε u`, if `F * conj m` is integrable.
* `New.IsHolOfWeight.eq_holMinorsPi_mul`: if `F g⁻¹ = conj (F g)`, then `F` is `F 1` times the model
  function.
* `New.dsCoeff_eq_holMinors`: for `w` as above, the parameter `2 w + 2 ρ` has gap `500 n³ + A`, and
  its coefficient `New.HCParam.dsCoeff` equals `New.holMinors ε w` on the unitary group. For the
  proof write a `g` near `1` as `x' * a * x` with `a` block diagonal and `x' - 1`, `x - 1` in the
  corner blocks; neither side sees `x'` and `x`, both agree at `a`, and both are analytic.

Notions from other files:
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J = diag(ε).
* `New.IsHolOfWeight`: The function F on U(diag ε)^Φ extends analytically to products h b with b
  invertible and triangular for the order o, and the extension is the character of weight u at b
  times F(h). Optional signs ε' restrict h and b to block diagonal matrices; the default ε' = 1 is
  no restriction.
* `New.IsPosFirstOrder`, `New.IsKDominant`: The order o has distinct values and puts the signs +1
  first; the weight w satisfies w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

namespace New

/-! ## Holomorphy of the model function, circle mean and reproducing formula -/

section HolomorphicMinor

open Finset DiscreteSeries Int MeasureTheory ComplexConjugate Complex Circle

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ} {Φ : Type}
  {F : (Φ → USign ε) → ℂ} [Fintype Φ] {u : Φ → n → ℤ}

/-- For the weight that is `a` on the indices of sign `1` and `b ≥ a` elsewhere, the quotient of
minors `New.holMinors` is `det ^ b` divided by the `(b - a)`-th power of the principal minor on
the indices of sign `1`. -/
theorem holMinors_ite_sign {a b : ℤ} (hab : a ≤ b) (g : USign ε) :
    holMinors ε (fun i : n ↦ if ε i = 1 then a else b) g =
      (g : Matrix n n ℂ).det ^ b / principalMinor g (fun i : n ↦ ε i = 1) ^ (b - a) := by
  -- Let `p` be the principal minor and `c` the shift in `holMinors`, whose denominator is `p ^ c`.
  -- Its numerator times `p ^ (b - a)` and `det ^ b * p ^ c` are both `weightMinors` of the weight
  -- `b + c` on the sign `1` and `b` elsewhere.
  let w (i : n) : ℤ := if ε i = 1 then a else b
  let c : ℤ := 2 * ∑ j : n, |w j|
  have hc_nonneg : 0 ≤ c := by positivity
  have h_top (i j : n) (hi : ε i = 1) (hj : ¬ε j = 1) :
      (w j + if ε j = 1 then c else 0) ≤ w i + if ε i = 1 then c else 0 := by
    grind [neg_sum_abs_le_and_le_sum_abs w i, neg_sum_abs_le_and_le_sum_abs w j]
  have h_weight : (fun i : n ↦ (w i + if ε i = 1 then c else 0) + if ε i = 1 then b - a else 0) =
      fun i : n ↦ b + if ε i = 1 then c else 0 := by grind
  have hg : (g : Matrix n n ℂ).det ≠ 0 := by simp [Matrix.GeneralLinearGroup.det_ne_zero]
  have h_num : weightMinors (fun i : n ↦ w i + if ε i = 1 then c else 0) (g : Matrix n n ℂ) *
      principalMinor g (fun i : n ↦ ε i = 1) ^ (b - a) =
        weightMinors (fun i : n ↦ b + if ε i = 1 then c else 0) g := by
    rw [← weightMinors_add_ite hg (sub_nonneg.2 hab) h_top, h_weight]
  have h_det : (g : Matrix n n ℂ).det ^ b *
      weightMinors (fun i : n ↦ if ε i = 1 then c else 0) g =
        weightMinors (fun i : n ↦ b + if ε i = 1 then c else 0) g := by
    rw [weightMinors_add_ite hg hc_nonneg (by simp), weightMinors_const hg,
      weightMinors_ite_eq_zpow hg hc_nonneg]
  have h_den_ne : weightMinors (fun i : n ↦ if ε i = 1 then c else 0) (g : Matrix n n ℂ) ≠ 0 := by
    simp [weightMinors_ite_eq_zpow hg hc_nonneg, zpow_ne_zero]
  rw [holMinors, div_eq_div_iff h_den_ne (by simp [zpow_ne_zero]), h_num, h_det]

@[simp]
theorem holMinorsPi_one : holMinorsPi ε u 1 = 1 := by simp [holMinorsPi, holMinors]

/-- `New.holMinorsPi ε u` is the quotient of the products over τ of the minors of weights
`u τ + c τ` and `c τ`, where `c τ` is `2 * ∑ j, |u τ j|` on the indices of sign `1` and zero
elsewhere. -/
theorem holMinorsPi_eq_div (u : Φ → n → ℤ) (h : Φ → USign ε) :
    let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
    holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) := by
  simp [holMinorsPi, holMinors, Pi.add_def]
/-- Left translation by `diag t`, with `|t i| = 1`, multiplies `New.holMinorsPi ε u` (a product of
quotients of principal minors of weights `u τ`) by the character of weight `u` at `t`. -/
theorem holMinorsPi_diagTorus_mul (t : n → Circle) (h : Φ → USign ε) :
    holMinorsPi ε u ((fun _ : Φ ↦ diagTorus ε t) * h) =
      (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * holMinorsPi ε u h := by
  have h_minors (w : n → ℤ) (g : USign ε) :
      weightMinors w ((diagTorus ε t * g : USign ε) : Matrix n n ℂ) =
        (∏ i : n, (t i : ℂ) ^ w i) * weightMinors w g := by
    simp [diagTorus, Matrix.GeneralLinearGroup.det_ne_zero]
  simp only [holMinorsPi, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- the characters of the numerator and of the denominator differ by that of weight `u τ`
  let c (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  have h_char : ∏ i : n, (t i : ℂ) ^ (u τ i + c i) =
      (∏ i : n, (t i : ℂ) ^ u τ i) * ∏ i : n, (t i : ℂ) ^ c i := by
    simp [zpow_add₀, prod_mul_distrib]
  have h_ne : ∏ i : n, (t i : ℂ) ^ c i ≠ 0 := by simp [prod_ne_zero_iff, zpow_ne_zero]
  simp only [c] at h_char h_ne
  simp only [Pi.mul_apply, holMinors, h_minors, h_char]
  field_simp

omit [DecidableEq n] [Fintype Φ] in
/-- Let the order `o` be injective with the signs `1` first and each `u τ` be K-dominant, that is,
decrease weakly along `o` within the indices of each sign. Let `c` be `2 * ∑ j, |u τ j|` on the
indices of sign `1` and zero elsewhere. Then the weights `u τ + c` and `c` of the numerator and
the denominator of `New.holMinors` both decrease weakly along the whole order `o`. -/
theorem IsPosFirstOrder.isKDominant_shift (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (τ : Φ) :
    (IsKDominant 1 o fun i : n ↦ u τ i + if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0) ∧
      IsKDominant 1 o fun i : n ↦ if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0 := by
  -- Sign `1` comes first, so two indices in order lie in one block or go from `1` to `-1`.
  have h_signs {i j : n} (hij : o i < o j) : ε i = ε j ∨ ε i = 1 ∧ ε j = -1 := by
    grind [IsPosFirstOrder, units_eq_one_or (ε i), units_eq_one_or (ε j)]
  -- The shift is at least the difference of any two entries of `u τ`.
  have h_diff (i j : n) : u τ j ≤ u τ i + 2 * ∑ k : n, |u τ k| := by
    linarith [(neg_sum_abs_le_and_le_sum_abs (u τ) i).1, (neg_sum_abs_le_and_le_sum_abs (u τ) j).2]
  refine ⟨fun i j _ hij ↦ ?_, fun i j _ hij ↦ ?_⟩ <;> obtain h_same | ⟨hi, hj⟩ := h_signs hij
  · simpa [h_same] using hu τ i j h_same hij
  · simpa [hi, hj] using h_diff i j
  · simp [h_same]
  · simp [hi, hj, sum_nonneg]

open scoped Matrix.Norms.L2Operator in
/-- If the order o is injective with the indices of sign +1 first, and every u^τ is K-dominant
for o (decreases weakly within the indices of each sign), then `New.holMinorsPi ε u`, the product
of the quotients of principal minors of weights u^τ on U(diag ε)^Φ, is holomorphic of weight u:
it extends analytically with the character of weight u as factor under triangular matrices. -/
theorem isHolOfWeight_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) : IsHolOfWeight ε o u (holMinorsPi ε u) := by
  -- `holMinorsPi` is a quotient of two products of minors with dominant weights `u + c` and `c`,
  -- where `c` is constant on the indices of sign `1` and zero elsewhere;
  -- `isHolOfWeight_weightMinors` gives analytic extensions `G₁` and `G₂` of the two.
  let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  obtain ⟨G₁, hG₁⟩ :
      IsHolOfWeight ε o (u + c) fun g ↦ ∏ τ : Φ, weightMinors (u τ + c τ) (g τ) := by
    simpa only [one_mul, c, Pi.add_def] using
      isHolOfWeight_weightMinors ho.1 1 (fun τ ↦ (ho.isKDominant_shift hu τ).1) (by simp)
  obtain ⟨G₂, hG₂⟩ : IsHolOfWeight ε o c fun g ↦ ∏ τ : Φ, weightMinors (c τ) (g τ) := by
    simpa only [one_mul] using
      isHolOfWeight_weightMinors ho.1 1 (fun τ ↦ (ho.isKDominant_shift hu τ).2) (by simp)
  refine ⟨G₁ / G₂, fun h b hb h_block ↦ ?_⟩
  let z (τ : Φ) : Matrix n n ℂ := h τ * b τ
  obtain ⟨h_an₁, h_eq₁⟩ : AnalyticAt ℂ G₁ z ∧
      G₁ z = (∏ τ : Φ, diagChar ((u + c) τ) (b τ)) * ∏ τ : Φ, weightMinors (u τ + c τ) (h τ) :=
    hG₁ h b hb h_block
  obtain ⟨h_an₂, h_eq₂⟩ : AnalyticAt ℂ G₂ z ∧
      G₂ z = (∏ τ : Φ, diagChar (c τ) (b τ)) * ∏ τ : Φ, weightMinors (c τ) (h τ) :=
    hG₂ h b hb h_block
  -- Both factors of the denominator `G₂ (h * b)` are nonzero.
  have h_char_ne : ∏ τ : Φ, diagChar (c τ) (b τ) ≠ 0 := by
    simp [diagChar, (hb _).diag_ne_zero ho.1, prod_ne_zero_iff, zpow_ne_zero]
  have h_minors_ne : ∏ τ : Φ, weightMinors (c τ) (h τ) ≠ 0 := by
    simp [c, Matrix.GeneralLinearGroup.det_ne_zero, sum_nonneg, weightMinors_ite_eq_zpow,
      prod_ne_zero_iff, zpow_ne_zero]
  -- The characters of weights `u + c` and `c` divide to the character of weight `u`.
  have h_char : ∏ τ : Φ, diagChar ((u + c) τ) (b τ) =
      (∏ τ : Φ, diagChar (u τ) (b τ)) * ∏ τ : Φ, diagChar (c τ) (b τ) := by
    simp [diagChar, (hb _).diag_ne_zero ho.1, prod_mul_distrib, zpow_add₀]
  refine ⟨h_an₁.div h_an₂ (h_eq₂.trans_ne (mul_ne_zero h_char_ne h_minors_ne)), ?_⟩
  have h_quot : holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) :=
    holMinorsPi_eq_div u h
  rw [Pi.div_apply, h_eq₁, h_eq₂, h_char, h_quot]
  field_simp

/-- Let `o` put the signs `1` first, let each `u τ` be K-dominant for `o` (decreasing weakly within
the indices of each sign), and let `F` be holomorphic of weight `u` (`New.IsHolOfWeight`:
analytically extensible with the character of weight `u` as factor under triangular matrices).
Translate `h` on the left by the diagonal matrix with entries `s ^ o i` and divide `F` by the
character of weight `u`. The mean over `s` in the unit circle is `holMinorsPi ε u h * F 1`, where
`holMinorsPi` is the product of the quotients of principal minors of weights `u τ`. -/
theorem IsHolOfWeight.circle_mean_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) :
    ∫ θ : UnitAddCircle, F ((fun _ : Φ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
        ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ) =
      holMinorsPi ε u h * F 1 := by
  -- Multiply `F` by the denominator of `holMinorsPi`, of weight `c`: the product has the weight
  -- `u + c`, dominant for the whole order, so `IsHolOfWeight.circle_mean_weightMinors` applies.
  let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  have h_den : IsHolOfWeight ε o c fun g ↦ ∏ τ : Φ, weightMinors (c τ) (g τ) := by
    simpa only [one_mul] using
      isHolOfWeight_weightMinors ho.1 1 (fun τ ↦ (ho.isKDominant_shift hu τ).2) (by simp)
  have h_dom (τ : Φ) : IsKDominant 1 o ((u + c) τ) := (ho.isKDominant_shift hu τ).1
  let r (θ : UnitAddCircle) : Φ → USign ε := fun _ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  let χ (w : Φ → n → ℤ) (θ : UnitAddCircle) : ℂ := ∏ τ, ∏ i, ((θ.toCircle : ℂ) ^ o i) ^ w τ i
  have h_mean : ∫ θ : UnitAddCircle,
      F (r θ * h) * (∏ τ : Φ, weightMinors (c τ) ((r θ * h) τ)) * (χ (u + c) θ)⁻¹ =
        (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) * F 1 := by
    -- `circle_mean_weightMinors` allows a block restriction `ε'` and an analytic factor `q`;
    -- it is applied to `F` times the denominator with both of these equal to `1`.
    simpa [r, χ, Pi.add_def, Pi.mul_def] using
      (hF.mul ho.1 h_den).circle_mean_weightMinors (g := h) ho.1 (.inl rfl) h_dom (by simp) 1
        analyticOnNhd_const
  -- Under rotation the denominator changes by its own character, which cancels.
  have h_rot (θ : UnitAddCircle) : ∏ τ : Φ, weightMinors (c τ) ((r θ * h) τ) =
      χ c θ * ∏ τ : Φ, weightMinors (c τ) (h τ) := by
    simp [r, χ, prod_mul_distrib, diagTorus, Matrix.GeneralLinearGroup.det_ne_zero, zpow_ne_zero]
  have h_cancel (θ : UnitAddCircle) : χ c θ * (χ (u + c) θ)⁻¹ = (χ u θ)⁻¹ := by
    have h_ne : χ c θ ≠ 0 := by simp [χ, prod_ne_zero_iff, zpow_ne_zero]
    rw [show χ (u + c) θ = χ u θ * χ c θ by simp [χ, prod_mul_distrib, zpow_ne_zero, zpow_add₀]]
    field_simp
  have h_minors_ne : ∏ τ : Φ, weightMinors (c τ) (h τ) ≠ 0 := by
    simp [c, Matrix.GeneralLinearGroup.det_ne_zero, sum_nonneg, weightMinors_ite_eq_zpow,
      prod_ne_zero_iff, zpow_ne_zero]
  have h_quot : holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) :=
    holMinorsPi_eq_div u h
  rw [h_quot, div_mul_eq_mul_div, eq_div_iff h_minors_ne, ← h_mean, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  have h_coe : ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ) = (χ u θ)⁻¹ := by
    simp [χ]
  simp only [h_rot, h_coe, ← h_cancel]
  ring

/-- The reproducing formula. Let `o` put the signs `1` first, let each `u τ` be K-dominant for `o`
(decreasing weakly within the indices of each sign), and let `F` be holomorphic of weight `u` on
U(diag ε)^Φ (analytically extensible with the character of weight `u` under triangular matrices).
If `F * conj m` is integrable for the invariant measure, where `m = holMinorsPi ε u` is the
product of quotients of principal minors of weight `u`, then its integral is `F 1` times the
integral of `|m|²`. -/
theorem IsHolOfWeight.integral_mul_conj_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hi : Integrable fun h : Φ → USign ε ↦ F h * conj (holMinorsPi ε u h)) :
    ∫ h : Φ → USign ε, F h * conj (holMinorsPi ε u h) =
      (∫ h : Φ → USign ε, ‖holMinorsPi ε u h‖ ^ 2 : ℝ) * F 1 := by
  -- Average the integrand over the rotations, which preserve the measure. Under them `holMinorsPi`
  -- moves by a character, whose conjugate is the factor in `circle_mean_holMinorsPi`.
  rw [← integral_complex_ofReal, ← integral_mul_const]
  let r (θ : UnitAddCircle) : Φ → USign ε := fun _ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  refine integral_eq_of_circle_mean (T := fun θ h ↦ r θ * h) (Continuous.measurable (by fun_prop))
    (fun θ ↦ measurePreserving_mul_left _ (r θ)) hi fun h ↦ ?_
  have h_rot (t : n → Circle) : conj (holMinorsPi ε u ((fun _ : Φ ↦ diagTorus ε t) * h)) =
      (∏ τ : Φ, ∏ i : n, (((t i ^ u τ i)⁻¹ : Circle) : ℂ)) * conj (holMinorsPi ε u h) := by
    simp [holMinorsPi_diagTorus_mul, ← coe_inv_eq_conj]
  calc ∫ θ : UnitAddCircle, F (r θ * h) * conj (holMinorsPi ε u (r θ * h))
      = (∫ θ : UnitAddCircle, F (r θ * h) *
          ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ)) *
            conj (holMinorsPi ε u h) := by
        simp only [r, h_rot, ← mul_assoc, integral_mul_const]
    _ = holMinorsPi ε u h * F 1 * conj (holMinorsPi ε u h) := by
        rw [hF.circle_mean_holMinorsPi ho hu]
    _ = ((‖holMinorsPi ε u h‖ ^ 2 : ℝ) : ℂ) * F 1 := by
        rw [mul_right_comm, mul_conj', ofReal_pow]

/-- Let the order `o` be injective with signs `1` first, each `u τ` K-dominant (decreasing weakly
within the indices of each sign), and `F` holomorphic of weight `u` on U(diag ε)^Φ (analytically
extensible with the character of weight `u` under triangular matrices) with `F g⁻¹ = conj (F g)`.
Then `F` is `F 1` times `New.holMinorsPi ε u`, the product of quotients of principal minors. -/
theorem IsHolOfWeight.eq_holMinorsPi_mul (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hF_inv : ∀ g : Φ → USign ε, F g⁻¹ = conj (F g))
    (h : Φ → USign ε) : F h = holMinorsPi ε u h * F 1 := by
  -- conjugating the law for right translation by the torus gives the law for left translation
  have h_left (t : n → Circle) (y : Φ → USign ε) :
      F ((fun _ ↦ diagTorus ε t)⁻¹ * y) =
        (∏ τ : Φ, ∏ i : n, (((t i ^ u τ i)⁻¹ : Circle) : ℂ)) * F y := by
    simpa [← hF_inv, ← coe_inv_eq_conj, ← coe_zpow] using
      congrArg conj (hF.apply_mul_diagTorus y⁻¹ t)
  -- so the integrand of the circle mean is the constant `F h`
  have h_const (t : n → Circle) :
      F ((fun _ ↦ diagTorus ε t) * h) * ∏ τ : Φ, ∏ i : n, (((t i ^ u τ i)⁻¹ : Circle) : ℂ) =
        F h := by
    rw [mul_comm, ← h_left, inv_mul_cancel_left]
  calc F h = ∫ _ : UnitAddCircle, F h := by simp [Measure.real]
    _ = ∫ θ : UnitAddCircle, F ((fun _ : Φ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
          ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ) := by
        simp only [h_const]
    _ = holMinorsPi ε u h * F 1 := hF.circle_mean_holMinorsPi ho hu h

end HolomorphicMinor

/-!
## Discrete series coefficients in the holomorphic chamber

Parameters are doubled, `l = 2 λ`.
-/

section HolomorphicChamber

open Matrix Finset Fintype Int Filter Topology ComplexOrder DiscreteSeries

section

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

/-! ### Matrices in a corner block -/

/-- The matrix `y` lies in the corner block with rows of sign `s` and columns of sign `-s`: all
other entries vanish. If the signs `1` come first, this is the upper right block for `s = 1` and the
lower left block for `s = -1`. -/
def IsInCornerBlock (ε : n → ℤˣ) (s : ℤˣ) (y : Matrix n n ℂ) : Prop :=
  ∀ i j : n, ¬(ε i = s ∧ ε j = -s) → y i j = 0

/-- A corner block is stable under multiplication by block diagonal matrices on both sides. -/
theorem IsInCornerBlock.mul_mul {s : ℤˣ} {y p q : Matrix n n ℂ} (hy : IsInCornerBlock ε s y)
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) : IsInCornerBlock ε s (p * y * q) := by
  intro i j hij
  have h_term (a b : n) : p i a * y a b * q b j = 0 := by
    by_cases h_row : ε i = ε a
    · by_cases h_col : ε b = ε j
      · simp [hy a b (by rwa [← h_row, h_col])]
      · simp [mem_blockDiagAlg.1 hq b j h_col]
    · simp [mem_blockDiagAlg.1 hp i a h_row]
  simp only [Matrix.mul_apply, sum_mul, h_term, sum_const_zero]

/-- If `x - 1` lies in a corner block, then so does `kᴴ * x * k - 1` for `k` in
`K = U(diag ε) ∩ U(n)`. -/
theorem IsInCornerBlock.conj_sub_one {s : ℤˣ} {x : Matrix n n ℂ}
    (hx : IsInCornerBlock ε s (x - 1)) (k : maxCompactU ε) :
    IsInCornerBlock ε s ((k : Matrix n n ℂ)ᴴ * x * k - 1) := by
  have hk_mem : (k : Matrix n n ℂ) ∈ blockDiagAlg ε := mem_maxCompactU.1 k.property
  have h_conj : (k : Matrix n n ℂ)ᴴ * x * k - 1 = (k : Matrix n n ℂ)⁻¹ * (x - 1) * k := by
    simp [mul_sub, sub_mul, ← maxCompactU.coe_inv, GeneralLinearGroup.det_ne_zero]
  simpa only [h_conj] using hx.mul_mul (blockDiagAlg.inv_mem hk_mem) hk_mem

/-- Let `x - 1` lie in the corner block with rows of sign `s`, and let the injective order `o` put
the signs `s` before the signs `-s`. Then `x` is upper unipotent for `o`: it is invertible and upper
triangular (`New.IsBorelMatrix`), and every character `diagChar w x = ∏ i, x i i ^ w i` of the
diagonal is `1`. -/
theorem IsInCornerBlock.isBorelMatrix_and_diagChar_eq_one {s : ℤˣ} {x : Matrix n n ℂ}
    (hx : IsInCornerBlock ε s (x - 1)) (ho : o.Injective)
    (h_first : ∀ i j : n, ε i = s → ε j = -s → o i < o j) :
    IsBorelMatrix o x ∧ ∀ w : n → ℤ, diagChar w x = 1 := by
  have h_diag (i : n) : x i i = 1 := by
    simpa [sub_eq_zero] using hx i i fun ⟨hi, hj⟩ ↦ (h_first i i hi hj).false
  have h_tri : x.BlockTriangular o := fun i j hij ↦ by
    have h_ne : i ≠ j := fun h_eq ↦ hij.ne (congrArg o h_eq.symm)
    simpa [h_ne] using hx i j fun ⟨hi, hj⟩ ↦ (h_first i j hi hj).not_gt hij
  exact ⟨⟨h_tri, by simp [det_eq_prod_diag_of_blockTriangular ho h_tri, h_diag]⟩,
    fun w ↦ by simp [diagChar, h_diag]⟩

/-- A block diagonal matrix that is invertible and upper triangular for the order `o`
(`New.IsBorelMatrix`) is so for every order `o'` whose strict inequalities inside the blocks hold
for `o` too. -/
theorem IsBorelMatrix.of_mem_blockDiagAlg {o' : n → ℤ} {b : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb_mem : b ∈ blockDiagAlg ε) (h_order : ∀ i j : n, ε i = ε j → o' j < o' i → o j < o i) :
    IsBorelMatrix o' b := by
  refine ⟨fun i j hij ↦ ?_, hb.2⟩
  by_cases h_sign : ε i = ε j
  · exact hb.1 (h_order i j h_sign hij)
  · exact mem_blockDiagAlg.1 hb_mem i j h_sign

/-! ### Factorisations near the identity -/

open Norms.L2Operator in
/-- Each block diagonal matrix `y` near `1` is `(1 + z) * b`, where `z` is block diagonal and
strictly lower triangular for the order `o`, and `b` is block diagonal, invertible and upper
triangular. Both factors lie in a given neighbourhood `P` of `1`. The order `o` may have ties. -/
theorem eventually_exists_eq_lower_mul_borel (ε : n → ℤˣ) (o : n → ℤ)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 1) :
    ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε → ∃ z b : Matrix n n ℂ,
      (∀ i j : n, ¬(o j < o i ∧ ε i = ε j) → z i j = 0) ∧
      b ∈ blockDiagAlg ε ∧
      IsBorelMatrix o b ∧
      1 + z ∈ P ∧
      b ∈ P ∧
      y = (1 + z) * b := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask ε o).restrictScalars ℝ
  have h_supp (Z : Matrix n n ℂ) (i j : n) (hij : ¬(o j < o i ∧ ε i = ε j)) : L Z i j = 0 := by
    simp [L, hij]
  have h_mem (Z : Matrix n n ℂ) : 1 + L Z ∈ blockDiagAlg ε :=
    add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j h_sign ↦ h_supp Z i j fun h ↦ h_sign h.2)
  have h_idem (Z : Matrix n n ℂ) : lowerMask ε o (L Z) = lowerMask ε o Z := by
    ext i j
    simp +contextual [L]
  -- The chart `ψ` at `1` of `exists_borel_chart` for the map `Z ↦ 1 + Z`: it is differentiable at
  -- `1`, takes the value `0` there, and gives the factorisation recorded at the end of the proof.
  obtain ⟨ψ, ⟨hψ_deriv, hψ_one⟩, h_chart⟩ :=
    exists_borel_chart ε o L (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1) h_mem h_idem
  have h_near (M : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) :
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, 1 + M (ψ y) ∈ P :=
    (continuousAt_const.add
      (M.continuous.continuousAt.comp hψ_deriv.continuousAt)).preimage_mem_nhds
        (by simpa [hψ_one] using hP)
  filter_upwards [h_chart, h_near L, h_near (1 - L)] with y hy h_lower h_upper hy_mem
  obtain ⟨hb, ⟨-, hb_mem⟩, hy_eq⟩ : IsBorelMatrix o (1 + (1 - L) (ψ y)) ∧
      (1 + L (ψ y) ∈ blockDiagAlg ε ∧ 1 + (1 - L) (ψ y) ∈ blockDiagAlg ε) ∧
      y = (1 + L (ψ y)) * (1 + (1 - L) (ψ y)) := hy hy_mem
  exact ⟨L (ψ y), 1 + (1 - L) (ψ y), h_supp (ψ y), hb_mem, hb, h_lower, h_upper, hy_eq⟩

/-- Each matrix `g` near `1` is `x' * a * x` with `a` block diagonal and in a given neighbourhood
`P` of `1`, with `x - 1` in the upper right block (rows of sign `1`, columns of sign `-1`) and
`x' - 1` in the lower left block. -/
theorem eventually_exists_eq_corner_mul_mul_corner (ε : n → ℤˣ) {P : Set (Matrix n n ℂ)}
    (hP : P ∈ 𝓝 1) :
    ∀ᶠ g : Matrix n n ℂ in 𝓝 1, ∃ x' a x : Matrix n n ℂ,
      IsInCornerBlock ε (-1) (x' - 1) ∧
      a ∈ blockDiagAlg ε ∧
      a ∈ P ∧
      IsInCornerBlock ε 1 (x - 1) ∧
      g = x' * a * x := by
  -- Factor `g = (1 + z) * b` for the two-level order `-ε` (for the constant signs `1` every matrix
  -- is block diagonal). Take `a` the block diagonal part of `b`, `x' = 1 + z` and `x = a⁻¹ * b`.
  have h_part : ∀ᶠ b : Matrix n n ℂ in 𝓝 1,
      blockDiagPart ε b ∈ P ∧ (blockDiagPart ε b).det ≠ 0 :=
    (blockDiagPart ε).continuous.tendsto' 1 1 (blockDiagPart_of_mem (one_mem _))
      (Eventually.and hP (ContinuousAt.eventually_ne (by fun_prop) (by simp)))
  filter_upwards [eventually_exists_eq_lower_mul_borel 1 (fun i ↦ -(ε i : ℤ)) h_part] with g hg
  obtain ⟨z, b, hz, -, hb, -, ⟨ha_near, ha_det⟩, rfl⟩ := hg mem_blockDiagAlg_one
  set a : Matrix n n ℂ := blockDiagPart ε b with ha
  have ha_mem : a ∈ blockDiagAlg ε := blockDiagPart_mem b
  have h_level (s t : ℤˣ) : -(t : ℤ) < -(s : ℤ) ↔ s = -1 ∧ t = 1 := by
    rcases units_eq_one_or s with rfl | rfl <;> rcases units_eq_one_or t with rfl | rfl <;> simp
  have h_lower : IsInCornerBlock ε (-1) z :=
    fun i j hij ↦ hz i j fun h_below ↦ hij ((h_level (ε i) (ε j)).1 h_below.1)
  have h_upper : IsInCornerBlock ε 1 (b - a) := by
    intro i j hij
    by_cases h_sign : ε i = ε j
    · simp [ha, blockDiagPart, h_sign]
    · -- Entries off the blocks and outside the upper right one lie in the lower left one.
      have h_signs : ε i = -1 ∧ ε j = 1 := by
        grind [units_eq_one_or (ε i), units_eq_one_or (ε j)]
      simp [ha, blockDiagPart, h_sign, hb.1 ((h_level (ε i) (ε j)).2 h_signs)]
  have h_sub : a⁻¹ * b - 1 = a⁻¹ * (b - a) * 1 := by
    rw [mul_one, mul_sub, nonsing_inv_mul a ha_det.isUnit]
  refine ⟨1 + z, a, a⁻¹ * b, by rwa [add_sub_cancel_left], ha_mem, ha_near, ?_,
    by rw [mul_assoc, mul_nonsing_inv_cancel_left a b ha_det.isUnit]⟩
  rw [h_sub]
  exact h_upper.mul_mul (blockDiagAlg.inv_mem ha_mem) (one_mem _)

/-- For a weight that decreases weakly along the injective order `o`, multiplying by an invertible
lower triangular `b'` on the left and an upper triangular `b` on the right multiplies
`weightMinors v` (the product of the leading minors of size `i` along `o` to the powers
`v i - v (i + 1)`, with `v (n + 1) = 0`) by the characters of the two diagonals. -/
theorem IsKDominant.weightMinors_mul_mul_of_isBorelMatrix {v : n → ℤ} (ho : o.Injective)
    (hv : IsKDominant 1 o v) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    weightMinors v (b' * y * b) = diagChar v b' * diagChar v b * weightMinors v y := by
  rw [hv.weightMinors_mul_borel ho ((det_mul b' y).trans_ne (mul_ne_zero hb'.2 hy))
      mem_blockDiagAlg_one hb,
    hv.weightMinors_oppBorel_mul ho hy mem_blockDiagAlg_one hb', mul_right_comm]

/-! ### The model function -/

/-- Let the order `o` put the signs `1` first and let `w` decrease weakly within each block. For
invertible `b'`, `y`, `b` with `b'` lower and `b` upper triangular for `o`, the model function
`holMinors ε w` at `b' * y * b` is its value at `y` times `∏ i, b' i i ^ w i` and
`∏ i, b i i ^ w i`. -/
theorem holMinors_oppBorel_mul_mul_borel (ho : IsPosFirstOrder ε o) {w : n → ℤ}
    (hw : IsKDominant ε o w) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    holMinors ε w (b' * y * b) = diagChar w b' * diagChar w b * holMinors ε w y := by
  -- Numerator and denominator obey this rule, with the weights `w + c` and `c`.
  let c (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  obtain ⟨h_num, h_den⟩ : IsKDominant 1 o (fun i ↦ w i + c i) ∧ IsKDominant 1 o c :=
    ho.isKDominant_shift (u := fun _ : Unit ↦ w) (fun _ ↦ hw) ()
  have h_add {z : Matrix n n ℂ} (hz : ∀ i : n, z i i ≠ 0) :
      diagChar (fun i ↦ w i + c i) z = diagChar w z * diagChar c z := by
    simp [diagChar, zpow_add₀, hz, prod_mul_distrib]
  have h_ne {z : Matrix n n ℂ} (hz : ∀ i : n, z i i ≠ 0) : diagChar c z ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hz i)
  have hb'_diag : ∀ i : n, b' i i ≠ 0 := hb'.diag_ne_zero (neg_injective.comp ho.1)
  have hb_diag : ∀ i : n, b i i ≠ 0 := hb.diag_ne_zero ho.1
  change weightMinors (fun i ↦ w i + c i) (b' * y * b) / weightMinors c (b' * y * b) =
    diagChar w b' * diagChar w b * (weightMinors (fun i ↦ w i + c i) y / weightMinors c y)
  rw [h_num.weightMinors_mul_mul_of_isBorelMatrix ho.1 hb' hy hb,
    h_den.weightMinors_mul_mul_of_isBorelMatrix ho.1 hb' hy hb, h_add hb'_diag, h_add hb_diag]
  field_simp [h_ne hb'_diag, h_ne hb_diag]

open Norms.L2Operator in
/-- With `c = 2 * ∑ j, |w j|` on the indices of sign `1` and zero elsewhere, `holMinors ε w` is the
quotient of the products of principal minors of weights `w + c` and `c`. It is analytic at each
point of `U(diag ε)`, for every weight `w`. -/
theorem analyticAt_holMinors (w : n → ℤ) (g : USign ε) : AnalyticAt ℂ (holMinors ε w) g := by
  -- The denominator is a power of the principal minor on the signs `1`, nonzero on the group.
  have hg : (g : Matrix n n ℂ).det ≠ 0 := GeneralLinearGroup.det_ne_zero _
  refine (analyticAt_weightMinors hg).div (analyticAt_weightMinors hg) ?_
  rw [weightMinors_ite_eq_zpow hg (by positivity)]
  exact zpow_ne_zero _ (U.principalMinor_sign_ne_zero 1 g)

open Norms.L2Operator in
/-- Let `f` and `f'` be functions of a matrix that are analytic at each point of `U(diag ε)`. If
they agree on a neighbourhood of `1` in the group, they agree on the whole group. -/
theorem USign.eq_of_analyticAt_of_eventually_eq {f f' : Matrix n n ℂ → ℂ}
    (hf : ∀ g : USign ε, AnalyticAt ℂ f g) (hf' : ∀ g : USign ε, AnalyticAt ℂ f' g)
    (h_near : ∀ᶠ g : USign ε in 𝓝 1, f g = f' g) (g : USign ε) : f g = f' g := by
  -- Restrict both functions to an analytic path from `1` to `g`.
  obtain ⟨c, hc_zero, rfl, hc, -⟩ : ∃ c : ℝ → USign ε, c 0 = 1 ∧ c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ (c s : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, (c t : Matrix n n ℂ) ∈ blockDiagAlg 1 :=
    exists_analytic_path (ε' := 1) (.inl rfl) g mem_blockDiagAlg_one
  have hc_cont : Continuous c :=
    continuous_U_iff_matrix.2 (continuous_iff_continuousAt.2 fun t ↦ (hc t).continuousAt)
  have h_comp {q : Matrix n n ℂ → ℂ} (hq : ∀ g : USign ε, AnalyticAt ℂ q g) :
      AnalyticOnNhd ℝ (fun t : ℝ ↦ q (c t)) Set.univ :=
    fun t _ ↦ (hq (c t)).restrictScalars.comp_of_eq (hc t) rfl
  have h_path : (fun t : ℝ ↦ f (c t)) = fun t : ℝ ↦ f' (c t) :=
    (h_comp hf).eq_of_eventuallyEq (h_comp hf') ((hc_cont.tendsto' 0 1 hc_zero).eventually h_near)
  exact congrFun h_path 1

/-! ### The coefficient in the holomorphic chamber -/

variable {l : HCParam ε} {h : ℕ}

omit [DecidableEq n] in
/-- If the parameter `l`, of some gap `h` (its entries are distinct, of the parity of `n - 1`, and
those of `l / 2` at opposite signs are at least `h` apart), decreases along the order `o` within
each block of equal signs, then the highest weight `l.lowestKType` of its lowest `K`-type decreases
weakly along `o` in each block. -/
theorem HCParam.HasGap.isKDominant_lowestKType_of_order (hl : l.HasGap h)
    (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i) : IsKDominant ε o l.lowestKType :=
  fun i j h_sign hij ↦ hl.isKDominant_lowestKType i j h_sign (neg_lt_neg (h_same i j h_sign hij))

/-- Let `l` be a parameter of some gap `h` (in particular with distinct entries) whose entries at
the signs `1` lie below those at the signs `-1`. Let `a` be invertible, `x' - 1` in the lower left
and `x - 1` in the upper right block. Then Flensted-Jensen's integral `l.flenstedJensen 1` (an
integral over `k` in `K` whose integrand has denominator
`weightMinors (-paramAddRho l) (kᴴ * g * k)`), based at the identity, has the same value at
`x' * a * x` and at `a`. -/
theorem flenstedJensen_corner_mul_mul_corner (hl : l.HasGap h)
    (h_cross : ∀ i j : n, ε i = 1 → ε j = -1 → l i < l j) {x' a x : Matrix n n ℂ}
    (hx' : IsInCornerBlock ε (-1) (x' - 1)) (ha : a.det ≠ 0) (hx : IsInCornerBlock ε 1 (x - 1)) :
    l.flenstedJensen 1 (x' * a * x) = l.flenstedJensen 1 a := by
  -- In the order of decreasing `l` the signs `-1` come first, so the conjugates of `x'` by `K` are
  -- upper and those of `x` are lower unipotent. They do not change the denominator of the
  -- integrand, a product of minors of weight `-(λ + ρ)`, which increases in that order.
  have h_dom : IsKDominant 1 l (-paramAddRho l) := hl.isKDominant_neg_paramAddRho
  have h_denom (k : maxCompactU ε) :
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (x' * a * x) * k) =
        weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * a * k) := by
    obtain ⟨h_left, h_left_char⟩ : IsBorelMatrix (-l) ((k : Matrix n n ℂ)ᴴ * x' * k) ∧
        ∀ w : n → ℤ, diagChar w ((k : Matrix n n ℂ)ᴴ * x' * k) = 1 :=
      (hx'.conj_sub_one k).isBorelMatrix_and_diagChar_eq_one hl.neg.injective
        fun i j hi hj ↦ neg_lt_neg (h_cross j i hj hi)
    obtain ⟨h_right, h_right_char⟩ : IsBorelMatrix l ((k : Matrix n n ℂ)ᴴ * x * k) ∧
        ∀ w : n → ℤ, diagChar w ((k : Matrix n n ℂ)ᴴ * x * k) = 1 :=
      (hx.conj_sub_one k).isBorelMatrix_and_diagChar_eq_one hl.injective h_cross
    have h_split : (k : Matrix n n ℂ)ᴴ * (x' * a * x) * k =
        (k : Matrix n n ℂ)ᴴ * x' * k * ((k : Matrix n n ℂ)ᴴ * a * k) *
          ((k : Matrix n n ℂ)ᴴ * x * k) := by
      simp [← maxCompactU.coe_inv, mul_assoc]
    rw [h_split, h_dom.weightMinors_mul_mul_of_isBorelMatrix hl.injective h_left
      (by simp [ha, GeneralLinearGroup.det_ne_zero]) h_right, h_left_char, h_right_char,
      one_mul, one_mul]
  simp only [flenstedJensen, h_denom]

/-- Let the order `o` put the signs `1` first, and let the parameter `l` decrease along `o` within
each block. It has some gap `h`: its entries are distinct, of the parity of `n - 1`, and those of
`l / 2` at opposite signs are at least `h` apart. On block diagonal matrices `a` near `1`,
Flensted-Jensen's integral `l.flenstedJensen 1 a` (based at the identity; an integral over `k` in
`K` with denominator `weightMinors (-paramAddRho l) (kᴴ * a * k)`) is the model function
`holMinors`, a quotient of products of principal minors, for the highest weight `l.lowestKType` of
the lowest `K`-type. -/
theorem eventually_flenstedJensen_eq_holMinors_of_mem_blockDiagAlg (hl : l.HasGap h)
    (ho : IsPosFirstOrder ε o) (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i) :
    ∀ᶠ a : Matrix n n ℂ in 𝓝 1,
      a ∈ blockDiagAlg ε → l.flenstedJensen 1 a = holMinors ε l.lowestKType a := by
  -- Write `a = b' * b` with `b' = 1 + z` lower and `b` upper triangular, both block diagonal. Such
  -- factors multiply both sides by the same characters, and both sides are `1` at `1`.
  have h_acc : {z : Matrix n n ℂ | z.IsAccretive} ∈ 𝓝 1 := PosDef.one.isAccretive.setOf_mem_nhds
  have h_dom : IsKDominant ε o l.lowestKType := hl.isKDominant_lowestKType_of_order h_same
  have h_order {i j : n} (h_sign : ε i = ε j) (hij : l j < l i) : o i < o j := by
    grind [ho.1.eq_iff (a := i) (b := j)]
  filter_upwards [eventually_exists_eq_lower_mul_borel ε o h_acc, h_acc] with a ha ha_acc ha_mem
  obtain ⟨z, b, hz, hb_mem, hb, (hb'_acc : (1 + z).IsAccretive), -, rfl⟩ := ha ha_mem
  have hb'_mem : 1 + z ∈ blockDiagAlg ε :=
    add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j h_sign ↦ hz i j fun hij ↦ h_sign hij.2)
  have hb' : IsBorelMatrix (-o) (1 + z) := ⟨blockTriangular_one.add fun i j hij ↦
    hz i j fun h_lt ↦ h_lt.1.not_gt (neg_lt_neg_iff.1 hij), hb'_acc.det_ne_zero⟩
  -- Inside the blocks the order `o` is the order of decreasing `l`.
  have hb'_param : IsBorelMatrix l (1 + z) :=
    hb'.of_mem_blockDiagAlg hb'_mem fun i j h_sign hij ↦ neg_lt_neg (h_order h_sign hij)
  have hb_param : IsBorelMatrix (-l) b :=
    hb.of_mem_blockDiagAlg hb_mem fun i j h_sign hij ↦ h_order h_sign.symm (neg_lt_neg_iff.1 hij)
  have h_one : l.flenstedJensen 1 1 = holMinors ε l.lowestKType 1 := by
    simpa [dsCoeff, holMinors] using dsCoeff_one (l := l)
  calc l.flenstedJensen 1 ((1 + z) * b)
      = diagChar l.lowestKType (1 + z) * diagChar l.lowestKType b * l.flenstedJensen 1 1 := by
        simpa only [mul_one] using flenstedJensen_triangular_mul_mul_triangular hl hb'_mem hb'_param
          hb_mem hb_param PosDef.one.isAccretive (by rwa [mul_one])
    _ = holMinors ε l.lowestKType ((1 + z) * b) := by
        rw [h_one, ← holMinors_oppBorel_mul_mul_borel ho h_dom hb' (by simp) hb, mul_one]

/-- Let the order `o` put the signs `1` first. Let the parameter `l` (distinct entries of the parity
of `n - 1`, with some gap `h` between opposite signs) decrease along `o` within each block, and let
its entries at the signs `1` lie below those at the signs `-1`. Then the coefficient `l.dsCoeff`,
the normalised integral of Flensted-Jensen, equals on `U(diag ε)` the model function `holMinors`,
a quotient of products of principal minors, for the highest weight `l.lowestKType` of the lowest
`K`-type. -/
theorem dsCoeff_eq_holMinors_lowestKType (hl : l.HasGap h) (ho : IsPosFirstOrder ε o)
    (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i)
    (h_cross : ∀ i j : n, ε i = 1 → ε j = -1 → l i < l j) (g : USign ε) :
    l.dsCoeff g = holMinors ε l.lowestKType g := by
  -- Both sides are analytic on the group, so it is enough to treat `g = x' * a * x` near `1`.
  refine USign.eq_of_analyticAt_of_eventually_eq l.analyticAt_dsCoeff
    (analyticAt_holMinors l.lowestKType) ?_ g
  have h_dom : IsKDominant ε o l.lowestKType := hl.isKDominant_lowestKType_of_order h_same
  have h_acc : ∀ᶠ z : Matrix n n ℂ in 𝓝 1, z.IsAccretive := PosDef.one.isAccretive.setOf_mem_nhds
  have h_coe : Tendsto (fun g : USign ε ↦ (g : Matrix n n ℂ)) (𝓝 1) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) 1 1 rfl
  filter_upwards [h_coe.eventually h_acc,
    h_coe.eventually (eventually_exists_eq_corner_mul_mul_corner ε (h_acc.and
      (eventually_flenstedJensen_eq_holMinors_of_mem_blockDiagAlg hl ho h_same)))]
    with g hg_acc hg
  obtain ⟨x', a, x, (hx' : IsInCornerBlock ε (-1) (x' - 1)), ha_mem,
    ⟨(ha_acc : a.IsAccretive), ha_eq⟩, (hx : IsInCornerBlock ε 1 (x - 1)),
    (hg_eq : (g : Matrix n n ℂ) = x' * a * x)⟩ := hg
  -- In the order `o` the factors `x'` and `x` are lower and upper unipotent.
  obtain ⟨h_lower, h_lower_char⟩ : IsBorelMatrix (-o) x' ∧ ∀ w : n → ℤ, diagChar w x' = 1 :=
    hx'.isBorelMatrix_and_diagChar_eq_one (neg_injective.comp ho.1)
      fun i j hi hj ↦ neg_lt_neg (ho.2 j i hj hi)
  obtain ⟨h_upper, h_upper_char⟩ : IsBorelMatrix o x ∧ ∀ w : n → ℤ, diagChar w x = 1 :=
    hx.isBorelMatrix_and_diagChar_eq_one ho.1 ho.2
  calc l.dsCoeff g = l.flenstedJensen 1 g := by
        rw [dsCoeff_eq_flenstedJensen hl (one_mem _) (by simpa using hg_acc), inv_one, one_mul]
    _ = l.flenstedJensen 1 a := by
        rw [hg_eq, flenstedJensen_corner_mul_mul_corner hl h_cross hx' ha_acc.det_ne_zero hx]
    _ = holMinors ε l.lowestKType a := ha_eq ha_mem
    _ = holMinors ε l.lowestKType g := by
        rw [hg_eq, holMinors_oppBorel_mul_mul_borel ho h_dom h_lower ha_acc.det_ne_zero h_upper,
          h_lower_char, h_upper_char, one_mul, one_mul]

end

/-- The holomorphic chamber. Let the order `o` on the `n` indices put the signs `1` first. Let `w`
decrease weakly along `o` within each block of equal signs, and let `w i + γ ≤ w j` for `ε i = 1`,
`ε j = -1`, where `γ > 500 n³ + A + n + 1`. Let `l = 2 w + 2 ρ`, where
`2 ρ a = #{j | o a < o j} - #{j | o j < o a}`; so `l = 2 λ` with `λ a = w a + (n + 1) / 2 - r` for
`r = 1, …, n` the rank of `a` in `o`. Then (a) `l` satisfies `HCParam.HasLargeGap A`, i.e. it is a
parameter for the signs `ε` with gap `500 n³ + A`; (b) for every `g` in the unitary group
`U(diag ε)`, the coefficient `New.HCParam.dsCoeff l g` equals `New.holMinors ε w g`.

Here `dsCoeff` is the normalised integral of Flensted-Jensen and `holMinors` the quotient of
principal minors of weight `w`. -/
theorem dsCoeff_eq_holMinors {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}
    (ho : IsPosFirstOrder ε o) [Nonempty n] (A γ : ℕ) (w : n → ℤ) (hw_dom : IsKDominant ε o w)
    (hw_gap : HasHolGap ε w γ) (hγ : 500 * Fintype.card n ^ 3 + A + Fintype.card n + 1 < γ) :
    let l : HCParam ε := 2 * w + twoRho (-o) ⊤
    l.HasLargeGap A ∧ ∀ g : USign ε, l.dsCoeff g = holMinors ε w g := by
  -- Compute the gap and the lowest `K`-type; then `dsCoeff_eq_holMinors_lowestKType` applies.
  intro l
  have h_inj : o.Injective := ho.1
  have hl_eq (a : n) : l a = 2 * w a + (#{j | o a < o j} - #{j | o j < o a} : ℤ) := by
    simp [l, twoRho]
  -- From here only `hl_eq` is used; `grind` would otherwise unfold `l`.
  clear_value l
  -- Along `o`, `l` decreases inside a block and jumps up by at least `2 (γ - n)` across the blocks.
  have h_same (a b : n) (h_sign : ε a = ε b) (hab : o a < o b) : l b < l a := by
    have h_rho : twoRho o ⊤ a < twoRho o ⊤ b := twoRho_lt_twoRho hab
    simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and] at h_rho
    grind [hw_dom a b h_sign hab]
  have h_jump (a b : n) (h_sign : ε a ≠ ε b) (hab : o a < o b) :
      2 * (γ - card n : ℤ) ≤ l b - l a := by
    obtain ⟨ha, hb⟩ : ε a = 1 ∧ ε b = -1 := by
      grind [IsPosFirstOrder, units_eq_one_or (ε a), units_eq_one_or (ε b)]
    -- Each of the two counts in `hl_eq` is less than `card n`.
    grind [hw_gap a b ha hb, card_lt_add_card_gt_add_one h_inj a,
      card_lt_add_card_gt_add_one h_inj b]
  have h_cross (a b : n) (ha : ε a = 1) (hb : ε b = -1) : l a < l b := by
    grind [h_jump a b (by simp [ha, hb]) (ho.2 a b ha hb)]
  have hl_gap : l.HasLargeGap A := by
    have h_distinct : Function.Injective l := fun a b ↦ by
      -- By `h_same` within a block and by `h_jump` across the blocks.
      grind [(o a).lt_or_le (o b), eq_or_ne (ε a) (ε b)]
    have h_parity (a : n) : Even (l a + card n - 1) := by
      -- The two counts in `hl_eq` add up to `card n - 1`.
      grind [card_lt_add_card_gt_add_one h_inj a]
    have h_apart (a b : n) (h_sign : ε a ≠ ε b) : 2 * (gapThreshold n A : ℤ) ≤ |l a - l b| := by
      -- By `h_jump` and `hγ`.
      rw [gapThreshold]
      grind
    exact ⟨h_distinct, h_parity, h_apart⟩
  -- We have `2 * l.lowestKType = l + 2ρ_n - 2ρ_c`, with the sums of the noncompact and the compact
  -- roots positive for `l`. As `l` orders equal signs like `-o` and unequal signs like `o`, these
  -- sums cancel the summand `2ρ` of `l` termwise, which leaves `2 w`.
  have h_cancel (i : n) : (#{j | o i < o j} - #{j | o j < o i} : ℤ) +
      twoRho l (fun a b ↦ ε a ≠ ε b) i - twoRho l (fun a b ↦ ε a = ε b) i = 0 := by
    simp only [twoRho, ← sum_boole, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun j _ ↦ ?_
    -- Termwise: by `h_same` and `h_jump`, `o i < o j` gives `l j < l i` exactly for equal signs.
    grind
  have h_type : l.lowestKType = w := by
    ext i
    linarith [two_mul_lowestKType hl_gap i, hl_eq i, h_cancel i]
  refine ⟨hl_gap, fun g ↦ ?_⟩
  rw [dsCoeff_eq_holMinors_lowestKType hl_gap ho h_same h_cross, h_type]

end HolomorphicChamber

end New

end GrhPort6

-- Lib.SiegelWeil.Reproduction
section GrhPort7

/-!
# Holomorphic Fock vectors and a reproducing formula by theta lifts

Polynomial vectors in the Fock model of a pair of unitary groups with signs `s` and `s'`: their
coefficients, their weights and the span of their translates. Then the reproducing formula, whose
hypotheses these facts supply.

* `New.Rows.linSubst_variableMinor`, `New.Rows.polyMatrixCoeff_eq_holMinorsPi_mul_conj`: a minor of
  variables is scaled by a principal minor of the group element. For a polynomial in the variables
  of sign `1` that is scaled in this way, the coefficient at `(u, 1)` is its value at `(1, 1)` times
  a function `holMinorsPi` times the conjugate of another.
* `New.Rows.prod_variableMinor_mem_holomorphicData`,
  `New.Rows.letterPoly_highestVector_mem_holomorphicData`: two families of nonzero holomorphic
  vectors.
* `New.Rows.realPairWeil_mem_span_pairedDetProd`: the definite second group moves a power of a minor
  into the span of the products of minors of Y times the matrix of variables, for any invertible
  matrix Y over E.
* `New.Rows.reproducing_formula_modKernel`: at each point, convolution with `holMinorsPi s u` is a
  finite combination of values of theta lifts to a definite group of rank above `2 * card n`.

Notions from other files:
* `New.PairFock E s s'`: the Fock space of `n' × n` matrices at every infinite place, with the signs
  `New.homSigns s s'`, that is `s'(i) s(j)`, repeated at every place by `New.realSigns`.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.realPairWeil γ e`: the real Weil representation of the pair of unitary groups, twisted by
  `det ^ (-e)` on the first group and `det ^ γ` on the second.
* `New.Rows.holomorphicData s s' O u γ e`: the Fock vectors all of whose coefficients are
  holomorphic of weight `u` on the first group, for the order `O` of its coordinates.
* `New.holMinorsPi s u`: the product over the infinite places of the quotients of minors of weight
  `u`, a function on the product of the unitary groups of signs `s`.

## Relation to the literature

Known result: Basis problem in the stable range, as a reproducing formula. This is a unitary version
at a fixed level, in which pairing with a holomorphic discrete series coefficient is, at each point,
a finite combination, the same for all functions of that level, of values of theta lifts to a large
definite group. It is deduced from injectivity by linear duality. Source: S. Böcherer, Über die
Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen, Math. Z. 183 (1983); J.-S. Li, Crelle 428
(1992).

See also `Lib.Weil.Fock.OscillatorPair` and `Lib.Weil.DualPair.HolomorphicData`.
-/

namespace New.Rows

open MeasureTheory Set Matrix Fock SiegelWeil MvPolynomial Finset Submodule NumberField Sum
  Heisenberg.IsVacuum Fintype ComplexConjugate Space Function Exchange Complex

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable {s : n → ℤˣ} {O : n → ℤ} {E : Type} [Field E] [CMType E]
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {s' : n' → ℤˣ}

/-! ### The coefficient of a product of minors -/

/-- Let the rows `i a` all have sign `κ` for `s'` and let `c` enumerate the indices of sign `κ`
for `s`. The linear substitution of the matrix variables `X (τ, r, k)` by which `(u⁻¹, 1)` acts
multiplies `variableMinor τ i c`, the minor of the variables at the place `τ` in rows `i` and
columns `c`, by the principal minor of `u τ` on the indices of sign `κ`. -/
lemma linSubst_variableMinor {i : p → n'} {c : p → n} {κ : ℤˣ} (hi : ∀ a : p, s' (i a) = κ)
    (hc : c.Injective) (h_range : ∀ k : n, s k = κ ↔ k ∈ Set.range c) (u : GInf E s)
    (τ : InfinitePlace E) :
    linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) (variableMinor τ i c) =
      principalMinor (u τ) (fun k : n ↦ s k = κ) • variableMinor τ i c := by
  -- The substitution multiplies the transposed matrix of variables on the left by the block of
  -- `u τ` on the indices of sign `κ`, which `c` enumerates; take determinants.
  have h_var (a b : p) :
      linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) (X (τ, i b, c a)) =
        ∑ j : p, (u τ : Matrix n n ℂ) (c a) (c j) • X (τ, i b, c j) := calc
    _ = ∑ k : n, (if s k = κ then (u τ : Matrix n n ℂ) (c a) k else 0) • X (τ, i b, k) := by
      simp [complexLinearPart, linSubst, posProj, blockDiagonal_apply, (h_range _).2, hi,
        sum_prod_type, mul_eq_one_iff_eq_inv', Matrix.one_apply, pairSign, pairHomInf, pairHom]
    _ = _ := (sum_of_injective c hc _ _ (by simp +contextual [h_range]) (by simp [h_range])).symm
  have h_minor : principalMinor (u τ) (fun k : n ↦ s k = κ) =
      (of fun a b : p ↦ (u τ : Matrix n n ℂ) (c a) (c b)).det :=
    (det_submatrix_equiv_self
      ((Equiv.ofInjective c hc).trans (Equiv.subtypeEquivRight h_range).symm) _).symm
  rw [variableMinor, ← det_transpose, AlgHom.map_det, ← C_mul', h_minor, C.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun a b ↦ by simpa [Matrix.mul_apply, C_mul'] using h_var a b)

/-- The principal minor of the action of `(u, 1)` on matrices of variables, on the variables of sign
`-1` for `homSigns s s'`, is the product over the places `w` and the rows `r` of the minor of `u w`
of sign `s' r` over `det (u w)`. -/
lemma principalMinor_pairHomInf_neg (s : n → ℤˣ) (s' : n' → ℤˣ) (u : GInf E s) :
    principalMinor (pairHomInf (s' := s') (u, 1))
        (fun i : InfinitePlace E × n' × n ↦ realSigns E (homSigns s s') i = -1) =
      ∏ w : InfinitePlace E,
        (principalMinor (u w) (fun k : n ↦ s k = 1) / (u w : Matrix n n ℂ).det) ^
          card {r : n' // s' r = 1} *
        (principalMinor (u w) (fun k : n ↦ s k = -1) / (u w : Matrix n n ℂ).det) ^
          card {r : n' // s' r = -1} := by
  -- The minor splits over the places and the rows; the row `r` gives the minor of `(u w)⁻¹` of
  -- sign `-s' r`, which `jacobi_complementary_minor` turns into that of `u w` of sign `s' r`.
  have by_sign (w : InfinitePlace E) :
      ∏ σ : ℤˣ, ∏ _r : {r : n' // s' r = σ},
          principalMinor (u w) (fun k : n ↦ σ * s k = 1) / (u w : Matrix n n ℂ).det =
        ∏ r : n', principalMinor (u w) (fun k : n ↦ s' r * s k = 1) / (u w : Matrix n n ℂ).det :=
    prod_fiberwise' s' _
  simp [one_kronecker, jacobi_complementary_minor, neg_eq_iff_eq_neg, div_pow, div_mul_div_comm,
    ← by_sign, pairHomInf, pairHom, pairSign, Int.units_ne_iff_eq_neg,
    GeneralLinearGroup.det_ne_zero]

/-- Let `P` be a polynomial in the variables of sign `1` for `homSigns s s'`, those `(w, r, k)` with
`s' r * s k = 1`, that the substitution attached to `u⁻¹` multiplies by the powers `ν`, `c` of the
two principal minors of `u`. Its coefficient `polyMatrixCoeff` (the pairing of its Fock vector with
the translate by `(u, 1)`) is the value at `(1, 1)` times `holMinorsPi s v u` times the conjugate of
`holMinorsPi s k u`, for `v = (-ν; r₊) + r₋ - e` and `k = (0; c + r₋)`. Here `r₋ = negCount s'`
and `r₊ = card n' - r₋` count the signs of `s'`, `(a; b)` has entries `a` where `s = 1` and `b`
elsewhere, and `e` is the weight of the character on the first group (`e = r₋` for the standard
splitting). -/
lemma polyMatrixCoeff_eq_holMinorsPi_mul_conj (s : n → ℤˣ) (s' : n' → ℤˣ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (hP : P ∈ supported ℂ {p : InfinitePlace E × n' × n | realSigns E (homSigns s s') p = 1})
    {ν c : InfinitePlace E → ℕ} (γ e : InfinitePlace E → ℤ)
    (hscale : ∀ u : GInf E s, linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) P =
      (∏ w : InfinitePlace E, principalMinor (u w) (fun k : n ↦ s k = 1) ^ ν w *
        principalMinor (u w) (fun k : n ↦ s k = -1) ^ c w) • P)
    (u : GInf E s) :
    polyMatrixCoeff s s' γ e P u 1 = polyMatrixCoeff s s' γ e P 1 1 *
      holMinorsPi s (fun (w : InfinitePlace E) (i : n) ↦
        if s i = 1 then -ν w + (negCount s' - e w)
        else (card n' - negCount s' : ℕ) + (negCount s' - e w)) u *
      conj (holMinorsPi s (fun (w : InfinitePlace E) (i : n) ↦
        if s i = 1 then 0 else c w + negCount s') u) := by
  -- `P` has no variable of sign `-1`, so it is harmonic, even with all coordinates in one group,
  -- and `fockMatrixCoeff_eq_fockInner` applies: the coefficient is `⟨v_P', v_P⟩` over the
  -- negative minor of `pairHomInf (u, 1)` and over `∏ det (u w) ^ e w`, with `P'` the substitution
  -- of `P` by `(complexLinearPart (pairHomInf (u, 1)))⁻¹`, which only scales `P`.
  let σ : InfinitePlace E × n' × n → ℤˣ := realSigns E (homSigns s s')
  have harmonic (i j : InfinitePlace E × n' × n) (h : σ i ≠ σ j) : pderiv i (pderiv j P) = 0 := by
    have h_neg {k : InfinitePlace E × n' × n} (hk : σ k ≠ 1) : pderiv k P = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hk' ↦ hk (mem_supported.1 hP hk')
    by_cases hj : σ j = 1
    · rw [New.pderiv_comm, h_neg (h.trans_eq hj), map_zero]
    · rw [h_neg hj, map_zero]
  let t : ℂ := ∏ w : InfinitePlace E, principalMinor (u⁻¹ w) (fun k : n ↦ s k = 1) ^ ν w *
    principalMinor (u⁻¹ w) (fun k : n ↦ s k = -1) ^ c w
  have scale : linSubst (complexLinearPart (pairHomInf (s' := s') (u, 1)))⁻¹ P = t⁻¹ • P := by
    have ht : t ≠ 0 := by simp [t, prod_ne_zero_iff, U.principalMinor_sign_ne_zero, -Pi.inv_apply]
    rw [eq_inv_smul_iff₀ ht, ← map_smul, ← hscale u⁻¹, ← linSubst_mul]
    simp
  have coeff : polyMatrixCoeff s s' γ e P u 1 =
      (∏ w : InfinitePlace E, (u w : Matrix n n ℂ).det ^ e w)⁻¹ *
        (principalMinor (pairHomInf (s' := s') (u, 1)) fun i ↦ σ i = -1)⁻¹ *
        conj t⁻¹ * polyMatrixCoeff s s' γ e P 1 1 := by
    rw [polyMatrixCoeff, polyMatrixCoeff, realPairWeil_apply_apply, map_smul, ← fockMatrixCoeff,
      fockMatrixCoeff_eq_fockInner _ (d := const _ ()) (by simp)
      _ (fun i j _ ↦ harmonic i j) _ (fun i j _ ↦ harmonic i j), scale]
    simp [σ, mul_assoc, Prod.mk_one_one]
  -- The negative minor splits over the places and the rows, and the weights are constant on each
  -- sign, so both sides are products of powers of `det (u w)` and of its two minors, all nonzero.
  rw [coeff, principalMinor_pairHomInf_neg]
  simp (disch := lia) only [holMinorsPi, holMinors_ite_sign]
  simp [t, negCount, ← card_subtype_compl, ← U.principalMinor_coe_inv, ← inv_eq_conj,
    jacobi_complementary_minor, zpow_add₀, zpow_sub₀, div_pow, prod_mul_distrib,
    Int.units_ne_iff_eq_neg, GeneralLinearGroup.det_ne_zero]
  field_simp [prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]

/-! ### Holomorphic products of minors and their translates -/

/-- For signs `+1` on `p` and `-1` on `q`, an order `O` that puts `p` first and a definite second
space of coordinates `n'`, let `Q` be the product over the infinite places of the `d`-th power of
the minor (`variableMinor`) in rows `i` and all the positive columns. Then `Q ≠ 0` and its Fock
vector is holomorphic (`holomorphicData`) of weight `-d` on `p` and `card n'` on `q`, for the
character weights `γ` and `0`. -/
lemma prod_variableMinor_mem_holomorphicData {O : p ⊕ q → ℤ}
    (ho : IsPosFirstOrder (n := p ⊕ q) (1 ⊕ᵥ -1) O) (i : p ↪ n') (d : ℕ) (γ : InfinitePlace E → ℤ) :
    let Q : MvPolynomial (InfinitePlace E × n' × (p ⊕ q)) ℂ :=
      ∏ w : InfinitePlace E, ∏ _ : Fin d, variableMinor w i inl
    Q ≠ 0 ∧
    polyVector (realSigns E (homSigns (1 ⊕ᵥ -1) 1)) Q ∈ holomorphicData (E := E) (1 ⊕ᵥ -1) 1 O
      (fun _ : InfinitePlace E ↦ -d ⊕ᵥ Fintype.card n') γ 0 := by
  -- At each place the polynomial is the product of `d` equal layers, the minor on the rows `i` and
  -- the positive columns; `IsLayering.isJointHighest_of_eq_prod_det` makes it a joint harmonic and
  -- `prod_mem_holomorphicData` concludes.
  let ρ : Fin d → p → n' := fun _ ↦ i
  let κ : Fin d → p → p ⊕ q := fun _ ↦ inl
  let T (w : InfinitePlace E) : FockDualPair (1 : n' → ℤˣ) (1 ⊕ᵥ -1 : p ⊕ q → ℤˣ) (n' × (p ⊕ q)) :=
    FockDualPair.std 1 (1 ⊕ᵥ -1) (γ w) (-0) -- `-0`, as in `prod_mem_holomorphicData`
  let ν (w : InfinitePlace E) (r : n') : ℤ :=
    (T w).vacuumWeight 1 + ∑ t : Fin d, ∑ a : p with ρ t a = r, ((T w).varSign (r, κ t a)).1
  have h_rows (w : InfinitePlace E) : IsLayering (T w) 0 (ν w) ρ κ :=
    { injective _ := i.2, sign_eq := by simp [κ], closed := by simp, weight_eq _ := rfl }
  have h_cols (w : InfinitePlace E) : IsLayering (T w).swap (-O) (-d ⊕ᵥ card n') κ ρ :=
    { injective _ := inl_injective, sign_eq := by simp, closed := by simp [κ, T]
      weight_eq := by simp [κ, T, filter_eq', vacuumWeight, pairSign] }
  exact prod_mem_holomorphicData ho (l := fun _ ↦ O) (by simp)
    (fun w ↦ (h_rows w).isJointHighest_of_eq_prod_det (h_cols w) rfl)
    (by simp [ρ, κ, T, variableMinor, AlgHom.map_det, Matrix.map])

/-- For signs `+1` on `p` and `-1` on `q`, let `Y` be an invertible matrix over `E`. An element `y`
of the definite second group maps, under `realPairWeil`, the Fock vector of the product over the
places `w` of the `d`-th power of the minor in rows `i` and the columns of sign `+1` into the span
of the Fock vectors of `pairedDetProd`: for a choice `I` of rows, the product over `w` and `k` of
the determinants of the rows `I w k` of `Φ w Y` times the positive columns of variables, `Φ w`
being the chosen embedding of `E` at `w`. -/
lemma realPairWeil_mem_span_pairedDetProd (i : p → n') {Y : Matrix n' n' E} (hY : IsUnit Y) (d : ℕ)
    (γ : InfinitePlace E → ℤ) (y : GInf E 1) :
    realPairWeil (s := 1 ⊕ᵥ -1) (s' := 1) γ 0 (1, y)
        (polyVector (realSigns E (homSigns (1 ⊕ᵥ -1) 1))
          (∏ w : InfinitePlace E, ∏ _ : Fin d, variableMinor w i (inl : p → p ⊕ q))) ∈
      span ℂ (Set.range fun I : InfinitePlace E → Fin d → p → n' ↦
        polyVector (realSigns E (homSigns (1 ⊕ᵥ -1) 1))
          (pairedDetProd (fun (w : InfinitePlace E) (k : n') (b : p) ↦ X (w, k, inl b))
            fun (w : InfinitePlace E) (k : Fin d) ↦ (Y.map (Φ w)).submatrix (I w k) id)) := by
  -- `(1, y)` substitutes `yᵀ` in the positive columns. As `Y` is invertible, the rows of `yᵀ` are
  -- combinations of the rows of `Y`, and multilinearity of the determinant expands each
  -- substituted minor as a combination of minors in the rows of `Y`.
  have h_rows (w : InfinitePlace E) (a : n') :
      ∃ v : n' → ℂ, ∀ k : n', ∑ c : n', v c * Φ w (Y c k) = (y w : Matrix n' n' ℂ) k a := by
    obtain ⟨v, hv⟩ := vecMul_surjective_iff_isUnit.2 (hY.map (Φ w).mapMatrix)
      ((y w : Matrix n' n' ℂ)ᵀ a)
    exact ⟨v, congrFun hv⟩
  choose M hM using h_rows
  -- `row w c` is the row `c` of `Φ w Y` times the positive columns of variables at `w`
  let row (w : InfinitePlace E) (c : n') (b : p) :
      MvPolynomial (InfinitePlace E × n' × (p ⊕ q)) ℂ := ∑ k, C (Φ w (Y c k)) * X (w, k, inl b)
  -- By `realPairWeil_polyVector`, `(1, y)` acts as a scalar times a linear substitution `σ` of the
  -- variables; only the effect of `σ` on the positive columns matters.
  rw [realPairWeil_polyVector _ _ (by simp) (by simp)]
  refine smul_mem _ _ ?_
  generalize hσ : (aeval _ : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial _ ℂ) = σ
  have h_entry (w : InfinitePlace E) (a : n') (b : p) :
      σ (X (w, a, inl b)) = (∑ c : n', M w a c • row w c) b := by
    simpa [← hσ, row, ← hM, sum_smul, mul_smul, C_mul', smul_sum, Matrix.one_apply] using sum_comm
  have h_minor (w : InfinitePlace E) : σ (variableMinor w i inl) =
      ∑ r : p → n', (∏ a : p, M w (i a) (r a)) • (of fun a ↦ row w (r a)).det := calc
    _ = (of fun a : p ↦ ∑ c : n', M w (i a) c • row w c).det :=
      (σ.map_det _).trans (congrArg det (Matrix.ext fun a b ↦ h_entry w (i a) b))
    -- the determinant is multilinear in its rows
    _ = ∑ r : p → n', (of fun a : p ↦ M w (i a) (r a) • row w (r a)).det :=
      detRowAlternating.toMultilinearMap.map_sum fun a c ↦ M w (i a) c • row w c
    _ = _ := Finset.sum_congr rfl fun r _ ↦
      (detRowAlternating.toMultilinearMap.restrictScalars ℂ).map_smul_univ _ fun a ↦ row w (r a)
  simp only [map_prod σ, h_minor, prod_univ_sum, prod_smul, map_sum, map_smul]
  -- by definition `pairedDetProd` is a product of minors in the rows `row w c`
  exact sum_smul_mem _ _ fun r _ ↦ subset_span ⟨r, rfl⟩

/-- Let the order `O` put the sign `+1` first. (a) Within each sign the parameter `l` increases
along `O`, and `l` is injective. (b) `o a` counts the indices `b` of the sign of `a`
with `s a * l a < s a * l b`. (c) The column multiplicities `κ τ i` vanish for `i` above the
number of indices of sign `c`. Let `Q` be the polynomial `letterPoly` of the highest vector of
weight `κ`: the product over the places `τ` and the sizes `i < card n'` of the `κ τ i`-th powers
of minors of size `i` of the variables, on the rows where `equivFin n'` takes its `i` largest
values and the columns `a` of sign `c` with `o a < i`. Then `Q` is nonzero and its Fock vector is
holomorphic (`holomorphicData`), for the character weights `γ` and `w`, of weight `staircaseWeight`:
at each column the vacuum weight shifted by `-w τ`, minus the sign times the number of these minors
that contain the column. -/
lemma letterPoly_highestVector_mem_holomorphicData (hO : IsPosFirstOrder s O) {E : Type} [Field E]
    [CMType E] {o : n → ℕ} {l : n → ℤ}
    (hl : ∀ a b : n, s a = s b → O a < O b → l a < l b) (hl_inj : l.Injective)
    (ho_count : ∀ a : n, o a = #{b : n | s b = s a ∧ s a * l a < s a * l b}) (c : ℤˣ)
    {κ : InfinitePlace E → ℕ → ℕ} {γ w : InfinitePlace E → ℤ}
    (hκ : ∀ (τ : InfinitePlace E) (i : ℕ), Fintype.card {a : n // s a = c} < i → κ τ i = 0) :
    let Q : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
      letterPoly s o c κ (highestVector κ fun (_ : InfinitePlace E) (i : n') ↦ equivFin n' i)
    Q ≠ 0 ∧
    polyVector (realSigns E (homSigns s 1)) Q ∈ holomorphicData (E := E) s 1 O
      (fun τ : InfinitePlace E ↦ staircaseWeight n' s o (Pi.single c (κ τ)) (-w τ)) γ w := by
  -- At each place the polynomial is the staircase of `isJointHighest_prod_det_pow_staircaseWeight`
  -- with minors of sign `c` only.
  have h_inj : Injective fun i : n' ↦ (c * equivFin n' i : ℤ) := by
    fin_cases c <;> simp [Fin.val_inj, Injective]
  have h_cols (τ : InfinitePlace E) (η : ℤˣ) (i : ℕ) (hi_gt : card {a : n // s a = η} < i)
      (_ : i < card n') : (Pi.single c (κ τ) : ℤˣ → ℕ → ℕ) η i = 0 := by
    obtain rfl | hη := eq_or_ne η c
    · rw [Pi.single_eq_same, hκ τ i hi_gt]
    · rw [Pi.single_eq_of_ne hη, Pi.zero_apply]
  refine prod_mem_holomorphicData hO (fun _ ↦ hl)
    (fun τ ↦ isJointHighest_prod_det_pow_staircaseWeight hl_inj h_inj ho_count (Pi.single c (κ τ))
      (h_cols τ)
      (by fin_cases c <;> simp) fun _ ↦ rfl) ?_
  -- Unfold the highest vector: it is the product of these minors.
  fin_cases c <;>
    simp [letterPoly, highestVector, weylKernel, highestPoly, tableauPoly, minor, permArray,
      fockLetters, ite_and, sum_filter, rowSubst, apply_ite, decreasingPosition, AlgHom.map_det,
      Matrix.map, staircaseBlock]

/-! ### The reproducing formula -/

/-- Let `S` have signs `s` and let the order `O` put the sign `+1` first. Let `u` be `K`-dominant
for `O`, with `holMinorsPi s u` integrable; this is the function on the real points `h` given by the
product over the infinite places `τ` of the quotients of minors of weight `u τ` at `h τ`. Let
`Q₀ ≠ 0` have a holomorphic Fock vector of weight `u` for the character weights `γ'`, `γ`. Let `c`
and `b` be the characters of the theta kernel of `S` and the standard definite space of rank
`card n'`, with `b` of weight `γ` and trivial tame part (`b.HasWeight γ 1`). Let `𝔪 = (N)` have a
prime divisor and let `card n'` exceed twice `card n`. If `ψ` is rapidly decreasing of level `N` and
its lift by the datum (`modDatum`) of `Q₀` and of the indicator of the matrix of `e : n ↪ n'` modulo
`𝔪` vanishes, then `realConv (holMinorsPi s u) ψ`, the convolution of `ψ` with it over the real
points, vanishes. -/
lemma realConv_holMinorsPi_eq_zero_of_lift_eq_zero (ho : IsPosFirstOrder s O) {E : Type} [Field E]
    [CMType E] [WeilData E] {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places) (S : Space E n s) {c b : AutChar E}
    {γ' γ : InfinitePlace E → ℤ} {u : InfinitePlace E → n → ℤ} (hb : b.HasWeight γ 1)
    (h_dom : ∀ w : InfinitePlace E, IsKDominant s O (u w)) (h_int : Integrable (holMinorsPi s u))
    (h_rank : 2 * Fintype.card n < Fintype.card n') (e : n ↪ n')
    {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_hol : polyVector (realSigns E (homSigns s 1)) Q₀ ∈ holomorphicData s 1 O u γ' γ)
    {ψ : G E s → ℂ} (hψ : ψ ∈ rapidOfLevel S N) (h_lift : lift (pairThetaKer S (stdSpace E n') c b)
      (modDatum S (stdSpace E n') 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
        (polyVector (realSigns E (homSigns s 1)) Q₀)) ψ = 0) :
    realConv (holMinorsPi s u) ψ = 0 := by
  -- The matrix coefficient `φ` of `v₀` is holomorphic and hermitian, so it is a multiple of
  -- `holMinorsPi s u`; the vanishing of the lift kills the convolution of `ψ` with `φ`.
  let v₀ : PairFock E s (1 : n' → ℤˣ) := polyVector _ Q₀
  let Ψ : Matrix n' n 𝔪.ResidueRing → ℂ := Pi.single (inclMatrix 𝔪.ResidueRing e) 1
  let φ (h : GInf E s) : ℂ := fockInner v₀ (realPairWeil γ' γ (h, 1) v₀)
  have hermitian (h : GInf E s) : φ h⁻¹ = conj (φ h) := by
    rw [conj_modelInner, ← modelInner_weilRep (realAction _) (pairHomInf (h⁻¹, 1))]
    simp [φ, realPairWeil, rep_apply_apply, ← map_mul, inv_eq_conj, Prod.mk_one_one]
  have coeff (h : GInf E s) : φ h = holMinorsPi s u h * fockInner v₀ v₀ := by
    simpa [Prod.mk_one_one] using (hQ₀_hol (fockInner v₀)).eq_holMinorsPi_mul ho h_dom hermitian h
  -- The finite datum of `Ψ` is sharp for the level `1 mod 𝔪`, under which `ψ` is invariant.
  have sharp : IsSharp b 𝔪.places.conjClosure (vacuumDatum S (stdSpace E n') 𝔪 Ψ).1
      (𝔪.levelOfSubgroup ⊥) (star Ψ ⬝ᵥ Ψ / card (n' × n → 𝔪.ResidueRing) / card
        (GL n 𝔪.ResidueRing)) :=
    isSharp_vacuumDatum_of_mul_eq_one _ b (.inr h𝔪) (inclMatrix 𝔪.ResidueRing e)ᵀ
      (by simp [Ψ, Pi.single_apply]) (by simp) (by simp [Ψ])
  obtain ⟨h_rapid, h_inv⟩ := Submodule.mem_inf.1 hψ
  have level : HasLevel ψ (𝔪.levelOfSubgroup ⊥) :=
    forall_mem_image.2 fun k hk ↦ congrFun (h_inv ⟨k, (𝔪.mem_principalLevel_iff hN k).2 hk⟩)
  have conv_zero : realConv φ ψ = 0 :=
    realConv_eq_zero_of_lift_eq_zero sharp v₀ level h_rapid h_rank h_lift γ'
      (show Integrable φ by simp [funext coeff, h_int.mul_const])
  have h_scale : realConv φ ψ = fockInner v₀ v₀ • realConv (holMinorsPi s u) ψ := funext fun y ↦ by
    simp [realConv, coeff, ← integral_const_mul, mul_assoc, mul_left_comm (holMinorsPi s u _)]
  have inner_ne : fockInner v₀ v₀ ≠ 0 := eq_zero_of_modelInner_self.mt (by simp [v₀, hQ₀_ne])
  exact (smul_eq_zero_iff_right inner_ne).1 (h_scale.symm.trans conv_zero)

/-- Let the characters `c` and `b` define the theta kernel of a hermitian space `S` of signs `s` and
the standard definite space of rank `card n'`, let `c` have weight `γ'` and trivial tame part
(`c.HasWeight γ' 1`), let `𝔪 = (N)`, and let `ψ` be a rapidly decreasing automorphic function for
`S` (`ψ ∈ S.rapidFunctions`). For each class `p` of level `N` of the definite unitary group, let the
span of the Fock vectors of the `Q p i` contain the translates of the vector of `Q₀` by the real
points of that group. If, at each class `p`, the theta lift of `ψ` by each `Q p i`, taken with the
indicator of the matrix of the inclusion `e` modulo `𝔪` (the datum `modDatum`: the Fock vector
paired by `integrated` with the Schrödinger operator of that indicator on the vacuum), vanishes,
then the lift by `Q₀` vanishes everywhere. -/
lemma lift_modDatum_eq_zero_of_mem_span {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)] (hN : 𝔪.ideal = Ideal.span {N}) (S : Space E n s)
    {c b : AutChar E} {γ' : InfinitePlace E → ℤ} (hc : c.HasWeight γ' 1) (e : n ↪ n')
    {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} {ι : Type*}
    (Q : StdClasses (principalLevel n' N) → ι → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h_span : ∀ (p : StdClasses (principalLevel n' N)) (y : GInf E 1),
      realPairWeil (s := s) (s' := 1) γ' 0 (1, y) (polyVector (realSigns E (homSigns s 1)) Q₀) ∈
        span ℂ (Set.range fun i : ι ↦ polyVector (realSigns E (homSigns s 1)) (Q p i)))
    {ψ : G E s → ℂ} (h_rapid : ψ ∈ S.rapidFunctions)
    (h_zero : ∀ (p : StdClasses (principalLevel n' N)) (i : ι),
      lift (pairThetaKer S (stdSpace E n') c b)
        (modDatum S (stdSpace E n') 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
          (polyVector (realSigns E (homSigns s 1)) (Q p i))) ψ (1, p.out) = 0) :
    lift (pairThetaKer S (stdSpace E n') c b)
      (modDatum S (stdSpace E n') 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
        (polyVector (realSigns E (homSigns s 1)) Q₀)) ψ = 0 := by
  -- Move `y` to the representative of its class `p` by a rational point, a point of level `N` and
  -- a real point, and expand the translate of the vector of `Q₀` in the `Q p i`.
  let T : Space E n' 1 := stdSpace E n'
  let K : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T c b
  let Ψ : Matrix n' n 𝔪.ResidueRing → ℂ := Pi.single (inclMatrix 𝔪.ResidueRing e) 1
  ext y
  obtain ⟨p, g, w, hy⟩ :=
    exists_eq_map_mul_rep_mul T.embFin (principalLevel n' N) (fun p ↦ p.out_eq) y.2
  have y_eq : y = T.ratEmbed g * (1, p.out) * (1, w.1) * ((T.ratEmbed g⁻¹ * y).1, 1) :=
    Prod.ext (by simp) (hy.trans (mul_one _).symm)
  have fixed (v : PairFock E s (1 : n' → ℤˣ)) :
      pairWeil S T c b (1, 1, w.1) (modDatum S T 𝔪 Ψ v) = modDatum S T 𝔪 Ψ v := by
    simpa [hc.apply_det_eq_one w.2.1, (𝔪.mem_principalLevel_iff hN _).1, Prod.mk_one_one] using
      pairWeil_modDatum_stdLevel S T c b 𝔪 1 ⟨w, w.2.1⟩ Ψ v
  -- `Λ` sends `v` to the lift of `ψ` by the datum of `v` and `Ψ` at the class `p`.
  let Λ : PairFock E s (1 : n' → ℤˣ) →ₗ[ℂ] ℂ :=
    .proj (1, p.out) ∘ₗ K.liftBilin.flip ⟨ψ, h_rapid⟩ ∘ₗ ((integrated (S.hom T)).flip
      ((S.hom T).schrodingerOp 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix)) (S.hom T).vacElem)).1
  have hΛ (v : PairFock E s (1 : n' → ℤˣ)) : Λ v = lift K (modDatum S T 𝔪 Ψ v) ψ (1, p.out) := rfl
  have moved (v : PairFock E s (1 : n' → ℤˣ)) : lift K (modDatum S T 𝔪 Ψ v) ψ y =
      Λ (realPairWeil (s := s) (s' := 1) γ' 0 (1, (T.ratEmbed g⁻¹ * y).1) v) := by
    simp only [hΛ, modDatum] at fixed ⊢
    conv_lhs => rw [y_eq]
    rw [lift_mul_right, lift_mul_right, K.fixesLeft_lift _ ⟨g, rfl⟩,
      pairWeil_integrated_right c, fixed]
  -- `Λ` vanishes on the span of the `Q p i`.
  exact (moved _).trans (mem_span.1 (h_span p _) Λ.ker (range_subset_iff.2 (h_zero p)))

/-- Reproducing formula. Let the order `O` put the sign `+1` first, and let `S` be a hermitian space
over `E` of signs `s`. Assume: (a) `𝔪 = (N)` has a prime divisor, and the characters `c` and `b`
have weights `γ'` and `γ` and trivial tame part; (b) `u` is `K`-dominant for `O` and
`holMinorsPi s u` (the product over infinite places `w` of the quotients of minors `holMinors` of
weight `u w`) is integrable; (c) the definite space `New.stdSpace` of rank `card n'` has more than
twice the rank of `S`; (d) `Q₀ ≠ 0` and its Fock vector is holomorphic of weight `u` for the
character weights `γ'` and `γ`; (e) for each class `p` of level `N` of the unitary group of this
definite space, the span of the Fock vectors of the `Q p i` contains the translates of that of `Q₀`
by the real points of that group. Then for each point `x` there are constants `a` such that, for all
`ψ` in `rapidOfLevel S N` (rapidly decreasing, automorphic and of level `N`), the integral
`∫ ψ(x (h, 1)) holMinorsPi s u h dh` over `h` in the archimedean group `∏_w U(diag s)` is the sum of
`a (p, i)` times the integral of `ψ` against the theta kernel `modKernelStdSpace` at the class `p`
(the kernel of the lift by `pairThetaKer S (stdSpace E n') c b` with the datum `modDatum`), taken
with polynomial `Q p i` and, modulo `𝔪`, the indicator of the matrix of the inclusion `e`. -/
lemma reproducing_formula_modKernel (ho : IsPosFirstOrder s O) {E : Type} [Field E] [CMType E]
    [WeilData E] {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places) (S : Space E n s) {c b : AutChar E}
    {γ' γ : InfinitePlace E → ℤ} {u : InfinitePlace E → n → ℤ} (hc : c.HasWeight γ' 1)
    (hb : b.HasWeight γ 1) (h_dom : ∀ w : InfinitePlace E, IsKDominant s O (u w))
    (h_int : Integrable (holMinorsPi s u)) (h_rank : 2 * Fintype.card n < Fintype.card n')
    (e : n ↪ n') {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_hol : polyVector (realSigns E (homSigns s 1)) Q₀ ∈ holomorphicData s 1 O u γ' γ)
    {ι : Type*} [Fintype ι]
    (Q : StdClasses (principalLevel n' N) → ι → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h_span : ∀ (p : StdClasses (principalLevel n' N)) (y : GInf E 1),
      realPairWeil (s := s) (s' := 1) γ' 0 (1, y) (polyVector (realSigns E (homSigns s 1)) Q₀) ∈
        span ℂ (Set.range fun i : ι ↦ polyVector (realSigns E (homSigns s 1)) (Q p i)))
    (x : (InfinitePlace E → USign s) × Gf E n) :
    ∃ a : StdClasses (principalLevel n' N) × ι → ℂ, ∀ ψ : G E s → ℂ, ψ ∈ rapidOfLevel S N →
      ∫ h : InfinitePlace E → USign s, ψ (x * (h, 1)) * holMinorsPi s u h =
        ∑ i : StdClasses (principalLevel n' N) × ι,
          a i * ∫ g : G E s, ψ g * modKernelStdSpace S c b 𝔪
            (Pi.single (inclMatrix 𝔪.ResidueRing e) 1)
            (Q i.1 i.2) g i.1.out ∂S.quotMeasure := by
  -- On the space `rapidOfLevel S N` the left side is a linear form `ℓ` and the pairings on the
  -- right are linear forms `L i`. It is enough that `ℓ` vanishes where all `L i` do. There the
  -- theta lift by `Q₀` is `0`, so the convolution with `holMinorsPi s u` vanishes.
  let T : Space E n' 1 := stdSpace E n'
  let K : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T c b
  let Ψ : Matrix n' n 𝔪.ResidueRing → ℂ := Pi.single (inclMatrix 𝔪.ResidueRing e) 1
  let L (i : StdClasses (principalLevel n' N) × ι) : rapidOfLevel S N →ₗ[ℂ] ℂ :=
    .proj (1, i.1.out) ∘ₗ
      K.liftBilin (modDatum S T 𝔪 Ψ (polyVector _ (Q i.1 i.2))) ∘ₗ inclusion inf_le_left
  have integrable (ψ : rapidOfLevel S N) :
      Integrable fun h : GInf E s ↦ holMinorsPi s u h * ψ.1 (x * (h, 1)) := by
    obtain ⟨⟨⟨h_cont, -⟩, h_decay⟩, -⟩ := ψ.2
    exact (IsBoundedMeasurable.of_continuous h_decay.bounded h_cont).integrable_mul_comp h_int _
  let ℓ : rapidOfLevel S N →ₗ[ℂ] ℂ :=
    { toFun ψ := realConv (holMinorsPi s u) ψ.1 x
      map_add' ψ ψ' := by simp [realConv, mul_add, integral_add, integrable]
      map_smul' z ψ := by simp [realConv, mul_left_comm (holMinorsPi s u _) z, integral_const_mul] }
  suffices ker_le : ⨅ i : StdClasses (principalLevel n' N) × ι, (L i).ker ≤ ℓ.ker by
    obtain ⟨a, ha⟩ : ∃ a : StdClasses (principalLevel n' N) × ι → ℂ, ∑ i, a i • L i = ℓ :=
      (mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker ker_le)
    refine ⟨a, fun ψ hψ ↦ ?_⟩
    have h_L (i : StdClasses (principalLevel n' N) × ι) : L i ⟨ψ, hψ⟩ =
        ∫ g : G E s, modKernelStdSpace S c b 𝔪 Ψ (Q i.1 i.2) g i.1.out * ψ g ∂S.quotMeasure := rfl
    simpa [mul_comm (ψ _), h_L, ℓ, realConv, Ψ] using (LinearMap.congr_fun ha ⟨ψ, hψ⟩).symm
  rintro ⟨ψ, hψ⟩ h_ker
  have lift_zero : lift K (modDatum S T 𝔪 Ψ (polyVector _ Q₀)) ψ = 0 :=
    lift_modDatum_eq_zero_of_mem_span hN S hc e Q h_span (Submodule.mem_inf.1 hψ).1 fun p i ↦
      (mem_iInf _).1 h_ker (p, i)
  have conv_zero : realConv (holMinorsPi s u) ψ = 0 :=
    realConv_holMinorsPi_eq_zero_of_lift_eq_zero ho hN h𝔪 S hb h_dom h_int h_rank e hQ₀_ne hQ₀_hol
      hψ lift_zero
  exact congrFun conv_zero x

end New.Rows

end GrhPort7

-- Lib.GLn.SchurModule.Polarisation
section GrhPort8

/-!
# Irreducibility under U(n)^Φ, polarisation and averaging of determinant polynomials

The representations `New.conjWeylRep κ e` of the compact group U(n)^Φ are irreducible, and so is the
module `New.nablaFamily` of semi-invariant polynomials.

## Main definitions and results

* `New.span_conjWeylRep_eq_top`, `New.mem_span_rowSubst_unitary`: irreducibility under U(n)^Φ, for
  coordinate vectors and for semi-invariant polynomials.
* `New.exists_pairedDetProd_eq_sum_unitary`: for `card p < card n`, a product of determinants
  `det (η τ k * Y τ)` is a combination of unitary translates of one product of powers of minors,
  with coefficients independent of `Y`.
* `New.exists_forall_eq_mul_map_det_pow`: a linear form `M` that takes the unitary translates of a
  polynomial `q` in square matrices to `t * ∏ τ, det (u τ) ^ c τ` has
  `t = a * M (∏ τ, det (z τ) ^ c τ)`, with `a` depending only on `q` and `c`.

Notions from other files:
* `New.conjWeylRep κ e`: the action of U(n)^Φ on the coordinate vectors `WeylIndex n κ → ℂ` by the
  Schur matrices of the conjugate matrices, times the powers `e` of their determinants;
  `USign (1 : n → ℤˣ)` is the unitary group U(n).
* `New.nablaFamily`: the module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ,
  whose weight has `κ τ h` columns of height `h` at τ, for the heights below |n_τ|.
* `New.rowSubst`: for matrices z_τ, the substitution f ↦ f(zy).
* `New.pairedDetProd`: the element ∏_τ ∏_k det(η_{τk} Y_τ) of a ℂ-algebra S, for n×p matrices Y_τ
  over S and complex p×n matrices η_{τk}.
* `New.Rows.variableMinor`: the minor det(x_{τ,i(a),j(b)}) of the matrix of variables at τ, in rows
  i and columns j.

## Relation to the literature

Irreducibility under U(n) is part of the known theory of the contravariant form on Weyl's lattice.
See `Lib.GLn.SchurModule.SchurNorm`.
-/

noncomputable section

/-!
## Irreducibility and polarisation of products of determinants

Let `card p < card n`. A product of `d τ` maximal minors of each `n × p` matrix of variables lies in
the module `New.nablaFamily` whose diagram at `τ` has `d τ` columns of height `card p`. This module
is irreducible under U(n)^Φ, so the unitary translates of one product of powers of minors span it.
-/

section Polarisation

open Matrix MvPolynomial Submodule Fintype ComplexOrder New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n] {κ : Φ → ℕ → ℕ}

/-- The representation `New.conjWeylRep κ e` of the product over `Φ` of copies of U(n) (`USign 1`),
acting on complex coordinate vectors `WeylIndex n κ → ℂ` (`WeylIndex n κ` indexes a basis of the
Weyl module below, whose dimension is `card (WeylIndex n κ)`) by the matrices `New.conjWeylMatrix`,
is irreducible: the translates of any non-zero vector `v` span the whole space. This is the Weyl
module with `κ τ h` columns of height `h` at `τ`, twisted by the powers `e` of the determinants. -/
lemma span_conjWeylRep_eq_top (e : Φ → ℤ) {v : WeylIndex n κ → ℂ} (hv : v ≠ 0) :
    span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦ conjWeylRep κ e x v) = ⊤ := by
  -- If `w` is outside the span, some linear form `f` kills all translates of `v` and has `f w ≠ 0`.
  -- By Schur orthogonality `(dim ρ)⁻¹ ⟨v, v⟩ f w` is the integral of `f (ρ(x) v) ⟨v, ρ(x⁻¹) w⟩`.
  refine eq_top_iff'.2 fun w ↦ by_contra fun hw ↦ ?_
  obtain ⟨f, hf_ne : f w ≠ 0, hf_ker⟩ := exists_le_ker_of_notMem hw
  have h_kill (x : Φ → USign (1 : n → ℤˣ)) : f (conjWeylRep κ e x v) = 0 :=
    hf_ker (subset_span ⟨x, rfl⟩)
  have h_norm : gramForm v v ≠ 0 := (weylGramOver_posDef.dotProduct_mulVec_pos hv).ne'
  have h_zero : (card (WeylIndex n κ) : ℂ)⁻¹ * gramForm v v * f w = 0 := by
    simp [-card_pi, ← schur_orthogonality e f v w v, h_kill]
  simp [-card_pi, h_norm, hf_ne] at h_zero

/-- The module `New.nablaFamily` of Borel semi-invariant polynomials of weight `κ` is irreducible
under U(n)^Φ: if `f` is a non-zero member (a polynomial in `MatrixPoly (Σ _ : Φ, n) ℂ`, whose
variables are `X (⟨τ, i⟩, t)` with row `(τ, i)` and column `t : ℕ`), each member `g` is a linear
combination of the polynomials `y ↦ f (uᵀ y)` with `u` in U(n)^Φ = `Φ → USign 1`. Here
`New.rowSubst z f` is `y ↦ f (z y)`.

This is Weyl's theorem that the highest weight modules of GL_n(ℂ) are irreducible under the compact
group U(n), for polynomial weights and products of copies of U(n). -/
lemma mem_span_rowSubst_unitary {f g : MatrixPoly (Σ _ : Φ, n) ℂ}
    (hf : f ∈ nablaFamily ℂ (fun _ : Φ ↦ n) κ) (hf_ne : f ≠ 0)
    (hg : g ∈ nablaFamily ℂ (fun _ : Φ ↦ n) κ) :
    g ∈ span ℂ (Set.range fun u : Φ → USign (1 : n → ℤˣ) ↦
      rowSubst (fun τ : Φ ↦ (u τ).val.valᵀ) f) := by
  -- `toPoly` maps the coordinate vectors onto `nablaFamily` and turns the action of `x` into
  -- substitution of the transpose of the conjugate of `x`, which is again unitary.
  rw [← range_toPoly] at hf hg
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, rfl⟩ := hg

  let bar : USign (1 : n → ℤˣ) →* USign (1 : n → ℤˣ) := U.map (starRingEnd ℂ)
  have h_translate (x : Φ → USign (1 : n → ℤˣ)) :
      toPoly (fun _ : Φ ↦ n) κ (conjWeylRep κ 0 x v) =
        rowSubst (fun τ : Φ ↦ (bar (x τ)).val.valᵀ) (toPoly (fun _ : Φ ↦ n) κ v) := by
    have h_rep : conjWeylRep κ 0 x v = schur κ (fun τ : Φ ↦ (bar (x τ)).val.val) *ᵥ v := by
      simp [conjWeylRep, weylRep, bar, U.map]
    rw [h_rep, toPoly_schur FitsRanks.refl]
    simp [schurDetExp, detPow]
  have hw : w ∈ span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦ conjWeylRep κ 0 x v) := by
    simp [span_conjWeylRep_eq_top 0 (ne_zero_of_map hf_ne)]
  refine span_mono ?_ (apply_mem_span_image_of_mem_span (toPoly (fun _ : Φ ↦ n) κ) hw)
  rintro _ ⟨-, ⟨x, rfl⟩, rfl⟩
  exact ⟨bar ∘ x, (h_translate x).symm⟩

variable {p : Type} [Fintype p] [DecidableEq p] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]

omit [DecidableEq Φ] [DecidableEq n] in
/-- An algebra map `φ` carries `pairedDetProd Y η`, the product over `τ` and `k` of the
`det (η τ k * Y τ)`, to the same product for the images of the matrices `Y τ` under `φ`. -/
lemma map_pairedDetProd {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']
    (φ : S →ₐ[ℂ] S') (Y : Φ → n → p → S) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    φ (pairedDetProd Y η) = pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ φ (Y τ i k)) η := by
  simp [pairedDetProd, det_apply', Matrix.mul_apply]

omit [DecidableEq Φ] [DecidableEq n] in
/-- Let `card p < card n` and let `Y τ` be the `n × p` matrix formed by the first `card p` columns
of the variables at `τ`, numbered by `equivFin p`. The product `pairedDetProd Y η` of the
`det (η τ k * Y τ)` lies in the module `New.nablaFamily` of Borel semi-invariants whose diagram at
`τ` has `card (ι τ)` columns of height `card p`. -/
lemma pairedDetProd_mem_nablaFamily (hp : card p < card n) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η ∈
      nablaFamily ℂ (fun _ : Φ ↦ n) fun τ : Φ ↦ Pi.single (card p) (card (ι τ)) := by
  -- By the Cauchy–Binet formula each factor is a combination of maximal minors of `Y τ`.
  let Y (τ : Φ) (i : n) (k : p) : MatrixPoly (Σ _ : Φ, n) ℂ := X (⟨τ, i⟩, (equivFin p k : ℕ))
  have h_factor (τ : Φ) (c : Matrix p n ℂ) :
      (c.map (algebraMap ℂ (MatrixPoly (Σ _ : Φ, n) ℂ)) * of (Y τ)).det ∈
        nabla ℂ (Sigma.fst (β := fun _ : Φ ↦ n))
          (∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1) := by
    have h_det : (c.map (algebraMap ℂ (MatrixPoly (Σ _ : Φ, n) ℂ)) * of (Y τ)).det =
        (of fun s t : Fin (card p) ↦ ∑ i : n, c.submatrix (equivFin p).symm id s i •
          X (R := ℂ) ((⟨τ, i⟩ : Σ _ : Φ, n), (t : ℕ))).det := by
      rw [← det_submatrix_equiv_self (equivFin p).symm]
      simp [Y, Matrix.mul_apply, smul_eq_C_mul, Matrix.submatrix]
    rw [h_det, det_sum_smul_X]
    exact sum_mem fun I _ ↦ smul_mem _ _ (minor_mem_nabla fun _ ↦ rfl)
  have h_weight :
      diagramWeight (rankAt fun _ : Φ ↦ n) (fun τ : Φ ↦ Pi.single (card p) (card (ι τ))) =
        ∑ τ : Φ, ∑ _k : ι τ, ∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1 := by
    simp [diagramWeight, Pi.single_apply, hp]
  rw [nablaFamily, h_weight]
  -- Semi-invariants multiply and their weights add.
  exact SetLike.prod_mem_graded _ _ _ fun τ _ ↦
    SetLike.prod_mem_graded _ _ _ fun k _ ↦ h_factor τ (η τ k)

omit [DecidableEq Φ] [DecidableEq n] in
/-- Let `Y τ` be the `n × p` matrix formed by the first `card p` columns of the variables at `τ`,
numbered by `equivFin p`. The substitution `rowSubst z` of `z y` for `y` takes `pairedDetProd Y η`,
the product of the `det (η τ k * Y τ)`, to the product of the `det (η τ k * z τ * Y τ)`. -/
lemma rowSubst_pairedDetProd_X (z : Φ → Matrix n n ℂ) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    rowSubst z (pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η) =
      pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ)))
        fun (τ : Φ) (k : ι τ) ↦ η τ k * z τ := by
  rw [map_pairedDetProd]
  simp only [pairedDetProd, Matrix.map_mul, Matrix.mul_assoc]
  congr! 4
  -- Entry by entry, the substitution takes the matrix `Y τ` of variables to `z τ * Y τ`.
  ext : 2
  simp [rowSubst, Matrix.mul_apply, smul_eq_C_mul]

/-- Polarisation. Let `card p < card n`, and let `η₀` be the `p × n` matrix whose row `k` is the
standard basis vector at `r k`, for an injective `r`. For all complex `p × n` matrices `η τ k`, the
product `pairedDetProd Y η` of the `det (η τ k * Y τ)` is a finite combination of the products
`∏ τ, det (η₀ * (u τ)ᵀ * Y τ) ^ card (ι τ)` with `u τ` unitary (`USign 1` is U(n)). The
coefficients do not depend on the matrices `Y τ` or on the algebra `S` that holds their entries. -/
theorem exists_pairedDetProd_eq_sum_unitary (hp : card p < card n) {r : p → n}
    (hr : r.Injective) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    ∃ c : (Φ → USign (1 : n → ℤˣ)) →₀ ℂ,
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : Φ → n → p → S),
        pairedDetProd Y η =
          c.sum fun (u : Φ → USign (1 : n → ℤˣ)) (z : ℂ) ↦ z • pairedDetProd Y
            fun (τ : Φ) (_ : ι τ) ↦ (1 : Matrix n n ℂ).submatrix r id * (u τ).val.valᵀ := by
  -- Prove the identity for matrices of variables, in the irreducible module `nablaFamily`; then put
  -- `Y` in for the variables.
  let P (ξ : (τ : Φ) → ι τ → Matrix p n ℂ) : MatrixPoly (Σ _ : Φ, n) ℂ :=
    pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) ξ
  let η₀ (τ : Φ) (_ : ι τ) : Matrix p n ℂ := (1 : Matrix n n ℂ).submatrix r id
  -- Substituting `Y τ` for the first `card p` columns of variables gives `P ξ ↦ pairedDetProd Y ξ`.
  have h_eval {S : Type} [CommRing S] [Algebra ℂ S] (Y : Φ → n → p → S) :
      ∃ φ : MatrixPoly (Σ _ : Φ, n) ℂ →ₐ[ℂ] S,
        ∀ ξ : (τ : Φ) → ι τ → Matrix p n ℂ, φ (P ξ) = pairedDetProd Y ξ := by
    let value : (Σ _ : Φ, n) × ℕ → S := fun (⟨τ, i⟩, t) ↦
      if ht : t < card p then Y τ i ((equivFin p).symm ⟨t, ht⟩) else 0
    exact ⟨aeval value, fun ξ ↦ by simp [P, value, map_pairedDetProd]⟩
  -- `P η₀` is not zero: its value at `η₀ᵀ` is `1`.
  have h_ne : P η₀ ≠ 0 := by
    obtain ⟨φ, hφ⟩ := h_eval fun (_ : Φ) (i : n) (k : p) ↦ (1 : Matrix n n ℂ) i (r k)
    have h_frame : (1 : Matrix n n ℂ).submatrix r id *
        (of fun (i : n) (k : p) ↦ (1 : Matrix n n ℂ) i (r k)) = 1 := by
      ext
      simp [Matrix.mul_apply, Matrix.one_apply, hr.eq_iff]
    have h_one : φ (P η₀) = 1 := by simp [hφ, pairedDetProd, η₀, h_frame]
    exact ne_zero_of_map (f := φ) (by simp [h_one])
  have h_subst (u : Φ → USign (1 : n → ℤˣ)) :
      rowSubst (fun τ ↦ (u τ).val.valᵀ) (P η₀) = P fun τ k ↦ η₀ τ k * (u τ).val.valᵀ :=
    rowSubst_pairedDetProd_X _ η₀
  have h_span : P η ∈ span ℂ (Set.range fun u : Φ → USign (1 : n → ℤˣ) ↦
      rowSubst (fun τ ↦ (u τ).val.valᵀ) (P η₀)) :=
    mem_span_rowSubst_unitary (pairedDetProd_mem_nablaFamily hp η₀) h_ne
      (pairedDetProd_mem_nablaFamily hp η)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h_span
  refine ⟨c, fun S _ _ Y ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := h_eval Y
  simp only [← hφ, ← hc, map_finsuppSum, map_smul, h_subst, η₀]

end New

end Polarisation

/-!
## Averaging polynomials in square matrices

A tuple `u` of unitary matrices carries a polynomial `q (z)` to `q (uᵀ z)`.
-/

section Averaging

open Matrix MvPolynomial MeasureTheory New.GL New.Rows

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n] [DecidableEq n]

/-- The mean over U(n)^Φ (here `Φ → USign 1`), with a continuous weight `w`, of the translates
`q (uᵀ z)` of a polynomial `q` in square matrices `z τ` is a polynomial: there is one whose value
under each linear form `M` is the integral of `w u * M (q (uᵀ z))` for the Haar probability measure
`volume`. -/
lemma exists_forall_map_eq_integral_translate (q : MvPolynomial (Φ × n × n) ℂ)
    {w : (Φ → USign (1 : n → ℤˣ)) → ℂ} (hw : Continuous w) :
    ∃ mean : MvPolynomial (Φ × n × n) ℂ, ∀ M : MvPolynomial (Φ × n × n) ℂ →ₗ[ℂ] ℂ,
      M mean = ∫ u : Φ → USign (1 : n → ℤˣ), w u *
        M (aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) := by
  -- The coefficients of `q (uᵀ z)` are the values at `u` of the finitely many coefficients of the
  -- generic translate `Q`; integrate each of them.
  let Q : MvPolynomial (Φ × n × n) (MvPolynomial (Φ × n × n) ℂ) :=
    aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, X (R := ℂ) (τ, i, j) • X (τ, i, k)) q
  let φ (u : Φ → USign (1 : n → ℤˣ)) : MvPolynomial (Φ × n × n) ℂ →ₐ[ℂ] ℂ :=
    aeval fun ((τ, i, j) : Φ × n × n) ↦ (u τ).val.val i j
  have h_expand (u : Φ → USign (1 : n → ℤˣ)) :
      aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (R := ℂ) (τ, i, k)) q =
        ∑ d ∈ Q.support, φ u (Q.coeff d) • monomial d 1 :=
    calc _ = mapAlgHom (φ u) Q := by simp [Q, φ, comp_aeval_apply, smul_eq_C_mul]
      _ = ∑ d ∈ Q.support, φ u (Q.coeff d) • monomial d 1 := by
        conv_lhs => rw [Q.as_sum, map_sum]
        simp [smul_monomial]
  refine ⟨∑ d ∈ Q.support, (∫ u, w u * φ u (Q.coeff d)) • monomial d 1, fun M ↦ ?_⟩
  have h_cont (d : Φ × n × n →₀ ℕ) :
      Continuous fun u ↦ w u * φ u (Q.coeff d) * M (monomial d 1) := by
    simp only [φ, aeval_def, eval₂_eq']
    fun_prop
  simp only [h_expand, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← mul_assoc,
    ← integral_mul_const]
  exact (integral_finsetSum Q.support fun d _ ↦
    (h_cont d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm

/-- A polynomial `f` in square matrices whose value at `xᵀ` is `a * ∏ τ, det (x τ) ^ c τ` for all
`x` in U(n)^Φ = `Φ → USign 1` is `a * ∏ τ, det (z τ) ^ c τ`, where `det (z τ)` is
`variableMinor τ id id`. -/
lemma eq_smul_det_pow_of_unitary (c : Φ → ℕ) {f : MvPolynomial (Φ × n × n) ℂ} {a : ℂ}
    (hf : ∀ x : Φ → USign (1 : n → ℤˣ),
      f.eval (fun ((τ, i, j) : Φ × n × n) ↦ (x τ).val.val j i) =
        a * ∏ τ : Φ, (x τ).val.val.det ^ c τ) :
    f = a • ∏ τ : Φ, variableMinor τ id id ^ c τ := by
  -- The unitary group is Zariski dense. The value `evalMatrix x P` of `P` at `x` is the difference
  -- of the two sides at `xᵀ`.
  let P : MvPolynomial ((_ : Φ) × n × n) ℂ :=
    rename (fun ((τ, i, j) : Φ × n × n) ↦ ⟨τ, j, i⟩) (f - a • ∏ τ : Φ, variableMinor τ id id ^ c τ)
  have h_unitary (g : Φ → Matrix n n ℂ) (hg : ∀ τ : Φ, (g τ)ᴴ * g τ = 1) : evalMatrix g P = 0 := by
    have h_det (τ : Φ) :
        (variableMinor τ id id).eval (fun ((σ, i, j) : Φ × n × n) ↦ g σ j i) = (g τ).det := by
      simp [variableMinor, RingHom.map_det, ← det_transpose (g τ), transpose, Matrix.map]
    have h_value : f.eval (fun ((σ, i, j) : Φ × n × n) ↦ g σ j i) =
        a * ∏ τ : Φ, (g τ).det ^ c τ := by
      simpa using hf fun τ ↦ U.of (by simp) (g τ) (by simp [hg])
    simp [P, eval_rename, Function.comp_def, h_det, h_value]
  -- A polynomial that vanishes at all tuples of unitary matrices is zero.
  refine MvPolynomial.funext fun z ↦ sub_eq_zero.1 ?_
  simpa [P, eval_rename, Function.comp_def] using
    zariski_dense_unitary (fun τ : Φ ↦ of fun i j : n ↦ z (τ, j, i)) P h_unitary

/-- Averaging over U(n)^Φ = `Φ → USign 1`. Let `q` be a polynomial in square matrices `z τ`. There
is a number `a` such that every linear form `M` with `M (q (uᵀ z)) = t * ∏ τ, det (u τ) ^ c τ` for
all unitary `u` has `t = a * M (∏ τ, det (z τ) ^ c τ)`. Here `t = M q`, by `u = 1`, and `det (z τ)`
is `variableMinor τ id id`. -/
lemma exists_forall_eq_mul_map_det_pow (c : Φ → ℕ) (q : MvPolynomial (Φ × n × n) ℂ) :
    ∃ a : ℂ, ∀ (M : MvPolynomial (Φ × n × n) ℂ →ₗ[ℂ] ℂ) (t : ℂ),
      (∀ u : Φ → USign (1 : n → ℤˣ),
        M (aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) =
          t * ∏ τ : Φ, (u τ).val.val.det ^ c τ) →
      t = a * M (∏ τ : Φ, variableMinor τ id id ^ c τ) := by
  -- The mean of `χ u⁻¹ • q (uᵀ z)` over the group, with `χ u = ∏ τ, det (u τ) ^ c τ`, has value `t`
  -- under `M`. Its value at a unitary `xᵀ` is `a * χ x`, so it is `a` times the product of
  -- determinants.
  let χ (u : Φ → USign (1 : n → ℤˣ)) : ℂ := ∏ τ : Φ, (u τ).val.val.det ^ c τ
  have hχ_mul (u v : Φ → USign (1 : n → ℤˣ)) : χ (u * v) = χ u * χ v := by
    simp [χ, mul_pow, Finset.prod_mul_distrib]
  have hχ_inv (u : Φ → USign (1 : n → ℤˣ)) : χ u⁻¹ * χ u = 1 := by
    simpa [χ] using (hχ_mul u⁻¹ u).symm
  obtain ⟨mean, h_mean⟩ :=
    exists_forall_map_eq_integral_translate q (w := fun u ↦ χ u⁻¹) (by fun_prop)
  let value (x : Φ → USign (1 : n → ℤˣ)) : MvPolynomial (Φ × n × n) ℂ →ₐ[ℂ] ℂ :=
    aeval fun ((τ, i, j) : Φ × n × n) ↦ (x τ).val.val j i
  let a : ℂ := ∫ u, χ u⁻¹ * value u q
  -- At the point `xᵀ` with `x` unitary use `uᵀ xᵀ = (x * u)ᵀ` and substitute `x * u` for `u`.
  have h_point (x u : Φ → USign (1 : n → ℤˣ)) : value x (aeval
      (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) =
      value (x * u) q := by
    simp [value, aeval_bind₁, Matrix.mul_apply, mul_comm]
  have h_value (x : Φ → USign (1 : n → ℤˣ)) : value x mean = a * χ x :=
    calc value x mean = ∫ u, χ u⁻¹ * value (x * u) q := by
          simpa only [AlgHom.toLinearMap_apply, h_point] using h_mean (value x).toLinearMap
      _ = ∫ u, χ (x * u)⁻¹ * value (x * u) q * χ x := by
        congr with u
        simp only [_root_.mul_inv_rev, hχ_mul]
        linear_combination -(χ u⁻¹ * value (x * u) q) * hχ_inv x
      _ = a * χ x := by
        rw [integral_mul_const, integral_mul_left_eq_self fun u ↦ χ u⁻¹ * value u q]
  refine ⟨a, fun M t hM ↦ ?_⟩
  calc t = ∫ u, χ u⁻¹ * (t * χ u) := by simp [mul_left_comm _ t, hχ_inv]
    _ = M mean := by simp only [h_mean, hM, χ]
    _ = a * M (∏ τ : Φ, variableMinor τ id id ^ c τ) := by
      simp [eq_smul_det_pow_of_unitary c h_value]

end New

end Averaging

end

end GrhPort8

-- Lib.SiegelWeil.Formula.StrongApproximation
section GrhPort9

/-!
# Strong approximation and constancy of automorphic functions in equal rank

This file proves that an automorphic function on a unitary group with a hyperbolic plane is constant
under level and torus hypotheses. This is the step that makes the period of a theta lift between
spaces of equal rank a constant. Strong approximation gives invariance under two opposite unipotent
radicals, Witt's theorem reaches the rational points of the Levi factor, and weak approximation
with the Iwasawa decomposition gives all points. `New.Exchange.IsAutFunction W D` says that `D` is
continuous on the adelic unitary group of `W` and left invariant under rational points, and
`H : W.Splitting W₀ Unit` splits off a hyperbolic plane.

## Main definitions and results

* `New.Exchange.IsAutFunction.apply_eq_apply_one`: an automorphic function on a unitary group with a
  hyperbolic plane is constant if it is right invariant under `Gf.supportedOn n S` for a nonempty
  set `S` of finite places, has level `stdLevel` away from `S`, and satisfies a hypothesis on the
  torus of the plane.
* `New.Exchange.exists_torus_mul_rational_fixes`: if `D` is left invariant under the radical
  elements of every splitting of a hyperbolic plane off `W` with complement `W₀`, then for each set
  `R` of finite places and each rational point `γ` of `W₀` it is left invariant under the components
  on `R ∪ R̄` (`closurePart R`) of a Levi element with `W₀`-block `γ`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Splitting.levi`: The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element
  with k ↦ km, ι ↦ ιg₀, l ↦ l m*⁻¹.
* `New.Space.Splitting.radicalElement`: `P.radicalElement 0 b`, written `n(b)`, is the unipotent
  element with k ↦ k and l ↦ l − k(½ȷ⁻¹(b + b*)), where ȷ is the purely imaginary element of
  `WeilData E`.

## Relation to the literature

A weak substitute for strong approximation for special unitary groups. Only the constancy of a
continuous function `D` on the adelic points of the full unitary group is proved, under three
hypotheses. First, `D` is left invariant under the rational points. Second, for a nonempty set `S`
of finite places, `D` is right invariant under the points supported on `S` and the complex
conjugates of its places, and under the integral finite adelic points that are trivial on `S`.
Third, for a splitting of a hyperbolic plane: if `D` is left invariant under the unipotent radical
of the parabolic subgroup fixing the isotropic line, then the values of `D` on the Levi subgroup
`GL₁ × G(W₀)`, with `W₀` the complement of the plane, do not depend on the `GL₁` component.

Source: M. Kneser, Starke Approximation in algebraischen Gruppen I, J. reine angew. Math. 218
(1965); G. Shimura, Arithmetic of unitary groups, Ann. of Math. 79 (1964); survey A. Rapinchuk, MSRI
Publ. 61 (2013).
-/

section EqualRankConstant

open New Matrix WeilData Space Splitting G Gf MulAction Set

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {s₀ : m → ℤˣ} {W : Space E n s} {W₀ : Space E m s₀}
  (H : W.Splitting W₀ Unit)

/-- Let `D` be left invariant under the radical elements `H'.radicalElement c z` of every splitting
`H'` of a hyperbolic plane off `W` with complement `W₀`, and let `R` be a set of finite places. For
each quasi-reflection `ρ` of `W₀`, given by a vector `v` and a unit `σ` with `σ + σ̄ = ⟨v, v⟩`,
there is a torus element `a` such that `D` is left invariant under the components on `R ∪ R̄`
(`closurePart R`) of the Levi element `H.levi (a, ρ)`. -/
lemma New.Exchange.exists_torus_mul_quasiReflection_fixes {D : G E s → ℂ}
    (h_rad : ∀ (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s), D (H'.radicalElement c z * g) = D g)
    (R : Set (FinPlace E)) (hJ : IsUnit W₀.J) (v : m → E) (σ : Eˣ)
    (hσ : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
    ∃ a : GL Unit (𝔸 E), ∀ g : G E s,
      D (closurePart R (H.levi (a, W₀.ratEmbed (quasiReflection W₀.conjTranspose_J hJ v σ hσ))) * g)
        = D g := by
  -- A product of three radical points has such a Levi component.
  let ρ : U W₀.J := quasiReflection W₀.conjTranspose_J hJ v σ hσ
  let c : Matrix m Unit (𝔸 E) := W₀.x⁻¹.1 * (replicateCol Unit v).map toAdele
  have hc : cᴴ * (stdForm E s₀ * c) = toAdele (σ + star ↑σ : E) • 1 := by
    ext1
    simp [hσ, ← stdForm_vecAtPoint]; rfl
  -- `M x` lies in the opposite radical; `j` is the purely imaginary element of `WeilData E`.
  let M (x : E) : G E s := H.symm.radicalElement (toAdele x • c)
    (toAdele (-j * x * (j * σ + 1)) • 1)
  let u : G E s := M σ⁻¹ * H.radicalElement 0 1 * M j
  -- The product `u` keeps the isotropic line, acting on it by `-j * σ`.
  have h_line : H.ActsOnFrame u (toAdele (-j * σ : E) • 1) := by
    simp [u, M, radicalElement, hc, Matrix.mul_assoc, smul_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    -- Compare coefficients; each is the image of an identity in `E`. The context is cleared
    -- because the local facts slow the automation down.
    clear * -
    match_scalars
    all_goals
      simp only [← map_mul, ← map_add, ← map_neg, ← map_sub, ← map_one toAdele]
      grind [σ.ne_zero, star_eq_zero]
  -- So it is a point of the radical of `H` times `H.levi (t, x)`, with `x` its `W₀`-block.
  obtain ⟨c', z', t, x, h_eq, -, hx⟩ := H.exists_eq_radicalElement_mul_levi h_line
  have h_reflection : (W₀.ratEmbed ρ).adeleMatrix = 1 - toAdele (σ : E)⁻¹ •
    (c * (cᴴ * stdForm E s₀)) := by
    simp [c, ρ, quasiReflection, Matrix.map_sub, map_smul', vecMulVec_eq Unit, W₀.map_J,
      replicateRow_vecMul, adeleMatrix_ratEmbed, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  -- That block is the quasi-reflection.
  have h_block : H.iCoord * (u.adeleMatrix * H.iAdelic) = (W₀.ratEmbed ρ).adeleMatrix := by
    simp [h_reflection, u, M, radicalElement, hc, Matrix.mul_assoc, smul_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    match_scalars <;> grind
  obtain rfl : x = W₀.ratEmbed ρ := ext_adeleMatrix (hx.trans h_block)
  refine ⟨t, fun g ↦ ?_⟩
  -- Cut `h_eq` to `R`: cut points of the radicals are points of the radicals, which fix `D`.
  have h_fix : D (closurePart R u * g) = D g := by
    simp [u, M, closurePart_radicalElement, h_rad, mul_assoc]
  simpa [h_eq, closurePart_radicalElement, h_rad, ρ, mul_assoc] using h_fix

/-- Let `D` be left invariant under the radical elements of every splitting of a hyperbolic plane
off `W` with complement `W₀`. Then for each set `R` of finite places and each rational point `γ` of
`W₀` it is left invariant under the components on `R ∪ R̄` (`closurePart R`) of a Levi element with
`W₀`-block `γ`. -/
lemma New.Exchange.exists_torus_mul_rational_fixes {D : G E s → ℂ}
    (h_rad : ∀ (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s), D (H'.radicalElement c z * g) = D g)
    (R : Set (FinPlace E)) (γ : U W₀.J) :
    ∃ a : GL Unit (𝔸 E), ∀ g : G E s, D (closurePart R (H.levi (a, W₀.ratEmbed γ)) * g) = D g := by
  -- `Γ` is the group of all rational points of `W₀` with this property: those that lift to an
  -- element of the Levi group whose components on `R ∪ R̄` stabilise `D` under left translation.
  let fixing : Subgroup (GL Unit (𝔸 E) × G E s₀) :=
    ((stabilizer _ᵈᵐᵃ D).unop.comap (closurePart R)).comap H.levi
  let Γ : Subgroup (U W₀.J) := (fixing.map (MonoidHom.snd ..)).comap W₀.ratEmbed
  have mem_Γ (δ : U W₀.J) : δ ∈ Γ ↔ ∃ a : GL Unit (𝔸 E), ∀ g : G E s,
      D (closurePart R (H.levi (a, W₀.ratEmbed δ)) * g) = D g := by
    -- By definition, lying in the stabiliser means fixing `D` as a function.
    constructor
    · rintro ⟨⟨a, x⟩, ha, rfl : x = _⟩
      exact ⟨a, congr_fun ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(a, _), funext ha, rfl⟩
  -- It contains all quasi-reflections.
  have hΓ (v : m → E) (σ : Eˣ) (hσ : σ + star (σ : E) = star v ⬝ᵥ W₀.J *ᵥ v) :
      quasiReflection W₀.conjTranspose_J (by simp) v σ hσ ∈ Γ :=
    (mem_Γ _).2 (exists_torus_mul_quasiReflection_fixes H h_rad R _ v σ hσ)
  -- Witt's theorem for the frames `1` and `γ` gives `γ' ∈ Γ` with `γ' * 1 = γ`.
  obtain ⟨γ', hγ'Γ, hγ⟩ :=
    witt_of_quasiReflection_mem exists_isUnit_sub_star W₀.conjTranspose_J (by simp)
      (X := (1 : Matrix m m E)) (Y := γ.val.val) ⟨1, one_mul 1⟩ ⟨γ.val.inv, γ.val.inv_val⟩
      (by simp [mem_U.1]) Γ hΓ
  obtain rfl : γ = γ' := Subtype.ext (Units.ext (by simp [← hγ]))
  exact (mem_Γ γ).1 hγ'Γ

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `H` split a hyperbolic plane off `W` with complement `W₀`, and let `D` be continuous on the
adelic unitary group of `W` and left invariant under rational points (`IsAutFunction`). Let `S` be a
nonempty set of finite places, and let `D` be right invariant (`HasLevel`) under the points
supported on `S ∪ S̄` (`Gf.supportedOn n S`) and under the integral points (`stdLevel E n`) that are
trivial on `S` (`Gf.trivialOn n S`). If invariance under the radical of `H` makes `D` on the Levi
group independent of the torus, then `D` is constant.

A weak substitute for strong approximation for special unitary groups (Kneser, Platonov): only the
constancy of `D` is concluded, for isotropic `W` and under the hypothesis on the torus. The
approximation inputs of the proof are additive strong approximation in unipotent radicals and weak
approximation in unitary groups. -/
lemma New.Exchange.IsAutFunction.apply_eq_apply_one {S : Set (FinPlace E)}
    {D : G E s → ℂ} (hD : IsAutFunction W D) (hS : S.Nonempty)
    (h_on : HasLevel D (Gf.supportedOn n S)) (hK : HasLevel D (stdLevel E n ⊓ Gf.trivialOn n S))
    -- invariance under the radical implies invariance under the torus on the Levi subgroup
    (h_torus : (∀ (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (g : G E s),
        D (H.radicalElement c z * g) = D g) →
      ∃ F : G E s₀ → ℂ, ∀ (t : GL Unit (𝔸 E)) (g : G E s₀), D (H.levi (t, g)) = F g) :
    ∀ g : G E s, D g = D 1 := by
  -- Strong approximation makes `D` left invariant under both radicals. These generate, with the
  -- torus, the rational points of the Levi factor (Witt), also after cutting to a finite set `R` of
  -- places. Weak approximation and the Iwasawa decomposition reduce to such cut Levi elements.
  -- First, `D` takes the same value at points that agree off `S ∪ S̄`.
  have h_agree (a b : G E s) (hab : a.adeleMatrix =
      idemAdele S.conjClosure • a.adeleMatrix + (1 - idemAdele S.conjClosure) • b.adeleMatrix) :
        D a = D b := by
    rw [show a = b * closurePart S (b⁻¹ * a) from ext_adeleMatrix
      (by simpa [-map_mul, ← mul_assoc, ← adeleMatrix_mul b, Matrix.mul_add])]
    exact h_on _ componentOn_mem_supportedOn b
  -- In the radical of any splitting `H'` the parameters `(W₀.x⁻¹ Y + y, A + a)` are dense, with
  -- `Y`, `A` rational and `y`, `a` supported on `S ∪ S̄`; off `S ∪ S̄` such a point is rational.
  have h_rad (H' : W.Splitting W₀ Unit) (c : Matrix m Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E))
      (g : G E s) : D (H'.radicalElement c z * g) = D g := by
    refine ((denseRange_rat_matrix_add (S := S.conjClosure) hS.inl W₀.x).prodMap
        (denseRange_rat_matrix_add (S := S.conjClosure) hS.inl 1)).eq
      (f := fun q ↦ D (H'.radicalElement q.1 q.2 * g)) (fun ⟨⟨Y, y⟩, A, a⟩ ↦ ?_)
      (hD.1.comp (by fun_prop)) continuous_const (c, z)
    refine (h_agree _ _ ?_).trans (hD.2 _ (H'.radicalElement_mem_Gamma Y ⟨A, rfl⟩) g)
    simp [radicalElement, smul_sub, mul_left_comm (idemAdele S.conjClosure), Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc, smul_smul, Matrix.sub_mul]
    module
  obtain ⟨F, hF⟩ := h_torus (h_rad H)
  have h_cut (R : Set (FinPlace E)) (t : GL Unit (𝔸 E)) (x : G E s₀) :
      closurePart R (H.levi (t, x)) =
        H.levi (cutGL (idemAdele_conjClosure_mul_self (S := R)) t, closurePart R x) :=
    ext_adeleMatrix <| by
      simp [Splitting.levi, cutGL, ← H.sum_frame_mul_coord_eq_one, -coe_units_inv, Matrix.mul_assoc,
        Matrix.add_mul, Matrix.mul_add]
      module
  -- Weak approximation in `W₀`: up to points trivial on `R`, the rational points are dense.
  have h_levi (R : Set (FinPlace E)) (hR : R.Finite) (t : GL Unit (𝔸 E)) (x : G E s₀) :
      D (closurePart R (H.levi (t, x))) = D 1 := by
    refine (W₀.weak_approximation hR).induction_on x (isClosed_singleton.preimage (hD.1.comp <| by
      simp [↓continuous_iff, Splitting.levi, Matrix.mul_assoc]; fun_prop))
      fun ⟨⟨_, γ, rfl⟩, k, hk⟩ ↦ ?_
    obtain ⟨a, ha⟩ := exists_torus_mul_rational_fixes H h_rad R γ
    have hk' : componentOn m R k = 1 := eq_of_supportedOn componentOn_mem_supportedOn (one_mem _)
      (by simp +contextual [mem_trivialOn.1 hk])
    -- Both sides of `ha 1` and of the goal are values of `F`, which ignores the torus.
    -- The pre-rule `↓h_cut` applies before `closurePart` is unfolded.
    simpa [hF, ↓h_cut, closurePart, hk', Prod.map] using ha 1
  -- Weak approximation in `W` leaves points `γ * (1, k)`; here `k` is integral on a cofinite `T`.
  refine (W.weak_approximation finite_empty).eq (fun ⟨γ, k, _⟩ ↦ ?_) hD.1
  -- Iwasawa: `(1, k) * κ = H.radicalElement c z * H.levi (t, x)` with `κ` in the maximal compact
  -- group.
  obtain ⟨κ, hκ, t, -, -, c, z, x, h_iw⟩ := H.iwasawa (1, k) (wt := 0)
  obtain ⟨T, hT, hk : ∀ w ∈ T, k.atPlace w ∈ localIntGL ..⟩ :=
    k.eventually_atPlace_mem_localIntGL.exists_mem
  -- This element has the components of `κ` on `Tᶜ.conjClosure` and those of `k⁻¹` elsewhere.
  have h_int : k⁻¹ * componentOn n Tᶜ (k * κ.2) ∈ stdLevel E n := by
    simp +contextual [mem_stdLevel_iff, ite_mem, mem_stdLevel_iff.1 hκ.2, hk]
  -- It is `a * b` with `a` supported on `S ∪ S̄` and `b` integral and trivial on `S`.
  obtain ⟨a, ha, b, hb, hab, h_ab⟩ :=
    exists_supportedOn_mul_trivialOn S (k⁻¹ * componentOn n Tᶜ (k * κ.2))
  calc D (γ.1 * (1, k)) = D (1, k) := hD.2 _ γ.2 _
    _ = D ((1, k) * (1, a) * (1, b)) := by rw [hK b ⟨(h_ab h_int).2, hb⟩, h_on a ha]
    _ = D (closurePart Tᶜ ((1, k) * κ)) := by simp [closurePart, mul_assoc, ← hab, Prod.map]
    _ = D (closurePart Tᶜ (H.levi (t, x))) := by
      rw [h_iw, map_mul, closurePart_radicalElement, h_rad]
    _ = D 1 := h_levi Tᶜ hT t x

end EqualRankConstant

end GrhPort9
