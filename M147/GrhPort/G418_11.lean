module

public import Lib.ClassField.Global.Chebotarev
public import GrhPort.G411_7
public import Lib.PadicComparison.Descent.TestCategory
public import Lib.ClassField.Global.CMSplittingCharacters
public import Lib.ClassField.Global.ExistenceTheorem
public import Lib.General.NumberTheory.FrobeniusOrbits
public import Lib.General.NumberTheory.PadicLimitsValuation
public import Lib.PadicHodge.BlochKato
public import GrhPort.G010_9
public import GrhPort.G351_7
public import Lib.Adelic.Adeles.AdditiveCharacter
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.Analysis.MeanValueAndTaylor
public import Lib.Weil.Fock.WeightedNorms
public import Lib.Adelic.Adeles.LocalFactors

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds
section GrhPort0

/-!
# Reciprocity laws and Stickelberger and Kolyvagin bounds for odd-part cocycles

The file studies cocycles on `Gal(Ω/ℚ)`, with `Ω` an algebraic closure of ℚ. Here
`New.cyclotomicPowDirichlet l e ψ` is `cyc^e ψ` with `cyc` the `l`-adic cyclotomic character. The
module `New.OddPart.component l e ψ ν` consists of the cocycles for `(cyc^e ψ)⁻¹` with values in
`O / l^ν`, where `O` (`PadicIntegerRing O l`) is the integer ring of a finite extension of ℚ_l, that
satisfy three conditions. They are unramified off `l` over ℚ(μ_N), split at `l` over ℚ(μ_{N l^∞})
and zero at `New.cmConj`, a complex conjugation. Reciprocity laws at primes `q ≡ 1` relate the value
of one cocycle at a Frobenius element to the ramification of another. Using these laws and
Chebotarev's theorem, the file bounds these components in two ways. One bound is an annihilation
result analogous to Stickelberger's theorem. The other uses Kolyvagin's descent with the Euler
system of Gauss sums.

## Main definitions and results

* `New.OddPart.artin_reciprocity_of_mem_component`: Artin reciprocity over ℚ(μ_{N m}), where the
  prime q ≡ 1 splits completely, pairs a cocycle `x` with a number `y`; only the places above q
  contribute.
* `New.OddPart.reciprocity_mod_ell`: the same law modulo `l` for a cocycle κ for cyc^(e+1) ψ; if
  `2 (a ^ e - 1) x φ ≠ 0`, then κ vanishes on the inertia group of `B`.
* `New.OddPart.nsmul_component_eq_zero`: if `X` has the Stickelberger property
  (`New.OddPart.IsStickelbergerBound N e X`), `cyc^e ψ` is odd and `e ≠ 0`, then `4 X²` kills
  `New.OddPart.component l e ψ ν` (an analogue of Stickelberger's theorem).
* `New.OddPart.exists_detecting_points_component`: for large `l`, a cocycle in
  `New.OddPart.component l e ψ ν` is determined by its values at `v_l(X) + 1` elements (Kolyvagin's
  descent with the Euler system of Gauss sums).

Notions from other files:
* `New.cyclotomicPowDirichlet l e ψ`: the character `cyc^e ψ` of `Gal(Ω/ℚ)` with values in `Oˣ`; the
  Dirichlet character `ψ` is read through the action on the `N`-th roots of unity.
* `New.OddPart.vanishingCocycles χ M s`: the `O`-module of locally constant maps `x : Gal(Ω/ℚ) → M`
  with `x (g h) = x g + χ(g) x h` (cocycles for `χ`) that vanish on `s`.
* `New.IsFrob A q σ`: `σ` stabilises the place `A` and `σ • x ≡ x ^ q` modulo its maximal ideal for
  all `x ∈ A`.
* `New.ordRat K A`: the order `Ωˣ → ℚ` at the place `A`, normalised to be `1` on uniformisers of
  `K`. `New.cyclotomicCharMod Ω n` gives the action on the `n`-th roots of unity, in `(ℤ/n)ˣ`.

## Relation to the literature

Known result: Stickelberger annihilation and the Kolyvagin–Rubin bound for odd twisted components.
Here the value is taken at a negative integer instead of at zero, and for an integer X whose
multiples (a^(e+1) − 1) X, for a ≡ 1 mod N, are congruent modulo each m prime to a to 2w times the
Stickelberger sum at level N m, and which for each prime ℓ is divisible by (a^e − 1)(a^(e+1) − 1)
for some such a prime to ℓ, 4X² kills the odd component at every prime. For large primes ℓ, at most
v_ℓ(X)+1 Galois elements detect its classes. Source: J. Coates, W. Sinnott, An analogue of
Stickelberger's theorem for the higher K-groups, Invent. Math. 24 (1974); K. Rubin, Euler Systems,
2000, III.4, Thm 4.6.
-/

namespace New.OddPart

/-!
## Reciprocity laws for Galois cocycles and finiteness

Places are valuation subrings of `Ω`, and the group Ω^× is written additively. `New.cycloGalGroup N`
is the Galois group over ℚ(μ_N). The cocycles in `New.OddPart.component l e ψ ν` vanish at
`New.cmConj`. Over ℚ(μ_N) they also vanish on inertia at places prime to `l` and on
`New.Selmer.shaLocalSet` above `l`.
-/

section ReciprocityLaw

open DiscreteUnits Finset Subgroup QZ MonoidHom NeZero Fact Pointwise Submodule IsLocalRing
  IsPlaceOver

variable {O M : Type} [CommRing O]
  {N l m e q ν : ℕ} [NeZero N] [NeZero m] [Fact l.Prime] [Fact q.Prime] [PadicIntegerRing O l]
  {ψ : DirichletCharacter O N} {g τ φ : Gal(Ω/ℚ)}
  {B : ClosurePlace} [AddCommGroup M] [Module O M]
  {χ : Gal(Ω/ℚ) →* Oˣ} {s : Set Gal(Ω/ℚ)} {z : Gal(Ω/ℚ) → M} (hz : z ∈ vanishingCocycles χ M s)

/-- A map `z` in `vanishingCocycles χ M s` satisfies the cocycle rule
`z (g h) = z g + χ(g) z h`. -/
private lemma apply_mul_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s)
    (g h : Gal(Ω/ℚ)) : z (g * h) = z g + (χ g).val • z h :=
  hz.2.1 g h

/-- A map `z` in `vanishingCocycles χ M s` is locally constant. -/
private lemma isLocallyConstant_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s) :
    IsLocallyConstant z :=
  hz.1

/-- A map `z` in `vanishingCocycles χ M s` vanishes on `s`. -/
private lemma apply_eq_zero_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s)
    {g : Gal(Ω/ℚ)} (hg : g ∈ s) : z g = 0 :=
  hz.2.2 g hg

/-- A Frobenius element `σ` at the place `A` lies in the decomposition group of `A`. -/
private lemma mem_decompGroup_of_isFrob {A : ClosurePlace} {q : ℕ} {σ : Gal(Ω/ℚ)}
    (hσ : IsFrob A q σ) : σ ∈ decompGroup Gal(Ω/ℚ) A :=
  hσ.1

/-- The inertia group of the place `A` lies in its decomposition group. -/
private lemma mem_decompGroup_of_mem_inertiaGroup {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) : i ∈ decompGroup Gal(Ω/ℚ) A :=
  hi.1

/-- Let `g` fix the `N m`-th roots of unity (`g ∈ cycloGalGroup (N * m)`) and let `m • y = 0`.
Then `cyc^e ψ (g)` and its inverse fix `y`. -/
lemma cyclotomicPowDirichlet_smul_eq_self (hg : g ∈ cycloGalGroup (N * m)) {y : M}
    (hy : m • y = 0) :
    (cyclotomicPowDirichlet l e ψ g).val • y = y ∧
      (cyclotomicPowDirichlet l e ψ g)⁻¹.val • y = y := by
  have h_fix {σ : Gal(Ω/ℚ)} (hσ : σ ∈ cycloGalGroup (N * m)) :
      (cyclotomicPowDirichlet l e ψ σ).val • y = y := by
    simpa using cyclotomicPowDirichlet_smul (a := 1) (by simp [mem_ker.1 hσ]) hy
  exact ⟨h_fix hg, by simpa using h_fix (inv_mem hg)⟩

/-- The open subgroup `{g | z g = 0}` of zeros of a map `z` in `vanishingCocycles χ M s` (given by
`hz`): it is a subgroup by the cocycle rule, and open since `z` is locally constant. -/
noncomputable def openCocycleKer : OpenSubgroup Gal(Ω/ℚ) :=
  OpenSubgroup.mk (cocycleKer χ hz.2.1) (hz.1 {0})

/-- Let `z` be in `vanishingCocycles χ M s`, with `z γ = 0` and `(χ γ - 1) • z ≠ 0`. Then `z` does
not vanish on the Galois group over ℚ(μ_f), for any `f ≠ 0`. -/
lemma not_cycloGalGroup_le_openCocycleKer (γ : Gal(Ω/ℚ)) (hγ : z γ = 0)
    (h_ne : ((χ γ).val - 1) • z ≠ 0) (f : ℕ) [NeZero f] :
    ¬cycloGalGroup f ≤ openCocycleKer hz := by
  -- If `z` vanishes on `cycloGalGroup f`, it kills all commutators, so Sah's lemma gives
  -- `(χ γ - 1) • z g = (χ g - 1) • z γ`; and `z γ = 0`.
  refine fun h_le ↦ h_ne (funext fun g ↦ ?_)
  have h_comm_mem : (γ * g)⁻¹ * (g * γ) ∈ cycloGalGroup f := by simp [mul_right_comm]
  simpa [hγ] using sah (apply_mul_of_mem_vanishingCocycles hz) γ g (h_le h_comm_mem)

omit [PadicIntegerRing O l] in
/-- Let `M` be finite, let ℚ(μ_{N l^n}) trivialise the action through `χ`, and let `s` contain
the inertia over ℚ(μ_N) at all non-trivial places prime to `l`. Then there are finitely many
locally constant cocycles for `χ` that vanish on `s`. -/
lemma finite_vanishingCocycles [Finite M] {n : ℕ}
    (h_triv : ∀ g : cycloGalGroup (N * l ^ n), ∀ {y : M}, (χ g).val • y = y)
    (hs : ↑(cycloGalGroup N) ∩ inertiaAbove (placesDividing ℚ l)ᶜ ⊆ s) :
    Finite (vanishingCocycles χ M s) := by
  -- These cocycles are continuous for the discrete topology and unramified outside `N l`, and
  -- there are finitely many such (`selmerZ1.finite_unramified_cocycles`).
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := discreteTopology_bot M
  let : MulAction Gal(Ω/ℚ) M := .compHom M χ
  have cont : ContinuousSMul Gal(Ω/ℚ) M :=
    continuousSMul_iff_stabilizer_isOpen.2 fun y ↦ isOpen_mono (fun g hg ↦ h_triv ⟨g, hg⟩) out
  refine (selmerZ1.finite_unramified_cocycles (.of (charRep M χ) cont.1)
    ((finite_natCast_mem N).union (placesDividing ℚ l).toFinite)).subset
    fun z ⟨z_lc, z_cocycle, z_zero⟩ ↦
      ⟨⟨z_lc.continuous, z_cocycle⟩, Submodule.mem_pi.2 fun g hg ↦ z_zero g ?_⟩
  -- Inertia at a place prime to `N l` fixes the `N`-th roots of unity, so `g ∈ s`.
  show g ∈ s
  simp_all [inertiaAbove, Set.subset_def]
  grind [valuation_natCast_eq_one_iff, cyclotomicCharMod_eq_one_of_mem_inertiaGroup]

/-- Let `B` be a place of `Ω` above `l`, and let `a ≡ 1 mod N` be prime to `l`. Then some element
`i` of the inertia group of `B` has `cyc^e ψ (i) = a ^ e`. -/
lemma exists_inertia_cyclotomicPowDirichlet_eq {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation (l : Ω) < 1) (e : ℕ) :
    ∃ i ∈ inertiaGroup Gal(Ω/ℚ) B, (cyclotomicPowDirichlet l e ψ i).val = a ^ e := by
  -- Take `i` in inertia with `l`-adic cyclotomic character `a`.
  obtain ⟨i, hi, cyc_i⟩ := exists_inertia_cyclotomicChar_eq hB ha
  -- It fixes the roots of unity of order the `l`-part of `N`, since `a ≡ 1` modulo that number.
  have fix_l_part : i ∈ cycloGalGroup (ordProj[l] N) := Units.ext <| by
    simp [cyclotomicCharMod_prime_pow_eq, cyc_i,
      (ZMod.natCast_eq_natCast_iff a 1 _).2 (ha_one.of_dvd (N.ordProj_dvd l))]
  -- By rigidity it fixes all `N`-th roots of unity, so `ψ` contributes nothing.
  have hB_compl : B.valuation (ordCompl[l] N : ℕ) = 1 :=
    (N.coprime_ordCompl out (NeZero.ne N)).valuation_eq_one hB
  have fix_N : i ∈ cycloGalGroup N :=
    mem_cycloGalGroup_of_mem_inertiaGroup hi hB_compl (N.ordProj_mul_ordCompl_eq_self l) fix_l_part
  exact ⟨i, hi, by simp [cyclotomicPowDirichlet, cyc_i, mem_ker.1 fix_N]⟩

/-- A cocycle `x ∈ component l e ψ ν` vanishes at every `g` that fixes the `N m`-th roots of unity
and lies in the inertia group of a place `A` of `Ω` prime to `l`, above the place `t` of `ℚ`. -/
private lemma apply_eq_zero_of_mem_inertiaGroup_of_valuation_eq_one
    {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)} (hx : x ∈ component l e ψ ν) {A : ClosurePlace}
    {t : FinPlace ℚ} (hA : IsPlaceOver A t) (hA_l : A.valuation l = 1) {g : Gal(Ω/ℚ)}
    (hg : g ∈ cycloGalGroup (N * m)) (hg_inertia : g ∈ inertiaGroup Gal(Ω/ℚ) A) : x g = 0 := by
  have hg_N : g ∈ cycloGalGroup N := cyclotomicCharMod_eq_one_of_dvd ⟨_, rfl⟩ hg
  have hg_off : g ∈ inertiaAbove (placesDividing ℚ l)ᶜ :=
    ⟨t, hA.valuation_natCast_eq_one_iff.1 hA_l, A, hA, hg_inertia⟩
  exact apply_eq_zero_of_mem_vanishingCocycles hx (.inr ⟨hg_N, .inl hg_off⟩)

/-- Let `x ∈ component l e ψ ν` be killed by `m`, let `A` be a place of `Ω` above `l`, and let
`a ≡ 1 mod N` be prime to `l`. Then `(a ^ e - 1) • x g = 0` for every `g` that fixes the `N m`-th
roots of unity and lies in the decomposition group of `A`. -/
private lemma pow_sub_one_smul_apply_eq_zero_of_mem_decompGroup {a : ℕ} (ha : l.Coprime a)
    (ha_one : a ≡ 1 [MOD N]) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)} (hx : x ∈ component l e ψ ν)
    (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {A : ClosurePlace} (hA : A.valuation l < 1)
    {g : Gal(Ω/ℚ)} (hg : g ∈ cycloGalGroup (N * m)) (hg_dec : g ∈ decompGroup Gal(Ω/ℚ) A) :
    (a ^ e - 1 : O) • x g = 0 := by
  -- Take `δ` in the inertia group of `A` with `cyc^e ψ (δ) = a ^ e`. The cocycle `x` vanishes on
  -- the commutator of `δ⁻¹` and `g`, so Sah's lemma gives `(Υ δ - 1) • x g = ((Υ g)⁻¹ - 1) • x δ⁻¹`
  -- for `Υ = cyc^e ψ`, and the right side is `0` because `g` acts trivially.
  obtain ⟨δ, hδ_inertia, hδ⟩ := exists_inertia_cyclotomicPowDirichlet_eq (ψ := ψ) ha ha_one hA e
  have hδ_dec : δ ∈ decompGroup Gal(Ω/ℚ) A := mem_decompGroup_of_mem_inertiaGroup hδ_inertia
  have h_comm_mem : (δ⁻¹ * g)⁻¹ * (g * δ⁻¹) ∈
      ↑(cycloGalGroup N) ∩ (inertiaAbove (placesDividing ℚ l)ᶜ ∪ Selmer.shaLocalSet l ℚ 1) :=
    ⟨by simp [mul_comm], .inr ⟨A, by simp_all [mul_comm, mul_mem]⟩⟩
  have h_sah : (((cyclotomicPowDirichlet l e ψ)⁻¹ δ⁻¹).val - 1) • x g =
      (((cyclotomicPowDirichlet l e ψ)⁻¹ g).val - 1) • x δ⁻¹ :=
    sah (apply_mul_of_mem_vanishingCocycles hx) δ⁻¹ g
      (apply_eq_zero_of_mem_vanishingCocycles hx (.inr h_comm_mem))
  simpa [hδ, hx_tors, sub_smul, cyclotomicPowDirichlet_smul_eq_self hg] using h_sah

/-- Let `x ∈ component l e ψ ν` be killed by `m`, let `φ` fix the `N m`-th roots of unity, and let
`σ` act on them by `u ∈ (ℤ/N m)ˣ`. Then `x (σ⁻¹ φ σ) = (u ^ e ψ(u)) • x φ`. -/
private lemma apply_conj_eq_smul_of_cyclotomicCharMod_eq {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {φ σ : Gal(Ω/ℚ)}
    (hφ : φ ∈ cycloGalGroup (N * m)) {u : (ZMod (N * m))ˣ}
    (hσ : cyclotomicCharMod Ω (N * m) σ = u) :
    x (σ⁻¹ * φ * σ⁻¹⁻¹) = (u.val.val ^ e * ψ u.val.val : O) • x φ := by
  -- The cocycle rule gives `x (σ⁻¹ φ σ) = Υ⁻¹ (σ⁻¹) • x φ = Υ σ • x φ` for `Υ = cyc^e ψ`, as `φ`
  -- acts trivially.
  have h_fix : ((cyclotomicPowDirichlet l e ψ)⁻¹ φ).val • x σ⁻¹⁻¹ = x σ⁻¹⁻¹ := by
    simp [cyclotomicPowDirichlet_smul_eq_self hφ (hx_tors _)]
  have h_cyc : (cyclotomicCharMod Ω (N * m) σ).val = (u.val.val : ℕ) := by simp [hσ]
  rw [cocycle_conj_eq_smul (apply_mul_of_mem_vanishingCocycles hx) h_fix]
  simpa using cyclotomicPowDirichlet_smul h_cyc (hx_tors φ)

/-- Let `x ∈ component l e ψ ν` be killed by `m`, and let `σ` fix the `N m`-th roots of unity and
satisfy `σ * σ = 1`. Then `2 • x σ = 0`. -/
private lemma two_smul_apply_eq_zero_of_mul_self_eq_one {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {σ : Gal(Ω/ℚ)}
    (hσ : σ ∈ cycloGalGroup (N * m)) (hσ_sq : σ * σ = 1) :
    (2 : O) • x σ = 0 := by
  -- `σ` acts trivially on `x σ`, so the cocycle rule gives `x (σ * (σ * σ)) = 3 • x σ`, while
  -- `σ * (σ * σ) = σ`.
  have h_val : x (σ * (σ * σ)) = x σ := by rw [hσ_sq, mul_one]
  simpa [apply_mul_of_mem_vanishingCocycles hx, hx_tors, two_smul,
    cyclotomicPowDirichlet_smul_eq_self hσ] using h_val

/-- Let `s u ∈ Gal(Ω/ℚ)` act on the `N m`-th roots of unity by `u ∈ (ℤ/N m)ˣ`, and let the
decomposition group of the place `B` fix them. If `w u` is a place of `ℚ(μ_{N m})` below
`(s u)⁻¹ • B` for each `u`, then the places `w u` are pairwise distinct. -/
private lemma injective_of_forall_isPlaceOver_inv_smul {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    (dec_B : decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup (N * m))
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u)) :
    Function.Injective w := by
  -- If `w u = w t`, some `g` over ℚ(μ_{N m}) carries `(s t)⁻¹ • B` to `(s u)⁻¹ • B`. Then
  -- `s u * g * (s t)⁻¹` fixes `B`, so it fixes the roots of unity, and `u = t`.
  intro u t hut
  obtain ⟨g, hg⟩ : ∃ g : cycloGalGroup (N * m), (g : Gal(Ω/ℚ)) • (s t)⁻¹ • B = (s u)⁻¹ • B :=
    (hw t).exists_smul (cycloGalGroup (N * m)) (by simpa only [hut] using hw u)
  have h_dec : s u * g * (s t)⁻¹ ∈ decompGroup Gal(Ω/ℚ) B :=
    MulAction.mem_stabilizer_iff.2 (by simp [mul_smul, hg])
  simpa [mem_ker.1, mul_inv_eq_one, hs] using dec_B h_dec

/-- Let `v` be a place of `ℚ` such that every place of `Ω` at which `v.q` is not a unit lies over
`v`, and let `B` be such a place. Let `s u ∈ Gal(Ω/ℚ)` act on the `N m`-th roots of unity by `u`,
and let `w u` be a place of `ℚ(μ_{N m})` below `(s u)⁻¹ • B`. Then every place `t` of `ℚ(μ_{N m})`
at which `v.q` is not a unit is one of the `w u`. -/
private lemma mem_range_of_valuation_lt_one {v : FinPlace ℚ}
    (over_v : ∀ A : ClosurePlace, A.valuation (v.q : Ω) < 1 → IsPlaceOver A v)
    (hB : B.valuation (v.q : Ω) < 1) {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u))
    {t : FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (ht : (placeOver t).valuation (v.q : Ω) < 1) :
    t ∈ Set.range w := by
  -- Some `σ` carries a place above `t` to `B`. With `u` the action of `σ` on the roots of unity,
  -- `(s u)⁻¹ * σ` fixes them, so `(s u)⁻¹ • B` also lies above `t`, and `t = w u`.
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/ℚ), σ • placeOver t = B :=
    (over_v _ ht).exists_smul Gal(Ω/ℚ) (over_v B hB)
  let u : (ZMod (N * m))ˣ := cyclotomicCharMod Ω (N * m) σ
  let g : cycloGalGroup (N * m) := ⟨(s u)⁻¹ * σ, (eq_iff _).1 (hs u).symm⟩
  have h_over_g : IsPlaceOver (((s u)⁻¹ * σ : Gal(Ω/ℚ)) • placeOver t) t :=
    t.isPlaceOver_placeOver.smul g
  have h_over : IsPlaceOver ((s u)⁻¹ • B) t := by simpa [← hσ, smul_smul] using h_over_g
  exact ⟨u, (hw u).unique h_over⟩

/-- Artin reciprocity over `K = ℚ(μ_{N m})` at a prime `q ≡ 1 mod N m`, with `φ` a Frobenius at `B`
above `q`. The space `component l e ψ ν` consists of cocycles `Gal(Ω/ℚ) → O/l^ν` for `(cyc^e ψ)⁻¹`
under local conditions, including vanishing at `cmConj` and on inertia over `ℚ(μ_N)` away from `l`.
Let `x` in it be killed by `m`, and let `a ≡ 1 mod N` be prime to `l`. Let `y ∈ Kˣ` be, at each
place prime to `l q`, a unit times the `m`-th power of an element fixed by inertia, unless `x` kills
the decomposition group there. With `s u` acting on `μ_{N m}` by `u`, the orders `k u` of `s u • y`
at `B`, weighted by `u ^ e ψ(u)`, sum to a scalar killing `2 (a ^ e - 1) x φ`. -/
lemma artin_reciprocity_of_mem_component {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hq_one : q ≡ 1 [MOD N * m])
    (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {y : DiscreteUnits Ω}
    (hy : ∀ g : cycloGalGroup (N * m), galUnitsRep g y = y)
    (h_away : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) = 1 → A.valuation q = 1 →
      (∃ r : DiscreteUnits Ω,
        A.valuation (y - m • r).toMul = 1 ∧
        ∀ i ∈ inertiaGroup (cycloGalGroup (N * m)) A, galUnitsRep i r = r) ∨
        ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0)
    {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u) :
    ∃ k : (ZMod (N * m))ˣ → ℤ,
      -- (a) `k u` is the order at `B` of the conjugate of `y` by `s u`
      (∀ u : (ZMod (N * m))ˣ, ordRat ℚ B (galUnitsRep (s u) y) = k u) ∧
      -- (b) the weighted sum of these orders kills `2 (a ^ e - 1) • x φ`
      (∑ u : (ZMod (N * m))ˣ, k u * (u.val.val ^ e * ψ u.val.val)) • (2 * (a ^ e - 1) : O) • x φ =
        0 := by
  -- Over `F = ℚ(μ_{N m})`, with group `G`, the map `g ↦ lam (d • x g)` is a character `χ` for each
  -- `lam` with values in `ℚ/ℤ`. Apply Artin's law `sum_ord_smul_frob_eq_zero` to `χ` and `y`: only
  -- the places above `q`, which lie below the conjugates `(s u)⁻¹ • B`, contribute.
  set d : O := 2 * (a ^ e - 1)
  let G : Subgroup Gal(Ω/ℚ) := cycloGalGroup (N * m)
  let F : IntermediateField ℚ Ω := fixedFieldOf G
  -- `v` is the place of `ℚ` at `q`; from here on `q` is `v.q`.
  obtain ⟨v, ⟨rfl, -⟩, -, over_v⟩ := exists_rat_place_of_prime (p := q) (Fact.out : q.Prime)
  -- `y` is fixed by `G`, so it comes from `Fˣ`; from here on `y` is that element of `Fˣ`.
  obtain ⟨y, rfl⟩ : ∃ y₀ : Fˣ, (ofBase G Ω (Additive.ofMul y₀) : DiscreteUnits Ω) = y :=
    ((ofBase_bijective G).surjective ⟨y, hy⟩).imp fun _ ↦ congrArg Subtype.val
  -- `q` splits completely in `F`; let `w u` be the place of `F` below `(s u)⁻¹ • B`.
  have dec_B : decompGroup Gal(Ω/ℚ) B ≤ G := decompGroup_le_cycloGalGroup hB hq_one
  have conj_over (u : (ZMod (N * m))ˣ) : IsPlaceOver ((s u)⁻¹ • B) v := (over_v B hB).smul (s u)⁻¹
  choose w hw _ using fun u ↦ (conj_over u).exists_above (L := F)
  have split (u : (ZMod (N * m))ˣ) :
      FinPlace.q (w u) = v.q ∧ ordRat F ((s u)⁻¹ • B) = ordRat ℚ ((s u)⁻¹ • B) :=
    ((conj_over u).ramification_in_tower G (hw u)).1
      (decompGroup_le_cycloGalGroup (conj_over u).valuation_q_lt_one hq_one)
  refine ⟨fun u ↦ -((w u).valuation F y).log, fun u ↦ ?_,
    eq_zero_of_forall_hom_eq_zero fun lam ↦ ?_⟩
  · show ordRat ℚ B (unitsRep (s u) (ofBase G Ω (Additive.ofMul y) : DiscreteUnits Ω)) =
      -((w u).valuation F y).log
    simpa [split, ← (conj_over u).ordRat_smul (s u)] using (hw u).ordRat_ofBase (Γ := G) y
  have h_lc : IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ lam (d • x g) :=
    (isLocallyConstant_of_mem_vanishingCocycles hx).comp fun z ↦ lam (d • z)
  let χ : QZChar G := ⟨fun g ↦ lam (d • x g), h_lc.continuous.comp continuous_subtype_val,
    fun g h ↦ by simp [apply_mul_of_mem_vanishingCocycles hx,
      cyclotomicPowDirichlet_smul_eq_self g.prop, hx_tors]⟩
  have torsion : m • χ = 0 := by
    ext
    simp [χ, ← map_nsmul, smul_comm, hx_tors]
  -- `χ` kills complex conjugations `σ`, since `2 • x σ = 0` and `2 ∣ d`.
  have conj_zero (σ : G) (hσ : IsComplexConj σ) : χ.1 σ = 0 := by
    have hσ_sq : (σ : Gal(Ω/ℚ)) * σ = 1 := by simp [← Subgroup.coe_mul, hσ.mul_self]
    simp [χ, d, mul_comm (2 : O), mul_smul,
      two_smul_apply_eq_zero_of_mul_self_eq_one hx hx_tors σ.prop hσ_sq]
  -- Above `l`, `χ` kills the decomposition group, since `(a ^ e - 1) • x g = 0` there.
  have dec_zero (A : ClosurePlace) (hA : A.valuation l < 1) (g : G)
      (hg : (g : Gal(Ω/ℚ)) ∈ decompGroup Gal(Ω/ℚ) A) : χ.1 g = 0 := by
    simp [χ, d, mul_smul,
      pow_sub_one_smul_apply_eq_zero_of_mem_decompGroup ha ha_one hx hx_tors hA g.prop hg]
  -- `χ` is unramified: off `l`, `x` vanishes on inertia over `ℚ(μ_N)`.
  have unramified {A : ClosurePlace} {t : FinPlace ℚ} (hA : IsPlaceOver A t) (g : G)
      (hg : g ∈ inertiaGroup G A) : χ.1 g = 0 := by
    rcases (A.valuation_le_one l).eq_or_lt with h | h
    · simp [χ, apply_eq_zero_of_mem_inertiaGroup_of_valuation_eq_one hx hA h g.prop hg]
    · exact dec_zero A h g (mem_decompGroup_of_mem_inertiaGroup hg)
  -- The places `w u` are all the places of `F` above `q`.
  have unit_q (t : FinPlace F) (ht : t ∉ Set.range w) : (placeOver t).valuation v.q = 1 :=
    eq_of_le_of_not_lt (by simp) fun h ↦ ht (mem_range_of_valuation_lt_one over_v hB hs hw h)
  have hφ_G : φ ∈ G := dec_B (mem_decompGroup_of_isFrob hφ)
  let frob u : G := ⟨(s u)⁻¹ * φ * (s u)⁻¹⁻¹, (normal_ker _).conj_mem _ hφ_G _⟩
  -- The conjugate `frob u` of `φ` is a Frobenius element at `(s u)⁻¹ • B`, above `w u`.
  have frob_isFrob (u : (ZMod (N * m))ˣ) : IsFrob ((s u)⁻¹ • B) (w u).q (frob u) := by
    rw [(split u).left]
    exact hφ.conj (s u)⁻¹
  have reciprocity : ∑ u, -((w u).valuation F y).log • χ.1 (frob u) = 0 := by
    -- `χ` kills complex conjugations, hence the Artin symbol of `y`.
    refine sum_ord_smul_frob_eq_zero torsion
      (abelianLift_artinMap_principalIdele_eq_one χ y conj_zero)
      (injective_of_forall_isPlaceOver_inv_smul hs dec_B hw) hw frob_isFrob
      (fun u ↦ unramified (conj_over u)) fun t ht ↦ ?_
    -- At another place either `χ` kills the decomposition group, or `y` is a unit times an
    -- `m`-th power of an element fixed by inertia.
    have h_over : IsPlaceOver (placeOver t) t := t.isPlaceOver_placeOver
    rcases ((placeOver t).valuation_le_one l).eq_or_lt with h | h
    · rcases h_away _ h (unit_q t ht) with h_unit | h_dec
      · exact .inr ⟨h_unit, unramified h_over.isPlaceOver_below⟩
      · exact .inl ((h_over.artinAt_trivial_iff_decompGroup_le χ).2
          (fun g hg ↦ show χ.1 g = 0 by simp [χ, h_dec g hg]) _)
    · exact .inl ((h_over.artinAt_trivial_iff_decompGroup_le χ).2 (dec_zero _ h) _)
  -- Each `x (frob u)` is `(u ^ e * ψ u) • x φ`, so `reciprocity` is the claim.
  have frob_val (u : (ZMod (N * m))ˣ) : x (frob u) = (u.val.val ^ e * ψ u.val.val : O) • x φ :=
    apply_conj_eq_smul_of_cyclotomicCharMod_eq hx hx_tors hφ_G (hs u)
  rw [← reciprocity]
  simp [sum_smul, χ, frob_val, smul_comm d, mul_smul, ← zsmul_eq_mul]

/-- Hilbert 90 for a cocycle read through `L : M →+ Ωˣ`. Let `κ` be a cocycle for `cyc^(e+1) ψ` with
values in `M`, killed by `l`. Then on the Galois group over ℚ(μ_{N l}) the map `g ↦ L (κ g)` is a
coboundary: `L (κ g) = g • r - r` for some `r ∈ Ωˣ` (the group `Ωˣ` is written additively). -/
private lemma exists_apply_eq_galUnitsRep_sub {κ : Gal(Ω/ℚ) → M} {s : Set Gal(Ω/ℚ)}
    (hκ : κ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) M s)
    (hκ_tors : ∀ g : Gal(Ω/ℚ), l • κ g = 0) (L : M →+ DiscreteUnits Ω) :
    ∃ r : DiscreteUnits Ω, ∀ g : cycloGalGroup (N * l), L (κ g) = galUnitsRep g r - r := by
  have h_lc : IsLocallyConstant (L ∘ κ) := (isLocallyConstant_of_mem_vanishingCocycles hκ).comp L
  refine hilbert90_unitsRep ⟨_, h_lc.continuous.comp continuous_subtype_val, fun g h ↦ ?_⟩
  -- `g` fixes the root of unity `L (κ h)` and acts trivially on `κ h`.
  show L (κ (g * h)) = L (κ g) + unitsRep (g : Gal(Ω/ℚ)) (L (κ h))
  rw [cyclotomicCharMod_eq_one_iff.1 g.2]
  · simp [hκ_tors, apply_mul_of_mem_vanishingCocycles hκ, cyclotomicPowDirichlet_smul_eq_self g.2]
  · simp [mul_smul, ← map_nsmul, hκ_tors]

/-- Let `z` be an element of `M`, let `b` be a basis of `O ∙ z` over `ZMod l`, and let `j ∈ ZMod l`.
Suppose that for every unit `u` modulo `N l` the vector with coordinates `m i u * j` in the basis
`b`, scaled by `u ^ e ψ(u)`, is `z`. Suppose also that each weighted sum `∑_u m i u u ^ e ψ(u)`
kills a nonzero `c`, and that the totient of `N l` is a unit of `O`. Then `z = 0`. -/
private lemma eq_zero_of_forall_smul_equivFun_symm_eq {z : M} [Module (ZMod l) (O ∙ z)]
    (b : Module.Basis (Fin (Module.finrank (ZMod l) (O ∙ z))) (ZMod l) (O ∙ z))
    (m : Fin (Module.finrank (ZMod l) (O ∙ z)) → (ZMod (N * l))ˣ → ℤ) (j : ZMod l)
    (h_coords : ∀ u : (ZMod (N * l))ˣ,
      (u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) = z)
    {Y : Type} [AddCommGroup Y] [Module O Y] {c : Y} (hc : c ≠ 0)
    (h_kill : ∀ i : Fin (Module.finrank (ZMod l) (O ∙ z)),
      (∑ u : (ZMod (N * l))ˣ, m i u * (u.val.val ^ e * ψ u.val.val : O)) • c = 0)
    (h_totient : IsUnit ((N * l).totient : O)) :
    z = 0 := by
  -- The weighted sums kill `c ≠ 0`, so they lie in the maximal ideal. Summing `h_coords` over the
  -- units `u` gives `t • z = φ(N l) • z` for some `t` in the maximal ideal.
  obtain ⟨t, t_mem, ht⟩ : ∃ t ∈ maximalIdeal O,
      t • z = ∑ i, (∑ u, m i u * (u.val.val ^ e * ψ u.val.val)) • ((j • b i : O ∙ z) : M) :=
    mem_smul_span_singleton.1 <| sum_mem fun i _ ↦
      (maximalIdeal O).smul_mem_smul (fun h ↦ hc (h.smul_eq_zero.1 (h_kill i))) (j • b i).prop
  have unit : IsUnit (t - (N * l).totient) :=
    by_contra fun h ↦ (sub_mem_iff_right _ t_mem).1 h h_totient
  have sum_coords : ∑ u : (ZMod (N * l))ˣ,
      (((u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) : O ∙ z) : M) =
        ∑ u : (ZMod (N * l))ˣ, z :=
    sum_congr rfl fun u _ ↦ h_coords u
  rw [← unit.smul_eq_zero, sub_smul, sub_eq_zero, ht]
  simpa [smul_sum, sum_smul, sum_comm (γ := _ˣ), ← zsmul_eq_mul, Nat.cast_smul_eq_nsmul,
    smul_comm (_ : O)] using sum_coords

/-- Reciprocity modulo `l`, when the totient of `N l` is a unit of `O`. The space
`component l e ψ ν` consists of cocycles `Gal(Ω/ℚ) → O/l^ν` for `(cyc^e ψ)⁻¹` under local
conditions, including vanishing at `cmConj` and on inertia over `ℚ(μ_N)` away from `l`. Let `φ` be a
Frobenius at `B` above a prime `q ≡ 1 mod N l`. Let `l` kill `x ∈ component l e ψ ν` and a cocycle
`κ` for `cyc ^ (e + 1) ψ` zero on `inertiaOff N l T`: the elements over `ℚ(μ_N)` in the inertia
group of a place above neither `l` nor a prime of `T`. Let each place prime to `q` lie above no
prime of `T`, or have its decomposition group killed by `x`. If `2 (a ^ e - 1) x φ ≠ 0` for some
`a ≡ 1 mod N` prime to `l`, then `κ` vanishes on the inertia group of `B`. -/
lemma reciprocity_mod_ell {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) [Finite M] (h_totient : IsUnit ((N * l).totient : O))
    (hq_one : q ≡ 1 [MOD N * l]) (hx_tors : l • x = 0) {κ : Gal(Ω/ℚ) → M} {T : Finset Nat.Primes}
    (hκ : κ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) M (inertiaOff N l T))
    (hκ_tors : ∀ g : Gal(Ω/ℚ), l • κ g = 0) (hτ : τ ∈ inertiaGroup Gal(Ω/ℚ) B)
    (h_away : ∀ A : ValuationSubring Ω, A.valuation (q : Ω) = 1 →
      (∀ r ∈ T, ¬A.valuation r < 1) ∨ ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0)
    (h_ne : (2 * (a ^ e - 1) : O) • x φ ≠ 0) :
    κ τ = 0 := by
  -- Kummer theory turns each coordinate of `κ` in the `𝔽_l`-space `O ∙ κ τ` into an element
  -- `l • r i` of `ℚ(μ_{N l})`; the orders `m i u` at `B` of its conjugates give the coordinates of
  -- `κ τ`. By `artin_reciprocity_of_mem_component` their weighted sums lie in the maximal ideal, so
  -- `κ τ` is killed by a unit.
  have h_zmodModule : Module (ZMod l) (O ∙ κ τ) :=
    AddCommGroup.zmodModule (by simp [mem_span_singleton, smul_comm, hκ_tors])
  have b := Module.finBasis (ZMod l) (O ∙ κ τ)
  have τ_fix : cyclotomicCharMod Ω (N * l) τ = 1 :=
    mem_ker.1 (decompGroup_le_cycloGalGroup hB hq_one (mem_decompGroup_of_mem_inertiaGroup hτ))
  obtain ⟨v, hv, -, ord_q⟩ := exists_isPlaceOver_prime hB
  choose σ hσ using cyclotomicCharMod_surjective (N * l)
  -- `μ` identifies `ℤ/l` with the `l`-th roots of unity; `τ` moves an `l`-th root `π` of `q`
  -- by `μ j`.
  set μ : ZMod l →+ DiscreteUnits Ω := (rootPowHom Ω l).val with hμ
  obtain ⟨-, μ_range⟩ := (rootPowHom Ω l).property
  obtain ⟨π, hπ⟩ := (ofNeZero (q : Ω) (NeZero.ne _)).exists_nsmul (NeZero.ne l)
  obtain ⟨j, hj⟩ : galUnitsRep τ π - π ∈ μ.range :=
    (μ_range _).2 (DiscreteUnits.ext (by simp [smul_sub, ← map_nsmul, hπ]))
  -- Extend the coordinates, read in `μ_l`, to `M`; by Hilbert 90 `L i ∘ κ` is a coboundary.
  have extend i : ∃ L : M →+ DiscreteUnits Ω, ∀ y hy, L y = μ (b.repr ⟨y, hy⟩ i) := by
    simpa [DFunLike.ext_iff] using
      exists_extend (O ∙ κ τ).subtype.toAddMonoidHom (μ.comp (b.coord i)) (by aesop_cat)
  choose L hL using extend
  have kummer i :
      ∃ r : DiscreteUnits Ω, ∀ g : cycloGalGroup (N * l), L i (κ g) = galUnitsRep g r - r :=
    exists_apply_eq_galUnitsRep_sub hκ hκ_tors (L i)
  choose r hr using kummer
  have reciprocity i : ∃ m : (ZMod (N * l))ˣ → ℤ,
      (∀ u, ordRat ℚ B (galUnitsRep (σ u) (l • r i)) = m u) ∧
      (∑ u, m u * (u.val.val ^ e * ψ u.val.val)) • (2 * (a ^ e - 1) : O) • x φ = 0 := by
    refine artin_reciprocity_of_mem_component ha ha_one hB hφ hx hq_one (congrFun hx_tors)
      (fun g ↦ ?_)
      (fun A hAl hAq ↦ ?_) hσ
    · simp [← add_eq_of_eq_sub (hr i g), ← map_nsmul, hκ_tors]
    · -- At a place off `l` and `T` the cocycle `κ` kills inertia, which therefore fixes `r i`.
      refine (h_away A hAq).imp_left fun off_T ↦ ⟨r i, by simp, fun g hg ↦ ?_⟩
      have hκ_g : κ g = 0 := apply_eq_zero_of_mem_vanishingCocycles hκ
        ⟨A, ⟨cyclotomicCharMod_eq_one_of_dvd (N.dvd_mul_right l) g.prop, hAl, hg⟩, off_T⟩
      simp [← sub_eq_zero, ← hr, hκ_g]
  choose m hm m_sum using reciprocity
  -- For each `u`, the `m i u * j` are the coordinates of `κ τ` up to the weight `u ^ e * ψ u`.
  have coords (u : (ZMod (N * l))ˣ) :
      (u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) = κ τ := by
    have cyc_u : (cyclotomicCharMod Ω (N * l) (σ u)).val = u.val.val := by simp [hσ]
    have κ_conj :
        κ ((σ u)⁻¹ * τ * (σ u)⁻¹⁻¹) = (cyclotomicPowDirichlet l (e + 1) ψ (σ u)⁻¹).val • κ τ :=
      cocycle_conj_eq_smul (apply_mul_of_mem_vanishingCocycles hκ)
        (cyclotomicPowDirichlet_smul_eq_self τ_fix (hκ_tors _)).left
    let y : O ∙ κ τ := ⟨_, mem_span_singleton.2 ⟨_, κ_conj.symm⟩⟩
    -- `l • (m i u • π - σ u • r i)` is a unit at `B`, so `τ` moves `m i u • π - σ u • r i` by a
    -- principal unit; it moves it by the root of unity `μ (m i u * j - u * b.repr y i)`.
    have coord i : m i u * j = b.equivFun (u.val.val • y) i := by
      have unit : B.valuation (l • (m i u • π - galUnitsRep (σ u) (r i))).toMul.1 = 1 := by
        simp [↓← hv.ordRat_eq_zero_iff, smul_comm, hπ, ord_q, smul_sub, ← hm]
      refine eq_of_mem_principalUnits
        (hq_one.of_mul_left.coprime_of_modEq_one.valuation_eq_one hB) ?_
      -- `using!` matches the conjugation by `σ u` inside `galUnitsRep`.
      simpa [y, smul_smul, ← hμ, hj, τ_fix, hr _ ⟨_, _⟩, ← zsmul_eq_mul, smul_sub, ↓map_nsmul, ← hL,
        ← cyclotomicCharMod_eq_of_dvd _ cyc_u, sub_sub_sub_comm, map_cyclotomicCharMod_mul] using!
        hτ.sub_nsmul_mem_principalUnits unit
    rw [b.equivFun.symm_apply_eq.2 (funext coord)]
    calc (u.val.val ^ e * ψ u.val.val : O) • u.val.val • y.val
        = (cyclotomicPowDirichlet l (e + 1) ψ (σ u)).val • y.val := by
          rw [← Nat.cast_smul_eq_nsmul O, smul_smul, mul_right_comm, ← pow_succ,
            cyclotomicPowDirichlet_smul cyc_u (hκ_tors _)]
      _ = κ τ := by simp [y, ↓κ_conj, smul_smul]
  -- By `m_sum i` the weighted sums kill the nonzero `2 (a ^ e - 1) • x φ`; with `coords` this
  -- makes `κ τ` killed by a unit.
  exact eq_zero_of_forall_smul_equivFun_symm_eq b m j coords h_ne m_sum h_totient

end ReciprocityLaw

/-!
## Stickelberger and Kolyvagin bounds for the components

The proofs of `New.OddPart.nsmul_component_eq_zero` and
`New.OddPart.exists_detecting_points_component` use Chebotarev's theorem
(`New.OddPart.exists_isFrob_notMem`) to find a Frobenius element at which a cocycle does not vanish.
They also use the reciprocity laws.
-/

section ComponentBound

open NeZero ZMod Selmer Ideal.Quotient Function QZ Finset Nat HasEnoughRootsOfUnity

variable {O : Type} [CommRing O]
  {N l e X ν : ℕ} [NeZero N] [L : Fact l.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N}

/-- If neither of the open subgroups `U`, `V` contains the Galois group over `ℚ(ζ_m)`, then some
Frobenius element at a place above a prime `q ≡ 1 mod m` lies outside both. -/
lemma exists_isFrob_notMem (m : ℕ) [NeZero m] {U V : OpenSubgroup Gal(Ω/ℚ)}
    (hU : ¬cycloGalGroup m ≤ U) (hV : ¬cycloGalGroup m ≤ V) :
    ∃ q : Primes, q ≡ 1 [MOD m] ∧
      ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
        A.valuation (q : Ω) < 1 ∧ IsFrob A q σ ∧ σ ∉ U ∧ σ ∉ V := by
  -- A group is not the union of two proper subgroups, so the open set below is not empty.
  have h_ne : ((cycloGalGroup m : Set Gal(Ω/ℚ)) \ (U ∪ V)).Nonempty :=
    Set.sdiff_nonempty.2 fun h_sub ↦ (SubgroupClass.subset_union.1 h_sub).elim hU hV
  -- Chebotarev: it contains a Frobenius at a prime not dividing `m`.
  obtain ⟨v, hv, h_prime, A, hA, σ, ⟨hσ, hσ_not⟩, h_frob, -⟩ :=
    chebotarev (isOpen_ker_cyclotomicCharMod.out.sdiff (U.isClosed.union V.isClosed)) h_ne
      (finite_natCast_mem m)
  exact ⟨⟨v.q, h_prime⟩,
    (h_frob.mem_ker_cyclotomicCharMod_iff (hA.valuation_natCast_eq_one_iff.2 hv)).1 hσ,
    A, σ, hA.valuation_q_lt_one, h_frob, not_or.1 hσ_not⟩

lemma exists_place_above (r : Primes) : ∃ A : ClosurePlace, A.valuation (r : Ω) < 1 :=
  have : Fact (r : ℕ).Prime := ⟨r.prop⟩
  ⟨_, valuation_comap_intQpBar_lt_one (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl r).toRingHom⟩

/-- The function `x` on the Galois group vanishes on the decomposition group of every place above
the prime `r`. -/
def IsTrivialAbove {M : Type} [Zero M] (x : Gal(Ω/ℚ) → M) (r : Primes) : Prop :=
  ∀ A : ClosurePlace, A.valuation (r : Ω) < 1 → ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0

omit [PadicIntegerRing O l] in
/-- The sum `∑ ⌊a x / (N lⁿ⁺¹)⌋ x ^ e ψ(x)` over `x < N lⁿ⁺¹` splits into its part over the units
modulo `N lⁿ⁺¹` and `l ^ e ψ(l)` times the same sum at level `N lⁿ`. -/
lemma sum_range_eq_sum_units_add (a n : ℕ) :
    ∑ x ∈ range (N * l ^ (n + 1)), (a * x / (N * l ^ (n + 1)) : ℕ) * (x ^ e * ψ x : O) =
      ∑ u : (ZMod (N * l ^ (n + 1)))ˣ,
          (a * ZMod.val u.val / (N * l ^ (n + 1)) : ℕ) *
            (ZMod.val u.val ^ e * ψ (ZMod.val u.val) : O) +
        l ^ e * ψ l * ∑ x ∈ range (N * l ^ n), (a * x / (N * l ^ n) : ℕ) * (x ^ e * ψ x : O) := by
  -- A number below `N lⁿ⁺¹` at which `ψ` is not zero is a unit or a multiple of `l`.
  have h_level : N * l ^ (n + 1) = l * (N * l ^ n) := by ring
  have h_lt (y : ℕ) : l * y < N * l ^ (n + 1) ↔ y < N * l ^ n := by simp [h_level, L.out.pos]
  have h_inj : Injective
      (Sum.elim (fun u : (ZMod (N * l ^ (n + 1)))ˣ ↦ u.val.val) fun y ↦ l * y) :=
    ((ZMod.val_injective _).comp Units.val_injective).sumElim (mul_right_injective₀ (NeZero.ne l))
      fun u y h_eq ↦ L.out.ne_one
        (eq_one_of_dvd_coprimes (val_coe_unit_coprime u) ⟨y, h_eq⟩ ⟨_, h_level⟩)
  rw [← sum_of_injOn (s := univ.disjSum (range (N * l ^ n))) _ h_inj.injOn ?_
    (fun x hx h_out ↦ ?_) fun _ _ ↦ rfl]
  · -- The term at `l y` is `l ^ e ψ(l)` times the term at `y` of level `N lⁿ`.
    have h_floor (y : ℕ) : a * (l * y) / (N * l ^ (n + 1)) = a * y / (N * l ^ n) := by
      rw [h_level, mul_left_comm, Nat.mul_div_mul_left _ _ L.out.pos]
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, h_floor, mul_sum, Nat.cast_mul, map_mul]
    exact congrArg _ (sum_congr rfl fun y _ ↦ by ring)
  · -- Both kinds of numbers lie below `N lⁿ⁺¹`.
    simp [Set.MapsTo, val_lt, h_lt]
  · -- At the other numbers `ψ` is zero.
    suffices h_nonunit : ¬IsUnit (x : ZMod N) by simp [ψ.map_nonunit h_nonunit]
    refine fun h_unit ↦ h_out ?_
    by_cases h_dvd : l ∣ x
    · obtain ⟨y, rfl⟩ := h_dvd
      exact ⟨.inr y, by simpa [h_lt] using hx, rfl⟩
    · have h_cop : x.Coprime (N * l ^ (n + 1)) :=
        .mul_right ((isUnit_iff_coprime x N).1 h_unit) (L.out.coprime_pow_of_not_dvd h_dvd)
      exact ⟨.inl (unitOfCoprime x h_cop), by simpa [mod_eq_iff_lt, NeZero.ne] using hx⟩

/-- Let `O` be the integer ring of a finite extension of `ℚ_l` (`PadicIntegerRing O l`), and let `X`
have the Stickelberger property `IsStickelbergerBound N e X`: for `a ≡ 1 mod N`, for some `w` that
does not depend on `m`, `(a ^ (e + 1) - 1) X` is congruent modulo every `m` prime to `a` to `2 w`
times the Stickelberger sum at level `N m`. Let `cyc ^ e ψ` be odd (`hc`: its value at the complex
conjugation `cmConj` is `-1`), let `e ≠ 0`, and let `a ≡ 1 mod N` be prime to `l`. Then in
`O / lⁿ O` the sum of `floorDiff a (u / (N lⁿ)) u ^ e ψ(u)` over the units `u` modulo `N lⁿ` divides
`(a ^ (e + 1) - 1) X`. Here `floorDiff a t = ⌊a ⟨t⟩⌋ - ⌊a ⟨-t⟩⌋`, where `⟨t⟩ ∈ [0, 1)` represents
`t ∈ ℚ/ℤ`. The multiples of `l` give the Euler factor `1 - l ^ e ψ(l)`, a unit modulo `lⁿ`. -/
lemma sum_floorDiff_dvd (h : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (he_ne_zero : e ≠ 0) (n : ℕ) {a : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a) :
    ((∑ x : (ZMod (N * l ^ n))ˣ, floorDiff a (ofZMod (N * l ^ n) x) *
        ((x : ZMod (N * l ^ n)).val ^ e * ψ (x : ZMod (N * l ^ n)).val) : O) :
      QuotSpan (l ^ n : O)) ∣ ((a ^ (e + 1) - 1) * X : O) := by
  -- `cmConj` inverts roots of unity, so `hc` says that `(-1) ^ e * ψ (-1) = -1`.
  have h_odd (y : ZMod N) : -((-1) ^ e * ψ y) = ψ (-y) := by
    have h_mul :
        ((cyclotomicPowDirichlet l e ψ cmConj : Oˣ) : O) * -ψ (-y) = ((-1 : Oˣ) : O) * -ψ (-y) := by
      rw [hc]
    simpa [cyclotomicPowDirichlet, isComplexConj_cmConj.cyclotomicChar_eq_neg_one,
      isComplexConj_cmConj.cyclotomicCharMod_eq_neg_one, mul_assoc, ← map_mul] using h_mul
  have h_nil : (l : QuotSpan (l ^ n : O)) ^ n = 0 := mk_singleton_self _
  rcases n with - | n
  · -- Modulo `l ^ 0 = 1` the ring is trivial.
    have h_subsingleton : Subsingleton (QuotSpan (l ^ 0 : O)) :=
      subsingleton_of_zero_eq_one (h_nil.symm.trans (pow_zero _))
    exact ⟨0, Subsingleton.elim _ _⟩
  -- `T m` is the sum of `IsStickelbergerBound` at level `N m`, and `U` is the part of `T lⁿ⁺¹`
  -- over the units modulo `N lⁿ⁺¹`.
  let T (m : ℕ) : O := ∑ x ∈ range (N * m), ↑(a * x / (N * m)) * (x ^ e * ψ x)
  let U : O := ∑ u : (ZMod (N * l ^ (n + 1)))ˣ,
    ↑(a * u.1.val / (N * l ^ (n + 1))) * (u.1.val ^ e * ψ u.1.val)
  have h_split : T (l ^ (n + 1)) = U + l ^ e * ψ l * T (l ^ n) := sum_range_eq_sum_units_add a n
  -- Modulo `lⁿ⁺¹` our sum is `2 U`: `floorDiff` is a difference of two integer parts, and `u ↦ -u`
  -- changes the sign of `u ^ e * ψ u`.
  have h_twice : ((∑ u : (ZMod (N * l ^ (n + 1)))ˣ, floorDiff a (ofZMod _ u.1) *
      (u.1.val ^ e * ψ u.1.val) : O) : QuotSpan (l ^ (n + 1) : O)) = 2 * U := by
    have h_char : ringChar (QuotSpan (l ^ (n + 1) : O)) ∣ N * l ^ (n + 1) :=
      ringChar.dvd (by simp [h_nil])
    simp only [floorDiff, ↓← map_neg, ofZMod_apply, QZ.fracRep_mk, mul_div, mod_eq_of_lt, val_lt,
      Int.fract_div_natCast_eq_div_natCast_mod]
    norm_cast
    simp [-natCast_val, U, two_mul, sub_mul]
    nth_rw 2 [← neg_bijective.sum_comp]
    simp [← h_odd, ← mul_assoc, ← mul_pow, h_char]
  -- Use `IsStickelbergerBound` at the levels `lⁿ⁺¹` and `lⁿ`. As `e ≠ 0`, the factor `l ^ e` turns
  -- the congruence modulo `lⁿ` into one modulo `lⁿ⁺¹`.
  have hψ_odd : ψ (-1) = -(-1) ^ e := by simp [← h_odd]
  obtain ⟨w, hw⟩ := h.exists_natCast_dvd_sub_mul_sum ha O ψ hψ_odd
  obtain ⟨x, hx⟩ : (l ^ (n + 1) : O) ∣ (a ^ (e + 1) - 1) * X - 2 * w * T (l ^ (n + 1)) := by
    simpa only [Nat.cast_pow] using hw (l ^ (n + 1)) (hla.pow_left (n + 1))
  obtain ⟨y, hy⟩ : (l ^ n : O) ∣ (a ^ (e + 1) - 1) * X - 2 * w * T (l ^ n) := by
    simpa only [Nat.cast_pow] using hw (l ^ n) (hla.pow_left n)
  have h_euler : ((1 - l ^ e * ψ l) * ((a ^ (e + 1) - 1) * X) : O) =
      2 * w * U + l ^ (n + 1) * (x - l ^ (e - 1) * ψ l * y) := by
    obtain ⟨e, rfl⟩ : ∃ k : ℕ, e = k + 1 := exists_eq_add_one_of_ne_zero he_ne_zero
    rw [add_tsub_cancel_right]
    linear_combination hx - l ^ (e + 1) * ψ l * hy + 2 * w * h_split
  -- The Euler factor is a unit modulo `lⁿ⁺¹`, because `l ^ e * ψ l` is nilpotent there.
  obtain ⟨G, hG⟩ : (1 - l ^ e * ψ l : QuotSpan (l ^ (n + 1) : O)) ∣ 1 := by
    have h_dvd : (1 - l ^ e * ψ l : QuotSpan (l ^ (n + 1) : O)) ∣ 1 - (l ^ e * ψ l) ^ (n + 1) :=
      one_sub_dvd_one_sub_pow _ (n + 1)
    rwa [mul_pow, pow_right_comm, h_nil, zero_pow he_ne_zero, zero_mul, sub_zero] at h_dvd
  have h_euler_mod :
      (((1 - l ^ e * ψ l) * ((a ^ (e + 1) - 1) * X) : O) : QuotSpan (l ^ (n + 1) : O)) =
        ((2 * w * U + l ^ (n + 1) * (x - l ^ (e - 1) * ψ l * y) : O) :
          QuotSpan (l ^ (n + 1) : O)) := by
    rw [h_euler]
  use w * G
  rw [h_twice]
  -- Push the reduction modulo `lⁿ⁺¹` through both equations; there `lⁿ⁺¹ = 0`.
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_one, map_ofNat, h_nil, zero_mul,
    add_zero] at h_euler_mod ⊢
  linear_combination G * h_euler_mod + (a ^ (e + 1) - 1) * X * hG

private lemma ne_zero_of_coprime {a : ℕ} (hla : l.Coprime a) : a ≠ 0 := by
  rintro rfl
  exact L.out.ne_one ((Nat.coprime_zero_right l).1 hla)

/-- An analogue of Stickelberger's theorem. Let `X` have the Stickelberger property
`IsStickelbergerBound N e X` (a divisibility for each prime and a congruence for the Stickelberger
sums), let `cyc ^ e ψ` be odd (its value at the complex conjugation `cmConj` is `-1`), and let
`e ≠ 0`. Then `4 X²` kills every cocycle `z` in `component l e ψ ν`, the locally constant cocycles
`Gal(Ω/ℚ) → O/l^ν` for `(cyc ^ e ψ)⁻¹` that vanish at `cmConj` and at the elements of
`Gal(Ω/ℚ(μ_N))` lying in an inertia group at a place prime to `l` or in `shaLocalSet l ℚ 1`. -/
lemma nsmul_component_eq_zero (h_bound : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0)
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) :
    (4 * X * X) • z = 0 := by
  -- At a Frobenius `σ` above `p ≡ 1 mod N l ^ ν`, Artin's law for a Jacobi sum shows that the
  -- Stickelberger sum kills `2 (a ^ e - 1) z σ`, hence `2 X² z σ = 0`. If `4 X² z ≠ 0`, Chebotarev
  -- gives such a `σ` with `2 X² z σ ≠ 0`.
  by_contra h_ne
  -- The character of `z` is `-1` at `cmConj`, so `not_cycloGalGroup_le_openCocycleKer` asks for
  -- `-2 • 2 X² z ≠ 0`.
  have h_conj_zero : ((2 * X * X) • z) cmConj = 0 := by
    simp [apply_eq_zero_of_mem_vanishingCocycles hz (Set.mem_insert cmConj _)]
  have h_char : ((cyclotomicPowDirichlet l e ψ)⁻¹ cmConj : O) - 1 = -(2 : ℕ) := by norm_num [hc]
  have h_visible : ¬cycloGalGroup (N * l ^ ν) ≤ openCocycleKer (nsmul_mem hz (2 * X * X)) := by
    refine not_cycloGalGroup_le_openCocycleKer _ cmConj h_conj_zero ?_ _
    rwa [h_char, neg_smul, cast_smul_eq_nsmul, smul_smul, neg_ne_zero, ← mul_assoc, ← mul_assoc]
  obtain ⟨p, hp : p ≡ 1 [MOD N * l ^ ν], B, σ, hB : B.valuation (p : Ω) < 1, hσ : IsFrob B p σ,
      hzσ : ((2 * X * X) • z) σ ≠ 0, -⟩ :=
    exists_isFrob_notMem (N * l ^ ν) h_visible h_visible
  obtain ⟨a, ha, hla, h_dvd⟩ := h_bound.exists_modEq_one_coprime_dvd L.out
  obtain ⟨b, hX⟩ : ∃ b : ℕ, X = (a ^ e - 1) * (a ^ (e + 1) - 1) * b := h_dvd
  -- The Jacobi sum `J (1 / (N l ^ ν))` is a unit off `p`, and its conjugates have the orders
  -- `μ u = floorDiff a (u / (N l ^ ν))` at `B`.
  obtain ⟨J, hJ⟩ := exists_isJacobiFamily hB a
  have hJ_level : IsJacobiFamily p B a (N * l ^ ν) J := hJ (N * l ^ ν) hp
  have h_tors (u : ZMod (N * l ^ ν)) : (N * l ^ ν) • ofZMod (N * l ^ ν) u = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, natCast_self, zero_mul, map_zero]
  have hz_tors (g : Gal(Ω/ℚ)) : l ^ ν • z g = 0 := nsmul_quot_eq_zero dvd_rfl (z g)
  have hJ_fix (g : cycloGalGroup (N * l ^ ν)) :
      galUnitsRep g (J (ofZMod (N * l ^ ν) 1)) = J (ofZMod (N * l ^ ν) 1) := by
    rw [hJ_level.galUnitsRep_apply (h_tors 1) g 1 (by simp [MonoidHom.mem_ker.1 g.prop]),
      one_nsmul]
  have hJ_away (A : ValuationSubring Ω) (_hA_l : A.valuation (l : Ω) = 1)
      (hA_p : A.valuation (p : Ω) = 1) :
      (∃ r : DiscreteUnits Ω, A.valuation (J (ofZMod (N * l ^ ν) 1) - l ^ ν • r).toMul = 1 ∧
        ∀ i ∈ inertiaGroup (cycloGalGroup (N * l ^ ν)) A, galUnitsRep i r = r) ∨
        ∀ g ∈ decompGroup Gal(Ω/ℚ) A, z g = 0 :=
    .inl ⟨0, by simpa using hJ_level.valuation_eq_one (h_tors 1) A hA_p, fun i _ ↦ map_zero _⟩
  -- Apply Artin's law with representatives of the units modulo `N l ^ ν` in the Galois group.
  have h_reps (u : (ZMod (N * l ^ ν))ˣ) : cyclotomicCharMod Ω (N * l ^ ν)
      (surjInv (cyclotomicCharMod_surjective _) u) = u :=
    surjInv_eq (cyclotomicCharMod_surjective _) u
  obtain ⟨μ, hμ, h_law⟩ := artin_reciprocity_of_mem_component hla ha hB hσ hz hp hz_tors hJ_fix
    hJ_away h_reps
  have h_ord (u : (ZMod (N * l ^ ν))ˣ) :
      μ u = floorDiff a (ofZMod (N * l ^ ν) (u : ZMod (N * l ^ ν))) := by
    simpa [hJ_level.galUnitsRep_apply (h_tors 1) _ _ zmod_eq_natCast_val, surjInv_eq,
      ← map_nsmul, hJ_level.ordRat_eq (h_tors _)] using (hμ u).symm
  -- In `O / l ^ ν`, the Stickelberger sum `t` divides `(a ^ (e + 1) - 1) X` with quotient `k`, and
  -- `X = (a ^ e - 1) (a ^ (e + 1) - 1) b`; so `k b` times Artin's law gives `2 X² z σ = 0`.
  set t : QuotSpan (l ^ ν : O) := ((∑ u : (ZMod (N * l ^ ν))ˣ,
      floorDiff a (ofZMod (N * l ^ ν) u) *
        ((u : ZMod (N * l ^ ν)).val ^ e * ψ (u : ZMod (N * l ^ ν)).val) : O) :
      QuotSpan (l ^ ν : O)) with ht
  obtain ⟨k, hk⟩ : t ∣ ((a : QuotSpan (l ^ ν : O)) ^ (e + 1) - 1) * X := by
    simpa [ht] using sum_floorDiff_dvd h_bound hc he_ne_zero ν ha hla
  have h_law_t : t * (2 * ((a : QuotSpan (l ^ ν : O)) ^ e - 1) * z σ) = 0 := by
    simpa [ht, h_ord, Algebra.smul_def, map_ofNat] using h_law
  have hX_q : (X : QuotSpan (l ^ ν : O)) =
      ((a : QuotSpan (l ^ ν : O)) ^ e - 1) * ((a : QuotSpan (l ^ ν : O)) ^ (e + 1) - 1) * b := by
    simp [hX, Nat.pos_of_ne_zero (ne_zero_of_coprime hla)]
  have h_zero : 2 * (X : QuotSpan (l ^ ν : O)) * X * z σ = 0 := by
    linear_combination k * b * h_law_t +
      2 * ((a : QuotSpan (l ^ ν : O)) ^ e - 1) * b * z σ * hk + 2 * X * z σ * hX_q
  exact hzσ (by simpa [nsmul_eq_mul] using h_zero)

omit [NeZero N] in
lemma isUnit_natCast_of_not_dvd {k : ℕ} (hk : ¬l ∣ k) : IsUnit (k : O) := by
  have h_unit : IsUnit (k : ℤ_[l]) :=
    .of_map PadicInt.toZMod _ (by simpa [natCast_eq_zero_iff] using hk)
  simpa using h_unit.map (algebraMap ℤ_[l] O)

/-- For `l > N` the number `φ (N l) = φ(N) (l - 1)` is a unit of `O`: both factors lie strictly
between `0` and `l`. -/
lemma isUnit_totient_mul (hl : N < l) : IsUnit (φ (N * l) : O) := by
  have hl_one : 1 < l := L.out.one_lt
  rw [totient_mul (N.coprime_of_lt_prime (NeZero.ne N) hl L.out).symm, totient_prime L.out,
    Nat.cast_mul]
  exact (isUnit_natCast_of_not_dvd
      (not_dvd_of_pos_of_lt (NeZero.pos _) (N.totient_le.trans_lt hl))).mul
    (isUnit_natCast_of_not_dvd (not_dvd_of_pos_of_lt (by lia) (by lia)))

/-- For `l > N` some `a ≡ 1 mod N` prime to `l` (a primitive root modulo `l`) makes `a ^ k - 1` a
unit of `O` for all `0 < k < l - 1`. -/
lemma exists_modEq_one_forall_isUnit_pow_sub_one (hl : N < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      ∀ k : ℕ, 0 < k → k < l - 1 → IsUnit (a ^ k - 1 : O) := by
  obtain ⟨b, hb⟩ : ∃ b : ZMod l, IsPrimitiveRoot b (l - 1) :=
    exists_isPrimitiveRoot (ZMod l) (l - 1)
  -- `a` is `b` modulo `l` and `1` modulo `N`.
  obtain ⟨a, hab, ha⟩ : {a : ℕ // a ≡ b.val [MOD l] ∧ a ≡ 1 [MOD N]} :=
    chineseRemainder (N.coprime_of_lt_prime (NeZero.ne N) hl L.out) b.val 1
  obtain rfl : (a : ZMod l) = b := by simpa [← natCast_eq_natCast_iff] using hab
  have hl_one : 1 < l := L.out.one_lt
  have hla : l.Coprime a := ((isUnit_iff_coprime a l).1 (hb.isUnit (by lia))).symm
  refine ⟨a, ha, hla, fun k hk hkl ↦ ?_⟩
  -- `a ^ k ≠ 1` modulo `l`, as `k` lies strictly between `0` and the order `l - 1` of `a`.
  have h_unit : IsUnit (a ^ k - 1 : ℤ_[l]) :=
    .of_map PadicInt.toZMod _ (by simpa [sub_eq_zero] using hb.pow_ne_one_of_pos_of_lt hk.ne' hkl)
  simpa using h_unit.map (algebraMap ℤ_[l] O)

private lemma isUnit_two_of_two_lt (hl : 2 < l) : IsUnit (2 : O) := by
  exact_mod_cast isUnit_natCast_of_not_dvd (O := O) (not_dvd_of_pos_of_lt two_pos hl)

/-- For `e ≠ 0` and `l > N + e + 3`, the numbers `a ^ e - 1` and `a ^ (e + 1) - 1` are units of `O`
for some `a ≡ 1 mod N` prime to `l`. -/
lemma exists_modEq_one_coprime_isUnit_pow_sub_one (he_ne_zero : e ≠ 0) (hl : N + e + 3 < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      IsUnit (a ^ e - 1 : O) ∧ IsUnit (a ^ (e + 1) - 1 : O) := by
  obtain ⟨a, ha, hla, h_pow⟩ :=
    exists_modEq_one_forall_isUnit_pow_sub_one (O := O) (show N < l by lia)
  exact ⟨a, ha, hla, h_pow e (by lia) (by lia), h_pow (e + 1) e.succ_pos (by lia)⟩

omit [Fact l.Prime] in
/-- Let `i` lie in the inertia group of a place `A` above a prime `r ≡ 1 mod N l`. Then `i` fixes
the `N`-th roots of unity, and `A` is not above `l`. The last clause repeats `hi`, so that the
conclusion has the form of the membership condition of `inertiaOff`. -/
lemma mem_cycloGalGroup_and_valuation_eq_one {r : Primes} {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hr : r ≡ 1 [MOD N * l]) (hA : A.valuation (r : Ω) < 1) (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) :
    i ∈ cycloGalGroup N ∧ A.valuation (l : Ω) = 1 ∧ i ∈ inertiaGroup Gal(Ω/ℚ) A :=
  ⟨decompGroup_le_cycloGalGroup hA hr.of_mul_right (mem_decompGroup_of_mem_inertiaGroup hi),
    hr.of_mul_left.coprime_of_modEq_one.valuation_eq_one hA, hi⟩

/-- Let `O` be the integer ring of a finite extension of ℚ_l, `ψ` a Dirichlet character mod `N` with
values in `O`, and `component l e ψ ν` the locally constant cocycles for `(cyc ^ e ψ)⁻¹` on Gal(Ω/ℚ)
with values in `O / l ^ ν` that vanish at `cmConj` and at those elements of Gal(Ω/ℚ(μ_N)) lying in
an inertia group at a place prime to `l` or in `shaLocalSet l ℚ 1`. At a place `A` above a prime
`r ≡ 1 mod N l` (`A.valuation r < 1`) there is a Frobenius element `σ` with this property: every
cocycle `x` in `component l e ψ ν` that is killed by `l` and zero at `σ` is trivial above `r`
(`IsTrivialAbove x r`: it vanishes on the decomposition group of every place above `r`). -/
lemma exists_isFrob_forall_isTrivialAbove {r : Primes} {A : ClosurePlace} (hr : r ≡ 1 [MOD N * l])
    (hA : A.valuation (r : Ω) < 1) :
    ∃ σ : Gal(Ω/ℚ), IsFrob A r σ ∧
      ∀ x ∈ component l e ψ ν, l • x = 0 → x σ = 0 → IsTrivialAbove x r := by
  obtain ⟨v, ⟨hv : v.q = r, -⟩, -,
      h_over : ∀ A : ClosurePlace, A.valuation (r : Ω) < 1 → IsPlaceOver A v⟩ :=
    exists_rat_place_of_prime r.prop
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/ℚ), IsFrob A v.q σ := (h_over A hA).exists_isFrob Gal(Ω/ℚ)
  refine ⟨σ, by rwa [← hv], fun x hx h_tors hxσ B hB ↦ ?_⟩
  -- `B` is a conjugate `ρ • A`. The zeros of `x` form an open subgroup that contains inertia at
  -- `B` and the Frobenius element `ρ σ ρ⁻¹`, so it contains the decomposition group.
  have hBv : IsPlaceOver B v := h_over B hB
  obtain ⟨ρ, hρ⟩ := (h_over A hA).exists_smul Gal(Ω/ℚ) hBv
  have h_frob : IsFrob B v.q (ρ * σ * ρ⁻¹) := by
    rw [← hρ]
    exact hσ.conj ρ
  have h_inertia (i : Gal(Ω/ℚ)) (hi : i ∈ inertiaGroup Gal(Ω/ℚ) B) : x i = 0 := by
    obtain ⟨h_fix, h_val, -⟩ := mem_cycloGalGroup_and_valuation_eq_one hr hB hi
    have h_off_l : i ∈ inertiaAbove (placesDividing ℚ l)ᶜ :=
      ⟨v, hBv.valuation_natCast_eq_one_iff.1 h_val, B, hBv, hi⟩
    exact apply_eq_zero_of_mem_vanishingCocycles hx (.inr ⟨h_fix, .inl h_off_l⟩)
  -- `σ` fixes the `N l`-th roots of unity, so it fixes the values of `x`, which `l` kills.
  have h_conj : x (ρ * σ * ρ⁻¹) = 0 := by
    have h_fix : σ ∈ cycloGalGroup (N * l) :=
      decompGroup_le_cycloGalGroup hA hr (mem_decompGroup_of_isFrob hσ)
    have h_inv_fix : (cyclotomicPowDirichlet l e ψ σ)⁻¹.val • x ρ⁻¹ = x ρ⁻¹ :=
      (cyclotomicPowDirichlet_smul_eq_self h_fix (congrFun h_tors ρ⁻¹)).right
    rw [cocycle_conj_eq_smul (apply_mul_of_mem_vanishingCocycles hx) h_inv_fix, hxσ, smul_zero]
  exact hBv.decompGroup_le h_frob (openCocycleKer hx).isOpen' h_inertia h_conj

/-- Suppose no `m` points detect the cocycles in `component`: for every `γ : Fin m → Gal(Ω/ℚ)` some
non-zero `x` in `component` vanishes at all `γ i`. Then for every set `T` of at most `m` primes
`≡ 1 mod N l` some non-zero `z` in `component`, killed by `l`, is trivial above every prime of `T`
(it vanishes on the decomposition groups of the places above them). -/
lemma exists_ne_zero_forall_isTrivialAbove {m : ℕ}
    (h_blind : ∀ γ : Fin m → Gal(Ω/ℚ), ∃ x ∈ component l e ψ ν, (∀ i : Fin m, x (γ i) = 0) ∧ x ≠ 0)
    {T : Finset Primes} (hT : ∀ r ∈ T, r ≡ 1 [MOD N * l]) (h_card : #T ≤ m) :
    ∃ z ∈ component l e ψ ν, z ≠ 0 ∧ l • z = 0 ∧ ∀ r ∈ T, IsTrivialAbove z r := by
  -- Some `x ≠ 0` vanishes at the Frobenius elements `σ r`, `r ∈ T`, that detect triviality above
  -- `r`.
  choose place h_place using exists_place_above
  have h_detect : ∀ r : Primes, r ≡ 1 [MOD N * l] → ∃ σ : Gal(Ω/ℚ), IsFrob (place r) r σ ∧
      ∀ x ∈ component l e ψ ν, l • x = 0 → x σ = 0 → IsTrivialAbove x r :=
    fun r hr ↦ exists_isFrob_forall_isTrivialAbove hr (h_place r)
  choose! σ _hσ_frob hσ using h_detect
  obtain ⟨x, hx, hx_zero, hx_ne⟩ := h_blind fun i ↦ σ T.toList[i]!
  -- Replace `x` by its last non-zero multiple `l ^ k • x`.
  obtain ⟨k, hk, hk_succ⟩ : ∃ k : ℕ, l ^ k • x ≠ 0 ∧ l ^ (k + 1) • x = 0 :=
    exists_not_and_succ_of_not_zero_of_exists (p := fun k ↦ l ^ k • x = 0) (by simpa using hx_ne)
      ⟨ν, funext fun g ↦ nsmul_quot_eq_zero dvd_rfl (x g)⟩
  have h_tors : l • l ^ k • x = 0 := by rwa [← mul_nsmul]
  refine ⟨l ^ k • x, nsmul_mem hx _, hk, h_tors,
    fun r hr ↦ hσ r (hT r hr) _ (nsmul_mem hx _) h_tors ?_⟩
  have h_index : T.toList.idxOf r < m :=
    (List.idxOf_lt_length_iff.2 (mem_toList.2 hr)).trans_le (by rwa [length_toList])
  have hxσ : x (σ r) = 0 := by simpa [hr] using hx_zero ⟨_, h_index⟩
  simp [hxσ]

/-- Reciprocity modulo `l`. Let `a ≡ 1 mod N` be prime to `l`, with `2`, `φ (N l)` and `a ^ e - 1`
units of `O`. Let `z` in `component`, killed by `l`, be trivial above every prime of `T` but not
above a prime `r ≡ 1 mod N l`. Then a dual cocycle `y` for `cyc ^ (e + 1) ψ`, killed by `l`, that
vanishes on `inertiaOff N l (insert r T)`, vanishes on `inertiaOff N l T`. -/
lemma mem_vanishingCocycles_of_mem_insert {a m : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a)
    (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O)) (h_pow : IsUnit (a ^ e - 1 : O))
    {T : Finset Primes} {r : Primes} (hr : r ≡ 1 [MOD N * l])
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_tors : l • z = 0)
    (hzT : ∀ t ∈ T, IsTrivialAbove z t) (hzr : ¬IsTrivialAbove z r)
    {y : Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hy : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l (insert r T)))
    (hy_tors : l • y = 0) :
    y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T) := by
  -- Local constancy and the cocycle identity come from `hy`; it remains to show that `y` vanishes
  -- on the inertia groups of the places above neither `l` nor a prime of `T`.
  suffices hy_zero : ∀ τ ∈ inertiaOff N l T, y τ = 0 by
    obtain ⟨hy_const, hy_cocycle, -⟩ := hy
    exact ⟨hy_const, hy_cocycle, hy_zero⟩
  rintro τ ⟨A, ⟨h_fix, h_val, hτ⟩, hA⟩
  by_cases hAr : A.valuation (r : Ω) < 1
  · obtain ⟨σ, hσ, h_detect⟩ := exists_isFrob_forall_isTrivialAbove (e := e) (ψ := ψ) (ν := ν) hr
      hAr
    -- A place that is not above `r` lies above no prime of `insert r T`, or `z` is trivial there.
    have h_away (B : ClosurePlace) (hB : B.valuation (r : Ω) = 1) :
        (∀ t ∈ insert r T, ¬B.valuation (t : Ω) < 1) ∨
          ∀ g ∈ decompGroup Gal(Ω/ℚ) B, z g = 0 := by
      rw [or_iff_not_imp_right, forall_mem_insert]
      exact fun h_nontrivial ↦ ⟨hB.not_lt, fun t ht hBt ↦ h_nontrivial (hzT t ht B hBt)⟩
    -- `z σ ≠ 0`, since `σ` detects triviality above `r`.
    have hzσ : (2 * (a ^ e - 1) : O) • z σ ≠ 0 :=
      (h_two.mul h_pow).smul_eq_zero.ne.2 fun h_zero ↦ hzr (h_detect z hz hz_tors h_zero)
    exact reciprocity_mod_ell hla ha hAr hσ hz h_totient hr hz_tors hy (congrFun hy_tors) hτ
      h_away hzσ
  · -- `A` lies above neither `r` nor a prime of `T`, so `hy` applies.
    exact apply_eq_zero_of_mem_vanishingCocycles hy
      ⟨A, ⟨h_fix, h_val, hτ⟩, (forall_mem_insert r T _).2 ⟨hAr, hA⟩⟩

/-- Let `v_l(X) = X.factorization l`. If `l ^ (v_l(X) + 1)` divides `X ≠ 0` in `O`, then `l` is a
unit of `O`: it divides the part of `X` prime to `l`. -/
lemma isUnit_natCast_of_pow_factorization_succ_dvd (hX : X ≠ 0)
    (h_dvd : (l ^ (X.factorization l + 1) : O) ∣ X) :
    IsUnit (l : O) := by
  -- Write `X = l ^ v_l(X) * X'`; cancelling `l ^ v_l(X)` gives `l ∣ X'`, and `X'` is prime to `l`.
  nth_rw 2 [← X.ordProj_mul_ordCompl_eq_self l] at h_dvd
  have h_dvd_compl : (l : O) ∣ (ordCompl[l] X : ℕ) := by
    simpa [pow_succ, NeZero.ne, mul_dvd_mul_iff_left] using h_dvd
  exact (X.coprime_ordCompl L.out hX).cast.isUnit_of_dvd h_dvd_compl

lemma finite_component : Finite (component l e ψ ν) :=
  finite_vanishingCocycles (n := ν)
    (fun g y ↦ (cyclotomicPowDirichlet_smul_eq_self g.prop (nsmul_quot_eq_zero dvd_rfl y)).right)
    fun _ ⟨h_fix, h_inertia⟩ ↦ .inr ⟨h_fix, .inl h_inertia⟩

/-- There are finitely many cocycles for `cyc ^ e ψ` modulo `l ^ m` that are unramified off `l`
over `ℚ(ζ_N)`. -/
lemma finite_vanishingCocycles_inertiaOff_empty (m : ℕ) :
    Finite (vanishingCocycles (cyclotomicPowDirichlet l e ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅)) :=
  finite_vanishingCocycles (n := m)
    (fun g y ↦ (cyclotomicPowDirichlet_smul_eq_self g.prop (nsmul_quot_eq_zero dvd_rfl y)).left)
    fun _ ⟨h_fix, _, hv, A, hA, h_inertia⟩ ↦
      ⟨A, ⟨h_fix, hA.valuation_natCast_eq_one_iff.2 hv, h_inertia⟩, nofun⟩

/-- If `cyc ^ e ψ` is odd (value `-1` at `cmConj`) and `2` is a unit of `O`, a non-zero cocycle `z`
in `component` does not vanish on the Galois group over `ℚ(ζ_f)`, that is, this group does not lie
in the open subgroup `openCocycleKer hz` of zeros of `z`. The reason: `z` is zero at `cmConj`, where
the character of `z` has the value `-1`, and `-1 - 1 = -2` is a unit. -/
lemma not_cycloGalGroup_le_openCocycleKer_of_ne_zero (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (h_two : IsUnit (2 : O))
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_ne : z ≠ 0)
    (f : ℕ) [NeZero f] : ¬cycloGalGroup f ≤ openCocycleKer hz := by
  have h_char : ((cyclotomicPowDirichlet l e ψ)⁻¹ cmConj : O) - 1 = -2 := by norm_num [hc]
  refine not_cycloGalGroup_le_openCocycleKer hz cmConj
    (apply_eq_zero_of_mem_vanishingCocycles hz (Set.mem_insert cmConj _)) ?_ f
  rw [h_char]
  exact h_two.neg.smul_eq_zero.ne.2 hz_ne

/-- Let `cyc ^ e ψ` be odd (value `-1` at `cmConj`) and `2` a unit of `O`. There is a finite set `Q`
of primes `≡ 1 mod f` with this property. Let `y` be a cocycle for the dual character
`cyc ^ (e + 1) ψ` with values in `O / l ^ m`, unramified off `l` over `ℚ(ζ_N)` and not zero on the
Galois group over `ℚ(ζ_f)`, and let `z` be a non-zero cocycle in `component`. Then at some
Frobenius element `σ` at a place above a prime of `Q` neither `y` nor `z` vanishes. -/
lemma exists_finset_forall_exists_isFrob (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (h_two : IsUnit (2 : O)) (m f : ℕ) [NeZero f] :
    ∃ Q : Finset Primes, (∀ r ∈ Q, r ≡ 1 [MOD f]) ∧
      ∀ (y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)) (z : component l e ψ ν),
        ¬cycloGalGroup f ≤ openCocycleKer y.prop → z ≠ 0 →
          ∃ r ∈ Q, ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
            A.valuation (r : Ω) < 1 ∧ IsFrob A r σ ∧ y.val σ ≠ 0 ∧ z.val σ ≠ 0 := by
  -- Choose a prime for each pair; there are finitely many pairs.
  have h_finite_y : Finite (vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ)
      (QuotSpan (l ^ m : O)) (inertiaOff N l ∅)) := finite_vanishingCocycles_inertiaOff_empty m
  have h_finite_z : Finite (component l e ψ ν) := finite_component
  have h_pair (y : {y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ)
      (QuotSpan (l ^ m : O)) (inertiaOff N l ∅) // ¬cycloGalGroup f ≤ openCocycleKer y.prop})
      (z : {z : component l e ψ ν // z ≠ 0}) :
      ∃ q : Primes, q ≡ 1 [MOD f] ∧ ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
        A.valuation (q : Ω) < 1 ∧ IsFrob A q σ ∧ σ ∉ openCocycleKer y.val.prop ∧
          σ ∉ openCocycleKer z.val.prop :=
    exists_isFrob_notMem f y.prop (not_cycloGalGroup_le_openCocycleKer_of_ne_zero hc h_two
      z.val.prop (Subtype.coe_ne_coe.2 z.prop) f)
  choose q hq hq_frob using h_pair
  refine ⟨(Set.finite_range (uncurry q)).toFinset, fun r hr ↦ ?_, fun y z hy hz ↦ ?_⟩
  · obtain ⟨⟨y, z⟩, rfl⟩ : r ∈ Set.range (uncurry q) := (Set.Finite.mem_toFinset _).1 hr
    exact hq y z
  · have h_mem : q ⟨y, hy⟩ ⟨z, hz⟩ ∈ (Set.finite_range (uncurry q)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    exact ⟨q ⟨y, hy⟩ ⟨z, hz⟩, h_mem, hq_frob ⟨y, hy⟩ ⟨z, hz⟩⟩

omit [Fact l.Prime] [PadicIntegerRing O l] in
/-- A cocycle unramified off `l` over `ℚ(ζ_N)` vanishes on inertia above a prime `≡ 1 mod N l`. -/
lemma apply_eq_zero_of_mem_inertiaGroup {M : Type} [AddCommGroup M] [Module O M]
    {χ : Gal(Ω/ℚ) →* Oˣ} {y : Gal(Ω/ℚ) → M} (hy : y ∈ vanishingCocycles χ M (inertiaOff N l ∅))
    {r : Primes} (hr : r ≡ 1 [MOD N * l]) {A : ClosurePlace} (hA : A.valuation (r : Ω) < 1)
    {ι : Gal(Ω/ℚ)} (hι : ι ∈ inertiaGroup Gal(Ω/ℚ) A) : y ι = 0 :=
  apply_eq_zero_of_mem_vanishingCocycles hy
    ⟨A, mem_cycloGalGroup_and_valuation_eq_one hr hA hι, nofun⟩

variable (l e ψ) in
/-- A finite set `T` of primes is tight at level `m` when its primes are `≡ 1 mod N l` and every
cocycle for the dual character `cyc ^ (e + 1) ψ` with values in `O / l ^ m` that is killed by `l`
and vanishes on `inertiaOff N l T` (unramified over `ℚ(ζ_N)` off `l` and `T`) also vanishes on
`inertiaOff N l ∅` (unramified off `l`). -/
private def IsTight (m : ℕ) (T : Finset Primes) : Prop :=
  (∀ r ∈ T, r ≡ 1 [MOD N * l]) ∧
    ∀ y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l T), l • y = 0 →
        y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)

private lemma IsTight.modEq_one {m : ℕ} {T : Finset Primes} (hT : IsTight l e ψ m T) :
    ∀ r ∈ T, r ≡ 1 [MOD N * l] :=
  hT.1

/-- For a tight set `T`, a dual cocycle killed by `l` and unramified off `l` and `T` is unramified
off `l`. -/
private lemma IsTight.mem_vanishingCocycles_of_nsmul_eq_zero {m : ℕ} {T : Finset Primes}
    (hT : IsTight l e ψ m T) {y : Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hy : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T))
    (hy_tors : l • y = 0) :
    y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅) :=
  hT.2 y hy hy_tors

/-- Reciprocity keeps a set tight. Let `a ≡ 1 mod N` be prime to `l`, with `2`, `φ (N l)` and
`a ^ e - 1` units of `O`. If `T` is tight and some `z` in `component`, killed by `l`, is trivial
above every prime of `T` but not above a prime `r ≡ 1 mod N l`, then `insert r T` is tight. -/
private lemma IsTight.insert {a m : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a)
    (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O)) (h_pow : IsUnit (a ^ e - 1 : O))
    {T : Finset Primes} (hT : IsTight l e ψ m T) {r : Primes} (hr : r ≡ 1 [MOD N * l])
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_tors : l • z = 0)
    (hzT : ∀ t ∈ T, IsTrivialAbove z t) (hzr : ¬IsTrivialAbove z r) :
    IsTight l e ψ m (insert r T) := by
  refine ⟨(forall_mem_insert r T _).2 ⟨hr, hT.modEq_one⟩, fun y hy hy_tors ↦ ?_⟩
  -- By reciprocity modulo `l`, `y` is unramified off `l` and `T`.
  have hy_T : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T) :=
    mem_vanishingCocycles_of_mem_insert ha hla h_two h_totient h_pow hr hz hz_tors hzT hzr hy
      hy_tors
  exact hT.mem_vanishingCocycles_of_nsmul_eq_zero hy_T hy_tors

/-- Kolyvagin's descent. Suppose no `m` points detect the cocycles in `component l e ψ ν`; let
`a ≡ 1 mod N` be prime to `l` with `2`, `φ (N l)`, `a ^ e - 1` units. Let `κ` be a Kolyvagin system
for `cyc ^ (e + 1) ψ` in `O / l ^ m` over the primes of `Q` (all `≡ 1 mod a N l ^ m`), with
auxiliary prime `p`, zero at `γ` (`cyc ^ (e + 1) ψ (γ) - 1` a unit), and `hQ_frob` supplying
detecting Frobenius elements. If `i ≤ m` and `S ⊆ Q` has at most `i` primes with `insert p S` tight,
`l ^ i • κ S` is unramified off `l`. -/
private lemma nsmul_mem_vanishingCocycles_of_isTight {a m : ℕ} [NeZero a] (ha : a ≡ 1 [MOD N])
    (hla : l.Coprime a) (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O))
    (h_pow : IsUnit (a ^ e - 1 : O))
    (h_blind : ∀ δ : Fin m → Gal(Ω/ℚ),
      ∃ x ∈ component l e ψ ν, (∀ j : Fin m, x (δ j) = 0) ∧ x ≠ 0)
    {γ : Gal(Ω/ℚ)} (hγ_unit : IsUnit (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O))
    {Q : Finset Primes} (hQ_mod : ∀ r ∈ Q, r ≡ 1 [MOD a * (N * l ^ m)])
    (hQ_frob : ∀ (y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)) (z : component l e ψ ν),
        ¬cycloGalGroup (a * (N * l ^ m)) ≤ openCocycleKer y.prop → z ≠ 0 →
          ∃ r ∈ Q, ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
            A.valuation (r : Ω) < 1 ∧ IsFrob A r σ ∧ y.val σ ≠ 0 ∧ z.val σ ≠ 0)
    {p : Primes} {κ : Finset Primes → Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hκ : IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p Q κ) {i : ℕ} (hi : i ≤ m) :
    ∀ S ⊆ Q, #S ≤ i → IsTight l e ψ m (insert p S) →
      l ^ i • κ S ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l ∅) := by
  -- Descent on `i`, from `i = m`, where `l ^ m` kills the coefficients.
  induction hi using decreasingInduction with
  | self =>
    intro S _ _ _
    simp [show l ^ m • κ S = 0 from funext fun g ↦ nsmul_quot_eq_zero dvd_rfl (κ S g)]
  | of_succ i hi ih =>
    intro S hS h_card h_tight
    suffices h_tors : l • l ^ i • κ S = 0 from
      h_tight.mem_vanishingCocycles_of_nsmul_eq_zero (nsmul_mem (hκ.mem_vanishingCocycles S hS) _)
        h_tors
    by_contra h_ne
    -- If `y = l ^ (i + 1) • κ S` is not zero, it is not zero on the Galois group over
    -- `ℚ(ζ_{a N l ^ m})`, because `y γ = 0` and `cyc ^ (e + 1) ψ (γ) - 1` is a unit.
    let y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l ∅) :=
      ⟨l ^ (i + 1) • κ S, ih S hS h_card.step h_tight⟩
    have hy_ne : l ^ (i + 1) • κ S ≠ 0 := by rwa [← mul_nsmul] at h_ne
    have hyγ : (l ^ (i + 1) • κ S) γ = 0 := by simp [hκ.apply_eq_zero S hS]
    have hy : ¬cycloGalGroup (a * (N * l ^ m)) ≤ openCocycleKer y.prop :=
      not_cycloGalGroup_le_openCocycleKer y.prop γ hyγ (hγ_unit.smul_eq_zero.ne.2 hy_ne) _
    -- Some `w ≠ 0` in `component`, killed by `l`, is trivial above `p` and the primes of `S`.
    obtain ⟨w, hw, hw_ne, hw_tors, hw_triv⟩ := exists_ne_zero_forall_isTrivialAbove h_blind
      h_tight.modEq_one ((card_insert_le p S).trans (Nat.succ_le_of_lt (h_card.trans_lt hi)))
    -- The prime `r` of the pair `(y, w)` is new (`w` is not trivial above it); the set stays tight.
    obtain ⟨r, hrQ, A, σ, hA, hσ, hyσ, hwσ⟩ := hQ_frob y ⟨w, hw⟩ hy (Subtype.coe_ne_coe.1 hw_ne)
    have h_level : N * l ∣ N * l ^ m := mul_dvd_mul_left N (dvd_pow_self l (Nat.ne_zero_of_lt hi))
    have hr : r ≡ 1 [MOD N * l] := (hQ_mod r hrQ).of_dvd (h_level.mul_left a)
    have hwr : ¬IsTrivialAbove w r := fun h_triv ↦
      hwσ (h_triv A hA σ (mem_decompGroup_of_isFrob hσ))
    have hrS : r ∉ S := fun hrS ↦ hwr (hw_triv r (mem_insert_of_mem hrS))
    have h_tight_next : IsTight l e ψ m (insert p (insert r S)) := by
      rw [insert_comm]
      exact h_tight.insert ha hla h_two h_totient h_pow hr hw hw_tors hw_triv hwr
    have h_next : l ^ (i + 1) • κ (insert r S) ∈ vanishingCocycles
        (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O)) (inertiaOff N l ∅) :=
      ih _ (insert_subset hrQ hS) ((card_insert_le r S).trans (Nat.succ_le_succ h_card))
        h_tight_next
    -- Hence `y σ = l ^ (i + 1) • κ (insert r S) ι = 0`, against the choice of `σ`.
    obtain ⟨ι, hι, h_eq⟩ := hκ.exists_mem_inertiaGroup_eq S hS r hrQ hrS A σ hσ hA
    refine hyσ ?_
    calc l ^ (i + 1) • κ S σ = (l ^ (i + 1) • κ (insert r S)) ι := by rw [← h_eq, Pi.smul_apply]
      _ = 0 := apply_eq_zero_of_mem_inertiaGroup h_next hr hA hι

/-- The Kolyvagin–Rubin bound, from the Euler system of Gauss sums. Let `X ≠ 0` satisfy
`IsStickelbergerBound N e X`, a divisibility for each prime plus a congruence for the Stickelberger
sums. Let `cyc ^ e ψ` be odd (value `-1` at `cmConj`), `e ≠ 0` and `l > N + e + 3`. Then there are
`v_l(X) + 1` elements `γ i` of the Galois group, where `v_l(X) = X.factorization l`, such that a
cocycle in `component l e ψ ν` vanishing at all of them is zero. That space consists of cocycles
`Gal(Ω/ℚ) → O/l^ν` for `(cyc^e ψ)⁻¹` under local conditions.

It is used instead of the Iwasawa main conjecture proved by Mazur and Wiles: for l > N + e + 3 it
bounds, at finite level, the number of Galois elements needed to detect the cocycles. -/
lemma exists_detecting_points_component (h_bound : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0) (hX : X ≠ 0)
    (hl : N + e + 3 < l) :
    ∃ γ : Fin (X.factorization l + 1) → Gal(Ω/ℚ),
      ∀ x ∈ component l e ψ ν, (∀ i : Fin (X.factorization l + 1), x (γ i) = 0) → x = 0 := by
  -- Suppose no `m = v_l(X) + 1` points detect the cocycles. Then for any `m` primes `≡ 1 mod N l`
  -- some non-zero cocycle killed by `l` is trivial above all of them. By reciprocity this bounds
  -- the ramification of Kolyvagin's cocycles `κ S`; by descent `κ ∅` is unramified at `p`, so that
  -- `l ^ m ∣ X` in `O`.
  by_contra! h_blind
  set m : ℕ := X.factorization l + 1
  have h_two : IsUnit (2 : O) := isUnit_two_of_two_lt (by lia)
  have h_totient : IsUnit (φ (N * l) : O) := isUnit_totient_mul (by lia)
  obtain ⟨a, ha, hla, h_pow, h_pow_succ⟩ :=
    exists_modEq_one_coprime_isUnit_pow_sub_one (O := O) he_ne_zero hl
  have ha_ne_zero : NeZero a := ⟨ne_zero_of_coprime hla⟩
  have h_level : N * l ∣ N * l ^ m := mul_dvd_mul_left N (dvd_pow_self l (NeZero.ne m))
  -- At `γ` the dual character has the value `a ^ (e + 1)`.
  obtain ⟨P, hP⟩ := exists_place_above ⟨l, L.out⟩
  obtain ⟨γ, -, hγ⟩ := exists_inertia_cyclotomicPowDirichlet_eq (ψ := ψ) hla ha hP (e + 1)
  have hγ_unit : IsUnit (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) := by rwa [hγ]
  obtain ⟨Q, hQ_mod, hQ_frob⟩ :=
    exists_finset_forall_exists_isFrob (ν := ν) hc h_two m (a * (N * l ^ m))
  -- Choose `z ≠ 0` killed by `l`, and a prime `p ≡ 1` modulo `N l ^ m` and all of `Q` at which `z`
  -- is not trivial.
  obtain ⟨z, hz, hz_ne, hz_tors, -⟩ :=
    exists_ne_zero_forall_isTrivialAbove h_blind (T := ∅) (by simp) bot_le
  have h_prod_ne_zero : NeZero (∏ r ∈ Q, (r : ℕ)) := NeZero.of_pos (Q.prod_pos fun r _ ↦ r.prop.pos)
  have hz_visible : ¬cycloGalGroup (N * l ^ m * ∏ r ∈ Q, (r : ℕ)) ≤ openCocycleKer hz :=
    not_cycloGalGroup_le_openCocycleKer_of_ne_zero hc h_two hz hz_ne _
  obtain ⟨p, hp : p ≡ 1 [MOD N * l ^ m * ∏ r ∈ Q, (r : ℕ)], B, τ, hB : B.valuation (p : Ω) < 1,
      hτ : IsFrob B p τ, hzτ : z τ ≠ 0, -⟩ :=
    exists_isFrob_notMem _ hz_visible hz_visible
  have hp_split : p ≡ 1 [MOD N * l] := hp.of_dvd (h_level.mul_right _)
  have h_tight_empty : IsTight l e ψ m ∅ := ⟨by simp, fun y hy _hy_tors ↦ hy⟩
  have hp_tight : IsTight l e ψ m (insert p ∅) :=
    h_tight_empty.insert ha hla h_two h_totient h_pow hp_split hz hz_tors (by simp)
      fun h_triv ↦ hzτ (h_triv B hB τ (mem_decompGroup_of_isFrob hτ))
  -- Kolyvagin's cocycles `κ S` for `S ⊆ Q`; if `κ ∅` is unramified at `B`, then
  -- `cyc ^ (e + 1) ψ (γ) - 1` kills the Stickelberger sum (`h_value`).
  obtain ⟨κ, hκ : IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p Q κ, h_value⟩ :=
    exists_isKolyvaginSystem (ψ := ψ) e a γ hQ_mod hp hB
  -- By descent down to `i = 0`, `κ ∅` is unramified off `l`, so it kills inertia at `B`.
  have h_κ_mem : κ ∅ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅) := by
    simpa using nsmul_mem_vanishingCocycles_of_isTight ha hla h_two h_totient h_pow h_blind
      hγ_unit hQ_mod hQ_frob hκ (zero_le m) ∅ (empty_subset Q) le_rfl hp_tight
  have h_inertia (ι : Gal(Ω/ℚ)) (hι : ι ∈ inertiaGroup Gal(Ω/ℚ) B) : κ ∅ ι = 0 :=
    apply_eq_zero_of_mem_inertiaGroup h_κ_mem hp_split hB hι
  -- So the Stickelberger sum is `0` modulo `l ^ m`, and `l ^ m ∣ X`.
  have h_sum_zero : ((∑ u : (ZMod (N * l ^ m))ˣ, floorDiff a (ofZMod (N * l ^ m) u) *
      ((u : ZMod (N * l ^ m)).val ^ e * ψ (u : ZMod (N * l ^ m)).val) : O) :
        QuotSpan (l ^ m : O)) = 0 :=
    hγ_unit.smul_eq_zero.1 (h_value h_inertia)
  have h_dvd_mul : (l ^ m : O) ∣ (a ^ (e + 1) - 1) * X := by
    obtain ⟨c, h_eq⟩ := sum_floorDiff_dvd h_bound hc he_ne_zero m ha hla
    simpa only [h_sum_zero, zero_mul, eq_zero_iff_dvd] using h_eq
  have h_dvd : (l ^ m : O) ∣ X := h_pow_succ.dvd_mul_left.1 h_dvd_mul
  -- Then `l` is a unit of `O`, and a unit kills no `z ≠ 0`.
  have hl_unit : IsUnit (l : O) := isUnit_natCast_of_pow_factorization_succ_dvd hX h_dvd
  exact hz_ne (hl_unit.smul_eq_zero.1 (by rwa [Nat.cast_smul_eq_nsmul]))

end ComponentBound

end New.OddPart

end GrhPort0

-- Lib.Cyclotomic.OddSha
section GrhPort1

/-!
# Detecting unramified cocycles and a uniform bound for a model of the odd part of Ш

Let E be a number field inside ℚ(μ_N) and let l be a prime. Polynomially many elements of the
absolute Galois group of E detect the locally constant cocycles of a Tate twist that take values in
O / lⁿ and are unramified outside l. For a CM field E inside ℚ(μ_N), this gives one integer X of
explicit size whose valuation bounds the length of a module of odd cocycles at every prime l.

## Overview of this theory

For a CM field `E` inside `ℚ(μ_N)`, and `O` the integers of a finite extension of `ℚ_ℓ` with enough
roots of unity for the characters mod `N`, `New.Selmer.shaOdd` is a module of cocycles of `Gal(Ω/E)`
with values in `O/ℓⁿ(-e)`, modelled on the odd part of `Ш¹(E, O/ℓⁿ(-e))`; no comparison with `Ш¹` is
proved. For `e = 0` it consists of the everywhere unramified homomorphisms. Here `ℓ` is a prime and
`e, n ≥ 0`.

* `New.exists_length_shaOdd_le`: for each `t ≥ 0` there is an integer `X`, depending on `E`, `N` and
  `t`, with `0 < X ≤ 2^(4T²⁷) h_E`. Here `T = N + t + 3` and `h_E` is the class number of `E`. The
  length of `New.Selmer.shaOdd` over `O` is at most `v_O(X)` for all `ℓ`, `O`, `n` and all `e < t`.

No equality of characteristic ideals (the main conjecture of Mazur and Wiles) is proved.

Proof outline: 1. `Voronoi`: `New.OddPart.exists_isStickelbergerBound` gives, for `e ≥ 1`, an
integer `0 < X ≤ 2^((N+e+3)⁶)` satisfying `New.OddPart.IsStickelbergerBound N e X`. This is a
bounded divisibility of twisted Stickelberger sums.

2. `Stickelberger`: `New.OddPart.exists_isJacobiFamily` fixes a prime `p`, a place `B` above `p` and
   any `c ∈ ℕ`. It builds a map `J` from `ℚ/ℤ` to units, a variant of Jacobi sums. For `p ≡ 1 mod M`
   and `Mx = 0`, `J(x)` is a unit at places not above `p`. It has absolute value one in every
   complex embedding. Its order at `B` is `New.OddPart.floorDiff c x`. It also satisfies Galois and
   product relations.
3. `Kolyvagin.DerivativeCocycles`: `New.OddPart.exists_isKolyvaginSystem` builds
   `cyc^(e+1)ψ`-cocycles `κ_S : G_ℚ → O/ℓⁿ`. Here `cyc` is the `ℓ`-adic cyclotomic character and `ψ`
   a Dirichlet character mod `N`. The sets `S` range over subsets of a finite set `P` of primes
   `≡ 1 mod cNℓⁿ`, and `p ≡ 1 mod Nℓⁿ∏P`. For `q ∈ P ∖ S` and a place `A` above `q`, the value of
   `κ_S` at a Frobenius at `A` is a value of `κ_{S∪{q}}` on inertia at `A`.
4. `Kolyvagin.ReciprocityComponentBounds`: take `e ≥ 1` and `cycᵉψ` odd. Then `4X²` kills
   `New.OddPart.component`, a set of cocycles `G_ℚ → O/ℓ^ν` attached to `cycᵉψ`
   (`New.OddPart.nsmul_component_eq_zero`, an analogue of Stickelberger's theorem). If moreover
   `ℓ > N + e + 3`, there are `v_ℓ(X) + 1` elements of `G_ℚ` with the following property: a cocycle
   in the component vanishing at all of them is zero
   (`New.OddPart.exists_detecting_points_component`).
5. `OddSha`: for `e > 0`, the group is split by characters `ψ`, and step 4 gives an integer killing
   `New.Selmer.shaOdd`. A bounded number of suitable elements of `G_E` suffice to test whether a
   cocycle is zero. For small `ℓ` this uses ray classes, and for large `ℓ` it uses step 4. Together
   these bound the length. For `e = 0`, the class number `h_E` serves.

## Main definitions and results

* `New.OddPart.exists_detecting_points_cocycles`: the detecting set and the bound on its size.
* `New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound`: an integer that kills
  `New.Selmer.shaOdd` for e ≠ 0, at every prime l.
* `New.OddPart.length_shaOdd_le_of_le_sq`, `New.OddPart.length_shaOdd_le_of_sq_lt`: the bounds on
  the length for small and for large primes l.

Notions from other files:
* `Ω`: the fixed algebraic closure of ℚ; `Gal(Ω/E)` is its group of automorphisms
  over `E`, the absolute Galois group of `E`.
* `New.Selmer.tateTwist`: the rank-one representation O(−e), the character cyc^{−e} with values in
  O, as 1 × 1 matrices.
* `New.conjGal`: the endomorphism g ↦ c g c of Gal(Ω / E), where c is `New.cmConj`, the complex
  conjugation fixed in Gal(Ω / ℚ); a cocycle z is odd if z (c g c) = -z g.

## Relation to the literature

For large `l` a bound of this kind follows from the Iwasawa main conjecture of Mazur and Wiles; only
an upper bound for the length at finite level, by an integer of explicit size, is proved here. One
non-zero integer serves at all primes, 2 included; small primes are handled by a crude count of
generators of the ray class group. Source: B. Mazur, A. Wiles, Class fields of abelian extensions of
Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42 (1992), Thm 3.2.
-/

/-! ## Few Galois elements detecting unramified cocycles -/

section DetectingPoints

open New NumberField IsCyclotomicExtension.Rat Selmer Ideal NeZero Nat Function
  IsDedekindDomain.HeightOneSpectrum

/-- A number field `K` has at most `[K : ℚ]` places above a prime `l`. -/
lemma New.ncard_placesDividing_le_finrank (K : Type) [Field K] [EmbeddedNumberField K] (l : ℕ)
    [ThePrime l] : (placesDividing K l).ncard ≤ Module.finrank ℚ K := by
  have hl : span {(l : ℤ)} ≠ ⊥ := by simp [NeZero.ne l]
  grw [← ncard_primesOver_le_finrank (span {(l : ℤ)})]
  refine (Set.ncard_congr' (.trans (.subtypeEquivRight fun P ↦ ?_) (equivPrimesOver _ hl))).le
  simp [placesDividing, map_span]

/-- For `K = ℚ(μ_M)`, the class number times the index of the ideles that are `M`-th powers above
the prime `l` is at most `2 ^ (M³ + 5 M² + M)`. -/
lemma New.OddPart.classNumber_mul_index_idelesPowAt_le (M l : ℕ) [NeZero M] [ThePrime l] :
    classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index ≤
      2 ^ (M ^ 3 + 5 * M ^ 2 + M) := by
  -- With `d = [K : ℚ] ≤ M`, `|disc K| ≤ M ^ d` and `M ≤ 2 ^ M`, the bounds `classNumber_le` and
  -- `index_idelesPowAt_ne_zero_and_le` become powers of `2`.
  set K : IntermediateField ℚ Ω := cycloField M
  have hM_le : M ≤ 2 ^ M := M.lt_two_pow_self.le
  have h_one : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have h_deg : Module.finrank ℚ K ≤ M := by grw [finrank M, totient_le]
  have h_discr : (discr K).natAbs ≤ (2 ^ M) ^ M := by
    grw [natAbs_discr M, Nat.div_le_self, ← finrank M K]
    exact (Nat.pow_le_pow_left hM_le _).trans (Nat.pow_le_pow_right h_one h_deg)
  have h_class : classNumber K ≤ (2 ^ M * (2 ^ M) ^ M) ^ (M + 1) := by
    grw [classNumber_le K, h_discr, pow_le_pow_right₀ one_le_two h_deg]
    exact Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ h_deg)
  have h_index : (idelesPowAt (placesDividing K l) M).index ≤ (2 ^ M) ^ (2 * M + M) := by
    refine (index_idelesPowAt_ne_zero_and_le M (placesDividing K l)).right.trans
      ((Nat.pow_le_pow_left hM_le _).trans (Nat.pow_le_pow_right h_one ?_))
    linarith [ncard_placesDividing_le_finrank K l, h_deg]
  calc classNumber K * (idelesPowAt (placesDividing K l) M).index
      ≤ (2 ^ M * (2 ^ M) ^ M) ^ (M + 1) * (2 ^ M) ^ (2 * M + M) := Nat.mul_le_mul h_class h_index
    _ = 2 ^ (M ^ 3 + 5 * M ^ 2 + M) := by ring

/-- The count of detecting points: let `M = N l²` with `2 < M`, `N ≤ y` and `l ≤ y ^ 2`. If
`c ≤ M ^ 3 + 5 M ^ 2 + M`, then `φ(M) + c ≤ y ^ 20`. -/
private lemma totient_add_le_pow_twenty {N l y c : ℕ} (hNy : N ≤ y) (hly : l ≤ y ^ 2)
    (hM_gt : 2 < N * l ^ 2) (hc : c ≤ (N * l ^ 2) ^ 3 + 5 * (N * l ^ 2) ^ 2 + N * l ^ 2) :
    φ (N * l ^ 2) + c ≤ y ^ 20 := by
  set M : ℕ := N * l ^ 2 with hM
  have hMy : M ≤ y ^ 5 := by grw [hM, hNy, hly, ← pow_mul, ← _root_.pow_succ']
  calc φ M + c ≤ M + (M ^ 3 + 5 * M ^ 2 + M) := Nat.add_le_add (totient_le M) hc
    -- `M³ + 5 M² + 2 M ≤ M⁴` for `M ≥ 3`
    _ ≤ M ^ 4 := by nlinarith [(M ^ 3).zero_le, (M ^ 2).zero_le]
    _ ≤ (y ^ 5) ^ 4 := Nat.pow_le_pow_left hMy 4
    _ = y ^ 20 := by ring

/-- Let `K = ℚ(μ_M)` and `l` a prime. A finite family of integers `m i ≥ 2` whose product divides
the class number of `K` times the index of the ideles that are `M`-th powers above `l` has at
most `M ^ 3 + 5 M ^ 2 + M` members, since `2 ^ card ι ≤ ∏ m i`. -/
private lemma card_le_of_prod_dvd_classNumber_mul_index {M l : ℕ} [NeZero M] [ThePrime l]
    {ι : Type} [Fintype ι] {m : ι → ℕ} (hm : ∀ i : ι, 2 ≤ m i)
    (h_dvd : ∏ i : ι, m i ∣
      classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index) :
    Fintype.card ι ≤ M ^ 3 + 5 * M ^ 2 + M := by
  refine (Nat.pow_le_pow_iff_right one_lt_two).mp ?_
  calc 2 ^ Fintype.card ι ≤ ∏ i, m i := Finset.pow_card_le_prod Finset.univ m 2 fun i _ ↦ hm i
    _ ≤ classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index :=
      Nat.le_of_dvd (Nat.mul_pos (classNumber_pos _)
        (index_idelesPowAt_ne_zero_and_le M _).left.bot_lt) h_dvd
    _ ≤ 2 ^ (M ^ 3 + 5 * M ^ 2 + M) := OddPart.classNumber_mul_index_idelesPowAt_le M l

open Matrix.Module in
/-- An element of `Gal(Ω/E)` with the same `l`-adic cyclotomic character as some `x` fixing `μ_M`
acts trivially, in the twist `tateTwist l E O e`, on the vectors over `O / lⁿ` killed by `M`. -/
private lemma tateTwist_smul_eq_self_of_nsmul_eq_zero {E : Type} [Field E]
    [EmbeddedNumberField E] {l M : ℕ} [NeZero M] [ThePrime l] {O : Type} [CommRing O]
    [PadicIntegerRing O l] {n e : ℕ} {h : Gal(Ω/E)} (x : cycloGalGroup M)
    (h_char : cyclotomicChar Ω l h = cyclotomicChar Ω l (x : Gal(Ω/ℚ)))
    {a : Unit → QuotSpan (l ^ n : O)} (ha : M • a = 0) :
    tateTwist l E O e h • a = a := by
  have h_fix : (cyclotomicPowDirichlet l e (1 : DirichletCharacter O 1)
      ((x⁻¹ : cycloGalGroup M) : Gal(Ω/ℚ))).val • a = a :=
    (OddPart.cyclotomicPowDirichlet_smul_eq_self (O := O) (ψ := 1)
      (cyclotomicCharMod_eq_one_of_dvd (one_mul M).dvd x⁻¹.prop) ha).left
  -- The twist at `h` is the value of `cyc ^ e` at `x⁻¹`.
  -- Without `-map_inv` the factor of the trivial character is left as an inverse.
  simpa [cyclotomicPowDirichlet, tateTwist, cyclotomicInv, h_char,
    map_inv (cyclotomicChar Ω l), -map_inv] using h_fix

/-- If a place `v` of an intermediate field `K` of `Ω/ℚ` is prime to `l`, then so is some place of
`E` lying under the chosen valuation subring `placeOver v` of `Ω`. -/
private lemma exists_notMem_placesDividing_isPlaceOver (E : Type) [Field E]
    [EmbeddedNumberField E] {l : ℕ} [ThePrime l] {K : IntermediateField ℚ Ω} [NumberField K]
    {v : FinPlace K} (hv : v ∉ placesDividing K l) :
    ∃ w : FinPlace E, w ∉ placesDividing E l ∧ IsPlaceOver (placeOver v) w := by
  have hv_over : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
  obtain ⟨w, hw, -⟩ := (hv_over.isPlaceOver_below (K := ℚ)).exists_above (L := E)
  exact ⟨w, fun h_mem ↦ hv
    (hv_over.valuation_natCast_lt_one_iff.mp (hw.valuation_natCast_lt_one_iff.mpr h_mem)), hw⟩

/-- Few points detect unramified cocycles. Let `E` be a number field whose image in the algebraic
closure `Ω` lies in `ℚ(μ_N)` (`h_sub`), and `l` a prime. There is a finite set `s` in `Gal(Ω/E)`
with (a) `#s ≤ y ^ 20` whenever `N ≤ y` and `l ≤ y ^ 2`; (b) for all `O` (the integers of a finite
extension of `ℚ_l`), `n`, `e`, a cocycle `z` in `selmerModule (tateTwist l E O e) (placesDividing E
l) ∅ (O / lⁿ)` (locally constant, for the character `cyc⁻ᵉ`, unramified off `l`) that vanishes on
`s` is zero.

This is a cocycle analogue, with the crude bound `y ^ 20`, of the class field theory bound on the
number of generators of the Galois group of the maximal pro-`l` extension unramified outside `l`. -/
lemma New.OddPart.exists_detecting_points_cocycles {N : ℕ} {E : Type} [NeZero N] [Field E]
    [EmbeddedNumberField E] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (l : ℕ)
    [ThePrime l] :
    ∃ s : Finset Gal(Ω/E),
      -- (a)
      (∀ y : ℕ, N ≤ y → l ≤ y ^ 2 → s.card ≤ y ^ 20) ∧
      -- (b)
      ∀ {O : Type} [CommRing O] [PadicIntegerRing O l] {n e : ℕ},
        ∀ z ∈ selmerModule (tateTwist l E O e) (placesDividing E l) ∅ (QuotSpan (l ^ n : O)),
          (∀ g ∈ s, z g = 0) → z = 0 := by
  classical
  -- Put `M = N l²`, `K = ℚ(μ_M)`. The points are representatives of the cosets of `G_K` in `G_E`
  -- and the points of `exists_detecting_points_hom` for `K`. If `M • z = 0`, then `G_K` acts
  -- trivially on the values of `z`, so `z` is a homomorphism on `G_K` and
  -- `exists_detecting_points_hom` applies. That `M • z = 0` comes from an induction on the power
  -- of `l` that kills `z`, as `l ∣ M`.
  set M : ℕ := N * l ^ 2 with hM
  -- the inclusion `r : G_K → G_E` (`E ⊆ ℚ(μ_N) ⊆ K`)
  have h_fix (g : cycloGalGroup M) : cyclotomicCharMod Ω N (g : Gal(Ω/ℚ)) = 1 :=
    cyclotomicCharMod_eq_one_of_dvd ⟨l ^ 2, hM⟩ g.prop
  let r (g : cycloGalGroup M) : Gal(Ω/E) :=
    { (g : Gal(Ω/ℚ)) with commutes' := fun x ↦ h_sub x ⟨g, h_fix g⟩ }
  let K : IntermediateField ℚ Ω := cycloField M
  have hM_gt : 2 < M := by nlinarith [pos N, (Fact.out : 1 < l)]
  have hK_complex : IsTotallyComplex K := isTotallyComplex K hM_gt

  obtain ⟨ι, _, b, m, hm, h_dvd, h_detect⟩ := exists_detecting_points_hom (cycloGalGroup M)
    (placesDividing K l) M (index_idelesPowAt_ne_zero_and_le M (placesDividing K l)).left
  -- `G_K` is the kernel of `cyclotomicCharMod` on `G_E`, so a section of it gives coset
  -- representatives
  let f : Gal(Ω/E) →* (ZMod M)ˣ := cyclotomicCharMod Ω M
  refine ⟨.image (Sum.elim (invFun f) (r ∘ b)) .univ,
    fun y hNy hly ↦ Finset.card_image_le.trans ?_, ?_⟩
  · -- There are at most `φ(M)` cosets, and few points of `exists_detecting_points_hom`.
    have h_card : Fintype.card ι ≤ M ^ 3 + 5 * M ^ 2 + M :=
      card_le_of_prod_dvd_classNumber_mul_index hm h_dvd
    calc (Finset.univ : Finset ((ZMod M)ˣ ⊕ ι)).card = φ M + Fintype.card ι := by simp
      _ ≤ y ^ 20 := totient_add_le_pow_twenty hNy hly hM_gt h_card
  intro O _ _ n e z hz h_zero
  obtain ⟨k, hk⟩ : ∃ k : ℕ, l ^ k • z = 0 :=
    ⟨n, funext₂ fun g i ↦ nsmul_quot_eq_zero dvd_rfl (z g i)⟩
  induction k generalizing z with
  | zero => simpa using hk
  | succ k ih =>
    -- `M • z` is killed by `l ^ k` and vanishes at the points, so it is `0`
    have h_eq : l ^ k * M = N * l * l ^ (k + 1) := by ring
    have h_kill : l ^ k • M • z = 0 := by rw [smul_smul, h_eq, mul_smul, hk, smul_zero]
    have hMz : M • z = 0 := ih _ (nsmul_mem hz M) (fun g hg ↦ by simp [h_zero g hg]) h_kill
    obtain ⟨h_coc, h_unr, -, h_lc⟩ := mem_selmerModule_iff.mp hz
    -- on `G_K` the twist acts trivially on elements killed by `M`
    have h_add (x : cycloGalGroup M) (g : Gal(Ω/E)) : z (r x * g) = z (r x) + z g := by
      rw [h_coc, tateTwist_smul_eq_self_of_nsmul_eq_zero (h := r x) x rfl (congrFun hMz g)]
    -- an inertia group of `K` away from `l` lies in an inertia group of `E` away from `l`
    have h_unr' (v : FinPlace K) (hv : v ∉ placesDividing K l) (g : cycloGalGroup M)
        (hg : g ∈ inertiaGroup (cycloGalGroup M) (placeOver v)) : z (r g) = 0 := by
      obtain ⟨w, hw_notMem, hw⟩ := exists_notMem_placesDividing_isPlaceOver E hv
      exact h_unr _ ⟨w, hw_notMem, _, hw, hg⟩
    -- so `z` vanishes on `G_K`, by `exists_detecting_points_hom`
    have h_hom : IsUnramifiedTorsionHom (placesDividing K l) M (z ∘ r) :=
      { isLocallyConstant := h_lc.comp_continuous (continuous_of_equivariant_emb 1 fun _ _ ↦ rfl)
        map_mul := fun x g ↦ h_add x (r g)
        nsmul_eq_zero := fun g ↦ congrFun hMz (r g)
        unramified := h_unr' }
    have h_res : z ∘ r = 0 := (h_detect h_hom).right fun i ↦ h_zero _ (by simp)
    -- write `g = x * c` with `c` the representative of its coset and `x ∈ G_K`
    ext1 g
    let c : Gal(Ω/E) := invFun f (f g)
    have h_fc : f g = f c := by simp [c, invFun_eq]
    let x : cycloGalGroup M := ⟨(g / c).restrictScalars ℚ, f.div_mem_ker_iff.mpr h_fc⟩
    have hz_x : z (r x) = 0 := congrFun h_res x
    have hz_c : z c = 0 := h_zero c (by simp [c])
    calc z g = z (r x * c) := congrArg z (div_mul_cancel g c).symm
      _ = z (r x) + z c := h_add x c
      _ = 0 := by rw [hz_x, hz_c, add_zero]

open Matrix.Module in
/-- Few points in the kernel of the cyclotomic character detect. Let `E ⊆ ℚ(μ_N)` be a number
field, `l` a prime, and let `g₀` generate the absolute Galois group of `E` modulo the kernel of the
`l`-adic cyclotomic character. There is a finite set `s` of points such that (a) they lie in that
kernel; (b) their number is at most `y ^ 20` whenever `N ≤ y` and `l ≤ y ^ 2`; (c) a locally
constant cocycle with values in `O/l ^ n` twisted by `tateTwist l E O e`, unramified off `l`, that
vanishes at `g₀` and on `s` is zero. The same points serve for all `O`, `n` and `e`. -/
lemma New.OddPart.exists_detecting_points_mem_ker {N : ℕ} {E : Type} [NeZero N] [Field E]
    [EmbeddedNumberField E] (hE : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (l : ℕ) [ThePrime l]
    {g₀ : Gal(Ω/E)} (hg₀ : (cyclotomicChar Ω l).IsGeneratorModKer g₀) :
    ∃ s : Finset Gal(Ω/E),
      (∀ g ∈ s, cyclotomicChar Ω l g = 1) ∧
      (∀ y : ℕ, N ≤ y → l ≤ y ^ 2 → s.card ≤ y ^ 20) ∧
      ∀ {O : Type} [CommRing O] [PadicIntegerRing O l] {n e : ℕ},
        ∀ z ∈ selmerModule (tateTwist l E O e) (placesDividing E l) ∅ (QuotSpan (l ^ n : O)),
          z g₀ = 0 → (∀ g ∈ s, z g = 0) → z = 0 := by
  classical
  -- Write each point `p` of `exists_detecting_points_cocycles` as `h p * q p`, with `h p` in the
  -- kernel and `q p` in the closure of the powers of `g₀`, and keep the `h p`.
  obtain ⟨s, h_card, h_detect⟩ := exists_detecting_points_cocycles hE l
  choose h hh q hq hp using hg₀.exists_mul_eq
    (isClosed_singleton.preimage (continuous_cyclotomicChar l))
  refine ⟨s.image h, by simpa using fun p _ ↦ hh p,
    fun y hNy hly ↦ Finset.card_image_le.trans (h_card y hNy hly), ?_⟩
  intro O _ _ n e z hz hz₀ h_zero
  obtain ⟨h_coc, -, -, h_lc⟩ := mem_selmerModule_iff.1 hz
  -- The zeros of `z` form a closed subgroup that contains `g₀`, hence the `q p`, and the `h p`.
  let Z : Subgroup Gal(Ω/E) := cocycleKer (tateTwist l E O e) h_coc
  have h_le : (Subgroup.zpowers g₀).topologicalClosure ≤ Z :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hz₀) (h_lc.isClosed_fiber 0)
  refine h_detect z hz fun p hp_mem ↦ ?_
  rw [← hp p]
  exact Z.mul_mem (h_zero _ (Finset.mem_image_of_mem h hp_mem)) (h_le (hq p))

end DetectingPoints

/-!
## A uniform explicit bound on a model of the odd part of Ш for CM subfields of ℚ(μ_N)

For e = 0 the class number serves. For e > 0 a cocycle is split into components over ℚ by characters
mod N. The odd components are killed by an integer of Stickelberger type, and few points detect the
cocycle.

Conventions: `New.Selmer.shaOdd` is the module of locally constant cocycles that are unramified
outside l, vanish on `New.Selmer.shaLocalSet` above l and, for e ≠ 0, are odd.
`New.cyclotomicPowDirichlet l e ψ` is the character cyc ^ e · ψ of Gal(Ω / ℚ).
`New.OddPart.component` is the module of cocycles for its inverse with the matching local
conditions.
-/

section OddShaBound

open Module IsDiscreteValuationRing New OddPart Selmer Fintype Finset DirichletCharacter NeZero Nat
  MulAut NumberField Pointwise Function

/-- The case `e = 0`. Let `E` be a CM number field, `l` a prime, `O` a ring with
`PadicIntegerRing O l` (the integer ring of a finite extension of `ℚ_l`) and `n : ℕ`. The module
`shaOdd l E O 0 n` consists of the continuous homomorphisms `Gal(Ω/E) → O / lⁿ` that are unramified
at every place. Its length over `O` is at most `addVal O (classNumber E)`, the valuation in `O` of
the class number of `E`. -/
lemma New.length_shaOdd_zero_le_addVal_classNumber (E : Type) [Field E] [NumberField E]
    [IsCMField E]
    [Algebra E Ω] (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (n : ℕ) :
    length O (shaOdd l E O 0 n) ≤ addVal O (classNumber E) := by
  -- `exists_detecting_points_hom` with `S = ∅` gives points `p i` and integers `m i` whose product
  -- divides the class number, such that every unramified homomorphism `z` has `m i • z (p i) = 0`
  -- and is zero if it vanishes at all `p i`.
  obtain ⟨ι, _, p, m, -, h_dvd, h_detect⟩ :=
    exists_detecting_points_hom Gal(Ω/E) (∅ : Set (FinPlace E)) 0 (by simp [iInf_of_isEmpty])
  have h_pts (z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)) (hz : z ∈ shaOdd l E O 0 n) :
      (∀ i, m i • z (p i) = 0) ∧ ((∀ i, z (p i) = 0) → z = 0) := by
    obtain ⟨h_above, -, h_selmer⟩ := mem_shaOdd.mp hz
    obtain ⟨h_cocycle, h_unram, -, h_loc⟩ := mem_selmerModule_iff.mp h_selmer
    refine h_detect
      { isLocallyConstant := h_loc
        map_mul := by simpa [tateTwist] using h_cocycle
        nsmul_eq_zero := fun g ↦ zero_smul ℕ (z g)
        unramified := fun v _ g hg ↦ ?_ }
    -- `z` kills inertia above `l` by the local condition, and elsewhere as it is unramified.
    by_cases hl : v ∈ placesDividing E l
    · exact h_above g ⟨_, v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hl, hg⟩
    · exact h_unram g ⟨v, hl, _, v.isPlaceOver_placeOver, hg⟩
  calc length O (shaOdd l E O 0 n) ≤ addVal O (∏ i, m i : ℕ) :=
      length_le_of_detecting_points (LinearEquiv.funUnique Unit O _)
        (fun z hz ↦ (h_pts z hz).left) fun z hz ↦ (h_pts z hz).right
    _ ≤ addVal O (classNumber E) :=
      addVal_le_iff_dvd.mpr (Nat.cast_dvd_cast (by simpa [iInf_of_isEmpty] using h_dvd))

/-- The last step of splitting by characters. Let `x` be odd: `x (conjGal g) = -x g`, where
`conjGal g = c g c` for the complex conjugation `c`. Let finitely many maps `z ψ` satisfy
`∑ ψ, z ψ (ι h) = φ(N) x (conjGal h) - φ(N) x h` for all `h`, `z ψ (ι (conjGal g)) = z ψ (ι g)`, and
`conjGal (conjGal g) = g`. Then `4 φ(N)` kills `x`. -/
private lemma four_mul_totient_smul_eq_zero_of_sum_eq {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] {N l n : ℕ} {O : Type} [CommRing O]
    {x : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)} (hx_odd : ∀ g : Gal(Ω/E), x (conjGal g) = -x g)
    {ι : Gal(Ω/E) → Gal(Ω/ℚ)} {Ψ : Type} [Fintype Ψ] {z : Ψ → Gal(Ω/ℚ) → QuotSpan (l ^ n : O)}
    (h_sum : ∀ h : Gal(Ω/E), ∑ ψ : Ψ, z ψ (ι h) =
      ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x (conjGal h) () -
        ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x h ())
    (h_even : ∀ (ψ : Ψ) (g : Gal(Ω/E)), z ψ (ι (conjGal g)) = z ψ (ι g))
    (h_conj_conj : ∀ g : Gal(Ω/E), conjGal (conjGal g) = g) :
    (4 * φ N) • x = 0 := by
  ext g u
  -- Compare `g` with `c = conjGal g`: `φ(N) (x c - x g) = φ(N) (x g - x c)`, and `x c = -x g`.
  have hx_sum : x g () + x (conjGal g) () = 0 := by rw [hx_odd g, Pi.neg_apply, add_neg_cancel]
  have h_even_sum : ∑ ψ : Ψ, z ψ (ι (conjGal g)) = ∑ ψ : Ψ, z ψ (ι g) :=
    Fintype.sum_congr _ _ fun ψ ↦ h_even ψ g
  rw [h_sum, h_sum, h_conj_conj] at h_even_sum
  change (4 * φ N) • x g () = 0
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination h_even_sum + 2 * ((φ N : ℕ) : QuotSpan (l ^ n : O)) * hx_sum

/-- Let `x` on `Gal(Ω/E)` vanish on the inertia groups at places of `E` prime to `l` and on
`shaLocalSet l E e`, where `e ≠ 0`. Let `g` lie in an inertia group at a place prime to `l`, or in
`shaLocalSet l ℚ 1` (a decomposition group above `l`, with trivial cyclotomic character). Then `x`
vanishes at each `w` whose image in `Gal(Ω/ℚ)` is the conjugate `u g u⁻¹`. -/
private lemma apply_eq_zero_of_toAlgAut_eq_conj {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E Ω] {l e : ℕ} [ThePrime l] (he : e ≠ 0) {V : Type} [Zero V] {x : Gal(Ω/E) → V}
    (h_above : ∀ g ∈ shaLocalSet l E e, x g = 0)
    (h_unram : ∀ g ∈ inertiaAbove (placesDividing E l)ᶜ, x g = 0) {g : Gal(Ω/ℚ)}
    (h_local : g ∈ inertiaAbove (placesDividing ℚ l)ᶜ ∪ shaLocalSet l ℚ 1) (u : Gal(Ω/ℚ))
    {w : Gal(Ω/E)} (hw : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w = conj u g) :
    x w = 0 := by
  obtain ⟨v₀, hv₀, A, hA, h_ine⟩ | ⟨A, h_val, h_dec, h_one⟩ := h_local
  -- Inertia away from `l`: `x` is unramified at the place `v` of `E` under `u • A`.
  · obtain ⟨v, hv, h_under⟩ : ∃ v : FinPlace E, IsPlaceOver (u • A) v ∧ v.below ℚ = v₀ :=
      (hA.smul u).exists_above
    have hv_compl : v ∈ (placesDividing E l)ᶜ := by simpa [← h_under, placesDividing] using hv₀
    -- The image `conj u g` of `w` lies in the inertia group at `u • A`.
    have h_mem : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w ∈ inertiaGroup Gal(Ω/ℚ) (u • A) := by
      rw [hw]
      exact h_ine.conj u
    exact h_unram _ ⟨v, hv_compl, _, hv, h_mem⟩
  -- Decomposition group above `l` with trivial cyclotomic character: `w` lies in `shaLocalSet`.
  · have h_cyc_one : cyclotomicChar Ω l w = 1 := by
      change cyclotomicChar Ω l (MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w) = 1
      simp [hw, h_one]
    have h_val_lt : (u • A).valuation l < 1 := by
      simpa using (smul_apply_smul_lt_one_iff u).mpr h_val
    have h_mem : MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω w ∈ decompGroup Gal(Ω/ℚ) (u • A) := by
      rw [hw]
      exact conj_mem_decompGroup_smul h_dec
    refine h_above w ⟨u • A, h_val_lt, ?_⟩
    rw [ite_eq_right he]
    exact ⟨h_mem, h_cyc_one⟩

attribute [local simp] mul_assoc tateTwist in
/-- Splitting by characters. Let `E ⊆ ℚ(μ_N)` be a CM field, `l` a prime, `e ≠ 0`, and `O` with
enough roots of unity for the characters mod `N`. `shaOdd l E O e n` is the module of odd locally
constant cocycles `Gal(Ω/E) → O/lⁿ(-e)` that are unramified outside `l` and vanish on
`shaLocalSet l E e`. `component l e ψ n` consists of cocycles on `Gal(Ω/ℚ)` for `(cyc^e ψ)⁻¹` with
local conditions: locally constant, and vanishing at `cmConj` and at elements fixing `μ_N` that lie
in inertia off `l` or in `shaLocalSet l ℚ 1`. There are `σ : (ZMod N)ˣ → Gal(Ω/ℚ)` and
`b : Gal(Ω/ℚ) → Gal(Ω/ℚ) → Gal(Ω/E)`, independent of the cocycle, with the following property. For
`x ∈ shaOdd l E O e n`, each `z ψ g = ∑ t, (cyc^e ψ)(σ t) • x (b (σ t) g)` lies in
`component l e ψ n`, and `4 * φ N` kills `x` once the odd `z ψ`
(`cyclotomicPowDirichlet l e ψ cmConj = -1`) vanish. -/
lemma New.exists_character_components {N : ℕ} [NeZero N] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
    [HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ)] {e : ℕ} (he : e ≠ 0) (n : ℕ) :
    ∃ (σ : (ZMod N)ˣ → Gal(Ω/ℚ)) (b : Gal(Ω/ℚ) → Gal(Ω/ℚ) → Gal(Ω/E)),
      ∀ x ∈ shaOdd l E O e n,
        let z (ψ : DirichletCharacter O N) : Gal(Ω/ℚ) → QuotSpan (l ^ n : O) :=
          ∑ t : (ZMod N)ˣ, fun g : Gal(Ω/ℚ) ↦
            (cyclotomicPowDirichlet l e ψ (σ t)).val • x (b (σ t) g) ()
        (∀ ψ : DirichletCharacter O N, z ψ ∈ component l e ψ n) ∧
        ((∀ ψ : DirichletCharacter O N, cyclotomicPowDirichlet l e ψ cmConj = -1 → z ψ = 0) →
          (4 * φ N) • x = 0) := by
  let ι : Gal(Ω/E) →* Gal(Ω/ℚ) := MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω
  have hι : Topology.IsClosedEmbedding ι :=
    (isClosedEmbedding_galois_restrict (K := ℚ) (L := E) ι fun _ _ ↦ rfl).1
  have h_lift : ∀ g ∈ cycloGalGroup N, ∃ w : Gal(Ω/E), ι w = g :=
    fun g hg ↦ ⟨⟨g, g.map_mul', g.map_add', fun x ↦ h_sub x ⟨g, hg⟩⟩, rfl⟩
  have h_conj (g : Gal(Ω/E)) : ι (conjGal g) = cmConj * ι g * cmConj := rfl
  have h_cyc : cyclotomicChar Ω l = (cyclotomicChar Ω l).comp ι := rfl
  -- Lifts `σ t` of `t` with `σ 1 = 1`, and lifts `b u g` to `Gal(Ω/E)` of the commutator
  -- `cmConj * g * cmConj⁻¹ * g⁻¹` conjugated by `u`.
  have h_surj : ∀ t : (ZMod N)ˣ, ∃ g : Gal(Ω/ℚ), cyclotomicCharMod Ω N g = t :=
    cyclotomicCharMod_surjective N
  choose S hS using h_surj
  let σ (t : (ZMod N)ˣ) : Gal(Ω/ℚ) := S t / S 1
  have h_lift_comm (u g : Gal(Ω/ℚ)) : ∃ w : Gal(Ω/E), ι w = conj u (conj cmConj g * g⁻¹) := by
    have h_mem : conj u (conj cmConj g * g⁻¹) ∈ cycloGalGroup N := by
      simp [mul_left_comm, mul_assoc]
    exact h_lift _ h_mem
  choose b hb using h_lift_comm
  refine ⟨σ, b, fun x hx ↦ ?_⟩
  obtain ⟨h_above, h_minus, h_selmer⟩ := mem_shaOdd.mp hx
  obtain ⟨h_cocycle, h_unram, -, h_loc⟩ := mem_selmerModule_iff.mp h_selmer
  -- The cyclotomic character is trivial at `b u g`, so the cocycle `x` is additive there: if
  -- `b u g * k = w` (checked in `Gal(Ω/ℚ)`, by default by `simp`), then `x (b u g) = x w - x k`.
  have h_add (u g : Gal(Ω/ℚ)) (k w : Gal(Ω/E)) (hw : ι (b u g * k) = ι w := by simp [*]) :
      x (b u g) = x w - x k := by
    simp [h_cocycle, h_cyc, hb, ← hι.injective hw, tateTwist, cyclotomicInv]
  let T (ψ : DirichletCharacter O N) (u g : Gal(Ω/ℚ)) : QuotSpan ((l : O) ^ n) :=
    (cyclotomicPowDirichlet l e ψ u).val • x (b u g) ()
  let z (ψ : DirichletCharacter O N) : Gal(Ω/ℚ) → QuotSpan (l ^ n : O) := ∑ t, T ψ (σ t)
  have hz (ψ : DirichletCharacter O N) : z ψ ∈ component l e ψ n := by
    refine ⟨sum_mem fun _ _ ↦ .comp (h_loc.comp_continuous ?_) fun y ↦ _ • y (),
      fun g k ↦ ?_, ?_⟩
    · simp only [hι.continuous_iff, comp_def, hb, conj_apply, mul_assoc]
      fun_prop
    -- The cocycle rule: `T ψ u k` depends only on the coset of `u` modulo `cycloGalGroup N`, and
    -- right multiplication by `g` permutes the cosets.
    · have h_coset {v : Gal(Ω/ℚ)} (w : Gal(Ω/ℚ))
          (hw : w / v ∈ cycloGalGroup N) : T ψ w k = T ψ v k := by
        obtain ⟨u, rfl⟩ : ∃ a : Gal(Ω/E), ι a * v = w := (h_lift _ hw).imp fun _ ↦ mul_eq_of_eq_div
        -- With `T` unfolded; `h_add` relates `x (b (ι u * v) k)` to `x (b v k)`.
        show (cyclotomicPowDirichlet l e ψ (ι u * v)).val • x (b (ι u * v) k) () =
          (cyclotomicPowDirichlet l e ψ v).val • x (b v k) ()
        simp_all [cyclotomicPowDirichlet, h_add v k u⁻¹ (u⁻¹ * b (ι u * v) k), mul_assoc, tateTwist,
          cyclotomicInv, smul_smul, mul_pow, mul_comm, mul_left_comm]
      -- Right multiplication by `g` permutes the cosets of the `σ t`.
      have h_shift : ∑ t, T ψ (σ t * g) k = ∑ t, T ψ (σ t) k := by
        refine sum_equiv (.mulRight (cyclotomicCharMod Ω N g)) _ _ fun t ↦ h_coset (σ t * g) ?_
        simp [σ, hS]
      simp [z, T, mul_left_comm, ← h_shift, fun u ↦ h_add u g (b (u * g) k) (b u (g * k)),
        smul_sub, smul_sum, smul_smul]
    rintro g (rfl | ⟨hg, h_local⟩)
    -- For `g = cmConj` the commutator is trivial.
    · simp [z, T, h_add _ cmConj 1 1]
    -- Otherwise `x` vanishes at the lift `w u` of every conjugate of `g`.
    have h_lift_conj (u : Gal(Ω/ℚ)) : ∃ w : Gal(Ω/E), ι w = conj u g := h_lift _ (by simpa)
    choose w hw using h_lift_conj
    have h_zero (u : Gal(Ω/ℚ)) : x (w u) = 0 :=
      apply_eq_zero_of_toAlgAut_eq_conj he h_above h_unram h_local u (hw u)
    -- `b u g * w u = w (u * cmConj)`, so `x (b u g) = 0` for all `u`.
    simp [z, T, h_zero, fun t ↦ h_add t g (w t) (w (t * cmConj))]
  refine ⟨hz, fun h_odd : ∀ ψ, cyclotomicPowDirichlet l e ψ cmConj = -1 → z ψ = 0 ↦ ?_⟩
  have hc_inv : cmConj⁻¹ = cmConj := inv_eq_of_mul_eq_one_left isComplexConj_cmConj.mul_self
  -- The odd components vanish and the even ones are invariant under conjugation by `cmConj`.
  have h_even (ψ : DirichletCharacter O N) (g : Gal(Ω/E)) : z ψ (ι (conjGal g)) = z ψ (ι g) := by
    obtain ⟨-, h_mul, h_vanish⟩ := hz ψ
    -- `cmConj` is an involution, so the value of the character there is a sign.
    have h_sign : cyclotomicPowDirichlet l e ψ cmConj = 1 ∨
        cyclotomicPowDirichlet l e ψ cmConj = -1 :=
      (Units.inv_eq_self_iff _).mp (by grind)
    rcases h_sign with h_even_sign | h_odd_sign
    · simp [h_conj, h_mul, h_vanish, h_even_sign]
    · simp [h_odd ψ h_odd_sign]
  -- By orthogonality of characters only `t = 1` survives in `∑ ψ, z ψ (ι h)`.
  have h_sum (h : Gal(Ω/E)) : ∑ ψ : DirichletCharacter O N, z ψ (ι h) =
      ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x (conjGal h) () -
        ((φ N : ℕ) : QuotSpan (l ^ n : O)) * x h () := by
    simp [sum_characters_eq, cast_smul_eq_nsmul, z, T, σ, hS, cyclotomicPowDirichlet, ← sum_smul,
      ← mul_sum, sum_comm, fun g ↦ h_add 1 (ι g) g (conjGal g), smul_sub]
  have h_conj_conj (g : Gal(Ω/E)) : conjGal (conjGal g) = g := hι.injective (by simp)
  exact four_mul_totient_smul_eq_zero_of_sum_eq (h_minus he) h_sum h_even h_conj_conj

/-- The size of the integer in `New.exists_length_shaOdd_le`. Let `y = N + t + 3` and let
`X e ≤ 2 ^ (N + e + 3) ^ 6` for `e ≠ 0`. Then the product over `0 < e < t` of `4 φ(N) · 4 (X e)²`,
raised to the power `y ^ 20`, is at most `2 ^ (4 y ^ 27)`: each factor is at most `2 ^ (4 y ^ 6)`,
and there are at most `y` factors. -/
private lemma prod_Ioo_pow_le_two_pow_of_le_two_pow {N t y : ℕ} {X : ℕ → ℕ} (hy : N + t + 3 = y)
    (hX_le : ∀ e : ℕ, e ≠ 0 → X e ≤ 2 ^ (N + e + 3) ^ 6) :
    (∏ e ∈ Ioo 0 t, 4 * φ N * (4 * X e * X e)) ^ y ^ 20 ≤ 2 ^ (4 * y ^ 27) := by
  have hY (e : ℕ) (he : e ∈ Ioo 0 t) : 4 * φ N * (4 * X e * X e) ≤ 2 ^ (4 * y ^ 6) := by
    obtain ⟨he_pos, he_lt⟩ : 0 < e ∧ e < t := mem_Ioo.mp he
    have hXe : X e ≤ 2 ^ y ^ 6 := (hX_le e he_pos.ne').trans
      (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by lia) 6))
    have h16 : 4 * φ N * 4 ≤ 2 ^ (2 * y ^ 6) := by grind [Nat.lt_two_pow_self, Nat.totient_le]
    calc 4 * φ N * (4 * X e * X e) = 4 * φ N * 4 * X e * X e := by ring
      _ ≤ 2 ^ (2 * y ^ 6) * 2 ^ y ^ 6 * 2 ^ y ^ 6 := by gcongr
      _ = 2 ^ (4 * y ^ 6) := by ring
  calc
    (∏ e ∈ Ioo 0 t, 4 * φ N * (4 * X e * X e)) ^ y ^ 20 ≤ ((2 ^ (4 * y ^ 6)) ^ y) ^ y ^ 20 := by
      grw [prod_le_pow_card (Ioo 0 t) _ (2 ^ (4 * y ^ 6)) hY,
        pow_le_pow_right₀ Nat.one_le_two_pow ((Nat.card_Ioo 0 t).trans_le (by lia : t - 0 - 1 ≤ y))]
    _ = 2 ^ (4 * y ^ 27) := by ring

/-- A Stickelberger bound kills `shaOdd`. Let `E ⊆ ℚ(μ_N)` be a CM field, `l` a prime, `O` with
`PadicIntegerRing O l` having enough roots of unity for the characters mod `N`, and `e ≠ 0`. Let `X`
satisfy `IsStickelbergerBound N e X`, a divisibility for each prime together with a congruence for
the Stickelberger sums. Then `4 φ(N) · 4 X²` kills every `z ∈ shaOdd l E O e n`, that is, every
continuous cocycle `Gal(Ω/E) → O / lⁿ(-e)` unramified outside `l`, vanishing on `shaLocalSet l E e`
and odd under `conjGal`: `4 X²` kills the odd character components of a cocycle, and `4 φ(N)` kills
a cocycle whose odd components vanish. -/
lemma New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound {N : ℕ} [NeZero N] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (l : ℕ) [ThePrime l] (O : Type)
    [CommRing O] [PadicIntegerRing O l] [HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ)]
    {e : ℕ} (he : e ≠ 0) (n : ℕ) {X : ℕ} (h_stick : IsStickelbergerBound N e X) :
    ∀ z ∈ shaOdd l E O e n, (4 * φ N * (4 * X * X)) • z = 0 := by
  obtain ⟨σ, b, h_split⟩ := exists_character_components h_sub l O he n
  intro z hz
  obtain ⟨hz_comp, -⟩ := h_split z hz
  -- `(4 φ(N) · 4 X²) • z = 4 φ(N) • (4 X² • z)`, and the odd components of `4 X² • z` vanish.
  obtain ⟨-, h_kill_of_odd⟩ := h_split _ (nsmul_mem hz (4 * X * X))
  refine (mul_smul (4 * φ N) (4 * X * X) z).trans (h_kill_of_odd fun ψ hψ ↦ ?_)
  -- The component of `4 X² • z` is `4 X²` times the component of `z`, killed by Stickelberger.
  simpa [funext_iff, smul_sum] using nsmul_component_eq_zero h_stick hψ he (hz_comp ψ)

/-- An annihilator and detecting points bound the length. Let `E` be a CM field and `l` a prime. If
a natural number `m` kills `New.Selmer.shaOdd` with values in `O / lⁿ(-e)`, and only `0` vanishes
at all of the at most `k` points `p i`, then the length is at most the valuation of `m ^ k`:
evaluation at the points embeds the module in copies of the `m`-torsion of `O / lⁿ`. -/
lemma New.OddPart.length_shaOdd_le_addVal_pow {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E Ω] {l : ℕ} [ThePrime l] {O : Type} [CommRing O] [PadicIntegerRing O l]
    {e n m k : ℕ} (h_kill : ∀ z ∈ shaOdd l E O e n, m • z = 0) {ι : Type} [Fintype ι]
    (p : ι → Gal(Ω/E)) (h_card : Fintype.card ι ≤ k)
    (h_detect : ∀ z ∈ shaOdd l E O e n, (∀ i : ι, z (p i) = 0) → z = 0) :
    length O (shaOdd l E O e n) ≤ addVal O (m ^ k : ℕ) := by
  calc
    length O (shaOdd l E O e n) ≤ addVal O (∏ _i : ι, m : ℕ) :=
      length_le_of_detecting_points (LinearEquiv.funUnique Unit O (QuotSpan (l ^ n : O)))
        (fun z hz i ↦ congrFun (h_kill z hz) (p i)) h_detect
    _ ≤ addVal O (m ^ k : ℕ) :=
      addVal_le_iff_dvd.mpr (cast_dvd_cast (by simpa using pow_dvd_pow m h_card))

/-- Small primes. Let `E ⊆ ℚ(μ_N)` be a CM field, `N ≤ y`, and `l` a prime with `l ≤ y ^ 2`. If a
natural number `m` kills `New.Selmer.shaOdd` with values in `O / lⁿ(-e)`, then its length is at
most the valuation of `m ^ y ^ 20`, as `y ^ 20` or fewer points detect the cocycles that are
unramified outside `l`. -/
lemma New.OddPart.length_shaOdd_le_of_le_sq {N : ℕ} [NeZero N] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (e n : ℕ) {y : ℕ}
    (hN_le : N ≤ y) (hl_le : l ≤ y ^ 2) {m : ℕ}
    (h_kill : ∀ z ∈ shaOdd l E O e n, m • z = 0) :
    length O (shaOdd l E O e n) ≤ addVal O (m ^ y ^ 20 : ℕ) := by
  obtain ⟨s, h_card, h_detect⟩ := exists_detecting_points_cocycles h_sub l
  have h_card_le : Fintype.card s ≤ y ^ 20 := by simpa using h_card y hN_le hl_le
  refine length_shaOdd_le_addVal_pow h_kill (fun g : s ↦ (g : Gal(Ω/E))) h_card_le
    fun z hz h_van ↦ ?_
  obtain ⟨-, -, h_selmer⟩ := mem_shaOdd.mp hz
  exact h_detect z h_selmer fun g hg ↦ h_van ⟨g, hg⟩

/-- Let `E ⊆ ℚ(μ_N)` be a CM field, `e ≠ 0`, `N + e + 3 ≤ y`, and `l` a prime with `y ^ 2 < l`; let
`O`, the integers of a finite extension of `ℚ_l`, have enough roots of unity for the characters mod
`N`. If `0 < X ≤ 2 ^ y ^ 6` satisfies `New.OddPart.IsStickelbergerBound N e X` (a divisibility at
each prime and a congruence for Stickelberger sums), then the length of `New.Selmer.shaOdd` (odd
continuous cocycles `Gal(Ω/E) → O / lⁿ(-e)` unramified outside `l`, vanishing on
`shaLocalSet l E e`) is at most the valuation of `(4 φ(N) · 4 X²) ^ y ^ 20`.

An upper bound of this kind is usually drawn from the main conjecture of Mazur and Wiles. Here it
comes from the points that Kolyvagin's derivative cocycles give for each odd character. -/
lemma New.OddPart.length_shaOdd_le_of_sq_lt {N : ℕ} [NeZero N] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (l : ℕ) [hl_prime : ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
    [HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ)] {e : ℕ} (he : e ≠ 0) (n : ℕ) {y : ℕ}
    (h_le_y : N + e + 3 ≤ y) (hl_gt : y ^ 2 < l) {X : ℕ} (hX_ne : X ≠ 0) (hX_le : X ≤ 2 ^ y ^ 6)
    (h_stick : IsStickelbergerBound N e X) :
    length O (shaOdd l E O e n) ≤ addVal O ((4 * φ N * (4 * X * X)) ^ y ^ 20 : ℕ) := by
  -- For each odd `ψ`, points `γ ψ i` with `i ≤ v_l(X)` detect the cocycles in
  -- `component l e ψ n`. The values of `z` at the points `b (σ u) (γ ψ i)` then detect `z`.
  have h_tot : φ N ≤ N := N.totient_le
  have hl_big : N + e + 3 < l := by nlinarith
  obtain ⟨σ, b, h_split⟩ := exists_character_components h_sub l O he n
  have h_detect_pts : ∀ ψ : DirichletCharacter O N, cyclotomicPowDirichlet l e ψ cmConj = -1 →
      ∃ γ : Fin (X.factorization l + 1) → Gal(Ω/ℚ),
        ∀ x ∈ component l e ψ n, (∀ i : Fin (X.factorization l + 1), x (γ i) = 0) → x = 0 :=
    fun ψ hψ ↦ exists_detecting_points_component h_stick hψ he hX_ne hl_big
  choose! γ hγ using h_detect_pts
  refine length_shaOdd_le_addVal_pow
    (nsmul_shaOdd_eq_zero_of_isStickelbergerBound h_sub l O he n h_stick)
    (fun (u, ψ, i) ↦ b (σ u) (γ ψ i)) ?_ fun z hz h_van ↦ ?_
  · -- At most `y` values of `u`, `y` characters and `y ^ 6 + 1 ≤ y ^ 18` values of `i`.
    have h_val : X.factorization l ≤ y ^ 6 :=
      factorization_le_of_le_pow (hX_le.trans (Nat.pow_le_pow_left hl_prime.out.two_le _))
    have h_pow : y ^ 6 < y ^ 18 := Nat.pow_lt_pow_right (by lia) (by norm_num)
    have h_tot_le : φ N ≤ y := by lia
    simp only [Fintype.card_prod, ZMod.card_units_eq_totient, Fintype.card_fin]
    grw [card_eq_nat_card, card_eq_totient_of_hasEnoughRootsOfUnity, h_tot_le, h_val,
      add_one_le_of_lt h_pow]
    nlinarith
  · -- The odd components of `z` vanish, so `z` is killed by `4 * φ N`, which is prime to `l`.
    obtain ⟨hz_comp, h_kill_of_odd⟩ := h_split z hz
    have h_van' (u : (ZMod N)ˣ) (ψ : DirichletCharacter O N) (i : Fin (X.factorization l + 1)) :
        z (b (σ u) (γ ψ i)) = 0 := h_van (u, ψ, i)
    have h_four : (4 * φ N) • z = 0 :=
      h_kill_of_odd fun ψ hψ ↦ hγ ψ hψ _ (hz_comp ψ) fun i ↦ by simp [h_van']
    have h_pow : l ^ n • z = 0 := funext₂ fun g i ↦ nsmul_quot_eq_zero dvd_rfl (z g i)
    have h_lt : 4 * φ N < l := by nlinarith
    have h_coprime : (l ^ n).Coprime (4 * φ N) :=
      .pow_left n (coprime_of_lt_prime out h_lt hl_prime.out)
    exact (nsmul_eq_zero_iff_of_coprime h_coprime).mp ⟨h_pow, h_four⟩

/-- For a CM field `E` inside `ℚ(μ_N)` (`h_sub`) and `t : ℕ` there is an integer `X ≠ 0`, at most
`2 ^ (4 (N + t + 3) ^ 27) · h_E` (`h_E` the class number), such that the following holds for each
prime `l`, each `O` with `PadicIntegerRing O l` (a discrete valuation ring finite and free over
`ℤ_l`, with valuation `addVal O`) and enough roots of unity for the characters mod `N`, and each
`e < t` and `n`. The length over `O` of `shaOdd l E O e n` is at most `addVal O X`. For `e ≠ 0` this
is the module of continuous cocycles `Gal(Ω/E) → O / lⁿ(-e)`, not taken modulo coboundaries, that
are unramified off `l`, vanish on `shaLocalSet l E e` and are odd; for `e = 0` it is the everywhere
unramified continuous homomorphisms.

For large `l` a bound of this kind follows from the Iwasawa main conjecture of Mazur and Wiles; only
an upper bound for the length at finite level, by an integer of explicit size, is proved. -/
lemma New.exists_length_shaOdd_le (N t : ℕ) [NeZero N] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) :
    ∃ X : ℕ, X ≠ 0 ∧
      X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber E ∧
      ∀ (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l],
        HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ) →
        ∀ e : ℕ, e < t → ∀ n : ℕ, length O (shaOdd l E O e n) ≤ addVal O X := by
  -- Put `y = N + t + 3`. For `e ≠ 0` a nonzero Stickelberger bound `X e ≤ 2 ^ (N + e + 3) ^ 6`
  -- gives an integer `Y e` that kills the module, and for small and for large `l` the length is
  -- at most the valuation of `Y e ^ y ^ 20`. For `e = 0` the class number serves.
  have h_bound : ∀ e : ℕ, e ≠ 0 →
      ∃ X ≠ (0 : ℕ), X ≤ 2 ^ (N + e + 3) ^ 6 ∧ IsStickelbergerBound N e X :=
    fun e he ↦ exists_isStickelbergerBound N e he
  choose! X hX_ne hX_le h_stick using h_bound
  generalize hy : N + t + 3 = y
  let Y (e : ℕ) : ℕ := 4 * φ N * (4 * X e * X e)
  have hY_ne : (Ioo 0 t).prod Y ≠ 0 := prod_ne_zero_iff.mpr fun e he ↦ by
    simp [NeZero.ne N, hX_ne e (mem_Ioo.mp he).left.ne']
  refine ⟨(Ioo 0 t).prod Y ^ y ^ 20 * classNumber E, by simp [hY_ne, classNumber_ne_zero],
    Nat.mul_le_mul_right (classNumber E) (prod_Ioo_pow_le_two_pow_of_le_two_pow hy hX_le), ?_⟩
  intro l _ O _ _ hO e het n
  obtain rfl | he := eq_or_ne e 0
  · exact (length_shaOdd_zero_le_addVal_classNumber E l O n).trans (addVal_le_iff_dvd.mpr (by simp))
  have h_mem : e ∈ Ioo 0 t := mem_Ioo.mpr ⟨Nat.pos_of_ne_zero he, het⟩
  have h_dvd : Y e ^ y ^ 20 ∣ (Ioo 0 t).prod Y ^ y ^ 20 * classNumber E :=
    (pow_dvd_pow_of_dvd (dvd_prod_of_mem Y h_mem) (y ^ 20)).mul_right (classNumber E)
  suffices h_length : length O (shaOdd l E O e n) ≤ addVal O (Y e ^ y ^ 20 : ℕ) from
    h_length.trans (addVal_le_iff_dvd.mpr (cast_dvd_cast h_dvd))
  have h_le_y : N + e + 3 ≤ y := by lia
  obtain hl_le | hl_gt := le_or_gt l (y ^ 2)
  · exact length_shaOdd_le_of_le_sq h_sub l O e n (by lia) hl_le
      (nsmul_shaOdd_eq_zero_of_isStickelbergerBound h_sub l O he n (h_stick e he))
  · have hXe_le : X e ≤ 2 ^ y ^ 6 :=
      (hX_le e he).trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left h_le_y 6))
    exact length_shaOdd_le_of_sq_lt h_sub l O he n h_le_y hl_gt (hX_ne e he) hXe_le (h_stick e he)

end OddShaBound

end GrhPort1

-- New.Congruences.Selmer.AuxiliaryPrimes
section GrhPort2

/-!
# Auxiliary primes, anticyclotomic characters, slopes and ties

The setting is a CM field `E` and anticyclotomic characters of `Gal(Ω/E)` with values in `ℤ/q`. The
file defines data at auxiliary primes and sets of auxiliary primes. Chebotarev's theorem yields
auxiliary primes carrying such data.

## Main definitions and results

* `New.IsAuxPrimeDataAt`: a prime `P ≠ P̄` of norm `≡ 1 mod q` outside `T`, with a Frobenius
  element, a generator of tame inertia and a character to `ℤ/q` that comes from an idele class
  character of level `P` (`New.IsFromU1`).
* `New.IsAuxiliary`: finite sets of primes of prime norm, disjoint from their conjugates, with
  neither the primes nor their conjugates in `S`.
* `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots`: a Galois character that sends the tame
  generator above a prime `P` to the generator `1 ∈ ℤ/q` and comes from an idele class character of
  level `P`.
* `New.Selmer.exists_isAuxPrimeDataAt`: an auxiliary prime `P` of `E` of prime norm with data
  `New.Selmer.AuxPrimeData`. These include a Frobenius element close to a given element of the
  normal closure of the inertia groups at the places of a finite set `R` outside `S ∪ S̄` and not
  above `ℓ`, and a character of `Gal(Ω/E)` to `ℤ/ℓ^N` that is trivial at this Frobenius element. The
  data satisfy `New.IsAuxPrimeDataAt` for every `T` contained in `S ∪ {v ∣ ℓ}`.
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes with their data (place, tame generator
  `γ = tameGenerator`, Frobenius `φ = frob`, character, slopes) and a first prime `P₀`.
* `New.Selmer.tieRelations`: the relations `z γ = s • z φ` imposed on cocycles at the primes of `J`
  and their conjugates.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at a place above `w`, as an
  element of the inertia group.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` and `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

namespace New

/-- The data at an auxiliary prime of a CM field `E` inside `Ω`, the algebraic closure of `ℚ`: a
place `place` of `Ω`, two elements `tameGenerator` and `frob` of `Gal(Ω/E)`, and a homomorphism
`character` from `Gal(Ω/E)` to `ℤ/q`. -/
structure Selmer.AuxPrimeData (E : Type*) [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (q : ℕ) where
  /-- A place of `Ω`, meant to lie over the auxiliary prime. -/
  place : ClosurePlace
  /-- The element meant to be the tame generator of inertia at `place`. -/
  tameGenerator : Gal(Ω/E)
  /-- The element meant to be a Frobenius at `place`. -/
  frob : Gal(Ω/E)
  /-- The character to `ℤ / q` attached to the prime. -/
  character : Gal(Ω/E) →* Multiplicative (ZMod q)

/-- For auxiliary prime data `l`: `P ≠ P̄` has norm `≡ 1 mod q` and lies outside `T`, `l.frob` is a
Frobenius and `l.tameGenerator` the chosen tame generator at the place `l.place` over `P`, and the
character `l.character` to `ℤ/q` comes from an idele class character of level `P` (`New.IsFromU1`
for `T` and `{P}`) and takes the value `1 ∈ ℤ/q` at `l.tameGenerator`. -/
structure IsAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (T : Set (FinPlace E))
    (P : FinPlace E) {q : ℕ} (l : Selmer.AuxPrimeData E q) :
      Prop extends IsFromU1 T {P} l.character where
  /-- The norm of `P` is congruent to `1` modulo `q`. -/
  norm_modEq : P.q ≡ 1 [MOD q]
  /-- The valuation subring `l.place` of `Ω` lies over `P`. -/
  isPlaceOver : IsPlaceOver l.place P
  /-- `l.frob` is an arithmetic Frobenius at `l.place`: it stabilises `l.place` and acts on residues
  as the power `P.q`. -/
  isFrob : IsFrob l.place P.q l.frob
  /-- The prime `P` does not lie in `T`. -/
  notMem : P ∉ T
  /-- The prime `P` is not its own conjugate. -/
  star_ne : star P ≠ P
  /-- `l.tameGenerator` lies in the inertia group of `l.place`, `l.character` sends it to
  `1 ∈ ℤ/q`, and it is the chosen generator of tame inertia at `l.place`. -/
  tame_gen :
      l.tameGenerator ∈ inertiaGroup Gal(Ω/E) l.place ∧
      l.character l.tameGenerator = Multiplicative.ofAdd 1 ∧
      isPlaceOver.tameGenerator = l.tameGenerator

/-- A finite set `I` of places is auxiliary for `S` if every place of `I` has prime norm, neither it
nor its conjugate lies in `S`, and its conjugate lies outside `I`. -/
@[grind]
def IsAuxiliary {E : Type*} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S I : Finset (FinPlace E)) : Prop :=
  ∀ v ∈ I, v ∉ S ∧ v.q.Prime ∧ star v ∉ I ∧ star v ∉ S

end New

/-!
## An anticyclotomic character ramified at a new prime with prescribed Frobenius

`P` comes from Chebotarev's theorem so that, for a suitable finite set `T` of places, all `T`-units
are `ℓ^N`-th powers modulo `P`. The discrete logarithm at `P` then descends to idele classes.
-/

section AnticyclotomicChar

open NeZero Nat Subgroup QuotientGroup MonoidHom Valued Multiplicative
open scoped Pointwise

/-- A discrete logarithm at `P`: let `P.q = 1 + q * k` be prime and let the residue of the local
unit `u` generate the units of the residue field. Then some character of `E_Pˣ` to `ℤ/q` sends `u`
to the generator `1` and is trivial on every `t` with `t ≡ 1` or `t ^ k ≡ 1` modulo `P`. -/
lemma New.Selmer.exists_discreteLog {E : Type*} [Field E] [NumberField E] {P : FinPlace E}
    {q k : ℕ} (hp : P.q.Prime) (hk : P.q = 1 + q * k) {u : (LocField P)ˣ}
    (hu : u ∈ (LocInt P).unitGroup)
    (h_gen : ∀ z : (IsLocalRing.ResidueField (LocInt P))ˣ,
      z ∈ zpowers ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    ∃ lg : (LocField P)ˣ →* Multiplicative (ZMod q),
      lg u = ofAdd 1 ∧
      (∀ t : (LocField P)ˣ, v (t.val - 1) < 1 → lg t = 1) ∧
      ∀ t : (LocField P)ˣ, v ((t ^ k).val - 1) < 1 → lg t = 1 := by
  set g : (IsLocalRing.ResidueField (LocInt P))ˣ := (LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩
  have hu_unit : v u.val = 1 := (v.mem_unitGroup_iff _ u).mp hu
  have h_unit_mem (t : (LocField P)ˣ) :
      t * uniformizer P ^ (v t.val).log ∈ (LocInt P).unitGroup := by
    refine (v.mem_unitGroup_iff ..).mpr ?_
    have h_cancel : v t.val * WithZero.exp (-(v t.val).log) = 1 := by
      rw [WithZero.exp_neg, WithZero.exp_log (by simp), mul_inv_cancel₀ (by simp)]
    simpa [v_uniformizer, ← WithZero.exp_zsmul] using h_cancel
  -- `unitPart` divides out the power of the uniformizer; `residueUnit` is the residue of the result
  let unitPart : (LocField P)ˣ →* (LocInt P).unitGroup :=
    .mk' (fun t ↦ ⟨t * uniformizer P ^ (v t.val).log, h_unit_mem t⟩) <| by
      intro t t'
      have h_log : (v (t * t').val).log = (v t.val).log + (v t'.val).log := by simp
      ext1
      simp only [Subgroup.coe_mul, h_log, zpow_add]
      exact mul_mul_mul_comm ..
  let residueUnit : (LocField P)ˣ →* (IsLocalRing.ResidueField (LocInt P))ˣ :=
    (LocInt P).unitGroupToResidueFieldUnits.comp unitPart
  have h_residue_one (t : (LocField P)ˣ) (ht : v (t.val - 1) < 1) : residueUnit t = 1 := by
    have ht_unit : v t.val = 1 := by simpa using v.map_one_add_of_lt ht
    exact Units.ext (residue_eq_iff_valuation_sub_lt_one.mpr (by simpa [unitPart, ht_unit]))
  have h_order : orderOf g = q * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers h_gen, card_units, ← tsub_eq_of_eq_add_rev hk,
      ← card_ResField P]
    rfl
  have h_order_dvd : orderOf (ofAdd (1 : ZMod q)) ∣ orderOf g := by simp [h_order]
  -- `lg` is `residueUnit` followed by the character of the residue units that sends `g` to `1`
  let lg : (LocField P)ˣ →* Multiplicative (ZMod q) :=
    (monoidHomOfForallMemZpowers h_gen h_order_dvd).comp residueUnit
  have hlg_u : lg u = ofAdd 1 := by simp [lg, residueUnit, unitPart, hu_unit, g]
  refine ⟨lg, hlg_u, fun t ht ↦ by simp [lg, h_residue_one t ht], fun t ht ↦ ?_⟩
  -- `residueUnit t = g ^ e` has `k`-th power `1`, so the order `q * k` of `g` divides `e * k`
  obtain ⟨e, he⟩ : ∃ e : ℤ, g ^ e = residueUnit t := h_gen (residueUnit t)
  have h_residue_pow : residueUnit t ^ k = 1 := by simpa using h_residue_one _ ht
  have h_dvd : (q * k : ℤ) ∣ e * k := by
    simpa [← he, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h_order]
      using h_residue_pow
  have hk_ne : k ≠ 0 := fun h ↦ hp.one_lt.ne' (by simpa [h] using hk)
  have hq_dvd : (q : ℤ) ∣ e := Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 hk_ne) h_dvd
  simpa [lg, ← he, ← orderOf_dvd_iff_zpow_eq_one] using hq_dvd

/-- Let `σ` be a Frobenius at a place above `P`, with `P.q = 1 + n * k`. If `σ` fixes an `n`-th root
of a `T`-unit `u`, where `P ∉ T`, then `u ^ k ≡ 1` modulo `P`. -/
lemma New.Selmer.valuation_pow_sub_one_lt_one_of_isFrob {E : Type*} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {A : ClosurePlace} {P : FinPlace E} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    {n k : ℕ} [NeZero n] (hk : P.q = 1 + n * k) {T : Set (FinPlace E)} (hPT : P ∉ T) {u : Eˣ}
    (hu : u ∈ T.unit E) {y : Ω} (hy : y ^ n = algebraMap E Ω u) (hy_fix : σ • y = y) :
    v ((ideleAt P (principalIdele u) ^ k).val - 1) < 1 := by
  have hy_unit : A y = 1 := by
    simpa [ne, ← hy, valuationVia] using hA.valuationVia_eq_one_iff.mpr (hu P hPT)
  -- `y = σ y ≡ y ^ P.q = y * u ^ k`, and `y` is a unit at `A`
  have h_cong : A (algebraMap E Ω (u ^ k - 1)) < 1 := by
    have h_res : A (y - y * algebraMap E Ω (u : E) ^ k) < 1 := by
      simpa [hy_fix, hk, hy, pow_add, pow_mul] using hσ.2 y hy_unit.le
    simpa [hy_unit, ← mul_one_sub, Valuation.map_sub_swap] using h_res
  change v ((algebraMap E (LocField P) u) ^ k - 1) < 1
  simpa using (v_algebraMap_eq_valuation _).trans_lt (hA.isEquiv.lt_one_iff_lt_one.mp h_cong)

/-- Let the principal ideles and the `T`-ideles (those that are units off `T`) generate all finite
ideles. A continuous character `lg` of `E_Pˣ` that kills the `T`-units extends to a continuous
character of the idele classes which on `T`-ideles is `lg` of the component at `P`. -/
lemma New.Selmer.exists_ideleClassChar_of_local {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {P : FinPlace E}
    {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] {lg : (LocField P)ˣ →* C}
    (hlg_cont : Continuous lg) (hlg_unit : ∀ x ∈ T.unit E, lg (ideleAt P (principalIdele x)) = 1) :
    ∃ θ : (𝔸f E)ˣ →* C,
      Continuous θ ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      ∀ a ∈ idelesUnitOff T, θ a = lg (ideleAt P a) := by
  -- the `T`-ideles map onto the idele classes with kernel the `T`-units, so `lg` at `P` descends
  let cls : (𝔸f E)ˣ →* (𝔸f E)ˣ ⧸ principalIdele.range := mk' principalIdele.range
  let π : idelesUnitOff T →* (𝔸f E)ˣ ⧸ principalIdele.range := cls.domRestrict (idelesUnitOff T)
  have hπ : Function.Surjective π :=
    range_eq_top.mp (comap_injective (mk'_surjective _) (by simpa [π, cls] using h_gen))
  let lgT : idelesUnitOff T →* C := (lg.comp (ideleAt P)).domRestrict (idelesUnitOff T)
  have h_ker : π.ker ≤ lgT.ker := by
    rintro ⟨a, ha⟩ h1
    obtain ⟨x, rfl⟩ : a ∈ principalIdele.range := (eq_one_iff a).mp h1
    exact hlg_unit x (principalIdele_mem_idelesUnitOff.mp ha)
  let η : (𝔸f E)ˣ ⧸ principalIdele.range →* C := π.liftOfSurjective hπ ⟨lgT, h_ker⟩
  let θ : (𝔸f E)ˣ →* C := η.comp cls
  have hθ_rat (x : Eˣ) : θ (principalIdele x) = 1 := by
    simp [θ, show cls (principalIdele x) = 1 from (eq_one_iff _).mpr ⟨x, rfl⟩]
  have hθ (a : (𝔸f E)ˣ) (ha : a ∈ idelesUnitOff T) : θ a = lg (ideleAt P a) := by
    change η (π ⟨a, ha⟩) = lgT ⟨a, ha⟩
    exact π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨lgT, h_ker⟩ ⟨a, ha⟩
  -- `θ` agrees with `lg` at `P` on the open group of `T`-ideles
  have hθ_cont_on : ContinuousOn θ (SetLike.coe (idelesUnitOff T)) :=
    (hlg_cont.comp_continuousOn (by fun_prop)).congr hθ
  exact ⟨θ, continuous_of_continuousAt_one _
    (hθ_cont_on.continuousAt ((isOpen_idelesUnitOff T).mem_nhds (one_mem _))), hθ_rat, hθ⟩

/-- Let `E` be a CM field, `Ω` the algebraic closure of `ℚ` containing it, and `T` a set of finite
places such that the ideles that are units off `T` (the `T`-ideles) and the principal ideles
generate all finite ideles. Let `P ∉ T`, `P ≠ P̄`, have prime norm `1 + q * k`, and let a Frobenius
`σ` at a place `A` over `P` fix a `q`-th root of each element of a finite set `s` that generates the
`T`-units. Then there is a continuous character `χ` of `Gal(Ω/E)` with values in `ℤ/q` that takes
the value `1` at `hA.tameGenerator`, the generator of tame inertia at `A` fixed in
`New.IsPlaceOver.tameGenerator`. It satisfies `χ (Art x) = θ (x / x̄)` for the Artin map `Art` and a
character `θ` of the finite ideles that is trivial on `Eˣ` and on the `T`-ideles congruent to `1` at
`P`. -/
lemma New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {q k : ℕ} [NeZero q] {T : Set (FinPlace E)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {s : Finset (Additive (T.unit E))}
    (hs : Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤) {P : FinPlace E}
    (hp : P.q.Prime) (hk : P.q = 1 + q * k) (hPT : P ∉ T) (hP_ne_star : star P ≠ P)
    {A : ClosurePlace} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    (h_fix : ∀ u ∈ s, ∃ y : Ω, y ^ q = algebraMap E Ω (u.toMul : Eˣ) ∧ σ • y = y) :
    ∃ (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)),
      Continuous χ ∧
      χ hA.tameGenerator = ofAdd 1 ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      (∀ a ∈ idelesUnitOff T, v ((ideleAt P a).val - 1) < 1 → θ a = 1) ∧
      ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = θ (x / star x) := by
  -- The discrete logarithm at `P` kills the `T`-units, so extends to a character `θ` of the idele
  -- classes; the existence theorem turns `θ (x / star x)` into a Galois character.
  obtain ⟨u₀, hu₀_mem, hu₀_art, hu₀_gen, hu₀_unit⟩ := hA.exists_isTameUnit
  obtain ⟨lg, hlg_u₀, hlg_one, hlg_pow⟩ := exists_discreteLog hp hk hu₀_mem hu₀_gen
  have hlg_gen (u : Additive (T.unit E)) (hu : u ∈ s) :
      lg (ideleAt P (principalIdele u.toMul)) = 1 := by
    obtain ⟨y, hy, hy_fix⟩ := h_fix u hu
    exact hlg_pow _ (valuation_pow_sub_one_lt_one_of_isFrob hA hσ hk hPT u.toMul.property hy hy_fix)
  let lgT : T.unit E →* Multiplicative (ZMod q) :=
    (lg.comp (ideleAt P)).comp (principalIdele.domRestrict (T.unit E))
  have h_ker : lgT.ker.toAddSubgroup.toIntSubmodule = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact Submodule.span_le.2 hlg_gen
  have hlg_unit (x : Eˣ) (hx : x ∈ T.unit E) : lg (ideleAt P (principalIdele x)) = 1 :=
    Submodule.eq_top_iff'.1 h_ker (Additive.ofMul ⟨x, hx⟩)
  -- `lg.ker` is open, as it contains all powers with exponent its finite index
  have hlg_cont : Continuous lg :=
    .of_isOpen_ker lg (isOpen_of_forall_pow_mem index_ne_zero_of_finite lg.ker.pow_index_mem)
  obtain ⟨θ, hθ_cont, hθ_rat, hθ⟩ := exists_ideleClassChar_of_local h_gen hlg_cont hlg_unit
  let θ' : (𝔸f E)ˣ →* Multiplicative (ZMod q) := θ.comp (.id _ / starMulAut.toMonoidHom)
  have hθ'_rat (x : Eˣ) : θ' (principalIdele x) = 1 := by
    have h_conj : star (principalIdele x) = principalIdele (star x) := by
      ext1
      simp [principalIdele]
    change θ (principalIdele x / star (principalIdele x)) = 1
    rw [h_conj, ← map_div, hθ_rat]
  obtain ⟨χ, hχ_cont, hχ⟩ := exists_comp_artinMap Gal(Ω/E) θ'
    (hθ_cont.comp (continuous_id.div' continuous_star)) hθ'_rat
  refine ⟨χ, θ, hχ_cont, ?_, hθ_rat, fun a ha ha_one ↦ (hθ a ha).trans (hlg_one _ ha_one), hχ⟩
  -- the tame generator is the Artin symbol of `u₀` at `P`; its conjugate has component `1` at `P`
  have h_art : artinMap Gal(Ω/E) (locIdele P u₀) = hA.tameGenerator.1 := by
    rw [artinMap_locIdele, hA.artinAt_eq_of_localArtin_eq hu₀_art]
  have h_conj_mem : star (locIdele P u₀) ∈ idelesUnitOff T := by
    rw [star_locIdele]
    exact locIdele_mem_idelesUnitOff (by simpa using hu₀_unit)
  have hθ_conj : θ (star (locIdele P u₀)) = 1 := by
    rw [hθ _ h_conj_mem]
    simp [star_locIdele, hP_ne_star.symm]
  rw [hχ _ _ h_art]
  change θ (locIdele P u₀ / star (locIdele P u₀)) = ofAdd 1
  rw [map_div, hθ_conj, div_one, hθ _ (locIdele_mem_idelesUnitOff hu₀_unit)]
  simpa using hlg_u₀

/-- Let `q` be a unit at all places off `T`, let the places of `R` lie off `T`, and let `y x` be a
`q`-th root of `x`. Then an element of the normal closure of the inertia groups above `R` fixes the
`q`-th roots of unity and the roots `y u` of each element `u` of a set `s` of `T`-units. -/
lemma New.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {q : ℕ} [NeZero q] {T R : Set (FinPlace E)} (hRT : ∀ w ∈ R, w ∉ T)
    (hq : ∀ (w : FinPlace E) (A : ClosurePlace), w ∉ T → IsPlaceOver A w → A (q : Ω) = 1)
    {y : E → Ω} (hy : ∀ x : E, y x ^ q = algebraMap E Ω x) (s : Finset (Additive (T.unit E)))
    {z : Gal(Ω/E)} (hz_mem : z ∈ normalClosure (inertiaAbove R)) :
    z ∈ (cyclotomicCharMod Ω q).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ)) := by
  let U : Subgroup Gal(Ω/E) :=
    (cyclotomicCharMod Ω q).ker ⊓ ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ))
  -- the inertia groups in question lie in `U` together with all their conjugates
  have h_ine : inertiaAbove R ⊆ U.normalCore := by
    rintro g ⟨w, hw, A, hA, hg⟩ b
    have hA_conj : IsPlaceOver (b • A) w := hA.smul b
    have hq_unit : (b • A) (q : Ω) = 1 := hq w _ (hRT w hw) hA_conj
    refine ⟨cyclotomicCharMod_eq_one_of_mem_inertiaGroup (hg.conj b) hq_unit,
      mem_iInf.2 fun u ↦ ?_⟩
    -- `u` is a unit at `w`, so inertia above `w` fixes its `q`-th roots
    have hu_unit : w.valuation E (u.val.toMul : Eˣ) = 1 := u.val.toMul.property w (hRT w hw)
    exact Cohomology.inertia_fixes_root_of_unit (hg.conj b) hq_unit (hy _)
      (hA_conj.valuationVia_eq_one_iff.2 hu_unit) (by simp)
  exact U.normalCore_le (U.normalCore.normalClosure_le_normal h_ine hz_mem)

/-- Chebotarev gives auxiliary primes with prescribed Frobenius. Let `E` be a CM field in `Ω`, the
algebraic closure of `ℚ`, `ℓ` a prime (`New.ThePrime`), `S` and `R` finite sets of places of `E`,
and `W` a neighbourhood of an element `z` of the normal closure of the inertia groups at the places
of `R` that are outside `S ∪ S̄` and not above `ℓ`. Then there are a prime `P ∉ R ∪ R̄` of prime
norm and data `auxData`, made of a place `place` of `Ω`, elements `tameGenerator` and `frob` of
`Gal(Ω/E)` and a `character` to `ℤ / ℓ ^ N`, such that (a) `frob ∈ W` and `character` is trivial at
`frob`, and (b) `New.IsAuxPrimeDataAt` holds for every `T ⊆ S ∪ {v ∣ ℓ}`. -/
lemma New.Selmer.exists_isAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ℓ : ℕ}
    [ThePrime ℓ] (N : ℕ) (S : Finset (FinPlace E)) {R : Set (FinPlace E)} (hR_fin : R.Finite)
    {z : Gal(Ω/E)} {W : Set Gal(Ω/E)}
    (hz_mem : z ∈ normalClosure (inertiaAbove (R \ (Set.conjClosure S ∪ placesDividing E ℓ))))
    (hW : W ∈ nhds z) :
    ∃ P : FinPlace E, P ∉ R.conjClosure ∧
      P.q.Prime ∧
      ∃ auxData : AuxPrimeData E (ℓ ^ N),
        -- (a)
        auxData.frob ∈ W ∧ auxData.character auxData.frob = 1 ∧
        -- (b)
        ∀ T : Set (FinPlace E), T ⊆ ↑S ∪ placesDividing E ℓ → IsAuxPrimeDataAt T P auxData := by
  -- Take a finite `T` containing `S`, its conjugate and the places above `ℓ`, but no other place of
  -- `R`, whose ideles map onto the idele classes. The open group `U` fixing the `ℓ ^ N`-th roots of
  -- the `T`-units contains `z`; Chebotarev gives `P` with its Frobenii in `U` and in `W`. This
  -- gives the character `χ`; correct the Frobenius by tame inertia so that `χ` is trivial at it.
  obtain ⟨T, hT, hST, hRT, h_gen⟩ :=
    exists_sup_idelesUnitOff_eq_top (↑S ∪ placesDividing E ℓ).toFinite.conjClosure R hR_fin
  -- `ℓ` is a unit above the places off `T`
  have hℓ {w : FinPlace E} {A : ClosurePlace} (hw : w ∉ T) (hA : IsPlaceOver A w) :
      A (ℓ ^ N : ℕ) = 1 := by
    have hℓw : ↑ℓ ∉ w.asIdeal := fun h ↦ hw (hST (.inl (.inr h)))
    simp [hA.valuation_natCast_eq_one_iff, hℓw]
  -- the `T`-units are finitely generated, say by `s`
  obtain ⟨h_finite, -⟩ := SUnit.dirichlet_unit_theorem (K := E) hT
  obtain ⟨s, hs⟩ : ∃ s : Finset (Additive (T.unit E)),
      Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤ := h_finite.fg_top
  have h_root (x : E) : ∃ y : Ω, y ^ ℓ ^ N = algebraMap E Ω x :=
    Variety.IsAbsIntegrallyClosed.exists_pow_eq (ℓ ^ N) (algebraMap E Ω x)
  choose y hy using h_root
  -- `U` fixes the roots of unity of order `ℓ ^ N` and the roots of the generators of the `T`-units
  let U : Subgroup Gal(Ω/E) :=
    (cyclotomicCharMod Ω (ℓ ^ N)).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ))
  have hU_open : IsOpen (SetLike.coe U) := isOpen_ker_cyclotomicCharMod.1.inter
    (by simp [isOpen_iInter_of_finite, stabilizer_isOpen_of_isIntegral])
  -- the inertia groups in question sit at places off `T`, so `z` lies in `U`
  have hz : z ∈ U := by
    refine mem_ker_inf_stabilizer_of_mem_normalClosure ?_ (fun _ _ ↦ hℓ) hy s hz_mem
    rintro w ⟨hwR, hw⟩ hwT
    have hw_conj : w ∈ (↑S ∪ placesDividing E ℓ).conjClosure := hRT w hwR hwT
    simp_all
  -- Chebotarev: `P ≠ P̄` off `T ∪ R ∪ R̄` of prime norm, `A` over `P` and a Frobenius `σ` at `A`;
  -- every Frobenius at `A` lies in `U` and has `W` as a neighbourhood (`h_frob`)
  obtain ⟨P, hP, hp, A, hA, σ, ⟨⟨hσ_cyc, hσ_root⟩, -⟩, hσ, h_frob⟩ := chebotarev
    (hU_open.inter (isOpen_setOfPred_eventually_nhds (p := (· ∈ W)))) ⟨z, hz, hW⟩
    ((hT.union hR_fin.conjClosure).union (finite_prime_q_star_eq E))
  have hPT : P ∉ T := fun h ↦ hP (.inl (.inl h))
  have hP_ne_star : star P ≠ P := fun h ↦ hP (.inr ⟨hp, h⟩)
  -- `σ` fixes the roots of unity, so the norm of `P` is `1` modulo `ℓ ^ N`
  have h_norm : P.q ≡ 1 [MOD ℓ ^ N] := (hσ.mem_ker_cyclotomicCharMod_iff (hℓ hPT hA)).1 hσ_cyc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.q = 1 + ℓ ^ N * k := (modEq_iff_exists_eq_add hp.pos).1 h_norm.symm
  obtain ⟨χ, θ, hχ_cont, hχ_tg, hθ_rat, hθ_one, hχ⟩ :=
    exists_anticyclotomicChar_of_frob_fixes_roots h_gen hs hp hk hPT hP_ne_star hA hσ
      fun u hu ↦ ⟨y (u.toMul : Eˣ), hy _, mem_iInf.1 hσ_root ⟨u, hu⟩⟩
  -- multiply `σ` by a power of the tame generator to get a Frobenius `τ` at which `χ` is trivial
  let τ : Gal(Ω/E) := σ * hA.tameGenerator.1 ^ (χ σ⁻¹).toAdd.val
  have hτ : IsFrob A P.q τ := by simpa using hσ.mul_iff.2 (pow_mem hA.tameGenerator.2 _)
  have hχτ : χ τ = 1 := by simp [τ, hχ_tg, ← ofAdd_nsmul]
  obtain ⟨-, hτW⟩ := h_frob τ hτ
  have hχ_lc : IsLocallyConstant χ := fun V ↦ hχ_cont.isOpen_preimage V (isOpen_discrete V)
  refine ⟨P, fun h ↦ hP (.inl (.inr h)), hp, ⟨A, hA.tameGenerator, τ, χ⟩, hτW.self_of_nhds, hχτ,
    fun T' hT' ↦ ?_⟩
  have hT'T : T'.conjClosure ⊆ T :=
    (Set.union_subset_union hT' (Set.preimage_mono hT')).trans hST
  refine ⟨⟨hχ_lc, θ, hθ_rat, fun a ha ha_one ↦ ?_, hχ⟩, h_norm, hA, hτ,
    fun h ↦ hPT (hT'T (.inl h)), hP_ne_star, hA.tameGenerator.2, hχ_tg, rfl⟩
  -- an idele that is a unit off `T'.conjClosure ⊆ T` and `≡ 1` at `P` is killed by `θ`
  exact hθ_one a (idelesUnitOff_mono hT'T ha) (ha_one P ⟨rfl, fun h ↦ hPT (hT'T h)⟩)

end AnticyclotomicChar

/-!
## Auxiliary primes with slopes, and ties

Statements about a prime and its conjugate are indexed by `b : Bool` through `New.idOrConjInv`.

* `New.Selmer.pointChar`: the character `g ↦ ∏ j, y j ^ h j g` for `q`-th roots of unity `y j`.
-/

namespace New.Selmer

open IsDiscreteValuationRing Module Fintype Matrix.Module

open scoped Classical in
/-- The set `S ∪ J ∪ J̄` of places, for finite sets `S` and `J`. -/
@[grind] def unionWithConj {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S J : Finset (FinPlace E)) :
    Finset (FinPlace E) :=
  S ∪ (J ∪ J.image star)

/-- The character `g ↦ ∏ j, y j ^ h j g` of `G`, for characters `h j` to `ℤ/q` and `q`-th roots of
unity `y j`. -/
@[simps] def pointChar {G O σ : Type} [CommRing O] [Fintype σ] [Monoid G] {q : ℕ} [NeZero q]
    (h : σ → G →* Multiplicative (ZMod q)) (y : σ → O) (hy : ∀ j : σ, y j ^ q = 1) : G →* O where
  toFun g := ∏ j : σ, y j ^ (h j g).toAdd.val
  map_one' := by simp
  map_mul' := by simp [ZMod.val_add, ← pow_eq_pow_mod, hy, pow_add, Finset.prod_mul_distrib]

/-- The reduction of the matrix representation `ρ` modulo `l ^ M`. -/
def reduceModPow {G O n : Type} [CommRing O] [Fintype n] [DecidableEq n] [Monoid G] (l M : ℕ)
    (ρ : G →* Matrix n n O) : G →* Matrix n n (QuotSpan (l ^ M : O)) :=
  (algebraMap O (QuotSpan (l ^ M : O))).mapMatrix.toMonoidHom.comp ρ

open scoped Classical in
/-- A set of tied primes for the finite set `S₀` of places records the auxiliary primes chosen so
far: a set `J` that consists of a first prime `P₀`, whose Frobenius element lies in `W`, and later
primes. Each prime `v ∈ J` carries the data `(x v).1` (place, Frobenius element, tame generator,
character to `ℤ / ℓ ^ N`) and a slope `(x v).2 i` for each datum `i`. One set `J` serves all data:
the primes chosen for datum `i` are those with a nonzero slope, and there the Frobenius elements
satisfy the given condition `U i` (typically: they act trivially on the datum `i`). -/
structure IsTiedPrimes (ℓ : ℕ) {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
    (S₀ : Finset (FinPlace E)) (U : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) (N : ℕ)
    (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) : Prop where
  /-- `J` is a set of auxiliary primes for `S₀`. -/
  auxiliary : IsAuxiliary S₀ J
  /-- The first prime `P₀` lies in `J`. -/
  first_mem : P₀ ∈ J
  /-- At each `v ∈ J` the first component is a place over `v`, a Frobenius, the tame generator
  and the character attached to them. -/
  isAuxPrimeDataAt : ∀ v ∈ J, IsAuxPrimeDataAt (placesDividing E ℓ) v (x v).1
  /-- For `v ≠ P₀` in `J`, the Frobenius at `v` has value `1` in `ℤ / ℓ ^ N` under the character of
  `P₀` and value `0` under the characters of the other primes of `J`. -/
  char_frob_eq_ite : ∀ v ∈ J, v ≠ P₀ → ∀ w ∈ J,
    (x w).1.character (x v).1.frob = if w = P₀ then Multiplicative.ofAdd 1 else 1
  /-- The Frobenius element of the first prime lies in `W`. -/
  first_frob_mem : (x P₀).1.frob ∈ W
  /-- The first prime has slope `0` for every datum. -/
  first_slope : (x P₀).2 = 0
  /-- The primes of `S₀` and the later primes do not divide the norm of the first prime, so that the
  Greenberg–Wiles count can choose its extra primes away from the first prime. -/
  notMem_placesDividing : ∀ v : FinPlace E, v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀ → v ∉ placesDividing E P₀.q
  /-- Where the slope for datum `i` at `v` is not zero, `U i` holds at `φ_v = (x v).1.frob` and at
  `φ_v^{-c}`. -/
  frob_of_slope_ne_zero : ∀ v ∈ J, ∀ i : ι,
    (x v).2 i ≠ 0 → U i (x v).1.frob ∧ U i (conjGal (x v).1.frob)⁻¹

/-- If a tied prime has a nonzero slope, its Frobenius `φ_v` and the inverse `φ_v^{-c}` of its
conjugate satisfy the chosen condition. -/
lemma IsTiedPrimes.apply_idOrConjInv_of_slope_ne_zero {ℓ : ℕ} {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] {S₀ : Finset (FinPlace E)} {U : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ}
    {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} (hJ : IsTiedPrimes ℓ S₀ U W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) {i : ι} (h_slope : (x v).2 i ≠ 0) (b : Bool) :
    U i (idOrConjInv b (x v).1.frob) := by
  obtain ⟨h_frob, h_conj⟩ := hJ.frob_of_slope_ne_zero v hv i h_slope
  cases b
  exacts [h_conj, h_frob]

/-- The ties `z(γ_w) = s • z(φ_w)` of datum `i`, for `v ∈ J` with slope `s = (x v).2 i` and
`w = v, v̄`, as formal combinations of group elements with matrix coefficients, where
`γ_v = (x v).1.tameGenerator` and `φ_v = (x v).1.frob`; at `v̄` the elements are `γ_v^{-c}` and
`φ_v^{-c}`. -/
def tieRelations {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [DecidableEq n] {q : ℕ}
    (J : Finset (FinPlace E)) (x : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) :
    Set (Gal(Ω/E) →₀ Matrix n n O) :=
  Set.range fun p : J × Bool ↦
    Finsupp.single (idOrConjInv p.2 (x p.1).1.tameGenerator) 1 -
      Finsupp.single (idOrConjInv p.2 (x p.1).1.frob) ((x p.1).2 i • 1)

/-- If `τ` is inertial at a place over `P` and `S` contains `P` and its conjugate, then `τ` and
`τ^{-c}` (the two values of `New.idOrConjInv b τ`) lie in inertia groups above `S`. -/
lemma idOrConjInv_mem_inertiaAbove {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {A : ClosurePlace}
    {P : FinPlace E} {S : Set (FinPlace E)} {τ : Gal(Ω/E)} (hA : IsPlaceOver A P)
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) A) (hS : P ∈ S ∧ star P ∈ S) (b : Bool) :
    idOrConjInv b τ ∈ inertiaAbove S := by
  cases b
  · -- The element `τ^c` is inertial at the conjugate place, over `star P`; so is its inverse.
    exact ⟨star P, hS.2, conjPlace A, hA.conjPlace_star, inv_mem hτ.conjPlace_conjGal⟩
  · exact ⟨P, hS.1, A, hA, hτ⟩

end New.Selmer

end

end GrhPort2

-- New.Congruences.FirstOrder.EvenClasses
section GrhPort3

/-!
# Even classes and auxiliary places for Selmer cocycles

The file concerns cocycles of `Gal(Ω/E)` in the twists `O/ℓ^ν(-e)`. Here `Ω` is the algebraic
closure of `ℚ`, `E ⊆ Ω` is a CM field containing the `5040`-th roots of unity
(`New.CMFieldWithRoot5040`), and `O` is the ring of integers of a finite Galois extension of `ℚ_ℓ`
(`New.CoeffRing`). Further, `cyc` is the `ℓ`-adic cyclotomic character (`New.cyclotomicChar`),
`cyc mod N` is the one modulo `N` (`New.cyclotomicCharMod`), and `g^c = conjGal g` is the conjugate
of `g` by the chosen complex conjugation. The reciprocity law for even classes is in
`New.Congruences.FirstOrder.KummerMaps`.

## Main definitions and results

* `New.Selmer.evenClasses`: the even classes, that is the cocycles unramified off `ℓ` and a set of
  places and its conjugate that are invariant under `g ↦ g^c` and zero on the kernel of
  `cyclotomicChar` in the decomposition groups above `ℓ`.
* `New.Selmer.IsTameGeneratorFamily`: places `w j` off `ℓ`, tame generators `τ j`, and `φ j` fixing
  `μ_{ℓ^ν}`; `New.Selmer.withConjInv f` doubles a family by the `(f j ^ c)⁻¹`, which serve the
  conjugate places.
* `New.Selmer.IsPrimeTriangle`: an even class that kills the earlier elements `τ i`, and `φ i` of
  the same exponent, is killed at `τ j` up to a bounded power of `ℓ`.
* `New.Selmer.IsAuxTwist`: an auxiliary set of places with an anticyclotomic character whose values
  at tame generators are not too close to `1`.
* `New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`: killing the doubled tame
  generators removes the ramification at the places `w j` and their conjugates.
* `New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses`: to show that an element `b` of
  `O / ℓ ^ ν` vanishes, given an even class `c`, it is enough to test `b` with the additive maps `u`
  to `ℤ/ℓ ^ ν` for which `u ∘ c` is a cocycle of the twist `-e`; in fact every `u` has this
  property.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles of `ρ` with values in `B` that
  are unramified outside `S` and satisfy the relations `L`.
* `New.Selmer.tateTwist ℓ E O e`: the character `cyclotomicInv ℓ E O ^ e` as `1 × 1` matrices, where
  `cyclotomicInv` is `cyc⁻¹` with values in `O`.
* `New.Selmer.shaLocalSet ℓ E 1`: the elements of decomposition groups above `ℓ` with `cyc = 1`.
* `New.Z1` and `New.charRep`: the continuous cocycles of a representation, and the representation
  given by scalars through a character.
-/

namespace New.Selmer

open PadicInt

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The even classes of exponent `e` for a set `S` of places: the locally constant cocycles
`c : Gal(Ω/E) → O/ℓ^ν(-e)` (values indexed by `Unit`) that are unramified outside the places above
`ℓ`, `S` and its conjugate, satisfy `c (conjGal g) = c g` (where `conjGal g` is the conjugate of `g`
by complex conjugation), and vanish on the elements with trivial cyclotomic character of the
decomposition groups above `ℓ` (`shaLocalSet ℓ E 1`). -/
def evenClasses (O : CoeffRing ℓ) (S : Set (FinPlace E)) (ν : ℕ) (e : ℕ) :
    Set (Gal(Ω/E) → Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)) :=
  {c ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ ∪ Set.conjClosure S) ∅
    (QuotSpan (ℓ ^ ν : ↑O)) |
    (∀ g : Gal(Ω/E), c (conjGal g) = c g) ∧ ∀ g ∈ shaLocalSet ℓ E 1, c g = 0}

/-- The `τ j` are tame generators at the places `w j` of `E`, with auxiliary elements `φ j`: each
`w j` is a finite place not above `ℓ`, `φ j` fixes the `ℓ ^ ν`-th roots of unity, and `τ j` is the
chosen generator of tame inertia at some place of the algebraic closure `Ω` over `w j`. -/
def IsTameGeneratorFamily (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) : Prop :=
  ∀ j : J,
    w j ∉ placesDividing E ℓ ∧
    cyclotomicCharMod Ω (ℓ ^ ν) (φ j) = 1 ∧
    ∃ A : ValuationSubring Ω, ∃ h : IsPlaceOver A (w j), h.tameGenerator = τ j

/-- The family indexed by two copies `J × Bool` of `J`, with value `τ j` at `(j, true)` and
`(conjGal (τ j))⁻¹` at `(j, false)`; see `withConjInv_true` and `withConjInv_false`. -/
noncomputable abbrev withConjInv (τ : J → Gal(Ω/E)) (k : J × Bool) : Gal(Ω/E) :=
  idOrConjInv k.2 (τ k.1)

lemma withConjInv_true (τ : J → Gal(Ω/E)) (j : J) : withConjInv τ (j, true) = τ j := rfl

lemma withConjInv_false (τ : J → Gal(Ω/E)) (j : J) :
    withConjInv τ (j, false) = (conjGal (τ j))⁻¹ :=
  rfl

/-- A triangle of primes: places `w j` off `ℓ`, with elements `τ j` and `φ j`, indexed by a finite
linear order `J`. The place `w j` serves the exponent `ty j`, where `0 < ty j < t` and `ty` is
monotone, and `a` is a fixed element of `Gal(Ω/E)`. In the application `a` generates this group
modulo the kernel of the cyclotomic character, and `φ j` is a Frobenius element at the place of the
tame generator `τ j`.
* `exists_test_points`: a finite set `s` of elements with trivial cyclotomic character, with
`(#J + #s + 1) * h ≤ c`, detects together with `a` the cocycles unramified off `ℓ`; for each
exponent and each `g` in `s`, the even classes unramified off `ℓ` take at some `φ j` of that
exponent twice their value at `g`.
* `prod_dvd`: the element `a` separates the powers `u ^ e`, `e < t`, of
`u = cyclotomicChar Ω ℓ a⁻¹`, up to `ℓ ^ h`. -/
structure IsPrimeTriangle (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) (a : Gal(Ω/E))
    [LinearOrder J] [Fintype J] (t : ℕ) (ty : J →o {e : Fin t // 0 < (e : ℕ)}) (h c : ℕ) :
    Prop where
  /-- The `w j` are places off `ℓ` with tame generators `τ j`, and the `φ j` fix the `ℓ ^ ν`-th
  roots of unity (`New.Selmer.IsTameGeneratorFamily`). -/
  isTameGeneratorFamily : IsTameGeneratorFamily ν w τ φ
  /-- There is a finite set `s` of test points with trivial cyclotomic character and
  `(#J + (#s + 1)) h ≤ c`. A locally constant cocycle in `O/ℓ^ν(-e)` unramified off `ℓ` that
  vanishes at `a` and on `s` is zero, for all `O` and `e`. For each exponent `e` and each `g` in `s`
  there is a `j` of exponent `e` with `z (φ j) = 2 z(g)` for all even classes `z` unramified off
  `ℓ`. -/
  exists_test_points : ∃ s : Finset Gal(Ω/E),
    (∀ g ∈ s, cyclotomicChar Ω ℓ g = 1) ∧
    (Fintype.card J + (s.card + 1)) * h ≤ c ∧
    (∀ (O : CoeffRing ℓ) (e : ℕ),
      ∀ z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)),
      z a = 0 → (∀ g ∈ s, z g = 0) → z = 0) ∧
    ∀ e : {e : Fin t // 0 < (e : ℕ)}, ∀ g ∈ s, ∃ j : J, ty j = e ∧
      ∀ O : CoeffRing ℓ, ∀ z ∈ evenClasses O ∅ ν e, z (φ j) = 2 • z g
  /-- For `e < t` and `u = cyclotomicChar Ω ℓ a⁻¹`, the product in `ℤ_[ℓ]` of `u ^ e - u ^ k` over
  `k < t`, `k ≠ e`, divides `ℓ ^ h`. -/
  prod_dvd (e : Fin t) :
    ∏ k ∈ ({e}ᶜ : Finset (Fin t)),
      ((cyclotomicChar Ω ℓ a⁻¹ ^ (e : ℕ)).val - (cyclotomicChar Ω ℓ a⁻¹ ^ (k : ℕ)).val) ∣ ℓ ^ h
  /-- If an even class `z` of exponent `ty j` for the places `w` kills `τ i` for all `i < j`, and
  `φ i` for the `i < j` with the same exponent as `j`, then `ℓ ^ h` kills `z (τ j)`. -/
  pow_smul_eq_zero (O : CoeffRing ℓ) (j : J) : ∀ z ∈ evenClasses O (Set.range w) ν (ty j),
    (∀ i < j, z (τ i) = 0 ∧ (ty i = ty j → z (φ i) = 0)) → ℓ ^ h • z (τ j) = 0
  /-- For `0 < e < t`, the element `4 (cyclotomicInv ℓ E O a ^ e - 1)²` of `O` divides `ℓ ^ h`. -/
  four_mul_sq_dvd (O : CoeffRing ℓ) (e : {e : Fin t // 0 < (e : ℕ)}) :
    4 * (cyclotomicInv ℓ E O a ^ (e : ℕ) - 1) ^ 2 ∣ (ℓ ^ h : ↑O)

/-- The set of places `Q` is auxiliary for `S` (`New.IsAuxiliary`: its places have prime norm, they
and their conjugates are off `S`, and their conjugates are off `Q`), no place of `Q` lies above `ℓ`,
and `ψ` is anticyclotomic of modulus `Q` (`New.IsFromU1`: it comes from the norm-one torus).
Moreover, for some choice of tame generators `σ P` at places over the `P` in `Q`, the sum of the
`ℓ`-adic valuations of `ψ (σ P) - 1` is at most `c`. -/
def IsAuxTwist (S : Finset (FinPlace E)) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (c : ENNReal) :
    Prop :=
  IsAuxiliary S Q ∧
  IsFromU1 (placesDividing E ℓ) Q ψ ∧
  ∃ σ : Q → Gal(Ω/E), IsTameGeneratorFamily 0 ((↑) : Q → _) σ 1 ∧ ∑ k : Q, ellVal (ψ (σ k) - 1) ≤ c

/-- Let `ℓ` be a prime and `E` a CM field, embedded in the algebraic closure `Ω` of `ℚ`, that
contains the `5040`-th roots of unity. The value of the `ℓ`-adic cyclotomic character at any element
`a` of `Gal(Ω/E)` is congruent to `1` modulo `4` in `ℤ_[ℓ]`. -/
lemma four_dvd_cyclotomicChar_sub_one {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
    [CMFieldWithRoot5040 E] (a : Gal(Ω/E)) :
    (2 ^ 2 : ℤ_[ℓ]) ∣ (cyclotomicChar Ω ℓ a).val - 1 := by
  obtain rfl | h_odd := (Fact.out : ℓ.Prime).eq_two_or_odd'
  · -- `E` contains a primitive `5040`-th root of unity, which `a` fixes, and `4 ∣ 5040`.
    obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
    have h_fix : (cyclotomicCharMod Ω 5040 a).1 = (1 : ℕ) :=
      cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap E Ω).injective)
        (by simp)
    exact (pow_dvd_cyclotomicChar_sub_iff 2).2 (cyclotomicCharMod_eq_of_dvd (by norm_num) h_fix)
  · -- For odd `ℓ`, `2` is a unit of `ℤ_[ℓ]`.
    have h_unit : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
      isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_two_right.2 h_odd))
    exact (h_unit.pow 2).dvd

/-- The Tate twist `cyc^(-e)` with values in a `ℤ_[ℓ]`-algebra `Λ` is trivial on the kernel of the
`ℓ`-adic cyclotomic character `cyc`. -/
lemma tateTwist_eq_one_of_cyclotomicChar_eq_one {ℓ : ℕ} [ThePrime ℓ] {E Λ : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing Λ] {e : ℕ} [Algebra ℤ_[ℓ] Λ] {g : Gal(Ω/E)}
    (hg : cyclotomicChar Ω ℓ g = 1) : tateTwist ℓ E Λ e g = 1 := by
  simp [tateTwist, cyclotomicInv, hg]

/-- Let the places `w j` of `E` be off `ℓ`, each `τ j` a generator of tame inertia at `w j`, and
each `φ j` an element fixing the `ℓ ^ ν`-th roots of unity (`hw`). Then the inverse `ℓ`-adic
cyclotomic character with values in `O` is trivial on `withConjInv τ`, and all its powers are
congruent to `1` modulo `ℓ ^ ν` on `withConjInv φ`. -/
lemma IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd {ℓ : ℕ} [ThePrime ℓ]
    {E J : Type} [Field E] [CMFieldWithRoot5040 E] {ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    (hw : IsTameGeneratorFamily ν w τ φ) (O : CoeffRing ℓ) (k : J × Bool) :
    cyclotomicInv ℓ E O (withConjInv τ k) = 1 ∧
    ∀ e : ℕ, (ℓ ^ ν : ↑O) ∣ cyclotomicInv ℓ E O (withConjInv φ k) ^ e - 1 := by
  -- The cyclotomic character is invariant under `conjGal`, so only `τ j` and `φ j` matter.
  obtain ⟨h_off, h_fix, A, hA, hτ⟩ := hw k.1
  refine ⟨?_, fun e ↦ ?_⟩
  · -- `τ j` lies in an inertia group at `w j`, which is not above `ℓ`.
    have h_cyc_τ : cyclotomicChar Ω ℓ (τ k.1) = 1 := by
      rw [← hτ]
      exact cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨w k.1, h_off, A, hA, hA.tameGenerator.2⟩
    cases hk : k.2 <;> simp [idOrConjInv, cyclotomicInv, hk, h_cyc_τ]
  · -- `φ j` fixes the roots of unity of order `ℓ ^ ν`.
    have h_mod : (cyclotomicCharMod Ω (ℓ ^ ν) ((withConjInv φ k)⁻¹ ^ e)).1 = (1 : ℕ) := by
      cases hk : k.2 <;> simp_all [idOrConjInv, cyclotomicCharMod_prime_pow_eq]
    have h_dvd : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicChar Ω ℓ ((withConjInv φ k)⁻¹ ^ e)).val - (1 : ℕ) :=
      (pow_dvd_cyclotomicChar_sub_iff ν).2 h_mod
    simpa [cyclotomicInv] using map_dvd (algebraMap ℤ_[ℓ] O) h_dvd

/-- Killing tame generators removes ramification. Let `E` be a CM field in the algebraic closure `Ω`
of `ℚ`, let the places `w j` of `E` be off the prime `ℓ`, with generators `τ j` of tame inertia
(`hw`), and let the representation `ρ` over `Λ` be trivial on those elements of inertia groups off
`S` that have trivial `ℓ`-adic cyclotomic character. The Selmer module `selmerModule ρ T L B`
consists of the locally constant cocycles `c` of `ρ` with values in `B ^ n` that are unramified off
`T` and obey the linear relations `∑ g, r g • c g = 0` for `r` in `L`. Let `c` be such a cocycle
modulo `ℓ ^ e`, where `T` is contained in the union of `S`, the `w j` and their complex conjugates.
If `c` vanishes at the `τ j` and the `(conjGal (τ j))⁻¹` (`conjGal` is conjugation by complex
conjugation), then `c` is unramified off `S`, so it lies in the Selmer module of `S` and `L`. -/
lemma IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero {ℓ : ℕ} [ThePrime ℓ] {E Λ J : Type}
    [Field E] [CMFieldWithRoot5040 E] [CommRing Λ] {e ν : ℕ} {w : J → FinPlace E}
    {τ φ : J → Gal(Ω/E)} (hw : IsTameGeneratorFamily ν w τ φ) {n : Type} [Fintype n]
    [DecidableEq n] {ρ : Gal(Ω/E) →* Matrix n n Λ}
    {c : Gal(Ω/E) → n → QuotSpan ((ℓ : Λ) ^ e)} {S T : Set (FinPlace E)}
    {L : Set (Gal(Ω/E) →₀ Matrix n n Λ)} (hc : c ∈ selmerModule ρ T L (QuotSpan (ℓ ^ e : Λ)))
    (hτ_zero : ∀ i : J × Bool, c (withConjInv τ i) = 0)
    (hT : T ⊆ S ∪ Set.conjClosure (Set.range w))
    (hρ_inertia_cyc_ker : ∀ g ∈ inertiaAbove Sᶜ, cyclotomicChar Ω ℓ g = 1 → ρ g = 1) :
    c ∈ selmerModule ρ S L (QuotSpan (ℓ ^ e : Λ)) := by
  -- Only the places `v = w j` and `v = star (w j)` off `S` have to be removed.
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hc Set.Subset.rfl fun v hv ↦ ?_
  have hv_new : v ∈ Set.conjClosure (Set.range w) := (hT hv.1).resolve_left hv.2
  obtain ⟨j, hvj⟩ : ∃ j : J, v = w j ∨ v = star (w j) := by grind [star_star]
  obtain ⟨h_off, -, A, hA, hτ⟩ := hw j
  -- Such a place is not above `ℓ` (`star_mem_placesDividing`), so the cyclotomic character and
  -- hence `ρ` are unramified there.
  have hv_off : v ∉ placesDividing E ℓ := by grind
  have h_unram : ∀ g ∈ inertiaAbove {v}, ρ g = 1 := by
    rintro g ⟨v', rfl, B, hB, hgB⟩
    exact hρ_inertia_cyc_ker g ⟨v', hv.2, B, hB, hgB⟩
      (cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v', hv_off, B, hB, hgB⟩)
  -- By `exists_conj_side_detects`, for one of the two elements `withConjInv τ (j, b)` a cocycle
  -- that kills it vanishes on inertia above `v`; and `c` kills both.
  have h_torsion : ∀ x : QuotSpan (ℓ ^ e : Λ), ℓ ^ e • x = 0 := nsmul_quot_eq_zero dvd_rfl
  obtain ⟨b, A', -, h_side⟩ := exists_conj_side_detects h_torsion hA h_off h_unram hvj
  rw [hτ] at h_side
  exact (h_side c hc (hτ_zero (j, b))).1

end New.Selmer

/-! ## Detecting even classes modulo ℓ^ν -/

/-- Let `c` be an even class of exponent `e`: a locally constant cocycle of `Gal(Ω/E)` in
`O / ℓ ^ ν` for the `-e`-th power of the cyclotomic character, unramified outside `ℓ`, `S` and their
conjugates, invariant under conjugation by complex conjugation, and zero on the kernel of the
cyclotomic character in the decomposition groups above `ℓ`. If an element `b` of `O / ℓ ^ ν` is
killed by every additive map `u` to `ℤ/ℓ ^ ν` for which `u ∘ c` is a continuous cocycle (`New.Z1`)
for the `-e`-th power of the cyclotomic character modulo `ℓ ^ ν`, then `b = 0`. -/
lemma New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses {ℓ : ℕ} [ThePrime ℓ] {E : Type}
    [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing ℓ} {S : Set (FinPlace E)} {ν e : ℕ}
    {b : Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)}
    {c : Gal(Ω/E) → Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)}
    (hc : c ∈ evenClasses (E := E) O S ν e)
    (h_hom_zero : ∀ u : (Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)) →+
        ZMod (ℓ ^ ν),
      (fun g : Gal(Ω/E) ↦ u (c g)) ∈
          Z1 (charRep (ZMod (ℓ ^ ν)) (cyclotomicCharMod Ω (ℓ ^ ν) ^ e)⁻¹) →
        u b = 0) :
    b = 0 := by
  -- Characters with values in `ℚ/ℤ` separate points, and on an `ℓ ^ ν`-torsion group each of them
  -- factors through `ℤ/ℓ ^ ν`. So it is enough that `u b = 0` for all `u` to `ℤ/ℓ ^ ν`.
  have h_torsion (x : Unit → QuotSpan (ℓ ^ ν : ↑O)) : ℓ ^ ν • x = 0 :=
    funext fun j ↦ nsmul_quot_eq_zero dvd_rfl (x j)
  obtain ⟨h_cocycle, -, -, h_const⟩ := mem_selmerModule_iff.1 hc.1
  refine QZ.eq_zero_of_forall_hom_eq_zero fun v ↦ ?_
  obtain ⟨u, rfl⟩ := (QZ.bijective_ofZMod_comp h_torsion).2 v
  -- It remains to see that `u ∘ c` is a continuous cocycle for the `-e`-th power of the cyclotomic
  -- character modulo `ℓ ^ ν`.
  suffices hu : u b = 0 by simp [hu]
  refine h_hom_zero u ⟨(IsLocallyConstant.comp h_const u).continuous, fun g g' ↦ ?_⟩
  -- The `ℓ`-adic character acts on `ℤ/ℓ ^ ν` through the one modulo `ℓ ^ ν`; both are taken
  -- at `g⁻¹ ^ e`.
  have h_twist : u ((cyclotomicChar Ω ℓ g⁻¹).val ^ e • c g') =
      (cyclotomicCharMod Ω (ℓ ^ ν) (g ^ e)⁻¹).val * u (c g') := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, inv_pow,
      map_cyclotomicChar_smul u ν (fun y ↦ by simp [CharP.cast_eq_zero]), nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  simpa [h_cocycle, tateTwist, cyclotomicInv, charRep, ← map_pow, ← map_inv, -map_smul] using
    h_twist

end GrhPort3

-- New.Congruences.FirstOrder.TateTwistCocycles
section GrhPort4

/-!
# Cocycles of Tate twists: the even part and the triangle cost

This file studies cocycles of `Gal(Ω/E)` with values in a twist `(O/ℓ^ν)(-e)`
(`New.Selmer.tateTwist`). It shows that the even part of a cocycle lies in the even classes.
It shows that a cocycle that obeys the crystalline relations above `ℓ` vanishes on
`New.Selmer.shaLocalSet`. It also shows that a triangle of primes gives a triangle cost.

## Main definitions and results

* `New.Selmer.add_conjGal_mem_evenClasses`: let `e ≠ 0`, and let a cocycle with values in
  `(O/ℓ^ν)(-e)` be unramified off ℓ, S and S̄ and zero on `New.Selmer.shaLocalSet`. Then its even
  part `c + c ∘ New.conjGal` lies in `New.Selmer.evenClasses`.
* `New.Selmer.hasTriangleCost_tateTwist`: let the tame generator family `w j`, with elements `τ j`,
  `φ j` and exponents `ty j`, form a triangle for `g₀` that holds up to `ℓ ^ h`
  (`New.Selmer.IsPrimeTriangle`), and let `e < t`. Let `Z` be a module of cocycles with values in
  `(O/ℓ^ν)(-e)`, unramified off `ℓ`, the `w j` and their conjugates, and let
  `cyclotomicInv g₀ ^ e - 1` kill the value at `g₀` of each member unramified off `ℓ`. Then the
  triangle cost of `Z` (`New.Selmer.HasTriangleCost`) is bounded by its length relative to the
  cocycles obeying the crystalline relations plus the length of the odd classes.

Notions from other files:
* `New.Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `New.Selmer.cyclotomicInv` of the cyclotomic character. `New.conjGal`: the map g ↦ g^c = cgc,
  with c the chosen complex conjugation.
* `New.Selmer.shaLocalSet`: the union of the inertia groups above `ℓ` if `e = 0`; otherwise the
  elements of the decomposition groups above `ℓ` with trivial cyclotomic character.
* `New.Selmer.evenClasses`, `New.Selmer.shaOdd`: cocycles in `(O/ℓ^ν)(-e)` with local conditions
  above `ℓ`. Even classes are invariant under `New.conjGal`; odd classes are unramified off `ℓ` and,
  if `e ≠ 0`, change sign under it.
* `New.Selmer.IsPrimeTriangle`: a linearly ordered tame generator family `w j` with monotone
  exponents `ty j`. An even class of exponent `ty j` that kills the earlier `τ i`, and the earlier
  `φ i` of the same exponent, has its value at `τ j` killed by `ℓ ^ h`. Finitely many test points
  and `g₀` detect the cocycles unramified off `ℓ`, and `g₀` separates the characters up to `ℓ ^ h`.
* `New.Selmer.HasTriangleCost Z τ τ' φ φ' I C b`: for the members `Z₀` of `Z` that vanish on some
  set, agreement at the earlier pairs `τ i`, `τ' i` and, for `i ∈ I`, `φ i`, `φ' i` gives agreement
  at `τ j`, `τ' j` up to `C` for `j ∈ I`. The length of `Z / Z₀`, plus the length modulo `C`-torsion
  of any submodule of `Z₀` that is zero at all `τ j`, `τ' j` and agrees at the `φ j`, `φ' j` with
  `j ∈ I`, is at most `b`.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work.
-/

namespace New.Selmer

section TateTwistSteps

open LinearMap Module Finset

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing ℓ}

/-- Let `e ≠ 0`, and let `c` be a continuous cocycle with values in `(O/ℓ^ν)(-e)` that is unramified
outside `ℓ` and `S ∪ S̄` and vanishes on `shaLocalSet ℓ E e`. Then the even part `c + c ∘ conjGal`,
with `conjGal` conjugation by complex conjugation, is an even class (`evenClasses`): a cocycle with
the same properties that is invariant under `conjGal`. -/
lemma add_conjGal_mem_evenClasses {e ν : ℕ} {S : Set (FinPlace E)}
    {c : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)} (he : e ≠ 0)
    (hc_sel : c ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ ∪ S.conjClosure) ∅
      (QuotSpan (ℓ ^ ν : ↑O)))
    (hc_local : ∀ g ∈ shaLocalSet ℓ E e, c g = 0) : c + c ∘ conjGal ∈ evenClasses O S ν e := by
  -- Conjugation fixes `cyclotomicChar` and permutes the places above `ℓ` and those of
  -- `S.conjClosure`; so `c ∘ conjGal` has the properties assumed of `c`, and the sum is invariant
  -- under `conjGal`.
  obtain ⟨h_cocycle, h_unram, -, h_locConst⟩ := mem_selmerModule_iff.1 hc_sel
  -- for `e ≠ 0` the set `shaLocalSet ℓ E e` does not depend on `e`
  have h_loc : ∀ g ∈ shaLocalSet ℓ E 1, c g = 0 := by simpa [shaLocalSet, he] using hc_local
  refine ⟨mem_selmerModule_iff.2 ⟨fun g g' ↦ ?_, fun g hg ↦ ?_, by simp [mem_obeying],
    h_locConst.add (h_locConst.comp_continuous continuous_conjGal)⟩,
    fun g ↦ by simp [add_comm], fun g hg ↦ ?_⟩
  · -- the cocycle identity: `g` and `conjGal g` act alike on the twist
    simp [h_cocycle, add_add_add_comm, tateTwist, cyclotomicInv]
  · -- `conjGal g` lies in the inertia group of the conjugate place, which is again outside
    have ⟨v, hv, A, hA, hgA⟩ := hg
    have hv_star : star v ∉ placesDividing E ℓ ∪ S.conjClosure := by
      simpa [star_mem_placesDividing, and_comm] using hv
    have h_conj : c (conjGal g) = 0 :=
      h_unram _ ⟨star v, hv_star, conjPlace A, hA.conjPlace_star, hgA.conjPlace_conjGal⟩
    simp [h_unram g hg, h_conj]
  · -- `conjGal g` lies in the kernel of `cyclotomicChar` and in the decomposition group of the
    -- conjugate place
    have ⟨A, hA, hgA, h_cyc⟩ := hg
    have h_conj_mem : conjGal g ∈ shaLocalSet ℓ E 1 := ⟨conjPlace A, comap_apply_lt_one_iff.2
      (by simpa using hA), decompGroup.map cmConj_conjGal_smul hgA, by simpa using h_cyc⟩
    simp [h_loc g hg, h_loc _ h_conj_mem]

open Matrix.Module in
/-- Let `τ j` be tame generators at places `w j` off `ℓ`, and let the `φ j` fix the `ℓ ^ ν`-th roots
of unity (`IsTameGeneratorFamily`), so that all of them act trivially on `(O/ℓ^ν)(-e)`. Let `z` be a
cocycle with values there. Then the value of `z` at `(conjGal (τ j))⁻¹`, which is
`withConjInv τ (j, false)`, is `-z (conjGal (τ j))`, and likewise for `φ j`. -/
lemma apply_withConjInv_false_eq_neg {e ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    (hw : IsTameGeneratorFamily ν w τ φ) {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (h_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + tateTwist ℓ E O e g • z g') (j : J) :
    z (withConjInv τ (j, false)) = -z (conjGal (τ j)) ∧
      z (withConjInv φ (j, false)) = -z (conjGal (φ j)) := by
  -- The cyclotomic character is `1` at `τ j`, and `1` modulo `ℓ ^ ν` at `φ j`. Where the action is
  -- trivial, `z g⁻¹ = -z g`.
  obtain ⟨h_eq_one, h_dvd⟩ : cyclotomicInv ℓ E O (withConjInv τ (j, false)) = 1 ∧
      ∀ i : ℕ, (ℓ ^ ν : ↑O) ∣ cyclotomicInv ℓ E O (withConjInv φ (j, false)) ^ i - 1 :=
    hw.cyclotomicInv_withConjInv_eq_one_and_dvd O (j, false)
  have h_τ : cyclotomicChar Ω ℓ (τ j) = 1 := by simpa [cyclotomicInv, idOrConjInv] using h_eq_one
  have h_φ (x : QuotSpan (ℓ ^ ν : ↑O)) :
      algebraMap ℤ_[ℓ] O (cyclotomicChar Ω ℓ (φ j)) ^ e • x = x := by
    simpa [cyclotomicInv, idOrConjInv, sub_smul, sub_eq_zero] using
      smul_quot_eq_zero_of_dvd (h_dvd e) x
  constructor
  · simp [cocycle_apply_inv h_coc, h_τ, idOrConjInv, tateTwist, cyclotomicInv]
  · simp [cocycle_apply_inv h_coc, h_φ, idOrConjInv, tateTwist, cyclotomicInv, funext_iff]

open Matrix.Module in
/-- Let `z` be a cocycle of `Gal(Ω/E)` with values in `(O/ℓ^ν)(-e)`, the Tate twist `O(-e)` modulo
`ℓ^ν`, that obeys the linear relations `crysRelations` of the crystalline cocycles at each place
above `ℓ`. Then `z` vanishes on `shaLocalSet ℓ E e`: on the inertia groups above `ℓ` if `e = 0`, and
otherwise on the elements of the decomposition groups above `ℓ` with trivial cyclotomic
character. -/
lemma apply_eq_zero_of_mem_obeying_crysRelations {e ν : ℕ}
    {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (h_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + tateTwist ℓ E O e g • z g')
    (h_crys : z ∈ obeying (crysRelations (tateTwist ℓ E O e)) (QuotSpan (ℓ ^ ν : ↑O)))
    {g : Gal(Ω/E)} (hg : g ∈ shaLocalSet ℓ E e) : z g = 0 := by
  -- Conjugate `g` by some `s` into the decomposition group of the chosen place `placeOver v`.
  -- Crystalline cocycles vanish at `s * g * s⁻¹`, so this element alone is a local relation.
  obtain ⟨A, hA, hg⟩ := hg
  obtain ⟨v, hv⟩ := exists_isPlaceOver_of_val_ne_one E NeZero.out hA.ne
  obtain ⟨s, hs⟩ := hv.exists_smul Gal(Ω/E) v.isPlaceOver_placeOver
  obtain ⟨h_dec, h_one, h_ine⟩ : g ∈ decompGroup Gal(Ω/E) A ∧ tateTwist ℓ E O e g = 1 ∧
      (e = 0 → g ∈ inertiaGroup Gal(Ω/E) A) := by
    split_ifs at hg with he
    · exact ⟨hg.1, by simp [*, tateTwist, cyclotomicInv]⟩
    · exact ⟨hg.1, by simp [*, tateTwist, cyclotomicInv]⟩
  have h_dec' : s * g * s⁻¹ ∈ decompGroup Gal(Ω/E) (placeOver v) := by
    simpa only [hs] using conj_mem_decompGroup_smul (g := s) h_dec
  have h_one' : tateTwist ℓ E O e (s * g * s⁻¹) = 1 := (MonoidHom.normal_ker _).1 g h_one s
  have h_ine' (he : e = 0) : s * g * s⁻¹ ∈ inertiaGroup Gal(Ω/E) (placeOver v) := by
    rw [← hs]
    exact IsFrob.conj (h_ine he) s
  let vℓ : placesDividing E ℓ := ⟨v, hv.valuation_natCast_lt_one_iff.1 hA⟩
  have h_zero y (hy : y ∈ crysCocyclesAt vℓ (tateTwist ℓ E O e)) : y ⟨s * g * s⁻¹, h_dec'⟩ = 0 :=
    Period.crysCocycles.apply_eq_zero_of_cyclotomicGp (𝒥 := _) (tateTwist_smul e) hy
      (LinearMap.ext (by simp [h_one']))
      fun he ↦ (localChart ..).isWeilPair_zero_iff.2 (h_ine' he)
  have h_conj : z (s * g * s⁻¹) = 0 := by
    let rel : decompGroup Gal(Ω/E) (placeOver v) →₀ Matrix Unit Unit O :=
      .single ⟨s * g * s⁻¹, h_dec'⟩ 1
    simpa [rel] using mem_obeying.1 h_crys _
      ⟨_, ⟨vℓ, rfl⟩, rel, fun y hy ↦ by simp [rel, h_zero y hy], rfl⟩
  -- Compute `z (s⁻¹ * (s * g * s⁻¹)) = z (g * s⁻¹)` in two ways.
  simpa [← mul_assoc, h_coc g, h_one, h_conj] using h_coc s⁻¹ (s * g * s⁻¹)

/-- Let the places `w j` off `ℓ`, with tame generators `τ j`, elements `φ j` and exponents
`0 < ty j < t`, form a triangle of primes for `g₀` (`IsPrimeTriangle`). The following is used:
`4 (cyclotomicInv g₀ ^ e - 1) ^ 2` divides `ℓ ^ h`; there are finitely many test points in the
Galois group such that a cocycle unramified off `ℓ` that vanishes at them and at `g₀` is zero; and
at each test point twice the value of an even class of exponent `e` unramified off `ℓ`
(`evenClasses`) is its value at some `φ j` with `ty j = e`. Let `0 < e < t`, and let `S` be a module
of cocycles for `O(-e)` modulo `ℓ^ν`, unramified off `ℓ` and zero on `shaLocalSet ℓ E e`, whose
values at `g₀` are killed by `cyclotomicInv g₀ ^ e - 1` and whose even parts vanish at the `φ j`
with `ty j = e`. Then the length of `S` modulo its `ℓ^h`-torsion (`relLength`) is at most that of
`shaOdd`, the cocycles with the same local conditions that change sign under `conjGal`. -/
lemma relLength_torsionBy_le_length_shaOdd [Fintype J] [LinearOrder J] {ν : ℕ}
    {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)} {t : ℕ} {g₀ : Gal(Ω/E)} {h c : ℕ} {e : Fin t}
    {ty : J →o {k : Fin t // 0 < k.val}} (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty h c)
    (he : e.val ≠ 0) {S : Submodule O (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O))}
    (hS_g₀ : ∀ z ∈ S, (cyclotomicInv ℓ E O g₀ ^ e.val - 1) • z g₀ = 0)
    (hS_unr : ∀ z ∈ S, z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅
      (QuotSpan (ℓ ^ ν : ↑O)))
    (hS_loc : ∀ z ∈ S, ∀ g ∈ shaLocalSet ℓ E e, z g = 0)
    (hS_φ : ∀ z ∈ S, ∀ j : J, (ty j).val = e → (z + z ∘ conjGal) (φ j) = 0) :
    relLength S (Submodule.torsionBy O (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)) (ℓ ^ h)) ≤
      length O (shaOdd ℓ E O e ν) := by
  -- `z ↦ z ∘ conjGal - z` maps `S` to the odd classes, as it equals `(z + z ∘ conjGal) - z - z`.
  -- Its kernel is killed by `ℓ ^ h`, as the `φ j` read the even classes at the test points.
  have h_even z (hz : z ∈ S) : z + z ∘ conjGal ∈ evenClasses O ∅ ν e := add_conjGal_mem_evenClasses
    he (mem_selmerModule_of_subset (hS_unr z hz) .rfl Set.subset_union_left) (hS_loc z hz)
  let oddPart := funLeft O (Unit → QuotSpan (ℓ ^ ν : ↑O)) (conjGal : Gal(Ω/E) → Gal(Ω/E)) - 1
  rw [← relLength_bot]
  refine relLength_le_of_mapsTo oddPart (fun z hz ↦ ?_) fun z hz h_ker ↦ funext fun g ↦ ?_
  · obtain ⟨h_sel, -, h_van⟩ := h_even z hz
    have h_sum : z + z ∘ conjGal ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅
        (QuotSpan (ℓ ^ ν : ↑O)) :=
      mem_selmerModule_of_subset h_sel .rfl (by simp)
    have h_eq : oddPart z = z + z ∘ conjGal - z - z := funext fun g ↦ by simp [oddPart]
    refine mem_shaOdd.2 ⟨fun g hg ↦ ?_, fun _ g ↦ by simp [oddPart], ?_⟩
    · simpa [oddPart, hS_loc z hz g hg] using h_van g (by simpa [shaLocalSet, he] using hg)
    · rw [h_eq]
      exact sub_mem (sub_mem h_sum (hS_unr z hz)) (hS_unr z hz)
  · -- An even `z`: at a test point `i` we have `4 z(i) = 2 z(φ j) = 0` for some `j` of type `e`.
    have h_conj : z ∘ conjGal = z := sub_eq_zero.1 h_ker
    let e' : {k : Fin t // 0 < k.val} := ⟨e, Nat.pos_of_ne_zero he⟩
    obtain ⟨s, -, -, hs, hs_even⟩ := h_tri.exists_test_points
    have h_points (i : Gal(Ω/E)) (hi : i ∈ s) : ((4 : ↑O) • z) i = 0 := by
      obtain ⟨j, hj, h_read⟩ := hs_even e' i hi
      calc ((4 : ↑O) • z) i = 2 • (z + z ∘ conjGal) i := by
            rw [h_conj, Pi.smul_apply, Pi.add_apply]
            module
        _ = (z + z ∘ conjGal) (φ j) := (h_read O _ (h_even z hz)).symm
        _ = 0 := hS_φ z hz j (by simp [hj, e'])
    -- With `d = cyclotomicInv g₀ ^ e - 1`, the cocycle `4 d z` vanishes at `g₀` and at the test
    -- points, so it is zero, and `4 d` divides `ℓ ^ h`.
    let d : ↑O := cyclotomicInv ℓ E O g₀ ^ e.val - 1
    have h_kill : d • (4 : ↑O) • z = 0 := by
      refine hs O e _ (hS_unr _ (S.smul_mem d (S.smul_mem 4 hz))) ?_ fun i hi ↦ ?_
      · rw [smul_smul, mul_comm, mul_smul, Pi.smul_apply, Pi.smul_apply, hS_g₀ z hz, smul_zero]
      · rw [Pi.smul_apply, h_points i hi, smul_zero]
    obtain ⟨a, ha⟩ : 4 * d ^ 2 ∣ (ℓ ^ h : ↑O) := h_tri.four_mul_sq_dvd O e'
    calc (ℓ ^ h : ↑O) • z g = ((a * d) • d • (4 : ↑O) • z) g := by
          simp only [ha, Pi.smul_apply]
          module
      _ = 0 := by rw [h_kill, smul_zero, Pi.zero_apply]

/-- Let the places `w j` off `ℓ`, with tame generators `τ j`, elements `φ j` and monotone exponents
`ty j`, form a triangle of primes for `g₀` up to `ℓ ^ h` (`IsPrimeTriangle`): among other clauses,
`ℓ ^ h` kills the value at `τ j` of an even class of exponent `ty j` that vanishes at the earlier
`τ i` and at the earlier `φ i` of that exponent; `c` bounds `h` times the number of places and test
points. Let `e < t`, and let `Z` be a module of cocycles with values in `(O/ℓ^ν)(-e)`, unramified
off `ℓ`, the `w j` and their conjugates; let `cyclotomicInv g₀ ^ e - 1` kill the value at `g₀` of
each member that is unramified off `ℓ`. Let `b` bound the length of `Z / (Z ⊓ Zf)` (`relLength`),
where `Zf` consists of the functions that obey the linear relations `crysRelations` of the
crystalline cocycles above `ℓ`, plus the length of the odd classes `shaOdd`. Write `τ' j`, `φ' j`
for the inverses of the conjugates of `τ j`, `φ j`, and `I` for the `j` with `ty j = e`. Then
`HasTriangleCost` holds: for the members `Z₀` of `Z` that vanish on some set, (a) if `z ∈ Z₀` agrees
at `τ i`, `τ' i` for `i < j` and at `φ i`, `φ' i` for `i < j` in `I`, then `ℓ ^ h • z` agrees at
`τ j`, `τ' j` for `j ∈ I`; (b) the length of `Z / Z₀`, plus the length modulo `ℓ ^ h`-torsion of any
submodule of `Z₀` that vanishes at all `τ j`, `τ' j` and agrees at `φ j`, `φ' j` for `j ∈ I`, is at
most `b`. -/
lemma hasTriangleCost_tateTwist [Fintype J] [LinearOrder J] {ν : ℕ} {w : J → FinPlace E}
    {τ φ : J → Gal(Ω/E)} {t : ℕ} {g₀ : Gal(Ω/E)} {h c : ℕ} {e : Fin t}
    {ty : J →o {k : Fin t // 0 < k.val}} (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty h c)
    {Z : Submodule O (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O))}
    (hZ_sel : Z ≤ selmerModule (tateTwist ℓ E O e)
      (placesDividing E ℓ ∪ Set.conjClosure (Set.range w)) ∅ (QuotSpan (ℓ ^ ν : ↑O)))
    (hZ_g₀ : ∀ z ∈ Z,
      z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)) →
      (cyclotomicInv ℓ E O g₀ ^ e.val - 1) • z g₀ = 0)
    {b : ℕ∞}
    (h_loss_add_shaOdd :
      relLength Z (obeying (crysRelations (tateTwist ℓ E O e)) (QuotSpan (ℓ ^ ν : ↑O))) +
        length O (shaOdd ℓ E O e ν) ≤ b) :
    HasTriangleCost Z τ (fun j : J ↦ (conjGal (τ j))⁻¹) φ (fun j : J ↦ (conjGal (φ j))⁻¹)
      {j : J | (ty j).val = e} (ℓ ^ h) b := by
  -- Take `L = shaLocalSet ℓ E e`. The triangle is `IsPrimeTriangle.pow_smul_eq_zero` for the even
  -- part `z + z ∘ conjGal`. Modulo the cocycles vanishing on `L` the cost is at most the local
  -- loss, and the rest costs at most the length of `shaOdd`.
  open Matrix.Module in
  have h_coc {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)} (hz : z ∈ Z) :
      ∀ g g' : Gal(Ω/E), z (g * g') = z g + tateTwist ℓ E O e g • z g' :=
    (mem_selmerModule_iff.1 (hZ_sel hz)).1
  have h_inv {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)} (hz : z ∈ Z) (j : J) :
      z (conjGal (τ j))⁻¹ = -z (conjGal (τ j)) ∧ z (conjGal (φ j))⁻¹ = -z (conjGal (φ j)) :=
    apply_withConjInv_false_eq_neg h_tri.isTameGeneratorFamily (h_coc hz) j
  refine ⟨shaLocalSet ℓ E e, fun j hj z ⟨hz, hzL⟩ h_prev ↦ ?_,
    fun S hS h_van ↦ h_loss_add_shaOdd.trans' (add_le_add ?_ ?_)⟩
  · -- The triangle: by `h_inv`, the values of `z` at `τ i` and `(conjGal (τ i))⁻¹` agree exactly
    -- when `z + z ∘ conjGal` kills `τ i`, and likewise for `φ i`.
    obtain rfl : (ty j).val = e := (mem_filter.1 hj).2
    have h_even : z + z ∘ conjGal ∈ evenClasses O (Set.range w) ν (ty j).val :=
      add_conjGal_mem_evenClasses (ty j).2.ne' (hZ_sel hz) hzL
    simp only [h_inv hz] at h_prev ⊢
    have h_prev' : ∀ i < j, (z + z ∘ conjGal) (τ i) = 0 ∧
        (ty i = ty j → (z + z ∘ conjGal) (φ i) = 0) := by
      simpa [eq_neg_iff_add_eq_zero, Subtype.ext_iff] using h_prev
    have h_step : ℓ ^ h • (z + z ∘ conjGal) (τ j) = 0 := h_tri.pow_smul_eq_zero O j _ h_even h_prev'
    simpa [← Nat.cast_smul_eq_nsmul O, eq_neg_iff_add_eq_zero] using h_step
  · -- The loss: a cocycle that obeys the local crystalline relations vanishes on `L`.
    exact relLength_le_of_mapsTo 1 (by simp) fun z hz h_loc g hg ↦
      apply_eq_zero_of_mem_obeying_crysRelations (h_coc hz) h_loc hg
  · -- The cocycles in `S` kill the tame generators, so they are unramified off `ℓ`.
    have hS_tame z (hz : z ∈ S) : ∀ k : J × Bool, z (withConjInv τ k) = 0 := by
      rintro ⟨j, copy⟩
      obtain ⟨h_τ, h_τ'⟩ : z (τ j) = 0 ∧ z (conjGal (τ j))⁻¹ = 0 := (h_van z hz).1 j
      cases copy
      exacts [h_τ', h_τ]
    have hS_unr z (hz : z ∈ S) : z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅
        (QuotSpan (ℓ ^ ν : ↑O)) :=
      h_tri.isTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero (hZ_sel (hS hz).1) (hS_tame z hz)
        .rfl
        fun _ _ ↦ tateTwist_eq_one_of_cyclotomicChar_eq_one
    have hS_loc z (hz : z ∈ S) g (hg : g ∈ shaLocalSet ℓ E e) : z g = 0 := (hS hz).2 g hg
    by_cases he : e.val = 0
    · -- For `e = 0` there is no sign condition, and `S ≤ shaOdd`.
      rw [← relLength_bot]
      exact relLength_mono
        (fun z hz ↦ mem_shaOdd.2 ⟨hS_loc z hz, fun he' ↦ absurd he he', hS_unr z hz⟩) bot_le
    refine relLength_torsionBy_le_length_shaOdd h_tri he
      (fun z hz ↦ hZ_g₀ z (hS hz).1 (hS_unr z hz)) hS_unr hS_loc fun z hz j hj ↦ ?_
    obtain ⟨-, h_φ⟩ := h_van z hz
    have h_pair : z (φ j) = z (conjGal (φ j))⁻¹ := h_φ j (by simp [hj])
    rw [(h_inv (hS hz).1 j).2] at h_pair
    simpa [eq_neg_iff_add_eq_zero] using h_pair

end TateTwistSteps

end New.Selmer

end GrhPort4

-- Lib.Weil.MixedModel.AdaptedSplitting
section GrhPort5

/-!
# Adapted splittings: hyperbolic polarisation, Hom spaces, composition and stages

A splitting `D : V'.Splitting V p` (`New.Space.Splitting`) writes a hermitian space `V'` as `V` plus
`p` hyperbolic planes, by dual isotropic frames `D.l`, `D.k` and an isometry `D.i`. An adelic matrix
is `New.Exchange.IsOrthoIntegral` if it has orthonormal columns at the infinite places and integral
finite part. The splitting `D` is adapted, `New.Exchange.IsBaseAdapted D`, if its adelic frame
`(l, k, i)` has this property.

## Main definitions and results

* `New.hyperbolicSplitting`: the hyperbolic space `New.hyperbolicSpace E p` splits
  (`New.Space.Splitting`) over the zero space `New.stdSpace E Empty`. Here `l` is the first `p`
  basis vectors and `k` is the last `p` basis vectors.
* `New.Exchange.removePlanes`: the tautological splitting over V of the sum
  `New.Exchange.hyperbolicSum` of hyperbolic planes and V. An instance shows that the tautological
  splitting is adapted.
* `New.Exchange.adaptedHomBasis`: the change of basis `(x⁻¹)ᴴ ⊗ 1` given by the adelic frame `x` of
  `T`.
* `New.Exchange.homSlice_eq_adapted_slice`: the term `A.homSlice T x` is a mixed term of
  `A.homSource T`, after the change of basis `adaptedHomBasis p T`.
* `New.Exchange.isAdapted_homSource`: if `A` is adapted, `A.homSource T` is adapted in the basis
  `adaptedHomBasis p T`.
* `New.Exchange.exists_isBaseAdapted_reindex`,
  `New.Exchange.exists_isBaseAdapted_comp_removePlanes`: an adapted splitting with a single plane
  (`e : Unit ≃ p`) can be reindexed by `Unit`. An adapted splitting can be factored through `V` plus
  some of the planes.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames (`frameAt`) is `IsOrthoIntegral`.
* `New.Space.Splitting.homSource`: From a splitting (k, l, ι) of V over V₀, the splitting of
  Hom(V,T) over Hom(V₀,T) with frames J_T⁻¹⊗(kᴴJ)ᵀ, 1⊗(lᴴJ)ᵀ, 1⊗(J₀⁻¹ιᴴJ)ᵀ.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
* `New.Space.Splitting.kCoord`, `lCoord`: the adelic matrices lᴴε, kᴴε (ε = `stdForm`), which send
  la + ιw + kb to b and to a; `iCoord`, built from ιᴴε and the signs, sends it to w.
* `New.Space.Splitting.homSlice`: `A.homSlice T x` is the zero term of `A.homSource T` after the
  Heisenberg operator of the map `x * A.kCoord` in `Hom(W', T)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

open Matrix in
/-- Restricting the Gram matrix `Mᴴ * J * M` to the rows and columns chosen by `e` gives the Gram
matrix of the columns of `M` chosen by `e`. -/
lemma Matrix.submatrix_conjTranspose_mul_mul {α m k l : Type*} [Fintype m]
    [NonUnitalNonAssocSemiring α] [Star α] (M : Matrix m k α) (J : Matrix m m α) (e : l → k) :
    (Mᴴ * J * M).submatrix e e = (M.submatrix id e)ᴴ * J * M.submatrix id e := rfl

/-! ## The hyperbolic space as a splitting over the zero space -/

/-- The splitting of hyperbolic space of rank 2p over the zero space. Here l is the first p basis
vectors and k is the last p basis vectors. -/
noncomputable def New.hyperbolicSplitting (E p : Type*) [Field E] [CMType E] [WeilData E]
    [Fintype p] [DecidableEq p] : (hyperbolicSpace E p).Splitting (stdSpace E Empty) p where
  k := Matrix.fromRows 0 1
  l := Matrix.fromRows 1 0
  i := 0
  gram_kk := by
    simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
  gram_ll := by
    simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
  gram_lk := by
    simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
  gram_ii := Subsingleton.elim ..
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp +arith

namespace New.Exchange

/-! ## Adapted splittings and the removal of all hyperbolic planes -/

section AdaptedSplitting

open Matrix Space Splitting

/-- The splitting `D` of `V'` over `V` (with `card p` hyperbolic planes) is adapted: the adelic
matrix with column blocks `lAdelic`, `kAdelic`, `iAdelic` has orthonormal columns at every infinite
place and integral entries at every finite place. -/
class IsBaseAdapted {E : Type} [Field E] [CMType E] {n m p : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
    {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V p) : Prop where
  /-- The block matrix of the three adelic frames is orthonormal at the infinite places and integral
  at the finite places. -/
  isOrthoIntegral : IsOrthoIntegral ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} (p : Type) [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} (V : Space E n s)

/-- The tautological splitting over V of the sum of `card p` hyperbolic planes and V: the
frames l, k, i are the column blocks of the identity matrix. -/
noncomputable def removePlanes : (hyperbolicSum p V).Splitting V p := by
  use (fromRows 0 1).fromRows 0, (fromRows 1 0).fromRows 0, fromRows 0 1
  all_goals simp +arith [hyperbolicSum, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

/-- The tautological splitting `removePlanes p V` is adapted. -/
instance : IsBaseAdapted (removePlanes p V) where
  isOrthoIntegral := by
    -- The frame is the block matrix of the inverse base point of hyperbolic space and `1`.
    refine (isOrthoIntegral_hyperbolicSpace.right.block_diag .one).of_eq_submatrix_mul id .one ?_
    simp [← ext_iff, Matrix.mul_apply, lAdelic, kAdelic, iAdelic, Space.ratMap, removePlanes,
      hyperbolicSum, sum, blockGL, fromRows_map, fromBlocks_mul_fromRows, Matrix.one_apply]

end AdaptedSplitting

/-!
## Adapted splittings of Hom spaces

Here `A` is a splitting of `W'` over `W`, `T` is a space, and `A.homSource T` is the induced
splitting of `Hom(W', T)`.
-/

section AdaptedHom

open Matrix Kronecker Space Splitting Equiv

variable {E : Type _} [Field E] [CMType E] {n n' r : Type _} {p : Type _}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} (A : W'.Splitting W p) (T : Space E r t)

/-- The invertible adelic matrix (x⁻¹)ᴴ ⊗ 1, where x is the adelic frame of T and 1 is the p×p
identity. -/
noncomputable def adaptedHomBasis {E : Type*} [Field E] [CMType E] {r : Type*}
    (p : Type*) [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p] {t : r → ℤˣ}
    (T : Space E r t) : GL (r × p) (𝔸 E) := kroneckerGL (n := p) (star T.x⁻¹) 1

variable {M : Matrix n' n (𝔸 E)}

/-- In the basis `adaptedHomBasis p T`, the adelic frame of the induced splitting `A.homSource T`
(for the group element `1`) has the three column blocks `1 ⊗ₖ A.kCoordᵀ`,
`stdForm E t ⊗ₖ A.lCoordᵀ` and `1 ⊗ₖ A.iCoordᵀ`. -/
lemma frameAt_homSource :
    (A.homSource T).frameAt 1 (adaptedHomBasis p T) =
      ((1 ⊗ₖ A.kCoordᵀ).fromCols (stdForm E t ⊗ₖ A.lCoordᵀ)).fromCols (1 ⊗ₖ A.iCoordᵀ) := by
  simp [Splitting.frameAt, homSource_iAdelic, mul_assoc, dualFrame, homSource_lAdelic,
    adaptedHomBasis, kroneckerGL, star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul, homSource_kAdelic, ← conjTranspose_mul]

/-- The term `A.homSlice T x` is the mixed term `slice` of the induced splitting
`A.homSource T` at the vector of entries of `x` (`matrixToVec x`), after the change of basis
`adaptedHomBasis p T`. -/
lemma homSlice_eq_adapted_slice [WeilData E] (x : Matrix r p (𝔸 E)) :
    A.homSlice T x = (A.homSource T).slice ((adaptedHomBasis p T)⁻¹.valᴴ *ᵥ matrixToVec x) := by
  simp [slice, homSlice, kronecker_mulVec_eq_matrixToVec, homSource_lAdelic, adaptedHomBasis,
    kroneckerGL, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]

omit [Fintype n] [DecidableEq n'] [DecidableEq r] [Fintype p] in
/-- If `M` and `B` are `IsOrthoIntegral`, so is the Kronecker product of `M` and the entrywise
conjugate `Bᴴᵀ` of `B`. -/
lemma IsOrthoIntegral.kronecker {B : Matrix r p (𝔸 E)} (hM : IsOrthoIntegral M)
    (hB : IsOrthoIntegral B) : IsOrthoIntegral (M ⊗ₖ Bᴴᵀ) := by
  have hM_inf (w : NumberField.InfinitePlace E) : (M.map (evalInf w))ᴴ * M.map (evalInf w) = 1 :=
    hM.left w
  have hB_inf (w : NumberField.InfinitePlace E) : (B.map (evalInf w))ᴴ * B.map (evalInf w) = 1 :=
    hB.left w
  -- Evaluation at an infinite place commutes with `ᴴ`.
  have h_conj (w : NumberField.InfinitePlace E) : Bᴴ.map (evalInf w) = (B.map (evalInf w))ᴴ :=
    B.conjTranspose_map (evalInf w) fun _ ↦ rfl
  refine ⟨fun w ↦ ?_, fun i k ↦ ?_⟩
  · -- Evaluation at `w` commutes with `⊗ₖ`, so the product is `MᴴM ⊗ₖ (BᴴB)ᵀ = 1 ⊗ₖ 1`.
    simp [map_kronecker, h_conj, transpose_map, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul,
      hM_inf w, hB_inf w]
  · -- Each entry is an entry of `M` times the conjugate of an entry of `B`.
    simp [mul_mem, star_mem_Ô, hM.right, hB.right]

/-- If the splitting `A` of `W'` over `W` is adapted (`IsBaseAdapted`: its adelic frame is
orthonormal at the infinite places and integral at the finite places), then so is the induced
splitting `A.homSource T` of `Hom(W', T)` over `Hom(W, T)` (`Space.Splitting.IsAdapted`) for the
group element `1` and the change of basis `t = adaptedHomBasis p T = (x⁻¹)ᴴ ⊗ 1`, where `x` is the
adelic frame of `T`. That is, the matrix `(l (t⁻¹)ᴴ, k t, ι)` built from the frames of
`A.homSource T` has orthonormal columns at every infinite place and integral entries at every finite
place. -/
lemma isAdapted_homSource [h : IsBaseAdapted A] :
    (A.homSource T).IsAdapted 1 (adaptedHomBasis p T) := by
  -- Up to signs on rows and columns and a reordering `e` of the columns, the frame of the induced
  -- splitting is `1 ⊗ₖ Fᴴᵀ`, where `F` is the frame of `A`.
  let F : Matrix n' ((p ⊕ p) ⊕ n) (𝔸 E) := (A.lAdelic.fromCols A.kAdelic).fromCols A.iAdelic
  let e : ((r × p) ⊕ (r × p)) ⊕ (r × n) → r × ((p ⊕ p) ⊕ n) :=
    (prodSumDistrib r (p ⊕ p) n).symm ∘ Sum.map (prodSumDistrib r p p).symm id
  let ε : ((r × p) ⊕ (r × p)) ⊕ (r × n) → ℤˣ :=
    1 ⊕ᵥ (fun x : r × p ↦ t x.1) ⊕ᵥ fun x : r × n ↦ s x.2
  have h_kron : IsOrthoIntegral
      ((stdForm E fun x : r × n' ↦ s' x.2) * (1 : Matrix r r (𝔸 E)) ⊗ₖ Fᴴᵀ) :=
    .mul (.of_stdForm fun x : r × n' ↦ s' x.2) (.kronecker .one h.isOrthoIntegral)

  have h_frame : (A.homSource T).frameAt 1 (adaptedHomBasis p T) =
      ((stdForm E fun x : r × n' ↦ s' x.2) * (1 : Matrix r r (𝔸 E)) ⊗ₖ Fᴴᵀ).submatrix id e *
        stdForm E ε := by
    -- By `frameAt_homSource` the entries agree block by block, up to the order of the factors.
    rw [frameAt_homSource]
    ext ⟨i, j⟩ ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) : 1
    · -- The `l` block `1 ⊗ₖ A.kCoordᵀ`: both sides are `δ i a * star (A.lAdelic j b)` times a sign.
      simp [F, e, ε, kCoord, stdForm, Matrix.one_apply, ← Pi.one_def, Prod.mk_one_one, mul_comm]
    · -- The `k` block `stdForm E t ⊗ₖ A.lCoordᵀ`: both sides are `δ i a * star (A.kAdelic j b)`
      -- times signs.
      simp +contextual [F, e, ε, lCoord, stdForm, Matrix.one_apply, diagonal_apply, mul_comm,
        mul_left_comm]
    · -- The `ι` block `1 ⊗ₖ A.iCoordᵀ`: both sides are `δ i a * star (A.iAdelic j b)` times signs.
      simp [F, e, ε, iCoord, stdForm, Matrix.one_apply, mul_comm, mul_left_comm]
  show IsOrthoIntegral ((A.homSource T).frameAt 1 (adaptedHomBasis p T))
  exact h_kron.of_eq_submatrix_mul e (.of_stdForm ε) h_frame (by simp [e, Function.Injective])

end AdaptedHom

/-!
## Composition, reindexing and staging of adapted splittings

Bookkeeping for removing hyperbolic planes from a hermitian space in several steps.
-/

section AdaptedStages

open Matrix Space Splitting Fintype Equiv

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n m p q n₁ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n₁] [DecidableEq n₁]
  {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V p)

/-- If `D` is adapted, so is `D.symm`, the splitting with the frames `k` and `l` exchanged. -/
instance [hD : IsBaseAdapted D] : IsBaseAdapted D.symm where
  isOrthoIntegral := by
    -- Exchanging `k` and `l` permutes the columns of the adelic frame.
    have h_frame : (D.symm.lAdelic.fromCols D.symm.kAdelic).fromCols D.symm.iAdelic =
        ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic).submatrix id (Sum.map Sum.swap id) *
          (1 : Matrix ((p ⊕ p) ⊕ n) ((p ⊕ p) ⊕ n) (𝔸 E)) := by aesop
    exact hD.isOrthoIntegral.of_eq_submatrix_mul (Sum.map Sum.swap id) .one h_frame

omit [WeilData E] in
/-- For an adapted splitting `D`, the adelic matrices `D.kAdelic` (the frame `k` in standard
coordinates) and `D.lCoord` have integral entries: they lie in the ring `O` of adeles whose finite
part lies in `Ô E`, the integral finite adeles. -/
lemma isIntMatrix_kAdelic_and_lCoord [hD : IsBaseAdapted D] :
    let O := (Ô E).comap (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
    IsIntMatrix O D.kAdelic ∧ IsIntMatrix O D.lCoord := by
  intro O
  have h_int : ∀ (i : m) (j : (p ⊕ p) ⊕ n),
      (((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic) i j).2 ∈ Ô E :=
    hD.isOrthoIntegral.right
  -- The columns of `D.kAdelic` are among those of the adapted frame.
  have h_k (i : m) (j : p) : (D.kAdelic i j).2 ∈ Ô E := by simpa using h_int i (.inl (.inr j))
  -- `D.lCoord` is `D.kAdelicᴴ` times the diagonal matrix of signs; `star` keeps integrality.
  exact ⟨fun i j ↦ by simpa [O] using h_k i j,
    fun i j ↦ by simpa [O, lCoord, stdForm] using star_mem_Ô (h_k j i)⟩

/-- Let `D` be an adapted splitting of `V'` over `V` with a single hyperbolic plane, given by
`e : Unit ≃ p`. Then there is an adapted splitting indexed by `Unit` with the same embedding `i`,
whose frame `k` is that of `D` reindexed by `e`. -/
lemma exists_isBaseAdapted_reindex [hD : IsBaseAdapted D] (e : Unit ≃ p) :
    ∃ A' : V'.Splitting V Unit, IsBaseAdapted A' ∧ A'.k = D.k.submatrix id e ∧ A'.i = D.i := by
  -- Reindex the columns of the frame `(l, k, i)` of `D` along `e`.
  let ε : (Unit ⊕ Unit) ⊕ n ≃ (p ⊕ p) ⊕ n := (e.sumCongr e).sumCongr (.refl n)
  let M : Matrix m ((p ⊕ p) ⊕ n) E := (D.l.fromCols D.k).fromCols D.i
  have h_gram : (M.submatrix id ε)ᴴ * V'.J * M.submatrix id ε = (hyperbolicSum Unit V).J := by
    rw [← Matrix.submatrix_conjTranspose_mul_mul, D.gram_eq_hyperbolicSum]
    aesop (add simp hyperbolicSum)
  let A' : V'.Splitting V Unit :=
    splittingOfGram (M.submatrix id ε) h_gram (by rw [card_congr e, D.card_eq])
  have h_frame : (A'.lAdelic.fromCols A'.kAdelic).fromCols A'.iAdelic =
      ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic).submatrix id ε *
        (1 : Matrix ((Unit ⊕ Unit) ⊕ n) ((Unit ⊕ Unit) ⊕ n) (𝔸 E)) := by
    aesop
  exact ⟨A', ⟨hD.isOrthoIntegral.of_eq_submatrix_mul ε .one h_frame⟩, rfl, rfl⟩

/-- Let `D` be an adapted splitting (`IsBaseAdapted`) of `V'` over `V` with `card p` hyperbolic
planes. A splitting is a Witt decomposition with isotropic frames `l`, `k` and an embedding `i` of
`V`. Adapted means the adelic matrix of `l`, `k`, `i` has orthonormal columns at every infinite
place and integral entries at every finite place. For any `e : n₁ ⊕ q ≃ p`, there is an adapted
splitting `A₁` of `V'` over `hyperbolicSum q V` with `card n₁` planes such that
`A₁.comp (removePlanes q V)` has frame `k` equal to `D.k` reindexed by `e` and embedding `i` equal
to `D.i`, where `removePlanes q V` is the tautological splitting of `hyperbolicSum q V` over `V`
with `card q` planes. -/
lemma exists_isBaseAdapted_comp_removePlanes [hD : IsBaseAdapted D] (e : n₁ ⊕ q ≃ p) :
    ∃ A₁ : V'.Splitting (hyperbolicSum q V) n₁,
      IsBaseAdapted A₁ ∧
      (A₁.comp (removePlanes q V)).k = D.k.submatrix id e ∧
      (A₁.comp (removePlanes q V)).i = D.i := by
  -- Regroup the columns of the frame `(l, k, i)` of `D`: first the planes indexed by `n₁`, then
  -- those indexed by `q` together with `V`.
  let ε : (n₁ ⊕ n₁) ⊕ (q ⊕ q) ⊕ n ≃ (p ⊕ p) ⊕ n :=
    (sumAssoc (n₁ ⊕ n₁) (q ⊕ q) n).symm.trans
      (((sumSumSumComm n₁ n₁ q q).trans (e.sumCongr e)).sumCongr (Equiv.refl n))
  let M : Matrix m ((p ⊕ p) ⊕ n) E := (D.l.fromCols D.k).fromCols D.i
  have h_gram : (M.submatrix id ε)ᴴ * V'.J * M.submatrix id ε =
      (hyperbolicSum n₁ (hyperbolicSum q V)).J := by
    -- It is the Gram matrix of `(l, k, i)`, with rows and columns reordered by `ε`.
    rw [← Matrix.submatrix_conjTranspose_mul_mul, D.gram_eq_hyperbolicSum]
    simp [← ext_iff, ε, sum, hyperbolicSum, Matrix.one_apply]
  have h_card : card m = card ((q ⊕ q) ⊕ n) + 2 * card n₁ := by
    simp +arith [D.card_eq, ← card_congr e]
  let A₁ : V'.Splitting (hyperbolicSum q V) n₁ := splittingOfGram (M.submatrix id ε) h_gram h_card
  -- The change of frame: `1` on the planes indexed by `n₁`, the base point of hyperbolic space
  -- on the planes indexed by `q`, and `1` on `V`.
  let C : Matrix ((n₁ ⊕ n₁) ⊕ (q ⊕ q) ⊕ n) ((n₁ ⊕ n₁) ⊕ (q ⊕ q) ⊕ n) (𝔸 E) :=
    fromBlocks 1 0 0 (fromBlocks (hyperbolicSpace E q).x.val 0 0 1)
  have h_C : IsOrthoIntegral C := .block_diag .one
    (isOrthoIntegral_hyperbolicSpace.left.block_diag .one)
  have h_frame : (A₁.lAdelic.fromCols A₁.kAdelic).fromCols A₁.iAdelic =
      ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic).submatrix id ε * C := by
    simp [← ext_iff, Matrix.mul_apply, ε, A₁, M, C, sum, splittingOfGram, toCols₁, toCols₂, lAdelic,
      hyperbolicSum, kAdelic, iAdelic, ratMap, Matrix.one_apply]
  refine ⟨A₁, ⟨hD.isOrthoIntegral.of_eq_submatrix_mul ε h_C h_frame⟩, ?_⟩
  -- The composite has the frame `k` of `D`, reindexed by `e`, and the embedding `i` of `D`.
  simp [← ext_iff, Matrix.mul_apply, ε, A₁, M, removePlanes, splittingOfGram, toCols₁, toCols₂,
    Splitting.comp, Matrix.one_apply]

/-- If `D` (a splitting of `V'` over `V`) and `A` (a splitting of `V` over `W`) are adapted, so
is their composite `D.comp A`, a splitting of `V'` over `W`. -/
instance [hD : IsBaseAdapted D] {r : n₁ → ℤˣ} {W : Space E n₁ r} {A : V.Splitting W q}
    [hA : IsBaseAdapted A] : IsBaseAdapted (D.comp A) where
  isOrthoIntegral := by
    -- Up to the order of the columns, the frame of the composite is the frame of `D` times the
    -- block matrix of `1` and the frame of `A`.
    refine (hD.isOrthoIntegral.mul (.block_diag (.one (n := p ⊕ p))
      hA.isOrthoIntegral)).of_eq_submatrix_mul
      (sumAssoc (p ⊕ p) (q ⊕ q) n₁ ∘ Sum.map (sumSumSumComm p q p q) id) .one ?_
    -- The frames `k`, `l` of the composite are `(k, i k')`, `(l, i l')`, its embedding is `i i'`.
    aesop (add simp [lAdelic, Splitting.comp, fromCols_map, kAdelic, iAdelic, ratMap,
      Matrix.mul_assoc, fromCols_mul_fromBlocks])

end AdaptedStages

end New.Exchange

end GrhPort5

-- Lib.SiegelWeil.SingularForms.UnimodularCoefficients
section GrhPort6

/-!
# Singular forms governed by unimodular coefficients

The file first computes how conjugation scales Haar measure on the hermitian `1 × 1` matrices, which
parametrise the centre of the unipotent radical of the stabiliser of an isotropic line. Its main
result, after Freitag, concerns an automorphic function `f` that is right invariant under the
integral points supported on `S ∪ S̄` and whose partial means along extra isotropic lines are
invariant under shears; `S` is a set of finite places away from the level of `f`. Suppose the
Fourier coefficient of `f` at an invertible `T` vanishes at the points that act on the frame by a
matrix `γ` on `S ∪ S̄` and by `1` elsewhere, where the normalised index `δ⁻¹ γᴴ T γ` is unimodular
on `S ∪ S̄` and `δ = ȷκκ̄`. Then this coefficient vanishes at all points that fix the frame off
`S ∪ S̄`. Lattices on `S ∪ S̄` are given by matrices `γ` whose columns span them.

## Main definitions and results

* `New.Exchange.closurePart`: the endomorphism that keeps the components on `S ∪ S̄` and replaces
  all others by 1.
* `New.Exchange.StraightPoint`, `New.Exchange.exists_straightPoint`: points whose lattice splits
  along the two isotropic lines, and the straightening of a point by singularity.
* `New.Exchange.centreCoeff_eq_zero_of_unimodular`: the vanishing theorem.

Notions from other files:
* `New.Space.Splitting`: a decomposition of a hermitian space into two dual isotropic frames k, l
  and an orthogonal complement with inclusion ι and form ε₀; `A.symm` exchanges k and l, and
  `A.comp B` has the frame (k_A, ι_A k_B).
* `New.Space.Splitting.radicalElement`: For adelic c (n₀×p, where n₀ indexes the complement) and b
  (p×p), the element of G with k ↦ k, ι ↦ ι + kc*ε₀, l ↦ l − ιc − k(½ȷ⁻¹(b + b*) + ½c*ε₀c).
* `New.Space.Splitting.lineShift`: n₊(a) = `A.lineShift B a` shifts the isotropic vector u of A to
  u − ι k_B aᴴ; n₋(b) = `A.symm.lineShift B b` shifts that of `A.symm`.
* `IsBaseAdapted`: the frames of a splitting are orthonormal at the infinite places and integral at
  the finite ones. `stdLevel E n` consists of the points that are integral at the finite places.
* `New.Space.Splitting.partialMean`, `New.Space.Splitting.shiftedMean`: f⁺(g) is the mean over b of
  the coefficient of f along D at T at n₋(b) g, and φ⁺_g(a) = f⁺(n₊(a) g); f⁻ and φ⁻ are those for
  `A.symm`.
* `New.Space.Splitting.frameStabilizer`: the points that fix a given multiple of the frame of D.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Singular forms are governed by their coefficients at unimodular indices. Here the
setting is adelic, unitary and not holomorphic, and singularity comes from invariance under shears
at a nonempty set of places. The result here is the vanishing criterion
`centreCoeff_eq_zero_of_unimodular`, proved by choosing a point at which the denominator of the
inverse determinant of the index is least. Source: E. Freitag, Singular Modular Forms and Theta
Relations, Lecture Notes in Math. 1487, Springer 1991; see also J.-S. Li, Automorphic forms with
degenerate Fourier coefficients, Amer. J. Math. 119 (1997).

The tower property for the constant term of a theta lift along an isotropic line is in
`Lib.SiegelWeil.Tower.LargeSideConstantTerm`.
-/

noncomputable section

namespace New.Exchange

/-! ## Haar measure on the centre of the radical of an isotropic line -/

section LineRadical

open MeasureTheory Measure WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {m : Type} [Fintype m] [DecidableEq m] {t : m → ℤˣ}

instance : CompactSpace (maxCompact E t) := isCompact_iff_compactSpace.1 isCompact_maxCompact

/-- Let `μ` be a Haar measure on the hermitian `1 × 1` matrices over the adeles, and let `a` be
invertible. The push-forward of `μ` under `x ↦ a x a*` is `μ` scaled by the inverse of the idelic
absolute value of `det a`. -/
lemma map_conjugate_selfAdjoint {a : GL Unit (𝔸 E)}
    (μ : Measure (selfAdjoint (Matrix Unit Unit (𝔸 E)))) [IsAddHaarMeasure μ] :
    μ.map (β := selfAdjoint (Matrix Unit Unit (𝔸 E)))
        (fun b : selfAdjoint (Matrix Unit Unit (𝔸 E)) ↦
          ⟨a.val * b.val * star a.val, IsSelfAdjoint.conjugate b.property a.val⟩) =
      ENNReal.ofReal (ideleAbs a.det)⁻¹ • μ := by
  -- A 1×1 matrix `z` is a pair of hermitian ones, `z + z*` and `j z + (j z)*`, and `z ↦ a z a*`
  -- acts on both by the given map. It scales the measure on matrices by `|a a*|⁻¹ = |a|⁻²`, so
  -- `μ × μ` is scaled by `|a|⁻²`; on squares `s ×ˢ s` take the square root.
  have : IsAddHaarMeasure (μ.prod μ) := prod.instIsAddHaarMeasure μ μ
  let conj (b : selfAdjoint (Matrix Unit Unit (𝔸 E))) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
    ⟨a.val * b.val * star a.val, b.property.conjugate a.val⟩
  let e : selfAdjoint (Matrix Unit Unit (𝔸 E)) × selfAdjoint (Matrix Unit Unit (𝔸 E)) ≃ₜ+
      Matrix Unit Unit (𝔸 E) :=
    { toFun := fun (p, q) ↦ toAdele (2⁻¹ : E) • (toAdele (j⁻¹ : E) • q + p)
      invFun z := (⟨z + star z, .add_star_self z⟩,
        ⟨toAdele (j : E) • z + star (toAdele (j : E) • z), .add_star_self _⟩)
      -- both inverses: expand, using `star j = -j`, and compare the scalar coefficients
      left_inv _ := by
        simp [Subtype.ext_iff, Prod.ext_iff]
        constructor <;> match_scalars <;> grind
      right_inv _ := by
        simp
        match_scalars <;> grind
      map_add' _ _ := by simp [add_add_add_comm] }
  have h_semiconj (x : selfAdjoint (Matrix Unit Unit (𝔸 E)) ×
      selfAdjoint (Matrix Unit Unit (𝔸 E))) :
      e (Prod.map conj conj x) = a.val * e x * (star a).val := by
    simp [e, conj, Matrix.mul_add, Matrix.add_mul]
  have h_prod : (μ.prod μ).map (Prod.map conj conj) =
      ENNReal.ofReal (ideleAbs ((star a).det ^ Fintype.card Unit * a.det))⁻¹ • μ.prod μ :=
    map_addHaar_eq_smul_of_semiconj _ e h_semiconj (by fun_prop)
      (volume_map_mul_mul_adele a (star a))
  refine Measure.ext fun s _ ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  calc μ.map conj s ^ 2 = (μ.prod μ).map (Prod.map conj conj) (s ×ˢ s) := by
        rw [sq, ← prod_prod, map_prod_map] <;> fun_prop
    _ = (ENNReal.ofReal (ideleAbs a.det)⁻¹ • μ) s ^ 2 := by
      simp [h_prod, sq, mul_mul_mul_comm _ (μ _)]

end LineRadical

/-!
## Singular forms and unimodular coefficients

The proof takes a point with the least value of a subgroup index that measures how far the
determinant of the normalised index is from a unit.
-/

section SingularForms

open AddSubgroup Matrix Circle RingHom NumberField WeilData G Gf Space Splitting Prod
  stdLattice

variable {E n n₁ n₂ p : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ}
variable {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁} {f : G E s → ℂ}
  {D : W.Splitting W₁ p}
variable {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  {W₂ : Space E n₂ s₂} {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {U : Set (FinPlace E)}

/-- The ring of adeles that are integral at the places of S ∪ S̄. -/
def closureIntegers {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E)) :
    Subring (𝔸 E) := by
  -- the set is closed under the ring operations, as one sees place by place
  use! {x | (idemAdele S.conjClosure * x).2 ∈ Ô E} <;> simp [Ô, idem_apply, ite_mem] <;> bound

/-- The endomorphism of the adelic unitary group that keeps the components on S ∪ S̄ and
replaces all others by 1. -/
def closurePart {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E)) :
    G E s →* G E s :=
  MonoidHom.prodMap 1 (componentOn n S)

lemma mem_closureIntegers_iff {x : 𝔸 E} :
    x ∈ closureIntegers S ↔ (idemAdele S.conjClosure * x).2 ∈ Ô E :=
  Iff.rfl

@[simp high]
lemma idemAdele_conjClosure_mul_self :
    idemAdele S.conjClosure * idemAdele S.conjClosure = idemAdele S.conjClosure := by
  simp [idem_mul_self]

@[simp]
lemma star_idemAdele_conjClosure : star (idemAdele S.conjClosure) = idemAdele S.conjClosure := by
  aesop

/-- Taking the part on S ∪ S̄ of an adele, as a finite adele, is multiplicative. -/
lemma snd_idemAdele_conjClosure_mul_mul (x y : 𝔸 E) :
    (idemAdele S.conjClosure * (x * y)).2 =
      (idemAdele S.conjClosure * x).2 * (idemAdele S.conjClosure * y).2 := by
  rw [← snd_mul, mul_mul_mul_comm, idemAdele_conjClosure_mul_self]

instance {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Set (FinPlace E)} :
    IsStarStable (closureIntegers S) :=
  ⟨fun h ↦ by simpa [closureIntegers] using star_mem_Ô h⟩

/-- The matrix of `closurePart S g` is that of `g` on S ∪ S̄ and the identity elsewhere. -/
@[simp]
lemma adeleMatrix_closurePart (g : G E s) :
    (closurePart (s := s) S g).adeleMatrix =
      idemAdele S.conjClosure • g.adeleMatrix + (1 - idemAdele S.conjClosure) • 1 := by
  -- compare entries at the infinite and at the finite places
  ext i k <;> by_cases h : i = k <;>
    simp [closurePart, componentOn, U.cutAt, cutGL, h]

variable [WeilData E]

/-- The idele ȷκκ̄, with κ = `New.WeilData.scaleIdele`; its finite part is ȷαᾱ. -/
def invDifferentIdele (E : Type) [Field E] [CMType E] [WeilData E] : (𝔸 E)ˣ :=
  Units.map (toAdele (E := E)) (Units.mk0 (j : E) j_ne_zero) * scaleIdele E * star (scaleIdele E)

lemma snd_invDifferentIdele :
    (invDifferentIdele E).val.2 = algebraMap E (𝔸f E) j * α.val * star α.val :=
  rfl

/-- Siegel's T[γ] = γᴴTγ for a matrix T over E, read in the adeles, and an adelic matrix γ, divided
by the idele δ = ȷκκ̄ (`New.Exchange.invDifferentIdele`). -/
def siegelBracket (T : Matrix p p E) (γ : Matrix p p (𝔸 E)) : Matrix p p (𝔸 E) :=
  (invDifferentIdele E)⁻¹.1 • (γᴴ * T.map toAdele * γ)

lemma star_invDifferentIdele_inv :
    star (invDifferentIdele E)⁻¹.val = -(invDifferentIdele E)⁻¹.val := by
  simp [invDifferentIdele, mul_left_comm]

/-- The part `closurePart S` on S ∪ S̄ of an element of the unipotent radical is the element whose
parameters are multiplied by the adele that is 1 on S ∪ S̄ and 0 elsewhere. -/
lemma closurePart_radicalElement (c : Matrix n₁ p (𝔸 E)) (z : Matrix p p (𝔸 E)) :
    closurePart S (D.radicalElement c z) =
      D.radicalElement (idemAdele S.conjClosure • c) (idemAdele S.conjClosure • z) := by
  apply ext_adeleMatrix
  simp only [radicalElement, adeleMatrix_closurePart, adeleMatrix_ofMatrix, conjTranspose_smul,
    star_idemAdele_conjClosure, idemAdele_conjClosure_mul_self, Matrix.mul_assoc, smul_add,
      smul_smul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.add_mul, smul_mul]
  module

/-- The part `closurePart S` on S ∪ S̄ of an element `D.radicalCentre M` (matrix
`1 + D.kAdelic * (M - Mᴴ) * D.lCoord`, so only `M - Mᴴ` matters) of the centre of the unipotent
radical is the element whose parameter is multiplied by the adele that is 1 on S ∪ S̄ and 0
elsewhere. -/
lemma closurePart_radicalCentre (M : Matrix p p (𝔸 E)) :
    closurePart S (D.radicalCentre M) = D.radicalCentre (idemAdele S.conjClosure • M) := by
  apply ext_adeleMatrix
  simp only [adeleMatrix_closurePart, adeleMatrix_radicalCentre, conjTranspose_smul,
    star_idemAdele_conjClosure,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_add, Matrix.mul_smul, smul_mul]
  module

/-! ### Fourier coefficients -/

/-- On the adeles supported on S ∪ S̄, the standard character at δx is the character
`selfDualAddChar E : z ↦ ψ_f(ȷαᾱz)` of the finite adeles at x, for the idele δ = ȷκκ̄. -/
lemma stdAddChar_idemAdele_mul (x : 𝔸 E) :
    (stdAddChar E (idemAdele S.conjClosure * (invDifferentIdele E * x)) : ℂ) =
      selfDualAddChar E (idemAdele S.conjClosure * x).2 := by
  rw [selfDualAddChar_apply, ← snd_invDifferentIdele, ← snd_mul, mul_left_comm]
  simp [stdAddChar]

/-- Let `f` be an automorphic function, let `X` agree on `S ∪ S̄` with a point `g` that acts on the
isotropic frame of `D` by `c`, and let `D.radicalCentre M`, whose matrix is
`1 + D.kAdelic * (M - Mᴴ) * D.lCoord`, be an element of the centre of the unipotent radical. Right
translation of `X` by the part on `S ∪ S̄` of this element divides the Fourier coefficient at `T` by
the value of the character `selfDualAddChar E : z ↦ ψ_f(ȷαᾱz)` of the finite adeles at the part on
`S ∪ S̄` of `tr (M * siegelBracket T c)`. Here `siegelBracket T c = δ⁻¹ cᴴ T c`. -/
lemma centreCoeff_mul_radicalCentre (hf : IsAutFunction W f) {T : Matrix p p E} {X g : G E s}
    {c : Matrix p p (𝔸 E)} (hX : closurePart S X = closurePart S g) (hg : D.ActsOnFrame g c)
    (M : Matrix p p (𝔸 E)) :
    selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T c).trace).2 *
        D.centreCoeff T f (X * closurePart S (D.radicalCentre M)) =
      D.centreCoeff T f X := by
  -- `X` agrees with `g` on `S ∪ S̄`, so the `S ∪ S̄`-part of `D.radicalCentre M` moves across `X`.
  have h_part : closurePart S X * closurePart S (D.radicalCentre M) =
      closurePart S (D.radicalCentre (c * M * cᴴ)) * closurePart S X := by
    rw [hX, ← map_mul, D.mul_radicalCentre hg M, map_mul]
  -- Off `S ∪ S̄` both sides below are `X`; on `S ∪ S̄` they are the two sides of `h_part`.
  have h_comm : X * closurePart S (D.radicalCentre M) =
      closurePart S (D.radicalCentre (c * M * cᴴ)) * X := ext_adeleMatrix <| by
    simpa [smul_sub, Matrix.mul_add, mul_sub, Matrix.add_mul, sub_mul, smul_smul]
      using congrArg adeleMatrix h_part
  have h_char : selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T c).trace).2 =
      stdAddChar E (T.map toAdele * idemAdele S.conjClosure • (c * M * cᴴ)).trace := by
    rw [← stdAddChar_idemAdele_mul]
    simp [M.trace_mul_cycle', siegelBracket, Matrix.mul_assoc]
  rw [h_comm, h_char, closurePart_radicalCentre]
  exact D.centreCoeff_radicalCentre_mul hf _ X

/-! ### The index of a lattice in its dual -/

omit [WeilData E] in
/-- The denominator of a finite adele `a` (the index in `Ô` of the group of the `x` with `a x ∈ Ô`)
is smaller than that of `b`, if `a = u b` with `u ∈ Ô` and some `y ∈ Ô` has `a y ∈ Ô`, `b y ∉ Ô`. -/
lemma denomIndex_lt_of_mul_mem_of_mul_notMem {a b u y : 𝔸f E} (hu : u ∈ Ô E) (h_eq : a = u * b)
    (hy : y ∈ Ô E) (hay : a * y ∈ Ô E) (hby : b * y ∉ Ô E) :
    denomIndex (Ô E) a < denomIndex (Ô E) b := by
  let H (c : 𝔸f E) : AddSubgroup (Ô E).toAddSubgroup :=
    ((Ô E).toAddSubgroup.comap (AddMonoidHom.mulLeft c)).addSubgroupOf (Ô E).toAddSubgroup
  have mem_H (c : 𝔸f E) (x : (Ô E).toAddSubgroup) : x ∈ H c ↔ c * x.val ∈ Ô E := Iff.rfl
  -- An open subgroup of the compact group `Ô E` has finite index.
  have : (H b).FiniteIndex :=
    ⟨isCompact_Ô.relIndex_ne_zero_add (isOpen_Ô.preimage (continuous_const_mul b))⟩
  have h_le : H b ≤ H a := fun x hx ↦ by
    simpa [mem_H, h_eq, mul_assoc] using (Ô E).mul_mem hu ((mem_H b x).1 hx)
  change (H a).index < (H b).index
  exact index_strictAnti (lt_of_le_not_ge h_le fun h_ge ↦
    hby ((mem_H b ⟨y, hy⟩).1 (h_ge ((mem_H a _).2 hay))))

/-- The denominator (`denomIndex`, an index of subgroups of `Ô`) of the part on `S ∪ S̄` of the
determinant of the inverse of `siegelBracket T γ = δ⁻¹ γᴴ T γ`. If `siegelBracket T γ` is
invertible and integral on `S ∪ S̄`, this is the index there of the lattice spanned by `γ` in its
dual. -/
def dualIndex (S : Set (FinPlace E)) (T : Matrix p p E) (γ : Matrix p p (𝔸 E)) : ℕ :=
  denomIndex (Ô E) (idemAdele S.conjClosure * (siegelBracket T γ)⁻¹.det).2

/-- Let `siegelBracket T γ` (the matrix `γᴴ T γ` divided by the idele `invDifferentIdele E`) and `r`
be integral on `S ∪ S̄`, let `siegelBracket T (γ * r)` be invertible, and let the inverse of `det r`
not be integral on `S ∪ S̄`. Then passing from `γ` to `γ * r` raises `dualIndex`, the denominator of
the part on `S ∪ S̄` of `(siegelBracket T γ)⁻¹.det`. -/
lemma dualIndex_lt_dualIndex_mul_of_det_inv_notMem {T : Matrix p p E} {γ r : Matrix p p (𝔸 E)}
    (hγ : IsIntMatrix (closureIntegers S) (siegelBracket T γ))
    (hr : IsIntMatrix (closureIntegers S) r) (hunit : IsUnit (siegelBracket T (γ * r)).det)
    (hr_inv : Ring.inverse r.det ∉ closureIntegers S) :
    dualIndex S T γ < dualIndex S T (γ * r) := by
  -- With `C = siegelBracket T γ`, the element `det (rᴴ C)` clears the denominator of `det C⁻¹` but
  -- not that of `det (rᴴ C r)⁻¹`.
  have hC_mul : siegelBracket T (γ * r) = rᴴ * siegelBracket T γ * r := by
    simp [siegelBracket, Matrix.mul_assoc]
  rw [hC_mul] at hunit
  rw [dualIndex, dualIndex, hC_mul]
  generalize siegelBracket T γ = C at hγ hunit ⊢
  obtain ⟨⟨hrH_unit, hC_unit⟩, hr_unit⟩ : (IsUnit rᴴ.det ∧ IsUnit C.det) ∧ IsUnit r.det := by
    simpa only [det_mul, IsUnit.mul_iff] using hunit
  have h_inv : (rᴴ * C * r)⁻¹.det = Ring.inverse r.det * (C⁻¹.det * Ring.inverse rᴴ.det) := by
    simp [det_nonsing_inv, Ring.mul_inverse_rev]
  have h_det : C⁻¹.det = (rᴴ * r).det * (rᴴ * C * r)⁻¹.det := by
    grind [det_mul, Ring.mul_inverse_cancel]
  have h_clear : C⁻¹.det * (rᴴ * C).det = rᴴ.det := by
    grind [det_mul, det_nonsing_inv_mul_det]
  have h_not_clear : (rᴴ * C * r)⁻¹.det * (rᴴ * C).det = Ring.inverse r.det := by
    grind [Ring.mul_inverse_cancel]
  refine denomIndex_lt_of_mul_mem_of_mul_notMem
    (mem_closureIntegers_iff.1 (hr.conjTranspose.mul hr).det_mem) ?_
    (mem_closureIntegers_iff.1 (hr.conjTranspose.mul hγ).det_mem) ?_ ?_ <;>
    simp only [← snd_idemAdele_conjClosure_mul_mul, ← h_det, h_clear, h_not_clear,
      ← mem_closureIntegers_iff]
  exacts [hr.conjTranspose.det_mem, hr_inv]

/-! ### Points that agree on `S ∪ S̄` -/

/-- The point `X` agrees with `g` on `S ∪ S̄` and fixes the isotropic frame of `D` elsewhere. -/
structure AgreesOnClosure (S : Set (FinPlace E)) {W : Space E n s} {W₁ : Space E n₁ s₁}
    (D : W.Splitting W₁ p) (X g : G E s) : Prop where
  /-- `X` and `g` have the same components on `S ∪ S̄`. -/
  closurePart_eq : closurePart S X = closurePart S g
  /-- `X` fixes the frame of `D` off `S ∪ S̄`. -/
  mem_frameStabilizer : X ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)

section

omit [WeilData E]

/-- The part of `g` on `S ∪ S̄` agrees with `g` on `S ∪ S̄` and fixes the frame of `D` elsewhere. -/
lemma AgreesOnClosure.closurePart_self (g : G E s) : AgreesOnClosure S D (closurePart S g) g :=
  ⟨ext_adeleMatrix (by simp [smul_smul, mul_sub]), Splitting.mem_frameStabilizer.2 <| by
    simp [Matrix.add_mul, smul_smul, sub_mul, mul_sub]⟩

/-- A point supported on `S ∪ S̄` fixes the frame of `D` off `S ∪ S̄`. -/
lemma mem_frameStabilizer_of_mem_supportedOn {g : Gf E n} (hg : g ∈ supportedOn n S) :
    ((1, g) : G E s) ∈ D.frameStabilizer (1 - idemAdele S.conjClosure) := by
  have hg_on : componentOn n S g = g :=
    eq_of_supportedOn componentOn_mem_supportedOn hg (by simp +contextual)
  simpa [closurePart, Prod.map, hg_on] using
    (AgreesOnClosure.closurePart_self (S := S) (D := D) (1, g)).mem_frameStabilizer

/-- If `X`, `Y` agree with `g`, `k` on `S ∪ S̄` and fix the frame of `D` elsewhere, then `X * Y`
does so with respect to `g * k`. -/
lemma AgreesOnClosure.mul {X Y g k : G E s} (hX : AgreesOnClosure S D X g)
    (hY : AgreesOnClosure S D Y k) : AgreesOnClosure S D (X * Y) (g * k) :=
  ⟨by rw [map_mul, map_mul, hX.closurePart_eq, hY.closurePart_eq],
    mul_mem hX.mem_frameStabilizer hY.mem_frameStabilizer⟩

end

/-- Let the frame of `D` be that of `B` inside the complement of the plane split off by `A`. If `X`
agrees with `g` on `S ∪ S̄` and fixes the frame of `D` elsewhere, then so does n₊(a) X with respect
to n₊(a) g, for the shift n₊(a) = `A.lineShift B a`. -/
lemma AgreesOnClosure.lineShift_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic) {X g : G E s}
    (hX : AgreesOnClosure S D X g) (a : Matrix Unit p (𝔸 E)) :
    AgreesOnClosure S D (A.lineShift B a * X) (A.lineShift B a * g) :=
  .mul ⟨rfl, (actsOnFrame_lineShift_one hD a).mem_frameStabilizer _⟩ hX

omit [WeilData E] in
/-- If `X` agrees on `S ∪ S̄` with a point `g` that acts on the frame `k` of `D` by `γ` (that is,
`g k = k γ`), and fixes the frame elsewhere, then `X` acts on the frame by `γ` on `S ∪ S̄` and by
`1` elsewhere. -/
lemma AgreesOnClosure.actsOnFrame {X g : G E s} {γ : Matrix p p (𝔸 E)}
    (hX : AgreesOnClosure S D X g) (hg : D.ActsOnFrame g γ) :
    D.ActsOnFrame X (idemAdele S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1) := by
  have h_sum : (closurePart S X).adeleMatrix * idemAdele S.conjClosure • D.kAdelic +
      X.adeleMatrix * (1 - idemAdele S.conjClosure) • D.kAdelic =
      (closurePart S g).adeleMatrix * idemAdele S.conjClosure • D.kAdelic +
        (1 - idemAdele S.conjClosure) • D.kAdelic := by
    rw [hX.closurePart_eq, Splitting.mem_frameStabilizer.1 hX.mem_frameStabilizer]
  simpa [hg, Matrix.mul_add, Matrix.add_mul, smul_smul, mul_sub] using h_sum

/-! ### Integrality -/

/-- If `T` and `γ` are invertible, then so is `siegelBracket T γ = δ⁻¹ γᴴ T γ`. -/
lemma isUnit_det_siegelBracket {γ : Matrix p p (𝔸 E)} (hT : T.det ≠ 0) (hγ : IsUnit γ.det) :
    IsUnit (siegelBracket T γ).det := by
  simp [hγ, hT, ← mapMatrix_apply, ← map_det, IsUnit.pow, siegelBracket]

/-- For invertible `γ`, a column `x`, a row `b` and a scalar `t`, the pairing `tr (T (γ x tᴴ) b)` is
δ times the value of the form `siegelBracket T γ = δ⁻¹ γᴴ T γ` at the columns `γ⁻¹ bᴴ t` and `x`. -/
lemma invDifferentIdele_mul_siegelBracket_apply {γ : Matrix p p (𝔸 E)} (hγ : IsUnit γ.det)
    (x : Matrix p Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (t : Matrix Unit Unit (𝔸 E)) :
    invDifferentIdele E * ((γ⁻¹ * (bᴴ * t))ᴴ * (siegelBracket T γ * x)) () () =
      (T.map toAdele * (γ * x * tᴴ * b)).trace := by
  have h_prod : (γ⁻¹ * (bᴴ * t))ᴴ * (siegelBracket T γ * x) =
      (invDifferentIdele E)⁻¹.val • (tᴴ * b * (T.map toAdele * (γ * x))) := by
    simp [siegelBracket, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹ᴴ, ← conjTranspose_mul γ, hγ]
  calc _ = (tᴴ * b * (T.map toAdele * (γ * x))).trace := by rw [h_prod]; simp [trace]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Let `f` be right invariant under the integral points supported on `S ∪ S̄`, and let `k` be
integral at the finite places. Right translation by the part of `k` on `S ∪ S̄` does not change the
Fourier coefficients of `f` along `D`. -/
lemma centreCoeff_mul_closurePart (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S)) (X : G E s)
    {k : G E s} (hk : k.2 ∈ stdLevel E n) :
    D.centreCoeff T f (X * closurePart S k) = D.centreCoeff T f X := by
  simp [centreCoeff, ← mul_assoc, closurePart, Prod.map, hK, componentOn_mem_stdLevel, hk,
    componentOn_mem_supportedOn]

/-- Let `f` be automorphic and right invariant under the integral points supported on `S ∪ S̄`. Let
the splittings `A`, `B` be adapted to the integral structure, and let the frame of `D` be that of
`B` inside the complement of the plane split off by `A`. Let `X` have the same components on
`S ∪ S̄` as a point `u` that acts on the frame of `D` by `γ`. If the Fourier coefficient of `f`
along `D` at `T` is not zero at `X`, then Siegel's bracket `siegelBracket T γ = δ⁻¹ γᴴ T γ` has
entries integral at the places of `S ∪ S̄`, where δ = ȷκκ̄ is the idele `invDifferentIdele`; that
is, the lattice spanned by the columns of `γ` lies in its dual for the form δ⁻¹ T. -/
lemma isIntMatrix_siegelBracket {T : Matrix p p E} {s₂ : n₂ → ℤˣ}
    {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₂ : Space E n₂ s₂}
    {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p}
    (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S)) (hf : IsAutFunction W f)
    [IsBaseAdapted A] [IsBaseAdapted B] (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {X u : G E s} {γ : Matrix p p (𝔸 E)}
    (hX : closurePart S X = closurePart S u) (hu : D.ActsOnFrame u γ)
    (h_ne : D.centreCoeff T f X ≠ 0) :
    IsIntMatrix (closureIntegers S) (siegelBracket T γ) := by
  -- Integral central elements fix the coefficient and multiply it by a character, which must
  -- therefore be trivial; `Ô E` is self-dual under `selfDualAddChar`.
  intro i j
  suffices h_trivial : ∀ a ∈ Ô E,
      selfDualAddChar E ((idemAdele S.conjClosure * siegelBracket T γ i j).2 * a) = 1 from
    (stdLattice.forall_selfDualAddChar_mul_eq_one_iff _).1 h_trivial
  intro a ha
  let O : Subring (𝔸 E) := (Ô E).comap (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  let M : Matrix p p (𝔸 E) := .single j i (0, a)
  have hM : IsIntMatrix O (M - Mᴴ) := by
    refine .sub ?_ ?_ <;> simp [O, M, IsIntMatrix, single_apply, apply_ite, ha, star_mem_Ô]
  have h_mat : IsIntMatrix O (D.radicalCentre M).adeleMatrix := by
    -- the frame of `D` is the second block of the integral frame of `A.comp B`
    obtain ⟨hk, hl⟩ := isIntMatrix_kAdelic_and_lCoord (A.comp B)
    have hk_D : IsIntMatrix O D.kAdelic := fun i j ↦ by
      simpa only [comp_kAdelic, ← hD, fromCols_apply_inr] using hk i (.inr j)
    have hl_D : IsIntMatrix O D.lCoord := fun i j ↦ by
      simpa only [lCoord, comp_kAdelic, ← hD, Matrix.mul_apply, Matrix.conjTranspose_apply,
        fromCols_apply_inr] using hl (.inr i) j
    simpa only [adeleMatrix_radicalCentre] using IsIntMatrix.one.add ((hk_D.mul hM).mul hl_D)
  have h_centre : (D.radicalCentre M).2 ∈ stdLevel E n := mem_stdLevel.2 h_mat
  have h_char : selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T γ).trace).2 *
      D.centreCoeff T f (X * closurePart S (D.radicalCentre M)) = D.centreCoeff T f X :=
    centreCoeff_mul_radicalCentre hf hX hu M
  rw [centreCoeff_mul_closurePart hK X h_centre, mul_eq_right₀ h_ne] at h_char
  have h_trace : (M * siegelBracket T γ).trace = siegelBracket T γ i j * (0, a) := by
    simp [M, trace_single_mul, mul_comm]
  rw [h_trace] at h_char
  simpa [mul_assoc] using h_char

omit [WeilData E] in
/-- If a point `k` that is integral at the finite places acts by `a` on the frame of a splitting `D`
adapted to the integral structure, then `a` is integral on `S ∪ S̄`. -/
lemma isIntMatrix_closureIntegers_of_actsOnFrame [IsBaseAdapted D] {k : G E s}
    {a : Matrix p p (𝔸 E)} (hk : k.2 ∈ stdLevel E n) (ha : D.ActsOnFrame k a) :
    IsIntMatrix (closureIntegers S) a := by
  let O : Subring (𝔸 E) := (Ô E).comap (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  have hk_int : IsIntMatrix O k.adeleMatrix := mem_stdLevel.1 hk
  -- Read in the integral frame of `D`, `k` is the matrix `a`.
  have ha_int : IsIntMatrix O a := by
    simpa [ha, ← Matrix.mul_assoc] using (isIntMatrix_kAdelic_and_lCoord D.symm).2.mul
      (hk_int.mul (isIntMatrix_kAdelic_and_lCoord D).1)
  intro i j
  simpa [closureIntegers] using mul_mem (idem_mem_Ô S.conjClosure) (ha_int i j)

/-! ### Iwasawa blocks -/

/-- Iwasawa decomposition for the flag of `A.comp B`: every `g` has a right translate `g * κ`, with
`κ` integral at the finite places, that acts on the frame by a block upper triangular matrix. -/
lemma exists_mem_stdLevel_actsOnFrame_fromBlocks (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    (g : G E s) :
    ∃ (κ : G E s) (α : Matrix Unit Unit (𝔸 E)) (β : Matrix Unit p (𝔸 E)) (γ : Matrix p p (𝔸 E)),
      κ.2 ∈ stdLevel E n ∧ (A.comp B).ActsOnFrame (g * κ) (fromBlocks α β 0 γ) := by
  obtain ⟨κ, hκ, b, hb, h_frame, -⟩ := (A.comp B).iwasawa g (Sum.elim 0 1)
  -- The weight is 0 on the line of `A` and 1 on the frame of `B`, so the lower left block is zero.
  have h_zero : b.val.toBlocks₂₁ = 0 := ext fun _ _ ↦ hb zero_lt_one
  exact ⟨κ, b.val.toBlocks₁₁, b.val.toBlocks₁₂, b.val.toBlocks₂₂, hκ.2,
    by simpa only [← h_zero, fromBlocks_toBlocks] using h_frame⟩

/-- Let `g` act on the frame of `A.comp B` by a block upper triangular matrix with last block `γ`.
Up to the unipotent radical of `A`, `g` is an element `u` that acts on the frames of `A.comp B` and
`A.symm.comp B` by block diagonal matrices `t ⊕ γ` and `t' ⊕ γ` with `t'ᴴ t = 1`. -/
lemma exists_eq_radicalElement_mul_actsOnFrame {g : G E s} {α : Matrix Unit Unit (𝔸 E)}
    {β : Matrix Unit p (𝔸 E)} {γ : Matrix p p (𝔸 E)}
    (hg : (A.comp B).ActsOnFrame g (fromBlocks α β 0 γ)) :
    ∃ (c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E)) (z t t' : Matrix Unit Unit (𝔸 E)) (u : G E s),
      g = A.radicalElement c z * u ∧ (A.comp B).ActsOnFrame u (fromBlocks t 0 0 γ) ∧
      (A.symm.comp B).ActsOnFrame u (fromBlocks t' 0 0 γ) ∧ t'ᴴ * t = 1 := by
  obtain ⟨h_line, h_rest⟩ : A.ActsOnFrame g α ∧
      g.adeleMatrix * (A.iAdelic * B.kAdelic) = A.kAdelic * β + A.iAdelic * (B.kAdelic * γ) := by
    simpa [comp_kAdelic, fromCols_ext_iff, fromCols_mul_fromBlocks, Matrix.mul_assoc] using hg
  -- `A` splits `g` as a radical element times a Levi element, with `g₀` on the complement.
  obtain ⟨c, z, t, g₀, hg_eq, -, hg₀⟩ := A.exists_eq_radicalElement_mul_levi h_line
  have h_compl :
      (A.levi (t, g₀)).adeleMatrix * (A.iAdelic * B.kAdelic) = A.iAdelic * (B.kAdelic * γ) := by
    simp [Splitting.levi, hg₀, h_rest, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add]
  have h_k : A.ActsOnFrame (A.levi (t, g₀)) t.val := A.actsOnFrame_levi t g₀
  have h_l : A.symm.ActsOnFrame (A.levi (t, g₀)) (t⁻¹).valᴴ := A.levi_mul_lAdelic t g₀
  refine ⟨c, z, t.val, (t⁻¹).valᴴ, A.levi (t, g₀), hg_eq, ?_, ?_,
    by rw [conjTranspose_conjTranspose, t.inv_mul]⟩
  · simp [ActsOnFrame, comp_kAdelic, mul_fromCols, h_k, h_compl, fromCols_mul_fromBlocks,
      Matrix.mul_assoc]
  · simp only [ActsOnFrame, comp_kAdelic, mul_fromCols, h_l]
    simp [h_compl, fromCols_mul_fromBlocks, Matrix.mul_assoc]

/-- Let the splittings `A`, `B` be adapted to the integral structure, let `h` act on the frame of
`A.comp B` with upper right block `0` and lower blocks `x`, `γ`, and let `h * κ`, with `κ` integral
at the finite places, act by a block upper triangular matrix with last block `γ'`. If
`siegelBracket T γ'` is integral on `S ∪ S̄`, `γ` and `siegelBracket T γ` are invertible and
`γ⁻¹ * x` is not integral on `S ∪ S̄`, then `dualIndex` (the denominator on `S ∪ S̄` of the
determinant of the inverse of `siegelBracket T γ`) is smaller for `γ'` than for `γ`. -/
lemma dualIndex_lt_of_actsOnFrame [IsBaseAdapted A] [IsBaseAdapted B] {h κ : G E s}
    {τ α : Matrix Unit Unit (𝔸 E)} {x : Matrix p Unit (𝔸 E)} {β : Matrix Unit p (𝔸 E)}
    {γ γ' : Matrix p p (𝔸 E)} (hκ : κ.2 ∈ stdLevel E n)
    (hh : (A.comp B).ActsOnFrame h (fromBlocks τ 0 x γ))
    (hhκ : (A.comp B).ActsOnFrame (h * κ) (fromBlocks α β 0 γ')) (hγ : IsUnit γ.det)
    (h_unit : IsUnit (siegelBracket T γ).det)
    (h_int : IsIntMatrix (closureIntegers S) (siegelBracket T γ'))
    (h_not_int : ¬IsIntMatrix (closureIntegers S) (γ⁻¹ * x)) :
    dualIndex S T γ' < dualIndex S T γ := by
  -- Let `a` be the integral matrix of `κ⁻¹` on the frame. Then `x = γ' a₂₁` and `γ = γ' a₂₂`, so
  -- `γ⁻¹ x = a₂₂⁻¹ a₂₁`, and `det a₂₂` has no integral inverse.
  obtain ⟨a, ha⟩ : fromBlocks α β 0 γ' ∣ fromBlocks τ 0 x γ := hhκ.isUnit.dvd
  have hκa : (A.comp B).ActsOnFrame κ⁻¹ a := by
    calc κ⁻¹.adeleMatrix * (A.comp B).kAdelic
        = (h * κ)⁻¹.adeleMatrix * (h.adeleMatrix * (A.comp B).kAdelic) := by
          simp [← Matrix.mul_assoc, ← adeleMatrix_mul]
      _ = (A.comp B).kAdelic * a := by
        rw [hh, ha, ← Matrix.mul_assoc (A.comp B).kAdelic, ← hhκ]
        simp [← Matrix.mul_assoc, ← adeleMatrix_mul]
  have ha_int : IsIntMatrix (closureIntegers S) a :=
    isIntMatrix_closureIntegers_of_actsOnFrame (k := κ⁻¹) (inv_mem hκ) hκa
  have ha₂₂ : IsIntMatrix (closureIntegers S) a.toBlocks₂₂ := fun i j ↦ ha_int (.inr i) (.inr j)
  obtain ⟨rfl, rfl⟩ : x = γ' * a.toBlocks₂₁ ∧ γ = γ' * a.toBlocks₂₂ := by
    rw [← a.fromBlocks_toBlocks, fromBlocks_multiply, fromBlocks_inj] at ha
    simp_all
  have hγ' : IsUnit γ'.det := isUnit_of_mul_isUnit_left (by rwa [← det_mul])
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hγ'] at h_not_int
  refine dualIndex_lt_dualIndex_mul_of_det_inv_notMem h_int ha₂₂ h_unit fun h_inv ↦ h_not_int ?_
  rw [inv_def]
  exact .mul (.smul h_inv ha₂₂.adjugate) fun i j ↦ ha_int (.inr i) (.inl j)

/-! ### Straight points -/

/-- A straight point for the plane split off by `A`: a point that fixes the frame of `D` off
`S ∪ S̄` and agrees on `S ∪ S̄` with a point `u` = `blockPoint` that scales the two isotropic
vectors of `A` by `t` = `lineScalar` and `t'` = `dualScalar` and acts on the image of the frame of
`B` by `γ`. If `A` and `B` are adapted to the integral structure, then on `S ∪ S̄` the lattice of
the point is the direct sum of its parts in the two isotropic lines and in their orthogonal
complement, and the columns of `γ` span its part in the span of the frame of `B`. -/
structure StraightPoint (S : Set (FinPlace E)) (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    (D : W.Splitting W₁ p) where
  /-- The point. -/
  point : G E s
  /-- A point with the same components on `S ∪ S̄` that acts by block diagonal matrices. -/
  blockPoint : G E s
  /-- The scalar by which `u` acts on the isotropic vector of `A`. -/
  lineScalar : Matrix Unit Unit (𝔸 E)
  /-- The scalar by which `u` acts on the isotropic vector of `A.symm`. -/
  dualScalar : Matrix Unit Unit (𝔸 E)
  /-- The matrix by which `u` acts on the image of the frame of `B`. -/
  γ : Matrix p p (𝔸 E)
  /-- The point agrees with `u` on `S ∪ S̄` and fixes the frame of `D` elsewhere. -/
  agrees : AgreesOnClosure S D point blockPoint
  /-- `u` acts on the frame of `A.comp B` by `t ⊕ γ`. -/
  actsOnFrame_comp : (A.comp B).ActsOnFrame blockPoint (fromBlocks lineScalar 0 0 γ)
  /-- `u` acts on the frame of `A.symm.comp B` by `t' ⊕ γ`. -/
  actsOnFrame_symm_comp : (A.symm.comp B).ActsOnFrame blockPoint (fromBlocks dualScalar 0 0 γ)
  /-- The two scalars are dual to each other. -/
  conjTranspose_mul : dualScalarᴴ * lineScalar = 1

namespace StraightPoint

variable (P : StraightPoint S A B D)

/-- The same point, with the two isotropic lines exchanged. -/
def symm : StraightPoint S A.symm B D where
  point := P.point
  blockPoint := P.blockPoint
  lineScalar := P.dualScalar
  dualScalar := P.lineScalar
  γ := P.γ
  agrees := P.agrees
  actsOnFrame_comp := P.actsOnFrame_symm_comp
  actsOnFrame_symm_comp := P.actsOnFrame_comp
  conjTranspose_mul := by simpa using congrArg conjTranspose P.conjTranspose_mul

omit [WeilData E] in
/-- If the frame of `D` is the image of the frame of `B`, then `blockPoint` acts on it by `γ`. -/
lemma actsOnFrame (hD : D.kAdelic = A.iAdelic * B.kAdelic) : D.ActsOnFrame P.blockPoint P.γ := by
  have h_blocks : A.ActsOnFrame P.blockPoint P.lineScalar ∧ D.ActsOnFrame P.blockPoint P.γ := by
    simpa [comp_kAdelic, fromCols_ext_iff, fromCols_mul_fromBlocks, ← hD] using P.actsOnFrame_comp
  exact h_blocks.2

omit [WeilData E] in
lemma isUnit_det (hD : D.kAdelic = A.iAdelic * B.kAdelic) : IsUnit P.γ.det :=
  P.γ.isUnit_iff_isUnit_det.1 (P.actsOnFrame hD).isUnit

/-- Let the frame of `D` be that of `B` inside the complement of the plane split off by `A`. If the
function φ⁺ (`shiftedMean`) of a straight point is not zero, then the coefficient of `f` along `D`
at `T` is not zero at some point that agrees on `S ∪ S̄` with one acting on the frame of `D` by `γ`
and fixes this frame elsewhere. -/
lemma exists_centreCoeff_ne_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (h_ne : A.shiftedMean B D T f P.point ≠ 0) :
    ∃ Y v : G E s, AgreesOnClosure S D Y v ∧ D.ActsOnFrame v P.γ ∧ D.centreCoeff T f Y ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Matrix Unit p (𝔸 E),
      A.partialMean B D T f (A.lineShift B a * P.point) ≠ 0 := Function.ne_iff.1 h_ne
  obtain ⟨b, hb⟩ := Splitting.exists_centreCoeff_ne_zero ha
  refine ⟨_, _, (P.agrees.lineShift_mul hD a).lineShift_mul (A := A.symm) hD b, ?_, hb⟩
  have h_plus : D.ActsOnFrame (A.lineShift B a) 1 := actsOnFrame_lineShift_one hD a
  have h_minus : D.ActsOnFrame (A.symm.lineShift B b) 1 :=
    actsOnFrame_lineShift_one (A := A.symm) hD b
  simpa only [Matrix.one_mul] using h_minus.mul (h_plus.mul (P.actsOnFrame hD))

/-- Let `f` be automorphic and right invariant under the integral points supported on `S ∪ S̄`, let
`A`, `B` be adapted to the integral structure, and let the frame of `D` be that of `B` inside the
complement of the plane split off by `A`. If the function φ⁺ (`shiftedMean`) of a straight point is
not zero, then `siegelBracket T γ = δ⁻¹ γᴴ T γ` is integral on `S ∪ S̄`. -/
lemma isIntMatrix_siegelBracket (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (h_ne : A.shiftedMean B D T f P.point ≠ 0) :
    IsIntMatrix (closureIntegers S) (siegelBracket T P.γ) := by
  obtain ⟨Y, v, hY, hv, hY_ne⟩ := P.exists_centreCoeff_ne_zero hD h_ne
  exact Exchange.isIntMatrix_siegelBracket hK hf hD hY.closurePart_eq hv hY_ne

end StraightPoint

/-- Straightening. Let `f` be automorphic and right invariant under the integral points supported on
`S ∪ S̄`, let the frame of `D` be that of `B` inside the complement of the plane split off by `A`,
and let the partial mean f⁺ be invariant under the shears for a nonempty set `U` of finite places at
the points that fix the frame of `D` off `S ∪ S̄`. Let `X` be such a point, which agrees with `g` on
`S ∪ S̄`, and let `g * κ`, with `κ` integral at the finite places, act on the frame of `A.comp B` by
a block upper triangular matrix with last block `γ`. If f⁺ is not zero at `X`, then the function φ⁺
(`shiftedMean`) is not zero for some straight point with matrix `γ`. For adapted `A`, `B` the
columns of `γ` span the projection, along the line of `A`, of the part of the lattice of `g` in the
span of the frame of `A.comp B`. -/
lemma exists_straightPoint (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hU : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    {X g κ : G E s} {α : Matrix Unit Unit (𝔸 E)} {β : Matrix Unit p (𝔸 E)} {γ : Matrix p p (𝔸 E)}
    (hX : AgreesOnClosure S D X g) (hκ : κ.2 ∈ stdLevel E n)
    (h_flag : (A.comp B).ActsOnFrame (g * κ) (fromBlocks α β 0 γ))
    (h_ne : A.partialMean B D T f X ≠ 0) :
    ∃ P : StraightPoint S A B D, P.γ = γ ∧ A.shiftedMean B D T f P.point ≠ 0 := by
  -- Write `g * κ = h * u` with `h = A.radicalElement c z` in the radical and `u` in the Levi
  -- subgroup, and move `X` by the parts of `h⁻¹` and `κ` on `S ∪ S̄`.
  obtain ⟨c, z, t, t', u, hu, hu_comp, hu_symm, ht⟩ :=
    exists_eq_radicalElement_mul_actsOnFrame h_flag
  have hXκ : AgreesOnClosure S D (X * closurePart S κ) (g * κ) := hX.mul (.closurePart_self κ)
  have hX' :
      AgreesOnClosure S D (closurePart S (A.radicalElement c z)⁻¹ * (X * closurePart S κ)) u := by
    rw [← inv_mul_eq_of_eq_mul hu]
    exact .mul (.closurePart_self _) hXκ
  refine ⟨⟨_, u, t, t', γ, hX', hu_comp, hu_symm, ht⟩, rfl, Function.ne_iff.2 ⟨0, ?_⟩⟩
  -- Singularity removes the part of `h⁻¹`, and the level of `f` that of `κ`.
  have h_radical :
      A.partialMean B D T f (closurePart S (A.radicalElement c z)⁻¹ * (X * closurePart S κ)) =
        A.partialMean B D T f (X * closurePart S κ) := by
    rw [radicalElement_inv, closurePart_radicalElement] at hX' ⊢
    exact partialMean_radicalElement_mul hD hf hU h_shear hXκ.mem_frameStabilizer
      hX'.mem_frameStabilizer
  have h_level : A.partialMean B D T f (X * closurePart S κ) = A.partialMean B D T f X := by
    simp only [partialMean, ← mul_assoc, centreCoeff_mul_closurePart hK _ hκ]
  rwa [shiftedMean_apply_zero, h_radical, h_level]

namespace StraightPoint

variable (P : StraightPoint S A B D)

/-- Supports. Let `f` be automorphic and right invariant under the integral points supported on
`S ∪ S̄`, let `A`, `B` be adapted to the integral structure, let the frame of `D` be that of `B`
inside the complement of the plane split off by `A`, let `det T ≠ 0`, and let the partial mean f⁺ be
invariant under the shears for a nonempty set `U` of finite places at the points that fix the frame
of `D` off `S ∪ S̄`. Let no straight point whose function φ⁺ (`shiftedMean`) is not zero have a
smaller `dualIndex` (the denominator on `S ∪ S̄` of `det (siegelBracket T γ)⁻¹`) than `P`. If the
function φ⁺ of `P` is not zero at `a`, then `γ⁻¹ aᴴ t`, with `t = P.lineScalar`, is integral on
`S ∪ S̄`: the vector `aᴴ t` lies in the lattice spanned by `γ`. -/
lemma isIntMatrix_of_shiftedMean_ne_zero (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0) (hU : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    (h_min : ∀ Q : StraightPoint S A B D, A.shiftedMean B D T f Q.point ≠ 0 →
      dualIndex S T P.γ ≤ dualIndex S T Q.γ)
    {a : Matrix Unit p (𝔸 E)} (ha : A.shiftedMean B D T f P.point a ≠ 0) :
    IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)) := by
  -- Otherwise straightening the point n₊(a) P gives a larger lattice, with a smaller index.
  by_contra h_not
  have h_frame : (A.comp B).ActsOnFrame (A.lineShift B a * P.blockPoint)
      (fromBlocks P.lineScalar 0 (-(aᴴ * P.lineScalar)) P.γ) := by
    simp [← (adeleMatrix _).mul_assoc, P.actsOnFrame_comp, Matrix.mul_assoc, actsOnFrame_lineShift,
      fromBlocks_multiply]
  obtain ⟨κ, α, β, γ', hκ, h_flag⟩ :=
    exists_mem_stdLevel_actsOnFrame_fromBlocks A B (A.lineShift B a * P.blockPoint)
  obtain ⟨Q, rfl, hQ⟩ :=
    exists_straightPoint hK hf hD hU h_shear (P.agrees.lineShift_mul hD a) hκ h_flag ha
  have h_lt : dualIndex S T Q.γ < dualIndex S T P.γ :=
    dualIndex_lt_of_actsOnFrame hκ h_frame h_flag (P.isUnit_det hD)
      (isUnit_det_siegelBracket hT (P.isUnit_det hD)) (Q.isIntMatrix_siegelBracket hK hf hD hQ)
      fun h_neg ↦ h_not (by simpa using h_neg.neg)
  exact (h_min Q hQ).not_gt h_lt

/-- Periods. Let `A` split a hyperbolic plane off the hermitian space `W`, let `B` split the
complement `W₀` along an isotropic frame, and let the isotropic frame of `D` be the image in `W` of
that of `B` (`hD`). Let `f` be continuous and left invariant under the rational points of the
unitary group of `W` (`hf`), and let `det T ≠ 0`.

Let `S` be a set of finite places, `S̄` its conjugate, and `P` a straight point. On `S ∪ S̄` the
point `g = P.point` acts on the frame of `D` by `γ = P.γ` and scales the isotropic vector of
`A.symm` by `t' = P.dualScalar`; elsewhere it fixes the frame of `D`. The function
φ⁺ = `A.shiftedMean B D T f g` sends an adelic row `a` to f⁺(n₊(a) g), where n₊(a) is the shift
`A.lineShift B a` and f⁺(g) is the mean over rows `b` of the Fourier coefficient of `f` along `D`
at `T` at the point `A.symm.lineShift B b * g`. The function φ⁻ is the same for `A.symm`.

Suppose that `γ⁻¹ bᴴ t'` has entries integral on `S ∪ S̄` whenever φ⁻(b) ≠ 0 (`h_supp`), and that
`x` is a column with `siegelBracket T γ * x = δ⁻¹ γᴴ T γ x` integral on `S ∪ S̄` (`hx`), where δ is
the idele `invDifferentIdele E`. Then the row that is `(γ x t'ᴴ)ᴴ` on `S ∪ S̄` and zero elsewhere
is a period of φ⁺; `idemAdele S.conjClosure` is the adele that is 1 on `S ∪ S̄` and 0 elsewhere. -/
lemma shiftedMean_add_of_isIntMatrix {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁}
    {f : G E s → ℂ} {D : W.Splitting W₁ p} {T : Matrix p p E} {s₂ : n₂ → ℤˣ}
    {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₂ : Space E n₂ s₂}
    {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} (P : StraightPoint S A B D)
    (hf : IsAutFunction W f) (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0)
    (h_supp : ∀ b : Matrix Unit p (𝔸 E), A.symm.shiftedMean B D T f P.point b ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar)))
    {x : Matrix p Unit (𝔸 E)} (hx : IsIntMatrix (closureIntegers S) (siegelBracket T P.γ * x))
    (y : Matrix Unit p (𝔸 E)) :
    A.shiftedMean B D T f P.point (y + idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ) =
      A.shiftedMean B D T f P.point y := by
  -- Left translation by n₊(a) multiplies φ⁻ by a character that is trivial on its support. So it
  -- does not change φ⁻, nor therefore φ⁺, which it translates by `a`.
  set a : Matrix Unit p (𝔸 E) := idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ with ha
  have h_char (b : Matrix Unit p (𝔸 E)) (hb : A.symm.shiftedMean B D T f P.point b ≠ 0) :
      (stdAddChar E (T.map toAdele * -(aᴴ * b)).trace : ℂ) = 1 := by
    let c : 𝔸 E := ((P.γ⁻¹ * (bᴴ * P.dualScalar))ᴴ * (siegelBracket T P.γ * x)) () ()
    have hc : -c ∈ closureIntegers S := neg_mem ((h_supp b hb).conjTranspose.mul hx () ())
    have h_trace : (T.map toAdele * -(aᴴ * b)).trace =
        idemAdele S.conjClosure * (invDifferentIdele E * -c) := by
      rw [mul_neg _ c, invDifferentIdele_mul_siegelBracket_apply (P.isUnit_det hD)]
      simp [ha]
    rw [h_trace, stdAddChar_idemAdele_mul,
      selfDualAddChar_eq_one_of_mem (mem_closureIntegers_iff.1 hc)]
  have h_minus : A.symm.shiftedMean B D T f (A.lineShift B a * P.point) =
      (1 : ℂ) • A.symm.shiftedMean B D T f P.point := by
    funext b
    rw [one_smul, shiftedMean_symm_lineShift_mul hD hf]
    rcases eq_or_ne (A.symm.shiftedMean B D T f P.point b) 0 with hb | hb
    · rw [hb, mul_zero]
    · rw [h_char b hb, one_mul]
  have h_plus : A.shiftedMean B D T f (A.lineShift B a * P.point) =
      (1 : ℂ) • A.shiftedMean B D T f P.point :=
    shiftedMean_symm_eq_smul (A := A.symm) hD hf hT h_minus
  calc A.shiftedMean B D T f P.point (y + a)
      = A.shiftedMean B D T f (A.lineShift B a * P.point) y :=
        (shiftedMean_lineShift_mul a y P.point).symm
    _ = A.shiftedMean B D T f P.point y := by rw [h_plus, one_smul]

/-- Let `f` be automorphic, let the frame of `D` be that of `B` inside the complement of the plane
split off by `A`, and let `det T ≠ 0`. Let the function φ⁺ (`shiftedMean`) of the straight point `P`
be nonzero. Suppose that `γ⁻¹ aᴴ t`, with `t = P.lineScalar`, is integral on `S ∪ S̄` at each `a` in
the support of φ⁺, and `γ⁻¹ bᴴ t'`, with `t' = P.dualScalar`, at each `b` in the support of φ⁻. Then
the inverse of `siegelBracket T γ = δ⁻¹ γᴴ T γ` is integral on `S ∪ S̄`: the lattice spanned by `γ`
contains its dual. -/
lemma isIntMatrix_inv_siegelBracket (hf : IsAutFunction W f)
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0)
    (h_ne : A.shiftedMean B D T f P.point ≠ 0)
    (h_plus : ∀ a : Matrix Unit p (𝔸 E), A.shiftedMean B D T f P.point a ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)))
    (h_minus : ∀ b : Matrix Unit p (𝔸 E), A.symm.shiftedMean B D T f P.point b ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar))) :
    IsIntMatrix (closureIntegers S) (siegelBracket T P.γ)⁻¹ := by
  -- A column `x` of the inverse gives a period `a` of φ⁺, the difference of two points of the
  -- support.
  intro i j
  let x : Matrix p Unit (𝔸 E) := replicateCol Unit fun k ↦ (siegelBracket T P.γ)⁻¹ k j
  let a : Matrix Unit p (𝔸 E) := idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ
  have hx : IsIntMatrix (closureIntegers S) (siegelBracket T P.γ * x) := fun k _ ↦ by
    change (siegelBracket T P.γ * (siegelBracket T P.γ)⁻¹) k j ∈ closureIntegers S
    rw [mul_nonsing_inv _ (isUnit_det_siegelBracket hT (P.isUnit_det hD))]
    exact IsIntMatrix.one k j
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h_ne
  have hy_add : A.shiftedMean B D T f P.point (y + a) ≠ 0 :=
    (P.shiftedMean_add_of_isIntMatrix hf hD hT h_minus hx y).trans_ne hy
  have h_diff : P.γ⁻¹ * ((y + a)ᴴ * P.lineScalar) - P.γ⁻¹ * (yᴴ * P.lineScalar) = idemAdele
    S.conjClosure • x := by
    simp [a, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, P.conjTranspose_mul,
      P.isUnit_det hD]
  have h_part := (h_plus _ hy_add).sub (h_plus y hy)
  rw [h_diff] at h_part
  simpa [x, mem_closureIntegers_iff, ← mul_assoc] using h_part i ()

end StraightPoint

/-- After Freitag: a singular form is governed by its unimodular coefficients.

Let `f` be an automorphic function that is right invariant under the integral points supported on
`S ∪ S̄` (`hK`, `hf`), and let the splittings `A`, `B` be adapted to the integral structure. Let the
frame of `D` be that of `B` inside the complement of the plane split off by `A` (`hD`), let
`det T ≠ 0`, and let `U` be a nonempty set of finite places. Suppose that the partial means f⁺ and
f⁻ are invariant under the shears for `U` (`ShearInvariant … (idemAdele U)`; in the proof this lets
f⁺ drop a left factor `A.radicalElement c z` taken on `S ∪ S̄`) at the points that fix the frame of
`D` off `S ∪ S̄` (`h_shear`, `h_shear_symm`). Suppose that the Fourier coefficient of `f` along `D`
at `T` vanishes at the points that act on the frame by `γ` on `S ∪ S̄` and trivially elsewhere,
whenever `siegelBracket T γ = δ⁻¹ γᴴ T γ` and a left inverse of it are integral on `S ∪ S̄`
(`h_unimodular`). Then the coefficient vanishes at all points that fix the frame of `D` off
`S ∪ S̄`. -/
theorem centreCoeff_eq_zero_of_unimodular (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f)
    {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
    {W₂ : Space E n₂ s₂} {U : Set (FinPlace E)}
    (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0) (hU_ne : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    (h_shear_symm : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.symm.ShearInvariant B D T f (idemAdele U) g)
    (h_unimodular : ∀ (X : G E s) (γ : Matrix p p (𝔸 E)),
      D.ActsOnFrame X (idemAdele S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1) →
      IsPrimitiveMatrix (closureIntegers S) (siegelBracket T γ) → D.centreCoeff T f X = 0)
    {g : G E s} (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)) :
    D.centreCoeff T f g = 0 := by
  -- Otherwise some straight point has φ⁺ ≠ 0. For one with the least index, φ⁺ and φ⁻ are supported
  -- on its lattice up to the scales `P.lineScalar`, `P.dualScalar`. The lattice is then self-dual,
  -- and `h_unimodular` makes φ⁺ zero.
  by_contra hg_ne
  have h_exists : {P : StraightPoint S A B D | A.shiftedMean B D T f P.point ≠ 0}.Nonempty := by
    -- φ⁺ determines the coefficient at `g`, so it is not zero; straighten a shift of `g`
    obtain ⟨a, ha⟩ := Function.ne_iff.1 <|
      mt (centreCoeff_eq_zero_of_shiftedMean_eq_zero hD hf hT) hg_ne
    obtain ⟨κ, α, β, γ, hκ, h_flag⟩ :=
      exists_mem_stdLevel_actsOnFrame_fromBlocks A B (A.lineShift B a * g)
    obtain ⟨P, -, hP⟩ := exists_straightPoint hK hf hD hU_ne h_shear
      (AgreesOnClosure.lineShift_mul hD ⟨rfl, hg⟩ a) hκ h_flag ha
    exact ⟨P, hP⟩
  obtain ⟨P, hP, h_least⟩ :=
    (measure fun P : StraightPoint S A B D ↦ dualIndex S T P.γ).wf.has_min _ h_exists
  have h_min (Q : StraightPoint S A B D) (hQ : A.shiftedMean B D T f Q.point ≠ 0) :
      dualIndex S T P.γ ≤ dualIndex S T Q.γ := not_lt.1 (h_least Q hQ)
  have h_min_symm (Q : StraightPoint S A.symm B D) (hQ : A.symm.shiftedMean B D T f Q.point ≠ 0) :
      dualIndex S T P.γ ≤ dualIndex S T Q.γ :=
    h_min Q.symm (mt (shiftedMean_symm_eq_zero hD hf hT) hQ)
  have h_plus (a : Matrix Unit p (𝔸 E)) (ha : A.shiftedMean B D T f P.point a ≠ 0) :
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)) :=
    P.isIntMatrix_of_shiftedMean_ne_zero hK hf hD hT hU_ne h_shear h_min ha
  have h_minus (b : Matrix Unit p (𝔸 E)) (hb : A.symm.shiftedMean B D T f P.point b ≠ 0) :
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar)) :=
    P.symm.isIntMatrix_of_shiftedMean_ne_zero hK hf hD hT hU_ne h_shear_symm h_min_symm hb
  have h_prim : IsPrimitiveMatrix (closureIntegers S) (siegelBracket T P.γ) :=
    ⟨P.isIntMatrix_siegelBracket hK hf hD hP, _,
      P.isIntMatrix_inv_siegelBracket hf hD hT hP h_plus h_minus,
      nonsing_inv_mul _ (isUnit_det_siegelBracket hT (P.isUnit_det hD))⟩
  obtain ⟨Y, v, hY, hv, hY_ne⟩ := P.exists_centreCoeff_ne_zero hD hP
  exact hY_ne (h_unimodular Y P.γ (hY.actsOnFrame hv) h_prim)

end SingularForms

end New.Exchange

end

end GrhPort6

-- Lib.SiegelWeil.Tower.PrincipalIdeles
section GrhPort7

/-!
# Principal ideles and a majorant on the complex torus

* `New.principalAdeleUnits`: the principal ideles, a discrete subgroup of the units of the adele
  ring.
* `New.integrable_prod_inv_one_add_log_sq`: `∏ x, (1 + (log |a x|) ^ 2)⁻¹` is integrable for Haar
  measure on `(ι → ℂ)ˣ`; it serves as a majorant at the infinite places.

Notions from other files:

* `New.CMType E`: E is a CM number field with, for each infinite place, a chosen complex embedding
  inducing it.
* `New.toAdele`: the diagonal embedding of E in its adeles, given at the infinite places by the
  chosen embeddings.
* `New.ratAdeles E`: the image of E under `New.toAdele`, a lattice in the adeles.
-/

namespace New

open MeasureTheory Measure Complex

variable (E : Type*) {ι : Type*} [Field E] [CMType E]

/-- The principal ideles: the image of E^× in the unit group of the adeles. -/
noncomputable def principalAdeleUnits : Subgroup (𝔸 E)ˣ :=
  (Units.map (toAdele (E := E)).toMonoidHom).range

/-- For a CM field E, the principal ideles, that is the image of E^× in the units of the adele ring,
form a discrete subgroup: they map into the discrete set `New.ratAdeles E`, the image of E in the
adeles. -/
instance : DiscreteTopology (principalAdeleUnits E) := by
  -- The principal ideles lie in the preimage of the discrete set of rational adeles.
  have h_rat : IsDiscrete (ratAdeles E : Set (𝔸 E)) :=
    ⟨isCovolOneLattice_ratAdeles.toDiscreteTopology⟩
  have h_subset :
      (principalAdeleUnits E : Set (𝔸 E)ˣ) ⊆ Units.val ⁻¹' (ratAdeles E : Set (𝔸 E)) := by
    simp [principalAdeleUnits, ratAdeles, Set.range_subset_iff]
  have h_discrete : IsDiscrete (Units.val ⁻¹' (ratAdeles E : Set (𝔸 E))) :=
    h_rat.preimage (by fun_prop) Units.val_injective
  exact (h_discrete.mono h_subset).to_subtype

@[simp]
lemma piUnits_val_apply_ne_zero (a : (ι → ℂ)ˣ) (x : ι) : a.val x ≠ 0 := (a.isUnit.apply x).ne_zero

/-- For a finite index type `ι`, the function `a ↦ ∏ x, (1 + (log |a x|) ^ 2)⁻¹` on the group
`(ι → ℂ)ˣ` is integrable for Haar measure. -/
lemma integrable_prod_inv_one_add_log_sq [Fintype ι] :
    Integrable (fun a : (ι → ℂ)ˣ ↦ ∏ x : ι, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹) haar := by
  -- Push Haar measure forward along the map `L` sending `a` to `fun x ↦ log |a x|`. The image is
  -- translation invariant and finite on compact sets, hence a multiple of Lebesgue measure on
  -- `ι → ℝ`, for which `t ↦ ∏ x, (1 + t x ^ 2)⁻¹` is integrable.
  let L (a : (ι → ℂ)ˣ) (x : ι) : ℝ := Real.log ‖a.val x‖
  have h_unit (t : ι → ℝ) (θ : ι → Circle) :
      IsUnit fun x : ι ↦ exp (t x : ℝ) * (θ x : Circle) := by simp [Pi.isUnit_iff]
  -- polar coordinates: the unit with moduli `exp (t x)` and phases `θ x`
  let polar (t : ι → ℝ) (θ : ι → Circle) : (ι → ℂ)ˣ := (h_unit t θ).unit
  have hL : Measurable L := by
    refine measurable_pi_iff.2 fun x ↦ ?_
    have h_eval : Measurable fun a : (ι → ℂ)ˣ ↦ a.val x := .eval (by fun_prop)
    exact h_eval.norm.log
  have h_polar : Continuous polar.uncurry := by
    rw [Units.isOpenEmbedding_val.isInducing.continuous_iff]
    change Continuous (fun p : (ι → ℝ) × (ι → Circle) ↦
      fun x : ι ↦ Complex.exp (p.1 x : ℝ) * (p.2 x : ℂ))
    fun_prop
  -- `L` turns multiplication by `polar t 1` into translation by `t`
  have h_conj (t : ι → ℝ) : Function.Semiconj L (polar t 1 * ·) (t + ·) := by
    simp [Function.Semiconj, funext_iff, L, polar, Real.log_mul]
  have h_inv : (haar.map L).IsAddLeftInvariant := by
    refine ⟨fun t ↦ ?_⟩
    have h_mul : MeasurePreserving (polar t 1 * ·) haar haar := measurePreserving_mul_left haar _
    have h_add : Measurable fun s : ι → ℝ ↦ t + s := by fun_prop
    exact ((hL.measurePreserving haar).of_semiconj h_mul (h_conj t) h_add).map_eq
  -- the preimage of a compact `K` lies in the image under `polar` of `K × (ι → Circle)`
  have h_fin : IsFiniteMeasureOnCompacts (haar.map L) := by
    refine ⟨fun K hK ↦ ?_⟩
    have h_sub : L ⁻¹' K ⊆ polar.uncurry '' K ×ˢ Set.univ := by
      intro a ha
      refine ⟨(L a, fun x ↦ Circle.exp (arg (a.val x))), ⟨ha, trivial⟩, ?_⟩
      ext x
      simp [polar, L, exp_log, ofReal_log]
    rw [map_apply hL hK.measurableSet]
    have h_compact : IsCompact (polar.uncurry '' K ×ˢ Set.univ) :=
      (hK.prod isCompact_univ).image h_polar
    exact (measure_mono h_sub).trans_lt h_compact.measure_lt_top
  have h_int : Integrable (fun t : ι → ℝ ↦ ∏ x : ι, (1 + t x ^ 2)⁻¹) (haar.map L) := by
    rw [(haar.map L).isAddLeftInvariant_eq_smul volume]
    have h_volume : Integrable (fun t : ι → ℝ ↦ ∏ x : ι, (1 + t x ^ 2)⁻¹) := by
      rw [volume_pi]
      exact Integrable.fintype_prod
        (μ := fun _ : ι ↦ (volume : Measure ℝ))
        (f := fun (_ : ι) (t : ℝ) ↦ (1 + t ^ 2)⁻¹)
        (fun _ ↦ integrable_inv_one_add_sq)
    exact h_volume.smul_measure_nnreal
  exact h_int.comp_measurable hL

end New

end GrhPort7

-- Lib.SiegelWeil.Tower.LineTerms
section GrhPort8

/-!
# Coordinates on a line parabolic and Poisson's formula for terms along lines

This file concerns the stabiliser of an isotropic line in a hermitian space `V'`, split by
`D : V'.Splitting V Unit` into a hyperbolic plane and `V`. It gives coordinates on the unipotent
radical and on the Levi factor of this stabiliser.

## Main definitions and results

* `New.Exchange.lineTerm`: two families, indexed by an adele, of operators from `Hom(W', V')` data
  to those of `Hom(W, V)`: a rank-one translation, then both zero terms.
* `New.Exchange.lineTerm_pairWeil_levi`: if the line of `W'` is fixed or `W` and `V` have equal
  rank, they intertwine the Weil representations `New.pairWeil` on Levi elements, up to a scalar and
  a rescaling of the adele.
* `New.Exchange.tsum_lineTerm`: the theta sums over `E` of the two families agree, since they are
  the two mixed models of one hyperbolic plane.
* `New.Exchange.lineTermSplitting`, `New.Exchange.frameAt_lineTermSplitting`: the splittings behind
  the two models, and their frames.

Notions from other files:
* `New.Space`: a hermitian space over `E` with Gram matrix `J` and an adelic frame `x` that
  diagonalises `J` at every place; `𝒮 V` is its data space and `θ V` the theta functional on it.
* `New.Space.Splitting`: for `D : V.Splitting V₀ p`, dual isotropic frames `k`, `l` indexed by `p`
  and an isometric embedding `i` of `V₀` orthogonal to both, which together fill `V`.
* `New.Space.Splitting.zeroTerm`: the map `𝒮 V → 𝒮 V₀` that averages over the adelic span of `k`
  modulo its rational points; `D.slice x` is translation by `l x` followed by it.
* `New.Space.Splitting.levi`: the homomorphism sending `(m, g₀)` to the element that acts by `m` on
  the frame `k`, by `g₀` on `V₀` and by `m*⁻¹` on the frame `l`.
* `New.pairWeil W V a b`: the Weil representation of the two unitary groups on `𝒮 (W.hom V)`,
  twisted by the automorphic characters `a` and `b` of the determinants.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## Coordinates on the radical and Levi factor of a line stabiliser

For a splitting `D : V'.Splitting V Unit` of `V'` into a hyperbolic plane and `V`, coordinates on
the stabiliser of the isotropic line: `New.Exchange.lineRadical` on the unipotent radical and
`New.Exchange.lineLevi` on the Levi factor.
-/

section LineParabolic

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s}
  (D : V'.Splitting V Unit)

/-- The element `D.radicalElement c b` of the unipotent radical with `c = V.x⁻¹ * q.1` and
`b = 2 q.2`. -/
abbrev lineRadical (q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) : G E t :=
  D.radicalElement (V.x⁻¹.val * q.1) (toAdele (2 : E) • q.2)

/-- The homomorphism that sends an idele `a` and an element `g` of the group of `V` to the Levi
element `D.levi (a⁻¹, g)`, which acts by `a⁻¹` on the isotropic line. -/
def lineLevi : (𝔸 E)ˣ × G E s →* G E t :=
  D.levi.comp (((Matrix.GeneralLinearGroup.scalar Unit).comp invMonoidHom).prodMap (.id (G E s)))

end LineParabolic

/-!
## Terms along a line in two models and Poisson's formula

Let `A` split `W'` as a hyperbolic plane plus `W`, and `X` split `V'` as a hyperbolic plane plus `V`
(`New.Space.Splitting`: isotropic dual frames `k`, `l` and an isometry `i`; `kAdelic`, `lAdelic`,
`iAdelic` are these in adelic coordinates, `kCoord`, `lCoord`, `iCoord` the forms that give the
three coordinates of a vector).
-/

section TwoLineTerms

open Matrix Kronecker Fintype WeilData Space Splitting Function

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

/-- The term at the adele `a`, from `𝒮 (W'.hom V')` to `𝒮 (W.hom V)`, in the model `β`. For
`β = true` it is translation by the map `a • X.kAdelic * A.kCoord`, followed by the zero term along
the line of `A` and then the one along the line of `X`. For `β = false` it is translation by
`a • X.lAdelic * A.lCoord`, followed by the zero term along the line of `X` and then that of `A`. -/
noncomputable def lineTerm (β : Bool) (a : 𝔸 E) : 𝒮 (W'.hom V') →L[ℂ] 𝒮 (W.hom V) :=
  if β then (X.homTarget W).zeroTerm ∘L A.homSlice V' (a • X.kAdelic)
  else (A.homSource V).zeroTerm ∘L (X.homTarget W').zeroTerm ∘L
    ϱ (W'.hom V') (matrixToVec (a • X.lAdelic * A.lCoord))

section

omit [WeilData E]

/-- The block on `W` of the Levi element of `A` attached to an invertible `m` and a unitary `g`
is `g`. -/
lemma iCoord_levi_iAdelic (m : GL Unit (𝔸 E)) (g : G E s) :
    A.iCoord * ((A.levi (m, g)).adeleMatrix * A.iAdelic) = g.adeleMatrix := by
  simp [Splitting.levi, Matrix.mul_assoc, G.adeleMatrix_ofMatrix, Matrix.add_mul, coord_mul_frame,
    coord_mul_frame_mul]

/-- The Levi element of `A` acting by the scalar `u` on its line, on the right, and the inverse of
`lineLevi X (c, h)`, on the left, scale the rank-one map `X.kAdelic * A.kCoord` by `c * u`. -/
lemma lineLevi_inv_mul_kAdelic_mul_levi (u c : (𝔸 E)ˣ) (g : G E s) (h : G E t) :
    (lineLevi X (c, h))⁻¹.adeleMatrix *
        (X.kAdelic * (A.kCoord * (A.levi (GeneralLinearGroup.scalar Unit u, g)).adeleMatrix)) =
      (↑(c * u) : 𝔸 E) • (X.kAdelic * A.kCoord) := by
  simp [lineLevi, Splitting.levi, G.adeleMatrix_inv, G.adeleMatrix_ofMatrix, conjTranspose_coord,
    Pi.star_def, ← smul_eq_diagonal_mul, smul_smul, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, stdForm_mul_stdForm_mul, coord_mul_frame_mul, mul_comm]

/-- The Levi element of `A` acting by the scalar `u` on its line, on the right, and the inverse of
`lineLevi X (c, h)`, on the left, scale the rank-one map `X.lAdelic * A.lCoord` by the conjugate of
`(c * u)⁻¹`. -/
lemma lineLevi_inv_mul_lAdelic_mul_levi (u c : (𝔸 E)ˣ) (g : G E s) (h : G E t) :
    (lineLevi X (c, h))⁻¹.adeleMatrix *
        (X.lAdelic * (A.lCoord * (A.levi (GeneralLinearGroup.scalar Unit u, g)).adeleMatrix)) =
      star (↑(c * u)⁻¹ : 𝔸 E) • (X.lAdelic * A.lCoord) := by
  simp [lineLevi, Splitting.levi, G.adeleMatrix_inv, G.adeleMatrix_ofMatrix, conjTranspose_coord,
    Pi.star_def, ← smul_eq_diagonal_mul, smul_smul, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, stdForm_mul_stdForm_mul, coord_mul_frame_mul, mul_comm]

end

/-- Equivariance of `lineTerm` under Levi elements. `lineTerm A X β ξ` is the term at the adele `ξ`
from data on `Hom(W', V')` to data on `Hom(W, V)`, in one of two models chosen by `β`. Let the idele
`u` act on the line of `A` in `W'` and `c⁻¹` on that of `X` in `V'`, and assume that `u = 1` or that
`W` and `V` have equal rank. Apply these Levi elements (with `g`, `h` on `W`, `V`) in the
representation twisted by `a * upsilonU1`, with `upsilonU1` the fixed splitting character on
norm-one ideles. The result is the following, with `x = c * u`: replace `ξ` by `ξ x` if `β` holds
and by `ξ (star x)⁻¹` otherwise, apply `(g, h)` in the representation twisted by `a`, and multiply
by `√|u|^(2 card r + 2) / (a.spaceChar (card n) x * √|x|^(card n + 2))`, where the `+ 2` in the last
exponent is present only when `β` is false. Here `a.spaceChar k` is the idele character attached to
`a` in rank `k`, and `|·|` is the idele norm `ideleAbs`. -/
lemma lineTerm_pairWeil_levi {u : (𝔸 E)ˣ} (hu : u = 1 ∨ card r = card n) (a : AutChar E) (β : Bool)
    (ξ : 𝔸 E) (g : G E s) (c : (𝔸 E)ˣ) (h : G E t) (f : 𝒮 (W'.hom V')) :
    let x : (𝔸 E)ˣ := c * u
    lineTerm A X β ξ (pairWeil W' V' (a * upsilonU1) (a * upsilonU1)
        (A.levi (GeneralLinearGroup.scalar Unit u, g), lineLevi X (c, h)) f) =
      (√(ideleAbs u) ^ (2 * card r + 2) /
          ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ (card n + (if β then 0 else 2))) : ℂ) •
        pairWeil W V a a (g, h) (lineTerm A X β (ξ * (if β then ↑x else star ↑x⁻¹)) f) := by
  intro x
  -- The zero terms along the lines of `X` and of `A` under a Levi point, for any partner `T`.
  have h_target {m : Type} [Fintype m] [DecidableEq m] {σ : m → ℤˣ} (T : Space E m σ)
      (b b' : AutChar E) (k : G E σ) (φ : 𝒮 (T.hom V')) :
      (X.homTarget T).zeroTerm (pairWeil T V' b (b' * upsilonU1) (k, lineLevi X (c, h)) φ) =
        (((b.spaceChar (card m)).val c : ℂ)⁻¹ * (√(ideleAbs c) ^ card m : ℂ)⁻¹) •
          pairWeil T V b b' (k, h) ((X.homTarget T).zeroTerm φ) := by
    simpa [lineLevi] using X.homTarget_zeroTerm_pairWeil T b b' _ h _
      (X.actsOnFrame_levi (.scalar _ c⁻¹) h) (iCoord_levi_iAdelic X _ h) k φ
  have h_source {m : Type} [Fintype m] [DecidableEq m] {σ : m → ℤˣ} (T : Space E m σ)
      (b b' : AutChar E) (k : G E σ) (φ : 𝒮 (W'.hom T)) :
      (A.homSource T).zeroTerm (pairWeil W' T (b * upsilonU1) b' (A.levi (.scalar _ u, g), k) φ) =
        (((b'.spaceChar (card m)).val u : ℂ)⁻¹ * √(ideleAbs u) ^ card m) •
          pairWeil W T b b' (g, k) ((A.homSource T).zeroTerm φ) := by
    simpa using A.homSource_zeroTerm_pairWeil T b b' _ g _
      (A.actsOnFrame_levi (.scalar _ u) g) (iCoord_levi_iAdelic A _ g) k φ
  -- The scalars given by the two laws agree with the stated one: if `u = 1` or the ranks are equal,
  -- the powers of the splitting character and of the norm at `u` match, by field arithmetic.
  obtain ⟨h_scalar_k, h_scalar_l⟩ :
      (((a * upsilonU1).spaceChar (card r')).val u : ℂ)⁻¹ * √(ideleAbs u) ^ card r' *
        (((a.spaceChar (card n)).val c : ℂ)⁻¹ * (√(ideleAbs c) ^ card n : ℂ)⁻¹) =
      √(ideleAbs u) ^ (2 * card r + 2) / ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ card n) ∧
      (((a * upsilonU1).spaceChar (card n')).val c : ℂ)⁻¹ * (√(ideleAbs c) ^ card n' : ℂ)⁻¹ *
        (((a.spaceChar (card r)).val u : ℂ)⁻¹ * √(ideleAbs u) ^ card r) =
      √(ideleAbs u) ^ (2 * card r + 2) /
        ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ (card n + 2)) := by
    obtain hu | hu := hu <;> simp [x, hu, A.card_eq, X.card_eq, AutChar.spaceChar, field, pow_add,
      baseChange_upsilonU1, circleChar_inv_apply, pow_mul', mul_pow, ideleAbs_nonneg_and_ne_zero]
  -- In each model move `ϱ` across `pairWeil`, which rescales `ξ`, then apply the two laws.
  cases β <;> simp [x, lineTerm, homSlice, rho_pairWeil, h_target, h_source, Matrix.mul_assoc,
    vecToMatrix_matrixToVec, lineLevi_inv_mul_kAdelic_mul_levi, lineLevi_inv_mul_lAdelic_mul_levi,
    smul_smul, h_scalar_k, h_scalar_l, -matrixToVec_smul]

/-- The index set of the isotropic frames that split `W'.hom V'` over `W.hom V`. The right summand
indexes one line of the hyperbolic plane `Hom(A, B) ⊕ Hom(A*, B*)`, where `A`, `A*` are the lines
spanned by `A.k`, `A.l` and `B`, `B*` those spanned by `X.k`, `X.l`. -/
abbrev LineIndex (n r : Type) : Type := (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit

/-- A shortcut: the search for this instance inside larger index sets exceeds the default size. -/
instance : DecidableEq (LineIndex n r) := inferInstance

/-- The splitting of `Hom(W', V')` along `Hom(W ⊕ A*, B) ⊕ Hom(A*, V)`, over the plane
`Hom(A, B) ⊕ Hom(A*, B*)` plus `Hom(W, V)`. Here `hyperbolicSum p T` is the orthogonal sum of
`card p` hyperbolic planes and `T`, and `A`, `A*`, `B`, `B*` are the lines as in `LineIndex`. -/
noncomputable def planeSplitting :
    (W'.hom V').Splitting (hyperbolicSum (Unit × Unit) (W.hom V))
      (Unit × (n ⊕ Unit) ⊕ r × Unit) := by
  -- `A.kᴴ * W'.J`, `A.lᴴ * W'.J` and `W.J⁻¹ * A.iᴴ * W'.J` are the coordinates on `W'` along
  -- `A*`, `A` and `W`. The relations of the frame follow from those of `A` and `X`.
  use fromCols (X.k ⊗ₖ (fromRows (W.J * (W.J⁻¹ * A.iᴴ * W'.J)) (A.kᴴ * W'.J))ᵀ)
      ((X.i * V.J⁻¹) ⊗ₖ (A.kᴴ * W'.J)ᵀ),
    fromCols (X.l ⊗ₖ (fromRows (W.J⁻¹ * A.iᴴ * W'.J) (A.lᴴ * W'.J))ᵀ) (X.i ⊗ₖ (A.lᴴ * W'.J)ᵀ),
    fromCols (fromCols (X.k ⊗ₖ (A.lᴴ * W'.J)ᵀ) (X.l ⊗ₖ (A.kᴴ * W'.J)ᵀ))
      (X.i ⊗ₖ (W.J⁻¹ * A.iᴴ * W'.J)ᵀ)
  all_goals
    simp [hom, hyperbolicSum, conjTranspose_J, ← W'.J⁻¹.mul_assoc, ← Matrix.mul_assoc _ (i _),
      conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki, gram_ll, gram_li, gram_il,
      gram_ii, gram_lk, gram_kl, gram_ik, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  -- `↓`: the Gram relations must fire before their subterms are simplified.
  all_goals simp [← ext_iff, A.card_eq, X.card_eq, Matrix.mul_assoc, ↓gram_ik, ↓gram_ii, ↓gram_il,
    fromBlocks_one]
  ring

variable (W V) in
/-- The two splittings over `Hom(W, V)` of the plane `Hom(A, B) ⊕ Hom(A*, B*)` plus `Hom(W, V)`.
For `β = true` the first line is the frame `l` of the translation and the second the frame `k` of
the zero term; for `β = false` the two lines are exchanged. -/
noncomputable def planeModel (β : Bool) :
    (hyperbolicSum (Unit × Unit) (W.hom V)).Splitting (W.hom V) (Unit × Unit) :=
  cond β (removePlanes (Unit × Unit) (W.hom V)) (removePlanes (Unit × Unit) (W.hom V)).symm

/-- In each model, the adelic frame `l` of the plane, embedded in `Hom(W', V')` by `planeSplitting`,
is the Kronecker product of the frames of the two lines that translate in `lineTerm`. -/
lemma planeSplitting_iAdelic_mul_planeModel_lAdelic (β : Bool) :
    (planeSplitting A X).iAdelic * (planeModel W V β).lAdelic =
      cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ) := by
  cases β <;> simp [planeModel, planeSplitting, removePlanes, Splitting.symm, kAdelic, lAdelic,
    iAdelic, kCoord, lCoord, Space.map_J, hom_point_inv_mul_kronecker, conjTranspose_map_toAdele,
    Matrix.mul_assoc, ratMap_mul_toAdele, fromCols_mul_fromRows, -coe_units_inv, -transpose_mul]

/-- Each line term is the zero term for `planeSplitting` followed by the mixed term `slice`
(translation by `l`, then the zero term) of `planeModel W V β`, the model `β` of the hyperbolic
plane, at the vector with single coordinate `a`. -/
lemma lineTerm_eq_comp_zeroTerm (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a =
      (planeModel W V β).slice (matrixToVec (scalar Unit a)) ∘L (planeSplitting A X).zeroTerm := by
  -- Both sides are a zero term in stages after the same translation.
  have h_zeroTerm : cond β ((A.homSource V').comp (X.homTarget W)).zeroTerm
      ((X.homTarget W').comp (A.homSource V)).zeroTerm =
      ((planeSplitting A X).comp (planeModel W V β)).zeroTerm := by
    -- The hypotheses of `zeroTerm_congr`: the frames `k` are orthogonal, the embeddings `i` equal.
    cases β <;> apply zeroTerm_congr <;>
      simp [planeModel, planeSplitting, removePlanes, Splitting.symm, Splitting.comp, hom,
        homSource, homTarget, conjTranspose_J, ← W'.J⁻¹.mul_assoc, ← Matrix.mul_assoc _ (i _),
        conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        fromCols_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki,
        gram_kl, gram_lk, conjTranspose_kronecker,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
    -- `↓`: the Gram relation must fire before its product is reassociated.
    all_goals simp [Matrix.mul_assoc, ↓gram_ik]
  have h_point : ((planeSplitting A X).iAdelic * (planeModel W V β).lAdelic) *ᵥ
      matrixToVec (diagonal fun _ : Unit ↦ a) =
      a • matrixToVec (cond β (X.kAdelic * A.kCoord) (X.lAdelic * A.lCoord)) := by
    cases β <;> simp [planeSplitting_iAdelic_mul_planeModel_lAdelic, matrixToVec_smul,
      kronecker_mulVec_eq_matrixToVec, ← smul_eq_mul_diagonal, vecToMatrix_matrixToVec]
  ext1 f
  cases β <;> simp [lineTerm, homSlice, slice, ← zeroTerm_rho_iAdelic, ← zeroTerm_comp, h_point,
    ← h_zeroTerm]

/-- Poisson's formula along the line: the values of the theta functional `θ` at the line terms,
summed over the rational points `ξ : E`, have the same sum in the model `β` as in `true`. -/
lemma tsum_lineTerm (β : Bool) (f : 𝒮 (W'.hom V')) :
    ∑' ξ : E, θ (W.hom V) (lineTerm A X true (toAdele ξ) f) =
      ∑' ξ : E, θ (W.hom V) (lineTerm A X β (toAdele ξ) f) := by
  -- Both sums are the theta value of the zero term of `f` for `planeSplitting`.
  have h_sum (b : Bool) : ∑' ξ : E, θ (W.hom V) (lineTerm A X b (toAdele ξ) f) =
      θ (hyperbolicSum (Unit × Unit) (W.hom V)) ((planeSplitting A X).zeroTerm f) := by
    let _ : Unique (Unit × Unit) := Unique.mk' (Unit × Unit)
    let e : (Unit × Unit → E) ≃ E := Equiv.funUnique (Unit × Unit) E
    have h_point (ξ : E) : matrixToVec (scalar Unit (toAdele ξ)) = toAdele ∘ e.symm ξ :=
      funext fun _ ↦ by simp [e, matrixToVec]
    simp only [lineTerm_eq_comp_zeroTerm, h_point, ContinuousLinearMap.comp_apply]
    rw [← ((planeModel W V b).hasSum_theta_slice _).tsum_eq, ← e.symm.tsum_eq]
  rw [h_sum, h_sum]

/-- The splitting of `Hom(W', V')` over `Hom(W, V)` behind the model `β`. -/
noncomputable def lineTermSplitting (β : Bool) : (W'.hom V').Splitting (W.hom V) (LineIndex n r) :=
  (planeSplitting A X).comp (planeModel W V β)

variable (W V) in
/-- The block-diagonal change of basis, built from `star W.x` and `adaptedHomBasis Unit V`, in which
the frame of `lineTermSplitting` is adapted (`isAdapted_lineTermSplitting`). -/
noncomputable def lineTermBasis : GL (LineIndex n r) (𝔸 E) :=
  blockGL (blockGL (kroneckerGL 1 (transposeGL (blockGL (star W.x, 1))), adaptedHomBasis Unit V), 1)

/-- Each line term is the mixed term `slice` (translation by `l`, then the zero term) of
`lineTermSplitting`, the composite of `planeSplitting` and the model `β`, at the vector with last
coordinate `a` and all others `0`, transformed by the conjugate transpose of the inverse of the
basis `lineTermBasis` (`matrixToVec` reads a matrix as a vector). -/
lemma lineTerm_eq_slice (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a = (lineTermSplitting A X β).slice
      ((lineTermBasis W V)⁻¹.valᴴ *ᵥ (0 ⊕ᵥ matrixToVec (scalar Unit a))) := by
  -- Both sides are one zero term, taken in stages, after the same translation.
  have h_point (v : Unit × Unit → 𝔸 E) :
      ((lineTermSplitting A X β).lAdelic * (lineTermBasis W V)⁻¹.valᴴ) *ᵥ (0 ⊕ᵥ v) =
        ((planeSplitting A X).iAdelic * (planeModel W V β).lAdelic) *ᵥ v := by
    simp [lineTermSplitting, lineTermBasis, Splitting.comp, lAdelic, iAdelic, ← map_inv,
      ratMap_mul_toAdele, fromCols_map, fromBlocks_conjTranspose, fromCols_mul_fromBlocks,
      Matrix.mul_assoc, -coe_units_inv]
  ext1 f
  simp [lineTerm_eq_comp_zeroTerm, slice, ← h_point, lineTermSplitting, ← zeroTerm_rho_iAdelic,
    ← zeroTerm_comp, -coe_units_inv]

/-- The frame of `lineTermSplitting` in the basis `lineTermBasis` at the group element `1`
(`frameAt`: the columns of `l`, `k` and `i` in adelic coordinates), as a block matrix of Kronecker
products of the frames of `X` and `A`; `stdForm` is the diagonal matrix of the signs. The two models
differ by the exchange of two columns. -/
lemma frameAt_lineTermSplitting (β : Bool) :
    (lineTermSplitting A X β).frameAt 1 (lineTermBasis W V) =
      ((((X.lAdelic ⊗ₖ fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols
            (cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols
          (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E s')ᵀ A.lCoordᵀ).fromCols
              ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols
            (cond β (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols
        (X.iAdelic ⊗ₖ A.iCoordᵀ) := by
  -- Compare the three column blocks: the basis and its dual are block diagonal, so they act on each
  -- frame separately.
  simp only [Splitting.frameAt, inv_one, G.adeleMatrix_one, Matrix.one_mul, fromCols_ext_iff]
  cases β
  -- The second `simp` may open `hom` only after `hom_point_inv_mul_kronecker` has been used.
  all_goals
    simp [lineTermSplitting, lineTermBasis, adaptedHomBasis, kroneckerGL, transposeGL, ← map_inv,
      fromBlocks_conjTranspose, conjTranspose_kronecker, planeSplitting, planeModel, map_J_inv,
      conjTranspose_transpose_eq_transpose_conjTranspose, star, Space.ratMap, removePlanes, kAdelic,
      lAdelic, iAdelic, kCoord, lCoord, iCoord, Space.map_J, Splitting.symm, Splitting.comp,
      hom_point_inv_mul_kronecker, Matrix.mul_assoc, fromCols_mul_fromRows, fromCols_map,
      fromRows_map, fromCols_mul_fromBlocks, conjTranspose_map_toAdele, ← mul_kronecker_mul,
      ← transpose_mul, -coe_units_inv]
    simp [hom, transpose_fromRows, conjTranspose_nonsing_inv, fromBlocks_mul_fromRows,
      Matrix.mul_assoc, ← mul_kronecker_mul, ← transpose_mul]

/-- If the frames of `A` and `X` are orthonormal at the infinite places and integral at the finite
ones, so is the frame of `lineTermSplitting` in the basis `lineTermBasis`. -/
lemma isAdapted_lineTermSplitting [hA : IsBaseAdapted A] [hX : IsBaseAdapted X] (β : Bool) :
    (lineTermSplitting A X β).IsAdapted 1 (lineTermBasis W V) := by
  -- Up to signs `stdForm` on both sides, the frame is a choice of columns, listed by `cols`, of the
  -- Kronecker product of the adapted frame of `X` and the entrywise conjugate of that of `A`. Here
  -- `colMap .inl` lists the columns of the frame `l` and `colMap .inr` those of `k`.
  let colMap (x : Unit → Unit ⊕ Unit) : LineIndex n r → ((Unit ⊕ Unit) ⊕ r) × ((Unit ⊕ Unit) ⊕ n)
    | .inl (.inl (b, .inl i)) => (.inl (x b), .inr i)
    | .inl (.inl (b, .inr a)) => (.inl (x b), .inl (x a))
    | .inl (.inr (j, a)) => (.inr j, .inl (x a))
    | .inr (b, a) => (.inl (cond β (x b).swap (x b)), .inl (cond β (x a) (x a).swap))
  let signs : (LineIndex n r ⊕ LineIndex n r) ⊕ r × n → ℤˣ :=
    (fun p : Unit × (n ⊕ Unit) ↦ (s ⊕ᵥ 1) p.2) ⊕ᵥ 1 ⊕ᵥ 1 ⊕ᵥ
      (1 ⊕ᵥ (fun p : r × Unit ↦ t p.1) ⊕ᵥ 1) ⊕ᵥ fun p : r × n ↦ s p.2
  let cols : (LineIndex n r ⊕ LineIndex n r) ⊕ r × n → ((Unit ⊕ Unit) ⊕ r) × ((Unit ⊕ Unit) ⊕ n) :=
    colMap .inl ⊕ᵥ colMap .inr ⊕ᵥ Prod.map .inr .inr
  have h_cols : Injective cols := by cases β <;> simp [cols, colMap, Injective]
  refine .of_eq_submatrix_mul (.mul (.of_stdForm fun p ↦ s' p.2)
    (hX.isOrthoIntegral.kronecker hA.isOrthoIntegral)) cols (.of_stdForm signs) ?_ h_cols
  rw [frameAt_lineTermSplitting]
  -- The matrix identity, block by block: every entry is a signed product of entries of the frames.
  cases β
  all_goals
    simp [cols, colMap, signs, ← ext_iff, stdForm, iAdelic, kCoord, lCoord, iCoord,
      Matrix.mul_assoc, conjTranspose_fromCols_eq_fromRows_conjTranspose]
    ac_nf
    grind

end TwoLineTerms

end New.Exchange

end

end GrhPort8

-- Lib.Weil.MixedModel.FockSections
section GrhPort9

/-!
# Mixed Schrödinger–Fock models and rapid sections with prescribed values

A mixed model reads a vector `Φ` of a large Fock space `New.Fock.fockSpace` as a function
`x ↦ h.slice x Φ` on `ℂ ^ p` with values in a smaller Fock space. An adapted splitting of a
hermitian space induces one at the infinite places (`New.Space.Splitting.IsAdapted.mixedModel`). A
vector is a Schwartz vector (`New.Exchange.IsSchwartzVector`) if all its moments `fockMoment N
v = ∫⁻ y, (1 + ‖y‖) ^ N * ‖v y‖ ∂normalizedVolume` are finite; `New.Fock.realWeil` is the Weil
representation.

The file shows that the values of a mixed model decay rapidly. It also constructs Schwartz vectors
with prescribed smooth compactly supported values, using Fourier inversion in `x` and non-stationary
phase.

## Main definitions and results

* `New.Fock.MixedModel`: the structure, described by the action of the Heisenberg operators
  `New.Fock.realHeisenbergOp` and by the value of the vacuum.
* `New.Fock.MixedModel.exists_fockMoment_slice_le`: the values decay rapidly in `x`, in the moments
  `New.Fock.fockMoment`.
* `New.Fock.MixedModel.exists_isSchwartzVector_slice_eq`: if `τ` is smooth of compact support, `u`
  is a smooth unitary family and `ξ` is a Schwartz vector, then `x ↦ τ x • realWeil (u x) ξ` is
  `x ↦ h.slice x Φ` for a Schwartz vector `Φ`.

Notions from other files:
* `New.Fock.fockSpace`: the Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y)
  dy, e the Gaussian exp(−|x|²/2), under the L¹ norm for the measure `New.Fock.normalizedVolume` on
  ℂ^ι.
* `New.Fock.vacVector`: the Gaussian exp(−|x|²/2) regarded as an element of the Fock space.
* `New.Fock.realHeisenberg`: for signs ε, the Heisenberg datum on ℂ^ι given by the continuous
  unit-modulus bicharacter β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx), where ε stands for
  `signMatrix ε`, the diagonal matrix of the signs.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New.Fock

/-! ## Mixed Schrödinger–Fock models and rapid decay of their values -/

section MixedFockModel

open Matrix ENNReal Exchange

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (ε' : ι' → ℤˣ)
  (ε : ι → ℤˣ) (p : Type*) [Fintype p] [DecidableEq p]

/-- A mixed (Schrödinger–Fock) model for a decomposition `ℂ^ι' = L ℂ^p + I ℂ^ι + K ℂ^p`: a vector
`v` of the large Fock space is read as the function `a ↦ slice a v` on `ℂ^p` with values in the
small one. The Heisenberg operator of `L a' + I w + K b` translates `a` by `a'`, acts by `w`
on the value and multiplies by `exp (i Im b* (2 a + a'))`. The vacuum is `exp (-|a|²)` times
the small vacuum. -/
structure MixedModel where
  /-- The matrix of the directions that translate the argument in `ℂ^p`. -/
  L : Matrix ι' p ℂ
  /-- The matrix of the directions that multiply by a character of `ℂ^p`. -/
  K : Matrix ι' p ℂ
  /-- The matrix of the directions that act on the values, in the small Fock space. -/
  I : Matrix ι' ι ℂ
  /-- The value at `a ∈ ℂ^p`: a bounded map from the large Fock space to the small one. -/
  slice : (p → ℂ) → fockSpace ε' →L[ℂ] fockSpace ε
  /-- Every vector `y` is `L a + I w + K b` with `a`, `w`, `b` given by matrices applied to `y`, so
  that their norms are bounded by a multiple of that of `y`. -/
  exists_decomp :
    ∃ (A : Matrix p ι' ℂ) (W : Matrix ι ι' ℂ) (B : Matrix p ι' ℂ),
      ∀ y : ι' → ℂ, L *ᵥ A *ᵥ y + I *ᵥ W *ᵥ y + K *ᵥ B *ᵥ y = y
  /-- The Heisenberg operator of `L a' + I w + K b` translates the argument by `a'`, applies the
  operator of `w` to the value and multiplies by the phase `β (2 a + a') b`. -/
  slice_realHeisenbergOp (a a' : p → ℂ) (w : ι → ℂ) (b : p → ℂ) (v : fockSpace ε') :
      slice a (realHeisenbergOp (L *ᵥ a' + I *ᵥ w + K *ᵥ b) v) =
        (realHeisenberg 1).β (2 • a + a') b • realHeisenbergOp w (slice (a + a') v)
  /-- The vacuum is the Gaussian `exp (-|a|²)` times the vacuum of the small space. -/
  slice_vac (a : p → ℂ) : slice a vacVector = Complex.exp (-(star a ⬝ᵥ a)) • vacVector

variable {ε' ε p} (h : MixedModel ε' ε p)

/-- Rapid decay in a mixed model: for all `N`, `M` there is a finite `C` with
`(1 + ‖a‖) ^ M * fockMoment N (slice a v) ≤ C * fockMoment (N + M) v` for all `a` and `v`. -/
lemma MixedModel.exists_fockMoment_slice_le (N M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : p → ℂ) (v : fockSpace ε'),
      (1 + ‖a‖ₑ) ^ M * fockMoment N (h.slice a v) ≤ C * fockMoment (N + M) v := by
  -- Expand `v` into translates `realHeisenbergOp y vacVector` and split
  -- `y = L A y + I W y + K B y`. Up to a phase, `h.slice a (realHeisenbergOp y vacVector)` is
  -- `exp (-|a + A y|²)` times the translate of the small vacuum by `W y`. The Gaussian turns the
  -- weight `(1 + ‖a‖) ^ M` into a multiple of `(1 + ‖A y‖) ^ M`.
  obtain ⟨A, W, B, h_span⟩ := h.exists_decomp
  obtain ⟨cA, hcA, hA⟩ : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ y : ι' → ℂ, 1 + ‖A *ᵥ y‖ₑ ≤ c * (1 + ‖y‖ₑ) :=
    ⟨_, by simp, one_add_enorm_mulVec_le A⟩
  obtain ⟨cW, hcW, hW⟩ : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ y : ι' → ℂ, 1 + ‖W *ᵥ y‖ₑ ≤ c * (1 + ‖y‖ₑ) :=
    ⟨_, by simp, one_add_enorm_mulVec_le W⟩
  have h_gauss (a b : p → ℂ) :
      (1 + ‖a‖ₑ) ^ M * ‖(-(star (a + b) ⬝ᵥ (a + b))).exp‖ₑ ≤
        .ofReal (.exp (M ^ 2)) * (1 + ‖b‖ₑ) ^ M := by
    have h_tri : 1 + ‖a‖ ≤ (‖a + b‖ + 1) * (1 + ‖b‖) := by
      nlinarith [norm_le_add_norm_add a b, norm_nonneg (a + b), norm_nonneg b]
    -- `exp (-|x|²) ≤ exp (-|x|² / 2) = realVac x`, and `pow_mul_realVac_le` turns `h_tri` into
    -- `(1 + ‖a‖) ^ M * ‖realVac (a + b)‖ ≤ exp (M ^ 2) * (1 + ‖b‖) ^ M`.
    have h_half : ‖(-(star (a + b) ⬝ᵥ (a + b))).exp‖ ≤ ‖realVac (a + b)‖ := by
      -- (`↓` applies the norm identity before the default simp lemmas)
      simp [realVac, Complex.norm_exp, ↓star_dotProduct_self_eq_norm_sq, neg_div, sq,
        mul_self_nonneg]
    grw [← ofReal_norm (Complex.exp _), h_half]
    simpa (disch := bound) [ENNReal.ofReal_add] using
      ofReal_le_ofReal (pow_mul_realVac_le M h_tri (by positivity) (by positivity))
  set C : ℝ≥0∞ :=
    .ofReal (.exp (M ^ 2)) * cA ^ M * (cW ^ N * fockMoment N (vacVector : fockSpace ε))
  have h_transl (a : p → ℂ) (y : ι' → ℂ) :
      (1 + ‖a‖ₑ) ^ M * fockMoment N (h.slice a (realHeisenbergOp y vacVector)) ≤
        C * (1 + ‖y‖ₑ) ^ (N + M) := by
    calc
      _ = (1 + ‖a‖ₑ) ^ M * ‖(-(star (a + A *ᵥ y) ⬝ᵥ (a + A *ᵥ y))).exp‖ₑ *
          fockMoment N (realHeisenbergOp (W *ᵥ y) (vacVector : fockSpace ε)) := by
        conv_lhs => rw [← h_span y, slice_realHeisenbergOp, slice_vac, map_smul]
        simp [fockMoment_smul, mul_assoc, ← ofReal_norm, Heisenberg.norm_eq_one]
      _ ≤ .ofReal (.exp (M ^ 2)) * (cA * (1 + ‖y‖ₑ)) ^ M *
          ((cW * (1 + ‖y‖ₑ)) ^ N * fockMoment N (vacVector : fockSpace ε)) := by
        grw [h_gauss, fockMoment_realHeisenbergOp_le, hA, hW]
      _ = _ := by simp only [C, mul_pow, pow_add, mul_assoc, mul_comm, mul_left_comm]
  refine ⟨C, ?_, fun a v ↦ ?_⟩
  · simp [C, isSchwartzVector_vacVector N, mul_eq_top, hcA, hcW]
  · -- Integrate `h_transl` against `v`, with the finite non-zero weight moved to the right.
    obtain ⟨h_ne_zero, h_ne_top⟩ : (1 + ‖a‖ₑ) ^ M ≠ 0 ∧ (1 + ‖a‖ₑ) ^ M ≠ ⊤ := by simp
    rw [mul_le_iff_le_inv h_ne_zero h_ne_top, ← mul_assoc, isVacuum_realVac.map_eq_integral]
    refine (fockMoment_integral_le N).trans (lintegral_fockMoment_smul_le fun y ↦ ?_)
    grw [mul_assoc, ← mul_le_iff_le_inv h_ne_zero h_ne_top, h_transl]

/-- In a mixed model, each value of a Schwartz vector (one with all moments finite) is a Schwartz
vector. -/
lemma MixedModel.isSchwartzVector_slice (a : p → ℂ) {v : fockSpace ε'} (hv : IsSchwartzVector v) :
    IsSchwartzVector (h.slice a v) := fun N ↦ by
  obtain ⟨C, hC, h_le⟩ := h.exists_fockMoment_slice_le N 0
  have h_bound : fockMoment N (h.slice a v) ≤ C * fockMoment N v := by simpa using h_le a v
  exact ne_top_of_le_ne_top (mul_ne_top hC (hv N)) h_bound

end MixedFockModel

/-! ## Rapid sections with prescribed values -/

section RapidSections

open MeasureTheory Function ContinuousLinearMap Real Complex Heisenberg IsVacuum Matrix Finset
  Exchange Norms.Elementwise ContDiff Continuous ENNReal

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {p : Type} [Fintype p] [DecidableEq p] (h : MixedModel ε' ε p)

/-- The coherent state at `a`, the translate of the vacuum by `a`, takes at `w` the value of the
bicharacter at `(a, w)` times the vacuum at `w - a`, both exponentials. -/
private lemma realHeisenbergOp_vacVector_apply {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {ε' : ι' → ℤˣ} (a w : ι' → ℂ) :
    (realHeisenbergOp a vacVector : fockSpace ε') w =
      cexp ((star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2) *
        cexp (-(star (w - a) ⬝ᵥ (w - a)) / 2) := by
  rw [heisenbergOp_apply]
  rfl

omit [DecidableEq ι] [DecidableEq p] in
/-- Let `A x` be a smooth family of real-linear maps from `ℂ ^ ι` to `ℂ ^ ι'`. The value at `w` of
the coherent state at `A x y` (the translate `realHeisenbergOp (A x y) vacVector` of the vacuum) is
`exp q`, with `q` smooth in `((y, w), x)` and homogeneous of degree two in `(y, w)`. -/
lemma exists_smooth_exponent_coherent {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) :
    ∃ q : ((ι → ℂ) × (ι' → ℂ)) × EuclideanSpace ℂ p → ℂ,
      (∀ (y : ι → ℂ) (w : ι' → ℂ) (x : EuclideanSpace ℂ p),
        cexp (q ((y, w), x)) = (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) ∧
      ContDiff ℝ ∞ q ∧
      ∀ r > (0 : ℝ), ∀ (t : (ι → ℂ) × (ι' → ℂ)) (x : EuclideanSpace ℂ p),
        q (r⁻¹ • t, x) / (r : ℂ)⁻¹ ^ 2 = q (t, x) := by
  -- `e a w` is the exponent of the bicharacter `β a w` plus that of the Gaussian at `w - a`.
  let e (a w : ι' → ℂ) : ℂ := (star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2 +
    -(star (w - a) ⬝ᵥ (w - a)) / 2
  refine ⟨fun ((y, w), x) ↦ e (A x y) w, fun y w x ↦ ?_, ?_, ?_⟩
  · show cexp (e (A x y) w) = realHeisenbergOp (A x y) vacVector w
    rw [realHeisenbergOp_vacVector_apply, ← Complex.exp_add]
  · simp only [e, dotProduct, Pi.star_apply, RCLike.star_def, mulVec, Pi.sub_apply, star_sub]
    fun_prop
  · intro r hr t x
    have hr_ne : (r : ℂ) ≠ 0 := mod_cast hr.ne'
    simp [e, mulVec_smul, star_trivial, field]

omit [DecidableEq ι] [DecidableEq p] in
/-- For `d` smooth of compact support and `A x` a smooth family of real-linear maps, the Fourier
transform in `x` of `d x` times the value at `w` of the coherent state
`realHeisenbergOp (A x y) vacVector` decays rapidly in `b` and `w`, with polynomial growth in `y`:
for all `M`, `n` its product with `(1 + ‖b‖) ^ M * (1 + ‖w‖) ^ n` is at most
`C * (1 + ‖y‖) ^ (2 * M + n)`. -/
lemma exists_norm_fourier_coherent_le {d : EuclideanSpace ℂ p → ℂ} (d_smooth : ContDiff ℝ ∞ d)
    (d_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) (M n : ℕ) :
    ∃ C : ℝ, ∀ (y : ι → ℂ) (w : ι' → ℂ) (b : EuclideanSpace ℂ p),
      (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ n *
          ‖FourierTransform.fourier
            (fun x : EuclideanSpace ℂ p ↦
              d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w)
            b‖ ≤
        C * (1 + ‖y‖) ^ (2 * M + n) := by
  obtain ⟨B, B_pos, hB⟩ := (d_supp.image hA.continuous).isBounded.exists_pos_norm_le
  -- The coherent state at `A x y` takes the value `exp (q ((y, w), x))` at `w`.
  obtain ⟨q, exp_q, q_smooth, q_homog⟩ := exists_smooth_exponent_coherent (ε' := ε') hA
  -- Non-stationary phase, for the functions `d x * exp (q (s, x) / a)`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (b : EuclideanSpace ℂ p) (s : (ι → ℂ) × (ι' → ℂ)) (a : ℂ) (D : ℝ),
      ‖s‖ ≤ 1 → ‖a‖ ≤ 1 → a ≠ 0 → (∀ x ∈ tsupport d, ‖cexp (q (s, x) / a)‖ ≤ D) →
        (‖a‖ * (1 + ‖b‖)) ^ M *
          ‖FourierTransform.fourier (fun x ↦ d x * cexp (q (s, x) / a)) b‖ ≤ C * D :=
    exists_pow_mul_norm_fourier_le (c := fun sx ↦ d sx.2) (q := q) d_supp M
      (d_smooth.comp contDiff_snd) q_smooth fun _ _ ↦ image_eq_zero_of_notMem_tsupport
  set m : ℕ := 2 * M + n
  refine ⟨C * (rexp (m ^ 2) * (1 + B) ^ m), fun y w b ↦ ?_⟩
  simp only [← exp_q]
  set f : ℂ := FourierTransform.fourier (fun x ↦ d x * cexp (q ((y, w), x))) b
  let D : ℝ := rexp (m ^ 2) * (1 + B) ^ m * (1 + ‖y‖) ^ m
  set ρ : ℝ := 1 + ‖y‖ + ‖w‖ with hρ
  have ρ_pos : 0 < ρ := by positivity
  -- The Gaussian centred at `A x y` is at most `D / ρ ^ m` at `w`, as `‖A x‖ ≤ B`.
  have h_gauss (x : EuclideanSpace ℂ p) (hx : x ∈ tsupport d) :
      ‖cexp (q ((y, w), x))‖ ≤ D / ρ ^ m := by
    have h_rho_le : ρ ≤ (‖w - A x y‖ + 1) * ((1 + B) * (1 + ‖y‖)) := by
      unfold ρ
      grw [norm_le_norm_sub_add w (A x y), le_opNorm, hB _ ⟨x, hx, rfl⟩]
      nlinarith [norm_nonneg y, norm_nonneg (w - A x y), mul_nonneg B_pos.le (norm_nonneg y)]
    simpa [D, exp_q, le_div_iff₀, mul_comm _ (ρ ^ m), mul_assoc, ← mul_pow, ρ_pos,
      norm_eq_one] using
      pow_mul_realVac_le m h_rho_le ρ_pos.le (by positivity)
  -- Non-stationary phase at the rescaled point `ρ⁻¹ • (y, w)`, with parameter `a = ρ⁻¹ ^ 2`.
  have h_decay : (ρ⁻¹ ^ 2 * (1 + ‖b‖)) ^ M * ‖f‖ ≤ C * (D / ρ ^ m) := by
    -- `‖y‖, ‖w‖ ≤ ρ` and `1 ≤ ρ`, so the rescaled point and the parameter lie in the unit ball.
    have h_one_le : 1 ≤ ρ := by linarith [norm_nonneg y, norm_nonneg w, hρ]
    have h_point : ‖ρ⁻¹ • (y, w)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_of_nonneg ρ_pos.le, inv_mul_le_one₀ ρ_pos, Prod.norm_mk]
      exact max_le (by linarith [norm_nonneg w, hρ]) (by linarith [norm_nonneg y, hρ])
    have h_param : ‖(ρ : ℂ)⁻¹ ^ 2‖ ≤ 1 := by
      simpa [abs_of_pos ρ_pos] using inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) h_one_le)
    -- (`↓` applies the homogeneity of `q` before the default simp lemmas)
    simpa [f, ↓q_homog _ ρ_pos] using
      hC b (ρ⁻¹ • (y, w)) ((ρ : ℂ)⁻¹ ^ 2) (D / ρ ^ m) h_point h_param (by simp [ρ_pos.ne'])
        (by simpa only [q_homog _ ρ_pos] using h_gauss)
  -- The choice `m = 2 * M + n` makes the powers of `ρ` match.
  calc
    _ ≤ (1 + ‖b‖) ^ M * ρ ^ n * ‖f‖ := by
      gcongr
      simp [ρ]
    _ = (ρ⁻¹ ^ 2 * (1 + ‖b‖)) ^ M * ‖f‖ * ρ ^ m := by simp [m, field, pow_add, pow_mul, mul_pow]
    _ ≤ C * (D / ρ ^ m) * ρ ^ m := by gcongr
    _ = _ := by simp [D, field]

omit [DecidableEq p] in
/-- Finite moments of the superposition that `MixedModel.exists_isSchwartzVector_slice_eq`
integrates. Let `d` be smooth with compact support on `ℂ ^ p`, let `A x` be a smooth family of
real-linear maps from `ℂ ^ ι` to `ℂ ^ ι'`, let `ξ` be a Schwartz vector of the small Fock space and
`k` a continuous linear map. Put `G y x = d x • ξ y • realHeisenbergOp (A x y) vacVector` and let
`Ĝ y` be the Fourier transform of `G y` in `x`. Then for every `N` the integral over `(y, b)` of the
moment `fockMoment N (realHeisenbergOp (k b) (Ĝ y b))` is finite. -/
lemma lintegral_fockMoment_realHeisenbergOp_fourier_ne_top {d : EuclideanSpace ℂ p → ℂ}
    (d_smooth : ContDiff ℝ ∞ d) (d_supp : HasCompactSupport d)
    {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ} (A_smooth : ContDiff ℝ ∞ A)
    {ξ : fockSpace ε} (hξ : IsSchwartzVector ξ) (k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ))
    (N : ℕ) :
    ∫⁻ z : (ι → ℂ) × EuclideanSpace ℂ p,
        fockMoment N (realHeisenbergOp (k z.2) (FourierTransform.fourier
          (fun x : EuclideanSpace ℂ p ↦
            d x • ξ z.1 • (realHeisenbergOp (A x z.1) vacVector : fockSpace ε')) z.2))
        ∂(normalizedVolume ι).prod volume ≠ ⊤ := by
  let G (y : ι → ℂ) (x : EuclideanSpace ℂ p) : fockSpace ε' :=
    d x • ξ y • realHeisenbergOp (A x y) vacVector
  have G_int (y : ι → ℂ) : Integrable (G y) :=
    integrable_of_hasCompactSupport (by fun_prop) d_supp.smul_right
  let Ĝ (y : ι → ℂ) : EuclideanSpace ℂ p → fockSpace ε' := FourierTransform.fourier (G y)
  -- The weights `(1 + ‖w‖) ^ (-r)` and `(1 + ‖b‖) ^ (-r')` are integrable.
  obtain ⟨r, int_w⟩ : (normalizedVolume ι').HasTemperateGrowth := inferInstance
  obtain ⟨r', int_b⟩ : (volume : Measure (EuclideanSpace ℂ p)).HasTemperateGrowth := inferInstance
  let M : ℕ := r' + ⌈‖k‖⌉₊ * N
  let m : ℕ := 2 * M + (r + N)
  -- Non-stationary phase bounds the Fourier transform of the values of the coherent states.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (y : ι → ℂ) (w : ι' → ℂ) (b : EuclideanSpace ℂ p),
      (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ (r + N) * ‖FourierTransform.fourier (fun x : EuclideanSpace ℂ p ↦
        d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) b‖ ≤
        C * (1 + ‖y‖) ^ (2 * M + (r + N)) :=
    exists_norm_fourier_coherent_le d_smooth d_supp A_smooth M (r + N)
  -- A pointwise bound for the integrand of `(1 + ‖k b‖) ^ N * fockMoment N (Ĝ y b)`, which bounds
  -- the `N`-th moment of `realHeisenbergOp (k b) (Ĝ y b)`.
  have h_point (y : ι → ℂ) (b : EuclideanSpace ℂ p) (w : ι' → ℂ) :
      (1 + ‖k b‖) ^ N * (1 + ‖w‖) ^ N * ‖Ĝ y b w‖ ≤
      |C| * (1 + ‖y‖) ^ m * ‖ξ y‖ * ((1 + ‖b‖) ^ r')⁻¹ * ((1 + ‖w‖) ^ r)⁻¹ := by
    let f : ℂ := FourierTransform.fourier
      (fun x ↦ d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) b
    have hf : Ĝ y b w = ξ y * f := by
      -- the value at `w` is a continuous linear functional, so it passes under the integral
      change valueAt w (FourierTransform.fourier (G y) b) = ξ y * f
      rw [fourier_eq, ← integral_comp_comm _ (by simp [G_int])]
      simp [f, G, fourier_eq, ← integral_const_mul, Circle.smul_def, mul_left_comm]
    -- `M` is chosen so that the powers of `1 + ‖b‖` match.
    calc
      _ ≤ ((1 + ‖b‖) ^ ⌈‖k‖⌉₊) ^ N * (1 + ‖w‖) ^ N * (‖ξ y‖ * ‖f‖) := by
        grw [hf, norm_mul, k.le_opNorm, Nat.le_ceil ‖k‖,
          one_add_le_pow_of_two_add_nonneg (by bound)]
      _ = (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ (r + N) * ‖f‖ * ‖ξ y‖ * ((1 + ‖b‖) ^ r')⁻¹ *
          ((1 + ‖w‖) ^ r)⁻¹ := by
        simp [M, field, pow_add, pow_mul]
      _ ≤ _ := by grw [hC y w b, le_abs_self C]
  -- The right side of `h_point` (with `C`) is integrable in `((y, b), w)`, since `ξ` is a Schwartz
  -- vector and the weights are integrable; it dominates the integrand.
  have int_y : Integrable (fun y : ι → ℂ ↦ ((1 + ‖y‖ₑ) ^ m * ‖ξ y‖ₑ).toReal) (normalizedVolume ι) :=
    integrable_toReal_of_lintegral_ne_top (by fun_prop) (hξ m)
  have h_dom : Integrable (fun z : ((ι → ℂ) × EuclideanSpace ℂ p) × (ι' → ℂ) ↦
      C * ((1 + ‖z.1.1‖ₑ) ^ m * ‖ξ z.1.1‖ₑ).toReal * (1 + ‖z.1.2‖) ^ (-(r' : ℝ)) *
        (1 + ‖z.2‖) ^ (-(r : ℝ))) (((normalizedVolume ι).prod volume).prod (normalizedVolume ι')) :=
    ((int_y.const_mul C).mul_prod int_b).mul_prod int_w
  refine (h_dom.hasFiniteIntegral.trans_le' ?_).ne
  -- `fockMoment N (realHeisenbergOp y v) ≤ (1 + ‖y‖) ^ N * fockMoment N v`, then compare the
  -- integrands.
  grw [lintegral_prod _ h_dom.aestronglyMeasurable.enorm, fockMoment_realHeisenbergOp_le,
    (fockMoment_eq ..).le, lintegral_const_mul_le]
  gcongr with ⟨y, b⟩ w
  -- (`↓` moves the comparison to real numbers, where `h_point` lives, before the other lemmas)
  simpa (disch := finiteness) [↓← toReal_le_toReal, toReal_add, abs_of_pos, ← mul_assoc] using
    h_point y b w

/-- At `(x + x, -π i b)`, the bicharacter of the positive signature is the Fourier character: both
are `exp (π i ∑ₖ (xₖ b̄ₖ + x̄ₖ bₖ))`. -/
private lemma realHeisenberg_β_eq_fourierChar (x : p → ℂ) (b : EuclideanSpace ℂ p) :
    ((realHeisenberg 1).β (x + x) ((-↑π * Complex.I) • b.ofLp) : ℂ) =
      (fourierChar (inner ℝ b (.toLp 2 x)) : ℂ) := by
  simp [realHeisenberg, PiLp.inner_apply, -neg_mul, dotProduct, mul_sum,
    ← sum_sub_distrib, -mul_re, re_eq_add_conj]
  simp only [Finset.sum_div]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)

/-- Let `τ` be smooth with compact support on `ℂ ^ p`, let `u x` be elements of the unitary group
`USign ε` of the signature `ε` whose matrices depend smoothly on `x`, and let `ξ` be a Schwartz
vector of the small Fock space. Then some Schwartz vector `Φ` of the large Fock space has the value
`τ x • realWeil (u x) ξ` at every `x` in the mixed model `h`. -/
lemma MixedModel.exists_isSchwartzVector_slice_eq {τ : (p → ℂ) → ℂ} (hτ : ContDiff ℝ ∞ τ)
    (hτ_supp : HasCompactSupport τ) {u : (p → ℂ) → USign ε}
    (hu : ContDiff ℝ ∞ fun x : p → ℂ ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ)) {ξ : fockSpace ε}
    (hξ : IsSchwartzVector ξ) :
    ∃ Φ : fockSpace ε', IsSchwartzVector Φ ∧ ∀ x : p → ℂ, h.slice x Φ = τ x • realWeil (u x) ξ := by
  -- `realWeil (u x) ξ` is a superposition, with density `ξ y`, of the coherent states
  -- `realHeisenbergOp (u x y) vacVector`. The slice at `x` of `G y x` is the `y`-part of
  -- `τ x • realWeil (u x) ξ`; take `Φ = ∬ realHeisenbergOp (k b) (Ĝ y b) db dy`, with `Ĝ y` the
  -- Fourier transform of `G y`. Fourier inversion gives the slices of `Φ`; non-stationary phase
  -- bounds its moments.
  set S : (p → ℂ) → Matrix ι ι ℂ := fun x ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ)
  -- `k b = K (-π i b)`: its Heisenberg operator multiplies slices by the Fourier character of `b`.
  let k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ) :=
    ((-π * Complex.I) • h.K.toLpLin 2 ⊤).toContinuousLinearMap
  -- `d x` is `τ x` times the multiplier of `realWeil (u x)`, over the Gaussian of `slice_vac`.
  let d (x : EuclideanSpace ℂ p) : ℂ :=
    τ x * (star (principalMinor (S x) (ε · = -1)) * cexp (star x ⬝ᵥ x))
  have d_supp : HasCompactSupport d := (hτ_supp.comp_homeomorph (PiLp.homeomorph ..)).mul_right
  have d_smooth : ContDiff ℝ ∞ d := by
    simp [d, principalMinor, dotProduct, det_apply, toSquareBlockProp]
    fun_prop
  -- `A x y = I (S x y)`.
  let A (x : EuclideanSpace ℂ p) : (ι → ℂ) →L[ℝ] ι' → ℂ :=
    (mulVecBilin ℝ ℝ).toContinuousBilinearMap (h.I * S x.ofLp)
  have A_smooth : ContDiff ℝ ∞ A := by fun_prop
  let G (y : ι → ℂ) (x : EuclideanSpace ℂ p) : fockSpace ε' :=
    d x • ξ y • realHeisenbergOp (A x y) vacVector
  have G_int (y : ι → ℂ) : Integrable (G y) :=
    integrable_of_hasCompactSupport (by fun_prop) d_supp.smul_right
  let Ĝ (y : ι → ℂ) : EuclideanSpace ℂ p → fockSpace ε' := FourierTransform.fourier (G y)
  have Ĝ_meas : StronglyMeasurable (uncurry Ĝ) := by
    simp only [uncurry_def, Ĝ, fourier_eq]
    exact .integral_prod_right (Continuous.stronglyMeasurable (by fun_prop))
  let F (z : (ι → ℂ) × EuclideanSpace ℂ p) : fockSpace ε' := realHeisenbergOp (k z.2) (Ĝ z.1 z.2)
  have h_mom (N : ℕ) : ∫⁻ z, fockMoment N (F z) ∂(normalizedVolume ι).prod volume ≠ ⊤ :=
    lintegral_fockMoment_realHeisenbergOp_fourier_ne_top d_smooth d_supp A_smooth hξ k N
  -- Finite integrated moments make `F` integrable, with integral a Schwartz vector.
  obtain ⟨F_int, F_rap⟩ := isSchwartzVector_integral (F := F) (by fun_prop) h_mom
  refine ⟨∫ z, F z ∂(normalizedVolume ι).prod volume, F_rap, fun x ↦ ?_⟩
  -- `realHeisenbergOp (k b)` multiplies the slice at `x` by the character of Fourier inversion.
  have h_inv (y : ι → ℂ) (hy : Integrable fun b ↦ F (y, b)) :
      ∫ b, h.slice x (F (y, b)) = h.slice x (G y (.toLp 2 x)) := by
    have Ĝ_int : Integrable (Ĝ y) :=
      hy.mono (by fun_prop) (.of_forall fun b ↦ by simp [F, Rep.norm_map])
    let χ (b : EuclideanSpace ℂ p) : Circle := fourierChar (inner ℝ b (.toLp 2 x))
    have h_slice_heisOp_K (c : p → ℂ) (v : fockSpace ε') :
        h.slice x (realHeisenbergOp (h.K *ᵥ c) v) =
          (realHeisenberg 1).β (x + x) c • h.slice x v := by
      simpa [two_mul] using h.slice_realHeisenbergOp x 0 0 c v
    calc
      _ = ∫ b, h.slice x (χ b • Ĝ y b) := by
        congr 1 with b : 1
        -- `k b = K (-π i b)`, and the bicharacter at `(x + x, -π i b)` is the Fourier character
        -- `χ b`: both are `exp (π i ∑ₖ (xₖ b̄ₖ + x̄ₖ bₖ))`.
        have h_kb : (k b).ofLp = h.K *ᵥ ((-↑π * Complex.I) • b.ofLp) := by
          simp [k, ← mulVec_smul, mulVec_neg]
        simp only [F, χ, h_kb, h_slice_heisOp_K, Circle.smul_def, map_smul,
          realHeisenberg_β_eq_fourierChar]
      _ = h.slice x (∫ b, χ b • Ĝ y b) := (h.slice x).integral_comp_comm
        (Ĝ_int.mono (by fun_prop) (.of_forall fun b ↦ by simp))
      _ = _ := by rw [← fourierInv_eq, fourierInv_fourier_eq (by fun_prop) (G_int y) Ĝ_int]
  rw [← integral_comp_comm _ F_int, integral_prod _ (by fun_prop),
    integral_congr_ae (F_int.prod_right_ae.mono h_inv)]
  have h_slice_heisOp_I (w : ι → ℂ) (v : fockSpace ε') :
      h.slice x (realHeisenbergOp (h.I *ᵥ w) v) = realHeisenbergOp w (h.slice x v) := by
    simpa using h.slice_realHeisenbergOp x 0 w 0 v
  -- `realWeil (u x) ξ` is by definition `∫ ξ y • realHeisenbergOp (S x y) vacVector` times the
  -- conjugate principal minor of `S x`; the factor `exp |x|²` of `d` cancels the Gaussian of
  -- `slice_vac`.
  simp [G, d, A, ← integral_smul, weilRep, Rep.integrated_apply, h_slice_heisOp_I, h.slice_vac,
    smul_smul, ← mulVec_mulVec, mul_assoc, Complex.exp_neg, mul_left_comm]
  rfl

end RapidSections

end New.Fock

end GrhPort9

-- Lib.Weil.TameGaussSum
section GrhPort10

/-!
# Tame local characters, integral frames and the local Gauss sum

`F` is a ring satisfying `New.SemilocalField`, modelled on a finite product of non-archimedean local
fields. Its integers are `O`, of volume one, and `ϖ` is a uniformiser. `New.invOnUnits χ` is `χ⁻¹`
on the units of `O` and zero elsewhere. `New.TameLocalChar χ` says that on `O`, `New.invOnUnits χ`
is a primitive character `η` of a finite ring `R` composed with a surjection `π` from `O` onto `R`
with kernel `ϖ O`. The file proves basic facts on such characters, introduces integral frames, and
shows that the Fourier transform of `New.invOnUnits χ` over `O` is γ·χ(ϖ t) when ϖ t is an integral
unit and zero otherwise, for some constant γ with ‖γ‖² = 1 / card R.

The quadratic Gauss sum that gives the product rule of the Weil representation at the finite places
is a different one; it is in `Lib.Weil.Construction.FiniteCocycle`.

## Main definitions and results

* `New.Exchange.IntegralFrame`: an integral basis in three blocks of columns `K, I, L` with its dual
  basis; `New.Exchange.IntegralFrame.blockRelations` lists the relations between the blocks.
* `New.Exchange.exists_local_gauss_sum`: the Fourier transform of the inverse of a tamely ramified
  character χ, cut off to the units, equal to γ·χ(ϖ t) when ϖ t is an integral unit and zero
  otherwise, for some γ with ‖γ‖² = 1 / card R.
* `New.Exchange.IntegralFrame.stdDatum`: the function x ↦ G(x (K I)) on integral matrices x, zero
  elsewhere.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.IsIntegralUnit` x: x lies in O and has an inverse in O. `New.IsIntMatrix` O M: every entry of
  the matrix M lies in O.

## Relation to the literature

Known result: Gauss sums of a character of the determinant over matrix rings. Only one-dimensional
ramified characters are treated, and the exact value is not computed. For matrices over a finite
ring, the eigen-relation, the vanishing at singular index and the modulus are proved in another file
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`, used here). This file proves the scalar case
over the integers of a product of local fields, with the modulus. Source: T. Kondo, On Gaussian sums
attached to the general linear groups over finite fields, J. Math. Soc. Japan 15 (1963) 244–255; for
the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K. Conrad, Gauss and
Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's thesis §2.5.

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

/-! ## First facts on tame local characters -/

namespace New.TameLocalChar

open SemilocalField

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

/-- For a tame character χ and s in O, the function `invOnUnits χ` (χ⁻¹ on the units of O, zero
elsewhere) is unchanged by adding ϖ s: it is invariant under translation by ϖ O. -/
lemma invOnUnits_uniformizer_mul_add {s : F} (hs : s ∈ O) (x : F) :
    invOnUnits χ ((ϖ : Fˣ) * s + x) = invOnUnits χ x := by
  have h_mem : ((ϖ : Fˣ) : F) * s ∈ O := mul_mem ϖ_mem hs
  by_cases hx : x ∈ O
  · -- On `O` the function factors through the reduction `h.reduction`, which kills `ϖ * s`.
    have h_zero : h.reduction ⟨(ϖ : Fˣ) * s, h_mem⟩ = 0 :=
      (h.reduction_surjective_and_eq_zero_iff.right _).mpr (by simpa using hs)
    have h_factor : ∀ z : O, invOnUnits χ (z : F) = h.resChar (h.reduction z) :=
      h.isPrimitive_resChar_and_invOnUnits_eq.right
    calc
      _ = h.resChar (h.reduction (⟨(ϖ : Fˣ) * s, h_mem⟩ + ⟨x, hx⟩)) :=
        h_factor (⟨(ϖ : Fˣ) * s, h_mem⟩ + ⟨x, hx⟩)
      _ = invOnUnits χ x := by rw [map_add, h_zero, zero_add, ← h_factor]
  · -- Off `O` both sides vanish, since `ϖ * s + x` is not in `O` either.
    simp [invOnUnits, IsIntegralUnit, add_mem_cancel_left h_mem, hx]

/-- A tame character χ has absolute value 1 at every unit t of O. -/
lemma norm_eq_one {t : F} (ht : IsIntegralUnit t) : ‖χ t‖ = 1 := by
  -- `(χ t)⁻¹` is the value of `h.resChar` at a unit of the finite residue ring, so a root of unity.
  have h_inv_eq : (χ t)⁻¹ = h.resChar (h.reduction ⟨t, ht.left⟩) := by
    rw [← h.isPrimitive_resChar_and_invOnUnits_eq.right, invOnUnits, ite_eq_left ht]
  have h_unit : IsUnit (h.reduction ⟨t, ht.left⟩) := .map _ (isIntegralUnit_iff_isUnit.1 ht)
  have h_ord : IsOfFinOrder (χ t)⁻¹ := by
    rw [h_inv_eq]
    exact h.resChar.toMonoidHom.isOfFinOrder h_unit.isOfFinOrder
  simpa using h_ord.norm_eq_one

/-- For a tame character χ, the function `invOnUnits χ` (χ⁻¹ on the units of O, zero elsewhere) is
locally constant. -/
lemma isLocallyConstant_invOnUnits : IsLocallyConstant (invOnUnits χ) := by
  -- The function is unchanged by adding an element of `ϖ * O`, a neighbourhood of zero.
  have h_nhds : {y : F | ((ϖ⁻¹ : Fˣ) : F) * y ∈ O} ∈ nhds 0 :=
    (isOpen_O.preimage_of_continuous (f := fun y ↦ ((ϖ⁻¹ : Fˣ) : F) * y)).mem_nhds (by simp)
  refine isLocallyConstant_of_eventually_add (.mono h_nhds fun y hy x ↦ ?_)
  simpa [add_comm] using h.invOnUnits_uniformizer_mul_add hy x

end New.TameLocalChar

/-! ## Integral frames and the local Gauss sum -/

namespace New.Exchange

open Matrix MeasureTheory SemilocalField Fintype

attribute [local instance low] Fintype.ofFinite

/-- An integral invertible matrix over F cut into column blocks (K I L), with its integral inverse
cut into row blocks `dualK`, `dualI`, `dualL`; the blocks K and L have `p` columns, I has `n`. -/
structure IntegralFrame (F : Type*) [SemilocalField F] (m n p : Type) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] where
  /-- The first block of columns of the basis. -/
  K : Matrix m p F
  /-- The last block of columns of the basis. -/
  L : Matrix m p F
  /-- The middle block of columns of the basis. -/
  I : Matrix m n F
  /-- The block of rows of the dual basis that is dual to `K`. -/
  dualK : Matrix p m F
  /-- The block of rows of the dual basis that is dual to `L`. -/
  dualL : Matrix p m F
  /-- The block of rows of the dual basis that is dual to `I`. -/
  dualI : Matrix n m F
  /-- The matrix `P` with column blocks `K, I, L` and the matrix `Q` with row blocks
  `dualK, dualI, dualL` have entries in `O` and are inverse to each other. -/
  isIntMatrix_and_mul_eq_one :
      let P : Matrix m (p ⊕ n ⊕ p) F := fromCols K (fromCols I L)
      let Q : Matrix (p ⊕ n ⊕ p) m F := fromRows dualK (fromRows dualI dualL)
      IsIntMatrix O P ∧ IsIntMatrix O Q ∧ P * Q = 1 ∧ Q * P = 1

-- `Type _` lets each declaration fix the universe of `F`: some need `Type`, others stay general.
variable {F : Type _} [SemilocalField F] {m n p a : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p]

omit [DecidableEq n] [Fintype p] [DecidableEq p] in
/-- Selecting rows of `M` and then multiplying by `N` selects the same rows of `M * N`. -/
@[simp] lemma submatrix_id_mul {c : Type*} (f : c → a) (M : Matrix a n F) (N : Matrix n p F) :
    M.submatrix f id * N = (M * N).submatrix f id := rfl

open scoped Classical in
/-- Dividing by `invOnUnits χ x` multiplies by `χ x` if `x` is a unit of `O`; otherwise it is a
division by zero, which gives zero. -/
lemma div_invOnUnits (χ : MulChar F ℂ) (γ : ℂ) (x : F) :
    γ / invOnUnits χ x = if IsIntegralUnit x then γ * χ x else 0 := by
  rw [invOnUnits]
  split_ifs <;> simp

open scoped Classical in
/-- The local Gauss sum. Let `F` be semilocal, with Haar measure giving `O` volume one. Let `χ` be
tame, that is, `χ⁻¹` on the units of `O` is the pullback of a primitive character of the finite
residue ring `R = O / ϖ`, and let `ψ` be a continuous additive character of conductor `O`, so that
`ψ` is trivial on `t O` exactly when `t ∈ O`. Then there is `γ` such that (a)
`‖γ‖ ^ 2 = (card R)⁻¹`, and (b) for every `t`, the integral over `O` of the product of
`invOnUnits χ x` (which is `χ⁻¹` on the units and `0` elsewhere) and `ψ (t x)` equals `γ χ(ϖ t)`
if `ϖ t` is a unit of `O`, and `0` otherwise. -/
lemma exists_local_gauss_sum {χ : MulChar F ℂ} (hχ : TameLocalChar χ) {ψ : AddChar F ℂ}
    (hψ : HasIntegralConductor ψ) :
    ∃ γ : ℂ,
      -- (a) the size of the Gauss sum
      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧
      -- (b) the Fourier transform of `invOnUnits χ` on the integers
      ∀ t : F,
        ∫ x : F in (O : Subring F), invOnUnits χ x * ψ (t * x) =
          if IsIntegralUnit ((ϖ : Fˣ) * t) then γ * χ ((ϖ : Fˣ) * t) else 0 := by
  -- Averaging over translates by representatives of `ResidueRing = O / ϖ` turns the integral into
  -- the Gauss sum `Γ` of `resChar` on the finite ring `ResidueRing`, seen as `1 × 1` matrices.
  -- The primitive additive character `φ` of the ring has `φ (reduction x) = ψ (ϖ⁻¹ * x)`.
  obtain ⟨hψ_cont, hψ_cond⟩ := hψ
  obtain ⟨φ, hφ_prim, hφψ⟩ := exists_primitive_residue_addChar
    hχ.reduction_surjective_and_eq_zero_iff hψ_cond
  obtain ⟨h_prim, hη⟩ := hχ.isPrimitive_resChar_and_invOnUnits_eq
  have h_cont : Continuous (invOnUnits χ) := hχ.isLocallyConstant_invOnUnits.continuous
  let S (y : Matrix Unit Unit hχ.ResidueRing) : ℂ := hχ.resChar y.det
  obtain ⟨Γ, h_norm, h_fourier⟩ := exists_matrixFourier_eq_mul_inv_det (a := Unit) hφ_prim h_prim
  have h_twist (y : Matrix Unit Unit hχ.ResidueRing) :
      matrixFourier φ S y = Γ * hχ.resChar⁻¹ y.det * S 1 :=
    h_fourier S (by simp [S, -det_unique]) y
  refine ⟨Γ / card hχ.ResidueRing, by simpa [field] using h_norm, fun t ↦ ?_⟩
  let f (x : F) : ℂ := invOnUnits χ x * ψ (t * x)
  suffices h_div : ∫ x in (O : Subring F), f x =
      Γ / card hχ.ResidueRing / invOnUnits χ ((ϖ : Fˣ) * t) by rw [h_div, div_invOnUnits]
  have h_shift (s : F) (hs : s ∈ O) :
      ∫ x in (O : Subring F), f (s + x) = ∫ x in (O : Subring F), f x :=
    setIntegral_add_left_eq_self_of_mem (M := O.toAddSubgroup) f hs
  by_cases ht : (ϖ : Fˣ) * t ∈ O
  · let rep : hχ.ResidueRing → (O : Subring F) :=
      Function.surjInv hχ.reduction_surjective_and_eq_zero_iff.1
    let u : hχ.ResidueRing := hχ.reduction ⟨(ϖ : Fˣ) * t, ht⟩
    -- on `O`, the function `f` factors through `ResidueRing`
    have h_factor (z : (O : Subring F)) :
        f z = hχ.resChar (hχ.reduction z) * φ (u * hχ.reduction z) := by
      simp [f, u, hη, ← map_mul, hφψ, mul_assoc]
    have h_sum (x : (O : Subring F)) : ∑ r, f (rep r + x) = hχ.resChar⁻¹ u * Γ := by
      -- `r + reduction x` runs over the residue ring, that is, over the `1 × 1` matrices
      calc ∑ r, f (rep r + x) = matrixFourier φ S (u • 1) :=
            sum_equiv (.trans (.addRight (hχ.reduction x)) uniqueEquiv.symm) _ _ fun r ↦ by
              simpa [S, rep, Function.surjInv_eq, trace] using h_factor (rep r + x)
        _ = hχ.resChar⁻¹ u * Γ := by simpa [S, mul_comm] using h_twist (u • 1)
    have h_avg : (∫ x in (O : Subring F), f x) * card hχ.ResidueRing = hχ.resChar⁻¹ u * Γ := by
      calc (∫ x in (O : Subring F), f x) * card hχ.ResidueRing
        _ = ∑ r, ∫ x in (O : Subring F), f (rep r + x) := by simp [h_shift, mul_comm]
        _ = ∫ x in (O : Subring F), ∑ r, f (rep r + x) :=
          (integral_finsetSum _ fun r _ ↦
            ContinuousOn.integrableOn_compact isCompact_O (by fun_prop)).symm
        _ = ∫ _ : F in (O : Subring F), hχ.resChar⁻¹ u * Γ :=
          setIntegral_congr_fun isCompact_O.measurableSet fun x hx ↦ h_sum ⟨x, hx⟩
        _ = hχ.resChar⁻¹ u * Γ := by simp [Set.univ_inter, volume_O, Measure.real]
    simpa [f, u, hη ⟨_, ht⟩, MulChar.inv_apply_eq_inv', field] using h_avg
  · -- translating by `ϖ * s` multiplies the integral by `ψ (ϖ * t * s)`, which is not always `1`
    have h_zero : ∫ x in (O : Subring F), f x = 0 := by
      by_contra h_ne
      refine ht ((hψ_cond _).1 fun s hs ↦ (mul_eq_right₀ h_ne).1 ?_)
      simpa [f, hχ.invOnUnits_uniformizer_mul_add, hs, mul_add, ψ.map_add_eq_mul,
        integral_const_mul,
        mul_left_comm _ (ψ _), mul_left_comm t, mul_assoc] using h_shift _ (O.mul_mem ϖ_mem hs)
    simp [h_zero, invOnUnits, IsIntegralUnit, ht]

/-- The six blocks of an integral frame have entries in `O`, and each block of the dual basis
is a left inverse of its own block of the basis and vanishes on the other two. -/
structure IntegralFrame.BlockRelations (A : IntegralFrame F m n p) : Prop where
  /-- The block `dualL` has entries in `O`. -/
  isIntMatrix_dualL : IsIntMatrix O A.dualL
  /-- The block `dualI` has entries in `O`. -/
  isIntMatrix_dualI : IsIntMatrix O A.dualI
  /-- The block `K` has entries in `O`. -/
  isIntMatrix_K : IsIntMatrix O A.K
  /-- The block `L` has entries in `O`. -/
  isIntMatrix_L : IsIntMatrix O A.L
  /-- The block `dualK` has entries in `O`. -/
  isIntMatrix_dualK : IsIntMatrix O A.dualK
  /-- The block `I` has entries in `O`. -/
  isIntMatrix_I : IsIntMatrix O A.I
  /-- `dualK` is a left inverse of `K`. -/
  dualK_mul_K : A.dualK * A.K = 1
  /-- The rows of `dualI` vanish on the columns of `K`. -/
  dualI_mul_K : A.dualI * A.K = 0
  /-- The rows of `dualL` vanish on the columns of `K`. -/
  dualL_mul_K : A.dualL * A.K = 0
  /-- The rows of `dualK` vanish on the columns of `I`. -/
  dualK_mul_I : A.dualK * A.I = 0
  /-- `dualI` is a left inverse of `I`. -/
  dualI_mul_I : A.dualI * A.I = 1
  /-- The rows of `dualL` vanish on the columns of `I`. -/
  dualL_mul_I : A.dualL * A.I = 0
  /-- The rows of `dualK` vanish on the columns of `L`. -/
  dualK_mul_L : A.dualK * A.L = 0
  /-- The rows of `dualI` vanish on the columns of `L`. -/
  dualI_mul_L : A.dualI * A.L = 0
  /-- `dualL` is a left inverse of `L`. -/
  dualL_mul_L : A.dualL * A.L = 1

/-- The relations `New.Exchange.IntegralFrame.BlockRelations` hold in every integral frame: its six
blocks have entries in `O`, and each block of the dual basis is a left inverse of its own block
of the basis and vanishes on the other two. They are read off block by block from
`A.isIntMatrix_and_mul_eq_one`. -/
lemma IntegralFrame.blockRelations (A : IntegralFrame F m n p) : A.BlockRelations := by
  obtain ⟨hP_int, hQ_int, -, hQP⟩ := A.isIntMatrix_and_mul_eq_one
  -- the nine products are the blocks of `Q * P = 1`
  have h_entry (i j : p ⊕ n ⊕ p) :
      (fromRows A.dualK (fromRows A.dualI A.dualL) * fromCols A.K (fromCols A.I A.L)) i j =
        if i = j then 1 else 0 := by rw [hQP, Matrix.one_apply]
  exact
    { isIntMatrix_dualL := fun i j ↦ hQ_int (.inr (.inr i)) j
      isIntMatrix_dualI := fun i j ↦ hQ_int (.inr (.inl i)) j
      isIntMatrix_K := fun i j ↦ hP_int i (.inl j)
      isIntMatrix_L := fun i j ↦ hP_int i (.inr (.inr j))
      isIntMatrix_dualK := fun i j ↦ hQ_int (.inl i) j
      isIntMatrix_I := fun i j ↦ hP_int i (.inr (.inl j))
      dualK_mul_K := ext fun i j ↦ by simpa [Matrix.one_apply] using h_entry (.inl i) (.inl j)
      dualI_mul_K := ext fun i j ↦ by simpa using h_entry (.inr (.inl i)) (.inl j)
      dualL_mul_K := ext fun i j ↦ by simpa using h_entry (.inr (.inr i)) (.inl j)
      dualK_mul_I := ext fun i j ↦ by simpa using h_entry (.inl i) (.inr (.inl j))
      dualI_mul_I := ext fun i j ↦ by
           simpa [Matrix.one_apply] using h_entry (.inr (.inl i)) (.inr (.inl j))
      dualL_mul_I := ext fun i j ↦ by simpa using h_entry (.inr (.inr i)) (.inr (.inl j))
      dualK_mul_L := ext fun i j ↦ by simpa using h_entry (.inl i) (.inr (.inr j))
      dualI_mul_L := ext fun i j ↦ by simpa using h_entry (.inr (.inl i)) (.inr (.inr j))
      dualL_mul_L := ext fun i j ↦ by
           simpa [Matrix.one_apply] using h_entry (.inr (.inr i)) (.inr (.inr j)) }

open scoped Classical in
/-- For an integral frame A with blocks K, I, L and a function G on `a × (p ⊕ n)` matrices, the
function of an `a × m` matrix x equal to G(x·(K I)) if x has entries in O and 0 otherwise. -/
noncomputable def IntegralFrame.stdDatum (A : IntegralFrame F m n p) (G : Matrix a (p ⊕ n) F → ℂ)
    (x : Matrix a m F) : ℂ :=
  if IsIntMatrix O x then G (x * A.K.fromCols A.I) else 0

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/

/-- For x and y in O, `invOnUnits χ (x y) = invOnUnits χ x * invOnUnits χ y`. -/
lemma New.invOnUnits_mul {F : Type} [V : SemilocalField F] {χ : MulChar F ℂ} {x y : F}
    (hx : x ∈ V.O) (hy : y ∈ V.O) :
    invOnUnits χ (x * y) = invOnUnits χ x * invOnUnits χ y := by
  classical
  -- A product in `O` is a unit of `O` exactly when both factors are.
  have h_unit : IsIntegralUnit (x * y) ↔ IsIntegralUnit x ∧ IsIntegralUnit y := by
    simpa [← isIntegralUnit_iff_isUnit] using
      (IsUnit.mul_iff (x := (⟨x, hx⟩ : V.O)) (y := ⟨y, hy⟩))
  simp only [invOnUnits, h_unit, map_mul, mul_inv, ite_zero_mul_ite_zero]

end GrhPort10
