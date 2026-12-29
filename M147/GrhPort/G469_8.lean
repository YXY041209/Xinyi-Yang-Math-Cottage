module

public import GrhPort.G411_7
public import Lib.ClassField.Global.Chebotarev
public import Lib.GaloisRep.Main.Defs
public import GrhPort.G418_11
public import GrhPort.G380_9
public import Lib.Adelic.QuotientMeasure.Basic

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
section GrhPort0

/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

section TrivialisedCocycles

open Function QuotientGroup MulAction Quotient Set Nat AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

/-- Trivialised cocycles: pairs of f : X → V and continuous z : G → V vanishing on I, with
g f(x) = f(gx) + z(g) for all g, x. -/
def trivialisedCocycles : AddSubgroup ((X → V) × (G → V)) :=
  AddSubgroup.ofSub
    {p : (X → V.V) × (G → V.V) | Continuous p.2 ∧
      (∀ (g : G) (x : X), V.ρ g (p.1 x) = p.1 (g • x) + p.2 g) ∧ ∀ g ∈ I, p.2 g = 0}
    ⟨0, continuous_zero, by simp, by simp⟩ <| by
    rintro p ⟨hp, hp_triv, hp_zero⟩ q ⟨hq, hq_triv, hq_zero⟩
    refine ⟨hp.add hq.neg, fun g x ↦ ?_, fun g hg ↦ by simp [hp_zero g hg, hq_zero g hg]⟩
    simp [hp_triv, hq_triv]
    abel

variable {X I V} in
/-- Membership in `New.DiscreteModule.trivialisedCocycles`, written out. -/
lemma mem_trivialisedCocycles {f : X → V} {z : G → V} :
    (f, z) ∈ V.trivialisedCocycles X I ↔
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 :=
  Iff.rfl

/-- There are finitely many trivialised cocycles, at least one and at most `#V ^ k`. -/
abbrev HasFewCocycles (k : ℕ) : Prop :=
  Nat.card (V.trivialisedCocycles X I) ∈ Ioc 0 (Nat.card V ^ k)

namespace trivialisedCocycles

/-- For an equivariant map u : A → B, the additive map between the groups
`New.DiscreteModule.trivialisedCocycles` of A and B that composes both components of a pair of
functions with u. -/
def map (u : A.Hom B) : A.trivialisedCocycles X I →+ B.trivialisedCocycles X I :=
  AddMonoidHom.mk'
    (fun p ↦ ⟨p.1.map (Function.comp u) (Function.comp u), by
      obtain ⟨⟨f, z⟩, h_cont, h_triv, h_zero⟩ := p
      refine ⟨?_, fun g x ↦ ?_, fun g hg ↦ ?_⟩
      · change Continuous (u ∘ z)
        exact continuous_of_discreteTopology.comp h_cont
      · simpa [u.isIntertwining] using congrArg u (h_triv g x)
      · simpa using congrArg u (h_zero g hg)⟩)
    (by simp)

/-- For a discrete `G`-module `V` over `R`, a `G`-set `X` and `I ⊆ G`, the trivialised cocycles
`V.trivialisedCocycles X I` are pairs of a map `f : X → V` and a continuous `z : G → V` vanishing on
`I`, with `g • f x = f (g • x) + z g` for all `g`, `x`. For a short exact sequence
`0 → A → B → C → 0` of discrete `G`-modules with maps `ι`, `π`, the number of trivialised cocycles
of `B` equals the number for `A` times the size of the image of the map `map X I π` that `π` induces
into those of `C`. -/
lemma card_eq_of_isShortExact (h_ses : A.IsShortExact ι π) :
    Nat.card (B.trivialisedCocycles X I) =
      Nat.card (A.trivialisedCocycles X I) * Nat.card (map X I π).range := by
  obtain ⟨hι_inj, hι_exact, -⟩ := h_ses
  -- The maps induced on trivialised cocycles are again injective and exact in the middle.
  have h_inj : Injective (map X I ι) := by simp [Injective, map, hι_inj.comp_left.eq_iff]
  have h_exact : Exact (map X I ι) (map X I π) := by
    rintro ⟨⟨f, z⟩, h_cont, h_triv, h_zero⟩
    constructor
    · -- Choose preimages pointwise; the injective map `ι` reflects the three conditions.
      intro h_ker
      obtain ⟨hf_zero, hz_zero⟩ : π ∘ f = 0 ∧ π ∘ z = 0 :=
        Prod.ext_iff.mp (Subtype.ext_iff.mp h_ker)
      choose f' hf' using fun y : X ↦ (hι_exact (f y)).mp (congrFun hf_zero y)
      choose z' hz' using fun g : G ↦ (hι_exact (z g)).mp (congrFun hz_zero g)
      obtain rfl : ι ∘ f' = f := funext hf'
      obtain rfl : ι ∘ z' = z := funext hz'
      refine ⟨⟨(f', z'), ?_, fun g y ↦ hι_inj ?_, fun g hg ↦ hι_inj ?_⟩, rfl⟩
      · simpa [comp_def, leftInverse_invFun hι_inj _] using
          (continuous_of_discreteTopology (f := invFun ι)).comp h_cont
      · simpa [ι.isIntertwining] using h_triv g y
      · simpa using h_zero g hg
    · rintro ⟨p, hp⟩
      rw [← hp]
      ext y <;> exact hι_exact.apply_apply_eq_zero _
  rw [← card_top, card_eq_mul_of_exact _ _ h_inj h_exact]
  simp

variable {X I V} {k : ℕ}

/-- If `X` is nonempty, the second component `z` of a trivialised cocycle `(f, z)` is a continuous
1-cocycle. -/
lemma snd_mem_Z1 [Nonempty X] {p : (X → V) × (G → V)} (hp : p ∈ V.trivialisedCocycles X I) :
    p.2 ∈ Z1 V.ρ := by
  obtain ⟨f, z⟩ := p
  obtain ⟨h_cont, h_triv, -⟩ :
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 :=
    mem_trivialisedCocycles.mp hp
  show Continuous z ∧ ∀ g k : G, z (g * k) = z g + V.ρ g (z k)
  refine ⟨h_cont, fun g k ↦ ?_⟩
  -- Compute the action of `g * k` on the trivialisation at any point `y` in two ways.
  obtain ⟨y⟩ : Nonempty X := inferInstance
  have h_two_ways : f ((g * k) • y) + z (g * k) = f ((g * k) • y) + (z g + V.ρ g (z k)) := by
    rw [← h_triv, map_mul, Module.End.mul_apply, h_triv, map_add, h_triv, mul_smul, add_assoc]
  exact add_left_cancel h_two_ways

/-- Let the points `x i` represent the orbits of `G` on `X`, and let `z` be a cocycle that vanishes
on `I`. If `m i` trivialises `z` on the stabiliser of `x i` for each `i`, then `z` has a
trivialisation `f` on all of `X` with `f (x i) = m i`. -/
lemma exists_mem_of_orbit_reps {κ : Sort*} {x : κ → X}
    (hx : Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → V} (hz : z ∈ Z1 V.ρ)
    (hI : ∀ g ∈ I, z g = 0) (m : κ → V)
    (h_stab : ∀ (i : κ) (g : G), g • x i = x i → z g = V.ρ g (m i) - m i) :
    ∃ f : X → V, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i : κ, f (x i) = m i := by
  -- Write each point as `y = s y • x (i y)` and transport: `f y = s y • m (i y) - z (s y)`.
  obtain ⟨hz_cont, hz_cocycle⟩ : Continuous z ∧ ∀ g h : G, z (g * h) = z g + V.ρ g (z h) := hz
  have index_unique (i j : κ) (g : G) (hg : g • x j = x i) : i = j := hx.injective (sound ⟨g, hg⟩)
  have exists_rep (y : X) : ∃ i : κ, ∃ g : G, g • x i = y :=
    (hx.surjective ⟦y⟧).imp fun i hi ↦ Quotient.exact hi.symm
  -- The value `a • m j - z a` depends only on the point `a • x j`.
  have h_well (j : κ) (a b : G) (hab : a • x j = b • x j) :
      V.ρ a (m j) - z a = V.ρ b (m j) - z b := by
    have h_fixes : (b⁻¹ * a) • x j = x j := by rw [mul_smul, hab, inv_smul_smul]
    have h_cocycle : z a = z b + V.ρ b (z (b⁻¹ * a)) := by rw [← hz_cocycle, mul_inv_cancel_left]
    rw [h_cocycle, h_stab j _ h_fixes, map_sub, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel_left]
    abel
  obtain ⟨i, s, hs⟩ : ∃ (i : X → κ) (s : X → G), ∀ y : X, s y • x (i y) = y := by
    simpa only [Classical.skolem] using exists_rep
  refine ⟨fun y ↦ V.ρ (s y) (m (i y)) - z (s y),
    mem_trivialisedCocycles.mpr ⟨hz_cont, fun g y ↦ ?_, hI⟩, fun j ↦ ?_⟩
  · have h_point : (g * s y) • x (i y) = g • y := by rw [mul_smul, hs]
    have h_index : i (g • y) = i y := index_unique _ _ ((s (g • y))⁻¹ * (g * s y)) <| by
      rw [mul_smul, h_point, inv_smul_eq_iff, hs]
    have h_same_point : s (g • y) • x (i y) = (g * s y) • x (i y) := by rw [h_point, ← h_index, hs]
    have h_value : V.ρ (s (g • y)) (m (i y)) - z (s (g • y)) =
        V.ρ (g * s y) (m (i y)) - z (g * s y) := h_well (i y) _ _ h_same_point
    simp only [h_index, h_value, hz_cocycle, map_mul, map_sub, Module.End.mul_apply]
    abel
  · have h_index : j = i (x j) := index_unique _ _ (s (x j)) (hs _)
    have h_fix : s (x j) • x j = x j := by simpa only [← h_index] using hs (x j)
    simp only [← h_index, h_stab j _ h_fix, sub_sub_cancel]

omit [TopologicalSpace G] in
/-- With `x.out` the chosen representative of a coset `x ∈ G / H`, the element
`x.out⁻¹ * g * (g⁻¹ • x).out` lies in `H`. -/
lemma out_inv_mul_mul_out_mem (H : Subgroup G) (g : G) (x : G ⧸ H) :
    x.out⁻¹ * g * (g⁻¹ • x).out ∈ H := by
  have h_coset : (QuotientGroup.mk (g⁻¹ * x.out) : G ⧸ H) = QuotientGroup.mk (g⁻¹ • x).out := by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, Quotient.mk_smul_out]
  simpa only [mul_inv_rev, inv_inv] using QuotientGroup.eq.mp h_coset

/-- Corestriction. Let `P` be an open subgroup of finite index that contains `I`, let `I` be
stable under conjugation, and let `(f, c)` be a trivialised cocycle for `P` and `I`.
With `s x = x.out` the chosen representative of the coset `x ∈ G / P`, the pair of
`y ↦ ∑ x, s x • f ((s x)⁻¹ • y)` and `g ↦ ∑ x, s x • c ((s x)⁻¹ * g * s (g⁻¹ • x))`
is a trivialised cocycle for `G` and `I`. -/
lemma corestrict_mem [IsTopologicalGroup G] (P : OpenSubgroup G) [Fintype (G ⧸ P.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ P ∧ ∀ s : G, s⁻¹ * g * s ∈ I)
    {f : X → V} {c : P.toSubgroup → V}
    (h_mem : (f, c) ∈ (V.restrictTo P).trivialisedCocycles X (Subtype.val ⁻¹' I)) :
    (fun y : X ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out (f (x.out⁻¹ • y)),
      fun g : G ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out
        (c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩)) ∈
      V.trivialisedCocycles X I := by
  obtain ⟨h_cont, h_triv, h_zero⟩ :
      Continuous c ∧
        (∀ (u : P.toSubgroup) (y : X), (V.restrictTo P).ρ u (f y) = f (u • y) + c u) ∧
        ∀ u ∈ Subtype.val ⁻¹' I, c u = 0 :=
    mem_trivialisedCocycles.mp h_mem
  have hI_le (g : G) (hg : g ∈ I) : g ∈ P := (hI g hg).left
  have hI_conj (g : G) (hg : g ∈ I) (s : G) : s⁻¹ * g * s ∈ I := (hI g hg).right s
  refine mem_trivialisedCocycles.mpr ⟨?_, fun g y ↦ ?_, fun g hg ↦ ?_⟩
  · fun_prop
  · -- Match the term of the coset `g⁻¹ • x` on the left with the term of `x` on the right.
    simp only [map_sum, ← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv (toPerm g⁻¹) _ _ fun x ↦ ?_).symm
    -- The trivialisation of `c` for `u = (s x)⁻¹ * g * s (g⁻¹ • x)` in `P`, moved by `s x`.
    have h_term : V.ρ (x.out⁻¹ * g * (g⁻¹ • x).out) (f ((g⁻¹ • x).out⁻¹ • y)) =
        f (x.out⁻¹ • g • y) +
          c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩ := by
      have h_point : (x.out⁻¹ * g * (g⁻¹ • x).out) • (g⁻¹ • x).out⁻¹ • y = x.out⁻¹ • g • y := by
        simp [mul_smul]
      rw [← h_point]
      exact h_triv ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩
        ((g⁻¹ • x).out⁻¹ • y)
    rw [← map_add, ← h_term, ← Module.End.mul_apply, ← map_mul, mul_assoc,
      mul_inv_cancel_left, map_mul, Module.End.mul_apply, toPerm_apply]
  · -- All conjugates of `g` lie in `I`, hence in `P`: `g` fixes every coset and each term is `0`.
    have h_fix (x : G ⧸ P.toSubgroup) : g⁻¹ • x = x := by
      induction x using QuotientGroup.induction_on with
      | H s => simpa [QuotientGroup.eq] using hI_le _ (hI_conj g hg s)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h_mem_I : x.out⁻¹ * g * (g⁻¹ • x).out ∈ I := by
      simpa [h_fix] using hI_conj g hg x.out
    have h_value :
        c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩ = 0 :=
      h_zero _ h_mem_I
    rw [h_value, map_zero]

/-- Let `0 → A → B → C → 0` be a short exact sequence such that `A` and `C` have few trivialised
cocycles. Then so has `B`. If the count for `B` reaches its bound `#B ^ k`, then every trivialised
cocycle of `C` lifts to `B` and the count for `A` reaches its bound `#A ^ k`. -/
lemma hasFewCocycles_of_isShortExact (h_ses : A.IsShortExact ι π) (hA : A.HasFewCocycles X I k)
    (hC : C.HasFewCocycles X I k) :
    B.HasFewCocycles X I k ∧
      (Nat.card B ^ k ≤ Nat.card (B.trivialisedCocycles X I) →
        (map X I π).range = ⊤ ∧ Nat.card A ^ k ≤ Nat.card (A.trivialisedCocycles X I)) := by
  obtain ⟨hA_pos, hA_le⟩ := hA
  obtain ⟨hC_pos, hC_le⟩ := hC
  have hC_fin : Finite (C.trivialisedCocycles X I) := (Nat.card_pos_iff.mp hC_pos).right
  -- With `r` the size of the image in the trivialised cocycles of `C`, the count for `B` is the
  -- count for `A` times `r`, and `r` is at most the count for `C`; also `#B ^ k = #A ^ k * #C ^ k`.
  have image_le : Nat.card (map X I π).range ≤ Nat.card (C.trivialisedCocycles X I) :=
    (map X I π).range.card_le_card_addGroup
  rw [HasFewCocycles, card_eq_of_isShortExact X I h_ses, h_ses.card_eq_card_mul_card, mul_pow]
  refine ⟨⟨mul_pos hA_pos Nat.card_pos, mul_le_mul' hA_le (image_le.trans hC_le)⟩,
    fun h_attained ↦ ?_⟩
  -- If `#A ^ k * #C ^ k` is attained, neither factor can fall short of its bound.
  have h_image : Nat.card (C.trivialisedCocycles X I) ≤ Nat.card (map X I π).range := by
    nlinarith [hA_pos, hA_le, hC_le]
  exact ⟨eq_top_of_le_card _ h_image, by nlinarith [hC_pos, hC_le]⟩

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open NumberField DiscreteModule trivialisedCocycles Cohomology DiscreteUnits NeZero Subgroup
  QuotientGroup InfinitePlace QZChar QZ ZModModule

attribute [local instance low] Fintype.ofFinite

omit [IsProGalois G K Ω] in
/-- Let `G` act on `Ω` as the Galois group of `Ω` over a field `L`. An element `g` of `G` that fixes
an infinite place `u` of `Ω` is `1` or a complex conjugation. -/
lemma eq_one_or_isComplexConj {L : Type} [Field L] [Algebra L Ω] [hG : IsProGalois G L Ω]
    {g : G} {u : InfinitePlace Ω} (h_smul : MulSemiringAction.toAlgAut G ℚ Ω g • u = u) :
    g = 1 ∨ IsComplexConj g := by
  -- `g` fixes the embedding that defines `u`, or conjugates it
  have h_stab : MulSemiringAction.toAlgAut G ℚ Ω g ∈
      MulAction.stabilizer Gal(Ω/ℚ) (InfinitePlace.mk u.embedding) := by
    rwa [MulAction.mem_stabilizer_iff, u.mk_embedding]
  obtain h_fix | h_conj := (mem_stabilizer_mk_iff u.embedding _).mp h_stab
  · -- `g` acts trivially on `Ω`, and the action is faithful
    exact .inl (hG.faithful.eq_of_smul_eq_smul (by simpa [AlgEquiv.ext_iff] using h_fix))
  · exact .inr ⟨u.embedding, h_conj.eq⟩

/-- Let `A` lie over a prime `v` not dividing `m`, and let `γ` in the inertia group of `A` move an
`m`-th root of a uniformiser by the primitive root `ζ`. A locally constant map `f` to a group
killed by `m` that is additive on inertia takes there only multiples of `f γ`. -/
lemma IsTameGeneratorFor.exists_apply_eq_nsmul (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) {γ τ : G}
    (hγ : IsTameGeneratorFor m A γ) (hτ : τ ∈ inertiaGroup G A) {V : Type*} [AddCommGroup V]
    [Module (ZMod m) V] (f : G → V) (hf : IsLocallyConstant f)
    (h_add : ∀ g ∈ inertiaGroup G A, ∀ k ∈ inertiaGroup G A, f (g * k) = f g + f k) :
    ∃ c : ℕ, f τ = c • f γ := by
  obtain ⟨hγ_ine, π, y, hπ, hy, hγy⟩ : γ ∈ inertiaGroup G A ∧ ∃ (π : Kˣ) (y : DiscreteUnits Ω),
      IsUniformiser A π.val ∧ m • y = ↑(DiscreteUnits.ofBase G Ω (Additive.ofMul π)) ∧
        unitsRep γ y - y = (rootPowHom Ω m).val 1 := hγ
  obtain ⟨h_local, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser G
  let F : inertiaGroup (decompGroup G A) A →* Multiplicative V :=
    .mk' (fun g ↦ .ofAdd (f g)) fun g g' ↦ h_add _ g.prop _ g'.prop
  let γ' : inertiaGroup (decompGroup G A) A := ⟨⟨γ, hγ_ine.1⟩, hγ_ine⟩
  -- `γ` moves the root `y` of the uniformiser by a root of unity of order `m`.
  have h_prim : IsPrimitiveRoot (γ • (y.toMul : Ω) / y.toMul) m := by
    simpa [← hγy, ← IsPrimitiveRoot.coe_units_iff] using isPrimitiveRoot_rootPowHom_one Ω m
  -- So, by the tame theorem, every value of `F` is a power of its value at `γ`.
  have h_open : F.ker.IsOpen := by
    change IsOpen ((fun g : inertiaGroup (decompGroup G A) A ↦ f g) ⁻¹' {0})
    exact (hf {0}).preimage_val.preimage_val
  obtain ⟨-, tame⟩ := h_local.tame_inertia (h_unif hπ) (h.valuation_natCast_eq_one_iff.2 hm)
    (congrArg Units.val hy) F h_open fun g ↦ char_nsmul_eq_zero m (f g)
  have h_pow : ∀ g : inertiaGroup (decompGroup G A) A, ∃ c : ℕ, F g = F γ' ^ c :=
    (tame γ').left h_prim
  exact h_pow ⟨⟨τ, hτ.1⟩, hτ⟩

open Pointwise in
/-- Let `G` be the Galois group of the algebraic closure `Ω` over `K`, and let `V` be killed by `m`
and fixed by `U`. A cocycle that vanishes at a tame generator `γ` at `s.valuationSubring i`
vanishes on the inertia group of every place `A` of `Ω` over the prime `v = s.v i`. -/
lemma IsLargeLevel.SplitPlaces.apply_inertia_eq_zero (hA : IsPlaceOver A v) {i : ι} {γ τ : G}
    (hv : s.v i = v) (hγ : IsTameGeneratorFor m (s.valuationSubring i) γ) (z : Z1 V.ρ)
    (hU : V.TrivialOn U.toOpenSubgroup.toSubgroup) (hz : z.val γ = 0) (hτ : τ ∈ inertiaGroup G A) :
    z.val τ = 0 := by
  -- Move `τ` by conjugation into inertia at `s.valuationSubring i`, where `z` is additive, so that
  -- by tameness its value is a multiple of `z γ = 0`; then conjugate back.
  obtain ⟨hz_cont, hz_cocycle⟩ :
      Continuous z.val ∧ ∀ g k : G, z.val (g * k) = z.val g + V.ρ g (z.val k) := z.prop
  subst hv
  obtain ⟨g, hg⟩ : ∃ g : G, g • A = s.valuationSubring i := hA.exists_smul G (s.isPlaceOver i)
  have h_triv (σ : G) (hσ : σ ∈ inertiaGroup G (s.valuationSubring i)) (a : V.V) : V.ρ σ a = a :=
    hU σ (s.inertiaGroup_le (s.level_notMem i) (s.isPlaceOver i) hσ) a
  have h_conj : g * τ * g⁻¹ ∈ inertiaGroup G (s.valuationSubring i) := by
    rw [← hg]
    exact hτ.conj g
  have h_add (σ : G) (hσ : σ ∈ inertiaGroup G (s.valuationSubring i)) (σ' : G) :
      z.val (σ * σ') = z.val σ + z.val σ' := by rw [hz_cocycle, h_triv σ hσ]
  have hm : ↑m ∉ (s.v i).asIdeal := fun hm_mem ↦
    s.level_notMem i (Ideal.mem_of_dvd _ s.dvd_level.natCast hm_mem)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, z.val (g * τ * g⁻¹) = c • z.val γ :=
    hγ.exists_apply_eq_nsmul (s.isPlaceOver i) hm h_conj _
      (fun S ↦ hz_cont.isOpen_preimage S (isOpen_discrete S)) fun σ hσ σ' _ ↦ h_add σ hσ σ'
  have h_back : z.val (g⁻¹ * (g * τ * g⁻¹) * g⁻¹⁻¹) = V.ρ g⁻¹ (z.val (g * τ * g⁻¹)) :=
    cocycle_conj_eq_smul (a := V.ρ) hz_cocycle (h_triv _ h_conj _)
  simpa [← mul_assoc, hc, hz] using h_back

/-- The Kummer character `κ x` of an element `x` of valuation one vanishes on inertia at a place
that does not divide `m`. -/
lemma kummer_eq_zero_of_mem_inertiaGroup {κ : (unitsModule G).H0 →+ Z1 (Representation.trivial ℤ G
  (ZMod m))}
    (hκ : ∀ (x : ↥(unitsModule G).H0) (r : DiscreteUnits Ω), m • r = ↑x → ∀ g : G,
      (rootPowHom Ω m).val ((κ x).val g) = unitsRep g r - r)
    (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) (x : ↥(unitsModule G).H0)
    (hx : A x.val.toMul.val = 1) {g : G} (hg : g ∈ inertiaGroup G A) :
    (κ x).val g = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, m • r = x.val := exists_nsmul _ (NeZero.ne m)
  -- `r` is an `m`-th root of `x`, which `g` fixes, so `g` fixes `r`
  have h_fix : unitsRep g r = r :=
    ext (inertia_fixes_root_of_unit hg (h.valuation_natCast_eq_one_iff.mpr hm)
      (congrArg Units.val hr) hx (congrArg Units.val (x.prop g)))
  apply (rootPowHom Ω m).prop.left
  simp [hκ x r hr, h_fix]

open Pointwise in
/-- Let `γ` move an `m`-th root of a uniformiser at `A` by the fixed root of unity, and let `U`
contain the decomposition group of `g • A`. At `g γ g⁻¹` the Kummer character of an element `x` of
the fixed field of `U` is the order of `x` at the prime `u ∤ m` under `g • A`, times
`cyclotomicCharMod Ω m g`. -/
lemma IsTameGeneratorFor.kummer_apply_conj {γ : G} (hγ : IsTameGeneratorFor m A γ)
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))}
    (hκ : ∀ (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω), m • r = ↑x →
      ∀ q : ↥U.toOpenSubgroup.toSubgroup, (rootPowHom Ω m).val ((κ x).val q) = unitsRep q r - r)
    (h : IsPlaceOver A v) (g : G) {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup)}
    (hu : IsPlaceOver (g • A) u) (hm : ↑m ∉ u.asIdeal)
    (h_dec : decompGroup G (g • A) ≤ U.toOpenSubgroup.toSubgroup)
    (h_mem : g * γ * g⁻¹ ∈ U.toOpenSubgroup.toSubgroup)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ) :
    (κ (DiscreteUnits.ofBase U.toOpenSubgroup.toSubgroup Ω (Additive.ofMul x))).val
        ⟨g * γ * g⁻¹, h_mem⟩ =
      cyclotomicCharMod Ω m g *
        ↑(-(u.valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x.val).log) := by
  obtain ⟨h_ine, π, y, hπ, hy, hγy⟩ := hγ
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  set c : ℤ := -(u.valuation (fixedFieldOf Q) x.val).log with hc
  -- The decomposition group lies in `U`, so `π` stays a uniformiser over the fixed field and `x`
  -- is `π ^ c` times a unit.
  have hA : IsPlaceOver (g • A) v := h.smul g
  have h_ord : ordRat (fixedFieldOf Q) (g • A) = ordRat K (g • A) :=
    ((hA.ramification_in_tower Q hu).left h_dec).right
  let z : (unitsModule Q).H0 := ⟨_, fun q ↦ (c • ofBase G Ω (.ofMul π)).prop q⟩
  have h_unit : ordRat K (g • A) (ofBase Q Ω (.ofMul x) - z).val = 0 := by
    have hx_ord : ordRat K (g • A) (ofBase Q Ω (.ofMul x)) = c := by
      rw [← h_ord, hu.ordRat_ofBase]
      simp [hc, Q]
    simp [z, hA.ordRat_ofBase, h.isUniformiser_iff.mp hπ, hx_ord]
  have h_zero : (κ (ofBase Q Ω (.ofMul x) - z)).val ⟨g * γ * g⁻¹, h_mem⟩ = 0 :=
    kummer_eq_zero_of_mem_inertiaGroup hκ hu hm _ (hA.ordRat_eq_zero_iff.mp h_unit) (h_ine.conj g)
  -- So `x` may be replaced by `z = π ^ c`, which has the `m`-th root `(g y) ^ c`.
  have hz_root : m • c • unitsRep g y = z := by
    simp [z, (ofBase G Ω _).prop _, smul_comm m, ← map_nsmul, hy]
  apply (rootPowHom Ω m).prop.left
  calc _ = (rootPowHom Ω m).val ((κ z).val ⟨_, h_mem⟩) :=
        congrArg _ (by simpa [sub_eq_zero] using h_zero)
    _ = unitsRep (g * γ * g⁻¹) (c • unitsRep g y) - c • unitsRep g y := hκ z _ hz_root _
    _ = unitsRep g ((rootPowHom Ω m).val c) := by simp [← zsmul_one, ← hγy, smul_sub, -zsmul_eq_mul]
    _ = _ := (map_cyclotomicCharMod_mul ..).symm

/-- If `K` contains the `m`-th roots of unity, every continuous character `χ : G → ℤ/m` is the
Kummer character of an element `x = r ^ m` of `K`. -/
lemma exists_kummer_root (h_cyc : ∀ g : G, cyclotomicCharMod Ω m g = 1) (χ : G → ZMod m)
    (hχ : Continuous χ) (h_add : ∀ g k : G, χ (g * k) = χ g + χ k) :
    ∃ (r : DiscreteUnits Ω) (x : Additive Kˣ),
      m • r = DiscreteUnits.ofBase G Ω x ∧
      ∀ g : G, (rootPowHom Ω m).val (χ g) = unitsRep g r - r := by
  -- By Hilbert 90, `ζ ^ χ g = g r / r` for some `r`; then `r ^ m` is fixed by `G`.
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, ∀ g : G, (rootPowHom Ω m).val (χ g) = unitsRep g r - r :=
    hilbert90_unitsRep ⟨fun g ↦ (rootPowHom Ω m).val (χ g), by fun_prop,
      by simp [← map_cyclotomicCharMod_mul, h_add, h_cyc]⟩
  have hr_fix (g : G) : unitsRep g (m • r) = m • r := by
    simp [← add_eq_of_eq_sub (hr g), ← map_nsmul, ZMod.natCast_self]
  obtain ⟨x, hx⟩ := (ofBase_bijective G (K := K)).surjective ⟨m • r, hr_fix⟩
  exact ⟨r, x, (congrArg Subtype.val hx).symm, hr⟩

/-- A Kummer map for `U`: an additive map `κ` from the `U`-invariants of `Ωˣ` to the characters
`U → ℤ/m` with `ζ ^ κ x q = q r / r` whenever `r ^ m = x`. -/
private def IsKummerMap (κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))) : Prop :=
  ∀ (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω), m • r = ↑x →
    ∀ q : ↥U.toOpenSubgroup.toSubgroup, (rootPowHom Ω m).val ((κ x).val q) = unitsRep q r - r

/-- The split family `s` over the field of `U`: the index `(i, g)` names the place
`g⁻¹ • s.valuationSubring i`, the prime of the field of `U` below it, and the Frobenius
`g⁻¹ (s.φ i) g`, where `g` is the chosen representative of the coset. -/
private noncomputable abbrev liftToFixedField :
    IsLargeLevel.SplitPlaces m N ((↑) ⁻¹' I : Set U.toOpenSubgroup.toSubgroup) ⟨⊤, normal_top⟩
      (ι × G ⧸ U.toOpenSubgroup.toSubgroup) :=
  s.liftToSubgroup U.1 ⟨⊤, normal_top⟩ le_rfl le_top (fun g _ ↦ s.cyclotomicCharMod_eq_one _ g.2) _
    out_eq'

/-- For `θ = (i, g)`, the Kummer character of an element `x` of the field of `U` takes at
`g⁻¹ (γ i) g` the value `cyclotomicCharMod Ω m g⁻¹` times the order of `x` at the prime
`(liftToFixedField s).v θ`. -/
private lemma kummer_conj_liftToFixedField {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))}
    (hκ : IsKummerMap κ) (θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup)
    (h_mem : θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹ ∈ U.toOpenSubgroup.toSubgroup)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ) :
    (κ (ofBase U.toOpenSubgroup.toSubgroup Ω (.ofMul x))).val ⟨_, h_mem⟩ =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ *
        ↑(-(((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup)
          x.val).log) := by
  -- `m` divides `N`, which lies in no prime of the family
  have hm : ↑m ∉ ((liftToFixedField s).v θ).asIdeal := fun hm_mem ↦
    (liftToFixedField s).level_notMem θ (Ideal.mem_of_dvd _ s.dvd_level.natCast hm_mem)
  exact (hγ θ.fst).kummer_apply_conj hκ (s.isPlaceOver _) _ ((liftToFixedField s).isPlaceOver θ) hm
    (s.decompGroup_le ((s.isPlaceOver _).smul _)) _ x

/-- For `θ = (i, g)`, the Kummer character of an `N`-unit `x` takes at the Frobenius
`(liftToFixedField s).φ θ` the value `cyclotomicCharMod Ω m g⁻¹` times the symbol `b` of `g x` at
`i`. -/
private lemma IsLargeLevel.SplitPlaces.kummer_frob_liftToFixedField
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (hx : x.val ∈ sUnits N)
    (θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup) :
    (κ x).val ((liftToFixedField s).φ θ) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨x.val, hx, x.prop⟩)
        θ.fst := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, m • r = x.val := exists_nsmul _ (NeZero.ne m)
  have h_smul : m • unitsRep θ.snd.out r = fixedSUnitsRep N U θ.snd.out ⟨x.val, hx, x.prop⟩ :=
    (map_nsmul ..).symm.trans (congrArg _ hr)
  rw [← (rootPowHom Ω m).prop.left.eq_iff, hκ x r hr, map_cyclotomicCharMod_mul, hb _ _ h_smul]
  ext
  simp [liftToFixedField, liftToSubgroup, mul_smul]

/-- A trivialised cocycle `(f, z)` for the places above `N` and infinity vanishes at each
element of `U` that fixes such a place, since `U` acts trivially on `V`. -/
private lemma snd_trivialisedCocycles_eq_zero_of_smul_eq
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (y : PlaceAboveLevel N) (q : U.toOpenSubgroup.toSubgroup) (h_fix : (q : G) • y = y) :
    P.snd q = 0 := by
  obtain ⟨-, hP_triv, -⟩ := mem_trivialisedCocycles.mp hP
  simpa [h_fix, h_triv _ q.prop] using hP_triv q y

/-- A trivialised cocycle `(f, z)` for the places above `N` and infinity vanishes at each complex
conjugation in `U`: it fixes the infinite place of `Ω` that it conjugates. -/
private lemma snd_trivialisedCocycles_eq_zero_of_isComplexConj
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (q : U.toOpenSubgroup.toSubgroup) (h_cc : IsComplexConj q) :
    P.snd q = 0 := by
  obtain ⟨φ, hφ⟩ := h_cc
  have h_stab : MulSemiringAction.toAlgAut G ℚ Ω q ∈
      MulAction.stabilizer Gal(Ω/ℚ) (InfinitePlace.mk φ) :=
    (mem_stabilizer_mk_iff φ _).mpr (.inr (RingHom.ext hφ).symm)
  exact snd_trivialisedCocycles_eq_zero_of_smul_eq h_triv hP (.inr (InfinitePlace.mk φ)) q
    (congrArg _ h_stab)

/-- A trivialised cocycle `(f, z)` for the places above `N` and infinity vanishes on the
decomposition groups in `U` of the primes above `N`. -/
private lemma snd_eq_zero_of_mem_decompGroup (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (u : FinPlace (fixedFieldOf (K := K) U.toOpenSubgroup.toSubgroup)) (hu : ↑N ∈ u.asIdeal)
    (q : U.toOpenSubgroup.toSubgroup)
    (hq : q ∈ decompGroup U.toOpenSubgroup.toSubgroup (placeOver u)) :
    P.snd q = 0 :=
  snd_trivialisedCocycles_eq_zero_of_smul_eq h_triv hP
    (.inl ⟨_, u.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hu⟩) q
    (congrArg Sum.inl (Subtype.ext hq))

/-- Part (b) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`: a trivialised cocycle
`(f, z)` for the places above `N` and infinity, with `z` zero at all `γ i`, vanishes on `U`. -/
private lemma IsLargeLevel.SplitPlaces.snd_eq_zero_of_snd_generators_eq_zero {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (h_zero : ∀ i : ι, P.snd (γ i) = 0) (g : G) (hg : g ∈ U) :
    P.snd g = 0 := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  have h_place (u : FinPlace F) : IsPlaceOver (placeOver u) u := u.isPlaceOver_placeOver
  have h_div : (principalIdele (K := F)).range ⊔ idelesUnitOff {u | ↑N ∈ u.asIdeal} = ⊤ :=
    s.principal_sup_idelesUnitOff F le_rfl
  obtain ⟨z_cts, z_mul⟩ : P.snd ∈ Z1 V.ρ := snd_mem_Z1 hP
  obtain ⟨-, -, hP_zero⟩ := mem_trivialisedCocycles.mp hP
  -- The character `z = P.snd` of `U` vanishes at the complex conjugations and on the decomposition
  -- groups above `N`, and is unramified off `N`, hence zero.
  refine eq_zero_of_unramified_off _ h_div
    ⟨fun q : Q ↦ P.snd q, by fun_prop, by simp [z_mul, h_triv _]⟩
    (snd_trivialisedCocycles_eq_zero_of_isComplexConj h_triv hP)
      (snd_eq_zero_of_mem_decompGroup h_triv hP)
    (fun u hu q hq ↦ ?_) ⟨g, hg⟩
  obtain ⟨i, hi⟩ | h_new := em (u.below K ∈ Set.range s.v)
  · exact s.apply_inertia_eq_zero (h_place u).isPlaceOver_below hi (hγ i) ⟨_, z_cts, z_mul⟩
      h_triv (h_zero i) hq
  · exact hP_zero _
      ((s.mem_inertia_iff _).2 ⟨_, by simpa, h_new, _, (h_place u).isPlaceOver_below, hq⟩)

/-- Artin's law for the character `χ = κ y / m` of an `N`-unit `y` of the field `F` of `U` and an
element `x` of `F` with an `m`-th root `r`. Let `r` be fixed by the complex conjugations in `U`, by
the decomposition groups above `N`, and by the elements of `U` in `I`. Then
`∑ θ, ord(x) • χ (S.φ θ) = 0`, where `S = liftToFixedField s` and the order is taken at `S.v θ`. -/
private lemma IsLargeLevel.SplitPlaces.sum_ord_smul_kummer_frob_eq_zero [Fintype ι]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (y : DiscreteUnits Ω) (y_unit : y ∈ sUnits N)
    (y_fix : y ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω)
    (x : Additive (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ)
    (hx : m • r = ofBase U.toOpenSubgroup.toSubgroup Ω x)
    (h_cc : ∀ q : U.toOpenSubgroup.toSubgroup, IsComplexConj q → unitsRep q r = r)
    (h_dec : ∀ u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup), ↑N ∈ u.asIdeal →
      ∀ q ∈ decompGroup U.toOpenSubgroup.toSubgroup (placeOver u), unitsRep q r = r)
    (h_I : ∀ q : U.toOpenSubgroup.toSubgroup, ↑q ∈ I → unitsRep q r = r) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      -(((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup)
        x.toMul.val).log •
        (ofZModCocycle m (κ ⟨y, y_fix⟩)).val ((liftToFixedField s).φ θ) = 0 := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have h_place (u : FinPlace F) : IsPlaceOver (placeOver u) u := u.isPlaceOver_placeOver
  -- The character `χ = κ y / m`, with values in `ℚ/ℤ`, is killed by `m` and unramified off `N`.
  let χ : QZChar Q := ofZModCocycle m (κ ⟨y, y_fix⟩)
  have χ_tors (q : Q) : m • χ.val q = 0 := by simp [χ, ← map_nsmul, ZMod.natCast_self]
  have χ_ine {B : ClosurePlace} {u : FinPlace F} (hB : IsPlaceOver B u) (hu : ↑N ∉ u.asIdeal)
      (q : Q) (hq : q ∈ inertiaGroup Q B) : χ.val q = 0 := by
    simp [χ, kummer_eq_zero_of_mem_inertiaGroup hκ hB
      (hu ∘ u.asIdeal.mem_of_dvd s.dvd_level.natCast)
      ⟨y, y_fix⟩ (y_unit _ (hB.valuation_natCast_eq_one_iff.mpr hu)) hq]
  -- Artin's law: the symbol `(χ, x)` dies on the stabiliser of `r`, which contains the complex
  -- conjugations.
  have h_artin : abelianLift χ (artinMap Q (principalIdele x.toMul)) = 1 :=
    artin_reciprocity ⟨_, IsProGalois.isOpen_stabilizer r.toMul.1⟩
      (fun q hq ↦ congrArg (fun z : DiscreteUnits Ω ↦ z.toMul.val) (h_cc q hq))
      (resH2_cyclicClass_eq_zero hx fun q ↦ ⟨ext q.2, χ_tors q⟩)
  refine sum_ord_smul_frob_eq_zero (n := m) (Subtype.ext (funext χ_tors)) h_artin S.v_injective
    S.isPlaceOver (fun θ ↦ (S.isFrob θ).left)
    (fun θ ↦ χ_ine (S.isPlaceOver θ) (S.level_notMem θ)) fun u hu ↦ ?_
  by_cases hN : ↑N ∈ u.asIdeal
  · -- above `N` the decomposition group fixes `r`
    exact .inl ((h_place u).abelianLift_artinAt_eq_one_iff.2
      (resH2_cyclicClass_eq_zero hx fun q ↦ ⟨h_dec u hN q q.prop, χ_tors q⟩))
  · -- at a prime off `N` that is no `S.v θ`, inertia lies in `I` and so fixes `r`
    have h_unit :
        placeOver u ((ofBase Q Ω (Additive.ofMul x.toMul)).val - m • r).toMul.val = 1 := by
      simp [hx]
    exact .inr ⟨⟨r, h_unit, fun q hq ↦
      h_I q ((S.mem_inertia_iff q).2 ⟨u, hN, hu, _, h_place u, hq⟩)⟩, χ_ine (h_place u) hN⟩

/-- Part (c) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`: for a trivialised
cocycle `(f, z)` for the places above `N` and infinity, each `N`-unit `y` gives the relation
`∑ b (g y) i • g⁻¹ z (γ i) = 0`, summed over `i` and `g ∈ G / U`. It is Artin's law for the
character `κ y` and the idele of an `x` in the field of `U` whose Kummer character is `l ∘ z`. -/
private lemma IsLargeLevel.SplitPlaces.sum_symbol_smul_snd_generators_eq_zero {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (y : ↥(fixedSUnits N U)) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0 := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have h_inj : Function.Injective (rootPowHom Ω m).val := (rootPowHom Ω m).prop.left
  have hγ_mem (i : ι) : γ i ∈ Q := by
    obtain ⟨⟨hγ_dec, -⟩, -⟩ := hγ i
    exact s.decompGroup_le (s.isPlaceOver i) hγ_dec
  let γ' (θ : ι × G ⧸ Q) : Q :=
    ⟨θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹, U.isNormal'.conj_mem _ (hγ_mem θ.fst) _⟩
  have κ_φ (x : ↥(unitsModule Q).H0) (hx : x.val ∈ sUnits N) (θ : ι × G ⧸ Q) :
      (κ x).val (S.φ θ) =
        cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨_, hx, x.prop⟩)
          θ.fst :=
    kummer_frob_liftToFixedField s hκ hb x hx θ
  obtain ⟨z_cts, z_mul⟩ : P.snd ∈ Z1 V.ρ := snd_mem_Z1 hP
  obtain ⟨-, -, hP_zero⟩ := mem_trivialisedCocycles.mp hP
  obtain ⟨y, y_unit, y_fix⟩ := y
  -- The relation may be tested along additive maps `l : V → ℤ/m`. The character
  -- `l ∘ z` of `U` is `κ x` for some `x = r ^ m` in `F`.
  refine eq_zero_of_forall_hom_eq_zero
    ((bijective_ofZMod_comp (char_nsmul_eq_zero m)).surjective.forall.mpr fun l ↦ ?_)
  -- `l ∘ z` is additive on `U`, which acts trivially on `V`
  obtain ⟨r, x, hx, hr⟩ : ∃ (r : DiscreteUnits Ω) (x : Additive Fˣ), m • r = ofBase Q Ω x ∧
      ∀ q : Q, (rootPowHom Ω m).val (l (P.snd q)) = unitsRep q r - r :=
    exists_kummer_root (fun q ↦ S.cyclotomicCharMod_eq_one q ⟨⟩) _ (by fun_prop)
      fun g k ↦ by simp [z_mul, h_triv _]
  have r_fix (q : Q) (h : P.snd q = 0) : unitsRep q r = r := by simp [← sub_eq_zero, ← hr, h]
  -- `l ∘ z` and `κ x` have the same root of unity at each `γ' θ`
  have l_γ (θ : ι × G ⧸ Q) : l (V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst))) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * ↑(-((S.v θ).valuation F x.toMul.val).log) :=
    calc _ = l (P.snd (γ' θ)) :=
        congrArg l (cocycle_conj_eq_smul (a := V.ρ) z_mul (h_triv _ (hγ_mem _) _)).symm
      _ = (κ (ofBase Q Ω x)).val (γ' θ) := h_inj (by rw [hr, hκ _ r hx])
      _ = _ := kummer_conj_liftToFixedField s hγ hκ θ _ x.toMul
  -- The character `χ = κ y / m`, with values in `ℚ/ℤ`, and Artin's law for `(χ, x)`: `r` is fixed
  -- wherever `z` vanishes, in particular at the complex conjugations and on the decomposition
  -- groups above `N`.
  let χ : QZChar Q := ofZModCocycle m (κ ⟨y, y_fix⟩)
  have h_sum : ∑ θ, -((S.v θ).valuation F x.toMul.val).log • χ.val (S.φ θ) = 0 :=
    s.sum_ord_smul_kummer_frob_eq_zero hκ y y_unit y_fix r x hx
      (fun q hq ↦ r_fix q (snd_trivialisedCocycles_eq_zero_of_isComplexConj h_triv hP q hq))
      (fun u hN q hq ↦ r_fix q (snd_eq_zero_of_mem_decompGroup h_triv hP u hN q hq))
      fun q hq ↦ r_fix q (hP_zero q hq)
  suffices h_goal : ∑ θ : ι × G ⧸ Q, b (fixedSUnitsRep N U θ.snd ⟨y, y_unit, y_fix⟩) θ.fst *
      l (V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst))) = 0 by
    simpa [ZMod.map_smul] using congrArg (ofZMod m) h_goal
  apply ofZMod_injective (n := m)
  -- By `l_γ` and `κ_φ` both sums have the terms `cyclotomicCharMod g⁻¹ * b (g y) i * ord x`.
  simpa [← map_zsmul, χ, ZMod.map_smul, l_γ, κ_φ ⟨y, y_fix⟩ y_unit, mul_comm (b _ _),
    mul_left_comm (Int.cast _), mul_assoc] using h_sum

variable [NeZero N]

/-- The cocycle of part (d) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`. Let `x` in
the field of `U` be a local `m`-th power above `N`, a unit at the other primes outside the lifted
family `liftToFixedField s`, and of order `cyclotomicCharMod Ω m g * f (i, g)` at its prime of index
`(i, g)`. Then `z = κ x • a` is trivialised at the places above `N` and infinity, and its
corestriction to `G` has the values `z (γ i) = ∑ g, g (f (i, g) • a)`. -/
private lemma IsLargeLevel.SplitPlaces.exists_mem_trivialisedCocycles_of_valuation {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    [IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup)]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m) (a : V.V)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ)
    (hx_pow : ∀ u ∈ {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal},
      ideleAt u (principalIdele x) ∈ (powMonoidHom m).range)
    (hx_unit : ∀ u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup), ↑N ∉ u.asIdeal →
      u ∉ Set.range (liftToFixedField s).v →
        u.valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x = 1)
    (hx_ord : ∀ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      (((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x.val).log =
        -((cyclotomicCharMod Ω m θ.snd.out * f θ).val : ℤ)) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a) := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have h_inj : Function.Injective (rootPowHom Ω m).val := (rootPowHom Ω m).prop.left
  have h_place (u : FinPlace F) : IsPlaceOver (placeOver u) u := u.isPlaceOver_placeOver
  have hγ_mem (i : ι) : γ i ∈ Q := by
    obtain ⟨⟨hγ_dec, -⟩, -⟩ := hγ i
    exact s.decompGroup_le (s.isPlaceOver i) hγ_dec
  choose root h_root using fun x : DiscreteUnits Ω ↦ exists_nsmul x (NeZero.ne m)
  have κ_fix (x : ↥(unitsModule Q).H0) (q : Q) (h : unitsRep q (root x.val) = root x.val) :
      (κ x).val q = 0 :=
    h_inj (by simp [hκ x _ (h_root _), h])
  let γ' (θ : ι × G ⧸ Q) : Q :=
    ⟨θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹, U.isNormal'.conj_mem _ (hγ_mem θ.fst) _⟩
  have κ_γ (θ : ι × G ⧸ Q) : (κ (ofBase Q Ω (.ofMul x))).val (γ' θ) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * ↑(-((S.v θ).valuation F x.val).log) :=
    kummer_conj_liftToFixedField s hγ hκ θ _ x

  -- The cocycle `z = κ x • a` of `U` vanishes on `I` and on the stabilisers of the places above
  -- `N` and infinity, so it is trivialised by `0` at representatives of the orbits.
  let xFixed : ↥(unitsModule Q).H0 := ofBase Q Ω (.ofMul x)
  let z (q : Q) : V := (κ xFixed).val q • a
  obtain ⟨hκ_cont, hκ_cocycle⟩ := (κ xFixed).prop
  -- `using!`: the goal and `h_triv` agree only up to unfolding of definitions
  have hz : z ∈ Z1 (V.restrictTo Q).ρ :=
    ⟨(continuous_bot (f := fun c : ZMod m ↦ c • a)).comp hκ_cont,
      fun p q ↦ by simpa [z, hκ_cocycle, add_smul] using! (h_triv _ p.prop _).symm⟩
  have hz_I (q : Q) (hq : ↑q ∈ I) : z q = 0 := by
    obtain ⟨u, hN, h_new, B, hB, h_ine⟩ := (S.mem_inertia_iff q).mp hq
    simp [z, kummer_eq_zero_of_mem_inertiaGroup hκ hB
      (hN ∘ u.asIdeal.mem_of_dvd s.dvd_level.natCast) xFixed
      (hB.valuationVia_eq_one_iff.mpr (hx_unit u hN h_new)) h_ine]
  obtain ⟨trivialisation, h_trivialisation, -⟩ :=
    trivialisedCocycles.exists_mem_of_orbit_reps (I := Subtype.val ⁻¹' I)
        (PlaceAboveLevel.bijective_orbits Q N h_place) hz hz_I 0 <| by
    rintro (⟨u, hu⟩ | u) q hq
    · -- above `N`, `x` is a local `m`-th power, so the decomposition group fixes its roots
      have h_dec : q ∈ decompGroup Q (placeOver u) := congrArg Subtype.val (Sum.inl.inj hq)
      have h_root_val : (m • root xFixed.val).val = xFixed.val.val :=
        congrArg (fun y : DiscreteUnits Ω ↦ y.val) (h_root xFixed)
      have h_fix : unitsRep q (root xFixed.val) = root xFixed.val :=
        ext ((h_place u).smul_root_eq_of_local_pow (hx_pow u hu) h_root_val q
          h_dec (S.cyclotomicCharMod_eq_one q ⟨⟩))
      simp [z, κ_fix xFixed q h_fix]
    · -- `F` is totally complex, so `U` has no complex conjugation
      obtain rfl : q = 1 := (eq_one_or_isComplexConj (Sum.inr.inj hq)).resolve_right
        fun h_cc ↦ h_cc.false_of_isTotallyComplex
      simp [z, κ_fix]
  -- Corestrict to `G`; the value at `γ i` is the sum of the `δ • z (δ⁻¹ γ δ)`.
  refine ⟨_, corestrict_mem U.toOpenSubgroup s.mem_and_conj_mem h_trivialisation,
    fun i ↦ Finset.sum_congr rfl fun δ _ ↦ ?_⟩
  have h_ord : ((S.v (i, δ)).valuation F x.val).log =
      -((cyclotomicCharMod Ω m δ.out * f (i, δ)).val : ℤ) := hx_ord (i, δ)
  have h_value : z (γ' (i, δ)) = f (i, δ) • a := by simp [z, xFixed, κ_γ, h_ord]
  have h_coset : (γ i)⁻¹ • δ = δ := by
    induction δ using QuotientGroup.induction_on with
    | H g => simp [(eq_one_iff (N := Q) _).mpr, hγ_mem]
  simp [← h_value, γ', h_coset]

/-- Part (d) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`: let the field of `U` be
totally complex. A family `f` that satisfies the relations of the symbols `b` gives, for each
`a : V`, a trivialised cocycle with `z (γ i) = ∑ g, g (f (i, g) • a)`. The hypothesis `h_idele` is
the converse half of Kummer theory for `κ` (`New.exists_kummer_chars`) at the primes above `N`: an
idele whose Artin symbol is killed by `κ u` for all `N`-units `u` is principal times an `m`-th power
above `N` that is a unit off `N`. -/
private lemma IsLargeLevel.SplitPlaces.exists_mem_trivialisedCocycles_of_sum_symbol_mul_eq_zero
    {γ : ι → G} (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    [IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup)]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (h_idele : ∀ α : (𝔸f (fixedFieldOf U.toOpenSubgroup.toSubgroup))ˣ,
      (∀ u : Set.unit {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal}
          (fixedFieldOf U.toOpenSubgroup.toSubgroup),
        abelianLift (ofZModCocycle m (κ (ofBase U.toOpenSubgroup.toSubgroup Ω (.ofMul u.val))))
          (artinMap U.toOpenSubgroup.toSubgroup α) = 1) →
      α ∈ principalIdele.range ⊔
        idelesPowAt {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal} m ⊓
          idelesUnitOff {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal})
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m)
    (hf : ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0)
    (a : V.V) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a) := by
  -- Take local elements `ξ θ` of order one with Artin symbol `(S.φ θ)⁻¹`, and the idele
  -- `α` of order `e θ ≡ cyclotomicCharMod g * f θ` at `S.v θ`. The relations `hf` say that the
  -- Kummer characters of the `N`-units kill `α`, so for some `x` in `F` the idele `α / x` is an
  -- `m`-th power above `N` and a unit elsewhere.
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have κ_φ (x : ↥(unitsModule Q).H0) (hx : x.val ∈ sUnits N) (θ : ι × G ⧸ Q) :
      (κ x).val (S.φ θ) =
        cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨_, hx, x.prop⟩)
          θ.fst :=
    kummer_frob_liftToFixedField s hκ hb x hx θ
  choose ξ hξ_val hξ_art using fun θ : ι × G ⧸ Q ↦
    (S.isPlaceOver θ).exists_localArtin_eq_of_isFrob (Γ := Q) (g := (S.φ θ)⁻¹)
      (by simpa only [inv_inv] using (S.isFrob θ).left)
  let e (θ : ι × G ⧸ Q) : ℕ := (cyclotomicCharMod Ω m θ.snd.out * f θ).val
  let α : (𝔸f F)ˣ := ∏ θ, locIdele (S.v θ) (ξ θ) ^ e θ
  have hα (u : Set.unit {u : FinPlace F | ↑N ∈ u.asIdeal} F) :
      abelianLift (ofZModCocycle m (κ (ofBase Q Ω (.ofMul u.val)))) (artinMap Q α) = 1 := by
    simp [α, e, (S.isPlaceOver _).artinAt_eq_of_localArtin_eq (hξ_art _), ← toAdd_eq_zero,
      ← map_nsmul, ← map_sum,
      mul_comm (f _), mul_assoc, κ_φ (ofBase Q Ω (.ofMul u.val)) (ofBase_mem_sUnits.mpr u.prop), hf]
  obtain ⟨_, ⟨x, rfl⟩, β, ⟨h_pow, h_unit⟩, hβ⟩ := mem_sup.mp (h_idele α hα)
  obtain rfl : β = α / principalIdele x := eq_div_of_mul_eq'' hβ
  -- Off `N`, `x` has the valuations of `α`.
  have h_val : ∀ u : FinPlace F, ↑N ∉ u.asIdeal →
      ∏ θ, Valued.v ((locIdele (S.v θ) (ξ θ)).val u) ^ e θ = u.valuation F x := by
    simpa [α, idelesUnitOff, div_eq_one, Units.ext_iff, ideleAt] using h_unit
  have val_S (θ : ι × G ⧸ Q) : ((S.v θ).valuation F x.val).log = -e θ := by
    rw [← h_val _ (S.level_notMem θ), Fintype.prod_eq_single θ]
    · simp [hξ_val]
    · simp +contextual [S.v_injective.ne, eq_comm]
  -- So `x` is a local `m`-th power above `N` and a unit at the other primes outside the family.
  have hx_pow : ∀ u ∈ {u : FinPlace F | ↑N ∈ u.asIdeal},
      ideleAt u (principalIdele x) ∈ (powMonoidHom m).range :=
    fun u hu ↦ by simpa [α, hu.ne_of_notMem, S.level_notMem] using mem_iInf.1 h_pow ⟨u, hu⟩
  have hx_unit : ∀ u : FinPlace F, ↑N ∉ u.asIdeal → u ∉ Set.range S.v → u.valuation F x = 1 :=
    fun u hN h_new ↦ by simp [← h_val u hN, Ne.symm (h_new ⟨_, ·⟩)]
  exact s.exists_mem_trivialisedCocycles_of_valuation hγ h_triv hκ f a x hx_pow hx_unit val_S

/-- Power residue symbols `b` of the `N`-units of the field of `U` at the split primes of `s`, with
what they say about the values `z (γ i)` at tame generators `γ i` of the cocycles `z = P.snd` of
the pairs `P` trivialised above `N` and infinity. -/
structure IsLargeLevel.SplitPlaces.PowerResidueSymbols [Fintype ι] (γ : ι → G)
    (b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m) : Prop where
  /-- `ζ ^ b y i = s.φ i r / r` whenever `r ^ m = y`. -/
  rootPowHom_apply (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω) (hr : m • r = ↑y) (i : ι) :
    (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r
  /-- A trivialised cocycle that vanishes at every `γ i` vanishes on `U`. -/
  snd_eq_zero_of_forall_snd_eq_zero (P : (PlaceAboveLevel N → V) × (G → V))
    (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I) (h_zero : ∀ i : ι, P.snd (γ i) = 0)
    (g : G) (hg : g ∈ U) : P.snd g = 0
  /-- Each `N`-unit `y` gives the relation `∑ b (g y) i • g⁻¹ z (γ i) = 0`, over `i` and
  `g ∈ G / U`. -/
  sum_smul_eq_zero (P : (PlaceAboveLevel N → V) × (G → V))
    (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I) (y : ↥(fixedSUnits N U)) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0
  /-- Over a totally complex field of `U`, a solution `f` of the relations gives, for each `a`, a
  trivialised cocycle with `z (γ i) = ∑ g, g (f (i, g) • a)`. -/
  exists_mem_trivialisedCocycles
    (h_complex : IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup))
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m)
    (hf : ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0) (a : V.V) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a)

/-- Power residue reciprocity at split primes. Let `U` act trivially on the `ℤ/m`-module `V`, and
let `γ i` be tame generators of inertia at `s.valuationSubring i`. Then some power residue symbols
`b` have the properties of `New.IsLargeLevel.SplitPlaces.PowerResidueSymbols`. Cosets act on `V`
through their representatives `out`. The proof is by Kummer theory (`New.exists_kummer_chars`) and
Artin's law.

The Greenberg–Wiles bounds on cocycle counts in this development use this statement in place of
Poitou–Tate duality. -/
theorem IsLargeLevel.SplitPlaces.exists_powerResidueSymbols (γ : ι → G)
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    [Fintype ι] (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup) :
    ∃ b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m, s.PowerResidueSymbols (V := V) γ b := by
  -- Work over the fixed field `F` of `U`, which contains the `m`-th roots of unity, with the Kummer
  -- characters `κ x` of `U`. The relations are Artin's law for a symbol `(κ y, x)`
  -- (`sum_ord_smul_kummer_frob_eq_zero`); conversely a family `f` that satisfies them gives the
  -- orders of an idele that is principal up to powers and units.
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  -- `hκ`: `ζ ^ κ x q = q r / r` whenever `r ^ m = x`. `h_idele`: for `F` totally complex and a
  -- large set `T` of primes, an idele whose Artin symbol is killed by the `κ u` of all `T`-units
  -- `u` is principal times an idele that is an `m`-th power at `T` and a unit elsewhere.
  have h_cyc (q : Q) : cyclotomicCharMod Ω m q = 1 :=
    (liftToFixedField s).cyclotomicCharMod_eq_one q ⟨⟩
  obtain ⟨κ, hκ, h_idele⟩ := exists_kummer_chars (K := F) h_cyc
  -- The symbol `b y i` is the value of `κ y` at the Frobenius `s.φ i`.
  have h_fix (y : ↥(fixedSUnits N U)) : y.val ∈ (unitsModule Q).H0 :=
    (Submodule.mem_inf.mp y.prop).right
  let b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m :=
    .mk' (fun y i ↦ (κ ⟨y, h_fix y⟩).val ⟨s.φ i, (s.isFrob i).right⟩) fun y y' ↦ funext fun i ↦
      congrArg (fun c ↦ c.val ⟨s.φ i, (s.isFrob i).right⟩)
        (κ.map_add ⟨y, h_fix y⟩ ⟨y', h_fix y'⟩)
  have hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r :=
    fun y r hr i ↦ hκ _ r hr _
  refine ⟨b, hb, fun P hP ↦ snd_eq_zero_of_snd_generators_eq_zero s hγ h_triv hP,
    fun P hP ↦ sum_symbol_smul_snd_generators_eq_zero s hγ h_triv hκ hb hP, fun h_complex ↦ ?_⟩
  exact exists_mem_trivialisedCocycles_of_sum_symbol_mul_eq_zero s hγ h_triv hκ
    (fun α hα ↦ h_idele (finite_natCast_mem _) (s.principal_sup_idelesUnitOff F le_rfl)
      (fun u ↦ u.asIdeal.mem_of_dvd s.dvd_level.natCast) α hα) hb

/-- `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` as one conjunction: its clauses
(a)–(d) are the four fields of `New.IsLargeLevel.SplitPlaces.PowerResidueSymbols`, in order. Here
`s.φ i` is a Frobenius element in `U` at a place over the `i`-th split prime. A pair `P` is a map
`f` on the places of `Ω` above `N` and infinity together with a continuous `z = P.snd` vanishing on
`I`, with `g f(x) = f(g x) + z g`.

Clauses (c) and (d) are an explicit substitute for the Poitou–Tate duality behind the
Greenberg–Wiles formula, for modules fixed by `U` at auxiliary split primes, pairing trivialised
cocycles with `N`-units by power residue symbols. -/
lemma IsLargeLevel.SplitPlaces.power_residue_reciprocity (γ : ι → G)
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    [Fintype ι] (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup) :
    ∃ b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m,
      -- (a) `b y i` is the `m`-th power residue symbol of the `N`-unit `y` at the `i`-th prime
      (∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
        (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r) ∧
      (∀ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I,
        -- (b) on `U`, a trivialised cocycle that vanishes at all `γ i` is zero
        ((∀ i : ι, P.snd (γ i) = 0) → ∀ g ∈ U, P.snd g = 0) ∧
        -- (c) each `N`-unit `y` gives a relation between the values at the `γ i`
        ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
          b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0) ∧
      -- (d) over a totally complex field, a family `f` with these relations comes from a cocycle
      (IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup) →
        ∀ f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m,
          (∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
            b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0) →
          ∀ a : V.V, ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
            P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a)) := by
  obtain ⟨b, h_symbols⟩ := s.exists_powerResidueSymbols γ hγ h_triv
  exact ⟨b, h_symbols.rootPowHom_apply,
    fun P hP ↦ ⟨h_symbols.snd_eq_zero_of_forall_snd_eq_zero P hP, h_symbols.sum_smul_eq_zero P hP⟩,
    fun h_complex f hf a ↦ h_symbols.exists_mem_trivialisedCocycles h_complex f hf a⟩

end New

end GrhPort0

-- Lib.ClassField.GreenbergWiles.CocycleCounts
section GrhPort1

/-!
# Counts of trivialised Galois cocycles for projective modules and central scalars

We count trivialised cocycles (`New.DiscreteModule.trivialisedCocycles`) of the absolute Galois
group `G` of a number field `K` (`IsProGalois G K Ω`: `G` acts on `Ω` as its Galois group over `K`)
in a finite module `V`. A trivialised cocycle vanishes on `I` and carries a trivialisation at each
place of `Ω` (the algebraic closure of `ℚ`) above `N` and infinity. Here
`New.IsLargeLevel.SplitPlaces` is the data of finitely many places not dividing `N`, indexed by `ι`,
with Frobenius elements `s.φ i` in `U`. The set `I` is the union of the inertia groups above the
other places not dividing `N`.

## Main definitions and results

* `New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective`: for `V` killed by `l`,
  fixed by `U` and projective over `G ⧸ U` in Higman's sense, given `z`, `n` with `ρ(z) − n`
  injective on `V` and with `z • r − n • r` fixed by `U` for every unit `r` fixed by all `s.φ i`
  with `l • r` a `U`-fixed `N`-unit, at most `#V ^ (#ι + 1)` trivialised cocycles, with equality
  under further hypotheses.
* `New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_central`: let `K` be totally complex and `r ≠ 0`.
  Suppose some `z`, central modulo `U` and with `l`-adic cyclotomic character `1`, satisfies
  `V.FiniteKilledFixedInj (l ^ r) U z 1`. Suppose also that the Frobenii of the split places detect
  roots. Then `V` has at most `#V ^ (#ι + 1)` trivialised cocycles.

Notions from other files:
* `New.DiscreteModule.IsHigmanProjective`: Higman's criterion relative to Q of finite index: some
  additive τ : A → A has ∑ gτg⁻¹ = 1, summed over chosen representatives g of G/Q.
* `New.DiscreteModule.FiniteKilledFixedInj`: The G-module A is finite and killed by n, Q acts
  trivially on it, and ρ(z) − m is injective on it.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.

## Relation to the literature

An upper bound of the kind the Greenberg–Wiles formula gives when the dual Selmer group vanishes;
the hypothesis on the Frobenii `s.φ i` takes the place of that vanishing. Only this bound is proved
(with a case of equality for projective modules), under the hypothesis that `ρ(z) − n` is injective
on `V`; for modules that are not projective, `n = 1` and `z` is central modulo `U`. No local duality
is used: the dual Selmer group is replaced by linear relations among the values of a cocycle on tame
inertia at the split places.

Source: H. Darmon, F. Diamond, R. Taylor, Fermat's Last Theorem (1995; revised 2007), Thm 2.18–2.19;
A. Wiles, Ann. of Math. 141 (1995), Prop. 1.6; J. S. Milne, Arithmetic Duality Theorems, I 4.10,
5.1; L. Washington, Galois cohomology (1997), Thm 2.
-/

/-!
## The count for a projective module

`New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective` bounds the order of the group
of trivialised cocycles by `#V ^ (#ι + 1)`, with a case of equality, under further hypotheses on `V`
and `z` (`hV_fin`, `h_fix`).

The proof compares the group with the `G ⧸ U`-equivariant maps from (`N`-units) `× ℤ` to `V`. It
uses the reciprocity law `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity` and the unit
theorem `New.IsLargeLevel.dirichlet_fixedSUnits`.
-/

section ProjectiveCount

open NumberField Nat NeZero Fintype AddSubgroup Finset Submodule AddMonoidHom

attribute [local instance low] Fintype.ofFinite

/-- Let `β : A → B` and `f : A → V` be additive maps, where `B` and `V` are vector spaces over
`ZMod l`. If `f` vanishes wherever `β` does, then `f = v ∘ β` for a `ZMod l`-linear map `v`. -/
lemma New.IsLargeLevel.exists_linearMap_factor_of_ker_le {l : ℕ} [Fact l.Prime] {A B V : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup V] [Module (ZMod l) B] [Module (ZMod l) V]
    (β : A →+ B) (f : A →+ V) (h_ker_le : ∀ y : A, β y = 0 → f y = 0) :
    ∃ v : B →ₗ[ZMod l] V, ∀ y : A, v (β y) = f y := by
  -- `f` descends to the range of `β`, a subspace of `B`, and extends linearly from there.
  have h_vanish : β.rangeRestrict.ker ≤ f.ker := by
    simpa [ker_rangeRestrict, IsConcreteLE.le_iff] using h_ker_le
  let v₀ : β.range →+ V := liftOfSurjective _ β.rangeRestrict_surjective ⟨f, h_vanish⟩
  obtain ⟨v, hv⟩ := LinearMap.exists_extend (p := β.range.toZModSubmodule l) (v₀.toZModLinearMap l)
  refine ⟨v, fun y ↦ ?_⟩
  have h_eq : v (β y) = v₀ (β.rangeRestrict y) := LinearMap.congr_fun hv (β.rangeRestrict y)
  rw [h_eq]
  exact liftOfRightInverse_comp_apply ..

/-- Let `G` act on `Ω` (`New.Ω`, the algebraic closure of `ℚ`) as the Galois group over the number
field `K`. On a torsion element of (`N`-units of the fixed field of `U`) `× ℤ`, the element `z` acts
by a natural number that is congruent modulo `l` to the cyclotomic character of `z`. -/
lemma New.IsLargeLevel.exists_act_torsion_eq_nsmul {G : Type} [Group G] [TopologicalSpace G]
    [MulSemiringAction G Ω] {K : Type} [Field K] [EmbeddedNumberField K] [IsProGalois G K Ω] (l : ℕ)
    [NeZero l] {N : ℕ} {U : OpenNormalSubgroup G} (z : G) {y : fixedSUnits N U × ℤ}
    (hy : y ∈ torsion ℤ (fixedSUnits N U × ℤ)) :
    ∃ a : ℕ, (cyclotomicCharMod Ω l z).val = a ∧
      ((fixedSUnitsRep N U).prod (Representation.trivial ℤ (G ⧸ (U.toOpenSubgroup : Subgroup G)) ℤ))
        z y = a • y := by
  -- If `k • y = 0`, take the value of the cyclotomic character modulo `l * k`.
  obtain ⟨k, hk, hky⟩ := (torsion_int.le hy).exists_nsmul_eq_zero
  have hk_ne_zero : NeZero k := of_pos hk
  have hy₂ : y.2 = 0 := by simpa [hk.ne'] using congr_arg Prod.snd hky
  refine ⟨(cyclotomicCharMod Ω (l * k) z).val.val,
    cyclotomicCharMod_eq_of_dvd ⟨k, rfl⟩ zmod_eq_natCast_val, ?_⟩
  ext
  · -- The unit is a root of unity of order dividing `l * k`.
    refine smul_eq_pow_cyclotomicCharMod z ?_
    simpa [pow_mul'] using
      congr_arg (fun p : fixedSUnits N U × ℤ ↦ (p.1.val.toMul.val : Ω) ^ l) hky
  · simp [hy₂]

/-- Averaging with a Higman trace. Let `W` represent the finite group `Δ` on `V`, and let the
additive `τ : V → V` satisfy `∑ δ, δ (τ (δ⁻¹ a)) = a`. Let `F : X → V` on a `Δ`-set `X`, and let
`g (F x) = F (g • x) + c` for all `x`. Then `g` moves the average `∑ δ, δ (τ (δ⁻¹ (F (δ • x₀))))`
by `c`. -/
lemma Representation.apply_sum_trace_eq_add {Δ X V : Type} [Group Δ] [Fintype Δ] [MulAction Δ X]
    [AddCommGroup V] (W : Representation ℤ Δ V) (τ : V →+ V)
    (hτ : ∀ a : V, ∑ δ : Δ, W δ (τ (W δ⁻¹ a)) = a) (F : X → V) (x₀ : X) (g : Δ) (c : V)
    (hF : ∀ x : X, W g (F x) = F (g • x) + c) :
    W g (∑ δ : Δ, W δ (τ (W δ⁻¹ (F (δ • x₀))))) = ∑ δ : Δ, W δ (τ (W δ⁻¹ (F (δ • x₀)))) + c := by
  -- Reindex the sum by `δ ↦ g * δ`.
  have h_shift (δ : Δ) : W g (W δ (τ (W δ⁻¹ (F (δ • x₀))))) =
      W (g * δ) (τ (W (g * δ)⁻¹ (F ((g * δ) • x₀)))) + W (g * δ) (τ (W (g * δ)⁻¹ c)) := by
    simp [← map_add, ← hF, mul_smul]
  calc W g (∑ δ : Δ, W δ (τ (W δ⁻¹ (F (δ • x₀)))))
      = ∑ δ : Δ, W g (W δ (τ (W δ⁻¹ (F (δ • x₀))))) := map_sum ..
    _ = ∑ δ : Δ, (W δ (τ (W δ⁻¹ (F (δ • x₀)))) + W δ (τ (W δ⁻¹ c))) :=
      sum_equiv (.mulLeft g) _ _ h_shift
    _ = _ := by simp [sum_add_distrib, hτ]

section SymbolMaps

namespace New.IsLargeLevel

/-- Let `b y i` be the `l`-th power residue symbol of the `N`-unit `y` of the field of `U` at the
Frobenius `frob i`: `ζ ^ b y i = frob i r / r` whenever `r ^ l = y`, for the root of unity `ζ` of
`New.rootPowHom`. Let `U` fix `z r / r ^ n` whenever `r ^ l` is such an `N`-unit and every
`frob i` fixes `r` (written additively in `New.DiscreteUnits Ω`). If all symbols of
`y` vanish, then `z y / y ^ n` is the `l`-th power of an `N`-unit. -/
private lemma exists_act_sub_nsmul_eq_nsmul_of_symbol_eq_zero {G K : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] {l N : ℕ} [Fact l.Prime] {U : OpenNormalSubgroup G} {ι : Type}
    (frob : ι → G) (b : fixedSUnits N U →+ ι → ZMod l)
    (hb : ∀ (y : fixedSUnits N U) (r : DiscreteUnits Ω), l • r = ↑y → ∀ i : ι,
      (rootPowHom Ω l).val (b y i) = unitsRep (frob i) r - r)
    {z : G} {n : ℕ}
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (frob i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0)
    (y : fixedSUnits N U) (hy : ∀ i : ι, b y i = 0) :
    ∃ c : fixedSUnits N U, fixedSUnitsRep N U z y - n • y = l • c := by
  obtain ⟨y, hyE⟩ := y
  obtain ⟨w, rfl⟩ := y.exists_nsmul (ne l)
  -- The `l`-th root `w` is fixed by every `frob i`, as the symbols vanish.
  have h_frob (i : ι) : unitsRep (frob i) w = w :=
    sub_eq_zero.mp (by simpa [hy i] using (hb ⟨l • w, hyE⟩ w rfl i).symm)
  -- So `c = z w - n • w` is an `N`-unit of the field of `U`, and `z y - n • y = l • c`.
  have h_mul :
      l • (unitsRep z w - n • w) =
        ↑(fixedSUnitsRep N U z ⟨_, hyE⟩ - n • (⟨_, hyE⟩ : fixedSUnits N U)) := by
    rw [smul_sub, ← map_nsmul, smul_comm]
    rfl
  exact ⟨⟨unitsRep z w - n • w, mem_sUnits_of_nsmul_mem h_mul, h_fix w hyE h_frob⟩,
    (Subtype.ext h_mul).symm⟩

/-- The equivariant maps given by power residue symbols. For `a : ι → V` and `c` fixed by `G` (in
the kernel of the coboundary map `coboundaryMap V.ρ`), the map from (`N`-units) `× ℤ` to `V` given
by `(y, k) ↦ ∑ (i, δ), b (δ y) i • δ⁻¹ (a i) + k • c` is `G ⧸ U`-equivariant, where `W` is the
action of `G ⧸ U` on `V`. -/
private noncomputable def symbolIntertwiningMap {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] [NeZero N] {ι : Type} [Fintype ι]
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (b : fixedSUnits N U →+ ι → ZMod l) :
    (ι → V) × (coboundaryMap V.ρ).toAddMonoidHom.ker →+
      ((fixedSUnitsRep N U).prod
        (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)).IntertwiningMap W :=
  let β : fixedSUnits N U →+ ι × (G ⧸ U.toOpenSubgroup.toSubgroup) → ZMod l :=
    mk' (fun y (i, δ) ↦ b (fixedSUnitsRep N U δ y) i) (by simp [funext_iff])
  mk' (fun (a, c) ↦
      ⟨.coprod (∑ θ : ι × G ⧸ (U.toOpenSubgroup : Subgroup G),
        .smulRight (.proj θ ∘ₗ β.toIntLinearMap) (W θ.2⁻¹ (a θ.1))) (.smulRight .id c),
        fun δ ↦ by
          -- equivariance: on units shift the index by `δ`; on `ℤ` use that `c` is fixed
          have hc_fixed (g : G) : (c : V) = W g c :=
            (eq_of_sub_eq_zero (congrFun c.prop g)).symm.trans (congrFun (hW g) c)
          ext y
          · simpa [β, ZMod.map_smul] using sum_equiv (.prodCongr 1 (.mulRight δ)) _ _ (by simp)
          · simpa using δ.ind' hc_fixed⟩)
    fun _ _ ↦ by ext <;> simp [sum_add_distrib]

/-- Let `W` be the action of `G ⧸ U` on `V` (that is, `V.ρ g = W g`), let `l` kill `V`, and let
`z - n` be injective on `V`. Let `τ` be a Higman trace: `∑ δ, δ (τ (δ⁻¹ a)) = a`. Let `b` and
`h_fix` be as in `exists_act_sub_nsmul_eq_nsmul_of_symbol_eq_zero`. Then every `G ⧸ U`-equivariant
`x` from (`N`-units) `× ℤ` to `V` is given by symbols: it lies in the range of
`symbolIntertwiningMap W hW b`. -/
private lemma mem_range_symbolIntertwiningMap {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] [NeZero N] {ι : Type} [Fintype ι]
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (h_tors : ∀ a : V, l • a = 0) {z : G} {n : ℕ} (h_inj_sub : Function.Injective ⇑(V.ρ z - n))
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), W δ (τ (W δ⁻¹ a)) = a)
    (frob : ι → G) (b : fixedSUnits N U →+ ι → ZMod l)
    (hb : ∀ (y : fixedSUnits N U) (r : DiscreteUnits Ω), l • r = ↑y → ∀ i : ι,
      (rootPowHom Ω l).val (b y i) = unitsRep (frob i) r - r)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (frob i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0)
    (x : ((fixedSUnitsRep N U).prod
      (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)).IntertwiningMap W) :
    x ∈ (symbolIntertwiningMap W hW b).range := by
  classical
  let ρ : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) (fixedSUnits N U × ℤ) :=
    (fixedSUnitsRep N U).prod (.trivial _ _ ℤ)
  let β : fixedSUnits N U →+ ι × (G ⧸ U.toOpenSubgroup.toSubgroup) → ZMod l :=
    mk' (fun y (i, δ) ↦ b (fixedSUnitsRep N U δ y) i) (by simp [funext_iff])
  -- `x` kills every unit `y` whose symbols `β y` vanish.
  have h_kill (y : fixedSUnits N U) (hy : β y = 0) : x (y, 0) = 0 := by
    -- The symbols of `y` vanish, so `z y - n • y = l • c` for an `N`-unit `c`.
    have hy_symbol (i : ι) : b y i = 0 := by simpa [β] using congr_fun hy (i, 1)
    obtain ⟨c, hc⟩ := exists_act_sub_nsmul_eq_nsmul_of_symbol_eq_zero frob b hb h_fix y hy_symbol
    have hc_pair : ρ z (y, 0) - n • (y, 0) = l • (c, 0) := Prod.ext hc (by simp [ρ])
    -- As `l` kills `V`, `z - n` kills the value of `x`.
    have h_zero : W z (x (y, 0)) - n • x (y, 0) = 0 := by
      rw [← x.isIntertwining, ← map_nsmul, ← map_sub, hc_pair, map_nsmul, h_tors]
    exact (injective_iff_map_eq_zero _).mp h_inj_sub _ (by simpa [hW] using h_zero)
  -- Write `x (y, 0) = v (β y)` with `v` linear, then average `v` with `τ`.
  obtain ⟨v, hv⟩ : ∃ v : _ →ₗ[ZMod l] V, ∀ y, v (β y) = x (y, 0) :=
    exists_linearMap_factor_of_ker_le β (x.toAddMonoidHom.comp (inl (fixedSUnits N U) ℤ)) h_kill
  -- `x (0, 1)` is fixed by `G`.
  refine ⟨(fun i ↦ ∑ δ, W δ (τ (v (Pi.single (i, δ) 1))),
    ⟨x (0, 1), by simp [funext_iff, coboundaryMap, hW, ← x.isIntertwining]⟩), ?_⟩
  ext y
  swap
  · simp [symbolIntertwiningMap]
  suffices h_coords :
      ∑ θ, β y θ • ∑ g, W θ.2⁻¹ (W g (τ (v (Pi.single (θ.1, g) 1)))) = x (y, 0) by
    simpa [symbolIntertwiningMap, β] using h_coords
  -- Expand `x (y, 0) = ∑ δ, δ (τ (v (β (δ⁻¹ y))))` in coordinates; the two sums match under
  -- `((i, δ), g) ↦ (δ⁻¹ * g, i, g)`.
  rw [← hτ (x _)]
  suffices h_reindex :
      ∑ p : (ι × (G ⧸ U.toOpenSubgroup.toSubgroup)) × (G ⧸ U.toOpenSubgroup.toSubgroup),
        β y p.1 • W p.1.2⁻¹ (W p.2 (τ (v (Pi.single (p.1.1, p.2) 1)))) =
      ∑ q : (G ⧸ U.toOpenSubgroup.toSubgroup) × (ι × (G ⧸ U.toOpenSubgroup.toSubgroup)),
        β (fixedSUnitsRep N U q.1⁻¹ y) q.2 • W q.1 (τ (v (Pi.single q.2 1))) by
    simpa [↓← x.isIntertwining, congrArg v (pi_eq_sum_univ' (β _)), ZMod.map_smul,
      ← sum_product', smul_sum, ← hv] using h_reindex
  refine sum_nbij' (fun ((i, δ), g) ↦ (δ⁻¹ * g, i, g)) (fun (δ, i, g) ↦ ((i, g / δ), g))
    ?_ ?_ ?_ ?_ ?_ <;> simp [β]

/-- Let `l` kill `V`, let `z - n` be injective on `V`, and let `z` raise the `l`-th roots of unity
in `Ω` (`New.Ω`, the algebraic closure of `ℚ`) to the power `n`. Then every `ℤ`-linear `x` from
(`N`-units) `× ℤ` to `V` that commutes with `z` kills the torsion. -/
private lemma torsion_le_ker_of_map_act_eq {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] {z : G} {n : ℕ}
    (h_inj_sub : Function.Injective ⇑(V.ρ z - n)) (h_cyc : (cyclotomicCharMod Ω l z).val = n)
    (x : fixedSUnits N U × ℤ →ₗ[ℤ] V)
    (hx : ∀ y : fixedSUnits N U × ℤ, x (((fixedSUnitsRep N U).prod
      (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)) z y) = V.ρ z (x y)) :
    torsion ℤ (fixedSUnits N U × ℤ) ≤ LinearMap.ker x := by
  -- `z` acts on a torsion element `y` by an integer `a = n` modulo `l`, so `z - n` kills `x y`.
  intro y hy
  obtain ⟨a, ha, h_act⟩ := exists_act_torsion_eq_nsmul l z hy
  have h_na : (n : ZMod l) = a := h_cyc.symm.trans ha
  have h_eigen : V.ρ z (x y) = n • x y := calc
    V.ρ z (x y) = x (a • y) := by rw [← hx, h_act]
    _ = n • x y := by rw [map_nsmul, ← cast_smul_eq_nsmul (ZMod l), ← h_na, cast_smul_eq_nsmul]
  exact (injective_iff_map_eq_zero _).mp h_inj_sub _ (by simp [h_eigen])

/-- The converse of reciprocity on the kernel of `symbolIntertwiningMap`. Let `W` be the action of
`G ⧸ U` on `V`, let `τ` be a Higman trace, and let `h_conv` say that a family `f` satisfying the
symbol relations gives, for each `a : V`, a trivialised cocycle with value `∑ δ, δ (f (i, δ) • a)`
at each `γ i`. If `(a, c)` lies in the kernel, then `c = 0` and some trivialised cocycle takes the
value `a i` at each `γ i`. -/
private lemma exists_mem_trivialisedCocycles_of_mem_ker {G K R : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G}
    {U : OpenNormalSubgroup G} [Module (ZMod l) V] [NeZero N] [Finite V] {ι : Type}
    [Fintype ι] {I : Set G}
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), W δ (τ (W δ⁻¹ a)) = a)
    (b : fixedSUnits N U →+ ι → ZMod l) (γ : ι → G)
    (h_conv : ∀ f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod l,
      (∀ y : fixedSUnits N U, ∑ θ : ι × G ⧸ (U.toOpenSubgroup : Subgroup G),
        b (fixedSUnitsRep N U θ.2 y) θ.1 * f θ = 0) →
      ∀ a : V, ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I,
        ∀ i : ι, P.2 (γ i) = ∑ δ : G ⧸ U.toOpenSubgroup.toSubgroup, V.ρ δ.out (f (i, δ) • a))
    {a : ι → V} {c : (coboundaryMap V.ρ).toAddMonoidHom.ker}
    (h_ker : (a, c) ∈ (symbolIntertwiningMap W hW b).ker) :
    c = 0 ∧ ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι, P.2 (γ i) = a i := by
  have h_zero : symbolIntertwiningMap W hW b (a, c) = 0 := AddMonoidHom.mem_ker.mp h_ker
  have hc : c = 0 := by simpa [symbolIntertwiningMap] using DFunLike.congr_fun h_zero (0, 1)
  refine ⟨hc, ?_⟩
  -- Each coordinate of `τ (δ⁻¹ (a i))` in a basis kills the symbols; the converse of reciprocity
  -- gives cocycles `P k`, to be added up.
  let basis := Module.finBasis (ZMod l) V
  have h_coord (k : Fin _) (y : fixedSUnits N U) :
      ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
        b (fixedSUnitsRep N U θ.2 y) θ.1 * basis.repr (τ (W θ.2⁻¹ (a θ.1))) k = 0 := by
    simpa [symbolIntertwiningMap, ZMod.map_smul] using
      congr_arg (fun v ↦ basis.repr (τ v) k) (DFunLike.congr_fun h_zero (y, 0))
  have h_cocycles (k : Fin _) : ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.2 (γ i) = ∑ δ : G ⧸ U.toOpenSubgroup.toSubgroup,
        V.ρ δ.out (basis.repr (τ (W δ⁻¹ (a i))) k • basis k) :=
    h_conv _ (h_coord k) (basis k)
  choose P hP h_val using h_cocycles
  refine ⟨∑ k, P k, sum_mem fun k _ ↦ hP k, fun i ↦ ?_⟩
  -- Interchange the sums, expand in the basis, and use the trace identity for `a i`.
  have h_expand (δ : G ⧸ U.toOpenSubgroup.toSubgroup) :
      ∑ k, V.ρ δ.out (basis.repr (τ (W δ⁻¹ (a i))) k • basis k) = W δ (τ (W δ⁻¹ (a i))) := by
    simp [← map_sum, hW]
  simpa [Prod.snd_sum, h_val, sum_comm (γ := Fin _), h_expand] using hτ (a i)

end New.IsLargeLevel

end SymbolMaps

/-- Counting along `r : T → J` and a surjection `p` from `ker r` onto `D`:
`#T = #(ker p) * #D * #(range r)`. -/
lemma AddMonoidHom.card_eq_card_ker_mul_card_mul_card_range {T J D : Type} [AddCommGroup T]
    [AddCommGroup J] [AddCommGroup D] (r : T →+ J) (p : r.ker →+ D) (hp : p.range = ⊤) :
    Nat.card T = Nat.card p.ker * Nat.card D * Nat.card r.range := by
  rw [← r.ker.card_mul_index, ← p.ker.card_mul_index, index_ker, index_ker, hp, card_top]

/-- Counting along `d : A → B` and a surjection `j` from `(ι → A) × ker d` onto `H`:
`#A ^ (#ι + 1) = #H * #(range d) * #(ker j)`. -/
lemma AddMonoidHom.card_pow_succ_eq_card_mul_card_range_mul_card_ker {ι A B H : Type} [Fintype ι]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup H] (d : A →+ B) (j : (ι → A) × d.ker →+ H)
    (hj : Function.Surjective j) :
    Nat.card A ^ (Fintype.card ι + 1) = Nat.card H * Nat.card d.range * Nat.card j.ker := by
  rw [pow_succ, ← card_eq_fintype_card, ← Nat.card_fun, ← d.ker.card_mul_index, ← mul_assoc,
    ← Nat.card_prod, ← j.ker.card_mul_index, index_ker, index_ker, j.range_eq_top.mpr hj,
    card_top, mul_rotate]

/-- Count of the trivialised cocycles, for split places indexed by `ι`. Let `V` be finite, killed by
the prime `l`, fixed by `U`, Higman-projective over `G ⧸ U`, with `z - n` injective; let `U` fix
`z r / r ^ n` whenever `r ^ l` is an `N`-unit fixed by `U` and every `s.φ i` fixes `r`. (a) There
are between one and `#V ^ (#ι + 1)` of them. (b) Exactly `#V ^ (#ι + 1)` if `z` raises the `l`-th
roots of unity to the power `n` and `K` is totally complex. Trivialised cocycles are pairs of `f` on
the places of Ω over `N` and ∞ and a continuous `c : G → V` zero on `I`, with
`g f(x) = f(gx) + c(g)`. `I` is inertia above the primes prime to `N` other than the split `v i`,
and `s.φ i ∈ U` are Frobenii at them. -/
lemma New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective {G K R ι : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G}
    {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι) [Fintype ι] {z : G} {n : ℕ}
    (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U → (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :
    -- (a) the trivialised cocycles are finitely many, at most `#V ^ (#ι + 1)`
    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) ∧
    -- (b) exactly that many if `z` acts on `l`-th roots of unity by `n` and `K` is totally complex
    ((cyclotomicCharMod Ω l z).val = n → IsTotallyComplex K →
      Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) =
        Nat.card V ^ (Fintype.card ι + 1)) := by
  classical
  -- Write `Δ = G ⧸ U` and `H` for the `Δ`-maps from (`N`-units) `× ℤ` to `V`. We count both sides
  -- along the maps `r`, `p`, `j`, `d` below: with `H₀ ≤ H` the maps that kill torsion,
  -- `#trivialisedCocycles = #H₀ * #range d * #range r`,
  -- `#V ^ (#ι + 1) = #H * #range d * #ker j`,
  -- and `range r ≤ ker j`. Under the two extra hypotheses both inclusions are equalities.
  --
  -- Dirichlet: independent equivariant real forms `Λ` on (`N`-units) `× ℤ`, one for each
  -- `U`-orbit of places; the rank is at most the number of orbits.
  obtain ⟨h_units_fg, Λ, hΛ, h_indep, h_rank⟩ := dirichlet_fixedSUnits G N U
  obtain ⟨hV_finite, h_tors, h_triv, h_inj⟩ := hV_fin
  obtain ⟨τ, hτ_out⟩ := hV_proj
  have hV_module : Module (ZMod l) V := AddCommGroup.zmodModule h_tors
  -- `γ i` is an element of inertia above `s.v i` that multiplies an `l`-th root of a uniformiser
  -- by the fixed primitive `l`-th root of unity.
  choose γ hγ using fun i ↦ exists_isTameGeneratorFor G l (s.isPlaceOver i)
  -- Reciprocity. `hβ₀`: `β₀ y i` is the power residue symbol of the unit `y` at `s.φ i`.
  -- `h_rel`: a trivialised cocycle that vanishes at all `γ i` vanishes on `U`, and its values at
  -- the `γ i` satisfy one linear relation for each `y`. `h_conv`: the converse of the latter.
  obtain ⟨β₀, hβ₀, h_rel, h_conv⟩ := s.power_residue_reciprocity γ hγ h_triv
  let W : Representation ℤ (G ⧸ U.1.1) V :=
    QuotientGroup.lift _ (actionRep ℤ V V.ρ) fun g hg ↦ LinearMap.ext (h_triv g hg)
  have hW (g : G) : ⇑(V.ρ g) = W g := rfl
  have hτ (a : V) : ∑ δ, W δ (τ (W δ⁻¹ a)) = a := by simpa [hW] using hτ_out a
  let ρ : Representation ℤ (G ⧸ U.1.1) (fixedSUnits N U × ℤ) :=
    (fixedSUnitsRep N U).prod (.trivial _ _ ℤ)
  -- `d a` is the coboundary `g ↦ g a - a`.
  let d : V →+ G → V := (coboundaryMap V.ρ).toAddMonoidHom
  -- `j (a, c)`, for `c` fixed by `G`, sends `(y, k)` to `∑ β₀ (δ y) i • δ⁻¹ (a i) + k • c`.
  let j : (ι → V) × d.ker →+ ρ.IntertwiningMap W := symbolIntertwiningMap W hW β₀
  -- `r` evaluates a trivialised cocycle at the `γ i`; by reciprocity the values lie in `ker j`.
  let r : V.trivialisedCocycles (PlaceAboveLevel N) I →+ j.ker :=
    mk' (fun P ↦ ⟨(P.1.2 ∘ γ, 0), by
        have h_symbols (y : fixedSUnits N U) :
            ∑ θ : ι × G ⧸ U.1.1,
              β₀ (fixedSUnitsRep N U θ.2 y) θ.1 • W θ.2⁻¹ (P.1.2 (γ θ.1)) = 0 := by
          simpa [hW] using (h_rel _ P.2).2 y
        ext <;> simp [j, symbolIntertwiningMap, h_symbols]⟩)
      fun _ _ ↦ by ext <;> simp
  -- In `ker r` the cocycle vanishes on `U`, so the trivialisation descends to `U`-orbits.
  let f (P : r.ker) : MulAction.orbitRel.Quotient U.1.1 (PlaceAboveLevel N) → V :=
    Quotient.lift P.1.1.1 fun _ x ⟨g, hg⟩ ↦ by
      have h_gamma (i : ι) : P.1.1.2 (γ i) = 0 :=
        congrArg (fun q : j.ker ↦ q.1.1 i) P.2
      have h_zero : ∀ g ∈ U, P.1.1.2 g = 0 := (h_rel _ P.1.2).1 h_gamma
      simpa [← hg, h_triv, h_zero] using! (P.1.2.2.1 g x).symm
  have hf (P : r.ker) (g : G) (x : MulAction.orbitRel.Quotient U.1.1 (PlaceAboveLevel N)) :
      W g (f P x) = f P ((g : G ⧸ U.1.1) • x) + P.1.1.2 g :=
    x.ind' (P.1.2.2.1 g)
  -- There the cocycle is a coboundary: average `f P` with `τ` along the orbit of `x₀`.
  have h_cob (P : r.ker) : P.1.1.2 ∈ d.range := by
    let x₀ : PlaceAboveLevel N := Classical.arbitrary _
    exact ⟨∑ δ, W δ (τ (W δ⁻¹ (f P (δ • ⟦x₀⟧)))), funext fun g ↦
      sub_eq_of_eq_add' (W.apply_sum_trace_eq_add τ hτ (f P) ⟦x₀⟧ g (P.1.1.2 g) (hf P g))⟩
  let p : r.ker →+ d.range := mk' (fun P ↦ ⟨P.1.1.2, h_cob P⟩) (by tauto)
  -- `j` is onto: every equivariant `x` is given by the symbols.
  have h_onto : Function.Surjective j :=
    mem_range_symbolIntertwiningMap W hW h_tors h_inj τ hτ s.φ β₀ hβ₀ h_fix
  have h_finite_maps : Finite (ρ.IntertwiningMap W) := .of_surjective j h_onto
  -- `ker p` consists of the equivariant functions on the `U`-orbits of places; by Dirichlet's
  -- theorem and `card_hom_lattice_eq_card_equivariant` there are as many as maps in `H₀`, those
  -- that kill torsion.
  let H₀ := {x : ρ.IntertwiningMap W // torsion ℤ (fixedSUnits N U × ℤ) ≤ LinearMap.ker x.1}
  have h_ker_p : Nat.card H₀ = Nat.card p.ker := by
    rw [card_hom_lattice_eq_card_equivariant l hτ hΛ h_indep h_rank]
    exact card_congr
      { toFun F := ⟨⟨⟨⟨(F.1 ⟦·⟧), 0⟩, by fun_prop,
          fun g x ↦ by simpa [hW] using! (F.2 g ⟦x⟧).symm, by simp⟩, rfl⟩, rfl⟩
        invFun P := ⟨f P, fun δ ↦ δ.ind' (by simp [hf, Subtype.mk.inj P.2])⟩
        left_inv F := Subtype.ext (funext fun x ↦ x.inductionOn fun _ ↦ rfl)
        right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, rfl⟩ ↦ rfl }
  -- `p` is onto: the constant function `a` trivialises the coboundary of `a`.
  have h_range_p : p.range = ⊤ := by
    refine p.range_eq_top.mpr fun ⟨_cocycle, a, ha⟩ ↦
      ⟨⟨⟨(fun _ ↦ a, (V.ρ · a - a)), by fun_prop, ?_⟩, ?_⟩, Subtype.ext ha⟩
    · simp +contextual [h_triv _ (s.mem_and_conj_mem ..).1]
    · simp [Subtype.ext_iff, funext_iff, r, h_triv, s.decompGroup_le (s.isPlaceOver _) (hγ _).1.1]
  have h_left : Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) =
      Nat.card H₀ * Nat.card d.range * Nat.card r.range := by
    rw [h_ker_p, r.card_eq_card_ker_mul_card_mul_card_range p h_range_p]
  have h_right : Nat.card V ^ (card ι + 1) =
      Nat.card (ρ.IntertwiningMap W) * Nat.card d.range * Nat.card j.ker :=
    d.card_pow_succ_eq_card_mul_card_range_mul_card_ker j h_onto
  rw [DiscreteModule.HasFewCocycles, h_left, h_right]
  refine ⟨⟨?_, ?_⟩, fun h_cyc _ ↦ ?_⟩
  · have h_nonempty : Nonempty H₀ := ⟨0, by simp⟩
    exact mul_pos (mul_pos card_pos card_pos) card_pos
  · grw [r.range.card_le_card_addGroup, Finite.card_subtype_le]
  -- Equality, first part: every `x` kills torsion, since `z` acts on a torsion element `y` by an
  -- integer `a = n` modulo `l`, so that `z - n` kills `x y`.
  have h_torsion (x : ρ.IntertwiningMap W) : torsion ℤ _ ≤ LinearMap.ker x.1 :=
    torsion_le_ker_of_map_act_eq h_inj h_cyc x.1 fun y ↦
      (Representation.IntertwiningMap.isIntertwining _ _ x z y).trans (congrFun (hW z) (x y)).symm
  -- Second part: `r` is onto, by the converse of reciprocity.
  have h_range_r : r.range = ⊤ := by
    refine r.range_eq_top.mpr fun ⟨⟨a, c⟩, h_ker⟩ ↦ ?_
    obtain ⟨rfl, P, hP, hPγ⟩ := exists_mem_trivialisedCocycles_of_mem_ker W hW τ hτ β₀ γ
      (h_conv (isTotallyComplex_of_algebra K _)) h_ker
    exact ⟨⟨P, hP⟩, Subtype.ext (Prod.ext (funext hPγ) rfl)⟩
  rw [h_range_r, card_top, Nat.card_congr (.subtypeUnivEquiv h_torsion)]

/-- Under the hypotheses of `card_trivialised_of_isHigmanProjective`, there are between one and
`#V ^ (#ι + 1)` trivialised cocycles. -/
lemma New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_isHigmanProjective {G K R ι : Type} [Group G]
    [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G}
    {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι) [Fintype ι] {z : G} {n : ℕ}
    (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U →
      (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :
    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) :=
  (s.card_trivialised_of_isHigmanProjective hV_fin hV_proj h_fix).left

/-- Under the hypotheses of `card_trivialised_of_isHigmanProjective`, if `K` is totally complex and
`z` raises the `l`-th roots of unity to the power `n`, there are exactly `#V ^ (#ι + 1)`
trivialised cocycles. -/
lemma New.IsLargeLevel.SplitPlaces.card_trivialisedCocycles_eq_of_isHigmanProjective
    {G K R ι : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
    [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {l N : ℕ} [Fact l.Prime] [NeZero N]
    {V : DiscreteModule R G} {I : Set G} {U : OpenNormalSubgroup G} (s : SplitPlaces l N I U ι)
    [Fintype ι] {z : G} {n : ℕ} (hV_fin : V.FiniteKilledFixedInj l U z n)
    (hV_proj : V.IsHigmanProjective U.toOpenSubgroup.toSubgroup)
    (h_fix : ∀ r : DiscreteUnits Ω, l • r ∈ fixedSUnits N U →
      (∀ i : ι, unitsRep (s.φ i) r = r) →
      unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0)
    [IsTotallyComplex K] (hz : (cyclotomicCharMod Ω l z).val = n) :
    Nat.card (V.trivialisedCocycles (PlaceAboveLevel N) I) = Nat.card V ^ (Fintype.card ι + 1) :=
  (s.card_trivialised_of_isHigmanProjective hV_fin hV_proj h_fix).right hz inferInstance

end ProjectiveCount

/-! ## The count for modules with a central scalar -/

section GreenbergWilesBound

open NumberField Function Set Nat New.DiscreteModule trivialisedCocycles Quotient Subgroup
  commutatorElement

attribute [local instance low] Fintype.ofFinite

/-- Let the Frobenii detect the roots of units (`U` fixes every `x` that all `s.φ i` fix with
`m • x` an `N`-unit fixed by `U`), and let `z` be central modulo `U` and fix the `l`-th roots of
unity, `l ∣ m`. If `l • x` is an `N`-unit fixed by `U` and the Frobenii fix `x`, then every `g` that
fixes `l • x` fixes `z x - x`. -/
lemma New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots {K ι : Type} [Field K]
    [EmbeddedNumberField K] {l m N : ℕ} [NeZero l] [NeZero m] {I : Set Gal(Ω/K)}
    {U : OpenNormalSubgroup Gal(Ω/K)} (s : SplitPlaces (G := Gal(Ω/K)) (K := K) m N I U ι)
    (hlm : l ∣ m) (hdetect : s.FrobeniiDetectRoots) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).val = (1 : ℕ)) (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U)
    (x : DiscreteUnits Ω) (hx : l • x ∈ fixedSUnits N U) (hφ : ∀ i : ι, unitsRep (s.φ i) x = x)
    (g : Gal(Ω/K)) (hg : unitsRep g (l • x) = l • x) :
    unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x := by
  -- `U` fixes `x`, so `g` and `z` commute on `x`, and `z` fixes the `l`-torsion element `g x - x`.
  obtain ⟨q, rfl⟩ := hlm
  have hU : ∀ k ∈ U, unitsRep k x = x :=
    hdetect x (by simpa [mul_nsmul] using nsmul_mem hx q) hφ
  have hswap : unitsRep g (unitsRep z x) = unitsRep z (unitsRep g x) := by
    -- Apply `z * g` to the fact that the commutator `⁅z, (g * z)⁻¹⁆ ∈ U` fixes `x`.
    have hcomm : unitsRep ⁅z, (g * z)⁻¹⁆ x = x := hU _ (hcentral (g * z)⁻¹)
    simpa [commutatorElement_def] using congrArg (unitsRep (z * g)) hcomm
  have htors : l • (unitsRep g x - x) = 0 := by rw [smul_sub, ← map_nsmul, hg, sub_self]
  have hz_fix : unitsRep z (unitsRep g x - x) = unitsRep g x - x := by
    simpa using cyclotomicCharMod_eq_iff_unitsRep.mp hz htors
  rw [map_sub] at hz_fix
  linear_combination (norm := (simp; abel)) hswap + hz_fix

/-- The exact count over an open subgroup `B` of `G = Gal(Ω/K)` that contains `U` and `z`. Let `K`
be totally complex, let `S` be split places for `l`, and let `z` fix the `l`-th roots of unity.
Suppose (`hfix`) that for every `x` fixed by the Frobenii `S.φ i` with `l • x` an `N`-unit fixed
by `U`, every `g` fixing `l • x` fixes `z x - x`. Let `U ≤ Q` in `B`, with `Q` fixing the `l`-th
roots of unity, and let `W` be a `B`-module that is finite, killed by `l`, fixed by `Q`, with
`z - 1` injective, and projective over `B/Q` in Higman's sense. Then `W` has exactly
`#W ^ (#(ι × G/B) + 1)` trivialised cocycles. -/
private lemma New.IsLargeLevel.SplitPlaces.card_trivialised_restrict_of_isHigmanProjective
    {K R ι : Type} [Field K] [EmbeddedNumberField K] [CommRing R] {l N : ℕ} [Fact l.Prime]
    [NeZero N] {I : Set Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (S : SplitPlaces l N I U ι) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ))
    (hfix : ∀ x : DiscreteUnits Ω, l • x ∈ fixedSUnits N U → (∀ i : ι, unitsRep (S.φ i) x = x) →
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x)
    {B : OpenSubgroup Gal(Ω/K)} (hUB : U.toOpenSubgroup.toSubgroup ≤ B) (hzB : z ∈ B)
    (Q : OpenNormalSubgroup B.toSubgroup) (hUQ : U.toOpenSubgroup.toSubgroup.subgroupOf B ≤ Q)
    (hQ : ∀ g ∈ Q, cyclotomicCharMod Ω l g = 1) {W : DiscreteModule R B.toSubgroup}
    (hW : W.FiniteKilledFixedInj l Q ⟨z, hzB⟩ 1)
    (hhig : W.IsHigmanProjective Q.toOpenSubgroup.toSubgroup) :
    W.HasFewCocycles (PlaceAboveLevel N) ((↑) ⁻¹' I) (Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1) ∧
      Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) ((↑) ⁻¹' I)) =
        Nat.card W ^ (Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1) := by
  classical
  -- With `1` among the coset representatives, the `S.φ i` are among the Frobenii over `B`.
  let S' := S.liftToSubgroup B Q hUB hUQ hQ (update out ⟦1⟧ 1) (by clear * -; grind [out_eq'])
  refine (S'.card_trivialised_of_isHigmanProjective hW hhig fun x hx hφ g ↦ ?_).imp_right
    fun heq ↦ heq hz (isTotallyComplex_of_algebra K _)
  -- `using!`: the Frobenius of `S'` at `(i, ⟦1⟧)` is `S.φ i` only after unfolding `liftToSubgroup`.
  have hφ_S (i : ι) : unitsRep (S.φ i) x = x := by simpa [S', liftToSubgroup] using! hφ ⟨i, ⟦1⟧⟩
  -- `l • x` is an `N`-unit fixed by `U`, as it is one fixed by `Q ≥ U`.
  have hx_U : l • x ∈ fixedSUnits N U := ⟨hx.1, fun u ↦ hx.2 ⟨⟨u, hUB u.2⟩, hUQ u.2⟩⟩
  exact hfix x hx_U hφ_S g (hx.2 g)

/-- The exact count for modules killed by `l`. Let `S`, `z` and `hfix` be as in
`card_trivialised_restrict_of_isHigmanProjective`, with `z` central modulo `U` and fixing the `l`-th
roots of unity, and let `K` be totally complex. Suppose that for every short exact sequence
`W₁ → W → W₂` of `G`-modules, with `W` finite, killed by `l`, fixed by `U` and with `z - 1`
injective, the induced map on trivialised cocycles of `W` and `W₂` is onto. Then every such `W` has
exactly `#W ^ (#ι + 1)` trivialised cocycles: the ratio of the two counts is multiplicative, and `1`
on projective modules. -/
private lemma New.IsLargeLevel.SplitPlaces.card_trivialised_eq_of_map_range_eq_top
    {K R ι : Type} [Field K] [EmbeddedNumberField K] [CommRing R] {l N : ℕ} [Fact l.Prime]
    [NeZero N] {I : Set Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (S : SplitPlaces l N I U ι) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ))
    (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U)
    (hfix : ∀ x : DiscreteUnits Ω, l • x ∈ fixedSUnits N U → (∀ i : ι, unitsRep (S.φ i) x = x) →
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x)
    (hlift : ∀ {W₁ W W₂ : DiscreteModule R Gal(Ω/K)} {j : W₁.Hom W} {π : W.Hom W₂},
      IsShortExact j π → W.FiniteKilledFixedInj l U z 1 → (map (PlaceAboveLevel N) I π).range = ⊤)
    (W : DiscreteModule R Gal(Ω/K)) (hW : W.FiniteKilledFixedInj l U z 1) :
    Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) I) = Nat.card W ^ (Fintype.card ι + 1) := by
  let ratio (X : DiscreteModule R Gal(Ω/K)) (_ : X.FiniteKilledFixedInj l U z 1) : ℚ≥0 :=
    Nat.card (X.trivialisedCocycles (PlaceAboveLevel N) I) / (Nat.card X ^ (Fintype.card ι + 1) : ℕ)
  have hone : ratio W hW = 1 := by
    refine IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective R l U ratio hcentral
      (fun hses hX ↦ ?_)
      hW fun hX hhig ↦ ?_
    · simp [ratio, mul_pow, hses.card_eq_card_mul_card, mul_div_mul_comm,
      card_eq_of_isShortExact _ I hses,
        hlift hses hX]
    · -- The count for a projective module is exact.
      have hX_finite : Finite _ := hX.finite
      simp [ratio, S.card_trivialisedCocycles_eq_of_isHigmanProjective hX hhig
        (fun x hx hφ g ↦ hfix x hx hφ g (hx.2 g)) hz]
  exact cast_injective (eq_of_div_eq_one hone)

/-- A trivialised cocycle `p = (trivialisation, cocycle)` is determined by its trivialisation. -/
private lemma New.DiscreteModule.trivialisedCocycles.fst_injective {R G X : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [MulAction G X] [Nonempty X] {I : Set G}
    (W : DiscreteModule R G) :
    Injective fun p : W.trivialisedCocycles X I ↦ (p : (X → W) × (G → W)).fst := by
  rintro ⟨⟨f, c⟩, -, h_triv, -⟩ ⟨⟨f', c'⟩, -, h_triv', -⟩ (rfl : f = f')
  obtain ⟨y⟩ : Nonempty X := inferInstance
  have h_cocycle (g : G) : c g = c' g := add_left_cancel ((h_triv g y).symm.trans (h_triv' g y))
  exact Subtype.ext (Prod.ext rfl (funext h_cocycle))

/-- Lifting from an upper bound that projective modules attain. Let `l` be prime, `U` open normal in
the compact group `G`, and `z` central modulo `U`. Consider the modules `F` that are finite, killed
by `l`, fixed by `U` and on which `ρ z - 1` is injective. Suppose each has between one and `#F ^ k`
trivialised cocycles, and those projective over `G ⧸ U` in Higman's sense have at least `#F ^ k`.
Then along a short exact sequence `W₁ → W → W₂` with `W` such a module, every trivialised cocycle
of `W₂` lifts to `W`. -/
private lemma New.DiscreteModule.trivialisedCocycles.map_range_eq_top_of_hasFewCocycles
    {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MulAction G X] {I : Set G} {l k : ℕ} [Fact l.Prime]
    {U : OpenNormalSubgroup G} {z : G} (hcentral : ∀ g : G, ⁅z, g⁆ ∈ U)
    (h_upper : ∀ F : DiscreteModule R G,
      F.FiniteKilledFixedInj l U z 1 → F.HasFewCocycles X I k)
    (h_proj : ∀ F : DiscreteModule R G, F.FiniteKilledFixedInj l U z 1 → F.IsHigmanProjective U →
      Nat.card F ^ k ≤ Nat.card (F.trivialisedCocycles X I))
    {W₁ W W₂ : DiscreteModule R G} {j : W₁.Hom W} {π : W.Hom W₂} (hses : IsShortExact j π)
    (hW : W.FiniteKilledFixedInj l U z 1) :
    (map X I π).range = ⊤ := by
  classical
  -- If the count is maximal for `B`, cocycles lift and the count is maximal for the submodule `A`.
  have h_squeeze {A B C : DiscreteModule R G} {u : A.Hom B} {v : B.Hom C}
      (h_exact : IsShortExact u v) (hB : B.FiniteKilledFixedInj l U z 1)
      (h_max : Nat.card B ^ k ≤ Nat.card (B.trivialisedCocycles X I)) :
      (map X I v).range = ⊤ ∧ Nat.card A ^ k ≤ Nat.card (A.trivialisedCocycles X I) :=
    (hasFewCocycles_of_isShortExact h_exact (h_upper A (hB.left_of_isShortExact h_exact))
      (h_upper C (hB.right_of_isShortExact h_exact))).right h_max
  -- Embed `W` by constants in the module `F` of functions on a quotient of `G ⧸ U` that
  -- `exists_diagonalPermModule_isHigmanProjective` provides; it is projective, as the indicator of
  -- `1` has trace one.
  obtain ⟨Z, hZ_normal, hperm⟩ := exists_diagonalPermModule_isHigmanProjective R l U hcentral
  let Y : Type := (G ⧸ (U : Subgroup G)) ⧸ Z
  let F : DiscreteModule R G := W.diagonalPermModule U Z Y
  have hF : F.FiniteKilledFixedInj l U z 1 := (hperm hW Y).left
  have hF_proj : F.IsHigmanProjective U :=
    (hperm hW Y).right (Pi.single 1 1) fun y ↦ by simp [inv_mul_eq_one, Pi.single_apply]
  let const : W.Hom F := ⟨LinearMap.const, fun _ ↦ rfl⟩
  obtain ⟨-, -, h_mkQ_surj⟩ := isShortExact_submodule _ _ const.range.2
  have hW_max : Nat.card W ^ k ≤ Nat.card (W.trivialisedCocycles X I) :=
    (h_squeeze (u := const) ⟨const_injective, const.1.exact_map_mkQ_range, h_mkQ_surj⟩ hF
      (h_proj F hF hF_proj)).right
  exact (h_squeeze hses hW hW_max).left

/-- Lifting by corestriction. Let `B` be an open subgroup of finite index prime to `l` that contains
the conjugation-stable set `I`. Let `π : W → W₂` be onto, with `I` fixing `W` and `l` killing `W₂`,
and let `πB` be `π` as a map of `B`-modules. If every trivialised cocycle of `W₂` for `B` lifts to
`W`, then so does every trivialised cocycle of `W₂` for `G`. -/
private lemma New.DiscreteModule.trivialisedCocycles.map_range_eq_top_of_restrictTo
    {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [Nonempty X] {I : Set G} {B : OpenSubgroup G} [Fintype (G ⧸ B.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ B ∧ ∀ t : G, t⁻¹ * g * t ∈ I) {l : ℕ} (hcop : l.Coprime B.toSubgroup.index)
    {W W₂ : DiscreteModule R G} {π : W.Hom W₂} (hπ_surj : Surjective π)
    (h_fix : ∀ g ∈ I, ∀ m : W, W.ρ g m = m) (h_kill : ∀ u : W₂, l • u = 0)
    {πB : (W.restrictTo B).Hom (W₂.restrictTo B)} (hπB : ∀ m : W, πB m = π m)
    (h_lift : (map X ((↑) ⁻¹' I) πB).range = ⊤) :
    (map X I π).range = ⊤ := by
  refine (map X I π).range_eq_top.mpr fun ⟨⟨f, x⟩, hx_cont, hfx, hxI⟩ ↦ ?_
  -- Lift the restriction of `(f, x)` to a trivialised cocycle `(q, c)` of `W` for `B`.
  have h_res : (f, x ∘ (↑)) ∈ (W₂.restrictTo B).trivialisedCocycles X ((↑) ⁻¹' I) :=
    ⟨by fun_prop, fun g ↦ hfx g, fun g ↦ hxI g⟩
  obtain ⟨⟨⟨q, c⟩, hq⟩, hπq⟩ := (map X ((↑) ⁻¹' I) πB).range_eq_top.mp h_lift ⟨_, h_res⟩
  have hπq_apply (y : X) : π (q y) = f y :=
    (hπB (q y)).symm.trans (congrFun (congrArg Prod.fst (Subtype.ext_iff.mp hπq)) y)
  -- The corestriction of `(q, c)` maps to `i • f + ∑ x δ`, with `i` the index of `B`; remove the
  -- constant `∑ x δ = π m` and invert `i` modulo `l`.
  obtain ⟨m, hm⟩ : ∃ m : W, π m = ∑ δ : G ⧸ B.toSubgroup, x δ.out := hπ_surj _
  have h_const : (fun _ : X ↦ m, fun g : G ↦ W.ρ g m - m) ∈ W.trivialisedCocycles X I :=
    ⟨by fun_prop, by simp, fun g hg ↦ sub_eq_zero.mpr (h_fix g hg m)⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) B.toSubgroup.index := hcop.isCoprime
  have h_invert (y : X) : b • B.toSubgroup.index • f y = f y := by
    simpa [add_smul, mul_smul, h_kill] using congrArg (· • f y) hab
  -- The trivialisation determines the cocycle, so only first components need be compared.
  refine ⟨⟨_, zsmul_mem (sub_mem (corestrict_mem B hI hq) h_const) b⟩, fst_injective W₂ ?_⟩
  simpa [trivialisedCocycles.map, π.isIntertwining, hπq_apply, hfx, hm, index, funext_iff,
    Finset.sum_add_distrib] using h_invert

/-- Let `P` be an open subgroup of index prime to `l` that contains all commutators `⁅z, g⁆`. Then
some open subgroup `B ≥ P` normalises `P` and contains `z`, and both the index of `P` in `B` and the
index of `B` are prime to `l`. -/
private lemma OpenSubgroup.exists_le_normal_mem_coprime_index {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (P : OpenSubgroup G) {l : ℕ}
    (hcop : l.Coprime P.toSubgroup.index) {z : G} (hcentral : ∀ g : G, ⁅z, g⁆ ∈ P) :
    ∃ B : OpenSubgroup G,
      P ≤ B ∧
      (P.toSubgroup.subgroupOf B).Normal ∧
      z ∈ B ∧
      l.Coprime (P.toSubgroup.subgroupOf B).index ∧
      l.Coprime B.toSubgroup.index := by
  -- Take the normaliser of `P`.
  let B : OpenSubgroup G := ⟨_, isOpen_mono P.toSubgroup.le_normalizer P.isOpen⟩
  have hz (g : G) : g ∈ P ↔ z * g * z⁻¹ ∈ P := by
    rw [show z * g * z⁻¹ = ⁅z, g⁆ * g by simp [commutatorElement_def],
      mul_mem_cancel_left (hcentral g)]
  have hcop_mul : l.Coprime (P.toSubgroup.relIndex B * B.toSubgroup.index) := by
    rwa [relIndex_mul_index le_normalizer]
  exact ⟨B, le_normalizer, normal_in_normalizer, hz, coprime_mul_iff_right.mp hcop_mul⟩

/-- Let `K` be totally complex and `r ≠ 0`, and let `s` be split places for `U` indexed by the
finite type `ι`, at levels `l ^ r` and `N`: distinct primes prime to `N` with Frobenii `s.φ i` in
`U`, where `I` is the union of the inertia groups above the other primes prime to `N`. Let `V` be
finite, killed by `l ^ r`, fixed by `U`, with `ρ(z) − 1` injective; let `z` have `l`-adic cyclotomic
character `1` and all `⁅z, g⁆` in `U`; and let `U` fix every `x ∈ Ωˣ` that the Frobenii `s.φ i` fix
and whose `l ^ r`-th power is an `N`-unit of the field of `U`. Then `V` has at least one and at most
`#V ^ (#ι + 1)` cocycles trivialised at the places above `N` and infinity (`PlaceAboveLevel N`) and
on `I`.

This is only an upper bound in the spirit of the Greenberg–Wiles formula: it counts trivialised
cocycles over a totally complex field, given such an element `z`, and its statement involves no dual
Selmer group. -/
theorem New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_central {K R ι : Type} [Field K]
    [EmbeddedNumberField K] [CommRing R] {l r N : ℕ} [Fact l.Prime] [NeZero N] {I : Set Gal(Ω/K)}
    {V : DiscreteModule R Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (s : SplitPlaces (l ^ r) N I U ι) (hr : r ≠ 0) {z : Gal(Ω/K)}
    (hV : V.FiniteKilledFixedInj (l ^ r) U z 1) (hcyc : cyclotomicChar Ω l z = 1)
    (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U) (hdetect : s.FrobeniiDetectRoots) :
    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) := by
  classical
  -- Over a group `B` normalising an `l`-Sylow group `P/U` the count of trivialised cocycles of a
  -- module killed by `l` is squeezed to its maximum, so they lift along exact sequences, over `B`
  -- and by corestriction over the whole group. The count is then multiplicative, hence exact by
  -- `IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`; finally `V` is filtered by modules
  -- killed by `l`.
  have hlr : l ∣ l ^ r := dvd_pow_self l hr
  have hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ) :=
    cyclotomicCharMod_eq_of_dvd hlr (by simp [cyclotomicCharMod_prime_pow_eq, hcyc])
  obtain ⟨P, hUP, hcop : l.Coprime P.1.index, hP : ∀ g ∈ P, ∃ k, g ^ l ^ k ∈ U⟩ :=
    exists_open_sylow l U
  have hfix (x : DiscreteUnits Ω) (hx : l • x ∈ fixedSUnits N U)
      (hφ : ∀ i : ι, unitsRep (s.φ i) x = x) :
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x :=
    s.fixes_sub_of_frobeniiDetectRoots hlr hdetect hz hcentral x hx hφ
  -- The split places serve for `l` in place of `l ^ r`.
  let S : SplitPlaces l N I U ι :=
    { s with
      dvd_level := hlr.trans s.dvd_level,
      cyclotomicCharMod_eq_one g hg := cyclotomicCharMod_eq_one_of_dvd hlr
        (s.cyclotomicCharMod_eq_one g hg) }
  -- An open subgroup `B` normalises `P` and contains `z`, whose commutators lie in `U ≤ P`.
  obtain ⟨B, hPB, hnormal, hzB, hcopP, hcopB⟩ : ∃ B : OpenSubgroup Gal(Ω/K), P ≤ B ∧
      (P.1.subgroupOf B).Normal ∧ z ∈ B ∧
      l.Coprime (P.1.subgroupOf B).index ∧ l.Coprime B.1.index :=
    P.exists_le_normal_mem_coprime_index hcop fun g ↦ hUP (hcentral g)
  have hUB : (U : Subgroup Gal(Ω/K)) ≤ B := hUP.trans hPB
  -- The data over the fixed field of `B`, where each split place has one place above it for each
  -- coset of `B`.
  let U' : OpenNormalSubgroup B.1 := ⟨U.1.comap _ (by fun_prop), U.2.subgroupOf B⟩
  let I' : Set B.1 := (↑) ⁻¹' I
  let z' : B.1 := ⟨z, hzB⟩
  let k := Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1
  -- Upper bound: filter by `P`-invariants; modules fixed by `P` are projective over `B/P`, whose
  -- order is prime to `l`.
  have hupper : ∀ (W : DiscreteModule R B.1) (_ : W.FiniteKilledFixedInj l U' z' 1),
      W.HasFewCocycles (PlaceAboveLevel N) I' k := by
    refine devissage_induction l.pow_one (P.1.subgroupOf B) U' (fun g ↦ hP g) (fun W _ hW ↦ ?_)
      fun hses _ h₁ h₂ ↦ (hasFewCocycles_of_isShortExact hses h₁ h₂).1
    have h_finite_index : Finite (B.1 ⧸ P.1.subgroupOf B) :=
      (P.1.subgroupOf B).quotient_finite_of_isOpen P.2.preimage_val
    refine (S.card_trivialised_restrict_of_isHigmanProjective hz hfix hUB hzB
      ⟨⟨_, P.2.preimage_val⟩, hnormal⟩ (fun g hg ↦ hUP hg) (fun g hg ↦ ?_) hW
      (hW.isHigmanProjective_of_coprime hcopP)).1
    -- A power `g ^ l ^ i` lies in `U`, and `t ^ l ^ i = t` in `ZMod l`.
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (g : Gal(Ω/K)) ^ l ^ i ∈ U := hP g hg
    show cyclotomicCharMod Ω l (g : Gal(Ω/K)) = 1
    simpa [← Units.val_eq_one] using S.cyclotomicCharMod_eq_one _ hi
  -- Modules that are projective over `B/U` attain the bound.
  have hproj (F : DiscreteModule R B.1) (hF : F.FiniteKilledFixedInj l U' z' 1)
      (hhig : F.IsHigmanProjective U') :
      Nat.card F ^ k ≤ Nat.card (F.trivialisedCocycles (PlaceAboveLevel N) I') := by
    have h_card : Nat.card (F.trivialisedCocycles (PlaceAboveLevel N) I') = Nat.card F ^ k :=
      (S.card_trivialised_restrict_of_isHigmanProjective hz hfix hUB hzB U' le_rfl
        (fun g ↦ S.cyclotomicCharMod_eq_one g) hF hhig).right
    exact h_card.ge
  -- So cocycles lift over `B`, hence by corestriction over the whole group.
  have hlift {W₁ W W₂ : DiscreteModule R Gal(Ω/K)} {j : W₁.Hom W} {π : W.Hom W₂}
      (hses : IsShortExact j π) (hW : W.FiniteKilledFixedInj l U z 1) :
      (map (PlaceAboveLevel N) I π).range = ⊤ := by
    have hWB : (W.restrictTo B).FiniteKilledFixedInj l U' z' 1 :=
      ⟨hW.finite, hW.nsmul_eq_zero, fun g hg ↦ hW.trivialOn g hg, hW.injective⟩
    have hI (g : Gal(Ω/K)) (hg : g ∈ I) : g ∈ B ∧ ∀ t : Gal(Ω/K), t⁻¹ * g * t ∈ I :=
      (s.mem_and_conj_mem g hg).imp_left fun hgU ↦ hUB hgU
    let πB : (W.restrictTo B).Hom (W₂.restrictTo B) := ⟨π.toLinearMap, fun g ↦ π.isIntertwining' g⟩
    have hliftB : (map (PlaceAboveLevel N) I' πB).range = ⊤ :=
      map_range_eq_top_of_hasFewCocycles (U := U') (z := z') (fun g ↦ hcentral g) hupper hproj
        (hses.restrictAlong _) hWB
    -- Corestriction from `B` to the whole group.
    have hsurj : Surjective π := hses.right.right
    have hI_fix (g : Gal(Ω/K)) (hg : g ∈ I) (m : W) : W.ρ g m = m :=
      hW.trivialOn g (s.mem_and_conj_mem g hg).left m
    have hkill : ∀ u : W₂, l • u = 0 := (hW.right_of_isShortExact hses).nsmul_eq_zero
    have hπB (m : W) : πB m = π m := rfl
    exact map_range_eq_top_of_restrictTo hI hcopB hsurj hI_fix hkill hπB hliftB
  -- Filter `V` by modules killed by `l`; for those the count is exact.
  refine devissage_induction rfl U U (fun g hg ↦ ⟨0, by simpa⟩) (fun W hW hW' ↦ ?_)
    (fun hses _ h₁ h₂ ↦ (hasFewCocycles_of_isShortExact hses h₁ h₂).1) V hV
  have h_count : Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) I) =
      Nat.card W ^ (Fintype.card ι + 1) :=
    S.card_trivialised_eq_of_map_range_eq_top hz hcentral hfix hlift W hW'
  exact mem_of_eq_of_mem h_count ⟨by simp [hW.finite], le_rfl⟩

end GreenbergWilesBound

end GrhPort1

-- Lib.ClassField.GreenbergWiles.SelmerRelations
section GrhPort2

/-!
# Relations at split primes and their number (Greenberg–Wiles)

Relations are families of additive maps `n i` on `M` such that `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x`, with `γ i` elements at auxiliary split primes. They take the place of the dual
Selmer group.

* `New.selmerZ1.card_mul_pow_le`: a bound for trivialised cocycles gives a bound for Selmer
  cocycles.
* `New.selmerZ1.exists_splitPlaces_frob_mem_coset`, `New.selmerZ1.exists_three_values`: split primes
  with Frobenius elements in given cosets, and trivialised cocycles with given values at them.
* `New.selmerZ1.card_relations_ge`: a lower bound for the number of relations.

Notions from other files:
* `New.DiscreteUnits`: The multiplicative group Ω^×, written additively. Here Ω is an algebraic
  closure of ℚ that contains each `EmbeddedNumberField` K, and a `ClosurePlace` is a finite place of
  Ω.
* `New.unitsRep`: the ℤ-linear representation of `G` on Ω^× (written additively) coming from the
  action of `G` on the field Ω by ring automorphisms.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`: distinct primes `s.v i` not dividing `N`,
  each with a Frobenius element `s.φ i` in `U`, where `U` fixes the `m`-th roots of unity and
  `m ∣ N`. The set `I` is the union of the inertia groups over the other primes not dividing `N`.
* `New.DiscreteModule.trivialisedCocycles`: pairs of f : X → V and continuous z : G → V vanishing on
  I, with g f(g⁻¹x) = f(x) + z(g) for all g, x. Here X is `New.PlaceAboveLevel q`, the places of Ω
  above q and infinity.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

namespace New.selmerZ1

open NumberField Function Finset QuotientGroup InfinitePlace DiscreteModule Fintype
  IsLargeLevel Submodule Filter Set Pi NeZero
variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {S : Finset (FinPlace K)} {A : FinPlace K → ClosurePlace}

/-- Let `N` lie in every prime of `S`, let `A v` lie over `v`, let complex conjugations act
trivially on `M`, and let `y` be a Selmer cocycle (`selmerZ1`) that may ramify at the split primes
of `s` and is, for each prime `v` dividing `N`, the coboundary of `a v` on the decomposition group
of `A v`. Then `y` vanishes on the set `I` of `s` and is trivialised above `N` and infinity by a map
with the values `a w` at the chosen places over the primes dividing `N` and the infinite places
`w`. -/
lemma exists_trivialisation_of_mem (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    {L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M)}
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m N : ℕ} [NeZero m] [NeZero N]
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {ι : Type} (s : SplitPlaces m N I U ι)
    (hT : ∀ v ∈ S, ↑N ∈ v.1) {y : Gal(Ω/K) → M} (hy : y ∈ selmerZ1 M S A L (range s.v))
    (a : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ⊕ InfinitePlace K → M)
    (h_dec : ∀ (v : FinPlace K) (hv : ↑N ∈ v.1), ∀ g ∈ decompGroup Gal(Ω/K) (A v),
      y g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩)) :
    ∃ f : PlaceAboveLevel N → M, (f, y) ∈ M.trivialisedCocycles (PlaceAboveLevel N) I ∧
      ∀ i : ↑{v : FinPlace K | ↑N ∈ v.asIdeal} ⊕ InfinitePlace K, f (Sum.map
        (fun v : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ↦
          ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.2⟩)
        (surjInv (comap_surjective (k := K))) i) = a i := by
  obtain ⟨⟨h_coc, h_unr⟩, -, h_real⟩ := hy
  refine trivialisedCocycles.exists_mem_of_orbit_reps (PlaceAboveLevel.bijective_orbits _ N hA)
    h_coc (I := I) (fun g hg ↦ ?_) a ?_
  · obtain ⟨v, hv⟩ := (s.mem_inertia_iff g).1 hg
    exact h_unr g ⟨v, by grind⟩
  rintro (⟨v, hv⟩ | w) g h_fix
  · exact h_dec v hv g (congrArg Subtype.val (Sum.inl.inj h_fix))
  -- The stabiliser of an infinite place holds only `1` and a complex conjugation.
  rcases eq_one_or_isComplexConj (Sum.inr.inj h_fix) with rfl | hc
  · have h_one : y 1 = 0 := by simpa using h_coc.2 1 1
    simp [h_one]
  · have h_conj : y g = 0 := h_real g hc
    simp [h_conj, hcM hc]

/-- Selmer cocycles against trivialised cocycles. Let the discrete module `M` be unramified outside
`S`, let complex conjugations act trivially on it, let `A v` lie over `v`, and let `L v` contain
the local coboundaries for `v ∈ S`. If `N` lies in every prime of `S` and there are at most `#M ^ k`
cocycles that vanish on `I` and are trivialised above `N` and infinity, then the number of Selmer
cocycles that may ramify at the split primes of `s`, times `#M ^ (#S + #(infinite places of K))`,
is at most `#M ^ k * ∏ v ∈ S, #Z_v`. Here `M` is finite, `Z_v` is the group of the local cocycles in
`L v`, and the Selmer cocycles (`selmerZ1`) are those in `L v` at `v ∈ S` that vanish at complex
conjugations and on inertia outside `S` and the split primes.

It replaces part of the Greenberg–Wiles formula: an upper bound on Selmer cocycles only, with no
dual Selmer group. -/
theorem card_mul_pow_le (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {k N : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero N] (s : SplitPlaces m N I U ι)
    (hk : M.HasFewCocycles (PlaceAboveLevel N) I k) (hT : ∀ v ∈ S, ↑N ∈ v.1) :
    Nat.card (selmerZ1 M S A L (range s.v)) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card M ^ k *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by
  -- Let `T` be the primes dividing `N`. A Selmer cocycle `y` with a vector `a w` for each place `w`
  -- in `T` or at infinity is sent by `F` to local data of `y - coboundaryMap M.ρ (a v)`, `v ∈ T`.
  -- The kernel of `F` embeds in the trivialised cocycles, and the quotient by it in the target of
  -- `F`.
  let Y : Submodule R (Gal(Ω/K) → M) := selmerZ1 M S A L (range s.v)
  let J (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (A v) → M) :=
    L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ
  let T : Set (FinPlace K) := {v : FinPlace K | ↑N ∈ v.1}
  have : Finite T := finite_natCast_mem N
  obtain ⟨h_pos, h_few⟩ := hk
  have : Finite (M.trivialisedCocycles (PlaceAboveLevel N) I) := (Nat.card_pos_iff.1 h_pos).2
  choose frob h_frob using fun v : FinPlace K ↦ (hA v).exists_isFrob Gal(Ω/K)
  have h_coc (y : Y) : y.1 ∈ Z1 M.ρ := y.2.1.1
  have h_loc (y : Y) (v : FinPlace K) (hv : v ∈ S) :
      (fun g : decompGroup Gal(Ω/K) (A v) ↦ y.1 g) ∈ J v :=
    ⟨y.2.2.1 v hv, (h_coc y).1.comp continuous_subtype_val, fun g h ↦ (h_coc y).2 g h⟩
  have h_cob (v : FinPlace K) (hv : v ∈ S) (a : M) :
      coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ a ∈ J v :=
    ⟨hL v hv ⟨a, rfl⟩, ((M.restrictTo _).coboundary a).2⟩
  have h_unr (y : Y) : ∀ g ∈ inertiaAbove (S ∪ range s.v)ᶜ, y.1 g = 0 := y.2.1.2
  -- The local data: the restriction in `J v` for `v ∈ S`, the value at a Frobenius for `v ∈ T \ S`.
  let F : Y × (T ⊕ InfinitePlace K → M) →+ (∀ v : S, J v) × (↥(T \ S) → M) :=
    .mk' (fun (y, a) ↦
      (fun ⟨v, hv⟩ ↦ ⟨_, sub_mem (h_loc y v hv) (h_cob v hv (a (.inl ⟨v, hT v hv⟩)))⟩,
        fun v ↦ (y - coboundaryMap M.ρ (a (.inl ⟨v, v.2.1⟩))) (frob v)))
      fun p p' ↦ by ext <;> simp [add_sub_add_comm]
  -- In the kernel, `y` is the coboundary of `a v` on the decomposition group at each `v ∈ T`.
  have h_dec (y : Y) (a : T ⊕ InfinitePlace K → M) (h : F (y, a) = 0) (v : FinPlace K)
      (hv : v ∈ T) (g : Gal(Ω/K)) (hg : g ∈ decompGroup Gal(Ω/K) (A v)) :
      y.1 g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩) := by
    rw [← sub_eq_zero]
    by_cases hS : v ∈ S
    · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨v, hS⟩)) ⟨g, hg⟩
    -- Off `S`, the difference is a cocycle that vanishes on inertia and at the Frobenius `frob v`.
    let z : Z1 M.ρ := ⟨y, h_coc y⟩ - M.coboundary (a (.inl ⟨v, hv⟩))
    have hz_frob : z.1 (frob v) = 0 := congrFun (congrArg Prod.snd h) ⟨v, hv, hS⟩
    have hz_inertia : ∀ τ ∈ inertiaGroup Gal(Ω/K) (A v), z.1 τ = 0 := by
      intro τ hτ
      have h_not : v ∉ ↑S ∪ range s.v := by
        clear h
        grind [s.level_notMem]
      have hy_τ : y.1 τ = 0 := h_unr y τ ⟨v, h_not, A v, hA v, hτ⟩
      simp [z, hy_τ, hu τ ⟨v, hS, A v, hA v, hτ⟩]
    exact Z1.eq_zero_on_decompGroup z (hA v) (h_frob v) hz_inertia hz_frob g hg
  -- So the vectors `a w` extend to a trivialisation of `y` at all places of `Ω` above them.
  choose f hf h_val using fun x : F.ker ↦
    exists_trivialisation_of_mem hA hcM s hT x.1.1.2 x.1.2 (h_dec x.1.1 x.1.2 x.2)
  -- The trivialisation determines `y` and all the vectors `a w`.
  have h_inj : Injective fun x : F.ker ↦
      (⟨(f x, x.1.1.1), hf x⟩ : M.trivialisedCocycles (PlaceAboveLevel N) I) := by
    intro x x' h
    obtain ⟨h_f, h_y⟩ : f x = f x' ∧ x.1.1.1 = x'.1.1.1 := Prod.mk.inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Subtype.ext h_y) (funext fun i ↦ by rw [← h_val, h_f, h_val]))
  have h_ker : Nat.card F.ker ≤ Nat.card M ^ k :=
    (Nat.card_le_card_of_injective _ h_inj).trans h_few
  have : ∀ v : FinPlace K, Finite (J v) := fun v ↦
    .inter_of_right (((hA v).isLocalGalois_and_residueCard_eq_and_isUniformiser _).1.finite_Z1
      (M.restrictTo _)) _
  have h_index : F.ker.index ≤ Nat.card ((∀ v : S, J v) × (↥(T \ S) → M)) :=
    (AddSubgroup.index_ker F).trans_le F.range.card_le_card_addGroup
  have h_count : Nat.card (Y × (T ⊕ InfinitePlace K → M)) ≤
      Nat.card M ^ k * Nat.card ((∀ v : S, J v) × (↥(T \ S) → M)) :=
    F.ker.card_mul_index.ge.trans (mul_le_mul' h_ker h_index)
  -- As `#T = #(T \ S) + #S`, the factor `#M ^ #(T \ S)` cancels from both sides.
  have h_split : (T \ ↑S).ncard + #S = T.ncard := by
    simpa using ncard_sdiff_add_ncard_of_subset (t := T) hT
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.card_pos (α := M)) (T \ ↑S).ncard)
  calc
    _ = Nat.card Y * Nat.card M ^ (T.ncard + card (InfinitePlace K)) := by rw [← h_split]; ring
    _ ≤ Nat.card M ^ k * ((∏ v ∈ S, Nat.card (J v)) * Nat.card M ^ (T \ ↑S).ncard) := by
      simpa [Nat.card_fun, Nat.card_pi, ← S.prod_attach] using h_count
    _ = _ := by ring

/-- A prime does not divide two coprime integers. -/
lemma _root_.New.natCast_notMem_of_coprime {F : Type} [Field F] [NumberField F] {v : FinPlace F}
    {p q : ℕ} (hqp : q.Coprime p) (hq : ↑q ∈ v.1) : ↑p ∉ v.1 := fun hp ↦ by
  obtain ⟨c, d, h_one⟩ : IsCoprime (q : 𝓞 F) p := hqp.cast
  refine (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top ?_
  simpa [h_one] using add_mem (v.1.mul_mem_left c hq) (v.1.mul_mem_left d hp)

/-- Let `p ≠ 0` be prime to `m` and lie in no prime of `S`, and let the primes dividing `p` be
unramified in the field of `U`. There is a multiple `q ≠ 0` of `m`, prime to `p`, that lies in all
primes of `S` and in all primes ramified in the field of `U`, and such that the primes dividing `q`
generate the class group of every number field between `K` and the field of `U`. -/
lemma exists_dvd_coprime_sup_idelesUnitOff_eq_top (U : OpenNormalSubgroup Gal(Ω/K))
    (S : Finset (FinPlace K)) (m : ℕ)
    [NeZero m] {p : ℕ} [NeZero p] (hm : m.Coprime p) (hS : ∀ v ∈ S, ↑p ∉ v.1)
    (hU : ∀ v : FinPlace K, ↑p ∈ v.1 → ∀ B : ClosurePlace, IsPlaceOver B v →
      inertiaGroup Gal(Ω/K) B ≤ U) :
    ∃ q : ℕ, NeZero q ∧ m ∣ q ∧ q.Coprime p ∧ (∀ v ∈ S, ↑q ∈ v.1) ∧
      (∀ {v : FinPlace K} {B : ClosurePlace}, ↑q ∉ v.1 → IsPlaceOver B v →
        inertiaGroup Gal(Ω/K) B ≤ U) ∧
      ∀ (F : IntermediateField K Ω) [NumberField F], F ≤ fixedFieldOf U.1.1 →
        (principalIdele (K := F)).range ⊔ idelesUnitOff {w : FinPlace F | ↑q ∈ w.1} = ⊤ := by
  -- Take the product `Q k` of the integers in `[1, k]` that are prime to `p`, with `k` large: it
  -- lies in any finite set of primes, of any number field, that do not divide `p`.
  let Q (k : ℕ) : ℕ := ∏ n ∈ Finset.Icc 1 k with n.Coprime p, n
  have dvd_large {n : ℕ} (hn : n ≠ 0) (hnp : n.Coprime p) : ∀ᶠ k : ℕ in atTop, n ∣ Q k :=
    (eventually_ge_atTop n).mono fun k hk ↦
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn.pos, hk⟩, hnp⟩)
  have mem_large {F : Type} [Field F] [NumberField F] {T : Set (FinPlace F)} (hT : T.Finite)
      (hTp : ∀ v ∈ T, ↑p ∉ v.1) : ∀ᶠ k : ℕ in atTop, ∀ v ∈ T, ↑(Q k) ∈ v.1 := by
    refine hT.eventually_all.2 fun v hv ↦ ?_
    obtain ⟨r, -, -, hr_mem, hr, -⟩ := v.1.exists_prime_and_absNorm_eq_pow
    have hrp : r.Coprime p :=
      hr.coprime_iff_not_dvd.2 fun h ↦ hTp v hv (v.1.mem_of_dvd h.natCast hr_mem)
    exact (dvd_large hr.ne_zero hrp).mono fun k hk ↦ v.1.mem_of_dvd hk.natCast hr_mem
  -- Only finitely many fields lie between `K` and the field of `U`,
  let E : IntermediateField K Ω := fixedFieldOf U.1.1
  have : Finite (IntermediateField K E) :=
    .of_equiv _ IsGalois.intermediateFieldEquivSubgroup.toEquiv.symm
  -- and the class group of each is generated by finitely many primes that do not divide `p`.
  have class_large : ∀ᶠ k : ℕ in atTop, ∀ F ∈ range E.lift, ∀ _ : NumberField F,
      (principalIdele (K := F)).range ⊔ idelesUnitOff {w | ↑(Q k) ∈ w.1} = ⊤ := by
    refine (finite_range _).eventually_all.2 fun F _ ↦ Filter.eventually_all.2 fun _ ↦ ?_
    obtain ⟨T, hT, -, h_off, h_top⟩ :=
      exists_sup_idelesUnitOff_eq_top (K := F) finite_empty _ (finite_natCast_mem p)
    filter_upwards [mem_large hT fun v hv hp ↦ h_off v hp hv] with k hk
    have h_subset : T ⊆ {w : FinPlace F | ↑(Q k) ∈ w.1} := fun v hv ↦ hk v hv
    exact eq_top_mono (sup_le_sup_left (idelesUnitOff_mono h_subset) _) h_top
  -- The finitely many primes with an inertia group outside `U` do not divide `p`.
  let bad : Set (FinPlace K) :=
    {v | ¬ ∀ B : ClosurePlace, IsPlaceOver B v → inertiaGroup Gal(Ω/K) B ≤ U}
  have h_bad : bad.Finite := finite_ramified U.1.2
  have h_bad_p : ∀ v ∈ bad, ↑p ∉ v.1 := fun v hv hp ↦ hv (hU v hp)
  obtain ⟨k, hQ_S, hQ_m, h_ram, h_class⟩ := ((mem_large S.finite_toSet hS).and
    ((dvd_large (NeZero.ne m) hm).and ((mem_large h_bad h_bad_p).and class_large))).exists
  have hQ_ne : Q k ≠ 0 := by grind [Finset.prod_ne_zero_iff]
  have hQ_coprime : (Q k).Coprime p :=
    Nat.Coprime.prod_left fun n hn ↦ (Finset.mem_filter.1 hn).2
  refine ⟨Q k, ⟨hQ_ne⟩, hQ_m, hQ_coprime, hQ_S, ?_, ?_⟩
  · intro v B hv hB
    have h_good : v ∉ bad := fun h ↦ hv (h_ram v h)
    exact not_not.mp h_good B hB
  · exact fun F hF h_le ↦ h_class F ⟨IntermediateField.restrict h_le, F.lift_restrict h_le⟩ hF

/-- There is an open normal subgroup `O` such that the action of `g` on the `m`-th roots of the
`q`-units of the fixed field of `U` (the `y` with `m • y ∈ fixedSUnits q U`) depends only on the
coset of `g` modulo `O`. -/
lemma exists_fix_roots_of_units {m : ℕ} [NeZero m] (U : OpenNormalSubgroup Gal(Ω/K)) (q : ℕ)
    [NeZero q] :
    ∃ O : OpenNormalSubgroup Gal(Ω/K), ∀ g h : Gal(Ω/K),
      (g : Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q U → unitsRep h y = unitsRep g y := by
  -- The roots form a finitely generated group: multiplication by `m` maps it into the finitely
  -- generated group of units, with kernel the `m`-th roots of unity.
  let mul : DiscreteUnits Ω →ₗ[ℤ] DiscreteUnits Ω := m • .id
  let roots : Submodule ℤ (DiscreteUnits Ω) := (fixedSUnits q U).comap mul
  have h_ker : (roots ⊓ LinearMap.ker mul).FG :=
    .of_le (fg_range (rootPowHom Ω m).val.toIntLinearMap) fun y hy ↦
      ((rootPowHom Ω m).prop.2 y).mpr hy.2
  have h_units : (fixedSUnits q U).FG :=
    Module.Finite.iff_fg.mp (dirichlet_fixedSUnits _ q U).1
  have h_image : (roots.map mul).FG := .of_le h_units (map_comap_le mul _)
  obtain ⟨t, ht⟩ : roots.FG := fg_of_fg_map_of_fg_inf_ker mul h_image h_ker
  -- An open normal subgroup `O` fixes the finitely many generators.
  have h_cont : Continuous fun p : Gal(Ω/K) × t ↦ (unitsModule Gal(Ω/K)).ρ p.1 p.2.1 :=
    (unitsModule Gal(Ω/K)).continuous.comp (continuous_id.prodMap continuous_subtype_val)
  obtain ⟨O, hO⟩ := exists_openNormalSubgroup_apply_eq h_cont
  refine ⟨O, fun g h hgh y hy ↦ LinearMap.eqOn_span (fun x hx ↦ ?_) (ht.ge hy)⟩
  have h_fix : unitsRep (g⁻¹ * h) x = x := by
    simpa using hO (g⁻¹ * h) (QuotientGroup.eq.mp hgh : g⁻¹ * h ∈ O) ⟨x, hx⟩
  -- Apply `g` to `(g⁻¹ h) x = x`.
  simpa using congrArg (unitsRep g) h_fix

/-- Let `U` fix the `m`-th roots of unity, that is, the cyclotomic character modulo `m` is trivial
on `U`, and let `p ≠ 0` be prime to `m`, lie in no prime of `S`, and have its primes unramified in
the field of `U`. There is a `q ≠ 0`, prime to `p` and in all primes of `S`, such that for every
open normal subgroup `O` there is a family of split places (`SplitPlaces`: primes of `K` not
dividing `q` with Frobenius elements `s.φ` in `U`) indexed by the cosets of `O`, none dividing
`p`, such that the Frobenius element at the coset of `g ∈ U` lies in that coset. -/
lemma exists_splitPlaces_frob_mem_coset {m : ℕ} [NeZero m] {U : OpenNormalSubgroup Gal(Ω/K)}
    (hU : ∀ g ∈ U, cyclotomicCharMod Ω m g = 1)
    (S : Finset (FinPlace K)) {p : ℕ} [NeZero p] (hmp : m.Coprime p) (hSp : ∀ v ∈ S, ↑p ∉ v.1)
    (hUp : ∀ v : FinPlace K, ↑p ∈ v.1 → ∀ B : ClosurePlace, IsPlaceOver B v →
      inertiaGroup Gal(Ω/K) B ≤ U) :
    ∃ q : ℕ, ∃ _ : NeZero q, q.Coprime p ∧
      (∀ v ∈ S, ↑q ∈ v.asIdeal) ∧
      ∀ O : OpenNormalSubgroup Gal(Ω/K), ∃ I : Set Gal(Ω/K),
        ∃ s : SplitPlaces m q I U (Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup),
        (∀ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ↑p ∉ (s.v i).1) ∧
        ∀ g ∈ U, (s.φ g : Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup) = g := by
  -- Take a large multiple `q` of `m`. Chebotarev gives, outside any finite set, a prime for each
  -- coset; repeating this makes the primes of different cosets distinct.
  obtain ⟨q, hq, hm, hqp, hS, h_unr, h_class⟩ :=
    exists_dvd_coprime_sup_idelesUnitOff_eq_top U S m hmp hSp hUp
  refine ⟨q, hq, hqp, hS, fun O ↦ ?_⟩
  let ι := Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup
  -- `r c ∈ U` represents the coset `c` whenever `c` meets `U`.
  let r : ι → U := invFun fun g : U ↦ ((g : Gal(Ω/K)) : ι)
  have hr (g : U) : (r g : ι) = g := apply_invFun_apply (f := fun g : U ↦ (g : ι)) (a := g)
  -- Chebotarev gives primes outside any finite set with a Frobenius element in `U` and the coset.
  have cheb (c : ι) {T : Set (FinPlace K)} (hT : T.Finite) :
      ∃ v : FinPlace K,
        ((↑q ∉ v.asIdeal ∧ ↑p ∉ v.asIdeal) ∧ v ∉ T) ∧
        ∃ (B : ClosurePlace) (φ : Gal(Ω/K)),
          IsPlaceOver B v ∧ (IsFrob B v.q φ ∧ φ ∈ U) ∧ (φ : ι) = (r c).val := by
    have h_open : IsOpen ((U : Set Gal(Ω/K)) ∩ (↑) ⁻¹' {((r c).val : ι)}) :=
      U.toOpenSubgroup.isOpen'.inter (isOpen_discrete {((r c).val : ι)})
    obtain ⟨v, hv, -, B, hB, φ, ⟨φ_mem, φ_coset⟩, hφ, -⟩ :=
      chebotarev h_open ⟨r c, (r c).prop, rfl⟩
        (((finite_natCast_mem q).union (finite_natCast_mem p)).union hT)
    exact ⟨v, (not_or.mp hv).imp_left not_or.mp, B, φ, hB, ⟨hφ, φ_mem⟩, φ_coset⟩
  -- To get distinct primes, choose a sequence `u n` of families, each avoiding the earlier ones,
  -- and take the prime for `c` from the family number `e c`.
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ι → FinPlace K, ∀ n c,
      ((↑q ∉ (u n c).asIdeal ∧ ↑p ∉ (u n c).asIdeal) ∧ u n c ∉ (u '' Set.Iio n).seq Set.univ) ∧
        ∃ (B : ClosurePlace) (φ : Gal(Ω/K)),
          IsPlaceOver B (u n c) ∧ (IsFrob B (u n c).q φ ∧ φ ∈ U) ∧ (φ : ι) = (r c).val :=
    seq_of_forall_finite_exists fun (t : Set (ι → FinPlace K)) ht ↦
      Classical.skolem.mp fun c ↦ cheb c (ht.seq finite_univ)
  choose hv B φ hB hφ φ_coset using fun c : ι ↦ hu (e c) c
  -- By the choice of `u`, the prime of `c` differs from those of all families with number below
  -- `e c`, so distinct cosets get distinct primes.
  have avoid (c : ι) : ∀ n < e c, ∀ c' : ι, u n c' ≠ u (e c) c := by
    simpa [Set.mem_seq_iff] using (hv c).2
  have u_inj : Injective fun c : ι ↦ u (e c) c := by grind [Injective]
  have hv_off (c : ι) : ↑q ∉ (u (e c) c).asIdeal ∧ ↑p ∉ (u (e c) c).asIdeal := (hv c).1
  let I : Set Gal(Ω/K) := {g | ∃ w : FinPlace K, ↑q ∉ w.asIdeal ∧
    w ∉ Set.range (fun c ↦ u (e c) c) ∧
    ∃ B : ClosurePlace, IsPlaceOver B w ∧ g ∈ inertiaGroup Gal(Ω/K) B}
  let s : SplitPlaces m q I U ι :=
    { cyclotomicCharMod_eq_one := hU
      dvd_level := hm
      v := fun c ↦ u (e c) c
      v_injective := u_inj
      level_notMem := fun c ↦ (hv_off c).left
      valuationSubring := B
      isPlaceOver := hB
      φ := φ
      isFrob := hφ
      mem_inertia_iff := fun _ ↦ Iff.rfl
      inertiaGroup_le := h_unr
      principal_sup_idelesUnitOff := h_class }
  exact ⟨I, s, fun c ↦ (hv_off c).right, fun g hg ↦ (φ_coset g).trans (hr ⟨g, hg⟩)⟩

/-- Let `M` be a `ZMod m`-module fixed by `U`, let `U` contain no complex conjugation, and let `s`
be split places for `U` (`SplitPlaces`) with Frobenius elements `s.φ`; `I` is the union of the
inertia groups above the other primes not dividing `q`. Let each `γ i` be a tame inertia generator
at level `m` (`IsTameGeneratorFor m`) at `s.valuationSubring i`, and let `s.φ j * (g * s.φ k * g⁻¹)`
act like `s.φ i` on the `m`-th roots of `fixedSUnits q U` (the `q`-units fixed by `U`). Then some
trivialised cocycle `P` exists, i.e. a continuous cocycle `P.2` vanishing on `I` and a map `P.1` on
places above `q` and infinity with `g • P.1 x = P.1 (g x) + P.2 g`, such that `P.2` has the values
`a`, `-a`, `-χ(g) g⁻¹ a` at `γ i`, `γ j`, `γ k` (added where these indices agree) and `0` at the
other `γ n`; here `χ` is the cyclotomic character modulo `m`. -/
lemma exists_three_values {m : ℕ} [NeZero m] [Module (ZMod m) M] {q : ℕ}
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {J : Type} [NeZero q] [Fintype J]
    [DecidableEq J] (s : SplitPlaces m q I U J)
    {γ : J → Gal(Ω/K)} (hγ : ∀ i : J, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    (hU : M.TrivialOn U.1.1) (hc : ∀ {c : Gal(Ω/K)}, IsComplexConj c → c ∉ U) {i j k : J}
    {g : Gal(Ω/K)} (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q U →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ∃ P ∈ M.trivialisedCocycles (PlaceAboveLevel q) I, ∀ n : J, P.2 (γ n) =
      (if n = i then a else 0) - (if n = j then a else 0) -
        if n = k then (cyclotomicCharMod Ω m g).1 • M.ρ g⁻¹ a else 0 := by
  classical
  -- `b y i` is the power residue symbol: by `hb`, the root of unity with exponent `b y i` is
  -- `φ i x - x` whenever `m • x = y`. A linear relation `f` among the symbols of all units gives a
  -- cocycle with values read off from `f`.
  obtain ⟨b, hb, -, exists_cocycle⟩ := s.power_residue_reciprocity γ hγ hU
  -- A real place of the field of `U` would give a complex conjugation in `U`.
  have h_complex : IsTotallyComplex (fixedFieldOf (K := K) U.1.1) :=
    ⟨fun w ↦ not_isReal_iff_isComplex.1 fun hw ↦
      have ⟨⟨_, hc_mem⟩, hc_conj⟩ := exists_isComplexConj U.1.1 hw
      hc hc_conj hc_mem⟩
  -- With `m • x = y`: `φ i x - x = (φ j x - x) + φ j g (φ k g⁻¹ x - g⁻¹ x)`, and `φ j * g` acts on
  -- roots of unity by `cyclotomicCharMod Ω m (φ j * g) = cyclotomicCharMod Ω m g`.
  have symbol (y : fixedSUnits q U) :
      b y i = b y j + cyclotomicCharMod Ω m g * b (fixedSUnitsRep q U (↑g)⁻¹ y) k := by
    obtain ⟨x, hx⟩ : ∃ x : DiscreteUnits Ω, m • x = y := y.1.exists_nsmul (ne m)
    have hgx : m • unitsRep g⁻¹ x = fixedSUnitsRep q U (↑g)⁻¹ y := by rw [← map_nsmul, hx]; rfl
    have h_char : cyclotomicCharMod Ω m (s.φ j * g) = cyclotomicCharMod Ω m g := by
      rw [map_mul, s.cyclotomicCharMod_eq_one (s.φ j) (s.isFrob j).2, one_mul]
    apply (rootPowHom Ω m).2.1
    rw [← h_char, map_add, map_cyclotomicCharMod_mul, hb y x hx, hb y x hx, hb _ _ hgx,
      ← hφ x (by simp [hx])]
    simp
  let χ : ZMod m := cyclotomicCharMod Ω m g
  let f : J × (Gal(Ω/K) ⧸ U.1.1) → ZMod m :=
    Pi.single (i, 1) 1 - Pi.single (j, 1) 1 - Pi.single (k, (g : Gal(Ω/K) ⧸ U.1.1)⁻¹) χ
  -- By `symbol`, `f` is a relation; so `P.2 (γ n) = ∑ δ, δ (f (n, δ) • a)` for some cocycle `P`.
  -- (The finite sum over `J × (Gal(Ω/K) ⧸ U)` in the relation is evaluated by `simp`.)
  obtain ⟨P, hP, P_val⟩ := exists_cocycle h_complex f
    (fun y ↦ by simp [f, χ, mul_comm (b _ _), sub_mul, symbol y, single_apply]) a
  refine ⟨P, hP, fun n ↦ ?_⟩
  -- The representative of the coset of `x` acts on `M` as `x` does.
  have out_act (x : Gal(Ω/K)) (b : M) : M.ρ (x : Gal(Ω/K) ⧸ U.1.1).out b = M.ρ x b := by
    obtain ⟨u, hu⟩ := mk_out_eq_mul U.1.1 x
    simp [hu, hU u u.2]
  -- In the sum over cosets only the coset of `1` and, for `k`, that of `g⁻¹` contribute.
  simp [P_val, f, χ, Pi.single_apply, apply_ite (M.ρ _), ite_and, ← mk_inv, ← mk_one, out_act,
    ZMod.map_smul, sub_smul]

/-- Let `M` be unramified outside `S`, let complex conjugations act trivially on `M`, let `A v` lie
over `v`, and let `L v` contain the local coboundaries for `v ∈ S`. If `q` lies in every prime of
`S`, the part `P.2` of a cocycle `P` trivialised above `q` and infinity and zero on the inertia set
`I` of `s` is a Selmer cocycle (in `L v` at each `v ∈ S`, zero at complex conjugations) that may
ramify at the split primes of `s`. -/
lemma trivialised_mem_selmer (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] {q : ℕ}
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I U J) (hS : ∀ v ∈ S, ↑q ∈ v.1)
    {P : (PlaceAboveLevel q → M) × (Gal(Ω/K) → M)}
    (hP : P ∈ M.trivialisedCocycles (PlaceAboveLevel q) I) :
      P.2 ∈ selmerZ1 M S A L (range s.v) := by
  -- On the stabiliser of a place `x` the cocycle is the coboundary of `P.1 x`.
  have ⟨_, h_triv, h_inertia⟩ := hP
  have cob (x : PlaceAboveLevel q) (g : Gal(Ω/K)) (hg : g • x = x) :
      M.ρ g (P.1 x) - P.1 x = P.2 g := by rw [h_triv g x, hg, add_sub_cancel_left]
  refine ⟨⟨trivialisedCocycles.snd_mem_Z1 hP, fun g ⟨v, hv, B, hB, hg⟩ ↦ ?_⟩, fun v hv ↦ ?_,
    fun c ⟨j, hj⟩ ↦ ?_⟩
  · by_cases hq : ↑q ∈ v.1
    · -- Above `q` and outside `S`, inertia acts trivially, so the coboundary vanishes.
      have h_fix : M.ρ g = 1 := hu g ⟨v, fun h ↦ hv (.inl h), B, hB, hg⟩
      simp [← cob (.inl ⟨B, hB.valuation_natCast_lt_one_iff.2 hq⟩) g
        (congrArg Sum.inl (Subtype.ext hg.1)), h_fix]
    · exact h_inertia g ((s.mem_inertia_iff g).2 ⟨v, hq, fun h ↦ hv (.inr h), B, hB, hg⟩)
  · -- At `v ∈ S` it is a coboundary.
    exact hL v hv ⟨P.1 (.inl ⟨A v, (hA v).valuation_natCast_lt_one_iff.2 (hS v hv)⟩),
      funext fun ⟨g, hg⟩ ↦ cob _ g (congrArg Sum.inl (Subtype.ext hg))⟩
  · -- A complex conjugation fixes an infinite place and acts trivially.
    have c_fix : c • InfinitePlace.mk j = .mk j :=
      (mem_stabilizer_mk_iff ..).2 (.inr (RingHom.ext hj).symm)
    simp [← cob (.inr (.mk j)) c (congrArg Sum.inr c_fix), hcM ⟨j, hj⟩]

/-- Counting relations. Here `s` gives distinct primes `s.v i` of `K` not dividing `q`, each with a
place above it whose Frobenius lies in `U`; `U` fixes the `m`-th roots of unity, `m ∣ q`, and `I` is
the union of inertia groups above the other primes not dividing `q`. Let `M` be unramified outside
`S`, let complex conjugations act trivially on `M`, let `A v` lie over `v`, and let `L v` contain
the local coboundaries for `v ∈ S`. Assume that `q` lies in every prime of `S`, that at most
`#M ^ (#ι + 1)` cocycles zero on `I` are trivialised above `q` and infinity, and that the Selmer
cocycles without extra ramification lie among those that may ramify at the `s.v i` and vanish at all
`γ i`. Then the number of families `n` of maps into `QZ` (ℚ/ℤ) with `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x` that may ramify at the `s.v i`, times `#M` and the orders of the groups of local
cocycles in `L v`, `v ∈ S`, is at least `#M ^ (#S + #(infinite places of K))` times the number of
Selmer cocycles without extra ramification. -/
lemma card_relations_ge (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {q : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero q] [Fintype ι] (s : SplitPlaces m q I U ι) (γ : ι → Gal(Ω/K))
    (hS : ∀ v ∈ S, ↑q ∈ v.1) (h_few : M.HasFewCocycles (PlaceAboveLevel q) I (card ι + 1))
    (h_le : selmerZ1 M S A L ∅ ≤ selmerZ1 M S A L (range s.v))
    (h_zero : ∀ x ∈ selmerZ1 M S A L ∅, ∀ i : ι, x (γ i) = 0) :
    Nat.card (selmerZ1 M S A L ∅) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card {n : ι → M →+ QZ | ∀ x ∈ selmerZ1 M S A L (range s.v), ∑ i : ι, n i (x (γ i)) = 0} *
        Nat.card M *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by
  -- The relations form the annihilator of `Z` under the pairing `(x, n) ↦ ∑ i, n i (x (γ i))`,
  -- whose left kernel contains `selmerZ1 M S A L ∅`. Counting the annihilator gives `perp`, and
  -- `card_mul_pow_le` bounds `#Z` because there are few trivialised cocycles.
  let pair : (Gal(Ω/K) → M) →+ (ι → M →+ QZ) →+ QZ :=
    ∑ i : ι, (evalAddMonoidHom _ i).flip.comp (evalAddMonoidHom _ (γ i))
  set Z : AddSubgroup (Gal(Ω/K) → M) := (selmerZ1 M S A L (range s.v)).toAddSubgroup
  set ann : ℕ :=
    Nat.card {n : ι → M →+ QZ | ∀ x ∈ selmerZ1 M S A L (range s.v), ∑ i, n i (x (γ i)) = 0}
  set loc : ℕ := ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ)
  have ker_ge : Nat.card (selmerZ1 M S A L ∅) ≤ Nat.card ↥(pair.ker ⊓ Z) := by
    have ker_finite : (↑(pair.ker ⊓ Z) : Set (Gal(Ω/K) → M)).Finite :=
      (finite_unramified_cocycles M (S.finite_toSet.union (finite_range s.v))).subset
        fun _ ⟨_, h_unr, _⟩ ↦ h_unr
    refine Nat.card_mono (s := selmerZ1 M S A L ∅) ker_finite fun x hx ↦ ⟨?_, h_le hx⟩
    ext
    simp [pair, h_zero x hx]
  have perp : ann * Nat.card Z = Nat.card M ^ card ι * Nat.card ↥(pair.ker ⊓ Z) := by
    have ann_eq : ann = Nat.card (pairingAnnihilator pair Z) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun n ↦ by
        simp [pair, Z, pairingAnnihilator, ← SetLike.mem_coe, AddSubgroup.coe_copy])
    rw [ann_eq, card_pairingAnnihilator_mul_card pair (.refl _) Z]
    simp [Nat.card_pi]
  have Z_le : Nat.card Z * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card M ^ (card ι + 1) * loc := card_mul_pow_le hu hA L hL hcM s h_few hS
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.card_pos (α := M)) (card ι))
  calc
    Nat.card M ^ card ι *
          (Nat.card (selmerZ1 M S A L ∅) * Nat.card M ^ (#S + card (InfinitePlace K)))
      ≤ ann * (Nat.card Z * Nat.card M ^ (#S + card (InfinitePlace K))) := by
        rw [← mul_assoc, ← mul_assoc, perp]
        gcongr
    _ ≤ ann * (Nat.card M ^ (card ι + 1) * loc) := by gcongr
    _ = Nat.card M ^ card ι * (ann * Nat.card M * loc) := by ring

end New.selmerZ1

end GrhPort2

-- Lib.ClassField.GreenbergWiles.Relations
section GrhPort3

/-!
# Relations at split primes

Let `M` be a discrete Galois module with local conditions at a finite set `S` of primes; `Z(P)`
(`cocycles P`) is the group of cocycles allowed at each prime of `S`, zero at complex conjugations,
unramified outside `S ∪ P`. A relation is a function on an open normal subgroup `U` with values in
the dual of `M` that has the properties of the restriction of a dual cocycle, among them the
reciprocity law at primes that are split for `U`. The module of relations takes the place of the
dual Selmer group: at a split prime where the relation `y` is unramified, `y(φ)(z(γ))` is the local
pairing of `y` with a cocycle `z`.

* `New.SplitPrime`, `New.RelationSetting`: split primes, and the module with its local conditions.
* `New.RelationSetting.relations`: the relations off a finite set `T`; there are finitely many if
  `M` is finite.
* `New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`: one family of split primes
  gives relations at all split primes.
* `New.RelationSetting.exists_card_cocycles_le`: a lower bound for the number of relations.

Notions from other files:
* `New.IsLargeLevel.SplitPlaces`: a family `s` of distinct primes `s.v i` prime to a level `q`, with
  Frobenius elements `s.φ i` in `U` at places `s.valuationSubring i` above `s.v i`; inertia at the
  primes prime to `q` lies in `U`, and `I` is the union of the inertia groups above those primes not
  in the family. Its property `FrobeniiDetectRoots` says that an `m`-th root of a `q`-unit of the
  field of `U` that all `s.φ i` fix is fixed by `U`.
* `New.IsLargeLevel.fixedSUnits q U`: the `q`-units of the field of `U`; `New.unitsRep` is the
  Galois action on `Ωˣ`, written additively.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `m`.

## Relation to the literature

Part of a known result: Greenberg–Wiles formula, as a lower bound for the dual side. See
`Lib.ClassField.GreenbergWiles.CocycleCounts`. Source: Darmon, Diamond, Taylor, Fermat's Last
Theorem, Theorem 2.19; the case that is used is proved here.
-/

noncomputable section

namespace New

open NumberField Function Finset DiscreteModule Fintype commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

/-- A place above a prime of `K`, with a Frobenius element in the open normal subgroup `U` and a
tame generator of inertia modulo `m`. The Frobenius element is arithmetic; passing to its inverse
only changes the sign of each relation. That the prime avoids a given finite set is imposed where
the structure is used. -/
structure SplitPrime (m : ℕ) [NeZero m] (U : OpenNormalSubgroup Gal(Ω/K)) where
  /-- The prime of `K`. -/
  prime : FinPlace K
  /-- The place of `Ω` above it. -/
  place : ClosurePlace
  /-- The place lies above the prime. -/
  isPlaceOver : IsPlaceOver place prime
  /-- The Frobenius element. -/
  frob : Gal(Ω/K)
  /-- `frob` is a Frobenius element at the place. -/
  isFrob : IsFrob place prime.q frob
  /-- `frob` lies in `U`; where inertia above `prime` lies in `U`, this says that `prime` splits in
  its field. -/
  frob_mem : frob ∈ U
  /-- The inertial element. -/
  tameGenerator : Gal(Ω/K)
  /-- `tameGenerator` multiplies an `m`-th root of a uniformiser by the fixed root of unity. -/
  isTameGeneratorFor : IsTameGeneratorFor (K := K) m place tameGenerator

/-- The setting for relations among values of cocycles at split primes: a module `M` killed by `m`
and fixed by complex conjugations, an open normal subgroup `U` (`subgroup`) that fixes `M` and the
`m`-th roots of unity, and local conditions on a finite set `S` (`localPrimes`) of primes outside
which `M` is unramified. In addition `U` contains no complex conjugation. The number `m` need not be
a prime power, `S` need not contain the primes above `m`, and a local condition is a module of
functions, whose cocycles form the group `A_v`. -/
structure RelationSetting (M : DiscreteModule R Gal(Ω/K)) (m : ℕ) [NeZero m] where
  /-- The module is killed by `m`. -/
  nsmul_eq_zero (a : M) : m • a = 0
  /-- The open normal subgroup. -/
  subgroup : OpenNormalSubgroup Gal(Ω/K)
  /-- `U` fixes the module. -/
  apply_eq_of_mem : ∀ g ∈ subgroup, ∀ a : M, M.ρ g a = a
  /-- `U` fixes the `m`-th roots of unity. -/
  cyclotomicCharMod_eq_one : ∀ g ∈ subgroup, cyclotomicCharMod Ω m g = 1
  /-- `U` contains no complex conjugation. -/
  notMem_of_isComplexConj {c : Gal(Ω/K)} : IsComplexConj c → c ∉ subgroup
  /-- Complex conjugations fix the module. -/
  ρ_eq_one_of_isComplexConj {c : Gal(Ω/K)} : IsComplexConj c → M.ρ c = 1
  /-- The finite set of primes with local conditions. -/
  localPrimes : Finset (FinPlace K)
  /-- The module is unramified outside `S`. -/
  unramified : ∀ g ∈ inertiaAbove (localPrimes : Set (FinPlace K))ᶜ, M.ρ g = 1
  /-- A place of `Ω` above each prime. -/
  place : FinPlace K → ClosurePlace
  /-- The place lies above the prime. -/
  isPlaceOver (v : FinPlace K) : IsPlaceOver (place v) v
  /-- The local condition: the functions on the decomposition group that are allowed. -/
  allowed (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (place v) → M)
  /-- Local coboundaries are allowed. -/
  coboundary_le : ∀ v ∈ localPrimes, (coboundaryMap
    (M.restrictTo (decompGroup Gal(Ω/K) (place v))).ρ).range ≤ allowed v

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

/-- The group `Z(P)` of the cocycles that are allowed at each prime of `S`, vanish at complex
conjugations and are unramified outside `S ∪ P`. -/
abbrev cocycles (P : Set (FinPlace K)) : Submodule R (Gal(Ω/K) → M) :=
  selmerZ1 M D.localPrimes D.place D.allowed P

/-- The group `A_v` of the local cocycles that are allowed at `v`. -/
abbrev localCocycles (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (D.place v) → M) :=
  D.allowed v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ

/-- A relation off the finite set `T`: a continuous equivariant homomorphism `y` from `U` to
`Hom(M, ℚ/ℤ)`, extended by zero and unramified outside `T`, whose values at Frobenius elements give
a linear relation among the values of cocycles at tame generators. By global duality, the
restriction to `U` of a dual cocycle has these properties if `T` contains `S` and the primes above
`m`. -/
structure IsRelation (T : Finset (FinPlace K)) (y : Gal(Ω/K) → CharacterModule M) : Prop where
  /-- `y` is continuous for the discrete topology. -/
  isLocallyConstant : IsLocallyConstant y
  /-- `y` is extended by zero outside `U`. -/
  eq_zero_of_notMem : ∀ g ∉ D.subgroup, y g = 0
  /-- `y` is a homomorphism on `U`. -/
  map_mul : ∀ a ∈ D.subgroup, ∀ b ∈ D.subgroup, y (a * b) = y a + y b
  /-- `y (g u g⁻¹) = cyc(g) · y u ∘ g⁻¹`. -/
  map_conj (g : Gal(Ω/K)) : ∀ u ∈ D.subgroup, ∀ a : M,
    y (g * u * g⁻¹) a = (cyclotomicCharMod Ω m g : ZMod m).val • y u (M.ρ g⁻¹ a)
  /-- `y` is unramified outside `T`. -/
  unramified : ∀ τ ∈ inertiaAbove (T : Set (FinPlace K))ᶜ, y τ = 0
  /-- Reciprocity at every finite family of distinct split primes outside `T`. -/
  sum_eq_zero {J : Type} [Fintype J] (p : J → SplitPrime m D.subgroup) :
    Injective (fun j : J ↦ (p j).prime) → (∀ j : J, (p j).prime ∉ T) →
    ∀ z ∈ D.cocycles (Set.range fun j : J ↦ (p j).prime),
      ∑ j : J, y (p j).frob (z (p j).tameGenerator) = 0

/-- The module of relations off `T`. It takes the place of the group `Z*` of dual cocycles: only the
restrictions to `U` of dual cocycles are used, and only through the properties in `IsRelation`; the
set `T` may be larger than `S`. -/
def relations (T : Finset (FinPlace K)) : Submodule R (Gal(Ω/K) → CharacterModule M) where
  carrier := {y : Gal(Ω/K) → CharacterModule M.V | D.IsRelation T y}
  zero_mem' :=
    { isLocallyConstant := .const 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      map_mul := fun _ _ _ _ ↦ (add_zero _).symm
      map_conj := fun _ _ _ _ ↦ (nsmul_zero _).symm
      unramified := fun _ _ ↦ rfl
      sum_eq_zero := fun _ _ _ _ _ ↦ sum_const_zero }
  add_mem' {y y'} hy hy' :=
    { isLocallyConstant := hy.isLocallyConstant.add hy'.isLocallyConstant
      eq_zero_of_notMem := fun g hg ↦ by
        simp [hy.eq_zero_of_notMem g hg, hy'.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by
        simp [hy.map_mul a ha b hb, hy'.map_mul a ha b hb, add_add_add_comm]
      map_conj := fun g u hu a ↦ by
        change y (g * u * g⁻¹) a + y' (g * u * g⁻¹) a =
          (cyclotomicCharMod Ω m g : ZMod m).val • (y u (M.ρ g⁻¹ a) + y' u (M.ρ g⁻¹ a))
        rw [hy.map_conj g u hu, hy'.map_conj g u hu, nsmul_add]
      unramified := fun τ hτ ↦ by simp [hy.unramified τ hτ, hy'.unramified τ hτ]
      sum_eq_zero := fun p hp hT z hz ↦ by
        change ∑ j, (y (p j).frob (z (p j).tameGenerator) + y' (p j).frob (z (p j).tameGenerator)) =
          0
        simp [sum_add_distrib, hy.sum_eq_zero p hp hT z hz, hy'.sum_eq_zero p hp hT z hz] }
  smul_mem' r y hy :=
    { isLocallyConstant := hy.isLocallyConstant.comp (r • ·)
      eq_zero_of_notMem := fun g hg ↦ by simp [hy.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by simp [hy.map_mul a ha b hb]
      map_conj := fun g u hu a ↦ by simp [hy.map_conj g u hu]
      unramified := fun τ hτ ↦ by simp [hy.unramified τ hτ]
      sum_eq_zero := fun p hp hT z hz ↦ by
        simpa using hy.sum_eq_zero p hp hT (r • z) (Submodule.smul_mem _ r hz) }

/-- Membership in `relations T` is the predicate `IsRelation T`. -/
@[simp] lemma mem_relations {T : Finset (FinPlace K)} {y : Gal(Ω/K) → CharacterModule M} :
    y ∈ D.relations T ↔ D.IsRelation T y := Iff.rfl

/-- There are finitely many relations off `T`, by the finiteness of cocycles with bounded
ramification for the group `U`. -/
instance finite_relations [Finite M] (T : Finset (FinPlace K)) : Finite (D.relations T) := by
  have : Finite (CharacterModule M) := inferInstanceAs (Finite (M →+ QZ))
  let _ : TopologicalSpace (CharacterModule M) := ⊥
  have : DiscreteTopology (CharacterModule M) := ⟨rfl⟩
  -- A relation is a cocycle of `U` for the trivial action, unramified outside the primes of the
  -- field `F` of `U` above `T`.
  let F : IntermediateField K Ω := fixedFieldOf D.subgroup.toSubgroup
  let V : DiscreteModule ℤ D.subgroup.toSubgroup :=
    .of (.trivial ℤ D.subgroup.toSubgroup (CharacterModule M))
  have h_above : {w : FinPlace F | w.below K ∈ T}.Finite := by
    simpa [Set.preimage, Set.compl_ofPred, FinPlace.below] using
      tendsto_place_comap_cofinite (algebraMap K F) T.finite_toSet.compl_mem_cofinite
  refine Set.Finite.of_injOn (s := {y | D.IsRelation T y})
    (f := fun (y : Gal(Ω/K) → CharacterModule M) (u : D.subgroup.toSubgroup) ↦ y u)
    (fun y hy ↦ ?_) (fun y hy y' hy' h ↦ funext fun g ↦ ?_)
    (finite_cocycles_unramified_outside V h_above)
  · exact ⟨⟨hy.isLocallyConstant.continuous.comp continuous_subtype_val,
      fun a b ↦ hy.map_mul a a.2 b b.2⟩,
      fun w hw A hA τ hτ ↦ hy.unramified τ ⟨w.below K, hw, A, hA.isPlaceOver_below, hτ⟩⟩
  · by_cases hg : g ∈ D.subgroup
    · exact congrFun h ⟨g, hg⟩
    · rw [hy.eq_zero_of_notMem g hg, hy'.eq_zero_of_notMem g hg]

lemma cocycles_mono : Monotone D.cocycles := fun _ _ hP _ ⟨⟨hz_cocycle, hz_unram⟩, hz_local⟩ ↦
  ⟨⟨hz_cocycle, fun τ ⟨v, hv, hτ⟩ ↦
    hz_unram τ ⟨v, fun h ↦ hv (Set.union_subset_union_right _ hP h), hτ⟩⟩, hz_local⟩

include D in
lemma val_one_nsmul (a : M) : (1 : ZMod m).val • a = a := by
  let : Module (ZMod m) M := AddCommGroup.zmodModule D.nsmul_eq_zero
  simp [← Nat.cast_smul_eq_nsmul (ZMod m)]

section Family

open IsLargeLevel Set

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- Let the primes of `S` divide `q`. A cocycle in `Z(P)` vanishes at a tame generator at the split
prime `s.v i` when `s.v i ∉ P`, since it is unramified there. -/
lemma apply_eq_zero_of_notMem (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I D.subgroup J) {i : J} {γ : Gal(Ω/K)}
    (hγ : IsTameGeneratorFor (K := K) m (s.valuationSubring i) γ) {P : Set (FinPlace K)}
    {z : Gal(Ω/K) → M} (hz : z ∈ D.cocycles P) (hi : s.v i ∉ P) : z γ = 0 := by
  obtain ⟨⟨-, hz_unram⟩, -⟩ := hz
  obtain ⟨hγ_inertia, -⟩ := hγ
  have hi_notMem_S : s.v i ∉ D.localPrimes := fun h ↦ s.level_notMem i (hS _ h)
  exact hz_unram γ
    ⟨s.v i, not_or_intro hi_notMem_S hi, s.valuationSubring i, s.isPlaceOver i, hγ_inertia⟩

/-- Let the primes of `S` divide `q`, let the split primes `s` have tame generators `γ n`, and let
`s.φ j * (g * s.φ k * g⁻¹)` act like `s.φ i` on the `m`-th roots of the `q`-units fixed by `U`.
Then some cocycle in `Z(range s.v)` has the values `a`, `-a`, `-cyc(g) g⁻¹ a` at `γ i`, `γ j`,
`γ k` (added where indices coincide) and `0` at the other `γ n`. -/
lemma exists_cocycle_three_values (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} [Fintype J] [DecidableEq J] (s : SplitPlaces m q I D.subgroup J) {γ : J → Gal(Ω/K)}
    (hγ : ∀ i : J, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) {i j k : J}
    {g : Gal(Ω/K)}
    (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ∃ z ∈ D.cocycles (range s.v), ∀ n : J, z (γ n) =
      (if n = i then a else 0) - (if n = j then a else 0) -
        if n = k then (cyclotomicCharMod Ω m g : ZMod m).val • M.ρ g⁻¹ a else 0 := by
  let : Module (ZMod m) M := AddCommGroup.zmodModule D.nsmul_eq_zero
  obtain ⟨⟨P₀, z⟩, hP, z_val⟩ := selmerZ1.exists_three_values s hγ D.apply_eq_of_mem
    D.notMem_of_isComplexConj hφ a
  refine ⟨z, selmerZ1.trivialised_mem_selmer D.unramified D.isPlaceOver D.allowed D.coboundary_le
    D.ρ_eq_one_of_isComplexConj s hS hP, fun n ↦ ?_⟩
  simpa [← Nat.cast_smul_eq_nsmul (ZMod m)] using z_val n

/-- Let the primes of `S` divide `q`, let the split primes `s` be indexed by the cosets of `O`, and
let `ν`, a character of `M` for each coset of `O`, kill the values at their tame generators `γ i` of
the cocycles in `Z(range s.v)`. If `s.φ j * (g * s.φ k * g⁻¹)` acts like `s.φ i` on the `m`-th roots
of the `q`-units fixed by `U`, then `ν i = ν j + cyc(g) · (ν k ∘ g⁻¹)`. -/
lemma form_eq_add (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {i j k : Gal(Ω/K) ⧸ O.toSubgroup} {g : Gal(Ω/K)}
    (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ν i a = ν j a + (cyclotomicCharMod Ω m g : ZMod m).val • ν k (M.ρ g⁻¹ a) := by
  classical
  obtain ⟨z, hz, z_val⟩ := D.exists_cocycle_three_values hS s hγ hφ a
  -- Substitute the values of `z` into `∑ n, ν n (z (γ n)) = 0`.
  simpa [z_val, apply_ite (ν _), sub_eq_iff_eq_add'] using hν z hz

/-- Let the primes of `S` divide `q`, let elements in one coset of `O` act alike on the `m`-th roots
of the `q`-units fixed by `U`, let the split primes `s` be indexed by the cosets of `O`, let the
Frobenius element at the coset of `g ∈ U` lie in that coset, and let `ν` kill the values at the tame
generators `γ i` of the cocycles in `Z(range s.v)`. Then the coefficient of `ν` at the trivial coset
is zero. -/
lemma form_one_eq_zero (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    (a : M) : ν 1 a = 0 := by
  have h_coset : (s.φ 1 : Gal(Ω/K) ⧸ O.toSubgroup) = ↑(s.φ 1 * (1 * s.φ 1 * 1⁻¹)) := by
    simpa using φ_coset 1
  have h_add : ν 1 a = ν 1 a + ν 1 a := by
    simpa [← map_nsmul, D.val_one_nsmul] using D.form_eq_add hS hγ hν (hO _ _ h_coset) a
  exact left_eq_add.1 h_add

/-- Let the primes of `S` divide `q`, let elements in one coset of `O` act alike on the `m`-th roots
of the `q`-units fixed by `U`, let the split primes `s` be indexed by the cosets of `O` with
`s.φ g ∈ g O` for `g ∈ U`, and let `ν` kill the values at the tame generators `γ i` of the cocycles
in `Z(range s.v)`. Then the coefficient of `ν` at the coset of an element `τ` of the inertia group
at a place `A` above a prime `v` that does not divide `q` is zero. -/
lemma form_eq_zero_of_mem_inertiaGroup (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {v : FinPlace K} (hv : ↑q ∉ v.asIdeal) {A : ClosurePlace} (hA : IsPlaceOver A v)
    {τ : Gal(Ω/K)} (hτ : τ ∈ inertiaGroup Gal(Ω/K) A) (a : M) : ν τ a = 0 := by
  -- `τ` lies in `U` and fixes the `m`-th roots of the `q`-units, as `s.φ 1` does.
  have φ_one : s.φ 1 ∈ O.toSubgroup := by simpa using φ_coset 1
  have hτU : τ ∈ D.subgroup := s.inertiaGroup_le hv hA hτ
  have hm_notMem : ↑m ∉ v.asIdeal := hv ∘ v.asIdeal.mem_of_dvd s.dvd_level.natCast
  have τ_fix (y : DiscreteUnits Ω) (hy : m • y ∈ fixedSUnits q D.subgroup) : unitsRep τ y = y := by
    obtain ⟨hy_units, hy_fixed⟩ := hy
    have hy_fix : τ • ((m • y).toMul : Ω) = (m • y).toMul :=
      congrArg (fun x : DiscreteUnits Ω ↦ (x.toMul : Ω)) (hy_fixed ⟨τ, hτU⟩)
    exact DiscreteUnits.ext <| Cohomology.inertia_fixes_root_of_unit hτ
      (hA.valuation_natCast_eq_one_iff.2 hm_notMem) (by simp)
      (hy_units A (hA.valuation_natCast_eq_one_iff.2 hv)) hy_fix
  have hφ (y : DiscreteUnits Ω) (hy : m • y ∈ fixedSUnits q D.subgroup) :
      unitsRep (s.φ 1 * (1 * s.φ 1 * 1⁻¹)) y = unitsRep (s.φ τ) y := by
    have h_coset : ((s.φ 1 * (1 * s.φ 1 * 1⁻¹) : Gal(Ω/K)) : Gal(Ω/K) ⧸ O.toSubgroup) =
        ↑(1 : Gal(Ω/K)) := by simp [φ_one]
    rw [← hO _ _ (φ_coset τ hτU) y hy, τ_fix y hy, ← hO _ _ h_coset y hy]
    simp
  simpa [D.form_one_eq_zero hS hO φ_coset hγ hν] using D.form_eq_add hS hγ hν hφ a

/-- In the relation setting `D` (with `M` killed by `m`, the subgroup `U`, and local conditions at
the finite set `S`), write `Z(P)` for the cocycles that are allowed at each prime of `S`, vanish at
complex conjugations and are unramified outside `S ∪ P`. Let the primes of `S` divide `q`, let
elements in one coset of `O` act alike on the `m`-th roots of the `q`-units fixed by `U`, let the
split primes `s` be indexed by the cosets of `O` with `s.φ g ∈ g O` for `g ∈ U`, and let `ν` kill
the values at the tame generators `γ i` of the cocycles in `Z(range s.v)`. Then for any family `p`
of distinct split primes, prime to `q` and different from those of `s`, and any cocycle `x` in `Z`
of the primes of `p`, we have `∑ j, ν (p j).frob (x (p j).tameGenerator) = 0` (`ν` taken at the
coset of `(p j).frob` modulo `O`). -/
lemma form_sum_eq_zero (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {J : Type} [Fintype J] (p : J → SplitPrime m D.subgroup)
    (p_inj : Injective fun j : J ↦ (p j).prime) (p_notMem : ∀ j : J, ↑q ∉ (p j).prime.asIdeal)
    (p_ne : ∀ (i : Gal(Ω/K) ⧸ O.toSubgroup) (j : J), s.v i ≠ (p j).prime) {x : Gal(Ω/K) → M}
    (hx : x ∈ D.cocycles (range fun j : J ↦ (p j).prime)) : ∑ j : J,
      ν (p j).frob (x (p j).tameGenerator) = 0 := by
  classical
  -- Join the primes `p j` to the family `s` and move the ramification of `x` from `p j` to the
  -- primes of `s` at the coset of its Frobenius element and at `1`, where `ν` is zero.
  have φ_one : s.φ 1 ∈ O.toSubgroup := by simpa using φ_coset 1
  let v' : (Gal(Ω/K) ⧸ O.toSubgroup) ⊕ J → FinPlace K :=
    Sum.elim s.v fun j ↦ (p j).prime
  let I' : Set Gal(Ω/K) := {g | ∃ w : FinPlace K, ↑q ∉ w.asIdeal ∧ w ∉ range v' ∧
    ∃ B : ClosurePlace, IsPlaceOver B w ∧ g ∈ inertiaGroup Gal(Ω/K) B}
  let s' : SplitPlaces m q I' D.subgroup ((Gal(Ω/K) ⧸ O.toSubgroup) ⊕ J) :=
    { s with
      v := v'
      v_injective := s.v_injective.sumElim p_inj p_ne
      level_notMem := Sum.forall.2 ⟨s.level_notMem, p_notMem⟩
      valuationSubring := Sum.elim s.valuationSubring fun j ↦ (p j).place
      isPlaceOver := Sum.forall.2 ⟨s.isPlaceOver, fun j ↦ (p j).isPlaceOver⟩
      φ := Sum.elim s.φ fun j ↦ (p j).frob
      isFrob := Sum.forall.2 ⟨s.isFrob, fun j ↦ ⟨(p j).isFrob, (p j).frob_mem⟩⟩
      mem_inertia_iff _ := Iff.rfl }
  have hγ' : ∀ n : (Gal(Ω/K) ⧸ O.toSubgroup) ⊕ J,
      IsTameGeneratorFor (K := K) m (s'.valuationSubring n)
        (Sum.elim γ (fun j ↦ (p j).tameGenerator) n) :=
    Sum.forall.2 ⟨hγ, fun j ↦ (p j).isTameGeneratorFor⟩
  have move (j : J) : ∃ z ∈ D.cocycles (range s'.v),
      (∀ b : J, z (p b).tameGenerator = if b = j then x (p j).tameGenerator else 0) ∧
        ∑ i, ν i (z (γ i)) = -ν (p j).frob (x (p j).tameGenerator) := by
    have h_coset : (s'.φ (.inr j) : Gal(Ω/K) ⧸ O.toSubgroup) =
        ↑(s'.φ (.inl (p j).frob) * (1 * s'.φ (.inl 1) * 1⁻¹)) := by
      simp [s', φ_coset, (p j).frob_mem, φ_one]
    obtain ⟨z, hz, z_val⟩ := D.exists_cocycle_three_values hS s' hγ' (hO _ _ h_coset)
      (x (p j).tameGenerator)
    have z_γ (i : Gal(Ω/K) ⧸ O.toSubgroup) : z (γ i) =
        -(if i = (p j).frob then x (p j).tameGenerator else 0) -
          if i = 1 then (1 : ZMod m).val • x (p j).tameGenerator else 0 := by
      simpa using z_val (.inl i)
    exact ⟨z, hz, fun b ↦ by simpa using z_val (.inr b),
      by simp [z_γ, apply_ite (ν _), D.form_one_eq_zero hS hO φ_coset hγ hν]⟩
  choose z z_mem z_at_p ν_sum_z using move
  -- `x - ∑ j, z j` vanishes at the tame generators of the `p j`, so it is unramified there.
  have diff_mem : x - ∑ j, z j ∈ D.cocycles (range s.v) := by
    obtain ⟨⟨cocycle, unram⟩, rest⟩ : x - ∑ j, z j ∈ D.cocycles (range s'.v) :=
      sub_mem (D.cocycles_mono (by
        rintro _ ⟨j, rfl⟩
        exact ⟨Sum.inr j, rfl⟩) hx) (sum_mem fun j _ ↦ z_mem j)
    refine ⟨⟨cocycle, fun τ ⟨w, hw, B, hB, hτ⟩ ↦ ?_⟩, rest⟩
    by_cases hwp : w ∈ range fun j ↦ (p j).prime
    · obtain ⟨j, hj⟩ := hwp
      let : Module (ZMod m) M := AddCommGroup.zmodModule D.nsmul_eq_zero
      exact s'.apply_inertia_eq_zero (V := M) hB (i := .inr j) hj (p j).isTameGeneratorFor
        ⟨x - ∑ b, z b, cocycle⟩ D.apply_eq_of_mem (by simp [z_at_p]) hτ
    · refine unram τ ⟨w, ?_, B, hB, hτ⟩
      rintro (h_local | ⟨ix, hix⟩)
      · exact hw (Or.inl h_local)
      · cases ix with
        | inl i => exact hw (Or.inr ⟨i, hix⟩)
        | inr j => exact hwp ⟨j, hix⟩
  have x_γ (i : Gal(Ω/K) ⧸ O.toSubgroup) : x (γ i) = 0 :=
    D.apply_eq_zero_of_notMem hS s (hγ i) hx fun ⟨j, hj⟩ ↦ p_ne i j hj.symm
  calc ∑ j, ν (p j).frob (x (p j).tameGenerator) = -∑ j, ∑ i, ν i (z j (γ i)) := by simp [ν_sum_z]
    _ = ∑ i, ν i ((x - ∑ j, z j) (γ i)) := by
      rw [sum_comm]
      simp [x_γ]
    _ = 0 := hν _ diff_mem

/-- Let the primes of `S` (of `D`) divide `q`, let elements in one coset of `O` act alike on the
`m`-th roots of the `q`-units fixed by `U`, and let the split primes `s` be indexed by the cosets of
`O` with `s.φ g ∈ g O` for `g ∈ U`. Let `ν` kill the values at the tame generators `γ i` of the
cocycles in `Z(range s.v)`, which are allowed on `S`, zero at complex conjugations, and unramified
off `S` and the `s.v i`. Then `g ↦ ν (g O)` on `U`, zero off `U`, is a relation off any finite `T`
containing the primes dividing `q` and those of `s`: a continuous equivariant map to `Hom(M, ℚ/ℤ)`,
unramified off `T`, whose Frobenius values give linear relations among cocycle values at tame
generators. -/
lemma isRelation_ite_form (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    [DecidablePred (· ∈ D.subgroup)] {T : Finset (FinPlace K)}
    (hqT : ∀ v : FinPlace K, ↑q ∈ v.asIdeal → v ∈ T)
    (hsT : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, s.v i ∈ T) :
    D.IsRelation T fun g : Gal(Ω/K) ↦ if g ∈ D.subgroup then ν g else 0 := by
  have ν_conj (g : Gal(Ω/K)) {a b : Gal(Ω/K)} (ha : a ∈ D.subgroup) (hb : b ∈ D.subgroup) (x : M) :
      ν ↑(a * (g * b * g⁻¹)) x = ν a x + (cyclotomicCharMod Ω m g : ZMod m).val • ν b
        (M.ρ g⁻¹ x) := by
    refine D.form_eq_add hS hγ hν (hO _ _ ?_) x
    rw [φ_coset _ (mul_mem ha (D.subgroup.isNormal'.conj_mem b hb g))]
    simp [φ_coset, ha, hb]
  refine
    { isLocallyConstant := ?_
      eq_zero_of_notMem := fun g hg ↦ ite_eq_right hg
      map_mul := fun a ha b hb ↦ ?_
      map_conj := fun g u hu a ↦ ?_
      unramified := fun τ ⟨v, hv, A, hA, hτ⟩ ↦ ?_
      sum_eq_zero := fun p p_inj hp x hx ↦ ?_ }
  · -- The function depends only on the cosets of `g` modulo `U` and `O`.
    let f (c : (Gal(Ω/K) ⧸ D.subgroup.toSubgroup) × (Gal(Ω/K) ⧸ O.toSubgroup)) :
      CharacterModule M :=
      if c.1 = 1 then ν c.2 else 0
    have h_eq (g : Gal(Ω/K)) : (if g ∈ D.subgroup then ν g else 0) = f (g, g) :=
      if_congr (QuotientGroup.eq_one_iff g).symm rfl rfl
    rw [funext h_eq]
    exact .comp ((IsLocallyConstant.iff_continuous _).2 (by fun_prop)) f
  · ext x
    simp only [ha, hb, mul_mem ha hb, ite_true]
    change ν ↑(a * b) x = ν a x + ν b x
    simpa [← map_nsmul, D.val_one_nsmul] using ν_conj 1 ha hb x
  · have h_conj : g * u * g⁻¹ ∈ D.subgroup := D.subgroup.isNormal'.conj_mem u hu g
    simpa [hu, h_conj, D.form_one_eq_zero hS hO φ_coset hγ hν] using ν_conj g D.subgroup.one_mem hu
      a
  · have ν_τ : ν τ = 0 :=
      DFunLike.ext _ _ (D.form_eq_zero_of_mem_inertiaGroup hS hO φ_coset hγ hν
        (fun h ↦ hv (hqT v h)) hA hτ)
    simp [ν_τ]
  · simp only [(p _).frob_mem, ite_true]
    exact D.form_sum_eq_zero hS hO φ_coset hγ hν p p_inj (fun j h ↦ hp j (hqT _ h))
      (fun i j h ↦ hp j (by simpa [← h] using hsT i)) hx

/-- Let the primes of `S` divide `q`, let elements in one coset of `O` act alike on the `m`-th roots
of the `q`-units fixed by `U`, let the split primes `s` be indexed by the cosets of `O` with
`s.φ g ∈ g O` for `g ∈ U`, and let `ν` kill the values at the tame generators `γ i` of the cocycles
in `Z(range s.v)`. Then the coefficient of `ν` at the coset of the Frobenius element `s.φ i` is the
coefficient at `i`. -/
lemma form_frobenius_eq (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    (i : Gal(Ω/K) ⧸ O.toSubgroup) : ν (s.φ i) = ν i := by
  -- Compare the coefficients at `i`, at the coset of `s.φ i` and at `1`.
  have φ_one : s.φ 1 ∈ O.toSubgroup := by simpa using φ_coset 1
  obtain ⟨-, hi_mem⟩ := s.isFrob i
  have hi : (s.φ i : Gal(Ω/K) ⧸ O.toSubgroup) = ↑(s.φ (s.φ i) * (1 * s.φ 1 * 1⁻¹)) := by
    simp [φ_coset, hi_mem, φ_one]
  ext a
  simp [D.form_eq_add hS hγ hν (hO _ _ hi), D.form_one_eq_zero hS hO φ_coset hγ hν]

end Family

/-- The natural number `p` can be avoided: it is prime to `m`, no prime of `S` divides it, and the
primes dividing it are unramified in the field of `U`. -/
structure Avoids (p : ℕ) : Prop where
  /-- `p` is prime to the modulus. -/
  coprime : m.Coprime p
  /-- No prime of `S` divides `p`. -/
  notMem : ∀ v ∈ D.localPrimes, ↑p ∉ v.asIdeal
  /-- The primes dividing `p` are unramified in the field of `U`. -/
  inertiaGroup_le (v : FinPlace K) (hv : ↑p ∈ v.asIdeal) (B : ClosurePlace)
    (hB : IsPlaceOver B v) : inertiaGroup Gal(Ω/K) B ≤ D.subgroup

lemma avoids_one : D.Avoids 1 :=
  have h_one (v : FinPlace K) : ((1 : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    simpa using (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top
  ⟨m.coprime_one_right, fun v _ ↦ h_one v, fun v hv ↦ absurd hv (h_one v)⟩

open IsLargeLevel in
/-- One family of split primes gives relations at all split primes. Let `p` be a natural number
that can be avoided. There are a level `q`, a finite family `s` of split primes with Frobenius
elements `s.φ i` and tame generators `γ i`, and a finite set `T ⊇ S` of primes not dividing `p`,
such that every linear form `ν` that kills the values at the `γ i` of the cocycles in
`Z(range s.v)` consists of the values of a relation off `T` at the `s.φ i`. Moreover the primes of
`S` divide `q`, and an `m`-th root of a `q`-unit of the field of `U` that all `s.φ i` fix is fixed
by `U`. The set `I` is the union of the inertia groups above the primes that are prime to `q` and
not in the family. The proof rests on Artin's reciprocity law for Kummer characters of units, in
place of the reciprocity law for local pairings. -/
theorem exists_splitPlaces_forall_exists_mem_relations {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ (q : ℕ) (_ : NeZero q) (ι : Type) (_ : Fintype ι) (I : Set Gal(Ω/K))
      (s : SplitPlaces m q I D.subgroup ι) (γ : ι → Gal(Ω/K)) (T : Finset (FinPlace K)),
      -- (a) the primes of `S` divide `q`
      (∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) ∧
      -- (b) `T` contains `S`
      D.localPrimes ⊆ T ∧
      -- (c) no prime of `T` divides `p`
      (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
      -- (d) `U` fixes the `m`-th roots of `q`-units of its field that all `s.φ i` fix
      s.FrobeniiDetectRoots ∧
      -- (e) `γ i` is a tame generator of inertia at the `i`-th prime
      (∀ i : ι, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) ∧
      -- (f) a form that kills the values of the cocycles at the `γ i` comes from a relation off `T`
      ∀ ν : ι → CharacterModule M,
        (∀ z ∈ D.cocycles (Set.range s.v), ∑ i : ι, ν i (z (γ i)) = 0) →
        ∃ y ∈ D.relations T, ∀ i : ι, y (s.φ i) = ν i := by
  classical
  -- Take `q` large, `O` open normal fixing the `m`-th roots of the `q`-units fixed by `U`, and one
  -- split prime for each coset of `O`, with Frobenius element in that coset if it meets `U`.
  obtain ⟨q, hq, hqp, hS, exists_spl⟩ := selmerZ1.exists_splitPlaces_frob_mem_coset
    D.cyclotomicCharMod_eq_one D.localPrimes
    hp.coprime hp.notMem hp.inertiaGroup_le
  obtain ⟨O, hO⟩ : ∃ O : OpenNormalSubgroup Gal(Ω/K),
      ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
        ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y :=
    selmerZ1.exists_fix_roots_of_units D.subgroup q
  let : Fintype (Gal(Ω/K) ⧸ O.toSubgroup) := ofFinite _
  obtain ⟨I, s, hsp, φ_coset⟩ : ∃ (I : Set Gal(Ω/K))
      (s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)),
      (∀ i : Gal(Ω/K) ⧸ O.toSubgroup, ↑p ∉ (s.v i).asIdeal) ∧
      ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g := exists_spl O
  have exists_tame (i : Gal(Ω/K) ⧸ O.toSubgroup) :
      ∃ γ : Gal(Ω/K), IsTameGeneratorFor (K := K) m (s.valuationSubring i) γ :=
    exists_isTameGeneratorFor Gal(Ω/K) m (s.isPlaceOver i)
  choose γ hγ using exists_tame
  -- `T` consists of the primes dividing `q` and the primes of the family.
  let T : Finset (FinPlace K) :=
    ((finite_natCast_mem (K := K) q).union (Set.finite_range s.v)).toFinset
  have hqT (v : FinPlace K) (hv : ↑q ∈ v.asIdeal) : v ∈ T := by simp [T, hv]
  have hsT (i : Gal(Ω/K) ⧸ O.toSubgroup) : s.v i ∈ T := by simp [T]
  have hTp (v : FinPlace K) (hv : v ∈ T) : ↑p ∉ v.asIdeal := by
    obtain hqv | ⟨i, rfl⟩ : ↑q ∈ v.asIdeal ∨ v ∈ Set.range s.v := by simpa [T] using hv
    · exact natCast_notMem_of_coprime hqp hqv
    · exact hsp i
  have h_detect : s.FrobeniiDetectRoots := fun y hy h_fix g hg ↦ by
    -- `g ∈ U` acts on `y` as the Frobenius element in its coset.
    rw [hO _ _ (φ_coset g hg) y hy, h_fix]
  refine ⟨q, hq, _, inferInstance, I, s, γ, T, hS, fun v hv ↦ hqT v (hS v hv), hTp, h_detect, hγ,
    fun ν hν ↦ ?_⟩
  -- The relation is `g ↦ ν (g O)` on `U`; its value at each Frobenius element is the one of `ν`.
  refine ⟨_, D.isRelation_ite_form hS hO φ_coset hγ hν hqT hsT, fun i ↦ ?_⟩
  obtain ⟨-, hi_mem⟩ := s.isFrob i
  simp only [ite_eq_left hi_mem, D.form_frobenius_eq hS hO φ_coset hγ hν i]

/-- A case of the formula of Greenberg and Wiles (Darmon–Diamond–Taylor, Theorem 2.19), giving only
a lower bound. Let `K` be totally complex, `M` finite and killed by `ℓ ^ r` with `r ≠ 0`, and let
`σ` fix the `ℓ`-power roots of unity, be central modulo `U` and fix no nonzero element of `M`. If
`p` can be avoided, there is a finite set `T ⊇ S` of primes not dividing `p` with `#Z(∅) · #M ^
(#S + r₂) ≤ #(relations off T) · #M · ∏_{v ∈ S} #A_v`, where `A_v` (`localCocycles v`) is the group
of allowed local cocycles at `v` and `r₂` is the number of infinite places. The factor `#M` comes
from the `#M` coboundaries, which are the dual cocycles vanishing on `U`. -/
theorem exists_card_cocycles_le {ℓ r : ℕ} [Fact ℓ.Prime] [IsTotallyComplex K] [Finite M]
    (D : RelationSetting M (ℓ ^ r)) (hr : r ≠ 0) {σ : Gal(Ω/K)} (hσ_cyc : cyclotomicChar Ω ℓ σ = 1)
    (hσ_comm : ∀ g : Gal(Ω/K), ⁅σ, g⁆ ∈ D.subgroup) (hσ_fix : ∀ a : M, M.ρ σ a = a → a = 0)
    {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ T : Finset (FinPlace K), D.localPrimes ⊆ T ∧ (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
      Nat.card (D.cocycles ∅) * Nat.card M ^ (#D.localPrimes + card (InfinitePlace K)) ≤
        Nat.card (D.relations T) * Nat.card M * ∏ v ∈ D.localPrimes,
          Nat.card (D.localCocycles v) := by
  obtain ⟨q, _, ι, _, I, s, γ, T, hS, hST, hTp, h_detect, hγ, h_forms⟩ :=
    D.exists_splitPlaces_forall_exists_mem_relations hp
  refine ⟨T, hST, hTp, ?_⟩
  -- There are few trivialised cocycles, hence many forms that kill the values at the `γ i`.
  have h_inj : Injective ⇑(M.ρ σ - ((1 : ℕ) : Module.End R M)) :=
    (injective_iff_map_eq_zero _).2 fun a ha ↦ hσ_fix a (by simpa [sub_eq_zero] using ha)
  have h_few : M.HasFewCocycles (PlaceAboveLevel q) I (card ι + 1) :=
    s.hasFewCocycles_of_central hr ⟨inferInstance, D.nsmul_eq_zero, D.apply_eq_of_mem, h_inj⟩
      hσ_cyc hσ_comm h_detect
  let F : Set (ι → M →+ QZ) := {ν | ∀ z ∈ D.cocycles (Set.range s.v), ∑ i, ν i (z (γ i)) = 0}
  have h_count : Nat.card (D.cocycles ∅) * Nat.card M ^ (#D.localPrimes + card (InfinitePlace K)) ≤
      Nat.card F * Nat.card M * ∏ v ∈ D.localPrimes, Nat.card (D.localCocycles v) :=
    selmerZ1.card_relations_ge D.unramified D.isPlaceOver D.allowed D.coboundary_le
      D.ρ_eq_one_of_isComplexConj s γ hS h_few (D.cocycles_mono (Set.empty_subset _))
      fun z hz i ↦ D.apply_eq_zero_of_notMem hS s (hγ i) hz (Set.notMem_empty _)
  -- Every form is the restriction of a relation to the Frobenius elements.
  have h_le : Nat.card F ≤ Nat.card (D.relations T) := by
    choose y hy y_val using fun ν : F ↦ h_forms ν.1 ν.2
    refine Nat.card_le_card_of_injective (fun ν : F ↦ ⟨y ν, hy ν⟩) fun ν ν' h ↦
      Subtype.ext (funext fun i ↦ ?_)
    rw [← y_val ν i, ← y_val ν' i, Subtype.mk.inj h]
  exact h_count.trans (by gcongr)

end RelationSetting

end New

end

end GrhPort3

-- Lib.ClassField.GreenbergWiles.RelationsModL
section GrhPort4

/-!
# Relations modulo ℓ

A lower bound for the number of reductions modulo `ℓ` of the relations off a finite set `T` of
primes, for a module whose submodule of points killed by `ℓ` has order `ℓ`. Here the forms on the
points killed by `ℓ` are lifted to relations, and the cocycles killed by `ℓ` are bounded by the
count for `M[ℓ]`.

* `New.RelationSetting.reductions`: the reductions modulo `ℓ` of the relations off `T`.
* `New.RelationSetting.exists_pow_le_card_reductions`: the lower bound for their number.

Notions from other files:
* `New.RelationSetting`: a module `M` over `Gal(Ω/K)`, where `Ω` is the fixed algebraic closure in
  which the number field `K` is embedded (`EmbeddedNumberField K`), unramified outside a finite set
  `S` of primes and with trivial complex conjugations, with a chosen place `D.place v` above each
  prime `v`, with local conditions at `S` on its decomposition group that contain the coboundaries,
  and an open normal subgroup `U` that fixes `M` and the `m`-th roots of unity;
* `New.RelationSetting.cocycles`: the cocycles that satisfy the local conditions, vanish at complex
  conjugations and are unramified outside `S` and a given set of primes;
* `New.RelationSetting.relations`: the functions, supported on `U`, with values in the characters of
  `M`, that have the properties of restrictions of dual cocycles; those off `T` satisfy the
  reciprocity law with the cocycles ramified at finitely many split primes outside `T`;
* `New.IsLargeLevel.SplitPlaces`: a family of primes prime to the level that split in the field of
  an open normal subgroup, with places above them and Frobenius elements.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

noncomputable section

namespace New

open NumberField Function Finset DiscreteModule Fintype Subgroup IsLargeLevel

/-- The image of a finite abelian group has no more points killed by `ℓ` than the group. -/
lemma card_torsionBy_le_of_surjective {Y B : Type} [AddCommGroup Y] [AddCommGroup B] [Finite Y]
    (ℓ : ℕ) {p : Y →+ B} (hp : Surjective p) :
    Nat.card (Submodule.torsionBy ℕ B ℓ) ≤ Nat.card (Submodule.torsionBy ℕ Y ℓ) := by
  have : Finite B := .of_surjective p hp
  let mulY : Y →+ Y := ℓ • .id Y
  let mulB : B →+ B := ℓ • .id B
  have h_map : mulY.range.map p = mulB.range := by
    ext b
    simp [mulY, mulB, hp.exists]
  calc Nat.card mulB.ker = mulB.range.index := AddSubgroup.index_range.symm
    _ ≤ mulY.range.index := Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
      (by simpa only [h_map] using mulY.range.index_map_dvd hp)
    _ = Nat.card mulY.ker := AddSubgroup.index_range

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

/-- The reductions modulo `ℓ` of the relations off `T`, with values in `M* / ℓ M*`. -/
def reductions (ℓ : ℕ) (T : Finset (FinPlace K)) :
    Submodule R (Gal(Ω/K) → QuotSMulTop (ℓ : R) (CharacterModule M)) :=
  (D.relations T).map ((Submodule.mkQ _).compLeft Gal(Ω/K))

/-- If `M` is finite, then `D.reductions ℓ T` is finite, as the image of the finite set
`D.relations T`. -/
instance finite_reductions [Finite M] (ℓ : ℕ) (T : Finset (FinPlace K)) :
    Finite (D.reductions ℓ T) :=
  Set.Finite.image _ (D.finite_relations T)

/-- Two characters of `M` that are congruent modulo `ℓ` agree on the points killed by `ℓ`. -/
lemma apply_eq_of_mkQ_eq {ℓ : ℕ} {χ χ' : CharacterModule M}
    (h_mk : (Submodule.Quotient.mk χ : QuotSMulTop (ℓ : R) (CharacterModule M)) =
      Submodule.Quotient.mk χ') {a : M} (ha : ℓ • a = 0) : χ a = χ' a := by
  -- The difference `χ - χ'` lies in `ℓ • M*`, so it is `ℓ • η` for some character `η`.
  obtain ⟨η, -, hη⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ((Submodule.Quotient.eq _).1 h_mk)
  have h_val : η ((ℓ : R) • a) = χ a - χ' a := DFunLike.congr_fun hη a
  rwa [Nat.cast_smul_eq_nsmul, ha, map_zero, eq_comm, sub_eq_zero] at h_val

/-- In the relation setting `D` with `M` finite, let `P` be a finite set of finite places, and let
`γ` and `φ` be families of Galois elements indexed by `ι`. Let `D.cocycles P` be the cocycles
allowed at `S`, vanishing at complex conjugations and unramified outside `S ∪ P`. Suppose every
family `ν` of characters of `M` that kills the families `i ↦ z (γ i)` for all `z` in `D.cocycles P`
is the family of values at the `φ i` of a relation off `T` (an element of `D.relations T`). Then
`#M[ℓ] ^ #ι` is at most the number of reductions modulo `ℓ` of the relations off `T` (with values in
`M* / ℓ M*`), times the number of cocycles in `D.cocycles P` killed by `ℓ`. -/
lemma pow_le_card_reductions_mul [Finite M] (ℓ : ℕ) {ι : Type} [Fintype ι]
    {φ γ : ι → Gal(Ω/K)} {P : Set (FinPlace K)} (hP : P.Finite) {T : Finset (FinPlace K)}
    (h_forms : ∀ ν : ι → CharacterModule M, (∀ z ∈ D.cocycles P, ∑ i : ι, ν i (z (γ i)) = 0) →
      ∃ y ∈ D.relations T, ∀ i : ι, y (φ i) = ν i) :
    Nat.card {a : M // ℓ • a = 0} ^ card ι ≤
      Nat.card (D.reductions ℓ T) * Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) := by
  classical
  -- Let `B ⊆ M ^ ι` be the group of the families of values at the `γ i`. A character of `M[ℓ] ^ ι`
  -- that kills `B[ℓ]` extends to a character of `M ^ ι` that kills `B`, so it comes from a
  -- relation, whose reduction determines it.
  have : Finite (D.cocycles P) :=
    (selmerZ1.finite_unramified_cocycles M (D.localPrimes.finite_toSet.union hP)).subset inf_le_left
  let values : D.cocycles P →+ ι → M := .mk' (fun z i ↦ z.1 (γ i)) fun _ _ ↦ rfl
  -- `X = M[ℓ] ^ ι` maps by `f` to `M ^ ι / B`, with kernel `B[ℓ]`.
  let X : AddSubgroup (ι → M) := (ℓ • AddMonoidHom.id (ι → M)).ker
  let f : X →+ (ι → M) ⧸ values.range := (QuotientAddGroup.mk' _).comp X.subtype
  have h_rel (χ : X ⧸ f.ker →+ QZ) : ∃ y ∈ D.relations T, ∀ x : X, ∑ i, y (φ i) (x.1 i) = χ x := by
    obtain ⟨η, hη⟩ : ∃ η : (ι → M) ⧸ values.range →+ QZ, ∀ x : X, η (f x) = χ x :=
      QZ.exists_extend f (χ.comp (QuotientAddGroup.mk' _)) fun x hx ↦ by
        simp [(QuotientAddGroup.eq_zero_iff x).2 hx]
    let ν (i : ι) : M →+ QZ := η.comp ((QuotientAddGroup.mk' _).comp (.single (fun _ ↦ M) i))
    have ν_sum (x : ι → M) : ∑ i, ν i (x i) = η x := by
      conv_rhs => rw [← univ_sum_single x]
      simp [ν]
    have ν_kills (z : Gal(Ω/K) → M) (hz : z ∈ D.cocycles P) : ∑ i, ν i (z (γ i)) = 0 := by
      have h_mem : (fun i ↦ z (γ i)) ∈ values.range := ⟨⟨z, hz⟩, rfl⟩
      rw [ν_sum, (QuotientAddGroup.eq_zero_iff _).2 h_mem]
      exact map_zero η
    obtain ⟨y, hy, y_val⟩ := h_forms ν ν_kills
    refine ⟨y, hy, fun x ↦ ?_⟩
    simp only [y_val]
    exact (ν_sum x).trans (hη x)
  choose y hy y_sum using h_rel
  have h_chars : Nat.card (X ⧸ f.ker →+ QZ) ≤ Nat.card (D.reductions ℓ T) := by
    -- The map from `χ` to the reduction of `y χ` is injective.
    refine Nat.card_le_card_of_injective
      (fun χ ↦ ⟨_, Submodule.mem_map_of_mem (hy χ)⟩) fun χ χ' h ↦ ?_
    ext x
    have h_mk (g : Gal(Ω/K)) : (Submodule.Quotient.mk (y χ g) :
        QuotSMulTop (ℓ : R) (CharacterModule M)) = Submodule.Quotient.mk (y χ' g) :=
      congrFun (Subtype.ext_iff.1 h) g
    have h_sum : ∑ i, y χ (φ i) (x.1 i) = ∑ i, y χ' (φ i) (x.1 i) :=
      sum_congr rfl fun i _ ↦ apply_eq_of_mkQ_eq (h_mk (φ i)) (congrFun x.2 i)
    exact (y_sum χ x).symm.trans (h_sum.trans (y_sum χ' x))
  have h_ker : Nat.card f.ker ≤ Nat.card (Submodule.torsionBy ℕ values.range ℓ) := by
    have h_range (x : f.ker) : (x : X).1 ∈ values.range := (QuotientAddGroup.eq_zero_iff _).1 x.2
    have h_torsion (x : f.ker) : ℓ • (x : X).1 = 0 := (x : X).2
    exact Nat.card_le_card_of_injective (fun x ↦ ⟨⟨_, h_range x⟩, Subtype.ext (h_torsion x)⟩)
      fun x x' h ↦ by simpa only [Subtype.ext_iff] using h
  calc Nat.card {a : M // ℓ • a = 0} ^ card ι
    _ = Nat.card X := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_fun]
      exact Nat.card_congr (Equiv.subtypePiEquivPi.symm.trans
        (Equiv.subtypeEquivRight fun x ↦ by simp [X, funext_iff]))
    _ = Nat.card (X ⧸ f.ker →+ QZ) * Nat.card f.ker := by
      rw [card_hom_QZ, ← f.ker.card_eq_card_quotient_mul_card_addSubgroup]
    _ ≤ Nat.card (D.reductions ℓ T) * Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) := by
      grw [h_chars, h_ker, card_torsionBy_le_of_surjective ℓ values.rangeRestrict_surjective]

end RelationSetting
namespace IsLargeLevel.SplitPlaces

variable {K ι : Type} [Field K] [EmbeddedNumberField K] {ℓ m N : ℕ} [NeZero m]
  {U O : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
/-- Let `ℓ` divide `m` and let `O ⊇ U` fix the `ℓ`-th roots of unity. A family `s` of primes not
dividing `N` and split for `U` and `m` extends by two new primes to such a family for `O` and `ℓ`,
whose new Frobenius elements lie in the cosets `(x j)⁻¹ U` of two given elements `x j` of `O`. The
sets `I` and `I'` are the unions of the inertia groups above the other primes not dividing `N`. -/
lemma exists_add_two_primes [NeZero ℓ] [NeZero N]
    [Finite ι] (s : SplitPlaces (K := K) m N I U ι) (hm : ℓ ∣ m)
    (hUO : U.toSubgroup ≤ O.toSubgroup) (hO : ∀ g ∈ O, cyclotomicCharMod Ω ℓ g = 1) (x : Bool → O) :
    ∃ (I' : Set Gal(Ω/K)) (s' : SplitPlaces (K := K) ℓ N I' O (ι ⊕ Bool)),
      (∀ i : ι, s'.v (.inl i) = s.v i) ∧
      (∀ i : ι, s'.φ (.inl i) = s.φ i) ∧
      ∀ j : Bool, (x j).1 * s'.φ (.inr j) ∈ U := by
  -- Chebotarev: for `g` in `O`, a new prime other than `w` with a Frobenius in `g⁻¹ U`.
  have cheb (g : O) (w : FinPlace K) : ∃ v : FinPlace K, (v ≠ w ∧ ↑N ∉ v.1 ∧ ∀ i, s.v i ≠ v) ∧
      ∃ B : ClosurePlace, IsPlaceOver B v ∧ ∃ φ : Gal(Ω/K), g.1 * φ ∈ U ∧ IsFrob B v.q φ := by
    obtain ⟨v, hv, -, B, hB, φ, hφU, hφ, -⟩ :=
      chebotarev (U.isOpen.preimage (continuous_const_mul g.1)) ⟨g⁻¹, by simp⟩
        (((finite_natCast_mem N).union (Set.finite_range s.v)).insert w)
    exact ⟨v, by simpa using hv, B, hB, φ, hφU, hφ⟩
  -- The first new prime avoids an arbitrary prime, the second avoids the first.
  obtain ⟨v, B, φ, v_inj, hv⟩ :
      ∃ (v : Bool → FinPlace K) (B : Bool → ClosurePlace) (φ : Bool → Gal(Ω/K)),
        Injective v ∧ ∀ j, (↑N ∉ (v j).1 ∧ ∀ i, s.v i ≠ v j) ∧ IsPlaceOver (B j) (v j) ∧
          (x j).1 * φ j ∈ U ∧ IsFrob (B j) (v j).q (φ j) := by
    obtain ⟨v₁, ⟨-, hv₁⟩, B₁, hB₁, φ₁, hφ₁⟩ := cheb (x true) Classical.ofNonempty
    obtain ⟨v₀, ⟨h_ne, hv₀⟩, B₀, hB₀, φ₀, hφ₀⟩ := cheb (x false) v₁
    exact ⟨fun j ↦ cond j v₁ v₀, fun j ↦ cond j B₁ B₀, fun j ↦ cond j φ₁ φ₀,
      Bool.injective_iff.2 h_ne, Bool.forall_bool.2 ⟨⟨hv₀, hB₀, hφ₀⟩, hv₁, hB₁, hφ₁⟩⟩
  choose hv hB hφU hφ using hv
  let v' : ι ⊕ Bool → FinPlace K := Sum.elim s.v v
  let I' : Set Gal(Ω/K) := {g | ∃ w : FinPlace K, ↑N ∉ w.asIdeal ∧ w ∉ Set.range v' ∧
    ∃ B : ClosurePlace, IsPlaceOver B w ∧ g ∈ inertiaGroup Gal(Ω/K) B}
  let s' : SplitPlaces (K := K) ℓ N I' O (ι ⊕ Bool) :=
    { cyclotomicCharMod_eq_one := hO
      dvd_level := hm.trans s.dvd_level
      v := v'
      v_injective := s.v_injective.sumElim v_inj fun i j ↦ (hv j).2 i
      level_notMem := Sum.forall.2 ⟨s.level_notMem, fun j ↦ (hv j).1⟩
      valuationSubring := Sum.elim s.valuationSubring B
      isPlaceOver := Sum.forall.2 ⟨s.isPlaceOver, hB⟩
      φ := Sum.elim s.φ φ
      isFrob := Sum.forall.2 ⟨fun i ↦ ⟨(s.isFrob i).1, hUO (s.isFrob i).2⟩,
        fun j ↦ ⟨hφ j, (mul_mem_cancel_left (x j).2).1 (hUO (hφU j))⟩⟩
      mem_inertia_iff _ := Iff.rfl
      inertiaGroup_le hv hB := (s.inertiaGroup_le hv hB).trans hUO
      principal_sup_idelesUnitOff F _ h :=
        s.principal_sup_idelesUnitOff F fun y hy g ↦ h hy (inclusion hUO g) }
  exact ⟨I', s', fun i ↦ rfl, fun i ↦ rfl, hφU⟩

/-- Descent of root detection from `m` to a divisor `ℓ`. Let `U ≤ O` and let the Frobenius elements
of `s` detect `m`-th roots: whatever they fix among the `m`-th roots of `N`-units of the field of
`U` is fixed by `U`. Then `U` also fixes every `ℓ`-th root `y` of an `N`-unit of the field of `O`
that they all fix. -/
lemma le_stabilizer (s : SplitPlaces (K := K) m N I U ι) (h_detect : s.FrobeniiDetectRoots)
    (hm : ℓ ∣ m) (hUO : U.toSubgroup ≤ O.toSubgroup) {y : DiscreteUnits Ω}
    (hy : ℓ • y ∈ fixedSUnits N O) (h_frob : ∀ i : ι, unitsRep (s.φ i) y = y) :
    U.toSubgroup ≤ MulAction.stabilizer Gal(Ω/K) y.toMul := by
  obtain ⟨m', rfl⟩ := hm
  have hyU : ℓ • y ∈ fixedSUnits N U := ⟨hy.1, fun g ↦ hy.2 (inclusion hUO g)⟩
  exact h_detect y (by simpa only [mul_nsmul] using nsmul_mem hyU m') h_frob

end IsLargeLevel.SplitPlaces

/-- The submodule `M[ℓ]` of the points killed by `ℓ`. -/
abbrev DiscreteModule.torsion {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (M : DiscreteModule R G) (ℓ : ℕ) : DiscreteModule R G :=
  M.submodule (ℓ • LinearMap.id).ker fun g a (h : ℓ • a = 0) ↦
    show ℓ • M.ρ g a = 0 by rw [← map_nsmul, h, map_zero]

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)
  {ℓ : ℕ} [Fact ℓ.Prime]

variable (M ℓ) in
/-- The action of the Galois group on `M[ℓ]` and on the `ℓ`-th roots of unity. -/
def torsionAction : Gal(Ω/K) →* Multiplicative (AddAut (M.torsion ℓ)) × (ZMod ℓ)ˣ :=
  ((DistribMulAction.toAddAut _ (M.torsion ℓ)).comp (M.torsion ℓ).ρ.asGroupHom).prod
    (cyclotomicCharMod Ω ℓ)

/-- An element of the kernel of the action on `M[ℓ]` and `μ_ℓ` fixes the `ℓ`-th roots of unity. -/
lemma cyclotomicCharMod_eq_one_of_mem_ker_torsionAction {g : Gal(Ω/K)}
    (hg : g ∈ (torsionAction M ℓ).ker) : cyclotomicCharMod Ω ℓ g = 1 :=
  congrArg Prod.snd (MonoidHom.mem_ker.1 hg)

/-- The kernel of the action on `M[ℓ]` and `μ_ℓ` acts trivially on `M[ℓ]`. -/
lemma trivialOn_ker_torsionAction : (M.torsion ℓ).TrivialOn (torsionAction M ℓ).ker := fun _ hg a ↦
  DFunLike.congr_fun (congrArg (fun p ↦ Multiplicative.toAdd p.1) (MonoidHom.mem_ker.1 hg)) a

/-- If `ℓ ∣ m`, the subgroup `U` of the setting acts trivially on `M[ℓ]` and on the `ℓ`-th roots of
unity. -/
lemma le_ker_torsionAction (hm : ℓ ∣ m) : D.subgroup.toSubgroup ≤ (torsionAction M ℓ).ker :=
  fun g hg ↦
  MonoidHom.mem_ker.2 <| Prod.ext (AddEquiv.ext fun a ↦ Subtype.ext (D.apply_eq_of_mem g hg a.1))
    (cyclotomicCharMod_eq_one_of_dvd hm (D.cyclotomicCharMod_eq_one g hg))

/-- If `M[ℓ]` has order `ℓ`, the kernel of the action on `M[ℓ]` and `μ_ℓ` has index prime to `ℓ`:
the index divides `(ℓ - 1) ^ 2`. -/
lemma coprime_index_ker_torsionAction [Finite M] (h_card : Nat.card (M.torsion ℓ) = ℓ) :
    ℓ.Coprime (torsionAction M ℓ).ker.index := by
  have hℓ : ℓ.Prime := Fact.out
  have h_mul : Nat.card (Multiplicative (M.torsion ℓ)) = ℓ := h_card
  have h_aut : Nat.card (Multiplicative (AddAut (M.torsion ℓ))) = ℓ - 1 := by
    rw [← Nat.card_congr (MulAutMultiplicative (M.torsion ℓ)).toEquiv,
      (isCyclic_of_prime_card h_mul).card_mulAut, h_mul, Nat.totient_prime hℓ]
  have h_dvd : (torsionAction M ℓ).ker.index ∣ (ℓ - 1) ^ 2 := by
    grw [index_ker, card_subgroup_dvd_card, Nat.card_prod, h_aut, Nat.card_units, Nat.card_zmod, sq]
  have h_coprime : ℓ.Coprime (ℓ - 1) := (Nat.coprime_self_sub_right hℓ.one_le).2 (by simp)
  exact (h_coprime.pow_right 2).of_dvd_right h_dvd

variable (ℓ) in
/-- The local condition for `M[ℓ]`: the functions on the decomposition group of the chosen place
`D.place v` above `v`, with values in `M[ℓ]`, that are allowed for `M`. -/
def allowedTorsion (v : FinPlace K) :
    Submodule R (decompGroup Gal(Ω/K) (D.place v) → M.torsion ℓ) :=
  (D.allowed v).comap ((Submodule.subtype _).compLeft _)

omit [Fact ℓ.Prime] in
/-- Let `P ⊆ P'` with `P'` finite. A cocycle in `D.cocycles P` killed by `ℓ` takes its values in
`M[ℓ]`, so there are at most as many of them as Selmer cocycles (`selmerZ1`) of `M[ℓ]` for `P'`:
cocycles in the local conditions at `S`, zero at complex conjugations and unramified outside
`S ∪ P'`. -/
lemma card_torsionBy_cocycles_le [Finite M] {P P' : Set (FinPlace K)} (hP : P ⊆ P')
    (hP' : P'.Finite) : Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) ≤
      Nat.card (selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P') := by
  have : Finite (selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P') :=
    (selmerZ1.finite_unramified_cocycles _ (D.localPrimes.finite_toSet.union hP')).subset
      inf_le_left
  let lift (z : Submodule.torsionBy ℕ (D.cocycles P) ℓ) (g : Gal(Ω/K)) : M.torsion ℓ :=
    ⟨(z : D.cocycles P).1 g, congrFun (Subtype.ext_iff.1 z.2) g⟩
  have lift_mem (z : Submodule.torsionBy ℕ (D.cocycles P) ℓ) :
      lift z ∈ selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P' := by
    obtain ⟨⟨⟨h_cont, h_mul⟩, h_unram⟩, h_loc, h_conj⟩ := D.cocycles_mono hP (z : D.cocycles P).2
    -- As `M[ℓ] → M` is injective, each condition on `lift z` is the same condition on `z`.
    exact ⟨⟨⟨h_cont.subtype_mk _, fun g h ↦ Subtype.ext (h_mul g h)⟩,
      fun g hg ↦ Subtype.ext (h_unram g hg)⟩, h_loc, fun g hg ↦ Subtype.ext (h_conj g hg)⟩
  exact Nat.card_le_card_of_injective (fun z ↦ ⟨lift z, lift_mem z⟩) fun z w h ↦ by
    simpa only [lift, Subtype.ext_iff, funext_iff] using h

section Procyclic

variable {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ}

/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ`, so that the image of a closed subgroup `H` is
procyclic. Some `γ ∈ H` and `H ⊓ ker κ` generate `H` topologically: every open subgroup of `H` that
contains both is all of `H`. -/
lemma exists_generator_mod_ker (hκ : Continuous κ) (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1)
    (H : Subgroup Gal(Ω/K)) (hH : IsClosed (H : Set Gal(Ω/K))) :
    ∃ γ : H, ∀ F ≥ (κ.domRestrict H).ker, F.IsOpen → γ ∈ F → ∀ g : H, g ∈ F :=
  Selmer.exists_procyclic_generator (κ.domRestrict H) hκ.continuousOn.domRestrict
    fun g ↦ hκ_four g

open Classical in
/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ`. Suppose the local condition at each prime `v`
consists of the functions that vanish on the whole decomposition group if `v` is not above `ℓ`, and
on its intersection with `ker κ` if `v` is above `ℓ`. Then there is at most one allowed local
cocycle with values in `M[ℓ]` if `v` is not above `ℓ`, and at most `#M[ℓ]` if it is, as a cocycle
that vanishes on the kernel of `κ` is determined by one value. -/
lemma card_allowedTorsion_le (hκ : Continuous κ) (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1)
    [Finite M] (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥)
    (v : FinPlace K) :
    Nat.card ↥(D.allowedTorsion ℓ v ⊓
      Z1 ((M.torsion ℓ).restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ) ≤
      if ↑ℓ ∉ v.1 then 1 else Nat.card (M.torsion ℓ) := by
  let G : Subgroup Gal(Ω/K) := decompGroup Gal(Ω/K) (D.place v)
  have h_zero {z : G → M.torsion ℓ} (hz : z ∈ D.allowedTorsion ℓ v) (g : G)
      (hg : ↑ℓ ∈ v.1 → κ g = 1) : z g = 0 := by
    rw [allowedTorsion, h_allowed] at hz
    exact Subtype.ext (hz g hg)
  split_ifs with hv
  · obtain ⟨δ, hδ⟩ := exists_generator_mod_ker hκ hκ_four G inferInstance
    refine Nat.card_le_card_of_injective _
      ((injective_iff_map_eq_zero ((LinearMap.proj δ).domRestrict _)).2 fun ⟨z, hz, hZ⟩ hzδ ↦ ?_)
    -- The zeros of `z` form an open subgroup that contains `δ` and the kernel of `κ`.
    exact Subtype.ext <| funext <| hδ (cocycleKer ((M.torsion ℓ).restrictTo G).ρ hZ.2)
      (fun g hg ↦ h_zero hz g fun _ ↦ hg) (hZ.1.isOpen_preimage {0} (by simp)) hzδ
  · exact (Nat.card_eq_one_iff_exists.2 ⟨0, fun ⟨z, hz, _⟩ ↦
      Subtype.ext (funext fun g ↦ h_zero hz g fun h ↦ absurd h hv)⟩).le

/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ`, let `ℓ ∣ m`, let `M[ℓ]` have order `ℓ`, and
let `ker κ` lie in `U ∪ U c⁻¹`. Adding two split primes to a family `s` whose Frobenius elements
detect roots gives a family `s'` of split primes for some open normal subgroup `O`. The primes of
`s` are among those of `s'`, and `M[ℓ]` has few cocycles for `s'`: at most `ℓ ^ (#ι + 3)`
cocycles trivialised above the level and infinity and on the inertia groups of the other primes.
That the Frobenius elements detect roots means that `U` fixes every `m`-th root of a `q`-unit of
its field that they all fix. -/
lemma exists_hasFewCocycles_torsion (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    ∃ (O : OpenNormalSubgroup Gal(Ω/K)) (I' : Set Gal(Ω/K))
      (s' : SplitPlaces (K := K) ℓ q I' O (ι ⊕ Bool)), Set.range s.v ⊆ Set.range s'.v ∧
      (M.torsion ℓ).HasFewCocycles (PlaceAboveLevel q) I' (card ι + 3) := by
  classical
  -- Let `O ⊇ U` be the kernel of the action on `M[ℓ]` and `μ_ℓ`. It is generated by `U`, one
  -- element `γ`, and `c` if `c ∈ O`; the new Frobenius elements are their inverses modulo `U`.
  have hUO : D.subgroup.1.1 ≤ (torsionAction M ℓ).ker := D.le_ker_torsionAction hm
  let O : OpenNormalSubgroup Gal(Ω/K) := .mk
    ⟨(torsionAction M ℓ).ker, isOpen_mono hUO D.subgroup.1.2⟩
  obtain ⟨γ, hγ⟩ := exists_generator_mod_ker hκ hκ_four _ O.isClosed
  let x (j : Bool) : O := cond j γ (if h : c ∈ O then ⟨c, h⟩ else 1)
  obtain ⟨I', s', v_eq, φ_eq, φ_mem⟩ := s.exists_add_two_primes (O := O) hm hUO
    (fun _ ↦ cyclotomicCharMod_eq_one_of_mem_ker_torsionAction) x
  refine ⟨O, I', s', Set.range_subset_iff.2 fun i ↦ ⟨.inl i, v_eq i⟩, ?_⟩
  -- An `ℓ`-th root `y` of a `q`-unit that the Frobenius elements of `s'` fix is fixed by `O`: its
  -- stabiliser `F` is open and contains `U`, `γ` and `O ⊓ ker κ`.
  have fixed (y : DiscreteUnits Ω) (hy : ℓ • y ∈ fixedSUnits q O)
      (h_frob : ∀ i, unitsRep (s'.φ i) y = y) (g : O) : unitsRep g.1 y = y := by
    let F := MulAction.stabilizer Gal(Ω/K) y.toMul
    have hUF : D.subgroup.1.1 ≤ F := s.le_stabilizer h_detect hm hUO hy fun i ↦ by
      rw [← φ_eq i, h_frob]
    have hxF (j : Bool) : (x j).1 ∈ F :=
      (F.mul_mem_cancel_right (h_frob (.inr j))).1 (hUF (φ_mem j))
    have h_ker : (κ.domRestrict O.1.1).ker ≤ F.subgroupOf O.1.1 := by
      refine fun g hg ↦ (hU g hg).elim (fun hgU ↦ hUF hgU) fun hgc ↦ ?_
      -- `g c ∈ U` forces `c ∈ O`, so `c = x false ∈ F`.
      have hcO : c ∈ O := (mul_mem_cancel_left g.2).1 (hUO hgc)
      exact (F.mul_mem_cancel_right (by simpa [x, hcO] using hxF false)).1 (hUF hgc)
    exact hγ _ h_ker (isOpen_mono hUF D.subgroup.1.2).preimage_val (hxF true) g
  -- `M[ℓ]` is finite, killed by `ℓ`, fixed by `O`, and `ρ 1 - 0` is injective on it.
  have hV : (M.torsion ℓ).FiniteKilledFixedInj ℓ O 1 0 :=
    ⟨inferInstance, fun a ↦ Subtype.ext a.2, trivialOn_ker_torsionAction, by simp [Injective]⟩
  -- Higman's criterion holds because the index of `O` is prime to `ℓ`.
  obtain ⟨h_few, -⟩ := s'.card_trivialised_of_isHigmanProjective hV
    (hV.isHigmanProjective_of_coprime (coprime_index_ker_torsionAction h_card))
    fun y hy h_frob g ↦ by
      simp only [map_one, Module.End.one_apply, zero_smul, sub_zero]
      exact fixed y hy h_frob g
  -- The family `s'` has `#ι + 2` primes and the bound has one further factor `#M[ℓ]`.
  simpa using h_few

open Classical in
/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ` and kernel in `U ∪ U c⁻¹`, let `ℓ ∣ m`, let
`M[ℓ]` have order `ℓ`, let the local conditions be zero away from `ℓ` and vanishing on `ker κ`
above `ℓ`, and let `K` have at least four infinite places. Then the cocycles unramified outside `S`
and the split primes have few points killed by `ℓ`, if the primes of `S` divide the level `q` and
the Frobenius elements of the split primes detect the roots of `q`-units: the number of these
points times `ℓ ^ (k + 1)` is at most `ℓ ^ #ι`, where `k` counts the primes of `S` that are not
above `ℓ`. Indeed the bound `ℓ ^ (#ι + 3)` of `exists_hasFewCocycles_torsion` loses one factor `ℓ`
for each of four infinite places and for each of these `k` primes. -/
lemma card_torsionBy_cocycles_mul_pow_le (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m)
    (h_places : 4 ≤ card (InfinitePlace K)) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥)
    {q : ℕ} [NeZero q] (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.1) {ι : Type} [Fintype ι]
      {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ) *
      ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ ℓ ^ card ι := by
  obtain ⟨O, I', s', h_range, h_few⟩ :=
    D.exists_hasFewCocycles_torsion hκ hκ_four hm hU h_card s h_detect
  have triv {g : Gal(Ω/K)} (hg : M.ρ g = 1) : (M.torsion ℓ).ρ g = 1 :=
    LinearMap.ext fun a ↦ Subtype.ext (LinearMap.congr_fun hg (a : M))
  -- The numbers of Selmer cocycles of `M[ℓ]` and of its allowed local cocycles at `v`.
  let sel : ℕ := Nat.card (selmerZ1 _ D.localPrimes D.place (D.allowedTorsion ℓ) (Set.range s'.v))
  let loc (v : FinPlace K) : ℕ := Nat.card ↥(D.allowedTorsion ℓ v ⊓
    Z1 ((M.torsion ℓ).restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ)
  have h_selmer : sel * ℓ ^ (#D.localPrimes + card (InfinitePlace K)) ≤
      ℓ ^ (card ι + 3) * ∏ v ∈ D.localPrimes, loc v := by
    simpa only [h_card] using selmerZ1.card_mul_pow_le (fun g hg ↦ triv (D.unramified g hg))
      D.isPlaceOver (D.allowedTorsion ℓ)
      (fun v hv ↦ Set.range_subset_iff.2 fun a ↦ D.coboundary_le v hv ⟨a.1, rfl⟩)
      (fun hc ↦ triv (D.ρ_eq_one_of_isComplexConj hc)) s' h_few hS
  set t : ℕ := Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ)
  set k : ℕ := #{v ∈ D.localPrimes | ↑ℓ ∉ v.1}
  set k' : ℕ := #{v ∈ D.localPrimes | ¬↑ℓ ∉ v.1}
  have h_prod : ∏ v ∈ D.localPrimes, loc v ≤ ℓ ^ k' := by
    unfold loc
    grw [D.card_allowedTorsion_le hκ hκ_four h_allowed, h_card]
    simp [prod_ite, k']
  have h_split : k + k' = #D.localPrimes := D.localPrimes.card_filter_add_card_filter_not (↑ℓ ∉ ·.1)
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (NeZero.pos ℓ) (k' + 3))
  calc t * ℓ ^ (k + 1) * ℓ ^ (k' + 3) = t * ℓ ^ (k + k' + 4) := by ring
    _ ≤ sel * ℓ ^ (#D.localPrimes + card (InfinitePlace K)) :=
      Nat.mul_le_mul (D.card_torsionBy_cocycles_le h_range (Set.finite_range _))
        (Nat.pow_le_pow_right (NeZero.pos ℓ) (by omega))
    _ ≤ ℓ ^ (card ι + 3) * ℓ ^ k' := by grw [h_selmer, h_prod]
    _ = ℓ ^ card ι * ℓ ^ (k' + 3) := by ring

end Procyclic

/-- Relations modulo `ℓ`. Let `ℓ ∣ m`, and let `M[ℓ]` have order `ℓ`. Let `κ` be a continuous
character with values in `1 + 4 ℤ_ℓ` (so its image is procyclic) whose kernel lies in `U ∪ U c⁻¹`.
Let the local condition be zero at the primes not above `ℓ` and vanishing on `ker κ` above `ℓ`. If
`K` has at least four infinite places, then for some `T ⊇ S` the reductions modulo `ℓ` of the
relations off `T` form a group of order at least `ℓ ^ (k + 1)`, where `k` counts the primes of `S`
not above `ℓ`. A relation off `T` is a continuous equivariant map from `U` to `M* = Hom(M, ℚ/ℤ)`,
unramified outside `T`, whose Frobenius values give linear relations among cocycle values at tame
generators. This is weaker than the count given by the formula of Greenberg and Wiles, which grows
with the number of infinite places; here only four of these places are used. -/
theorem exists_pow_le_card_reductions [Finite M] (hm : ℓ ∣ m)
    (h_places : 4 ≤ card (InfinitePlace K)) {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ} (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
    (h_card : Nat.card {a : M // ℓ • a = 0} = ℓ)
    (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥) :
    open Classical in
    ∃ T : Finset (FinPlace K), D.localPrimes ⊆ T ∧
      ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ Nat.card (D.reductions ℓ T) := by
  classical
  -- A family of split primes whose Frobenius elements detect roots, such that every family of
  -- characters that kills the values of the cocycles at the `γ i` comes from a relation off `T`.
  obtain ⟨q, _, ι, _, I, s, γ, T, hS, hST, -, h_detect, -, h_forms⟩ :=
    D.exists_splitPlaces_forall_exists_mem_relations D.avoids_one
  set t : ℕ := Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ)
  have h_few : t * ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ ℓ ^ card ι :=
    D.card_torsionBy_cocycles_mul_pow_le hκ hκ_four hm h_places hU h_card h_allowed hS s h_detect
  have h_many : ℓ ^ card ι ≤ Nat.card (D.reductions ℓ T) * t := by
    simpa only [h_card] using D.pow_le_card_reductions_mul ℓ (Set.finite_range s.v) h_forms
  have t_pos : 0 < t := Nat.pos_of_mul_pos_left ((pow_pos (NeZero.pos ℓ) _).trans_le h_many)
  exact ⟨T, hST, Nat.le_of_mul_le_mul_left (h_few.trans (h_many.trans_eq (mul_comm _ _))) t_pos⟩

end RelationSetting

end New

end

end GrhPort4

-- New.Congruences.FirstOrder.KummerMaps
section GrhPort5

/-!
# Kummer maps

Throughout, `ℓ` is a prime and `E` is a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity (`New.CMFieldWithRoot5040`). We pass from `E` to its maximal real
subfield `F`. We write `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`, `c` for the chosen complex conjugation
and `G_ν` for the elements of `G` that fix the `ℓ ^ ν`-th roots of unity. A Kummer map is the
restriction to `G` of a relation over `F` for the module `ℤ/ℓ^ν` on which `G_F` acts by a power of
`cyc⁺`, the extension to `G_F` of the cyclotomic character of `G` that is `1` at `c`.

* `New.Selmer.IsNuSplitPlace`: a prime of degree one off `ℓ` with a Frobenius element in `G_ν`.
* `New.Selmer.IsKummerMap`, `New.Selmer.IsKummerMap.hasKummerType`: Kummer maps are odd
  homomorphisms on `G_ν`, and conjugation by `g` multiplies those of exponent `e` by
  `cyc(g) ^ (e + 1)`.
* `New.Selmer.IsKummerMap.sum_eq_zero`: the reciprocity law for Kummer maps and even classes;
  `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` is the case where one term is left.
* `New.Selmer.exists_card_lt_finrank_kummerReductions`: there are many Kummer maps modulo `ℓ`.

Notions from other files:
* `New.FrobeniusDatum`: a prime `w` of `E` of prime norm, a place `valuationSubring` of `Ω` above it
  and a geometric Frobenius element `frob` at that place.
* `New.RelationSetting`: a discrete Galois module with local conditions;
  `New.RelationSetting.relations` is the module of relations off a finite set `T` of primes, in
  place of dual cocycles; `New.Selmer.IsKummerMap` spells the notion out in the case used here.
* `New.Selmer.evenClasses`: for a coefficient ring `O` and a set `S` of primes of `E`, the even
  classes in `(O/ℓ^ν)(-e)` that are unramified off `ℓ`, `S` and `S̄` and vanish on
  `shaLocalSet ℓ E 1`, the elements of `ker cyc` in decomposition groups above `ℓ`.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `N`; `New.cyclotomicChar` is the `ℓ`-adic
  one, written `cyc`.
-/

noncomputable section

namespace New.Selmer

open NumberField Cohomology IsCMField Function Fintype PadicInt Subgroup Finset DiscreteModule QZ

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The datum `x` (a prime of degree one, a place above it and a Frobenius element) is `ν`-split if
its prime does not lie above `ℓ` and its Frobenius element fixes the `ℓ ^ ν`-th roots of unity. -/
def IsNuSplitPlace (ν : ℕ) (x : FrobeniusDatum E) : Prop :=
  (ℓ : 𝓞 E) ∉ x.place.asIdeal ∧ cyclotomicCharMod Ω (ℓ ^ ν) x.frob = 1

/-- The prime of the maximal real subfield `F` below a prime of `E`. -/
abbrev primeBelowPlus (w : FinPlace E) : FinPlace (maximalRealSubfield E) :=
  w.below (maximalRealSubfield E)

lemma primeBelowPlus_star (w : FinPlace E) : primeBelowPlus (star w) = primeBelowPlus w := by
  ext x
  have h_star : star (algebraMap _ (𝓞 E) x) = algebraMap _ (𝓞 E) x :=
    Subtype.ext (mem_maximalRealSubfield_iff_star_eq.1 (x : maximalRealSubfield E).property)
  change algebraMap _ (𝓞 E) x ∈ (star w).asIdeal ↔ algebraMap _ (𝓞 E) x ∈ w.asIdeal
  rw [mem_star_place, h_star]

lemma q_primeBelowPlus (x : FrobeniusDatum E) : (primeBelowPlus x.place).q = x.place.q :=
  (x.prime_q.pow_eq_iff.1
    (Ideal.absNorm_pow_inertiaDeg (primeBelowPlus x.place).asIdeal x.place.asIdeal)).left

/-! ### Passing to the maximal real subfield -/

variable (E) in
/-- The inclusion of `G = Gal(Ω/E)` in `G_F = Gal(Ω/F)`, for `F` the maximal real subfield of
`E`. -/
def toGalPlus : Gal(Ω/E) →* Gal(Ω/maximalRealSubfield E) :=
  AlgEquiv.restrictScalarsHom (maximalRealSubfield E)

variable (E) in
/-- The chosen complex conjugation `c` (`New.cmConj`) as an element of `G_F`. -/
def conjPlus : Gal(Ω/maximalRealSubfield E) :=
  { cmConj with
    commutes' x := by
      change cmConj (algebraMap E Ω x) = algebraMap E Ω x
      rw [cmConj_algebraMap, mem_maximalRealSubfield_iff_star_eq.1 x.property] }

lemma isOpenEmbedding_toGalPlus : Topology.IsOpenEmbedding (toGalPlus E) :=
  isOpenEmbedding_galois_restrict (toGalPlus E) fun _ _ ↦ rfl

lemma index_range_toGalPlus : (toGalPlus E).range.index = 2 := by
  obtain ⟨-, -, h_index⟩ := isClosedEmbedding_galois_restrict (K := maximalRealSubfield E)
    (L := E) (toGalPlus E) fun _ _ ↦ rfl
  rw [h_index, Algebra.IsQuadraticExtension.finrank_eq_two]

lemma isComplexConj_conjPlus : IsComplexConj (conjPlus E) := isComplexConj_cmConj

lemma conjPlus_mul_self : conjPlus E * conjPlus E = 1 := isComplexConj_conjPlus.mul_self

lemma isFrob_toGalPlus_iff {A : ClosurePlace} {q : ℕ} {g : Gal(Ω/E)} :
    IsFrob A q (toGalPlus E g) ↔ IsFrob A q g := Iff.rfl

/-- The inertia group in `G` of a place `A` of `Ω` is the preimage of the one in `G_F`. -/
lemma toGalPlus_mem_inertiaGroup_iff {A : ClosurePlace} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) A ↔ g ∈ inertiaGroup Gal(Ω/E) A :=
  Iff.rfl

lemma cyclotomicChar_toGalPlus (g : Gal(Ω/E)) :
    cyclotomicChar Ω ℓ (toGalPlus E g) = cyclotomicChar Ω ℓ g := rfl

lemma toGalPlus_conjGal (g : Gal(Ω/E)) :
    toGalPlus E (conjGal g) = conjPlus E * toGalPlus E g * conjPlus E := rfl

/-- No complex conjugation lies in `Gal(Ω/E)`, because `E` is totally complex. -/
lemma notMem_range_toGalPlus {c : Gal(Ω/maximalRealSubfield E)} (hc : IsComplexConj c) :
    c ∉ (toGalPlus E).range := by
  rintro ⟨s, rfl⟩
  exact hc.false_of_isTotallyComplex (c := s)

open Classical in
/-- Let `F` be the maximal real subfield of `E` and `G_F = Gal(Ω/F)`. For `σ ∈ G_F`, either `σ` or
`σ c` is the image of some `g` in `G = Gal(Ω/E)` under `toGalPlus E`, where `c` (`conjPlus E`) is
the chosen complex conjugation. -/
lemma exists_toGalPlus_eq_ite (σ : Gal(Ω/maximalRealSubfield E)) :
    ∃ g : Gal(Ω/E), toGalPlus E g = if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E := by
  rw [← MonoidHom.mem_range]
  split_ifs with hσ
  · exact hσ
  · rw [mul_mem_iff_of_index_two index_range_toGalPlus]
    exact iff_of_false hσ (notMem_range_toGalPlus isComplexConj_conjPlus)

/-- The map from `G_F = G ∪ G c` to `G = Gal(Ω/E)` that sends `g` and `g c` to `g`, for `g ∈ G` and
`c` the chosen complex conjugation. -/
def ofGalPlus (σ : Gal(Ω/maximalRealSubfield E)) : Gal(Ω/E) := (exists_toGalPlus_eq_ite σ).choose

open Classical in
lemma toGalPlus_ofGalPlus (σ : Gal(Ω/maximalRealSubfield E)) :
    toGalPlus E (ofGalPlus σ) = if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E :=
  (exists_toGalPlus_eq_ite σ).choose_spec

lemma toGalPlus_ofGalPlus_of_mem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∈ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ :=
  (toGalPlus_ofGalPlus σ).trans (ite_eq_left hσ)

lemma toGalPlus_ofGalPlus_of_notMem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∉ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ * conjPlus E :=
  (toGalPlus_ofGalPlus σ).trans (ite_eq_right hσ)

@[simp] lemma ofGalPlus_toGalPlus (g : Gal(Ω/E)) : ofGalPlus (toGalPlus E g) = g :=
  isOpenEmbedding_toGalPlus.injective (toGalPlus_ofGalPlus_of_mem ⟨g, rfl⟩)

/-- Let `F` be the maximal real subfield of the CM field `E`, let `Ω` be the algebraic closure of
`ℚ` and `c` the chosen complex conjugation. The map `ofGalPlus : Gal(Ω/F) → Gal(Ω/E)`, which sends
`g` and `g c` to `g` for `g ∈ Gal(Ω/E)`, is continuous. -/
lemma continuous_ofGalPlus : Continuous (ofGalPlus (E := E)) := by
  classical
  -- The two cosets are open and closed, and the map is continuous on each.
  have h_open : IsOpen ((toGalPlus E).range : Set Gal(Ω/maximalRealSubfield E)) :=
    isOpenEmbedding_toGalPlus.isOpen_range
  have h_front : frontier {σ : Gal(Ω/maximalRealSubfield E) | σ ∈ (toGalPlus E).range} = ∅ :=
    IsClopen.frontier_eq ⟨(toGalPlus E).range.isClosed_of_isOpen h_open, h_open⟩
  have h_cont : Continuous fun σ : Gal(Ω/maximalRealSubfield E) ↦
      if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E :=
    continuous_id.if (fun σ hσ ↦ (h_front.subset hσ).elim) (by fun_prop)
  exact isOpenEmbedding_toGalPlus.isInducing.continuous_iff.2
    (h_cont.congr fun σ ↦ (toGalPlus_ofGalPlus σ).symm)

/-- The map `ofGalPlus` from `G_F = G ∪ G c` to `G = Gal(Ω/E)`, which sends `g` and `g c` to `g`,
is multiplicative up to replacing the second factor `s` by `conjGal s = c s c`. Here `c` is the
chosen complex conjugation. -/
lemma ofGalPlus_mul_eq_or (g h : Gal(Ω/maximalRealSubfield E)) :
    ofGalPlus (g * h) = ofGalPlus g * ofGalPlus h ∨
      ofGalPlus (g * h) = ofGalPlus g * conjGal (ofGalPlus h) := by
  classical
  have h_mem : g * h ∈ (toGalPlus E).range ↔
      (g ∈ (toGalPlus E).range ↔ h ∈ (toGalPlus E).range) :=
    mul_mem_iff_of_index_two index_range_toGalPlus
  have h_cancel (σ : Gal(Ω/maximalRealSubfield E)) : conjPlus E * (conjPlus E * σ) = σ := by
    simp [← mul_assoc, conjPlus_mul_self]
  -- The first equation holds for `g ∈ G`, the second one for `g ∈ G c`; we compare in `G_F`.
  by_cases hg : g ∈ (toGalPlus E).range
  · refine .inl (isOpenEmbedding_toGalPlus.injective ?_)
    simp [-MonoidHom.mem_range, toGalPlus_ofGalPlus, h_mem, hg, mul_assoc]
  · refine .inr (isOpenEmbedding_toGalPlus.injective ?_)
    simp [-MonoidHom.mem_range, toGalPlus_conjGal, toGalPlus_ofGalPlus, h_mem, hg, mul_assoc,
      h_cancel, conjPlus_mul_self]

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` that contains a primitive `5040`-th
root of unity, and let `F` be its maximal real subfield. Then `E / F` is unramified at the finite
places: the inertia group in `Gal(Ω/F)` of a place `A` of `Ω` above a prime `v` of `F` lies in the
image of the inclusion `toGalPlus E` of `Gal(Ω/E)` in `Gal(Ω/F)`. -/
lemma inertiaGroup_le_range_toGalPlus (A : ClosurePlace) {v : FinPlace (maximalRealSubfield E)}
    (hA : IsPlaceOver A v) :
    inertiaGroup Gal(Ω/maximalRealSubfield E) A ≤ (toGalPlus E).range := by
  intro g hg
  by_contra h_notMem
  -- Otherwise `g` acts on `E` as complex conjugation. There is an integer `y` of `E` such that
  -- `y - star y` is a unit, and this unit would lie in the prime below `A`.
  obtain ⟨w, hw, -⟩ := hA.exists_above (L := E)
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, IsUnit (y - star y) := HasPrimitiveRoot5040.exists_isUnit_sub_star
  have g_star : g (algebraMap E Ω (star (y : E))) = algebraMap E Ω y := by
    have h_fix : toGalPlus E (ofGalPlus g) (algebraMap E Ω y) = algebraMap E Ω y :=
      (ofGalPlus g).commutes y
    rw [toGalPlus_ofGalPlus_of_notMem h_notMem] at h_fix
    simpa [conjPlus] using h_fix
  obtain ⟨-, h_inertia : ∀ z : Ω, A.valuation z ≤ 1 → A.valuation (g • z - z ^ 1) < 1⟩ := hg
  have h_val : A.valuation (algebraMap E Ω (y - star y : 𝓞 E)) < 1 := by
    simpa [g_star] using h_inertia (algebraMap E Ω (star (y : E)))
      (A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A (star y)⟩)
  exact w.asIdeal.notMem_of_isUnit hy ((hw (y - star y)).1 h_val)

/-- Let `F` be the maximal real subfield of `E`, `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`. The map
`ofGalPlus : G_F → G`, a left inverse of the inclusion, sends the inertia groups above a set `W` of
primes of `F` into the inertia groups above the primes of `E` over `W`. -/
lemma ofGalPlus_mem_inertiaAbove {W : Set (FinPlace (maximalRealSubfield E))}
    {g : Gal(Ω/maximalRealSubfield E)} (hg : g ∈ inertiaAbove W) :
    ofGalPlus g ∈ inertiaAbove (primeBelowPlus ⁻¹' W) := by
  obtain ⟨v, hv, A, hA, hgA⟩ := hg
  obtain ⟨s, rfl⟩ : ∃ s : Gal(Ω/E), toGalPlus E s = g := inertiaGroup_le_range_toGalPlus A hA hgA
  obtain ⟨w, hw, rfl⟩ : ∃ w : FinPlace E, IsPlaceOver A w ∧ primeBelowPlus w = v := hA.exists_above
  exact ⟨w, hv, A, hw, by simpa using toGalPlus_mem_inertiaGroup_iff.1 hgA⟩

variable (ℓ E) in
/-- The character `cyc⁺` of `G_F`: the cyclotomic character times the quadratic character that
cuts out `E`. It is `cyc` on `G` and `1` at `c`. -/
def cyclotomicPlus : Gal(Ω/maximalRealSubfield E) →* ℤ_[ℓ]ˣ :=
  .mk' (fun g : Gal(Ω/maximalRealSubfield E) ↦ cyclotomicChar Ω ℓ (ofGalPlus g)) fun g h ↦ by
    rcases ofGalPlus_mul_eq_or g h with h_mul | h_mul <;> simp [h_mul]

lemma cyclotomicPlus_apply (g : Gal(Ω/maximalRealSubfield E)) :
    cyclotomicPlus ℓ E g = cyclotomicChar Ω ℓ (ofGalPlus g) := rfl

lemma continuous_cyclotomicPlus : Continuous (cyclotomicPlus ℓ E) :=
  ((continuous_cyclotomicChar ℓ).comp continuous_ofGalPlus).congr fun g ↦
    (cyclotomicPlus_apply g).symm

/-- The character `cyc⁺` is unramified off `ℓ`: it is `1` on the inertia groups above the primes of
`F` that do not divide `ℓ`. -/
lemma cyclotomicPlus_eq_one_of_mem_inertiaAbove {g : Gal(Ω/maximalRealSubfield E)}
    (hg : g ∈ inertiaAbove (placesDividing (maximalRealSubfield E) ℓ)ᶜ) :
    cyclotomicPlus ℓ E g = 1 := by
  have h_mem : ofGalPlus g ∈ inertiaAbove (placesDividing E ℓ)ᶜ := by
    simpa [placesDividing] using ofGalPlus_mem_inertiaAbove hg
  exact (cyclotomicPlus_apply g).trans (cyclotomicChar_eq_one_of_mem_inertiaAbove h_mem)

/-- The character `cyc⁺` of `G_F` is `1` at every complex conjugation. -/
lemma cyclotomicPlus_eq_one_of_isComplexConj {c : Gal(Ω/maximalRealSubfield E)}
    (hc : IsComplexConj c) : cyclotomicPlus ℓ E c = 1 := by
  rw [cyclotomicPlus_apply, ← cyclotomicChar_toGalPlus,
    toGalPlus_ofGalPlus_of_notMem (notMem_range_toGalPlus hc), map_mul,
    hc.cyclotomicChar_eq_neg_one ℓ, isComplexConj_conjPlus.cyclotomicChar_eq_neg_one ℓ,
    neg_mul_neg, one_mul]

variable (ℓ E) in
/-- The subgroup `G_ν` of the elements of `G` that fix the `ℓ ^ ν`-th roots of unity, as an open
normal subgroup of `G_F`. -/
def cyclotomicKerPlus (ν : ℕ) : OpenNormalSubgroup Gal(Ω/maximalRealSubfield E) :=
  haveI : (toGalPlus E).range.Normal := normal_of_index_eq_two index_range_toGalPlus
  .mk ⟨(toGalPlus E).range ⊓ (cyclotomicCharMod Ω (ℓ ^ ν)).ker,
    isOpenEmbedding_toGalPlus.isOpen_range.inter isOpen_ker_cyclotomicCharMod.out⟩

@[simp] lemma toGalPlus_mem_cyclotomicKerPlus_iff {ν : ℕ} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ cyclotomicKerPlus ℓ E ν ↔ cyclotomicCharMod Ω (ℓ ^ ν) g = 1 :=
  and_iff_right ⟨g, rfl⟩

variable (ℓ E) in
/-- The character `cyc⁺` of `G_F` modulo `ℓ ^ ν`. -/
def cyclotomicPlusMod (ν : ℕ) : Gal(Ω/maximalRealSubfield E) →* (ZMod (ℓ ^ ν))ˣ :=
  (Units.map (toZModPow ν).toMonoidHom).comp (cyclotomicPlus ℓ E)

lemma cyclotomicPlusMod_apply (ν : ℕ) (g : Gal(Ω/maximalRealSubfield E)) :
    cyclotomicPlusMod ℓ E ν g = cyclotomicCharMod Ω (ℓ ^ ν) (ofGalPlus g) := by
  simp [cyclotomicPlusMod, cyclotomicCharMod_prime_pow_eq, cyclotomicPlus_apply]

lemma cyclotomicKerPlus_le_ker (ν : ℕ) :
    (cyclotomicKerPlus ℓ E ν).toSubgroup ≤ (cyclotomicPlusMod ℓ E ν).ker := by
  intro g hg
  obtain ⟨s, rfl⟩ := (mem_inf.1 hg).left
  simpa [cyclotomicPlusMod_apply] using toGalPlus_mem_cyclotomicKerPlus_iff.1 hg

lemma isOpen_ker_cyclotomicPlusMod (ν : ℕ) :
    IsOpen ((cyclotomicPlusMod ℓ E ν).ker : Set Gal(Ω/maximalRealSubfield E)) :=
  isOpen_mono (cyclotomicKerPlus_le_ker ν) (cyclotomicKerPlus ℓ E ν).isOpen

variable (ℓ E) in
/-- The module `ℤ/ℓ^ν` with `G_F` acting by `(cyc⁺) ^ (-e)`. -/
abbrev tateTwistPlus (ν e : ℕ) : DiscreteModule (ZMod (ℓ ^ ν)) Gal(Ω/maximalRealSubfield E) :=
  .of (charRep (ZMod (ℓ ^ ν)) (cyclotomicPlusMod ℓ E ν ^ e)⁻¹)
    (((Continuous.of_isOpen_ker _ (isOpen_ker_cyclotomicPlusMod ν)).pow e).inv.fst'.smul
      continuous_snd)

lemma tateTwistPlus_ρ (ν e : ℕ) (g : Gal(Ω/maximalRealSubfield E)) (a : ZMod (ℓ ^ ν)) :
    (tateTwistPlus ℓ E ν e).ρ g a = ((cyclotomicPlusMod ℓ E ν g ^ e)⁻¹).val * a := rfl

/-- An element of the kernel of `cyc⁺` modulo `ℓ ^ ν` acts trivially on `ℤ/ℓ^ν` twisted by
`(cyc⁺) ^ (-e)`. -/
lemma tateTwistPlus_ρ_eq_one {ν : ℕ} (e : ℕ) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : cyclotomicPlusMod ℓ E ν g = 1) : (tateTwistPlus ℓ E ν e).ρ g = 1 :=
  LinearMap.ext fun a ↦ (tateTwistPlus_ρ ν e g a).trans (by simp [hg])

lemma cyclotomicPlusMod_eq_one (ν : ℕ) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : cyclotomicPlus ℓ E g = 1) : cyclotomicPlusMod ℓ E ν g = 1 := by
  simp [cyclotomicPlusMod, hg]

section Kummer

variable {ν : ℕ} (e : ℕ) {I : Type}

open Classical in
/-- A place of `Ω` above each prime `u` of `F`; if `u` lies below a member of the family `x`, it is
the place of such a member. -/
def familyPlace (x : I → FrobeniusDatum E) (u : FinPlace (maximalRealSubfield E)) : ClosurePlace :=
  if h : ∃ i : I, primeBelowPlus (x i).place = u then (x h.choose).valuationSubring else placeOver u

/-- If the prime `u` of `F` lies below a member of the family `x`, then `familyPlace x u` is the
place of such a member. -/
lemma exists_familyPlace_eq {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    ∃ i : I, primeBelowPlus (x i).place = u ∧ familyPlace x u = (x i).valuationSubring :=
  ⟨hu.choose, hu.choose_spec, dite_eq_left hu⟩

/-- The place `familyPlace x u` of `Ω` lies above the prime `u` of `F`. -/
lemma isPlaceOver_familyPlace {x : I → FrobeniusDatum E} (u : FinPlace (maximalRealSubfield E)) :
    IsPlaceOver (familyPlace x u) u := by
  by_cases hu : ∃ i : I, primeBelowPlus (x i).place = u
  · obtain ⟨i, rfl, h_place⟩ := exists_familyPlace_eq hu
    simpa [h_place] using (x i).isPlaceOver.isPlaceOver_below
  · simpa [familyPlace, hu] using u.isPlaceOver_placeOver

/-- If the prime `u` of `F` lies below a member of the family `x`, then for some `i` the inverse of
the geometric Frobenius element of `x i` is an arithmetic Frobenius element of `G_F` (for the norm
`u.q` of `u`) at `familyPlace x u`, the chosen place of `Ω` above `u`. -/
lemma exists_isFrob_familyPlace {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    ∃ i : I, IsFrob (familyPlace x u) u.q (toGalPlus E (x i).frob⁻¹) := by
  obtain ⟨i, rfl, h_place⟩ := exists_familyPlace_eq hu
  exact ⟨i, by simpa [h_place, q_primeBelowPlus, isFrob_toGalPlus_iff, -map_inv]
    using (x i).isFrob_inv⟩

variable (ℓ) in
/-- The set `S₀` of the primes of `F` above `ℓ` or below a member of the finite family `x`. -/
def familyPrimes [Finite I] (x : I → FrobeniusDatum E) :
    Finset (FinPlace (maximalRealSubfield E)) :=
  (Set.toFinite (placesDividing (maximalRealSubfield E) ℓ ∪
    Set.range fun i : I ↦ primeBelowPlus (x i).place)).toFinset

lemma mem_familyPrimes [Finite I] {x : I → FrobeniusDatum E}
    {u : FinPlace (maximalRealSubfield E)} :
    u ∈ familyPrimes ℓ x ↔
      (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal ∨ ∃ i : I, primeBelowPlus (x i).place = u :=
  Set.Finite.mem_toFinset _

/-- Let `F` be the maximal real subfield of `E`, `x` a finite family of `ν`-split places and `u` a
prime of `F` off `ℓ` below a member of `x`. Then the decomposition group of `familyPlace x u`, the
chosen place above `u`, lies in the kernel of `cyc⁺` modulo `ℓ ^ ν`, because inertia and a Frobenius
element do. -/
lemma cyclotomicPlusMod_eq_one_of_mem_decompGroup [Finite I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i)) {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u)
    (hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u)) :
    cyclotomicPlusMod ℓ E ν g = 1 := by
  have h_place : IsPlaceOver (familyPlace x u) u := isPlaceOver_familyPlace u
  obtain ⟨i, hi⟩ : ∃ i : I, IsFrob (familyPlace x u) u.q (toGalPlus E (x i).frob⁻¹) :=
    exists_isFrob_familyPlace hu
  obtain ⟨-, h_cyc : cyclotomicCharMod Ω (ℓ ^ ν) (x i).frob = 1⟩ := hx i
  have h_frob : toGalPlus E (x i).frob⁻¹ ∈ (cyclotomicPlusMod ℓ E ν).ker := by
    rw [MonoidHom.mem_ker, cyclotomicPlusMod_apply, ofGalPlus_toGalPlus, map_inv, h_cyc, inv_one]
  have h_inertia :
      inertiaGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u) ≤ (cyclotomicPlusMod ℓ E ν).ker :=
    fun a ha ↦ cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_mem_inertiaAbove ⟨u, hℓ, _, h_place, ha⟩)
  exact h_place.decompGroup_le hi (isOpen_ker_cyclotomicPlusMod ν) h_inertia h_frob hg

/-- The setting over `F` for the exponent `e` and a finite family `x` of `ν`-split places: the
module `ℤ/ℓ^ν` with the action `(cyc⁺) ^ (-e)`, the subgroup `G_ν`, and the set `S₀` of the primes
of `F` above `ℓ` or below `x`. The local condition at a prime `u` consists of the functions on the
decomposition group of `familyPlace x u` that vanish on its part in `ker cyc⁺` if `u` lies above
`ℓ`, and that vanish everywhere otherwise. -/
def kummerSetting [Finite I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i)) :
    RelationSetting (tateTwistPlus ℓ E ν e) (ℓ ^ ν) where
  nsmul_eq_zero a := by simp [CharP.cast_eq_zero]
  subgroup := cyclotomicKerPlus ℓ E ν
  apply_eq_of_mem g hg a := LinearMap.congr_fun
    (tateTwistPlus_ρ_eq_one e (cyclotomicKerPlus_le_ker ν hg)) a
  cyclotomicCharMod_eq_one _ hg := (mem_inf.1 hg).right
  notMem_of_isComplexConj hc hc_mem := notMem_range_toGalPlus hc (mem_inf.1 hc_mem).left
  ρ_eq_one_of_isComplexConj hc :=
    tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_isComplexConj hc))
  localPrimes := familyPrimes ℓ x
  unramified := by
    rintro g ⟨u, hu, hg⟩
    exact tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_mem_inertiaAbove
      ⟨u, fun hℓ ↦ hu (mem_familyPrimes.2 (.inl hℓ)), hg⟩))
  place := familyPlace x
  isPlaceOver := isPlaceOver_familyPlace
  allowed u := .pi {g | (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal → cyclotomicPlus ℓ E g = 1} ⊥
  coboundary_le u hu := by
    rintro _ ⟨a, rfl⟩ g hg
    have g_triv : cyclotomicPlusMod ℓ E ν g = 1 := by
      by_cases hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal
      exacts [cyclotomicPlusMod_eq_one ν (hg hℓ), cyclotomicPlusMod_eq_one_of_mem_decompGroup hx
        ((mem_familyPrimes.1 hu).resolve_left hℓ) hℓ g.property]
    change (tateTwistPlus ℓ E ν e).ρ g a - a = 0
    simp [tateTwistPlus_ρ_eq_one e g_triv]

/-- A Kummer map of exponent `e` off `T` for the family `x` of `ν`-split places: the restriction to
`G` of a relation off `T` in `kummerSetting e hx`, where `n ∈ ℤ/ℓ^ν` stands for the character
`a ↦ a n / ℓ ^ ν` of `ℤ/ℓ^ν`. It vanishes outside `G_ν`.

Let `M` be `ℤ/ℓ^ν` with the action `(cyc⁺) ^ (-e)`. A relation off `T`
(`New.RelationSetting.IsRelation`) is a locally constant homomorphism `y : G_ν → Hom(M, ℚ/ℤ)`,
extended by zero to `G_F`, with `y (g u g⁻¹) = cyc(g) · y u ∘ g⁻¹`, zero on inertia at the primes
outside `T`, and such that `∑ p, y(φ_p)(z(γ_p)) = 0`. This sum runs over any finite family of
distinct primes `p ∉ T` of `F` with Frobenius elements `φ_p ∈ G_ν` and tame generators `γ_p`, and
`z` is any cocycle in `M` that satisfies the local conditions at `S₀`, vanishes at complex
conjugations and is unramified off `S₀` and the `p`. These are properties of the restriction to
`G_ν` of a dual cocycle, with ramification allowed at the possibly larger set `T`. -/
def IsKummerMap [Finite I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)) : Prop :=
  ∃ y ∈ (kummerSetting e hx).relations T,
    ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)), y (toGalPlus E g) a = ofZMod (ℓ ^ ν) (a * ψ g)

end Kummer

/-- A function `ψ : G → ℤ/ℓ^ν` has the Kummer type of exponent `e` if it is locally constant and, on
the kernel `G_ν` of the cyclotomic character modulo `ℓ ^ ν`, it is a homomorphism that complex
conjugation negates and that conjugation by `g ∈ G` multiplies by `cyc(g) ^ (e + 1)`. -/
structure HasKummerType (ν e : ℕ) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)) : Prop where
  /-- `ψ` is continuous for the discrete topology. -/
  isLocallyConstant : IsLocallyConstant ψ
  /-- `ψ` is a homomorphism on `G_ν`. -/
  map_mul {a b : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 → cyclotomicCharMod Ω (ℓ ^ ν) b = 1 →
    ψ (a * b) = ψ a + ψ b
  /-- `ψᶜ = -ψ` on `G_ν`. -/
  map_conjGal {a : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 → ψ (conjGal a) = -ψ a
  /-- `ψ (g a g⁻¹) = cyc(g) ^ (e + 1) ψ a` for `a ∈ G_ν`. -/
  map_conj (g : Gal(Ω/E)) {a : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 →
    ψ (g * a * g⁻¹) = cyclotomicCharMod Ω (ℓ ^ ν) g ^ (e + 1) * ψ a

namespace HasKummerType

lemma map_one {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ) : ψ 1 = 0 := by
  simpa using hψ.map_mul (a := 1) (b := 1) (_root_.map_one _) (_root_.map_one _)

/-- A function of Kummer type takes inverses to negatives on the elements that fix the
`ℓ ^ ν`-th roots of unity. -/
lemma map_inv {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ) {a : Gal(Ω/E)}
    (ha : cyclotomicCharMod Ω (ℓ ^ ν) a = 1) : ψ a⁻¹ = -ψ a := by
  rw [eq_neg_iff_add_eq_zero, ← hψ.map_mul (by simp [ha]) ha, inv_mul_cancel, hψ.map_one]

/-- A function of Kummer type takes powers to multiples on the elements that fix the `ℓ ^ ν`-th
roots of unity. -/
lemma map_pow {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ) {a : Gal(Ω/E)}
    (ha : cyclotomicCharMod Ω (ℓ ^ ν) a = 1) (n : ℕ) : ψ (a ^ n) = n * ψ a := by
  induction n with
  | zero => simp [hψ.map_one]
  | succ n ih => rw [pow_succ, hψ.map_mul (by simp [ha]) ha, ih, Nat.cast_succ, add_one_mul]

end HasKummerType

/-- Let `ψ` be a Kummer map of exponent `e` off `T`: the value at `g ∈ G` of a relation `y` is the
character `a ↦ a ψ(g) / ℓ ^ ν` of `ℤ/ℓ^ν`. Then `ψ` is locally constant, and on `G_ν` it is a
homomorphism that complex conjugation negates and that conjugation by `g ∈ G` multiplies by
`cyc(g) ^ (e + 1)`. -/
theorem IsKummerMap.hasKummerType {ν e : ℕ} {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap e hx T ψ) : HasKummerType ν e ψ := by
  obtain ⟨y, (hy : (kummerSetting e hx).IsRelation T y), hyψ⟩ := hψ
  have h_val (g : Gal(Ω/E)) : ofZMod (ℓ ^ ν) (ψ g) = y (toGalPlus E g) 1 := by rw [hyψ, one_mul]
  -- Conjugation by `g ∈ G_F` multiplies `ψ` by `cyc(g) cyc⁺(g) ^ e`.
  have h_conj (g : Gal(Ω/maximalRealSubfield E)) {a : Gal(Ω/E)}
      (ha : cyclotomicCharMod Ω (ℓ ^ ν) a = 1) : y (g * toGalPlus E a * g⁻¹) 1 =
        ofZMod (ℓ ^ ν) (cyclotomicCharMod Ω (ℓ ^ ν) g * cyclotomicPlusMod ℓ E ν g ^ e * ψ a) := by
    rw [hy.map_conj g _ (toGalPlus_mem_cyclotomicKerPlus_iff.2 ha), hyψ, tateTwistPlus_ρ]
    exact (map_nsmul (ofZMod (ℓ ^ ν)) _ _).symm.trans (congrArg _ (by simp [mul_assoc]))
  refine ⟨?_, fun {a b} ha hb ↦ ?_, fun {a} ha ↦ ?_, fun g a ha ↦ ?_⟩
  · refine .desc ψ (ofZMod (ℓ ^ ν)) ?_ ofZMod_injective
    rw [comp_def, funext h_val]
    exact (hy.isLocallyConstant.comp_continuous isOpenEmbedding_toGalPlus.continuous).comp (· 1)
  · apply ofZMod_injective
    rw [map_add, h_val, h_val, h_val, map_mul,
      hy.map_mul _ (toGalPlus_mem_cyclotomicKerPlus_iff.2 ha) _
        (toGalPlus_mem_cyclotomicKerPlus_iff.2 hb)]
    exact AddMonoidHom.add_apply _ _ _
  · -- At `c` the factor is `-1`.
    have h_cyc : cyclotomicPlusMod ℓ E ν (conjPlus E) = 1 :=
      cyclotomicPlusMod_eq_one ν (cyclotomicPlus_eq_one_of_isComplexConj isComplexConj_conjPlus)
    have h_conj_c : y (toGalPlus E (conjGal a)) 1 = ofZMod (ℓ ^ ν) (-ψ a) := by
      simpa [toGalPlus_conjGal, inv_eq_of_mul_eq_one_right conjPlus_mul_self, h_cyc,
        isComplexConj_conjPlus.cyclotomicCharMod_eq_neg_one] using h_conj (conjPlus E) ha
    exact ofZMod_injective ((h_val _).trans h_conj_c)
  · -- On `G` the factor is `cyc(g) ^ (e + 1)`.
    apply ofZMod_injective
    rw [h_val, map_mul, map_mul, map_inv, h_conj _ ha, cyclotomicPlusMod_apply, ofGalPlus_toGalPlus,
      show cyclotomicCharMod Ω (ℓ ^ ν) (toGalPlus E g) = cyclotomicCharMod Ω (ℓ ^ ν) g from rfl,
        pow_succ']

/-- Let `z` be a cocycle of `G` for `cyc ^ (-e)` modulo `ℓ ^ ν` that is invariant under complex
conjugation. Its extension `z⁺` to `G_F`, given by `z⁺ (g c) = z g`, is a cocycle for
`(cyc⁺) ^ (-e)`. -/
lemma comp_ofGalPlus_mem_Z1 {ν e : ℕ} {z : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hz : z ∈ Z1 (charRep (ZMod (ℓ ^ ν)) (cyclotomicCharMod Ω (ℓ ^ ν) ^ e)⁻¹))
    (h_even : ∀ g : Gal(Ω/E), z (conjGal g) = z g) :
    z ∘ ofGalPlus ∈ Z1 (tateTwistPlus ℓ E ν e).ρ := by
  refine ⟨hz.1.comp continuous_ofGalPlus, fun g h ↦ ?_⟩
  obtain h_mul | h_mul := ofGalPlus_mul_eq_or g h <;>
    simp [h_mul, hz.2, h_even, charRep, cyclotomicPlusMod_apply]

/-- Let `Ω` be the algebraic closure of `ℚ`, `F` the maximal real subfield of the CM field `E`, `x`
a finite family of `ν`-split places, `S₀` the set of primes of `F` above `ℓ` or below `x`, and `P` a
set of primes of `F` disjoint from `S₀`. Let `z : Gal(Ω/E) → ℤ/ℓ^ν` be a cocycle for `cyc ^ (-e)`
that is invariant under complex conjugation `c`, unramified off `ℓ` and the primes above `P`, zero
on the part in `ker cyc` of the decomposition groups above `ℓ`, and zero at the Frobenius elements
of `x`. Extend `z` to `z⁺ = z ∘ ofGalPlus` on `G_F = Gal(Ω/F)` by `z⁺ (g c) = z g`, and `cyc` to
`cyc⁺` by `cyc⁺ c = 1`. Then `2 z⁺` lies in `(kummerSetting e hx).cocycles P`: it is a cocycle of
`G_F` in `ℤ/ℓ^ν` for `(cyc⁺) ^ (-e)`, is unramified off `S₀ ∪ P`, vanishes at complex conjugations,
and for `u ∈ S₀` vanishes on the decomposition group of the chosen place `familyPlace x u` (only on
its part in `ker cyc⁺` if `u` lies above `ℓ`). -/
lemma two_nsmul_comp_ofGalPlus_mem_cocycles {ν e : ℕ} {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {z : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hz : z ∈ Z1 (charRep (ZMod (ℓ ^ ν)) (cyclotomicCharMod Ω (ℓ ^ ν) ^ e)⁻¹))
    (h_even : ∀ g : Gal(Ω/E), z (conjGal g) = z g) {P : Set (FinPlace (maximalRealSubfield E))}
    (hP : ∀ u ∈ familyPrimes ℓ x, u ∉ P)
    (h_unr : ∀ g ∈ inertiaAbove (primeBelowPlus ⁻¹'
      (placesDividing (maximalRealSubfield E) ℓ ∪ P)ᶜ), z g = 0)
    (h_loc : ∀ g ∈ shaLocalSet ℓ E 1, z g = 0) (h_frob : ∀ i : I, z (x i).frob = 0) :
    2 • (z ∘ ofGalPlus) ∈ (kummerSetting e hx).cocycles P := by
  -- `X` is `z⁺` as a cocycle.
  let X : Z1 (tateTwistPlus ℓ E ν e).ρ := ⟨z ∘ ofGalPlus, comp_ofGalPlus_mem_Z1 hz h_even⟩
  obtain ⟨-, h_coc⟩ := X.2
  have h_ine (g : Gal(Ω/maximalRealSubfield E))
      (hg : g ∈ inertiaAbove (placesDividing _ ℓ ∪ P)ᶜ) : (2 • X).1 g = 0 := by
    simp [X, h_unr _ (ofGalPlus_mem_inertiaAbove hg)]
  -- For `g ∈ ker cyc⁺` we have `2 z⁺ g = z⁺ (g ^ 2)`.
  have h_sq (g : Gal(Ω/maximalRealSubfield E)) (hg : cyclotomicPlus ℓ E g = 1) :
      (2 • X).1 g = X.1 (g * g) := by
    rw [h_coc g g, tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν hg)]
    exact two_nsmul _
  have h_complex (c : Gal(Ω/maximalRealSubfield E)) (hc : IsComplexConj c) : (2 • X).1 c = 0 := by
    rw [h_sq c (cyclotomicPlus_eq_one_of_isComplexConj hc), hc.mul_self]
    simpa using h_coc 1 1
  -- Above `ℓ`: `g ^ 2` lies in `G`, in the decomposition group and in the kernel of `cyc`.
  have h_above {u : FinPlace (maximalRealSubfield E)}
      (hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
      (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u))
      (hg_cyc : cyclotomicPlus ℓ E g = 1) : (2 • X).1 g = 0 := by
    obtain ⟨s, hs⟩ := mul_self_mem_of_index_two index_range_toGalPlus g
    have hs_dec : toGalPlus E s ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u) := by
      simpa only [hs] using mul_mem hg hg
    have hs_cyc : cyclotomicChar Ω ℓ s = 1 := by
      rw [← ofGalPlus_toGalPlus s, ← cyclotomicPlus_apply, hs, map_mul, hg_cyc, one_mul]
    have hs_zero : z s = 0 :=
      h_loc s ⟨_, (isPlaceOver_familyPlace u).valuation_natCast_lt_one_iff.2 hℓ, hs_dec, hs_cyc⟩
    rw [h_sq g hg_cyc, ← hs]
    simpa [X] using hs_zero
  -- Below `x`: inertia and a Frobenius element topologically generate the decomposition group.
  have h_below {u : FinPlace (maximalRealSubfield E)} (hu : u ∈ familyPrimes ℓ x)
      (hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
      (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u)) :
      (2 • X).1 g = 0 := by
    have h_place : IsPlaceOver (familyPlace x u) u := isPlaceOver_familyPlace u
    obtain ⟨i, hi⟩ := exists_isFrob_familyPlace ((mem_familyPrimes.1 hu).resolve_left hℓ)
    refine Z1.eq_zero_on_decompGroup (2 • X) h_place hi
      (fun a ha ↦ h_ine a ⟨u, not_or.2 ⟨hℓ, hP u hu⟩, _, h_place, ha⟩) ?_ g hg
    -- `map_inv` would move the inverse outside `toGalPlus`, hiding `ofGalPlus_toGalPlus`.
    simp [X, -map_inv, show z (x i).frob⁻¹ = 0 from (cocycleKer _ hz.2).inv_mem (h_frob i)]
  refine ⟨⟨(2 • X).2, ?_⟩, ?_, h_complex⟩
  · -- Off `S₀ ∪ P` the prime lies in particular off `ℓ` and `P`.
    rintro g ⟨u, hu, hg⟩
    exact h_ine g ⟨u, fun h ↦ hu (h.imp_left fun hℓ ↦ mem_familyPrimes.2 (.inl hℓ)), hg⟩
  rintro u hu ⟨g, hg⟩ hg_cyc
  by_cases hℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal
  exacts [h_above hℓ hg (hg_cyc hℓ), h_below hu hℓ hg]

omit [ThePrime ℓ] in
/-- Let `F` be the maximal real subfield of `E`. If a prime `t` of `E` lies above `ℓ`, or is the
place of one of the `w j` or a complex conjugate of one, then the prime of `F` below `t`
(`primeBelowPlus t`) lies above `ℓ` or is below the place of one of the `w j`. -/
lemma primeBelowPlus_mem_of_mem_conjClosure {J : Type} {w : J → FrobeniusDatum E} {t : FinPlace E}
    (ht : t ∈ placesDividing E ℓ ∪ Set.conjClosure (Set.range fun j : J ↦ (w j).place)) :
    primeBelowPlus t ∈ placesDividing (maximalRealSubfield E) ℓ ∪
      Set.range fun j : J ↦ primeBelowPlus (w j).place := by
  obtain hℓ | ⟨j, hj⟩ | ⟨j, hj⟩ : (ℓ : 𝓞 E) ∈ t.asIdeal ∨ (∃ j : J, (w j).place = t) ∨
      ∃ j : J, (w j).place = star t := by
    simpa [placesDividing] using ht
  · exact .inl (by simpa [placesDividing] using hℓ)
  · exact .inr ⟨j, by simp [hj]⟩
  · exact .inr ⟨j, by simp [hj, primeBelowPlus_star]⟩

/-- Let `x` and `w` be finite families of `ν`-split places and `T` a finite set of primes of `F`
containing those above `ℓ` or below `x`, such that the `w j` lie above distinct primes of `F`
outside `T`. Let `γ j` be tame generators at the `w j` normalised over `F`. Let `ψ` be a Kummer map
off `T`: it comes from an equivariant homomorphism from `G_ν` to the Cartier dual of a twist of
`ℤ/ℓ^ν` over `F`, unramified outside `T`, that satisfies reciprocity against the `ℤ/ℓ^ν`-valued
cocycles of `Gal(Ω/F)` in `(kummerSetting e hx).cocycles`. Let `z` be an even class of exponent `e`
for `w` that vanishes at the Frobenius elements of `x`. Then `∑ j, ψ(φ_j) · 2 z(γ_j) = 0`, where
`φ_j` is the Frobenius element of `w j`. -/
theorem IsKummerMap.sum_eq_zero {ν e : ℕ} {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap e hx T ψ) (hT : familyPrimes ℓ x ⊆ T)
    {J : Type} [Fintype J] {w : J → FrobeniusDatum E} (hw : ∀ j : J, IsNuSplitPlace ν (w j))
    (w_inj : Injective fun j : J ↦ primeBelowPlus (w j).place)
    (w_notMem : ∀ j : J, primeBelowPlus (w j).place ∉ T) {γ : J → Gal(Ω/E)}
    (hγ : ∀ j : J, IsTameGeneratorFor (K := maximalRealSubfield E) (ℓ ^ ν) (w j).valuationSubring
      (toGalPlus E (γ j)))
    {O : CoeffRing ℓ} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun j : J ↦ (w j).place) ν e)
    (h_frob : ∀ i : I, z (x i).frob = 0) :
    ∑ j : J, (ψ (w j).frob).val • 2 • z (γ j) = 0 := by
  -- The additive maps `f` to `ℤ/ℓ^ν` separate points, so we may replace `z` by `f ∘ z`.
  refine eq_zero_of_forall_mem_Z1_of_mem_evenClasses hz fun f hf ↦ ?_
  obtain ⟨⟨-, h_unr, -⟩, h_even, h_loc⟩ := hz.imp_left mem_selmerModule_iff.1
  have h_mem : 2 • ((fun g ↦ f (z g)) ∘ ofGalPlus) ∈
      (kummerSetting e hx).cocycles (Set.range fun j ↦ primeBelowPlus (w j).place) := by
    refine two_nsmul_comp_ofGalPlus_mem_cocycles hf (by simp [h_even]) ?_
      (fun g ⟨t, ht, h_inertia⟩ ↦ ?_) (fun g hg ↦ by simp [h_loc g hg]) (by simp [h_frob])
    · rintro u hu ⟨j, rfl⟩
      exact w_notMem j (hT hu)
    · simp [h_unr g ⟨t, fun h ↦ ht (primeBelowPlus_mem_of_mem_conjClosure h), h_inertia⟩]
  -- The primes below the `w j` are split, with the arithmetic Frobenius elements `φ_j⁻¹`.
  let p (j : J) : SplitPrime (ℓ ^ ν) (kummerSetting e hx).subgroup :=
    { prime := primeBelowPlus (w j).place
      place := (w j).valuationSubring
      isPlaceOver := (w j).isPlaceOver.isPlaceOver_below
      frob := toGalPlus E (w j).frob⁻¹
      isFrob := by simpa [q_primeBelowPlus, isFrob_toGalPlus_iff, -map_inv] using (w j).isFrob_inv
      frob_mem := toGalPlus_mem_cyclotomicKerPlus_iff.2 (by simpa using (hw j).2)
      tameGenerator := toGalPlus E (γ j)
      isTameGeneratorFor := hγ j }
  have h_inv (j : J) : ψ (w j).frob⁻¹ = -ψ (w j).frob := hψ.hasKummerType.map_inv (hw j).2
  obtain ⟨y, (hy : (kummerSetting e hx).IsRelation T y), hyψ⟩ := hψ
  have h_term (j : J) : y (p j).frob ((2 • (fun g ↦ f (z g)) ∘ ofGalPlus) (p j).tameGenerator) =
      ofZMod (ℓ ^ ν) (2 • f (z (γ j)) * ψ (w j).frob⁻¹) := by
    change y (toGalPlus E (w j).frob⁻¹) (2 • f (z (ofGalPlus (toGalPlus E (γ j))))) = _
    rw [ofGalPlus_toGalPlus, hyψ]
  have h_sum : ∑ j, 2 • f (z (γ j)) * ψ (w j).frob⁻¹ = 0 := by
    apply ofZMod_injective
    rw [map_sum, map_zero]
    exact (sum_congr rfl fun j _ ↦ (h_term j).symm).trans
      (hy.sum_eq_zero p w_inj w_notMem _ h_mem)
  suffices h_image : ∑ j, (ψ (w j).frob).val • 2 • f (z (γ j)) = 0 by
    simpa only [map_sum, map_nsmul] using h_image
  simpa [h_inv, mul_comm] using h_sum

/-- At a prime of degree one of `E` there is a tame generator in `G` normalised over `F`: an element
of inertia that moves an `m`-th root of a uniformiser of `F` by the fixed root of unity. -/
lemma exists_isTameGeneratorFor_toGalPlus (m : ℕ) [NeZero m] (w : FrobeniusDatum E) :
    ∃ γ : Gal(Ω/E),
      IsTameGeneratorFor (K := maximalRealSubfield E) m w.valuationSubring (toGalPlus E γ) := by
  have h_place := w.isPlaceOver.isPlaceOver_below (K := maximalRealSubfield E)
  obtain ⟨δ, hδ⟩ := exists_isTameGeneratorFor Gal(Ω/maximalRealSubfield E) m h_place
  obtain ⟨γ, rfl⟩ := inertiaGroup_le_range_toGalPlus _ h_place hδ.1
  exact ⟨γ, hδ⟩

/-- Let `w` consist of a prime of `E` of prime norm not above `ℓ`, a place of `Ω` above it and a
Frobenius element, and let `γ ∈ G` be a tame generator at that place, normalised over `F`. Let `O`
be the ring of integers of a finite Galois extension of `ℚ_ℓ` and `z` an even class for `S`: a
locally constant cocycle of `G` in `(O/ℓ^ν)(-e)`, invariant under complex conjugation, unramified
off `ℓ`, `S` and `S̄`, and zero on the elements of `ker cyc` in decomposition groups above `ℓ`; its
values are vectors of length one (indexed by `Unit`) over `QuotSpan (ℓ ^ ν) = O/ℓ^ν`. Then the value
of `z` at an element `τ` of the inertia group at that place is a multiple of `z γ`. -/
lemma exists_apply_eq_nsmul_of_mem_evenClasses {ν e : ℕ} {w : FrobeniusDatum E}
    (hℓ : (ℓ : 𝓞 E) ∉ w.place.asIdeal) {γ τ : Gal(Ω/E)}
    (hγ : IsTameGeneratorFor (K := maximalRealSubfield E) (ℓ ^ ν) w.valuationSubring
      (toGalPlus E γ))
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) w.valuationSubring) {O : CoeffRing ℓ} {S : Set (FinPlace E)}
    {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)} (hz : z ∈ evenClasses O S ν e) :
    ∃ n : ℕ, z τ = n • z γ := by
  have h_place : IsPlaceOver w.valuationSubring (primeBelowPlus w.place) :=
    w.isPlaceOver.isPlaceOver_below
  have h_notMem : ↑(ℓ ^ ν) ∉ (primeBelowPlus w.place).asIdeal :=
    fun h ↦ hℓ (w.place.isPrime.mem_of_pow_mem ν (by simpa using h))
  let : Module (ZMod (ℓ ^ ν)) (Unit → QuotSpan (ℓ ^ ν : ↑O)) :=
    AddCommGroup.zmodModule fun _ ↦ funext fun _ ↦ nsmul_quot_eq_zero rfl.dvd _
  obtain ⟨h_coc, -, -, h_locallyConstant⟩ := mem_selmerModule_iff.1 hz.1
  have h_add : ∀ g ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) w.valuationSubring,
      ∀ k ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) w.valuationSubring,
      z (ofGalPlus (g * k)) = z (ofGalPlus g) + z (ofGalPlus k) := by
    intro g hg k hk
    obtain ⟨a, rfl⟩ := inertiaGroup_le_range_toGalPlus _ h_place hg
    obtain ⟨b, rfl⟩ := inertiaGroup_le_range_toGalPlus _ h_place hk
    simp [← map_mul, h_coc, tateTwist, cyclotomicInv,
      cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨w.place, hℓ, _, w.isPlaceOver, hg⟩]
  simpa using hγ.exists_apply_eq_nsmul h_place h_notMem (τ := toGalPlus E τ) hτ
    (fun g ↦ z (ofGalPlus g)) (h_locallyConstant.comp_continuous continuous_ofGalPlus) h_add

/-- The reciprocity law `New.Selmer.IsKummerMap.sum_eq_zero` with one term left. Let `x` and `w` be
finite families of `ν`-split places. Let `T` contain the primes of `F` above `ℓ` or below `x`, and
let the `w i` lie above distinct primes of `F` outside `T`. Let `ψ` be a Kummer map off `T` that
vanishes at the Frobenius elements of `w` except at `w j`. Let `O` be the ring of integers of a
finite Galois extension of `ℚ_ℓ` and `z` an even class: a cocycle in `(O/ℓ^ν)(-e)` that is invariant
under complex conjugation, unramified off `ℓ`, the `w i` and their conjugates, and zero on the
elements of `ker cyc` in decomposition groups above `ℓ`. Suppose that `z` vanishes at the Frobenius
elements of `x`. Then every `n` divisible by `2 ψ(φ_j)` in `ℤ/ℓ^ν`, with `φ_j` the Frobenius element
at `w j`, kills the value of `z` at the chosen generator `(w j).isPlaceOver.tameGenerator` of tame
inertia at `w j`. -/
theorem IsKummerMap.nsmul_apply_tameGenerator_eq_zero {ν e : ℕ} {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} {hx : ∀ i : I, IsNuSplitPlace ν (x i)}
    {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap e hx T ψ) (hT : familyPrimes ℓ x ⊆ T)
    {J : Type} [Fintype J] {w : J → FrobeniusDatum E} (hw : ∀ i : J, IsNuSplitPlace ν (w i))
    (w_inj : Injective fun i : J ↦ primeBelowPlus (w i).place)
    (w_notMem : ∀ i : J, primeBelowPlus (w i).place ∉ T)
    {j : J} (h_zero : ∀ i : J, i ≠ j → ψ (w i).frob = 0)
    {O : CoeffRing ℓ} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun i : J ↦ (w i).place) ν e)
    (h_frob : ∀ i : I, z (x i).frob = 0)
    {n : ℕ} (hn : 2 * ψ (w j).frob ∣ n) : n • z (w j).isPlaceOver.tameGenerator = 0 := by
  choose γ hγ using fun i : J ↦ exists_isTameGeneratorFor_toGalPlus (ℓ ^ ν) (w i)
  have h_term : (ψ (w j).frob).val • 2 • z (γ j) = 0 := by
    rw [← hψ.sum_eq_zero hT hw w_inj w_notMem hγ hz h_frob, Fintype.sum_eq_single j]
    exact fun i hi ↦ by simp [h_zero i hi]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, z (w j).isPlaceOver.tameGenerator = m • z (γ j) :=
    exists_apply_eq_nsmul_of_mem_evenClasses (hw j).1 (hγ j) (w j).isPlaceOver.tameGenerator.2 hz
  -- The values of `z` form a module over `ℤ/ℓ^ν`, in which `n = 2 ψ(φ_j) a`.
  let : Module (ZMod (ℓ ^ ν)) (Unit → QuotSpan (ℓ ^ ν : ↑O)) :=
    AddCommGroup.zmodModule fun _ ↦ funext fun _ ↦ nsmul_quot_eq_zero rfl.dvd _
  obtain ⟨a, ha⟩ : ∃ a : ZMod (ℓ ^ ν), (n : ZMod (ℓ ^ ν)) = 2 * ψ (w j).frob * a := hn
  have h_kill : (2 * ψ (w j).frob) • z (γ j) = 0 := by
    rwa [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ ν)), ZMod.natCast_zmod_val,
      ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ ν)), smul_smul, Nat.cast_ofNat, mul_comm] at h_term
  rw [hm, smul_comm, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ ν)) n, ha, mul_comm, mul_smul, h_kill,
    smul_zero, smul_zero]

/-- The reduction `G_ν → 𝔽_ℓ` of a map to `ℤ/ℓ^ν`. -/
def reductionModL {ν : ℕ} (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν))
    (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker) : ZMod ℓ :=
  (ψ g).cast

/-- The space spanned by the reductions `G_ν → 𝔽_ℓ` of the Kummer maps of exponent `e` for the
family `x`, off `T`. -/
def kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i)) (T : Finset (FinPlace (maximalRealSubfield E))) :
    Submodule (ZMod ℓ) ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker → ZMod ℓ) :=
  Submodule.span (ZMod ℓ) (reductionModL '' {ψ | IsKummerMap e hx T ψ})

/-- Elements of `ℤ/ℓ^ν` with the same image in `ℤ/ℓ` differ by a multiple of `ℓ`. -/
lemma natCast_dvd_sub_of_cast_eq {ν : ℕ} {a b : ZMod (ℓ ^ ν)}
    (h : (a.cast : ZMod ℓ) = b.cast) : (ℓ : ZMod (ℓ ^ ν)) ∣ a - b := by
  rw [← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff] at h
  simpa using map_dvd (Int.castRingHom (ZMod (ℓ ^ ν))) h.symm.dvd

/-- Let `x` be a finite family of `ν`-split places, and let `y` be a relation off the finite set `T`
of primes of the maximal real subfield `F`: an equivariant homomorphism from `G_ν` to the characters
`ℤ/ℓ^ν → ℚ/ℤ`, extended by zero to `G_F = Gal(Ω/F)`, unramified outside `T` and subject to a
reciprocity law. There is a function `ψ : G → ℤ/ℓ^ν` such that the value of `y` at each `g ∈ G` is
the character `a ↦ a ψ(g) / ℓ ^ ν`. -/
lemma exists_apply_toGalPlus_eq_ofZMod {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (y : (kummerSetting e hx).relations T) :
    ∃ ψ : Gal(Ω/E) → ZMod (ℓ ^ ν), ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)),
      y.val (toGalPlus E g) a = ofZMod (ℓ ^ ν) (a * ψ g) := by
  have h_tors (g : Gal(Ω/E)) : ℓ ^ ν • y.val (toGalPlus E g) 1 = 0 := by
    simp [← map_nsmul, CharP.cast_eq_zero]
  choose ψ hψ using fun g ↦ exists_ofZMod (h_tors g)
  refine ⟨ψ, fun g a ↦ ?_⟩
  -- Both sides are additive in `a` and agree at `1`.
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [← nsmul_eq_mul, map_nsmul, hψ, ← nsmul_one, map_nsmul]
  rfl

/-- Let `ℓ` be a prime, `E` a CM field that contains a primitive `5040`-th root of unity, `G_ν` the
subgroup of `Gal(Ω/E)` that fixes the `ℓ ^ ν`-th roots of unity, `x` a finite family of `ν`-split
places and `T` a finite set of primes of the maximal real subfield `F`. The Kummer maps
`ψ : Gal(Ω/E) → ℤ/ℓ^ν` of exponent `e` off `T` come from the equivariant homomorphisms from `G_ν` to
the Cartier dual of a twist of `ℤ/ℓ^ν` over `F` that are unramified outside `T` and satisfy a
reciprocity law. Then `kummerReductions e hx T`, the span over `𝔽_ℓ` of the functions
`ψ mod ℓ : G_ν → 𝔽_ℓ`, is finite. -/
lemma finite_kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) : Finite (kummerReductions e hx T) := by
  -- A relation determines its Kummer map, and there are finitely many relations.
  choose ψ hψ using exists_apply_toGalPlus_eq_ofZMod e hx T
  have h_fin : {ψ' | IsKummerMap e hx T ψ'}.Finite := by
    refine (Set.finite_range ψ).subset ?_
    rintro ψ' ⟨y, hy, hyψ⟩
    refine ⟨⟨y, hy⟩, funext fun g ↦ ofZMod_injective ?_⟩
    rw [← one_mul (ψ _ g), ← one_mul (ψ' g)]
    exact (hψ ⟨y, hy⟩ g 1).symm.trans (hyψ g 1)
  have : Module.Finite (ZMod ℓ) (kummerReductions e hx T) := .span_of_finite _ (h_fin.image _)
  exact Module.finite_of_finite (ZMod ℓ)

/-- Let `G_ν` be the subgroup of `G = Gal(Ω/E)` that fixes the `ℓ ^ ν`-th roots of unity, `x` a
finite family of `ν`-split places and `T` a finite set of primes of the maximal real subfield `F`.
Let `M*` be the group of characters `ℤ/ℓ^ν → ℚ/ℤ`. A relation off `T` is an equivariant homomorphism
`y : G_ν → M*`, extended by zero to `Gal(Ω/F)`, unramified outside `T` and subject to a reciprocity
law; its Kummer map `ψ : G → ℤ/ℓ^ν` is given by `y g a = a ψ(g) / ℓ ^ ν`. There are no more
reductions `Gal(Ω/F) → M* / ℓ M*` of relations than elements in the `𝔽_ℓ`-span of the reductions
`G_ν → 𝔽_ℓ` of Kummer maps, because the reduction of `y` is determined by that of `ψ`. -/
lemma card_reductions_le {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) :
    Nat.card ((kummerSetting e hx).reductions ℓ T) ≤ Nat.card (kummerReductions e hx T) := by
  have : Finite (kummerReductions e hx T) := finite_kummerReductions e hx T
  choose ψ hψ using exists_apply_toGalPlus_eq_ofZMod e hx T
  -- Choose a relation for each reduction; taking the reduction of its Kummer map is injective.
  have h_lift (f : (kummerSetting e hx).reductions ℓ T) :
      ∃ y : (kummerSetting e hx).relations T, ∀ σ, Submodule.Quotient.mk (y.1 σ) = f.1 σ := by
    obtain ⟨y, hy, h_red⟩ := Submodule.mem_map.1 f.2
    exact ⟨⟨y, hy⟩, congr_fun h_red⟩
  choose y h_red using h_lift
  have h_kummer (f : (kummerSetting e hx).reductions ℓ T) : IsKummerMap e hx T (ψ (y f)) :=
    ⟨(y f).1, (y f).2, hψ (y f)⟩
  let reduction (f : (kummerSetting e hx).reductions ℓ T) : kummerReductions e hx T :=
    ⟨reductionModL (ψ (y f)), Submodule.subset_span (Set.mem_image_of_mem _ (h_kummer f))⟩
  refine Nat.card_le_card_of_injective reduction fun f f' h ↦ Subtype.ext (funext fun σ ↦ ?_)
  rw [← h_red f σ, ← h_red f' σ, Submodule.Quotient.eq]
  by_cases hσ : σ ∈ (kummerSetting e hx).subgroup
  · -- On `G_ν` the two Kummer maps differ by `ℓ t`.
    obtain ⟨g, rfl⟩ := hσ.1
    have h_cast : ((ψ (y f) g).cast : ZMod ℓ) = (ψ (y f') g).cast :=
      congr_fun (congr_arg Subtype.val h) ⟨g, toGalPlus_mem_cyclotomicKerPlus_iff.1 hσ⟩
    obtain ⟨t, ht⟩ := natCast_dvd_sub_of_cast_eq h_cast
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨(ofZMod (ℓ ^ ν)).comp (.mulRight t), Submodule.mem_top, CharacterModule.ext _ fun a ↦ ?_⟩
    change ofZMod (ℓ ^ ν) (ℓ * a * t) = (y f).1 (toGalPlus E g) a - (y f').1 (toGalPlus E g) a
    rw [hψ (y f), hψ (y f'), mul_comm _ a, mul_assoc, ← ht, mul_sub, map_sub]
    rfl
  · simp [(y f).2.eq_zero_of_notMem σ hσ, (y f').2.eq_zero_of_notMem σ hσ]

/-- Let `ℓ` be a prime, `ν > 0`, `E` a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity, `F` its maximal real subfield and `G_ν` the subgroup of
`G = Gal(Ω/E)` that fixes the `ℓ ^ ν`-th roots of unity. Let the `x i` be finitely many `ν`-split
places above distinct primes of `F`, and let `E` have at least four infinite places. A Kummer map
`ψ : G → ℤ/ℓ^ν` of exponent `e` off `T` comes from an equivariant homomorphism from `G_ν` to the
Cartier dual of a twist of `ℤ/ℓ^ν` over `F`, unramified outside `T` and subject to a reciprocity
law; conjugation by `g ∈ G` multiplies it by `cyc(g) ^ (e + 1)`. Then there is a finite set `T` of
primes of `F`, containing those above `ℓ` or below the `x i`, such that the functions
`ψ mod ℓ : G_ν → 𝔽_ℓ` span a space of dimension greater than the number of the `x i`. -/
theorem exists_card_lt_finrank_kummerReductions {ν : ℕ} (hν : 0 < ν) (e : ℕ)
    (h_places : 4 ≤ card (InfinitePlace E)) {I : Type} [Fintype I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (x_inj : Injective fun i : I ↦ primeBelowPlus (x i).place) :
    ∃ T : Finset (FinPlace (maximalRealSubfield E)), familyPrimes ℓ x ⊆ T ∧
      card I < Module.finrank (ZMod ℓ) (kummerReductions e hx T) := by
  classical
  let D := kummerSetting e hx
  have hℓ_dvd : ℓ ∣ ℓ ^ ν := dvd_pow_self ℓ hν.ne'
  -- The kernel of `cyc⁺` lies in `G_ν ∪ G_ν c`.
  have h_ker (g : Gal(Ω/maximalRealSubfield E)) (hg : cyclotomicPlus ℓ E g = 1) :
      g ∈ D.subgroup ∨ g * conjPlus E ∈ D.subgroup := by
    have h_mem : toGalPlus E (ofGalPlus g) ∈ D.subgroup :=
      toGalPlus_mem_cyclotomicKerPlus_iff.2
        ((cyclotomicPlusMod_apply ν g).symm.trans (cyclotomicPlusMod_eq_one ν hg))
    rw [toGalPlus_ofGalPlus] at h_mem
    split at h_mem <;> simp [h_mem]
  have h_torsion : Nat.card {a : tateTwistPlus ℓ E ν e // ℓ • a = 0} = ℓ :=
    (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (ℓ ^ ν)) ℓ).trans
      (by simp [Nat.gcd_eq_right hℓ_dvd])
  obtain ⟨T, hT, h_count⟩ : ∃ T : Finset (FinPlace (maximalRealSubfield E)),
      familyPrimes ℓ x ⊆ T ∧
        ℓ ^ (#{u ∈ D.localPrimes | ↑ℓ ∉ u.1} + 1) ≤ Nat.card (D.reductions ℓ T) :=
    -- The last argument is the definition of the local conditions above `ℓ` in `kummerSetting`.
    D.exists_pow_le_card_reductions hℓ_dvd (by rwa [card_infinitePlace_eq_card_infinitePlace E])
      continuous_cyclotomicPlus (fun g ↦ four_dvd_cyclotomicChar_sub_one _) h_ker h_torsion fun _ ↦
        rfl
  refine ⟨T, hT, ?_⟩
  have h_primes : card I ≤ #{u ∈ D.localPrimes | ↑ℓ ∉ u.1} :=
    card_le_card_of_injOn (fun i ↦ primeBelowPlus (x i).place)
      (by simp [D, kummerSetting, mem_familyPrimes, (hx _).1]) x_inj.injOn
  have h_pow : ℓ ^ (card I + 1) ≤ ℓ ^ Module.finrank (ZMod ℓ) (kummerReductions e hx T) := calc
    _ ≤ ℓ ^ (#{u ∈ D.localPrimes | ↑ℓ ∉ u.1} + 1) := Nat.pow_le_pow_right NeZero.one_le (by gcongr)
    _ ≤ Nat.card (D.reductions ℓ T) := h_count
    _ ≤ Nat.card (kummerReductions e hx T) := card_reductions_le e hx T
    _ = _ := have := finite_kummerReductions e hx T
      by simp [Module.natCard_eq_pow_finrank (K := ZMod ℓ)]
  exact (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).1 h_pow

end New.Selmer

end

end GrhPort5

-- New.Congruences.FirstOrder.TrianglePrimes
section GrhPort6

/-!
# Taylor–Wiles places in a triangle for the even classes, with prescribed Frobenii

Auxiliary (Taylor–Wiles) places that cut down the even classes of the Tate twists, with Frobenius
data in a prescribed set.

The places are indexed by an exponent e > 0 and a test point, and are chosen one after another. Step
1 finds a new Kummer map (`New.Selmer.IsKummerMap`) and an element that the earlier maps kill and at
which the value of the new map is a given product. Step 2 gets from Chebotarev's theorem a place
whose Frobenius element has twice these values under the maps, and at which even classes take twice
their value at the test point. Step 3 applies the reciprocity law of each Kummer map at its own
place and the later ones.

Throughout, ℓ is a prime, Ω is the algebraic closure of ℚ, and E is a CM field embedded in Ω that
contains a primitive 5040-th root of unity (`New.CMFieldWithRoot5040`); F is its maximal real
subfield, and `New.Selmer.primeBelowPlus` w is the prime of F below a prime w of E.
`New.cyclotomicChar` (written cyc) is the ℓ-adic cyclotomic character; G_ν is the kernel of its
reduction `New.cyclotomicCharMod` modulo ℓ^ν, and `New.conjGal` is the conjugation of Galois
elements by complex conjugation. The letter γ denotes a Galois element that separates the exponents;
in `New.Selmer.exists_isPrimeTriangle` it generates the Galois group modulo the kernel of cyc, and
the triangle is stated for γ⁻¹.

* `New.Selmer.exists_isPrimeTriangle`: for each ν > 0 there are Taylor–Wiles places of level ℓ^ν,
  indexed by one finite ordered set, that satisfy `New.Selmer.IsPrimeTriangle` and have their
  Frobenius data in a prescribed set.

Notions from other files:
* `New.CoeffRing`: The coefficient rings: rings of integers of the finite Galois extensions of ℚ_ℓ
  inside its algebraic closure.
* `New.Selmer.evenClasses`: The even classes: cocycles c in (O/ℓ^ν)(−e), O a coefficient ring,
  unramified off ℓ and a given set of places with their conjugates, with c(`conjGal` g) = c(g), that
  vanish on the elements of trivial cyc in the decomposition groups above ℓ.
* `New.Selmer.IsNuSplitPlace`: A condition on Frobenius data (w, A, σ), which consist of w of prime
  norm, A a place of Ω above w and σ a geometric Frobenius at A: w is not above ℓ, σ fixes μ_{ℓ^ν}.
* `New.Selmer.HasKummerType`: A continuous map to ℤ/ℓ^ν, an odd homomorphism on G_ν, that
  conjugation by a multiplies by cyc(a)^(e + 1); Kummer maps of exponent e have it.
* `New.Selmer.IsKummerMap`: A Kummer map of exponent e for a finite family x of split places, off a
  finite set T of primes of F: the restriction to Gal(Ω/E) of a relation over F. It has the Kummer
  type of exponent e and is unramified off T. For a finite family w of split places above distinct
  primes of F outside T it satisfies a reciprocity law: a linear relation among the values of a
  cocycle over F at the tame generators of w, with the values of the map at the Frobenius elements
  of w as coefficients. The cocycle must satisfy local conditions at the primes above ℓ and below
  the places of x.
* `New.Selmer.IsPrimeTriangle`: Ordered places whose tame generators and Frobenius elements cut down
  the even classes one after another, up to given powers of ℓ.
* `New.mostFrobenii`: The filter of most Frobenii. A set X of data (w, A, σ) belongs to it if each
  nonempty open set of Galois elements has a nonempty open part U such that, for almost all w, X
  contains every datum with σ ∈ U.
* `New.mostFrobeniiAt`: The filter of most Frobenii near g: the same filter, refined by the
  condition that σ lies near g.

## Relation to the literature

Taylor–Wiles primes, equally many at every ℓ-power level, are chosen in triangular form by means of
a count over the real subfield, which gives reciprocity laws for even classes in Tate twists. Each
new Frobenius kills the earlier Kummer maps but not the new one, and their reciprocity laws remove
the even classes. No bound for the even classes is needed; for small ℓ congruences between the
twists cost a power of ℓ for each prime. Tame ramification governed by Frobenius in the Kummer field
of units and the inductive choice of primes at every level are known. Related work: Gras–Munnier,
Extensions cycliques T-totalement ramifiées, 1998; Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions
with prescribed ramification, 2022; Taylor–Wiles, Ring-theoretic properties of certain Hecke
algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last Theorem (2.19), 1995; Dotto–Thorne, Residually
reducible representations of rank 2, 2026.
-/

open New Patching Function Finset Fintype Filter PadicInt WellFoundedLT OddPart

/-- Let `u` be a unit of `ℤ_ℓ` such that every `u ^ a - 1` with `0 < a < t` divides `ℓ ^ h`, and
let `t + 2 ≤ y`. If `n` divides `ℓ ^ (3 * h)`, then `n` times the product of the `u ^ a - u ^ k`
over the `k < t` other than a given `a < t` divides `ℓ ^ (y * h)`. -/
lemma New.Selmer.mul_prod_pow_sub_pow_dvd {ℓ : ℕ} [ThePrime ℓ] {t y h : ℕ} {u : ℤ_[ℓ]ˣ}
    (hy : t + 2 ≤ y) (hu : ∀ a ∈ Set.Ioo 0 t, (u ^ a).val - 1 ∣ ℓ ^ h) (a : Fin t) {n : ℤ_[ℓ]}
    (hn : n ∣ ℓ ^ (3 * h)) :
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣ ℓ ^ (y * h) := by
  have h_lt (b k : Fin t) (hkb : k < b) : (u ^ b.val).val - (u ^ k.val).val ∣ ℓ ^ h := by
    have h_eq : (u ^ b.val).val - (u ^ k.val).val =
        ((u ^ (b.val - k.val)).val - 1) * (u ^ k.val).val := by
      rw [sub_one_mul, ← Units.val_mul, ← pow_add, Nat.sub_add_cancel hkb.le]
    rw [h_eq, Units.mul_right_dvd]
    exact hu _ ⟨Nat.sub_pos_of_lt hkb, by omega⟩
  have h_ne (k : Fin t) (hk : k ∈ ({a}ᶜ : Finset (Fin t))) :
      (u ^ a.val).val - (u ^ k.val).val ∣ ℓ ^ h := by
    rcases (show k ≠ a by simpa using hk).lt_or_gt with hlt | hgt
    · exact h_lt a k hlt
    · simpa using (h_lt k a hgt).neg_left
  calc
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣
      ℓ ^ (3 * h) * ∏ _k ∈ ({a}ᶜ : Finset (Fin t)), (ℓ ^ h : ℤ_[ℓ]) :=
      mul_dvd_mul hn (prod_dvd_prod_of_dvd _ _ h_ne)
    _ = ℓ ^ ((3 + (t - 1)) * h) := by simp [card_compl, pow_add, add_mul, pow_mul']
    _ ∣ ℓ ^ (y * h) := pow_dvd_pow _ (Nat.mul_le_mul_right h (by grind [a.isLt]))

/-- A family of vectors, none of which lies in the span of the earlier ones, is linearly
independent. -/
lemma New.Selmer.linearIndependent_of_notMem_span_Iio {F V J : Type} [Field F] [AddCommGroup V]
    [Module F V] [LinearOrder J] {v : J → V}
    (hv : ∀ j : J, v j ∉ Submodule.span F (v '' Set.Iio j)) : LinearIndependent F v := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ (?_ : LinearIndepOn F v s)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s h_lt ih =>
    rw [coe_insert]
    exact ih.insert fun h ↦ hv j (Submodule.span_mono (Set.image_mono fun x hx ↦ h_lt x hx) h)

/-- Let `ν > 0`, and let the maps `ψ i` from a group to `ℤ/ℓ^ν` send products to sums. If their
reductions modulo `ℓ` are linearly independent, then together they take every family of values (by
Nakayama's lemma). -/
lemma New.Selmer.surjective_of_linearIndependent_cast {ℓ ν : ℕ} [Fact ℓ.Prime] (hν : 0 < ν)
    {A ι : Type} [Group A] [Fintype ι] {ψ : ι → A → ZMod (ℓ ^ ν)}
    (h_mul : ∀ (i : ι) (a b : A), ψ i (a * b) = ψ i a + ψ i b)
    (h_indep : LinearIndependent (ZMod ℓ) fun (i : ι) (a : A) ↦ ((ψ i a).cast : ZMod ℓ)) :
    Surjective fun (a : A) (i : ι) ↦ ψ i a := by
  -- The image spans modulo `ℓ`, so by Nakayama's lemma it is everything.
  let red : ZMod (ℓ ^ ν) →+* ZMod ℓ := ZMod.castHom (dvd_pow_self ℓ hν.ne') (ZMod ℓ)
  let Ψ : Additive A →+ ι → ZMod (ℓ ^ ν) :=
    .mk' (fun a i ↦ ψ i a.toMul) fun a b ↦ funext fun i ↦ h_mul i _ _
  let Ψ₁ : Additive A →+ ι → ZMod ℓ := (red.toAddMonoidHom.compLeft ι).comp Ψ
  have h_span : (⊤ : Submodule (ZMod ℓ) (ι → ZMod ℓ)) ≤ Ψ₁.range.toZModSubmodule ℓ := by
    rw [← span_flip_eq_top_iff_linearIndependent.2 h_indep, Submodule.span_le]
    exact fun _ ⟨a, ha⟩ ↦ ⟨.ofMul a, ha⟩
  -- So the image and the multiples of `ℓ` generate everything.
  let N : Submodule (ZMod (ℓ ^ ν)) (ι → ZMod (ℓ ^ ν)) := Ψ.range.toZModSubmodule (ℓ ^ ν)
  let 𝔪 : Ideal (ZMod (ℓ ^ ν)) := .span {(ℓ : ZMod (ℓ ^ ν))}
  have h_sup : ⊤ ≤ N ⊔ 𝔪 • ⊤ := fun v _ ↦ by
    obtain ⟨a, ha⟩ : ∃ a, Ψ₁ a = fun i ↦ red (v i) := h_span Submodule.mem_top
    have h_dvd (i : ι) : (ℓ : ZMod (ℓ ^ ν)) ∣ v i - Ψ a i := by
      simpa using map_dvd (Int.castRingHom (ZMod (ℓ ^ ν)))
        ((ZMod.natCast_eq_natCast_iff (Ψ a i).val (v i).val ℓ).1
          (by simpa [Ψ₁, red] using congrFun ha i)).dvd
    choose t ht using h_dvd
    rw [show v = Ψ a + (ℓ : ZMod (ℓ ^ ν)) • t from funext fun i ↦ by simp [← ht i]]
    exact Submodule.add_mem_sup ⟨a, rfl⟩
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  have h_jacobson : 𝔪 ≤ Ideal.jacobson ⊥ :=
    (Ideal.span_singleton_le_iff_mem _).2
      (Ideal.radical_le_jacobson ⟨ν, (Nat.cast_pow ℓ ν).symm.trans (ZMod.natCast_self _)⟩)
  intro v
  obtain ⟨a, ha⟩ : v ∈ N := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    h_jacobson h_sup Submodule.mem_top
  exact ⟨a.toMul, ha⟩

/-- Let `ℓ` be a prime, `Ω` the algebraic closure of `ℚ`, and `E ⊆ Ω` a CM field with a primitive
`5040`-th root of unity and at least four infinite places. Let `ν > 0`, and let `G_ν ≤ Gal(Ω/E)` be
the subgroup that fixes the `ℓ ^ ν`-th roots of unity. Let `x` be a finite family of split places
above distinct primes of the real subfield `F`, and let `v i : G_ν → ℤ/ℓ` be any maps with the same
indices. Then for some finite set `T` of primes of `F` that contains `familyPrimes ℓ x` (the primes
above `ℓ` or below the `x i`), some Kummer map `ψ` of exponent `e` for `x` off `T` has its reduction
`G_ν → ℤ/ℓ` outside the span of the `v i`. -/
lemma New.Selmer.exists_isKummerMap_notMem_span {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} (hν : 0 < ν) (e : ℕ) (h_inf_places : 4 ≤ Core.numInfPlaces E)
    {I : Type} [Fintype I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (x i).place)
    (v : I → (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker → ZMod ℓ) :
    ∃ (T : Finset (FinPlace (NumberField.maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)),
      familyPrimes ℓ x ⊆ T ∧ IsKummerMap e hx T ψ ∧
        reductionModL ψ ∉ Submodule.span (ZMod ℓ) (Set.range v) := by
  obtain ⟨T, hT, h_dim⟩ : ∃ T, familyPrimes ℓ x ⊆ T ∧
      Fintype.card I < Module.finrank (ZMod ℓ) (kummerReductions e hx T) :=
    exists_card_lt_finrank_kummerReductions hν e h_inf_places hx primeBelow_inj
  by_contra! h_mem
  -- Otherwise the Kummer reductions would span at most as many dimensions as there are maps `v`.
  have h_le : kummerReductions e hx T ≤ Submodule.span (ZMod ℓ) (Set.range v) :=
    Submodule.span_le.2 <| Set.image_subset_iff.2 fun ψ hψ ↦ h_mem T ψ hT hψ
  have : Module.Finite (ZMod ℓ) (Submodule.span (ZMod ℓ) (Set.range v)) :=
    .span_of_finite _ (Set.finite_range v)
  exact h_dim.not_ge ((Submodule.finrank_mono h_le).trans (finrank_range_le_card v))

/-- Conjugation separates the exponents. Let `cyc` be `cyclotomicCharMod Ω (ℓ ^ ν)`, with `Ω` the
algebraic closure of `ℚ`, and let `G_ν` be its kernel. For a finite set `s` of exponents below `t`
and `g ∈ G_ν` there is `g' ∈ G_ν` at which every map `ψ` of exponent `d` takes the value
`∏_{a ∈ s} (cyc γ ^ d - cyc γ ^ a) · ψ g`. -/
lemma New.Selmer.exists_apply_eq_prod_mul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t : ℕ} (γ : Gal(Ω/E)) {g : Gal(Ω/E)}
    (hg : cyclotomicCharMod Ω (ℓ ^ ν) g = 1) (s : Finset (Fin t)) :
    ∃ g' : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ ν) g' = 1 ∧
      ∀ {d : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)}, HasKummerType ν d ψ → ψ g' =
        (∏ a ∈ s, ((cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ d -
          (cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ a.val)) * ψ g := by
  set c : (ZMod (ℓ ^ ν))ˣ := cyclotomicCharMod Ω (ℓ ^ ν) γ with hc
  induction s using Finset.induction with
  | empty => exact ⟨g, hg, by simp⟩
  | insert a s ha ih =>
    -- Conjugation by `γ` followed by the power `c⁻¹` multiplies a map of exponent `d` by `c ^ d`.
    obtain ⟨b, hb, hbψ⟩ := ih
    refine ⟨(γ * b * γ⁻¹) ^ (c⁻¹).val.val * b ^ (-c.val ^ a.val).val, by simp [hb],
      fun {d ψ} hψ ↦ ?_⟩
    calc ψ ((γ * b * γ⁻¹) ^ (c⁻¹).val.val * b ^ (-c.val ^ a.val).val)
        = (c⁻¹).val * (c.val ^ (d + 1) * ψ b) + -c.val ^ a.val * ψ b := by
          rw [hψ.map_mul (by simp [hb]) (by simp [hb]), hψ.map_pow (by simp [hb]), hψ.map_pow hb,
            hψ.map_conj γ hb, ← hc, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = (c.val ^ d - c.val ^ a.val) * ψ b := by
          linear_combination (c.val ^ d * ψ b) * c.inv_mul
      _ = (∏ a' ∈ insert a s, (c.val ^ d - c.val ^ a'.val)) * ψ g := by
          rw [hbψ hψ, prod_insert ha, mul_assoc]

/-- The separating element for the auxiliary places. Let `ν > 0`, let `ψ i` be maps of exponent
`ty i` and `ψ₀` a map of exponent `e`. Suppose the reductions modulo `ℓ` (`reductionModL`) of the
`ψ i` with `ty i = e` are linearly independent, and the reduction of `ψ₀` is not in their span. Then
some `u` with `cyclotomicCharMod Ω (ℓ ^ ν) u = 1` has `ψ i u = 0` for all `i` and
`ψ₀ u = ∏_{k ≠ e} (cyc γ ^ e - cyc γ ^ k)` over the `k < t`. Here `cyc` is
`cyclotomicCharMod Ω (ℓ ^ ν)` and `Ω` is the algebraic closure of `ℚ`. -/
lemma New.Selmer.exists_separating_element {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t : ℕ} (hν : 0 < ν) (γ : Gal(Ω/E)) (e : Fin t) {I : Type} [Fintype I]
    (ty : I → Fin t) {ψ : I → Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hψ : ∀ i : I, HasKummerType ν (ty i) (ψ i))
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I | ty i = e} ↦ reductionModL (ψ i))
    {ψ₀ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ₀ : HasKummerType ν e ψ₀)
    (h_notMem : reductionModL ψ₀ ∉
      Submodule.span (ZMod ℓ) (Set.range fun i : {i : I | ty i = e} ↦ reductionModL (ψ i))) :
    ∃ u : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ ν) u = 1 ∧ (∀ i : I, ψ i u = 0) ∧
      ψ₀ u = ∏ k ∈ {e}ᶜ, ((cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ e.val -
        (cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ k.val) := by
  -- `ψ₀` and the maps of exponent `e` together are onto; let `g` go to `1` under `ψ₀` and to `0`
  -- under the others.
  let Ψ (o : Option {i : I | ty i = e}) (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker) :
      ZMod (ℓ ^ ν) := o.elim (ψ₀ g) fun i ↦ ψ i g
  have h_onto : Surjective fun g o ↦ Ψ o g := by
    refine surjective_of_linearIndependent_cast hν ?_ ?_
    · rintro (_ | i) a b
      exacts [hψ₀.map_mul a.2 b.2, (hψ i).map_mul a.2 b.2]
    · have h_eq : (fun o g ↦ ((Ψ o g).cast : ZMod ℓ)) =
          fun o ↦ o.casesOn' (reductionModL ψ₀) fun i ↦ reductionModL (ψ i) := by
        funext o
        cases o <;> rfl
      simpa only [h_eq] using h_indep.option h_notMem
  obtain ⟨g, hg⟩ := h_onto fun o ↦ o.elim 1 fun _ ↦ 0
  have hg₀ : ψ₀ g = 1 := congrFun hg none
  have hg_zero (i : I) (hi : ty i = e) : ψ i g = 0 := congrFun hg (some ⟨i, hi⟩)
  -- Remove the other exponents by conjugation.
  obtain ⟨u, hu, huψ⟩ := exists_apply_eq_prod_mul γ g.2 {e}ᶜ
  refine ⟨u, hu, fun i ↦ ?_, ?_⟩
  · rw [huψ (hψ i)]
    by_cases hi : ty i = e
    · exact mul_eq_zero_of_right _ (hg_zero i hi)
    · exact mul_eq_zero_of_left (prod_eq_zero (i := ty i) (by simpa using hi) (sub_self _)) _
  · rw [huψ hψ₀, hg₀, mul_one]

/-- Let `δ, g` have trivial cyclotomic character, let `u` fix `μ_{ℓ^ν}`, and let `f`, with values in
`ℤ/ℓ^ν`, satisfy `f (a * b) = f a + f b` whenever `a` has trivial cyclotomic character and `b` fixes
`μ_{ℓ^ν}`. In its value at `δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))` the first factor
contributes `ℓ ^ ν • f δ = 0`, which leaves a signed sum of the values at
`g, conjGal g, u, conjGal u`. -/
lemma New.Selmer.additive_apply_pow_mul_conj {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1)
    (hg : cyclotomicChar Ω ℓ g = 1) (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1)
    {f : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hf : ∀ a b : Gal(Ω/E), cyclotomicChar Ω ℓ a = 1 →
      cyclotomicCharMod Ω (ℓ ^ ν) b = 1 → f (a * b) = f a + f b) :
    f (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))) =
      f g + f (conjGal g) + (f u - f (conjGal u)) := by
  have h_div : f u = f (u / conjGal u) + f (conjGal u) := by
    -- `conjGal` preserves the cyclotomic character.
    simpa using hf (u / conjGal u) (conjGal u) (by simp)
      (by simpa [cyclotomicCharMod_prime_pow_eq] using hu)
  have h_pow (n : ℕ) :
      f (δ ^ n * (g * conjGal g * (u / conjGal u))) =
        n • f δ + (f g + f (conjGal g) + f (u / conjGal u)) := by
    induction n with
    | zero => simp [hf, hg, cyclotomicCharMod_prime_pow_eq]
    | succ n ih =>
      rw [pow_succ', mul_assoc, hf δ _ hδ (by simp [cyclotomicCharMod_prime_pow_eq, hδ, hg]), ih,
        succ_nsmul]
      ring
  simp [h_pow, h_div, CharP.cast_eq_zero]

/-- Let `Ω` be the algebraic closure of `ℚ`, let `δ, g : Gal(Ω/E)` have trivial `ℓ`-adic cyclotomic
character `cyc`, and let `u` lie in the group `G_ν` that fixes `μ_{ℓ^ν}`. Near
`δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))`, where `conjGal` is conjugation by complex
conjugation, a map `ψ` of exponent `e` takes the value `2 * ψ u`. -/
lemma New.Selmer.HasKummerType.eventually_eq_two_mul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ)
    {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1) (hg : cyclotomicChar Ω ℓ g = 1)
    (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))), ψ s = 2 * ψ u := by
  have h_val : ψ (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))) = 2 * ψ u := by
    rw [additive_apply_pow_mul_conj hδ hg hu fun a b ha hb ↦
        hψ.map_mul (by simp [cyclotomicCharMod_prime_pow_eq, ha]) hb,
      hψ.map_conjGal hu, hψ.map_conjGal (a := g) (by simp [cyclotomicCharMod_prime_pow_eq, hg])]
    ring
  rw [← h_val]
  exact hψ.isLocallyConstant.eventually_eq _

/-- Let `Ω` be the algebraic closure of `ℚ`, let `δ, g : Gal(Ω/E)` have trivial cyclotomic character
and let `u` fix `μ_{ℓ^ν}`; let `conjGal` be conjugation by complex conjugation. Near
`δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))` all even classes `c` of exponent `e` unramified off
`ℓ`, for all coefficient rings `O`, take the value `2 • c g`. -/
lemma New.Selmer.evenClasses_eventually_eq_two_nsmul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} (e : ℕ) {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1)
    (hg : cyclotomicChar Ω ℓ g = 1) (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))),
      ∀ O : CoeffRing ℓ, ∀ c ∈ evenClasses O ∅ ν e, c s = 2 • c g := by
  set σ : Gal(Ω/E) := δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))
  -- There are finitely many cocycles in `ℤ/ℓ^ν(-e)` unramified off `ℓ`; all are constant near `σ`.
  let χ : Gal(Ω/E) →* (ZMod (ℓ ^ ν))ˣ := cyclotomicCharMod Ω (ℓ ^ ν)
  let V : DiscreteModule (ZMod (ℓ ^ ν)) Gal(Ω/E) :=
    .of (charRep (ZMod (ℓ ^ ν)) (χ ^ e)⁻¹)
      ((((Continuous.of_isOpen_ker χ Fact.out).pow e).inv).fst'.smul continuous_snd)
  have h_const : ∀ᶠ s in nhds σ,
      ∀ c ∈ Z1 V.ρ ⊓ .pi (inertiaAbove (placesDividing E ℓ)ᶜ) ⊥, c s = c σ :=
    (selmerZ1.finite_unramified_cocycles V (placesDividing E ℓ).toFinite).eventually_all.mpr
      fun c ⟨⟨hc_cont, _⟩, _⟩ ↦ (continuous_discrete_rng.mp hc_cont (c σ)).mem_nhds rfl
  filter_upwards [h_const] with s hs O c hc
  -- It is enough to test against the additive maps `φ` to `ℤ/ℓ^ν` that make `φ ∘ c` a continuous
  -- cocycle for `V`.
  have ⟨hc_sel, hc_even, _⟩ := hc
  obtain ⟨hc_coc, hc_unr, -, -⟩ := mem_selmerModule_iff.mp hc_sel
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_Z1_of_mem_evenClasses hc fun φ hφ ↦ ?_)
  have h_mem :
      (fun a : Gal(Ω/E) ↦ φ (c a)) ∈ Z1 V.ρ ⊓ .pi (inertiaAbove (placesDividing E ℓ)ᶜ) ⊥ :=
    ⟨hφ, by simp +contextual [hc_unr]⟩
  have h_add (a b : Gal(Ω/E)) (ha : cyclotomicChar Ω ℓ a = 1)
    (_ : cyclotomicCharMod Ω (ℓ ^ ν) b = 1) :
      φ (c (a * b)) = φ (c a) + φ (c b) := by simp [hc_coc, tateTwist, cyclotomicInv, ha]
  have h_val : φ (c s) = φ (c g) + φ (c (conjGal g)) + (φ (c u) - φ (c (conjGal u))) :=
    (hs _ h_mem).trans (additive_apply_pow_mul_conj (f := fun a ↦ φ (c a)) hδ hg hu h_add)
  -- As `c` is even, the values at `g, conjGal g` add up and those at `u, conjGal u` cancel.
  have h_two : φ (c s) = φ (c g) + φ (c g) := by simpa [hc_even] using h_val
  rw [map_sub, h_two, map_nsmul, two_nsmul, sub_self]

/-- Choice along a well-founded order: if, for every `f` whose values before `j` satisfy `P` with
their predecessors, some value satisfies `P j` with the values of `f` before `j`, then some function
satisfies `P` at every index with its values at the earlier ones. -/
lemma New.Selmer.exists_forall_of_wellFoundedLT {J X : Type} [Preorder J] [WellFoundedLT J]
    [Nonempty X] {P : ∀ j : J, (Set.Iio j → X) → X → Prop}
    (h_step : ∀ (f : J → X) (j : J),
      (∀ i : J, i < j → P i (fun k : Set.Iio i ↦ f k) (f i)) →
        ∃ x : X, P j (fun k : Set.Iio j ↦ f k) x) :
    ∃ f : J → X, ∀ j : J, P j (fun i : Set.Iio j ↦ f i) (f j) := by
  let f : J → X := fix fun j g ↦ Classical.epsilon (P j fun i ↦ g i i.prop)
  refine ⟨f, fun j ↦ ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [show f j = Classical.epsilon (P j fun i : Set.Iio j ↦ f i) from fix_eq _ j]
    exact Classical.epsilon_spec (h_step f j ih)

/-- What is chosen at one index of the triangle: a split place of `E`, a map from `Gal(Ω/E)` to
`ℤ/ℓ^ν` (`Ω` is the algebraic closure of `ℚ`), and a finite set of primes of the real subfield that
this place and the later ones have to avoid. -/
structure New.Selmer.TriangleEntry (ℓ : ℕ) (E : Type) [ThePrime ℓ] [Field E] [CMFieldWithRoot5040 E]
    (ν : ℕ) where
  /-- The place with its Frobenius element. -/
  frobeniusDatum : FrobeniusDatum E
  /-- The place is not above `ℓ` and its Frobenius element fixes the `ℓ^ν`-th roots of unity. -/
  isNuSplitPlace : IsNuSplitPlace (ℓ := ℓ) ν frobeniusDatum
  /-- The primes to avoid. -/
  avoidedPrimes : Finset (FinPlace (NumberField.maximalRealSubfield E))
  /-- The map, a Kummer map once the entry follows earlier ones. -/
  kummerCandidate : Gal(Ω/E) → ZMod (ℓ ^ ν)

/-- The entry `q` of exponent `e` may follow the entries `f i` of exponents `ty i`: its map is a
Kummer map for the earlier places of exponent `e` and new modulo `ℓ`, and its place is a new one in
`W`, at whose Frobenius element the earlier maps vanish, twice the value of the new map divides the
loss `n`, and the even classes of exponent `e` unramified off `ℓ` take twice their value at the test
element `g`. -/
structure New.Selmer.TriangleEntry.MayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t : ℕ} {K : Type} [Finite K] (ty : K → Fin t)
    (f : K → TriangleEntry ℓ E ν) (e : Fin t) (g : Gal(Ω/E)) (n : ℕ) (W : Set (FrobeniusDatum E))
    (q : TriangleEntry ℓ E ν) : Prop where
  /-- The new map is a Kummer map of exponent `e` off `q.avoidedPrimes`: the restriction of a
  relation over the real subfield that is unramified off `q.avoidedPrimes` and whose reciprocity law
  holds at split primes off `q.avoidedPrimes`, for cocycles with local conditions above `ℓ` and
  below the earlier places of exponent `e`. -/
  isKummerMap : IsKummerMap e (fun i : {i : K | ty i = e} ↦ (f i).isNuSplitPlace) q.avoidedPrimes
    q.kummerCandidate
  /-- The primes to avoid include the primes of the real subfield above `ℓ` or below an earlier
  place of exponent `e`. -/
  familyPrimes_subset : familyPrimes ℓ (fun i : {i : K | ty i = e} ↦ (f i).frobeniusDatum) ⊆
    q.avoidedPrimes
  /-- Modulo `ℓ` the new map is independent of the earlier maps of exponent `e`. -/
  notMem_span : reductionModL q.kummerCandidate ∉
    Submodule.span (ZMod ℓ) (Set.range fun i : {i : K | ty i = e} ↦
      reductionModL (f i).kummerCandidate)
  /-- At the new Frobenius element the new map is nearly a unit: twice its value divides `n`. -/
  two_mul_dvd : 2 * q.kummerCandidate q.frobeniusDatum.frob ∣ n
  /-- At the new Frobenius element the earlier maps vanish. -/
  apply_eq_zero (i : K) : (f i).kummerCandidate q.frobeniusDatum.frob = 0
  /-- At the new Frobenius element the even classes of exponent `e` unramified off `ℓ` take twice
  their value at `g`. -/
  even_apply (O : CoeffRing ℓ) : ∀ z ∈ evenClasses O ∅ ν e, z q.frobeniusDatum.frob = 2 • z g
  /-- The new place lies above a new prime of the real subfield. -/
  primeBelowPlus_ne (i : K) : primeBelowPlus (f i).frobeniusDatum.place ≠ primeBelowPlus
    q.frobeniusDatum.place
  /-- It avoids the primes excluded by the earlier maps. -/
  notMem_earlier (i : K) : primeBelowPlus q.frobeniusDatum.place ∉ (f i).avoidedPrimes
  /-- It avoids the primes excluded by the new map. -/
  notMem : primeBelowPlus q.frobeniusDatum.place ∉ q.avoidedPrimes
  /-- The new place, with its Frobenius element, is allowed. -/
  mem : q.frobeniusDatum ∈ W

/-- Almost all places of `E` lie neither above `ℓ` nor above a prime in a given finite set `T` of
primes of the real subfield. -/
lemma New.Selmer.eventually_primeBelowPlus_notMem {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {T : Set (FinPlace (NumberField.maximalRealSubfield E))}
    (hT : T.Finite) :
    ∀ᶠ w : FinPlace E in cofinite, ↑ℓ ∉ w.asIdeal ∧ primeBelowPlus w ∉ T := by
  filter_upwards [GaloisRep.eventually_notMem_star_notMem ℓ ∅, tendsto_place_comap_cofinite
    (algebraMap (NumberField.maximalRealSubfield E) E) hT.compl_mem_cofinite]
    with w ⟨_, _, h_off⟩ h_avoid using ⟨h_off, h_avoid⟩

/-- Let `ℓ` be a prime and `E` a CM field with a primitive `5040`-th root of unity and at least four
infinite places. Let `ν > 0`, `t + 2 ≤ y` and `4 ∣ ℓ ^ (3 h)`, let `cyc γ ^ a - 1` divide `ℓ ^ h`
for `0 < a < t`, let `g` have trivial cyclotomic character `cyc`, and, for every `g'`, let `W`
contain most Frobenii near `δ ^ ℓ ^ ν * g'` for some `δ` with trivial cyclotomic character. Let
finitely many entries `f i` lie above distinct primes of `F`, let their maps have exponents `ty i`,
and let those of exponent `e` be independent as maps `G_ν → ℤ/ℓ` (`reductionModL`). Then some entry
`q` may follow them (`MayFollow`): its map is a Kummer map of exponent `e` for the earlier places of
exponent `e`, off a set `q.avoidedPrimes` that contains the primes above `ℓ` and below these places,
and is outside the span modulo `ℓ` of the earlier maps of exponent `e`; the prime of `F` below its
place is none of the earlier ones and lies in none of the sets of primes to avoid; its datum lies in
`W`; at its Frobenius element the earlier maps vanish, twice the value of the new map divides the
loss `ℓ ^ (y * h)`, and the even classes of exponent `e` unramified off `ℓ` take twice their value
at `g`. -/
lemma New.Selmer.TriangleEntry.exists_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t y h : ℕ} {γ g : Gal(Ω/E)} (hν : 0 < ν)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) (hty : t + 2 ≤ y)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h) (e : Fin t)
    (h_four : (4 : ℤ_[ℓ]) ∣ ℓ ^ (3 * h)) (hg : cyclotomicChar Ω ℓ g = 1)
    {W : Set (FrobeniusDatum E)} (hW : ∀ g' : Gal(Ω/E),
      ∃ δ : Gal(Ω/E), cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g'))
    {I : Type} [Fintype I] (ty : I → Fin t) {f : I → TriangleEntry ℓ E ν}
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (f i).frobeniusDatum.place)
    (h_type : ∀ i : I, HasKummerType ν (ty i) (f i).kummerCandidate)
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I | ty i = e} ↦
      reductionModL (f i).kummerCandidate) :
    ∃ q : TriangleEntry ℓ E ν, MayFollow ty f e g (ℓ ^ (y * h)) W q := by
  -- Take a new map `ψ₀`, a point `u` where the earlier maps vanish while `ψ₀ u` is
  -- `∏_{k ≠ e} (cyc γ ^ e - cyc γ ^ k)`, and a Frobenius element near a suitable `σ`.
  obtain ⟨T₀, ψ₀, hT₀, hψ₀, h_notMem⟩ := exists_isKummerMap_notMem_span hν e h_inf_places
    (fun i : {i : I | ty i = e} ↦ (f i).isNuSplitPlace) (primeBelow_inj.comp Subtype.val_injective)
    fun i ↦ reductionModL (f i).kummerCandidate
  obtain ⟨u, hu, hψu, hψ₀u⟩ :=
    exists_separating_element hν γ e ty h_type h_indep hψ₀.hasKummerType h_notMem
  obtain ⟨δ, hδ, hσW⟩ := hW (g * conjGal g * (u / conjGal u))
  set σ : Gal(Ω/E) := δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u)) with hσ
  have hσ_cyc : σ ∈ (cyclotomicCharMod Ω (ℓ ^ ν)).ker := by
    simp [hσ, cyclotomicCharMod_prime_pow_eq, hδ, hg]
  have h_near : ∀ᶠ s in nhds σ, ψ₀ s = 2 * ψ₀ u ∧
    (∀ i, (f i).kummerCandidate s = 2 * (f i).kummerCandidate u) ∧
      (∀ O, ∀ z ∈ evenClasses O ∅ ν e, z s = 2 • z g) ∧ cyclotomicCharMod Ω (ℓ ^ ν) s = 1 :=
    (hψ₀.hasKummerType.eventually_eq_two_mul hδ hg hu).and <|
      (eventually_all.2 fun i ↦ (h_type i).eventually_eq_two_mul hδ hg hu).and <|
      (evenClasses_eventually_eq_two_nsmul e hδ hg hu).and
        (isOpen_ker_cyclotomicCharMod.1.mem_nhds hσ_cyc)
  let T' : Set (FinPlace (NumberField.maximalRealSubfield E)) :=
    T₀ ∪ ⋃ i, insert (primeBelowPlus (f i).frobeniusDatum.place) (f i).avoidedPrimes
  have h_most : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E,
      ↑ℓ ∉ x.place.asIdeal ∧ primeBelowPlus x.place ∉ T' :=
    eventually_mostFrobenii (eventually_primeBelowPlus_notMem (Set.toFinite T')) fun _ ↦ id
  -- The filter `mostFrobeniiAt E σ` is proper (Chebotarev): some `x₀` has all this.
  obtain ⟨x₀, hW₀, ⟨h_off, hT'⟩, hψ₀x, hψx, h_even, h_cyc⟩ :=
    nonempty_of_mem (inter_mem hσW (inter_mem_inf h_most (preimage_mem_comap h_near)))
  have h_dvd : 2 * ψ₀ x₀.frob ∣ ↑(ℓ ^ (y * h)) := by
    have h_int : (4 : ℤ_[ℓ]) * ∏ k ∈ {e}ᶜ,
        ((cyclotomicChar Ω ℓ γ ^ e.val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ (y * h) :=
      mul_prod_pow_sub_pow_dvd hty hγ_dvd e h_four
    rw [hψ₀x, hψ₀u, ← mul_assoc, show (2 * 2 : ZMod (ℓ ^ ν)) = 4 by norm_num]
    -- This is the divisibility `h_int` reduced modulo `ℓ ^ ν`.
    simpa [cyclotomicCharMod_prime_pow_eq, map_ofNat] using map_dvd (toZModPow ν) h_int
  obtain ⟨h_notMem₀, h_avoid⟩ : primeBelowPlus x₀.place ∉ T₀ ∧ ∀ i : I,
      primeBelowPlus (f i).frobeniusDatum.place ≠ primeBelowPlus x₀.place ∧
        primeBelowPlus x₀.place ∉ (f i).avoidedPrimes := by simpa [T', eq_comm] using hT'
  exact ⟨⟨x₀, ⟨h_off, h_cyc⟩, T₀, ψ₀⟩,
    { isKummerMap := hψ₀, familyPrimes_subset := hT₀, notMem_span := h_notMem
      two_mul_dvd := h_dvd
      apply_eq_zero := fun i ↦ by rw [hψx i, hψu i, mul_zero]
      even_apply := h_even
      primeBelowPlus_ne := fun i ↦ (h_avoid i).1, notMem_earlier := fun i ↦ (h_avoid i).2
      notMem := h_notMem₀, mem := hW₀ }⟩

/-- Some entry exists: at a split place, with the zero map and no primes to avoid. -/
instance New.Selmer.TriangleEntry.nonempty {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} : Nonempty (TriangleEntry ℓ E ν) := by
  have h_near : ∀ᶠ s : Gal(Ω/E) in nhds 1, cyclotomicCharMod Ω (ℓ ^ ν) s = 1 :=
    isOpen_ker_cyclotomicCharMod.1.mem_nhds (map_one _)
  obtain ⟨x, ⟨h_off, -⟩, h_cyc⟩ := nonempty_of_mem (f := mostFrobeniiAt E 1) (inter_mem_inf
    (eventually_mostFrobenii (eventually_primeBelowPlus_notMem (ℓ := ℓ) Set.finite_empty)
      fun _ ↦ id) (preimage_mem_comap h_near))
  exact ⟨x, ⟨h_off, h_cyc⟩, ∅, 0⟩

/-- Let `ℓ` be a prime, `E` a CM field with a primitive `5040`-th root of unity and at least four
infinite places, inside the algebraic closure `Ω` of `ℚ`, and `cyc` the `ℓ`-adic cyclotomic
character. Along a finite linear order `J`, with exponents `ty j` and test elements `g j` of trivial
`cyc`, entries `f j` can be chosen so that each may follow the earlier ones (`MayFollow`): its map
is a Kummer map of exponent `ty j` for the earlier places of this exponent, off its set of primes to
avoid, and is independent of their maps modulo `ℓ` on the elements fixing `μ_{ℓ^ν}`; the prime of
`F` below its place is new and avoided by none of the maps up to it; its Frobenius datum is in `W`;
at its Frobenius element the earlier maps vanish, twice the value of its map divides the loss
`ℓ ^ (y * h)`, and the even classes of exponent `ty j` unramified off `ℓ` take twice their value at
`g j`. As in `New.Selmer.TriangleEntry.exists_mayFollow`, it is assumed that `ν > 0`, that
`t + 2 ≤ y`, that `cyc γ ^ a - 1` divides `ℓ ^ h` for `0 < a < t`, that `4 ∣ ℓ ^ (3 h)` unless `J`
is empty, and that for every `g'` there is a `δ` of trivial `cyc` such that `W` contains most
Frobenii near `δ ^ ℓ ^ ν * g'` (`mostFrobeniiAt`). -/
lemma New.Selmer.TriangleEntry.exists_forall_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t y h : ℕ} {γ : Gal(Ω/E)} (hν : 0 < ν)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) (hty : t + 2 ≤ y)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h)
    {W : Set (FrobeniusDatum E)} (hW : ∀ g' : Gal(Ω/E),
      ∃ δ : Gal(Ω/E), cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g'))
    {J : Type} [Fintype J] [LinearOrder J] (ty : J → Fin t) {g : J → Gal(Ω/E)}
    (hg : ∀ j : J, cyclotomicChar Ω ℓ (g j) = 1) (h_four : Nonempty J → (4 : ℤ_[ℓ]) ∣ ℓ ^ (3 * h)) :
    ∃ f : J → TriangleEntry ℓ E ν, ∀ j : J, MayFollow (fun i : Set.Iio j ↦ ty i)
      (fun i : Set.Iio j ↦ f i) (ty j) (g j) (ℓ ^ (y * h)) W (f j) := by
  refine exists_forall_of_wellFoundedLT (P := fun j f ↦
    MayFollow (fun i : Set.Iio j ↦ ty i) f (ty j) (g j) (ℓ ^ (y * h)) W) fun f j h_prev ↦ ?_
  have h_inj : Injective fun i : Set.Iio j ↦ primeBelowPlus (f i).frobeniusDatum.place :=
    .of_lt_imp_ne fun a b hab ↦ (h_prev b b.2).primeBelowPlus_ne ⟨a, hab⟩
  have h_type (i : Set.Iio j) : HasKummerType ν (ty i) (f i).kummerCandidate :=
    (h_prev i i.2).isKummerMap.hasKummerType
  -- By induction the earlier maps of the exponent of `j` are independent modulo `ℓ`.
  have h_indep : LinearIndependent (ZMod ℓ)
      fun i : {i : Set.Iio j | ty i = ty j} ↦ reductionModL (f i.1).kummerCandidate := by
    refine linearIndependent_of_notMem_span_Iio fun i h_mem ↦
      (h_prev i i.1.2).notMem_span (Submodule.span_mono ?_ h_mem)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨⟨k, hk⟩, k.2.trans i.2.symm⟩, rfl⟩
  exact exists_mayFollow hν h_inf_places hty hγ_dvd (ty j) (h_four ⟨j⟩) (hg j) hW _ h_inj h_type
    h_indep

/-- If the entries `f j` are indexed by a finite linear order and each may follow the earlier ones
(`MayFollow`), then their places lie above distinct primes of the real subfield. -/
lemma New.Selmer.TriangleEntry.primeBelowPlus_injective_of_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ]
    [Field E] [CMFieldWithRoot5040 E] {ν t n : ℕ} {W : Set (FrobeniusDatum E)}
    {J : Type} [Fintype J] [LinearOrder J] {ty : J → Fin t}
    {g : J → Gal(Ω/E)} {f : J → TriangleEntry ℓ E ν} (hf : ∀ j : J,
      MayFollow (fun i : Set.Iio j ↦ ty i) (fun i : Set.Iio j ↦ f i) (ty j) (g j) n W (f j)) :
    Injective fun j : J ↦ primeBelowPlus (f j).frobeniusDatum.place :=
  .of_lt_imp_ne fun a b hab ↦ (hf b).primeBelowPlus_ne ⟨a, hab⟩

/-- The places of entries, with their tame generators and Frobenius elements, form a tame generator
family (`New.Selmer.IsTameGeneratorFamily`): they are not above `ℓ`, the Frobenius elements fix
`μ_{ℓ^ν}`, and the tame generators are the chosen ones at places of `Ω` above them. -/
lemma New.Selmer.TriangleEntry.isTameGeneratorFamily {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {J : Type} (f : J → TriangleEntry ℓ E ν) :
    IsTameGeneratorFamily ν (fun j : J ↦ (f j).frobeniusDatum.place)
      (fun j : J ↦ (f j).frobeniusDatum.isPlaceOver.tameGenerator)
      fun j : J ↦ (f j).frobeniusDatum.frob := fun j ↦
  ⟨(f j).isNuSplitPlace.1, (f j).isNuSplitPlace.2, _, (f j).frobeniusDatum.isPlaceOver, rfl⟩

/-- Let the entries `f j`, of exponents `ty j`, be indexed by a finite linear order `J`, and suppose
that each may follow the earlier ones with test element `g j`, loss `n` and Frobenius data in `W`.
Let `z` be an even class of exponent `ty j`: a cocycle on `Gal(Ω/E)` in `(O/ℓ^ν)(-ty j)`, written as
a function with values in `Unit → O/ℓ^ν`, invariant under complex conjugation and trivial on the
elements of trivial cyclotomic character in the decomposition groups above `ℓ`, here allowed to
ramify at `ℓ`, at the places of the entries and at their conjugates. Let it vanish at the tame
generators of the places before `j` and at the Frobenius elements of those among them of exponent
`ty j`. Then `n` kills the value of `z` at the tame generator of the `j`-th place. -/
lemma New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow {ℓ : ℕ} {E : Type}
    [ThePrime ℓ] [Field E] [CMFieldWithRoot5040 E] {ν t n : ℕ} {W : Set (FrobeniusDatum E)}
    {J : Type} [Fintype J] [LinearOrder J] {ty : J → Fin t} {g : J → Gal(Ω/E)}
    {f : J → TriangleEntry ℓ E ν} (hf : ∀ j : J,
      MayFollow (fun i : Set.Iio j ↦ ty i) (fun i : Set.Iio j ↦ f i) (ty j) (g j) n W (f j))
    {O : CoeffRing ℓ} {j : J} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun i : J ↦ (f i).frobeniusDatum.place) ν (ty j))
    (hz_tame : ∀ i : J, i < j → z (f i).frobeniusDatum.isPlaceOver.tameGenerator = 0)
    (hz_frob : ∀ i : J, i < j → ty i = ty j → z (f i).frobeniusDatum.frob = 0) :
    n • z (f j).frobeniusDatum.isPlaceOver.tameGenerator = 0 := by
  -- As `z` kills the earlier tame generators, it is unramified at the earlier places, so the
  -- reciprocity law of the `j`-th Kummer map applies at the places from `j` on.
  have h_range : (Set.range fun i : J ↦ (f i).frobeniusDatum.place) =
      (Set.range fun i : Set.Ici j ↦ (f i).frobeniusDatum.place) ∪ .range fun i : Set.Iio j ↦
        (f i).frobeniusDatum.place := by
    simp [← Set.image_eq_range fun i : J ↦ (f i).frobeniusDatum.place, ← Set.image_union,
      Set.union_comm (.Ici j)]
  have h_subset : placesDividing E ℓ ∪ Set.conjClosure
    (.range fun i : J ↦ (f i).frobeniusDatum.place) ⊆
      placesDividing E ℓ ∪ Set.conjClosure (.range fun i : Set.Ici j ↦ (f i).frobeniusDatum.place) ∪
        Set.conjClosure (.range fun i : Set.Iio j ↦ (f i).frobeniusDatum.place) := by
    simp only [h_range, Set.conjClosure, Set.preimage_union, Set.subset_def, Set.mem_union]
    tauto
  obtain ⟨hz_mem, hz_even⟩ := hz
  have h_tame : ∀ i : Set.Iio j × Bool,
      z (withConjInv (fun i : Set.Iio j ↦ (f i).frobeniusDatum.isPlaceOver.tameGenerator.val) i) =
        0 := by
    simp +contextual [idOrConjInv, cocycle_apply_inv (mem_selmerModule_iff.1 hz_mem).1,
      hz_even.1, hz_tame, -smul_eq_zero]
  have hz_later : z ∈ evenClasses O (.range fun i : Set.Ici j ↦ (f i).frobeniusDatum.place) ν
    (ty j) :=
    ⟨(isTameGeneratorFamily fun i : Set.Iio j ↦ f i).mem_selmerModule_of_tame_eq_zero hz_mem h_tame
      h_subset
      fun _ _ ↦ tateTwist_eq_one_of_cyclotomicChar_eq_one, hz_even⟩
  have h_allowed : ∀ i : Set.Ici j, primeBelowPlus (f i).frobeniusDatum.place ∉
    (f j).avoidedPrimes := fun ⟨i, hji⟩ ↦ by
    obtain rfl | hlt := eq_or_lt_of_le (α := J) hji
    · exact (hf j).notMem
    · exact (hf i).notMem_earlier ⟨j, hlt⟩
  -- The `j`-th map vanishes at the later Frobenius elements.
  have h_zero (i : Set.Ici j) (hi : i ≠ ⊥) : (f j).kummerCandidate (f i).frobeniusDatum.frob = 0 :=
    (hf i).apply_eq_zero ⟨j, hi.bot_lt⟩
  have h_inj : Injective fun i : Set.Ici j ↦ primeBelowPlus (f i).frobeniusDatum.place :=
    (primeBelowPlus_injective_of_mayFollow hf).injOn.injective
  have h_frob : ∀ i : {i : Set.Iio j | ty i = ty j}, z (f i).frobeniusDatum.frob = 0 :=
    fun ⟨⟨i, hi⟩, hty⟩ ↦ hz_frob i hi hty
  -- So the reciprocity law of the `j`-th map applies, with `j` as the least of the later indices.
  exact (hf j).isKummerMap.nsmul_apply_tameGenerator_eq_zero (hf j).familyPrimes_subset
    (w := fun i : Set.Ici j ↦ (f i).frobeniusDatum) (fun i ↦ (f i).isNuSplitPlace) h_inj h_allowed
      (j := ⊥)
    h_zero hz_later h_frob (hf j).two_mul_dvd

/-- If the datum `x` is `ν`-split (`IsNuSplitPlace`: its prime is not above `ℓ` and its Frobenius
element fixes `μ_{ℓ^ν}`), then `ℓ ^ ν` divides `x.place.q - 1`, i.e. the norm `q` of its place is
`1` modulo `ℓ ^ ν`. -/
lemma New.Selmer.IsNuSplitPlace.prime_pow_dvd_q_sub_one {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {x : FrobeniusDatum E} (hx : IsNuSplitPlace (ℓ := ℓ) ν x) :
    ℓ ^ ν ∣ x.place.q - 1 :=
  have h_modEq : x.place.q ≡ 1 [MOD ℓ ^ ν] := (x.isFrob_inv.mem_ker_cyclotomicCharMod_iff
    (by simp [x.isPlaceOver.valuation_natCast_eq_one_iff, hx.1])).1 (inv_mem hx.2)
  h_modEq.symm.dvd'

/-- Places of prime norm above distinct primes of the real subfield are distinct from each other and
from all their conjugates. -/
lemma New.Selmer.isConjApart_of_injective_primeBelowPlus {E : Type} [Field E]
    [CMFieldWithRoot5040 E] {J : Type} {x : J → FrobeniusDatum E}
    (hx : Injective fun j : J ↦ primeBelowPlus (x j).place) :
    IsConjApart fun j : J ↦ (x j).place := by
  refine ⟨.of_comp (f := primeBelowPlus) hx, fun i j hij ↦ ?_⟩
  obtain rfl : i = j := hx (by simp only [← hij, primeBelowPlus_star])
  -- A place of prime norm is not its own conjugate.
  exact isSplit_of_q_prime (x i).prime_q hij

/-- Let `ℓ` be a prime, `cyc` the `ℓ`-adic cyclotomic character, and `E` a CM field with a primitive
`5040`-th root of unity and at least four infinite places, inside the algebraic closure `Ω` of `ℚ`,
that lies in the cyclotomic field of level `N > 0`. Let `N + t < y`, let `γ` generate `Gal(Ω/E)`
topologically modulo the kernel of `cyc`, let `cyc γ ^ a - 1` divide `ℓ ^ h` for `0 < a < t`, let
`ℓ ≤ y ^ 2` or `h = 0`, and suppose that for all `ν` and `g` there is a `δ` of trivial `cyc` such
that `W` contains most Frobenii near `δ ^ ℓ ^ ν * g`. Then there is a finite linear order `J` with a
monotone map `ty` (the exponent) to the `e` with `0 < e < t` such that for each `ν > 0` some
Taylor–Wiles places `Q` of level `ℓ ^ ν` indexed by `J` have their Frobenius data in `W` and satisfy
`IsPrimeTriangle` for `γ⁻¹` with bounds `b = y * h` and `c = y ^ 22 * h`. This says, with `τ j` the
chosen generator of tame inertia and `φ j` the Frobenius element at the `j`-th place:
* the `φ j` fix `μ_{ℓ^ν}` and the places are not above `ℓ`;
* there is a finite set `s` of test points of trivial `cyc` with `(#J + #s + 1) * b ≤ c`, such that
  a cocycle unramified off `ℓ` that vanishes at `γ⁻¹` and on `s` is zero, and for each exponent `e`
  and each point of `s` some `φ j` of exponent `e` is where the even classes unramified off `ℓ` take
  twice their value at that point;
* if an even class of exponent `ty j`, allowed to ramify at the places and their conjugates,
  vanishes at the earlier `τ i` and at the earlier `φ i` of the same exponent, then `ℓ ^ b` kills
  its value at `τ j`;
* `∏_{k ≠ e} (cyc γ ^ e - cyc γ ^ k)` and, for `e > 0`, `4 (cyc γ ^ e - 1) ^ 2` divide `ℓ ^ b`. -/
lemma New.Selmer.exists_isPrimeTriangle {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] (t : ℕ) {N y h : ℕ} {γ : Gal(Ω/E)} [NeZero N]
    (hE : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (hN : N + t < y)
    (hγ_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer γ)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h)
    (hy : ℓ ≤ y ^ 2 ∨ h = 0) (h_inf_places : 4 ≤ Core.numInfPlaces E) {W : Set (FrobeniusDatum E)}
    (hW : ∀ (ν : ℕ) (g : Gal(Ω/E)), ∃ δ : Gal(Ω/E),
      cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g)) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (ty : J →o {e : Fin t // 0 < e.val}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces E J (ℓ ^ ν),
        IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
          (fun j : J ↦ (Q.frobData j).frob) γ⁻¹ t ty (y * h) (y ^ 22 * h) ∧
        ∀ j : J, Q.frobData j ∈ W := by
  -- `J` has one place for each exponent `0 < e < t` and each test point `i ∈ testPoints`. In the
  -- order of `J` choose a Kummer map and then a place, with `i` as test element. The test points
  -- have trivial cyclotomic character, and with `γ⁻¹` they detect the cocycles unramified off `ℓ`.
  obtain ⟨testPoints, h_ker, h_card, h_detect⟩ :=
    exists_detecting_points_mem_ker hE ℓ hγ_gen.inv
  have hty : t + 2 ≤ y := by grind [NeZero.pos N]
  -- `4` divides `cyc γ ^ e - 1`, which divides `ℓ ^ h`; so `4 (cyc γ ^ e - 1) ^ 2` divides
  -- `ℓ ^ (3 h)`.
  have h_four (e : {e : Fin t // 0 < e.val}) :
      (4 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ (3 * h) := by
    have he : (cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1 ∣ ℓ ^ h := hγ_dvd _ ⟨e.2, e.1.isLt⟩
    have h_dvd : (2 ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ h :=
      (four_dvd_cyclotomicChar_sub_one (γ ^ e.1.val)).trans (by simpa using he)
    calc (4 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ])
        = 2 ^ 2 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 := by norm_num
      _ ∣ ℓ ^ h * (ℓ ^ h) ^ 2 := mul_dvd_mul h_dvd (pow_dvd_pow_of_dvd he 2)
      _ = ℓ ^ (3 * h) := by ring
  -- Well-order the test points, and order `J` lexicographically, first by the exponent.
  obtain ⟨points_order, points_wf⟩ := exists_wellFoundedLT testPoints
  let J : Type := {e : Fin t // 0 < e.val} ×ₗ testPoints
  let ty : J →o {e : Fin t // 0 < e.val} := ⟨fun j ↦ (ofLex j).1, Prod.Lex.monotone_fst⟩
  refine ⟨J, inferInstance, inferInstance, ty, fun ν hν ↦ ?_⟩
  let ty' : J → Fin t := fun j ↦ ty j
  let g' : J → Gal(Ω/E) := fun j ↦ (ofLex j).2
  obtain ⟨f, hf⟩ := TriangleEntry.exists_forall_mayFollow hν h_inf_places hty hγ_dvd (hW ν) ty'
    (g := g') (fun j ↦ h_ker _ (coe_mem _)) fun ⟨j⟩ ↦ dvd_of_mul_right_dvd (h_four (ty j))
  have h_apart : IsConjApart fun j : J ↦ (f j).frobeniusDatum.place :=
    isConjApart_of_injective_primeBelowPlus (TriangleEntry.primeBelowPlus_injective_of_mayFollow hf)
  refine ⟨⟨fun j ↦ (f j).frobeniusDatum, h_apart, fun j ↦
    (f j).isNuSplitPlace.prime_pow_dvd_q_sub_one⟩,
    { isTameGeneratorFamily := TriangleEntry.isTameGeneratorFamily f
      exists_test_points := ⟨testPoints, h_ker, ?_, fun O e ↦ h_detect, fun e i hi ↦ ?_⟩
      prod_dvd := fun e ↦ ?_
      pow_smul_eq_zero := fun O j z hz h_earlier ↦
        TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow hf hz (fun i hi ↦ (h_earlier i hi).1)
          fun i hi h_eq ↦ (h_earlier i hi).2 (Subtype.ext h_eq)
      four_mul_sq_dvd := fun O e ↦ ?_ }, fun j ↦ (hf j).mem⟩
  · -- There are at most `(t + 2) * y ^ 20 ≤ y ^ 21` places and points, each of cost `y * h`.
    obtain hℓy | rfl := hy
    · have h_one : testPoints.card + 1 ≤ 2 * y ^ 20 := by
        grind [h_card y (by omega) hℓy, Nat.one_le_pow 20 y (by omega)]
      grw [h_one, card_lex, card_prod, card_subtype_le, card_coe, h_card y (by omega) hℓy,
        Fintype.card_fin, ← add_mul, hty]
      exact le_of_eq (by ring)
    · simp
  · -- At the place of index `(e, i)` the even classes take twice their value at `i`.
    exact ⟨toLex (e, ⟨i, hi⟩), rfl, (hf (toLex (e, ⟨i, hi⟩))).even_apply⟩
  · simpa using mul_prod_pow_sub_pow_dvd hty hγ_dvd e (one_dvd _)
  · have h_int : (4 * ((cyclotomicChar Ω ℓ γ ^ (e : ℕ)).val - 1) ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ (y * h) :=
      dvd_of_mul_right_dvd (mul_prod_pow_sub_pow_dvd hty hγ_dvd e.1 (h_four e))
    simpa [cyclotomicInv, map_ofNat] using map_dvd (algebraMap _ O) h_int

end GrhPort6

-- Lib.Adelic.QuotientMeasure.UnfoldingInStages
section GrhPort7

/-!
# Pushing forward quotient measures, unfolding in stages and vanishing criteria

This file studies integrals over a quotient `Γ \ G` by a discrete subgroup `Γ`, with `μ` a Haar
measure. For a `Γ`-invariant `F`, `(Γ.quotMeasure μ)[F]` is the integral of `F` over `Γ \ G`. Such
integrals are compared with integrals over a quotient `Λ \ H` of a second group mapping to `G`, and
are written as iterated integrals with inner integral over `Λ \ H`. From this follow two criteria
for the integral of a continuous left `Γ`-invariant function to vanish.

## Main definitions and results

* `New.exists_integral_comp_quotMeasure_eq_smul`: for a continuous surjection `H → G` of unimodular
  groups taking `Λ` into `Γ`, the integral over `Λ \ H` of a pulled-back invariant function is a
  fixed multiple of its integral over `Γ \ G`. Unimodular means the Haar measures are also right
  invariant.
* `New.integral_quotMeasure_stages`: the integral over `Γ \ G` is an iterated integral whose inner
  integral is over `Λ \ H`.
* `New.integral_quotMeasure_eq_integral_cosetMeasure`: the case of a closed subgroup, with the outer
  integral over `i(H) \ G` (`New.cosetMeasure`).
* `New.Exchange.exists_integral_stages_eq_mul`: for a subgroup `L × H`, if the inner integrals
  through every `g` are `ρ g * c`, with `re ρ` nonnegative and nonzero near some point, then the
  integral over `Γ \ G` is `R * c` for a fixed `R ≠ 0`, with `Γ` the image of `Λ ≤ H`.
* `New.integral_quotMeasure_eq_zero_of_mean`: the integral vanishes if an average of translates of
  `F` by elements of a closed subgroup `H ≥ Γ` is `a • F` and these elements scale the Haar measure
  of `H` by `d ≠ a`.
* `New.integral_quotMeasure_eq_zero_of_twist`: the integral vanishes if `F (u * y) = c • F y` with
  `‖c‖ = 1` and `c ≠ 1`.

## Relation to the literature

Known; see `Lib.Adelic.QuotientMeasure.Basic` for sources.
-/

/-! ## Pushing forward quotient measures and unfolding in stages -/

section UnfoldingInStages

open MeasureTheory Measure Topology MulAction Function ProbabilityTheory

variable {G H V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Γ : Subgroup G} [DiscreteTopology Γ]
  (Λ : Subgroup H) [DiscreteTopology Λ]
  (μ : Measure G) [IsHaarMeasure μ]
  (ν : Measure H) [IsHaarMeasure ν]

/-- Let `π : H → G` be a continuous surjective homomorphism with `π Λ ≤ Γ` (both discrete), and let
`μ` and `ν` be Haar measures on `G` and `H` that are also right invariant. There is a real `c` such
that, for all measurable left `Γ`-invariant `F`, the integral of `F ∘ π` over `Λ \ H` is `c` times
the integral of `F` over `Γ \ G`. -/
lemma New.exists_integral_comp_quotMeasure_eq_smul [T2Space H]
    [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    {π : H →* G} (hπ : Continuous π) (hπ_surj : Surjective π) (hΛ : Λ ≤ Γ.comap π) :
    ∃ c : ℝ, ∀ F : G → V, Measurable F → Γ.FixesLeft F →
      ∫ r : H, F (π r) ∂Λ.quotMeasure ν = c • ∫ g : G, F g ∂Γ.quotMeasure μ := by
  -- The image `κ` of `Λ.quotMeasure ν ⊗ count` under `(r, γ) ↦ γ * π r` is right invariant,
  -- hence equals `d • μ`. So for invariant `F`, `F ∘ π` on `Λ \ H` is distributed as `F` for `d`
  -- times the measure of `Γ \ G`, and `c = d.toReal`.
  let κ : Measure G := ((Λ.quotMeasure ν).prod count).map fun p : H × Γ ↦ (p.2 : G) * π p.1
  have hκ : κ.IsMulRightInvariant := by
    refine ⟨hπ_surj.forall.2 fun a ↦ ext_of_lintegral _ fun f hf ↦ ?_⟩
    -- The sum of `f` over the orbit `Γ * π r` is a `Λ`-invariant function of `r`, as `π Λ ≤ Γ`.
    let S (r : H) : ENNReal := ∫⁻ γ : Γ, f (γ * π r) ∂count
    have hS (δ : Λ) (r : H) : S (δ • r) = S r := by
      simpa [S, Subgroup.smul_def, mul_assoc] using
        lintegral_mul_right_eq_self (μ := count) (fun γ : Γ ↦ f (γ * π r)) ⟨π δ, hΛ δ.2⟩
    -- So its integral over `Λ \ H` is unchanged by the right translation `r ↦ r * a`.
    have h_transl : ∫⁻ r, S (r * a) ∂Λ.quotMeasure ν = ∫⁻ r, S r ∂Λ.quotMeasure ν :=
      (identDistrib_orbitMeasure_mul_right a hS).lintegral_eq
    simpa (disch := fun_prop) [κ, lintegral_map, lintegral_prod, S, mul_assoc] using h_transl
  obtain ⟨d, hd⟩ : ∃ d : ENNReal, κ = d • μ := exists_eq_smul_haar μ hκ
  refine ⟨d.toReal, fun F hF hF_inv ↦ ?_⟩
  -- `κ = d • μ` says that the measure of `Λ \ H` unfolds to `d • μ` along `π`.
  have h_dist : IdentDistrib F (F ∘ π) (Γ.quotMeasure (d • μ)) (Λ.quotMeasure ν) :=
    identDistrib_orbitMeasure_of_unfold (.id _) ⟨by fun_prop, hd⟩ hF (by fun_prop)
      fun γ ↦ hF_inv γ γ.2
  simpa [withDensity_smul_measure] using h_dist.integral_eq.symm

/-- Unfolding in stages. Let `i : H → G` be an injective homomorphism with `i Λ = Γ` (both
discrete), `ν` a Haar measure on `H`, and let `(z, h) ↦ i h * T z` carry `m ⊗ ν` to `μ`. Let `F`
be measurable, left `Γ`-invariant and integrable on `Γ \ G`. Then (a) the integral of
`a ↦ F (i a * T z)` over `Λ \ H` is `m`-integrable in `z` and (b) its integral against `m` is the
integral of `F` over `Γ \ G`. -/
lemma New.integral_quotMeasure_stages [T2Space H] {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    {μ : Measure G} [SFinite m] (T : Z → G) {i : H →* G} (hi : Injective i)
    (hT : MeasurePreserving (fun p : Z × H ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ : Λ.map i = Γ)
    {F : G → V} (hF : Measurable F) (hF_inv : Γ.FixesLeft F)
    (hF_int : Integrable F (Γ.quotMeasure μ)) :
    Integrable (fun z : Z ↦ ∫ a : H, F (i a * T z) ∂Λ.quotMeasure ν) m ∧
    ∫ g : G, F g ∂Γ.quotMeasure μ = ∫ z : Z, ∫ a : H, F (i a * T z) ∂Λ.quotMeasure ν ∂m := by
  -- The map `((z, a), l) ↦ i l * (i a * T z)` unfolds `m ⊗ Λ.quotMeasure ν` to `μ`, so `F` on
  -- `Γ \ G` is distributed as `(z, a) ↦ F (i a * T z)`; Fubini's theorem finishes.
  let e : Λ ≃* Γ := (Λ.equivMapOfInjective _ hi).trans (.subgroupCongr hΓ)
  have h_unfold : MeasurePreserving (fun p : (Z × H) × Λ ↦ e p.2 • (i p.1.2 * T p.1.1))
      ((m.prod (Λ.quotMeasure ν)).prod count) μ := by
    -- Unfold `Λ \ H` to `H` in the second factor by `(a, l) ↦ l • a`, then apply `hT`.
    simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Subgroup.smul_def, e, mul_assoc] using
      hT.comp (((MeasurePreserving.id m).prod measurePreserving_orbitMeasure).comp
        (measurePreserving_prodAssoc m (Λ.quotMeasure ν) count))
  have h_dist :
      IdentDistrib F (fun p : Z × H ↦ F (i p.2 * T p.1)) (Γ.quotMeasure μ)
        (m.prod (Λ.quotMeasure ν)) :=
    identDistrib_orbitMeasure_of_unfold (measurePreserving_count e.toEquiv) h_unfold hF
      hT.measurable fun γ ↦ hF_inv γ γ.2
  have h_int := h_dist.integrable_snd hF_int
  exact ⟨h_int.integral_prod_left, h_dist.integral_eq.trans (integral_prod _ h_int)⟩

/-- The quotient measure on `i(H) \ G`, carried by `G`, of the Haar measures `μ` on `G` and `ν` on
`H`, for `H` acting on `G` by left translation through `i`; it is used for closed embeddings
`i : H → G`. -/
noncomputable def New.cosetMeasure (i : H →* G) : Measure G :=
  letI := compHom G i
  orbitMeasure ν μ

/-- Integration in stages. Let `i : H → G` be a closed embedding, `Λ` a discrete subgroup of the
unimodular group `H`, and `F` measurable, left `i(Λ)`-invariant and integrable on `i(Λ) \ G`. Then
(a) the integral of `a ↦ F (i a * g)` over `Λ \ H` is integrable in `g` on `i(H) \ G` and (b) its
integral there is the integral of `F` over `i(Λ) \ G`. -/
lemma New.integral_quotMeasure_eq_integral_cosetMeasure [T2Space H]
    [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {F : G → V} (hF : Measurable F) (hF_inv : (Λ.map i).FixesLeft F)
    (hF_int : Integrable F ((Λ.map i).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν) (cosetMeasure μ ν i) ∧
    ∫ g : G, F g ∂(Λ.map i).quotMeasure μ =
      ∫ g : G, ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν ∂cosetMeasure μ ν i := by
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  have : DiscreteTopology (Λ.map i) := (hi.isEmbedding.homeomorphImage Λ).discreteTopology
  have : SFinite (cosetMeasure μ ν i) := inferInstanceAs (SFinite (orbitMeasure ν μ))
  -- The quotient measure unfolds to `μ` along the action of `H` through `i`.
  have h_unfold : MeasurePreserving (fun p : G × H ↦ i p.2 * p.1)
      ((cosetMeasure μ ν i).prod ν) μ := measurePreserving_orbitMeasure
  exact integral_quotMeasure_stages Λ ν (T := fun g : G ↦ g) hi.injective h_unfold (hΓ := rfl) hF
    hF_inv hF_int

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ ≥ 0` a function on `G`,
invariant under left translation by `i(H)`, integrable and with integral zero for the quotient
measure `New.cosetMeasure` on `i(H) \ G`. Then `ρ` vanishes on a dense set. -/
lemma New.dense_eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℝ} (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : Dense {g : G | ρ g = 0} := by
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  exact dense_of_ae_orbitMeasure (fun a g hg ↦ (hρ_inv a g).trans hg)
    ((integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int).1 h_zero)

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ ≥ 0` a continuous function
on `G`, invariant under left translation by `i(H)` and integrable for the quotient measure
`New.cosetMeasure` on `i(H) \ G`. If its integral is zero, then `ρ = 0`. -/
lemma New.eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : ρ = 0 :=
  hρ_cont.ext_on (dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi hρ_nonneg hρ_inv hρ_int
    h_zero) continuous_zero fun _ hg ↦ hg

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ : G → ℂ` invariant under
left translation by `i(H)`, with nonnegative real part, integrable and with integral zero for the
quotient measure `New.cosetMeasure` on `i(H) \ G`. Then the real part of `ρ` vanishes on a dense
set. -/
lemma New.dense_re_eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℂ} (hρ_nonneg : ∀ g : G, 0 ≤ (ρ g).re)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : Dense {g : G | (ρ g).re = 0} :=
  dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi (ρ := fun g ↦ (ρ g).re) hρ_nonneg
    (fun a g ↦ by rw [hρ_inv]) hρ_int.re ((integral_re hρ_int).trans (congrArg Complex.re h_zero))

variable [T2Space H]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Let `i : L × H → G` be a continuous homomorphism, `κ` a right invariant measure on `L`, `ν` a
right invariant Haar measure on `H`, and `F` continuous, left invariant under the image of the
discrete `Λ ≤ H`. The integral of `F (i (l, a) * g)` over `a` in `Λ \ H` and then over `l` in `L`
is unchanged if `g` is replaced by `i k * g`. -/
lemma New.integral_integral_quotMeasure_translate {L : Type*} [Group L] [TopologicalSpace L]
    [MeasurableSpace L] [MeasurableMul L] (κ : Measure L) [κ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {i : L × H →* G} (hi : Continuous i) {F : G → ℂ} (hF : Continuous F)
    (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F) (k : L × H) (g : G) :
    ∫ l : L, ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν ∂κ =
      ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ := by
  -- Translate first in `Λ \ H`, then in `L`.
  have h_fibre (l : L) :
      ∫ a, F (i (l, a * k.2) * g) ∂Λ.quotMeasure ν = ∫ a, F (i (l, a) * g) ∂Λ.quotMeasure ν := by
    have h_left (γ : Λ) (a : H) : F (i (l, γ • a) * g) = F (i (l, a) * g) := by
      simpa [Subgroup.smul_def, ← mul_assoc, ← map_mul] using
        hF_inv (i (1, γ)) ⟨γ, γ.2, rfl⟩ (i (l, a) * g)
    exact (identDistrib_orbitMeasure_mul_right (F := fun a ↦ F (i (l, a) * g)) k.2 h_left
      (Continuous.measurable (by fun_prop))).integral_eq
  calc
    _ = ∫ l, ∫ a, F (i (l * k.1, a * k.2) * g) ∂Λ.quotMeasure ν ∂κ := by
      simp [Prod.mul_def, ← mul_assoc, ← map_mul]
    _ = ∫ l, ∫ a, F (i (l * k.1, a) * g) ∂Λ.quotMeasure ν ∂κ := by simp only [h_fibre]
    _ = ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ :=
      integral_mul_right_eq_self (fun l ↦ ∫ a, F (i (l, a) * g) ∂Λ.quotMeasure ν) k.1

/-- Let `i` embed `L × H` as a closed subgroup of `G`, with `L` and `H` unimodular, and let `Λ ≤ H`
be discrete with image `Γ`. For `F` continuous, left `Γ`-invariant and integrable on `Γ \ G`, the
integral of `F (i (l, a) * g)` over `a` in `Λ \ H` and then over `l` in `L` is integrable in `g` on
the quotient of `G` by `L × H`, and its integral there is the integral of `F` over `Γ \ G`. -/
lemma New.integral_quotMeasure_eq_integral_cosetMeasure_prod {L : Type*} [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] [PolishSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (κ : Measure L) [IsHaarMeasure κ] [κ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {i : L × H →* G} (hi : IsClosedEmbedding i) {F : G → ℂ}
    (hF : Continuous F) (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F)
    (hF_int : Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ)
      (cosetMeasure μ (κ.prod ν) i) ∧
    ∫ g : G, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ =
      ∫ g : G, ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ
        ∂cosetMeasure μ (κ.prod ν) i := by
  -- Unfold `Γ \ G` over `((L × H) \ G) × L` with fibre `Λ \ H`, then integrate over `L` first.
  let : MulAction (L × H) G := compHom G i
  have : SMulInvariantMeasure (L × H) G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul (L × H) G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff (κ.prod ν) G := hasCutoff_of_proper
  have hi_inr : IsEmbedding (i ∘ Prod.mk 1) := hi.isEmbedding.comp (isEmbedding_prodMkRight 1)
  have : DiscreteTopology (Λ.map (i.comp (.inr L H))) := (hi_inr.homeomorphImage Λ).discreteTopology
  let m : Measure G := cosetMeasure μ (κ.prod ν) i -- the measure on the quotient by `L × H`
  have : SFinite m := inferInstanceAs (SFinite (orbitMeasure (κ.prod ν) μ))
  have h_orbit : MeasurePreserving (fun p : G × (L × H) ↦ i p.2 * p.1) (m.prod (κ.prod ν)) μ :=
    measurePreserving_orbitMeasure
  have h_unfold : MeasurePreserving
      (fun p : (G × L) × H ↦ i (1, p.2) * (i (p.1.2, 1) * p.1.1)) ((m.prod κ).prod ν) μ := by
    simpa [Function.comp_def, MeasurableEquiv.prodAssoc, ← mul_assoc, ← map_mul] using
      h_orbit.comp (measurePreserving_prodAssoc m κ ν)
  obtain ⟨h_int, h_eq⟩ := integral_quotMeasure_stages Λ ν
    (T := fun p : G × L ↦ i (p.2, 1) * p.1) (i := i.comp (.inr L H)) hi_inr.injective h_unfold
    (hΓ := rfl) hF.measurable hF_inv hF_int
  rw [h_eq, integral_prod _ h_int]
  constructor
  · simpa [← mul_assoc, ← map_mul] using h_int.integral_prod_left
  · simp [m, ← mul_assoc, ← map_mul]

/-- Let `i` embed `L × H` as a closed subgroup of `G`, with `L` and `H` unimodular, let `Λ ≤ H` be
discrete, and write `Γ` for the image of `Λ` under `a ↦ i (1, a)`. Let `ρ : G → ℂ` have real part
that is nonnegative, and nonzero near some point `g₀`. There is `R ≠ 0`, independent of `F` and
`c`, with the following property. Suppose (a) `F` is continuous, left `Γ`-invariant and integrable
on `Γ \ G`. Suppose (b) each `g` has a `k` in `L × H` for which the integral of
`F (i (l, a) * (i k * g))` over `a` in `Λ \ H` and then over `l` in `L` is `ρ g * c`. Then the
integral of `F` over `Γ \ G` is `R * c`. -/
lemma New.Exchange.exists_integral_stages_eq_mul {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [PolishSpace L] [LocallyCompactSpace L] [MeasurableSpace L]
    [BorelSpace L] (κ : Measure L) [IsHaarMeasure κ] [κ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    (i : L × H →* G) (hi : IsClosedEmbedding i) {g₀ : G} (ρ : G → ℂ)
    (hρ_nonneg : ∀ g : G, 0 ≤ (ρ g).re) (hρ_ne : ∀ᶠ g : G in 𝓝 g₀, (ρ g).re ≠ 0) :
    ∃ R : ℂ, R ≠ 0 ∧ ∀ F : G → ℂ, Continuous F →
      (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F →
      Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ) →
      ∀ c : ℂ,
        (∀ g : G, ∃ k : L × H,
          ∫ l : L, ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν ∂κ = ρ g * c) →
        ∫ g : G, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ = R * c := by
  -- By unfolding in stages the integral of `F` is `ρ_integral * c`. If `c ≠ 0`, then `ρ_integral`
  -- is nonzero, as `ρ` is then invariant and integrable on the quotient.
  let ρ_integral : ℂ := ∫ g : G, ρ g ∂cosetMeasure μ (κ.prod ν) i
  obtain ⟨R, hR_ne, hR_eq⟩ : ∃ R : ℂ, R ≠ 0 ∧ (ρ_integral ≠ 0 → R = ρ_integral) :=
    ⟨if ρ_integral = 0 then 1 else ρ_integral, by grind⟩
  refine ⟨R, hR_ne, fun F hF hF_inv hF_int c h_inner ↦ ?_⟩
  -- The inner integral is unchanged by translation in `L × H`; this removes the element `k`.
  let innerIntegral (g : G) : ℂ := ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ
  have h_translate (k : L × H) (g : G) : innerIntegral (i k * g) = innerIntegral g :=
    integral_integral_quotMeasure_translate Λ ν κ hi.continuous hF hF_inv k g
  have h_inner_eq : innerIntegral = fun g : G ↦ ρ g * c :=
    funext fun g ↦ (h_inner g).elim fun k hk ↦ (h_translate k g).symm.trans hk
  obtain ⟨h_int, h_stages⟩ : Integrable innerIntegral (cosetMeasure μ (κ.prod ν) i) ∧
      _ = ∫ g : G, innerIntegral g ∂cosetMeasure μ (κ.prod ν) i :=
    integral_quotMeasure_eq_integral_cosetMeasure_prod Λ μ ν κ hi hF hF_inv hF_int
  rw [h_inner_eq, integral_mul_const] at h_stages
  obtain rfl | hc := eq_or_ne c 0
  · simpa using h_stages
  suffices h_ne : ρ_integral ≠ 0 by rwa [hR_eq h_ne]
  intro h_zero
  have hρ_int : Integrable ρ (cosetMeasure μ (κ.prod ν) i) := by
    simpa [h_inner_eq, hc] using h_int.div_const c
  have hρ_inv (k : L × H) (g : G) : ρ (i k * g) = ρ g :=
    mul_right_cancel₀ hc (by simpa only [h_inner_eq] using h_translate k g)
  exact mem_closure_iff_frequently.1 (dense_re_eq_zero_of_integral_cosetMeasure_eq_zero μ
    (κ.prod ν) hi hρ_nonneg hρ_inv hρ_int h_zero g₀) hρ_ne

end UnfoldingInStages

/-!
## Vanishing of quotient integrals by averaging or by a twist

The first criterion is proved by unfolding the integral along `H`
(`New.integral_quotMeasure_stages`). The second follows from the first, applied to a closed
subgroup built from the twist.
-/

section QuotientVanishing

open MeasureTheory Measure MulAction ProbabilityTheory Subgroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (μ : Measure G) [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ] {F : G → V}

/-- Let `Γ ≤ H ≤ G` with `Γ` discrete and `H` closed, and let `F` be continuous and left
`Γ`-invariant. Let `κ` be a probability measure and `translator x b` elements of `H`, measurable in
`b`, such that right translation by `translator x b` carries the Haar measure of `H` to `d` times
itself and the `κ`-average over `b` of `F (s * translator x b * x)` is `a • F (s * x)` for all `s`
in `H`. If `a ≠ d`, the integral of `F` over `Γ \ G` vanishes. -/
lemma New.integral_quotMeasure_eq_zero_of_mean (hF_inv : Γ.FixesLeft F) (hF : Continuous F)
    {H : Subgroup G} [IsClosed (H : Set G)] (hΓH : Γ ≤ H)
    {C : Type*} [MeasurableSpace C] (κ : Measure C) [IsProbabilityMeasure κ]
    (translator : G → C → H) (h_meas : ∀ x : G, Measurable (translator x)) (d : NNReal)
    (h_scale : ∀ (x : G) (b : C), (haar : Measure H).map (· * translator x b) = d • haar)
    {a : ℂ} (ha : a ≠ (d : ℂ))
    (h_mean : ∀ (s : H) (x : G), ∫ b : C, F (↑(s * translator x b) * x) ∂κ = a • F (s * x)) :
    (Γ.quotMeasure μ)[F] = 0 := by
  -- If the integral is nonzero, unfolding along `H` gives an `x` where the integral `I` of
  -- `s ↦ F (s * x)` over `Γ \ H` is nonzero. Integrating `F (s * translator x b * x)` over `s`
  -- and `b` in the two orders gives `a • I = d • I`.
  obtain ⟨β, hβ, hβ_one⟩ : HasCutoff (haar (G := H)).inv G := inferInstance
  contrapose ha with h_ne
  borelize V
  -- `Λ` is `Γ` as a subgroup of `H`, and `σ` the measure of `Γ \ H`
  let Λ : Subgroup H := Γ.subgroupOf H
  let σ : Measure H := Λ.quotMeasure haar
  -- `(x, s) ↦ s • x` carries `βμ ⊗ haar` to `μ`, as `β` has integral one on each orbit of `H`.
  have h_unfold :
      MeasurePreserving (fun p : G × H ↦ p.2 • p.1) ((μ.withDensity β).prod haar) μ := by
    simpa [hβ_one] using measurePreserving_smul_prod (ν := haar (G := H)) (μ := μ) hβ
  have h_integral_eq : (Γ.quotMeasure μ)[F] = ∫ x, ∫ s, F (s * x) ∂σ ∂μ.withDensity β :=
    (integral_quotMeasure_stages Λ haar (T := fun x : G ↦ x) H.subtype_injective h_unfold
      (map_subgroupOf_eq_of_le hΓH) hF.measurable hF_inv (.of_integral_ne_zero h_ne)).2
  obtain ⟨x, hx⟩ : ∃ x : G, ∫ s, F (s * x) ∂σ ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero (by rwa [← h_integral_eq])
  -- Right translation by `translator x b` multiplies the measure of `Γ \ H` by `d`.
  have h_identDistrib (b : C) : IdentDistrib (fun s : H ↦ F (s * translator x b * x))
      (fun s : H ↦ F (s * x)) σ (d • σ) := by
    simpa [σ, ← coe_nnreal_smul, withDensity_smul_measure] using
      identDistrib_orbitMeasure_comp (.id (count : Measure Λ)) (F := fun s : H ↦ F (s * x))
        ⟨measurable_mul_const (translator x b), h_scale x b⟩
        (fun γ s ↦ smul_mul_assoc γ s (translator x b))
        (fun γ s ↦ by simpa [smul_def, mul_assoc] using hF_inv γ γ.2 (s * x))
  have h_prod : Integrable (Function.uncurry fun (s : H) b ↦ F (s * translator x b * x))
      (σ.prod κ) := by
    have h_slice (b : C) : Integrable (fun s : H ↦ F (s * translator x b * x)) σ :=
      (h_identDistrib b).integrable_iff.2 (Integrable.of_integral_ne_zero hx).smul_measure_nnreal
    rw [integrable_prod_iff' (by fun_prop)]
    simp [h_slice, fun b ↦ (h_identDistrib b).norm.integral_eq]
  apply smul_left_injective ℂ hx
  calc a • ∫ s, F (s * x) ∂σ
      = ∫ s, ∫ b, F (s * translator x b * x) ∂κ ∂σ := by simp [← h_mean, ← integral_smul a]
    _ = ∫ b, ∫ s, F (s * translator x b * x) ∂σ ∂κ := integral_integral_swap h_prod
    _ = (d : ℂ) • ∫ s, F (s * x) ∂σ := by simp [(h_identDistrib _).integral_eq, NNReal.smul_def]

/-- Let `F` be continuous and left invariant under the discrete subgroup `Γ`. If left translation
by some `u` multiplies `F` by a constant `c ≠ 1` of modulus one, the integral of `F` over
`Γ \ G` vanishes. -/
lemma New.integral_quotMeasure_eq_zero_of_twist (hF_inv : Γ.FixesLeft F) (hF : Continuous F)
    {u : G} {c : ℂ} (hc : ‖c‖ = 1) (hc_ne : c ≠ 1) (hu : ∀ y : G, F (u * y) = c • F y) :
    (Γ.quotMeasure μ)[F] = 0 := by
  -- Apply `integral_quotMeasure_eq_zero_of_mean` to the Dirac mass at `u` and the closed group `S`
  -- of left translations that preserve `twistDefect`; it contains `Γ` and `u`.
  let twistDefect (s y : G) : ℝ := dist (F (s * u * y)) (c • F (s * y))
  let S : Subgroup G :=
    { carrier := {s : G | ∀ t y : G, twistDefect (s * t) y = twistDefect t y}
      one_mem' := by simp
      mul_mem' := fun {r s} hr hs t y ↦ by rw [mul_assoc, hr, hs]
      inv_mem' := fun {s} hs t y ↦ by simpa using (hs (s⁻¹ * t) y).symm }
  have : IsClosed (S : Set G) := by
    change IsClosed {s : G | ∀ t y : G, twistDefect (s * t) y = twistDefect t y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) continuous_const
  -- `Γ ≤ S` because `F` is left invariant under `Γ`, and `u ∈ S` because `‖c‖ = 1`.
  have hΓS : Γ ≤ S := fun γ hγ t y ↦ by simp [twistDefect, mul_assoc, hF_inv γ hγ]
  have huS : u ∈ S := fun t y ↦ by simp [twistDefect, mul_assoc, hu, dist_smul₀, hc]
  -- For `s ∈ S`, the defect at `s` is the defect at `1`, which is zero.
  have h_twist (s : S) (x : G) : F (s * u * x) = c • F (s * x) := by
    simpa [twistDefect, hu] using s.property 1 x
  -- `d` is the factor by which right translation by `u` scales the Haar measure of `S`.
  obtain ⟨d, hd⟩ : ∃ d : NNReal, (haar : Measure S).map (· * ⟨u, huS⟩) = d • haar :=
    ⟨_, isMulLeftInvariant_eq_smul _ haar⟩
  -- If `c` were `d`, a non-negative real, then `c = ‖c‖ = 1`.
  have hcd : c ≠ d := fun h ↦ hc_ne (by simp [← hc, h])
  exact integral_quotMeasure_eq_zero_of_mean μ hF_inv hF hΓS (dirac u)
    (fun _ _ ↦ ⟨u, huS⟩) (fun _ ↦ measurable_const) d (fun _ _ ↦ hd) hcd
    fun s x ↦ by simpa using h_twist s x

end QuotientVanishing

end GrhPort7
