module

public import GrhPort.G246_9
public import GrhPort.G288_8
public import GrhPort.G313_7
public import GrhPort.G324_8
public import GrhPort.G332_7
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import GrhPort.G222_8
public import GrhPort.G213_6
public import Lib.Adelic.Reduction.FirstMinimumShortBases
public import Lib.Weil.DualPair.Defs
public import Lib.Adelic.AutomorphicForms.RealConvolution
public import Lib.DiscreteSeries.CuspKernel
public import Lib.Weil.DualPair.WeilAction

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.GaloisRep.Main.SeedRepresentation
section GrhPort0

/-!
# Seed representations: odd rank, a cuspidal type and free jumps

The Galois representation of a form `f` of odd rank on the definite unitary group, under two extra
local hypotheses: a cuspidal type at a split place and free jumps.

* `New.GaloisRep.exists_rep_of_cuspidal_type`: under these hypotheses, there is a continuous
  representation with the characteristic polynomials of Frobenius given by the Hecke polynomials of
  `f`, spherical at a further split place outside the ramification.

The proof transfers `f` to a form on the definite frames on which the centre acts by a character
(`New.GaloisRep.exists_central_eigenform`), realizes its Hecke eigenvalues in the cohomology of a
PEL model for each complex embedding of `E`, and joins the representations so obtained into one of
rank `a` (`New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding`).

Notions from other files:
* `New.jumps κ N σ`: the multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + N − j},
  1 ≤ j ≤ N, with λ the highest weight of κ at the place v of σ: λ_j = `κ.2 v` + Σ_{j ≤ h < N}
  `κ.1 v h`.
* `New.Variety.definiteForms 𝔑 ξ`: the functions `φ` on `GL n (𝔸f E)` with `φ (y x) = ξ y (φ x)` for
  rational `y`, zero off the definite frames, and right invariant under the level `levelGU n 𝔑`.
* `New.Variety.IsSafe 𝔑 w`: the place of `QuadField d` below `w` satisfies `IsSplitPrimeToDisc`, and
  `𝔑` lies neither in `w` nor in any place above the conjugate of that place.
* `New.GaloisRep.IsSphericalAbove r R J w P`: at every place above `w`, `r` is unramified or
  crystalline, its jumps are related to the multisets `J` by `R` (`OccursIn`: each member of `J` is
  among its jumps; `Eq`: they are exactly its jumps), and `P` kills its geometric Frobenius
  elements.
* `New.HasNoSmallRelations e`: two families of natural numbers with the same sum, at most
  `(n + 1) ^ 2`, and the same sum weighted by the `e i`, are equal.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

open NumberField Matrix New Variety Period IsLocalization RingHom Subgroup Gf

/-- `conjAtSplit w g` is the inverse transpose of the unitary element `ofSplitPlace w g`. -/
private lemma New.GaloisRep.invTransposeGL_ofSplitPlace_eq_conjAtSplit {E : Type} [Field E]
    [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {w : SplitFinPlace E}
    (g : GL n (LocField (w : FinPlace E))) :
    invTransposeGL (ofSplitPlace w.prop g).val = conjAtSplit w g :=
  rfl

/-- Moving a coset representative at a split place. Let the cosets modulo the level `levelGU n 𝔑`
of `toFinGL y₀ * invTransposeGL u₀` and of `x` agree, and let `𝔑 ∉ star w` for the split place `w`.
Then for some `c` at `w` and all `y : GL n E` and `g` at `w`, the cosets of
`toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w (c * g))` and of
`toFinGL y * (x * conjAtSplit w g)` agree. -/
private lemma New.GaloisRep.exists_forall_mk_eq_mk_mul_conjAtSplit {E : Type} [Field E] [CMBase E]
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {𝔑 : 𝓞 E} {y₀ : GL n E} {u₀ : Gf E n}
    {x : GL n (𝔸f E)}
    (h_coset : (⟦toFinGL y₀ * invTransposeGL u₀.val⟧ : GL n (𝔸f E) ⧸ levelGU n 𝔑) = ⟦x⟧)
    {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal) :
    ∃ c : GL n (LocField (w : FinPlace E)),
      ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
        (⟦toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w.prop (c * g)).val⟧ :
            GL n (𝔸f E) ⧸ levelGU n 𝔑) =
          ⟦toFinGL y * (x * conjAtSplit w g)⟧ := by
  set κ : GL n (𝔸f E) := (toFinGL y₀ * invTransposeGL u₀.val)⁻¹ * x
  have h_mem : κ ∈ levelGU n 𝔑 := QuotientGroup.eq.mp h_coset
  -- This level element is its component `conjAtSplit w c` at `w`, `star w`, itself in the level,
  -- times an element that commutes with every `conjAtSplit w g`.
  obtain ⟨h_loc, h_comm⟩ := conjAtSplit_dualComponent hw h_mem
  set c : GL n (LocField (w : FinPlace E)) := dualComponent w κ
  refine ⟨c, fun y g ↦ QuotientGroup.eq.mpr ?_⟩
  have h_elt : (toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w.prop (c * g)).val)⁻¹ *
      (toFinGL y * (x * conjAtSplit w g)) = (conjAtSplit w c)⁻¹ * κ := by
    simpa [mul_assoc, κ, invTransposeGL_ofSplitPlace_eq_conjAtSplit] using
      (h_comm g).symm.inv_mul_cancel
  rw [h_elt]
  exact mul_mem (inv_mem h_loc) h_mem

/-- Extension of a function `f` on `Gf E n`, on which rational unitary matrices act through `ξ`
(`h_rat`) and which is invariant at level `𝔑` (`h_level`), to a function `φ` on `GL n (𝔸f E)`. `φ`
agrees with `f` on `Gf E n` embedded by `invTransposeGL`, is right invariant under `levelGU n 𝔑`,
and vanishes off the definite frames (`IsSignedFrame x 1`: frames of totally positive definite
rational forms). At each split place `w` with `𝔑 ∉ star w` and each `x`,
`φ (y * x * conjAtSplit w g)` is `ξ y` of one linear map `L` applied to the translate of `f` by
`ofSplitPlace w g`. -/
lemma New.GaloisRep.exists_frame_extension {E : Type} [Field E] [CMBase E] {n W : Type} [Fintype n]
    [DecidableEq n] [Nonempty n] [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)
    {f : Gf E n → W} {𝔑 : 𝓞 E}
    (h_rat : ∀ y ∈ U (1 : Matrix n n E), ∃ c : Gf E n,
      (∀ u : Gf E n, f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y)
    (h_level : ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ rightStabilizer f) :
    ∃ φ : GL n (𝔸f E) → W,
      (∀ g : Gf E n, φ (invTransposeGL g.val) = f g) ∧
      (∀ x : GL n (𝔸f E), ∀ k ∈ levelGU n 𝔑, φ (x * k) = φ x) ∧
      (∀ x : GL n (𝔸f E), ¬IsSignedFrame x 1 → φ x = 0) ∧
      ∀ w : SplitFinPlace E, 𝔑 ∉ (star w.val).asIdeal → ∀ x : GL n (𝔸f E),
        ∃ L : (Gf E n → W) →ₗ[ℂ] W, ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
        φ (toFinGL y * (x * conjAtSplit w g)) =
          ξ y (L (rightRegular ℂ (Gf E n) W (ofSplitPlace w.2 g) f)) := by
  have h_frame (u : Gf E n) : IsSignedFrameFor (invTransposeGL u.val) 1 1 :=
    isSignedFrameFor_one (entryConj u)
  let Q (p : GL n E × Gf E n) : GL n (𝔸f E) ⧸ levelGU n 𝔑 := ⟦toFinGL p.1 * invTransposeGL p.2.val⟧
  let φ (x : GL n (𝔸f E)) : W := Q.extend (fun p ↦ ξ p.1 (f p.2)) 0 ⟦x⟧
  -- Well defined: if `(z * y, u)` and `(z, t)` give the same coset, then `y` is unitary, since
  -- `u` and `t` both give definite frames for the form `1`.
  have h_factors : (fun p : GL n E × Gf E n ↦ ξ p.1 (f p.2)).FactorsThrough Q := by
    rintro ⟨z, t⟩ ⟨z', u⟩ h_eq
    obtain ⟨y, rfl⟩ : ∃ a : GL n E, z * a = z' := mul_left_surjective z z'
    have h_mem : (invTransposeGL t.val)⁻¹ * (toFinGL y * invTransposeGL u.val) ∈ levelGU n 𝔑 := by
      simpa [mul_assoc] using QuotientGroup.eq.mp h_eq
    have h_scalar :
        IsScalarFrame ((invTransposeGL t.val)⁻¹ * toFinGL y * invTransposeGL u.val)⁻¹ 1 := by
      simpa [mul_assoc] using levelGU.isScalarFrame_inv_one h_mem
    have hy : y ∈ U (1 : Matrix n n E) :=
      ((h_frame u).conjTranspose_mul_mul_eq_smul (h_frame t) h_scalar).trans (by simp)
    obtain ⟨c, hc_f, hc⟩ := h_rat y hy
    have h_stab : t⁻¹ * c * u ∈ rightStabilizer f :=
      h_level _ (by simpa [← hc, mul_assoc] using h_mem)
    have h_fix : f (t * (t⁻¹ * c * u)) = f t := h_stab t
    have h_ft : f t = ξ y (f u) := by simpa [← hc_f u, mul_assoc] using h_fix.symm
    simp [h_ft]
  have hφ {p : GL n E × Gf E n} {x : GL n (𝔸f E)} (h : Q p = ⟦x⟧) : φ x = ξ p.1 (f p.2) := by
    simp [φ, ← h, h_factors.extend_apply]
  have hφ_zero {x : GL n (𝔸f E)} (h : ¬∃ p : GL n E × Gf E n, Q p = ⟦x⟧) : φ x = 0 :=
    Q.extend_apply' (fun p : GL n E × Gf E n ↦ ξ p.1 (f p.2)) 0 ⟦x⟧ h
  have h_move {p : GL n E × Gf E n} {x : GL n (𝔸f E)} (h : Q p = ⟦x⟧) {w : SplitFinPlace E}
      (hw : 𝔑 ∉ (star w.val).asIdeal) :
      ∃ c : GL n (LocField (w : FinPlace E)),
        ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
          Q (y * p.1, p.2 * ofSplitPlace w.prop (c * g)) = ⟦toFinGL y * (x * conjAtSplit w g)⟧ :=
    exists_forall_mk_eq_mk_mul_conjAtSplit h hw
  refine ⟨φ, fun g ↦ ?_, fun x k hk ↦ ?_, fun x hx ↦ ?_, fun w hw x ↦ ?_⟩
  · simpa using hφ (p := (1, g)) (by simp [Q])
  · simp [φ, hk]
  · -- A coset of `toFinGL y * invTransposeGL u` consists of definite frames.
    refine hφ_zero fun ⟨⟨y, u⟩, hp⟩ ↦ hx ?_
    simpa [ratConj, mul_assoc] using
      IsSignedFrame.mul ⟨1, h_frame u⟩ y (QuotientGroup.eq.mp hp).left
  · -- The linear map at `x`: evaluate a translate at `p.2` and apply `ξ p.1`, or `0` off the
    -- cosets.
    by_cases hx : ∃ p : GL n E × Gf E n, Q p = ⟦x⟧
    · obtain ⟨p, hp⟩ := hx
      obtain ⟨c, hc⟩ := h_move hp hw
      refine ⟨ξ p.1 ∘ₗ LinearMap.proj p.2 ∘ₗ rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop c),
        fun y g ↦ ?_⟩
      simpa [mul_assoc] using hφ (hc y g)
    · refine ⟨0, fun y g ↦ ?_⟩
      have h_none : ¬∃ p : GL n E × Gf E n, Q p = ⟦toFinGL y * (x * conjAtSplit w g)⟧ := by
        -- Otherwise, moving back by `y⁻¹` and `g⁻¹` puts `x` on one of the cosets.
        rintro ⟨p, hp⟩
        obtain ⟨c, hc⟩ := h_move hp hw
        exact hx ⟨_, (hc y⁻¹ g⁻¹).trans (by simp [mul_assoc])⟩
      simp [hφ_zero h_none]

/-- Let `f ≠ 0` on `Gf E n` take values in a finite-dimensional `W`, let rational unitary matrices
act on `f` through `ξ`, let `f` be invariant at the neat level `𝔑`, and let some split place `w₀`
have `𝔑 ∉ star w₀`. Then some nonzero `ψ` in `definiteForms 𝔑 ξ` exists. This means `ψ` is left
`ξ`-equivariant under `GL n E`, zero off the definite frames, and right `levelGU n 𝔑`-invariant. It
has a central character `ω` (the finite ideles of `QuadField d` act through `centralScalar` by `ω`),
and at each split `w` with `𝔑 ∉ star w`, its translates are the images of those of `f` under one
linear map `L`. -/
lemma New.GaloisRep.exists_central_eigenform {E : Type} [Field E] [CMBase E] {d : ℕ}
    [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n] [Nonempty n] [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] (ξ : Representation ℂ (GL n E) W) {f : Gf E n → W} (hf : f ≠ 0)
    {𝔑 : 𝓞 E} (h_neat : IsNeat n 𝔑) (w₀ : SplitFinPlace E) (hw₀ : 𝔑 ∉ (star w₀.val).asIdeal)
    (h_rat : ∀ y ∈ U (1 : Matrix n n E), ∃ c : Gf E n,
      (∀ u : Gf E n, f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y)
    (h_level : ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ rightStabilizer f) :
    ∃ ψ ∈ Variety.definiteForms 𝔑 ξ,
      ψ ≠ 0 ∧
      (∃ ω : (𝔸f (QuadField d))ˣ →* ℂ, ∀ x : (𝔸f (QuadField d))ˣ,
        rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ) ∧
      ∀ w : SplitFinPlace E, 𝔑 ∉ (star w.val).asIdeal → ∃ L : (Gf E n → W) →ₗ[ℂ] GL n (𝔸f E) → W,
        ∀ g : GL n (LocField (w : FinPlace E)),
        rightRegular ℂ (GL n (𝔸f E)) W (conjAtSplit w g) ψ =
          L (rightRegular ℂ (Gf E n) W (ofSplitPlace w.2 g) f) := by
  obtain ⟨φ, hφ, hφ_level, hφ_zero, hφ_loc⟩ := exists_frame_extension ξ h_rat h_level
  choose L hL using hφ_loc
  let s : (𝔸f (QuadField d))ˣ →* GL n (𝔸f E) := centralScalar
  let ρ : (𝔸f (QuadField d))ˣ →* (GL n (𝔸f E) → W) →ₗ[ℂ] GL n (𝔸f E) → W :=
    (rightRegular ℂ (GL n (𝔸f E)) W).comp s
  have h_central (x : (𝔸f (QuadField d))ˣ) (g : GL n (𝔸f E)) : g * s x = s x * g :=
    commute_scalar_GL ..
  have hL_one (w : SplitFinPlace E) (hw : 𝔑 ∉ (star (w : FinPlace E)).asIdeal) (x : GL n (𝔸f E))
      (g : GL n (LocField (w : FinPlace E))) :
      φ (x * conjAtSplit w g) = L w hw x (rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop g) f) := by
    simpa using hL w hw x 1 g
  have hφ_rat (x : GL n (𝔸f E)) (y : GL n E) : φ (toFinGL y * x) = ξ y (φ x) := by
    have h_x : φ x = L w₀ hw₀ x f := by simpa using hL_one w₀ hw₀ x 1
    simpa [h_x] using hL w₀ hw₀ x y 1
  -- The central translates of `φ` span a nonzero subspace of the finite-dimensional space of forms.
  have h_le : cyclicSpan ρ φ ≤ Variety.definiteForms 𝔑 ξ := by
    -- Each central translate `ρ x φ` is equivariant, vanishes off the definite frames and is
    -- invariant under the level.
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ⟨⟨?_, ?_⟩, ?_⟩)
    · intro y z
      simp [ρ, hφ_rat, mul_assoc]
    · refine fun z hz ↦ hφ_zero _ fun h_frame ↦ hz ?_
      simpa [s, ratConj] using h_frame.mul 1 (inv_mem (centralScalar_mem_GU x).left)
    · simp +contextual [ρ, funext_iff, h_central, ← mul_assoc, hφ_level]
  have : Module.Finite ℂ (Variety.definiteForms 𝔑 ξ) := finite_definiteForms ξ h_neat
  have : Module.Finite ℂ (cyclicSpan ρ φ) := .of_fg (.of_le .of_finite h_le)
  have hφ_ne : φ ≠ 0 := fun h_zero ↦ hf (funext fun g ↦ by simp [← hφ g, h_zero])
  have h_ne : ¬cyclicSpan ρ φ ≤ ⊥ := fun h_bot ↦ hφ_ne (h_bot self_mem_cyclicSpan)
  obtain ⟨ω, ψ, hψ_mem, hψ_ne, hω⟩ := exists_eigencharacter ρ apply_mem_cyclicSpan h_ne
  refine ⟨ψ, h_le hψ_mem, hψ_ne, ⟨ω, hω⟩, fun w hw ↦ ?_⟩
  -- `ψ` is a combination of central translates of `φ`; the same combination of the `L w hw` works.
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hψ_mem
  refine ⟨c.sum fun x r ↦ r • LinearMap.pi fun y ↦ L w hw (s x * y), fun g ↦ ?_⟩
  simp [ρ, funext_iff, Finsupp.sum, ← mul_assoc, h_central, hL_one w hw]

/-- A place `w` of `E` whose residue field has prime order and which does not contain `d` lies above
a place of `QuadField d` with `IsSplitPrimeToDisc`: that place contains `betaK d - b` for an integer
`b`, and this element is coprime to its conjugate. -/
lemma New.GaloisRep.isSplitPrimeToDisc_below_of_prime_norm {E : Type} [Field E] [NumberField E]
    {d : ℕ}
    [HasQuadSubfield d E] {w : FinPlace E} (hq_prime : w.q.Prime) (hd_notMem : ↑d ∉ w.asIdeal) :
    IsSplitPrimeToDisc (w.below (QuadField d)) := by
  -- The residue field at `w` has prime order and the class of `d` is nonzero, so it generates the
  -- additive group: `betaK d ≡ c * d` modulo `w` for an integer `c`.
  obtain ⟨c, hc⟩ :
      Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 (QuadField d)) (𝓞 E) (QuadField.betaK d)) ∈
        AddSubgroup.zmultiples (Ideal.Quotient.mk w.asIdeal (d : 𝓞 E)) :=
    mem_zmultiples_of_prime_card (hp := ⟨hq_prime⟩)
      (by rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply])
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hd_notMem)
  have hx_mem :
      QuadField.betaK d - ((c * d : ℤ) : 𝓞 (QuadField d)) ∈ (w.below (QuadField d)).asIdeal :=
    Ideal.mem_comap.mpr (by simpa using Ideal.Quotient.eq.mp hc.symm)
  refine ⟨c * d, hx_mem, 1 - 2 * c * QuadField.sqrtNegDInt d,
    2 * c * QuadField.sqrtNegDInt d + 1, ?_⟩
  -- A Bézout relation, from `star (betaK d) = 1 - betaK d` and `(2 * betaK d - 1) ^ 2 = -d`.
  have h_sq : (2 * QuadField.betaK d - 1) ^ 2 = -(d : 𝓞 (QuadField d)) := QuadField.sqrtNegDInt_sq d
  simp only [star_sub, QuadField.star_betaK, QuadField.sqrtNegDInt, Int.cast_mul, Int.cast_natCast,
    star_mul', star_intCast, star_natCast]
  linear_combination (-2 * (c : 𝓞 (QuadField d))) * h_sq

/-- Rank and characteristic polynomials from a Hodge–Tate frame: if the image of `r` spans the
diagonal matrices, `P w`, monic of degree `a`, kills `r` along `mostFrobenii E`, and `r` is
good at the place of `ε` with the free jumps `e i` of `κ` among its jumps, then `r` has rank `a` and
characteristic polynomials `P w` along `mostFrobenii E`: near `1` the cocharacter of the frame lies
in the Zariski closure of the image of `r`, and `card_eq_and_charpoly_eq` applies. -/
private lemma New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations {ℓ : ℕ}
    {E : Type} {a b : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [NeZero a] (κ : Weight E) {P : FinPlace E → Polynomial (PadicAlgCl ℓ)} (r : GalRep ℓ E (Fin b))
    (hr : Continuous r)
    (h_diag : ∀ v : Fin b → PadicAlgCl ℓ,
      diagonal v ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(Ω/E) ↦ (r g).val))
    (h_kill : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).aeval (r y.frob).val = 0 ∧ (P y.place).IsMonicOfDegree a)
    {ε : Ω →+* PadicAlgCl ℓ} {e : Fin a → ℤ} (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    (h_good : IsGoodAt r ((intQpBar ℓ).comap ε))
    (h_jump : JumpsRelAt r ((intQpBar ℓ).comap ε) OccursIn (jumps κ a)) :
    Fintype.card (Fin b) = a ∧
      ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = P y.place := by
  -- A Hodge–Tate frame `T` at the place `A` of `ε`; its weights `k` include the `e i`.
  let A : ValuationSubring Ω := (intQpBar ℓ).comap ε
  obtain ⟨j, h_induces, hj_open, hj_range⟩ := exists_inducesPlace E Gal(Ω/E) (ι := ε) rfl
  -- The embedding `ε` and the open embedding `j` of the decomposition group, bundled.
  let chart : PadicPlaceEmbedding E A ℓ :=
    .mk (toOverGp := ⟨_, ⟨hj_open.isOpen_range⟩⟩) _ ⟨h_induces, hj_open, hj_range⟩
  obtain ⟨-, h_crys⟩ := h_good
  obtain ⟨T, k, hT, hk, -⟩ :=
    h_crys.isPotentiallyCrystalline.exists_isHodgeTateFrame (Pi.basisFun ..)
      (IsScalarTower.toAlgHom ..)
  -- Each `e i` is a jump of `κ` at `ε`, hence a jump of `r` at `A`: a weight `k`.
  have h_weights (i : Fin a) : e i ∈ Set.range k := by
    have h_jump_ne :
        jump (decompRep r A) (IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]) (e i) ≠ 0 := by
      refine h_jump (L := chart) (g := 1) (fun _ ↦ rfl) (e i) ?_
      -- The embedding that `chart` induces through `g = 1` is the one of `ε`.
      convert Multiset.count_ne_zero.mpr (he_jumps i)
      ext x
      simp [chart]
      rfl -- `chart.e` is `ε` by definition
    rw [hk (e i), Multiset.count_ne_zero] at h_jump_ne
    simpa using h_jump_ne
  -- Near `1` the entries of `T⁻¹ * r g` are twisted translates of the entries of `T⁻¹`.
  have h_entries : ∀ᶠ g : decompGroup Gal(Ω/E) A in nearOne (decompGroup Gal(Ω/E) A),
      (T⁻¹.val * (r g).val.map (algebraMap ..)).uncurry = fun i : Fin b × Fin b ↦
        (cyclotomicGp (j g) ^ (-k i.1)).val • j g • T⁻¹.val.uncurry i := by
    refine hT.mono fun g hg ↦ funext fun i ↦ ?_
    -- `erw`: `Function.uncurry` here takes a matrix, read as a function of two indices
    erw [← inv_mul_apply_of_isHodgeTateFrame hg]
    simp [Matrix.mul_apply, Function.uncurry]
  -- So the cocharacter with weights `k` lies in the Zariski closure of the image of `r`, and
  -- `card_eq_and_charpoly_eq` gives the rank of `r` and its characteristic polynomials.
  refine card_eq_and_charpoly_eq r hr h_diag h_kill T⁻¹ k he_free h_weights fun G hG ↦ ?_
  -- `G` vanishes at `T⁻¹ * r g` near `1`, so at the translates, so at the cocharacter.
  have h_near : ∀ᶠ g : decompGroup Gal(Ω/E) A in nearOne (decompGroup Gal(Ω/E) A),
      G.aeval (T⁻¹.val * (r g).val.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])).uncurry = 0 := by
    rw [nearOne_eq_nhds_one hj_open]
    exact continuousAt_subtype_val (x := (1 : decompGroup Gal(Ω/E) A)) hG
  have h_twisted : ∀ᶠ g : decompGroup Gal(Ω/E) A in nearOne (decompGroup Gal(Ω/E) A),
      G.aeval (fun i : Fin b × Fin b ↦
        (cyclotomicGp (j g) ^ (-k i.1)).val • j g • T⁻¹.val.uncurry i) = 0 := by
    filter_upwards [h_entries, h_near] with g h_eq h_zero using by rwa [← h_eq]
  -- `convert`: the entries of the cocharacter matrix `diagonal (LaurentPolynomial.T ∘ k)` times
  -- `T⁻¹` appear only after the matrix product is expanded inside `aeval`.
  convert aeval_cocharacter_eq_zero (fun i : Fin b × Fin b ↦ k i.1) T⁻¹.val.uncurry G
    (nhds_one_le_map_nearOne _ h_twisted)
  simp [Function.uncurry]

/-- One representation from one for each embedding. Let `P w` be monic of degree `a` along the
filter `mostFrobenii E` (each nonempty open set of the Galois group has a nonempty open part whose
Frobenii have the property at almost all places).
Let the `a` jumps of `κ` at `ε` be free integers `e i` (`HasNoSmallRelations`), with
the place of `ε` in `F`. Suppose that for each embedding `τ₀` some continuous `ρ`, eventually along
those places and `F`, satisfies `IsSphericalAbove` with `OccursIn`: it is good above `w`, the jumps
of `κ` at `τ₀` occur in `ρ`, and `P w` kills its geometric Frobenii. Then one continuous `r` of rank
`a` has characteristic polynomial `P w` along `mostFrobenii E` and, eventually along `F`, exactly
the jumps of `κ`. -/
lemma New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding {ℓ : ℕ} {E : Type} {a : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a] (κ : Weight E)
    {P : FinPlace E → Polynomial (PadicAlgCl ℓ)}
    (h_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ↑ℓ ∉ y.place.asIdeal ∧ (P y.place).IsMonicOfDegree a)
    {ε : Ω →+* PadicAlgCl ℓ} {e : Fin a → ℤ} (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    {F : Filter (FinPlace E)} (hF : pure (placeOfEmb (ε.comp (algebraMap E Ω))) ≤ F)
    (h_one : ∀ τ₀ : E →+* ℂ, ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w : FinPlace E in (mostFrobenii E).map (fun y : FrobeniusDatum E ↦ y.place) ⊔ F,
        IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ₀} (jumps κ a)) w (P w)) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧
      (∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = P y.place) ∧
      ∀ᶠ w : FinPlace E in F, IsSphericalAbove r Eq (jumps κ a) w (P w) := by
  obtain ⟨b, r, hr, h_diag, h_frob, h_F⟩ := exists_rep_span_diagonal _ (jumps κ a) P h_one
  -- At the place of `ε`, which `F` contains: `r` is good there and the jumps of `κ` occur.
  obtain ⟨h_good, h_jump, -⟩ := Filter.eventually_pure.mp (hF h_F) (isPlaceOver_placeOfEmb ε)
  have h_kill : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).aeval (r y.frob).val = 0 ∧ (P y.place).IsMonicOfDegree a := by
    filter_upwards [h_frob, h_monic] with y h_sph ⟨hyℓ, hy⟩
    obtain ⟨-, -, h_kills⟩ := h_sph y.isPlaceOver
    exact ⟨(h_kills _ y.isFrob_inv).left (y.isPlaceOver.valuation_natCast_eq_one_iff.mpr hyℓ), hy⟩
  obtain ⟨h_card, h_charpoly⟩ := card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations κ r hr
    h_diag h_kill he_free he_jumps h_good h_jump
  obtain rfl : a = b := by simpa using h_card.symm
  refine ⟨r, hr, h_charpoly, Filter.Eventually.mono h_F fun w hw A hA ↦ ?_⟩
  obtain ⟨h_good', h_occ, h_poly⟩ := hw hA
  refine ⟨h_good', fun L γ g hγ u ↦ ?_, h_poly⟩
  -- The `a` distinct jumps of `κ` occur among the jumps of `r`, of which there are only `a`.
  obtain ⟨K, hK_card, hK⟩ := h_good'.right.isPotentiallyCrystalline.exists_hasJumps γ
  let σ : E →+* PadicAlgCl ℓ := .comp ↑g⁻¹ (L.e.comp (algebraMap E Ω))
  have h_le : jumps κ a (RingHom.comp ιℓ.symm σ) ≤ K :=
    (Multiset.le_iff_subset (κ.nodup_jumps ..)).mpr fun z ↦ by
      simpa [hK _, OccursIn] using h_occ hγ z
  have h_card_le : K.card ≤ (jumps κ a (RingHom.comp ιℓ.symm σ)).card := by simp [hK_card, jumps]
  rw [hK, Multiset.eq_of_le_of_card_le h_le h_card_le]

/-- The submonoid of the integers of `E` that lie in no place `u` with `G u` is disjoint from the
place `w` exactly when `G w` holds. -/
lemma New.GaloisRep.disjoint_iInf_primeCompl_iff {E : Type} [Field E] [NumberField E] [IsCMField E]
    (G : FinPlace E → Prop) (w : FinPlace E) :
    Disjoint (⨅ (u : FinPlace E) (_ : G u), u.asIdeal.primeCompl : Submonoid (𝓞 E)).carrier
        w.asIdeal ↔ G w := by
  -- An element `y` lying in `w` and in no other place is such an integer unless `G w` holds.
  -- It is a level with prescribed places `{w}`, for the whole group and the integer `N = 1`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, ∀ u : FinPlace E, y ∈ u.asIdeal ↔ u = w := by
    obtain ⟨y, -, hy_mem, -⟩ :=
      exists_levelGU_invTransposeGL_le (n := Unit) isOpen_univ le_top (S := {w})
        (fun u hu ↦ Or.inl hu) 1
    exact ⟨y, by simpa [Ideal.one_notMem] using hy_mem⟩
  simp only [Set.disjoint_left, Submonoid.mem_carrier, SetLike.mem_coe, Submonoid.mem_iInf,
    Ideal.mem_primeCompl_iff]
  constructor
  · intro h_disj
    by_contra hG_w
    have hy_notMem (u : FinPlace E) (hG_u : G u) : y ∉ u.asIdeal := by
      rw [hy u]
      rintro rfl
      exact hG_w hG_u
    exact h_disj hy_notMem ((hy w).mpr rfl)
  · exact fun hG_w z hz ↦ hz w hG_w

/-- Let `ψ ≠ 0` lie in `definiteForms 𝔑 ξ`, with `𝔑 ≠ 0`, and let the ideles `x` of `QuadField d`
act on `ψ` through the central scalars by `ω x` (`hψ_cen`). Let the scalar matrix of `x̄`, for `x`
in `(QuadField d)ˣ`, act in `ξ` by `∏ s, s x ^ (-A s)` (`hξ_centre`). Then `(ω, A)` is an algebraic
Hecke character of `QuadField d` (a member of `algHeckeChars`), and its base change to `E` is
unramified at every place `w` with `IsSafe 𝔑 w`. -/
lemma New.GaloisRep.centralChar_mem_algHeckeChars_and_charUnramifiedAt {E : Type} [Field E]
    [CMBase E]
    [EmbeddedNumberField E] {d : ℕ} [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] [AddCommGroup W] [Module ℂ W] {ξ : Representation ℂ (GL n E) W} {𝔑 : 𝓞 E}
    (h𝔑 : 𝔑 ≠ 0) {ψ : GL n (𝔸f E) → W} (hψ_mem : ψ ∈ Variety.definiteForms 𝔑 ξ) (hψ_ne : ψ ≠ 0)
    {ω : (𝔸f (QuadField d))ˣ →* ℂ}
    (hψ_cen : ∀ x : (𝔸f (QuadField d))ˣ,
      rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ)
    {A : (QuadField d →+* ℂ) → ℤ}
    (hξ_centre : ∀ x : (QuadField d)ˣ,
      ξ (GeneralLinearGroup.scalar n (star (x.map (algebraMap (QuadField d) E)))) =
        (∏ s : QuadField d →+* ℂ, s x ^ (-A s)) • 1) :
    ∃ hω : (ω.toHomUnits, Multiplicative.ofAdd A) ∈ algHeckeChars (QuadField d), ∀ w : FinPlace E,
      IsSafe 𝔑 w →
      New.CharUnramifiedAt (AlgHeckeChar.baseChange (E := E)
        ⟨(ω.toHomUnits, Multiplicative.ofAdd A), hω⟩).val.1 w := by
  have hω_eq {x : (𝔸f (QuadField d))ˣ} {c : ℂ}
      (h : rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = c • ψ) : ω x = c :=
    smul_left_injective ℂ hψ_ne ((hψ_cen x).symm.trans h)
  obtain ⟨⟨hψ_rat, -⟩, hψ_level⟩ := hψ_mem
  have hω_level (x : (𝔸f (QuadField d))ˣ) (hx : centralScalar x ∈ levelGU n 𝔑) :
      ω.toHomUnits x = 1 := Units.ext (hω_eq (hψ_level ⟨centralScalar x, hx⟩))
  refine ⟨⟨?_, fun x ↦ hω_eq (funext fun y ↦ ?_)⟩, fun w hw x hx ↦ hω_level _ ?_⟩
  · -- The kernel contains the ideles whose central scalar has level `𝔑`, an open subgroup.
    refine isOpen_mono (fun x hx ↦ hω_level x ⟨(centralScalar_mem_GU x).left, mem_comap.mp hx⟩)
      ((Variety.isOpen_congruenceGL_span h𝔑).preimage (.of_coeHom_comp <| .matrix_diagonal ?_))
    simp [starRingEnd_apply]
    fun_prop
  · -- On `(QuadField d)ˣ` the central scalar is rational, so it acts through `ξ`.
    let z : GL n E := .scalar n (star (x.map (algebraMap (QuadField d) E)))
    have hz : centralScalar (principalIdele x) = toFinGL z := by
      simp [z, Units.ext_iff, starRingEnd_apply]
    calc ψ (y * centralScalar (principalIdele x))
        = ψ (centralScalar (principalIdele x) * y) := congrArg ψ (commute_scalar_GL ..)
      _ = ξ z (ψ y) := by rw [hz, hψ_rat z y]
      _ = _ := by simp [z, hξ_centre]
  · -- The norm of a local unit at `w` gives an integral scalar, trivial at the places of `𝔑`.
    obtain ⟨-, -, hw_conj⟩ := hw
    refine mem_levelGU_of_map_evalAt_eq (centralScalar_mem_GU _).left ?_ fun u hu ↦
      ⟨1, by simpa using evalAt_centralScalar_of_ne (hw_conj u · hu) x⟩
    have h_unit : locIdele w x ∈ (Ô E).units :=
      idelesUnitOff_empty.le (locIdele_mem_idelesUnitOff hx)
    simpa [mem_intGL, ← map_inv, ite_mem, diagonal, star_eq_adeleMap, starRingEnd_apply] using
      h_unit.imp adeleNorm_mem_Ô adeleNorm_mem_Ô

open Classical in
/-- The place `w₁` together with the places `u` of `S` or conjugate to a place of `S` such that
the conjugate of the place of `QuadField d` below `u` is neither the place below `w₀` nor the
place below `w'`. The seed construction takes a level that lies exactly in these places and in the
places that contain an integer `N`. -/
private noncomputable def New.GaloisRep.levelPlaces {E : Type} [Field E] [NumberField E]
    [IsCMField E] (d : ℕ) [HasQuadSubfield d E] (S : Finset (FinPlace E)) (w₀ w₁ w' : FinPlace E) :
    Finset (FinPlace E) :=
  insert w₁ {u ∈ S ∪ S.image star |
    star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]}

open Classical in
/-- Each place in `insert w₁ S` or its conjugate lies in `levelPlaces d S w₀ w₁ w'`, written out:
`w₁` together with the places `u` of `S` or conjugate to a place of `S` such that the conjugate
of the place below `u` is neither the place below `w₀` nor the place below `w'`. The reason: the
places below `w₀` and `w'` are split and not conjugate to each other, since the place below `w₀`
contains `ℓ` (as `v`, the place of `ε`, does), hence so does its conjugate, and then `hw'`
applies. -/
private lemma New.GaloisRep.mem_or_star_mem_insert_filter_of_isSplitPrimeToDisc {ℓ : ℕ} {E : Type}
    {d : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [HasQuadSubfield d E] {S : Finset (FinPlace E)} {w₀ w₁ v w' : FinPlace E}
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) :
    ∀ w ∈ insert w₁ S,
      w ∈ insert w₁ {u ∈ S ∪ S.image star |
          star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]} ∨
        star w ∈ insert w₁ {u ∈ S ∪ S.image star |
          star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]} := by
  have mem_below {n : ℕ} (w : FinPlace E) : ↑n ∈ w.1 ↔ ↑n ∈ (w.below (QuadField d)).1 := by simp
  grind [IsSplitPrimeToDisc.isSplit_and_prime_q, natCast_mem_placeOfEmb, below_star,
    mem_star_place, star_natCast]

/-- Rational unitary matrices act on a form through its coefficient system. Let `f` be a form of
weight `κ` on the unitary group, and let `ξ y` be the action of `ȳ` in weight `κ` for unitary `y`
(`hξ`). Then every rational unitary `y` acts on `f` by left translation by
`embFin (entryConj y)`, whose inverse transpose is `toFinGL y`. -/
private lemma New.GaloisRep.exists_apply_mul_eq_of_mem_unitary {E : Type} [Field E] [CMType E]
    {a : ℕ} {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ)
    {ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)}
    (hξ : ∀ y : U (1 : Matrix (Fin a) (Fin a) E),
      (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = ξ y.val)
    (y : GL (Fin a) E) (hy : y ∈ U (1 : Matrix (Fin a) (Fin a) E)) :
    ∃ c : Gf E (Fin a),
      (∀ u : Gf E (Fin a), f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y := by
  refine ⟨(stdSpace E (Fin a)).embFin (entryConj ⟨y, hy⟩), fun u ↦ ?_, ?_⟩
  · simpa [hξ] using hf.right (entryConj ⟨y, hy⟩) u
  · -- `erw`: the form `(stdSpace E (Fin a)).J` of the standard space is `1` only by unfolding
    erw [stdSpace_embFin]
    rfl

/-- An embedding `s` of `E` that induces a safe place `w` (`IsSafe 𝔑 w`) restricts on `QuadField d`
to the embedding given by `ε`, if `𝔑 ∈ w₀` and `v`, the place of `ε`, lies over the same place of
`QuadField d` as `w₀`. Otherwise `s` restricts to its conjugate, and `w₀` would lie above the
conjugate of the place below `w`, which a safe place forbids. -/
private lemma New.GaloisRep.comp_algebraMap_eq_of_isSafe {ℓ : ℕ} {E : Type} {d : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {𝔑 : 𝓞 E} {w w₀ v : FinPlace E} (hw : IsSafe 𝔑 w)
    (h𝔑_w₀ : 𝔑 ∈ w₀.asIdeal)
    (hv_below : v.below (QuadField d) = w₀.below (QuadField d)) {ε : Ω →+* PadicAlgCl ℓ}
    (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) {s : E →+* ℂ} (hs : inducedPrime s = w) :
    s.comp (algebraMap (QuadField d) E) =
      (ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E Ω))).comp (algebraMap (QuadField d) E) := by
  -- `QuadField d` has one infinite place, so `s` restricts to the embedding of `ε` or to its
  -- conjugate.
  obtain ⟨-, -, hw_conj⟩ := hw
  refine (InfinitePlace.mk_eq_iff.mp (by subsingleton)).resolve_right fun h ↦ hw_conj w₀ ?_ h𝔑_w₀
  ext x
  -- `x` lies in a place exactly when its image has norm below `1`; compare the two embeddings.
  simpa [← hv_below, ← hs, ← hε, map_star_CM] using
    congrArg (fun z : ℂ ↦ ‖ιℓ z‖ < 1) (RingHom.congr_fun h x).symm

open Classical in
/-- Galois representations from the cohomology of a PEL model: for PEL data `D` with neat level,
`D.β = betaK d`, good at the safe places, a safe place `v`, and a multiset `J` of nonnegative
integers each occurring in weight `ν + 1` for `θ`, some continuous representation satisfies
`IsSphericalAbove` at every safe place `w`: the members of `J` occur among its jumps at the
embedding `algebraMap E ℂ`, with no condition at the other embeddings, and the Hecke polynomial of
`ιℓ ∘ θ w` kills its geometric Frobenius elements. The model lives over the localisation at the
integers that lie in no safe place. -/
private lemma New.GaloisRep.exists_padicRep_of_pel {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMBase E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {D : PEL E} [NeZero D.rank] (h_neat : IsNeat (Fin D.rank) D.level)
    (hD_β : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (QuadField.betaK d))
    (hD_good : ∀ w : FinPlace E, IsSafe D.level w → D.IsGoodAt w.asIdeal) {v : FinPlace E}
    (hv_safe : IsSafe D.level v) (ν : ℕ) (θ : SafePlace D.level → ℕ → ℂ) (J : Multiset ℤ)
    (hJ_nonneg : ∀ u ∈ J, 0 ≤ u)
    (hJ_occurs : ∀ h : ℕ, (h : ℤ) ∈ J → OccursInWeight D.rank ν.succ θ h) :
    ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ w : SafePlace D.level,
        IsSphericalAbove ρ.rep OccursIn
          (fun τ : E →+* ℂ ↦ if algebraMap E ℂ = τ then J else 0) w.val.val
          (heckePoly w.val.val.q D.rank fun j : ℕ ↦ ιℓ (θ w j)) := by
  -- The base ring `R` of the model: the safe places are exactly the places that survive in `R`.
  let M : Submonoid (𝓞 E) := ⨅ (w : FinPlace E) (_ : IsSafe D.level w), w.asIdeal.primeCompl
  have hM (w : FinPlace E) : Disjoint M.carrier w.asIdeal ↔ IsSafe D.level w :=
    disjoint_iInf_primeCompl_iff (IsSafe D.level) w
  have hM_le : M ≤ nonZeroDivisors (𝓞 E) :=
    iInf₂_le_of_le v hv_safe v.asIdeal.primeCompl_le_nonZeroDivisors
  let R := Localization.subalgebra E M hM_le
  -- `R` is not a field, as `v` extends to a nonzero proper ideal; so maximal ideals are nonzero
  -- and lie over safe places.
  have hR_field : ¬IsField R := Ring.not_isField_of_ne_of_ne (Ideal.map_ne_bot_of_ne_bot v.3)
    ((map_algebraMap_ne_top_iff_disjoint ..).mpr ((hM v).mpr hv_safe))
  have hR (𝔪 : Ideal R) (h𝔪 : 𝔪.IsMaximal) : D.IsGoodAt (𝔪.comap (algebraMap _ R)) :=
    hD_good _ ((hM ⟨_, .comap _, (bot_lt_under_prime M R hM_le 𝔪
      (𝔪.bot_lt_of_maximal hR_field).ne').ne'⟩).mp ((disjoint_under_iff ..).mpr h𝔪.ne_top))
  obtain ⟨X⟩ :=
    exists_model (ThetaNull.nonempty_universalFamily hM_le hR).some h_neat hD_β hD_good ν.succ
  exact X.exists_galois_rep h_neat M iInf₂_le θ J hJ_nonneg hJ_occurs

open Classical in
/-- The level `𝔑` is prime to the places the local conditions ask for: if `𝔑` lies exactly in the
places containing `N` and those of `levelPlaces d S w₀ w₁ w'`, `N` is prime to `w₀` and `w'`, and
`w₁` is split and far from `w'`, `S` and `N`, `w₀ ∈ S`, `w₀` and `w'` lie over places with
`IsSplitPrimeToDisc`, `v` and `star v` lie outside `S` with `v` over the place below `w₀`, and `w'`
lies over that place too if `ℓ ∈ w'`, then `v`, and `w'` if `w'` and `star w'` lie outside `S`, are
safe, `𝔑 ∉ star w₀`, and `𝔑` lies in `w₁` but not in `star w₁`. -/
private lemma New.GaloisRep.isSafe_and_mem_of_mem_iff {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ v w' : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (hN : ∀ w ∈ ({w₀, w'} : Finset (FinPlace E)), ((N : ℕ) : 𝓞 E) ∉ w.asIdeal) (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hw₁ : w₁.IsSplit)
    (hw₁_far : w₁.below (QuadField d) ∉ (insert w' S).image (FinPlace.below (QuadField d)) ∧
      star (w₁.below (QuadField d)) ∉ (insert w' S).image (FinPlace.below (QuadField d)) ∧
      ((N : ℕ) : 𝓞 (QuadField d)) ∉ (w₁.below (QuadField d)).asIdeal) :
    (∀ᶠ w : FinPlace E in
      pure v ⊔ Filter.principal {w : FinPlace E | w' = w ∧ w' ∉ S ∧ star w' ∉ S}, IsSafe 𝔑 w) ∧
    𝔑 ∉ (star w₀).asIdeal ∧ 𝔑 ∈ w₁.asIdeal ∧ 𝔑 ∉ (star w₁).asIdeal := by
  have mem_below {n : ℕ} (w : FinPlace E) : ↑n ∈ w.1 ↔ ↑n ∈ (w.below (QuadField d)).1 := by simp
  simp [IsSafe, h𝔑_mem, levelPlaces]
  grind -ring -linarith [star_star, below_star, mem_star_place, star_natCast]

open Classical in
/-- A place `u` of `E` is safe for `𝔑` (`IsSafe`) if the place below it satisfies
`IsSplitPrimeToDisc`, neither that place nor its conjugate lies below `w₁` or below a place of `S`,
and it is prime to `N`; here `𝔑` lies exactly in the places that contain `N` and in those of
`levelPlaces d S w₀ w₁ w'`. -/
private lemma New.GaloisRep.isSafe_of_notMem_image_below {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ w' u : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (hu_split : IsSplitPrimeToDisc (u.below (QuadField d)))
    (hu_far : u.below (QuadField d) ∉ (insert w₁ S).image (FinPlace.below (QuadField d)) ∧
      star (u.below (QuadField d)) ∉ (insert w₁ S).image (FinPlace.below (QuadField d)) ∧
      ((N : ℕ) : 𝓞 (QuadField d)) ∉ (u.below (QuadField d)).asIdeal) :
    IsSafe 𝔑 u := by
  have mem_below {n : ℕ} (w : FinPlace E) : ↑n ∈ w.1 ↔ ↑n ∈ (w.below (QuadField d)).1 := by simp
  simp [IsSafe, h𝔑_mem, levelPlaces]
  grind -ring -linarith [star_star, below_star, mem_star_place, star_natCast]

open Classical in
/-- A place `w` that is safe for `𝔑` (`IsSafe`) lies outside `S`, and so does its conjugate, and
`𝔑` lies in `w₀`. Here `𝔑` lies exactly in the places that contain `N` and in those of
`levelPlaces d S w₀ w₁ w'`, each place of `insert w₁ S` or its conjugate lies in that set
(`h_cover`), `w₀ ∈ S`, and `𝔑` is prime to the conjugate of `w₀`. -/
private lemma New.GaloisRep.mem_and_notMem_of_isSafe {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ w' : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (h_cover : ∀ w ∈ insert w₁ S, w ∈ levelPlaces d S w₀ w₁ w' ∨ star w ∈ levelPlaces d S w₀ w₁ w')
    (hS : w₀ ∈ S) (h𝔑 : 𝔑 ∉ (star w₀).asIdeal ∧ 𝔑 ∈ w₁.asIdeal ∧ 𝔑 ∉ (star w₁).asIdeal)
    (w : FinPlace E) : IsSafe 𝔑 w → 𝔑 ∈ w₀.asIdeal ∧ w ∉ S ∧ star w ∉ S := by
  grind [levelPlaces, IsSafe, star_star, below_star]

open Classical in
/-- A principal level inside the stabiliser of `f`: if `f` has an open stabiliser and is fixed by
the integral points trivial at `S ∋ w₀`, and each place of `insert w₁ S` or its conjugate lies in
`levelPlaces d S w₀ w₁ w'`, then some multiple `𝔑` of `N` lies exactly in the places containing `N`
and those of that set, and each `u` whose inverse transpose lies in `levelGU (Fin a) 𝔑` fixes `f`,
is `≡ 1` modulo `w₀` and lies in `proIwahori` at `w₁`. -/
private lemma New.GaloisRep.exists_levelGU_le_rightStabilizer {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {a : ℕ} {W : Type} {f : Gf E (Fin a) → W → ℂ}
    (hf_open : IsOpen ((rightStabilizer f : Subgroup (Gf E (Fin a))) : Set (Gf E (Fin a))))
    {S : Finset (FinPlace E)} (hf_off : ∀ k ∈ stdLevel E (Fin a) ⊓ Gf.trivialOn (Fin a) S,
      rightRegular ℂ (Gf E (Fin a)) (W → ℂ) k f = f)
    {w₀ w₁ w' : FinPlace E} (hS : w₀ ∈ S)
    (h_cover : ∀ w ∈ insert w₁ S, w ∈ levelPlaces d S w₀ w₁ w' ∨ star w ∈ levelPlaces d S w₀ w₁ w')
    (N : ℕ+) :
    ∃ 𝔑 : 𝓞 E, ((N : ℕ) : 𝓞 E) ∣ 𝔑 ∧
      (∀ w : FinPlace E, 𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨
        w ∈ levelPlaces d S w₀ w₁ w') ∧
      ∀ u : Gf E (Fin a), invTransposeGL u.val ∈ levelGU (Fin a) 𝔑 →
        u ∈ rightStabilizer f ∧ Gf.atPlace w₀ u ∈ localCongruence (Fin a) w₀ 0 ∧
          Gf.atPlace w₁ u ∈ proIwahori := by
  let H : OpenSubgroup (Gf E (Fin a)) := ⟨rightStabilizer f, hf_open⟩ ⊓
    (.comap _ (continuous_atPlace w₀) ⟨localCongruence _ _ 0, isOpen_localCongruence⟩ ⊓
      .comap _ (continuous_atPlace w₁) ⟨proIwahori, isOpen_proIwahori⟩)
  have hH : stdLevel E _ ⊓ Gf.trivialOn _ ↑(insert w₁ S) ≤ H.toSubgroup := fun k hk ↦
    ⟨congrFun (hf_off k (hk.imp_right (by simp))), by simp [mem_trivialOn.mp hk.2, hS]⟩
  exact exists_levelGU_invTransposeGL_le H.isOpen' hH h_cover N

/-- At a safe place `w`, the Hecke element `heckeSum` of index `j` acts on `ψ` by the eigenvalue
`t w j` of `f` (`ht_eig`) times `ω` of the inverse of `uniformizerNorm w ^ j`: the linear maps `L`,
with `L w hw f = ψ`, carry the local Hecke operator over from `f` (`hL`), and the central scalar
acts through `ω` (`hψ_cen`). -/
private lemma New.GaloisRep.asAlgebraHom_heckeSum_eq_smul {E : Type} {d : ℕ} [Field E] [CMBase E]
    [EmbeddedNumberField E] [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module ℂ W] {𝔑 : 𝓞 E} {f : Gf E n → W}
    {ξ : Representation ℂ (GL n E) W} {ψ : GL n (𝔸f E) → W}
    (hψ_mem : ψ ∈ Variety.definiteForms 𝔑 ξ) {ω : (𝔸f (QuadField d))ˣ →* ℂ}
    (hψ_cen : ∀ x : (𝔸f (QuadField d))ˣ,
      rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ)
    (L : (w : SplitFinPlace E) → 𝔑 ∉ (star w.val).asIdeal → (Gf E n → W) →ₗ[ℂ] GL n (𝔸f E) → W)
    (hL : ∀ (w : SplitFinPlace E) (hw : 𝔑 ∉ (star w.val).asIdeal)
      (g : GL n (LocField (w : FinPlace E))),
      rightRegular ℂ (GL n (𝔸f E)) W (conjAtSplit w g) ψ =
        L w hw (rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop g) f))
    {t : SafePlace 𝔑 → ℕ → ℂ}
    (ht_eig : ∀ (w : SafePlace 𝔑) (j : ℕ),
      heckeSplit (rightRegular ℂ (Gf E n) W) w.val.prop j f = t w j • f)
    (w : SafePlace 𝔑) (j : ℕ) :
    (rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom (heckeSum n ℂ w.val j) ψ =
      (t w j * (ω (uniformizerNorm w.val))⁻¹ ^ j) • ψ := by
  obtain ⟨-, -, hw_conj⟩ := w.prop
  have hw : 𝔑 ∉ (star w.val.val).asIdeal := hw_conj _ (below_star ..)
  have hL_f : L _ hw f = ψ := by simpa using (hL _ hw 1).symm
  let π := (rightRegular ℂ (GL n (𝔸f E)) W).comp (conjAtSplit w.val)
  have h_equiv (g : GL n (LocField (w.val : FinPlace E))) :
      L _ hw (((rightRegular ℂ (Gf E n) W).comp (ofSplitPlace w.val.prop)) g f) =
        π g (L _ hw f) := by
    simpa [hL_f, π] using (hL _ hw g).symm
  -- `L` intertwines the local actions on `f` and `ψ`, hence the Hecke operators.
  have h_eig : heckeGL π j ψ = t w j • ψ :=
    calc heckeGL π j ψ = heckeGL π j (L _ hw f) := by rw [hL_f]
      _ = L _ hw (heckeSplit (rightRegular ℂ (Gf E n) W) w.val.prop j f) :=
        (map_heckeFun _ (isHeckeFunction_basicDoubleCoset j).1 h_equiv).symm
      _ = t w j • ψ := by rw [ht_eig, map_smul, hL_f]
  -- `heckeSum` at `(w, j)` is the `j`-th Hecke operator at `w`, then a central scalar.
  rw [asAlgebraHom_heckeSum (w, j) hψ_mem.right, h_eig, map_smul, hψ_cen]
  simp [smul_smul]

/-- The representation for one embedding. Under the hypotheses of
`New.GaloisRep.exists_rep_of_cuspidal_type` other than the free jumps, for each complex embedding
`τ₀` of `E` some continuous representation satisfies `IsSphericalAbove` at the places of the
Frobenius data along `mostFrobenii E`, at `v`, and at `w'` if `w'` and its conjugate are outside
`S`: the jumps of `κ` at `τ₀` occur among its jumps, with no condition at the other embeddings, and
`ιℓ (P w)` kills its Frobenius elements. -/
private lemma New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding {ℓ : ℕ} {E : Type}
    {a d : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E]
    (ha : Odd a) {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ) {S : Finset (FinPlace E)}
    {P : FinPlace E → Polynomial ℂ} (hP : IsSphericalOff S f P) {w₀ v : FinPlace E} (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    {χ : localCongruence (Fin a) w₀ 0 →* ℂ}
    (hχ_type : IsCuspidalType (localCongruence (Fin a) w₀ 0) χ)
    (hχ : ∀ j : localCongruence (Fin a) w₀ 0,
      rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) κ.1 → ℂ)
        (ofSplitPlace hw₀_split.isSplit_of_below j.val) f = χ j • f)
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) (w' : FinPlace E)
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d))) (τ₀ : E →+* ℂ) :
    ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w : FinPlace E in (mostFrobenii E).map (fun y : FrobeniusDatum E ↦ y.place) ⊔
          (pure v ⊔ Filter.principal {w : FinPlace E | w' = w ∧ w' ∉ S ∧ star w' ∉ S}),
        IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ₀} (jumps κ a)) w ((P w).map ιℓ) := by
  classical
  have : NeZero a := .of_pos ha.pos
  obtain ⟨hf_ne, hf_off, h_eig⟩ := hP
  let s₀ : QuadField d →+* ℂ :=
    (ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E Ω))).comp (algebraMap (QuadField d) E)
  -- `ξ` extends the weight `κ` to `GL (Fin a) E`, with central exponents `A₀` and `A₀ s₀ = μ`; by
  -- `h_occurs`, the eigenvalues of a test eigenform occur in weight `z + μ` for each jump `z` at
  -- an embedding over `s₀`.
  obtain ⟨ξ, μ, m, A₀, hμ, hξ, hξ_centre, h_nonneg, h_occurs⟩ :=
    exists_isCoefficientSystem ha (algebraMap (QuadField d) E) s₀ κ
  -- A second CM type `Ψ`, whose embedding `Ψ.Φ Ψ.v₀` at its distinguished place is `τ₀` (`hv₀`) and
  -- whose other embeddings differ from `τ₀` on `QuadField d` (`hΨ`), and PEL data at every nonzero
  -- level divisible by `N`, which lies in neither `w₀` nor `w'`.
  obtain ⟨Ψ, ⟨hv₀, hΨ⟩, N, hN, h_model⟩ := exists_pel a τ₀ {w₀, w'}
  -- An auxiliary split place `w₁`, away from `S`, `w'` and `N`, makes the level neat.
  have h_far (w : FinPlace E) : ∀ᶠ x : FinPlace E in .cofinite, (x ∉ S ∧ star x ∉ S ∧ ↑d ∉ x.1) ∧
      x.below (QuadField d) ∉ (insert w S).image (.below _) ∧
      star (x.below (QuadField d)) ∉ (insert w S).image (.below _) ∧ ↑(N : ℕ) ∉ (x.below _).1 :=
    (eventually_notMem_star_notMem d S).and
      ((tendsto_place_comap_cofinite (algebraMap ..)).eventually (eventually_notMem_star_notMem ..))
  obtain ⟨w₁, hw₁, ⟨⟨hw₁S, hw₁S', -⟩, hw₁_far⟩, h_neat⟩ :=
    ((frequently_prime_q.mono fun _ ↦ isSplit_of_q_prime).and_eventually
      ((h_far w').and (eventually_isNeat (n := Fin a)))).exists
  -- A level `𝔑` that lies exactly in the places of `levelPlaces d S w₀ w₁ w'` and those containing
  -- `N`, whose elements fix `f`, are `≡ 1` modulo `w₀` and lie in `proIwahori` at `w₁`.
  have h_cover :
      ∀ w ∈ insert w₁ S, w ∈ levelPlaces d S w₀ w₁ w' ∨ star w ∈ levelPlaces d S w₀ w₁ w' :=
    mem_or_star_mem_insert_filter_of_isSplitPrimeToDisc hw₀_split hw' hv hε
  obtain ⟨𝔑, hN𝔑, h𝔑_mem, h_level⟩ := exists_levelGU_le_rightStabilizer hf.1 hf_off hS h_cover N
  -- Call `w` safe if `IsSafe 𝔑 w` holds. By `hF_good`, `v` is safe, and so is `w'` if `w'` and
  -- `star w'` lie outside `S`.
  obtain ⟨hF_good, h𝔑_star_w₀, h𝔑_w₁, h𝔑_star_w₁⟩ :=
    isSafe_and_mem_of_mem_iff h𝔑_mem hN hS hw₀_split hv hw' hw₁ hw₁_far
  have h_good (w : FinPlace E) : IsSafe 𝔑 w → 𝔑 ∈ w₀.1 ∧ w ∉ S ∧ star w ∉ S :=
    mem_and_notMem_of_isSafe h𝔑_mem h_cover hS ⟨h𝔑_star_w₀, h𝔑_w₁, h𝔑_star_w₁⟩ w
  -- `t w j` is the eigenvalue of the `j`-th Hecke operator at `w` on `f`.
  have h_eig_safe (w : SafePlace 𝔑) : HasHeckePolyAt f w.val.val w.val.prop (P w.val.val) := by
    obtain ⟨-, hw_S, hw_S'⟩ := h_good w.val.val w.prop
    exact h_eig w.val.val w.val.prop hw_S hw_S'
  choose t ht_poly ht_eig using fun w : SafePlace 𝔑 ↦ (h_eig_safe w).right
  specialize h_neat 𝔑 (fun h ↦ by simp [h] at h𝔑_star_w₀) h𝔑_w₁
  choose h_level_fix h_level_w₀ h_level_w₁ using h_level
  obtain ⟨D, rfl, rfl, hD_β, hD_good⟩ := h_model 𝔑 h_neat.1 hN𝔑
  -- The form `ψ` attached to `f`; rational unitary matrices act on `f` through `ξ`
  -- (`exists_apply_mul_eq_of_mem_unitary`).
  obtain ⟨ψ, hψ_mem, hψ_ne, ⟨ω, hψ_cen⟩, hψ_loc⟩ := exists_central_eigenform ξ hf_ne h_neat
    ⟨w₀, hw₀_split.isSplit_of_below⟩ h𝔑_star_w₀ (exists_apply_mul_eq_of_mem_unitary hf hξ)
      h_level_fix
  choose L hL using hψ_loc
  have hL_f (w : SplitFinPlace E) (hw : D.level ∉ (star w.val).asIdeal) : L w hw f = ψ := by
    simpa using (hL w hw 1).symm
  have h_test : IsTestVector D.level (rightRegular ..) ψ ⟨_, hw₀_split.isSplit_of_below⟩ ⟨_, hw₁⟩
    χ := by
    refine
      { place_ne := hS.ne_of_notMem hw₁S
        notMem_star_fst := h𝔑_star_w₀
        mem_snd := h𝔑_w₁
        notMem_star_snd := h𝔑_star_w₁
        level_le := fun g hg ↦ by simpa using h_level_w₀ _ hg
        le_localIntGL := fun _ hg ↦ hg.1
        isCuspidalType := hχ_type
        level_le_proIwahori := fun g hg ↦ by simpa using h_level_w₁ _ hg
        ne_zero := hψ_ne
        isEigenvector := fun j ↦ (hL _ h𝔑_star_w₀ _).trans (by rw [hχ, map_smul, hL_f])
        fixed := fun g ↦ ?_ }
    have h_fix : rightRegular ℂ _ _ (ofSplitPlace hw₁ g.val) f = f := by
      simpa using (mem_sphericalAt_iff hw₁).mp (h_eig _ hw₁ hw₁S hw₁S').left g
    exact (hL _ h𝔑_star_w₁ _).trans (by simp only [h_fix, hL_f, MonoidHom.one_apply, one_smul])
  -- `ω` is an algebraic Hecke character, and its base change is unramified at the safe places.
  obtain ⟨hω, h_unr⟩ := centralChar_mem_algHeckeChars_and_charUnramifiedAt h_neat.1 hψ_mem hψ_ne
    hψ_cen hξ_centre
  -- The eigenvalues `θ` of `ψ` are those of `f` twisted by `ω`.
  let θ (w : SafePlace D.level) (j : ℕ) : ℂ := t w j * (ω (uniformizerNorm w.val))⁻¹ ^ j
  have hθ (w : SafePlace D.level) (j : ℕ) :
      (rightRegular ..).asAlgebraHom (heckeSum _ ℂ w.val j) ψ = θ w j • ψ :=
    asAlgebraHom_heckeSum_eq_smul hψ_mem hψ_cen L hL ht_eig w j
  -- `J`: the jumps at `τ₀` shifted by `μ` if `τ₀` lies over `s₀`, and no condition otherwise.
  let J : Multiset ℤ :=
    ((jumps κ D.rank τ₀).map (· + (μ : ℤ))).filter fun _ ↦ τ₀.comp (algebraMap ..) = s₀
  have hJ (u : ℤ) (hu : u ∈ J) : 0 ≤ u ∧ OccursInWeight D.rank m.succ θ u.toNat := by
    obtain ⟨⟨z, hz, rfl⟩, hs₀⟩ : (∃ z ∈ jumps κ D.rank τ₀, z + (μ : ℤ) = u) ∧
        τ₀.comp (algebraMap (QuadField d) E) = s₀ := by simpa [J] using hu
    exact ⟨h_nonneg hs₀ hz, h_occurs hs₀ hz hv₀ (fun u hu h ↦ hΨ u hu (by rw [h, hv₀, hs₀])) h_neat
      ⟨hψ_mem, ⟨_, _, _, _, h_test⟩, hθ⟩⟩
  -- The cohomology of a PEL model for `D` gives a representation with the eigenvalues `θ`.
  have hv_safe : IsSafe D.level v := hF_good.left
  obtain ⟨ρ, hρ, hρ_sph⟩ := exists_padicRep_of_pel h_neat hD_β hD_good hv_safe m θ J
    (fun u hu ↦ (hJ u hu).1) fun h hh ↦ (hJ h hh).2
  -- Twisting by the base change of `ω` removes the shift `μ` and the factor `ω`.
  obtain ⟨ρ', hρ', h_twist⟩ := exists_twist_algHeckeChar (.baseChange ⟨_, hω⟩) μ hρ
  -- Almost all places of prime norm are safe; `hF_good` covers `v` and `w'`.
  have h_ev : ∀ᶠ w in (mostFrobenii E).map (·.place), IsSafe D.level w :=
    eventually_mostFrobenii (h_far w₁) fun y ⟨⟨_, _, hyd⟩, h_off⟩ ↦
      isSafe_of_notMem_image_below h𝔑_mem (isSplitPrimeToDisc_below_of_prime_norm y.prime_q hyd)
        h_off
  refine ⟨ρ', hρ', (Filter.eventually_sup.mpr ⟨h_ev, hF_good⟩).mono fun w hw A hA ↦ ?_⟩
  obtain ⟨-, -, hv_below⟩ := hv
  -- An embedding that induces the safe place `w` restricts to `s₀`.
  have h_s₀ (s : E →+* ℂ) (hs : inducedPrime s = w) : s.comp (algebraMap (QuadField d) E) = s₀ :=
    comp_algebraMap_eq_of_isSafe hw (h_good w hw).left hv_below hε hs
  obtain ⟨h_unr', h_jump, h_poly⟩ :=
    h_twist w (by simp +contextual [h_s₀, hμ, AlgHeckeChar.baseChange]) (h_unr w hw)
      (hρ_sph ⟨⟨w, hw.1.isSplit_of_below⟩, hw⟩) hA
  rw [ht_poly ⟨⟨w, hw.1.isSplit_of_below⟩, hw⟩, Fintype.card_fin, map_heckePoly]
  refine ⟨h_unr', h_jump.congr hA ?_, h_poly⟩
  -- At an embedding inducing `w` the type of the twist is `μ`, which cancels the shift in `J`.
  simp +contextual [J, h_s₀, hμ, hv₀, AlgHeckeChar.baseChange, apply_ite, algebraMap_toAlgebra,
    Pi.single_apply]
  grind

/-- A weak form of a case of the theorem on Galois representations attached to cohomological
cuspidal forms, in odd rank `a`. Let `f` be a form of weight `κ` on the definite unitary group,
spherical off `S` with Hecke polynomials `P` (`hP`), that transforms at a split place `w₀ ∈ S` by a
cuspidal type `χ` of the matrices `≡ 1` modulo `w₀` (`localCongruence (Fin a) w₀ 0`). Let `v`, the
place of `ε`, lie with its conjugate outside `S` and over the place of `QuadField d` below `w₀`, and
let `κ` have `a` free jumps `e i` at `ε` (`HasNoSmallRelations`). Then some continuous `r` of rank
`a` has characteristic polynomials `ιℓ (P w)` along the filter `mostFrobenii E` and satisfies
`IsSphericalAbove` with exactly the jumps of `κ` at a given place `w'` as in `hw'`, if `w'` and its
conjugate lie outside `S`. -/
lemma New.GaloisRep.exists_rep_of_cuspidal_type {ℓ : ℕ} {E : Type} {a d : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E]
    (ha : Odd a) {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ) {S : Finset (FinPlace E)}
    {P : FinPlace E → Polynomial ℂ} (hP : IsSphericalOff S f P) {w₀ v : FinPlace E} (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    {χ : localCongruence (Fin a) w₀ 0 →* ℂ}
    (hχ_type : IsCuspidalType (localCongruence (Fin a) w₀ 0) χ)
    (hχ : ∀ j : localCongruence (Fin a) w₀ 0,
      rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) κ.1 → ℂ)
        (ofSplitPlace hw₀_split.isSplit_of_below j.val) f = χ j • f)
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) {e : Fin a → ℤ}
    (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    (w' : FinPlace E) (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d))) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧
      -- (a) characteristic polynomials along the filter `mostFrobenii E`
      (∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = (P y.place).map ιℓ) ∧
      -- (b) local behaviour at `w'`
      (w' ∉ S ∧ star w' ∉ S → IsSphericalAbove r Eq (jumps κ a) w' ((P w').map ιℓ)) := by
  -- For each embedding `τ₀`, transfer `f` to a form `ψ` on the definite frames, realize its
  -- eigenvalues in the cohomology of a PEL model and twist: this gives a representation with the
  -- jumps at `τ₀` (`exists_padicRep_of_cuspidal_type_at_embedding`).
  -- `exists_galRep_charpoly_eq_of_forall_embedding` joins these, using the free jumps at `v`.
  have : NeZero a := .of_pos ha.pos
  have h_one :=
    exists_padicRep_of_cuspidal_type_at_embedding ha hf hP hS hw₀_split hχ_type hχ hv hε w' hw'
  obtain ⟨hf_ne, -, h_eig⟩ := hP
  have h_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ↑ℓ ∉ y.place.asIdeal ∧ ((P y.place).map (ιℓ : ℂ →+* PadicAlgCl ℓ)).IsMonicOfDegree a := by
    refine eventually_mostFrobenii (eventually_notMem_star_notMem ℓ S) fun y ⟨hyS, hyS', hyℓ⟩ ↦ ?_
    obtain ⟨h_deg, h_lead⟩ :=
      (h_eig _ (isSplit_of_q_prime y.prime_q) hyS hyS').isMonicOfDegree hf_ne
    exact ⟨hyℓ, by simp [h_deg], h_lead.map _⟩
  obtain ⟨r, hr, h_frob, -, h_w'⟩ :=
    exists_galRep_charpoly_eq_of_forall_embedding κ h_monic he_free he_jumps (by simp [hε]) h_one
  exact ⟨r, hr, h_frob, fun hS' ↦ h_w' ⟨rfl, hS'⟩⟩

end GrhPort0

-- Lib.GaloisRep.WeightCongruence
section GrhPort1

/-!
# ℓ-adic models of algebraic forms and congruences that change the weight

A prime `l` and an isomorphism `ιℓ` from `ℂ` to the algebraic closure of `ℚ_[l]` are fixed. Twisting
an algebraic modular form by its weight, evaluated at the components of `g` above `l`, gives its
`l`-adic model. An ultrametric Stone–Weierstrass theorem is proved. It shows that combinations of
matrix coefficients of free weights are uniformly dense among continuous `l`-adic functions that
factor through general linear groups over one finite extension of `ℚ_[l]`.

## Main definitions and results

* `New.padicComponents`: the continuous homomorphism sending `g` to its components at the places
  above `l` induced by the embeddings `New.weightEmbedding`, one for each infinite place.
* `New.padicModel`: the `ιℓ`-semilinear map `f ↦ (g ↦ M ρ_κ'(z g)⁻¹ ιℓ(f g))`, where `ρ` is
  `New.weylRep` and `z` is `New.padicComponents`.
* `New.stoneWeierstrass_ultrametric`: a function that agrees with an element of `N` on each fibre of
  the family of all multipliers lies in the closure of `N`.
* `New.mem_uniformClosure_weylRep_coeff`: a continuous function that factors through
  `z : X → ∏ GL_N(k)`, whose entries lie in one finite extension of `ℚ_[l]`, is a uniform limit
  (`New.uniformClosure`) of combinations of matrix coefficients of free weights.
* `New.GaloisRep.exists_padicModel_hecke_contraction`: a Hecke operator at a split place, acting on
  `l`-adic functions without increasing the sup norm. It acts on the model of an eigenform by a
  fixed multiple of a coefficient of the Hecke polynomial.
* `New.padicModel_mem_uniformClosure`: the model of a form `f` is a uniform limit from the span of
  models of forms of level `K` and character `θ` whose weights are free (`New.HasNoSmallRelations`)
  at a chosen set `T` of places, if the elements of `K` trivial over `T` fix `f` and have `θ = 1`.

Notions from other files:
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Weight`: for `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ; its rows and columns are indexed by
  `WeylIndex`/`WeylIndexFamily`, the coordinates of vectors of weight κ.
* `New.HasHeckePolyAt`: At the split place w, f is fixed by K_w, each Hecke operator T_{w,j} acts on
  f by a scalar t_j, and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}.
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄.

## Relation to the literature

Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The result
concerns scalar-valued functions on a compact space over an ultrametric normed field. A continuous
function that agrees with some member of a subspace on each level set of the subspace's multipliers
lies in the closure of that subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass theorem in
fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued Functions
(1977) and Topics in Functional Analysis over Valued Division Rings (1982).

Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
different weight gaps at some embeddings and a prescribed character on the level, such as a wild
type. No completed cohomology or congruences modulo powers of l are used. Source: M. Emerton, V.
Paškūnas, On the density of supercuspidal points of fixed regular weight, J. Éc. polytech. Math. 7
(2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and supercuspidal
representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).
-/

noncomputable section

/-!
## The ℓ-adic model of an algebraic form

* `New.comp_weightRep_eq_weylRep_mulVec`: on a rational point the weight acts, after `ιℓ`, through
  `New.padicComponents`.
-/

section EllAdicModel

open Matrix RingHomClass IntermediateField

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {l : ℕ} [Fact l.Prime] [PadicIso l] (κ κ' : Weight E)

/-- The homomorphism sending g to the family, over infinite places v, of its component at the place
induced by x ↦ ιΦ_v(x̄) (`New.weightEmbedding`; Φ_v is the embedding of the CM type at v, x̄ the
complex conjugate of x), read in GL_n(Q̄_l). -/
@[simps! -isSimp toFun]
def padicComponents : Gf E n →ₜ* NumberField.InfinitePlace E → GL n (PadicAlgCl l) where
  toMonoidHom := MonoidHom.pi fun v ↦
    (GeneralLinearGroup.map
        (exists_placeOfEmb_extension (weightEmbedding (toRingHom ιℓ) v)).choose).comp
      (Gf.atPlace (placeOfEmb (weightEmbedding (toRingHom ιℓ) v)))
  continuous_toFun := continuous_pi fun v ↦ (continuous_adeleExtension
    (weightEmbedding (toRingHom ιℓ) v)).generalLinearGroup_map.continuousOn.domRestrict

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The ι-semilinear map sending f to the l-adic function g ↦ M ρ_{κ'}(z(g))⁻¹ ι(f(g)), with
z = `New.padicComponents`, viewed as a function of g and a coordinate. -/
def padicModel (M : Matrix (WeylIndex n κ.1) (WeylIndexFamily (fun _ ↦ n) κ'.1) (PadicAlgCl l)) :
    (Gf E n → WeylIndexFamily (fun _ ↦ n) κ'.1 → ℂ) →ₛₗ[toRingHom ιℓ]
      Gf E n × WeylIndex n κ.1 → PadicAlgCl l where
  toFun f x := (M *ᵥ weylRep κ'.1 κ'.2 (padicComponents x.1)⁻¹ *ᵥ ιℓ ∘ f x.1) x.2
  map_add' f g := funext fun x ↦ by
    have h_add : ιℓ ∘ (f + g) x.1 = ιℓ ∘ f x.1 + ιℓ ∘ g x.1 := funext fun i ↦ map_add ιℓ _ _
    simp [mulVec_add]
  map_smul' c f := funext fun x ↦ by
    have h_smul : ιℓ ∘ (c • f) x.1 = ιℓ c • ιℓ ∘ f x.1 := funext fun i ↦ map_mul ιℓ c (f x.1 i)
    rw [h_smul, mulVec_smul, mulVec_smul]
    rfl

/-- For a rational point `γ`, applying `ιℓ` turns the action of `γ` on vectors of weight `κ` into
multiplication by the matrix `weylRep` at `padicComponents` of the finite adelic image of `γ`. -/
lemma comp_weightRep_eq_weylRep_mulVec (γ : U (stdSpace E n).J) (x : WeylIndex n κ.1 → ℂ) :
    ιℓ ∘ (stdSpace E n).weightRep κ.1 κ.2 γ x =
      weylRep κ.1 κ.2 (padicComponents (stdEmbFin γ)) *ᵥ ιℓ ∘ x := by
  -- At a rational point `γ`, the component `v` of `padicComponents` is the image of `γ` under
  -- `weightEmbedding ιℓ v`.
  have h_comp : padicComponents (stdEmbFin γ) =
      fun v ↦ GeneralLinearGroup.map (weightEmbedding (toRingHom ιℓ) v) γ := by
    ext
    -- `using!` is needed: the component is `adeleExtension` only after unfolding the chosen
    -- extension of the place, which plain `simpa` does not do
    simpa [padicComponents_toFun, Gf.atPlace] using! adeleExtension_algebraMap ..
  rw [h_comp]
  exact map_weightRep (toRingHom ιℓ) ..

/-- The values `ιℓ (f g i)` of an algebraic form `f` of weight `κ` all lie in one finite extension
`L` of `ℚ_[l]` inside its algebraic closure. -/
lemma exists_padic_field_of_form_values {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ}
    (hf : f ∈ (stdSpace E n).forms κ) :
    ∃ L : IntermediateField ℚ_[l] (PadicAlgCl l),
      Module.Finite ℚ_[l] L ∧ ∀ (g : Gf E n) (i : WeylIndex n κ.1), ιℓ (f g i) ∈ L := by
  -- `L` is generated by the images of `E` and the values of `f` at representatives of the finitely
  -- many classes at the level `K`, which fixes `f`.
  obtain ⟨hf_open, hf_equiv⟩ := hf
  let K : Subgroup (Gf E n) := stdLevel E n ⊓ rightStabilizer f
  have hK_level : IsLevel K := ⟨inf_le_left, isOpen_stdLevel.inter hf_open⟩
  let L : IntermediateField ℚ_[l] (PadicAlgCl l) :=
    adjoin ℚ_[l]
      ((⋃ v, .range (weightEmbedding (E := E) ιℓ v)) ∪ ⋃ c : StdClasses K, .range (ιℓ ∘ f c.out))
  refine ⟨L, ?_, fun g i ↦ ?_⟩
  · unfold L
    rw [adjoin_union, adjoin_iUnion]
    -- Each image of `E`, and each finite set of algebraic elements, generates a finite extension
    -- (both are instances).
    apply finiteDimensional_sup
  · have h_emb (v : NumberField.InfinitePlace E) (x : E) : weightEmbedding ιℓ v x ∈ L :=
      subset_adjoin _ _ (.inl (Set.mem_iUnion.mpr ⟨v, x, rfl⟩))
    have h_rep (c : StdClasses K) (j : WeylIndex n κ.1) : ιℓ (f c.out j) ∈ L :=
      subset_adjoin _ _ (.inr (Set.mem_iUnion.mpr ⟨c, j, rfl⟩))
    -- Write `g = γ c k`; `k` fixes `f` and `γ` acts by a matrix with entries in `ιℓ⁻¹ L`.
    obtain ⟨c, γ, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin K (fun c ↦ c.out_eq) g
    obtain ⟨-, hk_stab⟩ := Subgroup.mem_inf.mp k.property
    rw [mem_rightStabilizer.mp hk_stab, hf_equiv, stdSpace_weightRep_apply]
    refine (L.toSubring.comap ιℓ.toRingHom).sum_mem fun j _ ↦
      mul_mem (weylRep_entry_mem _ ?_ ..) (h_rep c j)
    simpa [mem_intGL, ← map_inv] using fun v ↦ ⟨fun _ _ ↦ h_emb v _, fun _ _ ↦ h_emb v _⟩

end New

end EllAdicModel

/-!
## Density of matrix coefficients of weights

A Stone–Weierstrass theorem over an ultrametric field `k`, applied to matrix coefficients of general
linear groups. For a submodule `N` of `C(X, k)`, `N / N` is the set of its multipliers.
-/

section FreeWeightDensity

open Module Finset IsUltrametricDist Matrix MvPolynomial Submodule Fintype ContinuousMap

variable {X k : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [NormedField k]
  [IsUltrametricDist k]

/-- An ultrametric Stone–Weierstrass theorem. Suppose that for each point `a` some `d ∈ N` equals
`φ` at all points where every multiplier `u ∈ N / N` takes the same value as at `a`. Then `φ` lies
in the closure of `N`. -/
lemma New.stoneWeierstrass_ultrametric (N : Submodule k C(X, k)) (φ : C(X, k))
    (h_fibre : ∀ a : X, ∃ d ∈ N, ∀ x : X, (∀ u ∈ N / N, u x = u a) → φ x = d x) :
    ∀ ε > (0 : ℝ), ∃ g ∈ N, ‖φ - g‖ ≤ ε := by
  -- Suppose `φ` is at distance more than `ε` from every element of `N`. A maximal ideal `m` of the
  -- ring of bounded multipliers cuts out a set `Z` on which all multipliers are constant, so some
  -- `d ∈ N` agrees with `φ` on `Z`, and a multiplier outside `m` makes `φ - d` small everywhere.
  by_contra! ⟨ε, hε, h_far⟩
  -- `B` is the ring of the multipliers of norm at most one.
  let A : Subalgebra k C(X, k) := (N / N).toSubalgebra (by simp) fun x y hx hy z hz ↦ by
    simpa [mul_assoc] using hx _ (hy _ hz)
  let B := A.toSubring ⊓ {closedBall_openAddSubgroup _ one_pos, Submonoid.unitClosedBall _ with}
  have norm_le_one (c : B) : ‖(c : C(X, k))‖ ≤ 1 := mem_closedBall_zero_iff.mp c.property.2
  have mul_mem_N (c : B) {d : C(X, k)} (hd : d ∈ N) : (c : C(X, k)) * d ∈ N := c.property.1 d hd
  -- The `w` with `w * φ` within `ε` of `N` form a proper ideal of `B`; a maximal ideal holds it.
  obtain ⟨m, _, h_near⟩ : ∃ m : Ideal B, m.IsMaximal ∧
      ∀ w : B, ∀ g ∈ N, ‖w.1 * φ - g‖ ≤ ε → w ∈ m := by
    let N' : Submodule B C(X, k) :=
      { N.toAddSubmonoid with smul_mem' := fun c _ hd ↦ mul_mem_N c hd }
    let ball : Submodule B C(X, k) := ⟨(closedBall_openAddSubgroup _ hε).1.1,
      fun c _ ↦ by simpa using! norm_mul_le_of_le (norm_le_one c)⟩
    -- `1` is not in it, as `φ` is far from `N`
    have h_ne_top : (N' ⊔ ball).comap (LinearMap.toSpanSingleton B C(X, k) φ) ≠ ⊤ := by
      simpa [N', ball, Ideal.eq_top_iff_one, Submodule.mem_sup, ← eq_sub_iff_add_eq',
        closedBall_openAddSubgroup] using h_far
    obtain ⟨m, hm, h_le⟩ := Ideal.exists_le_maximal _ h_ne_top
    exact ⟨m, hm, fun w g hg h ↦
      h_le (mem_sup.2 ⟨g, hg, _, by simpa [ball] using! h, add_sub_cancel ..⟩)⟩
  let P := m.primeCompl
  have : Nonempty P := ⟨1⟩
  let Z : Set X := {x | ∀ f : P, 1 ≤ ‖(f : C(X, k)) x‖}
  -- By compactness, a bound for `g` on `Z` holds for `f * g` everywhere, for some `f ∉ m`.
  have h_small (g : C(X, k)) {r : ℝ} (hr : 0 < r) (hg : ∀ x ∈ Z, ‖g x‖ ≤ r) :
      ∃ f : P, ‖(f : C(X, k)) * g‖ ≤ r := by
    let U (f : P) : Set X := ((f : C(X, k)) * g) ⁻¹' Metric.closedBall 0 r
    have h_cover (x : X) : ∃ f : P, x ∈ U f := by
      by_cases hx : x ∈ Z
      · exact ⟨1, by simpa [U] using hg x hx⟩
      -- Off `Z` some `f` has size less than one, and a power of it serves.
      obtain ⟨f, hf⟩ : ∃ f : P, ‖(f : C(X, k)) x‖ < 1 := by simpa [Z] using hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / (‖g x‖ + 1) by positivity) hf
      use f ^ n
      suffices h_le : ‖(f : C(X, k)) x‖ ^ n * ‖g x‖ ≤ r by simpa [U] using h_le
      calc ‖(f : C(X, k)) x‖ ^ n * ‖g x‖ ≤ r / (‖g x‖ + 1) * ‖g x‖ := by grw [hn]
        _ ≤ r := by simp [field]
    have h_mono (e f : P) : U f ⊆ U (e * f) := fun x hx ↦ by
      simp [U, mul_assoc] at hx ⊢
      grw [norm_coe_le_norm, norm_le_one, one_mul, hx]
    have h_open (f : P) : IsOpen (U f) :=
      (isOpen_closedBall 0 hr.ne').preimage ((f : C(X, k)) * g).continuous
    have h_directed : Directed (· ⊆ ·) U := fun e f ↦
      ⟨e * f, by simpa [mul_comm] using h_mono f e, h_mono e f⟩
    obtain ⟨f, hf⟩ : ∃ f : P, Set.univ ⊆ U f := isCompact_univ.elim_directed_cover U h_open
      (fun x _ ↦ Set.mem_iUnion.2 (h_cover x)) h_directed
    exact ⟨f, by simpa [U, norm_le, hr.le, Set.subset_def] using hf⟩
  have h_const (u : C(X, k)) (hu : u ∈ N / N) (x : X) (hx : x ∈ Z) (a : X) (ha : a ∈ Z) :
      u x = u a := by
    -- On `Z`, `v` vanishes at `a` and is largest at some `y`. Suppose `v y ≠ 0`.
    let v : C(X, k) := u - .const X (u a)
    have hZ : IsClosed Z := isClosed_le (f := 1) (g := fun x (f : P) ↦ ‖(f : C(X, k)) x‖)
      (by fun_prop) (by fun_prop)
    obtain ⟨y, hy, h_max⟩ : ∃ y ∈ Z, IsMaxOn (fun x : X ↦ ‖v x‖) Z y :=
      hZ.isCompact.exists_isMaxOn ⟨x, hx⟩ (by fun_prop)
    refine eq_of_norm_sub_le_zero ((h_max hx).trans (not_lt.1 fun h_pos ↦ ?_))
    obtain ⟨f, hf⟩ := h_small v h_pos h_max
    -- `w = f * v / v y` vanishes at `a` and `f - w` at `y`, so both lie in `m`, while `f` does not.
    let w : B := ⟨(v y)⁻¹ • (f * v),
      A.smul_mem (mul_mem f.1.2.1 (sub_mem hu (algebraMap_mem ..))) _, by
        simpa [norm_smul, field, closedBall_openAddSubgroup]⟩
    have w_mem : w ∈ m := by_contra fun hw ↦ (ha ⟨w, hw⟩).not_gt (by simp [w, v])
    have diff_mem : f - w ∈ m := by_contra fun hw ↦
      (hy ⟨_, hw⟩).not_gt (by simp [w, mul_comm, norm_pos_iff.1 h_pos])
    exact f.property ((m.sub_mem_iff_left w_mem).mp diff_mem)
  -- Take `d` for a point of `Z` (any point if `Z` is empty).
  obtain ⟨d, hd, hφd⟩ := h_fibre (Classical.epsilon fun x ↦ x ∈ Z)
  -- On `Z` all multipliers are constant, so `φ = d` there.
  have h_bound : ∀ x ∈ Z, ‖(φ - d) x‖ ≤ ε := fun x hx ↦ by
    simp [hφd x fun u hu ↦ h_const u hu x hx _ (Classical.epsilon_spec ⟨x, hx⟩), hε.le]
  obtain ⟨f, hf⟩ := h_small (φ - d) hε h_bound
  have h_near_f : ‖(f : C(X, k)) * φ - (f : C(X, k)) * d‖ ≤ ε := by rwa [← mul_sub]
  exact f.property (h_near f _ (mul_mem_N f hd) h_near_f)

/-- An algebraically closed extension of `ℚ_[l]` has infinite degree over every finite extension. -/
lemma New.natCast_le_rank_of_isAlgClosed {l : ℕ} [Fact l.Prime] {K : Type*} [Field K]
    [Algebra ℚ_[l] K] [IsAlgClosed K] (L : IntermediateField ℚ_[l] K) [Module.Finite ℚ_[l] L]
    (N : ℕ) : N ≤ Module.rank L K := by
  by_contra! rank_lt
  have : Module.Finite L K :=
    rank_lt_aleph0_iff.mp (rank_lt.trans (Cardinal.natCast_lt_aleph0 (n := N)))
  have : Module.Finite ℚ_[l] K := .trans L K
  -- With `n` the degree, take an `(n + 1)`-th root `β` of `l`. The valuations of the norms give
  -- `(n + 1) ∣ n`.
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (l : K) (finrank ℚ_[l] K).succ_pos
  have val_eq : (finrank ℚ_[l] K + 1) * (Algebra.norm ℚ_[l] β).valuation = finrank ℚ_[l] K := by
    simpa [Algebra.norm_natCast] using congrArg (fun x ↦ (Algebra.norm ℚ_[l] x).valuation) hβ
  have h_le : (finrank ℚ_[l] K + 1 : ℤ) ≤ finrank ℚ_[l] K :=
    Int.le_of_dvd (mod_cast finrank_pos) ⟨_, val_eq.symm⟩
  lia

/-- Natural numbers `y 0, …, y (n - 1)` in which each `y j` is below `y i / (n + 1) ^ 2` for all
`i < j` give free integers `-y i` (`New.HasNoSmallRelations`: a short sum of them, with its number
of terms, determines how often each occurs). -/
lemma New.hasNoSmallRelations_of_lacunary {n : ℕ} (y : Fin n → ℕ)
    (h_gap : ∀ i : Fin n, ∀ j > i, y j < y i / (n + 1) ^ 2) :
    HasNoSmallRelations fun i : Fin n ↦ -(y i : ℤ) := by
  -- On the vectors `α` of a fixed total `d ≤ (n + 1) ^ 2`, the sum `∑ i, α i * y i` is strictly
  -- increasing for the lexicographic order.
  refine fun d hd ↦ StrictAntiOn.injOn (α := Lex _) ?_
  rintro (α : Fin n →₀ ℕ) (hα : Finsupp.degree α = d) (β : Fin n →₀ ℕ) (hβ : Finsupp.degree β = d)
    (⟨j, h_eq, h_lt⟩ : α.Lex _ _ β)
  -- Compare term by term: `α i = β i` for `i < j`, at `i = j` we gain `y j + 1`, and for `j < i`
  -- each of the `α i` summands `y i + 1` is at most `y j / (n + 1) ^ 2`.
  have h_term (i : Fin n) : α i * y i + α i + (if i = j then y j + 1 else 0) ≤
      β i * y i + β i + α i * (y j / (n + 1) ^ 2) := by
    rcases lt_trichotomy i j with hij | hij_eq | hji
    · rw [h_eq i hij, ite_eq_right (ne_of_lt hij)]
      omega
    · rw [hij_eq, ite_eq_left rfl]
      have h1 : α j + 1 ≤ β j := h_lt
      calc α j * y j + α j + (y j + 1) = (α j + 1) * (y j + 1) := by ring
        _ ≤ β j * (y j + 1) := mul_le_mul_left h1 (y j + 1)
        _ = β j * y j + β j := by ring
        _ ≤ β j * y j + β j + α j * (y j / (n + 1) ^ 2) := by omega
    · rw [ite_eq_right (ne_of_lt hji).symm]
      have h1 : y i + 1 ≤ y j / (n + 1) ^ 2 := by have := h_gap j i hji; omega
      calc α i * y i + α i + 0 = α i * (y i + 1) := by ring
        _ ≤ α i * (y j / (n + 1) ^ 2) := Nat.mul_le_mul_left (α i) h1
        _ ≤ β i * y i + β i + α i * (y j / (n + 1) ^ 2) := by omega
  have h_sum : ∑ i : Fin n, α i * y i + d + (y j + 1) ≤
      ∑ i : Fin n, β i * y i + d + d * (y j / (n + 1) ^ 2) := by
    have hα_sum : ∑ i, α i = d := by simpa [Finsupp.degree_eq_sum] using hα
    have hβ_sum : ∑ i, β i = d := by simpa [Finsupp.degree_eq_sum] using hβ
    simpa [← sum_mul, hα_sum, hβ_sum, sum_add_distrib] using sum_mono h_term
  -- The loss is at most `y j`, since `d ≤ (n + 1) ^ 2`.
  have h_loss : d * (y j / (n + 1) ^ 2) ≤ y j := by grw [hd, Nat.mul_div_le]
  simpa [Finsupp.weight_eq_sum] using
    Int.ofNat_lt.mpr (show ∑ i, α i * y i < ∑ i, β i * y i by lia)

/-- Column multiplicities `κ h` that equal `(N + 1) ^ (4 * (N - h))` for `h ≥ 2` and are at least
that for `h = 1` give a weight whose shifted entries `-∑_{j < h < N} (κ h + 1)`, `j < N`, are free
(`New.HasNoSmallRelations`). -/
lemma New.hasNoSmallRelations_of_rapid_decrease {N : ℕ} {κ : ℕ → ℕ}
    (hκ_one : (N + 1) ^ (4 * (N - 1)) ≤ κ 1)
    (hκ : ∀ h ≥ (2 : ℕ), κ h = (N + 1) ^ (4 * (N - h))) :
    HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Ioo (j : ℕ) N, (κ h + 1) := by
  let y (j : Fin N) : ℕ := ∑ h ∈ Ioo j.val N, (κ h + 1)
  refine hasNoSmallRelations_of_lacunary y fun i j hij ↦ ?_
  -- The sum `y j` has at most `N` terms, all small against the term `κ j` of `y i`.
  have term_le (a : ℕ) (ha : a ∈ Ioo j.val N) : κ a + 1 ≤ (N + 1) ^ (4 * (N - j) - 3) := by
    rw [hκ a (by grind), Nat.succ_le_iff]
    gcongr <;> grind -- `1 < N + 1` as there is a `j : Fin N`, and `j < a`
  calc
    y j < (N + 1) * (N + 1) ^ (4 * (N - j) - 3) :=
      (sum_le_card_nsmul _ _ _ term_le).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by grind [Nat.card_Ioo]) (by simp))
    _ = (N + 1) ^ (4 * (N - j)) / (N + 1) ^ 2 := by
      rw [Nat.pow_div (by grind) (by simp), ← pow_succ']
      grind
    _ ≤ (κ j + 1) / (N + 1) ^ 2 := Nat.div_le_div_right (by grind)
    _ ≤ y i / (N + 1) ^ 2 :=
      Nat.div_le_div_right (single_le_sum (f := fun h ↦ κ h + 1) (by simp) (by grind))

/-- Let `k` be an algebraically closed ultrametric normed field over `ℚ_[l]`, `X` compact, and `z` a
continuous family, over a finite set `Φ`, of invertible `N × N` matrices with entries in one finite
extension `L` of `ℚ_[l]`. A continuous `φ` factoring through `z` is a uniform limit of sums of
matrix coefficients `γ ↦ β ⬝ᵥ weylRep κ e (z γ) *ᵥ ξ` (any `e`) of weights `(κ, e)` satisfying a
freeness condition at every `τ`. The condition is that the integers
`e_j = -∑_{j < h < N} (κ τ h + 1)`, `j < N`, have no small relations (`New.HasNoSmallRelations`): if
`α`, `β` are vectors of natural numbers with `∑ α j = ∑ β j ≤ (N + 1) ^ 2` and
`∑ α j e_j = ∑ β j e_j`, then `α = β` (these `e_j`, `α`, `β` are not the `e`, `β` of the matrix
coefficients). -/
lemma New.mem_uniformClosure_weylRep_coeff {l N : ℕ} {Φ : Type} [Fact l.Prime] [Algebra ℚ_[l] k]
    [IsAlgClosed k] [Fintype Φ] [DecidableEq Φ] (z : C(X, Φ → GL (Fin N) k))
    (L : IntermediateField ℚ_[l] k) [Module.Finite ℚ_[l] L]
    (hL : ∀ (γ : X) (τ : Φ) (i j : Fin N), z γ τ i j ∈ L) {φ : X → k} (hφ : Continuous φ)
    (h_factors : φ.FactorsThrough z) :
    φ ∈ uniformClosure
        {ψ : X → k |
          ∃ (κ : Φ → ℕ → ℕ) (e : Φ → ℤ), ∃ β ξ : WeylIndex (Fin N) κ → k,
            (∀ τ : Φ, HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Ioo ↑j N, (κ τ h + 1)) ∧
            ψ = fun γ : X ↦ β ⬝ᵥ weylRep κ e (z γ) *ᵥ ξ} := by
  -- Evaluate semi-invariant polynomials `F` at `z γ * y` for a fixed triangular `y`. The functions
  -- so obtained from the weights `κ d` span a space `S` of matrix coefficients. The first-column
  -- entries multiply `S` into itself and determine `z γ`, so `stoneWeierstrass_ultrametric`
  -- applies.
  obtain ⟨v, hv⟩ : ∃ v : Fin N → k, LinearIndependent L v :=
    exists_linearIndependent_of_le_rank (natCast_le_rank_of_isAlgClosed L N)
  let y (x : (Σ _ : Φ, Fin N) × ℕ) : k := if x.2 ≤ x.1.2 then v x.1.2 else 0
  let κ (d : Φ → ℕ) (τ : Φ) (h : ℕ) : ℕ := (N + 1) ^ (4 * (N - h)) + if h = 1 then d τ else 0
  let E (F : MatrixPoly (Σ _ : Φ, Fin N) k) : C(X, k) :=
    ⟨fun γ ↦ (rowSubst (fun τ ↦ (z γ τ).1) F).eval y, by
      simp [rowSubst, eval₂_eq, hom_bind₁]
      fun_prop⟩
  let S : Submodule k C(X, k) :=
    span k {E F | (d) (F ∈ nabla k Sigma.fst (diagramWeight (fun _ ↦ N + 1) (κ d)))}
  -- Multiplying by a variable of the first column raises `d τ` by one.
  have h_mul (τ : Φ) (a : Fin N) : E (.X (⟨τ, a⟩, 0)) ∈ S / S := by
    refine mapsTo_span (f := .mulLeft ..) ?_
    rintro _ ⟨d, F, hF, rfl⟩
    refine ⟨d + Pi.single τ 1, minor k ![⟨τ, a⟩] * F, ?_, ext (by simp [E, minor])⟩
    -- the minor adds one box in column `τ` of height one, which is `κ (d + Pi.single τ 1)`
    have h_weight : diagramWeight (fun _ ↦ N + 1) (κ (d + Pi.single τ 1)) =
        (∑ i ∈ range 1, Finsupp.single ((![⟨τ, a⟩] 0 : Σ _ : Φ, Fin N).fst, i) 1) +
          diagramWeight (fun _ ↦ N + 1) (κ d) := by
      ext ⟨σ, i⟩
      simp [diagramWeight_apply, κ, Pi.single_apply, sum_add_distrib]
      grind [a.isLt]
    rw [h_weight]
    exact SetLike.mul_mem_graded (minor_mem_nabla (Fin.forall_fin_one.2 rfl)) hF
  -- That multiplier is `∑ b, z γ τ a b * v b` at `γ`, and `v` is independent over `L`.
  have z_eq (γ δ : X) (h : ∀ u ∈ S / S, u δ = u γ) : z δ = z γ := by
    ext τ a b
    -- the multiplier of `h_mul τ a` takes the value `∑ b, z γ τ a b * v b` at `γ`
    have h_sum_L : ∑ b, (⟨_, hL δ τ a b⟩ : L) • v b = ∑ b, (⟨_, hL γ τ a b⟩ : L) • v b := by
      simpa [E, rowSubst, y, Algebra.smul_def] using h _ (h_mul τ a)
    exact Subtype.mk.inj (linearIndependent_iffₛ.mp hv _ _ h_sum_L b)
  -- The product `w` of leading minors does not vanish at `y`. Translating it by `(z γ)⁻¹` and
  -- scaling gives an element of `S` equal to `φ` on the fibre of `z` through `γ`.
  let w : MatrixPoly (Σ _ : Φ, Fin N) k :=
    ∏ τ, tableauPoly (N := N + 1) (k := κ 0 τ) k (Sigma.mk τ) fun h _ ↦ Fin.castLE h.is_le
  have w_ne : w.eval y ≠ 0 := by
    simp [w, y, tableauPoly, prod_eq_zero_iff, BlockTriangular, hv.ne_zero,
      det_of_isLowerTriangular, minor, RingHom.map_det]
  have h_local (γ : X) : ∃ b ∈ S, ∀ δ : X, (∀ u ∈ S / S, u δ = u γ) → φ δ = b δ := by
    refine ⟨E ((φ γ / w.eval y) • rowSubst (fun τ ↦ (z γ τ).1⁻¹) w), subset_span
      ⟨0, _, smul_mem _ _ (rowSubst_mem_nabla _ prod_tableauPoly_mem_nabla), rfl⟩, fun δ h ↦ ?_⟩
    simp [E, z_eq γ δ h, h_factors (z_eq γ δ h), rowSubst_rowSubst, w_ne]
  refine mem_uniformClosure.2 fun ε hε ↦ ?_
  obtain ⟨g, hg, h_near⟩ := stoneWeierstrass_ultrametric S ⟨φ, hφ⟩ h_local ε hε
  refine ⟨g, mapsTo_span (f := coeFnLinearMap k) ?_ hg, (norm_le _ hε.le).mp h_near⟩
  -- Each generator is a matrix coefficient: expand `F` in the family `b` of the basis products of
  -- minors times the power of the determinant that the columns of height `N` contribute.
  rintro _ ⟨d, F, hF, rfl⟩
  let b (i : WeylIndex (Fin N) (κ d)) :=
    nablaBasis k _ (κ d) i * detPow k (fun _ ↦ Fin N) fun τ ↦ κ d τ N
  obtain ⟨β, hβ⟩ : F ∈ (Fintype.linearCombination k b).range :=
    nabla_le_span_nablaBasis_mul_detPow _
      (by simpa [diagramWeight, sum_range_succ, sum_add_distrib] using hF)
  refine ⟨κ d, fun τ ↦ κ d τ N, β, fun i ↦ (b i).eval y,
    fun τ ↦ hasNoSmallRelations_of_rapid_decrease (by simp [κ]) (by grind), funext ?_⟩
  -- Substituting `z γ` acts on the family `b` by the matrix
  -- `weylRep (κ d) (fun τ ↦ κ d τ N) (z γ)`.
  simp [E, b, ← hβ, weylRep, mulVec, dotProduct, mul_sum, Units.smul_def, sum_mul, mul_assoc,
    linearCombination_apply]

end FreeWeightDensity

/-! ## Approximation by forms with weights free at chosen places -/

section WeightCongruence

open NumberField IsCMField Matrix Kronecker
  Set Submodule IsUltrametricDist Finset RingHom

namespace New

variable {E : Type} [Field E] [CMType E]
  {N l : ℕ} [Fact l.Prime] [PadicIso l]
  (κ : Weight E) (w : FinPlace E) (hw : star w ≠ w) (g : GL (Fin N) (LocField w))

/-- The statement that the finite place `u` of E induced by the l-adic embedding x ↦ ιΦ_v(x̄)
attached to the infinite place `v` (`New.weightEmbedding`) is w or its conjugate w̄. -/
def InducesPlacePair (v : InfinitePlace E) : Prop :=
  let u : FinPlace E := placeOfEmb (weightEmbedding ιℓ.toRingHom v)
  u = star w ∨ u = w

/-- An embedding of `E` that induces the place `w` lies over an infinite place inducing `w` or its
conjugate. -/
lemma inducesPlacePair_mk (σ : E →+* ℂ) (h : inducedPrime σ = w) :
    InducesPlacePair w (InfinitePlace.mk σ) := by
  -- `σ` is the embedding of the CM type at its place, or the conjugate of that embedding.
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · -- the place of `ιℓ ∘ Φ ∘ conj` is the conjugate of the place of `ιℓ ∘ σ`, which is `w`
    left
    show placeOfEmb (weightEmbedding ιℓ.toRingHom (InfinitePlace.mk σ)) = star w
    rw [weightEmbedding, placeOfEmb_comp_star, hσ, ← h]
  · -- `ιℓ ∘ Φ ∘ conj` is `ιℓ ∘ star Φ`, and `star Φ = σ` induces `w`
    right
    show placeOfEmb (weightEmbedding ιℓ.toRingHom (InfinitePlace.mk σ)) = w
    -- elaborator: `isConj_complexConj` is stated with `complexConj E`, which matches
    -- `starRingEnd E` only up to unfolding, hence `erw`
    erw [weightEmbedding, comp_assoc, ← isConj_complexConj]
    exact (congrArg inducedPrime hσ).trans h

/-- An element supported at `w` and its conjugate has component `1` over `τ`, unless `w` lies above
`l` and `τ` induces `w` or its conjugate. -/
lemma padicComponents_ofSplitPlace {τ : InfinitePlace E}
    (h_not_induces : ↑l ∈ w.asIdeal → ¬InducesPlacePair w τ) :
    padicComponents (ofSplitPlace hw g) τ = 1 := by
  -- The place `u` induced by `τ` contains `l`; so by hypothesis it is neither `w` nor `star w`.
  let u : FinPlace E := placeOfEmb (weightEmbedding ιℓ.toRingHom τ)
  have hl : ↑l ∈ u.asIdeal := natCast_mem_placeOfEmb _
  have h_not : ¬(u = star w ∨ u = w) := by
    intro h_ind
    -- `w` or its conjugate is `u`, so `w` contains `l` too
    have hl_w : ↑l ∈ w.asIdeal := by
      obtain h_eq | h_eq := h_ind <;> simpa [h_eq] using hl
    exact h_not_induces hl_w h_ind
  have h_ne : u ≠ w := fun h_eq ↦ h_not (.inr h_eq)
  have h_star_ne : star u ≠ w := fun h_eq ↦ h_not (.inl (by rw [← h_eq, star_star]))
  have h_one : (ofSplitPlace hw g).atPlace u = 1 := atPlace_ofSplitPlace_of_ne hw g h_ne h_star_ne
  -- `erw` is needed, as the component is the one at `u` only after unfolding `padicComponents`
  erw [padicComponents_toFun, h_one, map_one]

/-- If `v` induces `w` or its conjugate and the component of `g` over `v` is `1`, then `g` is `1`
at `w`. -/
lemma InducesPlacePair.atPlace_eq_one {v : InfinitePlace E} {g : Gf E (Fin N)}
    (h : InducesPlacePair w v) (hg : padicComponents (n := Fin N) g v = 1) :
    g.atPlace w = 1 := by
  -- The embedding of the completion is injective, so `g` is `1` at the place induced by `v`;
  -- that place is `star w` or `w`, and `g` is `1` at `star w` only if it is `1` at `w`.
  have h_at : g.atPlace (placeOfEmb (weightEmbedding ιℓ.toRingHom v)) = 1 :=
    (map_eq_one_iff _ (Units.map_injective (map_injective (RingHom.injective _)))).mp hg
  obtain h_eq | h_eq := h
  · rwa [h_eq, Gf.atPlace_star_eq_one_iff] at h_at
  · rwa [h_eq] at h_at

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- For a place `w` distinct from its conjugate and an index `j` there are a scalar `a ≠ 0`, with
(a) `a = -1` when `w` does not contain `l`, and a linear operator `T` on `l`-adic functions such
that: (b) `T` does not increase sup norms; (c) `T F = (a * ιℓ (P.coeff j)) • F` for the model
`F = padicModel κ κ' M f` if `f` has Hecke polynomial `P` at `w` and `M` intertwines weights `κ'`
and `κ` (`κ.1`: column heights) on the elements supported at `w` and its conjugate. -/
lemma GaloisRep.exists_padicModel_hecke_contraction (j : ℕ) :
    ∃ a ≠ (0 : PadicAlgCl l),
      -- (a) the normalizing constant is `-1` away from `l`
      (↑l ∉ w.asIdeal → a = -1) ∧
      ∃ T :
            (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) →ₗ[PadicAlgCl l]
              Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l,
        -- (b) `T` does not increase the uniform norm
        (∀ (φ : Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) (r : ℝ),
          (∀ z : Gf E (Fin N) × WeylIndex (Fin N) κ.1, ‖φ z‖ ≤ r) →
          ∀ z : Gf E (Fin N) × WeylIndex (Fin N) κ.1, ‖T φ z‖ ≤ r) ∧
        -- (c) the model of an eigenform at `w` is an eigenvector of `T`
        ∀ {κ' : Weight E}
          {f : Gf E (Fin N) → WeylIndexFamily (fun _ : InfinitePlace E ↦ Fin N) κ'.1 → ℂ}
          (M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) κ'.1) (PadicAlgCl l))
          (P : Polynomial ℂ),
          let F : Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l :=
            padicModel (n := Fin N) κ κ' M f
          HasHeckePolyAt f w hw P →
          (∀ g : GL (Fin N) (LocField w),
            let z : InfinitePlace E → GL (Fin N) (PadicAlgCl l) :=
              padicComponents (ofSplitPlace hw g)
            weylRep κ.1 κ.2 z * M * weylRep κ'.1 κ'.2 z⁻¹ = M) →
          T F = (a * ιℓ (P.coeff j)) • F := by
  -- `γ U` are the coset representatives of the Hecke operator at `w`. The family `Y` lists `1` and
  -- the entries of the matrices by which they act on the coefficients; `Y y` has the largest norm.
  let γ (U : Submodule _ (Fin N → ResField w)) : Gf E (Fin N) :=
    ofSplitPlace hw (transposeGL (basicCosetRep U))
  let Y : Option (Submodule (ResField w) (Fin N → ResField w) × WeylIndex (Fin N) κ.1 ×
      WeylIndex (Fin N) κ.1) → PadicAlgCl l :=
    Option.elim' 1 fun (U, a, b) ↦ weylRep κ.1 κ.2 (padicComponents (γ U)) a b
  obtain ⟨y, h_max⟩ : ∃ y, ∀ y', ‖Y y'‖ ≤ ‖Y y‖ := Finite.exists_max (fun y ↦ ‖Y y‖)
  have h_pos : 0 < ‖Y y‖ := (Units.norm_pos 1).trans_le (h_max none)
  -- The `(N - j)`-th Hecke operator on `l`-adic functions, and the integer factor of `P.coeff j`.
  let T₀ : Module.End (PadicAlgCl l) (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) :=
    ∑ U ∈ {U : Submodule (ResField w) (Fin N → ResField w) | Module.finrank (ResField w) U = N - j},
      .pi fun (g, i) ↦ ∑ b, Y (some (U, i, b)) • LinearMap.proj (g * γ U, b)
  let c : ℤ := if j ≤ N then (-1) ^ (N - j) * w.q ^ (N - j).choose 2 else 0
  refine ⟨-(Y y)⁻¹, by simpa using h_pos, fun hl ↦ ?_, c • -(Y y)⁻¹ • T₀, fun φ r hφ z ↦ ?_, ?_⟩
  · -- If `w ∤ l` the matrices are `1`, so the nonzero `Y y` is `1`.
    cases y with
    | none => simp [Y]
    | some _ => aesop (add simp [weylRep, padicComponents_ofSplitPlace]) (add simp Matrix.one_apply)
  · -- By the ultrametric inequality the sum obeys the bound that each of its terms obeys;
    -- the integer `c` has norm at most `1`.
    have h_sum : ‖T₀ φ z‖ ≤ ‖Y y‖ * r := by
      have hr : 0 ≤ ‖Y y‖ * r := mul_nonneg h_pos.le ((norm_nonneg _).trans (hφ z))
      simp only [T₀, LinearMap.sum_apply, Finset.sum_apply, LinearMap.pi_apply]
      iterate 2 refine norm_sum_le_of_forall_le_of_nonneg hr fun _ _ ↦ ?_
      exact norm_mul_le_of_le (h_max _) (hφ _)
    exact (IsUltrametricDist.norm_zsmul_le ((-(Y y)⁻¹ • T₀) φ z) c).trans
      (show ‖(-(Y y)⁻¹ • T₀) φ z‖ ≤ r by simpa [field] using h_sum)
  · intro κ' f M P F ⟨h_sph, t, hP, h_eig⟩ hM
    -- As `M` intertwines, each summand of `T₀` is `padicModel` of a translate of `f`.
    have h_term (U : Submodule (ResField w) (Fin N → ResField w))
        (z : Gf E (Fin N) × WeylIndex (Fin N) κ.1) :
        ∑ b, Y (some (U, z.2, b)) * F (z.1 * γ U, b) =
        padicModel κ κ' M (rightRegular ℂ _ _ (γ U) f) z := by
      -- elaborator: the two sides match only up to unfolding after `simp`, hence `using!`
      simpa [F, padicModel, ← mulVec_mulVec] using! congrFun (congrArg (· *ᵥ _) (hM _)) _
    -- `heckeGL_eq_sum` writes the Hecke operator applied to `f` as the sum of these translates.
    have h_hecke : T₀ F = ιℓ (t (N - j)) • F := funext fun z ↦ by
      simpa [T₀, h_term, heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff _).mp h_sph)] using
        congrArg (padicModel κ κ' M · z) (h_eig (N - j))
    -- `P` is the Hecke polynomial, whose coefficient of degree `j` is `c` times `t (N - j)`
    have h_coeff : P.coeff j = c * t (N - j) := by rw [hP, coeff_heckePoly, Fintype.card_fin]
    simp [funext_iff, h_hecke, h_coeff, mul_left_comm, mul_assoc]

attribute [local fun_prop] Continuous.if_const

/-- A linear map that is bounded for the uniform norms and sends `S` into the span of `D` sends
uniform limits from the span of `S` to uniform limits from the span of `D`. -/
lemma map_mem_uniformClosure_of_bound {X Y k : Type} [NormedField k] {S : Set (X → k)}
    {D : Set (Y → k)} (L : (X → k) →ₗ[k] Y → k) {C : ℝ} (hC : 0 < C)
    (h_bound : ∀ (φ : X → k) (δ : ℝ), 0 < δ → (∀ x : X, ‖φ x‖ ≤ δ) → ∀ y : Y, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ span k D) {φ : X → k} (hφ : φ ∈ uniformClosure S) :
    L φ ∈ uniformClosure D := by
  refine mem_uniformClosure.mpr fun ε hε ↦ ?_
  obtain ⟨ψ, hψ, h_near⟩ : ∃ g ∈ span k S, ∀ x : X, ‖φ x - g x‖ ≤ ε / C :=
    mem_uniformClosure.mp hφ (ε / C) (div_pos hε hC)
  refine ⟨L ψ, (map_span_le ..).mpr hS ⟨ψ, hψ, rfl⟩, fun y ↦ ?_⟩
  calc ‖L φ y - L ψ y‖ = ‖L (φ - ψ) y‖ := by simp
    _ ≤ C * (ε / C) := h_bound _ _ (div_pos hε hC) h_near y
    _ = ε := by field

open scoped Classical in
omit [PadicIso l] in
/-- Splitting the places into `T` and its complement writes `weylRep` as a Kronecker product, up to
a reindexing `σ` of rows and columns; `p` is the pair of the restrictions of the weight `μ` to `T`
and to its complement, and the exponents `η` are split in the same way. -/
lemma exists_weylRep_eq_submatrix_kronecker (T : Set (InfinitePlace E))
    (μ : InfinitePlace E → ℕ → ℕ) {p : ({ x // x ∈ T } → ℕ → ℕ) × ({ x // x ∉ T } → ℕ → ℕ)}
    (hp : Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ μ = p) :
    ∃ σ : WeylIndex (Fin N) μ ≃ WeylIndex (Fin N) p.1 × WeylIndex (Fin N) p.2,
      ∀ (η : InfinitePlace E → ℤ) (x : InfinitePlace E → GL (Fin N) (PadicAlgCl l)),
      weylRep μ η x =
        (weylRep p.1 (Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ η).1
          (fun τ : { x // x ∈ T } ↦ x τ) ⊗ₖ
          weylRep p.2 (Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ η).2
            (fun τ : { x // x ∉ T } ↦ x τ)).submatrix
            σ σ := by
  subst hp
  use Equiv.piEquivPiSubtypeProd (fun τ ↦ τ ∈ T) _
  simp [← ext_iff, weylRep, schur_apply_eq_prod (Φ := Subtype.{1} _), schur_apply_eq_prod (κ := μ),
    ← Fintype.prod_subtype_mul_prod_subtype (fun τ ↦ τ ∈ T), mul_smul_mul_comm]
  tauto

/-- For a character `θ` of `K` that is `1` near `1`, a form `f` of weight `κ` and `c` in
`Gf E (Fin N)`, the function `k ↦ (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f (c * k))` on `K` is continuous.
It is locally constant, since `f` has an open right stabiliser and `θ` is `1` near `1`. -/
private lemma continuous_character_smul_form {K : Subgroup (Gf E (Fin N))} {θ : K →* ℂ}
    (hθ : θ =ᶠ[nhds 1] 1) (f : (stdSpace E (Fin N)).forms κ) (c : Gf E (Fin N)) :
    Continuous fun k : K ↦ (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f.1 (c * k)) := by
  obtain ⟨hf_open, -⟩ := f.2
  have h_nhds := hθ.and (IsOpen.mem_nhds (.preimage_val hf_open) (by simp))
  exact (isLocallyConstant_of_eventually_mul
    (h_nhds.mono (by simp +contextual [← mul_assoc]))).continuous

/-- The entries of the component over `τ ∈ T` of `padicComponents x` lie in the compositum, over the
places of `T`, of the fields generated over `ℚ_[l]` by the images of `E` under `weightEmbedding`. -/
private lemma padicComponents_apply_mem_iSup_adjoin (T : Set (InfinitePlace E)) (x : Gf E (Fin N))
    (τ : T) (i j : Fin N) :
    padicComponents (l := l) x τ i j ∈
      (⨆ τ : T, .adjoin ℚ_[l] (.range (weightEmbedding ιℓ.toRingHom τ.1)) :
        IntermediateField ℚ_[l] (PadicAlgCl l)) := by
  obtain ⟨-, -, h_image, -⟩ :=
    (exists_placeOfEmb_extension (weightEmbedding ιℓ.toRingHom τ.1)).choose_spec
  exact mem_of_le_of_mem (le_iSup _ τ) (h_image _)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `K` be an open subgroup of `New.stdLevel`, `θ` a character of `K` trivial near `1`, `T` a
set of infinite places and `f` a form of weight `κ` fixed by every `d ∈ K` whose components
(`New.padicComponents`) over `T` are `1`, with `θ d = 1` for these `d`. Suppose the span of `D`
contains `padicModel κ ν M φ` for all weights `ν` equal to `κ` off `T` and free on `T`
(`New.HasNoSmallRelations`), forms `φ` of type `θ`, and matrices `M` intertwining `ν` and `κ` on
the families that are `1` over `T`. Then the `l`-adic model of `f` is a uniform limit from the span
of `D`. -/
lemma padicModel_mem_uniformClosure {K : Subgroup (Gf E (Fin N))} (hK : IsLevel K) {θ : K →* ℂ}
    (hθ : θ =ᶠ[nhds 1] 1) (T : Set (InfinitePlace E)) (f : (stdSpace E (Fin N)).forms κ)
    (h_fix : ∀ d : K, (∀ τ ∈ T, padicComponents d.val τ = 1) →
      d.val ∈ rightStabilizer f.val ∧ θ d = 1)
    {D : Set (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l)}
    (hD : ∀ ν : Weight E, ∀ φ ∈ levelSpace ((stdSpace E (Fin N)).formTranslation ν) K θ,
      -- the weight `ν` agrees with `κ` off `T`
      (∀ τ ∉ T, ν.1 τ = κ.1 τ ∧ ν.2 τ = κ.2 τ) →
      -- and is free on `T`
      (∀ τ ∈ T, HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Finset.Ioo ↑j N, (ν.1 τ h + 1)) →
      -- `M` intertwines the actions of the families that are `1` over `T`
      ∀ M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) ν.1) (PadicAlgCl l),
        (∀ z : InfinitePlace E → GL (Fin N) (PadicAlgCl l), (∀ τ ∈ T, z τ = 1) →
          weylRep κ.1 κ.2 z * M * weylRep ν.1 ν.2 z⁻¹ = M) →
        padicModel κ ν M φ ∈ span (PadicAlgCl l) D) :
    padicModel κ κ 1 f.val ∈ uniformClosure D := by
  classical
  -- On the class of `c` write the model of `f` at `c k` as `R c k *ᵥ Φ c k`, where `R` carries the
  -- places off `T` and `Φ` depends only on `padicComponents` over `T`. Summing over rational
  -- elements expresses the model of `f` by bounded operators `L c y` applied to the coordinates of
  -- `Φ c`. These are limits of matrix coefficients, which `L c y` sends to functions as in `hD`.
  -- `s c g` is the finite set of rational `γ` with `q c g γ = c⁻¹ γ g ∈ K`. It has as many elements
  -- as `classAut` at `c` if `c` and `g` have the same double coset, and is empty otherwise.
  let s (c g : Gf E (Fin N)) := transporter K (stdSpace E (Fin N)).embFin c g
  let q (c g : Gf E (Fin N)) (γ : s c g) : K := ⟨_, mem_transporter.1 γ.2⟩
  -- `u c` is locally constant, since elements near `1` fix `f` and have `θ = 1`.
  let u (c : Gf E (Fin N)) (k : K) : PadicAlgCl l × (WeylIndex (Fin N) κ.1 → PadicAlgCl l) :=
    (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f.1 (c * k))
  have hu (c : Gf E (Fin N)) : Continuous (u c) := continuous_character_smul_form κ hθ f c
  let R (c : Gf E (Fin N)) (k : K) :
      Matrix (WeylIndex (Fin N) κ.1) (WeylIndex (Fin N) κ.1) (PadicAlgCl l) :=
    (u c k).1 • weylRep κ.1 κ.2 (Tᶜ.mulIndicator (padicComponents (c * (k : Gf E (Fin N)))⁻¹))
  let Φ (c : Gf E (Fin N)) (k : K) : WeylIndex (Fin N) κ.1 → PadicAlgCl l :=
    weylRep κ.1 κ.2 (T.mulIndicator (padicComponents (c * (k : Gf E (Fin N)))⁻¹)) *ᵥ (u c k).2
  -- `L c y φ (g, i) = ∑ γ ∈ s c g, R c (q c g γ) i y * φ (q c g γ)`.
  let L (c : Gf E (Fin N)) (y : WeylIndex (Fin N) κ.1) := LinearMap.pi fun x : _ × _ ↦
    dotProductEquiv _ _ (fun γ ↦ R c (q c x.1 γ) x.2 y) ∘ₗ .funLeft _ _ (q c x.1)
  -- Each transporter contributes the value at `g`, by the equivariance of `f` under `γ`.
  obtain ⟨-, hf_equiv⟩ := f.2
  have h_term (c g : Gf E (Fin N)) (γ : s c g) :
      R c (q c g γ) *ᵥ Φ c (q c g γ) = fun i ↦ padicModel κ κ 1 f (g, i) := by
    simp +contextual [Φ, R, u, q, padicModel, mul_assoc, (hf_equiv · g),
      comp_weightRep_eq_weylRep_mulVec,
      ← (weylRep ..).map_mul, Pi.mul_def, Pi.inv_def, ((Group.isUnit _).map θ).ne_zero, mulVec_smul,
      mulIndicator, smul_mulVec]
  -- Only the class of `g` contributes at `g`, with as many terms as `s c c` has elements.
  have h_sum : padicModel κ κ 1 f.1 = ∑ c : StdClasses K,
      ((s c.out c.out).card : PadicAlgCl l)⁻¹ • ∑ y, L c.out y (Φ c.out · y) := by
    simp [L, s, ↓card_transporter, dotProduct, sum_comm, ← mulVec_apply_eq_sum, h_term,
      -mem_classAut, -MonoidHom.coe_range, funext_iff, HasFiniteType.finite_aut,
      DoubleCoset.out_eq', Nat.card_pos.ne']
  rw [h_sum]
  refine sum_mem fun c₀ _ ↦ smul_mem _ _ (sum_mem fun y _ ↦ ?_)
  generalize c₀.out = c
  obtain ⟨hR, hΦ⟩ : Continuous (fun k i ↦ R c k i y) ∧ Continuous (fun k ↦ Φ c k y) := by
    dsimp [R, Φ, weylRep, mulIndicator]
    constructor <;> fun_prop
  -- `Φ c` factors through the components `z` over `T`, by `h_fix`.
  let z : C(K, T → GL (Fin N) (PadicAlgCl l)) := .mk fun k τ ↦ padicComponents (c * k.1)⁻¹ τ
  have h_factor : (fun k ↦ Φ c k y).FactorsThrough z := fun k ↦ by
    refine (mul_left_surjective k).forall.2 fun d hd ↦ ?_
    -- `simp_all` works with `hd` and `h_fix` only
    clear * - hd h_fix
    simp_all +unfoldPartialApp [funext_iff, z, Φ, u, ← mul_assoc, (h_fix ..).1 _, mulIndicator]
  -- By `padicComponents_apply_mem_iSup_adjoin` the entries of `z` over `τ` lie in the finite
  -- extension of `ℚ_[l]` generated by an image of `E`; take the compositum over `τ`. So `Φ c · y`
  -- is a uniform limit from the span of the matrix coefficients `β ⬝ᵥ weylRep a b (z ·) *ᵥ ξ` with
  -- free shifted weights. `R` is bounded on the compact `K`, so `L c y` is bounded by the
  -- ultrametric inequality.
  obtain ⟨B, hB, hR_le⟩ := (isCompact_range hR).isBounded.exists_pos_norm_le
  refine map_mem_uniformClosure_of_bound _ hB (fun φ δ hδ hφ x ↦ ?_) ?_
    (mem_uniformClosure_weylRep_coeff z _
      (fun k τ i j ↦ padicComponents_apply_mem_iSup_adjoin T (c * k.1)⁻¹ τ i j)
      hΦ h_factor)
  · exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun γ _ ↦
      norm_mul_le_of_le ((norm_le_pi_norm (fun i ↦ R c (q c x.1 γ) i y) x.2).trans
        (hR_le _ ⟨q c x.1 γ, rfl⟩)) (hφ _)
  -- A matrix coefficient of weight `(a, b)` on `T`; let `ν` be `(a, b)` on `T` and `κ` elsewhere.
  rintro _ ⟨a, b, β, ξ, h_free, rfl⟩
  let e {α} := Equiv.piEquivPiSubtypeProd (· ∈ T) α
  let ν : Weight E := (e.symm (a, (e κ.1).2), e.symm (b, (e κ.2).2))
  obtain ⟨ρ, hρ⟩ := exists_weylRep_eq_submatrix_kronecker (N := N) (l := l) T ν.1
    (e.apply_symm_apply _)
  obtain ⟨σ, hσ⟩ := exists_weylRep_eq_submatrix_kronecker (N := N) (l := l) T κ.1 rfl
  -- `M` contracts the `T`-factor with `β`; `φ` is the form on the class of `c` made from `ξ ⊗ e_y`.
  let M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) ν.1) (PadicAlgCl l) :=
    (vecMulVec (col 1 (σ y).1) β ⊗ₖ 1).submatrix σ ρ
  let φ : levelSpace ((stdSpace E _).formTranslation ν) K θ := deltaForm (o := ⟨hθ⟩) _ _ _ c
    (ιℓ.symm ∘ ((replicateCol _ ξ ⊗ₖ 1).submatrix ρ σ *ᵥ Pi.single y 1))
  have hM (x : _ → GL (Fin N) (PadicAlgCl l)) (hx : ∀ τ ∈ T, x τ = 1) :
      weylRep κ.1 κ.2 x * M * weylRep ν.1 ν.2 x⁻¹ = M := by
    simp [M, ν, e, *, ← Pi.one_def, ← map_mul, Pi.mul_def, ← mul_kronecker_mul]
  suffices h_eq : padicModel κ ν M φ.1 = L c y (fun k ↦ β ⬝ᵥ weylRep a b (z k) *ᵥ ξ) by
    rw [← h_eq]
    exact hD ν _ φ.2 (by simp +contextual [ν, e]) (by simpa +contextual [ν, e] using h_free) M hM
  -- Both sides are sums over `s c g` (the model of `φ` by the definition of `deltaForm`); compare
  -- term by term.
  ext
  refine (map_sum (.proj _ ∘ₛₗ padicModel _ ν M ∘ₛₗ .const ∘ₛₗ .applyₗ _) ..).trans
    ((sum_coe_sort ..).symm.trans (Finset.sum_congr rfl fun γ _ ↦ ?_))
  rw [dite_eq_left (q _ _ γ).2]
  -- First move the action of `γ` into `weylRep`, then multiply out the Kronecker products.
  simp [padicModel, Function.comp_def _ (_ ∘ _), comp_weightRep_eq_weylRep_mulVec ν, ← map_mul,
    -mulVec_single, ← (weylRep _ _ _).mul_assoc, M.mul_assoc]
  simp [M, ν, e, z, *, ← Pi.one_def, -mulVec_mulVec, mul_assoc, q, R, vecMulVec_mulVec,
    ← replicateCol_mulVec, ← mul_kronecker_mul, Matrix.one_apply]
  split <;> ring

end New

end WeightCongruence

end

end GrhPort1

-- Lib.GaloisRep.Main.SplitCase
section GrhPort2

/-!
# Attached Galois representations in odd rank: the split case

This file proves that eigenforms on the definite space `New.stdSpace` of odd rank have attached
Galois representations in the split case. Here `E` is a CM field containing a primitive 5040th
root of unity and `ℚ(√−D)`, with `D ≡ 3 mod 4`. The spherical place `u` and the places above `ℓ`
lie over split primes of `ℚ(√−D)`. The proof is an ℓ-adic limit argument. For it, the file
constructs places apart from given places and levels of a given type at a split place.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_of_split`: in odd rank, eigenforms have attached Galois
  representations compatible at a spherical place `u`, when `u` and the places above `ℓ` lie over
  split primes of `ℚ(√−D)`. The eigenvalues of f are ℓ-adic limits of combinations of eigenvalues
  of forms that satisfy the hypotheses of `New.GaloisRep.exists_rep_of_cuspidal_type`. The limit of
  the traces of their representations is the trace of a representation attached to f
  (`New.GaloisRep.Attached`), and the local properties at `u` pass to the limit.
* `New.GaloisRep.exists_isTypeLevel`: Let `v` and `x` be split places with `v` apart from `x` and
  its conjugate, `H` an open subgroup, and `ϑ` a character of the matrices `≡ 1` modulo `v` that is
  trivial on those `≡ 1` modulo `v ^ 2`. Then there is a level of type `ϑ` at `v` that lies in `H`
  away from `v` and `x`.

Notions from other files:
* `New.IsEigenform`: f ≠ 0, and almost all places w of prime norm are split and f has the Hecke
  polynomial P w at w.
* `New.GaloisRep.Attached` P r i: r is continuous with non-degenerate trace form, i (by default the
  identity) is an open map to Gal(Ω/E), and at most Frobenius elements the characteristic
  polynomials of r are ℓ-adically close to those given by P.
* `New.InducesPlacePair` w τ: the place of E that the ℓ-adic embedding belonging to the infinite
  place τ induces is w or its conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc` u: the place u of ℚ(√−D) contains some (1 + √−D)/2 − b
  (b an integer) that is coprime to its conjugate; in particular u is split.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

section OddRank

open Matrix Polynomial Filter Finset Metric Nat New.Gf

/-- The finite place `x` of `E` is induced by the `ℓ`-adic embedding `θ`, lies over the same split
place of `QuadField D` as `z`, and is apart from `y` and `u` up to conjugation. The infinite place
of the complex embedding `ιℓ⁻¹ ∘ θ` of `E` induces `x` or its conjugate, and induces neither `u` nor
its conjugate (`New.InducesPlacePair`). -/
structure New.GaloisRep.IsPlaceApart {ℓ : ℕ} {E : Type} (D : ℕ) [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield D E]
    (z y u x : FinPlace E) (θ : Ω →+* PadicAlgCl ℓ) : Prop where
  /-- The restriction of `θ` to `E` induces `x`. -/
  placeOfEmb_eq : placeOfEmb (θ.comp (algebraMap E Ω)) = x
  /-- The infinite place of `ιℓ⁻¹ ∘ θ` induces `x` or its conjugate. -/
  inducesPlacePair : InducesPlacePair (l := ℓ) x
    (NumberField.InfinitePlace.mk (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))))
  /-- The infinite place of `ιℓ⁻¹ ∘ θ` induces neither `u` nor its conjugate. -/
  not_inducesPlacePair : ¬InducesPlacePair (l := ℓ) u
    (NumberField.InfinitePlace.mk (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))))
  /-- The place of `QuadField D` below `x` is split and prime to `D`. -/
  isSplitPrimeToDisc : IsSplitPrimeToDisc (x.below (QuadField D))
  /-- The places `x` and `z` lie over the same place of `QuadField D`. -/
  below_eq : x.below (QuadField D) = z.below (QuadField D)
  /-- The place `x` is not `y`. -/
  ne_left : x ≠ y
  /-- The conjugate of `x` is not `y`. -/
  star_ne_left : star x ≠ y
  /-- The place `x` is not `u`. -/
  ne_right : x ≠ u
  /-- The conjugate of `x` is not `u`. -/
  star_ne_right : star x ≠ u

/-- Let `z` lie above `ℓ` and over a split place of `QuadField D`, and let `y` and `u` be any places
of `E`. Over the place below `z` there is a place `x`, induced by an `ℓ`-adic embedding `θ`, that
is apart from `y` and `u` up to conjugation (`New.GaloisRep.IsPlaceApart`). -/
lemma New.GaloisRep.exists_place_apart {ℓ : ℕ} {E : Type} {D : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E] [HasQuadSubfield D E]
    {z : FinPlace E} (hz : ↑ℓ ∈ z.asIdeal) (z_split : IsSplitPrimeToDisc (z.below (QuadField D)))
    (y u : FinPlace E) :
    ∃ (x : FinPlace E) (θ : Ω →+* PadicAlgCl ℓ), IsPlaceApart D z y u x θ := by
  obtain ⟨x, x_below, x_ne_y, star_ne_y, x_ne_u, star_ne_u⟩ :
      ∃ x : FinPlace E, x.below (QuadField D) = z.below (QuadField D) ∧
        x ≠ y ∧ star x ≠ y ∧ x ≠ u ∧ star x ≠ u := z_split.exists_place_above_ne y u
  -- `x` lies above `ℓ`, so some `ℓ`-adic embedding `θ` induces it.
  have hℓ_below : ↑ℓ ∈ (x.below (QuadField D)).asIdeal := by simpa [x_below] using hz
  have hx : ↑ℓ ∈ x.asIdeal := by simpa using hℓ_below
  obtain ⟨θ, hθ⟩ : ∃ θ : Ω →+* PadicAlgCl ℓ, (intQpBar ℓ).comap θ = placeOver x :=
    exists_comap_intQpBar_eq (x.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hx)
  have h_place : placeOfEmb (θ.comp (algebraMap E Ω)) = x :=
    (isPlaceOver_placeOfEmb θ).unique (by simpa [hθ] using x.isPlaceOver_placeOver)
  let σ : E →+* ℂ := RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))
  have hσ : ιℓ.toRingHom.comp σ = θ.comp (algebraMap E Ω) := RingHom.ext fun a ↦ by simp [σ]
  have x_induced : InducesPlacePair (l := ℓ) x (NumberField.InfinitePlace.mk σ) :=
    inducesPlacePair_mk x σ (by rw [inducedPrime, hσ, h_place])
  -- An infinite place induces one place up to conjugation, and `u` is neither `x` nor `star x`.
  have u_not_induced : ¬InducesPlacePair (l := ℓ) u (NumberField.InfinitePlace.mk σ) := by
    rintro (hu | hu) <;> obtain hx' | hx' := x_induced
    · exact x_ne_u (star_injective (hx'.symm.trans hu))
    · exact star_ne_u (star_eq_iff_star_eq.mp (hu.symm.trans hx'))
    · exact star_ne_u (hx'.symm.trans hu)
    · exact x_ne_u (hx'.symm.trans hu)
  exact ⟨x, θ,
    { placeOfEmb_eq := h_place
      inducesPlacePair := x_induced
      not_inducesPlacePair := u_not_induced
      isSplitPrimeToDisc := by rwa [x_below]
      below_eq := x_below
      ne_left := x_ne_y
      star_ne_left := star_ne_y
      ne_right := x_ne_u
      star_ne_right := star_ne_u }⟩

/-- If `ιℓ` takes the values of a nonzero `f` into a field `L`, it does so with the coefficient
`a - 1` of a Hecke polynomial `Q` of `f`: the eigenvalues are sums of values divided by a
nonzero value. -/
lemma New.HasHeckePolyAt.coeff_pred_mem {ℓ : ℕ} {E : Type} {a : ℕ} {M : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] {f : Gf E (Fin a) → M → ℂ} {w : FinPlace E} {hw : star w ≠ w}
    {Q : ℂ[X]} (h_hecke : HasHeckePolyAt f w hw Q) {L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}
    (hL : ∀ (g : Gf E (Fin a)) (i : M), ιℓ (f g i) ∈ L) {g₀ : Gf E (Fin a)} {i₀ : M}
    (hf₀ : f g₀ i₀ ≠ 0) :
    ιℓ (Q.coeff (a - 1)) ∈ L := by
  obtain ⟨f_sph, c, rfl, hc⟩ := h_hecke
  have c_mem (j : ℕ) : ιℓ (c j) ∈ L := by
    have h_value : c j * f g₀ i₀ =
        heckeSplit (rightRegular ℂ (Gf E (Fin a)) (M → ℂ)) hw j f g₀ i₀ := by simp [hc j]
    rw [eq_div_of_mul_eq hf₀ h_value, map_div₀]
    refine div_mem ?_ (hL g₀ i₀)
    simp [heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff hw).mp f_sph), sum_mem, hL]
  -- The coefficient is an integer multiple of an eigenvalue.
  rw [coeff_heckePoly, map_mul]
  exact mul_mem (by simp [-Int.cast_mul]) (c_mem _)

/-- Let the continuous `r i` have characteristic polynomials `Q i` at most Frobenius elements. Let
the monoid `N` of an approximation (`New.IsApproximatingMonoid`: on it the first component is the
uniform limit of the combinations, with coefficients `t`, of the others) contain the pairs formed
by the coefficients of `P` and of the `Q i`, with the sign changed. If `P` is monic of degree `a`
and these coefficients of `P` in degree `a - 1` lie in a complete set, some `R` is attached to `P`,
and the pairs of the traces of `R` and of the `r i` lie in `N`. -/
lemma New.GaloisRep.exists_attached_of_isApproximatingMonoid {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a] {s : Set.Ioi (0 : ℝ) → ℕ}
    {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N)
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → FinPlace E → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_frob : ∀ i : (η : Set.Ioi 0) × Fin (s η), ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.charpoly = (Q i p.place).map ιℓ)
    {L : Set (PadicAlgCl ℓ)} (hL : IsComplete L) (d : FrobeniusDatum E → ℕ → N)
    {P : FinPlace E → ℂ[X]}
    (hd : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (P p.place).IsMonicOfDegree a ∧
      -ιℓ ((P p.place).coeff (a - 1)) ∈ L ∧
      ∀ j : ℕ,
        (d p j).val =
          (-ιℓ ((P p.place).coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦
            -ιℓ ((Q i p.place).coeff j))) :
    ∃ R : GalRep ℓ E (Fin a),
      Attached P R ∧
      ∀ g : Gal(Ω/E),
        ((R g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N := by
  -- The trace of a matrix is minus the coefficient `a - 1` of its characteristic polynomial.
  have trace_eq (i : (η : Set.Ioi 0) × Fin (s η)) : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.trace = (d p (a - 1)).val.snd i := by
    filter_upwards [r_frob i, hd] with p h_char ⟨_, _, h_pair⟩
    simp [trace_eq_neg_charpoly_coeff, h_char, h_pair]
  have fst_mem : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E, (d p (a - 1)).val.fst ∈ L :=
    hd.mono fun p ⟨_, h_mem, h_pair⟩ ↦ by rwa [h_pair]
  have trace_tendsto (g : Gal(Ω/E)) (i : (η : Set.Ioi 0) × Fin (s η)) :
      (mostFrobeniiAt E g).Tendsto (fun p : FrobeniusDatum E ↦ (d p (a - 1)).val.snd i)
        (nhds (r i g).val.trace) :=
    (tendsto_mostFrobeniiAt fun g ↦ (r i g).val.trace).congr' (mem_inf_of_left (trace_eq i))
  obtain ⟨R, R_cont, R_nondeg, R_mem⟩ :=
    exists_continuous_isTraceNondeg_of_tendsto_trace apx
      (fun g ↦ (mostFrobeniiAt E g).map fun p ↦ d p (a - 1)) hL
      (fun _ ↦ mem_inf_of_left fst_mem) r_cont fun g i ↦ tendsto_map' (trace_tendsto g i)
  let tr (g : Gal(Ω/E)) : N := ⟨_, R_mem g⟩
  -- By Newton's identities the coefficient `i` of a characteristic polynomial is a polynomial in
  -- the traces of the powers. Add `d p i`: for each `r i` the sum is `0` at most Frobenius
  -- elements, and for `R` and `P` it is the difference to bound.
  refine ⟨R, ⟨R_cont, R_nondeg, .id, fun η hη ↦ ?_⟩, R_mem⟩
  let B (i : ℕ) : MvPolynomial ℕ (PadicAlgCl ℓ) :=
    .C ((-1) ^ (a - i) / (a - i)!) * newtonPoly (a - i) 1
  have tends (i : ℕ) : TendstoUniformly
      (fun (ε : Set.Ioi (0 : ℝ)) (p : FrobeniusDatum E) ↦
        ∑ j : Fin (s ε), t ε j * (B i).eval (fun m : ℕ ↦ (r ⟨ε, j⟩ (p.frob ^ m)).val.trace) +
          ∑ j : Fin (s ε), t ε j * (d p i).val.snd ⟨ε, j⟩)
      (fun p : FrobeniusDatum E ↦
        (B i).eval (fun m : ℕ ↦ (R (p.frob ^ m)).val.trace) + (d p i).val.fst) atBot :=
    (apx.tendstoUniformly_eval (B i) fun (p : FrobeniusDatum E) m ↦ tr (p.frob ^ m)).add
      (apx.tendstoUniformly.comp fun p ↦ d p i)
  obtain ⟨ε, close⟩ :=
    ((Iic a).eventually_all.mpr fun i _ ↦ tendstoUniformly_iff.mp (tends i) η hη).exists
  filter_upwards [eventually_all.mpr fun i ↦ r_frob ⟨ε, i⟩, hd] with p h_char ⟨h_monic, _, h_pair⟩
  refine forall_eq.mpr fun i ↦ ?_
  obtain hi | hi := le_or_gt i a
  · -- Newton's identities give the coefficient `i` from the traces of the powers.
    have eval_B (G : GalRep ℓ E (Fin a)) :
        (B i).eval (fun m : ℕ ↦ ((G p.frob).val ^ m).trace) = (G p.frob).val.charpoly.coeff i := by
      simp [B, hi, eval_newtonPoly, trace_pow_eq_sum_roots, charpoly_monic,
        coeff_eq_esymm_roots_of_splits, IsAlgClosed.splits, ← mul_assoc]
    simpa [eval_B, h_char, h_pair, sub_eq_add_neg] using (close i (mem_Iic.2 hi) p).le
  · simp [hi, hη.le, coeff_eq_zero_of_natDegree_lt, h_monic.natDegree_eq]

/-- The `ℓ`-adic model `padicModel κ κ 1 f` of a nonzero `f` (from weight `κ` to itself, with matrix
`1`; applying `weylRep κ` at the `ℓ`-adic components of `g` to it gives back `ιℓ ∘ f g`) is
nonzero. -/
lemma New.padicModel_one_ne_zero {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E]
    [CMType E] {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ≠ 0) :
    padicModel (l := ℓ) κ κ 1 f ≠ 0 := by
  intro h_zero
  refine hf (funext fun g ↦ funext fun i ↦ ?_)
  -- Applying the weight representation at `padicComponents g` to the model gives back `ιℓ (f g i)`.
  have h_apply :
      (weylRep κ.1 κ.2 (padicComponents g) *ᵥ
        fun j : WeylIndex (Fin a) κ.1 ↦ padicModel (l := ℓ) κ κ 1 f ⟨g, j⟩) i = ιℓ (f g i) := by
    simp [padicModel, ← map_mul]
  simpa [h_zero, ← Pi.zero_def] using h_apply.symm

/-- A free family of integers (`New.HasNoSmallRelations`: for small `d`, two choices of `d` entries
with repetition that have the same sum coincide) stays free when it is multiplied by `ε ≠ 0` and
shifted by `c`. -/
lemma New.HasNoSmallRelations.const_add_mul {n : ℕ} {e : Fin n → ℤ} (he : HasNoSmallRelations e)
    (c : ℤ) {ε : ℤ} (hε : ε ≠ 0) :
    HasNoSmallRelations fun i : Fin n ↦ c + ε * e i := by
  intro d hd α hα β hβ h_eq
  have h_weight (γ : Fin n →₀ ℕ) (hγ : Finsupp.degree γ = d) :
      Finsupp.weight (fun i : Fin n ↦ c + ε * e i) γ = d * c + ε * Finsupp.weight e γ := by
    simp [← hγ, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, mul_add, sum_add_distrib, sum_mul,
      mul_sum, mul_left_comm]
  rw [h_weight α hα, h_weight β hβ] at h_eq
  exact he d hd hα hβ (mul_left_cancel₀ hε (add_left_cancel h_eq))

/-- Let `κ_h` be the entries of the weight `κ` at the infinite place of `σ`. If the `a` integers
`-∑_{j < h < a} (κ_h + 1)`, for `j < a`, form a free family (`New.HasNoSmallRelations`), then the
jumps of `κ` at `σ` contain a free family of `a` integers. -/
lemma New.HasNoSmallRelations.exists_mem_jumps {E : Type} {a : ℕ} [Field E] [CMType E]
    {κ : Weight E} {σ : E →+* ℂ}
    (h_free : HasNoSmallRelations fun j : Fin a ↦
      -∑ h ∈ Finset.Ioo ↑j a, (κ.1 (NumberField.InfinitePlace.mk σ) h + 1)) :
    ∃ e : Fin a → ℤ, HasNoSmallRelations e ∧ ∀ i : Fin a, e i ∈ jumps κ a σ := by
  -- The jumps are, up to a common sign and shift, the free integers of `h_free`.
  unfold jumps
  generalize NumberField.InfinitePlace.mk σ = τ at h_free ⊢
  have h_sum (i : Fin a) :
      ((∑ h ∈ Finset.Ioo ↑i a, (κ.1 τ h + 1) : ℕ) : ℤ) =
        (∑ h ∈ Finset.Ioo ↑i a, κ.1 τ h : ℕ) + (a - 1 - i) := by
    rw [sum_add_distrib, ← card_eq_sum_ones, Nat.card_Ioo]
    omega
  by_cases hσ : σ = Φ τ
  · refine ⟨_, h_free.const_add_mul (a - 1 - κ.2 τ) one_ne_zero, fun i ↦ Multiset.mem_map.2
      ⟨i, Multiset.mem_range.2 i.2, (ite_eq_left hσ).trans (by linarith [h_sum i])⟩⟩
  · refine ⟨_, h_free.const_add_mul (κ.2 τ) (neg_ne_zero.2 one_ne_zero), fun i ↦ Multiset.mem_map.2
      ⟨i, Multiset.mem_range.2 i.2, (ite_eq_right hσ).trans (by linarith [h_sum i])⟩⟩

/-- Let `v` be a split place, `V` an open subgroup, and `ϑ` a character of the matrices `≡ 1`
modulo `v` that is trivial on those `≡ 1` modulo `v ^ 2`. There are a level `K` and a character
`χ` of `K`, trivial near `1`, such that an integral point that is `1` at `v` lies in `K` exactly
when it lies in `V`, and is then killed by `χ`, while the matrices `≡ 1` modulo `v`, placed at `v`,
lie in `K` and `χ` is `ϑ` on them. -/
lemma New.GaloisRep.exists_isLevel_of_localCongruence_hom {E : Type} {a : ℕ} [Field E] [CMType E]
    {v : FinPlace E} (v_split : v.IsSplit) (V : OpenSubgroup (Gf E (Fin a)))
    {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_one : ∀ k : localCongruence (Fin a) v 0, k.val ∈ localCongruence (Fin a) v 1 → ϑ k = 1) :
    ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ),
      IsLevel K ∧
      χ =ᶠ[nhds 1] 1 ∧
      (∀ k ∈ stdLevel E (Fin a), atPlace v k = 1 → (k ∈ K ↔ k ∈ V)) ∧
      (∀ k : K, atPlace v k.val = 1 → χ k = 1) ∧
      ∀ j : localCongruence (Fin a) v 0, ∃ k : K,
        k.val = ofSplitPlace v_split j.val ∧ χ k = ϑ j := by
  -- `K`: the integral points that are `≡ 1` modulo `v` and whose part off `v` lies in `V`;
  -- `χ` is `ϑ` read at `v`
  let K : OpenSubgroup (Gf E (Fin a)) :=
    .comap (atPlace v) (continuous_atPlace v)
        ⟨localCongruence (Fin a) v 0, isOpen_localCongruence⟩ ⊓
      offPartComap v_split V ⊓ ⟨stdLevel E (Fin a), isOpen_stdLevel⟩
  have mem_K (k : Gf E (Fin a)) : k ∈ K.1 ↔ atPlace v k ∈ localCongruence (Fin a) v 0 ∧
      k * (ofSplitPlace v_split (atPlace v k))⁻¹ ∈ V ∧ k ∈ stdLevel E (Fin a) := by
    simp [K, offPartComap, and_assoc]
  let χ : K.1 →* ℂ :=
    ϑ.comp (.mk' (fun k ↦ ⟨atPlace v k, ((mem_K k).1 k.2).left⟩) (by simp))
  have v_open : IsOpen ((fun x : K.1 ↦ atPlace v (x : Gf E (Fin a))) ⁻¹'
      ↑(localCongruence (Fin a) v 1)) :=
    isOpen_localCongruence.preimage_of_continuous
      ((continuous_atPlace v).comp continuous_subtype_val)
  have χ_near : χ =ᶠ[nhds 1] 1 :=
    .mono (v_open.mem_nhds (by simp)) fun x hx ↦
      ϑ_one ⟨atPlace v x.val, ((mem_K x.val).1 x.2).left⟩ hx
  have K_off (k : Gf E (Fin a)) (k_int : k ∈ stdLevel E (Fin a)) (k_v : atPlace v k = 1) :
      k ∈ K.1 ↔ k ∈ V := by simp [mem_K, k_v, k_int]
  have χ_off (k : K.1) (k_v : atPlace v k.val = 1) : χ k = 1 := by simp [χ, k_v, ϑ_one]
  have j_mem (j : localCongruence (Fin a) v 0) : ofSplitPlace v_split j.val ∈ K.1 := by
    have j_int : j.val ∈ localIntGL (Fin a) v := j.prop.1
    simpa [mem_K] using j_int
  exact ⟨K.1, χ, ⟨inf_le_right, K.2⟩, χ_near, K_off, χ_off,
    fun j ↦ ⟨⟨_, j_mem j⟩, rfl, by simp [χ]⟩⟩

/-- Let `N` be a closed monoid of pairs `(x, φ)` such that `∑ i, t η i * φ (η, i)` tends to `x`
uniformly on `N` as `η → 0`. Let `ρ` and the `r i` be continuous, let `ρ` have a non-degenerate
trace form, and let `N` contain the pairs of traces of `ρ` and of the `r i`. Let each `r i` be
spherical above `u` (good, with the jumps of `κ`, and `ιℓ (Q i)` kills geometric Frobenii), with
`Q i` of degree `a` if `u` is split. For each Hecke polynomial `X` of `f ≠ 0` at `u`, let `N`
contain a nonzero multiple of each pair of coefficients of `X` and the `Q i`. Then `ρ` is compatible
with `f` at every place `A` over `u` (`IsCompatibleAt`: unramified or crystalline, with the jumps of
`κ`, and `ιℓ X` kills geometric Frobenii). -/
lemma New.GaloisRep.isCompatibleAt_of_isApproximatingMonoid {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] {s : Set.Ioi (0 : ℝ) → ℕ}
    {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N) {κ : Weight E}
    {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ≠ 0) {u : FinPlace E}
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_sph : ∀ i : (η : Set.Ioi 0) × Fin (s η),
      IsSphericalAbove (r i) Eq (jumps κ a) u ((Q i).map ιℓ))
    (Q_deg : star u ≠ u → ∀ i : (η : Set.Ioi 0) × Fin (s η), (Q i).natDegree = a)
    (coeff_mem : ∀ (hu : star u ≠ u) (X : ℂ[X]), HasHeckePolyAt f u hu X → ∀ j : ℕ,
      ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧
        (c * ιℓ (X.coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦ c * ιℓ ((Q i).coeff j)) ∈ N)
    {ρ : GalRep ℓ E (Fin a)} (ρ_cont : Continuous ρ) (ρ_nondeg : IsTraceNondeg ρ)
    (trace_mem : ∀ g : Gal(Ω/E),
      ((ρ g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N)
    {A : ClosurePlace} (hA : IsPlaceOver A u) :
    IsCompatibleAt f a u ρ A := by
  -- The trace of `ρ` is a limit of combinations of the traces of the `r i`, so the local clauses
  -- pass from the `r i` to `ρ`.
  let tr (g : Gal(Ω/E)) : N := ⟨_, trace_mem g⟩
  have r_jump (η : Set.Ioi (0 : ℝ)) (i : Fin (s η)) : HasJumpsAt (r ⟨η, i⟩) A (jumps κ a) :=
    (r_sph ⟨η, i⟩ hA).2.1
  have ρ_limit : IsTraceLimit ρ A atBot t fun η i ↦ ⟨r ⟨η, i⟩⟩ :=
    ⟨ρ_cont, ρ_nondeg, fun η i ↦ r_cont ⟨η, i⟩, fun η i ↦ (r_sph ⟨η, i⟩ hA).1,
      .inr ⟨jumps κ a, r_jump⟩, apx.tendstoUniformly.comp tr⟩
  refine ⟨ρ_limit.isGoodAt, ρ_limit.jumpsRelAt r_jump fun τ k m n h_eq h_lim ↦ ?_,
    fun u_split X hX σ hσ ↦ ?_⟩
  · -- The coefficients `t η i` sum to `1` in the limit (take `1 : N` in `apx`), so the common jump
    -- multiplicity of the `r i` is that of the limit.
    have h_sum : Tendsto (fun η : Set.Ioi (0 : ℝ) ↦ ∑ i : Fin (s η), t η i) atBot (nhds 1) := by
      simpa using apx.tendstoUniformly.tendsto_at 1
    have h_count : Tendsto (fun η : Set.Ioi 0 ↦ ∑ i : Fin (s η), t η i * m η i) atBot
        (nhds ((jumps κ a τ).count k : PadicAlgCl ℓ)) := by
      simpa [← h_eq, sum_mul] using h_sum.mul_const ((jumps κ a τ).count k : PadicAlgCl ℓ)
    exact cast_inj.1 (tendsto_nhds_unique h_count h_lim)
  · have X_deg : X.natDegree = a := by simpa using (hX.isMonicOfDegree hf).natDegree_eq
    let Qf : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → (PadicAlgCl ℓ)[X] :=
      fun η i ↦ (Q ⟨η, i⟩).map ιℓ.toRingHom
    refine ρ_limit.polyKillsAt (n := a + 1) (Q := Qf) (by simp [X_deg])
      (fun η i ↦ by simp [Qf, Q_deg u_split]) (fun η i ↦ (r_sph ⟨η, i⟩ hA).2.2 σ hσ) fun j ↦ ?_
    -- Divide the pair `d` of coefficients by `c` and multiply it by the pair of traces.
    obtain ⟨c, hc, c_mem⟩ := coeff_mem u_split X hX j
    let d : N := ⟨_, c_mem⟩
    simpa [tr, d, mul_assoc, hc, Qf] using
      apx.tendstoUniformly_eval (c⁻¹ • .X 0 * .X 1) fun g ↦ ![d, tr g]

/-- Let `x` be a split place and `H` an open subgroup. There is a finite set `S` of places such that
the integral points trivial at `S` have their part off `x` (the point times the inverse of its
component at `x`, placed at `x`) in `H`. It avoids `x` and its conjugate, and also `w` and its
conjugate when `w` is apart from them and `H` contains `maxCompactAt _ w`. -/
private lemma New.GaloisRep.exists_inf_trivialOn_le_offPartComap {E : Type} {a : ℕ} [Field E]
    [CMType E] {x : FinPlace E} (x_split : x.IsSplit) (H : OpenSubgroup (Gf E (Fin a))) :
    ∃ S : Finset (FinPlace E),
      x ∉ S ∧
      star x ∉ S ∧
      (∀ w : FinPlace E, x ≠ w → star x ≠ w → maxCompactAt (Fin a) w ≤ H.1 → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E (Fin a) ⊓ trivialOn (Fin a) S ≤ (offPartComap x_split H).1 := by
  obtain ⟨S, S_min, S_level⟩ : ∃ S : Finset (FinPlace E),
      (∀ w : FinPlace E, maxCompactAt (Fin a) w ≤ (offPartComap x_split H).1 → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E (Fin a) ⊓ trivialOn (Fin a) S ≤ (offPartComap x_split H).1 :=
    exists_inf_trivialOn_le (offPartComap x_split H).2
  -- A point supported at `x` and its conjugate has trivial part off `x`.
  have x_le : maxCompactAt (Fin a) x ≤ (offPartComap x_split H).1 :=
    inf_le_of_right_le (by simp [LE.le, ← range_ofSplitPlace x_split, offPartComap])
  obtain ⟨x_off, star_off⟩ := S_min x x_le
  refine ⟨S, x_off, star_off, fun w x_ne star_ne le_H ↦ S_min w fun g hg ↦ ?_, S_level⟩
  -- A point supported at `w` and its conjugate is `1` at `x`, so it is its own part off `x`.
  have g_x : atPlace x g = 1 := by simp [mem_supportedOn.1 hg.2 x, x_ne, star_ne]
  simpa [g_x, offPartComap] using le_H hg

/-- The level `K` with its character `χ` has the type `ϑ` at the split place `v`, lies in `H` away
from `v` and `x`, and is spherical off the finite set `U`, which contains `v` and avoids `x`. -/
private structure New.GaloisRep.IsTypeLevel {E : Type} {a : ℕ} [Field E] [CMType E]
    {v : FinPlace E} (v_split : v.IsSplit) (ϑ : localCongruence (Fin a) v 0 →* ℂ) (x : FinPlace E)
    (H : Subgroup (Gf E (Fin a))) (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ)
    (U : Finset (FinPlace E)) : Prop where
  /-- The subgroup `K` is open and consists of integral points. -/
  isLevel : IsLevel K
  /-- The character `χ` is trivial near `1`. -/
  eventuallyEq_one : χ =ᶠ[nhds 1] 1
  /-- The matrices `≡ 1` modulo `v`, placed at `v`, lie in `K`, and `χ` is `ϑ` on them. -/
  exists_eq_ofSplitPlace (j : localCongruence (Fin a) v 0) :
    ∃ k : K, k.val = ofSplitPlace v_split j.val ∧ χ k = ϑ j
  /-- An element of `K` that is `1` at `v` and at `x` lies in `H` and is killed by `χ`. -/
  mem_of_atPlace_eq_one (k : K) (k_v : atPlace v k.val = 1) (k_x : atPlace x k.val = 1) :
    k.val ∈ H ∧ χ k = 1
  /-- The integral points trivial at `U` lie in `K` and are killed by `χ`. -/
  exists_mem_of_trivialOn (k : Gf E (Fin a)) (hk : k ∈ stdLevel E (Fin a) ⊓ trivialOn (Fin a) U) :
    ∃ k_mem : k ∈ K, χ ⟨k, k_mem⟩ = 1
  /-- The place `v` is in `U`. -/
  mem : v ∈ U
  /-- The place `x` is not in `U`. -/
  notMem : x ∉ U
  /-- The conjugate of `x` is not in `U`. -/
  star_notMem : star x ∉ U
  /-- A place `w` apart from `v`, `x` and their conjugates, at which `H` contains the integral
  points, is off `U` with its conjugate. -/
  notMem_of_maxCompactAt_le (w : FinPlace E) (v_ne : v ≠ w) (star_v_ne : star v ≠ w)
    (x_ne : x ≠ w) (star_x_ne : star x ≠ w) (le_H : maxCompactAt (Fin a) w ≤ H) :
    w ∉ U ∧ star w ∉ U

/-- Let `v` and `x` be split places with `v` apart from `x` and its conjugate, `H` an open subgroup,
and `ϑ` a character of the matrices `≡ 1` modulo `v` that is trivial on those `≡ 1` modulo `v ^ 2`.
Then there is a level of type `ϑ` at `v` that lies in `H` away from `v` and `x`. -/
private lemma New.GaloisRep.exists_isTypeLevel {E : Type} {a : ℕ} [Field E] [CMType E]
    {v x : FinPlace E} (v_split : v.IsSplit) (x_split : x.IsSplit) (x_ne : x ≠ v)
    (star_x_ne : star x ≠ v) (H : OpenSubgroup (Gf E (Fin a)))
    {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_one : ∀ k : localCongruence (Fin a) v 0, k.val ∈ localCongruence (Fin a) v 1 → ϑ k = 1) :
    ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ) (U : Finset (FinPlace E)),
      IsTypeLevel v_split ϑ x H.1 K χ U := by
  classical
  -- Off `v` the level is the group of integral points whose part off `x` lies in `H`.
  obtain ⟨S, x_off, star_x_off, S_min, S_level⟩ := exists_inf_trivialOn_le_offPartComap x_split H
  obtain ⟨K, χ, K_level, χ_near, K_off, χ_off, K_at⟩ :=
    exists_isLevel_of_localCongruence_hom v_split (offPartComap x_split H) ϑ_one
  refine ⟨K, χ, insert v S, K_level, χ_near, K_at, fun k k_v k_x ↦ ⟨?_, χ_off k k_v⟩, ?_,
    mem_insert_self v S, by simp [x_off, x_ne], by simp [star_x_off, star_x_ne], ?_⟩
  · have k_mem : k.val ∈ offPartComap x_split H := (K_off k (K_level.le k.prop) k_v).1 k.prop
    simpa [k_x, offPartComap] using k_mem
  · rintro k ⟨k_int, k_off⟩
    obtain ⟨k_v, k_S⟩ : atPlace v k = 1 ∧ ∀ w ∈ S, atPlace w k = 1 := by simpa using k_off
    have k_mem : k ∈ K := (K_off k k_int k_v).2 (S_level ⟨k_int, mem_trivialOn.2 k_S⟩)
    exact ⟨k_mem, χ_off ⟨k, k_mem⟩ k_v⟩
  · intro w v_ne star_v_ne x_ne_w star_x_ne_w le_H
    obtain ⟨w_off, star_w_off⟩ := S_min w x_ne_w star_x_ne_w le_H
    have star_w_ne : star w ≠ v := fun h ↦ star_v_ne (star_eq_iff_star_eq.mp h)
    exact ⟨by simp [w_off, v_ne.symm], by simp [star_w_off, star_w_ne]⟩

/-- For a level `K` with character `χ` that is spherical off `U`, the forms of type `χ` and weight
`μ` are spanned by those that are Hecke eigenforms off `U` (`New.IsSphericalOff`). -/
private lemma New.GaloisRep.IsTypeLevel.levelSpace_le_span {E : Type} {a : ℕ} [Field E]
    [CMType E] {v x : FinPlace E} {v_split : v.IsSplit} {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    {H K : Subgroup (Gf E (Fin a))} {χ : K →* ℂ} {U : Finset (FinPlace E)}
    (hK : IsTypeLevel v_split ϑ x H K χ U) (μ : Weight E) :
    levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ ≤
      Submodule.span ℂ {g ∈ levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ |
        ∃ Q : FinPlace E → ℂ[X], IsSphericalOff U g.val Q} := by
  have le_sph : levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ ≤
      levelSpace ((stdSpace E (Fin a)).formTranslation μ)
        (stdLevel E (Fin a) ⊓ trivialOn (Fin a) U) := by
    rintro g hg ⟨k, k_off⟩
    obtain ⟨k_mem, χ_k⟩ := hK.exists_mem_of_trivialOn k k_off
    simpa [χ_k] using hg ⟨k, k_mem⟩
  have : Module.Finite ℂ (levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ) :=
    (stdSpace E (Fin a)).finite_formTranslation_levelSpace μ hK.isLevel.isOpen χ
  refine le_span_isSphericalOff _ le_sph fun y hy y_off star_off j g hg ↦ ?_
  exact heckeSplit_mem_levelSpace hy j (levelSpace_le_sphericalAt y_off star_off (le_sph hg))
    hK.isLevel.le hg

/-- Let `a` be odd, and let `v` and `x` lie over the split place of `QuadField D` below `z`, apart
from `u` and from each other. Let `u` lie over a split place of `QuadField D` prime to `D`, and let
`u = z` if `u` is above `ℓ`. Let the level `K` with character `χ` have the cuspidal type `ϑ` at `v`,
and let the form `g` of type `χ` and weight `μ` have Hecke polynomials `Q` off `U`. Let `μ` agree
with `κ` at the infinite places that induce `u` or its conjugate and be free at the others (the
integers `-∑_{j < h < a} (μ_h + 1)` satisfy `New.HasNoSmallRelations`). Then a continuous
representation has characteristic polynomials `Q` at most Frobenius elements and, if `u` and its
conjugate are off `U`, satisfies the spherical clause at `u` with the jumps of `κ`. -/
private lemma New.GaloisRep.exists_rep_of_free_weight {ℓ : ℕ} {E : Type} {a D : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E]
    [HasQuadSubfield D E] (ha : Odd a) {z u v x : FinPlace E} {θ θ' : Ω →+* PadicAlgCl ℓ}
    (hv : IsPlaceApart D z u u v θ') (hx : IsPlaceApart D z v u x θ)
    (u_split : IsSplitPrimeToDisc (u.below (QuadField D))) (huz : ↑ℓ ∈ u.asIdeal → u = z)
    {κ μ : Weight E}
    (μ_eq : ∀ τ : NumberField.InfinitePlace E,
      InducesPlacePair (l := ℓ) u τ → μ.1 τ = κ.1 τ ∧ μ.2 τ = κ.2 τ)
    (μ_free : ∀ τ : NumberField.InfinitePlace E, ¬InducesPlacePair (l := ℓ) u τ →
      HasNoSmallRelations fun j : Fin a ↦ -∑ h ∈ Finset.Ioo ↑j a, (μ.1 τ h + 1))
    {v_split : v.IsSplit} {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_type : Variety.IsCuspidalType (localCongruence (Fin a) v 0) ϑ)
    {H K : Subgroup (Gf E (Fin a))} {χ : K →* ℂ} {U : Finset (FinPlace E)}
    (hK : IsTypeLevel v_split ϑ x H K χ U) {g : (stdSpace E (Fin a)).forms μ}
    (hg : g ∈ levelSpace ((stdSpace E (Fin a)).formTranslation μ) K χ) {Q : FinPlace E → ℂ[X]}
    (hQ : IsSphericalOff U g.val Q) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧
      (∀ᶠ p : FrobeniusDatum E in mostFrobenii E, (r p.frob).val.charpoly = (Q p.place).map ιℓ) ∧
      (u ∉ U ∧ star u ∉ U → IsSphericalAbove r Eq (jumps κ a) u ((Q u).map ιℓ)) := by
  -- The matrices `≡ 1` modulo `v`, placed at `v`, lie in `K` and act on `g` by `ϑ`.
  have g_type (j : localCongruence (Fin a) v 0) :
      rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) μ.1 → ℂ)
        (ofSplitPlace v_split j.val) g.val = ϑ j • g.val := by
    obtain ⟨k, k_eq, χ_eq⟩ := hK.exists_eq_ofSplitPlace j
    simpa [k_eq, χ_eq] using congrArg Subtype.val (hg k)
  -- The weight `μ` is free at the infinite place given by `θ`, so its jumps there are free.
  obtain ⟨e, e_free, e_mem⟩ : ∃ e : Fin a → ℤ, HasNoSmallRelations e ∧
      ∀ i : Fin a, e i ∈ jumps μ a (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))) :=
    (μ_free _ hx.not_inducesPlacePair).exists_mem_jumps
  have x_below : x.below (QuadField D) = v.below (QuadField D) := hx.below_eq.trans hv.below_eq.symm
  have u_below (hu : ↑ℓ ∈ u.asIdeal) : u.below (QuadField D) = v.below (QuadField D) := by
    rw [huz hu, hv.below_eq]
  obtain ⟨r, r_cont, r_frob, r_sph⟩ :=
    exists_rep_of_cuspidal_type ha g.prop hQ hK.mem hv.isSplitPrimeToDisc ϑ_type g_type
      ⟨hK.notMem, hK.star_notMem, x_below⟩ hx.placeOfEmb_eq e_free e_mem u ⟨u_split, u_below⟩
  refine ⟨r, r_cont, r_frob, fun hu A hA ↦ ?_⟩
  -- Over `u` the weights `μ` and `κ` agree, so they have the same jumps.
  obtain ⟨r_good, r_jump, r_poly⟩ := r_sph hu hA
  refine ⟨r_good, r_jump.congr hA fun σ hσ ↦ ?_, r_poly⟩
  obtain ⟨h_columns, h_det⟩ := μ_eq _ (inducesPlacePair_mk u σ hσ)
  simp [jumps, h_columns, h_det]

/-- Let `f` be an eigenform with polynomials `P`, and let the continuous `r i` have characteristic
polynomials `Q i` at most Frobenius elements. Let the monoid `N` of an approximation contain, at
each split place `w` prime to `ℓ` with `w` and its conjugate off `U`, the pairs formed by the
coefficients of the Hecke polynomial of `f` and of the `Q i w`, with the sign changed. Then some `R`
is attached to `P`, and the pairs of the traces of `R` and of the `r i` lie in `N`. -/
private lemma New.GaloisRep.exists_attached_of_coeff_mem {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a]
    {s : Set.Ioi (0 : ℝ) → ℕ} {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N) {κ : Weight E}
    {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ∈ (stdSpace E (Fin a)).forms κ)
    {P : FinPlace E → ℂ[X]} (h_eig : IsEigenform f P)
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → FinPlace E → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_frob : ∀ i : (η : Set.Ioi 0) × Fin (s η), ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.charpoly = (Q i p.place).map ιℓ) {U : Finset (FinPlace E)}
    (coeff_mem : ∀ (w : FinPlace E) (hw : star w ≠ w) (X : ℂ[X]) (j : ℕ),
      w ∉ U → star w ∉ U → ↑ℓ ∉ w.asIdeal → HasHeckePolyAt f w hw X →
      (-ιℓ (X.coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦ -ιℓ ((Q i w).coeff j)) ∈ N) :
    ∃ R : GalRep ℓ E (Fin a),
      Attached P R ∧
      ∀ g : Gal(Ω/E),
        ((R g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N := by
  obtain ⟨hf_ne, h_hecke⟩ := h_eig
  -- The values of `f` lie in a finite, so complete, extension `L` of `ℚ_ℓ`.
  obtain ⟨L, L_finite, hL⟩ : ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), Module.Finite ℚ_[ℓ] L ∧
      ∀ (g : Gf E (Fin a)) (i : WeylIndex (Fin a) κ.1), ιℓ (f g i) ∈ L :=
    exists_padic_field_of_form_values hf
  obtain ⟨g₀, i₀, hf₀⟩ : ∃ (g : Gf E (Fin a)) (i : WeylIndex (Fin a) κ.1), f g i ≠ 0 := by
    simpa [funext_iff] using hf_ne
  -- `d p j` is the pair of coefficients as an element of `N`, when it lies in `N`.
  let pair (p : FrobeniusDatum E) (j : ℕ) :
      PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ) :=
    (-ιℓ ((P p.place).coeff j), fun i ↦ -ιℓ ((Q i p.place).coeff j))
  have exists_lift (p : FrobeniusDatum E) (j : ℕ) (h_mem : pair p j ∈ N) :
      ∃ d : N, d.val = pair p j := ⟨⟨pair p j, h_mem⟩, rfl⟩
  choose! d hd using exists_lift
  -- Most Frobenius elements are at places off `U` and prime to `ℓ`.
  have most_frob : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (P p.place).IsMonicOfDegree a ∧
      -ιℓ ((P p.place).coeff (a - 1)) ∈ L ∧
      ∀ j : ℕ, (d p j).val = pair p j := by
    refine eventually_mostFrobenii ((eventually_notMem_star_notMem ℓ U).and h_hecke) ?_
    rintro p ⟨⟨p_off, star_off, p_prime⟩, h_at⟩
    obtain ⟨p_split, p_hecke⟩ := h_at p.prime_q
    exact ⟨by simpa using p_hecke.isMonicOfDegree hf_ne, neg_mem (p_hecke.coeff_pred_mem hL hf₀),
      fun j ↦ hd p j (coeff_mem p.place p_split _ j p_off star_off p_prime p_hecke)⟩
  exact exists_attached_of_isApproximatingMonoid apx r_cont r_frob
    L.toSubmodule.complete_of_finiteDimensional d
    most_frob

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `E` be a CM field containing a primitive 5040th root of unity and `ℚ(√−D)`, with
`D ≡ 3 mod 4`, and let `a` be odd. Suppose `u` and every place above `ℓ` lie over primes of `ℚ(√−D)`
that split (`New.GaloisRep.IsSplitPrimeToDisc`). Then every eigenform of any weight on the standard
definite unitary group of rank `a` has an attached Galois representation. If the form is spherical
at `u`, every representation attached to its Hecke polynomials satisfies the local conditions
`IsCompatibleAt` at every place of `Ω` over `u` (`New.GaloisRep.SphericalCompat`): it is good there,
has the jumps of the weight and, if `u` is split, the Hecke polynomial kills geometric Frobenius. -/
lemma New.GaloisRep.sphericalCompat_of_split {ℓ : ℕ} {E : Type} {a D : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E] (ha : Odd a)
    [HasQuadSubfield D E] {u : FinPlace E}
    (hsp : ∀ v : FinPlace E,
      ↑ℓ ∈ v.asIdeal ∨ v = u → IsSplitPrimeToDisc (v.below (QuadField D))) :
    SphericalCompat (ℓ := ℓ) E (Fin a) a u := by
  classical
  -- Approximate the `ℓ`-adic model of `f` by eigenforms that are wildly ramified at a place `v`
  -- above `ℓ` and whose weights equal `κ` at the infinite places that induce `u` or its conjugate
  -- and are free at the others; these have representations by `exists_rep_of_free_weight`.
  -- The limit of their traces is a trace, and `isCompatibleAt_of_isApproximatingMonoid` carries the
  -- local clauses over to it.
  intro P κ f hf h_eig
  have : NeZero a := .of_pos ha.pos
  -- Places `v`, `x` above `ℓ`, over one split place of `QuadField D`, apart from each other and
  -- from `u` up to conjugation.
  obtain ⟨z, hz, huz⟩ : ∃ z : FinPlace E, ↑ℓ ∈ z.asIdeal ∧ (↑ℓ ∈ u.asIdeal → u = z) := by
    by_cases hu : ↑ℓ ∈ u.asIdeal
    · exact ⟨u, hu, fun _ ↦ rfl⟩
    · obtain ⟨z, hz⟩ := FinPlace.exists_natCast_mem E ℓ
      exact ⟨z, hz, fun hu' ↦ absurd hu' hu⟩
  obtain ⟨v, θ', hv⟩ := exists_place_apart hz (hsp z (.inl hz)) u u
  obtain ⟨x, θ, hx⟩ := exists_place_apart hz (hsp z (.inl hz)) v u
  have v_split : v.IsSplit := hv.isSplitPrimeToDisc.isSplit_of_below
  have x_split : x.IsSplit := hx.isSplitPrimeToDisc.isSplit_of_below
  -- `ϑ`: a cuspidal type on the matrices `≡ 1` modulo `v`, trivial on those `≡ 1` modulo `v ^ 2`
  obtain ⟨ϑ, ϑ_type, ϑ_one⟩ := Variety.exists_isCuspidalType v a
  -- `K` is a level and `χ` a character of `K` that is `ϑ` at `v`; away from `v` and `x` the level
  -- fixes `f`.
  let stab : OpenSubgroup (Gf E (Fin a)) := ⟨rightStabilizer f, hf.1⟩
  obtain ⟨K, χ, U, hK⟩ : ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ) (U : Finset (FinPlace E)),
      IsTypeLevel v_split ϑ x (rightStabilizer f) K χ U :=
    exists_isTypeLevel v_split x_split hx.ne_left hx.star_ne_left stab ϑ_one
  -- Hecke operators `T y hy j` that do not increase the sup norm (`hT`). On the model of a form
  -- with polynomial `X` at `y` the eigenvalue is `b y hy j * ιℓ (X.coeff j)` (`hE`), where `b` is
  -- not zero (`hb`) and is `-1` for `y` prime to `ℓ` (`hb'`).
  choose b hb hb' T hT hE using exists_padicModel_hecke_contraction (N := a) (l := ℓ) κ
  -- A seed is a common eigenvector, with polynomials `Q`, that has a representation `r`.
  let Seed : Set (Gf E (Fin a) × WeylIndex (Fin a) κ.1 → PadicAlgCl ℓ) :=
    {F | ∃ (r : GalRep ℓ E (Fin a)) (Q : FinPlace E → ℂ[X]),
      (∀ (y : FinPlace E) (hy : star y ≠ y) (j : ℕ), y ∉ U → star y ∉ U →
        (↑ℓ ∈ y.asIdeal → y = u) → T y hy j F = (b y hy j * ιℓ ((Q y).coeff j)) • F) ∧
      Continuous r ∧
      (∀ᶠ p : FrobeniusDatum E in mostFrobenii E, (r p.frob).val.charpoly = (Q p.place).map ιℓ) ∧
      (u ∉ U ∧ star u ∉ U →
        IsSphericalAbove r Eq (jumps κ a) u ((Q u).map ιℓ) ∧ (star u ≠ u → (Q u).natDegree = a))}
  -- The model of `f` is a uniform limit of combinations of models of forms of type `χ`, whose
  -- weights `μ` are free except at the infinite places that induce the pair of `u`.
  have mem_closure : padicModel κ κ 1 f ∈ uniformClosure Seed := by
    refine padicModel_mem_uniformClosure κ hK.isLevel hK.eventuallyEq_one
      {σ | ¬InducesPlacePair u σ} ⟨f, hf⟩ (fun k hk ↦ ?_) fun μ g₀ hg₀ μ_eq μ_free M hM ↦ ?_
    · -- Such a `k` is `1` at `v` and at `x`, so it fixes `f` and `χ k = 1`.
      exact hK.mem_of_atPlace_eq_one k
        (hv.inducesPlacePair.atPlace_eq_one v (hk _ hv.not_inducesPlacePair))
        (hx.inducesPlacePair.atPlace_eq_one x (hk _ hx.not_inducesPlacePair))
    -- The forms of type `χ` and weight `μ` are spanned by Hecke eigenforms `g` off `U`.
    refine Submodule.mapsTo_span (f := (padicModel κ μ M).domRestrict _) ?_
      (hK.levelSpace_le_span μ hg₀)
    rintro g ⟨hg, Q, hQ⟩
    obtain ⟨r, r_cont, r_frob, r_sph⟩ :=
      exists_rep_of_free_weight ha hv hx (hsp u (.inr rfl)) huz
        (fun τ hτ ↦ μ_eq τ (not_not_intro hτ)) μ_free ϑ_type hK hg hQ
    obtain ⟨g_ne, -, g_hecke⟩ := hQ
    refine ⟨r, Q, fun y hy j h₁ h₂ h₃ ↦ ?_, r_cont, r_frob, fun hu ↦ ⟨r_sph hu, fun h ↦ ?_⟩⟩
    · -- The matrix `M` intertwines the two weights at `y`, so `T y hy j` has the eigenvalue wanted.
      refine hE y hy j M _ (g_hecke y hy h₁ h₂) fun _ ↦ hM _ fun _ h_not_over ↦ ?_
      exact padicComponents_ofSplitPlace _ _ _ fun hℓ ↦ by rwa [h₃ hℓ]
    · simpa using ((g_hecke u h hu.left hu.right).isMonicOfDegree g_ne).natDegree_eq
  -- So there are seeds `y i` and a closed monoid `N` of pairs on which the first entry is the
  -- limit of combinations of the others. It contains the pairs of eigenvalues of the `T w hw j`.
  obtain ⟨s, t, N, apx, y, mem_N⟩ :=
    exists_isApproximatingMonoid_of_mem_uniformClosure (padicModel_one_ne_zero h_eig.1) mem_closure
  choose r Q y_eig y_cont y_frob y_sph using fun i ↦ (y i).2
  have pair_mem (w : FinPlace E) (hw : star w ≠ w) (X : ℂ[X]) (j : ℕ) (h₁ : w ∉ U)
      (h₂ : star w ∉ U) (h₃ : ↑ℓ ∈ w.asIdeal → w = u) (hX : HasHeckePolyAt f w hw X) :
      (b w hw j * ιℓ (X.coeff j), fun i ↦ b w hw j * ιℓ ((Q i w).coeff j)) ∈ N :=
    mem_N _ ⟨T w hw j, hT w hw j, hE w hw j 1 X hX (by simp [← map_mul]),
      fun i ↦ y_eig i w hw j h₁ h₂ h₃⟩
  -- At places prime to `ℓ` the constant `b` is `-1`.
  have neg_pair_mem (w : FinPlace E) (hw : star w ≠ w) (X : ℂ[X]) (j : ℕ) (h₁ : w ∉ U)
      (h₂ : star w ∉ U) (hℓ : ↑ℓ ∉ w.asIdeal) (hX : HasHeckePolyAt f w hw X) :
      (-ιℓ (X.coeff j), fun i ↦ -ιℓ ((Q i w).coeff j)) ∈ N := by
    simpa only [hb' w hw j hℓ, neg_one_mul] using
      pair_mem w hw X j h₁ h₂ (fun h ↦ absurd h hℓ) hX
  obtain ⟨R, attached, R_mem⟩ :=
    exists_attached_of_coeff_mem apx hf h_eig y_cont y_frob neg_pair_mem
  -- Any attached `ρ` has the trace of `R`, the limit of combinations of the traces of the `r i`.
  refine ⟨⟨R, attached⟩, fun ρ hρ f_sph A hA ↦ ?_⟩
  have u_good : u ∉ U ∧ star u ∉ U :=
    hK.notMem_of_maxCompactAt_le u hv.ne_right hv.star_ne_right hx.ne_right hx.star_ne_right
      fun g hg ↦ mem_rightStabilizer.2 (by simpa [funext_iff] using f_sph ⟨g, hg⟩)
  have coeff_mem (u_split : star u ≠ u) (X : ℂ[X]) (hX : HasHeckePolyAt f u u_split X) (j : ℕ) :
      ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧
        (c * ιℓ (X.coeff j), fun i ↦ c * ιℓ ((Q i u).coeff j)) ∈ N :=
    ⟨b u u_split j, hb u u_split j,
      pair_mem u u_split X j u_good.left u_good.right (fun _ ↦ rfl) hX⟩
  have trace_mem (g : Gal(Ω/E)) : ((ρ g).val.trace, fun i ↦ (r i g).val.trace) ∈ N := by
    simpa [hρ.trace_eq attached g rfl] using R_mem g
  exact isCompatibleAt_of_isApproximatingMonoid apx h_eig.1 y_cont (fun i ↦ (y_sph i u_good).1)
    (fun u_split i ↦ (y_sph i u_good).2 u_split) coeff_mem hρ.continuous hρ.isTraceNondeg
    trace_mem hA

end OddRank

end GrhPort2

-- Lib.GaloisRep.Main.OddRank
section GrhPort3

/-!
# Attached Galois representations in odd rank and their descent along weak base change

This file proves that eigenforms on the definite space `New.stdSpace` of odd rank over stably
unramified CM fields have attached Galois representations. It first proves a descent result along
a step of weak base change. The general odd-rank case is then reduced to the split case of
`Lib.GaloisRep.Main.SplitCase` by quadratic base changes, whose representations are glued on open
subgroups of the Galois group.

## Main definitions and results

* `New.IsWeakBaseChange.hasHeckePolyAt_of_decompGroup_le`: along a step of weak base change from f
  to f', at a split place off S and its conjugate whose decomposition group lies in the open
  subgroup N of the step, the Hecke polynomial of f passes to f'.
* `New.IsWeakBaseChange.attached_comp_stepKerInclusion`: a representation r' attached to f',
  restricted to N (`New.QZChar.stepKer`), is attached to the polynomials of f.
* `New.IsWeakBaseChange.descendsAt`: the local conditions on r' pass to every representation
  attached to f (`New.GaloisRep.DescendsAt`).
* `New.GaloisRep.sphericalCompat_of_odd`: the statement `New.GaloisRep.SphericalCompat` (an
  eigenform has an attached Galois representation, and every attached representation is compatible
  at a spherical place w) for the definite space `New.stdSpace` of odd rank over a stably unramified
  CM field (`New.HasPrimitiveRoot5040`). The split case is applied to base changes of f along
  quadratic steps. The representations obtained on open subgroups are glued
  (`New.GaloisRep.exists_attached_of_open_subgroups`), and the local properties at w descend from
  one step (`New.IsWeakBaseChange.isCompatibleAt_of_attached`).

Notions from other files:
* `New.IsWeakBaseChange` μ Z f f': the set Z is finite and, for u above w ∉ Z ∪ Z̄, sphericity
  passes from f to f' at `New.IsStepUnramifiedAt` places, and Hecke polynomials pass from f to f' at
  `New.IsMatched` places.
* `New.IsEigenform`: f ≠ 0, and almost all places w of prime norm are split and f has the Hecke
  polynomial P w at w.
* `New.GaloisRep.Attached` P r i: r is continuous with non-degenerate trace form, i (by default the
  identity) is an open map to Gal(Ω/E), and at most Frobenius elements the characteristic
  polynomials of r are ℓ-adically close to those given by P.

## Relation to the literature

Galois representations attached to forms on definite unitary groups. The form proved
is for the standard definite unitary group of odd rank over a stably unramified CM field
(`New.HasPrimitiveRoot5040`). At a place whose local compact group fixes the form,
each attached ℓ-adic representation is unramified or crystalline with the Hodge–Tate jumps of the
weight, and each Hecke polynomial there kills geometric Frobenius. Here "attached" asks, beyond
continuity and a non-degenerate trace form, only that Hecke polynomials are ℓ-adically close to
characteristic polynomials at most Frobenius elements. The construction uses ℓ-adic limits, and
quadratic base changes whose representations are glued on open subgroups of the Galois group.
Source: Chenevier, Harris, Construction of automorphic Galois
representations II, Camb. J. Math. 1 (2013), Thm 3.2.3; with Labesse, Changement de base CM et
séries discrètes (2011), Cor. 5.3, and Barnet-Lamb, Gee, Geraghty, Taylor, Potential automorphy and
change of weight (2014), Thm 2.1.1.
-/

/-!
## Descent along a step of weak base change

A continuous character χ of Gal(Ω/E) with values in ℚ/ℤ gives the field L = `New.QZChar.stepField` χ
cut out by g ↦ χ g + χ (gᶜ), the idele character `New.QZChar.ideleChar` χ, and the open subgroup
N = `New.QZChar.stepKer` χ = Gal(Ω/L) ∩ ker χ of Gal(Ω/E).

Places of Ω are valuation subrings A (`New.IsPlaceOver`, decomposition group `New.decompGroup`).
-/

namespace New

open NumberField Subgroup GaloisRep QZChar

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n M M' : Type} [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  {χ : QZChar Gal(Ω/E)} {f : Gf E n → M → ℂ} {f' : Gf (stepField χ) n → M' → ℂ}
  {S : Set (FinPlace E)} {P : FinPlace E → Polynomial ℂ}
  {P' : FinPlace (stepField χ) → Polynomial ℂ} {r' : GalRep ℓ (stepField χ) n}

/-- The subgroup Gal(Ω/L) ∩ ker χ of Gal(Ω/E), where L = `New.QZChar.stepField` χ: the elements
killed by χ and by its symmetrisation. -/
noncomputable abbrev QZChar.stepKer (χ : QZChar Gal(Ω/E)) : Subgroup Gal(Ω/E) :=
  ker (symmetrise χ) ⊓ ker χ

lemma QZChar.isOpen_stepKer (χ : QZChar Gal(Ω/E)) : (stepKer χ).IsOpen :=
  (isOpen_ker (symmetrise χ)).inter (isOpen_ker χ)

lemma QZChar.stepKer_le_fixingSubgroup (χ : QZChar Gal(Ω/E)) :
    stepKer χ ≤ (stepField χ).fixingSubgroup :=
  fun s hs x ↦ x.prop ⟨s, (mem_inf.1 hs).1⟩

/-- The inclusion of Gal(Ω/L) ∩ ker χ in Gal(Ω/L), where L = `New.QZChar.stepField` χ. -/
noncomputable def QZChar.stepKerInclusion (χ : QZChar Gal(Ω/E)) :
    stepKer χ →* Gal(Ω/stepField χ) :=
  (stepField χ).fixingSubgroupEquiv.toMonoidHom.comp (inclusion (stepKer_le_fixingSubgroup χ))

/-- The local conditions at the valuation subring A of Ω pass from the representation r' of
Gal(Ω/L), where L = `New.QZChar.stepField` χ, to the representation r of Gal(Ω/E). -/
structure GaloisRep.DescendsAt (χ : QZChar Gal(Ω/E)) (r' : GalRep ℓ (stepField χ) n)
    (r : GalRep ℓ E n) (A : ClosurePlace) : Prop where
  /-- If r' is of finite type at A, so is r. -/
  isFiniteTypeAt (h : IsFiniteTypeAt r' A) : IsFiniteTypeAt r A
  /-- If r' has the jumps of the weight κ pulled back to L, in rank m, then r has those of κ. -/
  hasJumpsAt {κ : Weight E} (m : ℕ) (h : HasJumpsAt r' A (jumps κ.baseChange m)) :
    HasJumpsAt r A (jumps κ m)
  /-- For s in Gal(Ω/L) ∩ ker χ, a polynomial that kills the image of s in Gal(Ω/L) for r' kills s
  for r. -/
  polyKillsAt (s : stepKer χ) (Q : Polynomial (PadicAlgCl ℓ))
    (h : PolyKillsAt r' A (stepKerInclusion χ s) Q) : PolyKillsAt r A s.val Q

/-- If the decomposition group of a place `A` of the closure above `w` is killed by `χ` and by its
symmetrisation, so that it fixes the field of the step, then `w` is matched: `ideleChar χ` is
trivial on the local ideles at `w`, and `w` splits completely in the field of the step. -/
lemma IsPlaceOver.isMatched_of_decompGroup_le {A : ClosurePlace} {w : FinPlace E}
    (hA : IsPlaceOver A w) (h_dec : decompGroup Gal(Ω/E) A ≤ stepKer χ) :
    IsMatched (stepField χ) (ideleChar χ) w := by
  refine ⟨fun x ↦ ?_, hA.q_eq_and_comap_ne_self_of_decompGroup_le (h_dec.trans inf_le_left)⟩
  simp [(hA.artinAt_trivial_iff_decompGroup_le χ).2 (h_dec.trans inf_le_right)]

/-- Let `f'` be a weak base change of `f` to the field `stepField χ`, off `S` and its conjugate.
Let the place `A` of `Ω` lie over a split place `w` of `E` outside these sets, with
decomposition group killed by `χ` and by its symmetrisation. If `f` has the Hecke polynomial `Q`
at `w`, then every place `u` of `stepField χ` above `w` has the norm of `w` and is split, and `f'`
has the Hecke polynomial `Q` at `u`. -/
lemma IsWeakBaseChange.hasHeckePolyAt_of_decompGroup_le
    (hs : IsWeakBaseChange (ideleChar χ) S f f') {w : FinPlace E} (h_off : w ∉ S.conjClosure)
    {A : ClosurePlace} (hA : IsPlaceOver A w) (h_dec : decompGroup Gal(Ω/E) A ≤ stepKer χ)
    {u : FinPlace (stepField χ)} (h_below : u.below E = w)
    {hw : w.IsSplit} {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) :
    u.q = w.q ∧ ∃ hu : u.IsSplit, HasHeckePolyAt f' u hu Q := by
  have h_matched : IsMatched (stepField χ) (ideleChar χ) w := hA.isMatched_of_decompGroup_le h_dec
  exact ⟨(h_matched.2 u h_below).1, (hs.2 w h_off u h_below).2 h_matched hw Q hQ⟩

/-- A nonzero function has at most one Hecke polynomial at a split place. -/
lemma HasHeckePolyAt.unique (hf : f ≠ 0) {w : FinPlace E} {hw hw' : w.IsSplit}
    {Q Q' : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) (hQ' : HasHeckePolyAt f w hw' Q') :
    Q = Q' := by
  obtain ⟨-, t, rfl, ht⟩ := hQ
  obtain ⟨-, t', rfl, ht'⟩ := hQ'
  have h_eq : t = t' := funext fun j ↦ smul_left_injective ℂ hf ((ht j).symm.trans (ht' j))
  rw [h_eq]

/-- Let `χ` be a continuous `ℚ/ℤ`-valued character of Gal(Ω/E), and let `L = New.QZChar.stepField χ`
be the fixed field of the kernel of `g ↦ χ g + χ (gᶜ)`. Let `f` and `f'` be eigenforms on the
unitary groups over `E` and `L` with systems of polynomials `P` and `P'`, let `f'` be a weak base
change of `f` off `S` relative to the idele character of `χ`, and let `r'` be attached to `P'`. Then
the restriction of `r'` to the subgroup Gal(Ω/L) ∩ ker χ of Gal(Ω/E) is attached to `P` along the
inclusion of this subgroup in Gal(Ω/E). -/
lemma IsWeakBaseChange.attached_comp_stepKerInclusion
    (hs : IsWeakBaseChange (ideleChar χ) S f f') (hr' : Attached P' r') (he' : IsEigenform f' P')
    (he : IsEigenform f P) :
    Attached P (r'.comp (stepKerInclusion χ)) (stepKer χ).subtype := by
  -- Almost all places with a Frobenius element in `stepKer χ` split in `L` with the same Hecke
  -- polynomial, so the estimate for `r'` above such a place is the estimate wanted.
  let res : Gal(Ω/stepField χ) →* Gal(Ω/E) := AlgEquiv.restrictScalarsHom E
  have h_res : Topology.IsOpenEmbedding res := isOpenEmbedding_galois_restrict res (by simp [res])
  have h_cont : Continuous (stepKerInclusion χ) := h_res.continuous_iff.2 continuous_subtype_val
  have h_normal : (stepKerInclusion χ).range.Normal := by
    rw [stepKerInclusion, MonoidHom.range_comp, inclusion_range]
    exact Normal.map inferInstance _ (stepField χ).fixingSubgroupEquiv.surjective
  have h_nondeg : IsTraceNondeg (r'.comp (stepKerInclusion χ)) :=
    hr'.isTraceNondeg.comp (stepKerInclusion χ) h_normal
  refine ⟨hr'.continuous.comp h_cont, h_nondeg, (isOpen_stepKer χ).isOpenMap_subtype_val,
    fun η hη ↦ ?_⟩
  -- At most Frobenius data of `L`, `f'` has the polynomial given by `P'`.
  have h_most' : ∀ᶠ y : FrobeniusDatum (stepField χ) in mostFrobenii (stepField χ),
      ∃ hy : y.place.IsSplit, HasHeckePolyAt f' y.place hy (P' y.place) :=
    eventually_mostFrobenii he'.2 fun y hy ↦ hy y.prime_q
  -- At most Frobenius data `x` of `E`, `f` has the polynomial `P x.place`, inertia lies in
  -- `stepKer χ`, and neither `x.place` nor its conjugate is in `S`.
  have h_most : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E,
      (∃ hx : x.place.IsSplit, HasHeckePolyAt f x.place hx (P x.place)) ∧
      inertiaGroup Gal(Ω/E) x.valuationSubring ≤ stepKer χ ∧ x.place ∉ S.conjClosure :=
    eventually_mostFrobenii
      (he.2.and ((finite_ramified (isOpen_stepKer χ)).and hs.1.conjClosure.compl_mem_cofinite))
      fun x ⟨h_eigen, h_inertia, h_off⟩ ↦ ⟨h_eigen x.prime_q, h_inertia _ x.isPlaceOver, h_off⟩
  filter_upwards [h_most,
    eventually_mostFrobenii_of_isOpenEmbedding h_res (FinPlace.below E)
      ((hr'.eventually_norm_coeff_le hη).and h_most')]
  rintro x ⟨⟨hx_split, h_hecke⟩, h_inertia, h_off⟩ h_above s (hs_eq : s.val = x.frob)
  obtain ⟨u, hu, h_below⟩ := x.isPlaceOver.exists_above (L := stepField χ)
  -- Inertia and the Frobenius element lie in `stepKer χ`, hence so does the decomposition group.
  -- So `x.place` is matched, and `f'` has the polynomial `P x.place` at `u`.
  have h_dec : decompGroup Gal(Ω/E) x.valuationSubring ≤ stepKer χ :=
    x.isPlaceOver.decompGroup_le x.isFrob_inv (isOpen_stepKer χ) h_inertia (by simp [← hs_eq])
  obtain ⟨hq, hu_split, h_hecke_u⟩ :=
    hs.hasHeckePolyAt_of_decompGroup_le h_off x.isPlaceOver h_dec h_below h_hecke
  -- The image of `s` is a geometric Frobenius element of `L` at `u`.
  have hu_prime : u.q.Prime := by simpa [hq] using x.prime_q
  have hu_frob : IsFrob x.valuationSubring u.q (stepKerInclusion χ s)⁻¹ :=
    show IsFrob x.valuationSubring u.q s.val⁻¹ by simpa only [hq, hs_eq] using x.isFrob_inv
  obtain ⟨h_close, hu_split', h_hecke_u'⟩ :=
    h_above ⟨u, x.valuationSubring, stepKerInclusion χ s, hu_prime, hu, hu_frob⟩ h_below hs_eq
  have hP : P' u = P x.place := h_hecke_u'.unique he'.1 h_hecke_u
  simpa only [hP, MonoidHom.comp_apply] using h_close (stepKerInclusion χ s) rfl

/-- Let `χ` be a continuous `ℚ/ℤ`-valued character of `Gal(Ω/E)`, and let
`L = New.QZChar.stepField χ` be the field cut out by `g ↦ χ g + χ (gᶜ)`. Let `f'` on `L` be a weak
base change of `f` off the finite set `S` of places of `E`, relative to the idele character
`exp(2πi χ ∘ Art)`, with both eigenforms for the systems `P'` and `P`. If `r'` is attached to `P'`
and `r` to `P`, then the local conditions at every valuation subring `A` of `Ω` pass from `r'` to
`r` (`New.GaloisRep.DescendsAt`). -/
lemma IsWeakBaseChange.descendsAt (hs : IsWeakBaseChange (ideleChar χ) S f f')
    (hr' : Attached P' r') (he' : IsEigenform f' P') (he : IsEigenform f P) {r : GalRep ℓ E n}
    (hr : Attached P r) (A : ClosurePlace) :
    DescendsAt χ r' r A := by
  classical
  -- On `stepKer χ`, both `r` and `r'` are attached to `P`. So they have the same trace and are
  -- conjugate there, and the local conditions pass.
  let L : IntermediateField E Ω := stepField χ
  let res : Gal(Ω/L) →* Gal(Ω/E) := AlgEquiv.restrictScalarsHom E
  have h_res : Topology.IsOpenEmbedding res := isOpenEmbedding_galois_restrict res (by simp [res])
  have h_att : Attached P (r'.comp (stepKerInclusion χ)) (stepKer χ).subtype :=
    hs.attached_comp_stepKerInclusion hr' he' he
  have h_trace (s : stepKer χ) : (r' (stepKerInclusion χ s)).val.trace = (r s).val.trace :=
    h_att.trace_eq hr s rfl
  have h_normal : (stepKer χ).subtype.range.Normal := by
    rw [range_subtype]
    infer_instance
  obtain ⟨Z, hZ⟩ : ∃ Z : GL n (PadicAlgCl ℓ),
      ∀ s : stepKer χ, (r' (stepKerInclusion χ s)).val * Z = Z * r s :=
    h_att.isTraceNondeg.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) _)
      (hr.isTraceNondeg.comp (stepKer χ).subtype h_normal).hasSemiprimeSpan h_trace
  -- `Z` intertwines `r ∘ res` with `r'` on the neighbourhood `res ⁻¹' stepKer χ` of `1`.
  have h_nhds : res ⁻¹' stepKer χ ∈ nhds 1 :=
    ((isOpen_stepKer χ).preimage h_res.continuous).mem_nhds (stepKer χ).one_mem
  obtain ⟨h_finite, h_jumps, h_kills⟩ := local_clauses_of_retract (A := A) 1 (algebraMap E L)
    (by simp) (by simp [res]) h_res h_nhds (fun g hg ↦ hZ ⟨res g, hg⟩) Z.inv_val
  refine ⟨h_finite, fun {κ} m hm ↦ h_jumps Z.val_inv ?_,
    fun s Q ↦ h_kills (stepKerInclusion χ s) s.prop⟩
  -- `τ` lies in the CM type of `L` exactly when its restriction lies in that of `E`.
  have h_baseChange :
      jumps κ.baseChange m = fun τ : L →+* ℂ ↦ jumps κ m (τ.comp (algebraMap E L)) := by
    ext1 τ
    simp only [jumps, CMTypeOver.eq_chosen_iff (K := E) τ]
    rfl
  rwa [h_baseChange] at hm

/-- Let `f'` be a weak base change of `f` to `stepField χ`, both eigenforms, with `r'` and `r`
attached to their systems of polynomials. Let `A` lie over `w ∉ S ∪ S̄` and let `u` be a place of
`stepField χ` above `w`. If `χ` and its symmetrisation kill inertia at `A`, and also decomposition
when `w` is split, then compatibility of `r'` with `f'` at `u` (`New.GaloisRep.IsCompatibleAt`:
good, with the jumps of the weight in rank `a`, and at a split place each Hecke polynomial kills
geometric Frobenius) gives that of `r` with `f` at `w`. -/
lemma IsWeakBaseChange.isCompatibleAt_of_attached {κ : Weight E} {a : ℕ}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} {f' : Gf (stepField χ) n → WeylIndex n κ.baseChange.1 → ℂ}
    (hs : IsWeakBaseChange (ideleChar χ) S f f') (hr' : Attached P' r')
    (he' : IsEigenform f' P') (he : IsEigenform f P) {r : GalRep ℓ E n} (hr : Attached P r)
    {w : FinPlace E} (h_off : w ∉ S.conjClosure) {A : ClosurePlace} (hA : IsPlaceOver A w)
    (h_ine : inertiaGroup Gal(Ω/E) A ≤ stepKer χ)
    (h_dec : w.IsSplit → decompGroup Gal(Ω/E) A ≤ stepKer χ) {u : FinPlace (stepField χ)}
    (h_below : u.below E = w) (h_compat : IsCompatibleAt f' a u r' A) :
    IsCompatibleAt f a w r A := by
  obtain ⟨h_fin, h_jump, h_poly⟩ := hs.descendsAt hr' he' he hr A
  obtain ⟨h_good, h_jump', h_poly'⟩ := h_compat
  refine ⟨?_, h_jump _ h_jump', fun hw Q hQ s hs_frob ↦ ?_⟩
  · obtain ⟨h_fin', h_one⟩ := isGoodAt_iff.1 h_good
    exact isGoodAt_iff.2 ⟨h_fin h_fin', fun s s_mem ↦ h_poly ⟨s, h_ine s_mem⟩ _ (h_one _ s_mem)⟩
  · -- The split place `w` is matched, so `f'` has the polynomial `Q` above `w`.
    obtain ⟨hq, hu_split, hQ'⟩ :=
      hs.hasHeckePolyAt_of_decompGroup_le h_off hA (h_dec hw) h_below hQ
    exact h_poly ⟨s, inv_mem (h_dec hw hs_frob.1)⟩ _ (h_poly' hu_split Q hQ' _ (by rwa [hq]))

end New

/-! ## The general odd-rank case -/

section QuadraticDescent

open NumberField Ideal Subgroup Module.End New.QZChar

/-- Let `μ` be the character of a step `E' / E` (`New.IsStep`: a CM extension of prime degree with
an idele character), with `E'` stably unramified (`New.HasPrimitiveRoot5040`), and `f` a nonzero
form of weight `κ` over `E`. Some eigenform `F` over `E'`, of the pulled back weight, is a weak
base change of `f` with empty exceptional set (`New.IsWeakBaseChange`). -/
lemma New.GaloisRep.exists_weak_baseChange {E E' n : Type} [Field E] [CMType E] [Field E']
    [Algebra E E'] [CMTypeOver E E'] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E']
    {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep (E := E) E' μ) {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hf : f ∈ (stdSpace E n).forms κ) (hf_ne : f ≠ 0) :
    ∃ (F : (stdSpace E' n).forms κ.baseChange) (P' : FinPlace E' → Polynomial ℂ),
      IsEigenform F.val P' ∧ IsWeakBaseChange μ ∅ f F.val := by
  classical
  -- This is the transfer for trivial local data, whose only operator is the identity; its trace
  -- on a space containing `f ≠ 0` is not zero.
  let π : Representation ℂ Unit ((stdSpace E n).forms κ) :=
    localFormTranslation κ (1 : Unit →* Gf E n)
  have h_id : heckeFun π ⊤ 1 = 1 := by
    have : Unique (Unit ⧸ (⊤ : Subgroup Unit)) :=
      @Unique.mk' _ ⟨1⟩ QuotientGroup.subsingleton_quotient_top
    simp [heckeFun, finsum_unique, π]
  have h_trace : HasNonzeroTraceAround π (heckeFun π ⊤ 1)
      (heckeGenEigenspace π ⊤ ((1 : Unit → Unit → ℂ) ∘ ![]) 0) ⟨f, hf⟩ := by
    intro W hW _
    refine trace_restrict_ne_zero one_ne_zero (fun h_bot ↦ hf_ne ?_) fun x _ ↦ ?_
    · exact congrArg Subtype.val (h_bot.le ⟨by simp [π], hW⟩)
    · exact eigenspace_le_maxGenEigenspace (by simp [h_id])
  obtain ⟨F, P', hF, h_bc, -⟩ := exists_isWeakBaseChange_of_matching (hμ := hμ) ⟨f, hf⟩
    isLocalMatching_empty (o := ![]) (θ := 0) (j₀ := ()) (hj₀ := rfl) (h_comm := by simp)
    (h_stable := nofun) (h_trace := h_trace)
  exact ⟨F, P', hF, h_bc⟩

/-- Let the step given by `χ` be an extension of prime degree with idele character
(`New.IsStep`). If the decomposition group of `A` is killed by the symmetrisation of `χ`, so fixes
the field of the step, and `χ` kills inertia, then the step is unramified at the place below `A`
(`New.IsStepUnramifiedAt`: the extension and the character are unramified at each place above). -/
lemma New.GaloisRep.isStepUnramifiedAt_of_decompGroup_le {E : Type} [Field E]
    [EmbeddedNumberField E] [CMType E]
    {χ : QZChar Gal(Ω/E)} (h_step : IsStep (stepField χ) (ideleChar χ))
    {x : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A x)
    (h_dec : decompGroup Gal(Ω/E) A ≤ QZChar.ker (symmetrise χ))
    (h_inertia : inertiaGroup Gal(Ω/E) A ≤ QZChar.ker χ) :
    IsStepUnramifiedAt (stepField χ) (ideleChar χ) x := by
  rintro v rfl
  -- No nontrivial automorphism of the field of the step fixes `v`, so none is in inertia at `v`.
  obtain ⟨-, comap_ne⟩ := hA.q_eq_and_comap_ne_self_of_decompGroup_le h_dec v rfl
  -- As `χ` kills inertia, it kills the Artin symbols of the local units below `v`.
  have h_units : ∀ z : (LocField (v.below E))ˣ, Valued.v z.val = 1 →
      abelianLift χ (artinAt Gal(Ω/E) (v.below E) z) = 1 :=
    (hA.artinAt_units_trivial_iff_inertiaGroup_le χ).mpr fun _ h ↦ h_inertia h
  refine ⟨h_step.exists_gal_ne_one.imp fun σ hσ ↦
    notMem_inertia_of_comap_ne (comap_ne σ hσ), fun y hy ↦ ?_⟩
  change ideleChar χ (locIdele (v.below E) (localNorm E v y)) = 1
  simp [localNorm, ideleAt, h_units, v_adeleNorm_eq_one, locIdele_mem_idelesUnitOff hy]

/-- Let `ρ₀` on a normal subgroup `N₀` of `Gal(Ω/E)` and the `ρ T` on open normal subgroups `N T`
be attached to the same system `P` along the inclusions (`New.GaloisRep.Attached`: the
representation is continuous with non-degenerate trace form, the inclusion is open, and the
characteristic polynomials are `ℓ`-adically close to those of `P` at most Frobenius elements). Let
`I` be a set such that every subgroup containing `I` meets every coset of `N₀`, and such that each
conjugate of an element of `I` lies in every `N T` and is killed by `ρ T`. If every arithmetic
Frobenius element at a place `A` of `Ω` over a place `y` of prime norm lies in some `N T`, then a
representation of `Gal(Ω/E)` is attached to `P`. -/
lemma New.GaloisRep.exists_attached_of_open_subgroups {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E n : Type} [Field E] [EmbeddedNumberField E] [CMType E] [Fintype n] [DecidableEq n]
    {P : FinPlace E → Polynomial ℂ} {N₀ : Subgroup Gal(Ω/E)} [N₀.Normal]
    {ρ₀ : N₀ →* GL n (PadicAlgCl ℓ)} (hρ₀ : Attached P ρ₀ N₀.subtype)
    {N : ℕ → Subgroup Gal(Ω/E)} [∀ T : ℕ, (N T).Normal] (N_open : ∀ T : ℕ, (N T).IsOpen)
    {ρ : (T : ℕ) → N T →* GL n (PadicAlgCl ℓ)} (hρ : ∀ T : ℕ, Attached P (ρ T) (N T).subtype)
    {I : Set Gal(Ω/E)}
    (h_gen : ∀ H : Subgroup Gal(Ω/E), I ⊆ H → ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N₀)
    (h_kill : ∀ s ∈ I, ∀ (c : Gal(Ω/E)) (T : ℕ),
      ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ (y : FinPlace E) (A : ClosurePlace) (s : Gal(Ω/E)),
      y.q.Prime → IsPlaceOver A y → IsFrob A y.q s → ∃ T : ℕ, s ∈ N T) :
    ∃ R : GalRep ℓ E n, Attached P R := by
  -- Extend `ρ₀` by `1` on the largest normal subgroup `K` inside the kernels of all the `ρ T`.
  let K : Subgroup Gal(Ω/E) := (⨅ T : ℕ, (ρ T).ker.map (N T).subtype).normalCore
  -- `ρ₀` and `ρ T` are attached to the same `P`, so where both are defined they have the same
  -- traces and are conjugate, by `Q T`; and `ρ T` is trivial on `K`.
  have exists_conj (T : ℕ) : ∃ Q : GL n (PadicAlgCl ℓ), ∀ g : ↥(N₀ ⊓ N T),
      (ρ₀ (inclusion inf_le_left g)).val * Q = Q * ρ T (inclusion inf_le_right g) := by
    have normal_range {M : Subgroup Gal(Ω/E)} (h_le : N₀ ⊓ N T ≤ M) :
        (inclusion h_le).range.Normal := by
      rw [inclusion_range]
      infer_instance
    have h_left : IsTraceNondeg (ρ₀.comp (inclusion (inf_le_left : N₀ ⊓ N T ≤ N₀))) :=
      hρ₀.isTraceNondeg.comp _ (normal_range inf_le_left)
    have h_right : IsTraceNondeg ((ρ T).comp (inclusion (inf_le_right : N₀ ⊓ N T ≤ N T))) :=
      (hρ T).isTraceNondeg.comp _ (normal_range inf_le_right)
    have h_trace (g : ↥(N₀ ⊓ N T)) :
        (ρ₀ (inclusion inf_le_left g)).val.trace = (ρ T (inclusion inf_le_right g)).val.trace :=
      hρ₀.trace_eq (hρ T) _ rfl
    exact h_left.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) _) h_right.hasSemiprimeSpan
      h_trace
  choose Q hQ using exists_conj
  have h_conj (T : ℕ) (g : N T) (y : Gal(Ω/E)) (hy : y ∈ K) (hgy : g.val * y ∈ N₀) :
      ρ₀ ⟨g.val * y, hgy⟩ = Q T * ρ T g * (Q T)⁻¹ := by
    obtain ⟨y, hy_ker, rfl⟩ := mem_iInf.1 (normalCore_le _ hy) T
    have h_mul : ρ T g = ρ T (g * y) := by rw [map_mul, MonoidHom.mem_ker.1 hy_ker, mul_one]
    rw [h_mul]
    exact eq_mul_inv_of_mul_eq (Units.ext (hQ T ⟨g.val * y, hgy, (g * y).prop⟩))
  have I_subset : I ⊆ (K : Set Gal(Ω/E)) := by
    refine fun s hs c ↦ mem_iInf.2 fun T ↦ ?_
    obtain ⟨h_mem, h_one⟩ := h_kill s hs c T
    exact ⟨⟨c * s * c⁻¹, h_mem⟩, h_one, rfl⟩
  -- So for every `g` there is `σ g ∈ K` with `g * σ g ∈ N₀`. As `ρ₀` kills `K ⊓ N₀`, the map
  -- `R g = ρ₀ (g * σ g)` is a homomorphism that extends `ρ₀`.
  choose σ σ_mem mul_σ_mem using h_gen K I_subset
  have ρ₀_kills (y : N₀) (hy : y.val ∈ K) : ρ₀ y = 1 := by
    simpa using h_conj 0 1 y hy (by simp)
  have ρ₀_congr {x z : N₀} (h : (z.val : Gal(Ω/E) ⧸ K) = x.val) : ρ₀ x = ρ₀ z :=
    ρ₀.eq_iff.2 (ρ₀_kills (z⁻¹ * x) (QuotientGroup.eq.1 h))
  have ρ₀_mul (g g' : Gal(Ω/E)) : ρ₀ ⟨g * g' * σ (g * g'), mul_σ_mem (g * g')⟩ =
      ρ₀ ⟨g * σ g, mul_σ_mem g⟩ * ρ₀ ⟨g' * σ g', mul_σ_mem g'⟩ := by
    rw [← map_mul]
    exact ρ₀_congr (by simp [σ_mem])
  let R : GalRep ℓ E n := .mk' (fun g ↦ ρ₀ ⟨g * σ g, mul_σ_mem g⟩) ρ₀_mul
  have R_eq (x : N₀) : ρ₀ x = R x := ρ₀_congr (by simp [σ_mem])
  -- `R` agrees with `ρ₀` on the open subgroup `N₀`, and both have the same image.
  have R_cont : Continuous R := by
    have h_cont : Continuous fun x : N₀ ↦ R x := hρ₀.continuous.congr R_eq
    exact continuous_of_continuousAt_one R fun W hW ↦
      hρ₀.isOpenMap.nhds_le 1 (h_cont.tendsto 1 hW)
  have R_nondeg : IsTraceNondeg R := by
    intro x hx h_zero
    have h_range : (Set.range fun g : Gal(Ω/E) ↦ (R g).val) ⊆
        Set.range fun g : N₀ ↦ (ρ₀ g).val := by simp [R, Set.range_subset_iff]
    exact hρ₀.isTraceNondeg x (Submodule.span_mono h_range hx) fun g ↦ by rw [R_eq, h_zero]
  have R_conj (T : ℕ) (g : N T) : R g = Q T * ρ T g * (Q T)⁻¹ :=
    h_conj T g (σ g) (σ_mem g) (mul_σ_mem g)
  refine ⟨R, R_cont, R_nondeg, .id, fun η hη V hV hV_ne ↦ ?_⟩
  -- By Chebotarev `V` holds a Frobenius element at a place of prime norm, so `V` meets some
  -- `N T`. The estimate for `ρ T` on an open part `O` of `V ∩ N T` passes to its conjugate `R`.
  obtain ⟨y, -, hy, A, hA, s, s_mem_V, s_frob, -⟩ := chebotarev hV hV_ne Set.finite_empty
  obtain ⟨T, s_mem_N⟩ : ∃ T : ℕ, s ∈ N T := h_frob y A s hy hA s_frob
  obtain ⟨O, hO, O_open, O_nonempty, h_close⟩ :=
    (hρ T).eventually_norm_coeff_le hη (V ∩ N T) (hV.inter (N_open T)) ⟨s, s_mem_V, s_mem_N⟩
  refine ⟨O, hO.trans Set.inter_subset_left, O_open, O_nonempty, ?_⟩
  filter_upwards [h_close] with v hv B g hv_prime hB g_frob hg
  have g_mem : g ∈ N T := Set.mem_of_mem_inter_right (hO hg)
  have h_charpoly : (R g).val.charpoly = (ρ T ⟨g, g_mem⟩).val.charpoly := by
    simp [R_conj T ⟨g, g_mem⟩]
  simpa [h_charpoly] using hv B g hv_prime hB g_frob hg ⟨g, g_mem⟩ rfl

open scoped Pointwise in

/-- Let `a` be odd, `E` a CM field containing a primitive 5040th root of unity, and `w` any finite
place. Then eigenforms of any weight on the standard definite unitary group of rank `a` satisfy
`New.GaloisRep.SphericalCompat` at `w`: each has an attached representation. If the form is
spherical at `w`, every representation attached to its Hecke polynomials satisfies the local
conditions `IsCompatibleAt` at the places of `Ω` over `w`: it is good there, has the jumps of the
weight, and at a split `w` the Hecke polynomial kills geometric Frobenius elements. -/
lemma New.GaloisRep.sphericalCompat_of_odd {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E]
    [EmbeddedNumberField E] [CMType E] [HasPrimitiveRoot5040 E] {a : ℕ} (ha : Odd a)
    (w : FinPlace E) :
    SphericalCompat (ℓ := ℓ) E (Fin a) a w := by
  -- For each `T` take a quadratic step in which the places dividing `n T` split, a base change
  -- `F T` of `f`, and a representation `ρ T` of an open subgroup attached to `P`. Extend `ρ 0` to
  -- `Gal(Ω/E)` with the help of the `ρ T` for large `T` (`exists_attached_of_open_subgroups`); the
  -- local clauses at `w` descend from step `0`.
  intro P κ f hf he
  -- `f` is fixed by the integral points that are trivial at a finite set `S` of places.
  obtain ⟨S, -, hS⟩ := exists_inf_trivialOn_le hf.1
  -- The modulus `n T` is divisible by `ℓ`, by `w`, by the places of `S` and by all places of norm
  -- at most `T`.
  let n (T : ℕ) : ℕ := ℓ * (T + w.q + S.sup FinPlace.q).factorial
  have n_mem (T : ℕ) (v : FinPlace E) (hv : v.q ≤ T + w.q + S.sup FinPlace.q) :
      ↑(n T) ∈ v.asIdeal :=
    mem_of_dvd _ ((Nat.dvd_factorial v.one_lt_q.le hv).mul_left ℓ).natCast (absNorm_mem _)
  have n_mem_w (T : ℕ) : ↑(n T) ∈ w.asIdeal := n_mem T w (by omega)
  have not_mem_S (x : FinPlace E) (hx : ↑(n 0) ∉ x.asIdeal) : x ∉ S :=
    fun hxS ↦ hx (n_mem 0 x (le_add_left (S.le_sup hxS)))
  -- Step `T` is the field `stepField (χ T) ⊇ ℚ(√-D T)`. Its group, cut down to `ker (χ T)`, and
  -- the inertia groups at small places prime to `n T` generate `Gal(Ω/E)` (`h_gen`). At places
  -- dividing `n T`: the places of `ℚ(√-D T)` below are split (`h_spl`), decomposition groups fix
  -- the field, and `χ T` kills inertia, and decomposition if the place is split (`h_loc`).
  have exists_step (T : ℕ) : ∃ (χ : QZChar Gal(Ω/E)) (D : ℕ) (_ : HasQuadSubfield D (stepField χ)),
      IsStep (stepField χ) (ideleChar χ) ∧
      (∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
        inertiaAbove {x : FinPlace E | ↑(n T) ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
        ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ stepKer χ) ∧
      (∀ v : FinPlace (stepField χ),
        ↑(n T) ∈ v.asIdeal → IsSplitPrimeToDisc (v.below (QuadField D))) ∧
      ∀ {A : ClosurePlace} {x : FinPlace E}, IsPlaceOver A x → ↑(n T) ∈ x.asIdeal →
        decompGroup Gal(Ω/E) A ≤ QZChar.ker (symmetrise χ) ∧ inertiaGroup Gal(Ω/E) A ≤ stepKer χ ∧
        (x.IsSplit → decompGroup Gal(Ω/E) A ≤ stepKer χ) :=
    exists_isStep_hasQuadSubfield E (n T) NeZero.out
  choose χ D D_subfield h_step h_gen h_spl h_loc using exists_step
  -- `F T` is an eigenform over step `T`, with polynomials `P' T`: a weak base change of `f`.
  have exists_form (T : ℕ) : ∃ (F : (stdSpace (stepField (χ T)) (Fin a)).forms κ.baseChange)
      (P' : FinPlace (stepField (χ T)) → Polynomial ℂ),
      IsEigenform F.val P' ∧ IsWeakBaseChange (ideleChar (χ T)) ∅ f F.val :=
    exists_weak_baseChange (h_step T) hf he.1
  choose F P' hF h_bc using exists_form
  -- For `A` over the place `x` of `E`, `u T hA` is a place of step `T` between them.
  have exists_place (T : ℕ) {x : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A x) :
      ∃ u : FinPlace (stepField (χ T)), IsPlaceOver A u ∧ u.below E = x := hA.exists_above
  choose u hu h_below using exists_place
  -- The split case applies to step `T` at every place dividing `n T`, as `ℓ ∣ n T`.
  have h_split_case (T : ℕ) {x : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A x)
      (hx : ↑(n T) ∈ x.asIdeal) :
      SphericalCompat (ℓ := ℓ) (stepField (χ T)) (Fin a) a (u T hA) := by
    refine sphericalCompat_of_split ha fun v hv ↦ h_spl T v ?_
    obtain hℓ | rfl := hv
    · exact mem_of_dvd _ (by simp [n]) hℓ
    · rw [← h_below T hA] at hx
      simpa using hx
  -- The theorem for step `T` at a place above `w` gives `r T` attached to `P' T`.
  have exists_rep (T : ℕ) : ∃ r : GalRep ℓ (stepField (χ T)) (Fin a), Attached (P' T) r :=
    (h_split_case T w.isPlaceOver_placeOver (n_mem_w T)).exists_attached (F T).prop (hF T)
  choose r hr using exists_rep
  -- The spherical clause for `r T` above a place `x ∣ n T` where `f` is spherical.
  have h_sph (T : ℕ) {x : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A x)
      (hx : ↑(n T) ∈ x.asIdeal)
      (hfx : f ∈ sphericalAt (rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) κ.1 → ℂ)) x) :
      IsCompatibleAt (F T).val a (u T hA) (r T) A := by
    -- Step `T` is unramified at `x`, so `F T` is spherical above `x`.
    obtain ⟨h_dec, h_inertia, -⟩ := h_loc T hA hx
    have h_unram : IsStepUnramifiedAt (stepField (χ T)) (ideleChar (χ T)) x :=
      isStepUnramifiedAt_of_decompGroup_le (h_step T) hA h_dec (h_inertia.trans inf_le_right)
    exact (h_split_case T hA hx).isCompatibleAt (F T).prop (hF T) (hr T)
      (((h_bc T).2 x nofun _ (h_below T hA)).1 h_unram hfx) (hu T hA)
  -- The representation `ρ T` above: the restriction of `r T` to `stepKer (χ T)`, attached to `P`.
  have hρ (T : ℕ) : Attached P ((r T).comp (stepKerInclusion (χ T))) (stepKer (χ T)).subtype :=
    (h_bc T).attached_comp_stepKerInclusion (hr T) (hF T) he
  obtain ⟨m, h_gen₀⟩ := h_gen 0
  refine ⟨?_, fun R' hR' f_sph_w A hA ↦ ?_⟩
  · -- Glue the `ρ (T + m)` to `ρ 0`.
    refine exists_attached_of_open_subgroups (hρ 0) (fun T ↦ isOpen_stepKer (χ (T + m)))
      (fun T ↦ hρ (T + m)) h_gen₀ ?_ fun y A s hy hA h_frob ↦ ⟨y.q, ?_⟩
    · -- A place `x ∤ n 0` of norm at most `m` and its conjugate are off `S`, `x` is prime to `ℓ`
      -- and divides `n (T + m)`, so `r (T + m)` is trivial on inertia at `x`.
      rintro s ⟨x, ⟨hx, hxm⟩, A, hA, hs⟩ c T
      have hA' : IsPlaceOver (c • A) x := hA.smul c
      have hs' := hs.conj c
      have hfx : f ∈ sphericalAt (rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) κ.1 → ℂ)) x :=
        levelSpace_le_sphericalAt (not_mem_S x hx) (not_mem_S (star x) (by simpa using hx))
          (by simpa [LE.le, funext_iff] using hS)
      have hℓ : ↑ℓ ∉ x.asIdeal := fun hℓ ↦ hx (mem_of_dvd _ (by simp [n]) hℓ)
      have hx_dvd : ↑(n (T + m)) ∈ x.asIdeal := n_mem (T + m) x (by omega)
      obtain ⟨-, h_inertia, -⟩ := h_loc (T + m) hA' hx_dvd
      exact ⟨h_inertia hs',
        (h_sph (T + m) hA' hx_dvd hfx).isGoodAt.1 (hA'.valuation_natCast_eq_one_iff.2 hℓ) _ hs'⟩
    · -- A place `y` of prime norm is split and divides `n (y.q + m)`.
      obtain ⟨-, -, h_dec⟩ := h_loc (y.q + m) hA (n_mem (y.q + m) y (by omega))
      exact h_dec (isSplit_of_q_prime hy) h_frob.1
  -- The clause at `w` descends from step `0`, where the decomposition group fixes the field.
  obtain ⟨-, h_inertia, h_dec⟩ := h_loc 0 hA (n_mem_w 0)
  exact (h_bc 0).isCompatibleAt_of_attached (hr 0) (hF 0) he hR' (by simp [Set.conjClosure]) hA
    h_inertia h_dec (h_below 0 hA) (h_sph 0 hA (n_mem_w 0) f_sph_w)

end QuadraticDescent

end GrhPort3

-- Lib.ClassField.Avatar.LocalGlobalCompatibility
section GrhPort4

/-!
# Local-global compatibility for the ℓ-adic avatar of an algebraic Hecke character

Local-global compatibility, including the places above `ℓ`, for the ℓ-adic avatar of an algebraic
Hecke character `θ` of a CM field `E` satisfying `New.HasPrimitiveRoot5040`.

* `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040`: the statement
  `New.GaloisRep.AvatarCompatAt w θ` at every finite place `w`.

A base change reduces to a split place `w`, one with `star w ≠ w`. There
(`New.GaloisRep.avatarCompatAt_of_isSplit`) `θ = θ₁ (θ / θ₁)`, with `θ₁` the character of a rank one
eigenform (`New.GaloisRep.sphericalCompat_of_odd`, `New.GaloisRep.Attached.exists_det_eq_avatar`)
and `θ / θ₁` of type `0` at the embeddings inducing `w`
(`New.GaloisRep.avatarCompatAt_of_type_eq_zero`).

Notions from other files:
* `New.AlgHeckeChar`: pairs of a character of the finite ideles and its infinity type.
* `New.AlgHeckeChar.avatar`: the ℓ-adic character of `Gal(Ω/E)` attached to such a pair.
* `New.GaloisRep.AvatarCompatAt`: at each place of `Ω` over `w` the avatar has finite type
  (`IsFiniteTypeAt`), its jumps are minus the type of `θ`, and inertia and geometric Frobenius
  elements act through `θ` and local class field theory.
* `New.IsEigenform`, `New.HasHeckePolyAt`: `f ≠ 0` has Hecke polynomial `P u` at almost all places
  `u` of prime norm; `f` is spherical at a split place with the given Hecke polynomial.

## Relation to the literature

Known result: the existence of the ℓ-adic avatar of an algebraic Hecke character and its local
behaviour. The avatar is constructed over totally complex fields (in an imported file). For the CM
fields used here, the behaviour at places above ℓ is read from the rank-one case of the Galois
representations of `Lib.GaloisRep.Main.OddRank` rather than from Lubin–Tate theory. Source: J.-P.
Serre, Abelian ℓ-adic representations and elliptic curves, 1968, II–III (locally algebraic =
Hodge–Tate, Tate's theorem); B. Conrad, Lifting global representations with local properties,
App. B (crystalline case).
-/

open NumberField Polynomial New.AlgHeckeChar Filter New.Variety Submodule AlgEquiv

/-- Let `E` be a totally complex number field and `L ⊇ E` a CM field, both inside the fixed
algebraic closure `Ω` of `ℚ`. For an algebraic Hecke character `θ` of `E`, the ℓ-adic avatar (the
character of the Galois group attached to it) of the base change `θ ∘ N_{L/E}` is the restriction
to `Gal(Ω/L)` of the avatar of `θ`. -/
lemma New.GaloisRep.avatar_baseChange {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E L : Type} [Field E]
    [EmbeddedNumberField E] [IsTotallyComplex E] [Field L] [EmbeddedNumberField L] [IsCMField L]
    [Algebra E L] [IsScalarTower E L Ω] (θ : AlgHeckeChar E) (g : Gal(Ω/L)) :
    (θ.baseChange (E := L)).avatar g = θ.avatar (restrictScalarsHom E g) := by
  -- Both sides are continuous, so it suffices to compare them on the Frobenius elements at
  -- places not above `ℓ`, which are dense. On Artin symbols an avatar is `ιℓ ∘ θ` away from `ℓ`.
  have h_res : Continuous (restrictScalarsHom E : Gal(Ω/L) →* Gal(Ω/E)) :=
    (isOpenEmbedding_galois_restrict _ fun _ _ ↦ rfl).continuous
  suffices h_at_frob : ∀ y : FrobeniusDatum L, (ℓ : 𝓞 L) ∉ y.place.asIdeal →
      (θ.baseChange (E := L)).avatar y.frob = θ.avatar (restrictScalarsHom E y.frob) by
    have h_dense : Dense {g : Gal(Ω/L) |
        θ.baseChange.avatar g = θ.avatar (restrictScalarsHom E g)} :=
      -- Almost all places have prime outside `ℓ`.
      dense_of_mostFrobenii (eventually_mostFrobenii (eventually_notMem_star_notMem (E := L) ℓ ∅)
        fun y ⟨_, _, hℓ⟩ ↦ h_at_frob y hℓ)
    exact congrFun (Continuous.ext_on h_dense (by fun_prop) (by fun_prop) fun _ hg ↦ hg) g

  intro y hℓ
  obtain ⟨x, -, hx⟩ := y.isPlaceOver.exists_localArtin_eq y.isFrob_inv 1
  -- `y.frob` is the Artin symbol of `x` and its restriction is that of the norm of `x`.
  have h_norm := (y.isPlaceOver.localArtin_localNorm (restrictScalarsHom E)
    (hj := IsScalarTower.algebraMap_apply E L Ω)).1 hx
  ext
  calc ((θ.baseChange (E := L)).avatar y.frob).val
      = ιℓ (θ.val.1 (Units.map (adeleNorm E L) (locIdele y.place x))) :=
        avatar_localArtin _ y.isPlaceOver (.inl hℓ) hx
    _ = (θ.avatar (restrictScalarsHom E y.frob)).val := by
      rw [θ.avatar_localArtin y.isPlaceOver.isPlaceOver_below (.inl (by simp [hℓ])) h_norm,
        ← adeleNorm_locIdele]

/-- Let `E` be a CM field, with CM type `Φ` (`CMType E`: one embedding from each conjugate pair),
with a primitive root of unity of order `5040`, `w` a split finite place and `κ` a weight. Then
there is an eigenform `f` of weight `κ` on the definite unitary group of rank one
(`stdSpace E (Fin 1)`), with system `P` of Hecke polynomials, that is spherical at `w` with Hecke
polynomial `P w`. -/
lemma New.GaloisRep.exists_eigenform_rank_one {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {w : FinPlace E} (hw : w.IsSplit) (κ : Weight E) :
    ∃ f ∈ (stdSpace E (Fin 1)).forms κ, ∃ P : FinPlace E → ℂ[X],
      IsEigenform f P ∧ HasHeckePolyAt f w hw (P w) := by
  -- Take principal level at one place `v` of large norm, away from `w` and `star w`.
  obtain ⟨v, hv_star, hv_ne, hv_norm⟩ :
      ∃ v : FinPlace E, v ≠ star w ∧ v ≠ w ∧ 2 ^ Module.finrank ℚ E < v.q := by
    simpa using (((Northcott.finite_le (h := FinPlace.q (E := E)) (2 ^ Module.finrank ℚ E)).insert
      w).insert (star w)).exists_notMem
  let M : Submodule ℂ ((stdSpace E (Fin 1)).forms κ) :=
    levelSpace ((stdSpace E (Fin 1)).formTranslation κ) (levelOf ![v] ⊥)
  -- The level is free because `v.q > 2 ^ [E : ℚ]` (`classAut_eq_bot`), so a form of this level is
  -- an arbitrary family of values on the double cosets: `M` is finite-dimensional and nonzero.
  have h_free (g : Gf E (Fin 1)) : classAut (stdSpace E (Fin 1)).Γf (levelOf ![v] ⊥) g = ⊥ :=
    classAut_eq_bot (w := ![v]) (Function.injective_of_subsingleton _) (by simp [hv_norm]) le_rfl g
  let e : M ≃ₗ[ℂ] (DoubleCosets (stdSpace E (Fin 1)).embFin.range (levelOf ![v] ⊥) →
      WeylIndex (Fin 1) κ.1 → ℂ) := freeLevelEquiv _ _ _ h_free Quot.out_eq
  have : FiniteDimensional ℂ M := e.symm.finiteDimensional
  -- `M` is stable under the Hecke operators off `v`, hence spanned by eigenforms.
  have h_sph : M ≤ levelSpace ((stdSpace E (Fin 1)).formTranslation κ)
      (stdLevel E (Fin 1) ⊓ Gf.trivialOn (Fin 1) ({v} : Finset (FinPlace E))) :=
    levelSpace_anti (.trans (by simp) inf_trivialOn_le_levelOf)
  have h_span : M ≤ span ℂ {f ∈ M | ∃ P : FinPlace E → ℂ[X], IsSphericalOff {v} f.val P} :=
    le_span_isSphericalOff M h_sph fun u _ hu hu' j _ h ↦ heckeSplit_mem_levelSpace _ j
      (levelSpace_le_sphericalAt hu hu' (h_sph h)) levelOf_le_stdLevel h
  obtain ⟨f, ⟨-, P, hf_ne, hf_fix, hf_poly⟩, -⟩ :
      ∃ f ∈ {f ∈ M | ∃ P : FinPlace E → ℂ[X], IsSphericalOff {v} f.val P}, f ≠ 0 := by
    simpa only [ne_eq, span_eq_bot, not_forall, exists_prop] using
      ne_bot_of_le_ne_bot (nontrivial_iff_ne_bot.mp e.nontrivial) h_span
  -- `f` has the Hecke polynomial `P u` at each split `u` with `u, star u ≠ v`; places of prime
  -- norm are split.
  refine ⟨f, f.prop, P, ⟨hf_ne, ?_⟩, hf_poly w hw (by simp [hv_ne.symm]) (by simp [hv_star.symm])⟩
  filter_upwards [eventually_notMem_star_notMem 1 {v}] with u ⟨hu, hu_star, _⟩ hq
  exact ⟨isSplit_of_q_prime hq, hf_poly u _ hu hu_star⟩

/-- Let `E` be a CM field containing a primitive root of unity of order `5040`, `θ` an algebraic
Hecke character of `E` with infinity type `n`, and `w` a finite place of `E` that is split
(`star w ≠ w`). Then the ℓ-adic avatar `r` of `θ`, taken through the chosen isomorphism
`ι : ℂ ≃ ℚ̄_ℓ`, satisfies `New.GaloisRep.AvatarCompatAt` at `w`. That is, at every `A` over `w`: (a)
`r` is of finite type at `A`; (b) its jump at each `τ` coming from a chart at `A` is `−n(τ)`; (c)
for `m = 0` or `1` and every `s` whose inverse is a Frobenius for `q^m`, with `q` the norm of `w`,
there is `x ∈ E_w^×` of order `m` whose local Artin symbol is the class of `s`, and `X − ι(θ(x))`
kills `s`. -/
lemma New.GaloisRep.avatarCompatAt_of_isSplit {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type}
    [Field E] [EmbeddedNumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] {w : FinPlace E}
    (hw : w.IsSplit) (θ : AlgHeckeChar E) :
    AvatarCompatAt w θ := by
  classical
  -- Write `θ = θ₁ (θ / θ₁)`, where `θ₁` belongs to an eigenform of rank one and `θ / θ₁` has type
  -- `0` over `w`. The weight is chosen so that `θ₁` has the type of `θ` at the embeddings that
  -- induce `w`.
  intro A hA
  have : CMType E := {}
  let k (σ : E →+* ℂ) : ℤ :=
    if inducedPrime σ = w then θ.val.2.toAdd σ else -θ.val.2.toAdd (star σ)
  obtain ⟨f, hf, P, h_eig, hP⟩ := exists_eigenform_rank_one hw (0, k ∘ Φ)
  obtain ⟨⟨r, hr⟩, h_local⟩ := sphericalCompat_of_odd odd_one w hf h_eig
  obtain ⟨h_good, h_jump, h_frob⟩ : IsCompatibleAt (κ := (0, k ∘ Φ)) f 1 w r A :=
    h_local hr hP.1 A hA
  obtain ⟨h_fin, h_inertia⟩ :
      IsFiniteTypeAt r A ∧ ∀ s ∈ inertiaGroup Gal(Ω/E) A, PolyKillsAt r A s (X - 1) :=
    isGoodAt_iff.1 h_good
  -- `det r` is the avatar of a character `θ₁` whose type at `Φ v` and its conjugate is `± k (Φ v)`
  -- and whose values at `w` are read off from `f`.
  obtain ⟨θ₁, hθ₁, h_det⟩ : ∃ θ₁ : AlgHeckeChar E, IsRankOneCharacter (k ∘ Φ) f θ₁ ∧
      ∀ g : Gal(Ω/E), (r g).val.det = θ₁.avatar g :=
    hr.exists_det_eq_avatar hf h_eig
  have h_zero (σ : E →+* ℂ) (hσ : inducedPrime σ = w) : (θ / θ₁).val.2.toAdd σ = 0 := by
    -- `σ` is `Φ (.mk σ)` or `star (Φ (.mk σ))`, and these induce different places since `w` is
    -- split.
    have h_conj : inducedPrime (star (Φ (.mk σ))) = star (inducedPrime (Φ (.mk σ))) :=
      (congrArg inducedPrime (IsCMField.isConj_complexConj E _)).trans
        (placeOfEmb_comp_star (ιℓ.toRingHom.comp _))
    suffices h_eq : θ₁.val.2.toAdd σ = θ.val.2.toAdd σ by simp [h_eq]
    rw [hθ₁.type_eq, Function.comp_apply]
    grind [Φ_mk_eq_or_star_eq σ]
  obtain ⟨quot_fin, quot_jump, quot_poly⟩ := avatarCompatAt_of_type_eq_zero (θ / θ₁) h_zero hA
  -- The avatar of `θ` is the twist of `r = det r`, the avatar of `θ₁`, by that of `θ / θ₁`.
  have h_twist (g : Gal(Ω/E)) : ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp θ.avatar g).val =
      ((θ / θ₁).avatar g).val • (r g).val := by
    simp [← Matrix.ext_iff, show (r g).val 0 0 = θ₁.avatar g by simpa using h_det g]
  obtain ⟨twist_fin, -, twist_jump, twist_poly⟩ := localConditions_twist A h_twist
  refine ⟨twist_fin h_fin quot_fin, ?_, fun s m hm hs ↦ ?_⟩
  · -- The jumps add: `-type θ = -type θ₁ - type (θ / θ₁)`.
    have h_add (τ : E →+* ℂ) : ({-θ.val.2.toAdd τ} : Multiset ℤ) =
        (jumps (0, k ∘ Φ) 1 τ).map fun v : ℤ ↦ v + -(θ / θ₁).val.2.toAdd τ := by
      have h_jumps : jumps (0, k ∘ Φ) 1 τ = {-θ₁.val.2.toAdd τ} := by
        simp [jumps, Multiset.range, hθ₁.type_eq, neg_ite]
      simp [h_jumps, sub_eq_add_neg]
    simpa only [HasJumpsAt, h_add] using twist_jump h_jump quot_jump
  obtain ⟨x, hx_val, hx_art, hx_poly⟩ := quot_poly s m hm hs
  suffices h_kill : PolyKillsAt r A s (X - C (ιℓ (θ₁.val.1 (locIdele w x)))) from
    ⟨x, hx_val, hx_art, twist_poly
      (h_kill.of_dvd (by simp [dvd_iff_isRoot, AlgHeckeChar.character])) hx_poly⟩
  interval_cases m
  · -- `s` is in the inertia group and the unit `x` fixes the spherical form `f`.
    have hx_mem : ofSplitPlace hw (Matrix.GeneralLinearGroup.scalar (Fin 1) x) ∈
        maxCompactAt (Fin 1) w := by simp [mem_intGL, mem_LocInt, hx_val]
    simpa [hθ₁.apply_locIdele hw x (hP.1 ⟨_, hx_mem⟩)] using h_inertia s (inv_mem_iff.1 hs)
  · -- `s` is a geometric Frobenius and `θ₁ x = -t` is the root of the Hecke polynomial `X + t`.
    obtain ⟨t, ht⟩ : ∃ t : ℂ, P w = X + C t :=
      isMonicOfDegree_one_iff.1 (by simpa using hP.isMonicOfDegree h_eig.1)
    simpa [hθ₁.apply_uniformizer hw x hx_val hP, ht] using
      h_frob hw (P w) hP s (by rwa [pow_one] at hs)

/-- Let `E` be a CM field containing a primitive root of unity of order `5040`, and `θ` an algebraic
Hecke character of `E` with infinity type `n`. Then at every finite place `w` the ℓ-adic avatar `r`
of `θ`, taken through the chosen isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, satisfies
`New.GaloisRep.AvatarCompatAt`. That is, at every `A` over `w`: (a) `r` is of finite type at `A`;
(b) its jump at each `τ` coming from a chart at `A` is `−n(τ)`; (c) for `m = 0` or `1` and every `s`
whose inverse is a Frobenius for `q^m`, with `q` the norm of `w`, there is `x ∈ E_w^×` of order `m`
whose local Artin symbol is the class of `s`, and `X − ι(θ(x))` kills `s`. -/
lemma New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040 {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E : Type} [Field E] [EmbeddedNumberField E] {w : FinPlace E} [IsCMField E]
    [HasPrimitiveRoot5040 E] (θ : AlgHeckeChar E) :
    AvatarCompatAt w θ := by
  intro A hA
  -- The field `L` of `exists_isStep_hasQuadSubfield` for `n = w.q` is fixed by the decomposition
  -- group of `A` (`h_dec`), so the place `u` of `L` under `A` has the norm of `w`; and `u` lies
  -- over a split place of an imaginary quadratic subfield (`h_spl`), so it is split.
  obtain ⟨χ, D, _, _, -, h_spl, h_dec⟩ := exists_isStep_hasQuadSubfield E w.q w.one_lt_q.ne_bot
  let L : IntermediateField E Ω := QZChar.stepField χ
  let j : Gal(Ω/L) →* Gal(Ω/E) := restrictScalarsHom E
  have h_fix : decompGroup Gal(Ω/E) A ≤ QZChar.ker (QZChar.symmetrise χ) :=
    (h_dec hA w.1.absNorm_mem).1
  obtain ⟨u, hu, rfl⟩ : ∃ u : FinPlace L, IsPlaceOver A u ∧ u.below E = w := hA.exists_above
  have hq : u.q = (u.below E).q := (hA.q_eq_and_comap_ne_self_of_decompGroup_le h_fix u rfl).1
  have hu_split : u.IsSplit := (h_spl u (by simpa [← hq] using u.1.absNorm_mem)).isSplit_of_below
  obtain ⟨h_fin, h_jump, h_poly⟩ := avatarCompatAt_of_isSplit hu_split θ.baseChange hu
  -- The three clauses descend from `L` to `E`, as the avatar over `L` is the restriction of the
  -- avatar over `E`.
  let r : GalRep ℓ E (Fin 1) := (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp θ.avatar
  let r' : GalRep ℓ L (Fin 1) := (Matrix.GeneralLinearGroup.scalar _).comp θ.baseChange.avatar
  have h_res (g : Gal(Ω/L)) : r' g = r (j g) :=
    congrArg (Matrix.GeneralLinearGroup.scalar _) (avatar_baseChange θ g)
  obtain ⟨desc_fin, desc_jump, desc_poly⟩ := local_clauses_of_retract (A := A) (P := 1) (P' := 1)
    (r := r) (r' := r') (c := 1) (i := algebraMap E L) (hi := fun _ ↦ rfl) (hφ := fun _ _ ↦ rfl)
    (isOpenEmbedding_galois_restrict j fun _ _ ↦ rfl) (hS := univ_mem) (h_comm := by simp [h_res])
    (hP := one_mul 1)
  refine ⟨desc_fin h_fin, desc_jump (by simp) h_jump, fun s m hm hs ↦ ?_⟩
  -- `s` fixes `L`, so it is the image of an `s'` in `Gal(Ω/L)`; take the norm of the element `y`
  -- that belongs to `s'`.
  let s' : Gal(Ω/L) := .ofRingEquiv (f := s) fun x ↦ x.2 ⟨s, h_fix (inv_mem_iff.1 hs.1)⟩
  obtain ⟨y, hy_val, hy_art, hy_poly⟩ := h_poly s' m hm (by rwa [hq])
  refine ⟨localNorm E u y, by simp [v_localNorm (f := 1), hq, hy_val],
    (hu.localArtin_localNorm j).1 hy_art, ?_⟩
  rw [← adeleNorm_locIdele]
  exact desc_poly s' (Set.mem_univ s') hy_poly

end GrhPort4

-- Lib.Weil.DualPair.ShortIsotropicVectors
section GrhPort5

/-!
# Short isotropic vectors and means of theta functionals over isotropic subspaces

This file prepares the rapid decay of theta kernels under a support condition on Ψ, on the data
space of Hom(S, T), which carries the representation `New.pairWeil`. The datum v ⊗ Ψ ⊗ f₀ is
`integrated _ v (schrodingerOp _ P Ψ f₀)`, with v in Fock space, Ψ Schwartz–Bruhat above a set P
of finite places disjoint from its conjugate (`New.IsSchwartzBruhat`), and f₀ in the finite part
`New.Space.finitePart`. The argument is the one for cusp forms. At a point of large height the
lattice has a short isotropic vector, and θ is invariant under the rational maps of rank one
through it. The mean over the adelic maps of this kind vanishes by the support condition on Ψ
(`New.map_schrodingerOp_eq_zero_of_invariant`), and θ is close to this mean because the maps are
short (`New.Space.exists_norm_sub_subspaceMean_le`).

## Main definitions and results

* `New.Space.exists_short_isotropic`: If the height of `g` exceeds `2`, then the lattice of `S` at
  `g` contains a nonzero isotropic vector, written as a matrix with one column, of length at most
  `2 / height g` (`latticeBall`).
* `New.Space.exists_norm_sub_subspaceMean_le`: for vectors `z i` of the lattice at `g` of lengths
  at most `δ` spanning an isotropic subspace `Z`, a bounded functional invariant under the
  Heisenberg operators of `Z` is close, on data with finite part `f₀`, to its mean
  `New.Space.subspaceMean` over the adelic points of `Z` modulo the rational ones.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

namespace New

section KernelDecay

open MeasureTheory Matrix Kronecker
  Fock WeilData Space Prod G IsDualFamily Heisenberg ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

/-! ### Rational matrices in adelic coordinates, short vectors -/

/-- The coordinates at an adelic point `g` of a matrix `c` over `E`: the adelic matrix `g⁻¹ x⁻¹ c`,
where `x = S.x` carries the form of `S` to the standard form. -/
noncomputable def Space.coordMatrix : Matrix n q (𝔸 E) :=
  g⁻¹.adeleMatrix * (S.x⁻¹.val * c.map toAdele)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

/-- Let `c ≠ 0` be a matrix over `E` with coordinates `c'` at `g`, let `X` be an invertible adelic
matrix, and let `M` be a finite adelic matrix that has a left inverse after a ring map `φ` from the
finite adeles to a nonzero ring. Then the product of the finite part of `Xᴴ`, of `M` and of the
finite part of `c'` is not zero. -/
lemma Space.mul_coordMatrix_ne_zero (hc : c ≠ 0) (X : GL p (𝔸 E)) {M : Matrix p n (𝔸f E)}
    (hM : HasLeftInv (M.map φ)) :
    (X.val.map snd)ᴴ * (M * (S.coordMatrix g c).map snd) ≠ 0 := by
  -- Apply `φ`. Then `Xᴴ`, `M` and the inverse of `S.x * g` all have left inverses and cancel, and
  -- what is left is the image of `c` under an injective map out of the field `E`.
  obtain ⟨L, hL⟩ : ∃ L : Matrix n p R, L * M.map φ = 1 := hM
  intro h_zero
  let ψ : 𝔸 E →+* R := φ.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  let u : GL n R := (S.x * g.toUnitary.val).map ψ
  let Y : GL p R := (star X).map ψ
  let c' : Matrix n q R := c.map (ψ.comp toAdele)
  have h_coord : ((S.coordMatrix g c).map snd).map φ = u⁻¹.val * c' := by
    change (S.coordMatrix g c).map ψ = (S.x * g.toUnitary.val)⁻¹.val.map ψ * (c.map toAdele).map ψ
    rw [← Matrix.map_mul, coordMatrix, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rfl
  have h_star : (X.val.map snd)ᴴ.map φ = Y.val := rfl
  have h_map : Y.val * (M.map φ * (u⁻¹.val * c')) = 0 := by
    rw [← h_coord, ← h_star, ← Matrix.map_mul, ← Matrix.map_mul, h_zero,
      Matrix.map_zero _ φ.map_zero]
  have h_c : c' = 0 :=
    calc c' = u.val * (L * (Y⁻¹.val * (Y.val * (M.map φ * (u⁻¹.val * c'))))) := by
          simp only [← Matrix.mul_assoc Y⁻¹.val, ← Matrix.mul_assoc L, ← Matrix.mul_assoc u.val,
            Units.inv_mul, Units.mul_inv, hL, Matrix.one_mul]
      _ = 0 := by simp only [h_map, Matrix.mul_zero]
  exact hc (map_injective (ψ.comp toAdele).injective (by simpa [c'] using h_c))

/-- Let `c ≠ 0` be a matrix over `E` with coordinates `c'` at `g`, let `X` be an invertible adelic
matrix, and let `M` be a finite adelic matrix that has a right inverse after a ring map `φ` from the
finite adeles to a nonzero ring. Then the product of the finite part of `c'ᴴ`, of `M` and of the
finite part of `X` is not zero. -/
lemma Space.coordMatrix_mul_ne_zero (hc : c ≠ 0) (X : GL p (𝔸 E)) {M : Matrix n p (𝔸f E)}
    (hM : HasLeftInv (M.map φ)ᵀ) :
    ((S.coordMatrix g c).map snd)ᴴ * (M * X.val.map snd) ≠ 0 := by
  -- The conjugate transpose of `mul_coordMatrix_ne_zero`, for `φ` composed with conjugation.
  have hM' : HasLeftInv (Mᴴ.map (φ.comp starRingAut.toRingHom)) := by
    simpa [conjTranspose, Function.comp_def, transpose_map] using hM
  have h_ne : ((X.val.map snd)ᴴ * (Mᴴ * (S.coordMatrix g c).map snd))ᴴ ≠ 0 :=
    conjTranspose_eq_zero.ne.2 (S.mul_coordMatrix_ne_zero hc X hM')
  simpa [Matrix.mul_assoc] using h_ne

/-- If the height of `g` exceeds `2`, then the lattice of `S` at `g` contains a nonzero isotropic
vector, written as a matrix with one column, of length at most `2 / height g` (`latticeBall`). -/
lemma Space.exists_short_isotropic (h_ht : 2 < S.height g) :
    ∃ x : Matrix n Unit E, x ≠ 0 ∧ xᴴ * S.J * x = 0 ∧
      ∀ j : Unit, x.col j ∈ (S.move g).latticeBall (2 / S.height g) := by
  have h_pos : 0 < (S.move g).firstMinimum := (S.move g).firstMinimum_pos
  have h_small : 2 * (S.move g).firstMinimum < 1 := by simpa [height, field] using h_ht
  -- `2 * firstMinimum` is below the cut-off `1` and exceeds `firstMinimum`, so it is not a lower
  -- bound for the lengths of the nonzero lattice vectors.
  obtain ⟨x, hx, hx_ne, hx_short⟩ : ∃ x ∈ (S.move g).baseLattice,
      x ≠ 0 ∧ ‖(S.move g).archCoords x‖ < 2 * (S.move g).firstMinimum := by
    simpa [le_firstMinimum_iff, h_small.le] using (lt_two_mul_self h_pos).not_ge
  -- A lattice vector of length less than `1` is isotropic.
  have hx_iso : star x ⬝ᵥ S.J *ᵥ x = 0 :=
    (S.move g).form_eq_zero_of_norm_mul_lt_one hx hx (by simp [← sq, hx_short.trans h_small])
  have hx_le : ‖(S.move g).archCoords x‖ ≤ 2 / S.height g :=
    hx_short.le.trans_eq (by simp [height])
  have h_gram : (replicateCol Unit x)ᴴ * S.J * replicateCol Unit x = 0 :=
    Matrix.ext fun _ _ ↦ (dotProduct_mulVec (star x) S.J x).symm.trans hx_iso
  exact ⟨replicateCol Unit x, by simpa using hx_ne, h_gram, fun _ ↦ ⟨hx, hx_le⟩⟩

variable [WeilData E] [Fintype q] {S T}

/-- The function x ↦ θ(ϱ(x)f) has the same value at a rational vector as at 0. -/
@[simp]
lemma apply_vecAtPoint (f : 𝒮 S) (γ : n → E) : f (S.vecAtPoint γ) = f 0 := by
  simp [← S.apply_vecAtPoint_add f γ 0]

/-! ### Supports -/

/-- Let `Ψ` be Schwartz–Bruhat above a set `P` of finite places disjoint from its conjugate, `I` a
submodule of the adelic vectors of `V`, and `A` a bounded linear map on `𝒮 V` that is invariant
under the Heisenberg operators `ϱ z` for `z` in `I`. If no `y` with `Ψ y ≠ 0` is orthogonal to the
finite part of `I`, then `A` kills `Ψ ⊗ f` (`schrodingerOp`). -/
theorem Space.map_eq_zero_of_support_not_orthogonal {E n X : Type*} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [NormedAddCommGroup X] [NormedSpace ℂ X] {s : n → ℤˣ}
    {V : Space E n s} {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat P Ψ] (I : Submodule (𝔸 E) (n → 𝔸 E))
    {A : 𝒮 V →L[ℂ] X} (hA : ∀ z ∈ I, ∀ f : 𝒮 V, A (V.ϱ z f) = A f)
    (h_supp : ∀ y : n → 𝔸f E, Ψ y ≠ 0 → ∃ z ∈ I, star (fun k : n ↦ (z k).2) ⬝ᵥ y ≠ 0)
    (f : 𝒮 V) : A (V.schrodingerOp P Ψ f) = 0 := by
  classical
  -- It is enough to kill the indicators of small cosets near a point `y` of the support. Some
  -- `ϱ z`, with `z` in `I` above the conjugate of `P`, multiplies them by a constant other than
  -- `1`, while `A` is invariant under it.
  refine hΨ.mem_of_cosets ((A ∘L .apply ℂ _ f).ker.comap (V.schrodingerOp P)) fun y hy ↦ ?_
  obtain ⟨z, hz, h_ne⟩ := h_supp y hy
  let u (k : n) : 𝔸f E := (z k).2
  -- By self-duality of `Ô E`, the character is not trivial on the multiples of `u* y`.
  let χ (c : 𝔸f E) (x : n → 𝔸f E) : ℂ := stdLattice.selfDualAddChar E (star (c • u) ⬝ᵥ x)
  obtain ⟨c, hc⟩ : ∃ c : 𝔸f E, χ c y ≠ 1 := by
    by_contra! h_one
    refine h_ne <| eq_zero_of_forall_mul_integral fun a ↦
      (stdLattice.forall_selfDualAddChar_mul_eq_one_iff _).1 fun b _ ↦ ?_
    simpa [χ, mul_right_comm] using h_one (star (a * b))
  -- The part of `c • u` above the conjugate of `P` comes from a multiple of `z`.
  have h_inv (F : 𝒮 V) : A (V.ϱ (finVec (idem P.conjClosure • star (idem P) • c • u)) F) = A F := by
    let a : 𝔸 E := (0, α.val * idem P.conjClosure * star (idem P) * c)
    have h_vec : finVec (idem P.conjClosure • star (idem P) • c • u) = a • z := by
      ext1 k
      ext1 <;> simp [a, u, finVec, mul_assoc]
    rw [h_vec, hA _ (I.smul_mem a hz)]
  -- The neighbourhood of `y` is where the locally constant multiplier keeps its value.
  refine ⟨{x : n → 𝔸f E | χ c x = χ c y},
    (isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)).eventually_eq y,
      fun t w _ h_coset ↦ ?_⟩
  have h_const : (fun x : n → 𝔸f E ↦ χ c (idem P • x) * cosetIndicator P t w x) =
      χ c y • cosetIndicator P t w :=
    funext fun x ↦ mul_eq_mul_right_iff.2 (or_not.imp (h_coset x) fun hx ↦ ite_eq_right hx)
  -- That operator multiplies the function in `schrodingerOp` by the character above.
  let F : 𝒮 V := V.schrodingerOp P (cosetIndicator P t w) f
  have h_eigen : χ c y • A F = A F := by
    nth_rw 2 [← h_inv]
    rw [rho_schrodingerOp hP, IsSchwartzBruhat.schrodingerAct_star_idem_smul hP, h_const]
    simp [F]
  have h_sub : (χ c y - 1) • A F = 0 := by rw [sub_smul, h_eigen, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 h_sub

section Supports

variable {S : Space E n s} {T : Space E n' s'}

/-- The matrix of the map `z ↦ X z Yᴴ ε` on matrices written as vectors, where `ε` is the standard
form of signs `s`. -/
noncomputable abbrev shiftMatrix (s : n → ℤˣ) (X : Matrix n' p (𝔸 E)) (Y : Matrix n q (𝔸 E)) :
    Matrix (n' × n) (p × q) (𝔸 E) :=
  X ⊗ₖ (Yᴴ * stdForm E s)ᵀ

/-- Let `Ψ` be Schwartz–Bruhat above a set `P` of finite places disjoint from its conjugate. Let
`ℓ` be a bounded functional on the data space of Hom(S, T) that is invariant under the Heisenberg
operators `ϱ (X z Yᴴ ε)` for all adelic `z` (`shiftMatrix`; `ε` is the standard form). If the finite
part of `Xᴴ y Y` is not zero for every `y` with `Ψ y ≠ 0`, then `ℓ` kills `Ψ ⊗ f`
(`schrodingerOp`). -/
lemma map_schrodingerOp_eq_zero_of_invariant {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat P Ψ]
    (X : Matrix n' p (𝔸 E)) (Y : Matrix n q (𝔸 E)) {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hℓ : ∀ (z : p × q → 𝔸 E) (f : 𝒮 (S.hom T)), ℓ (ϱ (S.hom T) (shiftMatrix s X Y *ᵥ z) f) = ℓ f)
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → (X.map snd)ᴴ * (vecToMatrix y * Y.map snd) ≠ 0)
    (f : 𝒮 (S.hom T)) : ℓ (schrodingerOp (S.hom T) P Ψ f) = 0 := by
  classical
  -- The entries of `Xᴴ y Y` are the pairings of `y` with the columns of `shiftMatrix s X Y`.
  refine map_eq_zero_of_support_not_orthogonal hP (LinearMap.range (shiftMatrix s X Y).mulVecLin)
    (Set.forall_mem_range.2 hℓ) (fun y hy ↦ ?_) f
  let K (i : p) (j : q) (x : n' × n) : 𝔸f E := (X x.1 i * star (Y x.2 j)).2
  obtain ⟨i, j, h_ne⟩ : ∃ (i : p) (j : q), star (K i j) ⬝ᵥ y ≠ 0 := by
    have h_entry : ∃ (i : p) (j : q), ((X.map snd)ᴴ * (vecToMatrix y * Y.map snd)) i j ≠ 0 := by
      by_contra h0
      refine h_supp y hy (Matrix.ext fun i j ↦ ?_)
      simp only [Matrix.zero_apply]
      by_contra hij
      exact h0 ⟨i, j, hij⟩
    obtain ⟨i, j, hij⟩ := h_entry
    refine ⟨i, j, ?_⟩
    simp only [Matrix.mul_apply] at hij
    simpa [K, dotProduct, Fintype.sum_prod_type, vecToMatrix, Finset.mul_sum, mul_assoc, mul_comm,
      mul_left_comm] using hij
  have h_col : (fun x : n' × n ↦ ((shiftMatrix s X Y *ᵥ Pi.single (i, j) 1) x).2) = K i j :=
    funext fun x ↦ by simp [K, shiftMatrix, stdForm]
  exact ⟨shiftMatrix s X Y *ᵥ Pi.single (i, j) 1, ⟨Pi.single (i, j) 1, rfl⟩, by rwa [h_col]⟩

end Supports

/-! ### Short isotropic vectors -/

section AdelicPoints

variable {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype ι] {s : n → ℤˣ}
  (V : Space E n s)

/-- The adelic points of a subspace `Z` of `V`: the span over the adeles of the adelic vectors of
the elements of `Z`. -/
noncomputable def Space.adelicPoints (Z : Submodule E (n → E)) : Submodule (𝔸 E) (n → 𝔸 E) :=
  Submodule.span (𝔸 E) (V.vecAtPoint '' Z)

/-- The rational points among the adelic points of a subspace `Z` of `V`: the adelic vectors of the
elements of `Z`. -/
noncomputable def Space.ratPoints (Z : Submodule E (n → E)) : AddSubgroup (V.adelicPoints Z) where
  carrier := {x : V.adelicPoints Z | ∃ γ ∈ Z, V.vecAtPoint γ = x}
  add_mem' := by
    rintro x y ⟨γ, hγ, hx⟩ ⟨η, hη, hy⟩
    exact ⟨γ + η, add_mem hγ hη, by simp [hx, hy]⟩
  zero_mem' := ⟨0, zero_mem Z, map_zero _⟩
  neg_mem' := by
    rintro x ⟨γ, hγ, hx⟩
    exact ⟨-γ, neg_mem hγ, by simp [hx]⟩

/-- The adelic points of the span of finitely many vectors `z i` are the adelic combinations of the
adelic vectors of the `z i`. -/
lemma Space.mem_adelicPoints_span_range_iff {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) (x : n → 𝔸 E) :
    x ∈ V.adelicPoints (Submodule.span E (Set.range z)) ↔
      ∃ c : ι → 𝔸 E, ∑ i : ι, c i • V.vecAtPoint (z i) = x := by
  let W : Submodule (𝔸 E) (n → 𝔸 E) := .span (𝔸 E) (Set.range fun i : ι ↦ V.vecAtPoint (z i))
  have h_le : Submodule.span E (Set.range z) ≤ W.comap V.vecAtPoint :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
  have h_span : V.adelicPoints (Submodule.span E (Set.range z)) = W := by
    refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 h_le)) (Submodule.span_mono ?_)
    exact Set.range_subset_iff.2 fun i ↦ ⟨z i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  rw [h_span, Submodule.mem_span_range_iff_exists_fun]

/-- There is `R > 0` such that, for every nonzero natural number `M`, every adele is congruent
modulo `E` to `M` times an adele with integral finite part and infinite components of modulus at
most `R`. -/
lemma exists_toAdele_add_eq_nsmul (E : Type) [Field E] [CMType E] :
    ∃ R : ℝ, 0 < R ∧ ∀ M : ℕ, M ≠ 0 → ∀ c : 𝔸 E,
      ∃ (a : E) (w : 𝔸 E), toAdele a + c = M • w ∧ ‖w.1‖ ≤ R ∧ w.2 ∈ Ô E := by
  -- `F` is a fundamental domain for `E` in its adeles, inside a ball of radius `R` times `Ô E`.
  obtain ⟨R, hR, -, F, h_box, -, -, h_fund⟩ := exists_hasFundDomain_toAdele (E := E)
  refine ⟨R, hR, fun M hM c ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : E, toAdele a + toAdele (M : E)⁻¹ * c ∈ F := (h_fund _).exists
  obtain ⟨h_ball, h_int⟩ := h_box ha
  refine ⟨M * a, toAdele a + toAdele (M : E)⁻¹ * c, ?_, mem_closedBall_zero_iff.1 h_ball, h_int⟩
  rw [nsmul_eq_mul, ← map_natCast (toAdele (E := E)), mul_add, ← mul_assoc, ← map_mul, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM), map_one, one_mul]

/-- The map `c ↦ ∑ c i • z i` from adelic coefficients to the adelic points of the span of the
vectors `z i`. -/
noncomputable def Space.adelicCombination (z : ι → n → E) :
    (ι → 𝔸 E) →+ V.adelicPoints (Submodule.span E (Set.range z)) :=
  .mk' (fun c : ι → 𝔸 E ↦ ⟨∑ i : ι, c i • V.vecAtPoint (z i),
      (V.mem_adelicPoints_span_range_iff z _).2 ⟨c, rfl⟩⟩)
    fun c c' ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])

lemma Space.continuous_adelicCombination {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    Continuous (V.adelicCombination z) :=
  Continuous.subtype_mk (by fun_prop) _

/-- Every adelic point of the span of the `z i` is an adelic combination of the `z i`. -/
lemma Space.adelicCombination_surjective {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    Function.Surjective (V.adelicCombination z) := by
  intro x
  obtain ⟨c, hc⟩ := (V.mem_adelicPoints_span_range_iff z x).1 x.prop
  exact ⟨c, Subtype.ext hc⟩

/-- The map `c ↦ ∑ c i • z i` carries rational coefficients to rational points of the span. -/
lemma Space.ratVectors_le_comap_adelicCombination {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    New.ratVectors E ι ≤
      (V.ratPoints (Submodule.span E (Set.range z))).comap (V.adelicCombination z) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨∑ i : ι, a i • z i, (Submodule.mem_span_range_iff_exists_fun E).2 ⟨a, rfl⟩, ?_⟩
  simp [adelicCombination, LinearMap.map_smulₛₗ]

/-- The adelic points of a subspace `Z` of `V` modulo the rational ones form a compact group. -/
lemma Space.compactSpace_adelicPoints_quotient {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (Z : Submodule E (n → E)) :
    CompactSpace (V.adelicPoints Z ⧸ V.ratPoints Z) := by
  -- For generators `z i` of `Z`, the map `c ↦ ∑ c i • z i` makes it a quotient of `𝔸 ^ m ⧸ E ^ m`.
  obtain ⟨m, z, rfl⟩ : ∃ (m : ℕ) (z : Fin m → n → E), Submodule.span E (Set.range z) = Z :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian Z)
  let Z : Submodule E (n → E) := Submodule.span E (Set.range z)
  let ψ : (Fin m → 𝔸 E) ⧸ New.ratVectors E (Fin m) →+ V.adelicPoints Z ⧸ V.ratPoints Z :=
    QuotientAddGroup.map _ _ (V.adelicCombination z) (V.ratVectors_le_comap_adelicCombination z)
  have hψ_onto : Function.Surjective ψ :=
    (QuotientAddGroup.mk_surjective.comp (V.adelicCombination_surjective z)).of_comp
      (g := QuotientAddGroup.mk)
  exact hψ_onto.compactSpace <| QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1
    (QuotientAddGroup.continuous_mk.comp (V.continuous_adelicCombination z))

/-- The mean of a function `F` on adelic vectors over the adelic points of a subspace `Z` of `V`
modulo the rational ones, for the Haar probability measure of this compact group. It is meant for
`F` periodic under the rational points. -/
noncomputable def Space.subspaceMean (Z : Submodule E (n → E)) (F : (n → 𝔸 E) → ℂ) : ℂ :=
  haveI : CompactSpace (V.adelicPoints Z ⧸ V.ratPoints Z) := V.compactSpace_adelicPoints_quotient Z
  quotMean (V.ratPoints Z) fun x : V.adelicPoints Z ↦ F x

/-- The mean over the adelic points of the span of vectors `z i` may be computed in the coordinates
`c ↦ ∑ c i • z i`, as a mean over adelic `c` modulo rational `c`, if the function is continuous and
periodic under the rational points. -/
lemma Space.subspaceMean_span_range {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) {F : (n → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (V.ratPoints (Submodule.span E (Set.range z)))
      fun x : V.adelicPoints (Submodule.span E (Set.range z)) ↦ F x) :
    V.subspaceMean (Submodule.span E (Set.range z)) F =
      quotMean (New.ratVectors E ι) fun c : ι → 𝔸 E ↦ F (∑ i : ι, c i • V.vecAtPoint (z i)) := by
  have := V.compactSpace_adelicPoints_quotient (Submodule.span E (Set.range z))
  exact (quotMean_comp (New.ratVectors E ι) (V.adelicCombination z) hF
    (V.ratVectors_le_comap_adelicCombination z) (V.adelicCombination_surjective z)
    (V.continuous_adelicCombination z)).symm

end AdelicPoints

section IsotropicShifts

/-- On the adelic points of an isotropic subspace `Z` of `V`, the Heisenberg operators compose
without a cocycle. -/
lemma Space.rho_add_of_mem_adelicPoints {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {x y : n → 𝔸 E}
    (hx : x ∈ V.adelicPoints Z) (hy : y ∈ V.adelicPoints Z) (f : 𝒮 V) :
    V.ϱ (x + y) f = V.ϱ x (V.ϱ y f) := by
  -- The form vanishes on rational points, hence by sesquilinearity on their adelic span.
  have h_form : star y ⬝ᵥ stdForm E s *ᵥ x = 0 := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy =>
      obtain ⟨η, hη, rfl⟩ := hx
      obtain ⟨γ, hγ, rfl⟩ := hy
      rw [V.stdForm_vecAtPoint, h_iso γ hγ η hη, map_zero]
    | _ => simp [mulVec_add, mulVec_smul, *]
  have h_beta : (adelicHeisenberg E s).β x y = 1 := by simp [adelicHeisenberg, h_form]
  rw [V.heisenbergRep.mul, h_beta, one_smul]

/-- Let `Z` be an isotropic subspace of `V` and `Λ` a bounded functional that is invariant under the
Heisenberg operators of `Z`. Then `x ↦ Λ (ϱ x f)` is continuous on the adelic points of `Z` and
periodic under the rational ones. -/
lemma Space.isContPeriodic_ratPoints {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) (f : 𝒮 V) :
    IsContPeriodic (V.ratPoints Z) fun x : V.adelicPoints Z ↦ Λ (V.ϱ x f) := by
  refine ⟨by fun_prop, ?_⟩
  rintro y ⟨γ, hγ, hy⟩ x
  simp only [Submodule.coe_add, rho_add_of_mem_adelicPoints h_iso y.prop x.prop]
  rw [← hy, h_inv γ hγ]

/-- Let `V` be a hermitian space over the CM field `E` with Weil data. Let `Z` be a subspace of
`E^n` that is isotropic for the form `J` of `V`. Let `Λ` be a bounded (continuous linear) functional
on the Schwartz space `𝒮 V` with `Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f` for every rational vector
`γ ∈ Z`, where `V.ϱ x` is the Heisenberg operator of the adelic vector `x`. Then the mean
(`V.subspaceMean Z`) of `x ↦ Λ (V.ϱ x f)` over the adelic points of `Z` modulo the rational ones is,
as a function of `f`, again a bounded functional `Λ₀` on `𝒮 V`. -/
lemma Space.exists_eq_subspaceMean {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) :
    ∃ Λ₀ : 𝒮 V →L[ℂ] ℂ, ∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f) := by
  have := V.compactSpace_adelicPoints_quotient Z
  let A (q : V.adelicPoints Z ⧸ V.ratPoints Z) : 𝒮 V →L[ℂ] ℂ := Λ ∘L V.ϱ (q.out : V.adelicPoints Z)
  exact ⟨strongIntegral (Measure.addHaarMeasure ⊤) A, strongIntegral_apply _ A
    fun f ↦ (isContPeriodic_ratPoints h_iso h_inv f).integrable_out⟩

/-- Let `Z` be an isotropic subspace of `V`, `Λ` a bounded functional that is invariant under the
Heisenberg operators of `Z`, and `Λ₀` the mean of `Λ ∘ ϱ x` over the adelic points `x` of `Z` modulo
the rational ones. Then `Λ₀` is invariant under `ϱ y` for all adelic points `y` of `Z`. -/
lemma Space.subspaceMean_rho {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ Λ₀ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f)
    (h_mean : ∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f))
    {y : n → 𝔸 E} (hy : y ∈ V.adelicPoints Z) (f : 𝒮 V) : Λ₀ (V.ϱ y f) = Λ₀ f := by
  have := V.compactSpace_adelicPoints_quotient Z
  have h_shift (x : V.adelicPoints Z) : V.ϱ x (V.ϱ y f) = V.ϱ (x + y) f :=
    (rho_add_of_mem_adelicPoints h_iso x.prop hy f).symm
  simp only [h_mean, subspaceMean, h_shift]
  exact quotMean_translate (isContPeriodic_ratPoints h_iso h_inv f) ⟨y, hy⟩

/-- Let `f₀` lie in the finite part of `𝒮 V`. There is a nonzero natural number `M` such that, for
every adelic vector `u` with integral finite part, the Heisenberg operator of the finite part of
`M • u` fixes `f₀`. -/
lemma Space.exists_rho_nsmul_eq_self {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V}
    (hf₀ : f₀ ∈ V.finitePart) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ u : n → 𝔸 E, (∀ k : n, (u k).2 ∈ Ô E) →
      V.ϱ (fun k : n ↦ (0, ((M • u) k).2)) f₀ = f₀ := by
  -- The map `x ↦ ϱ (finVec x) f₀` is locally constant, and `finVec` multiplies by `α`; some `M`
  -- carries the compact set `α⁻¹ Ô ^ n` into the neighbourhood of `0` where it is constant.
  obtain ⟨M, hM, h_near⟩ : ∃ M : ℕ, M ≠ 0 ∧
      ∀ x ∈ (fun x : n → 𝔸f E ↦ (α (E := E))⁻¹.val • x) '' stdLattice E n,
        V.ϱ (finVec ((M : 𝔸f E) • x)) f₀ = V.ϱ (finVec 0) f₀ :=
    exists_natCast_smul_mem_of_isCompact E
      (stdLattice.isCompact_stdLattice.image (continuous_const_smul _))
      ((V.isLocallyConstant_rho_finVec hf₀).eventually_eq 0)
  refine ⟨M, hM, fun u hu ↦ ?_⟩
  have h_vec : (fun k : n ↦ (0, ((M • u) k).2)) =
      finVec ((M : 𝔸f E) • (α (E := E))⁻¹.val • fun k : n ↦ (u k).2) :=
    funext fun k ↦ by simp [finVec, mul_left_comm (α (E := E)).val]
  have h_zero : finVec (0 : n → 𝔸f E) = 0 := funext fun k ↦ by simp [finVec]
  rw [h_vec, h_near _ ⟨fun k ↦ (u k).2, hu, rfl⟩, h_zero, Rep.rho_zero_apply]

/-- Let `f₀` lie in the finite part of `𝒮 V` and let `ι` be a finite index type. There is `C` as
follows. Let the vectors `z i` lie in the lattice at `g` with lengths at most `δ ≥ 0`
(`latticeBall`). Then every adelic point `x` of their span has a rational translate `γ + x` such
that `ϱ (g⁻¹ (γ + x))` acts on the data `v ⊗ f₀` (`integrated`) as a real translation of `v`
(`realHeisenbergOp`) by a vector whose coordinates have modulus at most `C δ`. -/
lemma Space.exists_rho_eq_realHeisenbergOp {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G E s) (δ : ℝ) (z : ι → n → E), 0 ≤ δ →
      (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      ∀ x ∈ V.adelicPoints (Submodule.span E (Set.range z)),
      ∃ γ ∈ Submodule.span E (Set.range z), ∃ y : NumberField.InfinitePlace E × n → ℂ,
        ‖y‖ ≤ C * δ ∧
        ∀ v : fockSpace (realSigns E s),
          V.ϱ (g⁻¹.adeleMatrix *ᵥ (V.vecAtPoint γ + x)) (V.integrated v f₀) =
            V.integrated (realHeisenbergOp y v) f₀ := by
  obtain ⟨M, hM, h_fix⟩ : ∃ M : ℕ, M ≠ 0 ∧ ∀ u : n → 𝔸 E, (∀ k : n, (u k).2 ∈ Ô E) →
      V.ϱ (fun k : n ↦ (0, ((M • u) k).2)) f₀ = f₀ := exists_rho_nsmul_eq_self hf₀
  obtain ⟨R, hR, h_reduce⟩ := exists_toAdele_add_eq_nsmul E
  let σ : NumberField.InfinitePlace E → ℂ := fst (scaleIdele E).val
  refine ⟨M * Fintype.card ι * R * ‖σ⁻¹‖, by positivity, fun g δ z hδ hz x hx ↦ ?_⟩
  -- Write `x = ∑ c i • z i` and reduce the coefficients modulo `E` to `M • w i`.
  obtain ⟨c, rfl⟩ := (V.mem_adelicPoints_span_range_iff z x).1 hx
  have h_coeff (i : ι) :
      ∃ (a : E) (w : 𝔸 E), toAdele a + c i = M • w ∧ ‖w.1‖ ≤ R ∧ w.2 ∈ Ô E := h_reduce M hM (c i)
  choose a w h_eq hw_le hw_int using h_coeff
  obtain ⟨hz_int, hz_le⟩ : (∀ i : ι, z i ∈ (V.move g).baseLattice) ∧
      ∀ i : ι, ‖(V.move g).archCoords (z i)‖ ≤ δ := forall_and.1 hz
  let u : n → 𝔸 E := ∑ i : ι, w i • (V.move g).vecAtPoint (z i)
  have h_point : g⁻¹.adeleMatrix *ᵥ (V.vecAtPoint (∑ i : ι, a i • z i) +
      ∑ i : ι, c i • V.vecAtPoint (z i)) = M • u := by
    simp only [u, map_sum, LinearMap.map_smulₛₗ, ← Finset.sum_add_distrib, ← add_smul, h_eq,
      vecAtPoint_move, mulVec_sum, mulVec_smul, Finset.smul_sum, smul_assoc]
  have hu_int (k : n) : (u k).2 ∈ Ô E := by
    simp only [u, Finset.sum_apply, Prod.snd_sum]
    exact sum_mem fun i _ ↦ mul_mem (hw_int i) (hz_int i k)
  have hu_le (τ : NumberField.InfinitePlace E) (k : n) :
      ‖(u k).1 τ‖ ≤ Fintype.card ι * (R * δ) := by
    have h_term (i : ι) : ‖(w i).1 τ * ((V.move g).vecAtPoint (z i) k).1 τ‖ ≤ R * δ := by
      have h_coord : ‖((V.move g).vecAtPoint (z i) k).1 τ‖ ≤ ‖(V.move g).archCoords (z i)‖ :=
        PiLp.norm_apply_le ((V.move g).archCoords (z i)) (τ, k)
      grw [norm_mul, norm_le_pi_norm (w i).1 τ, hw_le i, h_coord, hz_le i]
    simpa [u, Finset.sum_apply, Prod.fst_sum] using
      norm_sum_le_of_le Finset.univ fun i _ ↦ h_term i
  have h_size : ‖realCoord (M • u)‖ ≤ M * Fintype.card ι * R * ‖σ⁻¹‖ * δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨τ, k⟩ ↦ ?_
    calc ‖realCoord (M • u) (τ, k)‖
      _ = M * ‖(u k).1 τ‖ * ‖σ⁻¹ τ‖ := by simp [σ, realCoord, div_eq_mul_inv]
      _ ≤ M * (Fintype.card ι * (R * δ)) * ‖σ⁻¹‖ := by grw [hu_le τ k, norm_le_pi_norm σ⁻¹ τ]
      _ = _ := by ring
  refine ⟨∑ i : ι, a i • z i, (Submodule.mem_span_range_iff_exists_fun E).2 ⟨a, rfl⟩,
    realCoord (M • u), h_size, fun v ↦ ?_⟩
  rw [h_point, rho_integrated_realCoord, h_fix u hu_int]

/-- The Heisenberg operator of `x` passes through the Weil operator `ω g` as that of `g⁻¹ x`. -/
lemma Space.rho_omega {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x : n → 𝔸 E) (f : 𝒮 V) :
    V.ϱ x (V.ω g f) = V.ω g (V.ϱ (g⁻¹.adeleMatrix *ᵥ x) f) := by
  rw [omega_rho, mulVec_mulVec, ← adeleMatrix_mul, mul_inv_cancel, adeleMatrix_one, one_mulVec]

/-- Differencing along short isotropic vectors. Let `f₀` lie in the finite part of `𝒮 V`, let `l` be
a natural number and `ι` a finite index type. There is `C` as follows. Let the vectors `z i` of the
lattice at `g` have lengths at most `δ ≥ 0` and span an isotropic subspace `Z`. Let `Λ` be a bounded
functional that is invariant under the Heisenberg operators `ϱ` of `Z`. Suppose that, for all `f`,
a bound for the differences `‖Λ (ω g f) - Λ (ϱ x (ω g f))‖` at all adelic points `x` of `Z` bounds
`‖Λ (ω g f)‖`. Then `‖Λ (ω g (v ⊗ f₀))‖ ≤ C ‖Λ ∘ ω g‖ δ ^ l ‖v‖_l` for all `v` whose moment `‖v‖_l`
(`fockMoment`) is finite. Here `v ⊗ f₀` is `V.integrated v f₀`. -/
lemma Space.exists_norm_le_of_differences {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (l : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (δ : ℝ) (z : ι → n → E) (Z : Submodule E (n → E)) (Λ : 𝒮 V →L[ℂ] ℂ),
      0 ≤ δ → (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      Submodule.span E (Set.range z) = Z →
      (∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) →
      (∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) →
      (∀ (f : 𝒮 V) (B : ℝ),
        (∀ x ∈ V.adelicPoints Z, ‖Λ (V.ω g f) - Λ (V.ϱ x (V.ω g f))‖ ≤ B) → ‖Λ (V.ω g f)‖ ≤ B) →
      ∀ v : fockSpace (realSigns E s), fockMoment l v ≠ ⊤ →
      ‖Λ (V.ω g (V.integrated v f₀))‖ ≤ C * ‖Λ ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal := by
  -- Modulo `Z`, the shifts `ϱ (g⁻¹ x)` act on `v ⊗ f₀` by real translations of size at most `C₀ δ`.
  -- On Fock space each derivative along them gains this factor and costs one moment of `v`.
  obtain ⟨C, h_fock⟩ := exists_enorm_le_mul_fockMoment_of_norm_sub_le (ε := realSigns E s) l
  obtain ⟨C₀, hC₀, h_real⟩ := exists_rho_eq_realHeisenbergOp hf₀ ι
  let J : fockSpace (realSigns E s) →L[ℂ] 𝒮 V := V.integrated.flip f₀
  refine ⟨C * ‖J‖ * C₀ ^ l, by positivity, ?_⟩
  rintro g δ z _ Λ hδ hz rfl h_iso h_inv h_shifts v hv
  let L : 𝒮 V →L[ℂ] ℂ := Λ ∘L V.ω g
  have h_diff (v : fockSpace (realSigns E s)) (B : ℝ)
      (hB : ∀ y : NumberField.InfinitePlace E × n → ℂ, ‖y‖ ≤ C₀ * δ →
        ‖(L ∘L J) v - (L ∘L J) (realHeisenbergOp y v)‖ ≤ B) :
      ‖(L ∘L J) v‖ ≤ B := by
    refine h_shifts (J v) B fun x hx ↦ ?_
    obtain ⟨γ, hγ, y, hy, h_eq⟩ := h_real g δ z hδ hz x hx
    have h_value : Λ (V.ϱ x (V.ω g (J v))) = (L ∘L J) (realHeisenbergOp y v) := by
      change Λ (V.ϱ x (V.ω g (V.integrated v f₀))) =
        Λ (V.ω g (V.integrated (realHeisenbergOp y v) f₀))
      rw [← h_eq, ← rho_omega,
        rho_add_of_mem_adelicPoints h_iso (Submodule.subset_span ⟨γ, hγ, rfl⟩) hx, h_inv γ hγ]
    rw [h_value]
    exact hB y hy
  have h_enorm : ‖(L ∘L J) v‖ₑ ≤ ENNReal.ofReal (C * ‖L ∘L J‖ * (C₀ * δ) ^ l) * fockMoment l v :=
    h_fock _ (L ∘L J) (by positivity) fun _ ↦ h_diff
  calc ‖(L ∘L J) v‖
    _ ≤ C * ‖L ∘L J‖ * (C₀ * δ) ^ l * (fockMoment l v).toReal := by
      rw [← toReal_enorm, ← toReal_ofReal_mul _ _ (by positivity)]
      exact toReal_mono (mul_ne_top ofReal_ne_top hv) h_enorm
    _ ≤ C * (‖L‖ * ‖J‖) * (C₀ * δ) ^ l * (fockMoment l v).toReal := by grw [L.opNorm_comp_le]
    _ = _ := by ring

/-- Let `f₀` lie in the finite part of `𝒮 V`, let `l` be a natural number and `ι` a finite index
type. There is `C` as follows. Let `g` be an adelic point of the unitary group, `δ ≥ 0`, and let the
vectors `z i` of the lattice at `g` have lengths at most `δ` (`latticeBall`) and span an isotropic
subspace `Z` of `V`. Let `Λ` be a bounded functional on `𝒮 V` that is invariant under the Heisenberg
operators `ϱ` of `Z`, and `Λ₀` the mean of `Λ ∘ ϱ x` over the adelic points `x` of `Z` modulo the
rational ones (it exists by `exists_eq_subspaceMean`). Then `‖(Λ - Λ₀) (ω g (v ⊗ f₀))‖ ≤ C ‖Λ ∘ ω g‖
δ ^ l ‖v‖_l` for all `v` in Fock space whose moment `‖v‖_l` (`fockMoment`) is finite. Here `ω` is
the Weil representation and `v ⊗ f₀` is `V.integrated v f₀`. -/
theorem Space.exists_norm_sub_subspaceMean_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (l : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (δ : ℝ) (z : ι → n → E) (Z : Submodule E (n → E)) (Λ Λ₀ : 𝒮 V →L[ℂ] ℂ),
      0 ≤ δ → (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      Submodule.span E (Set.range z) = Z →
      (∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) →
      (∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) →
      (∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f)) →
      ∀ v : fockSpace (realSigns E s), fockMoment l v ≠ ⊤ →
      ‖(Λ - Λ₀) (V.ω g (V.integrated v f₀))‖ ≤
        C * ‖Λ ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal := by
  -- The functional `Λ - Λ₀` has mean zero, so it is the mean of its differences, and
  -- `‖(Λ - Λ₀) ∘ ω g‖ ≤ 2 ‖Λ ∘ ω g‖` because the operators `ϱ` preserve norms.
  obtain ⟨C, hC, h_differences⟩ := exists_norm_le_of_differences hf₀ l ι
  refine ⟨2 * C, by positivity, fun g δ z Z Λ Λ₀ hδ hz hZ h_iso h_inv h_mean v hv ↦ ?_⟩
  have := V.compactSpace_adelicPoints_quotient Z
  have h_norm_mean : ‖Λ₀ ∘L V.ω g‖ ≤ ‖Λ ∘L V.ω g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h_term (x : V.adelicPoints Z) : ‖Λ (V.ϱ x (V.ω g f))‖ ≤ ‖Λ ∘L V.ω g‖ * ‖f‖ := by
      rw [rho_omega, ← V.heisenbergRep.norm_map (g⁻¹.adeleMatrix *ᵥ x) f]
      exact (Λ ∘L V.ω g).le_opNorm _
    rw [ContinuousLinearMap.comp_apply, h_mean]
    exact norm_quotMean_le _ h_term
  have h_norm : ‖(Λ - Λ₀) ∘L V.ω g‖ ≤ 2 * ‖Λ ∘L V.ω g‖ := by
    grw [ContinuousLinearMap.sub_comp, norm_sub_le, h_norm_mean, two_mul]
  have h_mean_inv {x : n → 𝔸 E} (hx : x ∈ V.adelicPoints Z) (f : 𝒮 V) : Λ₀ (V.ϱ x f) = Λ₀ f :=
    subspaceMean_rho h_iso h_inv h_mean hx f
  have h_inv_sub (γ : n → E) (hγ : γ ∈ Z) (f : 𝒮 V) :
      (Λ - Λ₀) (V.ϱ (V.vecAtPoint γ) f) = (Λ - Λ₀) f := by
    simp only [_root_.sub_apply, h_inv γ hγ, h_mean_inv (Submodule.subset_span ⟨γ, hγ, rfl⟩)]
  have h_as_mean (f : 𝒮 V) : (Λ - Λ₀) f = quotMean (V.ratPoints Z)
      fun x : V.adelicPoints Z ↦ (Λ - Λ₀) f - (Λ - Λ₀) (V.ϱ x f) := by
    simp only [_root_.sub_apply, h_mean_inv (Submodule.coe_mem _), sub_sub_sub_cancel_right]
    rw [h_mean, subspaceMean, quotMean, quotMean,
      integral_sub (integrable_const _) (isContPeriodic_ratPoints h_iso h_inv f).integrable_out]
    simp
  have h_shifts (f : 𝒮 V) (B : ℝ) (hB : ∀ x ∈ V.adelicPoints Z,
      ‖(Λ - Λ₀) (V.ω g f) - (Λ - Λ₀) (V.ϱ x (V.ω g f))‖ ≤ B) : ‖(Λ - Λ₀) (V.ω g f)‖ ≤ B := by
    rw [h_as_mean]
    exact norm_quotMean_le _ fun x ↦ hB x (Submodule.coe_mem x)
  calc ‖(Λ - Λ₀) (V.ω g (V.integrated v f₀))‖
    _ ≤ C * ‖(Λ - Λ₀) ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal :=
      h_differences g δ z Z (Λ - Λ₀) hδ hz hZ h_iso h_inv_sub h_shifts v hv
    _ ≤ C * (2 * ‖Λ ∘L V.ω g‖) * δ ^ l * (fockMoment l v).toReal := by gcongr
    _ = _ := by ring

end IsotropicShifts

end KernelDecay

end New

end

end GrhPort5

-- Lib.Weil.DualPair.ThetaLiftConvergence
section GrhPort6

/-!
# Growth of theta kernels and convergence of theta lifts

This file proves growth estimates for theta kernels `(g, h) ↦ θ (ω (g, h) φ)` on the product of
the adelic groups of two spaces `S` and `T`, for a representation `ω`, a functional `θ` and a
vector `φ`. Using reduction theory, it first bounds the norm of `ω (g₀, γ g)`, for fixed `g₀` and
a suitable rational translate `γ g`, by a power of the height `New.Space.height` of `g`. The lift
`New.Space.lift` of a function `y` integrates the kernel against `y g` over `[S] = Γ_S \ G_S`.
For `y` of rapid decay the lift converges, the lifts from `S` and from `T` are transposes of each
other, and the adjoint of the lift for the Petersson products is the descent.

## Main definitions and results

* `New.ThetaKernel.moderate_growth`: the kernel grows at most like a power of the heights
  `New.Space.height`.
* `New.ThetaKernel.integrable_theta_mul`, `New.ThetaKernel.liftBilin`,
  `New.ThetaKernel.exists_clm_lift`: for `y` of rapid decay (`New.Space.rapidFunctions`) the lift
  converges, is bilinear in `φ` and `y`, and is continuous in `φ`.
* `New.ThetaKernel.integral_mul_lift_eq_integral_mul_lift_swap`,
  `New.ThetaKernel.petersson_lift_eq_petersson_descent`: the lifts from `S` and from `T` are
  transposes of each other, and the descent is the adjoint of the lift.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

/-!
## Bounds on the operators of a theta kernel

Let `Θ` be a theta kernel (`New.ThetaKernel`) for spaces `S` and `V`, acting by ω on a Banach space.
-/

namespace New.ThetaKernel

open Matrix Space G Norms.L2Operator Prod
open NumberField (InfinitePlace)
open DiscreteSeries (exists_conj_mem_dilationGroup)

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {V : Space E n' t} (Θ : ThetaKernel X S V)

/-- The operator norms ‖ω(k)‖ of a theta kernel on a Banach space are bounded for k in a compact
subset of the product of the two adelic groups (Banach–Steinhaus). -/
lemma exists_norm_le_of_isCompact {K : Set (G E s × G E t)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ k ∈ K, ‖Θ.ω k‖ ≤ C := by
  -- Each orbit map is continuous, hence bounded on `K`; then apply the Banach–Steinhaus theorem.
  have orbit_bdd (φ : X) : ∃ C : ℝ, ∀ k : K, ‖Θ.ω k φ‖ ≤ C := by
    simpa only [Subtype.forall] using
      hK.exists_bound_of_continuousOn (f := fun k ↦ Θ.ω k φ) (by fun_prop)
  simpa only [Subtype.forall] using banach_steinhaus orbit_bdd

/-- One step of reduction: for `g` an adelic point of the unitary group of `V`, there is an
archimedean point `y` with operator norm at most `2` at every infinite place such that the height of
`g (y,1)⁻¹` is at most half the height of `g`, or at most `2`. Height is 1/λ, where λ is the first
minimum, cut off at 1, of `V` moved by `g`. -/
theorem _root_.New.Space.exists_height_mul_inv_le_max (V : Space E n' t) (g : G E t) :
    ∃ y : GInf E t, (∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2) ∧
      V.height (g * (y, 1)⁻¹) ≤ max (V.height g / 2) 2 := by
  -- The point `y` doubles the lattice vectors of length below `1` and at most halves the others.
  let W : Space E n' t := V.move g
  -- The lattice vectors of length below `1` are orthogonal to one another, so they span an
  -- isotropic space.
  let A (w : InfinitePlace E) : Matrix n' {ξ ∈ W.baseLattice | ‖W.archCoords ξ‖ < 1} ℂ :=
    fun i ξ ↦ W.archCoords ξ (w, i)
  have h_iso (w : InfinitePlace E) : (A w)ᴴ * (signMatrix t * A w) = 0 := by
    ext ⟨ξ, hξ, hξ_short⟩ ⟨η, hη, hη_short⟩
    refine (stdForm_dotProduct_fst (W.vecAtPoint ξ) (W.vecAtPoint η) w).symm.trans ?_
    rw [stdForm_vecAtPoint,
      form_eq_zero_of_norm_mul_lt_one hξ hη (by grw [hη_short.le, mul_one, hξ_short])]
    simp
  -- `y w` is within distance `1` of `1` and is a dilation along this space by the factor `2`.
  have h_dilation (w : InfinitePlace E) : ∃ z : USign t,
      dist (z : Matrix n' n' ℂ) 1 ≤ 1 ∧ ((z : GL n' ℂ) : Matrix n' n' ℂ) * A w = (2 : ℂ) • A w := by
    obtain ⟨z, hz_near, hz_dil, -⟩ := exists_conj_mem_dilationGroup (h_iso w) 1 one_pos
    exact ⟨z, hz_near, by simpa [one_add_one_eq_two] using hz_dil⟩
  choose y y_near y_dil using h_dilation
  have y_norm (w : InfinitePlace E) : ‖((y w : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by
    grw [norm_le_norm_add_const_of_dist_le (y_near w), (IsStarProjection.one _).norm_le,
      one_add_one_eq_two]
  -- At `g y⁻¹` the lattice is no larger, and a vector has at least half its length at `g`, and
  -- twice it if that is below `1`.
  let W' : Space E n' t := V.move (g * (y⁻¹, 1))
  have h_half (ξ : n' → E) : (ξ ∈ W'.baseLattice → ξ ∈ W.baseLattice) ∧
      ‖W.archCoords ξ‖ ≤ 2 * ‖W'.archCoords ξ‖ := by
    -- The coordinates of `ξ` at `g` are those at `g y⁻¹` moved by `(y⁻¹, 1)`, which has norm at
    -- most `2` at every infinite place and is the identity at the finite places.
    have h_norm (w : InfinitePlace E) : ‖(adeleMatrix (y⁻¹, 1)).map fun a : 𝔸 E ↦ a.1 w‖ ≤ 2 :=
      (U.norm_inv _).trans_le (y_norm w)
    have h_crd : W.vecAtPoint ξ = (1 : ℕ) • adeleMatrix (y⁻¹, 1) *ᵥ W'.vecAtPoint ξ := by
      -- `-inv_mk`: with it simp expands inverses of pairs, such as `(y⁻¹, 1)⁻¹` into `(y, 1)`.
      simp [W, W', -inv_mk, vecAtPoint_move, adeleMatrix]
    simpa [ite_mem, Matrix.one_apply] using
      W.mem_and_norm_le_of_vecAtPoint ξ W' ξ (adeleMatrix (y⁻¹, 1)) 1 h_norm h_crd
  have h_double (ξ : n' → E) (hξ : ξ ∈ W.baseLattice) (hξ_short : ‖W.archCoords ξ‖ < 1) :
      W'.archCoords ξ = (2 : ℂ) • W.archCoords ξ := by
    have h_vec : W'.vecAtPoint ξ = adeleMatrix ((y, 1) : G E t) *ᵥ W.vecAtPoint ξ := by
      simp [W, W', vecAtPoint_move, adeleMatrix_mul]
    ext ⟨w, i⟩
    calc W'.archCoords ξ (w, i) = evalInf w ((adeleMatrix ((y, 1) : G E t) *ᵥ W.vecAtPoint ξ) i) :=
        congrArg (fun v : n' → 𝔸 E ↦ evalInf w (v i)) h_vec
      _ = (((y w : GL n' ℂ) : Matrix n' n' ℂ) * A w) i ⟨ξ, hξ, hξ_short⟩ :=
        (evalInf w).map_mulVec _ _ i
      _ = ((2 : ℂ) • W.archCoords ξ) (w, i) := by
        rw [y_dil]
        rfl
  have h_min : min (2 * W.firstMinimum) 2⁻¹ ≤ W'.firstMinimum := by
    refine le_firstMinimum_iff.mpr ⟨min_le_of_right_le (by norm_num), fun ξ hξ hξ_ne ↦ ?_⟩
    obtain ⟨h_lattice, h_le⟩ := h_half ξ
    by_cases hξ_short : ‖W.archCoords ξ‖ < 1
    · -- A short vector has twice its length at `g y⁻¹`.
      have h_norm_eq : ‖W'.archCoords ξ‖ = 2 * ‖W.archCoords ξ‖ := by
        simp [h_double ξ (h_lattice hξ) hξ_short, norm_smul]
      exact min_le_of_left_le (by linarith [firstMinimum_le (h_lattice hξ) hξ_ne])
    · -- A long vector keeps at least half its length.
      exact min_le_of_right_le (by linarith)
  refine ⟨y, y_norm, ?_⟩
  calc V.height (g * (y, 1)⁻¹) = W'.firstMinimum⁻¹ := by simp [height, W']
    _ ≤ (min (2 * W.firstMinimum) 2⁻¹)⁻¹ :=
      inv_anti₀ (lt_min (mul_pos two_pos firstMinimum_pos) (by norm_num)) h_min
    _ ≤ max (V.height g / 2) 2 := by
      rcases min_choice (2 * W.firstMinimum) 2⁻¹ with h_eq | h_eq <;>
        simp [h_eq, height, W, div_eq_mul_inv]

/-- Reduction theory with a height bound: there is a compact set `Ω` such that every `g` has a
rational `γ` and a real point `x` with `γ g x⁻¹ ∈ Ω` and operator norm at most the height of `g`
at every infinite place. Here `x` is the product of a list `l` of real points of norm at most `2`,
and `2 ^ l.length` is at most the height of `g`. -/
theorem _root_.New.Space.exists_reduction_norm_le_height (V : Space E n' t) :
    ∃ Ω : Set (G E t), IsCompact Ω ∧ ∀ g : G E t, ∃ γ ∈ V.Γ, ∃ l : List (GInf E t),
      γ * g * (l.prod, 1)⁻¹ ∈ Ω ∧
      (∀ τ : InfinitePlace E, ‖((l.prod τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ V.height g) ∧
      2 ^ l.length ≤ V.height g ∧
      ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by
  -- Let `2 ^ k ≤ height g < 2 ^ (k + 1)`. After `k` halving steps the height is at most `2`, and
  -- Mahler's criterion applies.
  obtain ⟨Ω, hΩ, h_mahler⟩ := V.mahler_criterion 2
  -- By induction on `k`: `g` of height at most `2 ^ (k + 1)` is reduced by `k` steps.
  have h_reduce (k : ℕ) (g : G E t) (hg : V.height g ≤ 2 ^ (k + 1)) :
      ∃ γ ∈ V.Γ, ∃ l : List (GInf E t), l.length = k ∧ γ * g * (l.prod, 1)⁻¹ ∈ Ω ∧
        (∀ τ : InfinitePlace E, ‖((l.prod τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 ^ k) ∧
        ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by
    induction k generalizing g with
    | zero =>
      obtain ⟨γ, hγ, h_mem⟩ := h_mahler g (by simpa using hg)
      refine ⟨γ, hγ, [], rfl, by simpa [mul_def] using h_mem, fun τ ↦ ?_, by simp⟩
      simpa using (IsStarProjection.one _).norm_le
    | succ k ih =>
      -- One halving step by `y`, then the induction hypothesis at `g y⁻¹`.
      obtain ⟨y, hy_norm, hy_height⟩ := V.exists_height_mul_inv_le_max g
      have h_height : V.height (g * (y, 1)⁻¹) ≤ 2 ^ (k + 1) :=
        hy_height.trans (max_le (by linarith [pow_succ (2 : ℝ) (k + 1)])
          (le_self_pow₀ one_le_two k.succ_ne_zero))
      obtain ⟨γ, hγ, l, rfl, h_mem, hl_norm, hl_factors⟩ := ih _ h_height
      refine ⟨γ, hγ, l ++ [y], by simp, by simpa [mul_assoc] using h_mem, fun τ ↦ ?_, ?_⟩
      · simpa [pow_succ] using norm_mul_le_of_le (hl_norm τ) (hy_norm τ)
      · simpa [or_imp, forall_and] using ⟨hl_factors, hy_norm⟩
  refine ⟨Ω, hΩ, fun g ↦ ?_⟩
  obtain ⟨k, h_le, h_lt⟩ := exists_nat_pow_near (one_le_height g) one_lt_two
  obtain ⟨γ, hγ, l, rfl, h_mem, hl_norm, hl_factors⟩ := h_reduce k g h_lt.le
  exact ⟨γ, hγ, l, h_mem, fun τ ↦ (hl_norm τ).trans h_le, h_le, hl_factors⟩

/-- Fix `g₀` in the group of `S`. For every large exponent `a`, each `g` in the group of `V` has a
rational translate `γ g` such that the operator `ω (g₀, γ g)` has norm at most
`(2 * height g) ^ a`. -/
theorem eventually_exists_norm_omega_le_mul_height_pow (g₀ : G E s) :
    ∀ᶠ a : ℕ in Filter.atTop, ∀ g : G E t, ∃ γ ∈ V.Γ,
      ‖Θ.ω (g₀, γ * g)‖ ≤ 2 ^ a * V.height g ^ a := by
  -- Write `γ g = z x` with `z` in a compact set and `x` a product of `k` real points of norm at
  -- most `2`, where `2 ^ k ≤ height g`. Each of the `k + 1` factors acts with norm at most `2 ^ a`.
  obtain ⟨Ω, hΩ, h_reduce⟩ := V.exists_reduction_norm_le_height
  -- The real points `(x, 1)` with `‖x_τ‖ ≤ 2` at every infinite place.
  let B : Set (G E t) := (Set.univ.pi fun _ : InfinitePlace E ↦
    {y : USign t | ‖((y : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2}) ×ˢ {1}
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_U_norm_le 2).prod isCompact_singleton
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ ({g₀, 1} : Set (G E s)) ×ˢ (Ω ∪ B), ‖Θ.ω x‖ ≤ C :=
    Θ.exists_norm_le_of_isCompact ((isCompact_singleton.insert g₀).prod (hΩ.union hB))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop C] with a ha g
  -- Each factor acts with norm at most `2 ^ a`, by induction on the list.
  have h_prod {z : G E t} (hz : z ∈ Ω) (l : List (GInf E t))
      (hl : ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2) :
      ‖Θ.ω (g₀, z * (l.prod, 1))‖ ≤ 2 ^ a * (2 ^ a) ^ l.length := by
    induction l using List.reverseRecOn with
    | nil => simpa [mul_def] using (hC (g₀, z) (by simp [hz])).trans ha
    | append_singleton l y ih =>
      have hy : ‖Θ.ω (1, y, 1)‖ ≤ 2 ^ a := (hC (1, y, 1) (by simp [B, hl y (by simp)])).trans ha
      calc ‖Θ.ω (g₀, z * ((l ++ [y]).prod, 1))‖
          = ‖Θ.ω (g₀, z * (l.prod, 1)) * Θ.ω (1, y, 1)‖ := by simp [mul_def, mul_assoc, ← map_mul]
        _ ≤ 2 ^ a * (2 ^ a) ^ l.length * 2 ^ a := by
            grw [norm_mul_le, ih fun x hx ↦ hl x (by simp [hx]), hy]
        _ = 2 ^ a * (2 ^ a) ^ (l ++ [y]).length := by simp [pow_succ, mul_assoc]
  obtain ⟨γ, hγ, l, h_mem, -, h_length, h_factors⟩ := h_reduce g
  have h_le : ‖Θ.ω (g₀, γ * g)‖ ≤ 2 ^ a * (2 ^ a) ^ l.length := by
    simpa only [inv_mul_cancel_right] using h_prod h_mem l h_factors
  exact ⟨γ, hγ, by grw [h_le, pow_right_comm, h_length]⟩

omit [CMType E] in
/-- The real Weil representation of a pair of ranks `n`, `n'`, which depends on `γ`, `γ'` only
through a scalar of modulus one, has at `(y, y')` operator norm at most the norm of the vacuum times
`(‖y‖ ‖y'‖) ^ (n n')`, where the norm of a real point is the product of the operator norms of its
components at the infinite places. -/
theorem _root_.New.norm_realPairWeil_le [NumberField E] (γ γ' : InfinitePlace E → ℤ)
    (y : GInf E s) (y' : GInf E t) :
    ‖realPairWeil γ γ' (y, y')‖ ≤ ‖(Fock.vacVector : PairFock E s t)‖ *
      ((∏ τ : InfinitePlace E, ‖((y τ : GL n ℂ) : Matrix n n ℂ)‖) *
        ∏ τ : InfinitePlace E, ‖((y' τ : GL n' ℂ) : Matrix n' n' ℂ)‖) ^
          (Fintype.card n * Fintype.card n') := by
  -- The determinants have modulus one, and at each place the multiplier is a minor of size at most
  -- `n n'` of the matrix of `x ↦ y' x y⁻¹`.
  have h_det : ‖realPairWeil γ γ' (y, y')‖ = ‖Fock.realWeil (pairHomInf (y, y'))‖ := by
    change ‖(_ : ℂ) • Fock.realWeil (pairHomInf (y, y'))‖ = _
    simp [norm_smul]
  have h_multiplier : Fock.realMultiplier (pairHomInf (y, y')) =
      ∏ τ : InfinitePlace E, Fock.realMultiplier (Fock.pairHom t s (y τ, y' τ)) :=
    Fock.realMultiplier_blockU _
  rw [h_det, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  grw [Fock.norm_realWeil_le, h_multiplier, norm_prod]
  gcongr with τ
  grw [Fock.norm_realMultiplier_le, Fock.norm_pairHom_le, Fintype.card_prod,
    mul_comm (Fintype.card n')]

/-- Let `S` and `T` be hermitian spaces of ranks `n` and `n'`, let `a` and `b` be automorphic
characters, and let `pairWeil S T a b` be the resulting Weil representation of the product of the
two adelic unitary groups. For a compact set `Ξ` of adelic points there is a constant `C`, depending
on `S`, `T`, `a`, `b` and `Ξ`, such that for every `z` in `Ξ` and all archimedean points `y`, `y'`
(placed in the infinite components of the two groups), the operator
`pairWeil S T a b (z ((y, 1), (y', 1)))` has norm at most `C (‖y‖ ‖y'‖) ^ (n n')`. Here the norm of
an archimedean point is the product of the operator norms of its components at the infinite places,
and the exponent is the product of the cardinalities of `n` and `n'`. -/
theorem _root_.New.exists_norm_pairWeil_mul_real_le [WeilData E] (S : Space E n s)
    (T : Space E n' t) (a b : AutChar E) {Ξ : Set (G E s × G E t)} (hΞ : IsCompact Ξ) :
    ∃ C : ℝ, ∀ z ∈ Ξ, ∀ (y : GInf E s) (y' : GInf E t),
      ‖pairWeil S T a b (z * ((y, 1), (y', 1)))‖ ≤ C *
        ((∏ τ : InfinitePlace E, ‖((y τ : GL n ℂ) : Matrix n n ℂ)‖) *
          ∏ τ : InfinitePlace E, ‖((y' τ : GL n' ℂ) : Matrix n' n' ℂ)‖) ^
            (Fintype.card n * Fintype.card n') := by
  -- The operators are bounded on `Ξ`; at a real point the characters have modulus one and the
  -- multiplier is a product of minors of size at most `n n'`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z ∈ Ξ, ‖pairWeil S T a b z‖ ≤ C :=
    (pairThetaKer S T a b).exists_norm_le_of_isCompact hΞ
  refine ⟨C * ‖(S.hom T).vacElem‖, fun z hz y y' ↦ ?_⟩
  have h_char : ‖pairWeil S T a b ((y, 1), (y', 1))‖ =
      ‖(S.hom T).ω (G.onHom ((y, 1), (y', 1)))‖ := by
    change ‖pairChar a b _ • (S.hom T).ω _‖ = _
    simp [norm_smul, pairChar_apply, Circle.norm_coe]
  have h_multiplier : weilMultiplier (G.onHom (((y, 1), (y', 1)) : G E s × G E t)) =
      ∏ τ : InfinitePlace E, Fock.realMultiplier (Fock.pairHom t s (y τ, y' τ)) := by
    simp [weilMultiplier, G.onHom_eq, Prod.mk_one_one, finMultiplier_eq_one_of_mem]
  have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (hC z hz)
  rw [map_mul, ← Finset.prod_mul_distrib, ← Finset.prod_pow, mul_assoc]
  grw [norm_mul_le, hC z hz, h_char, norm_omega_le, h_multiplier, norm_prod]
  gcongr with τ
  grw [Fock.norm_realMultiplier_le, Fock.norm_pairHom_le, Fintype.card_prod,
    mul_comm (Fintype.card n')]

end New.ThetaKernel

namespace New

/-! ## Convergence and adjointness of theta lifts of rapid functions -/

section Lift

open MeasureTheory Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ}
  (K : ThetaKernel X S T)

/-- The theta lift from S with datum φ is the function h ↦ ∫_{Γ_S\G} θ(ω(g, h)φ) y(g) dg on the
group of T. -/
def Space.lift (φ : X) (y : G E s → ℂ) (h : G E t) : ℂ :=
  ∫ g : G E s, K.θ (K.ω (g, h) φ) * y g ∂S.quotMeasure

variable (S T) in
/-- A continuous function `weightFn` of moderate growth on the adelic unitary group of `S`, with a
continuous map `comparisonMap` to the group of `T` whose heights are bounded by a constant times the
heights in `S`. -/
structure Space.ModerateWeight where
  /-- The weight function, continuous on the group of `S`. -/
  weightFn : C(G E s, ℂ)
  /-- A continuous map from the group of `S` to the group of `T`. -/
  comparisonMap : C(G E s, G E t)
  /-- The weight function has moderate growth for `S`. -/
  isModerate : S.IsModerate weightFn
  /-- The height in `T` of the image of `g` is at most a constant times the height of `g` in `S`. -/
  height_le : ∃ C : ℝ, ∀ g : G E s, T.height (comparisonMap g) ≤ S.height g * C

omit [CompleteSpace X] in
/-- Translating the argument of the lift on the right by `k` translates the datum: the lift of `y`
with datum `φ` at `h k` is the lift with datum `K.ω (1, k) φ` at `h`. -/
lemma lift_mul_right (h k : G E t) : lift K φ y (h * k) = lift K (K.ω (1, k) φ) y h := by
  simp [lift, rep_apply_apply]

namespace ThetaKernel

/-- The theta kernel for the pair `T`, `S`. It uses the representation `(h, g) ↦ ω (g, h)` of the
pair of groups in the other order, and the same functional `K.θ`. Its lifts are the transposed
lifts of `K`. -/
@[simps]
abbrev swap : ThetaKernel X T S where
  ω := K.ω.comp MulEquiv.prodComm.toMonoidHom
  θ := K.θ
  continuous := by
    simp
    fun_prop
  rat_mul := by simp_all [K.rat_mul]

omit [CompleteSpace X] in
/-- The kernel `g ↦ θ (ω (g, h) φ)` is left invariant under the rational points `S.Γ`. -/
lemma theta_rat_mul {h : G E t} :
    ∀ γ ∈ S.Γ, ∀ g : G E s, K.θ (K.ω (γ * g, h) φ) = K.θ (K.ω (g, h) φ) :=
  fun γ hγ g ↦ by simpa only [one_mul] using K.rat_mul hγ (one_mem _) g h φ

omit [CompleteSpace X] in
/-- If the datum `φ` is fixed by `ω ((1, k), 1)` for `k` in an open subgroup `L` of `G_f`, the
kernel `g ↦ θ (ω (g, h) φ)` is automorphic for `S`: continuous, left invariant under `S.Γ`, and of
some level. -/
lemma isAutomorphic (L : OpenSubgroup (Gf E n)) (hL_fix : ∀ k ∈ L, K.ω ((1, k), 1) φ = φ)
    (h : G E t) : S.IsAutomorphic fun g : G E s ↦ K.θ (K.ω (g, h) φ) := by
  refine ⟨by fun_prop, K.theta_rat_mul, L, fun k hk g ↦ ?_⟩
  nth_rw 2 [← hL_fix k hk]
  simp [rep_apply_apply]

/-- Moderate growth of theta kernels: for a kernel (ω, θ) for S, T there are C and A with
|θ(ω(g, h)φ)| ≤ C‖φ‖(ht(g) ht(h))^A for all g, h and all data φ. -/
lemma moderate_growth :
    ∃ (C : ℝ) (A : ℕ), ∀ (g : G E s) (h : G E t) (φ : X),
      ‖K.θ (K.ω (g, h) φ)‖ ≤ C * ‖φ‖ * (S.height g * T.height h) ^ A := by
  -- Reduce each variable separately, with one exponent `A` for both: the kernel does not change
  -- under left multiplication by a rational pair `(γ, δ)`, and `K.ω (γ * g, δ * h)` is the product
  -- of `K.ω (γ * g, 1)` and `K.ω (1, δ * h)`, each bounded by
  -- `eventually_exists_norm_omega_le_mul_height_pow`.
  obtain ⟨A, h_left, h_right⟩ : ∃ A : ℕ,
      (∀ g : G E s, ∃ γ ∈ S.Γ, ‖K.swap.ω (1, γ * g)‖ ≤ 2 ^ A * S.height g ^ A) ∧
      ∀ h : G E t, ∃ δ ∈ T.Γ, ‖K.ω (1, δ * h)‖ ≤ 2 ^ A * T.height h ^ A :=
    ((K.swap.eventually_exists_norm_omega_le_mul_height_pow 1).and
      (K.eventually_exists_norm_omega_le_mul_height_pow 1)).exists
  refine ⟨‖K.θ‖ * 2 ^ A * 2 ^ A, A, fun g h φ ↦ ?_⟩
  obtain ⟨γ, hγ, hγ_le⟩ := h_left g
  obtain ⟨δ, hδ, hδ_le⟩ := h_right h
  calc _ = ‖K.θ ((K.swap.ω (1, γ * g) * K.ω (1, δ * h)) φ)‖ := by
        simp [K.rat_mul hγ hδ, rep_apply_apply]
    _ ≤ ‖K.θ‖ * (2 ^ A * S.height g ^ A * (2 ^ A * T.height h ^ A) * ‖φ‖) := by
        grw [K.θ.le_opNorm, ContinuousLinearMap.le_opNorm, norm_mul_le_of_le hγ_le hδ_le]
    _ = _ := by ring

/-- For fixed `h` and `φ`, the kernel `g ↦ θ (ω (g, h) φ)` has moderate growth on the group of
`S`: it is at most a constant times a power of the height. -/
lemma isModerate (φ : X) (h : G E t) : S.IsModerate fun g : G E s ↦ K.θ (K.ω (g, h) φ) := by
  obtain ⟨C, A, h_growth⟩ := K.swap.moderate_growth
  exact ⟨C * ‖φ‖ * T.height h ^ A, A, fun g ↦ by simpa [mul_pow, ← mul_assoc] using h_growth h g φ⟩

section

omit [CompleteSpace X]

/-- The lift is left invariant under the rational points `T.Γ`. -/
lemma fixesLeft_lift : T.Γ.FixesLeft (lift K φ y) :=
  fun γ hγ h ↦ by simp [← K.rat_mul (one_mem _) hγ _ h, lift]

/-- Equivariance of the theta lift: for a theta kernel and y automorphic on the group of S, the
lift of y with datum φ, at hl, equals the lift of g ↦ y(gk) with datum ω(k, l)φ, at h. -/
lemma lift_equivariant (hy : S.IsAutomorphic y) (φ : X) (k : G E s) (l h : G E t) :
    lift K φ y (h * l) = lift K (K.ω (k, l) φ) (fun g : G E s ↦ y (g * k)) h := by
  obtain ⟨hy_cont, hy_rat, -⟩ := hy
  -- Translate the variable of integration by `k`; the integrand is left invariant under `S.Γ`.
  have h_rat : S.Γ.FixesLeft fun g : G E s ↦ K.θ (K.ω (g, h * l) φ) * y g :=
    fun γ hγ g ↦ by simp only [K.theta_rat_mul γ hγ g, hy_rat γ hγ g]
  obtain ⟨h_shift, -⟩ := integral_comp_mul_right k h_rat
  calc lift K φ y (h * l) = ∫ g, K.θ (K.ω (g * k, h * l) φ) * y (g * k) ∂S.quotMeasure :=
      h_shift.symm
    _ = lift K (K.ω (k, l) φ) (fun g : G E s ↦ y (g * k)) h := by simp [lift, rep_apply_apply]

/-- For `y` automorphic, the lift with datum `ω (k, 1) φ` is the lift of `g ↦ y (g k⁻¹)` with
datum `φ`. -/
lemma lift_omega_left (hy : S.IsAutomorphic y) (k : G E s) :
    lift K (K.ω (k, 1) φ) y = lift K φ fun g : G E s ↦ y (g * k⁻¹) := by
  funext h
  have h_eq : lift K (K.ω (k, 1) φ) y (h * 1) =
      lift K (K.ω (k⁻¹, 1) (K.ω (k, 1) φ)) (fun g : G E s ↦ y (g * k⁻¹)) h :=
    K.lift_equivariant hy (K.ω (k, 1) φ) k⁻¹ 1 h
  simpa [lift, rep_apply_apply] using h_eq

end

/-- For `y` automorphic of rapid decay for `S` (`S.rapidFunctions`), the integrand
`θ (ω (g, h) φ) y (g)` of the lift is bounded in `g`: there are `C` and `A` with
`|θ (ω (g, h) φ) y (g)| ≤ ht(h)^A |C| ‖φ‖` for all `φ`, `g` and `h`. -/
lemma exists_norm_theta_mul_le (hy : y ∈ S.rapidFunctions) :
    ∃ (C : ℝ) (A : ℕ), ∀ (φ : X) (g : G E s) (h : G E t),
      ‖K.θ (K.ω (g, h) φ) * y g‖ ≤ T.height h ^ A * |C| * ‖φ‖ := by
  -- The kernel grows like a power `A` of both heights; the decay of `y` absorbs the height of `g`.
  obtain ⟨C, A, h_growth⟩ := K.moderate_growth
  obtain ⟨-, hy_rapid⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  obtain ⟨D, h_decay⟩ : ∃ D : ℝ, ∀ g : G E s, ‖y g‖ * S.height g ^ A ≤ D := hy_rapid A
  refine ⟨|C| * D, A, fun φ g h ↦ ?_⟩
  have hg_pos : 0 < S.height g := S.height_pos g
  have hh_pos : 0 < T.height h := T.height_pos h
  calc _ ≤ |C| * ‖φ‖ * (S.height g * T.height h) ^ A * ‖y g‖ := by
        grw [norm_mul, h_growth, le_abs_self C]
    _ = T.height h ^ A * (|C| * (‖y g‖ * S.height g ^ A)) * ‖φ‖ := by ring
    _ ≤ T.height h ^ A * |(|C| * D)| * ‖φ‖ := by grw [h_decay, ← le_abs_self (|C| * D)]

/-- For `y` automorphic of rapid decay for `S`, the integrand `g ↦ θ (ω (g, h) φ) y (g)` of the
lift is integrable on `S.Γ \ G`. -/
lemma integrable_theta_mul (hy : y ∈ S.rapidFunctions) (φ : X) (h : G E t) :
    Integrable (fun g : G E s ↦ K.θ (K.ω (g, h) φ) * y g) S.quotMeasure := by
  obtain ⟨hy_aut, hy_rapid⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  exact (hy_rapid.mul (K.isModerate φ h)).integrable (.mul (by fun_prop) hy_aut.continuous)

variable (hr : y ∈ S.rapidFunctions) in
include hr in
/-- The theta lift (φ, y) ↦ `New.Space.lift` K φ y as a ℂ-bilinear map from X and rapidly
decaying automorphic functions for S to functions on the group of T. The definition also takes an
argument `hr : y ∈ S.rapidFunctions` for a function `y` that the map does not use. -/
def liftBilin : X →ₗ[ℂ] S.rapidFunctions.1 →ₗ[ℂ] G E t → ℂ :=
  LinearMap.mk₂ ℂ (fun φ y ↦ lift K φ y)
    (by simp [add_mul, funext_iff, integral_add, integrable_theta_mul, lift])
    (by simp [funext_iff, lift, ← integral_const_mul, ← mul_assoc])
    (by simp [funext_iff, mul_add, integral_add, integrable_theta_mul, lift])
    (by simp [funext_iff, mul_left_comm, lift, ← integral_const_mul])

/-- For y automorphic of rapid decay for S and each h in the group of T, the value at h of the
theta lift of y is a continuous linear functional of the datum φ. -/
lemma exists_clm_lift (hy : y ∈ S.rapidFunctions) :
    ∃ L : G E t → X →L[ℂ] ℂ, ∀ (φ : X) (h : G E t), lift K φ y h = L h φ := by
  -- `L h` is the strong integral over `g` of the functionals `y g • K.θ ∘L K.ω (g, h)`.
  refine ⟨fun h ↦ strongIntegral S.quotMeasure fun g ↦ y g • K.θ ∘L K.ω (g, h), fun φ h ↦ ?_⟩
  simp [strongIntegral_apply, mul_comm (y _), integrable_theta_mul, hy, lift]

/-- The theta lift of an automorphic function `y` of rapid decay for `S`, with any datum `φ`, is a
continuous function on the group of `T`. -/
lemma continuous_lift (hy : y ∈ S.rapidFunctions) : Continuous (lift K φ y) := by
  -- The value at `h` is the value at `1` of the lift with datum `K.ω (1, h) φ`, and the value at
  -- `1` is a continuous linear functional of the datum.
  obtain ⟨L, hL⟩ : ∃ L : G E t → X →L[ℂ] ℂ, ∀ (ψ : X) (h : G E t), lift K ψ y h = L h ψ :=
    K.exists_clm_lift hy
  have h_value (h : G E t) : lift K φ y h = L 1 (K.ω (1, h) φ) := by
    rw [← hL, ← lift_mul_right, one_mul]
  have h_orbit : Continuous fun h : G E t ↦ K.ω (1, h) φ := by fun_prop
  rw [funext h_value]
  exact (L 1).continuous.comp h_orbit

/-- The theta lift of an automorphic function `y` of rapid decay for `S` has moderate growth on the
group of `T`: its norm is at most a constant times a power of the height. -/
lemma isModerate_lift (hy : y ∈ S.rapidFunctions) : T.IsModerate (lift K φ y) := by
  -- The integrand is bounded by a constant times a power of the height of `h`, and the quotient
  -- `[S]` has finite volume.
  obtain ⟨C, A, h_bound⟩ : ∃ (C : ℝ) (A : ℕ), ∀ (ψ : X) (g : G E s) (h : G E t),
      ‖K.θ (K.ω (g, h) ψ) * y g‖ ≤ T.height h ^ A * |C| * ‖ψ‖ :=
    K.exists_norm_theta_mul_le hy
  refine ⟨S.quotMeasure.real Set.univ * |C| * ‖φ‖, A, fun h ↦ ?_⟩
  calc ‖lift K φ y h‖
      = ‖∫ g : G E s, K.θ (K.ω (g, h) φ) * y g ∂S.quotMeasure‖ := rfl
    _ ≤ T.height h ^ A * |C| * ‖φ‖ * S.quotMeasure.real Set.univ :=
        norm_integral_le_of_norm_le_const (.of_forall fun g ↦ h_bound φ g h)
    _ = S.quotMeasure.real Set.univ * |C| * ‖φ‖ * T.height h ^ A := by ring

/-- For y, y' automorphic of rapid decay on S, T, the Petersson product of y' with the lift of y
is linear in the datum. -/
lemma isLinearMap_petersson_lift (hy : y ∈ S.rapidFunctions) (hy' : y' ∈ T.rapidFunctions) :
    IsLinearMap ℂ fun φ : X ↦ T.petersson y' (lift K φ y) := by
  obtain ⟨L, hL⟩ : ∃ L : G E t → X →L[ℂ] ℂ, ∀ (φ : X) (h : G E t), lift K φ y h = L h φ :=
    K.exists_clm_lift hy
  obtain ⟨h_aut, h_decay⟩ := star_mem_rapidFunctions hy'
  have h_int (φ : X) : Integrable (fun h : G E t ↦ star (y' h) * L h φ) T.quotMeasure := by
    have h_rapid : T.IsRapid (lift K φ y * star y') := h_decay.mul (K.isModerate_lift hy)
    have h_cont : Continuous (lift K φ y * star y') := (K.continuous_lift hy).mul h_aut.continuous
    simpa only [← hL, mul_comm, Pi.mul_def, Pi.star_apply] using h_rapid.integrable h_cont
  refine ⟨fun φ φ' ↦ ?_, fun c φ ↦ ?_⟩
  · simpa only [petersson, hL, map_add, mul_add, starRingEnd_apply] using
      integral_add (h_int φ) (h_int φ')
  · simp only [petersson, hL, map_smul, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- Let y and F be of rapid decay for S and U, and w a `New.Space.ModerateWeight` from U to T, with
weight function `M = w.weightFn` and map `j = w.comparisonMap`. Then
`(v, g) ↦ M(v) F(v) θ(ω(g, j v) φ) y(g)` is integrable for the product of the quotient measures. -/
lemma integrable_prod_weightFn (hy : y ∈ S.rapidFunctions) {m : Type} [Fintype m] [DecidableEq m]
    {u : m → ℤˣ} {F : G E u → ℂ} {U : Space E m u} (w : U.ModerateWeight T)
    (hF : F ∈ U.rapidFunctions) (φ : X) :
    Integrable (fun p : G E u × G E s ↦ (⇑w.weightFn * F) p.1 *
      (K.θ (K.ω (p.2, w.comparisonMap p.1) φ) * y p.2)) (U.quotMeasure.prod S.quotMeasure) := by
  -- The integrand is continuous and bounded: the height of `w.comparisonMap v` is at most a
  -- multiple of that of `v`, and the rapid decay of `w.weightFn * F` absorbs its power.
  obtain ⟨C, A, h_bound⟩ := K.exists_norm_theta_mul_le hy
  obtain ⟨B, h_ht⟩ := w.height_le
  obtain ⟨⟨hF_cont, -⟩, hF_rapid⟩ : U.IsAutomorphic F ∧ U.IsRapid F := hF
  obtain ⟨⟨hy_cont, -⟩, -⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  obtain ⟨D, h_decay⟩ : ∃ D : ℝ, ∀ v : G E u, ‖(⇑w.weightFn * F) v‖ * U.height v ^ A ≤ D :=
    hF_rapid.mul w.isModerate A
  refine .of_bound (by fun_prop) (D * |B ^ A| * |C| * ‖φ‖) (.of_forall fun (v, g) ↦ ?_)
  have hv_pos : 0 < U.height v := U.height_pos v
  have hj_pos : 0 < T.height (w.comparisonMap v) := T.height_pos _
  calc _ ≤ ‖(⇑w.weightFn * F) v‖ * ((U.height v * B) ^ A * |C| * ‖φ‖) := by
        grw [norm_mul, h_bound, h_ht]
    _ = ‖(⇑w.weightFn * F) v‖ * U.height v ^ A * B ^ A * |C| * ‖φ‖ := by ring
    _ ≤ _ := by grw [le_abs_self (B ^ A), h_decay]

/-- For a kernel (ω, θ), y automorphic and rapid on S, and y' automorphic and rapid on T, ∫_{[T]}
y'·(lift of y by φ) equals ∫_{[S]} y·(transposed lift of y' by φ). -/
lemma integral_mul_lift_eq_integral_mul_lift_swap (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ T.rapidFunctions) :
    ∫ h : G E t, y' h * lift K φ y h ∂T.quotMeasure =
      ∫ g : G E s, y g * lift K.swap φ y' g ∂S.quotMeasure := by
  -- Fubini for `y' h * K.θ (K.ω (g, h) φ) * y g`, integrable by `integrable_prod_weightFn` for the
  -- weight `1` and the identity map.
  let w : T.ModerateWeight T := ⟨1, .id _, ⟨1, 0, by simp⟩, ⟨1, by simp⟩⟩
  have h_int : Integrable (fun p : G E t × G E s ↦ y' p.1 * (K.θ (K.ω (p.2, p.1) φ) * y p.2))
      (T.quotMeasure.prod S.quotMeasure) := by
    simpa [w] using K.integrable_prod_weightFn hy w hy' φ
  calc _ = ∫ h, ∫ g, y' h * (K.θ (K.ω (g, h) φ) * y g) ∂S.quotMeasure ∂T.quotMeasure := by
        simp [lift, ← integral_const_mul]
    _ = ∫ g, ∫ h, y' h * (K.θ (K.ω (g, h) φ) * y g) ∂T.quotMeasure ∂S.quotMeasure :=
        integral_integral_swap h_int
    _ = _ := by simp [mul_comm, mul_left_comm, lift, ← integral_const_mul]

/-- On automorphic functions of rapid decay, the adjoint of the lift for the Petersson products is
the descent, which sends `y'` to the conjugate of the transposed lift of the conjugate of `y'`. -/
lemma petersson_lift_eq_petersson_descent (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ T.rapidFunctions) :
    T.petersson y' (lift K φ y) = S.petersson (star (lift K.swap φ (star y'))) y := by
  simpa only [petersson, starRingEnd_apply, Pi.star_apply, star_star, mul_comm (y _)] using
    K.integral_mul_lift_eq_integral_mul_lift_swap hy (star_mem_rapidFunctions hy')

end ThetaKernel

end Lift

end New

end

end GrhPort6

-- Lib.Weil.DualPair.KernelDecay
section GrhPort7

/-!
# Rapid decay of theta kernels of unitary dual pairs under support conditions

This file proves that the theta kernel `New.pairTheta` of the dual pair U(S) × U(T), acting on
data on Hom(S, T) through `New.pairWeil`, decays rapidly under support conditions on the finite
datum `Ψ`. The kernel is `(g, h) ↦ θ (ω (g, h) φ)`, with `g` in the adelic group of `S` and `h` in
that of `T`. At a point of large height the proof uses short pairs of rational matrices
(`New.IsShortPair`) and the rational maps of rank one `dᵢ ⟨cⱼ, ·⟩` that they span.
`New.modDatum S T 𝔪 Ψ v` is the datum `v ⊗ Ψ ⊗ vac` on `Hom(S, T)`, where `Ψ` is a function on
matrices modulo an ideal `𝔪` prime to its conjugate (`New.Modulus`), and `New.pairTheta` is its
theta kernel on `U(S) × U(T)`.

## Main definitions and results

* `New.pairTheta_decay_of_onto`: rapid decay of the theta kernel on U(T) when Ψ is supported on
  surjective maps.
* `New.pairTheta_decay_of_injective`: rapid decay of the theta kernel on U(S) when Ψ is supported on
  injective maps.
* `New.pairTheta_modDatum_decay`: suppose some place divides `𝔪` and `Ψ` is supported on left
  invertible matrices. Then the kernel decays rapidly in the height of `g`, with polynomial growth
  in the height of `h`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.
* `New.Modulus.liftFn`: A function Ψ of vectors modulo 𝔪 read on finite adelic vectors x: Ψ of the
  reduction of the components of x at the places dividing 𝔪 if these are integral, else 0.
* `New.Space.coordMatrix` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the coordinates
  `g⁻¹ x⁻¹ c` at an adelic point `g` of a matrix `c` over `E`.
* `New.Space.adelicPoints` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the span over the
  adeles of the adelic vectors of the elements of a subspace `Z` of `V`.

## Relation to the literature

Theta kernels of unitary dual pairs, with functoriality, seesaw, growth and rapid decay, are known.
Here both spaces are hermitian and act on the maps between them. Decay is proved for data
supported on maps of full rank at split places, using small shifts along a short isotropic vector
instead of Siegel sets. Source: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984);
Harris, Kudla, Sweet, Theta dichotomy for unitary groups, J. Amer. Math. Soc. 9 (1996), section 1;
for decay, Kudla, Rallis, A regularized Siegel-Weil formula: the first term identity, Ann. Math. 140
(1994).
-/

noncomputable section

namespace New

section KernelDecay

open MeasureTheory Matrix Kronecker
  Fock WeilData Space Prod G IsDualFamily Heisenberg ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Short pairs -/

/-- The matrix of the map `z ↦ d z cᴴ S.J` on matrices written as vectors. Its columns are the
rational maps `dᵢ ⟨cⱼ, ·⟩`, where `dᵢ` and `cⱼ` are the columns of `d` and `c` and `⟨·, ·⟩` is the
form of `S`. -/
noncomputable abbrev Space.rankOneMaps (S : Space E n s) (d : Matrix n' p E) (c : Matrix n q E) :
    Matrix (n' × n) (p × q) E :=
  d ⊗ₖ (cᴴ * S.J)ᵀ

/-- The conditions of the decay estimate at a point `(g, h)`, with `g` in the group of
`S : Space E n s` and `h` in that of `T : Space E n' s'`, on rational matrices `d` for `T` and `c`
for `S`, for a functional `ℓ` and a function `Ψ` on finite adelic maps. Below `d'` and `c'` are the
coordinates `Space.coordMatrix` of `d` at `h` and of `c` at `g`. -/
structure IsShortPair (g : G E s) (h : G E s') (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ)
    (Ψ : (n' × n → 𝔸f E) → ℂ) (d : Matrix n' p E) (c : Matrix n q E) (x y t : ℝ) : Prop where
  /-- The columns of `d` are vectors of length at most `x` in the lattice at `h`. -/
  short_target : ∀ i : p, d.col i ∈ (T.move h).latticeBall x
  /-- The columns of `c` are vectors of length at most `y` in the lattice at `g`. -/
  short_source : ∀ j : q, c.col j ∈ (S.move g).latticeBall y
  /-- The product of the two length bounds is at most `t`. -/
  mul_le : x * y ≤ t
  /-- The columns of `d`, or those of `c`, span an isotropic subspace. -/
  isotropic : dᴴ * T.J * d = 0 ∨ cᴴ * S.J * c = 0
  /-- `ℓ` is invariant under the Heisenberg operators of the rational maps `z cᴴ S.J`. -/
  invariant : ∀ (z : Matrix n' q E) (f : 𝒮 (S.hom T)),
    ℓ (ϱ (S.hom T) (matrixToVec (T.ratMap S (z * cᴴ * S.J))) f) = ℓ f
  /-- Either the finite part of `d'ᴴ u c'` is not zero whenever `Ψ u ≠ 0`, or the mean of `ℓ ∘ ϱ u`
  over the adelic points `u` of the span of the maps `dᵢ ⟨cⱼ, ·⟩` is zero. -/
  ne_zero_or_mean_eq_zero :
    (∀ u : n' × n → 𝔸f E, Ψ u ≠ 0 →
      ((T.coordMatrix h d).map snd)ᴴ * (vecToMatrix u * (S.coordMatrix g c).map snd) ≠ 0) ∨
    ∀ f : 𝒮 (S.hom T),
      (S.hom T).subspaceMean (Submodule.span E (Set.range (S.rankOneMaps d c).col))
        (fun u : n' × n → 𝔸 E ↦ ℓ (ϱ (S.hom T) u f)) = 0

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [CommRing R] [Nontrivial R]
  [Fintype p] [WeilData E] [Fintype q]

section ShortPair

variable {S : Space E n s} {T : Space E n' s'} {g : G E s} {h : G E s'} {d : Matrix n' p E}
  {c : Matrix n q E}

omit [WeilData E] [Fintype q] in
/-- The coordinates at `g` of a column of `c` form the column of `Space.coordMatrix`. -/
lemma Space.move_vecAtPoint_col (j : q) :
    (S.move g).vecAtPoint (c.col j) = (S.coordMatrix g c).col j :=
  S.vecAtPoint_move g (c.col j)

omit [WeilData E] in
/-- The adelic points of the span of the columns of `c` are the vectors `g c' w`, where `c'` is the
matrix of coordinates of `c` at `g` (`Space.coordMatrix`) and `w` is an adelic vector. -/
lemma Space.mem_adelicPoints_span_col_iff (g : G E s) (u : n → 𝔸 E) :
    u ∈ S.adelicPoints (Submodule.span E (Set.range c.col)) ↔
      ∃ w : q → 𝔸 E, g.adeleMatrix *ᵥ S.coordMatrix g c *ᵥ w = u := by
  have h_sum (w : q → 𝔸 E) :
      ∑ j : q, w j • S.vecAtPoint (c.col j) = g.adeleMatrix *ᵥ S.coordMatrix g c *ᵥ w := by
    have h_cancel : g.adeleMatrix * S.coordMatrix g c = S.x⁻¹.val * c.map toAdele := by
      rw [coordMatrix, ← Matrix.mul_assoc, ← adeleMatrix_mul, mul_inv_cancel, adeleMatrix_one,
        Matrix.one_mul]
    have h_col (j : q) : S.vecAtPoint (c.col j) = (S.x⁻¹.val * c.map toAdele).col j := rfl
    ext1 i
    rw [mulVec_mulVec, h_cancel]
    simp [h_col, mulVec, dotProduct, mul_comm]
  simp only [mem_adelicPoints_span_range_iff, h_sum]

omit [WeilData E] [Fintype p] [Fintype q] in
/-- At the point `(g, h)` the maps `dᵢ ⟨cⱼ, ·⟩` have the coordinates `d'ᵢ c'ⱼᴴ ε`, where `d'` and
`c'` are the coordinates of `d` at `h` and of `c` at `g`, and `ε` is the standard form. -/
lemma coordMatrix_rankOneMaps :
    (S.hom T).coordMatrix (onHom (g, h)) (S.rankOneMaps d c) =
      shiftMatrix s (T.coordMatrix h d) (S.coordMatrix g c) := by
  have h_form : g⁻¹.adeleMatrixᴴ * stdForm E s = stdForm E s * g.adeleMatrix :=
    calc g⁻¹.adeleMatrixᴴ * stdForm E s
      _ = g⁻¹.adeleMatrixᴴ * stdForm E s * (g⁻¹.adeleMatrix * g.adeleMatrix) := by
        rw [← adeleMatrix_mul, inv_mul_cancel, adeleMatrix_one, Matrix.mul_one]
      _ = stdForm E s * g.adeleMatrix := by
        rw [← Matrix.mul_assoc, conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix]
  have h_source : (cᴴ * S.J).map toAdele * S.x.val * g.adeleMatrix =
      (S.coordMatrix g c)ᴴ * stdForm E s := by
    simp [coordMatrix, S.map_J, h_form, Matrix.mul_assoc]
  have h_point : (S.hom T).x⁻¹.val = T.x⁻¹.val ⊗ₖ S.x.valᵀ := rfl
  have h_map : (S.rankOneMaps d c).map toAdele = d.map toAdele ⊗ₖ ((cᴴ * S.J).map toAdele)ᵀ :=
    Matrix.ext fun _ _ ↦ map_mul toAdele _ _
  rw [coordMatrix, ← map_inv, adeleMatrix_onHom, h_point, h_map, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← transpose_mul, ← transpose_mul, Prod.fst_inv, inv_inv, h_source]
  rfl

omit [WeilData E] [Fintype p] [Fintype q] in
/-- If the columns `dᵢ` and `cⱼ` are vectors of lengths at most `x` and `y` in the lattices at `h`
and `g`, then the map `dᵢ ⟨cⱼ, ·⟩` has length at most `x y` and lies in the lattice of Hom(S, T) at
`(g, h)`. -/
lemma col_rankOneMaps_mem_latticeBall {i : p} {j : q} {x y : ℝ}
    (hd : d.col i ∈ (T.move h).latticeBall x) (hc : c.col j ∈ (S.move g).latticeBall y) :
    (S.rankOneMaps d c).col (i, j) ∈ ((S.hom T).move (onHom (g, h))).latticeBall (x * y) := by
  obtain ⟨hd_int, hd_le⟩ := hd
  obtain ⟨hc_int, hc_le⟩ := hc
  set u : n' → 𝔸 E := (T.move h).vecAtPoint (d.col i) with hu
  set w : n → 𝔸 E := (S.move g).vecAtPoint (c.col j) with hw
  have h_entry (k : n' × n) :
      ((S.hom T).move (onHom (g, h))).vecAtPoint ((S.rankOneMaps d c).col (i, j)) k =
        u k.1 * (star (w k.2) * stdForm E s k.2 k.2) := by
    simp only [hu, hw, move_vecAtPoint_col, coordMatrix_rankOneMaps]
    simp [stdForm]
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa [h_entry, stdForm] using mul_mem (hd_int k.1) (star_mem_Ô (hc_int k.2))
  -- At each infinite place the squared length of the map is the product of those of `u` and `w`,
  -- and that of `w` at one place is at most its total squared length.
  have h_place (τ : NumberField.InfinitePlace E) :
      ∑ k : n, ‖(w k).1 τ‖ ^ 2 ≤ ‖(S.move g).archCoords (c.col j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun τ' : NumberField.InfinitePlace E ↦ ∑ k : n, ‖(w k).1 τ'‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ τ)
  refine le_of_sq_le_sq ?_ (mul_nonneg ((norm_nonneg _).trans hd_le) ((norm_nonneg _).trans hc_le))
  calc ‖((S.hom T).move (onHom (g, h))).archCoords ((S.rankOneMaps d c).col (i, j))‖ ^ 2
    _ = ∑ τ : NumberField.InfinitePlace E, ∑ k' : n',
        ‖(u k').1 τ‖ ^ 2 * ∑ k : n, ‖(w k).1 τ‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, archCoords, h_entry, stdForm,
        abs_unit_intCast, mul_pow, Finset.mul_sum]
    _ ≤ ∑ τ : NumberField.InfinitePlace E, ∑ k' : n',
        ‖(u k').1 τ‖ ^ 2 * ‖(S.move g).archCoords (c.col j)‖ ^ 2 := by grw [h_place]
    _ = ‖(T.move h).archCoords (d.col i)‖ ^ 2 * ‖(S.move g).archCoords (c.col j)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq ((T.move h).archCoords _), Fintype.sum_prod_type,
        Finset.sum_mul]
      rfl
    _ ≤ (x * y) ^ 2 := by grw [hd_le, hc_le, mul_pow]

omit [WeilData E] in
/-- If the columns of `d`, or those of `c`, span an isotropic subspace, then the maps `dᵢ ⟨cⱼ, ·⟩`
span an isotropic subspace of Hom(S, T). -/
lemma isotropic_span_rankOneMaps (h_iso : dᴴ * T.J * d = 0 ∨ cᴴ * S.J * c = 0) :
    ∀ γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col),
    ∀ η ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col),
      star γ ⬝ᵥ (S.hom T).J *ᵥ η = 0 := by
  have h_source : (cᴴ * S.J)ᵀᴴ * S.J⁻¹ᵀ * (cᴴ * S.J)ᵀ = (cᴴ * S.J * c)ᴴᵀ := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, ← transpose_mul,
      ← Matrix.mul_assoc, conjTranspose_mul (cᴴ * S.J),
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 S.isUnit_J)]
  have h_gram : (S.rankOneMaps d c)ᴴ * (S.hom T).J * S.rankOneMaps d c = 0 := by
    rw [hom_J, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h_source]
    rcases h_iso with h_zero | h_zero <;> simp [h_zero]
  rw [← range_mulVecLin]
  rintro _ ⟨γ, rfl⟩ _ ⟨η, rfl⟩
  simp only [mulVecLin_apply, star_mulVec_dotProduct, mulVec_mulVec, ← Matrix.mul_assoc, h_gram,
    zero_mulVec, dotProduct_zero]

omit [WeilData E] in
/-- If `d` is invertible, the maps `dᵢ ⟨cⱼ, ·⟩` span the space of all maps `z cᴴ S.J`. -/
lemma mem_span_rankOneMaps_iff {d : Matrix n' n' E} (hd : IsUnit d) {c : Matrix n q E}
    (γ : n' × n → E) :
    γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col) ↔
      ∃ z : Matrix n' q E, matrixToVec (z * (cᴴ * S.J)) = γ := by
  obtain ⟨d, rfl⟩ := hd
  rw [← range_mulVecLin]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨d.val * vecToMatrix ξ, by simp [kronecker_mulVec_eq_matrixToVec]⟩
  · rintro ⟨z, rfl⟩
    use matrixToVec (d⁻¹.val * z)
    simp [kronecker_mulVec_eq_matrixToVec, ← Matrix.mul_assoc]

/-- For a short pair `d`, `c`, the functional `ℓ` is invariant under the Heisenberg operators of the
span of the maps `dᵢ ⟨cⱼ, ·⟩`. -/
lemma IsShortPair.invariant_span {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ} {Ψ : (n' × n → 𝔸f E) → ℂ} {x y t : ℝ}
    (h_pair : IsShortPair g h ℓ Ψ d c x y t) :
    ∀ γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col), ∀ f : 𝒮 (S.hom T),
      ℓ (ϱ (S.hom T) ((S.hom T).vecAtPoint γ) f) = ℓ f := by
  rw [← range_mulVecLin]
  rintro _ ⟨ξ, rfl⟩ f
  rw [mulVecLin_apply, kronecker_mulVec_eq_matrixToVec, vecAtPoint_hom, ← Matrix.mul_assoc]
  exact h_pair.invariant (d * vecToMatrix ξ) f

end ShortPair

/-- Let `E` be a CM field with Weil data, `a`, `b` automorphic characters, `Ψ` Schwartz–Bruhat above
a set `P` of finite places disjoint from its conjugate, `f₀` in the finite part of the data space of
Hom(S, T), and `l` a natural number. There is `C ≥ 0`, independent of `g`, `h`, `ℓ`, `d`, `c`, `x`,
`y`, `t`, with the following property. Whenever `IsShortPair g h ℓ Ψ d c x y t` holds (the
conditions of the decay estimate at `(g, h)` on rational matrices `d` for `T` and `c` for `S`, the
functional `ℓ`, `Ψ` and reals `x`, `y`, `t`), every Fock-space vector `v` with finite moment
`fockMoment l v` satisfies `‖ℓ (ω (g, h) (v ⊗ Ψ⊗ f₀))‖ ≤ C ‖ℓ ∘ ω (g, h)‖ |t| ^ l ‖v‖_l`, where
`ω = pairWeil S T a b`, `Ψ⊗` is `schrodingerOp` and `v ⊗ ·` is `integrated`. -/
lemma exists_norm_schrodingerOp_le_of_isShortPair {S : Space E n s} {T : Space E n' s'}
    (a b : AutChar E) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    (Ψ : (n' × n → 𝔸f E) → ℂ) [IsSchwartzBruhat P Ψ] {f₀ : 𝒮 (S.hom T)}
    (hf₀ : f₀ ∈ finitePart (S.hom T)) (l : ℕ) (p q : Type) [Fintype p] [Fintype q] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (h : G E s') (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ) (d : Matrix n' p E) (c : Matrix n q E)
        (x y t : ℝ),
      IsShortPair g h ℓ Ψ d c x y t →
      ∀ v : fockSpace (realSigns E (homSigns s s')), fockMoment l v ≠ ⊤ →
      ‖ℓ (pairWeil S T a b (g, h) (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ f₀)))‖ ≤
        C * ‖ℓ ∘L pairWeil S T a b (g, h)‖ * |t| ^ l * (fockMoment l v).toReal := by
  classical
  -- The maps `dᵢ ⟨cⱼ, ·⟩` are short vectors of Hom(S, T) with isotropic span `Z`, and the mean over
  -- `Z` vanishes at `ω (g, h) (v ⊗ Ψ ⊗ f₀)`, by the support condition or by assumption.
  obtain ⟨C, hC, h_short⟩ :=
    exists_norm_sub_subspaceMean_le (schrodingerOp_mem_finitePart P Ψ hf₀) l (p × q)
  refine ⟨C, hC, fun g h ℓ d c x y t h_pair v hv ↦ ?_⟩
  let k : G E (homSigns s s') := onHom (g, h)
  let Z : Submodule E (n' × n → E) := Submodule.span E (Set.range (S.rankOneMaps d c).col)
  let Λ : 𝒮 (S.hom T) →L[ℂ] ℂ := pairChar a b (g, h) • ℓ
  set F : 𝒮 (S.hom T) := integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ f₀) with hF
  have hΛ : ℓ ∘L pairWeil S T a b (g, h) = Λ ∘L (S.hom T).ω k := by
    ext f
    simp [Λ, k, pairWeil_apply]
  have h_ball (i : p × q) : (S.rankOneMaps d c).col i ∈ ((S.hom T).move k).latticeBall |t| :=
    (col_rankOneMaps_mem_latticeBall (h_pair.short_target i.1) (h_pair.short_source i.2)).imp_right
      fun h_le ↦ h_le.trans (h_pair.mul_le.trans (le_abs_self t))
  have h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ (S.hom T).J *ᵥ η = 0 :=
    isotropic_span_rankOneMaps h_pair.isotropic
  have h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 (S.hom T), Λ (ϱ (S.hom T) ((S.hom T).vecAtPoint γ) f) = Λ f :=
    fun γ hγ f ↦ by rw [_root_.smul_apply, _root_.smul_apply, h_pair.invariant_span γ hγ f]
  obtain ⟨Λ₀, h_mean⟩ : ∃ Λ₀ : 𝒮 (S.hom T) →L[ℂ] ℂ, ∀ f : 𝒮 (S.hom T),
      Λ₀ f = (S.hom T).subspaceMean Z fun u : n' × n → 𝔸 E ↦ Λ (ϱ (S.hom T) u f) :=
    exists_eq_subspaceMean h_iso h_inv
  have h_zero : Λ₀ ((S.hom T).ω k F) = 0 := by
    rcases h_pair.ne_zero_or_mean_eq_zero with h_ne | h_mean_zero
    · rw [hF, integrated_schrodingerOp]
      refine map_schrodingerOp_eq_zero_of_invariant hP _ _ (ℓ := Λ₀ ∘L (S.hom T).ω k) (fun w f ↦ ?_)
        h_ne _
      rw [ContinuousLinearMap.comp_apply, omega_rho, ← coordMatrix_rankOneMaps]
      exact subspaceMean_rho h_iso h_inv h_mean
        ((mem_adelicPoints_span_col_iff k _).2 ⟨w, rfl⟩) _
    · have := (S.hom T).compactSpace_adelicPoints_quotient Z
      rw [h_mean]
      exact (quotMean_const_mul _ _).trans (mul_eq_zero_of_right _ (h_mean_zero _))
  have h_bound : ‖(Λ - Λ₀) ((S.hom T).ω k F)‖ ≤
      C * ‖Λ ∘L (S.hom T).ω k‖ * |t| ^ l * (fockMoment l v).toReal :=
    h_short k |t| _ Z Λ Λ₀ (abs_nonneg t) h_ball rfl h_iso h_inv h_mean v hv
  rwa [_root_.sub_apply, h_zero, sub_zero, ← ContinuousLinearMap.comp_apply, ← hΛ] at h_bound

/-- Decay estimate. Let `Ψ` be Schwartz–Bruhat above a set `P` of finite places disjoint from its
conjugate, and let `f₀` lie in the finite part of 𝒮(Hom(S,T)), the span of the finite Heisenberg
translates of the vacuum. Then there is C, independent of `v`, `g`, `h`, `ℓ`, `ρ`, `H`, with the
following property: if ρ ≥ 1, H > 0, the moment
‖v‖_{N+A} = `fockMoment (N + A) v` = ∫(1+‖y‖)^{N+A}|v(y)| dy is finite, L = ℓ ∘ ω(g, h)
(ω = `pairWeil S T a b`) satisfies ‖L f‖ ≤ Y ‖f‖ (ρH)^A for all f, and for H > 2 there are rational
matrices d (n' × p), c (n × q) and reals x, y with `IsShortPair g h ℓ Ψ d c x y (Z ρ (2 / H))`, then
‖L(v ⊗ Ψ ⊗ f₀)‖ H^N ≤ C ‖v‖_{N+A} ρ^{N+2A}, where v ⊗ Ψ ⊗ f₀ = ∫ v(y) ϱ(y)(Ψ⊗ f₀) dy. -/
lemma exists_norm_pairWeil_schrodingerOp_mul_pow_le {S : Space E n s} {T : Space E n' s'}
    (a b : AutChar E) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [IsSchwartzBruhat P Ψ] {f₀ : 𝒮 (S.hom T)} (hf₀ : f₀ ∈ finitePart (S.hom T)) (N A : ℕ)
    (Y Z : ℝ) :
    ∃ C : ℝ, ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (h : G E s')
        (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ) (ρ H : ℝ),
      fockMoment (N + A) v ≠ ⊤ → 1 ≤ ρ → 0 < H →
      (∀ f : 𝒮 (S.hom T), ‖ℓ (pairWeil S T a b (g, h) f)‖ ≤ Y * ‖f‖ * (ρ * H) ^ A) →
      (2 < H → ∃ (d : Matrix n' p E) (c : Matrix n q E) (x y : ℝ),
        IsShortPair g h ℓ Ψ d c x y (Z * ρ * (2 / H))) →
      ‖ℓ (pairWeil S T a b (g, h) (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ f₀)))‖ *
        H ^ N ≤ C * (fockMoment (N + A) v).toReal * ρ ^ (N + 2 * A) := by
  -- For `H > 2` the short pair gains the factor `|Z ρ (2 / H)| ^ (N + A)` over the norm of `L`. For
  -- `H ≤ 2` the norm of `L` suffices.
  obtain ⟨C, hC, h_pair⟩ := exists_norm_schrodingerOp_le_of_isShortPair a b hP Ψ hf₀ (N + A) p q
  -- `J v = v ⊗ Ψ ⊗ f₀`.
  let J : fockSpace (realSigns E (homSigns s s')) →L[ℂ] 𝒮 (S.hom T) :=
    (integrated (S.hom T)).flip (schrodingerOp (S.hom T) P Ψ f₀)
  let C' : ℝ := C * |Z| ^ (N + A) + ‖J‖
  refine ⟨C' * |Y| * 2 ^ (N + A), fun v g h ℓ ρ H hv hρ hH h_growth h_short ↦ ?_⟩
  let L : 𝒮 (S.hom T) →L[ℂ] ℂ := ℓ ∘L pairWeil S T a b (g, h)
  let m : ℝ := (fockMoment (N + A) v).toReal
  have hm : 0 ≤ m := toReal_nonneg
  have hL : ‖L‖ ≤ |Y| * (ρ * H) ^ A :=
    L.opNorm_le_bound (by positivity) fun f ↦
      (h_growth f).trans (by grw [le_abs_self Y, mul_right_comm])
  have h_gain : ‖L (J v)‖ ≤ C' * ‖L‖ * (ρ * (2 / H)) ^ (N + A) * m := by
    rcases lt_or_ge 2 H with hH_large | hH_small
    · obtain ⟨d, c, x, y, h_dc⟩ := h_short hH_large
      calc ‖L (J v)‖
        _ ≤ C * ‖L‖ * |Z * ρ * (2 / H)| ^ (N + A) * m := h_pair g h ℓ d c x y _ h_dc v hv
        _ = C * |Z| ^ (N + A) * ‖L‖ * (ρ * (2 / H)) ^ (N + A) * m := by
          rw [mul_assoc Z, abs_mul, abs_of_nonneg (a := ρ * (2 / H)) (by positivity)]
          ring
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (norm_nonneg J)
    · have h_moment : ‖v‖ ≤ m := by
        rw [← toReal_enorm, ← fockMoment_zero]
        refine toReal_mono hv (lintegral_mono fun y ↦ ?_)
        gcongr <;> simp
      have h_one : 1 ≤ (ρ * (2 / H)) ^ (N + A) :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hρ ((one_le_div hH).2 hH_small))
      calc ‖L (J v)‖
        _ ≤ ‖J‖ * ‖L‖ * 1 * ‖v‖ := by
          grw [L.le_opNorm, J.le_opNorm, mul_one, mul_comm ‖J‖ ‖L‖, mul_assoc]
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  calc ‖L (J v)‖ * H ^ N
    _ ≤ C' * (|Y| * (ρ * H) ^ A) * (ρ * (2 / H)) ^ (N + A) * m * H ^ N := by grw [h_gain, hL]
    _ = C' * |Y| * 2 ^ (N + A) * m * ρ ^ (N + 2 * A) := by
      simp [mul_pow, div_pow, pow_add, two_mul, field]

/-- Data on surjective maps decay rapidly on the target group. Let `Ψ` be Schwartz–Bruhat above a
set `P` of finite places disjoint from its conjugate. Suppose that every map `y` with `Ψ y ≠ 0` has
a right inverse after the ring map `φ` to a nonzero ring (for evaluation at a place `w`: `y` is
surjective at `w`). Then the theta kernel of `v ⊗ Ψ ⊗ vac` at `(g, k)`, times the `N`-th power of
the height of `k`, is at most a constant times a moment of `v` (`fockMoment`) times a power of the
height of `g`. -/
lemma pairTheta_decay_of_onto (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (φ : 𝔸f E →+* R) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    (h_onto : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → HasLeftInv ((vecToMatrix y).map φ)ᵀ) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (k : G E s'),
      fockMoment M v ≠ ⊤ →
      ‖pairTheta S T a b (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T))))
          (g, k)‖ * T.height k ^ N ≤
        C * (fockMoment M v).toReal * S.height g ^ B := by
  -- `exists_norm_pairWeil_schrodingerOp_mul_pow_le` for `ℓ = θ`, `ρ = height g`, `H = height k`,
  -- with a short isotropic vector of `T` and a short basis of `S`.
  obtain ⟨Y, A, h_growth⟩ : ∃ (Y : ℝ) (A : ℕ), ∀ (g : G E s) (k : G E s') (f : 𝒮 (S.hom T)),
      ‖θ (S.hom T) (pairWeil S T a b (g, k) f)‖ ≤ Y * ‖f‖ * (S.height g * T.height k) ^ A :=
    (pairThetaKer S T a b).moderate_growth
  obtain ⟨Z, h_basis⟩ : ∃ Z : ℕ, ∀ g : G E s, ∃ c : GL n E, ∀ j : n,
      c.val.col j ∈ (S.move g).latticeBall (Z * S.height g) := S.exists_short_basis_matrix
  have h_pair (g : G E s) (k : G E s') (hk : 2 < T.height k) :
      ∃ (d : Matrix n' Unit E) (c : Matrix n n E) (x y : ℝ),
        IsShortPair g k (θ (S.hom T)) Ψ d c x y (Z * S.height g * (2 / T.height k)) := by
    obtain ⟨d, hd_ne, hd_iso, hd_short⟩ : ∃ d : Matrix n' Unit E, d ≠ 0 ∧ dᴴ * T.J * d = 0 ∧
        ∀ j : Unit, d.col j ∈ (T.move k).latticeBall (2 / T.height k) :=
      T.exists_short_isotropic hk
    obtain ⟨c, hc_short⟩ := h_basis g
    -- The coordinates of the basis form the invertible matrix `(S.x * g)⁻¹ c`.
    let X : GL n (𝔸 E) := g⁻¹.toUnitary.val * (S.x⁻¹ * c.map toAdele)
    have h_coord : S.coordMatrix g c.val = X.val := rfl
    have h_ne (y : n' × n → 𝔸f E) (hy : Ψ y ≠ 0) :
        ((T.coordMatrix k d).map snd)ᴴ * (vecToMatrix y * (S.coordMatrix g c.val).map snd) ≠ 0 := by
      simpa only [h_coord] using T.coordMatrix_mul_ne_zero hd_ne X (h_onto y hy)
    exact ⟨d, c, 2 / T.height k, Z * S.height g,
      { short_target := hd_short
        short_source := hc_short
        mul_le := (mul_comm _ _).le
        isotropic := .inl hd_iso
        invariant := by simp [← vecAtPoint_hom]
        ne_zero_or_mean_eq_zero := .inl h_ne }⟩
  obtain ⟨C, h_decay⟩ := exists_norm_pairWeil_schrodingerOp_mul_pow_le (p := Unit) (q := n) (S := S)
    (T := T)
    (Ψ := Ψ) a b hP vacElem_mem_finitePart N A Y Z
  exact ⟨N + 2 * A, N + A, C, fun v g k hv ↦ h_decay v g k (θ (S.hom T)) (S.height g) (T.height k)
    hv (one_le_height g) (height_pos k) (h_growth g k) (h_pair g k)⟩

/-- Data on injective maps decay rapidly on the source group. Let `Ψ` be Schwartz–Bruhat above a
set `P` of finite places disjoint from its conjugate. Suppose that every map `y` with `Ψ y ≠ 0` has
a left inverse after the ring map `φ` to a nonzero ring (for evaluation at a place `w`: `y` is
injective at `w`). Then the theta kernel of `v ⊗ Ψ ⊗ vac` at `(g, k)`, times the `N`-th power of
the height of `g`, is at most a constant times a moment of `v` (`fockMoment`) times a power of the
height of `k`. -/
lemma pairTheta_decay_of_injective (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (φ : 𝔸f E →+* R) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    (h_inj : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → HasLeftInv ((vecToMatrix y).map φ)) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (k : G E s'),
      fockMoment M v ≠ ⊤ →
      ‖pairTheta S T a b (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T))))
          (g, k)‖ * S.height g ^ N ≤
        C * (fockMoment M v).toReal * T.height k ^ B := by
  -- `exists_norm_pairWeil_schrodingerOp_mul_pow_le` for `ℓ = θ`, `ρ = height k`, `H = height g`,
  -- with a short basis of `T` and a short isotropic vector of `S`.
  obtain ⟨Y, A, h_growth⟩ : ∃ (Y : ℝ) (A : ℕ), ∀ (k : G E s') (g : G E s) (f : 𝒮 (S.hom T)),
      ‖θ (S.hom T) (pairWeil S T a b (g, k) f)‖ ≤ Y * ‖f‖ * (T.height k * S.height g) ^ A :=
    (pairThetaKer S T a b).swap.moderate_growth
  obtain ⟨Z, h_basis⟩ : ∃ Z : ℕ, ∀ k : G E s', ∃ d : GL n' E, ∀ j : n',
      d.val.col j ∈ (T.move k).latticeBall (Z * T.height k) := T.exists_short_basis_matrix
  have h_pair (g : G E s) (k : G E s') (hg : 2 < S.height g) :
      ∃ (d : Matrix n' n' E) (c : Matrix n Unit E) (x y : ℝ),
        IsShortPair g k (θ (S.hom T)) Ψ d c x y (Z * T.height k * (2 / S.height g)) := by
    obtain ⟨d, hd_short⟩ := h_basis k
    obtain ⟨c, hc_ne, hc_iso, hc_short⟩ : ∃ c : Matrix n Unit E, c ≠ 0 ∧ cᴴ * S.J * c = 0 ∧
        ∀ j : Unit, c.col j ∈ (S.move g).latticeBall (2 / S.height g) :=
      S.exists_short_isotropic hg
    -- The coordinates of the basis form the invertible matrix `(T.x * k)⁻¹ d`.
    let X : GL n' (𝔸 E) := k⁻¹.toUnitary.val * (T.x⁻¹ * d.map toAdele)
    have h_coord : T.coordMatrix k d.val = X.val := rfl
    have h_ne (y : n' × n → 𝔸f E) (hy : Ψ y ≠ 0) :
        ((T.coordMatrix k d.val).map snd)ᴴ * (vecToMatrix y * (S.coordMatrix g c).map snd) ≠ 0 := by
      simpa only [h_coord] using S.mul_coordMatrix_ne_zero hc_ne X (h_inj y hy)
    exact ⟨d, c, Z * T.height k, 2 / S.height g,
      { short_target := hd_short
        short_source := hc_short
        mul_le := le_rfl
        isotropic := .inr hc_iso
        invariant := by simp [← vecAtPoint_hom]
        ne_zero_or_mean_eq_zero := .inl h_ne }⟩
  obtain ⟨C, h_decay⟩ := exists_norm_pairWeil_schrodingerOp_mul_pow_le (p := n') (q := Unit)
    (S := S) (T := T)
    (Ψ := Ψ) a b hP vacElem_mem_finitePart N A Y Z
  exact ⟨N + 2 * A, N + A, C, fun v g k hv ↦ h_decay v g k (θ (S.hom T)) (T.height k) (S.height g)
    hv (one_le_height k) (height_pos g) (h_growth k g) (h_pair g k)⟩

end KernelDecay

section ModularDataDecay

open Rows NumberField Function Matrix Fock Space IsLocalRing

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E)

/-- For a place w dividing 𝔪, the reduction map from O_E/𝔪 to the residue field at w. -/
noncomputable def Rows.modulusResidue {w : FinPlace E} (h : w ∈ 𝔪.places) :
    𝔪.ResidueRing →+* ResField w :=
  Ideal.Quotient.lift 𝔪.ideal (algebraMap (𝓞 E) (ResField w)) fun _ hx ↦
    algebraMap_ResField_eq_zero.2 (h hx)

@[simp]
lemma Rows.modulusResidue_reduction {w : FinPlace E} (h : w ∈ 𝔪.places) (x : Ô E) :
    modulusResidue 𝔪 h (𝔪.reduction x) = reduceAt w x :=
  𝔪.apply_reduction_eq_of_algebraMap x fun a ↦ by simp [modulusResidue]

end

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

omit [DecidableEq n'] in
/-- Suppose Ψ(y) ≠ 0 forces the matrix of entries of y arranged by e to have a left inverse
modulo 𝔪. Then wherever the adelic lift of Ψ is nonzero, the matrix so arranged is primitive
over O_w at each w dividing 𝔪. -/
lemma Rows.isPrimitiveMatrix_of_liftFn_ne_zero {ι : Type*} {Ψ : (ι → 𝔪.ResidueRing) → ℂ}
    (e : Matrix n' n ι) (h_inv : ∀ y : ι → 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv (e.map y))
    ⦃w : FinPlace E⦄ ⦃x : ι → 𝔸f E⦄ (hw : w ∈ 𝔪.places) (h_ne : 𝔪.liftFn Ψ x ≠ 0) :
    IsPrimitiveMatrix (LocInt w).toSubring ((e.map x).map (evalAt w)) := by
  -- Reduce a left inverse `L` modulo `𝔪` to the residue field at `w` and lift it to the local ring:
  -- the lift times the matrix is invertible, since it is `1` in the residue field.
  obtain ⟨h_int, hΨ⟩ :
      ∃ h : ∀ i : ι, idem 𝔪.places * x i ∈ Ô E, Ψ (fun i ↦ 𝔪.reduction ⟨_, h i⟩) ≠ 0 := by
    simpa only [Modulus.liftFn_apply, dite_ne_right_iff] using h_ne
  obtain ⟨L, hL⟩ := h_inv _ hΨ
  let r : 𝔪.ResidueRing →+* ResidueField (LocInt w) := modulusResidue 𝔪 hw
  let L' : Matrix n n' (LocInt w) := L.map (surjInv residue_surjective ∘ r)
  let Y : Matrix n' n (LocInt w) := e.map fun i ↦ ⟨_, mem_Ô.1 (h_int i) w⟩
  have hL' : L'.map (residue _) = L.map r := Matrix.ext fun _ _ ↦ surjInv_eq ..
  have hY : Y.map (residue _) = (e.map fun i ↦ 𝔪.reduction ⟨_, h_int i⟩).map r :=
    Matrix.ext fun _ _ ↦ (modulusResidue_reduction 𝔪 hw ⟨_, h_int _⟩).symm
  have h_unit : IsUnit (L' * Y) := isUnit_of_mapMatrix (residue _) <| by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, hL', hY, ← Matrix.map_mul, hL]
    simp
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n (LocInt w), U * (L' * Y) = 1 := h_unit.exists_left_inv
  -- The idempotent `idem 𝔪.places` in the entries of `Y` is `1` at `w`.
  have hY_coe : Y.map (LocInt w).subtype = (e.map x).map (evalAt w) := by
    ext
    simp [Y, hw]
  refine ⟨fun _ _ ↦ idem_mul_mem_Ô.1 (h_int _) w hw, (U * L').map (LocInt w).subtype,
    by simp [IsIntMatrix], ?_⟩
  rw [← hY_coe, ← Matrix.map_mul, Matrix.mul_assoc, hU, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The height on the orthogonal sum of `S` and `T` is at most the product of the heights. -/
lemma Space.height_sum_le (g : G E s) (h : G E s') :
    (S.sum T).height (G.sum (g, h)) ≤ S.height g * T.height h := by
  simp [height, field, firstMinimum_pos, inf_le_firstMinimum_sum.trans']

variable [WeilData E]

/-- The datum is linear in `Ψ`: it is the combination of the data of the indicator functions of
single matrices. -/
lemma modDatum_eq_sum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    modDatum S T 𝔪 Ψ v = ∑ x : Matrix n' n 𝔪.ResidueRing,
      Ψ x • modDatum S T 𝔪 (Pi.single x 1) v := by
  have h_sum : Ψ ∘ vecToMatrix = ∑ x, Ψ x • Pi.single x 1 ∘ vecToMatrix := by
    simp [funext_iff, Pi.single_apply]
  simp [modDatum, h_sum]

/-- Let `E` be a CM field with Weil data, `a`, `b` automorphic characters in `AutChar E`, and `Ψ` a
function on `n' × n` matrices modulo `𝔪` supported on left invertible matrices, with some place
dividing `𝔪`. Let `K` be the theta kernel `pairTheta S T a b` of `modDatum S T 𝔪 Ψ v`, the datum
`v ⊗ Ψ ⊗ vac` that is the Fock vector `v` at the infinite places, `Ψ` at the places dividing `𝔪`,
and the vacuum at the other finite places. For each exponent `M` there are `B`, `N`, `C`,
independent of `v`, `g`, `h`, such that for every `v` with finite moment
`fockMoment N v` = ∫ (1 + ‖y‖)^N |v(y)| dy, we have
`‖K (g, h)‖ S.height g ^ M ≤ C (fockMoment N v) T.height h ^ B`. -/
lemma pairTheta_modDatum_decay (a b : AutChar E) {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}
    (h_ne : Nonempty 𝔪.places) (hΨ : Ψ.support ⊆ {y : Matrix n' n 𝔪.ResidueRing | HasLeftInv y})
    (M : ℕ) :
    ∃ (B N : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (h : G E s') (g : G E s),
      fockMoment N v ≠ ⊤ →
      ‖pairTheta S T a b (modDatum S T 𝔪 Ψ v) (g, h)‖ * S.height g ^ M ≤
        C * (fockMoment N v).toReal * T.height h ^ B := by
  -- At a place `w` of `𝔪`, the finite adelic maps in the support of the lift of `Ψ` are left
  -- invertible, so `pairTheta_decay_of_injective` applies.
  obtain ⟨w, hw⟩ := h_ne
  have h_inj (y : n' × n → 𝔸f E) (hy : 𝔪.liftFn (Ψ ∘ vecToMatrix) y ≠ 0) :
      HasLeftInv ((vecToMatrix y).map (evalAt w)) := by
    obtain ⟨-, L, -, hL⟩ :=
      isPrimitiveMatrix_of_liftFn_ne_zero (of Prod.mk) (fun _ hx ↦ hΨ hx) hw hy
    exact ⟨L, hL⟩
  obtain ⟨B, N, C, h_decay⟩ := pairTheta_decay_of_injective S T a b (evalAt w)
    𝔪.isConjDisjoint_places (𝔪.isSchwartzBruhat_liftFn (Ψ ∘ vecToMatrix)) h_inj M
  exact ⟨B, N, C, fun v h g hv ↦ h_decay v g h hv⟩

/-- Let `E` be a CM field with Weil data, `a`, `b` automorphic characters in `AutChar E`, and `Ψ` a
function on `n' × n` matrices modulo `𝔪` supported on right invertible matrices (the transpose has a
left inverse), with some place dividing `𝔪`. Let `K` be the theta kernel `pairTheta S T a b` of
`modDatum S T 𝔪 Ψ v`, the datum `v ⊗ Ψ ⊗ vac` that is the Fock vector `v` at the infinite places,
`Ψ` at the places dividing `𝔪`, and the vacuum at the other finite places. For each exponent `M`
there are `B`, `N`, `C`, independent of `v`, `g`, `h`, such that for every `v` with finite moment
`fockMoment N v` = ∫ (1 + ‖y‖)^N |v(y)| dy, we have
`‖K (g, h)‖ T.height h ^ M ≤ C (fockMoment N v) S.height g ^ B`. -/
lemma pairTheta_modDatum_decay_of_rightInv (a b : AutChar E) {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}
    (h_ne : Nonempty 𝔪.places) (hΨ : Ψ.support ⊆ {y : Matrix n' n 𝔪.ResidueRing | HasLeftInv yᵀ})
    (M : ℕ) :
    ∃ (B N : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (h : G E s'),
      fockMoment N v ≠ ⊤ →
      ‖pairTheta S T a b (modDatum S T 𝔪 Ψ v) (g, h)‖ * T.height h ^ M ≤
        C * (fockMoment N v).toReal * S.height g ^ B := by
  -- At a place `w` of `𝔪`, the finite adelic maps in the support of the lift of `Ψ` are right
  -- invertible, so `pairTheta_decay_of_onto` applies.
  obtain ⟨w, hw⟩ := h_ne
  have h_onto (y : n' × n → 𝔸f E) (hy : 𝔪.liftFn (Ψ ∘ vecToMatrix) y ≠ 0) :
      HasLeftInv ((vecToMatrix y).map (evalAt w))ᵀ := by
    obtain ⟨-, L, -, hL⟩ := isPrimitiveMatrix_of_liftFn_ne_zero
      (of fun (j : n) (i : n') ↦ (i, j)) (fun _ hx ↦ hΨ hx) hw hy
    exact ⟨L, hL⟩
  exact pairTheta_decay_of_onto S T a b (evalAt w) 𝔪.isConjDisjoint_places
    (𝔪.isSchwartzBruhat_liftFn (Ψ ∘ vecToMatrix)) h_onto M

end ModularDataDecay

end New

end

end GrhPort7

-- Lib.Weil.DualPair.KernelLaws
section GrhPort8

/-!
# Theta kernels of unitary pairs modulo an ideal: formal laws and seesaw identities

This file proves the formal laws of the theta kernel θ^{S,T}_{a,b}[Ψ,P](g,h) =
`New.modKernel` S T a b 𝔪 Ψ P g h. Here S and T are spaces of ranks n and n′, and a and b are
characters of [U(1)]. Ψ is a function on n′ × n matrices over O_E/𝔪, and P is a polynomial whose
variables are indexed by an infinite place and a matrix position (row, column). The kernel is
`New.pairTheta` of the datum `New.modDatum`; the laws cover bilinearity, twisting, integral
translations, seesaw identities, negation, passing to a smaller ideal and relabelling.

## Main definitions and results

* `New.exists_conj_modKernel_eq_mul_modKernel_neg`, `New.exists_stdKernel_neg_left`: the complex
  conjugate of a kernel is a kernel for the negated first space, up to a factor of modulus one.
* `New.modKernel_mul_stdLevel_left`, `New.modKernel_mul_stdLevel_right`: right translation by the
  lattice stabiliser `New.stdLevel` acts on Ψ through its reduction `New.Modulus.reductionGL`, up to
  a scalar; `New.modDatum_factor`, `New.modKernel_factor`: passing to a smaller ideal.
* `New.modKernel_block_right`, `New.modKernel_sum_right`, `New.modKernel_sum_left`,
  `New.Rows.modKernelStdSpace_block`: seesaw identities, the kernel of a direct sum at block
  diagonal elements is a product; `New.stdKernel_sum_right`, `New.stdKernel_sum_left`: the same with
  standard characters; `New.stdKernel` S T 𝔪 is `New.modKernel` S T (stdChar s) (stdChar s') 𝔪, with
  s, s′ the signs of S, T.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible by
  both w and w̄; `𝔪.ResidueRing` is O_E/𝔪 and `𝔪.places` the set of primes dividing 𝔪.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.negSource` (`Lib.Weil.DualPair.FiniteAction`): the change of coordinates x ↦ (1, u⁻¹) x from
  Hom(S⁻,T) to Hom(S,T); `negSource.map` pulls data on Hom(S,T) back to data on Hom(S⁻,T).

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

section KernelLaws

namespace New

open NumberField Matrix MvPolynomial ComplexConjugate WeilData Space Fock Weil CoordChange Modulus
  Fintype Function Pi Ideal.Quotient

variable {E : Type} [Field E] [CMType E]
  {n n' n₁ n₂ : Type _} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

/-- Reduction modulo 𝔪, as a homomorphism from the stabiliser of Ô^n in the finite adelic
unitary group to GL_n(O_E/𝔪). -/
def Modulus.reductionGL {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E) :
    stdLevel E n →* GL n 𝔪.ResidueRing := stdLevel.map n 𝔪.reduction

omit [WeilData E] in
@[simp]
lemma Modulus.factor_reductionGL {𝔪 𝔫 : Modulus E} {h : 𝔫.ideal ≤ 𝔪.ideal} {k : stdLevel E n} :
    (reductionGL 𝔫 k).val.map (factor h) = (reductionGL 𝔪 k).val :=
  Matrix.ext fun i j ↦ by simp [reductionGL]

/-- The theta kernel θ^{S,I}_{a,b}[Ψ, P](g, (1, h)), where I is the standard space I_{n′} of rank n′
and h lies in its finite adelic unitary group. -/
abbrev modKernelStdSpace (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : Gf E n') : ℂ :=
  modKernel S (stdSpace E n') a b 𝔪 Ψ P g (1, h)

/-- The datum on Hom(S, T) with the function Ψ on matrices modulo 𝔪 at the places dividing 𝔪 and the
vacuum at the other finite places, as an element of the finite part of the space of data. -/
def vacuumDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) : (S.hom T).finitePart :=
  ⟨(S.hom T).schrodingerOp 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix)) (vacElem (S.hom T)),
    schrodingerOp_mem_finitePart ..⟩

/-- For maps e, f of row and column indices, the ℂ-algebra map of polynomial rings sending the
variable X_(i,r,c) to X_(i,e(r),f(c)). -/
abbrev renameRowsCols {ι a b c d : Type*} (e : a → c) (f : b → d) :
    MvPolynomial (ι × a × b) ℂ →ₐ[ℂ] MvPolynomial (ι × c × d) ℂ :=
  rename (R := ℂ) (Prod.map (id (α := ι)) (Prod.map e f))

/-! ### Bilinearity, twisting, integral translations and seesaw identities -/

/-- The value θ^{S,T}_{a,b}[Ψ, P](g, h) of the theta kernel as a complex bilinear form in the
function Ψ modulo 𝔪 and the polynomial P. -/
def modKernelBilin (g : G E s) (h : G E s') :
    (Matrix n' n 𝔪.ResidueRing → ℂ) →ₗ[ℂ] MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun Ψ P ↦ modKernel S T a b 𝔪 Ψ P g h)
    (fun Ψ Ψ' P ↦ by simp [modKernel, pairTheta, modDatum, Pi.add_comp])
    (fun c Ψ P ↦ by simp [modKernel, pairTheta, modDatum, Pi.smul_comp])
    (fun Ψ P P' ↦ by simp [modKernel, pairTheta, modDatum])
    (fun c Ψ P ↦ by simp [modKernel, pairTheta, modDatum])

@[simp]
lemma modKernelBilin_apply (g : G E s) (h : G E s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    modKernelBilin S T a b 𝔪 g h Ψ P = modKernel S T a b 𝔪 Ψ P g h :=
  rfl

/-- Multiplying the characters `a`, `b` of the Weil representation of a pair by characters `μ`, `μ'`
of `[U(1)]` multiplies the operator `ω_{a,b}(g, h)` by `μ (det h) / μ' (det g)`. -/
lemma pairWeil_twist (μ μ' : AutChar E) (g : G E s) (h : G E s') :
    pairWeil S T (a * μ) (b * μ') (g, h) =
      ((μ.val h.det : ℂ) / (μ'.val g.det : ℂ)) • pairWeil S T a b (g, h) := by
  have h_char : pairChar (a * μ) (b * μ') (g, h) =
      μ.val h.det / μ'.val g.det * pairChar a b (g, h) := by
    simp [field]
  ext f
  simp [pairWeil_apply, h_char, mul_smul]

/-- For hermitian spaces `S` and `T`, characters `a`, `b`, `μ`, `μ'` in `AutChar E`, a test
function `f` in `𝒮 (S.hom T)`, and unitary group elements `g : G E s` and `h : G E s'`:
replacing the characters `a`, `b` of the theta kernel `pairTheta S T a b f` by `a * μ` and `b * μ'`
multiplies its value at `(g, h)` by `μ (det h) / μ' (det g)`. -/
lemma pairTheta_twist (μ μ' : AutChar E) (f : 𝒮 (S.hom T)) (g : G E s) (h : G E s') :
    pairTheta S T (a * μ) (b * μ') f (g, h) =
      μ.val h.det / μ'.val g.det * pairTheta S T a b f (g, h) := by
  simp [pairTheta, pairWeil_twist]

/-- Twisting the characters: for characters μ, μ′ of [U(1)], θ_{aμ,bμ′}[Ψ,P](g,h) = μ(det h)
μ′(det g)⁻¹ θ_{a,b}[Ψ,P](g,h), for all Ψ modulo 𝔪, polynomials P, and g, h. -/
lemma modKernel_twist (μ μ' : AutChar E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : G E s') :
    modKernel S T (a * μ) (b * μ') 𝔪 Ψ P g h =
      μ.val h.det / μ'.val g.det * modKernel S T a b 𝔪 Ψ P g h :=
  pairTheta_twist S T a b μ μ' _ g h

/-- For integral finite k in U(S) and k′ in U(T), ω_{a,b}(k, k′) sends the datum `New.modDatum` of
Ψ mod 𝔪 and a real Fock vector v to a(det k′) b(det k)⁻¹ times the datum of x ↦ Ψ(k′⁻¹xk) and v,
with k, k′ reduced modulo 𝔪 and `New.detFin` the finite determinant. -/
lemma pairWeil_modDatum_stdLevel (k : stdLevel E n) (k' : stdLevel E n')
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    pairWeil S T a b ((1, k.val), 1, k'.val) (modDatum S T 𝔪 Ψ v) =
      (a.val (detFin s' k'.val) * (b.val (detFin s k.val))⁻¹).val •
        modDatum S T 𝔪 (fun x : Matrix n' n 𝔪.ResidueRing ↦
          Ψ ((𝔪.reductionGL k')⁻¹.val * x * (𝔪.reductionGL k).val)) v := by
  classical
  -- The pair is integral, so it acts on the vacuum by the stated character value.
  have h_vac : pairWeil S T a b ((1, k.val), 1, k'.val) (S.hom T).vacElem =
      (a.val (detFin s' k'.val) * (b.val (detFin s k.val))⁻¹).val • (S.hom T).vacElem :=
    pairWeil_eq_smul_of_projOn_eq ⊤ (by simp) (by simp) (by simp)
  -- Reduction modulo `𝔪` commutes with `x ↦ k'⁻¹ x k`.
  have h_lift : (fun x : n' × n → 𝔸f E ↦ 𝔪.liftFn (Ψ ∘ vecToMatrix)
        (matrixToVec ((k'.val⁻¹ : Gf E n').val.val * vecToMatrix x * k.val.val.val))) =
      𝔪.liftFn ((fun X : Matrix n' n 𝔪.ResidueRing ↦
        Ψ ((𝔪.reductionGL k')⁻¹.val * X * (𝔪.reductionGL k).val)) ∘ vecToMatrix) := by
    funext x
    -- `using!`: identifying the matrices with `stdLevel.map (RingHom.id _)` unfolds `stdLevel.map`.
    simpa [↓ liftFn_apply] using!
      liftIntegralFn_mul (M := idem 𝔪.places • vecToMatrix x) _ _ (stdLevel.map _ (.id _) k)
        (stdLevel.map _ (.id _) k'⁻¹)
  -- The pair is trivial at infinity, so it acts only on the finite datum: it replaces the lift of
  -- `Ψ` by its translate under `x ↦ k'⁻¹ x k` and scales the vacuum.
  rw [modDatum, pairWeil_integrated_fin,
    pairWeil_schrodingerOp_of_mem 𝔪.isConjDisjoint_places k.2 k'.2, h_vac, map_smul, map_smul,
    h_lift, modDatum]

/-- Let `modKernel S T a b 𝔪 Ψ P` be the theta kernel (g, h) ↦ θ(ω_{a,b}(g, h) f) on the adelic
unitary groups of `S` and `T`, where the datum f is built from a function `Ψ` on n′ × n matrices
modulo `𝔪` and the Fock vector of the polynomial `P`. For `k` in the stabiliser of Ô^n in the finite
unitary group, the kernel at (g·(1, k), h) equals the kernel at (g, h) with `Ψ` replaced by
x ↦ b(det k)⁻¹ Ψ(x k̄). Here k̄ is the reduction of `k` modulo `𝔪`. -/
lemma modKernel_mul_stdLevel_left (k : stdLevel E n) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a b 𝔪 Ψ P (g * (1, k.val)) h =
      modKernel S T a b 𝔪 ((b.val (detFin s k.val) : ℂ)⁻¹ •
        fun x : Matrix n' n 𝔪.ResidueRing ↦ Ψ (x * (𝔪.reductionGL k).val)) P g h := by
  -- The pair `((1, k), 1)` acts on the datum of `Ψ` as stated.
  have h_act (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
      pairWeil S T a b ((1, k.val), 1) (modDatum S T 𝔪 Ψ v) = modDatum S T 𝔪
        ((b.val (detFin s k.val) : ℂ)⁻¹ • fun x ↦ Ψ (x * (𝔪.reductionGL k).val)) v := by
    simpa [Prod.mk_one_one, modDatum, Pi.smul_comp] using pairWeil_modDatum_stdLevel S T a b 𝔪 k 1 Ψ
      v
  rw [modKernel, modKernel, ← h_act, ← pairTheta_mul]
  simp

/-- Let `modKernel S T a b 𝔪 Ψ P` be the theta kernel (g, h) ↦ θ(ω_{a,b}(g, h) f) on the adelic
unitary groups of `S` and `T`, where the datum f is built from a function `Ψ` on n′ × n matrices
modulo `𝔪` and the Fock vector of the polynomial `P`. For `k` in the stabiliser of Ô^{n′} in the
finite unitary group, the kernel at (g, (x, h k)) equals the kernel at (g, (x, h)) with `Ψ` replaced
by y ↦ a(det k) Ψ(k̄⁻¹ y). Here k̄ is the reduction of `k` modulo `𝔪`. -/
lemma modKernel_mul_stdLevel_right (k : stdLevel E n') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (x : GInf E s') (h : Gf E n') :
    modKernel S T a b 𝔪 Ψ P g (x, h * k.val) =
      modKernel S T a b 𝔪 ((a.val (detFin s' k.val) : ℂ) •
        fun y : Matrix n' n 𝔪.ResidueRing ↦ Ψ ((𝔪.reductionGL k)⁻¹.val * y)) P g (x, h) := by
  -- The pair `(1, (1, k))` acts on the datum of `Ψ` as stated.
  have h_act (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
      pairWeil S T a b (1, 1, k.val) (modDatum S T 𝔪 Ψ v) = modDatum S T 𝔪
        ((a.val (detFin s' k.val) : ℂ) • fun y ↦ Ψ ((𝔪.reductionGL k)⁻¹.val * y)) v := by
    simpa [Prod.mk_one_one, modDatum, Pi.smul_comp] using pairWeil_modDatum_stdLevel S T a b 𝔪 1 k Ψ
      v
  rw [modKernel, modKernel, ← h_act, ← pairTheta_mul]
  simp

omit [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂] [WeilData E] in
/-- Along a splitting `e` of the coordinates, the lift `liftFn` to finite adelic vectors (Φ of the
reduction mod 𝔪 of the components at the places dividing 𝔪 if these are integral, 0 otherwise) of a
product of functions modulo `𝔪` of the two blocks is the product of their lifts. -/
lemma Modulus.liftFn_mul_blocks (e : n₁ ⊕ n₂ ≃ n) (Φ₁ : (n₁ → 𝔪.ResidueRing) → ℂ)
    (Φ₂ : (n₂ → 𝔪.ResidueRing) → ℂ) :
    𝔪.liftFn (fun y : n → 𝔪.ResidueRing ↦ Φ₁ (y ∘ e ∘ Sum.inl) * Φ₂ (y ∘ e ∘ Sum.inr)) =
      fun x : n → 𝔸f E ↦ 𝔪.liftFn Φ₁ (x ∘ e ∘ Sum.inl) * 𝔪.liftFn Φ₂ (x ∘ e ∘ Sum.inr) := by
  funext x
  -- `x` is integral at `𝔪.places` exactly when both blocks are
  have h_int : (∀ i : n, idem 𝔪.places * x i ∈ Ô E) ↔
      (∀ i : n₁, idem 𝔪.places * x (e (.inl i)) ∈ Ô E) ∧
        ∀ i : n₂, idem 𝔪.places * x (e (.inr i)) ∈ Ô E := by rw [← e.forall_congr_right, Sum.forall]
  simp only [liftFn_apply, comp_def]
  split_ifs <;> simp_all

/-- Let `e` split the coordinates of `S` into those of `V₁` and `V₂`, compatibly with the signs.
Take on each `Vᵢ` the datum given by the Fock vector of a polynomial `Pᵢ`, a function `Φᵢ` modulo
`𝔪` at the primes dividing `𝔪`, and the vacuum elsewhere. The product `boxProd` of these data is
the datum on `S` given by `P₁ P₂` and `Φ₁ Φ₂`, read on the two blocks of coordinates. -/
lemma boxProd_integrated_schrodingerOp_liftFn {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)
    (V₁ : Space E n₁ s₁) (V₂ : Space E n₂ s₂) (Φ₁ : (n₁ → 𝔪.ResidueRing) → ℂ)
    (Φ₂ : (n₂ → 𝔪.ResidueRing) → ℂ) (P₁ : MvPolynomial (InfinitePlace E × n₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n₂) ℂ) :
    boxProd hs
      (V₁.integrated (polyVector (realSigns E s₁) P₁)
        (V₁.schrodingerOp 𝔪.places (𝔪.liftFn Φ₁) V₁.vacElem))
      (V₂.integrated (polyVector (realSigns E s₂) P₂)
        (V₂.schrodingerOp 𝔪.places (𝔪.liftFn Φ₂) V₂.vacElem)) =
      S.integrated
        (polyVector (realSigns E s)
          (rename (Prod.map id (e ∘ Sum.inl)) P₁ * rename (Prod.map id (e ∘ Sum.inr)) P₂))
        (S.schrodingerOp 𝔪.places
          (𝔪.liftFn fun y : n → 𝔪.ResidueRing ↦ Φ₁ (y ∘ e ∘ Sum.inl) * Φ₂ (y ∘ e ∘ Sum.inr))
          S.vacElem) := by
  rw [boxProd_integrated, realBoxProd_polyVector,
    boxProd_schrodingerOp hs 𝔪.isConjDisjoint_places (𝔪.liftFn_mul_blocks e Φ₁ Φ₂)]
  rfl

/-- Seesaw identity in the second space, along a sign-compatible splitting `e` of the coordinates
of `T` into those of `V₁` and `V₂`. Let the point of `T` be block diagonal with blocks the points
of `V₁` and `V₂`, and let `h` be block diagonal with blocks `h₁` and `h₂`. With Ψ₁, P₁ and Ψ₂, P₂
read on the two blocks of rows, θ^{S,T}_{a,bb′}[Ψ₁Ψ₂, P₁P₂](g, h) is
θ^{S,V₁}_{a,b}[Ψ₁,P₁](g,h₁) · θ^{S,V₂}_{a,b′}[Ψ₂,P₂](g,h₂). -/
lemma modKernel_block_right {e : n₁ ⊕ n₂ ≃ n'} (hs : s' ∘ e = s₁ ⊕ᵥ s₂) {V₁ : Space E n₁ s₁}
    {V₂ : Space E n₂ s₂} (h_point : T.x.val.submatrix e e = fromBlocks V₁.x 0 0 V₂.x)
    {h : G E s'} {h₁ : G E s₁} {h₂ : G E s₂}
    (h_group : h.adeleMatrix.submatrix e e = fromBlocks h₁.adeleMatrix 0 0 h₂.adeleMatrix)
    (b' : AutChar E) (Ψ₁ : Matrix n₁ n 𝔪.ResidueRing → ℂ) (Ψ₂ : Matrix n₂ n 𝔪.ResidueRing → ℂ)
    (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) (g : G E s) :
    modKernel S T a (b * b') 𝔪
        (fun x : Matrix n' n 𝔪.ResidueRing ↦
          Ψ₁ (x.submatrix (e ∘ Sum.inl) id) * Ψ₂ (x.submatrix (e ∘ Sum.inr) id))
        (renameRowsCols (e ∘ Sum.inl) id P₁ * renameRowsCols (e ∘ Sum.inr) id P₂) g h =
      modKernel S V₁ a b 𝔪 Ψ₁ P₁ g h₁ * modKernel S V₂ a b' 𝔪 Ψ₂ P₂ g h₂ := by
  -- The product of the two data is the datum of the product function and the product polynomial.
  have h_datum : boxProd (homSigns_sum_target hs)
        (modDatum S V₁ 𝔪 Ψ₁ (polyVector (realSigns E (homSigns s s₁)) P₁))
        (modDatum S V₂ 𝔪 Ψ₂ (polyVector (realSigns E (homSigns s s₂)) P₂)) =
      modDatum S T 𝔪 (fun x : Matrix n' n 𝔪.ResidueRing ↦
          Ψ₁ (x.submatrix (e ∘ Sum.inl) id) * Ψ₂ (x.submatrix (e ∘ Sum.inr) id))
        (polyVector (realSigns E (homSigns s s'))
          (renameRowsCols (e ∘ Sum.inl) id P₁ * renameRowsCols (e ∘ Sum.inr) id P₂)) :=
    boxProd_integrated_schrodingerOp_liftFn (S.hom T) 𝔪 (homSigns_sum_target hs) (S.hom V₁)
      (S.hom V₂) (Ψ₁ ∘ vecToMatrix) (Ψ₂ ∘ vecToMatrix) P₁ P₂
  -- `θ` and `pairWeil` are multiplicative for `boxProd`.
  simp only [modKernel, pairTheta]
  rw [← h_datum, pairWeil_boxProd_target hs S a b b' h_group, theta_boxProd_target hs S h_point]

/-- Seesaw identity in the second space: the kernel of (S, T ⊕ V) for characters a, bb′, the product
ΨΨ′ on the two row blocks and PP′ (P, P′ read in the variables of the two row blocks), at (g, h ⊕
h′), is θ^{S,T}_{a,b}[Ψ,P](g,h) · θ^{S,V}_{a,b′}[Ψ′,P′](g,h′). -/
lemma modKernel_sum_right (b' : AutChar E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (Ψ' : Matrix n₁ n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (P' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ) (g : G E s) (h : G E s') (h' : G E s₁) :
    modKernel S (T.sum V) a (b * b') 𝔪
        (fun x : Matrix (n' ⊕ n₁) n 𝔪.ResidueRing ↦ Ψ x.toRows₁ * Ψ' x.toRows₂)
        (renameRowsCols Sum.inl id P * renameRowsCols Sum.inr id P') g (G.sum (h, h')) =
      modKernel S T a b 𝔪 Ψ P g h * modKernel S V a b' 𝔪 Ψ' P' g h' :=
  -- The point of `T.sum V` and `G.sum (h, h')` are block diagonal along the identity splitting.
  modKernel_block_right S (T.sum V) a b 𝔪 signs_comp_refl (by aesop) (by aesop) b' Ψ Ψ' P P' g

/-- For a modulus 𝔪, a function Ψ on `n' × n` matrices over O_E/𝔪 and a polynomial P in variables
indexed by (infinite place, row, column), the theta kernel θ^{S,T}_{a,b}[Ψ,P](g,h) = θ(ω_{a,b}(g,h)
f) (`modKernel`) is built from the datum f given by Ψ and the Fock vector of P. Seesaw identity in
the first space: the kernel of (S ⊕ V, T) for characters aa′, b, the product ΨΨ′ on the two column
blocks and PP′ (P, P′ read in the variables of the two column blocks), at (g ⊕ g′, h), is
θ^{S,T}_{a,b}[Ψ,P](g,h) · θ^{V,T}_{a′,b}[Ψ′,P′](g′,h). -/
lemma modKernel_sum_left (a' : AutChar E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (Ψ' : Matrix n' n₁ 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (P' : MvPolynomial (InfinitePlace E × n' × n₁) ℂ) (g : G E s) (g' : G E s₁) (h : G E s') :
    modKernel (S.sum V) T (a * a') b 𝔪
        (fun x : Matrix n' (n ⊕ n₁) 𝔪.ResidueRing ↦ Ψ x.toCols₁ * Ψ' x.toCols₂)
        (renameRowsCols id Sum.inl P * renameRowsCols id Sum.inr P') (G.sum (g, g')) h =
      modKernel S T a b 𝔪 Ψ P g h * modKernel V T a' b 𝔪 Ψ' P' g' h := by
  -- The product of the two data is the datum of the product function and the product polynomial.
  have h_datum : boxProd homSigns_sum_source
        (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))
        (modDatum V T 𝔪 Ψ' (polyVector (realSigns E (homSigns s₁ s')) P')) =
      modDatum (S.sum V) T 𝔪 (fun x : Matrix n' (n ⊕ n₁) 𝔪.ResidueRing ↦ Ψ x.toCols₁ * Ψ' x.toCols₂)
        (polyVector (realSigns E (homSigns (s ⊕ᵥ s₁) s'))
          (renameRowsCols id Sum.inl P * renameRowsCols id Sum.inr P')) :=
    boxProd_integrated_schrodingerOp_liftFn ((S.sum V).hom T) 𝔪 homSigns_sum_source (S.hom T)
      (V.hom T) (Ψ ∘ vecToMatrix) (Ψ' ∘ vecToMatrix) P P'
  -- `θ` and `pairWeil` are multiplicative for `boxProd`.
  simp only [modKernel, pairTheta]
  rw [← h_datum, pairWeil_boxProd_source, theta_boxProd_source]

/-- Sums in the second space, with standard characters (`New.stdKernel`): the kernel of (S, T ⊕ V)
for the product ΨΨ′ on the two row blocks and PP′, at (g, h ⊕ h′), is
θ^{S,T}[Ψ,P](g,h) · θ^{S,V}[Ψ′,P′](g,h′). This is a special case of `New.modKernel_sum_right`. -/
lemma stdKernel_sum_right (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (Ψ' : Matrix n₁ n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (P' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (g : G E s) (h : G E s') (h' : G E s₁) :
    stdKernel S (T.sum V) 𝔪 (fun x : Matrix (n' ⊕ n₁) n 𝔪.ResidueRing ↦ Ψ x.toRows₁ * Ψ' x.toRows₂)
        (renameRowsCols Sum.inl id P * renameRowsCols Sum.inr id P') g (G.sum (h, h')) =
      stdKernel S T 𝔪 Ψ P g h * stdKernel S V 𝔪 Ψ' P' g h' := by
  rw [stdKernel, stdChar_sum, modKernel_sum_right]

/-- Sums in the first space, with standard characters (`New.stdKernel`): the kernel of (S ⊕ V, T)
for the product ΨΨ′ on the two column blocks and PP′, at (g ⊕ g′, h), is
θ^{S,T}[Ψ,P](g,h) · θ^{V,T}[Ψ′,P′](g′,h). This is a special case of `New.modKernel_sum_left`. -/
lemma stdKernel_sum_left (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (Ψ' : Matrix n' n₁ 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (P' : MvPolynomial (InfinitePlace E × n' × n₁) ℂ) (g : G E s) (g' : G E s₁) (h : G E s') :
    stdKernel (S.sum V) T 𝔪 (fun x : Matrix n' (n ⊕ n₁) 𝔪.ResidueRing ↦ Ψ x.toCols₁ * Ψ' x.toCols₂)
        (renameRowsCols id Sum.inl P * renameRowsCols id Sum.inr P') (G.sum (g, g')) h =
      stdKernel S T 𝔪 Ψ P g h * stdKernel V T 𝔪 Ψ' P' g' h := by
  rw [stdKernel, stdChar_sum, modKernel_sum_left]

/-! ### Negation -/

/-- The unit of O_E/𝔪 that is the reduction of the chosen element of norm −1 of Ô. -/
def Modulus.normNegOne : 𝔪.ResidueRingˣ := Weil.normNegOne.map 𝔪.reduction.toMonoidHom

/-- Let Ψ be a function on n′ × n matrices over O_E/𝔪 and P a complex polynomial. The antilinear map
`negSource.map`, from data on Hom(S,T) to data on Hom(S⁻,T), sends the datum `modDatum` of v_P and Ψ
to the datum of v_{P̄} and x ↦ conj(Ψ(u⁻¹x)). Here P̄ is P with conjugated coefficients, the
polynomial vectors use the signs s′s and s′(−s) respectively, and u = `𝔪.normNegOne` is the unit of
O_E/𝔪 obtained by reducing the chosen ε ∈ Ô with εε̄ = −1. -/
lemma map_negSource_modDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    negSource.map (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) =
      modDatum S.neg T 𝔪 (fun x : Matrix n' n 𝔪.ResidueRing ↦ conj (Ψ (𝔪.normNegOne⁻¹ • x)))
        (polyVector (realSigns E (homSigns (-s) s')) (MvPolynomial.map conj P)) := by
  have h_idem (R : Set (FinPlace E)) (x : n' × n → 𝔸f E) :
      (negSource (s := s) (s' := s')).finEquiv (idem R • x) =
        idem R • (negSource (s := s) (s' := s')).finEquiv x :=
    smul_comm (Weil.normNegOne (E := E))⁻¹ (idem R) x
  -- The real part: negating the signs conjugates the holomorphic coordinates.
  have h_real : negSource.realMap (polyVector (realSigns E (homSigns s s')) P) =
      polyVector (realSigns E (homSigns (-s) s')) (MvPolynomial.map conj P) := by
    ext x
    have h_coord : conj ∘ holomorphicCoord (realSigns E (homSigns s s')) x =
        holomorphicCoord (realSigns E (homSigns (-s) s')) x := funext fun i ↦ by
      rcases Int.units_eq_one_or (realSigns E (homSigns s s') i) with h_sign | h_sign <;>
        simp_all [holomorphicCoord_eq, pairSign]
    simp [CoordChange.realMap, negSource, (isVacuum_realVac (ε := 1)).conj_apply x, map_eval,
      h_coord]
  -- The finite part: `negSource` scales by the unit `normNegOne⁻¹` of `Ô`, which keeps integrality
  -- and reduces to `𝔪.normNegOne⁻¹`.
  have h_fin : (fun x : n' × n → 𝔸f E ↦
        conj (𝔪.liftFn (Ψ ∘ vecToMatrix) ((negSource (s := s) (s' := s')).finEquiv x))) =
      𝔪.liftFn ((fun X : Matrix n' n 𝔪.ResidueRing ↦ conj (Ψ (𝔪.normNegOne⁻¹ • X))) ∘
        vecToMatrix) := by
    funext x
    let c : (Ô E)ˣ := Weil.normNegOne⁻¹
    have h_int (i : n' × n) : idem 𝔪.places * (c • x) i ∈ Ô E ↔ idem 𝔪.places * x i ∈ Ô E := by
      simp [Units.smul_def, Subring.smul_def, mem_Ô, isUnit_Ô.1]
    change conj (𝔪.liftFn (Ψ ∘ vecToMatrix) (c • x)) = _
    rw [liftFn_apply, liftFn_apply]
    by_cases hx : ∀ i : n' × n, idem 𝔪.places * x i ∈ Ô E
    · simp only [dite_eq_left hx, dite_eq_left fun i ↦ (h_int i).2 (hx i), Function.comp_apply]
      congr 2 with i j
      simp only [vecToMatrix, Matrix.of_apply, Pi.smul_apply, mul_smul_comm]
      exact map_mul 𝔪.reduction c.val ⟨idem 𝔪.places * x (i, j), hx (i, j)⟩
    · rw [dite_eq_right hx, dite_eq_right fun h ↦ hx fun i ↦ (h_int i).1 (h i), map_zero]
  rw [modDatum, map_integrated, h_real, CoordChange.map_schrodingerOp _ (h_idem _) (h_idem _)
    𝔪.isConjDisjoint_places 𝔪.isConjDisjoint_places, h_fin, modDatum]

/-- Negating S conjugates theta kernels: for some c of modulus one depending only on S and T, the
conjugate of θ^{S,T}_{a,b}[Ψ,P](g,h) (`New.modKernel`, the theta kernel of the datum built from Ψ on
matrices mod 𝔪 and the Fock vector of P, with a, b twisting the action) is c
θ^{S⁻,T}_{a⁻¹υⁿ,b⁻¹υ^{n′}}[Ψ′,P̄](g,h) for all a, b, 𝔪, Ψ, P, g, h, where n, n′ are the sizes. Here
S⁻ is `New.Space.neg` S, and Ψ′(x) is the conjugate of Ψ(u⁻¹x), with u the unit of O_E/𝔪 reducing
the chosen element of norm −1 of Ô. P̄ has the conjugate coefficients, and υ is the splitting
character of the Weil data restricted to the norm-one ideles. On the right, `New.G.neg` moves g to
the group of S⁻. -/
lemma exists_conj_modKernel_eq_mul_modKernel_neg :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (a b : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
          (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : G E s'),
        conj (modKernel S T a b 𝔪 Ψ P g h) =
          c * modKernel S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') 𝔪
            (fun x : Matrix n' n 𝔪.ResidueRing ↦ conj (Ψ (𝔪.normNegOne⁻¹ • x)))
            (MvPolynomial.map conj P) (G.neg g) h := by
  -- The map `negSource` conjugates `θ` up to the phase `c` and intertwines the actions `pairWeil`.
  obtain ⟨c, hc, hθ⟩ := exists_theta_negSource S T
  refine ⟨c, hc, fun a b 𝔪 Ψ P g h ↦ ?_⟩
  simp only [modKernel, pairTheta]
  rw [← hθ, map_smul, ← pairWeil_negSource, map_negSource_modDatum, smul_eq_mul]

/-- Negating S conjugates kernels with standard characters (`New.stdKernel`): for some c of modulus
one depending only on S and T, the complex conjugate of θ^{S,T}[Ψ,P](g,h) is c υ(det g)^{−(n₊ − n₋)}
θ^{S⁻,T}[Ψ′,P̄](g,h) for all 𝔪, Ψ, P, g, h. Here υ is `New.WeilData.upsilonU1`, the splitting
character of the Weil data restricted to the norm-one ideles (a character of U(1)(𝔸) trivial on
U(1)(E)). n₊ = `negCount (-s')` and n₋ = `negCount s'` count the signs 1 and −1 of T, so that
n₊ − n₋ is its signature. S⁻ is `New.Space.neg` S, and Ψ′(x) is the conjugate of Ψ(u⁻¹x), where
u = `New.Modulus.normNegOne` is the reduction mod 𝔪 of the chosen ε in Ô with ε̄ε = −1. P̄ has the
conjugate coefficients. On the right, `New.G.neg` moves g to the group of S⁻. This is a corollary of
`New.exists_conj_modKernel_eq_mul_modKernel_neg`. -/
lemma exists_stdKernel_neg_left :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
          (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : G E s'),
        conj (stdKernel S T 𝔪 Ψ P g h) =
          c * (upsilonU1.val g.det : ℂ) ^
              (-((Exchange.negCount (-s') : ℤ) - Exchange.negCount s')) *
            stdKernel S.neg T 𝔪 (fun x : Matrix n' n 𝔪.ResidueRing ↦ conj (Ψ (𝔪.normNegOne⁻¹ • x)))
              (MvPolynomial.map conj P) (G.neg g) h := by
  -- The rule for general characters gives S⁻ its standard character and T that of T⁻, which is the
  -- standard character of T times μ = υ^{n₊ − n₋}; the twist rule takes out μ(det g)⁻¹.
  obtain ⟨c, hc_norm, h_conj⟩ := exists_conj_modKernel_eq_mul_modKernel_neg S T
  refine ⟨c, hc_norm, fun 𝔪 Ψ P g h ↦ ?_⟩
  let μ : AutChar E := stdChar (-s') / stdChar s'
  have h_char_S : (stdChar s)⁻¹ * upsilonU1 ^ card n = (stdChar (-s) * 1 : AutChar E) := by
    simp [stdChar_neg]
  have h_char_T : (stdChar s')⁻¹ * upsilonU1 ^ card n' = stdChar s' * μ := by simp [μ, stdChar_neg]
  have h_factor : ((1 : AutChar E).val h.det : ℂ) / μ.val (G.neg g).det =
      (upsilonU1.val g.det : ℂ) ^ (-((Exchange.negCount (-s') : ℤ) - Exchange.negCount s')) := by
    simp [μ, stdChar, zpow_sub₀, div_eq_mul_inv]
  rw [h_conj, h_char_S, h_char_T, modKernel_twist, h_factor, mul_assoc]

/-! ### Passing to a smaller ideal -/

variable {S T a b 𝔪}

/-- If the ideal 𝔪′ is contained in 𝔪, the datum modulo 𝔪′ given by the pullback of Ψ under
reduction to O_E/𝔪 and by the real Fock vector v equals the datum modulo 𝔪 given by Ψ and v. -/
lemma modDatum_factor {𝔪' : Modulus E} (h : 𝔪'.ideal ≤ 𝔪.ideal) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    modDatum S T 𝔪' (fun x : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (x.map (factor h))) v =
      modDatum S T 𝔪 Ψ v := by
  -- The box function at the new places `R` names a projection that fixes the vacuum, so by
  -- `schrodingerOp_union` the right side is named at `𝔪'.places` by `𝔪.liftFn _` times this box
  -- function.
  let R : Set (FinPlace E) := 𝔪'.places \ 𝔪.places
  have h_sub : 𝔪.places ⊆ 𝔪'.places := fun w hw ↦ h.trans hw
  have h_union : 𝔪.places ∪ R = 𝔪'.places := Set.union_sdiff_cancel h_sub
  have h_conj : (𝔪.places ∪ R).IsConjDisjoint := by simpa [h_union] using 𝔪'.isConjDisjoint_places
  have h_diff : R.IsConjDisjoint :=
    𝔪'.isConjDisjoint_places.mono Set.sdiff_subset (Set.preimage_mono Set.sdiff_subset)
  have h_lift : 𝔪.liftFn (Ψ ∘ vecToMatrix) * boxIndicator (n' × n) R =
      𝔪'.liftFn ((fun X : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (X.map (factor h))) ∘ vecToMatrix) := by
    funext x
    have h_int : (∀ i : n' × n, idem 𝔪'.places * x i ∈ Ô E) ↔
        (∀ i : n' × n, idem 𝔪.places * x i ∈ Ô E) ∧ x ∈ integralBox (n' × n) R := by
      simp [← h_union, idem_mul_mem_Ô, mem_integralBox, or_imp, forall_and]
    simp only [Pi.mul_apply, liftFn_apply, boxIndicator_apply]
    by_cases hx : ∀ i : n' × n, idem 𝔪'.places * x i ∈ Ô E
    · obtain ⟨hx_old, hx_new⟩ := h_int.1 hx
      -- The parts of `x` at the two sets of places agree modulo `𝔪`.
      have h_red (i : n' × n) : 𝔪.reduction ⟨idem 𝔪.places * x i, hx_old i⟩ =
          factor h (𝔪'.reduction ⟨idem 𝔪'.places * x i, hx i⟩) := by
        simpa using 𝔪.reduction_congr fun w hw ↦ by simp [hw, h_sub hw]
      simp [dite_eq_left hx, dite_eq_left hx_old, ite_eq_left hx_new, h_red, vecToMatrix,
        Matrix.map]
    · -- Either `x` is not integral at `𝔪.places`, or it lies outside the box at `R`.
      obtain hx_old | hx_new := not_and_or.1 (mt h_int.2 hx)
      · rw [dite_eq_right hx, dite_eq_right hx_old, zero_mul]
      · rw [dite_eq_right hx, ite_eq_right hx_new, mul_zero]
  rw [modDatum, modDatum, ← h_lift, ← h_union,
    schrodingerOp_union _ h_conj disjoint_sdiff_self_right,
    schrodingerOp_boxIndicator h_diff, projOn_vacElem]

/-- Change of modulus: if the ideal 𝔪′ is contained in 𝔪, a function Ψ on matrices modulo 𝔪, read
modulo 𝔪′ through the reduction O_E/𝔪′ → O_E/𝔪, has the same theta kernel as Ψ, for all characters
a, b of [U(1)], polynomials P and points g, h. -/
lemma modKernel_factor {𝔪' : Modulus E} (h_le : 𝔪'.ideal ≤ 𝔪.ideal)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s)
    (h : G E s') :
    modKernel S T a b 𝔪' (fun x : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (x.map (factor h_le))) P g h =
      modKernel S T a b 𝔪 Ψ P g h := by
  rw [modKernel, modKernel, modDatum_factor h_le]

/-! ### Relabelling, and the seesaw identity for a standard space split into blocks -/

/-- The theta kernel θ[Ψ, P](g, h) is unchanged when the coordinates of S and T are relabelled
by sign-compatible bijections e, e′ and Ψ, P, g, h are relabelled accordingly. -/
lemma modKernel_reindex (e : n ≃ n₁) (he : s ∘ e.symm = s₁) (e' : n' ≃ n₂) (he' : s' ∘ e'.symm = s₂)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s)
    (h : G E s') :
    modKernel (S.reindex (t := s₁) e he) (T.reindex (t := s₂) e' he') a b 𝔪
        (fun x : Matrix n₂ n₁ 𝔪.ResidueRing ↦ Ψ (x.submatrix e' e)) (renameRowsCols e' e P)
        (G.reindex e he g) (G.reindex e' he' h) =
      modKernel S T a b 𝔪 Ψ P g h := by
  subst he he'
  -- View the relabelled space as the sum of `S.hom T` and the zero space `V₀`, on which the
  -- trivial datum has theta value `1`; then `θ`, `ω` and the data are multiplicative.
  let S' : Space E n₁ (s ∘ e.symm) := S.reindex e rfl
  let T' : Space E n₂ (s' ∘ e'.symm) := T.reindex e' rfl
  let g' : G E (s ∘ e.symm) := G.reindex e rfl g
  let h' : G E (s' ∘ e'.symm) := G.reindex e' rfl h
  let ε : (n' × n) ⊕ Empty ≃ n₂ × n₁ := .trans (.sumEmpty ..) (e'.prodCongr e)
  let V₀ : Space E Empty 1 := stdSpace E Empty
  let f₀ : 𝒮 V₀ :=
    V₀.integrated (polyVector (realSigns E 1) 1) (V₀.schrodingerOp 𝔪.places (𝔪.liftFn 1) V₀.vacElem)
  have h_one : V₀.θ (V₀.ω 1 f₀) = 1 := by
    simp [f₀, liftFn_one, schrodingerOp_boxIndicator 𝔪.isConjDisjoint_places, theta_apply,
      vacElem_apply_eq_prod_lineTheta, funext_iff]
  have h_signs : homSigns (s ∘ e.symm) (s' ∘ e'.symm) ∘ ε = homSigns s s' ⊕ᵥ 1 := by
    simp [ε, funext_iff, pairSign]
  have h_point : (S'.hom T').x.val.submatrix ε ε = fromBlocks (S.hom T).x 0 0 V₀.x := by
    simp [S', T', ε, ← ext_iff, hom, Space.reindex]
  have h_group : (G.onHom (g', h')).adeleMatrix.submatrix ε ε =
      fromBlocks (G.onHom (g, h)).adeleMatrix 0 0 (1 : G E (1 : Empty → ℤˣ)).adeleMatrix := by
    simp [g', h', ε, ← ext_iff, ← map_inv]
  -- The product of the datum with the trivial one is the relabelled datum.
  have h_datum : boxProd (V := S'.hom T') h_signs
        (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) f₀ =
      modDatum S' T' 𝔪 (fun x : Matrix n₂ n₁ 𝔪.ResidueRing ↦ Ψ (x.submatrix e' e))
        (polyVector (realSigns E (homSigns (s ∘ e.symm) (s' ∘ e'.symm)))
          (renameRowsCols e' e P)) := by
    simp only [modDatum, f₀, boxProd_integrated_schrodingerOp_liftFn, map_one, Pi.one_apply,
      mul_one]
    rfl
  have h_char : pairChar a b (g', h') = pairChar a b (g, h) := by
    simp [g', h', G.det, U.det, ← G.adeleMatrix.eq_1]
  simp only [modKernel, pairTheta, pairWeil_apply, map_smul]
  rw [h_char, ← h_datum, omega_boxProd _ h_group, theta_boxProd _ h_point, h_one, mul_one]

/-- Seesaw identity for the standard space I_n = `New.stdSpace E n`, split as I_{n₁} ⊕ I_{n₂} along
a bijection ε, with `U.block ε` the block diagonal embedding of the unitary groups. Here
`New.modKernelStdSpace` is the theta kernel with a standard second space and finite second argument.
With Ψ, P read on the n₁ rows and Ψ′, P′ on the n₂ rows, θ^{T,I_n}_{a,bb′}[ΨΨ′, PP′](g, h ⊕ h′) =
θ^{T,I_{n₁}}_{a,b}[Ψ,P](g,h) · θ^{T,I_{n₂}}_{a,b′}[Ψ′,P′](g,h′) for finite adelic h, h′. The
polynomials are read on the blocks by `renameRowsCols`, which renames the rows of the variables. -/
lemma Rows.modKernelStdSpace_block {T : Space E n' s'} {a b : AutChar E} {𝔪 : Modulus E}
    (ε : n₁ ⊕ n₂ ≃ n) (b' : AutChar E) (Ψ : Matrix n₁ n' 𝔪.ResidueRing → ℂ)
    (Ψ' : Matrix n₂ n' 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n₁ × n') ℂ)
    (P' : MvPolynomial (InfinitePlace E × n₂ × n') ℂ) (g : G E s')
    (h : U (1 : Matrix n₁ n₁ (𝔸f E))) (h' : U (1 : Matrix n₂ n₂ (𝔸f E))) :
    modKernelStdSpace T a (b * b') 𝔪
        (fun x : Matrix n n' 𝔪.ResidueRing ↦
          Ψ (x.submatrix (ε ∘ Sum.inl) id) * Ψ' (x.submatrix (ε ∘ Sum.inr) id))
        (renameRowsCols (ε ∘ Sum.inl) id P * renameRowsCols (ε ∘ Sum.inr) id P') g
        (U.block ε (h, h')) =
      modKernelStdSpace T a b 𝔪 Ψ P g h * modKernelStdSpace T a b' 𝔪 Ψ' P' g h' := by
  -- The signs, the point of `stdSpace E n` and the matrix of `U.block ε (h, h')` split along `ε`.
  have h_signs : (1 : n → ℤˣ) ∘ ε = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ) := by aesop
  refine modKernel_block_right T (stdSpace E n) a b 𝔪 h_signs ?_ ?_ b' Ψ Ψ' P P' g
  · simp
  · aesop (add simp (reindex_equiv ε)) (add simp [Matrix.one_apply])

end New

end KernelLaws

end

end GrhPort8
