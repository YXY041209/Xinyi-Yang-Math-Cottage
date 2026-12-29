module

public import GrhPort.G744_12
public import GrhPort.G763_7
public import GrhPort.G704_11
public import GrhPort.G756_7
public import GrhPort.G694_10
public import Lib.Weil.Periods.Grading
public import GrhPort.G598_10
public import GrhPort.G339_9
public import GrhPort.G631_7
public import GrhPort.G526_9
public import GrhPort.G404_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.UpperBound.Divisibility.ValuationAtLevel
section GrhPort0

/-!
# N-adic valuation of the lifts between the X_j at the level prime N

This file bounds how many powers of `N` the lifts between the `X_j` lose at the level prime `p = N`.
It first bounds the values of the lift characters at `N` and the loss of the direct datum on the
standard lattices. The lifts with data at `Σ_N` obey the rules of `IsSplitLevel.LiftLaw`. So on
ramified source forms the chain of glued double lifts is a scalar of bounded valuation times the
chain of direct lifts after `Up ^ (m / 2)`. Each direct lift loses at most `f b` powers of `N`. The
main result is that on ramified source forms `φ` with `Up ^ (m / 2) φ` integral for `L_0`, the
composite lift loses at most `2 m f b` powers of `N`.

Notions from other files:
* `Σ_N` is `D.nonInducedPlaces`, the places above `N` conjugate to the induced places;
* `diagN n S` is `diag (1, …, 1, N)` at the places in `S` and `1` at the others, and
  `δ_j = D.diagPointN j` is this matrix on `X_j` for `S` the set `D.piNPlaces` of places dividing
  `π`. It takes the standard lattice to `L_j` at `Σ_N`: if `e` is the last standard basis vector,
  the last vector of the basis of `L_j` is `N e` or `e` at each place, a unit times `π e`. The unit
  is the same for all `j`, and the direct datum and `Up` do not depend on it;
* `ιₚ` is the chosen embedding of `ℂ` into `ℂ_N`, and `D.chainChar ϑ i` is the character of lift
  `i`, from `X_{i-1}` to `X_i`;
* `schrodingerOpAt Ψ v` puts the function `Ψ` of matrices at `Σ_N` on the finite datum `v` of a
  lift;
* `directDatum` is the indicator of the integral matrices whose last column is the last basis vector
  modulo `N`, and `Up` is the operator `upOperator`;
* the data in `k.raises d d' C` give lifts that raise gauges from `d` to `d'` by a factor at most
  `C`.

## Relation to the literature

Denominators at the level prime N are traded for the operator `Up`. Related work: Z. Liu, Test
Schwartz functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025; S. Rallis,
Langlands' functoriality and the Weil representation, 1982.
-/

namespace New.Data

/-! ## Values of the lift characters, and the direct datum on the standard lattices -/

section DirectDatum

open NumberField Finset Parameters Seesaw Ideal Quotient Space Kernel QuadField Real Matrix
  IsSplitLevel

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- Let `E` be the CM field, `N` the level prime, `b` the weight and `m` the number of lifts of the
admissible data `D`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. Each infinite place
`τ : D.Φ` of `E` induces through `ιₚ` a prime `D.inducedPlace τ` above `N`; their complex conjugates
form `Σ_N = D.nonInducedPlaces`. Let `χ` be the base change to `E` of the character
`D.chainChar ϑ i` of `U(1)`, the `i`-th character attached to the tame character `ϑ`, with
`i ≤ 2 m`. Let `g` be the matrix of size `n_j` that is `diag (1, …, 1, N)` at the places of `Σ_N` in
`S` and `1` at the other places of `Σ_N`. Then the `N`-adic absolute value of
`χ (det g) |det g| ^ (-k / 2)` is at most the product of one factor `N ^ (2 b)` for each `τ` whose
conjugate induced prime lies in `S`. -/
lemma norm_detCharAt_diagN_le {i : ℕ} (hi : i ≤ 2 * D.m) (k j : ℕ) (S : Finset (FinPlace D.E)) :
    ‖ιₚ (detCharAt (D.chainChar ϑ i).baseChange k
      (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
  -- For `k = 0` the norm is a product over the infinite places `τ` of
  -- `‖(det g)_τ‖ ^ D.liftWeight i τ`, where `g = diagPoint j S`, `(det g)_τ` is `N⁻¹` or `1`, and
  -- `D.liftWeight i τ ≤ 2 b`.
  have h_place (τ : D.Φ) :
      ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2‖ ^
        (D.liftWeight i τ : ℤ) ≤
        if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
    have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2 =
        ((diagGL fun l : D.X j ↦ if l.isLeft then 1
          else if star (D.inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1)⁻¹).1.det := by
      -- `g` is unitary, so `det g` at `τ` is `det g⁻¹` at the conjugate embedding. The rewriting is
      -- up to the definitions of `G` and of the unitary group, hence `erw`.
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose, RingHom.map_det]
      exact congrArg (fun g : GL (D.X j) ℂ_[D.N] ↦ g⁻¹.1.det) (D.map_adeleExtension_diagPoint j S τ)
    rw [h_det]
    split
    · grw [← D.liftWeight_le_two_mul_b hi τ] <;> simp [norm_p_eq_inv, NeZero.one_le]
    · simp
  -- It suffices to take `k = 0`, where the character is `χ` at the determinant of the finite point.
  -- As `χ` has weight `D.liftWeight i`, its norm there is the product of the factors bounded in
  -- `h_place`.
  grw [norm_detCharAt_diagN_anti (n' := D.InitIndex j) bot_le, ← atPlaces_embedGL (diagN ..)]
  suffices ‖ιₚ ((D.chainChar ϑ i).baseChange.1 (detOn D.nonInducedPlaces (D.diagPoint j S).1))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 by
    simpa [detCharAt, -atPlaces_embedGL, -prod_ite_mem] using this
  erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) isConjDisjoint (embedGL_mem_supportedOn _)]
  exact prod_le_prod₀ (by simp) fun τ _ ↦ by simpa using h_place τ

/-- Let `K = ℚ(√(-d))` with `d = P.d`, let `E ⊇ K` be the CM field and `N` the level prime of the
admissible data `D` for `P`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. There is an
integer `δ` of `K` with `1 ≤ ‖ιₚ (δ̄ d)‖` that lies in every prime `D.inducedPlace σ` of `E`, the
prime above `N` induced by `ιₚ` and the infinite place `σ : D.Φ` of `E`. -/
lemma exists_mem_inducedPlace_one_le_norm : ∃ δ : 𝓞 P.K, 1 ≤ ‖ιₚ (star ↑δ * P.d)‖ ∧
    ∀ σ : D.Φ, algebraMap (𝓞 P.K) (𝓞 D.E) δ ∈ (D.inducedPlace σ).asIdeal := by
  -- Let `q` be the reduction of the integers of `K` at the prime induced by `ιₚ`.
  -- It maps into the residue field of `E` at that prime.
  let q : 𝓞 P.K →+* 𝓞 D.E ⧸ (D.inducedPlace 1).asIdeal := algebraMap _ _
  have h_ker (x : 𝓞 P.K) : q x = 0 ↔ ‖ιₚ x‖ < 1 := by
    -- `q x` is by definition the class of `algebraMap x`, hence `erw`.
    erw [eq_zero_iff_mem, mem_placeOfEmb, ιₚ.comp_apply, phi_algebraMap]
  -- The residue field has prime order `N`, so the generator `betaK P.d` reduces to some `c : ℕ`.
  have h_card : Nat.card (𝓞 D.E ⧸ (D.inducedPlace 1).asIdeal) = D.N :=
    by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← FinPlace.q]
      exact q_eq_of_modEq_one D.N_modEq_one (D.p_mem_inducedPlace 1)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c • 1 = q (betaK P.d) := mem_multiples_of_prime_card h_card one_ne_zero
  let δ : 𝓞 P.K := betaK P.d - c
  refine ⟨δ, ?_, fun σ ↦ ?_⟩
  · -- The conjugate `1 - betaK P.d - c` reduces to `1 - 2 q (betaK P.d)`, whose square is `-d`. As
    -- `N` does not divide `d`, neither this nor the image of `d` is zero.
    have h_ne : q (star δ * P.d) ≠ 0 := by
      suffices 1 - q (betaK P.d) - c ≠ 0 ∧ q P.d ≠ 0 by simpa [δ] using this
      grind [two_mul, map_natCast, map_sqrtNegDInt_sq q,
        (FinPlace.charP_quotient _ (D.p_mem_inducedPlace 1)).cast_eq_zero_iff,
        not_dvd_q₁_mul_d_of_modEq_one D.N_modEq_one]
    simpa using (h_ker _).2.mt h_ne
  · -- On `K` all the induced primes give the kernel of `q`.
    erw [mem_placeOfEmb, ιₚ.comp_apply, phi_algebraMap, ← h_ker]
    simp [δ, ← hc]

/-- Let `x = (x_j)` be a tuple of finite adelic matrices, and let `D.translateDatum x j` be the
Heisenberg translate by `x_j` of the integral vacuum of the hermitian space
`D.homX j = Hom (X_j, X_{j+1})`. Let `𝔪` be a modulus whose places are those of
`Σ_N = D.nonInducedPlaces`, one from each conjugate pair of places above `N`, so that `projOn` is
the projection on the vacuum at all places above `N`. For every integer `δ` of `K`, the projection
lies in `standardData`, the span over the `N`-integral complex numbers of the translates of the
integral vacuum by the points `z` with `δ z` integral above `N`. -/
lemma projOn_translateDatum_mem_standardData (x : D.Translations) (j : ℕ) (δ : 𝓞 P.K)
    {𝔪 : Modulus D.E} (h_places : 𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E)) :
    (D.homX j).projOn 𝔪.places (D.translateDatum x j).1 ∈
      Parameters.standardData (p := D.N) (D.homX j) δ := by
  -- A translate datum is a Heisenberg translate of the vacuum by definition, hence `erw`.
  erw [projOn_finHeisenbergOp _ (by simp [intVacuum]), boxIndicator_apply]
  split_ifs with h_box
  · rw [one_smul]
    refine Submodule.subset_span ⟨_, fun l w hw ↦ ?_, rfl⟩
    -- Every place above `N` is in the box on which `x j` is integral.
    have hw_box : w ∈ 𝔪.places.conjClosure := by
      simp_all [D.isSplitLevel_nonInducedPlaces.natCast_mem_iff]
    have hx_box : idem 𝔪.places.conjClosure * x j l ∈ Ô D.E := by tauto
    exact mul_mem (w.coe_algebraMap_mem _ _ (algebraMap (𝓞 P.K) (𝓞 D.E) δ))
      (idem_mul_mem_Ô.1 hx_box w hw_box)
  · simp

/-- Let `j < m`, and let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame
character `ϑ`. Take the Heisenberg translate `D.translateDatum x j` of the integral vacuum of
`Hom (X_j, X_{j+1})`, and put on it (`schrodingerOpAt`), at the set `Σ_N = D.nonInducedPlaces` of
places above `N`, the function `directDatum`: the indicator of the integral matrices whose last
column is the last basis vector modulo `N`. The kernel of this datum multiplies the `N`-adic gauge
(`weylGauge`, the largest absolute value of a coordinate) by at most `N ^ (f b)`, where `f` is the
number of infinite places of `E` and `b` the weight. -/
lemma schrodingerOpAt_directDatum_mem_raises (x : D.Translations) {j : ℕ} (hj : j < D.m) :
    schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (1 : Gf D.E (D.X j)) (1 : Gf D.E (D.X (j + 1)))
        (D.N ^ (D.f * D.b)) := by
  -- By Fourier expansion modulo `N`, `c = N ^ (2 f n_{j+1} n_j)` times the datum `Θ` is an integral
  -- combination of translates whose poles above `N` are simple and lie at the induced places. These
  -- are cleared by a `δ` with `1 ≤ ‖ιₚ (δ̄ d)‖`, so `c • Θ` is a standard datum for `δ`. It loses
  -- nothing, because the loss of such a datum is at most a power of `‖ιₚ (δ̄ d)‖⁻¹`.
  obtain ⟨δ, hδ_norm, hδ_mem⟩ := D.exists_mem_inducedPlace_one_le_norm
  obtain ⟨𝔪, hS, h𝔪⟩ : ∃ 𝔪 : Modulus D.E,
      𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E) ∧
      (univ.inf fun w : D.nonInducedPlaces ↦ w.1.asIdeal) ≤ 𝔪.ideal :=
    exists_modulus_places_eq (by simp [star_notMem])
  set Θ := schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j)
  let c : ℕ := absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j)
  let δ' : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) δ)
  have hN_mem : (D.N : 𝓞 D.E) * (1 : ℕ) ∈ 𝔪.ideal := h𝔪 (by simpa using natCast_level_mem)
  have hδ'_mem : δ' ∈ 𝔪.ideal := by
    suffices ∀ w ∈ D.nonInducedPlaces, δ' ∈ w.1 from h𝔪 (by simpa)
    simpa [δ', nonInducedPlaces] using hδ_mem
  -- `Θ` is given by the function `Ψ` modulo `𝔪` that tests the last column at each place.
  let Ψ : (D.X (j + 1) × D.X j → 𝔪.ResidueRing) → ℂ := fun T ↦
    if (fun (a : D.X (j + 1)) (w : D.nonInducedPlaces) ↦ residueEquiv w
      (Rows.modulusResidue 𝔪 (hS.ge ⟨w, rfl⟩) (vecToMatrix T a (.inr ())))) = lastBasisVector
    then 1 else 0
  have hΘ : (D.homX j).schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (D.translateDatum x j).1 = Θ.1 := by
    simp only [Θ, IsSplitLevel.schrodingerOpAt, directDatum, lastColDatum]
    simp [Ψ, liftFn_eq_residueDatum, ← Rows.liftFn_eq_residueDatum hS, hS]
    rfl
  have hΨ (T : D.X (j + 1) × D.X j → 𝔪.ResidueRing) : Ψ T ∈ integralAway 1 := by
    unfold Ψ
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_translate (z : D.X (j + 1) × D.X j → 𝔸f D.E)
      (hz : z ∈ translations (D.X (j + 1) × D.X j) 1 (star (δ' : 𝔸f D.E))) :
      (D.homX j).finHeisenbergOp z ((D.homX j).projOn 𝔪.places (D.translateDatum x j).1) ∈
        Parameters.standardData (D.homX j) δ :=
    -- `hz` is the integrality condition up to the definition of `translations`, hence `using!`.
    finHeisenbergOp_mem_standardData (fun l w _ ↦ by simpa [δ', one_notMem] using! hz l w)
      (D.projOn_translateDatum_mem_standardData x j δ hS)
  have h_std : (c : ℂ) • Θ.1 ∈ Parameters.standardData (D.homX j) δ := by
    rw [← hΘ]
    exact (isAdmissibleCombination_schrodingerOp_of_reduction _ 𝔪 (B := 0) hN_mem hΨ id rfl
      (d := algebraMap _ _ δ') (by simpa using eq_zero_iff_mem.2 hδ'_mem)).smul_mem (by simp)
      h_translate
  have hδ_ne : δ ≠ 0 := fun hδ ↦ by norm_num [hδ] at hδ_norm
  rw [← inv_smul_smul₀ (a := (c : ℂ)) (by simp [c, NeZero.ne]) Θ]
  refine smul_mem_raises _ (mem_raises_of_standardData hδ_ne h_std) ?_
  -- The exponent `2 f n_{j+1} n_j` is at most `2 f n_m² ≤ f b`.
  unfold c
  grw [norm_star_piMBar_le_one, ← hδ_norm, absNorm_span_natCast, RingOfIntegers.rank,
    finrank_eq_two_mul_card_infinitePlace, ← pow_mul]
  suffices 2 * (D.f : ℝ) * (D.n (j + 1) * D.n j) ≤ D.f * D.b by
    -- `↓card_X` counts the rows and columns before `simp` unfolds their index types.
    simpa [norm_p_eq_inv, ← rpow_natCast, ↓card_X, D.N_prime.one_lt]
  grw [D.n_mono hj, D.n_mono hj.le]
  exact D.le_of_hasLogBound

end DirectDatum

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

/-- The character `g ↦ χ (det g) |det g| ^ (-r / 2)` of `GL n` over the product of the completions
at `Σ_N`, for the base change `χ` of the character `chainChar ϑ i` of lift `i`. -/
noncomputable abbrev liftCharAtN {n : Type} [Fintype n] [DecidableEq n] (i r : ℕ) :
    GL n (LocProd D.nonInducedPlaces) →* ℂˣ :=
  detCharAt (D.chainChar ϑ i).baseChange r

/-- Let `φ` be an algebraic form on the definite space `X_j` of rank `n_j = D.n j`, and let `v` be a
vector of the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. For a function `Ψ` of
matrices over `LocProd Σ_N`, the product of the completions at `Σ_N = D.nonInducedPlaces`, write
`θ Ψ` for the theta lift (`D.liftKernel ϑ j`) from `X_j` to `X_{j+1}` by `schrodingerOpAt Ψ v`. Let
`Ψ = liftFn f` be a function `f` of matrices modulo `N`, read on integral matrices and extended by
zero. Let `g`, `k` act on forms by right translation (`smoothFormRep`) through `embedGL`. Then `θ
(T ↦ Ψ (k⁻¹ T g)) φ = (χ_{n_{j+1}} g / χ_{n_j} k) • k (θ Ψ (g⁻¹ φ))`, where
`χ_r = D.liftCharAtN ϑ (j + 1) r` is `χ (det ·) |det ·| ^ (-r / 2)` for the base change `χ` of the
character of this lift. -/
lemma lift_schrodingerOpAt_comp (j : ℕ) (v : (D.homX j).finitePart)
    (f : Matrix (D.X (j + 1)) (D.X j) (D.nonInducedPlaces → ZMod D.N) → ℂ)
    (g : GL (D.X j) (LocProd D.nonInducedPlaces))
    (k : GL (D.X (j + 1)) (LocProd D.nonInducedPlaces)) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (schrodingerOpAt (P := D.nonInducedPlaces)
        (fun T : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) ↦
          liftFn f (k⁻¹.val * T * g.val)) v) φ =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        smoothFormRep (stdSpace D.E (D.X (j + 1))).embFin _ (embedGL k)
          ((D.liftKernel ϑ j).lift (schrodingerOpAt (liftFn f) v)
            (smoothFormRep (stdSpace D.E (D.X j)).embFin _ (embedGL g)⁻¹ φ)) := by
  have h_datum : schrodingerOpAt (P := D.nonInducedPlaces)
      (fun T ↦ liftFn f (k⁻¹.val * T * g.val)) v =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        (D.liftKernel ϑ j).ω (embedGL g, embedGL k) (schrodingerOpAt (liftFn f) v) := by
    -- The two `↓` lemmas have to apply before `simp` unfolds the characters and the index types.
    simp [liftKernel_ω, pairWeilFinite_schrodingerOpAt, ↓spaceChar_rankTwist, ↓card_X, smul_smul]
  rw [h_datum, ← (D.liftKernel ϑ j).lift_equivariant (embedGL g)]
  simp [Units.smul_def]

/-- Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite
datum. -/
noncomputable def schrodingerOpAtN (j : ℕ)
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) :
    Module.End ℂ (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ schrodingerOpAt Ψ

/-- Complex scalars on forms commute. A shortcut for instance search. -/
local instance smulCommClass_formX (j : ℕ) : SMulCommClass ℂ ℂ (D.FormX j) :=
  ⟨fun a b φ ↦ Subtype.ext (smul_comm a b φ.1)⟩

/-- The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of
`L_j` and `L_{j+1}`, as a linear map in `Ψ`. -/
noncomputable def liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) →ₗ[ℂ]
      D.FormX j →ₗ[ℂ] D.FormX (j + 1) :=
  (D.liftKernel ϑ j).lift ∘ₗ (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ
    LinearMap.applyₗ v ∘ₗ schrodingerOpAt

/-- `D.liftAtN ϑ j v Ψ φ` is computed in three steps. First translate `φ` on the right
(`smoothFormRep`) by `δ_j⁻¹`. Then apply the lift of the kernel `D.liftKernel ϑ j` by
`schrodingerOpAt Ψ v`. Finally translate on the right by `δ_{j+1} = D.diagPointN (j + 1)`. -/
lemma liftAtN_apply (j : ℕ) (v : (D.homX j).finitePart)
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) (φ : D.FormX j) :
    D.liftAtN ϑ j v Ψ φ = smoothFormRep (stdSpace D.E (D.X (j + 1))).embFin _ (D.diagPointN (j + 1))
      ((D.liftKernel ϑ j).lift (schrodingerOpAt Ψ v)
        (smoothFormRep (stdSpace D.E (D.X j)).embFin _ (D.diagPointN j)⁻¹ φ)) := by
  simp [← (D.liftKernel ϑ j).lift_equivariant (D.diagPointN j), liftAtN]

/-- The factor by which `Up` moves through the direct lift from `X_j` to `X_{j+1}`: the ratio of the
values of `liftCharAtN` at `diag (1, …, 1, N)` on `X_j` and on `X_{j+1}`. -/
noncomputable def upCommutationFactor (j : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) (diagN (D.InitIndex j) D.nonInducedPlaces) /
    D.liftCharAtN ϑ (j + 1) (D.n j) (diagN (D.InitIndex (j + 1)) D.nonInducedPlaces)

/-- Let `v` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`, and let
`L Ψ = D.liftAtN ϑ j v Ψ` be the theta lift, for the tame character `ϑ`, from forms on `X_j` to
forms on `X_{j+1}` by `v` with the function `Ψ` of matrices at `Σ_N = D.nonInducedPlaces`. Then the
two rules of `LiftLaw` hold:
* `b ∘ L (liftFn (T ↦ f (b T a))) ∘ a = L (liftFn f)` for integral invertible `a`, `b` and every
  function `f` of matrices modulo `N`;
* `d ∘ L lastRowDatum = γ • L directDatum ∘ d`, where `d = diagNInv = diag (1, …, 1, N⁻¹)`,
  `γ = D.upCommutationFactor ϑ j`, and the two data are the indicators of the integral matrices
  whose last row, respectively last column, is the last basis vector modulo `N`. -/
lemma liftLaw_liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1)) (D.liftAtN ϑ j v)
      (D.upCommutationFactor ϑ j) where
  integral_equivariant a b f φ := by
    -- The characters are unramified above `N`, so trivial on integral matrices.
    have h_unr {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (g : GL n O) :
        D.liftCharAtN ϑ (j + 1) r (inclGL g) = 1 := by
      rw [liftCharAtN, ← D.spaceChar_rankTwist ϑ 0]
      exact detCharAt_inclGL _ (fun w hw ↦
        D.charUnramifiedAt_rankTwist_of_N_mem _ _ _ w (natCast_level_mem _ hw)) ..
    rw [liftAtN_apply, liftAtN_apply, liftFn_comp_mul, ← inv_inv (inclGL b),
      D.lift_schrodingerOpAt_comp]
    simp [conjEmbedGL, h_unr]
  diagNInv_lastRowDatum φ := by
    rw [liftAtN_apply, liftAtN_apply, ← funext lastRowDatum_conj_diagNInv]
    simp only [lastRowDatum, D.lift_schrodingerOpAt_comp]
    simp [upCommutationFactor, conjEmbedGL, Units.smul_def, smul_smul, div_mul_eq_mul_div]

open scoped Classical in
/-- The factor for rewriting the glued datum of `X_{2i} → X_{2i+1} → X_{2i+2}` in bases of `L_{2i}`
and `L_{2i+2}^∨`: the product of the values of `liftCharAtN` at `diag (1, …, 1, N)`, taken on
`X_{2i+2}` at the places of `Σ_N` prime to `π` and on `X_{2i}` at those dividing `π`. -/
noncomputable def gluedFactor (i : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
      (diagN (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) *
    D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)) (diagN (D.InitIndex (2 * i)) D.piNPlaces)

/-- For `i ≤ ϱ`, where `m = 2 (ϱ + 1)`, each place of `Σ_N` contributes one character value to
`gluedFactor`, so this factor loses at most `2 f b` powers of `N`. -/
lemma norm_gluedFactor_le {i : ℕ} (hi : i ≤ D.ϱ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) := by
  classical
  have hm := D.m_eq_two_mul_varrho_add_two
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul, D.norm_detCharAt_diagN_le ϑ (by lia),
    D.norm_detCharAt_diagN_le ϑ (by lia), ← prod_mul_distrib]
  calc _ = ∏ _τ : D.Φ, (D.N : ℝ) ^ (2 * D.b) := prod_congr rfl fun τ _ ↦ by
        by_cases hτ : star (D.inducedPlace τ) ∈ D.piNPlaces <;> simp [nonInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ (2 * D.f * D.b) := by
      rw [mul_right_comm, rpow_mul_natCast (Nat.cast_nonneg _), prod_const, card_univ]

attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- Let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame character `ϑ`,
and let `v j` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. Let `π` be
the integer of `E` with `π π̄ = N`. The places `D.piNPlaces` dividing `π`, like those of
`Σ_N = D.nonInducedPlaces`, give with their conjugates all places above `N`. Project the `v j` on
the vacuum at these places (`vacuumProjFinPart`), glue `v (2 i)` and `v (2 i + 1)` to one tensor
(`gluedDoubleLiftDatum`), and take the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: `liftInPairs`
sends a pure tensor to the composite of the two lifts. The result is `gluedFactor`, a product of two
values of the lift characters at matrices `diag (1, …, 1, N)`, times a sum over the vectors `y`
modulo `N` at `Σ_N`, followed by the action of `diagNInv = diag (1, …, 1, N⁻¹)`. The term for `y` is
the lift `liftAtN` by `lastColDatum y`, the indicator of the integral matrices with last column `y`
modulo `N`, followed by the lift by `charDatum y`, the character `ψ_N` of the last row paired with
`y`. -/
lemma liftInPairs_gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    TensorChain.liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
        (D.gluedDoubleLiftDatum (fun j : ℕ ↦ (D.homX j).vacuumProjFinPart D.piNPlaces (v j)) i) =
      (D.gluedFactor ϑ i : ℂ) • (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
        ∑ y : D.X (2 * i + 1) → D.nonInducedPlaces → ZMod D.N,
          D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1)) (charDatum y) ∘ₗ
          D.liftAtN ϑ (2 * i) (v (2 * i)) (lastColDatum y) := by
  -- Move the two matrices `diagN` out of the data, at the cost of one character value each. The
  -- points `δ_{2i+1}` then cancel between the two lifts.
  let ρ : Representation ℂ (Gf D.E (D.X (2 * i + 1))) (D.FormX (2 * i + 1)) :=
    smoothFormRep (stdSpace D.E (D.X (2 * i + 1))).embFin _
  have h_first (f : Matrix (D.X (2 * i + 1)) (D.X (2 * i)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
      (φ : D.FormX (2 * i)) :
      (D.liftKernel ϑ (2 * i)).lift (schrodingerOpAt (P := D.nonInducedPlaces) (fun T ↦ liftFn f
          (T * (diagN (P := D.nonInducedPlaces) (D.InitIndex (2 * i)) D.piNPlaces).val)) (v _)) φ =
        D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)) (diagN (D.InitIndex (2 * i)) D.piNPlaces) •
          ρ (D.diagPointN (2 * i + 1))⁻¹ (D.liftAtN ϑ (2 * i) (v (2 * i)) (liftFn f) φ) := by
    simpa [ρ, liftAtN_apply] using D.lift_schrodingerOpAt_comp ϑ _ _ f (diagN _ D.piNPlaces) 1 φ
  have h_second
      (f : Matrix (D.X (2 * i + 1 + 1)) (D.X (2 * i + 1)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
      (ψ : D.FormX (2 * i + 1)) :
      (D.liftKernel ϑ (2 * i + 1)).lift (schrodingerOpAt (P := D.nonInducedPlaces)
          (fun R ↦ liftFn f ((diagN (P := D.nonInducedPlaces) (D.InitIndex (2 * i + 1 + 1))
            (D.nonInducedPlaces \ D.piNPlaces)).val * R)) (v (2 * i + 1))) ψ =
        D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
            (diagN (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) •
          (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv (D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1))
            (liftFn f) (ρ (D.diagPointN (2 * i + 1)) ψ)) := by
    -- The matrix `diagN` for all of `Σ_N` is the one moved here times the one of `δ_{2i+2}`.
    simpa [ρ, liftAtN_apply, conjEmbedGL, diagN_eq_sdiff_mul D.piNPlaces] using
      D.lift_schrodingerOpAt_comp ϑ _ _ f 1 (diagN _ (D.nonInducedPlaces \ D.piNPlaces))⁻¹ ψ
  -- The glued datum is a sum over `y` of tensors of the two kinds of data treated above.
  refine LinearMap.ext fun φ ↦ ?_
  rw [gluedDoubleLiftDatum,
    D.isSplitLevel_nonInducedPlaces.doubleLiftGluing_eq_sum_schrodingerOpAt
      D.isSplitLevel_piNPlaces]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sum,
    TensorChain.liftInPairs_tmul, lastColDatum, charDatum, h_first, h_second]
  simp [ρ.self_inv_apply, gluedFactor, smul_smul, Units.smul_def]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **All lifts become direct.** Let `m = 2 (ϱ + 1)` be the number of lifts, `f` the number of
infinite places of `E` and `b` the weight of the data `D`. There is a scalar `c` with
`‖ιₚ c‖ ≤ N ^ (m f b)` such that the following holds for all finite data `v j` of
`Hom (X_j, X_{j+1})` and all forms `φ` on `X_0` of level `levelX 0` that are ramified. The composite
`doubleLiftChain` of the `ϱ + 1` double lifts, whose data are glued from the projections of the
`v j` on the vacuum above `N`, sends `φ` to `c` times the image of `Up ^ (ϱ + 1) φ` under the
composite `chain` of the `m` direct lifts. -/
lemma doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain : ∃ c : ℂ,
    ‖ιₚ c‖ ≤ D.N ^ (D.m * D.f * D.b) ∧
    ∀ (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm), φ ∈ D.ramifiedSourceForms →
      doubleLiftChain (D.liftKernel ϑ)
          (D.gluedDoubleLiftDatum fun j : ℕ ↦ Space.vacuumProjFinPart (homX j) D.piNPlaces (v j))
            (D.ϱ + 1) φ =
        c • chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1))
          ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  refine ⟨∏ i ∈ range (D.ϱ + 1), D.gluedFactor ϑ i *
    #(primitiveVectors (P := D.nonInducedPlaces) (N := D.N) (D.X (2 * i + 1))) •
      ∏ l ∈ range (2 * i + 2), (D.upCommutationFactor ϑ l : ℂ), ?_, fun v φ h_ram ↦ ?_⟩
  · -- Only the numbers `gluedFactor` can have negative valuation.
    have h_upCommutationFactor_le (j : ℕ) : ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
      simpa [upCommutationFactor, div_le_one₀, field] using
        norm_detCharAt_diagN_anti (D.n_mono j.le_succ)
    have h_gluedFactor_le (i : ℕ) (hi : i ∈ range (D.ϱ + 1)) :
        ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) :=
      D.norm_gluedFactor_le ϑ (mem_range_succ_iff.1 hi)
    have h_exp : (D.m : ℝ) * D.f * D.b = 2 * D.f * D.b * (D.ϱ + 1) := by
      push_cast [D.m_eq_two_mul_varrho_add_two]
      ring
    simp only [map_prod, map_mul, norm_prod, norm_mul, nsmul_eq_mul, map_natCast]
    grw [h_gluedFactor_le _ (by assumption), IsUltrametricDist.norm_natCast_le_one,
      h_upCommutationFactor_le]
    simp [h_exp, ← rpow_mul_natCast]
  · rw [doubleLiftChain, funext (D.liftInPairs_gluedDoubleLiftDatum ϑ v)]
    -- The direct lifts are the lifts `D.liftAtN ϑ j (v j) directDatum` by definition.
    exact compUpTo_gluedLift_eq_smul D.formRepAtN (fun j ↦ D.liftLaw_liftAtN ϑ j (v j))
      (D.mem_ramified_of_mem_ramifiedSourceForms h_ram) (D.ϱ + 1)

end ChainAtLevel

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- Let `π` be the integer of `E` with `π π̄ = N`, and let `ω` be the Weil action of the finite
unitary groups of `X_j` and `X_{j+1}` on the finite data `v` of the theta kernel
`D.liftKernel ϑ j`. The operator `D.schrodingerOpAtN ϑ j directDatum` puts on `v`, at
`Σ_N = D.nonInducedPlaces`, the indicator of the integral matrices whose last column is the last
basis vector modulo `N`, in bases of the lattices `L_j`, `L_{j+1}` of integral vectors with last
coordinate divisible by `π`. It commutes with `ω (a, b)` for `a`, `b` in the levels `levelX` of
`X_j` and `X_{j+1}`, whose elements have last row congruent to `(0, …, 0, 1)` modulo `π`. -/
lemma omega_schrodingerOpAtN_directDatum (ϑ : D.TameChar) (j : ℕ) (v : (D.homX j).finitePart)
    (a : D.levelX j) (b : D.levelX (j + 1)) :
    (D.liftKernel ϑ j).ω (a, b) (D.schrodingerOpAtN ϑ j directDatum v) =
      D.schrodingerOpAtN ϑ j directDatum ((D.liftKernel ϑ j).ω (a, b) v) := by
  -- In bases of `L_j` and `L_{j+1}`, the parts `part a` and `part b` of `a` and `b` at `Σ_N`
  -- stabilise the standard marked lattices, so they fix the direct datum.
  let part {i : ℕ} (k : D.levelX i) : GL (D.X i) (LocProd D.nonInducedPlaces) :=
    atPlaces D.nonInducedPlaces ((D.diagPointN i)⁻¹ * k.1 * D.diagPointN i)
  have h_fix (S : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces)) :
      directDatum ((part b)⁻¹.1 * S * (part a).1) = directDatum S :=
    directDatum_mul_mul_of_mem_mirabolic (D.atPlaces_conj_mem_mirabolic a)
      (D.atPlaces_conj_mem_mirabolic b) S
  -- Move the points `δ_j = diagPointN j` and `δ_{j+1}` into the function; the factor is the same
  -- on both sides. After `simp` the goal is an equation of two operators applied to `v`.
  ext1
  simp [schrodingerOpAtN, liftKernel_ω, directDatum, lastColDatum, pairWeilFinite_schrodingerOpAt,
    smul_left_cancel_iff, -coe_units_inv]
  dsimp [schrodingerOpAt, comp_def]
  -- The integral pair `(a, b)` passes through the operator and acts on its function.
  have h_int {i : ℕ} (k : D.levelX i) : k.1 ∈ stdLevel D.E (D.X i) :=
    levelOf_le_stdLevel (D.mem_levelX.1 k.2).1
  rw [pairWeil_schrodingerOp_of_mem isConjDisjoint (hΨ := isSchwartzBruhat_liftFn_mul ..) (h_int a)
    (h_int b)]
  refine congrArg (Space.schrodingerOp _ _ · _)
    (funext fun x ↦ .trans (congrArg directDatum ?_) (h_fix _))
  have h_left : (b.1.1.1)⁻¹.map (evalPlaces D.nonInducedPlaces) =
      (atPlaces D.nonInducedPlaces b.1).1⁻¹ := by
    rw [← coe_units_inv (atPlaces _ _), ← map_inv, ← coe_units_inv b.1.1]
    rfl
  have h_right : a.1.1.1.map (evalPlaces _) = (atPlaces D.nonInducedPlaces a.1).1 := rfl
  simp [part, h_left, h_right, Matrix.mul_assoc, -val_map_apply]

/-- **Direct lifts lose little.** For `j < m`, the direct datum at `Σ_N`, in bases of `L_j` and
`L_{j+1}`, on a translate of the integral vacuum raises `N`-adic gauges from
`δ_j = D.diagPointN j` to `δ_{j+1}` by a factor at most `N ^ (f b)`. -/
lemma schrodingerOpAtN_directDatum_mem_raises (ϑ : D.TameChar) (x : D.Translations) {j : ℕ}
    (hj : j < D.m) :
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (D.diagPointN j) (D.diagPointN (j + 1))
        (D.N ^ (D.f * D.b)) := by
  -- The datum is the translate by `(δ_j, δ_{j+1})` of one that raises gauges from `1` to `1`.
  rw [← mul_one (D.diagPointN j), ← mul_one (D.diagPointN (j + 1)), schrodingerOpAtN,
    LinearMap.comp_apply,
    Kernel.omega_mem_raises_iff]
  exact D.schrodingerOpAt_directDatum_mem_raises ϑ x hj

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **The prime `N`, valuation.** Let `m` be the number of lifts, `f` the number of infinite places
of `E`, `b` the weight and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character
of `U(1)` of weight `0` whose tame part is non-trivial exactly on the finite set `ϑ.Q` of places,
and let `q` be the product of their norms. Let `Ψ` be a chain datum for `ϑ`: a finitely supported
function on the tuples of finite adelic matrices by which the integral vacua of the
`Hom (X_j, X_{j+1})` are translated, supported on admissible tuples that vanish at the places prime
to `M q`, with values integral away from `q` (and bounded in size if `ϑ.Q` is empty), whose glued
tensor is fixed by the levels of `X_0, …, X_{m-1}`. Let `φ` be a ramified source form on `X_0` in
`upIntegralForms`: `Up ^ (m / 2) φ`, for the operator `Up = upOperator`, is a source form with
values integral for the lattice `L_0`. The composite lift of `φ` is the chain of double lifts by the
glued tensor of `Ψ`, restricted from `X_m` to `Y_m`. Then at every point `g` its value, moved by
`g⁻¹`, has coordinates of `N`-adic absolute value at most `N ^ (2 m f b)`. -/
lemma gaugeLe_compositeLift_at_N {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.ramifiedSourceForms)
    (hφ_integral : φ.val ∈ D.upIntegralForms) :
    GaugeLe (p := D.N) 1 (D.N ^ (2 * D.m * D.f * D.b)) (compositeLift ϑ Ψ φ) := by
  let ψ₀ : D.FormX 0 := (upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ
  obtain ⟨h_source, h_integral⟩ : ψ₀ ∈ D.SourceForm ∧ GaugeLe (D.diagPointN 0) 1 ψ₀ := hφ_integral
  let ψ : D.SourceForm := ⟨ψ₀, h_source⟩
  let direct (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j)
  -- All lifts become direct, at the cost of a scalar `c` and of replacing `φ` by `ψ`.
  obtain ⟨c, hc, h_chain⟩ := D.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain ϑ
  have h_term (x : D.Translations) (hx : x ∈ Ψ.support) :
      chainOfTensor ϑ φ (D.gluedVacuum x) =
        c • chain (D.liftKernel ϑ) (direct x) (2 * (D.ϱ + 1)) ψ := by
    rw [← h_chain (D.translateDatum x) φ hφ_ramified,
      funext (D.vacuumProjFinPart_translateDatum ϑ (hΨ.mem_admissibleTranslations hx))]
    exact TensorChain.lift_pure ..
  have h_sum : chainOfTensor ϑ φ (gluedTensor Ψ) =
      c • chainCombination ϑ Ψ direct (2 * (D.ϱ + 1)) ψ := by
    simp +contextual only [gluedTensor, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term]
  have h_compositeLift_eq :
      compositeLift ϑ Ψ φ = D.restrictToY (c • chainCombination ϑ Ψ direct D.m ψ) := by
    rw [compositeLift, h_sum]
    exact restrictToYOfEq_apply (l := 2 * (D.ϱ + 1)) _ fun j ↦ c • chainCombination ϑ Ψ direct j ψ
  -- Each of the `m` direct lifts loses at most `f b`.
  have h_direct : GaugeLe (D.diagPointN D.m) (D.N ^ ∑ _ ∈ Finset.range D.m, D.f * D.b)
      (chainCombination ϑ Ψ direct D.m ψ) :=
    hΨ.isWeakChainDatum.gaugeLe_chain ϑ.coprime.coprime_mul_left
      (fun j ↦ D.schrodingerOpAtN ϑ j directDatum)
      (fun j _ _ a b hb ↦ D.omega_schrodingerOpAtN_directDatum ϑ j _ a ⟨b, hb⟩) D.diagPointN
      (fun x _ _ hj ↦ D.schrodingerOpAtN_directDatum_mem_raises ϑ x hj) h_integral
  -- A bound at `D.diagPointN D.m` gives the same bound for the restriction at `1`: the change of
  -- lattice cancels the normalising division in the restriction map.
  rw [h_compositeLift_eq]
  refine GaugeLe.restrictToY_of_diag D (D.map_adeleExtension_diagPoint _ _) fun g ↦ ?_
  calc _ = ‖ιₚ c‖ * weylGauge _ (D.lastEntry D.m) (g * D.diagPointN D.m)
          ((chainCombination ϑ Ψ direct D.m ψ).1 g) := weylGauge_smul ..
    _ ≤ D.N ^ (D.m * D.f * D.b) * D.N ^ ∑ _ ∈ Finset.range D.m, D.f * D.b := by
      grw [h_direct g, hc]
    _ = D.N ^ (2 * D.m * D.f * D.b) := by
      simp [← rpow_add (Nat.cast_pos.2 D.N_prime.pos), two_mul, add_mul, mul_assoc]

end ValuationAtLevel

end New.Data

end GrhPort0

-- New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
section GrhPort1

/-!
# Valuations of lifts at non-split primes

This file concerns a non-split prime `p`, for a p-adic place of ℂ. Fix a marked set `Λ` of primes
of `D.E` above `p` (`New.Data.IsMarked`), and write 𝔯 = `D.ceilLogLifts p`. For a weak chain datum
`Ψ` for a twist `ϑ` of level prime to `p`, this file moves Hecke operators at `Λ` from the source
onto the data of the lifts, where each term is a lift evaluated at a neighbor. It then bounds the
gauge of the restricted chain on the image of powers of the scaled Hecke operators.

## Main definitions and results

* `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises`: the bound for one lift evaluated at a neighbor.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul`: at a prime of `Λ` of norm
  `q = z ^ 2`, with t = `D.t`, the operator `z ^ ((t + 1) i) * q ^ i.choose 2 • T_i` passes through
  one lift as an integral combination of the Hecke operators `T_{i'}` with i' ≤ i.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul`: so for i ≤ 𝔯 the same holds
  with the factor `p ^ (f 𝔯 t)`, where f = `D.f`.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul`: the iteration of this over
  the lifts of the chain.
* `New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator`: the operators
  `New.Data.IsMarked.scaledHeckeOperator` are moved onto the data of the lifts, with a bound on the
  changed data that involves `New.Data.liftLoss`.
* `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`: the bound on the gauge of
  `New.Data.restrictedChain` on the image of the `m`-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.
* `New.Data.IsMarked`: Λ is disjoint from its conjugate, each prime of Λ is induced by an a-place,
  and p is an exceptional non-split prime below the bound x₁.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

/-! ## One lift, evaluated at a neighbor -/

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for
each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`,
less the divisibility bound for the set `placesInducing Λ`. -/
noncomputable def liftLoss (Λ : Finset (FinPlace D.E)) (j : ℕ) : ℝ :=
  D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
    D.lowColumns j σ - D.divisibilityBound p j (placesInducing Λ)

/-- At a non-split prime `p` (`χ_K(p) ≠ 1`), a standard datum `φ` of level one for the kernel
`D.liftKernel ϑ j` of the lift from `X_j` to `X_{j+1}` multiplies `p`-adic gauges by at most
`p ^ (-D.divisibilityBound p j ∅)`. That is, it raises valuations by the divisibility bound for the
empty set of places. -/
lemma mem_raises_neg_divisibilityBound (D : Data P) (hp_nonsplit : chiK P.d p ≠ 1) (ϑ : D.Twist)
    {j : ℕ} {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1) :
    φ ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) := by
  have h_exponent : D.divisibilityBound p j ∅ =
      predictedDivisibility P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) -
        D.f * D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) := by
    simp [divisibilityBound, eraseHeightOne_empty]
  simp_rw [h_exponent, ← card_X]
  exact mem_raises_predictedDivisibility hp_nonsplit norm_star_piMBar_le_one hφ

open scoped Classical in
/-- Sets `J l` of row indices at the primes of `Λ`, read at the infinite places: `τ` gets the set
of its induced prime if that lies in `Λ`, and the set of the conjugate prime otherwise. -/
noncomputable def markedIndices {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) : Finset n' :=
  if inducedPlace τ ∈ Λ then J (inducedPlace τ) else J (star (inducedPlace τ))

open scoped Classical in
/-- The exponent of `p` by which a box with index `b` at `τ` is divided when the lift is evaluated
at the neighbor given by `J`: it is `1` on the marked indices at the places inducing a prime of `Λ`,
`-1` on those at the places inducing its conjugate, and `0` elsewhere. -/
noncomputable def neighborExponent {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (b : n') : ℤ :=
  (if τ ∈ placesInducing Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0) -
    if τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped Classical in
/-- The charge of a box with index `b` in a column of height `h` at `τ`. It is `1` at a place
inducing a prime of `Λ` if `h = 1` and `b` is not marked, and at a place inducing the conjugate of a
prime of `Λ`, for any `h`, if `b` is marked; otherwise it is `0`. -/
noncomputable def neighborCharge {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (h : ℕ) (b : n') : ℕ :=
  if τ ∈ placesInducing Λ ∧ h = 1 ∧ b ∉ markedIndices Λ J τ ∨
      τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped Classical in
/-- The diagonal matrix over the completion at `l` with entry `p` at the indices in `J l` and `1` at
the others. -/
noncomputable def neighborDiagonal (p : ℕ) [Fact p.Prime] {n' : Type} [Fintype n'] [DecidableEq n']
    (Λ : Finset (FinPlace D.E)) (J : FinPlace D.E → Finset n') (l : Λ) : GL n' (LocField l.val) :=
  diagGL fun b : n' ↦ if b ∈ J l then .mk0 p NeZero.out else 1

open scoped Classical in
/-- Let `T` be a filling by indices in `X_{j+1}` of the Young diagrams with `D.columnCount τ h`
columns of height `h` at each infinite place `τ` of `E`; `(T τ).1 h c b` is the index in box `b` of
column `c` of height `h`. Let `I` be a set of at most `r` indices. Count the boxes at `τ` whose
index lies in `I`, and those in columns of height one whose index does not. There are at most
`D.a + r * D.lowColumns j τ` of them if `τ ∈ D.aPlaces` (the places with `D.a` columns of height
one), and `r * D.lowColumns j τ` elsewhere. -/
lemma sum_card_boxes_le {j r : ℕ} (T : WeylIndex (D.X (j + 1)) D.columnCount) (τ : D.Φ)
    {I : Finset (D.X (j + 1))} (hI : #I ≤ r) :
    ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ := by
  have h_height (h : Fin (Fintype.card (D.X (j + 1)))) : ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if h.1 = 1 then D.columnCount τ h else 0) +
        r * if h.1 = 1 then 0 else D.columnCount τ h := by
    have h_col (c : Fin (D.columnCount τ h)) : #{b : Fin h | (T τ).1 h c b ∈ I} ≤ r :=
      (card_le_card_of_injOn _ (by simp [Set.MapsTo]) (tableau_col_injective T τ h c).injOn).trans
        hI
    split_ifs with h_one
    · simp [h_one, card_filter_add_card_filter_not]
    · simpa [h_one, mul_comm] using sum_le_card_nsmul univ _ _ fun c _ ↦ h_col c
  have h_one_lt : 1 < D.n (j + 1) := by grind [n]
  have h_top : (if τ ∈ D.aPlaces then D.a else 0) =
      ∑ h ∈ range (D.n (j + 1)), if h = 1 then D.columnCount τ h else 0 := by
    simp [columnCount, h_one_lt]
  grw [sum_le_sum fun h _ ↦ h_height h]
  simp only [h_top, lowColumns, mul_sum, ← card_X, sum_range, sum_add_distrib, le_refl]

/-- Let `J l` be a set of indices for each prime `l`, and let `τ' = -p ^ e τ` be the partner of the
infinite place `τ` for an exponent `e` in `partnerExponents P.d p`. Suppose that the prime induced
by `τ` lies in `Λ`, or that `h = 1` and the prime induced by `τ'` lies in `Λ`. Then the index `b` is
charged in a column of height one at `τ` or in a column of height `h` at `τ'`. -/
lemma IsMarked.neighborCharge_ne_zero_or_partner (hΛ : D.IsMarked Λ) {ι : Type}
    (J : FinPlace D.E → Finset ι) (e : ℕ) (he : e ∈ partnerExponents P.d p) (τ : D.Φ) (h : ℕ)
    (b : ι)
    (h_inducing : τ ∈ placesInducing Λ ∨ h = 1 ∧ P.partner D.towerExp p e τ ∈ placesInducing Λ) :
    neighborCharge Λ J τ 1 b ≠ 0 ∨ neighborCharge Λ J (P.partner D.towerExp p e τ) h b ≠ 0 := by
  have h_inert : chiK P.d p = -1 := hΛ.isExceptional.1
  have h_odd : Odd e := by rwa [partnerExponents_of_inert h_inert] at he
  have h_conj : inducedPlace (P.partner D.towerExp p e τ) = star (inducedPlace τ) :=
    D.inducedPlace_neg_pow_mul_of_odd h_inert h_odd τ
  have h_same (hτ : τ ∈ placesInducing Λ ∨ τ ∈ placesInducingConj Λ) :
      markedIndices Λ J (P.partner D.towerExp p e τ) = markedIndices Λ J τ := by
    simp only [mem_filter, mem_univ, true_and] at hτ
    grind [markedIndices, hΛ.star_notMem, star_star]
  have h_unmarked {σ : D.Φ} (hσ : σ ∈ placesInducing Λ) (hb : b ∉ markedIndices Λ J σ) :
      neighborCharge Λ J σ 1 b ≠ 0 :=
    (ite_eq_left (.inl ⟨hσ, rfl, hb⟩)).trans_ne one_ne_zero
  have h_marked {σ : D.Φ} (hσ : σ ∈ placesInducingConj Λ) (hb : b ∈ markedIndices Λ J σ) (h' : ℕ) :
      neighborCharge Λ J σ h' b ≠ 0 :=
    (ite_eq_left (.inr ⟨hσ, hb⟩)).trans_ne one_ne_zero
  -- The other place induces the conjugate prime and has the same marked indices. An index that is
  -- not marked is charged at the place inducing a prime of `Λ`, a marked one at the place inducing
  -- its conjugate.
  obtain hτ | ⟨rfl, h_partner⟩ := h_inducing
  · have h_partner : P.partner D.towerExp p e τ ∈ placesInducingConj Λ :=
      (hΛ.neg_pow_mul_mem_placesInducingConj_iff h_odd τ).2 hτ
    by_cases hb : b ∈ markedIndices Λ J τ
    · exact .inr (h_marked h_partner (by rwa [h_same (.inl hτ)]) h)
    · exact .inl (h_unmarked hτ hb)
  · have hτ : τ ∈ placesInducingConj Λ :=
      (hΛ.neg_pow_mul_mem_placesInducing_iff h_odd τ).1 h_partner
    by_cases hb : b ∈ markedIndices Λ J τ
    · exact .inl (h_marked hτ hb 1)
    · exact .inr (h_unmarked h_partner (by rwa [h_same (.inr hτ)]))

/-- Suppose that each component `g l` lies in the double coset `basicDoubleCoset ι l i` of
`diag(ϖ 1_i, 1)` under the group `localIntGL` of integral invertible matrices, for some `i ≤ 𝔯`.
Then `g` is, up to integral invertible factors on both sides, the diagonal `neighborDiagonal p Λ J`
for some sets `J l` of at most `𝔯` indices. -/
lemma IsMarked.exists_eq_mul_neighborDiagonal_mul (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {g : (l : Λ) → GL ι (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset ι l.val i) :
    ∃ (J : FinPlace D.E → Finset ι) (a b : (l : Λ) → GL ι (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) ∧
      (∀ l : Λ, a l ∈ localIntGL ι l.val) ∧
      (∀ l : Λ, b l ∈ localIntGL ι l.val) ∧
      g = a * neighborDiagonal p Λ J * b := by
  classical
  choose i hi hg using hg
  have h_subset (l : FinPlace D.E) (hl : l ∈ Λ) : ∃ J ⊆ (univ : Finset ι), #J = i ⟨l, hl⟩ :=
    exists_subset_card_eq (le_card_of_mem_basicDoubleCoset (hg ⟨l, hl⟩))
  choose! J _ hJ using h_subset
  have h_coset (l : Λ) :
      g l ∈ DoubleCoset.doubleCoset (neighborDiagonal p Λ J l) (localIntGL ι l.val)
        (localIntGL ι l.val) := by
    have h_unif : Valued.v (Units.mk0 (p : LocField l.val) NeZero.out).val = WithZero.exp (-1) := by
      simp [← v_algebraMap_eq_valuation, ← hΛ.valuation_natCast_eq_exp_neg_one l.2]
    rw [neighborDiagonal, ← basicDoubleCoset_eq (diagGL_mem_basicDoubleCoset h_unif (J l)).1,
      hJ l l.2]
    exact hg l
  have h_decomp (l : Λ) :
      ∃ a ∈ localIntGL ι l.val, ∃ b ∈ localIntGL ι l.val,
        g l = a * neighborDiagonal p Λ J l * b :=
    DoubleCoset.mem_doubleCoset.1 (h_coset l)
  choose a ha b hb h_eq using h_decomp
  exact ⟨J, a, b, fun l hl ↦ (hJ l hl).trans_le (hi _), ha, hb, funext h_eq⟩

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`. The element
`ofSplitPlaces _ (neighborDiagonal p Λ J)` of the finite adelic unitary group is diagonal with `p`
on `J l` at each `l ∈ Λ`, `p⁻¹` on `J l` at the conjugate of `l`, and `1` elsewhere. For an infinite
place `τ`, read it in `ℂ_[p]` through the extension `adeleExtension` to the finite adeles of the
embedding `weightEmbedding ιₚ τ : x ↦ ιₚ (τ x̄)`, which takes the component at the conjugate of the
prime induced by `τ`. The result is diagonal with entries `p ^ (-neighborExponent Λ J τ b)`. -/
lemma IsMarked.map_ofSplitPlaces_neighborDiagonal (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (J : FinPlace D.E → Finset ι) (τ : D.Φ) :
    (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J)).val.val.map
        (adeleExtension (weightEmbedding ιₚ τ)) =
      .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b) := by
  classical
  have h_place (w : FinPlace D.E) (f : LocField w →+* ℂ_[p]) :
      (Gf.atPlace w (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J))).val.map f =
        .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ ((if w ∈ Λ ∧ b ∈ J w then 1 else 0) -
          if star w ∈ Λ ∧ b ∈ J (star w) then 1 else 0 : ℤ) := by
    by_cases hw : w ∈ Λ
    · simp [neighborDiagonal, apply_ite, hw, hΛ.star_notMem w hw, atPlace_ofSplitPlaces _ _ ⟨w, hw⟩]
    · by_cases hw' : star w ∈ Λ
      · simp [neighborDiagonal, apply_ite, hw, hw', ← map_inv, atPlace_star (star_star w),
          atPlace_ofSplitPlaces _ _ ⟨star w, hw'⟩]
      · simp [hw, hw', mem_supportedOn.1 (ofSplitPlaces_mem_supportedOn _ _)]
  -- The map read at `τ` factors through the completion at the place of `weightEmbedding ιₚ τ`.
  refine (h_place (placeOfEmb (weightEmbedding ιₚ τ)) _).trans ?_
  rw [show placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) from placeOfEmb_comp_star _,
    star_star]
  congr! 2 with b
  simp only [neighborExponent, markedIndices, mem_filter, mem_univ, true_and]
  grind [hΛ.star_notMem, star_star]

/-- Let `Λ` be a marked set of primes (`D.IsMarked Λ`). For any `J` and `j`, the sum over places `τ`
of `∑ b, neighborExponent Λ J τ b` times `D.lastEntry (j + 1) τ` is `0`: the weights on `X_{j+1}`
balance a prime of `Λ` against its conjugate. -/
lemma IsMarked.sum_neighborExponent_mul_lastEntry_eq_zero (hΛ : D.IsMarked Λ) {ι : Type}
    [Fintype ι] (J : FinPlace D.E → Finset ι) (j : ℕ) :
    ∑ τ : D.Φ, (∑ b : ι, neighborExponent Λ J τ b : ℝ) * D.lastEntry (j + 1) τ = 0 := by
  classical
  rw [← hΛ.sum_inducedPlace_sub_star_eq_zero (j + 1) fun c w ↦ #(J w) * ((D.n j / 2 : ℤ) - c)]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h_mem : inducedPlace τ ∈ Λ
  · simp [lastEntry, neighborExponent, markedIndices, h_mem, hΛ.star_notMem _ h_mem,
      Finset.univ_inter]
  · by_cases h_star_mem : star (inducedPlace τ) ∈ Λ <;>
      simp [lastEntry, neighborExponent, markedIndices, h_mem, h_star_mem, Finset.univ_inter]

/-- Let `Λ` be a marked set of primes, let `J l` be sets of at most `r` indices in `X_{j+1}` at the
primes `l` of `Λ`, and let `T` be a filling of the diagrams `D.columnCount`. Summed over the boxes
of `T`, the exponents `neighborExponent` plus the charges `neighborCharge` are at most
`∑ l ∈ Λ, heckeScalingExponent l` plus `r` times the number of low columns at the places inducing a
prime of `Λ`. -/
lemma IsMarked.sum_neighborExponent_add_neighborCharge_le (hΛ : D.IsMarked Λ) {j r : ℕ}
    {J : FinPlace D.E → Finset (D.X (j + 1))} (hJ : ∀ l ∈ Λ, #(J l) ≤ r)
    (T : WeylIndex (D.X (j + 1)) D.columnCount) :
    ∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
      ((neighborExponent Λ J τ ((T τ).1 h c b) : ℝ) +
        neighborCharge Λ J τ h.1 ((T τ).1 h c b)) ≤
    ∑ l ∈ Λ, heckeScalingExponent l + r * ∑ τ ∈ placesInducing Λ, D.lowColumns j τ := by
  classical
  let cost (τ : D.Φ) (h : ℕ) (b : D.X (j + 1)) : ℝ :=
    neighborExponent Λ J τ b + neighborCharge Λ J τ h b
  -- At a place inducing a prime of `Λ` a box of a long row costs `1`, whether its index is marked
  -- or it is charged, and a low column costs at most `r`. At a place inducing the conjugate of a
  -- prime of `Λ` the entries `p` pay for the charges.
  have h_inducing (τ : D.Φ) (hτ : τ ∈ placesInducing Λ) : ∑ h, ∑ c, ∑ b,
      cost τ h.1 ((T τ).1 h c b) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ := by
    have h_mem : inducedPlace τ ∈ Λ := by simpa using hτ
    have h_box (h : ℕ) (b : D.X (j + 1)) : cost τ h b =
        (if b ∈ J (inducedPlace τ) then 1 else 0) +
          if h = 1 ∧ b ∉ J (inducedPlace τ) then 1 else 0 := by
      simp [cost, neighborCharge, neighborExponent, markedIndices, h_mem, hΛ.star_notMem _ h_mem]
    -- So the cost counts the boxes that `sum_card_boxes_le` bounds.
    simpa [h_box, sum_add_distrib] using
      (Nat.cast_le (α := ℝ)).2 (sum_card_boxes_le T τ (hJ _ h_mem))
  have h_other (τ : D.Φ) (hτ : τ ∉ placesInducing Λ) (h : ℕ) (b : D.X (j + 1)) :
      cost τ h b = 0 := by
    simp only [cost, neighborCharge, neighborExponent, hτ, false_and, false_or, ite_false]
    split_ifs <;> simp
  calc ∑ τ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b)
      = ∑ τ ∈ placesInducing Λ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b) :=
        (sum_subset (subset_univ _) fun τ _ hτ ↦ by simp [h_other τ hτ]).symm
    _ ≤ ∑ τ ∈ placesInducing Λ,
          ((if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ : ℝ) :=
        sum_le_sum h_inducing
    _ = _ := by simp [sum_heckeScalingExponent, sum_add_distrib, mul_sum, inter_comm, mul_comm]

/-- **One lift, evaluated at a neighbor.** Let `Λ` be a marked set of primes of the CM field
`E = D.E` above `p`, and let `ϑ` be a twist. The finite adelic unitary groups of the definite spaces
`X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`. Let `φ` be a standard datum of level
one: a `p`-integral combination of translates of the integral vacuum by points integral above `p`.
Let the component of `g` at each `l ∈ Λ` lie in the double coset `basicDoubleCoset` of
`diag(ϖ 1_i, 1)` for some `i ≤ 𝔯`, with `𝔯 = D.ceilLogLifts p`, the least exponent with `m ≤ p ^ 𝔯`
for `m = D.m` the number of lifts. Then the kernel of the datum `ω (1, g) φ` multiplies `p`-adic
gauges of weight vectors by at most `p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)`
(`Kernel.raises`). Here `heckeScalingExponent l` is `D.a` times the number of places in `D.aPlaces`
that induce `l`, and `liftLoss Λ j` is `𝔯` times the number of columns of height below `n_{j+1}` and
different from one at the places inducing a prime of `Λ`, less `D.divisibilityBound`. -/
lemma IsMarked.ω_ofSplitPlaces_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.Twist) {j : ℕ}
    {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1)
    {g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g) φ ∈
      (D.liftKernel ϑ j).raises 1 1 (p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by
  -- Up to integral elements `g` is diagonal, so it suffices to bound the jets weighted by its
  -- entries. The count with charges bounds the jets, and the rest is counted by boxes.
  classical
  have hp_pos : 0 < (p : ℝ) := mod_cast hp.1.pos
  obtain ⟨J, u, v, hJ, hu, hv, rfl⟩ : ∃ (J : FinPlace D.E → Finset (D.X (j + 1)))
      (u v : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) ∧ (∀ l : Λ, u l ∈ localIntGL (D.X (j + 1)) l.val) ∧
      (∀ l : Λ, v l ∈ localIntGL (D.X (j + 1)) l.val) ∧ g = u * neighborDiagonal p Λ J * v :=
    hΛ.exists_eq_mul_neighborDiagonal_mul hg
  have hu_int : ofSplitPlaces hΛ.star_notMem u ∈ integralAbove (D.X (j + 1)) p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  have hv_int : ofSplitPlaces hΛ.star_notMem v ∈ integralAbove (D.X (j + 1)) p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  rw [map_mul, map_mul]
  refine omega_mem_raises_of_schurJet_le hφ hu_int hv_int
    (hΛ.map_ofSplitPlaces_neighborDiagonal J) fun f hf rowFilling colFilling ↦ ?_
  -- The count of the jets, with the long rows at the places inducing a prime of `Λ` removed.
  let charge : D.Φ → ℕ → D.X (j + 1) → ℕ := neighborCharge Λ J
  have h_jet : ‖ιₚ (schurJet D.columnCount
      ((D.homX j).jetSeries (star (D.piMBar : ℂ) * P.jetScale D.towerExp) f) rowFilling
          colFilling)‖ ≤
      p ^ ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        D.divisibilityBound p j (placesInducing Λ)) := by
    simp_rw [divisibilityBound, ← card_X]
    exact norm_schurJet_jetSeries_le_of_charges hΛ.isSmallNonsplit.2 (isLiftWeight_columnCount j).1
      hf norm_star_piMBar_le_one _ _ (hΛ.neighborCharge_ne_zero_or_partner J) rowFilling colFilling
  -- The boxes with their exponents and charges are counted by the long rows and low columns.
  have h_cost : (∑ τ, ∑ h, ∑ c, ∑ b, ((neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ) +
        charge τ h.1 ((rowFilling τ).1 h c b))) ≤
      ∑ l ∈ Λ, heckeScalingExponent l + D.ceilLogLifts p * ∑ τ ∈ placesInducing Λ,
        D.lowColumns j τ :=
    hΛ.sum_neighborExponent_add_neighborCharge_le hJ rowFilling
  -- Write the weight of the entry as a power of `p`; the determinants cancel by the balance.
  have h_norm (e : ℤ) : ‖(p : ℂ_[p]) ^ (-e)‖ = (p : ℝ) ^ (e : ℝ) := by simp [norm_p_eq_inv]
  have h_weight : diagonalWeight (D.lastEntry (j + 1))
        (fun τ b ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b)) rowFilling =
      (p : ℝ) ^ ∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ) := by
    simp_rw [diagonalWeight, h_norm, ← rpow_sum_of_pos hp_pos, ← rpow_intCast,
      ← rpow_mul hp_pos.le, ← rpow_add hp_pos, ← rpow_sum_of_pos hp_pos,
      sum_add_distrib, hΛ.sum_neighborExponent_mul_lastEntry_eq_zero J j, zero_add]
  -- The exponents add up to the cost bounded in `h_cost`, less the divisibility bound.
  have h_exponent : (∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ)) +
      ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        D.divisibilityBound p j (placesInducing Λ)) ≤
      (∑ l ∈ Λ, heckeScalingExponent l : ℕ) + liftLoss Λ j := by
    simp only [sum_add_distrib] at h_cost
    push_cast [liftLoss] at h_cost ⊢
    linarith
  grw [h_weight, h_jet, ← rpow_add hp_pos]
  exact rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) h_exponent

/-! ## Hecke transfer along the chain of lifts -/

/-- Let `p` be coprime to the level `ϑ.normQ` of the twist. A prime of a marked set `Λ` above
`p` contains none of this level, the element `D.piMBar` of norm `D.M`, its conjugate `D.piM`
and the prime `D.N`: it contains `p`, which is prime to `ϑ.normQ` and to `D.M * D.N`. -/
lemma IsMarked.notMem_asIdeal (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ↑ϑ.normQ ∉ l.asIdeal ∧
    D.piM ∉ l.asIdeal ∧
    algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar ∉
      l.asIdeal ∧
    ↑D.N ∉ l.asIdeal := by
  obtain ⟨-, -, hp_notDvd⟩ : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N := hΛ.not_dvd_M_mul_N
  have h_level : ↑ϑ.normQ ∉ l.asIdeal := l.isPrime.notMem_of_isCoprime_of_mem hQ.cast
    (hΛ.natCast_mem_asIdeal hl)
  -- In the prime `l` above `p` the product `D.M * D.N = D.piM * star D.piM * D.N` is not contained.
  have h_MN : ↑(D.M * D.N) ∉ l.asIdeal := by rwa [l.natCast_mem_iff_dvd (hΛ.natCast_mem_asIdeal hl)]
  rw [Nat.cast_mul, ← piM_mul_star, l.isPrime.mul_mem_iff_mem_or_mem,
    l.isPrime.mul_mem_iff_mem_or_mem, not_or, not_or] at h_MN
  obtain ⟨⟨h_piM, h_piMBar⟩, h_N⟩ := h_MN
  refine ⟨h_level, h_piM, ?_, h_N⟩
  simpa using h_piMBar

/-- Let `Λ` be a marked set of primes above a prime `p` coprime to the level of `ϑ`. At `l ∈ Λ` the
base change `x ↦ ν(x/x̄)` of the twist `ν = rankTwist` of the character of each lift of the chain,
by a power of the splitting character fixed by the rank, is unramified. -/
lemma IsMarked.charUnramifiedAt_rankTwist (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) (j k : ℕ) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  have h_notMem_Q : l ∉ ϑ.Q ∧ star l ∉ ϑ.Q :=
    not_or.1 fun h_mem ↦ h_level (D.normQ_mem_and_notMem_of_mem_Q ϑ h_mem).left
  -- The tame part is trivial at `l` and `star l`: they are neither chosen places nor in `ϑ.Q`.
  apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;>
    simp_all [liftTamePart, IsChosen, TameChar.pow, ϑ.toTameChar.tamePart_eq_one]

/-- Let `Ψ` be a weak chain datum for `ϑ`, let `Λ` be a marked set of primes above `p`, a prime
coprime to the norm of `ϑ.Q`, and let `x` be in the support of `Ψ`. At a prime `l` of `Λ` the data
`D.translateDatum x j` of the lifts are the vacuum: the projection to the vacuum at `l` fixes
them. -/
lemma IsWeakChainDatum.projOn_translateDatum_eq_self (H : IsWeakChainDatum ϑ Ψ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  -- It suffices that `l` and `star l` avoid the level, and that neither is a chosen place.
  refine D.projOn_translateDatum (D.mem_integralAfter_of_mem_admissibleTranslations
    (H.support_subset _ hx) ?_)
  simp_all [star_eq_iff_star_eq, IsChosen, l.isPrime.mul_mem_iff_mem_or_mem]

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, for the `p`-adic place `ιₚ : ℂ → ℂ_p`,
and let `l ∈ Λ`. For a character `ϑ` of `U(1)(𝔸)` of weight `0` with given tame part, let
`ν = D.chainChar ϑ e` be the character of lift `e` of the chain, the product of
`D.untwistedLiftChar e` and `ϑ ^ e`. The value of the base change `x ↦ ν(x/x̄)` at a uniformizer at
`l` is a `p`-adic unit, as the weights `D.liftWeight e τ` have the same sum over the places `τ` that
induce `l` and over those that induce `star l`. -/
lemma IsMarked.norm_baseChange_atUniformizer (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (e : ℕ) :
    ‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by
  classical
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  -- As `p` is a uniformizer at `l`, the idele of the uniformizer has the norm of `p` at the
  -- embeddings that induce `l`, and norm `1` at the others.
  have h_unif (σ : D.E →+* ℂ_[p]) :
      ‖adeleExtension σ (locIdele l (uniformizer l)).val‖ =
        ‖adeleExtension (F := ℂ_[p]) σ (if placeOfEmb σ = l then p else 1)‖ := by
    split_ifs with h
    -- `↓` compares valuations before `simp` evaluates the right-hand side.
    · subst h
      simp [↓norm_adeleExtension_eq_iff, ← hΛ.valuation_natCast_eq_exp_neg_one hl,
        ← v_algebraMap_eq_valuation]
    · simp [h, ↓norm_adeleExtension_eq_iff]
  -- Write `w e τ` for the weight `D.liftWeight e τ` of lift `e` at the infinite place `τ`.
  -- The norm is `p` to the sum of `-w e τ` over the `τ` that induce `l` and of `w e τ` over those
  -- that induce `star l`, and this sum is `0` by the balance.
  set a : (𝔸f D.E)ˣ := locIdele l (uniformizer l)
  have h_balance := hΛ.sum_inducedPlace_sub_star_eq_zero e fun c w ↦ if w = l then -c else 0
  -- The base change at `l` is by definition the character at `a / star a`.
  change ‖ιₚ ((D.chainChar ϑ e).val (divStar (finIdeleIncl a)))‖ = 1
  have h_arch : ((divStar (finIdeleIncl a) : unitary (𝔸 D.E)) : 𝔸 D.E).fst = 1 :=
    (unitary _).one_mem.2
  rw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ h_arch, ← rpow_zero p, ← h_balance,
    rpow_sum_of_pos hp_pos]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- At each `τ` compare the norm of `a / star a` with the corresponding power of `p`.
  change ‖adeleExtension (ιₚ.comp (Φ τ))
    ((a : 𝔸f D.E) * star ((a⁻¹ : (𝔸f D.E)ˣ) : 𝔸f D.E))‖ ^ _ = _
  rw [map_mul, adeleExtension_star, inducedPlace, ← placeOfEmb_comp_star, map_units_inv, norm_mul,
    norm_inv, h_unif, h_unif]
  split_ifs <;> simp_all [norm_p_eq_inv, NeZero.ne]

/-- A marked prime has norm `p ^ (2 h)` with `2 h ≤ f`, for `f = D.f` the number of infinite places
of `D.E`: the exponent is the order of `D.placeOfInt (-p)`, which is even. -/
lemma IsMarked.exists_q_eq_sq (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ∃ h : ℕ, l.q = (p ^ h) ^ 2 ∧ 2 * h ≤ D.f := by
  obtain ⟨h, h_order⟩ : 2 ∣ orderOf (D.placeOfInt (-p)) :=
    D.m_even.two_dvd.trans hΛ.isExceptional.m_dvd_orderOf
  refine ⟨h, ?_, h_order.ge.trans orderOf_le_card_univ⟩
  simp [q_eq_pow_lcm_of_inert (hΛ.natCast_mem_asIdeal hl) hΛ.isExceptional.1, h_order, pow_mul']

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `l ∈ Λ` have norm `q = z ^ 2`. Write `T(U) = ∑ i, (-U) ^ i q ^ (i choose 2) T_i` for
the Hecke polynomial `heckePolyOp`. Let `Θ` be the theta lift from forms on `X_e` to forms on
`X_{e+1}` with datum `D.translateDatum x e`, for `x` in the support of `Ψ`. There is a polynomial
`R`, independent of `x`, with `R(0) = 1` and coefficients `p`-integral (in `embValRing`, the complex
numbers integral at the `p`-adic place), such that `Θ` takes each form `φ` spherical at `l` to a
form spherical at `l`, and `T(U) (Θ φ) = R(U) • Θ (T(z ^ (t + 1) U) φ)` for all complex `U`. -/
lemma IsWeakChainDatum.exists_heckePolyOp_lift (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ R : embValRing[X], R.coeff 0 = 1 ∧ ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ U : ℂ, heckePolyOp (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split U
            ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
          R.aeval U • (D.liftKernel ϑ e).lift (D.translateDatum x e)
            (heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) hl_split
              (z ^ (D.t + 1) * U) φ) := by
  have hz : (z : ℂ) ≠ 0 := fun hz ↦ by simpa [hq, Nat.cast_eq_zero.1 hz] using l.one_lt_q
  -- The value of the character of the lift at a uniformizer is integral.
  let χ : embValRing := ⟨_, (hΛ.norm_baseChange_atUniformizer hl ϑ.toTameChar (e + 1)).le⟩
  refine ⟨∏ k ∈ range (D.t + 1), (1 - C (l.q ^ k * z ^ D.n e * χ) * .X), by simp [coeff_zero_prod],
    fun x hx φ hφ ↦ ?_⟩
  have hk : Fintype.card (D.X (e + 1)) = Fintype.card (D.X e) + (D.t + 1) := by
    rw [card_X, card_X, n_succ]
  have h_unram (k : ℕ) :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (e + 1)) (D.X k)).baseChange.finPart l :=
    hΛ.charUnramifiedAt_rankTwist hQ hl (e + 1) k
  have h_vacuum : Space.projOn (homX e) {l} (D.translateDatum x e).val =
      (D.translateDatum x e).val :=
    H.projOn_translateDatum_eq_self hQ hΛ hl hx e
  have h_equivariant (g : Gf D.E (D.X e)) (g' : Gf D.E (D.X (e + 1))) (v : D.FormX e) :
      algFormRep D.columnCount (D.lastEntry (e + 1)) g'
          ((D.liftKernel ϑ e).lift (D.translateDatum x e) v) =
        (D.liftKernel ϑ e).lift ((D.liftKernel ϑ e).ω (g, g') (D.translateDatum x e))
          (algFormRep D.columnCount (D.lastEntry e) g v) :=
    ((D.liftKernel ϑ e).lift_equivariant g g' (D.translateDatum x e) v).symm
  obtain ⟨h_sph, h_lift⟩ :=
    hecke_transfer_of_pairing hk (h_unram e) (h_unram (e + 1)) hl_split h_vacuum
      (D.liftKernel ϑ e).lift (D.translateDatum x e).property
      (fun g g' v ↦ ⟨_, rfl, h_equivariant g g' v⟩) hφ
  refine ⟨h_sph, fun U ↦ (h_lift U).trans ?_⟩
  -- The ranks are even, so both characters are the base change of the character of the lift.
  have h_frob (i : ℕ) : (rankTwist (D.chainChar ϑ (e + 1)) (D.X i)).frobValue (D.X i) l =
      z ^ D.n i * χ := by
    simp [hq, AutChar.frobValue, ↓spaceChar_rankTwist, ↓card_X, χ, HeckeChar.atUniformizer,
      mul_comm]
  have hχ : (χ : ℂ) ≠ 0 := by simp [χ, HeckeChar.atUniformizer]
  have h_scale : (l.q : ℂ) ^ (D.t + 1) * (z ^ D.n e * χ) / (z ^ D.n (e + 1) * χ) =
      z ^ (D.t + 1) := by
    simp only [hq, n_succ, Nat.cast_pow]
    field
  rw [h_frob, h_frob, h_scale]
  simp [qPochhammer, map_prod, mul_assoc]

/-- The Hecke polynomial at the split place `l` (`l` differs from `star l`), applied at `s * U` to a
form `φ` on `X_e`, equals `∑ i ≤ D.n e, U ^ i • ((-s) ^ i * l.q ^ (i choose 2)) • T_{l,i} φ`. Here
`T_{l,i}` is `heckeSplit`, and this is the expansion in powers of `U`. -/
lemma heckePolyOp_mul_apply {l : FinPlace D.E} (hl_split : star l ≠ l) (e : ℕ) (s U : ℂ)
    (φ : D.FormX e) :
    heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) hl_split (s * U) φ =
      ∑ i ∈ range (D.n e + 1), U ^ i • ((-s) ^ i * l.q ^ i.choose 2) •
        heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ := by
  simp only [heckePolyOp, heckePolyEval, card_X, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_smul, ← neg_mul, mul_pow, mul_comm (U ^ _), mul_right_comm]

/-- **One lift.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples
`x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors
`⊗_j D.translateDatum x j`, where `D.translateDatum x j` is the integral vacuum of
`Hom(X_j, X_{j+1})` translated by `x_j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let
`Λ` be a marked set of primes of `E = D.E` above `p`. Let `l ∈ Λ` have norm `q = z ^ 2`. Forms on
the definite hermitian space `X_e` of rank `n_e` are algebraic forms of the weight given by
`D.columnCount` and `D.lastEntry e`, with the finite adelic unitary group acting by right
translation (`algFormRep`); spherical at `l` means fixed by the maximal compact group at `l`. Let
`Θ` be the theta lift from forms on `X_e` to forms on `X_{e+1}` with datum `D.translateDatum x e`,
for `x` in the support of `Ψ`; `T_i = heckeSplit … i` is the Hecke operator of the double coset of
`diag(ϖ 1_i, 1)` at the split prime `l`. On forms spherical at `l`, the values of `Θ` are spherical,
and for `i ≤ n_e` the number `z ^ ((t + 1) i) * q ^ i.choose 2`, with `t = D.t`, times `Θ T_i` is a
combination of the `T_{i'} Θ` with `i' ≤ i` and coefficients that are independent of `x` and
`p`-integral. -/
lemma IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.n e,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by
  -- Divide the identity for the Hecke polynomial by `R` in power series and compare the
  -- coefficients of degree `i`.
  obtain ⟨R, hR, h_transfer⟩ := H.exists_heckePolyOp_lift hQ hΛ hl hl_split hq e
  -- `b i i'` is the coefficient of degree `i` of `R⁻¹ X ^ i'`. In `c` it is multiplied by the
  -- factor of `T_{i'}` in the Hecke polynomial and by the sign of that of `T_i` on the other side.
  let b (i i' : ℕ) : embValRing :=
    PowerSeries.coeff i ((R : PowerSeries embValRing).invOfUnit 1 * .X ^ i')
  let c (i i' : ℕ) : embValRing := (-1) ^ i * (b i i' * ((-1) ^ i' * l.q ^ i'.choose 2))
  refine ⟨c, fun x hx φ hφ ↦ ?_⟩
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
  let T (k i : ℕ) : Module.End ℂ (D.FormX k) :=
    heckeSplit (algFormRep D.columnCount (D.lastEntry k)) hl_split i
  let s : ℂ := z ^ (D.t + 1)
  have h_poly (U : ℂ) :
      ∑ i' ∈ range (D.n (e + 1) + 1),
          U ^ i' • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • T (e + 1) i' (Θ φ) =
        R.aeval U • ∑ i' ∈ range (D.n e + 1),
          U ^ i' • ((-s) ^ i' * l.q ^ i'.choose 2 : ℂ) • Θ (T e i' φ) := by
    rw [← heckePolyOp_mul_apply hl_split (e + 1) 1 U, one_mul, h_lift U, heckePolyOp_mul_apply]
    simp only [map_sum, map_smul, Θ, T, s]
  have h_coeff :
      ∑ i' ∈ range (D.n (e + 1) + 1),
          (b i i' : ℂ) • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • T (e + 1) i' (Θ φ) =
        ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) :=
    sum_coeff_invOfUnit_smul_eq hR (mem_range_succ_iff.2 hi) h_poly
  -- Only the `i' ≤ i` contribute to the coefficient of degree `i`.
  have h_subset : Iic i ⊆ range (D.n (e + 1) + 1) := fun i' hi' ↦
    mem_range_succ_iff.2 ((mem_Iic.1 hi').trans (hi.trans (D.n_mono e.le_succ)))
  rw [← sum_subset h_subset fun i' _ hi' ↦ by
    simp [b, PowerSeries.coeff_mul_X_pow', mem_Iic.not.1 hi']] at h_coeff
  calc ∑ i' ≤ i, (c i i' : ℂ) • T (e + 1) i' (Θ φ)
      = ((-1) ^ i : ℂ) • ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) := by
        simp [← h_coeff, smul_sum, c, smul_smul]
    _ = (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) := by
        rw [smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, pow_mul]

omit hp in
/-- Let `p` be a natural number, `f = D.f` the number of infinite places of `D.E`, and `t = D.t`,
where the rank grows by `t + 1` at each lift. Put `z = p ^ h` and `q = z ^ 2` with `2 h ≤ f`. For
`i ≤ r ≤ t` the number `z ^ ((t + 1) i) * q ^ i.choose 2 = p ^ (h i (t + i))` divides
`p ^ (f r t)`. -/
lemma pow_mul_pow_choose_two_dvd {h i r : ℕ} (h_le_f : 2 * h ≤ D.f) (hi : i ≤ r) (hr : r ≤ D.t) :
    (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 ∣ p ^ (D.f * r * D.t) := by
  have h_choose : i + 2 * i.choose 2 = i * i := by
    induction i <;> grind [Nat.choose_one_right]
  have h_power : (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 =
      p ^ (h * (D.t * i + i * i)) := by
    rw [← h_choose]
    ring
  rw [h_power]
  refine pow_dvd_pow p ?_
  have h_i_le_t : i ≤ D.t := hi.trans hr
  calc h * (D.t * i + i * i) ≤ h * (D.t * r + D.t * r) := by gcongr
    _ = 2 * h * r * D.t := by ring
    _ ≤ D.f * r * D.t := by gcongr

/-- **The cost of one lift.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the
coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the
tensors `⊗_j D.translateDatum x j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be
a marked set of primes of `E = D.E` above `p`. Let `l ∈ Λ` and `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts; `f = D.f` is the number of infinite
places of `E` and the rank grows by `t + 1` at each lift, `t = D.t`. Let `Θ` be the theta lift from
forms on `X_e` to forms on `X_{e+1}` with datum `D.translateDatum x e`, for `x` in the support of
`Ψ`; `T_i = heckeSplit … i` is the Hecke operator of the double coset of `diag(ϖ 1_i, 1)` at the
split prime `l`. On forms spherical at `l`, the values of `Θ` are spherical, and for `i ≤ 𝔯` the
operator `p ^ (f 𝔯 t) Θ T_i` is a combination of the `T_{i'} Θ` with `i' ≤ i` and coefficients that
are independent of `x` and `p`-integral. -/
lemma IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.ceilLogLifts p,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by
  -- Multiply the identity for one lift by the missing power of `p`.
  obtain ⟨halfDeg, hq, h_le_f⟩ : ∃ halfDeg : ℕ, l.q = (p ^ halfDeg) ^ 2 ∧ 2 * halfDeg ≤ D.f :=
    hΛ.exists_q_eq_sq hl
  obtain ⟨c, h_transfer⟩ := H.exists_sum_heckeSplit_lift_eq_smul hQ hΛ hl hl_split hq e
  have h_le_t : D.ceilLogLifts p ≤ D.t := D.nat_le_of_hasLogBound
  have h_le_k : D.ceilLogLifts p ≤ D.k := D.nat_le_of_hasLogBound
  have h_dvd (i : ℕ) (hi : i ≤ D.ceilLogLifts p) : ∃ a : ℕ, p ^ (D.f * D.ceilLogLifts p * D.t) =
      a * ((p ^ halfDeg) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := by
    rw [hq]
    exact exists_eq_mul_left_of_dvd (pow_mul_pow_choose_two_dvd h_le_f hi h_le_t)
  choose! a ha using h_dvd
  refine ⟨fun i i' ↦ a i * c i i', fun x hx φ hφ ↦ ?_⟩
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  have h_power : (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) =
      a i * ((p ^ halfDeg : ℕ) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := mod_cast ha i hi
  rw [h_power, mul_smul, ← h_lift i (hi.trans (h_le_k.trans (D.k_le_n e))), smul_sum]
  simp [mul_smul]

/-- **Iteration over the lifts.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the
coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the
tensors `⊗_j D.translateDatum x j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be
a marked set of primes of `E = D.E` above `p`. Let `l ∈ Λ` and `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts; `f = D.f` is the number of infinite
places of `E` and the rank grows by `t + 1` at each lift, `t = D.t`. Let `F` be the composite
`chain` of the first `e` theta lifts with data `D.translateDatum x j`, for `x` in the support of
`Ψ`; `T_i = heckeSplit … i` is the Hecke operator of the double coset of `diag(ϖ 1_i, 1)` at the
split prime `l`. On forms spherical at `l`, the values of `F` are spherical, and
`p ^ (e f 𝔯 t) F T_𝔯` is a combination of the `T_i F` with `i ≤ 𝔯` and coefficients that are
independent of `x` and `p`-integral. -/
lemma IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) (e : ℕ) :
    ∃ c : ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
        chain (D.liftKernel ϑ) (D.translateDatum x) e φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l ∧
        ∑ i ≤ D.ceilLogLifts p, (c i : ℂ) •
            heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i
              (chain (D.liftKernel ϑ) (D.translateDatum x) e φ) =
          (p : ℂ) ^ (e * (D.f * D.ceilLogLifts p * D.t)) •
            chain (D.liftKernel ϑ) (D.translateDatum x) e
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split
                (D.ceilLogLifts p) φ) := by
  set r : ℕ := D.ceilLogLifts p
  induction e with
  | zero =>
    refine ⟨Pi.single r 1, fun x _ φ hφ ↦ ⟨hφ, ?_⟩⟩
    simp [chain, compUpTo, Pi.single_apply, apply_ite]
  | succ e ih =>
    -- Apply the next lift `Θ` to the identity for `e` lifts, multiply by `p ^ (f r t)`, and move
    -- each `T_i` through `Θ`.
    obtain ⟨c, h_chain⟩ := ih
    obtain ⟨d, h_lift⟩ := H.exists_sum_heckeSplit_lift_eq_pow_smul hQ hΛ hl hl_split e
    refine ⟨fun i' ↦ ∑ i ∈ Icc i' r, c i * d i i', fun x hx φ hφ ↦ ?_⟩
    obtain ⟨h_sph, h_chain⟩ := h_chain x hx φ hφ
    obtain ⟨h_sph', h_lift⟩ := h_lift x hx _ h_sph
    refine ⟨h_sph', ?_⟩
    let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
    let F : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
    let T (j i : ℕ) : Module.End ℂ (D.FormX j) :=
      heckeSplit (algFormRep D.columnCount (D.lastEntry j)) hl_split i
    -- By definition, the chain of `e + 1` lifts is `Θ` after `F`.
    calc ∑ i' ≤ r, ((∑ i ∈ Icc i' r, c i * d i i' : embValRing) : ℂ) • T (e + 1) i' (Θ (F φ))
        = ∑ i ≤ r, (c i : ℂ) • ∑ i' ≤ i, (d i i' : ℂ) • T (e + 1) i' (Θ (F φ)) := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm' (t' := Iic r) (s' := fun i' ↦ Icc i' r) (by simp; omega)]
          simp [sum_smul]
      _ = (p : ℂ) ^ (D.f * r * D.t) • Θ (∑ i ≤ r, (c i : ℂ) • T e i (F φ)) := by
          rw [map_sum, smul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [h_lift i (mem_Iic.1 hi), map_smul, smul_comm]
      _ = (p : ℂ) ^ ((e + 1) * (D.f * r * D.t)) • Θ (F (T 0 r φ)) := by
          rw [h_chain, map_smul, smul_smul, ← pow_add, Nat.succ_mul, add_comm (e * _)]

omit hp in
/-- With `𝔯 = D.ceilLogLifts p`, the exponent `j f 𝔯 t` of the power of `p` needed for `j ≤ m` lifts
is at most `D.transferExponent p = 𝔯 f (n_m + 𝔯)`, as `m t ≤ n_m`. -/
lemma mul_le_transferExponent {j : ℕ} (hj : j ≤ D.m) :
    j * (D.f * D.ceilLogLifts p * D.t) ≤ D.transferExponent p := by
  have h_rank : j * D.t ≤ D.n D.m := (Nat.mul_le_mul hj D.t.le_succ).trans le_add_self
  calc j * (D.f * D.ceilLogLifts p * D.t) = D.ceilLogLifts p * D.f * (j * D.t) := by ring
    _ ≤ D.transferExponent p := Nat.mul_le_mul_left _ (h_rank.trans le_self_add)

/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `l ∈ Λ` and let `x` be in the support of `Ψ`. The datum `D.translateDatum x j` of the
theta lift `D.liftKernel ϑ j` from `X_j` to `X_{j+1}` is spherical at `l` for the finite adelic
unitary group `Gf` of `X_{j+1}`: under the twisted Weil action, `ω (1, b)` fixes it for every `b` in
the maximal compact group at `l`. -/
lemma IsWeakChainDatum.liftKernel_omega_translateDatum_of_mem_maxCompactAt
    (H : IsWeakChainDatum ϑ Ψ) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by
  -- The datum is the vacuum at `l`, so `b` acts by a character of its determinant. The scalar is
  -- `1`, as this character is unramified at `l`.
  have h_unram :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (j + 1)) (D.X j)).baseChange.finPart l :=
    hΛ.charUnramifiedAt_rankTwist hQ hl (j + 1) j
  refine Subtype.ext ?_
  rw [liftKernel_ω]
  refine (pairWeil_eq_smul_of_projOn_eq {l}
    (H.projOn_translateDatum_eq_self hQ hΛ hl hx j) (one_mem _) hb).trans ?_
  simp [h_unram.det_maxCompactAt_eq_one (hΛ.isSplit hl) hb, Prod.mk_one_one]

/-- **Hecke transfer.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on
tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors
`⊗_j D.translateDatum x j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked
set of primes of `E = D.E` above `p`. Let `l ∈ Λ` and `𝔯 = D.ceilLogLifts p`, the least exponent
with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts. Further, `T_i = heckeSplit … i` is the Hecke
operator of the double coset of `diag(ϖ 1_i, 1)` at the split prime `l`.
* For every `x` in the support of `Ψ`, the datum `D.translateDatum x j` of the theta lift from `X_j`
  to `X_{j+1}` is fixed by the maximal compact group at `l` of `X_{j+1}`, under the twisted Weil
  action `ω`.
* There are numbers `c i`, independent of `x` and `p`-integral if `j < m`, such that on forms
  spherical at `l` the operator `∑ i ≤ 𝔯, c i • T_i` after the composite `chain` of the first
  `j + 1` lifts is `p ^ D.transferExponent p` times the chain after `T_𝔯`. -/
lemma IsWeakChainDatum.exists_hecke_transfer (H : IsWeakChainDatum ϑ Ψ) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (l : FinPlace D.E) (hl : l ∈ Λ) (hl_split : star l ≠ l) (j : ℕ) :
    (∀ x ∈ Ψ.support, ∀ b ∈ maxCompactAt (D.X (j + 1)) l,
      (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j) ∧
    ∃ c : ℕ → ℂ,
      (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ D.ceilLogLifts p, c i •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split
                (D.ceilLogLifts p) φ) := by
  refine ⟨fun x hx b hb ↦
    H.liftKernel_omega_translateDatum_of_mem_maxCompactAt hQ hΛ hl hx j hb, ?_⟩
  -- Multiply the identity for the chain by the missing power of `p`. Its exponent is taken in `ℤ`;
  -- it is nonnegative, and the power integral, if `j < m`.
  obtain ⟨c, h_chain⟩ := H.exists_sum_heckeSplit_chain_eq_pow_smul hQ hΛ hl hl_split (j + 1)
  set u : ℕ := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  refine ⟨fun i ↦ p ^ (D.transferExponent p - u : ℤ) * c i, fun hj i ↦ ?_, fun x hx φ hφ ↦ ?_⟩
  · rw [← Nat.cast_sub (mul_le_transferExponent hj), zpow_natCast]
    exact mul_mem (pow_mem (natCast_mem _ p) _) (c i).property
  · obtain ⟨-, h_chain⟩ := h_chain x hx φ hφ
    have h_power : (p : ℂ) ^ D.transferExponent p = p ^ (D.transferExponent p - u : ℤ) * p ^ u := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (NeZero.ne _), sub_add_cancel]
    simp [h_power, mul_smul, ← h_chain, smul_sum]

/-! ## The valuation on the image of the scaled Hecke operators -/

/-- The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from
`X_j` to `X_{j+1}`. -/
noncomputable abbrev liftTargetRep (ϑ : D.TameChar) (j : ℕ) :
    Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω.comp (.inr (Gf D.E (D.X j)) (Gf D.E (D.X (j + 1))))

/-- Let `ω` be the twisted Weil action of the theta lift `D.liftKernel ϑ j`, `a` an element of
the finite adelic unitary group of `X_j`, and `ψ` a datum fixed, under `b ↦ ω (1, b)`, by
`maxCompactAt _ l`, the elements of the maximal compact group
`stdLevel` that are `1` away from the split prime `l` and its conjugate. For `b` in `stdLevel`, the
operator `ω (a, b)` commutes at `ψ` with the Hecke operator of index `i` at `l`. -/
lemma liftKernel_omega_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E}
    (hl_split : star l ≠ l) (i : ℕ) {ψ : (D.homX j).finitePart}
    (hψ_sph : ψ ∈ levelSpace (liftTargetRep ϑ j) (maxCompactAt (D.X (j + 1)) l))
    (a : Gf D.E (D.X j)) {b : Gf D.E (D.X (j + 1))} (hb : b ∈ stdLevel D.E (D.X (j + 1))) :
    (D.liftKernel ϑ j).ω (a, b) (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) =
      heckeSplit (liftTargetRep ϑ j) hl_split i ((D.liftKernel ϑ j).ω (a, b) ψ) := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  calc k.ω (a, b) (heckeSplit ρ hl_split i ψ) = k.ω (a, 1) (ρ b (heckeSplit ρ hl_split i ψ)) := by
        simp [k, ρ, Kernel.omega_omega]
    _ = k.ω (a, 1) (heckeSplit ρ hl_split i (ρ b ψ)) := by
        rw [heckeSplit_comm_of_atPlace_mem hl_split i hψ_sph (mem_stdLevel_iff.1 hb l)]
    _ = heckeSplit ρ hl_split i (k.ω (a, 1) (ρ b ψ)) :=
        map_heckeSplit hl_split i _ (by simp [k, ρ, Kernel.omega_omega])
    _ = heckeSplit ρ hl_split i (k.ω (a, b) ψ) := by simp [k, ρ, Kernel.omega_omega]

/-- The lift takes the Hecke operators of the target group on the data to the Hecke operators on
the lifted forms. -/
lemma liftKernel_lift_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E} (hl_split : star l ≠ l)
    (i : ℕ) (ψ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) φ =
      heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
        ((D.liftKernel ϑ j).lift ψ φ) :=
  map_heckeSplit hl_split i ((D.liftKernel ϑ j).lift.flip φ) (by simp [← lift_equivariant _ 1])

open scoped Classical in
/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, and let `l ∈ Λ`. A tuple `g` of
components at the primes of `Λ` gives an element `ofSplitPlaces _ g` of the group of `X_{j+1}`.
Suppose that for every `u` in the double coset of `diag(ϖ 1_i, 1)` at `l` the action of
`g * Pi.mulSingle l u` sends `ψ` to a datum whose kernel multiplies `p`-adic gauges by at most `c`
(`Kernel.raises`). Then the action of `g` does so with the image of `ψ` under the Hecke operator
`heckeSplit` of this double coset. -/
lemma IsMarked.ω_heckeSplit_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (l : Λ)
    (hl_split : star l.val ≠ l.val) (i : ℕ) {ψ : (D.homX j).finitePart}
    {g : (l' : Λ) → GL (D.X (j + 1)) (LocField l'.val)} {c : ℝ}
    (h_raises : ∀ u ∈ basicDoubleCoset (D.X (j + 1)) l.val i,
      (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u)) ψ ∈
        (D.liftKernel ϑ j).raises 1 1 c) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g)
        (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) ∈
      (D.liftKernel ϑ j).raises 1 1 c := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  change k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ hl_split i ψ) ∈ k.raises 1 1 c
  rw [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset (by simp), map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hu_mem : u.out ∈ basicDoubleCoset (D.X (j + 1)) l.val i := by simpa using hu
  have h_single : ofSplitPlaces hΛ.star_notMem (Pi.mulSingle l u.out) =
      ofSplitPlace hl_split u.out :=
    MonoidHom.noncommPiCoprod_mulSingle ..
  have h_join : k.ω (1, ofSplitPlaces hΛ.star_notMem g) (ρ (ofSplitPlace hl_split u.out) ψ) =
      k.ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u.out)) ψ := by
    simp [k, ρ, Kernel.omega_omega, h_single]
  simpa [hu_mem, h_join] using h_raises u.out hu_mem

open scoped Classical in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `L` be a list of distinct primes of `Λ`, and let `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts. The finite adelic unitary groups of the
definite spaces `X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`; below this kernel is `k`, and `C e` is
the composite of the first `e` lifts with data `D.translateDatum x`. There is a linear map `t` on
the data with three properties for every `x` in the support of `Ψ`, where
`newDatum = t (D.translateDatum x j)`.
* At `D.translateDatum x j`, `t` commutes with `ω (a, b)` for `b` in the maximal compact group
  `stdLevel`.
* For a source form `y`, the lift by `newDatum` of `C j y` is `C (j + 1)` of the image of `y` under
  the product over `l ∈ L` of `IsMarked.scaledHeckeOperator`, which is `p ^ heckeScalingExponent l`
  times the Hecke operator of index `𝔯` at `l`.
* If `j < m` and `g` is trivial at the primes of `L` and in the double coset of some
  `diag(ϖ 1_i, 1)`, `i ≤ 𝔯`, at the other primes of `Λ`, then the kernel of `ω (1, g) newDatum`
  multiplies `p`-adic gauges by at most `p ^ β` (`Kernel.raises`), where `β` is the sum of `∑ l ∈ L,
  (D.transferExponent p - heckeScalingExponent l)`, `∑ l ∈ Λ, heckeScalingExponent l` and
  `liftLoss Λ j`. -/
lemma IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j : ℕ) {L : List Λ} (hL : L.Nodup) :
    ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
      let k : Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
          (D.levelX j) (D.homX j).finitePart := D.liftKernel ϑ j
      let C (e : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
      -- (a) at the datum, `t` commutes with the source group and the maximal compact target group
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧
      -- (b) the lift by the new datum is the chain after the Hecke operators at `L`
      (∀ y : D.SourceForm,
        k.lift newDatum (C j y.val) = C (j + 1) ((L.map hΛ.scaledHeckeOperator).prod y)) ∧
      -- (c) bound on the gauge for the new datum, translated by `g` at the primes off `L`
      ∀ g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val), j < D.m →
        (∀ l : Λ,
          if l ∈ L then
            g l = 1
          else
            ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        k.ω (1, ofSplitPlaces hΛ.star_notMem g) newDatum ∈
          k.raises 1 1
            (p ^ ((L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
                ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by
  -- Induction on `L`. The operator for `l :: L` is that for `L` followed by the combination of the
  -- `T_{l,i}` from `exists_hecke_transfer`, acting on the datum through the group of the target.
  induction L with
  | nil =>
    refine ⟨1, fun x hx ↦ ⟨by simp, fun y ↦ by simp [chain, compUpTo], fun g _ hg ↦ ?_⟩⟩
    obtain ⟨hp_M, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
    have h_standard : (D.translateDatum x j).val ∈ standardData (D.homX j) 1 :=
      H.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
    simpa using hΛ.ω_ofSplitPlaces_mem_raises ϑ h_standard (by simpa using hg)
  | cons l L ih =>
    obtain ⟨hl, hL⟩ : l ∉ L ∧ L.Nodup := List.nodup_cons.1 hL
    choose t t_comm t_lift t_raises using ih hL
    have hl_split : star l.val ≠ l.val := hΛ.isSplit l.2
    obtain ⟨h_fix, c, hc, h_hecke⟩ := H.exists_hecke_transfer hQ hΛ l.val l.2 hl_split j
    let k := D.liftKernel ϑ j
    let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
      liftTargetRep ϑ.toTameChar j
    let s : ℂ := p ^ heckeScalingExponent l.val / p ^ D.transferExponent p
    refine ⟨(∑ i ≤ D.ceilLogLifts p, (c i * s) • heckeSplit ρ hl_split i) * t, fun x hx ↦ ?_⟩
    let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
    have h_sph : newDatum ∈ levelSpace ρ (maxCompactAt (D.X (j + 1)) l.val) := by
      simp +contextual [ρ, newDatum, t_comm x hx, h_fix x hx]
    refine ⟨fun a b hb ↦ ?_, fun y ↦ ?_, fun g hj hg ↦ ?_⟩
    · -- `T_{l,i}` commutes with the source group, and with `b` as `newDatum` is spherical at `l`.
      have h_comm (i : ℕ) : k.ω (a, b) (heckeSplit ρ hl_split i newDatum) =
          heckeSplit ρ hl_split i (k.ω (a, b) newDatum) :=
        liftKernel_omega_heckeSplit ϑ.toTameChar j hl_split i h_sph a hb
      simp [← t_comm x hx, hb, h_comm, k, newDatum]
    · -- `T_{l,i}` passes from the datum to the lift, and `exists_hecke_transfer` moves it to the
      -- source.
      have h_lift (i : ℕ) (φ : D.FormX j) : k.lift (heckeSplit ρ hl_split i newDatum) φ =
          heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
              (k.lift newDatum φ) :=
        liftKernel_lift_heckeSplit ϑ.toTameChar j hl_split i newDatum φ
      let z : D.SourceForm := s • (L.map hΛ.scaledHeckeOperator).prod y
      have hz : z.val ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0)) l.val :=
        levelSpace_anti (hΛ.maxCompactAt_le_levelX l.2) z.2
      simpa [← t_lift x hx, h_lift, k, newDatum, z, smul_smul, s, NeZero.ne, mul_div_cancel₀,
        IsMarked.scaledHeckeOperator] using h_hecke x hx z.val hz
    · -- `T_{l,i}` is a sum over cosets `u`, and each joins `g` as its component at `l`.
      let β : ℝ := (L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
        ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j
      have h_coset (i : ℕ) (hi : i ≤ D.ceilLogLifts p) :
          k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ hl_split i newDatum) ∈
              k.raises 1 1 (p ^ β) := by
        refine hΛ.ω_heckeSplit_mem_raises ϑ.toTameChar j l hl_split i fun u hu ↦ ?_
        refine t_raises x hx _ hj fun l' ↦ ?_
        obtain rfl | h_ne := eq_or_ne l' l
        · have h_one : g l' = 1 := by simpa using hg l'
          simpa [hl, h_one] using ⟨i, hi, hu⟩
        · simpa [h_ne] using hg l'
      have h_scalar (i : ℕ) :
          ‖ιₚ (c i * s)‖ * p ^ β ≤ p ^ (D.transferExponent p - heckeScalingExponent l.val + β) := by
        have hs : ‖ιₚ s‖ = p ^ (D.transferExponent p - heckeScalingExponent l.val : ℝ) := by
          simp [s, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
        have hc_norm : ‖ιₚ (c i)‖ ≤ 1 := hc hj i
        grw [map_mul, norm_mul, hc_norm, one_mul, hs, ← rpow_add (mod_cast hp.1.pos)]
      simp only [List.map_cons, List.sum_cons, Module.End.mul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul]
      refine sum_mem fun i hi ↦ smul_mem_raises _ (h_coset i (mem_Iic.1 hi)) ?_
      exact (h_scalar i).trans_eq (by simp [β, add_assoc])

/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `Y` be the product over `l ∈ Λ` of `IsMarked.scaledHeckeOperator`, which is
`p ^ heckeScalingExponent l` times the Hecke operator of index `𝔯 = D.ceilLogLifts p` at `l`, and
let `v` be an integral source form. Apply to `Y ^ m v` the combination `Ψ` of the chains of
`m = D.m` theta lifts with data `D.translateDatum x`, and restrict to the space indexed by `D.Y m`.
Its gauge at the base point `1` is everywhere at most `p ^ c` (`GaugeLe`), where `c` is the sum over
`j < m` of `#Λ * D.transferExponent p + liftLoss Λ j`. -/
theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  classical
  -- Move one of the `m` copies of `Y` into the datum of each lift, then bound the chain by the
  -- bounds for the new data.
  let Y : Module.End embValRing D.SourceForm := (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod
  have h_move (j : ℕ) : ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        (D.liftKernel ϑ j).ω (a, b) (t (D.translateDatum x j)) =
          t ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        (D.liftKernel ϑ j).lift (t (D.translateDatum x j))
            (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (Y y)) ∧
      (j < D.m → t (D.translateDatum x j) ∈
        (D.liftKernel ϑ j).raises 1 1 (p ^ (#Λ * D.transferExponent p + liftLoss Λ j))) := by
    obtain ⟨t, ht⟩ := H.exists_lift_eq_chain_scaledHeckeOperator hQ hΛ j Λ.attach.nodup_toList
    refine ⟨t, fun x hx ↦ ?_⟩
    obtain ⟨ht_comm, ht_lift, ht_raises⟩ := ht x hx
    refine ⟨ht_comm, ht_lift, fun hj ↦ ?_⟩
    simpa [← Nat.cast_sum, sum_attach, -List.map_subtype, Prod.mk_one_one] using ht_raises 1 hj
  choose t t_comm t_lift t_raises using h_move

  have h_chain (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      chain (D.liftKernel ϑ) (fun j ↦ t j (D.translateDatum x j)) j v =
        chain (D.liftKernel ϑ) (D.translateDatum x) j ((Y ^ j) v) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ← t_lift j x hx, ← ih]
      simp [chain, compUpTo]
  have h_comb : restrictedChain ϑ Ψ ((Y ^ D.m) v) =
      D.restrictToY (chainCombination ϑ Ψ (fun x j ↦ t j (D.translateDatum x j)) D.m v) := by
    simp +contextual [restrictedChain, Finsupp.sum, h_chain]
  obtain ⟨-, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
  have hv_gauge : GaugeLe 1 1 v.val := hv.2
  rw [h_comb]
  refine GaugeLe.restrictToY D hp_N ?_
  exact H.gaugeLe_chain hQ t (fun j x hx a b hb ↦ t_comm j x hx a b (D.isLevel_levelX.le hb)) 1
    (fun x hx j hj ↦ t_raises j x hx hj) hv_gauge

end New.Data

end GrhPort1

-- New.UpperBound.Divisibility.LocalDivisibility
section GrhPort2

/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes it uses the bound of
`New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` for the elementary divisors of the
normalised Hecke operators `New.Data.IsMarked.scaledHeckeOperator`.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. For an exceptional prime `p < x₁`, a *full mark* is a choice `Λ` of one prime from each
conjugate pair induced by the a-places; the places *inducing* `Λ` are those that induce a prime of
`Λ`, the *odd* places those that induce the conjugate of one.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`: at a non-split prime `p < x₁`
  the bounds for single lifts add up to the gain, less the loss and `m` times the collision sum.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark`: for a full mark Λ, the bound
  for `New.Data.restrictedChain` on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`: this power keeps the integral
  source forms and is onto modulo `p ^ j_p` up to a small colength.
* `New.Data.exists_colengthDvd_gaugeLe_compositeLift`: there is a module of source forms whose
  integral members have colength at most l in the integral source forms, with
  l ≤ allowedLoss(p) · dim (source forms), and on whose ramified members the composite lift of a
  chain datum has valuation at least gain(p) − allowedLoss(p).
* `New.Data.exists_err_gaugeLe_compositeLift`: the same bound for all primes p, on a submodule of
  the integral ramified source forms, with losses err(p) such that every finite sum ∑ err(p) log p
  is at most `New.Data.errorUnit`.

Notions from other files:
* `New.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `New.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `New.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: 2·loss(p) for a non-split prime p < x₁ (`New.Data.loss`); otherwise 2mfb
  if p = N, and 0 if not.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open Module Finset Submodule Real

namespace New.GaugeLe

/-! ## Gauge bounds under sums, scalars and larger exponents -/

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {d : Gf E n}

/-- Gauge bounds can be weakened. If the `p`-adic gauge of every value `φ g` of a form, taken at
`g * d` for a fixed adelic point `d` (`New.GaugeLe`), is at most `p ^ r`, then it is at most
`p ^ r'` for every `r' ≥ r`. -/
lemma rpow_mono {r r' : ℝ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d (p ^ r) φ) (hr : r ≤ r') :
    GaugeLe d (p ^ r') φ :=
  fun g ↦ (hφ g).trans (rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) hr)

/-- The `p`-adic gauge is ultrametric. If, for a fixed adelic point `d` and every `g`, the gauges of
the values of two forms at `g`, taken at `g * d` (`New.GaugeLe`), are at most `c`, then the same
holds for the sum of the two forms. -/
lemma add {c : ℝ} {φ ψ : AlgForm (E := E) n κ e} (hφ : GaugeLe d c φ) (hψ : GaugeLe d c ψ) :
    GaugeLe d c (φ + ψ) := fun g ↦ by
  simpa [weylGauge, Matrix.mulVec_add] using
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hφ g) (hψ g))

/-- Let `c` bound, for a fixed adelic point `d` and every `g`, the `p`-adic gauge of the value `φ g`
at `g * d` (`New.GaugeLe`). Then the values of `a • φ` are bounded in the same sense by `c` times
the `p`-adic absolute value of the complex number `a`. -/
lemma smul {c : ℝ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d c φ) (a : ℂ) :
    GaugeLe d (‖ιₚ a‖ * c) (a • φ) := fun g ↦ by
  rw [Submodule.coe_smul, Pi.smul_apply, weylGauge_smul]
  exact mul_le_mul_of_nonneg_left (hφ g) (norm_nonneg _)

/-- Let `p ^ r` bound, for a fixed adelic point `d` and every `g`, the `p`-adic gauge of the value
`φ g` at `g * d` (`New.GaugeLe`), and let `β` be an integer with `β ≤ -r`. Then `p ^ (-β) • φ` has
these gauges at most `1`. -/
lemma zpow_neg_smul {r : ℝ} {β : ℤ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d (p ^ r) φ)
    (hβ : β ≤ -r) : GaugeLe d 1 ((p : ℂ) ^ (-β) • φ) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  have h_norm : ‖ιₚ ((p : ℂ) ^ (-β))‖ = p ^ (β : ℝ) := by simp [norm_p_eq_inv]
  have h_smul : GaugeLe d (p ^ (β + r)) ((p : ℂ) ^ (-β) • φ) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact hφ.smul _
  simpa using h_smul.rpow_mono (r' := 0) (by linarith)

end New.GaugeLe

namespace New.Data

section FixedPrime

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-! ## The valuation of the chains of lifts of a weak chain datum -/

variable {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples `x` of translations. The datum `translateDatum x j` of the `j`-th
theta lift is the normalised vacuum vector translated by `x j`. That it lies in
`raises 1 1 (p ^ r j)` says that this lift, with both gauges based at the identity, multiplies
`p`-adic gauges by at most `p ^ r j`. Suppose this holds for every `x` in the support of `Ψ`, that
`p ≠ D.N`, and that `p` is prime to `ϑ.normQ`, the product of the norms of the places in the set Q
of `ϑ`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `D.m` lifts,
sends an integral source form to a form of gauge at most `p ^ ∑ j < D.m, r j`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_of_mem_raises (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) {r : ℕ → ℝ}
    (h_raises : ∀ x ∈ Ψ.support, ∀ j : ℕ,
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ r j))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, r j) (restrictedChain ϑ Ψ v) := by
  exact GaugeLe.restrictToY D hN (hΨ.gaugeLe_chain hQ (t := 1) (by simp) (d := 1)
    (fun x hx j _ ↦ h_raises x hx j) hv.2)

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples of translations. Let `p` be a prime prime to the norm of the level
of `ϑ` and different from the level `N` and from `d`, the prime parameter that defines the quadratic
character `χ_K`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `m`
theta lifts, sends an integral source form `v` to an integral form: in `GaugeLe 1 1`, the first `1`
is the base point, the second the bound on the `p`-adic gauge. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_one (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) (hN : p ≠ D.N) (hd : p ≠ P.d) :
    GaugeLe 1 1 (restrictedChain ϑ Ψ v) := by
  -- The data are standard for `δ = piMBar` and the scale is `star δ`, so each lift multiplies
  -- gauges by at most a power of `‖ιₚ d‖⁻¹ = 1`.
  have h_norm_d : ‖(P.d : PadicComplex p)‖ = 1 :=
    ((p.coprime_primes hp.1 P.d_prime).2 hd).norm_natCast_eq_one _
  have h_ratio : ‖ιₚ (star (D.piMBar : ℂ))‖ / ‖ιₚ (star (D.piMBar : ℂ) * P.d)‖ = 1 := by
    simp [h_norm_d]
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (0 : ℝ)) := by
    have h_standard : D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1
        ((‖ιₚ (star (D.piMBar : ℂ))‖ / ‖ιₚ (star (D.piMBar : ℂ) * P.d)‖) ^
          boxes D.columnCount (Fintype.card (D.X (j + 1)))) :=
      P.mem_raises_of_standardData (c := star D.piMBar) D.piMBar_ne_zero
        (hΨ.translateDatum_mem_standardData hQ hN hx j (.inl rfl))
    rwa [h_ratio, one_pow, ← rpow_zero p] at h_standard
  have h_chain : GaugeLe 1 (p ^ ∑ _j ∈ range D.m, (0 : ℝ)) (restrictedChain ϑ Ψ v) :=
    hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hN h_raises hv
  simpa using h_chain

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v`, the
image under the combination `restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at
least `gain p - loss p - m * collisionSum p ∅`.

Here `gain p` is the divisibility asked of the chain at `p` and `loss p = f a (log b)² / p`, times
`m` if `p ≡ ±1` modulo `m`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.m * D.collisionSum p ∅ + D.loss p - D.gain p)) (restrictedChain ϑ Ψ v) := by
  obtain ⟨hp_M, hp_N, -⟩ := hp_small.not_dvd_M_mul_N
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  -- As `p` does not divide `D.M`, the product of the two level primes, the data are standard for
  -- every `δ`, so lift `j` raises valuations by `divisibilityBound p j ∅`.
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) :=
    D.mem_raises_neg_divisibilityBound hp_small.2 ϑ
      (hΨ.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M))
  have h_lift (j : ℕ) (hj : j ∈ range D.m) :
      -D.divisibilityBound p j ∅ ≤ D.collisionSum p ∅ + (D.loss p - D.gain p) / D.m := by
    have h_bound : D.gain p / D.m - D.collisionSum p ∅ - D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
        D.divisibilityBound p j ∅ := by
      simpa [Finset.inter_empty] using le_divisibilityBound (mem_range.1 hj) hp_small ∅
    have h_loss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [sub_div]
    linarith
  refine (hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hp_N h_raises hv).rpow_mono ?_
  calc ∑ j ∈ range D.m, -D.divisibilityBound p j ∅
      ≤ ∑ _j ∈ range D.m, (D.collisionSum p ∅ + (D.loss p - D.gain p) / D.m) := sum_le_sum h_lift
    _ = D.m * D.collisionSum p ∅ + D.loss p - D.gain p := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field

/-- The crude bound. Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v` and
`j_p = D.collisionExponent p = ⌈2 m f a / p⌉`, the image of `p ^ j_p • v` under the combination
`restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least `gain p - loss p`. -/
lemma IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm} (hv : v ∈ D.integralSourceForms)
    (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.loss p - D.gain p))
      (restrictedChain ϑ Ψ ((p : ℂ) ^ D.collisionExponent p • v)) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  -- Every collision `(τ, e)` has `e ≥ 1`, so `j_p` pays for the collisions of all `m` lifts.
  have h_paid : D.m * D.collisionSum p ∅ ≤ D.collisionExponent p := by
    have h_sum : D.collisionSum p ∅ ≤ 2 * D.f * D.a / p ^ 1 :=
      collisionSum_le fun h_coll ↦ (mem_positivePartnerExponents.1 h_coll.1).1
    rw [collisionExponent]
    grw [h_sum, pow_one, ← Nat.le_ceil]
  have h_norm : ‖ιₚ ((p : ℂ) ^ D.collisionExponent p)‖ = p ^ (-D.collisionExponent p : ℝ) := by
    simp [norm_p_eq_inv, rpow_neg]
  have h_gauge :
      GaugeLe 1 (p ^ (-D.collisionExponent p + (D.m * D.collisionSum p ∅ + D.loss p - D.gain p)))
        ((p : ℂ) ^ D.collisionExponent p • restrictedChain ϑ Ψ v) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact (hΨ.gaugeLe_restrictedChain_collisionSum hQ hv hp_small).smul _
  rw [map_smul]
  exact h_gauge.rpow_mono (by linarith)

/-- **Valuation.** Let `Ψ` be a weak chain datum for the twist `ϑ` (`New.Data.IsWeakChainDatum`) and
let `p` be prime to the norm of the level of `ϑ`. Let `Λ` be a full mark: a set of primes above `p`,
disjoint from its conjugate and induced by a-places, that contains the prime of each a-place or its
conjugate, where `p < x₁` is exceptional and non-split. Let `Y` be the product over `l ∈ Λ` of
`scaledHeckeOperator l`, the Hecke operator at `l` of index `D.ceilLogLifts p` scaled by
`p ^ heckeScalingExponent l`.

For an integral source form `v`, the image of `(Y ^ m) v` under the combination
`restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least `gain p - 2 * loss p`,
that is, `p`-adic gauge at most `p ^ (2 * loss p - gain p)`. Here `gain p` is the divisibility asked
of the chain and `loss p = f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hΛ : D.IsFullMark Λ) :
    GaugeLe 1 (p ^ (2 * D.loss p - D.gain p))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  -- No collision is left. The surplus `a / x₁` at each a-place inducing a prime of `Λ`, with
  -- `loss p / m`, pays for the low columns (`lowColumns`) and for the powers
  -- `p ^ transferExponent p`.
  have h_lift (j : ℕ) (hj : j ∈ range D.m) :
      #Λ * D.transferExponent p + liftLoss Λ j ≤ (2 * D.loss p - D.gain p) / D.m := by
    have h_bound : D.gain p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.divisibilityBound p j (placesInducing Λ) := by
      have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [hΛ.isExceptional.chiK_eq_neg_one])
      simpa [hΛ.collisionSum_placesInducing_eq_zero, piPrimeValuation_of_ne h_ne] using
        le_divisibilityBound (mem_range.1 hj) hΛ.isSmallNonsplit (placesInducing Λ)
    have h_low : #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
          D.lowColumns j σ ≤
        D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) :=
      hΛ.card_mul_transferExponent_add_sum_lowColumns_le (mem_range.1 hj)
    have h_loss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [liftLoss, sub_div, mul_div_assoc]
    linarith
  refine (hΨ.gaugeLe_scaledHeckeOperator_pow hQ hΛ.toIsMarked hv).rpow_mono ?_
  calc ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j)
      ≤ ∑ _j ∈ range D.m, (2 * D.loss p - D.gain p) / D.m := sum_le_sum h_lift
    _ = 2 * D.loss p - D.gain p := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']

/-! ## The index of the image of the scaled Hecke operators -/

/-- Let `Λ` be a marked set of primes of `E` above the exceptional non-split prime `p < x₁`: it is
disjoint from its conjugate and each of its primes is induced by an a-place. Let
`A_l = heckeScalingExponent l`, which is `a` times the number of a-places that induce `l`,
`j_p = collisionExponent p = ⌈2 m f a / p⌉`, `m` the number of lifts and `f` the number of infinite
places of `E`. Then `m` times the sum over `l ∈ Λ` of `12 A_l / (m p) + j_p / (m ^ 2 f)`, the
colength exponent per dimension of the scaled Hecke operator at `l`, is at most `loss p`, which is
`f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
lemma IsMarked.mul_sum_heckeScalingExponent_le_loss (hΛ : D.IsMarked Λ) :
    D.m * ∑ l ∈ Λ, (12 * D.heckeScalingExponent l / (D.m * p) +
      1 / (D.m ^ 2 * D.f) * D.collisionExponent p : ℝ) ≤ D.loss p := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  -- Each a-place induces one prime, so the `A_l` add up to at most `a f`.
  have h_sum : ∑ l ∈ Λ, heckeScalingExponent l ≤ D.a * D.f :=
    (sum_heckeScalingExponent Λ).trans_le (Nat.mul_le_mul_left _ (card_le_univ _))
  have h_exponent : (D.collisionExponent p : ℝ) ≤ 2 * D.m * D.f * D.a / p + 1 := by
    rw [collisionExponent]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)
  have h_size : (14 * D.f * D.a + p / D.m : ℝ) ≤ D.f * D.logB ^ 2 * D.a := by
    -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
    have hp_size : D.HasLogUpper p D.logX₁ :=
      D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
    exact D.le_of_hasLogBound
  calc D.m * ∑ l ∈ Λ, (12 * D.heckeScalingExponent l / (D.m * p) +
          1 / (D.m ^ 2 * D.f) * D.collisionExponent p : ℝ)
      = D.m * (12 * (∑ l ∈ Λ, heckeScalingExponent l : ℕ) / (D.m * p) +
          #Λ * (1 / (D.m ^ 2 * D.f) * D.collisionExponent p)) := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_sum]
    _ ≤ D.m * (12 * (D.a * D.f : ℕ) / (D.m * p) +
          D.f * (1 / (D.m ^ 2 * D.f) * (2 * D.m * D.f * D.a / p + 1))) := by
        gcongr
        exact hΛ.card_le
    _ = (14 * D.f * D.a + p / D.m) / p := by
        push_cast
        field
    _ ≤ D.f * D.logB ^ 2 * D.a / p := div_le_div_of_nonneg_right h_size hp_pos.le
    _ ≤ D.loss p := (mul_div_assoc _ _ _).trans_le (D.le_loss p)

/-- **Colength.** Let `Λ` be a marked set of primes above the exceptional non-split prime `p < x₁`,
`Y` the product over `l ∈ Λ` of the Hecke operators at `l` scaled by `p ^ heckeScalingExponent l`,
and `M` the module of integral source forms. Then `Y ^ m`, with `m` the number of lifts, keeps `M`,
and the index of `Y ^ m M + p ^ j_p M` in `M` divides `p ^ c` for some natural number
`c ≤ loss p * dim (source forms)`. -/
theorem IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
        (D.loss p * finrank ℂ D.SourceForm) := by
  -- Exponents add under products, and `Y ^ m` is the product over `m` copies of `Λ`.
  let L : List Λ := (List.replicate D.m Λ.attach.toList).flatten
  let cost (l : FinPlace D.E) : ℝ :=
    12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * D.collisionExponent p
  have h_onto : IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
      (L.map hΛ.scaledHeckeOperator).prod (L.map fun l : Λ ↦ cost l * finrank ℂ D.SourceForm).sum :=
    IsOntoUpToColength.prod L fun l _ ↦ hΛ.isOntoUpToColength_scaledHeckeOperator
      (D.collisionExponent p) l.2
  have h_prod :
      (L.map hΛ.scaledHeckeOperator).prod = (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^
        D.m := by
    simp [L]
  have h_cost : (L.map fun l : Λ ↦ cost l * finrank ℂ D.SourceForm).sum =
      (D.m * ∑ l ∈ Λ, cost l) * finrank ℂ D.SourceForm := by
    rw [← Λ.sum_attach, mul_assoc, sum_mul, ← sum_map_toList]
    simp [L, List.sum_flatten]
  rw [h_prod, h_cost] at h_onto
  obtain ⟨h_stable, c, hc, h_index⟩ := h_onto
  exact ⟨h_stable, c, hc.trans
    (mul_le_mul_of_nonneg_right hΛ.mul_sum_heckeScalingExponent_le_loss (Nat.cast_nonneg _)),
      h_index⟩

omit [PadicPlace p] in
/-- A prime `p` lies in `D.smallNonsplitPrimes` if and only if `p < x₁` and `χ_K(p) ≠ 1`. -/
lemma mem_smallNonsplitPrimes_iff_isSmallNonsplit :
    p ∈ D.smallNonsplitPrimes ↔ D.IsSmallNonsplit p := by
  simp [Nat.lt_ceil, hp.1]

omit [PadicPlace p] in
/-- A prime `p` outside `D.smallNonsplitPrimes` splits in `K`, that is `χ_K(p) = 1`, or is at least
`x₁`. -/
lemma chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes (h_notMem : p ∉ D.smallNonsplitPrimes) :
    chiK P.d p = 1 ∨ D.x₁ ≤ p := by
  rwa [mem_smallNonsplitPrimes_iff_isSmallNonsplit, not_and_or, not_lt, not_ne_iff, or_comm]
    at h_notMem

open scoped Pointwise in
/-- Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. Let
`Λ` be a full mark: a set of primes above the exceptional non-split prime `p < x₁`, disjoint from
its conjugate and induced by a-places, that contains the prime of each a-place or its conjugate. Let
`Y` be the product over `l ∈ Λ` of the Hecke operators at `l` scaled by
`p ^ heckeScalingExponent l`, `M` the module of integral source forms over the ring `embValRing` of
complex numbers that are `p`-integral under `ιₚ`, and `j_p = collisionExponent p = ⌈2 m f a / p⌉`.

The composite lift passes a source form through `m` theta lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to `Y_m`. For a source form in `Y ^ m M + p ^ j_p M` it has
valuation at least `gain p - 2 * loss p`. -/
lemma IsChainDatum.gaugeLe_compositeLift_of_isFullMark (hΨ : IsChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsFullMark Λ) {φ : D.SourceForm}
    (hφ : φ ∈ D.integralSourceForms.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
      (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms) :
    GaugeLe 1 (p ^ (2 * D.loss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  have h_loss : 0 ≤ D.loss p := le_trans (by positivity) (D.le_loss p)
  obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
    hΨ.exists_isWeakChainDatum_compositeLift_eq
  obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u ∈ D.integralSourceForms, ∃ v ∈ D.integralSourceForms,
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) u +
        (p : ℂ) ^ D.collisionExponent p • v = φ := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h_sum⟩ := mem_sup.1 hφ
    exact ⟨u, hu, v, hv, h_sum⟩
  rw [h_eq, map_add]
  exact (hΨ'.gaugeLe_restrictedChain_of_isFullMark hQ hu hΛ).add
    ((hΨ'.gaugeLe_pow_collisionExponent_smul hQ hv hΛ.isSmallNonsplit).rpow_mono (by linarith))

end FixedPrime

/-- The divisibility at one prime. There are a natural number `l ≤ allowedLoss p * dim`, where `dim`
is the dimension of the space of source forms, and a module `S` of source forms whose integral
members have index dividing `p ^ l` in the integral source forms (`New.ColengthDvd`), such that for
every twist `ϑ` of level prime to `p` and every chain datum `Ψ` (`New.Data.IsChainDatum`) the
composite lift of a ramified source form in `S` has valuation at least `gain p - allowedLoss p`. -/
theorem exists_colengthDvd_gaugeLe_compositeLift {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
      l ≤ D.allowedLoss p * finrank ℂ D.SourceForm ∧
      ColengthDvd D.integralSourceForms S (p ^ l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S, φ ∈ D.ramifiedSourceForms →
          GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  -- There are four cases: `p ≠ N` split or at least `x₁`; `p < x₁` non-split and not exceptional;
  -- `p < x₁` exceptional; and `p = N`. Away from `N`, a chain datum expands into a weak chain
  -- datum.
  have h_loss : 0 ≤ D.loss p := le_trans (by positivity) (D.le_loss p)
  have h_cases : (p ∉ D.smallNonsplitPrimes ∧ p ≠ D.N) ∨
    (p ∈ D.smallNonsplitPrimes ∧ ¬D.IsExceptional p) ∨
      (p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p) ∨ (p ∉ D.smallNonsplitPrimes ∧ p = D.N) := by
    tauto
  obtain ⟨h_mem, hN⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, hN⟩ := h_cases
  · -- `p ≠ N` is split or at least `x₁`, so it differs from `d` and has no gain.
    rw [allowedLoss, ite_eq_right h_mem, ite_eq_right hN]
    have hd : p ≠ P.d := by
      rintro rfl
      exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
        ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
    refine ⟨0, D.integralSourceForms, by simp, .of_le le_rfl, fun ϑ Ψ hΨ hQ φ hφ _ ↦ ?_⟩
    obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
        ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
      hΨ.exists_isWeakChainDatum_compositeLift_eq
    rw [h_eq, D.gain_eq_zero (chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_mem), sub_zero,
      rpow_zero]
    exact hΨ'.gaugeLe_restrictedChain_one hQ hφ hN hd
  · -- `p < x₁` is not exceptional: the loss pays for the collisions on all integral source forms.
    rw [allowedLoss, ite_eq_left h_mem]
    have h_nonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
    have h_paid : D.m * D.collisionSum p ∅ ≤ D.loss p :=
      mul_collisionSum_le_loss h_nonsplit h_exc
    refine ⟨0, D.integralSourceForms, mod_cast by positivity, .of_le le_rfl,
      fun ϑ Ψ hΨ hQ φ hφ _ ↦ ?_⟩
    obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
        ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
      hΨ.exists_isWeakChainDatum_compositeLift_eq
    rw [h_eq]
    exact (hΨ'.gaugeLe_restrictedChain_collisionSum hQ hφ h_nonsplit).rpow_mono (by linarith)
  · -- `p < x₁` is exceptional: for a full mark `Λ` with operator `Y`, the module is
    -- `Y ^ m M + p ^ j_p M`, where `M` is the module of integral source forms.
    rw [allowedLoss, ite_eq_left h_mem]
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (FinPlace D.E), D.IsFullMark Λ :=
      D.exists_isFullMark (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem).1 h_exc
    obtain ⟨-, l, hl, h_index⟩ : IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
        ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
          (D.loss p * finrank ℂ D.SourceForm) :=
      hΛ.isOntoUpToColength_prod_scaledHeckeOperator_pow
    have h_le : D.loss p * finrank ℂ D.SourceForm ≤ 2 * D.loss p * finrank ℂ D.SourceForm := by
      gcongr
      linarith
    exact ⟨l, _, hl.trans h_le, h_index, fun ϑ Ψ hΨ hQ φ hφ _ ↦
      hΨ.gaugeLe_compositeLift_of_isFullMark hQ hΛ hφ⟩
  · -- `p = N`: the module consists of the source forms in `upIntegralForms`, and `x₁ ≤ N` makes the
    -- gain zero.
    rw [allowedLoss, ite_eq_right h_mem, ite_eq_left hN]
    subst hN
    have h_size : 0 ≤ D.m * D.f * D.b := (HasLogBound.pos D).le
    obtain ⟨l, hl, h_index⟩ : ∃ l : ℕ, l ≤ D.m * D.f * D.b * finrank ℂ D.SourceForm ∧
        ColengthDvd (integralFormsAt D.SourceForm 1) D.upIntegralForms (D.N ^ l) :=
      D.exists_colengthDvd_upIntegralForms_pow
    have h_le :
        D.m * D.f * D.b * finrank ℂ D.SourceForm ≤ 2 * D.m * D.f * D.b * finrank ℂ
          D.SourceForm := by
      gcongr
      linarith
    refine ⟨l, D.upIntegralForms.comap (D.SourceForm.subtype.restrictScalars embValRing),
      hl.trans h_le, h_index.comap _ le_rfl fun _ _ ↦ mem_comap.2,
      fun ϑ Ψ hΨ _ φ hφ h_ram ↦ ?_⟩
    rw [D.gain_eq_zero (.inr D.le_of_hasLogBound), sub_zero]
    exact D.gaugeLe_compositeLift_at_N hΨ h_ram hφ

/-- **Divisibility of the composite lift.** There are real numbers `err p` with these properties.
* (a) Each `err p` is non-negative.
* (b) If `p ≠ N`, and `chiK d p = 1` (split primes) or `x₁ ≤ p`, then `err p = 0`.
* (c) Every finite sum `∑ err p * log p` is at most `errorUnit`.
* (d) For every prime `p` and every embedding `ιₚ` of `ℂ` in `ℂ_p`, the module of integral ramified
  source forms has a submodule `S`, over the ring `embValRing` of numbers that `ιₚ` sends to
  `p`-adic integers, of index dividing `p ^ l` for a natural number `l ≤ err p * dim`, such that the
  composite lift of every source form in `S` has valuation at least `gain p - err p`, for all twists
  `ϑ` of level prime to `p` and all chain data `Ψ`.

Here `dim` is the dimension of the space of source forms, `N` the level, `x₁` the second cut-off and
`chiK d` the quadratic character `χ_K` of the prime parameter `d`. -/
theorem exists_err_gaugeLe_compositeLift {P : Parameters} (D : Data P) :
    ∃ err : ℕ → ℝ,
      -- (a)
      (∀ p : ℕ, 0 ≤ err p) ∧
      -- (b)
      (∀ p : ℕ, p ≠ D.N → chiK P.d p = 1 ∨ D.x₁ ≤ p → err p = 0) ∧
      -- (c)
      (∀ U : Finset ℕ, ∑ p ∈ U, err p * log p ≤ D.errorUnit) ∧
      -- (d)
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
        l ≤ err p * finrank ℂ D.SourceForm ∧
        S ≤ D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing ∧
        ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
          (p ^ l) ∧
        ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
          ∀ φ ∈ S, GaugeLe 1 (p ^ (err p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  -- The errors are the allowed losses.
  refine ⟨D.allowedLoss, D.allowedLoss_nonneg, fun p hN h_cases ↦ ?_, D.sum_allowedLoss_mul_log_le,
    fun p _ _ ↦ ?_⟩
  · have h_notMem : p ∉ D.smallNonsplitPrimes := by
      simp only [mem_filter, mem_range, Nat.lt_ceil]
      exact fun ⟨hp_lt, _, hp_nonsplit⟩ ↦ h_cases.elim hp_nonsplit hp_lt.not_ge
    rw [allowedLoss, ite_eq_right h_notMem, ite_eq_right hN]
  · -- Intersect the module `S` found at `p` with the integral ramified source forms.
    obtain ⟨l, S, hl, h_index, h_gauge⟩ :=
      exists_colengthDvd_gaugeLe_compositeLift (D := D) (p := p)
    set M : Submodule embValRing D.SourceForm :=
      D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
    have h_index_inf : ColengthDvd M (M ⊓ S) (p ^ l) :=
      h_index.comap .id inf_le_left fun φ hφ_M hφ_S ↦ ⟨hφ_M, hφ_S⟩
    refine ⟨l, M ⊓ S, hl, inf_le_left, h_index_inf, ?_⟩
    rintro ϑ Ψ hΨ hQ φ ⟨⟨-, h_ram⟩, hφ_S⟩
    exact h_gauge ϑ Ψ hΨ hQ φ hφ_S h_ram

end New.Data

end GrhPort2

-- Lib.Weil.Periods.PointLattice
section GrhPort3

/-!
# The lattice of a finite point of a graded space

A finite point `x` of the unitary group of a hermitian space `V` gives a self-dual lattice
`New.Space.lattice` over `Ô`, spanned by the orthonormal frame `V.xFin * x`. A grading
(`New.Grading`) writes `V = X ⊕ X^⊥`, where `X^⊥` is spanned by the string. The lattice has an
intersection `Λ'⁻` with `X^⊥` (`New.Grading.latticeMinus`) and a projection `Λ'⁺` to `X^⊥`
(`New.Grading.latticePlus`); `Λ⁻` is the intersection for the point `1`.

* `New.Space.mem_lattice_iff_formFin`: the lattice of a point is self-dual.
* `New.Space.lattice_eq_iff`: two points have the same lattice if and only if they differ by an
  integral unitary matrix.
* `New.Grading.mem_latticeMinus_iff_formFin`, `New.Grading.mem_latticePlus_iff_formFin`: the
  intersection and the projection are dual to each other.
* `New.Grading.exists_lattice_inclXFin_mul_eq`: lattices of points with the same intersection with
  `X^⊥` are conjugate under the unitary group of `X`, assuming `[HasPrimitiveRoot5040 E]`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of the CM field `E` and their subring of integral adeles.
* `Gf E ι`, `stdLevel E ι`: the matrices `g` over `𝔸f E` with `gᴴ g = 1`, and those with integral
  entries.
* `Space E ι ε`: a Gram matrix `V.J` over `E` with a frame `V.xFin` over `𝔸f E` in which the form is
  standard; `V.ratCoordMatrixFin g` is the matrix `V.xFin * g * V.xFin⁻¹`.
* `Grading V N X s`: an identification `Y.indexEquiv` of the basis indices with `X ⊕ Fin s`, for
  which the form is standard on `X` and the string of `s` vectors is orthogonal to `X`.

## Relation to the literature

The results are known: duality of lattices, and Witt's theorem for unimodular hermitian lattices.
Sources: O'Meara, Introduction to Quadratic Forms; Jacobowitz, Hermitian forms over local fields
(1962).
-/

open Matrix Pointwise

noncomputable section

namespace New

section

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- An inclusion `c • A ≤ B` of lattices of finite adelic vectors can be checked on the vectors of
`A`. -/
lemma smul_le_iff_forall {c : 𝔸f E} {A B : Submodule (Ô E) (ι → 𝔸f E)} :
    c • A ≤ B ↔ ∀ y ∈ A, c • y ∈ B :=
  Submodule.map_le_iff_le_comap

/-- A matrix `P` over the finite adeles with a left inverse (`HasLeftInv P`) is primitive (integral
with an integral left inverse) if, for every vector `c`, the vector `P c` is integral if and only
if `c` is. -/
lemma isPrimitiveMatrix_of_mulVec_mem_iff {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : Matrix ι κ (𝔸f E)} (h_inv : HasLeftInv P)
    (h_int : ∀ c : κ → 𝔸f E, (∀ i : ι, (P *ᵥ c) i ∈ Ô E) ↔ ∀ j : κ, c j ∈ Ô E) :
    IsPrimitiveMatrix (Ô E) P := by
  -- Some invertible `b` makes `P * b` primitive, with left inverse `L`. Then `b` is integral.
  obtain ⟨b, -, hPb_int : IsIntMatrix (Ô E) (P * b.val), L, hL_int : IsIntMatrix (Ô E) L,
    hLb : L * (P * b.val) = 1⟩ := isValuationPair_Ô.exists_isPrimitiveMatrix_mul h_inv
  have hP : IsIntMatrix (Ô E) P :=
    fun i j ↦ by simpa using (h_int (Pi.single j 1)).2 (single_mem_intVectors j) i
  have hb : IsIntMatrix (Ô E) b.val := fun i j ↦ by
    have h_col : ∀ k : ι, (P *ᵥ b.val.col j) k ∈ Ô E := fun k ↦ by
      simpa [mulVec, dotProduct, Matrix.mul_apply] using hPb_int k j
    exact (h_int (b.val.col j)).1 h_col i
  refine ⟨hP, b.val * L, hb.mul hL_int, ?_⟩
  calc b.val * L * P = b.val * (L * (P * b.val)) * b⁻¹.val := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hLb, Matrix.mul_one, Units.mul_inv]

namespace Space

variable {ε : ι → ℤˣ} (V : Space E ι ε)

/-- The lattice of a finite point `x`, in rational coordinates: the vectors whose coordinates in
the frame `V.xFin * x` are integral. -/
def lattice (x : Gf E ι) : Submodule (Ô E) (ι → 𝔸f E) :=
  preimageLattice (Ô E) (V.xFin * x.val)⁻¹.val

/-- The hermitian form of `V` on finite adelic vectors, conjugate linear in the first variable. -/
def formFin (y z : ι → 𝔸f E) : 𝔸f E := star y ⬝ᵥ V.J.map (algebraMap E (𝔸f E)) *ᵥ z

variable {V} {x x' g : Gf E ι} {y z : ι → 𝔸f E}

lemma mem_lattice : y ∈ V.lattice x ↔ ∀ i : ι, ((V.xFin * x.val)⁻¹.val *ᵥ y) i ∈ Ô E := Iff.rfl

/-- The lattice of `x` consists of the images of the integral vectors in the frame
`V.xFin * x`. -/
lemma mulVec_mem_lattice : (V.xFin * x.val).val *ᵥ y ∈ V.lattice x ↔ ∀ i : ι, y i ∈ Ô E := by
  rw [mem_lattice, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- For a finite point `x`, the frame `V.xFin * x` is orthonormal for the form of `V`. -/
lemma gram_xFin_mul_eq_one (x : Gf E ι) :
    (V.xFin * x.val).valᴴ * V.J.map (algebraMap E (𝔸f E)) * (V.xFin * x.val).val = 1 :=
  gram_mul_of_gram_eq V.gram_xFin x.2

/-- The Gram matrix of `V` is `g⁻¹ᴴ g⁻¹` for the orthonormal frame `g = V.xFin * x`. -/
lemma gram_frame_inv (x : Gf E ι) :
    (V.xFin * x.val)⁻¹.valᴴ * (V.xFin * x.val)⁻¹.val = V.J.map (algebraMap E (𝔸f E)) := by
  simpa only [mul_one] using gram_inv_of_gram_eq (gram_xFin_mul_eq_one x)

/-- For a finite point `x`, the form of `V` is the standard form in the coordinates of the frame
`V.xFin * x`. -/
lemma formFin_eq_dotProduct (x : Gf E ι) (y z : ι → 𝔸f E) :
    V.formFin y z = star ((V.xFin * x.val)⁻¹.val *ᵥ y) ⬝ᵥ (V.xFin * x.val)⁻¹.val *ᵥ z := by
  rw [formFin, ← gram_frame_inv x, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- The form of `V` on finite adelic vectors is hermitian. -/
lemma star_formFin (y z : ι → 𝔸f E) : star (V.formFin y z) = V.formFin z y := by
  rw [formFin_eq_dotProduct 1, formFin_eq_dotProduct 1, ← star_dotProduct]

/-- A scalar moves from the second argument of the form of `V` to the first with a conjugation. -/
lemma formFin_star_smul (c : 𝔸f E) (y z : ι → 𝔸f E) :
    V.formFin y (star c • z) = V.formFin (c • y) z := by
  simp only [formFin, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]

/-- The lattice of a point is its own dual: `z` lies in it if and only if its products with all
vectors of the lattice are integral. -/
lemma mem_lattice_iff_formFin : z ∈ V.lattice x ↔ ∀ y ∈ V.lattice x, V.formFin y z ∈ Ô E := by
  simp only [formFin_eq_dotProduct x]
  refine ⟨fun hz y hy ↦ ?_, fun h ↦ mem_lattice.2 fun i ↦ ?_⟩
  · exact sum_mem fun i _ ↦ mul_mem (star_mem_Ô (mem_lattice.1 hy i)) (mem_lattice.1 hz i)
  · -- The coordinate `i` of `z` is its pairing with the column `i` of the frame.
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.star_single, star_one,
      single_one_dotProduct] using h _ (mulVec_mem_lattice.2 (single_mem_intVectors i))

/-- The point `g`, acting in rational coordinates, carries the lattice of `x` onto that of
`g x`. -/
lemma mulVec_mem_lattice_mul :
    V.ratCoordMatrixFin g *ᵥ y ∈ V.lattice (g * x) ↔ y ∈ V.lattice x := by
  have h_coord : (V.xFin * (g * x).val)⁻¹ * (V.xFin * g.val * V.xFin⁻¹) = (V.xFin * x.val)⁻¹ := by
    simp [Gf.coe_mul, mul_assoc]
  simp only [mem_lattice, mulVec_mulVec, ratCoordMatrixFin, ← Units.val_mul, h_coord]

/-- The lattice of `x'` is contained in that of `x` if and only if the change of frame `x⁻¹ * x'`
is integral, that is, lies in `stdLevel E ι`. -/
lemma lattice_le_iff : V.lattice x' ≤ V.lattice x ↔ x⁻¹ * x' ∈ stdLevel E ι := by
  have h_frame : (V.xFin * x.val)⁻¹ = (x⁻¹ * x').val * (V.xFin * x'.val)⁻¹ := by
    simp [Gf.coe_mul, Gf.coe_inv, mul_assoc]
  refine ⟨fun h ↦ mem_stdLevel.2 fun i j ↦ ?_, fun h y hy ↦ ?_⟩
  · -- The column `j` of the frame of `x'` lies in the lattice of `x`.
    have h_column : (V.xFin * x'.val).val *ᵥ Pi.single j 1 ∈ V.lattice x :=
      h (mulVec_mem_lattice.2 (single_mem_intVectors j))
    rw [mem_lattice, mulVec_mulVec, ← Units.val_mul, h_frame, inv_mul_cancel_right,
      mulVec_single_one] at h_column
    exact h_column i
  · rw [mem_lattice, h_frame, Units.val_mul, ← mulVec_mulVec]
    exact IsIntMatrix.mulVec (mem_stdLevel.1 h) hy

/-- Two points have the same lattice if and only if they differ by an integral unitary matrix. -/
lemma lattice_eq_iff : V.lattice x = V.lattice x' ↔ x⁻¹ * x' ∈ stdLevel E ι := by
  refine ⟨fun h ↦ lattice_le_iff.1 h.ge, fun h ↦ le_antisymm ?_ (lattice_le_iff.2 h)⟩
  simpa [lattice_le_iff] using inv_mem h

/-- The conjugate `x⁻¹ g x` lies in the group `stdLevel E ι` of integral unitary matrices if and
only if `g`, acting through its matrix `V.ratCoordMatrixFin g` in rational coordinates, maps the
lattice of `x` into itself. -/
lemma conj_mem_stdLevel_iff :
    x⁻¹ * (g * x) ∈ stdLevel E ι ↔ ∀ y ∈ V.lattice x, V.ratCoordMatrixFin g *ᵥ y ∈ V.lattice x := by
  rw [← lattice_le_iff (V := V)]
  refine ⟨fun h y hy ↦ h (mulVec_mem_lattice_mul.2 hy), fun h z hz ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, V.ratCoordMatrixFin g *ᵥ y = z :=
    ⟨V.ratCoordMatrixFin g⁻¹ *ᵥ z, by simp [ratCoordMatrixFin, Gf.coe_inv, mul_assoc]⟩
  exact h y (mulVec_mem_lattice_mul.1 hz)

/-- The matrix of a finite point `g` in rational coordinates preserves the Gram matrix of `V`. -/
lemma ratCoordMatrixFin_isometry (g : Gf E ι) :
    (V.ratCoordMatrixFin g)ᴴ * V.J.map (algebraMap E (𝔸f E)) * V.ratCoordMatrixFin g =
      V.J.map (algebraMap E (𝔸f E)) :=
  -- By definition this matrix is `(V.xFin * g) * V.xFin⁻¹`.
  gram_mul_of_gram_eq (x := V.xFin * g.val) (gram_xFin_mul_eq_one g)
    (gram_inv_of_gram_eq V.gram_xFin)

end Space

end

namespace Grading

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- The projection to the span of the basis vectors `i` of grade `d`, that is, with
`Y.gradeOf i = d`, where `Y.gradeOf` is the integer grade that the grading attaches to each
index. -/
def gradeProj (d : ℤ) : (ι → 𝔸f E) →ₗ[𝔸f E] ι → 𝔸f E :=
  (diagonal fun i : ι ↦ if Y.gradeOf i = d then 1 else 0).mulVecLin

/-- The orthogonal projection to `X^⊥`, the span of the string. -/
def stringProj : (ι → 𝔸f E) →ₗ[𝔸f E] ι → 𝔸f E :=
  (diagonal fun i : ι ↦ if (Y.indexEquiv.symm i).isRight then 1 else 0).mulVecLin

/-- A lattice is graded if it contains, for each integer `d`, the part `Y.gradeProj d y` of grade
`d` of each of its vectors `y`. -/
def IsGraded (L : Submodule (Ô E) (ι → 𝔸f E)) : Prop := ∀ d : ℤ, ∀ y ∈ L, Y.gradeProj d y ∈ L

/-- The intersection `Λ'⁻` of the lattice of `x` with `X^⊥`. -/
def latticeMinus (x : Gf E ι) : Submodule (Ô E) (ι → 𝔸f E) :=
  V.lattice x ⊓ Y.stringProj.range.restrictScalars (Ô E)

/-- The projection `Λ'⁺` of the lattice of `x` to `X^⊥`. -/
def latticePlus (x : Gf E ι) : Submodule (Ô E) (ι → 𝔸f E) :=
  (V.lattice x).map (Y.stringProj.restrictScalars (Ô E))

/-- The bounds `q̄ ^ k Λ⁻ ⊆ Λ'⁻` and `q ^ k Λ'⁻ ⊆ Λ⁻`, where `Λ'⁻` and `Λ⁻` are the intersections
with `X^⊥` of the lattices of `x` and of `1`. -/
structure HasLatticeBounds (q : 𝔸f E) (k : ℕ) (x : Gf E ι) : Prop where
  /-- `q̄ ^ k Λ⁻ ⊆ Λ'⁻`. -/
  lower : star q ^ k • Y.latticeMinus 1 ≤ Y.latticeMinus x
  /-- `q ^ k Λ'⁻ ⊆ Λ⁻`. -/
  upper : q ^ k • Y.latticeMinus x ≤ Y.latticeMinus 1

/-- The orbit of `x` under the finite Bessel subgroup has a point whose lattice is graded and
satisfies the bounds `New.Grading.HasLatticeBounds`. -/
def HasBoundedOrbit (q : 𝔸f E) (k : ℕ) (x : Gf E ι) : Prop :=
  ∃ r ∈ Y.besselFin, Y.IsGraded (V.lattice (r * x)) ∧ Y.HasLatticeBounds q k (r * x)

/-- The finite part of the matrix `Y.stringMap Y'` (the second component of each of its entries),
acting on vectors: the map between two graded spaces that kills `X` and sends each string vector to
a multiple of the string vector with the same number. -/
def stringMapFin {X' ι' : Type} [Fintype ι'] [DecidableEq ι'] [DecidableEq X'] {ε' : ι' → ℤˣ}
    {s' : ℕ} {V' : Space E ι' ε'} (Y' : Grading V' N X' s') : (ι → 𝔸f E) →ₗ[𝔸f E] ι' → 𝔸f E :=
  ((Y.stringMap Y').map Prod.snd).mulVecLin

variable {Y} {x x' : Gf E ι} {y z : ι → 𝔸f E} {c : 𝔸f E}

lemma stringProj_apply_inl (y : ι → 𝔸f E) (a : X) :
    Y.stringProj y (Y.indexEquiv (.inl a)) = 0 := by
  simp [stringProj, mulVec_diagonal]

lemma stringProj_apply_inr (y : ι → 𝔸f E) (b : Fin s) :
    Y.stringProj y (Y.indexEquiv (.inr b)) = y (Y.indexEquiv (.inr b)) := by
  simp [stringProj, mulVec_diagonal]

/-- A vector is fixed by the projection to `X^⊥` if and only if its coordinates on `X` vanish. -/
lemma stringProj_eq_self_iff : Y.stringProj y = y ↔ ∀ a : X, y (Y.indexEquiv (.inl a)) = 0 := by
  simp [funext_iff, Y.indexEquiv.forall_congr_right.symm, stringProj_apply_inl,
    stringProj_apply_inr, eq_comm]

lemma stringProj_stringProj (y : ι → 𝔸f E) : Y.stringProj (Y.stringProj y) = Y.stringProj y :=
  stringProj_eq_self_iff.2 (stringProj_apply_inl y)

lemma mem_latticeMinus : y ∈ Y.latticeMinus x ↔ y ∈ V.lattice x ∧ Y.stringProj y = y := by
  simp only [latticeMinus, Submodule.mem_inf, Submodule.restrictScalars_mem, LinearMap.mem_range]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨y, h⟩⟩
  rintro ⟨z, rfl⟩
  exact stringProj_stringProj z

lemma mem_latticePlus : y ∈ Y.latticePlus x ↔ ∃ z ∈ V.lattice x, Y.stringProj z = y := Iff.rfl

lemma stringProj_eq_of_mem_latticePlus (hy : y ∈ Y.latticePlus x) : Y.stringProj y = y := by
  obtain ⟨z, -, rfl⟩ := mem_latticePlus.1 hy
  exact stringProj_stringProj z

/-- Multiples of vectors of the projection `Λ'⁺` lie in `X^⊥`. -/
lemma stringProj_smul_of_mem_latticePlus (hy : y ∈ Y.latticePlus x) :
    Y.stringProj (c • y) = c • y := by
  rw [map_smul, stringProj_eq_of_mem_latticePlus hy]

lemma latticeMinus_le_lattice : Y.latticeMinus x ≤ V.lattice x := inf_le_left

lemma latticeMinus_le_latticePlus : Y.latticeMinus x ≤ Y.latticePlus x :=
  fun y hy ↦ mem_latticePlus.2 ⟨y, mem_latticeMinus.1 hy⟩

variable [Fintype X]

/-- The projection to `X^⊥` is self-adjoint for the form of `V`. -/
lemma formFin_stringProj (y z : ι → 𝔸f E) :
    V.formFin (Y.stringProj y) z = V.formFin y (Y.stringProj z) := by
  -- The Gram matrix has no entries between `X` and the string.
  simp [Space.formFin, Y.gram_eq, gradedGram, dotProduct, mulVec, ← Y.indexEquiv.sum_comp,
    stringProj_apply_inl, stringProj_apply_inr, Finset.mul_sum]

/-- A vector `z` of `X^⊥` lies in the intersection `Λ'⁻` of the lattice of `x` with `X^⊥` if and
only if its products with the projection `Λ'⁺` of this lattice to `X^⊥` are integral. -/
lemma mem_latticeMinus_iff_formFin (hz : Y.stringProj z = z) :
    z ∈ Y.latticeMinus x ↔ ∀ y ∈ Y.latticePlus x, V.formFin y z ∈ Ô E := by
  rw [mem_latticeMinus, and_iff_left hz, Space.mem_lattice_iff_formFin]
  simp [mem_latticePlus, formFin_stringProj, hz]

/-- The form of `V` is nondegenerate on `X^⊥`: vectors with the same products against `X^⊥` have the
same projection to `X^⊥`. -/
lemma stringProj_eq_of_formFin_eq {z' : ι → 𝔸f E}
    (h_eq : ∀ y : ι → 𝔸f E, Y.stringProj y = y → V.formFin y z = V.formFin y z') :
    Y.stringProj z = Y.stringProj z' := by
  -- The Gram matrix is invertible, so it suffices to compare the images under it.
  refine mulVec_injective_of_isUnit (V.isUnit_J.map (algebraMap E (𝔸f E)).mapMatrix) (funext
    fun i ↦ ?_)
  have h_form : V.formFin (Pi.single i 1) (Y.stringProj z) =
      V.formFin (Pi.single i 1) (Y.stringProj z') := by
    rw [← formFin_stringProj, ← formFin_stringProj, h_eq _ (stringProj_stringProj _)]
  simpa [Space.formFin] using h_form

variable (Y x) in
omit [Fintype X] in
/-- The space `X^⊥` has a basis `B` that is primitive in the lattice of `x`: read in the frame
`V.xFin * x`, the matrix `B` is integral with an integral left inverse. -/
lemma exists_isPrimitiveMatrix_basis :
    ∃ B : Matrix ι (Fin s) (𝔸f E), IsPrimitiveMatrix (Ô E) ((V.xFin * x.val)⁻¹.val * B) ∧
      ∀ y : ι → 𝔸f E, Y.stringProj y = y ↔ ∃ c : Fin s → 𝔸f E, B *ᵥ c = y := by
  -- The string vectors form a basis `S`. Some invertible `b` makes the coordinates of `S * b` in
  -- the frame of `x` primitive.
  let S : Matrix ι (Fin s) (𝔸f E) := inclMatrix (𝔸f E) fun b ↦ Y.indexEquiv (.inr b)
  have h_left : Sᵀ * S = 1 := by
    ext1 a b
    simp [S, inclMatrix, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, eq_comm]
  have h_proj (y : ι → 𝔸f E) : Y.stringProj y = S *ᵥ Sᵀ *ᵥ y := by
    ext1 i
    obtain ⟨a | a, rfl⟩ := Y.indexEquiv.surjective i <;>
      simp [S, inclMatrix, mulVec, dotProduct, Matrix.one_apply, stringProj_apply_inl,
        stringProj_apply_inr]
  have h_inv : HasLeftInv ((V.xFin * x.val)⁻¹.val * S) :=
    ⟨Sᵀ * (V.xFin * x.val).val, by simpa [Matrix.mul_assoc] using h_left⟩
  obtain ⟨b, -, hb⟩ := isValuationPair_Ô.exists_isPrimitiveMatrix_mul h_inv
  refine ⟨S * b.val, by rwa [← Matrix.mul_assoc], fun y ↦ ?_⟩
  rw [h_proj, mulVec_mulVec]
  refine ⟨fun hy ↦ ⟨(b⁻¹.val * Sᵀ) *ᵥ y, ?_⟩, ?_⟩
  · simpa [Matrix.mul_assoc] using hy
  · rintro ⟨c, rfl⟩
    simp [← Matrix.mul_assoc, h_left, Matrix.mul_assoc S]

/-- A vector `z` of `X^⊥` lies in the projection `Λ'⁺` of the lattice of `x` to `X^⊥` if and only
if its products with the intersection `Λ'⁻` of this lattice with `X^⊥` are integral. -/
lemma mem_latticePlus_iff_formFin (hz : Y.stringProj z = z) :
    z ∈ Y.latticePlus x ↔ ∀ y ∈ Y.latticeMinus x, V.formFin y z ∈ Ô E := by
  refine ⟨fun hz_mem y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [← Space.star_formFin]
    exact star_mem_Ô ((mem_latticeMinus_iff_formFin (mem_latticeMinus.1 hy).right).1 hy z hz_mem)
  -- The products `t` of `z` with a primitive basis `B` of `X^⊥` are integral. An integral left
  -- inverse `L` of `g⁻¹ B`, for the frame `g` of `x`, gives a vector `w` of the lattice with
  -- the same products.
  obtain ⟨B, hB, hB_span : ∀ y : ι → 𝔸f E, Y.stringProj y = y ↔ ∃ c : Fin s → 𝔸f E, B *ᵥ c = y⟩ :=
    Y.exists_isPrimitiveMatrix_basis x
  set g : GL ι (𝔸f E) := V.xFin * x.val
  obtain ⟨hB_int : IsIntMatrix (Ô E) (g⁻¹.val * B), L, hL_int : IsIntMatrix (Ô E) L,
    hLB : L * (g⁻¹.val * B) = 1⟩ := hB
  let J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  have h_basis (c : Fin s → 𝔸f E) (w : ι → 𝔸f E) :
      V.formFin (B *ᵥ c) w = star c ⬝ᵥ (Bᴴ * J) *ᵥ w := by
    rw [Space.formFin, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  let t : Fin s → 𝔸f E := (Bᴴ * J) *ᵥ z
  have ht : t ∈ intVectors (Ô E) (Fin s) := fun j ↦ by
    have h_col : B *ᵥ Pi.single j 1 ∈ Y.latticeMinus x := by
      rw [mem_latticeMinus, Space.mem_lattice, mulVec_mulVec]
      exact ⟨hB_int.mulVec (single_mem_intVectors j), (hB_span _).2 ⟨Pi.single j 1, rfl⟩⟩
    simpa only [h_basis, Pi.star_single, star_one, single_one_dotProduct] using h _ h_col
  let w : ι → 𝔸f E := g.val *ᵥ Lᴴ *ᵥ t
  have hw : w ∈ V.lattice x := Space.mulVec_mem_lattice.2 (hL_int.conjTranspose.mulVec ht)
  have h_gram : g⁻¹.valᴴ * g⁻¹.val = J := Space.gram_frame_inv x
  have h_adj : Bᴴ * J * g.val * Lᴴ = 1 :=
    calc _ = Bᴴ * (g⁻¹.valᴴ * (g⁻¹.val * g.val * Lᴴ)) := by simp only [← h_gram, Matrix.mul_assoc]
      _ = (L * (g⁻¹.val * B))ᴴ := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hLB, conjTranspose_one]
  have h_products (y : ι → 𝔸f E) (hy : Y.stringProj y = y) : V.formFin y w = V.formFin y z := by
    obtain ⟨c, rfl⟩ := (hB_span y).1 hy
    rw [h_basis, h_basis, mulVec_mulVec, mulVec_mulVec, h_adj, one_mulVec]
  exact mem_latticePlus.2 ⟨w, hw, (stringProj_eq_of_formFin_eq h_products).trans hz⟩

/-- Let `Λ'⁻` and `Λ'⁺` be the intersection with `X^⊥` and the projection to `X^⊥` of the lattice
of `x`. If `c A ⊆ Λ'⁻`, then every vector of `c̄ Λ'⁺` has integral products with the vectors of
`A`. -/
lemma formFin_star_smul_mem {A : Submodule (Ô E) (ι → 𝔸f E)} (h_le : c • A ≤ Y.latticeMinus x)
    (hz : z ∈ Y.latticePlus x) : ∀ y ∈ A, V.formFin y (star c • z) ∈ Ô E := fun y hy ↦ by
  rw [Space.formFin_star_smul]
  exact (mem_latticePlus_iff_formFin (stringProj_eq_of_mem_latticePlus hz)).1 hz _
    (smul_le_iff_forall.1 h_le y hy)

/-- Let `Λ₁⁻`, `Λ₂⁻` be the intersections with `X^⊥` of the lattices of `x`, `x'`, and `Λ₁⁺`,
`Λ₂⁺` their projections to `X^⊥`. An inclusion `c Λ₁⁻ ⊆ Λ₂⁻` gives `c̄ Λ₂⁺ ⊆ Λ₁⁺` by duality. -/
lemma star_smul_latticePlus_le (h_le : c • Y.latticeMinus x ≤ Y.latticeMinus x') :
    star c • Y.latticePlus x' ≤ Y.latticePlus x :=
  smul_le_iff_forall.2 fun _ hz ↦ (mem_latticePlus_iff_formFin
    (stringProj_smul_of_mem_latticePlus hz)).2 (formFin_star_smul_mem h_le hz)

/-- Let `Λ'⁻` and `Λ'⁺` be the intersection with `X^⊥` and the projection to `X^⊥` of the lattice
of `x`. An inclusion `c Λ'⁺ ⊆ Λ'⁻` gives `c̄ Λ'⁺ ⊆ Λ'⁻` by duality. -/
lemma star_smul_latticePlus_le_latticeMinus (h_le : c • Y.latticePlus x ≤ Y.latticeMinus x) :
    star c • Y.latticePlus x ≤ Y.latticeMinus x :=
  smul_le_iff_forall.2 fun _ hz ↦ (mem_latticeMinus_iff_formFin
    (stringProj_smul_of_mem_latticePlus hz)).2 (formFin_star_smul_mem h_le hz)

/-- A finite point `g` whose matrix `V.ratCoordMatrixFin g` in rational coordinates fixes `X^⊥`
(the span of the string) pointwise is in the image of the embedding `Y.inclXFin` of the unitary
group of `X`. -/
lemma exists_inclXFin_eq_of_mulVec_eq {g : Gf E ι}
    (hg : ∀ y : ι → 𝔸f E, Y.stringProj y = y → V.ratCoordMatrixFin g *ᵥ y = y) :
    ∃ a : Gf E X, Y.inclXFin a = g := by
  -- The matrix `M` of `g` is an isometry and is the identity on `X^⊥`, so it is block diagonal
  -- with an isometry `A` of `X` in the first block.
  let M : Matrix ι ι (𝔸f E) := V.ratCoordMatrixFin g
  -- For `y` in `X^⊥` we have `⟨y, M z⟩ = ⟨M y, M z⟩ = ⟨y, z⟩`, so `M z - z` lies in `X`.
  have h_proj (z : ι → 𝔸f E) : Y.stringProj (M *ᵥ z) = Y.stringProj z := by
    refine stringProj_eq_of_formFin_eq fun y hy ↦ ?_
    calc V.formFin y (M *ᵥ z) = V.formFin (M *ᵥ y) (M *ᵥ z) := by rw [hg y hy]
      _ = V.formFin y z := by
        rw [Space.formFin, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          Space.ratCoordMatrixFin_isometry, Space.formFin]
  let A : Matrix X X (𝔸f E) := of fun a b ↦ M (Y.indexEquiv (.inl a)) (Y.indexEquiv (.inl b))
  have h_row (a : Fin s) (j : ι) :
      M (Y.indexEquiv (.inr a)) j = (1 : Matrix ι ι (𝔸f E)) (Y.indexEquiv (.inr a)) j := by
    simpa [stringProj_apply_inr, Matrix.one_apply, Pi.single_apply] using
      congrFun (h_proj (Pi.single j 1)) (Y.indexEquiv (.inr a))
  have h_col (i : ι) (b : Fin s) :
      M i (Y.indexEquiv (.inr b)) = (1 : Matrix ι ι (𝔸f E)) i (Y.indexEquiv (.inr b)) := by
    simpa [Matrix.one_apply, Pi.single_apply] using congrFun
      (hg (Pi.single (Y.indexEquiv (.inr b)) 1) (stringProj_eq_self_iff.2 (by simp))) i
  have h_blocks : M = gradedBlocks Y.indexEquiv Y.indexEquiv A 1 := by
    ext1 i j
    obtain ⟨i' | i', rfl⟩ := Y.indexEquiv.surjective i <;>
      obtain ⟨j' | j', rfl⟩ := Y.indexEquiv.surjective j <;> simp [A, h_row, h_col, Matrix.one_apply]
  have hA : Aᴴ * 1 * A = 1 := by
    have h_isom := Space.ratCoordMatrixFin_isometry (V := V) g
    rw [show V.ratCoordMatrixFin g = _ from h_blocks, Y.gram_eq] at h_isom
    -- Read off the block of `X`, on which the form is standard (the Gram matrix is `1`).
    simpa [gradedGram, ← submatrix_map, fromBlocks_map, submatrix_mul_equiv, fromBlocks_multiply,
      fromBlocks_conjTranspose] using
      congrArg (fun Z ↦ (Z.submatrix Y.indexEquiv Y.indexEquiv).toBlocks₁₁) h_isom
  let a : Gf E X := ⟨(Units.mkOfMulEqOne (Aᴴ * 1) A hA)⁻¹, hA⟩
  -- The points have the same matrix, and conjugation by `V.xFin` is injective.
  exact ⟨a, Subtype.ext (mul_left_cancel (mul_right_cancel (b := V.xFin⁻¹) (Units.ext
    ((Y.ratCoordMatrixFin_inclXFin a).trans h_blocks.symm))))⟩

/-- Assume that `E` contains a primitive root of unity of order 5040
(`[HasPrimitiveRoot5040 E]`). If the lattices of two points have the same intersection with
`X^⊥`, then some finite point `a` of the unitary group of `X`, embedded by `Y.inclXFin` in that of
`V`, carries one lattice to the other. -/
lemma exists_lattice_inclXFin_mul_eq [HasPrimitiveRoot5040 E]
    (h_minus : Y.latticeMinus x = Y.latticeMinus x') :
    ∃ a : Gf E X, V.lattice (Y.inclXFin a * x) = V.lattice x' := by
  -- A basis `B` of `X^⊥` that is primitive for `x` spans the common intersection, so it is
  -- primitive for `x'`. Witt's theorem over `Ô` gives `k` that carries the coordinates of `B` for
  -- `x` to those for `x'`, so `x' * k * x⁻¹` fixes `B`.
  obtain ⟨B, hB, hB_span⟩ := Y.exists_isPrimitiveMatrix_basis x
  let T (u : Gf E ι) : Matrix ι (Fin s) (𝔸f E) := (V.xFin * u.val)⁻¹.val * B
  have h_mem (u : Gf E ι) (c : Fin s → 𝔸f E) :
      B *ᵥ c ∈ Y.latticeMinus u ↔ ∀ i : ι, (T u *ᵥ c) i ∈ Ô E := by
    simp only [T, mem_latticeMinus, and_iff_left ((hB_span _).2 ⟨c, rfl⟩), Space.mem_lattice,
      mulVec_mulVec]
  have hB' : IsPrimitiveMatrix (Ô E) (T x') := by
    obtain ⟨hB_int, L, hL_int, hLB : L * T x = 1⟩ := hB
    have h_inv : HasLeftInv (T x') := ⟨L * (V.xFin * x.val)⁻¹.val * (V.xFin * x'.val).val,
      by simpa [T, Matrix.mul_assoc] using hLB⟩
    refine isPrimitiveMatrix_of_mulVec_mem_iff h_inv fun c ↦ ?_
    rw [← h_mem, ← h_minus, h_mem]
    exact ⟨fun hc j ↦ by simpa [hLB] using hL_int.mulVec hc j, hB_int.mulVec⟩
  have h_gram (u : Gf E ι) : (T u)ᴴ * T u = Bᴴ * V.J.map (algebraMap E (𝔸f E)) * B := by
    simp only [T, ← Space.gram_frame_inv u, conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨k, hk, hkB⟩ : ∃ k ∈ stdLevel E ι, k.val.val * T x = T x' :=
    witt_Ô hB hB' ((h_gram x).trans (h_gram x').symm)
  have h_fix : V.ratCoordMatrixFin (x' * k * x⁻¹) * B = B :=
    calc V.ratCoordMatrixFin (x' * k * x⁻¹) * B = (V.xFin * x'.val).val * (k.val.val * T x) := by
          simp [T, Space.ratCoordMatrixFin, Matrix.mul_assoc]
      _ = B := by rw [hkB, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Gf E X, Y.inclXFin a = x' * k * x⁻¹ := by
    refine exists_inclXFin_eq_of_mulVec_eq fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := (hB_span y).1 hy
    rw [mulVec_mulVec, h_fix]
  refine ⟨a, (Space.lattice_eq_iff.2 ?_).symm⟩
  rwa [ha, inv_mul_cancel_right, inv_mul_cancel_left]

end Grading

end New

end

end GrhPort3

-- Lib.Weil.Periods.LatticeBounds
section GrhPort4

/-!
# Finitely many orbits of lattices satisfy the bounds

Let `V` be a hermitian space presented as a part `X` plus a string of vectors. For a finite point
`x` let `Λ'⁻` be the intersection of its lattice with `X^⊥`, and `Λ⁻` the same for the point `1`.
The bounds are `q̄ ^ k Λ⁻ ⊆ Λ'⁻` and `q ^ k Λ'⁻ ⊆ Λ⁻`, for a finite adele `q` and a natural number
`k`.

* `New.Grading.finite_image_latticeMinus`: if `q` is invertible, finitely many `Λ'⁻` satisfy the
  bounds.
* `New.Grading.HasLatticeBounds.latticeMinus_componentOn`: under the bounds, `Λ'⁻` does not change
  when the components of `x` outside `Q ∪ Q̄` are replaced by `1`, for a set `Q` of places outside
  which `q` has valuation `1`.
* `New.Grading.exists_finite_representatives`: let `E` contain a primitive root of unity of order
  5040, let `q` be invertible and have valuation `1` outside `Q`. Among the double cosets under the
  finite Bessel subgroup and the stabiliser of the standard lattice, those with bounded orbit have
  finitely many representatives, supported on `Q ∪ Q̄`.

Notions from other files:
* `New.Grading`: an indexing of the basis of `V` by `X` and a string of vectors, with Gram matrix
  `1` on `X` and anti-diagonal on the string, which spans `X^⊥`; `stringProj` projects onto `X^⊥`.
  It gives each basis vector an integer grade; the part of a vector in a grade is its projection to
  the span of the basis vectors of that grade.
* `New.Space.lattice`: the lattice of a point `x`, the vectors with integral coordinates (entries in
  `Ô E`) in its frame, the columns of the matrix `V.xFin * x`, where `V.xFin` is the fixed
  invertible finite adelic matrix whose columns span the lattice of the point `1`.
* `New.idem`: the finite adele that is `1` at the places of a set and `0` at the others.
* `atPlace`: the component of a finite point at a place; `v`: the valuation of such a place.

## Relation to the literature

Known result: there are finitely many lattices between two given ones, and a lattice is determined
by its local components. Source: O'Meara, Introduction to Quadratic Forms, §81.
-/

open Matrix Pointwise Valued

noncomputable section

namespace New

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε}

namespace Space

/-- The lattice of a finite point is open: it is the preimage of the integral vectors under the
inverse of the matrix of its frame. -/
lemma isOpen_lattice (x : Gf E ι) : IsOpen (V.lattice x : Set (ι → 𝔸f E)) := by
  have h_preimage : (V.lattice x : Set (ι → 𝔸f E)) =
      (V.xFin * x.val)⁻¹.val.mulVec ⁻¹' {z | ∀ i, z i ∈ Ô E} := Set.ext fun y ↦ mem_lattice
  rw [h_preimage]
  exact (isOpen_intVectors isOpen_Ô).preimage (continuous_const.matrix_mulVec continuous_id)

/-- The lattice of a finite point is compact: it is the image of the integral vectors under the
matrix of its frame. -/
lemma isCompact_lattice (x : Gf E ι) : IsCompact (V.lattice x : Set (ι → 𝔸f E)) := by
  have h_image : (V.lattice x : Set (ι → 𝔸f E)) =
      (V.xFin * x.val).val.mulVec '' {z : ι → 𝔸f E | ∀ i : ι, z i ∈ Ô E} := by
    refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
    · exact ⟨_, mem_lattice.1 hy, by simp only [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
    · rintro ⟨z, hz, rfl⟩
      exact mulVec_mem_lattice.2 hz
  rw [h_image]
  exact (isCompact_pi_infinite fun _ ↦ isCompact_Ô).image
    (continuous_const.matrix_mulVec continuous_id)

variable {x x' : Gf E ι} {y : ι → 𝔸f E} {T : Set (FinPlace E)}

/-- The part `idem T • y` of `y` at the places of `T` lies in the lattice of `x` if and only if the
coordinates of `y` in the frame `V.xFin * x` of that lattice are integral at these places. -/
lemma idem_smul_mem_lattice : idem T • y ∈ V.lattice x ↔
    ∀ i : ι, ∀ w ∈ T, v (((V.xFin * x.val)⁻¹.val *ᵥ y) i w) ≤ 1 := by
  simp only [mem_lattice, mulVec_smul, Pi.smul_apply, smul_eq_mul, idem_mul_mem_Ô]

/-- If two points have the same components at the places of `T`, then the part `idem T • y` of a
vector `y` at these places lies in both of their lattices or in neither. -/
lemma idem_smul_mem_lattice_congr (h_atPlace : ∀ w ∈ T, x.atPlace w = x'.atPlace w) :
    idem T • y ∈ V.lattice x ↔ idem T • y ∈ V.lattice x' := by
  -- The component at `w` of the coordinates depends only on the component of the point at `w`.
  have h_coord (g : Gf E ι) (i : ι) (w : FinPlace E) : ((V.xFin * g.val)⁻¹.val *ᵥ y) i w =
      ((V.xFin.map (evalAt w) * g.atPlace w)⁻¹.val *ᵥ (evalAt w ∘ y)) i := by
    change evalAt w (((V.xFin * g.val)⁻¹.val *ᵥ y) i) =
      ((V.xFin.map (evalAt w) * g.val.map (evalAt w))⁻¹.val *ᵥ (evalAt w ∘ y)) i
    rw [← map_mul, ← map_inv, RingHom.map_mulVec, GeneralLinearGroup.val_map_apply]
  simp +contextual only [idem_smul_mem_lattice, h_coord, h_atPlace]

/-- For a scalar `c` of valuation `1` at the places of `T`, the part `idem T • y` of `y` at `T`
lies in a lattice if and only if its product with `c` does. -/
lemma smul_idem_smul_mem_lattice {c : 𝔸f E} (hc : ∀ w ∈ T, v (c w) = 1) :
    c • idem T • y ∈ V.lattice x ↔ idem T • y ∈ V.lattice x := by
  rw [smul_comm]
  simp +contextual only [idem_smul_mem_lattice, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    finAdele_mul_apply, map_mul, hc, one_mul]

/-- A vector lies in a lattice if and only if its parts at the places of `T` and off `T` do. -/
lemma mem_lattice_iff_idem_smul (T : Set (FinPlace E)) :
    y ∈ V.lattice x ↔ idem T • y ∈ V.lattice x ∧ idem Tᶜ • y ∈ V.lattice x := by
  rw [idem_smul_mem_lattice, idem_smul_mem_lattice, mem_lattice]
  -- Being integral means being integral at every place, and each place lies in `T` or in `Tᶜ`.
  grind [mem_Ô]

end Space

namespace Grading

variable {Y : Grading V N X s}

variable (Y) in
/-- For an invertible finite adele `q`, the points `x` of the finite adelic unitary group with the
bounds `q̄ ^ k Λ⁻ ⊆ Λ'⁻`, `q ^ k Λ'⁻ ⊆ Λ⁻` give only finitely many intersections `Λ'⁻` of their
lattice with `X^⊥`. Here `Λ⁻` is the intersection for `x = 1`. -/
lemma finite_image_latticeMinus (q : (𝔸f E)ˣ) (k : ℕ) :
    (Y.latticeMinus '' {x : Gf E ι | Y.HasLatticeBounds q.val k x}).Finite := by
  -- Such a lattice lies in the compact set `C` and is determined by its image modulo the open
  -- subgroup `U`; the image of `C` modulo `U` is finite.
  let U : Submodule (Ô E) (ι → 𝔸f E) := star q.val ^ k • V.lattice 1
  let C : Set (ι → 𝔸f E) := (q ^ k)⁻¹ • (V.lattice 1 : Set (ι → 𝔸f E))
  have : DiscreteTopology ((ι → 𝔸f E) ⧸ U) := QuotientAddGroup.discreteTopology
    (N := U.toAddSubgroup) ((q.isUnit.star.pow k).isOpenMap_smul _ (V.isOpen_lattice 1))
  have h_finite : (U.mkQ '' C).Finite :=
    (((V.isCompact_lattice 1).smul _).image U.continuous_mkQ).finite_of_discrete
  let P : Submodule (Ô E) (ι → 𝔸f E) := Y.stringProj.range.restrictScalars (Ô E)
  have h_inter : U ⊓ P ≤ star q.val ^ k • Y.latticeMinus 1 := by
    rintro _ ⟨⟨u, hu, rfl⟩, z, hz : Y.stringProj z = star q.val ^ k • u⟩
    exact Submodule.smul_mem_pointwise_smul u _ _ (mem_latticeMinus.2 ⟨hu,
      (q.isUnit.star.pow k).smul_left_cancel.1 <| by rw [← map_smul, ← hz, stringProj_stringProj]⟩)
  -- By the modular law `(Λ'⁻ + U) ∩ X^⊥ = Λ'⁻ + (U ∩ X^⊥) = Λ'⁻`.
  have h_recover {x : Gf E ι} (hx : Y.HasLatticeBounds q.val k x) :
      ((Y.latticeMinus x).map U.mkQ).comap U.mkQ ⊓ P = Y.latticeMinus x := by
    have h_le : Y.latticeMinus x ≤ P := inf_le_right
    rw [Submodule.comap_map_mkQ, sup_comm, sup_inf_assoc_of_le U h_le,
      sup_eq_left.2 (h_inter.trans hx.lower)]
  refine Set.Finite.of_injOn (f := fun L : Submodule (Ô E) (ι → 𝔸f E) ↦ U.mkQ '' L) ?_ ?_
    h_finite.finite_subsets
  · rintro _ ⟨x, hx : Y.HasLatticeBounds q.val k x, rfl⟩
    exact Set.image_mono fun y hy ↦ Set.mem_inv_smul_set_iff.2
      (latticeMinus_le_lattice (smul_le_iff_forall.1 hx.upper y hy))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h_image
    have h_map : (Y.latticeMinus x).map U.mkQ = (Y.latticeMinus x').map U.mkQ :=
      SetLike.coe_injective h_image
    rw [← h_recover hx, h_map, h_recover hx']

/-- Let `Y` present the hermitian space `V` as a part `X` plus a string of `s` vectors, which spans
`X^⊥`. For a point `g` of the finite adelic unitary group `Gf E ι`, `Y.latticeMinus g` is the
intersection with `X^⊥` of the lattice `V.lattice g`, the adelic vectors with integral coordinates
in the frame `V.xFin * g`. Write `Λ'⁻ = Y.latticeMinus x` and `Λ⁻ = Y.latticeMinus 1`, and assume
the bounds `q̄ ^ k Λ⁻ ⊆ Λ'⁻` and `q ^ k Λ'⁻ ⊆ Λ⁻` for a finite adele `q`. Let `Q` be a set of finite
places outside which `q` is a local unit (its multiplicative valuation `v` is `1`). Let
`x' = Gf.componentOn ι Q x` be the point with the components of `x` at the places of `Q` and their
conjugates, and with component `1` at the other places. Then `Y.latticeMinus x' = Λ'⁻`. -/
lemma HasLatticeBounds.latticeMinus_componentOn {V : Space E ι ε} {Y : Grading V N X s}
    {q : 𝔸f E} {k : ℕ} {x : Gf E ι} (h_bounds : Y.HasLatticeBounds q k x) {Q : Set (FinPlace E)}
    (hq : ∀ w : FinPlace E, w ∉ Q → v (q w) = 1) :
    Y.latticeMinus (Gf.componentOn ι Q x) = Y.latticeMinus x := by
  -- Split `y ∈ X^⊥` into its parts at `T = Q ∪ Q̄` and off `T`. Off `T` both `q` and its conjugate
  -- have valuation `1`, so the bounds say that `Λ'⁻` and `Λ⁻` agree there.
  suffices h_iff : ∀ y : ι → 𝔸f E, Y.stringProj y = y →
      (y ∈ V.lattice (Gf.componentOn ι Q x) ↔ y ∈ V.lattice x) by
    ext y
    rw [mem_latticeMinus, mem_latticeMinus]
    exact and_congr_left (h_iff y)
  intro y hy
  let T : Set (FinPlace E) := Q.conjClosure
  have h_on : idem T • y ∈ V.lattice (Gf.componentOn ι Q x) ↔ idem T • y ∈ V.lattice x :=
    V.idem_smul_mem_lattice_congr fun w hw ↦ by rw [Gf.atPlace_componentOn, ite_eq_left hw]
  have h_off : idem Tᶜ • y ∈ V.lattice (Gf.componentOn ι Q x) ↔ idem Tᶜ • y ∈ V.lattice 1 :=
    V.idem_smul_mem_lattice_congr fun w hw ↦ by rw [Gf.atPlace_componentOn, ite_eq_right hw,
      map_one]
  have h_incl {c : 𝔸f E} {g g' : Gf E ι} (hc : ∀ w ∈ Tᶜ, v (c w) = 1)
      (h_le : c • Y.latticeMinus g ≤ Y.latticeMinus g') (hg : idem Tᶜ • y ∈ V.lattice g) :
      idem Tᶜ • y ∈ V.lattice g' := by
    have h_smul : c • idem Tᶜ • y ∈ Y.latticeMinus g' :=
      smul_le_iff_forall.1 h_le _ (mem_latticeMinus.2 ⟨hg, by rw [map_smul, hy]⟩)
    exact (V.smul_idem_smul_mem_lattice hc).1 (latticeMinus_le_lattice h_smul)
  have hq_pow : ∀ w ∈ Tᶜ, v ((q ^ k) w) = 1 := by
    simp +contextual [T, finAdele_pow_apply, hq]
  have hq_star_pow : ∀ w ∈ Tᶜ, v ((star q ^ k) w) = 1 := by
    simp +contextual [T, finAdele_pow_apply, hq]
  have h_agree : idem Tᶜ • y ∈ V.lattice 1 ↔ idem Tᶜ • y ∈ V.lattice x :=
    ⟨h_incl hq_star_pow h_bounds.lower, h_incl hq_pow h_bounds.upper⟩
  rw [V.mem_lattice_iff_idem_smul T, V.mem_lattice_iff_idem_smul (x := x) T, h_on, h_off, h_agree]

variable (Y) in
/-- Let `q` be an invertible finite adele of valuation `1` at the places outside `Q`, let `R` be the
finite Bessel subgroup `Y.besselFin` (it contains the image `Y.inclXFin a` of each point `a` of the
unitary group of `X`) and `J°` the stabiliser `stdLevel E ι` of the standard lattice. Assume that
`E` contains a primitive root of unity of order 5040. Then there is a finite set `T` of points
supported on `Q` and its conjugate such that `R x J°` meets `T` whenever the `R`-orbit of `x` is
bounded (`HasBoundedOrbit`: some point of it has a graded lattice whose intersection with `X^⊥`
satisfies the bounds given by `q` and `k`; graded means that it contains the part in each grade of
each of its vectors). -/
lemma exists_finite_representatives [Fintype X] [HasPrimitiveRoot5040 E] (q : (𝔸f E)ˣ) (k : ℕ)
    {Q : Set (FinPlace E)} (hq : ∀ w : FinPlace E, w ∉ Q → v (q.val w) = 1) :
    ∃ T : Set (Gf E ι), T.Finite ∧ T ⊆ Gf.supportedOn ι Q ∧
      ∀ x : Gf E ι, Y.HasBoundedOrbit q.val k x →
        ∃ r ∈ Y.besselFin, r * x ∈ T * (stdLevel E ι : Set (Gf E ι)) := by
  -- Take one point for each `Λ'⁻` and keep its components at `Q ∪ Q̄`. Lattices with the same
  -- `Λ'⁻` are translates of each other by the unitary group of `X`, which lies in `R`.
  let B : Set (Gf E ι) := {x : Gf E ι | Y.HasLatticeBounds q.val k x}
  obtain ⟨T, hT_bounds, hT_finite, hT_image⟩ :
      ∃ T ⊆ B, T.Finite ∧ Y.latticeMinus '' B ⊆ Y.latticeMinus '' T :=
    Set.exists_subset_image_finite_and.1
      ⟨Y.latticeMinus '' B, subset_rfl, Y.finite_image_latticeMinus q k, subset_rfl⟩
  refine ⟨Gf.componentOn ι Q '' T, hT_finite.image _,
    Set.image_subset_iff.2 fun _ _ ↦ Gf.componentOn_mem_supportedOn, ?_⟩
  rintro x ⟨r, hr, -, h_bounds⟩
  obtain ⟨t, ht, h_eq⟩ : ∃ t ∈ T, Y.latticeMinus t = Y.latticeMinus (r * x) :=
    hT_image ⟨r * x, h_bounds, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Gf E X,
      V.lattice (Y.inclXFin a * (r * x)) = V.lattice (Gf.componentOn ι Q t) :=
    exists_lattice_inclXFin_mul_eq
      (h_eq.symm.trans ((hT_bounds ht).latticeMinus_componentOn hq).symm)
  refine ⟨Y.inclXFin a * r,
    mul_mem (Y.snd_mem_besselFin (Y.inclX_mem_besselGroup (1, a))) hr, ?_⟩
  rw [mul_assoc, ← mul_inv_cancel_left (Gf.componentOn ι Q t) (Y.inclXFin a * (r * x))]
  exact Set.mul_mem_mul ⟨t, ht, rfl⟩ (Space.lattice_eq_iff.1 ha.symm)

end Grading

end New

end

end GrhPort4

-- New.UpperBound.Seesaw.IntegralAsCosetSum
section GrhPort5

/-!
# Integrals over a quotient as finite sums over cosets with controlled multiplicity

A finite set of cosets serves as a weighted fundamental domain. For subgroups `S`, `A`, `J` of `H`
and a finite `T ⊆ H ⧸ J`:
* `New.Seesaw.coverMultiplicity`: the number of classes in `S ⧸ (S ⊓ A)` that have a
  representative `r` with `t ∈ r • T` (zero if infinite).
* `New.Seesaw.exists_finset_coverMultiplicity_dvd_pow`: for `H = New.Gf E ι`, levels `J ≤ A` and a
  compact `D` on which the `q ^ n`-th powers of conjugates of `J` fall into `A`, a `T` stable under
  `S ⊓ A` whose multiplicities divide powers of `q` at the points of `T` and at the points with a
  given property that forces their `S`-orbit to meet `D`.
* `New.Grading.exists_integral_eq_sum_over_cut`: if the periods of a function over the Bessel
  subgroup factor over `T` and the multiplicities are non-zero on its support, its integral over the
  quotient of the adelic group `New.G E ε` by the rational points of `New.Grading.besselGroup` is a
  constant times a sum over `T` weighted by the inverse multiplicities.

In these names, a "cut" is such a finite set `T` of cosets.

Notions from other files:
* `New.G E ε = New.GInf E ε × New.Gf E ι`: the adelic unitary group, with its infinite and finite
  parts.
* `New.IsLevel J`: `J` is an open subgroup of the compact open subgroup `New.stdLevel E ι` of
  integral points of `New.Gf E ι`; its index there is `New.stdLevelIndex J`.
* `New.Grading.besselGroup`: the Bessel (Fourier–Jacobi) subgroup of `New.G E ε` attached to a
  grading, with finite part `New.Grading.besselFin` and rational points `New.Grading.ratBessel`.
* `Subgroup.quotMeasure`: the measure on a group that computes integrals over the quotient by a
  subgroup acting on the left; `New.Grading.besselMeasure` is this measure for the quotient of the
  Bessel subgroup by its rational points.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open MeasureTheory Measure Subgroup QuotientGroup MulAction Set Pointwise ProbabilityTheory

namespace New.Seesaw

section Group

variable {H : Type*} [Group H] {S A J : Subgroup H} (T : Finset (H ⧸ J))

variable (S A) in
/-- The multiplicity with which the translates of `T` under `S`, counted modulo `S ⊓ A`, cover `t`:
the number of classes in `S ⧸ (S ⊓ A)` that have a representative `r` with `r⁻¹ • t ∈ T`, and zero
if there are infinitely many. -/
noncomputable def coverMultiplicity (t : H ⧸ J) : ℕ :=
  (QuotientGroup.mk (s := A.subgroupOf S) '' {r : S | r⁻¹ • t ∈ T}).ncard

/-- The number `coverMultiplicity S A T t` of classes of `r ∈ S` modulo `S ⊓ A` with `r⁻¹ • t ∈ T`
is constant on the `S`-orbit of the coset `t ∈ H ⧸ J`. -/
lemma coverMultiplicity_smul (p : S) (t : H ⧸ J) :
    coverMultiplicity S A T (p • t) = coverMultiplicity S A T t := by
  -- Left translation by `p⁻¹` carries the classes counted at `p • t` to those counted at `t`.
  rw [coverMultiplicity, coverMultiplicity, ← ncard_smul_set p⁻¹,
    ← image_smul_comm _ _ _ (by simp)]
  simp [← preimage_smul, mul_smul]

/-- If the `q ^ n`-th power of every element lies in a subgroup `K` of finite index, then the index
of `K` divides a power of `q`: in the finite quotient by the normal core of `K`, the order of every
element divides `q ^ n`. -/
lemma exists_index_dvd_pow_of_pow_mem {G : Type*} [Group G] {K : Subgroup G} [K.FiniteIndex]
    {q n : ℕ} (h_pow : ∀ g : G, g ^ q ^ n ∈ K) :
    ∃ j : ℕ, K.index ∣ q ^ j := by
  have h_pgroup : IsPGroup q (G ⧸ K.normalCore) := by
    rintro ⟨g⟩
    have h_core : g ^ q ^ n ∈ K.normalCore := fun c ↦ by simpa using h_pow (c * g * c⁻¹)
    exact ⟨n, (eq_one_iff _).mpr h_core⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, K.normalCore.index ∣ q ^ j := isPGroup_iff_card_dvd_pow.mp h_pgroup
  exact ⟨j, (index_dvd_of_le (normalCore_le K)).trans hj⟩

/-- Let `C ⊆ H ⧸ J` meet each `S`-orbit in at most one point, and let `T` be the union of the
translates of `C` under `S ⊓ A`. At a point `t` of `C`, the number `coverMultiplicity S A T t` of
classes of `r ∈ S` modulo `S ⊓ A` with `r⁻¹ • t ∈ T` is the index of `Z ⊓ A` in the stabiliser `Z`
of `t` in `S`. -/
lemma coverMultiplicity_eq_index_stabilizer {C : Set (H ⧸ J)} (hC : InjOn (orbit S) C)
    (hT : ∀ t : H ⧸ J, t ∈ T ↔ ∃ p : S, ↑p ∈ A ∧ p⁻¹ • t ∈ C) {t : H ⧸ J} (ht : t ∈ C) :
    coverMultiplicity S A T t = ((A.subgroupOf S).subgroupOf (stabilizer S t)).index := by
  set Z : Subgroup S := stabilizer S t
  -- The classes counted at `t` are the `Z`-orbit of the trivial class in `S ⧸ (S ⊓ A)`.
  have h_classes : mk '' {r : S | r⁻¹ • t ∈ T} = orbit Z ((1 : S) : S ⧸ A.subgroupOf S) := by
    refine Subset.antisymm ?_ ?_
    · -- If `p⁻¹ • r⁻¹ • t ∈ C` then it is `t`, the only point of `C` in its orbit.
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨p, hp, hpt⟩ : ∃ p : S, ↑p ∈ A ∧ p⁻¹ • r⁻¹ • t ∈ C := (hT _).1 hr
      have h_mem : (p⁻¹ * r⁻¹) • t ∈ C := by rwa [mul_smul]
      have h_fix : p⁻¹ * r⁻¹ ∈ Z := hC h_mem ht (orbit_smul (p⁻¹ * r⁻¹) t)
      have h_coset : (((p⁻¹ * r⁻¹)⁻¹ * 1 : S) : S ⧸ A.subgroupOf S) = r :=
        QuotientGroup.eq.2 (by simpa [mem_subgroupOf] using hp)
      exact ⟨⟨(p⁻¹ * r⁻¹)⁻¹, inv_mem h_fix⟩, h_coset⟩
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      have h_fix : z⁻¹ • t = t := mem_stabilizer_iff.1 (inv_mem hz)
      have h_mem : z⁻¹ • t ∈ T := (hT _).2 ⟨1, one_mem _, by simpa [h_fix]⟩
      exact ⟨z, h_mem, congrArg QuotientGroup.mk (mul_one z).symm⟩
  have h_stab : stabilizer Z ((1 : S) : S ⧸ A.subgroupOf S) = (A.subgroupOf S).subgroupOf Z := by
    ext z
    change ↑z ∈ stabilizer S ((1 : S) : S ⧸ A.subgroupOf S) ↔ ↑z ∈ A.subgroupOf S
    rw [stabilizer_quotient]
  rw [coverMultiplicity, h_classes, ← index_stabilizer, h_stab]

/-- A union of `n ≥ 1` left cosets of a measurable subgroup `J` has measure `n * μ J` for any left
invariant measure `μ`. -/
lemma measure_union_cosets [MeasurableSpace H] [MeasurableMul H] {μ : Measure H}
    [IsMulLeftInvariant μ] (hJ : MeasurableSet (J : Set H)) {s : Set (H ⧸ J)} (hs : ncard s ≠ 0) :
    μ (QuotientGroup.mk (s := J) ⁻¹' s) = s.ncard * μ J := by
  lift s to Finset (H ⧸ J) using finite_of_ncard_ne_zero hs
  have h_class (t : H ⧸ J) :
      MeasurableSet (mk (s := J) ⁻¹' {t}) ∧ μ (mk (s := J) ⁻¹' {t}) = μ J := by
    obtain ⟨g, rfl⟩ := mk_surjective t
    -- The fibre over the class of `g` is the coset `g • J`.
    rw [show mk (s := J) ⁻¹' {↑g} = g • (J : Set H) from eq_class_eq_leftCoset J g, measure_smul]
    exact ⟨hJ.const_smul g, rfl⟩
  simp [← sum_measure_preimage_singleton _ fun t _ ↦ (h_class t).1, h_class]

end Group

section Levels

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

/-- Let `S`, `A` and `J ≤ A` be subgroups of the finite adelic unitary group `Gf E ι` with `A` a
level, and suppose `(x * u * x⁻¹) ^ q ^ n ∈ A` for all `u ∈ J`. Then the index of `Z ⊓ A` in the
stabiliser `Z` in `S` of the coset `x J` divides a power of `q`. -/
lemma exists_index_stabilizer_dvd_pow {S A J : Subgroup (Gf E ι)} [hA : IsLevel A] (hJA : J ≤ A)
    {x : Gf E ι} {q n : ℕ} (hx : ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A) :
    ∃ j : ℕ, ((A.subgroupOf S).subgroupOf (stabilizer S (x : Gf E ι ⧸ J))).index ∣ q ^ j := by
  set Z : Subgroup S := stabilizer S (x : Gf E ι ⧸ J)
  have h_conj {z : S} (hz : z ∈ Z) : x⁻¹ * z * x ∈ J := by
    have h_coset : (x : Gf E ι ⧸ J) = (z * x : Gf E ι) := (mem_stabilizer_iff.1 hz).symm
    simpa [mul_assoc] using QuotientGroup.eq.1 h_coset
  -- The index is finite: `Z` lies in the compact group `A' = x A x⁻¹` and `A` is open.
  have h_finite : ((A.subgroupOf S).subgroupOf Z).FiniteIndex := by
    set A' : Subgroup (Gf E ι) := MulAut.conj x • A
    have hZ_le : Z ≤ A'.subgroupOf S := by
      intro z hz
      rw [mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa using hJA (h_conj hz)
    have hA'_compact : IsCompact (A' : Set (Gf E ι)) := hA.isCompact.smul (ConjAct.toConjAct x)
    have h_relIndex : (A.subgroupOf S).relIndex (A'.subgroupOf S) ≠ 0 :=
      relIndex_comap_ne_zero S.subtype (hA'_compact.relIndex_ne_zero hA.isOpen)
    exact ⟨fun h_zero ↦ h_relIndex (relIndex_eq_zero_of_le_right hZ_le h_zero)⟩
  refine exists_index_dvd_pow_of_pow_mem (n := n) fun ⟨z, hz⟩ ↦ ?_
  have h_pow : (z : Gf E ι) ^ q ^ n ∈ A := by simpa [mul_assoc] using hx _ (h_conj hz)
  simpa [mem_subgroupOf] using h_pow

/-- Let `S` and `J ≤ A ≤ B` be subgroups of the finite adelic unitary group `Gf E ι` with `J` and
`A` levels, and `q` a natural number. Let `D` be compact, such that each `x ∈ D` lies in `B` and has
an `n` with `(x * u * x⁻¹) ^ q ^ n ∈ A` for all `u ∈ J`. Let `W` be a property of points that forces
their `S`-orbit to meet `D`: if `W x` then `r * x ∈ D` for some `r ∈ S`. Then some finite set `T` of
cosets of `J` (a "cut") has three properties: (a) it is stable under `S ⊓ A`; (b) every `x` with
`x J ∈ T` lies in `B`; (c) whenever `x J ∈ T` or `W x`, the multiplicity
`coverMultiplicity S A T x`, the number of classes of `r ∈ S` modulo `S ⊓ A` with `r⁻¹ x J ∈ T`,
divides a power of `q`. -/
lemma exists_finset_coverMultiplicity_dvd_pow {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J]
    (hJA : J ≤ A) {D : Set (Gf E ι)} {q : ℕ} {B : Subgroup (Gf E ι)} (hD_compact : IsCompact D)
    {W : Gf E ι → Prop} (hAB : A ≤ B)
    (hD_mem_pow : ∀ x ∈ D, x ∈ B ∧ ∃ n : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A)
    (hW_orbit : ∀ x : Gf E ι, W x → ∃ r ∈ S, r * x ∈ D) :
    ∃ T : Finset (Gf E ι ⧸ J),
      (∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) ∧
      (∀ ⦃x : Gf E ι⦄, ↑x ∈ T → x ∈ B) ∧
      ∀ x : Gf E ι, ↑x ∈ T ∨ W x → ∃ j : ℕ, coverMultiplicity S A T x ∣ q ^ j := by
  -- Let `C` be a set of representatives of the `S`-orbits that meet the image of `D` modulo `J`,
  -- and `T` its saturation under `S ⊓ A`. At a coset `x J` in `C` the multiplicity is the index of
  -- `Z ⊓ A` in its stabiliser `Z` in `S`, and `hD_mem_pow` makes it divide a power of `q`.
  obtain ⟨C, hC, h_reps⟩ : ∃ C ⊆ mk (s := J) '' D, BijOn (orbit S) C (orbit S '' (mk '' D)) :=
    exists_subset_bijOn (mk '' D) (orbit S)
  -- `T` is finite: it lies in the image of the compact set `A * D` modulo the open subgroup `J`.
  obtain ⟨T, mem_T⟩ : ∃ T : Finset (Gf E ι ⧸ J),
      ∀ t : Gf E ι ⧸ J, t ∈ T ↔ ∃ p : S, ↑p ∈ A ∧ p⁻¹ • t ∈ C := by
    refine Finite.exists_finset (s := {t | ∃ p : S, ↑p ∈ A ∧ p⁻¹ • t ∈ C})
      ((finite_quotient_image_of_isCompact hJ.isOpen (hA.isCompact.mul hD_compact)).subset ?_)
    intro t ⟨p, hp, hpt⟩
    obtain ⟨d, hd, hd_eq⟩ := hC hpt
    exact ⟨p * d, mul_mem_mul hp hd, eq_inv_smul_iff.1 hd_eq⟩
  refine ⟨T, fun p hp t ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · -- Substitute `r ↦ p * r` in the description of `T`.
    rw [mem_T, mem_T]
    refine (Equiv.mulLeft p).exists_congr fun r ↦ ?_
    simp [mul_mem_cancel_left hp, mul_smul]
  · -- Here `x ∈ r * d * J` with `r ∈ A ≤ B`, `d ∈ D ⊆ B` and `J ≤ B`.
    obtain ⟨r, hr, hrx⟩ : ∃ r : S, ↑r ∈ A ∧ r⁻¹ • (x : Gf E ι ⧸ J) ∈ C := (mem_T x).1 hx
    obtain ⟨d, hd, hd_eq⟩ : ∃ d ∈ D, (d : Gf E ι ⧸ J) = ((r : Gf E ι)⁻¹ * x : Gf E ι) := hC hrx
    have h_mem : d⁻¹ * ((r : Gf E ι)⁻¹ * x) ∈ B := hAB (hJA (QuotientGroup.eq.1 hd_eq))
    exact (mul_mem_cancel_left (inv_mem (hAB hr))).1
      ((mul_mem_cancel_left (inv_mem (hD_mem_pow d hd).1)).1 h_mem)
  · -- In both cases `y` lies in the `S`-orbit of some `t ∈ C`.
    obtain ⟨t, ht, h_orbit⟩ : ∃ t ∈ C, orbit S t = orbit S (y : Gf E ι ⧸ J) := by
      rcases hy with hy | hy
      · obtain ⟨r, -, hr⟩ : ∃ r : S, ↑r ∈ A ∧ r⁻¹ • (y : Gf E ι ⧸ J) ∈ C := (mem_T y).1 hy
        exact ⟨r⁻¹ • y, hr, orbit_smul r⁻¹ _⟩
      · obtain ⟨r, hr, hry⟩ : ∃ r ∈ S, r * y ∈ D := hW_orbit y hy
        exact h_reps.surjOn
          ⟨↑(r * y), mem_image_of_mem _ hry, orbit_smul (⟨r, hr⟩ : S) (y : Gf E ι ⧸ J)⟩
    obtain ⟨r, hr⟩ : ∃ r : S, r • t = y := orbit_eq_iff.1 h_orbit.symm
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ D, (x : Gf E ι ⧸ J) = t := hC ht
    rw [← hr, coverMultiplicity_smul, coverMultiplicity_eq_index_stabilizer T h_reps.injOn mem_T ht]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A := (hD_mem_pow x hx).2
    exact exists_index_stabilizer_dvd_pow hJA hn

/-- Let `A` and `J` be levels in the finite adelic unitary group `Gf E ι`, let `η` be a left
invariant measure on the subgroup `S` giving `S ⊓ A` mass one, and let the finite set `T` of cosets
of `J` be stable under `S ⊓ A`. Let `m x = coverMultiplicity S A T x` be the number of classes of
`r ∈ S` modulo `S ⊓ A` with `r⁻¹ • x ∈ T`. The function equal to `1 / m` on `T` and zero off `T`,
evaluated at `u⁻¹ • t` and integrated over `u` in `S` against `η`, gives one if `m t ≠ 0` and zero
otherwise. -/
lemma lintegral_indicator_inv_coverMultiplicity {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)} {η : Measure S} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf S) = 1)
    (hT : ∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) (t : Gf E ι ⧸ J) :
    ∫⁻ u : S, (indicator T (fun x : Gf E ι ⧸ J ↦ (coverMultiplicity S A T x : NNReal)⁻¹) (u⁻¹ • t) :
      NNReal) ∂η =
      {x : Gf E ι ⧸ J | coverMultiplicity S A T x ≠ 0}.indicator 1 t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  set R : Set S := {u | u⁻¹ • t ∈ T}
  have hR_meas : MeasurableSet R := (T.finite_toSet.isClosed.preimage
    ((continuous_subtype_val.comp continuous_inv).smul continuous_const)).measurableSet
  -- The multiplicity is constant on the orbit of `t`, so the integrand is the constant
  -- `1 / coverMultiplicity S A T t` on `R` and zero off `R`.
  trans ((coverMultiplicity S A T t : NNReal)⁻¹ : NNReal) * η R
  · rw [← lintegral_indicator_const hR_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u⁻¹ • t ∈ T <;> simp [R, hu, coverMultiplicity_smul]
  by_cases h_ne : coverMultiplicity S A T t ≠ 0
  · -- `R` is a union of `coverMultiplicity S A T t` cosets of `S ⊓ A`, each of mass one.
    have hR_sat : R = QuotientGroup.mk (s := A.subgroupOf S) ⁻¹' (QuotientGroup.mk '' R) := by
      refine (subset_preimage_image _ R).antisymm fun r ⟨s, hs, hsr⟩ ↦ ?_
      have h_mem : r⁻¹ * s ∈ A.subgroupOf S := QuotientGroup.eq.mp hsr.symm
      simpa [R, mul_smul] using (hT (r⁻¹ * s) h_mem _).mp hs
    have hR_mass : η R = coverMultiplicity S A T t := by
      rw [hR_sat, measure_union_cosets hA.isOpen.preimage_val.measurableSet h_ne, hη, mul_one,
        coverMultiplicity]
    simp [hR_mass, h_ne, ENNReal.inv_mul_cancel]
  · simp [not_not.mp h_ne]

/-- Let `J` be a level in the finite adelic unitary group `Gf E ι` (an open subgroup of the group
`stdLevel E ι` of integral points, which has volume one), `T` a finite set of cosets of `J`, and
`c`, `b` functions on `Gf E ι ⧸ J`. The integral over `Gf E ι` of `c • b` cut off to `T` is its sum
over `T` divided by the index `stdLevelIndex J` of `J` in `stdLevel E ι`. -/
lemma integral_indicator_smul_quotient {J : Subgroup (Gf E ι)} [hJ : IsLevel J]
    (T : Finset (Gf E ι ⧸ J)) (c : Gf E ι ⧸ J → NNReal) (b : Gf E ι ⧸ J → ℂ) :
    ∫ g : Gf E ι, indicator T c (g : Gf E ι ⧸ J) • b g =
      (stdLevelIndex J : ℂ)⁻¹ * ∑ t ∈ T, c t * b t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  have h_index : stdLevelIndex J ≠ 0 := isCompact_stdLevel.relIndex_ne_zero hJ.isOpen
  -- `stdLevel E ι` has volume one, so `J` has volume one over its index.
  have h_vol : volume (J : Set (Gf E ι)) = (↑(stdLevelIndex J))⁻¹ := by
    simpa [inter_eq_left.mpr hJ.le, stdLevelIndex] using
      measure_inter_eq_inv_relIndex (H := J) isCompact_stdLevel hJ.isOpen volume (by simp)
  -- Push forward to `Gf E ι ⧸ J`, where each point has mass `volume J`.
  set μ : Measure (Gf E ι ⧸ J) := volume.map QuotientGroup.mk with hμ
  have h_mass (t : Gf E ι ⧸ J) : μ {t} = (↑(stdLevelIndex J))⁻¹ := by
    simp [hμ, map_apply measurable_coe, measure_union_cosets hJ.isOpen.measurableSet, h_vol]
  have h_int : IntegrableOn (fun t : Gf E ι ⧸ J ↦ c t • b t) T μ := by
    rw [← biUnion_of_singleton (T : Set (Gf E ι ⧸ J))]
    exact (integrableOn_finite_biUnion T.finite_toSet).2 fun t _ ↦
      integrableOn_singleton (hx := by simp [h_mass, h_index.pos])
  calc
    _ = ∫ t : Gf E ι ⧸ J, indicator T c t • b t ∂μ :=
      (integral_map measurable_coe.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))).symm
    _ = ∫ t in T, c t • b t ∂μ := by
      simp only [← indicator_smul_apply_left, integral_indicator T.measurableSet]
    _ = _ := by
      rw [setIntegral_finset _ h_int, T.mul_sum]
      simp [real_def, h_mass, NNReal.smul_def]

end Levels

section Bessel

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

omit [Fintype X] in
/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of `G E ε`
with Haar measure `haar`, and `Y.besselFin` the group of `u ∈ Gf E ι` with `(1, u)` in
`Y.besselGroup`. Let `β` be measurable on `G E ε`, of integral one over each orbit of
`Y.besselGroup`, let `η` be a left invariant measure on `Y.besselFin`, and let `φ` be measurable on
`Gf E ι`. The integral of the weight `g ↦ (∫ u, β (g.1, u) ∂η) * φ g.2` over the orbit of `t` under
`Y.besselGroup` is the integral of `u ↦ φ (u⁻¹ * t.2)` against `η`. -/
lemma lintegral_besselGroup_cutoff_mul {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1) (η : Measure Y.besselFin)
    [SFinite η] [IsMulLeftInvariant η] {φ : Gf E ι → ENNReal} (hφ : Measurable φ) (t : G E ε) :
    ∫⁻ r : Y.besselGroup, (∫⁻ u : Y.besselFin, β ((r * t : G E ε).1, u) ∂η) * φ (r * t : G E ε).2
        ∂haar =
      ∫⁻ u : Y.besselFin, φ ((u : Gf E ι)⁻¹ * t.2) ∂η :=
  -- Substitute `r ↦ (1, u⁻¹) * r`, then `u ↦ r.2 * u`: this moves `r` from `φ` to `β`, whose orbit
  -- integral is one.
  calc
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ (r * t : G E ε).2 ∂haar ∂η := by
      rw [← lintegral_lintegral_swap (by fun_prop)]
      exact lintegral_congr fun r ↦ (lintegral_mul_const _ (by fun_prop)).symm
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ ((u : Gf E ι)⁻¹ * (r * t : G E ε).2) ∂haar ∂η := by
      refine lintegral_congr fun ⟨u, hu⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨(1, u⁻¹), Y.besselFin.inv_mem hu⟩ : Y.besselGroup)]
      simp [mul_assoc]
    _ = ∫⁻ r : Y.besselGroup, ∫⁻ u : Y.besselFin,
        β (r * (t.1, (u : Gf E ι))) * φ ((u : Gf E ι)⁻¹ * t.2) ∂η ∂haar := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun ⟨r, hr⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨r.2, Y.snd_mem_besselFin hr⟩ : Y.besselFin)]
      simp [mul_assoc, Prod.mul_def]
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun u ↦ ?_
      rw [lintegral_mul_const _ (by fun_prop), hβ, one_mul]

/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of the
adelic unitary group `G E ε = GInf E ε × Gf E ι`, and `Y.ratBessel` the rational points of that
subgroup. Let `w` be a measurable weight on `G E ε` such that the integral of `r ↦ w (r * t)` over
`Y.besselGroup`, against its Haar measure `haar`, is one for `t` in the measurable set `U` and zero
otherwise. Let `f` vanish off `U` and be measurable, left invariant (`FixesLeft`) under
`Y.ratBessel` and integrable on the quotient of `G E ε` by it. Then the integral of `f` over this
quotient is the `w`-weighted integral over `t` of the period of `r ↦ f (r * t)` over `Y.besselGroup`
modulo `Y.ratBessel`. -/
lemma integral_quotMeasure_eq_integral_withDensity {w : G E ε → ENNReal} (hw : Measurable w)
    {U : Set (G E ε)} (hU : MeasurableSet U)
    (h_orbit : ∀ t : G E ε, ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t)
    {f : G E ε → ℂ} (hf_meas : Measurable f) (hf_rat : Y.ratBessel.FixesLeft f)
    (hf_int : Integrable f Y.ratBessel.quotMeasure) (hf_supp : ∀ g : G E ε, g ∉ U → f g = 0) :
    ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
      ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w := by
  -- The map `(t, r) ↦ r * t` carries the weighted measure times Haar measure to the measure on `U`.
  have h_push : MeasurePreserving (fun p : G E ε × Y.besselGroup ↦ (p.2 : G E ε) * p.1)
      ((volume.withDensity w).prod haar) (volume.restrict U) := by
    rw [← withDensity_indicator_one hU, ← funext h_orbit]
    simpa only [Measure.inv_eq_self, Subgroup.smul_def, smul_eq_mul] using
      measurePreserving_smul_prod (ν := (haar : Measure Y.besselGroup)) (μ := volume) hw
  have h_restrict :
      Y.ratBessel.quotMeasure.restrict U = Y.ratBessel.quotMeasure (volume.restrict U) :=
    restrict_withDensity' U _
  -- Unfold in stages along the inclusion of `Y.besselGroup`, with `h_push` as the fibration.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp, h_restrict]
  refine (integral_quotMeasure_stages _ haar id Y.besselGroup.subtype_injective h_push
    (map_subgroupOf_eq_of_le inf_le_right) hf_meas hf_rat ?_).2
  simpa only [h_restrict] using hf_int.restrict (s := U)

/-- For a product weight `α g.1 * ψ g.2` on `G E ε = GInf E ε × Gf E ι`, the weighted integral of a
product function `a g.1 * b g.2` is the product of the weighted integrals over the two factors. -/
lemma integral_withDensity_mul_eq_mul {α : GInf E ε → ENNReal} (hα : Measurable α)
    {ψ : Gf E ι → NNReal} (hψ : Measurable ψ) (a : GInf E ε → ℂ) (b : Gf E ι → ℂ) :
    ∫ t : G E ε, a t.1 * b t.2 ∂volume.withDensity (fun g : G E ε ↦ α g.1 * ψ g.2) =
      (∫ g : GInf E ε, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g := by
  rw [volume_eq_prod, ← prod_withDensity hα hψ.coe_nnreal_ennreal, integral_prod_mul,
    integral_withDensity_eq_integral_smul hψ]

/-- Let `Y` be a grading of the hermitian space `V`, with Bessel subgroup `Y.besselGroup` of
`G E ε`, finite part `Y.besselFin` and rational points `Y.ratBessel`. Given a level `A` and a
function `a` on `GInf E ε`, there is a constant `κ` with the following property. For every level
`J`, finite set `T ⊆ Gf E ι ⧸ J` (the "cut"), function `f` on `G E ε` and function `b` on
`Gf E ι ⧸ J`, the integral of `f` over the quotient of `G E ε` by `Y.ratBessel` is
`κ * ∑ t ∈ T, b t / m t`, where `m t = coverMultiplicity Y.besselFin A T t` counts the classes of
`r ∈ Y.besselFin` modulo `A` with `r⁻¹ • t ∈ T`, whenever:
* `hf_cont`, `hf_rat`, `hf_int`: `f` is continuous, left invariant under `Y.ratBessel` (`FixesLeft`)
  and integrable for `Y.ratBessel.quotMeasure`, the measure of integration over the quotient;
* `hT_stable`: `T` is stable under `Y.besselFin ⊓ A`;
* `hf_supp`: `m ≠ 0` at the finite part of each point where `f ≠ 0`;
* `h_period`: at each `t` with finite part in `T`, the integral of `r ↦ f (r * t)` over
  `Y.besselGroup` modulo `Y.ratBessel` is the index `stdLevelIndex J` of `J` in `stdLevel E ι` times
  `a t.1 * b t.2`. -/
lemma _root_.New.Grading.exists_integral_eq_sum_over_cut (A : Subgroup (Gf E ι)) [hA : IsLevel A]
    (a : GInf E ε → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup (Gf E ι)} [IsLevel J] {T : Finset (Gf E ι ⧸ J)} {f : G E ε → ℂ}
      (b : Gf E ι ⧸ J → ℂ) (_hf_cont : Continuous f) (_hf_rat : Y.ratBessel.FixesLeft f)
      (_hf_int : Integrable f Y.ratBessel.quotMeasure)
      (_hT_stable : ∀ p : Y.besselFin, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T)
      (_hf_supp : ∀ g : G E ε, f g ≠ 0 → coverMultiplicity Y.besselFin A T g.2 ≠ 0)
      (_h_period : ∀ t : G E ε, ↑t.2 ∈ T → ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure =
        stdLevelIndex J * (a t.1 * b t.2)),
      ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
        κ * ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t := by
  -- From a cutoff `β` for `Y.besselGroup` acting on `G E ε` we build a weight `α g.1 * ψ g.2`
  -- whose integral over each orbit is `1` on `U = {coverMultiplicity ≠ 0}` and `0` off it.
  -- Unfolding in stages turns the integral into the weighted integral of the period; this
  -- factors, and the finite part is a sum over `T`.
  -- `η` is the Haar measure on `Y.besselFin` that gives `Y.besselFin ⊓ A` mass one.
  let K : TopologicalSpace.PositiveCompacts Y.besselFin :=
    ⟨⟨A.subgroupOf Y.besselFin, hA.isCompact.preimage_val⟩,
      ⟨1, hA.isOpen.preimage_val.interior_eq.ge A.one_mem⟩⟩
  let η : Measure Y.besselFin := haarMeasure K
  obtain ⟨β, hβ_meas, hβ⟩ : ∃ β : G E ε → ENNReal, Measurable β ∧
      ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1 :=
    (hasCutoff_of_proper : HasCutoff (haar : Measure Y.besselGroup) (G E ε)).out
  let α (g : GInf E ε) : ENNReal := ∫⁻ u : Y.besselFin, β (g, u) ∂η
  refine ⟨∫ g, a g ∂volume.withDensity α, ?_⟩
  intro J hJ T f b hf_cont hf_rat hf_int hT_stable hf_supp h_period
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  let ψ : Gf E ι ⧸ J → NNReal :=
    indicator T fun t ↦ (coverMultiplicity Y.besselFin A T t : NNReal)⁻¹
  have hψ_meas : Measurable fun g : Gf E ι ↦ ψ g := Continuous.measurable (by fun_prop)
  let w (g : G E ε) : ENNReal := α g.1 * ψ g.2
  have hw_meas : Measurable w := by fun_prop
  let U : Set (G E ε) := {g | coverMultiplicity Y.besselFin A T g.2 ≠ 0}
  have hU : MeasurableSet U := (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have h_orbit (t : G E ε) : ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t :=
    calc
      _ = ∫⁻ u : Y.besselFin, ψ (u⁻¹ • (t.2 : Gf E ι ⧸ J)) ∂η :=
        lintegral_besselGroup_cutoff_mul hβ_meas hβ η hψ_meas.coe_nnreal_ennreal t
      _ = _ := lintegral_indicator_inv_coverMultiplicity haarMeasure_self hT_stable t.2
  have h_index : stdLevelIndex J ≠ 0 := isCompact_stdLevel.relIndex_ne_zero hJ.isOpen
  have h_finite_part : ∫ g : Gf E ι, ψ g • b g = (stdLevelIndex J : ℂ)⁻¹ *
      ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t :=
    (integral_indicator_smul_quotient T _ b).trans (by simp)
  calc
    _ = ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w :=
      integral_quotMeasure_eq_integral_withDensity hw_meas hU h_orbit hf_cont.measurable hf_rat
        hf_int fun g hg ↦ not_imp_comm.1 (hf_supp g) hg
    -- The weight vanishes unless `t.2 ∈ T`, where `h_period` gives the period.
    _ = ∫ t : G E ε, (stdLevelIndex J : ℂ) * (a t.1 * b t.2) ∂volume.withDensity w := by
      refine integral_congr_ae ((ae_withDensity_iff hw_meas).2 (.of_forall fun t ht ↦ ?_))
      exact h_period t (by_contra fun h ↦ ht (by simp [w, ψ, h]))
    _ = stdLevelIndex J * ((∫ g, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g) := by
      rw [integral_const_mul, integral_withDensity_mul_eq_mul (by fun_prop) hψ_meas a fun g ↦ b g]
    _ = _ := by
      rw [h_finite_part]
      field_simp

end Bessel

end New.Seesaw

end GrhPort5

-- Lib.Weil.Periods.Unfolding
section GrhPort6

/-!
# One step of the seesaw unfolding of the theta integral over the Bessel group

This file unfolds the period of an equivariant function `W` (`New.Grading.IsEquivariant`) on the
Bessel group `New.Grading.besselGroup` of `Y` against the theta kernel, where the strings of `Y`
and `Y'` have lengths `s` and `s - 1`. The theta kernel at `(r, h)` is `θ` of the translate
`twistedPairWeil α (r, h) Φ`; it is expanded in constant terms indexed by rational maps `V → V'`
modulo those of degree at least zero (`New.Grading.nonnegMaps`). Over a set of classes that is
stable under the rational points of the Bessel group and in which no chosen representative survives
(`New.Grading.Survives`), the sum of the terms integrates to zero. Hence only the translates of
`𝒞 = New.Grading.agreeingClasses` by the rational points of `U(V')` contribute. This writes the
period as a sum of values of `New.Grading.unfoldStep`, and its integral against a rapidly decreasing
automorphic `y` as an integral of `New.Grading.unfoldStep` times `y`.

## Main definitions and results

* `New.Grading.hasSum_unfoldStep`: for `W` equivariant, the period of `W` against the theta kernel
  at `h` is the sum of the values of `New.Grading.unfoldStep` at `γ h` over the rational points `γ`
  of `U(V')`, modulo those of `Y'.besselGroup` on the left.
* `New.Grading.integral_besselGroup_unfold`: the period of `W` against the theta integral of a
  rapidly decreasing automorphic `y` unfolds to the integral of `New.Grading.unfoldStep` times `y`
  modulo the rational points of `Y'.besselGroup`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Grading.ratBessel`: The rational points of U(V) that lie in the Bessel (Fourier–Jacobi)
  subgroup of the grading Y.
* `New.Grading.constTerm`: the constant term of `f` at `w` along the maps of positive degree.
* `New.Grading.unfoldStep`: the function `h ↦ ∫ W(r) * Y.constTermAtStringMap Y' α f r h dr` on
  U(V′)(𝔸), integrated over the Bessel group of `Y` modulo its rational points.
* `New.Grading.agreeingClasses`: the set `𝒞` of classes whose chosen representative agrees with
  `T = Y.stringMap Y'` (`New.Grading.AgreesWithStringMap`).

## Relation to the literature

Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step).
Here the setting is unitary pairs and hook orbits with a definite complement, and the Bessel and
Fourier–Jacobi cases are treated together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, and the unfolded
integral converges absolutely. Source: B. Wang Peng Jun, Global theta lifting and automorphic
periods associated to nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5;
for the local case, R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K.
Morimoto, Math. Ann. 391 (2025) §3.
-/

noncomputable section

/-- Suppose that for every `y` in `C`, the point `γ • y` lies in `C` exactly when `γ` lies in `S`,
and let `D` be the union of the translates of `C`. Then `(q, y) ↦ q.out • y` is a bijection from the
pairs of a left coset of `S` and a point of `C` onto `D`. -/
lemma New.exists_equiv_quotient_prod_block {Λ Y : Type*} [Group Λ] [MulAction Λ Y] {S : Subgroup Λ}
    {C D : Set Y} (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) :
    ∃ e : (Λ ⧸ S) × C ≃ D, ∀ (q : Λ ⧸ S) (y : C), (e (q, y) : Y) = q.out • (y : Y) := by
  let f (p : (Λ ⧸ S) × C) : D := ⟨p.1.out • (p.2 : Y), (hD _).2 ⟨p.1.out⁻¹, by simp⟩⟩
  have f_inj : Function.Injective f := by
    rintro ⟨q, y⟩ ⟨q', y'⟩ h_eq
    have h_smul : q.out • (y : Y) = q'.out • (y' : Y) := congrArg Subtype.val h_eq
    have h_mem : q.out⁻¹ * q'.out ∈ S :=
      (hC _ _ y'.2).1 (by simp [mul_smul, ← h_smul])
    obtain rfl : q = q' := by simpa using QuotientGroup.eq.2 h_mem
    exact Prod.ext rfl (Subtype.ext (MulAction.injective _ h_smul))
  have f_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨γ, hγ⟩ := (hD y).1 hy
    let q : Λ ⧸ S := (γ⁻¹ : Λ)
    have h_mem : q.out⁻¹ * γ⁻¹ ∈ S := QuotientGroup.eq.1 q.out_eq'
    have h_block : q.out⁻¹ • y ∈ C := by simpa [mul_smul] using (hC _ _ hγ).2 h_mem
    exact ⟨(q, ⟨q.out⁻¹ • y, h_block⟩), Subtype.ext (smul_inv_smul q.out y)⟩
  exact ⟨.ofBijective f ⟨f_inj, f_surj⟩, fun _ _ ↦ rfl⟩

namespace New.Grading

open Subgroup MeasureTheory Set MulAction ProbabilityTheory Space QuotientAddGroup Subtype ENNReal
  ContinuousLinearMap

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s} (Y' : Grading V' N X' (s - 1)) [WeilData E]
  (α : ∀ (n : Type) [Fintype n], AutChar E) (Φ : 𝒮 (V.hom V')) {W : Y.besselGroup → ℂ} {d : ι' → ℤ}

/-- For a pair `p = (γ, δ)` of rational points, the substitution `w ↦ δ w γ⁻¹` on rational maps
`V → V'`, with `γ` and `δ` in rational coordinates. -/
noncomputable def ratSubst (p : Y.ratBessel × V'.ratParabolic d) :
    ratMatrices E ι' ι →+ ratMatrices E ι' ι :=
  .mk' (fun w ↦ ⟨V'.ratCoordMatrix p.2 * (w.1 * V.ratCoordMatrix p⁻¹.1),
    mul_mem_ratMatrices p⁻¹.1.2.1 p.2.2.1 w.2⟩) (by simp [Matrix.add_mul, Matrix.mul_add])

section

omit [WeilData E]

/-- The substitution `w ↦ δ w γ⁻¹` keeps the maps of degree `≥ 0`. -/
lemma nonnegMaps_le_comap_ratSubst (p : Y.ratBessel × V'.ratParabolic d) :
    Y.nonnegMaps d ≤ (Y.nonnegMaps d).comap (ratSubst p) := fun w hw ↦ by
  obtain ⟨-, δ_tri⟩ := p.2.property
  obtain ⟨-, γ_bessel⟩ := p⁻¹.1.property
  have h_left : HasDegreeGe d d 0 (V'.ratCoordMatrix p.2) := fun _ _ _ ↦ δ_tri (by lia)
  have h_right : HasDegreeGe Y.gradeOf Y.gradeOf 0 (V.ratCoordMatrix p⁻¹.1) :=
    Y.hasDegreeGe_zero_of_mem_besselGroup γ_bessel
  exact h_left.mul (HasDegreeGe.mul hw h_right le_rfl) le_rfl

/-- A pair `(γ, δ)` acts on the classes of rational maps by `w ↦ δ w γ⁻¹`. -/
noncomputable instance :
    MulAction (Y.ratBessel × V'.ratParabolic d) (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) where
  smul p := map _ _ (ratSubst p) (nonnegMaps_le_comap_ratSubst p)
  one_smul := by simp [forall_mk, HSMul.hSMul, ratSubst]
  mul_smul := by simp [forall_mk, HSMul.hSMul, ratSubst, Matrix.mul_assoc]

/-- The chosen representative of `(γ, δ) • w` lies in the class of `δ w γ⁻¹`, formed with the
chosen representative of `w`. -/
lemma mk_out_smul (p : Y.ratBessel × V'.ratParabolic d) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
    ((p • w).out : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = ratSubst p w.out :=
  (p • w).out_eq'.trans (congrArg _ w.out_eq'.symm)

omit [Fintype X'] in
/-- If `d ≤ Y'.gradeOf ⊔ 0`, the class `(γ, δ) • w` agrees with `T = Y.stringMap Y'` exactly if
`δ w γ⁻¹` does. -/
lemma agreesWithStringMap_out_smul (hd_le : d ≤ Y'.gradeOf ⊔ 0)
    (p : Y.ratBessel × V'.ratParabolic d) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
    Y.AgreesWithStringMap Y' (p • w).out ↔
      Y.AgreesWithStringMap Y' (V'.ratCoordMatrix p.2 * (w.out.1 * V.ratCoordMatrix p⁻¹.1)) :=
  agreesWithStringMap_congr_rat hd_le (mk_out_smul p w)

end

variable (W) in
/-- The term of the class `w`: the value `W r` times the constant term, at the chosen
representative of `w`, of the twisted Weil translate of `Φ` by `(r, h)`. For weights `d` odd under
`Y'.stringReversal` any representative gives the same value (`constTerm_out`). -/
noncomputable def classTerm (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) (h : G E ε')
    (r : Y.besselGroup) : ℂ :=
  W r * Y.constTerm d (twistedPairWeil α (r.1, h) Φ) w.out

/-- For `W` equivariant and `d` odd, the term of a class is jointly continuous in `(h, r)`. -/
lemma continuous_classTerm (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
    Continuous ↿(classTerm α Φ W w) := by
  -- The constant term is a continuous linear form of the datum.
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  have W_cont : Continuous W := hW.continuous
  unfold classTerm
  simp only [constTerm_eq_theta_zeroTerm D h_frame]
  fun_prop

/-- For `W` equivariant and `d` odd, rational pairs permute the terms: the term of `(γ, δ) • w` at
`(δ h, γ r)` is the term of `w` at `(h, r)`. -/
lemma classTerm_smul (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (γ : Y.ratBessel) (δ : V'.ratParabolic d)
    (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) (h : G E ε') (r : Y.besselGroup) :
    classTerm α Φ W ((γ, δ) • w) (δ * h) (Subgroup.inclusion inf_le_right γ * r) =
      classTerm α Φ W w h r := by
  -- The constant term may be read at `δ w γ⁻¹`, and translating by `(γ, δ)` substitutes back.
  rw [classTerm, hW.rat_mul _ γ.2.1 r, constTerm_congr_rat hd _ _ (mk_out_smul (γ, δ) w)]
  simp [classTerm, ratSubst, constTerm_mul_of_mem_ratBessel hd γ.2 δ.2, Matrix.mul_assoc,
    ← map_mul, ← (V'.ratCoordMatrix _⁻¹).mul_assoc]

/-- Let `W` on the Bessel group of `Y` be equivariant (`New.Grading.IsEquivariant`) and let the
weights `d` be odd under `Y'.stringReversal`. The sum of the norms of the terms
`classTerm α Φ W w h r` over any set `S` of classes of rational maps is at most a constant times the
operator norm of the Weil action of `(1, δ h)`, for every `δ` in `V'.ratParabolic d` (the rational
points that do not lower `d`), uniformly in `r`. -/
lemma exists_tsum_enorm_classTerm_le (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ a : NNReal, ∀ (h : G E ε') (δ : V'.ratParabolic d)
      (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) (r : Y.besselGroup),
      ∑' w : S, ‖classTerm α Φ W w.1 h r‖ₑ ≤ ‖pairWeil V V' (α ι) (α ι') (1, δ * h)‖ₑ * a := by
  -- The norms of the constant terms of any datum `Ψ` have sum at most `b ‖Ψ‖`. Every `r` has a
  -- rational translate `γ * r` in the compact set `K`, and for `r` in `K` the datum
  -- `W r • twistedPairWeil α (r, 1) Φ` has norm at most `a`.
  have W_cont : Continuous W := hW.continuous
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  obtain ⟨b, hb⟩ : ∃ b : NNReal, ∀ Ψ : 𝒮 (V.hom V'),
      ∑' w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d, ‖Y.constTerm d Ψ w.out‖ₑ ≤ b * ‖Ψ‖ₑ :=
    Y.exists_tsum_enorm_constTerm_le hd
  obtain ⟨K, hK, K_covers⟩ := Y.isCocompact_ratBessel
  obtain ⟨a, ha⟩ : BddAbove
      ((fun r : Y.besselGroup ↦ ‖W r • twistedPairWeil α (r.1, 1) Φ‖₊) '' K) :=
    hK.bddAbove_image (by with_reducible fun_prop)
  refine ⟨b * a, fun h δ S r ↦ ?_⟩
  obtain ⟨γ, γ_rat, γ_mem⟩ := K_covers r
  let γ₀ : Y.ratBessel := ⟨γ, γ_rat⟩
  set ρ : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V.hom V') := pairWeil V V' (α ι) (α ι') (1, δ * h) with hρ
  set Ψ : 𝒮 (V.hom V') := W (γ * r) • twistedPairWeil α ((γ * r).1, 1) Φ with hΨ
  have Ψ_le : ‖Ψ‖ₑ ≤ a := ENNReal.coe_le_coe.2 (ha ⟨γ * r, γ_mem, rfl⟩)
  -- The constant term is linear in the datum, and `(1, δ h) (γ r, 1) = (γ r, δ h)`.
  have term_eq (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
      classTerm α Φ W w (δ * h) (γ * r) = Y.constTerm d (ρ Ψ) w.out := by
    simp [hρ, hΨ, classTerm, constTerm_eq_theta_zeroTerm D h_frame, rep_apply_apply]
  calc _ = ∑' w : S, ‖classTerm α Φ W ((γ₀, δ) • w.1) (δ * h) (γ * r)‖ₑ :=
        tsum_congr fun w ↦ congrArg _ (classTerm_smul Y' α Φ hW hd γ₀ δ w h r).symm
    _ ≤ ∑' w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d, ‖classTerm α Φ W w (δ * h) (γ * r)‖ₑ :=
        tsum_comp_le_tsum_of_injective (MulAction.injective (γ₀, δ)).injOn.injective
          fun w ↦ ‖classTerm α Φ W w (δ * h) (γ * r)‖ₑ
    _ ≤ b * ‖ρ Ψ‖ₑ := by simpa only [term_eq] using hb (ρ Ψ)
    _ ≤ b * (‖ρ‖ₑ * a) := by grw [ρ.le_opENorm, Ψ_le]
    _ = ‖ρ‖ₑ * (b * a : NNReal) := by rw [ENNReal.coe_mul, mul_left_comm]

/-- For `W` equivariant and `d` odd, the sum of the norms of the terms has finite integral for
`Y.besselMeasure`. -/
lemma lintegral_tsum_enorm_classTerm_lt_top (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) :
    ∫⁻ r : Y.besselGroup, ∑' w : S, ‖classTerm α Φ W w.1 h r‖ₑ ∂Y.besselMeasure < ∞ := by
  obtain ⟨a, ha⟩ := exists_tsum_enorm_classTerm_le Y' α Φ hW hd
  exact IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal Y.besselMeasure ⟨_, ha h 1 S⟩

/-- For `W` equivariant and `d` odd, the terms can be integrated one by one: their integrals add up
to the integral of the sum. -/
lemma hasSum_integral_classTerm (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) :
    HasSum (fun w : S ↦ ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure)
      (∫ r : Y.besselGroup, ∑' w : S, classTerm α Φ W w.1 h r ∂Y.besselMeasure) := by
  have term_cont (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) : Continuous ↿(classTerm α Φ W w) :=
    continuous_classTerm Y' α Φ hW hd w
  exact hasSum_integral_of_lintegral_tsum_lt_top
    (lintegral_tsum_enorm_classTerm_lt_top Y' α Φ hW hd h S)

/-- Let `W` be equivariant and `d` odd. If the chosen representative of `w` does not survive
(`New.Grading.Survives`), left translation by some `u` multiplies the term of `w` by a constant
`c ≠ 1` of modulus one. -/
lemma exists_classTerm_mul_eq_of_not_survives (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d} (h_killed : ¬Y.Survives Y' d w.out) :
    ∃ (u : Y.besselGroup) (c : ℂ), ‖c‖ = 1 ∧ c ≠ 1 ∧
      ∀ r : Y.besselGroup, classTerm α Φ W w h (u * r) = c • classTerm α Φ W w h r := by
  obtain ⟨u, hu, ⟨u_deg, wu_deg⟩, phase_ne⟩ : ∃ u ∈ Y.unipotent,
      (HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) ∧
        HasDegreeGe d Y.gradeOf 1 (w.out.1 * (V.ratCoordMatrix u - 1))) ∧
      V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') ≠
        V.homBicharacter V' (w.out.1 * V.ratCoordMatrix u) w.out := by
    simpa only [not_forall, exists_prop] using h_killed
  -- The constant is the quotient of the two phases (`IsEquivariant.unipotent_mul_constTerm`).
  let u' : Y.besselGroup := ⟨u, Y.unipotent_le_besselGroup hu⟩
  exact ⟨u', _, by simp [Heisenberg.norm_eq_one], div_ne_one_of_ne phase_ne,
    fun r ↦ hW.unipotent_mul_constTerm hd (u := u') u_deg wu_deg r h⟩

/-- Let `W` on `Y.besselGroup` be equivariant (`New.Grading.IsEquivariant`) and let `d` be odd under
`Y'.stringReversal`. Let `S` be a set of classes of rational matrices modulo `Y.nonnegMaps d` that
is stable under `Y.ratBessel` and such that no chosen representative survives
(`New.Grading.Survives`). Then for every `h`, the sum over `S` of the terms `classTerm α Φ W w h`
(`W r` times a constant term of the Weil translate of `Φ`) has integral `0` for
`Y.besselMeasure`. -/
lemma integral_tsum_classTerm_eq_zero (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    {S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)} (h_killed : ∀ w ∈ S, ¬Y.Survives Y' d w.out)
    (h_stable : ∀ w ∈ S, ∀ γ : Y.ratBessel, (γ, (1 : V'.ratParabolic d)) • w ∈ S) :
    ∫ r : Y.besselGroup, ∑' w : S, classTerm α Φ W w.1 h r ∂Y.besselMeasure = 0 := by
  have term_cont (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) : Continuous ↿(classTerm α Φ W w) :=
    continuous_classTerm Y' α Φ hW hd w
  -- `Y.ratBessel` acts on `S`, and embeds by `i` in the Bessel group; the terms are equivariant.
  let := compHom (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) (.inl Y.ratBessel (V'.ratParabolic d))
  let Z : SubMulAction Y.ratBessel (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :=
    ⟨S, fun γ w hw ↦ h_stable w hw γ⟩
  let i : Y.ratBessel →* Y.besselGroup := Subgroup.inclusion inf_le_right
  have term_smul (γ : Y.ratBessel) (w : Z) (r : Y.besselGroup) :
      classTerm α Φ W (γ • w : Z).1 h (i γ * r) = classTerm α Φ W w.1 h r := by
    change classTerm α Φ W ((γ, (1 : V'.ratParabolic d)) • w.1) h _ = _
    simpa using classTerm_smul Y' α Φ hW hd γ 1 w h r
  -- Each orbit unfolds to an integral over the quotient by the stabiliser; there left translation
  -- by some `u` multiplies the term by a constant `c ≠ 1` of modulus one.
  have orbit_zero (q : Quot (orbitRel Y.ratBessel Z)) : ∑' w : Quot.mk _ ⁻¹' {q},
      ∫ r : Y.besselGroup, classTerm α Φ W (w.1 : Z).1 h r ∂Y.besselMeasure = 0 := by
    obtain ⟨o⟩ := q
    obtain ⟨u, c, c_norm, c_ne, twist⟩ :=
      exists_classTerm_mul_eq_of_not_survives Y' α Φ hW hd h (h_killed _ o.2)
    -- The stabiliser is written as an intersection so that it is seen to be discrete.
    have stab_eq : (stabilizer Y.ratBessel o).map i =
        Y.ratBessel.subgroupOf Y.besselGroup ⊓ (stabilizer Y.ratBessel o).map i :=
      right_eq_inf.2 ((map_le_range ..).trans (inclusion_range _).le)
    have mem_orbit (w : Z) :
        w ∈ Quot.mk (orbitRel Y.ratBessel Z) ⁻¹' {Quot.mk _ o} ↔ o ∈ orbit Y.ratBessel w :=
      Quotient.eq.trans comm
    obtain ⟨fixes, unfold⟩ := integral_tsum_orbit (μ := .haar)
      (k := fun w : Z ↦ classTerm α Φ W w.1 h) (inclusion_injective _) (inclusion_range _)
      (by fun_prop) term_smul stab_eq mem_orbit
    obtain ⟨-, -, sum_eq⟩ := unfold (.inl (lintegral_tsum_enorm_classTerm_lt_top Y' α Φ hW hd h S))
    exact sum_eq.trans
      (integral_quotMeasure_eq_zero_of_twist _ fixes (by fun_prop) c_norm c_ne twist)
  -- Integrate term by term and group the terms by orbits.
  rw [← ((hasSum_integral_classTerm Y' α Φ hW hd h S).tsum_fiberwise
    (Quot.mk (orbitRel Y.ratBessel Z))).tsum_eq]
  exact (tsum_congr orbit_zero).trans tsum_zero

/-- Let `W` be equivariant and `d` odd. Let `A ⊆ B` be sets of classes such that `B \ A` is stable
under `Y.ratBessel` and no chosen representative of a class in `B \ A` survives
(`New.Grading.Survives`). Then `B \ A` may be dropped: the sum over `A` of the integrals of the
terms is the integral of the sum over `B`. -/
lemma tsum_integral_eq_of_not_survives (hW : Y.IsEquivariant W)
    (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (h : G E ε')
    {A B : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)} (hAB : A ⊆ B)
    (h_killed : ∀ w ∈ B \ A, ¬Y.Survives Y' d w.out)
    (h_stable : ∀ w ∈ B \ A, ∀ γ : Y.ratBessel, (γ, (1 : V'.ratParabolic d)) • w ∈ B \ A) :
    ∑' w : A, ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      ∫ r : Y.besselGroup, ∑' w : B, classTerm α Φ W w.1 h r ∂Y.besselMeasure := by
  -- Integrate term by term over `A`, `B \ A` and `B`; the part over `B \ A` is zero.
  let period (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) : ℂ :=
    ∫ r, classTerm α Φ W w h r ∂Y.besselMeasure
  let total (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) : ℂ :=
    ∫ r, ∑' w : S, classTerm α Φ W w.1 h r ∂Y.besselMeasure
  have termwise (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d)) :
      HasSum (fun w : S ↦ period w) (total S) :=
    hasSum_integral_classTerm Y' α Φ hW hd h S
  have dropped : total (B \ A) = 0 :=
    integral_tsum_classTerm_eq_zero Y' α Φ hW hd h h_killed h_stable
  have split : HasSum (fun w : ↥(A ∪ B \ A) ↦ period w) (total A + total (B \ A)) :=
    HasSum.add_disjoint (f := period) disjoint_sdiff_right (termwise A) (termwise (B \ A))
  rw [union_sdiff_cancel hAB, dropped, add_zero] at split
  exact (termwise A).tsum_eq.trans (split.unique (termwise B))

variable (Y) in
/-- For the weights `d = 0`, the union of the translates of `𝒞` by the rational points of `U(V')`:
the classes that some rational `δ` moves into `𝒞`. -/
def agreeingTranslates : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) :=
  {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0 |
    ∃ δ : V'.ratParabolic 0, ((1 : Y.ratBessel), δ) • w ∈ Y.agreeingClasses Y' 0}

omit [WeilData E] in
/-- For `d ≤ Y'.gradeOf ⊔ 0`, a pair `p = (γ, δ)` keeps a class of `𝒞 = Y.agreeingClasses Y' d`
in `𝒞` exactly if `δ` lies in the Bessel group of `Y'`. -/
lemma smul_mem_agreeingClasses_iff (hd_le : d ≤ Y'.gradeOf ⊔ 0)
    (p : Y.ratBessel × V'.ratParabolic d) {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d}
    (hw : w ∈ Y.agreeingClasses Y' d) :
    p • w ∈ Y.agreeingClasses Y' d ↔ (p.2 : G E ε') ∈ Y'.besselGroup := by
  have h_inv : (p⁻¹.1 : G E ε) ∈ Y.besselGroup := (mem_inf.1 p⁻¹.1.property).right
  exact (agreesWithStringMap_out_smul Y' hd_le p w).trans
    (Y.agreesWithStringMap_mul_iff Y' h_inv hw p.2)

include Y' in
/-- For the weights `d = 0`, the terms of all classes add up to `W r` times the theta kernel. -/
lemma tsum_classTerm (h : G E ε') (r : Y.besselGroup) :
    ∑' w : (univ : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0)), classTerm α Φ W w.1 h r =
      W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) := by
  simp [classTerm, tsum_mul_left,
    (tsum_univ _).trans (Y.hasSum_constTerm_out (Y' := Y') (d := 0) (by simp)).tsum_eq]

/-- Take the weights `d = 0` and `W` equivariant. Only the classes in `Y.agreeingTranslates Y'`, the
rational translates of the classes that agree with `T = Y.stringMap Y'`, contribute: the integrals
of their terms `classTerm α Φ W w h` add up to the period of `W` against the theta kernel. -/
lemma tsum_agreeingTranslates (hW : Y.IsEquivariant W) (h : G E ε') :
    ∑' w : Y.agreeingTranslates Y', ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      ∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) ∂Y.besselMeasure := by
  have h_killed : ∀ w ∈ univ \ Y.agreeingTranslates Y', ¬Y.Survives Y' 0 w.out := by
    -- If `w` survives, some rational `δ` makes `δ w` agree with `T`.
    rintro w ⟨-, hw⟩ survives
    obtain ⟨δ, δ_rat, agrees⟩ : ∃ δ ∈ V'.Γ,
        Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w.out : Matrix ι' ι (𝔸 E))) :=
      Y.exists_agreesWithStringMap Y' w.out w.out.property survives
    let δ₀ : V'.ratParabolic 0 := ⟨δ, δ_rat, nofun⟩
    have δ₀_smul : ((1 : Y.ratBessel), δ₀) • w ∈ Y.agreeingClasses Y' 0 :=
      (agreesWithStringMap_out_smul Y' (by simp) (1, δ₀) w).2 (by simpa using agrees)
    exact hw ⟨δ₀, δ₀_smul⟩
  have h_stable : ∀ w ∈ univ \ Y.agreeingTranslates Y', ∀ γ : Y.ratBessel,
      (γ, (1 : V'.ratParabolic 0)) • w ∈ univ \ Y.agreeingTranslates Y' := by
    -- If `(γ, δ) • w` agrees with `T`, so does `(1, δ) • w`: apply `(γ⁻¹, 1)`.
    rintro w ⟨-, hw⟩ γ
    refine ⟨mem_univ _, fun ⟨δ, hδ⟩ ↦ hw ⟨δ, ?_⟩⟩
    simpa [smul_smul] using smul_mem_agreeingClasses_iff Y' (by simp) (γ⁻¹, 1) hδ
  simp only [← tsum_classTerm Y' α Φ]
  exact tsum_integral_eq_of_not_survives Y' α Φ hW (by simp) h (subset_univ _) h_killed h_stable

/-- For `W` equivariant, the integrals of the terms of `𝒞` add up to `Y.unfoldStep Y' α Φ W h`:
expanded again for the weights `Y'.gradeOf`, only the class of `T` survives. -/
lemma tsum_integral_classTerm_agreeingClasses (hW : Y.IsEquivariant W) (h : G E ε') :
    ∑' w : Y.agreeingClasses Y' 0, ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      Y.unfoldStep Y' α Φ W h := by
  let T : ratMatrices E ι' ι := ⟨Y.stringMap Y', _, rfl⟩
  have T_mem : ↑T ∈ Y.agreeingClasses Y' Y'.gradeOf :=
    (agreesWithStringMap_congr_rat le_sup_left (out_eq' _)).2 fun _ _ _ _ ↦ rfl
  have T_fixed (γ : Y.ratBessel) :
      (γ, (1 : V'.ratParabolic Y'.gradeOf)) •
        (T : ratMatrices E ι' ι ⧸ Y.nonnegMaps Y'.gradeOf) = T :=
    eq_iff_sub_mem.2 (Y.hasDegreeGe_zero_mul_stringMap_mul_sub γ⁻¹.2.2 (one_mem _))
  calc _ = ∫ r, ∑' w : Y.agreeingClasses Y' 0, classTerm α Φ W w.1 h r ∂Y.besselMeasure :=
        (hasSum_integral_classTerm Y' α Φ hW (by simp) h _).tsum_eq
    _ = ∫ r, ∑' w : Y.agreeingClasses Y' Y'.gradeOf, classTerm α Φ W w.1 h r ∂Y.besselMeasure := by
        -- Both sums give the same Fourier coefficient, which does not depend on the weights.
        simp (disch := simp) only [classTerm, tsum_mul_left, Y.tsum_constTerm_agreesWithStringMap]
    _ = ∑' w : ({↑T} : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps Y'.gradeOf)),
          ∫ r, classTerm α Φ W w.1 h r ∂Y.besselMeasure := by
        refine (tsum_integral_eq_of_not_survives Y' α Φ hW Y'.gradeOf_stringReversal h
          (singleton_subset_iff.2 T_mem)
          (fun w ⟨agrees, ne_T⟩ survives ↦ ne_T ?_) fun w ⟨agrees, ne_T⟩ γ ↦ ?_).symm
        · -- A class of `𝒞` that survives is the class of `T`.
          exact w.out_eq'.symm.trans
            (eq_iff_sub_mem.2 (Y.hasDegreeGe_of_survives _ agrees survives))
        · -- `Y.ratBessel` keeps `𝒞` and fixes the class of `T`, so it moves no other class to it.
          exact ⟨(smul_mem_agreeingClasses_iff Y' le_sup_left _ agrees).2 (one_mem _),
            ((MulAction.injective _).ne ne_T).trans_eq (T_fixed γ)⟩
    _ = Y.unfoldStep Y' α Φ W h := by
        simp only [(hasSum_unique _).tsum_eq, default_coe_singleton, classTerm,
          constTerm_out Y'.gradeOf_stringReversal, unfoldStep, T]

/-- Let `W` be equivariant and `𝒞 = Y.agreeingClasses Y' 0`. The union of the translates of `𝒞` is
in bijection with the pairs of a left coset `q` of `Y'.ratBessel` in `V'.Γ` and a class `w` of `𝒞`,
such that the term of `(q, w)` at `h` is the term of `w` at `γ⁻¹ h`, where `γ` is the chosen
representative of `q`. -/
lemma exists_equiv_agreeingTranslates (hW : Y.IsEquivariant W) :
    ∃ e : (V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) × Y.agreeingClasses Y' 0 ≃ Y.agreeingTranslates Y',
      ∀ (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (w : Y.agreeingClasses Y' 0) (h : G E ε'),
        classTerm α Φ W (e (q, w)).1 h = classTerm α Φ W w.1 ((q.out : G E ε')⁻¹ * h) := by
  -- For `d = 0` the parabolic condition is empty, so `V'.Γ` acts on classes through `δ ↦ (1, δ)`.
  -- It keeps a class of `𝒞` in `𝒞` exactly on `Y'.ratBessel`, so the translates are blocks.
  have rat_le : V'.Γ ≤ V'.ratParabolic 0 := fun δ δ_rat ↦ ⟨δ_rat, nofun⟩
  let i : V'.Γ →* V'.ratParabolic 0 := Subgroup.inclusion rat_le
  let : MulAction V'.Γ (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) :=
    compHom _ ((MonoidHom.inr Y.ratBessel (V'.ratParabolic 0)).comp i)
  have smul_eq (δ : V'.Γ) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) :
      δ • w = ((1 : Y.ratBessel), i δ) • w := rfl
  have keeps_iff (δ : V'.Γ) (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0)
      (hw : w ∈ Y.agreeingClasses Y' 0) :
      δ • w ∈ Y.agreeingClasses Y' 0 ↔ δ ∈ Y'.ratBessel.subgroupOf V'.Γ :=
    (smul_mem_agreeingClasses_iff Y' (by simp) (1, i δ) hw).trans (and_iff_right δ.property).symm
  have translates_iff (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) :
      w ∈ Y.agreeingTranslates Y' ↔ ∃ δ : V'.Γ, δ • w ∈ Y.agreeingClasses Y' 0 := by
    constructor
    · rintro ⟨⟨δ, δ_rat, δ_parab⟩, hδ⟩
      exact ⟨⟨δ, δ_rat⟩, hδ⟩
    · rintro ⟨δ, hδ⟩
      exact ⟨i δ, hδ⟩
  obtain ⟨e, he⟩ := exists_equiv_quotient_prod_block keeps_iff translates_iff
  refine ⟨e, fun q w h ↦ funext fun r ↦ ?_⟩
  rw [he, smul_eq]
  simpa [i] using classTerm_smul Y' α Φ hW (by simp) 1 (i q.out) w ((q.out : G E ε')⁻¹ * h) r

/-- For `W` equivariant and every `h`, the period of `W` against the theta kernel at `h` is the sum
of the values of the unfolded function `Y.unfoldStep Y' α Φ W` at `γ h`, over `γ` in
`Y'.ratBessel \ V'.Γ`. Here `γ` is the inverse of the chosen representative of a left coset `q`. -/
lemma hasSum_unfoldStep (hW : Y.IsEquivariant W) (h : G E ε') :
    HasSum (fun q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ ↦
        Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h))
      (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) := by
  -- Only the translates of `𝒞` survive, and the integrals of the terms of one translate add up to
  -- one value of the unfolded function.
  obtain ⟨e, he⟩ := exists_equiv_agreeingTranslates Y' α Φ hW
  have all_translates : HasSum
      (fun w : Y.agreeingTranslates Y' ↦ ∫ r, classTerm α Φ W w.1 h r ∂Y.besselMeasure)
      (∫ r, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) ∂Y.besselMeasure) :=
    (hasSum_integral_classTerm Y' α Φ hW (by simp) h _).summable.hasSum_iff.2
      (tsum_agreeingTranslates Y' α Φ hW h)
  have one_translate (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) : HasSum
      (fun w : Y.agreeingClasses Y' 0 ↦ ∫ r, classTerm α Φ W (e (q, w)).1 h r ∂Y.besselMeasure)
      (Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h)) := by
    simp only [he]
    exact (hasSum_integral_classTerm Y' α Φ hW (by simp) _ _).summable.hasSum_iff.2
      (tsum_integral_classTerm_agreeingClasses Y' α Φ hW _)
  exact (e.hasSum_iff.2 all_translates).prod_fiberwise one_translate

include Y' in
/-- For the weights `d = 0`, an equivariant `W` and a rapidly decreasing `y`, the sums of the norms
of the terms times `y h` are bounded, uniformly in `h`, `r` and the set of classes. -/
lemma exists_tsum_enorm_classTerm_mul_le (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy_rapid : V'.IsRapid y) :
    ∃ c : NNReal, ∀ (h : G E ε') (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0))
      (r : Y.besselGroup), ∑' w : S, ‖classTerm α Φ W w.1 h r * y h‖ₑ ≤ c := by
  -- With `h` reduced, the growth of the Weil representation is absorbed by the decay of `y`.
  obtain ⟨a, ha⟩ := exists_tsum_enorm_classTerm_le Y' α Φ hW (d := 0) (by simp)
  obtain ⟨B, reduce⟩ : ∃ B : ℕ, ∀ h : G E ε', ∃ δ ∈ V'.Γ,
      ‖pairWeil V V' (α ι) (α ι') (1, δ * h)‖ ≤ 2 ^ B * V'.height h ^ B :=
    ((pairThetaKer V V' (α ι) (α ι')).eventually_exists_norm_omega_le_mul_height_pow 1).exists
  obtain ⟨C, decay⟩ : ∃ C : ℝ, ∀ h : G E ε', ‖y h‖ * V'.height h ^ B ≤ C := hy_rapid B
  refine ⟨(2 ^ B * C).toNNReal * a, fun h S r ↦ ?_⟩
  obtain ⟨δ, δ_rat, hδ⟩ := reduce h
  set ρ : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V.hom V') := pairWeil V V' (α ι) (α ι') (1, δ * h)
  have absorb : ‖y h‖ * ‖ρ‖ ≤ 2 ^ B * C := by grw [hδ, mul_left_comm, decay]
  calc _ = (∑' w : S, ‖classTerm α Φ W w.1 h r‖ₑ) * ‖y h‖ₑ := by
        simp only [enorm_mul, ENNReal.tsum_mul_right]
    _ ≤ ‖ρ‖ₑ * a * ‖y h‖ₑ := by grw [ha h ⟨δ, δ_rat, nofun⟩ S r]
    _ = .ofReal (‖y h‖ * ‖ρ‖) * a := by
        rw [ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_right_comm, mul_comm ‖ρ‖ₑ]
    _ ≤ .ofReal (2 ^ B * C) * a := by gcongr

/-- For an equivariant `W` and a rapidly decreasing `y`, the sum over `γ` in `Y'.ratBessel \ V'.Γ`
of the norms of `Y.unfoldStep Y' α Φ W (γ h) * y h` is at most a constant, independent of `h`, times
the (finite) total mass of `Y.besselMeasure`. -/
lemma exists_tsum_enorm_unfoldStep_mul_le (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy_rapid : V'.IsRapid y) :
    ∃ c : NNReal, ∀ h : G E ε', ∑' q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ,
      ‖Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h) * y h‖ₑ ≤ c * Y.besselMeasure univ := by
  -- Each value is a sum of integrals of terms over one translate of `𝒞`.
  have term_cont (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) : Continuous ↿(classTerm α Φ W w) :=
    continuous_classTerm Y' α Φ hW (by simp) w
  obtain ⟨c, bound⟩ : ∃ c : NNReal, ∀ (h : G E ε') (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0))
      (r : Y.besselGroup), ∑' w : S, ‖classTerm α Φ W w.1 h r * y h‖ₑ ≤ c :=
    exists_tsum_enorm_classTerm_mul_le Y' α Φ hW hy_rapid
  obtain ⟨e, he⟩ := exists_equiv_agreeingTranslates Y' α Φ hW
  refine ⟨c, fun h ↦ ?_⟩
  calc _ ≤ ∑' (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (w : Y.agreeingClasses Y' 0),
          ‖∫ r, classTerm α Φ W (e (q, w)).1 h r * y h ∂Y.besselMeasure‖ₑ := by
        simp only [he, ← tsum_integral_classTerm_agreeingClasses Y' α Φ hW, ← tsum_mul_right,
          integral_mul_const]
        exact ENNReal.tsum_le_tsum fun q ↦ enorm_tsum_le_tsum_enorm
    _ = ∑' w : Y.agreeingTranslates Y',
          ‖∫ r, classTerm α Φ W w.1 h r * y h ∂Y.besselMeasure‖ₑ := by
        rw [← e.tsum_eq, ENNReal.tsum_prod']
    _ ≤ ∑' w : Y.agreeingTranslates Y',
          ∫⁻ r, ‖classTerm α Φ W w.1 h r * y h‖ₑ ∂Y.besselMeasure :=
        ENNReal.tsum_le_tsum fun w ↦ enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ r, ∑' w : Y.agreeingTranslates Y',
          ‖classTerm α Φ W w.1 h r * y h‖ₑ ∂Y.besselMeasure := by
        rw [lintegral_tsum (by fun_prop)]
    _ ≤ ∫⁻ _, c ∂Y.besselMeasure := lintegral_mono (bound h _)
    _ = c * Y.besselMeasure univ := lintegral_const _

/-- Let `W` be a `ψ_U`-equivariant function on the Bessel group of `Y`, and let `y` be an
automorphic function of rapid decay on `U(V')(𝔸)`. Write `Y.unfoldStep Y' α Φ W h` for the integral
of `W r * Y.constTermAtStringMap Y' α Φ r h` over the Bessel group of `Y` modulo its rational
points. Then `h ↦ Y.unfoldStep Y' α Φ W h * y h` is integrable over `Y'.ratBessel \ U(V')(𝔸)`, and
its integral there equals `∫ W(r) ∫ θ(ω(r, h) Φ) y(h) dh dr`, where `ω = twistedPairWeil α`, `h`
runs over `V'.Γ \ U(V')(𝔸)` and `r` over the Bessel group of `Y` modulo its rational points. -/
lemma integral_besselGroup_unfold (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy : V'.IsAutomorphic y) (hy_rapid : V'.IsRapid y) :
    Integrable (fun h : G E ε' ↦ Y.unfoldStep Y' α Φ W h * y h) Y'.ratBessel.quotMeasure ∧
    ∫ r : Y.besselGroup, W r * ∫ h : G E ε',
        θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h ∂V'.quotMeasure ∂Y.besselMeasure =
      ∫ h : G E ε', Y.unfoldStep Y' α Φ W h * y h ∂Y'.ratBessel.quotMeasure := by
  -- Exchange the two integrals, write the period over the Bessel group as a sum over cosets
  -- (`hasSum_unfoldStep`), and unfold that sum.
  have y_cont : Continuous y := hy.continuous
  have unfold_cont : Continuous (Y.unfoldStep Y' α Φ W) := continuous_unfoldStep hW
  let k (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (h : G E ε') : ℂ :=
    Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h) * y h
  have k_meas (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) : Measurable (k q) :=
    Continuous.measurable (by fun_prop)
  have k_sum (h : G E ε') : ∑' q : (univ : Set (V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ)), k q h =
      (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) * y h :=
    (tsum_univ fun q ↦ k q h).trans ((hasSum_unfoldStep Y' α Φ hW h).mul_right (y h)).tsum_eq
  -- The term of a coset may be read at any representative, so `V'.Γ` permutes the terms.
  have k_eq (δ : V'.Γ) (h : G E ε') :
      k δ h = Y.unfoldStep Y' α Φ W ((δ : G E ε')⁻¹ * h) * y h := by
    have h_mem : (δ : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ).out⁻¹ * δ ∈
        Y'.ratBessel.subgroupOf V'.Γ := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    simpa [k, mul_assoc] using
      congrArg (· * y h) (unfoldStep_rat_mul _ h_mem ((δ : G E ε')⁻¹ * h))
  have k_smul (δ : V'.Γ) (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (h : G E ε') :
      k (δ • q) (δ * h) = k q h := by
    rw [← Quotient.mk_smul_out, k_eq]
    simp [k, mul_assoc, hy.rat_mul _ δ.2]
  have k_one : k (1 : V'.Γ) = fun h : G E ε' ↦ Y.unfoldStep Y' α Φ W h * y h :=
    funext fun h ↦ by simpa using k_eq 1 h
  have stab_eq : (stabilizer V'.Γ ((1 : V'.Γ) : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ)).map
      V'.Γ.subtype = Y'.ratBessel := by
    rw [stabilizer_quotient, subgroupOf_map_subtype, inf_of_le_left inf_le_left]
  have finite : ∫⁻ h, ∑' q, ‖k q h‖ₑ ∂V'.quotMeasure < ∞ := by
    obtain ⟨c, bound⟩ := exists_tsum_enorm_unfoldStep_mul_le Y' α Φ hW hy_rapid
    grw [bound]
    -- `withDensity_apply` would unfold the quotient measure, whose total mass is finite.
    simp [mul_lt_top_iff, -withDensity_apply]
  have : Countable (V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) := Quotient.countable
  obtain ⟨integrable, unfolded, -⟩ := integral_tsum_orbit_of_lt_top_or_integrable (μ := volume)
    (D := univ)
    val_injective V'.Γ.range_subtype k_meas k_smul stab_eq (fun q ↦ by simp [orbit_eq_univ])
    (.inl finite)
  simp only [k_sum, k_one] at integrable unfolded
  have product_integrable : Integrable (Function.uncurry fun h (r : Y.besselGroup) ↦
      W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h)
      (V'.quotMeasure.prod Y.besselMeasure) := by
    have W_cont : Continuous W := hW.continuous
    obtain ⟨c, bound⟩ := exists_tsum_enorm_classTerm_mul_le Y' α Φ hW hy_rapid
    refine ⟨(Continuous.measurable (by fun_prop)).aestronglyMeasurable,
      .of_bounded_enorm (C := c) coe_ne_top (.of_forall fun ⟨h, r⟩ ↦ ?_)⟩
    rw [Function.uncurry_apply_pair, ← tsum_classTerm Y' α Φ, ← tsum_mul_right]
    exact enorm_tsum_le_tsum_enorm.trans (bound h univ r)
  have fubini : ∫ r : Y.besselGroup, W r * ∫ h : G E ε',
        θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h ∂V'.quotMeasure ∂Y.besselMeasure =
      ∫ h : G E ε', (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) * y h ∂V'.quotMeasure := by
    simp only [← integral_const_mul, ← mul_assoc, ← integral_integral_swap product_integrable,
      integral_mul_const]
  exact ⟨integrable, fubini.trans unfolded⟩

end New.Grading

end

end GrhPort6

-- New.UpperBound.Seesaw.Frequency
section GrhPort7

/-!
# The shift at a nonzero constant term maps lattices into lattices

`Y` and `Y'` present the spaces `V` and `V'` as a block plus a string, of lengths `s` and `s - 1`,
and `sh = Y.stringMap Y'` is the shift between the strings, of degree `-1`.

* `New.Grading.IsGraded.mulVec_mem_of_homogeneous`: a homogeneous part of a map between graded
  lattices maps the first lattice into the second.
* `New.Grading.exists_mapsTo_lattice_hasDegreeGe_sub_smul_stringMap`: let the constant term of
  `t ⊗ f` at `sh` not vanish at `(x, x')`, with `f` fixed by the Heisenberg operators of
  `b Ô ^ (ι' × ι)`; then modulo degree at least `0` the multiple `(b̄ / α) sh` maps the lattice of
  `x` into that of `x'`.
* `New.Grading.smul_map_stringMapFin_latticePlus_le`: at graded points this multiple of `sh` maps
  `Λ'⁺` of the first point into `Λ'⁻` of the second.

Notions from other files:
* `Y.gradeOf` is the grade of a basis index: `0` on the block `X` and `s - 1 - 2 i` on the string
  vector `i`; `HasDegreeGe w' w d A` says that the entry `(p, q)` of `A` is `0` if
  `w' p < w q + d`.
* `V.lattice g`, for a finite point `g`, is the lattice `g Λ` in rational coordinates;
  `Y.latticePlus g` is its projection `Λ'⁺` to `X^⊥` and `Y.latticeMinus g` is its intersection
  `Λ'⁻` with `X^⊥`.
* `Y.mapDegree Y'.gradeOf (p, q)` is the degree of the entry `(p, q)`, and `Y.constTerm` is the
  constant term along the entries of positive degree.
* `matrixToVec` and `vecToMatrix` pass between matrices and vectors indexed by `ι' × ι`.
* `Y.IsGraded L` says that the lattice `L` contains each graded part of each of its vectors.
* `Y.constTermAtStringMap Y' μ F x x'` is the constant term at `sh`, for the weights `Y'.gradeOf`,
  of the Weil translate of `F` by `(x, x')`, twisted by the characters `μ`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open Matrix Pointwise Kronecker

noncomputable section

namespace New

open Seesaw Space WeilData

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s} {Y' : Grading V' N X' (s - 1)}

/-- Let `D` be a Witt decomposition of the Hermitian space `V` into two dual isotropic subspaces,
with bases indexed by `p`, and an isometric image of `V'` orthogonal to both. The columns of `D.k`
are the basis of the first isotropic subspace, and `D.isotropicBasisFin` is this basis over the
finite adeles, written in lattice coordinates. Its adjoint is `D.kᴴ * V.J * V.xFin`. -/
lemma Space.Splitting.conjTranspose_isotropicBasisFin {p : Type} [Fintype p] [DecidableEq p]
    (D : V.Splitting V' p) : D.isotropicBasisFinᴴ = (D.kᴴ * V.J).map (algebraMap E (𝔸f E)) *
      V.xFin.val := by
  -- By definition `D.isotropicBasisFin` is the finite component of the product `V.x⁻¹ * D.k` over
  -- the adeles.
  have h_frame : D.isotropicBasisFin = V.xFin⁻¹.val * D.k.map (algebraMap E (𝔸f E)) :=
    Matrix.map_mul (f := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  have h_dual : V.xFin⁻¹.valᴴ = V.J.map (algebraMap E (𝔸f E)) * V.xFin.val := by
    rw [← gram_inv_of_gram_eq gram_xFin, mul_one, Units.inv_mul_cancel_right]
  rw [h_frame, conjTranspose_mul, h_dual, Matrix.map_mul, Matrix.mul_assoc,
    conjTranspose_map _ fun a ↦ (star_algebraMap_finAdele a).symm]

namespace Grading

omit [Fintype X] in
/-- Let the bases of `V` and `V'` carry the integer grades `Y.gradeOf` and `Y'.gradeOf`, and let `W`
map a lattice `L` into a lattice `L'`, both graded. Then the part `T` of `W` of degree `e`, whose
entry `(p, q)` is that of `W` if the grade of `p` is that of `q` plus `e` and is `0` otherwise, also
maps `L` into `L'`. -/
lemma IsGraded.mulVec_mem_of_homogeneous {L : Submodule (Ô E) (ι → 𝔸f E)}
    {L' : Submodule (Ô E) (ι' → 𝔸f E)} (hL : Y.IsGraded L) (hL' : Y'.IsGraded L')
    {W T : Matrix ι' ι (𝔸f E)} {e : ℤ} (hW : ∀ y ∈ L, W *ᵥ y ∈ L')
    (hT : ∀ (p : ι') (q : ι), T p q = if Y'.gradeOf p = Y.gradeOf q + e then W p q else 0)
    {y : ι → 𝔸f E} (hy : y ∈ L) : T *ᵥ y ∈ L' := by
  -- `T` is the sum over the grades `d` of the part of `W` from grade `d` to grade `d + e`.
  have h_sum : T *ᵥ y = ∑ d ∈ (Finset.univ.image Y.gradeOf : Finset ℤ),
      Y'.gradeProj (d + e) (W *ᵥ Y.gradeProj d y) := by
    simp only [gradeProj, mulVecLin_apply, mulVec_mulVec, ← Matrix.sum_mulVec]
    congr 1
    ext p q : 2
    -- Only the summand of the grade of `q` contributes to the entry `(p, q)`.
    simp [Matrix.sum_apply, hT, ← Matrix.mul_assoc]
  rw [h_sum]
  exact L'.sum_mem fun d _ ↦ hL' (d + e) _ (hW _ (hL d y hy))

omit [Fintype X] in
/-- The shift `Y.stringMap Y'` from the string of basis vectors of `V` to that of `V'` is
homogeneous of degree `-1`: its entry `(p, q)` vanishes unless the grade of `p` is one less than
that of `q`. -/
lemma stringMap_eq_zero_of_gradeOf_ne {p : ι'} {q : ι} (h_grade : Y'.gradeOf p ≠ Y.gradeOf q + -1) :
    Y.stringMap Y' p q = 0 := by
  obtain ⟨b | b, rfl⟩ := Y'.indexEquiv.surjective p
  · obtain ⟨a | a, rfl⟩ := Y.indexEquiv.surjective q <;> simp [stringMap]
  obtain ⟨a | a, rfl⟩ := Y.indexEquiv.surjective q
  · simp [stringMap]
  have h_ne : b.1 ≠ a.1 := by
    simp only [gradeOf, Equiv.symm_apply_apply, Sum.elim_inr] at h_grade
    omega
  simp [stringMap, h_ne]

/-- The finite part `Y.stringMapFin Y'` of the shift between the strings kills the block `X`, so it
does not change under composition with the projection `Y.stringProj` to the span `X^⊥` of the string
of `V`. -/
lemma stringMapFin_stringProj (y : ι → 𝔸f E) :
    Y.stringMapFin Y' (Y.stringProj y) = Y.stringMapFin Y' y := by
  funext p
  have h_inl (a : X) : Y.stringMap Y' p (Y.indexEquiv (.inl a)) = 0 := by
    obtain ⟨b | b, rfl⟩ := Y'.indexEquiv.surjective p <;> simp [stringMap]
  simp [stringMapFin, mulVec, dotProduct, reindex_equiv Y.indexEquiv, stringProj_apply_inr, h_inl]

/-- The finite part `Y.stringMapFin Y'` of the shift between the strings takes its values in the
span `X'^⊥` of the string of `V'`, so they are fixed by the projection `Y'.stringProj` to it. -/
lemma stringProj_stringMapFin (y : ι → 𝔸f E) :
    Y'.stringProj (Y.stringMapFin Y' y) = Y.stringMapFin Y' y := by
  simp [stringProj_eq_self_iff, stringMapFin, stringMap, mulVec, dotProduct,
    reindex_equiv Y.indexEquiv]

/-- Let `r` be a finite point of the Bessel group of the grading `Y` of `V`, that is, `r` fixes each
string vector of grade `≥ 0` up to vectors of higher grade. Then the matrix of `r` in rational
coordinates does not lower grades. -/
lemma hasDegreeGe_zero_ratCoordMatrixFin {r : Gf E ι} (hr : r ∈ Y.besselFin) :
    HasDegreeGe Y.gradeOf Y.gradeOf 0 (V.ratCoordMatrixFin r) := fun p q h ↦ by
  -- This is the finite component of the same fact for the adelic point `(1, r)`.
  have h_mem : ((1, r) : G E ε) ∈ Y.besselGroup := hr
  simpa [ratCoordMatrix_inr] using
    congrArg Prod.snd (Y.hasDegreeGe_zero_of_mem_besselGroup h_mem p q h)

/-- The Bessel group of a grading fixes each string vector of grade `≥ 0` up to vectors of higher
grade. If `W` agrees with `c` times the finite part of the shift up to a matrix that does not lower
grades, then so does `r' W r`, read in rational coordinates. Here `r ∈ Y.besselFin` and
`r' ∈ Y'.besselFin` are finite points of the Bessel groups of `Y` and `Y'`. -/
lemma hasDegreeGe_zero_mul_mul_sub [Fintype X'] {W : Matrix ι' ι (𝔸f E)} {c : 𝔸f E}
    (hW : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (W - c • (Y.stringMap Y').map Prod.snd))
    {r : Gf E ι} (hr : r ∈ Y.besselFin) {r' : Gf E ι'} (hr' : r' ∈ Y'.besselFin) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0
      (V'.ratCoordMatrixFin r' * (W * V.ratCoordMatrixFin r) -
        c • (Y.stringMap Y').map Prod.snd) := by
  set sh : Matrix ι' ι (𝔸f E) := (Y.stringMap Y').map Prod.snd
  set A : Matrix ι ι (𝔸f E) := V.ratCoordMatrixFin r
  set A' : Matrix ι' ι' (𝔸f E) := V'.ratCoordMatrixFin r'
  have h_fixed : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (A' * (sh * A) - sh) := fun p q h ↦ by
    simpa [ratCoordMatrix_inr, Matrix.mul_apply, Prod.snd_sum, sh, A, A'] using
      congrArg Prod.snd (Y.hasDegreeGe_zero_mul_stringMap_mul_sub hr hr' p q h)
  have h_split : A' * (W * A) - c • sh = A' * ((W - c • sh) * A) + c • (A' * (sh * A) - sh) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
  -- Degrees add under multiplication, so all three factors together have degree at least `0`.
  have h_error : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (A' * ((W - c • sh) * A)) :=
    (hasDegreeGe_zero_ratCoordMatrixFin hr').mul
      (hW.mul (hasDegreeGe_zero_ratCoordMatrixFin hr) (zero_add 0).ge) (zero_add 0).ge
  intro p q h
  rw [h_split, Matrix.add_apply, Matrix.smul_apply, h_error p q h, h_fixed p q h, smul_zero,
    add_zero]

variable [WeilData E]

omit [Fintype X] in
/-- Let `D` be a Witt decomposition of `Hom (V, V')` with isotropic basis `D.k` indexed by the
entries of positive degree and with complement `V₀`. The zero term
`D.zeroTerm : 𝒮 (Hom (V, V')) → 𝒮 V₀` averages theta functions along `D.k`, and `zeroTermFin D F` is
the zero term of `v ⊗ F` for a fixed translate `v` of the Fock vacuum. Assume that the constant term
is the theta value on `V₀` of the zero term. Let `t` be a vector of the real Fock space of
`Hom (V, V')`, `f` a vector of the Weil representation `𝒮 (V.hom V')` and
`t ⊗ f = (V.hom V').integrated t f`. Translate `t ⊗ f` by adelic points `(x, x')` of `U(V) × U(V')`
in the Weil representation twisted by the characters `μ ι`, `μ ι'` of `[U(1)]`. If the constant term
of this translate at `sh`, `Y.constTermAtStringMap Y' μ (t ⊗ f) x x'`, is nonzero, then
`zeroTermFin D` does not kill the translate of `f` by the finite part of `(x, x')` and then by the
finite Heisenberg operator of `sh`. -/
lemma zeroTermFin_finHeisenbergOp_stringMap_ne_zero {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    {m : ℕ} {s₀ : Fin m → ℤˣ} {V₀ : Space E (Fin m) s₀}
    {D : (V.hom V').Splitting V₀ {r : ι' × ι // 0 < Y.mapDegree Y'.gradeOf r}}
    (h_theta : ∀ (F : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)),
      Y.constTerm Y'.gradeOf F w = V₀.θ (D.zeroTerm (homHeisenbergOp w F)))
    (h_ne : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0) :
    zeroTermFin D ((V.hom V').finHeisenbergOp (finCoord (V.homAtPoint V' (Y.stringMap Y')))
      ((V.hom V').ω (1, (G.onHom (x, x')).2) f)) ≠ 0 := by
  let v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε'))) :=
    Fock.realWeil (Fock.blockU (G.onHom (x, x')).1) t
  let y : ι' × ι → 𝔸 E := V.homAtPoint V' (Y.stringMap Y')
  -- Each operation acts separately on the real and on the finite factor of a pure tensor.
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E s₀)),
      ∀ F : 𝒮 (V.hom V'), D.zeroTerm ((V.hom V').ϱ y ((V.hom V').integrated v F)) =
        V₀.integrated t₀ (zeroTermFin D ((V.hom V').finHeisenbergOp (finCoord y) F)) :=
    exists_zeroTerm_rho_integrated_eq D y v
  have h_omega : (V.hom V').ω (G.onHom (x, x')) ((V.hom V').integrated t f) =
      (V.hom V').integrated v ((V.hom V').ω (1, (G.onHom (x, x')).2) f) := by
    simp [omega_integrated, v]
  intro h_zero
  have h_zeroTerm :
      D.zeroTerm ((V.hom V').ϱ y ((V.hom V').ω (G.onHom (x, x')) ((V.hom V').integrated t f))) =
        0 := by
    rw [h_omega, ht₀, h_zero, map_zero]
  -- The characters only contribute a scalar factor, and the theta value of `0` is `0`.
  apply h_ne
  simp [h_theta, pairWeil_apply, h_zeroTerm, y]

/-- Let `M` be an adelic matrix and `l` a finite vector. Subtract `c g l`, where `g` is the finite
part of `(x, x')` acting on `Hom (V, V')`, from the finite coordinates of the point of
`Hom (V, V')` given by `M`. In rational coordinates the difference is the finite part of `M`
divided by the idele `α` of the Weil data, less `c` times the product of `V'.xFin x'.2`, the matrix
of `l` and the inverse of `V.xFin x.2`. -/
lemma xFin_mulVec_finCoord_homAtPoint_sub {x : G E ε} {x' : G E ε'} (M : Matrix ι' ι (𝔸 E))
    (l : ι' × ι → 𝔸f E) (c : 𝔸f E) :
    (V.hom V').xFin.val *ᵥ (finCoord (V.homAtPoint V' M) -
        (c • ((G.onHom (x, x')).2 : Matrix (ι' × ι) (ι' × ι) (𝔸f E))) *ᵥ l) =
      matrixToVec ((α : (𝔸f E)ˣ)⁻¹.val • M.map Prod.snd -
        c • ((V'.xFin * x'.2.val).val * vecToMatrix l * (V.xFin * x.2.val)⁻¹.val)) := by
  have h_xFin : (V.hom V').xFin.val = V'.xFin.val ⊗ₖ V.xFin⁻¹.valᵀ := rfl
  have h_cancel (A : Matrix ι' ι (𝔸f E)) : V'.xFin.val * (V'.xFin⁻¹.val * A) = A := by
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [h_xFin, finCoord_homAtPoint, G.onHom_snd, smul_mulVec, mulVec_sub, mulVec_smul]
  simp only [kronecker_mulVec_eq_matrixToVec, vecToMatrix_matrixToVec]
  funext pq
  -- `coe_units_inv` would turn the inverse units into matrix inverses and hide the cancellations.
  simp [matrixToVec, Matrix.mul_assoc, -coe_units_inv, h_cancel]

/-- Let `t` be a vector of the real Fock space of `Hom (V, V')`, let `f ∈ 𝒮 (V.hom V')` and
`t ⊗ f = (V.hom V').integrated t f`. Translate `t ⊗ f` by adelic points `(x, x')` of `U(V) × U(V')`
in the Weil representation twisted by the characters `μ ι`, `μ ι'` of `[U(1)]`. Let the constant
term of this translate at `sh` be nonzero, and let `f` be fixed by the finite Heisenberg operators
of `b Ô ^ (ι' × ι)`. Then some matrix `W` maps the lattice `V.lattice x.2` into `V'.lattice x'.2`
and agrees with `b̄ / α` times the finite part of `sh` up to a matrix that does not lower grades.
Here `α` is the finite idele of `WeilData E` that makes `Ô` self-dual. -/
lemma exists_mapsTo_lattice_hasDegreeGe_sub_smul_stringMap [Fintype X']
    {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    (h_ne : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0) (b : (𝔸f E)ˣ)
    (hf : ∀ y ∈ stdLattice E (ι' × ι), finHeisenbergOp (V.hom V') (b.val • y) f = f) :
    ∃ W : Matrix ι' ι (𝔸f E), (∀ y ∈ V.lattice x.2, W *ᵥ y ∈ V'.lattice x'.2) ∧
      HasDegreeGe Y'.gradeOf Y.gradeOf 0
        (W - (star b / α).val • (Y.stringMap Y').map Prod.snd) := by
  -- Take a splitting `D` along the maps of positive degree. The constant term is a theta value of
  -- the zero term, so the finite zero term does not vanish at `sh`, and `sh` lies in its support.
  obtain ⟨m, s₀, V₀, D, -, h_proj, h_theta⟩ :
      ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (V₀ : Space E (Fin m) s₀)
        (D : (V.hom V').Splitting V₀ {r : ι' × ι // 0 < Y.mapDegree Y'.gradeOf r}),
        D.k = inclMatrix E Subtype.val ∧
        (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
          diagonal (fun r : ι' × ι ↦ if Y.mapDegree Y'.gradeOf r < 0 then 1 else 0) ∧
        ∀ (F : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)),
          Y.constTerm Y'.gradeOf F w = V₀.θ (D.zeroTerm (homHeisenbergOp w F)) :=
    Y.exists_splitting_constTerm Y'.gradeOf_stringReversal
  let g : Gf E (ι' × ι) := (G.onHom (x, x')).2
  have h_period (y : ι' × ι → 𝔸f E) (hy : y ∈ stdLattice E (ι' × ι)) :
      (V.hom V').finHeisenbergOp ((b.val • g.val.val) *ᵥ y) ((V.hom V').ω (1, g) f) =
        (V.hom V').ω (1, g) f := by
    simpa [omega_finHeisenbergOp, smul_mulVec, mulVec_smul] using
      congrArg ((V.hom V').ω (1, g)) (hf y hy)
  have h_unitary : (b.val • g.val.val) * (star b⁻¹.val • g.val.val)ᴴ = 1 := by
    simp [← U.inv_val_eq_conjTranspose, smul_smul]
  -- The finite coordinates `z` of `sh` are, up to the orthogonal of `D.k`, a vector `b̄⁻¹ g l` of
  -- the dual lattice. In rational coordinates `l` becomes the matrix `W`.
  let z : ι' × ι → 𝔸f E := finCoord (V.homAtPoint V' (Y.stringMap Y'))
  have h_zeroTerm : zeroTermFin D ((V.hom V').finHeisenbergOp z ((V.hom V').ω (1, g) f)) ≠ 0 :=
    zeroTermFin_finHeisenbergOp_stringMap_ne_zero h_theta h_ne
  obtain ⟨l, hl, h_supp⟩ :
      ∃ l ∈ stdLattice E (ι' × ι), D.isotropicBasisFinᴴ *ᵥ (z - (star b⁻¹.val • g.val.val) *ᵥ l) =
        0 :=
    exists_sub_orthogonal_of_zeroTermFin_ne_zero D _ _ h_zeroTerm h_unitary h_period
  set sh : Matrix ι' ι (𝔸f E) := (Y.stringMap Y').map Prod.snd
  let W : Matrix ι' ι (𝔸f E) := (V'.xFin * x'.2.val).val * vecToMatrix l * (V.xFin * x.2.val)⁻¹.val
  have h_rat : (V.hom V').xFin.val *ᵥ (z - (star b⁻¹.val • g.val.val) *ᵥ l) =
      matrixToVec ((α : (𝔸f E)ˣ)⁻¹.val • sh - star b⁻¹.val • W) :=
    xFin_mulVec_finCoord_homAtPoint_sub (Y.stringMap Y') l (star b⁻¹.val)
  -- Applying `J⁻¹ * D.k` to `h_supp` keeps the entries of negative degree.
  have h_neg :
      (diagonal fun r : ι' × ι ↦ if Y.mapDegree Y'.gradeOf r < 0 then (1 : E) else 0).map
        (algebraMap E (𝔸f E)) *ᵥ matrixToVec ((α : (𝔸f E)ˣ)⁻¹.val • sh - star b⁻¹.val • W) = 0 := by
    rw [D.conjTranspose_isotropicBasisFin, ← mulVec_mulVec, h_rat] at h_supp
    rw [← h_proj, Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, h_supp,
      mulVec_zero, mulVec_zero]
  refine ⟨W, fun y hy ↦ ?_, fun p q h_deg ↦ ?_⟩
  · rw [mem_lattice, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact IsIntMatrix.mulVec (fun p q ↦ hl (p, q)) hy
  · have h_entry : (α : (𝔸f E)ˣ)⁻¹.val * sh p q = star b⁻¹.val * W p q := by
      have h_lt : Y'.gradeOf p < Y.gradeOf q := by lia
      simpa [mulVec_diagonal, mapDegree, h_lt, matrixToVec, sub_eq_zero] using congrFun h_neg (p, q)
    calc (W - (star b / α).val • sh) p q
      _ = W p q - (star b).val * ((α : (𝔸f E)ˣ)⁻¹.val * sh p q) := by
        simp [div_eq_mul_inv, mul_assoc]
      _ = 0 := by simp [h_entry, ← mul_assoc, ← star_mul]

/-- The gradings `Y`, `Y'` split the bases of the Hermitian spaces `V`, `V'` (of signs `ε`, `ε'` at
the infinite places) into blocks `X`, `X'` of grade `0` and strings of `s` and `s - 1` vectors,
which span `X^⊥` and `X'^⊥`. The shift `sh = Y.stringMap Y'`, with finite part `Y.stringMapFin Y'`,
is the rational map `V → V'` that kills `X` and sends each string vector to a multiple of the one
with the same number; it lowers grades by one. The constant term at `sh` of a vector of the Weil
representation `𝒮 (V.hom V')` is the mean of its theta function, translated by `sh`, over the adelic
maps `V → V'` that raise grades, modulo rational ones.

Let `t` be a vector of the real Fock space of `Hom (V, V')`, whose signs are the products of those
of `ε` and `ε'`, let `f ∈ 𝒮 (V.hom V')` and `t ⊗ f = (V.hom V').integrated t f`. Translate `t ⊗ f`
by adelic points `(x, x')` of `U(V) × U(V')` in the Weil representation twisted by the characters
`μ ι`, `μ ι'` of `[U(1)]`. Let the constant term of this translate at `sh` be nonzero, and let `f`
be fixed by the finite Heisenberg operators of `b Ô ^ (ι' × ι)`. Let `r`, `r'` be finite points of
the Bessel groups (which fix each string vector of grade `≥ 0` up to vectors of higher grade) such
that the lattices of `r x.2` and `r' x'.2` are graded, that is, contain the part in each grade of
each of their vectors. Then `b̄ / α` times the finite part of `sh` maps the projection to `X^⊥` of
the lattice of `r x.2` into the intersection with `X'^⊥` of the lattice of `r' x'.2`. Here `α` is
the finite idele of `WeilData E` that makes `Ô` self-dual. -/
lemma smul_map_stringMapFin_latticePlus_le [Fintype X'] {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    (h_ne : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0) (b : (𝔸f E)ˣ)
    (hf : ∀ y ∈ stdLattice E (ι' × ι), finHeisenbergOp (V.hom V') (b.val • y) f = f)
    {r : Gf E ι} (hr : r ∈ Y.besselFin) (h_graded : Y.IsGraded (V.lattice (r * x.2)))
    {r' : Gf E ι'} (hr' : r' ∈ Y'.besselFin) (h_graded' : Y'.IsGraded (V'.lattice (r' * x'.2))) :
    (star b / α).val • (Y.latticePlus (r * x.2)).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤
      Y'.latticeMinus (r' * x'.2) := by
  set c : 𝔸f E := (star b / α).val
  obtain ⟨W, hW_mem, hW_deg⟩ : ∃ W : Matrix ι' ι (𝔸f E),
      (∀ y ∈ V.lattice x.2, W *ᵥ y ∈ V'.lattice x'.2) ∧
      HasDegreeGe Y'.gradeOf Y.gradeOf 0 (W - c • (Y.stringMap Y').map Prod.snd) :=
    exists_mapsTo_lattice_hasDegreeGe_sub_smul_stringMap h_ne b hf
  -- Move `W` to the graded points; `c sh` is its part of degree `-1`.
  let W₀ : Matrix ι' ι (𝔸f E) := V'.ratCoordMatrixFin r' * (W * V.ratCoordMatrixFin r⁻¹)
  have hW₀_mem : ∀ y ∈ V.lattice (r * x.2), W₀ *ᵥ y ∈ V'.lattice (r' * x'.2) := fun y hy ↦ by
    rw [← mulVec_mem_lattice_mul (g := r⁻¹), inv_mul_cancel_left] at hy
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mem_lattice_mul]
    exact hW_mem _ hy
  have hW₀_deg : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (W₀ - c • (Y.stringMap Y').map Prod.snd) :=
    hasDegreeGe_zero_mul_mul_sub hW_deg (inv_mem hr) hr'
  have h_part (p : ι') (q : ι) : (c • (Y.stringMap Y').map Prod.snd) p q =
      if Y'.gradeOf p = Y.gradeOf q + -1 then W₀ p q else 0 := by
    split_ifs with h
    · exact (sub_eq_zero.1 (hW₀_deg p q (by lia))).symm
    · simp [stringMap_eq_zero_of_gradeOf_ne h]
  -- An element of the left side is `c sh y'` with `y'` the projection of a lattice vector `y`.
  rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  change c • Y.stringMapFin Y' (Y.stringProj y) ∈ Y'.latticeMinus (r' * x'.2)
  have h_mem : (c • (Y.stringMap Y').map Prod.snd) *ᵥ y ∈ V'.lattice (r' * x'.2) :=
    h_graded.mulVec_mem_of_homogeneous h_graded' hW₀_mem h_part hy
  rw [stringMapFin_stringProj, mem_latticeMinus, map_smul, stringProj_stringMapFin]
  exact ⟨by simpa [stringMapFin, smul_mulVec] using h_mem, rfl⟩

end Grading

end New

end

end GrhPort7

-- New.UpperBound.Seesaw.GluedLevel
section GrhPort8

/-!
# Congruence levels inside the stabilizer of a glued lattice

A grading `Y` of a hermitian space `V` (a choice of basis vectors with a fixed Gram matrix) embeds
the finite adelic unitary group on `X ⊕ Unit` into that of `V`. When the lattice of `V` is the glued
lattice of `Y`, this file gives congruences on an element of the small group that put its image
into the stabilizer of the lattice, or into a congruence level of it.

Notions from other files:
* `Grading V N (X ⊕ Unit) s` splits the index set `ι` of the basis of `V` into `X ⊕ Unit`, on
  which the Gram matrix is `1`, and a string of `s` vectors, orthogonal to it and with a fixed Gram
  matrix that depends on `N`; `Y.inclXFin` is the resulting map on finite adelic unitary groups.
* The glued lattice of `Y` is the `Ô`-span of the columns of
  `gradedLatticeBasis Y.indexEquiv a π u`. For odd `s` it glues the last vector of `X ⊕ Unit` to
  the middle vector of the string.
* `Y.SpansLattice a π u`: the frame `V.xFin` of `V` spans the glued lattice. So in coordinates of
  this frame the glued lattice is the standard lattice `Ô^ι`.
* `IsSplitSquarefree P N π`: `N = π π̄`, the idele `π` is a uniformizer at the places in `P` and a
  unit elsewhere, and `P` contains no place together with its conjugate.
* `congruenceGL M e`: the integral invertible matrices whose rows `e i` agree with those of `1`
  modulo `M`.
* `stdLevel E ι` is the stabilizer of `Ô^ι` in the finite adelic unitary group `Gf E ι`, and
  `levelOf w ⊥` is the subgroup of its elements congruent to `1` at every place `w i`.

## Relation to the literature

Related work: `Grading.inclXFin_mem_stdLevel` is related to Nikulin's criterion for extending
isometries to an overlattice: the congruence on `h` plays the part of the condition that an isometry
preserve the gluing.
-/

namespace New

open Filling Matrix Seesaw Space
variable {E X ι : Type _} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N (X ⊕ Unit) s)
  {a π : (𝔸f E)ˣ}

/-- Let the grading `Y` split the index set `ι` of a basis of the hermitian space `V` over `E` into
`X ⊕ Unit` and a string of `s` vectors with a fixed Gram matrix depending on `N`. It gives the map
`Y.inclXFin` from the finite adelic unitary group `Gf E (X ⊕ Unit)` to `Gf E ι`, that of `V` in the
coordinates of its frame `V.xFin`. Assume that this frame spans the glued lattice of `Y`, that is,
the `Ô`-span of the basis `gradedLatticeBasis Y.indexEquiv a π u`, with ideles `a`, `π` and a
unitary adele `u` as parameters (`SpansLattice`).

Then there is an integral matrix `R` such that the image of every `h` is the matrix `1 + Rᴴ M R`.
Here `M = h - 1` if `s` is even; if `s` is odd, the last row (index `Sum.inr ()`) of `h - 1` is
divided by `π` and its last column by `star π` (`scaleAt p o` is the diagonal matrix with `p` at
`o` and `1` elsewhere). -/
lemma Grading.exists_inclXFin_sub_one_eq {u : unitary (𝔸f E)} (hL : Y.SpansLattice a π u) :
    ∃ R : Matrix (X ⊕ Unit) ι (𝔸f E), IsIntMatrix (Ô E) R ∧ ∀ h : Gf E (X ⊕ Unit),
      (Y.inclXFin h).val.val - 1 = Rᴴ * ((if Odd s then
        scaleAt π⁻¹.val (Sum.inr ()) * ((h.val.val - 1) * scaleAt (star π⁻¹.val) (Sum.inr ()))
        else h.val.val - 1) * R) := by
  -- In rational coordinates the element acts as `h` on `X ⊕ Unit` and as `1` on the string, so its
  -- matrix is `1 + Aᴴ (h - 1) A`, with `A` the rows of `V.xFin = gradedLatticeBasis · k` indexed by
  -- `X ⊕ Unit`. These are the rows `R` of `k`, the last divided by `star π` when `s` is odd.
  obtain ⟨k, hk, xFin_eq⟩ := hL
  set e : (X ⊕ Unit) ⊕ Fin s ≃ ι := Y.indexEquiv with he
  set R : Matrix (X ⊕ Unit) ι (𝔸f E) := of fun x ↦ k.val (e (Sum.inl x)) with hR
  refine ⟨R, fun x ↦ hk.isIntMatrix _, fun h ↦ ?_⟩
  have h_conj : (Y.inclXFin h).val.val - 1 =
      V.xFin⁻¹ * (V.ratCoordMatrixFin (Y.inclXFin h) - 1) * V.xFin := by
    simp [ratCoordMatrixFin, sub_mul, mul_sub, mul_assoc]
  set D : Matrix (X ⊕ Unit) (X ⊕ Unit) (𝔸f E) :=
    if Odd s then scaleAt (star π⁻¹.val) (Sum.inr ()) else 1 with hD
  -- The Gram matrix times `(h ⊕ 1) - 1` lives on the block `X ⊕ Unit`, where it is `h - 1`.
  have h_block : V.J.map (↑) * (gradedBlocks e e h.val.val 1 - 1) =
      reindex e e (fromBlocks (h.val.val - 1) 0 0 0) := by
    ext i j
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := e.surjective i, e.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Y.gram_eq, ← he, gradedGram, gradedBlocks, Matrix.mul_apply, (reindex_equiv e).2,
        Matrix.one_apply, mul_sub]
  -- The rows of `V.xFin` in that block are those of `R`, the last divided by `star π` for odd `s`.
  have h_rows : V.xFin.val.submatrix (e ∘ Sum.inl) id = D * R := by
    ext (x | x) j <;> by_cases hs : Odd s <;>
      simp [xFin_eq, hD, hR, hs, Matrix.mul_apply, gradedLatticeBasis, diagonal, (reindex_equiv e).2]
  have h_restrict (A : Matrix (X ⊕ Unit) (X ⊕ Unit) (𝔸f E)) :
      V.xFin.valᴴ * reindex e e (fromBlocks A 0 0 0) * V.xFin.val = (D * R)ᴴ * A * (D * R) := by
    rw [← h_rows]
    ext i j
    simp [Matrix.mul_apply, (reindex_equiv e).2]
  rw [h_conj, Units.inv_eq_of_mul_eq_one_left gram_xFin, Y.ratCoordMatrixFin_inclXFin,
    Matrix.mul_assoc _ (V.J.map _), h_block, h_restrict, hD]
  split <;> simp [conjTranspose_mul, Matrix.mul_assoc, Pi.star_def, apply_ite star]

/-- Suppose that the frame `V.xFin` of `V` spans the glued lattice, the `Ô`-span of the explicit
basis `gradedLatticeBasis Y.indexEquiv a π u` (`SpansLattice`). Suppose also that `N = π π̄` and
that the idele `π` is a uniformizer at the places of `P`, a set without conjugate pairs, and a unit
elsewhere (`IsSplitSquarefree`).

If a unitary `h` on `X ⊕ Unit` is integral and its last row (index `Sum.inr ()`) is that of `1`
modulo `π` (`congruenceGL`), then its image `Y.inclXFin h` in `Gf E ι` stabilizes the glued lattice:
in the coordinates of `V.xFin` this is `Ô^ι`, with stabilizer `stdLevel E ι`. -/
lemma Grading.inclXFin_mem_stdLevel {P : Finset (FinPlace E)} {u : unitary (𝔸f E)}
    {h : Gf E (X ⊕ Unit)} (hL : Y.SpansLattice a π u) (hπ : IsSplitSquarefree P N π)
    (h_cong : h.val ∈ congruenceGL (Ô E ∙ π.val) Sum.inr) :
    Y.inclXFin h ∈ stdLevel E ι := by
  obtain ⟨R, R_int, h_eq⟩ := Y.exists_inclXFin_sub_one_eq hL
  rw [mem_stdLevel, sub_eq_iff_eq_add.mp (h_eq h)]
  suffices M_int : IsIntMatrix (Ô E) (if Odd s then
      scaleAt π⁻¹.val (Sum.inr ()) * ((h.val.val - 1) * scaleAt (star π⁻¹.val) (Sum.inr ()))
      else h.val.val - 1) from
    (R_int.conjTranspose.mul (M_int.mul R_int)).add .one
  -- At every place `π` or its conjugate is a unit.
  have h_unit (w : FinPlace E) : Valued.v (π.val w) = 1 ∨ Valued.v (π.val (star w)) = 1 := by
    by_cases hw : w ∈ P <;> simp [hπ.v_apply, hw, hπ.star_notMem w]
  -- For odd `s`, as `h` is unitary, the congruence on its last row absorbs both divisions.
  split
  · exact isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt π (Sum.inr ()) h_unit h_cong
  · exact h_cong.1.isIntMatrix.sub .one

omit [CMType E] in
/-- An element of the finite adelic unitary group lies in `levelOf w ⊥`, the integral elements whose
reduction modulo every place `w i` is trivial, if and only if it is integral (`stdLevel`) and each
entry of its matrix minus `1` has valuation less than `1` in the completion at each `w i` (taken by
`evalAt`). -/
lemma mem_levelOf_bot [NumberField E] [NumberField.IsCMField E] {I : Type} {w : I → FinPlace E}
    {g : Gf E ι} :
    g ∈ levelOf w ⊥ ↔ g ∈ stdLevel E ι ∧
      ∀ (i : I) (b c : ι), Valued.v (evalAt (w i) ((g.val.val - 1) b c)) < 1 := by
  simp only [mem_levelOf, ← exists_prop, Subgroup.mem_bot, funext_iff]
  exact exists_congr fun hg ↦ forall_congr' fun i ↦
    (stdLevel.map_eq_one ι).trans (forall₂_congr fun b c ↦ reduceAt_eq_zero)

/-- Suppose that the frame `V.xFin` of `V` spans the glued lattice, the `Ô`-span of the explicit
basis `gradedLatticeBasis Y.indexEquiv a π u` (`SpansLattice`), that `N = π π̄` with `π` a
uniformizer at the places of `P` and a unit elsewhere, `P` being without conjugate pairs
(`IsSplitSquarefree`), and that the places `w i` and their conjugates lie outside `P`.

If a unitary `h` on `X ⊕ Unit` is integral, its last row (index `Sum.inr ()`) is that of `1` modulo
`π` (`congruenceGL`) and it is congruent to `1` at every `w i`, then so is its image `Y.inclXFin h`
in the coordinates of `V.xFin`: it is integral and congruent to `1` at every `w i`. -/
lemma Grading.inclXFin_mem_levelOf {P : Finset (FinPlace E)} {u : unitary (𝔸f E)}
    {h : Gf E (X ⊕ Unit)} {I : Type} {w : I → FinPlace E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (h_cong : h.val ∈ congruenceGL (Ô E ∙ π.val) Sum.inr)
    (hw : ∀ i : I, w i ∉ P) (hw_star : ∀ i : I, star (w i) ∉ P) (h_level : h ∈ levelOf w ⊥) :
    Y.inclXFin h ∈ levelOf w ⊥ := by
  obtain ⟨R, R_int, h_eq⟩ := Y.exists_inclXFin_sub_one_eq hL
  refine mem_levelOf_bot.mpr ⟨Y.inclXFin_mem_stdLevel hL hπ h_cong, fun i b c ↦ ?_⟩
  obtain ⟨-, h_small⟩ := mem_levelOf_bot.mp h_level
  rw [h_eq h]
  set M : Matrix (X ⊕ Unit) (X ⊕ Unit) (𝔸f E) := if Odd s then
    scaleAt π⁻¹.val (Sum.inr ()) * ((h.val.val - 1) * scaleAt (star π⁻¹.val) (Sum.inr ()))
    else h.val.val - 1 with hM
  have M_small (x x' : X ⊕ Unit) : Valued.v (evalAt (w i) (M x x')) < 1 := by
    rw [hM]
    split
    · -- An entry is multiplied by some of `π⁻¹` and `star π⁻¹`, which are units at `w i`.
      simp only [scaleAt, diagonal_mul, mul_diagonal]
      split_ifs <;>
        simpa [idele_inv_apply_and_ne_zero, hπ.v_apply, hw, hw_star] using h_small i x x'
    · exact h_small i x x'
  -- Each entry of `Rᴴ M R` is a sum of products of an entry of `M` with two integral elements.
  simp only [Matrix.mul_apply, Finset.mul_sum, map_sum, map_mul]
  refine Valued.v.map_sum_lt one_ne_zero fun x _ ↦ Valued.v.map_sum_lt one_ne_zero fun x' _ ↦ ?_
  rw [map_mul, map_mul]
  exact (mul_le_of_le_one_left' (mem_Ô.1 (R_int.conjTranspose b x) (w i))).trans_lt
    ((mul_le_of_le_one_right' (mem_Ô.1 (R_int x' c) (w i))).trans_lt (M_small x x'))

end New

end GrhPort8

-- Lib.Weil.Periods.GradedLattice
section GrhPort9

/-!
# Iwasawa decomposition for the flag of the grades

`New.Grading.exists_isGraded`: let `V` be a hermitian space over a CM field with a primitive root of
unity of order 5040, with a grading `Y` of its basis. Every point of the finite adelic unitary group
is moved by some unipotent element to a point whose lattice is graded.

The lattice has a basis that does not lower grades (Hermite form). Witt's theorem over `Ô` corrects
it so that its Gram matrix is that of its part of degree `0`
(`New.Grading.exists_gram_mul_eq_gram_degreeZeroPart`).

The map between the corrected basis and that part is a unipotent isometry.

Notions from other files:
* `New.Grading`: an indexing of the basis of a hermitian space by `X` and a string of `s` vectors in
  which the Gram matrix `V.J` is the standard one, `gradedGram Y.indexEquiv N`, with constant `N`
  (and `V.J⁻¹` is the one with constant `N⁻¹`); it gives every index a grade `Y.gradeOf i`.
* `New.HasDegreeGe w' w d A`: the entry `A i k` is `0` whenever `w' i < w k + d`.
* `New.intGL ι (Ô E)`: the invertible matrices with entries in the integral finite adeles `Ô E`
  whose inverse has entries there too.
* `New.Space.lattice V x`: the vectors whose coordinates in the frame `V.xFin * x` are integral,
  where `x` is a finite adelic unitary matrix.
* `New.Grading.IsGraded`: a lattice contains the part in each grade of each of its vectors.

## Relation to the literature

Known result: the Iwasawa decomposition of an unramified unitary group. Source: J. Tits, Reductive
groups over local fields, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

open Matrix

noncomputable section

namespace New

section DegreeZeroPart

variable {R ι ι' ι'' : Type*} [CommRing R] {w : ι → ℤ} {w' : ι' → ℤ} {w'' : ι'' → ℤ}

/-- The part of degree `0` of a matrix `A`, for weights `w'` on the rows and `w` on the columns:
the entries `(i, k)` with `w' i = w k` are kept and the others are replaced by `0`. -/
def degreeZeroPart (w' : ι' → ℤ) (w : ι → ℤ) (A : Matrix ι' ι R) : Matrix ι' ι R :=
  of fun i k ↦ if w' i = w k then A i k else 0

lemma degreeZeroPart_apply (A : Matrix ι' ι R) (i : ι') (k : ι) :
    degreeZeroPart w' w A i k = if w' i = w k then A i k else 0 := rfl

lemma hasDegreeGe_degreeZeroPart (A : Matrix ι' ι R) :
    HasDegreeGe w' w 0 (degreeZeroPart w' w A) :=
  fun i k h_lt ↦ by rw [degreeZeroPart_apply, ite_eq_right (by lia)]

/-- If `A i k = 0` whenever `w' i < w k`, then removing the part of degree `0` from `A` leaves a
matrix whose entries vanish whenever `w' i ≤ w k`. -/
lemma HasDegreeGe.sub_degreeZeroPart {A : Matrix ι' ι R} (hA : HasDegreeGe w' w 0 A) :
    HasDegreeGe w' w 1 (A - degreeZeroPart w' w A) := by
  grind [HasDegreeGe, degreeZeroPart_apply, Matrix.sub_apply]

lemma degreeZeroPart_one [DecidableEq ι] : degreeZeroPart w w (1 : Matrix ι ι R) = 1 := by
  ext i k
  grind [degreeZeroPart_apply, Matrix.one_apply_ne]

/-- On matrices of degree at least `0` (the entry `(i, k)` vanishes where the weight of the row is
less than that of the column), taking the part of degree `0` (the entries where these two weights
are equal) is multiplicative. -/
lemma degreeZeroPart_mul [Fintype ι'] {A : Matrix ι'' ι' R} {B : Matrix ι' ι R}
    (hA : HasDegreeGe w'' w' 0 A) (hB : HasDegreeGe w' w 0 B) :
    degreeZeroPart w'' w (A * B) = degreeZeroPart w'' w' A * degreeZeroPart w' w B := by
  ext i k
  -- A nonzero term has `w k ≤ w' l ≤ w'' i`, so `w'' i = w k` forces equality throughout.
  have h_term (l : ι') :
      (if w'' i = w k then A i l * B l k else 0) =
        degreeZeroPart w'' w' A i l * degreeZeroPart w' w B l k := by
    grind [HasDegreeGe, degreeZeroPart_apply]
  simp [degreeZeroPart_apply (A * B), Matrix.mul_apply, ← h_term]

/-- If all entries of `A` lie in the subring `O`, then so do those of its part of degree `0`. -/
lemma IsIntMatrix.degreeZeroPart {O : Subring R} {A : Matrix ι' ι R} (hA : IsIntMatrix O A) :
    IsIntMatrix O (degreeZeroPart w' w A) :=
  fun i k ↦ by simp [degreeZeroPart_apply, ite_mem, hA i k]

variable [StarRing R]

/-- If `A` raises weights by at least `d`, from `w` on the columns to `w'` on the rows, then `Aᴴ`
does so from `-w'` on the columns to `-w` on the rows. -/
lemma HasDegreeGe.conjTranspose {d : ℤ} {A : Matrix ι' ι R} (hA : HasDegreeGe w' w d A) :
    HasDegreeGe (-w) (-w') d Aᴴ := by
  grind [HasDegreeGe, conjTranspose_apply, star_zero, Pi.neg_apply]

/-- Taking the part of degree `0` commutes with the conjugate transpose, the weights of rows and
columns being negated and swapped. -/
lemma degreeZeroPart_conjTranspose (A : Matrix ι' ι R) :
    degreeZeroPart (-w) (-w') Aᴴ = (degreeZeroPart w' w A)ᴴ := by
  ext i k
  simp [degreeZeroPart, apply_ite star, eq_comm]

end DegreeZeroPart

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- Distinct columns of an element of `GL(Ô)` form a primitive matrix: one with integral entries
and an integral left inverse. -/
lemma isPrimitiveMatrix_submatrix_of_mem_intGL {κ : Type} [DecidableEq κ] {a : GL ι (𝔸f E)}
    (ha : a ∈ intGL ι (Ô E)) {p : κ → ι} (hp : Function.Injective p) :
    IsPrimitiveMatrix (Ô E) (a.val.submatrix id p) := by
  refine ⟨fun i j ↦ ha.isIntMatrix i (p j), a⁻¹.val.submatrix p id,
    fun i j ↦ ha.isIntMatrix_inv (p i) j, ?_⟩
  rw [← submatrix_mul a⁻¹.val a.val p id p Function.bijective_id, a.inv_mul, submatrix_one p hp]

/-- For the orthonormal frame `g = V.xFin * x` (`V.xFin` is a fixed finite adelic frame with
`V.xFinᴴ * V.J * V.xFin = 1`) of the lattice of a point `x` of the finite adelic unitary group, the
matrix `g * gᴴ` is the image in the finite adeles of the inverse of the Gram matrix `V.J` of `V`. -/
lemma Space.frame_mul_conjTranspose (x : Gf E ι) :
    (V.xFin * x.val).val * (V.xFin * x.val).valᴴ = V.J⁻¹.map (algebraMap E (𝔸f E)) := by
  set g : GL ι (𝔸f E) := V.xFin * x.val
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  have hJ'_J : V.J⁻¹.map (algebraMap E (𝔸f E)) * J = 1 := by
    simp [J, ← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 V.isUnit_J)]
  have h_left : g.val * g.valᴴ * J = 1 := by
    simp [show J = g⁻¹.valᴴ * g⁻¹.val from (Space.gram_frame_inv x).symm, mul_assoc,
      ← mul_assoc g.valᴴ, ← conjTranspose_mul]
  exact left_inv_eq_left_inv h_left hJ'_J

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `k` lie in
`GL(Ô)` (invertible over the integral finite adeles), with Gram matrix `G = kᴴ * k`. Suppose that
`G i j = 0` for `w i + w j > 0` and `G⁻¹ i j = 0` for `w i + w j < 0`. Then a change of basis `n` in
`GL(Ô)`, with `n - 1` raising the weights `w`, carries `G` to its part on the entries with
`w i + w j = 0`. -/
lemma exists_gram_eq_degreeZeroPart [HasPrimitiveRoot5040 E] {w : ι → ℤ} {k : GL ι (𝔸f E)}
    (hk : k ∈ intGL ι (Ô E)) (hG_deg : HasDegreeGe (-w) w 0 (k.valᴴ * k.val))
    (hG'_deg : HasDegreeGe w (-w) 0 (k⁻¹.val * k⁻¹.valᴴ)) :
    ∃ n ∈ intGL ι (Ô E),
      HasDegreeGe w w 1 (n.val - 1) ∧
      n.valᴴ * (k.valᴴ * k.val) * n.val = degreeZeroPart (-w) w (k.valᴴ * k.val) := by
  -- The part `G₀` is unimodular, so it has an orthonormal basis `m`. The forms `G` and `G₀` agree
  -- on the basis vectors of weight at least `0`, so Witt's theorem gives an `n` that fixes them.
  set G : Matrix ι ι (𝔸f E) := k.valᴴ * k.val
  set G' : Matrix ι ι (𝔸f E) := k⁻¹.val * k⁻¹.valᴴ
  set G₀ : Matrix ι ι (𝔸f E) := degreeZeroPart (-w) w G
  have hk_gram : k⁻¹.valᴴ * G * k⁻¹.val = 1 := gram_inv_of_gram_eq (by rw [mul_one])
  have h_inv : G' * G = 1 := by rw [mul_assoc, mul_eq_one_comm, hk_gram]
  have h_agree {i j : ι} (h_le : 0 ≤ w i + w j) : G₀ i j = G i j := by
    grind [degreeZeroPart_apply, hG_deg i j, Pi.neg_apply]
  have hG₀_herm : G₀ᴴ = G₀ := by
    rw [← degreeZeroPart_conjTranspose, neg_neg, conjTranspose_mul, conjTranspose_conjTranspose]
  have hG₀_inv : degreeZeroPart w (-w) G' * G₀ = 1 := by
    rw [← degreeZeroPart_mul hG'_deg hG_deg, h_inv, degreeZeroPart_one]
  have hG₀_prim : IsPrimitiveMatrix (Ô E) G₀ :=
    ⟨(hk.isIntMatrix.conjTranspose.mul hk.isIntMatrix).degreeZeroPart, _,
      (hk.isIntMatrix_inv.mul hk.isIntMatrix_inv.conjTranspose).degreeZeroPart, hG₀_inv⟩
  obtain ⟨m, hm, hm_gram⟩ := exists_orthonormal_Ô ⟨hG₀_herm, isPrimitiveMatrix_iff.1 hG₀_prim⟩
  have hG₀ : m⁻¹.valᴴ * 1 * m⁻¹.val = G₀ := gram_inv_of_gram_eq hm_gram
  let p : {i : ι // 0 ≤ w i} → ι := Subtype.val
  obtain ⟨κ, hκ, hκ_col⟩ : ∃ κ ∈ stdLevel E ι,
      κ.val.val * m⁻¹.val.submatrix id p = k.val.submatrix id p := by
    have h_cols (i j : {i : ι // 0 ≤ w i}) :
        (m⁻¹.valᴴ * m⁻¹.val) (p i) (p j) = G (p i) (p j) := by
      rw [← h_agree (add_nonneg i.property j.property), ← hG₀, mul_one]
    exact witt_Ô (isPrimitiveMatrix_submatrix_of_mem_intGL (inv_mem hm) Subtype.val_injective)
      (isPrimitiveMatrix_submatrix_of_mem_intGL hk Subtype.val_injective) (ext h_cols)
  let n : GL ι (𝔸f E) := k⁻¹ * (κ.val * m⁻¹)
  have hκ_gram : κ.val.valᴴ * 1 * κ.val.val = 1 := κ.property
  have hn_gram : n.valᴴ * G * n.val = G₀ :=
    gram_mul_of_gram_eq hk_gram (gram_mul_of_gram_eq hκ_gram hG₀)
  have hn_col (i : ι) {j : ι} (hj : 0 ≤ w j) : n.val i j = (1 : Matrix ι ι (𝔸f E)) i j :=
    calc n.val i j = (k⁻¹.val * (κ.val.val * m⁻¹.val.submatrix id p)) i ⟨j, hj⟩ := rfl
      _ = (k⁻¹.val * k.val.submatrix id p) i ⟨j, hj⟩ := by rw [hκ_col]
      _ = (k⁻¹.val * k.val) i j := rfl
      _ = (1 : Matrix ι ι (𝔸f E)) i j := by rw [k.inv_mul]
  refine ⟨n, mul_mem (inv_mem hk) (mul_mem hκ (inv_mem hm)), fun i j h_lt ↦ ?_, hn_gram⟩
  obtain hj | hj := le_or_gt 0 (w j)
  · simp [hn_col i hj]
  -- The rows of `G * n` of weight at least `0` are those of `G₀`.
  have h_row {a : ι} (ha : 0 ≤ w a) : (G * n.val) a j = G₀ a j :=
    calc (G * n.val) a j = (n.valᴴ * (G * n.val)) a j := by
          simp [Matrix.mul_apply (M := n.valᴴ), hn_col _ ha, Matrix.one_apply, apply_ite star]
      _ = G₀ a j := by rw [← mul_assoc, hn_gram]
  rw [show n.val - 1 = G' * (G * n.val - G) by rw [mul_sub, ← mul_assoc, h_inv, one_mul], Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  obtain ha | ha := lt_or_ge (w i) (-w a)
  · rw [hG'_deg i a (by simpa using ha), zero_mul]
  · simp [h_row (show 0 ≤ w a by lia), h_agree (show 0 ≤ w a + w j by lia)]

namespace Grading

/-- Hermite form for the flag of the grades: for an invertible adelic matrix `Z`, the `Ô`-lattice
spanned by its columns has a basis `b` (so `Z⁻¹ * b ∈ GL(Ô)`) such that `b` and `b⁻¹` do not lower
the grades of the grading `Y`. -/
lemma exists_basis_hasDegreeGe (Z : GL ι (𝔸f E)) :
    ∃ b : GL ι (𝔸f E),
      Z⁻¹ * b ∈ intGL ι (Ô E) ∧
      HasDegreeGe Y.gradeOf Y.gradeOf 0 b.val ∧
      HasDegreeGe Y.gradeOf Y.gradeOf 0 b⁻¹.val := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i : ι, Y.gradeOf i ≤ B := Finite.exists_le _
  -- Grades decrease as `wt` increases, so block triangular means not lowering grades.
  let wt (i : ι) : ℕ := (B - Y.gradeOf i).toNat
  have h_deg {A : Matrix ι ι (𝔸f E)} (hA : A.BlockTriangular wt) :
      HasDegreeGe Y.gradeOf Y.gradeOf 0 A :=
    fun i k h_lt ↦ hA (show wt k < wt i by grind [hB k])
  obtain ⟨b, h_tri, h_prim⟩ : ∃ b : GL ι (𝔸f E),
      b.val.BlockTriangular wt ∧ IsPrimitiveMatrix (Ô E) (Z⁻¹.val * b.val) :=
    isValuationPair_Ô.exists_isPrimitiveMatrix_mul (X := Z⁻¹.val) ⟨Z, Z.mul_inv⟩ wt
  have h_mem : Z⁻¹ * b ∈ intGL ι (Ô E) := by
    simpa only [isPrimitiveMatrix_iff, ← Units.val_mul, Units.val_inj, exists_eq_right] using h_prim
  exact ⟨b, h_mem, h_deg h_tri, h_deg ((parabolic wt).inv_mem h_tri)⟩

/-- The matrix `gradedGram Y.indexEquiv M`, the standard Gram matrix for the indexing of `Y` with
any constant `M`, has row `i` zero outside column `Y.stringReversal i`, so it pairs grade `d` only
with grade `-d`; this is stated for its image in the finite adeles. -/
lemma map_gradedGram_apply_eq_zero [Fintype X]
    (M : E) {i k : ι} (h_ne : -Y.gradeOf i ≠ Y.gradeOf k) :
    (gradedGram Y.indexEquiv M).map (algebraMap E (𝔸f E)) i k = 0 := by
  -- Row `i` of a graded Gram matrix vanishes outside column `Y.stringReversal i`.
  simpa [show Y.stringReversal i ≠ k by grind [Y.gradeOf_stringReversal i]] using
    Y.map_gradedGram_mul_apply (M := M) (algebraMap E (𝔸f E)) 1 i k

/-- The part of degree `0` of a matrix `A`, for the grades of `Y`, commutes with the projection to
each grade. -/
lemma degreeZeroPart_mulVec_gradeProj (A : Matrix ι ι (𝔸f E)) (e : ℤ) (y : ι → 𝔸f E) :
    degreeZeroPart Y.gradeOf Y.gradeOf A *ᵥ Y.gradeProj e y =
      Y.gradeProj e (degreeZeroPart Y.gradeOf Y.gradeOf A *ᵥ y) := by
  simp only [gradeProj, mulVecLin_apply, mulVec_mulVec]
  congr 1
  ext i k
  grind [mul_diagonal, diagonal_mul, degreeZeroPart_apply]

/-- For a finite point `x` of `V`, let `b` be a basis of the lattice `V.lattice x` (that is, `b`
differs from `V.xFin * x` by an element of `GL(Ô)`) such that `b` and `b⁻¹` do not lower the grades
of the grading `Y`. Then for some `n` in `GL(Ô)`, with `n - 1` raising grades, the basis `b * n` has
the same Gram matrix for the form `V.J` as the part of degree `0` of `b`. Here `E` is a CM field
containing a primitive root of unity of order `5040`. -/
lemma exists_gram_mul_eq_gram_degreeZeroPart [Fintype X]
    [HasPrimitiveRoot5040 E] {x : Gf E ι} {b : GL ι (𝔸f E)}
    (hb_int : (V.xFin * x.val)⁻¹ * b ∈ intGL ι (Ô E))
    (hb_deg : HasDegreeGe Y.gradeOf Y.gradeOf 0 b.val)
    (hb_inv_deg : HasDegreeGe Y.gradeOf Y.gradeOf 0 b⁻¹.val) :
    ∃ n ∈ intGL ι (Ô E),
      HasDegreeGe Y.gradeOf Y.gradeOf 1 (n.val - 1) ∧
      (b.val * n.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) * (b.val * n.val) =
        (degreeZeroPart Y.gradeOf Y.gradeOf b.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) *
          degreeZeroPart Y.gradeOf Y.gradeOf b.val := by
  set w : ι → ℤ := Y.gradeOf
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  let J' : Matrix ι ι (𝔸f E) := V.J⁻¹.map (algebraMap E (𝔸f E))
  -- The form and its inverse pair grade `d` only with grade `-d`.
  have hJ_zero {i k : ι} (h_ne : -w i ≠ w k) : J i k = 0 := by
    simpa only [J, Y.gram_eq] using Y.map_gradedGram_apply_eq_zero N h_ne
  have hJ'_deg : HasDegreeGe w (-w) 0 J' := fun i k h_lt ↦ by
    simp only [J', Y.J_inv_eq_gradedGram]
    exact Y.map_gradedGram_apply_eq_zero N⁻¹ (by grind [Pi.neg_apply])
  have hJ_deg : HasDegreeGe (-w) w 0 J := fun i k h_lt ↦ hJ_zero (by grind [Pi.neg_apply])
  have hJ_part : degreeZeroPart (-w) w J = J :=
    Matrix.ext fun i k ↦ by grind [degreeZeroPart_apply, Pi.neg_apply]
  -- The matrix `k` of `b` in the orthonormal frame `g` of the lattice lies in `GL(Ô)`.
  set g : GL ι (𝔸f E) := V.xFin * x.val
  set k : GL ι (𝔸f E) := g⁻¹ * b
  have h_gram : k.valᴴ * k.val = b.valᴴ * J * b.val := by
    simp [k, g, J, ← Space.gram_frame_inv x, mul_assoc]
  have h_gram_inv : k⁻¹.val * k⁻¹.valᴴ = b⁻¹.val * J' * b⁻¹.valᴴ := by
    simp [k, g, J', ← Space.frame_mul_conjTranspose x, mul_assoc]
  have hbJ_deg : HasDegreeGe (-w) w 0 (b.valᴴ * J) :=
    hb_deg.conjTranspose.mul hJ_deg (zero_add 0).ge
  have hG_deg : HasDegreeGe (-w) w 0 (k.valᴴ * k.val) := by
    simpa only [h_gram] using hbJ_deg.mul hb_deg (zero_add 0).ge
  have hG'_deg : HasDegreeGe w (-w) 0 (k⁻¹.val * k⁻¹.valᴴ) := by
    simpa only [h_gram_inv] using
      (hb_inv_deg.mul hJ'_deg (zero_add 0).ge).mul hb_inv_deg.conjTranspose (zero_add 0).ge
  obtain ⟨n, hn_int, hn_deg, hn⟩ := exists_gram_eq_degreeZeroPart hb_int hG_deg hG'_deg
  refine ⟨n, hn_int, hn_deg, ?_⟩
  rw [gram_mul, ← h_gram, hn, h_gram, degreeZeroPart_mul hbJ_deg hb_deg,
    degreeZeroPart_mul hb_deg.conjTranspose hJ_deg, degreeZeroPart_conjTranspose, hJ_part]

/-- Iwasawa decomposition for the flag of the grades of the grading `Y` of `V`, over a CM field with
a primitive root of unity of order 5040: for every point `x` of the finite adelic unitary group
there is a `u` such that `(1, u)`, the adelic element that is `1` at the infinite places, lies in
`Y.unipotent` (its matrix in rational coordinates, minus `1`, raises grades) and the lattice
`V.lattice (u * x)` of the point `u * x` is graded, that is, contains the part in each grade of each
of its vectors. -/
lemma exists_isGraded [Fintype X] [HasPrimitiveRoot5040 E] (x : Gf E ι) :
    ∃ u : Gf E ι, ((1, u) : G E ε) ∈ Y.unipotent ∧ Y.IsGraded (V.lattice (u * x)) := by
  -- The lattice has a basis `b * n` with the Gram matrix of the part `d` of degree `0` of `b`. So
  -- `v = b * n * d⁻¹` is a unipotent isometry, and `v⁻¹` carries the lattice to the span of `d`.
  obtain ⟨b, hb_int, hb_deg, hb_inv_deg⟩ := Y.exists_basis_hasDegreeGe (V.xFin * x.val)
  obtain ⟨n, hn_int, hn_deg, hn⟩ :=
    Y.exists_gram_mul_eq_gram_degreeZeroPart hb_int hb_deg hb_inv_deg
  set w : ι → ℤ := Y.gradeOf
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  set d : Matrix ι ι (𝔸f E) := degreeZeroPart w w b.val
  let d' : Matrix ι ι (𝔸f E) := degreeZeroPart w w b⁻¹.val
  have hd_inv : d * d' = 1 := by
    rw [← degreeZeroPart_mul hb_deg hb_inv_deg, b.mul_inv, degreeZeroPart_one]
  let v : Matrix ι ι (𝔸f E) := b.val * n.val * d'
  have hv_gram : vᴴ * J * v = J := by
    rw [gram_mul, hn, ← gram_mul, hd_inv, conjTranspose_one, one_mul, mul_one]
  have hv_deg : HasDegreeGe w w 1 (v - 1) := by
    have h_eq : v - 1 = (b.val - d) * d' + b.val * (n.val - 1) * d' := by
      simp [v, sub_mul, mul_sub, hd_inv]
    have hd'_deg : HasDegreeGe w w 0 d' := hasDegreeGe_degreeZeroPart _
    have h_left : HasDegreeGe w w 1 ((b.val - d) * d') :=
      hb_deg.sub_degreeZeroPart.mul hd'_deg (add_zero 1).ge
    have h_right : HasDegreeGe w w 1 (b.val * (n.val - 1) * d') :=
      (hb_deg.mul hn_deg (zero_add 1).ge).mul hd'_deg (add_zero 1).ge
    intro i k h_lt
    rw [h_eq, Matrix.add_apply, h_left i k h_lt, h_right i k h_lt, add_zero]
  obtain ⟨g, hg⟩ : ∃ g : Gf E ι, V.ratCoordMatrixFin g = v := by
    refine ⟨U.of isUnit_one (V.xFin⁻¹.val * v * V.xFin.val) ?_, ?_⟩
    · rw [gram_mul, gram_mul, gram_inv_of_gram_eq V.gram_xFin, hv_gram, V.gram_xFin]
    · simp [Space.ratCoordMatrixFin, U.of, mul_assoc]
  have hg_mem : ((1, g) : G E ε) ∈ Y.unipotent := Y.mem_unipotent.2 fun i k h_lt ↦ by
    -- The matrix of `(1, g)` is `1` at the infinite places and `v` at the finite places.
    simpa [V.ratCoordMatrix_inr, hg, Prod.ext_iff, Matrix.one_apply, apply_ite Prod.fst,
      apply_ite Prod.snd] using (hv_deg i k h_lt : (v - 1) i k = 0)
  have h_lattice (y : ι → 𝔸f E) : y ∈ V.lattice (g⁻¹ * x) ↔ d' *ᵥ y ∈ intVectors (Ô E) ι := by
    rw [← Space.mulVec_mem_lattice_mul (g := g), mul_inv_cancel_left, hg,
      ← mulVec_mem_intVectors_iff (mul_mem hb_int hn_int)]
    simp [Space.mem_lattice, v, intVectors, mul_assoc]
  refine ⟨g⁻¹, by simpa using inv_mem hg_mem, fun e y hy ↦ ?_⟩
  rw [h_lattice] at hy ⊢
  rw [Y.degreeZeroPart_mulVec_gradeProj]
  intro i
  simpa [gradeProj, mulVec_diagonal, ite_mem, d', w] using
    fun (_ : Y.gradeOf i = e) ↦ hy i

end Grading

end New

end

end GrhPort9

-- Lib.Weil.Periods.StringPowers
section GrhPort10

/-!
# The string of a graded space as the powers `𝔢 ^ i`

The orthogonal complement of `X` in a graded space with a string of `s` vectors behaves like
`E[𝔢] / (𝔢 ^ s)`: the vector called `𝔢 ^ i` is `New.Grading.stringPower`, a multiple of the string
vector with number `i`. That vector has grade `s - 1 - 2 * i`.

* `New.Grading.shift_mulVec_stringPower`: `New.Grading.shift` is the multiplication by `𝔢`.
* `New.Grading.form_stringPower`: `𝔢 ^ i` and `𝔢 ^ l` pair to `-N` if `i + l = s - 1`, else to `0`.
* `New.Grading.middlePower`, `New.Grading.form_middlePower`: for odd `s` the power of `𝔢` of
  grade `0` is the vector `z_N`, of norm `-N`.
* `New.Grading.stringMap_mulVec_stringPower`: the map `New.Grading.stringMap` between neighbouring
  spaces is the projection `E[𝔢] / (𝔢 ^ s) → E[𝔢] / (𝔢 ^ (s - 1))`.
* `New.Grading.exists_stringSum_eq`, `New.Grading.stringMapFin_stringSum`: over the finite adeles
  the `𝔢 ^ i` span the complement of `X` (the vectors fixed by the projection
  `New.Grading.stringProj` to the span of the string vectors), and `New.Grading.stringMapFin`
  keeps the coordinates in `𝔢 ^ i` for `i < s - 1`.

Notions from other files:
* `New.Space E ι ε`: a hermitian matrix `V.J` over `E`, indexed by `ι`, with an adelic point;
* `New.Grading V N X s`: an identification `X ⊕ Fin s ≃ ι` under which string vector `i` pairs only
  with string vector `s - 1 - i`, to `1` (to `-N` in the middle), a constant `c = star c ≠ 0`, and
  the fact `N = star N ≠ 0`;
* `New.Grading.shift`: the matrix, with entries in `E` seen as adeles by the diagonal embedding
  `toAdele`, that kills `X` and the last string vector and raises the number of any other string
  vector by one, up to a factor;
* `New.Grading.stringMap`, `New.Grading.stringMapFin`: the map that kills `X` and the string vector
  `s - 1` and keeps the number of any other string vector, up to a factor, and its part at the
  finite adeles;
-/

open Matrix

noncomputable section

namespace New.Grading

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s)

/-- The coefficient of `𝔢 ^ i` at the string vector `i`: a power of the constant `c` of the grading,
times `-N` if that vector has negative grade, that is if `s ≤ 2 * i`. -/
def powerCoeff (i : ℕ) : E :=
  if 2 * i < s then Y.genericConst.val ^ (i - s / 2 : ℤ) else -N * Y.genericConst.val ^
    (i - (s - 1) / 2 : ℤ)

/-- The vector `𝔢 ^ i` of the complement `E[𝔢] / (𝔢 ^ s)` of `X`: the multiple `Y.powerCoeff i` of
the string vector `i`, and `0` for `s ≤ i`. -/
def stringPower (i : ℕ) (k : ι) : E :=
  (Y.indexEquiv.symm k).elim 0 fun b : Fin s ↦ if b.val = i then Y.powerCoeff i else 0

/-- For a grading `Y` whose string has length `s`, the vector `𝔢 ^ i` is `Y.powerCoeff i` times the
`i`-th string vector. If that vector has nonnegative grade `s − 1 − 2i` (`2 * i < s`), this
coefficient is `c ^ n` for `n = i - s / 2`, where `c` is the constant `Y.genericConst`. -/
lemma powerCoeff_of_lt {i : ℕ} {n : ℤ} (hi : 2 * i < s) (hn : n = i - s / 2) :
    Y.powerCoeff i = Y.genericConst.val ^ n := by
  rw [powerCoeff, ite_eq_left hi, hn]

/-- In negative grade (`s ≤ 2 * i`) the coefficient of `𝔢 ^ i` is `-N * c ^ n` for
`n = i - (s - 1) / 2`. -/
lemma powerCoeff_of_le {i : ℕ} {n : ℤ} (hi : s ≤ 2 * i) (hn : n = i - (s - 1) / 2) :
    Y.powerCoeff i = -N * Y.genericConst.val ^ n := by
  rw [powerCoeff, ite_eq_right hi.not_gt, hn]

/-- The coefficient `Y.powerCoeff i` of `𝔢 ^ i` is nonzero, as `c` and `N` are. -/
lemma powerCoeff_ne_zero (i : ℕ) : Y.powerCoeff i ≠ 0 := by
  simp [powerCoeff, ite_eq_iff, zpow_ne_zero _ Y.genericConst.property.left,
    Y.N_ne_zero_and_star_eq.left]

/-- For `i < s` the vector `𝔢 ^ i` is supported at the string index `i`. -/
lemma stringPower_eq_single (i : Fin s) :
    Y.stringPower i = Pi.single (Y.indexEquiv (.inr i)) (Y.powerCoeff i) := by
  funext k
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k <;>
    simp [stringPower, Pi.single_apply, Fin.ext_iff]

lemma stringPower_eq_zero {i : ℕ} (hi : s ≤ i) : Y.stringPower i = 0 := by
  funext k
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k
  · simp [stringPower]
  · simp [stringPower, show b.val ≠ i by omega]

/-- The factor by which `Y.shift` takes the string vector `i` to the next one (the `if` below,
times `c`), times the coefficient `Y.powerCoeff i` of `𝔢 ^ i`, is the coefficient of
`𝔢 ^ (i + 1)`. -/
lemma shift_factor_mul_powerCoeff (i : ℕ) :
    Y.genericConst * (if 2 * i + 1 = s then -N else if 2 * (i + 1) = s then -N * Y.genericConst else
      1) *
      Y.powerCoeff i = Y.powerCoeff (i + 1) := by
  have hc : Y.genericConst.val ≠ 0 := Y.genericConst.property.left
  have h_nonneg (hi : 2 * i < s) : Y.powerCoeff i = Y.genericConst.val ^ (i - s / 2 : ℤ) :=
    Y.powerCoeff_of_lt hi rfl
  -- The grade `s - 1 - 2 * i` of `𝔢 ^ i` is `0`, `1`, at least `2`, or negative.
  obtain h | h | h | h :
      2 * i + 1 = s ∨ 2 * (i + 1) = s ∨ 2 * (i + 1) < s ∨ s ≤ 2 * i := by omega
  · have h_next : Y.powerCoeff (i + 1) = -N * Y.genericConst.val ^ (i - s / 2 + 1 : ℤ) :=
      Y.powerCoeff_of_le (by omega) (by omega)
    grind [zpow_add_one₀]
  · have h_next : Y.powerCoeff (i + 1) = -N * Y.genericConst.val ^ (i - s / 2 + 2 : ℤ) :=
      Y.powerCoeff_of_le (by omega) (by omega)
    rw [ite_eq_right (by omega), ite_eq_left h, h_nonneg (by omega), h_next, zpow_add₀ hc, zpow_two]
    ring
  · have h_next : Y.powerCoeff (i + 1) = Y.genericConst.val ^ (i - s / 2 + 1 : ℤ) :=
      Y.powerCoeff_of_lt h (by omega)
    grind [zpow_add_one₀]
  · have h_cur : Y.powerCoeff i = -N * Y.genericConst.val ^ (i - (s - 1) / 2 : ℤ) :=
      Y.powerCoeff_of_le h rfl
    have h_next : Y.powerCoeff (i + 1) = -N * Y.genericConst.val ^ (i - (s - 1) / 2 + 1 : ℤ) :=
      Y.powerCoeff_of_le (by omega) (by omega)
    grind [zpow_add_one₀]

/-- For a grading `Y` of `V` as `X` plus a string of length `s`, write `𝔢 ^ i` for
`Y.stringPower i`: the vector of the complement `E[𝔢] / (𝔢 ^ s)` of `X` that is a fixed multiple of
the `i`-th string vector, and `0` for `s ≤ i`. The matrix `Y.shift`, which kills `X` and acts on
this complement as multiplication by `𝔢`, sends `𝔢 ^ i` (seen over the adeles by the diagonal
embedding `toAdele`) to `𝔢 ^ (i + 1)`, for every `i < s`. For `i + 1 = s` the image is `0`. -/
lemma shift_mulVec_stringPower (i : Fin s) :
    Y.shift *ᵥ toAdele ∘ Y.stringPower i = toAdele ∘ Y.stringPower (i + 1) := by
  funext k
  rw [shift, ← RingHom.map_mulVec, stringPower_eq_single, mulVec_single]
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k
  · simp [stringPower]
  · -- At the string index `b` both sides are `Y.powerCoeff (i + 1)` if `b = i + 1`, else `0`.
    by_cases hb : b.val = i + 1 <;> simp [stringPower, hb, ← Y.shift_factor_mul_powerCoeff i]

/-- The vectors `𝔢 ^ i` and `𝔢 ^ l`, that is `Y.stringPower i` and `Y.stringPower l`, pair under
the hermitian form `V.J` to `-N` if `i + l = s - 1`, and to `0` otherwise. -/
lemma form_stringPower (i l : Fin s) :
    star (Y.stringPower i) ⬝ᵥ V.J *ᵥ Y.stringPower l = if i.val + l + 1 = s then -N else 0 := by
  obtain ⟨hc, hc_star⟩ : Y.genericConst.val ≠ 0 ∧ star Y.genericConst.val = Y.genericConst.val :=
    Y.genericConst.property
  -- Only the entry of `V.J` at the string indices `i` and `l` enters.
  have h_entry : star (Y.stringPower i) ⬝ᵥ V.J *ᵥ Y.stringPower l = star (Y.powerCoeff i) *
      (if i = l.rev then if i = l then -N else 1 else 0) * Y.powerCoeff l := by
    simp [stringPower_eq_single, Y.gram_eq, gradedGram, Pi.star_single, mul_comm]
  rw [h_entry]
  by_cases h_sum : i.val + l + 1 = s
  · rw [ite_eq_left h_sum, ite_eq_left (show i = l.rev by grind)]
    -- The exponents of `c` are opposite, and exactly one factor `-N` occurs.
    obtain h | h | h := lt_trichotomy i l
    · have h_i : Y.powerCoeff i = Y.genericConst.val ^ (i - s / 2 : ℤ) :=
        Y.powerCoeff_of_lt (by omega) rfl
      have h_l : Y.powerCoeff l = -N * Y.genericConst.val ^ (-(i - s / 2) : ℤ) :=
        Y.powerCoeff_of_le (by omega) (by omega)
      rw [ite_eq_right h.ne, h_i, h_l, star_zpow₀, hc_star, _root_.zpow_neg]
      field_simp
    · have h_i : Y.powerCoeff i = Y.genericConst.val ^ (0 : ℤ) :=
        Y.powerCoeff_of_lt (by omega) (by omega)
      simp [← h, h_i]
    · have h_i : Y.powerCoeff i = -N * Y.genericConst.val ^ (i - (s - 1) / 2 : ℤ) :=
        Y.powerCoeff_of_le (by omega) rfl
      have h_l : Y.powerCoeff l = Y.genericConst.val ^ (-(i - (s - 1) / 2) : ℤ) :=
        Y.powerCoeff_of_lt (by omega) (by omega)
      rw [ite_eq_right h.ne', h_i, h_l, star_mul, star_neg, Y.N_ne_zero_and_star_eq.right,
        star_zpow₀, hc_star, _root_.zpow_neg]
      field_simp
  · simp [h_sum, show i ≠ l.rev by grind]

/-- The vector `z_N`: for a string of odd length `s = 2 * n + 1` it is the power `𝔢 ^ n`, the one
of grade `0`. -/
def middlePower : ι → E := Y.stringPower (s / 2)

/-- For a string of odd length `s = 2 * n + 1`, the vector `z_N` is the string vector with number
`n`. -/
lemma middlePower_eq_single (n : Fin s) (hn : 2 * n.val + 1 = s) :
    Y.middlePower = Pi.single (Y.indexEquiv (.inr n)) 1 := by
  have h_coeff : Y.powerCoeff n = Y.genericConst.val ^ (0 : ℤ) :=
    Y.powerCoeff_of_lt (by omega) (by omega)
  rw [middlePower, show s / 2 = n by omega, stringPower_eq_single, h_coeff, zpow_zero]

/-- For a grading `Y` of `V` as `X ⊕ J_s` whose string has odd length `s = 2 * n + 1`, consider the
vector `z_N = 𝔢 ^ n` (`Y.middlePower`, a multiple of the middle string vector). It has grade `0`:
its entry vanishes at every basis index `k` of nonzero grade `Y.gradeOf k`. The grade is `0` on `X`
and `s − 1 − 2i` on the `i`-th string vector. -/
lemma middlePower_apply_eq_zero (hs : Odd s) {k : ι} (hk : Y.gradeOf k ≠ 0) :
    Y.middlePower k = 0 := by
  obtain ⟨n, hn⟩ := hs
  -- The only nonzero entry is at the string index `n`, of grade `s - 1 - 2 * n = 0`.
  have h_grade : Y.gradeOf (Y.indexEquiv (.inr ⟨n, by omega⟩)) = 0 := by simp [gradeOf, hn]
  rw [Y.middlePower_eq_single ⟨n, by omega⟩ hn.symm, Pi.single_eq_of_ne]
  rintro rfl
  exact hk h_grade

/-- For a grading `Y` of `V` as `X ⊕ J_s` whose string has odd length `s = 2 * n + 1`, the vector
`z_N = 𝔢 ^ n` (`Y.middlePower`, the multiple of the middle string vector of grade `0`) has norm `-N`
under the hermitian form `V.J`. -/
lemma form_middlePower (hs : Odd s) : star Y.middlePower ⬝ᵥ V.J *ᵥ Y.middlePower = -N := by
  obtain ⟨n, hn⟩ := hs
  have h_form : star (Y.stringPower n) ⬝ᵥ V.J *ᵥ Y.stringPower n =
      if n + n + 1 = s then -N else 0 :=
    Y.form_stringPower ⟨n, by omega⟩ ⟨n, by omega⟩
  rw [middlePower, show s / 2 = n by omega, h_form, ite_eq_left (by omega)]

/-- For gradings `Y` and `Y'` of string lengths `s` and `s - 1` with the same constant `c`, the
factor of `Y.stringMap Y'` at the string vector `i` (the two `if`s below) times the coefficient of
`𝔢 ^ i` in `Y` is its coefficient in `Y'`. -/
lemma stringMap_factor_mul_powerCoeff (Y' : Grading V' N X' (s - 1))
    (hc : Y'.genericConst = Y.genericConst) (i : ℕ) :
    (if Odd s ↔ 2 * i + 1 < s then 1 else Y.genericConst.val) * (if 2 * i + 1 = s then -N else 1) *
      Y.powerCoeff i = Y'.powerCoeff i := by
  have hc_ne : Y.genericConst.val ≠ 0 := Y.genericConst.property.left
  -- The exponent of `c` in the factor.
  set e : ℤ := if s % 2 = 1 ↔ 2 * i + 1 < s then 0 else 1
  have h_factor : (if Odd s ↔ 2 * i + 1 < s then 1 else Y.genericConst.val) = Y.genericConst.val ^
    e := by
    simp [e, Nat.odd_iff]
  rw [h_factor]
  have h_nonneg (hi : 2 * i < s) : Y.powerCoeff i = Y.genericConst.val ^ (i - s / 2 : ℤ) :=
    Y.powerCoeff_of_lt hi rfl
  -- The grade of `𝔢 ^ i` is positive, `0` or negative.
  obtain h | h | h := lt_trichotomy (2 * i + 1) s
  · have h_right : Y'.powerCoeff i = Y'.genericConst.val ^ (e + (i - s / 2) : ℤ) :=
      Y'.powerCoeff_of_lt (by omega) (by omega)
    rw [ite_eq_right h.ne, mul_one, h_nonneg (by omega), h_right, hc, zpow_add₀ hc_ne]
  · have h_right : Y'.powerCoeff i = -N * Y'.genericConst.val ^ (e + (i - s / 2) : ℤ) :=
      Y'.powerCoeff_of_le (by omega) (by omega)
    rw [ite_eq_left h, h_nonneg (by omega), h_right, hc, zpow_add₀ hc_ne]
    ring
  · have h_left : Y.powerCoeff i = -N * Y.genericConst.val ^ (i - (s - 1) / 2 : ℤ) :=
      Y.powerCoeff_of_le (by omega) rfl
    have h_right : Y'.powerCoeff i = -N * Y'.genericConst.val ^ (e + (i - (s - 1) / 2) : ℤ) :=
      Y'.powerCoeff_of_le (by omega) (by omega)
    rw [ite_eq_right h.ne', h_left, h_right, hc, zpow_add₀ hc_ne]
    ring

/-- Let `Y'` be a grading of a second space `V'` with the same `N` and string length `s - 1`. Assume
`Y'` carries the same constant `c` as `Y`, where `c = c̄ ≠ 0` is the element of `E` that each
grading carries for the generic character. Then for `i < s` the matrix `Y.stringMap Y'` sends
`Y.stringPower i` (the vector `𝔢 ^ i` of `V`, seen over the adeles by the diagonal embedding
`toAdele`) to `Y'.stringPower i` (the vector `𝔢 ^ i` of `V'`), which is `0` for `i = s - 1`. -/
lemma stringMap_mulVec_stringPower (Y' : Grading V' N X' (s - 1))
    (hc : Y'.genericConst = Y.genericConst) (i : Fin s) :
    Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i = toAdele ∘ Y'.stringPower i := by
  funext k
  rw [stringMap, ← RingHom.map_mulVec, stringPower_eq_single, mulVec_single]
  obtain ⟨a | b, rfl⟩ := Y'.indexEquiv.surjective k
  · simp [stringPower]
  · -- At the string index `b` both sides are `Y'.powerCoeff i` if `b = i`, else `0`.
    by_cases hb : b.val = i <;>
      simp [stringPower, hb, ← Y.stringMap_factor_mul_powerCoeff Y' hc i]

/-- The vector `∑ i < s, t i • 𝔢 ^ i` over the finite adeles, with coefficients `t`. -/
def stringSum (t : ℕ → 𝔸f E) : ι → 𝔸f E :=
  ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y.stringPower i

variable {Y}

lemma stringProj_stringSum [Fintype X] (t : ℕ → 𝔸f E) :
    Y.stringProj (Y.stringSum t) = Y.stringSum t :=
  stringProj_eq_self_iff.2 (by simp [stringSum, stringPower])

/-- At the string index `b` the sum `∑ t i • 𝔢 ^ i` has the entry `Y.powerCoeff b * t b`. -/
lemma stringSum_apply_inr (t : ℕ → 𝔸f E) (b : Fin s) :
    Y.stringSum t (Y.indexEquiv (.inr b)) = algebraMap E (𝔸f E) (Y.powerCoeff b) * t b := by
  simp [stringSum, stringPower, apply_ite (algebraMap E (𝔸f E)), mul_comm]

/-- The vectors `𝔢 ^ i` span the complement of `X` over the finite adeles: a vector `y` fixed by
the projection `Y.stringProj` to the span of the string is a sum `∑ t i • 𝔢 ^ i`. -/
lemma exists_stringSum_eq [Fintype X] {y : ι → 𝔸f E} (hy : Y.stringProj y = y) :
    ∃ t : ℕ → 𝔸f E, Y.stringSum t = y := by
  -- The coefficient of `𝔢 ^ i` is the entry of `y` at the string index `i` over `Y.powerCoeff i`.
  let t (i : ℕ) : 𝔸f E := if hi : i < s then
    algebraMap E (𝔸f E) (Y.powerCoeff i)⁻¹ * y (Y.indexEquiv (.inr ⟨i, hi⟩)) else 0
  refine ⟨t, funext fun k ↦ ?_⟩
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k
  · -- Both vectors are fixed by the projection, so both vanish at the indices in `X`.
    rw [stringProj_eq_self_iff.1 (stringProj_stringSum t) a, stringProj_eq_self_iff.1 hy a]
  · simp [stringSum_apply_inr, t, ← mul_assoc, ← map_mul, Y.powerCoeff_ne_zero b]

/-- For gradings with the same constant `c`, the map `Y.stringMapFin Y'`, the finite part of
`Y.stringMap Y'`, sends `𝔢 ^ i` to `𝔢 ^ i`. -/
lemma stringMapFin_stringPower {Y' : Grading V' N X' (s - 1)}
    (hc : Y'.genericConst = Y.genericConst) (i : Fin s) :
    Y.stringMapFin Y' (algebraMap E (𝔸f E) ∘ Y.stringPower i) =
      algebraMap E (𝔸f E) ∘ Y'.stringPower i := by
  funext k
  have h_adele : (Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i) k = toAdele (Y'.stringPower i k) :=
    congrFun (Y.stringMap_mulVec_stringPower Y' hc i) k
  -- Take the finite component.
  simpa [stringMapFin, mulVec, dotProduct, Prod.snd_sum, toAdele] using congrArg Prod.snd h_adele

/-- For gradings `Y` and `Y'` of string lengths `s` and `s - 1` with the same constant `c`, the map
`Y.stringMapFin Y'`, the finite part of `Y.stringMap Y'`, acts on the sums `∑ t i • 𝔢 ^ i` as the
projection `E[𝔢] / (𝔢 ^ s) → E[𝔢] / (𝔢 ^ (s - 1))`: it keeps `t i` for `i < s - 1`. -/
lemma stringMapFin_stringSum {Y' : Grading V' N X' (s - 1)} (hc : Y'.genericConst = Y.genericConst)
    (t : ℕ → 𝔸f E) :
    Y.stringMapFin Y' (Y.stringSum t) = Y'.stringSum t := by
  calc Y.stringMapFin Y' (Y.stringSum t)
    _ = ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y'.stringPower i := by
      rw [stringSum, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, stringMapFin_stringPower hc ⟨i, Finset.mem_range.1 hi⟩]
    _ = Y'.stringSum t := by
      -- The term for `i = s - 1` vanishes in `Y'`.
      refine (Finset.sum_subset (by simp) fun i _ hi ↦ ?_).symm
      simp [Y'.stringPower_eq_zero (show s - 1 ≤ i by simpa using hi)]

end New.Grading

end

end GrhPort10
