module

public import Lib.Adelic.Reduction.FirstMinimumShortBases
public import GrhPort.G288_8
public import Lib.Shimura.HeckeTower.Model
public import Lib.Shimura.AbelianScheme.IsogenyFlatness
public import Lib.Shimura.ArcExtension
public import Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
public import Lib.Shimura.Uniformisation.AppellHumbert
public import Lib.Shimura.Uniformisation.BallModel
public import Lib.Shimura.Uniformisation.LieExponential
public import Lib.General.Geometry.GaloisCovers
public import Lib.General.Geometry.SerreTheorem

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.GaloisRep.Main.QuadraticStep
section GrhPort0

/-!
# Split places over ℚ(√−d) and quadratic steps with prescribed splitting

Let `K = ℚ(√-d)` (`New.QuadField` d, d ≡ 3 mod 4). For a CM field `E` containing `K`, we study the
places of `E` above split places of `K` prime to `d` (`New.GaloisRep.IsSplitPrimeToDisc`). For
stably unramified `E`, above each such place of `K` one can be chosen so that neither it nor its
conjugate equals one of two given places. We also construct a quadratic step `E'` over any stably
unramified CM field `E` (`New.HasPrimitiveRoot5040`: `E` contains a primitive 5040th root of unity).
The field `E'` contains `ℚ(√-D)` and has prescribed behaviour at the places over a given integer
`n`.

## Main definitions and results

* `New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below`: such a place differs from its complex
  conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`: if E satisfies
  `New.HasPrimitiveRoot5040`, each such place of K has a place of E above it such that neither it
  nor its conjugate equals one of two given places.
* `New.GaloisRep.exists_isQuadraticStep`, `New.GaloisRep.exists_isStep_hasQuadSubfield`: the step
  `E' = stepField χ`, for a character `χ` of `Gal(Ω/E)`, with the idele character of `χ`
  (`New.GaloisRep.IsQuadraticStep`).

Notions from other files:
* `New.GaloisRep.IsSplitPrimeToDisc`: The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b,
  b ∈ ℤ, that is coprime to its conjugate x̄.
* `New.IsStep`: A step `E'/E`: `E` is stably unramified, and `E'` is a CM field Galois over `E` of
  prime degree.
* `New.QZChar`: Continuous characters of a group with values in `New.QZ` = ℚ/ℤ; `QZ.mk r` is the
  class of `r : ℚ`, so `QZ.mk 2⁻¹` is `1 / 2`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

namespace New.GaloisRep

/-!
## Places above split primes of ℚ(√−d)

`star w` is the complex conjugate of a place `w`, `New.FinPlace.q w` its norm and
`New.FinPlace.below w` the place below it; `w.IsSplit` says that `star w ≠ w`.
-/

section SplitPlaceCount

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {d : ℕ} [HasQuadSubfield d E]
  {w : FinPlace E}

/-- A place `w` of `E` above a split place of `ℚ(√−d)` prime to `d`
(`New.GaloisRep.IsSplitPrimeToDisc`) is split: it differs from its complex conjugate. -/
lemma IsSplitPrimeToDisc.isSplit_of_below (hw : IsSplitPrimeToDisc (w.below (QuadField d))) :
    w.IsSplit := by
  grind [below_star, isSplit_and_prime_q]

/-- For a finite set S of finite places of the CM field E and a nonzero natural number ℓ, almost all
finite places w satisfy three conditions. Neither w nor its complex conjugate lies in S, and ℓ does
not lie in the prime ideal of w. -/
lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) :
    ∀ᶠ w : FinPlace E in cofinite, w ∉ S ∧ star w ∉ S ∧ ↑ℓ ∉ w.asIdeal := by
  filter_upwards [S.eventually_cofinite_notMem, S.finite_toSet.star.eventually_cofinite_notMem,
    (finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem] with w h h_star h_ℓ
  exact ⟨h, by simpa using h_star, h_ℓ⟩

/-- Let E contain a primitive 5040th root of unity and contain K = ℚ(√−d), let u be a split place of
K prime to d (`New.GaloisRep.IsSplitPrimeToDisc`), and let a, b be places of E. Then some place v of
E lies above u such that neither v nor its conjugate equals a or b. -/
lemma IsSplitPrimeToDisc.exists_place_above_ne [U : HasPrimitiveRoot5040 E]
    {u : FinPlace (QuadField d)} (hu : IsSplitPrimeToDisc u) (a b : FinPlace E) :
    ∃ v : FinPlace E, v.below (QuadField d) = u ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by
  classical
  -- Otherwise only `a`, `b` and their conjugates lie over `p = u.q`. If `p ∤ m`, the field of
  -- `m`-th roots of unity then has at most four primes over `p`, unramified of degree the order of
  -- `p` modulo `m`. This is too few for `m = 80` and for `m = 63`, so `p` divides both.
  by_contra h_none
  obtain ⟨ζ, hζ⟩ := U.exists_primitive_root
  obtain ⟨-, hp, h_over⟩ := hu.isSplit_and_prime_q
  have : Fact u.q.Prime := ⟨hp⟩
  have h_four (v : FinPlace E) (hv : ↑u.q ∈ (v.below (QuadField d)).asIdeal) :
      v ∈ ({a, b, star a, star b} : Finset (FinPlace E)) := by
    grind [=_ below_star, star_star, (h_over (v.below _)).mpr hv]
  -- `k` is an exponent of the units modulo `m`, so it bounds the order of `p`.
  have h_dvd (m e : ℕ) (k : ℕ+) [NeZero m] (hm : 5040 = e * m) (hk : 4 * (k : ℕ) < m.totient)
      (h_exp : ∀ x : ZMod m, IsUnit x → x ^ (k : ℕ) = 1) : u.q ∣ m := by
    by_contra h_not
    obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ E, IsCyclotomicExtension {m} ℚ K :=
      ⟨_, (hζ.pow (by lia) hm).intermediateField_adjoin_isCyclotomicExtension _⟩
    have h_primes : ((span {(u.q : ℤ)}).primesOver (𝓞 K)).ncard ≤ 4 := by
      have h_sub : (span {(u.q : ℤ)}).primesOver (𝓞 K) ⊆
          ↑(({a, b, star a, star b} : Finset (FinPlace E)).image fun v ↦ (v.below K).asIdeal) := by
        rintro P ⟨hP_prime, hP_liesOver⟩
        letI : P.LiesOver (span {(u.q : ℤ)}) := hP_liesOver
        have hP_ne : P ≠ ⊥ :=
          Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(u.q : ℤ)})
            (by simpa using hp.ne_zero) P
        obtain ⟨hP_over⟩ := hP_liesOver
        -- `P = v.below K` for some place `v` of `E`
        obtain ⟨v, ⟨⟩⟩ := FinPlace.comap_surjective (algebraMap K E) ⟨P, hP_prime, hP_ne⟩
        exact mem_image_of_mem _ (h_four v (by simpa using hP_over.le))
      grw [ncard_le_ncard h_sub, ncard_coe_finset, card_image_le, card_le_four]
    have h_order : orderOf (u.q : ZMod m) ≤ k :=
      orderOf_le_of_pow_eq_one k.pos (h_exp _ (ZMod.isUnit_prime_of_not_dvd hp h_not))
    -- `φ(m)` is the sum of `e f` over the primes above `p`, with `e = 1` and `f` the order of `p`.
    have h_sum :
        m.totient = ((span {(u.q : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (u.q : ZMod m) := by
      rw [← finrank m K, ← RingOfIntegers.rank,
        ← sum_ramification_inertia_eq_finrank (span {(u.q : ℤ)})]
      simp [ramificationIdx_eq_of_not_dvd _ K _ h_not, inertiaDeg_eq_of_not_dvd _ K _ h_not]
    grw [h_sum, h_order, h_primes] at hk
    exact hk.false
  -- `φ(80) = 32` with exponent `4`, and `φ(63) = 36` with exponent `6`.
  have h80 : u.q ∣ 80 := h_dvd 80 63 4 rfl (by decide +kernel) (by decide +kernel)
  have h63 : u.q ∣ 63 := h_dvd 63 80 6 rfl (by decide +kernel) (by decide +kernel)
  exact hp.not_dvd_one (Nat.dvd_gcd h80 h63)

end SplitPlaceCount

/-!
## Existence of a quadratic step

`New.QZChar.stepField χ` is the field cut out by the character `symmetrise χ : g ↦ χ g + χ gᶜ`,
where `gᶜ` is the conjugate of `g` by complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ
into which `E` is embedded (`EmbeddedNumberField E`).
-/

section QuadraticStep

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Nat ZMod decompGroup QZChar
  Cohomology QuadField algebraMap

/-- For `R ≠ 0` divisible by `4` and `n ≠ 0` there is `D ≡ -1 (mod R)` that is a norm `α * star α`
from `𝓞 E` and such that `-D` is a uniformiser at some place `P` prime to `n`. -/
lemma exists_norm_uniformiser (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] {R n : ℕ} (hR : R ≠ 0) (h4 : 4 ∣ R) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      R ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) := by
  obtain ⟨i, ω, hi_sq, hi_star, hω_trace, hω_norm⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  -- With `b` the odd part of `R`, the norm `C` of `1 + 2 * b * ω` is odd and `1` mod `b`, so it is
  -- prime to `R`; moreover it is `3` mod `4`.
  obtain ⟨j, b, hb_odd, hRb⟩ := exists_eq_two_pow_mul_odd hR
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC4 : C % 4 = 3 := by grind
  have hC : C.Coprime R := by cases j <;> simp [hRb, C, coprime_mul_iff_right, parity_simps]
  -- Dirichlet: a large prime `q` with `C * q ≡ -1 (mod R)`. Then `q ≡ 1 (mod 4)`, so `q` is a sum
  -- of two squares, the norm of some `s + t * i`.
  have : NeZero R := ⟨hR⟩
  obtain ⟨q, hq_large, hq, hq_mod⟩ : ∃ q > C * n * absNorm (differentIdeal ℤ (𝓞 E)),
      q.Prime ∧ (q : ZMod R) = (-unitOfCoprime C hC)⁻¹ :=
    forall_exists_prime_gt_and_eq_mod (-unitOfCoprime C hC)⁻¹.isUnit _
  have hD : R ∣ C * q + 1 :=
    (natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have : Fact q.Prime := ⟨hq⟩
  -- `4` divides `C * q + 1` and `C ≡ 3 (mod 4)`, so `q ≡ 1 (mod 4)`.
  have hq_mod_four : q % 4 ≠ 3 := by grind [h4.trans hD, Nat.mul_mod C q 4]
  obtain ⟨s, t, hst⟩ : ∃ s t : ℕ, s ^ 2 + t ^ 2 = q := Prime.sq_add_sq hq_mod_four
  -- A place `P` over `q`; being large, `q` divides none of `C`, `n` and the norm of the different.
  obtain ⟨P, hP⟩ := FinPlace.exists_natCast_mem E q
  obtain ⟨⟨hCP, hnP⟩, h_different⟩ :
      (↑C ∉ P.asIdeal ∧ ↑n ∉ P.asIdeal) ∧ ↑(absNorm (differentIdeal ℤ (𝓞 E))) ∉ P.asIdeal := by
    simpa [hq.dvd_mul, ← P.natCast_mem_iff_dvd hP, hn, C, NeZero.ne] using
      fun h ↦ eq_zero_of_dvd_of_lt h hq_large
  refine ⟨C * q, (1 + 2 * b * ω) * (s + t * i), P, hD, ?_, hnP, ?_⟩
  · -- The norm is multiplicative: `1 + 2 * b * ω` has norm `C` and `s + t * i` has norm `q`.
    have h_star : star ((1 + 2 * (b : 𝓞 E) * ω) * (s + t * i)) =
        (1 + 2 * (b : 𝓞 E) * star ω) * (s - t * i) := by simp [hi_star, sub_eq_add_neg]
    rw [h_star]
    push_cast [C, ← hst]
    linear_combination ((s : 𝓞 E) ^ 2 - (t : 𝓞 E) ^ 2 * i * i) *
        (2 * (b : 𝓞 E) * hω_trace + 4 * (b : 𝓞 E) ^ 2 * hω_norm) -
      (1 + 2 * (b : 𝓞 E) + 8 * (b : 𝓞 E) ^ 2) * (t : 𝓞 E) ^ 2 * hi_sq
  · -- `q` is unramified at `P`, since otherwise `P` would divide the different.
    have h_unram : ↑q ∉ P.asIdeal ^ 2 :=
      fun hq2 ↦ h_different (le_of_dvd (dvd_differentIdeal_of_mem_sq hq2) (absNorm_mem _))
    have hq_val : P.intValuation q = WithZero.exp (-1) := by
      simp [hP, h_unram, intValuation_eq_exp_neg_multiplicity,
        multiplicity_eq_of_dvd_of_not_dvd (k := 1), NeZero.ne]
    refine (valuation_of_algebraMap ..).trans ?_
    simp [hCP, hq_val]

/-- If `c ^ 2` lies in `E`, then every `g ∈ Gal(Ω/E)` sends `c` to `c` or to `-c`. -/
lemma apply_sqrt_eq_or_eq_neg {E : Type*} [Field E] [EmbeddedNumberField E] (g : Gal(Ω/E)) {c : Ω}
    {x : E} (hc : c ^ 2 = algebraMap E Ω x) :
    g c = c ∨ g c = -c :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by simp [← map_pow, hc])

open scoped Classical in
/-- The quadratic character of `E(b)`, where `b ≠ 0` and `b ^ 2 ∈ E`: its value at `g` is `0` if
`g b = b` and `1 / 2` otherwise. -/
lemma exists_qzChar_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E] {b : Ω} {x : E}
    (hb : b ^ 2 = algebraMap E Ω x) (hb0 : b ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      2 • χ = 0 ∧ ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹ := by
  have h_half_add : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 := by
    simpa [two_smul] using (addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)).left
  -- `g ↦ g b` takes only the values `b` and `-b`, and `g b = -b` multiplies like a sign.
  have h_cocycle (g h : Gal(Ω/E)) :
      (if (g * h) b = b then 0 else QZ.mk 2⁻¹) =
        (if g b = b then 0 else QZ.mk 2⁻¹) + if h b = b then 0 else QZ.mk 2⁻¹ := by
    cases apply_sqrt_eq_or_eq_neg g hb <;> cases apply_sqrt_eq_or_eq_neg h hb <;>
      simp [*, neg_eq_self]
  let χ : QZChar Gal(Ω/E) :=
    ⟨fun g ↦ if g b = b then 0 else .mk 2⁻¹,
      ((isLocallyConstant_smul b).comp fun c ↦ if c = b then 0 else QZ.mk 2⁻¹).continuous,
      fun g h ↦ by simpa using h_cocycle g h⟩
  refine ⟨χ, ?_, fun g ↦ rfl⟩
  ext
  simp [χ, ite_add_ite, h_half_add, two_smul]

/-- Local test: let `A` be a place of `Ω` over the place `w` of `E`. If `c ^ 2 = x` and
`1 - x * u ^ 2` lies in a power of `w` that does not contain `4`, then the decomposition group at
`A` fixes `c`. -/
lemma apply_sqrt_eq_self_of_mem_pow {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace}
    {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ} (hk : 4 ∉ w.asIdeal ^ k) {g : Gal(Ω/E)}
    (hg : g ∈ decompGroup Gal(Ω/E) A) {c : Ω} {x u : 𝓞 E} (hc : c ^ 2 = algebraMap E Ω x)
    (hu : 1 - x * u ^ 2 ∈ w.asIdeal ^ k) :
    g c = c := by
  refine (apply_sqrt_eq_or_eq_neg g hc).resolve_right fun h_neg ↦ ?_
  -- Otherwise `g` exchanges `a = 1 + c * u` and `a' = 1 - c * u`, so these have the same valuation.
  let a : Ω := 1 + c * algebraMap E Ω u
  let a' : Ω := 1 - c * algebraMap E Ω u
  have h_swap : g • a = a' := by simp [a, a', h_neg, sub_eq_add_neg]
  have h_val : A.valuation a' = A.valuation a := by rw [← h_swap]; exact val_smul hg a
  have h_two : A.valuation (a' + a) ≤ A.valuation a := A.valuation.map_add_le h_val.le le_rfl
  -- Since `(a' + a) ^ 2 = 4` and `a * a' = 1 - x * u ^ 2`, this forces `4 ∈ w ^ k`.
  have h_sum : algebraMap E Ω (4 : 𝓞 E) = (a' + a) * (a' + a) := by norm_num [a, a', map_ofNat]
  have h_prod : algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E) = a * a' := by
    simp [a, a', ← hc]
    ring
  have h_four : A.valuation (algebraMap E Ω (4 : 𝓞 E)) ≤
      A.valuation (algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E)) := by
    simpa only [h_sum, h_prod, _root_.map_mul, h_val] using mul_le_mul' h_two h_two
  rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := E)] at hk hu
  exact hk (((hA.isEquiv ..).mp h_four).trans hu)

/-- Gluing at the places over `n`: let `α * star α = D` with `D ≡ -1 (mod w ^ k)` for all `w ∣ n`.
Then there is a nonzero real `t` such that at every `w ∣ n` either `α * t` is the inverse of a
square modulo `w ^ k`, or `star w = w` and `w` is prime to `2 * α * t`. -/
lemma exists_real_twist {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
    {n k D : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {α : 𝓞 E} (hα : α * star α = D)
    (hD : ∀ w : FinPlace E, ↑n ∈ w.asIdeal → ↑(D + 1) ∈ w.asIdeal ^ k) :
    ∃ t : 𝓞 E,
      t ≠ 0 ∧ star t = t ∧
      ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
        (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
        star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal := by
  obtain ⟨i, hi, -⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  -- Order the places to pick one of each pair `w ≠ star w`, and choose `s ≡ α` at the larger one
  -- and `s ≡ 1` at the other places over `n`, modulo `w ^ k`.
  obtain ⟨_, -⟩ := exists_wellFoundedLT (FinPlace E)
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, h_mod⟩ : ∃ s : 𝓞 E, ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
      s - (if star w < w then α else 1) ∈ w.asIdeal ^ k := by
    simpa using exists_forall_sub_mem_ideal (s := (finite_natCast_mem n).toFinset) asIdeal
      (fun _ ↦ k) (by simp [prime]) (by grind [asIdeal_inj]) fun w ↦ if star w.val < w then α else 1
  have h_pow_le (w : FinPlace E) : w.asIdeal ^ k ≤ w.asIdeal := pow_le_self hk
  have h_mod_star (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) :
      star s - (if w < star w then star α else 1) ∈ w.asIdeal ^ k := by
    simpa [starRingEnd_apply, apply_ite star] using le_comap_pow _ k (h_mod (star w) (by simpa))
  by_cases hs0 : s = 0
  · -- This happens only if no place divides `n`, for `s ≡ 1` at one of `w`, `star w`.
    refine ⟨1, one_ne_zero, star_one _, fun w hw ↦ absurd ?_ (one_notMem w.asIdeal)⟩
    grind [=_ Quotient.eq_zero_iff_mem, h_pow_le w (h_mod w hw), h_pow_le w (h_mod_star w hw),
      star_zero]
  refine ⟨s * star s, by simpa, by simp [mul_comm], fun w hw ↦ ?_⟩
  specialize hD w hw
  specialize h_mod w hw
  specialize h_mod_star w hw
  rcases lt_trichotomy w (star w) with hlt | heq | hgt
  · -- `s ≡ 1` and `star s ≡ star α`, so `α * t ≡ D ≡ -1 = i ^ 2`.
    refine .inl ⟨i, ?_⟩
    grind [=_ Quotient.eq_zero_iff_mem, congrArg (Ideal.Quotient.mk (w.asIdeal ^ k)) hi]
  · refine .inr ⟨heq.symm, fun h ↦ one_notMem w.asIdeal ?_, fun h_two ↦ ?_⟩
    · -- `s ≡ star s ≡ 1`, so `α * t * star α ≡ D ≡ -1` is not in `w`.
      grind [=_ Quotient.eq_zero_iff_mem, h_pow_le w hD, h_pow_le w h_mod, h_pow_le w h_mod_star]
    · exact HasPrimitiveRoot5040.isSplit_of_two_mem h_two heq.symm
  · -- `s ≡ α` and `star s ≡ 1`, so `α * t * star α ^ 2 ≡ D ^ 2 ≡ 1`.
    exact .inl ⟨star α, by grind [=_ Quotient.eq_zero_iff_mem]⟩

/-- A place of `ℚ(√-D)` that contains `(D + 1) / 4` is split and prime to `D`. -/
lemma IsSplitPrimeToDisc.of_mem {D : ℕ} [Fact (D % 4 = 3)] {v : FinPlace (QuadField D)}
    (hv_mem : ↑((D + 1) / 4) ∈ v.asIdeal) :
    IsSplitPrimeToDisc v := by
  -- With `betaK = (1 + √-D) / 2`, the prime `v` contains `betaK * (1 - betaK)`, hence `betaK` or
  -- `betaK - 1`. As `star betaK = 1 - betaK`, each adds up with its conjugate to `1` or `-1`, so it
  -- is coprime to it.
  have h_prod : betaK D * (1 - betaK D) ∈ v.asIdeal := by rwa [betaK_mul_one_sub D]
  obtain hc | hc := v.isPrime.mem_or_mem h_prod
  · -- `b = 0`: `x = betaK` lies in `v`, and `x + star x = 1`
    exact ⟨0, by simpa using hc, 1, 1, by simp⟩
  · -- `b = 1`: `x = betaK - 1` lies in `v`, and `x + star x = -1`
    exact ⟨1, by simpa using neg_mem hc, -1, -1, by simp⟩

/-- The inertia group at a place `A` of `Ω` lies in the decomposition group at `A`. -/
lemma inertiaGroup_le_decompGroup {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace} :
    inertiaGroup Gal(Ω/E) A ≤ decompGroup Gal(Ω/E) A :=
  fun _ hg_inertia ↦ hg_inertia.left

/-- Let `b ^ 2 = α * t`, and let `A` be a place of `Ω` over the place `w` of `E`, where `4 ∉ w ^ k`.
Suppose that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u`, or that `star w = w`, `α * t ∉ w` and
`2 ∉ w`. Then the inertia group at `A` fixes `b`: by `apply_sqrt_eq_self_of_mem_pow` in the first
case, and because `b ^ 2` and `2` are units at `A` in the second. -/
lemma apply_eq_of_mem_inertiaGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    {g : Gal(Ω/E)} (hg : g ∈ inertiaGroup Gal(Ω/E) A) :
    g b = b := by
  rcases h_local with ⟨u, hu⟩ | ⟨-, hαt, h2⟩
  · exact apply_sqrt_eq_self_of_mem_pow hA hk (inertiaGroup_le_decompGroup hg) hb hu
  · have h2_val : A.valuation (2 : Ω) = 1 := hA.valuation_natCast_eq_one_iff.mpr h2
    have hαt_val : A.valuation (algebraMap E Ω ↑(α * t)) = 1 :=
      hA.valuationVia_eq_one_iff.mpr ((valuation_eq_one_iff_notMem ..).mpr hαt)
    have h_fix : g • algebraMap E Ω ↑(α * t) = algebraMap E Ω ↑(α * t) := by simp
    exact inertia_fixes_root_of_unit hg h2_val hb hαt_val h_fix

/-- Let `b ^ 2 = α * t`, and let `A` be a place of `Ω` over the place `w` of `E`, where `4 ∉ w ^ k`.
Suppose that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u`, or that `star w = w`, `α * t ∉ w` and
`2 ∉ w`. If `w` is split (`star w ≠ w`), which excludes the second case, then the decomposition
group at `A` fixes `b`. -/
lemma apply_eq_of_mem_decompGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    (h_split : w.IsSplit) {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A) :
    g b = b := by
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k :=
    h_local.resolve_right fun ⟨h_star_eq, _⟩ ↦ h_split h_star_eq
  exact apply_sqrt_eq_self_of_mem_pow hA hk hg hb hu

/-- Let `i * i = -1`, let `t ≠ 0` be real, let `α * star α = D`, and let `b ^ 2 = α * t` and
`cmConj b ^ 2 = star (α * t)`. Then `y = (i / t) * b * cmConj b` is a square root of `-D`. -/
lemma sq_eq_neg_natCast_of_sq_eq_mul {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {i α t : 𝓞 E} {D : ℕ} (hi_sq : i * i = -1) (ht : t ≠ 0) (ht_real : star t = t)
    (hα : α * star α = D) {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t))) :
    (algebraMap E Ω (i / t) * b * cmConj b) ^ 2 = algebraMap E Ω (-D : 𝓞 E) := by
  simp_rw [mul_pow, hb, hb_conj, ← map_pow, ← _root_.map_mul]
  congr
  field_simp (disch := simp [ht])
  norm_cast
  grind [star_mul]

open scoped Classical in
/-- Let `χ` be the quadratic character of `E(b)` (`hχ`), where `b ≠ 0`, `b ^ 2 = x` and
`cmConj b ^ 2 = star x`, and let `c ≠ 0` in `E`. Then `symmetrise χ` vanishes at `g` exactly when
`g` fixes `c * b * cmConj b`: both say that `g` has the same sign on `b` and on `cmConj b`. -/
lemma symmetrise_apply_eq_zero_iff {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {χ : QZChar Gal(Ω/E)} {b : Ω} {x : 𝓞 E}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹)
    (hb : b ^ 2 = algebraMap E Ω ↑x) (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑x))
    (hb0 : b ≠ 0) {c : E} (hc : c ≠ 0) (g : Gal(Ω/E)) :
    (symmetrise χ).val g = 0 ↔
      g (algebraMap E Ω c * b * cmConj b) = algebraMap E Ω c * b * cmConj b := by
  obtain ⟨h_half_add, h_half_ne⟩ : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 ∧ QZ.mk 2⁻¹ ≠ 0 := by
    simpa [two_smul] using addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)
  cases apply_sqrt_eq_or_eq_neg g hb <;> cases apply_sqrt_eq_or_eq_neg g hb_conj <;>
    simp [*, conjGal, QZChar.comap, neg_eq_self]

open scoped Classical in
/-- Let `E` be a CM field and `χ` the character of `Gal(Ω/E)` that is `0` at the `g` with `g b = b`
and `1 / 2` elsewhere. Let `symmetrise χ` be `g ↦ χ g + χ gᶜ`, where `gᶜ` is the conjugate of `g` by
complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ into which `E` is embedded
(`EmbeddedNumberField E`). Let `P` be a finite place with `n ∉ P`, let `σ` lie in the inertia group
at `placeOver P` (a chosen place of `Ω` over `P`) with `symmetrise χ σ ≠ 0`, and let the subgroup
`H` contain the inertia groups at all places of `Ω` above finite places of `E` prime to `n` of norm
`q` at most that of `P`; then every `g` has some `h ∈ H` with `g * h` in the kernels of both
`symmetrise χ` and `χ`. -/
lemma exists_mul_mem_ker_symmetrise_inf_ker {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {χ : QZChar Gal(Ω/E)} {b : Ω}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹) {n : ℕ} {P : FinPlace E}
    (hnP : ↑n ∉ P.asIdeal) {σ : decompGroup Gal(Ω/E) (placeOver P)}
    (hσ_inertia : σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P))
    (hσ_sym : (symmetrise χ).val σ ≠ 0) {H : Subgroup Gal(Ω/E)}
    (hH : inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ P.q} ⊆ H) (g : Gal(Ω/E)) :
    ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ := by
  -- `H` contains `σ` (inertia over `P`) and `conjGal σ` (inertia over `star P`).
  have hσH : (σ : Gal(Ω/E)) ∈ H := hH ⟨P, by simp [hnP], _, P.isPlaceOver_placeOver, hσ_inertia⟩
  have hσH' : conjGal (σ : Gal(Ω/E)) ∈ H :=
    hH ⟨star P, by simp [hnP], _, P.isPlaceOver_placeOver.conjPlace_star,
      hσ_inertia.conjPlace_conjGal⟩
  obtain ⟨h_half_add, h_half_ne⟩ : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 ∧ QZ.mk 2⁻¹ ≠ 0 := by
    simpa [two_smul] using addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)
  -- membership in `QZChar` is continuity and the cocycle identity, here for the trivial action
  obtain ⟨-, h_mul⟩ := χ.property
  -- The subgroup in the goal is the kernel of `g ↦ (χ g, χ (conjGal g))`, with values in
  -- `{0, 1 / 2} ^ 2`. By `hσ_sym` the images of `σ` and `conjGal σ` are `(1 / 2, 0)` and
  -- `(0, 1 / 2)` in some order, so some `σ ^ a * conjGal σ ^ c` cancels the image of `g`.
  have h_mem (g' : Gal(Ω/E)) :
      g' ∈ ker (symmetrise χ) ⊓ ker χ ↔ χ.val g' = 0 ∧ χ.val (conjGal g') = 0 := by
    change χ.val g' + χ.val (conjGal g') = 0 ∧ χ.val g' = 0 ↔ _
    grind
  obtain ⟨a, c, hac⟩ : ∃ a c : Fin 2,
      g * ((σ : Gal(Ω/E)) ^ (a : ℕ) * conjGal (σ : Gal(Ω/E)) ^ (c : ℕ)) ∈
        ker (symmetrise χ) ⊓ ker χ := by
    revert hσ_sym
    -- The goal becomes a disjunction over the four choices of `a` and `c`; it is a case check over
    -- the values `0` and `1 / 2` of `χ` at `g`, `conjGal g`, `σ` and `conjGal σ`.
    simp [-Subgroup.mem_inf, h_mem, h_mul, QZChar.comap, hχ]
    split_ifs <;> simp [*]
  exact ⟨_, mul_mem (pow_mem hσH a) (pow_mem hσH' c), hac⟩

/-- Let `k` be the norm of the ideal `(4)`. No power `w ^ k` of a finite place `w` contains `4`:
else `N(w) ^ k` would divide the norm of `4`, whose absolute value is `k`, while
`N(w) ^ k ≥ 2 ^ k > k`. -/
lemma four_notMem_pow_absNorm_span_four {E : Type*} [Field E] [NumberField E] (w : FinPlace E) :
    4 ∉ w.asIdeal ^ (span {(4 : 𝓞 E)}).absNorm := by
  intro h_mem
  have h_le : w.q ^ (Algebra.norm ℤ (4 : 𝓞 E)).natAbs ≤ (Algebra.norm ℤ (4 : 𝓞 E)).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (absNorm_dvd_norm_of_mem h_mem) (by simp)
  exact not_le.mpr (Nat.lt_pow_self w.one_lt_q) h_le

/-- Let `x ≠ 0` in `𝓞 E` be a uniformiser at the place `P`, and let `y ^ 2 = x`. Then some `σ` in
the inertia group at `placeOver P` (a place of `Ω` over `P`) sends `y` to `-y`. -/
lemma exists_mem_inertiaGroup_smul_eq_neg {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {P : FinPlace E} {x : 𝓞 E} (hx_ne : (x : E) ≠ 0)
    (hP : P.valuation E ↑x = WithZero.exp (-1)) {y : Ω} (hy : y ^ 2 = algebraMap E Ω ↑x) :
    ∃ σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P), σ • y = -y := by
  -- `x` stays a uniformiser of the decomposition field, and inertia is transitive on the square
  -- roots of a uniformiser.
  obtain ⟨h_local, -, h_unif⟩ :=
    P.isPlaceOver_placeOver.isLocalGalois_and_residueCard_eq_and_isUniformiser Gal(Ω/E)
  exact h_local.exists_inertia_smul_eq_of_pow_eq
    (h_unif (π := .mk0 (x : E) hx_ne) (P.isPlaceOver_placeOver.isUniformiser_iff.mpr hP))
    two_pos hy (neg_sq y)

/-- A `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and a natural number `D` form a quadratic step over
`E` for the integer `n`. Here `symmetrise χ` is `g ↦ χ g + χ gᶜ`, with `gᶜ` the conjugate of `g` by
complex conjugation, and `stepField χ`, the fixed field of its kernel, contains `ℚ(√-D)`. -/
structure IsQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (χ : QZChar Gal(Ω/E)) (D : ℕ)
    [HasQuadSubfield D (stepField χ)] : Prop where
  /-- `stepField χ`, with the idele character of `χ`, is a step over `E`. -/
  isStep : IsStep (stepField χ) (ideleChar χ)
  /-- For some `m`, every subgroup that contains the inertia groups at the places prime to `n` of
  norm at most `m` generates `Gal(Ω/E)` together with `ker (symmetrise χ) ⊓ ker χ`. -/
  exists_mul_mem_of_inertiaAbove_subset : ∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
    inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
    ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ
  /-- The places of `stepField χ` over `n` lie over split places of `QuadField D` prime to `D`. -/
  isSplitPrimeToDisc_below : ∀ u : FinPlace (stepField χ), ↑n ∈ u.asIdeal →
    IsSplitPrimeToDisc (u.below (QuadField D))
  /-- At a place over `n`, the decomposition group fixes `stepField χ`. -/
  decompGroup_le_ker_symmetrise : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ)
  /-- At a place over `n`, the inertia group fixes `stepField χ`, and `χ` vanishes on it. -/
  inertiaGroup_le_ker_inf : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ
  /-- At a split place over `n`, the same holds for the whole decomposition group. -/
  decompGroup_le_ker_inf_of_isSplit : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → w.IsSplit → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ

/-- For `E` a CM field containing a primitive 5040th root of unity (`HasPrimitiveRoot5040 E`) and
`n ≠ 0`, there are a `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and `D ≡ 3 (mod 4)` with the following
properties. The field `stepField χ`, the fixed field of the kernel of `g ↦ χ g + χ gᶜ` (`gᶜ` is the
conjugate of `g` by complex conjugation), contains `ℚ(√-D)`. Moreover `χ` and `D` form a quadratic
step over `E` for `n` (`New.GaloisRep.IsQuadraticStep`): `stepField χ` is a step over `E` with
prescribed splitting and ramification at the places over `n`. -/
lemma exists_isQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (hn : n ≠ 0) :
    ∃ (χ : QZChar Gal(Ω/E)) (D : ℕ) (_ : HasQuadSubfield D (stepField χ)),
      IsQuadraticStep E n χ D := by
  classical
  -- `χ` is the quadratic character of `E(b)`, `b ^ 2 = α * t`, where `α * star α = D` and `t` is
  -- real; then `stepField χ = E(√-D)`. The congruence `D ≡ -1` and the choice of `t` give the
  -- conditions over `n`; ramification of `√-D` at a place `P` prime to `n` gives the generation by
  -- inertia.
  obtain ⟨i, hi_sq, -⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  have hi : i ≠ 0 := by grind
  -- With `k` the norm of `4`, no `w ^ k` contains `4`: its norm is at least `2 ^ k > k`.
  let k : ℕ := (span {(4 : 𝓞 E)}).absNorm
  have hk (w : FinPlace E) : 4 ∉ w.asIdeal ^ k := four_notMem_pow_absNorm_span_four w
  -- The modulus makes `D ≡ 3 (mod 4)`, `n ∣ (D + 1) / 4` and `D ≡ -1 (mod w ^ k)` for `w ∣ 2 * n`.
  obtain ⟨D, α, P, ⟨M, hM⟩, hα, hnP, hP⟩ : ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      4 * n * (2 * n) ^ k ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) :=
    exists_norm_uniformiser E (by positivity) ((dvd_mul_right 4 n).mul_right _) hn
  have hD4 : Fact (D % 4 = 3) := ⟨by grind⟩
  have hD (w : FinPlace E) (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : ↑(D + 1) ∈ w.asIdeal ^ k := by
    simp [hM, pow_mem_pow (w.isPrime.mul_mem_iff_mem_or_mem.mpr hw), mul_mem_left, mul_mem_right]
  obtain ⟨t, ht, ht_real, ht_local⟩ :=
    exists_real_twist hn (by simp [k]) hα fun w hw ↦ hD w (.inr hw)
  -- `(b * cmConj b) ^ 2 = D * t ^ 2`, so `y` below is a square root of `-D`.
  obtain ⟨b, hb⟩ := Variety.IsAbsIntegrallyClosed.exists_pow_eq 2 (algebraMap E Ω ↑(α * t))
  have hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t)) := by
    rw [← map_pow, hb, cmConj_algebraMap]
  let y : Ω := algebraMap E Ω (i / t) * b * cmConj b
  have hy : y ^ 2 = algebraMap E Ω (-D : 𝓞 E) :=
    sq_eq_neg_natCast_of_sq_eq_mul hi_sq ht ht_real hα hb hb_conj
  have hy0 : y ≠ 0 := by
    simpa using hy.trans_ne (show algebraMap E Ω (-D : 𝓞 E) ≠ 0 by simp [NeZero.ne])
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy0)
  -- The character: `χ g` is `0` or `1 / 2` according as `g b = b` or `g b = -b`.
  obtain ⟨χ, hχ_two, hχ⟩ := exists_qzChar_of_sq_eq hb hb0
  have hχ_ker {g : Gal(Ω/E)} (hg : g b = b) : g ∈ ker χ := (hχ g).trans (ite_eq_left hg)
  -- `symmetrise χ` vanishes at `g` iff `g` has the same sign on `b` and on `cmConj b`, iff `g`
  -- fixes `y`.
  have h_sym (g : Gal(Ω/E)) : (symmetrise χ).val g = 0 ↔ g y = y :=
    symmetrise_apply_eq_zero_iff hχ hb hb_conj hb0 (by simp [hi, ht]) g
  -- The local test with `1 - (-D) * 1 ^ 2 = D + 1`: decomposition groups over `2 * n` fix `y`.
  have h_dec {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w)
      (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) := by
    exact fun g hg ↦ (h_sym g).mpr <|
      apply_sqrt_eq_self_of_mem_pow hA (hk w) hg hy (u := 1) (by simpa [add_comm] using hD w hw)
  -- As `-D` is a uniformiser at `P`, some `σ` in the inertia group over `P` sends `y` to `-y`.
  obtain ⟨σ, hσ_inertia, hσ⟩ := exists_mem_inertiaGroup_smul_eq_neg (by simp [NeZero.ne]) hP hy
  have hσ_sym : (symmetrise χ).val σ ≠ 0 :=
    mt (h_sym σ).mp (hσ.trans_ne (by simpa [neg_eq_self] using hy0))
  -- The step comes from `isStep_stepField`: `2 • χ = 0`, and `symmetrise χ` is nonzero and
  -- unramified above `2`.
  have h_sym_ne : symmetrise χ ≠ 0 := fun h_zero ↦ hσ_sym (by simp [h_zero])
  obtain ⟨h_step, -⟩ := isStep_stepField χ prime_two hχ_two h_sym_ne fun hA hw g hg ↦
      h_dec hA (.inl hw) (inertiaGroup_le_decompGroup hg)
  -- `y` lies in `stepField χ`, which therefore contains `ℚ(√-D)`.
  let y' : stepField χ := ⟨y, fun g ↦ (h_sym _).mp g.prop⟩
  have hy'_sq : y' ^ 2 = -(D : stepField χ) := Subtype.ext (by simp [y', hy])
  let : Algebra (QuadField D) (stepField χ) := (embOfSqrt D (y := y') hy'_sq).toAlgebra
  let h_quad : HasQuadSubfield D (stepField χ) := {}
  refine ⟨χ, D, h_quad,
    { isStep := h_step
      exists_mul_mem_of_inertiaAbove_subset := ⟨P.q, fun H hH g ↦ ?_⟩
      isSplitPrimeToDisc_below := ?_
      decompGroup_le_ker_symmetrise := fun hA hw ↦ h_dec hA (.inr hw)
      inertiaGroup_le_ker_inf := fun {A w} hA hw g hg ↦
        ⟨h_dec hA (.inr hw) (inertiaGroup_le_decompGroup hg), hχ_ker ?_⟩
      decompGroup_le_ker_inf_of_isSplit := fun {A w} hA hw h_split g hg ↦
        ⟨h_dec hA (.inr hw) hg, hχ_ker ?_⟩ }⟩
  · -- `H` contains `σ` and `conjGal σ`, inertia over `P` and over `star P`.
    exact exists_mul_mem_ker_symmetrise_inf_ker hχ hnP hσ_inertia hσ_sym hH g
  · -- A place over `n` contains `(D + 1) / 4`.
    simp +contextual [IsSplitPrimeToDisc.of_mem, hM, mul_assoc, mul_mem_right]
  · -- Inertia at `w ∣ n` fixes `b`.
    exact apply_eq_of_mem_inertiaGroup_of_sq_eq hA (hk w) hb (ht_local w hw) hg
  · -- At a split `w` the local test applies to the whole decomposition group.
    exact apply_eq_of_mem_decompGroup_of_sq_eq hA (hk w) hb (ht_local w hw) h_split hg

/-- For `E` a CM field with `HasPrimitiveRoot5040 E` and `n ≠ 0` there are a character `χ` of
`G_E = Gal(Ω/E)` and `D ≡ 3 (mod 4)` such that `E' = stepField χ` contains `ℚ(√-D)` and has the
properties (a)–(d) below, where `U` is the kernel of `symmetrise χ` and `N = U ⊓ ker χ`;
`inertiaAbove S` holds the inertia groups at the places of `Ω` above places in `S`. These are the
fields of `New.GaloisRep.IsQuadraticStep`, written out. -/
lemma exists_isStep_hasQuadSubfield (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (hn : n ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      let E' : IntermediateField E Ω := stepField χ
      let U : Subgroup Gal(Ω/E) := ker (symmetrise χ)
      let N : Subgroup Gal(Ω/E) := U ⊓ ker χ
      ∃ (D : ℕ) (_ : HasQuadSubfield D E'),
        -- (a) `E'` is a step over `E`
        IsStep E' (ideleChar χ) ∧
        -- (b) inertia away from `n` generates `Gal(Ω/E)` modulo `N`
        (∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
          inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
          ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N) ∧
        -- (c) the places of `E'` over `n` lie over split places of `QuadField D`
        (∀ u : FinPlace E', ↑n ∈ u.asIdeal → IsSplitPrimeToDisc (u.below (QuadField D))) ∧
        -- (d) decomposition and inertia groups at the places of `E` over `n`
        ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → ↑n ∈ w.asIdeal →
          decompGroup Gal(Ω/E) A ≤ U ∧
          inertiaGroup Gal(Ω/E) A ≤ N ∧
          (w.IsSplit → decompGroup Gal(Ω/E) A ≤ N) := by
  obtain ⟨χ, D, h_sub, h_step⟩ := exists_isQuadraticStep E n hn
  exact ⟨χ, D, h_sub, h_step.isStep, h_step.exists_mul_mem_of_inertiaAbove_subset,
    h_step.isSplitPrimeToDisc_below, fun hA hw ↦ ⟨h_step.decompGroup_le_ker_symmetrise hA hw,
      h_step.inertiaGroup_le_ker_inf hA hw, h_step.decompGroup_le_ker_inf_of_isSplit hA hw⟩⟩

end QuadraticStep

end New.GaloisRep

end GrhPort0

-- Lib.Shimura.IntegralModel.PELDataExistence
section GrhPort1

/-!
# Existence of PEL data at levels good at all safe places, with the form ξ and a Lagrangian

PEL data (`New.PEL`) are the arithmetic input of the moduli problem; this file constructs them.

* `New.Variety.exists_lagrangian`: an isotropic set lies in a self-annihilating subgroup.
* `New.Variety.IsSafeGoodPEL`: PEL data of given rank, level and `β`, good at all safe places.
* `New.Variety.exists_pel`: PEL data of any nonzero rank at every nonzero level divisible by some
  `N` that lies in none of the places of a given finite set `B`, good at all safe places.

Conventions: `CMBase E` is a CM type `Φ` together with a base place `v₀`; `Φ v` is the embedding the
CM type picks at `v`, `ψf` the standard character of the finite adeles, `xiForm ξ x y = ξ yᴴ x`,
`Ô E` the integral finite adeles, and `torsionClass` the quotient map onto
`AdelicTorsion E (Fin n)`, whose kernel is the vectors with entries in `Ô E`.

Notions from other files:
* `New.HasPrimitiveRoot5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.Variety.IsSafe 𝔑 w` (for `ℚ(√−d)` in `E`): the place u of ℚ(√−d) below w contains some
  (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its conjugate, and 𝔑 lies neither in w nor in any place
  above ū.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` for sources.
-/

namespace New.Variety

open NumberField InfinitePlace FractionalIdeal Algebra Ideal Nat ThetaNull AddSubgroup QuadField
  Quotient

/-- Existence of Lagrangians. For an alternating bimultiplicative pairing `e` on an abelian
group, every isotropic set lies in a subgroup equal to its own annihilator. -/
lemma exists_lagrangian {V G : Type*} [AddCommGroup V] [CommGroup G] (e : V → V → G)
    (h_sub_div : ∀ x y z : V, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y)
    (h_alt : ∀ x : V, e x x = 1) (S : Set V) (hS : IsChain (fun x y : V ↦ e x y = 1) S) :
    ∃ Λ : AddSubgroup V, S ⊆ Λ ∧ ∀ x : V, x ∈ Λ ↔ ∀ y ∈ Λ, e x y = 1 := by
  -- Take a maximal isotropic set `M` containing `S` (Zorn); it is its own annihilator.
  obtain ⟨M, h_max, hSM⟩ := hS.exists_maxChain
  have mem_iff (x : V) : x ∈ M ↔ ∀ y ∈ M, e x y = 1 := by
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
    · -- A chain gives `e x y = 1` or `e y x = 1`; expanding `e (x - y) (x - y) = 1` links the two.
      grind [h_max.isChain hx hy, h_alt (x - y), div_eq_one]
    · -- An `x` that pairs trivially with `M` can be added to the chain, so lies in it already.
      exact (h_max.2 (h_max.isChain.insert (by tauto)) (M.subset_insert x)).ge (M.mem_insert x)
  -- An annihilator is closed under subtraction, since `e` is multiplicative.
  have h_sub : ∀ x ∈ M, ∀ y ∈ M, x + -y ∈ M := by grind [=_ sub_eq_add_neg, div_self']
  exact ⟨.ofSub M (h_max.nonempty_iff.mp ⟨0⟩) h_sub, hSM, mem_iff⟩

open Filter Fin Finset in
/-- For every integer `c` of the CM field `E`, all large enough natural numbers `r` admit a padding
of `c` (`New.Variety.HasPadding E r c`). A padding is a choice of `r - 3` integers `aₗ` of `E` that
span `𝓞 E` over `ℤ` and satisfy `r = c̄ c + 3 + ∑ₗ āₗ aₗ` in `𝓞 E`, where the bar is complex
conjugation. -/
lemma eventually_hasPadding {E : Type} [Field E] [NumberField E] [IsCMField E] (c : 𝓞 E) :
    ∀ᶠ r : ℕ in atTop, HasPadding E r c := by
  -- Let `v` list `c` and a `ℤ`-basis `b` (of length `d`), and write `∑ (1 - v̄ v) = ∑ n i * b i`.
  -- This sum is real, so the norms of `c`, `c`, the `b i` and the `b i + n i` add up to the integer
  -- `2 * (1 + d) + ∑ n i ^ 2`. Pad with `∑ n i ^ 2 + 1` zeros and any number `m` of ones.
  let b : Module.Basis (Fin (Module.finrank ℤ (𝓞 E))) ℤ (𝓞 E) := Module.finBasis ℤ (𝓞 E)
  let d : ℕ := Module.finrank ℤ (𝓞 E)
  let v : Fin (1 + d) → 𝓞 E := append ![c] b
  obtain ⟨n, hn⟩ : ∃ a : Fin (Module.finrank ℤ (𝓞 E)) → ℤ, b.equivFun.symm a = ∑ l : Fin (1 + d),
    (1 - star (v l) * v l) := b.equivFun.symm.surjective (∑ l, (1 - star (v l) * v l))
  have hn_star : star (b.equivFun.symm n) = star (∑ l : Fin (1 + d), (1 - star (v l) * v l)) := by
    rw [hn]
  let zeros : ℕ := (∑ i, (n i * n i).natAbs) + 1
  -- A large `r` is `m + (1 + d + (d + zeros) + 3)` for some `m`.
  rw [← map_add_atTop_eq_nat (1 + d + (d + zeros) + 3), eventually_map]
  filter_upwards with m
  refine ⟨append (m := m) 1 (append v (append (n := zeros) (fun i ↦ b i + n i) 0)), ?_, ?_⟩
  · -- The list contains the basis `b`, so it spans.
    refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨natAdd _ (castAdd _ (natAdd _ i)), by simp [v]⟩
  -- `erw`: the list has index type `Fin (r - 3)`, which is `Fin (m + …)` only up to unfolding
  erw [sum_univ_add]
  -- Expand the norms of `b i + n i`: the cross terms `∑ n i * b i` and `∑ n i * star (b i)` are
  -- given by `hn` and `hn_star`, and they cancel the norms of `c` and of the `b i`.
  -- After this unfolding, the goal is an identity in `∑ n i * b i` and its conjugate.
  simp [v, d, zeros, sum_univ_add, sum_add_distrib, mul_add, add_mul, mul_comm] at hn hn_star ⊢
  rw [hn, hn_star]
  ring

/-- For `s ≠ 0` there is a purely imaginary `ξ` in the inverse different of `E`, with positive
imaginary parts under the CM type, that generates the inverse different at the primes of `s`. -/
lemma exists_star_eq_neg_and_im_pos {E : Type} [Field E] [CMBase E]
    [HasPrimitiveRoot5040 E] {s : ℕ} (hs : s ≠ 0) :
    ∃ (ξ : E) (c : 𝓞 E),
      -- (a) `ξ` is purely imaginary, in the upper half plane under the CM type
      star ξ = -ξ ∧ (∀ v : InfinitePlace E, 0 < (Φ v ξ).im) ∧
      -- (b) `ξ` lies in the inverse different
      (∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) ∧
      -- (c) for some `m` in the different, `m ξ` is congruent to `-1` modulo `s`
      ∃ m ∈ differentIdeal ℤ (𝓞 E), algebraMap (𝓞 E) E (s * c - 1) = m • ξ := by
  -- With `F = E⁺` and `γ ^ 2 = -1`, take `ξ = a γ + s (z - star z)`, where `a` lies in the inverse
  -- different of `F` and generates it at the primes of `s`, and the integer `z` of `E` makes every
  -- imaginary part positive.
  let F : Subfield E := maximalRealSubfield E
  obtain ⟨γ, -, hγ_sq, hγ_star, -⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  let codiffF : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := dual ℤ ℚ 1
  let codiffE : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := dual ℤ ℚ 1
  -- The ideal `(s)` and a principal multiple of the inverse different of `F` add up to `𝓞 F`.
  obtain ⟨μ₀, h_sum⟩ : ∃ μ₀ : F,
      coeIdeal (span {(s : 𝓞 F)}) + spanSingleton (nonZeroDivisors (𝓞 F)) μ₀ * codiffF = 1 :=
    IsDedekindDomain.exists_add_spanSingleton_mul_eq coeIdeal_le_one
      (by simpa [spanSingleton_eq_zero_iff]) (dual_ne_zero ℤ ℚ one_ne_zero)
  obtain ⟨c, a, ha, h_one⟩ : ∃ c : 𝓞 F, ∃ a ∈ codiffF, c • (s : F) + μ₀ * a = 1 := by
    simpa [mem_add, mem_singleton_mul, -Subtype.exists] using one_le.mp h_sum.ge
  -- `μ₀` times the inverse different lies in `𝓞 F`, so `μ₀` lies in the different.
  obtain ⟨μ, hμ, rfl⟩ : ∃ μ ∈ differentIdeal ℤ (𝓞 F), algebraMap (𝓞 F) F μ = μ₀ :=
    (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)).ge ((le_div_iff_mul_le (by simp [codiffF])).mpr
      (le_add_self.trans_eq h_sum) (mem_spanSingleton_self (nonZeroDivisors (𝓞 F)) μ₀))
  -- By `exists_hasFundDomain_toAdele`, every point of `ℂ ^ f` (`f` the number of infinite places)
  -- is moved by an integer into a ball of fixed radius `C`.
  obtain ⟨C, -, -, D, hD, -, -, h_fund⟩ := exists_hasFundDomain_toAdele (E := E)
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, ∀ v : InfinitePlace E,
      ‖Φ v (z : E) + (Φ v (a * γ / 2 / s : E) - ⟨0, C + 1⟩)‖ ≤ C := by
    obtain ⟨y, hy, -⟩ : ∃! y : E,
        toAdele.toAddMonoidHom y +
          (fun v : InfinitePlace E ↦ Φ v (a * γ / 2 / s) - { re := 0, im := C + 1 }, 0) ∈ D :=
      h_fund (fun v ↦ Φ v (a * γ / 2 / s) - ⟨0, C + 1⟩, 0)
    -- the point `y` is integral, and its shifted embeddings lie in the ball of radius `C`
    obtain ⟨hy_ball, hy_int⟩ := hD hy
    have hy_adele : algebraMap E (𝔸f E) y ∈ Ô E := by simpa using hy_int
    exact ⟨⟨y, algebraMap_mem_Ô.mp hy_adele⟩,
      fun v ↦ (norm_le_pi_norm _ v).trans (mem_closedBall_zero_iff.mp hy_ball)⟩
  refine ⟨a * γ + ↑(s * (z - star z)), μ • γ * (z - star z) + c • 1, ?_, fun v ↦ ?_, ?_,
    γ * algebraMap _ _ μ, ?_, ?_⟩
  · simp [← coe_star_ringOfIntegers, hγ_star, mem_maximalRealSubfield_iff_star_eq.mp, add_comm,
      mul_sub]
  · -- The shift by `(C + 1) i` forces `0 < Im (Φ v z) + Im (Φ v (a γ)) / (2 s)`, and
    -- `Im (Φ v ξ)` is `2 s` times this sum.
    have h_abs_im : |(Φ v (z : E) + (Φ v (a * γ / 2 / s : E) - ⟨0, C + 1⟩)).im| ≤ C :=
      (Complex.abs_im_le_norm _).trans (hz v)
    have h_im : -(C + 1) < (Φ v (z : E) + (Φ v (a * γ / 2 / s : E) - ⟨0, C + 1⟩)).im :=
      (neg_lt_neg (lt_add_one C)).trans_le (neg_le_of_abs_le h_abs_im)
    simp [field, map_ofNat] at h_im ⊢
    linarith
  · -- `ξ` lies in the inverse different of `E`: `a γ` does by transitivity, the rest is integral.
    have hξ : (a * γ + ↑(s * (z - star z)) : E) ∈ codiffE := by
      apply_rules [Submodule.add_mem, coe_mem_one, smul_mem_dual_one ℤ ℚ F _ _ E ha,
        one_le_dual_one]
    -- `ψf` is trivial on `x Ô` exactly when `x` times the different is integral.
    refine forall_ψf_mul_eq_one_iff.mpr fun e he ↦ ?_
    have he_inv : (e : E) ∈ codiffE⁻¹ := (coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)).le ⟨e, he, rfl⟩
    obtain ⟨w, -, hw⟩ : (e : E) * (a * γ + (↑(s * (z - star z)) : E)) ∈ (1 : FractionalIdeal
      (nonZeroDivisors (𝓞 E)) E) := (mem_inv_iff (by simp [codiffE])).mp he_inv _ hξ
    have h_int : IsIntegral ℤ (e * (a * γ + ↑(s * (z - star z))) : E) := by
      rw [← hw]
      exact w.prop
    rwa [← algebraMap_mem_Ô, map_mul] at h_int
  · -- Transitivity of the different; the relative different of `E / F` is trivial.
    have h_relative : differentIdeal (𝓞 F) (𝓞 E) = ⊤ := differentIdeal_eq_top (E := E)
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E),
      h_relative, ← Ideal.one_eq_top, one_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hμ)
  · -- The terms in `z - star z` agree; what is left follows from `c s + μ a = 1` and `γ ^ 2 = -1`.
    have h_one_E : ((c • (s : F) + algebraMap (𝓞 F) F μ * a : F) : E) = 1 := by
      rw [h_one, OneMemClass.coe_one]
    have hγ_sq_E : (γ : E) * γ = -1 := by simpa using congrArg (algebraMap (𝓞 E) E) hγ_sq
    linear_combination (norm := skip) h_one_E - ((μ • a : F) : E) * hγ_sq_E
    simp [smul_def, mul_sub, sub_eq_zero]
    ring!

/-- For an embedding `σ` of `E ⊇ QuadField d`, some CM type picks `σ` at its base place and, at
every other place, an embedding whose restriction to `QuadField d` differs from that of `σ`. -/
lemma exists_cmBase_restrict_ne {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E] (σ : E →+* ℂ) :
    ∃ Ψ : CMBase E,
      Ψ.Φ Ψ.v₀ = σ ∧
      ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
        (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
          (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E) := by
  classical
  let i : QuadField d →+* E := algebraMap (QuadField d) E
  -- Conjugate `v.embedding` exactly when its restriction to `QuadField d` is on the wrong side.
  use { v₀ := mk σ, mk_Φ := ?_
        Φ v := if (v.embedding.comp i = σ.comp i ↔ v ≠ mk σ) then star v.embedding
          else v.embedding }
  · -- `Φ v₀ = σ`, and at `v ≠ v₀` the chosen embedding restricts differently from `σ`;
    -- `dsimp +instances` unfolds `Φ` and `v₀` of the CM type just built, which is an instance
    dsimp +instances
    grind [mk_embedding, mk_eq_iff, ComplexEmbedding.conjugate_comp]
  · -- Conjugating an embedding does not change its place (`dsimp +instances` as above).
    dsimp +instances
    grind [mk_embedding, mk_eq_iff]

/-- On integers, the map `𝓞 (QuadField d) → 𝓞 E` induced by the inclusion is the algebra map. -/
private lemma mapRingHom_algebraMap_eq {d : ℕ} {E : Type} [Field E] [NumberField E]
    [HasQuadSubfield d E] :
    RingOfIntegers.mapRingHom (algebraMap (QuadField d) E) = algebraMap (𝓞 (QuadField d)) (𝓞 E) :=
  rfl

/-- PEL data with `β = (1 + √-d) / 2` are good at a place `w` that is safe for their level
(`New.Variety.IsSafe`) and contains neither `D.paddedNorm` nor the order of `D.dualTorsion`. -/
lemma pel_good_of_safe {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E] (D : PEL E)
    (hβ : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)) {w : FinPlace E}
      (hw : IsSafe D.level w)
    (hr_notMem : ↑D.paddedNorm ∉ w.asIdeal) (hT_notMem : ↑(Nat.card D.dualTorsion) ∉ w.asIdeal) :
    D.IsGoodAt w.asIdeal := by
  -- Let `u` be the split place of `QuadField d` below `w`, of prime norm `p = u.q`, containing
  -- `betaK d - b`; a second place `v` of `E` lies over `u`.
  obtain ⟨h_split, hw𝔑, h_conj𝔑⟩ := hw
  let u : FinPlace (QuadField d) := w.below (QuadField d)
  obtain ⟨v, hv_below, hv_ne, -⟩ := h_split.exists_place_above_ne w w
  obtain ⟨hp, h_over⟩ :
      u.q.Prime ∧ ∀ u' : FinPlace (QuadField d), u' = u ∨ u' = star u ↔ ↑u.q ∈ u'.asIdeal :=
    h_split.isSplit_and_prime_q.2
  obtain ⟨b, hb, h_coprime⟩ :
      ∃ b : ℤ, betaK d - b ∈ u.asIdeal ∧ IsCoprime (betaK d - b) (star (betaK d - b)) := h_split
  have h_star : star D.β = 1 - algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) := by
    simpa [hβ] using D.star_beta
  have hp_mem : ↑u.q ∈ u.asIdeal := (h_over u).mp (.inl rfl)
  have hp_mem_w : (u.q : 𝓞 E) ∈ w.asIdeal := by simpa [u] using hp_mem
  refine ⟨⟨hr_notMem, hT_notMem⟩, u.q, b, hp, hp_mem_w, ?hβ_sub_mem, ?h_coprime_star, ?_, v,
    mt v.ext hv_ne, ?h_mem_v⟩
  case hβ_sub_mem => simpa [hβ, u, mapRingHom_algebraMap_eq] using hb
  case h_coprime_star => simpa [h_star, ← hβ] using h_coprime.map (algebraMap _ (𝓞 E))
  case h_mem_v => simpa [u, ← hv_below, hβ, mapRingHom_algebraMap_eq] using And.intro hp_mem hb
  -- No prime `P` contains both the level and `w * (p, star β - b)`.
  refine (coprime_of_no_prime_ge fun P h𝔑P h_prod hP ↦ ?_).sup_eq
  simp only [Submodule.span_singleton_le_iff_mem, span_insert, hP.mul_le, sup_le_iff] at h𝔑P h_prod
  obtain h_le | ⟨hpP, hbP⟩ := h_prod
  · exact hw𝔑 (by rwa [← w.isMaximal.eq_of_le hP.ne_top' h_le] at h𝔑P)
  -- `P` lies over `u` or `star u`, and not over `u`: `betaK d - b` is prime to its conjugate.
  let P' : FinPlace E := ⟨P, hP, fun h_bot ↦ D.level_ne_zero (h_bot.le h𝔑P)⟩
  obtain h_eq | h_eq : P'.below (QuadField d) = u ∨ P'.below (QuadField d) = star u :=
    (h_over _).mpr (by simpa)
  · have h_star_mem : star (betaK d - b) ∈ u.asIdeal := by
      simpa [u, ← h_eq, h_star, mapRingHom_algebraMap_eq] using hbP
    exact IsPrime.notMem_of_isCoprime_of_mem h_coprime hb h_star_mem
  · exact h_conj𝔑 P' h_eq h𝔑P

/-- If `ξ` lies in the inverse different, the `r`-torsion vectors are isotropic for the pairing
`ψf (r ^ 2 ξ yᴴ x)`. -/
lemma ψf_xiForm_eq_one_of_torsionClass_eq_zero {E : Type} [Field E] [NumberField E] [IsCMField E]
    {m : Type} [Fintype m] {ξ : E} (hξ : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) {r : ℕ}
    {x y : m → 𝔸f E} (hx : torsionClass (r • x) = 0) (hy : torsionClass (r • y) = 0) :
    ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by
  have h_int : star (r • y) ⬝ᵥ r • x ∈ Ô E := sum_mem fun i _ ↦ by
    apply_rules [mul_mem, star_mem_Ô, torsionClass_eq_zero.mp]
  simpa [star_trivial, -nsmul_eq_mul, ← nsmul_eq_mul, sq, mul_assoc, mul_comm, xiForm] using
    hξ _ h_int

/-- A group of torsion vectors killed by `(s c - 1) (s + 1) ^ 2` has order prime to `s`. -/
lemma coprime_card_of_le_torsionBySet {E : Type} [Field E] [NumberField E] {m : Type} [Fintype m]
    {s : ℕ} {c : 𝓞 E} {T : AddSubgroup (AdelicTorsion E m)}
    (hT :
      T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E m)
          (span {(s * c - 1) * (s.succ : 𝓞 E) ^ 2})).toAddSubgroup) :
    s.Coprime (Nat.card T) := by
  -- The order of `T` divides a power of the norm of `κ`, and that norm is prime to `s`.
  set κ : 𝓞 E := (s * c - 1) * (s.succ : 𝓞 E) ^ 2 with hκ
  refine coprime_of_dvd fun p hp hps hpT ↦ ?_
  have h_norm : p ∣ Ideal.absNorm (span {κ}) := by
    by_cases h_bot : span {κ} = ⊥
    · simp [h_bot]
    · have h_dvd : Nat.card T ∣ Ideal.absNorm (span {κ}) ^ Fintype.card m :=
        (card_torsionBySet_adelicTorsion h_bot).subst (T.card_dvd_of_le hT)
      exact hp.dvd_of_dvd_pow (hpT.trans h_dvd)
  -- Take a prime `P ∣ κ` over `p`. As `p ∣ s`, `s ∈ P`, so `κ ≡ -1` modulo `P`; yet `κ ∈ P`.
  obtain ⟨P, hP_max, hP_under, hPκ⟩ : ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ under ℤ P = span {(p : ℤ)} ∧
    P ∣ span {κ} := exists_isMaximal_dvd_of_dvd_absNorm' hp _ h_norm
  have hs_zero : (s : 𝓞 E ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    simpa [← Int.ofNat_dvd, ← mem_span_singleton (α := ℤ), ← hP_under] using hps
  have hκ_neg_one : Ideal.Quotient.mk P κ = -1 := by simp [hκ, hs_zero]
  have hκ_zero : Ideal.Quotient.mk P κ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.dvd_span_singleton.mp hPκ)
  exact neg_ne_zero.mpr one_ne_zero (hκ_neg_one.symm.trans hκ_zero)

/-- Let `ξ` be purely imaginary (`star ξ = -ξ`) and lie in the inverse different, and let `r : ℕ`.
The pairing `ψf (r ^ 2 ξ yᴴ x)` on `Fin n → 𝔸f E` is alternating and the `r`-torsion vectors are
isotropic for it, so they lie in a subgroup `Λ` that is its own annihilator. -/
private lemma exists_lagrangian_xiForm {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n r : ℕ} {ξ : E} (hξ_star : star ξ = -ξ)
    (hξ_int : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) :
    ∃ Λ : AddSubgroup (Fin n → 𝔸f E),
      {x : Fin n → 𝔸f E | torsionClass (r • x) = 0} ⊆ (Λ : Set (Fin n → 𝔸f E)) ∧
      ∀ x : Fin n → 𝔸f E, x ∈ Λ ↔ ∀ y ∈ Λ, ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by
  have h_alt (x : Fin n → 𝔸f E) : ψf E (xiForm (r ^ 2 * ξ) x x) = 1 := by
    -- `star` changes the sign of the value on `(x, x)`, and `ψf_inv_two_mul_add_star` averages over
    -- `star`.
    simp [← ψf_inv_two_mul_add_star, hξ_star, ← Matrix.star_dotProduct, xiForm]
  refine exists_lagrangian (fun x y : Fin n → 𝔸f E ↦ ψf E (xiForm (r ^ 2 * ξ) x y)) ?_ h_alt
    {x | torsionClass (r • x) = 0} ?_
  · -- the pairing is bimultiplicative
    simp [xiForm, mul_sub, AddChar.map_sub_eq_div]
  · intro x hx y hy _
    exact .inl (ψf_xiForm_eq_one_of_torsionClass_eq_zero hξ_int hx hy)

/-- The vectors `x` that pair trivially with every integral vector under `ψf (ξ zᴴ x)`: the dual of
the integral vectors for this pairing. -/
private noncomputable def dualOfIntegral {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (ξ : E) : AddSubgroup (Fin n → 𝔸f E) :=
  ofSub {x : Fin n → 𝔸f E | ∀ z : Fin n → 𝔸f E, torsionClass z = 0 → ψf E (xiForm ξ x z) = 1}
    ⟨0, by simp [xiForm]⟩
    (by simp +contextual [← sub_eq_add_neg, xiForm, mul_sub, AddChar.map_sub_eq_div])

/-- Let `m` lie in the different of `E` with `m ξ = s c - 1`. Then `(s c - 1) r ^ 2` kills the image
in `AdelicTorsion E (Fin n)` of the dual of the integral vectors for `ψf (r ^ 2 ξ zᴴ x)`. -/
private lemma map_dualOfIntegral_le_torsionBySet {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n s r : ℕ} {ξ : E} {c m : 𝓞 E} (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hmξ : algebraMap (𝓞 E) E (s * c - 1) = m • ξ) :
    (dualOfIntegral n ((r : E) ^ 2 * ξ)).map torsionClass.toAddMonoidHom ≤
      (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
        (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  refine (Submodule.torsionBySet_span_singleton_eq _).ge (torsionClass_eq_zero.mpr fun l ↦ ?_)
  simp_rw [mul_smul, ← algebraMap_smul E (_ - _), hmξ, smul_assoc]
  refine forall_ψf_mul_eq_one_iff.mp (fun u hu ↦ ?_) m hm
  -- Pair `x` with the integral vector that has `star u` at the index `l`.
  have h_int : torsionClass (Pi.single l (star u)) = 0 := by
    grind [star_mem_Ô, Subring.zero_mem, torsionClass_eq_zero]
  simpa [smul_def, mul_left_comm, mul_assoc, xiForm] using hx _ h_int

/-- A purely imaginary `ξ` (`star ξ = -ξ`) has real part `0` under every embedding `Φ v` of the
CM type. -/
private lemma re_Φ_eq_zero_of_star_eq_neg {E : Type} [Field E] [CMBase E] {ξ : E}
    (hξ_star : star ξ = -ξ) (v : InfinitePlace E) : (Φ v ξ).re = 0 := by
  have h_conj : (Φ v (star ξ)).re = (Φ v (-ξ)).re := by rw [hξ_star]
  exact self_eq_neg.mp (by simpa using h_conj)

/-- If `Φ v` and `Φ v₀` restrict to different embeddings of `QuadField d`, the two restrictions
are complex conjugate. -/
private lemma conjugate_comp_eq_of_comp_ne {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] {v : InfinitePlace E}
    (h_ne : (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E)) :
    ComplexEmbedding.conjugate ((Φ v).comp (algebraMap (QuadField d) E)) =
      (Φ v₀).comp (algebraMap (QuadField d) E) := by
  -- both restrictions give the one infinite place of `QuadField d`
  have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap (QuadField d) E)) =
      InfinitePlace.mk ((Φ v₀).comp (algebraMap (QuadField d) E)) := by
    subsingleton
  exact (mk_eq_iff.mp h_mk).resolve_left h_ne

/-- A finite place `w` whose norm divides `s` does not contain a natural number `N` prime to `s`:
otherwise `N` and the norm of `w`, which lies in `w`, would be coprime elements of `w`. -/
private lemma natCast_notMem_of_coprime {E : Type} [Field E] [NumberField E] {s N : ℕ}
    (w : FinPlace E) (h_dvd : w.q ∣ s) (h_coprime : s.Coprime N) :
    (N : 𝓞 E) ∉ w.asIdeal :=
  w.isPrime.notMem_of_isCoprime_of_mem (h_coprime.of_dvd_left h_dvd).cast w.asIdeal.absNorm_mem
/-- PEL data `D` as `exists_pel` supplies them at the level `𝔑`: rank `n`, level `𝔑`,
`β = (1 + √-d) / 2`, and good reduction (`New.PEL.IsGoodAt`) at every place `w` that is safe for
`𝔑` (`New.Variety.IsSafe 𝔑 w`). -/
structure IsSafeGoodPEL (d n : ℕ) {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] (𝔑 : 𝓞 E) (D : PEL E) : Prop where
  /-- The data have rank `n`. -/
  rank_eq : D.rank = n
  /-- The data have level `𝔑`. -/
  level_eq : D.level = 𝔑
  /-- The element `β` of the data is the image of `(1 + √-d) / 2`. -/
  beta_eq : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  /-- The data are good at every place that is safe for the level. -/
  isGoodAt_of_isSafe : ∀ w : FinPlace E, IsSafe 𝔑 w → D.IsGoodAt w.asIdeal

/-- Let the CM type of `E` pick, at every infinite place `v ≠ v₀`, an embedding whose restriction to
`QuadField d` differs from that of `Φ v₀`. Then for a finite set `B` of places some `N ≠ 0` lies in
no place of `B`, and every nonzero level `𝔑` divisible by `N` carries PEL data of rank `n` that are
good at every place safe for `𝔑` (`IsSafeGoodPEL`). -/
private lemma exists_forall_dvd_exists_isSafeGoodPEL (n : ℕ) {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [NeZero n] [HasPrimitiveRoot5040 E]
    (h_restrict : ∀ v : InfinitePlace E, v ≠ v₀ →
      (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E))
    (B : Finset (FinPlace E)) :
    ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
      ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  -- Take `s` a large factorial, `r = s + 1`, the form `r ^ 2 ξ` with `ξ` from
  -- `exists_star_eq_neg_and_im_pos`, its dual group `T`, a Lagrangian through the `r`-torsion, and
  -- `N = r ^ (j + 1) * #T`. The point is that `#T`, like `r`, is prime to `s`, hence odd and prime
  -- to the norms of the places in `B`.
  let incl : QuadField d →+* E := algebraMap (QuadField d) E
  let β : 𝓞 E := algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  have hβ : (β : E) = incl ((1 + sqrtNegD d) / 2) := rfl
  have h_star : star β = 1 - β := by
    simp [hβ, ← map_star_CM, RingOfIntegers.ext_iff, map_ofNat]
    ring
  obtain ⟨r₀, h_pad⟩ : ∃ r₀ : ℕ, ∀ r ≥ r₀, HasPadding E r 1 ∧ HasPadding E r β :=
    ((eventually_hasPadding 1).and (eventually_hasPadding β)).exists_forall_of_atTop
  let s : ℕ := (r₀ + B.sup FinPlace.q + 2)!
  have hs_large : r₀ + B.sup FinPlace.q + 2 ≤ s := self_le_factorial _
  let r : ℕ := s.succ
  obtain ⟨ξ, c, hξ_star, hξ_im, hξ_int, m, hm, hmξ⟩ :=
    exists_star_eq_neg_and_im_pos (E := E) (s := s) (by omega)
  -- The `r`-torsion is isotropic for the pairing `ψf (r ^ 2 ξ yᴴ x)`, and lies in a Lagrangian `Λ`.
  obtain ⟨Λ, hΛ_tors, hΛ⟩ := exists_lagrangian_xiForm (n := n) (r := r) hξ_star hξ_int
  have h_tors {x : Fin n → 𝔸f E} (hx : torsionClass x = 0) : torsionClass (r • x) = 0 := by
    rw [map_nsmul, hx, smul_zero]
  -- A subgroup that contains the integral vectors is the preimage of its image.
  have mem_map (A : AddSubgroup (Fin n → 𝔸f E)) (hA : ∀ x, torsionClass x = 0 → x ∈ A)
      (x : Fin n → 𝔸f E) :
      torsionClass x ∈ A.map torsionClass.toAddMonoidHom ↔ x ∈ A :=
    SetLike.ext_iff.1 (A.comap_map_eq_self (f := torsionClass.toAddMonoidHom) hA) x
  -- `T` is the image of the dual `T₀` of the integral vectors.
  let T₀ : AddSubgroup (Fin n → 𝔸f E) := dualOfIntegral n (r ^ 2 * ξ)
  let T : AddSubgroup (AdelicTorsion E (Fin n)) := T₀.map torsionClass.toAddMonoidHom
  -- The integer `(s c - 1) r ^ 2` kills `T`, as `m ξ = s c - 1` with `m` in the different.
  have hT_le : T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
      (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup :=
    map_dualOfIntegral_le_torsionBySet hm hmξ
  have h_card : s.Coprime (Nat.card T) := coprime_card_of_le_torsionBySet hT_le
  have h_odd : Odd (Nat.card T) :=
    (h_card.of_dvd_left (dvd_factorial two_pos le_add_self)).odd_of_left
  have h_finite : Finite T := (card_pos_iff.mp h_odd.pos).right
  -- `j` is the degree bound that the field `isCutDegree` of `PEL` asks for.
  obtain ⟨j, hj⟩ : ∃ j, IsCutDegree T j r (thetaRanks T r) := (eventually_isCutDegree ..).exists
  refine ⟨⟨r ^ j.succ * Nat.card T, by bound [h_odd.pos]⟩, fun w hw ↦ ?_, fun 𝔑 h𝔑 hN ↦ ?_⟩
  · -- The norm of `w` lies in `w` and divides `s`, which is prime to `N`.
    have h_dvd : w.q ∣ s := dvd_factorial w.one_lt_q.le (by grind [Finset.le_sup])
    exact natCast_notMem_of_coprime w h_dvd (.mul_right (by simp [r]) h_card)
  -- If `r ^ l • t ∈ T` with `l ≤ j`, then `r ^ l * #T` kills `t`, and it divides the level.
  have h_level (l : ℕ) (hl : l ≤ j) (t : AdelicTorsion E (Fin n)) (ht : r ^ l • t ∈ T) :
      t ∈ Submodule.torsionBy (𝓞 E) _ 𝔑 := by
    apply Submodule.torsionBy_le_torsionBy_of_dvd _ _
      ((mul_dvd_mul_right (pow_dvd_pow r hl.step) (Nat.card T)).natCast.trans hN)
    simpa [-cast_mul, cast_smul_eq_nsmul, mul_nsmul] using nsmul_relIndex_mem ⊥ ht
  -- Two distinct embeddings of the quadratic field `QuadField d` are conjugate.
  have h_conj (v : InfinitePlace E) (hv : v ≠ v₀) :
      ComplexEmbedding.conjugate ((Φ v).comp incl) = (Φ v₀).comp incl :=
    conjugate_comp_eq_of_comp_ne (h_restrict v hv)
  obtain ⟨h_pad_one, h_pad_beta⟩ := h_pad r (by omega)
  let D : PEL E :=
    { β, level := 𝔑, paddedNorm := r, dualTorsion := T, ξ := r ^ 2 * ξ, rank := n
      exponentBound := j
      lagrangian := Λ.map torsionClass.toAddMonoidHom
      star_beta := h_star, level_ne_zero := h𝔑, odd_card := h_odd, nonempty := ⟨0⟩
      three_le_paddedNorm := by omega
      isCutDegree := hj
      mem_torsionBy_level := h_level
      mem_dualTorsion := mem_map T₀ fun x hx z hz ↦
                  ψf_xiForm_eq_one_of_torsionClass_eq_zero hξ_int (h_tors hx) (h_tors hz)
      mem_lagrangian := by simpa only [mem_map Λ fun x hx ↦ hΛ_tors (h_tors hx)] using hΛ
      torsion_mem_lagrangian := Quot.ind fun x hx ↦ ⟨x, hΛ_tors hx, rfl⟩
      hasPadding_one := h_pad_one
      hasPadding_beta := h_pad_beta
      xi_im_pos v := by simpa [sq, re_Φ_eq_zero_of_star_eq_neg hξ_star] using hξ_im v
      xi_re_eq_zero v := by simp [sq, re_Φ_eq_zero_of_star_eq_neg hξ_star]
      emb_beta_eq_of_ne v hv := by
        simpa [hβ, h_star, map_ofNat] using
          congrArg star (DFunLike.congr_fun (h_conj v hv) (sqrtNegD d))
      emb_star_beta_ne := by simp [hβ, ← map_star_CM, neg_eq_self, Subtype.ext_iff, NeZero.ne] }
  refine ⟨D, rfl, rfl, rfl, fun w hw ↦ ?_⟩
  -- `r` and `#T` divide `N`, which divides the level, and the level is not in `w`.
  obtain ⟨-, h𝔑_notMem, -⟩ := id hw
  have h_units : ↑D.paddedNorm ∉ w.asIdeal ∧ ↑(Nat.card D.dualTorsion) ∉ w.asIdeal := by
    simpa [D, ← eq_zero_iff_mem] using h𝔑_notMem ∘ w.asIdeal.mem_of_dvd hN
  exact pel_good_of_safe D rfl hw h_units.left h_units.right

/-- Existence of PEL data. Let `d % 4 = 3`, let the CM field `E ⊇ QuadField d = ℚ(√-d)` satisfy
`HasPrimitiveRoot5040 E`, let `n ≠ 0`, `σ` an embedding `E →+* ℂ`, `B` a finite set of places. Some
CM type `Ψ` has `Ψ.Φ Ψ.v₀ = σ` and `Ψ.Φ v ≠ Ψ.Φ Ψ.v₀` on `QuadField d` for `v ≠ Ψ.v₀`, and some
`N ≠ 0` in no place of `B` is such that every nonzero level `𝔑` divisible by `N` carries PEL data as
in `IsSafeGoodPEL`: rank `n`, `β = (1 + √-d) / 2`, good at every place safe for `𝔑`. -/
lemma exists_pel (n : ℕ) {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [NeZero n] [HasPrimitiveRoot5040 E] (σ : E →+* ℂ)
    (B : Finset (FinPlace E)) :
    ∃ Ψ : CMBase E,
      (Ψ.Φ Ψ.v₀ = σ ∧
       ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
         (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
           (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E)) ∧
      ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
        ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  obtain ⟨Ψ, hΨ_base, hΨ_restrict⟩ := exists_cmBase_restrict_ne (d := d) σ
  exact ⟨Ψ, ⟨hΨ_base, hΨ_restrict⟩, exists_forall_dvd_exists_isSafeGoodPEL n hΨ_restrict B⟩

end New.Variety

end GrhPort1

-- Lib.Shimura.CongruenceRelation.KernelReduction
section GrhPort2

/-!
# Reduction of isogeny kernels: Cartier density, the tangent line and torsion sections

The file studies how kernels of isogenies of abelian schemes in a family `X : New.ThetaFamily D Z τ`
reduce from a valuation subring of `ℂ` to a field. The file records what goodness of the PEL data
gives at the kernel of a map to a field. It also finds the line of tangent vectors on which `𝓞 E`
acts through `x.baseHom`. From this line it gets a function that detects tangent vectors, and from
that function a parameter `t` whose powers are local equations for the torsion sections.

## Main definitions and results

* `New.Variety.cartier`: a function on a finite flat subgroup scheme (or coset) of a commutative
  group scheme that vanishes at all `K`-points is zero, for `K` an algebraically closed field of
  characteristic zero containing the base ring.
* `New.Variety.ker_factors_of_points`: over a valuation ring with fraction field `ℂ`, a closed
  condition that holds for the torsion complex points of the kernel of a finite flat homomorphism
  holds for all points of the kernel.
* `New.Variety.placeTorsion`: the points of `x.groupScheme` with values in a `k`-algebra `C` that
  are killed by the kernel of `x.baseHom`.
* `New.Variety.ker_factors_of_torsionPoint`: the torsion sections are dense in the kernel of an
  isogeny.
* `New.Variety.exists_isLieLine`: the line of tangent vectors on which `𝓞 E` acts through
  `x.baseHom`.
* `New.Variety.exists_isLocalEquation_pow_sectionCount`: at a local point `z` of the special fibre
  killed by a power of `β - b`, the power `t ^ N` of a parameter `t` is a local equation for a
  family of torsion sections, `N` of which pass through the closed point of `z`.
* `New.Variety.exists_param_pow_card_eq_zero`: the resulting parameter at a point killed by
  `ker x.baseHom`, and a nonzero torsion section that reduces to zero.

Notions from other files:
* `New.ThetaObject`: An object of the family X over a scheme T: a morphism x from T to the base of
  X; `x.groupScheme` is the pull-back of the abelian scheme along it.
* `New.ThetaObject.baseHom`: For an object x over Spec R, the ring homomorphism O_E → R induced by x
  and the structure morphism of the base of the family to Spec O_E.
* `New.AddObj`: A commutative group object.
* `New.specOver`: The spectrum of an R-algebra B, as a scheme over Spec R.
* `New.ValuativeArc`: A valuation ring O with fraction field ℂ, with its generic point Spec ℂ → Spec
  O.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness`,
`Lib.Shimura.CongruenceRelation.HeckeNeighbours`, `Lib.Shimura.Deformation.TangentBound` and
`Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

/-!
## Cartier's theorem on density of characteristic zero points

Over a subring `V` of an algebraically closed field `K` of characteristic `0`, the `K`-points of a
finite flat subgroup scheme of a fixed commutative group scheme are schematically dense in it.
-/

namespace New.Variety

open CategoryTheory AlgebraicGeometry TrivSqZeroExt DualNumber Algebra TensorProduct specOver Over
  Module

variable {V : Type} [CommRing V] {A B : Over (Spec ⟨V⟩)} [AddObj A] [AddObj B]

/-- In characteristic `0`, a derivation of a finite `K`-algebra (given as a section `ρ` of
`R[ε] → R`) takes values in the kernel of every `K`-point `c`. -/
lemma point_snd_eq_zero_of_section {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [Module.Finite K R] (c : R →ₐ[K] K) (ρ : R →ₐ[K] R[ε]) (hρ : ∀ r : R, (ρ r).fst = r) (f : R) :
    c (ρ f).snd = 0 := by
  -- `g` has the same derivative as `f` and vanishes at `c`. By induction on `n`, whatever kills
  -- `g ^ n` sends the derivative of `g` into the kernel of `c`.
  let g : R := f - c f • 1
  have h_ann_snd (n : ℕ) (s : R) (hs : s * g ^ n = 0) : c (s * (ρ g).snd) = 0 := by
    induction n generalizing s with
    | zero => simp_all
    | succ n ih =>
      -- Differentiate `s * g ^ (n + 1) = 0` and multiply by `s` to remove the term `(ρ s).snd`.
      have h_der : s * ((n + 1) • (g ^ n * (ρ g).snd)) + (ρ s).snd * g ^ (n + 1) = 0 := by
        simpa [hρ] using congrArg (fun r ↦ (ρ r).snd) hs
      have h_ann : (n + 1) • s * s * (ρ g).snd * g ^ n = 0 := by
        linear_combination s * h_der - (ρ s).snd * hs
      -- By induction `(n + 1) * c (s * (ρ g).snd) ^ 2 = 0`, and the characteristic is `0`.
      have h_sq : ((n + 1 : ℕ) : K) * c (s * (ρ g).snd) ^ 2 = 0 := by
        rw [← ih _ h_ann, nsmul_eq_mul]
        simp only [map_mul, map_natCast]
        ring
      simpa [Nat.cast_add_one_ne_zero] using h_sq
  -- `R` is Artinian, so `g ^ n` is killed by an element `1 - g * y`, which is `1` at `c`.
  obtain ⟨n, y, hy⟩ : ∃ (n : ℕ) (y : R), g ^ (n + 1) * y = g ^ n * 1 :=
    (IsArtinianRing.of_finite K R).exists_pow_succ_smul_dvd g (1 : R)
  have h_at_c : c ((1 - g * y) * (ρ g).snd) = 0 := h_ann_snd n _ (by linear_combination -hy)
  -- `g` and `f` differ by a constant, and `g` vanishes at `c`.
  simpa [g] using h_at_c

/-- **Cartier's theorem.** Let `V` embed in an algebraically closed field `K` of characteristic
`0`, let `S` be a finite flat `V`-algebra and `ι : Spec S ⟶ A` a monomorphism to a commutative
group scheme whose points are stable under `(x, y, z) ↦ x - y + z` (a subgroup or a coset).
Then every nonzero `s : S` is nonzero at some `V`-algebra map `S → K`. -/
lemma cartier (K : Type) [Field.{0} K] [IsAlgClosed K] [CharZero K] [Algebra V K] [FaithfulSMul V K]
    {S : Type} [CommRing S] [Algebra V S] [Module.Finite V S] [Flat V S] {ι : specOver V S ⟶ A}
    (hι_mono : Mono ι)
    (h_coset : ∀ {T : Over (Spec (CommRingCat.of V))} (x y z : T ⟶ specOver V S),
      ∃ w : T ⟶ specOver V S, w ≫ ι = x ≫ ι - y ≫ ι + z ≫ ι)
    {s : S} (hs : s ≠ 0) :
    ∃ o : S →ₐ[V] K, o s ≠ 0 := by
  -- Work on `R = K ⊗[V] S`, where `1 ⊗ s ≠ 0` by flatness. Choose a `K`-point `c` that kills the
  -- annihilator of `1 ⊗ s`. Translation extends a tangent vector at `c` to a derivation of `R`,
  -- which must vanish at `c`; by Nakayama `ker c` is then killed by some `b` with `c b ≠ 0`, so
  -- `1 ⊗ s ∉ ker c`.
  have h_ann : Ideal.torsionOf (K ⊗[V] S) (K ⊗[V] S) (includeRight s) ≠ ⊤ := by
    simpa using (includeRight_injective (FaithfulSMul.algebraMap_injective V K)).ne hs
  obtain ⟨c, hc⟩ : ∃ c : K ⊗[V] S →ₐ[K] K,
      Ideal.torsionOf (K ⊗[V] S) (K ⊗[V] S) (includeRight s) ≤ RingHom.ker c :=
    nullstellensatz_exists_le_ker h_ann
  have no_tangent (v : K ⊗[V] S →ₐ[K] K[ε]) (hv : ∀ r : K ⊗[V] S, (v r).fst = c r)
      (f : K ⊗[V] S) : (v f).snd = 0 := by
    -- `K`-algebra maps `R → R[ε]` are the `R[ε]`-points of `Spec S`.
    let pt : (K ⊗[V] S →ₐ[K] (K ⊗[V] S)[ε]) ≃ (specOver V (K ⊗[V] S)[ε] ⟶ specOver V S) :=
      (AlgHom.liftEquiv ..).symm.trans (.ofBijective _ map_bijective)
    -- `μ` is evaluation at `c` and `ν` the structure map, both extended by `ε ↦ ε`.
    let μ : (K ⊗[V] S)[ε] →ₐ[K] K[ε] := DualNumber.lift ⟨((ofId K K[ε]).comp c, ε), by
      simp [Commute.all]⟩
    let ν : K[ε] →ₐ[K] (K ⊗[V] S)[ε] := DualNumber.lift ⟨(ofId .., ε), by simp [Commute.all]⟩
    -- `ρ` is the universal point minus `c` plus `v`.
    obtain ⟨ρ, hρ⟩ : ∃ ρ : K ⊗[V] S →ₐ[K] (K ⊗[V] S)[ε],
        pt ρ ≫ ι = pt (inlAlgHom ..) ≫ ι - pt ((ofId ..).comp c) ≫ ι + pt (ν.comp v) ≫ ι :=
      pt.surjective.exists.mp (h_coset ..)
    -- Modulo `ε`, `c` and `v` cancel; at `c` (that is, along `μ`) the first two terms cancel.
    have h_mod_ε := specOver.map (fstHom V (K ⊗[V] S) (K ⊗[V] S)) ≫= hρ.trans (sub_add ..)
    have h_along_μ := specOver.map (μ.restrictScalars V) ≫= hρ
    -- `TensorProduct.algebraMap_apply` stays out: with it the call no longer reduces `h_along_μ`.
    simp +zetaDelta [sub_eq_zero_of_eq, cancel_mono, map_bijective.injective.eq_iff,
      AlgHom.ext_iff, hv, -TensorProduct.algebraMap_apply, map_comp_assoc, algebraMap_eq_inl',
      lift_apply_apply, AddGrpObj.comp_sub, comp_add] at h_mod_ε h_along_μ
    have h_fst : ∀ x : S, (ρ (1 ⊗ₜ[V] x)).fst = 1 ⊗ₜ[V] x := h_mod_ε
    have h_at_c : ∀ x : S, inl (c (ρ (1 ⊗ₜ[V] x)).fst) + inl (c (ρ (1 ⊗ₜ[V] x)).snd) * ε =
        inl (c (1 ⊗ₜ[V] x)) + inl (v (1 ⊗ₜ[V] x)).snd * ε := h_along_μ
    -- `ι` is a monomorphism, so these are identities on the elements `1 ⊗ x`: `ρ` is a section of
    -- `R[ε] → R`, and its value at `c` is `v`.
    have h_section : (fstHom ..).comp ρ = 1 := ext_ring (AlgHom.ext h_fst)
    have hv_eq : v = μ.comp ρ := ext_ring (AlgHom.ext fun x ↦ by
      simp [μ, h_at_c, hv, TrivSqZeroExt.ext_iff, lift_apply_apply, algebraMap_eq_inl'])
    -- `(v f).snd = c (ρ f).snd`, as `v = μ ∘ ρ`
    simpa [hv_eq, μ, lift_apply_apply, algebraMap_eq_inl'] using
      point_snd_eq_zero_of_section c ρ (AlgHom.congr_fun h_section) f
  refine ⟨(AlgHom.liftEquiv ..).symm c, fun hcs ↦ ?_⟩
  obtain ⟨b, hb, hcb⟩ : ∃ b ∈ (⊥ : Ideal (K ⊗[V] S)).colon (RingHom.ker c), c b ≠ 0 :=
    exists_mem_colon_of_tangent (x := c) rfl bot_le fun v hv _ ↦ no_tangent v hv
  -- If `1 ⊗ s ∈ ker c`, then `b` kills it, so `b` lies in its annihilator and `c b = 0`.
  exact hcb (hc ((Ideal.mem_torsionOf_iff _ _).mpr
    ((Submodule.mem_bot _).mp (Submodule.mem_colon.mp hb (includeRight s) hcs))))

/-- Let `V` be a valuation ring with fraction field `ℂ` (a `ValuativeArc`) and `ψ : A ⟶ B` a finite
flat homomorphism of commutative group schemes over `V`, with `B` separated. Let `r : A.left ⟶ Y`
be a morphism of schemes and `j : Z ⟶ Y` a closed immersion. If `r` maps every torsion `ℂ`-point of
the kernel of `ψ` into `Z`, then it maps every point `z : T ⟶ A` of the kernel into `Z`. -/
lemma ker_factors_of_points [ValuativeArc V] [IsSeparated B.hom] (ψ : A ⟶ B) [IsAdditive ψ]
    [IsFinite ψ.left] [Flat ψ.left] {Y Z : Scheme} {j : Z ⟶ Y}
    [IsClosedImmersion (X := Z) (Y := Y) j]
    (r : A.left ⟶ Y) (hr : ∀ s : specOver V ℂ ⟶ A,
      IsOfFinAddOrder s → s ≫ ψ = 0 → ∃ l : (specOver V ℂ).left ⟶ Z, l ≫ j = s.left ≫ r)
    ⦃T : Over (Spec (CommRingCat.of V))⦄ (z : T ⟶ A) (hz : z ≫ ψ = 0) :
    ∃ l : T.left ⟶ Z, l ≫ j = z.left ≫ r := by
  -- The kernel of `ψ` is `Spec S` with `S` finite flat. The ideal `I` of the locus where `r` maps
  -- into `Z` vanishes at all `ℂ`-points, so is zero by Cartier's theorem.
  obtain ⟨S, ι, hS_finite, hS_flat, hι_closed, hι, h_ker⟩ :=
    exists_finite_kernel_ring (f := ψ) inferInstance
  obtain ⟨z', hz'⟩ := h_ker z hz
  -- `hI`: a ring map `γ` out of `S` kills `I` iff `ι ≫ r` maps the point `Spec γ` into `Z`.
  obtain ⟨I, -, hI⟩ := exists_ideal_le_ker_iff_factors j (ι.left ≫ r)
  have h_coset {T : Over (Spec (CommRingCat.of V))} (x y w : T ⟶ specOver V S) :
      ∃ u : T ⟶ specOver V S, u ≫ ι = x ≫ ι - y ≫ ι + w ≫ ι :=
    h_ker _ (by simp [hι, add_comp, AddGrpObj.sub_comp])
  have h_pts (o : S →ₐ[V] ℂ) : I ≤ RingHom.ker o := by
    -- The multiples of the point `o` are among the finitely many `ℂ`-points of the kernel.
    have h_fin : IsOfFinAddOrder (specOver.map o ≫ ι) := by
      refine finite_multiples.mp
        ((Set.finite_range fun o' : S →ₐ[V] ℂ ↦ specOver.map o' ≫ ι).subset ?_)
      rintro _ ⟨m, rfl⟩
      obtain ⟨u, hu⟩ := h_ker (m • (specOver.map o ≫ ι)) (by simp [hι, nsmul_comp])
      -- every `ℂ`-point of `Spec S` comes from a `V`-algebra map `S → ℂ`
      obtain ⟨o', rfl⟩ := map_bijective.surjective u
      exact ⟨o', hu⟩
    exact (hI o.toRingHom).mpr (hr _ h_fin (by simp [hι]))
  have hI_zero : I ≤ RingHom.ker (RingHom.id S) := fun s hs ↦ by
    by_contra hs_ne
    obtain ⟨o, ho⟩ := cartier ℂ (mono_of_mono_left ι) h_coset hs_ne
    exact ho (h_pts o hs)
  obtain ⟨l, hl⟩ := (hI _).mp hI_zero
  exact ⟨z'.left ≫ l, by simp [hl, ← hz']⟩

end New.Variety

/-!
## Goodness of the PEL data at the kernel of a map to a field

`New.Variety.ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker` states what `New.PEL.IsGoodAt`
gives when the ideal is the kernel of a map `ρ` from `𝓞 E` to a field, in the form used by the
deformation arguments. `D.β` is an element with `star D.β = 1 - D.β`, and `D.level` is the level of
the PEL data `D`.
-/

section GoodPrimeArithmetic

open Ideal CharP RingHom Pointwise

/-- Let `D` be PEL data over the CM field `E` with distinguished element `D.β` and level `D.level`,
and let `ρ : 𝓞 E → k` be a map to a field whose kernel `𝔭` is good for `D` in the sense of
`PEL.IsGoodAt`. Then (a) the characteristic `p` of `k` is a prime; (b) `𝔭 ≠ 0`, and there are
`c ≠ 0` in `𝔭` and `t ≡ 1` modulo `𝔭` with `t 𝔭 ⊆ (c)`; (c) for some integer `b`, `β - b` lies in
`𝔭`, the elements `β - b` and `star β - b` are coprime, and the ideal `(D.level)` together with
`𝔭 · (p, star β - b)` generates the unit ideal. -/
lemma New.Variety.ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker {E : Type} [Field E]
    [CMBase E] {D : PEL E} {k : Type*}
    [Field k] {ρ : NumberField.RingOfIntegers E →+* k} (h_good : D.IsGoodAt (ker ρ)) :
    -- (a)
    Fact (ringChar k).Prime ∧
    -- (b)
    (ker ρ ≠ ⊥ ∧
     ∃ c : NumberField.RingOfIntegers E,
       ρ c = 0 ∧ c ≠ 0 ∧ ∃ t : NumberField.RingOfIntegers E, t - 1 ∈ ker ρ ∧ t • ker ρ ≤ span {c}) ∧
    -- (c)
    ∃ b : ℤ,
      ρ (D.β - b) = 0 ∧
      IsCoprime (D.β - b) (star D.β - b) ∧
      span {D.level} ⊔ ker ρ * span {↑(ringChar k), star D.β - b} = ⊤ := by
  -- `D.IsGoodAt (ker ρ)` gives a prime `p` and an integer `b` with `p` and `β - b` in `ker ρ`.
  obtain ⟨-, p, b, hp, hp_mem, hβ_mem, h_coprime, h_level, -⟩ := h_good
  have char_eq : ringChar k = p := ringChar_of_prime_eq_zero hp (by simpa using hp_mem)
  subst char_eq
  have ker_ne_bot : ker ρ ≠ ⊥ := fun h_bot ↦ hp.ne_zero (by simpa [h_bot] using hp_mem)
  refine ⟨⟨hp⟩, ⟨ker_ne_bot, ?_⟩, b, hβ_mem, h_coprime, h_level⟩
  -- `c` is a uniformiser: it generates `ker ρ` modulo its square.
  obtain ⟨c, hc⟩ : ∃ c : NumberField.RingOfIntegers E, ker ρ • ker ρ ⊔ span {c} = ker ρ :=
    IsDedekindDomain.exists_sup_span_eq (ker ρ).smul_le_right (by simpa using ker_ne_bot)
  have hc_ne_zero : c ≠ 0 := by
    rintro rfl
    simp_all [ker_ne_top]
  refine ⟨c, hc.le (mem_sup_right (mem_span_singleton_self c)), hc_ne_zero, ?_⟩
  -- Nakayama: some `t ≡ 1` modulo `ker ρ` multiplies `ker ρ` into `(c)`.
  exact Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup .of_finite le_rfl (by order)

end GoodPrimeArithmetic

/-!
## Torsion sections, the tangent line and local equations

This section studies how kernels of isogenies of the abelian schemes of a family
`X : New.ThetaFamily D Z τ` reduce. In the statements about torsion sections, `y` is an object over
a valuation subring `V` of `ℂ` with a full structure `e : y.FullLevelStructure`, which gives
sections `e.torsionPoint s` of `y.groupScheme` over `V`. These are injective and `𝓞 E`-linear in
`s : AdelicTorsion E D.Index`, and over `ℂ` every torsion point is one of them. In the statements
about reduction, the object `x` over the field `k` is the pull-back of `y` along `φ : V →+* k`, and
`w` in the docstrings, except that of `torsionReduction_eq_iff`, stands for the ideal
`ker x.baseHom` of `𝓞 E`. The lemmas on tangent vectors allow a local base ring `R` with a map to
`k`.

The idea: the tangent vectors at a point of the kernel of an element `d` of `𝓞 E` that is coprime to
`star β - b` and zero in `k` lie on one line, so a single function detects them. For
`d = (β - b) ^ (M + 1)` this function gives a local equation for the torsion sections through the
point.
-/

namespace New.Variety

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField Over Category Submodule
  CommRingCat RingHom Finset TrivSqZeroExt DualNumber AddMonObj Module specOver
  Matrix

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {V : ValuationSubring ℂ} {k : Type} [Field k]
  {φ : V →+* k} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {x : ThetaObject X (Spec (CommRingCat.of k))}
  {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
  {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

variable (x C) in
/-- For an object `x` over a field `k` and a `k`-algebra `C`, the `𝓞 E`-module of `C`-points of
`x.groupScheme` killed by the kernel of `x.baseHom`. -/
noncomputable abbrev placeTorsion : Submodule (𝓞 E) (specOver k C ⟶ x.groupScheme) :=
  torsionBySet (𝓞 E) (specOver k C ⟶ x.groupScheme) (ker x.baseHom)

/-- The map from `placeTorsion x C` to `placeTorsion x C'` induced by a homomorphism `G : C → C'` of
`k`-algebras: a point `Spec C ⟶ x.groupScheme` is composed with `Spec G : Spec C' ⟶ Spec C`. -/
noncomputable def placeTorsionMap : placeTorsion x C →ₗ[𝓞 E] placeTorsion x C' where
  toFun := fun ⟨y, hy⟩ ↦ ⟨specOver.map G ≫ y, by simp_all [← ModuleObj.comp_smul]⟩
  map_add' := by simp [comp_add]
  map_smul' := by simp

@[simp]
lemma placeTorsionMap_comp {C'' : Type} [CommRing C''] [Algebra k C''] (ψ : C'' →ₐ[k] C)
    (y : placeTorsion x C'') :
    placeTorsionMap (G.comp ψ) y = placeTorsionMap G (placeTorsionMap ψ y) :=
  Subtype.ext (map_comp_assoc ..).symm

/-- The torsion sections `e.torsionPoint s` of the object `y` over the valuation subring `V` of `ℂ`
(with full structure `e`) are dense in the kernel of an isogeny `ψ`: if `r` maps each of them that
lies in the kernel into the closed subscheme `j : W ⟶ Y.left`, then it maps every point `z` of the
kernel into it. -/
lemma ker_factors_of_torsionPoint {A : Over (Spec (.of V))} [IsAbelianScheme A]
    (ψ : y.groupScheme ⟶ A) [IsIsogeny ψ] {Y : Over (Spec (.of V))} {W : Scheme} {j : W ⟶ Y.left}
    (r : y.groupScheme ⟶ Y) [IsClosedImmersion j]
    (hr : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 →
      ∃ l : Spec (.of V) ⟶ W, l ≫ j = (e.torsionPoint s ≫ r).left)
    ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ y.groupScheme) (hz : z ≫ ψ = 0) :
    ∃ l : T.left ⟶ W, l ≫ j = (z ≫ r).left := by
  -- It suffices to treat torsion points over `ℂ`; by counting, they come from the sections
  -- `e.torsionPoint t`.
  refine ker_factors_of_points ψ r.left (fun s hs_tors hs ↦ ?_) z hz
  -- `x_gen` is the object over `ℂ` obtained from `y` along the generic point of `Spec V`.
  obtain ⟨x_gen, hx_gen⟩ := y.exists_isPullbackAlong ValuativeArc.genericPt
  -- `p` identifies `ℂ`-points of `x_gen.groupScheme` with points of `y.groupScheme` over `ℂ`
  let p : (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ x_gen.groupScheme) ≃ₗ[𝓞 E]
      ((Over.map ValuativeArc.genericPt).obj (Over.mk (𝟙 _)) ⟶ y.groupScheme) :=
    hx_gen.isGroupBaseChange.pointEquiv (T := Over.mk (𝟙 _))
  have h_inj : Function.Injective (hx_gen.isGroupBaseChange.pullSection ∘ₗ e.torsionPoint) :=
    p.symm.injective.comp (bijective_restrict_genericPt.injective.comp e.injective)
  obtain ⟨m, hm, hms⟩ := hs_tors.exists_nsmul_eq_zero
  have h_tors : m • p.symm s = 0 :=
    calc m • p.symm s = p.symm (m • s) := (map_nsmul p.symm m s).symm
      _ = p.symm 0 := congrArg p.symm hms
      _ = 0 := map_zero p.symm
  obtain ⟨t, ht⟩ := x_gen.exists_apply_eq_of_torsion h_inj (p.symm s) ⟨m, hm.ne', h_tors⟩
  -- `p.symm` is injective, so `s` is the section `e.torsionPoint t` read over `ℂ`
  obtain rfl : toUnit _ ≫ e.torsionPoint t = s := p.symm.injective ht
  obtain ⟨l, hl⟩ := hr t (bijective_restrict_genericPt.injective hs)
  exact ⟨ValuativeArc.genericPt ≫ l, by simp [hl, ValuativeArc.genericPt_eq]⟩

/-- Let `x` be an object over `R` and `k` an `R`-algebra. A tangent vector at `0` is a point of
`x.groupScheme` over `k[ε]` that reduces to `0` over `k`. The map `L` is a line of tangent vectors
on which `𝓞 E` acts through `ρ`, and into which `star β - b` maps all tangent vectors. Here `β` is
`D.β` and `b` is an integer; in `exists_isLieLine`, `ρ` is `x.baseHom` followed by `R → k`, with
`ρ (D.β - b) = 0`. -/
structure IsLieLine {R : Type} [CommRing R] [Algebra R k] (x : ThetaObject X (Spec (.of R)))
    (ρ : 𝓞 E →+* k) (b : ℤ) (L : k →+ (specOver R k[ε] ⟶ x.groupScheme)) : Prop where
  /-- The generator `L 1` is not zero. -/
  apply_one_ne_zero : L 1 ≠ 0
  /-- Each `L m` is a tangent vector at `0`. -/
  fstHom_comp (m : k) : specOver.map (fstHom R k k) ≫ L m = 0
  /-- The ring `𝓞 E` acts on the line through `ρ`. -/
  smul_apply (a : 𝓞 E) (m : k) : a • L m = L (ρ a * m)
  /-- The substitution `ε ↦ m ε` takes `L 1` to `L m`. -/
  scale_comp (m : k) :
    specOver.map ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars R) ≫ L 1 = L m
  /-- The element `star β - b` maps every tangent vector at `0` into the line. -/
  exists_smul_eq (v : specOver R k[ε] ⟶ x.groupScheme)
    (hv : specOver.map (fstHom R k k) ≫ v = 0) : ∃ m : k, (star D.β - b) • v = L m

/-- Let `x` be a theta object of the family `X` over a local ring `R`, that is, a point of the base
of `X`. Its group scheme `x.groupScheme` is the pulled-back abelian scheme with its `𝓞 E`-action,
and `k` is an `R`-algebra that is a field. Let `ρ : 𝓞 E → k` be the composite of `x.baseHom` with
`R → k`, and let `b` be an integer with `ρ (D.β - b) = 0`, where `D.β` is the element `β` of the PEL
datum `D`. Then there is an additive map `L` from `k` to the tangent vectors at `0` of
`x.groupScheme` over `k` (points over `k[ε]` reducing to `0`) that is a line on which `𝓞 E` acts
through `ρ` and into which `star β - b` maps all tangent vectors. -/
lemma exists_isLieLine {R : Type} [CommRing R] [IsLocalRing R] [Algebra R k]
    (x : ThetaObject X (Spec (.of R))) {ρ : 𝓞 E →+* k} (hρ : ρ = (algebraMap R k).comp x.baseHom)
    {b : ℤ} (hb : ρ (D.β - b) = 0) :
    ∃ L : k →+ (specOver R k[ε] ⟶ x.groupScheme), IsLieLine x ρ b L := by
  -- By the signature condition of the family there are coordinates `z` at `0` in which `a` acts on
  -- tangent vectors by the matrix `m a`. The vector `Y` is a common eigenvector with a unit
  -- coordinate `Y l`, and `m (star β - b) - (β - b) = Y ⊗ ξ` has its image on the line spanned by
  -- `Y`, which is the line asked for.
  obtain ⟨V, z, m, ⟨h_chart, h_jac⟩, Y, ξ, l, hY_unit, hY_eigen, h_rank⟩ := X.signature b x
  let r : specOver R k ⟶ specOver R k[ε] := specOver.map (fstHom R k k)
  let p := x.isGroupBaseChange.pointEquiv (T := specOver R k[ε])
  have h_tiny {v : specOver R k[ε] ⟶ x.groupScheme} :
      IsInfinitesimal (ofHom (fstHom k k k).toRingHom) (p v) ↔ r ≫ v = 0 :=
    .trans (x.isGroupBaseChange.pointEquiv.map_eq_zero_iff : _ ↔ IsInfinitesimal _ v)
      (eq_zero_iff_factors_zero_section.trans (.symm eq_zero_iff_factors_zero_section))
  -- `h_lin`: on tangent vectors the coordinates are additive and turn `a • ·` into `m a`
  obtain ⟨h_zero, h_lin⟩ := h_jac (φ := ofHom (algebraMap R k[ε])) rfl
  have : IsSqZeroExt (ofHom (fstHom k k k).toRingHom) := isSqZeroExt_fstHom
  replace h_lin := h_lin (ψ := ofHom (fstHom k k k).toRingHom)
  -- `Z a` is the unique tangent vector with coordinates `a Y ε`
  have h_exu (a : k) : ∃! v, r ≫ v = 0 ∧ tangentCoords z (p v) = (Y · • inr a) := by
    simpa only [h_tiny] using p.bijective.existsUnique_iff.1
      (h_chart.existsUnique_tangentCoords_eq h_zero isSqZeroExt_fstHom (Y · • inr a) (by simp))
  choose Z hZ_tan hZ_dv hZ_uniq using by simpa only [ExistsUnique, and_assoc, and_imp] using h_exu
  have hZ_add (a c : k) : Z a + Z c = Z (a + c) := by
    refine hZ_uniq _ _ (by simp [hZ_tan, comp_add]) (funext fun i ↦ ?_)
    simp [(h_lin (h_tiny.2 (hZ_tan a))).2 _ (h_tiny.2 (hZ_tan c)), hZ_dv, TrivSqZeroExt.ext_iff]
  refine ⟨.mk' Z fun a c ↦ (hZ_add a c).symm, ?_, hZ_tan, fun c a ↦ ?_, fun a ↦ ?_, fun v hv ↦ ?_⟩
  · -- the `l`-th coordinate of `Z 1` is a unit times `ε`
    exact ne_of_apply_ne (fun v ↦ tangentCoords z (p v) l) (by simp [hZ_dv, hY_unit,
      TrivSqZeroExt.ext_iff])
  · -- `Y` is an eigenvector of `m c` with eigenvalue `x.baseHom c`
    refine hZ_uniq _ _ (by simp [hZ_tan]) (funext fun i ↦ ?_)
    simpa [h_lin (h_tiny.2 (hZ_tan a)), hZ_dv, hρ, smul_smul, sum_smul, map_smul, mul_comm (Y _),
      mul_comm a, dotProduct, mulVec, ← Algebra.smul_def, TrivSqZeroExt.ext_iff, fst_sum,
      snd_sum] using! congrArg (· • a) (congrFun (hY_eigen c) i)
  · -- the substitution `ε ↦ a ε` fixes the point over `k` and multiplies the coordinates by `a`
    refine hZ_uniq _ _ (.trans ?_ (hZ_tan 1)) (funext fun i ↦ ?_)
    · exact (assoc ..).symm.trans (eq_whisker (by simp [r, OverMorphism.ext_iff, specOver.map,
        ← Spec.map_comp, Spec.map_inj, CommRingCat.hom_ext_iff, RingHom.ext_iff]) _)
    · erw [IsEtaleChart.tangentCoords_comp (z := z) h_zero (h_tiny.2 (hZ_tan 1))
        ((map x).map (specOver.map _)) rfl]
      simp [hZ_dv, TrivSqZeroExt.ext_iff]
  · -- `β - b` vanishes in `k`, so `star β - b` acts on coordinates as `u ↦ ⟨ξ, u⟩ Y`
    refine ⟨∑ j, ξ j • snd (tangentCoords z (p v) j),
      hZ_uniq _ _ (by simp [r, hv]) (funext fun i ↦ ?_)⟩
    have h_fst : ∀ j, fst (tangentCoords z (p v) j) = 0 :=
      h_chart.map_tangentCoords_eq_zero h_zero (h_tiny.2 hv)
    have hb_zero : algebraMap R k ((Spec.preimage (x ≫ τ)).hom (D.β - b)) = 0 := by
      simpa only [hρ, ThetaObject.baseHom] using! hb
    simp [h_lin (h_tiny.2 hv), map_smul, smul_sum, h_fst, eq_add_of_sub_eq h_rank,
      -map_sub, hb_zero, vecMulVec, dotProduct, mulVec, algebraMap_eq_inl', ← Algebra.smul_def,
      TrivSqZeroExt.ext_iff, fst_sum, snd_sum]

/-- Let `x` be a theta object over a ring `R`, let `k` be an `R`-algebra that is a field, and let
`ρ : 𝓞 E → k` and an integer `b` be such that `L` is a line of tangent vectors at `0` of
`x.groupScheme` over `k` on which `𝓞 E` acts through `ρ` and into which `star D.β - b` maps all
tangent vectors. Let `d` in `𝓞 E` satisfy `ρ d = 0` and be coprime to `star D.β - b`, and let
`ι : Spec S ⟶ x.groupScheme` be the kernel of `d`: a monomorphism over `Spec R` that is killed by
`d` and through which every point killed by `d` factors. Then at each `k`-point `o` of `Spec S`
there is a function `T` in `S` such that every tangent vector at `o` (a `k[ε]`-point reducing to
`o`) along which `T` has zero derivative is itself zero. -/
lemma IsLieLine.exists_detects_tangent {R : Type} [CommRing R] [Algebra R k]
    {x : ThetaObject X (Spec (.of R))} {ρ : 𝓞 E →+* k} {b : ℤ}
    {L : k →+ (specOver R k[ε] ⟶ x.groupScheme)} (hL : IsLieLine x ρ b L) {d : 𝓞 E} (hd : ρ d = 0)
    (h_coprime : IsCoprime d (star D.β - b)) {S : Type} [CommRing S] [Algebra R S]
    (ι : specOver R S ⟶ x.groupScheme) [Mono ι.left] (h_ker : d • ι = 0)
    (h_lift : ∀ ⦃W : Over (Spec (.of R))⦄ (w : W ⟶ x.groupScheme), d • w = 0 →
      ∃ u : W ⟶ specOver R S, u ≫ ι = w)
    (o : S →ₐ[R] k) :
    ∃ T : S, ∀ v : S →ₐ[R] k[ε],
      (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0 := by
  -- Every tangent vector of `Spec S` at `o` is a multiple of one vector `v₀`.
  obtain ⟨r, c, hc⟩ : ∃ r c : 𝓞 E, r * d + c * (star D.β - b) = 1 := h_coprime
  have h_tors (W : Over (Spec (.of R))) (w : W ⟶ specOver R S) : d • w ≫ ι = 0 := by
    simpa using w ≫= h_ker
  -- `p` is the zero tangent vector at `o`, and `v₀` its translate by the generator `L 1`.
  let p : specOver R k[ε] ⟶ x.groupScheme := specOver.map ((inlAlgHom R k k).comp o) ≫ ι
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : S →ₐ[R] k[ε], specOver.map v₀ ≫ ι = L 1 + p :=
    specOver.map_bijective.surjective.exists.mp
      (h_lift (L 1 + p) (by simp [p, hL.smul_apply, hd, h_tors]))
  -- `T` is any function with nonzero derivative along `v₀`, if there is one
  obtain ⟨T, hT⟩ : ∃ T : S, (v₀ T).snd = 0 → ∀ a : S, (v₀ a).snd = 0 := by
    by_cases h_all : ∀ a : S, (v₀ a).snd = 0
    · exact ⟨0, fun _ ↦ h_all⟩
    · obtain ⟨T, hT_ne⟩ := not_forall.mp h_all
      exact ⟨T, fun hT_zero ↦ absurd hT_zero hT_ne⟩
  refine ⟨T, fun v hv hvT a ↦ ?_⟩
  -- As `c * (star β - b) = 1` on points of `Spec S`, `v - p = L m` for some `m`: `v = m • v₀`.
  -- (The calls below leave out `Spec.map_comp`: with `← Spec.map_comp_assoc` it makes simp loop.)
  have h_tangent : specOver.map (fstHom R k k) ≫ (c • (specOver.map v ≫ ι - p)) = 0 := by
    simp [p, hv, specOver.map, OverMorphism.ext_iff, cancel_mono, Spec.map_inj,
      CommRingCat.hom_ext_iff, RingHom.ext_iff, AddGrpObj.comp_sub, ← Spec.map_comp_assoc,
      sub_eq_zero_of_eq, -Spec.map_comp]
  obtain ⟨m, hm⟩ := hL.exists_smul_eq (c • (specOver.map v ≫ ι - p)) h_tangent
  -- With `σ` the substitution `ε ↦ m ε`, `hm` says `(1 - r d) • (v - p) + σ ≫ p = σ ≫ v₀` on `ι`.
  have h_v_eq : (1 - r * d) • (specOver.map v ≫ ι - p) +
        specOver.map ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars R) ≫ p =
      specOver.map ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars R) ≫
        specOver.map v₀ ≫ ι := by
    rw [← hL.scale_comp, smul_smul, mul_comm, eq_sub_of_add_eq' hc, ← add_left_inj, ← comp_add,
      ← hv₀] at hm
    exact hm
  have h_scale : ∀ a : S, (v a).fst = (v₀ a).fst ∧ (v a).snd = m * (v₀ a).snd := by
    simpa [sub_smul, mul_smul, smul_sub, h_tors, p, sub_add, specOver.map, OverMorphism.ext_iff,
      cancel_mono, Spec.map_inj, CommRingCat.hom_ext_iff, RingHom.ext_iff, TrivSqZeroExt.ext_iff,
      ← Spec.map_comp_assoc, sub_eq_zero_of_eq, -Spec.map_comp] using h_v_eq
  -- `m * (v₀ T).snd = 0`, so either `m = 0` or `v₀` is the zero tangent vector
  obtain ⟨-, hT_snd⟩ := h_scale T
  obtain ⟨-, ha_snd⟩ := h_scale a
  rw [hT_snd, mul_eq_zero] at hvT
  rw [ha_snd, mul_eq_zero]
  exact hvT.imp_right fun h ↦ hT h a

/-- Let `y` be an object over a local ring `R`, and let `ρ : 𝓞 E → k` be `y.baseHom` followed by
`R → k`. Let `ρ` send `β` to the integer `b`, with `β - b` coprime to `star β - b`. Let
`ι : Spec S → y.groupScheme` be the kernel of `(β - b) ^ (M + 1)`: a closed immersion killed by it,
through which every point that it kills factors. Let `o` be a `k`-point of `Spec S`. Some function
`T` on `Spec S` has nonzero derivative along every nonzero tangent vector at `o`. -/
lemma exists_detecting_tangent_vectors {R S : Type} [CommRing R] [IsLocalRing R] [Algebra R k]
    [CommRing S] [Algebra R S] (y : ThetaObject X (Spec (.of R))) {ρ : 𝓞 E →+* k}
    (hρ : ρ = (algebraMap R k).comp y.baseHom) {b : ℤ} (hb : ρ (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) {M : ℕ} {ι : specOver R S ⟶ y.groupScheme}
    [IsClosedImmersion ι.left] (ι_ker : ι ≫ ((D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) = 0)
    (ι_lift : ∀ ⦃W : Over (Spec (.of R))⦄ (w : W ⟶ y.groupScheme),
      w ≫ ((D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) = 0 → ∃ u : W ⟶ specOver R S, u ≫ ι = w)
    (o : S →ₐ[R] k) :
    ∃ T : S, ∀ v : S →ₐ[R] k[ε],
      (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0 := by
  obtain ⟨L, hL⟩ := exists_isLieLine y hρ hb
  have h_pow : ρ ((D.β - b) ^ (M + 1)) = 0 := by simp [pow_succ, hb]
  exact hL.exists_detects_tangent h_pow h_coprime.pow_left ι (by simpa using ι_ker)
    (fun W w hw ↦ ι_lift w (by simp [hw])) o

/-- A point `p` of a group scheme `A` over `R`, with values in a ring `B`, vanishes along the ring
map `G : B →+* B'`: the point of `A` with values in `B'` induced by `G` is zero. -/
def VanishesAlong {R B B' : Type} [CommRing R] [CommRing B] [CommRing B']
    {A : Over (Spec (.of R))} [AddObj A] {s : Spec (.of B) ⟶ Spec (.of R)} (p : Over.mk s ⟶ A)
    (G : B →+* B') : Prop :=
  (homMk (specMap G) : Over.mk (specMap G ≫ s) ⟶ Over.mk s) ≫ p = 0

/-- Vanishing along `G` may be tested on any morphism `a` over `R` given by `G`. -/
lemma vanishesAlong_iff {R B B' : Type} [CommRing R] [CommRing B] [CommRing B']
    {A : Over (Spec (.of R))} [AddObj A] {s : Spec (.of B) ⟶ Spec (.of R)}
    {s' : Spec (.of B') ⟶ Spec (.of R)} {p : Over.mk s ⟶ A} {G : B →+* B'}
    (a : Over.mk s' ⟶ Over.mk s) (ha : a.left = specMap G) :
    VanishesAlong p G ↔ a ≫ p = 0 := by
  simp [VanishesAlong, eq_zero_iff_factors_zero_section, ha]

/-- For a full structure `e` on the object `y` over `V`, a family `c` of torsion vectors and a
point `p` of `y.groupScheme`, the number of indices `i` for which the torsion section
`e.torsionPoint (c i)` passes through `p`. -/
noncomputable def sectionCount {J : Type} (c : J → AdelicTorsion E D.Index)
    {T : Over (Spec (.of V))} (p : T ⟶ y.groupScheme) : ℕ :=
  Nat.card {i : J // toUnit T ≫ e.torsionPoint (c i) = p}

/-- Let `e` be a full structure on the object `y` over `V` and `z` a point of `y.groupScheme` with
values in a ring `B`. The element `f` of `B` is a local equation at `z` for the closure of the
torsion sections `e.torsionPoint (c i)`, as seen by isogenies `ψ` out of `y.groupScheme` and ring
maps `G` out of `B`. -/
structure IsLocalEquation {J : Type} (c : J → AdelicTorsion E D.Index) {B : Type} [CommRing B]
    {s : Spec (.of B) ⟶ Spec (.of V)} (z : Over.mk s ⟶ y.groupScheme) (f : B) : Prop where
  /-- If `υ` maps `u` to `z` and the torsion of `ker ψ` into the family `c`, and `ψ u` vanishes
  along `G`, then `G f = 0`. -/
  map_eq_zero {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A) [IsIsogeny ψ]
    {υ : 𝓞 E} {u : Over.mk s ⟶ y.groupScheme} (hu : υ • u = z)
    (hυ : ∀ t : AdelicTorsion E D.Index, e.torsionPoint t ≫ ψ = 0 → υ • t ∈ Set.range c)
    {B' : Type} [CommRing B'] {G : B →+* B'} (hG : VanishesAlong (u ≫ ψ) G) : G f = 0
  /-- If `ψ` kills the sections `e.torsionPoint (c i)` and `G f = 0`, then `ψ z` vanishes along
  `G`. -/
  vanishesAlong {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
    [IsIsogeny ψ] (hψ : ∀ i : J, e.torsionPoint (c i) ≫ ψ = 0) {B' : Type} [CommRing B']
    {G : B →+* B'} (hG : G f = 0) : VanishesAlong (z ≫ ψ) G

/-- Let `O` be a domain and `θ j` distinct sections of a finite type `O`-algebra `S` through a point
`o`, and let `T` have nonzero derivative along every nonzero tangent vector at `o`. Let `χ` send the
elements not vanishing at `o` to units, and let `g` divide each `χ (θ j T - T)`. If `a` vanishes
along the `θ j`, `j ∈ s`, then `g ^ #s` divides `χ a`. -/
lemma pow_card_dvd_of_sections {O S B J : Type*} [CommRing O] [IsDomain O] [CommRing S]
    [Algebra O S] [Algebra.FiniteType O S] [Algebra O k] [CommRing B] {o : S →ₐ[O] k} {T : S}
    (hT : ∀ v : S →ₐ[O] k[ε], (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0)
    {θ : J → S →ₐ[O] O} (hθ : θ.Injective) (hθo : ∀ (j : J) (a : S), algebraMap O k (θ j a) = o a)
    {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, g ∣ χ (algebraMap O S (θ j T) - T)) (s : Finset J) (a : S)
    (ha : ∀ j ∈ s, θ j a = 0) :
    g ^ #s ∣ χ a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | insert j s hj ih =>
    -- By Nakayama, `ϖ` generates `ker (θ j)` near `o`: some `ρ` with `o ρ ≠ 0` multiplies
    -- `ker (θ j)` into `(ϖ)`.
    set ϖ : S := algebraMap O S (θ j T) - T with hϖ
    obtain ⟨ρ, hρ, hρo⟩ : ∃ ρ ∈ (Ideal.span {ϖ}).colon (ker (θ j)), o ρ ≠ 0 := by
      refine exists_mem_colon_of_tangent (AlgHom.ext (hθo j)) ?_ fun v hv h_ker ↦ hT v hv ?_
      · show Ideal.span {ϖ} ≤ ker (θ j)
        simp [hϖ]
      · show TrivSqZeroExt.snd (v T) = 0
        have hv_zero : v ϖ = 0 := h_ker (Ideal.mem_span_singleton_self ϖ)
        simpa [hϖ, algebraMap_eq_inl'] using congrArg TrivSqZeroExt.snd hv_zero
    replace hρ : ∀ c : S, θ j c = 0 → ϖ ∣ ρ * c := by
      simpa [mem_colon, Ideal.mem_span_singleton] using hρ
    obtain ⟨b, hb⟩ : ϖ ∣ ρ * a := hρ a (ha j (mem_insert_self j s))
    -- The other sections do not kill `ϖ`: else they would kill `ker (θ j)` and equal `θ j`.
    have hρ_ne (i : J) : θ i ρ ≠ 0 := fun h_zero ↦ hρo (by rw [← hθo i, h_zero, map_zero])
    have hϖ_ne (i : J) (hi : i ∈ s) : θ i ϖ ≠ 0 := by
      intro hϖ_zero
      suffices h_eq : θ j = θ i from hj (by rwa [hθ h_eq])
      ext c
      have h_dvd : θ i ϖ ∣ θ i (ρ * (algebraMap O S (θ j c) - c)) :=
        map_dvd (θ i) (hρ _ (by simp))
      simpa [hϖ_zero, hρ_ne, sub_eq_zero] using h_dvd
    have hb_zero (i : J) (hi : i ∈ s) : θ i b = 0 := by
      simpa [ha i (mem_insert_of_mem hi), hϖ_ne i hi] using congrArg (θ i) hb
    -- `χ ρ` is a unit, and `χ (ρ a) = χ ϖ * χ b` with `g ∣ χ ϖ` and `g ^ #s ∣ χ b`.
    have h_ρa : χ ρ * χ a = χ ϖ * χ b := by rw [← map_mul, hb, map_mul]
    rw [card_insert_of_notMem hj, pow_succ', ← (hχ ρ hρo).dvd_mul_left, h_ρa]
    exact mul_dvd_mul (hg j) (ih b hb_zero)

/-- Let `θ j` be finitely many sections of an `O`-algebra `S`, `o` a `k`-point of `S` and `T` an
element of `S`. Let `χ` send the elements not vanishing at `o` to units, and let `χ (θ j T - T)`
divide `g` for each `θ j` through `o`. Some `F` vanishes along all `θ j`, and `χ F` divides
`g ^ N`, where `N` is the number of sections through `o`. -/
lemma exists_dvd_pow_card_of_sections {O S B J : Type*} [CommRing O] [CommRing S]
    [Algebra O S] [Algebra O k] [CommRing B] [Finite J] {o : S →ₐ[O] k} {T : S}
    (θ : J → S →ₐ[O] O) {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, (∀ a : S, algebraMap O k (θ j a) = o a) →
      χ (algebraMap O S (θ j T) - T) ∣ g) :
    ∃ F : S, (∀ j : J, θ j F = 0) ∧
      χ F ∣ g ^ Nat.card {j : J // ∀ a : S, algebraMap O k (θ j a) = o a} := by
  classical
  -- `F` is a product of `f j` vanishing along `θ j`, whose image divides `g`, or `1` if `θ j`
  -- misses `o`.
  have h_factor (j : J) : ∃ f : S, θ j f = 0 ∧
      χ f ∣ if ∀ a : S, algebraMap O k (θ j a) = o a then g else 1 := by
    split_ifs with hj
    · exact ⟨algebraMap O S (θ j T) - T, by simp, hg j hj⟩
    · obtain ⟨a, ha⟩ := not_forall.mp hj
      exact ⟨algebraMap O S (θ j a) - a, by simp, (hχ _ (by simpa [sub_eq_zero] using ha)).dvd⟩
  choose f hf_zero hf_dvd using h_factor
  refine ⟨∏ j, f j, fun j ↦ ?_, ?_⟩
  · exact (map_prod (θ j) f univ).trans (prod_eq_zero (mem_univ j) (hf_zero j))
  · calc χ (∏ j, f j) = ∏ j, χ (f j) := map_prod χ f univ
      _ ∣ ∏ j, if ∀ a : S, algebraMap O k (θ j a) = o a then g else 1 :=
        univ.prod_dvd_prod_of_dvd _ _ fun j _ ↦ hf_dvd j
      _ = _ := by simp [prod_ite, Fintype.card_subtype]

/-- Density of the torsion sections, read on functions on `Spec S`. Let each section
`e.torsionPoint (κ i)` factor through the closed immersion `ι : Spec S ⟶ y.groupScheme` as the point
`θ i`, and let `υ` carry each torsion vector whose section the isogeny `ψ` kills into `κ`. If
`υ • u` is the point `z'` given by `γ : S → B`, `ψ u` vanishes along `G`, and `F` vanishes at every
`θ i`, then `G (γ F) = 0`. -/
private lemma map_eq_zero_of_vanishesAlong_of_sections {J : Type} {κ : J → AdelicTorsion E D.Index}
    {S : CommAlgCat V} {ι : specOver V S ⟶ y.groupScheme} [IsClosedImmersion ι.left]
    {θ : J → S →ₐ[V] V}
    (hθ : ∀ i : J, Spec.map (ofHom (θ i)) ≫ ι.left = (e.torsionPoint (κ i)).left)
    {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A) [IsIsogeny ψ] {υ : 𝓞 E}
    (h_sec : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → υ • s ∈ Set.range κ)
    {B : Type} [CommRing B] {s : Spec (.of B) ⟶ Spec (.of V)} {u : Over.mk s ⟶ y.groupScheme}
    {z' : Over.mk s ⟶ specOver V S} {γ : of S ⟶ of B} (hz' : z'.left = Spec.map γ)
    (hu : υ • u = z' ≫ ι) {B' : Type} [CommRing B'] {G : B →+* B'}
    (h_zero : VanishesAlong (u ≫ ψ) G) {F : S} (hF_zero : ∀ i : J, θ i F = 0) :
    G (γ.hom F) = 0 := by
  -- Each torsion section killed by `ψ`, moved by `υ`, lies in the zero set of `F`; by density
  -- (`ker_factors_of_torsionPoint`) so does the point `υ • u` along `G`.
  let I : Ideal S := .span {F}
  have hI_closed : IsClosedImmersion (Spec.map (ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := .of S) I
  have h_fac (s : AdelicTorsion E D.Index) (hs : e.torsionPoint s ≫ ψ = 0) :
      ∃ l : Spec (.of V) ⟶ Spec (.of (S ⧸ I)),
        l ≫ Spec.map (ofHom (Ideal.Quotient.mk I)) ≫ ι.left =
          (e.torsionPoint s ≫ (υ • 𝟙 y.groupScheme)).left := by
    obtain ⟨i, hi⟩ := h_sec s hs
    have h_le : I ≤ ker (θ i : S →+* V) := by simpa [I] using hF_zero i
    obtain ⟨l, hl⟩ := le_ker_iff_factors.mp h_le
    exact ⟨l, by simp [← assoc, map_smul, hl, hθ, hi]⟩
  have h_ker : ((homMk (specMap G) : Over.mk (specMap G ≫ s) ⟶ Over.mk s) ≫ u) ≫ ψ = 0 :=
    (Category.assoc ..).trans h_zero
  have h_kill : I ≤ ker (G.comp γ.hom) := by
    obtain ⟨l, hl⟩ := ker_factors_of_torsionPoint e ψ (υ • 𝟙 y.groupScheme) h_fac _ h_ker
    refine le_ker_iff_factors.mpr ⟨l, (cancel_mono ι.left).mp ?_⟩
    -- `Spec.map_comp` is left out: with `← Spec.map_comp_assoc` it loops.
    simpa [hz', hu, specMap, ← Spec.map_comp_assoc, -Spec.map_comp] using hl
  exact h_kill (mem_span_singleton_self F)

/-- A torsion section of `y.groupScheme` that `d` kills factors through any
`ι : Spec S → y.groupScheme` through which every point killed by `d` factors: it is given by a
`V`-point `θ` of `Spec S`. -/
private lemma exists_spec_map_comp_eq_torsionPoint_of_smul_eq_zero {S : CommAlgCat V}
    {ι : specOver V S ⟶ y.groupScheme} {d : 𝓞 E}
    (ι_lift : ∀ ⦃W : Over (Spec (.of V))⦄ (w : W ⟶ y.groupScheme),
      w ≫ (d • 𝟙 y.groupScheme) = 0 → ∃ u : W ⟶ specOver V S, u ≫ ι = w)
    {s : AdelicTorsion E D.Index} (hs : d • s = 0) :
    ∃ θ : S →ₐ[V] V, Spec.map (ofHom θ) ≫ ι.left = (e.torsionPoint s).left := by
  obtain ⟨θ, hθ⟩ : ∃ θ : S →ₐ[V] V,
      specOver.map θ ≫ ι = toUnit (specOver V V) ≫ e.torsionPoint s :=
    specOver.map_bijective.surjective.exists.mp (ι_lift _ (by simp [hs, ← map_smul]))
  exact ⟨θ, by simpa [specOver.map, OverMorphism.ext_iff] using hθ⟩

/-- Let the sections `e.torsionPoint (κ i)` factor through the closed immersion `ι` as distinct
points `θ i` of `Spec S`, `S` finite over `V`, let `T` have nonzero derivative along each nonzero
tangent vector at the `k`-point `o`, and let `γ : S → B` give `z'`, invert the elements nonzero at
`o` and send `θ i T - T` to `t` for each `θ i` through `o`. If `ψ` kills each `e.torsionPoint (κ i)`
and `G` kills `t ^ N`, `N` the number of `θ i` through `o`, then `ψ (ι z')` vanishes along `G`. -/
private lemma vanishesAlong_of_map_pow_card_eq_zero [Algebra V k] {J : Type} [Finite J]
    {κ : J → AdelicTorsion E D.Index} {S : CommAlgCat V} [Module.Finite V S]
    {ι : specOver V S ⟶ y.groupScheme} [IsClosedImmersion ι.left] {θ : J → S →ₐ[V] V}
    (hθ : ∀ i : J, Spec.map (ofHom (θ i)) ≫ ι.left = (e.torsionPoint (κ i)).left)
    (θ_inj : θ.Injective) {o : S →ₐ[V] k} {T : S}
    (hT : ∀ v : S →ₐ[V] k[ε], (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0)
    {B : Type} [CommRing B] {s : Spec (.of B) ⟶ Spec (.of V)} {z' : Over.mk s ⟶ specOver V S}
    {γ : of S ⟶ of B} (hz' : z'.left = Spec.map γ)
    (γ_unit : ∀ a : S, o a ≠ 0 → IsUnit (γ.hom a)) {t : B}
    (γ_t : ∀ i : J, (∀ a : S, algebraMap V k (θ i a) = o a) →
      γ.hom (algebraMap V S (θ i T) - T) = t)
    {A : Over (Spec (.of V))} [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
    (h_ker : ∀ i : J, e.torsionPoint (κ i) ≫ ψ = 0) {B' : Type} [CommRing B'] {G : B →+* B'}
    (h_pow : G (t ^ Nat.card {i : J // ∀ a : S, algebraMap V k (θ i a) = o a}) = 0) :
    VanishesAlong ((z' ≫ ι) ≫ ψ) G := by
  -- The ideal `I` of `ker ψ` in `Spec S` vanishes at every `θ i`, so `t ^ N` divides its image
  -- under `γ`, and `G ∘ γ` kills it.
  obtain ⟨I, -, hI⟩ := exists_ideal_le_ker_iff_factors ζ[A].left (ι ≫ ψ).left
  have h_le (i : J) : I ≤ ker (θ i : S →+* V) := by
    simpa [hI, ← hθ, eq_zero_iff_factors_zero_section] using h_ker i
  have h_kill : I ≤ ker (G.comp γ.hom) := by
    intro a ha
    have h_dvd : t ^ Nat.card {i : J // ∀ a : S, algebraMap V k (θ i a) = o a} ∣ γ.hom a := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_dvd_of_sections hT (θ_inj.comp Subtype.val_injective) Subtype.prop γ_unit
        (fun i ↦ (γ_t i.val i.property).symm.dvd) univ a fun i _ ↦ h_le i.val ha
    exact zero_dvd_iff.mp (h_pow.symm.dvd.trans (map_dvd G h_dvd))
  simpa [VanishesAlong, eq_zero_iff_factors_zero_section, hz'] using (hI _).mp h_kill

/-- A local equation for the closure of torsion sections. Let `x` over `k` be the pull-back of `y`
(`ho`), let `β - b ∈ w = ker x.baseHom` be coprime to `star β - b`, and let `z` be a point of
`y.groupScheme` killed by `(β - b) ^ M` over a local `k`-algebra `B` with `k`-point `π`. Some
`t ∈ ker π` makes `t ^ N` a local equation at `z` for the sections of any injective family `c` of
`w`-torsion vectors, `N` the number of them through the closed point of `z`. -/
lemma exists_isLocalEquation_pow_sectionCount (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) {b : ℤ} (hb : x.baseHom (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) (M : ℕ) {B : Type} [CommRing B]
    [IsLocalRing B] [Algebra k B] (z : (Over.map (specMap φ)).obj (specOver k B) ⟶ y.groupScheme)
    (hz : (D.β - b) ^ M • z = 0) (π : B →ₐ[k] k) :
    ∃ t : B, π t = 0 ∧ ∀ ⦃J : Type⦄ (c : J → AdelicTorsion E D.Index), c.Injective →
      (∀ i : J, c i ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)) →
      IsLocalEquation e c z
        (t ^ sectionCount e c ((Over.map (specMap φ)).map (specOver.map π) ≫ z)) := by
  -- Let `Spec S` be the kernel of `(β - b) ^ (M + 1)` and `o` the closed point of `z` on it. Its
  -- tangent space at `o` is at most a line, so one function `T` detects tangent vectors; `t` is
  -- `o T - T` read on `z`.
  algebraize [φ]
  -- if `β = b` then `star β = b` too, against coprimality
  have h_ne : D.β - b ≠ 0 := by
    intro h_eq
    have h_star : star D.β - b = 0 := by simp [sub_eq_zero.mp h_eq]
    exact not_isCoprime_zero_zero (by rwa [h_eq, h_star] at h_coprime)
  have h_isog : IsIsogeny ((D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) :=
    y.isIsogeny_smul_id (pow_ne_zero (M + 1) h_ne)
  obtain ⟨S, ι, hS_finite, hS_flat, hι_closed, ι_ker, ι_lift⟩ :=
    exists_finite_kernel_ring (f := (D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) inferInstance
  obtain ⟨z', rfl⟩ := ι_lift z (by simp [mul_smul, hz, pow_succ'])
  -- The point `z'` is `Spec` of a ring map `γ` compatible with `φ`, as is every point of `Spec S`.
  obtain ⟨γ, hγ, hz'⟩ : ∃ γ : of S ⟶ of B,
      (∀ a : V, γ.hom (algebraMap V S a) = algebraMap k B (φ a)) ∧ z'.left = Spec.map γ := by
    simpa [Spec.map_surjective.exists, OverMorphism.ext_iff, ← Spec.map_comp, Spec.map_inj,
      CommRingCat.hom_ext_iff, RingHom.ext_iff] using homMk_surjective z'
  -- Now `z` is given by a ring map `γ : S → B`, and `o = π ∘ γ`.
  let o : S →ₐ[V] k := ⟨.comp π γ.hom, by simp [hγ, algebraMap_toAlgebra]⟩
  obtain ⟨T, hT⟩ :=
    exists_detecting_tangent_vectors y ho.baseHom_eq_comp hb h_coprime ι_ker ι_lift o
  let t : B := algebraMap k B (o T) - γ T
  refine ⟨t, by simp [t, o], fun J c c_inj c_mem ↦ ?_⟩
  -- The sections `e.torsionPoint (c i)` lie in `Spec S`; they are the distinct algebra maps `θ i`.
  have h_sections (i : J) :
      ∃ θ : S →ₐ[V] V, Spec.map (ofHom θ) ≫ ι.left = (e.torsionPoint (c i)).left := by
    have h_killed : (D.β - b) ^ (M + 1) • c i = 0 := by
      rw [pow_succ, mul_smul, (mem_torsionBySet_iff _ _).mp (c_mem i) ⟨_, hb⟩, smul_zero]
    exact exists_spec_map_comp_eq_torsionPoint_of_smul_eq_zero e ι_lift h_killed
  choose θ hθ using h_sections
  have θ_inj : θ.Injective := fun i j h_eq ↦
    c_inj (e.injective (by simp [← hθ, h_eq, OverMorphism.ext_iff]))
  -- there are finitely many, as `S` is finite and flat, so free, over the local ring `V`
  have hS_free : Module.Free V S := free_of_flat_of_isLocalRing
  have hJ_finite : Finite J := .of_injective θ θ_inj
  have h_count : sectionCount e c ((Over.map (specMap φ)).map (specOver.map π) ≫ z' ≫ ι) =
      Nat.card {i : J // ∀ a : S, φ (θ i a) = o a} := by
    -- `Spec.map_comp` is left out: with `← Spec.map_comp_assoc` it loops.
    simp [sectionCount, o, ← hθ, hz', specOver.map, OverMorphism.ext_iff, ← Spec.map_comp_assoc,
      cancel_mono, Spec.map_inj, CommRingCat.hom_ext_iff, RingHom.ext_iff, -Spec.map_comp]
  rw [h_count]
  have hπ_local : IsLocalHom (π : B →+* k) :=
    .of_surjective π fun r : k ↦ ⟨algebraMap k B r, π.commutes r⟩
  have γ_unit (a : S) (ha : o a ≠ 0) : IsUnit (γ.hom a) := hπ_local.map_nonunit (γ a) ha.isUnit
  have γ_t (i : J) (hi : ∀ a : S, φ (θ i a) = o a) : γ.hom (algebraMap V S (θ i T) - T) = t := by
    simp [t, hγ, hi]
  constructor
  · -- `map_eq_zero`: some `F` vanishes at all `θ i` and divides `t ^ N` on `z`; by density of
    -- the torsion sections in `ker ψ`, `G` kills it.
    intro A hA ψ hψ υ u hu h_sec B' hB' G h_van
    obtain ⟨F, hF_zero, hF_dvd⟩ :=
      exists_dvd_pow_card_of_sections θ γ_unit fun i hi ↦ (γ_t i hi).dvd
    have hF_kill : G (γ.hom F) = 0 :=
      map_eq_zero_of_vanishesAlong_of_sections e hθ ψ h_sec hz' hu h_van hF_zero
    exact zero_dvd_iff.mp (hF_kill.symm.dvd.trans (map_dvd G hF_dvd))
  · -- `vanishesAlong`: the equations of `ker ψ` are multiples of `t ^ N` on `z`.
    intro A hA ψ hψ h_ker B' hB' G h_pow
    exact vanishesAlong_of_map_pow_card_eq_zero e hθ θ_inj hT hz' γ_unit γ_t ψ h_ker h_pow

/-- Reduction of torsion sections. Let `x` over `k` be the pull-back of `y` over `V` along `φ`
(`ho`), and let `e` be a full structure on `y`. A `w`-torsion vector `s`, for `w = ker x.baseHom`,
goes to the `w`-torsion `k`-point of `x` that corresponds to the section `e.torsionPoint s`. -/
private noncomputable def torsionReduction (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) :
    torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom) →+ placeTorsion x k :=
  .mk' (fun s ↦ ⟨ho.isGroupBaseChange.pointEquiv.symm
      (toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s), by
    refine (mem_torsionBySet_iff _ _).2 fun a ↦ ?_
    simp [← ModuleObj.comp_smul, (mem_torsionBySet_iff _ _).1 s.property a, ← map_smul]⟩)
    (by simp [comp_add])

/-- The reduction of the torsion vector `s` is the point `w` exactly when the section
`e.torsionPoint s` is, read over `k` via `φ`, the point of `y.groupScheme` that
`ho.isGroupBaseChange.pointEquiv` matches with the `k`-point `w` of `x.groupScheme`. -/
private lemma torsionReduction_eq_iff (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y)
    (s : torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)) (w : placeTorsion x k) :
    torsionReduction e ho s = w ↔
      toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s =
        ho.isGroupBaseChange.pointEquiv w.val := by
  simp [torsionReduction, Subtype.ext_iff, LinearEquiv.symm_apply_eq]

open Pointwise in
/-- Let `c` and `t` be elements of `𝓞 E` with `t w ⊆ (c)`, for `w = ker x.baseHom`. If the full
structure `e` sends the torsion vector `s` to a section that `c` kills, then `t • s` is
`w`-torsion. -/
private lemma smul_mem_torsionBySet_of_comp_smul_eq_zero (e : y.FullLevelStructure) {c t : 𝓞 E}
    (h_dvd : t • ker x.baseHom ≤ Ideal.span {c}) {s : AdelicTorsion E D.Index}
    (hs : e.torsionPoint s ≫ (c • 𝟙 y.groupScheme) = 0) :
    t • s ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom) := by
  have hc_tors : c • s = 0 := e.injective (by simpa [map_smul] using hs)
  -- `a * t` lies in `t w ⊆ (c)`, and `c` kills `s`.
  have h_mem (a : 𝓞 E) (ha : a ∈ ker x.baseHom) :
      a * t ∈ Ideal.torsionOf (𝓞 E) (AdelicTorsion E D.Index) s :=
    (Ideal.span_singleton_le_iff_mem _).mpr hc_tors (h_dvd ⟨a, ha, mul_comm t a⟩)
  simpa [mul_smul] using h_mem

open Pointwise in
/-- Let `x` over `k` be the reduction of `y` (`ho`) and `w = ker x.baseHom` good for `D` (`hw`).
Some nonzero `w`-torsion vector `s` has section `e.torsionPoint s` equal to `0` read over `k` via
`φ`; some additive map `ν` from `w`-torsion vectors to `w`-torsion `k`-points of `x` is such that,
for a `w`-torsion point `z` over a local `k`-algebra `B` with `k`-point `π`, some `t ∈ ker π` has
`t ^ N = 0`, `N` the size of the fibre of `ν` over the closed point `placeTorsionMap π z` of `z`; if
that point is `0`, `z` vanishes along every algebra map that kills `t`. -/
lemma exists_param_pow_card_eq_zero (hw : D.IsGoodAt (ker x.baseHom))
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) :
    let T : Submodule (𝓞 E) (AdelicTorsion E D.Index) :=
      torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)
    ∃ ν : T →+ placeTorsion x k,
      (∃ s ∈ T, s ≠ 0 ∧
        toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s = 0) ∧
      ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
        (π : B →ₐ[k] k), ∃ t : B,
        π t = 0 ∧
        t ^ Nat.card {s : T // ν s = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0) := by
  -- `ν` is reduction of torsion sections. The claims on the parameter `u` are those of
  -- `exists_isLocalEquation_pow_sectionCount` with `M = 1`; applied to the tangent vector `L 1`,
  -- they give the section that reduces to `0`. Goodness of `w = ker x.baseHom` gives `c ≠ 0` in
  -- `w`, `t ≡ 1` modulo `w` with `t w ⊆ (c)`, and `b` with `β - b ∈ w`.
  intro T
  obtain ⟨-, ⟨-, c, hc, hc₀, t, ht, h_dvd⟩, b, hb, h_coprime, -⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  have h_isog : IsIsogeny (c • 𝟙 y.groupScheme) := y.isIsogeny_smul_id hc₀
  have hq : IsGroupBaseChange (specMap φ) ho.schemeMap := ho.isGroupBaseChange
  let ν : T →+ placeTorsion x k := torsionReduction e ho
  have ν_eq (s : T) (w : placeTorsion x k) : ν s = w ↔
      toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s = hq.pointEquiv w.val :=
    torsionReduction_eq_iff e ho s w
  -- The claim on points over every `B`, proved second below, implies the first claim: a nonzero
  -- section that reduces to `0`.
  refine ⟨ν, (and_iff_right_of_imp fun h_main ↦ ?_).mpr ?_⟩
  · -- If only the section `0` reduced to `0`, then `u = u ^ 1 = 0` for `z = L 1`, so `L 1 = 0`.
    obtain ⟨L, hL⟩ := exists_isLieLine x rfl hb
    let z : placeTorsion x k[ε] := ⟨L 1, by simp +contextual [hL.smul_apply]⟩
    obtain ⟨u, -, h_pow, h_zero⟩ := h_main k[ε] z (fstHom k k k)
    by_contra h_none
    have h_card : Nat.card {s // ν s = 0} = 1 :=
      Nat.card_eq_one_iff_exists.mpr
        ⟨⟨0, map_zero ν⟩, by simpa [ν_eq, not_imp_not] using h_none⟩
    have h_fst : placeTorsionMap (fstHom k k k) z = 0 := Subtype.ext (hL.fstHom_comp 1)
    rw [h_fst, h_card, pow_one] at h_pow
    have h_L : L 1 = 0 := by
      simpa [placeTorsionMap, z] using h_zero h_fst k[ε] (.id k k[ε]) h_pow
    exact hL.apply_one_ne_zero h_L
  · rintro B hB_ring hB_local hB_alg ⟨z, hz⟩ π
    replace hz : ∀ a : 𝓞 E, x.baseHom a = 0 → a • z = 0 := by simpa using hz
    have hz_ker : (D.β - b) ^ 1 • hq.pointEquiv z = 0 := by simp [← map_smul, hz _ hb]
    obtain ⟨u, hu, h_ker⟩ := exists_isLocalEquation_pow_sectionCount e ho hb h_coprime 1
      (hq.pointEquiv z) hz_ker π
    refine ⟨u, hu, ?_, ?_⟩
    · -- `map_eq_zero` for `ψ = c`, the family of all `w`-torsion vectors, and `υ = t`: as
      -- `c ∣ t * a` for `a ∈ w`, multiplying by `t` carries `c`-torsion into `w`-torsion; it fixes
      -- `z` because `t - 1 ∈ w`.
      have h_fix : t • hq.pointEquiv z = hq.pointEquiv z := by
        simpa [sub_smul, ← map_smul, sub_eq_zero] using hz _ ht
      have h_van : VanishesAlong (hq.pointEquiv z ≫ (c • 𝟙 y.groupScheme)) (.id B) :=
        (vanishesAlong_iff (𝟙 _) (by simp [specMap])).mpr (by simp [← map_smul, hz c hc])
      have h_zero : RingHom.id B (u ^ sectionCount e (Subtype.val : T → AdelicTorsion E D.Index)
          ((Over.map (specMap φ)).map (specOver.map π) ≫ hq.pointEquiv z)) = 0 :=
        (h_ker (J := T) Subtype.val Subtype.val_injective Subtype.prop).map_eq_zero
          (c • 𝟙 y.groupScheme) h_fix
          (fun s hs ↦ ⟨⟨t • s, smul_mem_torsionBySet_of_comp_smul_eq_zero e h_dvd hs⟩, rfl⟩) h_van
      have h_point : hq.pointEquiv (specOver.map π ≫ z) =
          (Over.map (specMap φ)).map (specOver.map π) ≫ hq.pointEquiv z := by
        simp [hq.pointEquiv_apply]
      simpa [sectionCount, ν_eq, placeTorsionMap, h_point] using h_zero
    · -- `vanishesAlong` for `ψ = 𝟙` and the single section `0`, which passes through the closed
      -- point of `z`.
      intro h_pt C hC_ring hC_alg G hG
      replace h_pt : specOver.map π ≫ z = 0 := congrArg Subtype.val h_pt
      have h_count : G ((u ^ sectionCount e (fun _ : Unit ↦ 0)
          ((Over.map (specMap φ)).map (specOver.map π) ≫ hq.pointEquiv z))) = 0 := by
        simp [sectionCount, ← hq.linear.map_zero, IsGroupBaseChange.pointEquiv, ← h_pt, hG]
      have h_van : VanishesAlong (hq.pointEquiv z ≫ 𝟙 y.groupScheme) (G : B →+* C) :=
        (h_ker (fun _ : Unit ↦ 0) (Function.injective_of_subsingleton _)
          fun _ ↦ zero_mem _).vanishesAlong (𝟙 _) (by simp) h_count
      rw [vanishesAlong_iff ((Over.map (specMap φ)).map (specOver.map G)) rfl] at h_van
      exact Subtype.ext (hq.pointEquiv.map_eq_zero_iff.mp h_van)

end New.Variety

end GrhPort2

-- Lib.Shimura.Uniformisation.TorusModel
section GrhPort3

/-!
# Objects modelled on complex tori and their homomorphisms as rational matrices

This file models the objects of a PEL family `X` (`New.ThetaFamily`) over a valuation ring with
fraction field ℂ on complex tori `V` modulo a lattice given by a polarised period map. It then
describes homomorphisms of modelled objects by matrices `z ∈ GL_n(E)`.

## Main definitions and results

* `New.ThetaObject.TorusModel`: `y.groupScheme` is uniformised by `V` modulo that lattice, with
  theta coordinates.
* `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`: a dense map given by theta
  functions is a uniformisation.
* `New.ThetaObject.TorusModel.fullStructure`: a model trivialises all torsion, compatibly with the
  Weil pairing. `New.ThetaObject.TorusModel.exists_unit_on_roots_of_unity` supplies the unit of Ẑ
  through which a ring homomorphism `O → ℂ` acts on roots of unity.
* `New.ThetaObject.TorusModel.exists_isTranslationLift_of_dualLattice` (with its parts
  `New.ThetaObject.TorusModel.card_nsmul_mem_of_mem_dualLattice` and
  `New.ThetaObject.TorusModel.exists_isTranslationLift_of_mem_dualLattice`),
  `New.ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier`: translations by the dual lattice
  lift to `y.lineBundle`, and the multiplier of the theta coordinates is the canonical one.
* `New.ThetaObject.TorusModel.exists_matrix_of_hom`: a linear `ψ` of multiplier `μ ≠ 0` comes from a
  `z`.
* `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix`,
  `New.ThetaObject.TorusModel.exists_isogeny`: a `z` with `z ℓ z⁻¹ = ℓ'` and `g'⁻¹ z g` an integral
  similitude of multiplier `μ` gives an isogeny (`New.ThetaObject.TorusModel.IsIsogenyOfMatrix`);
  objects with models have the same map from `𝓞 E`
  (`New.ThetaObject.TorusModel.baseHom_eq_baseHom`).

Notions from other files:
* `New.ThetaTori.PeriodMap`: the linear part of a model: a real isomorphism Q from (E ⊗ ℝ)ⁿ onto V,
  a form β with frame g, and a form B on V whose Riemann form pulls back to
  `New.Variety.polarisationForm`.
* `New.Variety.frameCoords`: the map y ↦ g⁻¹y from Eⁿ to n-tuples of finite adeles.
* `New.Variety.realVecAction`: the action of a matrix A over E on (E ⊗ ℝ)ⁿ, through Φ_v(A) at the
  infinite place v.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

/-!
## Theta uniformisation, Weil pairing and canonical multiplier

Complex tori as models of the objects of a PEL family `X` (`New.ThetaFamily`). An object `y` over a
valuation ring `O` with fraction field ℂ (`New.ValuativeArc`) is an `O`-point of the base of `X`. It
carries an abelian scheme `y.groupScheme`, a linear system `y.lineBundle` and level points
`y.levelPoints`. A polarised period map (`New.ThetaTori.PeriodMap`) is an isomorphism
`Q : (E ⊗ ℝ)ⁿ ≃ V` with a form `B`. Its lattice consists of the `Q (toRealVectors z)` for `z ∈ Eⁿ`
with `g⁻¹ z` integral.
-/

namespace New

open CategoryTheory Complex LinearMap Submodule NumberField LineBundle Variety ThetaTori Set
  AlgebraicGeometry Polynomial AddChar IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] (y : ThetaObject X (Spec ⟨O⟩))
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  (Y : PeriodMap D g ℓ V)

/-- The object `y` is modelled on the torus of the polarised period map `Y` onto `V`. The model is a
uniformisation of `y.groupScheme` by `V`. It is compatible with the action of `𝓞 E` and the level
points. Its kernel is the period lattice. Along it, `y.lineBundle` has theta coordinates. -/
structure ThetaObject.TorusModel where
  /-- The map `𝓞 E → O → ℂ` is the embedding `Φ v₀`. -/
  baseHom_eq (c : 𝓞 E) : algebraMap O ℂ (y.baseHom c) = Φ v₀ c.val
  /-- The uniformisation of `y.groupScheme` by `V`. -/
  uniformisation : Uniformisation y.groupScheme V
  /-- The multiplier of the theta coordinates. -/
  χ : V → ℂ
  /-- The theta coordinates, indexed by `D.dualTorsion`. -/
  θ : V → D.dualTorsion → ℂ
  /-- Along the uniformisation, `θ` are coordinates of `y.lineBundle` and theta functions of type
  `(B, χ)`. -/
  hasThetaCoords :
      HasThetaCoords uniformisation.lattice (atGeneric uniformisation.expMap) y.lineBundle
        Y.automorphyForm χ θ
  /-- The composite of `Q` and the uniformisation commutes with the action of `𝓞 E`. -/
  equivariant (c : 𝓞 E) (w : RealVectors E D.Index) :
      uniformisation.expMap (Y.realEquiv (cmEmbedding c.val • w)) = c • uniformisation.expMap
        (Y.realEquiv w)
  /-- The level points are the images of the chosen rational vectors. -/
  level_eq (l : D.levelTorsion) : y.levelPoints l = uniformisation.expMap (Y.torsionLift l)
  /-- The kernel of the uniformisation is the period lattice. -/
  lattice_eq : uniformisation.lattice = Y.periodLattice

/-- Let `A` be an abelian scheme over `ℂ` embedded in projective space by `N`, and let
`e : V → A(ℂ)` be additive with image dense in the reduced scheme `A`, killing `Y.periodLattice`,
along which `N` has theta coordinates `Y.thetaCoord` of type `(Y.automorphyForm, Y.multiplier)`. Let
`u` be a uniformisation of `A` by `W` along which `N` has theta coordinates of type `(B', χ')`, and
let `F : V → W` be complex linear with `u.expMap ∘ F = e`, pulling the Riemann form of `B'` back to
that of `Y.automorphyForm`. If a line bundle `M` has theta coordinates of type `(B', χ)` along `u`
and `χ ∘ F = Y.multiplier` on `Y.periodLattice`, then `χ = χ'` on `u.lattice`. -/
lemma ThetaTori.PeriodMap.multiplier_eq_of_pullback {A : Over (Spec (CommRingCat.of ℂ))} {W : Type}
    {N M : LineBundle A.left D.dualTorsion} {χ χ' : W → ℂ} {θ θ' : W → D.dualTorsion → ℂ}
    [IsAbelianScheme A] [FinComplexSpace W] (hN : IsProjEmbedding N A.hom)
    {e : V →+ ComplexPoint A} (h_sep : IsSeparatingFamily (atGeneric e))
    (hY : HasThetaCoords Y.periodLattice (atGeneric e) N Y.automorphyForm Y.multiplier
      (flip Y.thetaCoord))
    (h_kill : ∀ l ∈ Y.periodLattice, e l = 0)
    {u : Uniformisation A W} {B' : LatticeForm u.lattice}
    (hu : HasThetaCoords u.lattice (atGeneric u.expMap) N B' χ' θ')
    {F : V →L[ℂ] W} (hF : ∀ z : V, u.expMap (F z) = e z)
    (h_riem : RealComplexForm.riemannForm (B'.pullForm F) = Y.automorphyForm.riemannForm)
    (hM : HasThetaCoords (ι := D.dualTorsion) u.lattice (atGeneric u.expMap) M B' χ θ)
    (hχ : ∀ l ∈ Y.periodLattice, χ (F l) = Y.multiplier l) (l : W) (hl : l ∈ u.lattice) :
    χ l = χ' l := by
  -- The coordinates of `M`, pulled back by `F` and normalised, are sections of `N`; together they
  -- form a section of `N ⊗ M⁻¹`, which is a theta function `G` of type `(0, χ' / χ)` along `u`.
  -- Such a `G` is constant on lines through `0` and `G 0 ≠ 0`; so `χ' / χ` is `1` on `u.lattice`.
  have h_lifts (z : V) : N.IsHomogeneousCoords (e z).left fun i : D.dualTorsion ↦
    Y.thetaCoord i z :=
    hY.hasFieldCoords z
  have h_pull {M : LineBundle A.left D.dualTorsion} {χ : W → ℂ} {θ : W → D.dualTorsion → ℂ}
      (hM : HasThetaCoords (ι := D.dualTorsion) u.lattice (atGeneric u.expMap) M B' χ θ) :
      HasThetaCoords Y.periodLattice (fun z : V ↦ (e z).left) M (B'.pullForm F) (χ ∘ F) (θ ∘ F) :=
    hM.pull F (f := 𝟙 _) (fun z ↦ congrArg CommaMorphism.left (hF z))
      fun l hl ↦ by rw [u.eq_zero_iff, hF, h_kill l hl]
  -- Evaluation along `e` sends sections of `N` to functions on `V`, and the coordinates to
  -- `Y.thetaCoord`.
  obtain ⟨ev, h_ev, h_ev_coord, -⟩ := exists_theta_evaluation hY
  -- The range of `ev` contains the translates of `Y.thetaCoord 0` by the dual lattice
  -- (`Y.thetaShift_thetaCoord`), so by irreducibility it contains every theta function of type
  -- `(Y.automorphyForm, Y.multiplier)`.
  have h_range : Y.automorphyForm.thetaSpace Y.multiplier ≤ ev.range := by
    refine Y.isAppellHumbert_periodLattice.thetaSpace_le_of_thetaShift_mem
      (Y.thetaCoord_mem_thetaSpace 0) (Y.thetaCoord_ne_zero 0) ev.range ?_
    rw [Y.dualLattice_periodLattice]
    rintro _ ⟨w, hw, rfl⟩
    change Y.automorphyForm.thetaShift (Y.periodPoint w) (Y.thetaCoord 0) ∈ ev.range
    rw [Y.thetaShift_thetaCoord (s := ⟨_, hw⟩) rfl 0]
    exact ev.range.smul_mem _ ⟨_, h_ev_coord _⟩
  -- The normalised pull-backs of the coordinates of `M` are such theta functions, so they come
  -- from sections `σ a` of `N`.
  let q (z : V) : ℂ := exp ((Y.automorphyForm z z - B'.pullForm F z z) / 2)
  have h_mem_range (a : D.dualTorsion) : (fun z : V ↦ q z * (θ ∘ F) z a) ∈ ev.range :=
    h_range <| (h_pull hM).isAppellHumbert.exp_mul_mem_thetaSpace Y.isAppellHumbert_periodLattice
      h_riem
      hχ ((h_pull hM).mem_thetaSpace a)
  choose σ hσ using h_mem_range
  have hσ_val (a i : D.dualTorsion) (z : V) (hz : Y.thetaCoord i z ≠ 0) :
      (σ a).val i (CommRingCat.of ℂ) (e z).left = q z * θ (F z) a / Y.thetaCoord i z :=
    (h_ev (σ a) _).mp (hσ a) i z hz
  -- By density of the points `e z`, the `σ a` transform in `a` by the cocycle of `M`; so they
  -- glue to a section of `N ⊗ M⁻¹`, given on `u` by a theta function `G` of type `(0, χ' / χ)`.
  have h_reg (p : D.dualTorsion × D.dualTorsion) :
    PointFn.IsRegularOn ((σ p.2).val p.1) ((N.mul M.inv).opens p) :=
    -- The components of a section are regular on their charts.
    ((σ p.2).prop.left.left p.1).mono inf_le_left
  have h_sec : (N.mul M.inv).IsSection fun p : D.dualTorsion × D.dualTorsion ↦ (σ p.2).val p.1 := by
    refine ⟨h_reg, fun p p' R x hp hp' ↦ h_sep.pointFn_ext ((h_reg p).mono (by order))
      (.mul (regular ..) (h_reg p')) ?_ R x (by simp_all)⟩
    -- At the points `e z` both sides are computed from `hσ_val` and the coordinates of `N`, `M`.
    simp +contextual [h_lifts .., hσ_val, (h_pull hM).hasFieldCoords .., field]
  obtain ⟨G, hG, hG_val⟩ := hu.exists_theta_of_isSection hM h_sec (hu.holomorphicAt hN)
    fun l hl z p ↦ by rw [u.atGeneric_add_of_mem l hl z]
  -- `G` has no zero on the image of `F`: where `Y.thetaCoord i z` and `θ (F z) a` are nonzero, the
  -- value of `σ a` is nonzero by `hσ_val` and a multiple of `G (F z)` by `hG_val`.
  have hG_ne (z : V) : G (F z) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : D.dualTorsion, Y.thetaCoord i z ≠ 0 := (h_lifts z).exists_ne_zero
    obtain ⟨a, ha⟩ : ∃ i : D.dualTorsion, (θ ∘ F) z i ≠ 0 :=
      ((h_pull hM).hasFieldCoords z).exists_ne_zero
    -- Both systems of coordinates are units exactly on the same chart `i`.
    have hi' : θ' (F z) i ≠ 0 := by
      obtain ⟨h_lands_iff, -⟩ := h_lifts z i
      obtain ⟨h_lands_iff', -⟩ := (h_pull hu).hasFieldCoords z i
      exact (h_lands_iff'.mp (h_lands_iff.mpr hi.isUnit)).ne_zero
    intro h_zero
    apply ha
    simpa [h_zero, hσ_val, hF, hi, q] using hG_val i a (F z) hi'
  -- The form `B' - B'` of `G` is zero, so `G` is constant on lines through `0`; its functional
  -- equation at `0` then forces the multiplier `χ' l / χ l` to be `1`.
  have hG_const : G l = G 0 := by
    simpa using
      (hu.isAppellHumbert.add hM.isAppellHumbert.neg).apply_smul_of_nonpos hG l (by simp) 1
  have hG_zero : G 0 ≠ 0 := by simpa using hG_ne 0
  obtain ⟨-, hG_shift⟩ : Differentiable ℂ G ∧ ∀ l ∈ u.lattice, ∀ z : W,
      G (z + l) = (χ' * χ⁻¹) l * Complex.exp ((B' + -B') l z + (B' + -B') l l / 2) * G z := hG
  simpa [hG_const, hG_zero, hM.isAppellHumbert.ne_zero hl, field, eq_comm] using hG_shift l hl 0

/-- Let `A` be an abelian scheme over `ℂ`, smooth of relative dimension `d`, embedded in projective
space by `N` whose class satisfies the parallelogram law. Let the homomorphism `e : V → A(ℂ)` have
dense image in `A` (with `A` reduced), kill `Y.periodLattice` and carry `Y.thetaCoord` as
homogeneous coordinates. Then there is a uniformisation `u` of `A` by `V` with (a) theta coordinates
`Y.thetaCoord` of type `(Y.automorphyForm, Y.multiplier)`, (b) map `e` and kernel `Y.periodLattice`;
and (c) `d = New.Variety.abelianDim E D.Index`, which is `|D.Index|` times the number of infinite
places of `E`. -/
lemma ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily
    {A : Over (Spec (CommRingCat.of ℂ))}
    {N : LineBundle A.left D.dualTorsion} [IsAbelianScheme A] (d : ℕ)
    (h_smooth : SmoothOfRelativeDimension d A.hom) (hN : IsProjEmbedding N A.hom)
    (h_par : N.picClass.ParallelogramLaw)
    (e : V →+ ComplexPoint A) (h_sep : IsSeparatingFamily (atGeneric e))
    (h_lifts : ∀ z : V, N.IsHomogeneousCoords (e z).left fun i : D.dualTorsion ↦ Y.thetaCoord i z)
    (h_kill : ∀ l ∈ Y.periodLattice, e l = 0) :
    ∃ u : Uniformisation A V,
      HasThetaCoords u.lattice (atGeneric u.expMap) N Y.automorphyForm Y.multiplier
        (flip Y.thetaCoord) ∧
      u.expMap = e ∧
      u.lattice = Y.periodLattice ∧
      d = abelianDim E D.Index := by
  -- Take any uniformisation `u` of `A`, with theta coordinates of type `(B', χ')`, and the linear
  -- lift `F` of `e`. It pulls the Riemann form of `B'` back to that of `Y.automorphyForm`. The main
  -- step shows that a vector dual to `F Y.periodLattice` is dual to all of `u.lattice`; it follows
  -- that `F` is bijective and that `Y.periodLattice` is the kernel of `e = u.expMap ∘ F`, so `e` is
  -- itself a uniformisation.
  obtain ⟨u⟩ : Nonempty (Uniformisation A (Fin d → ℂ)) := hN.nonempty_uniformisation h_smooth
  have hY : HasThetaCoords Y.periodLattice (atGeneric e) N Y.automorphyForm Y.multiplier
    (flip Y.thetaCoord) :=
    .mk hN.isLinearSystem Y.isAppellHumbert_periodLattice Y.thetaCoord_mem_thetaSpace h_lifts
  obtain ⟨B', χ', θ', hu, h_pos⟩ := u.appell_humbert hN h_par
  obtain ⟨F, hF⟩ := u.universal e (hY.holomorphicAt hN 0)
  -- Along `e`, `N` now has two systems of theta coordinates; so their Riemann forms agree
  -- (`h_riem`), and so do their multipliers on `Y.periodLattice` (`hχ'`).
  have hF_mem : ∀ l ∈ Y.periodLattice, F l ∈ u.lattice := fun l hl ↦ by
    rw [u.eq_zero_iff, hF, h_kill l hl]
  have h_pull : HasThetaCoords Y.periodLattice (atGeneric e) N (B'.pullForm F) (χ' ∘ F) (θ' ∘ F) :=
    hu.pull F (f := 𝟙 _) (fun z ↦ congrArg CommaMorphism.left (hF z)) hF_mem
  -- `N ⊗ N⁻¹` has a frame, as the class of `N` is equal to itself.
  obtain ⟨w, h_frame⟩ := picClass_eq_iff.mp (rfl : N.picClass = N.picClass)
  obtain ⟨h_riem, hχ', -⟩ := h_pull.riemannForm_eq_of_isFrame hY h_frame (hY.holomorphicAt hN)
    fun l hl ↦ atGeneric_add_of_map_eq_zero e (h_kill l hl)
  -- Main step: the translate of `N` by `u.expMap b` has multiplier `χ' l * B'.riemannPhase l b`, so
  -- by `multiplier_eq_of_pullback` a vector dual to `F Y.periodLattice` is dual to `u.lattice`.
  have h_dual (b : Fin d → ℂ) (hb : ∀ l ∈ Y.periodLattice, B'.riemannPhase (F l) b = 1)
      (l : Fin d → ℂ) (hl : l ∈ u.lattice) : B'.riemannPhase l b = 1 := by
    simpa [hu.isAppellHumbert.ne_zero hl] using
      Y.multiplier_eq_of_pullback hN h_sep hY h_kill hu hF h_riem
        (hu.pull_translate (u.atGeneric_add b)) (by aesop) l hl
  -- `F` is bijective: with `T b = B'.riemannForm (F ·) b`, the map `T ∘ F` is bijective since the
  -- pulled-back form is nondegenerate, and `T` is injective: the real subspace `ker T` pairs
  -- integrally, hence trivially, with `u.lattice`, which spans, and `B'.riemannForm` is
  -- nondegenerate.
  let T : (Fin d → ℂ) →ₗ[ℝ] V →ₗ[ℝ] ℝ := (B'.riemannForm ∘ₗ F.toLinearMap.restrictScalars ℝ).flip
  have h_nondeg : (RealComplexForm.riemannForm (B'.pullForm F)).Nondegenerate := by
    simpa only [h_riem] using Y.isPosRiemann.nondegenerate (L := Y.periodLattice)
  have hTF : Function.Bijective (T ∘ F) := (BilinForm.toDual _ h_nondeg.flip).bijective
  have hT : Function.Injective T := by
    rw [← ker_eq_bot, eq_bot_iff, ← h_pos.nondegenerate.flip.ker_eq_bot]
    refine le_ker_iff_comp_subtype_eq_zero.mpr
      (flip_inj (ext_on (IsZLattice.span_top (L := u.lattice)) fun l hl ↦ ?_))
    refine eq_zero_of_forall_fourierChar_eq_one _ fun ⟨b, hb⟩ ↦ ?_
    have hb_dual : ∀ l ∈ Y.periodLattice, B'.riemannPhase (F l) b = 1 := by
      simp_all [T, LinearMap.ext_iff]
    exact h_dual b hb_dual l hl
  let F_equiv : V ≃ₗ[ℂ] (Fin d → ℂ) := .ofBijective F.toLinearMap (.of_comp_left hTF hT)
  have he : ⇑e = u.expMap ∘ F_equiv := (funext hF).symm
  -- If `e z = 0` then `F z ∈ u.lattice` pairs integrally with `F y` for `y` in the dual of
  -- `Y.periodLattice`; so `z` pairs integrally with that dual, and `z ∈ Y.periodLattice`.
  have h_ker (z : V) (hz : e z = 0) : z ∈ Y.periodLattice := by
    have hFz_mem : F z ∈ u.lattice := by rw [u.eq_zero_iff, hF, hz]
    refine Y.isPosRiemann.isDualFamily.mem_of_forall_eq_one z fun y ↦ ?_
    have h_dual_y : ∀ l ∈ Y.periodLattice, B'.riemannPhase (F l) (F y) = 1 := fun l hl ↦ by
      simpa [← h_riem, riemannForm_pullForm] using (Y.isPosRiemann.isDualFamily.periodic y).2 l hl 0
    rw [← h_riem]
    exact h_dual (F y) h_dual_y (F z) hFz_mem
  -- Immersivity and the universal property pass from `u.expMap` to `e` along the isomorphism `F`.
  have h_imm (z v : V) (hv : IsFirstOrderConst (atGeneric e) z v) : v = 0 := by
    obtain ⟨h_hol, h_only_zero⟩ := u.immersive (F z)
    rw [he] at hv
    have h_Fv : IsFirstOrderConst (atGeneric u.expMap) (F z) (F v) :=
      (isJet_comp_iff F.hasFDerivAt h_hol).mp hv
    exact F_equiv.ker.le (h_only_zero (F v) h_Fv)
  refine ⟨{ expMap := e
            lattice := Y.periodLattice
            surjective := by simpa only [he] using u.surjective.comp F_equiv.surjective
            eq_zero_iff := fun z ↦ ⟨h_kill z, h_ker z⟩
            immersive := fun z ↦ ⟨hY.holomorphicAt hN z, h_imm z⟩
            universal := fun γ hγ ↦ ?_ }, hY, rfl, rfl,
    by simp [← Y.isPeriodMap.finrank_eq_abelianDim, F_equiv.finrank_eq]⟩
  obtain ⟨F', hF'⟩ := u.universal γ hγ
  refine ⟨F_equiv.symm.toContinuousLinearEquiv ∘L F', fun w ↦ ?_⟩
  simp [he, hF']

end New

namespace New.ThetaObject.TorusModel

open CategoryTheory Complex LinearMap Submodule NumberField LineBundle Variety ThetaTori Set
  AlgebraicGeometry Polynomial AddChar IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {y : ThetaObject X (Spec ⟨O⟩)}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  {Y : PeriodMap D g ℓ V} (m : y.TorusModel Y)

/-! ### The full structure of a model -/

/-- The map `π` of a model `m` sends (E ⊗ ℝ)ⁿ to the sections of `y.groupScheme` over `O`. It is the
period map `Q` followed by the uniformisation. -/
noncomputable def π (w : RealVectors E D.Index) :
    MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme :=
  m.uniformisation.expMap (Y.realEquiv w)

/-- A ring homomorphism `φ : O → ℂ` acts on roots of unity through a unit of Ẑ. Here `ψf E` is the
standard additive character of the finite adeles of `E`, whose values are roots of unity. There is
a unit `ε` of Ẑ such that each value `ψf E t` is the image of some `c ∈ O` with
`φ c = ψf E (t ε)`. -/
lemma exists_unit_on_roots_of_unity (φ : O →+* ℂ) :
    ∃ ε : (Ô ℚ)ˣ, ∀ t : 𝔸f E, ∃ c : O,
      algebraMap O ℂ c = ψf E t ∧ φ c = ψf E (t * finAdeleIncl ℚ E ε) := by
  -- Roots of unity are integral, so they lie in `O`: `ζ z` is the preimage of `z`.
  have h_lift (z : ℂ) (hz : IsOfFinOrder z) : ∃ c : O, algebraMap O ℂ c = z :=
    isIntegral_iff (R := O).mp
      ((IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.mpr hz)).tower_top
  choose! ζ hζ using h_lift
  -- The sets `C t` of pairs `(ε, ε')` with `φ (ζ (ψf E t)) = ψf E (t ε)` and
  -- `ψf E (t ε ε') = ψf E t` are closed; by compactness of `Ẑ × Ẑ` it is enough to treat finitely
  -- many `t` at a time.
  let ι : 𝔸f ℚ →+* 𝔸f E := finAdeleIncl ℚ E
  let C (t : 𝔸f E) : Set (𝔸f ℚ × 𝔸f ℚ) :=
    {p : 𝔸f ℚ × 𝔸f ℚ |
      φ (ζ (ψf E t)) = ψf E (t * ι p.fst) ∧ ψf E (t * ι (p.fst * p.snd)) = ψf E t}
  have hC_closed (t : 𝔸f E) : IsClosed (C t) := by
    apply (isClosed_eq _ (.subtype_val _)).and (isClosed_eq ..) <;> fun_prop
  have h_fin (U : Finset (𝔸f E)) : ((Ô ℚ : Set _) ×ˢ (Ô ℚ : Set _) ∩ ⋂ t ∈ U, C t).Nonempty := by
    -- All `ψf E t`, `t ∈ U`, are `N`-th roots of unity.
    obtain ⟨N, hN, hU⟩ := exists_forall_mul_mem_Ô fun t : U ↦ (t : 𝔸f E)
    have hN_ne : NeZero N := ⟨hN⟩
    have h_inj : Function.Injective (algebraMap O ℂ) := IsFractionRing.injective O ℂ
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω N := ⟨_, isPrimitiveRoot_exp N hN⟩
    have hω_alg : algebraMap O ℂ (ζ ω) = ω := hζ ω (hω.isOfFinOrder hN)
    have hζω : IsPrimitiveRoot (ζ ω) N := .of_map_of_injective (by rwa [hω_alg]) h_inj
    -- `φ (ζ ω)` is a root of the cyclotomic polynomial, so it and `ω` are powers of each other.
    have hφω : IsPrimitiveRoot (φ (ζ ω)) N := by
      rw [← isRoot_cyclotomic_iff, ← map_cyclotomic N φ]
      exact Polynomial.IsRoot.map φ (hζω.isRoot_cyclotomic hN.pos)
    obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hφω.pow_eq_one
    obtain ⟨l, -, hl⟩ := hφω.eq_pow_of_pow_eq_one hω.pow_eq_one
    refine ⟨(k, l), by simp, Set.mem_biInter fun t ht ↦ ?_⟩
    have ht_alg : algebraMap O ℂ (ζ (ψf E t)) = ψf E t := hζ _ (isOfFinOrder_ψf t)
    have ht_pow : ζ (ψf E t) ^ N = 1 := by
      apply h_inj
      simp [ht_alg, ← Circle.coe_pow, ← map_nsmul_eq_pow, ψf_eq_one_of_mem (hU ⟨t, ht⟩)]
    -- So `ζ (ψf E t)` is a power of `ζ ω`: `φ` acts on it as the `k`-th power, undone by `l`.
    obtain ⟨a, -, ha⟩ := hζω.eq_pow_of_pow_eq_one ht_pow
    have h_act : φ (ζ (ψf E t)) = ψf E t ^ k := by grind [pow_right_comm]
    have h_undo : ((ψf E t : ℂ) ^ k) ^ l = ψf E t := by grind [pow_right_comm]
    -- Without the flag, `simp` turns the `•` of `← nsmul_eq_mul'` back into a product.
    simpa [C, ι, Circle.ext_iff, -nsmul_eq_mul, ← nsmul_eq_mul', map_nsmul_eq_pow] using
      And.intro h_act h_undo
  obtain ⟨⟨ε, ε'⟩, ⟨hε, hε'⟩, h_mem⟩ :=
    (isCompact_Ô.prod isCompact_Ô).inter_iInter_nonempty C hC_closed h_fin
  rw [Set.mem_iInter] at h_mem
  -- `ψf` separates finite adeles, so `ε * ε' = 1`.
  have h_unit : ε * ε' = 1 :=
    adeleMap_injective (algebraMap _ E) (eq_of_forall_ψf_mul_eq fun t ↦ by
      simpa [ι] using (h_mem t).right)
  exact ⟨.mkOfMulEqOne ⟨ε, hε⟩ ⟨ε', hε'⟩ (Subtype.ext h_unit), fun t ↦
    ⟨ζ (ψf E t), hζ (ψf E t) (isOfFinOrder_ψf t), (h_mem t).left⟩⟩

/-- Two rational vectors `a`, `b` give the same point of `y.groupScheme` (the images of their
periods under the uniformisation of the model `m`) exactly when their torsion classes g⁻¹a and g⁻¹b
in (𝔸_f / Ô)ⁿ agree. -/
lemma expMap_periodPoint_eq_iff (a b : D.Index → E) :
    m.uniformisation.expMap (Y.periodPoint a) = m.uniformisation.expMap (Y.periodPoint b) ↔
      Variety.frameTorsionClass g a = Variety.frameTorsionClass g b := by
  simpa [← m.lattice_eq, sub_eq_zero] using Y.sub_mem_periodLattice_iff (y := a) (z := b)

/-- The full structure of a model: the class of g⁻¹a in (𝔸_f / Ô)ⁿ, for a in Eⁿ, is sent to the
torsion section `expMap (Q (toRealVectors a))`, computed at the chosen rational lift `ratLift g` of
the class. -/
noncomputable def fullStructure : y.FullLevelStructure where
  torsionPoint :=
    { toFun x := m.uniformisation.expMap (Y.periodPoint (ratLift g x))
      map_add' := by simp [m.expMap_periodPoint_eq_iff, ← map_add, map_add (frameTorsionClass g)]
      map_smul' := by simp [← equivariant, ← toRealVectors_smul, m.expMap_periodPoint_eq_iff] }
  injective _ := by simp [m.expMap_periodPoint_eq_iff]
  levelPoints_eq := m.level_eq
  weil_pairing ι := by
    -- The frame `g` scales the form by a unit `a`, and `ι` acts on roots of unity through `ε`.
    obtain ⟨a, ha⟩ := Y.isFrameFor
    obtain ⟨ε, hε⟩ := exists_unit_on_roots_of_unity (E := E) ι
    refine ⟨a * ε, fun k s t hs ht ↦ ?_⟩
    obtain ⟨c, hc, hιc⟩ := hε (finAdeleIncl ℚ E a * (k * xiForm D.ξ s t))
    refine ⟨c, by simpa [mul_right_comm] using hιc, fun Φ Ψ hΦ hΨ ↦
      (lift_commutator_iff_weil_pairing _ m.hasThetaCoords hΦ hΨ).2 ?_⟩
    -- It remains to see that `c` is `Real.fourierChar` of `polarisationForm` at `s'` and `k • t'`,
    -- where `s'`, `t'` are rational lifts of the classes of `s` and `t`.
    -- `fourierChar_polarisationForm` rewrites this through `ψf`.
    set s' := ratLift g (torsionClass s) with hs'
    set t' := ratLift g (torsionClass t) with ht'
    have h_repr :
        ψf E (finAdeleIncl ℚ E a * xiForm D.ξ (frameCoords g s') (frameCoords g (k • t'))) =
          Real.fourierChar (polarisationForm D Y.formMatrix (toRealVectors s')
            (toRealVectors (k • t'))) :=
      (fourierChar_polarisationForm ha s' (k • t')).symm
    -- Up to the main term, the form pairs integral vectors, on which `ψf` is trivial
    -- (`D.mem_dualTorsion`).
    have h_form (ξ : E) (v : D.Index → E) (w : D.Index → 𝔸f E) :
        xiForm ξ (frameCoords g v) (k • w) =
          k * xiForm ξ s t + xiForm ξ (k • s) (w - t) + xiForm ξ (frameCoords g v - s) (k • w) := by
      simp [star_trivial, xiForm, -nsmul_eq_mul]
      grind
    simpa [hc, hs, ht, hs', ht', h_form, mul_add, map_add_eq_mul, (ψf_unit_mul_eq_one_iff _).2,
      (D.mem_dualTorsion _).1, Y.riemannForm_eq, -nsmul_eq_mul, ← frameTorsionClass_apply,
      Circle.ext_iff] using h_repr

/-- The torsion point of a class under `New.ThetaObject.TorusModel.fullStructure` is the section at
the period of its chosen rational lift `ratLift g`. -/
private lemma fullStructure_torsionPoint_apply (s : AdelicTorsion E D.Index) :
    m.fullStructure.torsionPoint s = m.uniformisation.expMap (Y.periodPoint (ratLift g s)) :=
  rfl

/-- `New.ThetaObject.TorusModel.fullStructure` sends the class of g⁻¹z to the section at the period
of z for every z in Eⁿ, not only for the chosen representative of the class. -/
lemma torsionPoint_frameTorsionClass (z : D.Index → E) :
    m.fullStructure.torsionPoint (Variety.frameTorsionClass g z) =
      m.uniformisation.expMap (Y.periodPoint z) := by
  rw [fullStructure_torsionPoint_apply, m.expMap_periodPoint_eq_iff, frameTorsionClass_ratLift]

/-! ### The dual lattice and the multiplier of a model -/

/-- The order of `D.dualTorsion` kills the lattice dual to `m.uniformisation.lattice` (for the
Riemann form) modulo `m.uniformisation.lattice`. -/
lemma card_nsmul_mem_of_mem_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice),
      Nat.card D.dualTorsion • b ∈ m.uniformisation.lattice := by
  -- The dual lattice consists of the periods of the vectors `w` whose class lies in
  -- `D.dualTorsion`.
  rw [m.lattice_eq, Y.dualLattice_periodLattice]
  exact fun b hb ↦ Y.card_nsmul_mem_periodLattice hb

/-- Let `S` be the `O`-span of the coordinates of `y.lineBundle` and `b` a vector of the lattice
dual to `m.uniformisation.lattice` for the Riemann form. Then the translation by the section
`m.uniformisation.expMap b` has a lift `Φ` to the sections of `y.lineBundle` with `Φ S ⊆ S`. -/
lemma exists_isTranslationLift_of_mem_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice), ∃ Φ :
      Module.End O ↥(y.lineBundle.H0 O),
      IsTranslationLift y.lineBundle (m.uniformisation.expMap b) Φ ∧
      span O (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) ∈ Φ.invtSubmodule := by
  -- The dual lattice consists of the periods of the vectors `w` whose class lies in
  -- `D.dualTorsion`.
  rw [m.lattice_eq, Y.dualLattice_periodLattice]
  rintro _ ⟨w, hw, rfl⟩
  -- The theta structure lifts translation by the level point of that class; the lift permutes
  -- the coordinates up to scalars, the cocycle chosen inside the theta structure.
  obtain ⟨Φ, h_lift, h_coord⟩ := y.isThetaStructure.theta_law 1 ⟨frameTorsionClass g w, hw⟩
  have h_point :
      y.levelPoints (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion
        ⟨frameTorsionClass g w, hw⟩) =
        m.uniformisation.expMap (Y.periodPoint w) :=
    (m.fullStructure.levelPoints_eq _).trans (m.torsionPoint_frameTorsionClass w)
  refine ⟨Φ, by simpa [← h_point] using h_lift, span_le.mpr ?_⟩
  simp [h_coord, range_subset_iff, smul_mem, mem_span_of_mem]

/-- Let `S` be the `O`-span of the coordinates of `y.lineBundle` and `b` a vector of the lattice
dual to `m.uniformisation.lattice` for the Riemann form. Then `|D.dualTorsion| • b` lies in
`m.uniformisation.lattice`, and the translation by the section `m.uniformisation.expMap b` has a
lift `Φ` to the sections of `y.lineBundle` with `Φ S ⊆ S`. -/
lemma exists_isTranslationLift_of_dualLattice :
    ∀ b ∈ Y.automorphyForm.dualLattice (L := m.uniformisation.lattice),
      Nat.card D.dualTorsion • b ∈ m.uniformisation.lattice ∧
      ∃ Φ : Module.End O ↥(y.lineBundle.H0 O),
        IsTranslationLift y.lineBundle (m.uniformisation.expMap b) Φ ∧
        span O (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) ∈ Φ.invtSubmodule :=
  fun b hb ↦
    ⟨m.card_nsmul_mem_of_mem_dualLattice b hb, m.exists_isTranslationLift_of_mem_dualLattice b hb⟩

/-- Let `m` model the object `y` on the torus of the polarised period map `Y`. On the period lattice
`m.uniformisation.lattice`, the multiplier `m.χ` of the theta coordinates is χ(l) = exp(πi·e(βl,
l)). Here e is the Riemann form of B = `Y.automorphyForm`, and β = `D.β` ∈ `𝓞 E` acts on V through
`Y.intAction`, the action of `𝓞 E` transported through the period map. -/
lemma multiplier_eq_canonicalMultiplier (l : V) (hl : l ∈ m.uniformisation.lattice) :
    m.χ l = canonicalMultiplier Y.automorphyForm (Y.intAction D.β) l := by
  -- The bundles `N ⊗ N ⊗ β^* N` and `(β + 1)^* N` are isomorphic (the class law `y.hasClassLaws.2`
  -- at the identity of `y.groupScheme`), so their multipliers agree: `χ(l)² χ(βl) = χ(l + βl)`. The
  -- cocycle rule expands the right side as `χ(l) χ(βl) exp(πi e(βl, l))`; cancel `χ(l) χ(βl)`.
  let F : 𝓞 E →+* V →L[ℂ] V := Y.intAction
  have hF (c : 𝓞 E) : ∀ l ∈ m.uniformisation.lattice, F c l ∈ m.uniformisation.lattice := by
    simpa [m.lattice_eq] using Y.intAction_mem_periodLattice c
  -- `F c` lifts the action of `c` on `y.groupScheme`, read at the generic point.
  have h_generic (c : 𝓞 E) (v : V) :
      atGeneric m.uniformisation.expMap (F c v) =
        atGeneric m.uniformisation.expMap v ≫ (c • 𝟙 y.groupScheme).left := by
    simp [F, PeriodMap.intAction, m.equivariant, atGeneric, ← Over.comp_left]
  have h_pull (c : 𝓞 E) : HasThetaCoords m.uniformisation.lattice
    (atGeneric m.uniformisation.expMap)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) (Y.automorphyForm.pullForm (F c)) (m.χ ∘ F c)
        (m.θ ∘ F c) :=
    m.hasThetaCoords.pull (F c) (h_generic c) (hF c)
  have h_cls :
      ((y.lineBundle.mul y.lineBundle).mul
          (y.lineBundle.pull (D.β • 𝟙 y.groupScheme).left)).picClass =
        (y.lineBundle.pull ((D.β + 1) • 𝟙 y.groupScheme).left).picClass := by
    -- `using!`, because the class law is stated with `Pic.atPoint`, a pullback by definition,
    -- and unfolding it leaves the terms at `0` that `atPoint_zero` would remove.
    simpa [Pic.pairing, add_smul, eq_sub_iff_add_eq] using! y.hasClassLaws.2 0 (𝟙 _)
  -- Isomorphic bundles with theta coordinates have the same multiplier on the lattice.
  obtain ⟨-, h_mult_on_L, -⟩ :=
    ((m.hasThetaCoords.mul m.hasThetaCoords).mul (h_pull _)).riemannForm_eq_of_isFrame (h_pull _)
      (picClass_eq_iff.mp h_cls).choose_spec m.uniformisation.holomorphicAt
      m.uniformisation.atGeneric_add_of_mem
  have h_mult : m.χ l * m.χ l * m.χ (F D.β l) = m.χ (F (D.β + 1) l) := h_mult_on_L l hl
  have h_add : m.χ (F (D.β + 1) l) = m.χ l * m.χ (F D.β l) * canonicalMultiplier Y.automorphyForm
    (F D.β) l := by
    simpa [F, add_comm l, canonicalMultiplier] using
      m.hasThetaCoords.isAppellHumbert.semicharacter l hl _ (hF D.β l hl)
  have h_ne : m.χ l * m.χ (F D.β l) ≠ 0 :=
    mul_ne_zero (m.hasThetaCoords.isAppellHumbert.ne_zero hl)
      (m.hasThetaCoords.isAppellHumbert.ne_zero (hF D.β l hl))
  have h_eq :
      m.χ l * m.χ (F D.β l) * m.χ l =
        m.χ l * m.χ (F D.β l) * canonicalMultiplier Y.automorphyForm (F D.β) l := by
    rw [← h_add, ← h_mult]
    ring
  exact mul_left_cancel₀ h_ne h_eq

end New.ThetaObject.TorusModel

/-!
## Homomorphisms of modelled objects and rational matrices

Objects `x`, `x'` over a valuation ring `O` with fraction field `ℂ` are modelled on the tori of
`(g, ℓ)` and `(g', ℓ')`, with `g`, `g'` adelic frames and `ℓ`, `ℓ'` complex matrices.
-/

namespace New.ThetaObject.TorusModel

open CategoryTheory AlgebraicGeometry NumberField Matrix Category LineBundle ThetaTori Variety
  LinearMap Function

variable {E : Type} [Field E] [CMBase E]
  {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {D : PEL E} {g g' : GL D.Index (𝔸f E)} {ℓ ℓ' : Matrix D.Index D.Index ℂ} {Z : Scheme}
  {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O]
  {x x' : ThetaObject X (Spec ⟨O⟩)} {Y : PeriodMap D g ℓ V} {Y' : PeriodMap D g' ℓ' V'}

/-- If `ψ` carries `m.π w` to `m'.π (z w)` for all `w`, then it carries the torsion point of the
class of `y` in (𝔸_f / Ô)ⁿ to the torsion point of the class of `g'⁻¹ z g y` (with `toFinGL z` the
image of `z` over 𝔸_f), for every finite adelic vector `y`. -/
lemma torsionPoint_comp (m : x.TorusModel Y) (m' : x'.TorusModel Y') {z : GL D.Index E}
    {ψ : x.groupScheme ⟶ x'.groupScheme}
    (h_periods : ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z.val w))
    (y : D.Index → 𝔸f E) :
    m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass ((g'⁻¹ * toFinGL z * g).val *ᵥ y)) := by
  -- Both sides are locally constant in `y`, so the set of good `y` is closed; by `h_periods` it
  -- contains the dense range of `frameCoords g`.
  refine denseRange_frameCoords (g := g).induction_on y ⟨?_⟩ fun w ↦ ?_
  · have h_cont : Continuous fun x : D.Index → 𝔸f E ↦ (g'⁻¹ * toFinGL z * g).val *ᵥ x := by
      fun_prop
    exact IsLocallyConstant.comp₂ isOpen_preimage_torsionClass
      (IsLocallyConstant.comp_continuous isOpen_preimage_torsionClass h_cont)
      (fun t t' ↦ m.fullStructure.torsionPoint t ≫ ψ = m'.fullStructure.torsionPoint t')
      {p | ¬ p}
  · simpa [← torsionPoint_frameTorsionClass, frameTorsionClass_apply, frameCoords,
      LinearMap.compLeft, comp_def, RingHom.map_mulVec, π] using h_periods (toRealVectors w)

/-- Let `x`, `x'` be objects over `O` with torus models `m`, `m'` on the polarised period maps `Y`
(frame `g`, matrix `ℓ`) and `Y'` (frame `g'`, matrix `ℓ'`), with period maps `m.π`, `m'.π` from
`(E ⊗ ℝ)ⁿ`. Let `ψ : x.groupScheme ⟶ x'.groupScheme` be an `𝓞 E`-linear homomorphism that pulls the
Picard class of `x'.lineBundle` back to `μ ≠ 0` times that of `x.lineBundle`. Then `ψ` comes from
some `z ∈ GL_n(E)`: (a) `m.π w ≫ ψ = m'.π (z·w)` for all `w`; (b) with `Y.formMatrix` the matrix of
the form β of `Y` (not the element `D.β` of `𝓞 E`), `μ` times the polarisation form of
`Y.formMatrix` is the polarisation form of `zᴴ Y'.formMatrix z`; (c) `z ℓ z⁻¹ = ℓ'` (conjugation
through `Φ v₀`). -/
lemma exists_matrix_of_hom (m : x.TorusModel Y) (m' : x'.TorusModel Y')
    (ψ : x.groupScheme ⟶ x'.groupScheme) [hψ : IsLinear ψ] {μ : ℕ} (hμ : μ ≠ 0)
    (hψ_cls : x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass) :
    ∃ z : GL D.Index E,
      -- (a) `ψ` acts on periods by `z`
      (∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z w)) ∧
      -- (b) `z` pulls the form of `Y'` back to `μ` times the form of `Y`
      (∀ y w : RealVectors E D.Index,
        μ * polarisationForm D Y.formMatrix y w = polarisationForm D (z.valᴴ * Y'.formMatrix * z) y
          w) ∧
      -- (c) `z` carries `ℓ` to `ℓ'`
      ratConj z ℓ = ℓ' := by
  -- `ψ` lifts to a complex linear map `F` of the universal covers. `F` keeps rational points and
  -- commutes with `𝓞 E`, so it is given by a matrix `z` over `E`; the theta data give the forms.
  obtain ⟨F, hF : ∀ w : V, m'.uniformisation.expMap (F w) = m.uniformisation.expMap w ≫ ψ⟩ :=
    m'.uniformisation.universal ((IsAddMonHom.addMonoidHom ψ _).comp _)
      ((m.uniformisation.immersive 0).1.comp_hom _)
  -- Isomorphic bundles with theta coordinates have the same Riemann form
  -- (`riemannForm_eq_of_isFrame`); here `x.lineBundle ^ μ` and `ψ^* x'.lineBundle`.
  have hF_mem : ∀ l ∈ m.uniformisation.lattice, F l ∈ m'.uniformisation.lattice := by simp_all
  have h_cls : (x.lineBundle.pow μ).picClass = (x'.lineBundle.pull ψ.left).picClass := by
    simp [← Pic.pull_picClass, hψ_cls]
  have h_generic (w : V) :
      atGeneric m'.uniformisation.expMap (F w) = atGeneric m.uniformisation.expMap w ≫ ψ.left := by
    simp [atGeneric, hF, ← Over.comp_left]
  obtain ⟨_, h_frame⟩ := picClass_eq_iff.mp h_cls
  obtain ⟨h_riem, -⟩ :
      RealComplexForm.riemannForm (μ • Y.automorphyForm) = RealComplexForm.riemannForm
        (Y'.automorphyForm.pullForm F) ∧ _ :=
    (m.hasThetaCoords.pow μ).riemannForm_eq_of_isFrame (m'.hasThetaCoords.pull F h_generic hF_mem)
      h_frame m.uniformisation.holomorphicAt m.uniformisation.atGeneric_add_of_mem
  -- A rational point maps to a torsion point of `x'`, which is again a rational point.
  have h_rat (y : D.Index → E) :
      ∃ y', toRealVectors y' = Y'.realEquiv.symm (F (Y.realEquiv (toRealVectors y))) := by
    obtain ⟨k, hk, hky⟩ := exists_nsmul_adelicTorsion_eq_zero (frameTorsionClass g y)
    have h_ker : k • F (Y.realEquiv (toRealVectors y)) ∈ Y'.latticeOver ⊥ := by
      simp [← m'.lattice_eq, ← torsionPoint_frameTorsionClass, ← nsmul_comp,
        ← map_nsmul m.fullStructure.torsionPoint, hky, hF]
    obtain ⟨y', -, hy'⟩ := (Y'.nsmul_mem_latticeOver hk).mp h_ker
    exact ⟨y', Y'.realEquiv.eq_symm_apply.mpr hy'⟩
  choose f hf using h_rat
  have h_lin (c : 𝓞 E) (w : RealVectors E D.Index) :
      F (Y.realEquiv (cmEmbedding (algebraMap (𝓞 E) E c) • w)) =
        Y'.realEquiv (cmEmbedding (algebraMap (𝓞 E) E c) • Y'.realEquiv.symm
          (F (Y.realEquiv w))) := by
    have h_comp : F ∘L Y.intAction c = Y'.intAction c ∘L F :=
      m'.uniformisation.linear_ext (by simp [equivariant, hF, PeriodMap.intAction])
    simpa [PeriodMap.intAction] using DFunLike.congr_fun h_comp (Y.realEquiv w)
  -- `f` is `𝓞 E`-linear, hence `E`-linear; rational points are dense, so its matrix gives `F`.
  obtain ⟨z, hz⟩ : ∃ z : Matrix D.Index D.Index E, ∀ w,
    F (Y.realEquiv w) = Y'.realEquiv (realVecAction z w) := by
    let f₀ : (D.Index → E) →ₗ[𝓞 E] D.Index → E :=
      { toFun := f
        map_add' := by simp [hf, ← toRealVectors_injective.eq_iff]
        map_smul' := by simp [hf, h_lin, ← toRealVectors_injective.eq_iff] }
    refine ⟨toMatrix' (f₀.extendScalarsOfIsLocalization (nonZeroDivisors (𝓞 E)) E),
      denseRange_toRealVectors.eq fun y ↦ ?_⟩
    simp [f₀, hf, realVecAction_toRealVectors]
  -- `z` is invertible because it pulls a form back to the nondegenerate form of
  -- `μ • Y.automorphyForm`.
  have hz_inj : Injective z.mulVec := by
    intro a b hab
    obtain ⟨h_left_nondeg, -⟩ : (RealComplexForm.riemannForm
      (Y'.automorphyForm.pullForm F)).Nondegenerate := by
      simpa only [← h_riem] using (Y.isPosRiemann.nsmul hμ).nondegenerate (L := Y.periodLattice)
    -- `F (Y.realEquiv (a - b)) = 0` pairs to zero with everything.
    have h_pair_zero (v : V) :
        RealComplexForm.riemannForm (Y'.automorphyForm.pullForm F)
          (Y.realEquiv (toRealVectors a) - Y.realEquiv (toRealVectors b)) v = 0 := by
      simp [hz, hab, riemannForm_pullForm]
    exact toRealVectors_injective (Y.realEquiv.injective
      (sub_eq_zero.mp (h_left_nondeg _ h_pair_zero)))
  lift z to GL D.Index E using mulVec_injective_iff_isUnit.mp hz_inj
  -- `z` conjugates `ℓ` to `ℓ'` as `F` is complex linear.
  have h_periods (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w) := by
    simp [← hF, hz, π]
  refine ⟨z, h_periods, ?_, Y.isPeriodMap.ratConj_eq Y'.isPeriodMap F hz⟩
  -- (b) is `h_riem` read through `Y.riemannForm_eq` and `Y'.riemannForm_eq`.
  intro y w
  calc
    _ = RealComplexForm.riemannForm (μ • Y.automorphyForm) (Y.realEquiv y) (Y.realEquiv w) := by
      simp [Y.riemannForm_eq]
    _ = RealComplexForm.riemannForm (Y'.automorphyForm.pullForm F) (Y.realEquiv y)
      (Y.realEquiv w) := by rw [h_riem]
    _ = _ := by
      rw [riemannForm_pullForm, hz, hz, Y'.riemannForm_eq]
      -- `↓`: the map of the product `zᴴ β' z` is split before `simp` distributes it entrywise.
      simp [polarisationForm, ↓map_conjTranspose_mul_mul, dotProduct_mulVec, star_mulVec]

/-- Objects with models have the same map from `𝓞 E`: after the injective map `O → ℂ`, both are
the embedding `Φ v₀`. -/
lemma baseHom_eq_baseHom (m : x.TorusModel Y) (m' : x'.TorusModel Y') :
    x'.baseHom = x.baseHom :=
  RingHom.ext fun c ↦ IsFractionRing.injective O ℂ (by rw [m'.baseHom_eq, m.baseHom_eq])

/-- `ψ` is an `𝓞 E`-linear isogeny from `x` to `x'` of multiplier `μ` that acts on torsion by
the adelic matrix `k` and on periods by the rational matrix `z`. -/
structure IsIsogenyOfMatrix (m : x.TorusModel Y) (m' : x'.TorusModel Y') (z : GL D.Index E)
    (k : GL D.Index (𝔸f E)) (μ : ℕ) (ψ : x.groupScheme ⟶ x'.groupScheme) : Prop where
  /-- `ψ` is an isogeny. -/
  isIsogeny : IsIsogeny ψ
  /-- `ψ` commutes with the action of `𝓞 E`. -/
  isLinear : IsLinear ψ
  /-- `ψ` pulls the class of `x'.lineBundle` back to `μ` times that of `x.lineBundle`. -/
  pull_picClass : x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass
  /-- `ψ` sends the torsion point of the class of `y` to that of `k y`. -/
  torsionPoint_comp (y : D.Index → 𝔸f E) :
    m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y))
  /-- `ψ` sends `m.π w` to `m'.π (z w)`. -/
  π_comp (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w)

/-- Let `x`, `x'` be objects over `O` with torus models `m`, `m'` on the polarised period maps `Y`
(frame `g`, matrix `ℓ`) and `Y'` (frame `g'`, matrix `ℓ'`). Let `z ∈ GL_n(E)` satisfy `z ℓ z⁻¹ = ℓ'`
(conjugation through `Φ v₀`), and let `k = g'⁻¹ z g` have entries in `Ô E` (the integral finite
adeles of `E`) with `IsScalarFrame k⁻¹ μ`, i.e. `μ > 0` and `μ (k⁻¹)ᴴ k⁻¹ = ε·1` for a unit `ε` of
`Ẑ`. Then some `ψ : x.groupScheme ⟶ x'.groupScheme` is an `𝓞 E`-linear isogeny from `x` to `x'` of
multiplier `μ`, acting by `k` on torsion and by `z` on periods. -/
lemma exists_isIsogenyOfMatrix (z : GL D.Index E) (hz : ratConj z ℓ = ℓ')
    (m : x.TorusModel Y) (m' : x'.TorusModel Y') {k : GL D.Index (𝔸f E)} {μ : ℕ}
    (hk : g'⁻¹ * toFinGL z * g = k) (hk_int : ∀ i j : D.Index, k i j ∈ Ô E)
    (hμ : IsScalarFrame k⁻¹ μ) :
    ∃ ψ : x.groupScheme ⟶ x'.groupScheme, IsIsogenyOfMatrix m m' z k μ ψ := by
  -- `z` defines a complex linear map `F` of the universal covers that respects the lattices and
  -- multiplies the type of the theta functions by `μ`; `exists_hom_of_hasThetaCoords` makes it a
  -- homomorphism `ψ`.
  subst hk
  have hQ : Function.Surjective Y.realEquiv := Y.realEquiv.surjective
  -- `F` is complex linear because `z` carries `ℓ` to `ℓ'`.
  have h_conj : z.map (Φ v₀) * ℓ = ℓ' * z.map (Φ v₀) := (z.map _).mul_inv_eq_iff_eq_mul.mp hz
  let F : V →L[ℂ] V' :=
    { Y.realEquiv.arrowCongr Y'.realEquiv (realVecAction z.val).toContinuousLinearMap with
      map_smul' a := by
        -- `↓`: the quantifier is moved to `Y.realEquiv` before `simp_all` rewrites under it;
        -- without it the goal is left with a spurious disjunction.
        simp_all [↓hQ.forall, ← Y'.realEquiv.symm.injective.eq_iff, smul_eq_re_smul_add_im_smul a,
          ← PeriodMap.isPeriodMap _ _, funext_iff, mulVec_add, mulVec_smul] }
  -- `F` maps lattice to lattice because `g'⁻¹ z g` is integral.
  have h_lat : ∀ l ∈ m.uniformisation.lattice, F l ∈ m'.uniformisation.lattice := by
    simpa [lattice_eq, F, frameLattice, mem_classLattice] using fun P ↦
      realVecAction_mem_frameLattice hk_int (P := P)
  -- `z` pulls the form `Y'.formMatrix` back to `μ • Y.formMatrix`, by positivity and `hμ`
  -- (`conjTranspose_mul_mul_eq_smul`).
  have hF_Q (w : RealVectors E D.Index) :
    F (Y.realEquiv w) = Y'.realEquiv (realVecAction z.val w) := by simp [F]
  have h_riem :
      RealComplexForm.riemannForm (Y'.automorphyForm.pullForm F) = RealComplexForm.riemannForm
        (μ • Y.automorphyForm) := by
    -- At `Y.realEquiv y`, `Y.realEquiv w` the left side is the polarisation form of `Y'.formMatrix`
    -- at `z y`, `z w`.
    refine LinearMap.ext₂ (hQ.forall.mpr fun y ↦ hQ.forall.mpr fun w ↦ ?_)
    rw [riemannForm_pullForm, hF_Q, hF_Q, Y'.riemannForm_eq]
    -- The sums over the infinite places after `conjTranspose_mul_mul_eq_smul` are matched by
    -- `grind`.
    simp [PeriodMap.riemannForm_eq, ← map_conjTranspose_mul_mul, vecMul_smul, map_smul',
      Finset.mul_sum, Y.isSignedFrameFor.conjTranspose_mul_mul_eq_smul Y'.isSignedFrameFor hμ,
        polarisationForm,
      dotProduct_mulVec, star_mulVec]
    grind
  -- Both multipliers are canonical, `χ l = exp (π i e(β l, l))` with `e` the Riemann form and
  -- `β = D.β`, so `h_riem` compares them.
  have h_char : ∀ l ∈ m.uniformisation.lattice, (m'.χ ∘ F) l = (m.χ ^ μ) l := by
    simp_all [multiplier_eq_canonicalMultiplier, canonicalMultiplier, mul_left_comm, hQ.forall, F,
      ← Complex.exp_nat_mul, ← mulVec_smul, ext_iff₂, riemannForm_pullForm, PeriodMap.intAction]
  -- Pull the theta coordinates of `x'` back along `F`.
  have h_pull :
      HasThetaCoords m.uniformisation.lattice (fun v : V ↦ atGeneric m'.uniformisation.expMap (F v))
        (x'.lineBundle.pull (𝟙 x'.groupScheme.left)) (Y'.automorphyForm.pullForm F) (m'.χ ∘ F)
          (m'.θ ∘ F) :=
    m'.hasThetaCoords.pull F (fun _ ↦ .symm (comp_id _)) h_lat
  -- Corrected by an exponential factor, they are theta coordinates of `x'.lineBundle` of type
  -- `(μ • Y.automorphyForm, m.χ ^ μ)`.
  obtain ⟨θ₀, h_coords⟩ : ∃ θ₀ : V → D.dualTorsion → ℂ, HasThetaCoords m.uniformisation.lattice
      (atGeneric (m'.uniformisation.expMap.comp F.toAddMonoidHom)) x'.lineBundle
        (μ • Y.automorphyForm) (m.χ ^ μ)
      θ₀ :=
    have h_AH : IsAppellHumbert (L := m.uniformisation.lattice) (μ • Y.automorphyForm) (m.χ ^ μ) :=
      m.hasThetaCoords.isAppellHumbert.nsmul μ
    ⟨_, h_pull.isLinearSystem, h_AH,
      fun i ↦ h_pull.isAppellHumbert.exp_mul_mem_thetaSpace h_AH h_riem h_char
        (h_pull.mem_thetaSpace i),
      fun w ↦ (m'.hasThetaCoords.hasFieldCoords (F w)).smul (by simp)⟩
  -- `F` sends the lattice of `m` into that of `m'`, which the uniformisation of `x'` kills.
  have h_kill : ∀ l ∈ m.uniformisation.lattice, m'.uniformisation.expMap (F l) = 0 :=
    fun l hl ↦ (m'.uniformisation.eq_zero_iff (F l)).mp (h_lat l hl)
  -- Translations by the dual lattice lift to `x.lineBundle`, so the theta coordinates give `ψ`.
  obtain ⟨ψ, h_add, hψ, h_cls⟩ :
      ∃ ψ : x.groupScheme ⟶ x'.groupScheme,
        IsAdditive ψ ∧
        (∀ v : V, m.uniformisation.expMap v ≫ ψ = m'.uniformisation.expMap (F v)) ∧
        x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass :=
    exists_hom_of_hasThetaCoords _ m.hasThetaCoords h_kill x.isThetaStructure.isUnit_card
      (by grind [exists_isTranslationLift_of_dualLattice]) x'.isProjEmbedding
      x.isProjEmbedding x.hasClassLaws.1 x'.hasClassLaws.1 h_coords
  have hψ_π (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w) := by simp [F, hψ, π]
  -- The image of `ψ` contains the dense set of sections of `x'`.
  have h_surj : AlgebraicGeometry.Surjective ψ.left :=
    (isSeparatingFamily_atGeneric_of_surjective m'.uniformisation.surjective).2.surjective _
      (atGeneric m.π ∘ realVecAction z⁻¹ ∘ Y'.realEquiv.symm)
      (by simp [atGeneric, ← Over.comp_left, F, hψ, π])
  have h_isog : IsIsogeny ψ := isIsogeny_of_locallyQuasiFinite ψ
    (locallyQuasiFinite_of_pull_picClass x.isProjEmbedding (Nat.cast_pos.mp hμ.left).ne' h_cls)
    h_surj
  -- Linearity is tested on the dense set of sections of `x`.
  have h_lin : IsLinear ψ := by
    refine ⟨fun c ↦ (isSeparatingFamily_atGeneric_of_surjective
      (m.uniformisation.surjective.comp hQ)).hom_ext ?_⟩
    simp [← assoc (m.uniformisation.expMap _), ← equivariant, F, hψ]
  exact ⟨ψ, h_isog, h_lin, h_cls, m.torsionPoint_comp m' hψ_π, hψ_π⟩

/-- Let `z ∈ GL_n(E)` satisfy `z ℓ z⁻¹ = ℓ'` (`hz`), and let `k = g'⁻¹ z g` have integral entries
with `IsScalarFrame k⁻¹ μ` (μ > 0 and `k⁻¹` is a frame for the scalar matrix μ). Then `x` and `x'`
have the same map from `𝓞 E`, and there is an `𝓞 E`-linear isogeny `ψ` that pulls the class of
`x'.lineBundle` back to `μ` times that of `x.lineBundle` and satisfies `ψ π = π' z`. It sends the
torsion point of the class of `y` to that of `k y`, for every finite adelic vector `y`. -/
lemma exists_isogeny (z : GL D.Index E) (hz : ratConj z ℓ = ℓ') (m : x.TorusModel Y)
    (m' : x'.TorusModel Y') {k : GL D.Index (𝔸f E)} {μ : ℕ} (hk : g'⁻¹ * toFinGL z * g = k)
    (hk_int : ∀ i j : D.Index, k i j ∈ Ô E) (hμ : IsScalarFrame k⁻¹ μ) :
    x'.baseHom = x.baseHom ∧
    ∃ ψ : x.groupScheme ⟶ x'.groupScheme,
      IsIsogeny ψ ∧ IsLinear ψ ∧
      -- (a) the multiplier is `μ`
      x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass ∧
      -- (b) `ψ` acts on torsion by `k`
      (∀ y : D.Index → 𝔸f E,
        m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
          m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y))) ∧
      -- (c) `ψ` acts on periods by `z`
      ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z w) := by
  obtain ⟨ψ, hψ⟩ := exists_isIsogenyOfMatrix z hz m m' hk hk_int hμ
  exact ⟨baseHom_eq_baseHom m m', ψ, hψ.isIsogeny, hψ.isLinear, hψ.pull_picClass,
    hψ.torsionPoint_comp, hψ.π_comp⟩

end New.ThetaObject.TorusModel

end GrhPort3

-- Lib.Shimura.IntegralModel.UniversalFamily
section GrhPort4

/-!
# The universal family: models along arcs, rigid fibres and points of linear data

This file studies the universal abelian scheme 𝒜 → S of PEL data D and describes its complex points
by linear algebra. Over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction field `ℂ`), a
description of the generic fibre as a complex torus (`New.ThetaObject.TorusModel`) is also a
description of the object over `O`. The geometric fibres of such a modelled object are rigid
(`New.ThetaObject.HasSpanningCoords`): on each of their pull-backs to a noetherian local ring `B`,
global functions come from the base (`New.HasConstFunctions`), and the coordinates span the sections
of the line bundle `N` of the object over `B`. A linear datum a = (x, ℓ, P)
(`New.Variety.ModuliPoint`) consists of an adelic frame x, a reflection ℓ of ℂⁿ (1 on a line, −1 on
a complement), and vectors P_i.

## Main definitions and results

* `New.Variety.UniversalFamily`: the universal object, with the standing hypotheses.
* `New.ThetaFamily.IsPointOf`, `New.Variety.UniversalFamily.datumPoint`: the point of a fibre power
  of 𝒜 given by a fibre modelled on a, its non-zero 𝔪-torsion points and the images of the P_i.
* `New.ThetaFamily.IsPointOf.eq_iff`, `New.Variety.UniversalFamily.datumPoint_eq_iff`: two such
  points are equal exactly when the data are isomorphic (`New.Variety.ModuliPoint.IsLevelIso`) at
  level K(𝔑) ∩ K(𝔪), where K is the principal level `New.Variety.levelGU` and 𝔑 the level of D. Here
  a ≅ b via z in GL_n(E) means: b.x⁻¹ z a.x lies in the level group, z conjugates a's reflection to
  b's, and z P_i − b.P_i lies in the lattice of b.x.
* `New.Variety.UniversalFamily.GraphClosure`: the closure of the graph of finitely many translations
  a ↦ a·(g_j, 1).
* `New.Variety.UniversalFamily.smooth_and_isDenseFamily_and_exists_comp_eq_act`: at level 1 the
  fibre power is smooth over R, and the points of linear data are dense in it.

Notions from other files:
* `New.ThetaObject`: an object of the family X over a scheme T: a morphism from T to the base of X;
  `x.IsPullbackAlong f y` means x = f ≫ y, the pull-back of y along f.
* `New.Variety.ModuliPoint.act`: a·(g, α) = (x g, ℓ, α_i P_i) for a = (x, ℓ, P), an adelic
  similitude g and integers α_i of E.
* `New.ThetaObject.TorusModel.π`: for a model m, the map from (E ⊗ ℝ)ⁿ to the sections of the
  object; `m.fullStructure.torsionPoint` labels the torsion sections by `New.AdelicTorsion`.
* `New.Variety.NonzeroTorsion`: for a non-zero element 𝔪 of O_E, the set of non-zero elements of
  (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ killed by 𝔪.

## Relation to the literature

Known result: the sections of an ample line bundle on an abelian variety are spanned by theta
functions. Here it is stated for the coordinates of an object with a torus model, on the pull-backs
of its geometric fibres to noetherian local rings (`hasSpanningCoords_of_specMap_comp_eq`). Spanning
of the sections is proved by reduction from the complex numbers rather than by Riemann–Roch, and the
only consequence drawn is that a map of such objects respecting the pairing and the level points
lies over the family, which gives the criterion for equal points (`IsPointOf.eq_iff`). Source: D.
Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W. Shin,
Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).

See also `Lib.Shimura.ArcExtension` and `Lib.Shimura.IntegralModel.TowerExistence`.
-/

noncomputable section

/-! ## Models of the generic fibre as models along the arc -/

section ModelAlongArc

open CategoryTheory AlgebraicGeometry New.ValuativeArc
open scoped CategoryTheory.MonoidalCategory

/-- Let `O` be a valuation ring with fraction field `ℂ`, `y` an object over `O` and `x` its
pull-back `h_pull` to the generic point. A model `m` of `x` on the period map `Y` (an isomorphism
`Y.realEquiv` of `(E ⊗ ℝ)ⁿ` with `V` and a Hermitian form `Y.automorphyForm`) gives a model `m'` of
`y` on `Y` whose sections `m'.π w` restrict to `m.π w` followed by the map of `h_pull`. A case of
the extension of homomorphisms and line bundles of abelian schemes from the generic fibre. -/
lemma New.ThetaObject.TorusModel.exists_torusModel_of_isPullbackAlong {E V : Type} [Field E]
    [CMBase E]
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {O : Type}
    {X : ThetaFamily D Z τ} [CommRing O] [ValuativeArc O]
    {y : ThetaObject X (Spec (CommRingCat.of O))} {x : ThetaObject X (Spec (CommRingCat.of ℂ))}
    {Y : ThetaTori.PeriodMap D g ℓ V} (m : x.TorusModel Y)
    (h_pull : x.IsPullbackAlong (genericPt (O := O)) y) :
    ∃ m' : y.TorusModel Y, ∀ w : Variety.RealVectors E D.Index,
      genericPt ≫ (m'.π w).left = (m.π w).left ≫ h_pull.schemeMap.left := by
  -- By the valuative criterion, restriction to the generic point is an isomorphism `j` from the
  -- sections of `y.groupScheme` over `O` to those of `x.groupScheme` over `ℂ`. The uniformisation
  -- of `x` is carried along `j⁻¹`; the lattice, the theta coordinates and the rest stay the same.
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) ≃ₗ[NumberField.RingOfIntegers E]
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
    LinearEquiv.ofBijective h_pull.isGroupBaseChange.pullSection
      (h_pull.isGroupBaseChange.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  have hj (s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :
      (j s).left ≫ h_pull.schemeMap.left = genericPt ≫ s.left :=
    h_pull.isGroupBaseChange.pullSection_comp s
  let e : V →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :=
    j.symm.toAddMonoidHom.comp m.uniformisation.expMap
  -- on complex points, `e` is the old uniformisation followed by the map of `h_pull`
  have h_atGeneric_e :
      atGeneric e = fun w : V ↦ atGeneric m.uniformisation.expMap w ≫ h_pull.schemeMap.left := by
    funext w
    have h_comp : (m.uniformisation.expMap w).left ≫ h_pull.schemeMap.left =
        genericPt ≫ (e w).left := by simp [← hj, e]
    exact h_comp.symm
  -- the universal property: restrict `γ` to the generic fibre and use that of `m.uniformisation`
  have h_universal {W : Type} [FinComplexSpace W]
      (γ : W →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
      (hγ : HolomorphicAt (atGeneric γ) 0) : ∃ F : W →L[ℂ] V, ∀ z : W, e (F z) = γ z := by
    -- analytic coordinates `q` of `γ` are also coordinates of its restriction to the generic fibre
    obtain ⟨q, hq_analytic, hq_coords⟩ :=
      hγ.exists_isHomogeneousCoords y.isProjEmbedding.isLinearSystem
    have hq_coords_x : ∀ᶠ w : W in nhds 0,
        x.lineBundle.IsHomogeneousCoords (atGeneric (j.toAddMonoidHom.comp γ) w) (q w) := by
      filter_upwards [hq_coords] with w hw
      rw [h_pull.lineBundle_eq_pull, LineBundle.IsHomogeneousCoords.pull_iff]
      change y.lineBundle.IsHomogeneousCoords ((j (γ w)).left ≫ h_pull.schemeMap.left) (q w)
      rwa [hj]
    obtain ⟨F, hF⟩ : ∃ F : W →L[ℂ] V, ∀ z : W, m.uniformisation.expMap (F z) = j (γ z) :=
      m.uniformisation.universal (j.toAddMonoidHom.comp γ)
        (.of_isHomogeneousCoords x.isProjEmbedding hq_analytic hq_coords_x fun _ ↦ Over.w _)
    exact ⟨F, fun z ↦ by simp [e, hF]⟩
  let u : Uniformisation y.groupScheme V :=
    { m.uniformisation with
      expMap := e
      surjective := j.symm.surjective.comp m.uniformisation.surjective
      eq_zero_iff := by simp [e, Uniformisation.eq_zero_iff]
      immersive z := by
        rw [h_atGeneric_e]
        exact m.uniformisation.isHolomorphicImmersionAt_of_isPullback
          h_pull.isGroupBaseChange.isPullback z
      universal := h_universal }
  have h_spec : x.IsPullbackAlong (specMap (algebraMap O ℂ)) y := by
    rwa [← ValuativeArc.genericPt_eq]
  -- `x.lineBundle` is the pull-back of `y.lineBundle` along `h_pull.schemeMap`, so the theta
  -- coordinates are unchanged
  have h_theta : HasThetaCoords m.uniformisation.lattice (atGeneric e) y.lineBundle Y.automorphyForm
    m.χ m.θ :=
    { m.hasThetaCoords with
      isLinearSystem := y.isProjEmbedding.isLinearSystem
      hasFieldCoords := fun z ↦ by
        rw [h_atGeneric_e, ← LineBundle.IsHomogeneousCoords.pull_iff, ← h_pull.lineBundle_eq_pull]
        exact m.hasThetaCoords.hasFieldCoords z }
  refine ⟨{ m with
    baseHom_eq c := by simp [← m.baseHom_eq c, IsPullbackAlong.baseHom_eq_comp h_spec]
    uniformisation := u
    hasThetaCoords := h_theta
    equivariant := by simp [u, e, m.equivariant]
    level_eq l := ?_ }, fun w ↦ congrFun h_atGeneric_e (Y.realEquiv w)⟩
  -- the level points of `x` are the pull-backs of those of `y`
  have h_level : j (y.levelPoints l) = m.uniformisation.expMap (Y.torsionLift l) :=
    (h_pull.levelPoints_eq_pullSection l).symm.trans (m.level_eq l)
  exact j.eq_symm_apply.mpr h_level

end ModelAlongArc

/-!
## Rigidity of the geometric fibres of a modelled object

The idea: Serre's theorem `New.Variety.eventually_span_coordSection` gives the sections of
`[c]^* N ≅ N ^ (c ^ 2)` for large `c`, and the trace over the `c`-torsion brings them down to `N`.
-/

section RigidFibres

open CategoryTheory AlgebraicGeometry Submodule New Variety LineBundle Set Nat IsLocalRing Spec
open scoped CategoryTheory.MonoidalCategory

variable {E O W : Type} [Field E] [CMBase E] [CommRing O] [ValuativeArc O] [FinComplexSpace W]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {y : ThetaObject X (Spec (CommRingCat.of O))}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {Y : ThetaTori.PeriodMap D g ℓ W}
  {B : Type} [CommRing B] {x : ThetaObject X (Spec (CommRingCat.of B))}
  {b : CommRingCat.of O ⟶ CommRingCat.of B}

/-- Let `v z = expMap (z / c)` for a model `a` and `c ≠ 0`. Then multiplication by `c` sends the
complex point of `v z` to that of `expMap z`. -/
private lemma atGeneric_comp_nsmul (a : y.TorusModel Y) {c : ℕ} (hc0 : c ≠ 0)
    (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z)) (z : W) :
    atGeneric v z ≫ (c • 𝟙 y.groupScheme).left = atGeneric a.uniformisation.expMap z := by
  have hv : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  simp [atGeneric, ← hv, ← Over.comp_left, comp_nsmul]

/-- Let `a` model `y` over `O` on a complex torus (uniformisation `expMap : W → y.groupScheme` with
lattice `L`, theta coordinates `a.θ z i` indexed by `i : D.dualTorsion`), `c ≠ 0` and
`v z = expMap (z / c)`. A section `ω` of `[c]^* N`, `N = y.lineBundle`, whose values along `v` are
`L`-periodic is a theta function along `v`: `ω_i (v z) = f z / θ_i z` where `θ_i z ≠ 0`, for a theta
function `f` for the Hermitian form `Y.automorphyForm` of the period map and the multiplier
`a.χ`. -/
lemma New.ThetaObject.TorusModel.exists_mem_thetaSpace_of_periodic (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (h_per : ∀ l ∈ a.uniformisation.lattice, ∀ (z : W) (i : D.dualTorsion),
      ω.val i (CommRingCat.of ℂ) (atGeneric v (z + l)) =
        ω.val i (CommRingCat.of ℂ) (atGeneric v z)) :
    ∃ f ∈ Y.automorphyForm.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (atGeneric v z) = f z / a.θ z i := by
  -- Along `v` the bundle `[c]^* N` has the theta coordinates that `N` has along `expMap`.
  have hθv : HasThetaCoords a.uniformisation.lattice (atGeneric v)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) Y.automorphyForm a.χ a.θ :=
    a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun l hl ↦ hl
  have hv_hol (z : W) : HolomorphicAt (atGeneric v) z := by
    rw [funext hv_eq]
    exact (a.uniformisation.holomorphicAt _).comp (by fun_prop)
  have hω_sec : ((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).mul
      (((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pow 0).inv)).IsSection
        fun q : D.dualTorsion × (Fin 0 → D.dualTorsion) ↦ ω.val q.fst := by
    simpa [IsSection, LineBundle.pow, inf_of_le_left] using ω.prop.left
  -- Compare `[c]^* N` with its power `0`, the trivial bundle with the coordinate `1`: the
  -- theta function of `ω` relative to it is `f`, and `simpa` removes the trivial factor.
  simpa using hθv.exists_theta_of_isSection (hθv.pow 0) hω_sec hv_hol
    fun l hl z q ↦ h_per l hl z q.fst

/-- In the setting of `New.ThetaObject.TorusModel.exists_mem_thetaSpace_of_periodic`, let `ω` be
given by `f` along `v`, that is, `ω_i (v z) = f z / θ_i z` where `θ_i z ≠ 0`. If a section `w` of
`N` is given by `β • f` along `expMap`, for some `β` in `O`, then its pull-back along multiplication
by `c` is `β • ω`: the two agree at the points `v z`, which are dense. -/
lemma New.ThetaObject.TorusModel.pullSections_eq_smul_of_theta (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    {f : W → ℂ} (hωf : ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (atGeneric v z) = f z / a.θ z i)
    (w : y.lineBundle.H0 O) (β : O)
    (hw : ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      w.val i (CommRingCat.of ℂ) (atGeneric a.uniformisation.expMap z) =
        algebraMap O ℂ β * f z / a.θ z i) :
    (pullSections (RingHom.id O) (by simp) rfl :
      y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) w = β • ω := by
  -- Along `v` the bundle `[c]^* N` has the theta coordinates that `N` has along `expMap`.
  have hθv : HasThetaCoords a.uniformisation.lattice (atGeneric v)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) Y.automorphyForm a.χ a.θ :=
    a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun l hl ↦ hl
  have hv_surj : Function.Surjective v := by
    rw [funext hv_eq]
    exact a.uniformisation.surjective.comp (MulAction.surjective₀ (by simpa using hc0))
  -- compare the two sides at the dense points `atGeneric v z` that land in the chart `i`
  have h_dense : IsSeparatingFamily (atGeneric v) :=
    isSeparatingFamily_atGeneric_of_surjective hv_surj
  refine H0_ext fun {i} h_reg h_reg' ↦ h_dense.pointFn_ext h_reg h_reg' fun z hz_lands ↦ ?_
  have hθ_ne : a.θ z i ≠ 0 := ((hθv.hasFieldCoords z i).left.mp hz_lands).ne_zero
  calc (pullSections (RingHom.id O) (by simp) rfl w :
          (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O).val i (.of ℂ) (atGeneric v z)
      = w.val i (CommRingCat.of ℂ) (atGeneric a.uniformisation.expMap z) := by
        simp [atGeneric_comp_nsmul a hc0 v hv_eq]
    _ = algebraMap O ℂ β * (f z / a.θ z i) := by rw [hw i z hθ_ne, mul_div_assoc]
    _ = algebraMap O ℂ β * ω.val i (CommRingCat.of ℂ) (atGeneric v z) := by rw [hωf i z hθ_ne]
    _ = (β • ω).val i (CommRingCat.of ℂ) (atGeneric v z) := by
        simp [H0_smul, atGeneric, ValuativeArc.genericPt_eq]

/-- Let `O` be a valuation ring with fraction field `ℂ` (`ValuativeArc`), and `a` a model of `y`
over `O` on a complex torus (uniformisation `expMap` with lattice `L`, line bundle
`N = y.lineBundle`). Let `c ≠ 0`, `v z = expMap (z / c)`, and `Λ` the pull-back of sections along
multiplication `[c]`. A section `ω` of `[c]^* N` whose components `ω_i`, `i : D.dualTorsion`,
evaluated at the generic ℂ-points `v z` are `L`-periodic in `z` lies in the image under `Λ` of the
`O`-span of the coordinate sections of `N`. -/
lemma New.ThetaObject.TorusModel.mem_map_span_of_periodic {E O W : Type} [Field E] [CMBase E]
    [CommRing O] [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {X : ThetaFamily D Z τ}
    {y : ThetaObject X (Spec (CommRingCat.of O))} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} {Y : ThetaTori.PeriodMap D g ℓ W} (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (h_per : ∀ l ∈ a.uniformisation.lattice, ∀ (z : W) (i : D.dualTorsion),
      ω.val i (CommRingCat.of ℂ) (atGeneric v (z + l)) =
        ω.val i (CommRingCat.of ℂ) (atGeneric v z)) :
    ω ∈ Submodule.map (pullSections (RingHom.id O) (by simp) rfl :
      y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
        (span O (range (coordSection y.isProjEmbedding.isLinearSystem))) := by
  -- Suppose not. The periodic section `ω` is a theta function `f` along `v`, and for some `γ ≠ 0`
  -- the theta function `γ • f` comes from a section `w` of the span. As `O` is a valuation ring,
  -- `γ` or `γ⁻¹` is some `β` in `O`. If `γ = β`, then `Λ w = β • ω` by density, so `β` is no unit
  -- of `O`; if `γ⁻¹ = β`, then `Λ (β • w) = ω`. Either case is absurd.
  set Λ : y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O :=
    pullSections (RingHom.id O) (by simp) rfl
  by_contra hω
  have hv (z : W) : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  obtain ⟨f, hf, hωf⟩ : ∃ f ∈ Y.automorphyForm.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 → ω.val i (.of ℂ) (atGeneric v z) = f z / a.θ z
        i :=
    a.exists_mem_thetaSpace_of_periodic hc0 v hv_eq ω h_per
  -- A section `w` of the span whose theta function is `β • f` has `Λ w = β • ω`
  -- (`pullSections_eq_smul_of_theta`), so `β` is no unit.
  have h_nonunit (w : span O (range (coordSection a.hasThetaCoords.isLinearSystem))) (β : O)
      (h_eq : Λ w = β • ω) : ¬IsUnit β := fun hβ ↦
    hω ((smul_mem_iff_of_isUnit _ hβ).mp ⟨w, w.prop, h_eq⟩)
  -- `f ≠ 0`: otherwise `0` has the theta function `1 • f`
  have hf0 : f ≠ 0 := fun hf_zero ↦ h_nonunit 0 1
    (a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf 0 1 (by simp [hf_zero])) isUnit_one
  -- By `exists_sections_of_translation_stable`, some `γ • f` comes from a `w` in the span of the
  -- coordinates that vanishes on no orbit of a field-valued point under the dual lattice.
  -- (`hw`: `w` has the theta function `γ • f`; `h_orbit`: it vanishes on no such orbit)
  obtain ⟨γ, hγ, w, hw, h_orbit⟩ := exists_sections_of_translation_stable a.uniformisation
    a.hasThetaCoords y.isThetaStructure.isUnit_card
    (fun b hb ↦ (a.exists_isTranslationLift_of_dualLattice b hb).left)
    (fun b hb ↦ (a.exists_isTranslationLift_of_dualLattice b hb).right)
    (fun j ↦ subset_span ⟨j, rfl⟩) (f := fun _ : Unit ↦ f) (fun _ ↦ hf) () hf0
  -- The valuation ring `O` contains `γ` or `γ⁻¹`.
  obtain ⟨β, hβ⟩ | ⟨β, hβ⟩ : IsLocalization.IsInteger O γ ∨ IsLocalization.IsInteger O γ⁻¹ :=
    ValuationRing.isInteger_or_isInteger O γ
  · -- `γ = β` lies in the maximal ideal, so `w` vanishes at the reductions of all the `expMap z`,
    -- in particular on the orbit of the reduction of `expMap 0`.
    have hw_β (i : D.dualTorsion) (z : W) (hz : a.θ z i ≠ 0) :
        (w () : y.lineBundle.H0 O).val i (.of ℂ) (atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ β * f z / a.θ z i := by rw [hw () i z hz, hβ]
    have h_eq : Λ (w ()) = β • ω :=
      a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf (w ()) β hw_β
    obtain ⟨b, -, _j, i, h_ne⟩ := h_orbit _ (specMap (residue O) ≫ (a.uniformisation.expMap 0).left)
    refine h_ne ?_
    -- the translate of the reduction of `expMap 0 = 0` by `expMap b` is `[c]` of that of `v b`
    have h_point : (specMap (residue O) ≫ (a.uniformisation.expMap 0).left) ≫
          (translation (a.uniformisation.expMap b)).left =
        (specMap (residue O) ≫ (v b).left) ≫ (c • 𝟙 y.groupScheme).left := by
      simp [hv, ← Over.comp_left, comp_add, comp_nsmul]
    -- `β` reduces to `0` in the residue field
    have h_smul_zero :
        (β • ω).val i (CommRingCat.of (ResidueField O)) (specMap (residue O) ≫ (v b).left) = 0 := by
      simp [H0_smul, (residue_eq_zero_iff β).mpr (h_nonunit (w ()) β h_eq)]
    rw [h_point, ← h_smul_zero, ← h_eq]
    simp [Λ]
  · -- `γ⁻¹ = β`: then `β • w` has theta function `1 • f`, so `1` would be no unit.
    have hw_one (i : D.dualTorsion) (z : W) (hz : a.θ z i ≠ 0) :
        (β • w () : y.lineBundle.H0 O).val i (.of ℂ) (atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ 1 * f z / a.θ z i :=
      calc _ = algebraMap O ℂ β * (γ * f z / a.θ z i) := by
            simp [← hw () i z hz, H0_smul, atGeneric, ValuativeArc.genericPt_eq]
        _ = algebraMap O ℂ 1 * f z / a.θ z i := by
            rw [hβ, map_one, one_mul, ← mul_div_assoc, inv_mul_cancel_left₀ hγ]
    exact h_nonunit (β • w ()) 1
      (a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf (β • w ()) 1 hw_one) isUnit_one

/-- Let `a` model `y` over `O` on a complex torus, `c ≠ 0`, `F` an enumeration of the sections
`z` with `c • z = 0`, and `M = [c]^* N` (`N = y.lineBundle`), which `h_transl` identifies with its
pull-backs along the translations by these sections. The trace of a section of `M`, the sum of these
pull-backs, is the pull-back along `[c]` of an `O`-linear combination of the coordinates of `N`. -/
lemma New.ThetaObject.TorusModel.sum_pullSections_translation_mem_map_span
    (a : y.TorusModel Y) {c : ℕ} (hc0 : c ≠ 0) {n : ℕ}
    (F : Fin n ≃ {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0})
    (h_transl : ∀ i : Fin n, y.lineBundle.pull (c • 𝟙 y.groupScheme).left =
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pull (translation (F i).val).left)
    (s : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) :
    (∑ i : Fin n, pullSections (RingHom.id O) (by simp) (h_transl i)) s ∈
      Submodule.map (pullSections (RingHom.id O) (by simp) rfl)
        (span O (range (coordSection y.isProjEmbedding.isLinearSystem))) := by
  -- The trace is periodic along `z ↦ expMap (z / c)`: adding a period `l` there adds the
  -- `c`-torsion section `expMap (l / c)`, which permutes the terms of the sum.
  refine a.mem_map_span_of_periodic hc0 (fun z ↦ a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (fun _ ↦ rfl) _ fun l hl z i ↦ ?_
  have hl_tors : c • a.uniformisation.expMap ((c : ℂ)⁻¹ • l) = 0 := by
    simpa [← cast_smul_eq_nsmul ℂ, hc0, a.uniformisation.eq_zero_iff, ← map_nsmul] using hl
  let shift : Equiv.Perm {t : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • t = 0} :=
    (Equiv.addLeft (a.uniformisation.expMap ((c : ℂ)⁻¹ • l))).subtypeEquiv
      (by simp [smul_add, hl_tors])
  simp only [translation, LinearMap.coe_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
    pullSections_apply_coe]
  refine Fintype.sum_equiv (F.symm.permCongr shift) _ _ fun j ↦ ?_
  simp [atGeneric, add_assoc, shift, comp_add, ← Over.comp_left]

/-- Let `x` over `B` be the pull-back `hx` of `y`, with constant global functions on fibres, `M`
the pull-back of the line bundle along multiplication by `c`, and `Q` a lift of `hx` from sections
of `M` on `y` to those on `x`. If the pulled-back coordinates of `N ^ (c ^ 2)` span over `B`, a
`B`-linear map `T` that sends every `Q s` into a submodule `S` sends every section into `S`. -/
private lemma apply_mem_of_forall_apply_sectionLift_mem (hx : x.IsPullbackAlong (Spec.map b) y)
    (h_cst : HasConstFunctions x.groupScheme.hom) (c : ℕ)
    (h_lin : (y.lineBundle.pow (c ^ 2)).IsLinearSystem)
    (h_span :
      span B (range (coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left))) = ⊤)
    (Q : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O →ₛₗ[b.hom]
      (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B)
    (hQ : IsSectionLift (x.lineBundle.pull (c • 𝟙 x.groupScheme).left)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) hx.schemeMap.left Q)
    (T : (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B →ₗ[B]
      (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B)
    (S : Submodule B ((x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B))
    (hT : ∀ s : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O, T (Q s) ∈ S)
    (s : (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B) : T s ∈ S := by
  -- Compare `M` with `N ^ (c ^ 2)`, which has the same class in `Pic`: by `Φ` over `O`, and back
  -- by `Θ` over `B`.
  have h_class : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).picClass =
      (y.lineBundle.pow (c ^ 2)).picClass.pull (Over.Hom.left (𝟙 y.groupScheme)) := by
    have h_parallelogram : y.lineBundle.picClass.ParallelogramLaw := y.hasClassLaws.1
    rw [Over.id_left, Pic.pull_id, picClass_pow, ← pull_nsmul_eq_sq_smul h_parallelogram c,
      Pic.pull_picClass]
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift (𝟙 y.groupScheme) h_class
  have hQΦ : IsSectionLift (x.lineBundle.pull (c • 𝟙 x.groupScheme).left)
      (y.lineBundle.pow (c ^ 2)) (hx.schemeMap.left ≫ Over.Hom.left (𝟙 y.groupScheme)) (Q ∘ Φ) :=
    hQ.comp hΦ
  obtain ⟨Θ, hΘ⟩ := exists_isSectionLift (𝟙 x.groupScheme)
    (L := x.lineBundle.pull (c • 𝟙 x.groupScheme).left) hQΦ.picClass_eq.symm
  -- Plain base change is `u • Θ ∘ Q ∘ Φ` for some `u`, so the monomials of degree `c ^ 2` on `x`,
  -- which span by `h_span`, lie in the image under `Θ` of the sections that `T` sends into `S`.
  obtain ⟨u, hu⟩ :=
    (isSectionLift_pullSections _ hx.schemeMap.w rfl).exists_eq_smul h_cst (hΘ.comp hQΦ)
  have h_coord_mem (j : Fin (c ^ 2) → D.dualTorsion) :
      coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left) j ∈ map Θ (comap T S) :=
    mem_of_eq_of_mem (hu (coordSection h_lin j))
      (smul_mem _ _ ⟨Q (Φ (coordSection h_lin j)), hT (Φ (coordSection h_lin j)), rfl⟩)
  have h_le : span B (range (coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left))) ≤
      map Θ (comap T S) :=
    span_le.mpr (range_subset_iff.mpr h_coord_mem)
  obtain ⟨t, ht, h_eq⟩ : Θ s ∈ map Θ (comap T S) := h_le (eq_top_iff'.mp h_span (Θ s))
  rwa [← hΘ.injective h_eq]

/-- Let `y` over `O` be modelled by `a` on a complex torus, and let `x` over a local ring `B` be the
pull-back of `y` along `b`, with global functions on `x.groupScheme` constant on fibres. Let `c ≠ 0`
be a unit in `B`, and suppose that the coordinates of the pull-back to `x` of `N ^ (c ^ 2)` span its
sections, where `N` is the line bundle of `y`. Then the coordinates of `x` span its sections over
`B`. -/
lemma New.ThetaObject.TorusModel.span_coordSection_eq_top_of_isPullbackAlong
    (a : y.TorusModel Y) [IsLocalRing B] (hx : x.IsPullbackAlong (Spec.map b) y)
    (h_cst : HasConstFunctions x.groupScheme.hom) {c : ℕ} (hc0 : c ≠ 0) (hc_unit : IsUnit (c : B))
    (h_span : span B (range (coordSection (X := x.groupScheme)
      ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull hx.schemeMap.left))) = ⊤) :
    span B (range (coordSection x.isProjEmbedding.isLinearSystem)) = ⊤ := by
  -- The trace over the `c`-torsion sends the sections of `M x = [c]^* N` into `S x`, the image
  -- under `Λ x` (pull-back along `[c]`) of the span of the coordinates, and multiplies `Λ x σ` by
  -- the unit `c ^ (2 dim W)`; `Q` is the base change of sections from `y` to `x`.
  let M {T : Scheme} (x : ThetaObject X T) : LineBundle x.groupScheme.left D.dualTorsion :=
    x.lineBundle.pull (c • 𝟙 x.groupScheme).left
  let Λ {R : Type} [CommRing R] (x : ThetaObject X (Spec (CommRingCat.of R))) :
      x.lineBundle.H0 R →ₗ[R] (M x).H0 R := pullSections (.id R) (by simp) (refl (M x))
  let S {R : Type} [CommRing R] (x : ThetaObject X (Spec (CommRingCat.of R))) :
      Submodule R ((M x).H0 R) :=
    map (Λ x) (span R (range (coordSection x.isProjEmbedding.isLinearSystem)))
  have hM_pull : M x = (M y).pull hx.schemeMap.left := by
    simp [M, hx.lineBundle_eq_pull, ← pull_comp _, hx.isGroupBaseChange.nsmul_id_comp,
      ← Over.comp_left]
  let Q : (M y).H0 O →ₛₗ[b.hom] (M x).H0 B := pullSections _ hx.schemeMap.w hM_pull
  -- Enumerate the `c`-torsion sections over `O` by `F`. The trace `trace j` is the sum of the
  -- translations by their images under a homomorphism `j`.
  let Tors : Type := {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0}
  have h_card : Nat.card Tors = c ^ (Module.finrank ℂ W * 2) := a.uniformisation.card_torsion hc0
  obtain ⟨F⟩ : Nonempty (Fin (Nat.card Tors) ≃ Tors) :=
    ⟨(equivFinOfCardPos (h_card.trans_ne (pow_ne_zero _ hc0))).symm⟩
  -- `M x` is invariant under translation by the image of a `c`-torsion section.
  have h_transl {R : Type} [CommRing R] {x : ThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ x.groupScheme)) (i : Fin (Nat.card Tors)) :
      M x = (M x).pull (translation (j (F i).val)).left := by
    simp [M, ← pull_comp _, ← comp_nsmul _, (F i).prop, ← Over.comp_left, comp_nsmul, ← map_nsmul]
  let trace {R : Type} [CommRing R] {x : ThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ x.groupScheme)) : (M x).H0 R →ₗ[R] (M x).H0 R :=
    ∑ i, pullSections (.id R) (by simp) (h_transl j i)
  -- Over `O`, a trace lies in `S y`; base change along `hx.schemeMap` maps `S y` into `S x` and
  -- commutes with the trace.
  have h_trace (s : (M y).H0 O) : trace (AddMonoidHom.id _) s ∈ S y :=
    a.sum_pullSections_translation_mem_map_span hc0 F (h_transl (AddMonoidHom.id _)) s
  have hQS : S y ≤ comap Q (S x) := by
    refine (map_span_le ..).mpr (forall_mem_range.mpr fun j ↦
      ⟨coordSection x.isProjEmbedding.isLinearSystem j, subset_span ⟨j, rfl⟩, ?_⟩)
    ext
    simp [Λ, Q, hx.isGroupBaseChange.nsmul_id_comp, coordSection, hx.lineBundle_eq_pull]
  have h_comm (s : (M y).H0 O) :
      trace hx.isGroupBaseChange.pullSection (Q s) = Q (trace (AddMonoidHom.id _) s) := by
    ext
    simp [Q, trace, hx.isGroupBaseChange.translation_comp]
  refine eq_top_iff'.mpr fun σ ↦ ?_
  -- By `h_span` (with `h_cst`, `h_comm`, `hQS`, `h_trace`), every trace over `B` lies in `S x`;
  -- take that of `Λ x σ`.
  obtain ⟨w, hw, hws⟩ : trace hx.isGroupBaseChange.pullSection (Λ x σ) ∈ S x :=
    apply_mem_of_forall_apply_sectionLift_mem hx h_cst c
      (a.hasThetaCoords.pow (c ^ 2)).isLinearSystem h_span Q
      (isSectionLift_pullSections _ hx.schemeMap.w hM_pull) _ (S x)
      (fun s ↦ mem_of_eq_of_mem (h_comm s) (hQS (h_trace s))) (Λ x σ)
  -- `Λ x σ` is invariant under `c`-torsion translations, and `Λ x` is injective because `[c]` is
  -- an isogeny (finite, flat, surjective). Hence `w = c ^ (2 dim W) • σ`, a unit multiple of `σ`.
  have h_isog : IsIsogeny (c • 𝟙 x.groupScheme) :=
    mod_cast x.isIsogeny_smul_id (cast_ne_zero.mpr hc0)
  have hΛ_lift : IsSectionLift (M x) x.lineBundle (c • 𝟙 x.groupScheme).left (Λ x) :=
    isSectionLift_pullSections ..
  have hwσ : w = (c : B) ^ (Module.finrank ℂ W * 2) • σ := by
    refine hΛ_lift.injective (hws.trans ?_)
    ext
    simp [trace, Λ, ← comp_nsmul _, (F _).prop, h_card, ← Over.comp_left, comp_nsmul, ← map_nsmul,
      H0_smul]
  rwa [hwσ, SetLike.mem_coe, smul_mem_iff_of_isUnit _ (hc_unit.pow _)] at hw

/-- Rigidity of geometric fibres: let `O` be a valuation ring with fraction field ℂ, and `a` a model
of the `O`-point `y` on the complex torus of `Y` (a uniformisation of its group scheme compatible
with the `𝓞 E`-action, level points and theta coordinates). The pull-back `x₀` of `y` along
`χ : O →+* k`, `k` algebraically closed, satisfies `HasSpanningCoords`: on its pull-backs to
noetherian local rings, global functions are constant on fibres and the coordinates span the
sections. A case of the spanning of the sections of an ample bundle by theta functions. -/
lemma New.ThetaObject.TorusModel.hasSpanningCoords_of_specMap_comp_eq {E O W : Type} [Field E]
    [CMBase E] [CommRing O] [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {X : ThetaFamily D Z τ}
    {y : ThetaObject X (Spec ⟨O⟩)} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    {Y : ThetaTori.PeriodMap D g ℓ W} (a : y.TorusModel Y) {k : Type}
    [Field k] [IsAlgClosed k] (χ : O →+* k) {x₀ : ThetaObject X (Spec (CommRingCat.of k))}
    (hχ : specMap χ ≫ y = x₀) : x₀.HasSpanningCoords := by
  -- Let `x` over `B` be a pull-back of the fibre `x₀` over `k`. Global functions on `x` are
  -- constant on fibres because `x₀` lives over a field. Take `c` large and non-zero in `k`; by
  -- Serre's theorem the coordinates of `N ^ (c ^ 2)` span on `x`, and the trace over the
  -- `c`-torsion then shows that the coordinates of `N` span.
  intro B inst_ring inst_local inst_noetherian x b hx₀
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : CommRingCat.of k ⟶ CommRingCat.of B, Spec.map ϕ = b := map_surjective b
  have hx : x.IsPullbackAlong (Spec.map (CommRingCat.ofHom χ ≫ ϕ)) y := by
    change Spec.map (CommRingCat.ofHom χ ≫ ϕ) ≫ y = x
    rwa [Spec.map_comp_assoc, hχ]
  have h_cst : HasConstFunctions x.groupScheme.hom :=
    hasConstFunctions_of_isPullback hx₀.isGroupBaseChange.isPullback
  -- Serre's theorem: for `n ≥ m` the monomials of degree `n` in the coordinates span `H⁰(N ^ n)`
  obtain ⟨m, h_serre⟩ :
      ∃ m : ℕ, ∀ n ≥ m, ∀ h : ((x₀.lineBundle.pull hx₀.schemeMap.left).pow n).IsLinearSystem,
        span B (range (coordSection (X := x.groupScheme) h)) = ⊤ :=
    (eventually_span_coordSection x.groupScheme x₀.isProjEmbedding
      hx₀.isGroupBaseChange.isPullback).exists_forall_of_atTop
  -- `m + 1` and `m + 2` differ by `1`, so they are not both zero in `k`
  obtain ⟨c, hmc, hc⟩ : ∃ c > m, (c : k) ≠ 0 := by
    by_cases h_succ : ((m + 1 : ℕ) : k) = 0
    · refine ⟨m + 2, by omega, fun h_two ↦ one_ne_zero (α := k) ?_⟩
      push_cast at h_two h_succ
      linear_combination h_two - h_succ
    · exact ⟨m + 1, by omega, h_succ⟩
  -- the bundle `N ^ (c ^ 2)` of `y`, pulled back to `x`, is the one in Serre's theorem
  have h_pow_eq : (x₀.lineBundle.pull hx₀.schemeMap.left).pow (c ^ 2) =
      (y.lineBundle.pow (c ^ 2)).pull hx.schemeMap.left := by
    rw [← hx₀.lineBundle_eq_pull, hx.lineBundle_pow_eq_pull]
  have h_span : ∀ h : ((y.lineBundle.pow (c ^ 2)).pull hx.schemeMap.left).IsLinearSystem,
      span B (range (coordSection (X := x.groupScheme) h)) = ⊤ := by
    rw [← h_pow_eq]
    exact h_serre (c ^ 2) (by nlinarith)
  -- `c` is a unit in `k`, hence in `B`
  have hc_unit : IsUnit (c : B) := by simpa using hc.isUnit.map ϕ.hom
  exact ⟨h_cst, a.span_coordSection_eq_top_of_isPullbackAlong hx h_cst hmc.ne_zero hc_unit
    (h_span ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull hx.schemeMap.left))⟩

end RigidFibres

/-! ## The universal family, its fibre powers and points of linear data -/

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  Variety ThetaFamily Submodule Matrix ThetaObject Obj Over Fintype nonZeroDivisors TorusModel
  ValuativeArc ThetaTori ModuliPoint Function

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]

/-- A universal object for the PEL data D: a theta family 𝒜 → S with S projective and smooth of
relative dimension n - 1 over R, where n = `card D.Index`, and a dense set of complex points of S
whose fibres are uniformised by tori. The points are indexed by pairs a = (f, b) of an analytic
family of tori f and a parameter b; the uniformisations are holomorphic in b on the domain
`f.domain` of f. -/
structure Variety.UniversalFamily (D : PEL E) (R : Subalgebra (𝓞 E) E) where
  /-- The ring `R` is a Dedekind domain. -/
  isDedekindDomain : IsDedekindDomain R
  /-- The base S, a scheme over Spec R. -/
  base : Over (Spec ⟨R⟩)
  /-- The theta family: an abelian scheme 𝒜 = `family.total` over the base S = `base.left`. -/
  family : ThetaFamily D base.left (base.hom ≫ specMap (algebraMap (𝓞 E) R))
  /-- S is projective over `R`. -/
  hasProjEmbedding : HasProjEmbedding base.hom
  /-- S is smooth over `R` of relative dimension n - 1, where n is `card D.Index`. -/
  smooth : SmoothOfRelativeDimension (card D.Index - 1) base.hom
  /-- The complex point of S attached to a pair (f, b) of an analytic family `f` and a parameter
  `b`. -/
  obj : AnalyticFamily D × BallBase D.Index → (specOver R ℂ ⟶ base)
  /-- The fibre over `obj a` is modelled on the torus of the family `a.1` at the parameter `a.2`. -/
  model (a : AnalyticFamily D × BallBase D.Index) :
    TorusModel (X := family) (obj a).left (a.1.torus a.2).toPeriodMap
  /-- The uniformisations give complex points of 𝒜 that are holomorphic in `(b, z)`, for `b` in the
  domain of the family. -/
  holomorphic (f : AnalyticFamily D) : ∀ b ∈ f.domain, ∀ z : BallFibre E D.Index,
    HolomorphicAt
      (fun q ↦
        atGeneric (model (f, q.1)).uniformisation.expMap q.2 ≫ (toFamily (obj (f, q.1)).left).left)
      (b, z)
  /-- The points `obj a` are dense in S. -/
  dense : IsDenseFamily (obj · |>.left)

attribute [instance] UniversalFamily.hasProjEmbedding

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

/-- Finite products exist in `Over S`: a diagram indexed by the finite discrete category of κ has a
limit. -/
instance {S : Scheme} {F : Discrete κ ⥤ Over S} : HasLimit F := inferInstance

/-! ### Fibre powers and the points of linear data -/

/-- For a finite set κ, the κ-fold fibre power of the abelian scheme `X.total` over its base, as a
scheme over the base. -/
abbrev ThetaFamily.fibrePower (κ : Type) [Finite.{1} κ] : Over Z := ∏ᶜ fun _ : κ ↦ X.total

/-- For i in κ, the i-th projection from the κ-fold fibre power of `X.total` to `X.total`, as a
morphism of underlying schemes. -/
abbrev ThetaFamily.proj (i : κ) : (∏ᶜ fun (_ : κ) ↦ X.total).left ⟶ X.total.left :=
  (Pi.π _ i : X.fibrePower κ ⟶ X.total).left

/-- Let y be an object of the family X over T, and Q i, for i in κ, sections of its group scheme
`y.groupScheme` over T. This is the T-point of the κ-fold fibre power of `X.total` whose i-th factor
is the section Q i followed by the map of y to the family. -/
def ThetaObject.pointOf (y : ThetaObject X T) (Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)) :
    T ⟶ (X.fibrePower κ).left :=
  (Pi.lift fun i ↦ y.isGroupBaseChange.pointEquiv (Q i)).left

/-- Let a = (x, ℓ, P) be a point at infinite level with ν marked vectors, and t an O-point, over the
arc O, of the fibre power of `X.total` with one factor for each non-zero 𝔪-torsion class and one for
each marked vector. `IsPointOf 𝔪 a t` says that t is the point of an object over O that has a torus
model (`TorusModel`) on a period map for the frame x and the reflection ℓ: its factors are the
torsion points of the model at the non-zero 𝔪-torsion classes and the images of the vectors P i. -/
@[mk_iff]
inductive ThetaFamily.IsPointOf (𝔪 : (𝓞 E)⁰) (a : ModuliPoint E D.Index ν)
    (t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left) : Prop
  /-- Builds `ThetaFamily.IsPointOf` from a torus model `m` of an object `x` over the arc on a
  period map `Y` for `a.frame` and `a.reflection`. It requires a proof that `t` is the point of `x`
  given by the torsion points of `m.fullStructure` and the images under `m.π` of the vectors
  `a.markedPoint`. -/
  | mk {x : ThetaObject X (Spec (CommRingCat.of O))} {V : Type} [FinComplexSpace V]
      {Y : PeriodMap D a.frame a.reflection V} (m : TorusModel x Y)
      (h : t = x.pointOf ((fun s : NonzeroTorsion 𝔪 D.Index ↦ m.fullStructure.torsionPoint s.val) ⊕ᵥ
        (fun i : Fin ν ↦ m.π (a.markedPoint i))))

/-- The point `y.pointOf Q` lies over the base point of y. -/
@[reassoc (attr := simp)]
lemma ThetaObject.pointOf_hom : y.pointOf Q ≫ hom (fibrePower κ) = y := by simp [pointOf]

/-- The i-th factor of `y.pointOf Q` is the section Q i followed by the map of y to the family. -/
@[reassoc (attr := simp)]
lemma ThetaObject.pointOf_proj (i : κ) : y.pointOf Q ≫ proj i = (Q i).left ≫ y.toFamily.left :=
  congrArg Hom.left (Pi.lift_comp_π _ i)

/-- For every point a at infinite level there is a complex point t over R of the fibre power of the
family that is the point of a with its 𝔪-torsion (`New.ThetaFamily.IsPointOf`). -/
lemma Variety.UniversalFamily.exists_isPointOf (U : UniversalFamily D R) (𝔪 : (𝓞 E)⁰)
    (a : ModuliPoint E D.Index ν) :
    ∃ t :
          specOver R ℂ ⟶
            (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)),
      U.family.IsPointOf 𝔪 a t.left := by
  -- The point a is the member at the parameter 0 of some analytic family f, and the universal
  -- family carries a model of the fibre at (f, 0).
  obtain ⟨f, hf⟩ := exists_isBallFamily a
  rw [← hf.ballPoint_zero]
  exact ⟨homMk _, U.model (f, 0), rfl⟩

/-- For a point a = (x, ℓ, P) at infinite level, a chosen complex point over R of the fibre power of
the family that is the point of a with its 𝔪-torsion (`New.ThetaFamily.IsPointOf`): an object
modelled on (x, ℓ), with its non-zero 𝔪-torsion points and the images of the vectors P i. -/
def Variety.UniversalFamily.datumPoint (𝔪 : (𝓞 E)⁰) (a : ModuliPoint E D.Index ν) :
    specOver R ℂ ⟶ (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)) :=
  (U.exists_isPointOf 𝔪 a).choose

/-- Two T-points of the κ-fold fibre power of `X.total` are equal if and only if they have the same
image in the base Z and the same projection to `X.total` for every i in κ. -/
lemma fibrePower_ext_iff {t t' : T ⟶ (X.fibrePower κ).left} :
    t = t' ↔
      t ≫ (X.fibrePower κ).hom = t' ≫ (X.fibrePower κ).hom ∧ ∀ i : κ, t ≫ proj i = t' ≫ proj i := by
  refine ⟨fun h ↦ by simp [h], ?_⟩
  rintro ⟨h_hom, h_proj⟩
  -- Maps with the same base point are maps over the base into a product, which agree when all
  -- their projections agree.
  have h_over :
      (homMk t h_hom : Over.mk (t' ≫ (X.fibrePower κ).hom) ⟶ X.fibrePower κ) = homMk t' :=
    Pi.hom_ext _ _ fun i ↦ OverMorphism.ext (by simpa using h_proj i)
  exact congrArg (fun f ↦ f.left) h_over

variable {t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {b : ModuliPoint E D.Index ν} {J : Sort _} [Finite J] {γ : J → (𝓞 E)⁰ × GUPlus E D.Index}
  {s : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {u : Spec (CommRingCat.of ℂ) ⟶ (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}

/-- Let t be an O-point of the fibre power of `X.total` over the arc O. If its generic point
`genericPt ≫ t` is the point of a with its 𝔪-torsion (`New.ThetaFamily.IsPointOf`), then so is t. -/
lemma ThetaFamily.IsPointOf.of_generic (h_generic : IsPointOf 𝔪 a (genericPt ≫ t)) :
    IsPointOf 𝔪 a t := by
  -- The object `x` behind the generic point is the generic fibre of the object `t ≫ hom _` over
  -- the arc, so its model extends.
  obtain @⟨x, V, hV, Y, m, h_pt⟩ := h_generic
  have h_gen : x.IsPullbackAlong genericPt (t ≫ hom _) := ((reassoc_of% h_pt) _).trans pointOf_hom
  obtain ⟨m', hm'⟩ : ∃ m' : TorusModel (t ≫ hom _) Y, ∀ w : RealVectors E D.Index,
      genericPt ≫ (m'.π w).left = (m.π w).left ≫ h_gen.schemeMap.left :=
    m.exists_torusModel_of_isPullbackAlong h_gen
  -- Two maps from the arc over the base into a separated scheme that agree at the generic
  -- point are equal.
  refine ⟨m', ext_of_isDominant_of_isSeparated (hom _) (by simp) genericPt ?_⟩
  -- Compare the base points and then each factor; torsion sections are values of `π` by
  -- definition, so `hm'` covers both kinds of factor.
  refine fibrePower_ext_iff.mpr ⟨by simp, ?_⟩
  rintro (s | i) <;> simp [h_pt, reassoc_of% hm', h_gen.comp_toFamily, fullStructure, ← π.eq_1]

/-- A matrix over the finite adeles that sends every vector with entries in Ô to a vector with
entries in Ô has its entries in Ô. Vectors with entries in Ô are those whose class in the torsion
module (𝔸f / Ô)ⁿ is zero. -/
lemma mem_Ô_of_torsionClass_mulVec_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {l : Matrix n n (𝔸f E)}
    (h_zero : ∀ y : n → 𝔸f E, torsionClass y = 0 → torsionClass (l *ᵥ y) = 0) (i j : n) :
    l i j ∈ Ô E := by
  -- Apply `l` to the `j`-th standard basis vector.
  simpa using torsionClass_eq_zero.mp (h_zero (Pi.single j 1)
    (torsionClass_eq_zero.mpr fun k ↦ by simp [Pi.single_apply, ite_mem])) i

/-- Let `k` be an adelic similitude (a member of `GU`) with integral entries and integral inverse,
and `𝔞` a non-zero integer of E. If `k` fixes the class in (𝔸f / Ô)ⁿ of every vector whose class is
killed by `𝔞`, then `k` is congruent to 1 modulo `𝔞`: it lies in the level group `levelGU n 𝔞`. -/
lemma mem_levelGU_of_torsionClass_mulVec_eq {n : Type} [Fintype n] [DecidableEq n]
    {k : GL n (𝔸f E)} {𝔞 : 𝓞 E} (h𝔞 : 𝔞 ≠ 0) (h_sim : k ∈ GU E n) (h_int : k ∈ intGL n (Ô E))
    (h_fix : ∀ y : n → 𝔸f E, 𝔞 • torsionClass y = 0 → torsionClass (k.val *ᵥ y) = torsionClass y) :
    k ∈ levelGU n 𝔞 := by
  refine ⟨h_sim, h_int, fun i j ↦ mem_span_singleton_iff_exists_mul.mpr ?_⟩
  -- Test `h_fix` on the vector `y = 𝔞⁻¹ e_j`, whose class is killed by `𝔞`: the difference
  -- `k y - y = 𝔞⁻¹ (k - 1) e_j` is integral.
  let y : n → 𝔸f E := Pi.single j ((isUnit_algebraMap_finAdele h𝔞).unit⁻¹ : (𝔸f E)ˣ)
  have hy : 𝔞 • torsionClass y = 0 := by
    rw [← map_smul, torsionClass_eq_zero]
    simp [y, ite_mem, Algebra.smul_def, Pi.single_apply]
  refine ⟨(k.val *ᵥ y) i - y i, torsionClass_eq_iff.mp (h_fix y hy) i, ?_⟩
  simp [y, mul_sub, mul_left_comm, Matrix.one_apply, Pi.single_apply]

/-- A matrix `k` in the level group `levelGU n 𝔞`, congruent to 1 modulo `𝔞`, fixes the class in
(𝔸f / Ô)ⁿ of every vector whose class is killed by `𝔞`. -/
lemma torsionClass_mulVec_eq_of_mem_levelGU {n : Type} [Fintype n] [DecidableEq n]
    {k : GL n (𝔸f E)} {𝔞 : 𝓞 E} (hk : k ∈ levelGU n 𝔞) {y : n → 𝔸f E}
    (hy : 𝔞 • torsionClass y = 0) :
    torsionClass (k.val *ᵥ y) = torsionClass y := by
  obtain ⟨-, -, hk_cong⟩ := hk
  -- Write `k = 𝔞 • M + 1` with `M` integral; then `k y = M (𝔞 • y) + y`, and `𝔞 • y` is integral.
  have h_entry : ∀ i j : n, ∃ c ∈ Ô E, (k.val - 1) i j = algebraMap (𝓞 E) (𝔸f E) 𝔞 * c :=
    fun i j ↦ mem_span_singleton_iff_exists_mul.mp (hk_cong i j)
  choose M hM_int hM_eq using h_entry
  have hk_eq : k.val = 𝔞 • Matrix.of M + 1 := eq_add_of_sub_eq (Matrix.ext hM_eq)
  have hy_int : torsionClass (𝔞 • y) = 0 := by rwa [map_smul]
  rw [hk_eq, add_mulVec, smul_mulVec, ← mulVec_smul, map_add,
    torsionClass_mulVec_eq_zero (h := Matrix.of M) hM_int hy_int, zero_add, one_mulVec]

/-- The polarisation form of the PEL data D determines its matrix: matrices β, β' over E with the
same polarisation form are equal. The proof compares the forms on the vectors c eⱼ and (ξ⁻¹)* eᵢ,
and uses that the trace form of E is non-degenerate and that ξ ≠ 0. -/
lemma eq_of_polarisationForm_eq {β β' : Matrix D.Index D.Index E}
    (h_form : ∀ y w : RealVectors E D.Index,
      polarisationForm D β y w = polarisationForm D β' y w) :
    β = β' := by
  have hξ : D.ξ ≠ 0 := fun hξ_zero ↦ by
    simpa [hξ_zero] using D.xi_im_pos_and_re_eq_zero v₀
  ext i j
  refine sub_eq_zero.mp ((traceForm_nondegenerate ℚ E).1 (β i j - β' i j) fun c ↦ ?_)
  simpa [hξ, mul_assoc, mul_comm c, sub_eq_zero] using
    h_form (toRealVectors (Pi.single j c)) (toRealVectors (Pi.single i (star D.ξ⁻¹)))

/-- One direction of `New.ThetaFamily.IsPointOf.eq_iff`: if z in GL_n(E) is an isomorphism of level
K(𝔑) ∩ K(𝔪) from a to b (`b.frame⁻¹ * toFinGL z * a.frame` in both level groups, `ratConj z` taking
a's reflection to b's, `m'.π` equal on z·(a.markedPoint i) and b.markedPoint i) for the torus models
m of x and m' of x', then x = x' and the two models give the same points of the family at the
𝔪-torsion classes and at the marked vectors. -/
lemma ThetaObject.TorusModel.eq_and_comp_toFamily_eq_of_mem_levelGU
    {x x' : ThetaObject X (Spec (CommRingCat.of ℂ))} {V V' : Type} [FinComplexSpace V]
    [FinComplexSpace V'] {Y : PeriodMap D a.frame a.reflection V}
    {Y' : PeriodMap D b.frame b.reflection V'} (m : TorusModel x Y) (m' : TorusModel x' Y')
    {z : GL D.Index E} (h𝔑 : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index D.level)
    (h𝔪 : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔪)
      (hz : ratConj z a.reflection = b.reflection)
    (hP : ∀ i : Fin ν, m'.π (realVecAction z (a.markedPoint i)) = m'.π (b.markedPoint i)) :
    x = x' ∧
      (∀ s : AdelicTorsion E D.Index, (𝔪 : 𝓞 E) • s = 0 →
        (m.fullStructure.torsionPoint s).left ≫ x.toFamily.left =
          (m'.fullStructure.torsionPoint s).left ≫ x'.toFamily.left) ∧
      ∀ i : Fin ν,
        (m.π (a.markedPoint i)).left ≫ x.toFamily.left = (m'.π (b.markedPoint i)).left ≫
          x'.toFamily.left := by
  -- An isomorphism z of level K(𝔑) gives a map ψ of multiplier 1 that acts on torsion classes by
  -- the matrix `b.frame⁻¹ z a.frame`.
  have ⟨_, hk_intGL, _⟩ := h𝔑
  obtain ⟨h_base, ψ, hψ_isog, hψ_lin, h_cls, h_ev, hπ⟩ :=
    exists_isogeny z hz m m' rfl hk_intGL.isIntMatrix (levelGU.isScalarFrame_inv_one h𝔑)
  -- A matrix congruent to 1 modulo 𝔞 acts trivially on the 𝔞-torsion.
  have h_tors {𝔞 : 𝓞 E} (hk : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔞) :
      ∀ s ∈ torsionBy (𝓞 E) (AdelicTorsion E D.Index) 𝔞,
        m.fullStructure.torsionPoint s ≫ ψ = m'.fullStructure.torsionPoint s := by
    rintro ⟨y⟩ (hy : 𝔞 • torsionClass y = 0)
    change m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass y)
    rw [h_ev, torsionClass_mulVec_eq_of_mem_levelGU hk hy]
  -- ψ respects the pairing (its multiplier is 1) and the level points, so by rigidity it lies
  -- over the family.
  have h_pair : ∀ ⦃S : Over (Spec (CommRingCat.of ℂ))⦄ (y w : S ⟶ x.groupScheme),
      x.lineBundle.picClass.pairing y w = x'.lineBundle.picClass.pairing (y ≫ ψ) (w ≫ ψ) := by
    simp [← pairing_comp, h_cls]
  have h_level_pts : ∀ l : D.levelTorsion, x.levelPoints l ≫ ψ = x'.levelPoints l := fun l ↦ by
    rw [m.fullStructure.levelPoints_eq, m'.fullStructure.levelPoints_eq, h_tors h𝔑 _ l.prop]
  obtain ⟨hx, hp⟩ : x = x' ∧ ψ.left ≫ x'.toFamily.left = x.toFamily.left :=
    (m.hasSpanningCoords_of_specMap_comp_eq (RingHom.id ℂ)
      (by simp [specMap])).eq_and_comp_toFamily_eq_of_hom (Category.id_comp _)
      h_base.symm ψ h_pair h_level_pts
  -- The torsion points and the marked points of the two models now agree in the family.
  exact ⟨hx, fun s hs ↦ by rw [← hp, ← comp_left_assoc, h_tors h𝔪 s hs],
    fun i ↦ by rw [← hp, ← comp_left_assoc, hπ, hP]⟩

/-- Let s and u be complex points of the fibre power of `X.total` that are the points of a and of b
with their 𝔪-torsion (`New.ThetaFamily.IsPointOf`). Then s = u exactly when some z in GL_n(E) is an
isomorphism from a to b at level K(𝔑) ∩ K(𝔪), where 𝔑 is the level of D. -/
lemma ThetaFamily.IsPointOf.eq_iff
    {u : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
    (hs : X.IsPointOf 𝔪 a s) (hu : X.IsPointOf 𝔪 b u) :
    s = u ↔ ∃ z : GL D.Index E, a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) z b := by
  classical
  -- Both directions translate between maps of modelled objects and rational matrices: a matrix z
  -- comes from the identity map (`exists_matrix_of_hom`), and conversely z gives a map that lies
  -- over the family (`eq_and_comp_toFamily_eq_of_mem_levelGU`).
  -- The level of z is read off from the action of `b.frame⁻¹ * toFinGL z * a.frame` on torsion
  -- classes.
  obtain @⟨x, V, hV, Y, m, rfl⟩ := hs
  obtain @⟨x', V', hV', Y', m', rfl⟩ := hu
  have h_lat (w : RealVectors E D.Index) :
    w ∈ frameLattice b.frame ↔ Y'.realEquiv w ∈ m'.uniformisation.lattice := by
    simp [m'.lattice_eq, mem_classLattice, frameLattice]
  -- s = u says: same base point, same points at the non-zero 𝔪-torsion classes, same marked
  -- points; the level condition says: two level groups, the reflection, the marked points.
  suffices h_iff :
      (x = x' ∧
        (∀ s : AdelicTorsion E D.Index, (𝔪 : 𝓞 E) • s = 0 → s ≠ 0 →
          (m.fullStructure.torsionPoint s).left ≫ x.toFamily.left =
            (m'.fullStructure.torsionPoint s).left ≫ x'.toFamily.left) ∧
        ∀ i : Fin ν,
          (m.π (a.markedPoint i)).left ≫ x.toFamily.left = (m'.π (b.markedPoint i)).left ≫
            x'.toFamily.left) ↔
      ∃ z : GL D.Index E,
        (b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index D.level ∧
          b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔪) ∧
        ratConj z a.reflection = b.reflection ∧
        ∀ i : Fin ν, m'.π (realVecAction z (a.markedPoint i)) = m'.π (b.markedPoint i) by
    simpa [h_lat, ← π.eq_1, fibrePower_ext_iff, isLevelIso_iff, sub_eq_zero] using h_iff
  constructor
  · rintro ⟨rfl, h_tor, hP⟩
    -- A section of the object is determined by its image in the family.
    have p_inj : Injective fun s : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme ↦
        s.left ≫ x.toFamily.left :=
      (Over.forget _).map_injective.comp
        (x.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).injective
    -- The identity of the object is induced by a rational matrix z.
    obtain ⟨z, hz_π, hz_form, hz⟩ :=
      m.exists_matrix_of_hom m' (𝟙 x.groupScheme) (hψ := ⟨by simp⟩) one_ne_zero (by simp)
    set k : GL D.Index (𝔸f E) := b.frame⁻¹ * toFinGL z * a.frame
    have hz_tor (y : D.Index → 𝔸f E) :
        m.fullStructure.torsionPoint (torsionClass y) =
          m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y)) := by
      simpa [k] using m.torsionPoint_comp m' hz_π y
    -- Equal forms have equal matrices, so k is a similitude: `a.frame` is a frame for
    -- `Y.formMatrix = zᴴ Y'.formMatrix z`, and `b.frame` one for `Y'.formMatrix`.
    have hβ : Y.formMatrix = z.valᴴ * Y'.formMatrix * z :=
      eq_of_polarisationForm_eq fun y w ↦ by simpa using hz_form y w
    have h_sim : k ∈ GU E D.Index := by
      refine ⟨(1 : ℚ), one_pos, ?_⟩
      have h_bx_k : b.frame * k = toFinGL z * a.frame := by simp [k, mul_assoc]
      rw [Rat.cast_one, ← Y'.isFrameFor.mul_iff, one_smul, h_bx_k, ← IsFrameFor.conj_iff, ← hβ]
      exact Y.isFrameFor
    -- `k` and its inverse send integral vectors to integral vectors, so they are integral.
    have h_int : k ∈ intGL D.Index (Ô E) := mem_intGL.mpr
      ⟨mem_Ô_of_torsionClass_mulVec_eq_zero fun y hy ↦
        m'.fullStructure.injective (by simp [← hz_tor, hy]),
      mem_Ô_of_torsionClass_mulVec_eq_zero fun y hy ↦
        m.fullStructure.injective (by simp [hz_tor, hy])⟩
    -- If the two models agree on the 𝔞-torsion, k fixes every class killed by 𝔞, so it is
    -- congruent to 1 modulo 𝔞.
    have h_level {𝔞 : 𝓞 E} (h𝔞 : 𝔞 ≠ 0)
        (h_ev : ∀ s : AdelicTorsion E D.Index, 𝔞 • s = 0 →
          m.fullStructure.torsionPoint s = m'.fullStructure.torsionPoint s) :
        k ∈ levelGU D.Index 𝔞 :=
      mem_levelGU_of_torsionClass_mulVec_eq h𝔞 h_sim h_int fun y hy ↦
        m'.fullStructure.injective ((hz_tor y).symm.trans (h_ev _ hy))
    refine ⟨z, ⟨h_level D.level_ne_zero fun s hs ↦ ?_, h_level (by simp) fun s hs ↦ ?_⟩, hz,
      fun i ↦ ?_⟩
    -- On the 𝔑-torsion both models extend the level points of x.
    · exact (m.fullStructure.levelPoints_eq ⟨s, hs⟩).symm.trans
        (m'.fullStructure.levelPoints_eq ⟨s, hs⟩)
    -- They agree on the 𝔪-torsion: at 0 trivially, elsewhere by `h_tor`.
    · by_cases hs_zero : s = 0
      · simp [hs_zero]
      · exact p_inj (h_tor s hs hs_zero)
    -- `m.π (a.markedPoint i)` is `m'.π (z (a.markedPoint i))` by `hz_π`, and has the image of
    -- `m'.π (b.markedPoint i)` by `hP`.
    · rw [← hz_π, Category.comp_id]
      exact p_inj (hP i)
  · rintro ⟨z, ⟨h𝔑, h𝔪⟩, hz, hP⟩
    obtain ⟨hx, h_tors, h_marked⟩ := m.eq_and_comp_toFamily_eq_of_mem_levelGU m' h𝔑 h𝔪 hz hP
    exact ⟨hx, fun s hs _ ↦ h_tors s hs, h_marked⟩

namespace Variety.UniversalFamily

/-! ### Closures of graphs, smoothness and density -/

/-- For a finite family γ of pairs (𝔪_j, g_j) of a non-zero integer and a similitude whose inverse
has entries in Ô (`GUPlus`), the reduced closure, in a product of fibre powers of the family, of the
tuples (over j) of the points `datumPoint 𝔪_j (a.act g_j)` of the translates of the points a at
infinite level. -/
abbrev GraphClosure (γ : J → (𝓞 E)⁰ × GUPlus E D.Index) (ν : ℕ) : Type 1 :=
  ReducedClosure fun j a ↦ U.datumPoint (ν := ν) (γ j).1 (ModuliPoint.act a (γ j).2)


/-- The chosen point `datumPoint 𝔪 a` is the point of a with its 𝔪-torsion. -/
lemma isPointOf_datumPoint : U.family.IsPointOf 𝔪 a (datumPoint 𝔪 a).left :=
  (U.exists_isPointOf 𝔪 a).choose_spec

/-- The point of a with its 𝔪-torsion is unique: every such point u is
`New.Variety.UniversalFamily.datumPoint 𝔪 a`, as the identity is an isomorphism from a to itself
at every level. -/
lemma IsPointOf.eq_datumPoint (h_pt : U.family.IsPointOf 𝔪 a u) : u = (datumPoint 𝔪 a).left := by
  have h_iso : a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) 1 a := by
    simp [ratConj, isLevelIso_iff]
  exact (h_pt.eq_iff isPointOf_datumPoint).mpr ⟨1, h_iso⟩

/-- The points attached to a and b with their 𝔪-torsion are equal if and only if a and b are
isomorphic at level K(𝔑) ∩ K(𝔪), where 𝔑 is the level of D. -/
lemma datumPoint_eq_iff :
    U.datumPoint 𝔪 a = datumPoint 𝔪 b ↔
      ∃ z : GL D.Index E, a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) z b :=
  OverMorphism.ext_iff.trans (isPointOf_datumPoint.eq_iff isPointOf_datumPoint)

/-- The abelian scheme of a theta family is projective over the base, by its embedding. -/
instance : HasProjEmbedding X.total.hom := ⟨X.embeds⟩

/-- A fibre power of the abelian scheme of a theta family is projective over the base. -/
instance : HasProjEmbedding (X.fibrePower κ).hom := .of_isClosedImmersion_pi (𝟙 _)

/-- The closure `C.scheme` is projective over the base, as a closed subscheme of a product of fibre
powers. -/
instance (C : U.GraphClosure γ ν) : HasProjEmbedding C.scheme.hom := .of_isClosedImmersion_pi C.incl

/-- There is a level m such that the point of the closure C attached to a depends only on the
isomorphism class of a at level K(m). -/
lemma GraphClosure.exists_level_point_eq (C : U.GraphClosure γ ν) :
    ∃ m : (𝓞 E)⁰, ∀ {a b : ModuliPoint E D.Index ν} {z : GL D.Index E},
      ModuliPoint.IsLevelIso (levelGU D.Index m) z a b → C.point a = C.point b := by
  classical
  -- Take a level `m` so deep that every `γ j` conjugates `K(m)` into `K(𝔑) ⊓ K((γ j).1)`.
  obtain ⟨m, hm⟩ := exists_level_conj_mem D.level_ne_zero (Finset.image γ Finset.univ)
  refine ⟨m, fun {a b z} h_iso ↦ C.hom_ext fun j ↦ ?_⟩
  -- Then `z` is also an isomorphism of the translates by `γ j` at that level.
  have h_iso_γ : IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index (γ j).1) z (a.act (γ j).2)
      (b.act (γ j).2) := by
    constructor
    · simpa [mul_assoc, act] using hm (γ j) (by simp) _ h_iso.mem_level
    · exact h_iso.reflection_eq
    · intro i
      -- the inverse of `(γ j).2` is integral, so `(γ j).2` enlarges the lattice
      obtain ⟨-, (h_int : ∀ k l : D.Index, ((γ j).2 : GL D.Index (𝔸f E))⁻¹ k l ∈ Ô E)⟩ :=
        (γ j).2.prop
      simpa [act] using
        realVecAction_mem_frameLattice (A := 1) (by simpa using h_int) (h_iso.sub_mem_lattice i)
  rw [C.point_comp_proj, C.point_comp_proj]
  exact datumPoint_eq_iff.mpr ⟨z, h_iso_γ⟩

/-- For κ with m elements, the κ-fold fibre power of the abelian scheme 𝒜 over the base S is smooth
over S of relative dimension m times the dimension of 𝒜 (`New.Variety.abelianDim`). -/
lemma smooth_fibrePower {m : ℕ} (e : κ ≃ Fin m) :
    SmoothOfRelativeDimension (m * abelianDim E D.Index) (U.family.fibrePower κ).hom := by
  -- Build one `m`-fold product by induction, one binary product at a time.
  obtain ⟨F, hF⟩ : ∃ F : LimitCone (Discrete.functor fun _ : Fin m ↦ U.family.total),
      SmoothOfRelativeDimension (m * abelianDim E D.Index) F.cone.pt.hom := by
    clear e
    induction m with
    | zero =>
      refine ⟨⟨Fan.mk (𝟙_ _) nofun, .mk fun s ↦ toUnit s.pt⟩, ?_⟩
      simpa using (inferInstance : SmoothOfRelativeDimension 0 (𝟙 _))
    | succ m ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨⟨_, extendFanIsLimit _ F.isLimit (tensorProductIsBinaryProduct ..)⟩, ?_⟩
      -- the structure map is a base change of that of `U.family.total` followed by that of `F`
      simpa [extendFan, add_mul, pullback.condition, add_comm] using (inferInstance :
        SmoothOfRelativeDimension (abelianDim E D.Index + m * abelianDim E D.Index)
          (pullback.snd U.family.total.hom F.cone.pt.hom ≫ F.cone.pt.hom))
  -- The chosen product is isomorphic to it over the base.
  let i : U.family.fibrePower κ ≅ F.cone.pt :=
    Pi.reindex e (fun _ ↦ U.family.total) ≪≫ limit.isoLimitCone F
  simpa using smoothOfRelativeDimension_comp 0 (f := i.hom.left) (hg := hF)

/-- At level `1` there is no non-zero torsion class, so the fibre power with one factor for each
of `ν` marked vectors is smooth of relative dimension `ν` times that of 𝒜. -/
private lemma smoothOfRelativeDimension_fibrePower_one (ν : ℕ) :
  SmoothOfRelativeDimension (ν * abelianDim E D.Index)
    (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν)).hom := by
  have h_empty : IsEmpty (NonzeroTorsion (E := E) 1 D.Index) := ⟨by simp⟩
  exact smooth_fibrePower (Equiv.emptySum _ _)

/-- The fibre power of 𝒜 with one factor for each of `ν` marked vectors is smooth over `R` of
relative dimension `card D.Index - 1 + ν * abelianDim`. -/
lemma smoothOfRelativeDimension_fibrePower (ν : ℕ) :
    SmoothOfRelativeDimension (card D.Index - 1 + ν * abelianDim E D.Index)
      ((Over.map U.base.hom)
        (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν))).hom := by
  -- relative dimensions add up in the composite with the structure map of the base
  rw [Nat.add_comm]
  exact smoothOfRelativeDimension_comp (hf := smoothOfRelativeDimension_fibrePower_one ν)
    (hg := U.smooth) ..

/-- The points `datumPoint 1 a` of the points `a` at infinite level with `ν` marked vectors are
dense in the fibre power of 𝒜 with one factor for each marked vector. -/
lemma isDenseFamily_datumPoint (ν : ℕ) :
    IsDenseFamily fun a : ModuliPoint E D.Index ν ↦ (U.datumPoint 1 a).left := by
  -- The base points from `U.dense`, indexed by pairs `(f, p)`, are dense. A point `y` above the
  -- base point of `(f, p)` is a tuple of points of its fibre, each the image of a vector `P i`.
  have h_empty : IsEmpty (NonzeroTorsion (E := E) 1 D.Index) := ⟨by simp⟩
  refine U.dense.of_fibres _ (s := (smoothOfRelativeDimension_fibrePower_one ν).smooth) fun ⟨f, p⟩ y
    hy ↦ ?_
  obtain ⟨P, hP⟩ : ∃ P : Fin ν → BallFibre E D.Index, ∀ i : Fin ν,
      (U.model (f, p)).uniformisation.expMap (P i) =
        (ThetaObject.isGroupBaseChange _).pointEquiv.symm (homMk (y ≫ U.family.proj (.inr i))) :=
    Classical.skolem.mp fun i ↦ (U.model (f, p)).uniformisation.surjective _
  -- `y` is the point of the datum `f.ballPoint 0 (p, P)`: it lies over the base point of
  -- `(f, p)`, there is no non-zero 1-torsion class, and its `i`-th factor is the image of `P i`
  have h_pt : U.family.IsPointOf 1 (f.ballPoint 0 (p, P)) y := by
    refine ⟨U.model (f, p), fibrePower_ext_iff.mpr ⟨by rwa [pointOf_hom], ?_⟩⟩
    rintro (s | i)
    · exact isEmptyElim s
    · simp [π, IsGroupBaseChange.pointEquiv, hP i]
  exact ⟨f.ballPoint 0 (p, P), (IsPointOf.eq_datumPoint h_pt).symm⟩

/-- There is, for each family `α` of integers of `E`, a self-map `m α` of the fibre power of 𝒜
with one factor for each of `ν` marked vectors that sends `datumPoint 1 (a.act g)` to
`datumPoint 1 (a.act g α)`. -/
lemma exists_comp_datumPoint_act (ν : ℕ) :
    ∃ m : (Fin ν → 𝓞 E) →
        ((Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν)) ⟶
          (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν))),
      ∀ (g : GUPlus E D.Index) (α : Fin ν → 𝓞 E) (a : ModuliPoint E D.Index ν),
        U.datumPoint 1 (ModuliPoint.act a g) ≫ m α = U.datumPoint 1 (a.act g α) := by
  -- `m α` multiplies the factor of the `i`-th marked point by `α i` and the other factors by `1`.
  -- A model at `a.act g` is also one at `a.act g α` (same frame and reflection), and its
  -- `𝓞 E`-linear uniformisation turns the new marked points into the scaled factors.
  refine ⟨fun α ↦ (Over.map _).map (Limits.Pi.map fun i ↦ Sum.elim (fun _ ↦ 1) α i • 𝟙 _),
    fun g α a ↦ ?_⟩
  obtain ⟨model, h_pt⟩ := U.isPointOf_datumPoint (𝔪 := 1) (a := a.act g)
  ext
  refine IsPointOf.eq_datumPoint ⟨model, (h_pt =≫ _).trans ?_⟩
  refine congrArg Hom.left (Pi.hom_ext (_ ≫ _) _ ?_)
  rintro (s | i) <;> simp [π, model.equivariant, act]

/-- Let Z be the fibre power of 𝒜 with one factor for each of ν marked vectors, over R, and
`c a = datumPoint 1 a`. Then (a) Z is smooth over R of relative dimension
`card D.Index - 1 + ν * abelianDim`; (b) the points `c a` are dense in Z; (c) for each family α of
integers of E a self-map `m α` of Z sends `c (a.act g)` to `c (a.act g α)`. -/
lemma smooth_and_isDenseFamily_and_exists_comp_eq_act (ν : ℕ) :
    let Z := (Over.map U.base.hom) (fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))
    let c : ModuliPoint E D.Index ν → (specOver R ℂ ⟶ Z) := datumPoint 1
    -- (a)
    SmoothOfRelativeDimension (card D.Index - 1 + ν * abelianDim E D.Index) Z.hom ∧
    -- (b)
    IsDenseFamily (fun a : ModuliPoint E D.Index ν ↦ (c a).left) ∧
    -- (c)
    ∃ m : (Fin ν → 𝓞 E) → (Z ⟶ Z), ∀ (g : GUPlus E D.Index) (α : Fin ν → 𝓞 E)
        (a : ModuliPoint E D.Index ν),
      c (ModuliPoint.act a g) ≫ m α = c (a.act g α) :=
  ⟨smoothOfRelativeDimension_fibrePower ν, isDenseFamily_datumPoint ν, exists_comp_datumPoint_act ν⟩

end Variety.UniversalFamily


end New

end

end GrhPort4

-- Lib.Shimura.CongruenceRelation.HeckeNeighbours
section GrhPort5

/-!
# Hecke elements on adelic torsion and reductions of Frobenius twists of Hecke neighbours

Fix a split place `w` of the CM field `E` and a subspace `C` of `(𝓞 / w)ⁿ`, and let `q` be the order
of the residue field. This file describes how the Hecke element `New.Variety.invHeckeIsogeny w C`
acts on the torsion module `New.AdelicTorsion E n`, which is `(𝔸_f / Ô)ⁿ`. These computations are
combined with Frobenius-twisted reductions of linear maps to prove
`New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup`. This result is the geometric step
behind the congruence relation at `w`.

## Main definitions and results

* `New.Variety.exists_residue_torsion_emb`: the `w`-torsion is `(𝓞 / w)ⁿ`, compatibly with integral
  matrices.
* `New.Variety.frobeniusTwist`: the absolute Frobenius of a `k`-scheme, as a map between its two
  structures over `V`.
* `New.Variety.IsTwistedReduction`: a map between reductions is the reduction of a map `ψ` twisted
  by a Frobenius.
* `New.Variety.IsTwistedReduction.exists_comp_eq_smul`: a multiple of one twisted reduction factors
  through another.

Notions from other files:
* `New.Variety.invHeckeIsogeny`: For a subspace U of k_wⁿ of dimension r, the product of a central
  factor, the conjugate of N(ϖ_w)^(−r) with N the norm from E to ℚ(√−d₀), and a unitary local
  factor, which is (`New.basicCosetRep` U)⁻¹ at w and 1 away from w and w̄.
* `New.basicCosetRep`: For a subspace U of k_wⁿ of dimension r, a matrix in the double coset of
  diag(ϖ 1_r, 1) in GL_n(E_w) whose reduction modulo w has kernel U.
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.IsSafe`: The place u of ℚ(√−d₀) below w contains some (1 + √−d₀)/2 − b coprime to its
  conjugate (so u is split), and the level 𝔑 lies neither in w nor in a place above ū.

## Relation to the literature

Known result: Pointwise step of the Eichler–Shimura congruence relation for GU(1,n−1) at a split
place. Only the geometric step is treated here, and it uses no ordinary locus. At each geometric
point of the special fibre, the Frobenius-twisted Hecke neighbour of a subspace depends only on its
sum with one fixed non-zero subspace. Source: Wedhorn, Congruence relations on some Shimura
varieties, J. reine angew. Math. 524 (2000) 43–71; the method follows Katz–Mazur 1985 ch. 13 and
Harris–Taylor 2001 III.4.
-/

/-! ## The w-torsion and the action of Hecke elements on adelic torsion -/

namespace New.Variety

open NumberField Matrix IsDedekindDomain HeightOneSpectrum Submodule Nat Set QuadField
  GeneralLinearGroup

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n]

/-- The `w`-torsion of `(𝔸_f / Ô)ⁿ` is a copy of `(𝓞 / w)ⁿ`, and an integral matrix kills a
torsion point exactly when its reduction modulo `w` kills the corresponding vector. -/
lemma exists_residue_torsion_emb (w : HeightOneSpectrum (𝓞 E)) :
    ∃ ρ : (n → ResField w) →ₗ[𝓞 E] AdelicTorsion E n,
      -- (a) `ρ` is injective with image the `w`-torsion
      (⇑ρ).Injective ∧
      ρ.range = Submodule.torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal ∧
      -- (b) integral matrices kill `ρ x` exactly when their reduction kills `x`
      ∀ x : n → ResField w, ∃ v : n → 𝔸f E,
        ρ x = torsionClass v ∧
        ∀ g : Matrix n n (Ô E),
          torsionClass (g.map (fun a : Ô E ↦ a.val) *ᵥ v) = 0 ↔
            x ∈ residueKer (g.map (fun a : Ô E ↦ a.val w)) := by
  -- Let `ϖ` be the uniformiser at `w`. The map `f : c ↦ torsionClass (ϖ⁻¹ c)` on `𝓞ⁿ` (component
  -- at `w` only) has the same kernel as reduction `p` modulo `w`, so it factors through an
  -- injection `ρ` of `(𝓞 / w)ⁿ`.
  have h_class_eq_zero_iff (x : n → Ô E) :
      torsionClass (fun i ↦ singleAdele w (uniformizer w).val⁻¹ * (x i).val) = 0 ↔
        (fun i ↦ reduceAt w (x i)) = 0 := by
    simp_all [funext_iff, mem_Ô, ← and_forall_ne w, ← v_uniformizer_inv_mul_le_one_iff]
  let p : (n → 𝓞 E) →ₗ[𝓞 E] n → ResField w := (Algebra.linearMap (𝓞 E) (ResField w)).compLeft n
  let f : (n → 𝓞 E) →ₗ[𝓞 E] AdelicTorsion E n :=
    torsionClass ∘ₗ (singleAdele w (uniformizer w)⁻¹ • (Algebra.linearMap (𝓞 E) (𝔸f E)).compLeft n)
  have h_ker : f.ker = p.ker := ext fun c ↦ h_class_eq_zero_iff (algebraMap _ _ ∘ c)
  have hp : (⇑p).Surjective := (algebraMap_ResField_surjective w).comp_left
  let ρ : (n → ResField w) →ₗ[𝓞 E] AdelicTorsion E n :=
    p.ker.liftQ f h_ker.ge ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  have h_inj : (⇑ρ).Injective :=
    ρ.ker_eq_bot.mp (by simp [ρ, LinearMap.ker_comp, ker_liftQ, h_ker])
  have hρ (c : n → 𝓞 E) : ρ (p c) = f c := by simp [ρ]
  refine ⟨ρ, h_inj, ?_, hp.forall.mpr fun c ↦
    ⟨(singleAdele w (uniformizer w)⁻¹ • (Algebra.linearMap (𝓞 E) (𝔸f E)).compLeft n) c, hρ c,
      fun g ↦ ?_⟩⟩
  · -- The image is killed by `w` and has as many elements as the `w`-torsion.
    have h_card : Nat.card (torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal) =
        Nat.card (n → ResField w) := by
      rw [card_torsionBySet_adelicTorsion w.ne_bot, card_fun, card_ResField, card_eq_fintype_card]
    have h_le : ρ.range ≤ torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal := by
      simp +contextual [IsConcreteLE.le_iff, ← map_smul, funext_iff, Algebra.smul_def, h_inj,
        algebraMap_ResField_eq_zero]
    exact SetLike.ext' (Finite.eq_of_subset_of_card_le
      (finite_of_card_ne_zero (h_card.trans_gt card_pos).ne') h_le
      (h_card.trans (card_range_of_injective h_inj).symm).le)
  · -- `using!`: after simp the two sides differ only by unfolding `algebraMap` through `E` and
    -- `reduceAt`, which plain `using` does not do.
    simpa [mulVec_smul, funext_iff, mulVec_apply_eq_sum, residueOrZero, mem_Ô.1] using!
      h_class_eq_zero_iff (g *ᵥ algebraMap _ _ ∘ c)

end

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {D : PEL E} {d₀ : ℕ}
  [HasQuadSubfield d₀ E] {v : n → 𝔸f E} {w : SplitFinPlace E}
  {C : Submodule (ResField w.val) (n → ResField w.val)}

omit [Fintype n] [DecidableEq n] in
/-- An integer `a` of `E` kills the class of `v` in `(𝔸_f / Ô)ⁿ` exactly when
`|a|_u · |v i|_u ≤ 1` for every coordinate `i` and every finite place `u`. -/
lemma smul_torsionClass_eq_zero_iff {a : 𝓞 E} :
    a • torsionClass v = 0 ↔
      ∀ (i : n) (u : HeightOneSpectrum (𝓞 E)), u.intValuation a * Valued.v (v i u) ≤ 1 := by
  rw [← map_smul, torsionClass_eq_zero]
  have h_component (u : HeightOneSpectrum (𝓞 E)) :
      (algebraMap (𝓞 E) (𝔸f E) a) u = algebraMap E (LocField u) (a : E) := rfl
  simp [mem_Ô, Algebra.smul_def, ← v_algebraMap_eq_intValuation, h_component]

/-- If `w` is safe for `I`, then at `w` the inverse of the Hecke element `invHeckeIsogeny w C` is
the matrix `basicCosetRep C`. -/
lemma invHeckeIsogeny_inv_at_eq_basicCosetRep {I : 𝓞 E} (hw : IsSafe I w.val) :
    (invHeckeIsogeny w C)⁻¹.val.map (evalAt w.val) = (basicCosetRep C).val := by
  -- The place below `w` is split, so the central factor is trivial at `w`; the local factor at
  -- `w` is the inverse transpose of the transpose of `basicCosetRep C`, that is its inverse.
  obtain ⟨h_split_disc, -, -⟩ := hw
  obtain ⟨h_isSplit, -⟩ := h_split_disc.isSplit_and_prime_q
  rw [← val_map_apply, invHeckeIsogeny, map_inv, map_mul, map_inv, map_pow, map_inv, map_pow,
    evalAt_centralScalar_of_ne h_isSplit.symm]
  simp [invTransposeGL, transposeGL]

/-- The inverse Hecke element acts trivially at the places other than `w` that do not lie above the
conjugate of the place below `w`. -/
lemma invHeckeIsogeny_inv_mulVec_of_ne {u : FinPlace E} (hu : u ≠ w.val)
    (h_below : u.below (QuadField d₀) ≠ star (w.val.below (QuadField d₀))) (i : n) :
    ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) i u = v i u := by
  -- Both factors of `invHeckeIsogeny` have component `1` at `u`: the central one lives above the
  -- conjugate of the place below `w`, the local one at `w` and its conjugate.
  refine ((evalAt u).map_mulVec (invHeckeIsogeny w C)⁻¹.val v i).trans ?_
  have h_star_ne : star u ≠ w.val := by grind [below_star, star_star]
  rw [← val_map_apply, invHeckeIsogeny, map_inv, map_mul, map_inv, map_pow, map_inv, map_pow,
    evalAt_centralScalar_of_ne h_below, evalAt_conjAtSplit_of_ne _ hu h_star_ne]
  simp

/-- The Hecke element `g = invHeckeIsogeny w C` is a frame for the scalar form `q ^ dim C`: the
matrix `q ^ dim C • gᴴ g` is a scalar unit of the profinite integers. -/
lemma isScalarFrame_invHeckeIsogeny :
    IsScalarFrame (invHeckeIsogeny w C) (w.val.q ^ Module.finrank (ResField w.val) C : ℕ) := by
  set r : ℕ := Module.finrank (ResField w.val) C
  -- `uniformizerNorm w` is the norm to `QuadField d₀` of the uniformiser at `w` and norms keep the
  -- idelic absolute value, so `(uniformizerNorm w ^ r)⁻¹` has absolute value `q ^ r` and
  -- `centralScalar_mem_GU` applies.
  have h_abs : ((w.val.q ^ r : ℕ) : ℚ) =
      finIdeleAbs (((uniformizerNorm w ^ r)⁻¹).map (adeleNorm ℚ (QuadField d₀))) := by
    simp [finIdeleAbs_adeleNorm, norm_locField_eq_q_zpow]
  obtain ⟨h_pos, h_centre_frame⟩ :
      IsScalarFrame (centralScalar (uniformizerNorm w ^ r)⁻¹ : GL n (𝔸f E)) (w.val.q ^ r : ℕ) :=
    (centralScalar_mem_GU (uniformizerNorm w ^ r)⁻¹).2 ((w.val.q ^ r : ℕ) : ℚ) h_abs
  -- The local factor is unitary, so the product is still a frame for `q ^ r • 1`.
  have h_local :
      IsFrameFor ((1 : E) • 1 : Matrix n n E) (conjAtSplit w (transposeGL (basicCosetRep C))) :=
    ⟨1, by simp⟩
  have h_frame : IsFrameFor ((((w.val.q ^ r : ℕ) : ℚ) : E) • 1)
      (centralScalar (uniformizerNorm w ^ r)⁻¹ * conjAtSplit w
        (transposeGL (basicCosetRep C))) := by
    simpa only [one_smul] using (IsFrameFor.mul_iff _ _ h_centre_frame).2 h_local
  exact ⟨h_pos, h_frame⟩

/-- If `w` is safe for the level `𝔑` and the class of `v` is killed by `𝔑`, then the inverse of
the Hecke element `New.Variety.invHeckeIsogeny w C` fixes the class of `v`. -/
lemma torsionClass_inv_mulVec_eq_of_mem_levelTorsion
    (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (v : D.Index → 𝔸f E)
    (hw : IsSafe D.level w) (hv : torsionClass v ∈ D.levelTorsion) :
    torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = torsionClass v := by
  -- At every place `u`, the two vectors differ by an integral vector: the matrix is integral and
  -- acts trivially at the places dividing the level.
  simp only [PEL.levelTorsion, mem_torsionBy_iff, smul_torsionClass_eq_zero_iff] at hv
  refine torsionClass_eq_iff.mpr fun i ↦ Subring.mem_iInf.mpr fun u ↦ ?_
  by_cases h𝔑 : D.level ∈ u.asIdeal
  · -- At a place dividing the level the matrix acts trivially, since `w` is safe.
    have hu_ne : u ≠ w.val := by grind [IsSafe]
    obtain ⟨-, -, h_level_conj⟩ := hw
    have h_below : u.below (QuadField d₀) ≠ star (w.val.below (QuadField d₀)) :=
      fun h_eq ↦ h_level_conj u h_eq h𝔑
    simp [-coe_units_inv, invHeckeIsogeny_inv_mulVec_of_ne hu_ne h_below]
  · -- Elsewhere `v` is integral, and so is its image under the integral matrix.
    have hv_int (j : D.Index) : Valued.v (v j u) ≤ 1 := by
      simpa [intValuation_eq_one_iff.mpr h𝔑] using hv j u
    refine ((LocInt u).toSubring.comap (evalAt u)).sub_mem ?_ (hv_int i)
    rw [mulVec_apply_eq_sum]
    obtain ⟨-, h_inv_int⟩ := invHeckeIsogeny_mem_GUPlus w C
    exact sum_mem fun j _ ↦ mul_mem (mem_Ô.mp (h_inv_int i j) u) (hv_int j)

/-- Let `E` be a CM field containing `ℚ(√-d₀)`, with `D.β` the image of `betaK d₀ = (1 + √-d₀)/2`.
Let `w` be a split finite place of `E` that is safe for the level `D.level` (`IsSafe`: the place of
`ℚ(√-d₀)` below `w` is split and prime to the discriminant, and `𝔑` lies neither in `w` nor in any
place above the conjugate place), and let `b` be an integer with `β - b ∈ w` coprime to
`star β - b`. For a vector `v` of finite adeles and a subspace `C` of `k_wⁿ` (`k_w` the residue
field at `w`), suppose `(β - b) ^ N` kills the class `torsionClass v` in `(𝔸f E / Ô E)ⁿ`, and the
inverse of the Hecke matrix `invHeckeIsogeny w C` attached to `C` sends `v` to a vector of class
`0`; then the ideal `w` kills `torsionClass v`. -/
lemma mem_torsionBySet_of_pow_smul_eq_zero_of_torsionClass_inv_mulVec_eq_zero
    (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (v : D.Index → 𝔸f E)
    (hβ : D.β = (algebraMap (𝓞 (QuadField d₀)) (𝓞 E)) (betaK d₀)) (hw : IsSafe D.level w) {b : ℤ}
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal) (N : ℕ)
    (hN : (D.β - b) ^ N • torsionClass v = 0)
    (h_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0) :
    torsionClass v ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal := by
  -- An integrality statement, checked place by place: `a • v` is integral at every place `u`.
  simp only [smul_torsionClass_eq_zero_iff, map_pow, torsionClass_eq_zero, mem_Ô,
    mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall] at hN h_zero ⊢
  intro a ha i u
  rcases eq_or_ne u w with rfl | hu
  · -- At `w`, `v` is `(basicCosetRep C)⁻¹` applied to an integral vector; the simple pole of
    -- this matrix is cancelled by `a ∈ w`.
    have hv_eq : v i w = ((basicCosetRep C)⁻¹.val *ᵥ
        fun j ↦ evalAt _ (((invHeckeIsogeny w C)⁻¹.val *ᵥ v) j)) i := by
      simp [-coe_units_inv, RingHom.map_mulVec, invHeckeIsogeny_inv_at_eq_basicCosetRep hw]
    obtain ⟨⟨-, h_inv_entries, -⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq C
    rw [hv_eq]
    exact mul_le_mul' ((intValuation_le_pow_iff_mem w.val a 1).mpr (by simpa using ha))
      (v_matrix_mul_le h_inv_entries (fun j _ ↦ h_zero j w.val) i i)
  -- At the other places `v` itself is integral.
  refine mul_le_one' (u.intValuation_le_one a) ?_
  by_cases hu_mem : D.β - b ∈ u.asIdeal
  · -- The matrix acts trivially at `u`: if `u` lay above the conjugate place, `w` would contain
    -- both `β - b` and its conjugate, which are coprime.
    have h_below : FinPlace.below (QuadField d₀) u ≠ star (w.val.below (QuadField d₀)) := by
      refine fun h_eq ↦ w.val.isPrime.notMem_of_isCoprime_of_mem h_coprime hb ?_
      have h_mem_iff : betaK d₀ - b ∈ (FinPlace.below (QuadField d₀) u).asIdeal ↔
          betaK d₀ - b ∈ (star (FinPlace.below (QuadField d₀) w.val)).asIdeal := by
        rw [h_eq]
      -- `using!`: simp leaves `RingOfIntegers.mapRingHom` where the goal has `algebraMap` between
      -- the rings of integers, which agree only by unfolding
      have h_iff : D.β - b ∈ u.asIdeal ↔ star D.β - b ∈ w.val.asIdeal := by
        simpa [hβ, ↓D.star_beta] using! h_mem_iff
      exact h_iff.mp hu_mem
    simpa only [invHeckeIsogeny_inv_mulVec_of_ne hu h_below] using h_zero i u
  · -- `β - b` is a unit at `u`, so `v` is integral there by `hN`.
    simpa [intValuation_eq_one_iff.mpr hu_mem] using hN i u

end New.Variety

/-!
## Reductions of Frobenius twists of Hecke neighbours

Take a point of level one over a valuation subring of ℂ. Let w be the split place below its
reduction to an algebraically closed residue field, good for `D` and safe. The point has one Hecke
neighbour for each subspace A of k_wⁿ. Reduce it to that field and twist by the Frobenius of
exponent q ^ (n - dim A). Under a further condition on `D.β`, for some nonzero subspace W, the
result depends only on A + W.
-/

section CongruenceStep

open Module Matrix CategoryTheory FiniteField NumberField Over New CartesianMonoidalCategory
  ThetaObject Obj Pic QuadField IsGroupBaseChange Category AddSubgroup AlgebraicGeometry

namespace New.Variety

/-! ### Counting fibres, torsion bounds and Frobenius on residue fields -/

/-- For a homomorphism `Φ` from a finite group `G`, `n` times the number of elements of the fibre
of `Φ` over `a` is `n * |G| / |Φ.range|` if `a` is in the range of `Φ`, and `0` otherwise. -/
lemma mul_card_preimage_singleton {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
    (Φ : G →+ H) (n : ℕ) (a : H) [Decidable (a ∈ Φ.range)] :
    n * Nat.card (Φ ⁻¹' {a}) = if a ∈ Φ.range then n * Nat.card G / Nat.card Φ.range else 0 := by
  split_ifs with ha
  · obtain ⟨v, rfl⟩ := ha
    rw [Nat.card_congr (Φ.fiberEquivKer v), ← index_ker, ← Φ.ker.card_mul_index]
    simp [← mul_assoc, index_ne_zero_of_finite]
  · simp [Set.preimage_singleton_eq_empty.2 ha]

variable {E k : Type} [Field E] [CMBase E] [Field k] {D : PEL E}

/-- A torsion class killed by `(invHeckeIsogeny w C)⁻¹` is killed by `q ^ dim C`, where `q` is the
norm of `w`. -/
lemma q_pow_smul_torsionClass_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E] {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)} {v : D.Index → 𝔸f E}
    (hv : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0) :
    w.val.q ^ finrank (ResField w.val) C • torsionClass v = 0 := by
  -- With `γ = (invHeckeIsogeny w C)⁻¹`, the scalar `q ^ dim C` is an integral matrix times `γ`.
  obtain ⟨-, ε, hε⟩ :
      IsScalarFrame (invHeckeIsogeny w C) (w.val.q ^ finrank (ResField w.val) C : ℕ) :=
    isScalarFrame_invHeckeIsogeny
  obtain ⟨-, h_inv_int⟩ := invHeckeIsogeny_mem_GUPlus w C
  set A : Matrix D.Index D.Index (𝔸f E) :=
    (invHeckeIsogeny w C)⁻¹.valᴴ * finAdeleIncl ℚ E ε • 1 with hA
  have h_int (i j : D.Index) : A i j ∈ Ô E := by
    simp [A, mul_mem, star_mem_Ô, h_inv_int, -coe_units_inv]
  have h_zero : torsionClass (A *ᵥ (invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0 :=
    torsionClass_mulVec_eq_zero h_int hv
  rw [mulVec_mulVec, hA, gram_inv_of_gram_eq hε] at h_zero
  simpa [map_smul', ← map_nsmul, smul_mulVec] using h_zero

/-- If `D.β - b` vanishes in a field of characteristic `l`, then `l ^ n` divides the `n`-th power
of its norm `(D.β - b) * (star D.β - b)`, so that power kills the `l ^ n`-torsion. -/
lemma pow_smul_conj_pow_smul_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E]
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) {l : ℕ} [CharP k l]
    {ρ : 𝓞 E →+* k} {b : ℤ} (hb : D.β - b ∈ RingHom.ker ρ) {N : Type} [AddCommGroup N]
    [Module (𝓞 E) N] {n : ℕ} {s : N} (hs : l ^ n • s = 0) :
    (D.β - b) ^ n • (star D.β - b) ^ n • s = 0 := by
  have h_norm : ((|Algebra.norm ℤ (betaK d₀ - b)| : ℤ) : 𝓞 E) = (D.β - b) * (star D.β - b) := by
    simpa [← hβ, ← D.star_beta] using
      congrArg (algebraMap (𝓞 (QuadField d₀)) (𝓞 E)) (absNorm_span_eq_mul_star d₀ (betaK d₀ - b))
  obtain ⟨i, hi⟩ : (l : ℤ) ∣ Algebra.norm ℤ (betaK d₀ - b) := by
    simpa [CharP.intCast_eq_zero_iff] using
      Ideal.mem_of_dvd (RingHom.ker ρ) ⟨star D.β - b, h_norm⟩ hb
  have hl : (l : 𝓞 E) ^ n • s = 0 := mod_cast hs
  rw [← mul_smul, ← mul_pow, ← h_norm]
  simp [hi, mul_pow, ← mul_comm i, mul_smul, hl]

/-- Raising to a power of the norm `q` of `w` fixes the residue field of `w`, so it does not
change a ring map with kernel `w`. -/
lemma iterateFrobenius_comp_eq_of_ker_eq {w : FinPlace E} {ρ : 𝓞 E →+* k}
    (h_ker : w.asIdeal = RingHom.ker ρ) {l f r : ℕ} [Fact l.Prime] [CharP k l]
    (h_pow : l ^ f = w.q ^ r) : (iterateFrobenius k l f).comp ρ = ρ := by
  ext c
  have := Fintype.ofFinite (ResField w)
  have h_mem : c ^ w.q ^ r - c ∈ w.asIdeal := by
    simp [← card_ResField, ← algebraMap_ResField_eq_zero, pow_card_pow]
  simpa [h_ker, iterateFrobenius, h_pow, sub_eq_zero] using h_mem

variable {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}

/-- The torsion sections are dense in the kernel of an isogeny `ψ`, so a number `μ` that kills the
torsion sections of the kernel kills all its points. -/
lemma comp_nsmul_id_eq_zero_of_torsionPoint {V : ValuationSubring ℂ}
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    (ψ : y.groupScheme ⟶ y'.groupScheme) [IsIsogeny ψ] {μ : ℕ}
    (h_tor : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → μ • s = 0)
    {T : Over (Spec (CommRingCat.of V))} (a : T ⟶ y.groupScheme) (ha : a ≫ ψ = 0) :
    a ≫ (μ • 𝟙 y.groupScheme) = 0 := by
  refine eq_zero_iff_factors_zero_section.2
    (ker_factors_of_torsionPoint e ψ (μ • 𝟙 y.groupScheme) (fun s hs ↦ ?_) a ha)
  refine ⟨𝟙 _, ?_⟩
  -- `μ` kills the torsion class `s`, so `μ` times its torsion point is zero
  simp [← map_nsmul, Hom.zero_def, h_tor s hs, comp_nsmul]

section HeckeIsogenyTorsion

variable {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
  {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
  {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
  {C : Submodule (ResField w.val) (D.Index → ResField w.val)}

/-- If `ψ` acts on torsion sections by `(invHeckeIsogeny w C)⁻¹` and `w` is safe for the level,
then `ψ` respects the level points. -/
lemma torsionPoint_comp_eq_of_mem_levelTorsion
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (h_safe : IsSafe D.level w.val) {s : AdelicTorsion E D.Index} (hs : s ∈ D.levelTorsion) :
    e.torsionPoint s ≫ ψ = e'.torsionPoint s := by
  induction s using torsionClass_induction with | _ v => ?_
  rw [hψ, torsionClass_inv_mulVec_eq_of_mem_levelTorsion C v h_safe hs]

/-- If `ψ` acts on torsion sections by `(invHeckeIsogeny w C)⁻¹`, then `q ^ dim C` kills each
torsion class whose section `ψ` kills, where `q` is the norm of `w`. -/
lemma nsmul_eq_zero_of_torsionPoint_comp_eq_zero
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    {s : AdelicTorsion E D.Index} (hs : e.torsionPoint s ≫ ψ = 0) :
    w.val.q ^ finrank (ResField w.val) C • s = 0 := by
  induction s using torsionClass_induction with | _ v => ?_
  have h_inv_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0 := by
    rwa [hψ, map_eq_zero_iff _ e'.injective] at hs
  exact q_pow_smul_torsionClass_eq_zero h_inv_zero

/-- Let `ψ` act on torsion sections by `(invHeckeIsogeny w C)⁻¹`, with `w` safe for the level and
`D.β - b ∈ w` coprime to its conjugate. A torsion class killed by a power of `D.β - b` whose
section `ψ` kills is `w`-torsion. -/
lemma mem_torsionBySet_of_pow_smul_eq_zero_of_torsionPoint_comp_eq_zero
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) (h_safe : IsSafe D.level w.val)
    {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal)
    {s : AdelicTorsion E D.Index} {N : ℕ} (hN : (D.β - b) ^ N • s = 0)
    (hs : e.torsionPoint s ≫ ψ = 0) :
    s ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal := by
  induction s using torsionClass_induction with | _ v => ?_
  have h_inv_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0 := by
    rwa [hψ, map_eq_zero_iff _ e'.injective] at hs
  exact mem_torsionBySet_of_pow_smul_eq_zero_of_torsionClass_inv_mulVec_eq_zero C v hβ h_safe
    h_cop hb N hN h_inv_zero

/-- Let `ψ` act on torsion sections by `(invHeckeIsogeny w C)⁻¹`, with `w` safe of norm `q` and
`D.β - b ∈ w` coprime to its conjugate. Then `ψ` respects the level points, `q ^ dim C` kills the
torsion of its kernel, and the part of that torsion killed by a power of `D.β - b` is
`w`-torsion. -/
lemma torsionPoint_comp_of_heckeIsogeny {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) (h_safe : IsSafe D.level w.val)
    {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal)
    (s : AdelicTorsion E D.Index) :
    (s ∈ D.levelTorsion → e.torsionPoint s ≫ ψ = e'.torsionPoint s) ∧
    (e.torsionPoint s ≫ ψ = 0 → w.val.q ^ finrank (ResField w.val) C • s = 0) ∧
    (∀ N : ℕ, (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ = 0 →
      s ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal) :=
  ⟨fun hs ↦ torsionPoint_comp_eq_of_mem_levelTorsion hψ h_safe hs,
    fun hs ↦ nsmul_eq_zero_of_torsionPoint_comp_eq_zero hψ hs,
    fun _ hN hs ↦ mem_torsionBySet_of_pow_smul_eq_zero_of_torsionPoint_comp_eq_zero hψ hβ h_safe
      h_cop hb hN hs⟩

/-- Let `σ : k_wⁿ → (𝔸_f / Ô)ⁿ` be `𝓞 E`-linear, with `σ v` the class of the adelic vector
`rep v`, such that an integral matrix kills `σ v` exactly when its reduction at `w` kills `v`. If
`ψ` acts on torsion sections by `(invHeckeIsogeny w C)⁻¹` and `w` is safe, then `ψ` kills the
torsion section of `σ v` exactly when `v ∈ C`. -/
lemma torsionPoint_comp_eq_zero_iff_mem {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (h_safe : IsSafe D.level w.val) {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    {rep : (D.Index → ResField w.val) → D.Index → 𝔸f E}
    (hσ_rep : ∀ v : D.Index → ResField w.val, σ v = torsionClass (rep v))
    (hσ_ker : ∀ (v : D.Index → ResField w.val) (g : Matrix D.Index D.Index (Ô E)),
      torsionClass (g.map (fun a : Ô E ↦ a.val) *ᵥ rep v) = 0 ↔
        v ∈ residueKer (g.map (fun a : Ô E ↦ a.val w.val)))
    (v : D.Index → ResField w.val) :
    e.torsionPoint (σ v) ≫ ψ = 0 ↔ v ∈ C := by
  -- `M` is the integral matrix `(invHeckeIsogeny w C)⁻¹`. At `w` it is `basicCosetRep C`, whose
  -- reduction has kernel `C`.
  obtain ⟨-, h_inv_int⟩ := invHeckeIsogeny_mem_GUPlus w C
  obtain ⟨-, h_residueKer⟩ := basicCosetRep_mem_and_residueKer_eq C
  let M : Matrix D.Index D.Index (Ô E) := fun i j ↦ ⟨(invHeckeIsogeny w C)⁻¹.val i j, h_inv_int i j⟩
  have hM_val : M.map (fun a ↦ a.val) = (invHeckeIsogeny w C)⁻¹.val := rfl
  have hM_at : M.map (fun a ↦ a.val w.val) = (invHeckeIsogeny w C)⁻¹.val.map (evalAt w.val) := rfl
  rw [hσ_rep, hψ, map_eq_zero_iff _ e'.injective, ← hM_val, hσ_ker, hM_at,
    invHeckeIsogeny_inv_at_eq_basicCosetRep h_safe, h_residueKer]

end HeckeIsogenyTorsion

section Multiplier

variable [IsAlgClosed k] {x₀ x x' : ThetaObject X (Spec (CommRingCat.of k))} {μ : ℕ}
  {g : x₀.groupScheme ⟶ x.groupScheme} {g' : x₀.groupScheme ⟶ x'.groupScheme}
  [IsIsogeny g] [IsIsogeny g'] [IsLinear g] [IsLinear g']

omit [IsIsogeny g'] in
/-- Let `g` and `g'` be linear isogenies with the same source and the same multiplier `μ`. A map `j`
with `g ≫ j = c • g'` satisfies `⟨c • u, g v⟩ = ⟨j u, g' v⟩`, where `⟨·,·⟩` is the pairing
`picClass.pairing` of the line bundle class of `x`, resp. `x'`. -/
lemma pairing_smul_eq_of_comp_eq_smul
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    {j : x.groupScheme ⟶ x'.groupScheme} (c : 𝓞 E) (hj : g ≫ j = c • g')
    ⦃T : Over (Spec (CommRingCat.of k))⦄ (u : T ⟶ x.groupScheme) (v : T ⟶ x₀.groupScheme) :
    x.lineBundle.picClass.pairing (u ≫ (c • 𝟙 x.groupScheme)) (v ≫ g) =
      x'.lineBundle.picClass.pairing (u ≫ j) (v ≫ g') := by
  -- For `u` in the image of `g` both sides are `μ` times one pairing on `x₀.groupScheme`, and the
  -- identity descends along `g`.
  refine pairing_eq_of_fpqc_cover (.id_horiz _) g (c • 𝟙 x.groupScheme) g j g' ?_ u v
  simp [hj, hg, hg', ← IsLinear.smul_comp, ← pairing_comp]

/-- Let `g : x₀ ⟶ x` and `g' : x₀ ⟶ x'` be linear isogenies of objects over an algebraically closed
field `k` with multiplier `μ` (`E` is the CM field of the datum `D`), `x` rigid, and let `l ^ n`
kill the kernel of `g'`. If `(star D.β - b) ^ n` times each of `g`, `g'` factors through the other,
and `D.β - b` is coprime to its conjugate, then `g` itself factors through `g'`. -/
lemma exists_factor_of_conj_pow_smul_factors {l n : ℕ} [Fact l.Prime] [CharP k l] {b : ℤ}
    (h_cop : IsCoprime (D.β - b) (star D.β - b)) (h_rigid : x.HasSpanningCoords)
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g' = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    {ν : x.groupScheme ⟶ x'.groupScheme} (hν : g ≫ ν = (star D.β - b) ^ n • g')
    {ν' : x'.groupScheme ⟶ x.groupScheme} [IsAdditive ν']
    (hν' : g' ≫ ν' = (star D.β - b) ^ n • g) :
    ∃ j : x'.groupScheme ⟶ x.groupScheme, IsAdditive j ∧ g' ≫ j = g := by
  -- `g` kills the kernel of `g'`, since its multiples by the coprime elements `(D.β - b) ^ n` and
  -- `(star D.β - b) ^ n` do.
  refine exists_isAdditive_comp_eq_of_isIsogeny g' g
    fun B hB_ring hB_local hB_alg hB_finite hB_noeth u hu ↦ ?_
  have h_conj : u ≫ ((star D.β - b) ^ n • g) = 0 := by simp [← hν', reassoc_of% hu]
  have h_self : u ≫ ((D.β - b) ^ n • g) = 0 := by
    refine h_rigid.eq_zero_of_pairing_eq_zero (id_comp x) (u ≫ ((D.β - b) ^ n • g)) n (𝟙 _) ?_
      fun T a c ↦ ?_
    · -- `l ^ n` kills `u`, since `u ≫ g' = 0`
      have h_l_pow : l ^ n • u = 0 := by simpa [comp_nsmul] using h_killed B u hu
      rw [← comp_nsmul, ← nsmul_comp, h_l_pow]
      simp
    · -- Move the scalar across the pairing, then use the identity for `ν` and `u ≫ g' = 0`.
      have h_ν : x.lineBundle.picClass.pairing
            (c ≫ ((star D.β - b) ^ n • 𝟙 x.groupScheme)) ((a ≫ u) ≫ g) =
          x'.lineBundle.picClass.pairing (c ≫ ν) ((a ≫ u) ≫ g') :=
        pairing_smul_eq_of_comp_eq_smul hg hg' _ hν c (a ≫ u)
      simpa [pairing_comm _ (a ≫ _), pairing.eq_1 _ _ 0, hu, pairing_pow_smul_adjoint] using h_ν
  obtain ⟨c₁, c₂, h_bezout⟩ :
      ∃ c₁ c₂ : 𝓞 E, c₁ * (D.β - b) ^ n + c₂ * (star D.β - b) ^ n = 1 := h_cop.pow
  -- Bézout: `u ≫ g` is a combination of `u ≫ (D.β - b) ^ n • g` and `u ≫ (star D.β - b) ^ n • g`
  have h_comb :
      u ≫ ((c₁ * (D.β - b) ^ n + c₂ * (star D.β - b) ^ n) • g) = u ≫ ((1 : 𝓞 E) • g) := by
    rw [h_bezout]
  simpa [add_smul, mul_smul, h_conj, h_self, comp_add] using h_comb.symm

omit [IsIsogeny g] in
/-- Let `g : x₀ ⟶ x`, `g' : x₀ ⟶ x'` be linear isogenies of objects over an algebraically closed
field `k` with the same multiplier (`E` is the CM field of the datum `D`), `x'` rigid, and
`g' ≫ j = g`. If `x` and `x'` have the same map `𝓞 E → k` and `j` respects the level points, then
`x' = x` and `j` respects the maps to the family. -/
lemma eq_of_comp_eq_of_pull_picClass_eq (h_rigid : x'.HasSpanningCoords)
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_base : x'.baseHom = x.baseHom) {j : x'.groupScheme ⟶ x.groupScheme} [IsAdditive j]
    (hj : g' ≫ j = g) (h_level : ∀ s : D.levelTorsion, x'.levelPoints s ≫ j = x.levelPoints s) :
    x' = x ∧ j.left ≫ x.toFamily.left = x'.toFamily.left := by
  have hj_lin : IsLinear j := by
    refine ⟨fun c ↦ (epi_of_epi_left g').left_cancellation _ _ ?_⟩
    -- after `g'`, both sides are `c • g`, by `hj` and the linearity of `g`
    simpa [← assoc, ← hj] using IsLinear.smul_id_comp (f := g) c
  have hj_one : g' ≫ j = (1 : 𝓞 E) • g := by rw [one_smul, hj]
  -- by descent along `g'`, it is enough to compare the pairings on the image of `g'`
  have hj_pair : ∀ ⦃T : Over (Spec (CommRingCat.of k))⦄ (u v : T ⟶ x'.groupScheme),
      x'.lineBundle.picClass.pairing u v = x.lineBundle.picClass.pairing (u ≫ j) (v ≫ j) :=
    pairing_eq_of_fpqc_cover (.id_horiz _) g' (𝟙 _) (𝟙 _) j j fun T a v ↦ by
      simpa [pairing_comm, hj] using
        pairing_smul_eq_of_comp_eq_smul hg' hg 1 hj_one v a
  exact h_rigid.eq_and_comp_toFamily_eq_of_hom (id_comp x') h_base j hj_pair h_level

end Multiplier

section TwistedReduction

variable {V : Type} [CommRing V]

/-- The absolute Frobenius `t ↦ t ^ l ^ f` of a `k`-scheme, as a map over `V` between its two
structures given by `π` followed by the Frobenius of `k` and by `π`. -/
noncomputable def frobeniusTwist (π : V →+* k) (l : ℕ) [Fact l.Prime] [CharP k l] (f : ℕ) :
    Over.map (specMap ((iterateFrobenius k l f).comp π)) ⟶ Over.map (specMap π) where
  app T := homMk (absFrobenius f T) (by
    have h_frob : absFrobenius f T ≫ T.hom = T.hom ≫ specMap (iterateFrobenius k l f) :=
      (absFrobenius_comm ..).trans
        (T.hom ≫= by simpa using! comp_absFrobenius f (.mk (𝟙 _)) (𝟙 _))
    simpa [specMap] using! h_frob =≫ specMap π)
  naturality := by simp [absFrobenius_comm, OverMorphism.ext_iff]

variable {π : V →+* k} {l f : ℕ} [Fact l.Prime] [CharP k l]
  {y y' : ThetaObject X (Spec (CommRingCat.of V))} {x₀ x : ThetaObject X (Spec (CommRingCat.of k))}

open scoped MonoidalCategory in
/-- Let `x₀` be the reduction of `y` along `π`, and `x` that of `y'` along `π` followed by the
Frobenius `t ↦ t ^ l ^ f`. The map `g : x₀ → x` is the reduction of `ψ : y → y'` twisted by that
Frobenius. -/
structure IsTwistedReduction (hx₀ : x₀.IsPullbackAlong (specMap π) y)
    (hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y')
    (ψ : y.groupScheme ⟶ y'.groupScheme) (g : x₀.groupScheme ⟶ x.groupScheme) : Prop where
  /-- On points, `g` is the Frobenius followed by `ψ`. -/
  pointEquiv_comp {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ x₀.groupScheme) :
    hx.isGroupBaseChange.pointEquiv (u ≫ g) =
      (frobeniusTwist π l f).app T ≫ hx₀.isGroupBaseChange.pointEquiv u ≫ ψ
  /-- The map `g` is `𝓞 E`-linear. -/
  isLinear : IsLinear g
  /-- The map `g` sends the reduction of a section `a` to the reduction of `ψ a`. -/
  pullSection_comp (a : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) :
    hx₀.isGroupBaseChange.pullSection a ≫ g = hx.isGroupBaseChange.pullSection (a ≫ ψ)

variable {hx₀ : x₀.IsPullbackAlong (specMap π) y}
  {hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y'}
  {ψ : y.groupScheme ⟶ y'.groupScheme} {g : x₀.groupScheme ⟶ x.groupScheme}

variable (hx₀ hx ψ) in
/-- A linear map `ψ : y ⟶ y'` over `V` has a twisted reduction: a map `g : x₀ ⟶ x` between the
reductions of `y` and `y'` that is the reduction of `ψ` twisted by the Frobenius `t ↦ t ^ l ^ f`
(`New.Variety.IsTwistedReduction`). -/
lemma exists_isTwistedReduction [IsLinear ψ] :
    ∃ g : x₀.groupScheme ⟶ x.groupScheme, IsTwistedReduction hx₀ hx ψ g :=
  -- `x` is a base change of `y'`, so maps into it are given by their points
  (hx₀.isGroupBaseChange.exists_hom_baseChange hx.isGroupBaseChange (frobeniusTwist π l f) ψ).imp
    fun _ ⟨h_point, h_lin, h_section⟩ ↦ ⟨h_point, h_lin, h_section⟩

/-- The multiplier of the twisted reduction is that of `ψ` times `l ^ f`. Here `X` is a theta family
of the PEL datum `D`, and `x₀`, `x` are its objects over the field `k` of characteristic `l`. -/
lemma IsTwistedReduction.pull_picClass_eq_nsmul (hg : IsTwistedReduction hx₀ hx ψ g) {r : ℕ}
    (hψ : pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass) :
    pull g.left x.lineBundle.picClass = (l ^ f * r) • x₀.lineBundle.picClass := by
  rw [mul_nsmul, picClass_pull_absFrobenius _ _ x₀.isProjEmbedding.isLinearSystem,
    hx.lineBundle_eq_pull, hx₀.lineBundle_eq_pull]
  -- on underlying schemes, `g` followed by the map to `y'` is the Frobenius followed by `ψ`
  have h_pull : pull (hx.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme ≫ g)).left
      y'.lineBundle.picClass = pull ((frobeniusTwist π l f).app x₀.groupScheme ≫
        hx₀.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme) ≫ ψ).left y'.lineBundle.picClass := by
    rw [hg.pointEquiv_comp]
  simpa [← pull_picClass, pull_comp, hψ, pointEquiv_apply, frobeniusTwist] using h_pull

/-- If `π` and `ψ` are surjective, then so is a twisted reduction `g` of `ψ`, on underlying
schemes. -/
lemma IsTwistedReduction.surjective [IsAlgClosed k] (hg : IsTwistedReduction hx₀ hx ψ g)
    (hπ : Function.Surjective π) [Surjective ψ.left] : Surjective g.left := by
  have h_closed : IsClosedImmersion hx.schemeMap.left :=
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback hx.isGroupBaseChange.isPullback.flip
      (.spec_of_surjective _ ((bijective_iterateFrobenius k l f).surjective.comp hπ))
  refine ⟨fun c' ↦ ?_⟩
  -- A preimage under `ψ` of the image of `c'` lies in the special fibre, so it comes from a
  -- point `c` of `x₀.groupScheme`; Frobenius does not move points.
  obtain ⟨a, ha⟩ := ψ.left.surjective (hx.schemeMap.left c')
  -- `a` lies over the image of `c'` in `Spec k`, moved by the Frobenius of `k`
  have h_over : y.groupScheme.hom.base a =
      (specMap π).base ((specMap (iterateFrobenius k l f)).base (x.groupScheme.hom.base c')) := by
    simpa [specMap, ← ψ.w, ha, -Over.w] using congrArg (fun φ ↦ φ.base c') hx.schemeMap.w
  obtain ⟨c, hc, -⟩ :=
    Scheme.exists_preimage_of_isPullback hx₀.isGroupBaseChange.isPullback a _ h_over
  refine ⟨c, hx.schemeMap.left.isClosedEmbedding.injective ?_⟩
  have h_point_left : (hx.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme ≫ g)).left c =
      ((frobeniusTwist π l f).app x₀.groupScheme ≫
        hx₀.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme) ≫ ψ).left c := by
    rw [hg.pointEquiv_comp]
  simpa [ha, hc, frobeniusTwist, absFrobenius_apply, pointEquiv_apply] using h_point_left

/-- If `x₀` is rigid, `g` has multiplier `μ` and `μ` kills the kernel of `ψ`, then `μ` kills the
points of the kernel of `g` with values in local Noetherian rings. -/
lemma IsTwistedReduction.comp_nsmul_id_eq_zero (hg : IsTwistedReduction hx₀ hx ψ g)
    (h_rigid : x₀.HasSpanningCoords) {μ : ℕ}
    (h_cls : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_ker : ∀ {T : Over (Spec (CommRingCat.of V))} (a : T ⟶ y.groupScheme),
      a ≫ ψ = 0 → a ≫ (μ • 𝟙 y.groupScheme) = 0)
    (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
    (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g = 0) : u ≫ (μ • 𝟙 x₀.groupScheme) = 0 := by
  -- The point `μ • u` vanishes after Frobenius and is in the kernel of the polarisation, hence
  -- vanishes by rigidity.
  have hg_lin : IsLinear g := hg.isLinear
  refine h_rigid.eq_zero_of_pairing_eq_zero (id_comp x₀) (u ≫ (μ • 𝟙 x₀.groupScheme)) 0
    ((frobeniusTwist π l f).app (specOver k B)).left ?_ ?_
  · refine hx₀.isGroupBaseChange.pointEquiv.map_eq_zero_iff.mp ?_
    -- after Frobenius, `u` gives a point of `y` that `ψ` kills, hence that `μ` kills
    have h_frob_ψ : ((frobeniusTwist π l f).app (specOver k B) ≫
        hx₀.isGroupBaseChange.pointEquiv u) ≫ ψ = 0 := by
      simp [← hg.pointEquiv_comp, hu]
    simpa [eq_zero_iff_factors_zero_section, pointEquiv_apply,
      hx₀.isGroupBaseChange.nsmul_id_comp] using h_ker _ h_frob_ψ
  · -- `μ` times the pairing of `u` and `a` is the pairing of `g u` and `g a`, which is `0`
    -- because `g u = 0`.
    obtain ⟨h_parallelogram, -⟩ := x₀.hasClassLaws
    have h_pair {T : Over (Spec (CommRingCat.of k))} (a c : T ⟶ x₀.groupScheme) :
        (μ • x₀.lineBundle.picClass).pairing a c =
          x.lineBundle.picClass.pairing (a ≫ g) (c ≫ g) := by
      rw [← h_cls, pairing_comp]
    simp [← h_parallelogram.nsmul_pairing_eq_pairing_nsmul, h_pair, hu, pairing.eq_1, comp_nsmul]

/-- Let `y`, `y'` be objects of the theta family `X` over `V`, `k` an algebraically closed field of
characteristic `l`, `ψ : y ⟶ y'` a linear isogeny with multiplier `r`, and `l ^ f * r = M` with
`M ≠ 0`. Then the reduction `x` of `y'` along `π` followed by the Frobenius `t ↦ t ^ l ^ f` has a
twisted reduction `g : x₀ ⟶ x` of `ψ`, and `g` is an isogeny with multiplier `M`. -/
lemma exists_isTwistedReduction_isIsogeny [IsAlgClosed k] (hπ : Function.Surjective π)
    (hx₀ : x₀.IsPullbackAlong (specMap π) y) (ψ : y.groupScheme ⟶ y'.groupScheme) [IsIsogeny ψ]
    [IsLinear ψ] {r M : ℕ} [NeZero M]
    (hψ_cls : pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass)
    (h_mul : l ^ f * r = M) :
    ∃ (x : ThetaObject X (Spec (CommRingCat.of k)))
      (hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y')
      (g : x₀.groupScheme ⟶ x.groupScheme), IsTwistedReduction hx₀ hx ψ g ∧
        pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass ∧ IsIsogeny g := by
  obtain ⟨x, hx⟩ : ∃ x : ThetaObject X (Spec (CommRingCat.of k)),
      x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y' :=
    y'.exists_isPullbackAlong _
  obtain ⟨g, hg⟩ : ∃ g : x₀.groupScheme ⟶ x.groupScheme, IsTwistedReduction hx₀ hx ψ g :=
    exists_isTwistedReduction hx₀ hx ψ
  have hg_lin : IsLinear g := hg.isLinear
  have hg_cls : pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass := by
    rw [hg.pull_picClass_eq_nsmul hψ_cls, h_mul]
  -- `g` is quasi-finite, since its multiplier is not zero, and surjective, hence an isogeny
  have hg_isog : IsIsogeny g :=
    isIsogeny_of_locallyQuasiFinite g
      (locallyQuasiFinite_of_pull_picClass x₀.isProjEmbedding NeZero.out hg_cls) (hg.surjective hπ)
  exact ⟨x, hx, g, hg, hg_cls, hg_isog⟩

end TwistedReduction

/-- Let `X` be a theta family of the PEL datum `D` of the CM field `E`, and `k` an algebraically
closed field. Let `g`, `g'` be twisted reductions of `ψ`, `ψ'` (`hg`, `hg'`), with `D.β - b` in the
kernel of `𝓞 E → k` and coprime to its conjugate (`hb`, `h_cop`), and `c`, `c'` injective families
of torsion vectors killed by that kernel. If `υ` moves the torsion of the kernel of `ψ` into `c`,
`ψ'` kills `c'`, `(D.β - b) ^ n • υ` kills the kernel of the isogeny `g`, and `c`, `c'` have equal
numbers of sections through each `k`-point (weights `l ^ f`, `l ^ f'`), then `υ • g'` factors
through `g`. -/
lemma IsTwistedReduction.exists_comp_eq_smul [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f f' : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f').comp π)) y₂}
    {ψ : y.groupScheme ⟶ y₁.groupScheme} {ψ' : y.groupScheme ⟶ y₂.groupScheme}
    {g : x₀.groupScheme ⟶ x₁.groupScheme} {g' : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny ψ] [IsIsogeny ψ'] [IsIsogeny g] (hg : IsTwistedReduction hx₀ hx₁ ψ g)
    (hg' : IsTwistedReduction hx₀ hx₂ ψ' g') (e : y.FullLevelStructure) {b : ℤ}
    (hb : D.β - b ∈ RingHom.ker x₀.baseHom) (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ι ι' : Type} {c : ι → AdelicTorsion E D.Index} {c' : ι' → AdelicTorsion E D.Index}
    (hc_inj : Function.Injective c) (hc'_inj : Function.Injective c')
    (hc_mem : ∀ i : ι, c i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    (hc'_mem : ∀ i : ι', c' i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {υ : 𝓞 E} {n : ℕ}
    (h_into : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → υ • s ∈ Set.range c)
    (h_kills : ∀ i : ι', e.torsionPoint (c' i) ≫ ψ' = 0)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g = 0 → (D.β - b) ^ n • υ • u = 0)
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ f * sectionCount e c a = l ^ f' * sectionCount e c' a) :
    ∃ ν : x₁.groupScheme ⟶ x₂.groupScheme, IsAdditive ν ∧ g ≫ ν = υ • g' := by
  have hg'_lin : IsLinear g' := hg'.isLinear
  refine exists_isAdditive_comp_eq_of_isIsogeny g (υ • g') ?_
  intro B inst_ring inst_local inst_alg inst_finite inst_noetherian u hu
  set a : (Over.map (specMap π)).obj (specOver k B) ⟶ y.groupScheme :=
    υ • hx₀.isGroupBaseChange.pointEquiv u with ha
  have ha_killed : (D.β - b) ^ n • a = 0 := by
    simpa [ha] using congrArg hx₀.isGroupBaseChange.pointEquiv (h_killed B u hu)
  obtain ⟨res, -⟩ : ∃ res : B →ₐ[k] k, ⊥ ≤ RingHom.ker res :=
    nullstellensatz_exists_le_ker bot_ne_top
  -- For each family, a power of `θ` is a local equation at `a` for its sections; the exponent is
  -- the number of them through the closed point `a₀` of `a`.
  obtain ⟨θ, -, hθ⟩ : ∃ θ : B, res θ = 0 ∧ ∀ ⦃J : Type⦄ (c : J → AdelicTorsion E D.Index),
      Function.Injective c →
      (∀ i : J, c i ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index)
        (RingHom.ker x₀.baseHom)) →
      IsLocalEquation e c a
        (θ ^ sectionCount e c ((Over.map (specMap π)).map (specOver.map res) ≫ a)) :=
    exists_isLocalEquation_pow_sectionCount e hx₀ hb h_cop n a ha_killed res
  let a₀ : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme :=
    (Over.map (specMap π)).map (specOver.map res) ≫ a
  -- Vanishing along the Frobenius of `B` is vanishing after the twist.
  have hl : (l : B) = 0 := natCast_eq_zero_of_over_charP (B := .of B) (specOver k B).hom
  have h_along (r : ℕ) {A : Over (Spec (CommRingCat.of V))} [AddObj A]
      (p : (Over.map (specMap π)).obj (specOver k B) ⟶ A) :
      VanishesAlong p (frobPow hl r) ↔ (frobeniusTwist π l r).app (specOver k B) ≫ p = 0 :=
    vanishesAlong_iff _ (comp_absFrobenius r (.mk _) (𝟙 _))
  -- The equation for `c` vanishes after Frobenius, since `g` kills `u`; by `h_count` so does the
  -- equation for `c'`, and then `ψ'` kills `a` after Frobenius.
  have h_frob_zero :
      (frobeniusTwist π l f).app (specOver k B) ≫ hx₀.isGroupBaseChange.pointEquiv u ≫ ψ = 0 := by
    simp [← hg.pointEquiv_comp, hu]
  have h_pow : (θ ^ sectionCount e c a₀) ^ l ^ f = 0 :=
    (hθ c hc_inj hc_mem).map_eq_zero ψ rfl h_into
      ((h_along f (hx₀.isGroupBaseChange.pointEquiv u ≫ ψ)).2 h_frob_zero)
  have h_pow' : (θ ^ sectionCount e c' a₀) ^ l ^ f' = 0 := by
    rwa [← pow_mul, mul_comm, ← h_count, mul_comm, pow_mul]
  have h_frob : (frobeniusTwist π l f').app (specOver k B) ≫ a ≫ ψ' = 0 :=
    (h_along f' _).1 ((hθ c' hc'_inj hc'_mem).vanishesAlong ψ' h_kills h_pow')
  simpa [ha, ← hg'.pointEquiv_comp, ← map_smul, ← ModuleObj.comp_smul] using h_frob

/-- Rigidity for two twisted reductions `g₁ : x₀ ⟶ x₁` and `g₂ : x₀ ⟶ x₂` of maps from `y` that
respect the level points: if they are linear isogenies with multiplier `l ^ n`, `l ^ n` kills the
kernel of `g₂`, `x₁`, `x₂` are rigid with the same map `𝓞 E → k`, `D.β - b` is coprime to its
conjugate (`h_cop`), and `(star D.β - b) ^ n` times each of `g₁`, `g₂` factors through the other,
then `x₂ = x₁`, and some `j : x₂ ⟶ x₁` with `g₂ ≫ j = g₁` respects the maps to the family. -/
lemma IsTwistedReduction.eq_of_conj_pow_smul_factors [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f₁ f₂ n : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f₁).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f₂).comp π)) y₂}
    {ψ₁ : y.groupScheme ⟶ y₁.groupScheme} {ψ₂ : y.groupScheme ⟶ y₂.groupScheme}
    {g₁ : x₀.groupScheme ⟶ x₁.groupScheme} {g₂ : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny g₁] [IsIsogeny g₂] [IsLinear g₁] [IsLinear g₂]
    (hg₁ : IsTwistedReduction hx₀ hx₁ ψ₁ g₁) (hg₂ : IsTwistedReduction hx₀ hx₂ ψ₂ g₂)
    (e : y.FullLevelStructure) (e₁ : y₁.FullLevelStructure) (e₂ : y₂.FullLevelStructure)
    (h_level₁ : ∀ s ∈ D.levelTorsion, e.torsionPoint s ≫ ψ₁ = e₁.torsionPoint s)
    (h_level₂ : ∀ s ∈ D.levelTorsion, e.torsionPoint s ≫ ψ₂ = e₂.torsionPoint s)
    (h_rigid₁ : x₁.HasSpanningCoords) (h_rigid₂ : x₂.HasSpanningCoords)
    (hg₁_cls : pull g₁.left x₁.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (hg₂_cls : pull g₂.left x₂.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (h_killed₂ : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g₂ = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    (h_base : x₂.baseHom = x₁.baseHom) {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ν : x₁.groupScheme ⟶ x₂.groupScheme} (hν : g₁ ≫ ν = (star D.β - b) ^ n • g₂)
    {ν' : x₂.groupScheme ⟶ x₁.groupScheme} [IsAdditive ν']
    (hν' : g₂ ≫ ν' = (star D.β - b) ^ n • g₁) :
    ∃ j : x₂.groupScheme ⟶ x₁.groupScheme,
      g₂ ≫ j = g₁ ∧ x₂ = x₁ ∧ j.left ≫ x₁.toFamily.left = x₂.toFamily.left := by
  obtain ⟨j, hj_add, hj⟩ :=
    exists_factor_of_conj_pow_smul_factors h_cop h_rigid₁ hg₁_cls hg₂_cls h_killed₂ hν hν'
  -- `j` respects the level points, so rigidity applies
  have hj_level (s : D.levelTorsion) : x₂.levelPoints s ≫ j = x₁.levelPoints s := by
    simp [hx₁.levelPoints_eq_pullSection, hx₂.levelPoints_eq_pullSection, e₁.levelPoints_eq,
      e₂.levelPoints_eq, ← hg₁.pullSection_comp, ← hg₂.pullSection_comp, hj, ← h_level₁,
      ← h_level₂]
  exact ⟨j, hj, eq_of_comp_eq_of_pull_picClass_eq h_rigid₂ hg₁_cls hg₂_cls h_base hj hj_level⟩

/-- Let `X` be a theta family of the PEL datum `D` of the CM field `E`, and `k` a field of
characteristic `l`. Let `D.β` be the image of `betaK d₀ = (1 + √-d₀)/2` (`hβ`), and let `D.β - b`
vanish under `ρ : 𝓞 E → k`. Suppose that `l ^ M` kills the torsion classes whose sections `ψ` kills,
that such a class killed by a power of `D.β - b` lies in the image of `σ`, and that `ψ` kills the
section of `σ v` exactly when `v ∈ C`. Then `(star D.β - b) ^ M` maps each torsion class whose
section `ψ` kills into `σ C`. -/
lemma exists_apply_eq_conj_pow_smul_of_comp_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E]
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) {l : ℕ} [CharP k l]
    {ρ : 𝓞 E →+* k} {b : ℤ} (hb : D.β - b ∈ RingHom.ker ρ) {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {ψ : y.groupScheme ⟶ y'.groupScheme} [IsLinear ψ] {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index} {M : ℕ}
    (h_range : ∀ (s : AdelicTorsion E D.Index) (N : ℕ), (D.β - b) ^ N • s = 0 →
      e.torsionPoint s ≫ ψ = 0 → s ∈ σ.range)
    (h_tor_killed : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → l ^ M • s = 0)
    (h_ker_res : ∀ v : D.Index → ResField w.val, e.torsionPoint (σ v) ≫ ψ = 0 ↔ v ∈ C)
    (s : AdelicTorsion E D.Index) (hs : e.torsionPoint s ≫ ψ = 0) :
    ∃ v : C, σ v = (star D.β - b) ^ M • s := by
  have h_zero : e.torsionPoint ((star D.β - b) ^ M • s) ≫ ψ = 0 := by simp [hs]
  obtain ⟨v, hv⟩ :=
    h_range _ M (pow_smul_conj_pow_smul_eq_zero hβ hb (h_tor_killed s hs)) h_zero
  exact ⟨⟨v, by rwa [← h_ker_res, hv]⟩, hv⟩

/-- A place `w` good for `D` contains `D.β - b` for an integer `b` with `D.β - b` coprime to its
conjugate. -/
lemma _root_.New.PEL.IsGoodAt.exists_coprime {w : Ideal (𝓞 E)} (h_good : D.IsGoodAt w) :
    ∃ b : ℤ, D.β - b ∈ w ∧ IsCoprime (D.β - b) (star D.β - b) := by
  obtain ⟨-, p, b, -, -, hb, h_cop, -⟩ := h_good
  exact ⟨b, hb, h_cop⟩

/-- Let the torsion section of `σ t` reduce to zero at the closed point, and let
`l ^ m B * q ^ dim B` be the same for all subspaces `B` of `k_wⁿ`. If `A' ⊔ span t = A ⊔ span t`,
then the number of `v ∈ A` whose section `σ v` reduces to a given `k`-point `a`, weighted by
`l ^ m A`, equals the same number for `A'`, weighted by `l ^ m A'`. -/
private lemma pow_mul_sectionCount_eq_of_sup_span_eq {V : ValuationSubring ℂ} {π : V →+* k}
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure) {w : SplitFinPlace E}
    (σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index) {t : D.Index → ResField w.val}
    (ht_red : toUnit ((Over.map (specMap π)).obj (specOver k k)) ≫ e.torsionPoint (σ t) = 0)
    {l : ℕ} {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    (h_split : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m B * w.val.q ^ finrank (ResField w.val) B = l ^ m ⊥)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_sup : A' ⊔ (ResField w.val ∙ t) = A ⊔ (ResField w.val ∙ t))
    (a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :
    l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
      l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a := by
  classical
  -- `Φ B` reduces the sections in `B` to `k`-points. The sizes of its fibres, weighted by
  -- `l ^ m B`, depend only on its image, and adding `t` does not change that image.
  let Φ (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      B →+ ((Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :=
    .mk' (fun v ↦ toUnit _ ≫ e.torsionPoint (σ v)) (by simp [comp_add])
  have h_fibre (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      l ^ m B * sectionCount e (fun v : B ↦ σ v) a =
        if a ∈ (Φ B).range then l ^ m ⊥ / Nat.card (Φ B).range else 0 := by
    rw [← h_split B, ← card_ResField, ← natCard_eq_pow_finrank]
    exact mul_card_preimage_singleton (Φ B) (l ^ m B) a
  have h_range : (Φ A').range = (Φ A).range := by
    simpa [Φ, SetLike.ext_iff, ht_red, Submodule.mem_span_singleton,
      (algebraMap_ResField_surjective _).exists, comp_add] using
      congrArg (fun B : Submodule (ResField w.val) (D.Index → ResField w.val) ↦ (Φ B).range) h_sup
  rw [h_fibre A, h_fibre A', h_range]

/-- The kernel and rigidity steps of `New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup`.
Here `X` is a theta family of the PEL datum `D` of the CM field `E`, `k` is a field,
`ψ B : y ⟶ y' B` are linear isogenies respecting the level points, `g B` their twisted reductions,
isogenies with multiplier `l ^ M` onto rigid `x B`, and `σ` embeds `k_wⁿ` onto the torsion killed by
the kernel of `x₀.baseHom`, which holds `D.β - b` (`hb`, `h_cop`). Suppose `ψ B` kills the section
of `σ v` exactly when `v ∈ B`, `l ^ M` kills the torsion classes whose sections `ψ B` kills, those
among them killed by a power of `D.β - b` lie in the range of `σ`, `x₀` is rigid, and each `x B` has
the map `𝓞 E → k` of `x₀`. If `A`, `A'` have equal weighted section counts, then `x A' = x A`, and
some `j` with `g A' ≫ j = g A` respects the maps to the family. -/
private lemma exists_comp_eq_and_eq_of_sectionCount_eq [IsAlgClosed k] {d₀ : ℕ}
    [HasQuadSubfield d₀ E] (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    {w : SplitFinPlace E} {V : ValuationSubring ℂ} {π : V →+* k} {l : ℕ} [Fact l.Prime] [CharP k l]
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    {x₀ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    (h_rigid₀ : x₀.HasSpanningCoords) {b : ℤ} (hb : D.β - b ∈ RingHom.ker x₀.baseHom)
    (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    (hσ_inj : Function.Injective σ)
    (hσ_range : σ.range =
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ} {M : ℕ}
    {y' : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of V))}
    (e' : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (y' B).FullLevelStructure)
    {ψ : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      y.groupScheme ⟶ (y' B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (ψ B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (ψ B)]
    (h_level : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), ∀ s ∈ D.levelTorsion,
      e.torsionPoint s ≫ ψ B = (e' B).torsionPoint s)
    (h_tor_killed : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index), e.torsionPoint s ≫ ψ B = 0 → l ^ M • s = 0)
    (h_place : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index) (N : ℕ),
      (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ B = 0 → s ∈ σ.range)
    (h_ker_res : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val),
      e.torsionPoint (σ v) ≫ ψ B = 0 ↔ v ∈ B)
    {x : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of k))}
    {hx : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).IsPullbackAlong (specMap ((iterateFrobenius k l (m B)).comp π)) (y' B)}
    {g : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      x₀.groupScheme ⟶ (x B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (g B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (g B)]
    (hg : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      IsTwistedReduction hx₀ (hx B) (ψ B) (g B))
    (hg_cls : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      pull (g B).left (x B).lineBundle.picClass = l ^ M • x₀.lineBundle.picClass)
    (h_rigid : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (x B).HasSpanningCoords)
    (h_baseHom : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).baseHom = x₀.baseHom)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a) :
    ∃ j : (x A').groupScheme ⟶ (x A).groupScheme,
      g A' ≫ j = g A ∧ x A' = x A ∧ j.left ≫ (x A).toFamily.left = (x A').toFamily.left := by
  -- `l ^ M` kills the torsion sections in the kernel of `ψ C`, hence the kernel of `g C`.
  have h_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g C = 0) :
      u ≫ (l ^ M • 𝟙 x₀.groupScheme) = 0 :=
    (hg C).comp_nsmul_id_eq_zero h_rigid₀ (hg_cls C)
      (comp_nsmul_id_eq_zero_of_torsionPoint e (ψ C) (h_tor_killed C)) B u hu
  have h_conj_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g C = 0) :
      (D.β - b) ^ M • (star D.β - b) ^ M • u = 0 := by
    have h_nsmul : l ^ M • u = 0 := by simpa [comp_nsmul] using h_killed C B u hu
    exact pow_smul_conj_pow_smul_eq_zero hβ hb h_nsmul
  -- `(star D.β - b) ^ M` maps the torsion sections of the kernel of `ψ C` into `σ C`; so
  -- `(star D.β - b) ^ M • g C'` factors through `g C` when the counts agree.
  have h_factor (C C' : Submodule (ResField w.val) (D.Index → ResField w.val))
      (h_count_eq : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
        l ^ m C * sectionCount e (fun v : C ↦ σ v) a =
          l ^ m C' * sectionCount e (fun v : C' ↦ σ v) a) :
      ∃ ν : (x C).groupScheme ⟶ (x C').groupScheme,
        IsAdditive ν ∧ g C ≫ ν = (star D.β - b) ^ M • g C' :=
    (hg C).exists_comp_eq_smul (hg C') e hb h_cop
      (c := fun v : C ↦ σ v) (c' := fun v : C' ↦ σ v) hσ_inj.injOn.injective
      hσ_inj.injOn.injective (fun v ↦ hσ_range.le ⟨v, rfl⟩) (fun v ↦ hσ_range.le ⟨v, rfl⟩)
      (exists_apply_eq_conj_pow_smul_of_comp_eq_zero hβ hb (h_place C) (h_tor_killed C)
        (h_ker_res C))
      (fun v ↦ (h_ker_res C' v).2 v.property) (h_conj_killed C) h_count_eq
  obtain ⟨ν, -, hν⟩ := h_factor A A' h_count
  obtain ⟨ν', hν'_add, hν'⟩ := h_factor A' A fun a ↦ (h_count a).symm
  -- By rigidity, the two factorizations make the objects `x A'` and `x A` equal.
  exact (hg A).eq_of_conj_pow_smul_factors (hg A') e (e' A) (e' A') (h_level A) (h_level A')
    (h_rigid A) (h_rigid A') (hg_cls A) (hg_cls A') (h_killed A')
    ((h_baseHom A').trans (h_baseHom A).symm) h_cop hν hν'

end New.Variety

/-- The pointwise step of the congruence relation at the split place `w` below `π`, good for `D` and
safe, of norm `q`, where `π : V → k` is onto an algebraically closed field of characteristic `l`.
Here `E` contains the imaginary quadratic field ℚ(√−d₀), and `D.β` is its integer
`betaK d₀ = (1 + √−d₀)/2`. Let `x₀` reduce the object under the level-one point `s` with moduli
point `z`, and let `α A` be the Hecke neighbour of `z` given by `A ≤ k_wⁿ`, with
`l ^ m A = q ^ (n - dim A)` with `n = D.rank`. Then for some `W ≠ ⊥`, the reduction of `α A` twisted
by `t ↦ t ^ l ^ m A` depends only on `A ⊔ W`. -/
lemma New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup {E k : Type} {d d₀ : ℕ} [Field E]
  [CMBase E]
    {D : PEL E} {R : Subalgebra (𝓞 E) E} [HasQuadSubfield d₀ E] (U : UniversalFamily D R)
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    -- a point of level one over a valuation subring of `ℂ`
    {V : ValuationSubring ℂ} {z : ModuliPoint E D.Index d}
    {s : Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left}
    (h_point : U.family.IsPointOf 1 z s)
    -- the reduction `x₀` of the object under `s` to an algebraically closed field
    {w : SplitFinPlace E} [Field k] [IsAlgClosed k] {π : V →+* k} (hπ : Function.Surjective π)
    {x₀ : ThetaObject U.family (Spec (CommRingCat.of k))}
    (hx₀ : x₀.IsPullbackAlong (specMap π)
      (s ≫ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).hom))
    -- the place lies below the reduction map, and is good and safe
    (h_ker : w.val.asIdeal = RingHom.ker x₀.baseHom) (h_good : D.IsGoodAt w.val.asIdeal)
    (h_safe : IsSafe D.level w.val)
    -- for each subspace, a Frobenius exponent and the point of the Hecke neighbour
    {l : ℕ} [Fact l.Prime] [CharP k l]
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    {α : Submodule (ResField w.val) (D.Index → ResField w.val) →
      (Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left)}
    (h_exp : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m A = w.val.q ^ (D.rank - finrank (ResField w.val) A))
    (h_nbr : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      U.family.IsPointOf 1 (z.act ⟨invHeckeIsogeny w A, invHeckeIsogeny_mem_GUPlus w A⟩) (α A)) :
    ∃ W : Submodule (ResField w.val) (D.Index → ResField w.val), W ≠ ⊥ ∧
      Function.FactorsThrough
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦
          specMap ((iterateFrobenius k l (m A)).comp π) ≫ α A)
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦ A ⊔ W) := by
  classical
  -- Let `y` and `y' B` be the objects over `V` behind the points `s` and `α B`; `x₀` and `x B` are
  -- their reductions to `k`, the latter twisted by Frobenius. The isogeny `ψ B` from `y` to `y' B`
  -- reduces to an isogeny `g B` from `x₀` to `x B`. Its kernel depends only on the reduction of the
  -- sections in `B`, which does not change when a vector `t` whose section reduces to zero is
  -- added; then rigidity identifies the targets.
  obtain @⟨y, V_torus, inst_torus, Y_period, e, rfl⟩ := h_point
  choose y' V_tori inst_tori Y_periods e' hα_eq using fun A ↦
    (ThetaFamily.isPointOf_iff ..).mp (h_nbr A)
  -- `ψ A` has multiplier `q ^ dim A` and acts on torsion by `(invHeckeIsogeny w A)⁻¹`.
  choose hψ_ρ ψ hψ_isog hψ_lin hψ_cls hψ_ev hψ_π using fun A ↦
    e.exists_isogeny 1 (by simp [ratConj, ModuliPoint.act]) (e' A) (by simp [ModuliPoint.act])
      (invHeckeIsogeny_mem_GUPlus w A).2 isScalarFrame_invHeckeIsogeny
  -- Goodness gives an integer `b` with `D.β - b ∈ w` coprime to its conjugate.
  obtain ⟨b, hb, h_cop⟩ := h_good.exists_coprime
  -- `σ` identifies `k_wⁿ` with the `w`-torsion of `(𝔸_f / Ô)ⁿ`; an integral matrix kills `σ v`
  -- exactly when its reduction modulo `w` kills `v` (`hσ_ker`).
  choose σ hσ_inj hσ_range rep hσ_rep hσ_ker using exists_residue_torsion_emb (n := D.Index) w.val
  -- `ψ C` respects level points, `q ^ dim C` kills the torsion of its kernel, and the part of that
  -- torsion killed by a power of `D.β - b` is `w`-torsion.
  choose h_level h_q_kills h_place using fun C ↦
    torsionPoint_comp_of_heckeIsogeny (hψ_ev C) hβ h_safe h_cop hb
  rw [← hσ_range] at h_place
  simp_rw [h_ker, pointOf_hom] at h_good hb hσ_range hx₀
  -- A nonzero `w`-torsion section `σ t` reduces to zero.
  obtain ⟨_, ⟨t, rfl⟩, ht_ne, ht_red⟩ : ∃ s ∈ σ.range, s ≠ 0 ∧
      toUnit (map (specMap π) (specOver k k)) ≫ e.fullStructure.torsionPoint s = 0 := by
    rw [hσ_range]
    obtain ⟨-, h_exists_zero, -⟩ := exists_param_pow_card_eq_zero h_good e.fullStructure hx₀
    exact h_exists_zero
  -- The reduced isogenies `g B` all have multiplier `l ^ m ⊥ = q ^ n`: a factor `q ^ dim B` from
  -- `ψ B` and `l ^ m B = q ^ (n - dim B)` from Frobenius.
  have h_split (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      l ^ m B * w.val.q ^ finrank (ResField w.val) B = l ^ m ⊥ := by
    simpa [h_exp] using pow_sub_mul_pow _ B.finrank_le
  choose x hx g hg hg_cls hg_isog using fun B ↦
    exists_isTwistedReduction_isIsogeny hπ hx₀ (ψ B) (hψ_cls B) (h_split B)
  have hg_lin (B : Submodule (ResField w.val) (D.Index → ResField w.val)) : IsLinear (g B) :=
    (hg B).isLinear
  -- The torsion sections in the kernel of `ψ C`: the `w`-part is `C`, and `l ^ m ⊥` kills them all.
  have h_ker_res (C : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val) : e.fullStructure.torsionPoint (σ v) ≫ ψ C = 0 ↔ v ∈ C :=
    torsionPoint_comp_eq_zero_iff_mem (hψ_ev C) h_safe hσ_rep hσ_ker v
  have h_tor_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index)
      (hs : e.fullStructure.torsionPoint s ≫ ψ C = 0) : l ^ m ⊥ • s = 0 := by
    rw [← h_split C, mul_smul, h_q_kills C s hs, smul_zero]
  -- The line `W` is spanned by `t`; adding it does not change the weighted counts of sections.
  refine ⟨ResField w.val ∙ t, by simpa using ne_zero_of_map ht_ne, fun A' A h_sup ↦ ?_⟩
  have h_count (a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :
      l ^ m A * sectionCount e.fullStructure (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e.fullStructure (fun v : A' ↦ σ v) a :=
    pow_mul_sectionCount_eq_of_sup_span_eq e.fullStructure σ ht_red h_split h_sup a
  -- The twist by `l ^ m B`, a power of `q`, does not change the map `𝓞 E → k`.
  have h_baseHom (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      (x B).baseHom = x₀.baseHom := by
    rw [(hx B).baseHom_eq_comp, hψ_ρ, RingHom.comp_assoc, ← hx₀.baseHom_eq_comp,
      iterateFrobenius_comp_eq_of_ker_eq h_ker (h_exp B)]
  -- By rigidity the objects `x A'` and `x A` are equal, and some `j` with `g A' ≫ j = g A`
  -- respects the maps to the family.
  obtain ⟨j, hj, h_base, h_proj⟩ :=
    exists_comp_eq_and_eq_of_sectionCount_eq hβ e.fullStructure
      (e.hasSpanningCoords_of_specMap_comp_eq π hx₀)
      hb h_cop hσ_inj hσ_range (fun B ↦ (e' B).fullStructure) h_level h_tor_killed h_place h_ker_res
      hg hg_cls (fun B ↦ (e' B).hasSpanningCoords_of_specMap_comp_eq _ (hx B)) h_baseHom h_count
  -- The two points agree on the base by `h_base`, and on each section by `h_proj` and `hj`.
  have hψ_π_one : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (r : RealVectors E D.Index), e.π r ≫ ψ B = (e' B).π r := by simpa using hψ_π
  -- `↓`: `hψ_π_one` must rewrite the sections before `simp` splits the composites
  simp [fibrePower_ext_iff, hα_eq, ModuliPoint.act, ↓← hψ_π_one, -comp_left,
    ← comp_left_assoc, ← (hx _).isGroupBaseChange.pullSection_comp_assoc,
    ← (hg _).pullSection_comp, (hx _).comp_toFamily, ← h_proj, hj, hx, h_base]

end CongruenceStep

end GrhPort5

-- Lib.Shimura.Uniformisation.ModelExists
section GrhPort6

/-!
# Every full complex object is modelled on a point (g, ℓ)

From a complex point of a family of abelian schemes back to linear algebra: an object `x` over `ℂ`
with structure map `Φ v₀` (the complex embedding of `E` at the fixed infinite place `v₀`) on `𝓞 E`
and a full structure `e` (a trivialisation of all torsion, `New.ThetaObject.FullLevelStructure`) is
a complex torus described by an adelic frame `g` and a reflection `ℓ`.

* `New.Variety.exists_torusModel`: a polarised period map on `ℂ^d` for `(g, ℓ)` and a model of `x`
  on it whose torsion points are those of `e`, with `ℓ` a reflection.
* `New.Variety.exists_torusModel_of_isPeriodMap`: the same model on a given period map `Q` whose
  exponential lifts the torsion points of `e`; the frame is found from the Weil pairing of `e`.

`New.ThetaObject.TorusModel` is a model of `x` on a given polarised period map `Q`
(`New.ThetaTori.PeriodMap`). It is a uniformisation of `x.groupScheme` whose kernel is the period
lattice.

Notions from other files:
* `New.ψf`: the additive character of the finite adeles with ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for any a
  in E with x − a integral. In the code `𝐞 t` is exp(2πi t).
* `New.ThetaObject.groupScheme`: The group scheme with O_E-action of an object x over S: the
  pull-back of the abelian scheme of the family along x : S → base.
* `New.ThetaObject.baseHom`: For an object x over Spec R, the ring homomorphism O_E → R induced by x
  and the structure morphism of the base of the family to Spec O_E.
* `New.ThetaObject`: An object of the family X over a scheme T: a morphism from T to the base of X.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

open CategoryTheory NumberField Matrix FourierTransform LinearMap BilinForm Complex OrzechProperty
  Submodule ContinuousLinearMap Circle RingOfIntegers Finset

namespace New.Variety

/- `x` is an object over `ℂ` of the family `X` over `Z`, and `e` is a full structure on it. -/
variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {x : ThetaObject X (AlgebraicGeometry.Spec ⟨ℂ⟩)} (e : x.FullLevelStructure)

/-- Let `u` uniformise `x.groupScheme`, with theta coordinates `θ` of type `(B, χ)` for
`x.lineBundle`, and let the torsion point of `e` at the class of `m *ᵥ y` be `u.expMap (Q y)` for
each `y` in `Eⁿ`. Then there is a unit `ε` (from the Weil pairing of `e`) such that on vectors of
`Eⁿ`, `𝐞` of the Riemann form of `B` pulled back by `Q` is `ψf` of the form `xiForm D.ξ`,
`(a, b) ↦ D.ξ · bᴴ a` on adelic vectors (`y` enters as `frameCoords 1 y`), with the matrix
`ε mᴴ m`. -/
lemma exists_fourierChar_riemannForm_eq_ψf_xiForm {V : Type} [FinComplexSpace V]
    {m : Matrix D.Index D.Index (𝔸f E)} (u : Uniformisation x.groupScheme V)
    (Q : RealVectors E D.Index ≃L[ℝ] V)
    (h_ev : ∀ y : D.Index → E,
      e.torsionPoint (torsionClass (m *ᵥ frameCoords 1 y)) = u.expMap (Q (toRealVectors y)))
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → D.dualTorsion → ℂ}
    (h_theta : HasThetaCoords u.lattice (atGeneric u.expMap) x.lineBundle B χ θ) :
    ∃ ε : (Ô ℚ)ˣ, ∀ y z : D.Index → E,
      𝐞 (LinearMap.BilinForm.congr Q.toLinearEquiv.symm B.riemannForm (toRealVectors y)
          (toRealVectors z)) =
        ψf E (xiForm D.ξ ((finAdeleIncl ℚ E ε • mᴴ * m) *ᵥ frameCoords 1 y) (frameCoords 1 z)) := by
  obtain ⟨ε, h_pair⟩ := e.weil_pairing 1
  refine ⟨ε, fun y z ↦ ?_⟩
  -- Take `N` with `N m y`, `N m z` integral and write `y = N y'`, `z = N z'`; then `N²` kills
  -- the classes of `m y'` and `m z'`.
  obtain ⟨N, hN, h_int⟩ := exists_forall_mul_mem_Ô (m *ᵥ frameCoords 1 y ⊕ᵥ m *ᵥ frameCoords 1 z)
  have hN_int : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨y', rfl⟩ := DivisibleBy.surjective_smul (D.Index → E) ℤ hN_int y
  obtain ⟨z', rfl⟩ := DivisibleBy.surjective_smul (D.Index → E) ℤ hN_int z
  obtain ⟨hy', hz'⟩ :
      (N * N) • torsionClass (m *ᵥ frameCoords 1 y') = 0 ∧
      (N * N) • torsionClass (m *ᵥ frameCoords 1 z') = 0 := by
    simpa [← nsmul_eq_mul, smul_smul, ← torsionClass_eq_zero (n := D.Index), ← Pi.smul_def,
      mulVec_smul] using h_int
  -- lifts `Ty`, `Tz` of the translations by the two torsion points acting on sections of
  -- `x.lineBundle.pow (N * N)`
  obtain ⟨Ty, hTy⟩ := e.exists_isTranslationLift hy'
  obtain ⟨Tz, hTz⟩ := e.exists_isTranslationLift hz'
  -- the scalar by which `Ty` and `Tz` commute is the Weil pairing of the two classes
  obtain ⟨c, rfl, h_comm⟩ :=
    h_pair (N * N) (m *ᵥ frameCoords 1 y') (m *ᵥ frameCoords 1 z') hy' hz'
  specialize h_comm Ty Tz hTy hTz
  rw [h_ev] at hTy hTz
  -- the same scalar is the Riemann phase, by `lift_commutator_iff_weil_pairing`
  have h_phase : (ψf E (finAdeleIncl ℚ E ε *
        ((N * N : ℕ) * xiForm D.ξ (m *ᵥ frameCoords 1 y') (m *ᵥ frameCoords 1 z'))) : ℂ) =
      𝐞 ((N * N : ℕ) * B.riemannForm (Q (toRealVectors y')) (Q (toRealVectors z'))) := by
    simpa using (lift_commutator_iff_weil_pairing u h_theta hTy hTz).mp h_comm
  -- the factor `N²` is shared between the two arguments, and `mᴴ` moves across the form
  calc _ = 𝐞 ((N * N : ℕ) * B.riemannForm (Q (toRealVectors y')) (Q (toRealVectors z'))) := by
        simp [← nsmul_eq_mul]
    _ = ψf E (finAdeleIncl ℚ E ε * ((N * N : ℕ) *
          xiForm D.ξ (m *ᵥ frameCoords 1 y') (m *ᵥ frameCoords 1 z'))) := Circle.ext h_phase.symm
    _ = _ := by
        simp [star_trivial, xiForm, star_mulVec_dotProduct, ← nsmul_eq_mul, mul_left_comm,
          mulVec_smul, smul_mulVec]

/-- Let `R` be a real bilinear form on `(E ⊗ ℝ)ⁿ` and `M` an `n × n` matrix of finite adeles such
that `𝐞 (R y z) = ψf (ξ · zᴴ M y)` for all `y`, `z` in `Eⁿ`, where `ψf` is the standard additive
character of the finite adeles and `ξ = D.ξ`, with `Φ v₀ ξ` of zero real part and positive imaginary
part. Then `M` is the image of a matrix `β` over `E`, and `R` is the polarisation form of `β`,
namely `(y, z) ↦ Σ_v 2 Re(Φ_v(ξ) z_vᴴ Φ_v(β) y_v)` summed over the infinite places `v`. -/
lemma exists_map_eq_and_eq_polarisationForm_of_fourierChar_eq
    (R : LinearMap.BilinForm ℝ (RealVectors E D.Index)) (M : Matrix D.Index D.Index (𝔸f E))
    (h_weil : ∀ y z : D.Index → E,
      𝐞 (R (toRealVectors y) (toRealVectors z)) =
        ψf E (xiForm D.ξ (M *ᵥ frameCoords 1 y) (frameCoords 1 z))) :
    ∃ β : D.Index → D.Index → E, (of β).map (↑) = M ∧ R = polarisationForm D (of β) := by
  -- Values of `ψf` are `𝐞` of rational numbers, so `R` is rational on `Eⁿ`: `r z y` is the
  -- rational value of `R y z`.
  have h_rat (z y : D.Index → E) : ∃ q : ℚ, q = R (toRealVectors y) (toRealVectors z) := by
    obtain ⟨a, j, hj⟩ : ∃ (a : ℚ) (j : ℤ), R (toRealVectors y) (toRealVectors z) - a = j := by
      simp only [← fourierChar_eq_one_iff, AddChar.map_sub_eq_div, div_eq_one]
      exact ⟨_, h_weil y z⟩
    exact ⟨j + a, mod_cast (eq_add_of_sub_eq hj).symm⟩
  choose r hr using h_rat
  -- Trace duality: the `ℚ`-linear form `t ↦ R (ξ⁻¹ t e_j, e_i)` is `t ↦ tr (β i j * t)`.
  have h_dual (i j : D.Index) : ∃ c : E, ∀ t : E,
      Algebra.trace ℚ E (c * t) = r (Pi.single i 1) (Pi.single j (D.ξ⁻¹ * t)) := by
    let f : E →+ ℚ := AddMonoidHom.mk' (fun t ↦ r (Pi.single i 1) (Pi.single j (D.ξ⁻¹ * t)))
      (by simp [hr, mul_add, Pi.single_add, ← Rat.cast_inj (α := ℝ)])
    obtain ⟨c, hc⟩ := (toDual _ (traceForm_nondegenerate ℚ E)).surjective f.toRatLinearMap
    exact ⟨c, fun t ↦ by simpa [LinearMap.BilinForm.toDual_def, f] using LinearMap.congr_fun hc t⟩
  choose β h_tr using h_dual
  have hξ : D.ξ ≠ 0 := by
    obtain ⟨h_im_pos, -⟩ := D.xi_im_pos_and_re_eq_zero v₀
    exact ne_zero_of_map (ne_of_apply_ne im h_im_pos.ne')
  -- `ψf` separates adeles, and it is enough to test against the dense set of `t` in `E`.
  have hβ : (of β).map (↑) = M := by
    refine ext fun i j ↦ ?_
    have h_dense (t : E) :
        ψf E (algebraMap E (𝔸f E) t * (of β).map (↑) i j) =
          ψf E (algebraMap E (𝔸f E) t * M i j) := by
      simp [ψf_coe, ← map_mul, mul_comm t, xiForm, frameCoords, dotProduct, mulVec, apply_ite,
        mul_comm (M i j), ← mul_assoc, hξ, h_tr, hr, h_weil, Pi.single_apply]
    exact eq_of_forall_ψf_mul_eq (denseRange_algebraMap_finAdele.eq fun t ↦ h_dense t)
  -- By density take `y` in `Eⁿ`. By `h_weil`, `𝐞` of the linear form
  -- `R y - polarisationForm D β y` is `1` on the dense set `Eⁿ`, hence everywhere, so the form
  -- is `0`.
  have hR : R = polarisationForm D (of β) := by
    refine ext (isClosed_property denseRange_toRealVectors
      (R.eqLocus _).closed_of_finiteDimensional fun y ↦ ?_)
    refine sub_eq_zero.mp (eq_zero_of_forall_fourierChar_eq_one _ (denseRange_toRealVectors.eq ?_))
    simp [h_weil, ← hβ, 𝐞.map_sub_eq_div, ← ψf_coe, xiForm, frameCoords, dotProduct, mulVec]
  exact ⟨β, hβ, hR⟩

/-- Let `x` over `ℂ` have structure map `Φ v₀` on `𝓞 E` and full structure `e`, let `u` uniformise
`x.groupScheme` by `V`, and let `Q : (E ⊗ ℝ)ⁿ ≃ V` be a period map for `ℓ` (`i` acts as `i ℓ` at
`v₀`, as `i` elsewhere) with `u.expMap ∘ Q` `𝓞 E`-linear, sending `y` in `Eⁿ` to the torsion point
of `e` at the class of `m *ᵥ y`, and with `u.lattice` in `Q (Eⁿ)`. Then for some adelic frame `g`, a
polarised period map `Y` for `(g, ℓ)` on `V` has a model `M` of `x` with `e`'s torsion points. -/
lemma exists_torusModel_of_isPeriodMap
    (hρ : ∀ c : 𝓞 E, x.baseHom c = Φ v₀ c.val) {V : Type} [FinComplexSpace V]
    {ℓ : Matrix D.Index D.Index ℂ} {m : Matrix D.Index D.Index (𝔸f E)}
    (u : Uniformisation x.groupScheme V) (Q : RealVectors E D.Index ≃L[ℝ] V)
    (h_per : IsPeriodMap ℓ Q)
    (h_smul : ∀ (c : 𝓞 E) (w : RealVectors E D.Index),
      u.expMap (Q (cmEmbedding c.val • w)) = c • u.expMap (Q w))
    (h_ev : ∀ y : D.Index → E,
      e.torsionPoint (torsionClass (m *ᵥ frameCoords 1 y)) = u.expMap (Q (toRealVectors y)))
    (h_lat : ∀ z ∈ u.lattice, ∃ y : D.Index → E, Q (toRealVectors y) = z) :
    ∃ g : GL D.Index (𝔸f E), ∃ᵉ (Y : ThetaTori.PeriodMap D g ℓ V) (M : x.TorusModel Y),
      M.fullStructure.torsionPoint = e.torsionPoint := by
  -- Appell–Humbert: the coordinates of `x.lineBundle` are theta functions `θ` of a type `(B, χ)`
  -- with positive Riemann form; `R` is that form on `(E ⊗ ℝ)ⁿ`. The Weil pairing computes `R` on
  -- vectors of `Eⁿ` and shows that `R` is the polarisation form of a matrix `β` over `E` with
  -- image `M = ε mᴴ m`. Nondegeneracy makes `m` invertible, and `m⁻¹` is the frame.
  -- the parallelogram law, the first of the class laws of `x.lineBundle`
  obtain ⟨h_par, -⟩ := x.hasClassLaws
  obtain ⟨B, χ, θ, h_theta, h_pos⟩ := u.appell_humbert x.isProjEmbedding h_par
  obtain ⟨ε, h_weil⟩ := exists_fourierChar_riemannForm_eq_ψf_xiForm e u Q h_ev h_theta
  let R : LinearMap.BilinForm ℝ (RealVectors E D.Index) := congr Q.toLinearEquiv.symm B.riemannForm
  let M : Matrix D.Index D.Index (𝔸f E) := finAdeleIncl ℚ E ε • mᴴ * m
  obtain ⟨β, hβ, hR⟩ := exists_map_eq_and_eq_polarisationForm_of_fourierChar_eq R M h_weil
  -- The Riemann form is nondegenerate, so `β`, then `M` and its right factor `m`, are invertible.
  have hβ_inj : Function.Injective (of β).mulVec := by
    intro y z h_mulVec
    have h_eq : R (toRealVectors y) = R (toRealVectors z) :=
      ext (denseRange_toRealVectors.eq (by simp [hR, h_mulVec]))
    exact toRealVectors_injective
      (R.ker_eq_bot.mp (h_pos.nondegenerate.congr Q.toLinearEquiv.symm).ker_eq_bot h_eq)
  have hM : IsUnit M := by
    rw [← hβ]
    exact (mulVec_injective_iff_isUnit.mp hβ_inj).map (RingHom.mapMatrix _)
  obtain ⟨m, rfl⟩ : IsUnit m := isUnit_of_mul_isUnit_right hM
  -- `m⁻¹` is a frame for `β`, as `mᴴ (ε • 1) m = β`
  have h_gram : m.valᴴ * (finAdeleIncl ℚ E ε • 1) * m.val = (of β).map (algebraMap E (𝔸f E)) := by
    simp [hβ, M]
  replace h_ev (y : D.Index → E) :
      e.torsionPoint (frameTorsionClass m⁻¹ y) = u.expMap (Q (toRealVectors y)) := by
    simpa [frameCoords, frameTorsionClass] using h_ev y
  refine ⟨m⁻¹,
    { formMatrix := of β, realEquiv := Q, automorphyForm := B, isFrameFor := ⟨ε,
      gram_inv_of_gram_eq h_gram⟩
      isPeriodMap := h_per, re_symm := h_theta.isAppellHumbert.re_symm
      riemannForm_eq := congr_fun₂ hR, isPosRiemann := h_pos },
    { baseHom_eq := hρ, uniformisation := u, χ := χ, θ := θ, hasThetaCoords := h_theta
      equivariant := h_smul, level_eq := ?_, lattice_eq := ?_ }, ?_⟩
  · simp [e.levelPoints_eq, ThetaTori.PeriodMap.torsionLift, ← h_ev]
  · -- a vector of `u.lattice` is a `Q (toRealVectors y)` by `h_lat`, and `e.torsionPoint` is
    -- injective
    ext w
    suffices h_iff : u.expMap w = 0 ↔
        ∃ y : D.Index → E, u.expMap (Q (toRealVectors y)) = 0 ∧ Q (toRealVectors y) = w by
      simpa [mem_classLattice, ← e.injective.eq_iff, h_ev] using h_iff
    refine ⟨fun hw ↦ ?_, fun ⟨y, hy, hyw⟩ ↦ by rwa [← hyw]⟩
    obtain ⟨y, rfl⟩ := h_lat w ((u.eq_zero_iff w).mpr hw)
    exact ⟨y, hw, rfl⟩
  · ext
    simp [ThetaObject.TorusModel.fullStructure, ← h_ev]

/-- Let `u` uniformise `x.groupScheme` and let the real-linear map `P` lift the torsion points of
`e` on the vectors of `½ (𝓞 E)ⁿ`: for `y` in `Eⁿ` with `2 y` integral, `u.expMap (P y)` is the
torsion point of `e` at the class of `y`. Then `P (Eⁿ)` contains the lattice `u.lattice`. -/
lemma lattice_subset_range_of_expMap_eq_torsionPoint {V : Type} [FinComplexSpace V]
    (u : Uniformisation x.groupScheme V) (P : RealVectors E D.Index →ₗ[ℝ] V)
    (hP : ∀ y : D.Index → E,
      2 • y ∈ (frameTorsionClass 1).ker →
      u.expMap (P (toRealVectors y)) = e.torsionPoint (frameTorsionClass 1 y)) :
    ∀ z ∈ u.lattice, ∃ y : D.Index → E, P (toRealVectors y) = z := by
  let _ : Module ℚ V := .compHom V (algebraMap ℚ ℝ)
  -- `N` is the image of the lattice in `V` modulo the `ℚ`-subspace `P (Eⁿ)`
  let p : (D.Index → E) →ₗ[ℚ] V := (P.toAddMonoidHom.comp toRealVectors).toRatLinearMap
  let N : Submodule ℤ (V ⧸ p.range) := u.lattice.map (p.range.mkQ.restrictScalars ℤ)
  -- `N` is stable under `½`: half of a lattice vector maps to a `2`-torsion point
  -- `e.torsionPoint (frameTorsionClass 1 y)`
  have h_half : ∀ w ∈ N, (2⁻¹ : ℚ) • w ∈ N := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a : V, (2 : ℚ) • a = z := MulAction.surjective₀ (two_ne_zero' ℚ) z
    have h_tors : 2 • u.expMap a = 0 := by
      rwa [two_smul, ← map_add, ← two_smul ℚ a, ← u.eq_zero_iff]
    obtain ⟨l, hl⟩ := x.exists_apply_eq_of_torsion e.injective (u.expMap a) ⟨2, two_ne_zero, h_tors⟩
    obtain ⟨y, rfl⟩ : ∃ y : D.Index → E, frameTorsionClass 1 y = l := frameTorsionClass_surjective l
    have h_two_y : 2 • y ∈ (frameTorsionClass 1).ker := by
      simp only [LinearMap.mem_ker, ← e.injective.eq_iff, map_nsmul, hl, h_tors, map_zero]
    -- `a - P y` lies in the lattice: both map to the same point, as `P` lifts it (`hP`)
    refine ⟨a - P (toRealVectors y), ?_, by simp [p]⟩
    exact (u.eq_zero_iff _).mpr (by rw [map_sub, hP y h_two_y, hl, sub_self])
  -- `N` is finitely generated and `½` is not integral over `ℤ`, so `N = 0`
  have hN : N = ⊥ := by
    by_contra hN
    obtain ⟨k, hk⟩ : ∃ k : ℤ, algebraMap ℤ ℚ k = 2⁻¹ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_of_smul_mem_submodule N hN .of_finite (2⁻¹ : ℚ) h_half)
    simpa using congrArg Rat.den hk
  simpa [N, p, Submodule.eq_bot_iff] using hN

/-- Let `u` uniformise `x.groupScheme` by `Fin (abelianDim E D.Index) → ℂ`, and let `d` be the real
basis of `E ⊗ ℝ` (as `InfinitePlace E → ℂ`) given by an integral basis of `E`. The action of
`𝓞 E` on `x.groupScheme` lifts through `u` to an `ℝ`-linear map `G` from `E ⊗ ℝ` to the
complex-linear maps of that space: `u.expMap (G c z) = c • u.expMap z` for `c` in `𝓞 E`. -/
lemma exists_expMap_apply_cmEmbedding_eq_smul
    (u : Uniformisation x.groupScheme (Fin (abelianDim E D.Index) → ℂ))
    (d : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℝ (InfinitePlace E → ℂ))
    (hd : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 E), d i = cmEmbedding (basis E i).val) :
    ∃ G : (InfinitePlace E → ℂ) →ₗ[ℝ]
        (Fin (abelianDim E D.Index) → ℂ) →L[ℂ] Fin (abelianDim E D.Index) → ℂ,
      ∀ (c : 𝓞 E) (z : Fin (abelianDim E D.Index) → ℂ),
        u.expMap (G (cmEmbedding c) z) = c • u.expMap z := by
  -- lift each element of the integral basis to a linear map of `Fin (abelianDim E D.Index) → ℂ`,
  -- and extend `ℝ`-linearly
  have h_lift (i : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
      ∃ F : (Fin (abelianDim E D.Index) → ℂ) →L[ℂ] _, ∀ z : Fin (abelianDim E D.Index) → ℂ,
        u.expMap (F z) = basis E i • u.expMap z := by
    -- `using!`: holomorphy of the composite matches what `u.universal` asks only after unfolding
    -- `IsAddMonHom.addMonoidHom` and `HolomorphicAt`
    simpa using
      u.universal ((IsAddMonHom.addMonoidHom (basis E i • 𝟙 x.groupScheme) _).comp u.expMap)
        (by simpa only [atGeneric_eq] using! (u.immersive 0).1.comp_hom _)
  choose F hF using h_lift
  refine ⟨d.constr ℝ F, fun c z ↦ ?_⟩
  -- expand `c` in the integral basis: both sides are the same `ℤ`-combination over the basis
  rw [← (basis E).sum_repr c]
  -- the `↓` forms and `-zsmul_eq_mul` keep each coefficient a `ℤ`-multiple of `d i`, which
  -- `d.constr` sends to `F i`; with plain `sum_smul` the coefficients become products `↑r * d i`
  simp [← hd, hF, ↓sum_smul, -zsmul_eq_mul, ↓map_sum]

/-- Let `u` uniformise `x.groupScheme` by `V`, and let `Q : (E ⊗ ℝ)ⁿ ≃ V` be such that
`u.expMap ∘ Q` is `𝓞 E`-linear and lifts the torsion points of `e` on the vectors of `½ (𝓞 E)ⁿ`.
Then there is an adelic matrix `m` such that `u.expMap (Q y)` is the torsion point of `e` at the
class of `m *ᵥ y` for every `y` in `Eⁿ`. -/
lemma exists_matrix_torsionPoint_eq_expMap {V : Type} [FinComplexSpace V]
    (u : Uniformisation x.groupScheme V) (Q : RealVectors E D.Index ≃L[ℝ] V)
    (h_half : ∀ y : D.Index → E, 2 • y ∈ (frameTorsionClass 1).ker →
      u.expMap (Q (toRealVectors y)) = e.torsionPoint (frameTorsionClass 1 y))
    (h_smul : ∀ (c : 𝓞 E) (w : RealVectors E D.Index),
      u.expMap (Q (cmEmbedding c.val • w)) = c • u.expMap (Q w)) :
    ∃ m : Matrix D.Index D.Index (𝔸f E), ∀ y : D.Index → E,
      e.torsionPoint (torsionClass (m *ᵥ frameCoords 1 y)) = u.expMap (Q (toRealVectors y)) := by
  -- the points `u.expMap (Q y)` are torsion, so they are `e.torsionPoint (f y)`; `f` is
  -- `𝓞 E`-linear, so `f y` is the class of `m *ᵥ y` for an adelic matrix `m`
  have h_tors_pt (y : D.Index → E) :
      ∃ l : AdelicTorsion E D.Index, e.torsionPoint l = u.expMap (Q (toRealVectors y)) := by
    obtain ⟨k, hk, hky⟩ := exists_nsmul_adelicTorsion_eq_zero (frameTorsionClass 1 y)
    -- `-nsmul_eq_mul` keeps `k • y` a multiple by `k`, so that the linear maps pull `k` out
    exact x.exists_apply_eq_of_torsion e.injective _
      ⟨k, hk, by simpa [hky, -nsmul_eq_mul] using h_half (k • y)⟩
  choose f hf using h_tors_pt
  have hf_add (y y' : D.Index → E) : f (y + y') = f y + f y' := by
    simp [← e.injective.eq_iff, hf]
  have hf_smul (c : 𝓞 E) (y : D.Index → E) : f (c • y) = c • f y := by
    simp [← e.injective.eq_iff, hf, h_smul]
  obtain ⟨m, hm⟩ : ∃ m : Matrix D.Index D.Index (𝔸f E), ∀ y : D.Index → E,
      torsionClass (m *ᵥ frameCoords 1 y) = f y :=
    exists_matrix_torsionClass_eq ⟨⟨f, hf_add⟩, hf_smul⟩
  exact ⟨m, fun y ↦ by rw [hm, hf]⟩

/-- Let `u` uniformise `x.groupScheme` by `Fin (abelianDim E D.Index) → ℂ`, let `G` lift the action
of `𝓞 E` through `u`, and let `l j` lift the torsion point of `e` at the class of `e_j / 2`.
The real-linear map `P = ∑ j, (w ↦ G (w j) (2 l j))` lifts the torsion points of `e` on the
vectors of `½ (𝓞 E)ⁿ`: for `y` in `Eⁿ` with `2 y` integral, `u.expMap (P y)` is the torsion
point of `e` at the class of `y`. -/
lemma expMap_apply_toRealVectors_eq_torsionPoint_of_two_smul_mem_ker
    (u : Uniformisation x.groupScheme (Fin (abelianDim E D.Index) → ℂ))
    (G : (InfinitePlace E → ℂ) →ₗ[ℝ]
      (Fin (abelianDim E D.Index) → ℂ) →L[ℂ] Fin (abelianDim E D.Index) → ℂ)
    (hG : ∀ (c : 𝓞 E) (z : Fin (abelianDim E D.Index) → ℂ),
      u.expMap (G (cmEmbedding c) z) = c • u.expMap z)
    (l : D.Index → Fin (abelianDim E D.Index) → ℂ)
    (hl : ∀ j : D.Index,
      u.expMap (l j) = e.torsionPoint (frameTorsionClass 1 (Pi.single j 2⁻¹)))
    (y : D.Index → E) (hy : 2 • y ∈ (frameTorsionClass 1).ker) :
    u.expMap ((∑ j : D.Index, (coeLM ℝ).flip (2 • l j) ∘ₗ G ∘ₗ .proj j :
        RealVectors E D.Index →ₗ[ℝ] Fin (abelianDim E D.Index) → ℂ) (toRealVectors y)) =
      e.torsionPoint (frameTorsionClass 1 y) := by
  -- write `y = ∑ c j • e_j / 2` with `c j` integral
  have h_int : ∀ i : D.Index, ∃ c : 𝓞 E, (c : E) = 2 * y i := by
    simpa [ker_frameTorsionClass_one] using hy
  choose c hc using h_int
  have h_sum : y = ∑ j, c j • Pi.single j 2⁻¹ := by
    simp [funext_iff, Algebra.smul_def, hc, field, Pi.single_apply]
  simp [toRealVectors, hc, ← hG, ← hl, two_mul, congrArg (frameTorsionClass 1) h_sum]

/-- Let `u` uniformise `x.groupScheme` by `V = Fin (abelianDim E D.Index) → ℂ`. A real-linear map
`P` from `(E ⊗ ℝ)ⁿ` to `V` whose image of `Eⁿ` contains the lattice `u.lattice` is bijective: the
lattice spans `V`, and the two real dimensions agree. -/
lemma bijective_of_lattice_subset_range
    (u : Uniformisation x.groupScheme (Fin (abelianDim E D.Index) → ℂ))
    (P : RealVectors E D.Index →ₗ[ℝ] Fin (abelianDim E D.Index) → ℂ)
    (h_lat : ∀ z ∈ u.lattice, ∃ y : D.Index → E, P (toRealVectors y) = z) :
    Function.Bijective P := by
  have hP_onto : P.range = ⊤ := by
    -- the lattice spans `V` over `ℝ`
    refine eq_top_mono (span_le.mpr fun z hz ↦ ?_) (IsZLattice.span_top (K := ℝ) (L := u.lattice))
    obtain ⟨y, hy⟩ := h_lat z hz
    exact ⟨toRealVectors y, hy⟩
  have h_finrank : Module.finrank ℝ (RealVectors E D.Index) ≤
      Module.finrank ℝ (Fin (abelianDim E D.Index) → ℂ) := by
    simp [abelianDim.eq_1 E, mul_assoc, Module.finrank_pi_fintype]
  exact bijective_of_surjective_of_finrank_le P (range_eq_top.mp hP_onto) h_finrank

/-- Let `Q : (E ⊗ ℝ)ⁿ ≃ V` carry the action of `E ⊗ ℝ` on `(E ⊗ ℝ)ⁿ` to an action `G` on `V`, and
let `Q Y` be an eigenvector of `G` with eigenvalue `c v₀` for each `c`. Suppose that `Im Φ(β) ≠ 0`
for `β = D.β`, and that `G (star β) - Φ(β)` (through `x.baseHom`, which is `Φ v₀` on `𝓞 E`) sends
`Q w` to `(η ⬝ᵥ w_{v₀}) • Q Y` for a vector `η`. Then `Q` is a period map (`i` acts as `i ℓ` at
`v₀`, as `i` elsewhere) for the matrix `ℓ = (Y · v₀) η'ᵀ - 1`, where `η' = (I / Im Φ(β)) η`. -/
lemma isPeriodMap_vecMulVec_sub_one_of_sub_smul_eq
    (hρ : ∀ c : 𝓞 E, x.baseHom c = Φ v₀ c.val)
    {V : Type} [FinComplexSpace V] (G : (InfinitePlace E → ℂ) →ₗ[ℝ] V →L[ℂ] V)
    (Q : RealVectors E D.Index ≃L[ℝ] V)
    (hQ : ∀ (c : InfinitePlace E → ℂ) (w : RealVectors E D.Index), Q (c • w) = G c (Q w))
    (Y : RealVectors E D.Index) (hGY : ∀ c : InfinitePlace E → ℂ, G c (Q Y) = c v₀ • Q Y)
    (hβ : (Φ v₀ D.β.val).im ≠ 0) (η : D.Index → ℂ)
    (h_rank : ∀ w : RealVectors E D.Index,
      G (cmEmbedding (star D.β)) (Q w) - x.baseHom D.β • Q w = (η ⬝ᵥ (w · v₀)) • Q Y) :
    IsPeriodMap (vecMulVec (Y · v₀) ((Complex.I / (Φ v₀ D.β.val).im : ℂ) • η) - 1) Q := by
  refine fun w ↦ Q.eq_symm_apply.mp (ext fun j v ↦ ?_)
  -- Read `h_rank w` in coordinates, with `Φ(β) • Q w` split into real and imaginary parts: the
  -- terms with `Re Φ(β)` cancel, and dividing by `Im Φ(β) ≠ 0` solves for `Q⁻¹ (I • Q w)`.
  have h_single (a : ℂ) : a • Q Y = Q ((Pi.single v₀ a : InfinitePlace E → ℂ) • Y) := by
    simp [hQ, hGY]
  have h_coord :
      Q.symm (G (cmEmbedding (star D.β)) (Q w) - x.baseHom D.β • Q w) j v =
        Q.symm ((η ⬝ᵥ (w · v₀)) • Q Y) j v := by rw [h_rank w]
  by_cases hv : v = v₀
  · -- after `simp`, both sides are pairs of real linear equations in `Q⁻¹ (I • Q w) j v₀`
    simp [← hQ, h_single, hv, hρ, vecMulVec_mulVec, Complex.ext_iff,
      smul_eq_re_smul_add_im_smul (Φ v₀ _),
      sub_mulVec, smul_mulVec] at h_coord ⊢
    grind
  · -- away from `v₀` the same equations say `Q⁻¹ (I • Q w) j v = I • w j v`
    simp [D.emb_beta_eq_of_ne, ← hQ, h_single, hv, hρ, Complex.ext_iff,
      smul_eq_re_smul_add_im_smul (Φ v₀ _), sub_eq_zero] at h_coord ⊢
    grind

/-- Let `x` be an object over `ℂ` whose structure map on `𝓞 E` is `Φ v₀` (`hρ`), with full
structure `e`. Then there are an adelic frame `g`, a complex matrix `ℓ` and a dimension `d` such
that `x` has a model `m` on a polarised period map `Y` for `(g, ℓ)` on `ℂ^d`, whose torsion points
are those of `e`, and `ℓ` is a reflection: `ℓ = u wᵀ - 1` for vectors `u`, `w` with `w ⬝ᵥ u = 2`, so
`ℓ` fixes the line of `u` and is `-1` on the kernel of `w`. -/
lemma exists_torusModel
    (hρ : ∀ c : 𝓞 E, x.baseHom c = Φ v₀ c.val) :
    ∃ (g : GL D.Index (𝔸f E)) (ℓ : Matrix D.Index D.Index ℂ) (d : ℕ),
      ∃ᵉ (Y : ThetaTori.PeriodMap D g ℓ (Fin d → ℂ)) (m : x.TorusModel Y),
      m.fullStructure.torsionPoint = e.torsionPoint ∧ IsReflection ℓ := by
  -- Uniformise `x.groupScheme` by `V = Fin (abelianDim E D.Index) → ℂ` and lift the action of `𝓞 E`
  -- to an action `G` of `E ⊗ ℝ` on `V`. The `2`-torsion points given by `e` define a
  -- `G`-equivariant isomorphism `Q : (E ⊗ ℝ)ⁿ → V`. By `X.signature`, the complex structure pulled
  -- back by `Q` is given by a reflection at `v₀`; then `exists_torusModel_of_isPeriodMap` gives the
  -- model.
  obtain ⟨u⟩ := x.isProjEmbedding.nonempty_uniformisation x.smoothOfRelativeDimension
  -- an integral basis of `E` is a real basis of `E ⊗ ℝ`
  obtain ⟨d, hd⟩ :
      ∃ d : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℝ (InfinitePlace E → ℂ),
        ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 E), d i = cmEmbedding (basis E i).val :=
    exists_mixedEquiv.imp' (mixedEmbedding.latticeBasis E).map (by aesop)
  have hβ : (Φ v₀ D.β.val).im ≠ 0 := by simpa [conj_eq_iff_im] using D.emb_star_beta_ne
  -- a Lie chart of `x.groupScheme` in which the signature condition `h_rk` holds
  obtain ⟨U, z_chart, m_chart, h_jac, h_rk⟩ := X.signature 0 x
  obtain ⟨G, hG⟩ := exists_expMap_apply_cmEmbedding_eq_smul u d hd
  -- `P` sends the `j`-th unit vector to twice a lift `l j` of the point `e.torsionPoint (e_j / 2)`
  choose l hl using fun j : D.Index ↦
    u.surjective (e.torsionPoint (frameTorsionClass 1 (Pi.single j 2⁻¹)))
  let P : RealVectors E D.Index →ₗ[ℝ] Fin (abelianDim E D.Index) → ℂ :=
    ∑ j, (coeLM ℝ).flip (2 • l j) ∘ₗ G ∘ₗ .proj j
  -- on vectors of `½ (𝓞 E)ⁿ`, `P` lifts the torsion points of `e`
  have hP := expMap_apply_toRealVectors_eq_torsionPoint_of_two_smul_mem_ker e u G hG l hl
  -- so `P (Eⁿ)` contains the lattice, and `P` is bijective
  have h_lat : ∀ z ∈ u.lattice, ∃ y : D.Index → E, P (toRealVectors y) = z :=
    lattice_subset_range_of_expMap_eq_torsionPoint e u P hP
  let Q : RealVectors E D.Index ≃L[ℝ] Fin (abelianDim E D.Index) → ℂ := (LinearEquiv.ofBijective P
    (bijective_of_lattice_subset_range u P h_lat)).toContinuousLinearEquiv
  have hG_mul : ∀ c c' : InfinitePlace E → ℂ, G (c * c') = G c * G c' := by
    refine G.map_mul_iff.mpr (ext_basis d d fun i j ↦ u.linear_ext ?_)
    simp [← map_mul, mul_smul, hd, hG]
  have hQ (c : InfinitePlace E → ℂ) (w : RealVectors E D.Index) : Q (c • w) = G c (Q w) := by
    simp [Q, P, hG_mul]
  -- the signature condition: `Q Y ≠ 0` is an eigenvector of `G` on `𝓞 E` (`hY_eigen`), and
  -- `G (star β) w - Φ(β) • w = ξ w • Q Y` for a linear form `ξ` on `V` (`hξ`); here `β = D.β`
  obtain ⟨Y, hY, hY_eigen, ξ, hξ⟩ := Q.surjective.exists.mp
    ((u.hasSignature_iff hG h_jac x.isGroupBaseChange (by simp) (ρ := x.baseHom)).mp h_rk)
  have hGY (c : InfinitePlace E → ℂ) : G c (Q Y) = c v₀ • Q Y := by
    rw [← d.sum_repr c]
    simp [sum_smul, mul_smul, hd, hY_eigen, hρ]
  let η (j : D.Index) : ℂ := ξ (Q (Pi.single j 1))
  -- apply `G (w k)` to `hξ` at the `k`-th unit vector and sum over `k`
  have h_rank (w : RealVectors E D.Index) :
      G (cmEmbedding (star D.β)) (Q w) - x.baseHom D.β • Q w = (η ⬝ᵥ (w · v₀)) • Q Y := by
    have h_sum :
        ∑ k, G (w k) (G (cmEmbedding (star D.β)) (Q (Pi.single k 1)) -
            x.baseHom D.β • Q (Pi.single k 1)) =
          ∑ k, G (w k) (ξ (Q (Pi.single k 1)) • Q Y) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (G (w k)) (by simpa using hξ (Q (Pi.single k 1)))
    simpa [η, hGY, ← hQ, smul_comm (w _), ← map_sum, ← smul_sum, smul_smul (ξ _),
      ← dotProduct.eq_1, ← pi_eq_sum_univ', ← sum_smul] using h_sum
  have h_smul (c : 𝓞 E) (w : RealVectors E D.Index) :
      u.expMap (Q (cmEmbedding c.val • w)) = c • u.expMap (Q w) := by simp [hQ, hG]
  -- `u.expMap ∘ Q` sends `y` to the torsion point of `e` at the class of `m *ᵥ y`
  obtain ⟨m, h_ev⟩ := exists_matrix_torsionPoint_eq_expMap e u Q hP h_smul
  -- the reflection fixes the line of `Y · v₀`; its linear form is a multiple of `η`
  let η' : D.Index → ℂ := (Complex.I / (Φ v₀ D.β.val).im : ℂ) • η
  have h_two : η' ⬝ᵥ (Y · v₀) = 2 := by
    -- `h_rank` at `Y` gives `η ⬝ᵥ (Y · v₀) = conj Φ(β) - Φ(β) = -2 * I * Im Φ(β)`
    have h_Y : Φ v₀ (star D.β.val) - Φ v₀ D.β.val = η ⬝ᵥ (Y · v₀) := by
      simpa [smul_left_inj, hGY, hρ, hY, ← sub_smul] using h_rank Y
    simp [η', ← h_Y, Complex.ext_iff, ← two_mul, field]
  have h_per : IsPeriodMap (vecMulVec (Y · v₀) η' - 1) Q :=
    isPeriodMap_vecMulVec_sub_one_of_sub_smul_eq hρ G Q hQ Y hGY hβ η h_rank
  obtain ⟨g, period, model, h_model⟩ := exists_torusModel_of_isPeriodMap e hρ u Q h_per h_smul h_ev
    h_lat
  exact ⟨g, _, abelianDim E D.Index, period, model, h_model, (Y · v₀), η', h_two, rfl⟩

end New.Variety

end GrhPort6
