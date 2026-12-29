module

public import GrhPort.G694_10
public import GrhPort.G404_7
public import GrhPort.G418_11
public import GrhPort.G441_8
public import GrhPort.G649_10
public import GrhPort.G461_8
public import GrhPort.G638_11
public import Lib.Base
public import GrhPort.G482_10
public import GrhPort.G659_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.UpperBound.Divisibility.MarkedPrimes
section GrhPort0

/-!
# Marked primes above `p`, full marks and the scaled Hecke operator

Fix a prime `p` and an embedding `ι : ℂ → ℂ_[p]`. Each infinite place of `E` then induces a prime
above `p`. A finite set `Λ` of such primes is marked if it is disjoint from its conjugate and each
member is induced by an a-place; the definition also asks that `p` be exceptional and below `x₁`.
A *full mark* is a marked set that contains, for each a-place, the prime it induces or the
conjugate of that prime.
This file shows that a full mark exists and defines, with `A_𝔩` the number
`New.Data.heckeScalingExponent` of a prime `𝔩`, a scaled Hecke operator on the space
`D.SourceForm` of source forms.

## Main definitions and results

* `New.Data.IsFullMark`: a marked set that meets each pair of a prime induced by an a-place and its
  conjugate.
* `New.Data.exists_isFullMark`: a full mark exists for every exceptional `p < x₁`.
* `New.Data.IsMarked.scaledHeckeOperator`: the operator `p ^ A_𝔩 • T_{𝔩,𝔯}` at a marked prime, on
  the space of source forms.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.placeOfEmb`: The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric
  normed field over `ℚ_p`: the centre on the integers of `E` of the valuation ring
  `{x : E | ‖σ x‖ ≤ 1}`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
* `New.Data.lowColumns`: the number of columns at `τ` of height below `n_{j+1}` and different
  from `1`.
-/

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

/-- The prime of `E` above `p` induced by the embedding `ι ∘ σ` of `E` into `ℂ_p`, where the
infinite place `σ` is read as the embedding of `E` into `ℂ` that the CM type selects. -/
def inducedPlace (σ : D.Φ) : FinPlace D.E := placeOfEmb (ιₚ.comp (Φ σ))

/-- A marked set of primes of `E` at `ι`: `Λ` is disjoint from its complex conjugate, and each prime
of `Λ` is induced by an a-place. Moreover `p` is exceptional and below `x₁`. -/
structure IsMarked where
  /-- `Λ` is disjoint from its complex conjugate. -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- Each prime of `Λ` is induced by an a-place. -/
  induced_by_aPlace : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, inducedPlace τ = l
  /-- `p` is below `x₁` and `χ_K(p) ≠ 1`. -/
  isSmallNonsplit : D.IsSmallNonsplit p

/-- A full mark: a marked set that contains, for each a-place `τ`, the prime induced by `τ` or its
conjugate. -/
structure IsFullMark extends D.IsMarked Λ where
  /-- For each a-place, `Λ` contains its induced prime or the conjugate of that prime. -/
  mem_or_star_mem : ∀ τ ∈ D.aPlaces, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ

/-- The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. -/
abbrev integralSourceForms : Submodule embValRing D.SourceForm :=
  (integralFormsAt D.SourceForm 1).comap (D.SourceForm.subtype.restrictScalars embValRing)

open scoped Classical in
/-- The places inducing a prime of `Λ`: the infinite places of `E` whose induced prime above `p`
lies in `Λ`. -/
abbrev placesInducing : Finset D.Φ := {σ : D.Φ | inducedPlace σ ∈ Λ}

open scoped Classical in
/-- The places inducing the conjugate of a prime of `Λ`: the infinite places of `E` whose induced
prime above `p` is conjugate to a prime of `Λ`. -/
abbrev placesInducingConj : Finset D.Φ := {σ : D.Φ | star (inducedPlace σ) ∈ Λ}

open scoped Classical in
/-- The number `A_𝔩`: the integer `D.a` times the number of a-places (places of class `1` modulo
`q₀`) that induce the prime `𝔩` at `ι`. -/
def heckeScalingExponent (l : FinPlace D.E) : ℕ := D.a * #{τ ∈ D.aPlaces | inducedPlace τ = l}

/-- The numbers `A_𝔩` for `𝔩 ∈ Λ` add up to `a` times the number of a-places whose induced prime
lies in `Λ`. -/
lemma sum_heckeScalingExponent : ∑ l ∈ Λ,
  heckeScalingExponent l = D.a * #(D.aPlaces ∩ placesInducing Λ) := by
  classical
  simp only [heckeScalingExponent, ← mul_sum, inter_filter, inter_univ]
  -- The `convert` only matches the decidability instances of the two filters.
  convert congrArg (D.a * ·) (sum_card_fiberwise_eq_card_filter D.aPlaces Λ inducedPlace) using 4

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open Finset Parameters Real Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

/-- An exceptional prime is inert in `K`: its Legendre symbol `(p/d)` is `-1`. -/
lemma IsExceptional.chiK_eq_neg_one {p : ℕ} (h : D.IsExceptional p) : chiK P.d p = -1 := h.1

/-- For an exceptional prime `p` the order `o₀` of `-p` modulo `q₀` is odd. -/
lemma IsExceptional.odd_o₀ {p : ℕ} (h : D.IsExceptional p) : Odd (D.o₀ p) := by
  grind [IsExceptional]

/-- `D.ceilLogLifts p`, the least natural number `k` with `m ≤ p ^ k`, is at most `D.towerExp`, the
exponent `s` with `2 ^ s = m ^ 22`. -/
lemma ceilLogLifts_le_towerExp : D.ceilLogLifts p ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  refine clog_le_of_le_pow (hm.trans_le ?_)
  exact (Nat.pow_le_pow_right two_pos (by lia)).trans (Nat.pow_le_pow_left hq.out.two_le D.towerExp)

/-- The least `r` with `m ≤ p ^ r` is at most `l₀`, the least power of `3` above `27 s`, because
`m ≤ 2 ^ l₀`. -/
lemma ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp := by
  refine clog_le_of_le_pow ?_
  calc D.m ≤ D.m ^ 594 := Nat.le_self_pow (by norm_num) _
    _ ≤ 2 ^ l₀ D.towerExp := D.m_pow_le_two_pow_l₀
    _ ≤ p ^ l₀ D.towerExp := Nat.pow_le_pow_left hq.out.two_le _

/-- The number `ceilLogLifts p`, the least `𝔯` with `m ≤ p ^ 𝔯`, is bounded in order of magnitude by
`log (log x₁)`: it is at most `s` (`ceilLogLifts_le_towerExp`). -/
instance : D.HasLogUpper (D.ceilLogLifts p) (Real.log D.logX₁) :=
  D.hasLogUpper_of_le (A := D.towerExp) ceilLogLifts_le_towerExp

/-- If `2 ^ s` divides a product of two natural numbers, where `2 * e < s`, and `2 ^ (e + 1)` does
not divide the first factor, then `2 ^ (e + 1)` divides the second. -/
lemma two_pow_dvd_right_of_dvd_mul {e s q o : ℕ} (hs : 2 * e < s) (h_dvd : 2 ^ s ∣ q * o)
    (hq : ¬2 ^ (e + 1) ∣ q) : 2 ^ (e + 1) ∣ o := by
  -- Compare `2`-adic valuations: that of `q` is at most `e`, that of `q * o` at least `s`.
  simp only [padicValNat_dvd_iff, mul_eq_zero, not_or, not_le] at h_dvd hq ⊢
  grind [padicValNat.mul]

/-- Let `p` be an exceptional prime: inert in `K = ℚ(√-d)`, not congruent to `±1` modulo the number
`m` of lifts, and such that the order `o₀` of `-p` modulo `q₀` is odd and at most `ceilLogLifts p`,
the least `r` with `m ≤ p ^ r`. Then the power of two `m` divides the order of `D.placeOfInt (-p)`,
the class of `-p` in the group `Gal(E/K) = (ℤ/q₁)ˣ` of infinite places of `E = K(ζ_{q₁})`. -/
lemma IsExceptional.m_dvd_orderOf (h : D.IsExceptional p) : D.m ∣ orderOf (D.placeOfInt (-p)) := by
  -- With `o` the order of `-p`, lifting the exponent gives `2 ^ s ∣ (-p ± 1) * o`. Here `m` is a
  -- power of `2`, `2 ^ s = m ^ 22` and `m` does not divide `p ± 1`, so `m` divides `o`.
  obtain ⟨e, (hm : D.m = 2 ^ (e + 1)), (hs : D.towerExp = (e + 1) * 22)⟩ := D.exists_m_eq_two_pow
  obtain ⟨(h_inert : chiK P.d p = -1), (h_not_pm_one : ¬D.IsPlusMinusOneModLifts p), -⟩ := h
  set o : ℕ := orderOf (D.placeOfInt (-p))
  have h_not_dvd : ¬p ∣ P.q₁ 0 := by grind [not_dvd_q₁_mul_d_of_inert h_inert (s := 0)]
  have h_pow : ((-p : ℤ) : ZMod (2 ^ (D.towerExp + 1))) ^ o = 1 := by
    rw [← placeClass_placeOfInt (h_dvd := two_pow_dvd_q₁)
        (isCoprime_q₀_of_not_dvd h_not_dvd).neg_left,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  obtain ⟨h_sub, h_add⟩ : ¬2 ^ (e + 1) ∣ p - 1 ∧ ¬2 ^ (e + 1) ∣ p + 1 := by
    simpa [IsPlusMinusOneModLifts, hm] using h_not_pm_one
  have hp_one : 1 ≤ p := hq.out.one_le
  rw [hm]
  rcases two_pow_dvd_or_of_pow_eq_one (orderOf_pos _) h_pow with h_dvd | h_dvd <;>
    rw [hm, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at *
  · rw [show ((-p : ℤ) - 1).natAbs = p + 1 by lia] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul (by lia) h_dvd h_add
  · rw [show ((-p : ℤ) + 1).natAbs = p - 1 by lia] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul (by lia) h_dvd h_sub

/-- For an exceptional prime `p`, every prime `w` of `E` above `p` has norm `p ^ o`, where `o` is
the order of the place named by `-p`. -/
lemma IsExceptional.q_eq_pow_orderOf (h : D.IsExceptional p) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    w.q = p ^ orderOf (D.placeOfInt (-p)) := by
  rw [q_eq_pow_lcm_of_inert hw h.chiK_eq_neg_one,
    Nat.lcm_eq_left (D.m_even.two_dvd.trans h.m_dvd_orderOf)]

/-- For an exceptional prime `p`, no prime `w` of `E` above `p` is equal to its complex
conjugate. -/
lemma IsExceptional.star_ne (h : D.IsExceptional p) {w : FinPlace D.E} (hw : ↑p ∈ w.asIdeal) :
    star w ≠ w := by
  -- The places that send `w` to its conjugate are the odd powers of `-p`. The order of `-p` is
  -- even, so the identity is not one of them.
  intro h_eq
  -- The action on primes is a bare `SMul`, so `one_smul` does not apply.
  have h_one : (1 : D.Φ) • w = w := (smul_eq_self_iff_of_inert hw h.chiK_eq_neg_one).2 ⟨0, by simp⟩
  obtain ⟨i, hi_eq, hi_odd⟩ : ∃ i : ℕ, 1 = D.placeOfInt (-p) ^ i ∧ Odd i :=
    (smul_eq_star_iff_of_inert hw h.chiK_eq_neg_one).1 (h_one.trans h_eq.symm)
  exact hi_odd.not_two_dvd_nat
    ((D.m_even.two_dvd.trans h.m_dvd_orderOf).trans (orderOf_dvd_of_pow_eq_one hi_eq.symm))

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N := by
  have hN : D.x₁ ≤ D.N := D.le_of_hasLogBound
  have hg (i : Fin 2) : D.x₁ ≤ D.levelPrime i := D.le_of_hasLogBound
  have h_ne : p ≠ D.levelPrime 0 ∧ p ≠ D.levelPrime 1 ∧ p ≠ D.N := by grind [h.1]
  grind [M, hq.out, levelPrime_prime, N_prime, Nat.Prime.dvd_mul, Nat.prime_dvd_prime_iff_eq]

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

/-- The prime induced by an infinite place lies above `p`. -/
lemma p_mem_inducedPlace (σ : D.Φ) : ↑p ∈ (D.inducedPlace σ).asIdeal := natCast_mem_placeOfEmb _

/-- Multiplying `σ` by `τ` pulls the induced prime back along `τ` in `Gal(E/K)`, that is, moves it
by `τ⁻¹`. The action `•` of infinite places on primes is this pullback. -/
lemma inducedPlace_mul (σ τ : D.Φ) : D.inducedPlace (σ * τ) = τ • inducedPlace σ := by
  ext
  simp [inducedPlace, phi_mul]

/-- For p inert in K and e odd, the prime induced by (−p^e)σ is the conjugate of the prime
induced by σ. -/
lemma inducedPlace_neg_pow_mul_of_odd (h_inert : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : D.Φ) :
    D.inducedPlace (D.placeOfInt (-p ^ e) * σ) = star (inducedPlace σ) := by
  rw [mul_comm, inducedPlace_mul]
  exact (smul_eq_star_iff_of_inert (D.p_mem_inducedPlace σ) h_inert).2
    ⟨e, by rw [placeOfInt_pow, he.neg_pow], he⟩

/-- Let `p` be a prime below the cut-off `x₁` that is exceptional: `(p/d) = -1`, `p ≢ ±1` modulo
`m`, and the order of `-p` modulo `q₀` is odd and at most `ceilLogLifts p`, the least `r` with
`m ≤ p ^ r`. Then there is a full mark: a finite set of primes of `E` induced by a-places and
disjoint from its conjugate, which contains `𝔩` or its conjugate for each prime `𝔩` induced by an
a-place. -/
lemma exists_isFullMark (hp_lt : p < D.x₁) (h_exceptional : D.IsExceptional p) :
    ∃ Λ : Finset (FinPlace D.E), D.IsFullMark Λ := by
  -- Take the primes induced by a-places that are smaller than their conjugates, for some linear
  -- order on the primes.
  obtain ⟨(_ : LinearOrder (FinPlace D.E)), -⟩ := exists_wellFoundedLT (FinPlace D.E)
  refine ⟨{l ∈ D.aPlaces.image inducedPlace | l < star l}, ?_, fun τ hτ ↦ ?_⟩
  · exact
      { star_notMem := by grind [star_star]
        isExceptional := h_exceptional
        induced_by_aPlace := by grind
        isSmallNonsplit := ⟨hp_lt, by simp [h_exceptional.chiK_eq_neg_one]⟩ }
  -- As `o₀` is odd, `-p ^ o₀ * τ` is an a-place that induces the conjugate prime.
  have h_aPlace : D.placeOfInt (-p ^ D.o₀ p) * τ ∈ D.aPlaces :=
    (D.placeOfInt_mul_mem_aPlaces_iff h_exceptional.odd_o₀ τ hτ).2 dvd_rfl
  have h_conj : inducedPlace (D.placeOfInt (-p ^ D.o₀ p) * τ) = star (inducedPlace τ) :=
    D.inducedPlace_neg_pow_mul_of_odd h_exceptional.chiK_eq_neg_one h_exceptional.odd_o₀ τ
  have h_star : star (inducedPlace τ) ≠ inducedPlace τ :=
    h_exceptional.star_ne (D.p_mem_inducedPlace τ)
  grind [star_star]

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- Let `p` be a prime with `(p/d) = -1`. Two places induce the same prime or conjugate primes
exactly when they differ by a power of `D.placeOfInt (-p)`, the place of the class of `-p` modulo
`q₁`. -/
lemma inducedPlace_eq_or_star_iff (h_inert : chiK P.d p = -1) (σ τ : D.Φ) :
    D.inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔
      ∃ i : ℕ, σ = D.placeOfInt (-p) ^ i * τ := by
  -- Even powers of `-p` fix a prime above `p` (`smul_eq_self_iff_of_inert`), odd powers conjugate
  -- it.
  have h_div : inducedPlace σ = (σ / τ) • inducedPlace τ := by
    rw [← inducedPlace_mul, mul_div_cancel]
  rw [h_div, smul_eq_self_iff_of_inert (D.p_mem_inducedPlace τ) h_inert,
    smul_eq_star_iff_of_inert (D.p_mem_inducedPlace τ) h_inert]
  grind [Nat.even_or_odd, div_eq_iff_eq_mul]

/-- The properties of the orbits of the place named by `-p` that hold at an exceptional prime `p`.
Write `o₀ = D.o₀ p` for the order of `-p` modulo `q₀`, `o` for the order of the place named by `-p`,
`r = D.ceilLogLifts p` for the least number with `m ≤ p ^ r`, `l₀` for the least power of `3` above
`27 s`, where `2 ^ s = m ^ 22`, and `w_τ` for the prime above `p` induced by the infinite place
`τ`. -/
structure HasExceptionalOrbits (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop where
  /-- `o₀` is odd. -/
  odd_o₀ : Odd (D.o₀ p)
  /-- `o₀ ≤ r`. -/
  o₀_le_ceilLogLifts : D.o₀ p ≤ D.ceilLogLifts p
  /-- `r ≤ l₀`. -/
  ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp
  /-- `m` divides `o`. -/
  m_dvd_orderOf : D.m ∣ orderOf (D.placeOfInt (-p))
  /-- Each `w_τ` has norm `p ^ o`. -/
  q_inducedPlace : ∀ τ : D.Φ, (D.inducedPlace τ).q = p ^ orderOf (D.placeOfInt (-p))
  /-- For odd `e`, the place `(-p ^ e) τ` induces the conjugate of `w_τ`. -/
  inducedPlace_neg_pow_mul : ∀ τ : D.Φ, ∀ e : ℕ, Odd e →
    D.inducedPlace (D.placeOfInt (-p ^ e) * τ) = star (D.inducedPlace τ)
  /-- The conjugate of `w_τ` differs from `w_τ`. -/
  star_ne : ∀ τ : D.Φ, star (D.inducedPlace τ) ≠ D.inducedPlace τ
  /-- The places that induce `w_τ` or its conjugate are the `(-p) ^ i τ`. -/
  eq_or_star_iff : ∀ σ τ : D.Φ,
    D.inducedPlace σ = D.inducedPlace τ ∨ D.inducedPlace σ = star (D.inducedPlace τ) ↔
      ∃ i : ℕ, σ = D.placeOfInt (-p) ^ i * τ

/-- Let `p` be an exceptional prime: `(p/d) = -1`, `p ≢ ±1` modulo `m`, and the order `o₀` of `-p`
modulo `q₀` is odd and at most `r = ceilLogLifts p`, the least number with `m ≤ p ^ r`. Then the
properties of `New.Data.HasExceptionalOrbits` hold: `o₀ ≤ r ≤ l₀`, the least power of `3` above
`27 s` with `2 ^ s = m ^ 22`. The order `o` of the place named by `-p` is a multiple of `m`. The
prime `w_τ = inducedPlace τ` of `E` above `p` induced by an infinite place `τ` has absolute norm
`p ^ o` and differs from its conjugate, which is induced by `(-p ^ e) τ` for odd `e`. The places
that induce `w_τ` or its conjugate are the `(-p) ^ i τ`. -/
theorem IsExceptional.hasExceptionalOrbits (h : D.IsExceptional p) :
    D.HasExceptionalOrbits p where
  odd_o₀ := h.odd_o₀
  o₀_le_ceilLogLifts := by grind [IsExceptional]
  ceilLogLifts_le_l₀ := ceilLogLifts_le_l₀
  m_dvd_orderOf := h.m_dvd_orderOf
  q_inducedPlace τ := h.q_eq_pow_orderOf (D.p_mem_inducedPlace τ)
  inducedPlace_neg_pow_mul τ _ he := D.inducedPlace_neg_pow_mul_of_odd h.chiK_eq_neg_one he τ
  star_ne τ := h.star_ne (D.p_mem_inducedPlace τ)
  eq_or_star_iff := inducedPlace_eq_or_star_iff h.chiK_eq_neg_one

/-! ### Properties of marked sets -/

/-- A marked set has at most `f` primes, `f` being the number of infinite places of `E`: each of its
primes is induced by one of them. -/
lemma IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f :=
  card_le_card_of_surjOn inducedPlace fun l hl ↦
    (h.induced_by_aPlace l hl).imp fun τ hτ ↦ ⟨mem_univ τ, hτ.2⟩

/-- For a marked set `Λ`, the prime `p` divides neither `D.M` nor `D.M * D.N`, and differs
from `N`. -/
lemma IsMarked.not_dvd_M_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  h.isSmallNonsplit.not_dvd_M_mul_N

/-- If `Λ` is a marked set above `p`, multiplying a place by the place named by `-p` conjugates the
induced prime, because `p` is inert in `K`. -/
lemma IsMarked.inducedPlace_placeOfInt_neg_mul (h : D.IsMarked Λ) (σ : D.Φ) :
    inducedPlace (D.placeOfInt (-p) * σ) = star (inducedPlace σ) := by
  simpa using D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one odd_one σ

/-- For a marked set `Λ` and odd `e`, multiplication by the place named by `-p ^ e` carries the
places whose conjugate induced prime lies in `Λ` onto the places whose induced prime lies in `Λ`. -/
lemma IsMarked.neg_pow_mul_mem_placesInducing_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    D.placeOfInt (-p ^ e) * σ ∈ placesInducing Λ ↔ σ ∈ placesInducingConj Λ := by
  simp [D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- For a marked set `Λ` and odd `e`, multiplication by the place named by `-p ^ e` carries the
places whose induced prime lies in `Λ` onto the places whose conjugate induced prime lies in `Λ`. -/
lemma IsMarked.neg_pow_mul_mem_placesInducingConj_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    D.placeOfInt (-p ^ e) * σ ∈ placesInducingConj Λ ↔ σ ∈ placesInducing Λ := by
  simp [D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- Let `Λ` be a marked set of primes of `E`: in particular each prime of `Λ` is induced by an
a-place, and `p` is exceptional, so it is inert in `K` and `-p` has odd order modulo `q₀`. If
`inducedPlace σ` or its conjugate lies in `Λ`, then `σ` is not a b-place. -/
lemma IsMarked.notMem_bPlaces (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) : σ ∉ D.bPlaces := by
  intro h_bPlace
  -- An a-place induces the prime of `σ` or its conjugate, so it lies on the orbit of `σ` under
  -- `-p`.
  obtain ⟨τ, h_aPlace, h_ind⟩ : ∃ τ ∈ D.aPlaces,
      inducedPlace τ = inducedPlace σ ∨ inducedPlace τ = star (inducedPlace σ) := by
    grind [h.induced_by_aPlace]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, τ = D.placeOfInt (-p) ^ i * σ :=
    (inducedPlace_eq_or_star_iff h.isExceptional.chiK_eq_neg_one τ σ).1 h_ind
  -- Modulo `q₀` an a-place has class `1` and a b-place has class `-1`, so `(-p) ^ i ≡ -1`.
  set c : (ZMod P.q₀)ˣ := P.placeClass (P.q₀.dvd_mul_right _) (D.placeOfInt (-p))
  have h_neg : -c ^ i = 1 := by
    simpa [aPlaces, placeClass_of_mem_bPlaces, h_bPlace, c] using h_aPlace
  -- Raising this to the odd order `o₀` of `-p` gives `1 ≡ -1` modulo `q₀`.
  have h_order : c ^ D.o₀ p = 1 := by rw [o₀, pow_orderOf_eq_one]
  have h_eq : (1 : (ZMod P.q₀)ˣ) = -1 :=
    calc (1 : (ZMod P.q₀)ˣ) = (-c ^ i) ^ D.o₀ p := by rw [h_neg, one_pow]
      _ = -(c ^ D.o₀ p) ^ i := by rw [h.isExceptional.odd_o₀.neg_pow, pow_right_comm]
      _ = -1 := by rw [h_order, one_pow]
  exact P.d_pow_ne_neg_one 0 (by simpa using congrArg Units.val h_eq)

/-- At a place whose induced prime, or its conjugate, lies in a marked set, the weight is `a / x₁`,
because such a place is not a b-place. -/
lemma IsMarked.cast_weight_eq (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) :
    (D.weight σ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right (h.notMem_bPlaces σ hσ)]

open scoped Classical in
/-- Let `l` be a prime of a set `Λ` that is marked: it is disjoint from its conjugate, its primes
are induced by a-places, and `p < x₁` is exceptional. For any function `G`, the sum of
`G (D.liftWeight j τ)` over the places `τ` that induce `l` equals the sum over the places that
induce the conjugate of `l`. Here `D.liftWeight j τ = D.weight τ + (j + 1/2) D.gap` is the weight at
`τ` of the character of the `j`-th lift in the chain. -/
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : D.IsMarked Λ) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  -- Multiplication by the place named by `-p` carries the places inducing `l` onto those inducing
  -- its conjugate.
  refine sum_equiv (.mulLeft (D.placeOfInt (-p)))
    (fun τ ↦ by simp [h.inducedPlace_placeOfInt_neg_mul]) fun τ hτ ↦ ?_
  have h_mem : inducedPlace τ ∈ Λ := by rwa [(mem_filter.1 hτ).2]
  -- Both `τ` and `-p τ` have the weight `a / x₁`.
  have h_weight : (D.weight τ : ℝ) = D.weight (D.placeOfInt (-p) * τ) := by
    simp [h.cast_weight_eq, h.inducedPlace_placeOfInt_neg_mul, h_mem]
  simp [liftWeight_eq, Nat.cast_injective h_weight]

open scoped Classical in
/-- Let the set `Λ` of primes of `E` be marked: it is disjoint from its conjugate, its primes are
induced by a-places, and `p < x₁` is exceptional. Let `w_j(τ) = D.liftWeight j τ` be the weight at
`τ` of the character of the `j`-th lift. For any function `G` of a weight and a prime, the sum of
`G (w_j(τ), 𝔩)` over the places `τ` whose induced prime `𝔩` lies in `Λ` (`placesInducing Λ`) equals
the sum of `G (w_j(τ), 𝔩̄)` over the places `τ` for which the conjugate `𝔩̄` of the induced prime
lies in `Λ`. -/
lemma IsMarked.sum_placesInducing_eq_sum_placesInducingConj (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ ∈ placesInducing Λ, G (D.liftWeight j τ) (inducedPlace τ) =
      ∑ τ ∈ placesInducingConj Λ, G (D.liftWeight j τ) (star (inducedPlace τ)) := by
  -- Group each sum by the prime of `Λ` that occurs, and use the balance at that prime.
  have h_group (f : D.Φ → FinPlace D.E) :
      ∑ τ : D.Φ with f τ ∈ Λ, G (D.liftWeight j τ) (f τ) =
        ∑ l ∈ Λ, ∑ τ : D.Φ with f τ = l, G (D.liftWeight j τ) l := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  rw [h_group, h_group fun τ ↦ star (inducedPlace τ)]
  refine sum_congr rfl fun l hl ↦ ?_
  simp [h.sum_inducedPlace_eq_sum_star hl j fun c ↦ G c l,
    star_eq_iff_star_eq (r := inducedPlace _), eq_comm (a := star l)]

open scoped Classical in
/-- The balance `IsMarked.sum_placesInducing_eq_sum_placesInducingConj` as one sum over all infinite
places `τ`: with `𝔩 = inducedPlace τ`, add `G (D.liftWeight j τ) 𝔩` if `𝔩 ∈ Λ` and subtract
`G (D.liftWeight j τ) (star 𝔩)` if `star 𝔩 ∈ Λ`. The total is zero. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then G (D.liftWeight j τ) (inducedPlace τ) else 0) -
      (if star (inducedPlace τ) ∈ Λ then G (D.liftWeight j τ) (star (inducedPlace τ)) else 0)) =
        0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_placesInducing_eq_sum_placesInducingConj j G]

/-- A prime of a marked set lies above `p`. -/
lemma IsMarked.natCast_mem_asIdeal (h : D.IsMarked Λ) (hl : l ∈ Λ) : ↑p ∈ l.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := h.induced_by_aPlace l hl
  exact D.p_mem_inducedPlace τ

/-- For a marked set `Λ` (`D.IsMarked Λ`) and `l ∈ Λ`, `p` is a uniformiser at `l`: its `l`-adic
valuation is `exp (-1)`. The reason is that the prime `p` of a marked set divides neither `q₁` nor
`d`. -/
lemma IsMarked.valuation_natCast_eq_exp_neg_one (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    l.valuation D.E p = WithZero.exp (-1) := by
  -- `l` lies above `p`, which is inert in `K` and so does not divide `q₁ * d`: it is unramified.
  rw [← map_natCast (algebraMap (NumberField.RingOfIntegers D.E) D.E), l.valuation_of_algebraMap]
  exact intValuation_natCast_eq_exp_neg_one (h.natCast_mem_asIdeal hl)
    (not_dvd_q₁_mul_d_of_inert h.isExceptional.chiK_eq_neg_one)

/-- Every prime `l` of a marked set `Λ` (disjoint from its complex conjugate, each prime induced by
an a-place) is split (`l.IsSplit`): `l` differs from its complex conjugate. -/
lemma IsMarked.isSplit (h : D.IsMarked Λ) (hl : l ∈ Λ) : l.IsSplit :=
  fun h_eq : star l = l ↦ h.star_notMem l hl (by rwa [h_eq])

/-- Let `Λ` be a marked set of primes of `E` above `p` and `l ∈ Λ`. In the finite adelic unitary
group with basis indexed by `D.X 0`, the group `maxCompactAt (D.X 0) l` of elements of the standard
maximal compact subgroup that are trivial away from `l` and `star l` lies in `D.levelX 0`, the level
that fixes the forms of `D.SourceForm`. -/
lemma IsMarked.maxCompactAt_le_levelX (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    maxCompactAt (D.X 0) l ≤ D.levelX 0 := by
  -- Neither `l` nor its conjugate contains `piM * piN`, whose norm `M * N` is prime to `p`.
  have h_notMem (v : FinPlace D.E) (hv : ↑p ∈ v.asIdeal) : D.piM * D.piN ∉ v.asIdeal := by
    intro h_mem
    have h_norm : ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) ∈ v.asIdeal := by
      rw [Nat.cast_mul, ← piM_mul_star, ← piN_mul_star, mul_mul_mul_comm]
      exact v.asIdeal.mul_mem_right _ h_mem
    obtain ⟨-, -, h_ndvd⟩ := h.not_dvd_M_mul_N
    exact h_ndvd ((v.natCast_mem_iff_dvd hv).1 h_norm)
  have h_le : maxCompactAt (D.X 0) l ≤ principalLevel (D.X 0) (D.piM * D.piN) := by
    refine inf_supportedOn_le_principalLevel fun w hw ↦ ?_
    obtain rfl : w = l := hw
    exact ⟨h_notMem w (h.natCast_mem_asIdeal hl),
      h_notMem (star w) (by simpa [mem_star_place] using h.natCast_mem_asIdeal hl)⟩
  exact h_le.trans (D.principalLevel_le_levelX 0)

/-- The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here
`T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which
preserves `D.SourceForm`. -/
noncomputable def IsMarked.scaledHeckeOperator (h : D.IsMarked Λ) (l : Λ) :
    Module.End embValRing D.SourceForm :=
  LinearMap.restrictScalars embValRing <|
    (p : ℂ) ^ heckeScalingExponent l.1 •
      (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (h.isSplit l.2)
        (D.ceilLogLifts p)).restrict
        fun _ hv ↦
          -- a vector of level `D.levelX 0` is spherical at `l`, by
          -- `maxCompactAt_le_levelX`
          heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
            (levelSpace_anti (h.maxCompactAt_le_levelX l.2) hv) IsLevel.le hv

/-! ### Collisions and full marks -/

/-- Let `Λ` be a full mark: a marked set that contains, for each a-place, the induced prime or its
conjugate. A collision outside `placesInducing Λ` is a pair `(τ, e)` with `e` odd such that `τ` and
its product with the place `D.placeOfInt (-p ^ e)` are a-places that induce no prime of `Λ`. Then
`collisionSum`, the sum of `D.a / p ^ e` over these collisions, is zero. -/
lemma IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark Λ) :
    D.collisionSum p (placesInducing Λ) = 0 := by
  -- In a collision `(τ, e)` the a-place `τ` induces no prime of `Λ`, so it induces the conjugate of
  -- one. As `e` is odd, the partner `-p ^ e τ` then induces a prime of `Λ`: there is no collision.
  have h_none (τ : D.Φ) (e : ℕ) : ¬D.IsCollision p (placesInducing Λ) τ e := by
    intro hc
    obtain ⟨-, h_odd, -⟩ := hc.ne_and_odd_and_dvd
    obtain ⟨-, hτ, h_partner⟩ := hc
    obtain ⟨h_aPlace, h_notMem⟩ : τ ∈ D.aPlaces ∧ τ ∉ placesInducing Λ := mem_sdiff.1 hτ
    have h_conj : τ ∈ placesInducingConj Λ := by
      simpa using (h.mem_or_star_mem τ h_aPlace).resolve_left (by simpa using h_notMem)
    exact notMem_sdiff_of_mem_right
      ((h.toIsMarked.neg_pow_mul_mem_placesInducing_iff h_odd τ).2 h_conj) h_partner
  simp [collisionSum, h_none]

end MarkedPrimes

/-! ## The cost of the low columns at the places inducing `Λ` -/

section LowColumns

open Finset Real Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [q : Fact p.Prime] {j : ℕ}

/-- Let `j < m`, the number of lifts, and let the set `Λ` of primes of `E` be marked: it is disjoint
from its conjugate, its primes are induced by a-places, and `p < x₁` is exceptional. Let `L` be the
number of low columns, those of height below the rank `n_{j+1}` and other than `1`, in the diagrams
`D.columnCount` at the places that induce a prime of `Λ`. Let `r = ceilLogLifts p` be least with
`m ≤ p ^ r`, and `ν_p = transferExponent p = r f (n_m + r)`, where `f` is the number of infinite
places and `n_i = D.n i`. Then `#Λ ν_p + r L` is at most `loss p / m`, plus `a / x₁` for each
a-place inducing a prime of `Λ`. Here `a = x b` is the product of two scales of the data, and
`loss p` is `f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
lemma IsMarked.card_mul_transferExponent_add_sum_lowColumns_le (hj : j < D.m) [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ ≤
      D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
  -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hp : 0 < p := q.1.pos
  have h_place (σ : D.Φ) (hσ : σ ∈ placesInducing Λ) :
      D.ceilLogLifts p * (D.lowColumns j σ : ℝ) ≤ D.a / p / D.m + ite (σ ∈ D.aPlaces) (D.a / D.x₁)
        0 := by
    obtain ⟨h_inert, -, h_odd, h_order⟩ := hΛ.isExceptional
    -- A place inducing a prime of `Λ` is not a b-place, so it has about `a / x₁` low columns.
    grw [lowColumns_le hj σ, hΛ.cast_weight_eq σ (.inl (by simpa using hσ))]
    obtain hpm | hmp := le_total p D.m
    · grw [hpm]
      split <;> simpa using D.le_of_hasLogBound
    · -- Here `ceilLogLifts p = 1`, so the odd number `o₀ p ≤ ceilLogLifts p` is `1`: the orbit of
      -- the a-place that induces `inducedPlace σ` under `-p` consists of a-places, and `σ` lies on
      -- it.
      have h_one : D.ceilLogLifts p = 1 := clog_eq_one D.nat_le_of_hasLogBound hmp
      have h_aPlace : σ ∈ D.aPlaces := by
        grind [inducedPlace_eq_or_star_iff, hΛ.induced_by_aPlace, aPlaces, one_pow, o₀,
          orderOf_eq_one_iff]
      grw [h_one, ite_eq_left h_aPlace, add_comm]
      simpa using D.le_of_hasLogBound
  grw [cast_sum, mul_sum, sum_le_sum h_place, ← le_loss, hΛ.card_le, transferExponent]
  -- What remains once the sums over the a-places cancel holds by orders of magnitude.
  suffices (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
      #(placesInducing Λ) * D.a / D.m : ℝ) ≤ D.f * D.a * D.logB ^ 2 / D.m by
    simpa [inter_comm, ← add_assoc, sum_add_distrib, field]
  exact D.le_of_hasLogBound

end LowColumns

end New.Data

end

end GrhPort0

-- New.UpperBound.Divisibility.ChainValuation
section GrhPort1

/-!
# p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`

This file proves that the value of a chain of theta lifts is a sum over classes. It deduces a
general p-adic gauge bound for the chain. It then gives gauge and norm bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `New.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `New.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

## Main definitions and results

* `New.Data.chainCombination_eq_sum`: take a chain that is jointly invariant for the kernels
  `D.liftKernel ϑ`. Its value at `g D.m` is a sum over tuples of classes for the levels
  `D.levelX j`, `j < D.m`, and over the tuples x in the support of Ψ. The terms are the kernel
  products times Ψ x.
* `New.Data.IsWeakChainDatum.gaugeLe_chain`: let `Ψ` be a weak chain datum for the twist `ϑ`, and
  let the places of `ϑ` have norm prime to `p`. Suppose every datum of the chain, changed by an
  operator `t j` that commutes with the levels, multiplies gauges by at most `p ^ r j` from the base
  point `d j` to `d (j + 1)`. Then the `Ψ`-combination of the chains sends a source form of gauge at
  most 1 at `d 0` to a form of gauge at most `p ^ ∑ r j` at `d D.m`.

Throughout, `D : Data P` fixes a CM field `E = D.E`, primes `p₀`, `p₁`, `N = D.N`, an integer
`π = D.piN` of `E` with `π π̄ = N`, and a length `m = D.m`. The type `D.X j` indexes a basis of a
definite hermitian space `X_j` over `E`, and `Gf D.E (D.X j)` is the group of finite adelic points
of its unitary group. Forms on `X_j` (`D.FormX j`) are algebraic automorphic forms on this group.
The level of `X_j` is `D.levelX j`, the elements of the integral subgroup `D.chosenLevel` whose last
row is `(0, …, 0, 1)` modulo `π`. Source forms are the forms on `X_0` fixed by `D.levelX 0`.

Notions from other files:
* `New.Data.Twist`: A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial
  at every place of its set Q.
* `New.Data.Translations`: Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j,
  the translations that define the data of a chain.
* `New.IsJointlyInvariant`: the tensor ∑_x L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
  action of the levels K_j, j < m.
* `New.Data.translateDatum`: The j-th datum of the tuple x: the normalised vacuum of Hom(X_j,
  X_{j+1}) translated by the finite Heisenberg operator of x_j.
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

namespace New.Data

/-!
## Standard data at p and the chain value as a sum over classes

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

section StandardData

open Finset Parameters Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- A place of E above a prime p ≠ N does not lie above N, and its conjugate does not divide π. -/
lemma natCast_notMem_and_star_notMem_piNPlaces_of_ne (hp : p ≠ D.N) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    ↑D.N ∉ w.asIdeal ∧ star w ∉ D.piNPlaces := by
  -- A place of `piNPlaces` contains `N`, and `N` is fixed by conjugation.
  suffices hN : ↑D.N ∉ w.asIdeal from
    ⟨hN, fun h ↦ hN (by simpa using D.isSplitLevel_piNPlaces.natCast_level_mem _ h)⟩
  simp [w.natCast_mem_iff_dvd hw, Nat.prime_dvd_prime_iff_eq, Fact.out, hp]

/-- Let x be an admissible tuple of translations for q (the `x_j` become integral at the places
prime to q after multiplication by the image of `New.Data.piMBar`), and S a set of places such that
at each w in S, q is not in w, and δ is `New.Data.piMBar` or the conjugate of w is not chosen. Then
x_j lies in `integralAfter δ S`. -/
lemma mem_integralAfter_of_mem_admissibleTranslations {q : ℕ} {x : D.Translations} {j : ℕ}
    {δ : NumberField.RingOfIntegers P.K}
    {S : FinPlace (P.E D.towerExp) → Prop} (hx : x ∈ D.admissibleTranslations q)
    (hS : ∀ w : FinPlace D.E, S w → ↑q ∉ w.asIdeal ∧ (δ = D.piMBar ∨ ¬D.IsChosen (star w))) :
    x j ∈ integralAfter δ S := by
  intro i w hw
  obtain ⟨hq, hδ⟩ := hS w hw
  -- `star piM * x j i` is integral at `w`, and `star piM` is the image of `piMBar`, so it is
  -- enough that `δ * x j i` is at most as large at `w`
  refine (hx j i w hq).trans' ?_
  have h_coe (y : NumberField.RingOfIntegers P.K) : algebraMap P.K D.E y = (algebraMap
      (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) y : D.E) := rfl
  rcases hδ with rfl | not_chosen
  · simp [h_coe]
  -- if `star w` is not chosen, `piMBar` is a unit at `w`, while `δ` is integral
  have h_unit : w.valuation D.E
      (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar : D.E)
        =
        1 := w.valuation_eq_one_iff_notMem.2 (by simpa [IsChosen] using not_chosen)
  simpa [h_unit, h_coe] using mul_le_of_le_one_left' (w.valuation_le_one
    (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) δ))

/-- Let S be a set of finite places, and let x_j be integral at the places of `Set.conjClosure S`,
those in S and their conjugates. Then the datum of x at j, the integral vacuum of the space
Hom(X_j, X_{j+1}) (`homX j`) translated by x_j, is fixed by `projOn (homX j) S`. This operator is
the mean, over integral vectors y, of the Heisenberg translations by the part of y at S and the
conjugate places. -/
lemma projOn_translateDatum {x : D.Translations} {j : ℕ} {S : Set (FinPlace (P.E D.towerExp))}
    (h_int : x j ∈ integralAfter 1 (· ∈ Set.conjClosure S)) :
    projOn (homX j) S (D.translateDatum x j).val = (D.translateDatum x j).val := by
  simp_all [translateDatum, projOn_finHeisenbergOp, intVacuum, mem_integralBox, idem_mul_mem_Ô,
    integralAfter]

/-- If `x` lies in `D.admissibleTranslations q`, then some `x'` in `D.admissibleTranslations q` that
vanishes at all places prime to `D.M * q` (where `D.M = p₀ p₁`) has the same data:
`D.translateDatum x = D.translateDatum x'`. -/
lemma exists_supported_translateDatum_eq {q : ℕ} {x : D.Translations}
    (hx : x ∈ D.admissibleTranslations q) :
    ∃ x' ∈ D.admissibleTranslations q ∩ D.supportedTranslations (D.M * q),
      D.translateDatum x = D.translateDatum x' := by
  -- The part of `x` at the places prime to `M * q` is integral and fixes the vacuum, so it can
  -- be dropped.
  let S : Set (FinPlace D.E) := {w | ↑(D.M * q) ∈ w.asIdeal}
  refine ⟨fun j ↦ idem S • x j, ⟨fun j i w hw ↦ ?_,
    fun j i w (hw : w ∉ S) ↦ by simp [hw]⟩, funext fun j ↦ ?_⟩
  · by_cases h_mem : w ∈ S
    · simpa [h_mem] using hx j i w hw
    · simp [h_mem]
  -- the hypothesis of `mem_integralAfter_of_mem_admissibleTranslations` for `δ = 1`; outside `S`,
  -- both `q` and `M = piM * star piM` are units
  have h_unit_outside (w : FinPlace D.E) (hw : w ∈ Sᶜ) :
      ↑q ∉ w.asIdeal ∧ (1 = D.piMBar ∨ ¬D.IsChosen (star w)) := by
    simp_all [S, ← piM_mul_star, IsChosen, w.2.mul_mem_iff_mem_or_mem]
  have h_int : idem Sᶜ • x j ∈ stdLattice D.E (D.X (j + 1) × D.X j) := fun i ↦
    idem_mul_mem_Ô.2 fun w hw ↦ by simpa using D.mem_integralAfter_of_mem_admissibleTranslations hx
                                     h_unit_outside i w hw
  -- The set `S` is stable under conjugation, so the two parts compose with no phase.
  have h_orth : star (idem Sᶜ : 𝔸f D.E) * idem S = 0 := by
    ext w
    by_cases h_mem : w ∈ S <;> simp_all [S, star_idem]
  -- The two parts of `x j` add up to `x j`, and the integral part fixes the vacuum.
  have h_comp := (D.homX j).finHeisenbergOp_finHeisenbergOp (x := idem S • x j) (y := idem Sᶜ • x j)
    (f := (D.homX j).vacElem)
  rw [finHeisenbergOp_vacElem h_int, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, h_orth,
    ← add_smul, idem_compl, add_sub_cancel, one_smul] at h_comp
  have h_datum : (D.homX j).finHeisenbergOp (x j) (D.homX j).vacElem =
      (D.homX j).finHeisenbergOp (idem S • x j) (D.homX j).vacElem := by simpa using h_comp.symm
  ext1
  simp [translateDatum, Parameters.intVacuum, h_datum]

variable {D} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- **A chain of lifts is a plain sum.** Let `D.liftKernel ϑ j` be the theta kernel from forms on
`X_j` to forms on `X_{j+1}` for the twist `ϑ`, and let the tensor `∑ x, Ψ x • ⊗ⱼ Φ x j` of data be
jointly invariant under the levels `D.levelX j`, `j < D.m`. Let `φ` be a source form, a form on
`X_0` fixed by its level. The form `chainCombination ϑ Ψ Φ D.m φ` is the sum over `x` of `Ψ x` times
the result of `D.m` successive lifts of `φ` with data `Φ x`. Its value at `g D.m` is the sum, over
tuples `c` of classes for these levels and over `x` in the support of `Ψ`, of `Ψ x` times
`kernelProduct`: the kernels at the points `classPoints c g`, applied in turn to the value of `φ` at
the first point. -/
theorem chainCombination_eq_sum {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (φ : D.SourceForm) (g : ∀ j : ℕ, Gf D.E (D.X j)) :
    (chainCombination ϑ Ψ Φ D.m φ).val (g D.m) =
      ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct (D.liftKernel ϑ) (Φ x) φ (classPoints c g) D.m := by
  -- The classes for the levels below `D.m` have trivial automorphism groups.
  have free (j : ℕ) (hj : j < D.m) : ∀ g, classAut stdRatPoints (D.levelX j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, D.n_mono hj.le])
  simpa [Finsupp.sum] using h_inv.sum_chain_eq_sum_kernelProduct _ free φ.prop g

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`; only the support condition is used: each tuple
`x` in the support of `Ψ` is integral, up to the factor `star D.piM`, at the places prime to
`ϑ.normQ * N`. For a prime `p ≠ N` coprime to `ϑ.normQ`, the datum of `x` at `j` lies in
`New.Parameters.standardData` (the span of the translates of the integral vacuum by points that `δ`
makes integral above `p`) for `δ = D.piMBar`, and for every `δ` if `p` does not divide
`D.M = p₀ p₁`. -/
lemma IsWeakChainDatum.translateDatum_mem_standardData (h_weak : IsWeakChainDatum ϑ Ψ)
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Ψ.support) (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  -- The datum is the translate of the vacuum by `x j`, which `δ` has to make integral above `p`.
  suffices h_int : x j ∈ Parameters.integralAfter δ fun w ↦ ↑p ∈ w.asIdeal from
    Submodule.subset_span ⟨x j, h_int, rfl⟩
  refine D.mem_integralAfter_of_mem_admissibleTranslations (h_weak.support_subset x hx) fun w hw ↦
    ⟨?_, ?_⟩
  · -- `w` lies above `p`, which is prime to `ϑ.normQ` and to `N`
    rw [Nat.cast_mul, w.2.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨w.2.notMem_of_isCoprime_of_mem hQ.cast hw,
      (D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp hw).1⟩
  -- as `M = piM * star piM`, a chosen `star w` above `p` forces `p ∣ M`
  refine hδ.imp_right fun h ↦ ?_
  simp_all [← piM_mul_star, IsChosen, ← w.natCast_mem_iff_dvd, w.2.mul_mem_iff_mem_or_mem]

end StandardData

/-!
## Valuation bound for chains with data changed by commuting operators

`New.Kernel.raises` collects the data whose kernel multiplies gauges by at most a constant.
-/

section ChainValuation

open Finset Real

variable {P : Parameters} {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let the tensor of data `∑ x, Ψ x • ⊗ⱼ Φ x j` be jointly invariant: it is unchanged when `Φ x j`
is moved by `(D.liftKernel ϑ j).ω (a j, a (j + 1))`, for `a j` in the level `D.levelX j` and
`a j = 1` for `j ≥ m = D.m`. Let the `Ψ x` be integral at `p`, and let the kernel of each `Φ x j`
send vectors of gauge `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`). Then the `Ψ`-combination of the chains of `m` lifts sends a source form of gauge at most
`1` at `d 0` to a form of gauge at most `p ^ ∑ j < m, r j` at `d m`. -/
lemma gaugeLe_chainCombination {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (h_int : ∀ x : D.Translations, ‖ιₚ (Ψ x)‖ ≤ 1) (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      Φ x j ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j) (chainCombination ϑ Ψ Φ D.m φ) := by
  -- The value at `h` is a plain sum of products of kernels, each of gauge at most `∏ p ^ r j`. The
  -- gauge is ultrametric, so the whole sum obeys the same bound.
  intro h
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j : ℕ, Gf D.E (D.X j), g D.m = h := ⟨Pi.mulSingle D.m h, by simp⟩
  rw [chainCombination_eq_sum h_inv]
  refine weylGauge_sum_le _ (by positivity) fun c _ ↦
    weylGauge_sum_le _ (by positivity) fun x hx ↦ ?_
  have h_term : weylGauge D.columnCount (D.lastEntry D.m) (g D.m * d D.m)
      (kernelProduct (D.liftKernel ϑ) (Φ x) φ.val (classPoints c g) D.m) ≤
      (∏ j ∈ range D.m, max ((p : ℝ) ^ r j) 0) * 1 := by
    simpa only [classPoints_of_le c g le_rfl] using apply_kernelProduct_le_prod_mul (D.liftKernel ϑ)
      (fun j g ↦ weylGauge D.columnCount (D.lastEntry j) (g * d j)) (by simp) (h_raise x hx) hφ
      (classPoints c g)
  grw [weylGauge_smul, h_term, h_int]
  simp [rpow_nonneg, rpow_sum_of_pos, NeZero.pos]

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: the tensor `∑ x, Ψ x • ⊗ⱼ D.translateDatum x j`
is invariant under the joint action of the levels `D.levelX j`, `j < m = D.m`, and the `Ψ x` are
integral at the primes that do not divide `ϑ.normQ`, such as `p` (`hQ`). Let `t j` be linear
operators on the finite part of `D.homX j`, and let `d j` be base points. Suppose that (a) the `t j`
commute with the action of `D.levelX j × D.levelX (j + 1)` on the data `D.translateDatum x j`, `x`
in the support of `Ψ`; (b) the theta kernel of each `t j (D.translateDatum x j)` sends vectors of
gauge at most `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`); (c) the source form `φ` has gauge at most `1` at `d 0`. Then the `Ψ`-combination of the
chains of `m` lifts with data `t j (D.translateDatum x j)` sends `φ` to a form of gauge at most
`p ^ ∑ j < m, r j` at `d m`. -/
lemma IsWeakChainDatum.gaugeLe_chain (h_weak : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    (t : ∀ j : ℕ, Module.End ℂ (D.homX j).finitePart)
    (ht : ∀ j : ℕ, ∀ x ∈ Ψ.support, ∀ a : D.levelX j, ∀ b ∈ D.levelX (j + 1),
      (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
        t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)))
    (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j)
      (chainCombination ϑ Ψ (fun (x : D.Translations) (j : ℕ) ↦ t j (D.translateDatum x j))
        D.m φ) := by
  -- The changed data are still jointly invariant, as the `t j` commute with the levels.
  have h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x ↦ Ψ x • LinearMap.id) fun x j ↦ t j (D.translateDatum x j) := fun a ha β ↦ by
    -- apply the invariance of the original data to `β` composed with the tensor of the `t j`
    simpa +contextual [*] using
      h_weak.isJointlyInvariant a ha (β ∘ₗ TensorChain.map (fun j ↦ t j) D.m)
  exact gaugeLe_chainCombination h_inv (fun x ↦ by simpa using h_weak.integral x p hQ ιₚ) d h_raise
    hφ

lemma norm_star_piMBar_le_one : ‖ιₚ (star D.piMBar)‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) D.piMBar.prop.algebraMap

end ChainValuation

end New.Data

/-! ## Gauge and norm bounds for the restriction of forms -/

section RestrictionGauge

open Matrix Finset Valued WithZero New IsSplitLevel Gf NeZero Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
open scoped Classical in
/-- Let `φ : D.FormX D.m` be an algebraic automorphic form on the unitary group of the hermitian
space `X_m`, and `D.restrictToY φ` its restriction to the subspace `Y_m` orthogonal to the last
basis vector. For each infinite place `τ : D.Φ` of `E`, let `w = inducedPlace τ` be the place above
`p` that `ιₚ ∘ τ` induces; the map `adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[p]`
through its component at the conjugate place `w̄`. Suppose that this component of `d` is
`diag (1, …, 1, N)` if `w̄` lies in `D.piNPlaces`, the primes dividing `π = D.piN` (where
`π π̄ = N`), and `1` otherwise. Then `GaugeLe d c φ` implies the bound `c` for the restriction, with
base point `1`. -/
lemma GaugeLe.restrictToY_of_diag {d : Gf D.E (D.X D.m)}
    (hd : ∀ τ : D.Φ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 ↑D.N NeZero.out else 1)
    {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ) := by
  -- The branching map turns the action of `d⁻¹` into a scalar with the absolute value of the scalar
  -- in `restrictToY`; and it has integer entries, so it does not increase norms.
  have h_integral (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ_[p]) :
    ‖D.branching.map (↑) *ᵥ ξ‖ ≤ ‖ξ‖ := by
    simpa using norm_mulVec_le (c := 1) (by simp [IsUltrametricDist.norm_intCast_le_one]) ξ
  intro g
  suffices h_eq : weylGauge D.columnsY (D.lastEntry D.m) (g * 1) ((D.restrictToY φ).1 g) =
      ‖D.branching.map (↑) *ᵥ weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) *ᵥ
        (ιₚ ∘ φ.1 (D.borderU g))‖ from
    h_eq.trans_le ((h_integral _).trans (hφ (D.borderU g)))
  -- At `τ`, `(diag (g, 1) * d)⁻¹` is the block matrix `diag (g⁻¹, s τ)`.
  let s (τ : D.Φ) : ℂ_[p]ˣ := (d.1.map (adeleExtension (weightEmbedding ιₚ τ))).det⁻¹
  have h_block (τ : D.Φ) : ((D.borderU g * d)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1 =
      GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl _))
        (fun τ ↦ ((g * 1)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1) (fun τ ↦ s τ) τ := by
    simp [s, ← map_inv, ← ext_iff, borderU, GL.blockScalar, map_inv _ d.1, hd]
  let a : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have h_restrict : (D.restrictToY φ).1 g = a • D.branching.map (↑) *ᵥ φ.1 (D.borderU g) := rfl
  have h_intertwine : D.branching.map (↑) * weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) =
      (∏ τ, s τ ^ D.branchExponent τ) • (weylRep D.columnsY (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.1) *
        D.branching.map (↑)) :=
    D.isBranchingMap_branching.mul_weylRep _ _ s _ h_block
  -- The scalars: `weightEmbedding ιₚ τ π = ιₚ (Φ τ π̄)` has the absolute value of `N` if
  -- `star (inducedPlace τ)` divides `π`, and is a unit if not.
  have h_norm (τ : D.Φ) : NormedField.valuation.comap (weightEmbedding ιₚ τ) D.piN =
      NormedField.valuation.comap (weightEmbedding ιₚ τ)
        (if star (inducedPlace τ) ∈ D.piNPlaces then D.N else 1) := by
    rw [(isEquiv_placeOfEmb (weightEmbedding ιₚ τ)).eq_iff]
    split <;> simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
      v_algebraMap_eq_intValuation, intValuation_piN, D.isSplitLevel_piNPlaces.v_natCast, piNPlaces]
  have h_scalar : ‖ιₚ a‖ = ‖((∏ τ, s τ ^ D.branchExponent τ : ℂ_[p]ˣ) : ℂ_[p])‖ := by
    have h_prod : ∏ τ, ‖weightEmbedding ιₚ τ (D.piN : D.E)‖ ^ D.branchExponent τ =
        ∏ τ, ‖weightEmbedding ιₚ τ (if star (inducedPlace τ) ∈ D.piNPlaces then (D.N : D.E) else 1)‖
          ^ D.branchExponent τ :=
      prod_congr rfl fun τ _ ↦ congrArg (· ^ D.branchExponent τ) (congrArg NNReal.toReal (h_norm τ))
    simpa [a, s, hd, apply_ite, starRingEnd_apply (R := D.E)] using h_prod
  have h_comp : ιₚ ∘ (D.branching.map (↑) *ᵥ φ.1 (D.borderU g)) =
      D.branching.map (↑) *ᵥ (ιₚ ∘ φ.1 (D.borderU g)) := funext (by simp [mulVec_eq_sum])
  rw [h_restrict, weylGauge_smul, mulVec_mulVec]
  -- `erw`, as `D.X D.m` and `InitIndex ⊕ Unit` agree only after unfolding
  erw [h_intertwine, smul_mulVec, ← mulVec_mulVec, Units.smul_def, norm_smul]
  rw [h_scalar, weylGauge, h_comp]

/-- For `p ≠ N`, a form that has gauge at most `c` at every point has a restriction to `Y_m` with
the same bound. -/
lemma GaugeLe.restrictToY (hp : p ≠ D.N) {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe 1 c φ) :
    GaugeLe 1 c (D.restrictToY φ) :=
  restrictToY_of_diag D
    (by simp [D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp, p_mem_inducedPlace,
      Units.ext_iff]) hφ

/-- For every embedding `σ` of `ℂ`, the squared norm of `σ` of the value at `h` of the restriction
of `φ` to `Y_m` is at most `exp (x ^ 70) N ^ (-∑ τ, n_τ)` times that of `σ` of the value of `φ` at
`D.borderU h = diag (h, 1)`. Here `weylNormSq` is the squared norm for the Gram matrix of the Weyl
module, `x = D.x` is the large integer `D.natX` that sets the scale of the data `D`, and
`n_τ = D.branchExponent τ` is the sum of the entries of the weight on `X_m` at `τ` minus that of the
weight on `Y_m`. -/
lemma weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.restrictToY φ).val h) ≤
      Real.exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * Real.log D.N) *
        weylNormSq (σ ∘ φ.val (D.borderU h)) := by
  -- As `|σ τ π̄|² = N`, the scalar `c` in `restrictToY` has squared modulus `N ^ (-∑ τ, n_τ)`.
  -- The matrix `branching` has integer entries, so it commutes with `σ`, and it multiplies
  -- `weylNormSq` by at most `exp (x ^ 70)`.
  let c : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have log_π (τ : D.Φ) : 2 * Real.log ‖weightEmbedding σ τ D.piN‖ = Real.log D.N := by
    have h_pi : (D.piN : D.E) * star (D.piN : D.E) = D.N := by exact_mod_cast D.piN_mul_star
    have h_mul : ‖weightEmbedding σ τ ((D.piN : D.E) * star (D.piN : D.E))‖ = (D.N : ℝ) := by
      rw [h_pi, map_natCast, Complex.norm_natCast]
    -- the embeddings commute with conjugation, so the left side is `‖π‖ ^ 2`
    have h_sq : ‖weightEmbedding σ τ D.piN‖ ^ 2 = (D.N : ℝ) := by
      simpa [← sq, -RingHom.coe_comp] using h_mul
    simpa [Real.log_pow] using congrArg Real.log h_sq
  have res_eq : weylNormSq (σ ∘ (D.restrictToY φ).val h) =
      ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) :=
    (weylNormSq_comp_smul _ σ c).trans (by simp [c, Function.comp_def, σ.map_mulVec])
  have log_c : Real.log (‖σ c‖ ^ 2) = -((∑ τ, D.branchExponent τ : ℝ) * Real.log D.N) := by
    have h_norm_c : ‖σ c‖ = ∏ τ : D.Φ, ‖weightEmbedding σ τ D.piN‖ ^ (-D.branchExponent τ) := by
      simp [c, starRingEnd_apply (R := D.E)]
    rw [h_norm_c, Real.log_pow, Real.log_prod fun τ _ ↦ zpow_ne_zero _ (by simp), mul_sum,
      sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Real.log_zpow, mul_left_comm, Nat.cast_ofNat, log_π τ, Int.cast_neg, neg_mul]
  calc
    _ = ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) := res_eq
    _ ≤ ‖σ c‖ ^ 2 * (Real.exp (D.x ^ 70) * weylNormSq (σ ∘ φ.val (D.borderU h))) := by
      grw [D.isBranchingMap_branching.weylNormSq_le]
    _ ≤ _ := by
      grw [← mul_assoc, Real.le_exp_of_log_le log_c.le, ← Real.exp_add, neg_add_eq_sub]
      exact weylNormSq_nonneg _

end New.Data

end RestrictionGauge

/-! ## Values of source forms -/

section SourceValues

open Matrix

namespace New.Data

/-- The weight on the hermitian space `X₀` has `D.columnCount τ h` columns of height `h` in its
Young diagram at the infinite place `τ`, and last entry `D.lastEntry 0 = 0`. Let `ζ` be a vector of
its Weyl module, `toPoly` of `ιₚ ∘ ζ` its polynomial, and `z_τ` the first column of variables at
`τ`, indexed by the basis of `X₀`. Then `ζ` has gauge at most `1` at `g` if and only if this
polynomial, after the substitution `rowSubst` of `g z_τ` for `z_τ`, is a combination of the
`∏_τ (a_τ! / α_τ!) z_τ ^ α_τ` with `|α_τ| = a_τ` and coefficients in the unit ball `valRingCp p` of
`ℂ_[p]`. Here `g` is read at the place induced by `ιₚ` and the complex embedding `New.Φ τ` chosen at
`τ`, and `a_τ`, the length of the one row of the weight at `τ`, is `D.a` at the places in
`D.aPlaces` and `0` at the others. -/
lemma weylGauge_le_one_iff_mem_span {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (g : Gf D.E (D.X 0)) (ζ : WeylIndex (D.X 0) D.columnCount → ℂ) :
    weylGauge D.columnCount (D.lastEntry 0) g ζ ≤ 1 ↔
      rowSubst (fun τ : D.Φ ↦ (g : Matrix (D.X 0) (D.X 0) (𝔸f D.E)).map
          (adeleExtension (ιₚ.comp (New.Φ τ))))
          (toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (ιₚ ∘ ζ)) ∈
        Submodule.span (valRingCp p) (multinomialMonomial ℂ_[p] ''
          {α | ∀ τ : D.Φ, ∑ b : D.X 0, α τ b = if τ ∈ D.aPlaces then D.a else 0}) := by
  classical
  -- The gauge at `g` is the norm of `ζ` moved by the Schur matrix of the conjugate `z` of `g⁻¹`. On
  -- polynomials this substitutes `zᵀ`, and the weight of `X₀` has one row at each place.
  let z (τ : D.Φ) : Matrix (D.X 0) (D.X 0) ℂ_[p] :=
    g⁻¹.val.val.map (adeleExtension (weightEmbedding ιₚ τ))
  have h_card : Fintype.card (D.X 0) = D.k := by simp [D.card_X, Data.n]
  have h_gauge :
      weylGauge D.columnCount (D.lastEntry 0) g ζ = ‖schur D.columnCount z *ᵥ ιₚ ∘ ζ‖ := by
    simp [weylGauge, weylRep, Data.lastEntry, z, -map_inv, -coe_units_inv]
  -- As `g` is unitary, the transpose of the conjugate of `g⁻¹` is `g`.
  have h_transpose (τ : D.Φ) : (z τ)ᵀ =
      (g : Matrix (D.X 0) (D.X 0) (𝔸f D.E)).map (adeleExtension (ιₚ.comp (New.Φ τ))) := by
    ext a b
    simp only [z, U.inv_val_eq_conjTranspose g, Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      ← adeleExtension_star, star_star]
  have h_poly : toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (schur D.columnCount z *ᵥ ιₚ ∘ ζ) =
      rowSubst (fun τ : D.Φ ↦ (z τ)ᵀ) (toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (ιₚ ∘ ζ)) := by
    simp [toPoly_schur, detPow, schurDetExp]
  have h_row (τ : D.Φ) : D.columnCount τ 1 = if τ ∈ D.aPlaces then D.a else 0 := ite_eq_left rfl
  have h_rank (τ : D.Φ) : 1 < rankAt (fun _ : D.Φ ↦ D.X 0) τ := by grind [D.ten_thousand_le_m]
  have h_one_row (τ : D.Φ) (h : ℕ) (h_one : 1 < h) (h_lt : h < rankAt (fun _ : D.Φ ↦ D.X 0) τ) :
      D.columnCount τ h = 0 := by grind [Data.columnCount]
  simp only [← h_transpose, ← h_poly, ← h_row, h_gauge]
  -- The gauge is the largest norm of a coordinate, and `valRingCp p` is the unit ball.
  rw [toPoly_mem_span_multinomialMonomial_iff h_rank h_one_row,
    pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

end New.Data

end SourceValues

end

end GrhPort1

-- New.OneLift.HeckeValues.AlgebraicPartIntegrality
section GrhPort2

/-!
# The lift of a character: denominators, and one group ring element for all twists

Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `ϑ` be a tame character with set of places
(modulus) `Q`, and let `New.Data.CriticalPair.trivialLift` be the lift of `ν ϑ`, a normalised theta
lift from `U(1)` to `U(2 z)`. The number `New.Data.CriticalPair.integralAlgebraicPart` is an integer
multiple of its normalised squared norm `New.Data.CriticalPair.algPart`.

* `New.Data.CriticalPair.trivialLift_apply`: the lift as a finite sum of values of the kernel
  `New.Data.CriticalPair.pointKernel`.
* `New.Data.CriticalPair.weylGauge_denomBound_smul_pointKernel_le_one`:
  `New.Data.CriticalPair.denomBound` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `New.weylGauge`.
* `New.Data.CriticalPair.denomBound_smul_trivialLift_mem_integralForms`,
  `New.Data.CriticalPair.integralAlgebraicPart_mem_integralAway`: so
  `New.Data.CriticalPair.denomBound` times the lift is an integral form away from `Q`, and
  `New.Data.CriticalPair.integralAlgebraicPart` is an integral number away from `Q`.
* `New.Data.CriticalPair.norm_sq_trivialLift_eq_sum`: the squared norm of the lift as a double sum
  of values of the tame character times pairings `New.Data.CriticalPair.kernelPairing` that depend
  on `Q` only.
* `New.Data.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
  `Q`, by one element of the group ring of `U(1)(𝔸)` that is integral away from `Q`.
* `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart`: the multiple
  `New.Data.CriticalPair.integralAlgebraicPart` is such a function.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight 0 with tame part supported on a finite set
  `Q` of places of norm prime to `D.M * D.N`, `Q` disjoint from its conjugate.
* `New.Data.CriticalPair`: a critical pair, that is, an integer `1 ≤ z ≤ t` and a character `ν` of
  `U(1)(𝔸)` of weight `-c`, with `z ≤ c(v) ≤ 4b` and tame part supported on the chosen places.
* `New.Data.CriticalPair.HasLiftRank`: the index set `n` has `2 z` elements and `z ≥ 2`, for the
  pair `p = (ν, z)`.

## Relation to the literature

This file proves, for this data, versions of known results: integral group-ring elements that
interpolate twisted values of Hecke L-functions (see `New.Congruences.Selmer.ClassSums`), which are
squared norms of theta lifts from U(1) (see `Lib.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

noncomputable section

namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P} {p : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- `F` is an integral measure at the modulus `Q` of `ϑ`, that is, evaluation on a group ring
element that is integral away from `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and
complex numbers `c a` such that (a) `‖j (c a)‖ ≤ 1` for every prime `l` prime to the norms of the
places in `Q` and every ring map `j : ℂ →+* ℂ_[l]`, and (b) `F ϑ' = ∑ a, c a * ϑ' (u a)` for all
tame `ϑ'` of modulus `Q`. -/
def TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 D.E)) (c : α → ℂ),
    -- (a) the coefficients are integral at every prime that does not divide the norm `ϑ.normQ`
    (∀ a : α, c a ∈ Seesaw.integralAway ϑ.normQ) ∧
    -- (b) on characters of the same modulus, `F` is evaluation on `∑ a, c a [u a]`
    ∀ ϑ' : D.TameChar, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a : α, c a * ϑ'.toAutChar.1 (u a)

/-- If `F` is an integral measure at the modulus `Q` of the tame character `ϑ`, that is, given on
the characters of modulus `Q` by an element of the group ring of `U(1)(𝔸)` that is integral away
from `Q`, then so is `ϑ' ↦ ‖F ϑ'‖ ^ 2`. Its element is the product of that of `F` and the image of
it under the conjugate-linear map with `[u] ↦ [u⁻¹]`. -/
lemma TameChar.IsIntegralMeasure.norm_sq {F : D.TameChar → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by
  obtain ⟨α, _, u, c, h_int, eq_sum⟩ := hF
  -- `‖F ϑ'‖² = F ϑ' * conj (F ϑ')` is a double sum, and `conj (ϑ'.toAutChar u) = ϑ'.toAutChar u⁻¹`
  -- the conjugate of `c y` is integral at `j` since `c y` is integral at `j ∘ conj`
  refine ⟨α × α, inferInstance, fun (x, y) ↦ u x * (u y)⁻¹, fun (x, y) ↦ c x * star (c y),
    fun (x, y) ↦ mul_mem (h_int x) fun l _ hl j ↦ h_int y l hl (j.comp (starRingEnd ℂ)),
    fun ϑ' hQ ↦ ?_⟩
  calc (‖F ϑ'‖ : ℂ) ^ 2 = F ϑ' * starRingEnd ℂ (F ϑ') := (mul_conj' _).symm
    _ = ∑ x : α, ∑ y : α, c x * ϑ'.toAutChar.1 (u x) *
          starRingEnd ℂ (c y * ϑ'.toAutChar.1 (u y)) := by
      rw [eq_sum ϑ' hQ, map_sum, univ.sum_mul_sum]
    _ = _ := by
      simp only [sum_prod_type, map_mul, map_inv, Circle.coe_mul, coe_inv_eq_conj,
        mul_mul_mul_comm, RCLike.star_def]

namespace CriticalPair

/-- For a critical pair `p = (ν, z)`, a bound `D.t ≤ exp l` on the number `D.t`, which bounds `z`,
is also the bound `z ≤ exp l`. -/
instance {l : ℝ} [D.HasLogUpper D.t l] : D.HasLogUpper p.z l := D.hasLogUpper_of_le p.z_mem.2

/-! ### The lift as a sum of kernel values, and its integrality -/

/-- The point datum of the pair `p` at the modulus `Q` of `ϑ`, a Schwartz function on the finite
adelic points of `Hom(E, E^n)`. It is the vacuum off the chosen places (the places of the two level
primes of `D`) and the places of `Q`; at these places it is the indicator `identityBlockIndicator`,
taken modulo `levelModulus 1` (the product of all of them), of the columns that reduce to one fixed
basis vector at the chosen places and have the entry `1` in that position at the places of `Q`. The
factor `P.vacuumScale D.towerExp ^ card n` makes the vacuum integral; here `lValueData H ϑ` is the
lift data of `p` twisted by `ϑ`. -/
def pointDatum : ((stdSpace D.E Unit).hom (stdSpace D.E n)).finitePart :=
  P.vacuumScale D.towerExp ^ Fintype.card (n × Unit) •
    vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) ((lValueData H ϑ).descentPair.levelModulus 1)
      (lValueData H ϑ).descentPair.identityBlockIndicator

/-- The kernel of the pair `p` twisted by `ϑ`: for finite points `g` of `U(1)` and `h` of `U(2 z)`,
the vector of derivatives at zero (jet) of the theta function of `pointDatum H ϑ` at `(g, h)`, in
the weight `κ` of the lift, with one coordinate for each index in the basis `WeylIndexFamily` of
that weight. The variables are scaled by `star D.piMBar * P.jetScale D.towerExp`: the period scale
of the Taylor series at the exponent `D.towerExp` that picks the field `D.E` in its tower, times the
conjugate of `D.piMBar`, an integer of `P.K` of norm the product of the two level primes. -/
abbrev pointKernel :
    Gf D.E Unit → Gf D.E n → WeylIndexFamily (fun _ ↦ n) (lValueData H ϑ).descentPair.columnCount →
      ℂ :=
  (lValueData H ϑ).kernelValue (star ↑D.piMBar * P.jetScale D.towerExp) (pointDatum H ϑ)

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, and let `g`, `h` be finite adelic points of `U(1)` and `U(n)` over
`D.E`. For `X = lValueData H ϑ`, the lift data of `ν ϑ`, the form `X.kernelForm g` on `U(n)` is the
theta kernel at `g` of the block datum `X.descentPair.blockDatum`, with unscaled derivatives. Its
value at `h`, times the normalising factor, is the sum of the values of the scaled theta kernel
`pointKernel H ϑ` at `(g * twistResidueLift A, h)`. Here `A` runs over the families of units of the
residue fields at the modulus of `ϑ`, and `twistResidueLift A` is an integral lift of `A⁻¹`.

The factor is `a ^ card n * b ^ p.rowLengthSum`. The number `a = P.vacuumScale D.towerExp` makes the
vacuum Schwartz function of rank one integral. The number `b` scales the variables of the Taylor
series: it is the period scale `P.jetScale D.towerExp` times the conjugate of `D.piMBar`, an integer
of `P.K` of norm `D.M`. -/
lemma smul_kernelForm_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (g : Gf D.E Unit)
    (h : Gf D.E n) :
    (P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^
      p.rowLengthSum) •
        (lValueData H ϑ).kernelForm g h =
      ∑ A : TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (g * (D.levelPlaces ϑ).twistResidueLift A) h := by
  let X : LValueData D.E n := lValueData H ϑ
  have boxes_eq : boxes X.descentPair.columnCount (card n) = p.rowLengthSum := by
    simp [X, boxes, DescentPair.columnCount, mixedWeight, (lValueData H ϑ).one_lt_card,
      Pi.single_apply]
  have form_eq : X.kernelForm g h = ∑ A : TwistGL (D.levelPlaces ϑ) Unit, X.kernelValue 1
      (vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) (X.descentPair.levelModulus 1)
        X.descentPair.identityBlockIndicator) (g * (D.levelPlaces ϑ).twistResidueLift A) h := by
    simp [X, vacuumDatum, kernelForm, kernelValue, DescentPair.blockDatum_eq_sum_modDatum,
      sum_mulVec, rep_apply_apply]
  -- the two scales of `pointKernel` come out of the datum and of the jets as powers
  simp [X, form_eq, smul_sum, kernelValue, pointDatum, boxes_eq, smul_smul, smul_mulVec,
    schurJet_jetSeries_eq_smul (isLiftWeight _) (_ * _)]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character. The form `trivialLift H ϑ` is the normalised theta lift of `ν ϑ`
from `U(1)` to `U(n)`; the character is part of the Weil action, so that the function lifted is the
constant `1`. Its value at a finite adelic point `h` of `U(n)` is the sum of the values of the theta
kernel `pointKernel H ϑ` at `(c.1.out * twistResidueLift c.2, h)`. Here `c.1` runs over the double
cosets of the finite adelic `U(1)` by its rational points and `D.chosenLevel`, `c.1.out` is a
representative, `c.2` runs over the families of units of the residue fields at the modulus of `ϑ`,
and `twistResidueLift c.2` is an integral lift of the inverse family. -/
lemma trivialLift_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (h : Gf D.E n) :
    trivialLift H ϑ h =
      ∑ c : StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistResidueLift c.2) h := by
  -- the classes of `U(1)` at this level have no automorphisms, so the class sum is a plain sum
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  have lift_eq : (lValueData H ϑ).trivialLift =
      ∑ c : StdClasses (n := Unit) D.chosenLevel, (lValueData H ϑ).kernelForm c.out := by
    change classSum (stdSpace D.E Unit).Γf D.chosenLevel (lValueData H ϑ).kernelForm = _
    rw [classSum, ← finsum_eq_sum_of_fintype]
    exact finsum_congr fun c ↦ by simp [classAut_eq]
  rw [sum_prod_type, trivialLift, lift_eq]
  simp only [← smul_kernelForm_apply, apply_eq_evalForm, map_smul, map_sum, smul_sum]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `l` a prime that does not divide the norm of the modulus of `ϑ`, `j` an
embedding of `ℂ` into `ℂ_[l]`, and `g`, `h` finite adelic points of `U(1)` and `U(n)`. Let `M = D.M`
be the product of the two level primes, `f = D.f` the number of infinite places of `D.E`, and
`d = P.d` the prime with `P.K = ℚ(√-d)`. Then `p.denomBound = M ^ (4 f z) * (M d) ^ p.rowLengthSum`
times the value at `(g, h)` of the theta kernel `pointKernel H ϑ` has gauge at most `1` at the point
`h` with respect to `j`: the inverse of `h`, acting in the highest weight of the lift with no power
of the determinant, moves it to a vector whose coordinates have absolute value at most `1`. -/
lemma weylGauge_denomBound_smul_pointKernel_le_one (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] {j : PadicPlace l} (g : Gf D.E Unit) (h : Gf D.E n) (hl : l.Coprime ϑ.normQ) :
    weylGauge (ι := j) (lValueData H ϑ).descentPair.columnCount 0 h
      ((p.denomBound : ℂ) • pointKernel H ϑ g h) ≤ 1 := by
  -- `p.denomBound` clears the denominators of the datum `pointDatum H ϑ` and those of the jets; so
  -- the kernel of `p.denomBound • pointDatum H ϑ` does not increase gauges, and the vector `1` has
  -- gauge one.
  let X : LValueData D.E n := lValueData H ϑ
  let datumDenom : ℕ := (D.M ^ 1) ^ (2 * Core.numInfPlaces (P.E D.towerExp) * card (n × Unit))
  have h_std : (datumDenom : ℂ) • (pointDatum H ϑ).1 ∈ Parameters.standardData _ (D.M ^ 1 : ℕ) :=
    smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by grind [DescentPair.identityBlockIndicator, one_mem, zero_mem]) hl
  have h_den : datumDenom * (D.M ^ 1 * P.d) ^ boxes X.descentPair.columnCount (card n) ∣
      p.denomBound := by
    simp [X, datumDenom, denomBound, boxes, DescentPair.columnCount, mixedWeight,
      (lValueData H ϑ).one_lt_card, ← H.1, Pi.single_apply]
  have h_raises : (p.denomBound : ℂ) • pointDatum H ϑ ∈
      (thetaKernel X.isLiftWeight (star ↑D.piMBar * P.jetScale D.towerExp) X.charW_hasWeight
        X.charV_hasWeight ⊤).raises 1 1 1 :=
    smul_mem_raises_of_dvd _ h_std norm_star_piMBar_le_one h_den
  -- the jet at `(g, h)` applied to `1` is the kernel value by definition; the weight of `U(1)` is
  -- trivial, so `1` has gauge one
  simpa +contextual [weylGauge, weylRep, schur_eq_one] using! h_raises g h 1

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `l` a prime that does not divide the norm of the modulus of `ϑ`, and
`j` an embedding of `ℂ` into `ℂ_[l]`. Then the theta lift `trivialLift H ϑ` of `ν ϑ` to `U(n)`,
times the natural number `p.denomBound`, is a form integral at `j`. -/
lemma denomBound_smul_trivialLift_mem_integralForms (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] (j : PadicPlace l) (hl : l.Coprime ϑ.normQ) :
    (p.denomBound : ℂ) • trivialLift H ϑ ∈ LevelForm.integralForms j := by
  -- The value at `h` is a sum of kernel values, each integral after scaling by `p.denomBound`,
  -- and the gauge is ultrametric.
  intro h
  change weylGauge (lValueData H ϑ).descentPair.columnCount (lValueData H ϑ).descentPair.detExp h
    ((p.denomBound : ℂ) • trivialLift H ϑ h) ≤ 1
  rw [trivialLift_apply, Finset.smul_sum,
    show (lValueData H ϑ).descentPair.detExp = 0 from funext fun τ ↦ by simp]
  exact weylGauge_sum_le h zero_le_one fun c _ ↦
    weylGauge_denomBound_smul_pointKernel_le_one H ϑ _ h hl

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character whose modulus has norm `N = ϑ.normQ`. The number
`integralAlgebraicPart H ϑ = D.chosenGroupOrder * p.denomBound ^ 2 * ‖φ‖ ^ 2 / N ^ (2 z - 1)`, where
`φ = trivialLift H ϑ` is the normalised theta lift of `ν ϑ` to `U(n)`, is integral at every prime
that does not divide `N`. -/
lemma integralAlgebraicPart_mem_integralAway (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ∈ Seesaw.integralAway ϑ.normQ := by
  -- The form `φ` is integral at `j` and at `j ∘ conj`, so its squared norm is integral up to the
  -- orders of the stabilisers; the norm of the modulus is a unit.
  intro l _ hl j
  let φ : (lValueData H ϑ).descentPair.FormV := (p.denomBound : ℂ) • trivialLift H ϑ
  have h_inner : ‖j (D.chosenGroupOrder • inner ℂ φ φ)‖ ≤ 1 :=
    LevelForm.norm_nsmul_inner_le_one φ φ ⟨j⟩
      (D.card_classAut_dvd_chosenGroupOrder (H.1.trans_le D.nat_le_of_hasLogBound)
        levelOf_le_stdLevel)
      (denomBound_smul_trivialLift_mem_integralForms H ϑ _ hl)
      (denomBound_smul_trivialLift_mem_integralForms H ϑ _ hl)
  have h_value : integralAlgebraicPart H ϑ =
      D.chosenGroupOrder • inner ℂ φ φ / (ϑ.normQ : ℂ) ^ (card n - 1) := by
    simp [φ, integralAlgebraicPart, algPart, inner_self_eq_norm_sq_to_K, norm_smul, mul_pow,
      mul_assoc, mul_div_assoc]
  rwa [h_value, map_div₀, map_pow, map_natCast, norm_div, norm_pow, hl.norm_natCast_eq_one, one_pow,
    div_one]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `φ = trivialLift H TameChar.one` be the normalised theta lift of `ν` to `U(n)`, with no
twist. The number `integralAlgebraicPart H TameChar.one`, the squared norm `‖φ‖ ^ 2` times the
natural number `D.chosenGroupOrder * p.denomBound ^ 2`, is integral at every prime `l`: its image
under every field isomorphism `ι : ℂ ≃+* PadicAlgCl l` has norm at most one. -/
lemma norm_integralAlgebraicPart_one_le_one (H : p.HasLiftRank n) {l : ℕ} [Fact l.Prime]
    (ι : ℂ ≃+* PadicAlgCl l) :
    ‖ι (integralAlgebraicPart H TameChar.one)‖ ≤ 1 := by
  -- The modulus of the trivial character is empty, so every prime `l` is allowed.
  have h_coprime : l.Coprime (TameChar.one : D.TameChar).normQ := by
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  calc ‖ι (integralAlgebraicPart H TameChar.one)‖
      = ‖complexToCp ι (integralAlgebraicPart H TameChar.one)‖ :=
        (PadicComplex.norm_extends l _).symm
    _ ≤ 1 := integralAlgebraicPart_mem_integralAway H TameChar.one l h_coprime (complexToCp ι)

/-! ### One group ring element for all twists -/

/-- The index set of the sum in `trivialLift_apply`: pairs of a class of `U(1)` at the principal
level at the chosen places and a family of units of the residue fields at the modulus of `ϑ`. -/
abbrev TrivialLiftIndex : Type :=
  StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit

/-- The finite point of `U(1)` attached to an index: the representative of the class times
`twistResidueLift` of the family of units, a lift of the inverse family. -/
abbrev liftPoint (a : TrivialLiftIndex ϑ) : Gf D.E Unit :=
  a.1.out * (D.levelPlaces ϑ).twistResidueLift a.2

/-- Let `p = (ν, z)` be a pair with `z ≥ 2`, let `n` have `2 z` elements, and let `ϑ`, `ϑ'` be tame
characters with the same modulus. The value of the lift of `ν ϑ'` at a finite point `h` of `U(n)` is
the sum over `a` of `ϑ'(det (1, g))⁻¹` times the value at `(g, h)` of the theta kernel of `p`
twisted by `ϑ.pow 0`, the trivial character regarded as tame of modulus `ϑ.Q`. Here `a` is a class
of `U(1)` at the principal level at the chosen places with a family of units of the residue fields
at the modulus, `g = liftPoint ϑ a` is the finite point of `U(1)` attached to `a`, and `(1, g)` is
the adelic point with component `1` at the infinite places and finite part `g`. -/
lemma trivialLift_apply_eq_sum_smul (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) (h : Gf D.E n) :
    trivialLift H ϑ' h = ∑ a : TrivialLiftIndex ϑ,
      (ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a)) : ℂ)⁻¹ •
        pointKernel H (ϑ.pow 0) (liftPoint ϑ a) h := by
  obtain ⟨χ, Q, ψ, hasWeight, ψ_eq_one, star_notMem, coprime⟩ := ϑ'
  obtain rfl : Q = ϑ.Q := hQ
  -- the character is a scalar factor of the Weil action (`pairWeil_apply`); the point datum and
  -- the points `liftPoint` depend on the modulus only
  simp [trivialLift_apply, TameChar.pow, kernelValue, pairWeil_apply, rankTwist, smul_smul,
    smul_mulVec]
  -- the scalar factors of the two sides agree up to their order
  ac_rfl

/-- The class sum over `U(2 z)`, at the level of the lift, of the Gram pairing of the values at
`liftPoint ϑ b` and `liftPoint ϑ a` of the kernel of the trivial character of modulus `ϑ.Q`. A
single term of the lift need not have this level; the sum is taken at fixed representatives of the
classes. -/
def kernelPairing (a b : TrivialLiftIndex ϑ) : ℂ :=
  classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
    gramForm (pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k) (pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k)

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ`, `ϑ'` be tame characters with the same modulus. The squared norm of the theta lift
`trivialLift H ϑ'` of `ν ϑ'` to `U(n)` (the class sum, at the level of the lift, of the Gram
pairings of its values with themselves) is the sum of the numbers
`ϑ'(det (g b / g a)) * kernelPairing H ϑ a b`, where `g a` is the adelic point of `U(1)` with
component `1` at the infinite places and finite part `liftPoint ϑ a`. Here `a`, `b` run over
`TrivialLiftIndex ϑ`, and `kernelPairing H ϑ a b` is the same class sum for the kernels of `p`
twisted by the trivial character of that modulus, taken at `g b` and `g a`. -/
lemma norm_sq_trivialLift_eq_sum (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) :
    (‖trivialLift H ϑ'‖ : ℂ) ^ 2 =
      ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
        ϑ'.toAutChar.1 (G.det (s := 1) ((1, liftPoint ϑ b) / (1, liftPoint ϑ a))) *
          kernelPairing H ϑ a b := by
  -- the level depends on the modulus only
  have levelGroup_eq : (lValueData H ϑ').descentPair.levelGroup =
      (lValueData H ϑ).descentPair.levelGroup := by
    obtain ⟨⟩ := ϑ'
    cases hQ
    rfl
  let c (a : TrivialLiftIndex ϑ) : Circle := ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a))
  calc (‖trivialLift H ϑ'‖ : ℂ) ^ 2
      = classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
          gramForm (trivialLift H ϑ' k) (trivialLift H ϑ' k) := by
        simp [← coe_algebraMap, ← inner_self_eq_norm_sq_to_K, inner, levelGroup_eq,
          LevelForm.innerAt_eq_stdClassSum]
    -- expand both arguments of the sesquilinear form; `conj (c b)⁻¹ = c b`
    _ = ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
          (c a : ℂ)⁻¹ * (c b * kernelPairing H ϑ a b) := by
        simp [c, trivialLift_apply_eq_sum_smul H ϑ hQ, mul_sum, classSum_sum, ← coe_inv_eq_conj,
          ← mul_classSum, kernelPairing]
    _ = _ := by simp_rw [c, map_div, Circle.coe_div, div_eq_inv_mul, mul_assoc]

/-- The number `kernelPairing H ϑ a b` is the class sum over the unitary group `U(n)` of the pairing
of the kernel values at `liftPoint ϑ b` and `liftPoint ϑ a`. Times
`D.chosenGroupOrder * p.denomBound ^ 2` it is integral at every prime `l` that does not divide the
norm of the modulus: its image under an embedding `j` of `ℂ` into `ℂ_[l]` has norm at most `1`. -/
lemma mul_kernelPairing_mem_embValRing (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (a b : TrivialLiftIndex ϑ) {l : ℕ} [Fact l.Prime] (hl : l.Coprime ϑ.normQ) (j : PadicPlace l) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b ∈ embValRing (ι := j) := by
  have scaled_eq : (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b =
      D.chosenGroupOrder • classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup
        fun k : Gf D.E n ↦
          gramForm ((p.denomBound : ℂ) • pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k)
            ((p.denomBound : ℂ) • pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k) := by
    simp [kernelPairing, ← mul_classSum, sq, mul_assoc]
  rw [scaled_eq]
  -- the orders of the automorphism groups divide `D.chosenGroupOrder`
  refine smul_classSum_mem _ (D.card_classAut_dvd_chosenGroupOrder
    (H.1.trans_le D.nat_le_of_hasLogBound) levelOf_le_stdLevel) fun k ↦ ?_
  -- both kernel values, scaled by `p.denomBound`, have gauge at most one
  apply gramForm_mem_embValRing <;> exact weylGauge_denomBound_smul_pointKernel_le_one H (ϑ.pow 0) _
    k hl

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character of modulus `Q`. For a tame character `ϑ'`, the number
`integralAlgebraicPart H ϑ'` is
`D.chosenGroupOrder * p.denomBound ^ 2 * ‖trivialLift H ϑ'‖ ^ 2 / ϑ'.normQ ^ (2 z - 1)`: the squared
norm of the theta lift of `ν ϑ'` to `U(n)`, divided by a power of the norm of the modulus and
multiplied by a natural number that does not depend on `ϑ'`. This function of `ϑ'` is an integral
measure at `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and numbers `c a`, integral at the
primes that do not divide the norm of `Q`, such that its value at every `ϑ'` of modulus `Q` is
`∑ a, c a * ϑ' (u a)`. -/
lemma isIntegralMeasure_integralAlgebraicPart (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    ϑ.IsIntegralMeasure (integralAlgebraicPart H) := by
  -- By `norm_sq_trivialLift_eq_sum` the squared norm is a sum over pairs of indices; the points are
  -- the determinants of the quotients, the coefficients the scaled pairings.
  let u (x : TrivialLiftIndex ϑ × TrivialLiftIndex ϑ) : unitary (𝔸 D.E) :=
    G.det (s := 1) ((1, liftPoint ϑ x.2) / (1, liftPoint ϑ x.1))
  let c (x : TrivialLiftIndex ϑ × TrivialLiftIndex ϑ) : ℂ :=
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ x.1 x.2 *
      (ϑ.normQ ^ (card n - 1) : ℂ)⁻¹
  refine ⟨TrivialLiftIndex ϑ × TrivialLiftIndex ϑ, inferInstance, u, c, ?_, ?_⟩
  · rintro ⟨a, b⟩ l _ hl j
    -- the norm of the modulus is an `l`-adic unit
    have norm_inv_mem : (ϑ.normQ ^ (card n - 1) : ℂ)⁻¹ ∈ embValRing (ι := ⟨j⟩) :=
      show ‖j _‖ ≤ 1 by rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow,
        hl.norm_natCast_eq_one, one_pow, inv_one]
    exact mul_mem (mul_kernelPairing_mem_embValRing H ϑ a b hl ⟨j⟩) norm_inv_mem
  · intro ϑ' hQ
    rw [integralAlgebraicPart, algPart, norm_sq_trivialLift_eq_sum H ϑ hQ,
      show ϑ'.normQ = ϑ.normQ by rw [TameChar.normQ, hQ], ← sum_prod_type', sum_div,
      mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring

end CriticalPair

end New.Data

end

end GrhPort2

-- New.OneLift.HeckeValues.PeriodAtOne
section GrhPort3

/-!
# The period of a determinant theta kernel (used in rank two for the L-value at z = 1)

The period of a theta kernel for the pair `(I_n, I_n)` of standard definite spaces (`New.stdSpace`),
with polynomial `∏ τ, det ^ c τ` and finite datum a character of the determinant modulo `𝔪`.

* `New.Rows.detKernel`, `New.Rows.detPeriod`: the kernel on the finite adelic group and its class
  sum.
* `New.Rows.detPeriod_eq_stdClassSum_sum`: the period is the class sum of the sums, over
  `GL_n(O/𝔪)`, of the kernel values for the indicator of the unit matrix.
* `New.Rows.detPeriod_insert`: if `α` has weight `-c` and tame part `ψ` trivial outside `𝔪`, adding
  a prime `v` to `𝔪` multiplies the period by `∏ l < card n, (1 - q ^ l X)`. Here `q` is the norm of
  `v` and `X` is the inverse of the scalar `α.frobValue n v` (`New.AutChar.frobValue`).

`New.stdClassSum K f` is the sum of `f g / #Aut g` over the classes of level `K`; `New.stdLevel` is
the stabiliser of the standard lattice; `α.HasWeight e ψ` says that `α` has weight `e` and tame part
`ψ`; `𝔪.places` is the set of primes of the modulus `𝔪` and `𝔪.charOfTamePart ψ` the character
modulo `𝔪` made of `ψ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible by
  both w and w̄.
* `New.WeilData`: the fixed choices on the CM field E that define the Weil representations (a purely
  imaginary element, a self-dual finite idele and a splitting character).
* `α.frobValue n v`: the number χ(ϖ) q ^ (N/2), where N is the cardinality of `n`, χ is the Hecke
  character `α.spaceChar N`, ϖ a uniformiser at `v` and q the norm of `v`.

## Relation to the literature

See `New.Congruences.Selmer.ClassSums`.
-/

namespace New.Rows

open Matrix Finset Fintype RingHom Space SiegelWeil Set

attribute [local instance low] Fintype.ofFinite

variable {E : Type} {n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {α : AutChar E} {c : NumberField.InfinitePlace E → ℕ} {𝔪 𝔪' : Modulus E}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

section Definitions

variable (n) (α : AutChar E) (c : NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E)
  (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)

/-- The theta kernel (`New.modKernelStdSpace`) of the pair (I_n, I_n) of standard definite spaces,
at the point (1, h) with h finite adelic. Both characters of the pair are α, the datum is the
function Ψ on matrices modulo 𝔪 and the polynomial is the product over τ of the c_τ-th powers of
the determinant of the matrix of variables at τ (`New.Rows.variableMinor τ id id`). The character α
twists the Weil action, so the factor α(det h) is part of the kernel. -/
noncomputable def detKernel (Ψ : Matrix n n 𝔪.ResidueRing → ℂ) : Gf E n → ℂ :=
  fun g ↦
    modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ
      (∏ τ : NumberField.InfinitePlace E, variableMinor τ id id ^ c τ)
      1 g

/-- The period: the class sum, at the level of the standard lattice, of `New.Rows.detKernel` for the
datum `x ↦ χ (det x)`. Here `ψ` is a family of characters `ψ w` of the residue fields and `χ` is the
character modulo `𝔪` with local components `ψ w`. -/
noncomputable def detPeriod : ℂ :=
  stdClassSum (stdLevel E n) (detKernel n α c 𝔪 fun x ↦ 𝔪.charOfTamePart ψ (det x))

end Definitions

section

omit [WeilData E]

/-- For a square matrix `x` over the residue field at `v`, the product of `1 - q ^ l` over
`l < card n - x.rank`, with `q = v.q` the norm of `v`, is the value of the trivial character at
`det x`. So it is `1` if `x` is invertible and `0` otherwise. -/
lemma prod_range_corank_one_sub_q_pow (v : FinPlace E) (x : Matrix n n (ResField v)) :
    ∏ l ∈ .range (card n - x.rank), (1 - v.q ^ l : ℂ) = (1 : MulChar (ResField v) ℂ) x.det := by
  by_cases hx : IsUnit x
  · simp [rank_of_isUnit, hx, MulChar.one_apply ((isUnit_iff_isUnit_det x).1 hx)]
  · have h_corank : 0 < card n - x.rank := by
      simp [card_sub_rank_eq_finrank_ker, zero_lt_iff, coe_mulVecLin, LinearMap.ker_eq_bot, hx,
        mulVec_injective_iff_isUnit]
    rw [MulChar.map_nonunit _ (mt (isUnit_iff_isUnit_det x).2 hx)]
    -- the factor at `l = 0` vanishes
    exact prod_eq_zero (i := 0) (Finset.mem_range.2 h_corank) (by simp)

/-- Let `ψ` be a family of multiplicative characters `ψ w` of the residue fields of `E`, and let `χ`
be the character modulo a modulus `𝔫` with local components `ψ w`. The lift to finite adelic
matrices of `x ↦ χ (det x)` sends a matrix integral at all primes `w` of `𝔫` to the product of the
`ψ w (det (S w))`, with `S w` its reduction at `w`, and every other matrix to `0`. -/
lemma liftFn_charOfTamePart_det_eq_residueDatum {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (𝔫 : Modulus E) :
    𝔫.liftFn ((fun x : Matrix n n 𝔫.ResidueRing ↦ 𝔫.charOfTamePart ψ x.det) ∘ vecToMatrix) =
      residueDatum Subtype.val fun S : (w : 𝔫.places) → Matrix n n (ResField w.1) ↦
        ∏ᶠ w : 𝔫.places, ψ w (S w).det := by
  simpa [← mapMatrix_apply, ← map_det] using!
    liftFn_eq_residueDatum (𝔪 := 𝔫) Subtype.range_coe.symm
      fun S ↦ ∏ᶠ w, ψ _ (det (n := n) (S w))

/-- Let `ψ` be a family of multiplicative characters `ψ w` of the residue fields of `E`. The residue
datum (`New.residueDatum`) of a function at some places is that function of the reductions of an
adelic matrix integral at these places, and `0` elsewhere. If the primes of `𝔪'` are those of `𝔪`
and one new prime `v`, the datum of `S ↦ ∏ ψ w (det (S w))` over the primes `w` of `𝔪'` is the
product of the datum of `ψ v ∘ det` at `v` and of the same datum over the primes of `𝔪`. -/
lemma residueDatum_singleton_mul {𝔪 𝔪' : Modulus E}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {v : FinPlace E} (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) :
    (residueDatum (fun _ : Unit ↦ v) (fun S : Unit → Matrix n n (ResField v) ↦ ψ v (S ()).det) *
        residueDatum Subtype.val fun S : (w : 𝔪.places) → Matrix n n (ResField w.1) ↦
          ∏ᶠ w : 𝔪.places, ψ w (S w).det) =
      residueDatum Subtype.val fun S : (w : 𝔪'.places) → Matrix n n (ResField w.1) ↦
        ∏ᶠ w : 𝔪'.places, ψ w (S w).det := by
  classical
  ext x
  -- integral at the places of `𝔪'` means integral at those of `𝔪` and at `v`
  have h_int : (∀ (w : 𝔪'.places) (p : n × n), x p w ∈ LocInt w.1) ↔
      (Unit → ∀ p : n × n, x p v ∈ LocInt v) ∧
        ∀ (w : 𝔪.places) (p : n × n), x p w ∈ LocInt w.1 := by
    simp only [Subtype.forall, h_places, mem_insert_iff, forall_const]
    grind
  let ψDetAt (w : FinPlace E) : ℂ :=
    ψ w ((vecToMatrix x : Matrix n n (𝔸f E)).map (residueOrZero ∘ evalAt w)).det
  have h_prod : ∏ᶠ w : 𝔪'.places, ψDetAt w = ψDetAt v * ∏ᶠ w : 𝔪.places, ψDetAt w := by
    simp only [finprod_set_coe_eq_finprod_mem, h_places, finprod_mem_insert _ hv (Set.toFinite _)]
  simp only [Pi.mul_apply, residueDatum, ite_zero_mul_ite_zero]
  exact if_congr h_int.symm h_prod.symm rfl

end

/-- Let α have weight −c and tame part ψ. Then `detKernel n α c 𝔪 Ψ`, the theta kernel of the pair
(I_n, I_n) with datum Ψ modulo 𝔪 and polynomial ∏_τ det ^ c_τ, is, as a function on the finite
adelic points of U(I_n), invariant under left multiplication by rational points. -/
lemma detKernel_stdEmbFin_mul [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (Ψ : Matrix n n 𝔪.ResidueRing → ℂ) (γ : U (stdSpace E n).J) (g : Gf E n) :
    detKernel n α c 𝔪 Ψ (stdEmbFin γ * g) = detKernel n α c 𝔪 Ψ g := by
  set Q := ∏ τ : NumberField.InfinitePlace E, variableMinor (n := n) (n' := n) τ id id ^ c τ with hQ
  -- Substituting `γ⁻¹` multiplies `Q = ∏ det ^ c` by `∏ (det γ ^ c)⁻¹`: this is
  -- `twoSidedSubst_stackedDetProd` for determinants without constant rows.
  have h_subst : twoSidedSubst (fun τ ↦ γ⁻¹.1.1.map (Φ τ)) 1 Q =
      (∏ τ, (Φ τ γ.1.1.det ^ c τ)⁻¹) • Q := by
    simpa [hQ, stackedDetProd, stackedDet, ← det_submatrix_equiv_self (.symm (.emptySum _ n)),
      ← map_det, ← mapMatrix_apply] using!
      twoSidedSubst_stackedDetProd (ι := fun τ ↦ Fin (c τ)) (.emptySum Empty n) 0
        (fun τ ↦ γ⁻¹.1.1.map (Φ τ)) 1
  -- Translating the kernel by `γ` gives the factor `∏ det γ ^ c`, which cancels it.
  have h_transl : modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ Q 1 (stdEmbFin γ * g) =
      (∏ τ, Φ τ γ.1.1.det ^ c τ) *
        modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ (twoSidedSubst (fun τ ↦ γ⁻¹.1.1.map (Φ τ)) 1 Q) 1
          g := by
    simpa [Prod.mk_one_one, ← Pi.one_def] using! modKernelStdSpace_embFin_mul hα hα 𝔪 Ψ Q 1 γ 1 g
  simp only [detKernel, ← hQ]
  rw [h_transl, h_subst]
  simp only [modKernelStdSpace, ← modKernelBilin_apply, map_smul, smul_eq_mul, prod_inv_distrib]
  exact mul_inv_cancel_left₀ (by simp [prod_ne_zero_iff, γ.1.det_ne_zero]) _

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`. Write
`detKernel n α c 𝔪 Ψ` for the theta kernel of the pair `(I_n, I_n)` with characters `α`, datum `Ψ`
modulo `𝔪` and polynomial `∏ τ, det ^ c τ`, a function on the finite adelic points of `U(I_n)`.
The period `detPeriod n α c 𝔪 ψ` is its class sum, at the level of the standard lattice, for the
datum `χ ∘ det`, with `χ` the character modulo `𝔪` made of `ψ`. It equals the class sum of the
function sending `g` to the sum, over `y` in `GL_n(O/𝔪)`, of the values at `g * liftMod y` of the
kernel for the indicator of the unit matrix; `liftMod y` is a lift of `y` to the stabiliser of the
standard lattice. -/
lemma detPeriod_eq_stdClassSum_sum
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) :
    detPeriod n α c 𝔪 ψ =
      stdClassSum (stdLevel E n) fun g : Gf E n ↦
        ∑ y : GL n 𝔪.ResidueRing, detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y) := by
  -- The character of the determinant is a combination of indicators of invertible matrices.
  have h_expand : (fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ (det x)) =
      ∑ y : GL n 𝔪.ResidueRing, 𝔪.charOfTamePart ψ y.1.det • fun x ↦ if y.1 = x then 1 else 0 := by
    rw [pi_eq_sum_univ fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ (det x),
      ← sum_of_injective _ Units.val_injective _ _ _ (fun _ ↦ rfl)]
    -- outside the image of `GL_n` the determinant is no unit, so the character vanishes there
    simp +contextual [← IsUnit.eq_1, MulChar.map_nonunit, isUnit_iff_isUnit_det]
  -- Translation by `liftMod y` turns the indicator of `1` into that of `y`, times the character.
  have h_move (g : Gf E n) (y : GL n 𝔪.ResidueRing) :
      detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y) =
        𝔪.charOfTamePart ψ y.1.det * detKernel n α c 𝔪 (fun x ↦ if y.1 = x then 1 else 0) g := by
    -- `↓`: the translation has to move to the datum before the kernel becomes bilinear in it
    simp +unfoldPartialApp [detKernel, ← modKernelBilin_apply, ↓modKernel_mul_stdLevel_right,
      hα.apply_det_eq_charOfTamePart hψ, -coe_units_inv, Pi.single_apply]
  -- The kernel is linear in the datum.
  simp only [detPeriod, h_expand, h_move]
  simp +unfoldPartialApp [detKernel, ← modKernelBilin_apply]

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`. Write
`detKernel n α c 𝔪 Ψ` for the theta kernel of the pair `(I_n, I_n)` of standard definite spaces
with characters `α`, datum `Ψ` modulo `𝔪` and polynomial `∏ τ, det ^ c τ`, a function on the finite
adelic points of `U(I_n)`. For the datum `x ↦ χ (det x)`, with `χ` the character modulo `𝔪` made
of `ψ`, it is invariant under right translation by the stabiliser `stdLevel E n` of the standard
lattice. -/
lemma stdLevel_le_rightStabilizer_detKernel
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) :
    stdLevel E n ≤ rightStabilizer
      (detKernel n α c 𝔪 fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ x.det) := by
  intro k hk g
  -- Right translation by `k` replaces the datum by `y ↦ α (det k) χ (det (k⁻¹ y))`.
  have h_datum : (α.val (detFin 1 k) : ℂ) • (fun y : Matrix n n 𝔪.ResidueRing ↦
      𝔪.charOfTamePart ψ ((𝔪.reductionGL ⟨k, hk⟩)⁻¹.val * y).det) =
      fun y : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ y.det := by
    ext y
    simp [hα.apply_det_eq_charOfTamePart hψ ⟨k, hk⟩, ← map_mul, ← det_mul]
  simp only [detKernel, modKernelStdSpace]
  rw [modKernel_mul_stdLevel_right (k := ⟨k, hk⟩), h_datum]

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`, and let the primes
of `𝔪'` be those of `𝔪` and one new split prime `v`. Translate the datum of `χ ∘ det` modulo `𝔪`,
with `χ` the character made of `ψ`, in the Weil representation `pairWeil` by the transposed Hecke
coset representative of a subspace `U` of `(O/v)^n`, placed at `v` in the unitary group by
`ofSplitPlace`. The sum over `U` of these translates, with coefficients
`heckePolyCoeff X U = (-X) ^ i * q ^ (i choose 2)` for `i = dim U`, `q` the norm of `v` and `X` the
inverse of `α.frobValue n v`, is the datum of `χ ∘ det` modulo `𝔪'`. -/
lemma sum_heckePolyCoeff_smul_modDatum_eq_modDatum
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) {v : FinPlace E} (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) (h_split : v.IsSplit)
    (P : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns 1 1)))) :
    ∑ U : Submodule (ResField v) (n → ResField v),
        heckePolyCoeff (α.frobValue n v)⁻¹ U • pairWeil (stdSpace E n) (stdSpace E n) α α
          ((1, 1), 1, ofSplitPlace h_split (transposeGL (basicCosetRep U)))
          (modDatum (stdSpace E n) (stdSpace E n) 𝔪 (𝔪.charOfTamePart ψ ·.det) P) =
      modDatum (stdSpace E n) (stdSpace E n) 𝔪' (𝔪'.charOfTamePart ψ ·.det) P := by
  have h_conjDisjoint : (insert v 𝔪.places).IsConjDisjoint := by
    simpa [h_places] using 𝔪'.isConjDisjoint_places
  have h_unr : CharUnramifiedAt α.baseChange.finPart v :=
    hα.charUnramifiedAt (hψ v hv) (by simp_all)
  -- The datum for `𝔪` is the vacuum at `v`, which lies outside `𝔪.places` and its conjugate.
  set f := modDatum (stdSpace E n) (stdSpace E n) 𝔪 (𝔪.charOfTamePart ψ ·.det) P with hf
  have h_vac : ((stdSpace E n).hom (stdSpace E n)).projOn {v} f = f := by
    rw [hf, modDatum, projOn_integrated,
      projOn_schrodingerOp_vacElem _ (show Disjoint 𝔪.places.conjClosure {v} by grind)]
  -- Hence the sum puts in, at `v`, the product of `1 - q ^ l` over `l < corank`. This is the
  -- indicator of the invertible matrices, that is `ψ v ∘ det`, as `ψ v` is trivial.
  rw [(sum_heckePolyCoeff_smul_pairWeil h_unr h_unr h_split h_vac (α.frobValue n v)⁻¹).1]
  have hq_ne : (√v.q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr v.q_pos)).ne'
  have hX : α.frobValue n v ≠ 0 := by
    unfold AutChar.frobValue HeckeChar.atUniformizer
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ hq_ne)
  have h_local (x : Matrix n n (ResField v)) :
      ∏ l ∈ .range (card n - x.rank), (1 - v.q ^ l : ℂ) = ψ v x.det := by
    rw [hψ v hv, prod_range_corank_one_sub_q_pow]
  simp only [hf, modDatum, integrated_schrodingerOp, qPochhammer, inv_mul_cancel₀ hX, mul_one,
    h_local, liftFn_charOfTamePart_det_eq_residueDatum]
  -- The functions put in by `schrodingerOp` at `v` and at `𝔪.places` join to one function at
  -- `𝔪'.places = {v} ∪ 𝔪.places`.
  rw [← residueDatum_singleton_mul hv h_places, h_places, ← Set.singleton_union]
  have : IsSchwartzBruhat {v} (residueDatum (fun _ : Unit ↦ v)
      fun x : Unit → Matrix n n (ResField v) ↦ ψ v (x ()).det) := by
    simpa using isSchwartzBruhat_residueDatum (w := fun _ : Unit ↦ v)
      (fun x : Unit → Matrix n n (ResField v) ↦ ψ v (x ()).det) (by simpa)
  have : IsSchwartzBruhat 𝔪.places (residueDatum (Subtype.val : 𝔪.places → FinPlace E)
      fun S ↦ ∏ᶠ w : 𝔪.places, ψ w (S w : Matrix n n (ResField (w : FinPlace E))).det) :=
    by rw [← liftFn_charOfTamePart_det_eq_residueDatum (n := n) (ψ := ψ) 𝔪]; infer_instance
  exact (schrodingerOp_union (S := {v}) _ h_conjDisjoint (disjoint_singleton_left.2 hv) _).symm

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`, and let the primes
of `𝔪'` be those of `𝔪` and one new prime `v`, of norm `q`. Let `X` be the inverse of
`α.frobValue n v`, which is the value at a uniformiser at `v` of the Hecke character `α.spaceChar N`
times `q ^ (N/2)`, where `N = card n`. Then the period for `𝔪'` is `∏ l < N, (1 - q ^ l X)`, which
is `qPochhammer q N X`, times the period for `𝔪`.

The factor is the sum, over the subspaces `U` of `(O/v)^n`, of the coefficients
`heckePolyCoeff X U`, evaluated by the q-binomial theorem. -/
lemma detPeriod_insert [h : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (v : FinPlace E) (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) :
    detPeriod n α c 𝔪' ψ =
      qPochhammer v.q (Fintype.card n) (α.frobValue n v)⁻¹ * detPeriod n α c 𝔪 ψ := by
  -- The datum for `𝔪'` is a combination of translates of that for `𝔪`, and a translate has the
  -- same period. The new prime `v` splits, as `𝔪'` is prime to its conjugate.
  have h_split : v.IsSplit := fun h_conj_eq ↦
    𝔪'.isConjDisjoint_places.notMem_of_mem_left (a := v) (by simp [h_places]) (by simp [*])
  -- `γ U` is the transpose of the Hecke coset representative at `v` attached to `U`.
  let γ (U : Submodule (ResField v) (n → ResField v)) : Gf E n :=
    ofSplitPlace h_split (transposeGL (basicCosetRep U))
  let X : ℂ := (α.frobValue n v)⁻¹
  -- Applying the theta functional to the identity of the data gives that of the kernels.
  have h_kernel (g : Gf E n) : detKernel n α c 𝔪' (𝔪'.charOfTamePart ψ ·.det) g =
      ∑ U, heckePolyCoeff X U * detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det) (g * γ U) := by
    simp only [detKernel, modKernelStdSpace, modKernel]
    rw [← sum_heckePolyCoeff_smul_modDatum_eq_modDatum (α := α) (c := c) hψ hv h_places h_split]
    simp [pairTheta, rep_apply_apply, Prod.mk_one_one, X, γ]
  -- The kernels have level `stdLevel`, so the class sums are integrals, which do not see
  -- translations.
  have h_level : stdLevel E n ≤ rightStabilizer (detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det)) :=
    stdLevel_le_rightStabilizer_detKernel hψ
  have h_level' : stdLevel E n ≤ rightStabilizer (detKernel n α c 𝔪' (𝔪'.charOfTamePart ψ ·.det)) :=
    stdLevel_le_rightStabilizer_detKernel fun w hw ↦ hψ w (by simp_all)
  have h_smooth :
      detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det) ∈ smoothInvariants (stdSpace E n).Γf :=
    ⟨forall_mem_range.2 (detKernel_stdEmbFin_mul _), Subgroup.isOpen_mono h_level isOpen_stdLevel⟩
  rw [detPeriod, stdClassSum, ← classIntegral_eq_classSum h_level',
    classIntegral_sum univ (fun U ↦ .mulLeft (heckePolyCoeff X U)) γ (fun _ ↦ h_smooth) h_kernel]
  -- The coefficients add up to the product by the `q`-binomial theorem.
  have h_coeff : ∑ U : Submodule (ResField v) (n → ResField v), heckePolyCoeff X U =
      qPochhammer v.q (card n) X := by
    simpa [← card_ResField] using q_binomial_submodule n (ResField v) ⊤ X
  simp [detPeriod, ← sum_mul, classIntegral_eq_classSum h_level, h_coeff, X]

end New.Rows

end GrhPort3

-- New.Congruences.Selmer.ClassSums
section GrhPort4

/-!
# L-values of a pair as integral measures, and avatars of tame characters

For a pair `p` (`New.Data.CriticalPair`: a character `ν` of U(1) and a point `z`) ramified at the
chosen places, ratios of the values `L(z, (ν ϑ)⁻¹)`, as `ϑ` runs over tame characters
(`New.Data.TameChar`), are interpolated over `ℂ` by integral measures. The `ℓ`-adic form is in
`New.Congruences.Selmer.LValueSystems`.

* `New.Data.CriticalPair.exists_isTwistMeasure`: a function `F` of `ϑ` that is an integral measure
  at every modulus (`New.Data.TameChar.IsIntegralMeasure`) and gives a power of the ratio of
  `L`-values `New.Data.CriticalPair.ratio` on twists (`New.Data.CriticalPair.IsTwistMeasure`); the
  cases `z ≥ 2` and `z = 1` are `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` and
  `New.Data.CriticalPair.exists_isTwistMeasure_of_z_eq_one`.
* `New.Selmer.exists_tameChar_invAvatar_eq`: an anticyclotomic Galois character of auxiliary
  modulus that is trivial above `ℓ` is the `ℓ`-adic avatar of the inverse of a tame character
  (`New.Data.TameChar.invAvatar`).

Notions from other files:
* `New.IsAuxiliary S I`: The places of `I` have prime norm, neither they nor their conjugates lie in
  the set `S` of places, and their conjugates lie outside `I`.
* `New.Data.CriticalPair`: A character `p.character` of U(1) of weight `-p.negWeight` with tame part
  `p.tamePart`, and an integer `p.z` with `1 ≤ z ≤ c` at every infinite place.
* `New.Data.TameChar`: A character of U(1) of weight 0, with modulus a finite set `Q` of places and
  tame part `ψ` supported on `Q`; `New.Data.Twist` is the type of those that are twists of `D`.
* `New.Data.IsChosen`: The places dividing a fixed element `D.piM` of `E`; they carry the
  tame part of a pair.
* `New.Data.CriticalPair.ratio`: The absolute value of `L(z, (ν ϑ)⁻¹) / L(z, ν⁻¹)`, without the
  Euler factors at the chosen places, in the numerator also at the modulus of `ϑ`, and their
  conjugates.
* `New.Data.CriticalPair.IsRamified`: The tame part of the pair is nontrivial exactly at the chosen
  places.

## Relation to the literature
Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
relations. The form proved here concerns tame anticyclotomic twists of a fixed modulus, and the
elements are integral at every prime away from it at once. At integers from 2 on, the element is the
squared norm of a theta lift from U(1); at 1 it is a theta period on U(2) times its conjugate and
gives the squared value. Adding a place multiplies the element by Euler factors. Source: N. Katz,
p-adic L-functions for CM fields, Invent. Math. 49 (1978); construction as theta elements:
Bertolini, Darmon, Invent. Math. 126 (1996), adelic form Chida, Hsieh, J. reine angew. Math. 741
(2018); Euler factor: Tamagawa, Ann. of Math. 77 (1963).
-/

open New Matrix Finset Complex Rows WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P}

open scoped Classical in
/-- The properties of a family `F` of values, one for each tame character, by which it interpolates
ratios of twisted and untwisted `L`-values (`p.ratio`). The set `I` holds the exponents of the
inverse Euler factors that a new place in the modulus contributes. At a twist the ratio occurs to
the power `m + 1`, times the `m`-th power of the norm of the modulus. -/
structure IsTwistMeasure (p : D.CriticalPair) (I : Finset ℕ) (m : ℕ) (F : D.TameChar → ℂ) :
  Prop where
  /-- The value at the trivial character is not zero. -/
  apply_one_ne_zero : F TameChar.one ≠ 0
  /-- At each modulus, `F` is evaluation on one combination of points whose coefficients are
  integral at every prime that does not divide the norm of the modulus. -/
  isIntegralMeasure : ∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F
  /-- Adding a place `v` to the modulus multiplies `F` by the inverse Euler factors at `v` with
  the exponents in `I`. -/
  apply_insert : ∀ (ϑ ϑ' : D.TameChar) (v : FinPlace D.E), v ∉ ϑ.Q → ϑ'.Q = insert v ϑ.Q →
    ϑ'.toAutChar = ϑ.toAutChar → ϑ'.tamePart = ϑ.tamePart →
    F ϑ' = F ϑ * ∏ l ∈ I, ∏ ε : ℤˣ,
      (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ l)
  /-- At a twist, `F` is its value at the trivial character times the `m`-th power of the norm of
  the modulus and the `(m + 1)`-th power of the ratio. -/
  apply_twist : ∀ ϑ : D.Twist, F ϑ = F TameChar.one * (ϑ.normQ ^ m * p.ratio ϑ ^ (m + 1))

/-- For a critical pair `p` and a tame character `ϑ`, the product of their tame parts is trivial at
every place off the modulus `D.twistModulus ϑ 2`, whose places are the chosen places (the places
dividing `D.piM`) and those of `ϑ.Q`. -/
lemma tamePart_mul_tamePart_apply_eq_one_of_notMem (p : D.CriticalPair) (ϑ : D.TameChar) :
    ∀ w ∉ (D.twistModulus ϑ 2).places, (p.tamePart * ϑ.tamePart) w = 1 := by
  simp_all [places_twistModulus, p.tamePart_eq_one, ϑ.tamePart_eq_one]

open scoped Classical in
/-- For a critical pair `p = (ν, z)`, with `ν = p.character`, let `H` say that `n` has `2 z`
elements and `z ≥ 2`. Let `ϑ` and `ϑ'` be the same tame character, with moduli `Q` and `Q ∪ {v}`.
Then `integralAlgebraicPart H`, a fixed multiple of `L(z, (ν ϑ)⁻¹)` without the chosen places, the
modulus and their conjugates, is multiplied by `(1 - a / q ^ z) * (1 - a⁻¹ / q ^ z)`, with `q` the
norm of `v` and `a` the value of the base change `x ↦ (ν ϑ)(x / x̄)` at a uniformizer at `v`. -/
lemma integralAlgebraicPart_insert {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (H : p.HasLiftRank n) {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar) :
    integralAlgebraicPart H ϑ' = integralAlgebraicPart H ϑ * ∏ ε : ℤˣ,
      (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ p.z) := by
  obtain ⟨A, -, hA⟩ : ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar, integralAlgebraicPart H ϑ =
      A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z :=
    exists_integralAlgebraicPart_eq_mul_L H
  obtain ⟨hv_star', hv_chosen, hv_star_chosen⟩ :
      star v ∉ ϑ'.Q ∧ ¬D.IsChosen v ∧ ¬D.IsChosen (star v) := by
    -- `↓` rewrites `star v ∉ ϑ'.Q` before `hQ` changes the set.
    simp [IsChosen, D.normQ_mem_and_notMem_of_mem_Q ϑ', ↓ϑ'.star_notMem, hQ]
  have at_star :
      (p.character * ϑ.toAutChar).baseChange.atUniformizer (star v) =
        ((p.character * ϑ.toAutChar).baseChange.atUniformizer v)⁻¹ := by
    apply (p.hasWeight.mul ϑ.hasWeight).atUniformizer_star
    · exact p.tamePart_mul_tamePart_apply_eq_one_of_notMem ϑ v
        (by simp [places_twistModulus, hv, hv_chosen])
    · have hv_star : star v ∉ ϑ.Q := fun h_mem ↦ hv_star' (by simp [hQ, h_mem])
      exact p.tamePart_mul_tamePart_apply_eq_one_of_notMem ϑ (star v)
        (by simp [places_twistModulus, hv_star, hv_star_chosen])
  let φ := (p.character * ϑ.toAutChar)⁻¹.baseChange.finPart
  let S (Q : Finset (FinPlace D.E)) : Set (FinPlace D.E) :=
    ({w : FinPlace D.E | D.IsChosen w} ∪ ↑Q).conjClosure
  simp_rw [hA, hχ, mul_assoc, AutChar.L]
  congr 1
  -- Setting the coefficients at `{v, star v}` to zero multiplies the Euler product by the two
  -- inverse Euler factors.
  obtain ⟨-, -, h_erase⟩ := eulerProd_erase
    (p.hasWeight.mul ϑ.hasWeight).inv.isHeckeOfType.norm_heckeCoeff_le {v, star v}
  have h_coeff : heckeCoeff φ (S ϑ'.Q) = Set.indicator {v, star v}ᶜ (heckeCoeff φ (S ϑ.Q)) := by
    -- The places removed for `ϑ'` are those for `ϑ` together with `v` and `star v`.
    simp [φ, S, funext_iff, heckeCoeff, Set.indicator, hQ]
    grind [star_star]
  have h_factors :
      ∏ w ∈ {v, star v}, (1 - heckeCoeff φ (S ϑ.Q) w * (w.q : ℂ) ^ (-(p.z : ℂ))) =
        ∏ ε : ℤˣ, (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^
          p.z) := by
    simp_all [φ, S, HeckeChar.atUniformizer, heckeCoeff, cpow_neg, Ne.symm]
    grind
  rw [h_coeff, ← h_factors]
  simpa [φ, S] using h_erase p.z (mod_cast H.2)

/-- For a critical pair `p = (ν, z)`, let `H` say that `n` has `2 z` elements and `z ≥ 2`. Then
`integralAlgebraicPart H`, an integral multiple of the algebraic part of the twisted `L`-value at
`z`, has the properties of `IsTwistMeasure {z} 0`: it is nonzero at the trivial character; at each
modulus it is evaluation on finitely many points with coefficients integral away from that modulus
(an integral measure); it is multiplied by the inverse Euler factors with exponent `z` when a place
is added; and at a twist it is its value at the trivial character times `p.ratio`, the absolute
value of the ratio of the twisted to the untwisted `L`-value. -/
theorem isTwistMeasure_integralAlgebraicPart {p : D.CriticalPair} {n : Type} [Fintype n]
    [DecidableEq n] (H : p.HasLiftRank n) :
    p.IsTwistMeasure {p.z} 0 (integralAlgebraicPart H) := by
  refine ⟨integralAlgebraicPart_ne_zero H TameChar.one, isIntegralMeasure_integralAlgebraicPart H,
    fun ϑ ϑ' v hv hQ hχ _ ↦ by simpa using integralAlgebraicPart_insert H hv hQ hχ, fun ϑ ↦ ?_⟩
  simp [ratio_eq_integralAlgebraicPart_div H ϑ,
    mul_div_cancel₀ _ (integralAlgebraicPart_ne_zero H TameChar.one)]

/-- For `p = (ν, z)` a critical pair with `ν = p.character` of weight `-c`, where `c = p.negWeight`,
and `ϑ` a tame character, `ν ϑ υ` has weight `-(c - 1)` and the product of the tame parts of `ν`
and `ϑ` as tame part. Here `υ = upsilonU1` is the restriction to the norm-one ideles of the fixed
splitting Hecke character of `E`. -/
lemma hasWeight_mul_upsilonU1 (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight
      (fun τ : D.Φ ↦ -((p.negWeight τ - 1 : ℕ) : ℤ)) (p.tamePart * ϑ.tamePart) := by
  have h_one_le (τ : D.Φ) : 1 ≤ p.negWeight τ := p.z_mem.1.trans (p.le_negWeight τ)
  exact ((p.hasWeight.mul ϑ.hasWeight).mul_upsilonU1_pow 1).of_weight_eq (by grind [add_zero])

/-- Let `p = (ν, z)` be a critical pair with `ν = p.character` of weight `-c`, whose tame part is
nontrivial exactly at the chosen places, those dividing `D.piM` (`IsRamified`). For a twist `ϑ`, a
tame character whose tame part is nontrivial at each place of its modulus `Q`, let `Λ` be the period
(`detPeriod`) on the rank-two unitary group of the character `ν ϑ υ`, in weight `c - 1`, with the
modulus `D.twistModulus ϑ 2` and the product of the tame parts of `ν` and `ϑ`. Here `υ = upsilonU1`
is the restriction to the norm-one ideles of the fixed splitting Hecke character. Then there is a
constant `C`, independent of `ϑ`, such that `Λ ≠ 0`, `C ≠ 0` and `C * ‖Λ‖ ^ 2` is
`Exchange.lValueProd`: the norms of the places in `S = {w | D.IsChosen w} ∪ Q` multiplied together,
times `|L(1, (ν ϑ)⁻¹)| ^ 2` without the Euler factors at `S` and its conjugate. -/
lemma exists_mul_norm_sq_detPeriod_eq {p : D.CriticalPair} (h_ram : p.IsRamified) :
    ∃ C : ℝ, ∀ ϑ : D.Twist,
      detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
        (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ.toTameChar 2) (p.tamePart * ϑ.tamePart) ≠ 0 ∧
        C ≠ 0 ∧
        C * ‖detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
            (D.twistModulus ϑ.toTameChar 2) (p.tamePart * ϑ.tamePart)‖ ^ 2 =
          Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
            (p.character * ϑ.toAutChar)⁻¹ 1 := by
  -- `exists_mul_stdClassSum_modKernelStdSpace_eq_one` gives `γ` with `γ * Λ = 1` and
  -- `‖γ‖ ^ 2 = C / lValueProd`.
  obtain ⟨C, exists_period_inv⟩ := exists_mul_stdClassSum_modKernelStdSpace_eq_one _ even_two
    (fun τ : D.Φ ↦ p.negWeight τ - 1)
  refine ⟨C, fun ϑ ↦ ?_⟩
  set Λ : ℂ := detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
    (fun τ : D.Φ ↦ p.negWeight τ - 1) (D.twistModulus ϑ.1 2) (p.tamePart * ϑ.tamePart)
  obtain ⟨γ, norm_γ, eq_γ⟩ :=
    exists_period_inv (isTameFor_of_hasWeight (c := 2) ϑ (hasWeight_mul_upsilonU1 p ϑ.1) h_ram)
  have h_norm : ‖γ‖ * ‖Λ‖ = 1 := by rw [← norm_mul, show γ * Λ = 1 from eq_γ 1, norm_one]
  have h_sq : ‖γ‖ ^ 2 =
      C / Exchange.lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ 1 := by
    simpa [places_twistModulus, inv_mul_cancel_comm] using norm_γ
  grind [norm_zero]

open scoped Classical in
/-- Let `p = (ν, z)` be a critical pair with `ν = p.character` of weight `-c`. Let `ϑ'` be the tame
character `ϑ` (same `toAutChar` and `tamePart`) with modulus `Q ∪ {v}` instead of `Q`, where
`v ∉ Q`. Let `υ = upsilonU1` be the restriction to the norm-one ideles of the fixed splitting Hecke
character. Replacing `ϑ` by `ϑ'` multiplies by `(1 - X) * (1 - q * X)` the period `detPeriod` of
`ν ϑ υ` on the rank-two unitary group, in weight `c - 1`, with the tame part of `ν` times that of
`ϑ`, at the modulus `D.twistModulus ϑ 2` (the chosen places to the exponent `2`, times `Q`). Here
`q` is the norm of `v`, and `X⁻¹` is `AutChar.frobValue` in rank two:
`q * (ν ϑ υ)(ϖ / ϖ̄) / υ(ϖ) ^ 2` for a uniformizer `ϖ` at `v`, where `υ(ϖ)` is the value of the
Hecke character itself. -/
lemma detPeriod_mul_upsilonU1_insert {p : D.CriticalPair} {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar)
    (hψ : ϑ'.tamePart = ϑ.tamePart) :
    detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1) (fun τ : D.Φ ↦ p.negWeight τ - 1)
        (D.twistModulus ϑ' 2) (p.tamePart * ϑ'.tamePart) =
      SiegelWeil.qPochhammer v.q 2
          ((p.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ *
        detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ 2) (p.tamePart * ϑ.tamePart) := by
  have h_off : ∀ w ∉ (D.twistModulus ϑ 2).places, (p.tamePart * ϑ'.tamePart) w = 1 := by
    simpa [hψ] using p.tamePart_mul_tamePart_apply_eq_one_of_notMem ϑ
  have h_notMem : v ∉ (D.twistModulus ϑ 2).places := by
    simp [places_twistModulus, IsChosen, hv, hQ, D.normQ_mem_and_notMem_of_mem_Q ϑ']
  have h_places : (D.twistModulus ϑ' 2).places = insert v (D.twistModulus ϑ 2).places := by
    simp [places_twistModulus, hQ]
  simpa [hχ, hψ] using
    detPeriod_insert (n := Fin 2) (h := hasWeight_mul_upsilonU1 p ϑ') h_off v h_notMem h_places

/-- For a critical pair `p = (ν, z)` with `ν = p.character` of weight `-c` and `υ = upsilonU1`,
there is `N ≠ 0` such that `F ϑ' = ‖D.chosenGroupOrder * N * Λ ϑ'‖ ^ 2` is an integral measure at
the modulus of every tame character `ϑ`: on the characters `ϑ'` with `ϑ'.Q = ϑ.Q` it is a sum
`∑ a, c_a * ϑ'(u_a)`, with fixed norm-one ideles `u_a` and coefficients `c_a` integral at every
prime not dividing the norm of `ϑ.Q`. Here `Λ ϑ'` is the period `detPeriod` of `ν ϑ' υ` on the
rank-two unitary group, a sum over classes at the standard level, in weight `c - 1`, with tame part
that of `ν ϑ'` and modulus `D.twistModulus ϑ' 2`, the chosen places to the exponent `2` times
`ϑ'.Q`. -/
lemma exists_isIntegralMeasure_norm_sq_detPeriod (p : D.CriticalPair) :
    ∃ N ≠ (0 : ℂ), ∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦
      ‖D.chosenGroupOrder * N *
        detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ' 2) (p.tamePart * ϑ'.tamePart)‖ ^ 2 := by
  classical
  -- The period is a weighted sum of kernel values at points `g x` that depend only on the modulus,
  -- and `N` times such a value is integral once `g x` is moved to an integral point.
  let c (τ : D.Φ) : ℕ := p.negWeight τ - 1
  have weight (ϑ : D.TameChar) :
      (p.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·) (p.tamePart * ϑ.tamePart) :=
    hasWeight_mul_upsilonU1 p ϑ
  -- The polynomial `∏ τ, det ^ c τ` of the kernel is homogeneous of degree `2 * ∑ c`.
  have h_homog : (∏ τ, (variableMinor τ id id : MvPolynomial (D.Φ × Fin 2 × Fin 2) ℂ) ^ c τ)
      |>.IsHomogeneous (univ.sum c * 2) := by
    rw [isHomogeneous_iff_aeval_smul_X]
    simp [variableMinor, det_apply', prod_pow_eq_pow_sum, prod_smul, ← smul_sum, smul_pow, pow_mul,
      sq, mul_smul]
  obtain ⟨N, hN, ker_int⟩ := exists_ne_zero_isModKernelScale (Fin 2) (Fin 2) D (univ.sum c * 2)
  refine ⟨N, hN, fun ϑ ↦ ?_⟩
  let g (x : StdClasses (stdLevel D.E (Fin 2)) × GL (Fin 2) (D.twistModulus ϑ 2).ResidueRing) :
    Gf D.E (Fin 2) :=
    x.1.out * (Rows.liftMod x.2).1
  let θ : Gf D.E (Fin 2) → ℂ :=
    detKernel (Fin 2) (p.character * TameChar.one.toAutChar * upsilonU1 ^ 1) c (D.twistModulus ϑ 2)
      (Pi.single 1 1)
  -- The point of the measure at `x` is `det (g x)`; its coefficient is `chosenGroupOrder` over
  -- the order of the automorphism group of the class, times `N * θ`.
  let coeff (x : StdClasses (stdLevel D.E (Fin 2)) × GL (Fin 2) (D.twistModulus ϑ 2).ResidueRing) :
    ℂ :=
    D.chosenGroupOrder / Nat.card (classAut stdRatPoints (stdLevel _ (Fin 2)) x.1.out) *
      (N * θ (g x))
  have h_coeff : ∀ x, coeff x ∈ Seesaw.integralAway ϑ.normQ := by
    refine fun x ↦ mul_mem ?_ fun l _ hl j ↦ ?_
    · -- Minkowski's lemma: `chosenGroupOrder` over the order of the group is an integer.
      exact Seesaw.div_mem_integralAway
        ((D.card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl
          x.1.out).mul_right (_ ^ 0))
    -- Move `g x` by a rational point until it is integral at `l`.
    obtain ⟨r, hr, -⟩ := exists_mul_mem_integralAbove l (g x) 1
    simp_rw [θ, ← detKernel_stdEmbFin_mul _ r (g x)]
    let _ : PadicPlace l := ⟨j⟩
    refine ker_int.norm_le_one (weight .one) (weight .one) D.normQ_mul_M_pow_mem_modulus
      (by simp [ite_mem, Pi.single_apply]) h_homog hl (by simp) hr
      ⟨∏ τ, det (of (.X ⟨τ, ·, ·⟩)) ^ c τ, ?_⟩
    simp [variableMinor, det_apply]
  have h_twist (μ : AutChar D.E) (x : Gf D.E (Fin 2)) :
      detKernel (Fin 2) (p.character * μ * upsilonU1 ^ 1) c (D.twistModulus ϑ 2) (Pi.single 1 1) x =
        μ.1 (detFin 1 x) * θ x := by
    simp [θ, detKernel, modKernel_twist]
    ac_rfl
  -- So the period at a character of modulus `ϑ.Q` is a sum of multiples of its values.
  have h_period (ϑ' : D.TameChar) (hQ : ϑ'.Q = ϑ.Q) :
      detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1) c (D.twistModulus ϑ' 2)
        (p.tamePart * ϑ'.tamePart) =
        stdClassSum (stdLevel D.E (Fin 2)) fun x ↦ ∑ y :
          GL (Fin 2) (D.twistModulus ϑ 2).ResidueRing,
          ϑ'.toAutChar.1 (detFin 1 (x * (liftMod y).1)) * θ (x * (liftMod y).1) := by
    have h_weight : (p.character * ϑ'.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·)
      (p.tamePart * ϑ'.tamePart) := weight ϑ'
    obtain ⟨μ, Q, ψ⟩ := ϑ'
    subst hQ
    simp_rw [← h_twist]
    exact detPeriod_eq_stdClassSum_sum (p.tamePart_mul_tamePart_apply_eq_one_of_notMem _)
  refine .norm_sq _ ⟨_, inferInstance, fun x ↦ detFin 1 (g x), coeff, h_coeff, fun ϑ' hQ ↦ ?_⟩
  simp [↓h_period ϑ' hQ, coeff, g, c, classSum, mul_sum, Fintype.sum_prod_type, Rat.smul_def,
    division_def, ↓finsum_eq_sum_of_fintype]
  ac_rfl

open scoped Classical in
/-- Let `p = (ν, 1)` be a critical pair, that is, a character `ν` of U(1) with the point `1`, whose
tame part is nontrivial exactly at the chosen places, those dividing `D.piM` (`IsRamified`). There
is a function `F` of tame characters with the properties of `IsTwistMeasure {0, 1} 1`: it is nonzero
at the trivial character; at each modulus it is evaluation on finitely many points with coefficients
integral away from that modulus (an integral measure); adding a place of norm `q` multiplies it by
the inverse Euler factors with denominators `q ^ 0` and `q ^ 1`; and at a twist `ϑ` it is
`F 1 * normQ ϑ * r ^ 2`, where `r = p.ratio ϑ` is the ratio of the absolute values of the twisted
and untwisted `L`-values at `1`. -/
theorem exists_isTwistMeasure_of_z_eq_one {p : D.CriticalPair} (h_ram : p.IsRamified)
    (hz : p.z = 1) :
    ∃ F : D.TameChar → ℂ, p.IsTwistMeasure {0, 1} 1 F := by
  -- Take the squared absolute value of a fixed multiple of the period `detPeriod` in rank two of
  -- `ν ϑ υ`.
  let Λ (ϑ : D.TameChar) : ℂ :=
    detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1) (fun τ : D.Φ ↦ p.negWeight τ - 1)
      (D.twistModulus ϑ 2) (p.tamePart * ϑ.tamePart)
  -- `D.chosenGroupOrder * N` clears the denominators of the period; `C` relates its size at a
  -- twist to `L`-values.
  obtain ⟨N, hN, h_measure⟩ := exists_isIntegralMeasure_norm_sq_detPeriod p
  obtain ⟨C, Λ_twist⟩ : ∃ C : ℝ, ∀ ϑ : D.Twist, Λ ϑ.1 ≠ 0 ∧ C ≠ 0 ∧
      C * ‖Λ ϑ.1‖ ^ 2 =
        Exchange.lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ 1 :=
    exists_mul_norm_sq_detPeriod_eq h_ram
  refine ⟨fun ϑ ↦ ‖D.chosenGroupOrder * N * Λ ϑ‖ ^ 2,
    ⟨?_, h_measure, fun ϑ ϑ' v hv hQ hχ hψ ↦ ?_,
      fun ϑ ↦ ?_⟩⟩
  · obtain ⟨h_ne_zero, -, -⟩ := Λ_twist 1
    simp [NeZero.ne, hN, h_ne_zero]
  · -- The squared norm of `(1 - X) * (1 - v.q * X)` is the stated product of inverse Euler factors.
    have h_period : Λ ϑ' = SiegelWeil.qPochhammer v.q 2
        ((p.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ * Λ ϑ :=
      detPeriod_mul_upsilonU1_insert hv hQ hχ hψ
    have hq : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v.q_ne_zero
    simp [h_period, ↓← mul_conj', AutChar.frobValue, AutChar.spaceChar, ← ofReal_pow,
      prod_range, inv_eq_conj, prod_mul_distrib, div_eq_mul_inv, mul_inv_cancel_left₀ hq]
    ring
  · -- Compare `Λ_twist` at `ϑ` and at `1`: the two values of `lValueProd` differ by the factor
    -- in `lValueProd_eq_mul_prod_ratio_sq`, and `C ≠ 0` cancels.
    have h_sq : (‖Λ ϑ.1‖ : ℂ) ^ 2 =
        ‖Λ TameChar.one‖ ^ 2 * (ϑ.normQ * p.ratio ϑ ^ 2) := by
      have h_ratio : Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
          (p.character * ϑ.toAutChar ^ (1 : ℤˣ).val)⁻¹ p.z = ϑ.normQ ^ p.z ^ 2 *
            (Exchange.lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
              ∏ k ∈ Icc 1 p.z, (p.lowerPoint k).ratio ϑ.1 1 ^ 2) :=
        p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ.1
      obtain ⟨-, hC, h_one⟩ := Λ_twist 1
      obtain ⟨-, -, h_ϑ⟩ := Λ_twist ϑ
      -- With `z = 1` the product has one factor, the square of the ratio; divide by `C` after
      -- casting the identities for `ϑ` and `1` to `ℝ`.
      simp [ratio, lowerPoint, hz,
        toAutChar_one_and_toTwist_one_and_Q_one] at h_ratio h_one h_ϑ ⊢
      norm_cast at *
      grind
    simp only [norm_mul, mul_pow, ofReal_mul, pow_one, h_sq]
    ring

/-- Let `p = (ν, z)` be a critical pair, that is, a character `ν` of U(1) with an integer
`1 ≤ z ≤ c`, `-c` its weight, whose tame part is nontrivial exactly at the chosen places, those
dividing `D.piM` (`IsRamified`). Some function `F` of tame characters has the properties of
`IsTwistMeasure I m`: it is nonzero at the trivial character; at each modulus it is evaluation on
finitely many points with coefficients integral away from that modulus (an integral measure); adding
a place of norm `q` multiplies it by the inverse Euler factors with denominators `q ^ l`, `l ∈ I`;
and at a twist `ϑ` it is `F 1 * normQ ϑ ^ m * r ^ (m + 1)`, where `r = p.ratio ϑ` is the ratio of
twisted and untwisted `L`-values at `z` in absolute value. For `z ≥ 2`, which is what
`HasLiftRank` asks besides `2 z` indices, `I = {z}`, `m = 0` and `F` is `integralAlgebraicPart`, an
integral multiple of the algebraic part of the `L`-value. For `z = 1`, `I = {0, 1}` and `m = 1`, so
that the square of the ratio occurs. -/
theorem exists_isTwistMeasure {p : D.CriticalPair} (h_ram : p.IsRamified) :
    ∃ F : D.TameChar → ℂ,
      (∀ H : p.HasLiftRank (Fin (2 * p.z)), F = integralAlgebraicPart H) ∧
      p.IsTwistMeasure (if p.z = 1 then {0, 1} else {p.z}) (if p.z = 1 then 1 else 0) F := by
  obtain ⟨hz_pos, -⟩ := p.z_mem
  obtain hz | hz := hz_pos.lt_or_eq'
  · have H : p.HasLiftRank (Fin (2 * p.z)) := ⟨card_fin _, hz⟩
    exact ⟨integralAlgebraicPart H, fun _ ↦ rfl, by
      simpa [hz.ne'] using isTwistMeasure_integralAlgebraicPart H⟩
  · obtain ⟨F, hF⟩ := exists_isTwistMeasure_of_z_eq_one h_ram hz
    exact ⟨F, fun H ↦ absurd H.2 (by omega), by simpa [hz] using hF⟩

end New.Data.CriticalPair

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]

/-- If `I` is an auxiliary set of places avoiding `badPlaces D ℓ`, the places dividing `ℓ M N` (with
`M = D.M` and `N = D.N` the level), then the product of the norms of the places of `I` is prime to
`ℓ` and to `M N`. -/
lemma coprime_prod_q_of_isAuxiliary {I : Finset (FinPlace D.E)}
    (hI : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.M * D.N).Coprime (∏ w ∈ I, w.q) := by
  -- If the prime `w.q` divided `ℓ * (D.M * D.N)`, then `w`, which contains `w.q`, would lie in
  -- `badPlaces D ℓ`.
  have h_coprime : ∀ w ∈ I, w.q.Coprime (ℓ * (D.M * D.N)) := by
    intro w hw
    obtain ⟨h_notMem, h_prime, -⟩ := hI w hw
    refine h_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ h_notMem ?_
    simpa [badPlaces] using w.asIdeal.mem_of_dvd h_dvd.natCast w.asIdeal.absNorm_mem
  exact Nat.coprime_mul_iff_left.1 (Nat.Coprime.prod_left h_coprime).symm

/-- The tame character of modulus `I` given by a member `χ = (μ, ψ)` of `tameChars I`, that is, a
character `μ` of U(1)(𝔸) of weight `0` whose tame part `ψ` is trivial outside `I`; here `I` is an
auxiliary set avoiding `badPlaces D ℓ`, the places dividing `ℓ`, `D.M` or `D.N`. -/
@[simp]
noncomputable def tameCharOfAuxiliary (I : Finset (FinPlace D.E))
    (hI : IsAuxiliary (badPlaces D ℓ) I) (χ : tameChars I) :
    D.TameChar where
  toAutChar := χ.1.1
  Q := I
  tamePart := χ.1.2
  hasWeight := χ.2.1
  tamePart_eq_one := χ.2.2
  star_notMem := by grind
  coprime := (coprime_prod_q_of_isAuxiliary hI).2

variable [PadicIso ℓ]

/-- If a finite idele `x` of `E` has the Artin symbol `g` in the absolute Galois group `AbsGal D`,
then `τ.invAvatar`, the `ℓ`-adic avatar of the inverse of a tame character `τ`, takes at `g` the
value `ιℓ (b⁻¹)`, with `b` the value at `x` of the base change of `τ` and `ιℓ` the fixed
isomorphism of `ℂ` with the algebraic closure of the `ℓ`-adic numbers. -/
lemma invAvatar_eq_of_artinMap_eq {τ : D.TameChar} {x : (𝔸f D.E)ˣ} {g : AbsGal D}
    (hx : artinMap (AbsGal D) x = g) :
    τ.invAvatar g = ιℓ (τ.toAutChar.baseChange.finPart x)⁻¹ := by
  -- The formula for the avatar; the type is `0`, so the product over the embeddings is `1`.
  refine (AlgHeckeChar.avatar_apply_of_artinMap_eq _ hx).trans ?_
  simp [toAlgebraic, IsHeckeOfType.toAlgebraic, AlgHeckeChar.character, AlgHeckeChar.infinityType]

/-- Let `ℓ` be the fixed prime, `E = D.E` the CM field of the data `D`, `Ω` the algebraic closure of
`ℚ`, and `I` a finite set of places of `E` that is auxiliary for `badPlaces D ℓ`, the places
dividing `ℓ * D.M * D.N`: the places of `I` have prime norm, their conjugates are outside `I`, and
neither they nor their conjugates are bad. Let `ψ : Gal(Ω/E) → ℚ̄_ℓ` be a locally constant character
with `ψ(Art x) = η(x / x̄)` for an idele class character `η` of modulus `I` that is trivial on the
local components at the places over `ℓ` (`IsFromU1`). Then `ψ = τ.invAvatar` for some `τ` with
modulus `I` in `D.TameChar`, the weight-zero tamely ramified characters of U(1)(𝔸) of `E`. -/
lemma exists_tameChar_invAvatar_eq {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (badPlaces D ℓ) I)
    {ψ : Gal(Ω/D.E) →* PadicAlgCl ℓ} (hψ : IsFromU1 (placesDividing D.E ℓ) I ψ) :
    ∃ τ : D.TameChar, τ.Q = I ∧ ψ = τ.invAvatar := by
  -- `ψ (Art x) = η (x / star x)` for a character `η` of the finite ideles that kills the
  -- principal ones. Restricted to U(1), `η` factors through the class group of tame level `I`, so
  -- it comes from a tame character `μ`; then `ψ` is `TameChar.invAvatar` of `μ⁻¹`.
  obtain ⟨η, η_rat, η_int, η_art⟩ : ∃ η : (𝔸f D.E)ˣ →* PadicAlgCl ℓ,
      (∀ y : D.Eˣ, η (principalIdele y) = 1) ∧
      (∀ a ∈ idelesUnitOff (placesDividing D.E ℓ).conjClosure,
        (∀ w ∈ ↑I \ (placesDividing D.E ℓ).conjClosure,
          Valued.v ((ideleAt w a : LocField w) - 1) < 1) → η a = 1) ∧
      ∀ (x : (𝔸f D.E)ˣ) (g : Gal(Ω/D.E)), artinMap Gal(Ω/D.E) x = g → ψ g = η (x / star x) :=
    hψ.exists_ideleChar
  let toFinIdele : unitary (𝔸 D.E) →* (𝔸f D.E)ˣ :=
    (Units.map (MonoidHom.snd (NumberField.InfinitePlace D.E → ℂ) (𝔸f D.E))).comp Unitary.toUnits
  let η' : unitary (𝔸 D.E) →* PadicAlgCl ℓ := η.comp toFinIdele
  -- `η'` is trivial on rational points and on integral points that are `1` modulo `I`.
  have rat_le : rationalU1 ≤ η'.ker := by
    intro u hu
    obtain ⟨y, hy⟩ := exists_unitary_of_mem_rationalU1 hu
    have h_principal : toFinIdele u = principalIdele (Unitary.toUnits y) :=
      Units.ext (by simp [toFinIdele, ← hy])
    simp [η', h_principal, η_rat]
  have int_le : integralU1 I ≤ η'.ker := fun u ⟨hu, hu_red⟩ ↦
    η_int _ (idelesUnitOff_mono bot_le (idelesUnitOff_empty.ge ⟨hu, star_mem_Ô hu⟩))
      fun w hw ↦ residue_eq_iff_valuation_sub_lt_one.1 (hu_red w hw.1)
  let χ : unitary (𝔸 D.E) ⧸ (rationalU1 ⊔ integralU1 I) →* ℂ :=
    MonoidHom.comp ιℓ.symm (QuotientGroup.lift _ η' (sup_le rat_le int_le))
  -- The character `χ` is that of a member `μ` of `tameChars I`.
  obtain ⟨μ, hμ⟩ := AutChar.exists_mem_tameChars χ
  refine ⟨tameCharOfAuxiliary I hI μ⁻¹, rfl, MonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨x, hx⟩ := artinMap_surjective (AbsGal D) g
  let u : unitary (𝔸 D.E) := divStar (finIdeleIncl x)
  have h_baseChange : (μ.val.1.baseChange.finPart x : ℂ) = μ.val.1.val u := rfl
  calc ψ g = η (x / star x) := η_art x g hx
    _ = η' u := congrArg η (Units.ext rfl)
    _ = ιℓ (μ.val.1.val u) := ιℓ.symm_apply_eq.1 (hμ u).symm
    _ = (tameCharOfAuxiliary I hI μ⁻¹).invAvatar g := by
      simp [invAvatar_eq_of_artinMap_eq hx, h_baseChange, -map_inv₀]

end New.Selmer

end GrhPort4

-- New.Congruences.Selmer.LValueSystems
section GrhPort5

/-!
# The Stickelberger systems of the L-values

The integral measure of a ramified pair is mapped to the group rings of the class groups `Cl_Q`. Its
Euler factors give the norm relation, and its values at twists give the ratios of `L`-values. In
this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist.

* `New.Data.CriticalPair.stickelbergerChar`: the character `ϑ` of the system.
* `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq`: the system of a ramified pair and a
  sign.

Notions from other files:
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of the class groups `Cl_Q`
  with a norm relation. Its number `β` is `v(1(Θ_∅)) + ∑_e 2 v(ϑ(g) - 1)`, over the exponents `e`,
  where `g` is the Galois element of the system and `v` is `ellVal`, the `ℓ`-adic valuation
  truncated below at `0`.
* `badPlaces D ℓ`: for the data `D` (a number field `E` and primes `p₀`, `p₁`, `N`), the finite
  set of places of `E` dividing `ℓ p₀ p₁ N`. A modulus is auxiliary if its places have prime norm
  and it is disjoint from this set, from the conjugate of this set and from its own conjugate.
* `New.Data.CriticalPair.ratio`: the ratio |L(z, (ντ^δ)⁻¹)| / |L(z, ν⁻¹)| for a tame character τ and
  a sign δ. Both L-functions omit the Euler factors at the chosen places and their conjugates; the
  numerator also omits those at the places of the modulus of τ and their conjugates.
* `New.IsFromU1`: a Galois character `ψ` is a character for `Q` if `ψ(Art x) = η(x / x̄)` for an
  idele class character `η` of modulus `Q` that is trivial at the places over `ℓ`.
* `New.Data.CriticalPair.IsTwistMeasure`: values, one for each tame character, that are an integral
  measure, take Euler factors when a place is added and give powers of the ratio at twists.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

open New Finset WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary
open scoped NumberField

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

omit [PadicIso ℓ] in
/-- Let `p₀`, `p₁` and `N` be the three primes of the data `D` and `E` its number field. A place `v`
of `E` outside `badPlaces D ℓ`, the finite set of places dividing `ℓ p₀ p₁ N`, does not lie over
`ℓ`, and neither `v` nor its conjugate is chosen (the chosen places divide a fixed integer of norm
`p₀ p₁`). -/
lemma not_isChosen_of_notMem_badPlaces {v : FinPlace D.E} (hv : v ∉ badPlaces D ℓ) :
    (ℓ : 𝓞 D.E) ∉ v.asIdeal ∧ ¬D.IsChosen v ∧ ¬D.IsChosen (star v) := by
  have h_bad : v ∉ placesDividing D.E ℓ ∪ placesAboveM D :=
    fun h ↦ hv (placesDividing_union_subset_badPlaces D ℓ h)
  exact ⟨fun h ↦ h_bad (.inl h), fun h ↦ h_bad (.inr h.mem_placesAboveM),
    fun h ↦ h_bad (.inr (star_mem_placesAboveM.1 h.mem_placesAboveM))⟩

/-- A pair `p = (ν, z)` consists of a character `ν` of `U(1)(𝔸)` and an integer `z`. For such a pair
and a sign `δ` this is `ϑ`: the `ℓ`-adic Galois character (avatar) that class field theory attaches
to the algebraic Hecke character of `E` given by the base change of `ν ^ (-δ)`. -/
noncomputable def _root_.New.Data.CriticalPair.stickelbergerChar (p : D.CriticalPair) (δ : ℤˣ) :
    AbsGal D →* (PadicAlgCl ℓ)ˣ :=
  ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).avatar

omit [PadicIso ℓ] in
/-- Let `p = (ν, z)` be a pair, so that the residue characters of `ν` are trivial outside the chosen
places, and `δ` a sign. The algebraic Hecke character of the base change of `ν ^ (-δ)` to the field
`E` of the data `D` is unramified at every place outside `badPlaces D ℓ`, the places dividing
`ℓ p₀ p₁ N`, where `p₀`, `p₁` and `N` are the three primes of `D`. -/
lemma charUnramifiedAt_zpow_neg_of_notMem_badPlaces (p : D.CriticalPair) (δ : ℤˣ) {v : FinPlace D.E}
    (hv : v ∉ badPlaces D ℓ) :
    CharUnramifiedAt ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character v := by
  obtain ⟨-, hv_not_chosen, hv_star_not_chosen⟩ := not_isChosen_of_notMem_badPlaces hv
  exact (p.hasWeight.zpow _).charUnramifiedAt_toAlgebraic
    (by simp [p.tamePart_eq_one, hv_not_chosen])
    (by simp [p.tamePart_eq_one, hv_star_not_chosen]) 0 0

/-- Let `ℓ` be a prime, `p = (ν, z)` a pair and `δ` a sign, and let `ϑ = p.stickelbergerChar δ` be
the `ℓ`-adic Galois character attached to the base change of `ν ^ (-δ)` to the field `E` of the data
`D`. Then `ϑ` is trivial on the inertia groups at all places outside `badPlaces D ℓ`, the places
dividing `ℓ p₀ p₁ N`, where `p₀`, `p₁` and `N` are the three primes of `D`. -/
lemma stickelbergerChar_eq_one_of_mem_inertiaAbove (p : D.CriticalPair) (δ : ℤˣ) {g : AbsGal D}
    (hg : g ∈ inertiaAbove (badPlaces D ℓ : Set (FinPlace D.E))ᶜ) :
    p.stickelbergerChar (ℓ := ℓ) δ g = 1 := by
  obtain ⟨v, hv, A, hA, hg⟩ := hg
  -- The class of `g` is the local Artin symbol of a unit `x` at `v`.
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq (inv_mem hg) 0
  have hx_one : ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character (locIdele v x) = 1 :=
    charUnramifiedAt_zpow_neg_of_notMem_badPlaces p δ hv x (by simpa using hx_unit)
  ext
  rw [CriticalPair.stickelbergerChar, avatar_localArtin _ hA
    (.inl (not_isChosen_of_notMem_badPlaces hv).1) hx,
    hx_one]
  simp

/-- Let `p = (ν, z)` be a ramified pair: the residue characters of `ν` are nontrivial exactly at the
chosen places, which divide a fixed integer of norm `p₀ p₁`. Let `w` be a chosen place not above
`ℓ`, let `δ` be a sign and let `ϑ = p.stickelbergerChar δ` be the `ℓ`-adic Galois character attached
to the base change of `ν ^ (-δ)`. At the tame generator of `w` (an inertia element) the value of
`ϑ` is not `1` and is a root of unity of order dividing `N w - 1`, with `N w` the norm of `w`. -/
lemma stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator ≠ 1 ∧
      p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator ^ (w.q - 1) = 1 := by
  -- `x` is a local unit with Artin symbol the tame generator; its residue `γ` generates the units
  -- of the residue field.
  obtain ⟨x, hx_mem, hx_art, hx_gen, hx_unit⟩ :=
    w.isPlaceOver_placeOver.exists_isTameUnit
  set γ : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨x, hx_mem⟩
  have h_base : p.character.baseChange.finPart (locIdele w x) = p.tamePart w γ :=
    p.hasWeight.baseChange_finPart_locIdele (fun h ↦ hw.not_star (h.substr hw))
      (p.tamePart_eq_one _ hw.not_star) hx_unit
  have h_value : (p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator).1 =
      ιℓ (p.tamePart w γ) ^ (-δ).1 := by
    simp [CriticalPair.stickelbergerChar,
      avatar_localArtin _ w.isPlaceOver_placeOver (.inl hℓ) hx_art,
      toAlgebraic, h_base]
  have hγ_ne : p.tamePart w γ ≠ 1 := by simpa [MulChar.eq_iff hx_gen] using (hp w).2 hw
  have hγ_pow : p.tamePart w γ ^ (w.q - 1) = 1 := by
    simp [← map_pow, ← Units.val_pow_eq_pow_val, ← card_ResField, ← Nat.card_units]
  simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, h_value, Units.val_one]
  -- As `δ` is a sign, both claims follow from those for `p.tamePart w γ`.
  fin_cases δ <;> simp [← map_pow, ιℓ.map_eq_one_iff, hγ_ne, hγ_pow]

/-- Let `p = (ν, z)` be a pair, `δ` a sign and `τ` a tame character: a character of `U(1)(𝔸)` of
weight `0` with residue characters trivial outside a finite set `τ.Q` of places, its modulus. Let
`ϑ = p.stickelbergerChar δ` and `ψ = τ.invAvatar` be the `ℓ`-adic Galois characters (avatars)
attached to the base changes of `ν ^ (-δ)` and `τ⁻¹` to `E`. Let `v` be a place not dividing
`ℓ p₀ p₁ N`, with `v` and its conjugate outside `τ.Q`, and let `φ` be an arithmetic Frobenius
element at a place `A` over `v`. Then `ϑ(φ) ψ(φ) = ι(y) ^ δ`, where `ι` is the fixed isomorphism of
`ℂ` with `ℚ̄_ℓ` and `y` is the value of the base change to `E` of `ν τ ^ δ` at the chosen
uniformiser at `v`. -/
lemma stickelbergerChar_mul_invAvatar_frob (p : D.CriticalPair) (δ : ℤˣ) (τ : D.TameChar)
    {v : FinPlace D.E}
    (hv : v ∉ badPlaces D ℓ) (hvQ : v ∉ τ.Q) (hv'Q : star v ∉ τ.Q) {A : ClosurePlace}
    (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    (p.stickelbergerChar δ φ : PadicAlgCl ℓ) * τ.invAvatar φ =
      ιℓ ((p.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v) ^ δ.1 := by
  have hvℓ : (ℓ : 𝓞 D.E) ∉ v.asIdeal := (not_isChosen_of_notMem_badPlaces hv).1
  -- After this substitution `φ` is a geometric Frobenius element, where the avatar is known.
  obtain ⟨φ, rfl⟩ := inv_surjective φ
  have h_unr_τ : CharUnramifiedAt (τ.hasWeight.inv.toAlgebraic 0 0).character v :=
    τ.hasWeight.inv.charUnramifiedAt_toAlgebraic
      (by simp [τ.tamePart_eq_one, hvQ]) (by simp [τ.tamePart_eq_one, hv'Q]) 0 0
  have h_ν : (p.stickelbergerChar (ℓ := ℓ) δ φ⁻¹ : PadicAlgCl ℓ) =
      (ιℓ (heckeCoeff ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character ∅ v))⁻¹ := by
    rw [CriticalPair.stickelbergerChar,
      ← avatar_frob _ hA hvℓ (charUnramifiedAt_zpow_neg_of_notMem_badPlaces p δ hv) hφ]
    simp
  have h_τ : τ.invAvatar (ℓ := ℓ) φ⁻¹ =
      (ιℓ (heckeCoeff (τ.hasWeight.inv.toAlgebraic 0 0).character ∅ v))⁻¹ := by
    simp [TameChar.invAvatar, avatar_frob _ hA hvℓ h_unr_τ hφ]
  rw [h_ν, h_τ]
  simp [HeckeChar.atUniformizer, heckeCoeff, toAlgebraic, mul_zpow, ← _root_.zpow_mul]

/-- For every point `x` of `U(1)(𝔸)` there is a finite idele `y` such that every tame character
takes at `x` the value of its base change at `y`. -/
lemma exists_finPart_baseChange_eq (x : unitary (𝔸 D.E)) :
    ∃ y : (𝔸f D.E)ˣ,
      ∀ τ : D.TameChar, τ.toAutChar.1 x = (τ.toAutChar.baseChange.finPart y).1 := by
  refine (exists_snd_div_divStar_finIdeleIncl_eq_one x).imp fun y hy τ ↦ ?_
  -- `τ` is trivial on `x / divStar y`, whose finite part is `1`, as its weight is `0`.
  have h_one : (τ.toAutChar.1 (x / divStar (finIdeleIncl y))).1 = 1 := by
    simpa using
      eq_of_mem_integralU1 τ.tamePart_eq_one τ.hasWeight.2 _ (mem_integralU1_of_snd_eq_one _ hy)
  change (τ.toAutChar.1 x).1 = (τ.toAutChar.1 (divStar (finIdeleIncl y))).1
  simpa [field] using h_one

omit [PadicIso ℓ] in
/-- The power `τ ^ δ` of a tame character `τ`, as a tame character of modulus `I`, where `I` is an
auxiliary set outside which the residue characters of `τ` are trivial. -/
noncomputable abbrev _root_.New.Data.TameChar.zpowOfAuxiliary (τ : D.TameChar) (δ : ℤˣ)
    {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (badPlaces D ℓ) I)
    (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1) : D.TameChar :=
  tameCharOfAuxiliary I hI (⟨(τ.toAutChar, τ.tamePart), τ.hasWeight, hτ⟩ ^ δ.1)

/-- Let `F` be a function on tame characters `τ` that is an integral measure: on each modulus `I` it
is `τ ↦ ∑ j, α j τ(u j)` for finitely many points `u j` and coefficients `α j` that are integral
away from the norm of `I`. Write `Cl_I` for `U1ClassGroup I`, the finite ideles `x` of `E` with
`x x̄ = 1` modulo those in `Eˣ` and the units `≡ 1` at `I`, and `ι` for the isomorphism of `ℂ` with
`ℚ̄_ℓ`. There are elements `Θ_I` of the group rings of the `Cl_I` such that `Θ_∅` has the value
`ι F(1)` at the trivial character and the following holds. Let `I` be auxiliary: its places have
prime norm, and it is disjoint from the places dividing `ℓ p₀ p₁ N`, their conjugates and its own
conjugate. Let the residue characters of `τ` be trivial outside `I`, and let `ψ`, the `ℓ`-adic
Galois character of `τ⁻¹`, be a character for `I` (`IsFromU1`): `ψ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` trivial at the places over `ℓ`. Then `ψ(Θ_I) = ι F(τ ^ δ)`, where
`τ ^ δ` is regarded as a tame character of modulus `I` (`zpowOfAuxiliary`). -/
lemma exists_groupRingEval_eq_of_isIntegralMeasure {F : D.TameChar → ℂ}
    (hF : ∀ τ : D.TameChar, τ.IsIntegralMeasure F) (δ : ℤˣ) :
    ∃ Θ : ∀ I : Finset (FinPlace D.E), MonoidAlgebra (intQpBar ℓ) (U1ClassGroup I),
      groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Θ ∅) = ιℓ (F .one) ∧
      ∀ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) (τ : D.TameChar)
        (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1),
        IsFromU1 (placesDividing D.E ℓ) I τ.invAvatar →
          groupRingEval τ.invAvatar (Θ I) = ιℓ (F (τ.zpowOfAuxiliary δ hI hτ)) := by
  classical
  -- At an auxiliary modulus `I`, the measure is given by points `u j` and coefficients `α j`.
  have h_meas (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) :
      ∃ (J : Type) (_ : Fintype J) (u : J → unitary (𝔸 D.E)) (α : J → ℂ),
        (∀ j, α j ∈ Seesaw.integralAway (∏ v ∈ I, v.q)) ∧
        ∀ τ : D.TameChar, τ.Q = I → F τ = ∑ j, α j * τ.toAutChar.1 (u j) :=
    hF (tameCharOfAuxiliary I hI 1)
  choose J _ u α hα h_sum using h_meas
  -- The coefficients are integral at `ιℓ`, since the places of `I` have norm prime to `ℓ`.
  have hα_int (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) (j : J I hI) :
      ‖ιℓ (α I hI j)‖ ≤ 1 := by
    simpa using hα I hI j ℓ (coprime_prod_q_of_isAuxiliary hI).1 (complexToCp ιℓ)
  choose y hy using exists_finPart_baseChange_eq (D := D)
  -- `Θ I` is the image of the combination of points under `u ↦ u ^ (-δ)`.
  let Θ (I : Finset (FinPlace D.E)) : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup I) :=
    if hI : IsAuxiliary (badPlaces D ℓ) I then
      ∑ j, .single (divStarClass I (y (u I hI j) ^ (-δ.1))) ⟨ιℓ (α I hI j), hα_int I hI j⟩
    else 0
  have hΘ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I)
      (ψ : AbsGal D →* PadicAlgCl ℓ) : groupRingEval ψ (Θ I) =
        ∑ j, ιℓ (α I hI j) * ψ (galoisLift (divStarClass I (y (u I hI j) ^ (-δ.1)))) := by
    simp only [Θ, dite_eq_left hI, groupRingEval_sum_single]
    rfl
  refine ⟨Θ, ?_, fun I hI τ hτ hψ ↦ ?_⟩
  · simp [hΘ ∅ (nofun : IsAuxiliary (badPlaces D ℓ) ∅), h_sum ∅ nofun,
      toAutChar_one_and_toTwist_one_and_Q_one]
  · have h_lift (z : (𝔸f D.E)ˣ) : τ.invAvatar (galoisLift (divStarClass I z)) =
        ιℓ (τ.toAutChar.baseChange.finPart z)⁻¹ :=
      (hψ.apply_galoisLift (Quotient.out_eq _).symm).trans
        (invAvatar_eq_of_artinMap_eq (Quotient.out_eq _).symm)
    have h_char (j : J I hI) :
        τ.invAvatar (galoisLift (divStarClass I (y (u I hI j) ^ (-δ.1)))) =
          ιℓ ((τ.zpowOfAuxiliary δ hI hτ).toAutChar.1 (u I hI j)).1 := by
      rw [h_lift, hy]
      simp
    rw [hΘ I hI, h_sum I hI _ rfl]
    simp only [map_sum, map_mul, h_char]

/-- Let `p = (ν, z)` be a ramified pair (the residue characters of `ν` are nontrivial exactly at the
chosen places), `δ` a sign, `w` a chosen place not above `ℓ` and `ϑ = p.stickelbergerChar δ`, the
`ℓ`-adic Galois character attached to the base change of `ν ^ (-δ)`. At the tame generator `g₀` of
`w` the valuation `ellVal` of `ϑ(g₀) - 1` is at most that of `N w - 1`, with `N w` the norm of
`w`. -/
lemma ellVal_stickelbergerChar_tameGenerator_sub_one_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ellVal (p.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 : PadicAlgCl ℓ) ≤
      ellVal (w.q - 1 : PadicAlgCl ℓ) := by
  obtain ⟨hϑ_ne, hϑ_pow⟩ := stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hℓ hp δ
  -- Distinct roots of unity of order dividing `n` are at distance at least `‖n‖`.
  rw [← Nat.cast_pred w.one_lt_q.pos]
  exact ellVal_le_ellVal (norm_natCast_le_norm_sub_of_pow_eq_one (congrArg Units.val hϑ_pow)
    (one_pow _) (Units.val_eq_one.not.2 hϑ_ne))

open scoped Classical in
/-- Let `p = (ν, z)` be a pair, and let `F` be a twist measure of `p` with Euler exponents `K`: a
function on tame characters which, when a place `v` is added to the modulus of `τ`, is multiplied by
the factors `1 - y ^ (±1) (N v) ^ (-e)`, `e ∈ K`, with `y` the value of `ν τ` at `v`. Let `δ` be a
sign, `v` a place outside the modulus `Q` of `τ` such that `Q` and `insert v Q` are auxiliary, and
`φ` an arithmetic Frobenius element at a place over `v`. Then, in passing from modulus `Q` to
`insert v Q`, the value `ι F(τ ^ δ)` is multiplied by the product of `1 - a ^ (±1) (N v) ^ (-e)`
over `e ∈ K` and both signs. Here `a = ϑ(φ) ψ(φ)`, where `ϑ = p.stickelbergerChar δ` and
`ψ = τ.invAvatar` are the `ℓ`-adic Galois characters attached to `ν ^ (-δ)` and `τ⁻¹`. -/
lemma apply_insert_eq_mul_eulerFactor {p : D.CriticalPair} {K : Finset ℕ} {m : ℕ}
    {F : D.TameChar → ℂ} (hF : p.IsTwistMeasure K m F) (δ : ℤˣ) (τ : D.TameChar) {v : FinPlace D.E}
    (hv : v ∉ τ.Q) (hQ : IsAuxiliary (badPlaces D ℓ) τ.Q)
    (hQ_insert : IsAuxiliary (badPlaces D ℓ) (insert v τ.Q))
    (hτ : ∀ u : FinPlace D.E, u ∉ insert v τ.Q → τ.tamePart u = 1)
    {A : ClosurePlace} (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    ιℓ (F (τ.zpowOfAuxiliary δ hQ_insert hτ)) =
      ιℓ (F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one)) *
        eulerFactor (K.toList.map Nat.cast)
          ((p.stickelbergerChar δ φ : PadicAlgCl ℓ) * τ.invAvatar φ) v.q := by
  obtain ⟨hv_bad, -, hv_star, -⟩ := hQ_insert v (mem_insert_self v τ.Q)
  have h_insert : F (τ.zpowOfAuxiliary δ hQ_insert hτ) =
      F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one) * ∏ l ∈ K, ∏ ε : ℤˣ,
        (1 - (p.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v ^ ε.val / v.q ^ l) :=
    hF.apply_insert _ _ v hv rfl rfl rfl
  rw [h_insert, map_mul, stickelbergerChar_mul_invAvatar_frob p δ τ hv_bad hv
    (notMem_mono (subset_insert v τ.Q) hv_star) hA hφ, eulerFactor_zpow_units]
  simp [eulerFactor, div_eq_mul_inv]

/-- Let `p = (ν, z)` be a pair and `F` a twist measure of `p` with parameter `m`: at a twist `ξ` of
modulus `Q` it has the value `F(1) (N Q) ^ m r(ξ) ^ (m + 1)`, where
`r(ξ) = |L(z, (ν ξ)⁻¹)| / |L(z, ν⁻¹)|` is the ratio of `L`-values without Euler factors at the
chosen places and, above, at `Q`. A twist is a tame character whose residue characters are
nontrivial at every place of the modulus. If `Q` is auxiliary, then `N Q` is an `ℓ`-adic unit, and
the norm of `ι F(ξ ^ δ)` is that of `ι F(1)` times the `(m + 1)`-th power of that of `p.ratio ξ δ`,
the ratio `r(ξ ^ δ)`. -/
lemma norm_apply_twist {p : D.CriticalPair} {K : Finset ℕ} {m : ℕ} {F : D.TameChar → ℂ}
    (hF : p.IsTwistMeasure K m F) (δ : ℤˣ) (ξ : D.Twist)
    (hξ : IsAuxiliary (badPlaces D ℓ) ξ.Q) :
    ‖ιℓ (F (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one))‖ =
      ‖ιℓ (F .one)‖ * ‖ιℓ (p.ratio ξ δ)‖ ^ (m + 1) := by
  -- `ξ ^ δ` is again a twist.
  have h_ne : ∀ u ∈ ξ.Q, (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one).tamePart u ≠ 1 := by
    fin_cases δ <;> simpa using ξ.tamePart_ne_one
  rw [hF.apply_twist ⟨_, h_ne⟩]
  -- The norm of the modulus is an `ℓ`-adic unit. `-Nat.cast_prod` and `-map_div₀` keep it and the
  -- ratio in one piece.
  simp [(coprime_prod_q_of_isAuxiliary hξ).1.norm_natCast_eq_one, CriticalPair.ratio,
    -Nat.cast_prod,
    -map_div₀]

/-- Let `D` be the data, `ℓ` a prime with an isomorphism `ιℓ` of `ℂ` with `ℚ̄_ℓ` (`PadicIso ℓ`), `δ`
a sign, and `p = (ν, z)` a ramified pair: the residue characters of the character `ν` of `U(1)(𝔸)`
are nontrivial exactly at the chosen places, which divide a fixed integer of norm `p₀ p₁`. Let `w`
be a chosen place not above `ℓ` and `g₀` its tame generator, an inertia element.

Then there is a Stickelberger system for `badPlaces D ℓ` and `g₀`: a Galois character `ϑ`, exponents
`e`, and for every finite set `Q` of places an element `Θ_Q` of the group ring of the class group
`Cl_Q` of `U(1)` of modulus `Q`, such that adding a place to `Q` multiplies the values by Euler
factors in `ϑ` and the `e`. Its number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)`, with `v = ellVal` the
`ℓ`-adic valuation truncated below at `0`, is at most `v(1(Θ_∅)) + 4 v(N w - 1)`.

Let `ξ` be a twist (a weight `0` character of `U(1)(𝔸)` with residue characters nontrivial exactly
at a finite set `Q`, its modulus). Suppose that `Q` is auxiliary and that `ψ`, the `ℓ`-adic Galois
character of `ξ⁻¹`, is a character for `Q`. Let `r = p.ratio ξ δ`, the ratio
`|L(z, (ν ξ^δ)⁻¹)| / |L(z, ν⁻¹)|` without Euler factors at chosen places and, above, at `Q`. Then
`‖ψ(Θ_Q)‖ = ‖1(Θ_∅)‖ ‖ιℓ(r)‖ ^ i`, where `i = 2` if `z = 1` and `i = 1` otherwise. -/
theorem exists_stickelbergerSystem_β_le_and_norm_eq {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      Y.β ≤ ellVal (groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Y.element ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl ℓ) ∧
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Y.element ∅)‖ *
            ‖ιℓ (p.ratio ξ δ)‖ ^ (if p.z = 1 then 2 else 1) := by
  classical
  -- The elements come from an integral measure `F`, the norm relation from its Euler factors and
  -- the norms at twists from its values there.
  set K : Finset ℕ := if p.z = 1 then {0, 1} else {p.z} with hK
  obtain ⟨F, -, hF : p.IsTwistMeasure K (if p.z = 1 then 1 else 0) F⟩ :=
    CriticalPair.exists_isTwistMeasure hp
  obtain ⟨Θ, hΘ_one, hΘ⟩ := exists_groupRingEval_eq_of_isIntegralMeasure (ℓ := ℓ)
    hF.isIntegralMeasure δ
  refine ⟨{
    twistChar := p.stickelbergerChar δ
    continuous_twistChar := continuous_avatar _
    unramified := fun _ ↦ stickelbergerChar_eq_one_of_mem_inertiaAbove p δ
    twistChar_apply_ne_one := (stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hℓ hp δ).1
    exponents := K.toList.map Nat.cast
    element := Θ
    one_element_empty_ne_zero := by simpa [hΘ_one] using hF.apply_one_ne_zero
    element_insert := fun Q v hv hQ_insert ψ hψ A hA φ hφ ↦ ?_ }, ?_, fun ξ hξ hψ ↦ ?_⟩
  · -- The norm relation.
    have hQ : IsAuxiliary (badPlaces D ℓ) Q := hQ_insert.mono (subset_insert v Q)
    obtain ⟨τ, rfl, rfl⟩ := exists_tameChar_invAvatar_eq hQ hψ
    have hτ : ∀ u ∉ insert v τ.Q, τ.tamePart u = 1 := by simp +contextual [τ.tamePart_eq_one]
    rw [hΘ _ hQ_insert τ hτ (hψ.mono (coe_subset.2 (subset_insert v τ.Q))),
      hΘ _ hQ τ τ.tamePart_eq_one hψ]
    exact apply_insert_eq_mul_eulerFactor hF δ τ hv hQ hQ_insert hτ hA hφ
  · -- The bound for `β`: there are at most two exponents.
    have h_card : #K ≤ 2 := by
      rw [hK]
      split_ifs
      · exact card_le_two
      · simp
    refine add_le_add le_rfl ?_
    calc ((K.toList.map (Nat.cast : ℕ → ℤ)).length : ENNReal) *
          (2 * ellVal (p.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 :
            PadicAlgCl ℓ))
        ≤ 2 * (2 * ellVal (w.q - 1 : PadicAlgCl ℓ)) := by
          gcongr
          · simpa using h_card
          · exact ellVal_stickelbergerChar_tameGenerator_sub_one_le hw hℓ hp δ
      _ = 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) := by ring
  · -- The norms at twists.
    have h_exp : (if p.z = 1 then 1 else 0) + 1 = if p.z = 1 then 2 else 1 := by
      split_ifs <;> rfl
    simp only [hΘ_one, hΘ ξ.Q hξ ξ ξ.tamePart_eq_one hψ, norm_apply_twist hF δ ξ hξ, h_exp]

omit [PadicIso ℓ] in
/-- Let `‖x‖ = ‖x₀‖ ‖r‖ ^ i` with `x₀ ≠ 0` integral and `i ≥ 1`. If `v(x) ≤ v(x₀) + c`, then
`v(r) ≤ c`, where `v` is the valuation `ellVal`. -/
lemma ellVal_le_of_norm_eq_mul_pow {x x₀ r : PadicAlgCl ℓ} {i : ℕ} {c : ENNReal} (hi : i ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₀_int : ‖x₀‖ ≤ 1) (hx : ‖x‖ = ‖x₀‖ * ‖r‖ ^ i)
    (h_le : ellVal x ≤ ellVal x₀ + c) : ellVal r ≤ c := by
  obtain hr | hr := le_total ‖r‖ 1
  · have h_eq : ellVal x = ellVal x₀ + i * ellVal r := by
      rw [ellVal_congr_norm (y := x₀ * r ^ i) (by simp [hx]), ← ellVal_pow]
      simpa using ellVal_val_mul (⟨x₀, hx₀_int⟩ : intQpBar ℓ) ((⟨r, hr⟩ : intQpBar ℓ) ^ i)
    rw [h_eq, ENNReal.add_le_add_iff_left (ellVal_eq_top_iff.not.2 hx₀)] at h_le
    calc ellVal r ≤ i * ellVal r :=
          le_mul_of_one_le_left zero_le (mod_cast Nat.one_le_iff_ne_zero.2 hi)
      _ ≤ c := h_le
  · -- `ellVal` is truncated at `0`, so it vanishes on elements of norm at least `1`.
    calc ellVal r ≤ ellVal (1 : PadicAlgCl ℓ) := ellVal_le_ellVal (norm_one.trans_le hr)
      _ ≤ c := by simp [ellVal]

/-- Let `D` be the data, `ℓ` a prime with an isomorphism `ιℓ` of `ℂ` with `ℚ̄_ℓ` (`PadicIso ℓ`), and
`v = ellVal` the `ℓ`-adic valuation truncated below at `0`. Let `δ` be a sign, `p = (ν, z)` a
ramified pair (residue characters of `ν` nontrivial exactly at the chosen places) and `w` a chosen
place not above `ℓ`.

There is a Stickelberger system, with number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)` (`e` over the
Euler exponents, `g₀` the tame generator of `w`), with the following property. Let `ξ` be a twist
(residue characters nontrivial exactly at its modulus `Q`) such that `Q` is auxiliary and the Galois
character `ψ` of `ξ⁻¹` is a character for `Q`. If `v(ψ(Θ_Q)) ≤ β + c`, then
`v(ιℓ(r)) ≤ 4 v(w.q - 1) + c`, where `w.q` is the norm of `w`, for the ratio
`r = |L(z, (ν ξ^δ)⁻¹)| / |L(z, ν⁻¹)|` of `L`-values without Euler factors at chosen places and,
above, at `Q` (`p.ratio ξ δ`). -/
lemma exists_stickelbergerSystem_ellVal_ratio_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (ιℓ (p.ratio ξ δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) + c := by
  obtain ⟨Y, hβ, hY⟩ := exists_stickelbergerSystem_β_le_and_norm_eq hw hℓ hp δ
  refine ⟨Y, fun ξ hξ hψ c h_le ↦ ellVal_le_of_norm_eq_mul_pow (by split_ifs <;> simp)
    Y.one_element_empty_ne_zero (Y.norm_groupRingEval_one_element_le_one ∅) (hY ξ hξ hψ) ?_⟩
  exact h_le.trans (by grw [hβ, add_assoc])

end New.Selmer

end GrhPort5

-- New.Congruences.Selmer.MainSummands
section GrhPort6

/-!
# Main summands are Selmer data

A row is an `ℓ`-adic representation `R` that satisfies `IsMainSummandLike`. A main summand is a
lattice `u` in a row `R`, with the crystalline conditions above `ℓ`; the row is the main summand
with scalars extended to `ℚ̄_ℓ`.

* `New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum`: over all large coefficient rings a
  row has a lattice that is a Selmer datum, with bounds for the global and the local terms.

Notions from other files:
* `New.Selmer.IsMainSummandLike`: the hypotheses on an `ℓ`-adic representation of the Galois group
  of `D.E` under which its Selmer groups are estimated.
* `New.Selmer.IsLatticeIn`: `u` over the coefficient ring `O` is conjugate to `R` over `ℚ̄_ℓ`.
* `New.Selmer.SelmerDatum`: a lattice `T` with local conditions and the number `β_T`.
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at a place above
  `ℓ`, and the linear relations that hold on them.
* `New.CoeffRing.normLength`: a length over `O`, rescaled so that `O / ℓ` has length `1`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

namespace New.Selmer

open NumberField Matrix Period Fintype IsDiscreteValuationRing LinearMap Finset DFunLike

/-- A nonzero element `a` of a coefficient ring `O` divides some power of `ℓ`. -/
lemma exists_dvd_ell_pow (ℓ : ℕ) [ThePrime ℓ] {O : CoeffRing ℓ} {a : ↑O} (ha : a ≠ 0) :
    ∃ M : ℕ, a ∣ ℓ ^ M := by
  have h_ell : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖(ℓ : PadicAlgCl ℓ)‖ ^ M < ‖(a : PadicAlgCl ℓ)‖ :=
    exists_pow_lt_of_lt_one (by simpa) h_ell
  exact ⟨M, (O.dvd_iff_norm_le _ _).2 (by simpa using hM.le)⟩

/-- A length `k` over `O` whose normalisation `O.normLength k` has a finite bound is finite. -/
lemma ne_top_of_normLength_le {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {k : ℕ∞} {b : ENNReal}
    (hk : O.normLength k ≤ b) (hb : b ≠ ⊤) : k ≠ ⊤ := by
  rintro rfl
  exact hb (top_le_iff.1 hk)

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {n : Type} [Fintype n]
  [DecidableEq n] {t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E n}
  {O : CoeffRing ℓ} {u : AbsGal D →* Matrix n n O}

lemma IsMainSummandLike.nonempty (hrow : IsMainSummandLike D t J R) : Nonempty n :=
  card_pos_iff.1 hrow.rank_mem.1

/-- Conjugate self-duality of a lattice `u` in a main summand `R`, on traces: `tr u
(g^c) = cyclotomicInv(g) ^ (t - 1) * tr u (g⁻¹)` (truncated `ℕ` subtraction), where
`g^c = conjGal g` is the conjugate of `g` by complex conjugation and `cyclotomicInv` is the inverse
of the cyclotomic character `cyc`. -/
lemma IsMainSummandLike.trace_lattice_conjGal (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) (g : AbsGal D) :
    (u (conjGal g)).trace = cyclotomicInv ℓ D.E O g ^ (t - 1) * (u g⁻¹).trace := by
  have h_dual : (R (conjGal g)).val.trace =
      cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ (t - 1) * (R g⁻¹).val.trace := hrow.trace_conj g
  rw [← hu.trace_eq, ← hu.trace_eq] at h_dual
  simpa [Subtype.ext_iff, cyclotomicInv] using h_dual

/-- Let `u` be an `O`-lattice (`IsLatticeIn R u`) in a main summand `R`
(`IsMainSummandLike D t J R`, of which conjugate self-duality is used) whose image spans all
matrices. If `g` acts by the scalar `y`, then `(conjGal g)⁻¹ = (c g c)⁻¹`, with `c` the complex
conjugation, acts by the scalar `cyc(g) ^ (t - 1) * y`. Here `cyc` is the cyclotomic character and
`cyclotomicInv` is its inverse. -/
lemma IsMainSummandLike.conjGal_inv_eq_smul_one (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u)
    (h_span_top : Submodule.span O (Set.range u) = ⊤) {g : AbsGal D} {y : ↑O} (hy : u g = y • 1) :
    u (conjGal g)⁻¹ = (cyclotomicInv ℓ D.E O g⁻¹ ^ (t - 1) * y) • 1 := by
  -- The `u x` span all matrices, so it is enough to compare traces against them.
  set y' : ↑O := cyclotomicInv ℓ D.E O g⁻¹ ^ (t - 1) * y with hy'
  have h_trace (x : AbsGal D) :
      (u x * u (conjGal g)⁻¹).trace = (u x * y' • (1 : Matrix n n O)).trace := by
    -- Self-duality at `x^c g⁻¹` and at `x^c`: both traces are multiples of `tr u (x^c)⁻¹`.
    have h_dual_xg : (u x * u (conjGal g)⁻¹).trace =
        cyclotomicInv ℓ D.E O (conjGal x * g⁻¹) ^ (t - 1) * (y * (u (conjGal x)⁻¹).trace) := by
      simpa [hy] using hrow.trace_lattice_conjGal hu (conjGal x * g⁻¹)
    have h_dual_x : (u x).trace =
        cyclotomicInv ℓ D.E O (conjGal x) ^ (t - 1) * (u (conjGal x)⁻¹).trace := by
      simpa using hrow.trace_lattice_conjGal hu (conjGal x)
    rw [h_dual_xg, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul, h_dual_x, map_mul, hy']
    ring
  have h_forms : traceLinearMap n O O ∘ₗ mulRight O (u (conjGal g)⁻¹) =
      traceLinearMap n O O ∘ₗ mulRight O (y' • (1 : Matrix n n O)) :=
    ext_on_range h_span_top h_trace
  exact ext_iff_trace_mul_left.2 (LinearMap.ext_iff.1 h_forms)

/-- A scalar by which a Galois element acts through `u` is a unit. The hypothesis `hrow` is used
only to know that `n` is not empty. -/
lemma IsMainSummandLike.isUnit_of_eq_smul_one (hrow : IsMainSummandLike D t J R) {g : AbsGal D}
    {y : ↑O} (hy : u g = y • 1) : IsUnit y := by
  have h_pow : IsUnit (y ^ card n) := by simpa [hy] using isUnits_det_units (u.toHomUnits g)
  exact (isUnit_pow_iff (Nat.ne_of_gt hrow.rank_mem.1)).1 h_pow

/-- For a main summand `R`, the number of negative integers among the Hodge–Tate jumps `J σ`,
counted with multiplicity and summed over all complex embeddings `σ` of `D.E`, is at most the number
of infinite places of `D.E` times `card n`. -/
lemma IsMainSummandLike.sum_countP_neg_le (hrow : IsMainSummandLike D t J R) :
    ∑ σ : D.E →+* ℂ, (J σ).countP (· < 0) ≤ Core.numInfPlaces D.E * card n := by
  -- An embedding and its conjugate have at most `card n` negative jumps together.
  let neg (σ : D.E →+* ℂ) : ℕ := (J σ).countP (· < 0)
  have h_star : ∑ σ, neg (star σ) = ∑ σ, neg σ := star_involutive.bijective.sum_comp neg
  refine Nat.le_of_mul_le_mul_left ?_ two_pos
  calc 2 * ∑ σ, neg σ = ∑ σ, (neg σ + neg (star σ)) := by rw [sum_add_distrib, h_star, two_mul]
    _ ≤ ∑ _ : D.E →+* ℂ, card n := sum_mono hrow.card_neg_le
    _ = 2 * (Core.numInfPlaces D.E * card n) := by
      simp [Embeddings.card, finrank_eq_two_mul_card_infinitePlace, mul_assoc]

/-- The rank inequality for an `O`-lattice `u` (`IsLatticeIn R u`) in a main summand `R`. For a
place `v` above `ℓ` let `crysCocyclesAt v u` be the `O`-module of crystalline cocycles of the
decomposition group at `v` with values in `O ^ n`, acted on through `u`. The ranks of these modules
add up to at most `card n` times the sum of the numbers of places of `D.E` above `ℓ` and of infinite
places of `D.E`. -/
lemma IsMainSummandLike.sum_finrank_crysCocyclesAt_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) :
    ∑ v : placesDividing D.E ℓ, Module.finrank O (crysCocyclesAt v u) ≤
      (card (placesDividing D.E ℓ) + Core.numInfPlaces D.E) * card n := by
  -- The rank at `v` is `card n` plus the number of negative jumps at the embeddings of `v`.
  classical
  have h_jumps (v : placesDividing D.E ℓ) (g : Gp ℓ) :
      HasJumps (localLattice u v).ρ (coefficientEmbedding O g) (J (complexEmbeddingAt v g)) :=
    hrow.toIsConjSelfDualOfLevel.hasJumps_localLattice hu v g
  have h_potCrys (v : placesDividing D.E ℓ) : IsPotentiallyCrystalline (localLattice u v).ρ :=
    (hrow.toIsConjSelfDualOfLevel.inClass_localLattice (𝓡 := IsMainSummandLike D t J) hrow hu
      v).isPotentiallyCrystalline
  let negJumps (v : placesDividing D.E ℓ) : ℕ :=
    ∑ σ with ∃ g : Gp ℓ, complexEmbeddingAt v g = σ, (J σ).countP (· < 0)
  have h_rank (v : placesDividing D.E ℓ) :
      Module.finrank O (crysCocyclesAt v u) = card n + negJumps v :=
    (finrank_crysCocycles_eq_add_neg_jumps (localChart ℓ D.E v).inducesPlace.2 (h_potCrys v)
      (h_jumps v)).trans (by simp [negJumps])
  -- Each embedding is counted at one place at most.
  have h_sum : ∑ v, negJumps v ≤ Core.numInfPlaces D.E * card n :=
    (sum_complexEmbeddingOf_le _).trans hrow.sum_countP_neg_le
  calc _ = card (placesDividing D.E ℓ) * card n + ∑ v, negJumps v := by
        simp [h_rank, sum_add_distrib]
    _ ≤ (card (placesDividing D.E ℓ) + Core.numInfPlaces D.E) * card n := by grw [h_sum, add_mul]

/-- The global term. Let `u` be an `O`-lattice (`IsLatticeIn R u`) in a main summand `R` whose image
spans all matrices. Let some `g` act by a scalar `α` and have cyclotomic character `p_l ^ card n`,
where `p_l = D.levelPrime l` is one of the primes `p₀, p₁` of the data and `Ω = New.Ω` is the
algebraic closure of `ℚ`. The number `congruenceTerm ℓ u` is the supremum, over nonzero `a` in `O`,
of the lengths of the modules of equivariant maps from `W = (O / a) ^ n` to its conjugate dual: the
character module of `W`, on which `x` acts by `y ↦ cyc(x^c) · y ∘ (x^c)⁻¹`, with `cyc` the
cyclotomic character and `x^c = conjGal x`. Normalised so that `O / ℓ` has length `1`, it is at most
`card n` times the `ℓ`-adic valuation of `D.chosenGroupOrder`, the product of the orders of
`GL (D.r * D.t)` over the residue fields of the chosen places above `p₀` and `p₁`. -/
lemma IsMainSummandLike.normLength_congruenceTerm_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u)
    (h_span_top : Submodule.span O (Set.range u) = ⊤) {g : AbsGal D} {l : Fin 2} {α : ↑O}
    (h_cyc : (cyclotomicChar Ω ℓ g : ℤ_[ℓ]) = D.levelPrime l ^ card n) (hg : u g = α • 1) :
    O.normLength (congruenceTerm ℓ u) ≤ card n * padicValNat ℓ D.chosenGroupOrder := by
  -- The scalars `α` of `g` and `α'` of `g^{-c}` satisfy `α - cyc(g^c) α' = (1 - p_l ^ d) α` with
  -- `d = card n · t` (`d = card n` if `t = 0`); `α` is a unit and `1 ≤ d ≤ D.r * D.t`.
  have : Nonempty n := hrow.nonempty
  let δ : ↑O := α - cyclotomicCharIn O Ω ℓ (conjGal g) * (cyclotomicInv ℓ D.E O g⁻¹ ^ (t - 1) * α)
  let d : ℕ := card n * (t - 1 + 1)
  have hd : d ∈ Set.Icc 1 (D.r * D.t) :=
    ⟨mul_pos hrow.rank_mem.1 (t - 1).succ_pos,
      mul_le_mul' hrow.rank_mem.2 (by grind [D.t_odd.pos, hrow.t_le])⟩
  have hδ : δ.1 = (1 - D.levelPrime l ^ d) * α.1 := by
    simp [δ, d, cyclotomicInv, h_cyc, ← mul_assoc, pow_succ', ← one_sub_mul, pow_mul]
  have hα : ‖α.1‖ = 1 := (O.isUnit_iff_norm_eq_one α).1 (hrow.isUnit_of_eq_smul_one hg)
  have h_gap : ellVal δ.1 ≤ ellVal (D.levelPrime l ^ d - 1 : PadicAlgCl ℓ) :=
    ellVal_le_ellVal (by rw [hδ, norm_mul, hα, mul_one, norm_sub_rev])
  have h_term : congruenceTerm ℓ u ≤ card n * addVal O δ :=
    congruenceTerm_le h_span_top hg (hrow.conjGal_inv_eq_smul_one hu h_span_top hg)
  grw [h_term, O.normLength_natCast_mul, O.normLength_addVal, h_gap,
    ellVal_levelPrime_pow_sub_one_le D ℓ l hd]

omit [PadicIso ℓ] in
/-- For a lattice `u` in `R`, the valuation of `det (u g - 1)` in `O`, normalised by `v(ℓ) = 1`, is
the valuation `ellVal` of `det (R g - 1)` in `ℚ̄_ℓ`. -/
lemma IsLatticeIn.normLength_addVal_det_sub_one (hu : IsLatticeIn R u) (g : AbsGal D) :
    O.normLength (addVal O (u g - 1).det) = ellVal ((R g).1 - 1).det := by
  obtain ⟨Φ, -, hΦ_u, hΦ_det_trace⟩ := hu.exists_algHom
  rw [O.normLength_addVal, ← (hΦ_det_trace (u g - 1)).1, map_sub, map_one, hΦ_u]

/-- The local term. Let `u` be an `O`-lattice (`IsLatticeIn R u`) in a main summand `R` and `v` a
place above one of the primes `p₀, p₁` of the data and prime to `ℓ`. The number `localTerm u v` is
the supremum, over nonzero `a` in `O`, of the excess over the length of `W = (O / a) ^ n` of the
length of the module of restrictions to the decomposition group at `v` of the locally constant
global cocycles with values in `W`. Normalised so that `O / ℓ` has length `1`, it is at most
`card n` times the `ℓ`-adic valuation of `D.chosenGroupOrder`, the product of the orders of
`GL (D.r * D.t)` over the residue fields of the chosen places above `p₀` and `p₁`. -/
lemma IsMainSummandLike.normLength_localTerm_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) {v : FinPlace D.E} (hv : v ∈ placesAboveM D \ placesDividing D.E ℓ) :
    O.normLength (localTerm u v) ≤ card n * padicValNat ℓ D.chosenGroupOrder := by
  -- The term is at most the valuation of `det (u γ - 1)` for the inertial `γ` of the row.
  obtain ⟨γ, m, -, hm_unit : (placeOver v).valuation m = 1,
      hm_pow : ∀ s ∈ inertiaGroup (AbsGal D) (placeOver v), R (s ^ m) = 1,
      h_det : ellVal ((R γ).1 - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder, -⟩ :=
    hrow.inertia_above_M v hv v.isPlaceOver_placeOver
  have hℓ_unit : (placeOver v).valuation ℓ = 1 :=
    v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv.2
  have h_near : ∀ᶠ s in nhds 1, s ∈ inertiaGroup (AbsGal D) (placeOver v) → u s = 1 := by
    obtain ⟨⟨h_near_R, -⟩, -⟩ := hrow.local_conditions v (by simp) v.isPlaceOver_placeOver
    filter_upwards [h_near_R hℓ_unit] with s hRs hs using hu.eq_one (hRs hs)
  have h_term : localTerm u v ≤ addVal O (u γ - 1).det := by
    refine iSup₂_le fun a ha ↦ tsub_le_iff_left.2 ?_
    obtain ⟨M, hM⟩ := exists_dvd_ell_pow ℓ ha
    have h_val_one : (placeOver v).valuation (m * ℓ ^ M : ℕ) = 1 := by simp [hℓ_unit, hm_unit]
    grw [length_localCocycles_le (nsmul_quot_eq_zero hM) v.isPlaceOver_placeOver
      (fun s hs ↦ hu.eq_one (hm_pow s hs)) h_near γ h_val_one, length_ker_le_addVal_det]
  grw [h_term, hu.normLength_addVal_det_sub_one, h_det]

/-- The terms at the tame generator. Let `R` be a main summand and let `u` be a lattice in `R`. Let
`w` be a chosen place above `p₀ p₁` and prime to `ℓ`, and let `γ` be the tame generator at `w`. The
number `firstPrimeTerms ℓ u γ` is the sum of the valuations of `det (u g - 1)` for `g = γ` and
`g = (conjGal γ)⁻¹`. Its normalised length `O.normLength` is at most `2 · card n` times the `ℓ`-adic
valuation of `D.chosenGroupOrder`. -/
lemma IsMainSummandLike.normLength_firstPrimeTerms_le (hrow : IsMainSummandLike D t J R)
    (hu : IsLatticeIn R u) {w : FinPlace D.E} (hw_chosen : D.IsChosen w)
    (hw : w ∈ placesAboveM D \ placesDividing D.E ℓ) :
    O.normLength (firstPrimeTerms ℓ u w.isPlaceOver_placeOver.tameGenerator) ≤
      2 * (card n * padicValNat ℓ D.chosenGroupOrder) := by
  obtain ⟨γ, -, hγ : D.IsChosen w → γ = w.isPlaceOver_placeOver.tameGenerator, -, -,
    h_det, h_det_conj⟩ := hrow.inertia_above_M w hw w.isPlaceOver_placeOver
  rw [firstPrimeTerms, map_sum, ← hγ hw_chosen, Fintype.sum_bool, two_mul]
  simp only [hu.normLength_addVal_det_sub_one]
  exact add_le_add h_det h_det_conj

/-- The sum of the local terms. Let `u` be an `O`-lattice (`IsLatticeIn R u`) in a main summand `R`,
let `S` be the set of places above `ℓ p₀ p₁`, and let `w` be a chosen place above `p₀ p₁` and prime
to `ℓ`. Add the terms `localTerm u v` at the places `v` of `S` prime to `ℓ` and the valuations of
`det (u g - 1)` for `g` the generator `γ` of tame inertia at `w` and for `g = (conjGal γ)⁻¹`
(`firstPrimeTerms`). The normalised sum is at most `(4 f + 2) · card n` times the `ℓ`-adic valuation
of `D.chosenGroupOrder`, the product of the orders of `GL (D.r * D.t)` over the residue fields of
the chosen places above `p₀` and `p₁`; `f = D.f` is the number of infinite places. -/
lemma IsMainSummandLike.normLength_placeTerms_add_firstPrimeTerms_le
    (hrow : IsMainSummandLike D t J R) (hu : IsLatticeIn R u)
    {S : Finset (FinPlace D.E)} (hS : ↑S = placesDividing D.E ℓ ∪ placesAboveM D) {w : FinPlace D.E}
    (hw_chosen : D.IsChosen w) (hw : w ∈ placesAboveM D \ placesDividing D.E ℓ) :
    O.normLength (placeTerms ℓ u S +
        firstPrimeTerms ℓ u w.isPlaceOver_placeOver.tameGenerator) ≤
      (4 * D.f + 2) * card n * padicValNat ℓ D.chosenGroupOrder := by
  -- At most `4 f` places of `S` are prime to `ℓ`, and the tame generator gives two more terms.
  classical
  let b : ENNReal := card n * padicValNat ℓ D.chosenGroupOrder
  let S' : Finset (FinPlace D.E) := {v ∈ S | v ∉ placesDividing D.E ℓ}
  have h_mem (v : FinPlace D.E) (hv : v ∈ S') : v ∈ placesAboveM D \ placesDividing D.E ℓ := by
    obtain ⟨hvS, hvℓ⟩ := mem_filter.1 hv
    exact ⟨(hS.subset hvS).resolve_left hvℓ, hvℓ⟩
  have h_card : #S' ≤ 4 * D.f := card_le_of_subset_placesAboveM D fun v hv ↦ (h_mem v hv).1
  have h_places : O.normLength (placeTerms ℓ u S) ≤ #S' • b :=
    calc _ = ∑ v ∈ S', O.normLength (localTerm u v) := by rw [placeTerms, map_sum]
      _ ≤ _ := sum_le_card_nsmul S' _ b fun v hv ↦ hrow.normLength_localTerm_le hu (h_mem v hv)
  calc _ ≤ (4 * D.f) • b + 2 * b := by
        grw [map_add, h_places, h_card, hrow.normLength_firstPrimeTerms_le hu hw_chosen hw]
    _ = _ := by simp [b, add_mul, mul_assoc]

/-- For an `O`-lattice `u` (`IsLatticeIn R u`) in a main summand `R`, some element `γ` of an inertia
group (`inertiaAbove`) at a place above the primes `p₀ p₁` of the data `D` and prime to `ℓ` acts
through `u` by a scalar `ζ` in `O` such that `ζ ^ 2 - 1` is a unit. -/
lemma IsMainSummandLike.exists_mem_inertiaAbove_eq_smul_one_isUnit
    (hrow : IsMainSummandLike D t J R) (hu : IsLatticeIn R u) :
    ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ), ∃ ζ : ↑O,
      u γ = ζ • 1 ∧ IsUnit (ζ ^ 2 - 1) := by
  obtain ⟨i⟩ := hrow.nonempty
  obtain ⟨Φ, hΦ_inj, hΦ_u : ∀ g, Φ (u g) = R g, -⟩ := hu.exists_algHom
  obtain ⟨γ, hγ, y, hRγ : (R γ).1 = y • 1, hy⟩ := hrow.exists_scalar_inertia
  have hy_unit : ‖y ^ 2 - 1‖ = 1 := by simpa using hy 0 2 ⟨one_le_two, le_add_self⟩
  -- The scalar `y` lies in `O`, being a diagonal entry of `u γ`, a conjugate of `R γ`.
  obtain ⟨ζ, rfl⟩ : ∃ ζ : ↑O, (ζ : PadicAlgCl ℓ) = y := by
    obtain ⟨Q, hQ⟩ := hu
    have h_conj : (u γ).map O.val.val = y • 1 := (hQ γ).symm.trans (by simp [hRγ])
    exact ⟨u γ i i, by simpa using congrFun₂ h_conj i i⟩
  exact ⟨γ, hγ, ζ, hΦ_inj (by simpa [hΦ_u]),
    (O.isUnit_iff_norm_eq_one _).2 (by simpa using hy_unit)⟩

/-- Main summands are Selmer data. Let `D` be the data for the parameters `P`, with field `D.E`, and
let `n` be a finite index type. Fix a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ` (`PadicIso ℓ`). Let
`R` be a row (`IsMainSummandLike`): a continuous representation on `n`-vectors of the Galois group
of `D.E` over `ℚ̄_ℓ`, unramified off `ℓ p₀ p₁`, with `R^c ≅ R^∨(1 - t)` on traces (`t = 0` read as
`1`) and Hodge–Tate jumps `J σ` at the complex embeddings `σ`, such that the images of its lattices
span all matrices and contain suitable scalars, and `det (R g - 1)` has bounded valuation for
suitable inertia elements `g` above `p₀ p₁`. Let `w` be a chosen place above `p₀ p₁` and prime to
`ℓ`, and `γ` the chosen generator of tame inertia at `w`.

Over all large coefficient rings `O` there is a Selmer datum `T` for `γ` and the places
`badPlaces D ℓ` dividing `ℓ p₀ p₁` or the level `D.N`, such that `T.ρ` is a lattice in `R`, and
`T.places` consists of the places above `ℓ p₀ p₁`; the linear relations `T.localRelations` that hold
on the allowed cocycles are those that hold on the crystalline cocycles at the places above `ℓ`
(`crysRelations`); and `T.β` has normalised length `O.normLength T.β` at most `(4 f + 3) · card n`
times the `ℓ`-adic valuation of `D.chosenGroupOrder`, with `f = D.f` the number of infinite
places. -/
theorem IsMainSummandLike.eventually_exists_selmerDatum (hrow : IsMainSummandLike D t J R)
    {w : FinPlace D.E} (hw_chosen : D.IsChosen w) (hw : w ∈ placesAboveM D \ placesDividing D.E ℓ) :
    ∀ᶠ O : CoeffRing ℓ in .atTop,
      ∃ T : SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O n,
        IsLatticeIn R T.ρ ∧
        ↑T.places = placesDividing D.E ℓ ∪ placesAboveM D ∧
        T.localRelations = crysRelations T.ρ ∧
        O.normLength T.β ≤ (4 * D.f + 3) * card n * padicValNat ℓ D.chosenGroupOrder := by
  filter_upwards [hrow.eventually_span_eq_top_and_exists_eq_smul_one,
    eventually_exists_isLatticeIn hrow.continuous]
    with O h_span_scalar ⟨u, hu⟩
  obtain ⟨h_span_top : Submodule.span O (Set.range u) = ⊤, g, l, α,
    h_cyc : (cyclotomicChar Ω ℓ g : ℤ_[ℓ]) = D.levelPrime l ^ card n, hg : u g = α • 1⟩ :=
    h_span_scalar u hu
  obtain ⟨γ, ⟨v, ⟨hv_M, hv_ℓ⟩, hγ⟩, ζ, hζ : u γ = ζ • 1, h_unit : IsUnit (ζ ^ 2 - 1)⟩ :=
    hrow.exists_mem_inertiaAbove_eq_smul_one_isUnit hu
  have h_bad : placesDividing D.E ℓ ∪ placesAboveM D ⊆ badPlaces D ℓ :=
    placesDividing_union_subset_badPlaces D ℓ
  let S : Finset (FinPlace D.E) := ((finite_toSet _).subset h_bad).toFinset
  have hS : ↑S = placesDividing D.E ℓ ∪ placesAboveM D := Set.Finite.coe_toFinset _
  have h_global : O.normLength (congruenceTerm ℓ u) ≤ card n * padicValNat ℓ D.chosenGroupOrder :=
    hrow.normLength_congruenceTerm_le hu h_span_top h_cyc hg
  have h_local : O.normLength (placeTerms ℓ u S +
      firstPrimeTerms ℓ u w.isPlaceOver_placeOver.tameGenerator) ≤
        (4 * D.f + 2) * card n * padicValNat ℓ D.chosenGroupOrder :=
    hrow.normLength_placeTerms_add_firstPrimeTerms_le hu hS hw_chosen hw
  -- The cyclotomic character is trivial at `γ`, so `γ^{-c}` acts by the same scalar.
  have hζ' : u (conjGal γ)⁻¹ = ζ • 1 := by
    simp [hrow.conjGal_inv_eq_smul_one hu h_span_top hζ, cyclotomicInv,
      cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hv_ℓ, hγ⟩]
  let T : SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O n :=
    { nonempty := hrow.nonempty
      ρ := u
      isLocallyConstant M s := (isOpen_discrete s).preimage
        ((hu.continuous hrow.continuous).matrix_map continuous_quot_mk)
      places := S
      subset := coe_subset.1 (hS.le.trans h_bad)
      placesDividing_subset := Set.subset_union_left.trans hS.ge
      unramified s hs := hu.eq_one (hrow.eq_one_of_mem_inertiaAbove s (by simpa [hS] using hs))
      Z v' := crysCocyclesAt v' u
      finite_Z v' :=
        crysCocycles.fg (hrow.toIsConjSelfDualOfLevel.inClass_localLattice hrow hu
          v').isPotentiallyCrystalline
      apply_mul_of_mem_Z _ _ hz := crysCocycles.apply_mul hz
      coboundary_mem_Z _ b := crysCocycles.coboundary_mem b
      span_range_eq_top := h_span_top
      sum_finrank_Z_le := hrow.sum_finrank_crysCocyclesAt_le hu
      congruenceTerm_ne_top := ne_top_of_normLength_le h_global (by finiteness)
      localTerms_ne_top := ne_top_of_normLength_le h_local (by finiteness)
      γ := γ
      ζ := ζ
      γ_mem_inertiaAbove := ⟨v, ⟨hS.superset (.inr hv_M), hv_ℓ⟩, hγ⟩
      ρ_eq_smul_one := Bool.forall_bool.2 ⟨hζ', hζ⟩
      isUnit_sq_sub_one := h_unit }
  refine ⟨T, hu, hS, rfl, ?_⟩
  calc O.normLength T.β = O.normLength T.globalTerm + O.normLength T.localTerms := map_add ..
    _ ≤ card n * padicValNat ℓ D.chosenGroupOrder +
        (4 * D.f + 2) * card n * padicValNat ℓ D.chosenGroupOrder := add_le_add h_global h_local
    _ = (4 * D.f + 3) * card n * padicValNat ℓ D.chosenGroupOrder := by ring

end New.Selmer

end GrhPort6

-- New.Congruences.Selmer.TwistingTheorem
section GrhPort7

/-!
# The twisting theorem

The general twisting theorem is applied to the Selmer data of finitely many representations of
main-summand type and to the Stickelberger systems of the ramified pairs, and the Galois character
it gives is read as the `ℓ`-adic avatar of a tame character.

* `New.Selmer.SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe`: a bound for the twisted
  Selmer group of a datum bounds the crystalline Selmer group of the twisted representation.
* `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe`: one tame character whose first `D.m`
  powers have small ramification, short Selmer groups on the main summands, and ratios of `L`-values
  of small valuation.

Notions from other files:
* `New.Selmer.HasDivisibleSelmerLengthLe`: a bound for the length of the Selmer group of a twisted
  representation with coefficients in `Frac(O) / O`.
* `New.Selmer.IsMainSummandLike`: the hypotheses on an `ℓ`-adic representation of the Galois group
  of `D.E` under which its Selmer groups are estimated.
* `New.Selmer.SelmerDatum`: a lattice `T` with Galois action, local conditions and an inertial
  element that acts by a scalar.
* `New.Selmer.twistError`: the number `e'_ℓ = (4 f + 3) r v(D.chosenGroupOrder) + 2 ^ (-ℓ)`.
* `New.Data.MFoldTwist`: a tame character whose tame part has non-trivial `n`-th power at every
  place of its modulus `Q`, for `1 ≤ n ≤ D.m`.
* `New.Data.CriticalPair.ratio`: the ratio `|L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)|` for a sign `s`, without
  the Euler factors at the chosen places, the modulus and their conjugates.

## Relation to the literature

For finitely many main summands of Galois representations of lifts, one finite-order anticyclotomic
twist ramified at new primes makes, for each of its first m powers, all Selmer groups short and the
ratios of twisted to untwisted Hecke values barely divisible by ℓ. This limits congruences. Twists
of ℓ-power order at new primes that kill a Selmer group or keep L-values barely divisible are known
in the literature. Related work: Mazur–Rubin, Diophantine stability, 2018; Kriz–Nordentoft,
Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004.
-/

namespace New.Selmer

open Filter Real

open scoped NNReal ENNReal

section Lemmas

open Matrix Module Finsupp Finset CoeffRing Subalgebra RingHom

/-- If the image of a complex number `x` under `ιℓ : ℂ ≃ ℚ̄_ℓ` has `ℓ`-adic valuation at most `c`,
then the image of `x⁻¹` has norm at most `ℓ ^ c`. -/
lemma norm_inv_le_exp_of_ellVal_le {ℓ : ℕ} [ThePrime ℓ] {ι : PadicIso ℓ} {x : ℂ} {c : ℝ≥0}
    (h_val : ellVal (ιℓ x : PadicAlgCl ℓ) ≤ c) :
    ‖(ιℓ x⁻¹ : PadicAlgCl ℓ)‖ ≤ exp (c * log ℓ) := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
  have h_norm : (ℓ : ℝ) ^ (-(c : ℝ)) ≤ ‖(ιℓ x : PadicAlgCl ℓ)‖ := ellVal_le_iff.1 h_val
  rw [rpow_neg hℓ.le] at h_norm
  rw [map_inv₀, norm_inv, mul_comm, ← rpow_def_of_pos hℓ]
  exact inv_le_of_inv_le₀ (rpow_pos_of_pos hℓ c) h_norm

section General

variable {ℓ : ℕ} [ThePrime ℓ] {E n : Type} [Field E] [CMFieldWithRoot5040 E] [Fintype n]
  {O : CoeffRing ℓ}

/-- Let `u` be a Galois representation over a coefficient ring `O ≤ O'`, and let `ψ` be an
`O'`-valued character that is trivial on the chosen decomposition groups above `ℓ`. A linear
relation that holds on the crystalline cocycles of `u` at a place above `ℓ`, with its coefficients
mapped to `O'`, is such a relation for the twist by `ψ` of the extension of `u` to `O'`. -/
lemma mapRel_crysRelations_subset [DecidableEq n] {O' : CoeffRing ℓ} (hO : O ≤ O')
    (u : Gal(Ω/E) →* Matrix n n O) {ψ : Gal(Ω/E) →* O'}
    (hψ : ∀ v ∈ placesDividing E ℓ, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver v), ψ g = 1) :
    mapRel (inclusion hO).toRingHom '' crysRelations u ⊆
      crysRelations
        (twistRep (.id O') ψ ((inclusion hO).toRingHom.mapMatrix.toMonoidHom.comp u)) := by
  let : Algebra O O' := (inclusion hO).toRingHom.toAlgebra
  -- `O'` is finite and torsion-free over `O`, hence projective.
  have h_torsionFree : IsTorsionFree O O' := (inclusion.faithfulSMul hO).to_isTorsionFree
  have h_finite : Module.Finite O O' := Finite.right ℤ_[ℓ] O O'
  -- Let `f` be a relation on `crysCocyclesAt v u`, `v` above `ℓ`; we show that `mapRel _ f` holds
  -- on each crystalline cocycle `z` of the twist at `v`.
  rintro _ ⟨f', hf', rfl⟩
  obtain ⟨v, f, hf, rfl⟩ := Set.mem_iUnion.1 hf'
  refine Set.mem_iUnion.2 ⟨v, mapRel (inclusion hO).toRingHom f, fun z hz ↦ ?_,
    mapDomain_mapRange _ _ _ _ (map_add _)⟩
  -- As `O'` is projective over `O`, it suffices to test the relation with each `O`-linear form.
  suffices h_dual : ∀ (i : n) (l : Dual O O'),
      l (relEval O' (mapRel (inclusion hO).toRingHom f) z i) = 0 from
    funext fun i ↦ (forall_dual_apply_eq_zero_iff O _).1 (h_dual i)
  intro i l
  have h_mulVec (A : Matrix n n O) (x : n → ↑O') (j : n) :
      l ((A.map (inclusion hO) *ᵥ x) j) = (A *ᵥ (l ∘ x)) j := by
    have h_linear (a : ↑O) (y : ↑O') : l (inclusion hO a * y) = a * l y := l.map_smul a y
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, h_linear, Function.comp_apply]
  let lz : decompGroup Gal(Ω/E) (placeOver v.1) → n → ↑O :=
    (l.restrictScalars ℤ_[ℓ]).compLeft n ∘ z
  -- `ψ` is trivial on the decomposition group, so `l` is equivariant there and `l ∘ z` is a
  -- crystalline cocycle of `u`.
  have h_mem : lz ∈ crysCocyclesAt v u := by
    refine Period.crysCocycles.comp_mem hz _ fun g x ↦ funext fun j ↦ ?_
    have hψg : ψ g = 1 := hψ v v.2 g g.2
    have h_comp : (l.restrictScalars ℤ_[ℓ]).compLeft n x = l ∘ x := rfl
    simpa [twistRep, hψg, h_comp] using h_mulVec (u g) x j
  calc
    l (relEval O' (mapRel (inclusion hO).toRingHom f) z i) = relEval O f lz i := by
      rw [relEval_apply, relEval_apply, mapRel, sum_mapRange_index (by simp), sum, sum,
        Finset.sum_apply, Finset.sum_apply, map_sum]
      exact sum_congr rfl fun g _ ↦ h_mulVec (f g) (z g) i
    _ = 0 := congrFun (hf lz h_mem) i

/-- Let `S₀` be a finite set of places of `E` containing those above `ℓ`, and let `Q` be auxiliary
for `S₀`: its places have prime norm, and `Q`, its conjugate `Q̄` and `S₀` are pairwise disjoint.
Let `ψ` satisfy `IsSmallTwist T Y ε Q ψ`, the list of conclusions of `exists_anticyclotomic_twist`
for Galois lattices with local conditions `T i` and families `Y k` of group ring elements, both
attached to `S₀` and `g₀ ∈ Gal(Ω/E)`. Only two clauses are used, which involve neither `T` nor `Y`:
`ψ` comes by `x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `ℓ`, and the
valuations of `ψ γ_w - 1` for tame inertia generators `γ_w`, `w ∈ Q ∪ Q̄`, have sum at most `ε`.
Then `IsAuxTwist S₀ Q ψ ε` holds: `Q` is auxiliary for `S₀` and prime to `ℓ`, `ψ` has the form
above, and the sum of these valuations over `w ∈ Q` is at most `ε`. -/
lemma IsSmallTwist.isAuxTwist {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type}
    {r : ι → Type} [∀ i : ι, Fintype (r i)] [∀ i : ι, DecidableEq (r i)]
    {T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O (r i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀} {ε : ℝ≥0}
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsSmallTwist T Y ε Q ψ) (hS₀ : placesDividing E ℓ ⊆ S₀)
    (hQ : IsAuxiliary S₀ Q) :
    IsAuxTwist S₀ Q ψ ε := by
  classical
  let γ (w : FinPlace E) : Gal(Ω/E) := w.isPlaceOver_placeOver.tameGenerator
  refine ⟨hQ, hψ.isFromU1, fun v ↦ γ v, fun v ↦ ?_, ?_⟩
  · have hvℓ : v.1 ∉ placesDividing E ℓ := fun hv ↦ by
      obtain ⟨hvS, -⟩ := hQ v v.2
      exact hvS (hS₀ hv)
    exact ⟨hvℓ, map_one _, placeOver v.1, v.1.isPlaceOver_placeOver, rfl⟩
  · calc
      ∑ v : Q, ellVal (ψ (γ v) - 1) = ∑ w ∈ Q, ellVal (ψ (γ w) - 1) :=
        Q.sum_coe_sort fun w ↦ ellVal (ψ (γ w) - 1)
      _ ≤ ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (γ w) - 1) := sum_le_sum_of_subset subset_union_left
      _ ≤ ε := hψ.sum_ellVal_tameGenerator_sub_one_le (fun w ↦ placeOver w)
        FinPlace.isPlaceOver_placeOver

end General

/-- Let `T` be a Selmer datum over `O₀`: a Galois lattice `T.ρ` unramified outside the finite set
`T.places ⊆ S₀`, with modules of local cocycles at the places above `ℓ` and an inertial element
`T.γ` that acts by a scalar. Let `O` be a discrete valuation ring, `e : O₀ → O` a ring map, `ρ` the
twist by the `O`-valued character `ψ` of `T.ρ` extended along `e`, and `S = T.places ∪ Q ∪ Q̄`. The
group `Sel_Q(T ψ)`, of length `T.divisibleLength Q e ψ`, consists of the cocycles for `ρ` unramified
outside `S` that obey the images under `e` of the relations `T.classRelations`. If the set of linear
relations `L` contains these images, then the module of cocycles for `ρ` unramified outside `S` that
obey `L` is at most as long as `Sel_Q(T ψ)`, both with coefficients in `Frac(O) / O`. -/
lemma divisibleSelmerLength_le_divisibleLength {ℓ : ℕ} [ThePrime ℓ] {E O n : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing O] [DVR O] [Fintype n] [DecidableEq n]
    {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {O₀ : Type} [CommRing O₀] [PadicIntegerRing O₀ ℓ]
    {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum ℓ S₀ g₀ O₀ n)
    {Q : Finset (FinPlace E)} {e : O₀ →+* O} {ψ : Gal(Ω/E) →* O}
    (hρ : ρ = twistRep e ψ T.ρ) (hS : S = unionWithConj T.places Q)
    (hL : mapRel e '' T.classRelations ⊆ L) :
    divisibleSelmerLength ρ S L ≤ T.divisibleLength Q e ψ := by
  subst hρ hS
  -- Both modules have the same set of places, so there is no ramification condition to check.
  exact length_mono fun z hz ↦ mem_selmerModule_of_eq_zero_on_inertiaAbove hz hL (by simp)

/-- Let `T` be a Selmer datum for `S₀`: a Galois lattice unramified outside `S₀` with local
conditions above `ℓ` and an element `T.γ`, inertial at a place of `S₀`, that acts by a scalar. Let
`Q` be auxiliary for `S₀`, so that neither `Q` nor `Q̄` meets `S₀`. A character `ψ` that comes by
`x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `ℓ` is trivial at `T.γ`. -/
lemma SelmerDatum.apply_γ_eq_one {ℓ : ℕ} [ThePrime ℓ] {E O n : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
    {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum ℓ S₀ g₀ O n)
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hQ : IsAuxiliary S₀ Q)
    (hψ : IsFromU1 (placesDividing E ℓ) Q ψ) : ψ T.γ = 1 := by
  obtain ⟨v, ⟨hvS, -⟩, hγ⟩ := T.γ_mem_inertiaAbove
  have hv : v ∈ S₀ := T.subset hvS
  have hvQ : v ∉ Q := fun hQv ↦ by
    obtain ⟨hv_notMem, -⟩ := hQ v hQv
    exact hv_notMem hv
  have hv'Q : star v ∉ Q := fun hQv' ↦ by
    obtain ⟨-, -, -, hv_notMem⟩ := hQ (star v) hQv'
    exact hv_notMem (by rwa [star_star])
  exact hψ.eq_one_of_mem_inertiaAbove T.γ ⟨v, by simp [Set.conjClosure, hvQ, hv'Q], hγ⟩

/-- Let `D` be admissible data, with CM field `D.E`, primes `p₀, p₁` and level `D.N`;
`badPlaces D ℓ` is the set of places dividing `ℓ p₀ p₁ D.N`. Let `R` be an `ℓ`-adic representation
of the Galois group of `D.E`, and `T` a Selmer datum over `O` whose representation `T.ρ` is
conjugate to `R` over `ℚ̄_ℓ`, whose places are those above `ℓ p₀ p₁` and whose local conditions are
the crystalline ones; the inertial element `T.γ` acts by the scalar `T.ζ`. Let the places of `Q`
have prime norm, with `Q`, `Q̄` and the bad places pairwise disjoint, and let `ψ` come by
`x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `ℓ`. Suppose that for all
large coefficient rings `O' ⊇ O` the character `ψ` has values in `O'` and `Sel_Q(T ψ)` has length at
most `b`, where `O' / ℓ` has length `1`. Then for all large `O'` there is a lattice in `ψ R` on
which `T.γ` acts by `T.ζ` and whose crystalline Selmer group for `Q` and `T.γ` has length at most
`b`. -/
lemma SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe {ℓ : ℕ} [ThePrime ℓ] {P : Parameters}
    {D : Data P} {n : Type} [Fintype n] [DecidableEq n]
    {O : CoeffRing ℓ} {g₀ : AbsGal D} {T : SelmerDatum ℓ (badPlaces D ℓ) g₀ O n}
    {Q : Finset (FinPlace D.E)} {ψ : AbsGal D →* PadicAlgCl ℓ} {b : ℝ≥0∞}
    (hT_length : T.TwistedLengthLe Q ψ b) {R : GalRep ℓ D.E n} (h_lattice : IsLatticeIn R T.ρ)
    (hT_places : (T.places : Set (FinPlace D.E)) = placesDividing D.E ℓ ∪ placesAboveM D)
    (hT_crys : T.localRelations = crysRelations T.ρ) (hQ : IsAuxiliary (badPlaces D ℓ) Q)
    (hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ) :
    HasDivisibleSelmerLengthLe ψ R Q T.γ (O.toIntQpBar T.ζ) b := by
  refine Eventually.mono hT_length fun O' ⟨hO, ψ', hψ', h_le⟩ ↦ ?_
  let e : O →+* O' := (inclusion hO).toRingHom
  have hψ'γ : ψ' T.γ = 1 := Subtype.ext ((hψ' T.γ).trans (T.apply_γ_eq_one hQ hψ))
  obtain ⟨v, ⟨-, hvℓ⟩, hγ⟩ := T.γ_mem_inertiaAbove
  have hψ'ℓ : ∀ w ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver w), ψ' g = 1 :=
    fun w hw g hg ↦
      Subtype.ext ((hψ' g).trans (hψ.eq_one_of_mem_decompGroup hw w.isPlaceOver_placeOver hg))
  have h_places : placesDividing D.E ℓ ∪ placesAboveM D ∪ Set.conjClosure Q =
      (unionWithConj T.places Q : Set (FinPlace D.E)) := by
    simp [unionWithConj, hT_places, Set.conjClosure]
  let u : AbsGal D →* Matrix n n O' := e.mapMatrix.toMonoidHom.comp T.ρ
  have h_rel : mapRel e '' T.classRelations ⊆
      crysRelations (twistRep (.id O') ψ' u) ∪ {Finsupp.single T.γ 1} := by
    rintro _ ⟨f, hf | rfl, rfl⟩
    · exact .inl (mapRel_crysRelations_subset hO T.ρ hψ'ℓ ⟨f, hT_crys.subset hf, rfl⟩)
    · simp [mapRel]
  have h_scalar : twistRep (.id O') ψ' u T.γ = e T.ζ • 1 := by
    have hργ : T.ρ T.γ = T.ζ • 1 := T.ρ_eq_smul_one true
    have huγ : u T.γ = e T.ζ • 1 := by
      change (T.ρ T.γ).map e = e T.ζ • 1
      rw [hργ, map_smul' e T.ζ 1 (map_mul e), Matrix.map_one e (map_zero e) (map_one e)]
    simp [twistRep, huγ, hψ'γ]
  have h_twisted : IsTwistedLattice ψ R T.γ (O.toIntQpBar T.ζ) u ψ' (e T.ζ) :=
    { scalar_eq := rfl
      isLatticeIn := h_lattice
      twist_eq := hψ'
      apply_eq_smul := h_scalar
      isUnit_sub_one := by simpa using T.isUnit_ζ_sub_one.map e
      mem_inertiaAbove := ⟨v, hvℓ, hγ⟩ }
  have h_length :
      crystallineSelmerLength (twistRep (.id O') ψ' u) Q T.γ ≤ T.divisibleLength Q e ψ' :=
    divisibleSelmerLength_le_divisibleLength T rfl h_places h_rel
  exact ⟨u, ψ', e T.ζ, h_twisted, (normLength_mono h_length).trans h_le⟩

/-- For each of the two primes `p_i = D.levelPrime i` of the admissible data `D`, the number
`4 v(p_i - 1) + 2 ^ (-ℓ)` is at most
`twistError ℓ D = (4 D.f + 3) D.r v(D.chosenGroupOrder) + 2 ^ (-ℓ)`, where `v` is the `ℓ`-adic
valuation with `v(ℓ) = 1`. -/
lemma four_mul_ellVal_levelPrime_sub_one_add_le_twistError {ℓ : ℕ} [ThePrime ℓ] {P : Parameters}
    {D : Data P} (i : Fin 2) :
    4 * ellVal (D.levelPrime i - 1 : PadicAlgCl ℓ) + ((1 / 2) ^ ℓ : ℝ≥0) ≤ twistError ℓ D := by
  let v : ℕ := padicValNat ℓ D.chosenGroupOrder
  have h_val : ellVal (D.levelPrime i - 1 : PadicAlgCl ℓ) ≤ v := by
    simpa using ellVal_levelPrime_pow_sub_one_le D ℓ i ⟨le_rfl, D.nat_le_of_hasLogBound⟩
  have h_four : 4 * v ≤ (4 * D.f + 3) * D.r * v :=
    Nat.mul_le_mul_right v D.nat_le_of_hasLogBound
  calc
    _ ≤ 4 * v + (((1 / 2) ^ ℓ : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ ≤ ((4 * D.f + 3) * D.r * v : ℕ) + (((1 / 2) ^ ℓ : ℝ≥0) : ℝ≥0∞) := by
      gcongr
      exact_mod_cast h_four
    _ = twistError ℓ D := by simp [twistError, v]

/-- For a tame character `τ` and `j : ℕ`, `(τ.pow j).invAvatar`, the `ℓ`-adic Galois character
attached to the inverse of `τ ^ j`, is the `j`-th power of `τ.invAvatar`. -/
lemma invAvatar_pow {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
    (τ : D.TameChar) (j : ℕ) :
    (τ.pow j).invAvatar = (τ.invAvatar : AbsGal D →* PadicAlgCl ℓ) ^ j := by
  ext g
  -- Both sides are computed on Artin symbols, which exhaust the abelianised Galois group.
  obtain ⟨x, hx⟩ := artinMap_surjective (AbsGal D) g
  simp [Data.TameChar.pow, invAvatar_eq_of_artinMap_eq hx]

/-- Let `τ` be a character of `U(1)(𝔸)` of weight `0` for the CM field `D.E` whose tame part, a
character `τ.tamePart w` of the residue field at each finite place `w`, is supported on `τ.Q`. Let
`τ.invAvatar` be the `ℓ`-adic Galois character that class field theory and the fixed isomorphism
`ℂ ≃ ℚ̄_ℓ` attach to the base change of `τ⁻¹` to `D.E`. If it is non-trivial at an element `g` of an
inertia group above a place `w` of `τ.Q`, then the tame part of `τ` at `w` is non-trivial. -/
lemma tamePart_ne_one_of_invAvatar_ne_one {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
    [PadicIso ℓ] (τ : D.TameChar) {w : FinPlace D.E}
    (hw : w ∈ τ.Q) {g : AbsGal D} (hg : g ∈ inertiaAbove ({w} : Set (FinPlace D.E)))
    (h_ne : (τ.invAvatar : AbsGal D →* PadicAlgCl ℓ) g ≠ 1) : τ.tamePart w ≠ 1 := by
  intro h_triv
  obtain ⟨w', hw', A, hA, hgA⟩ := hg
  obtain rfl : w' = w := hw'
  -- The class of the inertial element `g` is the local Artin symbol of a unit `x` at `w'`.
  obtain ⟨x, hx_unit, h_art⟩ : ∃ x : (LocField w')ˣ,
      Valued.v x.val = 1 ∧ artinMap (AbsGal D) (locIdele w' x) = g := by
    obtain ⟨x, hx_unit, hx_art⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hgA
    exact ⟨x, hx_unit, by simp [hA.artinAt_eq_of_localArtin_eq hx_art]⟩
  have h_unr : CharUnramifiedAt τ.toAutChar.baseChange.finPart w' :=
    τ.hasWeight.charUnramifiedAt h_triv (τ.tamePart_eq_one (star w') (τ.star_notMem w' hw))
  apply h_ne
  simp [invAvatar_eq_of_artinMap_eq h_art, h_unr x hx_unit]

open IsDiscreteValuationRing in
/-- Let `D` be admissible data, with CM field `D.E` and primes `p₀, p₁`, and let `badPlaces D ℓ` be
the places dividing `ℓ p₀ p₁ D.N`. Fix an isomorphism `ℂ ≃ ℚ̄_ℓ` and finitely many `ℓ`-adic
representations `R i` of the Galois group of `D.E` that satisfy `IsMainSummandLike`. Let `w` be a
chosen place, that is, one dividing the factor `D.piM` of `p₀ p₁`, prime to `ℓ`. Let
`c = (4 f + 3) · D.r · v(D.chosenGroupOrder)`, where `f = D.f` is the number of infinite places of
`D.E`, `v` is the `ℓ`-adic valuation and `D.chosenGroupOrder` is the product of the orders of
`GL (D.r * D.t)` over the residue fields of the chosen places. Over some coefficient ring `O` every
`R i` has a lattice that carries a Selmer datum `T i` for the bad places and a generator `g₀` of
tame inertia at `w`. It is unramified outside `ℓ p₀ p₁` and its local conditions are the crystalline
ones. Its error term `(T i).β`, a sum of a global term and of local terms among which is the
valuation of `det((T i).ρ g₀ - 1)`, is at most `c` when `O / ℓ` is given length `1`. Finally
`IsTorsionLevel T (c + 2)` holds: `c + 2` exceeds each such `β` by more than `1`, and the residue
field of `O` has more than `2 rank(T i) len(O / ℓ ^ (c + 2)) + 1` elements. -/
lemma exists_selmerData_isTorsionLevel {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
    [PadicIso ℓ] {I : Type} [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i))
    {w : FinPlace D.E} (hw : D.IsChosen w) (hwℓ : w ∈ placesAboveM D \ placesDividing D.E ℓ)
    {c : ℕ} (hc : c = (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder) :
    ∃ (O : CoeffRing ℓ) (T : ∀ i : I,
        SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O (r i)),
      (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
      (∀ i : I, ((T i).places : Set (FinPlace D.E)) = placesDividing D.E ℓ ∪ placesAboveM D) ∧
      (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
      (∀ i : I, O.normLength (T i).β ≤ c) ∧
      IsTorsionLevel T (c + 2) := by
  choose t J h_main using hR
  have h_rank (i : I) : Fintype.card (r i) ≤ D.r := (h_main i).rank_mem.2
  -- All large rings carry the data, and arbitrarily large ones have a large residue field.
  have h_large : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ i : I,
      ∃ T : SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O (r i),
        IsLatticeIn (R i) T.ρ ∧
        ↑T.places = placesDividing D.E ℓ ∪ placesAboveM D ∧
        T.localRelations = crysRelations T.ρ ∧
        O.normLength T.β ≤
          (4 * D.f + 3) * Fintype.card (r i) * padicValNat ℓ D.chosenGroupOrder :=
    eventually_all.2 fun i ↦ (h_main i).eventually_exists_selmerDatum hw hwℓ
  obtain ⟨O, h_card, h_data⟩ :=
    ((frequently_lt_card_residueField ℓ (2 * D.r * (c + 2))).and_eventually h_large).exists
  choose T h_lattice h_places h_crys hβ using h_data
  have hβ_le (i : I) : O.normLength (T i).β ≤ c := by
    grw [hβ i, h_rank i]
    simp [hc]
  have hβ_lt (i : I) : O.normLength (T i).β + 1 < (c + 2 : ℕ) := by
    grw [hβ_le i]
    exact_mod_cast (c + 1).lt_succ_self
  have h_room (i : I) : 2 * Fintype.card (r i) * addVal O (ℓ ^ (c + 2)) + 1 ≤
      (2 * D.r * (c + 2) : ℕ) * addVal O ℓ + 1 := by
    rw [addVal_pow, nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact_mod_cast Nat.mul_le_mul_right (c + 2) (Nat.mul_le_mul_left 2 (h_rank i))
  exact ⟨O, T, h_lattice, h_places, h_crys, hβ_le, hβ_lt, fun i ↦ (h_room i).trans_lt h_card⟩

end Lemmas

/-- The twisting theorem. Let `D` be admissible data for the parameters `P` (a modulus and the field
`K = ℚ(√-d)`), with CM field `D.E`, primes `p₀, p₁` and level `D.N`. The bad places are those
dividing `ℓ p₀ p₁ D.N`; the chosen places are those dividing the factor `D.piM` of `p₀ p₁` from `K`.
Fix an isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ` (the datum `ι`) and finitely many `ℓ`-adic representations `R i`
of the Galois group of `D.E` that satisfy `IsMainSummandLike D t J` for some `t` and `J`:
`R^c ≅ R^∨(1 - t)`, `J` gives the jumps at the complex embeddings, the image is large and inertia
above `p₀ p₁` is controlled. Let
`e'_ℓ = twistError ℓ D = (4 D.f + 3) D.r v(D.chosenGroupOrder) + 2 ^ (-ℓ)`, with `v` the `ℓ`-adic
valuation. Then there is a character `τ` of `U(1)(𝔸)` of weight `0`, tamely ramified on a finite set
`Q` of places, such that each power `ξ = τ ^ j` with `1 ≤ j ≤ D.m` is ramified at every place of
`Q = ξ.Q` (`D.MFoldTwist`) and satisfies:
* the `ℓ`-adic Galois character `ψ = ξ.invAvatar` attached to `ξ⁻¹` is anticyclotomic and trivial
  above `ℓ`; the places of `Q` have prime norm, and `Q`, `Q̄` and the bad places are pairwise
  disjoint; `∑ v(ψ γ_w - 1) ≤ e'_ℓ` for some tame inertia generators `γ_w`, `w ∈ Q`;
* for each `i` there are an inertial element `γ` away from `ℓ` and a scalar `ζ`, with `ζ - 1` a
  unit, such that over all large coefficient rings `O` the element `γ` acts by `ζ` on a lattice in
  `ψ R i`, and the module of cocycles with coefficients in `Frac(O) / O` that are unramified outside
  `ℓ p₀ p₁`, `Q`, `Q̄`, crystalline above `ℓ` and zero at `γ` has length at most `e'_ℓ` (`O / ℓ` has
  length `1`);
* for each pair `p = (ν, z)` of a character `ν` of `U(1)(𝔸)` of weight `-c` and an integer
  `1 ≤ z ≤ D.t` with `z ≤ c ≤ 4 D.b`, the tame part of `ν` being non-trivial exactly at the chosen
  places, and each sign `s = ±1`, the image under `ιℓ` of `|L(z, (ν ξ^s)⁻¹)| / |L(z, ν⁻¹)|` has
  valuation at most `e'_ℓ`. The Euler factors at the chosen places, in the numerator also at `Q`,
  and at their conjugates are omitted. -/
theorem exists_mFoldTwist_hasDivisibleSelmerLengthLe {P : Parameters} (D : Data P) (ℓ : ℕ)
    [ThePrime ℓ] (ι : PadicIso ℓ) {I : Type} [Finite I] {r : I → Type} [∀ i : I, Fintype (r i)]
    [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ξ : D.Twist := τ.powTwist j
      -- The ramification is auxiliary and small.
      IsAuxTwist (badPlaces D ℓ) ξ.Q ξ.invAvatar (twistError ℓ D) ∧
      -- The Selmer groups of the twisted representations are short.
      (∀ i : I, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ξ.invAvatar (R i) ξ.Q γ ζ (twistError ℓ D)) ∧
      -- The ratios of `L`-values have small valuation.
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ellVal (ιℓ (p.ratio ξ s)) ≤ twistError ℓ D := by
  -- Apply the general theorem for the bad places and the tame generator at a chosen place `w₀`
  -- that is prime to `ℓ`, with `ε = 2 ^ (-ℓ)`.
  obtain ⟨w₀, i₀, hw₀, hw₀ℓ, hq⟩ : ∃ (w₀ : FinPlace D.E) (i₀ : Fin 2), D.IsChosen w₀ ∧
      w₀ ∈ placesAboveM D \ placesDividing D.E ℓ ∧ w₀.q = D.levelPrime i₀ :=
    exists_chosen_notMem_placesDividing D ℓ
  obtain ⟨hw₀_above, hw₀_notMem⟩ := hw₀ℓ
  have hS₀ : placesDividing D.E ℓ ⊆ badPlaces D ℓ :=
    Set.subset_union_left.trans (placesDividing_union_subset_badPlaces D ℓ)
  let g₀ : AbsGal D := w₀.isPlaceOver_placeOver.tameGenerator
  have hg₀ : g₀ ∈ inertiaAbove (badPlaces D ℓ \ placesDividing D.E ℓ) :=
    ⟨w₀, ⟨placesDividing_union_subset_badPlaces D ℓ (.inr hw₀_above), hw₀_notMem⟩,
      placeOver w₀, w₀.isPlaceOver_placeOver, Subtype.property _⟩
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  have h_one : 1 ∈ D.LiftIndex := ⟨le_rfl, hm⟩
  let c : ℕ := (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder
  let ε : ℝ≥0 := (1 / 2) ^ ℓ
  have h_error : (twistError ℓ D : ℝ≥0∞) = c + ε := by simp [twistError, c, ε]
  obtain ⟨O, T, h_lattice, h_places, h_crys, hβ_le, h_level⟩ :
      ∃ (O : CoeffRing ℓ) (T : ∀ i : I, SelmerDatum ℓ (badPlaces D ℓ) g₀ O (r i)),
        (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
        (∀ i : I, ((T i).places : Set (FinPlace D.E)) = placesDividing D.E ℓ ∪ placesAboveM D) ∧
        (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
        (∀ i : I, O.normLength (T i).β ≤ c) ∧
        IsTorsionLevel T (c + 2) :=
    exists_selmerData_isTorsionLevel hR hw₀ ⟨hw₀_above, hw₀_notMem⟩ rfl
  have h_systems (k : {p : D.CriticalPair // p.IsRamified} × ℤˣ) :
      ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) g₀, ∀ ξ : D.Twist,
        IsAuxiliary (badPlaces D ℓ) ξ.Q → IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar →
        ∀ b : ℝ≥0∞, ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + b →
          ellVal (ιℓ ((k.1 : D.CriticalPair).ratio ξ k.2)) ≤
            4 * ellVal (w₀.q - 1 : PadicAlgCl ℓ) + b :=
    exists_stickelbergerSystem_ellVal_ratio_le hw₀ hw₀_notMem k.1.property k.2
  choose Y hY using h_systems
  obtain ⟨Q, ψ, hQ, hψ⟩ : ∃ (Q : Finset (FinPlace D.E)) (ψ : AbsGal D →* PadicAlgCl ℓ),
      IsAuxiliary (badPlaces D ℓ) Q ∧ ∀ j ∈ D.LiftIndex, IsSmallTwist T Y ε Q (ψ ^ j) :=
    exists_anticyclotomic_twist T Y hS₀ hg₀ h_level hm (by positivity)
  -- `ψ` is the avatar of the inverse of a tame character `τ`, an `m`-fold twist because
  -- `ψ, …, ψ ^ m` ramify at all primes of `Q`.
  have hψ_U1 : IsFromU1 (placesDividing D.E ℓ) Q ψ := by simpa using (hψ 1 h_one).isFromU1
  obtain ⟨τ, rfl, rfl⟩ : ∃ τ : D.TameChar, τ.Q = Q ∧ ψ = τ.invAvatar :=
    exists_tameChar_invAvatar_eq hQ hψ_U1
  have h_pow : ∀ j ∈ D.LiftIndex, IsSmallTwist T Y ε τ.Q (τ.pow j).invAvatar := by
    simpa only [invAvatar_pow] using hψ
  have h_ram : ∀ j ∈ D.LiftIndex, ∀ w ∈ τ.Q, τ.tamePart w ^ j ≠ 1 := by
    intro j hj w hw
    obtain ⟨g, hg, h_ne⟩ := (h_pow j hj).ramified w hw
    exact tamePart_ne_one_of_invAvatar_ne_one (τ.pow j) hw hg h_ne
  let τ' : D.MFoldTwist :=
    { toTameChar := τ, tamePart_ne_one := by simpa using h_ram 1 h_one, pow_ne_one := h_ram }
  refine ⟨τ', fun ⟨j, hj⟩ ↦ ?_⟩
  have h_small : IsSmallTwist T Y ε τ.Q (τ.pow j).invAvatar := h_pow j hj
  refine ⟨?_, fun i ↦ ?_, fun p s hp ↦ ?_⟩
  · have hε : ε ≤ twistError ℓ D := le_add_self
    exact (h_small.mono T Y hε).isAuxTwist hS₀ hQ
  · have h_length : (T i).TwistedLengthLe τ.Q (τ.pow j).invAvatar (twistError ℓ D) := by
      refine (h_small.length_le i).mono ?_
      grw [h_error, hβ_le i]
    exact ⟨(T i).γ, O.toIntQpBar (T i).ζ, h_length.hasDivisibleSelmerLengthLe (h_lattice i)
      (h_places i) (h_crys i) hQ h_small.isFromU1⟩
  · calc
      ellVal (ιℓ (p.ratio (τ.pow j) s)) ≤ 4 * ellVal (w₀.q - 1 : PadicAlgCl ℓ) + ε :=
        hY (⟨p, hp⟩, s) (τ'.powTwist ⟨j, hj⟩) hQ h_small.isFromU1 ε
          (h_small.ellVal_value_le (⟨p, hp⟩, s))
      _ ≤ twistError ℓ D := by
        rw [hq]
        exact four_mul_ellVal_levelPrime_sub_one_add_le_twistError i₀

end New.Selmer

end GrhPort7

-- New.Determinant.AuxiliaryForms.GridPaths
section GrhPort8

/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`. Here only the indices occur.

A path goes from `(m, 0)` to `(0, m)` by steps up (`j` grows) or left (`i` falls) and meets the
diagonal once, at some `(l, l)`. Its first half lies in the grid of the `Ỹ` and its second half in
that of the `Y`. Both halves are recorded in one shape, as paths from `(0, m)` to `(l, l)` by steps
down or right. The half in the grid of the `Y` is read backwards, the way conjugate forms move. The
half in the grid of the `Ỹ` is read forwards, the way forms move, with the two indices exchanged: a
step left is recorded as a step down, and a step up as a step right.

## Main definitions and results

* `New.GridPath`: a monotone path in one grid. `New.TwoGridPath`: a path through both grids, given
  by two halves that meet on the diagonal.
* `New.TwoGridPath.Turn`: a turn replaces a node `(i, j)` by `(i + 1, j + 1)`.
* `New.TwoGridPath.exists_turn`: every path but the last can be turned.
* `New.TwoGridPath.turn_induction`: induction backwards along turns, one at each `(i, j)` with
  `i, j < m`, from the last path to the first.
-/

noncomputable section

namespace New

open Finset

/-- A monotone path in a grid from the node `(a₀, b₀)` to the node `(a, b)`: each step lowers the
second index or raises the first. -/
inductive GridPath (a₀ b₀ : ℕ) : ℕ → ℕ → Type
  /-- The path without steps. -/
  | nil : GridPath a₀ b₀ a₀ b₀
  /-- A path followed by the step from `(a, b + 1)` to `(a, b)`. -/
  | down {a b : ℕ} (p : GridPath a₀ b₀ a (b + 1)) : GridPath a₀ b₀ a b
  /-- A path followed by the step from `(a, b)` to `(a + 1, b)`. -/
  | right {a b : ℕ} (p : GridPath a₀ b₀ a b) : GridPath a₀ b₀ (a + 1) b

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

/-- One path followed by another. -/
def append (p : GridPath a₀ b₀ a b) : ∀ {a' b' : ℕ}, GridPath a b a' b' → GridPath a₀ b₀ a' b'
  | _, _, nil => p
  | _, _, down q => (p.append q).down
  | _, _, right q => (p.append q).right

/-- The path down the first column, from `(0, m)` to `(0, b)`. -/
def column (hb : b ≤ m) : GridPath 0 m 0 b :=
  Nat.decreasingInduction (motive := fun b _ ↦ GridPath 0 m 0 b) (fun _ _ p ↦ p.down) nil hb

/-- The path along the row `m`, from `(0, m)` to `(a, m)`. -/
def row (m : ℕ) : ∀ a : ℕ, GridPath 0 m a m
  | 0 => nil
  | a + 1 => (row m a).right

/-- The unit squares between the first column and the steps down of a path, each named by its
corner with the least indices: the step from `(a, b + 1)` to `(a, b)` contributes the `(i, b)` with
`i < a`. -/
def squares : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (ℕ × ℕ)
  | _, _, nil => ∅
  | a, b, down p => p.squares ∪ range a ×ˢ {b}
  | _, _, right p => p.squares

lemma column_self : column (le_refl m) = nil := by
  rw [column, Nat.decreasingInduction_self]

/-- The path down the first column from `(0, m)` to `(0, b)`, for `b < m`, is the one to
`(0, b + 1)` followed by a step down. -/
lemma column_of_lt (hb : b < m) : column hb.le = (column hb).down := by
  rw [column, column, Nat.decreasingInduction_succ_left (smn := hb)]

/-- Along a path from `(a₀, b₀)` to `(a, b)` the first index does not fall and the second does
not grow. -/
lemma le_and_le (p : GridPath a₀ b₀ a b) : a₀ ≤ a ∧ b ≤ b₀ := by
  induction p <;> omega

/-- The only path from `(0, m)` to `(a, m)` is `row m a`, the one that stays in the row `m`. -/
lemma eq_row (p : GridPath 0 m a m) : p = row m a := by
  have h_no_down {k : ℕ} (q : GridPath 0 m k (m + 1)) : False := by grind [q.le_and_le]
  induction a with
  | zero =>
    cases p with
    | nil => rfl
    | down q => exact (h_no_down q).elim
  | succ a ih =>
    cases p with
    | down q => exact (h_no_down q).elim
    | right q => rw [row, ih q]

/-- The squares to the left of the steps down of `p` followed by `q` are those of `p` and those
of `q`. -/
lemma squares_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).squares = p.squares ∪ q.squares := by
  induction q <;> simp [append, squares, *]

/-- A square `s` to the left of a step down of a path from `(a₀, b₀)` to `(a, b)` lies to the left
of the column `a` and between the rows `b` and `b₀`. -/
lemma bounds_of_mem_squares {p : GridPath a₀ b₀ a b} {s : ℕ × ℕ} (hs : s ∈ p.squares) :
    s.1 < a ∧ b ≤ s.2 ∧ s.2 < b₀ := by
  induction p with
  | nil => simp [squares] at hs
  | down p ih => grind [squares, p.le_and_le]
  | right p ih => grind [squares]

/-- The path along a row has no step down, hence no squares. -/
lemma squares_row (m a : ℕ) : (row m a).squares = ∅ := by
  induction a <;> simp [row, squares, *]

/-- Let a path follow `q` to `(i, j + 1)`, step down to `(i, j)`, step right to `(i + 1, j)` and
follow `r`. Then the unit square with lower left corner `(i, j)` is not among the `squares` of the
path, the unit squares to the left of its steps down. -/
lemma notMem_squares_down_right_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) : (i, j) ∉ (q.down.right.append r).squares := by
  have hq : (i, j) ∉ q.squares := by grind [→ bounds_of_mem_squares]
  have hr : (i, j) ∉ r.squares := by grind [→ bounds_of_mem_squares]
  simp [squares_append, squares, hq, hr]

/-- Let a path follow `q` to `(i, j + 1)`, go to `(i + 1, j)` in two steps and follow `r`. If it
passes through `(i + 1, j + 1)` instead of `(i, j)`, then its set of `squares`, the unit squares to
the left of its steps down, gains the square with lower left corner `(i, j)`. -/
lemma squares_right_down_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) :
    (q.right.down.append r).squares = insert (i, j) (q.down.right.append r).squares := by
  have h_strip : range (i + 1) ×ˢ {j} = insert (i, j) (range i ×ˢ {j}) := by grind
  simp [squares_append, squares, h_strip]

/-- A path from `(a₀, b₀)` to `(a, b)` has a corner `(i, j)`, where it comes down and leaves to the
right, or ends with a step down, or has no step down (`b = b₀`). -/
lemma exists_corner_or_eq_down_or_eq (p : GridPath a₀ b₀ a b) :
    (∃ (i j : ℕ) (q : GridPath a₀ b₀ i (j + 1)) (r : GridPath (i + 1) j a b),
      p = q.down.right.append r) ∨
    (∃ q : GridPath a₀ b₀ a (b + 1), p = q.down) ∨
    b = b₀ := by
  induction p with
  | nil => exact .inr (.inr rfl)
  | down p _ => exact .inr (.inl ⟨p, rfl⟩)
  | @right a b p ih =>
    obtain ⟨i, j, q, r, rfl⟩ | ⟨q, rfl⟩ | hb := ih
    · exact .inl ⟨i, j, q, r.right, rfl⟩
    · exact .inl ⟨a, b, q, nil, rfl⟩
    · exact .inr (.inr hb)

end GridPath

/-- A path from `(m, 0)` to `(0, m)` by steps up or left, through the two grids. It meets the
diagonal at `(l, l)` with `l = diagonalIndex`. Both halves are recorded as paths from `(0, m)` to
`(l, l)`: `half false` is the part after the diagonal read backwards, in the grid of the `Y`, where
`(a, b)` is `Y^a_b`, and `half true` is the part before the diagonal with the two indices
exchanged, in the grid of the `Ỹ`, where `(a, b)` is `Ỹ^b_a`. -/
structure TwoGridPath (m : ℕ) where
  /-- The index `l` of the node `(l, l)` at which the path meets the diagonal. -/
  diagonalIndex : ℕ
  /-- The halves in the two grids, each recorded as a path from `(0, m)` to the diagonal node. -/
  half : Bool → GridPath 0 m diagonalIndex diagonalIndex

namespace TwoGridPath

variable {m : ℕ} {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}

/-- The first path, through `(0, 0)`: it goes left from `Ỹ^m_0` to `Ỹ^0_0` and up from `Y^0_0` to
`Y^0_m`, so both halves are recorded as going down the first column. -/
def first (m : ℕ) : TwoGridPath m := ⟨0, fun _ : Bool ↦ .column m.zero_le⟩

/-- The last path, through `(m, m)`: it goes up from `Ỹ^m_0` to `Ỹ^m_m` and left from `Y^m_m` to
`Y^0_m`, so both halves are recorded as going along the row `m`. -/
def last (m : ℕ) : TwoGridPath m := ⟨m, fun _ : Bool ↦ .row m m⟩

/-- `Turn Γ (i, j) Γ'`: the path `Γ` reaches `(i, j)` from the right and leaves it upwards, and `Γ'`
arises from `Γ` by replacing the node `(i, j)` by `(i + 1, j + 1)`. -/
inductive Turn : TwoGridPath m → ℕ × ℕ → TwoGridPath m → Prop
  /-- A turn off the diagonal, at a corner `(a, b)` where one half comes down and leaves to the
  right. For `half true` the node has the indices `(b, a)`. -/
  | inner (Γ : TwoGridPath m) (z : Bool) {a b : ℕ} (q : GridPath 0 m a (b + 1))
      (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex)
      (hΓ : Γ.half z = q.down.right.append r) :
      Turn Γ (bif z then (b, a) else (a, b))
        ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩
  /-- A turn on the diagonal: both halves end with a step down. -/
  | diagonal {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
      Turn ⟨j, fun z : Bool ↦ (q z).down⟩ (j, j) ⟨j + 1, fun z : Bool ↦ (q z).right⟩

/-- The unit squares between the first path and `Γ`, each named by its corner with the least
indices: the `(i, j)` with `i, j < Γ.diagonalIndex`, the squares of `Γ.half false`, and the mirror
images in the diagonal of the squares of `Γ.half true`. -/
def squares (Γ : TwoGridPath m) : Finset (ℕ × ℕ) :=
  range Γ.diagonalIndex ×ˢ range Γ.diagonalIndex ∪ (Γ.half false).squares ∪
    (Γ.half true).squares.image Prod.swap

/-- The unit square with least corner `s` lies between the first path, through `(0, 0)`, and the
path `Γ` if and only if both indices of `s` are less than `Γ.diagonalIndex`, or `s` lies to the left
of a step down of `Γ.half false`, or its mirror image `s.swap` lies to the left of a step down of
`Γ.half true`. -/
lemma mem_squares : s ∈ Γ.squares ↔
    (s.1 < Γ.diagonalIndex ∧ s.2 < Γ.diagonalIndex) ∨
    s ∈ (Γ.half false).squares ∨
    s.swap ∈ (Γ.half true).squares := by
  grind [squares]

/-- A path from `(m, 0)` to `(0, m)` meets the diagonal at a node with indices at most `m`. -/
lemma diagonalIndex_le (Γ : TwoGridPath m) : Γ.diagonalIndex ≤ m := (Γ.half false).le_and_le.2

/-- Let `Γ` be a path from `(m, 0)` to `(0, m)` by steps up or left. The set `Γ.squares` of unit
squares between `Γ` and the path `first m` through `(0, 0)`, each named by its corner `(i, j)` with
the least indices, has only members with `i, j < m`. -/
lemma squares_subset (Γ : TwoGridPath m) : Γ.squares ⊆ range m ×ˢ range m := by
  rintro ⟨i, j⟩ hs
  suffices i < m ∧ j < m by simpa
  have hl : Γ.diagonalIndex ≤ m := Γ.diagonalIndex_le
  obtain ⟨hi : i < Γ.diagonalIndex, hj : j < Γ.diagonalIndex⟩ | h_false | h_true :=
    mem_squares.mp hs
  · omega
  · obtain ⟨hi : i < Γ.diagonalIndex, -, hj : j < m⟩ := GridPath.bounds_of_mem_squares h_false
    omega
  · obtain ⟨hj : j < Γ.diagonalIndex, -, hi : i < m⟩ := GridPath.bounds_of_mem_squares h_true
    omega

/-- No unit square lies between the first path, through `(0, 0)`, and itself. -/
lemma squares_first : (first m).squares = ∅ := by
  grind [squares, first, → GridPath.bounds_of_mem_squares]

/-- For the last path `last m`, the one through `(m, m)`, the set `(last m).squares` is exactly the
`(i, j)` with `i, j < m`, that is `range m ×ˢ range m`. -/
lemma squares_last : (last m).squares = range m ×ˢ range m := by
  simp [squares, last, GridPath.squares_row]

/-- Let `Γ` and `Γ'` be paths in `TwoGridPath m` with `Γ.Turn s Γ'`. Then `s ∉ Γ.squares`, and
`Γ'.squares` is `Γ.squares` with `s` inserted. -/
lemma Turn.squares_eq (h_turn : Γ.Turn s Γ') :
    s ∉ Γ.squares ∧ Γ'.squares = insert s Γ.squares := by
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    obtain ⟨-, hb : Γ.diagonalIndex ≤ b⟩ := r.le_and_le
    have h_notMem : (a, b) ∉ (Γ.half z).squares := by
      simpa [hΓ] using GridPath.notMem_squares_down_right_append q r
    have h_notMem_swap (z' : Bool) : (b, a) ∉ (Γ.half z').squares := by
      grind [→ GridPath.bounds_of_mem_squares]
    have h_insert : (q.right.down.append r).squares = insert (a, b) (Γ.half z).squares := by
      simp [hΓ, GridPath.squares_right_down_append]
    constructor
    · cases z <;> simp [mem_squares, hb.not_gt, h_notMem, h_notMem_swap]
    · cases z <;> simp [squares, h_insert]
  | @diagonal j q =>
    have h_notMem (z : Bool) : (j, j) ∉ (q z).down.squares :=
      fun h_mem ↦ lt_irrefl j (GridPath.bounds_of_mem_squares h_mem).1
    have h_block : range (j + 1) ×ˢ range (j + 1) = insert (j, j)
        (range j ×ˢ range j ∪ range j ×ˢ {j} ∪ (range j ×ˢ {j}).image Prod.swap) := by
      rw [image_swap_product]
      grind
    refine ⟨by simp [mem_squares, h_notMem], ?_⟩
    simp only [squares, GridPath.squares, h_block, image_union, insert_union]
    ac_rfl

/-- If a path from `(m, 0)` to `(0, m)` has a turn at the node `s = (i, j)`, then `i, j < m`. -/
lemma Turn.mem_product (h_turn : Γ.Turn s Γ') : s ∈ range m ×ˢ range m := by
  obtain ⟨-, h_eq⟩ := h_turn.squares_eq
  exact Γ'.squares_subset (by simp [h_eq])

/-- Let `Γ'` arise from `Γ`, a path from `(m, 0)` to `(0, m)` by steps up or left, by replacing the
node `(i, j)` by `(i + 1, j + 1)`, where `i < j`. The turn takes place in `Γ.half false`, the part
of `Γ` after the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`, read backwards from `(0, m)`.
This half splits as a path `q` to `(i, j + 1)`, a step down, a step right and a path `r` to the
diagonal. The path `Γ'` has these two steps exchanged, and has the same diagonal node and the same
other half. -/
lemma Turn.exists_corner_of_lt {i j : ℕ} (h_turn : Γ.Turn (i, j) Γ') (hij : i < j) :
    ∃ (q : GridPath 0 m i (j + 1)) (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half false = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half false (q.right.down.append r)⟩ := by
  generalize hs : (i, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    cases z <;> cases hs
    · exact ⟨q, r, hΓ, rfl⟩
    · omega
  | diagonal q => grind

/-- Let `Γ'` arise from `Γ`, a path from `(m, 0)` to `(0, m)` by steps up or left, by replacing the
node `(i, j)` by `(i + 1, j + 1)`, where `j < i`. The turn takes place in `Γ.half true`, the part
of `Γ` from `(m, 0)` to the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`, recorded with the
two indices exchanged, so that the node `(i, j)` appears as `(j, i)`. This half splits as a path
`q` to `(j, i + 1)`, a step down, a step right and a path `r` to the diagonal. The path `Γ'` has
these two steps exchanged, and has the same diagonal node and the same other half. -/
lemma Turn.exists_half_true_eq_of_gt {i j : ℕ} (h_turn : Γ.Turn (i, j) Γ') (hji : j < i) :
    ∃ (q : GridPath 0 m j (i + 1)) (r : GridPath (j + 1) i Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half true = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half true (q.right.down.append r)⟩ := by
  generalize hs : (i, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    cases z <;> cases hs
    · omega
    · exact ⟨q, r, hΓ, rfl⟩
  | diagonal q => grind

/-- A turn at `(j, j)` takes place on the diagonal: both halves reach `(j, j + 1)`, and their last
step, down to `(j, j)`, is replaced by the step right to `(j + 1, j + 1)`. -/
lemma Turn.exists_eq_down_and_eq_right {j : ℕ} (h_turn : Γ.Turn (j, j) Γ') :
    ∃ q : Bool → GridPath 0 m j (j + 1),
      Γ = ⟨j, fun z : Bool ↦ (q z).down⟩ ∧
      Γ' = ⟨j + 1, fun z : Bool ↦ (q z).right⟩ := by
  generalize hs : (j, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    grind
  | diagonal q =>
    cases hs
    exact ⟨q, rfl, rfl⟩

/-- Every path `Γ` from `(m, 0)` to `(0, m)` by steps up or left, other than `last m`, has a
turn. -/
lemma exists_turn (hΓ : Γ ≠ last m) : ∃ (s : ℕ × ℕ) (Γ' : TwoGridPath m), Γ.Turn s Γ' := by
  by_cases h_corner : ∃ (z : Bool) (a b : ℕ) (q : GridPath 0 m a (b + 1))
      (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex), Γ.half z = q.down.right.append r
  · obtain ⟨z, a, b, q, r, h_eq⟩ := h_corner
    exact ⟨_, _, .inner Γ z q r h_eq⟩
  obtain ⟨l, half⟩ := Γ
  obtain rfl | hl := eq_or_ne l m
  · obtain rfl : half = fun _ : Bool ↦ .row l l := funext fun z ↦ (half z).eq_row
    exact absurd rfl hΓ
  -- Without corners, and below the last row, both halves end with a step down.
  have h_down (z : Bool) : ∃ q : GridPath 0 m l (l + 1), half z = q.down := by
    obtain h_has_corner | h_ends_down | h_last_row := (half z).exists_corner_or_eq_down_or_eq
    · exact absurd ⟨z, h_has_corner⟩ h_corner
    · exact h_ends_down
    · exact absurd h_last_row hl
  choose q hq using h_down
  obtain rfl : half = fun z ↦ (q z).down := funext hq
  exact ⟨(l, l), ⟨l + 1, fun z ↦ (q z).right⟩, .diagonal q⟩

/-- Let a property of a path and a finite set of index pairs hold for the last path, through
`(m, m)`, and the empty set. Suppose that for each turn at `s` from `Γ` to `Γ'` and each set `T`
without `s`, it passes from `Γ'` and `T` to `Γ` and `insert s T`. Then it holds for the first path,
through `(0, 0)`, and the set of all `(i, j)` with `i, j < m`. -/
lemma turn_induction {motive : TwoGridPath m → Finset (ℕ × ℕ) → Prop} (h_last : motive (last m) ∅)
    (h_turn : ∀ (Γ : TwoGridPath m) (s : ℕ × ℕ) (Γ' : TwoGridPath m) (T : Finset (ℕ × ℕ)),
      Γ.Turn s Γ' → s ∉ T → motive Γ' T → motive Γ (insert s T)) :
    motive (first m) (range m ×ˢ range m) := by
  -- Induction on the number of squares between `Γ` and the last path.
  suffices h_above_path : ∀ (k : ℕ) (Γ : TwoGridPath m),
      #(range m ×ˢ range m \ Γ.squares) = k → motive Γ (range m ×ˢ range m \ Γ.squares) by
    simpa [squares_first] using h_above_path _ (first m) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Γ hk
    obtain rfl | h_ne := eq_or_ne Γ (last m)
    · simpa [squares_last] using h_last
    obtain ⟨s, Γ', hΓΓ' : Γ.Turn s Γ'⟩ := exists_turn h_ne
    obtain ⟨hs : s ∉ Γ.squares, h_eq : Γ'.squares = insert s Γ.squares⟩ := hΓΓ'.squares_eq
    have h_new : s ∉ range m ×ˢ range m \ Γ'.squares := by simp [h_eq]
    have h_above : range m ×ˢ range m \ Γ.squares =
        insert s (range m ×ˢ range m \ Γ'.squares) := by
      rw [h_eq, sdiff_insert, insert_erase (mem_sdiff.mpr ⟨hΓΓ'.mem_product, hs⟩)]
    rw [h_above] at hk ⊢
    exact h_turn Γ s Γ' _ hΓΓ' h_new (ih _ (by simp [← hk, h_new]) Γ' rfl)

end TwoGridPath

end New

end

end GrhPort8

-- New.Determinant.Chain.Moduli
section GrhPort9

/-!
# Ratios of Hecke values and heights of functions of the twist

This file treats functions of an `m`-fold twist `ϑ` with modulus Q. Here `ϖ` generates the product
of the chosen places, and `D.twistModulus ϑ e` is the modulus `ϖ ^ e Q`, with exponent e at the
chosen places and 1 at the places of Q. It defines the ratios of Hecke values and the absolute
value of a function of the twist up to a constant and a power of the norm of Q. Heights are
stated with `New.HeightLe c y`: the family y, indexed by the ι : ℂ ≅ ℚ̄_l, has height at most c.

## Main definitions and results

* `New.Data.lRatioProd`, `New.Data.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`: for a ramified pair with character ν and
  a twist ξ, the character νξ and its inverse are tame, and their products of `L`-values are
  expressed by the ratios of Hecke values.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.CriticalPair`: an integer 1 ≤ z ≤ t and a character ν of weight −c, z ≤ c ≤ 4b, with
  tame part supported on the chosen places.
-/

noncomputable section

namespace New.Data

open Finset Fintype Exchange Rows Modulus MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

/-- The residue ring of the modulus ϖ^e·Q attached to ϑ, with (ϖ) the product of the chosen places,
has order (∏ N w)^e · ∏_{w ∈ Q} N w, the first product running over the chosen places w. -/
lemma card_residueRing_twistModulus (e : ℕ) (ϑ : D.TameChar) :
    Fintype.card (D.twistModulus ϑ e).ResidueRing =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).q) ^ e * ϑ.normQ := by
  -- the places of `Q` in `D.levelPlaces ϑ` are the elements of `ϑ.Q`
  have h_twist :
      ∏ i : (D.levelPlaces ϑ).TwistIndex, ((D.levelPlaces ϑ).twistPlace i).q = ϑ.normQ :=
    prod_coe_sort ϑ.Q FinPlace.q
  rw [LevelPlaces.card_levelModulus_residueRing, h_twist]
  rfl

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

variable (D) in
/-- The product over `1 ≤ z ≤ s` of the ratios `|L^{MQ}(z, (ν ϑ)⁻¹) / L^M(z, ν⁻¹)|` of Hecke values,
where `L^M` omits the chosen places and their conjugates, and `L^{MQ}` also the places of the
modulus `Q` of `ϑ` and their conjugates. -/
noncomputable def lRatioProd (ν : AutChar D.E) (s : ℕ) (ϑ : D.TameChar) : ℝ :=
  ∏ z ∈ Icc 1 s, ‖(ν * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
    ‖ν⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖

/-- The character `ν` of a pair and its inverse have the same `L`-function away from the chosen
places and their conjugates. -/
lemma CriticalPair.L_inv (p : D.CriticalPair) :
    p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} =
      p.character.L {w : FinPlace D.E | D.IsChosen w} :=
  p.hasWeight.L_inv p.tamePart_eq_one

/-- For the character `ν` of a critical pair and a tame character `ϑ` of modulus `Q`, the character
`ν ϑ` and its inverse have the same `L`-function away from the chosen places, the places of `Q` and
their conjugates. -/
lemma CriticalPair.L_mul_inv (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) := by
  refine (p.hasWeight.mul ϑ.hasWeight).L_inv fun w hw ↦ ?_
  simp [p.tamePart_eq_one w (fun h ↦ hw (.inl h)), ϑ.tamePart_eq_one w (fun h ↦ hw (.inr h))]

lemma lRatioProd_nonneg (ν : AutChar D.E) (s : ℕ) (ϑ : D.TameChar) : 0 ≤ D.lRatioProd ν s ϑ :=
  prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a pair `p = (ν, z)`, the number `lRatioProd` is the product over `1 ≤ i ≤ z` of the ratios
`CriticalPair.ratio` `= |L(i, (ν ϑ)⁻¹)| / |L(i, ν⁻¹)|` of the pairs `p.lowerPoint i = (ν, i)`; the
sign argument of `CriticalPair.ratio` has its default value `1`. -/
lemma CriticalPair.ofReal_lRatioProd (p : D.CriticalPair) (ϑ : D.TameChar) :
    (D.lRatioProd p.character p.z ϑ : ℂ) = ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ := by
  rw [lRatioProd, Complex.ofReal_prod]
  exact prod_congr rfl fun z hz ↦ by simp [CriticalPair.ratio, CriticalPair.lowerPoint,
    mem_Icc.1 hz]

/-- For the character `ν` of a critical pair and a tame character `ϑ` of modulus `Q`, the product
`lRatioProd` of the ratios of Hecke values can be written without inverses, as the product over
`1 ≤ i ≤ s` of `|L^{MQ}(i, ν ϑ) / L^M(i, ν)|`. -/
lemma CriticalPair.lRatioProd_eq_prod_norm_div (p : D.CriticalPair) (s : ℕ) (ϑ : D.TameChar) :
    D.lRatioProd p.character s ϑ =
      ∏ i ∈ Icc 1 s,
        ‖(p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) i /
          p.character.L {w : FinPlace D.E | D.IsChosen w} i‖ := by
  simp only [lRatioProd, p.L_mul_inv ϑ, p.L_inv, norm_div]

/-- For a critical pair `p` (a character `ν = p.character` and an integer `z = p.z`) and a tame
character `ϑ` with places `ϑ.Q`, the number `lValueProd` up to `z` for `(ν ϑ)⁻¹` and the chosen
places together with `ϑ.Q` is a product of three factors. They are `lValueProd` for `ν` and the
chosen places, `ϑ.normQ ^ z ^ 2`, and `D.lRatioProd ν z ϑ ^ 2`, the square of the product of ratios
of Hecke L-values. -/
lemma CriticalPair.lValueProd_mul_inv_eq (p : D.CriticalPair) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        D.lRatioProd p.character p.z ϑ ^ 2 := by
  have h_inv : lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z := by simp [lValueProd, p.L_inv]
  have h_eq :
      (lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z : ℂ) =
        (ϑ.normQ : ℂ) ^ p.z ^ 2 *
          (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
            (D.lRatioProd p.character p.z ϑ : ℂ) ^ 2) := by
    simpa [prod_pow, ← p.ofReal_lRatioProd, h_inv] using p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ
  rw [mul_left_comm, ← mul_assoc] at h_eq
  exact_mod_cast h_eq

/-- At the powers of the trivial twist the product of the ratios of Hecke values is `1`. -/
lemma CriticalPair.lRatioProd_one_pow (p : D.CriticalPair) (n : ℕ) :
    D.lRatioProd p.character p.z ((1 : D.MFoldTwist).pow n) = 1 := by
  refine prod_eq_one fun z hz ↦ ?_
  -- the ratio at the trivial twist is `L / L`, and it is not zero
  have h_ne : p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z ≠ 0 := by
    simpa [CriticalPair.ratio, CriticalPair.lowerPoint, mem_Icc.1 hz, TameChar.pow,
      toAutChar_one_and_toTwist_one_and_Q_one]
      using (p.lowerPoint z).ratio_ne_zero ((1 : D.MFoldTwist).pow n) 1
  simp [TameChar.pow, toAutChar_one_and_toTwist_one_and_Q_one, h_ne]

variable (D c f) in
/-- `c` has absolute value `f` up to a norm power: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²` for all `m`-fold
twists `ϑ`, with `Q` the modulus of `ϑ` and with a real `C` and an integer `k` that do not depend on
`ϑ`. The case `C = 0`, where `c` vanishes for all twists, is allowed. -/
def HasAbsUpToNormPower : Prop :=
  ∃ (C : ℝ) (k : ℤ), ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * (ϑ.normQ : ℝ) ^ k * f ϑ ^ 2

/-- If `c` has absolute value `f` up to a norm power and `c'` has absolute value `f'` up to a norm
power, then `c * c'` has absolute value `f * f'` up to a norm power. -/
lemma HasAbsUpToNormPower.mul (hcf : D.HasAbsUpToNormPower c f)
    (hcf' : D.HasAbsUpToNormPower c' f') : D.HasAbsUpToNormPower (c * c') (f * f') := by
  obtain ⟨C, k, hc⟩ := hcf
  obtain ⟨C', k', hc'⟩ := hcf'
  refine ⟨C * C', k + k', fun ϑ ↦ ?_⟩
  have h_ne : (ϑ.normQ : ℝ) ≠ 0 := by
    simp [prod_eq_zero_iff]
    exact fun x _ ↦ x.ne_bot
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, hc, hc', zpow_add₀ h_ne]
  ring

/-- A function of the twist whose squared norm is a constant times a power of the norm of `𝔪 = ϖᵉ Q`
has absolute value `1` up to a norm power. -/
lemma HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow (e : ℕ) (C : ℝ) (k : ℤ)
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * card (D.twistModulus ϑ e).ResidueRing ^ k) :
    D.HasAbsUpToNormPower c 1 := by
  refine ⟨C * (((∏ i, (D.chosenPlace i).q) ^ e : ℕ) : ℝ) ^ k, k, fun ϑ ↦ ?_⟩
  simp [hc, card_residueRing_twistModulus, mul_zpow, mul_assoc]

lemma HasAbsUpToNormPower.one : D.HasAbsUpToNormPower 1 1 := ⟨1, 0, by simp⟩

lemma HasAbsUpToNormPower.const (a : ℂ) : D.HasAbsUpToNormPower (fun _ : D.MFoldTwist ↦ a) 1 :=
  ⟨‖a‖ ^ 2, 0, by simp⟩

lemma HasAbsUpToNormPower.inv (h : D.HasAbsUpToNormPower c f) : D.HasAbsUpToNormPower c⁻¹ f⁻¹ := by
  obtain ⟨C, k, hc⟩ := h
  exact ⟨C⁻¹, -k, fun ϑ ↦ by simp [hc, zpow_neg, mul_comm, mul_left_comm]⟩

/-- If each `γ a` has absolute value `F a` up to a norm power, then the product of the `γ a` has as
absolute value up to a norm power the product of the `F a`. -/
lemma HasAbsUpToNormPower.prod {A : Type} {s : Finset A} {γ : A → D.MFoldTwist → ℂ}
    {F : A → D.MFoldTwist → ℝ} (h : ∀ a ∈ s, D.HasAbsUpToNormPower (γ a) (F a)) :
    D.HasAbsUpToNormPower (∏ a ∈ s, γ a) (∏ a ∈ s, F a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasAbsUpToNormPower.one
  | cons a s ha ih =>
    simpa only [prod_cons] using
      (h a (mem_cons_self a s)).mul (ih fun b hb ↦ h b (mem_cons_of_mem hb))

/-- Let `c` and `f` be a complex and a real function of the `m`-fold twist `ϑ`, and write
`N(Q) = ϑ.normQ` for the norm of the modulus `Q` of `ϑ`. Suppose `c` has absolute value `f` up to a
norm power, that is `‖c ϑ‖² = C N(Q)ᵏ (f ϑ)²` with `C` and `k` independent of `ϑ`, and that `f ≥ 0`,
`f 1 = 1` and `c 1 ≠ 0` at the trivial twist `1`. Then there is an integer `e` with
`‖c ϑ / c 1‖ = N(Q) ^ (e / 2) * f ϑ` for all `ϑ`. -/
lemma HasAbsUpToNormPower.exists_norm_div_eq {c : D.MFoldTwist → ℂ} {f : D.MFoldTwist → ℝ}
    (h_abs : D.HasAbsUpToNormPower c f) (hf_one : f 1 = 1) (hf : ∀ ϑ : D.MFoldTwist, 0 ≤ f ϑ)
    (hc : c 1 ≠ 0) :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist, ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * f ϑ := by
  obtain ⟨C, k, h_norm⟩ := h_abs
  have hC : ‖c 1‖ ^ 2 = C := by simp [h_norm, hf_one, toAutChar_one_and_toTwist_one_and_Q_one]
  refine ⟨k, fun ϑ ↦ ?_⟩
  have h_sq : ((ϑ.normQ : ℝ) ^ (k / 2 : ℝ)) ^ 2 = (ϑ.normQ : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (by positivity) (hf ϑ)) two_ne_zero).1 ?_
  rw [norm_div, div_pow, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 hc)), h_norm ϑ, mul_pow,
    h_sq, hC]
  ring

/-- Let `p = (ν, z)` be a critical pair, `e ≠ 0`, and `c` a complex function of the `m`-fold twist
`ϑ`. Write `Q` for the modulus of `ϑ` and `𝔪 = ϖᵉ Q`, with `(ϖ)` the product of the chosen places.
Suppose `‖c ϑ‖²` is a constant `C` times `lValueProd` up to `z` for `(ν ϑⁿ)⁻¹` and the places of
`𝔪`. Then `‖c ϑ‖² = C' N(Q)ᵏ (f ϑ)²` with `C'` and `k` independent of `ϑ`, where `f ϑ` is the
product `lRatioProd` of the ratios of Hecke values at `ϑⁿ`. -/
lemma CriticalPair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd {c : D.MFoldTwist → ℂ}
    (p : D.CriticalPair) (e : ℕ) [NeZero e] (n : ℕ) {C : ℝ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 =
      C * lValueProd (D.twistModulus ϑ e).places (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    D.HasAbsUpToNormPower c fun ϑ : D.MFoldTwist ↦ D.lRatioProd p.character p.z (ϑ.pow n) := by
  refine ⟨C * lValueProd {w | D.IsChosen w} p.character p.z, (p.z ^ 2 : ℕ), fun ϑ ↦ ?_⟩
  have h_prod : lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ n)⁻¹ p.z =
      lValueProd {w | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        D.lRatioProd p.character p.z (ϑ.pow n) ^ 2 :=
    p.lValueProd_mul_inv_eq (ϑ.pow n)
  rw [hc, places_twistModulus, h_prod, zpow_natCast]
  ring

variable (D) in
/-- `F` is the product of the ratios of Hecke values of a ramified pair at the `n`-th powers of the
twists, for some `1 ≤ n ≤ m`. -/
def IsRamifiedRatio (F : D.MFoldTwist → ℝ) : Prop :=
  ∃ (p : D.CriticalPair) (n : D.LiftIndex), p.IsRamified ∧
    ∀ ϑ : D.MFoldTwist, F ϑ = D.lRatioProd p.character p.z (ϑ.pow n)

/-- Let `θ ι` be twists with small ratios: their moduli have norm `N ι = (θ ι).normQ` prime to `ℓ`,
and the inverse ratios of L-values of ramified pairs at their powers have height at most the cut-off
`D.x₁`. For `a` in a finite set `s`, let `F a` be a ramified ratio: `F a ϑ` is the product
`lRatioProd` of the ratios of Hecke values of a ramified pair at `ϑⁿ`, for a fixed `1 ≤ n ≤ m`. Then
the family `((N ι) ^ (e / 2) ∏_{a ∈ s} F a (θ ι))⁻¹` has height at most `#s · t · x₁`. -/
theorem HasSmallRatios.heightLe_inv_rpow_mul_prod {A : Type} {s : Finset A}
    {F : A → D.MFoldTwist → ℝ} {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) (hF : ∀ a ∈ s, D.IsRamifiedRatio (F a)) :
    HeightLe (#s * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) * ∏ a ∈ s, F a (θ ι) : ℝ) : ℂ)⁻¹ := by
  -- Each factor is a product of at most `t` ratios, whose inverses have height at most `x₁`.
  have h_factor (a : A) (ha : a ∈ s) :
      HeightLe (D.t * D.x₁) fun ι : PrimePadicIso ↦ ((F a (θ ι) : ℝ) : ℂ)⁻¹ := by
    obtain ⟨p, n, hp, h_eq⟩ := hF a ha
    have h_ratios : HeightLe (∑ _z ∈ Icc 1 p.z, D.x₁)
        (∏ z ∈ Icc 1 p.z,
          fun ι : PrimePadicIso ↦ ((p.lowerPoint z).ratio ((θ ι).powTwist n) 1)⁻¹) :=
      .prod fun z _ ↦ hθ.height_le n (p.lowerPoint z) 1 hp
    refine h_ratios.mono ?_ fun ι ↦ le_of_eq ?_
    · rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      grw [p.z_mem.2]
    · rw [h_eq, p.ofReal_lRatioProd, Finset.prod_apply, prod_inv_distrib]
      rfl
  have h_prod : HeightLe (#s * (D.t * D.x₁))
      (∏ a ∈ s, fun ι : PrimePadicIso ↦ ((F a (θ ι) : ℝ) : ℂ)⁻¹) :=
    (HeightLe.prod h_factor).mono (by simp) fun _ ↦ le_rfl
  -- The norm of the modulus is prime to the prime of `ι`, so its power does not raise the height.
  refine (h_prod.rpow_mul le_rfl hθ.coprime fun _ ↦ -(e / 2)).mono le_rfl fun ι ↦ le_of_eq ?_
  rw [Rat.cast_neg, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv, Finset.prod_apply,
    prod_inv_distrib, ← mul_inv, Complex.ofReal_mul, Complex.ofReal_prod]
  norm_cast

/-- A function `G` of the twist that is a ramified ratio (`IsRamifiedRatio`) is nonnegative at every
`m`-fold twist `ϑ`. -/
lemma IsRamifiedRatio.nonneg {G : D.MFoldTwist → ℝ} (h : D.IsRamifiedRatio G)
    (ϑ : D.MFoldTwist) : 0 ≤ G ϑ := by
  obtain ⟨p, n, -, h_eq⟩ := h
  simpa [h_eq] using lRatioProd_nonneg p.character p.z (ϑ.pow n)

lemma IsRamifiedRatio.apply_one {G : D.MFoldTwist → ℝ} (h : D.IsRamifiedRatio G) : G 1 = 1 := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq, p.lRatioProd_one_pow]

variable (D) in
/-- The pair of the character `ν = (υ ^ (-Δ) χ) ^ n` and the integer `t`. Here
`υ = WeilData.upsilonU1` is the splitting character on the norm-one ideles, `Δ = D.gap`, and
`χ = D.chiM` has weight `0` and tame part `D.chiMLocal`, so `ν` has weight `-n Δ` and tame part
`D.chiMLocal ^ n`. As `D.untwistedLiftChar j = D.chiZero * (υ ^ (-Δ) χ) ^ j`, one has
`ν = D.untwistedLiftChar (i + n) / D.untwistedLiftChar i` for every `i`. -/
noncomputable def quotientPair (n : D.LiftIndex) : D.CriticalPair where
  character := (WeilData.upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ n.val
  negWeight (_ : D.Φ) := n.val * D.gap
  tamePart := D.chiMLocal ^ (n.val : ℤ)
  z := D.t
  hasWeight := by
    convert! ((WeilData.hasWeight_upsilonU1_zpow (-D.gap : ℤ)).mul D.chiM_hasWeight).zpow n.val <;>
      simp
  tamePart_eq_one w hw := by simp_all
  z_mem := ⟨D.nat_le_of_hasLogBound, le_rfl⟩
  le_negWeight _ := (D.nat_le_of_hasLogBound : D.t ≤ D.gap).trans (Nat.le_mul_of_pos_left _ n.2.1)
  negWeight_le _ := by
    grw [(Set.mem_Icc.1 n.2).2]
    exact D.le_of_hasLogBound

lemma quotientPair_character (n : D.LiftIndex) (i : ℕ) :
    (D.quotientPair n).character = D.untwistedLiftChar (i + n) / D.untwistedLiftChar i := by
  simp [quotientPair, untwistedLiftChar, pow_add, ← mul_assoc]

/-- The tame part of `quotientPair n` is nontrivial exactly at the chosen places, since
`1 ≤ n ≤ m`. -/
lemma isRamified_quotientPair (n : D.LiftIndex) : (D.quotientPair n).IsRamified := by
  intro w
  exact D.chiMLocal_zpow_ne_one_iff_isChosen (n.val : ℤ) (by grind [n.2]) (by grind [n.2]) w

variable (D) in
/-- The product of the ratios of Hecke values of the character
`D.untwistedLiftChar j / D.untwistedLiftChar i` at the twist `ϑ ^ (j - i)` (truncated subtraction),
over the points `1 ≤ z ≤ t`. The characters `D.untwistedLiftChar j = D.chiZero * (υ ^ (-D.gap) *
D.chiM) ^ j` of U(1)(𝔸), with `υ = WeilData.upsilonU1`, form a geometric progression. -/
noncomputable def quotientRatio (i j : ℕ) (ϑ : D.MFoldTwist) : ℝ :=
  D.lRatioProd (D.untwistedLiftChar j / D.untwistedLiftChar i) D.t (ϑ.pow (j - i))

lemma quotientRatio_add_eq_lRatioProd (n : D.LiftIndex) (i : ℕ) (ϑ : D.MFoldTwist) :
    D.quotientRatio i (i + n) ϑ =
      D.lRatioProd (D.quotientPair n).character (D.quotientPair n).z (ϑ.pow n) := by
  rw [quotientRatio, Nat.add_sub_cancel_left, quotientPair_character n i]
  rfl

/-- For `i < j ≤ m`, `D.quotientRatio i j` is a ramified ratio (`IsRamifiedRatio`), with
`n = j − i`. It is the product of the ratios of Hecke values of
`D.untwistedLiftChar j / D.untwistedLiftChar i` at the powers ϑ^(j − i). -/
lemma isRamifiedRatio_quotientRatio {i j : ℕ} (hij : i < j) (hj : j ≤ D.m) :
    D.IsRamifiedRatio (D.quotientRatio i j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  exact ⟨D.quotientPair dist, dist, isRamified_quotientPair dist,
    quotientRatio_add_eq_lRatioProd dist i⟩

end Moduli

/-- Let ν be tame for the squarefree modulus 𝔪₀ = ϖQ with weight γ and character χ of O_E/𝔪₀: ν has
weight γ and a tame part (ψ_w) that is non-trivial exactly at the w ∣ 𝔪₀, and χ = ∏_{w ∣ 𝔪₀} ψ_w.
Then χ is primitive: for each a ≠ 0 in O_E/𝔪₀ some χ(1 + ca) is neither 0 nor 1. -/
lemma isPrimitiveMulChar_of_isTameFor {ϑ : D.TameChar} {ν : AutChar D.E}
    {γ : NumberField.InfinitePlace D.E → ℤ} {χ : MulChar (D.twistModulus ϑ 1).ResidueRing ℂ}
    (h_tame : IsTameFor (D.twistModulus ϑ 1) ν γ χ) : IsPrimitiveMulChar χ := by
  -- Some residue of `a` is nonzero, say at `w`, and `ψ w x ≠ 1` for some unit `x`. Choose `c` so
  -- that `1 + c * a` is `x` at `w` and `1` at the other places.
  intro a ha
  obtain ⟨-, ψ, -, hψ, hχ⟩ := h_tame
  obtain ⟨w, hw, ha'⟩ : ∃ᵉ (w : FinPlace D.E) (hw : w ∈ (D.twistModulus ϑ 1).places),
      modulusResidue (D.twistModulus ϑ 1) hw a ≠ 0 := by
    -- The modulus is a product of distinct primes: Chinese remainder theorem, for `a` as a
    -- `1 × 1` matrix.
    by_contra! h_zero
    simpa [← Matrix.ext_iff, ha, h_zero] using
      matrix_eq_iff_map_modulusResidue_eq (x := !![a]) (y := 0) (D.levelPlaces ϑ).apart.injective
        (D.levelPlaces ϑ).ideal_levelModulus_one
  obtain ⟨x, hx⟩ : ∃ x : (ResField w)ˣ, ψ w x ≠ 1 := ne_one_iff.1 ((hψ w).2 hw)
  obtain ⟨b, hb⟩ : ∃ b : NumberField.RingOfIntegers D.E,
      modulusResidue (D.twistModulus ϑ 1) hw (Ideal.Quotient.mk (D.twistModulus ϑ 1).ideal b) =
        (x - 1) / modulusResidue (D.twistModulus ϑ 1) hw a :=
    algebraMap_ResField_surjective w ((x - 1) / modulusResidue (D.twistModulus ϑ 1) hw a)
  -- `c` is `b` times the idempotent that is `1` at `w` and `0` elsewhere.
  let c : (D.twistModulus ϑ 1).ResidueRing :=
    Modulus.reduction (D.twistModulus ϑ 1) ⟨idem {w}, idem_mem_Ô {w}⟩ *
      Ideal.Quotient.mk (D.twistModulus ϑ 1).ideal b
  have h_self : modulusResidue (D.twistModulus ϑ 1) hw (1 + c * a) = x := by simp [c, hb, ha']
  have h_other (v : (D.twistModulus ϑ 1).places) (hv : v ≠ ⟨w, hw⟩) :
      modulusResidue (D.twistModulus ϑ 1) v.2 (1 + c * a) = 1 := by
    have h_ne : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
    simp [c, h_ne]
  have h_apply : χ (1 + c * a) = ψ w x := by
    rw [hχ, charOfTamePart_apply, finprod_eq_single _ (Subtype.mk w hw), h_self]
    intro v hv
    simp [h_other v hv]
  exact ⟨c, by simp [h_apply, apply_eq_zero_iff], by rwa [h_apply]⟩

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `ν ξ` is tame for `𝔪 = ϖᵉ Q` with weight `-negWeight`: its tame part
`ψ = p.tamePart * ξ.tamePart` is non-trivial exactly at the places of `𝔪`, and its character on
`O_E / 𝔪` is `charOfTamePart 𝔪 ψ = ∏_{w ∣ 𝔪} ψ_w`. -/
lemma CriticalPair.isTameFor_mul (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) := by
  exact isTameFor_of_hasWeight ξ (by simpa using p.hasWeight.mul ξ.hasWeight) hp

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `(ν ξ)⁻¹` is tame for `𝔪 = ϖᵉ Q` with weight `negWeight`. -/
lemma CriticalPair.isTameFor_mul_inv (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ := by
  simpa [Pi.neg_def] using (p.isTameFor_mul hp ξ e).inv

/-- For a critical pair `(ν, z)`, a twist `ξ` of modulus `Q`, `e ≠ 0` and a sign, the number
`lValueProd` up to `z` for `(ν ξ) ^ sign` and the places of `𝔪 = ϖᵉ Q` equals the number for `ν` and
the chosen places, times `N(Q) ^ z ^ 2` and the square of the product of the ratios of Hecke
values. -/
lemma CriticalPair.lValueProd_mul_zpow_eq (p : D.CriticalPair) (ξ : D.Twist) (e : ℕ) [NeZero e]
    (sign : ℤˣ) :
    lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
        (ξ.normQ : ℝ) ^ p.z ^ 2 * D.lRatioProd p.character p.z ξ.toTameChar ^ 2 := by
  rw [places_twistModulus, ← p.lValueProd_mul_inv_eq]
  obtain rfl | rfl := Int.units_eq_one_or sign
  · simp only [Units.val_one, zpow_one, lValueProd, p.L_mul_inv]
  · simp

/-- Let `p = (ν, z)` be a ramified critical pair of `D` of weight `-negWeight`, so the tame part of
`ν` is non-trivial exactly at the chosen places. Let `ξ` be a twist, a tame character whose tame
part is non-trivial at each place of its modulus `Q`. Let `𝔪 = ϖᵉ Q` with `e ≠ 0`, where `ϖ` is the
product of the chosen places. Then `ν ξ` and its inverse are tame for `𝔪`: they have weights
`-negWeight` and `negWeight`, tame part non-trivial exactly at the places of `𝔪`, and character
`charOfTamePart` (or its inverse). For both of them, `lValueProd` equals that for `ν` and the chosen
places, times `ξ.normQ ^ z ^ 2` and the square of `lRatioProd`, the product of the ratios of Hecke
values. -/
theorem CriticalPair.isTameFor_mul_and_lValueProd_eq (p : D.CriticalPair) (hp : p.IsRamified)
    (ξ : D.Twist) (e : ℕ) [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) ∧
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ ∧
    ∀ sign : ℤˣ,
      lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z
        =
        lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
          (ξ.normQ : ℝ) ^ p.z ^ 2 * D.lRatioProd p.character p.z ξ.toTameChar ^ 2 :=
  ⟨p.isTameFor_mul hp ξ e, p.isTameFor_mul_inv hp ξ e, p.lValueProd_mul_zpow_eq ξ e⟩

/-- For a ramified critical pair `(ν, z)`, `1 ≤ n ≤ m` and `e ≠ 0`, the character `(ν ϑⁿ)⁻¹` is tame
for the modulus `twistModulus ϑ e = ϖᵉ Q` ((ϖ) the product of the chosen places, Q the modulus of
ϑ), with weight `negWeight`. -/
lemma CriticalPair.isTameFor_inv_mul_pow (p : D.CriticalPair) (hp : p.IsRamified) (e : ℕ) [NeZero e]
    (n : D.LiftIndex) (ϑ : D.MFoldTwist) :
    IsTameFor (D.twistModulus ϑ e) (p.character * ϑ.toAutChar ^ n.val)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ϑ e) (p.tamePart * ϑ.tamePart ^ n.val))⁻¹ := by
  obtain ⟨-, h_inv, -⟩ := p.isTameFor_mul_and_lValueProd_eq hp (ϑ.powTwist n) e
  exact h_inv

end New.Data

end

end GrhPort9

-- New.Determinant.Chain.SquareLaw
section GrhPort10

/-!
# The finite square law for theta lifts: special data, matched functions and Fourier form

This is linear algebra over a finite ring `R` with a multiplicative character `χ`, behind the
commuting squares of theta lifts. A square law relates a function `L` on `a × n` matrices to a
function `L'` on `n × b` matrices. The rule for a square is the law written out for the weights `p`
and `nextDatum p`, and a second identity follows by applying the rule to a Fourier transform.

## Main definitions and results

* `New.Exchange.SquareLaw`: `L` and `L'` transform by `χ ∘ det`, and `∑ Ψ L' = c ∑ Φ L` for all
  matched functions `Φ`, `Ψ`.
* `New.Exchange.pointDatum`, `New.Exchange.nextDatum`: the point datum, which is the indicator
  function of the matrix `(1; 0)`, and the datum built from a function `p` on `n × a` matrices,
  which has the value `p (-η)`, divided by the number of blocks `s`, at `(η s; 0 1)`.
* `New.Exchange.SquareLaw.sum_eq_nextDatum`: the square law for `p` and `nextDatum p`.
* `New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`: for primitive characters and
  the shapes `n = N`, `a = N ⊕ T`, `b = T`, an identity of the same kind between the Fourier
  transforms of the weights, with a constant of known modulus in place of the group orders.

Notions from other files:
* `New.firstCols e k`, `New.invLastRows e k`: for `k` invertible and indices split by
  `e : b ⊕ a ≃ n`, the columns `b` of `k` and the rows `a` of `k⁻¹`.
* `New.AreMatched ⊤ e χ Φ Ψ`: `Φ` vanishes off the matrices `invLastRows e k`, `Ψ` vanishes off the
  matrices `firstCols e k`, and `Φ (invLastRows e k) = χ (det k) Ψ (firstCols e k)` for all `k`.
* `New.inclMatrix R u`: for a map `u : m → n` of index sets, the `n × m` matrix whose `j`-th column
  is the standard basis vector of index `u j`.
* `New.Exchange.matrixFourier ψ f`: the function `ρ ↦ ∑ v, f v * ψ (tr (ρ v))`.
* `New.Exchange.IsPrimitiveMulChar χ`: for every `a ≠ 0` some `χ (1 + c * a)` is neither `0` nor
  `1`.

## Relation to the literature

See `New.Determinant.Exchange.OneSquare` and `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section SquareLaw

open Matrix Finset Fintype Equiv Function MulChar

namespace New.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

/-! ### The square law and the data -/

/-- The square law with constant `c` for a function `L` on `a × n` matrices and a function `L'` on
`n × b` matrices over the finite ring `R`, the indices being split by `σ : b ⊕ a ≃ n`: both
functions transform by `χ ∘ det`, and `∑ Ψ L' = c ∑ Φ L` for all matched functions `Φ`, `Ψ` in the
sense of `New.AreMatched`. In the application `L x` and `L' y` are values of the two composites of
theta lifts around a commuting square. -/
structure SquareLaw [CommRing R] (χ : MulChar R ℂ) (σ : b ⊕ a ≃ n) (c : ℂ) (L : Matrix a n R → ℂ)
    (L' : Matrix n b R → ℂ) where
  /-- `L` transforms by `χ ∘ det` under left multiplication by invertible matrices. -/
  left_mul (k : GL a R) (x : Matrix a n R) : L (k.val * x) = χ k.val.det * L x
  /-- `L'` transforms by `χ ∘ det` under right multiplication by invertible matrices. -/
  right_mul (k : GL b R) (y : Matrix n b R) : L' (y * k.val) = χ k.val.det * L' y
  /-- For matched functions `Φ`, `Ψ` the sum of `Ψ L'` is `c` times the sum of `Φ L`. -/
  sum_eq_of_areMatched (Φ : Matrix a n R → ℂ) (Ψ : Matrix n b R → ℂ) :
      AreMatched ⊤ σ χ Φ Ψ → ∑ y : Matrix n b R, Ψ y * L' y = c * ∑ x : Matrix a n R, Φ x * L x

variable (R) in
/-- The point datum: the indicator function of the inclusion matrix `(1; 0)` among the
`(a ⊕ b) × a` matrices. -/
abbrev pointDatum [CommRing R] [DecidableEq R] :
    Matrix (a ⊕ b) a R → ℂ := Pi.single (inclMatrix R Sum.inl) 1

/-- The datum built from a function `p` on `n × a` matrices. It is a function on
`(n ⊕ b) × (a ⊕ b)` matrices. At a block matrix `(η s; 0 1)`, with `η` of size `n × a` and `s` any
`n × b` matrix, its value is `p (-η)` divided by the number of all `n × b` matrices over `R`; it
vanishes at all other matrices. -/
def nextDatum [CommRing R] [DecidableEq R]
    (p : Matrix n a R → ℂ) (y : Matrix (n ⊕ b) (a ⊕ b) R) : ℂ :=
  if y.toBlocks₂₂ = 1 ∧ y.toBlocks₂₁ = 0 then p (-y.toBlocks₁₁) / Fintype.card (Matrix n b R) else 0

/-- The order of the basis of `n ⊕ a ⊕ b` that puts the block `a` first. -/
def swapFirstTwo : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b :=
  (sumAssoc a n b).symm.trans (((sumComm a n).sumCongr (Equiv.refl b)).trans (sumAssoc n a b))

/-- A sum over matrices with rows `N ⊕ n` is a double sum over the two blocks of rows. -/
lemma sum_eq_sum_fromRows (f : Matrix (N ⊕ n) a R → ℂ) :
    ∑ w : Matrix (N ⊕ n) a R, f w = ∑ y : Matrix N a R, ∑ z : Matrix n a R, f (fromRows y z) := by
  have h_bij : Bijective fun w : Matrix N a R × Matrix n a R ↦ fromRows w.1 w.2 :=
    ⟨fromRows_inj.uncurry, fun w ↦ ⟨(w.toRows₁, w.toRows₂), w.fromRows_toRows⟩⟩
  exact (h_bij.sum_comp f).symm.trans (sum_prod_type _)

/-- A sum over matrices with columns `N ⊕ n` is a double sum over the two blocks of columns. -/
lemma sum_eq_sum_fromCols (f : Matrix a (N ⊕ n) R → ℂ) :
    ∑ w : Matrix a (N ⊕ n) R, f w = ∑ z : Matrix a n R, ∑ y : Matrix a N R, f (fromCols y z) := by
  have h_bij : Bijective fun w : Matrix a N R × Matrix a n R ↦ fromCols w.1 w.2 :=
    ⟨fromCols_inj.uncurry, fun w ↦ ⟨(w.toCols₁, w.toCols₂), w.fromCols_toCols⟩⟩
  exact (h_bij.sum_comp f).symm.trans (sum_prod_type_right _)

/-- A sum over `(N ⊕ n) × (a ⊕ b)` matrices is a fourfold sum over the blocks. -/
lemma sum_eq_sum_fromBlocks (f : Matrix (N ⊕ n) (a ⊕ b) R → ℂ) :
    ∑ w : Matrix (N ⊕ n) (a ⊕ b) R, f w =
      ∑ B : Matrix N b R, ∑ A : Matrix N a R, ∑ D : Matrix n b R, ∑ C : Matrix n a R,
        f (fromBlocks A B C D) := by
  simp only [sum_eq_sum_fromRows f, sum_eq_sum_fromCols, fromRows_fromCols_eq_fromBlocks]

variable [CommRing R]

omit [Fintype R] [Fintype a] [Fintype b] in
/-- The matrix of the inclusion of `a` in `a ⊕ b` is `(1; 0)`. -/
lemma inclMatrix_inl : inclMatrix R Sum.inl = fromRows 1 (0 : Matrix b a R) := by
  ext (i | i) j <;> simp [inclMatrix, Matrix.one_apply]

/-- A sum of `F` weighted by `nextDatum p` is the sum of `F (η s; 0 1)` over all `n × a` matrices
`η` and all `n × b` matrices `s`, weighted by `p (-η)` divided by the number of `n × b` matrices. -/
lemma sum_nextDatum_mul [DecidableEq R] (p : Matrix n a R → ℂ) (F : Matrix (n ⊕ b) (a ⊕ b) R → ℂ) :
    ∑ x : Matrix (n ⊕ b) (a ⊕ b) R, nextDatum p x * F x =
      ∑ s : Matrix n b R, ∑ η : Matrix n a R,
        p (-η) / Fintype.card (Matrix n b R) * F (fromBlocks η s 0 1) := by
  have h_blocks (η : Matrix n a R) (s : Matrix n b R) (C : Matrix b a R) (D : Matrix b b R) :
      nextDatum p (fromBlocks η s C D) =
        if C = 0 then if D = 1 then p (-η) / Fintype.card (Matrix n b R) else 0 else 0 := by
    simp [nextDatum, ite_and, and_comm]
  simp [sum_eq_sum_fromBlocks, h_blocks]

omit [DecidableEq a] in
/-- Complex conjugation commutes with `nextDatum`. -/
lemma star_nextDatum [DecidableEq R] (p : Matrix n a R → ℂ) :
    star (nextDatum (b := b) p) = nextDatum (star p) :=
  funext fun y ↦ by simp [nextDatum, apply_ite star]

/-- If `f g = χ (det g) v` for all invertible `g`, the sum of `χ⁻¹ (det u) f u` over all square
matrices `u` is `v` times the order of the general linear group. -/
lemma sum_inv_det_mul_eq_card_mul [DecidableEq R] (χ : MulChar R ℂ) {f : Matrix a a R → ℂ} {v : ℂ}
    (hf : ∀ g : GL a R, f g.val = χ g.val.det * v) :
    ∑ u : Matrix a a R, χ⁻¹ u.det * f u = Fintype.card (GL a R) * v := by
  have h_ne (g : GL a R) : χ g.val.det ≠ 0 := ((isUnits_det_units g).map χ).ne_zero
  calc _ = ∑ g : GL a R, χ⁻¹ g.val.det * f g.val := by
        refine (sum_of_injective _ Units.val_injective _ _ (fun u hu ↦ ?_) fun _ ↦ rfl).symm
        rw [χ⁻¹.map_nonunit (mt u.isUnit_iff_isUnit_det.2 hu), zero_mul]
    _ = ∑ _g : GL a R, v := by simp only [hf, inv_apply_eq_inv', inv_mul_cancel_left₀ (h_ne _)]
    _ = _ := by simp

/-! ### Consequences of the square law -/

/-- The square law at a point. The hypothesis `hL` says that `L (k x) = χ (det k) L x` and
`L' (y k) = χ (det k) L' y` for invertible `k`, and that `∑ Ψ L' = c ∑ Φ L` for all matched `Φ`,
`Ψ`: they vanish off the rows `a` of `γ⁻¹`, resp. the columns `b` of `γ`, for invertible `γ`, and
there `Φ` is `χ (det γ)` times `Ψ`. Then for an `a × b` matrix `w`, the value of `L'` at `(1; -w)`
times `#GL b R` is `c` times the value of `L` at `(w 1)` times `#GL a R`; the index set `b ⊕ a` of
these two block matrices is identified with `n` by `σ`. -/
lemma SquareLaw.card_mul_apply_fromRows_eq [DecidableEq R] {χ : MulChar R ℂ} {σ : b ⊕ a ≃ n} {c : ℂ}
    {L : Matrix a n R → ℂ} {L' : Matrix n b R → ℂ} (hL : SquareLaw χ σ c L L') (w : Matrix a b R) :
    Fintype.card (GL b R) * L' ((fromRows 1 (-w)).submatrix σ.symm id) =
      c * (Fintype.card (GL a R) * L ((fromCols w 1).submatrix id σ.symm)) := by
  -- Apply the law to the matched functions `χ⁻¹(det x₂) δ(x₂⁻¹ x₁)` and `χ⁻¹(det y₁) δ(-y₂ y₁⁻¹)`,
  -- with `δ` the indicator function of `w`, and evaluate the two sums.
  let δ : Matrix a b R → ℂ := Pi.single w 1
  let rows (y₁ : Matrix b b R) (y₂ : Matrix a b R) : ℂ := L' ((fromRows y₁ y₂).submatrix σ.symm id)
  let cols (x₁ : Matrix a b R) (x₂ : Matrix a a R) : ℂ := L ((fromCols x₁ x₂).submatrix id σ.symm)
  have h_sums : ∑ y₁ : Matrix b b R, χ⁻¹ y₁.det * ∑ y₂, δ (-(y₂ * y₁⁻¹)) * rows y₁ y₂ =
      c * ∑ x₂ : Matrix a a R, χ⁻¹ x₂.det * ∑ x₁, δ (x₂⁻¹ * x₁) * cols x₁ x₂ := by
    have h_law := hL.sum_eq_of_areMatched _ _ (Rows.areMatched_block σ χ δ)
    rw [← (reindex σ (.refl b)).sum_comp, sum_eq_sum_fromRows, ← (reindex (.refl a) σ).sum_comp,
      sum_eq_sum_fromCols] at h_law
    simpa [Rows.blockRowDatum, Rows.blockColDatum, ← mul_sum, mul_assoc] using h_law
  have h_rows (g : GL b R) :
      ∑ y₂, δ (-(y₂ * (g.val)⁻¹)) * rows g.val y₂ = χ g.val.det * rows 1 (-w) :=
    calc _ = L' ((fromRows 1 (-w) * g.val).submatrix σ.symm id) := by
          simp [δ, rows, Pi.single_apply, neg_eq_iff_eq_neg, mul_inv_eq_iff_eq_mul_of_invertible]
      _ = _ := hL.right_mul g _
  have h_cols (g : GL a R) : ∑ x₁, δ ((g.val)⁻¹ * x₁) * cols x₁ g.val = χ g.val.det * cols w 1 :=
    calc _ = L ((g.val * fromCols w 1).submatrix id σ.symm) := by
          simp [δ, cols, Pi.single_apply, inv_mul_eq_iff_eq_mul_of_invertible]
      _ = _ := hL.left_mul g _
  rwa [sum_inv_det_mul_eq_card_mul χ h_rows, sum_inv_det_mul_eq_card_mul χ h_cols] at h_sums

/-- Split `n ⊕ a ⊕ b` into `a` and `n ⊕ b` (`swapFirstTwo`). Let `L`, `L'` satisfy the square law
with constant `c`: they transform by `χ ∘ det` on the left, resp. right, and `∑ Ψ L' = c ∑ Φ L`
whenever `Φ`, `Ψ` vanish off the rows `n ⊕ b` of `γ⁻¹`, resp. the columns `a` of `γ`, for invertible
`γ`, and there `Φ` is `χ (det γ)` times `Ψ`. Evaluate `L'` at `y` stacked on the inclusion matrix
`(1; 0)` of `a` in `a ⊕ b`, and `L` at the inclusion matrix of `n` in `n ⊕ b` placed left of `x`.
Then `#GL a R` times the sum of `L'` weighted by `p y` is `c` times `#GL (n ⊕ b) R` times the sum of
`L` weighted by `nextDatum p x`. -/
lemma SquareLaw.sum_eq_nextDatum [DecidableEq R] {χ : MulChar R ℂ} {c : ℂ}
    {L : Matrix (n ⊕ b) (n ⊕ a ⊕ b) R → ℂ} {L' : Matrix (n ⊕ a ⊕ b) a R → ℂ}
    (hL : SquareLaw χ (swapFirstTwo : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b) c L L') (p : Matrix n a R → ℂ) :
    Fintype.card (GL a R) * ∑ y : Matrix n a R, p y * L' (fromRows y (inclMatrix R Sum.inl)) =
      c * Fintype.card (GL (n ⊕ b) R) *
        ∑ x : Matrix (n ⊕ b) (a ⊕ b) R, nextDatum p x * L (fromCols (inclMatrix R Sum.inl) x) := by
  -- Take the law at the point `w = (η; 0)`, multiply `(w 1)` on the left by the unipotent matrix
  -- `(1 s; 0 1)`, and sum over `η` with the weights `p (-η)` and average over `s`.
  have h_shear (η : Matrix n a R) (s : Matrix n b R) :
      card (GL a R) * L' (fromRows (-η) (inclMatrix R .inl)) =
        c * (card (GL (n ⊕ b) R) * L (fromCols (inclMatrix R .inl) (fromBlocks η s 0 1))) := by
    let w : Matrix (n ⊕ b) a R := fromRows η 0
    let u : GL (n ⊕ b) R := .mk'' (fromBlocks 1 s 0 1) (by simp)
    have h_rows : fromRows (-η) (inclMatrix R .inl) =
        (fromRows 1 (-w)).submatrix (swapFirstTwo (b := b)).symm id := by
      simp [← ext_iff, w, swapFirstTwo, inclMatrix, Matrix.one_apply]
    have h_cols : fromCols (inclMatrix R .inl) (fromBlocks η s 0 1) =
        u.val * (fromCols w 1).submatrix id swapFirstTwo.symm := by
      simp [← ext_iff, u, w, swapFirstTwo, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    have h_det : u.val.det = 1 := by simp [u]
    rw [h_rows, h_cols, hL.left_mul u, h_det, map_one, one_mul, hL.card_mul_apply_fromRows_eq w]
  rw [← neg_bijective.sum_comp, sum_nextDatum_mul, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun η _ ↦ ?_
  calc _ = ∑ _s : Matrix n b R, p (-η) / card (Matrix n b R) *
          (card (GL a R) * L' (fromRows (-η) (inclMatrix R .inl))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field [Fintype.card_ne_zero]
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ by
          linear_combination p (-η) / card (Matrix n b R) * h_shear η s

/-! ### The matched function of a function, and blocks of invertible matrices -/

/-- The embedding `g ↦ g ⊕ 1` of `GL b R` in `GL n R`, in the order of the basis given by `e`. -/
abbrev blockInlGL (e : b ⊕ a ≃ n) : GL b R →* GL n R :=
  (reindexGL e).toMonoidHom.comp (blockGL (R := R).comp (MonoidHom.inl (GL b R) (GL a R)))

omit [Fintype R] in
lemma blockInlGL_sumEmpty (g : GL b R) : blockInlGL (sumEmpty b Empty) g = g := by
  simp [Units.ext_iff, ← ext_iff]

/-- The function on `a × n` matrices that is `0` off the matrices `invLastRows e γ` (the rows `a`
of `γ⁻¹`) and has the value `χ (det γ) Ψ (firstCols e γ)` at `invLastRows e γ`, for a chosen `γ`.
The choice is immaterial if `Ψ` transforms by `χ⁻¹ ∘ det` on the right. -/
def matchOf (χ : MulChar R ℂ) (e : b ⊕ a ≃ n) (Ψ : Matrix n b R → ℂ) : Matrix a n R → ℂ :=
  extend (invLastRows e) (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ)) 0

variable {χ : MulChar R ℂ} {e : b ⊕ a ≃ n} {Φ Φ' : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ}

omit [Fintype R] in
/-- If the rows `a` of `γ⁻¹` and `γ'⁻¹` agree, then the columns `b` of `γ'` are those of `γ`
multiplied on the right by an invertible `h` with `det γ' = det γ * det h`. -/
lemma exists_firstCols_eq_mul_of_invLastRows_eq {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') :
    ∃ h : GL b R, firstCols e γ' = firstCols e γ * h.val ∧ γ'.val.det = γ.val.det * h.val.det := by
  have h_cols : firstCols e γ * (invFirstRows e γ * firstCols e γ') = firstCols e γ' :=
    firstCols_mul_invFirstRows_mul e γ (by rw [h_eq, invLastRows_mul_firstCols])
  have h_cols' : firstCols e γ' * (invFirstRows e γ' * firstCols e γ) = firstCols e γ :=
    firstCols_mul_invFirstRows_mul e γ' (by rw [← h_eq, invLastRows_mul_firstCols])
  let h : GL b R :=
    { val := invFirstRows e γ * firstCols e γ'
      inv := invFirstRows e γ' * firstCols e γ
      val_inv := by rw [Matrix.mul_assoc, h_cols', invFirstRows_mul_firstCols]
      inv_val := by rw [Matrix.mul_assoc, h_cols, invFirstRows_mul_firstCols] }
  refine ⟨h, h_cols.symm, ?_⟩
  let d : R := ((fromRows (invFirstRows e γ) (invLastRows e γ)).submatrix e.symm id).det
  have h_one : d * γ.val.det = 1 := by
    rw [det_fromRows_invLastRows, invFirstRows_mul_firstCols, det_one]
  have h_mixed : d * γ'.val.det = h.val.det := by simp only [d, h, h_eq, det_fromRows_invLastRows]
  linear_combination γ.val.det * h_mixed - γ'.val.det * h_one

omit [Fintype R] in
/-- If `Ψ` vanishes off the matrices `firstCols e γ` (the columns `b` of an invertible `γ`) and
satisfies `χ (det h) Ψ (y h) = Ψ y` for invertible `b × b` matrices `h`, then `Φ = matchOf χ e Ψ` is
matched with `Ψ`: it vanishes off the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`) and has
there the value `χ (det γ) Ψ (firstCols e γ)`. -/
lemma areMatched_matchOf
    (h_supp : ∀ y : Matrix n b R, Ψ y ≠ 0 → ∃ γ : GL n R, y = firstCols e γ)
    (h_right_mul : ∀ (y : Matrix n b R) (h : GL b R), χ h.val.det * Ψ (y * h.val) = Ψ y) :
    AreMatched ⊤ e χ (matchOf χ e Ψ) Ψ := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun γ _ ↦ ?_⟩
  · by_contra h_off
    exact hx (extend_apply' _ _ x fun ⟨γ, hγ⟩ ↦ h_off ⟨γ, by simp [mem_intGL], hγ.symm⟩)
  · simpa [mem_intGL] using h_supp y hy
  · have h_fact : FactorsThrough (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ))
        (invLastRows e) := fun γ γ' h_eq ↦ by
      obtain ⟨h, h_cols, h_det⟩ := exists_firstCols_eq_mul_of_invLastRows_eq h_eq
      calc _ = χ γ.val.det * (χ h.val.det * Ψ (firstCols e γ * h.val)) := by rw [h_right_mul]
        _ = χ γ'.val.det * Ψ (firstCols e γ') := by rw [h_cols, h_det, map_mul, mul_assoc]
    exact h_fact.extend_apply _ γ

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- If `Φ` and `Φ'` are both matched with `Ψ` (`AreMatched ⊤ e χ`), then `Φ = Φ'`. Both vanish off
the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`), for invertible `γ`. There both take the
value `χ (det γ) * Ψ (firstCols e γ)`. -/
lemma _root_.New.AreMatched.unique [DecidableEq R]
    (hΦ : AreMatched ⊤ e χ Φ Ψ) (hΦ' : AreMatched ⊤ e χ Φ' Ψ) :
    Φ = Φ' := by
  funext x
  by_cases hx : ∃ γ ∈ intGL n ⊤, x = invLastRows e γ
  · obtain ⟨γ, hγ, rfl⟩ := hx
    rw [hΦ.apply_eq γ hγ, hΦ'.apply_eq γ hγ]
  · rw [of_not_not (mt (hΦ.supp_left x) hx), of_not_not (mt (hΦ'.supp_left x) hx)]

omit [Fintype R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Let `e : b ⊕ a ≃ n` split the index set `n` into `b` and `a`, let `Φ` be a function on `a × n`
matrices and `Ψ` one on `n × b` matrices over `R`, and let `g` be invertible. Suppose that they are
matched over all of `R` (the `⊤`): they vanish off the rows `a` of `γ⁻¹`, resp. the columns `b` of
`γ`, for invertible `γ`, and there `Φ` is `χ (det γ)` times `Ψ`. Then `x ↦ c χ (det g) Φ (x g)` and
`y ↦ c Ψ (g⁻¹ y)` are matched functions. -/
lemma _root_.New.AreMatched.translate
    (h_matched : AreMatched (⊤ : Subring R) e χ Φ Ψ) (c : ℂ) (g : GL n R) :
    AreMatched (⊤ : Subring R) e χ (fun x : Matrix a n R ↦ c * χ g.val.det * Φ (x * g.val))
      fun y : Matrix n b R ↦ c * Ψ (g⁻¹.val * y) := by
  have h_rows (k γ : GL n R) : invLastRows e γ * k.val = invLastRows e (k⁻¹ * γ) := by
    simp [← ext_iff, Matrix.mul_apply]
  have h_cols (k γ : GL n R) : k.val * firstCols e γ = firstCols e (k * γ) := by
    simp [← ext_iff, Matrix.mul_apply]
  have h_mem_top (γ : GL n R) : γ ∈ intGL n (⊤ : Subring R) := by simp [mem_intGL]
  refine ⟨fun x h_ne ↦ ?_, fun y h_ne ↦ ?_, fun γ _ ↦ ?_⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_left (x * g.val) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simpa [← hγ] using h_rows g⁻¹ γ⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_right (g⁻¹.val * y) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simp [← h_cols, ← hγ]⟩
  · have h_det : γ.val.det = g.val.det * (g⁻¹ * γ).val.det := by simp [← det_mul]
    rw [h_rows, h_cols, h_matched.apply_eq _ (h_mem_top _), h_det, map_mul]
    ring

omit [Fintype N] in
/-- Let `k` be invertible. If `firstCols e k` has a left inverse `s` whose columns indexed by an
injection `f` vanish, then the columns indexed by `f` of `invLastRows e k` form a matrix with a left
inverse. -/
lemma hasLeftInv_submatrix_invLastRows (k : GL n R) {s : Matrix b n R}
    (hs : s * firstCols e k = 1) {f : N → n} (hf : Injective f) (h_zero : s.submatrix id f = 0) :
    HasLeftInv ((invLastRows e k).submatrix id f) := by
  -- The square matrix `P` with rows `s`, `invLastRows e k` has determinant inverse to `det k`. In
  -- `P⁻¹ P = 1`, read at the columns `f`, the rows `s` of `P` contribute nothing.
  let P : Matrix n n R := (fromRows s (invLastRows e k)).submatrix e.symm id
  have h_det : P.det * k.val.det = 1 := by rw [det_fromRows_invLastRows, hs, det_one]
  have h_inv : P⁻¹ * P = 1 := nonsing_inv_mul P (.of_mul_eq_one k.val.det h_det)
  have h_entry (t : b) (j : N) : s t (f j) = 0 := ext_iff.2 h_zero t j
  refine ⟨P⁻¹.submatrix f (e ∘ .inr), Matrix.ext fun i j ↦ ?_⟩
  simpa [P, Matrix.mul_apply, ← e.sum_comp, h_entry, Matrix.one_apply, hf.eq_iff]
    using ext_iff.2 h_inv (f i) (f j)

/-- Let `e` split the index set `N ⊕ n` into `b` and `a` and let `k` be invertible. Consider the
columns `b` of `k` (`firstCols e k`) and the rows `a` of `k⁻¹` (`invLastRows e k`). If the rows `N`
of the former have a left inverse, so have the columns `n` of the latter, and likewise with `N` and
`n` exchanged. -/
lemma hasLeftInv_toCols_of_hasLeftInv_toRows (e : b ⊕ a ≃ N ⊕ n) (k : GL (N ⊕ n) R) :
    (HasLeftInv (firstCols e k).toRows₁ → HasLeftInv (invLastRows e k).toCols₂) ∧
    (HasLeftInv (firstCols e k).toRows₂ → HasLeftInv (invLastRows e k).toCols₁) := by
  -- Extend the given left inverse `L` by zero to a left inverse `s` of `firstCols e k`. Stacking
  -- `s` on `invLastRows e k` gives an invertible matrix with a zero block in the rows `s`, so the
  -- columns of `invLastRows e k` under this block have a left inverse
  -- (`hasLeftInv_submatrix_invLastRows`).
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · have h_ext : fromCols L (0 : Matrix b n R) * firstCols e k = 1 := by
      simpa [← ext_iff, Matrix.mul_apply] using hL
    have h_zero : (fromCols L (0 : Matrix b n R)).submatrix id Sum.inr = 0 := toCols₂_fromCols L 0
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inr_injective h_zero
  · have h_ext : fromCols (0 : Matrix b N R) L * firstCols e k = 1 := by
      simpa [← ext_iff, Matrix.mul_apply] using hL
    have h_zero : (fromCols (0 : Matrix b N R) L).submatrix id Sum.inl = 0 := toCols₁_fromCols 0 L
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inl_injective h_zero

omit [Fintype R] in
/-- Let any two elements `r`, `s` of `R` be multiples of `(1 - ε) r + ε s` for some idempotent `ε`
(the hypothesis `hR`), and let `e` split the index set `N ⊕ n` into `b` and `a`. If the rows `N` or
the rows `n` of an `(N ⊕ n) × b` matrix `y` have a left inverse, then `y` is the block
`firstCols e γ` of the columns `b` of an invertible matrix `γ`. -/
lemma exists_eq_firstCols (hR : IsValuationPair (⊤ : Subring R)) (e : b ⊕ a ≃ N ⊕ n)
    {y : Matrix (N ⊕ n) b R} (h_leftInv : HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂) :
    ∃ γ : GL (N ⊕ n) R, y = firstCols e γ := by
  obtain ⟨M, hM⟩ : HasLeftInv y := by
    obtain ⟨M, hM⟩ | ⟨M, hM⟩ := h_leftInv
    · exact ⟨fromCols M 0, by simpa [← ext_iff, Matrix.mul_apply] using hM⟩
    · exact ⟨fromCols 0 M, by simpa [← ext_iff, Matrix.mul_apply] using hM⟩
  have h_prim : IsPrimitiveMatrix ⊤ y := ⟨fun _ _ ↦ trivial, M, fun _ _ ↦ trivial, hM⟩
  simpa [mem_intGL] using (hR.exists_firstCols_iff e).2 h_prim

end New.Exchange

end SquareLaw

/-!
## The square law after Fourier transform

`New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum` is the second of two identities
over a finite ring `R` deduced from the square law `New.Exchange.SquareLaw`. It is the first,
`New.Exchange.SquareLaw.sum_eq_nextDatum`, applied to a Fourier transform
(`New.Exchange.matrixFourier`); the Gauss sum of `χ ∘ det`
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`) gives the constant, through
`New.Exchange.exists_sum_matrixFourier_nextDatum_eq`.
-/

section SquareLawFourier

open Matrix Finset Fintype

namespace New.Exchange

/-- Let `ψ` be a primitive additive character. For a function `p` on `n × a` matrices, `nextDatum p`
is the function on `(n ⊕ b) × (a ⊕ b)` matrices that takes at each `(η s; 0 1)`, with `η` of size
`n × a` and `s` any `n × b` matrix, the value `p (-η)` divided by the number of `n × b` matrices,
and is `0` elsewhere. Its Fourier transform `ρ ↦ ∑ v, nextDatum p v * ψ (tr (ρ v))` takes at a block
matrix `(A B; C D)` the value of the transform of `p` at `-A` times `ψ (tr D)` if `C = 0`, and the
value `0` otherwise. -/
lemma matrixFourier_nextDatum_fromBlocks {R a b n : Type} [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (p : Matrix n a R → ℂ) (A : Matrix a n R)
    (B : Matrix a b R) (C : Matrix b n R) (D : Matrix b b R) :
    matrixFourier ψ (nextDatum p) (fromBlocks A B C D) =
      if C = 0 then matrixFourier ψ p (-A) * ψ D.trace else 0 := by
  have h_trace (η : Matrix n a R) (s : Matrix n b R) :
      (fromBlocks A B C D * fromBlocks η s (0 : Matrix b a R) (1 : Matrix b b R)).trace =
        (A * η).trace + (C * s).trace + D.trace := by
    simp [fromBlocks_multiply, trace, sum_add_distrib, add_assoc]
  have h_neg : ∑ η : Matrix n a R, p (-η) * ψ (A * η).trace = matrixFourier ψ p (-A) :=
    sum_bijective _ neg_bijective _ _ fun η ↦ by simp
  calc _ = ∑ s : Matrix n b R, ∑ η : Matrix n a R, p (-η) / card (Matrix n b R) *
          (ψ (A * η).trace * ψ (C * s).trace * ψ D.trace) := by
        simp only [matrixFourier, sum_nextDatum_mul, h_trace, ψ.map_add_eq_mul]
    _ = (∑ η : Matrix n a R, p (-η) * ψ (A * η).trace) * ψ D.trace *
          ((∑ s : Matrix n b R, ψ (C * s).trace) / card (Matrix n b R)) := by
        simp only [sum_div, mul_sum, sum_mul]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun η _ ↦ by ring
    _ = _ := by simp [h_neg, sum_addChar_trace_mul hψ, ite_div]

/-- Let the additive character `ψ` and the multiplicative character `χ` of the finite ring `R` be
primitive. There is `γ`, with `‖γ‖² = #R ^ (#T (#T + 2 #N))`, such that the following holds for all
`p` and all `L` that transform by `χ ∘ det` on the left. Let `ι = inclMatrix R Sum.inl`, the
`(N ⊕ T) × N` matrix `(1; 0)` with the identity in the rows `N`, and evaluate `L` at `(ι x)`. The
sum weighted by the Fourier transform of the conjugate of `nextDatum p` is `γ` times the sum
weighted by `nextDatum` of the Fourier transform of the conjugate of `p`. -/
lemma exists_sum_matrixFourier_nextDatum_eq {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (N M T : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype T]
    [DecidableEq T] {χ : MulChar R ℂ} {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = card R ^ (card T * (card T + card N * 2)) ∧
      ∀ {L : Matrix (N ⊕ T) (N ⊕ M ⊕ T) R → ℂ} (p : Matrix M N R → ℂ),
        (∀ (k : GL (N ⊕ T) R) (x : Matrix (N ⊕ T) (N ⊕ M ⊕ T) R),
          L (k.val * x) = χ k.val.det * L x) →
        ∑ x : Matrix (N ⊕ T) (M ⊕ T) R,
            matrixFourier ψ (star (nextDatum p)) x * L (fromCols (inclMatrix R Sum.inl) x) =
          γ * ∑ x : Matrix (N ⊕ T) (M ⊕ T) R,
            nextDatum (matrixFourier ψ (star p)) x * L (fromCols (inclMatrix R Sum.inl) x) := by
  -- The first weight spreads over all corner blocks `d` with the factor `ψ (tr d)`, the second
  -- lives on `d = 1`. So `γ` is the Gauss sum `G` of `χ ∘ det` times the number of blocks `s`.
  obtain ⟨G, h_norm, h_fourier⟩ : ∃ G : ℂ, ‖G‖ ^ 2 = (card R : ℝ) ^ card T ^ 2 ∧
      ∀ S : Matrix T T R → ℂ,
        (∀ (g : GL T R) (d : Matrix T T R), S (g.val * d) = χ g.val.det * S d) →
        ∀ y : Matrix T T R, matrixFourier ψ S y = G * χ⁻¹ y.det * S 1 :=
    exists_matrixFourier_eq_mul_inv_det hψ hχ
  refine ⟨G * card (Matrix N T R), ?_, fun {L} p h_left ↦ ?_⟩
  · have h_card : card (Matrix N T R) = card R ^ (card T * card N) := by
      simp [card_congr of.symm, pow_mul]
    rw [norm_mul, mul_pow, h_norm, h_card, Complex.norm_natCast, Nat.cast_pow]
    ring
  set q : Matrix N M R → ℂ := matrixFourier ψ (star p) with hq
  let K (η : Matrix N M R) (s : Matrix N T R) (d : Matrix T T R) : ℂ :=
    L (fromCols (inclMatrix R .inl) (fromBlocks η s 0 d))
  -- Replacing the corner block `d` by `g d` multiplies `K η s d` by `χ (det g)`, so the Fourier
  -- transform of `K η s`, taken at `1`, is `G` times the value at `d = 1`.
  have h_corner (η : Matrix N M R) (s : Matrix N T R) : ∑ d, K η s d * ψ d.trace = G * K η s 1 := by
    have hK (g : GL T R) (d : Matrix T T R) : K η s (g.val * d) = χ g.val.det * K η s d := by
      let u : GL (N ⊕ T) R := blockGL (1, g)
      have h_mul : fromCols (inclMatrix R .inl) (fromBlocks η s 0 (g.val * d)) =
          u.val * fromCols (inclMatrix R .inl) (fromBlocks η s 0 d) := by
        simp [u, inclMatrix_inl, fromBlocks_mul_fromRows, fromBlocks_multiply]
      have h_det : u.val.det = g.val.det := by simp [u]
      simp only [K, h_mul, h_left u, h_det]
    simpa [matrixFourier] using h_fourier (K η s) hK 1
  calc _ = ∑ s : Matrix N T R, ∑ η : Matrix N M R, q (-η) * ∑ d, K η s d * ψ d.trace := by
        rw [star_nextDatum, sum_eq_sum_fromBlocks]
        simp [matrixFourier_nextDatum_fromBlocks hψ, ← hq, K, mul_sum, mul_assoc, mul_comm (L _)]
    _ = G * card (Matrix N T R) * ∑ s, ∑ η, q (-η) / card (Matrix N T R) * K η s 1 := by
        simp only [h_corner, mul_sum]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun η _ ↦ by field [Fintype.card_ne_zero]
    _ = _ := by rw [sum_nextDatum_mul]

/-- Let the additive character `ψ` and the multiplicative character `χ` of the finite ring `R` be
primitive. There is `γ`, with `‖γ‖⁻² = #R ^ (#T (#T + 2 #N))`, such that the following holds for all
`p`, `c`, `L` and `L'`. Split `N ⊕ (N ⊕ T) ⊕ T` into the middle block and the two outer blocks
(`swapFirstTwo`), and assume the square law: `L`, `L'` transform by `χ ∘ det` on the left, resp.
right, and `∑ Ψ L' = c ∑ Φ L` whenever `Φ`, `Ψ` vanish off the outer rows of `k⁻¹`, resp. the middle
columns of `k`, for invertible `k`, and there `Φ` is `χ (det k)` times `Ψ`. Evaluate `L'` at `y`
stacked on the matrix `(1; 0)` of the inclusion of `N ⊕ T` in `(N ⊕ T) ⊕ T`, and `L` at that of the
inclusion of `N` in `N ⊕ T` placed left of `x`. The sum of `L'` weighted by the Fourier transform of
the conjugate of `p` is `γ c` times the sum of `L` weighted by the transform of the conjugate of
`nextDatum p`. -/
lemma SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum {R : Type} [CommRing R] [Fintype R]
    [DecidableEq R]
    (N T : Type) [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] {χ : MulChar R ℂ}
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ,
      -- (a) the modulus of the constant
      ‖γ‖ ^ 2 * card R ^ (card T * (card T + card N * 2)) = 1 ∧
      -- (b) the identity between the two sums
      ∀ {c : ℂ} {L : Matrix (N ⊕ T) (N ⊕ (N ⊕ T) ⊕ T) R → ℂ}
        {L' : Matrix (N ⊕ (N ⊕ T) ⊕ T) (N ⊕ T) R → ℂ} (p : Matrix (N ⊕ T) N R → ℂ),
        SquareLaw χ (swapFirstTwo (a := N ⊕ T) (b := T) (n := N)) c L L' →
        ∑ y : Matrix N (N ⊕ T) R,
            matrixFourier ψ (star p) y * L' (fromRows y (inclMatrix R Sum.inl)) =
          γ * c * ∑ x : Matrix (N ⊕ T) ((N ⊕ T) ⊕ T) R,
            matrixFourier ψ (star (nextDatum p)) x * L (fromCols (inclMatrix R Sum.inl) x) := by
  -- Apply `SquareLaw.sum_eq_nextDatum` to the Fourier transform `q` of `star p`, and pass from
  -- `nextDatum q` to the transform of `star (nextDatum p)`.
  obtain ⟨γ, h_norm, h_transform⟩ := exists_sum_matrixFourier_nextDatum_eq N (N ⊕ T) T hψ hχ
  have h_pos : 0 < ‖γ‖ ^ 2 := lt_of_lt_of_eq (by positivity) h_norm.symm
  have hγ : γ ≠ 0 := by simpa using h_pos.ne'
  refine ⟨γ⁻¹, by simp [← h_norm, hγ], fun {c L L'} p hL ↦ ?_⟩
  let q : Matrix N (N ⊕ T) R → ℂ := matrixFourier ψ (star p)
  -- The two general linear groups in the rule have the same order.
  have h_rule : ∑ y : Matrix N (N ⊕ T) R, q y * L' (fromRows y (inclMatrix R Sum.inl)) =
      c * ∑ x, nextDatum q x * L (fromCols (inclMatrix R Sum.inl) x) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (by linear_combination hL.sum_eq_nextDatum q)
  rw [h_rule, h_transform p hL.left_mul]
  field

end New.Exchange

end SquareLawFourier

end

end GrhPort10
