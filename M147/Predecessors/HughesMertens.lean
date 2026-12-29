module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- VsumDefs
section
/-!
# VsumDefs: the band sum of Mertens

the paper (sha256 306c6a03fb491f70...), line 640:
`P_i = {p : e^{w_i} < p <= e^{c w_i}}`, `V_i = sum_{p in P_i} 1/p = log c + o(1)`.

`Band.Vsum c w` is the goal's binding term with one change: the binder of the filter's
predicate is annotated, `fun p : ℕ =>` where the goal writes `fun p =>`. Nothing else differs.
The goal's term copied character for character does not elaborate in this Mathlib (56a00585):
the ascription `(p : ℝ)` fixes the binder's type to `ℝ`, so the filter expects a `Finset ℝ`
and `p.Prime` is looked up as `Real.Prime` (errors "Application type mismatch ... expected to
have type Finset ℝ" and "Invalid field `Prime`"). With the annotation, `p : ℕ`, the `1` in
`range (_ + 1)` is a natural number, and the summand is the real quotient `(1 : ℝ) / (p : ℝ)`:
the sum of `1 / p` over the natural numbers `p` with `p ≤ ⌊exp (c * w)⌋₊`
(that is, `p ∈ Finset.range (⌊exp (c * w)⌋₊ + 1)`), `p` prime and `exp w < p`.

`Band.VsumPins` holds closed pins on that term. Every file that uses the band sum imports this
file and does not write the band sum again. This file holds definitions and closed
propositions, and no proofs.
-/

namespace Band

/-- The band sum `V = ∑_{e^w < p ≤ e^{c w}} 1/p` (line 640), the goal's binding term with the
binder annotation `p : ℕ`. -/
noncomputable def Vsum (c w : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p

/-- Closed pins on the band sum.
(0) `Vsum c w` is the binding term (with the binder annotation above), for every real `c` and
 `w` (true by `rfl`).
(1) Membership, for every real `c` and `w` (so in particular for `c ≥ 1`, `w ≥ 0`): a natural
 number `p` lies in the Finset iff `p` is prime and `exp w < p ≤ exp (c * w)`. No hypothesis
 on `c` or `w` is needed: `exp (c * w) > 0`, so the natural floor never truncates, and
 `p < ⌊y⌋₊ + 1 ↔ (p : ℝ) ≤ y` for every `y ≥ 0`.
(2) At `c = 2`, `w = log 7 / 2` (so `exp (c * w) = 7`, prime, upper end included, and
 `exp w = √7`) the Finset is exactly `{3, 5, 7}`.
(3) At `c = 2`, `w = log 5` (so `exp w = 5`, prime, lower end excluded, and `exp (c * w) = 25`)
 the Finset is exactly `{7, 11, 13, 17, 19, 23}`.
(4) Non-vacuity at `c = 2`: `Vsum 2 (log 5) ≠ 0`; with the exact values
 `Vsum 2 (log 7 / 2) = 1/3 + 1/5 + 1/7` and
 `Vsum 2 (log 5) = 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23` (real division: the summand
 `(1 : ℝ) / p` is not the natural-number quotient, which would be `0`).
(5) Edge behaviour. `Vsum c w = 0` whenever `c * w ≤ w`: the band `(e^w, e^{cw}]` is empty;
 this covers `c = 1` (every `w`), `w = 0` (every `c`), `c < 1` with `w ≥ 0`, and `c ≥ 1`
 with `w ≤ 0`. `Vsum c w ≥ 0` for every `c`, `w`. For `c < 0` and `w < 0` one has
 `c * w > 0 > w` and the term is the sum over all primes up to `exp (c * w)`, which is not a
 band of the paper's kind: `Vsum (-2) (-(log 7 / 2)) = 1/2 + 1/3 + 1/5 + 1/7`. -/
def VsumPins : Prop :=
  (∀ c w : ℝ, Vsum c w =
      ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p) ∧
  (∀ c w : ℝ, ∀ p : ℕ,
      p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
        p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {3, 5, 7}) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 5 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {7, 11, 13, 17, 19, 23}) ∧
  Vsum 2 (Real.log 5) ≠ 0 ∧
  Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 ∧
  Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 ∧
  (∀ c w : ℝ, c * w ≤ w → Vsum c w = 0) ∧
  (∀ c w : ℝ, 0 ≤ Vsum c w) ∧
  Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7

end Band
end


-- MertensV1
section
/-!
# MertensV1: target V1 of Mertens

the paper (sha256 306c6a03fb491f70...), line 640: `c ≥ 2` is fixed; `w_1 < ... < w_K` are
reals with `w_1 ≥ log f` and `L ≤ f`; `P_i = {p : e^{w_i} < p ≤ e^{c w_i}}` and
`V_i = sum_{p in P_i} 1/p = log c + o(1)`. The top-level audit's composition needs only the lower bound
`v_0 ≤ V_i` for large `w_i`; that is V1.

The band sum is `Band.Vsum` from `VsumDefs` (imported, not written again). This file holds
closed propositions and no proofs.

* `V1Bound` : for every real `c ≥ 2` there are reals `v0 > 0` and `W0` with
 `v0 ≤ Band.Vsum c w` for every real `w ≥ W0`; `v0` and `W0` are chosen after
 `c` and before `w`.
* `V1Controls` : two closed controls showing the conclusion is not automatic: without `W0` it
 fails at `c = 2` (`Vsum 2 0 = 0`), and at `c = 1` it fails for every `W0`
 (`Vsum 1 w = 0` for all `w`).
* `V1` : `Band.VsumPins ∧ V1Controls ∧ V1Bound`. The pins carry V1's non-vacuity pin
 `Band.Vsum 2 (Real.log 5) ≠ 0` (pin (4) of `Band.VsumPins`); V1's hypothesis
 `2 ≤ c` holds at `c = 2`.
-/

namespace MertensV1

/-- V1, the lower bound (line 640, `V_i ≥ v_0` for large `w_i`): for every real `c ≥ 2` there
are reals `v0` and `W0` with `0 < v0` such that `v0 ≤ Band.Vsum c w` for every real `w ≥ W0`. -/
def V1Bound : Prop :=
  ∀ c : ℝ, 2 ≤ c → ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum c w

/-- Controls. (a) Dropping `W0` makes the conclusion false at `c = 2`: `Band.Vsum 2 0 = 0`.
(b) At `c = 1` the conclusion fails for every `v0 > 0` and `W0`: `Band.Vsum 1 w = 0` for all
`w`, the band `(e^w, e^w]` being empty. -/
def V1Controls : Prop :=
  (¬ ∃ v0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, v0 ≤ Band.Vsum 2 w) ∧
  (¬ ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum 1 w)

/-- Target V1 with the band-sum pins and the controls. -/
def V1 : Prop := Band.VsumPins ∧ V1Controls ∧ V1Bound

end MertensV1
end


-- V1Reduce
section
/-!
unit: the controls of the frozen `MertensV1.V1` (node n24) follow from the pins
`Band.VsumPins` (node n5), through pin (5), `c * w ≤ w → Band.Vsum c w = 0`.
-/

namespace MertensV1

/-- The controls follow from the pins. -/
theorem controls_of_pins (h : Band.VsumPins) : V1Controls := by
  obtain ⟨-, -, -, -, -, -, -, hempty, -, -⟩ := h
  refine ⟨?_, ?_⟩
  · rintro ⟨v0, hv0, hall⟩
    have h0 : Band.Vsum 2 0 = 0 := hempty 2 0 (by norm_num)
    have := hall 0
    linarith
  · rintro ⟨v0, W0, hv0, hall⟩
    have h1 : Band.Vsum 1 W0 = 0 := hempty 1 W0 (by norm_num)
    have := hall W0 le_rfl
    linarith

end MertensV1
end


-- V1Cheb
section
/-!
unit prototype, module 1: the Chebyshev difference bound.

For every natural `n ≥ 3794948`, `n * log 2 ≤ θ(4n) - θ(n)`.

Inputs (Mathlib 56a00585): `Chebyshev.theta_ge` (lower bound, constant log 2) at `4n`,
`Chebyshev.theta_le_log4_mul_x` (upper bound, constant log 4 = 2 log 2) at `n`,
and `Real.log_le_rpow_div` with exponent 1/4 to absorb `log(4n+1) + 2√(4n) log(4n)`.
-/

namespace V1Proto

open Real

lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The error terms of `theta_ge (4n)` are at most `n log 2` once `n ≥ 3794948`. -/
lemma err_le (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log (4 * n + 1) + 2 * √(4 * n) * Real.log (4 * n) ≤ n * Real.log 2 := by
  have hn1 : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ 5 * n := by positivity
  -- v = (5n)^(1/4)
  set v : ℝ := (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hx0 _
  have hv4 : v ^ 4 = 5 * (n : ℝ) := Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hlogx : Real.log (5 * n) ≤ 4 * v := by
    have h := Real.log_le_rpow_div hx0 (ε := ((4 : ℕ) : ℝ)⁻¹) (by norm_num)
    have h' : (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ / ((4 : ℕ) : ℝ)⁻¹ = 4 * v := by
      rw [hv, div_inv_eq_mul]
      push_cast
      ring
    linarith
  -- v ≥ 66 since v^4 = 5n ≥ 18974740 > 66^4
  have hv66 : (66 : ℝ) ≤ v := by
    by_contra h
    push Not at h
    have h4 : v ^ 4 < (66 : ℝ) ^ 4 := pow_lt_pow_left₀ h hv0 (by norm_num)
    rw [hv4] at h4
    norm_num at h4
    linarith
  have hlog1 : Real.log (4 * n + 1) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log (4 * n) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog3 : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
  have hsq : √(4 * (n : ℝ)) ≤ v ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    norm_num
    linarith
  have hsq0 : 0 ≤ √(4 * (n : ℝ)) := Real.sqrt_nonneg _
  have hprod : 2 * √(4 * (n : ℝ)) * Real.log (4 * n) ≤ 2 * v ^ 2 * (4 * v) := by
    have := mul_le_mul hsq (hlog2.trans hlogx) hlog3 (by positivity)
    nlinarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hv3 : 0 ≤ v ^ 3 := by positivity
  have hmain : 9 * v ^ 3 ≤ v ^ 4 * Real.log 2 / 5 := by
    have h1 : (66 : ℝ) * 0.6931471803 ≤ v * Real.log 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hv3
    nlinarith
  have hsmall : 4 * v ≤ v ^ 3 := by nlinarith
  have hn' : (n : ℝ) = v ^ 4 / 5 := by rw [hv4]; ring
  have hnl : (n : ℝ) * Real.log 2 = v ^ 4 * Real.log 2 / 5 := by rw [hn']; ring
  linarith [hlog1, hlogx, hprod, hmain, hsmall, hnl]

/-- Chebyshev difference bound: `n log 2 ≤ θ(4n) - θ(n)` for `n ≥ 3794948`. -/
theorem cheb_diff (n : ℕ) (hn : 3794948 ≤ n) :
    (n : ℝ) * Real.log 2 ≤ Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n := by
  have h1 := Chebyshev.theta_ge (4 * n)
  have h2 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
  have h3 := err_le n hn
  rw [log_four_eq] at h2
  push_cast at h1 ⊢
  nlinarith

end V1Proto
end


-- V1Interval
section
/-!
unit prototype, module 2: one interval `(n, 4n]`.

For every natural `n ≥ 3794948`,
 `(log 2 / 4) / log (4n) ≤ ∑_{p prime, n < p ≤ 4n} 1/p`.

Proof: `θ(4n) - θ(n) = ∑_{n<p≤4n} log p ≤ 4n log(4n) ∑_{n<p≤4n} 1/p`, and the left side is
at least `n log 2` by `cheb_diff`.
-/

namespace V1Proto

open Real

/-- `θ(4n) - θ(n)` is the sum of `log p` over the primes in `(n, 4n]`. -/
lemma theta_sub_eq (n : ℕ) :
    Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n =
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 4 * n)]
  ring

/-- Termwise `log p ≤ 4n log(4n) / p` on `(n, 4n]`. -/
lemma sum_log_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p ≤
      (4 * n * Real.log (4 * n)) *
        ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨_, hp4⟩, hprime⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hpn : (p : ℝ) ≤ 4 * n := by exact_mod_cast hp4
  rw [mul_one_div, le_div_iff₀ hp0]
  have hlogp : Real.log p ≤ Real.log (4 * n) := Real.log_le_log hp0 hpn
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  nlinarith

/-- One interval: `(log 2 / 4) / log (4n) ≤ ∑_{p prime, n < p ≤ 4n} 1/p` for `n ≥ 3794948`. -/
theorem interval_recip (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log 2 / 4 / Real.log (4 * n) ≤
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  have h1 := cheb_diff n hn
  rw [theta_sub_eq] at h1
  have h2 := sum_log_le n
  have hn0 : (0 : ℝ) < n := by
    have : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log (4 * n) := Real.log_pos (by linarith [show (3794948 : ℝ) ≤ n by exact_mod_cast hn])
  set S := ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p
  rw [div_div, div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * Real.log 2 ≤ n * (S * (4 * Real.log (4 * n))) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn0

end V1Proto
end


-- V1Chain
section
/-!
unit prototype, module 3: chaining the intervals `(A 4^j, A 4^(j+1)]`, `j < K`.

`S a b` is the sum of `1/p` over the primes `p` with `a < p ≤ b` (local abbreviation for the
proof only; it never appears in a statement that will be frozen).
-/

namespace V1Proto

open Real

/-- Sum of `1/p` over the primes in `(a, b]`. Proof-local. -/
noncomputable def S (a b : ℕ) : ℝ := ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p

lemma S_nonneg (a b : ℕ) : 0 ≤ S a b :=
  Finset.sum_nonneg (fun p _ => by positivity)

lemma S_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b + S b c = S a c := by
  unfold S
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ hab hbc

lemma S_mono_right {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b ≤ S a c := by
  rw [← S_add hab hbc]
  linarith [S_nonneg b c]

lemma S_self (a : ℕ) : S a a = 0 := by
  simp [S]

/-- Chaining: if `A ≥ 3794948` and `log (A 4^K) ≤ L`, then the primes in `(A, A 4^K]`
contribute at least `K (log 2 / 4) / L`. -/
theorem chain (A K : ℕ) (hA : 3794948 ≤ A) (L : ℝ) (hL : Real.log ((A : ℝ) * 4 ^ K) ≤ L) :
    (K : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ K) := by
  have hA1 : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
  have key : ∀ j : ℕ, j ≤ K → (j : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [S_self]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hAj : A ≤ A * 4 ^ j := Nat.le_mul_of_pos_right A (by positivity)
      have hstep := interval_recip (A * 4 ^ j) (le_trans hA hAj)
      have heq : A * 4 ^ (j + 1) = 4 * (A * 4 ^ j) := by ring
      rw [heq, ← S_add hAj (by omega : A * 4 ^ j ≤ 4 * (A * 4 ^ j))]
      -- the new interval's log is at most L
      have hcast : ((A * 4 ^ j : ℕ) : ℝ) = (A : ℝ) * 4 ^ j := by push_cast; ring
      have hpos : (1 : ℝ) < 4 * ((A * 4 ^ j : ℕ) : ℝ) := by
        rw [hcast]
        have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hle : 4 * ((A * 4 ^ j : ℕ) : ℝ) ≤ (A : ℝ) * 4 ^ K := by
        rw [hcast]
        have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) hj
        rw [pow_succ] at this
        nlinarith
      have hlog : Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤ L :=
        (Real.log_le_log (by linarith) hle).trans hL
      have hlogpos : 0 < Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) := Real.log_pos hpos
      have hdiv : Real.log 2 / 4 / L ≤ Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hlogpos hlog
      have hS : Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤
          S (A * 4 ^ j) (4 * (A * 4 ^ j)) := hstep
      push_cast
      linarith
  exact key K le_rfl

end V1Proto
end


-- V1Main
section
/-!
unit prototype (proof module, node n18), module 4: the band and the bound. Retargeted on
unit to import the frozen `MertensV1` (node n24) and prove `MertensV1.V1Bound` directly;
the local draft `V1DraftDefs` is no longer used. No other change to the proof.

For real `c ≥ 2` and `w ≥ 16`, with `A = ⌊e^w⌋₊` and `K = ⌊w / log 4⌋₊`:
* the band Finset is `(Ioc A ⌊e^{cw}⌋₊).filter Prime`;
* `A 4^K ≤ e^{2w} ≤ e^{cw}`, so the band contains `(A, A 4^K]`;
* `chain` with `L = 2w` gives `Vsum c w ≥ K (log 2 / 4) / (2w) ≥ 1/16 - log 2 / (8w) ≥ 1/32`.
So V1 holds with `v0 = 1/32` and `W0 = 16`, uniformly in `c ≥ 2`.
-/

namespace V1Proto

open Real

/-- The binding band Finset is the set of primes in `(⌊e^w⌋₊, ⌊e^{cw}⌋₊]` (any real `c`, `w`). -/
lemma band_eq (c w : ℝ) :
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
      (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
    Nat.floor_lt (Real.exp_pos w).le]
  tauto

lemma exp16 : (3794948 : ℝ) ≤ Real.exp 16 := by
  have h := Real.exp_one_gt_d9
  have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  have : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : (3794948 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
  linarith

/-- V1 at every `c ≥ 2`, explicit constants: for `w ≥ 16`, `1/32 ≤ Vsum c w`. -/
theorem v1_explicit (c : ℝ) (hc : 2 ≤ c) (w : ℝ) (hw : 16 ≤ w) :
    (1 : ℝ) / 32 ≤ Band.Vsum c w := by
  rw [Band.Vsum, band_eq c w]
  set A := ⌊Real.exp w⌋₊ with hAdef
  set B := ⌊Real.exp (c * w)⌋₊ with hBdef
  set K := ⌊w / Real.log 4⌋₊ with hKdef
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hexpw : (3794948 : ℝ) ≤ Real.exp w :=
    exp16.trans (Real.exp_le_exp.mpr hw)
  have hA : 3794948 ≤ A := Nat.le_floor (by exact_mod_cast hexpw)
  have hAreal : (A : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hA1 : (1 : ℝ) ≤ A := by
    have : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) * Real.log 4 ≤ w := by
    have := Nat.floor_le (div_nonneg hw0 hlog4.le)
    rw [← hKdef] at this
    rwa [le_div_iff₀ hlog4] at this
  have hKgt : w / Real.log 4 < K + 1 := by
    have := Nat.lt_floor_add_one (w / Real.log 4)
    rwa [← hKdef] at this
  have h4K : (4 : ℝ) ^ K ≤ Real.exp w := by
    have : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr hKle
  have hprod : (A : ℝ) * 4 ^ K ≤ Real.exp (2 * w) := by
    calc (A : ℝ) * 4 ^ K ≤ Real.exp w * Real.exp w :=
          mul_le_mul hAreal h4K (by positivity) (Real.exp_pos w).le
      _ = Real.exp (2 * w) := by rw [← Real.exp_add]; ring_nf
  have hprodc : (A : ℝ) * 4 ^ K ≤ Real.exp (c * w) :=
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnat : A * 4 ^ K ≤ B := Nat.le_floor (by push_cast; exact hprodc)
  have hlogL : Real.log ((A : ℝ) * 4 ^ K) ≤ 2 * w := by
    calc Real.log ((A : ℝ) * 4 ^ K) ≤ Real.log (Real.exp (2 * w)) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * w := Real.log_exp _
  have hchain := chain A K hA (2 * w) hlogL
  have hmono : S A (A * 4 ^ K) ≤ S A B :=
    S_mono_right (Nat.le_mul_of_pos_right A (by positivity)) hnat
  -- arithmetic: K (log 2 / 4) / (2w) ≥ 1/32
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
  -- from hKgt: w < (K + 1) * log 4 = 2 (K + 1) log 2
  have hK2 : w < (K + 1) * (2 * Real.log 2) := by
    rw [div_lt_iff₀ hlog4, hl4] at hKgt
    linarith
  have hfinal : (1 : ℝ) / 32 ≤ (K : ℝ) * (Real.log 2 / 4 / (2 * w)) := by
    have hw' : 0 < w := by linarith
    rw [show (K : ℝ) * (Real.log 2 / 4 / (2 * w)) = (K * Real.log 2) / (8 * w) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    -- 8w/32 = w/4 ≤ K log 2, from w < 2 (K+1) log 2 and w ≥ 16 > 4 log 2
    nlinarith
  show (1 : ℝ) / 32 ≤ S A B
  linarith

/-- The frozen bound `MertensV1.V1Bound` (node n24), with `v0 = 1/32` and `W0 = 16`. -/
theorem v1 : MertensV1.V1Bound := by
  intro c hc
  exact ⟨1 / 32, 16, by norm_num, fun w hw => v1_explicit c hc w hw⟩

end V1Proto
end


-- V1Root
section
/-!
unit: the frozen `MertensV1.V1` (node n24) from the frozen `Band.VsumPins` (node n5).
`MertensV1.V1 = Band.VsumPins ∧ V1Controls ∧ V1Bound`: the pins are the hypothesis, the controls
follow from the pins (V1Reduce), and the bound is n18's proof retargeted to `V1Bound` (V1Main).
-/

namespace MertensV1

theorem v1_root (h : Band.VsumPins) : MertensV1.V1 :=
  ⟨h, controls_of_pins h, V1Proto.v1⟩

end MertensV1
end


-- VsumPinsProof
section
namespace Band

theorem mem_band (c w : ℝ) (p : ℕ) :
    p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
      p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

theorem pin2 : ∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {3, 5, 7} := by
  rintro c w rfl rfl
  have h7 : Real.exp (2 * (Real.log 7 / 2)) = 7 := by
    rw [show (2 : ℝ) * (Real.log 7 / 2) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have he2 : Real.exp (Real.log 7 / 2) * Real.exp (Real.log 7 / 2) = 7 := by
    rw [← Real.exp_add, show Real.log 7 / 2 + Real.log 7 / 2 = Real.log 7 by ring,
      Real.exp_log (by norm_num)]
  have hepos : 0 < Real.exp (Real.log 7 / 2) := Real.exp_pos _
  have hlo : (2 : ℝ) < Real.exp (Real.log 7 / 2) := by nlinarith
  have hhi : Real.exp (Real.log 7 / 2) < 3 := by nlinarith
  ext p
  rw [mem_band, h7]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp7 : p ≤ 7 := by exact_mod_cast h2
    have hp3 : 3 ≤ p := by
      by_contra h
      push Not at h
      have : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp h
      linarith
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pin3 : ∀ c w : ℝ, c = 2 → w = Real.log 5 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {7, 11, 13, 17, 19, 23} := by
  rintro c w rfl rfl
  have h5 : Real.exp (Real.log 5) = 5 := Real.exp_log (by norm_num)
  have h25 : Real.exp (2 * Real.log 5) = 25 := by
    rw [two_mul, Real.exp_add, h5]; norm_num
  ext p
  rw [mem_band, h5, h25]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp25 : p ≤ 25 := by exact_mod_cast h2
    have hp5 : 5 < p := by exact_mod_cast h1
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem val_log7 : Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 := by
  rw [Vsum, pin2 2 (Real.log 7 / 2) rfl rfl]
  simp
  norm_num

theorem val_log5 :
    Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 := by
  rw [Vsum, pin3 2 (Real.log 5) rfl rfl]
  simp
  norm_num

theorem nonvac : Vsum 2 (Real.log 5) ≠ 0 := by
  rw [val_log5]; norm_num

theorem empty_band (c w : ℝ) (h : c * w ≤ w) : Vsum c w = 0 := by
  rw [Vsum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_band] at hp
  obtain ⟨_, h1, h2⟩ := hp
  have : Real.exp (c * w) ≤ Real.exp w := Real.exp_le_exp.mpr h
  exfalso
  linarith

theorem nonneg (c w : ℝ) : 0 ≤ Vsum c w :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem val_neg : Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 := by
  have h7 : Real.exp ((-2) * (-(Real.log 7 / 2))) = 7 := by
    rw [show (-2 : ℝ) * (-(Real.log 7 / 2)) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have hlt : Real.exp (-(Real.log 7 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 7)
    linarith
  have hset : (Finset.range (⌊Real.exp ((-2) * (-(Real.log 7 / 2)))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (-(Real.log 7 / 2)) < (p : ℝ)) = {2, 3, 5, 7} := by
    ext p
    rw [mem_band, h7]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hp7 : p ≤ 7 := by exact_mod_cast h2
      interval_cases p <;> revert hp <;> norm_num
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
  rw [Vsum, hset]
  simp
  norm_num

theorem vsumPins : VsumPins :=
  ⟨fun _ _ => rfl, mem_band, pin2, pin3, nonvac, val_log7, val_log5, empty_band, nonneg, val_neg⟩

end Band
end


-- MertensCoreDefs
section
noncomputable section

namespace MertensV3

/-- Logarithmically weighted primes, with the upper endpoint included. -/
def primeLogSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)

/-- Logarithmically weighted prime powers, using Mathlib's von Mangoldt function. -/
def primePowerLogSum (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)

/-- Closed normalization and edge pins. These are conclusions, never assumptions. -/
def CorePins : Prop :=
  (∀ x : ℝ, primeLogSum x =
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) ∧
  (∀ x : ℝ, primePowerLogSum x =
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
  Real.log (0 : ℝ) = 0 ∧
  Real.log (1 : ℝ) = 0 ∧
  (1 : ℝ) / 0 = 0 ∧
  ⌊(0 : ℝ)⌋₊ = 0 ∧
  ⌊(1 : ℝ)⌋₊ = 1 ∧
  (∀ x : ℝ, x ≤ 0 → ⌊x⌋₊ = 0) ∧
  (∀ x : ℝ, x < 2 → primeLogSum x = 0 ∧ primePowerLogSum x = 0) ∧
  ArithmeticFunction.vonMangoldt 0 = 0 ∧
  ArithmeticFunction.vonMangoldt 1 = 0 ∧
  ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 4 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 6 = 0 ∧
  primeLogSum 2 = Real.log 2 / 2 ∧
  primePowerLogSum 2 = Real.log 2 / 2 ∧
  primeLogSum 4 = Real.log 2 / 2 + Real.log 3 / 3 ∧
  primePowerLogSum 4 = 3 * Real.log 2 / 4 + Real.log 3 / 3 ∧
  Real.log (Nat.factorial 0 : ℝ) = 0 ∧
  Real.log (Nat.factorial 0 : ℝ) / (0 : ℝ) = 0

end MertensV3
end


-- MertensV3
section
namespace MertensV3

/-- The stage's binding V3 target, with both sets of closed semantic pins. -/
def V3 : Prop :=
  Band.VsumPins ∧ CorePins ∧
  ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps →
    ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ eps

end MertensV3
end


-- MertensFirstDefs
section
namespace MertensV3

/-- Mertens' first theorem in the real-variable form used for the bands. -/
def First : Prop :=
  CorePins ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |primeLogSum x - Real.log x| ≤ C

end MertensV3
end


-- MertensV3TransferDefs
section
namespace MertensV3

/-- Mertens' first theorem implies a band estimate uniform in c >= 1. -/
def PartialSummation : Prop :=
  Band.VsumPins ∧ CorePins ∧
  (First → ∃ C : ℝ, 0 ≤ C ∧
    ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ C / w)

end MertensV3
end


-- Root382
section
namespace MertensV3

theorem root382 (hfirst : First) (htransfer : PartialSummation) : V3 := by
  refine ⟨htransfer.1, hfirst.1, ?_⟩
  intro c hc eps heps
  obtain ⟨C, hC, hbound⟩ := htransfer.2.2 hfirst
  refine ⟨max (Real.log 2) (C / eps), ?_⟩
  intro w hw
  have hwlog : Real.log 2 ≤ w := (le_max_left _ _).trans hw
  have hwpos : 0 < w := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hwlog
  have hquot : C / eps ≤ w := (le_max_right _ _).trans hw
  have hCw : C ≤ eps * w := by
    have h := (div_le_iff₀ heps).mp hquot
    nlinarith
  exact (hbound c (le_of_lt hc) w hwlog).trans ((div_le_iff₀ hwpos).mpr hCw)

end MertensV3
end


-- MertensFactorialDefs
section
namespace MertensV3

/-- Only a coarse factorial estimate is needed; full Stirling is unnecessary. -/
def FactorialBounds : Prop :=
  CorePins ∧ ∀ n : ℕ, 1 ≤ n →
    |Real.log (Nat.factorial n : ℝ) / (n : ℝ) - Real.log (n : ℝ)| ≤ 1

end MertensV3
end


-- MertensCorrectionDefs
section
noncomputable section

namespace MertensV3

/-- The convergent correction in the prime-only Legendre proof. -/
def primeCorrection (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n,
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))

def CorrectionPins : Prop :=
  CorePins ∧
  (∀ n : ℕ, primeCorrection n =
    ∑ p ∈ Nat.primesLE n,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ∧
  primeCorrection 0 = 0 ∧
  primeCorrection 1 = 0 ∧
  primeCorrection 2 = Real.log 2 / 2 ∧
  primeCorrection 4 = Real.log 2 / 2 + Real.log 3 / 6 ∧
  (∀ n : ℕ, ∀ p ∈ Nat.primesLE n,
    0 < (p : ℝ) * ((p : ℝ) - 1))

end MertensV3
end


-- MertensLegendreDefs
section
namespace MertensV3

/-- Prime-only factorial sandwich, avoiding a prime-power-removal integral. -/
def LegendreComparison : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    (n : ℝ) * primeLogSum (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * primeLogSum (n : ℝ) + (n : ℝ) * primeCorrection n

end MertensV3
end


-- MertensCorrectionBoundDefs
section
namespace MertensV3

/-- A telescoping comparison with all integers gives the uniform bound 2. -/
def CorrectionBound : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    0 ≤ primeCorrection n ∧ primeCorrection n ≤ 2

end MertensV3
end


-- FirstProof
section
/-! Proof of the frozen `MertensV3.First` (node n10) from the frozen statements
`FactorialBounds` (n7), `LegendreComparison` (n17) and `CorrectionBound` (n19),
with Mathlib's `Chebyshev.theta_le_log4_mul_x`.

For natural n ≥ 1, with F = log n!, A = primeLogSum n, T = primeCorrection n:
 n7: |F/n - log n| ≤ 1, n17: n A - θ n ≤ F ≤ n A + n T, n19: T ≤ 2, θ n ≤ n log 4,
so log n - 3 ≤ A ≤ log n + 1 + log 4. For real x ≥ 2 and n = ⌊x⌋₊ ≥ 2:
primeLogSum x = A and log n ≤ log x ≤ log n + log 2, so
 -(3 + log 2) ≤ primeLogSum x - log x ≤ 1 + log 4,
and C = 4 works because log 2 ≤ 1 and log 4 ≤ 3 (log y ≤ y - 1). -/

namespace MertensV3

theorem first_of (h7 : FactorialBounds) (h17 : LegendreComparison) (h19 : CorrectionBound) :
    First := by
  refine ⟨h7.1, 4, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hA : primeLogSum x = primeLogSum (⌊x⌋₊ : ℝ) := by
    simp only [primeLogSum, Nat.floor_natCast]
  rw [hA]
  set n := ⌊x⌋₊ with hn
  have ha : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  -- the natural-number inputs
  obtain ⟨hLo, hUp⟩ := h17.2 n
  have hF := h7.2 n (by omega)
  have hT := (h19.2 n).2
  have hθ := Chebyshev.theta_le_log4_mul_x ha.le
  -- clear the division in n7
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le] at hF
  obtain ⟨hF1, hF2⟩ := hF
  -- natural-n bounds, multiplied by n
  have hupper : (n : ℝ) * (primeLogSum n - Real.log n) ≤ (n : ℝ) * (1 + Real.log 4) := by
    nlinarith
  have hlower : (n : ℝ) * (-3) ≤ (n : ℝ) * (primeLogSum n - Real.log n) := by
    nlinarith
  have hU' : primeLogSum n - Real.log n ≤ 1 + Real.log 4 := le_of_mul_le_mul_left hupper ha
  have hL' : -3 ≤ primeLogSum n - Real.log n := le_of_mul_le_mul_left hlower ha
  -- passage from x to n = ⌊x⌋₊
  have hlog1 : Real.log n ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [abs_le]
  constructor <;> linarith

end MertensV3
end


-- FactorialProof
section
/-! Proof of the frozen `MertensV3.FactorialBounds` (node n7) from `CorePins` (node n3).
Upper: `n! ≤ n^n`. Lower: `n^n / n! ≤ exp n`. Both from Mathlib; no Stirling. -/

namespace MertensV3

theorem factorialBounds_of (h3 : CorePins) : FactorialBounds := by
  refine ⟨h3, fun n hn => ?_⟩
  have ha : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  -- upper: log n! ≤ n log n
  have hU : Real.log (Nat.factorial n : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)
  -- lower: n log n - log n! ≤ n
  have hL : (n : ℝ) * Real.log n - Real.log (Nat.factorial n : ℝ) ≤ n := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) ha.le n
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
    exact h'
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le]
  constructor <;> linarith

end MertensV3
end


-- Price380
section
open Finset

namespace MertensV3

lemma exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith

lemma exponent_upper (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  calc
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hp n
    _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]

example : Real.log (Nat.factorial 0 : ℝ) = 0 := by simp
example : Real.log (Nat.factorial 1 : ℝ) = 0 := by simp

end MertensV3
end


-- Legendre380
section
open Finset

namespace MertensV3

lemma log_factorial_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp

lemma correction_split (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / ((p : ℝ) - 1) * Real.log p =
      (n : ℝ) * (Real.log p / p) +
        (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp
  <;> ring

theorem legendreComparison_of (hcorr : CorrectionPins) : LegendreComparison := by
  refine ⟨hcorr, fun n => ?_⟩
  have hsum := log_factorial_primes n
  have ha : primeLogSum (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p := by
    simp [primeLogSum]
  have ht : Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log n
  constructor
  · rw [ha, ht, hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h := mul_le_mul_of_nonneg_right (exponent_lower n p hprime) hlog
    convert h using 1 <;> ring
  · rw [hsum, ha, primeCorrection, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (n.factorial.factorization p : ℝ) * Real.log p ≤
          (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
        mul_le_mul_of_nonneg_right (exponent_upper n p hprime) hlog
      _ = _ := correction_split n p hprime

end MertensV3
end


-- Correction380
section
namespace MertensV3

theorem correctionPins_of (hcore : CorePins) : CorrectionPins := by
  refine ⟨hcore, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [primeCorrection]
  · simp [primeCorrection]
  · have h : Nat.primesLE 2 = {2} := by decide
    norm_num [primeCorrection, h]
  · have h : Nat.primesLE 4 = {2, 3} := by decide
    norm_num [primeCorrection, h]
  · intro n p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    exact mul_pos (by linarith) (by linarith)

end MertensV3
end


-- CorrectionBoundProof
section
/-! Proof of the frozen `MertensV3.CorrectionBound` (node n19) from `CorrectionPins` (node n16).
Telescoping against g(t) = (log t + 2) / t: for real a ≥ 1,
 log (a+1) / ((a+1) a) ≤ g(a) - g(a+1),
so by induction primeCorrection n + g(n) ≤ 2 for n ≥ 1. -/

namespace MertensV3

open Finset

/-- One telescoping step, for real `a ≥ 1`. -/
lemma telescope_step (a : ℝ) (ha : 1 ≤ a) :
    Real.log (a + 1) / ((a + 1) * (a + 1 - 1)) ≤
      (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  -- d = log (a+1) - log a satisfies 0 ≤ d and a * d ≤ 1
  have hd : Real.log (a + 1) - Real.log a ≤ 1 / a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (a + 1) / a by positivity)
    rw [Real.log_div ha1.ne' ha0.ne'] at h
    have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith
  have hd' : a * (Real.log (a + 1) - Real.log a) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hd ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at h
  have hd0 : 0 ≤ Real.log (a + 1) - Real.log a := by
    have := Real.log_le_log ha0 (by linarith : a ≤ a + 1)
    linarith
  have e : (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1)
      - Real.log (a + 1) / ((a + 1) * (a + 1 - 1))
      = (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) := by
    have : a + 1 - 1 = a := by ring
    rw [this]
    field_simp
    ring
  have hnum : 0 ≤ 2 - (a + 1) * (Real.log (a + 1) - Real.log a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hd0]
  have : 0 ≤ (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) :=
    div_nonneg hnum (by positivity)
  linarith

/-- Adding `n + 1` to the index set adds at most one nonnegative term. -/
lemma primeCorrection_succ_le (n : ℕ) :
    primeCorrection (n + 1) ≤ primeCorrection n +
      Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
  have hterm : 0 ≤ Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply div_nonneg (Real.log_nonneg (by linarith))
    have : (n : ℝ) + 1 - 1 = n := by ring
    rw [this]
    positivity
  unfold primeCorrection
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, Finset.range_add_one,
    Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    push_cast
    linarith
  · linarith

lemma primeCorrection_add_g_le (n : ℕ) (hn : 1 ≤ n) :
    primeCorrection n + (Real.log n + 2) / n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [primeCorrection, Nat.primesLE_one]
  | succ m hm ih =>
    have h1 := primeCorrection_succ_le m
    have h2 := telescope_step (m : ℝ) (by exact_mod_cast hm)
    push_cast
    linarith

theorem correctionBound_of (h16 : CorrectionPins) : CorrectionBound := by
  refine ⟨h16, fun n => ⟨?_, ?_⟩⟩
  · unfold primeCorrection
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [primeCorrection, Nat.primesLE_zero]
    · have h := primeCorrection_add_g_le n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hg : 0 ≤ (Real.log n + 2) / n :=
        div_nonneg (by linarith [Real.log_nonneg hn']) (by linarith)
      linarith

end MertensV3
end


-- CorePinsProof
section
/-! Proof of the frozen `MertensV3.CorePins` (node n3). No hypotheses. -/

namespace MertensV3

open Finset

/-- 6 is not a prime power: 6 divides 2 * 3 with 2, 3 coprime, but divides neither. -/
lemma not_isPrimePow_six : ¬ IsPrimePow (6 : ℕ) := by
  intro h
  have h23 : Nat.Coprime 2 3 := by norm_num
  have := (h23.isPrimePow_dvd_mul h).1 (by norm_num)
  omega

lemma vonMangoldt_three : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
  norm_num

lemma vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

lemma vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), vonMangoldt_two]

theorem corePins : CorePins := by
  refine ⟨fun _ => rfl, fun _ => rfl, Real.log_zero, Real.log_one, div_zero 1,
    Nat.floor_zero, Nat.floor_one, fun _ hx => Nat.floor_of_nonpos hx, ?_,
    ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
    vonMangoldt_two, vonMangoldt_four,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.2 not_isPrimePow_six, ?_, ?_, ?_, ?_, ?_,
    div_zero _⟩
  · -- every real x < 2: both sums are empty or carry only the zero term at m = 1
    intro x hx
    have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
    obtain h0 | h1 : ⌊x⌋₊ = 0 ∨ ⌊x⌋₊ = 1 := by omega
    · simp [primeLogSum, primePowerLogSum, h0, Nat.primesLE_zero]
    · simp [primeLogSum, primePowerLogSum, h1, Nat.primesLE_one]
  · -- A(2) = log 2 / 2
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · -- B(2) = log 2 / 2
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two]
    norm_num
  · -- A(4) = log 2 / 2 + log 3 / 3
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · -- B(4) = 3 log 2 / 4 + log 3 / 3
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two,
      vonMangoldt_three, vonMangoldt_four]
    push_cast
    ring
  · -- log 0! = 0
    simp

end MertensV3
end


-- N20Abel
section
/-!
# Abel summation for the band sum (proof module for n20, MertensV3.PartialSummation)

For real `c ≥ 1` and `w > 0`, with `a = exp w`, `b = exp (c * w)` and `A = primeLogSum`,
`Vsum c w = (c w)⁻¹ A(b) - w⁻¹ A(a) + ∫_{(a, b]} t⁻¹ / (log t)² · A(t) dt`.
-/

open Real MeasureTheory Finset

namespace MertensV3.Transfer

/-- Coefficients: `log k / k` on primes, `0` elsewhere. -/
noncomputable def cM (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0

theorem primeLogSum_eq_sum_Icc (x : ℝ) :
    MertensV3.primeLogSum x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, cM k := by
  unfold MertensV3.primeLogSum cM
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]

theorem vsum_eq_abel_lhs (c w : ℝ) :
    Band.Vsum c w =
      ∑ k ∈ Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊, (Real.log k)⁻¹ * cM k := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hset : (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))
      = (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
      Nat.floor_lt ha]
    tauto
  unfold Band.Vsum
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold cM
  split_ifs with hp
  · have hk : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
    have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

/-- The Abel identity for the band, with the derivative of `(log t)⁻¹` written out. -/
theorem abel_band (c w : ℝ) (hc : 1 ≤ c) (hw : 0 < w) :
    Band.Vsum c w = (c * w)⁻¹ * MertensV3.primeLogSum (Real.exp (c * w))
        - w⁻¹ * MertensV3.primeLogSum (Real.exp w)
        + ∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
            t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (1 : ℝ) < Real.exp w := Real.one_lt_exp_iff.mpr hw
  have hdiff : ∀ t ∈ Set.Icc (Real.exp w) (Real.exp (c * w)),
      DifferentiableAt ℝ (fun x => (Real.log x)⁻¹) t := by
    intro t ht
    have := ht.1
    exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)
  have hint : IntegrableOn (deriv (fun x => (Real.log x)⁻¹))
      (Set.Icc (Real.exp w) (Real.exp (c * w))) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have key := sum_mul_eq_sub_sub_integral_mul cM (f := fun x => (Real.log x)⁻¹) ha hab hdiff hint
  simp only [Real.deriv_inv_log, Real.log_exp] at key
  rw [vsum_eq_abel_lhs, key, primeLogSum_eq_sum_Icc, primeLogSum_eq_sum_Icc]
  have hneg : (∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        -t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k)
      = -∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext t
    ring
  simp only [primeLogSum_eq_sum_Icc]
  rw [hneg]
  ring

end MertensV3.Transfer
end


-- N20Bound
section
/-!
# The band estimate from Mertens' first theorem (proof module for n20)

If `|primeLogSum x - log x| ≤ C0` for every real `x ≥ 2`, then for real `c ≥ 1` and
`w ≥ log 2`: `|Vsum c w - log c| ≤ 2 * C0 / w`.
-/

open Real MeasureTheory Finset

namespace MertensV3.Transfer

/-- The estimate on the right side of the Abel identity, for general endpoints `2 ≤ a ≤ b`
with `log a = w`, `log b = c w`. -/
theorem bound_core (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (a b c w : ℝ) (ha2 : 2 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hlogA : Real.log a = w) (hlogB : Real.log b = c * w) :
    |(c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
        - Real.log c| ≤ 2 * C0 / w := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hcw0 : 0 < c * w := mul_pos hc0 hw0
  -- continuity and integrability on `[a, b]`
  have hg_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have hh_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop
  have hg_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Ioc a b) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Ioc a b) :=
    hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgA_int : IntegrableOn
      (fun t : ℝ => t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) (Set.Ioc a b) := by
    have := integrableOn_mul_sum_Icc cM (m := 0) (by linarith) hg_cont.integrableOn_Icc
    simp only [← primeLogSum_eq_sum_Icc] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  -- the two evaluations
  have hE1 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t = Real.log c := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log ha1 hb1, hlogA, hlogB,
      Real.log_mul hc0.ne' hw0.ne']
    ring
  have hE2 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 = w⁻¹ - (c * w)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log_sq ha1 hb1, hlogA, hlogB]
  -- the integral error
  have hI : |(∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
      - Real.log c| ≤ C0 * (w⁻¹ - (c * w)⁻¹) := by
    rw [← hE1, ← MeasureTheory.integral_sub hgA_int hh_int, ← hE2,
      ← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.Integrable.const_mul hg_int C0)
    apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have heq : t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t - t⁻¹ / Real.log t
        = t⁻¹ / Real.log t ^ 2 * (MertensV3.primeLogSum t - Real.log t) := by
      field_simp
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm C0]
    exact mul_le_mul_of_nonneg_left (hF t ht2) (by positivity)
  -- the two boundary terms
  have hX : |(c * w)⁻¹ * (MertensV3.primeLogSum b - c * w)| ≤ (c * w)⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcw0)]
    have := hF b (by linarith)
    rw [hlogB] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hcw0).le
  have hY : |w⁻¹ * (MertensV3.primeLogSum a - w)| ≤ w⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hw0)]
    have := hF a ha2
    rw [hlogA] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hw0).le
  -- assemble
  have hdecomp : (c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) - Real.log c
      = (c * w)⁻¹ * (MertensV3.primeLogSum b - c * w) - w⁻¹ * (MertensV3.primeLogSum a - w)
        + ((∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
          - Real.log c) := by
    field_simp
    ring
  have htot : 2 * C0 / w = (c * w)⁻¹ * C0 + w⁻¹ * C0 + C0 * (w⁻¹ - (c * w)⁻¹) := by
    field_simp
    ring
  rw [hdecomp, htot]
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have hI' := abs_le.mp hI
  exact abs_le.mpr ⟨by linarith [hX'.1, hY'.2, hI'.1], by linarith [hX'.2, hY'.1, hI'.2]⟩

/-- The band estimate with the constant `2 * C0`. -/
theorem band_bound (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (c w : ℝ) (hc : 1 ≤ c) (hw : Real.log 2 ≤ w) :
    |Band.Vsum c w - Real.log c| ≤ 2 * C0 / w := by
  have hw0 : 0 < w := lt_of_lt_of_le (Real.log_pos one_lt_two) hw
  have ha2 : (2 : ℝ) ≤ Real.exp w := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abel_band c w hc hw0]
  exact bound_core C0 hF (Real.exp w) (Real.exp (c * w)) c w ha2 hab hc hw0
    (Real.log_exp w) (Real.log_exp (c * w))

end MertensV3.Transfer
end


-- N20Main
section
/-!
# n20: `MertensV3.PartialSummation` from `CorePins` (n3) and `Band.VsumPins` (n5)

The First premise gives `C0 ≥ 0` with `|primeLogSum x - log x| ≤ C0` for real `x ≥ 2`;
the constant is `C = 2 * C0`.
-/

namespace MertensV3.Transfer

theorem partialSummation (h3 : MertensV3.CorePins) (h5 : Band.VsumPins) :
    MertensV3.PartialSummation := by
  refine ⟨h5, h3, ?_⟩
  rintro ⟨_, C0, hC0, hF⟩
  exact ⟨2 * C0, by positivity, fun c hc w hw => band_bound C0 hF c w hc hw⟩

end MertensV3.Transfer
end

namespace AuditMertensFinal
theorem v1 : MertensV1.V1 := MertensV1.v1_root Band.vsumPins

theorem v3 : MertensV3.V3 :=
  MertensV3.root382
    (MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
      (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
      (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins)))
    (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins)

end AuditMertensFinal

namespace EngAsmCheck
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
theorem vin_of
    (h1 : ∀ c : ℝ, 2 ≤ c → ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum c w)
    (h3 : ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps → ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ eps) : EngineAsm.VIn := by
  intro c hc
  obtain ⟨v0, W0, hv0, hV⟩ := h1 c hc
  obtain ⟨W1, hV3⟩ := h3 c (by linarith) 1 one_pos
  refine ⟨v0, Real.log c + 1, max W0 W1, hv0, fun X i hband hw => ?_⟩
  have hVb : Vb X i = Band.Vsum c (X.w i) := by
    show ∑ p ∈ (X.band i).filter Nat.Prime, (1 : ℝ) / p = _
    rw [hband, Band.Vsum]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto
  rw [hVb]
  refine ⟨hV _ (le_trans (le_max_left _ _) hw), ?_⟩
  have := (abs_le.mp (hV3 _ (le_trans (le_max_right _ _) hw))).2
  linarith

example (X : Data) (j : ℕ) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    QXi { X with J := j } k ν M N ξ α β = QXi X k ν M N ξ α β := rfl

example (X : Data) (j : ℕ) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    QMaj { X with J := j } k L A0 ν M N ξ α β = QMaj X k L A0 ν M N ξ α β := rfl

example (X : Data) (j : ℕ) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    EngineAsm.EngSum { X with J := j } ν M N γ ξ α β = EngineAsm.EngSum X ν M N γ ξ α β := rfl


end EngAsmCheck

namespace AuditEngineFinal
theorem vin : EngineAsm.VIn :=
  EngAsmCheck.vin_of AuditMertensFinal.v1.2.2 AuditMertensFinal.v3.2.2
#print axioms vin
end AuditEngineFinal
