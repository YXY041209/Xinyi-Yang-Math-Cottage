module

public import Predecessors.HughesDefs

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 HeadPlan602
section
/-!
# Decomposition of H (Headline; the paper lines 881-902, 947, 1029-1037). Statements only.

Imports the frozen `HeadDefs` by name and defines nothing that `HeadDefs`/`EndDefs` define. Every
statement is a closed `def ... : Prop`; no proofs. `τ(n)` is `(Nat.divisors n).card`.

Explicit leaves (no `x0`; testable on finite instances):
* `Tau2` (lines 894, 947): `∑_{n ≤ T} τ(n)^2 ≤ T (1 + log T)^3` (constant 1).
* `Tau1` (line 887): `∑_{h ≤ H} τ(lh - ν)^2 ≤ 4 (H + (lH + |ν|)^{3/4}) (1 + log(lH + |ν|))^3` for
 `(l, ν) = 1`. The goal's form with `(lH)^{3/4}` in place of `(lH + |ν|)^{3/4}` is false for every
 fixed constant when `|ν|` is large against `lH` (`l = H = 1`, `1 - ν` highly composite).
* `Avg` (line 902): `|copSum ξ| ≤ |copSum σ|` for some unimodular `σ`, when `|ξ_p| ≤ 1`.
* `HnuBound` (line 889-890): `|H_ν| ≤ ψm · 4 L^{3A0}/Y`, and `H_ν(t) = 0` for `|t| > T0 |ν| Y`.
* `PairCount` (line 887): the `V`-normalized number of pairs `a, b ≤ 4Y`, and of those with a
 common prime.
* `PairBound` (lines 887, 894-898): for one pair `Y ≤ a, b ≤ 4Y` with `(ab, ν) = 1`, the absolute
 sum of the raw terms (both forms) and of the comparison terms.
* `PrimCore` (line 947): exact form of the primitivity step with explicit `Z`, `T0`.
Statements in the regime of `HBody` (`∃ C x0, ∀ x ≥ x0, ...`, hypotheses copied from `HBody`):
* `Prim` (line 947): `Dfull - Dprim` at coprime band pairs is the sum of the `t = 0` comparison
 terms at non-primitive positions.
* `Scales` (lines 1029-1035, (U2)): a number of dyadic scales `n ≤ L` with `2^n Y M ≤ x^2` above every
 omission product; band primes are below `Z = exp(L^{1-κ})`.
* `GcdBound` (line 887): `|gcdSum| ≤ C Y M N (Sa Sb)^2 L^{3A0+3} / f`.
* `T0Bound` (line 947): the coprime sum of `σ(a) conj σ(b) (Dfull - Dprim)` is `≤ C M N (Sa Sb)^2 L^{3A0+3}`.
* `WIns` (lines 1031-1035): from `WIn`, the coprime sum of `σ(a) conj σ(b) (1 - w) Dprim` is
 `≤ C Y M N (Sa Sb)^2 L^{3A0+4} / f`.
Composition: `H` from `Split`, `Avg`, `Scales`, `GcdBound`, `T0Bound`, `WIns` (and `Inputs`).
-/

namespace EngineHeadPlan

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-! ## Explicit leaves -/

/-- Tau2 (lines 894, 947): `∑_{1 ≤ n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`. -/
def Tau2 : Prop :=
  ∀ T : ℕ, (∑ n ∈ Finset.Icc 1 T, ((Nat.divisors n).card : ℝ) ^ 2) ≤
    (T : ℝ) * (1 + Real.log (T : ℝ)) ^ 3

/-- Tau1 (line 887): for `l ≥ 1` coprime to `ν`, `∑_{1 ≤ h ≤ H} τ(lh - ν)^2 ≤ 4 (H + (lH + |ν|)^{3/4})
(1 + log(lH + |ν|))^3`; terms with `lh - ν ≤ 0` are `τ(0) = 0` (`Int.toNat`). -/
def Tau1 : Prop :=
  ∀ (l Hh : ℕ) (ν : ℤ), 1 ≤ l → Int.gcd (l : ℤ) ν = 1 →
    (∑ h ∈ Finset.Icc 1 Hh, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2) ≤
      4 * ((Hh : ℝ) + ((l : ℝ) * (Hh : ℝ) + |(ν : ℝ)|) ^ (3 / 4 : ℝ)) *
        (1 + Real.log ((l : ℝ) * (Hh : ℝ) + |(ν : ℝ)|)) ^ 3

/-- Avg (line 902): for `ξ` in the closed unit disc on every natural, some `σ` unimodular on every
natural has `|copSum ξ| ≤ |copSum σ|`. (For coprime `a, b` each prime occurs at most once in
`ξ(a) conj ξ(b)`, so `copSum` is real-affine in each `ξ_p`; a point of the disc is the mean of two points
of the circle.) -/
def Avg : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
    ∃ σ : ℕ → ℂ, (∀ p : ℕ, ‖σ p‖ = 1) ∧
      ‖copSum X k L A0 ν M N ξ α β‖ ≤ ‖copSum X k L A0 ν M N σ α β‖

/-- HnuBound (lines 889-890): `|H_ν(t;a,b)| ≤ ψm |M_ν| ≤ ψm · 4 L^{3A0}/Y`, and `H_ν(t;a,b) = 0` when
`|t| > T0 |ν| Y`. -/
def HnuBound : Prop :=
  ∀ (k : Kern) (L A0 ψm T0 : ℝ) (ν t : ℤ) (a b : ℕ),
    ν ≠ 0 → 0 ≤ L → 0 < k.Y → (∀ u : ℝ, |k.ψ1 u| ≤ ψm) → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    ‖Hnu k L A0 ν t a b‖ ≤ ψm * (4 * L ^ (3 * A0) / k.Y) ∧
    (T0 * |(ν : ℝ)| * k.Y < |(t : ℝ)| → Hnu k L A0 ν t a b = 0)

open Classical in
/-- PairCount (line 887): with the normalization `∏ V_i^{-2}`, at most `16 Y^2` pairs `a, b ≤ 4Y`, and at
most `16 Y^2 ∑_{i,j} ∑_{p ∈ P_i ∩ P_j} (p^2 V_i V_j)^{-1}` such pairs with a common prime factor. -/
def PairCount : Prop :=
  ∀ (X : Data) (Y : ℝ), 0 ≤ Y →
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤ 16 * Y ^ 2 ∧
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤
      16 * Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)

open Classical in
/-- PairBound (lines 887, 894-898): for one pair `Y ≤ a, b ≤ 4Y` with `(a, ν) = (b, ν) = 1`, the absolute
sum over the four-fold box of `1_{rawQ} + 1_{(a,b)=1, t = ν(a-b)} + |H_ν(t;a,b)|`, `t = bmk - ars`, is at most
`(Sa Sb)^2 (MN/Y) (5 + log MN)^3 (120 + 16 ψm (2 T0 |ν| + 1) L^{3A0})`. (Raw: `Tau1` with `H = ⌊5MN/Y⌋`,
using `Y^4 ≤ MN`; comparison: `HnuBound` and `Tau2` at `T = ⌊4MN⌋`.) -/
def PairBound : Prop :=
  ∀ (k : Kern) (L A0 ψm T0 : ℝ) (ν : ℤ) (M N Sa Sb : ℝ) (α β : ℤ → ℂ) (a b : ℕ),
    ν ≠ 0 → 0 ≤ L → 1 ≤ k.Y → 0 ≤ T0 →
    (∀ u : ℝ, |k.ψ1 u| ≤ ψm) → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    0 < M → 0 < N → (|ν| : ℝ) < M * N → k.Y ^ 4 ≤ M * N →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N) → (∀ s : ℤ, ‖β s‖ ≤ Sb) →
    k.Y ≤ (a : ℝ) → (a : ℝ) ≤ 4 * k.Y → k.Y ≤ (b : ℝ) → (b : ℝ) ≤ 4 * k.Y →
    Int.gcd (a : ℤ) ν = 1 → Int.gcd (b : ℤ) ν = 1 →
    (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
          ((if rawQ ν a b m kk r s then 1 else 0) +
            (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
              then 1 else 0) +
            ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖)) ≤
      (Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
        (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * L ^ (3 * A0))

/-- PrimCore (line 947), exact: if `β` is `Z`-sifted, `ψ_1` vanishes beyond `T0`, `T0 |ν| Y < Z`,
`a ≠ b`, and `|ν(a-b)| < Z` whenever `η(a/Y) η(b/Y) ≠ 0`, then `Dfull - Dprim` is the sum, over the
non-primitive positions with `t = bmk - ars = 0`, of the comparison terms `-α_m conj α_r β_k conj β_s H_ν(0;a,b)`
(times `η(a/Y) η(b/Y)`). Coprimality of `a, b` is not needed. -/
def PrimCore : Prop :=
  ∀ (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N T0 Z : ℝ) (a b : ℕ),
    ν ≠ 0 → 0 < k.Y → a ≠ b →
    (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    (∀ s : ℤ, β s ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s) →
    T0 * |(ν : ℝ)| * k.Y < Z →
    (k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) ≠ 0 → |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| < Z) →
    Dfull k L A0 ν α β M N a b - Dprim k L A0 ν α β M N a b =
      ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = 0 then
              -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) * Hnu k L A0 ν 0 a b)
            else 0

/-! ## Statements in the regime of `HBody` -/

/-- Prim (line 947), in the regime of `HBody` (its hypotheses, without `ξ`): for every pair of band
products `a, b` with `(a,b) = 1`, `Dfull(a,b) - Dprim(a,b)` is the sum of the comparison terms with
`t = 0` at non-primitive positions. -/
def Prim : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ∀ a b : Tup X, Nat.Coprime (aval a) (aval b) →
          Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
              Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b) =
            ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                      (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
                    -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                      Hnu k (Real.log x) A0 ν 0 (aval a) (aval b))
                  else 0

/-- Scales (lines 1029-1035, (U2)): under `RootHyp` at `L = log x` and `J = ⌊L^κ⌋`, for large `x` and
`x^{1/6} ≤ N`, `MN ≤ x^2`, there is `n ≤ L` with `2^n Y M ≤ x^2` above every omission product of every
admissible list; and every band prime is at most `Z = exp(L^{1-κ})`. -/
def Scales : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm : ℝ) (ψ : ℝ → ℝ),
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < Cflat → 0 < cY → 0 < cθ →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∃ n : ℕ, (n : ℝ) ≤ Real.log x ∧ 2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) ∧
          ∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) ∧
        (∀ i : Fin X.K, ∀ p ∈ P X i, (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)))

/-- GcdBound (line 887), in the regime of `HBody` (its hypotheses verbatim):
`|gcdSum| ≤ C Y M N (Sa Sb)^2 L^{3A0+3} / f`, `f = BFirst = exp(w_1)`. -/
def GcdBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ ≤
          C * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 3) *
            (BFirst K0 hK0 X hX)⁻¹

/-- T0Bound (line 947), in the regime of `HBody` (its hypotheses with a unimodular `σ` for `ξ`): the
coprime sum of `σ(a) conj σ(b) (Dfull - Dprim)` (by `Prim`, the `t = 0` comparison terms) is at most
`C M N (Sa Sb)^2 L^{3A0+3}`. -/
def T0Bound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ a : Tup X, ∑ b : Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
                  (Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
                    Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b))
              else 0‖ ≤
          C * (M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 3)

/-- WIns (lines 1031-1035), from the closed `WIn`, in the regime of `HBody` (its hypotheses with a
unimodular `σ` for `ξ`): the coprime sum of `σ(a) conj σ(b) (1 - w(a,b)) Dprim(a,b)` is at most
`C Y M N (Sa Sb)^2 L^{3A0+4} / f`. -/
def WIns : Prop :=
  WIn →
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ a : Tup X, ∑ b : Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * ((1 - wAB X a b : ℝ) : ℂ) *
                  Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)
              else 0‖ ≤
          C * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 4) *
            (BFirst K0 hK0 X hX)⁻¹

end EngineHeadPlan
end


-- 原模块 HeadArcs632
section
namespace HeadArcs632
open MeasureTheory Set Metric
open scoped BigOperators

lemma dZ_mul_bound (θ : ℝ) (h : ℤ) (k : ℕ) (hk : k ≠ 0) :
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ ≤ (k : ℝ) * Dirty.dZ (θ - h / k) := by
  have hh : (((h : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨h, by simp⟩
  have he : k • ((θ - h / k : ℝ) : UnitAddCircle) = k • (θ : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have he' : (k : ℝ) * (θ - h / k) = (k : ℝ) * θ - h := by
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]
      <;> ring
    rw [he', AddCircle.coe_sub, hh, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  calc
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ = ‖k • ((θ - h / k : ℝ) : UnitAddCircle)‖ := by
      simpa only [natCast_zsmul] using congrArg norm he.symm
    _ ≤ (k : ℝ) * ‖((θ - h / k : ℝ) : UnitAddCircle)‖ := norm_nsmul_le
    _ = (k : ℝ) * Dirty.dZ (θ - h / k) := by rw [UnitAddCircle.norm_eq]; rfl

noncomputable def arcPreimage (k : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((k : ℝ) * r)

lemma arcPreimage_subset (k : ℕ) (r : ℝ) : arcPreimage k r ⊆ Ico 0 1 := inter_subset_left

lemma measure_arcPreimage (k : ℕ) (hk : k ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (arcPreimage k r) ≤ 2 * k * r := by
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (by exact_mod_cast hk : (k : ℤ) ≠ 0)).comp (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((k : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((k : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((k : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (arcPreimage k r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)

lemma measure_M1_bound (L A0 Y : ℝ) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Dirty.M1 L A0 Y) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (k : ℕ) (hk : k ∈ s) : k ≠ 0 ∧ (k : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hkN.trans (Nat.floor_le hQ)⟩
  have hsub : Dirty.M1 L A0 Y ⊆ ⋃ k ∈ s, arcPreimage k r := by
    rintro θ ⟨hθ0, hθ1, k, h, hk, hkQ, _hgcd, hd⟩
    have hk0 : k ≠ 0 := by omega
    have hks : k ∈ s := Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff' hk0).mpr hkQ⟩
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hks, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((k : ℤ) • (θ : UnitAddCircle)) 0 ≤ (k : ℝ) * r
    rw [dist_zero_right]
    exact (dZ_mul_bound θ h k hk0).trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k))
  have hunion : (⋃ k ∈ s, arcPreimage k r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨k, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ k ∈ s, arcPreimage k r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Dirty.M1 L A0 Y) ≤ volume.real (⋃ k ∈ s, arcPreimage k r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ k ∈ s, volume.real (arcPreimage k r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro k hk
      exact (measure_arcPreimage k (hs k hk).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs k hk).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring

end HeadArcs632
end


-- 原模块 HeadHnu632
section
namespace HeadHnu632
open MeasureTheory Set Metric
open scoped BigOperators

private noncomputable def nuArc (ν : ℤ) (q : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((q : ℝ) * r)

private lemma nuArc_measure (ν : ℤ) (hν : ν ≠ 0) (q : ℕ) (hq : q ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) : volume.real (nuArc ν q r) ≤ 2 * q * r := by
  have hn : -(q : ℤ) * ν ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hq)) hν
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hn).comp
    (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((q : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((q : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((q : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (nuArc ν q r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)

lemma measure_M1nu_bound (L A0 Y : ℝ) (ν : ℤ) (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Engine.M1nu L A0 Y ν) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (q : ℕ) (hq : q ∈ s) : q ≠ 0 ∧ (q : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hq
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hqN.trans (Nat.floor_le hQ)⟩
  have hsub : Engine.M1nu L A0 Y ν ⊆ ⋃ q ∈ s, nuArc ν q r := by
    rintro θ ⟨hθ0, hθ1, hx0, hx1, q, h, hq, hqQ, _hgcd, hd⟩
    have hq0 : q ≠ 0 := by omega
    have hqs : q ∈ s := Finset.mem_Icc.mpr ⟨hq, (Nat.le_floor_iff' hq0).mpr hqQ⟩
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((-(q : ℤ) * ν) • (θ : UnitAddCircle)) 0 ≤ (q : ℝ) * r
    rw [dist_zero_right]
    have he : (q : ℤ) • ((Int.fract (-(ν : ℝ) * θ) : ℝ) : UnitAddCircle) =
        (-(q : ℤ) * ν) • (θ : UnitAddCircle) := by
      rw [AddCircle.coe_fract, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← he]
    exact (HeadArcs632.dZ_mul_bound (Int.fract (-(ν : ℝ) * θ)) h q hq0).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q))
  have hunion : (⋃ q ∈ s, nuArc ν q r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨q, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ q ∈ s, nuArc ν q r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Engine.M1nu L A0 Y ν) ≤ volume.real (⋃ q ∈ s, nuArc ν q r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ q ∈ s, volume.real (nuArc ν q r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro q hq
      exact (nuArc_measure ν hν q (hs q hq).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs q hq).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring

lemma cmpNu_bound (L A0 Y : ℝ) (ν n : ℤ) (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    ‖Engine.cmpNu L A0 Y ν n‖ ≤ 4 * L ^ (3 * A0) / Y := by
  have hs : Engine.M1nu L A0 Y ν ⊆ Ico (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  have hfin : volume (Engine.M1nu L A0 Y ν) < ⊤ :=
    (measure_mono hs).trans_lt (by simp)
  calc
    ‖Engine.cmpNu L A0 Y ν n‖ ≤ 1 * volume.real (Engine.M1nu L A0 Y ν) := by
      unfold Engine.cmpNu
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro θ _
      simp [Complex.norm_exp]
    _ = volume.real (Engine.M1nu L A0 Y ν) := one_mul _
    _ ≤ 4 * L ^ (3 * A0) / Y := measure_M1nu_bound L A0 Y ν hν hL hY

theorem main : EngineHeadPlan.HnuBound := by
  intro k L A0 ψm T0 ν t a b hν hL hY hψ hsupport
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  constructor
  · unfold EngineEnd.Hnu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hψ _) (cmpNu_bound L A0 k.Y ν _ hν hL hY.le)
      (norm_nonneg _) (le_trans (abs_nonneg _) (hψ 0))
  · intro ht
    have habs : |-(t : ℝ) / k.Y / (ν : ℝ)| = |(t : ℝ)| / (k.Y * |(ν : ℝ)|) := by
      rw [abs_div, abs_div, abs_neg, abs_of_pos hY, div_div]
    have harg : T0 < |-(t : ℝ) / k.Y / (ν : ℝ)| := by
      rw [habs, lt_div_iff₀ (mul_pos hY (abs_pos.mpr hνR))]
      nlinarith [ht]
    unfold EngineEnd.Hnu
    rw [hsupport _ (by simpa only [neg_div] using harg)]
    simp

end HeadHnu632
end
