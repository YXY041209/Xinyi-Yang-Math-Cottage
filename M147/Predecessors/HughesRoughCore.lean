module

public import Predecessors.HughesMertens

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Hughes v1.0.0，Apache-2.0，许可全文见 LICENSE。
本地改动为按依赖顺序合并并分节隔离作用域，仅保留 roughA 所需的审计节点。
Lean 4.36.0 兼容改动包括显式限定 ArithmeticFunction 引理、更新旧名称和精简冗余战术。
-/

-- 原模块 RoughPlan
section SourceRoughPlan
/-!
# RoughPlan: frozen intermediates of Lemma lem:rough (the paper lines 551-569)

Statements only, no proofs. Imports the frozen `RoughDefs` (namespace `Rough`; it imports `MsDefs`, namespace
`ArcsMS`). One definition, `u`, and closed propositions.

Notation in the comments: `μ` is Möbius, `m(t) = ∑_{1 ≤ n ≤ ⌊t⌋₊} μ(n)/n`, `ℓ(t) = ∑_{1 ≤ n ≤ ⌊t⌋₊} μ(n) log n / n`,
`σ = 1/(2 log Z)`, `L = log x`, `Z = Zc x κ = exp(L^{1-κ})`, `U = x^{1/5}`, `M(x) = ∑_{n ≤ x} μ(n)`.

* `u` : the multiplicative function of line 561 (top-level audit's note (1)); `UPins` pins it.
* `ConvId` : the two identities of line 563 for every real cutoff `U`, every real `Z`, every `N : ℕ`, and their
 specialisations to `Rough.Dsum` and `Rough.Esum`.
* `PrimeBounds` : the Mertens consequences, used wherever a sum or product over primes is bounded.
* `UMass` : top-level audit's step (2), `∑_v |u(v)| v^σ ≪ log Z` and `∑_v |u(v)| v^σ log v ≪ (log Z)^2`.
* `MuElem` : `|m(t)| ≤ 1` for every real `t` (elementary).
* `MuCauchy` : partial summation from `MuVP` and from `MuPNT`: `|m(T) - m(t)|` and `|ℓ(T) - ℓ(t)|` for `2 ≤ t ≤ T`.
* `MuSum0`, `MuLogSum` : `∑ μ(n)/n = 0` and `∑ μ(n) log n / n = -1` (as limits of partial sums), from `MuPNT`.
* `MuOverN`, `MuLogOverN` : top-level audit's step (3), each in the two error forms.
* `LogBound` : `|ℓ(t)| ≤ B` for every real `t`, from `MuPNT` (not elementary: it implies `m(t) ≪ 1/log t`).
* `Tail` : top-level audit's step (4), Rankin's trick for `v > U^{1/2}`.
* `UProd`, `UProdTrunc` : top-level audit's step (5), exact, and truncated at `v ≤ W`.
* `AsmD`, `AsmE` : `D(N)` and `E(N)` from a rate `ε` on `[x^{1/10}, ∞)`; the two roots
 `Rough.Main` and `Rough.MainA` specialise `ε` to `exp(-c √(L/10))` and to `(L/10)^{-A}`.
-/

namespace RoughPlan

open Finset

/-- The multiplicative function `u` of line 561 (top-level audit's note (1)): for `v ≥ 1`, `u v = ∏_{p^j ∥ v} u(p^j)`, with
`u(p^j) = p^{-j}` if `p ≤ Z` or `p ∣ N`, and `u(p^j) = -p^{-j}/(p-1)` otherwise. `u Z N 0 = 0`, so that a sum over
all of `ℕ` and a sum over `v ≥ 1` agree. -/
noncomputable def u (Z : ℝ) (N v : ℕ) : ℝ :=
  if v = 0 then 0 else
    ∏ p ∈ v.primeFactors,
      if (p : ℝ) ≤ Z ∨ p ∣ N then ((p : ℝ) ^ v.factorization p)⁻¹
      else -((p : ℝ) ^ v.factorization p)⁻¹ / ((p : ℝ) - 1)

/-- Pins on `u`: its values at `0`, `1` and at prime powers, multiplicativity, and eight values. -/
def UPins : Prop :=
  (∀ (Z : ℝ) (N : ℕ), u Z N 0 = 0 ∧ u Z N 1 = 1) ∧
  (∀ (Z : ℝ) (N p j : ℕ), p.Prime → 1 ≤ j →
    u Z N (p ^ j) =
      if (p : ℝ) ≤ Z ∨ p ∣ N then ((p : ℝ) ^ j)⁻¹ else -((p : ℝ) ^ j)⁻¹ / ((p : ℝ) - 1)) ∧
  (∀ (Z : ℝ) (N a b : ℕ), Nat.Coprime a b → u Z N (a * b) = u Z N a * u Z N b) ∧
  u 2 5 3 = -1 / 6 ∧ u 2 3 9 = 1 / 9 ∧ u 5 1 4 = 1 / 4 ∧ u 2 1 12 = -1 / 24 ∧
  u 3 1 3 = 1 / 3 ∧ u (5 / 2) 1 3 = -1 / 6 ∧ u 2 15 5 = 1 / 5 ∧ u (-1) 1 2 = -1 / 2

/-- Line 563 (top-level audit's note (1)): the two exact identities, for every real cutoff `U`, every real `Z` and every
`N : ℕ` (no hypothesis), and their specialisations to `Dsum` and `Esum` (`U = x^{1/5}`, `Z = Zc x κ`). -/
def ConvId : Prop :=
  (∀ (U Z : ℝ) (N : ℕ),
    ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) =
      ∑ v ∈ Icc 1 ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) ∧
  (∀ (U Z : ℝ) (N : ℕ),
    -∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ) =
      -∑ v ∈ Icc 1 ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ)) ∧
  (∀ (x κ : ℝ) (N : ℕ), Rough.Dsum x κ N =
      ∑ v ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊, u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) ∧
  (∀ (x κ : ℝ) (N : ℕ), Rough.Esum x κ N =
      -∑ v ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊, u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ))

/-- From the Mertens pack (Mertens): for `y ≥ 3`, `∑_{p ≤ y} 1/p ≤ log log y + C`,
`∏_{p ≤ y} (1 - 1/p)^{-1} ≤ C log y`, `|∑_{p ≤ y} log p / p - log y| ≤ C` and `|∑_{n ≤ y} Λ(n)/n - log y| ≤ C`. -/
def PrimeBounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + C ∧
    ∏ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log y ∧
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log y| ≤ C ∧
    |∑ n ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log y| ≤ C

/-- Audit step (2) and its weighted form, with `σ = 1/(2 log Z)`, for `Z ≥ e^2` and `1 ≤ N ≤ e^Z`, for every
truncation `v ≤ V` (so also for the full series). -/
def UMass : Prop :=
  ∃ C : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z → ∀ V : ℕ,
    ∑ v ∈ Icc 1 V, |u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) ≤ C * Real.log Z ∧
    ∑ v ∈ Icc 1 V, |u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v ≤ C * Real.log Z ^ 2

/-- `|m(t)| ≤ 1` for every real `t` (from `∑_{n ≤ K} μ(n) ⌊K/n⌋ = 1`). -/
def MuElem : Prop :=
  ∀ t : ℝ, |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1

/-- Partial summation (top-level audit's step (3), first half): from `MuVP`, and from `MuPNT`, the increments of `m` and `ℓ`
over `(t, T]` for `2 ≤ t ≤ T`. -/
def MuCauchy : Prop :=
  (Rough.MuVP → ∃ c C : ℝ, 0 < c ∧ ∀ t T : ℝ, 2 ≤ t → t ≤ T →
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t)) ∧
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t))) ∧
  (ArcsMS.MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ t T : ℝ, 2 ≤ t → t ≤ T →
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        C * Real.log t ^ (-A) ∧
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤
        C * Real.log t ^ (-A))

/-- `∑_n μ(n)/n = 0`, as the limit of the partial sums (the series is not absolutely convergent), from `MuPNT`. -/
def MuSum0 : Prop :=
  ArcsMS.MuPNT → Filter.Tendsto
    (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)

/-- `∑_n μ(n) log n / n = -1`, as the limit of the partial sums, from `MuPNT`. -/
def MuLogSum : Prop :=
  ArcsMS.MuPNT → Filter.Tendsto
    (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ))
    Filter.atTop (nhds (-1))

/-- Audit step (3) for `m`, in the two error forms. -/
def MuOverN : Prop :=
  (Rough.MuVP → ∃ c C : ℝ, 0 < c ∧ ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t))) ∧
  (ArcsMS.MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ C * Real.log t ^ (-A))

/-- Audit step (3) for `ℓ`, in the two error forms. -/
def MuLogOverN : Prop :=
  (Rough.MuVP → ∃ c C : ℝ, 0 < c ∧ ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t))) ∧
  (ArcsMS.MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤
        C * Real.log t ^ (-A))

/-- `|ℓ(t)| ≤ B` for every real `t`, from `MuPNT`. -/
def LogBound : Prop :=
  ArcsMS.MuPNT → ∃ B : ℝ, ∀ t : ℝ,
    |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤ B

/-- Audit step (4): Rankin's trick for `U^{1/2} < v ≤ U`, uniformly in `Z ≥ e^2`, `U ≥ 1` and `1 ≤ N ≤ e^Z`.
`U^{-1/(4 log Z)} = (U^{1/2})^{-σ}`; at `U = x^{1/5}`, `Z = Zc x κ` it is `exp(-L^κ/20)`. -/
def Tail : Prop :=
  ArcsMS.MuPNT → ∃ C : ℝ, ∀ Z U : ℝ, Real.exp 2 ≤ Z → 1 ≤ U → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z →
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
      C * Real.log Z * U ^ (-(1 / (4 * Real.log Z))) ∧
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ)| ≤
      C * Real.log Z ^ 2 * U ^ (-(1 / (4 * Real.log Z)))

/-- Audit step (5), exact: for every real `Z` and `N ≥ 1` the series `∑_v u(v)` converges absolutely to
`cZ(Z) · R`, where `R = ∏_{p ∣ N, p > Z} p/(p-1) · ∏_{p ∤ N, p > Z} (1 - 1/(p-1)^2)` is the limit of the partial
products over `p ≤ y`; and `|R - 1| ≤ C (1 + log N)/Z` for `Z ≥ e^2`, `log N ≤ Z`. -/
def UProd : Prop :=
  ∃ C : ℝ, ∀ (Z : ℝ) (N : ℕ), 1 ≤ N → ∃ R : ℝ,
    Filter.Tendsto
      (fun y : ℕ => ∏ p ∈ (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)),
        (if p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2))
      Filter.atTop (nhds R) ∧
    HasSum (fun v : ℕ => u Z N v) (Rough.cZ Z * R) ∧
    (Real.exp 2 ≤ Z → Real.log N ≤ Z → |R - 1| ≤ C * (1 + Real.log N) / Z)

/-- Audit step (5), truncated at `v ≤ W` (the form `AsmE` uses, at `W = U^{1/2}`). -/
def UProdTrunc : Prop :=
  ∃ C : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z → ∀ W : ℝ, 1 ≤ W →
    |∑ v ∈ Icc 1 ⌊W⌋₊, u Z N v - Rough.cZ Z| ≤
      C * ((1 + Real.log N) / Z) * Rough.cZ Z + C * Real.log Z * W ^ (-(1 / (2 * Real.log Z)))

/-- The `D` half of the lemma from a rate `ε` for `m` on `[x^{1/10}, ∞)`, for `0 < κ < 1`. -/
def AsmD : Prop :=
  ArcsMS.MuPNT → ∀ κ cA : ℝ, 0 < κ → κ < 1 → 0 < cA → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x → ∀ ε : ℝ,
      (∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε) →
      |Rough.Dsum x κ N| ≤ C * Real.log x * (ε + Real.exp (-(Real.log x ^ κ) / 20))

/-- The `E` half of the lemma from a rate `ε` for `m` and for `ℓ + 1` on `[x^{1/10}, ∞)`, for `0 < κ < 1`. -/
def AsmE : Prop :=
  ArcsMS.MuPNT → ∀ κ cA : ℝ, 0 < κ → κ < 1 → 0 < cA → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x → ∀ ε : ℝ,
      (∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε) →
      |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
        C * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          C * Real.log x ^ 2 * (ε + Real.exp (-(Real.log x ^ κ) / 20))

end RoughPlan
end SourceRoughPlan


-- 原模块 AsmDE933
section SourceAsmDE933
/-!
# AsmD (n41) and AsmE (n42) from ConvId (n27), UMass (n29), Tail (n38) and UProdTrunc (n40)

Fresh namespace `AsmDE933`. Imports the frozen `RoughPlan` (which imports `RoughDefs`, `MsDefs`) and restates
none of their definitions. The two theorems are

* `AsmDE933.asmD_of : RoughPlan.ConvId → RoughPlan.UMass → RoughPlan.Tail → RoughPlan.AsmD`
* `AsmDE933.asmE_of : RoughPlan.ConvId → RoughPlan.UMass → RoughPlan.Tail → RoughPlan.UProdTrunc → RoughPlan.AsmE`

Plan (with `L = log x`, `Z = Zc x κ = exp (L^(1-κ))`, `U = x^(1/5)`, `W = U^(1/2) = x^(1/10)`,
`J = ⌊W⌋₊`, `V = ⌊U⌋₊`, `r = exp (-(L^κ)/20)`):
ConvId writes `Dsum` and `Esum` as sums over `v ∈ Icc 1 V`; split at `J`. For `v ≤ J`, `U/v ≥ W`, so the rate
hypothesis applies; UMass bounds `∑_{v ≤ J} |u v|` and `∑_{v ≤ J} |u v| log v`. Tail bounds the part `J < v ≤ V`,
and `U^(-1/(4 log Z)) = r`. For `E`, UProdTrunc at the real cutoff `W` compares `∑_{v ≤ J} u v` with `cZ Z`, and
`W^(-1/(2 log Z)) = r`. The threshold `x0` makes `Z ≥ e^2`, `log N ≤ 2L ≤ Z` for `N ≤ cA x`, `U ≥ 1`, `L ≥ 1`.
-/

open Finset

namespace AsmDE933

/-! ## Finite sums -/

/-- Split `Icc 1 V` at `J ≤ V`. -/
theorem sum_split (f : ℕ → ℝ) {J V : ℕ} (h : J ≤ V) :
    ∑ v ∈ Icc 1 V, f v = ∑ v ∈ Icc 1 J, f v + ∑ v ∈ Icc (J + 1) V, f v := by
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_Icc] at hv1 hv2
    omega

/-- The assembly for `D`: head bounded by `ε` times the `u`-mass, tail given. -/
theorem coreD (u m : ℕ → ℝ) (J V : ℕ) (hJV : J ≤ V) (ε M T : ℝ)
    (hε : ∀ v ∈ Icc 1 J, |m v| ≤ ε) (hε0 : 0 ≤ ε)
    (hmass : ∑ v ∈ Icc 1 J, |u v| ≤ M)
    (htail : |∑ v ∈ Icc (J + 1) V, u v * m v| ≤ T) :
    |∑ v ∈ Icc 1 V, u v * m v| ≤ ε * M + T := by
  have hsplit : ∑ v ∈ Icc 1 V, u v * m v =
      ∑ v ∈ Icc 1 J, u v * m v + ∑ v ∈ Icc (J + 1) V, u v * m v :=
    sum_split (fun v => u v * m v) hJV
  have hhead : |∑ v ∈ Icc 1 J, u v * m v| ≤ ε * M := by
    calc |∑ v ∈ Icc 1 J, u v * m v| ≤ ∑ v ∈ Icc 1 J, |u v * m v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Icc 1 J, ε * |u v| := by
          apply Finset.sum_le_sum
          intro v hv
          rw [abs_mul]
          calc |u v| * |m v| ≤ |u v| * ε := mul_le_mul_of_nonneg_left (hε v hv) (abs_nonneg _)
            _ = ε * |u v| := by ring
      _ = ε * ∑ v ∈ Icc 1 J, |u v| := by rw [Finset.mul_sum]
      _ ≤ ε * M := mul_le_mul_of_nonneg_left hmass hε0
  rw [hsplit]
  calc |∑ v ∈ Icc 1 J, u v * m v + ∑ v ∈ Icc (J + 1) V, u v * m v|
      ≤ |∑ v ∈ Icc 1 J, u v * m v| + |∑ v ∈ Icc (J + 1) V, u v * m v| := abs_add_le _ _
    _ ≤ ε * M + T := add_le_add hhead htail

/-- The assembly for `E`. `G v = l v + lg v * m v` is the inner sum of ConvId; the head is compared with `c`
through `∑_{v ≤ J} u v`. -/
theorem coreE (u G l m lg : ℕ → ℝ) (J V : ℕ) (hJV : J ≤ V) (c ε M1 M2 T P : ℝ)
    (hG : ∀ v, G v = l v + lg v * m v)
    (hε : ∀ v ∈ Icc 1 J, |m v| ≤ ε ∧ |l v + 1| ≤ ε) (hε0 : 0 ≤ ε)
    (hlg : ∀ v ∈ Icc 1 J, 0 ≤ lg v)
    (hmass1 : ∑ v ∈ Icc 1 J, |u v| ≤ M1)
    (hmass2 : ∑ v ∈ Icc 1 J, |u v| * lg v ≤ M2)
    (htail : |∑ v ∈ Icc (J + 1) V, u v * G v| ≤ T)
    (hprod : |∑ v ∈ Icc 1 J, u v - c| ≤ P) :
    |-∑ v ∈ Icc 1 V, u v * G v - c| ≤ P + ε * (M1 + M2) + T := by
  have hsplit : ∑ v ∈ Icc 1 V, u v * G v =
      ∑ v ∈ Icc 1 J, u v * G v + ∑ v ∈ Icc (J + 1) V, u v * G v :=
    sum_split (fun v => u v * G v) hJV
  have hid : ∑ v ∈ Icc 1 J, u v * (G v + 1) = ∑ v ∈ Icc 1 J, u v * G v + ∑ v ∈ Icc 1 J, u v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hH : |∑ v ∈ Icc 1 J, u v * (G v + 1)| ≤ ε * (M1 + M2) := by
    calc |∑ v ∈ Icc 1 J, u v * (G v + 1)| ≤ ∑ v ∈ Icc 1 J, |u v * (G v + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Icc 1 J, (ε * |u v| + ε * (|u v| * lg v)) := by
          apply Finset.sum_le_sum
          intro v hv
          rw [abs_mul, hG v]
          obtain ⟨h1, h2⟩ := hε v hv
          have h3 := hlg v hv
          have h4 : |l v + lg v * m v + 1| ≤ ε + lg v * ε := by
            calc |l v + lg v * m v + 1| = |(l v + 1) + lg v * m v| := by
                  rw [show l v + lg v * m v + 1 = (l v + 1) + lg v * m v by ring]
              _ ≤ |l v + 1| + |lg v * m v| := abs_add_le _ _
              _ = |l v + 1| + lg v * |m v| := by rw [abs_mul, abs_of_nonneg h3]
              _ ≤ ε + lg v * ε := add_le_add h2 (mul_le_mul_of_nonneg_left h1 h3)
          calc |u v| * |l v + lg v * m v + 1| ≤ |u v| * (ε + lg v * ε) :=
                mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
            _ = ε * |u v| + ε * (|u v| * lg v) := by ring
      _ = ε * ∑ v ∈ Icc 1 J, |u v| + ε * ∑ v ∈ Icc 1 J, |u v| * lg v := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ε * M1 + ε * M2 :=
          add_le_add (mul_le_mul_of_nonneg_left hmass1 hε0) (mul_le_mul_of_nonneg_left hmass2 hε0)
      _ = ε * (M1 + M2) := by ring
  rw [hsplit]
  obtain ⟨a1, a2⟩ := abs_le.mp hprod
  obtain ⟨b1, b2⟩ := abs_le.mp hH
  obtain ⟨c1, c2⟩ := abs_le.mp htail
  rw [hid] at b1 b2
  rw [abs_le]
  constructor <;> linarith

/-- The final comparison of constants for `D`. -/
theorem finalD (L lgZ ε r CM CT : ℝ) (hlgZ0 : 0 ≤ lgZ) (hlgZL : lgZ ≤ L) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hCM : 0 ≤ CM) (hCT : 0 ≤ CT) :
    ε * (CM * lgZ) + CT * lgZ * r ≤ (CM + CT) * L * (ε + r) := by
  have hL : 0 ≤ L := le_trans hlgZ0 hlgZL
  have h1 : 0 ≤ CM * ε * (L - lgZ) := mul_nonneg (mul_nonneg hCM hε) (sub_nonneg.mpr hlgZL)
  have h2 : 0 ≤ CT * r * (L - lgZ) := mul_nonneg (mul_nonneg hCT hr) (sub_nonneg.mpr hlgZL)
  have h3 : 0 ≤ CM * L * r := mul_nonneg (mul_nonneg hCM hL) hr
  have h4 : 0 ≤ CT * L * ε := mul_nonneg (mul_nonneg hCT hL) hε
  have e : (CM + CT) * L * (ε + r) = CM * L * ε + CM * L * r + CT * L * ε + CT * L * r := by ring
  have e1 : CM * ε * (L - lgZ) = CM * L * ε - ε * (CM * lgZ) := by ring
  have e2 : CT * r * (L - lgZ) = CT * L * r - CT * lgZ * r := by ring
  rw [e]
  linarith

/-- The final comparison of constants for `E`. -/
theorem finalE (L Z cz lgZ lgN ε r CP CM CT : ℝ)
    (hL1 : 1 ≤ L) (hZ : 0 < Z) (hcz : 0 ≤ cz) (hlgZ0 : 0 ≤ lgZ) (hlgZL : lgZ ≤ L)
    (hlgN : 1 + lgN ≤ 3 * L) (hε : 0 ≤ ε) (hr : 0 ≤ r) (hCP : 0 ≤ CP) (hCM : 0 ≤ CM) (hCT : 0 ≤ CT) :
    (CP * ((1 + lgN) / Z) * cz + CP * lgZ * r) + ε * (CM * lgZ + CM * lgZ ^ 2) + CT * lgZ ^ 2 * r ≤
      (3 * CP + 2 * CM + CT) * (L / Z) * cz + (3 * CP + 2 * CM + CT) * L ^ 2 * (ε + r) := by
  have hL0 : 0 ≤ L := by linarith
  have hLZ : 0 ≤ L / Z := div_nonneg hL0 hZ.le
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hq1 : lgZ ≤ L ^ 2 := le_trans hlgZL hLL
  have hq2 : lgZ ^ 2 ≤ L ^ 2 := by nlinarith
  have e1 : CP * ((1 + lgN) / Z) * cz ≤ 3 * CP * (L / Z) * cz := by
    have h : (1 + lgN) / Z ≤ 3 * L / Z := div_le_div_of_nonneg_right hlgN hZ.le
    calc CP * ((1 + lgN) / Z) * cz ≤ CP * (3 * L / Z) * cz :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hCP) hcz
      _ = 3 * CP * (L / Z) * cz := by ring
  have e2 : CP * lgZ * r ≤ CP * L ^ 2 * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hCP) hr
  have e3 : ε * (CM * lgZ + CM * lgZ ^ 2) ≤ 2 * CM * L ^ 2 * ε := by
    have h : CM * lgZ + CM * lgZ ^ 2 ≤ 2 * CM * L ^ 2 := by nlinarith
    calc ε * (CM * lgZ + CM * lgZ ^ 2) ≤ ε * (2 * CM * L ^ 2) := mul_le_mul_of_nonneg_left h hε
      _ = 2 * CM * L ^ 2 * ε := by ring
  have e4 : CT * lgZ ^ 2 * r ≤ CT * L ^ 2 * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hCT) hr
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have f1 : 0 ≤ (2 * CM + CT) * (L / Z) * cz := mul_nonneg (mul_nonneg (by linarith) hLZ) hcz
  have f2 : 0 ≤ (3 * CP + CT) * L ^ 2 * ε := mul_nonneg (mul_nonneg (by linarith) hL2) hε
  have f3 : 0 ≤ (2 * CP + 2 * CM) * L ^ 2 * r := mul_nonneg (mul_nonneg (by linarith) hL2) hr
  have e : (3 * CP + 2 * CM + CT) * (L / Z) * cz + (3 * CP + 2 * CM + CT) * L ^ 2 * (ε + r) =
      3 * CP * (L / Z) * cz + (2 * CM + CT) * (L / Z) * cz + 2 * CM * L ^ 2 * ε +
        (3 * CP + CT) * L ^ 2 * ε + (CP + CT) * L ^ 2 * r + (2 * CP + 2 * CM) * L ^ 2 * r := by ring
  have e' : CP * L ^ 2 * r + CT * L ^ 2 * r = (CP + CT) * L ^ 2 * r := by ring
  rw [e]
  linarith

/-! ## The threshold and the exponents -/

/-- `2 L ≤ exp (L ^ a)` once `L ≥ 1` and `L^(a/2) ≥ 2/a + 1` (from `log L ≤ L^(a/2)/(a/2)`). -/
theorem two_mul_le_exp (L a : ℝ) (ha : 0 < a) (hL : 1 ≤ L) (hy : 2 / a + 1 ≤ L ^ (a / 2)) :
    2 * L ≤ Real.exp (L ^ a) := by
  have hL0 : 0 < L := by linarith
  have ha2 : 0 < a / 2 := by linarith
  have hy0 : 0 < L ^ (a / 2) := Real.rpow_pos_of_pos hL0 _
  have hya : L ^ a = (L ^ (a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  have hlog : Real.log L ≤ L ^ (a / 2) / (a / 2) := Real.log_le_rpow_div hL0.le ha2
  have hdiv : L ^ (a / 2) / (a / 2) = 2 / a * L ^ (a / 2) := by
    field_simp
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h2a : 0 < 2 / a := div_pos two_pos ha
  have hsq : 2 / a * L ^ (a / 2) + 1 ≤ (L ^ (a / 2)) ^ 2 := by
    have h1 : L ^ (a / 2) * (2 / a + 1) ≤ L ^ (a / 2) * L ^ (a / 2) := mul_le_mul_of_nonneg_left hy hy0.le
    nlinarith
  have key : Real.log 2 + Real.log L ≤ L ^ a := by
    rw [hya]
    linarith
  calc 2 * L = Real.exp (Real.log 2 + Real.log L) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hL0]
    _ ≤ Real.exp (L ^ a) := Real.exp_le_exp.mpr key

/-- The threshold: eventually in `x`, `x > 0`, `L ≥ 1`, `L^(1-κ) ≥ 2`, `L ≥ log cA` and
`L^((1-κ)/2) ≥ 2/(1-κ) + 1`. -/
theorem threshold (κ cA : ℝ) (hκ1 : κ < 1) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      0 < x ∧ 1 ≤ Real.log x ∧ 2 ≤ Real.log x ^ (1 - κ) ∧ Real.log cA ≤ Real.log x ∧
        2 / (1 - κ) + 1 ≤ Real.log x ^ ((1 - κ) / 2) := by
  have ha : 0 < 1 - κ := by linarith
  have ha2 : 0 < (1 - κ) / 2 := by linarith
  have hL : ∀ᶠ L : ℝ in Filter.atTop,
      1 ≤ L ∧ 2 ≤ L ^ (1 - κ) ∧ Real.log cA ≤ L ∧ 2 / (1 - κ) + 1 ≤ L ^ ((1 - κ) / 2) :=
    (Filter.eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop ha).eventually (Filter.eventually_ge_atTop 2)).and
        ((Filter.eventually_ge_atTop (Real.log cA)).and
          ((tendsto_rpow_atTop ha2).eventually (Filter.eventually_ge_atTop (2 / (1 - κ) + 1)))))
  have hx : ∀ᶠ x : ℝ in Filter.atTop,
      0 < x ∧ (1 ≤ Real.log x ∧ 2 ≤ Real.log x ^ (1 - κ) ∧ Real.log cA ≤ Real.log x ∧
        2 / (1 - κ) + 1 ≤ Real.log x ^ ((1 - κ) / 2)) :=
    (Filter.eventually_gt_atTop 0).and (Real.tendsto_log_atTop.eventually hL)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hx
  exact ⟨x0, fun x h => hx0 x h⟩

/-- `L^κ = L / L^(1-κ)` for `L > 0`. -/
theorem rpow_kappa (L κ : ℝ) (hL : 0 < L) : L ^ κ = L / L ^ (1 - κ) := by
  have h := Real.rpow_sub hL 1 (1 - κ)
  rw [Real.rpow_one] at h
  rw [← h]
  congr 1
  ring

/-- The facts about `x` alone, for `x` past the threshold. -/
theorem geomX (κ x : ℝ) (hκ0 : 0 < κ) (hx : 0 < x) (hL1 : 1 ≤ Real.log x)
    (hLa : 2 ≤ Real.log x ^ (1 - κ)) :
    Real.exp 2 ≤ Rough.Zc x κ ∧
    0 < Rough.Zc x κ ∧
    Real.log (Rough.Zc x κ) = Real.log x ^ (1 - κ) ∧
    0 ≤ Real.log (Rough.Zc x κ) ∧
    Real.log (Rough.Zc x κ) ≤ Real.log x ∧
    1 ≤ x ^ (1 / 5 : ℝ) ∧
    1 ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) ∧
    (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 10 : ℝ) ∧
    ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ ≤ ⌊x ^ (1 / 5 : ℝ)⌋₊ ∧
    (x ^ (1 / 5 : ℝ)) ^ (-(1 / (4 * Real.log (Rough.Zc x κ)))) = Real.exp (-(Real.log x ^ κ) / 20) ∧
    ((x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)) ^ (-(1 / (2 * Real.log (Rough.Zc x κ)))) =
      Real.exp (-(Real.log x ^ κ) / 20) := by
  have hL0 : 0 < Real.log x := by linarith
  have hZ : Rough.Zc x κ = Real.exp (Real.log x ^ (1 - κ)) := rfl
  have hlogZ : Real.log (Rough.Zc x κ) = Real.log x ^ (1 - κ) := by rw [hZ, Real.log_exp]
  have hLa0 : 0 < Real.log x ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  have hLa0' : Real.log x ^ (1 - κ) ≠ 0 := ne_of_gt hLa0
  have hx1 : 1 ≤ x := by
    by_contra h
    have := Real.log_neg hx (not_le.mp h)
    linarith
  have hU1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hU0 : 0 < x ^ (1 / 5 : ℝ) := by linarith
  have hW1 : 1 ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow hU1 (by norm_num)
  have hWx : (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul hx.le]
    norm_num
  have hWU : (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    calc (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) ≤ (x ^ (1 / 5 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      _ = x ^ (1 / 5 : ℝ) := Real.rpow_one _
  have hk := rpow_kappa (Real.log x) κ hL0
  refine ⟨?_, Real.exp_pos _, hlogZ, ?_, ?_, hU1, hW1, hWx, Nat.floor_le_floor hWU, ?_, ?_⟩
  · rw [hZ]
    exact Real.exp_le_exp.mpr hLa
  · rw [hlogZ]
    exact hLa0.le
  · rw [hlogZ]
    calc Real.log x ^ (1 - κ) ≤ Real.log x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = Real.log x := Real.rpow_one _
  · rw [hlogZ, Real.rpow_def_of_pos hU0, Real.log_rpow hx]
    congr 1
    rw [hk]
    field_simp
    ring
  · rw [hWx, hlogZ, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx _), Real.log_rpow hx]
    congr 1
    rw [hk]
    field_simp
    ring

/-- The facts about `N`, for `x` past the threshold and `1 ≤ N ≤ cA x`. -/
theorem geomN (κ cA x : ℝ) (N : ℕ) (hκ1 : κ < 1) (hcA : 0 < cA) (hx : 0 < x) (hL1 : 1 ≤ Real.log x)
    (hLcA : Real.log cA ≤ Real.log x) (hy : 2 / (1 - κ) + 1 ≤ Real.log x ^ ((1 - κ) / 2))
    (hN1 : 1 ≤ N) (hNx : (N : ℝ) ≤ cA * x) :
    Real.log N ≤ Rough.Zc x κ ∧ 1 + Real.log N ≤ 3 * Real.log x := by
  have ha : 0 < 1 - κ := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2L : 2 * Real.log x ≤ Rough.Zc x κ := two_mul_le_exp (Real.log x) (1 - κ) ha hL1 hy
  have hlogN : Real.log N ≤ Real.log cA + Real.log x := by
    calc Real.log N ≤ Real.log (cA * x) := Real.log_le_log hN0 hNx
      _ = Real.log cA + Real.log x := Real.log_mul (ne_of_gt hcA) (ne_of_gt hx)
  constructor
  · linarith
  · linarith

/-- `cZ` is nonnegative. -/
theorem cZ_nonneg (Z : ℝ) : 0 ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  rw [Finset.mem_filter] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  apply div_nonneg <;> linarith

/-- For `v ∈ Icc 1 ⌊U^(1/2)⌋₊` with `U = x^(1/5)`, the cutoff `U/v` is at least `x^(1/10)`. -/
theorem head_cut (x : ℝ) (hx : 0 < x) (v : ℕ) (hv : v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊) :
    x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 5 : ℝ) / (v : ℝ) := by
  rw [Finset.mem_Icc] at hv
  have hU0 : 0 < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hx _
  have hW0 : 0 ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hU0.le _
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv.1
  have hvW : (v : ℝ) ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
    le_trans (by exact_mod_cast hv.2) (Nat.floor_le hW0)
  have hUW : x ^ (1 / 5 : ℝ) / (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_sub hU0 1 (1 / 2)
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hWx : (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul hx.le]
    norm_num
  calc x ^ (1 / 10 : ℝ) = x ^ (1 / 5 : ℝ) / (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hUW, hWx]
    _ ≤ x ^ (1 / 5 : ℝ) / (v : ℝ) := div_le_div_of_nonneg_left hU0.le (by linarith) hvW

/-! ## AsmD -/

/-- n41: `AsmD` from ConvId (n27), UMass (n29) and Tail (n38). -/
theorem asmD_of (hC : RoughPlan.ConvId) (hM : RoughPlan.UMass) (hT : RoughPlan.Tail) :
    RoughPlan.AsmD := by
  intro hPNT κ cA hκ0 hκ1 hcA
  obtain ⟨CM, hCM⟩ := hM
  obtain ⟨CT, hCT⟩ := hT hPNT
  obtain ⟨x0, hx0⟩ := threshold κ cA hκ1
  refine ⟨max CM 0 + max CT 0, x0, ?_⟩
  intro x hx N hN1 hNx ε hε
  obtain ⟨hxpos, hL1, hLa, hLcA, hy⟩ := hx0 x hx
  obtain ⟨hZ2, hZ0, hlogZ, hlogZ0, hlogZL, hU1, hW1, hWx, hJV, hr4, hr2⟩ :=
    geomX κ x hκ0 hxpos hL1 hLa
  obtain ⟨hlogN, h3L⟩ := geomN κ cA x N hκ1 hcA hxpos hL1 hLcA hy hN1 hNx
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (x ^ (1 / 10 : ℝ)) le_rfl)
  have hr0 : 0 ≤ Real.exp (-(Real.log x ^ κ) / 20) := (Real.exp_pos _).le
  have hσ : 0 ≤ 1 / (2 * Real.log (Rough.Zc x κ)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two hlogZ0)
  have hmassJ := (hCM (Rough.Zc x κ) hZ2 N hN1 hlogN ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).1
  have hmass : ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v| ≤
      max CM 0 * Real.log (Rough.Zc x κ) := by
    calc ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v|
        ≤ ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
            |RoughPlan.u (Rough.Zc x κ) N v| * (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hv1 hσ)
      _ ≤ CM * Real.log (Rough.Zc x κ) := hmassJ
      _ ≤ max CM 0 * Real.log (Rough.Zc x κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0
  have htail0 := (hCT (Rough.Zc x κ) (x ^ (1 / 5 : ℝ)) hZ2 hU1 N hN1 hlogN).1
  rw [hr4] at htail0
  have htail : |∑ v ∈ Icc (⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 5 : ℝ)⌋₊,
      RoughPlan.u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
      max CT 0 * Real.log (Rough.Zc x κ) * Real.exp (-(Real.log x ^ κ) / 20) :=
    le_trans htail0
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0) hr0)
  have hhead : ∀ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
      |∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε :=
    fun v hv => hε _ (head_cut x hxpos v hv)
  rw [hC.2.2.1 x κ N]
  have key := coreD (fun v => RoughPlan.u (Rough.Zc x κ) N v)
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
    _ _ hJV ε _ _ hhead hε0 hmass htail
  refine le_trans key ?_
  exact finalD (Real.log x) (Real.log (Rough.Zc x κ)) ε _ (max CM 0) (max CT 0) hlogZ0 hlogZL hε0 hr0
    (le_max_right _ _) (le_max_right _ _)

/-! ## AsmE -/

/-- n42: `AsmE` from ConvId (n27), UMass (n29), Tail (n38) and UProdTrunc (n40). -/
theorem asmE_of (hC : RoughPlan.ConvId) (hM : RoughPlan.UMass) (hT : RoughPlan.Tail)
    (hP : RoughPlan.UProdTrunc) : RoughPlan.AsmE := by
  intro hPNT κ cA hκ0 hκ1 hcA
  obtain ⟨CM, hCM⟩ := hM
  obtain ⟨CT, hCT⟩ := hT hPNT
  obtain ⟨CP, hCP⟩ := hP
  obtain ⟨x0, hx0⟩ := threshold κ cA hκ1
  refine ⟨3 * max CP 0 + 2 * max CM 0 + max CT 0, x0, ?_⟩
  intro x hx N hN1 hNx ε hε
  obtain ⟨hxpos, hL1, hLa, hLcA, hy⟩ := hx0 x hx
  obtain ⟨hZ2, hZ0, hlogZ, hlogZ0, hlogZL, hU1, hW1, hWx, hJV, hr4, hr2⟩ :=
    geomX κ x hκ0 hxpos hL1 hLa
  obtain ⟨hlogN, h3L⟩ := geomN κ cA x N hκ1 hcA hxpos hL1 hLcA hy hN1 hNx
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (x ^ (1 / 10 : ℝ)) le_rfl).1
  have hr0 : 0 ≤ Real.exp (-(Real.log x ^ κ) / 20) := (Real.exp_pos _).le
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hσ : 0 ≤ 1 / (2 * Real.log (Rough.Zc x κ)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two hlogZ0)
  obtain ⟨hmassJ1, hmassJ2⟩ :=
    hCM (Rough.Zc x κ) hZ2 N hN1 hlogN ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊
  have hmass1 : ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v| ≤
      max CM 0 * Real.log (Rough.Zc x κ) := by
    calc ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v|
        ≤ ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
            |RoughPlan.u (Rough.Zc x κ) N v| * (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hv1 hσ)
      _ ≤ CM * Real.log (Rough.Zc x κ) := hmassJ1
      _ ≤ max CM 0 * Real.log (Rough.Zc x κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0
  have hmass2 : ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
      |RoughPlan.u (Rough.Zc x κ) N v| * Real.log (v : ℝ) ≤
      max CM 0 * Real.log (Rough.Zc x κ) ^ 2 := by
    calc ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
          |RoughPlan.u (Rough.Zc x κ) N v| * Real.log (v : ℝ)
        ≤ ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
            |RoughPlan.u (Rough.Zc x κ) N v| * (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) *
              Real.log (v : ℝ) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          have hs : 1 ≤ (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) := Real.one_le_rpow hv1 hσ
          have hl : 0 ≤ Real.log (v : ℝ) := Real.log_natCast_nonneg v
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hs) hl
      _ ≤ CM * Real.log (Rough.Zc x κ) ^ 2 := hmassJ2
      _ ≤ max CM 0 * Real.log (Rough.Zc x κ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have htail0 := (hCT (Rough.Zc x κ) (x ^ (1 / 5 : ℝ)) hZ2 hU1 N hN1 hlogN).2
  rw [hr4] at htail0
  have htail : |∑ v ∈ Icc (⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 5 : ℝ)⌋₊,
      RoughPlan.u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ)| ≤
      max CT 0 * Real.log (Rough.Zc x κ) ^ 2 * Real.exp (-(Real.log x ^ κ) / 20) :=
    le_trans htail0
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hr0)
  have hprod0 := hCP (Rough.Zc x κ) hZ2 N hN1 hlogN ((x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)) hW1
  rw [hr2] at hprod0
  have hprod : |∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, RoughPlan.u (Rough.Zc x κ) N v -
        Rough.cZ (Rough.Zc x κ)| ≤
      max CP 0 * ((1 + Real.log (N : ℝ)) / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
        max CP 0 * Real.log (Rough.Zc x κ) * Real.exp (-(Real.log x ^ κ) / 20) := by
    refine le_trans hprod0 (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) hZ0.le)) (cZ_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0) hr0
  have hhead : ∀ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
      |∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
      |∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε :=
    fun v hv => hε _ (head_cut x hxpos v hv)
  have hG : ∀ v : ℕ,
      ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ) =
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) +
          Real.log (v : ℝ) *
            ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
    intro v
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hlg : ∀ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, 0 ≤ Real.log (v : ℝ) :=
    fun v _ => Real.log_natCast_nonneg v
  rw [hC.2.2.2 x κ N]
  have key := coreE (fun v => RoughPlan.u (Rough.Zc x κ) N v)
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ))
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ))
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
    (fun v => Real.log (v : ℝ))
    _ _ hJV (Rough.cZ (Rough.Zc x κ)) ε _ _ _ _ hG hhead hε0 hlg hmass1 hmass2 htail hprod
  refine le_trans key ?_
  exact finalE (Real.log x) (Rough.Zc x κ) (Rough.cZ (Rough.Zc x κ)) (Real.log (Rough.Zc x κ))
    (Real.log (N : ℝ)) ε _ (max CP 0) (max CM 0) (max CT 0) hL1 hZ0 (cZ_nonneg _) hlogZ0 hlogZL h3L hε0 hr0
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

end AsmDE933
end SourceAsmDE933


-- 原模块 ConvIdP919
section SourceConvIdP919
/-!
Probe: `RoughPlan.UPins → RoughPlan.ConvId` (node n27 from node n26), to measure its Lean price.
Not a gate submission. Uses UPins only through its frozen statement.
-/

open Finset

namespace P919C

/-! ## ConvId -/

/-- `u` as an arithmetic function -/
noncomputable def UA (Z : ℝ) (N : ℕ) : ArithmeticFunction ℝ := ⟨RoughPlan.u Z N, by simp [RoughPlan.u]⟩

/-- `g(n) = μ(n)/n` -/
noncomputable def GA : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ), by simp⟩

/-- `f(d) = [(d,N)=1] R_Z(d) μ(d)/φ(d)` -/
noncomputable def FA (Z : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if Nat.Coprime d N then
      ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) else 0, by simp⟩

/-- `u(v) log v` -/
noncomputable def ULA (Z : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun v => RoughPlan.u Z N v * Real.log v, by simp⟩

/-- `g(n) log n` -/
noncomputable def GLA : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * Real.log n, by simp⟩

@[simp] lemma UA_apply (Z : ℝ) (N v : ℕ) : UA Z N v = RoughPlan.u Z N v := rfl
@[simp] lemma GA_apply (n : ℕ) : GA n = ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := rfl
@[simp] lemma ULA_apply (Z : ℝ) (N v : ℕ) : ULA Z N v = RoughPlan.u Z N v * Real.log v := rfl
@[simp] lemma GLA_apply (n : ℕ) :
    GLA n = ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * Real.log n := rfl
lemma FA_apply (Z : ℝ) (N d : ℕ) : FA Z N d = if Nat.Coprime d N then
      ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) else 0 := rfl

lemma UA_mult (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) : (UA Z N).IsMultiplicative :=
  ⟨by simp [(hU.1 Z N).2], fun {m n} hmn => by simp [hU.2.2.1 Z N m n hmn]⟩

lemma GA_mult : GA.IsMultiplicative := by
  refine ⟨by simp, fun {m n} hmn => ?_⟩
  simp only [GA_apply, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
    Int.cast_mul, Nat.cast_mul]
  rw [mul_div_mul_comm]

lemma RZ_mul (Z : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    ArcsMS.RZ Z (m * n) = ArcsMS.RZ Z m * ArcsMS.RZ Z n := by
  unfold ArcsMS.RZ
  rw [Nat.Coprime.primeFactors_mul hmn]
  by_cases h1 : ∀ p ∈ m.primeFactors, Z < (p : ℝ)
  · by_cases h2 : ∀ p ∈ n.primeFactors, Z < (p : ℝ)
    · rw [ite_eq_left (Finset.forall_mem_union.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (fun h => h2 (Finset.forall_mem_union.1 h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (Finset.forall_mem_union.1 h).1), ite_eq_right h1, zero_mul]

lemma FA_mult (Z : ℝ) (N : ℕ) : (FA Z N).IsMultiplicative := by
  refine ⟨by simp [FA_apply, ArcsMS.RZ], fun {m n} hmn => ?_⟩
  simp only [FA_apply]
  rw [RZ_mul Z hmn, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
    Nat.totient_mul hmn]
  by_cases hm : Nat.Coprime m N
  · by_cases hn : Nat.Coprime n N
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.2 ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn]
      push_cast
      ring
    · rw [ite_eq_right (fun h => hn (Nat.coprime_mul_iff_left.1 h).2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm (Nat.coprime_mul_iff_left.1 h).1), ite_eq_right hm, zero_mul]

/-- the convolution at a prime power of exponent `m + 1` -/
lemma UG_pp (Z : ℝ) (N p m : ℕ) (hp : p.Prime) :
    (UA Z N * GA) (p ^ (m + 1)) =
      RoughPlan.u Z N (p ^ (m + 1)) - RoughPlan.u Z N (p ^ m) / p := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => UA Z N a * GA b), Nat.sum_divisors_prime_pow hp,
    sum_range_succ, sum_range_succ, sum_eq_zero]
  · have h1 : p ^ (m + 1) / p ^ m = p := by
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
    have h2 : p ^ (m + 1) / p ^ (m + 1) = 1 := Nat.div_self (pow_pos hp.pos _)
    rw [h1, h2]
    simp [ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro i hi
    rw [mem_range] at hi
    have hdiv : p ^ (m + 1) / p ^ i = p ^ (m + 1 - i) := Nat.pow_div (by omega) hp.pos
    have hj : m + 1 - i ≠ 1 := by omega
    have hj0 : m + 1 - i ≠ 0 := by omega
    rw [hdiv, GA_apply, ArithmeticFunction.moebius_apply_prime_pow hp hj0, ite_eq_right hj]
    simp

/-- the local identity `f(p^k) = (u * g)(p^k)` -/
lemma local_pp (hU : RoughPlan.UPins) (Z : ℝ) (N p k : ℕ) (hp : p.Prime) :
    FA Z N (p ^ k) = (UA Z N * GA) (p ^ k) := by
  rcases k with _ | m
  · simp [(FA_mult Z N).map_one, ((UA_mult hU Z N).mul GA_mult).map_one]
  rw [UG_pp Z N p m hp, hU.2.1 Z N p (m + 1) hp (by omega)]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hmem : p ∈ (p ^ (m + 1)).primeFactors := by
    rw [Nat.primeFactors_prime_pow (by omega) hp]; exact mem_singleton_self p
  by_cases hT : (p : ℝ) ≤ Z ∨ p ∣ N
  · have hF : FA Z N (p ^ (m + 1)) = 0 := by
      rw [FA_apply]
      split_ifs with hc
      · rcases hT with hZ | hN
        · have hR : ArcsMS.RZ Z (p ^ (m + 1)) = 0 := by
            unfold ArcsMS.RZ
            rw [ite_eq_right]
            intro h
            exact absurd (h p hmem) (not_lt.2 hZ)
          rw [hR, zero_mul, zero_div]
        · exact absurd hN ((Nat.Prime.coprime_iff_not_dvd hp).1
            (Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hc))
      · rfl
    have hu : RoughPlan.u Z N (p ^ m) = ((p : ℝ) ^ m)⁻¹ := by
      rcases m with _ | m
      · simp [(hU.1 Z N).2]
      · rw [hU.2.1 Z N p (m + 1) hp (by omega)]; simp [hT]
    rw [hF, hu, ite_eq_left hT]
    field_simp
    ring
  · have hZ : Z < (p : ℝ) := by push Not at hT; exact hT.1
    have hN : ¬ p ∣ N := by push Not at hT; exact hT.2
    have hc : Nat.Coprime (p ^ (m + 1)) N :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
    have hR : ArcsMS.RZ Z (p ^ (m + 1)) = 1 := by
      unfold ArcsMS.RZ
      rw [ite_eq_left]
      intro q hq
      rw [Nat.primeFactors_prime_pow (by omega) hp, mem_singleton] at hq
      rw [hq]; exact hZ
    rw [FA_apply, ite_eq_left hc, hR, Nat.totient_prime_pow hp (by omega),
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    rw [ite_eq_right hT]
    rcases m with _ | m
    · rw [ite_eq_left rfl]
      simp only [zero_add, pow_zero, pow_one, Nat.sub_self, one_mul, (hU.1 Z N).2, Int.cast_neg, Int.cast_one]
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      field_simp
      ring
    · rw [hU.2.1 Z N p (m + 1) hp (by omega), ite_eq_right (by omega : m + 1 + 1 ≠ 1)]
      simp only [ite_eq_right hT, Int.cast_zero, mul_zero, zero_div]
      rw [pow_succ (p : ℝ) (m + 1)]
      field_simp
      ring

theorem FA_eq (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) : FA Z N = UA Z N * GA :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (FA_mult Z N) _
    ((UA_mult hU Z N).mul GA_mult)).2 fun p k hp => local_pp hU Z N p k hp

lemma Icc_one (M : ℕ) : Icc 1 M = Ioc 0 M := by ext; simp; omega

theorem conv1 (hU : RoughPlan.UPins) (U Z : ℝ) (N : ℕ) :
    ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) =
      ∑ v ∈ Icc 1 ⌊U⌋₊, RoughPlan.u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
  rw [sum_filter, sum_congr rfl fun d _ => (FA_apply Z N d).symm, Icc_one, FA_eq hU,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.floor_div_natCast, Icc_one]
  simp

/-- `f(d) log d = ((u log) * g)(d) + (u * (g log))(d)` -/
lemma FL_eq (hU : RoughPlan.UPins) (Z : ℝ) (N d : ℕ) :
    FA Z N d * Real.log d = (ULA Z N * GA) d + (UA Z N * GLA) d := by
  rw [FA_eq hU, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨hx, hd⟩ := hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hx ▸ hd)
  have h2 : x.2 ≠ 0 := right_ne_zero_of_mul (hx ▸ hd)
  rw [← hx, Nat.cast_mul, Real.log_mul (by exact_mod_cast h1) (by exact_mod_cast h2)]
  simp only [UA_apply, GA_apply, ULA_apply, GLA_apply]
  ring

theorem conv2 (hU : RoughPlan.UPins) (U Z : ℝ) (N : ℕ) :
    -∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ) =
      -∑ v ∈ Icc 1 ⌊U⌋₊, RoughPlan.u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ) := by
  congr 1
  have hL : ∀ d : ℕ, (if Nat.Coprime d N then
      ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ)
        else 0) = (ULA Z N * GA) d + (UA Z N * GLA) d := by
    intro d
    rw [← FL_eq hU, FA_apply]
    split_ifs <;> ring
  rw [sum_filter, sum_congr rfl fun d _ => hL d, sum_add_distrib, Icc_one,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.floor_div_natCast, Icc_one]
  simp only [ULA_apply, UA_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [GA_apply, GLA_apply]
  ring

/-- ConvId from UPins (to be submitted with `--uses n26`). -/
theorem convid_of (hU : RoughPlan.UPins) : RoughPlan.ConvId :=
  ⟨conv1 hU, conv2 hU, fun x κ N => conv1 hU _ _ _,
    fun x κ N => by unfold Rough.Esum; exact conv2 hU _ _ _⟩

end P919C
end SourceConvIdP919


-- 原模块 LogBound932
section SourceLogBound932
open Finset
namespace LogBound932

lemma sum_eq_zero_below_two (t : ℝ) (ht : t < 2) :
    (∑ n ∈ Icc 1 ⌊t⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) = 0 := by
  apply sum_eq_zero
  intro n hn
  have hf : ⌊t⌋₊ < 2 := (Nat.floor_lt' (by norm_num : (2 : ℕ) ≠ 0)).2 ht
  have hn1 : n = 1 := by have := mem_Icc.mp hn; omega
  simp [hn1]

/-- A uniform bound for every real cutoff, using only the frozen rate statement. -/
theorem main (hr : RoughPlan.MuLogOverN) : RoughPlan.LogBound := by
  intro hp
  obtain ⟨C, hC⟩ := hr.2 hp 1 zero_lt_one
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(max C 0) * (Real.log 2)⁻¹ + 1, fun t => ?_⟩
  by_cases ht : 2 ≤ t
  · have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlogpos : 0 < Real.log t := hl2.trans_le hlog
    have hinv : (Real.log t)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hl2 hlog
    have hrate := hC t ht
    rw [Real.rpow_neg_one] at hrate
    have hbound : |(∑ n ∈ Icc 1 ⌊t⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) + 1| ≤
        (max C 0) * (Real.log 2)⁻¹ :=
      hrate.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hlogpos.le)).trans
        (mul_le_mul_of_nonneg_left hinv (le_max_right C 0)))
    have htri := abs_sub ((∑ n ∈ Icc 1 ⌊t⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) + 1) (1 : ℝ)
    simp only [add_sub_cancel_right, abs_one] at htri
    exact htri.trans (add_le_add hbound (le_refl (1 : ℝ)))
  · rw [sum_eq_zero_below_two t (lt_of_not_ge ht), abs_zero]
    positivity

end LogBound932
end SourceLogBound932


-- 原模块 MuCauchy927
section SourceMuCauchy927
namespace MuCauchy927

open Finset MeasureTheory
open scoped Topology

noncomputable def mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)
noncomputable def M (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, mu n

lemma sum_zero (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊, mu n) = M x := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons]
  simp [mu, M, ← Icc_add_one_left_eq_Ioc]

lemma partial_bound {f F p : ℝ → ℝ} {K t T : ℝ}
    (ht : 2 ≤ t) (htT : t ≤ T)
    (hf : ∀ u ∈ Set.Icc t T, DifferentiableAt ℝ f u)
    (hdf : IntegrableOn (deriv f) (Set.Icc t T))
    (hF : ∀ u ∈ Set.Icc t T, HasDerivAt F (-p u) u)
    (hp : ContinuousOn p (Set.Icc t T))
    (hend : ∀ u ∈ Set.Icc t T, |f u * M u| ≤ K * F u)
    (hint : ∀ u ∈ Set.Icc t T, |deriv f u * M u| ≤ K * p u) :
    |(∑ n ∈ Icc 1 ⌊T⌋₊, f n * mu n) -
      ∑ n ∈ Icc 1 ⌊t⌋₊, f n * mu n| ≤ (2 * K) * F t := by
  have hsum : (∑ n ∈ Icc 1 ⌊T⌋₊, f n * mu n) -
      (∑ n ∈ Icc 1 ⌊t⌋₊, f n * mu n) = ∑ n ∈ Ioc ⌊t⌋₊ ⌊T⌋₊, f n * mu n := by
    have h := sum_Ioc_consecutive (fun n : ℕ => f n * mu n)
      (Nat.zero_le ⌊t⌋₊) (Nat.floor_le_floor htT)
    simp only [← Icc_add_one_left_eq_Ioc, Nat.zero_add] at h ⊢
    linarith
  have hab := sum_mul_eq_sub_sub_integral_mul mu (show 0 ≤ t by linarith) htT hf hdf
  simp_rw [sum_zero] at hab
  rw [← intervalIntegral.integral_of_le htT] at hab
  have hpint : IntervalIntegrable p volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).2 hp.integrableOn_Icc
  have hFi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (hu : u ∈ Set.uIcc t T) =>
      hF u (by simpa only [Set.uIcc_of_le htT] using hu)) hpint.neg
  rw [intervalIntegral.integral_neg] at hFi
  have hbound : |∫ u in t..T, deriv f u * M u| ≤ ∫ u in t..T, K * p u := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_of_norm_le (f := fun u => deriv f u * M u) htT
        (Filter.Eventually.of_forall (fun u hu => by
          simpa only [Real.norm_eq_abs] using hint u ⟨hu.1.le, hu.2⟩))
        (hpint.const_mul K))
  rw [intervalIntegral.integral_const_mul] at hbound
  have htri : |f T * M T - f t * M t - ∫ u in t..T, deriv f u * M u| ≤
      |f T * M T| + |f t * M t| + |∫ u in t..T, deriv f u * M u| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hFi' : (∫ u in t..T, p u) = F t - F T := by linarith
  rw [hFi'] at hbound
  rw [hsum, hab]
  nlinarith [hend T ⟨htT, le_rfl⟩, hend t ⟨le_rfl, htT⟩]

lemma f0_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => 1 / x) (-1 / u ^ 2) u := by
  simpa only [neg_div, one_div] using (hasDerivAt_inv hu.ne')

lemma f1_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Real.log x / x) ((1 - Real.log u) / u ^ 2) u := by
  have h := (Real.hasDerivAt_log hu.ne').div (hasDerivAt_id u) hu.ne'
  convert h using 1
  · rfl
  · dsimp
    rw [inv_mul_cancel₀ hu.ne', mul_one]

noncomputable def w (j : Bool) (x : ℝ) : ℝ := if j then Real.log x / x else 1 / x
noncomputable def dw (j : Bool) (x : ℝ) : ℝ := if j then (1 - Real.log x) / x ^ 2 else -1 / x ^ 2

lemma w_deriv (j : Bool) {u : ℝ} (hu : 0 < u) : HasDerivAt (w j) (dw j u) u := by
  cases j
  · exact f0_deriv hu
  · exact f1_deriv hu

lemma dw_cont (j : Bool) {t T : ℝ} (ht : 2 ≤ t) : ContinuousOn (dw j) (Set.Icc t T) := by
  intro u hu
  have hu0 : u ≠ 0 := by linarith [hu.1]
  apply ContinuousAt.continuousWithinAt
  cases j
  · exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)
  · exact (continuousAt_const.sub (Real.continuousAt_log hu0)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)

lemma w_bounds (j : Bool) {u : ℝ} (hu : 2 ≤ u) :
    |w j u| ≤ (1 + Real.log u) / u ∧ |dw j u| ≤ (1 + Real.log u) / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
  cases j <;> dsimp [w, dw]
  · constructor
    · rw [abs_div, abs_one, abs_of_pos hu0]
      exact div_le_div_of_nonneg_right (by linarith) hu0.le
    · rw [abs_div, abs_neg, abs_one, abs_of_pos hu2]
      exact div_le_div_of_nonneg_right (by linarith) hu2.le
  · constructor
    · rw [abs_div, abs_of_nonneg hL, abs_of_pos hu0]
      exact div_le_div_of_nonneg_right (by linarith) hu0.le
    · rw [abs_div, abs_of_pos hu2]
      exact div_le_div_of_nonneg_right
        (by simpa only [abs_one, abs_of_nonneg hL] using abs_sub (1 : ℝ) (Real.log u)) hu2.le

lemma weights_bound {F p : ℝ → ℝ} {K t T : ℝ}
    (ht : 2 ≤ t) (htT : t ≤ T)
    (hF : ∀ u ∈ Set.Icc t T, HasDerivAt F (-p u) u)
    (hp : ContinuousOn p (Set.Icc t T))
    (hend : ∀ u ∈ Set.Icc t T, (1 + Real.log u) / u * |M u| ≤ K * F u)
    (hint : ∀ u ∈ Set.Icc t T, (1 + Real.log u) / u ^ 2 * |M u| ≤ K * p u)
    (j : Bool) :
    |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
      ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ (2 * K) * F t := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc t T) : deriv (w j) u = dw j u :=
    (w_deriv j (by linarith [hu.1])).deriv
  apply partial_bound ht htT
    (fun u hu => (w_deriv j (by linarith [hu.1])).differentiableAt)
  · exact ((dw_cont j ht).congr (fun u hu => hd u hu)).integrableOn_Icc
  · exact hF
  · exact hp
  · intro u hu
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (w_bounds j (by linarith [hu.1])).1 (abs_nonneg _)).trans (hend u hu)
  · intro u hu
    rw [hd u hu, abs_mul]
    exact (mul_le_mul_of_nonneg_right (w_bounds j (by linarith [hu.1])).2 (abs_nonneg _)).trans (hint u hu)

lemma rate_weights {r F p : ℝ → ℝ} {D K : ℝ}
    (hM : ∀ u : ℝ, 2 ≤ u → |M u| ≤ D * u * r u)
    (he : ∀ u : ℝ, 2 ≤ u → D * (1 + Real.log u) * r u ≤ K * F u)
    (hi : ∀ u : ℝ, 2 ≤ u → D * (1 + Real.log u) * r u ≤ K * p u * u)
    (hF : ∀ u : ℝ, 2 ≤ u → HasDerivAt F (-p u) u)
    (hp : ∀ t T : ℝ, 2 ≤ t → ContinuousOn p (Set.Icc t T))
    {t T : ℝ} (ht : 2 ≤ t) (htT : t ≤ T) (j : Bool) :
    |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
      ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ (2 * K) * F t := by
  apply weights_bound ht htT (fun u hu => hF u (by linarith [hu.1])) (hp t T ht)
  · intro u hu
    have hu2 : 2 ≤ u := ht.trans hu.1
    have hu0 : 0 < u := by linarith
    have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    calc
      (1 + Real.log u) / u * |M u| ≤
          (1 + Real.log u) / u * (D * u * r u) :=
        mul_le_mul_of_nonneg_left (hM u hu2) (by positivity)
      _ = D * (1 + Real.log u) * r u := by field_simp
      _ ≤ K * F u := he u hu2
  · intro u hu
    have hu2 : 2 ≤ u := ht.trans hu.1
    have hu0 : 0 < u := by linarith
    have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    calc
      (1 + Real.log u) / u ^ 2 * |M u| ≤
          (1 + Real.log u) / u ^ 2 * (D * u * r u) :=
        mul_le_mul_of_nonneg_left (hM u hu2) (by positivity)
      _ = (D * (1 + Real.log u) * r u) / u := by field_simp
      _ ≤ (K * p u * u) / u := div_le_div_of_nonneg_right (hi u hu2) hu0.le
      _ = K * p u := mul_div_cancel_right₀ _ hu0.ne'

end MuCauchy927
end SourceMuCauchy927


-- 原模块 Pnt927
section SourcePnt927
namespace MuCauchy927
open Finset MeasureTheory
open scoped Topology

noncomputable def PF (A x : ℝ) : ℝ := Real.log x ^ (-A)
noncomputable def Pp (A x : ℝ) : ℝ := A * Real.log x ^ (-A - 1) / x

lemma PF_deriv {A u : ℝ} (hu : 2 ≤ u) : HasDerivAt (PF A) (-Pp A u) u := by
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log u := Real.log_pos (by linarith)
  have hd := (Real.hasDerivAt_log hu0.ne').rpow_const (p := -A) (Or.inl hL.ne')
  convert hd using 1
  · rfl
  · dsimp [Pp]
    ring

lemma Pp_cont (A : ℝ) {t T : ℝ} (ht : 2 ≤ t) : ContinuousOn (Pp A) (Set.Icc t T) := by
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hL : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.mul ((Real.continuousAt_log hu0.ne').rpow_const
    (Or.inl hL.ne'))).div continuousAt_id hu0.ne'

lemma pnt_scalar {A L : ℝ} (hA : 0 < A) (hL : Real.log 2 ≤ L) :
    (1 + L) * L ^ (-(A + 2)) ≤
      ((1 + Real.log 2) / (Real.log 2) ^ 2) * L ^ (-A) ∧
    (1 + L) * L ^ (-(A + 2)) ≤
      ((1 + 1 / Real.log 2) / A) * (A * L ^ (-A - 1)) := by
  have hh : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL0 : 0 < L := hh.trans_le hL
  have hpow : L ^ (-(A + 2)) = L ^ (-A) / L ^ 2 := by
    rw [show -(A + 2) = -A - (2 : ℝ) by ring, Real.rpow_sub hL0, Real.rpow_two]
  have hpow1 : L ^ (-A - 1) = L ^ (-A) / L := by
    rw [Real.rpow_sub hL0, Real.rpow_one]
  rw [hpow, hpow1]
  have h_inv : 1 / L ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hh hL
  have h_inv2 : 1 / L ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hh) (pow_le_pow_left₀ hh.le hL 2)
  have hp0 : 0 ≤ L ^ (-A) := (Real.rpow_pos_of_pos hL0 _).le
  constructor
  · have hscalar : (1 + L) / L ^ 2 ≤ (1 + Real.log 2) / (Real.log 2) ^ 2 := by
      calc
        (1 + L) / L ^ 2 = 1 / L ^ 2 + 1 / L := by field_simp
        _ ≤ 1 / (Real.log 2) ^ 2 + 1 / Real.log 2 := add_le_add h_inv2 h_inv
        _ = (1 + Real.log 2) / (Real.log 2) ^ 2 := by field_simp
    convert mul_le_mul_of_nonneg_right hscalar hp0 using 1; ring
  · have hscalar : (1 + L) / L ≤ 1 + 1 / Real.log 2 := by
      calc
        (1 + L) / L = 1 + 1 / L := by field_simp; ring
        _ ≤ 1 + 1 / Real.log 2 := by linarith
    have h := mul_le_mul_of_nonneg_right hscalar (div_nonneg hp0 hL0.le)
    convert h using 1 <;> field_simp

theorem pnt_weights (hP : ArcsMS.MuPNT) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ t T : ℝ, 2 ≤ t → t ≤ T → ∀ j : Bool,
      |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
        ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ C * PF A t := by
  obtain ⟨C, hC⟩ := hP (A + 2) (by linarith)
  let D := max C 0
  let k0 : ℝ := (1 + Real.log 2) / (Real.log 2) ^ 2
  let k1 : ℝ := (1 + 1 / Real.log 2) / A
  have hh : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := le_max_right _ _
  have hk0 : 0 ≤ k0 := by dsimp [k0]; positivity
  have hk1 : 0 ≤ k1 := by dsimp [k1]; positivity
  refine ⟨2 * (D * (k0 + k1)), ?_⟩
  intro t T ht htT j
  apply rate_weights (D := D) (r := fun u => Real.log u ^ (-(A + 2)))
    (p := Pp A) (hF := fun u hu => PF_deriv hu) (hp := fun t T ht => Pp_cont A ht) ?_ ?_ ?_ ht htT j
  · intro u hu
    have hu0 : 0 ≤ u := by linarith
    have hpow : 0 ≤ Real.log u ^ (-(A + 2)) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    exact (hC u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0) hpow)
  · intro u hu
    have hL : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
    have hs := (pnt_scalar hA hL).1
    have hF0 : 0 ≤ PF A u := Real.rpow_nonneg (hh.le.trans hL) _
    calc
      D * (1 + Real.log u) * Real.log u ^ (-(A + 2)) ≤ D * (k0 * PF A u) := by
        simpa only [PF, k0, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * PF A u := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk1) hD) hF0
  · intro u hu
    have hu0 : 0 < u := by linarith
    have hL : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
    have hs := (pnt_scalar hA hL).2
    have hq0 : 0 ≤ A * Real.log u ^ (-A - 1) := mul_nonneg hA.le
      (Real.rpow_nonneg (hh.le.trans hL) _)
    calc
      D * (1 + Real.log u) * Real.log u ^ (-(A + 2)) ≤
          D * (k1 * (A * Real.log u ^ (-A - 1))) := by
        simpa only [k1, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * (A * Real.log u ^ (-A - 1)) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk0) hD) hq0
      _ = (D * (k0 + k1)) * Pp A u * u := by
        dsimp [Pp]
        field_simp

end MuCauchy927
end SourcePnt927


-- 原模块 Vp927
section SourceVp927
namespace MuCauchy927
open Finset MeasureTheory
open scoped Topology

lemma pow_exp_bound (k : ℕ) {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    s ^ k * Real.exp (-d * s) ≤ (k.factorial : ℝ) / d ^ k := by
  have h := Real.pow_div_factorial_le_exp (d * s) (mul_nonneg hd.le hs) k
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * s)).le
  have he : Real.exp (d * s) * Real.exp (-d * s) = 1 := by
    rw [← Real.exp_add, show d * s + -d * s = 0 by ring, Real.exp_zero]
  rw [he] at h'
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply (le_div_iff₀ (pow_pos hd k)).2
  calc
    s ^ k * Real.exp (-d * s) * d ^ k =
        ((d * s) ^ k / (k.factorial : ℝ) * Real.exp (-d * s)) * (k.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hf, mul_pow]
      ring
    _ ≤ 1 * (k.factorial : ℝ) := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _)
    _ = _ := one_mul _

noncomputable def VF (d x : ℝ) : ℝ := Real.exp (-d * Real.sqrt (Real.log x))
noncomputable def Vp (d x : ℝ) : ℝ := d / (2 * Real.sqrt (Real.log x)) * VF d x / x

lemma VF_deriv {d u : ℝ} (hu : 2 ≤ u) : HasDerivAt (VF d) (-Vp d u) u := by
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log u := Real.log_pos (by linarith)
  have hd := (((Real.hasDerivAt_log hu0.ne').sqrt hL.ne').const_mul (-d)).exp
  convert hd using 1
  · rfl
  · dsimp [VF, Vp]
    ring

lemma Vp_cont (d : ℝ) {t T : ℝ} (ht : 2 ≤ t) : ContinuousOn (Vp d) (Set.Icc t T) := by
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hL : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  have hs : 0 < Real.sqrt (Real.log u) := Real.sqrt_pos.2 hL
  have hlog := Real.continuousAt_log hu0.ne'
  have hsqrt := Real.continuous_sqrt.continuousAt.comp hlog
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun x : ℝ => (d / (2 * Real.sqrt (Real.log x))) *
    Real.exp (-d * Real.sqrt (Real.log x)) / x) u
  have he : ContinuousAt (fun x : ℝ => Real.exp (-d * Real.sqrt (Real.log x))) u :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const : ContinuousAt (fun _ : ℝ => -d) u).mul hsqrt)
  exact (((continuousAt_const : ContinuousAt (fun _ : ℝ => d) u).div
    (continuousAt_const.mul hsqrt)
    (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hs.ne')).mul he).div continuousAt_id hu0.ne'

lemma vp_scalar {d L : ℝ} (hd : 0 < d) (hL : 0 < L) :
    (1 + L) * Real.exp (-(2 * d) * Real.sqrt L) ≤
      (1 + 2 / d ^ 2) * Real.exp (-d * Real.sqrt L) ∧
    (1 + L) * Real.exp (-(2 * d) * Real.sqrt L) ≤
      ((2 / d) * (1 / d + 6 / d ^ 3)) *
        (d / (2 * Real.sqrt L) * Real.exp (-d * Real.sqrt L)) := by
  let s := Real.sqrt L
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL.le
  have h0 : Real.exp (-d * s) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd.le) hs)
  have h1 : s * Real.exp (-d * s) ≤ 1 / d := by
    simpa using pow_exp_bound 1 hd hs
  have h2 : s ^ 2 * Real.exp (-d * s) ≤ 2 / d ^ 2 := by
    simpa using pow_exp_bound 2 hd hs
  have h3 : s ^ 3 * Real.exp (-d * s) ≤ 6 / d ^ 3 := by
    simpa [Nat.factorial] using pow_exp_bound 3 hd hs
  have he : Real.exp (-(2 * d) * s) = Real.exp (-d * s) * Real.exp (-d * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (1 + L) * Real.exp (-(2 * d) * s) ≤
      (1 + 2 / d ^ 2) * Real.exp (-d * s) ∧
    (1 + L) * Real.exp (-(2 * d) * s) ≤
      ((2 / d) * (1 / d + 6 / d ^ 3)) * (d / (2 * s) * Real.exp (-d * s))
  constructor
  · rw [he]
    have h := add_le_add h0 h2
    rw [← hs2]
    convert mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * s)).le using 1; ring
  · have hspos : 0 < s := Real.sqrt_pos.2 hL
    have h := add_le_add h1 h3
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * s)).le
    have heq : ((2 / d) * (1 / d + 6 / d ^ 3)) *
        (d / (2 * s) * Real.exp (-d * s)) =
        ((1 / d + 6 / d ^ 3) * Real.exp (-d * s)) / s := by
      field_simp
    rw [heq]
    apply (le_div_iff₀ hspos).2
    rw [he, ← hs2]
    convert hmul using 1; ring

theorem vp_weights (hV : Rough.MuVP) :
    ∃ d C : ℝ, 0 < d ∧ ∀ t T : ℝ, 2 ≤ t → t ≤ T → ∀ j : Bool,
      |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
        ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ C * VF d t := by
  obtain ⟨c, C, hc, hC⟩ := hV
  let d := c / 2
  let D := max C 0
  let k0 : ℝ := 1 + 2 / d ^ 2
  let k1 : ℝ := (2 / d) * (1 / d + 6 / d ^ 3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 ≤ D := le_max_right _ _
  have hk0 : 0 ≤ k0 := by dsimp [k0]; positivity
  have hk1 : 0 ≤ k1 := by dsimp [k1]; positivity
  have hc_eq : c = 2 * d := by dsimp [d]; ring
  rw [hc_eq] at hC
  refine ⟨d, 2 * (D * (k0 + k1)), hd, ?_⟩
  intro t T ht htT j
  apply rate_weights (D := D) (r := fun u => Real.exp (-(2 * d) * Real.sqrt (Real.log u)))
    (p := Vp d) (hF := fun u hu => VF_deriv hu) (hp := fun t T ht => Vp_cont d ht) ?_ ?_ ?_ ht htT j
  · intro u hu
    have hu0 : 0 ≤ u := by linarith
    exact (hC u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0) (Real.exp_pos _).le)
  · intro u hu
    have hL : 0 < Real.log u := Real.log_pos (by linarith)
    have hs := (vp_scalar hd hL).1
    have hF0 : 0 ≤ VF d u := (Real.exp_pos _).le
    calc
      D * (1 + Real.log u) * Real.exp (-(2 * d) * Real.sqrt (Real.log u)) ≤
          D * (k0 * VF d u) := by
        simpa only [VF, k0, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * VF d u := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk1) hD) hF0
  · intro u hu
    have hu0 : 0 < u := by linarith
    have hL : 0 < Real.log u := Real.log_pos (by linarith)
    have hs := (vp_scalar hd hL).2
    have hq0 : 0 ≤ d / (2 * Real.sqrt (Real.log u)) * VF d u := by
      dsimp [VF]
      positivity
    calc
      D * (1 + Real.log u) * Real.exp (-(2 * d) * Real.sqrt (Real.log u)) ≤
          D * (k1 * (d / (2 * Real.sqrt (Real.log u)) * VF d u)) := by
        simpa only [k1, VF, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * (d / (2 * Real.sqrt (Real.log u)) * VF d u) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk0) hD) hq0
      _ = (D * (k0 + k1)) * Vp d u * u := by
        dsimp [Vp]
        field_simp

end MuCauchy927
end SourceVp927


-- 原模块 MuCauchyProof927
section SourceMuCauchyProof927
namespace MuCauchy927
open Finset

lemma w0_sum (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, w false n * mu n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
  apply sum_congr rfl
  intro n hn
  dsimp [w, mu]
  ring

lemma w1_sum (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, w true n * mu n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) := by
  apply sum_congr rfl
  intro n hn
  dsimp [w, mu]
  ring

theorem muCauchy : RoughPlan.MuCauchy := by
  constructor
  · intro hV
    obtain ⟨d, C, hd, h⟩ := vp_weights hV
    refine ⟨d, C, hd, ?_⟩
    intro t T ht htT
    constructor
    · simpa only [w0_sum, VF] using h t T ht htT false
    · simpa only [w1_sum, VF] using h t T ht htT true
  · intro hP A hA
    obtain ⟨C, h⟩ := pnt_weights hP A hA
    refine ⟨C, ?_⟩
    intro t T ht htT
    constructor
    · simpa only [w0_sum, PF] using h t T ht htT false
    · simpa only [w1_sum, PF] using h t T ht htT true

end MuCauchy927
end SourceMuCauchyProof927


-- 原模块 MuElem929
section SourceMuElem929
open Finset
namespace MuElem929
open ArithmeticFunction

lemma ioc_eq (K : ℕ) : Ioc 0 K = Icc 1 K := by ext n; simp; omega

lemma divisor_floor (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Icc 1 K, ((moebius n : ℤ) : ℝ) * (K / n : ℕ) = 1 := by
  have h := sum_Ioc_mul_zeta_eq_sum (moebius : ArithmeticFunction ℝ) K
  rw [coe_moebius_mul_coe_zeta, ioc_eq] at h
  simpa [ArithmeticFunction.one_apply, hK] using h.symm

lemma mu_abs (n : ℕ) : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma residue (K n : ℕ) (hn : 0 < n) :
    (K : ℝ) / n - (K / n : ℕ) = (K % n : ℕ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have he : ((K % n : ℕ) : ℝ) + (n : ℝ) * (K / n : ℕ) = K := by
    exact_mod_cast Nat.mod_add_div K n
  apply (eq_div_iff hn0).2
  field_simp
  nlinarith

lemma main : RoughPlan.MuElem := by
  intro t
  set K := ⌊t⌋₊
  by_cases hK : K = 0
  · simp [hK]
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have he : (K : ℝ) * (∑ n ∈ Icc 1 K, ((moebius n : ℤ) : ℝ) / (n : ℝ)) =
      1 + ∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ)) := by
    have hf := divisor_floor K hK1
    have hs : (∑ n ∈ Icc 1 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ))) =
        ∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ)) := by
      rw [← sum_erase_add _ _ (left_mem_Icc.mpr hK1)]
      have hi : Ioc 1 K = Icc 2 K := by ext n; simp; omega
      simp [Icc_erase_left, hi]
      omega
    rw [← hs, ← hf, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    have hr := residue K n (mem_Icc.mp hn).1
    rw [← hr]
    ring
  have hb : |∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ))| ≤ (K : ℝ) - 1 := by
    calc
      _ ≤ ∑ n ∈ Icc 2 K, |((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 2 K, (1 : ℝ) := by
        apply sum_le_sum
        intro n hn
        have hnpos : 0 < n := by have := (mem_Icc.mp hn).1; omega
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K % n : ℕ) / (n : ℝ))]
        exact (mul_le_of_le_one_left (by positivity) (mu_abs n)).trans ((div_le_one (by positivity)).2 (by exact_mod_cast (Nat.mod_lt K hnpos).le))
      _ = (K : ℝ) - 1 := by
        simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
  have ha := abs_add_le (1 : ℝ) (∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ)))
  rw [← he, abs_mul, abs_of_pos hKpos, abs_one] at ha
  apply (mul_le_mul_iff_right₀ hKpos).mp
  nlinarith
end MuElem929
end SourceMuElem929


-- 原模块 MuConv929
section SourceMuConv929
open Finset Filter
namespace MuConv929
open ArithmeticFunction
lemma ioc_eq (K : ℕ) : Ioc 0 K = Icc 1 K := by ext n; simp; omega

lemma convolution (a : ArithmeticFunction ℝ) (K : ℕ) :
    (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), a m / (m : ℝ)) / (n : ℝ)) =
      ∑ d ∈ Icc 1 K, (∑ m ∈ d.divisors, a m) / (d : ℝ) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun n => a n / (n : ℝ), by simp⟩
  have h := sum_Ioc_mul_eq_sum_sum f g K
  simp only [ioc_eq] at h
  have hv (d : ℕ) : (f * g) d = (∑ m ∈ d.divisors, a m) / (d : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => f i * g j), sum_div]
    apply sum_congr rfl
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hm).ne'
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_divisors.mp hm).2
    change (↑(d / m) : ℝ)⁻¹ * (a m / m) = a m / d
    rw [Nat.cast_div (Nat.mem_divisors.mp hm).1 hm0]
    field_simp
  simp only [hv] at h
  rw [h]
  apply sum_congr rfl
  intro n hn
  change (∑ m ∈ Icc 1 (K / n), a m / (m : ℝ)) / (n : ℝ) =
    (n : ℝ)⁻¹ * (∑ m ∈ Icc 1 (K / n), a m / (m : ℝ))
  ring

lemma mu_convolution (K : ℕ) (hK : 1 ≤ K) :
    (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), ((moebius m : ℤ) : ℝ) / (m : ℝ)) / (n : ℝ)) = 1 := by
  have h := convolution (moebius : ArithmeticFunction ℝ) K
  simp only [intCoe_apply] at h
  rw [h]
  have hmu (d : ℕ) : (∑ m ∈ d.divisors, ((moebius m : ℤ) : ℝ)) = if d = 1 then 1 else 0 := by
    have he := congrArg (fun a : ArithmeticFunction ℝ => a d) (coe_moebius_mul_coe_zeta (R := ℝ))
    simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] using he
  simp_rw [hmu]
  simp [ite_div, hK]

lemma log_convolution (K : ℕ) :
    (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), ((moebius m : ℤ) : ℝ) * Real.log m / (m : ℝ)) / (n : ℝ)) =
      -(∑ d ∈ Icc 1 K, vonMangoldt d / (d : ℝ)) := by
  let a : ArithmeticFunction ℝ := ⟨fun n => ((moebius n : ℤ) : ℝ) * Real.log n, by simp⟩
  have h := convolution a K
  change (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), ((moebius m : ℤ) : ℝ) * Real.log m / (m : ℝ)) / (n : ℝ)) =
    ∑ d ∈ Icc 1 K, (∑ m ∈ d.divisors, ((moebius m : ℤ) : ℝ) * Real.log m) / (d : ℝ) at h
  rw [h]
  have hv (d : ℕ) : (∑ m ∈ d.divisors, ((moebius m : ℤ) : ℝ) * Real.log m) = -vonMangoldt d := by
    simpa only [log_apply] using (sum_moebius_mul_log_eq (n := d))
  simp_rw [hv, neg_div, sum_neg_distrib]
end MuConv929
end SourceMuConv929


-- 原模块 MuMean929
section SourceMuMean929
open Finset Filter
namespace MuMean929

noncomputable def H (K : ℕ) : ℝ := ∑ n ∈ Icc 1 K, (1 : ℝ) / n
noncomputable def mean (s : ℕ → ℝ) (K : ℕ) : ℝ := ∑ n ∈ Icc 1 K, s (K / n) / n

lemma H_eq (K : ℕ) : H K = (harmonic K : ℝ) := by
  simp [H, harmonic_eq_sum_Icc]

lemma H_nonneg (K : ℕ) : 0 ≤ H K := by unfold H; positivity

lemma H_top : Tendsto H atTop atTop := by
  apply tendsto_atTop_mono (fun K => ?_) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [H_eq]
  simpa using log_le_harmonic_floor (K : ℝ) (by positivity)

lemma mean_error (s : ℕ → ℝ) (L B ε : ℝ) (Y K : ℕ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (hb : ∀ n, |s n - L| ≤ B) (hy : ∀ n, Y ≤ n → |s n - L| ≤ ε) :
    |mean s K - L * H K| ≤ ε * H K + B * Y := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have he : mean s K - L * H K = ∑ n ∈ Icc 1 K, (s (K / n) - L) / (n : ℝ) := by
    simp only [mean, H, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  calc
    _ ≤ ∑ n ∈ Icc 1 K, |(s (K / n) - L) / (n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 K, (ε / (n : ℝ) + B * Y / K) := by
      apply sum_le_sum
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [abs_div, abs_of_pos hnpos]
      by_cases hY : Y ≤ K / n
      · exact (div_le_div_of_nonneg_right (hy _ hY) hnpos.le).trans (le_add_of_nonneg_right (by positivity))
      · have hKY : K < Y * n := by
          by_contra h
          apply hY
          exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hr : (K : ℝ) ≤ (Y : ℝ) * n := by exact_mod_cast hKY.le
        have hd : B / (n : ℝ) ≤ B * Y / K := by
          apply (div_le_div_iff₀ hnpos hK0).2
          nlinarith [mul_le_mul_of_nonneg_left hr hB]
        exact (div_le_div_of_nonneg_right (hb _) hnpos.le).trans (hd.trans (le_add_of_nonneg_left (by positivity)))
    _ = ε * H K + B * Y := by
      rw [sum_add_distrib]
      have hs : (∑ n ∈ Icc 1 K, ε / (n : ℝ)) = ε * H K := by
        simp [H, mul_sum, div_eq_mul_inv]
      rw [hs]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp

lemma identify (s : ℕ → ℝ) (L a C : ℝ) (hs : Tendsto s atTop (nhds L))
    (hc : ∀ K : ℕ, 3 ≤ K → |mean s K - a * H K| ≤ C) : L = a := by
  by_contra hne
  have he : 0 < |L - a| / 2 := by positivity
  obtain ⟨B, hb⟩ := ((hs.sub_const L).abs).bddAbove_range
  have hb' (n : ℕ) : |s n - L| ≤ B := hb (Set.mem_range_self n)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb' 0)
  obtain ⟨Y, hY⟩ := (Metric.tendsto_atTop.1 hs) (|L - a| / 2) he
  have hsmall (n : ℕ) (hn : Y ≤ n) : |s n - L| ≤ |L-a|/2 := by
    simpa [Real.dist_eq] using (hY n hn).le
  have hupper (K : ℕ) (hK : 3 ≤ K) : (|L-a|/2) * H K ≤ C + B * Y := by
    have h1 := mean_error s L B (|L-a|/2) Y K hB he.le (by omega) hb' hsmall
    have h2 := hc K hK
    have h3 := abs_sub_le (L * H K) (mean s K) (a * H K)
    rw [← sub_mul, abs_mul, abs_of_nonneg (H_nonneg K)] at h3
    rw [abs_sub_comm (L * H K)] at h3
    linarith
  have ht : Tendsto (fun K => (|L-a|/2) * H K) atTop atTop := H_top.const_mul_atTop he
  obtain ⟨K, hK, hlarge⟩ := (eventually_ge_atTop 3).and (ht.eventually (eventually_gt_atTop (C + B * Y))) |>.exists
  linarith [hupper K hK]
end MuMean929
end SourceMuMean929


-- 原模块 MuLimits929
section SourceMuLimits929
open Finset Filter
namespace MuLimits929

lemma exists_limit (s : ℕ → ℝ) (C : ℝ)
    (hc : ∀ n m : ℕ, 2 ≤ n → n ≤ m → |s m - s n| ≤ C * (Real.log (n : ℝ))⁻¹) :
    ∃ L : ℝ, Tendsto s atTop (nhds L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hz : Tendsto (fun n : ℕ => C * (Real.log (n : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hz).2 ε hε)
  refine ⟨max N 2, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hc _ _ (le_max_right _ _) hn).trans_lt (hN _ (le_max_left _ _))

lemma limits (hc : RoughPlan.MuCauchy) (hp : ArcsMS.MuPNT) :
    (∃ L : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) atTop (nhds L)) ∧
    (∃ L : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) atTop (nhds L)) := by
  obtain ⟨C, hC⟩ := hc.2 hp 1 zero_lt_one
  constructor
  · apply exists_limit _ C
    intro n m hn hnm
    simpa only [Nat.floor_natCast, Real.rpow_neg_one] using
      (hC n m (by exact_mod_cast hn) (by exact_mod_cast hnm)).1
  · apply exists_limit _ C
    intro n m hn hnm
    simpa only [Nat.floor_natCast, Real.rpow_neg_one] using
      (hC n m (by exact_mod_cast hn) (by exact_mod_cast hnm)).2
end MuLimits929
end SourceMuLimits929


-- 原模块 MuLog929
section SourceMuLog929
open Finset Filter
namespace MuLog929
lemma muLogSum (hc : RoughPlan.MuCauchy) (hb : RoughPlan.PrimeBounds) : RoughPlan.MuLogSum := by
  intro hp
  obtain ⟨L, hL⟩ := (MuLimits929.limits hc hp).2
  obtain ⟨C, hC0, hC⟩ := hb
  have hz := MuMean929.identify _ L (-1) (C+1) hL (by
    intro K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hpbound := (hC (K : ℝ) (by exact_mod_cast hK)).2.2.2
    simp only [Nat.floor_natCast] at hpbound
    have hlower : Real.log (K : ℝ) ≤ MuMean929.H K := by
      rw [MuMean929.H_eq]
      simpa using log_le_harmonic_floor (K : ℝ) (by positivity)
    have hupper : MuMean929.H K ≤ 1 + Real.log (K : ℝ) := by
      rw [MuMean929.H_eq]
      exact harmonic_le_one_add_log K
    have hh : |MuMean929.H K - Real.log (K : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
      linarith
    simp only [MuMean929.mean]
    rw [MuConv929.log_convolution]
    have ht := abs_sub_le (MuMean929.H K) (Real.log (K : ℝ))
      (∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n / (n : ℝ))
    rw [abs_sub_comm (Real.log (K : ℝ))] at ht
    have he : -(∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n / (n : ℝ)) - -1 * MuMean929.H K =
        MuMean929.H K - (∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by ring
    rw [he]
    linarith)
  rwa [hz] at hL
end MuLog929
end SourceMuLog929


-- 原模块 MuRateLimit932
section SourceMuRateLimit932
open Filter
namespace MuRateLimit932

/-- Pass a uniform eventual increment bound to a known ordered limit. -/
lemma limit_bound (f : ℕ → ℝ) (L a B : ℝ)
    (hf : Tendsto f atTop (nhds L))
    (hb : ∀ᶠ K : ℕ in atTop, |f K - a| ≤ B) : |a - L| ≤ B := by
  rw [abs_sub_comm]
  exact le_of_tendsto (hf.sub_const a).abs hb

lemma eventually_cast_ge (t : ℝ) : ∀ᶠ K : ℕ in atTop, t ≤ (K : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)

end MuRateLimit932
end SourceMuRateLimit932


-- 原模块 RoughPins
section SourceRoughPins
/-!
# Pins for Rough (the paper, Lemma lem:rough, lines 551-569)

Closed propositions on the frozen definitions of `RoughDefs` (namespace `Rough`) and `MsDefs` (namespace `ArcsMS`),
written in the fresh namespace `RoughPins`. No new shared definitions and no proofs. Each proposition is frozen as its
own node. `U = x ^ (1 / 5 : ℝ)` and `Z = Rough.Zc x κ = exp ((log x) ^ (1 - κ))`, exactly as they occur in
`Rough.Dsum` and `Rough.Esum`.

* `RZOne`: `R_Z(1) = 1` for every real `Z`.
* `RZZero`: `R_Z(d) = 0` when a prime `p ≤ Z` divides `d ≠ 0`; and `R_Z(0) = 1` for every `Z` (the empty set of prime
 factors of `0`), which is why `d ≠ 0` is a hypothesis of the first part.
* `SmallU`: when `U ≤ Z` only `d = 1` survives: `Dsum x κ N = 1` for `x ≥ 1`, and `Esum x κ N = 0` for every `x`;
 no hypothesis on `κ` or `N` (`Nat.Coprime 1 N` holds for every `N`, `0` included). The third part shows that
 `1 ≤ x` cannot be dropped: at `x = 0` one has `U = 0 ≤ Z` and `Dsum 0 κ N = 0`.
* `CZPins`: `cZ Z = 1` for every real `Z < 2`, and `cZ 2 = 2`.
* `VPtoPNT`: `MuVP → ArcsMS.MuPNT`.
* `NonVac`: for every `κ > 0` (so for `0 < κ < 1/2` of `RoughBody` and `0 < κ < 1` of `RoughABody`) there is `x1`
 with `Z < U` for every `x ≥ x1`; and, in the form that shows the sums are not the single term `d = 1`, there is
 `x1` such that for every `x ≥ x1` some prime `p` has `Z < p ≤ U`. The last part shows that `0 < κ` cannot be
 dropped: for `κ ≤ 0` and `x ≥ e`, `U ≤ Z`.
-/

namespace RoughPins

/-- `ArcsMS.RZ Z 1 = 1` for every real `Z`. -/
def RZOne : Prop :=
  ∀ Z : ℝ, ArcsMS.RZ Z 1 = 1

/-- `ArcsMS.RZ Z d = 0` when some prime `p ≤ Z` divides `d ≠ 0`; and `ArcsMS.RZ Z 0 = 1` for every `Z`. -/
def RZZero : Prop :=
  (∀ (Z : ℝ) (d p : ℕ), d ≠ 0 → p.Prime → p ∣ d → (p : ℝ) ≤ Z → ArcsMS.RZ Z d = 0) ∧
  (∀ Z : ℝ, ArcsMS.RZ Z 0 = 1)

/-- Only `d = 1` survives when `x ^ (1/5) ≤ Zc x κ`. -/
def SmallU : Prop :=
  (∀ (x κ : ℝ) (N : ℕ), 1 ≤ x → x ^ (1 / 5 : ℝ) ≤ Rough.Zc x κ → Rough.Dsum x κ N = 1) ∧
  (∀ (x κ : ℝ) (N : ℕ), x ^ (1 / 5 : ℝ) ≤ Rough.Zc x κ → Rough.Esum x κ N = 0) ∧
  (∀ (κ : ℝ) (N : ℕ), (0 : ℝ) ^ (1 / 5 : ℝ) ≤ Rough.Zc 0 κ ∧ Rough.Dsum 0 κ N = 0)

/-- `cZ Z = 1` for `Z < 2`, and `cZ 2 = 2`. -/
def CZPins : Prop :=
  (∀ Z : ℝ, Z < 2 → Rough.cZ Z = 1) ∧ Rough.cZ 2 = 2

/-- The classical prime number theorem for `μ` implies the power-of-log form. -/
def VPtoPNT : Prop :=
  Rough.MuVP → ArcsMS.MuPNT

/-- Non-vacuity: `Z < U` eventually, a prime in `(Z, U]` eventually, for every `κ > 0`; and `U ≤ Z` for `κ ≤ 0`,
`x ≥ e`. -/
def NonVac : Prop :=
  (∀ κ : ℝ, 0 < κ → ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → Rough.Zc x κ < x ^ (1 / 5 : ℝ)) ∧
  (∀ κ : ℝ, 0 < κ → ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ p : ℕ, p.Prime ∧ Rough.Zc x κ < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (1 / 5 : ℝ)) ∧
  (∀ κ x : ℝ, κ ≤ 0 → Real.exp 1 ≤ x → x ^ (1 / 5 : ℝ) ≤ Rough.Zc x κ)

end RoughPins
end SourceRoughPins


-- 原模块 MuLogOverN932
section SourceMuLogOverN932
open Finset Filter
namespace MuLogOverN932

/-- The two rates for the distance to -1, with no extra analytic premise. -/
theorem main (hc : RoughPlan.MuCauchy) (h1 : RoughPlan.MuLogSum)
    (hv : RoughPins.VPtoPNT) : RoughPlan.MuLogOverN := by
  constructor
  · intro hp
    obtain ⟨c, C, hcpos, hbound⟩ := hc.1 hp
    refine ⟨c, C, hcpos, fun t ht => ?_⟩
    have hlim := h1 (hv hp)
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ))
      (C * Real.exp (-c * Real.sqrt (Real.log t))) hlim ?_
    · simpa only [sub_neg_eq_add] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).2
  · intro hp A hA
    obtain ⟨C, hbound⟩ := hc.2 hp A hA
    refine ⟨C, fun t ht => ?_⟩
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) (C * Real.log t ^ (-A)) (h1 hp) ?_
    · simpa only [sub_neg_eq_add] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).2

end MuLogOverN932
end SourceMuLogOverN932


-- 原模块 MuOverN932
section SourceMuOverN932
open Finset Filter
namespace MuOverN932

/-- The two rates, with exactly the Cauchy, zero-limit, and VP-adapter premises. -/
theorem main (hc : RoughPlan.MuCauchy) (h0 : RoughPlan.MuSum0)
    (hv : RoughPins.VPtoPNT) : RoughPlan.MuOverN := by
  constructor
  · intro hp
    obtain ⟨c, C, hcpos, hbound⟩ := hc.1 hp
    refine ⟨c, C, hcpos, fun t ht => ?_⟩
    have hlim := h0 (hv hp)
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
      (C * Real.exp (-c * Real.sqrt (Real.log t))) hlim ?_
    · simpa only [sub_zero] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).1
  · intro hp A hA
    obtain ⟨C, hbound⟩ := hc.2 hp A hA
    refine ⟨C, fun t ht => ?_⟩
    have hb := MuRateLimit932.limit_bound _ _ (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) (C * Real.log t ^ (-A)) (h0 hp) ?_
    · simpa only [sub_zero] using hb
    · filter_upwards [MuRateLimit932.eventually_cast_ge t] with K hK
      simpa only [Nat.floor_natCast] using (hbound t K ht hK).1

end MuOverN932
end SourceMuOverN932


-- 原模块 MuSum929
section SourceMuSum929
open Finset Filter
namespace MuSum929
lemma muSum0 (hc : RoughPlan.MuCauchy) : RoughPlan.MuSum0 := by
  intro hp
  obtain ⟨L, hL⟩ := (MuLimits929.limits hc hp).1
  have hz := MuMean929.identify _ L 0 1 hL (by
    intro K hK
    simp only [MuMean929.mean, zero_mul, sub_zero]
    rw [MuConv929.mu_convolution K (by omega)]
    norm_num)
  rwa [hz] at hL

end MuSum929
end SourceMuSum929


-- 原模块 PrimeBoundsP925
section SourcePrimeBoundsP925
/-!
# `RoughPlan.PrimeBounds` (node n28) from the Mertens statements

Proved from the frozen statements `MertensV3.First` (n19), `MertensV3.PartialSummation` (n24) and
`MertensV3.CorrectionBound` (n23), in this order (gate: `--uses n19 --uses n24 --uses n23`), used
only through those statements.

For real `y ≥ 3` put `m = ⌊y⌋₊ ≥ 3` and `P = (Icc 1 m).filter Nat.Prime = Nat.primesLE m`.
* (c) `∑_{p ∈ P} log p / p = primeLogSum y`, so `First` gives `|· - log y| ≤ C₁`.
* (a) With `w = log 2` and `c = log y / log 2 ≥ 1`: `exp (c w) = y` and `exp w = 2`, so
 `Band.Vsum c w = ∑_{p ∈ P, p > 2} 1/p`, and `PartialSummation` applied to `First` gives
 `∑_{p ∈ P} 1/p = 1/2 + Vsum c w ≤ 1/2 + log log y - log log 2 + C₂ / log 2 = log log y + Ca`.
* (b) `(1 - 1/p)⁻¹ = 1/(p-1) + 1 ≤ exp (1/(p-1))` and `1/(p-1) = 1/p + 1/(p(p-1))`, while
 `1/(p(p-1)) ≤ (log p / (p(p-1))) / log 2`, so `∑_{p ∈ P} 1/(p(p-1)) ≤ primeCorrection m / log 2 ≤ 2 / log 2`
 (`CorrectionBound`). Hence `∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ exp (log log y + Ca + 2 / log 2) = log y · Cb`.
* (d) `∑_{n ≤ m} Λ(n)/n = ∑_{p ∈ P} log p / p + ∑_{n ≤ m, n not prime} Λ(n)/n`. The second sum is `≥ 0`, and
 (`nonprime_le`) the non-prime `n ≤ m` with `Λ(n) ≠ 0` are the `p^k` with `p ∈ P`, `2 ≤ k ≤ m`, so it is at most
 `∑_{p ∈ P} log p ∑_{2 ≤ k ≤ m} p^{-k} ≤ ∑_{p ∈ P} log p / (p(p-1)) = primeCorrection m ≤ 2`.
The constant is `C = |Ca| + Cb + C₁ + 2`.
-/

namespace P925

open Finset

/-- The non-prime part of `∑_{n ≤ m} Λ(n)/n` is at most `primeCorrection m`. -/
theorem nonprime_le (m : ℕ) :
    ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      MertensV3.primeCorrection m := by
  have hf0 : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  -- `D` indexes the prime powers `p ^ k` with `p ≤ m` prime and `2 ≤ k ≤ m`.
  let D : Finset (ℕ × ℕ) := Nat.primesLE m ×ˢ Ico 2 (m + 1)
  let φ : ℕ × ℕ → ℕ := fun x => x.1 ^ x.2
  let T := (Icc 1 m).filter (fun n => ¬ n.Prime)
  -- Step 1: the terms of `T` outside the image of `φ` vanish.
  have h1 : ∑ n ∈ T ∩ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) =
      ∑ n ∈ T, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hnT hn
    by_contra hne
    apply hn
    refine Finset.mem_inter.mpr ⟨hnT, ?_⟩
    have hpp : IsPrimePow n := by
      by_contra hnp
      apply hne
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right_iff.mpr (fun h => absurd h hnp), zero_div]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hnT' := Finset.mem_filter.mp hnT
    rw [Finset.mem_Icc] at hnT'
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hnT'.2 (by simpa using hp)
    have hk2 : 2 ≤ k := by omega
    have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have hkp : k < p ^ k :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le k)
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Nat.mem_primesLE, Finset.mem_Ico]
    exact ⟨⟨by omega, hp⟩, hk2, by omega⟩
  -- Step 2: enlarge to the image of `φ`.
  have h2 : ∑ n ∈ T ∩ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      ∑ n ∈ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun n _ _ => hf0 n)
  -- Step 3: a sum over an image is at most the sum over the domain (nonnegative terms).
  have h3 : ∑ n ∈ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      ∑ x ∈ D, ArithmeticFunction.vonMangoldt (φ x) / ((φ x : ℕ) : ℝ) :=
    Finset.sum_image_le_of_nonneg (fun n _ => hf0 n)
  -- Step 4: regroup by the prime and sum the geometric series.
  have h4 : ∑ x ∈ D, ArithmeticFunction.vonMangoldt (φ x) / ((φ x : ℕ) : ℝ) ≤
      MertensV3.primeCorrection m := by
    rw [Finset.sum_product]
    unfold MertensV3.primeCorrection
    apply Finset.sum_le_sum
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hterm : ∀ k ∈ Ico 2 (m + 1),
        ArithmeticFunction.vonMangoldt (φ (p, k)) / ((φ (p, k) : ℕ) : ℝ) =
          Real.log p * ((p : ℝ)⁻¹) ^ k := by
      intro k hk
      have hk0 : k ≠ 0 := by
        rw [Finset.mem_Ico] at hk
        omega
      show ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) = Real.log p * ((p : ℝ)⁻¹) ^ k
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hpp,
        Nat.cast_pow, inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
    have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : ∑ k ∈ Ico 2 (m + 1), ((p : ℝ)⁻¹) ^ k ≤ ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one hq0 hq1
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < p := by linarith
      linarith
    have hval : ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0' : (p : ℝ) ≠ 0 := hp0.ne'
      field_simp
    calc Real.log p * ∑ k ∈ Ico 2 (m + 1), ((p : ℝ)⁻¹) ^ k
        ≤ Real.log p * (((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hgeom hlog
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hval, mul_one_div]
  calc ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n / (n : ℝ)
      = ∑ n ∈ T ∩ D.image φ, ArithmeticFunction.vonMangoldt n / (n : ℝ) := h1.symm
    _ ≤ _ := h2.trans (h3.trans h4)

/-- `RoughPlan.PrimeBounds` from `MertensV3.First` (n19), `MertensV3.PartialSummation` (n24) and
`MertensV3.CorrectionBound` (n23). -/
theorem primeBounds_of (hF : MertensV3.First) (hP : MertensV3.PartialSummation)
    (hB : MertensV3.CorrectionBound) : RoughPlan.PrimeBounds := by
  obtain ⟨C₂, hC₂, hband⟩ := hP.2.2 hF
  obtain ⟨_, C₁, hC₁, hfirst⟩ := hF
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Ca : ℝ := 1 / 2 - Real.log (Real.log 2) + C₂ / Real.log 2 with hCa
  set Cb : ℝ := Real.exp (Ca + 2 / Real.log 2) with hCb
  have hCb0 : 0 ≤ Cb := (Real.exp_pos _).le
  refine ⟨|Ca| + Cb + C₁ + 2, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  set m := ⌊y⌋₊ with hm
  have hm3 : 3 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hPeq : (Icc 1 m).filter Nat.Prime = Nat.primesLE m := (Nat.primesLE_eq_filter_Icc_one m).symm
  -- (c)
  have hc : |∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log y| ≤ C₁ := by
    have h := hfirst y (by linarith)
    unfold MertensV3.primeLogSum at h
    rw [hPeq]
    exact h
  -- (a)
  have ha : ∑ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + Ca := by
    set c : ℝ := Real.log y / Real.log 2 with hc_def
    have hc1 : 1 ≤ c := by
      rw [hc_def, one_le_div hl2]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hb := hband c hc1 (Real.log 2) le_rfl
    have hcw : c * Real.log 2 = Real.log y := div_mul_cancel₀ _ hl2.ne'
    have hV : Band.Vsum c (Real.log 2) =
        ∑ p ∈ (range (m + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)), (1 : ℝ) / p := by
      unfold Band.Vsum
      rw [hcw, Real.exp_log hy0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsplit : (Icc 1 m).filter Nat.Prime =
        insert 2 ((range (m + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hpm⟩, hp⟩
        by_cases h2 : p = 2
        · exact Or.inl h2
        · right
          have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
          exact ⟨by omega, hp, by exact_mod_cast this⟩
      · rintro (rfl | ⟨hpm, hp, _⟩)
        · exact ⟨⟨by norm_num, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨hp.one_le, by omega⟩, hp⟩
    have h2notin : (2 : ℕ) ∉ (range (m + 1)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) := by
      simp
    have hlogc : Real.log c = Real.log (Real.log y) - Real.log (Real.log 2) :=
      Real.log_div hlogy.ne' hl2.ne'
    rw [hsplit, Finset.sum_insert h2notin, ← hV]
    have hb' := (abs_le.mp hb).2
    have h12 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h12]
    rw [hCa]
    linarith
  -- (b)
  have hrecip : ∑ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      2 / Real.log 2 := by
    have hle : ∀ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hpp1 : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hlog2p : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
      rw [div_div, div_le_div_iff₀ hpp1 (by positivity)]
      have := mul_le_mul_of_nonneg_left hlog2p hpp1.le
      linarith
    calc ∑ p ∈ (Icc 1 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 :=
          Finset.sum_le_sum hle
      _ = MertensV3.primeCorrection m / Real.log 2 := by
          rw [← Finset.sum_div, hPeq]
          rfl
      _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right (hB.2 m).2 hl2.le
  have hb : ∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤ Cb * Real.log y := by
    have hfac : ∀ p ∈ (Icc 1 m).filter Nat.Prime,
        (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < p := by linarith
        linarith
      have heq : (1 - 1 / (p : ℝ))⁻¹ = (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
        field_simp
        ring
      rw [heq]
      exact Real.add_one_le_exp _
    have hnn : ∀ p ∈ (Icc 1 m).filter Nat.Prime, 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    calc ∏ p ∈ (Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹
        ≤ ∏ p ∈ (Icc 1 m).filter Nat.Prime,
            Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.prod_le_prod₀ hnn hfac
      _ = Real.exp (∑ p ∈ (Icc 1 m).filter Nat.Prime,
            (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.log (Real.log y) + (Ca + 2 / Real.log 2)) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib]
          linarith
      _ = Cb * Real.log y := by
          rw [Real.exp_add, Real.exp_log hlogy, hCb, mul_comm]
  -- (d)
  have hd : |∑ n ∈ Icc 1 m, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log y| ≤ C₁ + 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Icc 1 m) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n / (n : ℝ))).symm
    have hprime : ∑ n ∈ (Icc 1 m).filter Nat.Prime, ArithmeticFunction.vonMangoldt n / (n : ℝ) =
        ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hnp0 : 0 ≤ ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
      Finset.sum_nonneg (fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    have hnp2 : ∑ n ∈ (Icc 1 m).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ 2 := (nonprime_le m).trans (hB.2 m).2
    have hc' := abs_le.mp hc
    rw [hsplit, hprime]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := le_abs_self Ca
    linarith
  · have hCbC : Cb ≤ |Ca| + Cb + C₁ + 2 := by
      have := abs_nonneg Ca
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hCbC hlogy.le)
  · have := abs_nonneg Ca
    linarith
  · have := abs_nonneg Ca
    linarith

end P925
end SourcePrimeBoundsP925


-- 原模块 RoughRootTools928
section SourceRoughRootTools928
open Filter Finset
open scoped Topology

namespace RoughRoot928

lemma cZ_nonneg (Z : ℝ) : 0 ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  apply div_nonneg (Nat.cast_nonneg p)
  have hprime := (Finset.mem_filter.mp hp).2
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  linarith

lemma basic_eventual : ∀ᶠ x : ℝ in atTop,
    0 < x ∧ 1 ≤ Real.log x ∧ 2 ≤ x ^ (1 / 10 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop (2 : ℝ))] with x hx hlog hpow
  exact ⟨hx, hlog, hpow⟩

lemma log_cutoff {x t : ℝ} (hx : 0 < x) (ht : x ^ (1 / 10 : ℝ) ≤ t) :
    Real.log x / 10 ≤ Real.log t := by
  have := Real.log_le_log (Real.rpow_pos_of_pos hx _) ht
  rw [Real.log_rpow hx] at this
  linarith

lemma vp_monotone {x t c d : ℝ} (hx : 0 < x) (ht : x ^ (1 / 10 : ℝ) ≤ t)
    (hc : 0 ≤ c) (hcd : c ≤ d) :
    Real.exp (-d * Real.sqrt (Real.log t)) ≤
      Real.exp (-c * Real.sqrt (Real.log x / 10)) := by
  apply Real.exp_le_exp.mpr
  have hs := Real.sqrt_le_sqrt (log_cutoff hx ht)
  have ht0 := Real.sqrt_nonneg (Real.log t)
  nlinarith

lemma pnt_monotone {x t b : ℝ} (hx : 0 < x) (hL : 0 < Real.log x)
    (ht : x ^ (1 / 10 : ℝ) ≤ t) (hb : 0 ≤ b) :
    Real.log t ^ (-b) ≤ (Real.log x / 10) ^ (-b) := by
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (log_cutoff hx ht) (by linarith)

lemma tail_le_exp (L κ : ℝ) (hL : 0 ≤ L) :
    Real.exp (-(L ^ κ) / 20) ≤ Real.exp (-(L ^ κ) / 50) := by
  apply Real.exp_le_exp.mpr
  have := Real.rpow_nonneg hL κ
  linarith

lemma tail_le_power_eventual (κ b : ℝ) (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-(L ^ κ) / 20) ≤ L ^ (-b) := by
  have h := ((isLittleO_log_rpow_atTop hκ).const_mul_left b).def
    (by norm_num : (0 : ℝ) < 1 / 20)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hh hL
  have hL0 : 0 < L := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le κ)] at hh
  conv_rhs => rw [Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  have hbound : b * Real.log L ≤ (1 / 20 : ℝ) * L ^ κ :=
    (le_abs_self _).trans hh
  nlinarith

lemma vp_le_exp_eventual (κ c : ℝ) (hκ : κ < 1 / 2) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-c * Real.sqrt (L / 10)) ≤ Real.exp (-(L ^ κ) / 50) := by
  have hg := (tendsto_rpow_atTop (by linarith : 0 < (1 / 2 : ℝ) - κ)).eventually
    (eventually_ge_atTop (Real.sqrt 10 / (50 * c)))
  filter_upwards [hg, eventually_gt_atTop (0 : ℝ)] with L hlarge hL
  apply Real.exp_le_exp.mpr
  have hs : Real.sqrt (L / 10) = L ^ (1 / 2 : ℝ) / Real.sqrt 10 := by
    rw [Real.sqrt_div hL.le, Real.sqrt_eq_rpow]
  have hfactor : L ^ (1 / 2 : ℝ) = L ^ ((1 / 2 : ℝ) - κ) * L ^ κ := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have hpow : 0 < L ^ κ := Real.rpow_pos_of_pos hL κ
  have hten : 0 < Real.sqrt (10 : ℝ) := by positivity
  have hbig := mul_le_mul_of_nonneg_right hlarge hpow.le
  rw [← hfactor] at hbig
  rw [hs]
  have hsmall : L ^ κ / 50 ≤ c * (L ^ (1 / 2 : ℝ) / Real.sqrt 10) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hten).mpr
    -- cancel the positive constants in the lower bound for the spare power
    have : Real.sqrt 10 * L ^ κ ≤ (50 * c) * L ^ (1 / 2 : ℝ) :=
      by
        have hquot : (Real.sqrt 10 * L ^ κ) / (50 * c) ≤ L ^ (1 / 2 : ℝ) := by
          convert hbig using 1; ring
        have hh := (div_le_iff₀ (by positivity : 0 < 50 * c)).mp hquot
        nlinarith
    nlinarith
  linarith

end RoughRoot928

namespace RoughRoot928

lemma assembly (hD : RoughPlan.AsmD) (hE : RoughPlan.AsmE)
    (hP : ArcsMS.MuPNT) (κ cA : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (hcA : 0 < cA) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
      0 < x ∧ 1 ≤ Real.log x ∧ 2 ≤ x ^ (1 / 10 : ℝ) ∧
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x → ∀ ε : ℝ, 0 ≤ ε →
        (∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
          |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
          |∑ n ∈ Icc 1 ⌊t⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε) →
        |Rough.Dsum x κ N| ≤ K * Real.log x * (ε + Real.exp (-(Real.log x ^ κ) / 20)) ∧
        |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
          K * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          K * Real.log x ^ 2 * (ε + Real.exp (-(Real.log x ^ κ) / 20)) := by
  obtain ⟨d, xd, hd⟩ := hD hP κ cA hκ hκ1 hcA
  obtain ⟨e, xe, he⟩ := hE hP κ cA hκ hκ1 hcA
  let K := max 1 (max d e)
  have hKd : d ≤ K := (le_max_left d e).trans (le_max_right 1 (max d e))
  have hKe : e ≤ K := (le_max_right d e).trans (le_max_right 1 (max d e))
  refine ⟨K, le_max_left _ _, ?_⟩
  filter_upwards [basic_eventual, eventually_ge_atTop xd, eventually_ge_atTop xe] with x hb hxd hxe
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
  intro N hN hNx ε hε hr
  have hL : 0 ≤ Real.log x := le_trans (by norm_num) hb.2.1
  have hQ : 0 ≤ Real.log x / Rough.Zc x κ := div_nonneg hL (Real.exp_pos _).le
  have htail : 0 ≤ ε + Real.exp (-(Real.log x ^ κ) / 20) := by positivity
  constructor
  · exact (hd x hxd N hN hNx ε (fun t ht => (hr t ht).1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hL) htail)
  · exact (he x hxe N hN hNx ε hr).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKe hQ) (cZ_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKe (sq_nonneg _)) htail))

end RoughRoot928

namespace RoughRoot928

lemma power_rate_scale (L b : ℝ) (hL : 0 < L) :
    (L / 10) ^ (-b) = (10 : ℝ) ^ b * L ^ (-b) := by
  rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10) b]
  rw [div_inv_eq_mul, mul_comm]

lemma power_rate_weight (L A : ℝ) (hL : 1 ≤ L) :
    L * L ^ (-(A + 2)) ≤ L ^ (-A) ∧ L ^ 2 * L ^ (-(A + 2)) = L ^ (-A) := by
  have hL0 : 0 < L := by linarith
  constructor
  · calc
      L * L ^ (-(A + 2)) = L ^ (1 + (-(A + 2))) := by
        rw [Real.rpow_add hL0, Real.rpow_one]
      _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  · rw [← Real.rpow_two L, ← Real.rpow_add hL0]
    congr 1
    ring

end RoughRoot928
end SourceRoughRootTools928


-- 原模块 RoughMainA928
section SourceRoughMainA928
open Filter Finset
open scoped Topology

namespace RoughRoot928

theorem mainA (hD : RoughPlan.AsmD) (hE : RoughPlan.AsmE)
    (hm : RoughPlan.MuOverN) (hl : RoughPlan.MuLogOverN) : Rough.MainA := by
  intro hP κ cA A hκ hκ1 hcA hA
  obtain ⟨K, hK, hbase⟩ := assembly hD hE hP κ cA hκ hκ1 hcA
  obtain ⟨Cm, hmrate⟩ := hm.2 hP (A + 2) (by linarith)
  obtain ⟨Cl, hlrate⟩ := hl.2 hP (A + 2) (by linarith)
  let B := |Cm| + |Cl|
  let P := B * (10 : ℝ) ^ (A + 2) + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBm : Cm ≤ B := (le_abs_self Cm).trans (by dsimp [B]; linarith [abs_nonneg Cl])
  have hBl : Cl ≤ B := (le_abs_self Cl).trans (by dsimp [B]; linarith [abs_nonneg Cm])
  have hP1 : 1 ≤ P := by
    have : 0 ≤ B * (10 : ℝ) ^ (A + 2) := by positivity
    dsimp [P]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hC : K ≤ K * P := by nlinarith
  have ht := Real.tendsto_log_atTop.eventually (tail_le_power_eventual κ (A + 2) hκ)
  have hout : ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
      |Rough.Dsum x κ N| ≤ (K * P) * Real.log x ^ (-A) ∧
      |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
        (K * P) * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          (K * P) * Real.log x ^ (-A) := by
    filter_upwards [hbase, ht] with x hb htail
    intro N hN hNx
    have hx := hb.1
    have hL := hb.2.1
    have hL0 : 0 < Real.log x := by linarith
    have hW := hb.2.2.1
    let ε := B * (Real.log x / 10) ^ (-(A + 2))
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hr : ∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
        |∑ n ∈ Icc 1 ⌊t⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε := by
      intro t ht
      have ht2 : 2 ≤ t := hW.trans ht
      have hm0 := hmrate t ht2
      have hl0 := hlrate t ht2
      have hpow := pnt_monotone hx hL0 ht (by linarith : 0 ≤ A + 2)
      have hm1 : Cm * Real.log t ^ (-(A + 2)) ≤ B * (Real.log x / 10) ^ (-(A + 2)) :=
        (mul_le_mul_of_nonneg_right hBm (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)).trans
          (mul_le_mul_of_nonneg_left hpow hB)
      have hl1 : Cl * Real.log t ^ (-(A + 2)) ≤ B * (Real.log x / 10) ^ (-(A + 2)) :=
        (mul_le_mul_of_nonneg_right hBl (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)).trans
          (mul_le_mul_of_nonneg_left hpow hB)
      exact ⟨hm0.trans hm1, hl0.trans hl1⟩
    obtain ⟨hd, he⟩ := hb.2.2.2 N hN hNx ε hε hr
    have hs : ε + Real.exp (-(Real.log x ^ κ) / 20) ≤ P * Real.log x ^ (-(A + 2)) := by
      dsimp [ε, P]
      rw [power_rate_scale _ _ hL0]
      nlinarith
    have hw := power_rate_weight (Real.log x) A hL
    have hd1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 hL0.le)
    have he1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 (sq_nonneg (Real.log x)))
    have hd2 : K * Real.log x * (P * Real.log x ^ (-(A + 2))) ≤
        (K * P) * Real.log x ^ (-A) := by
      calc
        _ = (K * P) * (Real.log x * Real.log x ^ (-(A + 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw.1 (by positivity)
    have he2 : K * Real.log x ^ 2 * (P * Real.log x ^ (-(A + 2))) =
        (K * P) * Real.log x ^ (-A) := by
      calc
        _ = (K * P) * (Real.log x ^ 2 * Real.log x ^ (-(A + 2))) := by ring
        _ = _ := by rw [hw.2]
    have hQ : 0 ≤ Real.log x / Rough.Zc x κ := div_nonneg hL0.le (Real.exp_pos _).le
    constructor
    · exact hd.trans (hd1.trans hd2)
    · exact he.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hQ) (cZ_nonneg _))
        (he1.trans he2.le))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hout
  exact ⟨K * P, x0, hx0⟩


end RoughRoot928
end SourceRoughMainA928


-- 原模块 TailCertificates934
section SourceTailCertificates934
namespace TailCert934

theorem exponent (z : Real) : (1 / 2 : Real) * (1 / (2 * z)) = 1 / (4 * z) := by
  simp only [one_div, mul_inv_rev]
  ring

theorem absorption_identity (m b z : Real) :
    m * (b + 1) * z ^ 2 - (b * (m * z) + m * z ^ 2) = m * b * z * (z - 1) := by
  ring

theorem absorption {m b z : Real} (hm : 0 <= m) (hb : 0 <= b) (hz : 1 <= z) :
    b * (m * z) + m * z ^ 2 <= m * (b + 1) * z ^ 2 := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg hm hb) (by linarith : 0 <= z))
    (by linarith : 0 <= z - 1)
  rw [<- absorption_identity] at h
  linarith

end TailCert934
end SourceTailCertificates934


-- 原模块 TailProof934
section SourceTailProof934
namespace TailProof934

open Finset

lemma log_lower {Z : ℝ} (hZ : Real.exp 2 ≤ Z) : 2 ≤ Real.log Z := by
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 2).trans_le hZ)).2 hZ

lemma tail_subset (U : ℝ) :
    Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊ ⊆ Icc 1 ⌊U⌋₊ := by
  intro v hv
  obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
  exact mem_Icc.mpr ⟨by omega, hv2⟩

lemma rankin_factor {Z U : ℝ} (hZ : Real.exp 2 ≤ Z) (hU : 1 ≤ U)
    {v : ℕ} (hv : v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊) :
    1 ≤ U ^ (-(1 / (4 * Real.log Z))) * (v : ℝ) ^ (1 / (2 * Real.log Z)) := by
  have hU0 : 0 < U := by linarith
  have hlog := log_lower hZ
  have hs : 0 ≤ 1 / (2 * Real.log Z) := by positivity
  have hvcast : (⌊U ^ (1 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ (v : ℝ) := by
    exact_mod_cast (mem_Icc.mp hv).1
  have hvroot : U ^ (1 / 2 : ℝ) ≤ (v : ℝ) :=
    ((Nat.lt_floor_add_one (U ^ (1 / 2 : ℝ))).trans_le hvcast).le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hU0.le _) hvroot hs
  rw [← Real.rpow_mul hU0.le, TailCert934.exponent] at hpow
  have hpos : 0 ≤ U ^ (-(1 / (4 * Real.log Z))) := Real.rpow_nonneg hU0.le _
  have hid : U ^ (-(1 / (4 * Real.log Z))) * U ^ (1 / (4 * Real.log Z)) = 1 := by
    rw [Real.rpow_neg hU0.le, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hU0 _))]
  calc
    1 = U ^ (-(1 / (4 * Real.log Z))) * U ^ (1 / (4 * Real.log Z)) := hid.symm
    _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (v : ℝ) ^ (1 / (2 * Real.log Z)) :=
      mul_le_mul_of_nonneg_left hpow hpos

/-- Rankin for a finite tail, with an arbitrary nonnegative envelope. -/
lemma rankin_sum {Z U : ℝ} (hZ : Real.exp 2 ≤ Z) (hU : 1 ≤ U)
    (a f w : ℕ → ℝ)
    (hw : ∀ v ∈ Icc 1 ⌊U⌋₊, 0 ≤ w v)
    (hf : ∀ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, |f v| ≤ w v) :
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, a v * f v| ≤
      U ^ (-(1 / (4 * Real.log Z))) *
        ∑ v ∈ Icc 1 ⌊U⌋₊, |a v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * w v := by
  have hU0 : 0 ≤ U := by linarith
  have hfac : 0 ≤ U ^ (-(1 / (4 * Real.log Z))) := Real.rpow_nonneg hU0 _
  calc
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, a v * f v| ≤
        ∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, |a v * f v| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊,
        U ^ (-(1 / (4 * Real.log Z))) *
          (|a v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * w v) := by
      apply sum_le_sum
      intro v hv
      have hwv := hw v (tail_subset U hv)
      calc
        |a v * f v| = |a v| * |f v| := abs_mul _ _
        _ ≤ |a v| * w v := mul_le_mul_of_nonneg_left (hf v hv) (abs_nonneg _)
        _ ≤ (|a v| * w v) *
              (U ^ (-(1 / (4 * Real.log Z))) * (v : ℝ) ^ (1 / (2 * Real.log Z))) :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hwv) (rankin_factor hZ hU hv)
        _ = _ := by ring
    _ = U ^ (-(1 / (4 * Real.log Z))) *
        ∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊,
          |a v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * w v := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hfac
      apply sum_le_sum_of_subset_of_nonneg (tail_subset U)
      intro v hv _
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (hw v hv)

lemma inner_expand (t l : ℝ) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + l) / (n : ℝ)) =
      (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) +
        l * ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- Both frozen tail bounds, with exactly the three planned graph premises. -/
theorem main (hMass : RoughPlan.UMass) (hMu : RoughPlan.MuElem)
    (hLog : RoughPlan.LogBound) : RoughPlan.Tail := by
  intro hPNT
  obtain ⟨M, hM⟩ := hMass
  obtain ⟨B, hB⟩ := hLog hPNT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let K : ℝ := max M 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hMK : M ≤ K := le_max_left _ _
  have hKC : K ≤ K * (B + 1) := le_mul_of_one_le_right hK0 (by linarith)
  have hMC : M ≤ K * (B + 1) := hMK.trans hKC
  refine ⟨K * (B + 1), ?_⟩
  intro Z U hZ hU N hN hNZ
  have hz2 := log_lower hZ
  have hz0 : 0 ≤ Real.log Z := by linarith
  have hU0 : 0 ≤ U := by linarith
  have ha0 : 0 ≤ U ^ (-(1 / (4 * Real.log Z))) := Real.rpow_nonneg hU0 _
  have hMom := hM Z hZ N hN hNZ ⌊U⌋₊
  have hMom0 : (∑ v ∈ Icc 1 ⌊U⌋₊,
      |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))) ≤ K * Real.log Z :=
    hMom.1.trans (mul_le_mul_of_nonneg_right hMK hz0)
  have hMom1 : (∑ v ∈ Icc 1 ⌊U⌋₊,
      |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v) ≤
        K * Real.log Z ^ 2 :=
    hMom.2.trans (mul_le_mul_of_nonneg_right hMK (sq_nonneg _))
  have hvlog : ∀ v ∈ Icc 1 ⌊U⌋₊, 0 ≤ Real.log (v : ℝ) := by
    intro v hv
    apply Real.log_nonneg
    exact_mod_cast (mem_Icc.mp hv).1
  constructor
  · have hd := rankin_sum hZ hU (RoughPlan.u Z N)
      (fun v => ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
      (fun _ => 1) (by intro v hv; norm_num) (by intro v hv; exact hMu _)
    simp only [mul_one] at hd
    calc
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) *
          ∑ v ∈ Icc 1 ⌊U⌋₊, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) := hd
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (K * Real.log Z) :=
        mul_le_mul_of_nonneg_left hMom0 ha0
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (K * (B + 1) * Real.log Z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKC hz0) ha0
      _ = _ := by ring
  · have he := rankin_sum hZ hU (RoughPlan.u Z N)
      (fun v => ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ))
      (fun v => B + Real.log v)
      (by intro v hv; exact add_nonneg hB0 (hvlog v hv)) (by
        intro v hv
        rw [inner_expand]
        calc
          _ ≤ |∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| +
              |Real.log (v : ℝ) * ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| := abs_add_le _ _
          _ ≤ B + Real.log v := by
            rw [abs_mul, abs_of_nonneg (hvlog v (tail_subset U hv))]
            exact add_le_add (hB _) (by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (hMu (U / (v : ℝ))) (hvlog v (tail_subset U hv))))
    have hsplit : (∑ v ∈ Icc 1 ⌊U⌋₊,
        |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * (B + Real.log v)) =
        B * (∑ v ∈ Icc 1 ⌊U⌋₊, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))) +
          ∑ v ∈ Icc 1 ⌊U⌋₊,
            |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro v hv
      ring
    calc
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) *
          ∑ v ∈ Icc 1 ⌊U⌋₊,
            |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * (B + Real.log v) := he
      _ = U ^ (-(1 / (4 * Real.log Z))) *
          (B * (∑ v ∈ Icc 1 ⌊U⌋₊,
            |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))) +
            ∑ v ∈ Icc 1 ⌊U⌋₊,
              |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v) := by rw [hsplit]
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) *
          (B * (K * Real.log Z) + K * Real.log Z ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hMom0 hB0) hMom1) ha0
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (K * (B + 1) * Real.log Z ^ 2) :=
        mul_le_mul_of_nonneg_left (TailCert934.absorption hK0 hB0 (by linarith)) ha0
      _ = _ := by ring


end TailProof934
end SourceTailProof934


-- 原模块 UMassP926
section SourceUMassP926
/-!
# UMassP926: proof of `RoughPlan.UMass` (n29) from `RoughPlan.UPins` (n26) and
`RoughPlan.PrimeBounds` (n28)

Gate form: `pg lean n29 --file UMassP926.lean --module UMassP926 --decl P926.umass_of --uses n26 --uses n28`.
Fresh namespace `P926`; no definition of the frozen files is restated.

Plan, for `Z ≥ e^2`, `1 ≤ N`, `log N ≤ Z`, `0 ≤ s`, `s log Z ≤ 1` (so `s ≤ 1/2`), `q_p = p^{s-1}`:
* (A) `umass_euler` (from `UPins`): `∑_{1 ≤ v ≤ V} |u v| v^s ≤ ∏_{p < V+1} (1 + c_p q_p/(1 - q_p))`, with
 `c_p = 1` if `p ≤ Z` or `p ∣ N` and `c_p = 1/(p-1)` otherwise (Euler product of the finite sum).
* (B) `small_primes` (from `PrimeBounds` (a), (c)): `∏_{p ≤ Z} (1 + q_p/(1 - q_p)) ≤ K log Z`.
* (C) `omega_two_le`: the number `ω` of primes `p ∣ N` with `p > Z` satisfies `2 ω ≤ Z`
 (`Z^ω ≤ ∏ p ≤ N`, so `ω log Z ≤ log N ≤ Z`, and `log Z ≥ 2`).
* (D) `big_primes`: for `p > Z`, `q_p ≤ Z^{s-1} ≤ e/Z ≤ 1/2`, so the factor at `p ∣ N` is at most
 `1 + 2e/Z`, and the factor at `p ∤ N` is at most `1 + 4 p^{-3/2}` (`q_p ≤ p^{-1/2}`); the product over
 `p > Z` is at most `exp(e + 4 ∑' n^{-3/2})`.
* (E) `euler_le`: (A) with the product split at `Z`, (B) and (D): `∑_{v ≤ V} |u v| v^s ≤ K' log Z`.
* `umass_of`: (E) at `s = σ = 1/(2 log Z)`, and at `s = 2σ = 1/log Z` with `log v ≤ v^σ/σ`.
-/

open Finset

namespace P926

/-! ## (A) The finite sum against the Euler product (from `UPins`) -/

/-- Every truncation of a nonnegative multiplicative series is at most the Euler product over the
primes below `V + 1`. -/
theorem trunc_le_euler {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => f (p ^ n))) (V : ℕ) :
    ∑ v ∈ Icc 1 V, f v ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, f (p ^ n) := by
  have hsum' : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hsum hp
  have hH := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf₁ hmul hsum' (V + 1)).2
  have hH2 := (hasSum_subtype_iff_indicator (f := f)
    (s := ((V + 1).smoothNumbers : Set ℕ))).mp hH
  calc ∑ v ∈ Icc 1 V, f v = ∑ v ∈ Icc 1 V, Set.indicator ((V + 1).smoothNumbers) f v := by
        refine sum_congr rfl fun v hv => ?_
        rw [mem_Icc] at hv
        rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (by omega) (by omega))]
    _ ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, f (p ^ n) :=
        sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => hf0 j) i) hH2

/-- The local weight `c_p`: `1` at a good prime (`p ≤ Z` or `p ∣ N`), `1/(p-1)` otherwise. -/
noncomputable def cw (Z : ℝ) (N p : ℕ) : ℝ :=
  if (p : ℝ) ≤ Z ∨ p ∣ N then 1 else 1 / ((p : ℝ) - 1)

lemma cw_nonneg (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ cw Z N p := by
  unfold cw
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs
  · exact zero_le_one
  · exact div_nonneg zero_le_one (by linarith)

/-- `|u(p^j)| = c_p p^{-j}` for `j ≥ 1` (from `UPins`). -/
lemma abs_u_prime_pow (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) :
    |RoughPlan.u Z N (p ^ j)| = cw Z N p * ((p : ℝ) ^ j)⁻¹ := by
  rw [hU.2.1 Z N p j hp hj]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpj : 0 < ((p : ℝ) ^ j)⁻¹ := inv_pos.mpr (pow_pos (by linarith) j)
  unfold cw
  split_ifs with h
  · rw [one_mul, abs_of_pos hpj]
  · have hp1 : 0 < (p : ℝ) - 1 := by linarith
    rw [abs_div, abs_neg, abs_of_pos hpj, abs_of_pos hp1]
    field_simp

/-- `(p^e)^s = (p^s)^e` for the natural power `p^e` cast to `ℝ`. -/
lemma cast_pow_rpow {p : ℕ} (e : ℕ) (s : ℝ) :
    (((p ^ e : ℕ) : ℝ)) ^ s = ((p : ℝ) ^ s) ^ e := by
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0,
    ← Real.rpow_mul h0, mul_comm]

/-- The summand at `p^(e+1)`: `|u(p^{e+1})| p^{(e+1)s} = c_p q q^e`, `q = p^{s-1}`. -/
lemma term_succ (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) (s : ℝ)
    (e : ℕ) :
    |RoughPlan.u Z N (p ^ (e + 1))| * (((p ^ (e + 1) : ℕ) : ℝ)) ^ s =
      cw Z N p * (p : ℝ) ^ (s - 1) * ((p : ℝ) ^ (s - 1)) ^ e := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [abs_u_prime_pow hU Z N hp (Nat.succ_pos e), cast_pow_rpow, Real.rpow_sub_one hp0,
    div_pow, pow_succ, pow_succ]
  have hps : 0 < (p : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  field_simp

/-- The local series: `∑_e |u(p^e)| p^{e s} = 1 + c_p q/(1-q)`, `q = p^{s-1} < 1`. -/
theorem local_hasSum (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs1 : s < 1) :
    HasSum (fun e : ℕ => |RoughPlan.u Z N (p ^ e)| * (((p ^ e : ℕ) : ℝ)) ^ s)
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq0 : 0 ≤ (p : ℝ) ^ (s - 1) := Real.rpow_nonneg (by linarith) _
  have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (cw Z N p * (p : ℝ) ^ (s - 1))
  have hshift : HasSum (fun e : ℕ => |RoughPlan.u Z N (p ^ (e + 1))| *
      (((p ^ (e + 1) : ℕ) : ℝ)) ^ s) (cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    have heq : (fun e : ℕ => |RoughPlan.u Z N (p ^ (e + 1))| * (((p ^ (e + 1) : ℕ) : ℝ)) ^ s) =
        fun e : ℕ => cw Z N p * (p : ℝ) ^ (s - 1) * ((p : ℝ) ^ (s - 1)) ^ e := by
      funext e
      exact term_succ hU Z N hp s e
    rw [heq]
    convert hg using 1
    rw [div_eq_mul_inv, mul_assoc]
  have hu1 : |RoughPlan.u Z N 1| = 1 := by rw [(hU.1 Z N).2, abs_one]
  have := (hasSum_nat_add_iff (f := fun e : ℕ => |RoughPlan.u Z N (p ^ e)| *
      (((p ^ e : ℕ) : ℝ)) ^ s) 1).mp hshift
  simpa [hu1, add_comm] using this

/-- (A) The truncated absolute mass with weight `v^s` is at most the Euler product over the
primes `p < V + 1`, for every real `Z`, every `N : ℕ`, every `s < 1` and every `V`. -/
theorem umass_euler (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {s : ℝ} (hs1 : s < 1) (V : ℕ) :
    ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s ≤
      ∏ p ∈ (V + 1).primesBelow,
        (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
  set f : ℕ → ℝ := fun v => |RoughPlan.u Z N v| * (v : ℝ) ^ s with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hf1 : f 1 = 1 := by simp [hf, (hU.1 Z N).2]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [hf]
    rw [hU.2.2.1 Z N m n hmn, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => f (p ^ n)) :=
    fun hp => (local_hasSum hU Z N hp hs1).summable
  calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s = ∑ v ∈ Icc 1 V, f v := rfl
    _ ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, f (p ^ n) :=
        trunc_le_euler hf0 hf1 hmul hsum V
    _ = ∏ p ∈ (V + 1).primesBelow,
          (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
        refine prod_congr rfl fun p hp => ?_
        exact (local_hasSum hU Z N (Nat.prime_of_mem_primesBelow hp) hs1).tsum_eq

/-! ## (B) The primes `p ≤ Z` (from `PrimeBounds` (a), (c)) -/

/-- `exp t ≤ 1 + 3 t` on `[0, 1]`. -/
lemma exp_le_one_add (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + 3 * t := by
  have hA := Real.add_one_le_exp (-t)
  have hE : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos t
  nlinarith

/-- For a prime `p`, `0 ≤ s ≤ 1/2`, `s log p ≤ 1`:
`q/(1-q) ≤ 1/p + 3 s (log p / p) + 36 (1/p^2)`, `q = p^{s-1}`. -/
lemma local_bound {p : ℕ} (hp : p.Prime) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2)
    (hsl : s * Real.log p ≤ 1) :
    (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) ≤
      1 / (p : ℝ) + 3 * s * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  set r := (p : ℝ) ^ s with hr
  have hq : (p : ℝ) ^ (s - 1) = r / p := Real.rpow_sub_one hp0.ne' s
  have hr_exp : r = Real.exp (s * Real.log p) := by
    rw [hr, Real.rpow_def_of_pos hp0, mul_comm]
  have ht0 : 0 ≤ s * Real.log p := mul_nonneg hs0 hlog0
  have hr1 : r ≤ 1 + 3 * (s * Real.log p) := hr_exp ▸ exp_le_one_add _ ht0 hsl
  have hr3 : r ≤ 3 := by
    rw [hr_exp]
    exact (Real.exp_le_exp.mpr hsl).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp0 s
  have hrsq : r ^ 2 ≤ p := by
    have : r ^ 2 = (p : ℝ) ^ (2 * s) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; ring_nf
    rw [this]
    calc (p : ℝ) ^ (2 * s) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = p := Real.rpow_one _
  have hq34 : r / p ≤ 3 / 4 := by
    rw [div_le_iff₀ hp0]
    nlinarith
  rw [hq]
  have hq0 : 0 ≤ r / p := (div_pos hrpos hp0).le
  have hsplit : r / p / (1 - r / p) ≤ r / p + 4 * (r / p) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hq1 : r / p ≤ 1 / p + 3 * s * (Real.log p / p) := by
    rw [div_le_iff₀ hp0]
    have : (1 / (p : ℝ) + 3 * s * (Real.log p / p)) * p = 1 + 3 * (s * Real.log p) := by
      field_simp
    rw [this]; exact hr1
  have hq2 : (r / p) ^ 2 ≤ 9 * (1 / (p : ℝ) ^ 2) := by
    rw [div_pow, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

/-- (B) The small-prime factor, from `PrimeBounds` (a), (c). -/
theorem small_primes (hPB : RoughPlan.PrimeBounds) :
    ∃ K : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ s : ℝ, 0 ≤ s → s * Real.log Z ≤ 1 →
      ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime,
        (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤ K * Real.log Z := by
  obtain ⟨C, hC0, hC⟩ := hPB
  have hT : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  set T := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hTdef
  refine ⟨Real.exp (C + 3 + 3 * C + 36 * T), fun Z hZ s hs0 hsZ => ?_⟩
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hZ3 : (3 : ℝ) ≤ Z := le_trans he2 hZ
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hlogZ2 : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs2 : s ≤ 1 / 2 := by nlinarith
  obtain ⟨ha, -, hc, -⟩ := hC Z hZ3
  set S := (Icc 1 ⌊Z⌋₊).filter Nat.Prime with hS
  have hmem : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Z := by
    intro p hp
    rw [hS, mem_filter, mem_Icc] at hp
    exact ⟨hp.2, (Nat.le_floor_iff hZ0.le).mp hp.1.2⟩
  have hx : ∀ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) ≤
      1 / (p : ℝ) + 3 * s * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpp, hpZ⟩ := hmem p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlp : Real.log p ≤ Real.log Z := Real.log_le_log (by linarith) hpZ
    exact local_bound hpp hs0 hs2 (le_trans (mul_le_mul_of_nonneg_left hlp hs0) hsZ)
  have hx0 : ∀ p ∈ S, 0 ≤ (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) := by
    intro p hp
    obtain ⟨hpp, -⟩ := hmem p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hprod : ∏ p ∈ S, (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤
      Real.exp (∑ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp; linarith [hx0 p hp]
    · intro p hp; linarith [Real.add_one_le_exp ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))]
  have hsum2 : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ T :=
    hT.sum_le_tsum S (fun n _ => by positivity)
  have hsumx : ∑ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) ≤
      Real.log (Real.log Z) + (C + 3 + 3 * C + 36 * T) := by
    calc ∑ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 3 * s * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2)) :=
          sum_le_sum hx
      _ = ∑ p ∈ S, 1 / (p : ℝ) + 3 * s * ∑ p ∈ S, Real.log p / p +
            36 * ∑ p ∈ S, 1 / (p : ℝ) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
      _ ≤ (Real.log (Real.log Z) + C) + 3 * s * (Real.log Z + C) + 36 * T := by
          have hc' := (abs_le.mp hc).2
          have h3s : 0 ≤ 3 * s := by linarith
          gcongr
          · linarith
      _ ≤ Real.log (Real.log Z) + (C + 3 + 3 * C + 36 * T) := by nlinarith
  calc ∏ p ∈ S, (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))
      ≤ Real.exp (Real.log (Real.log Z) + (C + 3 + 3 * C + 36 * T)) :=
        hprod.trans (Real.exp_le_exp.mpr hsumx)
    _ = Real.exp (C + 3 + 3 * C + 36 * T) * Real.log Z := by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]

/-! ## (C) The primes above `Z` that divide `N` -/

/-- `Z^ω ≤ N` for `ω` the number of prime factors of `N` above `Z > 0`. -/
lemma pow_card_le {Z : ℝ} (hZ : 0 < Z) {N : ℕ} (hN : 1 ≤ N) :
    Z ^ ((N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ))).card ≤ (N : ℝ) := by
  set S := (N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ)) with hS
  have h1 : Z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← prod_const]
    apply prod_le_prod₀
    · intro p _; exact hZ.le
    · intro p hp
      rw [hS, mem_filter] at hp
      exact hp.2.le
  have hdvd : ∏ p ∈ S, p ∣ N :=
    (prod_dvd_prod_of_subset S N.primeFactors (fun p => p) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd N)
  have h2 : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd (by omega) hdvd
  have h3 : ∏ p ∈ S, (p : ℝ) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast h2
  exact h1.trans h3

/-- (C) `2 ω ≤ Z` for `Z ≥ e^2`, `1 ≤ N`, `log N ≤ Z`. -/
lemma omega_two_le {Z : ℝ} (hZ : Real.exp 2 ≤ Z) {N : ℕ} (hN : 1 ≤ N) (hNZ : Real.log N ≤ Z) :
    2 * (((N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ))).card : ℝ) ≤ Z := by
  set S := (N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ)) with hS
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hpow := pow_card_le hZ0 hN
  have hlog : (S.card : ℝ) * Real.log Z ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hZ0 _) hpow
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith

/-! ## (D) The primes above `Z` -/

/-- For a prime `p > Z ≥ e^2`, `0 ≤ s`, `s log Z ≤ 1`, `q = p^{s-1}`:
`c_p q/(1-q) ≤ (2e/Z if p ∣ N, else 0) + 4 p^{-3/2}`. -/
lemma big_local {Z : ℝ} (hZ : Real.exp 2 ≤ Z) (N : ℕ) {p : ℕ} (hp : p.Prime) (hZp : Z < (p : ℝ))
    {s : ℝ} (hs0 : 0 ≤ s) (hsZ : s * Real.log Z ≤ 1) :
    cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤
      (if p ∣ N then 2 * Real.exp 1 / Z else 0) + 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs2 : s ≤ 1 / 2 := by nlinarith
  have hp0 : (0 : ℝ) < p := lt_trans hZ0 hZp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set q := (p : ℝ) ^ (s - 1) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le _
  have hqZ : q ≤ Real.exp 1 / Z := by
    have h1 : q ≤ Z ^ (s - 1) := Real.rpow_le_rpow_of_nonpos hZ0 hZp.le (by linarith)
    have h2 : Z ^ (s - 1) = Z ^ s / Z := Real.rpow_sub_one hZ0.ne' s
    have h3 : Z ^ s ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hZ0]
      apply Real.exp_le_exp.mpr
      linarith [mul_comm (Real.log Z) s]
    calc q ≤ Z ^ s / Z := h1.trans h2.le
      _ ≤ Real.exp 1 / Z := div_le_div_of_nonneg_right h3 hZ0.le
  have hZe : 2 * Real.exp 1 ≤ Z := by nlinarith
  have hq12 : q ≤ 1 / 2 := by
    calc q ≤ Real.exp 1 / Z := hqZ
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hZ0]; linarith
  have hfrac : q / (1 - q) ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hpow0 : 0 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hp0.le _)
  have hnotle : ¬ (p : ℝ) ≤ Z := not_le.mpr hZp
  unfold cw
  by_cases hdvd : p ∣ N
  · rw [ite_eq_left (Or.inr hdvd), ite_eq_left hdvd, one_mul]
    have : q / (1 - q) ≤ 2 * Real.exp 1 / Z := by
      calc q / (1 - q) ≤ 2 * q := hfrac
        _ ≤ 2 * (Real.exp 1 / Z) := by linarith
        _ = 2 * Real.exp 1 / Z := by ring
    linarith
  · have hnor : ¬ ((p : ℝ) ≤ Z ∨ p ∣ N) := by
      rintro (h | h)
      · exact hnotle h
      · exact hdvd h
    rw [ite_eq_right hnor, ite_eq_right hdvd, zero_add]
    have hq' : q ≤ ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h32 : (p : ℝ) ^ (3 / 2 : ℝ) = p * (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
    have ha : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    rw [h32]
    calc 1 / ((p : ℝ) - 1) * (q / (1 - q))
        ≤ 1 / ((p : ℝ) - 1) * (2 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 2 / (((p : ℝ) - 1) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          field_simp
      _ ≤ 4 / ((p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = 4 * ((p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv]

/-- (D) The product of the local factors over the primes `Z < p < V + 1` is bounded uniformly. -/
theorem big_primes :
    ∃ B : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z →
      ∀ s : ℝ, 0 ≤ s → s * Real.log Z ≤ 1 → ∀ V : ℕ,
        ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)),
          (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) ≤ B := by
  have hT : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set T := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hTdef
  refine ⟨Real.exp (Real.exp 1 + 4 * T), fun Z hZ N hN hNZ s hs0 hsZ V => ?_⟩
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs1 : s < 1 := by nlinarith
  set P := ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)) with hP
  have hmemP : ∀ p ∈ P, p.Prime ∧ Z < (p : ℝ) := by
    intro p hp
    rw [hP, mem_filter, Nat.mem_primesBelow] at hp
    exact ⟨hp.1.2, hp.2⟩
  have hx0 : ∀ p ∈ P, 0 ≤ cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
    intro p hp
    obtain ⟨hpp, -⟩ := hmemP p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    exact mul_nonneg (cw_nonneg Z N hpp)
      (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
  have hprod : ∏ p ∈ P, (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) ≤
      Real.exp (∑ p ∈ P, cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp; linarith [hx0 p hp]
    · intro p hp
      linarith [Real.add_one_le_exp (cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))))]
  -- the primes of `P` dividing `N` are among the prime factors of `N` above `Z`
  have hcard : (((P.filter (fun p : ℕ => p ∣ N)).card : ℕ) : ℝ) ≤
      (((N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ))).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpp, hZp⟩ := hmemP p hp.1
    rw [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hpp, hp.2, by omega⟩, hZp⟩
  have hom := omega_two_le hZ hN hNZ
  have hsumN : ∑ p ∈ P, (if p ∣ N then 2 * Real.exp 1 / Z else 0) ≤ Real.exp 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc0 : (0 : ℝ) ≤ ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ) := Nat.cast_nonneg _
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ) * (2 * Real.exp 1 / Z)
        = (2 * ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ)) * Real.exp 1 / Z := by ring
      _ ≤ Z * Real.exp 1 / Z := by
          apply div_le_div_of_nonneg_right _ hZ0.le
          apply mul_le_mul_of_nonneg_right _ he0.le
          linarith
      _ = Real.exp 1 := by field_simp
  have hsumT : ∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ T :=
    hT.sum_le_tsum P (fun n _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsum : ∑ p ∈ P, cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤
      Real.exp 1 + 4 * T := by
    calc ∑ p ∈ P, cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))
        ≤ ∑ p ∈ P, ((if p ∣ N then 2 * Real.exp 1 / Z else 0) +
            4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpp, hZp⟩ := hmemP p hp
          exact big_local hZ N hpp hZp hs0 hsZ
      _ = ∑ p ∈ P, (if p ∣ N then 2 * Real.exp 1 / Z else 0) +
            4 * ∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ Real.exp 1 + 4 * T := by linarith
  exact hprod.trans (Real.exp_le_exp.mpr hsum)

/-! ## (E) Assembly -/

/-- (E) `∑_{1 ≤ v ≤ V} |u v| v^s ≤ K log Z` for `Z ≥ e^2`, `1 ≤ N`, `log N ≤ Z`, `0 ≤ s`,
`s log Z ≤ 1`, every `V`. -/
theorem euler_le (hU : RoughPlan.UPins) (hPB : RoughPlan.PrimeBounds) :
    ∃ K : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z →
      ∀ s : ℝ, 0 ≤ s → s * Real.log Z ≤ 1 → ∀ V : ℕ,
        ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s ≤ K * Real.log Z := by
  obtain ⟨K, hK⟩ := small_primes hPB
  obtain ⟨B, hB⟩ := big_primes
  refine ⟨B * K, fun Z hZ N hN hNZ s hs0 hsZ V => ?_⟩
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs1 : s < 1 := by nlinarith
  have hfac0 : ∀ p : ℕ, p.Prime → 0 ≤ (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hF1 : ∀ p : ℕ, p.Prime →
      1 ≤ 1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := fun p hp =>
    le_add_of_nonneg_right (mul_nonneg (cw_nonneg Z N hp) (hfac0 p hp))
  have hE := umass_euler hU Z N hs1 V
  rw [← prod_filter_mul_prod_filter_not ((V + 1).primesBelow) (fun p : ℕ => Z < (p : ℝ))] at hE
  have hbig := hB Z hZ N hN hNZ s hs0 hsZ V
  have hsmall : ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) ≤ K * Real.log Z := by
    calc ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
          (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))))
        = ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
            (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
          refine prod_congr rfl fun p hp => ?_
          rw [mem_filter] at hp
          have hcw : cw Z N p = 1 := by
            unfold cw
            rw [ite_eq_left (Or.inl (not_lt.mp hp.2))]
          rw [hcw, one_mul]
      _ ≤ ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime,
            (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
          apply prod_le_prod_of_subset_of_one_le₀
          · intro p hp
            rw [mem_filter, Nat.mem_primesBelow] at hp
            rw [mem_filter, mem_Icc]
            exact ⟨⟨hp.1.2.one_lt.le, Nat.le_floor (not_lt.mp hp.2)⟩, hp.1.2⟩
          · intro p hp
            rw [mem_filter, Nat.mem_primesBelow] at hp
            linarith [hfac0 p hp.1.2]
          · intro p hp _
            rw [mem_filter] at hp
            linarith [hfac0 p hp.2]
      _ ≤ K * Real.log Z := hK Z hZ s hs0 hsZ
  have hsmall0 : 0 ≤ ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    apply prod_nonneg
    intro p hp
    rw [mem_filter, Nat.mem_primesBelow] at hp
    linarith [hF1 p hp.1.2]
  have hbig0 : 0 ≤ ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)),
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    apply prod_nonneg
    intro p hp
    rw [mem_filter, Nat.mem_primesBelow] at hp
    linarith [hF1 p hp.1.2]
  calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s
      ≤ (∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)),
            (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))))) *
          ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
            (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := hE
    _ ≤ B * (K * Real.log Z) := mul_le_mul hbig hsmall hsmall0 (hbig0.trans hbig)
    _ = B * K * Real.log Z := by ring

/-- `RoughPlan.UMass` from `RoughPlan.UPins` (n26) and `RoughPlan.PrimeBounds` (n28). -/
theorem umass_of (hU : RoughPlan.UPins) (hPB : RoughPlan.PrimeBounds) : RoughPlan.UMass := by
  obtain ⟨K, hK⟩ := euler_le hU hPB
  refine ⟨2 * |K|, fun Z hZ N hN hNZ V => ?_⟩
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hL0 : 0 < Real.log Z := by linarith
  have hσ0 : 0 < 1 / (2 * Real.log Z) := by positivity
  have hσZ : 1 / (2 * Real.log Z) * Real.log Z ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have h2σZ : 1 / Real.log Z * Real.log Z ≤ 1 := by
    rw [div_mul_cancel₀ (1 : ℝ) hL0.ne']
  have h1 := hK Z hZ N hN hNZ (1 / (2 * Real.log Z)) hσ0.le hσZ V
  have h2 := hK Z hZ N hN hNZ (1 / Real.log Z) (by positivity) h2σZ V
  have hKabs := le_abs_self K
  have hKabs0 := abs_nonneg K
  constructor
  · calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))
        ≤ K * Real.log Z := h1
      _ ≤ 2 * |K| * Real.log Z := by nlinarith
  · have hterm : ∀ v ∈ Icc 1 V,
        |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v ≤
          (2 * Real.log Z) * (|RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z)) := by
      intro v hv
      have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
      have hv0 : (0 : ℝ) < v := by linarith
      have hlog := Real.log_natCast_le_rpow_div v hσ0
      have hA : 0 ≤ |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv0.le _)
      have hadd : (v : ℝ) ^ (1 / (2 * Real.log Z)) * (v : ℝ) ^ (1 / (2 * Real.log Z)) =
          (v : ℝ) ^ (1 / Real.log Z) := by
        rw [← Real.rpow_add hv0]
        congr 1
        field_simp
        ring
      calc |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v
          ≤ |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) *
              ((v : ℝ) ^ (1 / (2 * Real.log Z)) / (1 / (2 * Real.log Z))) :=
            mul_le_mul_of_nonneg_left hlog hA
        _ = (2 * Real.log Z) * (|RoughPlan.u Z N v| *
              ((v : ℝ) ^ (1 / (2 * Real.log Z)) * (v : ℝ) ^ (1 / (2 * Real.log Z)))) := by
            field_simp
        _ = (2 * Real.log Z) * (|RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z)) := by
            rw [hadd]
    calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v
        ≤ ∑ v ∈ Icc 1 V, (2 * Real.log Z) * (|RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z)) :=
          sum_le_sum hterm
      _ = (2 * Real.log Z) * ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z) := by
          rw [mul_sum]
      _ ≤ (2 * Real.log Z) * (K * Real.log Z) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * |K| * Real.log Z ^ 2 := by nlinarith

end P926
end SourceUMassP926


-- 原模块 UPinsP919
section SourceUPinsP919
/-!
Probe: a proof of `RoughPlan.UPins` (node n26), to measure its Lean price. Not a gate submission.
-/

open Finset

namespace P919U

/-! ## `u` and its pins (UPins) -/

/-- local factor of `u` at `p^k` -/
noncomputable def loc (Z : ℝ) (N p k : ℕ) : ℝ :=
  if (p : ℝ) ≤ Z ∨ p ∣ N then ((p : ℝ) ^ k)⁻¹ else -((p : ℝ) ^ k)⁻¹ / ((p : ℝ) - 1)

lemma u_eq (Z : ℝ) (N v : ℕ) (hv : v ≠ 0) :
    RoughPlan.u Z N v = ∏ p ∈ v.primeFactors, loc Z N p (v.factorization p) := by
  simp [RoughPlan.u, hv, loc]

lemma u_zero (Z : ℝ) (N : ℕ) : RoughPlan.u Z N 0 = 0 := by simp [RoughPlan.u]

lemma u_one (Z : ℝ) (N : ℕ) : RoughPlan.u Z N 1 = 1 := by simp [RoughPlan.u]

lemma u_prime_pow (Z : ℝ) (N p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) :
    RoughPlan.u Z N (p ^ j) = loc Z N p j := by
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [u_eq Z N _ hpj, Nat.primeFactors_prime_pow (by omega) hp, prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

lemma u_mul (Z : ℝ) (N a b : ℕ) (hab : Nat.Coprime a b) :
    RoughPlan.u Z N (a * b) = RoughPlan.u Z N a * RoughPlan.u Z N b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [u_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [u_zero]
  rw [u_eq Z N _ (mul_ne_zero ha hb), u_eq Z N _ ha, u_eq Z N _ hb,
    Nat.Coprime.primeFactors_mul hab, prod_union hab.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hpb : ¬ p ∣ b := fun h =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab hpa h)
    rw [Nat.factorization_mul_apply_of_coprime hab, Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hpa : ¬ p ∣ a := fun h =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab h hpb)
    rw [Nat.factorization_mul_apply_of_coprime hab, Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

theorem upins : RoughPlan.UPins := by
  refine ⟨fun Z N => ⟨u_zero Z N, u_one Z N⟩, fun Z N p j hp hj => u_prime_pow Z N p j hp hj,
    fun Z N a b hab => u_mul Z N a b hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (9 : ℕ) = 3 ^ 2 by norm_num, u_prime_pow _ _ _ _ (by norm_num) (by norm_num)]
    simp only [loc]; norm_num
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, u_prime_pow _ _ _ _ (by norm_num) (by norm_num)]
    simp only [loc]; norm_num
  · rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, u_mul _ _ _ _ (by norm_num),
      u_prime_pow _ _ _ _ (by norm_num) (by norm_num), u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (5 : ℕ) = 5 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (2 : ℕ) = 2 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num

end P919U
end SourceUPinsP919


-- 原模块 UProdP931
section SourceUProdP931
/-!
# UProdP931: `RoughPlan.UProd` (n39) from `RoughPlan.UPins` (n26)

Theorem `P931.uprod_of : RoughPlan.UPins → RoughPlan.UProd`, with `C = 2`.

* `u` is used only through the frozen statement `UPins` (values at `0`, `1`, prime powers, and
 multiplicativity on coprime arguments).
* Absolute summability: every partial sum of `|u|` is at most the Euler product of the local
 absolute sums `1 + |c_p|/(p-1)` (Mathlib's `EulerProduct.summable_and_hasSum_smoothNumbers_...`),
 which is at most `exp (K + 2)`, `K = ⌊Z⌋₊ + N + 2`.
* (i), (ii): Mathlib's `EulerProduct.eulerProduct`; the local sum is `1 + c_p/(p-1)`, i.e.
 `p/(p-1)` for `p ≤ Z` or `p ∣ N` and `1 - 1/(p-1)^2` otherwise; for `y ≥ ⌊Z⌋₊` the Euler product
 over `p ≤ y` is `cZ Z * P y`, and `cZ Z > 0`, so `P y → (∑ u)/cZ Z =: R`.
* (iii): for every `y`, `1 - 2/Z ≤ P y ≤ exp(s) ≤ 1 + 2 s`, `s = ∑_{p ∣ N, p > Z, p ≤ y} 1/(p-1)`,
 `s ≤ ω/(Z-1)`, `ω log Z ≤ log N`; the limit keeps the bound.
-/

open Finset Filter Topology

namespace P931

/-- The coefficient of `u` at prime powers: `u(p^e) = cf * p^{-e}` for `e ≥ 1`. -/
noncomputable def cf (Z : ℝ) (N p : ℕ) : ℝ :=
  if (p : ℝ) ≤ Z ∨ p ∣ N then 1 else -1 / ((p : ℝ) - 1)

/-- The partial product of the frozen statement `UProd` (i). -/
noncomputable def Pp (Z : ℝ) (N y : ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)),
    (if p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2)

lemma cf_abs_le_one (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) : |cf Z N p| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold cf
  split_ifs
  · simp
  · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    exact div_le_one_of_le₀ (by linarith) (by linarith)

lemma u_pow (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    RoughPlan.u Z N (p ^ e) = if e = 0 then 1 else cf Z N p * ((p : ℝ) ^ e)⁻¹ := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    simp [(hU.1 Z N).2]
  · rw [ite_eq_right (by omega), hU.2.1 Z N p e hp he]
    unfold cf
    split_ifs <;> ring

lemma norm_u_pow (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ‖RoughPlan.u Z N (p ^ e)‖ = if e = 0 then 1 else |cf Z N p| * ((p : ℝ) ^ e)⁻¹ := by
  rw [u_pow hU Z N hp e, Real.norm_eq_abs]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs
  · simp
  · rw [abs_mul, abs_inv, abs_of_pos (pow_pos hp0 e)]

/-- The local geometric series `1 + ∑_{e ≥ 1} c p^{-e} = 1 + c/(p-1)`. -/
lemma geom_local (c : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => if e = 0 then (1 : ℝ) else c * ((p : ℝ) ^ e)⁻¹)
      (1 + c / ((p : ℝ) - 1)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left c
  have hi := hasSum_ite_eq (0 : ℕ) (1 - c)
  have hs := hg.add hi
  convert hs using 1
  · funext e
    by_cases he : e = 0
    · subst he
      simp
    · simp [he, inv_pow]
  · have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hq : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
    rw [hq]
    field_simp
    ring

lemma hasSum_local (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => RoughPlan.u Z N (p ^ e)) (1 + cf Z N p / ((p : ℝ) - 1)) := by
  have := geom_local (cf Z N p) hp
  convert this using 1
  funext e
  exact u_pow hU Z N hp e

lemma hasSum_norm_local (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => ‖RoughPlan.u Z N (p ^ e)‖) (1 + |cf Z N p| / ((p : ℝ) - 1)) := by
  have := geom_local (|cf Z N p|) hp
  convert this using 1
  funext e
  exact norm_u_pow hU Z N hp e

/-- Every truncation of a nonnegative multiplicative series is at most the Euler product over the
primes below the truncation point. -/
lemma sum_range_le_euler {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfz : f 0 = 0) (hf1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖)) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) := by
  have hH := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum n).2
  have hH2 := (hasSum_subtype_iff_indicator (f := f) (s := (n.smoothNumbers : Set ℕ))).mp hH
  calc ∑ i ∈ range n, f i = ∑ i ∈ range n, Set.indicator (n.smoothNumbers) f i := by
        refine sum_congr rfl fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0
          simp [Set.indicator_apply, hfz]
        · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos (mem_range.mp hi))]
    _ ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) :=
        sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => hf0 j) i) hH2

/-- `∏ (1 + a_i) ≤ exp (∑ a_i)` for `a_i ≥ 0`. -/
lemma prod_one_add_le_exp (S : Finset ℕ) (a : ℕ → ℝ) (h : ∀ i ∈ S, 0 ≤ a i) :
    ∏ i ∈ S, (1 + a i) ≤ Real.exp (∑ i ∈ S, a i) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun i hi => by linarith [h i hi]) (fun i _ => ?_)
  linarith [Real.add_one_le_exp (a i)]

/-- Weierstrass: `1 - ∑ c_i ≤ ∏ (1 - c_i)` for `0 ≤ c_i ≤ 1`. -/
lemma one_sub_sum_le_prod (S : Finset ℕ) (c : ℕ → ℝ) (h0 : ∀ i ∈ S, 0 ≤ c i)
    (h1 : ∀ i ∈ S, c i ≤ 1) : 1 - ∑ i ∈ S, c i ≤ ∏ i ∈ S, (1 - c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hca0 := h0 a (mem_insert_self a S)
    have hca1 := h1 a (mem_insert_self a S)
    have hsum0 : 0 ≤ ∑ i ∈ S, c i := sum_nonneg (fun i hi => h0 i (mem_insert_of_mem hi))
    have hm : (1 - c a) * (1 - ∑ i ∈ S, c i) ≤ (1 - c a) * ∏ i ∈ S, (1 - c i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

/-- `exp s ≤ 1 + 2 s` for `0 ≤ s ≤ 1`. -/
lemma exp_le_one_add_two_mul {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.exp s ≤ 1 + 2 * s := by
  have h := Real.exp_bound (x := s) (by rw [abs_of_nonneg h0]; exact h1) (n := 1) one_pos
  have h' : |Real.exp s - 1| ≤ s * 2 := by
    simpa [abs_of_nonneg h0] using h
  have := (abs_le.mp h').2
  linarith

/-- Telescoping tail: `∑_{k ∈ S} 1/(k-1)^2 ≤ 1/(m-1)` when every `k ∈ S` exceeds `m ≥ 2`. -/
lemma tail_sq {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) (hS : ∀ k ∈ S, m < k) :
    ∑ k ∈ S, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 1) := by
  have key : ∀ y : ℕ, m ≤ y →
      ∑ k ∈ Ioc m y, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / ((y : ℝ) - 1) := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [sum_Ioc_succ_top hy]
      have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast le_trans hm hy
      have hy1 : (0 : ℝ) < (y : ℝ) - 1 := by linarith
      have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
      have hc : ((y + 1 : ℕ) : ℝ) - 1 = (y : ℝ) := by push_cast; ring
      rw [hc]
      have e1 : 1 / ((y : ℝ) - 1) - 1 / (y : ℝ) = 1 / (((y : ℝ) - 1) * y) := by
        field_simp
        ring
      have e2 : 1 / (y : ℝ) ^ 2 ≤ 1 / (((y : ℝ) - 1) * y) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  set y := max m (S.sup id) with hydef
  have hsub : S ⊆ Ioc m y := by
    intro k hk
    rw [mem_Ioc]
    refine ⟨hS k hk, ?_⟩
    have : k ≤ S.sup id := le_sup (f := id) hk
    omega
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast le_trans hm (le_max_left _ _)
  have hlast : 0 ≤ 1 / ((y : ℝ) - 1) := by
    apply div_nonneg zero_le_one
    linarith
  calc ∑ k ∈ S, 1 / ((k : ℝ) - 1) ^ 2 ≤ ∑ k ∈ Ioc m y, 1 / ((k : ℝ) - 1) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / ((m : ℝ) - 1) - 1 / ((y : ℝ) - 1) := key y (le_max_left _ _)
    _ ≤ 1 / ((m : ℝ) - 1) := by linarith

/-- Absolute summability of `u Z N` for `N ≥ 1` (any real `Z`). -/
lemma summable_norm_u (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun v : ℕ => ‖RoughPlan.u Z N v‖) := by
  set K : ℕ := ⌊Z⌋₊ + N + 2 with hKdef
  refine summable_of_sum_range_le (c := Real.exp ((K : ℝ) + 2)) (fun n => norm_nonneg _)
    (fun n => ?_)
  set f : ℕ → ℝ := fun v => ‖RoughPlan.u Z N v‖ with hfdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => norm_nonneg _
  have hfz : f 0 = 0 := by simp [f, (hU.1 Z N).1]
  have hf1 : f 1 = 1 := by simp [f, (hU.1 Z N).2]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [f]
    rw [hU.2.2.1 Z N m n h, norm_mul]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
    intro p hp
    simp only [f, norm_norm]
    exact (hasSum_norm_local hU Z N hp).summable
  have hterm : ∀ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1) ≤
      if p ≤ K then 1 else 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    split_ifs with hpK
    · exact div_le_one_of_le₀ (by linarith [cf_abs_le_one Z N hpp]) hp1.le
    · have hZp : Z < (p : ℝ) := by
        have h3 := Nat.lt_floor_add_one Z
        have h4 : ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌊Z⌋₊ + 1 ≤ p)
        push_cast at h4
        linarith
      have hnd : ¬ p ∣ N := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hcf : cf Z N p = -1 / ((p : ℝ) - 1) := by
        unfold cf
        rw [ite_eq_right]
        push Not
        exact ⟨hZp, hnd⟩
      rw [hcf, abs_div, abs_neg, abs_one, abs_of_pos hp1, div_div, ← pow_two]
  have hsumle : ∑ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1) ≤ (K : ℝ) + 2 := by
    calc ∑ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1)
        ≤ ∑ p ∈ n.primesBelow, (if p ≤ K then (1 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2) :=
          sum_le_sum hterm
      _ = ∑ p ∈ n.primesBelow.filter (fun p => p ≤ K), (1 : ℝ) +
            ∑ p ∈ n.primesBelow.filter (fun p => ¬ p ≤ K), 1 / ((p : ℝ) - 1) ^ 2 := sum_ite _ _
      _ ≤ ((K : ℝ) + 1) + 1 := by
          apply add_le_add
          · rw [sum_const, nsmul_eq_mul, mul_one]
            have hsub : n.primesBelow.filter (fun p => p ≤ K) ⊆ range (K + 1) := by
              intro p hp
              rw [mem_filter] at hp
              rw [mem_range]
              omega
            have := card_le_card hsub
            rw [card_range] at this
            exact_mod_cast this
          · have hK2 : 2 ≤ K := by omega
            have ht := tail_sq hK2 (n.primesBelow.filter (fun p => ¬ p ≤ K)) (by
              intro k hk
              rw [mem_filter] at hk
              omega)
            have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
              have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 3 ≤ K)
              linarith
            have : 1 / ((K : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hK1 (by linarith)
            linarith
      _ = (K : ℝ) + 2 := by ring
  calc ∑ i ∈ range n, ‖RoughPlan.u Z N i‖ = ∑ i ∈ range n, f i := rfl
    _ ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) := sum_range_le_euler hf0 hfz hf1 hmul hsum n
    _ = ∏ p ∈ n.primesBelow, (1 + |cf Z N p| / ((p : ℝ) - 1)) := by
        refine prod_congr rfl fun p hp => ?_
        exact (hasSum_norm_local hU Z N (Nat.prime_of_mem_primesBelow hp)).tsum_eq
    _ ≤ Real.exp (∑ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1)) := by
        apply prod_one_add_le_exp
        intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
        exact div_nonneg (abs_nonneg _) (by linarith)
    _ ≤ Real.exp ((K : ℝ) + 2) := Real.exp_le_exp.mpr hsumle

lemma cZ_pos (Z : ℝ) : 0 < Rough.cZ Z := by
  unfold Rough.cZ
  apply prod_pos
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  apply div_pos <;> linarith

/-- For `y ≥ ⌊Z⌋₊`, the Euler product over the primes `p ≤ y` is `cZ Z * Pp Z N y`. -/
lemma euler_eq (Z : ℝ) (N : ℕ) (y : ℕ) (hy : ⌊Z⌋₊ ≤ y) :
    ∏ p ∈ (y + 1).primesBelow, (1 + cf Z N p / ((p : ℝ) - 1)) = Rough.cZ Z * Pp Z N y := by
  rw [← prod_filter_mul_prod_filter_not ((y + 1).primesBelow) (fun p : ℕ => (p : ℝ) ≤ Z)]
  have hA : ((y + 1).primesBelow.filter (fun p : ℕ => (p : ℝ) ≤ Z)) =
      (Icc 1 ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, hpZ⟩
      exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).mpr hpZ⟩, hp⟩
    · rintro ⟨⟨_, hpZ⟩, hp⟩
      exact ⟨⟨by omega, hp⟩, (Nat.le_floor_iff' hp.ne_zero).mp hpZ⟩
  have hB : ((y + 1).primesBelow.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z)) =
      (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)) := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, mem_Icc, not_le]
    constructor
    · rintro ⟨⟨hpy, hp⟩, hpZ⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp, hpZ⟩
    · rintro ⟨⟨_, hpy⟩, hp, hpZ⟩
      exact ⟨⟨by omega, hp⟩, hpZ⟩
  rw [hA, hB]
  unfold Rough.cZ Pp
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hp' := mem_filter.mp hp
    have hpZ : (p : ℝ) ≤ Z := (Nat.le_floor_iff' hp'.2.ne_zero).mp (mem_Icc.mp hp'.1).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.2.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hcf : cf Z N p = 1 := by
      unfold cf
      rw [ite_eq_left (Or.inl hpZ)]
    rw [hcf]
    field_simp
    ring
  · refine prod_congr rfl fun p hp => ?_
    have hp' := mem_filter.mp hp
    have hpZ : Z < (p : ℝ) := hp'.2.2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.2.1.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold cf
    by_cases hd : p ∣ N
    · rw [ite_eq_left (Or.inr hd), ite_eq_left hd]
      field_simp
      ring
    · rw [ite_eq_right (by push Not; exact ⟨hpZ, hd⟩), ite_eq_right hd]
      field_simp
      ring

/-- Clause (iii) for every partial product: `|Pp Z N y - 1| ≤ 2 (1 + log N)/Z`. -/
lemma Pp_bound (Z : ℝ) (N : ℕ) (hN : 1 ≤ N) (hZ : Real.exp 2 ≤ Z) (hNZ : Real.log N ≤ Z)
    (y : ℕ) : |Pp Z N y - 1| ≤ 2 * (1 + Real.log N) / Z := by
  have he1 := Real.exp_one_gt_d9
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hZ7 : (7 : ℝ) ≤ Z := by
    have : (7 : ℝ) ≤ Real.exp 2 := by
      rw [he2]
      nlinarith
    linarith
  have hZpos : 0 < Z := by linarith
  have hlogZ : 2 ≤ Real.log Z := (Real.le_log_iff_exp_le hZpos).mpr hZ
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set S := (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)) with hSdef
  have hS : ∀ p ∈ S, p.Prime ∧ Z < (p : ℝ) := fun p hp => (mem_filter.mp hp).2
  have hS2 : ∀ p ∈ S, (2 : ℝ) ≤ (p : ℝ) := fun p hp => by exact_mod_cast (hS p hp).1.two_le
  -- the two comparison sequences
  set b : ℕ → ℝ := fun p => if p ∣ N then 1 / ((p : ℝ) - 1) else 0 with hbdef
  set c : ℕ → ℝ := fun p => if p ∣ N then 0 else 1 / ((p : ℝ) - 1) ^ 2 with hcdef
  have hc1 : ∀ p ∈ S, c p ≤ 1 := by
    intro p hp
    have h2 := hS2 p hp
    simp only [c]
    split_ifs
    · exact zero_le_one
    · apply div_le_one_of_le₀ _ (by positivity)
      nlinarith
  have hc0 : ∀ p ∈ S, 0 ≤ c p := by
    intro p hp
    simp only [c]
    split_ifs
    · exact le_refl 0
    · positivity
  have hb0 : ∀ p ∈ S, 0 ≤ b p := by
    intro p hp
    have h2 := hS2 p hp
    simp only [b]
    split_ifs
    · exact div_nonneg zero_le_one (by linarith)
    · exact le_refl 0
  have hG0 : ∀ p ∈ S, 0 ≤ (if p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have h2 := hS2 p hp
    have := hc1 p hp
    simp only [c] at this
    split_ifs with hd
    · exact div_nonneg (by linarith) (by linarith)
    · rw [ite_eq_right hd] at this
      linarith
  have hup : Pp Z N y ≤ Real.exp (∑ p ∈ S, b p) := by
    calc Pp Z N y ≤ ∏ p ∈ S, (1 + b p) := by
          refine prod_le_prod₀ hG0 (fun p hp => ?_)
          have h2 := hS2 p hp
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          simp only [b]
          split_ifs
          · field_simp
            ring_nf
            rfl
          · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
            linarith
      _ ≤ Real.exp (∑ p ∈ S, b p) := prod_one_add_le_exp S b hb0
  have hlow : 1 - ∑ p ∈ S, c p ≤ Pp Z N y := by
    calc 1 - ∑ p ∈ S, c p ≤ ∏ p ∈ S, (1 - c p) := one_sub_sum_le_prod S c hc0 hc1
      _ ≤ Pp Z N y := by
          refine prod_le_prod₀ (fun p hp => by linarith [hc1 p hp]) (fun p hp => ?_)
          have h2 := hS2 p hp
          simp only [c]
          split_ifs
          · rw [sub_zero]
            rw [one_le_div (by linarith)]
            linarith
          · exact le_refl _
  -- the primes above `Z` dividing `N`
  set T := S.filter (fun p => p ∣ N) with hTdef
  have hsumb : ∑ p ∈ S, b p = ∑ p ∈ T, 1 / ((p : ℝ) - 1) :=
    (Finset.sum_filter (s := S) (fun p => p ∣ N) (fun p => 1 / ((p : ℝ) - 1))).symm
  have hTdvd : ∏ p ∈ T, p ∣ N := by
    have hsub : T ⊆ N.primeFactors := by
      intro p hp
      have hp' := mem_filter.mp hp
      rw [Nat.mem_primeFactors]
      exact ⟨(hS p hp'.1).1, hp'.2, by omega⟩
    exact (prod_dvd_prod_of_subset T N.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd N)
  have hTle : (∏ p ∈ T, (p : ℝ)) ≤ (N : ℝ) := by
    have h1 := Nat.le_of_dvd (by omega) hTdvd
    have h2 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_prod] at h2
  have hZT : Z ^ T.card ≤ ∏ p ∈ T, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hZpos.le) (fun p hp => (hS p (mem_filter.mp hp).1).2.le)
  have hlog : (T.card : ℝ) * Real.log Z ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hZpos _) (hZT.trans hTle)
  have hcard : (T.card : ℝ) ≤ Real.log N / 2 := by
    have h0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hsb : ∑ p ∈ S, b p ≤ Real.log N / (2 * (Z - 1)) := by
    rw [hsumb]
    calc ∑ p ∈ T, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ T, 1 / (Z - 1) := by
          refine sum_le_sum fun p hp => ?_
          have hpZ := (hS p (mem_filter.mp hp).1).2
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      _ = (T.card : ℝ) * (1 / (Z - 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Real.log N / 2) * (1 / (Z - 1)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one (by linarith))
      _ = Real.log N / (2 * (Z - 1)) := by
          field_simp
  have hsb0 : 0 ≤ ∑ p ∈ S, b p := sum_nonneg hb0
  have hsb1 : ∑ p ∈ S, b p ≤ 1 := by
    have : Real.log N / (2 * (Z - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hexp := exp_le_one_add_two_mul hsb0 hsb1
  -- the tail of the ordinary primes
  have hfl2 : 2 ≤ ⌊Z⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsc : ∑ p ∈ S, c p ≤ 2 / Z := by
    calc ∑ p ∈ S, c p ≤ ∑ p ∈ S, 1 / ((p : ℝ) - 1) ^ 2 := by
          refine sum_le_sum fun p hp => ?_
          simp only [c]
          split_ifs
          · positivity
          · exact le_refl _
      _ ≤ 1 / ((⌊Z⌋₊ : ℝ) - 1) := by
          apply tail_sq hfl2 S
          intro k hk
          have hkZ := (hS k hk).2
          have hfl : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le hZpos.le
          exact_mod_cast (lt_of_le_of_lt hfl hkZ)
      _ ≤ 2 / Z := by
          have hfl := Nat.lt_floor_add_one Z
          rw [div_le_div_iff₀ (by linarith) hZpos]
          linarith
  rw [abs_le]
  constructor
  · have : 2 / Z ≤ 2 * (1 + Real.log N) / Z := by
      apply div_le_div_of_nonneg_right _ hZpos.le
      linarith
    linarith
  · have : 2 * (Real.log N / (2 * (Z - 1))) ≤ 2 * (1 + Real.log N) / Z := by
      have hZ1 : 0 < Z - 1 := by linarith
      rw [show 2 * (Real.log N / (2 * (Z - 1))) = Real.log N / (Z - 1) by field_simp]
      rw [div_le_div_iff₀ hZ1 hZpos]
      nlinarith
    linarith

/-- `RoughPlan.UProd` from `RoughPlan.UPins`, with `C = 2`. -/
theorem uprod_of (hU : RoughPlan.UPins) : RoughPlan.UProd := by
  refine ⟨2, fun Z N hN => ?_⟩
  have hsn := summable_norm_u hU Z N hN
  have hs : Summable (fun v => RoughPlan.u Z N v) := hsn.of_norm
  have hcZ := cZ_pos Z
  have hE := EulerProduct.eulerProduct (f := fun v => RoughPlan.u Z N v) (hU.1 Z N).2
    (fun {m n} h => hU.2.2.1 Z N m n h) hsn (hU.1 Z N).1
  have hE1 := hE.comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun y : ℕ => Rough.cZ Z * Pp Z N y) atTop
      (𝓝 (∑' v, RoughPlan.u Z N v)) := by
    refine hE1.congr' ?_
    filter_upwards [eventually_ge_atTop ⌊Z⌋₊] with y hy
    simp only [Function.comp]
    rw [← euler_eq Z N y hy]
    refine prod_congr rfl fun p hp => ?_
    exact (hasSum_local hU Z N (Nat.prime_of_mem_primesBelow hp)).tsum_eq
  have hP : Tendsto (fun y : ℕ => Pp Z N y) atTop
      (𝓝 ((∑' v, RoughPlan.u Z N v) / Rough.cZ Z)) := by
    have := hT.div_const (Rough.cZ Z)
    simpa [mul_div_cancel_left₀ _ hcZ.ne'] using this
  refine ⟨(∑' v, RoughPlan.u Z N v) / Rough.cZ Z, hP, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hcZ.ne']
    exact hs.hasSum
  · intro hZ hNZ
    exact le_of_tendsto' ((hP.sub_const 1).abs) (fun y => Pp_bound Z N hN hZ hNZ y)

end P931
end SourceUProdP931


-- 原模块 UProdTruncP931
section SourceUProdTruncP931
/-!
# UProdTruncP931: `RoughPlan.UProdTrunc` (n40) from `RoughPlan.UProd` (n39) and
`RoughPlan.UMass` (n29)

Theorem `P931T.uprodtrunc_of : RoughPlan.UProd → RoughPlan.UMass → RoughPlan.UProdTrunc`, with
`C = max C₁ C₂` (`C₁` from `UProd`, `C₂` from the first part of `UMass`).

With `S = ∑_{1 ≤ v ≤ ⌊W⌋₊} u v`, `T = cZ Z * R = ∑ u` (UProd (ii)) and `σ = 1/(2 log Z)`:
for `n > ⌊W⌋₊`, `|∑_{v < n} u v - S| ≤ ∑_{⌊W⌋₊ < v < n} |u v| ≤ W^{-σ} ∑_{1 ≤ v ≤ n} |u v| v^σ
≤ W^{-σ} C₂ log Z` (every `v > ⌊W⌋₊` has `v > W`; UMass for the truncation `n`), so in the limit
`|T - S| ≤ C₂ log Z W^{-σ}`; and `|T - cZ| = cZ |R - 1| ≤ C₁ cZ (1 + log N)/Z` (UProd (iii)).
-/

open Finset Filter Topology

namespace P931T

lemma cZ_pos (Z : ℝ) : 0 < Rough.cZ Z := by
  unfold Rough.cZ
  apply prod_pos
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  apply div_pos <;> linarith

/-- `RoughPlan.UProdTrunc` from `RoughPlan.UProd` and `RoughPlan.UMass`. -/
theorem uprodtrunc_of (h1 : RoughPlan.UProd) (h2 : RoughPlan.UMass) : RoughPlan.UProdTrunc := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun Z hZ N hN hNZ W hW => ?_⟩
  obtain ⟨R, -, hsum, hR⟩ := hC1 Z N hN
  have hR' := hR hZ hNZ
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := (Real.le_log_iff_exp_le hZpos).mpr hZ
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hcZ := cZ_pos Z
  have hu0 : RoughPlan.u Z N 0 = 0 := by simp [RoughPlan.u]
  set σ : ℝ := 1 / (2 * Real.log Z) with hσdef
  have hσ : 0 < σ := by
    rw [hσdef]
    apply div_pos one_pos
    linarith
  have hWpos : 0 < W := by linarith
  have hWσ : 0 < W ^ (-σ) := Real.rpow_pos_of_pos hWpos _
  set k : ℕ := ⌊W⌋₊ with hk
  set S : ℝ := ∑ v ∈ Icc 1 k, RoughPlan.u Z N v with hS
  -- the tail of the series beyond `⌊W⌋₊`
  have htail : |Rough.cZ Z * R - S| ≤ C2 * Real.log Z * W ^ (-σ) := by
    have hT := hsum.tendsto_sum_nat
    have hT2 : Tendsto (fun n : ℕ => |∑ i ∈ range n, RoughPlan.u Z N i - S|) atTop
        (𝓝 |Rough.cZ Z * R - S|) := (hT.sub_const S).abs
    refine le_of_tendsto hT2 ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hsplit : ∑ i ∈ range n, RoughPlan.u Z N i =
        S + ∑ i ∈ Ico (k + 1) n, RoughPlan.u Z N i := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (k + 1)) hn,
        sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1), hu0, zero_add, hS,
        Ico_add_one_right_eq_Icc]
    rw [hsplit, add_sub_cancel_left]
    calc |∑ i ∈ Ico (k + 1) n, RoughPlan.u Z N i|
        ≤ ∑ i ∈ Ico (k + 1) n, |RoughPlan.u Z N i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico (k + 1) n, |RoughPlan.u Z N i| * (i : ℝ) ^ σ * W ^ (-σ) := by
          refine sum_le_sum fun i hi => ?_
          have hi1 : k + 1 ≤ i := (mem_Ico.mp hi).1
          have hWi : W ≤ (i : ℝ) := by
            have h3 := Nat.lt_floor_add_one W
            have h4 : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
            push_cast at h4
            linarith
          have hpow : W ^ σ ≤ (i : ℝ) ^ σ := Real.rpow_le_rpow hWpos.le hWi hσ.le
          have hWσ' : 0 < W ^ σ := Real.rpow_pos_of_pos hWpos _
          have h1 : 1 ≤ (i : ℝ) ^ σ * W ^ (-σ) := by
            rw [Real.rpow_neg hWpos.le, le_mul_inv_iff₀ hWσ', one_mul]
            exact hpow
          calc |RoughPlan.u Z N i| = |RoughPlan.u Z N i| * 1 := (mul_one _).symm
            _ ≤ |RoughPlan.u Z N i| * ((i : ℝ) ^ σ * W ^ (-σ)) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |RoughPlan.u Z N i| * (i : ℝ) ^ σ * W ^ (-σ) := by ring
      _ = (∑ i ∈ Ico (k + 1) n, |RoughPlan.u Z N i| * (i : ℝ) ^ σ) * W ^ (-σ) := by
          rw [sum_mul]
      _ ≤ (∑ i ∈ Icc 1 n, |RoughPlan.u Z N i| * (i : ℝ) ^ σ) * W ^ (-σ) := by
          apply mul_le_mul_of_nonneg_right _ hWσ.le
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi
            rw [mem_Ico] at hi
            rw [mem_Icc]
            omega
          · intro i _ _
            exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (C2 * Real.log Z) * W ^ (-σ) := by
          apply mul_le_mul_of_nonneg_right _ hWσ.le
          exact (hC2 Z hZ N hN hNZ n).1
      _ = C2 * Real.log Z * W ^ (-σ) := rfl
  -- the product
  have hmid : |Rough.cZ Z * R - Rough.cZ Z| ≤ C1 * ((1 + Real.log N) / Z) * Rough.cZ Z := by
    have e1 : Rough.cZ Z * R - Rough.cZ Z = Rough.cZ Z * (R - 1) := by ring
    rw [e1, abs_mul, abs_of_pos hcZ]
    calc Rough.cZ Z * |R - 1| ≤ Rough.cZ Z * (C1 * (1 + Real.log N) / Z) :=
          mul_le_mul_of_nonneg_left hR' hcZ.le
      _ = C1 * ((1 + Real.log N) / Z) * Rough.cZ Z := by ring
  have hX : 0 ≤ (1 + Real.log N) / Z * Rough.cZ Z :=
    mul_nonneg (div_nonneg (by linarith) hZpos.le) hcZ.le
  have hY : 0 ≤ Real.log Z * W ^ (-σ) := mul_nonneg (by linarith) hWσ.le
  have hC1le : C1 * ((1 + Real.log N) / Z) * Rough.cZ Z ≤
      max C1 C2 * ((1 + Real.log N) / Z) * Rough.cZ Z := by
    have := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hX
    simpa only [mul_assoc] using this
  have hC2le : C2 * Real.log Z * W ^ (-σ) ≤ max C1 C2 * Real.log Z * W ^ (-σ) := by
    have := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hY
    simpa only [mul_assoc] using this
  calc |S - Rough.cZ Z| = |(S - Rough.cZ Z * R) + (Rough.cZ Z * R - Rough.cZ Z)| := by
        ring_nf
    _ ≤ |S - Rough.cZ Z * R| + |Rough.cZ Z * R - Rough.cZ Z| := abs_add_le _ _
    _ = |Rough.cZ Z * R - S| + |Rough.cZ Z * R - Rough.cZ Z| := by rw [abs_sub_comm]
    _ ≤ C2 * Real.log Z * W ^ (-σ) + C1 * ((1 + Real.log N) / Z) * Rough.cZ Z :=
        add_le_add htail hmid
    _ ≤ max C1 C2 * ((1 + Real.log N) / Z) * Rough.cZ Z + max C1 C2 * Real.log Z * W ^ (-σ) := by
        linarith

end P931T
end SourceUProdTruncP931


-- 原模块 VPProof923
section SourceVPProof923
namespace VPProof923

lemma exp_sqrt_bound (A c L : ℝ) (hA : 0 < A) (hc : 0 < c) (hL : 0 < L) :
    Real.exp (-c * Real.sqrt L) ≤
      Real.exp (-2 * A * Real.log (c / (2 * A))) * L ^ (-A) := by
  let d : ℝ := c / (2 * A)
  have hd : 0 < d := div_pos hc (mul_pos (by norm_num) hA)
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hlog := Real.log_le_self (mul_pos hd hs).le
  rw [Real.log_mul hd.ne' hs.ne', Real.log_sqrt hL.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * A by positivity)
  have hid : (2 * A) * d = c := by dsimp [d]; field_simp
  have hexp : -c * Real.sqrt L ≤ -2 * A * Real.log d + Real.log L * (-A) := by
    nlinarith [hmul, hid]
  calc
    Real.exp (-c * Real.sqrt L) ≤
        Real.exp (-2 * A * Real.log d + Real.log L * (-A)) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (-2 * A * Real.log (c / (2 * A))) * L ^ (-A) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hL]

theorem vp_to_pnt : RoughPins.VPtoPNT := by
  intro hVP
  obtain ⟨c, C, hc, hC⟩ := hVP
  intro A hA
  let K : ℝ := Real.exp (-2 * A * Real.log (c / (2 * A)))
  refine ⟨max C 0 * K, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hdecay := exp_sqrt_bound A c (Real.log x) hA hc hL
  have hmax : 0 ≤ max C 0 := le_max_right _ _
  calc
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)|
        ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := hC x hx
    _ ≤ max C 0 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hx0) (Real.exp_pos _).le
    _ ≤ max C 0 * x * (K * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left hdecay (mul_nonneg hmax hx0)
    _ = (max C 0 * K) * x * Real.log x ^ (-A) := by ring

end VPProof923
end SourceVPProof923

-- 原模块 AuditRO

namespace AuditRO

theorem n26 : RoughPlan.UPins := P919U.upins
theorem n27 : RoughPlan.ConvId := P919C.convid_of n26
theorem n18 : MertensV3.CorePins := MertensV3.corePins
theorem n20 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n18
theorem n21 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n18
theorem n22 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n21
theorem n23 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n21
theorem n19 : MertensV3.First := MertensV3.first_of n20 n22 n23
theorem n16 : Band.VsumPins := Band.vsumPins
theorem n24 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n18 n16
theorem n28 : RoughPlan.PrimeBounds := P925.primeBounds_of n19 n24 n23
theorem n29 : RoughPlan.UMass := P926.umass_of n26 n28
theorem n30 : RoughPlan.MuElem := MuElem929.main
theorem n31 : RoughPlan.MuCauchy := MuCauchy927.muCauchy
theorem n33 : RoughPlan.MuLogSum := MuLog929.muLogSum n31 n28
theorem n13 : RoughPins.VPtoPNT := VPProof923.vp_to_pnt
theorem n35 : RoughPlan.MuLogOverN := MuLogOverN932.main n31 n33 n13
theorem n36 : RoughPlan.LogBound := LogBound932.main n35
theorem n38 : RoughPlan.Tail := TailProof934.main n29 n30 n36
theorem n41 : RoughPlan.AsmD := AsmDE933.asmD_of n27 n29 n38
theorem n39 : RoughPlan.UProd := P931.uprod_of n26
theorem n40 : RoughPlan.UProdTrunc := P931T.uprodtrunc_of n39 n29
theorem n42 : RoughPlan.AsmE := AsmDE933.asmE_of n27 n29 n38 n40
theorem n32 : RoughPlan.MuSum0 := MuSum929.muSum0 n31
theorem n34 : RoughPlan.MuOverN := MuOverN932.main n31 n32 n13
theorem n7 : Rough.MainA := RoughRoot928.mainA n41 n42 n34 n35

end AuditRO

#print axioms AuditRO.n7
