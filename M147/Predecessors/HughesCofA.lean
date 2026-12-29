module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- Cof2Plan
section
/-!
# Cof2Plan: the frozen decomposition of `Cof2.Main` (Cofactor2)

Imports the frozen `Cof2Defs` (namespace `Cof2`) by name, and through it `CofDefs`, `EngAsmDefs`, `TypeIDefs`,
`RoughDefs`, `MsDefs`. Fresh namespace `Cof2Plan`. Only definitions and closed `Prop`s; no proofs.
the paper lines 61, 239-243, 598-636.

`L = log x`, `Z = Rough.Zc x κ = exp(L^{1-κ})`, `U = x^{1/5}`, `E = x^{1/100}`, `Q = ⌊x^{9/20}⌋`,
`R_Z = ArcsMS.RZ Z` (`1` iff every prime factor exceeds `Z`; completely multiplicative on `n ≥ 1`),
`𝔉(N) = TypeI.Fb X (sig ξ) γ N`, `N = 𝔞n + ν`. `M0 𝔞 ν = 2𝔞|ν|`: being coprime to `M0` is being coprime to
the paper's `𝔯 = rad(2𝔞ν)`; `Pfr 𝔞 ν w e` is the paper's `e ∣ P_𝔯(w)` (`e` squarefree, coprime to `𝔯`,
every prime factor `≤ w`).

Pieces of `Λ` (Vaughan's identity with both parameters `U`, multiplied by `R_Z`, lines 609-617):
* `pp n = (1 - R_Z(n)) Λ(n)` (the prime powers of primes `≤ Z`),
* `t1 n = ∑_{d ∣ n, d ≤ U} μ(d) R_Z(d) R_Z(n/d) log(n/d)`,
* `t2 n = ∑_{d ∣ n} ∑_{ℓ ∣ n/d, d, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) R_Z(n/(dℓ))`,
* `t3 n = ∑_{d ∣ n, d > U} μ(d) R_Z(d) c_U(n/d) R_Z(n/d)`, `c_U(r) = ∑_{ℓ ∣ r, ℓ > U} Λ(ℓ)`.
Type I weights (after `R_Z(k) = ∑_{e ∣ k, e ∣ P_𝔯(Z)} μ(e)` on `(k, 𝔯) = 1`, truncated at `e ≤ E`):
* `W1a y = ∑_{de = y, d ≤ U} μ(d) R_Z(d) μ_E(e)` (the `log n` part of `T1`),
* `W1 y = -∑_{de = y, d ≤ U} μ(d) R_Z(d) log d μ_E(e)` (the `-log d` part of `T1`, line 619),
* `W2 y = ∑_{dℓe = y, d, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) μ_E(e)` (`T2`),
* `Wmod w y = c(w) μ(y) 1_{y ∣ P_𝔯(w), y ≤ E}` (the model, lines 598-605), `c(w) = Rough.cZ w`,
 where `μ_E(e) = μ(e) 1_{e ∣ P_𝔯(Z), e ≤ E}`.
Sums:
* `Sn c = ∑_{⌊x⌋ < n ≤ ⌊2x⌋} c(n) 𝔉(𝔞n+ν)` (`Sn (Λ - Lw w)` is the sum of `Cof2.Cof2Body`, by `rfl`),
* `TI lam W = ∑_{y ≤ Q} W_y ∑_{⌊x⌋ < n ≤ ⌊2x⌋, y ∣ n, (n, 𝔯) = 1} lam(n) 𝔉(𝔞n+ν)` (`lam = 1` or `log`),
* `MT lam W R0 = ∑_{r ≤ R0} ∑*_{ψ mod r} ψ̄(ν) ∑_{⌊x⌋ < n ≤ ⌊2x⌋, (n, 𝔯) = 1} lam(n) 𝔉(N) ψ(N) V_r(N)`,
 `V_r = TypeI.Vr Q W r`: the main term of Lemma lem:typeI, written in the variable `n`.

The statements (each closed, meant to be true exactly as written):
* `PrimeBounds` : the Mertens consequence: `∑_{p ≤ y} 1/p ≤ log log y + C`, `∏_{p ≤ y} (1-1/p)^{-1} ≤ C log y`.
* `Vaughan` : step (2), exact: `∑ Λ F = ∑ pp F + ∑ t1 F - ∑ t2 F + ∑ t3 F` on `(x, 2x]`, every `F`, `x ≥ 1`.
* `PrimePower` : `‖Sn pp‖ ≤ C x L^{-A}`.
* `ModelTypeI` : step (1): the divisor-sum form of `Lw` on `(n, 𝔯) = 1`, `Lw = 0` on `(n, 𝔯) > 1`, and the
 truncation `‖Sn (Lw w) - TI 1 (Wmod w)‖ ≤ C x L^{-A}`.
* `T12Trunc` : step (4), the truncation for `T1`, `T2`: `‖Sn t1 - Sn t2 - (TI log W1a + TI 1 W1 - TI 1 W2)‖`.
* `T3Engine` : step (3): `EngineBody → ‖Sn t3‖ ≤ C x L^{-A}` (`K0` from the engine; no Shiu).
* `T12TypeI` : step (4): `TypeIBody → ApBody → VIn →` there is ONE exponent `C3` with
 `‖TI lam W - MT lam W L^{B1}‖ ≤ C x L^{C3} L^{-B1/3}` for the four weights, every `K0`, `10 B1 ≤ C_♭`.
* `VrMain` : steps (5)-(6): `RoughABody → VIn →` there is ONE exponent `c0` such that for `B1 ≥ A + c0`
 and `L^{2B1} ≤ w ≤ Z`: `MT log W1a`, `MT 1 W2` and `MT 1 W1 - MT 1 (Wmod w)` are `≤ C x L^{-A}`.
* `Root` : the decomposition: the seven statements above give `Cof2.Main`, with `B = 2 B1`,
 `B1 = 3A + 3|C3| + |c0| + 3` (depending on `A` only, through `C3` and `c0`). `ShiuTau3` is not used.
* `PlanPins` : values that pin the definitions above.
-/

namespace Cof2Plan

open Dirty EngineEnd Finset

/-- `μ`, real valued. -/
noncomputable def mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- `M0 = 2 𝔞 |ν|` (same prime factors as `𝔯 = rad(2𝔞ν)`). -/
def M0 (fa : ℕ) (ν : ℤ) : ℕ := 2 * fa * ν.natAbs

/-- `e ∣ P_𝔯(w)`: `e` squarefree, coprime to `2𝔞ν`, and every prime factor of `e` is at most `w`. -/
def Pfr (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) : Prop :=
  Squarefree e ∧ Nat.Coprime e (M0 fa ν) ∧ ∀ p ∈ e.primeFactors, (p : ℝ) ≤ w

/-- `c_U(r) = ∑_{ℓ ∣ r, ℓ > U} Λ(ℓ)`. -/
noncomputable def cU (U : ℝ) (r : ℕ) : ℝ :=
  ∑ l ∈ r.divisors, if U < (l : ℝ) then ArithmeticFunction.vonMangoldt l else 0

/-- `(1 - R_Z(n)) Λ(n)`. -/
noncomputable def pp (x κ : ℝ) (n : ℕ) : ℝ :=
  (1 - ArcsMS.RZ (Rough.Zc x κ) n) * ArithmeticFunction.vonMangoldt n

/-- `t1 n = ∑_{d ∣ n, d ≤ U} μ(d) R_Z(d) R_Z(n/d) log(n/d)`. -/
noncomputable def t1 (x κ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then
    mu d * ArcsMS.RZ (Rough.Zc x κ) d * (ArcsMS.RZ (Rough.Zc x κ) (n / d) * Real.log ((n / d : ℕ) : ℝ))
  else 0

/-- `t2 n = ∑_{d ∣ n} ∑_{ℓ ∣ n/d} 1_{d ≤ U, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) R_Z(n/(dℓ))`. -/
noncomputable def t2 (x κ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, ∑ l ∈ (n / d).divisors,
    if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      mu d * ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) d * ArcsMS.RZ (Rough.Zc x κ) l *
        ArcsMS.RZ (Rough.Zc x κ) (n / d / l)
    else 0

/-- `t3 n = ∑_{d ∣ n, d > U} μ(d) R_Z(d) c_U(n/d) R_Z(n/d)`. -/
noncomputable def t3 (x κ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if x ^ (1 / 5 : ℝ) < (d : ℝ) then
    mu d * ArcsMS.RZ (Rough.Zc x κ) d * (cU (x ^ (1 / 5 : ℝ)) (n / d) * ArcsMS.RZ (Rough.Zc x κ) (n / d))
  else 0

open Classical in
/-- `μ_E(e) = μ(e) 1_{e ∣ P_𝔯(w), e ≤ E}`, `E = x^{1/100}`. -/
noncomputable def muE (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) : ℝ :=
  if Pfr fa ν w e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ) then mu e else 0

/-- `W1a y = ∑_{de = y, d ≤ U} μ(d) R_Z(d) μ_E(e)` (`P_𝔯(Z)`). -/
noncomputable def W1a (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : ℝ :=
  ∑ d ∈ y.divisors, (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0) *
    muE x fa ν (Rough.Zc x κ) (y / d)

/-- `W1 y = -∑_{de = y, d ≤ U} μ(d) R_Z(d) log d μ_E(e)` (line 619). -/
noncomputable def W1 (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : ℝ :=
  -∑ d ∈ y.divisors,
    (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ) else 0) *
      muE x fa ν (Rough.Zc x κ) (y / d)

/-- `W2 y = ∑_{dℓe = y, d, ℓ ≤ U} μ(d) Λ(ℓ) R_Z(d) R_Z(ℓ) μ_E(e)`. -/
noncomputable def W2 (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : ℝ :=
  ∑ d ∈ y.divisors, (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0) *
    ∑ l ∈ (y / d).divisors,
      (if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l
        else 0) * muE x fa ν (Rough.Zc x κ) (y / d / l)

/-- `Wmod w y = c(w) μ(y) 1_{y ∣ P_𝔯(w), y ≤ E}` (the model as a Type I form, lines 598-605). -/
noncomputable def Wmod (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (y : ℕ) : ℝ := Rough.cZ w * muE x fa ν w y

/-- `∑_{⌊x⌋ < n ≤ ⌊2x⌋} c(n) 𝔉(𝔞n+ν)`. -/
noncomputable def Sn (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (c : ℕ → ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((c n : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

/-- `∑_{y ≤ Q} W_y ∑_{⌊x⌋ < n ≤ ⌊2x⌋, y ∣ n, (n, 2𝔞ν) = 1} lam(n) 𝔉(𝔞n+ν)`. -/
noncomputable def TI (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) : ℂ :=
  ∑ y ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊, ((W y : ℝ) : ℂ) *
    ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => y ∣ n ∧ Nat.Coprime n (M0 fa ν)),
      ((lam n : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)

open Classical in
/-- The main term of Lemma lem:typeI in the variable `n`, `N = 𝔞n + ν`:
`∑_{r ≤ R0} ∑*_{ψ mod r} ψ̄(ν) ∑_{⌊x⌋ < n ≤ ⌊2x⌋, (n, 2𝔞ν) = 1} lam(n) 𝔉(N) ψ(N) V_r(N)`, `r = j + 1`. -/
noncomputable def MT (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) (R0 : ℝ) : ℂ :=
  ∑ j ∈ range ⌊R0⌋₊,
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
          ((lam n : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) *
            ψ ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ZMod (j + 1)) *
            TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1)
              (((fa : ℤ) * (n : ℤ) + ν).toNat)

/-- The four band hypotheses of `Cof2.Cof2Body` (and of `EngineAsm.EngineBody`), word for word. -/
def BandHyp (c θ Cflat x : ℝ) (X : Data) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
    (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
    (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
    (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- The Mertens consequence (from the pack of Mertens), primes filtered from `Icc 1 ⌊y⌋`. -/
def PrimeBounds : Prop :=
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + C) ∧
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∏ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ C * Real.log y)

/-- Step (2), exact: Vaughan's identity with both parameters `U = x^{1/5}`, multiplied by `R_Z`, for every `F`
on `(x, 2x]`, with the prime powers of primes `≤ Z` written out (`pp`). Every real `κ` (so every real `Z`). -/
def Vaughan : Prop :=
  ∀ (x κ : ℝ) (F : ℕ → ℂ), 1 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * F n =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((pp x κ n : ℝ) : ℂ) * F n
        + ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((t1 x κ n : ℝ) : ℂ) * F n
        - ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((t2 x κ n : ℝ) : ℂ) * F n
        + ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((t3 x κ n : ℝ) : ℂ) * F n

/-- The prime powers of primes `≤ Z`: `‖Sn pp‖ ≤ C x L^{-A}`, for every `K0` and every `C_♭ > 0`. -/
def PrimePower : Prop :=
  ∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Sn X ξ γ fa ν x (pp x κ)‖ ≤ C * x * Real.log x ^ (-A)

open Classical in
/-- Step (1): (i) `Lw w n = c(w) ∑_{e ∣ n, e ∣ P_𝔯(w)} μ(e)` for `(n, 2𝔞ν) = 1`; (ii) `Lw w n = 0` for `n ≥ 1`,
`(n, 2𝔞ν) > 1` and `w ≥ 2𝔞|ν|`; (iii) the truncation at `e ≤ E`: `‖Sn (Lw w) - TI 1 (Wmod w)‖ ≤ C x L^{-A}`
for `L ≤ w ≤ Z`, every `K0` and every `C_♭ > 0`. -/
def ModelTypeI : Prop :=
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), Nat.Coprime n (M0 fa ν) →
    Cof2.Lw w n = Rough.cZ w * ∑ e ∈ n.divisors, (if Pfr fa ν w e then mu e else 0)) ∧
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), 1 ≤ n → ¬ Nat.Coprime n (M0 fa ν) → ((M0 fa ν : ℕ) : ℝ) ≤ w →
    Cof2.Lw w n = 0) ∧
  (∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖Sn X ξ γ fa ν x (Cof2.Lw w) - TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w)‖ ≤
            C * x * Real.log x ^ (-A))

/-- Step (4), the truncation of `R_Z(k) = ∑_{e ∣ k, e ∣ P_𝔯(Z)} μ(e)` at `e ≤ E` in `T1` and `T2`. -/
def T12Trunc : Prop :=
  ∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Sn X ξ γ fa ν x (t1 x κ) - Sn X ξ γ fa ν x (t2 x κ) -
              (TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) +
                TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) - TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν))‖ ≤
            C * x * Real.log x ^ (-A)

/-- Step (3): `T3` by Theorem thm:engine (`m = 𝔞d`, `α_m = μ(d) R_Z(d) 1_{d > U}`, `β_k = c_U(k) R_Z(k)`),
in the quantifier order of `Cof2.Cof2Body` (`𝔞` and `A` before `K0`). No `ShiuTau3`. -/
def T3Engine : Prop :=
  EngineAsm.EngineBody →
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Sn X ξ γ fa ν x (t3 x κ)‖ ≤ C * x * Real.log x ^ (-A)

/-- Step (4): Lemma lem:typeI on the classes of `N` modulo `2𝔞²|ν|`, for the four weights, with `R0 = L^{B1}`.
ONE exponent `C3` (chosen before every other parameter) serves all `c, κ, θ, 𝔞, K0, B1, C_♭, ν`. -/
def T12TypeI : Prop :=
  TypeI.TypeIBody → TypeI.ApBody → EngineAsm.VIn →
  ∃ C3 : ℝ, ∀ (c κ θ : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
    1 ≤ K0 → 0 ≤ B1 → ∀ Cflat : ℝ, 0 < Cflat → 10 * B1 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) -
              MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) ∧
          ‖TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) -
              MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) ∧
          ‖TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) -
              MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) ∧
          ‖TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) -
              MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))

/-- Steps (5)-(6): the functions `V_r` by Lemma lem:rough (weak form) and the comparison with the model:
ONE exponent `c0` (chosen before every other parameter) such that for `B1 ≥ A + c0`, `R0 = L^{B1}` and
`R0² ≤ w ≤ Z`, the main terms of `T1`'s `log n` part and of `T2` are small and the main terms of `T1`'s
`-log d` part and of the model agree, up to `C x L^{-A}`. -/
def VrMain : Prop :=
  Rough.RoughABody → EngineAsm.VIn →
  ∃ c0 : ℝ, ∀ (c κ θ A : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A →
    1 ≤ fa → 1 ≤ K0 → A + c0 ≤ B1 → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ^ (2 * B1) ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1)‖ ≤
            C * x * Real.log x ^ (-A) ∧
          ‖MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1)‖ ≤ C * x * Real.log x ^ (-A) ∧
          ‖MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1) -
              MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1)‖ ≤ C * x * Real.log x ^ (-A)

/-- The decomposition of the target: the seven statements give `Cof2.Main` (`ShiuTau3` unused). -/
def Root : Prop :=
  Vaughan → PrimePower → ModelTypeI → T12Trunc → T3Engine → T12TypeI → VrMain → Cof2.Main

/-- Values that pin the definitions: `M0 3 (-2) = 12`; `c_U` at `U = 2`, `r = 12` is `Λ(3) + Λ(4) + Λ(6) + Λ(12)
= log 3 + log 2`; `Pfr` true at `e = 5`, false at `e = 3` (divides `M0 = 12`), at `e = 25` (not squarefree) and at
`e = 7` with `w = 6`; `Sn` with `c = Λ - Lw w` is the sum of `Cof2.Cof2Body`; `TI` at `W = 0` is `0`. -/
def PlanPins : Prop :=
  M0 3 (-2) = 12 ∧
  cU 2 12 = Real.log 3 + Real.log 2 ∧
  Pfr 3 (-2) 6 5 ∧ ¬ Pfr 3 (-2) 6 3 ∧ ¬ Pfr 3 (-2) 6 25 ∧ ¬ Pfr 3 (-2) 6 7 ∧
  (∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x w : ℝ),
    Sn X ξ γ fa ν x (fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) ∧
  (∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam : ℕ → ℝ),
    TI X ξ γ fa ν x lam (fun _ => 0) = 0)

end Cof2Plan
end


-- Vaughan1079
section
namespace Vaughan1079
open Cof2Plan Finset
set_option maxHeartbeats 800000

lemma rz_mul (Z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ArcsMS.RZ Z (a*b) = ArcsMS.RZ Z a * ArcsMS.RZ Z b := by
  classical
  have h : (∀ p ∈ (a*b).primeFactors, Z < (p:ℝ)) ↔
      (∀ p ∈ a.primeFactors, Z < (p:ℝ)) ∧ (∀ p ∈ b.primeFactors, Z < (p:ℝ)) := by
    rw [Nat.primeFactors_mul ha hb]
    simp only [Finset.mem_union]
    aesop
  simp only [ArcsMS.RZ, h]
  split_ifs <;> simp_all

lemma rz_div (Z : ℝ) {n d : ℕ} (hd : d ∈ n.divisors) :
    ArcsMS.RZ Z d * ArcsMS.RZ Z (n/d) = ArcsMS.RZ Z n := by
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  have hn0 := (Nat.mem_divisors.mp hd).2
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
    (Nat.pos_of_ne_zero hd0)).ne'
  rw [← rz_mul Z hd0 hnd0, Nat.mul_div_cancel' hdvd]

lemma tail_inversion (U : ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, mu d * cU U (n/d)) =
      if U < (n : ℝ) then ArithmeticFunction.vonMangoldt n else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun l => if U < (l : ℝ) then ArithmeticFunction.vonMangoldt l else 0)
    (g := cU U)).mp (fun _ _ => rfl) n (Nat.pos_of_ne_zero hn)
  rw [Nat.sum_divisorsAntidiagonal (fun d r => (ArithmeticFunction.moebius d : ℝ) * cU U r)] at h
  exact h

lemma log_split (U : ℝ) (r : ℕ) :
    Real.log (r : ℝ) =
      (∑ l ∈ r.divisors, if (l : ℝ) ≤ U then ArithmeticFunction.vonMangoldt l else 0) + cU U r := by
  rw [← ArithmeticFunction.vonMangoldt_sum]
  unfold cU
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : (l : ℝ) ≤ U
  · simp [h, not_lt.mpr h]
  · simp only [h, lt_of_not_ge h, ite_false, ite_true, zero_add]

lemma t1_factor (x κ : ℝ) (n : ℕ) :
    t1 x κ n = ArcsMS.RZ (Rough.Zc x κ) n *
      ∑ d ∈ n.divisors, if (d:ℝ) ≤ x^(1/5:ℝ) then
        mu d * Real.log ((n/d:ℕ):ℝ) else 0 := by
  unfold t1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d:ℝ) ≤ x^(1/5:ℝ)
  · simp only [h, ite_true]
    have hr := rz_div (Rough.Zc x κ) hd
    calc
      _ = mu d * (ArcsMS.RZ (Rough.Zc x κ) d *
        ArcsMS.RZ (Rough.Zc x κ) (n/d)) * Real.log ((n/d:ℕ):ℝ) := by ring
      _ = _ := by rw [hr]; ring
  · simp only [h, ite_false, mul_zero]

lemma t2_factor (x κ : ℝ) (n : ℕ) :
    t2 x κ n = ArcsMS.RZ (Rough.Zc x κ) n *
      ∑ d ∈ n.divisors, if (d:ℝ) ≤ x^(1/5:ℝ) then
        mu d * ∑ l ∈ (n/d).divisors,
          if (l:ℝ) ≤ x^(1/5:ℝ) then ArithmeticFunction.vonMangoldt l else 0
      else 0 := by
  unfold t2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d:ℝ) ≤ x^(1/5:ℝ)
  · simp only [h, true_and, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h' : (l:ℝ) ≤ x^(1/5:ℝ)
    · simp only [h', ite_true]
      have hr := rz_div (Rough.Zc x κ) hd
      have hr' := rz_div (Rough.Zc x κ) hl
      calc
        _ = mu d * ArithmeticFunction.vonMangoldt l *
          (ArcsMS.RZ (Rough.Zc x κ) d *
            (ArcsMS.RZ (Rough.Zc x κ) l * ArcsMS.RZ (Rough.Zc x κ) (n/d/l))) := by ring
        _ = _ := by rw [hr', hr]; ring
    · simp only [h', ite_false, mul_zero]
  · simp only [h, ite_false, mul_zero, false_and, Finset.sum_const_zero]

lemma t3_factor (x κ : ℝ) (n : ℕ) :
    t3 x κ n = ArcsMS.RZ (Rough.Zc x κ) n *
      ∑ d ∈ n.divisors, if x^(1/5:ℝ) < (d:ℝ) then
        mu d * cU (x^(1/5:ℝ)) (n/d) else 0 := by
  unfold t3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : x^(1/5:ℝ) < (d:ℝ)
  · simp only [h, ite_true]
    have hr := rz_div (Rough.Zc x κ) hd
    calc
      _ = mu d * (ArcsMS.RZ (Rough.Zc x κ) d *
        ArcsMS.RZ (Rough.Zc x κ) (n/d)) * cU (x^(1/5:ℝ)) (n/d) := by ring
      _ = _ := by rw [hr]; ring
  · simp only [h, ite_false, mul_zero]

lemma three_terms (x κ : ℝ) (n : ℕ) :
    t1 x κ n - t2 x κ n + t3 x κ n =
      ArcsMS.RZ (Rough.Zc x κ) n * ∑ d ∈ n.divisors, mu d * cU (x^(1/5:ℝ)) (n/d) := by
  rw [t1_factor, t2_factor, t3_factor, ← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d:ℝ) ≤ x^(1/5:ℝ)
  · simp only [h, not_lt.mpr h, ite_true, ite_false, add_zero]
    rw [log_split (x^(1/5:ℝ)) (n/d)]
    ring
  · simp only [h, lt_of_not_ge h, ite_false, ite_true, sub_self, zero_add]

/-- The exact correction outside the interval also covers n = 0 and all real x, κ. -/
lemma residual (x κ : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n - (pp x κ n + t1 x κ n - t2 x κ n + t3 x κ n) =
      ArcsMS.RZ (Rough.Zc x κ) n *
        (if (n:ℝ) ≤ x^(1/5:ℝ) then ArithmeticFunction.vonMangoldt n else 0) := by
  have h := three_terms x κ n
  rw [tail_inversion] at h
  unfold pp
  by_cases hU : (n:ℝ) ≤ x^(1/5:ℝ)
  · rw [ite_eq_right (not_lt.mpr hU)] at h
    rw [ite_eq_left hU]
    linarith
  · rw [ite_eq_left (lt_of_not_ge hU)] at h
    rw [ite_eq_right hU]
    linarith

lemma coefficient (x κ : ℝ) {n : ℕ} (hU : x^(1/5:ℝ) < (n:ℝ)) :
    ArithmeticFunction.vonMangoldt n = pp x κ n + t1 x κ n - t2 x κ n + t3 x κ n := by
  have h := three_terms x κ n
  rw [tail_inversion _ n, ite_eq_left hU] at h
  unfold pp
  linarith

lemma main : Cof2Plan.Vaughan := by
  intro x κ F hx
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hU : x^(1/5:ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/5:ℝ) ≤ 1)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hxn : x < (n:ℝ) := (Nat.floor_lt hx0).mp (Finset.mem_Ioc.mp hn).1
  rw [coefficient x κ (lt_of_le_of_lt hU hxn)]
  push_cast
  ring

end Vaughan1079
end


-- PrimeFinite1087
section
namespace PrimePower1087
open Dirty EngineEnd Finset

lemma norm_sig (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

lemma norm_fb (X : Data) (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1)
    (hγ : ∀ n, ‖γ n‖ ≤ 1) (N : ℕ) :
    ‖TypeI.Fb X (sig ξ) γ N‖ ≤ (Fintype.card (Tup X) : ℝ) := by
  classical
  unfold TypeI.Fb
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Tup X, ‖if TypeI.av a ∣ N then sig ξ (TypeI.av a) * γ (N / TypeI.av a) else 0‖
      ≤ ∑ _a : Tup X, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        split_ifs
        · rw [norm_mul]
          exact (mul_le_mul (norm_sig ξ hξ _) (hγ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
        · simp
    _ = _ := by simp

lemma tuple_bound (X : Data) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i, ∀ p ∈ P X i, (p : ℝ) ≤ B) :
    (Fintype.card (Tup X) : ℝ) ≤ B ^ X.K := by
  classical
  have hi (i : Fin X.K) : (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) ≤ B := by
    rw [Fintype.card_coe]
    have hs : P X i ⊆ Icc 1 ⌊B⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, (Nat.le_floor_iff hB).mpr (hb i p hp)⟩
    have hc : (P X i).card ≤ ⌊B⌋₊ := by simpa using card_le_card hs
    exact le_trans (by exact_mod_cast hc : ((P X i).card : ℝ) ≤ (⌊B⌋₊ : ℝ)) (Nat.floor_le hB)
  calc (Fintype.card (Tup X) : ℝ)
      = ∏ i : Fin X.K, (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) := by
        rw [Fintype.card_pi, Nat.cast_prod]
    _ ≤ ∏ _i : Fin X.K, B := by
        exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hi i)
    _ = B ^ X.K := by simp

lemma band_bound {c θ Cflat x : ℝ} {X : Data} (h : Cof2Plan.BandHyp c θ Cflat x X) :
    (Fintype.card (Tup X) : ℝ) ≤ Real.exp ((X.K : ℝ) * Real.log x ^ θ) := by
  have hp (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
      (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
    have hm : p ∈ X.band i := (mem_filter.mp hp).1
    rw [h.1 i] at hm
    have hh := mem_range.mp (mem_filter.mp hm).1
    have hle : (p : ℝ) ≤ Real.exp (c * X.w i) := by
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hh)).trans (Nat.floor_le (Real.exp_pos _).le)
    exact hle.trans (Real.exp_le_exp.mpr (h.2.2.2 i))
  simpa [Real.exp_nat_mul] using tuple_bound X (Real.exp (Real.log x ^ θ)) (Real.exp_pos _).le hp

lemma power_dyadic_unique {x : ℝ} {p a b : ℕ} (hp : 2 ≤ p)
    (ha : x < (p ^ a : ℕ)) (ha' : (p ^ a : ℕ) ≤ 2 * x)
    (hb : x < (p ^ b : ℕ)) (hb' : (p ^ b : ℕ) ≤ 2 * x) : a = b := by
  have hstep (i j : ℕ) (hij : i < j) : 2 * p ^ i ≤ p ^ j := by
    calc 2 * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right _ hp
      _ = p ^ (i+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hij
  rcases lt_trichotomy a b with hab | hab | hab
  · have hh : (2 : ℝ) * (p ^ a : ℕ) ≤ (p ^ b : ℕ) := by exact_mod_cast hstep a b hab
    linarith
  · exact hab
  · have hh : (2 : ℝ) * (p ^ b : ℕ) ≤ (p ^ a : ℕ) := by exact_mod_cast hstep b a hab
    linarith

lemma minFac_injective {x : ℝ} {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hnx : x < (n : ℝ)) (hn2 : (n : ℝ) ≤ 2*x)
    (hmx : x < (m : ℝ)) (hm2 : (m : ℝ) ≤ 2*x)
    (heq : n.minFac = m.minFac) : n = m := by
  have hp : 2 ≤ n.minFac := (Nat.minFac_prime hn.ne_one).two_le
  have hn' := hn.minFac_pow_factorization_eq
  have hm' := hm.minFac_pow_factorization_eq
  rw [← heq] at hm'
  have ha : n.factorization n.minFac = m.factorization n.minFac :=
    power_dyadic_unique hp (by rw [hn']; exact hnx) (by rw [hn']; exact hn2)
      (by rw [hm']; exact hmx) (by rw [hm']; exact hm2)
  exact hn'.symm.trans ((congrArg (fun k => n.minFac ^ k) ha).trans hm')

lemma pp_nonneg (x κ : ℝ) (n : ℕ) : 0 ≤ Cof2Plan.pp x κ n := by
  classical
  unfold Cof2Plan.pp ArcsMS.RZ
  split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

lemma pp_le_log (x κ : ℝ) (n : ℕ) : Cof2Plan.pp x κ n ≤ Real.log n := by
  classical
  have h := @ArithmeticFunction.vonMangoldt_le_log n
  have h0 := @ArithmeticFunction.vonMangoldt_nonneg n
  unfold Cof2Plan.pp ArcsMS.RZ
  split_ifs
  · simpa using h0.trans h
  · simpa using h

lemma pp_support {x κ : ℝ} {n : ℕ} (h : Cof2Plan.pp x κ n ≠ 0) :
    IsPrimePow n ∧ (n.minFac : ℝ) ≤ Rough.Zc x κ := by
  classical
  have hv : ArithmeticFunction.vonMangoldt n ≠ 0 := by
    intro hv
    simp [Cof2Plan.pp, hv] at h
  refine ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv, ?_⟩
  have hr : ¬ ∀ p ∈ n.primeFactors, Rough.Zc x κ < (p : ℝ) := by
    intro hr
    simp only [Cof2Plan.pp, ArcsMS.RZ, ite_eq_left hr, sub_self, zero_mul] at h
    exact h rfl
  push Not at hr
  obtain ⟨p, hp, hpZ⟩ := hr
  have hf := Nat.mem_primeFactors.mp hp
  have hmin : (n.minFac : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.minFac_le_of_dvd hf.1.two_le hf.2.1
  exact hmin.trans hpZ

lemma pp_card (x κ : ℝ) (hx : 0 ≤ x) :
    (((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => Cof2Plan.pp x κ n ≠ 0)).card : ℝ)
      ≤ Rough.Zc x κ := by
  classical
  let S := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => Cof2Plan.pp x κ n ≠ 0)
  have inj : Set.InjOn Nat.minFac S := by
    intro n hn m hm hnm
    have hnn := mem_filter.mp hn
    have hmm := mem_filter.mp hm
    have hni := mem_Ioc.mp hnn.1
    have hmi := mem_Ioc.mp hmm.1
    exact minFac_injective (pp_support hnn.2).1 (pp_support hmm.2).1
      ((Nat.floor_lt hx).mp hni.1)
      ((by exact_mod_cast hni.2 : (n : ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith)))
      ((Nat.floor_lt hx).mp hmi.1)
      ((by exact_mod_cast hmi.2 : (m : ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith))) hnm
  have hs : S.image Nat.minFac ⊆ Icc 1 ⌊Rough.Zc x κ⌋₊ := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨Nat.minFac_pos n,
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr (pp_support (mem_filter.mp hn).2).2⟩
  have hc : S.card ≤ ⌊Rough.Zc x κ⌋₊ := by
    calc S.card = (S.image Nat.minFac).card := (card_image_iff.mpr inj).symm
      _ ≤ (Icc 1 ⌊Rough.Zc x κ⌋₊).card := card_le_card hs
      _ = _ := by simp
  exact (by exact_mod_cast hc : (S.card : ℝ) ≤ ⌊Rough.Zc x κ⌋₊).trans
    (Nat.floor_le (Real.exp_pos _).le)

lemma finite_bound {c θ Cflat x κ : ℝ} (hx : 1 ≤ x) {X : Data}
    (hband : Cof2Plan.BandHyp c θ Cflat x X) (ξ γ : ℕ → ℂ)
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1) (fa : ℕ) (ν : ℤ) :
    ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ)‖ ≤
      Rough.Zc x κ * Real.log (2*x) * Real.exp ((X.K : ℝ) * Real.log x ^ θ) := by
  classical
  let S := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => Cof2Plan.pp x κ n ≠ 0)
  let f := fun n : ℕ => ((Cof2Plan.pp x κ n : ℝ) : ℂ) *
    TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)
  have heq : Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ) = ∑ n ∈ S, f n := by
    unfold Cof2Plan.Sn
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnS
    have hz : Cof2Plan.pp x κ n = 0 := by
      by_contra hh
      exact hnS (mem_filter.mpr ⟨hn, hh⟩)
    simp [f, hz]
  have hlog : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hf (n : ℕ) (hn : n ∈ S) : ‖f n‖ ≤ Real.log (2*x) * (Fintype.card (Tup X) : ℝ) := by
    have hni := mem_Ioc.mp (mem_filter.mp hn).1
    have hn0 : (0 : ℝ) < n := by
      have := (Nat.floor_lt (by linarith : 0 ≤ x)).mp hni.1
      linarith
    have hnle : (n : ℝ) ≤ 2*x :=
      (by exact_mod_cast hni.2 : (n : ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith))
    have hppl : Cof2Plan.pp x κ n ≤ Real.log (2*x) :=
      (pp_le_log x κ n).trans (Real.log_le_log hn0 hnle)
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pp_nonneg x κ n)]
    exact mul_le_mul hppl (norm_fb X ξ γ hξ hγ _) (norm_nonneg _) hlog
  calc ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ)‖ = ‖∑ n ∈ S, f n‖ := congrArg norm heq
    _ ≤ ∑ n ∈ S, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log (2*x) * (Fintype.card (Tup X) : ℝ) := sum_le_sum hf
    _ = (S.card : ℝ) * (Real.log (2*x) * (Fintype.card (Tup X) : ℝ)) := by simp
    _ ≤ Rough.Zc x κ * (Real.log (2*x) * (Fintype.card (Tup X) : ℝ)) :=
      mul_le_mul_of_nonneg_right (pp_card x κ (by linarith)) (by positivity)
    _ ≤ Rough.Zc x κ * (Real.log (2*x) * Real.exp ((X.K : ℝ) * Real.log x ^ θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (band_bound hband) hlog) (Real.exp_pos _).le
    _ = _ := by ring

end PrimePower1087
end


-- PrimeAsympt1087
section
namespace PrimePower1087
open Filter

lemma rpow_budget (t K : ℝ) (ht : t < 1) :
    ∀ᶠ L : ℝ in atTop, K * L ^ t ≤ L / 4 := by
  have hh := (tendsto_rpow_atTop (by linarith : 0 < 1-t)).eventually
    (eventually_ge_atTop (4*K))
  filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with L hlarge hL
  have hm := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hL.le t)
  rw [← Real.rpow_add hL, show (1-t)+t=1 by ring, Real.rpow_one] at hm
  nlinarith

lemma analytic_budget (κ θ A K : ℝ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (L ^ (1-κ)) * (2*L) * Real.exp (K * L ^ θ) ≤
        2 * Real.exp L * L ^ (-A) := by
  have hpoly := (isLittleO_rpow_exp_pos_mul_atTop (A+1)
    (b := (1/2 : ℝ)) (by norm_num)).eventuallyLE
  filter_upwards [rpow_budget (1-κ) 1 (by linarith), rpow_budget θ K hθ,
    hpoly, eventually_gt_atTop (0 : ℝ)] with L hZ hK hpoly hL
  have hpoly' : L ^ (A+1) ≤ Real.exp ((1/2 : ℝ)*L) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le (A+1)),
      abs_of_pos (Real.exp_pos _)] using hpoly
  have hsum : L ^ (1-κ) + K * L ^ θ ≤ L/2 := by linarith
  have hpower : L ^ (-A) * L ^ (A+1) = L := by
    rw [← Real.rpow_add hL, show -A+(A+1)=1 by ring, Real.rpow_one]
  have hexp : Real.exp (L/2) * L ≤ Real.exp L * L ^ (-A) := by
    have hm := mul_le_mul_of_nonneg_left hpoly' (show 0 ≤ Real.exp (L/2)*L^(-A) by positivity)
    calc Real.exp (L/2) * L = (Real.exp (L/2)*L^(-A)) * L^(A+1) := by rw [mul_assoc, hpower]
      _ ≤ (Real.exp (L/2)*L^(-A)) * Real.exp ((1/2 : ℝ)*L) := hm
      _ = Real.exp L * L^(-A) := by
        calc (Real.exp (L/2)*L^(-A)) * Real.exp ((1/2 : ℝ)*L)
            = (Real.exp (L/2) * Real.exp ((1/2 : ℝ)*L)) * L^(-A) := by ring
          _ = Real.exp L * L^(-A) := by rw [← Real.exp_add]; congr 2; ring
  calc Real.exp (L ^ (1-κ)) * (2*L) * Real.exp (K * L ^ θ)
      = 2 * (Real.exp (L ^ (1-κ) + K * L ^ θ) * L) := by rw [Real.exp_add]; ring
    _ ≤ 2 * (Real.exp (L/2) * L) := by gcongr
    _ ≤ 2 * (Real.exp L * L^(-A)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = _ := by ring

lemma eventual_bound (κ θ A K : ℝ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      Rough.Zc x κ * Real.log (2*x) * Real.exp (K * Real.log x ^ θ) ≤
        2 * x * Real.log x ^ (-A) := by
  have hh := Real.tendsto_log_atTop.eventually (analytic_budget κ θ A K hκ hθ)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hh
  refine ⟨max 2 x0, le_max_left _ _, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0' : x0 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog : Real.log (2*x) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hxpos.ne']
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hx2
    linarith
  calc Rough.Zc x κ * Real.log (2*x) * Real.exp (K * Real.log x ^ θ)
      ≤ Real.exp (Real.log x ^ (1-κ)) * (2*Real.log x) * Real.exp (K*Real.log x^θ) := by
        unfold Rough.Zc
        gcongr
    _ ≤ 2 * Real.exp (Real.log x) * Real.log x ^ (-A) := hx0 x hx0'
    _ = _ := by rw [Real.exp_log hxpos]

end PrimePower1087
end


-- PrimePower1087
section
namespace PrimePower1087

-- The stronger result needs only kappa>0 and theta<1; all affine parameters are arbitrary.
theorem strengthened (κ θ A : ℝ) (K0 : ℕ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Dirty.Data), X.K = K0 → ∀ c Cflat : ℝ, Cof2Plan.BandHyp c θ Cflat x X →
      ∀ (ξ γ : ℕ → ℂ), (∀ p, ‖ξ p‖ ≤ 1) → (∀ h, ‖γ h‖ ≤ 1) →
      ∀ (fa : ℕ) (ν : ℤ),
        ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ)‖ ≤ 2 * x * Real.log x ^ (-A) := by
  obtain ⟨x0, hx02, hbound⟩ := eventual_bound κ θ A (K0 : ℝ) hκ hθ
  refine ⟨x0, hx02, ?_⟩
  intro x hx X hX c Cflat hband ξ γ hξ hγ fa ν
  have hx1 : 1 ≤ x := by linarith
  have hb := finite_bound (κ := κ) hx1 hband ξ γ hξ hγ fa ν
  rw [hX] at hb
  exact hb.trans (hbound x hx)

theorem primePower : Cof2Plan.PrimePower := by
  intro c κ θ A fa K0 hc hκ hθ hsum hA hfa Cflat hCflat ν hν
  have ht : θ < 1 := by linarith
  obtain ⟨x0, hx02, hbound⟩ := strengthened κ θ A K0 hκ ht
  refine ⟨2, x0, ?_⟩
  intro x hx X hX ξ γ hband hξ hγ
  exact hbound x hx X hX c Cflat hband ξ γ hξ hγ fa ν

end PrimePower1087
end


-- Cof2PlanB
section
/-!
# Cof2PlanB: correction of `Cof2Plan.ModelTypeI` and the root over it (Cofactor2)

Imports the frozen `Cof2Plan` by name. Only closed `Prop`s; no proofs. No definition of `Cof2Plan` is restated.

`Cof2Plan.ModelTypeI` (frozen in `Cof2Plan.lean`) is FALSE: its conjunct (ii) omits `1 ≤ 𝔞` and `ν ≠ 0`, and at
`𝔞 = 1`, `ν = 0` one has `M0 1 0 = 0`, `¬ Nat.Coprime 2 0`, `0 ≤ 1`, while `Cof2.Lw 1 2 = 1` (kernel-checked).
* `ModelTypeI` : the same three conjuncts with `1 ≤ 𝔞 → ν ≠ 0 →` added in (ii) (then `M0 ≥ 2` and every prime of
 `gcd(n, M0)` is `≤ M0 ≤ w`). Conjuncts (i) and (iii) are verbatim those of `Cof2Plan.ModelTypeI`.
* `Root` : `Cof2Plan.Root` with `Cof2PlanB.ModelTypeI` in place of `Cof2Plan.ModelTypeI` (the root uses only (iii)).
-/

namespace Cof2PlanB

open Dirty EngineEnd Finset

open Classical in
/-- Step (1), corrected: (i) `Lw w n = c(w) ∑_{e ∣ n, e ∣ P_𝔯(w)} μ(e)` for `(n, 2𝔞ν) = 1`; (ii) `Lw w n = 0`
for `𝔞 ≥ 1`, `ν ≠ 0`, `n ≥ 1`, `(n, 2𝔞ν) > 1`, `w ≥ 2𝔞|ν|`; (iii) the truncation at `e ≤ E`. -/
def ModelTypeI : Prop :=
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), Nat.Coprime n (Cof2Plan.M0 fa ν) →
    Cof2.Lw w n = Rough.cZ w * ∑ e ∈ n.divisors, (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0)) ∧
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), 1 ≤ fa → ν ≠ 0 → 1 ≤ n → ¬ Nat.Coprime n (Cof2Plan.M0 fa ν) → ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w →
    Cof2.Lw w n = 0) ∧
  (∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2.Lw w) - Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.Wmod x fa ν w)‖ ≤
            C * x * Real.log x ^ (-A))

/-- The decomposition of the target over the corrected `ModelTypeI` (`ShiuTau3` unused). -/
def Root : Prop :=
  Cof2Plan.Vaughan → Cof2Plan.PrimePower → ModelTypeI → Cof2Plan.T12Trunc → Cof2Plan.T3Engine →
    Cof2Plan.T12TypeI → Cof2Plan.VrMain → Cof2.Main

end Cof2PlanB
end


-- Trunc1085A
section
/-!
# unit, part A: conjuncts (i), (ii) of `Cof2PlanB.ModelTypeI`, and `‖𝔉(N)‖ ≤ ω(N)^K`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

/-- `e ↦ μ(e) 1_{every prime of e is ≤ w}`, multiplicative. -/
noncomputable def fw (w : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun e => if (∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) then Cof2Plan.mu e else 0, by simp [Cof2Plan.mu]⟩

theorem fw_apply (w : ℝ) (e : ℕ) :
    fw w e = if (∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) then Cof2Plan.mu e else 0 := rfl

theorem fw_mult (w : ℝ) : (fw w).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [fw_apply, Cof2Plan.mu], ?_⟩
  intro m n hm hn hmn
  have key : (∀ p ∈ (m * n).primeFactors, (p : ℝ) ≤ w) ↔
      (∀ p ∈ m.primeFactors, (p : ℝ) ≤ w) ∧ (∀ p ∈ n.primeFactors, (p : ℝ) ≤ w) := by
    rw [Nat.primeFactors_mul hm hn]
    constructor
    · intro h; exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
        fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨h1, h2⟩ p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact h1 p hp
      · exact h2 p hp
  simp only [fw_apply, Cof2Plan.mu]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
  by_cases h1 : ∀ p ∈ m.primeFactors, (p : ℝ) ≤ w <;>
    by_cases h2 : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ w
  · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; push_cast; ring
  · rw [if_neg (fun h => h2 (key.1 h).2), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 (key.1 h).1), if_neg h1]; ring
  · rw [if_neg (fun h => h1 (key.1 h).1), if_neg h1]; ring

theorem fw_prime (w : ℝ) {p : ℕ} (hp : p.Prime) : fw w p = if (p : ℝ) ≤ w then -1 else 0 := by
  rw [fw_apply, hp.primeFactors]
  simp [Cof2Plan.mu, ArithmeticFunction.moebius_apply_prime hp]

/-- `∑_{e ∣ n} μ(e) 1_{P⁺(e) ≤ w} = R_w(n)` for `n ≠ 0`. -/
theorem sum_fw (w : ℝ) {n : ℕ} (hn : n ≠ 0) : ∑ e ∈ n.divisors, fw w e = ArcsMS.RZ w n := by
  classical
  have h1 : ∑ e ∈ n.divisors with Squarefree e, fw w e = ∑ e ∈ n.divisors, fw w e := by
    apply Finset.sum_filter_of_ne
    intro e _ he
    by_contra hsq
    apply he
    rw [fw_apply, Cof2Plan.mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp
  have hT : (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [← h1, Nat.sum_divisors_filter_squarefree hn, hT]
  have h2 : ∀ i ∈ n.primeFactors.powerset, fw w i.val.prod = ∏ p ∈ i, fw w p := by
    intro i hi
    have : i.val.prod = ∏ p ∈ i, p := by rw [Finset.prod_val]; rfl
    rw [this, (fw_mult w).map_prod_of_subset_primeFactors n i (Finset.mem_powerset.1 hi)]
  rw [Finset.sum_congr rfl h2, ← Finset.prod_one_add]
  have h3 : ∀ p ∈ n.primeFactors, 1 + fw w p = if w < (p : ℝ) then 1 else 0 := by
    intro p hp
    rw [fw_prime w (Nat.prime_of_mem_primeFactors hp)]
    by_cases h : (p : ℝ) ≤ w
    · rw [if_pos h, if_neg (not_lt.2 h)]; ring
    · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
  rw [Finset.prod_congr rfl h3, Finset.prod_boole]
  rfl

theorem M0_ne_one (fa : ℕ) (ν : ℤ) : Cof2Plan.M0 fa ν ≠ 1 := by
  intro h
  have := congrArg (· % 2) h
  simp [Cof2Plan.M0, Nat.mul_assoc, Nat.mul_mod_right] at this

open Classical in
/-- `R_w(n) = ∑_{e ∣ n, e ∣ P_𝔯(w)} μ(e)` for `(n, M0) = 1`. -/
theorem RZ_eq_sum (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ) (hcop : Nat.Coprime n (Cof2Plan.M0 fa ν)) :
    ArcsMS.RZ w n = ∑ e ∈ n.divisors, (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact M0_ne_one fa ν (Nat.coprime_zero_left _ |>.1 hcop)
  rw [← sum_fw w hn]
  apply Finset.sum_congr rfl
  intro e he
  have hce : Nat.Coprime e (Cof2Plan.M0 fa ν) :=
    Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors he) hcop
  rw [fw_apply]
  by_cases hsq : Squarefree e
  · by_cases hq : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ w
    · rw [if_pos hq, if_pos (show Cof2Plan.Pfr fa ν w e from ⟨hsq, hce, hq⟩)]
    · rw [if_neg hq, if_neg (show ¬ Cof2Plan.Pfr fa ν w e from fun h => hq h.2.2)]
  · rw [if_neg (show ¬ Cof2Plan.Pfr fa ν w e from fun h => hsq h.1)]
    split_ifs
    · rw [Cof2Plan.mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    · rfl

open Classical in
/-- Conjunct (i). -/
theorem conj_i : ∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), Nat.Coprime n (Cof2Plan.M0 fa ν) →
    Cof2.Lw w n = Rough.cZ w * ∑ e ∈ n.divisors,
      (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0) := by
  intro fa ν w n hcop
  rw [Cof2.Lw, RZ_eq_sum fa ν w n hcop]

/-- Conjunct (ii). -/
theorem conj_ii : ∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), 1 ≤ fa → ν ≠ 0 → 1 ≤ n →
    ¬ Nat.Coprime n (Cof2Plan.M0 fa ν) → ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w → Cof2.Lw w n = 0 := by
  intro fa ν w n hfa hν hn hnc hw
  obtain ⟨p, hp, hpn, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
  have hM : Cof2Plan.M0 fa ν ≠ 0 := by
    simp only [Cof2Plan.M0]
    have : ν.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hν
    positivity
  have hpM' : (p : ℝ) ≤ w :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hw
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩
  rw [Cof2.Lw, ArcsMS.RZ, if_neg (fun h => absurd (h p hpf) (not_lt.2 hpM'))]
  ring

theorem norm_sig_le {ξ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

/-- `‖𝔉(N)‖ ≤ ω(N)^K` for `N ≠ 0`: no band hypothesis is needed. -/
theorem norm_Fb_le (X : Data) {ξ γ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (N : ℕ) (hN : N ≠ 0) :
    ‖TypeI.Fb X (sig ξ) γ N‖ ≤ (N.primeFactors.card : ℝ) ^ X.K := by
  classical
  unfold TypeI.Fb
  calc ‖∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
          (if TypeI.av a ∣ N then sig ξ (TypeI.av a) * γ (N / TypeI.av a) else 0)‖
      ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, (if TypeI.av a ∣ N then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        split_ifs
        · rw [norm_mul]; exact mul_le_one₀ (norm_sig_le hξ _) (norm_nonneg _) (hγ _)
        · simp
    _ = ((univ.filter (fun a : (i : Fin X.K) → {p : ℕ // p ∈ P X i} => TypeI.av a ∣ N)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ ((Fintype.piFinset (fun i => univ.filter (fun p : {p : ℕ // p ∈ P X i} => p.1 ∣ N))).card : ℝ) := by
        exact_mod_cast card_le_card (by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          rw [Fintype.mem_piFinset]
          intro i
          simp only [mem_filter, mem_univ, true_and]
          exact (Finset.dvd_prod_of_mem (fun j => (a j).1) (mem_univ i)).trans ha)
    _ = ∏ i, ((univ.filter (fun p : {p : ℕ // p ∈ P X i} => p.1 ∣ N)).card : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ _i : Fin X.K, (N.primeFactors.card : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        have hmaps : ∀ p ∈ univ.filter (fun p : {p : ℕ // p ∈ P X i} => p.1 ∣ N),
            p.1 ∈ N.primeFactors := by
          intro p hp
          have hp' : p.1 ∣ N := (mem_filter.1 hp).2
          have hpr : p.1.Prime := (mem_filter.1 p.2).2
          exact Nat.mem_primeFactors.2 ⟨hpr, hp', hN⟩
        exact_mod_cast card_le_card_of_injOn (fun p : {p : ℕ // p ∈ P X i} => p.1)
          (fun p hp => hmaps p hp) (by intro p _ q _ h; exact Subtype.ext h)
    _ = (N.primeFactors.card : ℝ) ^ X.K := by simp

theorem two_pow_card_primeFactors_le (N : ℕ) (hN : N ≠ 0) : 2 ^ N.primeFactors.card ≤ N :=
  calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)

theorem card_primeFactors_le_log (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have h2 : ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le N hN
  calc (N.primeFactors.card : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N.primeFactors.card) := by
        rw [Real.log_pow]
    _ ≤ Real.log N := Real.log_le_log (by positivity) h2

end Trunc1085
end


-- Trunc1085B
section
/-!
# unit, part B: elementary analytic lemmas (p-series, prime products, Rankin, divisor count).
-/

namespace Trunc1085

open Finset

/-- `b m^{-(1+b)} ≤ (m-1)^{-b} - m^{-b}` for `m ≥ 2`, `b > 0`. -/
theorem step_ineq {b m : ℝ} (hb : 0 < b) (hm : 2 ≤ m) :
    b * m ^ (-(1 + b)) ≤ (m - 1) ^ (-b) - m ^ (-b) := by
  have hm0 : 0 < m := by linarith
  have ht : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one hm0]; linarith
  have h1 : (m - 1) ^ (-b) = m ^ (-b) * (1 - 1 / m) ^ (-b) := by
    rw [← Real.mul_rpow hm0.le ht.le]
    congr 1
    field_simp
  have hlog : Real.log (1 - 1 / m) ≤ -(1 / m) := by
    have := Real.log_le_sub_one_of_pos ht
    linarith
  have h2 : 1 + b / m ≤ (1 - 1 / m) ^ (-b) := by
    rw [Real.rpow_def_of_pos ht]
    calc 1 + b / m ≤ Real.exp (b / m) := by linarith [Real.add_one_le_exp (b / m)]
      _ ≤ Real.exp (Real.log (1 - 1 / m) * (-b)) := by
        apply Real.exp_le_exp.2
        have : b / m = (-(1 / m)) * (-b) := by ring
        rw [this]
        exact mul_le_mul_of_nonpos_right hlog (by linarith)
  have h3 : m ^ (-(1 + b)) = m ^ (-b) / m := by
    rw [show -(1 + b) = -b - 1 by ring, Real.rpow_sub_one hm0.ne']
  have hpos : 0 < m ^ (-b) := Real.rpow_pos_of_pos hm0 _
  rw [h1, h3, show b * (m ^ (-b) / m) = m ^ (-b) * (b / m) by ring,
    show m ^ (-b) * (1 - 1 / m) ^ (-b) - m ^ (-b) = m ^ (-b) * ((1 - 1 / m) ^ (-b) - 1) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hpos.le

/-- `∑_{m=1}^{M} m^{-(1+b)} ≤ 1 + 1/b - M^{-b}/b` for `M ≥ 1`. -/
theorem pseries_aux {b : ℝ} (hb : 0 < b) (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 + b)) ≤ 1 + 1 / b - (M : ℝ) ^ (-b) / b := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs := step_ineq hb (m := ((M + 1 : ℕ) : ℝ)) (by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast; linarith)
    have hc : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
    rw [hc] at hs
    have : ((M + 1 : ℕ) : ℝ) ^ (-(1 + b)) ≤ ((M : ℝ) ^ (-b) - ((M + 1 : ℕ) : ℝ) ^ (-b)) / b := by
      rw [le_div_iff₀ hb]; linarith
    calc ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 + b)) + ((M + 1 : ℕ) : ℝ) ^ (-(1 + b))
        ≤ (1 + 1 / b - (M : ℝ) ^ (-b) / b) + ((M : ℝ) ^ (-b) - ((M + 1 : ℕ) : ℝ) ^ (-b)) / b :=
          add_le_add ih this
      _ = 1 + 1 / b - ((M + 1 : ℕ) : ℝ) ^ (-b) / b := by ring

theorem pseries {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 + b)) ≤ 1 + 1 / b := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  · have := pseries_aux hb M hM
    have : 0 ≤ (M : ℝ) ^ (-b) / b := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hb.le
    linarith

/-- `∏_{p ∈ P} (1 + p^{-(1+b)}) ≤ 1 + 1/b` for a finite set of primes. -/
theorem prod_one_add_rpow_le {b : ℝ} (hb : 0 < b) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 + (p : ℝ) ^ (-(1 + b))) ≤ 1 + 1 / b := by
  classical
  rw [Finset.prod_one_add]
  have h1 : ∀ T ∈ P.powerset, ∏ p ∈ T, (p : ℝ) ^ (-(1 + b)) = ((∏ p ∈ T, p : ℕ) : ℝ) ^ (-(1 + b)) := by
    intro T _
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl h1]
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
    intro S hS T hT h
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_powerset.1 hS hp)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hP p (Finset.mem_powerset.1 hT hp)
    rw [← Nat.primeFactors_prod hS', ← Nat.primeFactors_prod hT']
    exact congrArg Nat.primeFactors h
  rw [← Finset.sum_image (f := fun m : ℕ => (m : ℝ) ^ (-(1 + b))) hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (pseries hb (∏ p ∈ P, p))
  · intro m hm
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hm
    have hTP := Finset.mem_powerset.1 hT
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p hp => (hP p (hTP hp)).ne_zero)
    · exact Finset.prod_le_prod_of_subset_of_one_le' hTP (fun p hp _ => (hP p hp).one_lt.le)
  · intro m _ _
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The primes `≤ y`, as in `Rough.cZ`. -/
noncomputable def Pr (y : ℝ) : Finset ℕ := (Icc 1 ⌊y⌋₊).filter Nat.Prime

theorem mem_Pr {y : ℝ} {p : ℕ} : p ∈ Pr y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  unfold Pr
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    refine ⟨hp, ?_⟩
    have hy : 0 ≤ y := by
      by_contra hneg
      rw [Nat.floor_of_nonpos (by linarith)] at h
      exact absurd h (by have := hp.two_le; omega)
    exact (Nat.le_floor_iff hy).1 h
  · rintro ⟨hp, h⟩
    have hy : 0 ≤ y := le_trans (Nat.cast_nonneg _) h
    exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff hy).2 h⟩, hp⟩

/-- `∏_{p ≤ y} (1 + c/p) ≤ (1 + log y)^n` for `y ≥ 2`, `c ≥ 0`, `c e ≤ n`. -/
theorem prod_one_add_div_le {y c : ℝ} (hy : 2 ≤ y) (hc : 0 ≤ c) (n : ℕ)
    (hn : c * Real.exp 1 ≤ n) :
    ∏ p ∈ Pr y, (1 + c / p) ≤ (1 + Real.log y) ^ n := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set b := 1 / Real.log y with hbdef
  have hb : 0 < b := by positivity
  have hstep : ∀ p ∈ Pr y, 1 + c / p ≤ (1 + (p : ℝ) ^ (-(1 + b))) ^ n := by
    intro p hp
    obtain ⟨hpr, hpy⟩ := mem_Pr.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpow : Real.exp (-1) / p ≤ (p : ℝ) ^ (-(1 + b)) := by
      rw [show -(1 + b) = -b - 1 by ring, Real.rpow_sub_one hp0.ne']
      apply div_le_div_of_nonneg_right _ hp0.le
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.2
      have hlp : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
      have : Real.log p * b ≤ 1 := by
        rw [hbdef, mul_one_div, div_le_one hly]; exact hlp
      linarith
    have h1 : c / p ≤ n * (p : ℝ) ^ (-(1 + b)) := by
      calc c / p = (c * Real.exp 1) * (Real.exp (-1) / p) := by
            rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add]; simp [div_eq_mul_inv]
        _ ≤ n * (p : ℝ) ^ (-(1 + b)) :=
            mul_le_mul hn hpow (by positivity) (Nat.cast_nonneg _)
    have h2 := one_add_mul_le_pow (a := (p : ℝ) ^ (-(1 + b)))
      (by have := Real.rpow_nonneg hp0.le (-(1 + b)); linarith) n
    linarith
  calc ∏ p ∈ Pr y, (1 + c / p) ≤ ∏ p ∈ Pr y, (1 + (p : ℝ) ^ (-(1 + b))) ^ n :=
        Finset.prod_le_prod₀ (fun p hp => by
          have : (0 : ℝ) < p := by exact_mod_cast (mem_Pr.1 hp).1.pos
          positivity) hstep
    _ = (∏ p ∈ Pr y, (1 + (p : ℝ) ^ (-(1 + b)))) ^ n := Finset.prod_pow _ _ _
    _ ≤ (1 + 1 / b) ^ n := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg fun p hp => by positivity)
        exact prod_one_add_rpow_le hb _ (fun p hp => (mem_Pr.1 hp).1)
    _ = (1 + Real.log y) ^ n := by rw [hbdef, one_div_one_div]

/-- `c(w) ≤ (1 + log w)^6` for `w ≥ 2`. -/
theorem cZ_le {w : ℝ} (hw : 2 ≤ w) : Rough.cZ w ≤ (1 + Real.log w) ^ 6 := by
  have h := prod_one_add_div_le hw (c := 2) (by norm_num) 6 (by
    have := Real.exp_one_lt_d9; push_cast; nlinarith)
  refine le_trans ?_ h
  unfold Rough.cZ Pr
  apply Finset.prod_le_prod₀
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    apply div_nonneg <;> linarith
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    rw [div_le_iff₀ (by linarith)]
    have h2p : 2 / (p : ℝ) * p = 2 := by field_simp
    nlinarith

end Trunc1085
end


-- Trunc1085C
section
/-!
# unit, part C: Rankin's bound for squarefree `Z`-smooth `e > E`, and the divisor count.
-/

namespace Trunc1085

open Finset

/-- `e` squarefree, every prime factor `≤ Z`, `e > E`. -/
def InS (Z E : ℝ) (e : ℕ) : Prop := Squarefree e ∧ (∀ p ∈ e.primeFactors, (p : ℝ) ≤ Z) ∧ E < e

open Classical in
/-- Rankin: `∑_{e ≤ N, e ∈ S} 1/e ≤ E^{-1/log Z} ∏_{p ≤ Z} (1 + e/p)`. -/
theorem rankin {Z E : ℝ} (hZ : 2 ≤ Z) (hE : 0 < E) (N : ℕ) :
    ∑ e ∈ (Ioc 0 N).filter (InS Z E), (1 : ℝ) / e ≤
      E ^ (-(1 / Real.log Z)) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p) := by
  classical
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  set σ := 1 / Real.log Z with hσdef
  have hσ : 0 < σ := by positivity
  set A := (Ioc 0 N).filter (InS Z E)
  have h1 : ∀ e ∈ A, (1 : ℝ) / e ≤ E ^ (-σ) * (e : ℝ) ^ (σ - 1) := by
    intro e he
    obtain ⟨_, _, hEe⟩ := (mem_filter.1 he).2
    have he0 : (0 : ℝ) < e := lt_trans hE hEe
    have hEσ : E ^ σ ≤ (e : ℝ) ^ σ := Real.rpow_le_rpow hE.le hEe.le hσ.le
    have hEσpos : 0 < E ^ σ := Real.rpow_pos_of_pos hE σ
    rw [Real.rpow_sub_one he0.ne', Real.rpow_neg hE.le]
    calc (1 : ℝ) / e = (E ^ σ)⁻¹ * (E ^ σ / e) := by field_simp
      _ ≤ (E ^ σ)⁻¹ * ((e : ℝ) ^ σ / e) := by gcongr
  have h2 : ∀ e ∈ A, (e : ℝ) ^ (σ - 1) = ∏ p ∈ e.primeFactors, (p : ℝ) ^ (σ - 1) := by
    intro e he
    obtain ⟨hsq, _, _⟩ := (mem_filter.1 he).2
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  have hinj : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro e1 h1' e2 h2' h
    have hs1 := (mem_filter.1 h1').2.1
    have hs2 := (mem_filter.1 h2').2.1
    rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2]
    exact congrArg (fun T => ∏ p ∈ T, p) h
  have h3 : ∑ e ∈ A, (e : ℝ) ^ (σ - 1) ≤ ∏ p ∈ Pr Z, (1 + (p : ℝ) ^ (σ - 1)) := by
    rw [Finset.sum_congr rfl h2, Finset.prod_one_add,
      ← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (p : ℝ) ^ (σ - 1)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hT
      obtain ⟨_, hZe, _⟩ := (mem_filter.1 he).2
      rw [Finset.mem_powerset]
      intro p hp
      exact mem_Pr.2 ⟨Nat.prime_of_mem_primeFactors hp, hZe p hp⟩
    · intro T _ _
      exact Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 : ∀ p ∈ Pr Z, 1 + (p : ℝ) ^ (σ - 1) ≤ 1 + Real.exp 1 / p := by
    intro p hp
    obtain ⟨hpr, hpZ⟩ := mem_Pr.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    rw [Real.rpow_sub_one hp0.ne', Real.rpow_def_of_pos hp0]
    have : Real.log p * σ ≤ 1 := by
      rw [hσdef, mul_one_div, div_le_one hlZ]; exact Real.log_le_log hp0 hpZ
    gcongr
  calc ∑ e ∈ A, (1 : ℝ) / e ≤ ∑ e ∈ A, E ^ (-σ) * (e : ℝ) ^ (σ - 1) := Finset.sum_le_sum h1
    _ = E ^ (-σ) * ∑ e ∈ A, (e : ℝ) ^ (σ - 1) := by rw [Finset.mul_sum]
    _ ≤ E ^ (-σ) * ∏ p ∈ Pr Z, (1 + (p : ℝ) ^ (σ - 1)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hE.le _)
    _ ≤ E ^ (-σ) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hE.le _)
        apply Finset.prod_le_prod₀ _ h4
        intro p _; positivity

/-- `∑_{m ≤ T} τ(m) ≤ T (1 + log T)`, as `∑ (ζ * ζ)`. -/
theorem sum_zeta_zeta_le (T : ℕ) :
    ∑ m ∈ Ioc 0 T, (((ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m ≤ T * (1 + Real.log T) := by
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  have h1 : ∀ m ∈ Ioc 0 T, ((ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m * ((T / m : ℕ) : ℝ)
      ≤ (T : ℝ) * (1 / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Ioc.1 hm).1; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hm0]
    push_cast
    rw [one_mul, mul_one_div]
    exact Nat.cast_div_le
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  have : ∑ m ∈ Ioc 0 T, (1 : ℝ) / m = (harmonic T : ℝ) := by
    have hI : Icc 1 T = Ioc 0 T := by ext m; simp only [mem_Icc, mem_Ioc]; omega
    rw [harmonic_eq_sum_Icc, hI]
    push_cast
    simp [one_div]
  rw [this]
  exact harmonic_le_one_add_log T

/-- The divisor count: `∑_{n ≤ N} ∑_{d ∣ n} #{e ∣ d : S e} ≤ N (1 + log N) ∑_{e ≤ N, S e} 1/e`. -/
theorem count_bound (S : ℕ → Prop) [DecidablePred S] (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, (((d.divisors.filter S).card : ℕ) : ℝ) ≤
      N * (1 + Real.log N) * ∑ e ∈ (Ioc 0 N).filter S, (1 : ℝ) / e := by
  classical
  let fS : ArithmeticFunction ℝ := ⟨fun e => if e ≠ 0 ∧ S e then 1 else 0, by simp⟩
  have hfS : ∀ e, fS e = if e ≠ 0 ∧ S e then 1 else 0 := fun e => rfl
  have hz : ∀ d, (((d.divisors.filter S).card : ℕ) : ℝ) =
      (fS * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) d := by
    intro d
    rw [ArithmeticFunction.coe_mul_zeta_apply, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hi)
    rw [hfS]
    by_cases h : S i
    · rw [if_pos h, if_pos ⟨hi0, h⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.2)]
  have hz2 : ∀ n, ∑ d ∈ n.divisors, (((d.divisors.filter S).card : ℕ) : ℝ) =
      (fS * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n := by
    intro n
    rw [← mul_assoc, ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl (fun d _ => hz d)
  rw [Finset.sum_congr rfl (fun n _ => hz2 n), ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  have hN : (0 : ℝ) ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      have := Real.log_nonneg this; linarith
  have h1 : ∀ e ∈ Ioc 0 N, fS e * ∑ m ∈ Ioc 0 (N / e),
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m ≤
      (if S e then (N : ℝ) * (1 + Real.log N) * (1 / e) else 0) := by
    intro e he
    have he0 : e ≠ 0 := by have := (mem_Ioc.1 he).1; omega
    rw [hfS]
    by_cases h : S e
    · rw [if_pos ⟨he0, h⟩, if_pos h, one_mul]
      refine (sum_zeta_zeta_le (N / e)).trans ?_
      have hd : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / e := Nat.cast_div_le
      have hlog : Real.log ((N / e : ℕ) : ℝ) ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos (N / e) with h0 | h0
        · rw [h0]; simp
          rcases Nat.eq_zero_or_pos N with h' | h'
          · subst h'; simp
          · exact Real.log_nonneg (by exact_mod_cast h')
        · apply Real.log_le_log (by exact_mod_cast h0)
          exact_mod_cast Nat.div_le_self N e
      calc ((N / e : ℕ) : ℝ) * (1 + Real.log ((N / e : ℕ) : ℝ))
          ≤ ((N : ℝ) / e) * (1 + Real.log N) := by
            apply mul_le_mul hd (by linarith) _ (by positivity)
            have : (0 : ℝ) ≤ ((N / e : ℕ) : ℝ) := Nat.cast_nonneg _
            rcases Nat.eq_zero_or_pos (N / e) with h0 | h0
            · rw [h0]; simp
            · have : (1 : ℝ) ≤ ((N / e : ℕ) : ℝ) := by exact_mod_cast h0
              have := Real.log_nonneg this; linarith
        _ = (N : ℝ) * (1 + Real.log N) * (1 / e) := by ring
    · rw [if_neg (fun h' => h h'.2), if_neg h, zero_mul]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]

end Trunc1085
end


-- Trunc1085D
section
/-!
# unit, part D: `TI` as one sum over `n`, supports of the weights, the model coefficient.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

/-- Exchange of the two sums of `TI`, for a weight supported on `y ≤ Q`. -/
theorem sum_swap_aux (I : Finset ℕ) (Q M : ℕ) (lam W : ℕ → ℝ) (G : ℕ → ℂ)
    (hI : ∀ n ∈ I, n ≠ 0) (hW : ∀ y : ℕ, W y ≠ 0 → y ≤ Q) :
    ∑ y ∈ Icc 1 Q, ((W y : ℝ) : ℂ) *
        ∑ n ∈ I.filter (fun n => y ∣ n ∧ Nat.Coprime n M), ((lam n : ℝ) : ℂ) * G n =
      ∑ n ∈ I, (((if Nat.Coprime n M then lam n * ∑ y ∈ n.divisors, W y else 0 : ℝ)) : ℂ) * G n := by
  conv_lhs => simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 := hI n hn
  by_cases hc : Nat.Coprime n M
  · have hsub : ∑ y ∈ Icc 1 Q, (if y ∣ n then (W y : ℝ) else 0) = ∑ y ∈ n.divisors, W y := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro y hy; rw [mem_filter] at hy; exact Nat.mem_divisors.2 ⟨hy.2, hn0⟩
      · intro y hy hy'
        by_contra hne
        apply hy'
        rw [mem_filter, mem_Icc]
        exact ⟨⟨Nat.pos_of_mem_divisors hy, hW y hne⟩, Nat.dvd_of_mem_divisors hy⟩
    rw [if_pos hc, ← hsub, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∣ n
    · rw [if_pos ⟨hy, hc⟩, if_pos hy]; ring
    · rw [if_neg (fun h => hy h.1), if_neg hy]; simp
  · rw [if_neg hc]
    simp only [Complex.ofReal_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => hc h.2), mul_zero]

/-- `TI` as one sum over `n`. -/
theorem TI_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ)
    (hW : ∀ y : ℕ, W y ≠ 0 → (y : ℝ) ≤ x ^ (9 / 20 : ℝ)) :
    Cof2Plan.TI X ξ γ fa ν x lam W =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (((if Nat.Coprime n (Cof2Plan.M0 fa ν) then
        lam n * ∑ y ∈ n.divisors, W y else 0 : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
  unfold Cof2Plan.TI
  exact sum_swap_aux _ _ _ lam W (fun n => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat))
    (fun n hn => by have := (mem_Ioc.1 hn).1; omega)
    (fun y hy => Nat.le_floor (hW y hy))

theorem rpow_mono_x {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

open Classical in
theorem muE_ne_zero {x : ℝ} {fa : ℕ} {ν : ℤ} {w : ℝ} {e : ℕ} (h : Cof2Plan.muE x fa ν w e ≠ 0) :
    Cof2Plan.Pfr fa ν w e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
  unfold Cof2Plan.muE at h
  by_contra hc
  exact h (if_neg hc)

theorem Wmod_supp {x : ℝ} (hx : 1 ≤ x) (fa : ℕ) (ν : ℤ) (w : ℝ) (y : ℕ)
    (h : Cof2Plan.Wmod x fa ν w y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.Wmod at h
  have h2 : Cof2Plan.muE x fa ν w y ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  exact (muE_ne_zero h2).2.trans (rpow_mono_x hx (by norm_num))

theorem W1a_supp {x : ℝ} (hx : 1 ≤ x) (κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ)
    (h : Cof2Plan.W1a x κ fa ν y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.W1a at h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hd1 : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne; rw [if_neg hc, zero_mul]
  have he : Cof2Plan.muE x fa ν (Rough.Zc x κ) (y / d) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have he1 := (muE_ne_zero he).2
  have hy : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx0 : 0 < x := by linarith
  calc (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := hy
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ) := mul_le_mul hd1 he1 (Nat.cast_nonneg _) (by positivity)
    _ = x ^ (21 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := rpow_mono_x hx (by norm_num)

theorem W1_supp {x : ℝ} (hx : 1 ≤ x) (κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ)
    (h : Cof2Plan.W1 x κ fa ν y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.W1 at h
  have h' := neg_ne_zero.1 h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have hd1 : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne; rw [if_neg hc, zero_mul]
  have he : Cof2Plan.muE x fa ν (Rough.Zc x κ) (y / d) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have he1 := (muE_ne_zero he).2
  have hy : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx0 : 0 < x := by linarith
  calc (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := hy
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ) := mul_le_mul hd1 he1 (Nat.cast_nonneg _) (by positivity)
    _ = x ^ (21 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := rpow_mono_x hx (by norm_num)

theorem W2_supp {x : ℝ} (hx : 1 ≤ x) (κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ)
    (h : Cof2Plan.W2 x κ fa ν y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.W2 at h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hd1 : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne; rw [if_neg hc, zero_mul]
  have hne2 := right_ne_zero_of_mul hne
  obtain ⟨l, hl, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  have hl1 : (l : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne3; rw [if_neg hc, zero_mul]
  have he : Cof2Plan.muE x fa ν (Rough.Zc x κ) (y / d / l) ≠ 0 :=
    fun h0 => hne3 (by rw [h0, mul_zero])
  have he1 := (muE_ne_zero he).2
  have hy : (y : ℝ) = (d : ℝ) * ((l : ℝ) * ((y / d / l : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx0 : 0 < x := by linarith
  calc (y : ℝ) = (d : ℝ) * ((l : ℝ) * ((y / d / l : ℕ) : ℝ)) := hy
    _ ≤ x ^ (1 / 5 : ℝ) * (x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ)) :=
        mul_le_mul hd1 (mul_le_mul hl1 he1 (Nat.cast_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = x ^ (41 / 100 : ℝ) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := rpow_mono_x hx (by norm_num)

/-- `g(k) = #{e ∣ k : e squarefree, Z-smooth, e > E}`. -/
noncomputable def gS (Z E : ℝ) (k : ℕ) : ℝ :=
  open Classical in (((k.divisors.filter (InS Z E)).card : ℕ) : ℝ)

theorem abs_mu_le (e : ℕ) : |Cof2Plan.mu e| ≤ 1 := by
  unfold Cof2Plan.mu
  rcases ArithmeticFunction.moebius_eq_or e with h | h | h <;> rw [h] <;> norm_num

open Classical in
/-- The tail `∑_{e ∣ k, e ∣ P_𝔯(w), e > E} μ(e)` is at most `g(k)`, for `w ≤ Z`. -/
theorem tail_le {fa : ℕ} {ν : ℤ} {w Z E : ℝ} (hwZ : w ≤ Z) (k : ℕ) :
    |∑ e ∈ k.divisors, (if Cof2Plan.Pfr fa ν w e ∧ ¬ (e : ℝ) ≤ E then Cof2Plan.mu e else 0)|
      ≤ gS Z E k := by
  unfold gS
  rw [Finset.natCast_card_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  by_cases h : Cof2Plan.Pfr fa ν w e ∧ ¬ (e : ℝ) ≤ E
  · rw [if_pos h, if_pos ⟨h.1.1, fun p hp => (h.1.2.2 p hp).trans hwZ, lt_of_not_ge h.2⟩]
    exact abs_mu_le e
  · rw [if_neg h, abs_zero]
    split_ifs <;> norm_num

end Trunc1085
end


-- Trunc1085E
section
/-!
# unit, part E: the per-`n` coefficients of the model and of `T1 - T2`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem gS_nonneg (Z E : ℝ) (k : ℕ) : 0 ≤ gS Z E k := by unfold gS; positivity

open Classical in
/-- The model coefficient: `|Λ_w(n) - 1_{(n,M0)=1} ∑_{y ∣ n} Wmod(y)| ≤ c(w) g(n)`. -/
theorem coef_mod_le (x : ℝ) {fa : ℕ} {ν : ℤ} (hfa : 1 ≤ fa) (hν : ν ≠ 0) {w Z : ℝ}
    (hMw : ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w) (hwZ : w ≤ Z) (n : ℕ) (hn : n ≠ 0) :
    |Cof2.Lw w n - (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
        (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.Wmod x fa ν w y else 0)|
      ≤ Rough.cZ w * gS Z (x ^ (1 / 100 : ℝ)) n := by
  have hcZ := cZ_nonneg w
  by_cases hc : Nat.Coprime n (Cof2Plan.M0 fa ν)
  · rw [if_pos hc, conj_i fa ν w n hc]
    simp only [Cof2Plan.Wmod, one_mul]
    rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hcZ]
    apply mul_le_mul_of_nonneg_left _ hcZ
    have : ∀ e ∈ n.divisors, (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0) -
        Cof2Plan.muE x fa ν w e =
        (if Cof2Plan.Pfr fa ν w e ∧ ¬ (e : ℝ) ≤ x ^ (1 / 100 : ℝ) then Cof2Plan.mu e else 0) := by
      intro e _
      unfold Cof2Plan.muE
      by_cases h1 : Cof2Plan.Pfr fa ν w e
      · by_cases h2 : (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
        · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (fun h => h.2 h2)]; ring
        · rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos ⟨h1, h2⟩]; ring
      · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]; ring
    rw [Finset.sum_congr rfl this]
    exact tail_le hwZ n
  · rw [if_neg hc, conj_ii fa ν w n hfa hν (Nat.one_le_iff_ne_zero.2 hn) hc hMw, sub_zero, abs_zero]
    exact mul_nonneg hcZ (gS_nonneg _ _ _)

section T12

variable (x κ : ℝ) (fa : ℕ) (ν : ℤ)

/-- `α(d) = μ(d) R_Z(d) 1_{d ≤ U}`. -/
noncomputable def αf : ArithmeticFunction ℝ :=
  ⟨fun d => if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0,
    by simp [Cof2Plan.mu]⟩

/-- `α(d) log d`. -/
noncomputable def αLf : ArithmeticFunction ℝ :=
  ⟨fun d => if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ) else 0, by simp [Cof2Plan.mu]⟩

/-- `λ(l) = Λ(l) R_Z(l) 1_{l ≤ U}`. -/
noncomputable def lamf : ArithmeticFunction ℝ :=
  ⟨fun l => if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0, by simp⟩

/-- `β(e) = μ_E(e)` at `w = Z`. -/
noncomputable def βf : ArithmeticFunction ℝ :=
  ⟨fun e => Cof2Plan.muE x fa ν (Rough.Zc x κ) e, by
    unfold Cof2Plan.muE; split_ifs <;> simp [Cof2Plan.mu]⟩

theorem αf_apply (d : ℕ) : αf x κ d =
    if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0 := rfl
theorem αLf_apply (d : ℕ) : αLf x κ d = αf x κ d * Real.log (d : ℝ) := by
  show (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ) else 0) = _
  rw [αf_apply]; split_ifs <;> simp
theorem lamf_apply (l : ℕ) : lamf x κ l = if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0 := rfl
theorem βf_apply (e : ℕ) : βf x κ fa ν e = Cof2Plan.muE x fa ν (Rough.Zc x κ) e := rfl

theorem conv_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b)]

theorem W1a_conv (y : ℕ) : Cof2Plan.W1a x κ fa ν y = (αf x κ * βf x κ fa ν) y := by
  rw [conv_apply]; rfl

theorem W1_conv (y : ℕ) : Cof2Plan.W1 x κ fa ν y = -(αLf x κ * βf x κ fa ν) y := by
  rw [conv_apply]; rfl

theorem W2_conv (y : ℕ) :
    Cof2Plan.W2 x κ fa ν y = (αf x κ * (lamf x κ * βf x κ fa ν)) y := by
  rw [conv_apply]
  unfold Cof2Plan.W2
  apply Finset.sum_congr rfl
  intro d _
  rw [conv_apply]
  rfl

/-- `∑_{y ∣ n} (f * g)(y) = ∑_{d ∣ n} f(d) (g * ζ)(n/d)`. -/
theorem sum_divisors_conv (f g : ArithmeticFunction ℝ) (n : ℕ) :
    ∑ y ∈ n.divisors, (f * g) y =
      ∑ d ∈ n.divisors, f d * (g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, mul_assoc, conv_apply]

open Classical in
/-- The tail at `w = Z`. -/
noncomputable def Tz (k : ℕ) : ℝ :=
  ∑ e ∈ k.divisors, (if Cof2Plan.Pfr fa ν (Rough.Zc x κ) e ∧ ¬ (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
    then Cof2Plan.mu e else 0)

open Classical in
/-- `R_Z(k) = (β * ζ)(k) + T(k)` for `(k, M0) = 1`. -/
theorem RZ_split (k : ℕ) (hk : Nat.Coprime k (Cof2Plan.M0 fa ν)) :
    ArcsMS.RZ (Rough.Zc x κ) k =
      (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k + Tz x κ fa ν k := by
  rw [RZ_eq_sum fa ν _ k hk, ArithmeticFunction.coe_mul_zeta_apply, Tz, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [βf_apply]
  unfold Cof2Plan.muE
  by_cases h1 : Cof2Plan.Pfr fa ν (Rough.Zc x κ) e
  · by_cases h2 : (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (fun h => h.2 h2)]; ring
    · rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos ⟨h1, h2⟩]; ring
  · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]; ring

end T12

end Trunc1085
end


-- Trunc1085F
section
/-!
# unit, part F: the coefficient of `T1 - T2` minus its truncation.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

section T12F

variable (x κ : ℝ) (fa : ℕ) (ν : ℤ)

theorem t1_conv (n : ℕ) : Cof2Plan.t1 x κ n =
    ∑ d ∈ n.divisors, αf x κ d * (ArcsMS.RZ (Rough.Zc x κ) (n / d) * Real.log ((n / d : ℕ) : ℝ)) := by
  unfold Cof2Plan.t1
  apply Finset.sum_congr rfl
  intro d _
  rw [αf_apply]; split_ifs <;> ring

theorem t2_conv (n : ℕ) : Cof2Plan.t2 x κ n =
    ∑ d ∈ n.divisors, αf x κ d * ∑ l ∈ (n / d).divisors,
      lamf x κ l * ArcsMS.RZ (Rough.Zc x κ) (n / d / l) := by
  unfold Cof2Plan.t2
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [αf_apply, lamf_apply, ite_and]; split_ifs <;> ring

theorem RZ_zero_of_dvd {Z : ℝ} {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : m ≠ 0)
    (hpZ : (p : ℝ) ≤ Z) : ArcsMS.RZ Z m = 0 := by
  unfold ArcsMS.RZ
  rw [if_neg]
  intro h
  exact absurd (h p (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩)) (not_lt.2 hpZ)

/-- `t1(n) = t2(n) = 0` when `(n, M0) > 1` and `M0 ≤ Z`. -/
theorem t12_vanish {n : ℕ} (hn : n ≠ 0) (hc : ¬ Nat.Coprime n (Cof2Plan.M0 fa ν)) (hfa : 1 ≤ fa)
    (hν : ν ≠ 0) (hMZ : ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ) :
    Cof2Plan.t1 x κ n = 0 ∧ Cof2Plan.t2 x κ n = 0 := by
  obtain ⟨p, hp, hpn, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
  have hM : Cof2Plan.M0 fa ν ≠ 0 := by
    simp only [Cof2Plan.M0]
    have : ν.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hν
    positivity
  have hpZ : (p : ℝ) ≤ Rough.Zc x κ :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hMZ
  constructor
  · rw [t1_conv]
    apply Finset.sum_eq_zero
    intro d hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hdn := Nat.dvd_of_mem_divisors hd
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hd0)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.2 h0)
    have hsplit : p ∣ d * (n / d) := by rw [Nat.mul_div_cancel' hdn]; exact hpn
    rcases (Nat.Prime.dvd_mul hp).1 hsplit with h | h
    · rw [αf_apply, RZ_zero_of_dvd hp h hd0 hpZ]; split_ifs <;> simp
    · rw [RZ_zero_of_dvd hp h hk0 hpZ]; ring
  · rw [t2_conv]
    apply Finset.sum_eq_zero
    intro d hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hdn := Nat.dvd_of_mem_divisors hd
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hd0)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.2 h0)
    have hsplit : p ∣ d * (n / d) := by rw [Nat.mul_div_cancel' hdn]; exact hpn
    rcases (Nat.Prime.dvd_mul hp).1 hsplit with h | h
    · rw [αf_apply, RZ_zero_of_dvd hp h hd0 hpZ]; split_ifs <;> simp
    · rw [Finset.sum_eq_zero, mul_zero]
      intro l hl
      have hl0 : l ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hl)
      have hlk := Nat.dvd_of_mem_divisors hl
      have hkl0 : n / d / l ≠ 0 := by
        intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hl0)] at h0
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hlk) (not_le.2 h0)
      have hsplit2 : p ∣ l * (n / d / l) := by rw [Nat.mul_div_cancel' hlk]; exact h
      rcases (Nat.Prime.dvd_mul hp).1 hsplit2 with h2 | h2
      · rw [lamf_apply, RZ_zero_of_dvd hp h2 hl0 hpZ]; split_ifs <;> simp
      · rw [RZ_zero_of_dvd hp h2 hkl0 hpZ]; ring

end T12F

end Trunc1085
end


-- Trunc1085G
section
/-!
# unit, part G: the exact coefficient of `T1 - T2` minus its truncation, and its bound.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

section T12G

variable (x κ : ℝ) (fa : ℕ) (ν : ℤ)

theorem sumW1a (n : ℕ) : ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y =
    ∑ d ∈ n.divisors, αf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) := by
  rw [Finset.sum_congr rfl (fun y _ => W1a_conv x κ fa ν y), sum_divisors_conv]

theorem sumW1 (n : ℕ) : ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y =
    -∑ d ∈ n.divisors, αLf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) := by
  rw [Finset.sum_congr rfl (fun y _ => W1_conv x κ fa ν y), Finset.sum_neg_distrib,
    sum_divisors_conv]

theorem sumW2 (n : ℕ) : ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y =
    ∑ d ∈ n.divisors, αf x κ d *
      ∑ l ∈ (n / d).divisors, lamf x κ l * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d / l) := by
  rw [Finset.sum_congr rfl (fun y _ => W2_conv x κ fa ν y), sum_divisors_conv]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc (lamf x κ) (βf x κ fa ν) (ArithmeticFunction.zeta : ArithmeticFunction ℝ), conv_apply]

theorem coef12_eq (n : ℕ) (hn : n ≠ 0) (hc : Nat.Coprime n (Cof2Plan.M0 fa ν)) :
    Cof2Plan.t1 x κ n - Cof2Plan.t2 x κ n -
      (Real.log n * ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y +
        1 * ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y - 1 * ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y) =
    ∑ d ∈ n.divisors, (αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
      αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)) := by
  rw [t1_conv, t2_conv, sumW1a, sumW1, sumW2]
  have key : ∀ d ∈ n.divisors,
      αf x κ d * (ArcsMS.RZ (Rough.Zc x κ) (n / d) * Real.log ((n / d : ℕ) : ℝ)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * ArcsMS.RZ (Rough.Zc x κ) (n / d / l) -
        (Real.log n * (αf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d)) -
          αLf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) -
          αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d / l)) =
      αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hck : Nat.Coprime (n / d) (Cof2Plan.M0 fa ν) :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdn) hc
    have hsplit := RZ_split x κ fa ν (n / d) hck
    have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log n - Real.log d := by
      rw [Nat.cast_div hdn (by exact_mod_cast hd0),
        Real.log_div (by exact_mod_cast hn) (by exact_mod_cast hd0)]
    have hl : ∑ l ∈ (n / d).divisors, lamf x κ l * ArcsMS.RZ (Rough.Zc x κ) (n / d / l) =
        ∑ l ∈ (n / d).divisors, lamf x κ l * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d / l) +
        ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      have hlk := Nat.dvd_of_mem_divisors hl
      rw [RZ_split x κ fa ν (n / d / l)
        (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hlk) hck)]
      ring
    rw [hl, hsplit, αLf_apply, hlog]
    ring
  rw [← Finset.sum_congr rfl key]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
  ring

theorem abs_RZ_le (Z : ℝ) (m : ℕ) : |ArcsMS.RZ Z m| ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

theorem abs_αf_le (d : ℕ) : |αf x κ d| ≤ 1 := by
  rw [αf_apply]
  split_ifs
  · rw [abs_mul]
    calc |Cof2Plan.mu d| * |ArcsMS.RZ (Rough.Zc x κ) d| ≤ 1 * 1 :=
          mul_le_mul (abs_mu_le d) (abs_RZ_le _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

theorem abs_lamf_le (l : ℕ) : |lamf x κ l| ≤ ArithmeticFunction.vonMangoldt l := by
  rw [lamf_apply]
  split_ifs
  · rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt l * |ArcsMS.RZ (Rough.Zc x κ) l|
        ≤ ArithmeticFunction.vonMangoldt l * 1 :=
          mul_le_mul_of_nonneg_left (abs_RZ_le _ _) ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt l := mul_one _
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem gS_mono {Z E : ℝ} {k m : ℕ} (hkm : k ∣ m) (hm : m ≠ 0) : gS Z E k ≤ gS Z E m := by
  classical
  unfold gS
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Nat.divisors_subset_of_dvd hm hkm))

theorem Tz_le (k : ℕ) : |Tz x κ fa ν k| ≤ gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) k :=
  tail_le le_rfl k

/-- `|coef_12(n)| ≤ 2 log n ∑_{d ∣ n} g(d)` for `(n, M0) = 1`. -/
theorem coef12_le (n : ℕ) (hn : n ≠ 0) (hc : Nat.Coprime n (Cof2Plan.M0 fa ν)) :
    |Cof2Plan.t1 x κ n - Cof2Plan.t2 x κ n -
      (Real.log n * ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y +
        1 * ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y - 1 * ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y)|
      ≤ 2 * Real.log n * ∑ d ∈ n.divisors, gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) d := by
  rw [coef12_eq x κ fa ν n hn hc]
  set g := gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ))
  have hb : ∀ d ∈ n.divisors,
      |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
      ≤ 2 * Real.log n * g (n / d) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hd0)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.2 h0)
    have hlogk0 : 0 ≤ Real.log ((n / d : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlogk : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0)
        (by exact_mod_cast Nat.div_le_self n d)
    have hg0 : 0 ≤ g (n / d) := gS_nonneg _ _ _
    have h1 : |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d))|
        ≤ Real.log n * g (n / d) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlogk0]
      calc |αf x κ d| * (Real.log ((n / d : ℕ) : ℝ) * |Tz x κ fa ν (n / d)|)
          ≤ 1 * (Real.log n * g (n / d)) :=
            mul_le_mul (abs_αf_le x κ d) (mul_le_mul hlogk (Tz_le x κ fa ν _) (abs_nonneg _)
              (Real.log_natCast_nonneg _)) (by positivity) zero_le_one
        _ = Real.log n * g (n / d) := one_mul _
    have h2 : |αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
        ≤ Real.log n * g (n / d) := by
      rw [abs_mul]
      have hs : |∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
          ≤ Real.log ((n / d : ℕ) : ℝ) * g (n / d) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l ∈ (n / d).divisors, |lamf x κ l * Tz x κ fa ν (n / d / l)|
            ≤ ∑ l ∈ (n / d).divisors, ArithmeticFunction.vonMangoldt l * g (n / d) := by
              apply Finset.sum_le_sum
              intro l hl
              rw [abs_mul]
              apply mul_le_mul (abs_lamf_le x κ l) _ (abs_nonneg _)
                ArithmeticFunction.vonMangoldt_nonneg
              exact (Tz_le x κ fa ν _).trans
                (gS_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hl)) hk0)
          _ = Real.log ((n / d : ℕ) : ℝ) * g (n / d) := by
              rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum]
      calc |αf x κ d| * |∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
          ≤ 1 * (Real.log n * g (n / d)) :=
            mul_le_mul (abs_αf_le x κ d) (hs.trans (mul_le_mul_of_nonneg_right hlogk hg0))
              (abs_nonneg _) zero_le_one
        _ = Real.log n * g (n / d) := one_mul _
    calc _ ≤ |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d))| +
          |αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)| := abs_sub _ _
      _ ≤ Real.log n * g (n / d) + Real.log n * g (n / d) := add_le_add h1 h2
      _ = 2 * Real.log n * g (n / d) := by ring
  calc _ ≤ ∑ d ∈ n.divisors, |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, 2 * Real.log n * g (n / d) := Finset.sum_le_sum hb
    _ = 2 * Real.log n * ∑ d ∈ n.divisors, g d := by
        rw [← Finset.mul_sum, Nat.sum_div_divisors n g]

end T12G

end Trunc1085
end


-- Trunc1085H
section
/-!
# unit, part H: the master summation bound and the bound on `𝔉` along `n ∈ (x, 2x]`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

open Classical in
theorem master {x : ℝ} (Z E : ℝ) (hZ : 2 ≤ Z) (hE : 0 < E) (coef : ℕ → ℝ) (F : ℕ → ℂ) (B BF : ℝ)
    (hB : 0 ≤ B) (hBF : 0 ≤ BF)
    (hcoef : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, |coef n| ≤ B * ∑ d ∈ n.divisors, gS Z E d)
    (hF : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ‖F n‖ ≤ BF) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((coef n : ℝ) : ℂ) * F n‖ ≤
      B * BF * (((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ))) *
        (E ^ (-(1 / Real.log Z)) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p)) := by
  set N := ⌊2 * x⌋₊
  have hG : ∀ n : ℕ, 0 ≤ ∑ d ∈ n.divisors, gS Z E d :=
    fun n => Finset.sum_nonneg fun d _ => gS_nonneg _ _ _
  have hcount := count_bound (InS Z E) N
  have hrank := rankin hZ hE N
  calc ‖∑ n ∈ Ioc ⌊x⌋₊ N, ((coef n : ℝ) : ℂ) * F n‖
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ N, ‖((coef n : ℝ) : ℂ) * F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ N, B * BF * ∑ d ∈ n.divisors, gS Z E d := by
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |coef n| * ‖F n‖ ≤ (B * ∑ d ∈ n.divisors, gS Z E d) * BF :=
              mul_le_mul (hcoef n hn) (hF n hn) (norm_nonneg _) (mul_nonneg hB (hG n))
          _ = B * BF * ∑ d ∈ n.divisors, gS Z E d := by ring
    _ ≤ ∑ n ∈ Ioc 0 N, B * BF * ∑ d ∈ n.divisors, gS Z E d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn; rw [mem_Ioc] at hn ⊢; omega
        · intro n _ _; exact mul_nonneg (mul_nonneg hB hBF) (hG n)
    _ = B * BF * ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, gS Z E d := by rw [Finset.mul_sum]
    _ ≤ B * BF * ((N : ℝ) * (1 + Real.log N) *
          ∑ e ∈ (Ioc 0 N).filter (InS Z E), (1 : ℝ) / e) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hBF)
        exact hcount
    _ ≤ B * BF * ((N : ℝ) * (1 + Real.log N) *
          (E ^ (-(1 / Real.log Z)) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hBF)
        apply mul_le_mul_of_nonneg_left hrank
        have : (0 : ℝ) ≤ 1 + Real.log N := by
          rcases Nat.eq_zero_or_pos N with h | h
          · rw [h]; simp
          · have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h); linarith
        positivity
    _ = _ := by ring

/-- `‖𝔉(𝔞n + ν)‖ ≤ (2 log x / log 2)^K` on `(x, 2x]`, once `x ≥ |ν| + 1` and `x ≥ 2𝔞 + 1`. -/
theorem F_bound {x : ℝ} {fa : ℕ} {ν : ℤ} (hfa : 1 ≤ fa) (X : Data) {ξ γ : ℕ → ℂ}
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (hx1 : (ν.natAbs : ℝ) + 1 ≤ x) (hx2 : 2 * (fa : ℝ) + 1 ≤ x) (n : ℕ)
    (hn : n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :
    ‖TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
      (2 * Real.log x / Real.log 2) ^ X.K := by
  have hx0 : 0 < x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hnx : x < n := Nat.lt_of_floor_lt (mem_Ioc.1 hn).1
  have hn2x : (n : ℝ) ≤ 2 * x := by
    have := (mem_Ioc.1 hn).2
    exact (Nat.le_floor_iff (by linarith)).1 this
  have hνn : ν.natAbs + 1 < n := by
    have : (ν.natAbs : ℝ) + 1 < n := lt_of_le_of_lt hx1 hnx
    exact_mod_cast this
  have hfn : (n : ℤ) ≤ (fa : ℤ) * n := by
    have : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    nlinarith
  have hpos : (1 : ℤ) ≤ (fa : ℤ) * n + ν := by
    rcases Int.natAbs_eq ν with h | h <;> omega
  set N := ((fa : ℤ) * (n : ℤ) + ν).toNat with hNdef
  have hNz : (N : ℤ) = (fa : ℤ) * n + ν := Int.toNat_of_nonneg (by omega)
  have hN0 : N ≠ 0 := by omega
  have hNr : (N : ℝ) = (fa : ℝ) * n + ν := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hNz
    push_cast at this
    exact this
  have hνx : (ν : ℝ) ≤ x := by
    have h1 : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
      have h0 : ν ≤ ((ν.natAbs : ℕ) : ℤ) := by omega
      have h2 := (Int.cast_le (R := ℝ)).2 h0
      rw [Int.cast_natCast] at h2
      exact h2
    linarith
  have hNle : (N : ℝ) ≤ x * x := by
    rw [hNr]
    have hfa0 : (0 : ℝ) ≤ fa := Nat.cast_nonneg _
    nlinarith
  have hlogN : Real.log N ≤ 2 * Real.log x := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    calc Real.log N ≤ Real.log (x * x) := Real.log_le_log hNpos hNle
      _ = 2 * Real.log x := by rw [Real.log_mul hx0.ne' hx0.ne']; ring
  have hw : (N.primeFactors.card : ℝ) ≤ 2 * Real.log x / Real.log 2 :=
    (card_primeFactors_le_log N hN0).trans
      (div_le_div_of_nonneg_right hlogN (Real.log_pos one_lt_two).le)
  calc ‖TypeI.Fb X (sig ξ) γ N‖ ≤ (N.primeFactors.card : ℝ) ^ X.K := norm_Fb_le X hξ hγ N hN0
    _ ≤ (2 * Real.log x / Real.log 2) ^ X.K := pow_le_pow_left₀ (Nat.cast_nonneg _) hw _

end Trunc1085
end


-- Trunc1085I
section
/-!
# unit, part I: the threshold in `x`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

theorem tendsto_main (κ m : ℝ) (hκ : 0 < κ) :
    Filter.Tendsto (fun L : ℝ => L ^ m * Real.exp (-(L ^ κ) / 100)) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m / κ) (1 / 100) (by norm_num)).comp
    (tendsto_rpow_atTop hκ)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  simp only [Function.comp]
  rw [← Real.rpow_mul hL.le]
  congr 2
  · field_simp
  · ring

theorem eventually_L (κ A : ℝ) (K0 : ℕ) (hκ : 0 < κ) :
    ∀ᶠ L in Filter.atTop, 1 ≤ L ∧
      (2 * L) ^ 6 * (3 * L) ^ K0 * (2 * (3 * L)) * (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8) ≤
        L ^ (-A) := by
  set c : ℝ := 2 ^ 6 * 3 ^ K0 * 6 * 2 ^ 8 with hcdef
  have hc : 0 < c := by positivity
  have ht := tendsto_main κ (((15 + K0 : ℕ) : ℝ) + A) hκ
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / c by positivity))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with L hL hL1
  refine ⟨hL1, ?_⟩
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (15 + K0) = L ^ (((15 + K0 : ℕ) : ℝ) + A) * L ^ (-A) := by
    rw [← Real.rpow_add hL0, add_neg_cancel_right, Real.rpow_natCast]
  have heq : (2 * L) ^ 6 * (3 * L) ^ K0 * (2 * (3 * L)) *
      (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8) =
      c * (L ^ (15 + K0) * Real.exp (-(L ^ κ) / 100)) := by
    rw [hcdef]; ring
  rw [heq, hsplit]
  have hA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  have h2 : c * (L ^ (((15 + K0 : ℕ) : ℝ) + A) * Real.exp (-(L ^ κ) / 100)) < 1 := by
    rw [lt_div_iff₀ hc] at hL
    rw [mul_comm]; exact hL
  calc c * (L ^ (((15 + K0 : ℕ) : ℝ) + A) * L ^ (-A) * Real.exp (-(L ^ κ) / 100))
      = (c * (L ^ (((15 + K0 : ℕ) : ℝ) + A) * Real.exp (-(L ^ κ) / 100))) * L ^ (-A) := by ring
    _ ≤ 1 * L ^ (-A) := mul_le_mul_of_nonneg_right h2.le hA.le
    _ = L ^ (-A) := one_mul _

/-- Everything the final estimate needs of `x`. -/
def Good (κ A : ℝ) (K0 fa : ℕ) (ν : ℤ) (x : ℝ) : Prop :=
  1 ≤ x ∧ (ν.natAbs : ℝ) + 1 ≤ x ∧ 2 * (fa : ℝ) + 1 ≤ x ∧
    ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ ∧ 2 ≤ Rough.Zc x κ ∧
    ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ Real.log x ∧ 2 ≤ Real.log x ∧
    (2 * Real.log x) ^ 6 * (3 * Real.log x) ^ K0 * (2 * (3 * Real.log x)) *
      (Real.exp (-(Real.log x ^ κ) / 100) * (2 * Real.log x) ^ 8) ≤ Real.log x ^ (-A)

theorem good_eventually (κ A : ℝ) (K0 fa : ℕ) (ν : ℤ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∀ᶠ x in Filter.atTop, Good κ A K0 fa ν x := by
  have hZ : Filter.Tendsto (fun x : ℝ => Rough.Zc x κ) Filter.atTop Filter.atTop := by
    unfold Rough.Zc
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop)
  have hL := Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Filter.eventually_ge_atTop ((ν.natAbs : ℝ) + 1),
    Filter.eventually_ge_atTop (2 * (fa : ℝ) + 1),
    hZ.eventually (Filter.eventually_ge_atTop ((Cof2Plan.M0 fa ν : ℕ) : ℝ)),
    hZ.eventually (Filter.eventually_ge_atTop 2),
    hL.eventually (Filter.eventually_ge_atTop ((Cof2Plan.M0 fa ν : ℕ) : ℝ)),
    hL.eventually (Filter.eventually_ge_atTop 2),
    hL.eventually (eventually_L κ A K0 hκ)] with x h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.2⟩

end Trunc1085
end


-- Trunc1085
section
/-!
# unit: `Cof2PlanB.ModelTypeI` (n62) and `Cof2Plan.T12Trunc` (n60).
-/

namespace Trunc1085

open Dirty EngineEnd Finset

/-- The shared numerical estimate, for `Good x` and a coefficient bound `B ≤ (2L)^6`. -/
theorem final_est {κ A : ℝ} {K0 fa : ℕ} {ν : ℤ} {x : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    (hG : Good κ A K0 fa ν x) (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ (2 * Real.log x) ^ 6) :
    B * (2 * Real.log x / Real.log 2) ^ K0 *
      (((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ))) *
      ((x ^ (1 / 100 : ℝ)) ^ (-(1 / Real.log (Rough.Zc x κ))) *
        ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p))
      ≤ 1 * x * Real.log x ^ (-A) := by
  obtain ⟨hx1, _, _, _, hZ2, _, hL2, hmain⟩ := hG
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogZ : Real.log (Rough.Zc x κ) = L ^ (1 - κ) := by unfold Rough.Zc; rw [Real.log_exp]
  have hZL : 1 + Real.log (Rough.Zc x κ) ≤ 2 * L := by
    rw [hlogZ]
    have : L ^ (1 - κ) ≤ L := by
      calc L ^ (1 - κ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    linarith
  have hlogZ0 : 0 ≤ Real.log (Rough.Zc x κ) := by rw [hlogZ]; positivity
  have hp : 0 < L ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  have hLk : L / L ^ (1 - κ) = L ^ κ := by
    have h := Real.rpow_add hL0 κ (1 - κ)
    rw [show κ + (1 - κ) = 1 by ring, Real.rpow_one] at h
    rw [div_eq_iff hp.ne']; exact h
  have hE : (x ^ (1 / 100 : ℝ)) ^ (-(1 / Real.log (Rough.Zc x κ))) =
      Real.exp (-(L ^ κ) / 100) := by
    rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, hlogZ]
    congr 1
    rw [← hLk]; ring
  have hN1 : 1 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNpos : (0 : ℝ) < ((⌊2 * x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN1
  have hNle : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hlogN : 1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 3 * L := by
    have h1 : Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hNpos hNle
    rw [Real.log_mul two_ne_zero hx0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hlogN0 : 0 ≤ 1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((⌊2 * x⌋₊ : ℕ) : ℝ) by exact_mod_cast hN1)
    linarith
  have hNN : ((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ)) ≤ 2 * x * (3 * L) :=
    mul_le_mul hNle hlogN hlogN0 (by linarith)
  have hNN0 : 0 ≤ ((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ)) :=
    mul_nonneg hNpos.le hlogN0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBF0 : 0 ≤ (2 * L / Real.log 2) ^ K0 := pow_nonneg (div_nonneg (by linarith) hl2.le) _
  have hBF : (2 * L / Real.log 2) ^ K0 ≤ (3 * L) ^ K0 := by
    apply pow_le_pow_left₀ (div_nonneg (by linarith) hl2.le)
    rw [div_le_iff₀ hl2]
    have := Real.log_two_gt_d9
    nlinarith
  have hP0 : 0 ≤ ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hP : ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p) ≤ (2 * L) ^ 8 := by
    refine (prod_one_add_div_le hZ2 (Real.exp_pos 1).le 8 ?_).trans ?_
    · have := Real.exp_one_lt_d9
      have := Real.exp_pos 1
      push_cast; nlinarith
    · exact pow_le_pow_left₀ (by linarith) hZL 8
  have hexp : 0 < Real.exp (-(L ^ κ) / 100) := Real.exp_pos _
  have h2L : 0 ≤ 2 * L := by linarith
  have h3L : 0 ≤ 3 * L := by linarith
  rw [hE]
  calc B * (2 * L / Real.log 2) ^ K0 *
        (((⌊2 * x⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ))) *
        (Real.exp (-(L ^ κ) / 100) * ∏ p ∈ Pr (Rough.Zc x κ), (1 + Real.exp 1 / p))
      ≤ (2 * L) ^ 6 * (3 * L) ^ K0 * (2 * x * (3 * L)) *
          (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8) := by
        apply mul_le_mul (mul_le_mul (mul_le_mul hB hBF hBF0 (pow_nonneg h2L _)) hNN hNN0
          (mul_nonneg (pow_nonneg h2L _) (pow_nonneg h3L _)))
          (mul_le_mul_of_nonneg_left hP hexp.le) (mul_nonneg hexp.le hP0)
          (mul_nonneg (mul_nonneg (pow_nonneg h2L _) (pow_nonneg h3L _)) (by positivity))
    _ = x * ((2 * L) ^ 6 * (3 * L) ^ K0 * (2 * (3 * L)) *
          (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8)) := by ring
    _ ≤ x * L ^ (-A) := mul_le_mul_of_nonneg_left hmain hx0.le
    _ = 1 * x * L ^ (-A) := by ring

/-- Conjunct (iii) of `Cof2PlanB.ModelTypeI`. -/
theorem conj_iii : ∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A →
    1 ≤ fa → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2.Lw w) -
              Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.Wmod x fa ν w)‖ ≤
            C * x * Real.log x ^ (-A) := by
  intro c κ θ A fa K0 _ hκ hθ hθκ _ hfa Cflat _ ν hν
  have hκ1 : κ < 1 := by linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (good_eventually κ A K0 fa ν hκ hκ1)
  refine ⟨1, x0, fun x hx X hK ξ γ w _ hξ hγ hLw hwZ => ?_⟩
  have hG := hx0 x hx
  obtain ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ := hG
  have hwZ' : w ≤ Rough.Zc x κ := hwZ
  have hMw : ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w := hML.trans hLw
  have hw2 : 2 ≤ w := hL2.trans hLw
  have hx0' : 0 < x := by linarith
  set F := fun n : ℕ => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) with hFdef
  set cf := fun n : ℕ => Cof2.Lw w n - (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
      (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.Wmod x fa ν w y else 0) with hcfdef
  have hdiff : Cof2Plan.Sn X ξ γ fa ν x (Cof2.Lw w) -
      Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.Wmod x fa ν w) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((cf n : ℝ) : ℂ) * F n := by
    rw [TI_eq X ξ γ fa ν x _ _ (Wmod_supp hx1 fa ν w)]
    unfold Cof2Plan.Sn
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hcfdef, hFdef]
    push_cast
    ring
  rw [hdiff]
  have hcZw : Rough.cZ w ≤ (2 * Real.log x) ^ 6 := by
    refine (cZ_le hw2).trans ?_
    have hlw : Real.log w ≤ Real.log (Rough.Zc x κ) := Real.log_le_log (by linarith) hwZ'
    have hlogZ : Real.log (Rough.Zc x κ) = Real.log x ^ (1 - κ) := by
      unfold Rough.Zc; rw [Real.log_exp]
    have : Real.log x ^ (1 - κ) ≤ Real.log x := by
      calc Real.log x ^ (1 - κ) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.log x := Real.rpow_one _
    apply pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ w by linarith); linarith)
    linarith
  refine (master (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) hZ2 (by positivity) cf F (Rough.cZ w)
    ((2 * Real.log x / Real.log 2) ^ K0) (cZ_nonneg w)
    (pow_nonneg (div_nonneg (by linarith) (Real.log_pos one_lt_two).le) _) ?_ ?_).trans
    (final_est hκ hκ1 ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ (Rough.cZ w) (cZ_nonneg w) hcZw)
  · intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
    refine (coef_mod_le x hfa hν hMw hwZ' n hn0).trans ?_
    apply mul_le_mul_of_nonneg_left _ (cZ_nonneg w)
    exact Finset.single_le_sum (f := gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)))
      (fun d _ => gS_nonneg _ _ _) (Nat.mem_divisors_self n hn0)
  · intro n hn
    rw [← hK]
    exact F_bound hfa X hξ hγ hxν hxfa n hn

/-- n62: `Cof2PlanB.ModelTypeI`. -/
theorem modelTypeI : Cof2PlanB.ModelTypeI := ⟨conj_i, conj_ii, conj_iii⟩

/-- n60: `Cof2Plan.T12Trunc`. -/
theorem t12Trunc : Cof2Plan.T12Trunc := by
  intro c κ θ A fa K0 _ hκ hθ hθκ _ hfa Cflat _ ν hν
  have hκ1 : κ < 1 := by linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (good_eventually κ A K0 fa ν hκ hκ1)
  refine ⟨1, x0, fun x hx X hK ξ γ _ hξ hγ => ?_⟩
  obtain ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ := hx0 x hx
  have hx0' : 0 < x := by linarith
  set F := fun n : ℕ => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) with hFdef
  set cf := fun n : ℕ => Cof2Plan.t1 x κ n - Cof2Plan.t2 x κ n -
      ((if Nat.Coprime n (Cof2Plan.M0 fa ν) then
          Real.log (n : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y else 0) +
        (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
          (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y else 0) -
        (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
          (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y else 0)) with hcfdef
  have hdiff : Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.t1 x κ) - Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.t2 x κ) -
      (Cof2Plan.TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (Cof2Plan.W1a x κ fa ν) +
        Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.W1 x κ fa ν) -
        Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.W2 x κ fa ν)) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((cf n : ℝ) : ℂ) * F n := by
    rw [TI_eq X ξ γ fa ν x _ _ (W1a_supp hx1 κ fa ν), TI_eq X ξ γ fa ν x _ _ (W1_supp hx1 κ fa ν),
      TI_eq X ξ γ fa ν x _ _ (W2_supp hx1 κ fa ν)]
    unfold Cof2Plan.Sn
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hcfdef, hFdef]
    push_cast
    ring
  rw [hdiff]
  have hB : 2 * Real.log (2 * x) ≤ (2 * Real.log x) ^ 6 := by
    rw [Real.log_mul two_ne_zero hx0'.ne']
    have h1 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have := Real.log_two_lt_d9
    nlinarith
  have hB0 : 0 ≤ 2 * Real.log (2 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
  refine (master (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) hZ2 (by positivity) cf F (2 * Real.log (2 * x))
    ((2 * Real.log x / Real.log 2) ^ K0) hB0
    (pow_nonneg (div_nonneg (by linarith) (Real.log_pos one_lt_two).le) _) ?_ ?_).trans
    (final_est hκ hκ1 ⟨hx1, hxν, hxfa, hMZ, hZ2, hML, hL2, hmain⟩ _ hB0 hB)
  · intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
    have hn2x : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).1 (mem_Ioc.1 hn).2
    have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn2x
    have hG0 : 0 ≤ ∑ d ∈ n.divisors, gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) d :=
      Finset.sum_nonneg fun d _ => gS_nonneg _ _ _
    by_cases hc : Nat.Coprime n (Cof2Plan.M0 fa ν)
    · simp only [hcfdef, if_pos hc]
      refine (coef12_le x κ fa ν n hn0 hc).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hG0
    · simp only [hcfdef, if_neg hc]
      obtain ⟨h1, h2⟩ := t12_vanish x κ fa ν hn0 hc hfa hν hMZ
      rw [h1, h2]
      simp only [sub_zero, add_zero, abs_zero]
      exact mul_nonneg hB0 hG0
  · intro n hn
    rw [← hK]
    exact F_bound hfa X hξ hγ hxν hxfa n hn

end Trunc1085
end


-- Cof2T3
section
/-!
# Cof2T3: the split of `Cof2Plan.T3Engine` into gate-sized statements (Cofactor2)

Imports the frozen `Cof2Plan` (and through it `Cof2Defs` and the chain). Fresh namespace `Cof2T3`. Only
definitions and closed `Prop`s; no proofs. `U = x^{1/5}`, `Z = Rough.Zc x κ`, `L = log x`.

`Sn t3 = ∑_{(d,k) : ⌊x⌋ < dk ≤ ⌊2x⌋} coef(d,k) 𝔉(𝔞dk + ν)` with `coef(d,k) = μ(d)R_Z(d)1_{d>U} c_U(k)R_Z(k)`.
A one-dimensional geometric grid in `d` of ratio `ρ = 1 + 1/J`: the cell of `d ≥ 1` is `(ρ^{i-1}, ρ^i]`,
`i = ⌈log d / log ρ⌉`. The pair is `Inner` when `x/ρ^{i-1} < k ≤ 2x/ρ^i`; then `x < dk ≤ 2x` holds on the whole
rectangle `(ρ^{i-1}, ρ^i] × (x/ρ^{i-1}, 2x/ρ^i]`, which is one bilinear form of Theorem thm:engine
(`m = 𝔞d ∈ (M, 2M]`, `M = 𝔞ρ^{i-1}`, `N = x/ρ^{i-1}`, `MN = 𝔞x`). A pair that is not `Inner` has
`dk ∈ (x, ρx] ∪ (2x/ρ, 2x]` (the short ranges).

* `T3Split` : exact, `Sn t3 = Cells + Strip` (every `x, J`).
* `T3Rect` : `EngineBody →` every rectangle sum with `RectOK` is `≤ C x L^{-D}` (coefficient adapter + engine).
* `T3Count` : regrouping `Cells` by cells; at most `c1 L^{Bsep+1}` cells meet the support, with `J = ⌈L^{Bsep}⌉`.
* `T3Tau` : the elementary short-interval bound that replaces `Cof.ShiuTau3`:
 `∑_{Y < t ≤ Y+H} τ(t) τ(𝔞t + ν) ≤ C ((H+1) Y)^{1/2} (log Y)^{15/2}` (Cauchy-Schwarz and `∑ τ^4 ≪ Y (log Y)^{15}`).
 If it failed, the Shiu-free route of `Cof2Plan.T3Engine` would fail at the short ranges.
* `T3Strip` : `‖Strip‖ ≤ C x L^{-A}` once `Bsep ≥ Bsep0(A)` (from `T3Tau`, `‖𝔉(N)‖ ≤ τ(N)`, `|coef| ≤ log 2x`).
-/

namespace Cof2T3

open Dirty EngineEnd Finset Cof2Plan

/-- `coef(d,k) = μ(d) R_Z(d) 1_{d > U} · c_U(k) R_Z(k)`: the summand of `t3 (dk)` at the divisor `d`. -/
noncomputable def coef (x κ : ℝ) (d k : ℕ) : ℝ :=
  (if x ^ (1 / 5 : ℝ) < (d : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0) *
    (cU (x ^ (1 / 5 : ℝ)) k * ArcsMS.RZ (Rough.Zc x κ) k)

/-- The term of the pair `(d, k)`: `coef(d,k) 𝔉(𝔞dk + ν)`. -/
noncomputable def term (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (d k : ℕ) : ℂ :=
  ((coef x κ d k : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * ((d * k : ℕ) : ℤ) + ν).toNat)

/-- The pairs `(d, k)` with `⌊x⌋ < dk ≤ ⌊2x⌋`. -/
noncomputable def Pairs (x : ℝ) : Finset (ℕ × ℕ) :=
  (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).biUnion Nat.divisorsAntidiagonal

/-- The ratio of the grid, `ρ = 1 + 1/J`. -/
noncomputable def rho (J : ℕ) : ℝ := 1 + 1 / (J : ℝ)

/-- The cell index of `d`: `⌈log d / log ρ⌉`, so that `ρ^{i-1} < d ≤ ρ^i` for `d ≥ 1`, `J ≥ 1`. -/
noncomputable def cellIdx (J d : ℕ) : ℕ := ⌈Real.log (d : ℝ) / Real.log (rho J)⌉₊

/-- The lower end `ρ^{i-1}` of the cell of `d`. -/
noncomputable def cLo (J d : ℕ) : ℝ := rho J ^ ((cellIdx J d : ℝ) - 1)

/-- The upper end `ρ^i` of the cell of `d`. -/
noncomputable def cHi (J d : ℕ) : ℝ := rho J ^ (cellIdx J d : ℝ)

/-- The pair lies in the rectangle of its cell: `x / ρ^{i-1} < k ≤ 2x / ρ^i`. -/
def Inner (x : ℝ) (J d k : ℕ) : Prop := x / cLo J d < (k : ℝ) ∧ (k : ℝ) ≤ 2 * x / cHi J d

open Classical in
/-- The pairs inside the rectangles of their cells. -/
noncomputable def Cells (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (J : ℕ) : ℂ :=
  ∑ p ∈ (Pairs x).filter (fun p : ℕ × ℕ => Inner x J p.1 p.2), term X ξ γ fa ν x κ p.1 p.2

open Classical in
/-- The short ranges: the pairs of `Pairs x` that are not `Inner`. -/
noncomputable def Strip (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (J : ℕ) : ℂ :=
  ∑ p ∈ (Pairs x).filter (fun p : ℕ × ℕ => ¬ Inner x J p.1 p.2), term X ξ γ fa ν x κ p.1 p.2

/-- The rectangle sum `∑_{D1 < d ≤ D2} ∑_{x/D1 < k ≤ 2x/D2} coef(d,k) 𝔉(𝔞dk + ν)`. -/
noncomputable def RectSum (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (D1 D2 : ℝ) : ℂ :=
  ∑ d ∈ (Icc 1 ⌊D2⌋₊).filter (fun d : ℕ => D1 < (d : ℝ)),
    ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)), term X ξ γ fa ν x κ d k

/-- The rectangles that meet the support of `coef` (`d > U`, `k > U`): `U/2 ≤ D1 < D2 ≤ 2 D1`, `D1 ≤ 2x^{4/5}`. -/
def RectOK (x D1 D2 : ℝ) : Prop :=
  x ^ (1 / 5 : ℝ) / 2 ≤ D1 ∧ D1 < D2 ∧ D2 ≤ 2 * D1 ∧ D1 ≤ 2 * x ^ (4 / 5 : ℝ)

/-- The number of parts, `J = ⌈L^{Bsep}⌉`. -/
noncomputable def Jof (x Bsep : ℝ) : ℕ := ⌈Real.log x ^ Bsep⌉₊

/-- Exact: `Sn t3 = Cells + Strip`, for every `x`, `κ`, `J`. -/
def T3Split : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (J : ℕ),
    Sn X ξ γ fa ν x (t3 x κ) = Cells X ξ γ fa ν x κ J + Strip X ξ γ fa ν x κ J

/-- Theorem thm:engine on one rectangle: `α_m = 1_{s(m) = 𝔞} μ(r(m)) 1_{r(m) > U}` on `(𝔞D1, 𝔞D2]`,
`β_k = c_U(k) R_Z(k)` on `(x/D1, 2x/D2]` (`‖β‖ ≤ L^2`), `M = 𝔞D1`, `N = x/D1`, `cX = 𝔞`. `K0` after `D`, `𝔞`. -/
def T3Rect : Prop :=
  EngineAsm.EngineBody →
  ∀ (c κ θ D : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < D → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ∀ D1 D2 : ℝ, RectOK x D1 D2 →
            ‖RectSum X ξ γ fa ν x κ D1 D2‖ ≤ C * x * Real.log x ^ (-D)

/-- Regrouping `Cells` by cells: if every `RectOK` rectangle sum is `≤ B0`, then `‖Cells‖ ≤ c1 L^{Bsep+1} B0`
for `J = ⌈L^{Bsep}⌉` (at most `c1 L^{Bsep+1}` cells meet the support; the others contribute `0`). -/
def T3Count : Prop :=
  ∀ (κ Bsep : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → 0 ≤ Bsep → 1 ≤ fa → ν ≠ 0 →
    ∃ c1 x0 : ℝ, 0 ≤ c1 ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (ξ γ : ℕ → ℂ) (B0 : ℝ), 0 ≤ B0 →
      (∀ D1 D2 : ℝ, RectOK x D1 D2 → ‖RectSum X ξ γ fa ν x κ D1 D2‖ ≤ B0) →
      ‖Cells X ξ γ fa ν x κ (Jof x Bsep)‖ ≤ c1 * Real.log x ^ (Bsep + 1) * B0

/-- The elementary short-interval bound replacing `Cof.ShiuTau3` (`τ = Nat.divisors.card`, `τ(0) = 0`). -/
def T3Tau : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ∃ C Y0 : ℝ, ∀ Y H : ℝ, Y0 ≤ Y → 0 ≤ H → H ≤ Y →
    ∑ t ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊,
        ((t.divisors.card : ℕ) : ℝ) * (((((fa : ℤ) * (t : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) ≤
      C * Real.sqrt ((H + 1) * Y) * Real.log Y ^ (15 / 2 : ℝ)

/-- The short ranges: `‖Strip‖ ≤ C x L^{-A}` for `J = ⌈L^{Bsep}⌉`, `Bsep ≥ Bsep0`, `Bsep0` depending on `A` only. -/
def T3Strip : Prop :=
  ∀ A : ℝ, 0 < A → ∃ Bsep0 : ℝ, 0 ≤ Bsep0 ∧
    ∀ (c κ θ Bsep : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa → 1 ≤ K0 →
      Bsep0 ≤ Bsep → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
            ‖Strip X ξ γ fa ν x κ (Jof x Bsep)‖ ≤ C * x * Real.log x ^ (-A)

/-- Values that pin the grid: `ρ 1 = 2`, `cellIdx 1 8 = 3` (`8 = 2^3`), `cellIdx 1 5 = 3`, `cellIdx 1 1 = 0`,
`cLo 1 5 = 4`, `cHi 1 5 = 8`; `RectOK` at `x = 32^5`: `(1, 2)` is not, `(16, 32)` is. -/
def GridPins : Prop :=
  rho 1 = 2 ∧ cellIdx 1 8 = 3 ∧ cellIdx 1 5 = 3 ∧ cellIdx 1 1 = 0 ∧ cLo 1 5 = 4 ∧ cHi 1 5 = 8 ∧
    ¬ RectOK ((32 : ℝ) ^ (5 : ℕ)) 1 2 ∧ RectOK ((32 : ℝ) ^ (5 : ℕ)) 16 32

end Cof2T3
end


-- Cof2T3Root
section
/-! Local proof: `Cof2Plan.T3Engine` from the four statements of `Cof2T3`
`T3Split`, `T3Rect`, `T3Count`, `T3Strip` (in this order). `T3Strip` is to be proved from `T3Tau`. -/

namespace Cof2T3Root

open Dirty EngineEnd Finset Cof2Plan Cof2T3

theorem t3engine (hS : T3Split) (hR : T3Rect) (hC : T3Count) (hT : T3Strip) : Cof2Plan.T3Engine := by
  intro hE c κ θ A fa hc hκ hθ hθκ hA hfa
  obtain ⟨Bsep, hBsep0, hStrip⟩ := hT A hA
  have hD : 0 < A + Bsep + 1 := by linarith
  obtain ⟨K0, hK0, Cflat0, hRect⟩ := hR hE c κ θ (A + Bsep + 1) fa hc hκ hθ hθκ hD hfa
  refine ⟨K0, hK0, max Cflat0 1, fun Cflat hCflat ν hν => ?_⟩
  have hC0 : Cflat0 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hC1 : 0 < Cflat := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hCflat)
  obtain ⟨Ch, x1, hR1⟩ := hRect Cflat hC0 ν hν
  obtain ⟨c1, x2, hc1, hC2⟩ := hC κ Bsep fa ν hκ hBsep0 hfa hν
  obtain ⟨Cs, x3, hS3⟩ := hStrip c κ θ Bsep fa K0 hc hκ hθ hθκ hfa hK0 le_rfl Cflat hC1 ν hν
  refine ⟨c1 * |Ch| + Cs, max (max x1 x2) (max x3 3), fun x hx X hXK ξ γ hB hξ hγ => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hxnn : 0 ≤ x := by linarith
  set B0 : ℝ := |Ch| * x * Real.log x ^ (-(A + Bsep + 1)) with hB0
  have hB0nn : 0 ≤ B0 := by
    have : 0 ≤ Real.log x ^ (-(A + Bsep + 1)) := Real.rpow_nonneg hL.le _
    positivity
  have hrect : ∀ D1 D2 : ℝ, RectOK x D1 D2 → ‖RectSum X ξ γ fa ν x κ D1 D2‖ ≤ B0 := by
    intro D1 D2 h
    have h1 := hR1 x hx1 X hXK ξ γ hB hξ hγ D1 D2 h
    have hp : 0 ≤ x * Real.log x ^ (-(A + Bsep + 1)) := mul_nonneg hxnn (Real.rpow_nonneg hL.le _)
    have h2 : Ch * x * Real.log x ^ (-(A + Bsep + 1)) ≤ B0 := by
      rw [hB0, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self Ch) hp
    exact le_trans h1 h2
  have hcells := hC2 x hx2 X ξ γ B0 hB0nn hrect
  have hstrip := hS3 x hx3 X hXK ξ γ hB hξ hγ
  have key : c1 * Real.log x ^ (Bsep + 1) * B0 = c1 * |Ch| * x * Real.log x ^ (-A) := by
    have hpow : Real.log x ^ (Bsep + 1) * Real.log x ^ (-(A + Bsep + 1)) = Real.log x ^ (-A) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc c1 * Real.log x ^ (Bsep + 1) * B0
        = c1 * |Ch| * x * (Real.log x ^ (Bsep + 1) * Real.log x ^ (-(A + Bsep + 1))) := by
          rw [hB0]; ring
      _ = c1 * |Ch| * x * Real.log x ^ (-A) := by rw [hpow]
  rw [hS X ξ γ fa ν x κ (Jof x Bsep)]
  calc ‖Cells X ξ γ fa ν x κ (Jof x Bsep) + Strip X ξ γ fa ν x κ (Jof x Bsep)‖
      ≤ ‖Cells X ξ γ fa ν x κ (Jof x Bsep)‖ + ‖Strip X ξ γ fa ν x κ (Jof x Bsep)‖ := norm_add_le _ _
    _ ≤ c1 * |Ch| * x * Real.log x ^ (-A) + Cs * x * Real.log x ^ (-A) := by
        rw [← key]; exact add_le_add hcells hstrip
    _ = (c1 * |Ch| + Cs) * x * Real.log x ^ (-A) := by ring

end Cof2T3Root
end


-- T3SplitProof
section
/-! Local proof of `Cof2T3.T3Split`. -/

namespace Cof2T3SplitProof

open Dirty EngineEnd Finset Cof2Plan Cof2T3

theorem t3split : T3Split := by
  intro X ξ γ fa ν x κ J
  unfold Cells Strip
  rw [Finset.sum_filter_add_sum_filter_not]
  unfold Pairs Sn
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Nat.sum_divisorsAntidiagonal (fun a b => term X ξ γ fa ν x κ a b)]
    have key : ∀ d ∈ n.divisors, term X ξ γ fa ν x κ d (n / d) =
        ((if x ^ (1 / 5 : ℝ) < (d : ℝ) then
            mu d * ArcsMS.RZ (Rough.Zc x κ) d *
              (cU (x ^ (1 / 5 : ℝ)) (n / d) * ArcsMS.RZ (Rough.Zc x κ) (n / d))
          else 0 : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
      intro d hd
      have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      unfold term coef
      rw [hdn]
      congr 1
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rfl
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    rw [Nat.mem_divisorsAntidiagonal] at hpa hpb
    exact hab (hpa.1.symm.trans hpb.1)

end Cof2T3SplitProof
end


-- T3RectA
section
/-! Helpers for the local proof of `Cof2T3.T3Rect` (n87): smooth/rough parts, the coefficient
adapter `alpha`, `beta`, and the exact identity `RectSum = EngSum`. Fresh namespace `Cof2T3RectProof`. -/

namespace Cof2T3RectProof

open Finset

/-- (S1) the smooth part divides `n`. -/
theorem sPart_dvd (Z : ℝ) (n : ℕ) : ArcsAL.sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact dvd_zero _
  · unfold ArcsAL.sPart
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- (S2) the rough part has no prime factor `≤ Z`. -/
theorem not_dvd_rPart (Z : ℝ) (n : ℕ) (hn : n ≠ 0) (p : ℕ) (hp : p.Prime) (hpZ : (p : ℝ) ≤ Z) :
    ¬ p ∣ ArcsAL.rPart Z n := by
  intro hdvd
  have hs := sPart_dvd Z n
  have hsr : ArcsAL.sPart Z n * ArcsAL.rPart Z n = n := by
    unfold ArcsAL.rPart; exact Nat.mul_div_cancel' hs
  have hpn : p ∣ n := by
    rw [← hsr]; exact Dvd.dvd.mul_left hdvd _
  have h1 : p ^ n.factorization p ∣ ArcsAL.sPart Z n := by
    unfold ArcsAL.sPart
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpZ⟩
  have h2 : p ^ (n.factorization p + 1) ∣ n := by
    have h3 := Nat.mul_dvd_mul h1 hdvd
    rw [hsr, ← pow_succ] at h3
    exact h3
  exact Nat.pow_succ_factorization_not_dvd hn hp h2

/-- (S3) a `Z`-smooth `f` times a `Z`-rough `d` has smooth part `f`. -/
theorem sPart_mul_rough (Z : ℝ) (f d : ℕ) (hf : f ≠ 0) (hd : d ≠ 0)
    (hfs : ∀ p ∈ f.primeFactors, (p : ℝ) ≤ Z) (hdr : ∀ p ∈ d.primeFactors, Z < (p : ℝ)) :
    ArcsAL.sPart Z (f * d) = f := by
  unfold ArcsAL.sPart
  have hfilter : (f * d).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) = f.primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.primeFactors_mul hf hd, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hpZ⟩
      · exact h
      · exact absurd hpZ (not_le.mpr (hdr p h))
    · intro h
      exact ⟨Or.inl h, hfs p h⟩
  rw [hfilter]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hf]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul hf hd, Finsupp.add_apply]
  have : d.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpd
    have hp' := Nat.prime_of_mem_primeFactors hp
    have := hdr p (Nat.mem_primeFactors.mpr ⟨hp', hpd, hd⟩)
    exact absurd (hfs p hp) (not_le.mpr this)
  rw [this, add_zero]

theorem cU_nonneg (U : ℝ) (k : ℕ) : 0 ≤ Cof2Plan.cU U k := by
  unfold Cof2Plan.cU
  apply Finset.sum_nonneg
  intro l _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem cU_le_log (U : ℝ) (k : ℕ) : Cof2Plan.cU U k ≤ Real.log k := by
  unfold Cof2Plan.cU
  rw [← ArithmeticFunction.vonMangoldt_sum]
  apply Finset.sum_le_sum
  intro l _
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem RZ_nonneg (Z : ℝ) (n : ℕ) : 0 ≤ ArcsMS.RZ Z n := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

theorem RZ_le_one (Z : ℝ) (n : ℕ) : ArcsMS.RZ Z n ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

/-- The engine's `α`: the right side of `ArcsAL.Adm` with `v = 0`, `M1 = 𝔞D1`, `M2 = 𝔞D2`, `g0 = 1_{𝔞}`. -/
noncomputable def alpha (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ) (m : ℤ) : ℂ :=
  if (fa : ℝ) * D1 < (m : ℝ) ∧ (m : ℝ) ≤ (fa : ℝ) * D2 then
    (m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I) *
      (if ArcsAL.sPart (Rough.Zc x κ) m.toNat = fa then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius (ArcsAL.rPart (Rough.Zc x κ) m.toNat) : ℤ) : ℂ) *
      (if x ^ (1 / 5 : ℝ) < (ArcsAL.rPart (Rough.Zc x κ) m.toNat : ℝ) then 1 else 0)
  else 0

/-- The engine's `β`: `c_U(k) R_Z(k)` on `(x/D1, 2x/D2]`. -/
noncomputable def beta (x κ D1 D2 : ℝ) (s : ℤ) : ℂ :=
  if x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * x / D2 then
    ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat : ℝ) : ℂ)
  else 0

open Classical in
/-- The summand of `EngSum` at the tuple `a`, with the weight `sig ξ (aval a)` multiplied in. -/
noncomputable def Gf (X : Dirty.Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ)
    (a : EngineEnd.Tup X) (m kk : ℤ) : ℂ :=
  EngineEnd.sig ξ (EngineEnd.aval a) *
    (if ((EngineEnd.aval a : ℕ) : ℤ) ∣ m * kk + ν then
      γ ((m * kk + ν) / ((EngineEnd.aval a : ℕ) : ℤ)).toNat * alpha x κ fa D1 D2 m * beta x κ D1 D2 kk
    else 0)

theorem Gf_alpha_zero (X : Dirty.Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ)
    (a : EngineEnd.Tup X) (m kk : ℤ) (h : alpha x κ fa D1 D2 m = 0) :
    Gf X ξ γ ν x κ fa D1 D2 a m kk = 0 := by
  unfold Gf; rw [h]; simp

theorem Gf_beta_zero (X : Dirty.Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ)
    (a : EngineEnd.Tup X) (m kk : ℤ) (h : beta x κ D1 D2 kk = 0) :
    Gf X ξ γ ν x κ fa D1 D2 a m kk = 0 := by
  unfold Gf; rw [h]; simp

theorem beta_supp {x κ D1 D2 : ℝ} {s : ℤ} (h : beta x κ D1 D2 s ≠ 0) :
    x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * x / D2 := by
  unfold beta at h
  by_contra hc
  exact h (if_neg hc)

theorem beta_rough {x κ D1 D2 : ℝ} {s : ℤ} (h : beta x κ D1 D2 s ≠ 0) :
    ∀ q ∈ s.toNat.primeFactors, Rough.Zc x κ < (q : ℝ) := by
  by_contra hc
  apply h
  unfold beta
  have h0 : ArcsMS.RZ (Rough.Zc x κ) s.toNat = 0 := by unfold ArcsMS.RZ; rw [if_neg hc]
  rw [h0]; simp

theorem alpha_supp {x κ : ℝ} {fa : ℕ} {D1 D2 : ℝ} {m : ℤ} (h : alpha x κ fa D1 D2 m ≠ 0) :
    ((fa : ℝ) * D1 < (m : ℝ) ∧ (m : ℝ) ≤ (fa : ℝ) * D2) ∧ ArcsAL.sPart (Rough.Zc x κ) m.toNat = fa := by
  unfold alpha at h
  by_cases h1 : (fa : ℝ) * D1 < (m : ℝ) ∧ (m : ℝ) ≤ (fa : ℝ) * D2
  · refine ⟨h1, ?_⟩
    by_contra h2
    rw [if_pos h1, if_neg h2] at h
    apply h; ring
  · exact absurd (if_neg h1) h

end Cof2T3RectProof
end


-- T3RectB
section
/-! The exact identity `RectSum = EngSum` for the T3Rect adapter (n87). -/

namespace Cof2T3RectProof

open Finset

/-- Pointwise: the `(d, k)` term of `RectSum` at the tuple `a` equals the engine summand at `(𝔞d, k)`. -/
theorem pt (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ D1 D2 : ℝ) (a : EngineEnd.Tup X) (d k : ℕ)
    (hfa : 1 ≤ fa) (hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ)
    (hd1 : 1 ≤ d) (hdD : D1 < (d : ℝ) ∧ (d : ℝ) ≤ D2) (hkD : x / D1 < (k : ℝ) ∧ (k : ℝ) ≤ 2 * x / D2)
    (hq : 0 ≤ (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν) :
    ((Cof2T3.coef x κ d k : ℝ) : ℂ) *
      (if TypeI.av a ∣ ((fa : ℤ) * ((d * k : ℕ) : ℤ) + ν).toNat then
        EngineEnd.sig ξ (TypeI.av a) * γ (((fa : ℤ) * ((d * k : ℕ) : ℤ) + ν).toNat / TypeI.av a) else 0) =
      Gf X ξ γ ν x κ fa D1 D2 a ((fa : ℤ) * (d : ℤ)) (k : ℤ) := by
  have hfa0 : fa ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  have hfapos : (0 : ℝ) < fa := by exact_mod_cast Nat.pos_of_ne_zero hfa0
  have hfd : ((fa : ℤ) * (d : ℤ)).toNat = fa * d := by
    rw [show ((fa : ℤ) * (d : ℤ)) = ((fa * d : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hcond : (fa : ℝ) * D1 < (((fa : ℤ) * (d : ℤ) : ℤ) : ℝ) ∧
      (((fa : ℤ) * (d : ℤ) : ℤ) : ℝ) ≤ (fa : ℝ) * D2 := by
    push_cast
    exact ⟨mul_lt_mul_of_pos_left hdD.1 hfapos, mul_le_mul_of_nonneg_left hdD.2 hfapos.le⟩
  have hbeta : beta x κ D1 D2 (k : ℤ) =
      ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) k * ArcsMS.RZ (Rough.Zc x κ) k : ℝ) : ℂ) := by
    unfold beta
    rw [if_pos (by push_cast; exact hkD), Int.toNat_natCast]
  have halpha : alpha x κ fa D1 D2 ((fa : ℤ) * (d : ℤ)) =
      (if ArcsAL.sPart (Rough.Zc x κ) (fa * d) = fa then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius (ArcsAL.rPart (Rough.Zc x κ) (fa * d)) : ℤ) : ℂ) *
        (if x ^ (1 / 5 : ℝ) < (ArcsAL.rPart (Rough.Zc x κ) (fa * d) : ℝ) then 1 else 0) := by
    unfold alpha
    rw [if_pos hcond, hfd, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, one_mul]
  unfold Gf
  rw [show ((fa : ℤ) * (d : ℤ)) * (k : ℤ) + ν = (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν by push_cast; ring]
  rw [hbeta, halpha]
  generalize (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν = Q at hq ⊢
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, Q = (N : ℤ) := ⟨Q.toNat, (Int.toNat_of_nonneg hq).symm⟩
  rw [Int.toNat_natCast]
  have hav : TypeI.av a = EngineEnd.aval a := rfl
  rw [hav]
  unfold Cof2T3.coef
  by_cases hs : ArcsAL.sPart (Rough.Zc x κ) (fa * d) = fa
  · have hrp : ArcsAL.rPart (Rough.Zc x κ) (fa * d) = d := by
      unfold ArcsAL.rPart; rw [hs]; exact Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hfa0)
    have hrough : ∀ p ∈ d.primeFactors, Rough.Zc x κ < (p : ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      by_contra hle
      have h1 := not_dvd_rPart (Rough.Zc x κ) (fa * d) (Nat.mul_ne_zero hfa0 hd0) p hpp (not_lt.mp hle)
      rw [hrp] at h1
      exact h1 (Nat.dvd_of_mem_primeFactors hp)
    have hRZ : ArcsMS.RZ (Rough.Zc x κ) d = 1 := by unfold ArcsMS.RZ; rw [if_pos hrough]
    rw [if_pos hs, hrp, hRZ]
    unfold Cof2Plan.mu
    by_cases hdiv : EngineEnd.aval a ∣ N
    · rw [if_pos hdiv, if_pos (Int.natCast_dvd_natCast.mpr hdiv), ← Int.natCast_div, Int.toNat_natCast]
      split_ifs <;> push_cast <;> ring
    · rw [if_neg hdiv, if_neg (fun h' => hdiv (Int.natCast_dvd_natCast.mp h'))]
      ring
  · have hRZ : ArcsMS.RZ (Rough.Zc x κ) d = 0 := by
      unfold ArcsMS.RZ
      rw [if_neg]
      intro hrough
      exact hs (sPart_mul_rough (Rough.Zc x κ) fa d hfa0 hd0 hsm hrough)
    rw [if_neg hs, hRZ]
    simp

/-- The reindexing `m = 𝔞d`, `kk = k` at a fixed tuple `a`. -/
theorem bij_step (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ D1 D2 : ℝ) (a : EngineEnd.Tup X)
    (hfa : 1 ≤ fa) (hx : 0 ≤ x) (hD1 : 0 < D1) (hD12 : D1 < D2) (hD2 : D2 ≤ 2 * D1) :
    ∑ d ∈ (Icc 1 ⌊D2⌋₊).filter (fun d : ℕ => D1 < (d : ℝ)),
      ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)),
        Gf X ξ γ ν x κ fa D1 D2 a ((fa : ℤ) * (d : ℤ)) (k : ℤ) =
    ∑ m ∈ Icc (1 : ℤ) ⌊2 * ((fa : ℝ) * D1)⌋, ∑ kk ∈ Icc (1 : ℤ) ⌊2 * (x / D1)⌋,
        Gf X ξ γ ν x κ fa D1 D2 a m kk := by
  have hfa0 : fa ≠ 0 := by omega
  have hfapos : (0 : ℝ) < fa := by exact_mod_cast Nat.pos_of_ne_zero hfa0
  have hD2pos : 0 < D2 := lt_trans hD1 hD12
  have inner : ∀ m : ℤ,
      ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)),
        Gf X ξ γ ν x κ fa D1 D2 a m (k : ℤ) =
      ∑ kk ∈ Icc (1 : ℤ) ⌊2 * (x / D1)⌋, Gf X ξ γ ν x κ fa D1 D2 a m kk := by
    intro m
    apply Finset.sum_bij_ne_zero (fun (k : ℕ) _ _ => (k : ℤ))
    · intro k hk _
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      refine ⟨by exact_mod_cast hk.1.1, ?_⟩
      apply Int.le_floor.mpr
      have h1 : (k : ℝ) ≤ 2 * x / D2 :=
        le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (by positivity))
      have h2 : 2 * x / D2 ≤ 2 * (x / D1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hD1 hD12.le
      push_cast
      linarith
    · intro k1 _ _ k2 _ _ h
      exact_mod_cast h
    · intro kk _ hne
      have hb : beta x κ D1 D2 kk ≠ 0 := fun h0 => hne (Gf_beta_zero X ξ γ ν x κ fa D1 D2 a m kk h0)
      obtain ⟨h1, h2⟩ := beta_supp hb
      have hxD : 0 ≤ x / D1 := div_nonneg hx hD1.le
      have hkpos : (0 : ℤ) < kk := by
        have : (0 : ℝ) < (kk : ℝ) := lt_of_le_of_lt hxD h1
        exact_mod_cast this
      have hc : ((kk.toNat : ℕ) : ℝ) = (kk : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hkpos.le]
      refine ⟨kk.toNat, ?_, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, by rw [hc]; exact h1⟩
        apply Nat.le_floor
        rw [hc]; exact h2
      · rw [Int.toNat_of_nonneg hkpos.le]; exact hne
      · exact Int.toNat_of_nonneg hkpos.le
    · intro k _ _; rfl
  refine (Finset.sum_congr rfl (fun d _ => inner _)).trans ?_
  apply Finset.sum_bij_ne_zero (fun (d : ℕ) _ _ => (fa : ℤ) * (d : ℤ))
  · intro d hd _
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_Icc]
    constructor
    · have h1 : (1 : ℤ) ≤ (fa : ℤ) := by exact_mod_cast hfa
      have h2 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd.1.1
      nlinarith
    · apply Int.le_floor.mpr
      have h1 : (d : ℝ) ≤ D2 := le_trans (by exact_mod_cast hd.1.2) (Nat.floor_le hD2pos.le)
      push_cast
      nlinarith
  · intro d1 _ _ d2 _ _ h
    have := mul_left_cancel₀ (show (fa : ℤ) ≠ 0 by exact_mod_cast hfa0) h
    exact_mod_cast this
  · intro m _ hne
    obtain ⟨kk, _, hkk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have ha : alpha x κ fa D1 D2 m ≠ 0 := fun h0 => hkk (Gf_alpha_zero X ξ γ ν x κ fa D1 D2 a m kk h0)
    obtain ⟨⟨h1, h2⟩, hs⟩ := alpha_supp ha
    have hmpos : (0 : ℤ) < m := by
      have : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) h1
      exact_mod_cast this
    have hnm : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hmpos.le
    have hn0 : m.toNat ≠ 0 := by omega
    have hdvd := sPart_dvd (Rough.Zc x κ) m.toNat
    rw [hs] at hdvd
    obtain ⟨d, hd⟩ := hdvd
    have hmd : (fa : ℤ) * (d : ℤ) = m := by rw [← hnm, hd]; push_cast; ring
    refine ⟨d, ?_, ?_, hmd⟩
    · have hmr : (m : ℝ) = (fa : ℝ) * (d : ℝ) := by
        rw [← hmd]; push_cast; ring
      rw [hmr] at h1 h2
      have hdD1 : D1 < (d : ℝ) := lt_of_mul_lt_mul_left h1 hfapos.le
      have hdD2 : (d : ℝ) ≤ D2 := le_of_mul_le_mul_left h2 hfapos
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, Nat.le_floor hdD2⟩, hdD1⟩
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero] at hd; exact absurd hd hn0
      · exact h0
    · rw [hmd]; exact hne
  · intro d _ _; rfl

/-- `RectSum = EngSum` with `M = 𝔞D1`, `N = x/D1`, `γ' = γ ∘ toNat`, `α = alpha`, `β = beta`. -/
theorem rect_eq (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ D1 D2 : ℝ)
    (hfa : 1 ≤ fa) (hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ)
    (hx : 0 ≤ x) (hν : -(ν : ℝ) ≤ x) (hD1 : 0 < D1) (hD12 : D1 < D2) (hD2 : D2 ≤ 2 * D1) :
    Cof2T3.RectSum X ξ γ fa ν x κ D1 D2 =
      EngineAsm.EngSum X ν ((fa : ℝ) * D1) (x / D1) (fun h => γ h.toNat) ξ (alpha x κ fa D1 D2)
        (beta x κ D1 D2) := by
  have hD2pos : 0 < D2 := lt_trans hD1 hD12
  have e1 : Cof2T3.RectSum X ξ γ fa ν x κ D1 D2 =
      ∑ d ∈ (Icc 1 ⌊D2⌋₊).filter (fun d : ℕ => D1 < (d : ℝ)),
        ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)),
          ∑ a : EngineEnd.Tup X, Gf X ξ γ ν x κ fa D1 D2 a ((fa : ℤ) * (d : ℤ)) (k : ℤ) := by
    unfold Cof2T3.RectSum
    refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun k hk => ?_))
    unfold Cof2T3.term TypeI.Fb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mem_filter, Finset.mem_Icc] at hd hk
    have hdD : D1 < (d : ℝ) ∧ (d : ℝ) ≤ D2 :=
      ⟨hd.2, le_trans (by exact_mod_cast hd.1.2) (Nat.floor_le hD2pos.le)⟩
    have hkD : x / D1 < (k : ℝ) ∧ (k : ℝ) ≤ 2 * x / D2 :=
      ⟨hk.2, le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (by positivity))⟩
    have hq : 0 ≤ (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν := by
      have hk1 : x < (k : ℝ) * D1 := (div_lt_iff₀ hD1).mp hkD.1
      have hdk : x < (d : ℝ) * (k : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hfad : (d : ℝ) * (k : ℝ) ≤ (fa : ℝ) * ((d : ℝ) * (k : ℝ)) := by
        have h1 : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
        have h2 : (0 : ℝ) ≤ (d : ℝ) * (k : ℝ) := by positivity
        nlinarith
      have h3 : (0 : ℝ) ≤ (fa : ℝ) * ((d : ℝ) * (k : ℝ)) + (ν : ℝ) := by linarith
      exact_mod_cast h3
    exact pt X ξ γ fa ν x κ D1 D2 a d k hfa hsm hd.1.1 hdD hkD hq
  rw [e1]
  unfold EngineAsm.EngSum
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [bij_step X ξ γ fa ν x κ D1 D2 a hfa hx hD1 hD12 hD2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  rfl

end Cof2T3RectProof
end


-- T3RectProof
section
/-! Local proof of `Cof2T3.T3Rect` (n87): `EngineBody` at `(C, D, cX) = (2, D, 𝔞)`
with `M = 𝔞D1`, `N = x/D1`, `γ' = γ ∘ toNat`, `α = alpha` (Adm with `v = 0`, `g0 = 1_{𝔞}`), `β = beta`,
`x0 = max (max xe 2^30) (max |ν| (exp (max 1 (log 𝔞))^(1/(1-κ))))`, and `RectSum = EngSum` (`rect_eq`). -/

namespace Cof2T3RectProof

open Finset

theorem t3rect : Cof2T3.T3Rect := by
  intro hE c κ θ D fa hc hκ hθ hθκ hD hfa
  have hκ1 : κ < 1 := by linarith
  have hfaR : (0 : ℝ) < (fa : ℝ) := by exact_mod_cast (show 0 < fa by omega)
  obtain ⟨K0, hK0, Cflat0, hE2⟩ := hE c κ θ 2 D (fa : ℝ) hc hκ hθ hθκ (by norm_num) hD hfaR
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨Ch, xe, hE3⟩ := hE2 Cflat hCflat ν hν
  refine ⟨Ch, max (max xe ((2 : ℝ) ^ (30 : ℕ)))
    (max |(ν : ℝ)| (Real.exp (max 1 (Real.log fa) ^ (1 / (1 - κ))))), ?_⟩
  intro x hx X hXK ξ γ hB hξ hγ D1 D2 hR
  have hxe : xe ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx30 : (2 : ℝ) ^ (30 : ℕ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxν : |(ν : ℝ)| ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxs : Real.exp (max 1 (Real.log fa) ^ (1 / (1 - κ))) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  unfold Cof2Plan.BandHyp at hB
  unfold Cof2T3.RectOK at hR
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx30
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx30
  have hx4 : (4 : ℝ) ≤ x := le_trans (by norm_num) hx30
  have h30 : (2 : ℝ) ≤ x ^ (1 / 30 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hx30 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have h56 : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 5 : ℝ) / 2 := by
    have hsplit : x ^ (1 / 5 : ℝ) = x ^ (1 / 6 : ℝ) * x ^ (1 / 30 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    rw [hsplit]
    have : 0 ≤ x ^ (1 / 6 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hU1 : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hD1pos : 0 < D1 := by linarith
  have hD2pos : 0 < D2 := by linarith
  have h45 : x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ := by
    intro p hp
    have hpfa : p ≤ fa := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hT0pos : (0 : ℝ) < max 1 (Real.log fa) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hlogx : max 1 (Real.log fa) ^ (1 / (1 - κ)) ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hxs
      rwa [Real.log_exp] at h
    have h1 : max 1 (Real.log fa) ≤ Real.log x ^ (1 - κ) := by
      have h2 : (max 1 (Real.log fa) ^ (1 / (1 - κ))) ^ (1 - κ) ≤ Real.log x ^ (1 - κ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hT0pos.le _) hlogx (by linarith)
      rwa [← Real.rpow_mul hT0pos.le, one_div_mul_cancel (sub_pos.mpr hκ1).ne', Real.rpow_one] at h2
    have h3 : Real.log fa ≤ Real.log x ^ (1 - κ) := le_trans (le_max_right _ _) h1
    calc (p : ℝ) ≤ fa := by exact_mod_cast hpfa
      _ = Real.exp (Real.log fa) := (Real.exp_log hfaR).symm
      _ ≤ Real.exp (Real.log x ^ (1 - κ)) := Real.exp_le_exp.mpr h3
      _ = Rough.Zc x κ := rfl
  have hνx : -(ν : ℝ) ≤ x := le_trans (neg_le_abs _) hxν
  rw [rect_eq X ξ γ fa ν x κ D1 D2 hfa hsm hxpos.le hνx hD1pos hR2 hR3]
  have hM : x ^ (1 / 6 : ℝ) ≤ (fa : ℝ) * D1 := by
    have h1 : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    nlinarith
  have hN : x ^ (1 / 6 : ℝ) ≤ x / D1 := by
    have h1 : x ^ (1 / 5 : ℝ) / 2 ≤ x / D1 := by
      rw [le_div_iff₀ hD1pos]
      have h2 : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hxpos.le _
      nlinarith
    linarith
  have hMN : (fa : ℝ) * D1 * (x / D1) ≤ (fa : ℝ) * x := by
    rw [show (fa : ℝ) * D1 * (x / D1) = (fa : ℝ) * x by field_simp]
  have hγ' : ∀ h : ℤ, ‖(fun h : ℤ => γ h.toNat) h‖ ≤ 1 := fun h => hγ _
  have hAdm : ArcsAL.Adm x κ ((fa : ℝ) * D1) (alpha x κ fa D1 D2) := by
    refine ⟨0, (fa : ℝ) * D1, (fa : ℝ) * D2, fun s => if s = fa then 1 else 0,
      by rw [abs_zero]; exact hxpos.le, le_rfl, mul_le_mul_of_nonneg_left hR2.le hfaR.le,
      by nlinarith, ?_, fun m => rfl⟩
    intro n
    show ‖(if n = fa then (1 : ℂ) else 0)‖ ≤ 1
    split_ifs <;> simp
  have hβs : ∀ s : ℤ, beta x κ D1 D2 s ≠ 0 → x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * (x / D1) ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s := by
    intro s hs
    obtain ⟨h1, h2⟩ := beta_supp hs
    have hr := beta_rough hs
    have hspos : (0 : ℤ) < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg hxpos.le hD1pos.le) h1
      exact_mod_cast this
    refine ⟨h1, ?_, ?_⟩
    · have h3 : 2 * x / D2 ≤ 2 * (x / D1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hD1pos hR2.le
      linarith
    · intro p hp hpZ hdvd
      have hdvd' : p ∣ s.toNat := by
        have h4 : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hspos.le
        rw [← h4] at hdvd
        exact Int.natCast_dvd_natCast.mp hdvd
      have hmem : p ∈ s.toNat.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd', by omega⟩
      have h5 : Rough.Zc x κ < (p : ℝ) := hr p hmem
      exact absurd hpZ (not_le.mpr h5)
  have hlogx2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity) hx30
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hβb : ∀ s : ℤ, ‖beta x κ D1 D2 s‖ ≤ Real.log x ^ (2 : ℝ) := by
    intro s
    by_cases hs : beta x κ D1 D2 s = 0
    · rw [hs, norm_zero]; exact Real.rpow_nonneg (by linarith) _
    obtain ⟨h1, h2⟩ := beta_supp hs
    have hspos : (0 : ℤ) < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg hxpos.le hD1pos.le) h1
      exact_mod_cast this
    have hc : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hspos.le]
    have hval : beta x κ D1 D2 s =
        ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat : ℝ) : ℂ) := by
      unfold beta; rw [if_pos ⟨h1, h2⟩]
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    have hc0 := cU_nonneg (x ^ (1 / 5 : ℝ)) s.toNat
    have hr0 := RZ_nonneg (Rough.Zc x κ) s.toNat
    have hr1 := RZ_le_one (Rough.Zc x κ) s.toNat
    rw [abs_of_nonneg (mul_nonneg hc0 hr0)]
    have hcl := cU_le_log (x ^ (1 / 5 : ℝ)) s.toNat
    have hks : ((s.toNat : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [hc]
      have h3 : 2 * x / D2 ≤ 4 * x := by
        rw [div_le_iff₀ hD2pos]
        have h7 : (1 : ℝ) / 2 ≤ D2 := by linarith
        have h8 : 4 * x * (1 / 2) ≤ 4 * x * D2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        linarith
      have h9 : 4 * x ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx4 hxpos.le
      linarith
    have hpos : (0 : ℝ) < ((s.toNat : ℕ) : ℝ) := by rw [hc]; exact_mod_cast hspos
    have hlog : Real.log ((s.toNat : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
      have h4 := Real.log_le_log hpos hks
      rw [Real.log_pow] at h4
      rw [Real.rpow_two]
      push_cast at h4
      have h6 : 2 * Real.log x ≤ Real.log x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlogx2 (by linarith)
      linarith
    calc Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat
        ≤ Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * 1 := mul_le_mul_of_nonneg_left hr1 hc0
      _ = Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat := mul_one _
      _ ≤ Real.log ((s.toNat : ℕ) : ℝ) := hcl
      _ ≤ Real.log x ^ (2 : ℝ) := hlog
  exact hE3 x hxe X hXK ((fa : ℝ) * D1) (x / D1) (fun h => γ h.toNat) ξ (alpha x κ fa D1 D2)
    (beta x κ D1 D2) hB1 hB2 hB3 hB4 hM hN hMN hγ' hξ hAdm hβs hβb

end Cof2T3RectProof
end


-- T3CountProof
section
/-! Local proof of `Cof2T3.T3Count` (n90), following the written proof n96
(here `c1 = 12`, `x0 = exp 1`). Fresh namespace; no frozen definition is restated. -/

namespace Cof2T3CountProof

open Dirty EngineEnd Finset Cof2Plan Cof2T3

lemma rho_gt_one {J : ℕ} (hJ : 1 ≤ J) : 1 < rho J := by
  unfold rho
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have : (0:ℝ) < 1 / (J:ℝ) := by positivity
  linarith

lemma rho_le_two {J : ℕ} (hJ : 1 ≤ J) : rho J ≤ 2 := by
  unfold rho
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have : 1 / (J:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hJ'
  linarith

lemma cU_zero {U : ℝ} {k : ℕ} (hk : (k:ℝ) ≤ U) : cU U k = 0 := by
  unfold cU
  apply Finset.sum_eq_zero
  intro l hl
  have hlk : l ≤ k := Nat.divisor_le hl
  have : (l:ℝ) ≤ U := le_trans (by exact_mod_cast hlk) hk
  simp [not_lt.mpr this]

lemma term_zero_d {X : Data} {ξ γ : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {x κ : ℝ} {d k : ℕ}
    (h : (d:ℝ) ≤ x ^ (1/5:ℝ)) : term X ξ γ fa ν x κ d k = 0 := by
  unfold term coef
  rw [if_neg (not_lt.mpr h)]
  simp

lemma term_zero_k {X : Data} {ξ γ : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {x κ : ℝ} {d k : ℕ}
    (h : (k:ℝ) ≤ x ^ (1/5:ℝ)) : term X ξ γ fa ν x κ d k = 0 := by
  unfold term coef
  rw [cU_zero h]
  simp

lemma mem_Pairs {x : ℝ} (hx : 0 ≤ x) (d k : ℕ) :
    (d, k) ∈ Pairs x ↔ x < ((d * k : ℕ) : ℝ) ∧ ((d * k : ℕ) : ℝ) ≤ 2 * x := by
  simp only [Pairs, Finset.mem_biUnion, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, h3, _⟩
    subst h3
    exact ⟨(Nat.floor_lt hx).mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨d * k, ⟨(Nat.floor_lt hx).mpr h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩, rfl, ?_⟩
    intro h0
    rw [h0] at h1
    simp at h1
    linarith

/-- The cell property `ρ^{i-1} < d ≤ ρ^i`, `i = cellIdx J d`, for every `d ≥ 1` (also `d = 1`, `i = 0`). -/
lemma cell_mem {J d : ℕ} (hJ : 1 ≤ J) (hd : 1 ≤ d) : cLo J d < (d:ℝ) ∧ (d:ℝ) ≤ cHi J d := by
  have hρ1 := rho_gt_one hJ
  have hρ0 : 0 < rho J := by linarith
  have hlρ : 0 < Real.log (rho J) := Real.log_pos hρ1
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hq0 : 0 ≤ Real.log d / Real.log (rho J) := div_nonneg hld hlρ.le
  have hqe : Real.log d = Real.log d / Real.log (rho J) * Real.log (rho J) := by
    rw [div_mul_cancel₀ _ hlρ.ne']
  have h1 : Real.log d / Real.log (rho J) ≤ (cellIdx J d : ℝ) := Nat.le_ceil _
  have h2 : (cellIdx J d : ℝ) < Real.log d / Real.log (rho J) + 1 := Nat.ceil_lt_add_one hq0
  constructor
  · unfold cLo
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hρ0 _) hd0, Real.log_rpow hρ0, hqe]
    exact mul_lt_mul_of_pos_right (by linarith) hlρ
  · unfold cHi
    rw [← Real.log_le_log_iff hd0 (Real.rpow_pos_of_pos hρ0 _), Real.log_rpow hρ0, hqe]
    exact mul_le_mul_of_nonneg_right h1 hlρ.le

/-- Conversely, `ρ^{i-1} < d ≤ ρ^i` gives `cellIdx J d = i`. -/
lemma cellIdx_eq {J d i : ℕ} (hJ : 1 ≤ J) (hd : 1 ≤ d)
    (h1 : rho J ^ ((i:ℝ) - 1) < (d:ℝ)) (h2 : (d:ℝ) ≤ rho J ^ (i:ℝ)) : cellIdx J d = i := by
  have hρ1 := rho_gt_one hJ
  have hρ0 : 0 < rho J := by linarith
  have hlρ : 0 < Real.log (rho J) := Real.log_pos hρ1
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hρ0 _) hd0, Real.log_rpow hρ0] at h1
  rw [← Real.log_le_log_iff hd0 (Real.rpow_pos_of_pos hρ0 _), Real.log_rpow hρ0] at h2
  have hq1 : (i:ℝ) - 1 < Real.log d / Real.log (rho J) := by rw [lt_div_iff₀ hlρ]; exact h1
  have hq2 : Real.log d / Real.log (rho J) ≤ (i:ℝ) := by rw [div_le_iff₀ hlρ]; exact h2
  unfold cellIdx
  apply le_antisymm
  · exact Nat.ceil_le.mpr hq2
  · have h3 : (i:ℝ) - 1 < (⌈Real.log d / Real.log (rho J)⌉₊ : ℝ) := lt_of_lt_of_le hq1 (Nat.le_ceil _)
    have h4 : (i:ℝ) < (⌈Real.log d / Real.log (rho J)⌉₊ : ℝ) + 1 := by linarith
    have h5 : i < ⌈Real.log d / Real.log (rho J)⌉₊ + 1 := by exact_mod_cast h4
    omega

lemma hi_eq {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) : rho J ^ (i:ℝ) = rho J * rho J ^ ((i:ℝ) - 1) := by
  have hρ0 : 0 < rho J := by linarith [rho_gt_one hJ]
  rw [Real.rpow_sub_one hρ0.ne']
  field_simp

open Classical in
/-- The pairs of `Cells` in cell `i` are exactly the pairs of the rectangle sum at `(ρ^{i-1}, ρ^i)`. -/
lemma row_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) {x : ℝ} (hx : 0 ≤ x) (κ : ℝ) {J : ℕ}
    (hJ : 1 ≤ J) (i : ℕ) :
    ∑ p ∈ ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i), term X ξ γ fa ν x κ p.1 p.2 =
      RectSum X ξ γ fa ν x κ (rho J ^ ((i:ℝ) - 1)) (rho J ^ (i:ℝ)) := by
  have hρ0 : 0 < rho J := by linarith [rho_gt_one hJ]
  have ha0 : 0 < rho J ^ ((i:ℝ) - 1) := Real.rpow_pos_of_pos hρ0 _
  have hb0 : 0 < rho J ^ (i:ℝ) := Real.rpow_pos_of_pos hρ0 _
  have hset : ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i) =
      ((Icc 1 ⌊rho J ^ (i:ℝ)⌋₊).filter (fun d : ℕ => rho J ^ ((i:ℝ) - 1) < (d : ℝ))) ×ˢ
        ((Icc 1 ⌊2 * x / rho J ^ (i:ℝ)⌋₊).filter
          (fun k : ℕ => x / rho J ^ ((i:ℝ) - 1) < (k : ℝ))) := by
    ext ⟨d, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_Pairs hx]
    constructor
    · rintro ⟨⟨⟨hP1, _⟩, hI⟩, hc⟩
      have hdk : d * k ≠ 0 := by
        intro h0; rw [h0] at hP1; simp at hP1; linarith
      have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hdk)
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hdk)
      obtain ⟨hlo, hhi⟩ := cell_mem hJ hd
      unfold cLo at hlo
      unfold cHi at hhi
      unfold Cof2T3.Inner cLo cHi at hI
      rw [hc] at hlo hhi hI
      exact ⟨⟨⟨hd, Nat.le_floor hhi⟩, hlo⟩, ⟨⟨hk, Nat.le_floor hI.2⟩, hI.1⟩⟩
    · rintro ⟨⟨⟨hd1, hd2⟩, had⟩, ⟨⟨hk1, hk2⟩, hak⟩⟩
      have hdb : (d:ℝ) ≤ rho J ^ (i:ℝ) := le_trans (Nat.cast_le.mpr hd2) (Nat.floor_le hb0.le)
      have hkb : (k:ℝ) ≤ 2 * x / rho J ^ (i:ℝ) :=
        le_trans (Nat.cast_le.mpr hk2) (Nat.floor_le (by positivity))
      have hc : cellIdx J d = i := cellIdx_eq hJ hd1 had hdb
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
      have hd0 : (0:ℝ) ≤ d := by positivity
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hc⟩
      · rw [Nat.cast_mul]
        have h1 : x < k * rho J ^ ((i:ℝ) - 1) := (div_lt_iff₀ ha0).mp hak
        have h2 : (k:ℝ) * rho J ^ ((i:ℝ) - 1) < k * d := mul_lt_mul_of_pos_left had hk0
        linarith
      · rw [Nat.cast_mul]
        have h1 : (k:ℝ) * rho J ^ (i:ℝ) ≤ 2 * x := (le_div_iff₀ hb0).mp hkb
        have h2 : (d:ℝ) * k ≤ rho J ^ (i:ℝ) * k := mul_le_mul_of_nonneg_right hdb hk0.le
        linarith
      · unfold Cof2T3.Inner cLo cHi
        rw [hc]
        exact ⟨hak, hkb⟩
  rw [hset, Finset.sum_product]
  rfl

/-- A nonzero term of `Pairs x` makes the rectangle of its cell `RectOK`. -/
lemma rectOK_of {X : Data} {ξ γ : ℕ → ℂ} {fa : ℕ} {ν : ℤ} {x κ : ℝ} {J d k : ℕ} (hx : 1 ≤ x)
    (hJ : 1 ≤ J) (hP : (d, k) ∈ Pairs x) (hne : term X ξ γ fa ν x κ d k ≠ 0) :
    RectOK x (cLo J d) (cHi J d) := by
  have hx0 : 0 < x := by linarith
  have hU1 : 1 ≤ x ^ (1/5:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hU0 : 0 < x ^ (1/5:ℝ) := by linarith
  have hUx : x ^ (1/5:ℝ) * x ^ (4/5:ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
  have hdU : x ^ (1/5:ℝ) < d := by
    by_contra h; exact hne (term_zero_d (not_lt.mp h))
  have hkU : x ^ (1/5:ℝ) < k := by
    by_contra h; exact hne (term_zero_k (not_lt.mp h))
  rw [mem_Pairs hx0.le] at hP
  have hd : 1 ≤ d := by
    have : (1:ℝ) < d := lt_of_le_of_lt hU1 hdU
    exact_mod_cast this.le
  obtain ⟨hlo, hhi⟩ := cell_mem hJ hd
  have hρ1 := rho_gt_one hJ
  have hρ2 := rho_le_two hJ
  have hρ0 : 0 < rho J := by linarith
  have hlo0 : 0 < cLo J d := Real.rpow_pos_of_pos hρ0 _
  have hrel : cHi J d = rho J * cLo J d := by unfold cHi cLo; exact hi_eq hJ _
  have hle2 : rho J * cLo J d ≤ 2 * cLo J d := mul_le_mul_of_nonneg_right hρ2 hlo0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrel] at hhi; linarith
  · rw [hrel]; exact lt_mul_of_one_lt_left hlo0 hρ1
  · rw [hrel]; exact hle2
  · have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    have h1 : (d:ℝ) * x ^ (1/5:ℝ) < d * k := mul_lt_mul_of_pos_left hkU hd0
    have h2 : (d:ℝ) * k ≤ 2 * x := by rw [← Nat.cast_mul]; exact hP.2
    have h3 : cLo J d * x ^ (1/5:ℝ) < 2 * x ^ (4/5:ℝ) * x ^ (1/5:ℝ) := by
      calc cLo J d * x ^ (1/5:ℝ) < d * x ^ (1/5:ℝ) := mul_lt_mul_of_pos_right hlo hU0
        _ < d * k := h1
        _ ≤ 2 * x := h2
        _ = 2 * x ^ (4/5:ℝ) * x ^ (1/5:ℝ) := by linear_combination (-2) * hUx
    exact (lt_of_mul_lt_mul_right h3 hU0.le).le

/-- The count: with `J = ⌈L^B⌉`, `N = ⌈log(2x)/log ρ⌉`, `N + 1 ≤ 12 L^{B+1}`. -/
lemma count_bound {x B : ℝ} (hx : 2 ≤ x) (hL : 1 ≤ Real.log x) (hB : 0 ≤ B) :
    1 ≤ Jof x B ∧
      ((⌈Real.log (2 * x) / Real.log (rho (Jof x B))⌉₊ : ℕ) : ℝ) + 1 ≤ 12 * Real.log x ^ (B + 1) := by
  have hL0 : 0 < Real.log x := by linarith
  have hP1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL hB
  have hJ1 : Real.log x ^ B ≤ (Jof x B : ℝ) := Nat.le_ceil _
  have hJ2 : (Jof x B : ℝ) < Real.log x ^ B + 1 := Nat.ceil_lt_add_one (by linarith)
  have hJ : 1 ≤ Jof x B := by
    have : (1:ℝ) ≤ Jof x B := le_trans hP1 hJ1
    exact_mod_cast this
  refine ⟨hJ, ?_⟩
  have hj1 : (1:ℝ) ≤ Jof x B := le_trans hP1 hJ1
  have hj0 : (0:ℝ) < Jof x B := by linarith
  have hρ1 := rho_gt_one hJ
  have hρ0 : 0 < rho (Jof x B) := by linarith
  have hlρ : 1 / (2 * (Jof x B : ℝ)) ≤ Real.log (rho (Jof x B)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hρ0
    have hjne : (Jof x B : ℝ) ≠ 0 := hj0.ne'
    have hj1ne : (Jof x B : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 1 - (rho (Jof x B))⁻¹ = 1 / ((Jof x B : ℝ) + 1) := by
      unfold rho; field_simp; ring
    have h3 : 1 / (2 * (Jof x B : ℝ)) ≤ 1 / ((Jof x B : ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hlρ0 : 0 < Real.log (rho (Jof x B)) := lt_of_lt_of_le (by positivity) hlρ
  have hl2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hl2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hq0 : 0 ≤ Real.log (2 * x) / Real.log (rho (Jof x B)) := div_nonneg hl2x0 hlρ0.le
  have hqb : Real.log (2 * x) / Real.log (rho (Jof x B)) ≤ 4 * (Jof x B : ℝ) * Real.log x := by
    rw [div_le_iff₀ hlρ0]
    have h4 : 4 * (Jof x B : ℝ) * Real.log x * (1 / (2 * (Jof x B : ℝ))) = 2 * Real.log x := by
      field_simp; ring
    have h5 : 4 * (Jof x B : ℝ) * Real.log x * (1 / (2 * (Jof x B : ℝ))) ≤
        4 * (Jof x B : ℝ) * Real.log x * Real.log (rho (Jof x B)) :=
      mul_le_mul_of_nonneg_left hlρ (by positivity)
    linarith
  have hN := Nat.ceil_lt_add_one hq0
  have hpow : Real.log x ^ (B + 1) = Real.log x ^ B * Real.log x := by
    rw [Real.rpow_add hL0, Real.rpow_one]
  rw [hpow]
  have hjL : 1 ≤ (Jof x B : ℝ) * Real.log x := by nlinarith
  have hj2 : (Jof x B : ℝ) ≤ 2 * Real.log x ^ B := by linarith
  have h5 : (Jof x B : ℝ) * Real.log x ≤ 2 * Real.log x ^ B * Real.log x :=
    mul_le_mul_of_nonneg_right hj2 hL0.le
  nlinarith

open Classical in
theorem t3count : T3Count := by
  intro κ Bsep fa ν _ hB _ _
  refine ⟨12, Real.exp 1, by norm_num, ?_⟩
  intro x hx X ξ γ B0 hB0 hrect
  have he2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hx2 : 2 ≤ x := le_trans he2 hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  obtain ⟨hJ, hcount⟩ := count_bound hx2 hL1 hB
  set J := Jof x Bsep with hJdef
  set N := ⌈Real.log (2 * x) / Real.log (rho J)⌉₊ with hNdef
  have hρ1 := rho_gt_one hJ
  have hlρ : 0 < Real.log (rho J) := Real.log_pos hρ1
  have hmaps : ∀ p ∈ (Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2),
      cellIdx J p.1 ∈ range (N + 1) := by
    rintro ⟨d, k⟩ hp
    rw [Finset.mem_filter, mem_Pairs hx0.le] at hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hp
    have hdk : d * k ≠ 0 := by intro h0; rw [h0] at h1; simp at h1; linarith
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hdk)
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hdk)
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hdx : (d:ℝ) ≤ 2 * x := by
      rw [Nat.cast_mul] at h2
      have : (d:ℝ) * 1 ≤ d * k := mul_le_mul_of_nonneg_left hk1 (by linarith)
      linarith
    rw [Finset.mem_range, Nat.lt_succ_iff]
    unfold cellIdx
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hdx) hlρ.le
  have hrow : ∀ i ∈ range (N + 1),
      ‖∑ p ∈ ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i), term X ξ γ fa ν x κ p.1 p.2‖ ≤ B0 := by
    intro i _
    by_cases hz : ∀ p ∈ ((Pairs x).filter (fun p : ℕ × ℕ => Cof2T3.Inner x J p.1 p.2)).filter
        (fun p : ℕ × ℕ => cellIdx J p.1 = i), term X ξ γ fa ν x κ p.1 p.2 = 0
    · rw [Finset.sum_eq_zero hz, norm_zero]; exact hB0
    · push Not at hz
      obtain ⟨⟨d, k⟩, hp, hne⟩ := hz
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨hP, _⟩, hc⟩ := hp
      have hOK := rectOK_of (by linarith) hJ hP hne
      unfold cLo cHi at hOK
      simp only at hc
      rw [hc] at hOK
      rw [row_eq X ξ γ fa ν hx0.le κ hJ i]
      exact hrect _ _ hOK
  unfold Cells
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum hrow) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right hcount hB0

end Cof2T3CountProof
end


-- T3Moments1099
section
noncomputable section
open Finset Real
namespace CofT3Moments1099
theorem ratio_three_cert (a : Nat) : (a+81)*(a+1)^3 = (a+3)^4 + 8*a*(17 + 24*a + 9*a^2) := by ring
theorem ratio_two_cert (a : Nat) : (a+16)*(a+1)^3 = (a+2)^4 + a*(17 + 27*a + 11*a^2) := by ring
theorem ratio_three (a : Nat) : (a+3)^4 <= (a+81)*(a+1)^3 := by
  rw [ratio_three_cert]; omega
theorem ratio_two (a : Nat) : (a+2)^4 <= (a+16)*(a+1)^3 := by
  rw [ratio_two_cert]; omega
theorem log_nat_nonneg (M : ℕ) : 0 ≤ log (M : ℝ) := by
  by_cases hm : M = 0
  · simp [hm]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)

/-- An elementary divisor-sum bound; no Shiu or arithmetic progression estimate is used. -/
theorem tau_summatory (k M : ℕ) :
    (∑ n ∈ Ioc 0 M, (TypeI.tau (k + 1) n : ℝ)) ≤
      (M : ℝ) * (1 + log M) ^ k := by
  induction k generalizing M with
  | zero =>
    have h : ∀ n ∈ Ioc 0 M, TypeI.tau 1 n = 1 := by
      intro n hn
      simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (x := n) (Nat.ne_of_gt (mem_Ioc.mp hn).1)]
    simp only [Nat.zero_add, pow_zero, mul_one]
    have hs : (∑ n ∈ Ioc 0 M, (TypeI.tau 1 n : ℝ)) = M := by
      calc
        _ = ∑ n ∈ Ioc 0 M, (1 : ℝ) := by
          apply sum_congr rfl
          intro n hn
          rw [h n hn]
          norm_num
        _ = M := by simp
    exact hs.le
  | succ k ih =>
    by_cases hm : M = 0
    · simp [hm]
    have hM : 0 < M := Nat.pos_of_ne_zero hm
    have hH : 0 ≤ 1 + log (M : ℝ) := by have := log_nat_nonneg M; linarith
    have hconv : (∑ n ∈ Ioc 0 M, TypeI.tau (k + 1 + 1) n) =
        ∑ d ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (M / d), TypeI.tau (k + 1) n := by
      have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ArithmeticFunction.zeta
        (ArithmeticFunction.zeta ^ (k + 1)) M
      have ht : ArithmeticFunction.zeta * ArithmeticFunction.zeta ^ (k + 1) =
          ArithmeticFunction.zeta ^ (k + 1 + 1) := (pow_succ' _ _).symm
      rw [ht] at h
      calc
        _ = ∑ d ∈ Ioc 0 M, ArithmeticFunction.zeta d *
            ∑ n ∈ Ioc 0 (M / d), TypeI.tau (k + 1) n := h
        _ = _ := by
          apply sum_congr rfl
          intro d hd
          rw [ArithmeticFunction.zeta_apply_ne (by have := (mem_Ioc.mp hd).1; omega), one_mul]
    have hharm : (∑ d ∈ Ioc 0 M, 1 / (d : ℝ)) ≤ 1 + log M := by
      have hset : Ioc 0 M = Icc 1 M := by ext n; simp; omega
      rw [hset]
      have h := harmonic_le_one_add_log M
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      simpa using h
    calc
      _ = ∑ d ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (M / d), (TypeI.tau (k + 1) n : ℝ) := by exact_mod_cast hconv
      _ ≤ ∑ d ∈ Ioc 0 M, (M : ℝ) / (d : ℝ) * (1 + log M) ^ k := by
        apply sum_le_sum
        intro d hd
        by_cases hz : M / d = 0
        · simp only [hz, Ioc_self, sum_empty]
          positivity
        have hmd : M / d ≤ M := Nat.div_le_self _ _
        have hlog : log (M / d : ℕ) ≤ log (M : ℝ) :=
          log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hmd)
        have hpow : (1 + log (M / d : ℕ)) ^ k ≤ (1 + log (M : ℝ)) ^ k :=
          pow_le_pow_left₀ (by have := log_nat_nonneg (M / d); linarith) (by linarith) k
        exact (ih (M / d)).trans (mul_le_mul Nat.cast_div_le hpow (by positivity) (by positivity))
      _ = (M : ℝ) * (1 + log M) ^ k * ∑ d ∈ Ioc 0 M, 1 / (d : ℝ) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ (M : ℝ) * (1 + log M) ^ k * (1 + log M) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (M : ℝ) * (1 + log M) ^ (k + 1) := by ring

theorem tau_prime_choose (k e p : ℕ) (hp : p.Prime) :
    TypeI.tau (k + 1) (p ^ e) = (e + k).choose k := by
  induction k generalizing e with
  | zero => simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    have hs : ∀ n : ℕ, TypeI.tau (k + 1 + 1) n = ∑ d ∈ n.divisors, TypeI.tau (k + 1) d := by
      intro n
      unfold TypeI.tau
      rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
    rw [hs, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    simpa [Nat.add_assoc] using Nat.sum_range_add_choose e k

theorem tau_prime_ratio (k e p : ℕ) (hp : p.Prime) :
    (e + 1) * TypeI.tau (k + 1) (p ^ (e + 1)) =
      (e + k + 1) * TypeI.tau (k + 1) (p ^ e) := by
  rw [tau_prime_choose k (e + 1) p hp, tau_prime_choose k e p hp]
  have h := Nat.choose_mul_succ_eq (e + k) k
  have hs : e + k + 1 - k = e + 1 := by omega
  rw [hs] at h
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm] using h.symm

theorem tau_prime_fourth_of_ratio (k K : ℕ)
    (h : ∀ e : ℕ, (e + k + 1) ^ 4 ≤ (e + K + 1) * (e + 1) ^ 3)
    (p : ℕ) (hp : p.Prime) (e : ℕ) :
    TypeI.tau (k + 1) (p ^ e) ^ 4 ≤ TypeI.tau (K + 1) (p ^ e) := by
  induction e with
  | zero =>
    rw [tau_prime_choose k 0 p hp, tau_prime_choose K 0 p hp]
    simp
  | succ e ih =>
    have hs := tau_prime_ratio k e p hp
    have hL := tau_prime_ratio K e p hp
    have hmul : (e + 1) ^ 4 * TypeI.tau (k + 1) (p ^ (e + 1)) ^ 4 ≤
        (e + 1) ^ 4 * TypeI.tau (K + 1) (p ^ (e + 1)) := by
      calc
        _ = ((e + 1) * TypeI.tau (k + 1) (p ^ (e + 1))) ^ 4 := (mul_pow _ _ _).symm
        _ = ((e + k + 1) * TypeI.tau (k + 1) (p ^ e)) ^ 4 := by rw [hs]
        _ = (e + k + 1) ^ 4 * TypeI.tau (k + 1) (p ^ e) ^ 4 := mul_pow _ _ _
        _ ≤ ((e + K + 1) * (e + 1) ^ 3) * TypeI.tau (K + 1) (p ^ e) :=
          Nat.mul_le_mul (h e) ih
        _ = (e + 1) ^ 3 * ((e + K + 1) * TypeI.tau (K + 1) (p ^ e)) := by ring
        _ = (e + 1) ^ 3 * ((e + 1) * TypeI.tau (K + 1) (p ^ (e + 1))) := by rw [hL]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

theorem tau_factorization (k n : ℕ) (hn : n ≠ 0) :
    TypeI.tau k n = ∏ p ∈ n.primeFactors, TypeI.tau k (p ^ n.factorization p) := by
  unfold TypeI.tau
  rw [(ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).multiplicative_factorization
    (ArithmeticFunction.zeta ^ k) hn, Nat.prod_factorization_eq_prod_primeFactors]

theorem tau_three_fourth (n : ℕ) : TypeI.tau 3 n ^ 4 ≤ TypeI.tau 81 n := by
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [tau_factorization 3 n hn, tau_factorization 81 n hn, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  exact tau_prime_fourth_of_ratio 2 80
    (by intro e; simpa [Nat.add_assoc] using ratio_three e)
    p (Nat.prime_of_mem_primeFactors hp) _

theorem tau_two_eq_card (n : ℕ) : TypeI.tau 2 n = n.divisors.card := by
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [tau_factorization 2 n hn, Nat.card_divisors hn]
  apply Finset.prod_congr rfl
  intro p hp
  simpa using tau_prime_choose 1 (n.factorization p) p (Nat.prime_of_mem_primeFactors hp)

theorem tau_card_fourth (n : ℕ) : n.divisors.card ^ 4 ≤ TypeI.tau 16 n := by
  rw [← tau_two_eq_card]
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [tau_factorization 2 n hn, tau_factorization 16 n hn, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  exact tau_prime_fourth_of_ratio 1 15
    (by intro e; simpa [Nat.add_assoc] using ratio_two e)
    p (Nat.prime_of_mem_primeFactors hp) _

theorem fourth_moment (M : ℕ) :
    (∑ n ∈ Ioc 0 M, (n.divisors.card : ℝ) ^ 4) ≤
      (M : ℝ) * (1 + Real.log M) ^ 15 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 M, (TypeI.tau 16 n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast tau_card_fourth n
    _ ≤ _ := tau_summatory 15 M
/-- Generic transport handles every collapsed nonpositive toNat value by F(0)=0. -/
theorem affine_transport (T : Finset ℕ) (fa : ℕ) (ν : ℤ) (H : ℕ)
    (hfa : 1 ≤ fa) (F : ℕ → ℝ) (hF0 : F 0 = 0) (hF : ∀ n, 0 ≤ F n)
    (hH : ∀ n ∈ T, ((fa : ℤ) * n + ν).toNat ≤ H) :
    (∑ n ∈ T, F (((fa : ℤ) * n + ν).toNat)) ≤ ∑ m ∈ Icc 1 H, F m := by
  classical
  let j : ℕ → ℕ := fun n => ((fa : ℤ) * n + ν).toNat
  let U := T.filter (fun n => 0 < j n)
  have hz : ∀ n ∈ T, n ∉ U → F (j n) = 0 := by
    intro n hn hnu
    have hjn : j n = 0 := by
      by_contra hj
      exact hnu (mem_filter.mpr ⟨hn, Nat.pos_of_ne_zero hj⟩)
    rw [hjn, hF0]
  have hinj : Set.InjOn j (U : Set ℕ) := by
    intro n hn m hm heq
    have hnpos : 0 < (fa : ℤ) * n + ν := Int.pos_iff_toNat_pos.mpr (mem_filter.mp hn).2
    have hmpos : 0 < (fa : ℤ) * m + ν := Int.pos_iff_toNat_pos.mpr (mem_filter.mp hm).2
    have heq' := congrArg (fun t : ℕ => (t : ℤ)) heq
    dsimp [j] at heq'
    rw [Int.toNat_of_nonneg hnpos.le, Int.toNat_of_nonneg hmpos.le] at heq'
    have hfa0 : (fa : ℤ) ≠ 0 := by exact_mod_cast (by omega : fa ≠ 0)
    have : (n : ℤ) = m := mul_left_cancel₀ hfa0 (add_right_cancel heq')
    exact_mod_cast this
  have hsub : U.image j ⊆ Icc 1 H := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨(mem_filter.mp hn).2, hH n (mem_filter.mp hn).1⟩
  calc
    _ = ∑ n ∈ U, F (j n) := (sum_subset (filter_subset _ _) hz).symm
    _ = ∑ m ∈ U.image j, F m := (sum_image hinj).symm
    _ ≤ ∑ m ∈ Icc 1 H, F m := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hF n)


end CofT3Moments1099
end


-- T3Tau1099
section
set_option maxHeartbeats 2000000
noncomputable section
open Finset Real
namespace CofT3Tau1099
open CofT3Moments1099

lemma interval_card (Y H : ℝ) (hY : 0 ≤ Y) (hH : 0 ≤ H) :
    ((Ioc ⌊Y⌋₊ ⌊Y + H⌋₊).card : ℝ) ≤ H + 1 := by
  have hfloor : ⌊Y⌋₊ ≤ ⌊Y + H⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.card_Ioc, Nat.cast_sub hfloor]
  have h1 := Nat.floor_le (by linarith : 0 ≤ Y + H)
  have h2 := Nat.lt_floor_add_one Y
  push_cast at h2
  linarith

lemma moment_bound (A Y : ℝ) (hA : 2 ≤ A) (hAY : A ≤ Y)
    (hY : Real.exp 1 ≤ Y) :
    (∑ n ∈ Ioc 0 ⌊A * Y⌋₊, (n.divisors.card : ℝ)^4) ≤
      1073741824 * A * Y * (Real.log Y)^15 := by
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hY
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ log Y := by simpa using Real.log_le_log (Real.exp_pos 1) hY
  have hprod : 0 ≤ A * Y := by positivity
  have hM : (⌊A * Y⌋₊ : ℝ) ≤ A * Y := Nat.floor_le hprod
  have hpow : 0 ≤ (1 + log (⌊A * Y⌋₊ : ℕ)) := by have := log_nat_nonneg ⌊A*Y⌋₊; linarith
  have hlog : 1 + log (⌊A * Y⌋₊ : ℕ) ≤ 4 * log Y := by
    by_cases hz : ⌊A * Y⌋₊ = 0
    · simp only [hz, Nat.cast_zero, log_zero, add_zero]
      linarith
    have hM0 : (0:ℝ) < (⌊A * Y⌋₊ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hmY : (⌊A * Y⌋₊ : ℝ) ≤ Y * Y := hM.trans (mul_le_mul_of_nonneg_right hAY hY0.le)
    have h := Real.log_le_log hM0 hmY
    rw [Real.log_mul (ne_of_gt hY0) (ne_of_gt hY0)] at h
    linarith
  calc
    _ ≤ (⌊A * Y⌋₊ : ℝ) * (1 + log (⌊A * Y⌋₊ : ℕ))^15 := fourth_moment _
    _ ≤ (A * Y) * (4 * log Y)^15 :=
      mul_le_mul hM (pow_le_pow_left₀ hpow hlog 15) (by positivity) hprod
    _ = _ := by ring

lemma interval_support (fa : ℕ) (ν : ℤ) (Y H : ℝ) (hfa : 1 ≤ fa)
    (hY : 1 ≤ Y) (hH : 0 ≤ H) (hHY : H ≤ Y) :
    let A : ℝ := 2 * fa + ν.natAbs
    (∀ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, t ∈ Ioc 0 ⌊A*Y⌋₊) ∧
    (∀ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, ((fa : ℤ)*t+ν).toNat ≤ ⌊A*Y⌋₊) := by
  dsimp
  have hY0 : 0 ≤ Y := by linarith
  have hfaR : (1:ℝ) ≤ fa := by exact_mod_cast hfa
  have hAY : 0 ≤ (2 * (fa:ℝ) + ν.natAbs) * Y := by positivity
  have ht : ∀ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (t:ℝ) ≤ 2*Y := by
    intro t ht
    have h := (mem_Ioc.mp ht).2
    have h' : (t:ℝ) ≤ (⌊Y+H⌋₊:ℝ) := by exact_mod_cast h
    exact h'.trans ((Nat.floor_le (by linarith)).trans (by linarith))
  constructor
  · intro t hti
    apply mem_Ioc.mpr
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hti).1, ?_⟩
    apply Nat.le_floor
    have h := ht t hti
    have hN : (0:ℝ) ≤ ν.natAbs := by positivity
    nlinarith
  · intro t hti
    have hv : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have hto : ((fa:ℤ)*t+ν).toNat ≤ fa*t+ν.natAbs := by
      apply Int.toNat_le.mpr
      simpa only [Nat.cast_add, Nat.cast_mul] using (add_le_add_right hv ((fa:ℤ)*t))
    apply hto.trans
    apply Nat.le_floor
    push_cast
    have ht' := ht t hti
    have hn : (0:ℝ) ≤ ν.natAbs := by positivity
    have h := mul_le_mul_of_nonneg_left ht' (by positivity : (0:ℝ) ≤ fa)
    have hvY := mul_le_mul_of_nonneg_left hY hn
    nlinarith

lemma tau_square (fa : ℕ) (ν : ℤ) (Y H : ℝ) (hfa : 1 ≤ fa)
    (hY : 1 ≤ Y) (hH : 0 ≤ H) (hHY : H ≤ Y) :
    (∑ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (t.divisors.card:ℝ) *
      ((((fa:ℤ)*t+ν).toNat).divisors.card:ℝ))^2 ≤
    (H+1) * (∑ n ∈ Ioc 0 ⌊(2*(fa:ℝ)+ν.natAbs)*Y⌋₊, (n.divisors.card:ℝ)^4) := by
  let I := Ioc ⌊Y⌋₊ ⌊Y+H⌋₊
  let M := ⌊(2*(fa:ℝ)+ν.natAbs)*Y⌋₊
  let a : ℕ → ℝ := fun t => t.divisors.card
  let b : ℕ → ℝ := fun t => (((fa:ℤ)*t+ν).toNat).divisors.card
  have hsup := interval_support fa ν Y H hfa hY hH hHY
  have hP : (∑ t ∈ I, a t ^ 4) ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card:ℝ)^4 :=
    sum_le_sum_of_subset_of_nonneg hsup.1 (fun n _ _ => by positivity)
  have hR : (∑ t ∈ I, b t ^ 4) ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card:ℝ)^4 := by
    have h := affine_transport I fa ν M hfa (fun n => (n.divisors.card:ℝ)^4)
      (by simp) (by intro n; positivity) hsup.2
    have hset : Icc 1 M = Ioc 0 M := by ext n; simp; omega
    simpa only [b, hset] using h
  have hQ : (∑ t ∈ I, (a t*b t)^2) ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card:ℝ)^4 := by
    have hpoint : 2*(∑ t ∈ I, (a t*b t)^2) ≤
        (∑ t ∈ I, a t^4) + (∑ t ∈ I, b t^4) := by
      rw [Finset.mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro t _
      nlinarith [sq_nonneg (a t ^ 2 - b t ^ 2)]
    linarith
  have hCS := sq_sum_le_card_mul_sum_sq (s := I) (f := fun t => a t * b t)
  have hc := interval_card Y H (by linarith) hH
  have hnQ : 0 ≤ ∑ t ∈ I, (a t * b t)^2 := sum_nonneg (fun t _ => sq_nonneg _)
  exact hCS.trans ((mul_le_mul_of_nonneg_right hc hnQ).trans
    (mul_le_mul_of_nonneg_left hQ (by linarith)))

theorem tau : Cof2T3.T3Tau := by
  intro fa ν hfa
  let A : ℝ := 2*fa+ν.natAbs
  have hA : 2 ≤ A := by
    dsimp [A]
    have h : (1:ℝ) ≤ fa := by exact_mod_cast hfa
    have hv : (0:ℝ) ≤ ν.natAbs := by positivity
    linarith
  refine ⟨32768 * sqrt A, max (exp 1) A, ?_⟩
  intro Y H hY hH hHY
  have hAY : A ≤ Y := (le_max_right _ _).trans hY
  have hYe : exp 1 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hYe
  have hL : 0 < log Y := by
    have h : 1 ≤ log Y := by simpa using Real.log_le_log (exp_pos 1) hYe
    linarith
  have hSq := (tau_square fa ν Y H hfa hY1 hH hHY).trans
    (mul_le_mul_of_nonneg_left (moment_bound A Y hA hAY hYe) (by linarith : 0 ≤ H+1))
  have hp : (log Y ^ (15/2:ℝ))^2 = (log Y)^15 := by
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hsqrt : (sqrt A)^2 = A := sq_sqrt (by linarith)
  have hroot : (sqrt ((H+1)*Y))^2 = (H+1)*Y := sq_sqrt (by positivity)
  have hnonneg : 0 ≤ 32768 * sqrt A * sqrt ((H+1)*Y) * log Y^(15/2:ℝ) := by positivity
  have hident : (32768 * sqrt A * sqrt ((H+1)*Y) * log Y^(15/2:ℝ))^2 =
      (H+1) * (1073741824 * A * Y * (log Y)^15) := by
    simp only [mul_pow, hsqrt, hroot, hp]
    ring
  rw [← hident] at hSq
  have hnS : 0 ≤ ∑ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (t.divisors.card:ℝ) *
      ((((fa:ℤ)*t+ν).toNat).divisors.card:ℝ) :=
    sum_nonneg (fun t _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (sq_le_sq₀ hnS hnonneg).mp hSq

end CofT3Tau1099
end


-- T3Grid1099
section
noncomputable section
open Finset Real Cof2T3
namespace CofT3Grid1099

lemma cell_bounds (J d : ℕ) (hJ : 1 ≤ J) (hd : 1 ≤ d) :
    0 < cLo J d ∧ cLo J d < d ∧ (d:ℝ) ≤ cHi J d ∧ cHi J d = rho J * cLo J d := by
  have hJr : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hr : 1 < rho J := by dsimp [rho]; have h := one_div_pos.mpr hJr; linarith
  have hr0 : 0 < rho J := by linarith
  have hlog : 0 < log (rho J) := log_pos hr
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : 0 ≤ log (d:ℝ) / log (rho J) := div_nonneg (log_nonneg hd1) hlog.le
  have hid : rho J ^ (log (d:ℝ) / log (rho J)) = d := by
    rw [rpow_def_of_pos hr0, mul_div_cancel₀ _ hlog.ne', exp_log hd0]
  have hceil := Nat.ceil_lt_add_one hz
  have hceil' := Nat.le_ceil (log (d:ℝ) / log (rho J))
  refine ⟨rpow_pos_of_pos hr0 _, ?_, ?_, ?_⟩
  · rw [← hid]
    apply rpow_lt_rpow_of_exponent_lt hr
    dsimp [cellIdx]
    linarith
  · rw [← hid]
    exact rpow_le_rpow_of_exponent_le hr.le hceil'
  · unfold cHi cLo
    calc
      _ = rho J ^ (1 + ((cellIdx J d : ℝ) - 1)) := by congr 1; ring
      _ = rho J ^ (1:ℝ) * rho J ^ ((cellIdx J d : ℝ) - 1) := rpow_add hr0 _ _
      _ = _ := by rw [rpow_one]

lemma pair_facts (x : ℝ) (p : ℕ × ℕ) (hx : 0 ≤ x) (hp : p ∈ Pairs x) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ x < (p.1*p.2:ℕ) ∧ ((p.1*p.2:ℕ):ℝ) ≤ 2*x := by
  obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp hp
  have he := Nat.mem_divisorsAntidiagonal.mp hpn
  have hN := mem_Ioc.mp hn
  have hn0 : n ≠ 0 := by omega
  have heq : p.1*p.2 = n := he.1
  have hd : 0 < p.1 := by nlinarith [Nat.zero_le p.2]
  have hk : 0 < p.2 := by nlinarith [Nat.zero_le p.1]
  refine ⟨hd,hk,?_,?_⟩
  · rw [heq]
    exact (Nat.floor_lt hx).mp hN.1
  · rw [heq]
    exact (Nat.cast_le.mpr hN.2).trans (Nat.floor_le (by positivity))

lemma outside_windows (x : ℝ) (J d k : ℕ) (hx : 0 < x) (hJ : 1 ≤ J)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hout : ¬ Cof2T3.Inner x J d k) :
    ((d*k:ℕ):ℝ) ≤ rho J*x ∨ 2*x / rho J < ((d*k:ℕ):ℝ) := by
  obtain ⟨hlo, hld, hdu, hrel⟩ := cell_bounds J d hJ hd
  have hr : 0 < rho J := by dsimp [rho]; positivity
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hhi : 0 < cHi J d := (lt_of_lt_of_le hd0 hdu)
  unfold Cof2T3.Inner at hout
  by_cases hlow : x / cLo J d < (k:ℝ)
  · right
    have hh : 2*x / cHi J d < (k:ℝ) := lt_of_not_ge (fun h => hout ⟨hlow,h⟩)
    have hh' := (div_lt_iff₀ hhi).mp hh
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hmult := mul_lt_mul_of_pos_right hld hkpos
    rw [hrel] at hh'
    rw [div_lt_iff₀ hr]
    push_cast
    nlinarith
  · left
    have hl : (k:ℝ) * cLo J d ≤ x := (le_div_iff₀ hlo).mp (le_of_not_gt hlow)
    have hb := mul_le_mul_of_nonneg_right hdu hk0
    rw [hrel] at hb
    push_cast
    nlinarith

end CofT3Grid1099
end


-- T3Point1099
section
noncomputable section
open Finset Real Dirty EngineEnd
namespace CofT3Point1099
theorem chain (c : ℝ) (hc : 2 ≤ c) (X : Data) (hw : ∀ i : Fin X.K, 0 < X.w i)
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) :
    ∀ (n : ℕ) (i j : Fin X.K), (j : ℕ) = (i : ℕ) + 1 + n → c * X.w i ≤ X.w j := by
  intro n
  induction n with
  | zero =>
    intro i j h
    have := hsp i j (by omega)
    nlinarith [hw i]
  | succ n ih =>
    intro i j h
    have hj : (j : ℕ) - 1 < X.K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj⟩ (by simp only; omega)
    have h2 := hsp ⟨(j : ℕ) - 1, hj⟩ j (by simp only; omega)
    nlinarith [hw ⟨(j : ℕ) - 1, hj⟩]

theorem bands_of (c θ Cflat x : ℝ) (hc : 2 ≤ c) (hC : 0 < Cflat) (hL : 1 < Real.log x) (X : Data)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hflat : ∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i)
    (hθ : ∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) :
    TypeI.Bands X x θ (Real.log x ^ Cflat) := by
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hw : ∀ i : Fin X.K, 0 < X.w i := fun i => lt_of_lt_of_le (mul_pos hC hLL) (hflat i)
  have hmem : ∀ (i : Fin X.K) (p : ℕ), p ∈ P X i →
      Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i p hp
    have hp' : p ∈ X.band i := (Finset.mem_filter.1 hp).1
    rw [hband i, Finset.mem_filter, Finset.mem_range] at hp'
    refine ⟨hp'.2.2, ?_⟩
    have h1 : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
    exact le_trans (Nat.cast_le.2 h1) (Nat.floor_le (Real.exp_pos _).le)
  have hlt : ∀ i j : Fin X.K, (i : ℕ) < (j : ℕ) → Disjoint (P X i) (P X j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := chain c hc X hw hsp ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
    have h2 := (hmem i p hpi).2
    have h3 := (hmem j p hpj).1
    have h4 : Real.exp (c * X.w i) ≤ Real.exp (X.w j) := Real.exp_le_exp.2 h1
    linarith
  refine ⟨Real.one_le_rpow hL.le hC.le, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  · intro i p hp
    obtain ⟨h1, h2⟩ := hmem i p hp
    constructor
    · have : Real.log x ^ Cflat = Real.exp (Cflat * Real.log (Real.log x)) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      rw [this]
      exact lt_of_le_of_lt (Real.exp_le_exp.2 (hflat i)) h1
    · exact le_trans h2 (Real.exp_le_exp.2 (hθ i))

/-- A tuple can be recovered prime by prime from its product in disjoint bands. -/
theorem tuple_product_injective (X : Dirty.Data)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) :
    Function.Injective (@TypeI.av X) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  have hai : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  have hadvd : (a i).val ∣ TypeI.av a := Finset.dvd_prod_of_mem _ (mem_univ i)
  rw [hab] at hadvd
  obtain ⟨j, _, hj⟩ := (hai.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hadvd
  have hbj : (b j).val.Prime := (Finset.mem_filter.mp (b j).property).2
  have hp : (a i).val = (b j).val := (Nat.prime_dvd_prime_iff_eq hai hbj).mp hj
  have hij : i = j := by
    by_contra hne
    have hd := Finset.disjoint_left.mp (hdis i j hne)
    have hm : (a i).val ∈ Dirty.P X j := hp ▸ (b j).property
    exact hd (a i).property hm
  subst j
  exact hp

theorem fb_divisor_bound (X : Dirty.Data) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) (hN : 1 ≤ N) :
    ‖TypeI.Fb X ξ γ N‖ ≤ (N.divisors.card : ℝ) := by
  classical
  let S := (Finset.univ : Finset ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i})).filter
    (fun a => TypeI.av a ∣ N)
  have hnorm : ‖TypeI.Fb X ξ γ N‖ ≤ (S.card : ℝ) := by
    unfold TypeI.Fb
    rw [← Finset.sum_filter]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        rw [norm_mul]
        exact (mul_le_mul (hξ _) (hγ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = (S.card : ℝ) := by simp
  have hcard : S.card ≤ N.divisors.card := by
    apply Finset.card_le_card_of_injOn (@TypeI.av X)
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2, by omega⟩
    · exact (tuple_product_injective X hdis).injOn
  exact hnorm.trans (by exact_mod_cast hcard)

theorem sig_bound (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

lemma cU_bounds (U : ℝ) (k : ℕ) : 0 ≤ Cof2Plan.cU U k ∧ Cof2Plan.cU U k ≤ log k := by
  unfold Cof2Plan.cU
  constructor
  · exact sum_nonneg (fun l _ => by
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_refl 0)
  · calc
      _ ≤ ∑ l ∈ k.divisors, ArithmeticFunction.vonMangoldt l := by
        apply sum_le_sum
        intro l _
        split_ifs
        · exact le_refl _
        · exact ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := ArithmeticFunction.vonMangoldt_sum

lemma rz_bound (Z : ℝ) (n : ℕ) : |ArcsMS.RZ Z n| ≤ 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> norm_num

lemma mu_bound (d : ℕ) : |Cof2Plan.mu d| ≤ 1 := by
  unfold Cof2Plan.mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

lemma coef_bound (x κ : ℝ) (d k : ℕ) : |Cof2T3.coef x κ d k| ≤ log k := by
  have hcu := cU_bounds (x^(1/5:ℝ)) k
  have hleft : |if x^(1/5:ℝ) < (d:ℝ) then Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0| ≤ 1 := by
    split_ifs
    · rw [abs_mul]
      exact (mul_le_mul (mu_bound d) (rz_bound _ d) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · norm_num
  unfold Cof2T3.coef
  rw [abs_mul, abs_mul, abs_of_nonneg hcu.1]
  calc
    _ ≤ 1 * (Cof2Plan.cU (x^(1/5:ℝ)) k * 1) :=
      mul_le_mul hleft (mul_le_mul_of_nonneg_left (rz_bound _ k) hcu.1) (mul_nonneg hcu.1 (abs_nonneg _)) zero_le_one
    _ ≤ _ := by simpa using hcu.2

lemma term_bound (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ)
    (d k : ℕ) (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hN : 1 ≤ ((fa:ℤ)*(d*k:ℕ)+ν).toNat) :
    ‖Cof2T3.term X ξ γ fa ν x κ d k‖ ≤ log k *
      ((((fa:ℤ)*(d*k:ℕ)+ν).toNat).divisors.card:ℝ) := by
  unfold Cof2T3.term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (coef_bound x κ d k)
    (fb_divisor_bound X (sig ξ) γ _ hdis (sig_bound ξ hξ) hγ hN)
    (norm_nonneg _) (log_natCast_nonneg k)

end CofT3Point1099
end


-- T3Finite1099
section
noncomputable section
open Finset Real Dirty EngineEnd Cof2T3 Cof2Plan
namespace CofT3Finite1099
open CofT3Grid1099 CofT3Point1099

lemma factor_sum (S : Finset ℕ) (F : ℕ → ℝ) :
    (∑ p ∈ S.biUnion Nat.divisorsAntidiagonal, F (p.1*p.2)) =
      ∑ n ∈ S, (n.divisors.card:ℝ)*F n := by
  classical
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro n hn
    calc
      _ = ∑ p ∈ n.divisorsAntidiagonal, F n := by
        apply sum_congr rfl
        intro p hp
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
      _ = (n.divisorsAntidiagonal.card:ℝ)*F n := by simp
      _ = _ := by rw [← Nat.map_div_right_divisors, card_map]
  · intro n hn m hm hnm
    apply disjoint_left.mpr
    intro p hpn hpm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hpn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hpm).1)

lemma strip_finite (c θ Cflat x κ : ℝ) (J fa : ℕ) (ν : ℤ) (X : Data) (ξ γ : ℕ → ℂ)
    (hc : 2 ≤ c) (hCF : 0 < Cflat) (hx : exp 2 ≤ x) (hνx : (ν.natAbs:ℝ)+1 ≤ x)
    (hJ : 2 ≤ J) (hfa : 1 ≤ fa) (hB : BandHyp c θ Cflat x X)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    ‖Strip X ξ γ fa ν x κ J‖ ≤ log (2*x) *
      ((∑ n ∈ Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊, (n.divisors.card:ℝ) *
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)) +
       (∑ n ∈ Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊, (n.divisors.card:ℝ) *
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ))) := by
  classical
  have hx0 : 0 < x := (exp_pos 2).trans_le hx
  have hx1 : 1 < x := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).trans_le hx
  have hL : 1 < log x := by
    have h : 2 ≤ log x := by simpa using log_le_log (exp_pos 2) hx
    linarith
  have hdis := (bands_of c θ Cflat x hc hCF hL X hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2.1
  let W1 := Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊
  let W2 := Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊
  let T := (Pairs x).filter (fun p : ℕ × ℕ => ¬ Cof2T3.Inner x J p.1 p.2)
  let F : ℕ → ℝ := fun n => ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)
  have hJr : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ2 : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hY2 : 0 ≤ 2*x-2*x/(J:ℝ) := by
    have h := (div_le_iff₀ hJr).mpr (by nlinarith : 2*x ≤ (2*x)*(J:ℝ))
    linarith
  have hsub : T ⊆ (W1 ∪ W2).biUnion Nat.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hpp, hout⟩ := mem_filter.mp hp
    obtain ⟨hd,hk,hnlo,hnhi⟩ := pair_facts x p hx0.le hpp
    apply mem_biUnion.mpr
    refine ⟨p.1*p.2, ?_, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by nlinarith⟩⟩
    rcases outside_windows x J p.1 p.2 hx0 (by omega) hd hk hout with h | h
    · apply mem_union.mpr; left
      apply mem_Ioc.mpr
      constructor
      · exact (Nat.floor_lt hx0.le).mpr hnlo
      · apply Nat.le_floor
        have hh : rho J * x = x + x/(J:ℝ) := by dsimp [rho]; ring
        rw [hh] at h
        exact h
    · apply mem_union.mpr; right
      apply mem_Ioc.mpr
      constructor
      · apply (Nat.floor_lt hY2).mpr
        have hr : 0 < rho J := by unfold rho; positivity
        have h1 := (div_lt_iff₀ hr).mp h
        have heq : (2*x-2*x/(J:ℝ))*rho J ≤ 2*x := by
          unfold rho
          field_simp
          nlinarith [sq_nonneg (x:ℝ)]
        have h2 : (2*x-2*x/(J:ℝ))*rho J < ((p.1*p.2:ℕ):ℝ)*rho J := heq.trans_lt h1
        exact (mul_lt_mul_iff_left₀ hr).mp (by nlinarith [h2])
      · exact Nat.le_floor hnhi
  have hterm : ∀ p ∈ T, ‖term X ξ γ fa ν x κ p.1 p.2‖ ≤ log (2*x)*F (p.1*p.2) := by
    intro p hp
    obtain ⟨hd,hk,hnlo,hnhi⟩ := pair_facts x p hx0.le (mem_filter.mp hp).1
    have hn0 : 0 < (p.1*p.2:ℕ) := by nlinarith
    have hfaR : (1:ℝ) ≤ fa := by exact_mod_cast hfa
    have hν : -(ν.natAbs:ℝ) ≤ (ν:ℝ) := by exact_mod_cast (by simpa only [Int.natCast_natAbs] using neg_abs_le ν : -(ν.natAbs:ℤ) ≤ ν)
    have hpos : (0:ℤ) < (fa:ℤ)*(p.1*p.2:ℕ)+ν := by
      have hn : (0:ℝ) ≤ (p.1*p.2:ℕ) := by positivity
      have h : (0:ℝ) < (fa:ℝ)*(p.1*p.2:ℕ)+ν := by nlinarith
      exact_mod_cast h
    have hN : 1 ≤ ((fa:ℤ)*(p.1*p.2:ℕ)+ν).toNat := Int.pos_iff_toNat_pos.mp hpos
    have hkhi : (p.2:ℝ) ≤ 2*x := by
      have hdR : (1:ℝ) ≤ p.1 := by exact_mod_cast hd
      have hkR : (0:ℝ) ≤ p.2 := by positivity
      push_cast at hnhi
      nlinarith
    have hk0 : (0:ℝ) < p.2 := by exact_mod_cast (by omega : 0 < p.2)
    exact (term_bound X ξ γ fa ν x κ p.1 p.2 hdis hξ hγ hN).trans
      (mul_le_mul_of_nonneg_right (log_le_log hk0 hkhi) (Nat.cast_nonneg _))
  have hweight : ∀ p : ℕ × ℕ, 0 ≤ log (2*x)*F (p.1*p.2) := by
    intro p
    exact mul_nonneg (log_nonneg (by linarith)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ p ∈ T, log (2*x)*F (p.1*p.2) := (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ ≤ ∑ p ∈ (W1 ∪ W2).biUnion Nat.divisorsAntidiagonal, log (2*x)*F (p.1*p.2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hweight p)
    _ = log (2*x) * (∑ n ∈ W1 ∪ W2, (n.divisors.card:ℝ)*F n) := by
      rw [← mul_sum, factor_sum]
    _ ≤ log (2*x) * ((∑ n ∈ W1, (n.divisors.card:ℝ)*F n) + (∑ n ∈ W2, (n.divisors.card:ℝ)*F n)) := by
      apply mul_le_mul_of_nonneg_left _ (log_nonneg (by linarith))
      have hh := sum_union_inter (s₁ := W1) (s₂ := W2) (f := fun n => (n.divisors.card:ℝ)*F n)
      have hn : 0 ≤ ∑ n ∈ W1 ∩ W2, (n.divisors.card:ℝ)*F n :=
        sum_nonneg (fun n _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      linarith

end CofT3Finite1099
end


-- T3Decay1099
section
set_option maxHeartbeats 600000
noncomputable section
open Finset Real Filter
namespace CofT3Decay1099

lemma log_power_le_id (B : ℝ) : ∀ᶠ x : ℝ in atTop, log x ^ B ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x hx hx0
  have hh : |log x ^ B| ≤ x := by
    simpa only [rpow_one, Real.norm_eq_abs, abs_of_nonneg hx0, one_mul] using hx
  exact (le_abs_self _).trans hh

lemma window_bound (htau : Cof2T3.T3Tau) (A : ℝ) (hA : 0 < A) (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
      let D := log x ^ (2*A+20)
      2 ≤ D ∧ D ≤ x ∧ ∀ Y H : ℝ, x ≤ Y → Y ≤ 2*x → 0 ≤ H → H ≤ 2*x/D → H ≤ Y →
      (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (n.divisors.card:ℝ)*
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)) ≤ C*x*log x ^ (-A-2) := by
  obtain ⟨C0,Y0,hT⟩ := htau fa ν hfa
  obtain ⟨xD,hxD⟩ := eventually_atTop.mp (log_power_le_id (2*A+20))
  refine ⟨768*|C0|, max xD (max Y0 (exp 2)), by positivity, ?_⟩
  intro x hx
  have hxe : exp 2 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxY0 : Y0 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxD' : xD ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (exp_pos 2).trans_le hxe
  have hx2 : 2 ≤ x := by have h := add_one_le_exp (2:ℝ); linarith
  have hL2 : 2 ≤ log x := by simpa using log_le_log (exp_pos 2) hxe
  have hL : 0 < log x := by linarith
  let D := log x ^ (2*A+20)
  have hDpos : 0 < D := rpow_pos_of_pos hL _
  have hD2 : 2 ≤ D := by
    have hh := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log x) (by linarith : (1:ℝ) ≤ 2*A+20)
    rw [rpow_one] at hh
    exact hL2.trans hh
  refine ⟨hD2, hxD x hxD', ?_⟩
  intro Y H hYlo hYhi hH hHhi hHY
  have hYpos : 0 < Y := hx0.trans_le hYlo
  have hLY : 0 ≤ log Y := log_nonneg (by linarith)
  have hlog : log Y ≤ 2*log x := by
    have hYsq : Y ≤ x*x := by nlinarith
    have hh := log_le_log hYpos hYsq
    rw [log_mul hx0.ne' hx0.ne'] at hh
    linarith
  have hpLog : log Y ^ (15/2:ℝ) ≤ 256*(log x)^8 := by
    calc
      _ ≤ (2*log x) ^ (15/2:ℝ) := rpow_le_rpow hLY hlog (by norm_num)
      _ ≤ (2*log x) ^ (8:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := by norm_cast; ring
  let Q := log x ^ (-(A+10))
  have hQ : 0 < Q := rpow_pos_of_pos hL _
  have hDQ : D*Q^2 = 1 := by
    dsimp [D,Q]
    rw [← rpow_mul_natCast hL.le, ← rpow_add hL]
    convert rpow_zero (log x) using 1 <;> congr 1 <;> ring
  have hHD : H*D ≤ 2*x := (le_div_iff₀ hDpos).mp hHhi
  have hplus : (H+1)*D ≤ 3*x := by have hh := hxD x hxD'; change D ≤ x at hh; nlinarith
  have harg : ((H+1)*Y)*D ≤ 6*x^2 := by
    have hh := mul_le_mul hplus hYhi (by linarith : 0 ≤ Y) (by positivity : 0 ≤ 3*x)
    nlinarith
  have hBident : (3*x*Q)^2*D = 9*x^2 := by nlinarith [hDQ]
  have hBsquare : (H+1)*Y ≤ (3*x*Q)^2 := by
    apply (mul_le_mul_iff_right₀ hDpos).mp
    rw [mul_comm D ((H+1)*Y), mul_comm D ((3*x*Q)^2), hBident]
    nlinarith [sq_nonneg x]
  have hroot : sqrt ((H+1)*Y) ≤ 3*x*Q :=
    sqrt_le_iff.mpr ⟨by positivity, hBsquare⟩
  have hτ := hT Y H (hxY0.trans hYlo) hH hHY
  have hτ' : (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (n.divisors.card:ℝ)*
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)) ≤ |C0| *sqrt ((H+1)*Y)*log Y^(15/2:ℝ) :=
    hτ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C0) (sqrt_nonneg _)) (rpow_nonneg hLY _))
  have hp : Q*(log x)^8 = log x^(-A-2) := by
    have hh : Q*log x^(8:ℝ) = log x^(-A-2) := by
      dsimp [Q]
      rw [← rpow_add hL]
      congr 1
      ring
    have hn : log x^(8:ℝ) = (log x)^8 := by norm_cast
    rwa [hn] at hh
  calc
    _ ≤ |C0| *sqrt ((H+1)*Y)*log Y^(15/2:ℝ) := hτ'
    _ ≤ |C0| *(3*x*Q)*(256*(log x)^8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot (abs_nonneg _)) hpLog
        (rpow_nonneg hLY _) (by positivity)
    _ = (768*|C0|)*x*(Q*(log x)^8) := by ring
    _ = _ := by rw [hp]

end CofT3Decay1099
end


-- T3Strip1099
section
set_option maxHeartbeats 600000
noncomputable section
open Finset Real Cof2T3 Cof2Plan
namespace CofT3Strip1099
open CofT3Finite1099 CofT3Decay1099

lemma window_mono (Y1 Y2 H1 H2 : ℝ) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hlo : Y2 ≤ Y1) (hhi : Y1+H1 ≤ Y2+H2) :
    (∑ n ∈ Ioc ⌊Y1⌋₊ ⌊Y1+H1⌋₊, F n) ≤ ∑ n ∈ Ioc ⌊Y2⌋₊ ⌊Y2+H2⌋₊, F n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hF n)
  intro n hn
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
  exact mem_Ioc.mpr ⟨(Nat.floor_mono hlo).trans_lt hl, hh.trans (Nat.floor_mono hhi)⟩

theorem strip (htau : Cof2T3.T3Tau) : Cof2T3.T3Strip := by
  intro A hA
  refine ⟨2*A+20, by linarith, ?_⟩
  intro c κ θ Bsep fa K0 hc hκ hθ hκθ hfa hK hBsep Cflat hCF ν hν
  obtain ⟨C,x0,hC,hbound⟩ := window_bound htau A hA fa ν hfa
  refine ⟨4*C, max x0 (max (exp 2) ((ν.natAbs:ℝ)+1)), ?_⟩
  intro x hx X hX ξ γ hBand hξ hγ
  have hx0' : x0 ≤ x := (le_max_left _ _).trans hx
  have hxe : exp 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hνx : (ν.natAbs:ℝ)+1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := (exp_pos 2).trans_le hxe
  have hx2 : 2 ≤ x := by have hh := add_one_le_exp (2:ℝ); linarith
  have hL2 : 2 ≤ log x := by simpa using log_le_log (exp_pos 2) hxe
  have hL : 0 < log x := by linarith
  let D := log x ^ (2*A+20)
  let J := Jof x Bsep
  obtain ⟨hD2,hDx,hw⟩ := hbound x hx0'
  have hDpos : 0 < D := rpow_pos_of_pos hL _
  have hDJ : D ≤ (J:ℝ) := by
    exact (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log x) hBsep).trans (Nat.le_ceil _)
  have hJ2 : 2 ≤ J := by exact_mod_cast (hD2.trans hDJ)
  have hJpos : (0:ℝ) < J := lt_of_lt_of_le hDpos hDJ
  have hdiv1 : x/(J:ℝ) ≤ x/D := div_le_div_of_nonneg_left hx0.le hDpos hDJ
  have hdiv2 : 2*x/(J:ℝ) ≤ 2*x/D := div_le_div_of_nonneg_left (by positivity) hDpos hDJ
  have hH1 : 0 ≤ x/D := div_nonneg hx0.le hDpos.le
  have hH2 : 0 ≤ 2*x/D := div_nonneg (by positivity) hDpos.le
  have hHx1 : x/D ≤ x := (div_le_iff₀ hDpos).mpr (by nlinarith)
  have hHx2 : 2*x/D ≤ x := (div_le_iff₀ hDpos).mpr (by nlinarith)
  have hY2lo : x ≤ 2*x-2*x/D := by linarith
  have hY2hi : 2*x-2*x/D ≤ 2*x := by linarith
  let F : ℕ → ℝ := fun n => (n.divisors.card:ℝ)*((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)
  have hF : ∀ n, 0 ≤ F n := fun n => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊, F n) ≤ C*x*log x^(-A-2) := by
    have hm := window_mono x x (x/(J:ℝ)) (x/D) F hF le_rfl (by linarith)
    exact hm.trans (hw x (x/D) le_rfl (by linarith) hH1 (by change x/D ≤ 2*x/D; rw [mul_div_assoc]; linarith) hHx1)
  have h2 : (∑ n ∈ Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊, F n) ≤ C*x*log x^(-A-2) := by
    have hm := window_mono (2*x-2*x/(J:ℝ)) (2*x-2*x/D) (2*x/(J:ℝ)) (2*x/D)
      F hF (by linarith) (by ring_nf; exact le_rfl)
    have he1 : 2*x-2*x/(J:ℝ)+2*x/(J:ℝ) = 2*x := by ring
    have he2 : 2*x-2*x/D+2*x/D = 2*x := by ring
    rw [he1,he2] at hm
    have ht := hw (2*x-2*x/D) (2*x/D) hY2lo hY2hi hH2 le_rfl (hHx2.trans hY2lo)
    rw [he2] at ht
    exact hm.trans ht
  have hlog2 : 0 ≤ log (2*x) := log_nonneg (by linarith)
  have hlog2hi : log (2*x) ≤ 2*log x := by
    have hh := log_le_log (by positivity : 0 < 2*x) (by nlinarith : 2*x ≤ x*x)
    rw [log_mul hx0.ne' hx0.ne'] at hh
    linarith
  have hfinite := strip_finite c θ Cflat x κ J fa ν X ξ γ hc hCF hxe hνx hJ2 hfa hBand hξ hγ
  have hp : log x * log x^(-A-2) = log x^(-A-1) := by
    calc
      _ = log x^(1:ℝ)*log x^(-A-2) := by rw [rpow_one]
      _ = log x^(1+(-A-2)) := (rpow_add hL _ _).symm
      _ = _ := by congr 1; ring
  have hp2 : log x^(-A-1) ≤ log x^(-A) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    _ ≤ log (2*x)*((∑ n ∈ Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊, F n) +
        ∑ n ∈ Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊, F n) := hfinite
    _ ≤ log (2*x)*(2*(C*x*log x^(-A-2))) :=
      mul_le_mul_of_nonneg_left (by linarith [h1,h2]) hlog2
    _ ≤ (2*log x)*(2*(C*x*log x^(-A-2))) :=
      mul_le_mul_of_nonneg_right hlog2hi (by positivity)
    _ = (4*C)*x*(log x*log x^(-A-2)) := by ring
    _ = (4*C)*x*log x^(-A-1) := by rw [hp]
    _ ≤ (4*C)*x*log x^(-A) := mul_le_mul_of_nonneg_left hp2 (by positivity)

end CofT3Strip1099
end


-- T3Packet1104
section
namespace CofT3Packet1104

theorem t3engine : Cof2Plan.T3Engine :=
  Cof2T3Root.t3engine
    Cof2T3SplitProof.t3split
    Cof2T3RectProof.t3rect
    Cof2T3CountProof.t3count
    (CofT3Strip1099.strip CofT3Tau1099.tau)

end CofT3Packet1104
end


-- AuditNoShiu
section
/-! Local root proof, NOT submitted: `Cof2PlanB.Root`, i.e. `Cof2.Main` from the seven plan
statements. Exponent bookkeeping: `B1 = 3A + 3|C3| + |c0| + 3`, `B = 2 B1`, `C_♭0 = max(C_♭0(T3Engine), 10 B1 + 1)`. -/

namespace AuditNoShiu

open Dirty EngineEnd Finset Cof2Plan

lemma absorb {a C s t : ℝ} (h : a ≤ C * s) (hs : 0 ≤ s) (hst : s ≤ t) : a ≤ |C| * t :=
  le_trans h (le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) hs)
    (mul_le_mul_of_nonneg_left hst (abs_nonneg C)))

lemma expo {L A C3 B1 : ℝ} (hL : 1 ≤ L) (hB : 3 * A + 3 * C3 ≤ B1) :
    L ^ C3 * (L ^ B1) ^ (-(1 / 3 : ℝ)) ≤ L ^ (-A) := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  rw [← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

lemma tri (a b c d e f g h i j k : ℂ) :
    ‖a + b + c + d + e - f - g - h + i - j + k‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ + ‖i‖ + ‖j‖ + ‖k‖ := by
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_sub_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  exact norm_add_le _ _

theorem rootNoShiu : Cof2Plan.Vaughan → Cof2Plan.PrimePower → Cof2PlanB.ModelTypeI → Cof2Plan.T12Trunc →
    Cof2Plan.T3Engine → Cof2Plan.T12TypeI → Cof2Plan.VrMain →
    EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn →
    Cof2.Cof2Body := by
  intro hV hPP hM hTr h3 hT hR hE hTI hAp hRA hVIn A hA
  obtain ⟨C3, hC3⟩ := hT hTI hAp hVIn
  obtain ⟨c0, hc0⟩ := hR hRA hVIn
  refine ⟨2 * (3 * A + 3 * |C3| + |c0| + 3), ?_⟩
  intro c κ θ fa hc hκ hθ hθκ hfa
  obtain ⟨K0, hK0, Cf3, hCf3⟩ := h3 hE c κ θ A fa hc hκ hθ hθκ hA hfa
  refine ⟨K0, hK0, max Cf3 (10 * (3 * A + 3 * |C3| + |c0| + 3) + 1), ?_⟩
  intro Cflat hCflat ν hν
  set B1 : ℝ := 3 * A + 3 * |C3| + |c0| + 3 with hB1def
  have hB1 : 0 ≤ B1 := by positivity
  have hB3 : 3 ≤ B1 := by
    rw [hB1def]; have := abs_nonneg C3; have := abs_nonneg c0; linarith
  have hCf : 10 * B1 + 1 ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf0 : 0 < Cflat := by linarith
  have hAc : A + c0 ≤ B1 := by
    have := le_abs_self c0; have := abs_nonneg C3; linarith
  have hAC : 3 * A + 3 * C3 ≤ B1 := by
    have := le_abs_self C3; have := abs_nonneg c0; linarith
  obtain ⟨C1, x1, h1⟩ := hPP c κ θ A fa K0 hc hκ hθ hθκ hA hfa Cflat hCf0 ν hν
  obtain ⟨C2, x2, h2⟩ := hCf3 Cflat (le_trans (le_max_left _ _) hCflat) ν hν
  obtain ⟨C4, x4, h4⟩ := hTr c κ θ A fa K0 hc hκ hθ hθκ hA hfa Cflat hCf0 ν hν
  obtain ⟨C5, x5, h5⟩ := hM.2.2 c κ θ A fa K0 hc hκ hθ hθκ hA hfa Cflat hCf0 ν hν
  obtain ⟨C6, x6, h6⟩ := hC3 c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCf0 (by linarith) ν hν
  obtain ⟨C7, x7, h7⟩ := hc0 c κ θ A fa K0 B1 hc hκ hθ hθκ hA hfa hK0 hAc Cflat hCf0 ν hν
  refine ⟨|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|,
    max (max (max x1 x2) (max x4 x5)) (max (max x6 x7) (Real.exp 1)), ?_⟩
  intro x hx X hXK ξ γ w hb hsp hfl hth hξ hγ hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hx6 : x6 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx)
  have hx7 : x7 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx)
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hxone : 1 ≤ x := le_trans (by have := Real.add_one_le_exp 1; linarith) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := lt_of_lt_of_le one_pos hL
  have hLw : Real.log x ≤ w := by
    have : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (2 * B1) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    rw [Real.rpow_one] at this; linarith
  have hbh : BandHyp c θ Cflat x X := ⟨hb, hsp, hfl, hth⟩
  have hs : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hxpos.le (Real.rpow_nonneg hL0.le _)
  -- the eleven pieces
  have e1 := absorb (le_of_le_of_eq (h1 x hx1 X hXK ξ γ hbh hξ hγ) (by ring)) hs le_rfl
  have e2 := absorb (le_of_le_of_eq (h2 x hx2 X hXK ξ γ hbh hξ hγ) (by ring)) hs le_rfl
  have e4 := absorb (le_of_le_of_eq (h4 x hx4 X hXK ξ γ hbh hξ hγ) (by ring)) hs le_rfl
  have e5 := absorb (le_of_le_of_eq (h5 x hx5 X hXK ξ γ w hbh hξ hγ hLw hw2) (by ring)) hs le_rfl
  obtain ⟨f1, f2, f3, f4⟩ := h6 x hx6 X hXK ξ γ w hbh hξ hγ hLw hw2
  obtain ⟨g1, g2, g3⟩ := h7 x hx7 X hXK ξ γ w hbh hξ hγ hw1 hw2
  have hst : x * (Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) ≤ x * Real.log x ^ (-A) :=
    mul_le_mul_of_nonneg_left (expo hL hAC) hxpos.le
  have hs6 : 0 ≤ x * (Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) :=
    mul_nonneg hxpos.le (mul_nonneg (Real.rpow_nonneg hL0.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg hL0.le _) _))
  have k1 := absorb (le_of_le_of_eq f1 (by ring)) hs6 hst
  have k2 := absorb (le_of_le_of_eq f2 (by ring)) hs6 hst
  have k3 := absorb (le_of_le_of_eq f3 (by ring)) hs6 hst
  have k4 := absorb (le_of_le_of_eq f4 (by ring)) hs6 hst
  have m1 := absorb (le_of_le_of_eq g1 (by ring)) hs le_rfl
  have m2 := absorb (le_of_le_of_eq g2 (by ring)) hs le_rfl
  have m3 := absorb (le_of_le_of_eq g3 (by ring)) hs le_rfl
  -- the exact decomposition
  have hVa := hV x κ (fun n => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) hxone
  have hsplit : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) =
      Sn X ξ γ fa ν x (pp x κ) + Sn X ξ γ fa ν x (t3 x κ)
      + (Sn X ξ γ fa ν x (t1 x κ) - Sn X ξ γ fa ν x (t2 x κ) -
          (TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) +
            TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) - TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν)))
      + (TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) -
          MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1))
      + (TI X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) -
          MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1))
      - (TI X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) -
          MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1))
      - (TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) -
          MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1))
      - (Sn X ξ γ fa ν x (Cof2.Lw w) - TI X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w))
      + MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) (W1a x κ fa ν) (Real.log x ^ B1)
      - MT X ξ γ fa ν x (fun _ => 1) (W2 x κ fa ν) (Real.log x ^ B1)
      + (MT X ξ γ fa ν x (fun _ => 1) (W1 x κ fa ν) (Real.log x ^ B1) -
          MT X ξ γ fa ν x (fun _ => 1) (Wmod x fa ν w) (Real.log x ^ B1)) := by
    have hdiff : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) =
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) - Sn X ξ γ fa ν x (Cof2.Lw w) := by
      unfold Sn
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; ring
    rw [hdiff, hVa]
    unfold Sn
    ring
  rw [hsplit]
  -- triangle inequality, eleven terms
  have ht : (|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|) * x * Real.log x ^ (-A) =
      |C1| * (x * Real.log x ^ (-A)) + |C2| * (x * Real.log x ^ (-A)) + |C4| * (x * Real.log x ^ (-A)) +
      |C5| * (x * Real.log x ^ (-A)) + 4 * (|C6| * (x * Real.log x ^ (-A))) +
      3 * (|C7| * (x * Real.log x ^ (-A))) := by ring
  rw [ht]
  refine (tri _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith [e1, e2, e4, e5, k1, k2, k3, k4, m1, m2, m3]

end AuditNoShiu
end

namespace AuditC2
theorem n37 : Cof2Plan.Vaughan := Vaughan1079.main
theorem n58 : Cof2Plan.PrimePower := PrimePower1087.primePower
theorem n62 : Cof2PlanB.ModelTypeI := Trunc1085.modelTypeI
theorem n60 : Cof2Plan.T12Trunc := Trunc1085.t12Trunc
theorem n47 : Cof2Plan.T3Engine := CofT3Packet1104.t3engine

#print axioms n37
#print axioms n58
#print axioms n62
#print axioms n60
#print axioms n47
#print axioms AuditNoShiu.rootNoShiu
end AuditC2
