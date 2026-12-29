module

public import Predecessors.HughesAR
public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 MajFoldDefs
section
/-!
# Frozen definitions and targets of MajArcs (the paper lines 889-892 and 1041-1081)

Statements only; no proofs. It imports the frozen `ArcsFoldPlan` (hence `ArcsFoldTargets`,
`ArcsFoldDefs` and the four files below them) and nothing of the older chain.

The four definitions `M1nu`, `cmpNu`, `Hnu`, `QMaj` are copied from the frozen files of earlier stages
(`Engine.M1nu`, `Engine.cmpNu` of EngineDefs; `EngineEnd.Hnu` of EndDefs; `EngineHead.QMaj` of HeadDefs)
under the prefix `ArcsFold.`, exactly as the base declarations of `ArcsFoldDefs` were. Each equals its
original definition by `rfl` (checked in `MajProbe.lean`).

* `M1nu L A0 Y ν` : the paper's `M_ν = {θ ∈ T : -νθ ∈ M_1}` (line 889), inside `[0,1)`.
* `cmpNu L A0 Y ν n` : `∫_{M_ν} e(θ n) dθ`.
* `Hnu k L A0 ν t a b` : `H_ν(t; a, b) = ψ_ν(t/Y) ∫_{M_ν} e(θ(t - ν(a-b))) dθ`, `ψ_ν(u) = ψ_1(-u/ν)` (line 889).
* `QMaj` : `Q_Y^{ξ,maj}` (line 892), over all `a, b ∈ A_T`, `1 ≤ m, r ≤ 2M`, `1 ≤ k, s ≤ 2N`; here `M`, `N` are
 the paper's `M`, `N'`, and `ξ` is given on primes (`ξ(a) = sig ξ a`).
* `ArcMeas` : `|M_ν| ≤ 4 L^{3A_0}/Y`. Closed in Headline; an input here.
* `MajBody` : `Q_Y^{ξ,maj} ≪ Y M N L^{-E}` for every fixed `E` (line 1081, end), under `RootHyp`, with the
 cutoffs `η0`, `ψ` smooth and fixed before the constants, `C_♭0` fixed before `ν`, and `Ch`, `x0` after `ν`.
* `Maj := ArcIntFit → ArcIntBody → ArcMeas → MajBody` : the target.
-/

namespace ArcsFold.Engine

open ArcsFold.Dirty

/-- `M_ν = {θ ∈ T : -νθ ∈ M_1}` (line 889), as a subset of `[0,1)`. -/
def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}

/-- `∫_{M_ν} e(θ n) dθ`, Lebesgue measure. -/
noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

end ArcsFold.Engine

namespace ArcsFold.EngineEnd

open ArcsFold.Dirty ArcsFold.Engine

/-- `H_ν(t; a, b) = ψ_ν(t/Y) ∫_{M_ν} e(θ(t - ν(a-b))) dθ` (line 889). -/
noncomputable def Hnu (k : Kern) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 k.Y ν (t - ν * ((a : ℤ) - b))

end ArcsFold.EngineEnd

namespace ArcsFold.EngineHead

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd

/-- `Q_Y^{ξ,maj}` (line 892), over all `a, b`. -/
noncomputable def QMaj (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b)

end ArcsFold.EngineHead

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd
  ArcsFold.EngineHead ArcsFold.ArcsAL Complex

/-- `|M_ν| ≤ 4 L^{3A_0}/Y` (line 1041: `O(|ν| L^{2A_0})` arcs of width `≪ L^{A_0}/Y`). -/
def ArcMeas : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), ν ≠ 0 → 0 ≤ L → 0 ≤ Y →
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu L A0 Y ν) ≤ 4 * L ^ (3 * A0) / Y

/-- The bound for `Q_Y^{ξ,maj}` (line 1081, end). -/
def MajBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)

/-- The target: the major arcs from the fit of the kernel, the bound for (eq:arcint) and the measure of the
arcs. -/
def Maj : Prop := ArcIntFit → ArcIntBody → ArcMeas → MajBody

end ArcsFold.ArcsMJ
end


-- 原模块 MajFoldPins
section
/-!
# Pins of MajArcs, step 1 (the paper lines 889-892 and 1041-1081). Statements only; no proofs.

Imports the frozen `MajFoldDefs` (`ArcsFold.Engine.M1nu`, `cmpNu`, `ArcsFold.EngineEnd.Hnu`,
`ArcsFold.EngineHead.QMaj`) and through it `ArcsFoldPlan`, `ArcsFoldTargets`, `ArcsFoldDefs`
(`ArcsFold.ArcsAL.Mal`, `ArcsFold.EngineEnd.sig`, `Tup`, `aval`, `ArcsFold.Dirty.M1`, `dZ`, `Vb`, `Data`, `Kern`).
It does not import `ArcsFoldPins` of ArcRed: the fixture below (one band `{3, 5}`) has the same shape as
the fixture of its `BlValue`, written out here.

One definition, `ArcsFold.ArcsMJ.s0Part`, is not a `Prop`: `s_0` is not defined in `MajFoldDefs`, so it is fixed
here once, and the plan of this stage must import this file and use this definition. Every other declaration is a
closed `Prop` definition; none is assumed. `Pins` is their conjunction, one conjunct for each item of step 1 of the
stage goal, in its order; conjuncts marked (added) are not in that list.

Conventions. Measures are Lebesgue measure on `ℝ`, `MeasureTheory.volume`, read as a real number with `.real`
(as in `ArcMeas`). A Dirichlet character `χ : DirichletCharacter ℂ q` is a `MulChar (ZMod q) ℂ`; it is applied to a unit
`u : (ZMod q)ˣ` through `(u : ZMod q)` and to a natural through the cast `ℕ → ZMod q`. `e(x) = exp(2πix)`.
-/

namespace ArcsFold.ArcsMJ

/-- `s_0` of `m` for the modulus `q` (line 1041: `m = s_0 m_1` with `s_0 ∣ q^∞` and `(m_1, q) = 1`):
the largest divisor of `m` all of whose prime factors divide `q`, `∏_{p ∣ m, p ∣ q} p^{v_p(m)}`.
`s0Part q 0 = 1` (empty product, `Nat.primeFactors 0 = ∅`). The plan must use exactly this definition. -/
noncomputable def s0Part (q m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ∣ q), p ^ m.factorization p

end ArcsFold.ArcsMJ

namespace ArcsFold.MajFoldPins

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ

/-- Item 1 (line 889): `0 ∈ M_ν` for `L ≥ 1`, `A_0 ≥ 0`, `Y > 0` and every `ν`. -/
def ZeroMem : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → (0 : ℝ) ∈ M1nu L A0 Y ν

/-- Item 2 (line 889): `M_ν ⊆ [0, 1)`. -/
def SubIco : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), M1nu L A0 Y ν ⊆ Set.Ico (0 : ℝ) 1

/-- Item 3 (line 889): on the diagonal `t = ν(a - b)`, for `ν ≠ 0`,
`H_ν(ν(a - b); a, b) = ψ_1(-((a - b)/Y)) · |M_ν|`, with `|M_ν|` the Lebesgue measure (`volume.real`). -/
def HnuDiag : Prop :=
  ∀ (k : Kern) (L A0 : ℝ) (ν : ℤ) (a b : ℕ), ν ≠ 0 →
    Hnu k L A0 ν (ν * ((a : ℤ) - (b : ℤ))) a b =
      ((k.ψ1 (-(((a : ℝ) - (b : ℝ)) / k.Y)) : ℝ) : ℂ) *
        (((MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu L A0 k.Y ν) : ℝ) : ℂ)

/-- Item 4 (line 892): `Q^{ξ,maj} = 0` when `α = 0`, and when some band has no prime (then `A_T = Tup X` is
empty). -/
def QMajZero : Prop :=
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (β : ℤ → ℂ),
    QMaj X k L A0 ν M N ξ (fun _ : ℤ => 0) β = 0) ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∃ i : Fin X.K, ∀ p ∈ X.band i, ¬ p.Prime) → QMaj X k L A0 ν M N ξ α β = 0)

/-- Item 5 (line 1041): for `q = 6`, the `s_0` of `m = 20` is `4` and the `s_0` of `m = 35` is `1`. -/
def S0Values : Prop :=
  s0Part 6 20 = 4 ∧ s0Part 6 35 = 1

/-- Item 6 (line 1041): the character expansion of one explicit function on the units modulo `5`,
`f(u) = e(u/5)` (the phase of line 1041 with `q = 5`, `h = 1`, one variable), `u/5` read through the representative
`u.val ∈ {0, …, 4}`. There are `φ(5) = 4` characters; for every unit `u`, `f(u) = ∑_χ c_χ χ(u)` with
`c_χ = (1/4) ∑_{v unit} f(v) conj(χ(v))`; every `|c_χ| ≤ 1`; and `c_1 = -1/4` for the principal character
(Ramanujan's sum `c_5(1) = μ(5) = -1`). -/
def CharExp5 : Prop :=
  let f : ZMod 5 → ℂ := fun u => Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) / 5))
  let c : DirichletCharacter ℂ 5 → ℂ := fun χ =>
    (1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))
  Fintype.card (DirichletCharacter ℂ 5) = 4 ∧
    (∀ u : (ZMod 5)ˣ, f (u : ZMod 5) = ∑ χ : DirichletCharacter ℂ 5, c χ * χ (u : ZMod 5)) ∧
    (∀ χ : DirichletCharacter ℂ 5, ‖c χ‖ ≤ 1) ∧
    c 1 = -1 / 4

/-- Item 7 (line 1057): `M_α^{(s_0)}` at `q = 1`, `s_0 = 1` is the plain normalized sum
`M^{-1} ∑_{1 ≤ n ≤ 2M} α_n n^{it}`, for the (only) character modulo `1`. -/
def MalPlain : Prop :=
  ∀ (M : ℝ) (χ : DirichletCharacter ℂ 1) (α : ℤ → ℂ) (t : ℝ),
    Mal M 1 1 χ α t =
      ((M : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, α (n : ℤ) * ((n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)

/-- Item 8 (line 892): one explicit value of `Q^{ξ,maj}`, on a small data set where exactly one summand of its sum
is not zero. One band `{3, 5}` (so `V = 1/3 + 1/5 = 8/15` and `A_T = {3, 5}`), `Y = 1`, `η(y) = y`,
`ψ_1 = 1_{u = 2}`, `L = 1`, `A_0 = 0` (then `M_ν = [0, 1)` and `∫_{M_ν} e(θ n) dθ = 1_{n = 0}`), `ν = 1`, `M = 2`,
`N = 1/2` (so `m, r ∈ [1, 4]` and `k = s = 1`), `ξ(3) = i` and `ξ(p) = 1` otherwise, `α_2 = 1`, `α_4 = 1 + i`,
`α_m = 0` otherwise, `β_1 = 1`, `β_n = 0` otherwise. The only summand that is not zero is `a = 3`, `b = 5`, `m = 2`,
`r = 4`, `k = s = 1`: there `t = bmk - ars = -2 = ν(a - b)` and `ψ_1(-(t/Y)/ν) = ψ_1(2) = 1`, and it equals
`ξ(3) conj(ξ(5)) η(3) η(5) α_2 conj(α_4) = i · 1 · 15 · 1 · (1 - i) = 15 + 15i`. So
`Q^{ξ,maj} = (15/8)^2 (15 + 15i) = (3375/64)(1 + i)`. The mirror term `a = 5`, `b = 3`, `m = 4`, `r = 2` has
`ψ_1(-2) = 0`, and the diagonal `a = b`, `m = r` has `ψ_1(0) = 0`. The value is not real, so it changes under each of
these misreadings: `conj` on `ξ(a)` instead of `ξ(b)` (value `-(3375/64)(1 + i)`), `conj` on `α_m` instead of `α_r`
(`(3375/64)(-1 + i)`), the opposite sign in the argument of `ψ_1` (`(3375/64)(1 - i)`), `t = amk - brs` (`0`). -/
def QMajValue : Prop :=
  ∀ (X : Data) (k : Kern), X.K = 1 → (∀ i : Fin X.K, X.band i = {3, 5}) →
    k.Y = 1 → k.η = (fun y : ℝ => y) → k.ψ1 = (fun u : ℝ => if u = 2 then 1 else 0) →
    QMaj X k 1 0 1 2 (1 / 2) (fun p : ℕ => if p = 3 then Complex.I else 1)
      (fun m : ℤ => if m = 2 then 1 else if m = 4 then 1 + Complex.I else 0)
      (fun n : ℤ => if n = 1 then 1 else 0) = 3375 / 64 * (1 + Complex.I)

/-- (added) The data of `QMajValue` exist, so `QMajValue` is not vacuous. -/
def QMajFixture : Prop :=
  (∃ X : Data, X.K = 1 ∧ ∀ i : Fin X.K, X.band i = {3, 5}) ∧
    ∃ k : Kern, k.Y = 1 ∧ k.η = (fun y : ℝ => y) ∧ k.ψ1 = (fun u : ℝ => if u = 2 then 1 else 0)

/-- (added, line 889) The role of `ν` and of the half-width `2 L^{A_0}/Y`: at `L = 1`, `A_0 = 0` (one denominator,
`kk = 1`) and `Y = 100` (half-width `1/50`), `1/2 ∉ M_ν` for `ν = 1`, but `1/2 ∈ M_ν` for `ν = 2`
(since `-2 · 1/2 ≡ 0`). -/
def M1nuNu : Prop :=
  (1 / 2 : ℝ) ∉ M1nu 1 0 100 1 ∧ (1 / 2 : ℝ) ∈ M1nu 1 0 100 2

/-- (added, line 889) At `L = 1`, `A_0 = 0`, `Y = 1` the arcs cover the circle: for every `ν`, `M_ν = [0, 1)`, of
measure `1`, and `∫_{M_ν} e(θ n) dθ = 1_{n = 0}`. -/
def M1nuFull : Prop :=
  ∀ ν : ℤ, M1nu 1 0 1 ν = Set.Ico (0 : ℝ) 1 ∧
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu 1 0 1 ν) = 1 ∧
    ∀ n : ℤ, cmpNu 1 0 1 ν n = if n = 0 then 1 else 0

/-- (added, line 889) One exact measure: at `L = 1`, `A_0 = 0`, `Y = 100`, `ν = 1`,
`M_ν = [0, 1/50] ∪ [49/50, 1)`, of measure `1/25 = 4 L^{3A_0}/Y`, so the bound `ArcMeas` holds there with equality. -/
def M1nuMeas : Prop :=
  M1nu 1 0 100 1 = Set.Icc (0 : ℝ) (1 / 50) ∪ Set.Ico (49 / 50 : ℝ) 1 ∧
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu 1 0 100 1) = 1 / 25

/-- (added, line 1041) More values of `s_0`: for `q = 6`, `s_0(72) = 72`, `s_0(1) = 1` and `s_0(0) = 1` (empty
product); for `q = 1`, `s_0(20) = 1`; for `q = 12`, `s_0(20) = 4` (only the primes of `q` matter). -/
def S0More : Prop :=
  s0Part 6 72 = 72 ∧ s0Part 6 1 = 1 ∧ s0Part 6 0 = 1 ∧ s0Part 1 20 = 1 ∧ s0Part 12 20 = 4

/-- (added, line 1041) The split `m = s_0 m_1` at `m = 20`, `q = 6`: `s = 4` is the only natural that divides `20`,
has all its prime factors dividing `6`, and leaves `20/s` prime to `6`. The filter of `Mal`
(`s ∣ m ∧ (m/s, q) = 1`) alone also holds at `s = 20`, whose prime `5` does not divide `6`, and fails at `s = 2`: so the
condition on the primes of `s_0` (a hypothesis of `ArcIntBody`) is what makes `s_0` unique. -/
def S0Unique20 : Prop :=
  (∀ s : ℕ, (s ∣ 20 ∧ (∀ p ∈ s.primeFactors, p ∣ 6) ∧ Nat.Coprime (20 / s) 6) ↔ s = 4) ∧
    (20 ∣ 20 ∧ Nat.Coprime (20 / 20) 6) ∧ ¬ (2 ∣ 20 ∧ Nat.Coprime (20 / 2) 6)

/-- The pins of step 1: items 1-8 of the stage goal in order, then the added ones. -/
def Pins : Prop :=
  ZeroMem ∧ SubIco ∧ HnuDiag ∧ QMajZero ∧ S0Values ∧ CharExp5 ∧ MalPlain ∧ QMajValue ∧
    QMajFixture ∧ M1nuNu ∧ M1nuFull ∧ M1nuMeas ∧ S0More ∧ S0Unique20

end ArcsFold.MajFoldPins
end


-- 原模块 MajFoldPlan
section
/-!
Statements only. the paper lines 889-892 and 1041-1081.
All declarations below have codomain Prop. The local function G is the finite
sum of QMaj with cmpNu replaced by its integrand, with the same integer ranges.
There are no proofs, no old-chain imports, and no use of UniformFit.
The definition of the q-supported part is imported from MajFoldPins.
-/

namespace ArcsFold.ArcsMJ

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- Line 1041, step (2): exact real parametrization, including the signed phase. -/
def ArcParam : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → ν ≠ 0 →
    ∀ θ ∈ M1nu L A0 Y ν,
      ∃ (kk : ℕ) (h n : ℤ) (q : ℕ) (h' : ℤ) (lam : ℝ),
        1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
        |-(ν : ℝ) * θ - (h : ℝ) / kk - n| ≤ 2 * L ^ A0 / Y ∧
        q = ν.natAbs * kk ∧ 1 ≤ q ∧ (q : ℝ) ≤ |(ν : ℝ)| * L ^ A0 ∧
        θ = (h' : ℝ) / q + lam / Y ∧
        |lam| ≤ 2 * L ^ A0 / |(ν : ℝ)| ∧ |lam| ≤ 2 * L ^ A0 ∧
        |(ν : ℝ) * lam| ≤ 2 * L ^ A0 ∧
        ∀ (t a b : ℤ),
          Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
            Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν * (a - b)) / q : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ))

/-- Lines 889-892, step (1): integral identity and the supremum bound.
No smoothness is needed here: all appearances of the cutoffs are finite constants. -/
def QMajIntegral : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
  let G : ℝ → ℂ := fun θ =>
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ a : Tup X, ∑ b : Tup X,
        sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
          ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                  ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
  MeasurableSet (M1nu L A0 k.Y ν) ∧ volume (M1nu L A0 k.Y ν) < ⊤ ∧ Continuous G ∧
    IntegrableOn G (M1nu L A0 k.Y ν) ∧
    BddAbove ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) ∧
    QMaj X k L A0 ν M N ξ α β = ∫ θ in M1nu L A0 k.Y ν, G θ ∧
    ‖QMaj X k L A0 ν M N ξ α β‖ ≤
      volume.real (M1nu L A0 k.Y ν) * sSup ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) ∧
    ∀ B : ℝ, 0 ≤ B → (∀ θ ∈ M1nu L A0 k.Y ν, ‖G θ‖ ≤ B) →
      ‖QMaj X k L A0 ν M N ξ α β‖ ≤ volume.real (M1nu L A0 k.Y ν) * B

/-- Line 1041: the unique q-supported part of a positive integer, with all finite
partial sums bounded by the Euler product, then 4^omega(q), then q^2. -/
def S0Split : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (∀ m : ℕ, 1 ≤ m →
      let s0 := ArcsFold.ArcsMJ.s0Part q m
      1 ≤ s0 ∧ s0 ∣ m ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧
        Nat.Coprime (m / s0) q ∧ 1 ≤ m / s0 ∧ s0 * (m / s0) = m ∧
        ∀ d : ℕ, 1 ≤ d → d ∣ m → (∀ p ∈ d.primeFactors, p ∣ q) →
          Nat.Coprime (m / d) q → d = s0) ∧
    Summable (fun d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} =>
      (Real.sqrt (d.val : ℝ))⁻¹) ∧
    (∑' d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q},
      (Real.sqrt (d.val : ℝ))⁻¹) =
        (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ∧
    (∀ B : ℕ,
      (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
        (Real.sqrt (d : ℝ))⁻¹) ≤
          ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ∧
    (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card ∧
    (4 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ (2 : ℕ)

/-- Line 1041: six unit groups. The boundedness of f is essential for |c| <= 1.
Coordinates 0,1,2,3,4,5 are a,b,m_1,k,r_1,s. No coprimality is imposed on m itself. -/
def CharExpand : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ f : (Fin 6 → (ZMod q)ˣ) → ℂ,
    (∀ u, ‖f u‖ ≤ 1) →
    ∃ (S : Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      S.card ≤ q ^ (6 : ℕ) ∧ (∀ χ ∈ S, ‖c χ‖ ≤ 1) ∧
      ∀ u : Fin 6 → (ZMod q)ˣ,
        f u = ∑ χ ∈ S, c χ * ∏ i : Fin 6, χ i (u i : ZMod q)

/-- Lines 1054-1057: the two prime twists, applied only to squarefree tuple products. -/
def SigChar : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (n : ℕ), Squarefree n →
    sig (fun p => ξ p * χ (p : ZMod q)) n = sig ξ n * χ (n : ZMod q) ∧
    sig (fun p => (starRingEnd ℂ) (ξ p) * χ (p : ZMod q)) n =
      (starRingEnd ℂ) (sig ξ n) * χ (n : ZMod q)

/-- Lines 1055-1057: Adm's actual support and its conjugation invariance.
Port of ArcL2, ArcL2Pins.AdmConj/AdmSize, over the ArcsFold definitions. -/
def AdmConj : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α →
    Adm x κ M (fun m => (starRingEnd ℂ) (α m))

/-- Line 1043: support and size consequences of the actual Adm definition. -/
def AdmSupport : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- Lines 1043-1066, step (4): fixed q,s_0,s_0' and a product of six characters.
The inversion witness is the one supplied by ArcIntFit. All integrability needed
for this identity and the finite-sum/Fubini exchanges is also in the conclusion.
The integral coordinates are (s,t). The rational phase has already been expanded. -/
def KernelSum : Prop :=
  ∀ (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χa χb χm χk χr χs : DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ),
    0 < Y → 0 < M → 0 < N → ν ≠ 0 → 1 ≤ q →
    1 ≤ d → (∀ p ∈ d.primeFactors, p ∣ q) →
    1 ≤ d' → (∀ p ∈ d'.primeFactors, p ∣ q) →
    (∀ i : Fin X.K, 0 < Vb X i) →
    (∀ a : Tup X, Squarefree (aval a)) →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
    Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) →
    (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
        ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
          F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
            (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) →
    let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
      Qp X Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
        M N q d χm χk α β t *
      Qp X Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
        M N q d' χr χs (fun m => (starRingEnd ℂ) (α m))
          (fun n => (starRingEnd ℂ) (β n)) (s - t) *
      ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
    (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      let J : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
        (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
      Integrable (fun p : ℝ × ℝ => J p.1 p.2) ∧
        (∀ᵐ s : ℝ, Integrable (J s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, J s t)) ∧
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
    (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
    (∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        χa (aval a : ZMod q) * χb (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                χm ((m.toNat / d : ℕ) : ZMod q) * χk (kk : ZMod q) *
                χr ((r.toNat / d' : ℕ) : ZMod q) * χs (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ) ^ (2 : ℕ) *
        ((Y * M * N : ℝ) : ℂ) ^ (2 : ℕ) * ((M * N : ℝ) : ℂ)⁻¹ *
          ∫ s : ℝ, ∫ t : ℝ, H s t

/-- Lines 1041-1081, pointwise conclusion, already summed over q-supported parts
and characters. The exponent is -E-3*A0, so ArcMeas supplies the remaining factor.
Cflat0 is before nu. The positive pointwise constant Cp and x0 are after nu. -/
def ArcPointBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E →
    0 < cY → 0 < cθ → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, A0 + 2 ≤ Cflat0 ∧
      ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ Cp x0 : ℝ, 0 < Cp ∧ Real.exp 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
            (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
            RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
            (∀ i : Fin X.K, v0 ≤ Vb X i) →
            x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
            (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
              ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
            (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
            let G : ℝ → ℂ := fun θ =>
                ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
                  ∑ a : Tup X, ∑ b : Tup X,
                    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
                      ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
                      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                          let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
                          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                            (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) *
                            Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                              ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
            ∀ θ0 ∈ M1nu (Real.log x) A0 k.Y ν,
              ‖G θ0‖ ≤ Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))

/-- Lines 1041-1081: algebraic reduction plus the two supplied analytic inputs.
In its proof use A = E + 13*A0 + 10 and Bq = Bd = A0+1 in ArcIntBody FIRST.
After nu is fixed, apply ArcIntFit to psi0(u) = psi(-u/nu), Bd and that j.
UniformFit is neither an input nor an imported declaration. -/
def ArcPoint : Prop :=
  ArcParam → S0Split → CharExpand → SigChar → AdmConj → AdmSupport → KernelSum →
    ArcIntFit → ArcIntBody → ArcPointBody

/-- Lines 889-892, 1081: integrate the pointwise bound and apply ArcMeas.
Choose Ch = 4*Cp, after nu; keep the Cflat0 of ArcPointBody, before nu. -/
def MajAssembly : Prop := QMajIntegral → ArcPointBody → ArcMeas → MajBody

/-- Line 889 (M_nu), line 1041: positive Lebesgue measure, not merely membership of 0. -/
def ArcsNonEmpty : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → ν ≠ 0 →
    0 < volume.real (M1nu L A0 Y ν)

end ArcsFold.ArcsMJ
end


-- 原模块 APSplit839
section
namespace ArcPointGate839.Split
open ArcsFold.ArcsMJ

noncomputable def parts (q B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q)

theorem split_filter (hsplit : S0Split) (q B n : ℕ) (hq : 1 ≤ q)
    (hn : 1 ≤ n) (hnB : n ≤ B) (f : ℕ → ℂ) :
    (∑ d ∈ parts q B, if d ∣ n ∧ Nat.Coprime (n / d) q then f d else 0) =
      f (s0Part q n) := by
  classical
  obtain ⟨hs, hsdvd, hsprime, hscop, hsquot, hsmul, hunique⟩ := (hsplit q hq).1 n hn
  have hmem : s0Part q n ∈ parts q B := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hs, (Nat.le_of_dvd (by omega) hsdvd).trans hnB⟩, hsprime⟩
  rw [Finset.sum_eq_single (s0Part q n)]
  · exact ite_eq_left ⟨hsdvd, hscop⟩
  · intro d hd hds
    by_cases hm : d ∣ n ∧ Nat.Coprime (n / d) q
    · have heq := hunique d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 hm.1
        (Finset.mem_filter.mp hd).2 hm.2
      exact (hds heq).elim
    · simp only [hm, ite_false]
  · exact fun hnot => (hnot hmem).elim

theorem split_sum {ι : Type*} (I : Finset ι) (n : ι → ℕ) (f : ℕ → ι → ℂ)
    (hsplit : S0Split) (q B : ℕ) (hq : 1 ≤ q)
    (hn : ∀ i ∈ I, 1 ≤ n i) (hB : ∀ i ∈ I, n i ≤ B) :
    (∑ i ∈ I, f (s0Part q (n i)) i) =
      ∑ d ∈ parts q B, ∑ i ∈ I,
        if d ∣ n i ∧ Nat.Coprime (n i / d) q then f d i else 0 := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ d ∈ parts q B,
        if d ∣ n i ∧ Nat.Coprime (n i / d) q then f d i else 0 :=
      Finset.sum_congr rfl (fun i hi => (split_filter hsplit q B (n i) hq (hn i hi) (hB i hi) (fun d => f d i)).symm)
    _ = _ := Finset.sum_comm

theorem integer_range (M : ℝ) (hM : 0 ≤ M) (m : ℤ)
    (hm : m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋) :
    1 ≤ m.toNat ∧ m.toNat ≤ ⌊2 * M⌋₊ := by
  have hm' := Finset.mem_Icc.mp hm
  constructor
  · omega
  · apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * M)).mpr
    have heq : (m.toNat : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    rw [heq]
    exact (by exact_mod_cast hm'.2 : (m : ℝ) ≤ (⌊2 * M⌋ : ℤ)).trans (Int.floor_le _)

end ArcPointGate839.Split
end


-- 原模块 APThreshold839
section
namespace ArcPointGate839.Threshold
open ArcsFold.ArcsMJ ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd Filter

theorem power_le_exp_eventually (a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ Real.exp (L ^ δ) := by
  have h := ((isLittleO_log_rpow_atTop hδ).const_mul_left a).eventuallyLE
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L h hL
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  calc
    Real.log L * a ≤ |a * Real.log L| := by simpa [mul_comm] using le_abs_self (a * Real.log L)
    _ ≤ L ^ δ := by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le δ)] using h

theorem thresholds (A0 κ : ℝ) (hκ : κ < 1) (ν : ℤ) :
    ∃ x0 : ℝ, Real.exp 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      2 ≤ Real.log x ∧ |(ν : ℝ)| ≤ Real.log x ∧
      Real.log x ^ (A0 + 1) ≤ Real.exp (Real.log x ^ (1 - κ)) := by
  have h := Real.tendsto_log_atTop.eventually (power_le_exp_eventually (A0 + 1) (1 - κ) (by linarith))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 |(ν : ℝ)|))
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and hL)
  refine ⟨max (Real.exp 1) a, le_max_left _ _, fun x hx => ?_⟩
  have hs := ha x ((le_max_right _ _).trans hx)
  exact ⟨(le_max_left _ _).trans hs.2, (le_max_right _ _).trans hs.2, hs.1⟩

theorem arc_scales (L A0 Cflat : ℝ) (ν : ℤ) (q : ℕ) (lam : ℝ)
    (hL : 2 ≤ L) (hν : |(ν : ℝ)| ≤ L) (hC : A0 + 2 ≤ Cflat)
    (hq : (q : ℝ) ≤ |(ν : ℝ)| * L ^ A0)
    (hlam : |lam| ≤ 2 * L ^ A0) (hμ : |(ν : ℝ) * lam| ≤ 2 * L ^ A0) :
    (q : ℝ) ≤ L ^ (A0 + 1) ∧ |lam| ≤ L ^ (A0 + 1) ∧
      |(ν : ℝ) * lam| ≤ L ^ (A0 + 1) ∧
      |-(ν : ℝ) * lam| ≤ L ^ (A0 + 1) ∧ (q : ℝ) < L ^ Cflat := by
  have hLp : 0 < L := by linarith
  have hadd : L ^ (A0 + 1) = L ^ A0 * L := by rw [Real.rpow_add hLp, Real.rpow_one]
  have htwo : 2 * L ^ A0 ≤ L ^ (A0 + 1) := by
    rw [hadd]
    nlinarith [Real.rpow_pos_of_pos hLp A0]
  have hq' : (q : ℝ) ≤ L ^ (A0 + 1) := by
    rw [hadd]
    exact hq.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hν (Real.rpow_nonneg hLp.le A0))
  refine ⟨hq', hlam.trans htwo, hμ.trans htwo, ?_, ?_⟩
  · simpa only [neg_mul, abs_neg] using hμ.trans htwo
  · exact hq'.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith))

theorem band_prime_above_q (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ Cflat cY L : ℝ) (X : Data) (hX : X.K = K0) (k : Kern)
    (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hL : 0 < L)
    (q : ℕ) (hq : (q : ℝ) < L ^ Cflat) (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    (q : ℝ) < p := by
  have hband := congrArg (fun S : Finset ℕ => p ∈ S) (hb.1 i)
  have hp' : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  have hp'' : p ∈ (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := hband.mp hp'
  have hlow : L ^ Cflat ≤ Real.exp (X.w i) := by
    rw [Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hb.2.2.1 i)
  exact (hq.trans_le hlow).trans (Finset.mem_filter.mp hp'').2.2

end ArcPointGate839.Threshold
end


-- 原模块 APUnits839
section
namespace ArcPointGate839.Units
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd

theorem spaced_separation (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hp : ∀ i, 0 < w i) (hs : ∀ i j : Fin K, i.val + 1 = j.val → 8 * c * w i ≤ w j) :
    ∀ i j : Fin K, i < j → c * w i < w j := by
  have hstep (i j : Fin K) (hij : i.val + 1 = j.val) : c * w i < w j := by
    have hcw : 0 < c * w i := mul_pos (by linarith) (hp i)
    linarith [hs i j hij]
  cases K with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have hm : Monotone w := Fin.monotone_iff_le_succ.mpr (fun i => by
      have hwi : w i.castSucc ≤ c * w i.castSucc := by nlinarith [hp i.castSucc]
      exact hwi.trans (hstep i.castSucc i.succ rfl).le)
    intro i j hij
    let l : Fin (n + 1) := ⟨i.val + 1, by have hj := j.isLt; change i.val < j.val at hij; omega⟩
    exact (hstep i l rfl).trans_le (hm (by change i.val + 1 ≤ j.val; exact hij))

theorem tuple_squarefree (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ Cflat cY L : ℝ) (X : Data) (hX : X.K = K0) (k : Kern)
    (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hc : 2 ≤ c) (hC : 0 < Cflat)
    (hL : 1 < L) (a : Tup X) : Squarefree (aval a) := by
  have hw (i : Fin X.K) : 0 < X.w i :=
    (mul_pos hC (Real.log_pos hL)).trans_le (hb.2.2.1 i)
  have hsep := spaced_separation X.K X.w c (by linarith) hw hb.2.1
  have hmem (i : Fin X.K) :
      (a i).val ∈ (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
    rw [← hb.1 i]
    exact (Finset.mem_filter.mp (a i).property).1
  have hu (i : Fin X.K) : ((a i).val : ℝ) ≤ Real.exp (c * X.w i) :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hmem i)).1))
  have hl (i : Fin X.K) : Real.exp (X.w i) < ((a i).val : ℝ) :=
    (Finset.mem_filter.mp (hmem i)).2.2
  have hd (i j : Fin X.K) (hij : i ≠ j) : (a i).val ≠ (a j).val := by
    intro he
    have he' : ((a i).val : ℝ) = (a j).val := by exact_mod_cast he
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hexp := Real.exp_lt_exp.mpr (hsep i j hij)
      linarith [hu i, hl j]
    · have hexp := Real.exp_lt_exp.mpr (hsep j i hji)
      linarith [hu j, hl i]
  have hp (i : Fin X.K) : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  change Squarefree (∏ i : Fin X.K, (a i).val)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    change IsRelPrime (a i).val (a j).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hd i j hij)
  · intro i _
    exact (hp i).squarefree

theorem tuple_coprime (X : Data) (q : ℕ) (hq : 1 ≤ q)
    (hlarge : ∀ i : Fin X.K, ∀ p ∈ P X i, q < p) (a : Tup X) :
    Nat.Coprime (aval a) q := by
  change Nat.Coprime (∏ i : Fin X.K, (a i).val) q
  apply Nat.Coprime.prod_left
  intro i _
  apply (Nat.Prime.coprime_iff_not_dvd (Finset.mem_filter.mp (a i).property).2).mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) (hlarge i (a i).val (a i).property)

theorem sifted_coprime (q : ℕ) (hq : 1 ≤ q) (Z : ℝ) (hqZ : (q : ℝ) ≤ Z)
    (n : ℤ) (hn : 0 ≤ n)
    (hs : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ n) :
    Nat.Coprime n.toNat q := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpq hpn
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) hpq
  have hpZ : (p : ℝ) ≤ Z := hpqR.trans hqZ
  apply hs p hp hpZ
  have hcast : (p : ℤ) ∣ (n.toNat : ℤ) := by exact_mod_cast hpn
  simpa only [Int.toNat_of_nonneg hn] using hcast

end ArcPointGate839.Units
end


-- 原模块 APCertificate839
section
namespace ArcPointGate839.Certificate
theorem exponent_certificate (A0 E : Real) :
    10 * (A0 + 1) - (E + 13 * A0 + 10) = -(E + 3 * A0) := by ring
theorem prefactor_certificate (P Y M N : Complex) :
    P^2 * (Y*M*N)^2 = P^2 * (M*N) * (Y^2*M*N) := by ring
end ArcPointGate839.Certificate
end


-- 原模块 APSum839
section
namespace ArcPointGate839.Sum
open ArcsFold.ArcsMJ Complex

theorem finite_mass (h : S0Split) (q B : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
      (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2 := by
  obtain ⟨_, _, _, hfinite, hfour, hq2⟩ := h q hq
  exact ((hfinite B).trans hfour).trans hq2

theorem weighted_sum {ι : Type*} [DecidableEq ι]
    (q : ℕ) (D E : Finset ℕ) (S : ℕ → ℕ → Finset ι)
    (c Z : ℕ → ℕ → ι → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hD : (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hE : (∑ e ∈ E, (Real.sqrt (e : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hcard : ∀ d ∈ D, ∀ e ∈ E, (S d e).card ≤ q^6)
    (hc : ∀ d ∈ D, ∀ e ∈ E, ∀ i ∈ S d e, ‖c d e i‖ ≤ 1)
    (hZ : ∀ d ∈ D, ∀ e ∈ E, ∀ i ∈ S d e,
      ‖Z d e i‖ ≤ H / Real.sqrt ((d : ℝ) * e)) :
    ‖∑ d ∈ D, ∑ e ∈ E, ∑ i ∈ S d e, c d e i * Z d e i‖ ≤ H * (q : ℝ)^10 := by
  have hw (d : ℕ) : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hz (d e : ℕ) (hd : d ∈ D) (he : e ∈ E) (i : ι) (hi : i ∈ S d e) :
      ‖c d e i * Z d e i‖ ≤ H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ := by
    calc
      _ = ‖c d e i‖ * ‖Z d e i‖ := norm_mul _ _
      _ ≤ 1 * (H / Real.sqrt ((d : ℝ) * e)) :=
        mul_le_mul (hc d hd e he i hi) (hZ d hd e he i hi) (norm_nonneg _) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), div_eq_mul_inv, mul_inv_rev]; ring
  have hin (d e : ℕ) (hd : d ∈ D) (he : e ∈ E) :
      ‖∑ i ∈ S d e, c d e i * Z d e i‖ ≤
        (q : ℝ)^6 * H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ := by
    calc
      _ ≤ ∑ i ∈ S d e, ‖c d e i * Z d e i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S d e, H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun i hi => hz d e hd he i hi)
      _ = ((S d e).card : ℝ) * (H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹) := by simp
      _ ≤ ((q : ℝ)^6) * (H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd e he)
          (mul_nonneg (mul_nonneg hH (hw d)) (hw e))
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ D, ‖∑ e ∈ E, ∑ i ∈ S d e, c d e i * Z d e i‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ E, ‖∑ i ∈ S d e, c d e i * Z d e i‖ :=
      Finset.sum_le_sum (fun d _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ E,
        (q : ℝ)^6 * H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ :=
      Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => hin d e hd he))
    _ = (q : ℝ)^6 * H * (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) *
        (∑ e ∈ E, (Real.sqrt (e : ℝ))⁻¹) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ (q : ℝ)^6 * H * (q : ℝ)^2 * (q : ℝ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity) hH)) hE
        (Finset.sum_nonneg (fun e _ => hw e)) (by positivity)
    _ = H * (q : ℝ)^10 := by ring

theorem exponent_budget (L A0 E : ℝ) (hL : 0 < L) :
    (L ^ (A0 + 1)) ^ (10 : ℕ) * L ^ (-(E + 13 * A0 + 10)) =
      L ^ (-(E + 3 * A0)) := by
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
  congr 1
  convert ArcPointGate839.Certificate.exponent_certificate A0 E using 1 <;> ring

theorem q_budget (L A0 E : ℝ) (q : ℕ) (hL : 0 < L)
    (hq : (q : ℝ) ≤ L ^ (A0 + 1)) :
    (q : ℝ)^10 * L ^ (-(E + 13 * A0 + 10)) ≤ L ^ (-(E + 3 * A0)) := by
  calc
    _ ≤ (L ^ (A0 + 1))^10 * L ^ (-(E + 13 * A0 + 10)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 10) (by positivity)
    _ = _ := exponent_budget L A0 E hL

end ArcPointGate839.Sum
end


-- 原模块 APNormalize839
section
namespace ArcPointGate839.Normalize
open Complex

theorem prefactor_cancel {ι : Type*} [Fintype ι] (V : ι → ℝ) (Y M N : ℝ)
    (hV : ∀ i, 0 < V i) (hM : M ≠ 0) (hN : N ≠ 0) :
    ((∏ i, V i ^ 2 : ℝ) : ℂ)⁻¹ *
      (((∏ i, V i : ℝ) : ℂ)^2 * ((Y * M * N : ℝ) : ℂ)^2 * ((M * N : ℝ) : ℂ)⁻¹) =
        ((Y^2 * M * N : ℝ) : ℂ) := by
  have hP : (∏ i, V i : ℝ) ≠ 0 := (Finset.prod_pos (fun i _ => hV i)).ne'
  have hPc : ((∏ i, V i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [Finset.prod_pow]
  push_cast at hPc ⊢
  field_simp [hPc, hMc, hNc]
  <;> ring

theorem assembled_bound {ι : Type*} [DecidableEq ι]
    (q : ℕ) (D Eset : Finset ℕ) (S : ℕ → ℕ → Finset ι)
    (c Z : ℕ → ℕ → ι → ℂ) (L A0 E Y M N K CF : ℝ) (g : ℂ)
    (hL : 0 < L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K) (hCF : 0 ≤ CF)
    (hq : (q : ℝ) ≤ L^(A0+1))
    (hD : (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hEset : (∑ e ∈ Eset, (Real.sqrt (e : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hcard : ∀ d ∈ D, ∀ e ∈ Eset, (S d e).card ≤ q^6)
    (hc : ∀ d ∈ D, ∀ e ∈ Eset, ∀ i ∈ S d e, ‖c d e i‖ ≤ 1)
    (hZ : ∀ d ∈ D, ∀ e ∈ Eset, ∀ i ∈ S d e,
      ‖Z d e i‖ ≤ K * CF * L^(-(E + 13*A0 + 10)) / Real.sqrt ((d : ℝ) * e))
    (hg : g = ((Y^2 * M * N : ℝ) : ℂ) *
      ∑ d ∈ D, ∑ e ∈ Eset, ∑ i ∈ S d e, c d e i * Z d e i) :
    ‖g‖ ≤ (K * CF) * (Y^2 * M * N) * L^(-(E + 3*A0)) := by
  have hYMN : 0 ≤ Y^2 * M * N := mul_nonneg (mul_nonneg (sq_nonneg Y) hM) hN
  rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hYMN]
  have hsum := ArcPointGate839.Sum.weighted_sum q D Eset S c Z
    (K * CF * L^(-(E + 13*A0 + 10))) (by positivity) hD hEset hcard hc hZ
  calc
    _ ≤ (Y^2 * M * N) * ((K * CF * L^(-(E + 13*A0 + 10))) * (q : ℝ)^10) :=
      mul_le_mul_of_nonneg_left hsum hYMN
    _ = (K * CF) * (Y^2 * M * N) * ((q : ℝ)^10 * L^(-(E + 13*A0 + 10))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ArcPointGate839.Sum.q_budget L A0 E q hL hq) (by positivity)

end ArcPointGate839.Normalize
end


-- 原模块 APFit839
section
namespace ArcPointGate839.Fit
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory

theorem psi_rescale (ψ : ℝ → ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ψ (-u / (ν : ℝ))) ∧
      HasCompactSupport (fun u => ψ (-u / (ν : ℝ))) := by
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun u => -u / (ν : ℝ)
      invFun := fun u => -(ν : ℝ) * u
      left_inv := by intro u; field_simp
      right_inv := by intro u; field_simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  constructor
  · exact hs.comp (contDiff_id.neg.div_const _)
  · exact hc.comp_homeomorph e

theorem twist_bounds (q : ℕ) [NeZero q] (χa χb : DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) :
    (∀ p : ℕ, ‖(starRingEnd ℂ) (ξ p) * χb (p : ZMod q)‖ ≤ 1) ∧
    (∀ p : ℕ, ‖ξ p * χa (p : ZMod q)‖ ≤ 1) := by
  constructor
  · intro p
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hξ p) (χb.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro p
    rw [norm_mul]
    exact (mul_le_mul (hξ p) (χa.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem beta_conj (N B : ℝ) (β : ℤ → ℂ)
    (hs : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hb : ∀ n : ℤ, ‖β n‖ ≤ B) :
    (∀ n : ℤ, (starRingEnd ℂ) (β n) ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) ∧
    (∀ n : ℤ, ‖(starRingEnd ℂ) (β n)‖ ≤ B) := by
  exact ⟨fun n hn => hs n (by simpa using hn), fun n => by simpa using hb n⟩

theorem fit_at_psi_rescale (hf : ArcIntFit) (ψ : ℝ → ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (Bd : ℝ) (hBd : 0 < Bd) (j : ℕ) :
    ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
      x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
      1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
          (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
        Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
            (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
          (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
              Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
            ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  exact hf _ (psi_rescale ψ ν hν hs hc).1 (psi_rescale ψ ν hν hs hc).2 Bd hBd j

end ArcPointGate839.Fit
end


-- 原模块 APAnalytic839
section
namespace ArcPointGate839.Analytic
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory

/-- This verifies the two analytic calls together with the exact twists of KernelSum.
It does not assert the algebraic expansion of G. -/
theorem analytic_inputs (hi : ArcIntBody) (hf : ArcIntFit) (hac : AdmConj)
    (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0)
    (hηs : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hκθ : 2 * θ + 3 * κ < 1)
    (hA0 : 1 ≤ A0) (hC : 0 ≤ C) (hE : 0 < E)
    (hcY : 0 < cY) (hcX : 0 < cX) (hv0 : 0 < v0) :
    ∃ (j : ℕ) (Cflat0 : ℝ), A0 + 2 ≤ Cflat0 ∧
      ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ K CF x0 : ℝ, 0 < K ∧ 0 < CF ∧ Real.exp 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = K0) (k : Kern)
        (M N lam : ℝ) (q : ℕ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        1 ≤ q → (q : ℝ) ≤ |(ν : ℝ)| * Real.log x ^ A0 →
        |lam| ≤ 2 * Real.log x ^ A0 → |(ν : ℝ) * lam| ≤ 2 * Real.log x ^ A0 →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
        (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Real.log x ^ (A0 + 1)) ^ (-(j : ℝ)) *
            (1 + |s| / Real.log x ^ (A0 + 1)) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) ∧
          ∀ (d d' : ℕ) (χa χb χm χk χr χs : DirichletCharacter ℂ q),
            1 ≤ d → (∀ p ∈ d.primeFactors, p ∣ q) →
            1 ≤ d' → (∀ p ∈ d'.primeFactors, p ∣ q) →
            ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
              Qp X k.Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
                M N q d χm χk α β t *
              Qp X k.Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
                M N q d' χr χs (fun m => (starRingEnd ℂ) (α m))
                  (fun n => (starRingEnd ℂ) (β n)) (s - t) *
              ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
              K * CF * Real.log x ^ (-(E + 13 * A0 + 10)) / Real.sqrt ((d : ℝ) * d') := by
  have hκ1 : κ < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  have hBd : 0 < A0 + 1 := by linarith
  have hA : 0 < E + 13 * A0 + 10 := by linarith
  obtain ⟨j, CI, hI⟩ := hi K0 hK0 c κ θ (A0 + 1) (A0 + 1) C
    (E + 13 * A0 + 10) cY cX v0 η0 hη hηs hc hκ hκ1 hθ hθ1 hBd hBd hC hA hcY hcX hv0
  refine ⟨j, max CI (A0 + 2), le_max_right _ _, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨KI, xI, hKI⟩ := hI Cflat ((le_max_left _ _).trans hCf)
  obtain ⟨CF, xF, hCF, hF⟩ := ArcPointGate839.Fit.fit_at_psi_rescale hf ψ ν hν hψ hψc (A0 + 1) hBd j
  obtain ⟨xS, hxS, hS⟩ := ArcPointGate839.Threshold.thresholds A0 κ hκ1 ν
  let xp := max xI (max xF xS)
  refine ⟨max KI 1, CF, xp, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hCF,
    hxS.trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro x hx X hX k M N lam q ξ α β hRoot hv hM hN hMN hq hqν hlam hμ hξ hα hβ hβB
  have hxI : xI ≤ x := (le_max_left _ _).trans hx
  have hxF : xF ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxS' : xS ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hscale := ArcPointGate839.Threshold.arc_scales (Real.log x) A0 Cflat ν q lam
    (hS x hxS').1 (hS x hxS').2.1 ((le_max_right _ _).trans hCf) hqν hlam hμ
  obtain ⟨_, hMNpos, F, hFc, hFd, hFi, hFinv⟩ := hF x M N lam hxF hM hN hscale.2.1
  refine ⟨F, hFc, hFd, hFi, hFinv, ?_⟩
  intro d d' χa χb χm χk χr χs hd hdp hd' hdp'
  letI : NeZero q := ⟨by omega⟩
  have hb := ArcPointGate839.Fit.beta_conj N (Real.log x ^ C) β hβ hβB
  have hMp : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    exact hexp.trans_le (hxS.trans hxS')) _) hM
  have hIbound := hKI x hxI X hX k M N ((ν : ℝ) * lam) (-(ν : ℝ) * lam) CF q d d'
    χm χk χr χs (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
    (fun p => ξ p * χa (p : ZMod q)) α β (fun m => (starRingEnd ℂ) (α m))
    (fun n => (starRingEnd ℂ) (β n)) F hRoot.1 hRoot.2.1 hv hq hscale.1
    hd hdp hd' hdp' hM hN hMN hscale.2.2.1 hscale.2.2.2.1
    (ArcPointGate839.Fit.twist_bounds q χa χb ξ hξ).1 (ArcPointGate839.Fit.twist_bounds q χa χb ξ hξ).2
    hα (hac x κ M α hMp hα) hβ hβB hb.1 hb.2 hFc hFd
  exact hIbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left KI 1) hCF.le)
      (Real.rpow_nonneg (by linarith [(hS x hxS').1]) _)) (Real.sqrt_nonneg _))

end ArcPointGate839.Analytic
end


-- 原模块 APReduction839
section
namespace ArcPointGate839.Reduction
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory
noncomputable section

/-- Literal anonymous G from ArcPointBody, with eta and psi substituted. -/
def G (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℝ → ℂ :=
fun θ =>
                ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
                  ∑ a : Tup X, ∑ b : Tup X,
                    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
                      ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
                      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                          let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
                          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                            (ψ (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                            Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                              ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))

/-- Literal left hand side of KernelSum, coordinates a,b,m1,k,r1,s. -/
def sixTerm (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        (χ 0) (aval a : ZMod q) * (χ 1) (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                (χ 2) ((m.toNat / d : ℕ) : ZMod q) * (χ 3) (kk : ZMod q) *
                (χ 4) ((r.toNat / d' : ℕ) : ZMod q) * (χ 5) (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0

/-- Remaining purely finite identity: phase parametrization, unique smooth part,
unit-group character expansion and reordering the eight finite sums. -/
def Reconstruction : Prop :=
  ∀ (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam θ : ℝ)
    (q : ℕ) (h' : ℤ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    0 < Y → 0 < M → 0 < N → ν ≠ 0 → 1 ≤ q →
    θ = (h' : ℝ) / q + lam / Y →
    (∀ a : Tup X, Nat.Coprime (aval a) q) →
    (∀ n : ℤ, β n ≠ 0 → 0 ≤ n ∧ Nat.Coprime n.toNat q) →
    ∃ (S : ℕ → ℕ → Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      (∀ d d', (S d d').card ≤ q^6) ∧ (∀ d d', ∀ χ ∈ S d d', ‖c d d' χ‖ ≤ 1) ∧
      G X Y M N η0 ψ ν ξ α β θ =
        ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ d ∈ ArcPointGate839.Split.parts q ⌊2*M⌋₊,
        ∑ d' ∈ ArcPointGate839.Split.parts q ⌊2*M⌋₊,
        ∑ χ ∈ S d d', c d d' χ * sixTerm X Y M N η0 ψ ν lam q d d' χ ξ α β

def H (X : Data) (Y M N : ℝ) (η0 : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  F (t / (M * N)) s *
    Qp X Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χ 1 (p : ZMod q))
      M N q d (χ 2) (χ 3) α β t *
    Qp X Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χ 0 (p : ZMod q))
      M N q d' (χ 4) (χ 5) (fun m => (starRingEnd ℂ) (α m))
        (fun n => (starRingEnd ℂ) (β n)) (s - t) *
    ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))

theorem sixTerm_kernel (hks : KernelSum)
    (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N) (hν : ν ≠ 0) (hq : 1 ≤ q)
    (hd : 1 ≤ d) (hdp : ∀ p ∈ d.primeFactors, p ∣ q)
    (hd' : 1 ≤ d') (hdp' : ∀ p ∈ d'.primeFactors, p ∣ q)
    (hV : ∀ i : Fin X.K, 0 < Vb X i) (hsq : ∀ a : Tup X, Squarefree (aval a))
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hα : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hFi : Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1))
    (hInv : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
        ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
          F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
            (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H0 := H X Y M N η0 ν lam q d d' χ ξ α β F
    Integrable (fun p : ℝ × ℝ => H0 p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H0 s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H0 s t) ∧
      sixTerm X Y M N η0 ψ ν lam q d d' χ ξ α β =
        ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((Y*M*N : ℝ) : ℂ)^2 *
          ((M*N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H0 s t := by
  exact (hks X Y M N η0 ψ ν lam q d d' (χ 0) (χ 1) (χ 2) (χ 3) (χ 4) (χ 5)
    ξ α β F hY hM hN hν hq hd hdp hd' hdp' hV hsq hη hα hβ hFi hInv).2.2

end
end ArcPointGate839.Reduction
end


-- 原模块 APChar839
section
namespace ArcPointGate839.Char
open scoped BigOperators
noncomputable section
variable (q : ℕ) [NeZero q]
abbrev U := (ZMod q)ˣ
abbrev V := Fin 6 → U q
abbrev D := Fin 6 → DirichletCharacter ℂ q

def tensor (χ : D q) (u : V q) : ℂ := ∏ i, χ i (u i : ZMod q)
def coeff (f : V q → ℂ) (χ : D q) : ℂ :=
  (Fintype.card (V q) : ℂ)⁻¹ * ∑ u : V q, f u * tensor q χ (fun i => (u i)⁻¹)

lemma one_orthog (u v : U q) :
    (∑ χ : DirichletCharacter ℂ q, χ (u⁻¹ : U q) * χ (v : ZMod q)) =
      if u = v then (Fintype.card (U q) : ℂ) else 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)
  simpa only [ZMod.inv_coe_unit, Units.val_inj, ZMod.card_units_eq_totient] using h

lemma tensor_orthog (u v : V q) :
    (∑ χ : D q, tensor q χ (fun i => (u i)⁻¹) * tensor q χ v) =
      if u = v then (Fintype.card (V q) : ℂ) else 0 := by
  classical
  simp only [tensor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 6) (χ : DirichletCharacter ℂ q) =>
    χ (((u i)⁻¹ : U q) : ZMod q) * χ (v i : ZMod q))]
  simp only [one_orthog]
  by_cases h : u = v
  · subst v
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

theorem expand (f : V q → ℂ) (v : V q) :
    f v = ∑ χ : D q, coeff q f χ * tensor q χ v := by
  classical
  have hcard : (Fintype.card (V q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  calc
    _ = (Fintype.card (V q) : ℂ)⁻¹ *
        ∑ u : V q, f u * (∑ χ : D q, tensor q χ (fun i => (u i)⁻¹) * tensor q χ v) := by
      simp only [coeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = f v := by
      simp only [tensor_orthog, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      field_simp

omit [NeZero q] in
lemma tensor_norm (χ : D q) (u : V q) : ‖tensor q χ u‖ = 1 := by
  simp [tensor, norm_prod, DirichletCharacter.unit_norm_eq_one]

theorem coeff_bound (f : V q → ℂ) (χ : D q) (B : ℝ) (hf : ∀ u, ‖f u‖ ≤ B) :
    ‖coeff q f χ‖ ≤ B := by
  have hc : (0 : ℝ) < Fintype.card (V q) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ‖∑ u : V q, f u * tensor q χ (fun i => (u i)⁻¹)‖ ≤
      (Fintype.card (V q) : ℝ) * B := by
    calc
      _ ≤ ∑ u : V q, ‖f u * tensor q χ (fun i => (u i)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ _u : V q, B := Finset.sum_le_sum (fun u _ => by simpa [norm_mul, tensor_norm] using hf u)
      _ = _ := by simp
  rw [coeff, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  exact (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hsum)

theorem coeff_sup (f : V q → ℂ) (χ : D q) : ‖coeff q f χ‖ ≤ ‖f‖ :=
  coeff_bound q f χ ‖f‖ (fun u => norm_le_pi_norm f u)

theorem count (_hq : 1 ≤ q) : Fintype.card (D q) ≤ q ^ 6 := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  simp only [D, Fintype.card_fun, Fintype.card_fin, hc]
  exact Nat.pow_le_pow_left (Nat.totient_le q) 6


theorem charExpand (f : V q → ℂ) :
    ∃ c : D q → ℂ, (∀ χ, ‖c χ‖ ≤ ‖f‖) ∧
      (∀ u, f u = ∑ χ : D q, c χ * ∏ i, χ i (u i : ZMod q)) ∧
      Fintype.card (D q) ≤ q ^ 6 := by
  refine ⟨coeff q f, coeff_sup q f, expand q f, count q ?_⟩
  exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)

def integerPhase (h' ν : ℤ) (s0 s0' : ℕ) (z : Fin 6 → ℤ) : ℤ :=
  h' * (z 1 * s0 * z 2 * z 3 - z 0 * s0' * z 4 * z 5 - ν * (z 0 - z 1))

def phasePoly (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) : ZMod q :=
  (h' : ZMod q) * ((u 1 : ZMod q) * s0 * (u 2 : ZMod q) * (u 3 : ZMod q) -
    (u 0 : ZMod q) * s0' * (u 4 : ZMod q) * (u 5 : ZMod q) -
    (ν : ZMod q) * ((u 0 : ZMod q) - (u 1 : ZMod q)))

def phase (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) : ℂ :=
  ZMod.stdAddChar (phasePoly q h' ν s0 s0' u)

theorem phase_norm (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) :
    ‖phase q h' ν s0 s0' u‖ = 1 := by
  exact AddChar.norm_apply _ _

theorem phase_lift (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) (z : Fin 6 → ℤ)
    (hz : ∀ i, (z i : ZMod q) = (u i : ZMod q)) :
    phase q h' ν s0 s0' u =
      Complex.exp (2 * Real.pi * Complex.I * (integerPhase h' ν s0 s0' z : ℂ) / (q : ℂ)) := by
  have hpoly : phasePoly q h' ν s0 s0' u = (integerPhase h' ν s0 s0' z : ZMod q) := by
    simp only [phasePoly, integerPhase, Int.cast_mul, Int.cast_sub, Int.cast_natCast, hz]
  rw [phase, hpoly, ZMod.stdAddChar_coe]


end
end ArcPointGate839.Char
end


-- 原模块 APPhase839
section
namespace ArcPointGate839.Phase
open Complex ArcsFold.ArcsMJ

theorem phase_expansion (hce : CharExpand) (q : ℕ) (hq : 1 ≤ q)
    (h' ν : ℤ) (d d' : ℕ) :
    ∃ (S : Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      S.card ≤ q^6 ∧ (∀ χ ∈ S, ‖c χ‖ ≤ 1) ∧
      ∀ z : Fin 6 → ℤ, (∀ i, IsUnit (z i : ZMod q)) →
        Complex.exp (2 * Real.pi * I *
          (((h' * (z 1 * d * z 2 * z 3 - z 0 * d' * z 4 * z 5 -
            ν * (z 0 - z 1)) : ℤ) : ℝ) / q : ℝ)) =
          ∑ χ ∈ S, c χ * ∏ i : Fin 6, χ i (z i : ZMod q) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨S, c, hcard, hc, hexp⟩ := hce q hq (ArcPointGate839.Char.phase q h' ν d d')
    (fun u => (ArcPointGate839.Char.phase_norm q h' ν d d' u).le)
  refine ⟨S, c, hcard, hc, fun z hz => ?_⟩
  let u : Fin 6 → (ZMod q)ˣ := fun i => (hz i).unit
  have hu (i : Fin 6) : (z i : ZMod q) = (u i : ZMod q) := (hz i).unit_spec.symm
  have hp := ArcPointGate839.Char.phase_lift q h' ν d d' u z hu
  have hcast : Complex.exp (2 * Real.pi * I *
          (((h' * (z 1 * d * z 2 * z 3 - z 0 * d' * z 4 * z 5 -
            ν * (z 0 - z 1)) : ℤ) : ℝ) / q : ℝ)) =
      Complex.exp (2 * Real.pi * I * (ArcPointGate839.Char.integerPhase h' ν d d' z : ℂ) / (q : ℂ)) := by
    congr 1
    unfold ArcPointGate839.Char.integerPhase
    push_cast
    ring
  rw [hcast, ← hp, hexp u]
  simp only [hu]

theorem prod_six (q : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q) (z : Fin 6 → ℤ) :
    (∏ i : Fin 6, χ i (z i : ZMod q)) =
      χ 0 (z 0 : ZMod q) * χ 1 (z 1 : ZMod q) * χ 2 (z 2 : ZMod q) *
      χ 3 (z 3 : ZMod q) * χ 4 (z 4 : ZMod q) * χ 5 (z 5 : ZMod q) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  norm_num
  <;> ring

end ArcPointGate839.Phase
end


-- 原模块 APFinite839
section
namespace ArcPointGate839.Finite
open ArcsFold.ArcsMJ Complex
noncomputable section

theorem sum_exchange {ι κ : Type*} (I : Finset ι) (D E : Finset ℕ)
    (S : ℕ → ℕ → Finset κ) (f : ℕ → ℕ → κ → ι → ℂ) :
    (∑ d ∈ D, ∑ e ∈ E, ∑ χ ∈ S d e, ∑ i ∈ I, f d e χ i) =
      ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ E, ∑ χ ∈ S d e, f d e χ i := by
  classical
  calc
    _ = ∑ d ∈ D, ∑ e ∈ E, ∑ i ∈ I, ∑ χ ∈ S d e, f d e χ i :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))
    _ = ∑ d ∈ D, ∑ i ∈ I, ∑ e ∈ E, ∑ χ ∈ S d e, f d e χ i :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem reconstruct_finite (hce : CharExpand) (hsplit : S0Split)
    {ι : Type*} (I : Finset ι) (q B : ℕ) (hq : 1 ≤ q) (h' ν : ℤ)
    (n r : ι → ℕ) (z : ℕ → ℕ → ι → Fin 6 → ℤ) (W : ι → ℂ)
    (hn : ∀ i ∈ I, 1 ≤ n i ∧ n i ≤ B) (hr : ∀ i ∈ I, 1 ≤ r i ∧ r i ≤ B)
    (hu : ∀ i ∈ I, W i ≠ 0 → ∀ j : Fin 6,
      IsUnit (z (s0Part q (n i)) (s0Part q (r i)) i j : ZMod q)) :
    ∃ (S : ℕ → ℕ → Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      (∀ d e, (S d e).card ≤ q^6) ∧ (∀ d e, ∀ χ ∈ S d e, ‖c d e χ‖ ≤ 1) ∧
      (∑ i ∈ I, W i *
        Complex.exp (2 * Real.pi * Complex.I *
          (((ArcPointGate839.Char.integerPhase h' ν (s0Part q (n i)) (s0Part q (r i))
            (z (s0Part q (n i)) (s0Part q (r i)) i) : ℤ) : ℝ) / q : ℝ))) =
        ∑ d ∈ ArcPointGate839.Split.parts q B, ∑ e ∈ ArcPointGate839.Split.parts q B,
        ∑ χ ∈ S d e, c d e χ *
          ∑ i ∈ I, if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧
              (e ∣ r i ∧ Nat.Coprime (r i / e) q) then
            W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0 := by
  classical
  choose S c hcard hc he using fun d e => ArcPointGate839.Phase.phase_expansion hce q hq h' ν d e
  refine ⟨S, c, hcard, hc, ?_⟩
  let D := ArcPointGate839.Split.parts q B
  have hinner (i : ι) (d e : ℕ) :
      (∑ χ ∈ S d e, c d e χ *
        (if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
          then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0)) =
      if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        (if e ∣ r i ∧ Nat.Coprime (r i / e) q then
          W i * ∑ χ ∈ S d e, c d e χ * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) else 0 := by
    by_cases hd : d ∣ n i ∧ Nat.Coprime (n i / d) q
    · by_cases he : e ∣ r i ∧ Nat.Coprime (r i / e) q
      · have hde : (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q) := ⟨hd, he⟩
        simp only [ite_eq_left hd, ite_eq_left he, ite_eq_left hde, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      · have hde : ¬ ((d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)) := fun h => he h.2
        simp only [ite_eq_right hde, mul_zero, Finset.sum_const_zero, ite_eq_left hd, ite_eq_right he]
    · have hde : ¬ ((d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)) := fun h => hd h.1
      simp only [ite_eq_right hde, mul_zero, Finset.sum_const_zero, ite_eq_right hd]
  rw [show (∑ d ∈ D, ∑ e ∈ D, ∑ χ ∈ S d e, c d e χ *
      ∑ i ∈ I, if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
        then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) =
      ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ D, ∑ χ ∈ S d e, c d e χ *
        (if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
          then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) from by
    simp only [Finset.mul_sum]
    exact sum_exchange I D D S _]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  simp_rw [hinner]
  have heCollapse (d : ℕ) :
      (∑ e ∈ D, if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        (if e ∣ r i ∧ Nat.Coprime (r i / e) q then
          W i * ∑ χ ∈ S d e, c d e χ * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) else 0) =
      if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        W i * ∑ χ ∈ S d (s0Part q (r i)), c d (s0Part q (r i)) χ *
          ∏ j : Fin 6, χ j (z d (s0Part q (r i)) i j : ZMod q) else 0 := by
    by_cases hd : d ∣ n i ∧ Nat.Coprime (n i / d) q
    · simp only [ite_eq_left hd]
      exact ArcPointGate839.Split.split_filter hsplit q B (r i) hq (hr i hi).1 (hr i hi).2 _
    · simp only [ite_eq_right hd, Finset.sum_const_zero]
  simp_rw [heCollapse]
  rw [ArcPointGate839.Split.split_filter hsplit q B (n i) hq (hn i hi).1 (hn i hi).2]
  by_cases hW : W i = 0
  · simp [hW]
  · exact congrArg (fun v : ℂ => W i * v)
      (he (s0Part q (n i)) (s0Part q (r i)) (z (s0Part q (n i)) (s0Part q (r i)) i) (hu i hi hW)).symm

end
end ArcPointGate839.Finite
end


-- 原模块 APReconstruct839
section
namespace ArcPointGate839.Reconstruct
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory ArcPointGate839.Reduction
noncomputable section
abbrev Ix (X : Data) := Tup X × Tup X × ℤ × ℤ × ℤ × ℤ

def range6 (X : Data) (M N : ℝ) : Finset (Ix X) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.Icc (1 : ℤ) ⌊2*M⌋ ×ˢ
    (Finset.Icc (1 : ℤ) ⌊2*N⌋ ×ˢ (Finset.Icc (1 : ℤ) ⌊2*M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2*N⌋))))

def coord {X : Data} (d e : ℕ) (j : Ix X) : Fin 6 → ℤ :=
  ![(aval j.1 : ℤ), (aval j.2.1 : ℤ), ((j.2.2.1.toNat / d : ℕ) : ℤ),
    j.2.2.2.1, ((j.2.2.2.2.1.toNat / e : ℕ) : ℤ), j.2.2.2.2.2]

theorem coord0 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 0 = (aval j.1 : ℤ) := rfl
theorem coord1 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 1 = (aval j.2.1 : ℤ) := rfl
theorem coord2 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 2 = ((j.2.2.1.toNat / d : ℕ) : ℤ) := rfl
theorem coord3 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 3 = j.2.2.2.1 := rfl
theorem coord4 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 4 = ((j.2.2.2.2.1.toNat / e : ℕ) : ℤ) := rfl
theorem coord5 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 5 = j.2.2.2.2.2 := rfl

def weight {X : Data} (Y : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (j : Ix X) : ℂ :=
  let a := aval j.1
  let b := aval j.2.1
  let m := j.2.2.1
  let kk := j.2.2.2.1
  let r := j.2.2.2.2.1
  let ss := j.2.2.2.2.2
  let t : ℤ := (b : ℤ)*m*kk - (a : ℤ)*r*ss
  sig ξ a * (starRingEnd ℂ) (sig ξ b) *
    ((η0 ((a : ℝ) / Y) * η0 ((b : ℝ) / Y) : ℝ) : ℂ) *
    (α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
      (ψ (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ)) *
    Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ))

theorem phase_param (Y lam θ : ℝ) (q : ℕ) (h' ν : ℤ)
    (hθ : θ = (h' : ℝ) / q + lam / Y) (t a b : ℤ) :
    Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν*(a-b)) / q : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ)) := by
  rw [hθ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem polynomial (hsplit : S0Split) (q : ℕ) (hq : 1 ≤ q) (h' ν : ℤ)
    (X : Data) (j : Ix X) (hm : 1 ≤ j.2.2.1) (hr : 1 ≤ j.2.2.2.2.1) :
    ArcPointGate839.Char.integerPhase h' ν (s0Part q j.2.2.1.toNat) (s0Part q j.2.2.2.2.1.toNat)
      (coord (s0Part q j.2.2.1.toNat) (s0Part q j.2.2.2.2.1.toNat) j) =
      h' * ((aval j.2.1 : ℤ) * j.2.2.1 * j.2.2.2.1 -
        (aval j.1 : ℤ) * j.2.2.2.2.1 * j.2.2.2.2.2 - ν * ((aval j.1 : ℤ) - aval j.2.1)) := by
  have hdm : ((s0Part q j.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) = j.2.2.1 := by
    have h := ((hsplit q hq).1 j.2.2.1.toNat (by omega)).2.2.2.2.2.1
    have hc : ((s0Part q j.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) = (j.2.2.1.toNat : ℤ) := by exact_mod_cast h
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j.2.2.1)] using hc
  have hdr : ((s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) = j.2.2.2.2.1 := by
    have h := ((hsplit q hq).1 j.2.2.2.2.1.toNat (by omega)).2.2.2.2.2.1
    have hc : ((s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) = (j.2.2.2.2.1.toNat : ℤ) := by exact_mod_cast h
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j.2.2.2.2.1)] using hc
  change h' * ((aval j.2.1 : ℤ) * (s0Part q j.2.2.1.toNat : ℤ) *
    ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) * j.2.2.2.1 -
    (aval j.1 : ℤ) * (s0Part q j.2.2.2.2.1.toNat : ℤ) *
    ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) * j.2.2.2.2.2 -
    ν * ((aval j.1 : ℤ) - aval j.2.1)) = _
  calc
    _ = h' * ((aval j.2.1 : ℤ) *
        ((s0Part q j.2.2.1.toNat : ℤ) * ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ)) * j.2.2.2.1 -
        (aval j.1 : ℤ) * ((s0Part q j.2.2.2.2.1.toNat : ℤ) *
          ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ)) * j.2.2.2.2.2 -
        ν * ((aval j.1 : ℤ) - aval j.2.1)) := by ring
    _ = _ := by rw [hdm, hdr]

theorem reconstruction (hsplit : S0Split) (hce : CharExpand) : Reconstruction := by
  classical
  intro X Y M N η0 ψ ν lam θ q h' ξ α β hY hM hN hν hq hθ htuple hβunit
  let J := range6 X M N
  let n : Ix X → ℕ := fun j => j.2.2.1.toNat
  let r : Ix X → ℕ := fun j => j.2.2.2.2.1.toNat
  let W : Ix X → ℂ := weight Y η0 ψ ν lam ξ α β
  have hmem (j : Ix X) (hj : j ∈ J) :
      j.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ j.2.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
      j.2.2.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ j.2.2.2.2.2 ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ := by
    simpa only [J, range6, Finset.mem_product, Finset.mem_univ, true_and] using hj
  have hn (j : Ix X) (hj : j ∈ J) : 1 ≤ n j ∧ n j ≤ ⌊2*M⌋₊ :=
    ArcPointGate839.Split.integer_range M hM.le _ (hmem j hj).1
  have hr (j : Ix X) (hj : j ∈ J) : 1 ≤ r j ∧ r j ≤ ⌊2*M⌋₊ :=
    ArcPointGate839.Split.integer_range M hM.le _ (hmem j hj).2.2.1
  have hu (j : Ix X) (hj : j ∈ J) (hW : W j ≠ 0) (l : Fin 6) :
      IsUnit (coord (s0Part q (n j)) (s0Part q (r j)) j l : ZMod q) := by
    have hβk : β j.2.2.2.1 ≠ 0 := by
      intro hz
      apply hW
      simp [W, weight, hz]
    have hβs : β j.2.2.2.2.2 ≠ 0 := by
      intro hz
      apply hW
      simp [W, weight, hz]
    have hku : IsUnit (j.2.2.2.1 : ZMod q) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Int.toNat_of_nonneg (hβunit _ hβk).1)
      rw [← hh]
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (hβunit _ hβk).2
    have hsu : IsUnit (j.2.2.2.2.2 : ZMod q) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Int.toNat_of_nonneg (hβunit _ hβs).1)
      rw [← hh]
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (hβunit _ hβs).2
    have hmcu := ((hsplit q hq).1 (n j) (hn j hj).1).2.2.2.1
    have hrcu := ((hsplit q hq).1 (r j) (hr j hj).1).2.2.2.1
    fin_cases l
    · change IsUnit (((aval j.1 : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (htuple j.1)
    · change IsUnit (((aval j.2.1 : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (htuple j.2.1)
    · change IsUnit (((n j / s0Part q (n j) : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr hmcu
    · change IsUnit (j.2.2.2.1 : ZMod q)
      exact hku
    · change IsUnit (((r j / s0Part q (r j) : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr hrcu
    · change IsUnit (j.2.2.2.2.2 : ZMod q)
      exact hsu
  obtain ⟨S, c, hcard, hc, hsum⟩ := ArcPointGate839.Finite.reconstruct_finite hce hsplit J q ⌊2*M⌋₊ hq h' ν
    n r coord W hn hr hu
  refine ⟨S, c, hcard, hc, ?_⟩
  have hflat : G X Y M N η0 ψ ν ξ α β θ =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ J, W j * Complex.exp (2 * Real.pi * I *
        (((ArcPointGate839.Char.integerPhase h' ν (s0Part q (n j)) (s0Part q (r j))
          (coord (s0Part q (n j)) (s0Part q (r j)) j) : ℤ) : ℝ) / q : ℝ)) := by
    unfold G
    congr 1
    simp only [J, range6, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro kk hk
    apply Finset.sum_congr rfl
    intro rr hrr
    apply Finset.sum_congr rfl
    intro ss hs
    dsimp only [W, weight, n, r]
    rw [polynomial hsplit q hq h' ν X (a,b,m,kk,rr,ss)
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hrr).1]
    rw [phase_param Y lam θ q h' ν hθ]
    push_cast
    ring
  have hterm (d e : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q) :
      sixTerm X Y M N η0 ψ ν lam q d e χ ξ α β =
        ∑ j ∈ J, if (d ∣ n j ∧ Nat.Coprime (n j / d) q) ∧
            (e ∣ r j ∧ Nat.Coprime (r j / e) q) then
          W j * ∏ l : Fin 6, χ l (coord d e j l : ZMod q) else 0 := by
    unfold sixTerm
    simp only [J, range6, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro kk hk
    apply Finset.sum_congr rfl
    intro rr hrr
    apply Finset.sum_congr rfl
    intro ss hs
    dsimp only [W, weight, n, r]
    rw [ArcPointGate839.Phase.prod_six]
    by_cases hc : d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q ∧ e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q
    · have hc' : (d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q) ∧ (e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q) := by tauto
      rw [ite_eq_left hc, ite_eq_left hc']
      simp only [coord0, coord1, coord2, coord3, coord4, coord5, Int.cast_natCast]
      push_cast
      ring
    · have hc' : ¬ ((d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q) ∧ (e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q)) := by tauto
      rw [ite_eq_right hc, ite_eq_right hc']
      ring
  rw [hflat, hsum]
  simp_rw [← hterm]

end
end ArcPointGate839.Reconstruct
end


-- 原模块 APRoot839
section
namespace ArcPointGate839.Root
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory ArcPointGate839.Reduction

/-- The complete quantitative ArcPoint assembly conditional on the named finite reconstruction.
Reconstruction is a visible hypothesis, discharged in APReconstruct839. -/
theorem arcPoint_from_reconstruction (hr : Reconstruction) (hp : ArcParam)
    (hsplit : S0Split) (had : AdmConj) (has : AdmSupport) (hks : KernelSum)
    (hf : ArcIntFit) (hi : ArcIntBody) : ArcPointBody := by
  classical
  intro K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη hηs hψ hψc
    hc hκ hθ hκθ hA0 hC hE hcY hcθ hcX hv0
  obtain ⟨j, Cflat0, hflat, hAC⟩ := ArcPointGate839.Analytic.analytic_inputs hi hf had
    K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη hηs hψ hψc hc hκ hθ hκθ hA0 hC hE hcY hcX hv0
  refine ⟨Cflat0, hflat, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨K, CF, xI, hK, hCF, hxI, hA⟩ := hAC Cflat hCf ν hν
  obtain ⟨xS, hxS, hS⟩ := ArcPointGate839.Threshold.thresholds A0 κ (by linarith) ν
  refine ⟨K * CF, max xI xS, mul_pos hK hCF, hxI.trans (le_max_left _ _), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hηeq hV hM hN hMN hξ hα hβs hβB
  have hxi : xI ≤ x := (le_max_left _ _).trans hx
  have hxs : xS ≤ x := (le_max_right _ _).trans hx
  have hL : 2 ≤ Real.log x := (hS x hxs).1
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hxS.trans hxs)
  have hMp : 0 < M := (Real.rpow_pos_of_pos hxpos (1/6 : ℝ)).trans_le hM
  have hNp : 0 < N := (Real.rpow_pos_of_pos hxpos (1/6 : ℝ)).trans_le hN
  have hY : 0 < k.Y := lt_of_lt_of_le zero_lt_one hRoot.1.2.2.2.2.1
  have hψeq : k.ψ1 = ψ := hRoot.2.2.2.2.2.2
  change ∀ θ0 ∈ ArcsFold.Engine.M1nu (Real.log x) A0 k.Y ν,
    ‖G X k.Y M N k.η k.ψ1 ν ξ α β θ0‖ ≤
      (K * CF) * (k.Y ^ 2 * M * N) * Real.log x ^ (-(E + 3 * A0))
  rw [hηeq, hψeq]
  intro θ0 hθ0
  obtain ⟨kk, h, n, q, h', lam, hkk, hkkbd, hgcd, hdelta, hqeq, hq, hqbd,
    hθeq, hlam, hlam2, hμ, hphase⟩ := hp (Real.log x) A0 k.Y ν
      (by linarith) (by linarith) hY hν θ0 hθ0
  have hscale := ArcPointGate839.Threshold.arc_scales (Real.log x) A0 Cflat ν q lam
    hL (hS x hxs).2.1 (hflat.trans hCf) hqbd hlam2 hμ
  have hβ : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N :=
    fun n hn => ⟨(hβs n hn).1, (hβs n hn).2.1⟩
  have htuple : ∀ a : Tup X, Nat.Coprime (aval a) q := by
    intro a
    apply ArcPointGate839.Units.tuple_coprime X q hq
    intro i p hp
    exact_mod_cast ArcPointGate839.Threshold.band_prime_above_q K0 hK0 c κ Cflat cY
      (Real.log x) X hX k hRoot.1 (by linarith) q hscale.2.2.2.2 i p hp
  have hβunit : ∀ n : ℤ, β n ≠ 0 → 0 ≤ n ∧ Nat.Coprime n.toNat q := by
    intro n hn
    have hn0 : 0 ≤ n := by
      have hreal : (0 : ℝ) ≤ n := (hNp.trans (hβ n hn).1).le
      exact_mod_cast hreal
    refine ⟨hn0, ArcPointGate839.Units.sifted_coprime q hq _
      (hscale.1.trans (hS x hxs).2.2) n hn0 ?_⟩
    exact (hβs n hn).2.2
  obtain ⟨S, coeff, hcard, hcoeff, hG⟩ := hr X k.Y M N η0 ψ ν lam θ0 q h' ξ α β
    hY hMp hNp hν hq hθeq htuple hβunit
  obtain ⟨F, hFc, hFd, hFi, hFinv, hIb⟩ := hA x hxi X hX k M N lam q ξ α β hRoot hV
    hM hN hMN hq hqbd hlam2 hμ hξ hα hβ hβB
  let D := ArcPointGate839.Split.parts q ⌊2 * M⌋₊
  let Z : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ :=
    fun d d' χ => ∫ s : ℝ, ∫ t : ℝ, H X k.Y M N η0 ν lam q d d' χ ξ α β F s t
  have hvpos : ∀ i : Fin X.K, 0 < Vb X i := fun i => hv0.trans_le (hV i)
  have hsq : ∀ a : Tup X, Squarefree (aval a) := fun a =>
    ArcPointGate839.Units.tuple_squarefree K0 hK0 c κ Cflat cY (Real.log x) X hX k
      hRoot.1 hc (by linarith [hflat, hCf]) (by linarith) a
  have hpart (d : ℕ) (hd : d ∈ D) : 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
  have hker (d : ℕ) (hd : d ∈ D) (d' : ℕ) (hd' : d' ∈ D)
      (χ : Fin 6 → DirichletCharacter ℂ q) :
      sixTerm X k.Y M N η0 ψ ν lam q d d' χ ξ α β =
        ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((k.Y*M*N : ℝ) : ℂ)^2 *
          ((M*N : ℝ) : ℂ)⁻¹ * Z d d' χ :=
    (sixTerm_kernel hks X k.Y M N η0 ψ ν lam q d d' χ ξ α β F hY hMp hNp hν hq
      (hpart d hd).1 (hpart d hd).2 (hpart d' hd').1 (hpart d' hd').2
      hvpos hsq hηs (has x κ M α hα).1 hβ hFi hFinv).2.2.2
  have hsum : (∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d',
      coeff d d' χ * sixTerm X k.Y M N η0 ψ ν lam q d d' χ ξ α β) =
      (((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((k.Y*M*N : ℝ) : ℂ)^2 *
        ((M*N : ℝ) : ℂ)⁻¹) * ∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d', coeff d d' χ * Z d d' χ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' hd'
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [hker d hd d' hd' χ]
    ring
  have hg : G X k.Y M N η0 ψ ν ξ α β θ0 = ((k.Y^2*M*N : ℝ) : ℂ) *
      ∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d', coeff d d' χ * Z d d' χ := by
    rw [hG, hsum, ← mul_assoc,
      ArcPointGate839.Normalize.prefactor_cancel (fun i : Fin X.K => Vb X i) k.Y M N hvpos hMp.ne' hNp.ne']
  apply ArcPointGate839.Normalize.assembled_bound q D D S coeff Z (Real.log x) A0 E k.Y M N K CF
    (G X k.Y M N η0 ψ ν ξ α β θ0) (by linarith) hMp.le hNp.le hK.le hCF.le hscale.1
    (ArcPointGate839.Sum.finite_mass hsplit q ⌊2*M⌋₊ hq) (ArcPointGate839.Sum.finite_mass hsplit q ⌊2*M⌋₊ hq)
    (fun d _ d' _ => hcard d d') (fun d _ d' _ χ hχ => hcoeff d d' χ hχ) ?_ hg
  intro d hd d' hd' χ _
  exact hIb d d' (χ 0) (χ 1) (χ 2) (χ 3) (χ 4) (χ 5)
    (hpart d hd).1 (hpart d hd).2 (hpart d' hd').1 (hpart d' hd').2

end ArcPointGate839.Root
end


-- 原模块 ArcPoint839
section
namespace ArcPointGate839.ArcPoint
open ArcsFold.ArcsMJ

/-- The actual named ArcPoint of MajFoldPlan, proof packaged for the n34 Lean gate. -/
theorem arcPoint : ArcPoint := by
  intro hp hsplit hce _hSig had has hks hf hi
  exact ArcPointGate839.Root.arcPoint_from_reconstruction
    (ArcPointGate839.Reconstruct.reconstruction hsplit hce) hp hsplit had has hks hf hi

end ArcPointGate839.ArcPoint
end


-- 原模块 GateArcParam840
section
/-!
unit. Proof of the frozen statement `ArcsFold.ArcsMJ.ArcParam` of MajFoldPlan.lean
(sha256 3e2b9a03577751cf...; graph node n24; the paper line 1041, step (2)).

Witnesses. From `θ ∈ M1nu`, with `φ = Int.fract (-νθ)`, the definition of `M1` gives `kk`, `h` with
`dZ (φ - h/kk) ≤ 2 L^A0 / Y`. Put `n0 = round (φ - h/kk)`, `n = n0 + ⌊-νθ⌋`,
`δ = -νθ - h/kk - n` (so `δ = φ - h/kk - n0` and `|δ| ≤ 2 L^A0/Y`), `q = |ν| kk`,
`lam = -δ Y / ν`, and `h' = -(h + n kk)` if `ν > 0`, `h' = h + n kk` if `ν < 0`.
-/

namespace ArcsFold.Gate840A

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- The exact phase identity behind step (2): if `θ = h'/q + lam/Y` then
`e(θ(t - ν(a-b))) = e(h'(t - ν(a-b))/q) e(lam t/Y) e(ν lam b/Y) e(-ν lam a/Y)`. -/
theorem fourPhase (θ : ℝ) (h' : ℤ) (q : ℕ) (lam Y : ℝ) (hθ : θ = (h' : ℝ) / q + lam / Y)
    (ν t a b : ℤ) :
    Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν * (a - b)) / q : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  subst hθ
  push_cast
  ring

theorem arcParam_holds : ArcsFold.ArcsMJ.ArcParam := by
  intro L A0 Y ν hL hA0 hY hν θ hθ
  obtain ⟨hθ0, hθ1, hφ⟩ := hθ
  obtain ⟨-, -, kk, h, hkk1, hkkL, hgcd, hdZ⟩ := hφ
  have hkpos : (0 : ℝ) < kk := by exact_mod_cast hkk1
  have hLA : (1 : ℝ) ≤ L ^ A0 := le_trans (by exact_mod_cast hkk1) hkkL
  have hYne : Y ≠ 0 := ne_of_gt hY
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have habsν : (1 : ℝ) ≤ |(ν : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hν
  -- the integer `n` and the error `δ`
  set n0 : ℤ := round (Int.fract (-(ν : ℝ) * θ) - (h : ℝ) / kk) with hn0
  set n : ℤ := n0 + ⌊-(ν : ℝ) * θ⌋ with hn
  set δ : ℝ := -(ν : ℝ) * θ - (h : ℝ) / kk - n with hδdef
  have hδ : |δ| ≤ 2 * L ^ A0 / Y := by
    have e : δ = Int.fract (-(ν : ℝ) * θ) - (h : ℝ) / kk - (n0 : ℝ) := by
      rw [hδdef, hn, ← Int.self_sub_floor]; push_cast; ring
    rw [e]; exact hdZ
  have hδY : |δ| * Y ≤ 2 * L ^ A0 := (le_div_iff₀ hY).mp hδ
  -- the modulus `q`
  have hq : ((ν.natAbs * kk : ℕ) : ℝ) = |(ν : ℝ)| * kk := by
    push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
  have h6 : 1 ≤ ν.natAbs * kk := Nat.mul_pos (Int.natAbs_pos.mpr hν) hkk1
  have h7 : ((ν.natAbs * kk : ℕ) : ℝ) ≤ |(ν : ℝ)| * L ^ A0 := by
    rw [hq]; exact mul_le_mul_of_nonneg_left hkkL (abs_nonneg _)
  -- the size of `lam`
  have h9 : |-δ * Y / ν| ≤ 2 * L ^ A0 / |(ν : ℝ)| := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hY]
    exact div_le_div_of_nonneg_right hδY (abs_nonneg _)
  have h10 : |-δ * Y / ν| ≤ 2 * L ^ A0 :=
    h9.trans (div_le_self (by positivity) habsν)
  have h11 : |(ν : ℝ) * (-δ * Y / ν)| ≤ 2 * L ^ A0 := by
    rw [show (ν : ℝ) * (-δ * Y / ν) = -(δ * Y) by field_simp]
    rw [abs_neg, abs_mul, abs_of_pos hY]; exact hδY
  suffices H : ∃ h' : ℤ, θ = (h' : ℝ) / ((ν.natAbs * kk : ℕ) : ℝ) + (-δ * Y / ν) / Y by
    obtain ⟨h', h8⟩ := H
    exact ⟨kk, h, n, ν.natAbs * kk, h', -δ * Y / ν, hkk1, hkkL, hgcd, hδ, rfl, h6, h7, h8, h9,
      h10, h11, fun t a b => fourPhase θ h' _ _ Y h8 ν t a b⟩
  rcases lt_or_gt_of_ne hν with hneg | hpos
  · -- ν < 0 : |ν| = -ν
    refine ⟨h + n * kk, ?_⟩
    have hab : |(ν : ℝ)| = -(ν : ℝ) := abs_of_neg (by exact_mod_cast hneg)
    rw [hq, hab, hδdef]
    push_cast
    field_simp
    ring
  · -- ν > 0 : |ν| = ν
    refine ⟨-(h + n * kk), ?_⟩
    have hab : |(ν : ℝ)| = (ν : ℝ) := abs_of_pos (by exact_mod_cast hpos)
    rw [hq, hab, hδdef]
    push_cast
    field_simp
    ring

end ArcsFold.Gate840A
end


-- 原模块 GateNonEmpty840
section
/-!
unit. Proof of the frozen statement `ArcsFold.ArcsMJ.ArcsNonEmpty` of MajFoldPlan.lean
(sha256 3e2b9a03577751cf...; graph node n37; the paper lines 889, 1041).

Route: with `c = 2 L^A0 / Y > 0` and `ε = min (1/2) (c/|ν|)`, the interval `[0, ε]` lies in `M1nu`
(witness `kk = 1`, `h = 0`; `dZ (fract (-νθ)) ≤ |-νθ| = |ν| θ ≤ c` by `round_le` at `-⌊-νθ⌋`), and
`M1nu ⊆ [0,1)` has finite measure.
-/

namespace ArcsFold.Gate840N

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- `[0, ε] ⊆ M1nu L A0 Y ν` for `ε = min (1/2) ((2 L^A0 / Y) / |ν|)`. -/
theorem Icc_in_M1nu840 (L A0 Y : ℝ) (ν : ℤ) (hLA : 1 ≤ L ^ A0) (hY : 0 < Y) :
    Set.Icc (0 : ℝ) (min (1 / 2) ((2 * L ^ A0 / Y) / |(ν : ℝ)|)) ⊆ M1nu L A0 Y ν := by
  intro θ hθ
  obtain ⟨h0, h1⟩ := hθ
  have hθ12 : θ ≤ 1 / 2 := h1.trans (min_le_left _ _)
  have hθc : θ ≤ (2 * L ^ A0 / Y) / |(ν : ℝ)| := h1.trans (min_le_right _ _)
  have hcpos : 0 ≤ 2 * L ^ A0 / Y := by positivity
  refine ⟨h0, by linarith, Int.fract_nonneg _, Int.fract_lt_one _, 1, 0, le_refl 1,
    by exact_mod_cast hLA, by simp, ?_⟩
  -- `dZ (fract (-νθ) - 0/1) ≤ 2 L^A0 / Y`
  unfold ArcsFold.Dirty.dZ
  refine (round_le _ (-⌊-(ν : ℝ) * θ⌋)).trans ?_
  rw [← Int.self_sub_floor]
  have e : -(ν : ℝ) * θ - ⌊-(ν : ℝ) * θ⌋ - ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) -
      ((-⌊-(ν : ℝ) * θ⌋ : ℤ) : ℝ) = -(ν : ℝ) * θ := by push_cast; ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg h0]
  rcases eq_or_ne ν 0 with hν | hν
  · subst hν; simpa using hcpos
  · have hνpos : 0 < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
    calc |(ν : ℝ)| * θ ≤ |(ν : ℝ)| * ((2 * L ^ A0 / Y) / |(ν : ℝ)|) :=
          mul_le_mul_of_nonneg_left hθc (abs_nonneg _)
      _ = 2 * L ^ A0 / Y := by field_simp

theorem arcsNonEmpty_holds : ArcsFold.ArcsMJ.ArcsNonEmpty := by
  intro L A0 Y ν hL hA0 hY hν
  have hLA : (1 : ℝ) ≤ L ^ A0 := Real.one_le_rpow hL hA0
  have hνpos : (0 : ℝ) < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
  have hεpos : 0 < min (1 / 2 : ℝ) ((2 * L ^ A0 / Y) / |(ν : ℝ)|) :=
    lt_min (by norm_num) (by positivity)
  have hsub := Icc_in_M1nu840 L A0 Y ν hLA hY
  have hfin : volume (M1nu L A0 Y ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Set.Ico (0 : ℝ) 1)) ?_ (measure_mono ?_)
    · simp [Real.volume_Ico]
    · intro θ hθ; exact ⟨hθ.1, hθ.2.1⟩
  have hpos : volume (M1nu L A0 Y ν) ≠ 0 := by
    intro h0
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos hfin

end ArcsFold.Gate840N
end


-- 原模块 GateQMajInt840
section
/-!
unit. Proof of the frozen statement `ArcsFold.ArcsMJ.QMajIntegral` of MajFoldPlan.lean
(sha256 3e2b9a03577751cf...; graph node n26; the paper lines 889-892, step (1)).
The conclusion includes `IntegrableOn G (M1nu L A0 k.Y ν)`.

Route. `M1` is `[0,1)` intersected with a countable union over `kk : ℕ`, `h : ℤ` of
`{θ | P kk h} ∩ {θ | dZ (θ - h/kk) ≤ 2 L^A0/Y}`, with `dZ` measurable (`round x = ⌊x + 1/2⌋`);
`M1nu = [0,1) ∩ (θ ↦ fract (-νθ))⁻¹' M1`. `M1nu ⊆ [0,1]`, so every continuous function is integrable on it.
`G` is continuous (finite sums of exponentials). `QMaj = ∫_{M1nu} G` by pulling the integral of `cmpNu`
out of the six finite sums (`integral_finsetSum`, `integral_const_mul`). The two bounds are
`norm_setIntegral_le_of_norm_le_const`.
-/

namespace ArcsFold.Gate840Q

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- The distance to the nearest integer is measurable. -/
theorem dZ_meas840 : Measurable ArcsFold.Dirty.dZ := by
  have hr : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    funext x; rw [round_eq]
  have hm : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    rw [hr]
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add_const _))
  unfold ArcsFold.Dirty.dZ
  exact (measurable_id.sub hm).abs

/-- `M1 L A0 Y` is Lebesgue measurable, for all real `L`, `A0`, `Y`. -/
theorem M1_meas840 (L A0 Y : ℝ) : MeasurableSet (ArcsFold.Dirty.M1 L A0 Y) := by
  have e : ArcsFold.Dirty.M1 L A0 Y = Set.Ico 0 1 ∩ ⋃ kk : ℕ, ⋃ h : ℤ,
      ({_θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        {θ : ℝ | ArcsFold.Dirty.dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}) := by
    ext θ
    simp only [ArcsFold.Dirty.M1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_iUnion]
    constructor
    · rintro ⟨h0, h1, kk, h, hk1, hk2, hk3, hk4⟩
      exact ⟨⟨h0, h1⟩, kk, h, ⟨hk1, hk2, hk3⟩, hk4⟩
    · rintro ⟨⟨h0, h1⟩, kk, h, ⟨hk1, hk2, hk3⟩, hk4⟩
      exact ⟨h0, h1, kk, h, hk1, hk2, hk3, hk4⟩
  rw [e]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun kk => MeasurableSet.iUnion fun h => ?_)
  exact (MeasurableSet.const _).inter
    (measurableSet_le (dZ_meas840.comp (measurable_id.sub_const _)) measurable_const)

/-- `M1nu L A0 Y ν` is Lebesgue measurable, for all real `L`, `A0`, `Y` and integer `ν`. -/
theorem M1nu_meas840 (L A0 Y : ℝ) (ν : ℤ) : MeasurableSet (M1nu L A0 Y ν) := by
  have e : M1nu L A0 Y ν =
      Set.Ico 0 1 ∩ (fun θ : ℝ => Int.fract (-(ν : ℝ) * θ)) ⁻¹' ArcsFold.Dirty.M1 L A0 Y := by
    ext θ
    simp only [M1nu, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, and_assoc]
  rw [e]
  exact measurableSet_Ico.inter
    ((measurable_fract.comp (measurable_id.const_mul (-(ν : ℝ)))) (M1_meas840 L A0 Y))

theorem M1nu_in_Icc840 (L A0 Y : ℝ) (ν : ℤ) : M1nu L A0 Y ν ⊆ Set.Icc 0 1 :=
  fun _ hθ => ⟨hθ.1, hθ.2.1.le⟩

theorem qMajIntegral_holds : ArcsFold.ArcsMJ.QMajIntegral := by
  intro X k L A0 ν M N ξ α β G
  have hSm : MeasurableSet (M1nu L A0 k.Y ν) := M1nu_meas840 L A0 k.Y ν
  have hsub := M1nu_in_Icc840 L A0 k.Y ν
  have hfin : volume (M1nu L A0 k.Y ν) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    simp [Real.volume_Icc]
  have hint : ∀ f : ℝ → ℂ, Continuous f → Integrable f (volume.restrict (M1nu L A0 k.Y ν)) :=
    fun f hf => (hf.integrableOn_Icc).mono_set hsub
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hbdd : BddAbove ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) :=
    (isCompact_Icc.bddAbove_image hGc.norm.continuousOn).mono (Set.image_mono hsub)
  have hEq : QMaj X k L A0 ν M N ξ α β = ∫ θ in M1nu L A0 k.Y ν, G θ := by
    simp only [G]
    unfold ArcsFold.EngineHead.QMaj ArcsFold.EngineEnd.Hnu ArcsFold.Engine.cmpNu
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro a _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro b _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro m _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro kk _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun kk _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro r _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro s _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [integral_const_mul]
    ring
  refine ⟨hSm, hfin, hGc, hint G hGc, hbdd, hEq, ?_, ?_⟩
  · rw [hEq, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin
      (fun θ hθ => le_csSup hbdd (Set.mem_image_of_mem _ hθ))
  · intro B _ hB
    rw [hEq, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin hB

end ArcsFold.Gate840Q
end


-- 原模块 Kernel841
section
open scoped BigOperators
open MeasureTheory Complex
namespace FrozenKernel841

/-- Positive scaling, with the exact outer Mellin phase of step (4). -/
theorem scale_power (u v D s t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 < D) :
    ((u / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((v / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I) =
      (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I) *
        (D : ℂ) ^ (-((s : ℂ) * I)) := by
  rw [ofReal_div, ofReal_div, div_cpow_ofReal_nonneg hu hD.le,
    div_cpow_ofReal_nonneg hv hD.le, div_mul_div_comm,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hD.ne'), cpow_neg]
  have he : (t : ℂ) * I + ((s - t : ℝ) : ℂ) * I = (s : ℂ) * I := by
    push_cast
    ring
  rw [he, div_eq_mul_inv]

/-- The support interval for the inversion input, including all endpoints. -/
theorem support_interval (b m k Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M)
    (hN : 0 < N) (hb : 1 ≤ b / Y ∧ b / Y ≤ 4)
    (hm : M < m ∧ m ≤ 2 * M) (hk : N < k ∧ k ≤ 2 * N) :
    1 ≤ b * m * k / (Y * (M * N)) ∧ b * m * k / (Y * (M * N)) ≤ 16 := by
  have hb1 : Y ≤ b := by simpa using (le_div_iff₀ hY).mp hb.1
  have hb4 : b ≤ 4 * Y := (div_le_iff₀ hY).mp hb.2
  have hD : 0 < Y * (M * N) := mul_pos hY (mul_pos hM hN)
  have hb0 : 0 ≤ b := le_trans hY.le hb1
  have hm0 : 0 ≤ m := le_trans hM.le hm.1.le
  have hk0 : 0 ≤ k := le_trans hN.le hk.1.le
  have hlow : Y * M * N ≤ b * m * k := by gcongr <;> linarith
  have hhigh : b * m * k ≤ (4 * Y) * (2 * M) * (2 * N) := by
    gcongr <;> linarith
  constructor
  · apply (le_div_iff₀ hD).mpr
    nlinarith [hlow]
  · apply (div_le_iff₀ hD).mpr
    nlinarith [hhigh]

/-- Fubini consequences are conclusions, with no pointwise slice assumption. -/
theorem fubini_conclusions (J : ℝ → ℝ → ℂ)
    (hJ : Integrable (fun p : ℝ × ℝ => J p.1 p.2)) :
    (∀ᵐ s : ℝ, Integrable (J s)) ∧
      Integrable (fun s : ℝ => ∫ t : ℝ, J s t) :=
  ⟨hJ.prod_right_ae, hJ.integral_prod_left⟩

/-- Exact finite linear exchange, even when individual slices at exceptional s
are not integrable. Product-space integrability suffices. -/
theorem finite_exchange {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (J : ι → ℝ → ℝ → ℂ)
    (hJ : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => J i p.1 p.2)) :
    Integrable (fun p : ℝ × ℝ => ∑ i ∈ S, c i * J i p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (fun t : ℝ => ∑ i ∈ S, c i * J i s t)) ∧
      Integrable (fun s : ℝ => ∫ t : ℝ, ∑ i ∈ S, c i * J i s t) ∧
      (∫ s : ℝ, ∫ t : ℝ, ∑ i ∈ S, c i * J i s t) =
        ∑ i ∈ S, c i * ∫ s : ℝ, ∫ t : ℝ, J i s t := by
  have hc : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => c i * J i p.1 p.2) :=
    fun i hi => (hJ i hi).const_mul (c i)
  have hsum := integrable_finsetSum S hc
  refine ⟨hsum, hsum.prod_right_ae, hsum.integral_prod_left, ?_⟩
  rw [← integral_prod _ hsum]
  change (∫ p : ℝ × ℝ, ∑ i ∈ S, c i * J i p.1 p.2) = _
  rw [integral_finsetSum S hc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul]
  congr 1
  exact integral_prod _ (hJ i hi)

/-- Natural dpoly range equals the signed range of QMaj. No support premise
is hidden in the conversion; M >= 0 is sufficient. -/
theorem sum_nat_int (M : ℝ) (hM : 0 ≤ M) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (1 : ℕ) ⌊2 * M⌋₊, f n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, f m := by
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    constructor
    · exact_mod_cast hn.1
    · rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * M)]
      exact_mod_cast hn.2
  · intro a ha b hb hab
    exact_mod_cast hab
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hmn : 0 ≤ m := by omega
    refine ⟨m.toNat, ?_, Int.toNat_of_nonneg hmn⟩
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have hf := hm.2
      rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * M)] at hf
      omega
  · intros
    rfl


open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ

/-- The character is applied to the whole squarefree product, not to a radical
with multiplicities silently discarded. q=0 and q=1 are both allowed here. -/
theorem sig_mul_char (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ)
    (n : ℕ) (hn : Squarefree n) :
    sig (fun p => ξ p * χ (p : ZMod q)) n = sig ξ n * χ (n : ZMod q) := by
  simp only [sig, Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem sig_conj_mul_char (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ)
    (n : ℕ) (hn : Squarefree n) :
    sig (fun p => (starRingEnd ℂ) (ξ p) * χ (p : ZMod q)) n =
      (starRingEnd ℂ) (sig ξ n) * χ (n : ZMod q) := by
  rw [sig_mul_char q χ _ n hn]
  simp only [sig, map_prod]

noncomputable def bCoeff (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (b : Tup X) : ℂ :=
  sig ρ (aval b) * (η ((aval b : ℝ) / Y) : ℂ) *
    Complex.exp (2 * Real.pi * I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ))

noncomputable def mCoeff (q d : ℕ) (χ : DirichletCharacter ℂ q)
    (α : ℤ → ℂ) (m : ℤ) : ℂ :=
  if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q then
    α m * χ ((m.toNat / d : ℕ) : ZMod q) else 0

/-- The literal signed-integer expansion of Qp. This identity needs no size or
support assumptions on the coefficients and no positivity of Vb or Y. -/
theorem Qp_expand (X : Data) (Y M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (q d : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    Qp X Y η μ ρ M N q d χm χk α β t =
      ((((∏ i : Fin X.K, Vb X i) * Y * M * N : ℝ) : ℂ))⁻¹ *
        ∑ b : Tup X, ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
          ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            bCoeff X Y η μ ρ b * mCoeff q d χm α m * (β k * χk (k : ZMod q)) *
              (aval b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) *
                (k : ℂ) ^ ((t : ℂ) * I) := by
  classical
  have hm : ArcsFold.ArcsMV.dpoly ⌊2 * M⌋₊
      (fun m : ℕ => if d ∣ m ∧ Nat.Coprime (m / d) q then α m * χm (m / d : ℕ) else 0) t =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, mCoeff q d χm α m * (m : ℂ) ^ ((t : ℂ) * I) := by
    rw [ArcsFold.ArcsMV.dpoly, ← sum_nat_int M hM]
    simp only [mCoeff, Int.toNat_natCast, Int.cast_natCast]
  have hk : ArcsFold.ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χk k) t =
      ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, (β k * χk (k : ZMod q)) * (k : ℂ) ^ ((t : ℂ) * I) := by
    rw [ArcsFold.ArcsMV.dpoly, ← sum_nat_int N hN]
    simp only [Int.cast_natCast]
  have hprod :
      (∑ b : Tup X, bCoeff X Y η μ ρ b * (aval b : ℂ) ^ ((t : ℂ) * I)) *
      (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, mCoeff q d χm α m * (m : ℂ) ^ ((t : ℂ) * I)) *
      (∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, (β k * χk (k : ZMod q)) * (k : ℂ) ^ ((t : ℂ) * I)) =
      ∑ b : Tup X, ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
        ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          bCoeff X Y η μ ρ b * mCoeff q d χm α m * (β k * χk (k : ZMod q)) *
            (aval b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) *
              (k : ℂ) ^ ((t : ℂ) * I) := by
    rw [mul_assoc]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [← hprod, Qp, Bl, Mal, Nbe, hm, hk]
  change _ = _ * (((∑ b : Tup X, bCoeff X Y η μ ρ b * (aval b : ℂ) ^ ((t : ℂ) * I)) * _) * _)
  simp only [bCoeff, ofReal_mul, mul_inv_rev]
  ring

/-- Inversion may be required only where the coefficient is nonzero. This
avoids demanding w in [1,16] for inactive indices of the original six sums. -/
theorem supported_inversion {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (w v : ι → ℝ) (F : ℝ → ℝ → ℂ) (X : ℝ) (K : ℝ → ℝ → ℂ)
    (hsupp : ∀ i ∈ S, c i ≠ 0 → 1 ≤ w i ∧ w i ≤ 16 ∧ 1 ≤ v i ∧ v i ≤ 16)
    (hfit : ∀ u v : ℝ, 1 ≤ u → u ≤ 16 → 1 ≤ v → v ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1 *
        (u : ℂ) ^ ((p.2 : ℂ) * I) * (v : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      K u v = (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
        F (t / X) s * (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H : ℝ → ℝ → ℂ := fun s t => ∑ i ∈ S, c i *
      (F (t / X) s * (w i : ℂ) ^ ((t : ℂ) * I) * (v i : ℂ) ^ (((s - t : ℝ) : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
      (∑ i ∈ S, c i * K (w i) (v i)) = (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H s t := by
  classical
  let J : ι → ℝ → ℝ → ℂ := fun i s t => F (t / X) s *
    (w i : ℂ) ^ ((t : ℂ) * I) * (v i : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
  have hJ : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => c i * J i p.1 p.2) := by
    intro i hi
    by_cases hc : c i = 0
    · simp only [hc, zero_mul]
      exact integrable_zero _ _ _
    · obtain ⟨hw1,hw16,hv1,hv16⟩ := hsupp i hi hc
      exact (hfit (w i) (v i) hw1 hw16 hv1 hv16).1.const_mul (c i)
  have hex := finite_exchange S (fun _ => (1 : ℂ)) (fun i s t => c i * J i s t) hJ
  simp only [one_mul] at hex
  refine ⟨hex.1, hex.2.1, hex.2.2.1, ?_⟩
  change (∑ i ∈ S, c i * K (w i) (v i)) =
    (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, ∑ i ∈ S, c i * J i s t
  rw [hex.2.2.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hc : c i = 0
  · simp [hc]
  · obtain ⟨hw1,hw16,hv1,hv16⟩ := hsupp i hi hc
    rw [(hfit (w i) (v i) hw1 hw16 hv1 hv16).2]
    simp only [integral_const_mul, J]
    ring

abbrev Triple (X : Data) := Tup X × ℤ × ℤ

noncomputable def triples (X : Data) (M N : ℝ) : Finset (Triple X) :=
  Finset.univ ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2 * N⌋)

noncomputable def tripleCoeff (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (q d : ℕ) (χm χk : DirichletCharacter ℂ q)
    (α β : ℤ → ℂ) (z : Triple X) : ℂ :=
  bCoeff X Y η μ ρ z.1 * mCoeff q d χm α z.2.1 * (β z.2.2 * χk (z.2.2 : ZMod q))

noncomputable def tripleValue (X : Data) (z : Triple X) : ℝ :=
  (aval z.1 : ℝ) * (z.2.1 : ℝ) * (z.2.2 : ℝ)

noncomputable def normalizer (X : Data) (Y M N : ℝ) : ℂ :=
  (((∏ i : Fin X.K, Vb X i) * Y * M * N : ℝ) : ℂ)

theorem triple_power (b : ℕ) (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) (t : ℝ) :
    (((b : ℝ) * (m : ℝ) * (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
      (b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) * (k : ℂ) ^ ((t : ℂ) * I) := by
  have hmR : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_nonneg (Nat.cast_nonneg b) hmR) hkR,
    ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg b) hmR]
  simp only [ofReal_natCast, ofReal_intCast]

theorem Qp_packed (X : Data) (Y M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (q d : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    Qp X Y η μ ρ M N q d χm χk α β t =
      (normalizer X Y M N)⁻¹ * ∑ z ∈ triples X M N,
        tripleCoeff X Y η μ ρ q d χm χk α β z *
          (tripleValue X z : ℂ) ^ ((t : ℂ) * I) := by
  classical
  rw [Qp_expand X Y M N hM hN]
  congr 1
  simp only [triples, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  have hm0 : 0 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hk0 : 0 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [tripleCoeff, tripleValue, triple_power _ _ _ hm0 hk0]
  ring

theorem triple_nonneg (X : Data) (M N : ℝ) (z : Triple X) (hz : z ∈ triples X M N) :
    0 ≤ tripleValue X z := by
  have h := Finset.mem_product.mp hz
  have hmk := Finset.mem_product.mp h.2
  have hm : 0 ≤ z.2.1 := by have := (Finset.mem_Icc.mp hmk.1).1; omega
  have hk : 0 ≤ z.2.2 := by have := (Finset.mem_Icc.mp hmk.2).1; omega
  have hmR : 0 ≤ (z.2.1 : ℝ) := by exact_mod_cast hm
  have hkR : 0 ≤ (z.2.2 : ℝ) := by exact_mod_cast hk
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmR) hkR

theorem triple_support (X : Data) (Y M N : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (q d : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η y = 0)
    (hα : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ : ∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (z : Triple X) (hc : tripleCoeff X Y η μ ρ q d χm χk α β z ≠ 0) :
    1 ≤ tripleValue X z / (Y * (M * N)) ∧ tripleValue X z / (Y * (M * N)) ≤ 16 := by
  have hc' := mul_ne_zero_iff.mp hc
  have hbc := (mul_ne_zero_iff.mp hc'.1).1
  have hmc := (mul_ne_zero_iff.mp hc'.1).2
  have hβc := (mul_ne_zero_iff.mp hc'.2).1
  have hαc : α z.2.1 ≠ 0 := by
    intro ha
    simp [mCoeff, ha] at hmc
  have hηc : η ((aval z.1 : ℝ) / Y) ≠ 0 := by
    intro he
    simp [bCoeff, he] at hbc
  have he : 1 ≤ (aval z.1 : ℝ) / Y ∧ (aval z.1 : ℝ) / Y ≤ 4 := by
    constructor
    · by_contra h
      exact hηc (hη _ (Or.inl (lt_of_not_ge h)))
    · by_contra h
      exact hηc (hη _ (Or.inr (lt_of_not_ge h)))
  exact support_interval _ _ _ _ _ _ hY hM hN he (hα _ hαc) (hβ _ hβc)

/-- Pure finite tensor identity before any integration. -/
theorem tensor_powers {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ j ∈ T, 0 ≤ v j)
    (D s t : ℝ) (hD : 0 < D) (F : ℂ) :
    (∑ z ∈ S ×ˢ T, (c z.1 * d z.2) *
      (F * ((u z.1 / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((v z.2 / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I))) =
      F * (∑ i ∈ S, c i * (u i : ℂ) ^ ((t : ℂ) * I)) *
        (∑ j ∈ T, d j * (v j : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) *
          (D : ℂ) ^ (-((s : ℂ) * I)) := by
  classical
  calc
    _ = (F * (D : ℂ) ^ (-((s : ℂ) * I))) *
        ∑ i ∈ S, ∑ j ∈ T,
          (c i * (u i : ℂ) ^ ((t : ℂ) * I)) *
            (d j * (v j : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by
      rw [Finset.sum_product]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hp := scale_power (u i) (v j) D s t (hu i hi) (hv j hj) hD
      calc
        _ = (c i * d j) * F *
            (((u i / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
              ((v j / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by ring
        _ = _ := by rw [hp]; ring
    _ = _ := by rw [← Finset.sum_mul_sum]; ring

/-- The actual product H equals the normalized supported tensor. No fit or
integration premise occurs here. Coefficients on primes are still arbitrary. -/
theorem Qp_tensor (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (η : ℝ → ℝ) (μ₁ μ₂ : ℝ) (ρ₁ ρ₂ : ℕ → ℂ) (q d₁ d₂ : ℕ)
    (χm χk χr χs : DirichletCharacter ℂ q) (α₁ β₁ α₂ β₂ : ℤ → ℂ)
    (F : ℝ → ℝ → ℂ) (s t : ℝ) :
    F (t / (M * N)) s *
      Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
      Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
        ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)) =
    (normalizer X Y M N)⁻¹ ^ (2 : ℕ) *
      ∑ z ∈ triples X M N ×ˢ triples X M N,
        (tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
          tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2) *
        (F (t / (M * N)) s *
          ((tripleValue X z.1 / (Y * (M * N)) : ℝ) : ℂ) ^ ((t : ℂ) * I) *
          ((tripleValue X z.2 / (Y * (M * N)) : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by
  rw [Qp_packed X Y M N hM.le hN.le, Qp_packed X Y M N hM.le hN.le]
  rw [tensor_powers _ _ _ _ _ _ (triple_nonneg X M N) (triple_nonneg X M N)
    _ _ _ (mul_pos hY (mul_pos hM hN))]
  ring

/-- KernelSum with the six indices packed into two triples and with arbitrary
prime coefficients and phases. This proves all H-integrability conclusions.
The final literal draft requires only unpacking and the two sig-character rules. -/
theorem Qp_kernel (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (hZ : normalizer X Y M N ≠ 0) (η : ℝ → ℝ) (μ₁ μ₂ : ℝ) (ρ₁ ρ₂ : ℕ → ℂ)
    (q d₁ d₂ : ℕ) (χm χk χr χs : DirichletCharacter ℂ q)
    (α₁ β₁ α₂ β₂ : ℤ → ℂ) (F : ℝ → ℝ → ℂ) (K : ℝ → ℝ → ℂ)
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η y = 0)
    (hα₁ : ∀ m : ℤ, α₁ m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ₁ : ∀ k : ℤ, β₁ k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (hα₂ : ∀ m : ℤ, α₂ m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ₂ : ∀ k : ℤ, β₂ k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (hfit : ∀ u v : ℝ, 1 ≤ u → u ≤ 16 → 1 ≤ v → v ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (u : ℂ) ^ ((p.2 : ℂ) * I) * (v : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      K u v = ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
        F (t / (M * N)) s * (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
      Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
      Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
        ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
      (∑ z ∈ triples X M N ×ˢ triples X M N,
        (tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
          tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2) *
        K (tripleValue X z.1 / (Y * (M * N))) (tripleValue X z.2 / (Y * (M * N)))) =
      (normalizer X Y M N) ^ (2 : ℕ) * ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H s t := by
  classical
  let S := triples X M N ×ˢ triples X M N
  let c : Triple X × Triple X → ℂ := fun z =>
    tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
      tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2
  let w : Triple X × Triple X → ℝ := fun z => tripleValue X z.1 / (Y * (M * N))
  let v : Triple X × Triple X → ℝ := fun z => tripleValue X z.2 / (Y * (M * N))
  have hsupp : ∀ z ∈ S, c z ≠ 0 → 1 ≤ w z ∧ w z ≤ 16 ∧ 1 ≤ v z ∧ v z ≤ 16 := by
    intro z hz hc
    obtain ⟨hc1,hc2⟩ := mul_ne_zero_iff.mp hc
    have h1 := triple_support X Y M N η μ₁ ρ₁ q d₁ χm χk α₁ β₁
      hY hM hN hη hα₁ hβ₁ z.1 hc1
    have h2 := triple_support X Y M N η μ₂ ρ₂ q d₂ χr χs α₂ β₂
      hY hM hN hη hα₂ hβ₂ z.2 hc2
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  let J : ℝ → ℝ → ℂ := fun s t => ∑ z ∈ S, c z *
    (F (t / (M * N)) s * (w z : ℂ) ^ ((t : ℂ) * I) *
      (v z : ℂ) ^ (((s - t : ℝ) : ℂ) * I))
  have hex := supported_inversion S c w v F (M * N) K hsupp hfit
  let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
    Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
    Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
      ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
  have hH : ∀ s t, H s t = (normalizer X Y M N)⁻¹ ^ (2 : ℕ) * J s t := by
    intro s t
    exact Qp_tensor X Y M N hY hM hN η μ₁ μ₂ ρ₁ ρ₂ q d₁ d₂ χm χk χr χs
      α₁ β₁ α₂ β₂ F s t
  have hi : Integrable (fun p : ℝ × ℝ => H p.1 p.2) := by
    have hJi : Integrable (fun p : ℝ × ℝ => J p.1 p.2) := hex.1
    have h := hJi.const_mul ((normalizer X Y M N)⁻¹ ^ (2 : ℕ))
    exact h.congr (Filter.Eventually.of_forall (fun p => (hH p.1 p.2).symm))
  refine ⟨hi, hi.prod_right_ae, hi.integral_prod_left, ?_⟩
  have hJ : ∀ s t, J s t = (normalizer X Y M N) ^ (2 : ℕ) * H s t := by
    intro s t
    rw [hH, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hZ, one_pow, one_mul]
  calc
    _ = ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, J s t := hex.2.2.2
    _ = ((M * N : ℝ) : ℂ)⁻¹ *
        ∫ s : ℝ, ∫ t : ℝ, (normalizer X Y M N) ^ (2 : ℕ) * H s t := by
      simp_rw [hJ]
    _ = _ := by simp only [integral_const_mul]; ring

theorem move_fourth {A B C D : Type*} (SA : Finset A) (SB : Finset B)
    (SC : Finset C) (SD : Finset D) (f : A → B → C → D → ℂ) :
    (∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, ∑ d ∈ SD, f a b c d) =
      ∑ d ∈ SD, ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, f a b c d := by
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

set_option maxHeartbeats 400000 in
/-- Unpack the two triples into the exact six-fold sum in the frozen statement. -/
theorem packed_literal (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (η ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ) (q d d' : ℕ)
    (χa χb χm χk χr χs : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (hsq : ∀ a : Tup X, Squarefree (aval a)) :
    (∑ z ∈ triples X M N ×ˢ triples X M N,
      (tripleCoeff X Y η ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
        q d χm χk α β z.1 *
       tripleCoeff X Y η (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
        q d' χr χs (fun m => (starRingEnd ℂ) (α m)) (fun n => (starRingEnd ℂ) (β n)) z.2) *
      ((ψ (-((M * N) * (tripleValue X z.1 / (Y * (M * N)) -
        tripleValue X z.2 / (Y * (M * N)))) / (ν : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * ((M * N) *
          (tripleValue X z.1 / (Y * (M * N)) - tripleValue X z.2 / (Y * (M * N)))) : ℝ) : ℂ)))) =
    (∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η ((aval a : ℝ) / Y) * η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        χa (aval a : ZMod q) * χb (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                χm ((m.toNat / d : ℕ) : ZMod q) * χk (kk : ZMod q) *
                χr ((r.toNat / d' : ℕ) : ZMod q) * χs (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0) := by
  classical
  simp only [triples, Finset.sum_product]
  rw [move_fourth]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro kk hkk
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro ss hss
  simp only [tripleCoeff, bCoeff, mCoeff, tripleValue,
    sig_conj_mul_char q χb ξ _ (hsq b), sig_mul_char q χa ξ _ (hsq a)]
  have hkern : (M * N) *
      ((aval b : ℝ) * m * kk / (Y * (M * N)) - (aval a : ℝ) * r * ss / (Y * (M * N))) =
      (((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y := by
    push_cast
    field_simp
  have hphase : lam *
      ((M * N) * ((aval b : ℝ) * m * kk / (Y * (M * N)) -
        (aval a : ℝ) * r * ss / (Y * (M * N)))) =
      lam * (((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y := by
    rw [hkern]
    ring
  rw [hphase, hkern]
  have hψ : -((((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y) / (ν : ℝ) =
      -(((((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y) / (ν : ℝ)) := by ring
  rw [hψ]
  by_cases hd : d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q
  · rw [ite_eq_left hd]
    by_cases hd' : d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q
    · have hab : d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
          d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q := ⟨hd.1, hd.2, hd'.1, hd'.2⟩
      rw [ite_eq_left hd', ite_eq_left hab]
      simp only [ofReal_mul]
      ring
    · have hab : ¬(d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
          d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q) := fun h => hd' h.2.2
      rw [ite_eq_right hd', ite_eq_right hab]
      ring
  · have hab : ¬(d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
        d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q) := fun h => hd ⟨h.1, h.2.1⟩
    rw [ite_eq_right hd, ite_eq_right hab]
    ring

/-- the paper lines 1043-1066: the frozen KernelSum, with no additional hypotheses. -/
theorem kernelSum : ArcsFold.ArcsMJ.KernelSum := by
  classical
  intro X Y M N η ψ ν lam q d d' χa χb χm χk χr χs ξ α β F
    hY hM hN _hν _hq _hd _hdq _hd' _hdq' hV hsq hη hα hβ hF hfit
  have hprod : 0 < ∏ i : Fin X.K, Vb X i := Finset.prod_pos (fun i _ => hV i)
  have hZ : normalizer X Y M N ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (mul_pos (mul_pos hprod hY) hM) hN).ne'
  have hαc : ∀ m : ℤ, (starRingEnd ℂ) (α m) ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := by
    intro m hm
    apply hα m
    intro h
    exact hm (by simp [h])
  have hβc : ∀ k : ℤ, (starRingEnd ℂ) (β k) ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N := by
    intro k hk
    apply hβ k
    intro h
    exact hk (by simp [h])
  let K : ℝ → ℝ → ℂ := fun u v =>
    (ψ (-((M * N) * (u - v)) / (ν : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (u - v)) : ℝ) : ℂ))
  have hp := Qp_kernel X Y M N hY hM hN hZ η ((ν : ℝ) * lam) (-(ν : ℝ) * lam)
    (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
    (fun p => ξ p * χa (p : ZMod q)) q d d' χm χk χr χs
    α β (fun m => (starRingEnd ℂ) (α m)) (fun k => (starRingEnd ℂ) (β k))
    F K hη hα hβ hαc hβc hfit
  refine ⟨hF, ?_, hp.1, hp.2.1, hp.2.2.1, ?_⟩
  · intro w w' hw1 hw16 hw'1 hw'16
    have hj := (hfit w w' hw1 hw16 hw'1 hw'16).1
    exact ⟨hj, hj.prod_right_ae, hj.integral_prod_left⟩
  · rw [← packed_literal X Y M N hY hM hN η ψ ν lam q d d' χa χb χm χk χr χs ξ α β hsq]
    change (∑ z ∈ triples X M N ×ˢ triples X M N, _ * K _ _) = _
    rw [hp.2.2.2]
    simp only [normalizer, ofReal_mul]
    ring


end FrozenKernel841
end


-- 原模块 MajFoldAssembly847
section
/-!
Proof of the frozen MajAssembly (n36), the paper lines 889-892 and 1081.
Adapted from the graph evidence of n35 after checking the frozen SHA256 and binders.
Only the ten-file frozen ArcsFold/MajFold closure is imported.
Cflat0 is chosen from ArcPointBody before nu; Ch = 4*Cp is chosen after nu.
-/

namespace MajFoldAssembly847

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ Complex MeasureTheory

/-- `RootHyp` contains `BHyp`, whose fifth conjunct is `1 ≤ k.Y`. -/
theorem root_Y_ge_one {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ}
    {ψ : ℝ → ℝ} {X : Data} {hX : X.K = K0} {k : Kern}
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k) : 1 ≤ k.Y := by
  obtain ⟨hB, -⟩ := h
  obtain ⟨-, -, -, -, hY, -⟩ := hB
  exact hY

/-- Line 1081: `(4 L^(3 A0) / Y) * (Cp * (Y^2 M N) * L^(-(E + 3 A0))) = 4 Cp (Y M N) L^(-E)`. -/
theorem scalar_cancel (L Y M N Cp A0 E : ℝ) (hL : 0 < L) (hY : Y ≠ 0) :
    4 * L ^ (3 * A0) / Y * (Cp * (Y ^ (2 : ℕ) * M * N) * L ^ (-(E + 3 * A0))) =
      4 * Cp * (Y * M * N) * L ^ (-E) := by
  have hexp : L ^ (3 * A0) * L ^ (-(E + 3 * A0)) = L ^ (-E) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [← hexp]
  field_simp

/-- The frozen n36 MajAssembly, the paper lines 889-892 and 1081. -/
theorem majAssembly : MajAssembly := by
  intro hQ hP hMeas K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη0 hη0s hψ hψc hc hκ hθ hθκ hA0 hC
    hE hcY hcθ hcX hv0
  obtain ⟨Cflat0, -, hCf⟩ := hP K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη0 hη0s hψ hψc hc hκ hθ
    hθκ hA0 hC hE hcY hcθ hcX hv0
  refine ⟨Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨Cp, x0, hCp, hx0, hpt⟩ := hCf Cflat hCflat ν hν
  refine ⟨4 * Cp, x0, fun x hx X hX k M N ξ α β hRoot hη hV hM hN hMN hξ hα hβ hβC => ?_⟩
  have hx1 : Real.exp 1 ≤ x := le_trans hx0 hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx1
  have hLpos : 0 < Real.log x := by linarith
  have hY1 : 1 ≤ k.Y := root_Y_ge_one hRoot
  have hYpos : 0 < k.Y := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hG := hpt x hx X hX k M N ξ α β hRoot hη hV hM hN hMN hξ hα hβ hβC
  obtain ⟨-, -, -, -, -, -, -, hB⟩ := hQ X k (Real.log x) A0 ν M N ξ α β
  have hW : 0 ≤ k.Y ^ (2 : ℕ) * M * N :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hMpos.le) hNpos.le
  have hB0 : 0 ≤ Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0)) :=
    mul_nonneg (mul_nonneg hCp.le hW) (Real.rpow_nonneg hLpos.le _)
  have hvol := hMeas (Real.log x) A0 k.Y ν hν hLpos.le hYpos.le
  calc ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖
      ≤ volume.real (M1nu (Real.log x) A0 k.Y ν) *
          (Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))) := hB _ hB0 hG
    _ ≤ 4 * Real.log x ^ (3 * A0) / k.Y *
          (Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))) :=
        mul_le_mul_of_nonneg_right hvol hB0
    _ = 4 * Cp * (k.Y * M * N) * Real.log x ^ (-E) := scalar_cancel _ _ _ _ _ _ _ hLpos hYpos.ne'

end MajFoldAssembly847
end


-- 原模块 MajFoldRoot845
section
/-!
The root of the paper lines 1041-1081, composed solely from the frozen
intermediates. The two analytic inputs and ArcMeas remain inside Maj.
-/
namespace MajFoldRoot845

open ArcsFold.ArcsMJ

theorem root_of
    (hParam : ArcParam) (hIntegral : QMajIntegral) (hSplit : S0Split)
    (hChars : CharExpand) (hSig : SigChar) (hConj : AdmConj)
    (hSupport : AdmSupport) (hKernel : KernelSum) (hPoint : ArcPoint)
    (hAssembly : MajAssembly) : Maj := by
  intro hFit hInt hMeas
  have hPointBody : ArcPointBody :=
    hPoint hParam hSplit hChars hSig hConj hSupport hKernel hFit hInt
  exact hAssembly hIntegral hPointBody hMeas

end MajFoldRoot845
end


-- 原模块 Op844AdmC
section
/-!
Proof of the frozen `ArcsFold.ArcsMJ.AdmConj` (the paper lines 1055-1057).

From Adm: M <= M1 <= M2 <= 2M, so 0 <= M, and every m in the window (M1, M2] is a
positive integer. There conj(m^(iv)) = m^(-iv); the Moebius value is an integer and
the indicator is 0 or 1, so conjugation fixes both. Take v' = -v, g0' = conj o g0.
-/

namespace Op844AdmC

open Complex ArcsFold.ArcsAL

/-- conj(r^(iv)) = r^(i(-v)) for a positive real r. -/
lemma conj_rpow_I (r : ℝ) (hr : 0 < r) (v : ℝ) :
    (starRingEnd ℂ) ((r : ℂ) ^ ((v : ℂ) * I)) = (r : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  have h := Complex.conj_cpow (r : ℂ) (((-v : ℝ) : ℂ) * I) harg
  rw [Complex.conj_ofReal] at h
  rw [h]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The window of Adm lies in the positive reals. -/
lemma window_pos {M M1 M2 : ℝ} (hM1 : M ≤ M1) (h12 : M1 ≤ M2) (hM2 : M2 ≤ 2 * M)
    {m : ℤ} (hm : M1 < (m : ℝ)) : (0 : ℝ) < (m : ℝ) := by
  have hM : 0 ≤ M := by linarith
  linarith

lemma intCast_eq_ofReal (m : ℤ) : (m : ℂ) = (((m : ℝ)) : ℂ) := by
  push_cast
  rfl

theorem admConj : ArcsFold.ArcsMJ.AdmConj := by
  intro x κ M α _hM hα
  obtain ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hrep⟩ := hα
  refine ⟨-v, M1, M2, fun n => (starRingEnd ℂ) (g0 n), by rwa [abs_neg], hM1, h12, hM2,
    fun n => by rw [Complex.norm_conj]; exact hg n, fun m => ?_⟩
  show (starRingEnd ℂ) (α m) = _
  rw [hrep m]
  by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hpos := window_pos hM1 h12 hM2 hc.1
    have hcp : (starRingEnd ℂ) ((m : ℂ) ^ ((v : ℂ) * I)) = (m : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
      rw [intCast_eq_ofReal]
      exact conj_rpow_I (m : ℝ) hpos v
    have hind : ∀ P : Prop, ∀ [Decidable P],
        (starRingEnd ℂ) (if P then (1 : ℂ) else 0) = (if P then (1 : ℂ) else 0) := by
      intro P _
      split_ifs <;> simp
    rw [map_mul, map_mul, map_mul, hcp, hind, map_intCast]
  · rw [ite_eq_right hc, ite_eq_right hc, map_zero]

end Op844AdmC
end


-- 原模块 Op844AdmS
section
/-!
Proof of the frozen `ArcsFold.ArcsMJ.AdmSupport` (the paper line 1043).

From Adm: M <= M1 <= M2 <= 2M, so 0 <= M, and every m in the window (M1, M2] is a
positive integer, where |m^(iv)| = 1, |g0| <= 1, |mu| <= 1 and the indicator is 0 or 1.
Outside the window alpha m = 0.
-/

namespace Op844AdmS

open Complex ArcsFold.ArcsAL

/-- |r^(iv)| = 1 for a positive real r. -/
lemma norm_rpow_I (r : ℝ) (hr : 0 < r) (v : ℝ) : ‖(r : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

/-- The window of Adm lies in the positive reals. -/
lemma window_pos {M M1 M2 : ℝ} (hM1 : M ≤ M1) (h12 : M1 ≤ M2) (hM2 : M2 ≤ 2 * M)
    {m : ℤ} (hm : M1 < (m : ℝ)) : (0 : ℝ) < (m : ℝ) := by
  have hM : 0 ≤ M := by linarith
  linarith

lemma intCast_eq_ofReal (m : ℤ) : (m : ℂ) = (((m : ℝ)) : ℂ) := by
  push_cast
  rfl

theorem admSupport : ArcsFold.ArcsMJ.AdmSupport := by
  intro x κ M α hα
  obtain ⟨v, M1, M2, g0, _hv, hM1, h12, hM2, hg, hrep⟩ := hα
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · rw [hrep m] at hm
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · rw [ite_eq_right hc] at hm
      exact absurd rfl hm
  · rw [hrep m]
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [ite_eq_left hc]
      have hpos := window_pos hM1 h12 hM2 hc.1
      have h1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [intCast_eq_ofReal]
        exact norm_rpow_I (m : ℝ) hpos v
      have h3 : ∀ k : ℕ, ‖(((ArithmeticFunction.moebius k : ℤ) : ℂ))‖ ≤ 1 := by
        intro k
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h4 : ∀ P : Prop, ∀ [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ ≤ 1 := by
        intro P _
        split_ifs <;> simp
      rw [norm_mul, norm_mul, norm_mul, h1, one_mul]
      calc _ ≤ (1 : ℝ) * 1 * 1 := by
            gcongr
            · exact hg _
            · exact h3 _
            · exact h4 _
        _ = 1 := by ring
    · rw [ite_eq_right hc, norm_zero]
      exact zero_le_one

end Op844AdmS
end


-- 原模块 Op844Char
section
/-!
Proof of the frozen `ArcsFold.ArcsMJ.CharExpand` (the paper line 1041).

S is the set of all six-tuples of Dirichlet characters modulo q, and
c χ = φ(q)^(-6) Σ_v f v ∏_i χ_i((v_i)⁻¹).
Six-fold orthogonality comes from the one-variable relation
`DirichletCharacter.sum_char_inv_mul_char_eq` and `Fintype.prod_sum`.
-/

namespace Op844Char

open scoped BigOperators

noncomputable section

/-- The tensor value ∏_i χ_i(u_i) on six units. -/
def tens {q : ℕ} (χ : Fin 6 → DirichletCharacter ℂ q) (u : Fin 6 → (ZMod q)ˣ) : ℂ :=
  ∏ i : Fin 6, χ i (u i : ZMod q)

lemma tens_norm {q : ℕ} (χ : Fin 6 → DirichletCharacter ℂ q) (u : Fin 6 → (ZMod q)ˣ) :
    ‖tens χ u‖ = 1 := by
  simp only [tens, norm_prod, DirichletCharacter.unit_norm_eq_one, Finset.prod_const_one]

/-- One variable: Σ_χ χ(v⁻¹) χ(u) = [v = u] φ(q). -/
lemma orth1 (q : ℕ) [NeZero q] (v u : (ZMod q)ˣ) :
    (∑ ψ : DirichletCharacter ℂ q, ψ ((v⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u : ZMod q)) =
      if v = u then ((q.totient : ℕ) : ℂ) else 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit (u : ZMod q)
  rw [ZMod.inv_coe_unit] at h
  rw [h]
  by_cases hvu : v = u
  · rw [ite_eq_left hvu, ite_eq_left (by rw [hvu])]
  · rw [ite_eq_right hvu, ite_eq_right (fun h' => hvu (Units.ext h'))]

/-- Six variables: Σ_χ tens χ v⁻¹ * tens χ u = [v = u] φ(q)^6. -/
lemma orth6 (q : ℕ) [NeZero q] (v u : Fin 6 → (ZMod q)ˣ) :
    (∑ χ : Fin 6 → DirichletCharacter ℂ q, tens χ (fun i => (v i)⁻¹) * tens χ u) =
      if v = u then ((q.totient : ℕ) : ℂ) ^ (6 : ℕ) else 0 := by
  have hsplit : ∀ χ : Fin 6 → DirichletCharacter ℂ q,
      tens χ (fun i => (v i)⁻¹) * tens χ u =
        ∏ i : Fin 6, (χ i (((v i)⁻¹ : (ZMod q)ˣ) : ZMod q) * χ i (u i : ZMod q)) := by
    intro χ
    simp only [tens, Finset.prod_mul_distrib]
  simp only [hsplit]
  rw [← Fintype.prod_sum (fun (i : Fin 6) (ψ : DirichletCharacter ℂ q) =>
    ψ (((v i)⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u i : ZMod q))]
  simp only [orth1]
  by_cases hvu : v = u
  · subst hvu
    simp
  · rw [ite_eq_right hvu]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ u i := Function.ne_iff.mp hvu
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The coefficient. -/
def coef (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (χ : Fin 6 → DirichletCharacter ℂ q) :
    ℂ :=
  (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ * ∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)

lemma totient_pos' (q : ℕ) [NeZero q] : 0 < q.totient :=
  Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))

lemma card_units6 (q : ℕ) [NeZero q] :
    Fintype.card (Fin 6 → (ZMod q)ˣ) = q.totient ^ (6 : ℕ) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card_units_eq_totient]

lemma expand (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (u : Fin 6 → (ZMod q)ˣ) :
    f u = ∑ χ : Fin 6 → DirichletCharacter ℂ q, coef q f χ * tens χ u := by
  have hT : ((q.totient : ℕ) : ℂ) ^ (6 : ℕ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (totient_pos' q).ne')
  have step : (∑ χ : Fin 6 → DirichletCharacter ℂ q, coef q f χ * tens χ u) =
      (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ * ∑ v : Fin 6 → (ZMod q)ˣ,
        f v * ∑ χ : Fin 6 → DirichletCharacter ℂ q, tens χ (fun i => (v i)⁻¹) * tens χ u := by
    simp only [coef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [step]
  simp only [orth6, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have key : ∀ z : ℂ, z = (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ *
      (z * ((q.totient : ℕ) : ℂ) ^ (6 : ℕ)) := by
    intro z
    rw [mul_comm z, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  exact key (f u)

lemma coef_norm (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (χ : Fin 6 → DirichletCharacter ℂ q) : ‖coef q f χ‖ ≤ 1 := by
  have hTpos : (0 : ℝ) < ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) :=
    pow_pos (Nat.cast_pos.mpr (totient_pos' q)) _
  have hsum : ‖∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)‖ ≤
      ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) := by
    calc ‖∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)‖
        ≤ ∑ v : Fin 6 → (ZMod q)ˣ, ‖f v * tens χ (fun i => (v i)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ _v : Fin 6 → (ZMod q)ˣ, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          rw [norm_mul, tens_norm, mul_one]
          exact hf v
      _ = ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, card_units6, nsmul_eq_mul, mul_one,
            Nat.cast_pow]
  rw [coef, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hTpos, mul_one]
  exact hsum

lemma card_le (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (Fin 6 → DirichletCharacter ℂ q)).card ≤ q ^ (6 : ℕ) := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hc]
  exact Nat.pow_le_pow_left (Nat.totient_le q) 6

theorem charExpand : ArcsFold.ArcsMJ.CharExpand := by
  intro q hq f hf
  have : NeZero q := ⟨by omega⟩
  refine ⟨Finset.univ, coef q f, card_le q, fun χ _ => coef_norm q f hf χ, fun u => ?_⟩
  exact expand q f u

end

end Op844Char
end


-- 原模块 Op844Sig
section
/-!
Proof of the frozen `ArcsFold.ArcsMJ.SigChar` (the paper lines 1054-1057).

sig σ n = ∏_{p ∣ n prime} σ p. For squarefree n the product of the prime factors is n,
and a Dirichlet character is multiplicative, so ∏_{p ∣ n} χ(p) = χ(n).
-/

namespace Op844Sig

open scoped BigOperators

/-- For squarefree n, χ(n) is the product of χ(p) over the prime factors of n. -/
lemma char_prod (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : Squarefree n) :
    χ (n : ZMod q) = ∏ p ∈ n.primeFactors, χ (p : ZMod q) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod, map_prod]

theorem sigChar : ArcsFold.ArcsMJ.SigChar := by
  intro q χ ξ n hn
  have hχ := char_prod q χ n hn
  refine ⟨?_, ?_⟩
  · show (∏ p ∈ n.primeFactors, (ξ p * χ (p : ZMod q))) =
        (∏ p ∈ n.primeFactors, ξ p) * χ (n : ZMod q)
    rw [Finset.prod_mul_distrib, hχ]
  · show (∏ p ∈ n.primeFactors, ((starRingEnd ℂ) (ξ p) * χ (p : ZMod q))) =
        (starRingEnd ℂ) (∏ p ∈ n.primeFactors, ξ p) * χ (n : ZMod q)
    rw [Finset.prod_mul_distrib, hχ, map_prod]

end Op844Sig
end


-- 原模块 PinsEasy828
section
/-! Local proofs of the easy pins. -/

namespace ArcsFold.MajFoldPinsProbe828

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ
  ArcsFold.MajFoldPins

theorem zeroMem : ZeroMem := by
  intro L A0 Y ν hL hA0 hY
  refine ⟨le_refl 0, zero_lt_one, ?_⟩
  simp only [mul_zero, Int.fract_zero]
  have hQ : (1 : ℝ) ≤ L ^ A0 := Real.one_le_rpow hL hA0
  refine ⟨le_refl 0, zero_lt_one, 1, 0, le_refl 1, by exact_mod_cast hQ, by simp, ?_⟩
  have hpos : 0 < L ^ A0 := lt_of_lt_of_le zero_lt_one hQ
  simp [ArcsFold.Dirty.dZ]
  positivity

theorem subIco : SubIco := by
  intro L A0 Y ν θ hθ
  exact ⟨hθ.1, hθ.2.1⟩

theorem hnuDiag : HnuDiag := by
  intro k L A0 ν a b hν
  have hν' : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  unfold ArcsFold.EngineEnd.Hnu ArcsFold.Engine.cmpNu
  congr 1
  · congr 3
    push_cast
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hν']
  · simp only [sub_self, Int.cast_zero, mul_zero, Complex.exp_zero]
    rw [MeasureTheory.setIntegral_const]
    simp [MeasureTheory.measureReal_def]

theorem qMajZero : QMajZero := by
  refine ⟨?_, ?_⟩
  · intro X k L A0 ν M N ξ β
    simp [ArcsFold.EngineHead.QMaj]
  · intro X k L A0 ν M N ξ α β hi
    obtain ⟨i, hi⟩ := hi
    have : IsEmpty (ArcsFold.EngineEnd.Tup X) := ⟨fun a => by
      have h := (a i).2
      simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
      exact hi _ h.1 h.2⟩
    simp [ArcsFold.EngineHead.QMaj]

theorem malPlain : MalPlain := by
  intro M χ α t
  unfold ArcsFold.ArcsAL.Mal ArcsFold.ArcsMV.dpoly
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  dsimp only
  rw [ite_eq_left ⟨one_dvd n, Nat.coprime_one_right _⟩]
  rw [show (((n / 1 : ℕ)) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]

theorem easyPins : ZeroMem ∧ SubIco ∧ HnuDiag ∧ QMajZero ∧ MalPlain :=
  ⟨zeroMem, subIco, hnuDiag, qMajZero, malPlain⟩

end ArcsFold.MajFoldPinsProbe828
end


-- 原模块 PinsRest834
section
/-!
# Proof of the pins n16 (`ArcsFold.MajFoldPins.Pins`, MajFoldPins.lean, sha256 79eb5a3d...), unit

Items 1, 2, 3, 4, 7 are n18's `PinsEasy828.lean` (namespace `ArcsFold.MajFoldPinsProbe828`), imported unchanged.
This file proves the other nine items in a fresh namespace and assembles `Pins`:
items 10, 11, 12 (`M1nuNu`, `M1nuFull`, `M1nuMeas`), 8, 9 (`QMajValue`, `QMajFixture`), 6 (`CharExp5`) and
5, 13, 14 (`S0Values`, `S0More`, `S0Unique20`).
-/

namespace ArcsFold.MajFoldPinsProof834

section M1
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.MajFoldPins

theorem dZ_sub_int (x : ℝ) (h : ℤ) : dZ (x - h) = dZ x := by
  unfold dZ
  rw [round_sub_intCast]
  congr 1
  push_cast
  ring

theorem mem_M1_one_zero (Y θ : ℝ) : θ ∈ M1 1 0 Y ↔ 0 ≤ θ ∧ θ < 1 ∧ dZ θ ≤ 2 / Y := by
  simp only [M1, Set.mem_ofPred_eq, Real.rpow_zero, mul_one]
  constructor
  · rintro ⟨h0, h1, kk, h, hk1, hk2, _, hd⟩
    have hkk : kk = 1 := by
      have h' : kk ≤ 1 := by exact_mod_cast hk2
      omega
    subst hkk
    refine ⟨h0, h1, ?_⟩
    simpa only [Nat.cast_one, div_one, dZ_sub_int] using hd
  · rintro ⟨h0, h1, hd⟩
    refine ⟨h0, h1, 1, 0, le_refl 1, by simp, by decide, ?_⟩
    simpa using hd

theorem dZ_neg_small (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : dZ (-θ) = θ := by
  unfold dZ
  have hr : round (-θ) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hr]
  simp [abs_of_nonneg h0]

theorem dZ_neg_big (θ : ℝ) (h0 : 1 / 2 < θ) (h1 : θ < 1) : dZ (-θ) = 1 - θ := by
  unfold dZ
  have hr : round (-θ) = -1 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hr]
  push_cast
  rw [abs_of_nonneg (by linarith)]
  ring

theorem m1nuNu : M1nuNu := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hm⟩
    rw [mem_M1_one_zero] at hm
    obtain ⟨_, _, hd⟩ := hm
    have hf : Int.fract (-((1 : ℤ) : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
    rw [hf] at hd
    have hr : round (1 / 2 : ℝ) = 1 := by
      rw [round_eq]
      norm_num
    unfold dZ at hd
    rw [hr] at hd
    norm_num [abs_of_neg] at hd
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hf : Int.fract (-((2 : ℤ) : ℝ) * (1 / 2 : ℝ)) = 0 := by
      rw [Int.fract_eq_iff]
      exact ⟨le_refl 0, by norm_num, -1, by norm_num⟩
    rw [hf, mem_M1_one_zero]
    refine ⟨le_refl 0, by norm_num, ?_⟩
    simp only [dZ, round_zero, Int.cast_zero, sub_zero, abs_zero]
    norm_num

theorem m1nu_full (ν : ℤ) : M1nu 1 0 1 ν = Set.Ico (0 : ℝ) 1 := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, Set.mem_Ico, mem_M1_one_zero]
  constructor
  · rintro ⟨h0, h1, _⟩
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, h1, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
    calc dZ (Int.fract (-(ν : ℝ) * θ)) ≤ 1 / 2 := abs_sub_round _
      _ ≤ 2 / 1 := by norm_num

theorem cmpNu_full (ν n : ℤ) : cmpNu 1 0 1 ν n = if n = 0 then 1 else 0 := by
  unfold cmpNu
  rw [m1nu_full, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · subst hn
    simp
  · have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have he : ∀ θ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * θ) := by
      intro θ
      congr 1
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * ↑n * ((1 : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1]
    simp

theorem m1nuFull : M1nuFull := by
  intro ν
  refine ⟨m1nu_full ν, ?_, cmpNu_full ν⟩
  rw [m1nu_full, Real.volume_real_Ico_of_le zero_le_one]
  norm_num

theorem m1nu_meas_set : M1nu 1 0 100 1 = Set.Icc (0 : ℝ) (1 / 50) ∪ Set.Ico (49 / 50 : ℝ) 1 := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, mem_M1_one_zero, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
  have hfr : dZ (Int.fract (-((1 : ℤ) : ℝ) * θ)) = dZ (-θ) := by
    rw [← Int.self_sub_floor, dZ_sub_int]
    congr 1
    push_cast
    ring
  rw [hfr]
  constructor
  · rintro ⟨h0, h1, _, _, hd⟩
    by_cases hθ : θ ≤ 1 / 2
    · rw [dZ_neg_small θ h0 hθ] at hd
      left
      constructor <;> linarith
    · rw [not_le] at hθ
      rw [dZ_neg_big θ hθ h1] at hd
      right
      constructor <;> linarith
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨h0, by linarith, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
      rw [dZ_neg_small θ h0 (by linarith)]
      linarith
    · refine ⟨by linarith, h1, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
      rw [dZ_neg_big θ (by linarith) h1]
      linarith

theorem m1nuMeas : M1nuMeas := by
  refine ⟨m1nu_meas_set, ?_⟩
  have hd : Disjoint (Set.Icc (0 : ℝ) (1 / 50)) (Set.Ico (49 / 50 : ℝ) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hy, _⟩
    linarith
  rw [m1nu_meas_set, MeasureTheory.measureReal_union hd measurableSet_Ico
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
    Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Ico_of_le (by norm_num)]
  norm_num

end M1

section Q
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead
  ArcsFold.MajFoldPins

theorem qMajFixture : QMajFixture := by
  refine ⟨?_, ?_⟩
  · let Zz : PositionSet (0 : ℝ) :=
      { points := {_root_.Count.e1}
        primitive := by
          intro z hz
          rw [Finset.mem_singleton] at hz
          subst hz
          show Int.gcd 1 0 = 1
          rfl
        root_mem := Finset.mem_singleton_self _
        ratio_bounds := by
          intro z hz z' hz'
          rw [Finset.mem_singleton] at hz hz'
          subst hz hz'
          norm_num [_root_.Count.tau, _root_.Count.e1] }
    let W : CompanionChoice Zz :=
      { w := fun _ => (0, 1)
        det_one := by
          rintro ⟨z, hz⟩
          change z ∈ ({_root_.Count.e1} : Finset Vec) at hz
          rw [Finset.mem_singleton] at hz
          subst hz
          show (1 : ℤ) * 1 - 0 * 0 = 1
          rfl }
    exact ⟨⟨1, 0, fun _ => {3, 5}, fun _ => 0, 0, Zz, W⟩, rfl, fun _ => rfl⟩
  · exact ⟨⟨1, 0, fun y => y, fun u => if u = 2 then 1 else 0, fun _ => 0⟩, rfl, rfl, rfl⟩

theorem qMajValue : QMajValue := by
  intro X k hK hband hY hη hψ
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  obtain ⟨Y, d0, η, ψ1, cmp⟩ := k
  dsimp only at hK hband hY hη hψ
  subst hK hY hη hψ
  have hb : band = fun _ => {3, 5} := funext hband
  subst hb
  set X : Data := ⟨1, J, fun _ => {3, 5}, w, ρ, Zz, W⟩ with hX
  set kk : Kern := ⟨1, d0, fun y => y, fun u => if u = 2 then 1 else 0, cmp⟩ with hkk
  have hP : ∀ i, P X i = {3, 5} := by
    intro i
    simp [P, X, Finset.filter_insert, Finset.filter_singleton, Nat.prime_three, Nat.prime_five]
  have h3 : (3 : ℕ) ∈ P X 0 := by rw [hP]; simp
  have h5 : (5 : ℕ) ∈ P X 0 := by rw [hP]; simp
  let a3 : Tup X := fun _ => ⟨3, h3⟩
  let a5 : Tup X := fun _ => ⟨5, h5⟩
  have huniv : (Finset.univ : Finset (Tup X)) = {a3, a5} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have key : ∀ p : ℕ, p ∈ P X 0 → p = 3 ∨ p = 5 := by
      intro p hp
      rw [hP] at hp
      simpa using hp
    rcases key _ (a 0).2 with ha | ha
    · left
      funext i
      fin_cases i
      exact Subtype.ext ha
    · right
      funext i
      fin_cases i
      exact Subtype.ext ha
  have hne : a3 ≠ a5 := by
    intro h
    have := congrArg (fun a : Tup X => (a 0).1) h
    simp [a3, a5] at this
  have hav3 : aval a3 = 3 := by simp [aval, a3]
  have hav5 : aval a5 = 5 := by simp [aval, a5]
  have hVb : (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) = 64 / 225 := by
    show (∏ i : Fin 1, Vb X i ^ 2 : ℝ) = 64 / 225
    rw [Fin.prod_univ_one]
    simp only [Vb, hP]
    rw [Finset.sum_pair (by norm_num)]
    norm_num
  have hH : ∀ (t : ℤ) (a b : ℕ), Hnu kk 1 0 1 t a b = if t = -2 ∧ t = (a : ℤ) - b then 1 else 0 := by
    intro t a b
    simp only [Hnu, kk, cmpNu_full]
    simp only [div_one, Int.cast_one]
    by_cases h1 : t = -2
    · have c1 : -((t : ℝ)) = 2 := by rw [h1]; norm_num
      rw [ite_eq_left c1]
      by_cases h2 : t = (a : ℤ) - b
      · have c2 : t - 1 * ((a : ℤ) - b) = 0 := by rw [← h2]; ring
        rw [ite_eq_left c2, ite_eq_left ⟨h1, h2⟩]
        simp
      · have c2 : ¬ (t - 1 * ((a : ℤ) - b) = 0) := by
          intro h
          apply h2
          linarith
        rw [ite_eq_right c2, ite_eq_right (fun h => h2 h.2)]
        simp
    · have c1 : ¬ (-((t : ℝ)) = 2) := by
        intro h
        apply h1
        exact_mod_cast (by linarith : (t : ℝ) = -2)
      rw [ite_eq_right c1, ite_eq_right (show ¬ (t = -2 ∧ t = (a : ℤ) - b) from fun h => h1 h.1)]
      simp
  have hfl4 : ⌊(2 : ℝ) * 2⌋ = 4 := by norm_num
  have hfl1 : ⌊(2 : ℝ) * (1 / 2)⌋ = 1 := by norm_num
  have hIcc4 : Finset.Icc (1 : ℤ) 4 = {1, 2, 3, 4} := by decide
  have hsig3 : sig (fun p : ℕ => if p = 3 then Complex.I else 1) 3 = Complex.I := by
    simp [sig, Nat.prime_three.primeFactors]
  have hsig5 : sig (fun p : ℕ => if p = 3 then Complex.I else 1) 5 = 1 := by
    simp [sig, Nat.prime_five.primeFactors]
  unfold QMaj
  rw [hVb, huniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [hav3, hav5, hsig3, hsig5, hH, hfl4, hfl1, hIcc4, Finset.Icc_self]
  simp only [kk]
  norm_num
  linear_combination (-3375 / 64 : ℂ) * Complex.I_sq

end Q

section Char
open ArcsFold.MajFoldPins

theorem totient5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)

theorem sum_units_exp :
    ∑ v : (ZMod 5)ˣ, Complex.exp (2 * Real.pi * Complex.I * (((v : ZMod 5).val : ℂ) / 5)) = -1 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 5) with hζ
  have hprim : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hgeom : ∑ i ∈ Finset.range 5, ζ ^ i = 0 := hprim.geom_sum_eq_zero (by norm_num)
  have hpow : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / 5)) = ζ ^ n := by
    intro n
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have himg : (Finset.univ : Finset (ZMod 5)ˣ).image (fun v : (ZMod 5)ˣ => ((v : ZMod 5).val)) = {1, 2, 3, 4} := by
    decide
  rw [← Finset.sum_image (f := fun n => ζ ^ n) (g := fun v : (ZMod 5)ˣ => ((v : ZMod 5).val))]
  · rw [himg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hgeom
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    linear_combination hgeom
  · intro x _ y _ h
    exact Units.ext (ZMod.val_injective 5 h)

theorem orth (u v : (ZMod 5)ˣ) :
    ∑ χ : DirichletCharacter ℂ 5, (starRingEnd ℂ) (χ (v : ZMod 5)) * χ (u : ZMod 5) =
      if v = u then 4 else 0 := by
  have h : ∀ χ : DirichletCharacter ℂ 5,
      (starRingEnd ℂ) (χ (v : ZMod 5)) * χ (u : ZMod 5) = χ ((v⁻¹ * u : (ZMod 5)ˣ) : ZMod 5) := by
    intro χ
    rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ← map_mul,
      Units.val_mul]
  simp_rw [h]
  rw [DirichletCharacter.sum_characters_eq]
  simp [Units.val_eq_one, inv_mul_eq_one, totient5, Units.val_inj]

theorem charExp5 : CharExp5 := by
  unfold CharExp5
  intro f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 5,
      totient5]
  · intro u
    have : ∀ χ : DirichletCharacter ℂ 5, c χ * χ (u : ZMod 5) =
        (1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) *
          ((starRingEnd ℂ) (χ (v : ZMod 5)) * χ (u : ZMod 5)) := by
      intro χ
      simp only [c, mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun χ _ => this χ), ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth u]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · intro χ
    have hf : ∀ v : (ZMod 5)ˣ, ‖f (v : ZMod 5)‖ = 1 := by
      intro v
      show ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((v : ZMod 5).val : ℂ) / 5))‖ = 1
      have harg : (2 * ↑Real.pi * Complex.I * (((v : ZMod 5).val : ℂ) / 5)) =
          ((2 * Real.pi * ((v : ZMod 5).val : ℝ) / 5 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖∑ v : (ZMod 5)ˣ, f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))‖ ≤ 4 := by
      calc _ ≤ ∑ v : (ZMod 5)ˣ, ‖f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))‖ := norm_sum_le _ _
        _ ≤ ∑ v : (ZMod 5)ˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [norm_mul, Complex.norm_conj, hf v, one_mul]
          exact DirichletCharacter.norm_le_one χ _
        _ = 4 := by simp [ZMod.card_units_eq_totient, totient5]
    show ‖(1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))‖ ≤ 1
    rw [norm_mul]
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h4]
    linarith
  · show (1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) *
        (starRingEnd ℂ) ((1 : DirichletCharacter ℂ 5) (v : ZMod 5)) = -1 / 4
    simp only [MulChar.one_apply_coe, map_one, mul_one]
    rw [show (∑ v : (ZMod 5)ˣ, f (v : ZMod 5)) = -1 from sum_units_exp]
    norm_num

end Char

section S0
open ArcsFold.ArcsMJ ArcsFold.MajFoldPins

theorem pfl20 : Nat.primeFactorsList 20 = [2, 2, 5] := by simp
theorem pfl35 : Nat.primeFactorsList 35 = [5, 7] := by simp
theorem pfl72 : Nat.primeFactorsList 72 = [2, 2, 2, 3, 3] := by simp

theorem pf20 : Nat.primeFactors 20 = {2, 5} := by
  rw [← Nat.toFinset_factors, pfl20]
  decide

theorem pf35 : Nat.primeFactors 35 = {5, 7} := by
  rw [← Nat.toFinset_factors, pfl35]
  decide

theorem pf72 : Nat.primeFactors 72 = {2, 3} := by
  rw [← Nat.toFinset_factors, pfl72]
  decide

theorem fac20_2 : Nat.factorization 20 2 = 2 := by
  rw [← Nat.primeFactorsList_count_eq, pfl20]
  decide

theorem fac72_2 : Nat.factorization 72 2 = 3 := by
  rw [← Nat.primeFactorsList_count_eq, pfl72]
  decide

theorem fac72_3 : Nat.factorization 72 3 = 2 := by
  rw [← Nat.primeFactorsList_count_eq, pfl72]
  decide

theorem s0Values : S0Values := by
  refine ⟨?_, ?_⟩
  · unfold s0Part
    rw [pf20, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton, fac20_2]
    norm_num
  · unfold s0Part
    rw [pf35, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

theorem s0More : S0More := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold s0Part
    rw [pf72, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton, fac72_2,
      fac72_3]
    norm_num
  · unfold s0Part
    simp
  · unfold s0Part
    simp
  · unfold s0Part
    rw [pf20, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · unfold s0Part
    rw [pf20, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton, fac20_2]
    norm_num

theorem s0Unique20 : S0Unique20 := by
  refine ⟨?_, by decide, by decide⟩
  intro s
  constructor
  · rintro ⟨hdvd, hpf, hcop⟩
    have hs : s ∈ Nat.divisors 20 := Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
    have hd : Nat.divisors 20 = {1, 2, 4, 5, 10, 20} := by decide
    rw [hd] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have h5 : ∀ n : ℕ, 5 ∣ n → n ≠ 0 → 5 ∈ n.primeFactors := fun n h hn =>
      Nat.mem_primeFactors.2 ⟨Nat.prime_five, h, hn⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · rfl
    · exact absurd (hpf 5 (h5 5 (by norm_num) (by norm_num))) (by norm_num)
    · exact absurd (hpf 5 (h5 10 (by norm_num) (by norm_num))) (by norm_num)
    · exact absurd (hpf 5 (h5 20 (by norm_num) (by norm_num))) (by norm_num)
  · rintro rfl
    refine ⟨by norm_num, ?_, by decide⟩
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have h4 : p ∣ 2 ^ 2 := hp'.2.1
    have h2 : p ∣ 2 := hp'.1.dvd_of_dvd_pow h4
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp'.1 Nat.prime_two).1 h2
    subst hp2
    norm_num

end S0

open ArcsFold.MajFoldPins in
/-- The pins of step 1, all fourteen conjuncts, in the order of `Pins`. -/
theorem pins : Pins := by
  unfold Pins
  exact ⟨ArcsFold.MajFoldPinsProbe828.zeroMem, ArcsFold.MajFoldPinsProbe828.subIco,
    ArcsFold.MajFoldPinsProbe828.hnuDiag, ArcsFold.MajFoldPinsProbe828.qMajZero, s0Values, charExp5,
    ArcsFold.MajFoldPinsProbe828.malPlain, qMajValue, qMajFixture, m1nuNu, m1nuFull, m1nuMeas, s0More,
    s0Unique20⟩

end ArcsFold.MajFoldPinsProof834
end


-- 原模块 S0Proof843
section
/-! Port of n13 into the frozen n27 statement, the paper lines 1041, 1081.
The shared s0Part is used directly, with no local replacement definition. -/
namespace S0Gate843
open ArcsFold.ArcsMJ

lemma filt_pos (q : ℕ) (f : ℕ →₀ ℕ) (p : ℕ) (h : p ∣ q) :
    (f.filter (fun p : ℕ => p ∣ q)) p = f p := by
  rw [Finsupp.filter_apply, ite_eq_left h]

lemma filt_neg (q : ℕ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ p ∣ q) :
    (f.filter (fun p : ℕ => p ∣ q)) p = 0 := by
  rw [Finsupp.filter_apply, ite_eq_right h]

lemma s0Part_eq_prod (q : ℕ) (n : ℕ) :
    s0Part q n = (n.factorization.filter (fun p : ℕ => p ∣ q)).prod (fun p k => p ^ k) := by
  unfold s0Part Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos q _ p (Finset.mem_filter.mp hp).2]

lemma s0Part_factorization (q : ℕ) (n : ℕ) :
    (s0Part q n).factorization = n.factorization.filter (fun p : ℕ => p ∣ q) := by
  rw [s0Part_eq_prod]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma s0Part_ne_zero (q : ℕ) (n : ℕ) : s0Part q n ≠ 0 := by
  unfold s0Part
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

lemma s0Part_dvd (q : ℕ) (n : ℕ) : s0Part q n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (s0Part_ne_zero q n) hn.ne', s0Part_factorization]
  intro p
  by_cases h : p ∣ q
  · rw [filt_pos q _ p h]
  · rw [filt_neg q _ p h]; exact Nat.zero_le _

lemma s0Part_smooth (q n : ℕ) (p : ℕ) (hp : p ∈ (s0Part q n).primeFactors) : p ∣ q := by
  have h0 : (s0Part q n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp)
      (s0Part_ne_zero q n)).mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [s0Part_factorization] at h0
  by_contra h
  exact h0 (filt_neg q _ p h)

lemma s0Part_rough (q n : ℕ) (hn : n ≠ 0) : Nat.Coprime (n / s0Part q n) q := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hr0 : n / s0Part q n ≠ 0 := by
    intro hz
    have hprod := Nat.mul_div_cancel' (s0Part_dvd q n)
    rw [hz, mul_zero] at hprod
    exact hn hprod.symm
  have hfac : (n / s0Part q n).factorization p = 0 := by
    rw [Nat.factorization_div (s0Part_dvd q n), s0Part_factorization,
      Finsupp.coe_tsub, Pi.sub_apply, filt_pos q _ p hpq, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hp hr0).mp hpn
  omega

lemma s0Part_split (q a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, p ∣ q) (hB : Nat.Coprime b q) :
    s0Part q (a * b) = a := by
  apply Nat.eq_of_factorization_eq (s0Part_ne_zero q _) ha
  intro p
  rw [s0Part_factorization, Nat.factorization_mul ha hb]
  by_cases h : p ∣ q
  · rw [filt_pos q _ p h, Finsupp.add_apply]
    have hz : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      have hc : Nat.Coprime p q := hB.of_dvd_left (Nat.dvd_of_mem_primeFactors hm)
      exact (Nat.prime_of_mem_primeFactors hm).coprime_iff_not_dvd.mp hc h
    omega
  · rw [filt_neg q _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)

theorem unique_split (q m : ℕ) (_hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∃! s : ℕ, 1 ≤ s ∧ s ∣ m ∧ (∀ p ∈ s.primeFactors, p ∣ q) ∧ Nat.Coprime (m / s) q := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨s0Part q m, ⟨Nat.one_le_iff_ne_zero.mpr (s0Part_ne_zero q m),
    s0Part_dvd q m, s0Part_smooth q m, s0Part_rough q m hm0⟩, ?_⟩
  intro s hs
  have hs0 : s ≠ 0 := by omega
  have hr0 : m / s ≠ 0 := by
    intro hz
    have hprod := Nat.mul_div_cancel' hs.2.1
    rw [hz, mul_zero] at hprod
    omega
  have hx := s0Part_split q s (m / s) hs0 hr0 hs.2.2.1 hs.2.2.2
  rw [Nat.mul_div_cancel' hs.2.1] at hx
  exact hx.symm

theorem pin_6_20 : s0Part 6 20 = 4 := by
  change s0Part 6 (4 * 5) = 4
  refine s0Part_split 6 4 5 (by norm_num) (by norm_num) ?_ (by norm_num)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hd2 : p ∣ 2 := hprime.dvd_of_dvd_pow (show p ∣ 2^2 from hdvd)
  have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hd2
  subst p
  norm_num

theorem pin_6_35 : s0Part 6 35 = 1 := by
  change s0Part 6 (1 * 35) = 1
  apply s0Part_split <;> norm_num


noncomputable def weight : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_inv_rev, mul_comm]

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := inv_nonneg.mpr (Real.sqrt_nonneg _)
lemma weight_rpow (n : ℕ) : weight n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  simp only [weight, MonoidHom.coe_mk, OneHom.coe_mk, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]

lemma prime_sqrt_bounds {p : ℕ} (hp : p.Prime) :
    4 / 3 ≤ Real.sqrt p ∧ 0 < Real.sqrt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.sq_sqrt (Nat.cast_nonneg p)
  have hn := Real.sqrt_nonneg (p : ℝ)
  constructor <;> nlinarith

lemma weight_prime_lt {p : ℕ} (hp : p.Prime) : ‖weight p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)]
  change (Real.sqrt p)⁻¹ < 1
  exact (inv_lt_one₀ (prime_sqrt_bounds hp).2).mpr (by linarith [(prime_sqrt_bounds hp).1])

lemma factor_le_four {p : ℕ} (hp : p.Prime) : (1 - weight p)⁻¹ ≤ 4 := by
  have hs := prime_sqrt_bounds hp
  have hw : weight p ≤ 3 / 4 := by
    change (Real.sqrt p)⁻¹ ≤ 3 / 4
    rw [inv_eq_one_div, div_le_iff₀ hs.2]
    linarith [hs.1]
  have hpos : 0 < 1 - weight p := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  linarith

lemma series (q : ℕ) :
    Summable (fun n : Nat.factoredNumbers q.primeFactors => weight n) ∧
    (∑' n : Nat.factoredNumbers q.primeFactors, weight n) =
      ∏ p ∈ q.primeFactors, (1 - weight p)⁻¹ := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight) (fun {_} hp => weight_prime_lt hp) q.primeFactors
  have hf : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  rw [hf] at h
  exact ⟨h.1.of_norm, h.2.tsum_eq⟩

theorem series_bound (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun n : Nat.factoredNumbers q.primeFactors => (n.val : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∑' n : Nat.factoredNumbers q.primeFactors, (n.val : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (q : ℝ)^2 := by
  simp_rw [← weight_rpow]
  refine ⟨(series q).1, ?_⟩
  rw [(series q).2]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ)^2 := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have h := weight_prime_lt (Nat.prime_of_mem_primeFactors hp)
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)] at h
        linarith
      · intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
        exact (factor_le_four hprime).trans (by nlinarith)
    _ = (∏ p ∈ q.primeFactors, (p : ℝ))^2 := (Finset.prod_pow _ _ _)
    _ ≤ (q : ℝ)^2 := by
      have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
      have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      nlinarith
theorem finite_bound (q : ℕ) (hq : 1 ≤ q)
    (S : Finset (Nat.factoredNumbers q.primeFactors)) :
    (∑ n ∈ S, (n.val : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (q : ℝ)^2 := by
  exact (Summable.sum_le_tsum S
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n.val) _)
    (series_bound q hq).1).trans (series_bound q hq).2

theorem factored_iff (q n : ℕ) (hq : 1 ≤ q) :
    n ∈ Nat.factoredNumbers q.primeFactors ↔
      1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∣ q := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  constructor
  · intro h
    exact ⟨Nat.one_le_iff_ne_zero.mpr h.1, fun p hp => Nat.dvd_of_mem_primeFactors (h.2 hp)⟩
  · intro h
    refine ⟨Nat.one_le_iff_ne_zero.mp h.1, fun p hp => ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h.2 p hp, by omega⟩


/-- The arithmetic split in fact holds even at q = 0. -/
lemma split_properties (q m : ℕ) (hm : 1 ≤ m) :
    1 ≤ s0Part q m ∧ s0Part q m ∣ m ∧
      (∀ p ∈ (s0Part q m).primeFactors, p ∣ q) ∧
      Nat.Coprime (m / s0Part q m) q ∧ 1 ≤ m / s0Part q m ∧
      s0Part q m * (m / s0Part q m) = m ∧
      ∀ d : ℕ, 1 ≤ d → d ∣ m → (∀ p ∈ d.primeFactors, p ∣ q) →
        Nat.Coprime (m / d) q → d = s0Part q m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hmul := Nat.mul_div_cancel' (s0Part_dvd q m)
  have hquot : 1 ≤ m / s0Part q m := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rw [hz, mul_zero] at hmul
    exact hm0 hmul.symm
  refine ⟨Nat.one_le_iff_ne_zero.mpr (s0Part_ne_zero q m),
    s0Part_dvd q m, s0Part_smooth q m, s0Part_rough q m hm0, hquot, hmul, ?_⟩
  intro d hd hdiv hsup hcop
  have hquot0 : m / d ≠ 0 := by
    intro hz
    have hh := Nat.mul_div_cancel' hdiv
    rw [hz, mul_zero] at hh
    exact hm0 hh.symm
  have hh := s0Part_split q d (m / d) (Nat.one_le_iff_ne_zero.mp hd) hquot0 hsup hcop
  rw [Nat.mul_div_cancel' hdiv] at hh
  exact hh.symm

lemma series_supported (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} =>
      (Real.sqrt (d.val : ℝ))⁻¹) ∧
    (∑' d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q},
      (Real.sqrt (d.val : ℝ))⁻¹) =
      ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have heq : Nat.factoredNumbers q.primeFactors =
      {d : ℕ | 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} := by
    ext d
    exact factored_iff q d hq
  have hs := series q
  rw [heq] at hs
  exact hs

lemma finite_partial (q B : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
      (Real.sqrt (d : ℝ))⁻¹) ≤
      ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  classical
  let S := (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q)
  let P : ℕ → Prop := fun d => 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q
  have hS : ∀ d ∈ S, P d := by
    intro d hd
    have h := Finset.mem_filter.mp hd
    exact ⟨(Finset.mem_Icc.mp h.1).1, h.2⟩
  calc
    _ = ∑ d ∈ S.subtype P, (Real.sqrt (d.val : ℝ))⁻¹ :=
      (Finset.sum_subtype_of_mem (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) hS).symm
    _ ≤ ∑' d : {d : ℕ // P d}, (Real.sqrt (d.val : ℝ))⁻¹ :=
      Summable.sum_le_tsum (S.subtype P)
        (fun d _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (series_supported q hq).1
    _ = _ := (series_supported q hq).2

lemma euler_le_four (q : ℕ) :
    (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card := by
  calc
    _ ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have h := weight_prime_lt (Nat.prime_of_mem_primeFactors hp)
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)] at h
        change 0 ≤ 1 - weight p
        linarith
      · intro p hp
        exact factor_le_four (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

lemma four_le_square (q : ℕ) (hq : 1 ≤ q) :
    (4 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ (2 : ℕ) := by
  calc
    _ = ∏ _p ∈ q.primeFactors, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ (2 : ℕ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        norm_num
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        nlinarith
    _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ (2 : ℕ) := Finset.prod_pow _ _ _
    _ ≤ (q : ℝ) ^ (2 : ℕ) := by
      have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
      have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      nlinarith

/-- The exact frozen, independently audited statement of n27. -/
theorem main : ArcsFold.ArcsMJ.S0Split := by
  intro q hq
  exact ⟨fun m hm => split_properties q m hm, (series_supported q hq).1,
    (series_supported q hq).2, fun B => finite_partial q B hq,
    euler_le_four q, four_le_square q hq⟩

end S0Gate843
end


-- 原模块 AuditMJ
section
/-!
Outside audit of MajArcs. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditMJ

theorem n24 : ArcsFold.ArcsMJ.ArcParam := ArcsFold.Gate840A.arcParam_holds
theorem n26 : ArcsFold.ArcsMJ.QMajIntegral := ArcsFold.Gate840Q.qMajIntegral_holds
theorem n27 : ArcsFold.ArcsMJ.S0Split := S0Gate843.main
theorem n28 : ArcsFold.ArcsMJ.CharExpand := Op844Char.charExpand
theorem n29 : ArcsFold.ArcsMJ.SigChar := Op844Sig.sigChar
theorem n30 : ArcsFold.ArcsMJ.AdmConj := Op844AdmC.admConj
theorem n31 : ArcsFold.ArcsMJ.AdmSupport := Op844AdmS.admSupport
theorem n32 : ArcsFold.ArcsMJ.KernelSum := FrozenKernel841.kernelSum
theorem n34 : ArcsFold.ArcsMJ.ArcPoint := ArcPointGate839.ArcPoint.arcPoint
theorem n36 : ArcsFold.ArcsMJ.MajAssembly := MajFoldAssembly847.majAssembly
theorem n12 : ArcsFold.ArcsMJ.Maj := MajFoldRoot845.root_of n24 n26 n27 n28 n29 n30 n31 n32 n34 n36
theorem n16 : ArcsFold.MajFoldPins.Pins := ArcsFold.MajFoldPinsProof834.pins
theorem n37 : ArcsFold.ArcsMJ.ArcsNonEmpty := ArcsFold.Gate840N.arcsNonEmpty_holds

end AuditMJ
end
