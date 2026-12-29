module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 2500000

/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Hughes v1.0.0，Apache-2.0，许可全文见 LICENSE。
本地改动为按依赖顺序合并并分节隔离作用域，仅保留 roughA 所需的审计节点。
Lean 4.36.0 兼容改动包括显式限定 ArithmeticFunction 引理、更新旧名称和精简冗余战术。
-/

-- 原模块 MsPlan
section SourceMsPlan
/-!
# Mellin: required intermediates and the decomposition of `Mellin` (the paper lines 857-879)

Statements only. Imports the top-level audit's frozen `MsTargets` (which imports `MsDefs`, namespace `ArcsMS`;
on the graph `MsDefs.lean` is n6 and `MsTargets.lean` is the file of n7 `Mstt`, n9 `Mellin`, n10 `MuKF`).
Closed `Prop` definitions only: no proofs, and no definition of a new object. Two of the `Prop`s,
`ScaleBody` and `ShortBody`, are bodies in the sense of `MsttBody`: named conclusions that the steps
pass between them. They are not nodes and are not meant to be proved alone.

Required intermediates of `Mstt` (no other internal step of `Mstt` or `MuKF` is frozen here):
* `PrimRed` (line 857, rearranged): `SWIK → MuPNT → ...`, sums of `μ χ` for every `χ` of modulus
 `q ≤ (log x)^A`.
* `LRight` (line 859): `|L(σ + iτ, χ)| ≤ 5 log(q (|τ| + 2))` for `σ ≥ 1`, `|τ| ≥ 1`; no input.
* `InvL` (line 861): `KhaleZF → FordHurwitz → ...`, `L ≠ 0` and `|1/L| ≤ C (log X)^{C1}` on
 `σ ≥ 1 - δ/4`, `11 ≤ |τ| ≤ 2X`.

The decomposition of `Mellin := MsttBody → MellinBody` (line 878; `L = log x`, `Z = exp(L^{1-κ})`):
* `Scale : MsttBody → ScaleBody`: lem:mstt at `X = H^{R1}`, `α = 1/R1`, `t ↦ -t`, with the range checks.
* `PartSum : ScaleBody → ShortBody`: partial summation in `ℓ^{1/2}`.
* `SmoothHarm`: `∑_{a ≤ D^{1/2}, P^+(a) ≤ Z} 1/a ≤ 2 L`.
* `Factor`: `μ R_Z = 1_{P^+(·) ≤ Z} * μ`.
* `Rankin`: `∑_{a > D^{1/2}, P^+(a) ≤ Z} 1/a ≤ C L exp(-c L^κ)`.
* `Assembly : ShortBody → SmoothHarm → Factor → Rankin → MellinBody`.
* `MellinPlan`: the conjunction of the six; `MellinPlan → Mellin` is modus ponens.
-/

namespace ArcsMSPlan

open ArcsMS Complex Finset

/-! ## Required intermediates of `Mstt` -/

/-- **PrimRed** (line 857, rearranged). From `SWIK` and `MuPNT`: for every `A > 0` one constant `C` with
`|∑_{n ≤ x} μ(n) χ(n)| ≤ C x (log x)^{-A}` for every real `x ≥ 2`, every modulus `1 ≤ q ≤ (log x)^A`
and every Dirichlet character `χ` mod `q`, primitive or not. (Line 857: `μχ = (μχ^*) * h` with
`h(m) = χ^*(m) 1_{m ∣ q^∞}`; conductor `1` is `MuPNT`, conductor `≥ 3` is `SWIK`, conductor `2` does not
occur.) One `A` serves as modulus exponent and as saving; this is equivalent to separate exponents.
At best: the range `|t| ≤ T_1` of lem:mstt, after partial summation in `ℓ^{-it}`. -/
def PrimRed : Prop :=
  SWIK → MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        C * x * Real.log x ^ (-A)

/-- **LRight** (line 859). No input. For every `q ≥ 1` (`NeZero q`), every `χ` mod `q`, every `σ ≥ 1` and
every `|τ| ≥ 1`: `|L(σ + iτ, χ)| ≤ 5 log(q (|τ| + 2))`.
`DirichletCharacter.LFunction χ` is Mathlib's continuation `q^{-s} ∑_j χ(j) ζ(s, j/q)` (`ZMod.LFunction`).
It equals the Dirichlet series for `σ > 1` (`LFunction_eq_LSeries`) and is differentiable at every
`s ≠ 1`, and everywhere when `χ ≠ 1` (`differentiableAt_LFunction`). So at `σ = 1`, `τ ≠ 0` it is the
analytic continuation, the limit from `σ > 1`. Only the principal character `χ = 1` has a pole, at
`s = 1`, where Mathlib's value is junk; `|τ| ≥ 1` excludes it. The constant: line 859's partial summation
with `N = q(|τ| + 2)` gives `|L| ≤ log N + 7/2` for `σ > 1`, and `log N ≥ log 3`.
At best: the bound for `L` on `σ ≥ 1`, used in `InvL` (and in a Perron step). -/
def LRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ τ : ℝ), 1 ≤ σ → 1 ≤ |τ| →
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      5 * Real.log ((q : ℝ) * (|τ| + 2))

/-- **InvL** (line 861). From `KhaleZF` and `FordHurwitz`: for every `A > 0` constants `C1, C, X0` such
that for every `X ≥ X0`, every `q ≥ 1` (`NeZero q`) with `q ≤ (log X)^A`, every `χ` mod `q`, with
`δ = 1/(10.5 log(q + 2) + 61.5 (log 3X)^{2/3} (log log 3X)^{1/3})` exactly as at line 859, and every
`w = σ + iτ` with `σ ≥ 1 - δ/4` and `11 ≤ |τ| ≤ 2X`: `L(w, χ) ≠ 0` and `|1/L(w, χ)| ≤ C (log X)^{C1}`.
This is the paper's region, with no upper bound on `σ`: for `σ ≥ 1 + δ/4` the Euler product gives
`|1/L| ≤ ζ(σ) ≤ 1 + 4/δ`. `L(w, χ) ≠ 0` is stated because Lean's `0⁻¹ = 0` would make the bound alone
true at a zero. The paper's `C1` is absolute; here it may depend on `A`, which is all lem:mstt uses
(`T_1 = 𝓛^{A + C1 + 2}` with `A` fixed). At best: the bound for `1/L` on the contour of the Perron step,
range `T_1 < |t| ≤ X` of lem:mstt (lines 863-867). -/
def InvL : Prop :=
  KhaleZF → FordHurwitz → ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ δ : ℝ, δ = 1 / (10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
        Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) →
    ∀ σ τ : ℝ, 1 - δ / 4 ≤ σ → 11 ≤ |τ| → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ C1

/-! ## Bodies passed between the steps of `Mellin` (not nodes) -/

/-- Body. Line 878: the sums of lem:mstt at the scale `H` of lem:mellin, in terms of `x`. For `δ, B, C,
A > 0` there are `K, x0` such that for `x ≥ x0`, `x^{δ/2} ≤ H ≤ 2x`, `1 ≤ q ≤ (log x)^B`, every `χ` mod `q`,
`|t| ≤ x^C` and reals `a, b` with `H ≤ a`, `b ≤ 2H`:
`|∑_{a ≤ ℓ ≤ b} μ(ℓ) χ(ℓ) ℓ^{-(1/2 + i(-t))}| ≤ K H^{1/2} (log x)^{-A}`. -/
def ScaleBody : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ H : ℝ, x ^ (δ / 2) ≤ H → H ≤ 2 * x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C → ∀ a b : ℝ, H ≤ a → b ≤ 2 * H →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
          (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ≤
        K * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A)

/-- Body. Line 878: the short sums `∑_{ℓ ∈ I'} μ(ℓ) χ(ℓ) ℓ^{it} ≪ H L^{-A}` for every interval
`I' ⊂ [H, 2H]` (the paper's `H L^{-A-1}` is the instance `A + 1`). For `δ, B, C, A > 0` there are `K, x0`
such that for `x ≥ x0`, `x^{δ/2} ≤ H ≤ 2x`, `1 ≤ q ≤ (log x)^B`, every `χ` mod `q`, `|t| ≤ x^C` and reals
`a, b` with `H ≤ a`, `b ≤ 2H`: `|∑_{a ≤ ℓ ≤ b} μ(ℓ) χ(ℓ) ℓ^{it}| ≤ K H (log x)^{-A}`. -/
def ShortBody : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ H : ℝ, x ^ (δ / 2) ≤ H → H ≤ 2 * x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C → ∀ a b : ℝ, H ≤ a → b ≤ 2 * H →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
          (l : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * H * Real.log x ^ (-A)

/-! ## Steps of `Mellin` (line 878) -/

/-- **Scale** (line 878, "Lemma mstt with `X = H^{R1}`, `α = 1/R1` and `t` replaced by `-t` covers
`|t| ≤ x^C`, and `log X ≍ L`"). With `R1 > max(1, 2(C+1)/δ)`: `α = 1/R1 ≤ 1`, `X^α = H`,
`log X = R1 log H ≥ (C+1) L`, so `X ≥ x^{C+1} ≥ |t|`, `q ≤ L^B ≤ (log X)^{A'}` and
`(log X)^{-A'} ≤ L^{-A}` for `A' = max(A, B)`. At best: one of the six conjuncts of `MellinPlan`. -/
def Scale : Prop := MsttBody → ScaleBody

/-- **PartSum** (line 878, "Partial summation in `ℓ^{1/2}` alone gives ..."): Abel summation against
`ℓ^{1/2} ≤ (2H)^{1/2}`, with `ScaleBody` applied to every initial segment `[a, u]`, `u ≤ b`.
At best: one of the six conjuncts of `MellinPlan`. -/
def PartSum : Prop := ScaleBody → ShortBody

/-- **SmoothHarm** (line 878, "`∑_{P^+(a) ≤ Z} 1/a ≪ L`", used only for `a ≤ D^{1/2}`). For every real
`Z`, every `x ≥ 3` and every `D ≤ 2x`: `∑_{1 ≤ a ≤ D^{1/2}, P^+(a) ≤ Z} 1/a ≤ 2 log x`, where
`P^+(a) ≤ Z` means every prime factor of `a` is at most `Z` (`a = 1` qualifies). The smoothness is not
needed: `1 + log √(2x) ≤ 2 log x` for `x ≥ 3`. At best: one of the six conjuncts of `MellinPlan`. -/
def SmoothHarm : Prop :=
  ∀ Z x D : ℝ, 3 ≤ x → D ≤ 2 * x →
    ∑ a ∈ (Icc 1 ⌊Real.sqrt D⌋₊).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z),
      (1 / ((a : ℕ) : ℝ)) ≤ 2 * Real.log x

/-- **Factor** (line 878, "`μ R_Z = μ * 1_{P^+(·) ≤ Z}`, as one checks on prime powers"), for every real
`Z` and every `n : ℕ`, written with Mathlib's Dirichlet convolution unfolded
(`ArithmeticFunction.mul_apply`: `(f * g) n = ∑_{(a, k) ∈ n.divisorsAntidiagonal} f a * g k`): the left
side is `(ArithmeticFunction.pmul μ R_Z) n`, the right side is `(s_Z * μ) n` with
`s_Z(a) = 1_{P^+(a) ≤ Z}` (every prime factor of `a` at most `Z`). The smooth factor `a` comes first, as in
the paper's next sentence. At `n = 0` both sides are `0`.
At best: one of the six conjuncts of `MellinPlan`. -/
def Factor : Prop :=
  ∀ (Z : ℝ) (n : ℕ), ((ArithmeticFunction.moebius n : ℤ) : ℝ) * RZ Z n =
    ∑ ak ∈ n.divisorsAntidiagonal,
      (if ∀ p ∈ ak.1.primeFactors, (p : ℝ) ≤ Z then (1 : ℝ) else 0) *
        ((ArithmeticFunction.moebius ak.2 : ℤ) : ℝ)

/-- **Rankin** (line 878, "Rankin's trick with exponent `1/log Z`"). For `0 < κ < 1` and `δ > 0` there are
`C`, `c > 0` and `x0` such that for every `x ≥ x0`, every `D ≥ x^δ` and every `N`:
`∑_{a ≤ N, a > D^{1/2}, P^+(a) ≤ Z} 1/a ≤ C (log x) exp(-c (log x)^κ)` with `Z = exp((log x)^{1-κ})`.
Partial sums for every `N` stand for the full sum, so the statement does not rest on summability.
(The exponent `1/log Z` gives `c = δ/2` with Mertens' product; any `c > 0` suffices here.)
At best: one of the six conjuncts of `MellinPlan`. -/
def Rankin : Prop :=
  ∀ κ δ : ℝ, 0 < κ → κ < 1 → 0 < δ → ∃ C c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ D : ℝ, x ^ δ ≤ D → ∀ N : ℕ,
      ∑ a ∈ (Icc 1 N).filter (fun a : ℕ => Real.sqrt D < (a : ℝ) ∧
          ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ))),
        (1 / ((a : ℕ) : ℝ)) ≤ C * Real.log x * Real.exp (-(c * Real.log x ^ κ))

/-- **Assembly** (line 878, the rest): by `Factor` the sum of lem:mellin is
`∑_{P^+(a) ≤ Z} χ(a) a^{it} ∑_{a₀/a ≤ k ≤ b₀/a} μ(k) χ(k) k^{it}`; for `a ≤ D^{1/2}` apply `ShortBody`
(with `A + 1`) at `H = D/a ∈ [x^{δ/2}, 2x]` and sum with `SmoothHarm`; for `D^{1/2} < a ≤ 2D` bound the
inner sum by `D/a + 1 ≤ 3D/a` and sum with `Rankin`. At best: one of the six conjuncts of
`MellinPlan`. -/
def Assembly : Prop := ShortBody → SmoothHarm → Factor → Rankin → MellinBody

/-- **MellinPlan** (lines 870-879): the conjunction of the six steps. Closed last, from the six nodes by
`pg lean --uses`; then `Mellin` follows from it by modus ponens:
`fun hP hM => hP.2.2.2.2.2 (hP.2.1 (hP.1 hM)) hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1`.
At best: closes the target `Mellin` (one of three in the metric). -/
def MellinPlan : Prop := Scale ∧ PartSum ∧ SmoothHarm ∧ Factor ∧ Rankin ∧ Assembly

end ArcsMSPlan
end SourceMsPlan


-- 原模块 MsCore
section SourceMsCore
/-!
# Mellin: shared definitions of the analytic-core chain (the paper lines 857-867)

Definitions only, plus one pin `Prop` (`CorePins`). No proofs. Imports the frozen `MsPlan` (n24-n28), hence
`MsTargets` (n7 `Mstt`, n9 `Mellin`, n10 `MuKF`) and `MsDefs` (n6). Nothing from those files is redefined.
These are the objects of route n43, unchanged, plus `Hq`.

* `wt h x`: the cutoff `w_h(x)` (`1` on `(0,1]`, linear down to `0` on `[1, 1+h]`, `0` after, `0` for `x ≤ 0`).
* `ker h s = ((1+h)^{s+1} - 1)/(h s (s+1))`: the Mellin transform of `w_h`.
* `mc χ t n = μ(n) χ(n) n^{-it}`; `pre χ t y = ∑_{1 ≤ n ≤ y} mc χ t n` (the paper's `M_t(y)`);
 `smo χ t h y = ∑_{1 ≤ n ≤ (1+h)y} mc χ t n w_h(n/y)`.
* `invL χ t s = L(s + it, χ)⁻¹` (Mstt); `invZ = ζ⁻¹` updated to `0` at `s = 1` (MuKF).
* `FG G h y s = G(s) y^s W_h(s)`; `vertG` (vertical side), `horizG` (bottom minus top horizontal sides).
* `dlt q X`: `δ` of line 859, exactly the expression in frozen `ArcsMSPlan.InvL`.
* `hp`, `Tp`, `T1p`, `alp`, `sig1`: the parameters `h = L^{-A}`, `T = L^{2A+C1+1}`, `T_1 = L^{2A+C1+2}`,
 `α = 1 + 1/log y`, `σ₁ = 1 - δ/4`, with `L = log X`.
* `err`: the total error of the smoothed Perron step.
* `InvLAt A C1 C X0`: the bound package that frozen `InvL` gives for one `A`.
* `Hq q X = log(q+2) + log(3X)`: the envelope parameter `H` of the InvL proof (n35).
-/

namespace ArcsMSCore

open ArcsMS Complex Finset

/-- The cutoff `w_h`. -/
noncomputable def wt (h x : ℝ) : ℝ :=
  if 0 < x then (max (1 + h - x) 0 - max (1 - x) 0) / h else 0

/-- `W_h(s) = ((1+h)^{s+1} - 1)/(h s (s+1))`. -/
noncomputable def ker (h : ℝ) (s : ℂ) : ℂ :=
  (((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) / ((h : ℂ) * s * (s + 1))

/-- `μ(n) χ(n) n^{-it}`. -/
noncomputable def mc {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n * (n : ℂ) ^ (-((t : ℂ) * I))

/-- The paper's `M_t(y) = ∑_{1 ≤ n ≤ y} μ(n) χ(n) n^{-it}`. -/
noncomputable def pre {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, mc χ t n

/-- The smoothed sum `∑_{1 ≤ n ≤ (1+h) y} μ(n) χ(n) n^{-it} w_h(n/y)`. -/
noncomputable def smo {q : ℕ} (χ : DirichletCharacter ℂ q) (t h y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊(1 + h) * y⌋₊, mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)

/-- Mstt's reciprocal: `s ↦ L(s + it, χ)⁻¹`. -/
noncomputable def invL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunction χ (s + (t : ℂ) * I))⁻¹

/-- MuKF's reciprocal: `ζ⁻¹` with the value `0` at `s = 1` (the holomorphic one). -/
noncomputable def invZ (s : ℂ) : ℂ :=
  Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 s

/-- The integrand `G(s) y^s W_h(s)`. -/
noncomputable def FG (G : ℂ → ℂ) (h y : ℝ) (s : ℂ) : ℂ := G s * (y : ℂ) ^ s * ker h s

/-- The vertical side `∫_{-T}^{T} FG(σ + iv) dv`. -/
noncomputable def vertG (G : ℂ → ℂ) (σ h y T : ℝ) : ℂ :=
  ∫ v in -T..T, FG G h y ((σ : ℂ) + (v : ℂ) * I)

/-- The horizontal sides (bottom minus top), in the form of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners `σ₁ - iT`, `α + iT`. -/
noncomputable def horizG (G : ℂ → ℂ) (σ₁ α h y T : ℝ) : ℂ :=
  (∫ x in σ₁..α, FG G h y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
    ∫ x in σ₁..α, FG G h y ((x : ℂ) + (T : ℂ) * I)

/-- `δ` of line 859, exactly the expression in frozen `ArcsMSPlan.InvL`. -/
noncomputable def dlt (q : ℕ) (X : ℝ) : ℝ :=
  1 / (10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
    Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ))

/-- `h = L^{-A}`. -/
noncomputable def hp (A X : ℝ) : ℝ := Real.log X ^ (-A)
/-- `T = L^{2A + C1 + 1}` (raised from the paper's `L^{A + C1 + 1}`; see the budget in n38/n43). -/
noncomputable def Tp (A C1 X : ℝ) : ℝ := Real.log X ^ (2 * A + C1 + 1)
/-- `T_1 = L^{2A + C1 + 2}`. -/
noncomputable def T1p (A C1 X : ℝ) : ℝ := Real.log X ^ (2 * A + C1 + 2)
/-- `α = 1 + 1/log y`. -/
noncomputable def alp (y : ℝ) : ℝ := 1 + 1 / Real.log y
/-- `σ₁ = 1 - δ/4`. -/
noncomputable def sig1 (q : ℕ) (X : ℝ) : ℝ := 1 - dlt q X / 4

/-- The total error: smoothing, truncation, left side, horizontal sides. -/
noncomputable def err (h T α σ₁ B y : ℝ) : ℝ :=
  (h * y + 1) + 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) +
    1 / (2 * Real.pi) * (16 * Real.pi * B * y ^ σ₁ / h +
      32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2)))

/-- The bound package delivered by frozen `InvL` (n26) for one `A`, with explicit constants. -/
def InvLAt (A C1 C X0 : ℝ) : Prop :=
  ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ σ τ : ℝ, 1 - dlt q X / 4 ≤ σ → 11 ≤ |τ| → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ C1

/-- `H = log(q+2) + log(3X)`, the envelope parameter of the InvL proof (n35). -/
noncomputable def Hq (q : ℕ) (X : ℝ) : ℝ := Real.log ((q : ℝ) + 2) + Real.log (3 * X)

/-- Pins for the definitions above: values of `wt` on each piece, of `ker` at `h = 1, s = 1`, of `Tp` at
`X = e`, of `invZ` at `1`, the empty and the one-term `pre`, and `Hq` at `q = 1, X = 1`. -/
def CorePins : Prop :=
  wt 1 (1 / 2) = 1 ∧ wt 1 (3 / 2) = 1 / 2 ∧ wt 1 3 = 0 ∧ wt 1 0 = 0 ∧ wt 2 (-1) = 0 ∧
  ker 1 1 = 3 / 2 ∧ Tp 1 0 (Real.exp 1) = 1 ∧ hp 2 (Real.exp 1) = 1 ∧ invZ 1 = 0 ∧
  (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ), pre χ t (1 / 2) = 0) ∧
  (∀ (χ : DirichletCharacter ℂ 1) (t : ℝ), pre χ t 1 = 1) ∧
  Hq 1 1 = 2 * Real.log 3

end ArcsMSCore
end SourceMsCore


-- 原模块 MsInvLParts
section SourceMsInvLParts
/-!
# Mellin: frozen decomposition of InvL n26 (the paper lines 859-861)

Closed `Prop` definitions only, no proofs. Imports the frozen `MsCore` (namespace `ArcsMSCore`: `dlt`, `Hq`), hence
`MsPlan` (where `InvL` is frozen), `MsTargets`, `MsDefs`. Each `Prop` is one node. The route is the
verified written proof n35, sections 3-8:

* `ZeroFreeKF` (line 859, "By [Khale] ... L(w,χ) ≠ 0 for σ ≥ 1 - δ, 10 ≤ |τ| ≤ 3X; for q ≤ 2 apply it to the principal
 character modulo 3"): n35 section 5.
* `UpperL` (line 859, "In this region L(w,χ) ≪ 𝓛^2", via LRight n25 for σ ≥ 1, FordHurwitz with conjugation n39 for
 σ ≤ 1): n35 (12), `|L| ≤ 400 H`.
* `FarRight` (line 861, "the Euler product for σ ≥ 1 + δ/4", and the centre bound): n35 (3).
* `BCcentre` (line 861, "By the Borel-Carathéodory theorem"): Mathlib's `Complex.borelCaratheodory_zero` moved to a
 general centre `c`.
* `LogBranch` (line 861, "log L(w,χ) is analytic on the disc"): a holomorphic logarithm on a disc where `f ≠ 0`.
* `DiscInv`: the disc step of line 861 for a general `f` (n35 sections 6-7, with `M + 1` in place of `M` in
 Borel-Carathéodory, hence the factor `8 ≥ e^2`). Meant to be proved from `LogBranch` and `BCcentre`.
* `ParamsInvL`: the arithmetic of `δ`, `H`, `U = 400 H`, `Z = 1 + 4/δ` (n35 (4), (19)).
* `InvLAssembly`: `ZeroFreeKF → UpperL → FarRight → DiscInv → ParamsInvL → InvL` (the case split `σ ≥ 1 + δ/4` /
 `σ < 1 + δ/4`, the disc `|w - w0| < 5δ/4` with `w0 = 1 + δ/4 + iτ`, `R = δ`, and `|w - w0| ≤ δ/2`).

`InvL` (n26) then follows from the six pieces `ZeroFreeKF`, `UpperL`, `FarRight`, `DiscInv`, `ParamsInvL`,
`InvLAssembly` by modus ponens (`Roots731.lean`).
-/

namespace ArcsMSInvL

open ArcsMS ArcsMSCore Complex

/-- **ZeroFreeKF** (line 859). From `KhaleZF`: for every `X`, every `q ≥ 1`, every `χ` mod `q` and every `s` with
`Re s ≥ 1 - δ` (`δ = dlt q X`) and `10 ≤ |Im s| ≤ 3X`: `L(s, χ) ≠ 0`. For `q ≥ 3` this is `KhaleZF` at height
`Im s` (its denominator is at most `1/δ`); for `q ≤ 2` it is `KhaleZF` for the principal character mod 3 and
`L(s, χ₀ mod 3) = (1 - 3^{-s}) ζ(s)`, `L(s, χ mod 2) = (1 - 2^{-s}) ζ(s)`, `L(s, χ mod 1) = ζ(s)`. -/
def ZeroFreeKF : Prop :=
  KhaleZF → ∀ (X : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 - dlt q X ≤ s.re → 10 ≤ |s.im| → |s.im| ≤ 3 * X →
      DirichletCharacter.LFunction χ s ≠ 0

/-- **UpperL** (line 859). From `FordHurwitz`: for every `X ≥ 8`, every `q ≥ 1`, every `χ` mod `q` and every `s` with
`Re s ≥ 1 - δ` and `10 ≤ |Im s| ≤ 3X`: `|L(s, χ)| ≤ 400 (log(q+2) + log 3X)`. For `Re s ≥ 1` this is `LRight` (n25);
for `Re s ≤ 1` it is `L = q^{-s} ∑_j χ(j) ζ(s, j/q)` with `FordHurwitz` (conjugated for `Im s < 0`, n39). -/
def UpperL : Prop :=
  FordHurwitz → ∀ X : ℝ, 8 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 - dlt q X ≤ s.re → 10 ≤ |s.im| → |s.im| ≤ 3 * X →
      ‖DirichletCharacter.LFunction χ s‖ ≤ 400 * Hq q X

/-- **FarRight** (line 861). No input. For every `q ≥ 1`, every `χ` mod `q` and every `s` with `Re s > 1`:
`L(s, χ) ≠ 0` and `|1/L(s, χ)| ≤ 1 + 1/(Re s - 1)` (the series of `μχ` is dominated by `ζ(Re s)`). -/
def FarRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    DirichletCharacter.LFunction χ s ≠ 0 ∧
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)

/-- **BCcentre** (line 861). Borel-Carathéodory at a general centre `c` (Mathlib's `Complex.borelCaratheodory_zero`
is at `0`): `f` holomorphic on the open disc `|z - c| < R`, `Re f ≤ M` there with `M > 0`, `f c = 0` give
`|f z| ≤ 2 M |z - c| / (R - |z - c|)` on that disc. -/
def BCcentre : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → 0 < M →
    DifferentiableOn ℂ f (Metric.ball c R) → (∀ z ∈ Metric.ball c R, (f z).re ≤ M) → f c = 0 →
    ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖)

/-- **LogBranch** (line 861). A holomorphic logarithm on an open disc where `f` is holomorphic and does not
vanish: `g` holomorphic there with `exp ∘ g = f` there (a primitive of `f'/f`, Mathlib's
`DifferentiableOn.isExactOn_ball`, normalized at the centre). -/
def LogBranch : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (Metric.ball c R) →
    (∀ z ∈ Metric.ball c R, f z ≠ 0) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z

/-- **DiscInv** (line 861, n35 sections 6-7, for a general `f`). If `f` is holomorphic and non-zero on the open disc
`|z - c| < R'` with `0 < R < R'`, `|f| ≤ U` on the closed disc `|z - c| ≤ R`, and `|1/f(c)| ≤ Z`, then
`|1/f(z)| ≤ 8 U^2 Z^3` for `|z - c| ≤ R/2`. (Borel-Carathéodory for `g - g(c)`, `exp g = f`, with
`M = log U - log|f(c)| + 1`, radius `R` and `|z - c| ≤ R/2`, gives `|1/f(z)| ≤ e^2 U^2 |f(c)|^{-3}`.) -/
def DiscInv : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R R' U Z : ℝ), 0 < R → R < R' →
    DifferentiableOn ℂ f (Metric.ball c R') → (∀ z ∈ Metric.ball c R', f z ≠ 0) →
    (∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ U) → ‖(f c)⁻¹‖ ≤ Z →
    ∀ z ∈ Metric.closedBall c (R / 2), ‖(f z)⁻¹‖ ≤ 8 * U ^ 2 * Z ^ 3

/-- **ParamsInvL** (n35 (4), (19)). For every `A > 0` there are `C1, C` and `X0 ≥ 8` such that for `X ≥ X0` and
`1 ≤ q ≤ (log X)^A`, with `δ = dlt q X` and `H = Hq q X`: `0 < δ ≤ 1/10`, `8 (400 H)^2 (1 + 4/δ)^3 ≤ C (log X)^{C1}`
and `1 + 4/δ ≤ C (log X)^{C1}`. (n35: `1/δ ≤ (123/2) H`, `1 + 4/δ ≤ 247 H`, `H ≤ (A+3) log X`; `C1 = 5`.) -/
def ParamsInvL : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C1 C X0 : ℝ, 8 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log X ^ A →
      0 < dlt q X ∧ dlt q X ≤ 1 / 10 ∧
      8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤ C * Real.log X ^ C1 ∧
      1 + 4 / dlt q X ≤ C * Real.log X ^ C1

/-- **InvLAssembly** (line 861). The pieces give frozen `InvL` (n26). For `σ ≥ 1 + δ/4`: `FarRight`. For
`1 - δ/4 ≤ σ < 1 + δ/4`: `DiscInv` with `f = L(·, χ)`, `c = 1 + δ/4 + iτ`, `R = δ`, `R' = 5δ/4`, `U = 400 H`,
`Z = 1 + 4/δ`; the disc `|w - c| < 5δ/4` lies in `Re w > 1 - δ`, `10 < |Im w| < 3X` (`ZeroFreeKF`, and Mathlib's
`differentiableAt_LFunction` off `w = 1`), the closed disc of radius `δ` in the region of `UpperL`, the centre
bound is `FarRight` at `Re c = 1 + δ/4`, and `|σ + iτ - c| ≤ δ/2`. -/
def InvLAssembly : Prop :=
  ZeroFreeKF → UpperL → FarRight → DiscInv → ParamsInvL → ArcsMSPlan.InvL

end ArcsMSInvL
end SourceMsInvLParts


-- 原模块 Assembly741
section SourceAssembly741
namespace Assembly741
open ArcsMS ArcsMSCore ArcsMSInvL Complex

theorem assembly : InvLAssembly := by
  intro hZF hUL hFR hDI hP hK hF A hA
  obtain ⟨C1, C, X0, hX08, hP⟩ := hP A hA
  refine ⟨C1, C, X0, ?_⟩
  intro X hX q hq0 χ hq δ hδ σ τ hσ hτlo hτhi
  change δ = dlt q X at hδ
  subst δ
  have hX8 : 8 ≤ X := le_trans hX08 hX
  obtain ⟨hdpos, hdsmall, hbig, hsmall⟩ := hP X hX q NeZero.one_le hq
  let c : ℂ := ((1 + dlt q X / 4 : ℝ) : ℂ) + (τ : ℂ) * I
  let w : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hcre : c.re = 1 + dlt q X / 4 := by simp [c]
  have hcim : c.im = τ := by simp [c]
  have hwre : w.re = σ := by simp [w]
  have hwim : w.im = τ := by simp [w]
  have hrecip : ∀ v : ℝ, 1 + dlt q X / 4 ≤ v →
      1 / (v - 1) ≤ 4 / dlt q X := by
    intro v hv
    have hp : 0 < dlt q X / 4 := by positivity
    calc
      1 / (v - 1) ≤ 1 / (dlt q X / 4) :=
        one_div_le_one_div_of_le hp (by linarith)
      _ = 4 / dlt q X := by ring
  by_cases hright : 1 + dlt q X / 4 ≤ σ
  · have hs : 1 < w.re := by rw [hwre]; linarith
    obtain ⟨hne, hb⟩ := hFR q χ w hs
    refine ⟨hne, le_trans hb ?_⟩
    exact le_trans (by rw [hwre]; linarith [hrecip σ hright]) hsmall
  · have hgeo : ∀ z : ℂ, ‖z - c‖ ≤ 5 * dlt q X / 4 →
        1 - dlt q X ≤ z.re ∧ 10 ≤ |z.im| ∧ |z.im| ≤ 3 * X := by
      intro z hz
      have hr : |z.re - (1 + dlt q X / 4)| ≤ 5 * dlt q X / 4 := by
        simpa only [sub_re, hcre] using (abs_re_le_norm (z - c)).trans hz
      have hi : |z.im - τ| ≤ 5 * dlt q X / 4 := by
        simpa only [sub_im, hcim] using (abs_im_le_norm (z - c)).trans hz
      have ha := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.im τ).trans hi)
      have hr' := abs_le.mp hr
      exact ⟨by linarith, by linarith, by linarith⟩
    have hgeoOpen : ∀ z ∈ Metric.ball c (5 * dlt q X / 4),
        1 - dlt q X ≤ z.re ∧ 10 ≤ |z.im| ∧ |z.im| ≤ 3 * X := by
      intro z hz
      exact hgeo z (le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz))
    have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ)
        (Metric.ball c (5 * dlt q X / 4)) := by
      intro z hz
      have hzi := (hgeoOpen z hz).2.1
      have hne : z ≠ 1 := by
        intro he
        subst z
        norm_num at hzi
      exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hne)).differentiableWithinAt
    have hnz : ∀ z ∈ Metric.ball c (5 * dlt q X / 4),
        DirichletCharacter.LFunction χ z ≠ 0 := by
      intro z hz
      obtain ⟨hr, hlo, hhi⟩ := hgeoOpen z hz
      exact hZF hK X q χ z hr hlo hhi
    have hupper : ∀ z ∈ Metric.closedBall c (dlt q X),
        ‖DirichletCharacter.LFunction χ z‖ ≤ 400 * Hq q X := by
      intro z hz
      have hn : ‖z - c‖ ≤ dlt q X := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
      obtain ⟨hr, hlo, hhi⟩ := hgeo z (by linarith)
      exact hUL hF X hX8 q χ z hr hlo hhi
    have hcenter : ‖(DirichletCharacter.LFunction χ c)⁻¹‖ ≤ 1 + 4 / dlt q X := by
      have hcr : 1 < c.re := by rw [hcre]; linarith
      have hb := (hFR q χ c hcr).2
      exact le_trans hb (by rw [hcre]; linarith [hrecip (1 + dlt q X / 4) le_rfl])
    have hmem : w ∈ Metric.closedBall c (dlt q X / 2) := by
      have he : w - c = ((σ - (1 + dlt q X / 4) : ℝ) : ℂ) := by
        dsimp [w, c]
        push_cast
        ring
      rw [Metric.mem_closedBall, dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> linarith
    have hbound := hDI (DirichletCharacter.LFunction χ) c (dlt q X)
      (5 * dlt q X / 4) (400 * Hq q X) (1 + 4 / dlt q X)
      hdpos (by linarith) hdiff hnz hupper hcenter w hmem
    have hne : DirichletCharacter.LFunction χ w ≠ 0 := by
      apply hZF hK X q χ w
      · rw [hwre]; linarith
      · rw [hwim]; linarith
      · rw [hwim]; linarith
    exact ⟨hne, hbound.trans hbig⟩

end Assembly741
end SourceAssembly741


-- 原模块 BCcentre737
section SourceBCcentre737
/-!
unit. Proof of the frozen `ArcsMSInvL.BCcentre` (node n69, the paper line 861):
Mathlib's `Complex.borelCaratheodory_zero` (centre `0`) moved to centre `c` by the translation
`w ↦ w + c`.
-/

namespace ArcsMSInvLBC737

open Complex Metric

theorem bcCentre : ArcsMSInvL.BCcentre := by
  intro f c R M hR hM hf hre hc z hz
  -- the translate `h w = f (w + c)` on the ball of centre `0`
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) R → w + c ∈ ball c R := by
    intro w hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    simpa [mem_ball, dist_eq_norm] using hw
  have hd : DifferentiableOn ℂ (fun w => f (w + c)) (ball (0 : ℂ) R) :=
    hf.comp (differentiableOn_id.add_const c) (fun w hw => hmem w hw)
  have hmaps : Set.MapsTo (fun w => f (w + c)) (ball (0 : ℂ) R) {w | w.re ≤ M} :=
    fun w hw => hre (w + c) (hmem w hw)
  have hz0 : z - c ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_eq_norm, sub_zero]
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have h0 : (fun w => f (w + c)) 0 = 0 := by simpa using hc
  have key := Complex.borelCaratheodory_zero hM hd hmaps hR hz0 h0
  simpa only [sub_add_cancel] using key

end ArcsMSInvLBC737
end SourceBCcentre737


-- 原模块 DiscInv737
section SourceDiscInv737
/-!
unit. Proof of the frozen `ArcsMSInvL.DiscInv` (node n64, the paper line 861, n35 sections 6-7)
from the frozen `ArcsMSInvL.LogBranch` (n67) and `ArcsMSInvL.BCcentre` (n69), which are hypotheses
here, in that order. `g` is a log branch of `f` on `ball c R'`, `a = Re g(c) = log |f c|`,
`M = log U - a + 1 > 0`. Borel-Carathéodory for `g - g c` on `ball c R` gives `|g z - g c| ≤ 2M`
for `|z - c| ≤ R/2`, so `Re g z ≥ 3a - 2 log U - 2` and
`|1/f z| = exp(-Re g z) ≤ e^2 U^2 exp(-a)^3 ≤ 8 U^2 Z^3`.
-/

namespace ArcsMSInvLDisc737

open Complex Metric

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

theorem discInv_of (hLB : ArcsMSInvL.LogBranch) (hBC : ArcsMSInvL.BCcentre) :
    ArcsMSInvL.DiscInv := by
  intro f c R R' U Z hR hRR' hf hne hU hZ z hz
  have hcR' : c ∈ ball c R' := mem_ball_self (hR.trans hRR')
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfc : f c ≠ 0 := hne c hcR'
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hUpos : 0 < U := hfcpos.trans_le (hU c hcR)
  obtain ⟨g, hg, hexp⟩ := hLB f c R' hf hne
  have hnorm : ∀ w ∈ ball c R', ‖f w‖ = Real.exp (g w).re := by
    intro w hw
    rw [← hexp w hw, Complex.norm_exp]
  have hball : ball c R ⊆ ball c R' := ball_subset_ball hRR'.le
  -- `Re g ≤ log U` on the closed disc of radius `R` (where it is inside `ball c R'`)
  have hreU : ∀ w ∈ ball c R, (g w).re ≤ Real.log U := by
    intro w hw
    have h1 : Real.exp (g w).re ≤ U := by
      rw [← hnorm w (hball hw)]
      exact hU w (ball_subset_closedBall hw)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  set a := (g c).re with ha_def
  have ha : Real.exp a = ‖f c‖ := (hnorm c hcR').symm
  have haU : a ≤ Real.log U := hreU c (mem_ball_self hR)
  set M := Real.log U - a + 1 with hM_def
  have hM : 0 < M := by linarith
  have hdiff : DifferentiableOn ℂ (fun w => g w - g c) (ball c R) :=
    (hg.mono hball).sub_const (g c)
  have hreM : ∀ w ∈ ball c R, ((fun w => g w - g c) w).re ≤ M := by
    intro w hw
    simp only [Complex.sub_re]
    linarith [hreU w hw]
  have hzR : z ∈ ball c R := closedBall_subset_ball (by linarith) hz
  have hBCz := hBC (fun w => g w - g c) c R M hR hM hdiff hreM (by simp) z hzR
  have hdz : ‖z - c‖ ≤ R / 2 := by
    rw [← dist_eq_norm]
    exact hz
  have hfac : 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ 2 * M := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (z - c)]
  have hgz : ‖g z - g c‖ ≤ 2 * M := hBCz.trans hfac
  have hre : a - 2 * M ≤ (g z).re := by
    have h1 := Complex.abs_re_le_norm (g z - g c)
    rw [Complex.sub_re] at h1
    have h2 := neg_abs_le ((g z).re - (g c).re)
    linarith
  have hfz : ‖(f z)⁻¹‖ = Real.exp (-(g z).re) := by
    rw [norm_inv, hnorm z (hball hzR), Real.exp_neg]
  have hZ' : Real.exp (-a) ≤ Z := by
    rw [Real.exp_neg, ha, ← norm_inv]
    exact hZ
  have hea : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  rw [hfz]
  calc Real.exp (-(g z).re) ≤ Real.exp (2 * M - a) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 2 * U ^ 2 * Real.exp (-a) ^ 3 := by
        have e1 : 2 * M - a = 2 + (((2 : ℕ) : ℝ) * Real.log U + ((3 : ℕ) : ℝ) * (-a)) := by
          rw [hM_def]; push_cast; ring
        rw [e1, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hUpos]
        ring
    _ ≤ 8 * U ^ 2 * Z ^ 3 := by
        have he2 := exp_two_le_eight
        gcongr

end ArcsMSInvLDisc737
end SourceDiscInv737


-- 原模块 MsChain
section SourceMsChain
/-!
# Mellin: frozen statements of the analytic-core chain of Mstt n7 and MuKF n10

Closed `Prop` definitions only, no proofs. Imports the frozen `MsCore` (shared definitions, namespace `ArcsMSCore`),
hence `MsPlan`, `MsTargets`, `MsDefs`. Each `Prop` below is one node of the graph. The bodies are those of
route n43 (`MsCore716.lean`), unchanged; `AgreeZ` is merged into `ExactMu` and `HoloInvZ` into
`ShiftMu`. Paper lines: the paper 857 (`SmallT`), 859-867 (the rest), at `q = 1`, `t = 0` for MuKF.

Composition (proved in `Roots731.lean`):
* `Mstt` (n7) from `InvL` (n26), `SmallT`, `CoreMC`, `PartSumHalf`, `MsttAssembly` (modus ponens).
* `MuKF` (n10) from `InvL` (n26), `BoxZeta`, `MuCore`, `MuAssembly`.
* `CoreMC` is meant to be proved from `SmoothErrMC`, `ExactMC`, `RightLineMC`, `TruncG`, `ShiftG`, `HoloInvL`,
 `LeftBoundG`, `HorizBoundG`, `ParamsMS`; `MuCore` from `SmoothErrMC`, `ExactMu`, `RightLineZ`, `TruncG`, `ShiftMu`,
 `LeftBoundG`, `HorizBoundG`, `SplitMu`, `ParamsMu`; `ExactMC` from `MellinW`, `KernelDom`.
-/

namespace ArcsMSChain

open ArcsMS ArcsMSCore Complex Finset

/-! ## The chain for Mstt (range `T_1 < |t| ≤ X`) -/

/-- **C1** (smoothing error). -/
def SmoothErrMC : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t h y : ℝ), 0 < h → 0 < y →
    ‖pre χ t y - smo χ t h y‖ ≤ h * y + 1

/-- **C2** (Mellin transform of the cutoff; = zetasum n35). -/
def MellinW : Prop :=
  ∀ (h : ℝ) (s : ℂ), 0 < h → 0 < s.re → HasMellin (fun x : ℝ => ((wt h x : ℝ) : ℂ)) s (ker h s)

/-- **C3** (kernel domination; = zetasum n36). -/
def KernelDom : Prop :=
  ∀ h σ t : ℝ, 0 < h → h ≤ 1 → 3 / 4 ≤ σ → σ ≤ 2 →
    ‖ker h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2))

/-- **C4** (exact smoothed Perron identity for `μ χ n^{-it}`; proved in n37 as `Probe716.exact_mc` from C2, C3). -/
def ExactMC : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t α h y : ℝ),
    1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
      smo χ t h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ v : ℝ, FG (invL χ t) h y ((α : ℂ) + (v : ℂ) * I)

/-- **C5a** (the reciprocal on the right line, for EVERY height: continuity and the absolute-series bound). -/
def RightLineMC : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t α : ℝ), 1 < α →
    Continuous (fun v : ℝ => invL χ t ((α : ℂ) + (v : ℂ) * I)) ∧
    ∀ v : ℝ, ‖invL χ t ((α : ℂ) + (v : ℂ) * I)‖ ≤ 1 + 1 / (α - 1)

/-- **C5** (truncation of the line integral at height `T`; generic `G`). -/
def TruncG : Prop :=
  ∀ (G : ℂ → ℂ) (α h y T M : ℝ), 3 / 4 ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 < T →
    Continuous (fun v : ℝ => G ((α : ℂ) + (v : ℂ) * I)) →
    (∀ v : ℝ, ‖G ((α : ℂ) + (v : ℂ) * I)‖ ≤ M) →
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ v : ℝ, FG G h y ((α : ℂ) + (v : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vertG G α h y T‖ ≤ 32 * M * y ^ α / (h * T)

/-- **C6** (Cauchy on the closed rectangle `[σ₁, α] × [-T, T]`; generic `G`). -/
def ShiftG : Prop :=
  ∀ (G : ℂ → ℂ) (σ₁ α h y T : ℝ), 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 ≤ T →
    DifferentiableOn ℂ G (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) →
      vertG G α h y T = vertG G σ₁ h y T + I * horizG G σ₁ α h y T

/-- **C6a** (holomorphy of Mstt's reciprocal where `L ≠ 0`; n37 `holo_rect`). -/
def HoloInvL : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (R : Set ℂ),
    (∀ s ∈ R, (s + (t : ℂ) * I ≠ 1 ∨ χ ≠ 1) ∧
      DirichletCharacter.LFunction χ (s + (t : ℂ) * I) ≠ 0) →
    DifferentiableOn ℂ (invL χ t) R

/-- **C7** (the shifted vertical side; generic `G`). -/
def LeftBoundG : Prop :=
  ∀ (G : ℂ → ℂ) (σ h y T B : ℝ), 3 / 4 ≤ σ → σ ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 ≤ T →
    (∀ v : ℝ, -T ≤ v → v ≤ T → ‖G ((σ : ℂ) + (v : ℂ) * I)‖ ≤ B) →
      ‖vertG G σ h y T‖ ≤ 16 * Real.pi * B * y ^ σ / h

/-- **C8** (the two horizontal sides; generic `G`). -/
def HorizBoundG : Prop :=
  ∀ (G : ℂ → ℂ) (σ₁ α h y T B : ℝ), 3 / 4 ≤ σ₁ → σ₁ ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 1 ≤ y →
    (∀ x : ℝ, σ₁ ≤ x → x ≤ α →
      ‖G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B ∧ ‖G ((x : ℂ) + (T : ℂ) * I)‖ ≤ B) →
      ‖horizG G σ₁ α h y T‖ ≤ 32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2))

/-- **C9** (parameters and the final arithmetic; `C1, C ≥ 0` after `invLAt_pos`). -/
def ParamsMS : Prop :=
  ∀ A α0 C1 C : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ C1 → 0 ≤ C →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 →
      3 ≤ X ∧ 2 ≤ X ^ α0 ∧ 1 ≤ y ∧ 0 < hp A X ∧ hp A X ≤ 1 ∧ 0 < Tp A C1 X ∧ Tp A C1 X ≤ X ∧
      Tp A C1 X + 11 ≤ T1p A C1 X ∧ 1 < alp y ∧ alp y ≤ 2 ∧ 3 / 4 ≤ sig1 q X ∧ sig1 q X < 1 ∧
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y ≤
        K * y * Real.log X ^ (-A)

/-- **C10** (the core: prefix bounds for `T_1 < |t| ≤ X`). `C1` is the bound parameter of the hypothesis
`InvLAt A C1 C X0` and is reused in the cutoff `T1p A C1 X`. -/
def CoreMC : Prop :=
  ∀ A α0 C1 C X0 : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ C1 → 0 ≤ C → InvLAt A C1 C X0 →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.log X ^ A → ∀ t : ℝ, T1p A C1 X < |t| → |t| ≤ X →
      ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 → ‖pre χ t y‖ ≤ K * y * Real.log X ^ (-A)

/-- **C11** (partial summation in `ℓ^{-1/2}`, closed integer interval `[⌈a⌉, ⌊b⌋]`). The left endpoint enters
through the prefix at `⌈a⌉ - 1 ≥ N - 1 ≥ N/2`; Abel's formula gives the factor `2√2 ≤ 3`. -/
def PartSumHalf : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t N K E : ℝ), 2 ≤ N → 0 ≤ K → 0 ≤ E →
    (∀ u : ℝ, N / 2 ≤ u → u ≤ 2 * N → ‖pre χ t u‖ ≤ K * u * E) →
    ∀ a b : ℝ, N ≤ a → b ≤ 2 * N →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
          (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 3 * K * N ^ (1 / 2 : ℝ) * E

/-- The line-857 half (outside unit; from `PrimRed` n24 by partial summation in `ℓ^{-it}`): prefix bounds
for `|t| ≤ (log X)^E`, for every fixed `E`. -/
def SmallT : Prop :=
  SWIK → MuPNT → ∀ A α0 E : ℝ, 0 < A → 0 < α0 → α0 ≤ 1 → 0 ≤ E →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ A → ∀ t : ℝ, |t| ≤ Real.log X ^ E →
      ∀ y : ℝ, X ^ α0 / 2 ≤ y → y ≤ 2 * X ^ α0 → ‖pre χ t y‖ ≤ K * y * Real.log X ^ (-A)

/-- **C12** (composition to Mstt): `E = 2A + max C1 0 + 2` in `SmallT` matches the cutoff of `CoreMC`. -/
def MsttAssembly : Prop :=
  ArcsMSPlan.InvL → SmallT → CoreMC → PartSumHalf → Mstt

/-! ## MuKF (`q = 1`, `t = 0`) -/

/-- **C4μ** (MuKF's exact identity with the updated reciprocal; from C4 and `AgreeZ`). -/
def ExactMu : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1) (α h y : ℝ), 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
    smo χ 0 h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, FG invZ h y ((α : ℂ) + (v : ℂ) * I)

/-- **C5μ** (right line for `invZ`). -/
def RightLineZ : Prop :=
  ∀ α : ℝ, 1 < α → Continuous (fun v : ℝ => invZ ((α : ℂ) + (v : ℂ) * I)) ∧
    ∀ v : ℝ, ‖invZ ((α : ℂ) + (v : ℂ) * I)‖ ≤ 1 + 1 / (α - 1)

/-- **C6μ** (MuKF's contour shift through `s = 1`; from C6 and C6μa). -/
def ShiftMu : Prop :=
  ∀ (σ₁ α h y T : ℝ), 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 ≤ T →
    (∀ s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T), s ≠ 1 → riemannZeta s ≠ 0) →
      vertG invZ α h y T = vertG invZ σ₁ h y T + I * horizG invZ σ₁ α h y T

/-- **BoxZeta**, exactly as proved in n40 (width `δ0 ∈ (0, 1/2]`, not shrunk), written with `invZ`. -/
def BoxZeta : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 2 ∧ ∃ C0 : ℝ, ∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 11 →
    (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0

/-- **SplitMu** (the height split on MuKF's rectangle): `BoxZeta` for `|Im s| ≤ 11`, `InvLAt` at `q = 1` for
`11 ≤ |Im s| ≤ T ≤ 2X`. Output: `ζ ≠ 0` off `1` on the whole rectangle, and the bound `max C0 (C L^{C1})`. -/
def SplitMu : Prop :=
  ∀ A C1 C X0 δ0 C0 : ℝ, InvLAt A C1 C X0 →
    (∀ s : ℂ, 1 - δ0 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 11 →
      (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ C0) →
    ∀ X : ℝ, X0 ≤ X → 1 ≤ Real.log X ^ A → ∀ σ₁ α T : ℝ, 1 - δ0 ≤ σ₁ → 1 - dlt 1 X / 4 ≤ σ₁ →
      σ₁ ≤ α → α ≤ 2 → 0 ≤ T → T ≤ 2 * X →
      ∀ s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T),
        (s ≠ 1 → riemannZeta s ≠ 0) ∧ ‖invZ s‖ ≤ max C0 (C * Real.log X ^ C1)

/-- **ParamsMu** (MuKF's parameters at `q = 1`, `y = X`; `B = max C0 (C L^{C1})`; `δ(X,1)/4 ≤ δ0`). -/
def ParamsMu : Prop :=
  ∀ A C1 C δ0 C0 : ℝ, 0 < A → 0 ≤ C1 → 0 ≤ C → 0 < δ0 → 0 ≤ C0 →
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X →
      3 ≤ X ∧ 1 ≤ Real.log X ^ A ∧ 0 < hp A X ∧ hp A X ≤ 1 ∧ 0 < Tp A C1 X ∧ Tp A C1 X ≤ X ∧
      1 < alp X ∧ alp X ≤ 2 ∧ 3 / 4 ≤ sig1 1 X ∧ 1 - δ0 ≤ sig1 1 X ∧ sig1 1 X < 1 ∧
      err (hp A X) (Tp A C1 X) (alp X) (sig1 1 X) (max C0 (C * Real.log X ^ C1)) X ≤
        K * X * Real.log X ^ (-A)

/-- **MuCore**: the eventual bound for `∑_{n ≤ x} μ(n)`, consumed by `MuAssembly` as `(K, X1)`. -/
def MuCore : Prop :=
  ∀ A C1 C X0 : ℝ, 0 < A → 0 ≤ C1 → 0 ≤ C → InvLAt A C1 C X0 → BoxZeta →
    ∃ K X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ K * x * Real.log x ^ (-A)

/-- **MuAssembly**: from the eventual complex bound `(K, X1)` to `MuPNT`'s form at `A` (trivial bound below `X1`,
`C = max K ((log X1)^A)`-type constant; cast of the real sum). -/
def MuAssembly : Prop :=
  ∀ A K X1 : ℝ, 0 < A →
    (∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ K * x * Real.log x ^ (-A)) →
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)

end ArcsMSChain
end SourceMsChain


-- 原模块 ExactMC748
section SourceExactMC748
/-!
# unit: ExactMC (n55, the paper line 863) through the gate, from MellinW (n53) and KernelDom (n54)

The exact smoothed Perron identity for `a_n = μ(n) χ(n) n^{-it}`:
`smo χ t h y = (1/2π) ∫_ℝ L(α + iv + it, χ)⁻¹ y^{α+iv} W_h(α+iv) dv` for `1 < α ≤ 2`, `0 < h ≤ 1`, `y > 0`.

The proof is the local probe n37 (`Probe716.exact_mc`), re-namespaced onto the frozen objects of
`MsCore` (`wt`, `ker`, `mc`, `smo`, `invL`, `FG`) and the frozen statements `MellinW`, `KernelDom` of `MsChain`.
Nothing of `MsDefs`, `MsPlan`, `MsCore`, `MsChain` is redefined. Steps: Mellin inversion of `w_h` on `Re s = a`
(`mellinInv_mellin_eq`, integrable by `KernelDom`), one term at a time; the interchange of `∑_n` and `∫_ℝ`
(`integral_tsum_of_summable_integral_norm`, dominated by `∑ n^{-a}` times `∫ |W_h|`); and
`LSeries (μ χ n^{-it}) s = L(s + it, χ)⁻¹` for `Re s > 1` (`DirichletCharacter.LSeries.mul_mu_eq_one`).
-/

open MeasureTheory Complex Filter Set
open scoped Topology

namespace ExactMC748

open ArcsMSCore ArcsMSChain

/-! ## Coefficients -/

lemma mc_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖mc χ t n‖ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have h3 : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn']
    simp
  unfold mc
  rw [norm_mul, norm_mul, h3, mul_one]
  calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

/-- `LSeries (μ χ n^{-it}) s = L(s + it, χ)⁻¹` for `Re s > 1`. -/
lemma mc_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (mc χ t) s = (DirichletCharacter.LFunction χ (s + (t : ℂ) * I))⁻¹ := by
  have hs' : 1 < (s + (t : ℂ) * I).re := by simpa using hs
  have hcongr : LSeries (mc χ t) s =
      LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)))
        (s + (t : ℂ) * I) := by
    unfold LSeries
    congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      unfold mc
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      simp only [Pi.mul_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  have key := DirichletCharacter.LSeries.mul_mu_eq_one χ hs'
  rw [hcongr, DirichletCharacter.LFunction_eq_LSeries χ hs']
  exact eq_inv_of_mul_eq_one_right key

/-! ## Mellin inversion of the cutoff (as in ZetaSum, ExactSmoothed697) -/

lemma wt_cont {h x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x : ℝ => (wt h x : ℂ)) x := by
  have hc : Continuous (fun x : ℝ =>
      (((max (1 + h - x) 0 - max (1 - x) 0) / h : ℝ) : ℂ)) := by
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  simp [wt, hz]

lemma ker_cont {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    Continuous (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  unfold ArcsMSCore.ker
  apply Continuous.div
  · apply Continuous.sub _ continuous_const
    apply Continuous.const_cpow (by fun_prop)
    left
    exact_mod_cast (show 1 + h ≠ 0 by linarith)
  · fun_prop
  · intro t
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact_mod_cast hh.ne'
      · intro e
        have := congrArg Complex.re e
        simp at this
        linarith
    · intro e
      have := congrArg Complex.re e
      simp at this
      linarith

lemma ker_int (hd : KernelDom) {h a : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) :
    Integrable (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  apply ((integrable_inv_one_add_sq.const_mul (16 / h))).mono'
    (ker_cont hh (by linarith)).aestronglyMeasurable
  filter_upwards [] with t
  convert hd h a t hh hh1 ha ha2 using 1;
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

lemma wt_inversion (hm : MellinW) (hd : KernelDom) {h a x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hx : 0 < x) :
    (wt h x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I)) *
        ker h ((a : ℂ) + (t : ℂ) * I) := by
  have ha0 : 0 < a := by linarith
  have htrans : ∀ t : ℝ,
      mellin (fun x : ℝ => (wt h x : ℂ)) ((a : ℂ) + (t : ℂ) * I) =
        ker h ((a : ℂ) + (t : ℂ) * I) := by
    intro t
    exact (hm h _ hh (by simpa using ha0)).2
  have hv : VerticalIntegrable (mellin (fun x : ℝ => (wt h x : ℂ))) a := by
    unfold VerticalIntegrable
    simp_rw [htrans]
    exact ker_int hd hh hh1 ha ha2
  have hi := mellinInv_mellin_eq a (fun x : ℝ => (wt h x : ℂ)) hx
    (hm h a hh (by simpa using ha0)).1 hv (wt_cont hx)
  rw [mellinInv] at hi
  simp_rw [htrans, smul_eq_mul, Complex.real_smul] at hi
  exact hi.symm

lemma cpow_scale {n y : ℝ} (hn : 0 < n) (hy : 0 < y) (s : ℂ) :
    ((n / y : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s / (n : ℂ) ^ s := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hn.le hy.le,
    Complex.cpow_neg, Complex.cpow_neg]
  simp [div_eq_mul_inv, mul_comm]

lemma wt_vanish {h x : ℝ} (hh : 0 < h) (hx : 1 + h ≤ x) : wt h x = 0 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  simp [wt, hx0, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hx1)]

/-! ## (A) The interchange for `μ χ n^{-it}` -/

/-- The `n`-th term (index `n + 1`) of the interchanged integrand. -/
noncomputable def term {q : ℕ} (χ : DirichletCharacter ℂ q) (t h a y : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  mc χ t (n + 1) * (1 / ((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)) *
    (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * I) * ker h ((a : ℂ) + (v : ℂ) * I)

lemma term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ} (hy : 0 < y)
    (n : ℕ) (v : ℝ) :
    ‖term χ t h a y n v‖ ≤ (1 / ((n : ℝ) + 1) ^ a * y ^ a) *
      ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold term
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_one]
  have e1 : ‖((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ = ((n : ℝ) + 1) ^ a := by
    rw [show ((n + 1 : ℕ) : ℂ) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have e2 : ‖(y : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ = y ^ a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  rw [e1, e2]
  have hm := mc_norm_le χ t (Nat.succ_ne_zero n)
  have hk := norm_nonneg (ker h ((a : ℂ) + (v : ℂ) * I))
  have hp : 0 ≤ 1 / ((n : ℝ) + 1) ^ a := by positivity
  have hyp : 0 ≤ y ^ a := by positivity
  calc ‖mc χ t (n + 1)‖ * (1 / ((n : ℝ) + 1) ^ a) * y ^ a * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖
      ≤ 1 * (1 / ((n : ℝ) + 1) ^ a) * y ^ a * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by gcongr
    _ = (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by ring

lemma term_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ} (hh : 0 < h)
    (ha : 0 < a) (hy : 0 < y) (n : ℕ) : Continuous (term χ t h a y n) := by
  unfold term
  apply Continuous.mul _ (ker_cont hh ha)
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    apply Continuous.div continuous_const
    · apply Continuous.const_cpow (by fun_prop)
      exact Or.inl (by exact_mod_cast Nat.succ_ne_zero n)
    · intro v
      exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
  · apply Continuous.const_cpow (by fun_prop)
    exact Or.inl (by exact_mod_cast hy.ne')

lemma term_int (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hy : 0 < y) (n : ℕ) :
    Integrable (term χ t h a y n) := by
  apply ((ker_int hd hh hh1 ha ha2).norm.const_mul (1 / ((n : ℝ) + 1) ^ a * y ^ a)).mono'
    (term_cont χ t hh (by linarith) hy n).aestronglyMeasurable
  filter_upwards [] with v
  exact term_norm_le χ t hy n v

lemma term_summable (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (ha : 1 < a) (ha2 : a ≤ 2) (hh : 0 < h) (hh1 : h ≤ 1) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v : ℝ, ‖term χ t h a y n v‖) := by
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ a) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ a) 1).2
      (Real.summable_one_div_nat_rpow.mpr ha)
    simpa using this
  have hK := (ker_int hd hh hh1 (by linarith : (3 : ℝ) / 4 ≤ a) ha2).norm
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun v => norm_nonneg _))
    (fun n => ?_) ((hp.mul_right (y ^ a)).mul_right
      (∫ v : ℝ, ‖ker h ((a : ℂ) + (v : ℂ) * I)‖))
  calc ∫ v : ℝ, ‖term χ t h a y n v‖
      ≤ ∫ v : ℝ, (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun v => norm_nonneg _)) (hK.const_mul _)
        exact ae_of_all _ (fun v => term_norm_le χ t hy n v)
    _ = (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ∫ v : ℝ, ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ :=
        integral_const_mul _ _

lemma term_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (ha : 1 < a) (v : ℝ) :
    (∑' n : ℕ, term χ t h a y n v) = FG (invL χ t) h y ((a : ℂ) + (v : ℂ) * I) := by
  have hs : 1 < ((a : ℂ) + (v : ℂ) * I).re := by simpa using ha
  unfold term FG invL
  rw [tsum_mul_right, tsum_mul_right, ← mc_LSeries χ t hs]
  congr 2
  have hsum : LSeriesSummable (mc χ t) ((a : ℂ) + (v : ℂ) * I) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => mc_norm_le χ t hn) hs
  rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  congr 1
  ext n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  ring

lemma single_inversion (hm : MellinW) (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {h a y : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hy : 0 < y)
    (n : ℕ) :
    mc χ t (n + 1) * (wt h (((n + 1 : ℕ) : ℝ) / y) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, term χ t h a y n v := by
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [wt_inversion hm hd hh hh1 ha ha2 (div_pos hx hy)]
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  unfold term
  rw [cpow_scale hx hy]
  push_cast
  ring

lemma smo_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h)
    (hy : 0 < y) :
    smo χ t h y = ∑' n : ℕ, mc χ t (n + 1) * (wt h (((n + 1 : ℕ) : ℝ) / y) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range ⌊(1 + h) * y⌋₊)]
  · unfold smo
    symm
    convert Finset.sum_Ico_add' (fun n : ℕ => mc χ t n *
      (wt h ((n : ℝ) / y) : ℂ)) 0 ⌊(1 + h) * y⌋₊ 1 using 1 <;>
      simp [Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]
  · intro n hn
    have hfloor : ⌊(1 + h) * y⌋₊ < n + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hb : (1 + h) * y < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.floor_lt (show 0 ≤ (1 + h) * y by positivity)).1 hfloor
    have hz : wt h (((n + 1 : ℕ) : ℝ) / y) = 0 :=
      wt_vanish hh ((le_div_iff₀ hy).mpr hb.le)
    rw [hz, Complex.ofReal_zero, mul_zero]

/-- **(A)** The exact smoothed Perron identity for `μ(n) χ(n) n^{-it}`. -/
theorem exact_mc (hm : MellinW) (hd : KernelDom) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t a h y : ℝ) (ha : 1 < a) (ha2 : a ≤ 2) (hh : 0 < h) (hh1 : h ≤ 1) (hy : 0 < y) :
    smo χ t h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, FG (invL χ t) h y ((a : ℂ) + (v : ℂ) * I) := by
  have ha34 : (3 : ℝ) / 4 ≤ a := by linarith
  rw [smo_eq_tsum χ t hh hy]
  simp_rw [single_inversion hm hd χ t hh hh1 ha34 ha2 hy]
  rw [tsum_mul_left]
  congr 1
  rw [integral_tsum_of_summable_integral_norm
    (fun n => term_int hd χ t hh hh1 ha34 ha2 hy n)
    (term_summable hd χ t ha ha2 hh hh1 hy)]
  apply integral_congr_ae
  filter_upwards [] with v
  exact term_tsum χ t ha v

/-- **ExactMC** (n55) from `MellinW` (n53) and `KernelDom` (n54). -/
theorem main (hm : MellinW) (hd : KernelDom) : ExactMC := by
  intro q _ χ t a h y ha ha2 hh hh1 hy
  exact exact_mc hm hd χ t a h y ha ha2 hh hh1 hy

end ExactMC748
end SourceExactMC748


-- 原模块 ExactMu748
section SourceExactMu748
/-!
# unit: ExactMu (n76, the paper line 863 at `q = 1`, `t = 0`) through the gate, from ExactMC (n55)

`ExactMC` at `q = 1`, `t = 0` gives `smo χ 0 h y = (1/2π) ∫ FG (invL χ 0) h y (α + iv) dv`. On the line
`Re s = α > 1` we have `s ≠ 1`, so `invZ s = ζ(s)⁻¹`, and `invL χ 0 s = L(s, χ)⁻¹ = ζ(s)⁻¹` for `χ` mod `1`
(`DirichletCharacter.LFunction_modOne_eq`). The two integrands agree at every `v`.
-/

open MeasureTheory Complex

namespace ExactMu748

open ArcsMSCore ArcsMSChain

/-- On `Re s > 1` (indeed at every `s ≠ 1`), Mstt's integrand at `q = 1`, `t = 0` is MuKF's. -/
lemma FG_modOne (χ : DirichletCharacter ℂ 1) (h y : ℝ) {s : ℂ} (hs : s ≠ 1) :
    FG (invL χ 0) h y s = FG invZ h y s := by
  unfold FG invL invZ
  rw [Function.update_of_ne hs, DirichletCharacter.LFunction_modOne_eq]
  simp

/-- **ExactMu** (n76) from `ExactMC` (n55). -/
theorem main (hE : ExactMC) : ExactMu := by
  intro χ α h y ha ha2 hh hh1 hy
  -- 显式给出函数等式，避免 congr 触发展开 Dirichlet L 函数。
  have eqFG :
      (fun v : ℝ => FG (invL χ 0) h y ((α : ℂ) + (v : ℂ) * I)) =
      (fun v : ℝ => FG invZ h y ((α : ℂ) + (v : ℂ) * I)) := by
    funext v
    apply FG_modOne χ h y
    intro e
    have hre := congrArg Complex.re e
    simp at hre
    linarith
  have he := hE 1 χ 0 α h y ha ha2 hh hh1 hy
  exact he.trans (congrArg
     (fun F : ℝ → ℂ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, F v)
     eqFG)

end ExactMu748
end SourceExactMu748


-- 原模块 FarRight740
section SourceFarRight740
/-!
# FarRight (n71, the paper line 861) through the gate. unit.

For `Re s > 1`: `L(s, χ) ≠ 0` and `‖L(s, χ)⁻¹‖ ≤ 1 + 1/(Re s - 1)`.

Proof. Mathlib's `LFunction_eq_LSeries` identifies `L(s, χ)` with the Dirichlet series of `χ`, and
`LSeries.mul_mu_eq_one` says its product with the Dirichlet series of `χ μ` is `1`. So `L(s, χ) ≠ 0`
and `L(s, χ)⁻¹ = ∑ χ(n) μ(n) n^{-s}`. Each term has norm at most `n^{-σ}` (`|χ| ≤ 1`, `|μ| ≤ 1`), so
`‖L(s, χ)⁻¹‖ ≤ ∑_{n ≥ 1} n^{-σ}`, and `ZetaAsymptotics.zeta_limit_aux1` with `termTSum σ ≥ 0` gives
`∑_{n ≥ 1} n^{-σ} ≤ 1 + 1/(σ - 1)`.
-/

namespace FarRight740

open ArcsMS ArcsMSCore Complex LSeries
open scoped LSeries.notation ArithmeticFunction.Moebius

/-- `∑_{n ≥ 0} (n + 1)^{-σ} ≤ 1 + 1/(σ - 1)` for real `σ > 1`. -/
lemma zeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) ≤ 1 + 1 / (σ - 1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  have hT : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) σ)
  have : 0 ≤ σ * ZetaAsymptotics.termTSum σ := mul_nonneg (by linarith) hT
  linarith

/-- `|χ(n) μ(n)| ≤ 1`. -/
lemma norm_coeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(↗χ * ↗μ) n‖ ≤ 1 := by
  simp only [Pi.mul_apply, norm_mul]
  have ha : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have hb : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc ‖χ n‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Each term of the Dirichlet series of `χ μ` has norm at most `n^{-σ}` (both are `0` at `n = 0`). -/
lemma norm_term_le_rpow {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖term (↗χ * ↗μ) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
  rw [norm_term_eq]
  split_ifs with hn
  · subst hn
    simp [Real.zero_rpow hs.ne']
  · have hpos : 0 < (n : ℝ) ^ s.re :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
    exact div_le_div_of_nonneg_right (norm_coeff_le χ n) hpos.le

/-- **FarRight** (n71). -/
theorem main : ArcsMSInvL.FarRight := by
  intro q _ χ s hs
  have hL : DirichletCharacter.LFunction χ s = L ↗χ s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  have hmul : L ↗χ s * L (↗χ * ↗μ) s = 1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne : L ↗χ s ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  refine ⟨hL ▸ hne, ?_⟩
  have hinv : (L ↗χ s)⁻¹ = L (↗χ * ↗μ) s := inv_eq_of_mul_eq_one_right hmul
  rw [hL, hinv]
  have hsum : LSeriesSummable (↗χ * ↗μ) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hsumN : Summable (fun n : ℕ => ‖term (↗χ * ↗μ) s n‖) := Summable.norm hsum
  have hsumR : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hre0 : s.re ≠ 0 := by linarith
  calc ‖L (↗χ * ↗μ) s‖ = ‖∑' n, term (↗χ * ↗μ) s n‖ := rfl
    _ ≤ ∑' n, ‖term (↗χ * ↗μ) s n‖ := norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re :=
        hsumN.tsum_le_tsum (norm_term_le_rpow χ s (by linarith)) hsumR
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
        rw [hsumR.tsum_eq_zero_add]
        simp [Real.zero_rpow hre0]
    _ ≤ 1 + 1 / (s.re - 1) := zeta_real_le hs

end FarRight740
end SourceFarRight740


-- 原模块 ContourTools746
section SourceContourTools746
namespace ArcsMSContour746
open Complex ArcsMSCore ArcsMSChain

/-- Pointwise domination; no regularity of `G` is used. -/
theorem norm_fg_le (hK : KernelDom) {G : ℂ → ℂ} {h y σ t B : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hσ : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hy : 0 < y) (hB : ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B) :
    ‖FG G h y ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      B * y ^ σ * (16 / (h * (1 + t ^ 2))) := by
  have hp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  unfold FG
  rw [norm_mul, norm_mul, hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hy.le _))
    (hK h σ t hh hh1 hσ hσ2) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hB) (Real.rpow_nonneg hy.le _))

end ArcsMSContour746
end SourceContourTools746


-- 原模块 HorizBound746
section SourceHorizBound746
namespace ArcsMSHoriz746
open Complex ArcsMSCore ArcsMSChain

/-- The frozen two-horizontal-side estimate; the height may have either sign. -/
theorem main (hK : KernelDom) : HorizBoundG := by
  intro G s1 al h y T B hs1 hsa hal hh hh1 hy hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s1 le_rfl hsa).1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hden : 0 ≤ 16 / (h * (1 + T ^ 2)) := by positivity
  have hpoint : ∀ (t : ℝ), t ^ 2 = T ^ 2 →
      (∀ x, s1 ≤ x → x ≤ al → ‖G ((x : ℂ) + (t : ℂ) * I)‖ ≤ B) →
      ∀ x ∈ Set.uIoc s1 al,
        ‖FG G h y ((x : ℂ) + (t : ℂ) * I)‖ ≤
          B * y ^ al * (16 / (h * (1 + T ^ 2))) := by
    intro t ht hBt x hx
    rw [Set.uIoc_of_le hsa] at hx
    have hb := ArcsMSContour746.norm_fg_le hK hh hh1 (hs1.trans hx.1.le)
      (hx.2.trans hal) hy0 (hBt x hx.1.le hx.2)
    rw [ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hx.2) hB0) hden)
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint (-T) (by ring) (fun x hx hxa => (hB x hx hxa).1))
  have hp := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint T rfl (fun x hx hxa => (hB x hx hxa).2))
  rw [abs_of_nonneg (sub_nonneg.mpr hsa)] at hm hp
  unfold horizG
  calc
    _ ≤ ‖∫ x in s1..al, FG G h y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ x in s1..al, FG G h y ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) +
        (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) := add_le_add hm hp
    _ = 32 * (al - s1) * B * y ^ al / (h * (1 + T ^ 2)) := by ring

end ArcsMSHoriz746
end SourceHorizBound746


-- 原模块 InvLRoot741
section SourceInvLRoot741
namespace InvLRoot741
open ArcsMSInvL
theorem root (h60 : InvLAssembly) (h62 : ParamsInvL) (h64 : DiscInv)
    (h71 : FarRight) (h73 : UpperL) (h75 : ZeroFreeKF) : ArcsMSPlan.InvL :=
  h60 h75 h73 h71 h64 h62
end InvLRoot741
end SourceInvLRoot741


-- 原模块 KernelDomMS745
section SourceKernelDomMS745
/-!
# Mellin, unit: C3 `KernelDom` (node n54), the paper line 863

`‖ker h (σ + t i)‖ ≤ 16 / (h (1 + t²))` for `0 < h ≤ 1`, `3/4 ≤ σ ≤ 2` and real `t`, with `ker` the frozen
`ArcsMSCore.ker`. The argument is that of ZetaSum n36 (another stage), written again here under a
fresh namespace with fresh declaration names:
* numerator: `‖(1+h)^{s+1} - 1‖ ≤ (1+h)^{σ+1} + 1 ≤ 2^3 + 1 = 9` (`h ≤ 1`, `σ ≤ 2`);
* denominator: `‖s‖ ‖s+1‖ ≥ ‖s‖² = σ² + t² ≥ (9/16)(1 + t²)` (`σ ≥ 3/4`);
* so `‖ker h s‖ ≤ 9 / (h (9/16)(1 + t²)) = 16 / (h (1 + t²))`.
-/

namespace ArcsMSC3KD745

open Complex ArcsMSCore

/-- `‖σ + t i‖² = σ² + t²`. -/
lemma vline_sq (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

/-- `‖(σ + t i) + 1‖² = (σ + 1)² + t²`. -/
lemma vline_succ_sq (σ t : ℝ) :
    ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

/-- The denominator bound: `(9/16)(1 + t²) ≤ ‖s‖ ‖s + 1‖` for `s = σ + t i`, `σ ≥ 3/4`. -/
lemma den_ge (σ t : ℝ) (hσ : 3 / 4 ≤ σ) :
    (9 / 16 : ℝ) * (1 + t ^ 2) ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
  have e1 := vline_sq σ t
  have e2 := vline_succ_sq σ t
  have hle : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
    nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * I),
      norm_nonneg (((σ : ℂ) + (t : ℂ) * I) + 1)]
  have hsq : ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I‖ ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ :=
    mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hσ2 : (9 / 16 : ℝ) ≤ σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg t]

/-- The numerator bound: `‖(1+h)^{s+1} - 1‖ ≤ 9` for `0 < h ≤ 1`, `σ ≤ 2`. -/
lemma num_le (h σ t : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hσ : σ ≤ 2) :
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤ 9 := by
  have hpos : 0 < 1 + h := by linarith
  have hone : 1 ≤ 1 + h := by linarith
  have hrp : (1 + h) ^ (σ + 1) ≤ 8 := by
    calc
      (1 + h) ^ (σ + 1) ≤ (1 + h) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hone (by linarith)
      _ = (1 + h) ^ (3 : ℕ) := Real.rpow_natCast _ _
      _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hpos.le (by linarith) _
      _ = 8 := by norm_num
  calc
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤
        ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = (1 + h) ^ (σ + 1) + 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    _ ≤ 9 := by linarith

/-- **C3** `KernelDom` (n54). -/
theorem kernelDom : ArcsMSChain.KernelDom := by
  intro h σ t hh hh1 hσ hσ2
  have hD := den_ge σ t hσ
  have hN := num_le h σ t hh hh1 hσ2
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hD0 : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by linarith
  have hhD : 0 < h * (‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖) :=
    mul_pos hh hD0
  rw [ArcsMSCore.ker, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh, mul_assoc]
  apply (div_le_iff₀ hhD).2
  apply le_trans hN
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hh h1t)).2
  nlinarith [mul_le_mul_of_nonneg_left hD hh.le]

end ArcsMSC3KD745
end SourceKernelDomMS745


-- 原模块 LRight730
section SourceLRight730
/-!
# unit: `ArcsMSPlan.LRight` (node n25, the paper line 859)

For `q ≥ 1`, `χ` mod `q`, `σ ≥ 1`, `|τ| ≥ 1`: `‖L(σ + iτ, χ)‖ ≤ 5 log(q(|τ| + 2))`.

Proof.
* `σ > 1`. Put `K = ⌊|τ|⌋ + 2`, `M = qK`, `S(n) = ∑_{1 ≤ k ≤ n} χ(k)`, `m = S(q)/q`. Split the
 Dirichlet series at `M`. The head is at most `∑_{n ≤ M} 1/n ≤ 1 + log M`. For the tail,
 Mathlib's Abel summation `LSeries_eq_mul_integral'` gives `s ∫_{t > 1} A(t) t^{-s-1} dt`, where
 `A(t) = 0` for `t ≤ M` and `A(t) = m(t - M) + R(t)` for `t > M`, with `R(t) = S(⌊t⌋) - m t`,
 `|R| ≤ 2q` (periodicity: `S(n + q) = S(n) + S(q)`, and `S(qK) = mqK`). The `m`-part is exactly
 `m M^{1-s}/(s-1)`, of norm `≤ 1`; the `R`-part is at most `|s| 2q M^{-σ}/σ ≤ 2(1 + |τ|)/K ≤ 2`.
 So `‖L‖ ≤ 4 + log q + log(|τ| + 2) ≤ 5 log(q(|τ| + 2))`, as `log(|τ| + 2) ≥ log 3 ≥ 1`.
* `σ = 1`. `LFunction χ` is continuous at `1 + iτ ≠ 1` (`differentiableAt_LFunction`), and equals
 the series for `σ > 1` (`LFunction_eq_LSeries`); the bound passes to the limit `σ → 1⁺`.
-/

namespace LRight730

open Complex Filter Topology Finset MeasureTheory

section chars

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Partial sums `S(n) = ∑_{1 ≤ k ≤ n} χ(k)`. -/
noncomputable def S (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ k

omit [NeZero q] in
lemma S_zero : S χ 0 = 0 := by simp [S]

omit [NeZero q] in
lemma S_succ (n : ℕ) : S χ (n + 1) = S χ n + χ ((n + 1 : ℕ) : ZMod q) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

omit [NeZero q] in
lemma S_add_q (n : ℕ) : S χ (n + q) = S χ n + S χ q := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [show n + 1 + q = (n + q) + 1 by ring, S_succ, ih, S_succ]
    have h : ((n + q + 1 : ℕ) : ZMod q) = ((n + 1 : ℕ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [h]
    ring

lemma S_add_mul (a K : ℕ) : S χ (a + q * K) = S χ a + K * S χ q := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show a + q * (K + 1) = (a + q * K) + q by ring, S_add_q, ih]
    push_cast
    ring

omit [NeZero q] in
lemma norm_S_le (n : ℕ) : ‖S χ n‖ ≤ n := by
  unfold S
  calc ‖∑ k ∈ Icc 1 n, χ k‖ ≤ ∑ k ∈ Icc 1 n, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = n := by simp

/-- The mean value `m = S(q)/q`. -/
noncomputable def mean : ℂ := S χ q / q

lemma norm_mean_le : ‖mean χ‖ ≤ 1 := by
  unfold mean
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [norm_div, Complex.norm_natCast, div_le_one hq]
  exact norm_S_le χ q

lemma S_qK (K : ℕ) : S χ (q * K) = mean χ * ((q * K : ℕ) : ℂ) := by
  have h := S_add_mul χ 0 K
  rw [zero_add, S_zero, zero_add] at h
  rw [h, mean]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast
  field_simp

lemma norm_S_sub_le (n : ℕ) : ‖S χ n - mean χ * n‖ ≤ 2 * ((q : ℝ) - 1) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < q ∧ n = r + q * j :=
    ⟨n % q, n / q, Nat.mod_lt n hqpos, (Nat.mod_add_div n q).symm⟩
  have h1 : S χ (r + q * j) - mean χ * ((r + q * j : ℕ) : ℂ) = S χ r - mean χ * r := by
    rw [S_add_mul]
    unfold mean
    push_cast
    field_simp
    ring
  rw [h1]
  have hr' : (r : ℝ) ≤ q - 1 := by
    have : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
    linarith
  have h2 : ‖mean χ * (r : ℂ)‖ ≤ r := by
    rw [norm_mul, Complex.norm_natCast]
    calc ‖mean χ‖ * (r : ℝ) ≤ 1 * r :=
          mul_le_mul_of_nonneg_right (norm_mean_le χ) (Nat.cast_nonneg r)
      _ = r := one_mul _
  calc ‖S χ r - mean χ * r‖ ≤ ‖S χ r‖ + ‖mean χ * r‖ := norm_sub_le _ _
    _ ≤ r + r := add_le_add (norm_S_le χ r) h2
    _ ≤ 2 * ((q : ℝ) - 1) := by linarith

/-- `R(t) = S(⌊t⌋) - m t`. -/
noncomputable def R (t : ℝ) : ℂ := S χ ⌊t⌋₊ - mean χ * t

lemma norm_R_le {t : ℝ} (ht : 0 ≤ t) : ‖R χ t‖ ≤ 2 * q := by
  unfold R
  have h1 := norm_S_sub_le χ ⌊t⌋₊
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have hfl2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have h : S χ ⌊t⌋₊ - mean χ * t =
      (S χ ⌊t⌋₊ - mean χ * (⌊t⌋₊ : ℕ)) - mean χ * ((t - ⌊t⌋₊ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  have h2 : ‖mean χ * ((t - ⌊t⌋₊ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖mean χ‖ * (t - ⌊t⌋₊) ≤ 1 * 1 :=
          mul_le_mul (norm_mean_le χ) (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ ‖S χ ⌊t⌋₊ - mean χ * (⌊t⌋₊ : ℕ)‖ + ‖mean χ * ((t - ⌊t⌋₊ : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ((q : ℝ) - 1) + 1 := add_le_add h1 h2
    _ ≤ 2 * q := by linarith

omit [NeZero q] in
lemma measurable_R : Measurable (R χ) := by
  unfold R
  have h1 : Measurable (fun t : ℝ => S χ ⌊t⌋₊) :=
    (measurable_from_nat (f := S χ)).comp Nat.measurable_floor
  have h2 : Measurable (fun t : ℝ => mean χ * (t : ℂ)) :=
    measurable_const.mul Complex.measurable_ofReal
  exact h1.sub h2

/-- Head and tail of the coefficients at `M`. -/
noncomputable def hd (M n : ℕ) : ℂ := if n ≤ M then χ n else 0

noncomputable def tl (M n : ℕ) : ℂ := if M < n then χ n else 0

omit [NeZero q] in
lemma hd_add_tl (M : ℕ) : (fun n : ℕ => χ n) = hd χ M + tl χ M := by
  funext n
  simp only [Pi.add_apply, hd, tl]
  by_cases h : n ≤ M
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]

omit [NeZero q] in
lemma norm_hd_le (M n : ℕ) : ‖hd χ M n‖ ≤ 1 := by
  unfold hd
  split_ifs
  · exact χ.norm_le_one _
  · simp

omit [NeZero q] in
lemma norm_tl_le (M n : ℕ) : ‖tl χ M n‖ ≤ 1 := by
  unfold tl
  split_ifs
  · exact χ.norm_le_one _
  · simp

omit [NeZero q] in
lemma sum_tl_of_le {M n : ℕ} (h : n ≤ M) : ∑ k ∈ Icc 1 n, tl χ M k = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k ≤ M := (Finset.mem_Icc.mp hk).2.trans h
  simp [tl, not_lt.mpr hk']

omit [NeZero q] in
lemma sum_tl_of_ge {M n : ℕ} (h : M ≤ n) : ∑ k ∈ Icc 1 n, tl χ M k = S χ n - S χ M := by
  induction n, h using Nat.le_induction with
  | base => rw [sum_tl_of_le χ le_rfl, sub_self]
  | succ n hMn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, S_succ]
    have h' : M < n + 1 := by omega
    simp only [tl, ite_eq_left h']
    ring

/-- The bound on the open half-plane `σ > 1`. -/
theorem bound_gt_one (σ τ : ℝ) (hσ : 1 < σ) (hτ : 1 ≤ |τ|) :
    ‖LSeries (fun n : ℕ => χ n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      5 * Real.log ((q : ℝ) * (|τ| + 2)) := by
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = τ := by simp [s]
  have hqnat : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqnat
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqnat
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊|τ|⌋₊ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = q * K := ⟨_, rfl⟩
  have hK1 : |τ| + 1 < (K : ℝ) := by
    have := Nat.lt_floor_add_one |τ|
    rw [hK]
    push_cast
    linarith
  have hK2 : (K : ℝ) ≤ |τ| + 2 := by
    have := Nat.floor_le (abs_nonneg τ)
    rw [hK]
    push_cast
    linarith
  have hKpos : (0 : ℝ) < K := by linarith [abs_nonneg τ]
  have hMreal : (M : ℝ) = q * K := by rw [hM]; push_cast; ring
  have hMnat : 0 < M := by rw [hM]; exact Nat.mul_pos hqnat (by rw [hK]; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMnat
  have hMpos : (0 : ℝ) < M := by linarith
  have hs1 : (1 : ℝ) < s.re := by rw [hsre]; exact hσ
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre, Complex.zero_re] at this
    linarith
  have hs1' : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, hsre, Complex.one_re, Complex.zero_re] at this
    linarith
  -- summability and the split
  have hsum_hd : LSeriesSummable (hd χ M) s :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hs1 ⟨1, fun n _ => by
      rw [sub_self, Real.rpow_zero, mul_one]; exact norm_hd_le χ M n⟩
  have hsum_tl : LSeriesSummable (tl χ M) s :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hs1 ⟨1, fun n _ => by
      rw [sub_self, Real.rpow_zero, mul_one]; exact norm_tl_le χ M n⟩
  rw [hd_add_tl χ M, LSeries_add hsum_hd hsum_tl]
  -- the head
  have hhead : ‖LSeries (hd χ M) s‖ ≤ 1 + Real.log M := by
    have hfin : LSeries (hd χ M) s = ∑ n ∈ Icc 1 M, LSeries.term (hd χ M) s n := by
      unfold LSeries
      apply tsum_eq_sum
      intro n hn
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have hn0 : n = 0 := by omega
        rw [hn0, LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega)]
        simp [hd, not_le.mpr hn]
    rw [hfin]
    calc ‖∑ n ∈ Icc 1 M, LSeries.term (hd χ M) s n‖
        ≤ ∑ n ∈ Icc 1 M, ‖LSeries.term (hd χ M) s n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 M, ((n : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : n ≠ 0 := by omega
          have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hnpos : (0 : ℝ) < n := by linarith
          rw [LSeries.norm_term_eq, ite_eq_right hn0, hsre]
          calc ‖hd χ M n‖ / (n : ℝ) ^ σ ≤ 1 / (n : ℝ) ^ σ := by
                gcongr
                exact norm_hd_le χ M n
            _ ≤ 1 / (n : ℝ) :=
                one_div_le_one_div_of_le hnpos (Real.self_le_rpow_of_one_le hnr hσ.le)
            _ = (n : ℝ)⁻¹ := one_div _
      _ = (harmonic M : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ 1 + Real.log M := harmonic_le_one_add_log M
  -- the tail
  have htail : ‖LSeries (tl χ M) s‖ ≤ 3 := by
    have hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖tl χ M k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
      have h0 : 0 ≤ ∑ k ∈ Icc 1 n, ‖tl χ M k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg (Nat.cast_nonneg n), one_mul]
      calc ∑ k ∈ Icc 1 n, ‖tl χ M k‖ ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => norm_tl_le χ M k
        _ = n := by simp
    have hrep := LSeries_eq_mul_integral' (tl χ M) zero_le_one hs1 hO
    have hshrink : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)) =
        ∫ t in Set.Ioi (M : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Set.Ioi_subset_Ioi hM1)
      intro t ht
      have htM : t ≤ M := not_lt.mp ht.2
      rw [sum_tl_of_le χ (Nat.floor_le_of_le htM), zero_mul]
    -- the decomposition on `t > M`
    let G : ℝ → ℂ := fun t => ((t : ℂ) - M) * (t : ℂ) ^ (-(s + 1))
    let H : ℝ → ℂ := fun t => R χ t * (t : ℂ) ^ (-(s + 1))
    have hdec : Set.EqOn (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)))
        (fun t => mean χ * G t + H t) (Set.Ioi (M : ℝ)) := by
      intro t ht
      have ht' : (M : ℝ) ≤ t := le_of_lt ht
      have hfl : M ≤ ⌊t⌋₊ := Nat.le_floor ht'
      simp only [G, H]
      rw [sum_tl_of_ge χ hfl, hM, S_qK]
      unfold R
      push_cast
      ring
    have hm1 : (-s).re < -1 := by rw [Complex.neg_re, hsre]; linarith
    have hm2 : (-(s + 1)).re < -1 := by
      rw [Complex.neg_re, Complex.add_re, hsre, Complex.one_re]; linarith
    have hIa : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt hm1 hMpos
    have hIb : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt hm2 hMpos
    have hGeq : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (-s) - (M : ℂ) * (t : ℂ) ^ (-(s + 1))) G
        (Set.Ioi (M : ℝ)) := by
      intro t ht
      have htpos : 0 < t := lt_trans hMpos ht
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
      simp only [G]
      rw [show -(s + 1) = -s + (-1) by ring, cpow_add _ _ htne, cpow_neg_one]
      field_simp
    have hIab : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) - (M : ℂ) * (t : ℂ) ^ (-(s + 1)))
        (Set.Ioi (M : ℝ)) :=
      Integrable.sub hIa (Integrable.const_mul hIb _)
    have hGint : IntegrableOn G (Set.Ioi (M : ℝ)) := hIab.congr_fun hGeq measurableSet_Ioi
    have hHint : IntegrableOn H (Set.Ioi (M : ℝ)) :=
      Integrable.bdd_mul hIb (measurable_R χ).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          norm_R_le χ (le_of_lt (lt_trans hMpos ht)))
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMnat.ne'
    have hIG : ∫ t in Set.Ioi (M : ℝ), G t = (M : ℂ) * (M : ℂ) ^ (-s) / (s * (s - 1)) := by
      rw [← setIntegral_congr_fun measurableSet_Ioi hGeq,
        integral_sub hIa (Integrable.const_mul hIb _), integral_const_mul,
        integral_Ioi_cpow_of_lt hm1 hMpos, integral_Ioi_cpow_of_lt hm2 hMpos]
      rw [show -(s + 1) + 1 = -s by ring]
      have hc : ((M : ℝ) : ℂ) = (M : ℂ) := Complex.ofReal_natCast M
      rw [hc, cpow_add _ _ hMne, cpow_one]
      have hs2 : -s + 1 ≠ 0 := by
        intro h
        apply hs1'
        linear_combination -h
      have hs3 : -s ≠ 0 := neg_ne_zero.mpr hs0
      field_simp
      ring
    have hIH : ‖∫ t in Set.Ioi (M : ℝ), H t‖ ≤ 2 * q * ((M : ℝ) ^ (-σ) / σ) := by
      have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioi (M : ℝ))), ‖H t‖ ≤ 2 * q * t ^ (-(σ + 1)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have htpos : 0 < t := lt_trans hMpos ht
        simp only [H]
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos htpos]
        have hre2 : (-(s + 1)).re = -(σ + 1) := by
          rw [Complex.neg_re, Complex.add_re, hsre, Complex.one_re]
        rw [hre2]
        exact mul_le_mul_of_nonneg_right (norm_R_le χ htpos.le) (Real.rpow_nonneg htpos.le _)
      have hgint : Integrable (fun t : ℝ => 2 * (q : ℝ) * t ^ (-(σ + 1)))
          (volume.restrict (Set.Ioi (M : ℝ))) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hMpos).const_mul _
      calc ‖∫ t in Set.Ioi (M : ℝ), H t‖ ≤ ∫ t in Set.Ioi (M : ℝ), 2 * (q : ℝ) * t ^ (-(σ + 1)) :=
            norm_integral_le_of_norm_le hgint hb
        _ = 2 * q * ((M : ℝ) ^ (-σ) / σ) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hMpos,
              show -(σ + 1) + 1 = -σ by ring, neg_div_neg_eq]
    have hsplit_int :
        ∫ t in Set.Ioi (M : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)) =
          mean χ * (∫ t in Set.Ioi (M : ℝ), G t) + ∫ t in Set.Ioi (M : ℝ), H t := by
      rw [setIntegral_congr_fun measurableSet_Ioi hdec,
        integral_add (Integrable.const_mul hGint _) hHint, integral_const_mul]
    rw [hrep, hshrink, hsplit_int, hIG]
    have heq : s * (mean χ * ((M : ℂ) * (M : ℂ) ^ (-s) / (s * (s - 1))) +
          ∫ t in Set.Ioi (M : ℝ), H t) =
        mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1) + s * ∫ t in Set.Ioi (M : ℝ), H t := by
      field_simp
    rw [heq]
    have hMpow : (M : ℝ) * (M : ℝ) ^ (-σ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : -σ ≤ -1)
      rw [Real.rpow_neg_one] at h
      calc (M : ℝ) * (M : ℝ) ^ (-σ) ≤ M * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h hMpos.le
        _ = 1 := mul_inv_cancel₀ hMpos.ne'
    have hA : ‖mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1)‖ ≤ 1 := by
      have hs1n : 1 ≤ ‖s - 1‖ := by
        have h := Complex.abs_im_le_norm (s - 1)
        rw [Complex.sub_im, hsim, Complex.one_im, sub_zero] at h
        linarith
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_natCast_cpow_of_pos hMnat,
        Complex.neg_re, hsre, div_le_one (by linarith)]
      calc ‖mean χ‖ * ((M : ℝ) * (M : ℝ) ^ (-σ)) ≤ 1 * 1 :=
            mul_le_mul (norm_mean_le χ) hMpow (by positivity) zero_le_one
        _ = 1 := one_mul 1
        _ ≤ ‖s - 1‖ := hs1n
    have hB : ‖s * ∫ t in Set.Ioi (M : ℝ), H t‖ ≤ 2 := by
      rw [norm_mul]
      have hsn : ‖s‖ ≤ σ * (1 + |τ|) := by
        have h := Complex.norm_le_abs_re_add_abs_im s
        rw [hsre, hsim, abs_of_pos (by linarith : 0 < σ)] at h
        nlinarith [abs_nonneg τ]
      have hMinv : (M : ℝ) ^ (-σ) ≤ (M : ℝ)⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : -σ ≤ -1)
        rwa [Real.rpow_neg_one] at h
      have hσpos : 0 < σ := by linarith
      calc ‖s‖ * ‖∫ t in Set.Ioi (M : ℝ), H t‖
          ≤ (σ * (1 + |τ|)) * (2 * q * ((M : ℝ) ^ (-σ) / σ)) :=
            mul_le_mul hsn hIH (norm_nonneg _) (by positivity)
        _ = 2 * q * (1 + |τ|) * (M : ℝ) ^ (-σ) := by
            field_simp
        _ ≤ 2 * q * (1 + |τ|) * (M : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_left hMinv
            positivity
        _ ≤ 2 * M * (M : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hMpos.le)
            rw [hMreal]
            nlinarith
        _ = 2 := by field_simp
    calc ‖mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1) + s * ∫ t in Set.Ioi (M : ℝ), H t‖
        ≤ ‖mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1)‖ +
            ‖s * ∫ t in Set.Ioi (M : ℝ), H t‖ := norm_add_le _ _
      _ ≤ 1 + 2 := add_le_add hA hB
      _ = 3 := by norm_num
  -- the numerics
  have hlogM : Real.log M ≤ Real.log q + Real.log (|τ| + 2) := by
    rw [hMreal, Real.log_mul hqpos.ne' hKpos.ne']
    have := Real.log_le_log hKpos hK2
    linarith
  have hlog3 : 1 ≤ Real.log (|τ| + 2) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith [abs_nonneg τ]
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  rw [Real.log_mul hqpos.ne' (by positivity)]
  calc ‖LSeries (hd χ M) s + LSeries (tl χ M) s‖
      ≤ ‖LSeries (hd χ M) s‖ + ‖LSeries (tl χ M) s‖ := norm_add_le _ _
    _ ≤ (1 + Real.log M) + 3 := add_le_add hhead htail
    _ ≤ 5 * (Real.log q + Real.log (|τ| + 2)) := by linarith

/-- The passage to `σ = 1`: a bound on the open half-plane `σ > 1` at height `τ ≠ 0` passes to
`LFunction χ (1 + iτ)` by continuity. -/
theorem sigma_one_step (τ : ℝ) (hτ : τ ≠ 0) (B : ℝ)
    (h : ∀ σ : ℝ, 1 < σ → ‖LSeries (fun n : ℕ => χ n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ B) :
    ‖DirichletCharacter.LFunction χ (((1 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ B := by
  have hne : ((1 : ℝ) : ℂ) + (τ : ℂ) * I ≠ 1 := by
    intro h1
    have := congrArg Complex.im h1
    simp at this
    exact hτ this
  have hc : ContinuousAt (DirichletCharacter.LFunction χ) (((1 : ℝ) : ℂ) + (τ : ℂ) * I) :=
    (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne)).continuousAt
  have hlin : Tendsto (fun σ : ℝ => (σ : ℂ) + (τ : ℂ) * I) (𝓝[>] (1 : ℝ))
      (𝓝 (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) :=
    ((continuous_ofReal.add continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hg := (hc.tendsto.comp hlin).norm
  refine le_of_tendsto hg ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hre : 1 < ((σ : ℂ) + (τ : ℂ) * I).re := by simpa using hσ
  simp only [Function.comp_apply]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
  exact h σ hσ

end chars

/-- **LRight** (n25). -/
theorem main : ArcsMSPlan.LRight := by
  intro q _ χ σ τ hσ hτ
  rcases hσ.lt_or_eq with hσ' | hσ'
  · have hre : 1 < ((σ : ℂ) + (τ : ℂ) * I).re := by simpa using hσ'
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    exact bound_gt_one χ σ τ hσ' hτ
  · subst hσ'
    have hτ0 : τ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hτ
      norm_num at hτ
    exact sigma_one_step χ τ hτ0 _ (fun σ hσ => bound_gt_one χ σ τ hσ hτ)

end LRight730
end SourceLRight730


-- 原模块 LeftBound746
section SourceLeftBound746
namespace ArcsMSLeft746
open Complex ArcsMSCore ArcsMSChain MeasureTheory

/-- The frozen shifted vertical-side estimate, from the frozen kernel bound. -/
theorem main (hK : KernelDom) : LeftBoundG := by
  intro G σ h y T B hσ hσ2 hh hh1 hy hT hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by linarith) hT)
  let A : ℝ := 16 * B * y ^ σ / h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : Continuous (fun t : ℝ => A * (1 / (1 + t ^ 2))) := by
    apply Continuous.mul continuous_const
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by change 1 + t ^ 2 ≠ (0:ℝ); positivity)
  have hpoint : ∀ t ∈ Set.Ioc (-T) T,
      ‖FG G h y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ A * (1 / (1 + t ^ 2)) := by
    intro t ht
    have hb := ArcsMSContour746.norm_fg_le hK hh hh1 hσ hσ2 hy
      (hB t ht.1.le ht.2)
    convert hb using 1
    dsimp [A]
    field_simp
  have hatan : Real.arctan T - Real.arctan (-T) ≤ Real.pi := by
    have hp := Real.arctan_lt_pi_div_two T
    have hm := Real.neg_pi_div_two_lt_arctan (-T)
    linarith
  unfold vertG
  calc
    _ ≤ ∫ t in -T..T, A * (1 / (1 + t ^ 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall hpoint) (hc.intervalIntegrable _ _)
    _ = A * (Real.arctan T - Real.arctan (-T)) := by
      rw [intervalIntegral.integral_const_mul, integral_one_div_one_add_sq]
    _ ≤ A * Real.pi := mul_le_mul_of_nonneg_left hatan hA
    _ = 16 * Real.pi * B * y ^ σ / h := by dsimp [A]; ring

end ArcsMSLeft746
end SourceLeftBound746


-- 原模块 LogBranch737
section SourceLogBranch737
/-!
unit. Proof of the frozen `ArcsMSInvL.LogBranch` (node n67, the paper line 861):
a holomorphic logarithm on an open disc where `f` is holomorphic and non-zero.
`f'/f` is holomorphic on the disc, so it has a primitive `h` there (Mathlib's
`DifferentiableOn.isExactOn_ball`), normalised by `h c = log (f c)`; then
`exp (-h) * f` has derivative `0` on the (open, preconnected) disc, so it is constant, equal to `1`.
-/

namespace ArcsMSInvLLog737

open Complex Metric

theorem logBranch : ArcsMSInvL.LogBranch := by
  intro f c R hf hne
  by_cases hR : 0 < R
  swap
  · -- the disc is empty
    have hE : ball c R = ∅ := ball_eq_empty.mpr (not_lt.mp hR)
    refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [hE]; exact differentiableOn_empty
    · intro z hz; rw [hE] at hz; exact absurd hz (Set.notMem_empty z)
  have hopen : IsOpen (ball c R) := isOpen_ball
  have hcmem : c ∈ ball c R := mem_ball_self hR
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c R) :=
    (hf.deriv hopen).div hf hne
  obtain ⟨h, hhc, hh⟩ := hq.isExactOn_ball.with_val_at c (Complex.log (f c))
  have hdh : DifferentiableOn ℂ h (ball c R) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  refine ⟨h, hdh, ?_⟩
  -- φ = exp (-h) * f has zero derivative on the disc
  have hφ : ∀ z ∈ ball c R, HasDerivAt (fun w => Complex.exp (-h w) * f w) 0 z := by
    intro z hz
    have h1 : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * (-(deriv f z / f z))) z := (hh z hz).neg.cexp
    have h2 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have h3 := h1.mul h2
    convert h3 using 1
    field_simp [hne z hz]
    ring
  have hφd : DifferentiableOn ℂ (fun w => Complex.exp (-h w) * f w) (ball c R) :=
    fun z hz => (hφ z hz).differentiableAt.differentiableWithinAt
  have hφ0 : Set.EqOn (deriv (fun w => Complex.exp (-h w) * f w)) 0 (ball c R) :=
    fun z hz => (hφ z hz).deriv
  intro z hz
  have hconst := hopen.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hφd hφ0 hz hcmem
  have hc1 : Complex.exp (-h c) * f c = 1 := by
    rw [hhc, Complex.exp_neg, Complex.exp_log (hne c hcmem)]
    exact inv_mul_cancel₀ (hne c hcmem)
  rw [hc1, Complex.exp_neg] at hconst
  -- (exp (h z))⁻¹ * f z = 1
  have hez : Complex.exp (h z) ≠ 0 := Complex.exp_ne_zero _
  field_simp at hconst
  exact hconst.symm

end ArcsMSInvLLog737
end SourceLogBranch737


-- 原模块 MellinWMS745
section SourceMellinWMS745
/-!
# Mellin, unit: C2 `MellinW` (node n53), the paper line 863

For `h > 0` and `Re s > 0`, `HasMellin (fun x => (wt h x : ℂ)) s (ker h s)`, with `wt`, `ker` the frozen
`ArcsMSCore.wt`, `ArcsMSCore.ker`. The argument is that of ZetaSum n35 (another stage), written again
here under a fresh namespace with fresh declaration names:
* the ramp `r(x) = 1_{(0,1]}(x) (1 - x)` has transform `1/s - 1/(s+1)` (`hasMellin_one_Ioc`, `hasMellin_cpow_Ioc`);
* `r(x/a)` has transform `a^s (1/s - 1/(s+1))` for `a > 0` (`mellin_comp_mul_left`);
* `w_h(x) = h⁻¹ ((1+h) r(x/(1+h)) - r(x))` pointwise (both sides `0` for `x ≤ 0`; for `x > 0`,
 `a r(x/a) = max(a - x, 0)`);
* so the transform is `h⁻¹ ((1+h)^{s+1} - 1) (1/s - 1/(s+1)) = ((1+h)^{s+1} - 1)/(h s (s+1))`.
-/

namespace ArcsMSC2MW745

open Complex ArcsMSCore Set

/-- The ramp `1_{(0,1]}(x) (1 - x)`. -/
noncomputable def ramp (x : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun u : ℝ => 1 - (u : ℂ)) x

/-- Transform of the ramp. -/
lemma ramp_mellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin ramp s (1 / s - 1 / (s + 1)) := by
  have hA := hasMellin_one_Ioc hs
  have hB := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (by linarith : 0 < s.re + 1))
  have hC := hasMellin_sub hA.1 hB.1
  rw [hA.2, hB.2] at hC
  simpa only [ramp, cpow_one, ← indicator_sub] using! hC

/-- Transform of the dilated ramp `x ↦ r(a⁻¹ x)`. -/
lemma ramp_dil_mellin (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => ramp (a⁻¹ * x)) s ((a : ℂ) ^ s * (1 / s - 1 / (s + 1))) := by
  have hr := ramp_mellin s hs
  refine ⟨(MellinConvergent.comp_mul_left (inv_pos.mpr ha)).2 hr.1, ?_⟩
  rw [mellin_comp_mul_left ramp s (inv_pos.mpr ha), hr.2]
  simp only [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
    Complex.cpow_neg, inv_inv, smul_eq_mul]

/-- Pointwise value of the ramp. -/
lemma ramp_eq (x : ℝ) :
    ramp x = if 0 < x then (max (1 - x) 0 : ℝ) else 0 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · simp [ramp, mem_Ioc, hx, hx1]
    · have hneg : 1 - x ≤ 0 := by linarith
      simp [ramp, mem_Ioc, hx, hx1, max_eq_right hneg]
  · simp [ramp, mem_Ioc, hx]

/-- Pointwise value of `a r(a⁻¹ x)`. -/
lemma ramp_dil_eq (a x : ℝ) (ha : 0 < a) :
    (a : ℂ) * ramp (a⁻¹ * x) = if 0 < x then (max (a - x) 0 : ℝ) else 0 := by
  rw [ramp_eq]
  have hiff : 0 < a⁻¹ * x ↔ 0 < x := mul_pos_iff_of_pos_left (inv_pos.mpr ha)
  simp only [hiff]
  split_ifs with hx
  · rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    congr 1
    field_simp
  · simp

/-- `w_h = h⁻¹ ((1+h) r(x/(1+h)) - r(x))` as functions `ℝ → ℂ`. -/
lemma wt_split (h : ℝ) (hh : 0 < h) :
    (fun x : ℝ => (wt h x : ℂ)) =
      (fun x : ℝ => (h : ℂ)⁻¹ * (((1 + h : ℝ) : ℂ) * ramp ((1 + h)⁻¹ * x) - ramp x)) := by
  funext x
  rw [ramp_dil_eq (1 + h) x (by linarith), ramp_eq]
  unfold wt
  split_ifs with hx
  · push_cast
    ring
  · simp

/-- **C2** `MellinW` (n53). -/
theorem mellinW : ArcsMSChain.MellinW := by
  intro h s hh hs
  have ha : 0 < 1 + h := by linarith
  have hr := ramp_mellin s hs
  have hrd := ramp_dil_mellin (1 + h) ha s hs
  have hsc := hasMellin_const_smul hrd.1 (((1 + h : ℝ) : ℂ))
  rw [hrd.2] at hsc
  have hdf := hasMellin_sub hsc.1 hr.1
  rw [hsc.2, hr.2] at hdf
  have hfin := hasMellin_const_smul hdf.1 ((h : ℂ)⁻¹)
  rw [hdf.2] at hfin
  simp only [smul_eq_mul] at hfin
  rw [← wt_split h hh] at hfin
  convert hfin using 1
  have hs0 : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have ha0 : ((1 + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold ArcsMSCore.ker
  rw [Complex.cpow_add s 1 ha0, Complex.cpow_one]
  field_simp
  ring

end ArcsMSC2MW745
end SourceMellinWMS745


-- 原模块 MuAnalytic749
section SourceMuAnalytic749
/-!
# unit probe 3: the zero-free box for `ζ` near `s = 1` (MuKF n10, top-level audit's route)

`∃ δ0 ∈ (0, 1/2], ∃ C0, ∀ s, 1 - δ0 ≤ Re s ≤ 2, |Im s| ≤ 11 →
 (s ≠ 1 → ζ(s) ≠ 0) ∧ ‖update (ζ⁻¹) 1 0 s‖ ≤ C0`, by compactness, `δ0` not explicit.
-/

open Complex Set Metric ArcsMSCore ArcsMSChain

namespace MuAnalytic749

theorem invZ_eq :
    invZ =
      fun s => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  change Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 = _
  ext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  · rw [Function.update_of_ne hs]
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
    have hL : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
      simp [DirichletCharacter.LFunctionTrivChar]
    rw [hL]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [div_mul_eq_div_div, div_self hs1, one_div]

lemma g_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  have hL : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
    simp [DirichletCharacter.LFunctionTrivChar]
  rw [hL]

lemma g_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [g_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- The zero-free box `[1 - δ0, 2] × [-11, 11]` for `ζ`, with a bound for `update (ζ⁻¹) 1 0`. -/
theorem boxZeta : BoxZeta := by
  have hgc : Continuous (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  have hKc : IsCompact ((fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11) :=
    isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} :=
    isOpen_ne_fun hgc continuous_const
  have hKU : (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11 ⊆
      {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} := by
    rintro _ ⟨τ, -, rfl⟩
    apply g_ne_zero_of_one_le_re
    simp
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hδ0pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ0le : min δ (1 / 2) ≤ δ := min_le_left _ _
  have hδ0half : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hgbox : ∀ s : ℂ, 1 - min δ (1 / 2) ≤ s.re → |s.im| ≤ 11 →
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    intro s h1 h2
    by_cases hre : 1 ≤ s.re
    · exact g_ne_zero_of_one_le_re hre
    · push Not at hre
      have hmem : (1 : ℂ) + (s.im : ℂ) * I ∈
          (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11 := ⟨s.im, abs_le.mp h2, rfl⟩
      have hdist : dist s ((1 : ℂ) + (s.im : ℂ) * I) ≤ δ := by
        have e : s - ((1 : ℂ) + (s.im : ℂ) * I) = ((s.re - 1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      exact hδU (Metric.mem_cthickening_of_dist_le _ _ _ _ hmem hdist)
  have hBc : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hBg : ∀ s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11),
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    apply hgbox
    · simpa using hx1
    · simpa using abs_le.mpr ⟨hy1, hy2⟩
  have hcont : ContinuousOn (fun s : ℂ => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s)
      ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11)) :=
    ContinuousOn.div (by fun_prop) hgc.continuousOn hBg
  obtain ⟨C0, hC0⟩ := hBc.exists_bound_of_continuousOn hcont
  refine ⟨min δ (1 / 2), hδ0pos, hδ0half, C0, fun s h1 h2 h3 => ⟨fun hs1 hz => ?_, ?_⟩⟩
  · have := hgbox s h1 h3
    rw [g_eq hs1, hz, mul_zero] at this
    exact this rfl
  · have hsB : s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11) :=
      ⟨(s.re, s.im), ⟨⟨h1, h2⟩, abs_le.mp h3⟩, Complex.re_add_im s⟩
    rw [invZ_eq]
    exact hC0 s hsB

theorem invZ_differentiableAt {s : ℂ} (hs : s = 1 ∨ riemannZeta s ≠ 0) :
    DifferentiableAt ℂ invZ s := by
  rw [invZ_eq]
  apply DifferentiableAt.div (by fun_prop)
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) s)
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [g_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (hs.resolve_left h1)

/-- The exact frozen ShiftMu, assuming exactly ShiftG. -/
theorem shiftMu (hShift : ShiftG) : ShiftMu := by
  intro σ₁ α h y T hσ hσα hh hy hT hzero
  apply hShift invZ σ₁ α h y T hσ hσα hh hy hT
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply invZ_differentiableAt
  by_cases h1 : s = 1
  · exact Or.inl h1
  · exact Or.inr (hzero s hs h1)

end MuAnalytic749
end SourceMuAnalytic749


-- 原模块 MuAssembly749
section SourceMuAssembly749
open Complex Finset ArcsMSChain

namespace MuAssembly749

lemma mu_abs_sum_le {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ x := by
  calc
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, |((ArithmeticFunction.moebius n : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

lemma norm_complex_sum (x : ℝ) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ =
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
  have hcast : (∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- The extension also holds for A = 0, and returns an explicit constant. -/
theorem assembly_nonneg (A K X1 : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        K * x * Real.log x ^ (-A)) :
    ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        max K (Real.log (max X1 2) ^ A) * x * Real.log x ^ (-A) := by
  intro x hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hweight : 0 ≤ Real.log x ^ (-A) := (Real.rpow_pos_of_pos hlogpos _).le
  by_cases hlarge : X1 ≤ x
  · rw [← norm_complex_sum]
    exact (hbound x hlarge).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) hweight)
  · have hxm : x ≤ max X1 2 := (le_of_not_ge hlarge).trans (le_max_left _ _)
    have hlogs : Real.log x ≤ Real.log (max X1 2) := Real.log_le_log hxpos hxm
    have hp : Real.log x ^ A ≤ Real.log (max X1 2) ^ A :=
      Real.rpow_le_rpow hlogpos.le hlogs hA
    have hcancel : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
      rw [← Real.rpow_add hlogpos]
      simp
    have hone : 1 ≤ max K (Real.log (max X1 2) ^ A) * Real.log x ^ (-A) := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_right (hp.trans (le_max_right _ _)) hweight
    calc
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ x :=
        mu_abs_sum_le hxpos.le
      _ ≤ x * (max K (Real.log (max X1 2) ^ A) * Real.log x ^ (-A)) := by
        simpa using mul_le_mul_of_nonneg_left hone hxpos.le
      _ = max K (Real.log (max X1 2) ^ A) * x * Real.log x ^ (-A) := by ring

theorem muAssembly : MuAssembly := by
  intro A K X1 hA hbound
  exact ⟨max K (Real.log (max X1 2) ^ A), assembly_nonneg A K X1 hA.le hbound⟩

end MuAssembly749
end SourceMuAssembly749


-- 原模块 MuCore755
section SourceMuCore755
namespace MuCore755
open ArcsMS ArcsMSCore ArcsMSChain Complex Finset

/-- Composition at q=1, t=0, with exactly the nine frozen inputs in graph order. -/
theorem main (hSmooth : SmoothErrMC) (hExact : ExactMu) (hRight : RightLineZ)
    (hTrunc : TruncG) (hShift : ShiftMu) (hLeft : LeftBoundG) (hHoriz : HorizBoundG)
    (hSplit : SplitMu) (hParams : ParamsMu) : MuCore := by
  intro A C1 C X0 hA hC1 hC hInv hBox
  obtain ⟨δ0, hδ, hδhalf, C0, hbox⟩ := hBox
  have hC0 : 0 ≤ C0 := (norm_nonneg (invZ 1)).trans
    (hbox 1 (by simp; linarith) (by norm_num) (by norm_num)).2
  obtain ⟨K, XP, HP⟩ := hParams A C1 C δ0 C0 hA hC1 hC hδ hC0
  refine ⟨K, max X0 XP, ?_⟩
  intro X hX
  have hXX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hXXP : XP ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3,hq,hh,hh1,hT,hTX,ha,ha2,hs,hsδ,hs1,herr⟩ := HP X hXXP
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hsa : sig1 1 X ≤ alp X := by linarith
  have hT0 : 0 ≤ Tp A C1 X := hT.le
  have hrect := hSplit A C1 C X0 δ0 C0 hInv hbox X hXX0 hq
    (sig1 1 X) (alp X) (Tp A C1 X) hsδ (le_refl _) hsa ha2 hT0 (by linarith)
  have memrect (u v : ℝ) (hu : sig1 1 X ≤ u) (hua : u ≤ alp X)
      (hv : -Tp A C1 X ≤ v) (hvT : v ≤ Tp A C1 X) :
      (u:ℂ)+(v:ℂ)*I ∈ Set.uIcc (sig1 1 X) (alp X) ×ℂ
        Set.uIcc (-Tp A C1 X) (Tp A C1 X) := by
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hsa,
      Set.uIcc_of_le (by linarith : -Tp A C1 X ≤ Tp A C1 X)]
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      zero_mul, sub_self, add_zero, add_im, mul_im, mul_one, zero_add] using
      (show u ∈ Set.Icc (sig1 1 X) (alp X) ∧
        v ∈ Set.Icc (-Tp A C1 X) (Tp A C1 X) from ⟨⟨hu,hua⟩,⟨hv,hvT⟩⟩)
  have hshift := hShift (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)
    (by linarith) hsa hh hX0 hT0 (fun s hs => (hrect s hs).1)
  let B := max C0 (C*Real.log X^C1)
  have hleft := hLeft invZ (sig1 1 X) (hp A X) X (Tp A C1 X) B
    hs (by linarith) hh hh1 hX0 hT0 (fun v hv hvT =>
      (hrect _ (memrect _ _ (le_refl _) hsa hv hvT)).2)
  have hhoriz := hHoriz invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X) B
    hs hsa ha2 hh hh1 hX1 (fun u hu hua => ⟨
      (hrect _ (memrect u _ hu hua (le_refl _) (by linarith))).2,
      (hrect _ (memrect u _ hu hua (by linarith) (le_refl _))).2⟩)
  obtain ⟨hcont,hbound⟩ := hRight (alp X) ha
  have htrunc := hTrunc invZ (alp X) (hp A X) X (Tp A C1 X)
    (1+1/(alp X-1)) (by linarith) ha2 hh hh1 hX0 hT hcont hbound
  let χ : DirichletCharacter ℂ 1 := 1
  have hexact := hExact χ (alp X) (hp A X) X ha ha2 hh hh1 hX0
  rw [← hexact] at htrunc
  have hsmooth := hSmooth 1 χ 0 (hp A X) X hh hX0
  have hc : 0 ≤ 1/(2*Real.pi) := by positivity
  have hnorm : ‖((1/(2*Real.pi):ℝ):ℂ)‖ = 1/(2*Real.pi) := Complex.norm_of_nonneg hc
  have hside : ‖((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖ ≤
      1/(2*Real.pi)*(16*Real.pi*B*X^(sig1 1 X)/(hp A X)+
        32*(alp X-sig1 1 X)*B*X^(alp X)/(hp A X*(1+(Tp A C1 X)^2))) := by
    rw [norm_mul, hnorm, hshift]
    calc
      _ ≤ 1/(2*Real.pi)*(‖vertG invZ (sig1 1 X) (hp A X) X (Tp A C1 X)‖+
        ‖I*horizG invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hc
      _ = 1/(2*Real.pi)*(‖vertG invZ (sig1 1 X) (hp A X) X (Tp A C1 X)‖+
        ‖horizG invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)‖) := by
          rw [norm_mul, norm_I, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hleft hhoriz) hc
  have hpre : ‖pre χ 0 X‖ ≤ err (hp A X) (Tp A C1 X) (alp X) (sig1 1 X) B X := by
    calc
      ‖pre χ 0 X‖ ≤ ‖pre χ 0 X-smo χ 0 (hp A X) X‖+‖smo χ 0 (hp A X) X‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (hp A X*X+1)+‖smo χ 0 (hp A X) X‖ := add_le_add hsmooth (le_refl _)
      _ ≤ (hp A X*X+1)+
          (‖smo χ 0 (hp A X) X-((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖+
           ‖((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖) :=
        add_le_add (le_refl _) (norm_le_norm_sub_add _ _)
      _ ≤ _ := by dsimp [err]; linarith
  have hχ (n : ℕ) : χ (n : ZMod 1) = 1 := by
    have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hn, map_one]
  have hpre_eq : pre χ 0 X = ∑ n ∈ Icc 1 ⌊X⌋₊, ((ArithmeticFunction.moebius n:ℤ):ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mc, ofReal_zero, zero_mul, neg_zero, cpow_zero, mul_one, hχ]
  rw [← hpre_eq]
  exact hpre.trans herr
end MuCore755
end SourceMuCore755


-- 原模块 MuParamsBounds755
section SourceMuParamsBounds755
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma pow_mul (x a b : ℝ) (hx : 0 < x) : x ^ a * x ^ b = x ^ (a+b) :=
  (Real.rpow_add hx a b).symm

lemma denominator_bounds (L : ℝ) (hL : 3 ≤ L) :
    let D := 10.5 * Real.log 3 + 61.5 * (L + Real.log 3) ^ (2/3:ℝ) *
      Real.log (L + Real.log 3) ^ (1/3:ℝ)
    L ^ (2/3:ℝ) ≤ D ∧ D ≤ 300 * L ^ (5/6:ℝ) := by
  let z := L + Real.log 3
  have hL0 : 0 < L := by linarith
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl3u : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    norm_num at this ⊢; exact this
  have hz3 : 3 ≤ z := by dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hzL : L ≤ z := by dsimp [z]; linarith
  have hzu : z ≤ 2*L := by dsimp [z]; linarith
  have hw1 : 1 ≤ Real.log z := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ Real.log z := Real.log_le_log (Real.exp_pos _) (by
        have := Real.exp_one_lt_d9; linarith)
  have hw : Real.log z ≤ 2 * z ^ (1/2:ℝ) := by
    have := Real.log_le_rpow_div hz0.le (by norm_num : (0:ℝ)<1/2)
    linarith
  have htwo (r : ℝ) (hr : r ≤ 1) : (2:ℝ)^r ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hr
  have hw13 : Real.log z ^ (1/3:ℝ) ≤ 2 * z ^ (1/6:ℝ) := by
    calc
      _ ≤ (2*z^(1/2:ℝ))^(1/3:ℝ) :=
        Real.rpow_le_rpow (by linarith) hw (by norm_num)
      _ = (2:ℝ)^(1/3:ℝ) * z^(1/6:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hz0.le]
        norm_num
      _ ≤ 2 * z^(1/6:ℝ) := mul_le_mul_of_nonneg_right (htwo _ (by norm_num)) (by positivity)
  have hz56 : z^(5/6:ℝ) ≤ 2*L^(5/6:ℝ) := by
    calc
      _ ≤ (2*L)^(5/6:ℝ) := Real.rpow_le_rpow hz0.le hzu (by norm_num)
      _ = (2:ℝ)^(5/6:ℝ)*L^(5/6:ℝ) := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ 2*L^(5/6:ℝ) := mul_le_mul_of_nonneg_right (htwo _ (by norm_num)) (by positivity)
  have hp : z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ 4*L^(5/6:ℝ) := by
    calc
      _ ≤ z^(2/3:ℝ)*(2*z^(1/6:ℝ)) := mul_le_mul_of_nonneg_left hw13 (by positivity)
      _ = 2*z^(5/6:ℝ) := by rw [show (5/6:ℝ)=2/3+1/6 by norm_num, Real.rpow_add hz0]; ring
      _ ≤ 4*L^(5/6:ℝ) := by linarith
  have hL56 : 1 ≤ L^(5/6:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  change L^(2/3:ℝ) ≤ 10.5*Real.log 3 + 61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ∧
    10.5*Real.log 3 + 61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ 300*L^(5/6:ℝ)
  constructor
  · have hbase : L^(2/3:ℝ) ≤ z^(2/3:ℝ) := Real.rpow_le_rpow hL0.le hzL (by norm_num)
    have hw13l : 1 ≤ Real.log z^(1/3:ℝ) := Real.one_le_rpow hw1 (by norm_num)
    have hprod := mul_le_mul_of_nonneg_left hw13l (Real.rpow_nonneg hz0.le (2/3:ℝ))
    nlinarith [Real.rpow_nonneg hz0.le (2/3:ℝ)]
  · nlinarith

lemma log_power_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, b * Real.log L ≤ L^(1/6:ℝ)/1200 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).bound
    (by positivity : (0:ℝ)<1/(1200*b))
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] at h
  have hb0 : b ≠ 0 := ne_of_gt hb
  calc
    b * Real.log L ≤ b * (1/(1200*b)*L^(1/6:ℝ)) := mul_le_mul_of_nonneg_left h hb.le
    _ = L^(1/6:ℝ)/1200 := by field_simp

lemma shifted_power_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop,
      (Real.exp L) ^ (sig1 1 (Real.exp L)) ≤ Real.exp L * L ^ (-b) := by
  filter_upwards [log_power_eventually b hb, eventually_ge_atTop (3:ℝ)] with L hsmall hL
  let D := 10.5 * Real.log 3 + 61.5 * (L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
  obtain ⟨hDl,hDu⟩ := denominator_bounds L hL
  change L^(2/3:ℝ) ≤ D at hDl
  change D ≤ 300*L^(5/6:ℝ) at hDu
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hDl
  have hd : dlt 1 (Real.exp L) = 1/D := by
    simp only [dlt, Nat.cast_one, show (1:ℝ)+2=3 by norm_num,
      Real.log_mul (by norm_num : (3:ℝ)≠0) (ne_of_gt (Real.exp_pos L)), Real.log_exp]
    dsimp [D]; ring_nf
  have hsave : b*Real.log L ≤ L/(4*D) := by
    apply (le_div_iff₀ (by positivity : 0<4*D)).2
    calc
      b*Real.log L*(4*D) ≤ (L^(1/6:ℝ)/1200)*(4*(300*L^(5/6:ℝ))) := by
        gcongr
      _ = L := by
        rw [show (5/6:ℝ)=1-1/6 by norm_num, Real.rpow_sub hL0, Real.rpow_one]
        field_simp; ring
  rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp,
    Real.rpow_def_of_pos hL0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [sig1]
  rw [hd]
  calc
    L * (1 - 1 / D / 4) = L - L/(4*D) := by ring
    _ ≤ L - b*Real.log L := by linarith
    _ = L + Real.log L * -b := by ring
end MuParams755
end SourceMuParamsBounds755


-- 原模块 MuParamsError755
section SourceMuParamsError755
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma error_bound (A C1 C C0 L : ℝ) (hA : 0 < A) (hC1 : 0 ≤ C1)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hL : 3 ≤ L)
    (hsmall : L^A ≤ Real.exp L)
    (hsig : 3/4 ≤ sig1 1 (Real.exp L))
    (hsig1 : sig1 1 (Real.exp L) < 1)
    (hsave : (Real.exp L)^(sig1 1 (Real.exp L)) ≤
      Real.exp L * L^(-(2*A+C1+1))) :
    err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp (Real.exp L))
      (sig1 1 (Real.exp L)) (max C0 (C * Real.log (Real.exp L)^C1)) (Real.exp L) ≤
      (194 + (16*Real.pi+192)*(C+C0)) * Real.exp L * Real.log (Real.exp L)^(-A) := by
  let X := Real.exp L
  let h := L^(-A)
  let T := L^(2*A+C1+1)
  let a := 1+1/L
  let s := sig1 1 X
  let B := max C0 (C*L^C1)
  let Q := C+C0
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hX0 : 0 < X := Real.exp_pos _
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have ha : 1 < a := by
    have : 0 < 1/L := by positivity
    dsimp [a]; linarith
  have ha2 : a ≤ 2 := by
    have hd : 1/L ≤ 1 := (div_le_iff₀ hL0).2 (by simpa using hL1)
    dsimp [a]; linarith
  have hs : 0 ≤ s := by dsimp [s,X]; linarith
  have has : 0 ≤ a-s := by dsimp [s,X]; linarith
  have has2 : a-s ≤ 2 := by linarith
  have hB0 : 0 ≤ B := le_trans hC0 (le_max_left _ _)
  have hB : B ≤ Q*L^C1 := by
    have hpow := Real.one_le_rpow hL1 hC1
    apply max_le
    · dsimp [Q]
      nlinarith [Real.rpow_pos_of_pos hL0 C1]
    · dsimp [Q]
      nlinarith [Real.rpow_pos_of_pos hL0 C1]
  have hXa : X^a ≤ 3*X := by
    have heq : X^a = X*Real.exp 1 := by
      dsimp [X,a]
      rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
      rw [show L*(1+1/L)=L+1 by field_simp]
      exact Real.exp_add _ _
    rw [heq]
    have := Real.exp_one_lt_d9
    nlinarith
  have hM : 1+1/(a-1) ≤ 2*L := by
    have heq : 1/(a-1)=L := by dsimp [a]; field_simp; ring
    rw [heq]; linarith
  have hXh : 1 ≤ X*h := by
    dsimp [h]
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).2 (by dsimp [X]; simpa using hsmall)
  have hhT : h*h*T = L^(C1+1) := by
    dsimp [h,T]
    rw [pow_mul L _ _ hL0, pow_mul L _ _ hL0]
    congr 1; ring
  have hhTl : L ≤ h*h*T := by
    rw [hhT]
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(C1+1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have et : 32*(1+1/(a-1))*X^a/(h*T) ≤ 192*X*h := by
    apply (div_le_iff₀ (mul_pos hh0 hT0)).2
    calc
      _ ≤ 32*(2*L)*(3*X) := by gcongr
      _ = 192*X*L := by ring
      _ ≤ 192*X*(h*h*T) := mul_le_mul_of_nonneg_left hhTl (by positivity)
      _ = _ := by ring
  have hleftpow : (Q*L^C1)*(X*L^(-(2*A+C1+1)))/h ≤ Q*X*h := by
    have heq : L^C1*L^(-(2*A+C1+1))/h = h/L := by
      dsimp [h]
      rw [pow_mul L _ _ hL0, ← Real.rpow_sub hL0]
      calc
        _ = L^(-A-1) := by congr 1; ring
        _ = L^(-A)/L := by rw [Real.rpow_sub hL0, Real.rpow_one]
    calc
      _ = Q*X*(L^C1*L^(-(2*A+C1+1))/h) := by ring
      _ = Q*X*(h/L) := by rw [heq]
      _ ≤ Q*X*h := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_iff₀ hL0).2 (by nlinarith)
  have el : 16*Real.pi*B*X^s/h ≤ 16*Real.pi*Q*X*h := by
    calc
      _ ≤ 16*Real.pi*(Q*L^C1)*(X*L^(-(2*A+C1+1)))/h := by
        gcongr
      _ = 16*Real.pi*((Q*L^C1)*(X*L^(-(2*A+C1+1)))/h) := by ring
      _ ≤ 16*Real.pi*(Q*X*h) := mul_le_mul_of_nonneg_left hleftpow (by positivity)
      _ = _ := by ring
  have hden : L^C1 ≤ h*h*T^2 := by
    have heq : h*h*T^2 = L^(2*A+2*C1+2) := by
      dsimp [h,T]
      rw [← Real.rpow_natCast T 2]
      dsimp [T]
      rw [← Real.rpow_mul hL0.le, pow_mul L _ _ hL0, pow_mul L _ _ hL0]
      congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have eh : 32*(a-s)*B*X^a/(h*(1+T^2)) ≤ 192*Q*X*h := by
    apply (div_le_iff₀ (by positivity : 0<h*(1+T^2))).2
    calc
      _ ≤ 32*2*(Q*L^C1)*(3*X) := by gcongr
      _ = 192*Q*X*L^C1 := by ring
      _ ≤ 192*Q*X*(h*h*T^2) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ 192*Q*X*(h*h*(1+T^2)) := by gcongr; nlinarith
      _ = _ := by ring
  have hc : 0 ≤ 1/(2*Real.pi) := by positivity
  have hc1 : 1/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).2
    have := Real.pi_gt_three; linarith
  have es : h*X+1 ≤ 2*X*h := by linarith
  simp only [err, hp, Tp, alp, Real.log_exp]
  change (h*X+1)+32*(1+1/(a-1))*X^a/(h*T)+
    1/(2*Real.pi)*(16*Real.pi*B*X^s/h+32*(a-s)*B*X^a/(h*(1+T^2))) ≤
      (194+(16*Real.pi+192)*Q)*X*h
  calc
    _ ≤ 2*X*h + 192*X*h + 1/(2*Real.pi)*(16*Real.pi*Q*X*h+192*Q*X*h) := by gcongr
    _ ≤ 2*X*h + 192*X*h + 1*(16*Real.pi*Q*X*h+192*Q*X*h) := by gcongr
    _ = _ := by ring
end MuParams755
end SourceMuParamsError755


-- 原模块 MuParams755
section SourceMuParams755
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics

/-- Line 867 at q=1: every conjunct of the frozen ParamsMu. -/
theorem main : ParamsMu := by
  intro A C1 C δ0 C0 hA hC1 hC hδ hC0
  have hb : 0 < 2*A+C1+1 := by linarith
  have hT := (isLittleO_rpow_exp_atTop (2*A+C1+1)).bound (by norm_num : (0:ℝ)<1)
  have hh := (isLittleO_rpow_exp_atTop A).bound (by norm_num : (0:ℝ)<1)
  have hδlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).eventually_ge_atTop
    (1/(4*δ0))
  have hev : ∀ᶠ L : ℝ in atTop,
      3 ≤ Real.exp L ∧ 1 ≤ Real.log (Real.exp L)^A ∧
      0 < hp A (Real.exp L) ∧ hp A (Real.exp L) ≤ 1 ∧
      0 < Tp A C1 (Real.exp L) ∧ Tp A C1 (Real.exp L) ≤ Real.exp L ∧
      1 < alp (Real.exp L) ∧ alp (Real.exp L) ≤ 2 ∧
      3/4 ≤ sig1 1 (Real.exp L) ∧ 1-δ0 ≤ sig1 1 (Real.exp L) ∧ sig1 1 (Real.exp L) < 1 ∧
      err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp (Real.exp L))
        (sig1 1 (Real.exp L)) (max C0 (C*Real.log (Real.exp L)^C1)) (Real.exp L) ≤
        (194+(16*Real.pi+192)*(C+C0))*Real.exp L*Real.log (Real.exp L)^(-A) := by
    filter_upwards [hT, hh, hδlarge, shifted_power_eventually (2*A+C1+1) hb,
      eventually_ge_atTop (3:ℝ)] with L hT hh hδlarge hsave hL
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hT' : L^(2*A+C1+1) ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] using hT
    have hh' : L^A ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] using hh
    let D := 10.5*Real.log 3+61.5*(L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
    have hDl : L^(2/3:ℝ) ≤ D := (denominator_bounds L hL).1
    have hD1 : 1 ≤ D := (Real.one_le_rpow hL1 (by norm_num)).trans hDl
    have hD0 : 0 < D := by linarith
    have hd : dlt 1 (Real.exp L) = 1/D := by
      simp only [dlt, Nat.cast_one, show (1:ℝ)+2=3 by norm_num,
        Real.log_mul (by norm_num : (3:ℝ)≠0) (ne_of_gt (Real.exp_pos L)), Real.log_exp]
      dsimp [D]; ring
    have hdpos : 0 < dlt 1 (Real.exp L) := by rw [hd]; positivity
    have hd1 : dlt 1 (Real.exp L) ≤ 1 := by
      rw [hd]; exact (div_le_iff₀ hD0).2 (by simpa using hD1)
    have hdd : dlt 1 (Real.exp L)/4 ≤ δ0 := by
      rw [hd]
      have hbd : 1/(4*δ0) ≤ D := hδlarge.trans hDl
      have hprod := (div_le_iff₀ (by positivity : 0<4*δ0)).mp hbd
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).2
      apply (div_le_iff₀ hD0).2
      nlinarith
    have hs : 3/4 ≤ sig1 1 (Real.exp L) := by dsimp [sig1]; linarith
    have hsδ : 1-δ0 ≤ sig1 1 (Real.exp L) := by dsimp [sig1]; linarith
    have hs1 : sig1 1 (Real.exp L) < 1 := by dsimp [sig1]; linarith
    have ha1 : 1 < alp (Real.exp L) := by
      simp only [alp,Real.log_exp]
      have : 0 < 1/L := by positivity
      linarith
    have ha2 : alp (Real.exp L) ≤ 2 := by
      simp only [alp,Real.log_exp]
      have hd : 1/L ≤ 1 := (div_le_iff₀ hL0).2 (by simpa using hL1)
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ha1, ha2, hs, hsδ, hs1,
      error_bound A C1 C C0 L hA hC1 hC hC0 hL hh' hs hs1 hsave⟩
    · have := Real.add_one_le_exp L; linarith
    · simpa only [Real.log_exp] using Real.one_le_rpow hL1 hA.le
    · simpa only [hp,Real.log_exp] using Real.rpow_pos_of_pos hL0 (-A)
    · simpa only [hp,Real.log_exp] using Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith : -A≤0)
    · simpa only [Tp,Real.log_exp] using Real.rpow_pos_of_pos hL0 (2*A+C1+1)
    · simpa only [Tp,Real.log_exp] using hT'
  obtain ⟨L0,HL⟩ := eventually_atTop.mp hev
  refine ⟨194+(16*Real.pi+192)*(C+C0), Real.exp L0, ?_⟩
  intro X hX
  have hx0 : 0 < X := (Real.exp_pos L0).trans_le hX
  have hlog : L0 ≤ Real.log X := by
    calc
      L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L0) hX
  simpa only [Real.exp_log hx0] using HL (Real.log X) hlog
end MuParams755
end SourceMuParams755


-- 原模块 Params741
section SourceParams741
namespace Params741
open ArcsMSCore ArcsMSInvL

/-- Explicit witnesses also work at A = 0. -/
theorem explicit_params (A : ℝ) (hA : 0 ≤ A) (X : ℝ) (hX : 8 ≤ X)
    (q : ℕ) (hq : 1 ≤ q) (hqpow : (q : ℝ) ≤ Real.log X ^ A) :
    0 < dlt q X ∧ dlt q X ≤ 1 / 10 ∧
    8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤
      (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * Real.log X ^ (5 : ℝ) ∧
    1 + 4 / dlt q X ≤
      (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * Real.log X ^ (5 : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  let L := Real.log X
  let Q := Real.log ((q : ℝ) + 2)
  let T := Real.log (3 * X)
  let D := (10.5 : ℝ) * Q + 61.5 * T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ)
  have he2 : Real.exp 2 < (8 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hep := Real.exp_pos (1 : ℝ)
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [heq]
    nlinarith
  have hL2 : 2 ≤ L := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hLp : 0 < L := by linarith
  have hQ1 : 1 ≤ Q := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((q : ℝ) + 2) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hQp : 0 < Q := by linarith
  have hTL : L ≤ T := Real.log_le_log hXpos (by linarith)
  have hT2 : 2 ≤ T := le_trans hL2 hTL
  have hTp : 0 < T := by linarith
  have hlogTp : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hTp]
  have hmix : T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) ≤ T := by
    calc
      T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) ≤
          T ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogTp hlogT (by norm_num))
          (Real.rpow_nonneg hTp.le _)
      _ = T := by rw [← Real.rpow_add hTp]; norm_num
  have hmixpos : 0 ≤ T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) := by positivity
  have hD10 : 10 ≤ D := by dsimp [D]; nlinarith
  have hDp : 0 < D := by linarith
  have hDupper : D ≤ (123 / 2 : ℝ) * Hq q X := by
    change 10.5 * Q + 61.5 * T ^ (2 / 3 : ℝ) * Real.log T ^ (1 / 3 : ℝ) ≤
      (123 / 2 : ℝ) * (Q + T)
    nlinarith
  have hdpos : 0 < dlt q X := by change 0 < 1 / D; positivity
  have hdsmall : dlt q X ≤ 1 / 10 := by
    change 1 / D ≤ 1 / 10
    exact one_div_le_one_div_of_le (by norm_num) hD10
  have hH : 1 ≤ Hq q X := by change 1 ≤ Q + T; linarith
  have hHp : 0 < Hq q X := by linarith
  have hzD : 1 + 4 / dlt q X = 1 + 4 * D := by
    change 1 + 4 / (1 / D) = 1 + 4 * D
    simp
  have hZ1 : 1 ≤ 1 + 4 / dlt q X := by
    have hh : 0 ≤ 4 / dlt q X := by positivity
    linarith
  have hZ : 1 + 4 / dlt q X ≤ 247 * Hq q X := by rw [hzD]; linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hlogq : Real.log (q : ℝ) ≤ A * Real.log L := by
    have hh := Real.log_le_log hqpos hqpow
    rwa [Real.log_rpow hLp] at hh
  have hQupper : Q ≤ Real.log 3 + Real.log (q : ℝ) := by
    calc Real.log ((q : ℝ) + 2) ≤ Real.log (3 * (q : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + Real.log (q : ℝ) :=
        Real.log_mul (by norm_num) (ne_of_gt hqpos)
  have hTeq : T = Real.log 3 + L := Real.log_mul (by norm_num) (ne_of_gt hXpos)
  have hlogL : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLp]
  have hAL : A * Real.log L ≤ A * L := mul_le_mul_of_nonneg_left hlogL hA
  have hHL : Hq q X ≤ (A + 3) * L := by
    change Q + T ≤ (A + 3) * L
    rw [hTeq]
    nlinarith
  have hbig : 8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤
      (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * Real.log X ^ (5 : ℝ) := by
    calc
      8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 ≤
          8 * (400 * Hq q X) ^ 2 * (247 * Hq q X) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hZ 3) (by positivity)
      _ = (8 * 400 ^ 2 * 247 ^ 3) * Hq q X ^ 5 := by ring
      _ ≤ (8 * 400 ^ 2 * 247 ^ 3) * ((A + 3) * L) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHp.le hHL 5) (by norm_num)
      _ = (8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5) * L ^ 5 := by ring
      _ = _ := by norm_num [L, Real.rpow_natCast]
  have hU1 : 1 ≤ (400 * Hq q X) ^ 2 := by nlinarith [sq_nonneg (400 * Hq q X - 1)]
  have hZ3 : 1 + 4 / dlt q X ≤ (1 + 4 / dlt q X) ^ 3 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hZ1) (sq_nonneg (1 + 4 / dlt q X))
    nlinarith [sq_nonneg (1 + 4 / dlt q X - 1)]
  have hZ3p : 0 ≤ (1 + 4 / dlt q X) ^ 3 := by positivity
  have hsmall : 1 + 4 / dlt q X ≤
      8 * (400 * Hq q X) ^ 2 * (1 + 4 / dlt q X) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hU1 hZ3p
    nlinarith
  exact ⟨hdpos, hdsmall, hbig, hsmall.trans hbig⟩

theorem params : ParamsInvL := by
  intro A hA
  refine ⟨5, 8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5, 8, le_rfl, ?_⟩
  intro X hX q hq hqpow
  exact explicit_params A hA.le X hX q hq hqpow

end Params741
end SourceParams741


-- 原模块 RevSplit743
section SourceRevSplit743
/-!
Reviewer's local kernel check of the n87 written proof of SplitMu (n82): the height split at
|Im s| = 11, the box premise below, InvLAt at q = 1 with the trivial character above, and
`DirichletCharacter.LFunction_modOne_eq` to pass from `L(·, χ mod 1)` to `riemannZeta`.
-/

namespace RevSplit743

open ArcsMS ArcsMSCore ArcsMSChain Complex

theorem splitMu : ArcsMSChain.SplitMu := by
  unfold ArcsMSChain.SplitMu
  intro A C1 C X0 δ0 C0 hInv hBox X hX hLA σ₁ α T hd0 hdl hσα hα2 hT0 hT2X s hs
  unfold InvLAt at hInv
  rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
  obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hs
  have habs : |s.im| ≤ T := abs_le.mpr ⟨him1, him2⟩
  by_cases h11 : |s.im| ≤ 11
  · obtain ⟨hz, hb⟩ := hBox s (by linarith) (by linarith) h11
    exact ⟨hz, le_trans hb (le_max_left _ _)⟩
  · replace h11 : 11 < |s.im| := not_le.mp h11
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log X ^ A := by rw [Nat.cast_one]; exact hLA
    obtain ⟨hL, hLb⟩ := hInv X hX 1 (1 : DirichletCharacter ℂ 1) hq s.re s.im (by linarith) h11.le
      (by linarith)
    rw [Complex.re_add_im, DirichletCharacter.LFunction_modOne_eq] at hL hLb
    have hs1 : s ≠ 1 := by
      rintro rfl
      norm_num at h11
    refine ⟨fun _ => hL, ?_⟩
    have hinv : invZ s = (riemannZeta s)⁻¹ := by
      rw [invZ, Function.update_of_ne hs1]
    rw [hinv]
    exact le_trans hLb (le_max_right _ _)

end RevSplit743
end SourceRevSplit743


-- 原模块 RightLineZ748
section SourceRightLineZ748
/-!
# unit: RightLineZ (n78, the paper line 863 at `q = 1`) through the gate, from FarRight (n71)

For `α > 1` and every real `v`, `s = α + iv` has `Re s > 1`, so `s ≠ 1` and `invZ s = ζ(s)⁻¹`.
Continuity: `ζ` is differentiable off `1` (`differentiableAt_riemannZeta`) and non-zero on `Re s > 1`
(`riemannZeta_ne_zero_of_one_lt_re`). Bound: `FarRight` (n71) for the character mod `1`, whose `L`-function is `ζ`
(`DirichletCharacter.LFunction_modOne_eq`), gives `‖ζ(s)⁻¹‖ ≤ 1 + 1/(Re s - 1) = 1 + 1/(α - 1)`.
-/

open Complex

namespace RightLineZ748

open ArcsMSCore ArcsMSChain ArcsMSInvL

/-- **RightLineZ** (n78) from `FarRight` (n71). -/
theorem main (hF : FarRight) : RightLineZ := by
  intro α hα
  have hs : ∀ v : ℝ, 1 < ((α : ℂ) + (v : ℂ) * I).re := by
    intro v
    simpa using hα
  have hne1 : ∀ v : ℝ, ((α : ℂ) + (v : ℂ) * I) ≠ 1 := by
    intro v e
    have hre := congrArg Complex.re e
    simp at hre
    linarith
  have heq : ∀ v : ℝ, invZ ((α : ℂ) + (v : ℂ) * I) = (riemannZeta ((α : ℂ) + (v : ℂ) * I))⁻¹ := by
    intro v
    rw [invZ, Function.update_of_ne (hne1 v)]
  refine ⟨?_, ?_⟩
  · have hfun : (fun v : ℝ => invZ ((α : ℂ) + (v : ℂ) * I)) =
        fun v : ℝ => (riemannZeta ((α : ℂ) + (v : ℂ) * I))⁻¹ := funext heq
    rw [hfun]
    have hlin : Continuous (fun v : ℝ => (α : ℂ) + (v : ℂ) * I) := by fun_prop
    have hz : Continuous (fun v : ℝ => riemannZeta ((α : ℂ) + (v : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      exact ContinuousAt.comp (f := fun v : ℝ => (α : ℂ) + (v : ℂ) * I) (g := riemannZeta)
        (differentiableAt_riemannZeta (hne1 v)).continuousAt hlin.continuousAt
    exact hz.inv₀ (fun v => riemannZeta_ne_zero_of_one_lt_re (hs v))
  · intro v
    rw [heq v]
    obtain ⟨_, hb⟩ := hF 1 (1 : DirichletCharacter ℂ 1) ((α : ℂ) + (v : ℂ) * I) (hs v)
    rw [DirichletCharacter.LFunction_modOne_eq] at hb
    simpa using hb

end RightLineZ748
end SourceRightLineZ748


-- 原模块 Roots748
section SourceRoots748
/-!
# unit: the roots Mstt (n7) and MuKF (n10) from their frozen pieces

Proofs of the two roots only, by modus ponens from the frozen statements; no piece is proved here.
The bodies are those of `Roots731.lean` (attached to n7, reviewed in unit), under a fresh namespace,
importing only the frozen `MsChain` (hence `MsCore`, `MsPlan`, `MsTargets`, `MsDefs`).

* `mstt_root`: frozen `Mstt` (n7) from `InvL` (n26), `SmallT` (n72), `CoreMC` (n68), `PartSumHalf` (n70),
 `MsttAssembly` (n74).
* `muKF_root`: frozen `MuKF` (n10) from `InvL` (n26), `BoxZeta` (n81), `MuCore` (n79), `MuAssembly` (n77),
 through `invL_unpack` (frozen `InvL` gives `InvLAt` with the same `δ`) and `invLAt_pos` (sign normalization).
-/

namespace Roots748

open ArcsMS ArcsMSCore ArcsMSChain Complex

/-- n7 from its five pieces. -/
theorem mstt_root (hI : ArcsMSPlan.InvL) (hS : SmallT) (hC : CoreMC) (hP : PartSumHalf)
    (hA : MsttAssembly) : Mstt :=
  hA hI hS hC hP

/-- Frozen `InvL` (n26) gives the package `InvLAt` with the same `δ`. -/
theorem invL_unpack (hI : ArcsMSPlan.InvL) (hK : KhaleZF) (hF : FordHurwitz) (A : ℝ) (hA : 0 < A) :
    ∃ C1 C X0 : ℝ, InvLAt A C1 C X0 := by
  obtain ⟨C1, C, X0, H⟩ := hI hK hF A hA
  refine ⟨C1, C, X0, ?_⟩
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  exact H X hX q χ hq (dlt q X) rfl σ τ h1 h2 h3

/-- Sign normalization: `C1 ≥ 0`, `C ≥ 1`, `X ≥ 3` (so `log X ≥ 1`). -/
theorem invLAt_pos {A C1 C X0 : ℝ} (H : InvLAt A C1 C X0) :
    InvLAt A (max C1 0) (max C 1) (max X0 3) := by
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hne, hb⟩ := H X hX0 q χ hq σ τ h1 h2 h3
  refine ⟨hne, le_trans hb ?_⟩
  have hL1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he
  have hpow : Real.log X ^ C1 ≤ Real.log X ^ (max C1 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hpos : 0 < Real.log X ^ C1 := Real.rpow_pos_of_pos (by linarith) _
  have hpos' : 0 < Real.log X ^ (max C1 0) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt 0 C with hC | hC
  · calc C * Real.log X ^ C1 ≤ C * Real.log X ^ (max C1 0) := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ max C 1 * Real.log X ^ (max C1 0) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos'.le
  · have hneg : C * Real.log X ^ C1 < 0 := mul_neg_of_neg_of_pos hC hpos
    have hnn : 0 ≤ max C 1 * Real.log X ^ (max C1 0) :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hpos'.le
    linarith

/-- n10 from its four pieces. -/
theorem muKF_root (hI : ArcsMSPlan.InvL) (hB : BoxZeta) (hC : MuCore) (hM : MuAssembly) : MuKF := by
  intro hK hF A hA
  obtain ⟨C1, C, X0, H⟩ := invL_unpack hI hK hF A hA
  obtain ⟨K, X1, hb⟩ := hC A (max C1 0) (max C 1) (max X0 3) hA (le_max_right _ _)
    (le_trans zero_le_one (le_max_right _ _)) (invLAt_pos H) hB
  exact hM A K X1 hA hb

end Roots748
end SourceRoots748


-- 原模块 ShiftG747
section SourceShiftG747
namespace MSShift747

open ArcsMSCore ArcsMSChain Complex Set

/-- The Mellin factors are holomorphic at every point of the right half-plane. -/
theorem differentiableAt_weight (h y : ℝ) (hh : 0 < h) (hy : 0 < y)
    (s : ℂ) (hs0 : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z * ker h z) s := by
  have hs : s ≠ 0 := by
    intro he
    rw [he] at hs0
    simp at hs0
  have hs1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hbase : ((1 + h : ℝ) : ℂ) ≠ 0 := by
    have hb : (1 + h : ℝ) ≠ 0 := by linarith
    exact_mod_cast hb
  have dy : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hy')
  have dn : DifferentiableAt ℂ
      (fun z : ℂ => ((1 + h : ℝ) : ℂ) ^ (z + 1) - 1) s :=
    ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow
      (Or.inl hbase)).sub (differentiableAt_const 1)
  have dd : DifferentiableAt ℂ (fun z : ℂ => (h : ℂ) * z * (z + 1)) s := by
    fun_prop
  have dk : DifferentiableAt ℂ (ker h) s := by
    unfold ker
    exact dn.div dd (mul_ne_zero (mul_ne_zero hh' hs) hs1)
  exact dy.mul dk

/-- Line 867: Cauchy's theorem, with bottom minus top horizontal integrals. -/
theorem shiftG : ShiftG := by
  intro G σ₁ α h y T hσ₁ hσα hh hy hT hG
  have hrect : DifferentiableOn ℂ (FG G h y)
      (Set.uIcc (⟨σ₁, -T⟩ : ℂ).re (⟨α, T⟩ : ℂ).re ×ℂ
        Set.uIcc (⟨σ₁, -T⟩ : ℂ).im (⟨α, T⟩ : ℂ).im) := by
    intro s hs
    have hsG : s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) := hs
    have hre := (mem_reProdIm.mp hsG).1
    rw [uIcc_of_le hσα] at hre
    have dw := differentiableAt_weight h y hh hy s (by linarith [hre.1])
    have dg : DifferentiableWithinAt ℂ
        (fun z : ℂ => G z * ((y : ℂ) ^ z * ker h z))
        (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) s :=
      (hG s hsG).mul dw.differentiableWithinAt
    change DifferentiableWithinAt ℂ
      (fun z : ℂ => G z * (y : ℂ) ^ z * ker h z) _ s
    simpa only [mul_assoc] using dg
  have key := integral_boundary_rect_eq_zero_of_differentiableOn
    (FG G h y) ⟨σ₁, -T⟩ ⟨α, T⟩ hrect
  dsimp only at key
  simp only [smul_eq_mul] at key
  unfold vertG horizG
  linear_combination (-I) * key +
    ((∫ v in -T..T, FG G h y ((α : ℂ) + (v : ℂ) * I)) -
      ∫ v in -T..T, FG G h y ((σ₁ : ℂ) + (v : ℂ) * I)) * Complex.I_sq

end MSShift747
end SourceShiftG747


-- 原模块 SmoothErrMS745
section SourceSmoothErrMS745
/-!
# Mellin, unit: C1 `SmoothErrMC` (node n52), the paper line 863

For every `q : ℕ` (including `q = 0`), every `χ : DirichletCharacter ℂ q`, real `t`, `h > 0`, `y > 0`:
`‖pre χ t y - smo χ t h y‖ ≤ h y + 1`, with `pre`, `smo`, `mc`, `wt` the frozen `ArcsMSCore` objects.
Adapted from ZetaSum `SmoothErr702` (another stage; there the coefficient was `n^{iu}`), under a fresh
namespace with fresh declaration names. The new input is `‖mc χ t n‖ ≤ 1` for `n ≥ 1`:
`|μ(n)| ≤ 1`, `‖χ n‖ ≤ 1` (`DirichletCharacter.norm_le_one`, every modulus), `‖n^{-it}‖ = n^0 = 1`.
* for `1 ≤ n ≤ ⌊y⌋`, `0 < n/y ≤ 1`, so `w_h(n/y) = 1` and those terms of `smo` are those of `pre`;
* the rest of `smo` runs over `n ∈ (⌊y⌋, ⌊(1+h)y⌋]`, each term of norm `≤ 1` (`0 ≤ w_h ≤ 1`);
* there are `⌊(1+h)y⌋ - ⌊y⌋ < (1+h)y - (y - 1) = h y + 1` of them.
-/

namespace ArcsMSC1SE745

open Complex ArcsMSCore

/-- `w_h(x) = 1` for `0 < x ≤ 1`. -/
lemma wt_eq_one {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (hx1 : x ≤ 1) : wt h x = 1 := by
  rw [wt, ite_eq_left hx, max_eq_left (by linarith : 0 ≤ 1 + h - x),
    max_eq_left (by linarith : 0 ≤ 1 - x)]
  have hdiff : 1 + h - x - (1 - x) = h := by ring
  rw [hdiff, div_self hh.ne']

/-- `0 ≤ w_h(x) ≤ 1` for every real `x`. -/
lemma wt_mem_unit {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ wt h x ∧ wt h x ≤ 1 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · rw [wt_eq_one hh hx hx1]
      exact ⟨by norm_num, le_rfl⟩
    · rw [wt, ite_eq_left hx, max_eq_right (by linarith : 1 - x ≤ 0), sub_zero]
      exact ⟨div_nonneg (le_max_right _ _) hh.le,
        (div_le_one hh).2 (max_le (by linarith) hh.le)⟩
  · simp [wt, hx]

/-- `‖μ(n) χ(n) n^{-it}‖ ≤ 1` for `n ≥ 1`, every modulus `q`. -/
lemma mc_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖mc χ t n‖ ≤ 1 := by
  have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hchi : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have hph : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    simp
  rw [mc, norm_mul, norm_mul, hph, mul_one]
  calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
        mul_le_mul hmu hchi (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `⌊y⌋ ≤ ⌊(1+h) y⌋` for `h, y ≥ 0`. -/
lemma floor_le_floor {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) : ⌊y⌋₊ ≤ ⌊(1 + h) * y⌋₊ :=
  Nat.floor_mono (by nlinarith)

/-- The number of tail indices is `< h y + 1`. -/
lemma tail_card_lt {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) < h * y + 1 := by
  rw [Nat.cast_sub (floor_le_floor hh hy)]
  have hup := Nat.floor_le (by positivity : 0 ≤ (1 + h) * y)
  have hlow := Nat.lt_floor_add_one y
  nlinarith

/-- `smo = pre + (tail over (⌊y⌋, ⌊(1+h)y⌋])`. -/
lemma smo_split {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    smo χ t h y = pre χ t y +
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ) := by
  have hfl := floor_le_floor hh.le hy.le
  have hU : Finset.Icc 1 ⌊(1 + h) * y⌋₊ =
      Finset.Icc 1 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hD : Disjoint (Finset.Icc 1 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn hm
    omega
  unfold smo
  rw [hU, Finset.sum_union hD]
  congr 1
  unfold pre
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hny' : (n : ℝ) ≤ y := (Nat.cast_le.mpr hny).trans (Nat.floor_le hy.le)
  rw [wt_eq_one hh (div_pos hn0 hy) ((div_le_one hy).2 hny')]
  simp

/-- The bound by the exact number of tail indices. -/
theorem smoothErr_card {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h)
    (hy : 0 < y) :
    ‖pre χ t y - smo χ t h y‖ ≤ ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
  rw [smo_split χ t hh hy, sub_add_cancel_left, norm_neg]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, ‖mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      have hw := wt_mem_unit hh ((n : ℝ) / y)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1]
      calc ‖mc χ t n‖ * wt h ((n : ℝ) / y) ≤ 1 * 1 :=
            mul_le_mul (mc_norm_le χ t hn0) hw.2 hw.1 zero_le_one
        _ = 1 := one_mul 1
    _ = ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by simp

/-- **C1** `SmoothErrMC` (n52). -/
theorem smoothErrMC : ArcsMSChain.SmoothErrMC := by
  intro q χ t h y hh hy
  exact ((smoothErr_card χ t hh hy).trans_lt (tail_card_lt hh.le hy.le)).le

end ArcsMSC1SE745
end SourceSmoothErrMS745


-- 原模块 Trunc746
section SourceTrunc746
namespace ArcsMSTrunc746

open ArcsMSCore ArcsMSChain Complex MeasureTheory

/-- The tail of the Cauchy majorant is at most `2/T`. -/
lemma pi_sub_arctan_le {T : ℝ} (hT : 0 < T) : Real.pi - 2 * Real.arctan T ≤ 2 / T := by
  have h1 : Real.pi - 2 * Real.arctan T = 2 * Real.arctan T⁻¹ := by
    rw [Real.arctan_inv_of_pos hT]; ring
  have h2 : Real.arctan T⁻¹ ≤ T⁻¹ := by
    have hpos : 0 < Real.arctan T⁻¹ := Real.arctan_pos.mpr (inv_pos.mpr hT)
    have := Real.lt_tan hpos (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan] at this
    exact this.le
  rw [h1, div_eq_mul_inv]
  linarith

/-- The exact integral of the majorant over the complement of `(-T,T]`. -/
lemma integral_compl_inv_one_add_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ = Real.pi - 2 * Real.arctan T := by
  have hS : ∫ t in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹ = 2 * Real.arctan T := by
    rw [← intervalIntegral.integral_of_le (by linarith), integral_inv_one_add_sq,
      Real.arctan_neg]
    ring
  have := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, hS] at this
  linarith

/-- Frozen generic truncation estimate, using only the frozen kernel domination input. -/
theorem main (hK : KernelDom) : TruncG := by
  intro G α h y T M hα1 hα2 hh0 hh1 hy hT hGcont hGbound
  have hM : 0 ≤ M := (norm_nonneg _).trans (hGbound 0)
  set C : ℝ := M * y ^ α * (16 / h) with hC
  have hCnn : 0 ≤ C := by positivity
  set f : ℝ → ℂ := fun t => FG G h y ((α : ℂ) + (t : ℂ) * I) with hf
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t
    have hb := ArcsMSContour746.norm_fg_le hK hh0 hh1 hα1 hα2 hy (hGbound t)
    have h16 : 16 / (h * (1 + t ^ 2)) = (16 / h) * (1 + t ^ 2)⁻¹ := by
      field_simp
    calc
      ‖f t‖ ≤ M * y ^ α * (16 / (h * (1 + t ^ 2))) := hb
      _ = C * (1 + t ^ 2)⁻¹ := by rw [h16, hC]; ring
  have hcont : Continuous f := by
    have hlin : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I) := by fun_prop
    have hy' : Continuous (fun t : ℝ => (y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I)) :=
      hlin.const_cpow (Or.inl (by exact_mod_cast hy.ne'))
    have hk : Continuous (fun t : ℝ => ker h ((α : ℂ) + (t : ℂ) * I)) := by
      unfold ker
      apply Continuous.div
      · have hb : (((1 + h : ℝ)) : ℂ) ≠ 0 := by
          have : (0 : ℝ) < 1 + h := by linarith
          exact_mod_cast this.ne'
        exact ((hlin.add continuous_const).const_cpow (Or.inl hb)).sub continuous_const
      · fun_prop
      · intro t
        have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
        have hs0 : (α : ℂ) + (t : ℂ) * I ≠ 0 := by
          intro heq
          have := congrArg Complex.re heq
          simp at this
          linarith
        have hs1 : (α : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
          intro heq
          have := congrArg Complex.re heq
          simp at this
          linarith
        exact mul_ne_zero (mul_ne_zero hh' hs0) hs1
    exact (hGcont.mul hy').mul hk
  have hg : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  have hint : Integrable f :=
    hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hsplit : (∫ t : ℝ, f t) - vertG G α h y T =
      ∫ t in (Set.Ioc (-T) T)ᶜ, f t := by
    have hv : vertG G α h y T = ∫ t in Set.Ioc (-T) T, f t := by
      unfold vertG
      rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hv, ← integral_add_compl measurableSet_Ioc hint]
    ring
  have htail : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ C * (Real.pi - 2 * Real.arctan T) := by
    calc
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤
          ∫ t in (Set.Ioc (-T) T)ᶜ, C * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hg.integrableOn (Filter.Eventually.of_forall hbound)
      _ = C * (Real.pi - 2 * Real.arctan T) := by
        rw [integral_const_mul, integral_compl_inv_one_add_sq hT]
  have harc := pi_sub_arctan_le hT
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : (1 / (2 * Real.pi)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [← mul_sub, norm_mul, hsplit]
  have hn : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have hT2 : C * (Real.pi - 2 * Real.arctan T) ≤ C * (2 / T) :=
    mul_le_mul_of_nonneg_left harc hCnn
  have hfinal : C * (2 / T) = 32 * M * y ^ α / (h * T) := by
    rw [hC]
    field_simp
    ring
  calc
    1 / (2 * Real.pi) * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖
        ≤ 1 * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ :=
      mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ ≤ C * (2 / T) := by rw [one_mul]; linarith
    _ = 32 * M * y ^ α / (h * T) := hfinal

end ArcsMSTrunc746
end SourceTrunc746


-- 原模块 UpperL739
section SourceUpperL739
/-!
# unit: `ArcsMSInvL.UpperL` (node n73, the paper line 859, "In this region L(w,χ) ≪ 𝓛^2")

`LRight → UpperL`, where `LRight` is the frozen statement of node n25 (closed), used through `--uses n25`.

For `X ≥ 8`, `q ≥ 1`, `χ` mod `q`, `s = σ + it` with `σ ≥ 1 - δ` (`δ = dlt q X`), `10 ≤ |t| ≤ 3X`, and
`T = log 3X`, `H = Hq q X = log(q+2) + T`:

* `σ ≥ 1`: `LRight` gives `‖L‖ ≤ 5 log(q(|t|+2)) ≤ 5 log(q+2) + 10 T ≤ 400 H` (`|t| + 2 ≤ (3X)^2`).
* `σ ≤ 1`: Mathlib's `L(s, χ) = q^{-s} ∑_{j : ZMod q} χ(j) ζ(s, toAddCircle j)`, and
 `toAddCircle j` is the class of `u_j`, with `u_j = j.val/q` for `j.val ≠ 0` and `u_j = 1` for `j.val = 0`,
 so `0 < u_j ≤ 1` and `q u_j = n_j ∈ {1, …, q}`, `j ↦ n_j` injective. Write `ζ(s,u_j) = u_j^{-s} + R_j`.
 `FordHurwitz` (conjugated for `t < 0`: probe n39, here under this namespace) bounds `‖R_j‖` by
 `76.2 |t|^{4.45 (1-σ)^{3/2}} (log|t|)^{2/3} ≤ 76.2 · 2 · T`, because
 `4.45 (1-σ)^{3/2} log|t| ≤ 4.45 δ^{3/2} T = 4.45 (δ T^{2/3})^{3/2} ≤ 4.45 · 2/123 < log 2`
 (`δ T^{2/3} ≤ 2/123` from `δ^{-1} ≥ 61.5 T^{2/3} (log T)^{1/3}` and `log T ≥ 1`).
 Then `‖L‖ ≤ ∑_j n_j^{-σ} + q^{1-σ} · 152.4 T`, with `q^{1-σ} ≤ q^δ ≤ 2` (`δ log q ≤ 1/10.5 < log 2`) and
 `n_j^{-σ} = n_j^{1-σ}/n_j ≤ 2/n_j`, so `∑_j n_j^{-σ} ≤ 2 ∑_{n ≤ q} 1/n ≤ 2(1 + log q)`.
 Total `≤ 2 + 2 log q + 304.8 T ≤ 400 H` since `T ≥ 3`.
-/

open Complex
open scoped ComplexConjugate

namespace UpperL739

open ArcsMS ArcsMSCore

/-! ## Conjugation for Hurwitz zeta (probe n39, `Conj716`, re-proved here under a fresh namespace) -/

/-- `ζ(conj s, a) = conj ζ(s, a)` for real `a ∈ [0, 1]` and `s ≠ 1`. -/
theorem hurwitzZeta_conj {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj s) =
      conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s) := by
  have hf_an : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (HurwitzZeta.differentiableAt_hurwitzZeta _ hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hg_an : AnalyticOnNhd ℂ
      (fun z ↦ conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj z))) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr <|
        HurwitzZeta.differentiableAt_hurwitzZeta _ <|
          (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hgz (z : ℂ) (hz : 1 < z.re) :
      conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj z)) =
        HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z := by
    rw [(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha (by rwa [conj_re])).tsum_eq.symm,
      conj_tsum, (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hz).tsum_eq.symm]
    refine tsum_congr fun n ↦ ?_
    have harg : ((n : ℂ) + (a : ℂ)).arg ≠ Real.pi := by
      rw [show ((n : ℂ) + (a : ℂ)) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; ring,
        Complex.arg_ofReal_of_nonneg (by have := ha.1; positivity)]
      exact Real.pi_pos.ne
    rw [map_div₀, map_one, ← conj_cpow _ _ harg, map_add, conj_natCast, conj_ofReal]
  have heq : Set.EqOn (fun z ↦ conj (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (conj z)))
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) {1}ᶜ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by simp : (2 : ℂ) ∈ _)
      (Filter.eventuallyEq_of_mem
        ((show IsOpen {z : ℂ | 1 < z.re} from isOpen_lt continuous_const continuous_re).mem_nhds
          (by change 1 < (2:ℂ).re; norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})) (fun z hz => hgz z hz))
  simpa using congrArg (starRingEnd ℂ) (heq hs)

/-- `FordHurwitz` at negative heights: the same bound with `|t| = -t` for `t ≤ -3`. -/
theorem fordNeg (hF : FordHurwitz) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (σ t : ℝ)
    (ht : t ≤ -3) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * (-t) ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log (-t) ^ (2 / 3 : ℝ) := by
  have h := hF u hu0 hu1 σ (-t) (by linarith) hσ1 hσ2
  set w : ℂ := (σ : ℂ) + ((-t : ℝ) : ℂ) * I with hw
  have hconj : (σ : ℂ) + (t : ℂ) * I = conj w := by
    apply Complex.ext <;> simp [hw]
  have hs1 : w ≠ 1 := by
    intro e
    have := congrArg Complex.im e
    simp [hw] at this
    linarith
  have huarg : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu0.le]
    exact Real.pi_pos.ne
  have hpow : (u : ℂ) ^ (-(conj w)) = conj ((u : ℂ) ^ (-w)) := by
    have := conj_cpow (u : ℂ) (-(conj w)) huarg
    rw [conj_ofReal] at this
    simp only [map_neg, Complex.conj_conj] at this
    exact this
  rw [hconj, hurwitzZeta_conj ⟨hu0.le, hu1⟩ hs1, hpow, ← map_sub, Complex.norm_conj]
  exact h

/-- `FordHurwitz` at `|t| ≥ 3`, both signs, literals as fractions (`76.2 = 381/5`, `4.45 = 89/20`). -/
theorem fordAbs (hF : FordHurwitz) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (σ t : ℝ)
    (ht : 3 ≤ |t|) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      381 / 5 * |t| ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |t| ^ (2 / 3 : ℝ) := by
  have e1 : (76.2 : ℝ) = 381 / 5 := by norm_num
  have e2 : (4.45 : ℝ) = 89 / 20 := by norm_num
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    have h := hF u hu0 hu1 σ t ht hσ1 hσ2
    rw [e1, e2] at h
    exact h
  · rw [abs_of_neg h0] at ht ⊢
    have h := fordNeg hF u hu0 hu1 σ t (by linarith) hσ1 hσ2
    rw [e1, e2] at h
    exact h

/-! ## The parameters -/

/-- The denominator of `dlt`, literals as fractions. -/
noncomputable def DD (q : ℕ) (X : ℝ) : ℝ :=
  21 / 2 * Real.log ((q : ℝ) + 2) + 123 / 2 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
    Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)

lemma dlt_eq (q : ℕ) (X : ℝ) : dlt q X = 1 / DD q X := by
  unfold dlt DD
  rw [show (10.5 : ℝ) = 21 / 2 by norm_num, show (61.5 : ℝ) = 123 / 2 by norm_num]

lemma exp_three_lt : Real.exp 3 < 24 := by
  have h1 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
    _ < 24 := by norm_num

lemma T_ge {X : ℝ} (hX : 8 ≤ X) : 3 ≤ Real.log (3 * X) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := exp_three_lt
  linarith

lemma logT_ge {X : ℝ} (hX : 8 ≤ X) : 1 ≤ Real.log (Real.log (3 * X)) := by
  have hT := T_ge hX
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

lemma DD_ge_T (q : ℕ) {X : ℝ} (hX : 8 ≤ X) :
    123 / 2 * Real.log (3 * X) ^ (2 / 3 : ℝ) ≤ DD q X := by
  have hT := T_ge hX
  have hlT := logT_ge hX
  have h1 : 1 ≤ Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := Real.one_le_rpow hlT (by norm_num)
  have h2 : 0 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h3 : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by have := q.cast_nonneg (α := ℝ); linarith)
  unfold DD
  nlinarith

lemma DD_ge_q (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : 21 / 2 * Real.log ((q : ℝ) + 2) ≤ DD q X := by
  have hT := T_ge hX
  have hlT := logT_ge hX
  have h1 : 0 ≤ Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ 123 / 2 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := by positivity
  unfold DD
  linarith

lemma DD_pos (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : 0 < DD q X := by
  have h := DD_ge_T q hX
  have hT := T_ge hX
  have h1 : 1 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

lemma dlt_pos (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : 0 < dlt q X := by
  rw [dlt_eq]
  exact one_div_pos.mpr (DD_pos q hX)

lemma dlt_le (q : ℕ) {X : ℝ} (hX : 8 ≤ X) : dlt q X ≤ 2 / 123 := by
  have h := DD_ge_T q hX
  have hT := T_ge hX
  have h1 : 1 ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hD := DD_pos q hX
  rw [dlt_eq, div_le_div_iff₀ hD (by norm_num)]
  linarith

/-- `q^e ≤ 2` for `e ≤ δ` (`δ log q ≤ 2/21 < log 2`). -/
lemma qpow_le (q : ℕ) (hq : 1 ≤ q) {X : ℝ} (hX : 8 ≤ X) {e : ℝ} (he : e ≤ dlt q X) :
    (q : ℝ) ^ e ≤ 2 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD := DD_pos q hX
  have hDq := DD_ge_q q hX
  have h1 : (q : ℝ) ^ e ≤ (q : ℝ) ^ (dlt q X) := Real.rpow_le_rpow_of_exponent_le hqr he
  have h2 : (q : ℝ) ^ (dlt q X) = Real.exp (Real.log q * dlt q X) :=
    Real.rpow_def_of_pos (by linarith) _
  have hlq : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log q * dlt q X ≤ 2 / 21 := by
    rw [dlt_eq, mul_one_div, div_le_iff₀ hD]
    linarith
  have h4 : Real.exp (Real.log q * dlt q X) ≤ 2 := by
    have hl2 := Real.log_two_gt_d9
    norm_num at hl2
    calc Real.exp (Real.log q * dlt q X) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  linarith

/-- The exponent of Ford's bound: `y^{4.45 e^{3/2}} ≤ 2` for `0 ≤ e ≤ δ`, `1 ≤ y ≤ 3X`. -/
lemma fordexp_le (q : ℕ) {X : ℝ} (hX : 8 ≤ X) {e y : ℝ} (he0 : 0 ≤ e) (he : e ≤ dlt q X)
    (hy1 : 1 ≤ y) (hy : y ≤ 3 * X) : y ^ ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ)) ≤ 2 := by
  have hT := T_ge hX
  have hD := DD_pos q hX
  have hDT := DD_ge_T q hX
  have hδpos := dlt_pos q hX
  have hT23pos : 0 < Real.log (3 * X) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have ha : dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ) ≤ 2 / 123 := by
    rw [dlt_eq, one_div_mul_eq_div, div_le_div_iff₀ hD (by norm_num)]
    linarith
  have ha0 : 0 < dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ) := mul_pos hδpos hT23pos
  have hid : dlt q X ^ (3 / 2 : ℝ) * Real.log (3 * X) =
      (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hδpos.le hT23pos.le, ← Real.rpow_mul (by linarith)]
    norm_num
  have hpow : (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ) := by
    calc (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
        ≤ (dlt q X * Real.log (3 * X) ^ (2 / 3 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ha0 (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  have he32 : e ^ (3 / 2 : ℝ) ≤ dlt q X ^ (3 / 2 : ℝ) := Real.rpow_le_rpow he0 he (by norm_num)
  have he32nn : 0 ≤ e ^ (3 / 2 : ℝ) := Real.rpow_nonneg he0 _
  have hly : Real.log y ≤ Real.log (3 * X) := Real.log_le_log (by linarith) hy
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h1 : Real.log y * e ^ (3 / 2 : ℝ) ≤ Real.log (3 * X) * dlt q X ^ (3 / 2 : ℝ) :=
    mul_le_mul hly he32 he32nn (by linarith)
  have h2 : Real.log (3 * X) * dlt q X ^ (3 / 2 : ℝ) ≤ 2 / 123 := by
    rw [mul_comm, hid]
    linarith
  have hexp : Real.log y * ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ)) ≤ Real.log 2 := by
    have hl2 := Real.log_two_gt_d9
    norm_num at hl2
    have e3 : Real.log y * ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ)) =
        89 / 20 * (Real.log y * e ^ (3 / 2 : ℝ)) := by ring
    rw [e3]
    linarith
  calc y ^ ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ))
      = Real.exp (Real.log y * ((89 / 20 : ℝ) * e ^ (3 / 2 : ℝ))) :=
        Real.rpow_def_of_pos (by linarith) _
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp
    _ = 2 := Real.exp_log (by norm_num)

/-- `(log y)^{2/3} ≤ log 3X` for `1 ≤ y ≤ 3X`. -/
lemma logpow_le {X : ℝ} (hX : 8 ≤ X) {y : ℝ} (hy1 : 1 ≤ y) (hy : y ≤ 3 * X) :
    Real.log y ^ (2 / 3 : ℝ) ≤ Real.log (3 * X) := by
  have hT := T_ge hX
  have hly : Real.log y ≤ Real.log (3 * X) := Real.log_le_log (by linarith) hy
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  calc Real.log y ^ (2 / 3 : ℝ) ≤ Real.log (3 * X) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hly0 hly (by norm_num)
    _ ≤ Real.log (3 * X) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = Real.log (3 * X) := Real.rpow_one _

/-- The Hurwitz remainder in the region: `‖ζ(s,u) - u^{-s}‖ ≤ 152.4 log 3X`. -/
lemma remainder_le (hF : FordHurwitz) (q : ℕ) {X : ℝ} (hX : 8 ≤ X) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) {σ t : ℝ} (hσ : 1 - dlt q X ≤ σ) (hσ1 : σ ≤ 1) (ht : 10 ≤ |t|)
    (ht' : |t| ≤ 3 * X) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ 1524 / 10 * Real.log (3 * X) := by
  have hδ := dlt_le q hX
  have hσh : 1 / 2 ≤ σ := by linarith
  have h := fordAbs hF u hu0 hu1 σ t (by linarith) hσh hσ1
  have hE := fordexp_le q hX (e := 1 - σ) (y := |t|) (by linarith) (by linarith) (by linarith) ht'
  have hL := logpow_le hX (y := |t|) (by linarith) ht'
  have hL0 : 0 ≤ Real.log |t| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hm := mul_le_mul hE hL hL0 (by norm_num : (0 : ℝ) ≤ 2)
  calc _ ≤ 381 / 5 * |t| ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) *
        Real.log |t| ^ (2 / 3 : ℝ) := h
    _ = 381 / 5 * (|t| ^ ((89 / 20 : ℝ) * (1 - σ) ^ (3 / 2 : ℝ)) *
        Real.log |t| ^ (2 / 3 : ℝ)) := by ring
    _ ≤ 381 / 5 * (2 * Real.log (3 * X)) := by linarith
    _ = 1524 / 10 * Real.log (3 * X) := by ring

/-! ## The Hurwitz parameters `u_j` and the integers `n_j = q u_j` -/

/-- `u_j = j.val / q`, with `u_0 = 1` (the class of `0` in `ℝ/ℤ` is the class of `1`). -/
noncomputable def uu {q : ℕ} (j : ZMod q) : ℝ := if j.val = 0 then 1 else (j.val : ℝ) / q

/-- `n_j = q u_j ∈ {1, …, q}`. -/
def nn {q : ℕ} (j : ZMod q) : ℕ := if j.val = 0 then q else j.val

lemma uu_pos {q : ℕ} [NeZero q] (j : ZMod q) : 0 < uu j := by
  unfold uu
  split_ifs with h
  · exact one_pos
  · have hj : 0 < j.val := Nat.pos_of_ne_zero h
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact div_pos (Nat.cast_pos.mpr hj) hq

lemma uu_le_one {q : ℕ} [NeZero q] (j : ZMod q) : uu j ≤ 1 := by
  unfold uu
  split_ifs with h
  · exact le_rfl
  · have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_one₀ hq]
    exact_mod_cast (ZMod.val_lt j).le

lemma toAddCircle_eq {q : ℕ} [NeZero q] (j : ZMod q) :
    ZMod.toAddCircle j = ((uu j : ℝ) : UnitAddCircle) := by
  rw [ZMod.toAddCircle_apply]
  unfold uu
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_div, AddCircle.coe_zero, AddCircle.coe_period]
  · rfl

lemma q_mul_uu {q : ℕ} [NeZero q] (j : ZMod q) : (q : ℝ) * uu j = (nn j : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold uu nn
  split_ifs with h
  · ring
  · field_simp

lemma nn_ge_one {q : ℕ} [NeZero q] (j : ZMod q) : 1 ≤ nn j := by
  unfold nn
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  split_ifs with h <;> omega

lemma nn_le {q : ℕ} [NeZero q] (j : ZMod q) : nn j ≤ q := by
  unfold nn
  have := ZMod.val_lt j
  split_ifs <;> omega

lemma nn_inj {q : ℕ} [NeZero q] : Function.Injective (nn : ZMod q → ℕ) := by
  intro j k h
  have hj := ZMod.val_lt j
  have hk := ZMod.val_lt k
  apply ZMod.val_injective q
  unfold nn at h
  by_cases hj0 : j.val = 0
  · by_cases hk0 : k.val = 0
    · omega
    · rw [ite_eq_left hj0, ite_eq_right hk0] at h
      omega
  · by_cases hk0 : k.val = 0
    · rw [ite_eq_right hj0, ite_eq_left hk0] at h
      omega
    · rw [ite_eq_right hj0, ite_eq_right hk0] at h
      exact h

/-- `∑_j 1/n_j ≤ 1 + log q`. -/
lemma sum_inv_nn_le {q : ℕ} [NeZero q] :
    ∑ j : ZMod q, (1 / (nn j : ℝ)) ≤ 1 + Real.log q := by
  have himg := Finset.sum_image (s := Finset.univ) (g := (nn : ZMod q → ℕ))
    (f := fun n : ℕ => 1 / (n : ℝ)) (fun x _ y _ h => nn_inj h)
  rw [← himg]
  calc ∑ n ∈ Finset.univ.image (nn : ZMod q → ℕ), (1 / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 q, (1 / (n : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_image] at hn
          obtain ⟨j, _, rfl⟩ := hn
          exact Finset.mem_Icc.mpr ⟨nn_ge_one j, nn_le j⟩
        · intro n _ _
          positivity
    _ = (harmonic q : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        simp only [one_div]
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

/-! ## The two halves -/

/-- `σ ≤ 1`: `‖L(σ + it, χ)‖ ≤ 400 H` from `FordHurwitz`. -/
theorem left_bound (hF : FordHurwitz) {X : ℝ} (hX : 8 ≤ X) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ : 1 - dlt q X ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 10 ≤ |t|) (ht' : |t| ≤ 3 * X) :
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 400 * Hq q X := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith
  have hT := T_ge hX
  have hδpos := dlt_pos q hX
  -- one Hurwitz term
  have hterm : ∀ j : ZMod q,
      ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X) := by
    intro j
    rw [toAddCircle_eq j]
    have hR := remainder_le hF q hX (uu_pos j) (uu_le_one j) hσ hσ1 ht ht'
    have hpow : ‖((uu j : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ = uu j ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (uu_pos j)]
      simp
    calc _ ≤ ‖((uu j : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ +
          ‖HurwitzZeta.hurwitzZeta ((uu j : ℝ) : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
            ((uu j : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ := norm_le_insert' _ _
      _ ≤ _ := by rw [hpow]; linarith
  -- Mathlib's definition of the L-function
  have hLdef : DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) =
      (q : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        ∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)
          ((σ : ℂ) + (t : ℂ) * I) := rfl
  have hre : (-((σ : ℂ) + (t : ℂ) * I)).re = -σ := by simp
  rw [hLdef, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), hre]
  -- the sum
  have hsum : ‖∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)
        ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ∑ j : ZMod q, (uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ j
    have h2 := hterm j
    have h3 := norm_nonneg
      (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I))
    calc ‖χ j‖ * ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ 1 * ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) ((σ : ℂ) + (t : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := by rw [one_mul]; exact h2
  have hsplit : (q : ℝ) ^ (-σ) * ∑ j : ZMod q, (uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X)) =
      ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) + (q : ℝ) ^ (1 - σ) * (1524 / 10 * Real.log (3 * X)) := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.mul_rpow hqpos.le (uu_pos j).le, q_mul_uu j]
    · rw [show (1 - σ) = 1 + (-σ) by ring, Real.rpow_add hqpos, Real.rpow_one]
      ring
  -- the main terms
  have hA1 : ∀ j : ZMod q, (nn j : ℝ) ^ (-σ) ≤ 2 * (1 / (nn j : ℝ)) := by
    intro j
    have hn1 : (1 : ℝ) ≤ nn j := by exact_mod_cast nn_ge_one j
    have hnq : (nn j : ℝ) ≤ q := by exact_mod_cast nn_le j
    have hnpos : (0 : ℝ) < nn j := by linarith
    have e1 : (nn j : ℝ) ^ (-σ) = (nn j : ℝ) ^ (1 - σ) * (nn j : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have e2 : (nn j : ℝ) ^ (-1 : ℝ) = 1 / (nn j : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have h3 : (nn j : ℝ) ^ (1 - σ) ≤ (q : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow hnpos.le hnq (by linarith)
    have h4 : (q : ℝ) ^ (1 - σ) ≤ 2 := qpow_le q hq1 hX (by linarith)
    have h5 : 0 < 1 / (nn j : ℝ) := by positivity
    rw [e1, e2]
    nlinarith
  have hA : ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) ≤ 2 * (1 + Real.log q) := by
    calc ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) ≤ ∑ j : ZMod q, 2 * (1 / (nn j : ℝ)) :=
          Finset.sum_le_sum fun j _ => hA1 j
      _ = 2 * ∑ j : ZMod q, (1 / (nn j : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 + Real.log q) := by linarith [sum_inv_nn_le (q := q)]
  have hB : (q : ℝ) ^ (1 - σ) ≤ 2 := qpow_le q hq1 hX (by linarith)
  have hlogq : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log hqpos (by linarith)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hqr
  calc (q : ℝ) ^ (-σ) * ‖∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j)
        ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (q : ℝ) ^ (-σ) * ∑ j : ZMod q, (uu j ^ (-σ) + 1524 / 10 * Real.log (3 * X)) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hqpos.le _)
    _ = ∑ j : ZMod q, (nn j : ℝ) ^ (-σ) + (q : ℝ) ^ (1 - σ) * (1524 / 10 * Real.log (3 * X)) :=
        hsplit
    _ ≤ 2 * (1 + Real.log q) + 2 * (1524 / 10 * Real.log (3 * X)) := by
        apply add_le_add hA
        exact mul_le_mul_of_nonneg_right hB (by linarith)
    _ ≤ 400 * Hq q X := by
        unfold Hq
        linarith

/-- `σ ≥ 1`: `‖L(σ + it, χ)‖ ≤ 400 H` from `LRight` (n25). -/
theorem right_bound (hLR : ArcsMSPlan.LRight) {X : ℝ} (hX : 8 ≤ X) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ1 : 1 ≤ σ) (ht : 10 ≤ |t|) (ht' : |t| ≤ 3 * X) :
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 400 * Hq q X := by
  have h := hLR q χ σ t hσ1 (by linarith)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hT := T_ge hX
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h1 : Real.log ((q : ℝ) * (|t| + 2)) = Real.log q + Real.log (|t| + 2) :=
    Real.log_mul (by linarith) (by linarith)
  have h2 : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (|t| + 2) ≤ 2 * Real.log (3 * X) := by
    have h5 : |t| + 2 ≤ (3 * X) ^ 2 := by nlinarith
    calc Real.log (|t| + 2) ≤ Real.log ((3 * X) ^ 2) := Real.log_le_log (by linarith) h5
      _ = 2 * Real.log (3 * X) := by rw [Real.log_pow]; norm_num
  have h4 : 0 ≤ Real.log ((q : ℝ) + 2) := Real.log_nonneg (by linarith)
  unfold Hq
  rw [h1] at h
  linarith

/-- **UpperL** (n73), from `LRight` (n25). -/
theorem main (hLR : ArcsMSPlan.LRight) : ArcsMSInvL.UpperL := by
  intro hF X hX q _ χ s hs1 hs2 hs3
  have hs : s = ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * I := (Complex.re_add_im s).symm
  rw [hs]
  rcases le_or_gt s.re 1 with h | h
  · exact left_bound hF hX q χ s.re s.im hs1 h hs2 hs3
  · exact right_bound hLR hX q χ s.re s.im h.le hs2 hs3

end UpperL739
end SourceUpperL739


-- 原模块 ZeroFreeKF740
section SourceZeroFreeKF740
/-!
# ZeroFreeKF (n75, the paper line 859) through the gate. unit.

`KhaleZF → ∀ X q [NeZero q] χ s, 1 - dlt q X ≤ Re s → 10 ≤ |Im s| → |Im s| ≤ 3X → L(s, χ) ≠ 0`.

Proof. Put `t = Im s`, `σ = Re s`, so `s = σ + t i`. The heights give `10 ≤ |t| ≤ 3X`. Write
`P(a) = (log a)^{2/3} (log log a)^{1/3}`. For `a ≥ 10`, `log a > 1` and `log log a > 0`, so `P(a) ≥ 0`, and
`P` is increasing on `[10, ∞)` (both factors are, with nonnegative bases). Hence for `q' ≥ 3` with
`log q' ≤ log (q + 2)`, Khale's denominator `K = 10.5 log q' + 61.5 P(|t|)` is positive and at most
`D = 10.5 log (q + 2) + 61.5 P(3X) = 1/dlt q X`, so `1 - 1/K ≤ 1 - 1/D ≤ σ` (`khale_lower`).

* `q ≥ 3`: `KhaleZF` at `(q, χ, σ, t)`.
* `q ≤ 2`: `KhaleZF` at the principal character mod 3 (`log 3 ≤ log (q + 2)`) gives
 `L(s, 1 mod 3) ≠ 0`; Mathlib's `LFunctionTrivChar_eq_mul_riemannZeta` (`s ≠ 1` as `|t| ≥ 10`) says it is
 `(1 - 3^{-s}) ζ(s)`, so `ζ(s) ≠ 0`.
 - `q = 1`: `L(s, χ) = ζ(s)` (`LFunction_modOne_eq`).
 - `q = 2`: the only character mod 2 is `1` (the only unit of `ZMod 2` is `1`), and
 `L(s, 1 mod 2) = (1 - 2^{-s}) ζ(s)`. Here `σ ≥ 1 - dlt q X > 0` (`dlt q X < 1`), so
 `‖2^{-s}‖ = 2^{-σ} < 1` and `1 - 2^{-s} ≠ 0`.
-/

namespace ZeroFreeKF740

open ArcsMS ArcsMSCore Complex

lemma c105 : (10.5 : ℝ) = 21 / 2 := by norm_num

lemma c615 : (61.5 : ℝ) = 123 / 2 := by norm_num

lemma one_lt_log_ten : 1 < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- `1 < log a` for `a ≥ 10`. -/
lemma one_lt_log_of_ten_le {a : ℝ} (ha : 10 ≤ a) : 1 < Real.log a :=
  lt_of_lt_of_le one_lt_log_ten (Real.log_le_log (by norm_num) ha)

/-- The height part of Khale's denominator is nonnegative on `[10, ∞)`. -/
lemma hpart_nonneg {a : ℝ} (ha : 10 ≤ a) :
    0 ≤ Real.log a ^ (2 / 3 : ℝ) * Real.log (Real.log a) ^ (1 / 3 : ℝ) := by
  have h1 : 1 < Real.log a := one_lt_log_of_ten_le ha
  have h2 : 0 < Real.log (Real.log a) := Real.log_pos h1
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h2.le _)

/-- The height part of Khale's denominator is increasing on `[10, ∞)`. -/
lemma hpart_mono {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    Real.log a ^ (2 / 3 : ℝ) * Real.log (Real.log a) ^ (1 / 3 : ℝ) ≤
      Real.log b ^ (2 / 3 : ℝ) * Real.log (Real.log b) ^ (1 / 3 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 < Real.log a := one_lt_log_of_ten_le ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have h2 : 0 < Real.log (Real.log a) := Real.log_pos h1
  have hllab : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (by linarith) hlab
  apply mul_le_mul
  · exact Real.rpow_le_rpow (by linarith) hlab (by norm_num)
  · exact Real.rpow_le_rpow h2.le hllab (by norm_num)
  · exact Real.rpow_nonneg h2.le _
  · exact Real.rpow_nonneg (by linarith) _

/-- `dlt q X` unfolded. -/
lemma dlt_eq (q : ℕ) (X : ℝ) :
    dlt q X = 1 / (10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) := rfl

/-- `Re s ≥ 1 - dlt q X` implies Khale's lower bound for `σ` at `(q', t)` when `q' ≥ 3`,
`log q' ≤ log (q + 2)` and `10 ≤ |t| ≤ 3X`. -/
lemma khale_lower {q' q : ℕ} {X t σ : ℝ} (hq' : 3 ≤ q')
    (hlog : Real.log (q' : ℝ) ≤ Real.log ((q : ℝ) + 2))
    (ht10 : 10 ≤ |t|) (ht3X : |t| ≤ 3 * X) (hσ : 1 - dlt q X ≤ σ) :
    1 - 1 / (10.5 * Real.log (q' : ℝ) + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ := by
  have hq1 : (1 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 1 < q')
  have hq'pos : 0 < Real.log (q' : ℝ) := Real.log_pos hq1
  have hP := hpart_nonneg ht10
  have hM := hpart_mono ht10 ht3X
  have e1 : 61.5 * Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ) =
      61.5 * (Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) :=
    mul_assoc _ _ _
  have e2 : 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) =
      61.5 * (Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) :=
    mul_assoc _ _ _
  have hKpos : 0 < 10.5 * Real.log (q' : ℝ) + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ) := by
    rw [e1, c105, c615]
    nlinarith
  have hle : 10.5 * Real.log (q' : ℝ) + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ) ≤
      10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := by
    rw [e1, e2, c105, c615]
    nlinarith
  have hdiv := one_div_le_one_div_of_le hKpos hle
  rw [dlt_eq] at hσ
  linarith

/-- `dlt q X < 1` when `q ≥ 1` and `3X ≥ 10`. -/
lemma dlt_lt_one {q : ℕ} {X : ℝ} (hq : 1 ≤ q) (hX : 10 ≤ 3 * X) : dlt q X < 1 := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hl3 : 1 < Real.log ((q : ℝ) + 2) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hq3)
  have hP := hpart_nonneg hX
  have e2 : 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) =
      61.5 * (Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) :=
    mul_assoc _ _ _
  have hD : 1 < 10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := by
    rw [e2, c105, c615]
    nlinarith
  rw [dlt_eq, div_lt_one (by linarith)]
  exact hD

/-- The only Dirichlet character mod 2 is the trivial one. -/
lemma char_mod_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro u
  have hu : (u : ZMod 2) = 1 := by
    have h0 : (u : ZMod 2) ≠ 0 := Units.ne_zero u
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact key _ h0
  rw [hu, map_one, map_one]

/-- `1 - 2^{-s} ≠ 0` for `Re s > 0`. -/
lemma euler_two_ne_zero {s : ℂ} (hs : 0 < s.re) : 1 - ((2 : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ℂ) ^ (-s) = 1 := by linear_combination -h0
  have hn : ‖((2 : ℕ) : ℂ) ^ (-s)‖ = ((2 : ℕ) : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos (by norm_num) (-s)
  rw [h1, norm_one, Complex.neg_re] at hn
  have hlt : ((2 : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

/-- **ZeroFreeKF** (n75). -/
theorem main : ArcsMSInvL.ZeroFreeKF := by
  intro hK X q _ χ s hσ ht10 ht3X
  have hs : (s.re : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
  have hs1 : s ≠ 1 := by
    intro h
    have him : s.im = 0 := by rw [h]; simp
    rw [him, abs_zero] at ht10
    norm_num at ht10
  have h3X : 10 ≤ 3 * X := le_trans ht10 ht3X
  rcases Nat.lt_or_ge q 3 with hq | hq
  · -- `q ∈ {1, 2}`: `ζ(s) ≠ 0` from the principal character mod 3.
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hlog3 : Real.log ((3 : ℕ) : ℝ) ≤ Real.log ((q : ℝ) + 2) := by
      apply Real.log_le_log (by norm_num)
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      push_cast
      linarith
    have h3 := hK 3 (1 : DirichletCharacter ℂ 3) le_rfl s.re s.im ht10
      (khale_lower le_rfl hlog3 ht10 ht3X hσ)
    rw [hs] at h3
    have hz : riemannZeta s ≠ 0 := by
      have e := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 3) hs1
      have h3' : DirichletCharacter.LFunctionTrivChar 3 s ≠ 0 := h3
      rw [e] at h3'
      exact right_ne_zero_of_mul h3'
    have hσpos : 0 < s.re := by
      have := dlt_lt_one hq1 h3X
      linarith
    obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
    · rw [DirichletCharacter.LFunction_modOne_eq]
      exact hz
    · rw [char_mod_two_eq_one χ]
      have e := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) hs1
      change DirichletCharacter.LFunctionTrivChar 2 s ≠ 0
      rw [e, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
      exact mul_ne_zero (euler_two_ne_zero hσpos) hz
  · -- `q ≥ 3`: `KhaleZF` at `(q, χ)`.
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlog : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 2) :=
      Real.log_le_log hqpos (by linarith)
    rw [← hs]
    exact hK q χ hq s.re s.im ht10 (khale_lower hq hlog ht10 ht3X hσ)

end ZeroFreeKF740
end SourceZeroFreeKF740

-- 原模块 AuditMS

namespace AuditMS

theorem n60 : ArcsMSInvL.InvLAssembly := Assembly741.assembly
theorem n62 : ArcsMSInvL.ParamsInvL := Params741.params
theorem n67 : ArcsMSInvL.LogBranch := ArcsMSInvLLog737.logBranch
theorem n69 : ArcsMSInvL.BCcentre := ArcsMSInvLBC737.bcCentre
theorem n64 : ArcsMSInvL.DiscInv := ArcsMSInvLDisc737.discInv_of n67 n69
theorem n71 : ArcsMSInvL.FarRight := FarRight740.main
theorem n25 : ArcsMSPlan.LRight := LRight730.main
theorem n73 : ArcsMSInvL.UpperL := UpperL739.main n25
theorem n75 : ArcsMSInvL.ZeroFreeKF := ZeroFreeKF740.main
theorem n26 : ArcsMSPlan.InvL := InvLRoot741.root n60 n62 n64 n71 n73 n75
theorem n52 : ArcsMSChain.SmoothErrMC := ArcsMSC1SE745.smoothErrMC
theorem n53 : ArcsMSChain.MellinW := ArcsMSC2MW745.mellinW
theorem n54 : ArcsMSChain.KernelDom := ArcsMSC3KD745.kernelDom
theorem n55 : ArcsMSChain.ExactMC := ExactMC748.main n53 n54
theorem n57 : ArcsMSChain.TruncG := ArcsMSTrunc746.main n54
theorem n58 : ArcsMSChain.ShiftG := MSShift747.shiftG
theorem n61 : ArcsMSChain.LeftBoundG := ArcsMSLeft746.main n54
theorem n63 : ArcsMSChain.HorizBoundG := ArcsMSHoriz746.main n54
theorem n81 : ArcsMSChain.BoxZeta := MuAnalytic749.boxZeta
theorem n76 : ArcsMSChain.ExactMu := ExactMu748.main n55
theorem n78 : ArcsMSChain.RightLineZ := RightLineZ748.main n71
theorem n80 : ArcsMSChain.ShiftMu := MuAnalytic749.shiftMu n58
theorem n82 : ArcsMSChain.SplitMu := RevSplit743.splitMu
theorem n83 : ArcsMSChain.ParamsMu := MuParams755.main
theorem n79 : ArcsMSChain.MuCore := MuCore755.main n52 n76 n78 n57 n80 n61 n63 n82 n83
theorem n77 : ArcsMSChain.MuAssembly := MuAssembly749.muAssembly
theorem n10 : ArcsMS.MuKF := Roots748.muKF_root n26 n81 n79 n77

end AuditMS

#print axioms AuditMS.n10
