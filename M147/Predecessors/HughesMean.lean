module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
移植时更新有限和连续性与集合包含接口，显式给出幂函数导数，复用核函数的连续性引理。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 MvPlan
section
/-!
# Decomposition of MeanValue into frozen statements (the paper lines 1062-1065, 1100-1115)

Statements only: every declaration below is a closed `Prop`. Nothing is proved in this file.
Paper: *Two-point Chowla and multiplicative functions at shifted primes*.
Definitions `ArcsMV.dpoly`, `ArcsMV.Ps` come from `MvDefs` (sha256 begins `94f29a5f56392aad`); the targets
`ArcsMV.MV`, `ArcsMV.MVpts`, `ArcsMV.SparseCount` come from the shapes module (sha256 begins `04f57f4dfc4761fa`).

How the pieces compose (each arrow is a proof that assumes exactly the named statements):
* `OffDiag → MV`. Expand `|dpoly N a t|²`. The diagonal gives `T ∑ |a_n|²`. An off-diagonal term is at most
 `2 |a_n a_m| / |log n - log m|`, and `2 |a_n a_m| ≤ |a_n|² + |a_m|²` with `OffDiag` gives `4 N (1 + log N) ∑ |a_n|²`.
* `MV ∧ Sob → MVpts`. Apply `Sob` at each point. The intervals `[t_r - 1/2, t_r + 1/2]` do not overlap and lie in
 `[T0 - 1/2, T0 + T + 1/2]`, of length `T + 1`. Use `2 |F| |F'| ≤ λ |F|² + λ⁻¹ |F'|²` with `λ = log N`, and `MV` for
 `F` and for `F' = dpoly N (fun n => a n * (i log n))`, whose coefficients have `|a_n i log n| ≤ |a_n| log N`.
* `MVpts ∧ Coef → SparseMV`. `Ps P Pset v (t + u) ^ j = P^{-j} (∑_p (v_p p^{iu}) p^{it})^j` is a `dpoly N c` by `Coef`.
 Split `S` by parity; the chosen points of one class are more than `1` apart and lie in `[-Y, Y]`.
* `SparseMV ∧ SparseArith → SparseCount`. Put `Y = X L^B`, `T0 = 4 Y`, `η = L^{-As}`. If `T0 < 2P`, then `S` has at
 most `2 Y + 2` elements. Otherwise take `j ≥ 1` with `(2P)^j ≤ T0 < (2P)^{j+1}`, `N = ⌊(2P)^j⌋₊`, and use
 `|Pset| < 2P`.
* `Plan` is the conjunction of all statements of this file.
-/

namespace ArcsMVPlan

open ArcsMV

/-- **Coef** (stage line 1109; the expansion `F(t) = P_s(t+u)^j = ∑_{n ≤ (2P)^j} c_n n^{it}` and the bound
"by unique factorization, `∑_n |c_n|² ≤ P^{-2j} j! |𝒫|^j`" are in the paragraph at line 1111).
For a finite set `Pset` of primes, `|v_p| ≤ 1` on `Pset`, every `j`, and every natural `N` with `N ≥ 1` and
`N ≥ p^j` for all `p ∈ Pset` (so any `N ≥ max(1, (max Pset)^j)`), there is `c` with
`(∑_{p ∈ Pset} v_p p^{it})^j = dpoly N c t` for every real `t`, and `∑_{1 ≤ n ≤ N} |c_n|² ≤ j! |Pset|^j`.
How `c` is given: existentially. On `[1, N]` it is unique, since the functions `n^{it}` are linearly independent,
and it equals `c_n = ∑_{(p_1, …, p_j) ∈ Pset^j, p_1 ⋯ p_j = n} v_{p_1} ⋯ v_{p_j}`.
How `SparseCount` uses it: apply it to `w_p = v_p p^{iu}` (still `|w_p| ≤ 1`) and multiply `c` by `P^{-j}`. That gives
`Ps P Pset v (t + u) ^ j = dpoly N c' t` with `∑ |c'_n|² ≤ P^{-2j} j! |Pset|^j`, for instance with `N = ⌊(2P)^j⌋₊`
when `Pset ⊂ [P, 2P)`. -/
def Coef : Prop :=
  ∀ (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ),
    (∀ p ∈ Pset, p.Prime) → (∀ p ∈ Pset, ‖v p‖ ≤ 1) →
    1 ≤ N → (∀ p ∈ Pset, p ^ j ≤ N) →
    ∃ c : ℕ → ℂ,
      (∀ t : ℝ, (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ j = dpoly N c t) ∧
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j

/-- **Sob** (line 1111: "`|F(t)|² ≪ ∫_{t-1/2}^{t+1/2} (|F|² + |FF'|)`"), with explicit constants `1` and `2`.
For `F = dpoly N a` and every real `t`,
`|F(t)|² ≤ ∫_{t-1/2}^{t+1/2} (|F(s)|² + 2 |F(s)| |F'(s)|) ds`.
How `F'` is expressed: as the Dirichlet polynomial `dpoly N (fun n => a n * (i log n))`, the termwise derivative of
`F`. This is the form `MVpts` uses, because `MV` then applies to `F'` directly. -/
def Sob : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (t : ℝ),
    ‖dpoly N a t‖ ^ 2 ≤
      ∫ s in (t - 1 / 2)..(t + 1 / 2),
        (‖dpoly N a s‖ ^ 2 +
          2 * ‖dpoly N a s‖ * ‖dpoly N (fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))) s‖)

/-- **PinDpoly** (pins of `dpoly`, lines 1062 and 1111; stage step 2).
`dpoly 0 a t = 0`; `dpoly 1 a t = a_1` (so the range is `1 ≤ n ≤ N`: `n = 0` is excluded, which matters because
`0 ^ 0 = 1` in Mathlib); and for `a_n = n`: `dpoly 2 a 0 = 1 + 2 = 3`, `dpoly 2 a (2π / log 2) = 3` (there
`2^{it} = e^{2πi} = 1`), and `dpoly 2 a (π / (2 log 2)) = 1 + 2i` (there `2^{it} = e^{iπ/2} = i`, which fixes the sign of
the exponent: `n^{-it}` would give `1 - 2i`). -/
def PinDpoly : Prop :=
  (∀ (a : ℕ → ℂ) (t : ℝ), dpoly 0 a t = 0) ∧
  (∀ (a : ℕ → ℂ) (t : ℝ), dpoly 1 a t = a 1) ∧
  dpoly 2 (fun n => (n : ℂ)) 0 = 3 ∧
  dpoly 2 (fun n => (n : ℂ)) (2 * Real.pi / Real.log 2) = 3 ∧
  dpoly 2 (fun n => (n : ℂ)) (Real.pi / (2 * Real.log 2)) = 1 + 2 * Complex.I

/-- **PinCpow** (stage step 2): `|n^{it}| = 1` for every natural `n ≥ 1` and every real `t`. -/
def PinCpow : Prop :=
  ∀ (n : ℕ) (t : ℝ), 1 ≤ n → ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1

/-- **PinPs** (pins of `Ps` on the two-prime set `{2, 3}`, line 1100; stage step 2).
`Ps 4 {2,3} (v_p = p) 0 = (2 + 3)/4 = 5/4` (the factor is `P⁻¹`, not `P`); `Ps 2 {2,3} (v = 1_{p=2}) (π / log 2) = -1/2`
(there `2^{it} = e^{iπ} = -1`); and the general value `Ps P {2,3} v t = P⁻¹ (v_2 2^{it} + v_3 3^{it})`. -/
def PinPs : Prop :=
  Ps 4 {2, 3} (fun p => (p : ℂ)) 0 = 5 / 4 ∧
  Ps 2 {2, 3} (fun p => if p = 2 then 1 else 0) (Real.pi / Real.log 2) = -1 / 2 ∧
  ∀ (P t : ℝ) (v : ℕ → ℂ), Ps P {2, 3} v t =
    (P : ℂ)⁻¹ * (v 2 * (2 : ℂ) ^ ((t : ℂ) * Complex.I) + v 3 * (3 : ℂ) ^ ((t : ℂ) * Complex.I))

/-- **PinInt** (the integral in `MV`, line 1062; stage step 2). For `T ≥ 0` the interval integral
`∫_{T0}^{T0+T} |dpoly N a t|² dt` of `MV` is the Lebesgue integral over `[T0, T0 + T]`, and the integrand is
integrable there (so the integral is not Lean's junk value `0` of a non-integrable function). -/
def PinInt : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ), 0 ≤ T →
    (∫ t in T0..(T0 + T), ‖dpoly N a t‖ ^ 2) = (∫ t in Set.Icc T0 (T0 + T), ‖dpoly N a t‖ ^ 2) ∧
    MeasureTheory.IntegrableOn (fun t => ‖dpoly N a t‖ ^ 2) (Set.Icc T0 (T0 + T))

/-- **NonVacA** (non-vacuity (a) of `MV`, line 1062). `MV` is sharp in its main term.
(1) `N = 1`: `∫_{T0}^{T0+T} |dpoly 1 a t|² dt = T |a_1|²` for every `a`, `T0`, `T` (against the bound `(T + 4) |a_1|²`).
(2) `N = 2`, `a = (1, 1)`, `T0 = 0`: `∫_0^T |1 + 2^{it}|² dt = 2T + 2 sin(T log 2)/log 2 ≥ T = T ∑ |a_n|² / 2`
for every `T ≥ 0`; this one exercises the oscillating term `2^{it}`. -/
def NonVacA : Prop :=
  (∀ (a : ℕ → ℂ) (T0 T : ℝ),
    (∫ t in T0..(T0 + T), ‖dpoly 1 a t‖ ^ 2) = T * ∑ n ∈ Finset.Icc 1 1, ‖a n‖ ^ 2) ∧
  (∀ T : ℝ, 0 ≤ T →
    T * (∑ _n ∈ Finset.Icc 1 2, ‖(1 : ℂ)‖ ^ 2) / 2 ≤
      ∫ t in (0 : ℝ)..T, ‖dpoly 2 (fun _ => (1 : ℂ)) t‖ ^ 2)

/-- **NonVacB** (non-vacuity (b) of `SparseCount`, lines 1100-1107, in the regime the paper uses). There are fixed
constants `As, B, ϑ, Cflat, cX` admissible for `SparseCount`, with `(2 As + 2)/Cflat < 1` (so the bound
`exp((2As+2)L/Cflat) = x^{(2As+2)/Cflat}` is below the trivial count `≈ 2 X L^B` when `X ≍ x`) and `As ≤ Cflat`, such that
for arbitrarily large `x` there are `X ∈ [x, cX x]`, `P`, `u`, `Pset`, `v` and a non-empty `S` satisfying every
hypothesis of `SparseCount`, written out exactly as in its frozen body. The extra condition `x ≤ X` is the paper's
`X ≍ x`. (By `|Ps(t)| ≤ |Pset|/P`, this needs more than `P L^{-As}` primes in `[P, 2P)`: Bertrand's single prime does not
suffice.) -/
def NonVacB : Prop :=
  ∃ (As B ϑ Cflat cX : ℝ), 0 < As ∧ 0 < B ∧ 0 < ϑ ∧ ϑ < 1 ∧ 1 ≤ Cflat ∧ 0 < cX ∧
    (2 * As + 2) / Cflat < 1 ∧ As ≤ Cflat ∧
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (S : Finset ℤ),
        x ≤ X ∧
        0 < X ∧ X ≤ cX * x ∧
        Real.log x ^ Cflat ≤ 2 * P ∧ Real.log P ≤ Real.log x ^ ϑ ∧
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) ∧
        (∀ p : ℕ, ‖v p‖ ≤ 1) ∧
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) ∧
        S.Nonempty

/-- **OffDiag** (the off-diagonal sum in the proof of `MV`, lines 1062 and 1111). For `1 ≤ n ≤ N`,
`∑_{1 ≤ m ≤ N, m ≠ n} 1 / |log n - log m| ≤ 2 N (1 + log N)`. (Here `log n - log m = log(n/m)`; the proof is
`|log(n/m)| ≥ |n - m|/N` and `∑_{m ≠ n} 1/|n - m| ≤ 2 (1 + log N)`.) -/
def OffDiag : Prop :=
  ∀ (N n : ℕ), n ∈ Finset.Icc 1 N →
    ∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ))

/-- **SparseMV** (lines 1111-1115: the display `∑_I |F(t_I)|² ≪ T_0 L ∑_n |c_n|²` and
`|𝓘| ≪ L^{2A_s j} T_0 L j! (2/P)^j`), in exact form and with no asymptotics. Let `P > 0`, `Y ≥ 0`, `η > 0`, `Pset` a
finite set of primes with `|v_p| ≤ 1` on it, and `N ≥ 1` with `p^j ≤ N` for all `p ∈ Pset`. If every `n ∈ S ⊂ ℤ` has a
`t ∈ [n, n+1)` with `|t| ≤ Y` and `|Ps P Pset v (t + u)| > η`, then
`|S| η^{2j} ≤ 2 (2Y + 1 + 4N(1 + log N)) (1 + 2 log N) j! |Pset|^j / P^{2j}`.
(Proof from `MVpts` and `Coef`: `F = Ps(· + u)^j`, two classes of `S` by parity, `MVpts` on `[-Y, Y]` for each.) -/
def SparseMV : Prop :=
  ∀ (P u Y η : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ) (S : Finset ℤ),
    0 < P → 0 ≤ Y → 0 < η →
    (∀ p ∈ Pset, p.Prime) → (∀ p ∈ Pset, ‖v p‖ ≤ 1) →
    1 ≤ N → (∀ p ∈ Pset, p ^ j ≤ N) →
    (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y ∧ η < ‖Ps P Pset v (t + u)‖) →
    (S.card : ℝ) * η ^ (2 * j) ≤
      2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ))) *
        ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j))

/-- **SparseArith** (line 1115: "the logarithm of the right side is at most `(2A_s+1) j log L + O(j + L^ϑ)`, which is at
most `(2A_s+2)L/C_♭` for large `x`"; the module's step 3), the exponent arithmetic in exact inequalities, with the
log-form `MVpts` factor, the three residue classes of the paper (factor `3`), and `|Pset| < 2P`. For the constants of
`SparseCount` there is `x0` such that for `x ≥ x0`, `L = log x`, every `X ∈ (0, cX x]` and every `P` with
`2P ≥ L^Cflat` and `log P ≤ L^ϑ`:
(small case, `T0 = 4 X L^B < 2P`) `2 X L^B + 2 ≤ exp((2As+2)L/Cflat)`;
(main case) for every `j ≥ 1` with `(2P)^j ≤ T0 < (2P)^{j+1}` and every natural `N ∈ [1, T0]`,
`3 (2 X L^B + 1 + 4N(1 + log N)) (1 + 2 log N) j! (2P)^j / P^{2j} ≤ exp((2As+2)L/Cflat) (L^{-As})^{2j}`. -/
def SparseArith : Prop :=
  ∀ (As B ϑ Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 1 ≤ Cflat → 0 < cX →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X P : ℝ),
      0 < X → X ≤ cX * x → Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
      (4 * (X * Real.log x ^ B) < 2 * P →
        2 * (X * Real.log x ^ B) + 2 ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat)) ∧
      (∀ j N : ℕ, 1 ≤ j →
        (2 * P) ^ j ≤ 4 * (X * Real.log x ^ B) → 4 * (X * Real.log x ^ B) < (2 * P) ^ (j + 1) →
        1 ≤ N → (N : ℝ) ≤ 4 * (X * Real.log x ^ B) →
        3 * ((2 * (X * Real.log x ^ B) + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              (1 + 2 * Real.log (N : ℝ))) *
            ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) ≤
          Real.exp ((2 * As + 2) * Real.log x / Cflat) * (Real.log x ^ (-As)) ^ (2 * j))

/-- **Plan**: the conjunction of all statements of this file (the decomposition of MeanValue). -/
def Plan : Prop :=
  Coef ∧ Sob ∧ PinDpoly ∧ PinCpow ∧ PinPs ∧ PinInt ∧ NonVacA ∧ NonVacB ∧ OffDiag ∧ SparseMV ∧ SparseArith

end ArcsMVPlan
end


-- 原模块 MvRows659
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659Rows
open scoped BigOperators

theorem harmonic_bound (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using harmonic_le_one_add_log N

theorem ordered_gap (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    1 / Real.log (y / x) ≤ y / (y - x) := by
  have hy : 0 < y := hx.trans hxy
  have hr : 1 < y / x := (lt_div_iff₀ hx).2 (by simpa using hxy)
  have hl : 0 < Real.log (y / x) := Real.log_pos hr
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  apply (div_le_div_iff₀ hl (sub_pos.mpr hxy)).2
  have hh := mul_le_mul_of_nonneg_left h (le_of_lt hy)
  field_simp [ne_of_gt hy] at hh
  nlinarith

theorem capped_gap (N n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnN : n ≤ N) (hmN : m ≤ N) (hne : n ≠ m) :
    1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
      (N : ℝ) / |(n : ℝ) - (m : ℝ)| := by
  have hp (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) (hvN : v ≤ N) :
      1 / |Real.log (v : ℝ) - Real.log (u : ℝ)| ≤ (N : ℝ) / |(v : ℝ) - u| := by
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have huvR : (u : ℝ) < v := by exact_mod_cast huv
    have hv0 := hu0.trans huvR
    have hg := ordered_gap (u : ℝ) (v : ℝ) hu0 huvR
    rw [Real.log_div (ne_of_gt hv0) (ne_of_gt hu0)] at hg
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hu0 huvR)), abs_of_pos (sub_pos.mpr huvR)]
    exact hg.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvN) (sub_nonneg.mpr huvR.le))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [abs_sub_comm] using hp n m hn hlt hmN
  · exact hp m n hm hgt hnN

theorem distance_row (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m|) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  let s := (Finset.Icc 1 N).erase n
  let f := fun m : ℕ => (1 : ℝ) / |(n : ℝ) - m|
  let H := ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k
  have hnN := (Finset.mem_Icc.mp hn).2
  have hleft : (∑ m ∈ s.filter (fun m => m < n), f m) ≤ H := by
    apply Finset.sum_le_sum_of_injOn (fun m => n - m)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change n - a = n - b at hab
      omega
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hm' := (Finset.mem_filter.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      dsimp [f]
      rw [Nat.cast_sub (by omega : m ≤ n), abs_of_nonneg (sub_nonneg.mpr hmR)]
    · intro k hk hnot
      exact one_div_nonneg.mpr (Nat.cast_nonneg k)
  have hright : (∑ m ∈ s.filter (fun m => ¬m < n), f m) ≤ H := by
    apply Finset.sum_le_sum_of_injOn (fun m => m - n)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a - n = b - n at hab
      omega
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm, hmn⟩ := Finset.mem_filter.mp hm
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
      have hmN := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hmn := (Finset.mem_filter.mp hm).2
      have hmR : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
      dsimp [f]
      rw [Nat.cast_sub (by omega : n ≤ m), abs_of_nonpos (sub_nonpos.mpr hmR), neg_sub]
    · intro k hk hnot
      exact one_div_nonneg.mpr (Nat.cast_nonneg k)
  have hH : H ≤ 1 + Real.log (N : ℝ) := harmonic_bound N
  calc
    _ = (∑ m ∈ s.filter (fun m => m < n), f m) + (∑ m ∈ s.filter (fun m => ¬m < n), f m) :=
      (Finset.sum_filter_add_sum_filter_not s (fun m => m < n) f).symm
    _ ≤ H + H := add_le_add hleft hright
    _ ≤ _ := by linarith

theorem off_diagonal : ArcsMVPlan.OffDiag := by
  intro N n hn
  have h : (∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) ≤
      (N : ℝ) * ∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hmn, hm⟩ := Finset.mem_erase.mp hm
    simpa only [mul_one_div] using capped_gap N n m
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
      (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hm).2 (Ne.symm hmn)
  calc
    _ ≤ _ := h
    _ ≤ (N : ℝ) * (2 * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (distance_row N n hn) (Nat.cast_nonneg N)
    _ = _ := by ring

end MV659Rows
end


-- 原模块 MvCore659
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659
open scoped BigOperators
open Complex ArcsMV

theorem phase_formula (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = exp (((Real.log (n : ℝ) : ℂ) * I) * t) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  congr 1
  ring

theorem phase_norm (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [phase_formula n hn t]
  simp only [Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, sub_self, Real.exp_zero]

theorem phase_pair (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) * (starRingEnd ℂ) ((m : ℂ) ^ ((t : ℂ) * I)) =
      exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [phase_formula n hn t, phase_formula m hm t, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

theorem phase_continuous (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun t : ℝ => (n : ℂ) ^ ((t : ℂ) * I)) := by
  simp_rw [phase_formula n hn]
  fun_prop

theorem poly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul (phase_continuous n (Finset.mem_Icc.mp hn).1)

theorem norm_exp_integral (c A B : ℝ) (hc : c ≠ 0) :
    ‖∫ t in A..B, Complex.exp (((c : ℂ) * I) * t)‖ ≤ 2 / |c| := by
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hc) I_ne_zero), norm_div]
  have hu (t : ℝ) : ‖Complex.exp (((c : ℂ) * I) * t)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hnum : ‖Complex.exp (((c : ℂ) * I) * B) -
      Complex.exp (((c : ℂ) * I) * A)‖ ≤ (2 : ℝ) := by
    calc _ ≤ ‖Complex.exp (((c : ℂ) * I) * B)‖ +
        ‖Complex.exp (((c : ℂ) * I) * A)‖ := norm_sub_le _ _
      _ = 2 := by rw [hu, hu]; norm_num
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] using div_le_div_of_nonneg_right hnum (norm_nonneg ((c : ℂ) * I))

theorem square_expansion (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖dpoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (a n * (starRingEnd ℂ) (a m)) *
          exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [dpoly, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul]
  calc
    _ = (a n * (starRingEnd ℂ) (a m)) *
        ((n : ℂ) ^ ((t : ℂ) * I) * (starRingEnd ℂ) ((m : ℂ) ^ ((t : ℂ) * I))) := by ring
    _ = _ := by rw [phase_pair n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1]

theorem empty_pin (a : ℕ → ℂ) (t : ℝ) : dpoly 0 a t = 0 := by simp [dpoly]
theorem one_pin (a : ℕ → ℂ) (t : ℝ) : dpoly 1 a t = a 1 := by simp [dpoly]
theorem one_integral (a : ℕ → ℂ) (T0 T : ℝ) :
    (∫ t in T0..T0 + T, ‖dpoly 1 a t‖ ^ 2) = T * ‖a 1‖ ^ 2 := by
  simp [one_pin, intervalIntegral.integral_const, smul_eq_mul]

end MV659
end


-- 原模块 MvIntegral659
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659
noncomputable section
open scoped BigOperators
open Complex ArcsMV

theorem square_integral (N : ℕ) (a : ℕ → ℂ) (A B : ℝ) :
    ((∫ t in A..B, ‖dpoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (a n * (starRingEnd ℂ) (a m)) *
          (∫ t in A..B, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ))) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [square_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hm
      exact intervalIntegral.integral_const_mul _ _
    · intro m hm
      exact (by fun_prop : Continuous (fun t : ℝ =>
        (a n * (starRingEnd ℂ) (a m)) * exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))).intervalIntegrable A B
  · intro n hn
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro m hm
    fun_prop

def weight (n m : ℕ) : ℝ := if n = m then 0 else 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|

theorem weight_symm (n m : ℕ) : weight n m = weight m n := by
  simp only [weight, eq_comm, abs_sub_comm]

theorem weight_row (h : ArcsMVPlan.OffDiag) (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    ∑ m ∈ Finset.Icc 1 N, weight n m ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  calc
    _ = ∑ m ∈ (Finset.Icc 1 N).erase n, weight n m :=
      (Finset.sum_erase _ (by simp [weight])).symm
    _ = ∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [weight, Ne.symm (Finset.mem_erase.mp hm).1]
    _ ≤ _ := h N n hn

theorem schur_sum (s : Finset ℕ) (q : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hq : ∀ n ∈ s, 0 ≤ q n) (hw : ∀ n m, w n m = w m n)
    (hr : ∀ n ∈ s, ∑ m ∈ s, w n m ≤ C) :
    ∑ n ∈ s, ∑ m ∈ s, (q n + q m) * w n m ≤ 2 * C * ∑ n ∈ s, q n := by
  have heq : (∑ n ∈ s, ∑ m ∈ s, q m * w n m) = ∑ n ∈ s, q n * ∑ m ∈ s, w n m := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hw m n]
  calc
    _ = (∑ n ∈ s, q n * ∑ m ∈ s, w n m) + (∑ n ∈ s, ∑ m ∈ s, q m * w n m) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * ∑ n ∈ s, q n * ∑ m ∈ s, w n m := by rw [heq]; ring
    _ ≤ 2 * ∑ n ∈ s, q n * C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hr n hn) (hq n hn)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem frequency_ne (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (n : ℝ) = m := (Real.strictMonoOn_log.injOn hn0 hm0) (sub_eq_zero.mp h)
  exact hne (by exact_mod_cast he)

theorem kernel_bound (a : ℕ → ℂ) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (A T : ℝ) :
    ((a n * (starRingEnd ℂ) (a m)) *
      (∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))).re ≤
      (if n = m then T * ‖a n‖ ^ 2 else 0) + (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m := by
  by_cases hnm : n = m
  · subst m
    have hh : (a n).re * (a n).re + (a n).im * (a n).im = ‖a n‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      rfl
    simp only [weight, ite_true, sub_self, Complex.ofReal_zero, zero_mul,
      exp_zero, intervalIntegral.integral_const, add_sub_cancel_left,
      Complex.real_smul, mul_one, Complex.mul_re, map_mul, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_neg, sub_neg_eq_add, mul_zero, add_zero]
    rw [hh]
    exact le_of_eq (mul_comm _ _)
  · have hc := frequency_ne n m hn hm hnm
    have hi := norm_exp_integral (Real.log (n : ℝ) - Real.log (m : ℝ)) A (A + T) hc
    have hq : 2 * ‖a n‖ * ‖a m‖ ≤ ‖a n‖ ^ 2 + ‖a m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a n‖ - ‖a m‖)]
    simp only [ite_eq_right hnm, zero_add, weight]
    calc
      _ ≤ ‖(a n * (starRingEnd ℂ) (a m)) *
        (∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))‖ := re_le_norm _
      _ = (‖a n‖ * ‖a m‖) * ‖∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ))‖ := by
        simp only [norm_mul, Complex.norm_conj]
      _ ≤ (‖a n‖ * ‖a m‖) * (2 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (2 * ‖a n‖ * ‖a m‖) * (1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (one_div_nonneg.mpr (abs_nonneg _))

theorem mean_value_from_rows (h : ArcsMVPlan.OffDiag) : ArcsMV.MV := by
  intro N a A T hT
  have he := congrArg (fun z : ℂ => Complex.reCLM z) (square_integral N a A (A + T))
  simp only [map_sum, Complex.reCLM_apply, Complex.ofReal_re] at he
  rw [he]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ((if n = m then T * ‖a n‖ ^ 2 else 0) + (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m) := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      exact kernel_bound a n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1 A T
    _ = T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
    _ ≤ T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        2 * (2 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
      apply add_le_add_right
      exact schur_sum _ _ _ _ (fun n hn => sq_nonneg _) weight_symm (fun n hn => weight_row h N n hn)
    _ = _ := by ring

end
end MV659
end


-- 原模块 MvProof659
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659

/-- The frozen mean-value target; the paper 1062-1065 and 1111. -/
theorem main (h : ArcsMVPlan.OffDiag) : ArcsMV.MV := mean_value_from_rows h


end MV659
end


-- 原模块 MvDefsReg
section
theorem MvDefsReg.registered : True := trivial
end


-- 原模块 SobProof663
section
/-!
# Proof of `ArcsMVPlan.Sob` (MeanValue, the paper line 1111)

`|F(t)|² ≤ ∫_{t-1/2}^{t+1/2} (|F(s)|² + 2 |F(s)| |G(s)|) ds` for `F = dpoly N a` and
`G = dpoly N (fun n => a n * (i log n))`.

Argument.
1. `F` is differentiable with `F' = G` (termwise: `d/dx n^{ix} = n^{ix} (i log n)` for `n ≥ 1`).
2. `φ = |F|²` has `φ' = 2 ⟪F, G⟫_ℝ`, so `|φ'| ≤ 2 |F| |G|`.
3. For `s ∈ [t - 1/2, t + 1/2]`, the fundamental theorem of calculus gives
 `φ(t) - φ(s) = ∫_s^t φ' ≤ ∫_{t-1/2}^{t+1/2} |φ'| =: C`.
4. Integrate `φ(t) ≤ φ(s) + C` over `s ∈ [t - 1/2, t + 1/2]` (length `1`):
 `φ(t) ≤ ∫ φ + C ≤ ∫ φ + ∫ 2 |F| |G| = ∫ (φ + 2 |F| |G|)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SobGate663

open Complex ArcsMV MeasureTheory

/-- `d/dx n^{ix} = n^{ix} (i log n)` for `n ≥ 1`. -/
theorem cpow_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (n : ℂ) ^ ((x : ℂ) * I))
      ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ))) t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := (((hasDerivAt_id (t : ℂ)).mul_const I).const_cpow (Or.inl hn0)).comp_ofReal
  have e : (n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ)) =
      (n : ℂ) ^ (id (t : ℂ) * I) * Complex.log (n : ℂ) * (1 * I) := by
    rw [← Complex.natCast_log]
    simp only [id_eq, one_mul]
    ring
  rw [e]
  exact h

/-- The explicit form of `dpoly N a` as a function. -/
theorem dpoly_eq_fun (N : ℕ) (a : ℕ → ℂ) :
    dpoly N a = fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I) := by
  funext s
  rfl

/-- `F = dpoly N a` is differentiable, with derivative `dpoly N (fun n => a n * (i log n))`. -/
theorem dpoly_hasDerivAt (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dpoly N a)
      (dpoly N (fun n => a n * (I * (Real.log (n : ℝ) : ℂ))) t) t := by
  have h : HasDerivAt (fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I))
      (∑ n ∈ Finset.Icc 1 N,
        a n * ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ)))) t :=
    HasDerivAt.fun_sum (fun n hn =>
      (cpow_hasDerivAt n (Finset.mem_Icc.mp hn).1 t).const_mul (a n))
  have e : dpoly N (fun n => a n * (I * (Real.log (n : ℝ) : ℂ))) t =
      ∑ n ∈ Finset.Icc 1 N,
        a n * ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ))) := by
    unfold dpoly
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [dpoly_eq_fun N a, e]
  exact h

/-- Every `dpoly N a` is continuous in `t`. -/
theorem dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) :=
  continuous_iff_continuousAt.2 fun t => (dpoly_hasDerivAt N a t).continuousAt

/-- The pointwise Sobolev bound for any `F : ℝ → ℂ` with continuous derivative `G`. -/
theorem sob_general (F G : ℝ → ℂ) (hF : ∀ s, HasDerivAt F (G s) s) (hGc : Continuous G)
    (t : ℝ) :
    ‖F t‖ ^ 2 ≤ ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖F s‖ ^ 2 + 2 * ‖F s‖ * ‖G s‖) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  -- `φ = ‖F‖ ^ 2` and its derivative `φ' = 2 ⟪F, G⟫_ℝ`
  have hφ : ∀ s, HasDerivAt (fun x => ‖F x‖ ^ 2) (2 * inner ℝ (F s) (G s)) s :=
    fun s => (hF s).norm_sq
  have hφ'c : Continuous (fun s => 2 * inner ℝ (F s) (G s)) :=
    continuous_const.mul (hFc.inner hGc)
  have hφ'le : ∀ s, ‖2 * inner ℝ (F s) (G s)‖ ≤ 2 * ‖F s‖ * ‖G s‖ := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F s) (G s)) (by norm_num)
  have hAB : t - 1 / 2 ≤ t + 1 / 2 := by linarith
  have hBA : t + 1 / 2 - (t - 1 / 2) = 1 := by ring
  -- `C = ∫ |φ'|` over the whole interval
  have hC : ∀ s ∈ Set.Icc (t - 1 / 2) (t + 1 / 2),
      ‖F t‖ ^ 2 - ‖F s‖ ^ 2 ≤
        ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
    intro s hs
    have ht : t ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) := ⟨by linarith, by linarith⟩
    have hftc : ∫ u in s..t, 2 * inner ℝ (F u) (G u) = ‖F t‖ ^ 2 - ‖F s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x)
        (hφ'c.intervalIntegrable s t)
    have hsub : Set.uIoc s t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
      intro x hx
      rw [Set.mem_uIoc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_le_of_lt hs.1 h1, le_trans h2 ht.2⟩
      · exact ⟨lt_of_le_of_lt ht.1 h1, le_trans h2 hs.2⟩
    have h1 : ‖∫ u in s..t, 2 * inner ℝ (F u) (G u)‖ ≤
        ∫ u in Set.uIoc s t, ‖2 * inner ℝ (F u) (G u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    have h2 : ∫ u in Set.uIoc s t, ‖2 * inner ℝ (F u) (G u)‖ ≤
        ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
      apply setIntegral_mono_set
      · exact (hφ'c.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact Filter.Eventually.of_forall (fun u => norm_nonneg _)
      · exact Filter.Eventually.of_forall (fun _ hx => hsub hx)
    have h3 : ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ =
        ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ :=
      (intervalIntegral.integral_of_le hAB).symm
    rw [← hftc]
    calc ∫ u in s..t, 2 * inner ℝ (F u) (G u)
        ≤ ‖∫ u in s..t, 2 * inner ℝ (F u) (G u)‖ := Real.le_norm_self _
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
  have hint1 : IntervalIntegrable (fun s => ‖F s‖ ^ 2) volume (t - 1 / 2) (t + 1 / 2) :=
    (hFc.norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s => 2 * ‖F s‖ * ‖G s‖) volume
      (t - 1 / 2) (t + 1 / 2) :=
    ((continuous_const.mul hFc.norm).mul hGc.norm).intervalIntegrable _ _
  have hintC : IntervalIntegrable (fun s => ‖2 * inner ℝ (F s) (G s)‖) volume
      (t - 1 / 2) (t + 1 / 2) :=
    hφ'c.norm.intervalIntegrable _ _
  -- integrate `φ(t) ≤ φ(s) + C` over `s`
  have step2 : ‖F t‖ ^ 2 ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
      ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
    have h := intervalIntegral.integral_mono_on hAB
      (intervalIntegrable_const (c := ‖F t‖ ^ 2))
      (hint1.add (intervalIntegrable_const
        (c := ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖)))
      (fun s hs => by have := hC s hs; linarith)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, hBA, one_smul, one_smul] at h
    exact h
  have step3 : ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ ≤
      ∫ s in (t - 1 / 2)..(t + 1 / 2), 2 * ‖F s‖ * ‖G s‖ :=
    intervalIntegral.integral_mono_on hAB hintC hint2 (fun s _ => hφ'le s)
  calc ‖F t‖ ^ 2
      ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
          ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := step2
    _ ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
          ∫ s in (t - 1 / 2)..(t + 1 / 2), 2 * ‖F s‖ * ‖G s‖ := by linarith
    _ = ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖F s‖ ^ 2 + 2 * ‖F s‖ * ‖G s‖) :=
        (intervalIntegral.integral_add hint1 hint2).symm

/-- **Sob** (the paper line 1111), the frozen statement `ArcsMVPlan.Sob` of MvPlan.lean. -/
theorem sob : ArcsMVPlan.Sob := by
  unfold ArcsMVPlan.Sob
  intro N a t
  exact sob_general (dpoly N a) (dpoly N (fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))))
    (dpoly_hasDerivAt N a) (dpoly_continuous N _) t

end SobGate663
end


-- 原模块 CoefCount664
section
/-! Coefficient counting. Adapted from the n23 pricing proof,
with fresh declaration names; frozen definitions imported unchanged. -/

namespace CoefCount664

open Finset Complex

/-- The coefficient of `n^{it}` in `(∑_{p ∈ Pset} v_p p^{it})^j`: the sum of `∏ v (x i)` over
tuples `x : Fin j → Pset` with product `n`. -/
noncomputable def coef (Pset : Finset ℕ) (v : ℕ → ℂ) (j n : ℕ) : ℂ :=
  ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, ∏ i, v (x i)

/-- `∏ (g i)^z = (∏ g i)^z` for natural bases (risk probe 1). -/
theorem prod_natCast_cpow {ι : Type*} (s : Finset ι) (g : ι → ℕ) (z : ℂ) :
    ∏ i ∈ s, ((g i : ℂ) ^ z) = ((∏ i ∈ s, g i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Nat.cast_mul, natCast_mul_natCast_cpow]

theorem pow_sum_eq (Pset : Finset ℕ) (v : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ z) ^ j =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin j => Pset), (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ z := by
  rw [← Fin.prod_const j, prod_univ_sum (fun _ : Fin j => Pset) (fun _ p => v p * (p : ℂ) ^ z)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_natCast_cpow]

/-- Coef identity: every `N ≥ (max Pset)^j`. -/
theorem pow_sum_eq_dpoly (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hP : ∀ p ∈ Pset, p.Prime) (hN : (Pset.sup id) ^ j ≤ N) (t : ℝ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = ArcsMV.dpoly N (coef Pset v j) t := by
  classical
  rw [pow_sum_eq, ArcsMV.dpoly]
  unfold coef
  symm
  calc ∑ n ∈ Icc 1 N, (∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          ∏ i, v (x i)) * (n : ℂ) ^ ((t : ℂ) * I)
      = ∑ n ∈ Icc 1 N, ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ ((t : ℂ) * I) := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]
    _ = _ := by
        refine sum_fiberwise_of_maps_to (fun x hx => ?_) _
        rw [Fintype.mem_piFinset] at hx
        rw [mem_Icc]
        constructor
        · exact Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hP _ (hx i)).ne_zero)
        · calc ∏ i, x i ≤ (Pset.sup id) ^ (univ : Finset (Fin j)).card :=
                prod_le_pow_card _ _ _ fun i _ => le_sup (f := id) (hx i)
            _ = (Pset.sup id) ^ j := by rw [card_univ, Fintype.card_fin]
            _ ≤ N := hN

theorem norm_coef_le (Pset : Finset ℕ) (v : ℕ → ℂ) (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j n : ℕ) :
    ‖coef Pset v j n‖ ≤
      (((Fintype.piFinset fun _ : Fin j => Pset).filter (fun x => ∏ i, x i = n)).card : ℝ) := by
  unfold coef
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, ‖∏ i, v (x i)‖
      ≤ ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, (1 : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        have hx' := Fintype.mem_piFinset.1 (mem_filter.1 hx).1
        rw [norm_prod]
        exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hv _ (hx' i))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- Tuples of primes with the same product are permutations of one another, so a fiber has
at most `j!` elements (risk probe 2: unique factorization + `Tuple.sort`). -/
theorem fiber_card_le (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (j : ℕ) (x : Fin j → ℕ)
    (hx : x ∈ Fintype.piFinset fun _ : Fin j => Pset) :
    ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = ∏ i, x i)).card
      ≤ j.factorial := by
  classical
  have key : (Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = ∏ i, x i) ⊆
      (univ : Finset (Equiv.Perm (Fin j))).image (fun σ : Equiv.Perm (Fin j) => x ∘ ⇑σ) := by
    intro y hy
    rw [mem_filter, Fintype.mem_piFinset] at hy
    rw [Fintype.mem_piFinset] at hx
    have hxp : ∀ p ∈ List.ofFn x, p.Prime := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hP _ (hx i)
    have hyp : ∀ p ∈ List.ofFn y, p.Prime := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hP _ (hy.1 i)
    have h1 := Nat.primeFactorsList_unique (Fin.prod_ofFn x) hxp
    have h2 := Nat.primeFactorsList_unique ((Fin.prod_ofFn y).trans hy.2) hyp
    have hperm : List.Perm (List.ofFn y) (List.ofFn x) := h2.trans h1.symm
    have hs : y ∘ Tuple.sort y = x ∘ Tuple.sort x :=
      List.ofFn_injective <|
        (((Tuple.sort y).ofFn_comp_perm y).trans
          (hperm.trans ((Tuple.sort x).ofFn_comp_perm x).symm)).eq_of_pairwise'
          (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
          (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
    rw [mem_image]
    refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, mem_univ _, ?_⟩
    funext i
    have h := congrFun hs ((Tuple.sort y)⁻¹ i)
    have hi : (Tuple.sort y) ((Tuple.sort y)⁻¹ i) = i := by
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, hi] at h
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    exact h.symm
  calc _ ≤ ((univ : Finset (Equiv.Perm (Fin j))).image
          (fun σ : Equiv.Perm (Fin j) => x ∘ ⇑σ)).card := card_le_card key
    _ ≤ (univ : Finset (Equiv.Perm (Fin j))).card := card_image_le
    _ = j.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

theorem fiber_card_le' (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (j n : ℕ) :
    ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = n)).card
      ≤ j.factorial := by
  classical
  by_cases h : ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = n)).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hxn := (mem_filter.1 hx).2
    have := fiber_card_le Pset hP j x (mem_filter.1 hx).1
    rw [hxn] at this
    exact this
  · rw [not_nonempty_iff_eq_empty.1 h, card_empty]; exact Nat.zero_le _

/-- Coef bound, for every `N`. -/
theorem coef_l2 (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (v : ℕ → ℂ)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖coef Pset v j n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j := by
  classical
  have hr : ∀ n, (((Fintype.piFinset fun _ : Fin j => Pset).filter
      (fun y => ∏ i, y i = n)).card : ℝ) ≤ j.factorial := fun n => by
    exact_mod_cast fiber_card_le' Pset hP j n
  calc ∑ n ∈ Icc 1 N, ‖coef Pset v j n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 N, (((Fintype.piFinset fun _ : Fin j => Pset).filter
          (fun y => ∏ i, y i = n)).card : ℝ) * (j.factorial : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        have h1 := norm_coef_le Pset v hv j n
        have h0 := norm_nonneg (coef Pset v j n)
        rw [sq]
        exact (mul_le_mul h1 h1 h0 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hr n) (Nat.cast_nonneg _))
    _ = (j.factorial : ℝ) * ((((Fintype.piFinset fun _ : Fin j => Pset).filter
          (fun y => ∏ i, y i ∈ Icc 1 N)).card : ℕ) : ℝ) := by
        rw [← sum_mul, mul_comm, ← sum_card_fiberwise_eq_card_filter
          (Fintype.piFinset fun _ : Fin j => Pset) (Icc 1 N) (fun y => ∏ i, y i), Nat.cast_sum]
    _ ≤ (j.factorial : ℝ) * (((Fintype.piFinset fun _ : Fin j => Pset).card : ℕ) : ℝ) := by
        gcongr
        exact filter_subset _ _
    _ = (j.factorial : ℝ) * (Pset.card : ℝ) ^ j := by
        rw [Fintype.card_piFinset_const]; push_cast; ring

/-- Coef in one statement (the issue's Question 1 form). -/
theorem Coef_probe (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (v : ℕ → ℂ)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j : ℕ) :
    ∃ c : ℕ → ℂ, (∀ N : ℕ, (Pset.sup id) ^ j ≤ N → ∀ t : ℝ,
        (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = ArcsMV.dpoly N c t) ∧
      ∀ N : ℕ, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j :=
  ⟨coef Pset v j, fun N hN t => pow_sum_eq_dpoly Pset v j N hP hN t,
    fun N => coef_l2 Pset hP v hv j N⟩

end CoefCount664
end


-- 原模块 CoefProof664
section
/-! Exact frozen Coef theorem, unit. Adapted from n23 in a fresh namespace. -/

namespace CoefProof664

open Finset Complex CoefCount664

theorem identity_of_mapsTo (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hmap : ∀ x ∈ Fintype.piFinset (fun _ : Fin j => Pset), ∏ i, x i ∈ Icc 1 N) (t : ℝ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = ArcsMV.dpoly N (coef Pset v j) t := by
  classical
  rw [pow_sum_eq, ArcsMV.dpoly]
  unfold coef
  symm
  calc ∑ n ∈ Icc 1 N, (∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          ∏ i, v (x i)) * (n : ℂ) ^ ((t : ℂ) * I)
      = ∑ n ∈ Icc 1 N, ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ ((t : ℂ) * I) := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]
    _ = _ := sum_fiberwise_of_maps_to hmap _

theorem coef_frozen : ArcsMVPlan.Coef := by
  intro Pset v j N hP hv hN1 hN
  refine ⟨coef Pset v j, fun t => identity_of_mapsTo Pset v j N (fun x hx => ?_) t,
    coef_l2 Pset hP v hv j N⟩
  rw [Fintype.mem_piFinset] at hx
  rw [mem_Icc]
  refine ⟨Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hP _ (hx i)).ne_zero), ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hN1
  · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup Pset ⟨x ⟨0, hj⟩, hx ⟨0, hj⟩⟩ id
    calc ∏ i, x i ≤ (Pset.sup id) ^ (univ : Finset (Fin j)).card :=
          prod_le_pow_card _ _ _ fun i _ => le_sup (f := id) (hx i)
      _ = p ^ j := by rw [card_univ, Fintype.card_fin, hsup]; rfl
      _ ≤ N := hN p hp

end CoefProof664
end


-- 原模块 MVptsIntervals666
section
namespace MVptsProof666
open MeasureTheory

/-- Half-open intervals avoid double counting at exact spacing one. -/
theorem half_intervals_disjoint (s t : ℝ) (h : 1 ≤ |s - t|) :
    Disjoint (Set.Ioc (s - 1/2) (s + 1/2)) (Set.Ioc (t - 1/2) (t + 1/2)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases le_abs.mp h with h | h <;> rcases hx with ⟨hx1,hx2⟩ <;>
    rcases hy with ⟨hy1,hy2⟩ <;> linarith

/-- Sum integrals over the unit neighborhoods, then enlarge the union. -/
theorem sum_half_integrals (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (T0 T : ℝ) (pts : Finset ℝ) (hT : 0 ≤ T)
    (hmem : ∀ t ∈ pts, T0 ≤ t ∧ t ≤ T0 + T)
    (hsep : ∀ t ∈ pts, ∀ t' ∈ pts, t ≠ t' → 1 ≤ |t - t'|) :
    (∑ t ∈ pts, ∫ x in (t - 1/2)..(t + 1/2), f x) ≤
      ∫ x in (T0 - 1/2)..(T0 + T + 1/2), f x := by
  have hdis : (↑pts : Set ℝ).Pairwise
      (Function.onFun Disjoint (fun t => Set.Ioc (t - 1/2) (t + 1/2))) := by
    intro s hs t ht hst
    exact half_intervals_disjoint s t (hsep s hs t ht hst)
  have hsub : (⋃ t ∈ pts, Set.Ioc (t - 1/2) (t + 1/2)) ⊆
      Set.Ioc (T0 - 1/2) (T0 + T + 1/2) := by
    apply Set.iUnion_subset
    intro t
    apply Set.iUnion_subset
    intro ht x hx
    rcases hmem t ht with ⟨hlo, hhi⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    _ = ∑ t ∈ pts, ∫ x in Set.Ioc (t - 1/2) (t + 1/2), f x := by
      apply Finset.sum_congr rfl
      intro t ht
      exact intervalIntegral.integral_of_le (by linarith)
    _ = ∫ x in ⋃ t ∈ pts, Set.Ioc (t - 1/2) (t + 1/2), f x :=
      (integral_biUnion_finset pts (fun _ _ => measurableSet_Ioc) hdis
        (fun _ _ => hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).symm
    _ ≤ ∫ x in Set.Ioc (T0 - 1/2) (T0 + T + 1/2), f x :=
      setIntegral_mono_set
        (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hsub)
    _ = _ := (intervalIntegral.integral_of_le (by linarith)).symm

end MVptsProof666
end


-- 原模块 MVptsAnalysis666
section
namespace MVptsProof666
open MeasureTheory ArcsMV

/-- Every term in the frozen polynomial has a nonzero natural base. -/
theorem continuous_dpoly (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
  exact continuous_const.mul
    ((Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl hn0))

/-- The coefficient vector in Sob has energy at most log(N)^2 times the original. -/
theorem derivative_energy (N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ‖a n * (Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_natCast_nonneg n), one_mul, mul_pow]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg N)).2
          (Real.log_le_log hn0 hnN')) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Integral Cauchy-Schwarz on an arbitrary finite interval. -/
theorem cauchy_interval (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (A B : ℝ) (hAB : A ≤ B) :
    (∫ t in A..B, ‖F t‖ * ‖G t‖) ≤
      Real.sqrt (∫ t in A..B, ‖F t‖ ^ 2) *
      Real.sqrt (∫ t in A..B, ‖G t‖ ^ 2) := by
  have hf : MemLp (fun t => ‖F t‖) 2 (volume.restrict (Set.Ioc A B)) := by
    apply (memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2
    exact (hF.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg : MemLp (fun t => ‖G t‖) 2 (volume.restrict (Set.Ioc A B)) := by
    apply (memLp_two_iff_integrable_sq hG.norm.aestronglyMeasurable).2
    exact (hG.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall (fun t => norm_nonneg (F t)))
    (Filter.Eventually.of_forall (fun t => norm_nonneg (G t)))
    (by simpa using hf) (by simpa using hg)
  simpa only [intervalIntegral.integral_of_le hAB, Real.rpow_two,
    ← Real.sqrt_eq_rpow] using h

/-- This square-root calculation does not divide by L, so it includes L=0. -/
theorem sqrt_product_bound (X Y C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hX : X ≤ C) (hY : Y ≤ L ^ 2 * C) :
    Real.sqrt X * Real.sqrt Y ≤ L * C := by
  calc
    _ ≤ Real.sqrt C * Real.sqrt (L ^ 2 * C) :=
      mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = L * C := by
      rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
      calc
        Real.sqrt C * (L * Real.sqrt C) = L * (Real.sqrt C * Real.sqrt C) := by ring
        _ = L * C := by rw [Real.mul_self_sqrt hC]

end MVptsProof666
end


-- 原模块 MVptsRoot666
section
namespace MVptsProof666
open ArcsMV

/-- The unchanged frozen target, with exactly the two requested hypotheses. -/
theorem main (hmv : ArcsMV.MV) (hsob : ArcsMVPlan.Sob) : ArcsMV.MVpts := by
  intro N a T0 T pts hT hmem hsep
  let b : ℕ → ℂ := fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))
  let L : ℝ := Real.log (N : ℝ)
  let C : ℝ := T + 1 + 4 * (N : ℝ) * (1 + L)
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hL : 0 ≤ L := Real.log_natCast_nonneg N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hAB : T0 - 1/2 ≤ T0 + T + 1/2 := by linarith
  have hlen : T0 - 1/2 + (T + 1) = T0 + T + 1/2 := by ring
  have hF := continuous_dpoly N a
  have hG := continuous_dpoly N b
  have hIF : (∫ t in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a t‖ ^ 2) ≤ C * E := by
    have h := hmv N a (T0 - 1/2) (T + 1) (by linarith)
    rw [hlen] at h
    exact h
  have hIG : (∫ t in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N b t‖ ^ 2) ≤
      L ^ 2 * (C * E) := by
    have h := hmv N b (T0 - 1/2) (T + 1) (by linarith)
    rw [hlen] at h
    calc
      _ ≤ C * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := h
      _ ≤ C * (L ^ 2 * E) := mul_le_mul_of_nonneg_left (derivative_energy N a) hC
      _ = _ := by ring
  have hcross : (∫ t in (T0 - 1/2)..(T0 + T + 1/2),
      ‖dpoly N a t‖ * ‖dpoly N b t‖) ≤ L * (C * E) := by
    exact (cauchy_interval _ _ hF hG _ _ hAB).trans
      (sqrt_product_bound _ _ (C * E) L (mul_nonneg hC hE) hL hIF hIG)
  let f : ℝ → ℝ := fun t => ‖dpoly N a t‖ ^ 2 + 2 * ‖dpoly N a t‖ * ‖dpoly N b t‖
  have hf : Continuous f := (hF.norm.pow 2).add ((continuous_const.mul hF.norm).mul hG.norm)
  have hfn : ∀ t, 0 ≤ f t := by intro t; dsimp [f]; positivity
  calc
    _ ≤ ∑ t ∈ pts, ∫ s in (t - 1/2)..(t + 1/2), f s := by
      apply Finset.sum_le_sum
      intro t ht
      exact hsob N a t
    _ ≤ ∫ s in (T0 - 1/2)..(T0 + T + 1/2), f s :=
      sum_half_integrals f hf hfn T0 T pts hT hmem hsep
    _ = (∫ s in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a s‖ ^ 2) +
        2 * (∫ s in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a s‖ * ‖dpoly N b s‖) := by
      dsimp [f]
      have hi1 : IntervalIntegrable (fun s => ‖dpoly N a s‖ ^ 2)
          MeasureTheory.volume (T0 - 1/2) (T0 + T + 1/2) :=
        (hF.norm.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => 2 * ‖dpoly N a s‖ * ‖dpoly N b s‖)
          MeasureTheory.volume (T0 - 1/2) (T0 + T + 1/2) :=
        ((continuous_const.mul hF.norm).mul hG.norm).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2]
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
    _ ≤ C * E + 2 * (L * (C * E)) := add_le_add hIF (mul_le_mul_of_nonneg_left hcross (by norm_num))
    _ = _ := by dsimp [C, E, L]; ring

end MVptsProof666
end


-- 原模块 Threshold667
section
namespace SparseArith667
open Filter
open scoped Topology

theorem pow_ratio_limit (t : ℝ) (ht : t < 1) :
    Tendsto (fun L : ℝ => L ^ t / L) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < 1 - t by linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [show -(1 - t) = t - 1 by ring, Real.rpow_sub_one hL.ne']

theorem eventual_budget (A B t C d : ℝ) (hA : 0 < A) (ht : t < 1) (hC : 0 < C) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      2 ≤ L ∧ 2 ≤ Real.log L ∧
      L + B * Real.log L + d ≤ 2 * L ∧
      Real.log 3 + L ^ t ≤ (2 * A + 2) * L / C ∧
      ((2 * A + 1) * B + 2 * C) * Real.log L +
        ((2 * A + 1) * d + C * Real.log 420) +
        4 * Real.log 2 * L / Real.log L + C * L ^ t ≤ L := by
  have hl : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc (c : ℝ) : Tendsto (fun L : ℝ => c / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi : Tendsto (fun L : ℝ => (4 * Real.log 2) / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp := pow_ratio_limit t ht
  have hU : Tendsto (fun L : ℝ => B * (Real.log L / L) + d / L) atTop (𝓝 0) := by
    simpa using (hl.const_mul B).add (hc d)
  have hS : Tendsto (fun L : ℝ => Real.log 3 / L + L ^ t / L) atTop (𝓝 0) := by
    simpa using (hc (Real.log 3)).add hp
  have hE : Tendsto (fun L : ℝ =>
      (((2 * A + 1) * B + 2 * C) * (Real.log L / L) +
        ((2 * A + 1) * d + C * Real.log 420) / L) +
        (4 * Real.log 2) / Real.log L + C * (L ^ t / L)) atTop (𝓝 0) := by
    simpa using (((hl.const_mul _).add (hc _)).add hi).add (hp.const_mul C)
  have hspos : 0 < (2 * A + 2) / C := div_pos (by linarith) hC
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    hU.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hS.eventually_lt_const hspos,
    hE.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with L hL hell hu hs he
  have hLp : 0 < L := by linarith
  have hellp : 0 < Real.log L := by linarith
  refine ⟨hL, hell, ?_, ?_, ?_⟩
  · have hu' := (mul_le_mul_of_nonneg_right hu.le hLp.le)
    have hid : (B * (Real.log L / L) + d / L) * L = B * Real.log L + d := by
      field_simp
    rw [hid, one_mul] at hu'
    linarith
  · have hs' := mul_le_mul_of_nonneg_right hs.le hLp.le
    have hid : (Real.log 3 / L + L ^ t / L) * L = Real.log 3 + L ^ t := by
      field_simp
    rw [hid] at hs'
    convert hs' using 1 <;> ring
  · have he' := mul_le_mul_of_nonneg_right he.le hLp.le
    have hid :
        ((((2 * A + 1) * B + 2 * C) * (Real.log L / L) +
          ((2 * A + 1) * d + C * Real.log 420) / L) +
          (4 * Real.log 2) / Real.log L + C * (L ^ t / L)) * L =
        ((2 * A + 1) * B + 2 * C) * Real.log L +
          ((2 * A + 1) * d + C * Real.log 420) +
          4 * Real.log 2 * L / Real.log L + C * L ^ t := by
      field_simp
      <;> ring
    simpa only [hid, one_mul] using he'

end SparseArith667
end


-- 原模块 Scalar667
section
namespace SparseArith667

theorem log_budget (A B t C d L U s q r : ℝ) (j : ℕ)
    (hA : 0 < A) (hC : 1 ≤ C) (hl : 2 ≤ Real.log L)
    (hUdef : U = L + B * Real.log L + d) (hU : U ≤ 2 * L)
    (hs : s ≤ U) (hq : C * Real.log L ≤ q) (hqu : q ≤ L ^ t + Real.log 2)
    (hqr : q = Real.log 2 + r)
    (hjl : (j : ℝ) * q ≤ s) (hju : s < ((j : ℝ) + 1) * q)
    (hE : ((2 * A + 1) * B + 2 * C) * Real.log L +
        ((2 * A + 1) * d + C * Real.log 420) +
        4 * Real.log 2 * L / Real.log L + C * L ^ t ≤ L) :
    Real.log 210 + s + 2 * Real.log L +
      (j : ℝ) * Real.log L + (j : ℝ) * q - 2 * (j : ℝ) * r ≤
      (2 * A + 2) * L / C - 2 * A * (j : ℝ) * Real.log L := by
  have hCp : 0 < C := by linarith
  have hlp : 0 < Real.log L := by linarith
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjp : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlead : (j : ℝ) * C * Real.log L ≤ U := by
    calc
      (j : ℝ) * C * Real.log L = (j : ℝ) * (C * Real.log L) := by ring
      _ ≤ (j : ℝ) * q := mul_le_mul_of_nonneg_left hq hjp
      _ ≤ U := hjl.trans hs
  have hlead' := mul_le_mul_of_nonneg_left hlead (show 0 ≤ 2 * A + 1 by linarith)
  have herr : 2 * Real.log 2 * C * (j : ℝ) ≤ 4 * Real.log 2 * L / Real.log L := by
    apply (le_div_iff₀ hlp).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hlead.trans hU) (show 0 ≤ 2 * Real.log 2 by positivity)]
  have hround := mul_le_mul_of_nonneg_left hju.le hCp.le
  have hqu' := mul_le_mul_of_nonneg_left hqu hCp.le
  have hlog : Real.log 420 = Real.log 210 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (210 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hCp).mpr
  rw [hlog] at hE
  rw [hUdef] at hlead'
  rw [hqr] at hround hqu'
  rw [hqr]
  nlinarith

theorem factorial_bound (j : ℕ) (L : ℝ) (hj : (j : ℝ) ≤ L) :
    (j.factorial : ℝ) ≤ L ^ j := by
  calc
    (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    _ ≤ L ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) hj j

theorem prefactor_bound (L T : ℝ) (N : ℕ) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hN : (N : ℝ) ≤ T) (hlog : 0 ≤ Real.log (N : ℝ))
    (hlogu : Real.log (N : ℝ) ≤ 2 * L) :
    3 * ((T / 2 + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
      (1 + 2 * Real.log (N : ℝ))) ≤ 210 * T * L ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hfirst : T / 2 + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 14 * T * L := by
    have hm := mul_le_mul hN (show 1 + Real.log (N : ℝ) ≤ 1 + 2 * L by linarith)
      (show 0 ≤ 1 + Real.log (N : ℝ) by linarith) hT0
    nlinarith [mul_le_mul_of_nonneg_left hL hT0]
  have hsecond : 1 + 2 * Real.log (N : ℝ) ≤ 5 * L := by linarith
  have hm := mul_le_mul hfirst hsecond
    (show 0 ≤ 1 + 2 * Real.log (N : ℝ) by linarith)
    (show 0 ≤ 14 * T * L by positivity)
  nlinarith

theorem power_log (L T P : ℝ) (j : ℕ) (hL : 0 < L) (hT : 0 < T) (hP : 0 < P) :
    Real.log (210 * T * L ^ 2 * (L ^ j * (2 * P) ^ j / P ^ (2 * j))) =
      Real.log 210 + Real.log T + 2 * Real.log L +
        (j : ℝ) * Real.log L + (j : ℝ) * Real.log (2 * P) -
        2 * (j : ℝ) * Real.log P := by
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
  ring

end SparseArith667
end


-- 原模块 SparseProof667
section
namespace SparseArith667

theorem sparse_arith : ArcsMVPlan.SparseArith := by
  intro A B t C c hA hB _ht0 ht hC hc
  let d : ℝ := max 0 (Real.log (4 * c))
  have hCp : 0 < C := by linarith
  obtain ⟨L0, hL0⟩ := eventual_budget A B t C d hA ht hCp
  refine ⟨Real.exp L0, ?_⟩
  intro x hx X P hX hXx hPl hPu
  have hxpos : 0 < x := (Real.exp_pos L0).trans_le hx
  let L : ℝ := Real.log x
  have hLlower : L0 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos L0) hx
    simpa only [Real.log_exp] using hh
  obtain ⟨hL2, hl2, hU, hSmall, hE⟩ := hL0 L hLlower
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlpos : 0 < Real.log L := by linarith
  have hPpos : 0 < P := by
    have hh := (Real.rpow_pos_of_pos hLpos C).trans_le hPl
    linarith
  have hP1 : 1 ≤ P := by
    have hh := (Real.self_le_rpow_of_one_le hL1 hC).trans hPl
    linarith
  have hqlo : C * Real.log L ≤ Real.log (2 * P) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hLpos C) hPl
    rwa [Real.log_rpow hLpos] at hh
  have hqeq : Real.log (2 * P) = Real.log 2 + Real.log P :=
    Real.log_mul (by norm_num) hPpos.ne'
  have hqu : Real.log (2 * P) ≤ L ^ t + Real.log 2 := by
    rw [hqeq]
    linarith
  let T : ℝ := 4 * (X * L ^ B)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTlog : Real.log T ≤ L + B * Real.log L + d := by
    have hh := Real.log_le_log hX hXx
    rw [Real.log_mul hc.ne' hxpos.ne'] at hh
    have hd : Real.log (4 * c) ≤ d := le_max_right _ _
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hc.ne'] at hd
    dsimp [T]
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
      Real.log_mul hX.ne' (Real.rpow_pos_of_pos hLpos B).ne', Real.log_rpow hLpos]
    change Real.log X ≤ Real.log c + L at hh
    linarith
  constructor
  · intro hsmall
    have htriv : 2 * (X * L ^ B) + 2 ≤ 3 * P := by
      change 4 * (X * L ^ B) < 2 * P at hsmall
      linarith
    apply htriv.trans
    apply (Real.log_le_iff_le_exp (show 0 < 3 * P by positivity)).mp
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hPpos.ne']
    have hh : Real.log 3 + Real.log P ≤ Real.log 3 + L ^ t := by linarith
    exact hh.trans hSmall
  · intro j N _hj hpowlo hpowup hNone hN
    change (2 * P) ^ j ≤ T at hpowlo
    change T < (2 * P) ^ (j + 1) at hpowup
    change (N : ℝ) ≤ T at hN
    have hT1 : 1 ≤ T := (one_le_pow₀ (show 1 ≤ 2 * P by linarith)).trans hpowlo
    have hjq : (j : ℝ) * Real.log (2 * P) ≤ Real.log T := by
      simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by positivity) j) hpowlo
    have hsq : Real.log T < ((j : ℝ) + 1) * Real.log (2 * P) := by
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_lt_log hTpos hpowup
    have hjCl : (j : ℝ) * C * Real.log L ≤ 2 * L := by
      have hh := mul_le_mul_of_nonneg_left hqlo (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    have hjL : (j : ℝ) ≤ L := by
      have hCl : 2 ≤ C * Real.log L := by nlinarith
      have hh := mul_le_mul_of_nonneg_left hCl (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNone
    have hNpos : (0 : ℝ) < N := by linarith
    have hln : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlnu : Real.log (N : ℝ) ≤ 2 * L :=
      (Real.log_le_log hNpos hN).trans (hTlog.trans hU)
    have hpre := prefactor_bound L T N hL1 hT1 hN hln hlnu
    have hTdiv : T / 2 = 2 * (X * L ^ B) := by dsimp [T]; ring
    rw [hTdiv] at hpre
    have hfrac : (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) ≤
        L ^ j * (2 * P) ^ j / P ^ (2 * j) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factorial_bound j L hjL) (by positivity)) (by positivity)
    have hprod := mul_le_mul hpre hfrac (by positivity)
      (show 0 ≤ 210 * T * L ^ 2 by positivity)
    apply hprod.trans
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [power_log L T P j hLpos hTpos hPpos,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow, Real.log_rpow hLpos]
    push_cast
    have hh := log_budget A B t C d L (L + B * Real.log L + d)
      (Real.log T) (Real.log (2 * P)) (Real.log P) j
      hA hC hl2 rfl hU hTlog hqlo hqu hqeq hjq hsq hE
    convert hh using 1 <;> ring

end SparseArith667
end


-- 原模块 PinsProof668
section
/-!
# Proofs of the pins `PinDpoly`, `PinCpow`, `PinPs`, `PinInt` and `NonVacA` (MeanValue)

the paper lines 1062, 1100, 1111. Each `theorem` below has as its type exactly one closed `Prop` of
`MvPlan.lean` (sha256 `069bf1b4...`), and assumes nothing.

Key fact used throughout: for `n ≥ 1`, `Complex.cpow_def` gives `(n : ℂ) ^ ((t : ℂ) * I) = exp (log n * (t * I))`,
and `Complex.log n = Real.log n` (`Complex.natCast_log`), so `n^{it} = exp (i (t log n))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PinsProof668

open Complex ArcsMV MeasureTheory

/-- `n^{it} = exp (i (log n · t))` for `n ≥ 1` (here `n ≠ 0`, so `cpow_def` takes its `exp ∘ log` branch). -/
theorem natCast_cpow_eq_exp (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = cexp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [cpow_def, ite_eq_right hn0, ← natCast_log, Complex.ofReal_mul]
  congr 1
  ring

/-- The same with the literal `(2 : ℂ)`. -/
theorem two_cpow (x : ℝ) : (2 : ℂ) ^ ((x : ℂ) * I) = cexp (((Real.log 2 * x : ℝ) : ℂ) * I) := by
  have h := natCast_cpow_eq_exp 2 (by norm_num) x
  simp only [Nat.cast_ofNat] at h
  exact h

theorem log_two_ne_zero : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'

theorem Icc_one_two : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- `dpoly 2 a t = a 1 + a 2 · 2^{it}`. -/
theorem dpoly_two (a : ℕ → ℂ) (t : ℝ) :
    dpoly 2 a t = a 1 + a 2 * (2 : ℂ) ^ ((t : ℂ) * I) := by
  unfold dpoly
  rw [Icc_one_two, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, one_cpow, mul_one, Nat.cast_ofNat]

/-! ## PinDpoly -/

theorem pinDpoly : ArcsMVPlan.PinDpoly := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `Finset.Icc 1 0 = ∅`
    intro a t
    unfold dpoly
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  · -- `Finset.Icc 1 1 = {1}` and `1 ^ z = 1`
    intro a t
    unfold dpoly
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_cpow, mul_one]
  · -- `t = 0`: `2^0 = 1`
    rw [dpoly_two]
    simp only [Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_zero, zero_mul, cpow_zero]
    norm_num
  · -- `t = 2π / log 2`: `2^{it} = exp (2πi) = 1`
    rw [dpoly_two, two_cpow]
    have e : Real.log 2 * (2 * Real.pi / Real.log 2) = 2 * Real.pi := by
      field_simp [log_two_ne_zero]
    rw [e]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    norm_num
  · -- `t = π / (2 log 2)`: `2^{it} = exp (πi/2) = i`
    rw [dpoly_two, two_cpow]
    have e : Real.log 2 * (Real.pi / (2 * Real.log 2)) = Real.pi / 2 := by
      field_simp [log_two_ne_zero]
    rw [e]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]

/-! ## PinCpow -/

theorem pinCpow : ArcsMVPlan.PinCpow := by
  intro n t hn
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := Complex.norm_cpow_eq_rpow_re_of_pos hpos ((t : ℂ) * I)
  rw [Complex.ofReal_natCast] at h
  rw [h]
  simp

/-! ## PinPs -/

theorem sum_two_three (v : ℕ → ℂ) (t : ℝ) :
    ∑ p ∈ ({2, 3} : Finset ℕ), v p * (p : ℂ) ^ ((t : ℂ) * I) =
      v 2 * (2 : ℂ) ^ ((t : ℂ) * I) + v 3 * (3 : ℂ) ^ ((t : ℂ) * I) := by
  rw [Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_ofNat]

theorem pinPs : ArcsMVPlan.PinPs := by
  refine ⟨?_, ?_, ?_⟩
  · -- `Ps 4 {2,3} (v_p = p) 0 = (2 + 3)/4`
    unfold Ps
    rw [sum_two_three]
    simp only [Nat.cast_ofNat, Complex.ofReal_zero, zero_mul, cpow_zero, mul_one]
    norm_num
  · -- `Ps 2 {2,3} (1_{p=2}) (π / log 2) = 2⁻¹ · exp (πi) = -1/2`
    unfold Ps
    rw [sum_two_three, two_cpow]
    have e : Real.log 2 * (Real.pi / Real.log 2) = Real.pi := by
      field_simp [log_two_ne_zero]
    rw [e, Complex.exp_pi_mul_I]
    norm_num
  · intro P t v
    unfold Ps
    rw [sum_two_three]

/-! ## PinInt -/

/-- `t ↦ dpoly N a t` is continuous: each `t ↦ n^{it}` with `n ≥ 1` is `const_cpow` of a continuous map. -/
theorem dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  have e : dpoly N a = fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I) := by
    funext s
    rfl
  rw [e]
  refine continuous_finsetSum _ (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul
    ((Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl hn0))

theorem pinInt : ArcsMVPlan.PinInt := by
  intro N a T0 T hT
  have hcont : Continuous (fun t => ‖dpoly N a t‖ ^ 2) := ((dpoly_continuous N a).norm).pow 2
  refine ⟨?_, hcont.integrableOn_Icc⟩
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ## NonVacA -/

/-- `|1 + 2^{it}|² = 2 + 2 cos (t log 2)`. -/
theorem norm_sq_dpoly_two_one (t : ℝ) :
    ‖dpoly 2 (fun _ => (1 : ℂ)) t‖ ^ 2 = 2 + 2 * Real.cos (Real.log 2 * t) := by
  rw [dpoly_two, two_cpow, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.add_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq (Real.log 2 * t)

/-- An antiderivative of `2 + 2 cos (t log 2)`. -/
theorem hasDerivAt_F (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t + 2 * Real.sin (Real.log 2 * t) / Real.log 2)
      (2 + 2 * Real.cos (Real.log 2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log 2 * t) (Real.log 2 * 1) x :=
    (hasDerivAt_id x).const_mul (Real.log 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (Real.log 2 * t))
      (Real.cos (Real.log 2 * x) * (Real.log 2 * 1)) x :=
    (Real.hasDerivAt_sin (Real.log 2 * x)).comp x h1
  have h3 : HasDerivAt (fun t : ℝ => 2 * t + 2 * Real.sin (Real.log 2 * t) / Real.log 2)
      (2 * 1 + 2 * (Real.cos (Real.log 2 * x) * (Real.log 2 * 1)) / Real.log 2) x :=
    ((hasDerivAt_id x).const_mul 2).add ((h2.const_mul 2).div_const (Real.log 2))
  convert h3 using 1
  field_simp [log_two_ne_zero]

/-- `x + 2 sin x ≥ 0` for `x = T log 2 ≥ 0`, in the form `T ≤ 2T + 2 sin (T log 2) / log 2`. -/
theorem aux_ineq (T : ℝ) (hT : 0 ≤ T) :
    T ≤ 2 * T + 2 * Real.sin (Real.log 2 * T) / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : 0 ≤ Real.log 2 * T := mul_nonneg hl.le hT
  have key : -(Real.log 2 * T) ≤ 2 * Real.sin (Real.log 2 * T) := by
    rcases le_or_gt (Real.log 2 * T) Real.pi with h | h
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hx0 h
      linarith
    · have := Real.neg_one_le_sin (Real.log 2 * T)
      have := Real.pi_gt_three
      linarith
  have h2 : -T ≤ 2 * Real.sin (Real.log 2 * T) / Real.log 2 := by
    rw [le_div_iff₀ hl]
    linarith
  linarith

theorem nonVacA : ArcsMVPlan.NonVacA := by
  refine ⟨?_, ?_⟩
  · -- `N = 1`: the integrand is the constant `‖a 1‖²`
    intro a T0 T
    have h1 : ∀ t : ℝ, dpoly 1 a t = a 1 := pinDpoly.2.1 a
    simp only [h1]
    rw [intervalIntegral.integral_const, Finset.Icc_self, Finset.sum_singleton, smul_eq_mul]
    ring
  · -- `N = 2`, `a = 1`: `∫_0^T (2 + 2 cos (t log 2)) dt = 2T + 2 sin (T log 2)/log 2 ≥ T`
    intro T hT
    simp only [norm_sq_dpoly_two_one]
    have hint : (∫ t in (0 : ℝ)..T, (2 + 2 * Real.cos (Real.log 2 * t))) =
        (2 * T + 2 * Real.sin (Real.log 2 * T) / Real.log 2) -
          (2 * 0 + 2 * Real.sin (Real.log 2 * 0) / Real.log 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_F x)
        (by apply Continuous.intervalIntegrable; fun_prop)
    have hs : (∑ _n ∈ Finset.Icc 1 2, ‖(1 : ℂ)‖ ^ 2) = (2 : ℝ) := by
      rw [Icc_one_two, Finset.sum_pair (by norm_num)]
      simp only [norm_one, one_pow]
      norm_num
    rw [hint, hs]
    simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
    have := aux_ineq T hT
    linarith

end PinsProof668
end


-- 原模块 SparseHelpers672
section
namespace SparseCount672

/-- Only the interval witnesses are needed for the small branch. -/
theorem interval_card (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ)
    (hS : ∀ n ∈ S, ∃ t : ℝ,
      (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y) :
    (S.card : ℝ) ≤ 2 * Y + 2 := by
  have hsub : S ⊆ Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋ := by
    intro n hn
    obtain ⟨t, hnt, htn, ht⟩ := hS n hn
    obtain ⟨htlo, hthi⟩ := abs_le.mp ht
    exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by linarith),
      Int.le_floor.mpr (hnt.trans hthi)⟩
  have hab : ⌊-Y - 1⌋ ≤ ⌊Y⌋ := Int.floor_mono (by linarith : -Y - 1 ≤ Y)
  have hc : ((Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋).card : ℝ) =
      (⌊Y⌋ : ℝ) - (⌊-Y - 1⌋ : ℝ) := by
    exact_mod_cast Int.card_Ioc_of_le _ _ hab
  have hfhi := Int.floor_le Y
  have hflo := Int.lt_floor_add_one (-Y - 1)
  have hcard : (S.card : ℝ) ≤ ((Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hc] at hcard
  linarith

/-- Positivity of the indices excludes zero, the only extra natural below a cutoff. -/
theorem positive_finset_card (q : ℝ) (hq : 0 ≤ q) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ q) : (A.card : ℝ) ≤ q := by
  have hsub : A ⊆ Finset.Icc 1 ⌊q⌋₊ := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(hA a ha).1, (Nat.le_floor_iff hq).mpr (hA a ha).2⟩
  have hc : A.card ≤ ⌊q⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (show (A.card : ℝ) ≤ (⌊q⌋₊ : ℝ) by exact_mod_cast hc).trans (Nat.floor_le hq)

/-- A natural floor, rather than a ceiling, gives the required support and length bounds. -/
theorem cutoff (q T : ℝ) (hq : 1 < q) (hT : q ≤ T) (A : Finset ℕ)
    (hA : ∀ a ∈ A, (a : ℝ) ≤ q) :
    ∃ j N : ℕ, 1 ≤ j ∧ q ^ j ≤ T ∧ T < q ^ (j + 1) ∧
      1 ≤ N ∧ (N : ℝ) ≤ T ∧ (∀ a ∈ A, a ^ j ≤ N) := by
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near (hq.le.trans hT) hq
  have hj : 1 ≤ j := by
    by_contra hj
    have hj0 : j = 0 := by omega
    subst j
    have hbad : T < q := by simpa using hjhi
    exact hbad.not_ge hT
  have hqj : 1 ≤ q ^ j := one_le_pow₀ hq.le
  refine ⟨j, ⌊q ^ j⌋₊, hj, hjlo, hjhi, ?_, (Nat.floor_le (by positivity)).trans hjlo, ?_⟩
  · exact (Nat.le_floor_iff (by positivity)).mpr (by simpa using hqj)
  · intro a ha
    apply (Nat.le_floor_iff (by positivity)).mpr
    simpa only [Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg a) (hA a ha) j

end SparseCount672
end


-- 原模块 SparseRoot672
section
namespace SparseCount672

theorem sparse_count (hMV : ArcsMVPlan.SparseMV) (hArith : ArcsMVPlan.SparseArith) :
    ArcsMV.SparseCount := by
  intro As B θ C c hAs hB hθ0 hθ1 hC hc
  obtain ⟨xA, hxA⟩ := hArith As B θ C c hAs hB hθ0 hθ1 hC hc
  refine ⟨max xA (Real.exp 2), ?_⟩
  intro x hx X P u Pset v S hX hXx hPl hPu hPset hv hS
  have hxA' : xA ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hL2 : 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hq2 : 2 ≤ 2 * P := hL2.trans
    ((Real.self_le_rpow_of_one_le (by linarith) hC).trans hPl)
  have hPpos : 0 < P := by linarith
  have hY : 0 ≤ X * Real.log x ^ B := by positivity
  have hη : 0 < Real.log x ^ (-As) := Real.rpow_pos_of_pos hLpos _
  obtain ⟨hsmall, hmain⟩ := hxA x hxA' X P hX hXx hPl hPu
  by_cases hcase : 4 * (X * Real.log x ^ B) < 2 * P
  · apply (interval_card (X * Real.log x ^ B) hY S ?_).trans (hsmall hcase)
    intro n hn
    obtain ⟨t, hnt, htn, ht, _⟩ := hS n hn
    exact ⟨t, hnt, htn, ht⟩
  · obtain ⟨j, N, hj, hjlo, hjhi, hN1, hN, hsupport⟩ :=
      cutoff (2 * P) (4 * (X * Real.log x ^ B)) (by linarith)
        (le_of_not_gt hcase) Pset (fun p hp => (hPset p hp).2.2.le)
    have hcard : (Pset.card : ℝ) ≤ 2 * P :=
      positive_finset_card (2 * P) (by linarith) Pset
        (fun p hp => ⟨(hPset p hp).1.one_le, (hPset p hp).2.2.le⟩)
    have hbound := hMV P u (X * Real.log x ^ B) (Real.log x ^ (-As))
      Pset v j N S hPpos hY hη (fun p hp => (hPset p hp).1)
      (fun p _ => hv p) hN1 hsupport hS
    have hscalar := hmain j N hj hjlo hjhi hN1 hN
    let K : ℝ := (2 * (X * Real.log x ^ B) + 1 +
      4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ))
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hcoef : (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) ≤
        (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg Pset.card) hcard j) (Nat.cast_nonneg _)
    have hcoef0 : 0 ≤ (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) := by positivity
    have hbridge : 2 * K * ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j)) ≤
        3 * K * ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) := by
      calc
        _ ≤ 2 * K * ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hK hcoef0]
    have htotal := hbound.trans (hbridge.trans hscalar)
    exact (mul_le_mul_iff_left₀ (pow_pos hη (2 * j))).mp htotal

end SparseCount672
end


-- 原模块 SparseMVAlgebra671
section
namespace SparseMV671
open Finset Complex ArcsMV

set_option maxHeartbeats 800000 in
/-- Translate the prime phases; primality supplies the nonzero bases. -/
theorem shifted_power (P u t : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ Pset, p.Prime) :
    Ps P Pset v (t + u) ^ j = ((P : ℂ)⁻¹) ^ j *
      (∑ p ∈ Pset, (v p * (p : ℂ) ^ ((u : ℂ) * I)) *
        (p : ℂ) ^ ((t : ℂ) * I)) ^ j := by
  unfold Ps
  rw [mul_pow]
  refine congrArg (fun z : ℂ => ((P : ℂ)⁻¹) ^ j * z ^ j) ?_
  refine sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  rw [ofReal_add, add_mul, cpow_add _ _ hp0]
  ring

/-- Scaling both the polynomial and its coefficient energy. -/
theorem normalized_coefficients (hCoef : ArcsMVPlan.Coef)
    (P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hP : 0 < P) (hprime : ∀ p ∈ Pset, p.Prime)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (hN : 1 ≤ N)
    (hsize : ∀ p ∈ Pset, p ^ j ≤ N) :
    ∃ a : ℕ → ℂ, (∀ t : ℝ, Ps P Pset v (t + u) ^ j = dpoly N a t) ∧
      ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) := by
  let w : ℕ → ℂ := fun p => v p * (p : ℂ) ^ ((u : ℂ) * I)
  have hw : ∀ p ∈ Pset, ‖w p‖ ≤ 1 := by
    intro p hp
    dsimp [w]
    rw [norm_mul, norm_natCast_cpow_of_pos (hprime p hp).pos]
    simpa using hv p hp
  obtain ⟨c, hc, hE⟩ := hCoef Pset w j N hprime hw hN hsize
  let q : ℂ := ((P : ℂ)⁻¹) ^ j
  refine ⟨fun n => q * c n, ?_, ?_⟩
  · intro t
    rw [shifted_power P u t Pset v j hprime]
    change q * (∑ p ∈ Pset, w p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = _
    rw [hc]
    simp only [dpoly, mul_sum, mul_assoc]
  · have hq : ‖q‖ ^ 2 = (P ^ (2 * j))⁻¹ := by
      dsimp [q]
      rw [norm_pow, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hP]
      rw [← pow_mul, mul_comm j 2, inv_pow]
    calc
      ∑ n ∈ Icc 1 N, ‖q * c n‖ ^ 2 =
          ‖q‖ ^ 2 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
            simp only [norm_mul, mul_pow, mul_sum]
      _ ≤ ‖q‖ ^ 2 * ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) := by
        rw [hq, div_eq_mul_inv, mul_comm]

/-- A non-strict estimate deliberately includes the zeroth power. -/
theorem witness_energy (η : ℝ) (z : ℂ) (j : ℕ) (hη : 0 ≤ η) (hz : η ≤ ‖z‖) :
    η ^ (2 * j) ≤ ‖z ^ j‖ ^ 2 := by
  rw [norm_pow, ← pow_mul, mul_comm j 2]
  exact pow_le_pow_left₀ hη hz _

end SparseMV671
end


-- 原模块 SparseMVPoints671
section
namespace SparseMV671
open Finset ArcsMV

/-- Half-open integer intervals of the same parity give spacing strictly greater than one. -/
theorem parity_separated (n m : ℤ) (t s : ℝ)
    (hnt : (n : ℝ) ≤ t) (htn : t < (n : ℝ) + 1)
    (hms : (m : ℝ) ≤ s) (hsm : s < (m : ℝ) + 1)
    (hne : n ≠ m) (hpar : n % 2 = m % 2) : 1 < |t - s| := by
  have hd : 2 ≤ n - m ∨ 2 ≤ m - n := by omega
  rcases hd with hd | hd
  · have hd' : (2 : ℝ) ≤ (n : ℝ) - m := by exact_mod_cast hd
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hd' : (2 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast hd
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Apply the frozen point estimate to an arbitrary one-parity subset. -/
theorem parity_sum_bound (hMV : MVpts) (N : ℕ) (a : ℕ → ℂ)
    (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n < (n : ℝ) + 1 ∧ |τ n| ≤ Y)
    (hpar : ∀ n ∈ S, ∀ m ∈ S, n % 2 = m % 2) :
    ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 ≤
      (2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (1 + 2 * Real.log (N : ℝ)) * ∑ k ∈ Icc 1 N, ‖a k‖ ^ 2 := by
  classical
  have hinj : Set.InjOn τ S := by
    intro n hn m hm heq
    by_contra hne
    have ht := parity_separated n m (τ n) (τ m) (hτ n hn).1 (hτ n hn).2.1
      (hτ m hm).1 (hτ m hm).2.1 hne (hpar n hn m hm)
    rw [heq, sub_self, abs_zero] at ht
    linarith
  rw [← sum_image (f := fun t => ‖dpoly N a t‖ ^ 2) hinj]
  apply hMV N a (-Y) (2 * Y) (S.image τ) (by linarith)
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.1 ht
    have hnY := abs_le.1 (hτ n hn).2.2
    constructor <;> linarith
  · intro t ht s hs hne
    obtain ⟨n, hn, rfl⟩ := mem_image.1 ht
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
    have hnm : n ≠ m := fun h => hne (congrArg τ h)
    exact (parity_separated n m _ _ (hτ n hn).1 (hτ n hn).2.1
      (hτ m hm).1 (hτ m hm).2.1 hnm (hpar n hn m hm)).le

/-- The two parity classes account for all integer witnesses, including negative indices. -/
theorem all_points_bound (hMV : MVpts) (N : ℕ) (a : ℕ → ℂ)
    (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n < (n : ℝ) + 1 ∧ |τ n| ≤ Y) :
    ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 ≤
      2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (1 + 2 * Real.log (N : ℝ))) * ∑ k ∈ Icc 1 N, ‖a k‖ ^ 2 := by
  classical
  have h0 := parity_sum_bound hMV N a Y hY (S.filter (fun n => n % 2 = 0)) τ
    (fun n hn => hτ n (mem_filter.1 hn).1) (by
      intro n hn m hm
      exact (mem_filter.1 hn).2.trans (mem_filter.1 hm).2.symm)
  have h1 := parity_sum_bound hMV N a Y hY (S.filter (fun n => ¬ n % 2 = 0)) τ
    (fun n hn => hτ n (mem_filter.1 hn).1) (by
      intro n hn m hm
      have hn0 := (mem_filter.1 hn).2
      have hm0 := (mem_filter.1 hm).2
      omega)
  have hsum := sum_filter_add_sum_filter_not (s := S) (p := fun n => n % 2 = 0)
    (f := fun n => ‖dpoly N a (τ n)‖ ^ 2)
  nlinarith

end SparseMV671
end


-- 原模块 SparseMVRoot671
section
namespace SparseMV671
open Finset ArcsMV

/-- SparseMV (lines 1111-1115), with exactly MVpts and Coef as inputs. -/
theorem main (hMV : MVpts) (hCoef : ArcsMVPlan.Coef) : ArcsMVPlan.SparseMV := by
  classical
  intro P u Y η Pset v j N S hP hY hη hprime hv hN hsize hS
  obtain ⟨a, ha, hE⟩ := normalized_coefficients hCoef P u Pset v j N hP hprime hv hN hsize
  have hex : ∀ n : ℤ, ∃ t : ℝ, n ∈ S →
      (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y ∧ η < ‖Ps P Pset v (t + u)‖ := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨t, ht⟩ := hS n hn
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose τ hτ using hex
  have hlow : (S.card : ℝ) * η ^ (2 * j) ≤ ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 := by
    calc
      (S.card : ℝ) * η ^ (2 * j) = ∑ _n ∈ S, η ^ (2 * j) := by simp
      _ ≤ ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [← ha]
        exact witness_energy η _ j hη.le (hτ n hn).2.2.2.le
  have hupper := all_points_bound hMV N a Y hY S τ
    (fun n hn => ⟨(hτ n hn).1, (hτ n hn).2.1, (hτ n hn).2.2.1⟩)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hfactor : 0 ≤ 2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
      (1 + 2 * Real.log (N : ℝ))) := by positivity
  exact hlow.trans (hupper.trans (mul_le_mul_of_nonneg_left hE hfactor))

end SparseMV671
end


-- 原模块 NonVacB673
section
/-!
# NonVacB (node n35; the paper lines 1100-1107), proved from Mathlib's Chebyshev bounds

Witnesses: `As = 1`, `B = 1`, `ϑ = 1/2`, `Cflat = 5`, `cX = 1`. For `x1` take `s ≥ max 100 x1`,
`L = exp s`, `x = exp L`, `X = x`, `u = 0`, `v ≡ 1`, `S = {0}` with witness `t = 0`,
`Q = ⌈exp (5 s) / 2⌉₊`, and `P = m` where `m ∈ [Q, 128 Q]` is a dyadic block `(m, 2m]` with
`θ(2m) - θ(m) > m/2`, found by pigeonhole over the eight blocks `(2^i Q, 2^{i+1} Q]`, `i < 8`
(`exists_good_block`). `Pset` is the set of primes in `(m, 2m]`, which lie in `[m, 2m)` because
`2m` is even and `m ≥ 2`.

Only Mathlib inputs about primes: `Chebyshev.theta_ge` (lower bound at `256 Q`) and
`Chebyshev.theta_le_log4_mul_x` (upper bound at `Q`).
-/

namespace NVB673

open Finset

/-- `θ` at a natural number is the filtered sum over primes in `(0, n]`. -/
theorem theta_natCast (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p := by
  rw [Chebyshev.theta, Nat.floor_natCast]

/-- One dyadic block: `θ(2m) - θ(m) = ∑_{m < p ≤ 2m, p prime} log p`. -/
theorem theta_block (m : ℕ) :
    Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p := by
  rw [theta_natCast, theta_natCast, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive (fun p => if p.Prime then Real.log (p : ℝ) else 0)
      (Nat.zero_le m) (by omega : m ≤ 2 * m)]
  ring

/-- Each prime of the block contributes at most `log (2m)`. -/
theorem sum_log_block_le (m : ℕ) :
    ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p ≤
      ((Finset.Ioc m (2 * m)).filter Nat.Prime).card * Real.log (2 * (m : ℝ)) := by
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  apply Real.log_le_log
  · exact_mod_cast hp.2.pos
  · have h : p ≤ 2 * m := hp.1.2
    exact_mod_cast h

/-- `log y ≤ 4 y^{1/4}`, written with square roots. -/
theorem log_le_four_sqrt_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  have h1 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h2 : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr h1
  have e1 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  have e2 : Real.log (Real.sqrt (Real.sqrt y)) = Real.log (Real.sqrt y) / 2 :=
    Real.log_sqrt h1.le
  have h3 := Real.log_le_sub_one_of_pos h2
  linarith

/-- The error terms of `Chebyshev.theta_ge` are below `0.18 y` once `y ≥ 50^4`. -/
theorem err_lt {y : ℝ} (hy : 6250000 ≤ y) :
    Real.log (y + 1) + 2 * Real.sqrt y * Real.log y < 18 / 100 * y := by
  have hy0 : 0 < y := by linarith
  have hr0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hlog : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := log_le_four_sqrt_sqrt hy0
  set r := Real.sqrt y with hr
  set w := Real.sqrt r with hw
  have hrw : r = w ^ 2 := (Real.sq_sqrt hr0).symm
  have hyr : y = r ^ 2 := (Real.sq_sqrt hy0.le).symm
  have hr2500 : 2500 ≤ r := by
    have h : Real.sqrt (2500 ^ 2) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hw50 : 50 ≤ w := by
    have h : Real.sqrt (50 ^ 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (y + 1) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hprod : r * Real.log y ≤ r * (4 * w) := mul_le_mul_of_nonneg_left hlog hr0
  have hrw3 : r * w = w ^ 3 := by rw [hrw]; ring
  have hy4 : y = w ^ 4 := by rw [hyr, hrw]; ring
  have hw0 : 0 ≤ w := by linarith
  have hw3 : 2500 * w ≤ w ^ 3 := by
    have h : 0 ≤ w * (w - 50) * (w + 50) :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (by linarith)
    nlinarith
  have hw4 : 50 * w ^ 3 ≤ w ^ 4 := by
    have h : 0 ≤ w ^ 3 * (w - 50) := mul_nonneg (pow_nonneg hw0 3) (by linarith)
    nlinarith
  nlinarith

/-- Pigeonhole over the eight dyadic blocks `(2^i Q, 2^{i+1} Q]`, `i < 8`: one block carries
`θ`-mass more than half its left end point. -/
theorem exists_good_block (Q : ℕ) (hQ : 24415 ≤ Q) :
    ∃ m : ℕ, Q ≤ m ∧ m ≤ 128 * Q ∧
      (m : ℝ) / 2 < Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := by
  by_contra H
  simp only [not_exists, not_and, not_lt] at H
  have h0 := H Q le_rfl (by omega)
  have h1 := H (2 * Q) (by omega) (by omega)
  have h2 := H (4 * Q) (by omega) (by omega)
  have h3 := H (8 * Q) (by omega) (by omega)
  have h4 := H (16 * Q) (by omega) (by omega)
  have h5 := H (32 * Q) (by omega) (by omega)
  have h6 := H (64 * Q) (by omega) (by omega)
  have h7 := H (128 * Q) (by omega) (by omega)
  rw [show 2 * (2 * Q) = 4 * Q by ring] at h1
  rw [show 2 * (4 * Q) = 8 * Q by ring] at h2
  rw [show 2 * (8 * Q) = 16 * Q by ring] at h3
  rw [show 2 * (16 * Q) = 32 * Q by ring] at h4
  rw [show 2 * (32 * Q) = 64 * Q by ring] at h5
  rw [show 2 * (64 * Q) = 128 * Q by ring] at h6
  rw [show 2 * (128 * Q) = 256 * Q by ring] at h7
  have hlow := Chebyshev.theta_ge (256 * Q)
  have hup := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) Q)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hQr : (24415 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hy : (6250000 : ℝ) ≤ ((256 * Q : ℕ) : ℝ) := by push_cast; linarith
  have herr := err_lt hy
  have hl2 := Real.log_two_gt_d9
  have hQl : (Q : ℝ) * 0.6931471803 < (Q : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left hl2 (by linarith)
  rw [hlog4] at hup
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 hlow herr
  nlinarith

/-- NonVacB as frozen (node n35). -/
theorem nonVacB : ArcsMVPlan.NonVacB := by
  refine ⟨1, 1, 1 / 2, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro x1
  obtain ⟨s, hs100, hsx1⟩ : ∃ s : ℝ, 100 ≤ s ∧ x1 ≤ s :=
    ⟨max 100 x1, le_max_left _ _, le_max_right _ _⟩
  -- elementary bounds on `exp`
  have hLpos : 0 < Real.exp s := Real.exp_pos s
  have hL1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have hx1 : Real.exp s + 1 ≤ Real.exp (Real.exp s) := Real.add_one_le_exp _
  have hLq : 1 + s + s ^ 2 / 2 ≤ Real.exp s := Real.quadratic_le_exp_of_nonneg (by linarith)
  have hsq : 100 * s ≤ s ^ 2 := by nlinarith
  have hL51 : 1 + 51 * s ≤ Real.exp s := by nlinarith
  have hhalf : 1 + s * (1 / 2) + (s * (1 / 2)) ^ 2 / 2 ≤ Real.exp (s * (1 / 2)) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hE : 1 + s * 5 + (s * 5) ^ 2 / 2 ≤ Real.exp (s * 5) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hEpos : 0 < Real.exp (s * 5) := Real.exp_pos _
  -- `Q = ⌈exp (5 s) / 2⌉₊`
  set Q : ℕ := ⌈Real.exp (s * 5) / 2⌉₊ with hQdef
  have hQ1 : Real.exp (s * 5) / 2 ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < Real.exp (s * 5) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQbig : 24415 ≤ Q := by
    have h : (24415 : ℝ) ≤ (Q : ℝ) := by nlinarith
    exact_mod_cast h
  obtain ⟨m, hQm, hm128, hblock⟩ := exists_good_block Q hQbig
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h : (0 : ℕ) < m := by omega
    exact_mod_cast h
  have hQm' : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hQm
  have hm128' : (m : ℝ) ≤ 128 * (Q : ℝ) := by exact_mod_cast hm128
  -- `log (2m) ≤ 6 s`, since `2m ≤ 256 Q ≤ 256 exp (5 s) ≤ exp s * exp (5 s)`
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ s + s * 5 := by
    have h : 2 * (m : ℝ) ≤ Real.exp (s + s * 5) := by
      rw [Real.exp_add]
      have h256 : (256 : ℝ) ≤ Real.exp s := by linarith
      nlinarith
    calc Real.log (2 * (m : ℝ)) ≤ Real.log (Real.exp (s + s * 5)) :=
          Real.log_le_log (by positivity) h
      _ = s + s * 5 := Real.log_exp _
  have hlogm : Real.log (m : ℝ) ≤ s + s * 5 := by
    have h : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hm0 (by linarith)
    linarith
  -- the prime set and its size
  set Pset : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime with hPset
  have hcount : (m : ℝ) / 2 < (Pset.card : ℝ) * Real.log (2 * (m : ℝ)) := by
    have h1 := theta_block m
    have h2 := sum_log_block_le m
    linarith
  have hcard0 : (0 : ℝ) ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
  have hkey : (m : ℝ) < (Pset.card : ℝ) * Real.exp s := by
    have h : 2 * Real.log (2 * (m : ℝ)) ≤ Real.exp s := by linarith
    nlinarith
  refine ⟨Real.exp (Real.exp s), by linarith, Real.exp (Real.exp s), (m : ℝ), 0, Pset,
    fun _ => 1, {0}, le_refl _, Real.exp_pos _, (one_mul _).ge, ?_, ?_, ?_, ?_, ?_,
    Finset.singleton_nonempty 0⟩
  · -- `L^5 ≤ 2 P`
    rw [Real.log_exp, ← Real.exp_mul]
    linarith
  · -- `log P ≤ L^(1/2)`
    rw [Real.log_exp, ← Real.exp_mul]
    nlinarith
  · -- `Pset` consists of primes in `[P, 2P)`
    intro p hp
    rw [hPset, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hmp, hp2m⟩, hpp⟩ := hp
    have hne : p ≠ 2 * m := by
      rintro rfl
      have h := hpp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m)
      omega
    have hlt : p < 2 * m := lt_of_le_of_ne hp2m hne
    refine ⟨hpp, ?_, ?_⟩
    · exact_mod_cast hmp.le
    · exact_mod_cast hlt
  · -- `|v p| ≤ 1`
    intro p
    simp
  · -- the witness `t = 0` for `n = 0`
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    refine ⟨0, by simp, by simp, ?_, ?_⟩
    · rw [abs_zero, Real.log_exp]
      positivity
    · rw [Real.log_exp, Real.rpow_neg_one]
      have hPs : ArcsMV.Ps (m : ℝ) Pset (fun _ => 1) (0 + 0) =
          ((m : ℂ))⁻¹ * (Pset.card : ℂ) := by
        simp [ArcsMV.Ps]
      rw [hPs, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
        inv_mul_eq_div, lt_div_iff₀ hm0, inv_mul_eq_div, div_lt_iff₀ hLpos]
      linarith

end NVB673
end


-- 原模块 AuditMV
section
/-!
Outside audit of MeanValue. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
n20, n13, n12 are first registrations of the statements of n36, n29, n28 with the same proof declaration.
-/
namespace AuditMV

theorem n3 : True := MvDefsReg.registered
theorem n36 : ArcsMVPlan.OffDiag := MV659Rows.off_diagonal
theorem n4 : ArcsMV.MV := MV659.main n36
theorem n29 : ArcsMVPlan.Sob := SobGate663.sob
theorem n28 : ArcsMVPlan.Coef := CoefProof664.coef_frozen
theorem n5 : ArcsMV.MVpts := MVptsProof666.main n4 n29
theorem n38 : ArcsMVPlan.SparseArith := SparseArith667.sparse_arith
theorem n30 : ArcsMVPlan.PinDpoly := PinsProof668.pinDpoly
theorem n31 : ArcsMVPlan.PinCpow := PinsProof668.pinCpow
theorem n32 : ArcsMVPlan.PinPs := PinsProof668.pinPs
theorem n33 : ArcsMVPlan.PinInt := PinsProof668.pinInt
theorem n34 : ArcsMVPlan.NonVacA := PinsProof668.nonVacA
theorem n35 : ArcsMVPlan.NonVacB := NVB673.nonVacB
theorem n37 : ArcsMVPlan.SparseMV := SparseMV671.main n5 n28
theorem n6 : ArcsMV.SparseCount := SparseCount672.sparse_count n37 n38

end AuditMV
end


-- 原模块 ZsPlan
section
/-!
# Decomposition of ZetaSum into frozen statements (the paper lines 1085-1122)

Statements only: every declaration below is a closed `Prop`. Nothing is proved in this file.
Paper: *Two-point Chowla and multiplicative functions at shifted primes*.
Imports `ZsTargets` (targets `ArcsZS.Z`, `ArcsZS.S2`; sha256 begins `ee22e31607960124`), hence `ZsDefs`
(`FordZeta`, `ZAt`; `235ada4538ce675b`), `MvTargets` (`SparseCount`; `04f57f4dfc4761fa`) and `MvDefs`
(`dpoly`, `Ps`; `94f29a5f56392aad`).

The internal route of `Z` (the Perron step, lines 1093-1097) is deliberately not frozen here.

How the pieces of `S2` compose (each arrow is a proof that assumes exactly the named statements):
* `Dual ∧ Sep → ClassBound`. For one class `A` (integers pairwise at least `3` apart, the paper's one residue class
 mod `3`), apply `Dual` with `b = β`, `K = Icc (⌊N'⌋₊+1) ⌊2N'⌋₊` (the support of `β`) and `M` the row-sum bound:
 `G_{I,I} = card K ≤ N' + 1`; for `I ≠ J`, `ZAt` at `N = N'`, `u = t_I - t_J`, `a = ⌊N'⌋₊ + 1`, `b = 2N'` gives
 `|G_{I,J}| ≤ Cz (N'/|t_I - t_J| + N'^{1-cz})`; `Sep` bounds `∑_{J ≠ I} 1/|t_I - t_J|`. `ZAt` forces `Cz ≥ 0`
 (its instance with `a > b`, an empty sum).
* `ClassBound ∧ S2Arith → S2` (with `SparseCount`, the hypothesis of `S2`). Split `S` into the three classes
 `n % 3 = r`; each lies in `|n| ≤ R := cX x L^B + 1`; `SparseCount` gives `|S| ≤ exp((2As+2)L/Cflat)`;
 `∑_k |β_k|² ≤ (N'+1) L^{2Cb}`; `S2Arith` does the arithmetic of line 1121.
* `Plan` is the conjunction of all statements of this file.
-/

namespace ArcsZSPlan

open ArcsMV ArcsZS

/-- **Small** (line 1093, "comparison with the integral gives `∑_{n∈J} n^{iu} = ∫_J y^{iu} dy + O(1+u)`"; the stage
calls it line 1090). For `0 < N ≤ a ≤ b ≤ 2N` and every real `u`,
`|∑_{a ≤ n ≤ b} n^{iu} - ∫_a^b y^{iu} dy| ≤ 3 (1 + |u|)`, the integral being the interval integral.
Stronger than the paper uses: no range condition on `u` (the paper applies it for `1 ≤ u ≤ N^{1/3}`).
`a ≤ b` is needed: for `a > b` the sum is empty but `∫_a^b` is signed and can be of size `N/|u|`. -/
def Small : Prop :=
  ∀ (N u a b : ℝ), 0 < N → N ≤ a → a ≤ b → b ≤ 2 * N →
    ‖(∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)) -
        ∫ y in a..b, (y : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ 3 * (1 + |u|)

/-- **ZetaRight** (line 1097, "the elementary bound `ζ(σ+iτ) ≪ log(|τ|+2)` for `σ ≥ 1`, `|τ| ≥ 1`"), with the explicit
constant `5`: `|ζ(σ + iτ)| ≤ 5 log(|τ| + 2)` for real `σ ≥ 1` and `|τ| ≥ 1` (Mathlib's `riemannZeta`; `σ = 1` included;
`s = 1` is excluded by `|τ| ≥ 1`). -/
def ZetaRight : Prop :=
  ∀ σ τ : ℝ, 1 ≤ σ → 1 ≤ |τ| →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 5 * Real.log (|τ| + 2)

/-- **Dual** (line 1119, the duality inequality), exact. For a finite set `I` of integer indices with real points `t_i`,
a finite set `K` of naturals `k ≥ 1`, complex `b_k`, and any `M ≥ 0` bounding every row sum
`∑_{j ∈ I} |G_{i,j}|`, `G_{i,j} = ∑_{k ∈ K} k^{i (t_i - t_j)}`:
`∑_{i ∈ I} |∑_{k ∈ K} b_k k^{i t_i}|² ≤ M ∑_{k ∈ K} |b_k|²`.
With `M` the maximum row sum (for `I` non-empty) this is the paper's display; `0 ≤ M` covers `I = ∅`.
`k ≥ 1` is needed so that `k^{i(t_i - t_j)} = k^{i t_i} · conj(k^{i t_j})` (false at `k = 0` in Mathlib). -/
def Dual : Prop :=
  ∀ (I : Finset ℤ) (t : ℤ → ℝ) (K : Finset ℕ) (b : ℕ → ℂ) (M : ℝ),
    (∀ k ∈ K, 1 ≤ k) → 0 ≤ M →
    (∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤ M) →
    ∑ i ∈ I, ‖∑ k ∈ K, b k * (k : ℂ) ^ ((t i : ℂ) * Complex.I)‖ ^ 2 ≤ M * ∑ k ∈ K, ‖b k‖ ^ 2

/-- **Pins** (stage step 2). (1) The literals: `76.2 = 381/5`, `4.45 = 89/20` in `ℝ`. (2) `FordZeta` with the
rational literals, as an equivalence. (3) Its right side at `σ = 1` is `76.2 (log t)^{2/3}` (here `0^{3/2} = 0`).
(4) At `σ = 1/2` it is `76.2 t^{4.45 (1/2)^{3/2}} (log t)^{2/3}`, and `(1/2)^{3/2} = √2/4`. (5) `ζ(2) = π²/6`, which
fixes `riemannZeta` as the analytic zeta function. (6) The sum of `ZAt` at `a = b = m`, an integer `≥ 1`, is the single
term `m^{iu}`, of norm `1`. (7) For `0 ≤ b < a` the sum of `ZAt` is empty. (8) The sign of the exponent:
`2^{iu} = i` at `u = π/(2 log 2)` (`n^{-iu}` would give `-i`). -/
def Pins : Prop :=
  (76.2 : ℝ) = 381 / 5 ∧ (4.45 : ℝ) = 89 / 20 ∧
  (FordZeta ↔ ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        381 / 5 * t ^ (89 / 20 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) ∧
  (∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * Real.log t ^ (2 / 3 : ℝ)) ∧
  (∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 / 2 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * t ^ (4.45 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) ∧
  (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 4 ∧
  riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 ∧
  (∀ (m : ℕ) (u : ℝ), 1 ≤ m →
      ∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) =
        (m : ℂ) ^ ((u : ℂ) * Complex.I) ∧
      ‖∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1) ∧
  (∀ a b u : ℝ, 0 ≤ b → b < a →
      ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) = 0) ∧
  (2 : ℂ) ^ (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) = Complex.I

/-- **FordOne** (stage "Non-vacuity": `FordZeta` at `σ = 1` is consistent with a proved elementary bound).
`ZetaRight` implies `FordZeta`'s inequality at `σ = 1`, written exactly as `FordZeta`'s body at `σ = 1`, for
`3 ≤ t ≤ e^{1000}` (there `5 log(t+2) ≤ 76.2 (log t)^{2/3}`; beyond about `e^{3550}` Ford's bound is the stronger one).
This is no check of `FordZeta` itself; none exists in Lean. -/
def FordOne : Prop :=
  ZetaRight → ∀ t : ℝ, 3 ≤ t → t ≤ Real.exp 1000 →
    ‖riemannZeta (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

/-- **NonVacS2** (stage "Non-vacuity" of `S2`, lines 1100-1107, 1117-1121). There are fixed `cz ∈ (0, 1)` and
`As, B, ϑ, Cb, Cflat, cX` satisfying every fixed-parameter hypothesis of `S2Body`, with `Cflat ≥ 6(2As+2)/cz`, such
that for arbitrarily large `x` there are `X, P, u, N', Pset, v, β, S, τ` satisfying every other hypothesis of
`S2Body` except `ZAt`, written out exactly as in its frozen body, with `x ≤ X` (the paper's `X ≍ x`), `S` non-empty,
`β` not identically zero, and the left side of `S2Body`'s conclusion positive.
Intended witnesses: `cz = 1/2`, `As = 1`, `B = 1`, `ϑ = 1/2`, `Cb = 0`, `cX = 1`, `Cflat = 48 = 6(2·1+2)/(1/2)`; `X = x`,
`u = 0`, `v ≡ 1`, `S = {0}` with witness `t = 0`, `τ = 0`, `P ≈ (log x)^{48}` a block carrying many primes
(Chebyshev, as in MeanValue `NonVacB`), `Pset` its primes, `N' = x^{1/6}`, `β` the indicator of `⌊N'⌋₊ + 1`. -/
def NonVacS2 : Prop :=
  ∃ (cz As B ϑ Cb Cflat cX : ℝ), 0 < cz ∧ cz < 1 ∧ 0 < As ∧ 0 < B ∧ 0 < ϑ ∧ ϑ < 1 ∧ 0 ≤ Cb ∧ 0 < cX ∧
    1 ≤ Cflat ∧ 6 * (2 * As + 2) / cz ≤ Cflat ∧
    ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (X P u N' : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (β : ℕ → ℂ) (S : Finset ℤ) (τ : ℤ → ℝ),
        x ≤ X ∧
        0 < X ∧ X ≤ cX * x ∧
        Real.log x ^ Cflat ≤ 2 * P ∧ Real.log P ≤ Real.log x ^ ϑ ∧
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) ∧
        (∀ p : ℕ, ‖v p‖ ≤ 1) ∧
        x ^ (1 / 6 : ℝ) ≤ N' ∧
        (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') ∧
        (∀ k : ℕ, ‖β k‖ ≤ Real.log x ^ Cb) ∧
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) ∧
        (∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1) ∧
        S.Nonempty ∧ (∃ k : ℕ, β k ≠ 0) ∧
        0 < ∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2

/-- **Sep** (line 1121, "the points are separated, so that `∑_{J≠I} |t_I - t_J|^{-1} ≪ log(2 + |𝓘|) ≪ L`"), in the
form the proof uses. For a finite set `A` of integers pairwise at least `3` apart (one residue class mod `3`), all
with `|m| ≤ R`, points `t_m ∈ [m, m+1]`, and `n ∈ A`: `∑_{m ∈ A, m ≠ n} 1/|t_n - t_m| ≤ 3 (1 + log(2R + 1))`.
(Proof: `|t_n - t_m| ≥ |n - m| - 1 ≥ (2/3)|n - m|` and `0 < |n - m| ≤ 2R`, then the harmonic sum.) The paper's bound
by `log(2 + |𝓘|)` is not needed: only `≪ L` is used, and `R ≍ x L^B`. -/
def Sep : Prop :=
  ∀ (A : Finset ℤ) (t : ℤ → ℝ) (R : ℝ) (n : ℤ), n ∈ A →
    (∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1) →
    (∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|) →
    (∀ m ∈ A, |(m : ℝ)| ≤ R) →
    ∑ m ∈ A.erase n, 1 / |t n - t m| ≤ 3 * (1 + Real.log (2 * R + 1))

/-- **ClassBound** (lines 1117-1121, one residue class, exact). For constants with `ZAt (1/6) 2 cz Cz x1`, every
`x ≥ max x1 1`, `N' ≥ x^{1/6}`, `R ≥ 0` with `2R + 2 ≤ x^2`, `β` supported on `N' < k ≤ 2N'`, a finite set `A` of
integers pairwise at least `3` apart with `|m| ≤ R`, and points `t_m ∈ [m, m+1]`:
`∑_{m ∈ A} |dpoly ⌊2N'⌋₊ β (t_m)|² ≤ ((N'+1) + Cz N' · 3(1 + log(2R+1)) + Cz |A| N'^{1-cz}) ∑_{k ≤ 2N'} |β_k|²`.
The bracket bounds the row sums: `G_{I,I} ≤ N' + 1`, `ZAt` for `I ≠ J` (there `2 ≤ |t_I - t_J| ≤ 2R + 2 ≤ x^2`),
then `Sep`. `0 ≤ R` is needed: for `A = ∅` and `2R + 1 ∈ (-1, 0)` the logarithm is very negative. -/
def ClassBound : Prop :=
  ∀ (cz Cz x1 : ℝ), ZAt (1 / 6) 2 cz Cz x1 →
  ∀ (x N' R : ℝ) (β : ℕ → ℂ) (A : Finset ℤ) (t : ℤ → ℝ),
    x1 ≤ x → 1 ≤ x → x ^ (1 / 6 : ℝ) ≤ N' → 0 ≤ R → 2 * R + 2 ≤ x ^ (2 : ℝ) →
    (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') →
    (∀ m ∈ A, |(m : ℝ)| ≤ R) →
    (∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|) →
    (∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1) →
    ∑ m ∈ A, ‖dpoly ⌊2 * N'⌋₊ β (t m)‖ ^ 2 ≤
      ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2

/-- **S2Arith** (line 1121, "`|𝓘| N'^{-c_z} ≤ 1`, since `N' ≥ x^{1/6}` and `(2A_s+2)/C_♭ ≤ c_z/6`. So the maximum is
`≪ N'L`, and the sum is `≪ L^{2C+1}`"), the arithmetic in exact form. For the fixed constants of `S2Body` with `Cz ≥ 0`
there are `K, x0` such that for `x ≥ x0`, `L = log x`: `1 ≤ x`; `2R + 2 ≤ x^2` for `R = cX x L^B + 1`; and for every
`N' ≥ x^{1/6}` and `0 ≤ s ≤ exp((2As+2)L/Cflat)` (`s` is `|S|`):
`3 ((N'+1) + Cz N' · 3(1 + log(2R+1)) + Cz s N'^{1-cz}) (N'+1) L^{2Cb} / N'² ≤ K L^{2Cb+1}`.
(`K = 12 + 60 Cz` works for large `x`.) -/
def S2Arith : Prop :=
  ∀ (cz Cz As B Cb Cflat cX : ℝ), 0 < cz → 0 ≤ Cz → 0 < As → 0 < B → 0 ≤ Cb → 0 < cX → 1 ≤ Cflat →
    6 * (2 * As + 2) / cz ≤ Cflat →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      1 ≤ x ∧ 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ (2 : ℝ) ∧
      ∀ N' s : ℝ, x ^ (1 / 6 : ℝ) ≤ N' → 0 ≤ s → s ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat) →
        3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
              Cz * s * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) / N' ^ 2 ≤
          K * Real.log x ^ (2 * Cb + 1)

/-- **Plan**: the conjunction of all statements of this file (the decomposition of ZetaSum). Close it last. -/
def Plan : Prop :=
  Small ∧ ZetaRight ∧ Dual ∧ Pins ∧ FordOne ∧ NonVacS2 ∧ Sep ∧ ClassBound ∧ S2Arith

end ArcsZSPlan
end


-- 原模块 ZsRoute
section
/-!
# The internal route of `Z` (lem:zetasum, the paper lines 1090-1098), frozen as separate statements

Statements only: every `def` below of type `Prop` is a closed statement, and nothing is proved in this file.
Paper: *Two-point Chowla and multiplicative functions at shifted primes*.
Imports `ZsPlan` (n29; `Small` n13, `ZetaRight` n14), hence `ZsTargets` (`ArcsZS.Z`, n8) and `ZsDefs` (`FordZeta`,
`ZAt`, n7).

The route is the smoothed one of n2/n21 (recommended by n21 and by n4), on a finite rectangle. For `y > 0`, real `u`:
* `pre y u = ∑_{1 ≤ n ≤ y} n^{iu}` (the prefix sum), `smo h y u = ∑_n n^{iu} w_h(n/y)` (the smoothed sum),
 `w_h` the continuous cutoff (`1` on `(0,1]`, linear down to `0` on `[1, 1+h]`, `0` beyond), and
 `W_h(s) = ((1+h)^{s+1} - 1)/(h s (s+1))` its Mellin transform (`ker`).
* `F(s) = ζ(s - iu) y^s W_h(s)`; `vert σ = ∫_{-T}^{T} F(σ + it) dt`; `horiz` = the two horizontal sides.
* Line 1093 (Perron, here smoothed): `pre ≈ smo = (1/2π) ∫_ℝ F(α + it) dt ≈ (1/2π) vert α`.
* Line 1096 (move the line to `Re s = 1 - δ₁`, no pole crossed): `vert α = vert σ₁ + i · horiz`.
* Line 1097 (Ford for `Re s ≤ 1`, `ZetaRight` for `Re s ≥ 1`): `‖ζ(s - iu)‖ ≤ zbd η u` on the rectangle.
* Line 1098 (the sum is `≪ N^{1-δ₁/4} L²`): `Params`, the arithmetic, with `η = 1/(400 (C0/δ + 1)²)`, `h = N^{-η/4}`,
 `T = N^η`, `α = 1 + η/4`, `σ₁ = 1 - η` and saving `c = η/8`.
* Lines 1092-1093 (conjugation, `u ≤ N^{1/3}`, intervals): `Assembly`.

How they compose (each arrow is a proof assuming exactly the named statements, `pg lean --uses`):
* `MellinW ∧ KernelDom → ExactSmoothed`; `KernelDom → Truncation`; `KernelDom → LeftBound`; `KernelDom → HorizBound`;
 `FordUniform (n18) → ZetaContour`.
* `SmoothErr ∧ ExactSmoothed ∧ Truncation ∧ Shift ∧ LeftBound ∧ HorizBound ∧ ZetaContour ∧ Params → LargeU`.
* `Small ∧ ZetaRight ∧ LargeU ∧ Assembly → ArcsZS.Z` (the root, n8).
-/

namespace ArcsZSRoute

open ArcsZS ArcsZSPlan Complex

/-- The cutoff `w_h(x)`: `0` for `x ≤ 0`, else `(max(1+h-x, 0) - max(1-x, 0))/h`; for `h > 0` it is `1` on `(0, 1]`,
`(1+h-x)/h` on `[1, 1+h]` and `0` on `[1+h, ∞)`. -/
noncomputable def wt (h x : ℝ) : ℝ :=
  if 0 < x then (max (1 + h - x) 0 - max (1 - x) 0) / h else 0

/-- `W_h(s) = ((1+h)^{s+1} - 1) / (h s (s+1))`, the Mellin transform of `w_h` for `Re s > 0`. -/
noncomputable def ker (h : ℝ) (s : ℂ) : ℂ :=
  (((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) / ((h : ℂ) * s * (s + 1))

/-- The prefix sum `∑_{1 ≤ n ≤ y} n^{iu}`. -/
noncomputable def pre (y u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℂ) ^ ((u : ℂ) * I)

/-- The smoothed sum `∑_{1 ≤ n ≤ (1+h) y} n^{iu} w_h(n/y)`. -/
noncomputable def smo (h y u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊(1 + h) * y⌋₊, (n : ℂ) ^ ((u : ℂ) * I) * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)

/-- The integrand `F(s) = ζ(s - iu) y^s W_h(s)`. -/
noncomputable def F (h y u : ℝ) (s : ℂ) : ℂ :=
  riemannZeta (s - (u : ℂ) * I) * (y : ℂ) ^ s * ker h s

/-- The vertical side `∫_{-T}^{T} F(σ + it) dt`. -/
noncomputable def vert (σ h y u T : ℝ) : ℂ :=
  ∫ t in -T..T, F h y u ((σ : ℂ) + (t : ℂ) * I)

/-- The horizontal sides `∫_{σ₁}^{α} F(x - iT) dx - ∫_{σ₁}^{α} F(x + iT) dx`, in the form of Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners `σ₁ - iT` and `α + iT`. -/
noncomputable def horiz (σ₁ α h y u T : ℝ) : ℂ :=
  (∫ x in σ₁..α, F h y u ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) - ∫ x in σ₁..α, F h y u ((x : ℂ) + (T : ℂ) * I)

/-- `η(δ, C0) = 1/(400 (C0/δ + 1)²)`: the paper's `δ₁` (line 1094), chosen so that `4.45 η^{3/2} C0/δ < η/4`. -/
noncomputable def eta (δ C0 : ℝ) : ℝ := 1 / (400 * (C0 / δ + 1) ^ 2)

/-- The smoothing length `h = N^{-η/4}`. -/
noncomputable def hp (η N : ℝ) : ℝ := N ^ (-(η / 4))

/-- The height `T = N^η` (the paper's `T = N^{3δ₁/4}`; here `N^η` is what the smoothed budget needs). -/
noncomputable def Tp (η N : ℝ) : ℝ := N ^ η

/-- The bound for `ζ(s - iu)` on the rectangle (line 1097): `82 (2u)^{4.45 η^{3/2}} log(2u + 2)`. -/
noncomputable def zbd (η u : ℝ) : ℝ := 82 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2)

/-- The total error of the large-`u` case, with `h = hp η N`, `T = Tp η N`, `α = 1 + η/4`, `σ₁ = 1 - η`:
`(h y + 1) + 32 (1 + 1/(α - 1)) y^α/(h T) + (1/2π) (16 π zbd y^{σ₁}/h + 32 (α - σ₁) zbd y^α/(h (1 + T²)))`
(smoothing, truncation, left side, horizontal sides). -/
noncomputable def err (η N u y : ℝ) : ℝ :=
  (hp η N * y + 1) + 32 * (1 + 1 / ((1 + η / 4) - 1)) * y ^ (1 + η / 4) / (hp η N * Tp η N) +
    1 / (2 * Real.pi) *
      (16 * Real.pi * zbd η u * y ^ (1 - η) / hp η N +
        32 * ((1 + η / 4) - (1 - η)) * zbd η u * y ^ (1 + η / 4) / (hp η N * (1 + Tp η N ^ 2)))

/-- **SmoothErr** (line 1093; the cutoff replaces the sharp sum). For `h > 0`, `y > 0` and every real `u`:
`‖pre y u - smo h y u‖ ≤ h y + 1`. (They differ only at the integers `n ∈ (y, (1+h) y]`, each weighted by
`|w_h| ≤ 1`, and there are at most `h y + 1` of them. `h ≤ 1` is not needed here.) -/
def SmoothErr : Prop :=
  ∀ h y u : ℝ, 0 < h → 0 < y → ‖pre y u - smo h y u‖ ≤ h * y + 1

/-- **MellinW** (line 1093; the transform of the cutoff). For `h > 0` and `Re s > 0`, the Mellin transform of `w_h`
converges and equals `W_h(s)`. -/
def MellinW : Prop :=
  ∀ (h : ℝ) (s : ℂ), 0 < h → 0 < s.re → HasMellin (fun x : ℝ => ((wt h x : ℝ) : ℂ)) s (ker h s)

/-- **KernelDom** (line 1093; domination of the kernel). For `0 < h ≤ 1`, `3/4 ≤ σ ≤ 2` and real `t`:
`‖W_h(σ + it)‖ ≤ 16 / (h (1 + t²))`. (Numerator `≤ 2³ + 1 = 9`, denominator `≥ h (σ² + t²) ≥ (9/16) h (1 + t²)`.) -/
def KernelDom : Prop :=
  ∀ h σ t : ℝ, 0 < h → h ≤ 1 → 3 / 4 ≤ σ → σ ≤ 2 →
    ‖ker h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2))

/-- **ExactSmoothed** (line 1093; the exact smoothed Perron formula: Mellin inversion of `w_h` at `n/y` and the
interchange of `∑_{n ≥ 1}` with `∫_ℝ`). For `1 < α ≤ 2`, `0 < h ≤ 1`, `y > 0` and every real `u`:
`smo h y u = (1/2π) ∫_ℝ ζ(α + it - iu) y^{α+it} W_h(α + it) dt`. (`α ≤ 2` only matches `KernelDom`.) -/
def ExactSmoothed : Prop :=
  ∀ α h y u : ℝ, 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y →
    smo h y u = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F h y u ((α : ℂ) + (t : ℂ) * I)

/-- **Truncation** (line 1093; cutting the line at height `T`). For `1 < α ≤ 2`, `0 < h ≤ 1`, `y > 0`, `T > 0` and
every real `u`: `‖(1/2π) ∫_ℝ F(α + it) dt - (1/2π) ∫_{-T}^{T} F(α + it) dt‖ ≤ 32 (1 + 1/(α - 1)) y^α / (h T)`.
(`‖ζ(α + iτ)‖ ≤ ζ(α) ≤ 1 + 1/(α-1)` for every real `τ`, `KernelDom`, and `∫_{|t| > T} t^{-2} dt = 2/T`.) -/
def Truncation : Prop :=
  ∀ α h y u T : ℝ, 1 < α → α ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 < T →
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u ((α : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert α h y u T‖ ≤ 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T)

/-- **Shift** (line 1096; "move the line to `Re s = 1 - δ₁`. No pole is crossed, since `|Im(s - iu)| ≥ u/2`").
For `0 < σ₁ ≤ α`, `h > 0`, `y > 0` and `0 < T < u`: `vert α = vert σ₁ + i · horiz σ₁ α`. (Cauchy on the closed
rectangle `[σ₁, α] × [-T, T]`: the pole `1 + iu` of `ζ(s - iu)` has `Im = u > T`, the poles `0, -1` of `W_h` have
`Re ≤ 0 < σ₁`.) -/
def Shift : Prop :=
  ∀ σ₁ α h y u T : ℝ, 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 < T → T < u →
    vert α h y u T = vert σ₁ h y u T + I * horiz σ₁ α h y u T

/-- **LeftBound** (lines 1097-1098; the shifted vertical side). For `3/4 ≤ σ ≤ 2`, `0 < h ≤ 1`, `y > 0`, `T ≥ 0`, and
`B` bounding `‖ζ(σ + i(t - u))‖` for `|t| ≤ T`: `‖vert σ‖ ≤ 16 π B y^σ / h` (`KernelDom` and `∫_ℝ dt/(1+t²) = π`). -/
def LeftBound : Prop :=
  ∀ σ h y u T B : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → 0 < h → h ≤ 1 → 0 < y → 0 ≤ T →
    (∀ t : ℝ, -T ≤ t → t ≤ T → ‖riemannZeta ((σ : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ B) →
    ‖vert σ h y u T‖ ≤ 16 * Real.pi * B * y ^ σ / h

/-- **HorizBound** (lines 1097-1098; the horizontal sides). For `3/4 ≤ σ₁ ≤ α ≤ 2`, `0 < h ≤ 1`, `y ≥ 1`, and `B`
bounding `‖ζ(x + i(±T - u))‖` for `σ₁ ≤ x ≤ α`: `‖horiz σ₁ α‖ ≤ 32 (α - σ₁) B y^α / (h (1 + T²))`. -/
def HorizBound : Prop :=
  ∀ σ₁ α h y u T B : ℝ, 3 / 4 ≤ σ₁ → σ₁ ≤ α → α ≤ 2 → 0 < h → h ≤ 1 → 1 ≤ y →
    (∀ x : ℝ, σ₁ ≤ x → x ≤ α →
      ‖riemannZeta ((x : ℂ) + ((-T - u : ℝ) : ℂ) * I)‖ ≤ B ∧
        ‖riemannZeta ((x : ℂ) + ((T - u : ℝ) : ℂ) * I)‖ ≤ B) →
    ‖horiz σ₁ α h y u T‖ ≤ 32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2))

/-- **ZetaContour** (line 1097; "by [Ford, Theorem 1] for `Re s ≤ 1`, and the elementary bound ... for `σ ≥ 1`").
From `FordZeta` and `ZetaRight`: for `0 ≤ η ≤ 1/2`, `σ ≥ 1 - η` and `3 ≤ |τ| ≤ 2u`:
`‖ζ(σ + iτ)‖ ≤ zbd η u = 82 (2u)^{4.45 η^{3/2}} log(2u + 2)`. (For `σ ≤ 1` from `FordUniform` (n18) and monotonicity in
`|τ|`; for `σ ≥ 1` from `ZetaRight`, as `(2u)^{4.45 η^{3/2}} ≥ 1`.) -/
def ZetaContour : Prop :=
  FordZeta → ZetaRight → ∀ η u σ τ : ℝ, 0 ≤ η → η ≤ 1 / 2 → 1 - η ≤ σ → 3 ≤ |τ| → |τ| ≤ 2 * u →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ zbd η u

/-- **Params** (lines 1094-1098; the choice of `δ₁` and the final arithmetic). For `δ, C0 > 0`, `η = eta δ C0`
satisfies `0 < η ≤ 1/400`, and there are `C, x0` such that for `x ≥ x0`, `N ≥ x^δ`, `N^{1/3} < u ≤ x^{C0}` and
`1 ≤ y ≤ 2N`: `1 ≤ N`, `0 < h ≤ 1`, `0 < T`, `3 + T ≤ u` and `err η N u y ≤ C N^{1 - η/8}`
(`h = hp η N`, `T = Tp η N`). -/
def Params : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 →
    0 < eta δ C0 ∧ eta δ C0 ≤ 1 / 400 ∧
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N →
      1 ≤ N ∧ 0 < hp (eta δ C0) N ∧ hp (eta δ C0) N ≤ 1 ∧ 0 < Tp (eta δ C0) N ∧
        3 + Tp (eta δ C0) N ≤ u ∧ err (eta δ C0) N u y ≤ C * N ^ (1 - eta δ C0 / 8)

/-- **LargeU** (lines 1093-1098; the large-`u` case of `ZAt`, for prefix sums). From `FordZeta` and `ZetaRight`: for
`δ, C0 > 0` there are `C, x0` such that for `x ≥ x0`, `N ≥ x^δ`, `N^{1/3} < u ≤ x^{C0}` and `1 ≤ y ≤ 2N`:
`‖∑_{1 ≤ n ≤ y} n^{iu}‖ ≤ C N^{1 - η/8}` with `η = eta δ C0`. -/
def LargeU : Prop :=
  FordZeta → ZetaRight → ∀ δ C0 : ℝ, 0 < δ → 0 < C0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N → ‖pre y u‖ ≤ C * N ^ (1 - eta δ C0 / 8)

/-- **Assembly** (lines 1092-1093: "by conjugation take `u > 0`. If `u ≤ N^{1/3}`, comparison with the integral
gives ... `≪ N/u`"; intervals as differences of prefixes; empty intervals). From `Small` (n13) and a prefix bound
`‖pre y u‖ ≤ C N^{1-c}` on the large-`u` range: `ZAt δ C0 c C' x0'` for some `C', x0'` (same `c`). -/
def Assembly : Prop :=
  Small → ∀ δ C0 c C x0 : ℝ, 0 < δ → 0 < C0 → 0 < c →
    (∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N → ‖pre y u‖ ≤ C * N ^ (1 - c)) →
    ∃ C' x0' : ℝ, ZAt δ C0 c C' x0'

end ArcsZSRoute
end


-- 原模块 AsmGate696
section
/-!
# Proof of `ArcsZSRoute.Assembly` (n47; the paper lines 1092-1093), unit

Take `C' = 10 + 2|C|` and `x0' = max x0 (2^(1/δ))`, so `N ≥ x^δ ≥ 2`.
* `⌈a⌉₊ > ⌊b⌋₊`: the sum is empty.
* `|u| ≤ N^(1/3)`: `Small` gives `‖S - ∫_a^b y^{iu} dy‖ ≤ 3(1+|u|) ≤ 6N/|u|` (as `|u|² ≤ |u|³ ≤ N`), and
 `‖∫_a^b y^{iu} dy‖ = ‖b^{1+iu} - a^{1+iu}‖/‖1+iu‖ ≤ (a+b)/|u| ≤ 4N/|u|`; total `10 N/|u|`. No condition on `c`.
* `|u| > N^(1/3)`: by conjugation the norm of the sum at `u` equals that at `|u|`; the sum over
 `Icc ⌈a⌉₊ ⌊b⌋₊` is `pre ⌊b⌋₊ |u| - pre (⌈a⌉₊ - 1) |u|`, both arguments in `[1, 2N]`; the hypothesis twice.
-/

namespace AsmF696

open Complex ArcsZS ArcsZSPlan ArcsZSRoute

/-- Conjugation: the sum of `n^{-iu}` has the same norm as the sum of `n^{iu}` (every `n : ℕ`, `arg n = 0 ≠ π`). -/
theorem norm_sum_neg (s : Finset ℕ) (u : ℝ) :
    ‖∑ n ∈ s, (n : ℂ) ^ (((-u : ℝ) : ℂ) * I)‖ = ‖∑ n ∈ s, (n : ℂ) ^ ((u : ℂ) * I)‖ := by
  have h : ∑ n ∈ s, (n : ℂ) ^ (((-u : ℝ) : ℂ) * I)
      = (starRingEnd ℂ) (∑ n ∈ s, (n : ℂ) ^ ((u : ℂ) * I)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have h1 : ((-u : ℝ) : ℂ) * I = (starRingEnd ℂ) ((u : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]
      exact Real.pi_pos.ne
    rw [h1, Complex.cpow_conj _ _ harg, map_natCast]
  rw [h, Complex.norm_conj]

/-- The integers of `[k, m]` as a difference of two prefixes, for `1 ≤ k ≤ m`. -/
theorem sum_Icc_eq_sub (v : ℝ) (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ n ∈ Finset.Icc k m, (n : ℂ) ^ ((v : ℂ) * I) =
      ∑ n ∈ Finset.Icc 1 m, (n : ℂ) ^ ((v : ℂ) * I) -
        ∑ n ∈ Finset.Icc 1 (k - 1), (n : ℂ) ^ ((v : ℂ) * I) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : Finset.Icc (j + 1) m = Finset.Ioc j m := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have e2 : Finset.Icc 1 m = Finset.Ioc 0 m := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have e3 : Finset.Icc 1 (j + 1 - 1) = Finset.Ioc 0 j := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hjm : j ≤ m := by omega
  rw [e1, e2, e3, ← Finset.sum_Ioc_consecutive (fun n : ℕ => (n : ℂ) ^ ((v : ℂ) * I))
    (Nat.zero_le j) hjm]
  ring

/-- `‖∫_a^b y^{iu} dy‖ ≤ (a + b)/|u|` for `a, b > 0`, `u ≠ 0` (primitive `y^{1+iu}/(1+iu)`). -/
theorem norm_integral_le (u a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) :
    ‖∫ y in a..b, (y : ℂ) ^ ((u : ℂ) * I)‖ ≤ (a + b) / |u| := by
  have hre : -1 < ((u : ℂ) * I).re := by simp
  rw [integral_cpow (Or.inl hre), norm_div]
  have hnum : ‖(b : ℂ) ^ ((u : ℂ) * I + 1) - (a : ℂ) ^ ((u : ℂ) * I + 1)‖ ≤ b + a := by
    have hre1 : ((u : ℂ) * I + 1).re = 1 := by simp
    calc ‖(b : ℂ) ^ ((u : ℂ) * I + 1) - (a : ℂ) ^ ((u : ℂ) * I + 1)‖
        ≤ ‖(b : ℂ) ^ ((u : ℂ) * I + 1)‖ + ‖(a : ℂ) ^ ((u : ℂ) * I + 1)‖ := norm_sub_le _ _
      _ = b + a := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.norm_cpow_eq_rpow_re_of_pos ha, hre1,
          Real.rpow_one, Real.rpow_one]
  have hden : |u| ≤ ‖(u : ℂ) * I + 1‖ := by
    have h := Complex.abs_im_le_norm ((u : ℂ) * I + 1)
    have him : ((u : ℂ) * I + 1).im = u := by simp
    rw [him] at h
    exact h
  have hu' : 0 < |u| := abs_pos.mpr hu
  have hden0 : 0 < ‖(u : ℂ) * I + 1‖ := lt_of_lt_of_le hu' hden
  calc ‖(b : ℂ) ^ ((u : ℂ) * I + 1) - (a : ℂ) ^ ((u : ℂ) * I + 1)‖ / ‖(u : ℂ) * I + 1‖
      ≤ (b + a) / ‖(u : ℂ) * I + 1‖ := div_le_div_of_nonneg_right hnum hden0.le
    _ ≤ (b + a) / |u| := div_le_div_of_nonneg_left (by linarith) hu' hden
    _ = (a + b) / |u| := by rw [add_comm]

/-- **Assembly** (n47). -/
theorem assembly : ArcsZSRoute.Assembly := by
  intro hSmall δ C0 c C x0 hδ _hC0 _hc hpre
  refine ⟨10 + 2 * |C|, max x0 ((2 : ℝ) ^ (1 / δ)), ?_⟩
  intro x hx N u a b hN hu1 hux ha hb
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
  -- `N ≥ 2`
  have hN2 : 2 ≤ N := by
    have h1 : ((2 : ℝ) ^ (1 / δ)) ^ δ ≤ x ^ δ :=
      Real.rpow_le_rpow (by positivity) hx2 hδ.le
    have h2 : ((2 : ℝ) ^ (1 / δ)) ^ δ = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_mul_cancel₀ hδ.ne',
        Real.rpow_one]
    linarith
  have hNpos : 0 < N := by linarith
  have hupos : 0 < |u| := by linarith
  have hRHS0 : 0 ≤ N / |u| + N ^ (1 - c) := by positivity
  have hC'0 : 0 ≤ 10 + 2 * |C| := by positivity
  by_cases hkm : ⌈a⌉₊ ≤ ⌊b⌋₊
  swap
  · rw [Finset.Icc_eq_empty hkm, Finset.sum_empty, norm_zero]
    exact mul_nonneg hC'0 hRHS0
  -- a non-empty interval: `2 ≤ ⌈a⌉₊ ≤ ⌊b⌋₊`, `a ≤ b`
  have ha2 : 2 ≤ a := by linarith
  have hk2 : 2 ≤ ⌈a⌉₊ := by
    have h : (2 : ℝ) ≤ (⌈a⌉₊ : ℝ) := le_trans ha2 (Nat.le_ceil a)
    exact_mod_cast h
  have hb1 : 1 ≤ b := Nat.floor_pos.mp (by omega)
  have hfb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hkmR : (⌈a⌉₊ : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast hkm
  have hab : a ≤ b := by linarith [Nat.le_ceil a]
  by_cases hsmall : |u| ≤ N ^ (1 / 3 : ℝ)
  · -- small `u`: `Small` and the integral
    have hS := hSmall N u a b hNpos ha hab hb
    have hI := norm_integral_le u a b (by linarith) (by linarith) (abs_pos.mp hupos)
    have hu3 : |u| ^ 3 ≤ N := by
      have h1 : |u| ^ 3 ≤ (N ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hsmall 3
      have h2 : (N ^ (1 / 3 : ℝ)) ^ 3 = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
      linarith
    have hu2 : |u| ^ 2 ≤ N := by
      nlinarith [mul_le_mul_of_nonneg_left hu1 (sq_nonneg |u|)]
    set S := ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * I) with hSdef
    set J := ∫ y in a..b, (y : ℂ) ^ ((u : ℂ) * I) with hJdef
    have hSle : ‖S‖ ≤ 3 * (1 + |u|) + (a + b) / |u| := by
      calc ‖S‖ = ‖(S - J) + J‖ := by rw [sub_add_cancel]
        _ ≤ ‖S - J‖ + ‖J‖ := norm_add_le _ _
        _ ≤ 3 * (1 + |u|) + (a + b) / |u| := add_le_add hS hI
    have h1 : 3 * (1 + |u|) ≤ 6 * (N / |u|) := by
      rw [mul_div_assoc', le_div_iff₀ hupos]
      nlinarith
    have h2 : (a + b) / |u| ≤ 4 * (N / |u|) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hupos.le
    have h3 : 0 ≤ N / |u| := by positivity
    have h4 : 0 ≤ N ^ (1 - c) := by positivity
    have h5 : 0 ≤ |C| := abs_nonneg C
    calc ‖S‖ ≤ 10 * (N / |u|) := by linarith
      _ ≤ (10 + 2 * |C|) * (N / |u| + N ^ (1 - c)) := by
        nlinarith [mul_nonneg h5 h3, mul_nonneg h5 h4]
  · -- large `u`: conjugate to `|u|`, then two prefixes
    replace hsmall : N ^ (1 / 3 : ℝ) < |u| := not_le.mp hsmall
    have hS_eq : ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * I)‖
        = ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ (((|u| : ℝ) : ℂ) * I)‖ := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, norm_sum_neg]
    rw [hS_eq, sum_Icc_eq_sub |u| ⌈a⌉₊ ⌊b⌋₊ (by omega) hkm]
    have hy1 : pre (⌊b⌋₊ : ℝ) |u| = ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℂ) ^ (((|u| : ℝ) : ℂ) * I) := by
      simp only [pre, Nat.floor_natCast]
    have hy2 : pre ((⌈a⌉₊ - 1 : ℕ) : ℝ) |u| =
        ∑ n ∈ Finset.Icc 1 (⌈a⌉₊ - 1), (n : ℂ) ^ (((|u| : ℝ) : ℂ) * I) := by
      simp only [pre, Nat.floor_natCast]
    rw [← hy1, ← hy2]
    have hy1a : (1 : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊b⌋₊)
    have hy2a : (1 : ℝ) ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌈a⌉₊ - 1)
    have hy2b : ((⌈a⌉₊ - 1 : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := by
      exact_mod_cast (by omega : ⌈a⌉₊ - 1 ≤ ⌊b⌋₊)
    have hB1 := hpre x hx0 N |u| (⌊b⌋₊ : ℝ) hN hsmall hux hy1a (by linarith)
    have hB2 := hpre x hx0 N |u| ((⌈a⌉₊ - 1 : ℕ) : ℝ) hN hsmall hux hy2a (by linarith)
    have h3 : 0 ≤ N / |u| := by positivity
    have h4 : 0 ≤ N ^ (1 - c) := by positivity
    calc ‖pre (⌊b⌋₊ : ℝ) |u| - pre ((⌈a⌉₊ - 1 : ℕ) : ℝ) |u|‖
        ≤ ‖pre (⌊b⌋₊ : ℝ) |u|‖ + ‖pre ((⌈a⌉₊ - 1 : ℕ) : ℝ) |u|‖ := norm_sub_le _ _
      _ ≤ C * N ^ (1 - c) + C * N ^ (1 - c) := add_le_add hB1 hB2
      _ ≤ (10 + 2 * |C|) * (N / |u| + N ^ (1 - c)) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) h4, mul_nonneg (abs_nonneg C) h3]

end AsmF696
end


-- 原模块 BoundsTools703
section
namespace BoundsTools703
open Complex ArcsZSRoute

/-- Only the scalar majorant needs to be integrable in the later integral comparisons. -/
theorem norm_F_le (hK : KernelDom) {h y u σ t B : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hσ : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hy : 0 < y)
    (hB : ‖riemannZeta ((σ : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ B) :
    ‖F h y u ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      B * y ^ σ * (16 / (h * (1 + t ^ 2))) := by
  have hz : (σ : ℂ) + (t : ℂ) * I - (u : ℂ) * I =
      (σ : ℂ) + ((t - u : ℝ) : ℂ) * I := by push_cast; ring
  have hp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  unfold F
  rw [norm_mul, norm_mul, hz, hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hy.le _))
    (hK h σ t hh hh1 hσ hσ2) (norm_nonneg _) 
    (mul_nonneg ((norm_nonneg _).trans hB) (Real.rpow_nonneg hy.le _))

end BoundsTools703
end


-- 原模块 CB684
section
/-!
# ClassBound from Dual and Sep (ZetaSum, the paper lines 1117-1121; unit)

Decomposition check of the frozen plan `ZsPlan.lean` (sha256 `33304e10…`): the arrow
`Dual ∧ Sep → ClassBound`, with `Dual` (n15) and `Sep` (n24) as hypotheses and nothing else.
-/

namespace ZsCB684

open ArcsMV ArcsZS ArcsZSPlan

/-- `ZAt` forces `C ≥ 0`: its instance with an empty sum (`a = N`, `b = 0`). -/
theorem C_nonneg_of_ZAt {cz Cz x1 : ℝ} (hZ : ZAt (1 / 6) 2 cz Cz x1) : 0 ≤ Cz := by
  unfold ZAt at hZ
  have hx1 : x1 ≤ max x1 1 := le_max_left _ _
  have hx : (1 : ℝ) ≤ max x1 1 := le_max_right _ _
  have hNpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hu1 : (1 : ℝ) ≤ |(1 : ℝ)| := by simp
  have hux : |(1 : ℝ)| ≤ (max x1 1) ^ (2 : ℝ) := by
    rw [abs_one]; exact Real.one_le_rpow hx (by norm_num)
  have h := hZ (max x1 1) hx1 ((max x1 1) ^ (1 / 6 : ℝ)) 1 ((max x1 1) ^ (1 / 6 : ℝ)) 0 le_rfl hu1 hux
    le_rfl (by linarith)
  have hempty : Finset.Icc ⌈(max x1 1) ^ (1 / 6 : ℝ)⌉₊ ⌊(0 : ℝ)⌋₊ = ∅ := by
    rw [Nat.floor_zero]
    apply Finset.Icc_eq_empty_of_lt
    exact Nat.ceil_pos.mpr hNpos
  rw [hempty, Finset.sum_empty, norm_zero, abs_one, div_one] at h
  have hpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz) := by
    have := Real.rpow_nonneg hNpos.le (1 - cz)
    linarith
  by_contra hneg
  replace hneg : Cz < 0 := lt_of_not_ge hneg
  have : Cz * ((max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz)) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos
  linarith

/-- The support of `β`: `{k : N' < k ≤ 2N'} = Icc (⌊N'⌋₊ + 1) ⌊2N'⌋₊` has at most `N' + 1` elements. -/
theorem card_support_le {N' : ℝ} (hN0 : 0 < N') :
    (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ N' + 1 := by
  rw [Nat.card_Icc]
  have h1 : (⌊2 * N'⌋₊ : ℝ) ≤ 2 * N' := Nat.floor_le (by linarith)
  have h2 : N' < (⌊N'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N'
  rcases le_or_gt (⌊N'⌋₊ + 1) (⌊2 * N'⌋₊ + 1) with hle | hlt
  · rw [Nat.cast_sub hle]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le hlt.le]
    simp only [CharP.cast_eq_zero]
    linarith

/-- `dpoly ⌊2N'⌋₊ β s` is the sum over the support of `β`. -/
theorem dpoly_eq_support {N' : ℝ} (hN0 : 0 < N') {β : ℕ → ℂ}
    (hβ : ∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') (s : ℝ) :
    dpoly ⌊2 * N'⌋₊ β s =
      ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, β k * (k : ℂ) ^ ((s : ℂ) * Complex.I) := by
  unfold dpoly
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hkK
    have hb : β k = 0 := by
      by_contra hne
      apply hkK
      have h1 := (hβ k hne).1
      have h2 : ⌊N'⌋₊ < k := (Nat.floor_lt hN0.le).mpr h1
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [hb, zero_mul]

/-- The sum of `|β_k|²` over the support is at most the sum over `Icc 1 ⌊2N'⌋₊`. -/
theorem sum_support_le {N' : ℝ} (β : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro _ _ _
    positivity

/-- Two points of a `3`-separated class with `|m| ≤ R`: `2 ≤ |t_i - t_j| ≤ 2R + 1`. -/
theorem sep_bounds {A : Finset ℤ} {t : ℤ → ℝ} {R : ℝ}
    (hAR : ∀ m ∈ A, |(m : ℝ)| ≤ R)
    (hA3 : ∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|)
    (ht : ∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1)
    {i j : ℤ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    2 ≤ |t i - t j| ∧ |t i - t j| ≤ 2 * R + 1 := by
  have h3 := hA3 i hi j hj hij
  obtain ⟨ti1, ti2⟩ := ht i hi
  obtain ⟨tj1, tj2⟩ := ht j hj
  have hiR := hAR i hi
  have hjR := hAR j hj
  rw [abs_le] at hiR hjR
  constructor
  · rcases le_abs.mp h3 with h | h
    · have h' : (3 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by exact_mod_cast h
      exact le_abs.mpr (Or.inl (by linarith))
    · have h' : (3 : ℝ) ≤ -((i : ℝ) - (j : ℝ)) := by exact_mod_cast h
      exact le_abs.mpr (Or.inr (by linarith))
  · rw [abs_le]
    constructor <;> linarith

/-- **ClassBound from Dual and Sep** (lines 1117-1121, one residue class). -/
theorem classBound_of (h1 : ArcsZSPlan.Dual) (h2 : ArcsZSPlan.Sep) : ArcsZSPlan.ClassBound := by
  intro cz Cz x1 hZ x N' R β A t hx1 hx hN hR hRx hβ hAR hA3 ht
  have hCz : 0 ≤ Cz := C_nonneg_of_ZAt hZ
  have hN1 : 1 ≤ N' := le_trans (Real.one_le_rpow hx (by norm_num)) hN
  have hN0 : 0 < N' := by linarith
  unfold ArcsZS.ZAt at hZ
  unfold ArcsZSPlan.Dual at h1
  unfold ArcsZSPlan.Sep at h2
  have hlog : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - cz) := Real.rpow_nonneg hN0.le _
  have hM0 : 0 ≤ (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) +
      Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
    have : 0 ≤ Cz * N' * (3 * (1 + Real.log (2 * R + 1))) := by positivity
    have : 0 ≤ Cz * (A.card : ℝ) * N' ^ (1 - cz) := by positivity
    linarith
  -- row sums of `G_{i,j} = ∑_{k ∈ K} k^{i(t_i - t_j)}`
  have hrow : ∀ i ∈ A, ∑ j ∈ A, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
      (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
      (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
    intro i hi
    rw [← Finset.add_sum_erase A _ hi]
    -- the diagonal term: `G_{i,i} = card K ≤ N' + 1`
    have hdiag : ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t i : ℝ) : ℂ) * Complex.I)‖ ≤ N' + 1 := by
      simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Complex.norm_natCast]
      exact card_support_le hN0
    -- the off-diagonal terms, by `ZAt` at `N = N'`, `u = t_i - t_j`, `a = ⌊N'⌋₊ + 1`, `b = 2N'`
    have hoff : ∀ j ∈ A.erase i, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
        Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) := by
      intro j hj
      obtain ⟨hji, hjA⟩ := Finset.mem_erase.mp hj
      obtain ⟨hu2, huR⟩ := sep_bounds hAR hA3 ht hi hjA (Ne.symm hji)
      have hZ' := hZ x hx1 N' (t i - t j) ((⌊N'⌋₊ + 1 : ℕ) : ℝ) (2 * N') hN (by linarith)
        (by linarith) (by push_cast; exact (Nat.lt_floor_add_one N').le) le_rfl
      rw [Nat.ceil_natCast] at hZ'
      rw [mul_one_div]
      exact hZ'
    have e1 : ∑ j ∈ A.erase i, Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) =
        Cz * N' * ∑ j ∈ A.erase i, 1 / |t i - t j| + Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) := by
      rw [Finset.mul_sum]
      have : Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) = ∑ j ∈ A.erase i, Cz * N' ^ (1 - cz) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hSep := h2 A t R i hi ht hA3 hAR
    have hcard : ((A.erase i).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_erase_le
    have hoffsum : ∑ j ∈ A.erase i, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
        Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
      calc _ ≤ ∑ j ∈ A.erase i, Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) := Finset.sum_le_sum hoff
        _ = Cz * N' * ∑ j ∈ A.erase i, 1 / |t i - t j| + Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) := e1
        _ ≤ Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hSep (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hCz) hrp
    linarith
  have hD := h1 A t (Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊) β
    ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz))
    (fun k hk => by simp only [Finset.mem_Icc] at hk; omega) hM0 hrow
  calc ∑ m ∈ A, ‖dpoly ⌊2 * N'⌋₊ β (t m)‖ ^ 2
      = ∑ m ∈ A, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, β k * (k : ℂ) ^ ((t m : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro m _
        rw [dpoly_eq_support hN0 hβ]
    _ ≤ ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := hD
    _ ≤ ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_support_le β) hM0

end ZsCB684
end


-- 原模块 Contour695
section
/-!
# ZetaContour (n43, the paper line 1097), proved directly from `FordZeta` and `ZetaRight`

`ArcsZSRoute.ZetaContour : FordZeta → ZetaRight → ∀ η u σ τ, 0 ≤ η → η ≤ 1/2 → 1 - η ≤ σ → 3 ≤ |τ| → |τ| ≤ 2u →
‖ζ(σ + iτ)‖ ≤ zbd η u`, `zbd η u = 82 (2u)^{4.45 η^{3/2}} log(2u + 2)`.
* `σ ≤ 1` (then `σ ≥ 1/2`): `FordZeta`, with `riemannZeta_conj` for `τ ≤ -3`; then `(1-σ)^{3/2} ≤ η^{3/2}`,
 `|τ|^a ≤ (2u)^a`, `(log |τ|)^{2/3} ≤ log |τ| ≤ log(2u+2)` (as `log |τ| ≥ log 3 > 1`) and `76.2 ≤ 82`.
* `σ > 1`: `ZetaRight` gives `5 log(|τ| + 2) ≤ 5 log(2u + 2)`, and `(2u)^{4.45 η^{3/2}} ≥ 1` as `2u ≥ 3`.
No `--uses`: `FordZeta` and `ZetaRight` are the premises of the statement itself.
-/

namespace ZsContour695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex

/-- `FordZeta` in the lower half-plane, by `riemannZeta_conj`. -/
theorem ford_neg (hF : FordZeta) (σ τ : ℝ) (hτ : τ ≤ -3) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * (-τ) ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log (-τ) ^ (2 / 3 : ℝ) := by
  have h := hF σ (-τ) (by linarith) h1 h2
  have hc : (σ : ℂ) + (τ : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + ((-τ : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hc, riemannZeta_conj, Complex.norm_conj]
  exact h

/-- `FordZeta` for `3 ≤ |τ|` in either half-plane. -/
theorem ford_abs (hF : FordZeta) (σ τ : ℝ) (hτ : 3 ≤ |τ|) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h] at hτ ⊢
    exact hF σ τ hτ h1 h2
  · rw [abs_of_neg h] at hτ ⊢
    exact ford_neg hF σ τ (by linarith) h1 h2

theorem contour (hF : FordZeta) (hZR : ZetaRight) (η u σ τ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hσ : 1 - η ≤ σ) (hτ3 : 3 ≤ |τ|) (hτu : |τ| ≤ 2 * u) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ zbd η u := by
  unfold zbd
  have he0 : (0 : ℝ) ≤ 4.45 * η ^ (3 / 2 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hη0 _)
  have h2u3 : (3 : ℝ) ≤ 2 * u := le_trans hτ3 hτu
  have h2u0 : (0 : ℝ) ≤ 2 * u := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) := Real.one_le_rpow (by linarith) he0
  have hlog0 : 0 ≤ Real.log (2 * u + 2) := Real.log_nonneg (by linarith)
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · -- `σ ≤ 1`: Ford.
    have hF' := ford_abs hF σ τ hτ3 (by linarith) hσ1
    have hτ1 : (1 : ℝ) ≤ |τ| := by linarith
    have hexp : 4.45 * (1 - σ) ^ (3 / 2 : ℝ) ≤ 4.45 * η ^ (3 / 2 : ℝ) := by
      have : (1 - σ) ^ (3 / 2 : ℝ) ≤ η ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      linarith
    have hA : |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hτ1 hexp)
        (Real.rpow_le_rpow (abs_nonneg _) hτu he0)
    have hlog1 : (1 : ℝ) ≤ Real.log |τ| := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact le_trans (by have := Real.exp_one_lt_d9; linarith) hτ3
    have hB : Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log (2 * u + 2) := by
      calc Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log |τ| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = Real.log |τ| := Real.rpow_one _
        _ ≤ Real.log (2 * u + 2) := Real.log_le_log (by linarith) (by linarith)
    have hB0 : 0 ≤ Real.log |τ| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hP0 : (0 : ℝ) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) := by linarith
    calc ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ 76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := hF'
      _ ≤ 76.2 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB hB0
          exact mul_nonneg (by norm_num) hP0
      _ ≤ 82 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          exact mul_le_mul_of_nonneg_right (by norm_num) hP0
  · -- `σ > 1`: ZetaRight.
    have hR := hZR σ τ hσ1.le (by linarith)
    have hl : Real.log (|τ| + 2) ≤ Real.log (2 * u + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    calc ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 5 * Real.log (|τ| + 2) := hR
      _ ≤ 82 * 1 * Real.log (2 * u + 2) := by nlinarith
      _ ≤ 82 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          exact mul_le_mul_of_nonneg_left hpow1 (by norm_num)

/-- `ArcsZSRoute.ZetaContour` holds. -/
theorem zetaContour : ZetaContour :=
  fun hF hZR η u σ τ h1 h2 h3 h4 h5 => contour hF hZR η u σ τ h1 h2 h3 h4 h5

end ZsContour695
end


-- 原模块 Dual689
section
open scoped ComplexConjugate
open Finset

namespace DualProof689

lemma norm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma power_pair (k : ℕ) (hk : 1 ≤ k) (u v : ℝ) :
    (k : ℂ) ^ (((u - v : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) ^ ((u : ℂ) * Complex.I) *
        conj ((k : ℂ) ^ ((v : ℂ) * Complex.I)) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have harg : (k : ℂ).arg ≠ Real.pi := by
    have h : (k : ℂ).arg = 0 := by
      simp
    rw [h]
    exact ne_of_lt Real.pi_pos
  have hc : (k : ℂ) ^ (-((v : ℂ) * Complex.I)) =
      conj ((k : ℂ) ^ ((v : ℂ) * Complex.I)) := by
    simpa using Complex.cpow_conj (k : ℂ) ((v : ℂ) * Complex.I) harg
  rw [← hc, ← Complex.cpow_add _ _ hk0]
  congr 1
  push_cast
  ring

lemma gram_expand {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (c : α → ℂ) :
    ∑ k ∈ K, ‖∑ i ∈ I, c i * a i k‖ ^ 2 =
      (∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k))).re := by
  have h : (∑ k ∈ K, (∑ i ∈ I, c i * a i k) *
      conj (∑ j ∈ I, c j * a j k)) =
      ∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k)) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have h' := congrArg Complex.re h
  simpa only [Complex.re_sum, ← norm_sq_re] using h'

lemma gram_norm_symm {α β : Type*} (K : Finset β) (a : α → β → ℂ) (i j : α) :
    ‖∑ k ∈ K, a i k * conj (a j k)‖ =
      ‖∑ k ∈ K, a j k * conj (a i k)‖ := by
  have h : (∑ k ∈ K, a i k * conj (a j k)) =
      conj (∑ k ∈ K, a j k * conj (a i k)) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h, Complex.norm_conj]

lemma schur {α : Type*} (I : Finset α) (g : α → α → ℝ) (x : α → ℝ) (M : ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (hsym : ∀ i j, g i j = g j i)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, g i j ≤ M) :
    ∑ i ∈ I, ∑ j ∈ I, x i * x j * g i j ≤ M * ∑ i ∈ I, (x i) ^ 2 := by
  have hpoint : (∑ i ∈ I, ∑ j ∈ I, x i * x j * g i j) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((x i)^2 * g i j + (x j)^2 * g i j) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_nonneg (sq_nonneg (x i - x j)) (hg i j)
    nlinarith
  have hswap : (∑ i ∈ I, ∑ j ∈ I, (x j)^2 * g i j) =
      ∑ i ∈ I, ∑ j ∈ I, (x i)^2 * g i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hcollapse : (∑ i ∈ I, ∑ j ∈ I,
      ((x i)^2 * g i j + (x j)^2 * g i j) / 2) =
      ∑ i ∈ I, (x i)^2 * (∑ j ∈ I, g i j) := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [← Finset.mul_sum]
    ring
  calc
    _ ≤ ∑ i ∈ I, (x i)^2 * (∑ j ∈ I, g i j) := hpoint.trans_eq hcollapse
    _ ≤ ∑ i ∈ I, (x i)^2 * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma adjoint_bound {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (c : α → ℂ) (M : ℝ)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, a i k * conj (a j k)‖ ≤ M) :
    ∑ k ∈ K, ‖∑ i ∈ I, c i * a i k‖ ^ 2 ≤ M * ∑ i ∈ I, ‖c i‖ ^ 2 := by
  calc
    _ = (∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k))).re := gram_expand I K a c
    _ ≤ ∑ i ∈ I, ∑ j ∈ I,
        ‖c i‖ * ‖c j‖ * ‖∑ k ∈ K, a i k * conj (a j k)‖ := by
      simp only [Complex.re_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa only [norm_mul, Complex.norm_conj] using
        Complex.re_le_norm (c i * conj (c j) * (∑ k ∈ K, a i k * conj (a j k)))
    _ ≤ _ := schur I (fun i j => ‖∑ k ∈ K, a i k * conj (a j k)‖)
      (fun i => ‖c i‖) M (fun _ _ => norm_nonneg _) (gram_norm_symm K a) hrow

lemma finite_dual {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (b : β → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, a i k * conj (a j k)‖ ≤ M) :
    ∑ i ∈ I, ‖∑ k ∈ K, b k * a i k‖ ^ 2 ≤ M * ∑ k ∈ K, ‖b k‖ ^ 2 := by
  let A : α → ℂ := fun i => ∑ k ∈ K, b k * a i k
  let c : β → ℂ := fun k => ∑ i ∈ I, conj (A i) * a i k
  let S : ℝ := ∑ i ∈ I, ‖A i‖ ^ 2
  let B : ℝ := ∑ k ∈ K, ‖b k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hid : (∑ k ∈ K, b k * c k) = ∑ i ∈ I, A i * conj (A i) := by
    dsimp [c]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [A]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hreal : S = (∑ k ∈ K, b k * c k).re := by
    rw [hid, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => norm_sq_re (A i))
  have hle : S ≤ ∑ k ∈ K, ‖b k‖ * ‖c k‖ := by
    rw [hreal]
    calc
      _ ≤ ‖∑ k ∈ K, b k * c k‖ := Complex.re_le_norm _
      _ ≤ ∑ k ∈ K, ‖b k * c k‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  have hT : 0 ≤ ∑ k ∈ K, ‖b k‖ * ‖c k‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq : S^2 ≤ B * (∑ k ∈ K, ‖c k‖^2) := by
    calc
      _ ≤ (∑ k ∈ K, ‖b k‖ * ‖c k‖)^2 := by nlinarith
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq K (fun k => ‖b k‖) (fun k => ‖c k‖)
  have hc : (∑ k ∈ K, ‖c k‖^2) ≤ M * S := by
    simpa only [c, S, Complex.norm_conj] using
      adjoint_bound I K a (fun i => conj (A i)) M hrow
  have hsq2 : S^2 ≤ B * (M * S) :=
    hsq.trans (mul_le_mul_of_nonneg_left hc hB)
  change S ≤ M * B
  by_cases hzero : S = 0
  · rw [hzero]
    exact mul_nonneg hM hB
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    nlinarith

/-- The frozen Dual statement at the paper line 1119, without any input node. -/
theorem dual : ArcsZSPlan.Dual := by
  intro I t K b M hK hM hrow
  apply finite_dual I K (fun i k => (k : ℂ) ^ ((t i : ℂ) * Complex.I)) b M hM
  intro i hi
  convert hrow i hi using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact (power_pair k (hK k hk) (t i) (t j)).symm

end DualProof689
end


-- 原模块 ExactSmoothed697
section
open MeasureTheory Complex Filter Set
open scoped Topology

namespace Exact697
open ArcsZSRoute

lemma wt_cont {h x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x : ℝ => (wt h x : ℂ)) x := by
  have hc : Continuous (fun x : ℝ =>
      (((max (1 + h - x) 0 - max (1 - x) 0) / h : ℝ) : ℂ)) := by
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  simp [wt, hz]

set_option maxHeartbeats 800000 in
lemma ker_cont {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    Continuous (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  have hlin : Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) := by fun_prop
  have hb : ((1 + h : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + h ≠ 0 by linarith)
  have hnum : Continuous (fun t : ℝ =>
      ((1 + h : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) - 1) :=
    ((hlin.add continuous_const).const_cpow (Or.inl hb)).sub continuous_const
  have hden : Continuous (fun t : ℝ =>
      (h : ℂ) * ((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1)) :=
    (continuous_const.mul hlin).mul (hlin.add continuous_const)
  refine hnum.div hden ?_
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
  convert hd h a t hh hh1 ha ha2 using 1 <;> simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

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

lemma phase_scale {n y : ℝ} (hn : 0 < n) (hy : 0 < y) (u : ℝ) (s : ℂ) :
    (n : ℂ) ^ ((u : ℂ) * I) * ((n / y : ℝ) : ℂ) ^ (-s) =
      (1 / (n : ℂ) ^ (s - (u : ℂ) * I)) * (y : ℂ) ^ s := by
  rw [cpow_scale hn hy, Complex.cpow_sub _ _ (by exact_mod_cast hn.ne')]
  field_simp

lemma phase_norm {n : ℝ} (hn : 0 < n) (u : ℝ) :
    ‖(n : ℂ) ^ ((u : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hn]
  simp

noncomputable def term (h a y u x t : ℝ) : ℂ :=
  (1 / (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I - (u : ℂ) * I)) *
    (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) *
      ker h ((a : ℂ) + (t : ℂ) * I)

lemma term_norm {h a y u x t : ℝ} (hy : 0 < y) (hx : 0 < x) :
    ‖term h a y u x t‖ = (1 / x ^ a * y ^ a) *
      ‖ker h ((a : ℂ) + (t : ℂ) * I)‖ := by
  unfold term
  rw [norm_mul, norm_mul, norm_div, norm_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

lemma term_cont {h a y u x : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hy : 0 < y) (hx : 0 < x) : Continuous (term h a y u x) := by
  unfold term
  apply Continuous.mul _ (ker_cont hh ha)
  apply Continuous.mul
  · apply Continuous.div continuous_const
    · apply Continuous.const_cpow (by fun_prop)
      exact Or.inl (by exact_mod_cast hx.ne')
    · intro t
      exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hx.ne'))
  · apply Continuous.const_cpow (by fun_prop)
    exact Or.inl (by exact_mod_cast hy.ne')

lemma term_int (hd : KernelDom) {h a y u x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2)
    (hy : 0 < y) (hx : 0 < x) : Integrable (term h a y u x) := by
  apply ((ker_int hd hh hh1 ha ha2).norm.const_mul (1 / x ^ a * y ^ a)).mono'
    (term_cont hh (by linarith) hy hx).aestronglyMeasurable
  filter_upwards [] with t
  exact (term_norm hy hx).le

lemma term_norm_integral {h a y u x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    (∫ t : ℝ, ‖term h a y u x t‖) = (1 / x ^ a * y ^ a) *
      ∫ t : ℝ, ‖ker h ((a : ℂ) + (t : ℂ) * I)‖ := by
  simp_rw [term_norm hy hx]
  exact integral_const_mul _ _

lemma term_summable_integrals {h a y u : ℝ} (ha : 1 < a) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖term h a y u (n + 1) t‖) := by
  have hp : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ a) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^a) 1).2
      (Real.summable_one_div_nat_rpow.mpr ha)
    simpa using this
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := by intro n; positivity
  simp_rw [term_norm_integral hy (hn _)]
  exact (hp.mul_right (y ^ a)).mul_right _

lemma term_tsum {h a y u t : ℝ} (ha : 1 < a) :
    (∑' n : ℕ, term h a y u (n + 1) t) =
      F h y u ((a : ℂ) + (t : ℂ) * I) := by
  unfold term F
  rw [tsum_mul_right, tsum_mul_right]
  congr 2
  symm
  convert zeta_eq_tsum_one_div_nat_add_one_cpow (s :=
    (a : ℂ) + (t : ℂ) * I - (u : ℂ) * I) (by simpa using ha) using 1 <;> simp

lemma single_inversion (hm : MellinW) (hd : KernelDom) {h a y u x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2)
    (hy : 0 < y) (hx : 0 < x) :
    (x : ℂ) ^ ((u : ℂ) * I) * (wt h (x / y) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, term h a y u x t := by
  rw [wt_inversion hm hd hh hh1 ha ha2 (div_pos hx hy)]
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp [term]
  rw [← mul_assoc, phase_scale hx hy u]

lemma wt_vanish {h x : ℝ} (hh : 0 < h) (hx : 1 + h ≤ x) : wt h x = 0 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  simp [wt, hx0, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hx1)]

lemma smo_eq_tsum {h y u : ℝ} (hh : 0 < h) (hy : 0 < y) :
    smo h y u = ∑' n : ℕ, ((n + 1 : ℝ) : ℂ) ^ ((u : ℂ) * I) *
      (wt h ((n + 1 : ℝ) / y) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range ⌊(1 + h) * y⌋₊)]
  · unfold smo
    symm
    convert Finset.sum_Ico_add' (fun n : ℕ => (n : ℂ) ^ ((u : ℂ) * I) *
      (wt h ((n : ℝ) / y) : ℂ)) 0 ⌊(1 + h) * y⌋₊ 1 using 1 <;>
      simp [Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]
  · intro n hn
    have hfloor : ⌊(1 + h) * y⌋₊ < n + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hb : (1 + h) * y < (n + 1 : ℝ) := by
      exact_mod_cast (Nat.floor_lt (show 0 ≤ (1 + h) * y by positivity)).1 hfloor
    have hz : wt h ((n + 1 : ℝ) / y) = 0 :=
      wt_vanish hh ((le_div_iff₀ hy).mpr hb.le)
    simp [hz]

theorem main (hm : MellinW) (hd : KernelDom) : ExactSmoothed := by
  intro a h y u ha ha2 hh hh1 hy
  have ha34 : (3 : ℝ)/4 ≤ a := by linarith
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := by intro n; positivity
  rw [smo_eq_tsum hh hy]
  simp_rw [single_inversion hm hd hh hh1 ha34 ha2 hy (hn _)]
  rw [tsum_mul_left]
  congr 1
  rw [integral_tsum_of_summable_integral_norm
    (fun n => term_int hd hh hh1 ha34 ha2 hy (hn n))
    (term_summable_integrals ha hy)]
  apply integral_congr_ae
  filter_upwards [] with t
  exact term_tsum ha

end Exact697
end


-- 原模块 FordAbsDefs
section
/-!
# Ford's bound in both half-planes (ZetaSum; the paper lines 1096-1097)

The stage goal: "Ford's theorem is stated for t ≥ 3 in the upper half-plane; use the conjugate symmetry of zeta
for the lower." `FordAbs` is that step. `FordUniform` is the form used on the contour of the Perron route
(Re s ≥ 1 - δ₁): the exponent `4.45 (1-σ)^{3/2}` is replaced by `4.45 δ₁^{3/2}` and `(log |τ|)^{2/3}` by `log |τ|`.
Both take the named input `FordZeta` as a hypothesis.
-/

namespace ArcsZSF

open Complex

/-- From `FordZeta`: for `3 ≤ |τ|` and `1/2 ≤ σ ≤ 1`, `‖ζ(σ + iτ)‖ ≤ 76.2 |τ|^{4.45 (1-σ)^{3/2}} (log |τ|)^{2/3}`. -/
def FordAbs : Prop :=
  ArcsZS.FordZeta → ∀ σ τ : ℝ, 3 ≤ |τ| → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ)

/-- From `FordZeta`: for `0 ≤ δ₁ ≤ 1/2`, `1 - δ₁ ≤ σ ≤ 1` and `3 ≤ |τ|`,
`‖ζ(σ + iτ)‖ ≤ 76.2 |τ|^{4.45 δ₁^{3/2}} log |τ|`. -/
def FordUniform : Prop :=
  ArcsZS.FordZeta → ∀ δ₁ σ τ : ℝ, 0 ≤ δ₁ → δ₁ ≤ 1 / 2 → 3 ≤ |τ| → 1 - δ₁ ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 76.2 * |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) * Real.log |τ|

end ArcsZSF
end


-- 原模块 FordAbsProof
section
open Complex

namespace P677F

/-- Ford in the lower half-plane, by `riemannZeta_conj`. -/
theorem ford_lower (hF : ArcsZS.FordZeta) (σ τ : ℝ) (hτ : τ ≤ -3) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * (-τ) ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log (-τ) ^ (2 / 3 : ℝ) := by
  have h := hF σ (-τ) (by linarith) h1 h2
  have hc : (σ : ℂ) + (τ : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + ((-τ : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hc, riemannZeta_conj, Complex.norm_conj]
  exact h

/-- Ford for `|τ| ≥ 3` in either half-plane. -/
theorem ford_abs (hF : ArcsZS.FordZeta) (σ τ : ℝ) (hτ : 3 ≤ |τ|) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h] at hτ ⊢
    exact hF σ τ hτ h1 h2
  · rw [abs_of_neg h] at hτ ⊢
    exact ford_lower hF σ τ (by linarith) h1 h2

/-- On `1 - δ₁ ≤ σ ≤ 1` with `0 ≤ δ₁ ≤ 1/2` and `3 ≤ |τ|`: the uniform form used on the contour,
`‖ζ(σ + iτ)‖ ≤ 76.2 |τ|^{4.45 δ₁^{3/2}} log |τ|`. -/
theorem ford_uniform (hF : ArcsZS.FordZeta) (δ₁ σ τ : ℝ) (_hd0 : 0 ≤ δ₁) (hd1 : δ₁ ≤ 1 / 2)
    (hτ : 3 ≤ |τ|) (h1 : 1 - δ₁ ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 76.2 * |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) * Real.log |τ| := by
  have hF' := ford_abs hF σ τ hτ (by linarith) h2
  have hτ1 : (1 : ℝ) ≤ |τ| := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log |τ| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (by have := Real.exp_one_lt_d9; linarith) hτ
  have hexp : 4.45 * (1 - σ) ^ (3 / 2 : ℝ) ≤ 4.45 * δ₁ ^ (3 / 2 : ℝ) := by
    have : (1 - σ) ^ (3 / 2 : ℝ) ≤ δ₁ ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    linarith
  have hA : |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) ≤ |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hτ1 hexp
  have hB : Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log |τ| := by
    calc Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log |τ| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      _ = Real.log |τ| := Real.rpow_one _
  have hA0 : 0 ≤ |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : 0 ≤ Real.log |τ| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖
      ≤ 76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := hF'
    _ ≤ 76.2 * |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) * Real.log |τ| := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB hB0
      positivity

/-- `FordAbs` holds. -/
theorem fordAbs_holds : ArcsZSF.FordAbs := fun hF σ τ hτ h1 h2 => ford_abs hF σ τ hτ h1 h2

/-- `FordUniform` holds. -/
theorem fordUniform_holds : ArcsZSF.FordUniform :=
  fun hF δ₁ σ τ hd0 hd1 hτ h1 h2 => ford_uniform hF δ₁ σ τ hd0 hd1 hτ h1 h2

end P677F
end


-- 原模块 FordOne701
section
/-!
# Proof of `ArcsZSPlan.FordOne` (node n19, stage "Non-vacuity"), unit.

Fresh namespace `ArcsFordOne701`. Imports the frozen `ZsPlan` by name and restates nothing.
`ZetaRight` (constant `5`) is the hypothesis inside the frozen statement itself, so no other node is used.

Arithmetic: with `ℓ = log t`, `3 ≤ t ≤ e^1000` gives `1 ≤ ℓ ≤ 1000` (`e < 3`).
* `log (t + 2) ≤ log (5t/3) = ℓ + log (5/3) ≤ ℓ + 2/3` (as `t + 2 ≤ 5t/3` for `t ≥ 3`, and `log x ≤ x - 1`).
* `ℓ = ℓ^{1/3} ℓ^{2/3} ≤ 10 ℓ^{2/3}` (as `ℓ^{1/3} ≤ 10` iff `ℓ ≤ 1000`), and `1 ≤ ℓ^{2/3}`.
So `5 log (t + 2) ≤ 5ℓ + 10/3 ≤ 50 ℓ^{2/3} + (10/3) ℓ^{2/3} ≤ 76.2 ℓ^{2/3}`.
-/

namespace ArcsFordOne701

open ArcsMV ArcsZS ArcsZSPlan

/-- `log (t + 2) ≤ log t + 2/3` for `t ≥ 3`. -/
theorem log_add_two_le (t : ℝ) (ht : 3 ≤ t) : Real.log (t + 2) ≤ Real.log t + 2 / 3 := by
  have ht0 : 0 < t := by linarith
  have h53 : Real.log (5 / 3 : ℝ) ≤ 2 / 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 3 by norm_num)
    linarith
  have hle : t + 2 ≤ t * (5 / 3) := by linarith
  have h1 : Real.log (t + 2) ≤ Real.log (t * (5 / 3)) :=
    Real.log_le_log (by linarith) hle
  rw [Real.log_mul (ne_of_gt ht0) (by norm_num)] at h1
  linarith

/-- `ℓ ≤ 10 ℓ^{2/3}` for `0 ≤ ℓ ≤ 1000`. -/
theorem le_ten_rpow (l : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ 1000) : l ≤ 10 * l ^ (2 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hl0 with h | hpos
  · subst h
    simp
  · have hsplit : l = l ^ (1 / 3 : ℝ) * l ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    have hcube : (l ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = l := by
      have := Real.rpow_inv_natCast_pow (x := l) (n := 3) hl0 (by norm_num)
      simpa [one_div] using this
    have hcbrt : l ^ (1 / 3 : ℝ) ≤ 10 := by
      by_contra hcon'
      have hcon : 10 < l ^ (1 / 3 : ℝ) := not_le.mp hcon'
      have h10 : (10 : ℝ) ^ (3 : ℕ) < (l ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
      rw [hcube] at h10
      norm_num at h10
      linarith
    have hnn : 0 ≤ l ^ (2 / 3 : ℝ) := Real.rpow_nonneg hl0 _
    calc l = l ^ (1 / 3 : ℝ) * l ^ (2 / 3 : ℝ) := hsplit
      _ ≤ 10 * l ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hcbrt hnn

/-- The real inequality: `5 log (t + 2) ≤ 76.2 (log t)^{2/3}` for `3 ≤ t ≤ e^1000`. -/
theorem key (t : ℝ) (ht : 3 ≤ t) (hte : t ≤ Real.exp 1000) :
    5 * Real.log (t + 2) ≤ 76.2 * Real.log t ^ (2 / 3 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hl1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]
    linarith [Real.exp_one_lt_three]
  have hl1000 : Real.log t ≤ 1000 := by
    calc Real.log t ≤ Real.log (Real.exp 1000) := Real.log_le_log ht0 hte
      _ = 1000 := Real.log_exp 1000
  have hA := log_add_two_le t ht
  have hB := le_ten_rpow (Real.log t) (by linarith) hl1000
  have hC : 1 ≤ Real.log t ^ (2 / 3 : ℝ) := Real.one_le_rpow hl1 (by norm_num)
  have h762 : (76.2 : ℝ) = 381 / 5 := by norm_num
  rw [h762]
  nlinarith

theorem main : ArcsZSPlan.FordOne := by
  intro hZR t ht hte
  have hz := hZR 1 t le_rfl (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (by linarith)] at hz
  rw [sub_self, Real.zero_rpow (by norm_num), mul_zero, Real.rpow_zero, mul_one]
  exact le_trans hz (key t ht hte)

end ArcsFordOne701
end


-- 原模块 HorizBound703
section
namespace HorizBound703
open Complex ArcsZSRoute

theorem main (hK : KernelDom) : HorizBound := by
  intro s1 al h y u T B hs1 hsa hal hh hh1 hy hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s1 le_rfl hsa).1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hden : 0 ≤ 16 / (h * (1 + T ^ 2)) := by positivity
  have hpoint : ∀ (t : ℝ), t ^ 2 = T ^ 2 →
      (∀ x, s1 ≤ x → x ≤ al →
        ‖riemannZeta ((x : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ B) →
      ∀ x ∈ Set.uIoc s1 al,
        ‖F h y u ((x : ℂ) + (t : ℂ) * I)‖ ≤
          B * y ^ al * (16 / (h * (1 + T ^ 2))) := by
    intro t ht hBt x hx
    rw [Set.uIoc_of_le hsa] at hx
    have hb := BoundsTools703.norm_F_le hK hh hh1 (hs1.trans hx.1.le)
      (hx.2.trans hal) hy0 (hBt x hx.1.le hx.2)
    rw [ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hx.2) hB0) hden)
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint (-T) (by ring) (fun x hx hxa => (hB x hx hxa).1))
  have hp := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint T rfl (fun x hx hxa => (hB x hx hxa).2))
  rw [abs_of_nonneg (sub_nonneg.mpr hsa)] at hm hp
  unfold horiz
  calc
    _ ≤ ‖∫ x in s1..al, F h y u ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ x in s1..al, F h y u ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) +
        (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) := add_le_add hm hp
    _ = 32 * (al - s1) * B * y ^ al / (h * (1 + T ^ 2)) := by ring

end HorizBound703
end


-- 原模块 KernelDom698
section
namespace KernelDom698
open Complex ArcsZSRoute

lemma norm_sq_line (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

lemma norm_sq_shift (σ t : ℝ) :
    ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

lemma denominator (σ t : ℝ) (hσ : 3 / 4 ≤ σ) :
    (9 / 16 : ℝ) * (1 + t ^ 2) ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
  have hsq := norm_sq_line σ t
  have hsq' := norm_sq_shift σ t
  have hnorm : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤
      ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
    nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * I),
      norm_nonneg (((σ : ℂ) + (t : ℂ) * I) + 1)]
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (norm_nonneg ((σ : ℂ) + (t : ℂ) * I))
  have hσsq : (9 / 16 : ℝ) ≤ σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg t]

lemma numerator (h σ t : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hσ : σ ≤ 2) :
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤ 9 := by
  have hp : 0 < 1 + h := by linarith
  have hb : 1 ≤ 1 + h := by linarith
  have hexp : σ + 1 ≤ (3 : ℝ) := by linarith
  have hpow : (1 + h) ^ (σ + 1) ≤ 8 := by
    calc
      (1 + h) ^ (σ + 1) ≤ (1 + h) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb hexp
      _ = (1 + h) ^ (3 : ℕ) := Real.rpow_natCast _ _
      _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hp.le (by linarith) _
      _ = 8 := by norm_num
  calc
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤
        ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = (1 + h) ^ (σ + 1) + 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
      simp
    _ ≤ 9 := by linarith

 theorem main : ArcsZSRoute.KernelDom := by
  intro h σ t hh hh1 hσ hσ2
  have hd := denominator σ t hσ
  have hn := numerator h σ t hh hh1 hσ2
  have hbase : 0 < 1 + t ^ 2 := by positivity
  have hden : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ *
      ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by linarith
  have hdenh : 0 < h * (‖(σ : ℂ) + (t : ℂ) * I‖ *
      ‖((σ : ℂ) + (t : ℂ) * I) + 1‖) := mul_pos hh hden
  rw [ker, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh, mul_assoc]
  apply (div_le_iff₀ hdenh).2
  apply le_trans hn
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hh hbase)).2
  nlinarith [mul_le_mul_of_nonneg_left hd hh.le]

end KernelDom698
end


-- 原模块 LargeU695
section
/-!
# LargeU (n46) from the eight route statements (the paper lines 1093-1098), for the gate

`largeU_of : SmoothErr → ExactSmoothed → Truncation → Shift → LeftBound → HorizBound → ZetaContour → Params → LargeU`,
hypotheses in the order of `pg lean n46 --uses n33 --uses n37 --uses n39 --uses n40 --uses n41 --uses n42 --uses n43
--uses n44`. The proof is the `ArcsZSRouteRoot.largeU_of` (RouteRoot.lean, sha256 ab00678acaab2063...,
evidence on n46), unchanged except for the module and namespace (fresh).
-/

namespace ZsLargeU695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex

theorem largeU_of (h1 : SmoothErr) (h2 : ExactSmoothed) (h3 : Truncation) (h4 : Shift)
    (h5 : LeftBound) (h6 : HorizBound) (h7 : ZetaContour) (h8 : Params) : LargeU := by
  intro hF hZR δ C0 hδ hC0
  obtain ⟨hη0, hη1, C, x0, hP⟩ := h8 δ C0 hδ hC0
  refine ⟨C, x0, ?_⟩
  intro x hx N u y hN hu1 hu2 hy1 hy2
  obtain ⟨_hN1, hh0, hh1, hT0, hTu, hE⟩ := hP x hx N u y hN hu1 hu2 hy1 hy2
  unfold err at hE
  generalize eta δ C0 = η at *
  generalize hp η N = h at *
  generalize Tp η N = T at *
  have hy0 : (0 : ℝ) < y := by linarith
  have hα1 : (1 : ℝ) < 1 + η / 4 := by linarith
  have hα2 : 1 + η / 4 ≤ (2 : ℝ) := by linarith
  have hσ0 : (0 : ℝ) < 1 - η := by linarith
  have hσα : 1 - η ≤ 1 + η / 4 := by linarith
  have hσ34 : (3 : ℝ) / 4 ≤ 1 - η := by linarith
  have hσ2 : 1 - η ≤ (2 : ℝ) := by linarith
  have hTu' : T < u := by linarith
  have hZ := h7 hF hZR
  have hleft : ∀ t : ℝ, -T ≤ t → t ≤ T →
      ‖riemannZeta (((1 - η : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro t ht1 ht2
    apply hZ η u (1 - η) (t - u) hη0.le (by linarith) le_rfl
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hhor : ∀ x : ℝ, 1 - η ≤ x → x ≤ 1 + η / 4 →
      ‖riemannZeta ((x : ℂ) + ((-T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u ∧
        ‖riemannZeta ((x : ℂ) + ((T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro x hx1 _hx2
    constructor
    · apply hZ η u x (-T - u) hη0.le (by linarith) hx1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · apply hZ η u x (T - u) hη0.le (by linarith) hx1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have e1 := h1 h y u hh0 hy0
  have e2 := h2 (1 + η / 4) h y u hα1 hα2 hh0 hh1 hy0
  have e3 := h3 (1 + η / 4) h y u T hα1 hα2 hh0 hh1 hy0 hT0
  have e4 := h4 (1 - η) (1 + η / 4) h y u T hσ0 hσα hh0 hy0 hT0 hTu'
  have e5 := h5 (1 - η) h y u T (zbd η u) hσ34 hσ2 hh0 hh1 hy0 hT0.le hleft
  have e6 := h6 (1 - η) (1 + η / 4) h y u T (zbd η u) hσ34 hσα hα2 hh0 hh1 hy1 hhor
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key : pre y u = (pre y u - smo h y u) +
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T) := by
    rw [← e4, ← e2]; ring
  have hCc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ ≤
      1 / (2 * Real.pi) * (16 * Real.pi * zbd η u * y ^ (1 - η) / h +
        32 * (1 + η / 4 - (1 - η)) * zbd η u * y ^ (1 + η / 4) / (h * (1 + T ^ 2))) := by
    rw [norm_mul, hc]
    gcongr
    calc ‖vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T‖
        ≤ ‖vert (1 - η) h y u T‖ + ‖I * horiz (1 - η) (1 + η / 4) h y u T‖ := norm_add_le _ _
      _ = ‖vert (1 - η) h y u T‖ + ‖horiz (1 - η) (1 + η / 4) h y u T‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ _ := add_le_add e5 e6
  have htri : ‖pre y u‖ ≤ ‖pre y u - smo h y u‖ +
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T‖ +
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ := by
    calc ‖pre y u‖ = ‖(pre y u - smo h y u) +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ := congrArg _ key
      _ ≤ _ := norm_add₃_le
  linarith [htri, e1, e3, hCc, hE]

end ZsLargeU695
end


-- 原模块 LeftBound703
section
namespace LeftBound703
open Complex ArcsZSRoute MeasureTheory

theorem main (hK : KernelDom) : LeftBound := by
  intro σ h y u T B hσ hσ2 hh hh1 hy hT hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by linarith) hT)
  let A : ℝ := 16 * B * y ^ σ / h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : Continuous (fun t : ℝ => A * (1 / (1 + t ^ 2))) := by
    apply Continuous.mul continuous_const
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by change 1 + t ^ 2 ≠ 0; positivity)
  have hpoint : ∀ t ∈ Set.Ioc (-T) T,
      ‖F h y u ((σ : ℂ) + (t : ℂ) * I)‖ ≤ A * (1 / (1 + t ^ 2)) := by
    intro t ht
    have hb := BoundsTools703.norm_F_le hK hh hh1 hσ hσ2 hy
      (hB t ht.1.le ht.2)
    convert hb using 1
    dsimp [A]
    field_simp
  have hatan : Real.arctan T - Real.arctan (-T) ≤ Real.pi := by
    have hp := Real.arctan_lt_pi_div_two T
    have hm := Real.neg_pi_div_two_lt_arctan (-T)
    linarith
  unfold vert
  calc
    _ ≤ ∫ t in -T..T, A * (1 / (1 + t ^ 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall hpoint) (hc.intervalIntegrable _ _)
    _ = A * (Real.arctan T - Real.arctan (-T)) := by
      rw [intervalIntegral.integral_const_mul, integral_one_div_one_add_sq]
    _ ≤ A * Real.pi := mul_le_mul_of_nonneg_left hatan hA
    _ = 16 * Real.pi * B * y ^ σ / h := by dsimp [A]; ring

end LeftBound703
end


-- 原模块 MellinW698
section
namespace MellinW698
open Complex ArcsZSRoute Set

noncomputable def triangle (x : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => 1 - (t : ℂ)) x

lemma triangle_transform (s : ℂ) (hs : 0 < s.re) :
    HasMellin triangle s (1 / s - 1 / (s + 1)) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (by linarith : 0 < s.re + 1))
  have h := hasMellin_sub h0.1 h1.1
  rw [h0.2, h1.2] at h
  simpa only [triangle, cpow_one, ← indicator_sub] using! h

lemma triangle_scale (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => triangle (a⁻¹ * x)) s
      ((a : ℂ) ^ s * (1 / s - 1 / (s + 1))) := by
  have ht := triangle_transform s hs
  refine ⟨(MellinConvergent.comp_mul_left (inv_pos.mpr ha)).2 ht.1, ?_⟩
  rw [mellin_comp_mul_left triangle s (inv_pos.mpr ha), ht.2]
  simp only [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
    Complex.cpow_neg, inv_inv, smul_eq_mul]

lemma triangle_value (x : ℝ) :
    triangle x = if 0 < x then (max (1 - x) 0 : ℝ) else 0 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · simp [triangle, mem_Ioc, hx, hx1, max_eq_left (by linarith : 0 ≤ 1 - x)]
    · have : 1 - x ≤ 0 := by linarith
      simp [triangle, mem_Ioc, hx, hx1, max_eq_right this]
  · simp [triangle, mem_Ioc, hx]

lemma triangle_scaled_value (a x : ℝ) (ha : 0 < a) :
    (a : ℂ) * triangle (a⁻¹ * x) =
      if 0 < x then (max (a - x) 0 : ℝ) else 0 := by
  rw [triangle_value]
  have hpos : 0 < a⁻¹ * x ↔ 0 < x := mul_pos_iff_of_pos_left (inv_pos.mpr ha)
  simp only [hpos]
  split_ifs with hx
  · rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    congr 1
    field_simp
  · simp

lemma cutoff_decomposition (h : ℝ) (hh : 0 < h) :
    (fun x : ℝ => (wt h x : ℂ)) =
      (fun x : ℝ => (h : ℂ)⁻¹ *
        (((1 + h : ℝ) : ℂ) * triangle ((1 + h)⁻¹ * x) - triangle x)) := by
  funext x
  rw [triangle_scaled_value (1 + h) x (by linarith), triangle_value]
  unfold wt
  split_ifs with hx
  · push_cast
    ring
  · simp

 theorem main : ArcsZSRoute.MellinW := by
  intro h s hh hs
  have ha : 0 < 1 + h := by linarith
  have ht := triangle_transform s hs
  have ht' := triangle_scale (1 + h) ha s hs
  have hm := hasMellin_const_smul ht'.1 (((1 + h : ℝ) : ℂ))
  rw [ht'.2] at hm
  have hd := hasMellin_sub hm.1 ht.1
  rw [hm.2, ht.2] at hd
  have hf := hasMellin_const_smul hd.1 ((h : ℂ)⁻¹)
  rw [hd.2] at hf
  simp only [smul_eq_mul] at hf
  rw [← cutoff_decomposition h hh] at hf
  convert hf using 1
  have hz : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hz1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hac : ((1 + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold ker
  rw [Complex.cpow_add s 1 hac, Complex.cpow_one]
  field_simp
  ring

end MellinW698
end


-- 原模块 NonVacS2F704
section
/-!
# NonVacS2 (node n22; the paper lines 1100-1107, 1117-1121), from Mathlib's Chebyshev bounds

Witnesses: `cz = 1/2`, `As = 1`, `B = 1`, `ϑ = 1/2`, `Cb = 0`, `Cflat = 48`, `cX = 1`
(`6 (2·1 + 2) / (1/2) = 48`).

For `x1` take `s ≥ max 1000 x1`, `L = exp s`, `x = exp L`, `X = x`, `u = 0`, `v ≡ 1`,
`S = {0}` with witness `t = 0`, `τ ≡ 0`, `Q = ⌈exp (48 s) / 2⌉₊`, and `P = m` where `m ∈ [Q, 128 Q]`
is a dyadic block `(m, 2m]` with `θ(2m) - θ(m) > m/2`, found by pigeonhole over the eight blocks
`(2^i Q, 2^{i+1} Q]`, `i < 8` (`goodBlockF704`). `Pset` is the set of primes in `(m, 2m]`; they lie
in `[m, 2m)` because `2m` is even and `m ≥ 2`. Then `log (2m) ≤ 49 s`, so `#Pset > m / (98 s) > m / L`,
i.e. `|Ps(0)| = #Pset / m > L^{-1}`, and `log P ≤ 49 s ≤ exp (s/2) = L^{1/2}`.

`N' = x^{1/6} ≥ 1` and `β` is the indicator of `k0 = ⌊N'⌋₊ + 1 ∈ (N', 2N']`, so `k0 ≤ ⌊2N'⌋₊`,
`dpoly ⌊2N'⌋₊ β 0 = 1` and the left side of `S2Body`'s conclusion is `‖N'^{-1}‖² > 0`.

Only Mathlib inputs about primes: `Chebyshev.theta_ge` (lower bound at `256 Q`) and
`Chebyshev.theta_le_log4_mul_x` (upper bound at `Q`).
-/

namespace NVS2F704

open Finset

/-- `θ` at a natural number is the filtered sum over primes in `(0, n]`. -/
theorem thetaNatF704 (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ Finset.Ioc 0 n with p.Prime, Real.log p := by
  rw [Chebyshev.theta, Nat.floor_natCast]

/-- One dyadic block: `θ(2m) - θ(m) = ∑_{m < p ≤ 2m, p prime} log p`. -/
theorem thetaBlockF704 (m : ℕ) :
    Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p := by
  rw [thetaNatF704, thetaNatF704, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive (fun p => if p.Prime then Real.log (p : ℝ) else 0)
      (Nat.zero_le m) (by omega : m ≤ 2 * m)]
  ring

/-- Each prime of the block `(m, 2m]` contributes at most `log (2m)`. -/
theorem sumLogBlockF704 (m : ℕ) :
    ∑ p ∈ Finset.Ioc m (2 * m) with p.Prime, Real.log p ≤
      ((Finset.Ioc m (2 * m)).filter Nat.Prime).card * Real.log (2 * (m : ℝ)) := by
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  apply Real.log_le_log
  · exact_mod_cast hp.2.pos
  · have h : p ≤ 2 * m := hp.1.2
    exact_mod_cast h

/-- `log y ≤ 4 y^{1/4}`, written with square roots. -/
theorem logFourthRootF704 {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  have h1 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h2 : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr h1
  have e1 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  have e2 : Real.log (Real.sqrt (Real.sqrt y)) = Real.log (Real.sqrt y) / 2 :=
    Real.log_sqrt h1.le
  have h3 := Real.log_le_sub_one_of_pos h2
  linarith

/-- The error terms of `Chebyshev.theta_ge` are below `0.18 y` once `y ≥ 50^4`. -/
theorem chebErrF704 {y : ℝ} (hy : 6250000 ≤ y) :
    Real.log (y + 1) + 2 * Real.sqrt y * Real.log y < 18 / 100 * y := by
  have hy0 : 0 < y := by linarith
  have hr0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hlog : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := logFourthRootF704 hy0
  set r := Real.sqrt y with hr
  set w := Real.sqrt r with hw
  have hrw : r = w ^ 2 := (Real.sq_sqrt hr0).symm
  have hyr : y = r ^ 2 := (Real.sq_sqrt hy0.le).symm
  have hr2500 : 2500 ≤ r := by
    have h : Real.sqrt (2500 ^ 2) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hw50 : 50 ≤ w := by
    have h : Real.sqrt (50 ^ 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (y + 1) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hprod : r * Real.log y ≤ r * (4 * w) := mul_le_mul_of_nonneg_left hlog hr0
  have hrw3 : r * w = w ^ 3 := by rw [hrw]; ring
  have hy4 : y = w ^ 4 := by rw [hyr, hrw]; ring
  have hw0 : 0 ≤ w := by linarith
  have hw3 : 2500 * w ≤ w ^ 3 := by
    have h : 0 ≤ w * (w - 50) * (w + 50) :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (by linarith)
    nlinarith
  have hw4 : 50 * w ^ 3 ≤ w ^ 4 := by
    have h : 0 ≤ w ^ 3 * (w - 50) := mul_nonneg (pow_nonneg hw0 3) (by linarith)
    nlinarith
  nlinarith

/-- Pigeonhole over the eight dyadic blocks `(2^i Q, 2^{i+1} Q]`, `i < 8`: one block carries
`θ`-mass more than half its left end point. -/
theorem goodBlockF704 (Q : ℕ) (hQ : 24415 ≤ Q) :
    ∃ m : ℕ, Q ≤ m ∧ m ≤ 128 * Q ∧
      (m : ℝ) / 2 < Chebyshev.theta ((2 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := by
  by_contra H
  simp only [not_exists, not_and, not_lt] at H
  have h0 := H Q le_rfl (by omega)
  have h1 := H (2 * Q) (by omega) (by omega)
  have h2 := H (4 * Q) (by omega) (by omega)
  have h3 := H (8 * Q) (by omega) (by omega)
  have h4 := H (16 * Q) (by omega) (by omega)
  have h5 := H (32 * Q) (by omega) (by omega)
  have h6 := H (64 * Q) (by omega) (by omega)
  have h7 := H (128 * Q) (by omega) (by omega)
  rw [show 2 * (2 * Q) = 4 * Q by ring] at h1
  rw [show 2 * (4 * Q) = 8 * Q by ring] at h2
  rw [show 2 * (8 * Q) = 16 * Q by ring] at h3
  rw [show 2 * (16 * Q) = 32 * Q by ring] at h4
  rw [show 2 * (32 * Q) = 64 * Q by ring] at h5
  rw [show 2 * (64 * Q) = 128 * Q by ring] at h6
  rw [show 2 * (128 * Q) = 256 * Q by ring] at h7
  have hlow := Chebyshev.theta_ge (256 * Q)
  have hup := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) Q)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hQr : (24415 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hy : (6250000 : ℝ) ≤ ((256 * Q : ℕ) : ℝ) := by push_cast; linarith
  have herr := chebErrF704 hy
  have hl2 := Real.log_two_gt_d9
  have hQl : (Q : ℝ) * 0.6931471803 < (Q : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left hl2 (by linarith)
  rw [hlog4] at hup
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 hlow herr
  nlinarith

/-- The Dirichlet polynomial of the indicator of `k0` at `t = 0` is `1`, when `1 ≤ k0 ≤ N`. -/
theorem dpolyIndF704 (N k0 : ℕ) (h1 : 1 ≤ k0) (h2 : k0 ≤ N) :
    ArcsMV.dpoly N (fun k => if k = k0 then (1 : ℂ) else 0) 0 = 1 := by
  unfold ArcsMV.dpoly
  simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
  rw [Finset.sum_ite_eq']
  simp [h1, h2]

/-- NonVacS2 as frozen (node n22). -/
theorem nonVacS2 : ArcsZSPlan.NonVacS2 := by
  refine ⟨1 / 2, 1, 1, 1 / 2, 0, 48, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, le_refl _, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x1
  obtain ⟨s, hs1000, hsx1⟩ : ∃ s : ℝ, 1000 ≤ s ∧ x1 ≤ s :=
    ⟨max 1000 x1, le_max_left _ _, le_max_right _ _⟩
  -- elementary bounds on `exp`
  have hLpos : 0 < Real.exp s := Real.exp_pos s
  have hL1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have hx1 : Real.exp s + 1 ≤ Real.exp (Real.exp s) := Real.add_one_le_exp _
  have hLq : 1 + s + s ^ 2 / 2 ≤ Real.exp s := Real.quadratic_le_exp_of_nonneg (by linarith)
  have hsq : 1000 * s ≤ s ^ 2 := by nlinarith
  have hL500 : 1 + 500 * s ≤ Real.exp s := by nlinarith
  have hhalf : 1 + s * (1 / 2) + (s * (1 / 2)) ^ 2 / 2 ≤ Real.exp (s * (1 / 2)) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hE : 1 + s * 48 + (s * 48) ^ 2 / 2 ≤ Real.exp (s * 48) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hEpos : 0 < Real.exp (s * 48) := Real.exp_pos _
  have hE2 : 48001 ≤ Real.exp (s * 48) := by nlinarith
  -- `Q = ⌈exp (48 s) / 2⌉₊`
  set Q : ℕ := ⌈Real.exp (s * 48) / 2⌉₊ with hQdef
  have hQ1 : Real.exp (s * 48) / 2 ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < Real.exp (s * 48) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQbig : 24415 ≤ Q := by
    have h : (24415 : ℝ) ≤ (Q : ℝ) := by nlinarith
    exact_mod_cast h
  obtain ⟨m, hQm, hm128, hblock⟩ := goodBlockF704 Q hQbig
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h : (0 : ℕ) < m := by omega
    exact_mod_cast h
  have hQm' : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hQm
  have hm128' : (m : ℝ) ≤ 128 * (Q : ℝ) := by exact_mod_cast hm128
  -- `log (2m) ≤ 49 s`, since `2m ≤ 256 Q ≤ 256 exp (48 s) ≤ exp s * exp (48 s)`
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ s + s * 48 := by
    have h : 2 * (m : ℝ) ≤ Real.exp (s + s * 48) := by
      rw [Real.exp_add]
      have h256 : (256 : ℝ) ≤ Real.exp s := by linarith
      nlinarith
    calc Real.log (2 * (m : ℝ)) ≤ Real.log (Real.exp (s + s * 48)) :=
          Real.log_le_log (by positivity) h
      _ = s + s * 48 := Real.log_exp _
  have hlogm : Real.log (m : ℝ) ≤ s + s * 48 := by
    have h : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hm0 (by linarith)
    linarith
  -- the prime set and its size
  set Pset : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime with hPset
  have hcount : (m : ℝ) / 2 < (Pset.card : ℝ) * Real.log (2 * (m : ℝ)) := by
    have h1 := thetaBlockF704 m
    have h2 := sumLogBlockF704 m
    linarith
  have hcard0 : (0 : ℝ) ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
  have hkey : (m : ℝ) < (Pset.card : ℝ) * Real.exp s := by
    have h : 2 * Real.log (2 * (m : ℝ)) ≤ Real.exp s := by linarith
    nlinarith
  -- `N' = x^{1/6}` and the support point `k0 = ⌊N'⌋₊ + 1` of `β`
  obtain ⟨N', hN'def⟩ : ∃ N' : ℝ, N' = Real.exp (Real.exp s) ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  have hN'1 : 1 ≤ N' := by
    rw [hN'def]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hN'0 : 0 < N' := by linarith
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, k0 = ⌊N'⌋₊ + 1 := ⟨_, rfl⟩
  have hk0lt : N' < (k0 : ℝ) := by
    rw [hk0]
    push_cast
    exact Nat.lt_floor_add_one N'
  have hk0le2 : (k0 : ℝ) ≤ 2 * N' := by
    rw [hk0]
    push_cast
    have h := Nat.floor_le hN'0.le
    linarith
  have hk0floor : k0 ≤ ⌊2 * N'⌋₊ := Nat.le_floor hk0le2
  have hk01 : 1 ≤ k0 := by omega
  refine ⟨Real.exp (Real.exp s), by linarith, Real.exp (Real.exp s), (m : ℝ), 0, N', Pset,
    fun _ => 1, fun k => if k = k0 then (1 : ℂ) else 0, {0}, fun _ => 0, le_refl _,
    Real.exp_pos _, (one_mul _).ge, ?_, ?_, ?_, ?_, hN'def.ge, ?_, ?_, ?_, ?_,
    Finset.singleton_nonempty 0, ⟨k0, ?_⟩, ?_⟩
  · -- `L^48 ≤ 2 P`
    rw [Real.log_exp, ← Real.exp_mul]
    linarith
  · -- `log P ≤ L^(1/2)`
    rw [Real.log_exp, ← Real.exp_mul]
    nlinarith
  · -- `Pset` consists of primes in `[P, 2P)`
    intro p hp
    rw [hPset, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hmp, hp2m⟩, hpp⟩ := hp
    have hne : p ≠ 2 * m := by
      rintro rfl
      have h := hpp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m)
      omega
    have hlt : p < 2 * m := lt_of_le_of_ne hp2m hne
    refine ⟨hpp, ?_, ?_⟩
    · exact_mod_cast hmp.le
    · exact_mod_cast hlt
  · -- `|v p| ≤ 1`
    intro p
    simp
  · -- `β` is supported on `(N', 2N']`
    intro k hk
    dsimp only at hk
    split_ifs at hk with hkk
    · rw [hkk]
      exact ⟨hk0lt, hk0le2⟩
    · exact absurd rfl hk
  · -- `|β k| ≤ L^0 = 1`
    intro k
    rw [Real.rpow_zero]
    dsimp only
    split_ifs <;> simp
  · -- the witness `t = 0` for `n = 0`
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    refine ⟨0, by simp, by simp, ?_, ?_⟩
    · rw [abs_zero, Real.log_exp]
      positivity
    · rw [Real.log_exp, Real.rpow_neg_one]
      have hPs : ArcsMV.Ps (m : ℝ) Pset (fun _ => 1) (0 + 0) =
          ((m : ℂ))⁻¹ * (Pset.card : ℂ) := by
        simp [ArcsMV.Ps]
      rw [hPs, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
        inv_mul_eq_div, lt_div_iff₀ hm0, inv_mul_eq_div, div_lt_iff₀ hLpos]
      linarith
  · -- `τ n ∈ [n, n+1]`
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    simp
  · -- `β k0 ≠ 0`
    simp
  · -- the left side of `S2Body`'s conclusion is positive
    rw [Finset.sum_singleton]
    dsimp only
    rw [dpolyIndF704 ⌊2 * N'⌋₊ k0 hk01 hk0floor, mul_one]
    have hne : ((N' : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hN'0.ne')
    exact pow_pos (norm_pos_iff.mpr hne) 2

end NVS2F704
end


-- 原模块 ParamsScalars699
section
namespace Params699
open ArcsZSRoute

lemma eta_data (δ C0 : ℝ) (hδ : 0 < δ) (hC : 0 < C0) :
    0 < eta δ C0 ∧ eta δ C0 ≤ 1 / 400 ∧
      (4.45 * (eta δ C0) ^ (3 / 2 : ℝ)) * (C0 / δ) ≤ eta δ C0 / 4 := by
  let A := C0 / δ
  have hA : 0 < A := div_pos hC hδ
  have hd : 0 < 400 * (A + 1) ^ 2 := by positivity
  have he : 0 < eta δ C0 := by unfold eta; exact one_div_pos.mpr hd
  have he400 : eta δ C0 ≤ 1 / 400 := by
    change 1 / (400 * (A + 1) ^ 2) ≤ 1 / 400
    apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 400)).2
    nlinarith [sq_nonneg A]
  have hs : Real.sqrt (eta δ C0) = 1 / (20 * (A + 1)) := by
    have hr : 0 ≤ 1 / (20 * (A + 1)) := by positivity
    have hid : eta δ C0 = (1 / (20 * (A + 1))) ^ 2 := by
      change 1 / (400 * (A + 1) ^ 2) = (1 / (20 * (A + 1))) ^ 2
      field_simp
      <;> ring
    rw [hid, Real.sqrt_sq hr]
  have hthree : (eta δ C0) ^ (3 / 2 : ℝ) = eta δ C0 * Real.sqrt (eta δ C0) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine ⟨he, he400, ?_⟩
  have hratio : (4.45 : ℝ) * A / (20 * (A + 1)) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 20 * (A + 1))).2
    linarith
  calc
    (4.45 * (eta δ C0) ^ (3 / 2 : ℝ)) * (C0 / δ) =
        eta δ C0 * ((4.45 : ℝ) * A / (20 * (A + 1))) := by rw [hthree, hs]; ring
    _ ≤ eta δ C0 * (1 / 4) := mul_le_mul_of_nonneg_left hratio he.le
    _ = eta δ C0 / 4 := by ring

noncomputable def zconst (e A : ℝ) : ℝ :=
  82 * (2 : ℝ) ^ (4.45 * e ^ (3 / 2 : ℝ)) * (Real.log 4 + A / (e / 8))

lemma zconst_nonneg (e A : ℝ) (he : 0 < e) (hA : 0 ≤ A) : 0 ≤ zconst e A := by
  unfold zconst
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

lemma zbd_bound (e A N u : ℝ) (he : 0 < e) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hu : 0 < u) (huN : u ≤ N ^ A)
    (hq : (4.45 * e ^ (3 / 2 : ℝ)) * A ≤ e / 4) :
    zbd e u ≤ zconst e A * N ^ (3 * e / 8) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let q : ℝ := 4.45 * e ^ (3 / 2 : ℝ)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hNA : 1 ≤ N ^ A := Real.one_le_rpow hN hA
  have hNb : 1 ≤ N ^ (e / 8) := Real.one_le_rpow hN (by positivity)
  have hp : (2 * u) ^ q ≤ 2 ^ q * N ^ (e / 4) := by
    calc
      (2 * u) ^ q ≤ (2 * N ^ A) ^ q :=
        Real.rpow_le_rpow (by positivity) (by linarith) hq0
      _ = 2 ^ q * N ^ (A * q) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
          ← Real.rpow_mul hN0.le]
      _ ≤ 2 ^ q * N ^ (e / 4) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN ?_) (by positivity)
        dsimp [q]; nlinarith [hq]
  have hl : Real.log (2 * u + 2) ≤
      (Real.log 4 + A / (e / 8)) * N ^ (e / 8) := by
    calc
      Real.log (2 * u + 2) ≤ Real.log (4 * N ^ A) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + A * Real.log N := by
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_rpow hN0]
      _ ≤ Real.log 4 * N ^ (e / 8) + A * (N ^ (e / 8) / (e / 8)) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hNb
        · exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hN0.le (by positivity)) hA
      _ = (Real.log 4 + A / (e / 8)) * N ^ (e / 8) := by ring
  have hlog0 : 0 ≤ Real.log (2 * u + 2) := Real.log_nonneg (by linarith)
  unfold zbd zconst
  change 82 * (2 * u) ^ q * Real.log (2 * u + 2) ≤
    82 * 2 ^ q * (Real.log 4 + A / (e / 8)) * N ^ (3 * e / 8)
  calc
    82 * (2 * u) ^ q * Real.log (2 * u + 2) ≤
        82 * (2 ^ q * N ^ (e / 4)) *
          ((Real.log 4 + A / (e / 8)) * N ^ (e / 8)) := by gcongr
    _ = 82 * 2 ^ q * (Real.log 4 + A / (e / 8)) * N ^ (3 * e / 8) := by
      rw [show 3 * e / 8 = e / 4 + e / 8 by ring, Real.rpow_add hN0]
      ring

lemma ypow_bound (N y p : ℝ) (hN : 0 < N) (hy : 0 ≤ y) (hyN : y ≤ 2 * N)
    (hp : 0 ≤ p) : y ^ p ≤ 2 ^ p * N ^ p := by
  calc
    y ^ p ≤ (2 * N) ^ p := Real.rpow_le_rpow hy hyN hp
    _ = 2 ^ p * N ^ p := Real.mul_rpow (by norm_num) hN.le

lemma power_prod (N a b : ℝ) (hN : 0 < N) : N ^ a * N ^ b = N ^ (a + b) :=
  (Real.rpow_add hN a b).symm

lemma power_div (N a b : ℝ) (hN : 0 < N) : N ^ a / N ^ b = N ^ (a - b) :=
  (Real.rpow_sub hN a b).symm

end Params699
end


-- 原模块 ParamsError699
section
namespace Params699
open ArcsZSRoute

lemma quotient_bound (N f D K p d r : ℝ) (hN : 1 ≤ N) (hf0 : 0 ≤ f)
    (hK : 0 ≤ K) (hf : f ≤ K * N ^ p) (hD : N ^ d ≤ D) (hexp : p - d ≤ r) :
    f / D ≤ K * N ^ r := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  calc
    f / D ≤ f / N ^ d := div_le_div_of_nonneg_left hf0 (by positivity) hD
    _ ≤ K * N ^ p / N ^ d := div_le_div_of_nonneg_right hf (by positivity)
    _ = K * N ^ (p - d) := by rw [mul_div_assoc, power_div N p d hN0]
    _ ≤ K * N ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hK

noncomputable def truncConst (e : ℝ) : ℝ :=
  32 * (1 + 1 / (e / 4)) * (2 : ℝ) ^ (1 + e / 4)
noncomputable def leftConst (e A : ℝ) : ℝ :=
  16 * Real.pi * zconst e A * (2 : ℝ) ^ (1 - e)
noncomputable def horizConst (e A : ℝ) : ℝ :=
  32 * (5 * e / 4) * zconst e A * (2 : ℝ) ^ (1 + e / 4)
noncomputable def errConst (e A : ℝ) : ℝ :=
  3 + truncConst e + 1 / (2 * Real.pi) * (leftConst e A + horizConst e A)

lemma err_bound (e A N u y : ℝ) (he : 0 < e) (he400 : e ≤ 1 / 400)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hu : 0 < u) (huN : u ≤ N ^ A)
    (hy : 1 ≤ y) (hyN : y ≤ 2 * N)
    (hq : (4.45 * e ^ (3 / 2 : ℝ)) * A ≤ e / 4) :
    err e N u y ≤ errConst e A * N ^ (1 - e / 8) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hy0 : 0 ≤ y := le_trans zero_le_one hy
  have hh : 0 < hp e N := Real.rpow_pos_of_pos hN0 _
  have hT : 0 < Tp e N := Real.rpow_pos_of_pos hN0 _
  have hz0 : 0 ≤ zbd e u := by
    unfold zbd
    have : 0 ≤ Real.log (2 * u + 2) := Real.log_nonneg (by linarith)
    positivity
  have hK0 : 0 ≤ zconst e A := zconst_nonneg e A he hA
  have hz : zbd e u ≤ zconst e A * N ^ (3 * e / 8) :=
    zbd_bound e A N u he hA hN hu huN hq
  have hya : y ^ (1 + e / 4) ≤ 2 ^ (1 + e / 4) * N ^ (1 + e / 4) :=
    ypow_bound N y (1 + e / 4) hN0 hy0 hyN (by linarith)
  have hys : y ^ (1 - e) ≤ 2 ^ (1 - e) * N ^ (1 - e) :=
    ypow_bound N y (1 - e) hN0 hy0 hyN (by linarith)
  have htarget : 1 ≤ N ^ (1 - e / 8) := Real.one_le_rpow hN (by linarith)
  have hsm : hp e N * y + 1 ≤ 3 * N ^ (1 - e / 8) := by
    have hmul : hp e N * y ≤ 2 * N ^ (1 - e / 4) := by
      calc
        hp e N * y ≤ hp e N * (2 * N) := mul_le_mul_of_nonneg_left hyN hh.le
        _ = 2 * N ^ (1 - e / 4) := by
          unfold hp
          rw [show 1 - e / 4 = -(e / 4) + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
          ring
    have hpow : N ^ (1 - e / 4) ≤ N ^ (1 - e / 8) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    linarith
  have hht : hp e N * Tp e N = N ^ (3 * e / 4) := by
    unfold hp Tp
    rw [power_prod N _ _ hN0]
    congr 1
    ring
  have htr : 32 * (1 + 1 / ((1 + e / 4) - 1)) * y ^ (1 + e / 4) /
      (hp e N * Tp e N) ≤ truncConst e * N ^ (1 - e / 8) := by
    have hc : 0 ≤ 32 * (1 + 1 / (e / 4)) := by positivity
    have hf : 32 * (1 + 1 / (e / 4)) * y ^ (1 + e / 4) ≤
        truncConst e * N ^ (1 + e / 4) := by
      unfold truncConst
      calc
        _ ≤ 32 * (1 + 1 / (e / 4)) * (2 ^ (1 + e / 4) * N ^ (1 + e / 4)) :=
          mul_le_mul_of_nonneg_left hya hc
        _ = _ := by ring
    have hb := quotient_bound N (32 * (1 + 1 / (e / 4)) * y ^ (1 + e / 4))
      (hp e N * Tp e N) (truncConst e) (1 + e / 4) (3 * e / 4) (1 - e / 8)
      hN (by positivity) (by unfold truncConst; positivity) hf (le_of_eq hht.symm) (by linarith)
    simpa only [add_sub_cancel_left] using hb
  have hl : 16 * Real.pi * zbd e u * y ^ (1 - e) / hp e N ≤
      leftConst e A * N ^ (1 - e / 8) := by
    have hf : 16 * Real.pi * zbd e u * y ^ (1 - e) ≤
        leftConst e A * N ^ (3 * e / 8 + (1 - e)) := by
      calc
        _ ≤ 16 * Real.pi * (zconst e A * N ^ (3 * e / 8)) *
            (2 ^ (1 - e) * N ^ (1 - e)) := by gcongr
        _ = _ := by
          unfold leftConst
          rw [Real.rpow_add hN0]
          ring
    exact quotient_bound N _ _ (leftConst e A) _ (-(e / 4)) _ hN
      (by positivity) (by unfold leftConst; positivity) hf (by rfl) (by linarith)
  have hT2 : Tp e N ^ 2 = N ^ (2 * e) := by
    unfold Tp
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have hden : N ^ (7 * e / 4) ≤ hp e N * (1 + Tp e N ^ 2) := by
    calc
      N ^ (7 * e / 4) = hp e N * Tp e N ^ 2 := by
        rw [hT2]
        unfold hp
        rw [power_prod N _ _ hN0]
        congr 1
        ring
      _ ≤ hp e N * (1 + Tp e N ^ 2) := by gcongr; linarith
  have hhor : 32 * ((1 + e / 4) - (1 - e)) * zbd e u * y ^ (1 + e / 4) /
      (hp e N * (1 + Tp e N ^ 2)) ≤ horizConst e A * N ^ (1 - e / 8) := by
    have hdif : (1 + e / 4) - (1 - e) = 5 * e / 4 := by ring
    rw [hdif]
    have hf : 32 * (5 * e / 4) * zbd e u * y ^ (1 + e / 4) ≤
        horizConst e A * N ^ (3 * e / 8 + (1 + e / 4)) := by
      calc
        _ ≤ 32 * (5 * e / 4) * (zconst e A * N ^ (3 * e / 8)) *
            (2 ^ (1 + e / 4) * N ^ (1 + e / 4)) := by gcongr
        _ = _ := by
          unfold horizConst
          rw [Real.rpow_add hN0 (3 * e / 8) (1 + e / 4)]
          ring
    exact quotient_bound N _ _ (horizConst e A) _ (7 * e / 4) _ hN
      (by positivity) (by unfold horizConst; positivity) hf hden (by linarith)
  unfold err errConst
  calc
    _ ≤ 3 * N ^ (1 - e / 8) + truncConst e * N ^ (1 - e / 8) +
        1 / (2 * Real.pi) * (leftConst e A * N ^ (1 - e / 8) +
          horizConst e A * N ^ (1 - e / 8)) := by gcongr
    _ = _ := by ring

end Params699
end


-- 原模块 ParamsProof699
section
namespace Params699
open ArcsZSRoute

lemma height_threshold (e : ℝ) (he : 0 < e) (he400 : e ≤ 1 / 400) :
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N → 1 ≤ N ∧ 3 + Tp e N ≤ N ^ (1 / 3 : ℝ) := by
  have hgap : 0 < (1 / 3 : ℝ) - e := by linarith
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hgap) 4
  refine ⟨max 1 M, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 M) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hfour : 4 ≤ N ^ ((1 / 3 : ℝ) - e) := hM N (le_trans (le_max_right 1 M) hN)
  have hT1 : 1 ≤ N ^ e := Real.one_le_rpow hN1 he.le
  refine ⟨hN1, ?_⟩
  unfold Tp
  calc
    3 + N ^ e ≤ 4 * N ^ e := by linarith
    _ ≤ N ^ ((1 / 3 : ℝ) - e) * N ^ e :=
      mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = N ^ (1 / 3 : ℝ) := by rw [power_prod N _ _ hN0]; congr 1; ring

/-- Params, the paper lines 1094–1098, exactly as frozen on n44. -/
theorem params : ArcsZSRoute.Params := by
  intro δ C0 hδ hC
  obtain ⟨he, he400, hq⟩ := eta_data δ C0 hδ hC
  refine ⟨he, he400, ?_⟩
  obtain ⟨M, hM⟩ := height_threshold (eta δ C0) he he400
  obtain ⟨X, hX⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hδ) M
  refine ⟨errConst (eta δ C0) (C0 / δ), max 1 X, ?_⟩
  intro x hx N u y hxN hu huX hy hyN
  have hx1 : 1 ≤ x := le_trans (le_max_left 1 X) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hMx : M ≤ x ^ δ := hX x (le_trans (le_max_right 1 X) hx)
  obtain ⟨hN, hheight⟩ := hM N (le_trans hMx hxN)
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hA : 0 ≤ C0 / δ := (div_pos hC hδ).le
  have hpow : x ^ C0 ≤ N ^ (C0 / δ) := by
    calc
      x ^ C0 = (x ^ δ) ^ (C0 / δ) := by
        rw [← Real.rpow_mul hx0.le]
        congr 1
        field_simp
      _ ≤ N ^ (C0 / δ) := Real.rpow_le_rpow (by positivity) hxN hA
  have hu0 : 0 < u := lt_trans (Real.rpow_pos_of_pos hN0 _) hu
  refine ⟨hN, Real.rpow_pos_of_pos hN0 _, ?_, Real.rpow_pos_of_pos hN0 _,
    le_trans hheight hu.le, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  · exact err_bound (eta δ C0) (C0 / δ) N u y he he400 hA hN hu0
      (le_trans huX hpow) hy hyN hq

end Params699
end


-- 原模块 Pins701
section
/-!
# Proof of `ArcsZSPlan.Pins` (node n17, stage step 2), unit.

Fresh namespace `ArcsPins701`. Imports the frozen `ZsPlan` by name and restates nothing.
-/

namespace ArcsPins701

open ArcsMV ArcsZS ArcsZSPlan

theorem lit762 : (76.2 : ℝ) = 381 / 5 := by norm_num

theorem lit445 : (4.45 : ℝ) = 89 / 20 := by norm_num

theorem fordIff : (FordZeta ↔ ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        381 / 5 * t ^ (89 / 20 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) := by
  unfold FordZeta
  rw [lit762, lit445]

theorem sigmaOne : ∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * Real.log t ^ (2 / 3 : ℝ) := by
  intro t
  rw [sub_self, Real.zero_rpow (by norm_num), mul_zero, Real.rpow_zero, mul_one]

theorem sigmaHalf : ∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 / 2 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * t ^ (4.45 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) := by
  intro t
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

theorem halfPow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 4 := by
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [hsq]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow, hhalf]
  ring

theorem zetaTwo : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

theorem single : ∀ (m : ℕ) (u : ℝ), 1 ≤ m →
      ∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) =
        (m : ℂ) ^ ((u : ℂ) * Complex.I) ∧
      ‖∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  intro m u hm
  have hsum : ∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) =
      (m : ℂ) ^ ((u : ℂ) * Complex.I) := by
    rw [Nat.ceil_natCast, Nat.floor_natCast, Finset.Icc_self, Finset.sum_singleton]
  refine ⟨hsum, ?_⟩
  rw [hsum, Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem empty : ∀ a b u : ℝ, 0 ≤ b → b < a →
      ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) = 0 := by
  intro a b u hb hab
  have h1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb
  have h2 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hlt : ⌊b⌋₊ < ⌈a⌉₊ := by
    have : (⌊b⌋₊ : ℝ) < (⌈a⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

theorem signPin : (2 : ℂ) ^ (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have hlog : Real.log 2 ≠ 0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ne_of_gt this
  have hlogC : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hlog
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hl : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  rw [hl]
  have : (Real.log 2 : ℂ) * (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_pi_div_two_mul_I]

theorem main : ArcsZSPlan.Pins :=
  ⟨lit762, lit445, fordIff, sigmaOne, sigmaHalf, halfPow, zetaTwo, single, empty, signPin⟩

end ArcsPins701
end


-- 原模块 Plan706
section
/-!
# unit: `ArcsZSPlan.Plan` (node n29) from its nine frozen components

The theorem assumes exactly the nine frozen statements, in the order of the conjunction:
Small n13, ZetaRight n14, Dual n15, Pins n17, FordOne n19, NonVacS2 n22, Sep n24,
ClassBound n25, S2Arith n27. Nothing is re-proved here.
-/

namespace ArcsZSPlan706

theorem plan (h13 : ArcsZSPlan.Small) (h14 : ArcsZSPlan.ZetaRight) (h15 : ArcsZSPlan.Dual)
    (h17 : ArcsZSPlan.Pins) (h19 : ArcsZSPlan.FordOne) (h22 : ArcsZSPlan.NonVacS2)
    (h24 : ArcsZSPlan.Sep) (h25 : ArcsZSPlan.ClassBound) (h27 : ArcsZSPlan.S2Arith) :
    ArcsZSPlan.Plan :=
  ⟨h13, h14, h15, h17, h19, h22, h24, h25, h27⟩

end ArcsZSPlan706
end


-- 原模块 RectInvDefs
section
/-!
# Residue helper for the Perron kernel (ZetaSum; the paper line 1093, the step [MV, Cor. 5.3])

Mathlib has Cauchy's theorem for rectangles only without poles (`Complex.integral_boundary_rect_eq_zero_of_*`)
and no residue theorem for rectangles. `RectInv` is the one missing residue: the boundary integral of `s⁻¹`
round the rectangle `[-c, c] × [-T, T]`, written exactly in the form of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (bottom - top + I • right - I • left), is `2πi`.
-/

namespace ArcsZSR

open Complex

/-- `∮_{∂([-c,c]×[-T,T])} s⁻¹ ds = 2πi`, for `c, T > 0`. -/
def RectInv : Prop :=
  ∀ c T : ℝ, 0 < c → 0 < T →
    (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)) = 2 * Real.pi * I

end ArcsZSR
end


-- 原模块 RectInvProof
section
open Complex

namespace P677R

/-- `∫_p^q a/(x² + a²) dx = arctan(q/a) - arctan(p/a)` for `a > 0`. -/
theorem int_a_div (a p q : ℝ) (ha : 0 < a) :
    ∫ x in p..q, a / (x ^ 2 + a ^ 2) = Real.arctan (q / a) - Real.arctan (p / a) := by
  have h : ∀ x : ℝ, a / (x ^ 2 + a ^ 2) = a⁻¹ * (1 / (1 + (x / a) ^ 2)) := by
    intro x
    have : 0 < x ^ 2 + a ^ 2 := by positivity
    field_simp
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x => 1 / (1 + x ^ 2)) ha.ne', integral_one_div_one_add_sq]
  rw [smul_eq_mul]
  field_simp

theorem ne_zero_of_im {x T : ℝ} (hT : T ≠ 0) : (x : ℂ) + (T : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hT this

theorem ne_zero_of_re {c y : ℝ} (hc : c ≠ 0) : (c : ℂ) + (y : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hc this

/-- The boundary integral of `s⁻¹` round the rectangle `[-c, c] × [-T, T]` is `2πi`,
in the form of `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
theorem rect_inv (c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)) = 2 * Real.pi * I := by
  have hTn : (-T : ℝ) ≠ 0 := by linarith
  have hcn : (-c : ℝ) ≠ 0 := by linarith
  -- integrability
  have i1 : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) MeasureTheory.volume (-c) c :=
    (continuous_const.div (by fun_prop) (fun x => ne_zero_of_im hTn)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (-c) c :=
    (continuous_const.div (by fun_prop) (fun x => ne_zero_of_im hT.ne')).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun y : ℝ => 1 / ((c : ℂ) + (y : ℂ) * I)) MeasureTheory.volume (-T) T :=
    (continuous_const.div (by fun_prop) (fun y => ne_zero_of_re hc.ne')).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun y : ℝ => 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)) MeasureTheory.volume (-T) T :=
    (continuous_const.div (by fun_prop) (fun y => ne_zero_of_re hcn)).intervalIntegrable _ _
  -- horizontal pair
  have hH : (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I))
      = ((2 * (Real.arctan (c / T) - Real.arctan (-c / T)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub i1 i2]
    have hpt : ∀ x : ℝ, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I) - 1 / ((x : ℂ) + (T : ℂ) * I)
        = (((2 * (T / (x ^ 2 + T ^ 2))) : ℝ) : ℂ) * I := by
      intro x
      have h1 := ne_zero_of_im (x := x) hTn
      have h2 := ne_zero_of_im (x := x) hT.ne'
      have h3 : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < x ^ 2 + T ^ 2 := by positivity
        exact_mod_cast this.ne'
      have hab : ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * ((x : ℂ) + (T : ℂ) * I) = ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (-(T : ℂ) ^ 2) * I_sq
      rw [div_sub_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2), hab]
      have hne : x ^ 2 + T ^ 2 ≠ 0 := by positivity
      have hr : (2 * (T / (x ^ 2 + T ^ 2))) * (x ^ 2 + T ^ 2) = 2 * T := by field_simp
      calc 1 * ((x : ℂ) + (T : ℂ) * I) - ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * 1 = ((2 * T : ℝ) : ℂ) * I := by
            push_cast; ring
        _ = _ := by rw [← hr]; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, int_a_div T (-c) c hT]
  -- vertical pair
  have hV : I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I))
      = ((2 * (Real.arctan (T / c) - Real.arctan (-T / c)) : ℝ) : ℂ) * I := by
    rw [← smul_sub, ← intervalIntegral.integral_sub i3 i4]
    have hpt : ∀ y : ℝ, 1 / ((c : ℂ) + (y : ℂ) * I) - 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)
        = (((2 * (c / (y ^ 2 + c ^ 2))) : ℝ) : ℂ) := by
      intro y
      have h1 := ne_zero_of_re (y := y) hc.ne'
      have h2 := ne_zero_of_re (y := y) hcn
      have h3 : ((y ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < y ^ 2 + c ^ 2 := by positivity
        exact_mod_cast this.ne'
      have hab : ((c : ℂ) + (y : ℂ) * I) * (((-c : ℝ) : ℂ) + (y : ℂ) * I) = -((y ^ 2 + c ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination ((y : ℂ) ^ 2) * I_sq
      rw [div_sub_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2), hab]
      have hne : y ^ 2 + c ^ 2 ≠ 0 := by positivity
      have hr : (2 * (c / (y ^ 2 + c ^ 2))) * (y ^ 2 + c ^ 2) = 2 * c := by field_simp
      calc 1 * (((-c : ℝ) : ℂ) + (y : ℂ) * I) - ((c : ℂ) + (y : ℂ) * I) * 1 = -((2 * c : ℝ) : ℂ) := by
            push_cast; ring
        _ = _ := by rw [← hr]; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, int_a_div c (-T) T hc,
      smul_eq_mul, mul_comm]
  -- combine
  have hsum : Real.arctan (c / T) + Real.arctan (T / c) = Real.pi / 2 := by
    have : T / c = (c / T)⁻¹ := by rw [inv_div]
    rw [this, Real.arctan_inv_of_pos (div_pos hc hT)]
    ring
  have e1 : -c / T = -(c / T) := by ring
  have e2 : -T / c = -(T / c) := by ring
  calc _ = ((∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
          - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I)))
          + (I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
          - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I))) := by ring
    _ = 2 * Real.pi * I := by
      rw [hH, hV, e1, e2, Real.arctan_neg, Real.arctan_neg]
      have : (4 * (Real.arctan (c / T) + Real.arctan (T / c)) : ℝ) = 2 * Real.pi := by
        rw [hsum]; ring
      have h' : ((2 * (Real.arctan (c / T) - -Real.arctan (c / T)) : ℝ) : ℂ) * I
          + ((2 * (Real.arctan (T / c) - -Real.arctan (T / c)) : ℝ) : ℂ) * I
          = ((4 * (Real.arctan (c / T) + Real.arctan (T / c)) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h', this]
      push_cast
      ring

end P677R

namespace P677R

/-- `RectInv` holds. -/
theorem rectInv_holds : ArcsZSR.RectInv := fun c T hc hT => rect_inv c T hc hT

end P677R
end


-- 原模块 Root695
section
/-!
# The root of the route of `Z` (n8, the paper lines 1090-1098), for the gate

`root : Small → ZetaRight → LargeU → Assembly → ArcsZS.Z`, hypotheses in the order of
`pg lean n8 --uses n13 --uses n14 --uses n46 --uses n47`. The proof is the `ArcsZSRouteRoot.root`
(RouteRoot.lean, sha256 ab00678acaab2063..., evidence on n46), unchanged except for the module and namespace
(fresh).
-/

namespace ZsRoot695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex

theorem root (hS : Small) (hZR : ZetaRight) (hL : LargeU) (hA : Assembly) : ArcsZS.Z := by
  intro hF δ C0 hδ hC0
  obtain ⟨C, x0, hb⟩ := hL hF hZR δ C0 hδ hC0
  have hη : 0 < eta δ C0 := by unfold ArcsZSRoute.eta; positivity
  obtain ⟨C', x0', hz⟩ := hA hS δ C0 (eta δ C0 / 8) C x0 hδ hC0 (by positivity) hb
  exact ⟨eta δ C0 / 8, C', x0', by positivity, hz⟩

end ZsRoot695
end


-- 原模块 S2ArithGate693
section
/-!
# Proof of `ArcsZSPlan.S2Arith` (the paper line 1121), unit

`K = 12 + 60 Cz`, `x0 = max x1 (exp 1)`, where `x1` comes from `(log x)^B = o(x)`
(`isLittleO_log_rpow_rpow_atTop`): for `x ≥ x1`, `x ≥ 3` and `(log x)^B ≤ x / (4 cX)`, hence
`2 (cX x L^B + 1) + 2 ≤ x²/2 + 4 ≤ x²` (condition (b)).

For (c), with `L = log x ≥ 1` (as `x ≥ e`) and `N' ≥ x^{1/6} ≥ 1`:
* `s ≤ exp((2As+2)L/Cflat) ≤ exp(cz L/6) = (x^{1/6})^{cz} ≤ N'^{cz}`, so `s N'^{1-cz} ≤ N'`;
* `log(2(cX x L^B + 1) + 1) ≤ log(x²) = 2L` by (b);
* so the bracket is `≤ N'(2 + 4Cz + 6Cz L) ≤ N'(2 + 10Cz) L`, `(N'+1) L^{2Cb} ≤ 2N' L^{2Cb}`, and
 `L^{2Cb+1} = L^{2Cb} L`: the left side is `≤ 6(2 + 10Cz) L^{2Cb+1} = K L^{2Cb+1}`.
-/

namespace S2ArithGateF693

open Real Filter Asymptotics

/-- Condition (b), eventually in `x`. -/
theorem evB (B cX : ℝ) (hcX : 0 < cX) :
    ∀ᶠ x in atTop, 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ (2 : ℝ) := by
  have hc : (0 : ℝ) < 1 / (4 * cX) := div_pos one_pos (by linarith)
  have h1 := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).bound hc
  filter_upwards [h1, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hx0 : 0 ≤ x := by linarith
  simp only [Real.rpow_one, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg hx0] at hx
  have hLB : Real.log x ^ B ≤ 1 / (4 * cX) * x := le_trans (le_abs_self _) hx
  have hcX0 : cX ≠ 0 := ne_of_gt hcX
  have key : cX * x * Real.log x ^ B ≤ x ^ 2 / 4 := by
    calc cX * x * Real.log x ^ B ≤ cX * x * (1 / (4 * cX) * x) :=
          mul_le_mul_of_nonneg_left hLB (mul_nonneg hcX.le hx0)
      _ = x ^ 2 / 4 := by field_simp
  have h9 : 9 ≤ x ^ 2 := by nlinarith
  rw [Real.rpow_two]
  linarith

/-- The final algebra of (c), with the transcendental pieces as variables:
`T = log(2R+1)`, `Q = L^{2Cb}`, `w = N'^{1-cz}`. -/
theorem alg (Cz N' L T Q s w : ℝ) (hCz : 0 ≤ Cz) (hN : 1 ≤ N') (hL : 1 ≤ L) (hT : T ≤ 2 * L)
    (hQ : 0 ≤ Q) (hsw : s * w ≤ N') :
    3 * ((N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w) * ((N' + 1) * Q)) / N' ^ 2 ≤
      (12 + 60 * Cz) * (Q * L) := by
  have hNpos : 0 < N' := by linarith
  rw [div_le_iff₀ (pow_pos hNpos 2)]
  have hCzN : 0 ≤ Cz * N' := mul_nonneg hCz hNpos.le
  have h1 : Cz * N' * (3 * (1 + T)) ≤ Cz * N' * (3 * (1 + 2 * L)) := by
    apply mul_le_mul_of_nonneg_left _ hCzN
    linarith
  have h2 : Cz * s * w ≤ Cz * N' := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsw hCz
  have h3 : 0 ≤ (L - 1) * N' := mul_nonneg (by linarith) hNpos.le
  have h4 : 0 ≤ (L - 1) * (Cz * N') := mul_nonneg (by linarith) hCzN
  have hbr : N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w ≤ N' * ((2 + 10 * Cz) * L) := by
    nlinarith [h1, h2, h3, h4]
  have hsec : (N' + 1) * Q ≤ 2 * N' * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ
    linarith
  have hsec0 : 0 ≤ (N' + 1) * Q := mul_nonneg (by linarith) hQ
  have hbr0 : 0 ≤ N' * ((2 + 10 * Cz) * L) :=
    mul_nonneg hNpos.le (mul_nonneg (by linarith) (by linarith))
  calc 3 * ((N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w) * ((N' + 1) * Q))
      ≤ 3 * ((N' * ((2 + 10 * Cz) * L)) * (2 * N' * Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hbr hsec hsec0 hbr0
    _ = (12 + 60 * Cz) * (Q * L) * N' ^ 2 := by ring

/-- `ArcsZSPlan.S2Arith`, with `K = 12 + 60 Cz`. -/
theorem s2arith : ArcsZSPlan.S2Arith := by
  intro cz Cz As B Cb Cflat cX hcz hCz hAs hB hCb hcX hCflat hC
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp (evB B cX hcX)
  refine ⟨12 + 60 * Cz, max x1 (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx1 x (le_trans (le_max_left _ _) hx)
  -- (b) with a natural-number square; `hb` (with `x ^ (2:ℝ)`) is cleared below, because `linarith`
  -- parses `x ^ (2:ℝ)` as the polynomial `x^2` and then fails its own `ring` certificate check.
  have hb2 : 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ 2 := by
    have h := hb
    rw [Real.rpow_two] at h
    exact h
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hx1' : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log x := by linarith
  refine ⟨hx1', hb, ?_⟩
  clear hb hx1
  intro N' s hN' hs0 hs
  have hx6 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1' (by norm_num)
  have hN1 : 1 ≤ N' := le_trans hx6 hN'
  have hNpos : 0 < N' := by linarith
  -- the s-term: s ≤ N'^cz, hence s N'^(1-cz) ≤ N'
  have hCpos : 0 < Cflat := by linarith
  have h6 : 6 * (2 * As + 2) ≤ Cflat * cz := (div_le_iff₀ hcz).mp hC
  have hexp : (2 * As + 2) * Real.log x / Cflat ≤ cz * Real.log x / 6 := by
    rw [div_le_iff₀ hCpos]
    nlinarith [mul_le_mul_of_nonneg_left h6 hL0]
  have hsN : s ≤ N' ^ cz := by
    calc s ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat) := hs
      _ ≤ Real.exp (cz * Real.log x / 6) := Real.exp_le_exp.mpr hexp
      _ = (x ^ (1 / 6 : ℝ)) ^ cz := by
          rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos]
          congr 1
          ring
      _ ≤ N' ^ cz := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hN' hcz.le
  have hu : s * N' ^ (1 - cz) ≤ N' := by
    calc s * N' ^ (1 - cz) ≤ N' ^ cz * N' ^ (1 - cz) :=
          mul_le_mul_of_nonneg_right hsN (Real.rpow_nonneg hNpos.le _)
      _ = N' := by
          rw [← Real.rpow_add hNpos, show cz + (1 - cz) = (1 : ℝ) by ring, Real.rpow_one]
  -- the logarithm: log(2R + 1) ≤ 2L, from (b)
  have hLB0 : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL0 _
  have hprod : 0 ≤ cX * x * Real.log x ^ B := mul_nonneg (mul_nonneg hcX.le hxpos.le) hLB0
  have hpos3 : 0 < 2 * (cX * x * Real.log x ^ B + 1) + 1 := by linarith
  have hT : Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) ≤ 2 * Real.log x := by
    calc Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) ≤ Real.log (x ^ 2) :=
          Real.log_le_log hpos3 (by linarith)
      _ = 2 * Real.log x := by
          rw [Real.log_pow]
          norm_num
  -- L^(2Cb+1) = L^(2Cb) · L
  have hpow : Real.log x ^ (2 * Cb + 1) = Real.log x ^ (2 * Cb) * Real.log x := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hpow]
  exact alg Cz N' (Real.log x) _ _ s (N' ^ (1 - cz)) hCz hN1 hL hT
    (Real.rpow_nonneg hL0 _) hu

end S2ArithGateF693
end


-- 原模块 S2C684
section
/-!
# S2 from ClassBound and S2Arith (ZetaSum, the paper lines 1104-1107, 1117-1121; unit)

Decomposition check of the frozen plan `ZsPlan.lean` (sha256 `33304e10…`): the arrow
`ClassBound ∧ S2Arith → S2`, with `ClassBound` (n25) and `S2Arith` (n27) as hypotheses and nothing else.
`SparseCount` is the hypothesis of the target `S2 = SparseCount → S2Body` itself.
-/

namespace ZsS2C684

open ArcsMV ArcsZS ArcsZSPlan

/-- `ZAt` forces `C ≥ 0`: its instance with an empty sum (`a = N`, `b = 0`). -/
theorem C_nonneg_of_ZAt' {cz Cz x1 : ℝ} (hZ : ZAt (1 / 6) 2 cz Cz x1) : 0 ≤ Cz := by
  unfold ArcsZS.ZAt at hZ
  have hx1 : x1 ≤ max x1 1 := le_max_left _ _
  have hx : (1 : ℝ) ≤ max x1 1 := le_max_right _ _
  have hNpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hu1 : (1 : ℝ) ≤ |(1 : ℝ)| := by simp
  have hux : |(1 : ℝ)| ≤ (max x1 1) ^ (2 : ℝ) := by
    rw [abs_one]; exact Real.one_le_rpow hx (by norm_num)
  have h := hZ (max x1 1) hx1 ((max x1 1) ^ (1 / 6 : ℝ)) 1 ((max x1 1) ^ (1 / 6 : ℝ)) 0 le_rfl hu1 hux
    le_rfl (by linarith)
  have hempty : Finset.Icc ⌈(max x1 1) ^ (1 / 6 : ℝ)⌉₊ ⌊(0 : ℝ)⌋₊ = ∅ := by
    rw [Nat.floor_zero]
    apply Finset.Icc_eq_empty_of_lt
    exact Nat.ceil_pos.mpr hNpos
  rw [hempty, Finset.sum_empty, norm_zero, abs_one, div_one] at h
  have hpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz) := by
    have := Real.rpow_nonneg hNpos.le (1 - cz)
    linarith
  by_contra hneg
  replace hneg : Cz < 0 := lt_of_not_ge hneg
  have : Cz * ((max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz)) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos
  linarith

/-- `∑_{k ≤ 2N'} |β_k|² ≤ (N' + 1) M²` when `β` lives on `N' < k ≤ 2N'` and `|β_k| ≤ M`. -/
theorem beta_sum_le {N' Mb : ℝ} (hN0 : 0 < N') {β : ℕ → ℂ}
    (hβ : ∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') (hβb : ∀ k : ℕ, ‖β k‖ ≤ Mb) :
    ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ (N' + 1) * Mb ^ 2 := by
  have hsub : Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊ ⊆ Finset.Icc 1 ⌊2 * N'⌋₊ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, k ∉ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊ → ‖β k‖ ^ 2 = 0 := by
    intro k hk hkK
    have hb : β k = 0 := by
      by_contra hne
      apply hkK
      have h1 := (hβ k hne).1
      have h2 : ⌊N'⌋₊ < k := (Nat.floor_lt hN0.le).mpr h1
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [hb, norm_zero]
    norm_num
  rw [← Finset.sum_subset hsub hzero]
  have hcard : (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ N' + 1 := by
    rw [Nat.card_Icc]
    have h1 : (⌊2 * N'⌋₊ : ℝ) ≤ 2 * N' := Nat.floor_le (by linarith)
    have h2 : N' < (⌊N'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N'
    rcases le_or_gt (⌊N'⌋₊ + 1) (⌊2 * N'⌋₊ + 1) with hle | hlt
    · rw [Nat.cast_sub hle]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le hlt.le]
      simp only [CharP.cast_eq_zero]
      linarith
  have hM0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hβb 0)
  calc ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, Mb ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have := hβb k
        gcongr
    _ = (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) * Mb ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N' + 1) * Mb ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **S2 from ClassBound and S2Arith** (lines 1104-1107, 1117-1121). -/
theorem s2_of (h1 : ArcsZSPlan.ClassBound) (h2 : ArcsZSPlan.S2Arith) : ArcsZS.S2 := by
  intro hSC cz Cz x1 hcz hZ As B ϑ Cb Cflat cX hAs hB hϑ hϑ1 hCb hcX hCf hCf6
  have hCz : 0 ≤ Cz := C_nonneg_of_ZAt' hZ
  unfold ArcsMV.SparseCount at hSC
  unfold ArcsZSPlan.S2Arith at h2
  unfold ArcsZSPlan.ClassBound at h1
  obtain ⟨xS, hxS⟩ := hSC As B ϑ Cflat cX hAs hB hϑ hϑ1 hCf hcX
  obtain ⟨K0, xA, hxA⟩ := h2 cz Cz As B Cb Cflat cX hcz hCz hAs hB hCb hcX hCf hCf6
  refine ⟨K0, max (max xS xA) x1, ?_⟩
  intro x hx X P u N' Pset v β S τ hX0 hXc hP1 hP2 hPset hv hN hβ hβb hSw hτ
  have hxS' : xS ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxA' : xA ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1' : x1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hRx, hfin⟩ := hxA x hxA'
  -- SparseCount: `|S| ≤ exp((2As+2)L/Cflat)`
  have hcard := hxS x hxS' X P u Pset v S hX0 hXc hP1 hP2 hPset hv hSw
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hN1 : 1 ≤ N' := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hN0 : 0 < N' := by linarith
  have hLB : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL0 _
  have hR0 : 0 ≤ cX * x * Real.log x ^ B + 1 := by
    have : 0 ≤ cX * x * Real.log x ^ B := by positivity
    linarith
  -- every `n ∈ S` has `|n| ≤ R := cX x L^B + 1` (from its witness `t`)
  have hSR : ∀ n ∈ S, |(n : ℝ)| ≤ cX * x * Real.log x ^ B + 1 := by
    intro n hn
    obtain ⟨t, ht1, ht2, ht3, -⟩ := hSw n hn
    have : X * Real.log x ^ B ≤ cX * x * Real.log x ^ B := mul_le_mul_of_nonneg_right hXc hLB
    rw [abs_le] at ht3 ⊢
    constructor <;> linarith [ht3.1, ht3.2]
  -- `∑_k |β_k|² ≤ (N' + 1) L^{2Cb}`
  have hpow : (Real.log x ^ Cb) ^ 2 = Real.log x ^ (2 * Cb) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num [mul_comm]
  have hBsum : ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ (N' + 1) * Real.log x ^ (2 * Cb) := by
    rw [← hpow]
    exact beta_sum_le hN0 hβ hβb
  have hBsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hlog : 0 ≤ Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - cz) := Real.rpow_nonneg hN0.le _
  have hbr0 : 0 ≤ (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
      Cz * (S.card : ℝ) * N' ^ (1 - cz) := by
    have : 0 ≤ Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) := by positivity
    have : 0 ≤ Cz * (S.card : ℝ) * N' ^ (1 - cz) := by positivity
    linarith
  -- one residue class mod 3
  have hclass : ∀ r ∈ Finset.Ico (0 : ℤ) 3,
      ∑ n ∈ S.filter (fun n => n % 3 = r), ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 ≤
        ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := by
    intro r _
    have hAS : S.filter (fun n => n % 3 = r) ⊆ S := Finset.filter_subset _ _
    have hCBr := h1 cz Cz x1 hZ x N' (cX * x * Real.log x ^ B + 1) β (S.filter (fun n => n % 3 = r)) τ
      hx1' hx1 hN hR0 hRx hβ
      (fun m hm => hSR m (hAS hm))
      (fun m hm m' hm' hne => by
        rw [Finset.mem_filter] at hm hm'
        rw [le_abs]
        omega)
      (fun m hm => hτ m (hAS hm))
    refine le_trans hCBr (mul_le_mul_of_nonneg_right ?_ hBsum0)
    have hcA : ((S.filter (fun n => n % 3 = r)).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card hAS
    have : Cz * ((S.filter (fun n => n % 3 = r)).card : ℝ) * N' ^ (1 - cz) ≤
        Cz * (S.card : ℝ) * N' ^ (1 - cz) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCz) hrp
    linarith
  -- sum over the three classes
  have hsplit : ∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 =
      ∑ r ∈ Finset.Ico (0 : ℤ) 3, ∑ n ∈ S.filter (fun n => n % 3 = r), ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 := by
    symm
    apply Finset.sum_fiberwise_of_maps_to (g := fun n : ℤ => n % 3)
    intro n _
    rw [Finset.mem_Ico]
    omega
  have htot : ∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 ≤
      3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) := by
    rw [hsplit]
    calc _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) 3,
          ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
            Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
          Finset.sum_le_sum hclass
      _ = 3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
            Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          norm_num
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hBsum hbr0
  -- the normalisation `N'^{-1}`
  have hnorm : ∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 =
      (∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) / N' ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
    field_simp
  have hfin' := hfin N' (S.card : ℝ) hN (Nat.cast_nonneg _) hcard
  rw [hnorm]
  calc (∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) / N' ^ 2
      ≤ 3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) / N' ^ 2 := by
        apply div_le_div_of_nonneg_right htot (by positivity)
    _ ≤ K0 * Real.log x ^ (2 * Cb + 1) := hfin'

end ZsS2C684
end


-- 原模块 SepGate692
section
/-!
# Proof of `ArcsZSPlan.Sep` (the paper line 1121; node n24)

For `m ∈ A`, `m ≠ n`: `|n - m| ≥ 3` (integers), so `|t n - t m| ≥ |n - m| - 1 ≥ (2/3)|n - m| > 0` and
`1/|t n - t m| ≤ (3/2)/|n - m|`. Split `A.erase n` into `m < n` and `¬ m < n` (that is `m > n`). On each side
`m ↦ (n - m).natAbs` is injective with values in `[1, K]`, `K = ⌊2R + 1⌋₊` (since `|n - m| ≤ |n| + |m| ≤ 2R`),
so each side is at most `(3/2) H_K`. Finally `H_K ≤ 1 + log(2R + 1)` (Mathlib `harmonic_floor_le_one_add_log`;
`2R + 1 ≥ 1` because `R ≥ |n| ≥ 0`).
-/

namespace SepGateF692

open Finset

/-- One side: if `g` is injective on `S` with values in `[1, K]` and `f ≤ c / g` on `S` (`c ≥ 0`),
then `∑_{m ∈ S} f m ≤ c · H_K`. -/
theorem side_le (S : Finset ℤ) (f : ℤ → ℝ) (g : ℤ → ℕ) (K : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hinj : Set.InjOn g (S : Set ℤ))
    (hpos : ∀ m ∈ S, 1 ≤ g m) (hle : ∀ m ∈ S, g m ≤ K)
    (hf : ∀ m ∈ S, f m ≤ c / (g m : ℝ)) :
    ∑ m ∈ S, f m ≤ c * (harmonic K : ℝ) := by
  calc ∑ m ∈ S, f m ≤ ∑ m ∈ S, c / (g m : ℝ) := sum_le_sum hf
    _ = ∑ j ∈ S.image g, c / (j : ℝ) := (sum_image (f := fun j : ℕ => c / (j : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Icc 1 K, c / (j : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
          exact mem_Icc.mpr ⟨hpos m hm, hle m hm⟩
        · intro j _ _
          positivity
    _ = c * (harmonic K : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        push_cast
        rw [div_eq_mul_inv]

/-- `ArcsZSPlan.Sep`, exactly as frozen. -/
theorem sep : ArcsZSPlan.Sep := by
  intro A t R n hn ht hsep hR
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR n hn)
  -- the cast of `(n - m).natAbs` is `|n - m|` in `ℝ`
  have hcast : ∀ m : ℤ, (((n - m).natAbs : ℕ) : ℝ) = |(n : ℝ) - (m : ℝ)| := by
    intro m
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  -- pointwise bound
  have key : ∀ m ∈ A.erase n, 1 / |t n - t m| ≤ (3 / 2 : ℝ) / (((n - m).natAbs : ℕ) : ℝ) := by
    intro m hm
    obtain ⟨hmn, hmA⟩ := mem_erase.mp hm
    have h3 : 3 ≤ |n - m| := hsep n hn m hmA (Ne.symm hmn)
    obtain ⟨htn1, htn2⟩ := ht n hn
    obtain ⟨htm1, htm2⟩ := ht m hmA
    have hlow : (2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)| ≤ |t n - t m| := by
      rcases le_abs.mp h3 with h | h
      · have hr : (3 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          push_cast at this
          linarith
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hr : (3 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          push_cast at this
          linarith
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have h3r : (3 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr h3
      rw [Int.cast_abs, Int.cast_sub] at this
      push_cast at this
      linarith
    have hpos : (0 : ℝ) < (2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)| := by linarith
    have hne : |(n : ℝ) - (m : ℝ)| ≠ 0 := (by linarith : (0 : ℝ) < |(n : ℝ) - (m : ℝ)|).ne'
    calc 1 / |t n - t m| ≤ 1 / ((2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)|) :=
          one_div_le_one_div_of_le hpos hlow
      _ = (3 / 2 : ℝ) / (((n - m).natAbs : ℕ) : ℝ) := by
          rw [hcast m]
          field_simp
  -- the bound `(n - m).natAbs ≤ ⌊2R + 1⌋₊` on `A`
  have hbound : ∀ m ∈ A, (n - m).natAbs ≤ ⌊2 * R + 1⌋₊ := by
    intro m hm
    apply Nat.le_floor
    rw [hcast m]
    have h1 := abs_le.mp (hR n hn)
    have h2 := abs_le.mp (hR m hm)
    rw [abs_le]
    constructor <;> linarith
  -- split by side
  rw [← sum_filter_add_sum_filter_not (A.erase n) (fun m => m < n) (fun m => 1 / |t n - t m|)]
  have hL : ∑ m ∈ (A.erase n).filter (fun m => m < n), 1 / |t n - t m| ≤
      (3 / 2 : ℝ) * (harmonic ⌊2 * R + 1⌋₊ : ℝ) := by
    apply side_le _ _ (fun m => (n - m).natAbs) _ (3 / 2) (by norm_num)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_erase] at hx hy
      obtain ⟨⟨_, _⟩, hx2⟩ := hx
      obtain ⟨⟨_, _⟩, hy2⟩ := hy
      simp only at hxy
      omega
    · intro m hm
      obtain ⟨⟨hmn, _⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      show 1 ≤ (n - m).natAbs
      omega
    · intro m hm
      obtain ⟨⟨_, hmA⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      exact hbound m hmA
    · intro m hm
      exact key m (mem_filter.mp hm).1
  have hU : ∑ m ∈ (A.erase n).filter (fun m => ¬ m < n), 1 / |t n - t m| ≤
      (3 / 2 : ℝ) * (harmonic ⌊2 * R + 1⌋₊ : ℝ) := by
    apply side_le _ _ (fun m => (n - m).natAbs) _ (3 / 2) (by norm_num)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_erase] at hx hy
      obtain ⟨⟨hx1, _⟩, hx2⟩ := hx
      obtain ⟨⟨hy1, _⟩, hy2⟩ := hy
      simp only at hxy
      omega
    · intro m hm
      obtain ⟨⟨hmn, _⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      show 1 ≤ (n - m).natAbs
      omega
    · intro m hm
      obtain ⟨⟨_, hmA⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      exact hbound m hmA
    · intro m hm
      exact key m (mem_filter.mp hm).1
  have hH : (harmonic ⌊2 * R + 1⌋₊ : ℝ) ≤ 1 + Real.log (2 * R + 1) :=
    harmonic_floor_le_one_add_log _ (by linarith)
  linarith

end SepGateF692
end


-- 原模块 Shift695
section
/-!
# Shift (n40, the paper line 1096: "Move the line to Re s = 1 - δ₁. No pole is crossed"), unit

`ArcsZSRoute.Shift : ∀ σ₁ α h y u T, 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 < T → T < u →
vert α h y u T = vert σ₁ h y u T + I * horiz σ₁ α h y u T`.
Cauchy's theorem on the closed rectangle `[σ₁, α] × [-T, T]` (Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, corners `σ₁ - iT`, `α + iT`). On the rectangle
`F(s) = ζ(s - iu) y^s W_h(s)` is complex differentiable: `Im(s - iu) ≤ T - u < 0`, so `s - iu ≠ 1`, the only pole
of `riemannZeta`; `y > 0` and `1 + h > 0`, so `y^s` and `(1+h)^{s+1}` are entire in `s`; and `Re s ≥ σ₁ > 0`, so the
denominator `h s (s + 1)` of `W_h` does not vanish. No `--uses`.
-/

namespace ZsShift695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex Set

/-- `F h y u` is complex differentiable at every `s` with `Re s > 0` and `Im s < u` (for `h, y > 0`). -/
theorem differentiableAt_F (h y u : ℝ) (hh : 0 < h) (hy : 0 < y) (s : ℂ) (hs0 : 0 < s.re)
    (hsu : s.im < u) : DifferentiableAt ℂ (F h y u) s := by
  have hz : s - (u : ℂ) * I ≠ 1 := by
    intro e
    have := congrArg Complex.im e
    simp at this
    linarith
  have hs : s ≠ 0 := by
    intro e
    rw [e] at hs0
    simp at hs0
  have hs1 : s + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1h : ((1 + h : ℝ) : ℂ) ≠ 0 := by
    have : (1 + h : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have dζ : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s - (u : ℂ) * I)) s :=
    (differentiableAt_riemannZeta hz).comp s (differentiableAt_id.sub (differentiableAt_const _))
  have dy : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl hy')
  have dnum : DifferentiableAt ℂ (fun s : ℂ => ((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) s :=
    ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl h1h)).sub
      (differentiableAt_const 1)
  have dden : DifferentiableAt ℂ (fun s : ℂ => (h : ℂ) * s * (s + 1)) s := by fun_prop
  have dker : DifferentiableAt ℂ (fun s : ℂ => ker h s) s := by
    unfold ker
    exact dnum.div dden (mul_ne_zero (mul_ne_zero hh' hs) hs1)
  unfold F
  exact (dζ.mul dy).mul dker

/-- `ArcsZSRoute.Shift` holds. -/
theorem shift : Shift := by
  intro σ₁ α h y u T hσ₁ hσα hh hy hT hTu
  have hrect : DifferentiableOn ℂ (F h y u)
      (Set.uIcc (⟨σ₁, -T⟩ : ℂ).re (⟨α, T⟩ : ℂ).re ×ℂ Set.uIcc (⟨σ₁, -T⟩ : ℂ).im (⟨α, T⟩ : ℂ).im) := by
    intro s hs
    rw [mem_reProdIm] at hs
    obtain ⟨hre, him⟩ := hs
    dsimp only at hre him
    rw [uIcc_of_le hσα] at hre
    rw [uIcc_of_le (by linarith : -T ≤ T)] at him
    exact (differentiableAt_F h y u hh hy s (by linarith [hre.1]) (by linarith [him.2])).differentiableWithinAt
  have key := integral_boundary_rect_eq_zero_of_differentiableOn (F h y u) ⟨σ₁, -T⟩ ⟨α, T⟩ hrect
  dsimp only at key
  simp only [smul_eq_mul] at key
  unfold vert horiz
  linear_combination (-I) * key +
    ((∫ t in -T..T, F h y u ((α : ℂ) + (t : ℂ) * I)) -
      ∫ t in -T..T, F h y u ((σ₁ : ℂ) + (t : ℂ) * I)) * Complex.I_sq

end ZsShift695
end


-- 原模块 SmallAnalytic688
section
open Set MeasureTheory
open scoped Interval

namespace ZsSmall688

noncomputable def phase (u x : ℝ) : ℂ := (x : ℂ) ^ ((u : ℂ) * Complex.I)

lemma norm_phase (u : ℝ) {x : ℝ} (hx : 0 < x) : ‖phase u x‖ = 1 := by
  rw [phase, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma hasDerivAt_phase (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase u) (((u : ℂ) * Complex.I) * (x : ℂ) ^ ((u : ℂ) * Complex.I - 1)) x := by
  by_cases hu : u = 0
  · subst u
    change HasDerivAt (fun y : ℝ => (y : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) _ x
    simpa using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const (ne_of_gt hx) (mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero)

lemma continuousOn_phase (u : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (phase u) (Icc a b) := by
  intro x hx
  exact ((hasDerivAt_phase u (lt_of_lt_of_le ha hx.1)).continuousAt).continuousWithinAt

lemma integrable_phase (u : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (phase u) volume a b := by
  exact (continuousOn_phase u ha).intervalIntegrable_of_Icc hab

lemma norm_phase_derivative (u : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖((u : ℂ) * Complex.I) * (x : ℂ) ^ ((u : ℂ) * Complex.I - 1)‖ = |u| / x := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.mul_re, Real.rpow_neg_one, div_eq_mul_inv]

lemma phase_lipschitz (u : ℝ) {N a b : ℝ} (hN : 0 < N) (hNa : N ≤ a) (hab : a ≤ b) :
    ‖phase u b - phase u a‖ ≤ (|u| / N) * (b - a) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun x => ((u : ℂ) * Complex.I) * (x : ℂ) ^ ((u : ℂ) * Complex.I - 1))
    (a := a) (b := b) ?_ ?_ b (right_mem_Icc.mpr hab)
  · intro x hx
    exact (hasDerivAt_phase u (lt_of_lt_of_le hN (hNa.trans hx.1))).hasDerivWithinAt
  · intro x hx
    rw [norm_phase_derivative u (lt_of_lt_of_le hN (hNa.trans hx.1))]
    exact div_le_div_of_nonneg_left (abs_nonneg u) hN (hNa.trans hx.1)

lemma norm_integral_phase (u : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, phase u x‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1) (f := phase u) (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      exact (norm_phase u (lt_of_lt_of_le ha (le_of_lt hx.1))).le)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h

lemma cell_error (u : ℝ) {N : ℝ} (hN : 0 < N) {n : ℕ} (hn : N ≤ (n : ℝ)) :
    ‖phase u n - ∫ x in (n : ℝ)..(n + 1 : ℝ), phase u x‖ ≤ |u| / N := by
  have hn0 : 0 < (n : ℝ) := hN.trans_le hn
  have hi := integrable_phase u hn0 (show (n : ℝ) ≤ n + 1 by linarith)
  have heq : phase u n - (∫ x in (n : ℝ)..(n + 1 : ℝ), phase u x) =
      ∫ x in (n : ℝ)..(n + 1 : ℝ), (phase u n - phase u x) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) hi]
    simp
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (n : ℝ)) (b := (n + 1 : ℝ)) (C := |u| / N)
    (f := fun x => phase u n - phase u x) (by
      intro x hx
      rw [uIoc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hx
      rw [norm_sub_rev]
      exact (phase_lipschitz u hN hn (le_of_lt hx.1)).trans
        (mul_le_of_le_one_right (div_nonneg (abs_nonneg u) hN.le) (by linarith [hx.2])))
  simpa using h

end ZsSmall688
end


-- 原模块 SmallProof688
section
open Set MeasureTheory
open scoped Interval

namespace ZsSmall688

lemma full_cells (u : ℝ) {N : ℝ} (hN : 0 < N) {m M : ℕ}
    (hm : N ≤ (m : ℝ)) (hmM : m ≤ M) :
    ‖(∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x‖ ≤
      ((M : ℝ) - m) * (|u| / N) := by
  have hint : ∀ n ∈ Finset.Ico m M,
      IntervalIntegrable (phase u) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn0 : 0 < (n : ℝ) := hN.trans_le (hm.trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1))
    exact integrable_phase u hn0 (by exact_mod_cast (Nat.le_succ n))
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun n : ℕ => (n : ℝ)) (f := phase u) (μ := volume) hmM
        (fun n hn => hint n (Finset.mem_Ico.mpr hn)),
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ Finset.Ico m M, (phase u n - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), phase u x)‖ ≤
        ∑ n ∈ Finset.Ico m M, ‖phase u n - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), phase u x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico m M, |u| / N := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : N ≤ (n : ℝ) := hm.trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      simpa only [Nat.cast_add, Nat.cast_one] using cell_error u hN hnN
    _ = ((M : ℝ) - m) * (|u| / N) := by
      simp [Nat.cast_sub hmM]

theorem comparison (N u a b : ℝ) (hN : 0 < N) (hNa : N ≤ a) (hab : a ≤ b)
    (hbN : b ≤ 2 * N) :
    ‖(∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, phase u n) - ∫ x in a..b, phase u x‖ ≤ 3 + |u| := by
  have ha : 0 < a := hN.trans_le hNa
  have hb : 0 < b := ha.trans_le hab
  let m : ℕ := ⌈a⌉₊
  let M : ℕ := ⌊b⌋₊
  have ham : a ≤ (m : ℝ) := Nat.le_ceil a
  have hmb : (M : ℝ) ≤ b := Nat.floor_le hb.le
  have hma : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one ha.le
  have hbM : b < (M : ℝ) + 1 := Nat.lt_floor_add_one b
  change ‖(∑ n ∈ Finset.Icc m M, phase u n) - ∫ x in a..b, phase u x‖ ≤ _
  by_cases hmM : m ≤ M
  · have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hm0 : 0 < (m : ℝ) := ha.trans_le ham
    have hM0 : 0 < (M : ℝ) := hm0.trans_le hmM'
    have h1 := integrable_phase u ha ham
    have h2 := integrable_phase u hm0 hmM'
    have h3 := integrable_phase u hM0 hmb
    have hdecomp : (∫ x in a..b, phase u x) =
        (∫ x in a..(m : ℝ), phase u x) +
        (∫ x in (m : ℝ)..(M : ℝ), phase u x) +
        (∫ x in (M : ℝ)..b, phase u x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
    have hsum : (∑ n ∈ Finset.Icc m M, phase u n) =
        (∑ n ∈ Finset.Ico m M, phase u n) + phase u M :=
      (Finset.sum_Ico_add_eq_sum_Icc hmM).symm
    have herror := full_cells u hN (hNa.trans ham) hmM
    have hlen : (M : ℝ) - m ≤ N := by linarith
    have hcell : ‖(∑ n ∈ Finset.Ico m M, phase u n) -
        ∫ x in (m : ℝ)..(M : ℝ), phase u x‖ ≤ |u| := by
      calc
        _ ≤ ((M : ℝ) - m) * (|u| / N) := herror
        _ ≤ N * (|u| / N) := mul_le_mul_of_nonneg_right hlen (div_nonneg (abs_nonneg u) hN.le)
        _ = |u| := by field_simp
    have hleft : ‖∫ x in a..(m : ℝ), phase u x‖ ≤ 1 :=
      (norm_integral_phase u ha ham).trans (by linarith)
    have hright : ‖∫ x in (M : ℝ)..b, phase u x‖ ≤ 1 :=
      (norm_integral_phase u hM0 hmb).trans (by linarith)
    rw [hsum, hdecomp]
    have halg : (∑ n ∈ Finset.Ico m M, phase u n) + phase u M -
        ((∫ x in a..(m : ℝ), phase u x) +
        (∫ x in (m : ℝ)..(M : ℝ), phase u x) +
        (∫ x in (M : ℝ)..b, phase u x)) =
        ((∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x) +
        phase u M - (∫ x in a..(m : ℝ), phase u x) - (∫ x in (M : ℝ)..b, phase u x) := by ring
    rw [halg]
    calc
      _ ≤ ‖((∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x) +
            phase u M - (∫ x in a..(m : ℝ), phase u x)‖ + ‖∫ x in (M : ℝ)..b, phase u x‖ :=
        norm_sub_le _ _
      _ ≤ (‖((∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x) +
            phase u M‖ + ‖∫ x in a..(m : ℝ), phase u x‖) + ‖∫ x in (M : ℝ)..b, phase u x‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖(∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x‖ +
            ‖phase u M‖) + ‖∫ x in a..(m : ℝ), phase u x‖) + ‖∫ x in (M : ℝ)..b, phase u x‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ 3 + |u| := by
        rw [norm_phase u hM0]
        linarith [abs_nonneg u]
  · have hMm : M < m := Nat.lt_of_not_ge hmM
    have hbm : b < (m : ℝ) := Nat.lt_of_floor_lt hMm
    have hlen : b - a ≤ 1 := by linarith
    rw [Finset.Icc_eq_empty_of_lt hMm, Finset.sum_empty, zero_sub, norm_neg]
    exact (norm_integral_phase u ha hab).trans (by linarith [abs_nonneg u])

theorem small : ArcsZSPlan.Small := by
  intro N u a b hN hNa hab hbN
  change ‖(∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, phase u n) - ∫ x in a..b, phase u x‖ ≤ _
  exact (comparison N u a b hN hNa hab hbN).trans (by linarith [abs_nonneg u])


end ZsSmall688
end


-- 原模块 SmoothErr702
section
namespace SmoothErr702

open ArcsZSRoute Complex

lemma weight_one {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (hx1 : x ≤ 1) :
    wt h x = 1 := by
  rw [wt, ite_eq_left hx, max_eq_left (by linarith : 0 ≤ 1 + h - x),
    max_eq_left (by linarith : 0 ≤ 1 - x)]
  have he : 1 + h - x - (1 - x) = h := by ring
  rw [he, div_self hh.ne']

lemma weight_bounds {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ wt h x ∧ wt h x ≤ 1 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · rw [weight_one hh hx hx1]
      exact ⟨by norm_num, le_rfl⟩
    · rw [wt, ite_eq_left hx, max_eq_right (by linarith : 1 - x ≤ 0), sub_zero]
      exact ⟨div_nonneg (le_max_right _ _) hh.le,
        (div_le_one hh).2 (max_le (by linarith) hh.le)⟩
  · simp [wt, hx]

lemma phase_norm {n : ℕ} (hn : 0 < n) (u : ℝ) :
    ‖(n : ℂ) ^ ((u : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

lemma floor_order {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ⌊y⌋₊ ≤ ⌊(1 + h) * y⌋₊ :=
  Nat.floor_mono (by nlinarith)

lemma floor_tail_bound {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) < h * y + 1 := by
  rw [Nat.cast_sub (floor_order hh hy)]
  have hu := Nat.floor_le (by positivity : 0 ≤ (1 + h) * y)
  have hl := Nat.lt_floor_add_one y
  nlinarith

lemma prefix_cancel {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (u : ℝ) :
    smo h y u = pre y u +
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊,
        (n : ℂ) ^ ((u : ℂ) * I) * (wt h ((n : ℝ) / y) : ℂ) := by
  have hfloor := floor_order hh.le hy.le
  have hset : Finset.Icc 1 ⌊(1 + h) * y⌋₊ =
      Finset.Icc 1 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdis : Disjoint (Finset.Icc 1 ⌊y⌋₊)
      (Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn hm
    omega
  unfold smo
  rw [hset, Finset.sum_union hdis]
  congr 1
  unfold pre
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hny' : (n : ℝ) ≤ y := (Nat.cast_le.mpr hny).trans (Nat.floor_le hy.le)
  rw [weight_one hh (div_pos hn0 hy) ((div_le_one hy).2 hny')]
  simp

/-- Exact cardinality bound, before replacing floors by real lengths. -/
theorem smoothErr_floor {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (u : ℝ) :
    ‖pre y u - smo h y u‖ ≤ ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
  rw [prefix_cancel hh hy u, sub_add_cancel_left, norm_neg]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊,
        ‖(n : ℂ) ^ ((u : ℂ) * I) * (wt h ((n : ℝ) / y) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      have hw := weight_bounds hh ((n : ℝ) / y)
      rw [norm_mul, phase_norm hn0 u, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw.1]
      exact hw.2
    _ = ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by simp

/-- The real-length estimate is in fact strict. -/
theorem smoothErr_strict {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (u : ℝ) :
    ‖pre y u - smo h y u‖ < h * y + 1 :=
  (smoothErr_floor hh hy u).trans_lt (floor_tail_bound hh.le hy.le)

theorem main : ArcsZSRoute.SmoothErr := by
  intro h y u hh hy
  exact (smoothErr_strict hh hy u).le


end SmoothErr702
end


-- 原模块 Trunc700
section
/-!
# Truncation (n39, the paper line 1093) from KernelDom (n36)

`‖(1/2π) ∫_ℝ F(α+it) dt - (1/2π) ∫_{-T}^{T} F(α+it) dt‖ ≤ 32 (1 + 1/(α-1)) y^α / (h T)`.

Proof: `‖ζ(s)‖ ≤ ∑ (n+1)^{-σ} ≤ 1 + ∫_1^∞ x^{-σ} dx = 1 + 1/(σ-1)` for `Re s = σ > 1`;
`‖y^s‖ = y^α`; `KernelDom`; so `‖F(α+it)‖ ≤ C (1+t²)⁻¹` with `C = (1 + 1/(α-1)) y^α 16/h`.
Hence the integrand is integrable, the difference is the integral over the complement of `(-T, T]`,
and `∫_{|t|>T} (1+t²)⁻¹ = π - 2 arctan T = 2 arctan(1/T) ≤ 2/T`; the factor `1/(2π) ≤ 1` is dropped.
-/

namespace Trunc700

open ArcsZS ArcsZSPlan ArcsZSRoute Complex MeasureTheory

/-- `n ↦ (n + 1)^(-σ)` is summable for `σ > 1`. -/
lemma summable_shift {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
  have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := Real.summable_nat_rpow.mpr (by linarith)
  have h1 := (summable_nat_add_iff 1).mpr h0
  refine h1.congr ?_
  intro n
  push_cast
  rfl

/-- The real series: `∑' n, (n + 1)^(-σ) ≤ 1 + 1/(σ - 1)` for `σ > 1`. -/
lemma tsum_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  rw [(summable_shift hσ).tsum_eq_zero_add]
  have hfirst : ((((0 : ℕ) : ℝ) + 1) ^ (-σ)) = 1 := by simp
  rw [hfirst]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici, Nat.cast_one] at ha hb
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-σ)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hnn : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ (fun x : ℝ => x ^ (-σ)) t := by
    intro t ht
    simp only [Set.mem_Ioi, Nat.cast_one] at ht
    exact Real.rpow_nonneg (by linarith) _
  have key := AntitoneOn.tsum_comp_add_le_integral 1 hanti hint hnn
  have hval : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-σ) = 1 / (σ - 1) := by
    rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    have hne : (-σ + 1) ≠ 0 := by linarith
    have hne' : (σ - 1) ≠ 0 := by linarith
    field_simp
    ring
  have heq : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-σ) =
      ∑' n : ℕ, (fun x : ℝ => x ^ (-σ)) ((n + 1 + 1 : ℕ) : ℝ) := by
    congr 1
    ext n
    push_cast
    ring_nf
  have key' : ∑' n : ℕ, (fun x : ℝ => x ^ (-σ)) ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 / (σ - 1) := by
    rw [← hval]
    exact key
  linarith [key', heq]

/-- `‖ζ(s)‖ ≤ 1 + 1/(Re s - 1)` for `Re s > 1` (the absolute series). -/
lemma norm_zeta_le {s : ℂ} (hs : 1 < s.re) : ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le,
      one_div]
  have hsum : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ s‖) := by
    simp_rw [hterm]
    exact summable_shift hs
  calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by simp_rw [hterm]
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_le hs

/-- `π - 2 arctan T ≤ 2/T` for `T > 0`. -/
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

/-- `∫_{(-T,T]ᶜ} (1+t²)⁻¹ dt = π - 2 arctan T`. -/
lemma integral_compl_inv_one_add_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ = Real.pi - 2 * Real.arctan T := by
  have hS : ∫ t in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹ = 2 * Real.arctan T := by
    rw [← intervalIntegral.integral_of_le (by linarith), integral_inv_one_add_sq, Real.arctan_neg]
    ring
  have := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, hS] at this
  linarith

set_option maxHeartbeats 800000 in
/-- **Truncation** (n39) from **KernelDom** (n36). -/
theorem main (hK : KernelDom) : Truncation := by
  intro α h y u T hα1 hα2 hh0 hh1 hy hT
  set Z : ℝ := 1 + 1 / (α - 1) with hZ
  have hZpos : 0 < Z := by
    have : 0 < 1 / (α - 1) := by apply div_pos one_pos; linarith
    linarith
  set C : ℝ := Z * y ^ α * (16 / h) with hC
  have hCnn : 0 ≤ C := by positivity
  set f : ℝ → ℂ := fun t => F h y u ((α : ℂ) + (t : ℂ) * I) with hf
  -- the pointwise bound `‖F(α+it)‖ ≤ C (1+t²)⁻¹`
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t
    have h1 : ‖riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I)‖ ≤ Z := by
      have hre : ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I).re = α := by simp
      have := norm_zeta_le (s := (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) (by rw [hre]; exact hα1)
      rw [hre] at this
      exact this
    have h2 : ‖(y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I)‖ = y ^ α := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    have h3 : ‖ker h ((α : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2)) :=
      hK h α t hh0 hh1 (by linarith) hα2
    have hft : f t = riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) *
        (y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I) * ker h ((α : ℂ) + (t : ℂ) * I) := rfl
    rw [hft, norm_mul, norm_mul, h2]
    have hpos1 : 0 < 1 + t ^ 2 := by positivity
    have h16 : 16 / (h * (1 + t ^ 2)) = (16 / h) * (1 + t ^ 2)⁻¹ := by
      field_simp
    calc ‖riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I)‖ * y ^ α *
          ‖ker h ((α : ℂ) + (t : ℂ) * I)‖ ≤ Z * y ^ α * (16 / (h * (1 + t ^ 2))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = C * (1 + t ^ 2)⁻¹ := by rw [h16, hC]; ring
  -- continuity of the integrand
  have hcont : Continuous f := by
    have hlin : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I) := by fun_prop
    have hz : Continuous (fun t : ℝ => riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hne : (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I ≠ 1 := by
        intro heq
        have := congrArg Complex.re heq
        simp at this
        linarith
      have hc : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) (x := t)
        (differentiableAt_riemannZeta hne).continuousAt hc.continuousAt
    have hy' : Continuous (fun t : ℝ => (y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I)) :=
      hlin.const_cpow (Or.inl (by exact_mod_cast hy.ne'))
    have hk : Continuous (fun t : ℝ => ker h ((α : ℂ) + (t : ℂ) * I)) :=
      Exact697.ker_cont hh0 (by linarith)
    exact (hz.mul hy').mul hk
  -- integrability
  have hg : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  have hint : Integrable f :=
    hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  -- the difference is the integral over the complement of `(-T, T]`
  have hsplit : (∫ t : ℝ, f t) - vert α h y u T = ∫ t in (Set.Ioc (-T) T)ᶜ, f t := by
    have hv : vert α h y u T = ∫ t in Set.Ioc (-T) T, f t := by
      unfold vert
      rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hv, ← integral_add_compl (measurableSet_Ioc) hint]
    ring
  -- the tail bound
  have htail : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ C * (Real.pi - 2 * Real.arctan T) := by
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, C * (1 + t ^ 2)⁻¹ :=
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
  have hT2 : C * (Real.pi - 2 * Real.arctan T) ≤ C * (2 / T) := mul_le_mul_of_nonneg_left harc hCnn
  have hfinal : C * (2 / T) = 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) := by
    rw [hC, hZ]
    field_simp
    ring
  calc 1 / (2 * Real.pi) * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖
        ≤ 1 * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ ≤ C * (2 / T) := by rw [one_mul]; linarith
    _ = 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) := hfinal

end Trunc700
end


-- 原模块 ZetaRight687
section
/-! Proof of the frozen ArcsZSPlan.ZetaRight, the paper line 1097.
Port of the unit draft stored on graph n31 (SHA-256 646ea5de...),
with all local declarations in a fresh namespace. The frozen definitions
are imported without alteration. The analytic argument proves C=4;
the exact frozen statement uses C=5 and is discharged by main.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Complex Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArcsZetaRight687

def point (σ τ : ℝ) : ℂ := (σ : ℂ) + (τ : ℂ) * I

@[simp] lemma point_re (σ τ : ℝ) : (point σ τ).re = σ := by simp [point]
@[simp] lemma point_im (σ τ : ℝ) : (point σ τ).im = τ := by simp [point]

def psum (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ Icc 1 M, (n : ℂ) ^ (-s)

lemma point_ne_one {σ τ : ℝ} (hτ : 1 ≤ |τ|) : point σ τ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [point_im, one_im] at him
  rw [him, abs_zero] at hτ
  linarith

/-- The existing generic L-series integral bridge specializes to zeta. -/
lemma zeta_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hcount (n : ℕ) : (∑ k ∈ Icc 1 n, (1 : ℂ)) = n := by simp
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    simp only [hcount, Real.rpow_one]
    exact isBigO_iff.mpr ⟨1, Eventually.of_forall (fun n ↦ by simp)⟩
  rw [← LSeries_one_eq_riemannZeta hs]
  simpa only [Pi.one_apply, hcount] using
    LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
      (LSeriesSummable_one_iff.mpr hs) hO

/-- Boundary extension costs only continuity, since the height excludes the pole. -/
lemma extend_to_boundary (C : ℝ)
    (h : ∀ σ τ : ℝ, 1 < σ → 1 ≤ |τ| →
      ‖riemannZeta (point σ τ)‖ ≤ C * Real.log (|τ| + 2)) :
    ∀ σ τ : ℝ, 1 ≤ σ → 1 ≤ |τ| →
      ‖riemannZeta (point σ τ)‖ ≤ C * Real.log (|τ| + 2) := by
  intro σ τ hσ hτ
  have hc : ContinuousAt (fun x : ℝ ↦ ‖riemannZeta (point x τ)‖) σ := by
    apply ContinuousAt.norm
    have hp : ContinuousAt (fun x : ℝ ↦ point x τ) σ := by unfold point; fun_prop
    have hz : ContinuousAt riemannZeta (point σ τ) :=
      (differentiableAt_riemannZeta (point_ne_one (σ := σ) (τ := τ) hτ)).continuousAt
    exact ContinuousAt.comp (f := fun x : ℝ ↦ point x τ) (g := riemannZeta) hz hp
  apply hc.continuousWithinAt.closure_le
    (s := Set.Ioi (1 : ℝ)) (g := fun _ ↦ C * Real.log (|τ| + 2))
    (by simpa only [closure_Ioi, Set.mem_Ici] using hσ)
    continuousWithinAt_const
  intro x hx
  exact h x τ hx hτ

lemma norm_point_le {σ τ : ℝ} (hσ : 0 ≤ σ) :
    ‖point σ τ‖ ≤ σ + |τ| := by
  simpa only [point_re, point_im, abs_of_nonneg hσ] using
    Complex.norm_le_abs_re_add_abs_im (point σ τ)

lemma psum_le_harmonic {s : ℂ} (hs : 1 ≤ s.re) (M : ℕ) :
    ‖psum s M‖ ≤ (harmonic M : ℝ) := by
  calc
    ‖psum s M‖ ≤ ∑ n ∈ Icc 1 M, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        neg_re, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = (harmonic M : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Integrability needed to split the floor integral at a finite cutoff. -/
lemma integrable_floor {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hm : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by fun_prop
  refine (integrableOn_Ioi_rpow_of_lt (show -s.re < -1 by linarith) zero_lt_one).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [norm_mul, norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  calc
    (⌊t⌋₊ : ℝ) * t ^ (-(s + 1)).re ≤ t * t ^ (-(s + 1)).re := by
      exact mul_le_mul_of_nonneg_right (Nat.floor_le ht0.le) (Real.rpow_nonneg ht0.le _)
    _ = t ^ (-s.re) := by
      calc
        t * t ^ (-(s + 1)).re = t ^ (1 : ℝ) * t ^ (-(s + 1)).re := by rw [Real.rpow_one]
        _ = t ^ (1 + (-(s + 1)).re) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (-s.re) := by congr 1; simp

def coef : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1

lemma coef_sum (n : ℕ) : (∑ k ∈ Icc 0 n, coef k) = (n : ℂ) := by
  rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
  simp only [coef, ite_true, zero_add]
  have hc : ∀ k ∈ Icc 1 n, (if k = 0 then (0 : ℂ) else 1) = 1 := by
    intro k hk
    rw [ite_eq_right (by have := (mem_Icc.mp hk).1; omega)]
  rw [sum_congr rfl hc]
  simp

lemma finite_abel {s : ℂ} (hs : 1 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    psum s M = (M : ℂ) ^ (1 - s) +
      s * ∫ t in Set.Ioc (1 : ℝ) M, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (ne_zero_of_re_pos (by linarith))
  have hd (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) M) :
      deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t = -s * (t : ℂ) ^ (-(s + 1)) := by
    have htn : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    calc
      _ = -s * (t : ℂ) ^ (-s - 1) := (hasDerivAt_ofReal_cpow_const htn hs0).deriv
      _ = _ := by rw [show -s - 1 = -(s + 1) by ring]
  have hi : IntegrableOn (deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s))) (Set.Icc (1 : ℝ) M) := by
    apply IntegrableOn.congr_fun
      (f := fun t : ℝ ↦ -s * (t : ℂ) ^ (-(s + 1))) _ (fun t ht ↦ (hd t ht).symm) measurableSet_Icc
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro t ht
    exact continuousWithinAt_const.mul
      (continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
  have ha := sum_mul_eq_sub_integral_mul₀' coef (by simp [coef]) M
    (fun t ht ↦ (hasDerivAt_ofReal_cpow_const (by linarith [ht.1]) hs0).differentiableAt) hi
  have hsum : (∑ k ∈ Icc 0 M, (k : ℂ) ^ (-s) * coef k) = psum s M := by
    rw [← insert_Icc_add_one_left_eq_Icc M.zero_le, sum_insert (by simp)]
    simp only [coef, ite_true, mul_zero, zero_add]
    apply sum_congr rfl
    intro k hk
    rw [ite_eq_right (by have := (mem_Icc.mp hk).1; omega), mul_one]
  simp only [Complex.ofReal_natCast] at ha
  rw [hsum, coef_sum] at ha
  have heq : (∫ t in Set.Ioc (1 : ℝ) M,
      deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, coef k) =
      -s * ∫ t in Set.Ioc (1 : ℝ) M, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t ⟨ht.1.le, ht.2⟩, coef_sum]
    ring
  rw [heq] at ha
  rw [ha, neg_mul, sub_neg_eq_add]
  congr 1
  rw [show (1 : ℂ) - s = -s + 1 by ring,
    Complex.cpow_add _ _ (by exact_mod_cast (show M ≠ 0 by omega)), Complex.cpow_one]

def errorIntegrand (s : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) - (⌊t⌋₊ : ℂ)) * (t : ℂ) ^ (-(s + 1))

lemma error_norm_le {s : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    ‖errorIntegrand s t‖ ≤ t ^ (-(s.re + 1)) := by
  by_cases ht0 : t = 0
  · subst t
    simp only [errorIntegrand, Nat.floor_zero, Nat.cast_zero, Complex.ofReal_zero,
      sub_self, zero_mul, norm_zero]
    exact Real.rpow_nonneg (by norm_num) _
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hn : ‖(t : ℂ) - (⌊t⌋₊ : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  rw [errorIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simpa only [neg_re, add_re, one_re, one_mul] using
    mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ht (-(s + 1)).re)

lemma integrable_error {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (errorIntegrand s) (Set.Ioi m) := by
  have hmeas : Measurable (errorIntegrand s) := by unfold errorIntegrand; fun_prop
  refine (integrableOn_Ioi_rpow_of_lt (show -(s.re + 1) < -1 by linarith) hm).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact error_norm_le (le_of_lt (hm.trans ht))

lemma mul_cpow (s : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
  rw [show -s = 1 + -(s + 1) by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]

/-- Explicit cutoff formula, obtained from the existing L-series integral. -/
lemma cutoff_formula {s : ℂ} (hs : 1 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    riemannZeta s = psum s M + (M : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ t in Set.Ioi (M : ℝ), errorIntegrand s t := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMr
  let F : ℝ → ℂ := fun t ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hF : IntegrableOn F (Set.Ioi 1) := integrable_floor hs
  have hsplit : (∫ t in Set.Ioi (1 : ℝ), F t) =
      (∫ t in Set.Ioc (1 : ℝ) M, F t) + (∫ t in Set.Ioi (M : ℝ), F t) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF.mono_set Set.Ioc_subset_Ioi_self) (hF.mono_set (Set.Ioi_subset_Ioi hMr)),
      Set.Ioc_union_Ioi_eq_Ioi hMr]
  have htail : (∫ t in Set.Ioi (M : ℝ), F t) =
      (M : ℂ) ^ (1 - s) / (s - 1) - ∫ t in Set.Ioi (M : ℝ), errorIntegrand s t := by
    have hpow : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp only [neg_re]; linarith) hM0
    have he : IntegrableOn (errorIntegrand s) (Set.Ioi (M : ℝ)) :=
      integrable_error (by linarith) hM0
    have hid : (∫ t in Set.Ioi (M : ℝ), F t) =
        (∫ t in Set.Ioi (M : ℝ), (t : ℂ) ^ (-s)) -
          ∫ t in Set.Ioi (M : ℝ), errorIntegrand s t := by
      rw [← integral_sub hpow he]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [F, errorIntegrand]
      rw [← mul_cpow s (hM0.trans ht)]
      ring
    rw [hid, integral_Ioi_cpow_of_lt (by simp only [neg_re]; linarith) hM0]
    congr 1
    rw [show -s + 1 = 1 - s by ring, show 1 - s = -(s - 1) by ring]
    exact neg_div_neg_eq _ _
  have hz := zeta_floor hs
  change riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), F t at hz
  rw [hsplit, htail] at hz
  have hp := finite_abel hs hM
  change psum s M = (M : ℂ) ^ (1 - s) + s * ∫ t in Set.Ioc (1 : ℝ) M, F t at hp
  have hs1 : s - 1 ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  rw [hz, hp]
  field_simp
  ring

lemma error_integral_bound {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 0 < m) :
    ‖∫ t in Set.Ioi m, errorIntegrand s t‖ ≤ m ^ (-s.re) / s.re := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi m) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hm
  calc
    _ ≤ ∫ t in Set.Ioi m, t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact error_norm_le (le_of_lt (hm.trans ht))
    _ = m ^ (-s.re) / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hm]
      rw [show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]

lemma pole_bound {σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 1 ≤ |τ|) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1)‖ ≤ 1 := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMr
  have hd : |τ| ≤ ‖point σ τ - 1‖ := by simpa using Complex.abs_im_le_norm (point σ τ - 1)
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0]
  apply (div_le_one (show 0 < ‖point σ τ - 1‖ by linarith)).mpr
  calc
    (M : ℝ) ^ (1 - point σ τ).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hMr (by simp; linarith)
    _ ≤ ‖point σ τ - 1‖ := hτ.trans hd

lemma remainder_bound {σ τ : ℝ} (hσ : 1 ≤ σ) {M : ℕ}
    (hM : |τ| + 1 ≤ (M : ℝ)) :
    ‖point σ τ‖ * ((M : ℝ) ^ (-σ) / σ) ≤ 1 := by
  have hσ0 : 0 < σ := by linarith
  have hMr : (1 : ℝ) ≤ M := by linarith [abs_nonneg τ]
  have hM0 : (0 : ℝ) < M := by linarith
  have hp : (M : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  calc
    _ ≤ (σ + |τ|) * ((M : ℝ) ^ (-1 : ℝ) / σ) := by
      apply mul_le_mul (norm_point_le hσ0.le)
        (div_le_div_of_nonneg_right hp hσ0.le)
        (div_nonneg (Real.rpow_nonneg hM0.le _) hσ0.le)
      positivity
    _ = (σ + |τ|) / (σ * M) := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 := by
      apply (div_le_one (mul_pos hσ0 hM0)).mpr
      have hpM := mul_le_mul_of_nonneg_left hM hσ0.le
      have hστ := mul_nonneg (sub_nonneg.mpr hσ) (abs_nonneg τ)
      nlinarith

lemma log_height_one {t : ℝ} (ht : 1 ≤ t) : 1 ≤ Real.log (t + 2) := by
  apply (Real.le_log_iff_exp_le (show 0 < t + 2 by linarith)).mpr
  exact Real.exp_one_lt_three.le.trans (by linarith)

/-- Strict half-plane estimate. The cutoff is uniform in the real part. -/
lemma right_strict (σ τ : ℝ) (hσ : 1 < σ) (hτ : 1 ≤ |τ|) :
    ‖riemannZeta (point σ τ)‖ ≤ 4 * Real.log (|τ| + 2) := by
  let M : ℕ := ⌊|τ|⌋₊ + 2
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hMlower : |τ| + 1 ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.lt_floor_add_one |τ|]
  have hMupper : (M : ℝ) ≤ |τ| + 2 := by
    dsimp [M]
    push_cast
    linarith [Nat.floor_le (abs_nonneg τ)]
  have he : ‖point σ τ‖ * ‖∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t‖ ≤ 1 := by
    calc
      _ ≤ ‖point σ τ‖ * ((M : ℝ) ^ (-σ) / σ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [point_re] using error_integral_bound
          (s := point σ τ) (by simp; linarith) hM0
      _ ≤ 1 := remainder_bound hσ.le hMlower
  calc
    ‖riemannZeta (point σ τ)‖ =
        ‖psum (point σ τ) M + (M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1) -
          point σ τ * ∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t‖ := by
      rw [cutoff_formula (s := point σ τ) (by simp [hσ]) hM]
    _ ≤ ‖psum (point σ τ) M‖ +
        ‖(M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1)‖ +
          ‖point σ τ‖ * ‖∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t‖ := by
      have hn := norm_add_le (psum (point σ τ) M)
        ((M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1))
      have ht := norm_sub_le
        (psum (point σ τ) M + (M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1))
        (point σ τ * ∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t)
      rw [norm_mul] at ht
      linarith
    _ ≤ (harmonic M : ℝ) + 1 + 1 :=
      add_le_add (add_le_add (psum_le_harmonic (by simp; linarith) M)
        (pole_bound hσ.le hτ hM)) he
    _ ≤ Real.log (|τ| + 2) + 3 := by
      have hh := harmonic_le_one_add_log M
      have hl := Real.log_le_log hM0 hMupper
      linarith
    _ ≤ 4 * Real.log (|τ| + 2) := by linarith [log_height_one hτ]

/-- A stronger C=4 estimate on the entire required range. -/
theorem right (σ τ : ℝ) (hσ : 1 ≤ σ) (hτ : 1 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 4 * Real.log (|τ| + 2) :=
  extend_to_boundary 4 right_strict σ τ hσ hτ

theorem right_five (σ τ : ℝ) (hσ : 1 ≤ σ) (hτ : 1 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 5 * Real.log (|τ| + 2) := by
  have h := right σ τ hσ hτ
  have hl := log_height_one hτ
  linarith

/-- Exact closed statement filed on n14, with no additional hypotheses. -/
theorem main : ArcsZSPlan.ZetaRight := by
  intro σ τ hσ hτ
  exact right_five σ τ hσ hτ


end ArcsZetaRight687
end


-- 原模块 AuditZS
section
/-!
Outside audit of ZetaSum. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditZS

theorem n9 : ArcsZSR.RectInv := P677R.rectInv_holds
theorem n16 : ArcsZSF.FordAbs := P677F.fordAbs_holds
theorem n18 : ArcsZSF.FordUniform := P677F.fordUniform_holds
theorem n15 : ArcsZSPlan.Dual := DualProof689.dual
theorem n24 : ArcsZSPlan.Sep := SepGateF692.sep
theorem n25 : ArcsZSPlan.ClassBound := ZsCB684.classBound_of n15 n24
theorem n27 : ArcsZSPlan.S2Arith := S2ArithGateF693.s2arith
theorem n10 : ArcsZS.S2 := ZsS2C684.s2_of n25 n27
theorem n14 : ArcsZSPlan.ZetaRight := ArcsZetaRight687.main
theorem n13 : ArcsZSPlan.Small := ZsSmall688.small
theorem n33 : ArcsZSRoute.SmoothErr := SmoothErr702.main
theorem n35 : ArcsZSRoute.MellinW := MellinW698.main
theorem n36 : ArcsZSRoute.KernelDom := KernelDom698.main
theorem n37 : ArcsZSRoute.ExactSmoothed := Exact697.main n35 n36
theorem n39 : ArcsZSRoute.Truncation := Trunc700.main n36
theorem n40 : ArcsZSRoute.Shift := ZsShift695.shift
theorem n41 : ArcsZSRoute.LeftBound := LeftBound703.main n36
theorem n42 : ArcsZSRoute.HorizBound := HorizBound703.main n36
theorem n43 : ArcsZSRoute.ZetaContour := ZsContour695.zetaContour
theorem n44 : ArcsZSRoute.Params := Params699.params
theorem n46 : ArcsZSRoute.LargeU := ZsLargeU695.largeU_of n33 n37 n39 n40 n41 n42 n43 n44
theorem n47 : ArcsZSRoute.Assembly := AsmF696.assembly
theorem n8 : ArcsZS.Z := ZsRoot695.root n13 n14 n46 n47
theorem n17 : ArcsZSPlan.Pins := ArcsPins701.main
theorem n19 : ArcsZSPlan.FordOne := ArcsFordOne701.main
theorem n22 : ArcsZSPlan.NonVacS2 := NVS2F704.nonVacS2
theorem n29 : ArcsZSPlan.Plan := ArcsZSPlan706.plan n13 n14 n15 n17 n19 n22 n24 n25 n27

end AuditZS
end


-- 原模块 AuditArcs
section
/-!
Composition of the audits of MeanValue and ZetaSum.

* `s2body`: the second claim of lem:sparse, from the audited first claim (`AuditMV.n6`), with no hypothesis
 other than the constants of lem:zetasum it is stated for.
* `zbody_of_ford`: lem:zetasum from Ford's Theorem 1 (`FordZeta`, the named input).
* `sparse_of_ford`: from `FordZeta`, constants `cz > 0`, `Cz`, `x1` with `ZAt (1/6) 2 cz Cz x1`, which are what
 `s2body` takes. So lem:sparse holds in full modulo Ford.
-/

namespace AuditArcs

theorem s2body : ArcsZS.S2Body := AuditZS.n10 AuditMV.n6

theorem zbody_of_ford : ArcsZS.FordZeta → ArcsZS.ZBody := AuditZS.n8

theorem sparse_of_ford (hF : ArcsZS.FordZeta) :
    ∃ cz Cz x1 : ℝ, 0 < cz ∧ ArcsZS.ZAt (1 / 6) 2 cz Cz x1 := by
  obtain ⟨c, C, x0, hc, h⟩ := zbody_of_ford hF (1 / 6) 2 (by norm_num) (by norm_num)
  exact ⟨c, C, x0, hc, h⟩

end AuditArcs
end

#print axioms AuditMV.n6
#print axioms AuditArcs.s2body
#print axioms AuditArcs.zbody_of_ford
#print axioms AuditArcs.sparse_of_ford
