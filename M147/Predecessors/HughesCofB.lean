module

public import Predecessors.HughesCofA
public import Predecessors.HughesMertens

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- Cof2PrimeBounds1086
section
namespace Cof2PrimeBounds1086
open Finset Real

/-- The prime 2 and the band above 2 partition the primes up to y. -/
theorem harmonic_band (y : ℝ) (hy : 2 ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) =
      1 / 2 + Band.Vsum (log y / log 2) (log 2) := by
  have hl : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have he : exp (log y / log 2 * log 2) = y := by
    rw [div_mul_cancel₀ _ hl, exp_log (by linarith)]
  unfold Band.Vsum
  rw [he, exp_log (by norm_num : (0 : ℝ) < 2)]
  have hs : Nat.primesLE ⌊y⌋₊ = insert 2
      ((range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < (p : ℝ))) := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hp, hprime⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hp, hprime, by
          exact_mod_cast (lt_of_le_of_ne hprime.two_le (Ne.symm h2))⟩
    · rintro (rfl | ⟨hp, hprime, _⟩)
      · exact ⟨(Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ y)).mpr hy, Nat.prime_two⟩
      · exact ⟨hp, hprime⟩
  rw [hs, sum_insert (by simp)]
  norm_num

/-- The band estimate gives a constant uniform over every real y >= 2. -/
theorem harmonic_upper (hf : MertensV3.First) (ha : MertensV3.PartialSummation) :
    ∃ D : ℝ, ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) ≤ log (log y) + D := by
  obtain ⟨C, _, hC⟩ := ha.2.2 hf
  refine ⟨1 / 2 - log (log 2) + C / log 2, fun y hy => ?_⟩
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hl : log 2 ≤ log y := log_le_log (by norm_num) hy
  have hc : 1 ≤ log y / log 2 := (le_div_iff₀ hl2).2 (by simpa using hl)
  have hh := (abs_le.mp (hC (log y / log 2) hc (log 2) le_rfl)).2
  rw [harmonic_band y hy, log_div (by linarith : log y ≠ 0) hl2.ne'] at *
  linarith

/-- Exact telescoping includes the empty case M = 0. -/
theorem telescope (M : ℕ) :
    (∑ n ∈ Icc 1 M, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹)) =
      1 - ((M : ℝ) + 1)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Summing the positive quadratic correction over primes costs at most 1. -/
theorem correction_sum (y : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
  have ht (p : ℕ) (hp : 2 ≤ p) :
      1 / ((p : ℝ) * ((p : ℝ) - 1)) =
        ((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹ := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  have he : (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        (((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹) := by
    apply sum_congr rfl
    intro p hp
    exact ht p (Nat.mem_primesLE.mp hp).2.two_le
  rw [he]
  have hs : (Nat.primesLE ⌊y⌋₊).image (fun p => p - 1) ⊆ Icc 1 ⌊y⌋₊ := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨by have := hprime.two_le; omega, by omega⟩
  have hi : Set.InjOn (fun p : ℕ => p - 1) (Nat.primesLE ⌊y⌋₊ : Set ℕ) := by
    intro p hp q hq heq
    change p - 1 = q - 1 at heq
    have := (Nat.mem_primesLE.mp hp).2.two_le
    have := (Nat.mem_primesLE.mp hq).2.two_le
    omega
  rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) hi]
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro n hn _
      have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hn').mpr (by linarith))
    _ ≤ 1 := by
      rw [telescope]
      have : 0 ≤ ((⌊y⌋₊ : ℝ) + 1)⁻¹ := by positivity
      linarith

/-- A pointwise exponential majorant of an Euler factor. -/
theorem factor_upper (p : ℝ) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ exp (p⁻¹ + 1 / (p * (p - 1))) := by
  have hpi : p⁻¹ ≤ 1 / 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
  have hpos : 0 < (1 - p⁻¹)⁻¹ := inv_pos.mpr (by linarith)
  apply (log_le_iff_le_exp hpos).mp
  have hh := log_le_sub_one_of_pos hpos
  have he : (1 - p⁻¹)⁻¹ - 1 = p⁻¹ + 1 / (p * (p - 1)) := by
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    <;> ring
  linarith

/-- Uses exactly the two frozen Mertens statements, in the displayed order. -/
theorem primeBounds (hf : MertensV3.First) (ha : MertensV3.PartialSummation) :
    Cof2Plan.PrimeBounds := by
  obtain ⟨D, hD⟩ := harmonic_upper hf ha
  constructor
  · refine ⟨D, fun y hy => ?_⟩
    simpa only [Nat.primesLE_eq_filter_Icc_one] using hD y (by linarith)
  · refine ⟨exp (D + 1), fun y hy => ?_⟩
    have hl : 0 < log y := log_pos (by linarith)
    have hb : (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹)⁻¹) ≤
        exp ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) +
          ∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← Finset.sum_add_distrib, Real.exp_sum]
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp'
        exact inv_nonneg.mpr (by linarith)
      · intro p hp
        exact factor_upper p (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le)
    have hc := correction_sum y
    have hd := hD y (by linarith)
    have he : exp (log (log y) + D + 1) = exp (D + 1) * log y := by
      rw [show log (log y) + D + 1 = (D + 1) + log (log y) by ring,
        exp_add, exp_log hl]
    have hu : (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹)⁻¹) ≤ exp (D + 1) * log y :=
      hb.trans ((Real.exp_le_exp.mpr (by simpa only [one_div] using (show
        (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) +
          (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            log (log y) + D + 1 by linarith))).trans_eq he)
    simpa only [Nat.primesLE_eq_filter_Icc_one, one_div] using hu

end Cof2PrimeBounds1086
end


-- Cof2T12
section
/-!
# Cof2T12: the split of `Cof2Plan.T12TypeI` into gate-sized statements (Cofactor2)

Imports the frozen `Cof2Plan` (and through it `Cof2Defs` and the chain). Fresh namespace `Cof2T12`. Only
definitions and closed `Prop`s; no proofs. `L = log x`, `Q = ⌊x^{9/20}⌋`, `R0 = L^{B1}`, `cA = 2𝔞 + 1`.

With `N = 𝔞n + ν` and `y` coprime to `2𝔞|ν|`: `y ∣ n ⟺ N ≡ ν (mod y)`, so `TI 1 W` is `∑_y W_y ∑_{N ≡ ν (y)}`
over `N ∈ [𝔞(⌊x⌋+1) + ν, 𝔞⌊2x⌋ + ν]` of `𝔉(N) g(N)`, `g(N) = 1_{N ≡ ν (𝔞)} 1_{((N-ν)/𝔞, 2𝔞ν) = 1}` periodic mod
`m = 2𝔞²|ν|`; splitting `N = ah` by the classes of `a`, `h` mod `m` gives at most `m²` data of Lemma lem:typeI
with the SAME `ν` and `W`, and `MT 1 W R0` splits the same way into `TMain`s.

* `TIAdm`, `TIUnif` : the hypotheses of `TypeI.TypeIBody` at `k = 3` on one datum, and the uniform bound over them.
* `WOK` : a real weight supported on `y` coprime to `2𝔞|ν|` with `|W_y| ≤ τ_3(y) L^3`.
* `T12Wrap` : `TypeIBody → VIn →` ONE `C2` (chosen first) with `TIUnif ... (Ct x L^{C2} R0^{-1/3})` on the bands.
* `T12Classes` : `WOK W → TIUnif B0 → ‖TI 1 W − MT 1 W R0‖ ≤ Ncl B0` (class transport, exact up to the count).
* `T12Log` : the same for `lam = log`: `log n = log a + log h − log 𝔞 − log(N/(𝔞n))`, three unit forms after division
 by `2L` and an error `≪ R0² x^{o(1)}`; conclusion `≤ (Nlog Ct + Ce) x L^{C2+1} R0^{-1/3}`.
* `T12Weights` : `W1a`, `W1`, `W2` and `Wmod w` (`L ≤ w ≤ Z`) are `WOK` for large `x` (`Wmod` uses the Mertens bound).
-/

namespace Cof2T12

open Dirty EngineEnd Finset Cof2Plan

/-- The hypotheses of `TypeI.TypeIBody` at `k = 3` on one datum `(ξ', γ', W', lo, hi)` with the given `ν`,
`cA = 2𝔞 + 1`. -/
def TIAdm (x : ℝ) (fa : ℕ) (ν : ℤ) (ξ' γ' W' : ℕ → ℂ) (lo hi : ℕ) : Prop :=
  (∀ n : ℕ, ‖ξ' n‖ ≤ 1) ∧ (∀ n : ℕ, ‖γ' n‖ ≤ 1) ∧ 1 ≤ lo ∧ (hi : ℝ) ≤ (2 * (fa : ℝ) + 1) * x ∧
    (∀ y : ℕ, W' y ≠ 0 → Nat.Coprime y ν.natAbs) ∧
    (∀ y : ℕ, ‖W' y‖ ≤ (TypeI.tau 3 y : ℝ) * Real.log x ^ (3 : ℝ))

/-- The uniform Type I bound over all admissible data: `‖TLeft − TMain‖ ≤ B0`, `Q = ⌊x^{9/20}⌋`. -/
def TIUnif (X : Data) (x : ℝ) (fa : ℕ) (ν : ℤ) (R0 B0 : ℝ) : Prop :=
  ∀ (ξ' γ' W' : ℕ → ℂ) (lo hi : ℕ), TIAdm x fa ν ξ' γ' W' lo hi →
    ‖TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ W' ν ξ' γ' lo hi -
        TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ W' ν ξ' γ' lo hi R0‖ ≤ B0

/-- A real weight fit for the class transport: `W_y ≠ 0 → (y, 2𝔞|ν|) = 1`, and `|W_y| ≤ τ_3(y) L^3`. -/
def WOK (x : ℝ) (fa : ℕ) (ν : ℤ) (W : ℕ → ℝ) : Prop :=
  (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y (M0 fa ν)) ∧
    (∀ y : ℕ, |W y| ≤ (TypeI.tau 3 y : ℝ) * Real.log x ^ (3 : ℝ))

/-- The generic `k = 3` wrapper of Lemma lem:typeI on the bands of `Cof2Body` (`f = L^{C_♭}`, `R0 = L^{B1} ≤ f^{1/10}`):
ONE exponent `C2`, chosen before every stage parameter. -/
def T12Wrap : Prop :=
  TypeI.TypeIBody → EngineAsm.VIn →
  ∃ C2 : ℝ, ∀ (c κ θ : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
    1 ≤ K0 → 0 ≤ B1 → ∀ Cflat : ℝ, 0 < Cflat → 10 * B1 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ct x0 : ℝ, 0 ≤ Ct ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0), BandHyp c θ Cflat x X →
        TIUnif X x fa ν (Real.log x ^ B1)
          (Ct * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)))

/-- The class transport for `lam = 1`: at most `Ncl` (`≤ (2𝔞²|ν|)²`) data of Lemma lem:typeI. -/
def T12Classes : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ν ≠ 0 → ∃ Ncl x0 : ℝ, 0 ≤ Ncl ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ (X : Data) (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (R0 B0 : ℝ),
      (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → WOK x fa ν W → TIUnif X x fa ν R0 B0 →
        ‖TI X ξ γ fa ν x (fun _ => 1) W - MT X ξ γ fa ν x (fun _ => 1) W R0‖ ≤ Ncl * B0

/-- The log forms for `lam = log`, with the error terms of both `TI` and `MT` absorbed in `Ce`. -/
def T12Log : Prop :=
  ∀ (c κ θ C2 B1 : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ B1 → 1 ≤ fa →
    1 ≤ K0 → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Nlog Ce x0 : ℝ, 0 ≤ Nlog ∧ 0 ≤ Ce ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (Ct : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → WOK x fa ν W → 0 ≤ Ct →
          TIUnif X x fa ν (Real.log x ^ B1)
            (Ct * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) →
          ‖TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) W -
              MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) W (Real.log x ^ B1)‖ ≤
            (Nlog * Ct + Ce) * x * Real.log x ^ (C2 + 1) * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))

/-- The four weights are `WOK` for large `x` (`Wmod w` for `L ≤ w ≤ Z`). -/
def T12Weights : Prop :=
  ∀ (κ : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → 1 ≤ fa → ν ≠ 0 → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    WOK x fa ν (W1a x κ fa ν) ∧ WOK x fa ν (W1 x κ fa ν) ∧ WOK x fa ν (W2 x κ fa ν) ∧
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) → WOK x fa ν (Wmod x fa ν w)

end Cof2T12
end


-- T12CL1100
section
/-!
# unit: Lean proofs of `Cof2T12.T12Classes` (n93) and `Cof2T12.T12Log` (n106)

Fresh module `T12CL1100`, fresh namespace `Cof2T12P1100`; imports the frozen `Cof2T12` by name and
restates none of its definitions. Follows the written proof n121:

* the mask `good N` (`N - ν = 𝔞 w`, `w` coprime to `M0 = 2𝔞|ν|`) is periodic modulo `mm = 𝔞 · M0`;
* `G(N) 𝔉(N) = ∑_{(s,t) < mm} Fb (ξ_{st}) (γ_t) N` with `ξ_{st}(b) = e(s,t) 1_{b ≡ s} sig ξ(b)`,
 `γ_t(h) = 1_{h ≡ t} γ(h)` (all `mm²` residue pairs, tuple multiplicities kept);
* the affine transport `n ↦ 𝔞n + ν` between `[k1, k2]` (coprime to `M0`) and `[𝔞k1+ν, 𝔞k2+ν]` (masked);
* hence `∑_{k1 ≤ n ≤ k2} z_n = ∑_{(s,t)} (TLeft − TMain)`, bounded by `mm² B0` through `TIUnif`;
* `TI lam − MT lam = ∑_n lam(n) z_n` for every `lam`, and the Abel inequality with prefix sums for `lam = log`.

Constants: `Ncl = mm²`, `x0 = |ν| + 2` (n93); `Nlog = 4 mm²`, `Ce = 0`, `x0 = |ν| + 2` (n106).
-/

namespace Cof2T12P1100

open Dirty EngineEnd Finset Cof2Plan Cof2T12

/-- `‖sig ξ n‖ ≤ 1` for unit `ξ`. -/
theorem sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)

/-- The modulus `mm = 𝔞 · M0 = 2𝔞²|ν|`. -/
def mm (fa : ℕ) (ν : ℤ) : ℕ := fa * M0 fa ν

/-- The mask: `N - ν = 𝔞 w` with `w` coprime to `M0`. -/
def good (fa : ℕ) (ν : ℤ) (N : ℕ) : Prop :=
  ∃ w : ℤ, (N : ℤ) - ν = (fa : ℤ) * w ∧ IsCoprime w ((M0 fa ν : ℕ) : ℤ)

theorem good_mod (fa : ℕ) (ν : ℤ) (N : ℕ) : good fa ν (N % mm fa ν) ↔ good fa ν N := by
  have key := Nat.mod_add_div N (mm fa ν)
  generalize N % mm fa ν = r at key ⊢
  generalize N / mm fa ν = q at key
  have hN : (N : ℤ) = (r : ℤ) + (fa : ℤ) * (((M0 fa ν : ℕ) : ℤ) * (q : ℤ)) := by
    rw [← key]; unfold mm; push_cast; ring
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨w + ((M0 fa ν : ℕ) : ℤ) * (q : ℤ), ?_, ?_⟩
    · rw [hN]; linear_combination hw
    · exact IsCoprime.add_mul_left_left_iff.mpr hc
  · rintro ⟨w, hw, hc⟩
    refine ⟨w + ((M0 fa ν : ℕ) : ℤ) * (-(q : ℤ)), ?_, ?_⟩
    · rw [hN] at hw; linear_combination hw
    · exact IsCoprime.add_mul_left_left_iff.mpr hc

/-- `N(n) = 𝔞n + ν` as a natural (the frozen `.toNat`). -/
def Nn (fa : ℕ) (ν : ℤ) (n : ℕ) : ℕ := ((fa : ℤ) * (n : ℤ) + ν).toNat

theorem Nn_cast (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (n : ℕ) (hn : ν.natAbs < n) :
    ((Nn fa ν n : ℕ) : ℤ) = (fa : ℤ) * n + ν := by
  unfold Nn
  apply Int.toNat_of_nonneg
  have h1 : (n : ℤ) ≤ (fa : ℤ) * n := by
    have h0 : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    have h00 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h2 : -(ν.natAbs : ℤ) ≤ ν := by
    rw [Int.natCast_natAbs]; exact neg_abs_le ν
  have h3 : (ν.natAbs : ℤ) < n := by exact_mod_cast hn
  linarith

theorem good_affine (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (n N : ℕ) (hN : (N : ℤ) = (fa : ℤ) * n + ν) :
    good fa ν N ↔ Nat.Coprime n (M0 fa ν) := by
  constructor
  · rintro ⟨w, hw, hc⟩
    have hfa0 : (fa : ℤ) ≠ 0 := by exact_mod_cast (show fa ≠ 0 by omega)
    have hwn : w = (n : ℤ) := by
      have : (fa : ℤ) * w = (fa : ℤ) * n := by rw [← hw, hN]; ring
      exact mul_left_cancel₀ hfa0 this
    subst hwn
    exact Nat.isCoprime_iff_coprime.mp hc
  · intro hc
    exact ⟨n, by rw [hN]; ring, Nat.isCoprime_iff_coprime.mpr hc⟩

theorem Nn_mono (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (a b : ℕ) (ha : ν.natAbs < a) (hab : a ≤ b) :
    Nn fa ν a ≤ Nn fa ν b := by
  have ea := Nn_cast fa ν hfa a ha
  have eb := Nn_cast fa ν hfa b (by omega)
  have : ((Nn fa ν a : ℕ) : ℤ) ≤ ((Nn fa ν b : ℕ) : ℤ) := by
    rw [ea, eb]
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    have h0 : (0 : ℤ) ≤ fa := Nat.cast_nonneg fa
    nlinarith
  exact_mod_cast this

open Classical in
/-- The affine transport between the masked `N`-interval and the coprime `n`-interval. -/
theorem transport (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (k1 k2 : ℕ) (hk1 : ν.natAbs < k1) (hk12 : k1 ≤ k2)
    (φ : ℕ → ℂ) :
    ∑ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2), (if good fa ν N then φ N else 0) =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then φ (Nn fa ν n) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hfa0 : (fa : ℤ) ≠ 0 := by exact_mod_cast (show fa ≠ 0 by omega)
  have hinj : Set.InjOn (Nn fa ν) ↑((Icc k1 k2).filter (fun n => Nat.Coprime n (M0 fa ν))) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    have h1 := Nn_cast fa ν hfa a (by omega)
    have h2 := Nn_cast fa ν hfa b (by omega)
    have h3 : ((Nn fa ν a : ℕ) : ℤ) = ((Nn fa ν b : ℕ) : ℤ) := by rw [hab]
    have : (fa : ℤ) * a = (fa : ℤ) * b := by linarith
    exact_mod_cast mul_left_cancel₀ hfa0 this
  rw [← Finset.sum_image hinj]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext N
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hg⟩
    obtain ⟨w, hw, hc⟩ := hg
    have e1 := Nn_cast fa ν hfa k1 hk1
    have e2 := Nn_cast fa ν hfa k2 (by omega)
    have hfa' : (0 : ℤ) < fa := by exact_mod_cast (show 0 < fa by omega)
    have hlo' : ((Nn fa ν k1 : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hlo
    have hhi' : (N : ℤ) ≤ ((Nn fa ν k2 : ℕ) : ℤ) := by exact_mod_cast hhi
    rw [e1] at hlo'
    rw [e2] at hhi'
    have hwk1 : (k1 : ℤ) ≤ w := by
      by_contra h
      push_neg at h
      have : (fa : ℤ) * w < (fa : ℤ) * k1 := mul_lt_mul_of_pos_left h hfa'
      linarith
    have hwk2 : w ≤ (k2 : ℤ) := by
      by_contra h
      push_neg at h
      have : (fa : ℤ) * k2 < (fa : ℤ) * w := mul_lt_mul_of_pos_left h hfa'
      linarith
    have hw0 : ((w.toNat : ℕ) : ℤ) = w := Int.toNat_of_nonneg (by omega)
    refine ⟨w.toNat, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · omega
    · omega
    · rw [← Nat.isCoprime_iff_coprime, hw0]; exact hc
    · unfold Nn
      rw [hw0]
      have : (fa : ℤ) * w + ν = (N : ℤ) := by linarith
      rw [this]
      simp
  · rintro ⟨n, ⟨⟨hn1, hn2⟩, hc⟩, rfl⟩
    have e := Nn_cast fa ν hfa n (by omega)
    exact ⟨⟨Nn_mono fa ν hfa k1 n hk1 hn1, Nn_mono fa ν hfa n k2 (by omega) hn2⟩,
      (good_affine fa ν hfa n _ e).mpr hc⟩

open Classical in
/-- The residue-pair coefficient `e(s,t) = G(s t)`. -/
noncomputable def ecoef (fa : ℕ) (ν : ℤ) (p : ℕ × ℕ) : ℂ := if good fa ν (p.1 * p.2) then 1 else 0

/-- `ξ_{st}(b) = e(s,t) 1_{b ≡ s (mm)} σ(b)`. -/
noncomputable def xiC (fa : ℕ) (ν : ℤ) (σ : ℕ → ℂ) (p : ℕ × ℕ) (b : ℕ) : ℂ :=
  if b % mm fa ν = p.1 then ecoef fa ν p * σ b else 0

/-- `γ_t(h) = 1_{h ≡ t (mm)} γ(h)`. -/
noncomputable def gaC (fa : ℕ) (ν : ℤ) (γ : ℕ → ℂ) (p : ℕ × ℕ) (h : ℕ) : ℂ :=
  if h % mm fa ν = p.2 then γ h else 0

theorem mm_pos (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) : 0 < mm fa ν := by
  have h1 : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
  unfold mm M0
  exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) h1)

open Classical in
/-- Identity (1) of n121: `G(N) 𝔉(N) = ∑_{(s,t)} Fb ξ_{st} γ_t N`. -/
theorem class_identity (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (X : Data) (σ γ : ℕ → ℂ) (N : ℕ) :
    ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), TypeI.Fb X (xiC fa ν σ p) (gaC fa ν γ p) N =
      (if good fa ν N then (1 : ℂ) else 0) * TypeI.Fb X σ γ N := by
  have hm0 := mm_pos fa ν hfa hν
  unfold TypeI.Fb
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hdiv : TypeI.av a ∣ N
  · simp only [hdiv, ↓reduceIte]
    have hbh : TypeI.av a * (N / TypeI.av a) = N := Nat.mul_div_cancel' hdiv
    generalize TypeI.av a = b at hbh ⊢
    generalize N / b = h at hbh ⊢
    have key : ∀ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), xiC fa ν σ p b * gaC fa ν γ p h =
        if (b % mm fa ν, h % mm fa ν) = p then ecoef fa ν p * σ b * γ h else 0 := by
      rintro ⟨s, t⟩ _
      unfold xiC gaC
      by_cases h1 : b % mm fa ν = s <;> by_cases h2 : h % mm fa ν = t <;> simp [h1, h2]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    have hmem : (b % mm fa ν, h % mm fa ν) ∈ range (mm fa ν) ×ˢ range (mm fa ν) := by
      simp [Nat.mod_lt _ hm0]
    rw [if_pos hmem]
    have hg : good fa ν (b % mm fa ν * (h % mm fa ν)) ↔ good fa ν N := by
      rw [← good_mod fa ν (b % mm fa ν * (h % mm fa ν)), ← Nat.mul_mod, good_mod, hbh]
    unfold ecoef
    simp only [hg]
    split_ifs <;> ring
  · simp [hdiv]

theorem xiC_norm (fa : ℕ) (ν : ℤ) (σ : ℕ → ℂ) (hσ : ∀ n, ‖σ n‖ ≤ 1) (p : ℕ × ℕ) (b : ℕ) :
    ‖xiC fa ν σ p b‖ ≤ 1 := by
  unfold xiC ecoef
  split_ifs <;> simp [hσ]

theorem gaC_norm (fa : ℕ) (ν : ℤ) (γ : ℕ → ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) (p : ℕ × ℕ) (h : ℕ) :
    ‖gaC fa ν γ p h‖ ≤ 1 := by
  unfold gaC
  split_ifs <;> simp [hγ]

theorem range_facts (x : ℝ) (ν : ℤ) (hx : (ν.natAbs : ℝ) + 2 ≤ x) (n : ℕ) (hn : ⌊x⌋₊ < n) :
    ν.natAbs < n := by
  have h1 : x < n := Nat.lt_of_floor_lt hn
  have h2 : (ν.natAbs : ℝ) < n := by linarith
  exact_mod_cast h2

theorem lo_bound (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (k : ℕ) (hk : ν.natAbs < k) : 1 ≤ Nn fa ν k := by
  have e := Nn_cast fa ν hfa k hk
  have h1 : (k : ℤ) ≤ (fa : ℤ) * k := by
    have h0 : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    have h00 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h2 : -(ν.natAbs : ℤ) ≤ ν := by
    rw [Int.natCast_natAbs]; exact neg_abs_le ν
  have h3 : (ν.natAbs : ℤ) < k := by exact_mod_cast hk
  have : (1 : ℤ) ≤ ((Nn fa ν k : ℕ) : ℤ) := by rw [e]; linarith
  exact_mod_cast this

theorem hi_bound (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (x : ℝ) (hx : (ν.natAbs : ℝ) + 2 ≤ x) (k : ℕ)
    (hk1 : ⌊x⌋₊ < k) (hk2 : k ≤ ⌊2 * x⌋₊) :
    ((Nn fa ν k : ℕ) : ℝ) ≤ (2 * (fa : ℝ) + 1) * x := by
  have hn := range_facts x ν hx k hk1
  have e := Nn_cast fa ν hfa k hn
  have e' : ((Nn fa ν k : ℕ) : ℝ) = (fa : ℝ) * k + ν := by
    have : (((Nn fa ν k : ℕ) : ℤ) : ℝ) = (((fa : ℤ) * k + ν : ℤ) : ℝ) := by rw [e]
    push_cast at this
    exact this
  rw [e']
  have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hk : (k : ℝ) ≤ 2 * x := by
    have h1 := Nat.floor_le (show 0 ≤ 2 * x by linarith)
    have h2 : (k : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hk2
    linarith
  have hν : (ν : ℝ) ≤ x := by
    have h1 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have h2 : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := by exact_mod_cast h1
    have h3 : ((ν.natAbs : ℤ) : ℝ) = (ν.natAbs : ℝ) := Int.cast_natCast _
    linarith
  have hfa0 : (0 : ℝ) ≤ fa := Nat.cast_nonneg _
  nlinarith

/-- Every class datum is admissible for `TIUnif`. -/
theorem adm (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (x : ℝ) (hx : (ν.natAbs : ℝ) + 2 ≤ x)
    (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (hγ : ∀ h : ℕ, ‖γ h‖ ≤ 1) (hW : WOK x fa ν W)
    (k1 k2 : ℕ) (hk1 : ⌊x⌋₊ < k1) (hk12 : k1 ≤ k2) (hk2 : k2 ≤ ⌊2 * x⌋₊) (p : ℕ × ℕ) :
    TIAdm x fa ν (xiC fa ν (sig ξ) p) (gaC fa ν γ p) (fun y => ((W y : ℝ) : ℂ))
      (Nn fa ν k1) (Nn fa ν k2) := by
  refine ⟨fun n => xiC_norm fa ν _ (sig_norm_le ξ hξ) p n, fun n => gaC_norm fa ν γ hγ p n,
    lo_bound fa ν hfa k1 (range_facts x ν hx k1 hk1), hi_bound fa ν hfa x hx k2 (by omega) hk2, ?_, ?_⟩
  · intro y hy
    have hy' : W y ≠ 0 := by
      intro h; apply hy; simp [h]
    have hc := hW.1 y hy'
    have hd : ν.natAbs ∣ M0 fa ν := ⟨2 * fa, by unfold M0; ring⟩
    exact Nat.Coprime.coprime_dvd_right hd hc
  · intro y
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hW.2 y

/-- `F(n) = 𝔉(𝔞n + ν)`. -/
noncomputable def Fn (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (n : ℕ) : ℂ :=
  TypeI.Fb X (sig ξ) γ (Nn fa ν n)

/-- `A_n = ∑_{y ≤ Q, y ∣ n} W_y`. -/
noncomputable def An (x : ℝ) (W : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊, if y ∣ n then ((W y : ℝ) : ℂ) else 0

open Classical in
/-- `B_n = ∑_{r ≤ R0} ∑*_ψ ψ̄(ν) ψ(N(n)) V_r(N(n))`. -/
noncomputable def Bn (x : ℝ) (fa : ℕ) (ν : ℤ) (W : ℕ → ℝ) (R0 : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ range ⌊R0⌋₊,
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        (ψ ((Nn fa ν n : ℕ) : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (Nn fa ν n))

/-- `z_n = 1_{(n, M0) = 1} F(n) (A_n - B_n)`. -/
noncomputable def zn (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (W : ℕ → ℝ) (R0 : ℝ) (n : ℕ) :
    ℂ :=
  if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * (An x W n - Bn x fa ν W R0 n) else 0

/-- Interchange of a dependent double sum with an independent one. -/
theorem swap3 {α δ M : Type*} {β : α → Type*} [AddCommMonoid M] (s : Finset α)
    (t : (a : α) → Finset (β a)) (u : Finset δ) (f : (a : α) → β a → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t a, f a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u, f a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t a, f a b c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t a, f a b c := Finset.sum_comm

theorem TI_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) :
    TI X ξ γ fa ν x lam W = ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((lam n : ℝ) : ℂ) *
      (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * An x W n else 0) := by
  unfold TI
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold An Fn Nn
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, and_true, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  · simp [hc]

open Classical in
theorem MT_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) (R0 : ℝ) :
    MT X ξ γ fa ν x lam W R0 = ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((lam n : ℝ) : ℂ) *
      (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * Bn x fa ν W R0 n else 0) := by
  unfold MT
  simp_rw [Finset.sum_filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)), Finset.mul_sum]
  rw [swap3]
  apply Finset.sum_congr rfl
  intro n _
  unfold Bn Fn Nn
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, ↓reduceIte]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro ψ _
    ring
  · simp [hc]

theorem Icc_eq_Ioc (a b : ℕ) : Icc (a + 1) b = Ioc a b := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

/-- `TI lam − MT lam = ∑_n lam(n) z_n` on the frozen interval. -/
theorem diff_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) (R0 : ℝ) :
    TI X ξ γ fa ν x lam W - MT X ξ γ fa ν x lam W R0 =
      ∑ n ∈ Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊, ((lam n : ℝ) : ℂ) * zn X ξ γ fa ν x W R0 n := by
  rw [TI_eq, MT_eq, ← Finset.sum_sub_distrib, Icc_eq_Ioc]
  apply Finset.sum_congr rfl
  intro n _
  unfold zn
  split_ifs <;> ring

open Classical in
theorem TLeft_sum (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (x : ℝ) (X : Data) (ξ γ : ℕ → ℂ)
    (W : ℕ → ℝ) (hW : WOK x fa ν W) (k1 k2 : ℕ) (hk1 : ν.natAbs < k1) (hk12 : k1 ≤ k2) :
    ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν),
        TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p) (gaC fa ν γ p)
          (Nn fa ν k1) (Nn fa ν k2) =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * An x W n else 0) := by
  unfold TypeI.TLeft
  have step : ∀ y ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊,
      ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), ((W y : ℝ) : ℂ) *
        ∑ N ∈ (Icc (Nn fa ν k1) (Nn fa ν k2)).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]),
          TypeI.Fb X (xiC fa ν (sig ξ) p) (gaC fa ν γ p) N =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then
        (if y ∣ n then ((W y : ℝ) : ℂ) * Fn X ξ γ fa ν n else 0) else 0) := by
    intro y _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [class_identity fa ν hfa hν X (sig ξ) γ]
    rw [Finset.sum_filter]
    have hsw : ∀ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2),
        (if (N : ℤ) ≡ ν [ZMOD (y : ℤ)] then
          (if good fa ν N then (1 : ℂ) else 0) * TypeI.Fb X (sig ξ) γ N else 0) =
        if good fa ν N then (if (N : ℤ) ≡ ν [ZMOD (y : ℤ)] then TypeI.Fb X (sig ξ) γ N else 0)
          else 0 := by
      intro N _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsw, transport fa ν hfa k1 k2 hk1 hk12, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [mem_Icc] at hn
    by_cases hc : Nat.Coprime n (M0 fa ν)
    · simp only [eq_true hc, ↓reduceIte]
      by_cases hWy : W y = 0
      · simp [hWy]
      · have hcop : Nat.Coprime y fa := by
          have hd : fa ∣ M0 fa ν := ⟨2 * ν.natAbs, by unfold M0; ring⟩
          exact Nat.Coprime.coprime_dvd_right hd (hW.1 y hWy)
        have hiff : ((Nn fa ν n : ℕ) : ℤ) ≡ ν [ZMOD (y : ℤ)] ↔ y ∣ n := by
          rw [Nn_cast fa ν hfa n (by omega), Int.modEq_iff_dvd]
          have : ν - ((fa : ℤ) * n + ν) = -((fa * n : ℕ) : ℤ) := by push_cast; ring
          rw [this, dvd_neg, Int.natCast_dvd_natCast]
          exact Nat.Coprime.dvd_mul_left hcop
        by_cases hyn : y ∣ n
        · rw [if_pos (hiff.mpr hyn), if_pos hyn]
          rfl
        · rw [if_neg (mt hiff.mp hyn), if_neg hyn, mul_zero]
    · simp [hc]
  rw [Finset.sum_comm, Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold An
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, ↓reduceIte]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  · simp [hc]

open Classical in
theorem TMain_sum (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (x : ℝ) (X : Data) (ξ γ : ℕ → ℂ)
    (W : ℕ → ℝ) (R0 : ℝ) (k1 k2 : ℕ) (hk1 : ν.natAbs < k1) (hk12 : k1 ≤ k2) :
    ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν),
        TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p) (gaC fa ν γ p)
          (Nn fa ν k1) (Nn fa ν k2) R0 =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * Bn x fa ν W R0 n else 0) := by
  unfold TypeI.TMain
  rw [← swap3]
  have step : ∀ j ∈ range ⌊R0⌋₊, ∀ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
      (fun ψ => ψ.IsPrimitive),
      ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2), TypeI.Fb X (xiC fa ν (sig ξ) p) (gaC fa ν γ p) N *
          ψ (N : ZMod (j + 1)) * TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) N =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n *
        ((starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) * (ψ ((Nn fa ν n : ℕ) : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (Nn fa ν n))) else 0) := by
    intro j _ ψ _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, class_identity fa ν hfa hν X (sig ξ) γ]
    have hsw : ∀ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2),
        (if good fa ν N then (1 : ℂ) else 0) * TypeI.Fb X (sig ξ) γ N * ψ (N : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) N =
        if good fa ν N then TypeI.Fb X (sig ξ) γ N * ψ (N : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) N else 0 := by
      intro N _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsw, transport fa ν hfa k1 k2 hk1 hk12, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold Fn
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun ψ hψ => step j hj ψ hψ)), swap3]
  apply Finset.sum_congr rfl
  intro n _
  unfold Bn
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, ↓reduceIte]
    simp_rw [Finset.mul_sum]
  · simp [hc]

/-- The class transport on `[k1, k2]`: `‖∑ z_n‖ ≤ mm² B0`. -/
theorem block (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (x : ℝ) (hx : (ν.natAbs : ℝ) + 2 ≤ x)
    (X : Data) (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (R0 B0 : ℝ)
    (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (hγ : ∀ h : ℕ, ‖γ h‖ ≤ 1) (hW : WOK x fa ν W)
    (hU : TIUnif X x fa ν R0 B0) (k1 k2 : ℕ) (hk1 : ⌊x⌋₊ < k1) (hk12 : k1 ≤ k2)
    (hk2 : k2 ≤ ⌊2 * x⌋₊) :
    ‖∑ n ∈ Icc k1 k2, zn X ξ γ fa ν x W R0 n‖ ≤ ((mm fa ν : ℕ) : ℝ) ^ 2 * B0 := by
  have hk1' := range_facts x ν hx k1 hk1
  have hz : ∑ n ∈ Icc k1 k2, zn X ξ γ fa ν x W R0 n =
      ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν),
        (TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p)
            (gaC fa ν γ p) (Nn fa ν k1) (Nn fa ν k2) -
          TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p)
            (gaC fa ν γ p) (Nn fa ν k1) (Nn fa ν k2) R0) := by
    rw [Finset.sum_sub_distrib, TLeft_sum fa ν hfa hν x X ξ γ W hW k1 k2 hk1' hk12,
      TMain_sum fa ν hfa hν x X ξ γ W R0 k1 k2 hk1' hk12, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold zn
    split_ifs <;> ring
  rw [hz]
  calc _ ≤ ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), B0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        exact hU _ _ _ _ _ (adm fa ν hfa x hx ξ γ W hξ hγ hW k1 k2 hk1 hk12 hk2 p)
    _ = ((mm fa ν : ℕ) : ℝ) ^ 2 * B0 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- n93: `Cof2T12.T12Classes`, with `Ncl = (2𝔞²|ν|)²`, `x0 = |ν| + 2`. -/
theorem t12Classes : Cof2T12.T12Classes := by
  intro fa ν hfa hν
  refine ⟨((mm fa ν : ℕ) : ℝ) ^ 2, (ν.natAbs : ℝ) + 2, by positivity, ?_⟩
  intro x hx X ξ γ W R0 B0 hξ hγ hW hU
  have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hfl : ⌊x⌋₊ + 1 ≤ ⌊2 * x⌋₊ := by
    rw [← Nat.floor_add_one hx0]
    exact Nat.floor_le_floor (by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith)
  rw [diff_eq]
  have h1 : ∑ n ∈ Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊, ((((fun _ => (1 : ℝ)) n : ℝ)) : ℂ) * zn X ξ γ fa ν x W R0 n =
      ∑ n ∈ Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊, zn X ξ γ fa ν x W R0 n := by
    apply Finset.sum_congr rfl
    intro n _
    simp
  rw [h1]
  exact block fa ν hfa hν x hx X ξ γ W R0 B0 hξ hγ hW hU (⌊x⌋₊ + 1) ⌊2 * x⌋₊ (by omega) hfl le_rfl

/-- Abel's inequality with prefix sums. -/
theorem abel_le (a : ℕ → ℝ) (z : ℕ → ℂ) (C : ℝ) (α β : ℕ) (hab : α ≤ β)
    (ha0 : ∀ k, α ≤ k → 0 ≤ a k) (hmono : ∀ k, α ≤ k → a k ≤ a (k + 1))
    (hP : ∀ k, α ≤ k → k ≤ β → ‖∑ n ∈ Icc α k, z n‖ ≤ C) :
    ‖∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n‖ ≤ 2 * a β * C := by
  have key : ∀ j, α + j ≤ β →
      ‖∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n - ((a (α + j) : ℝ) : ℂ) * ∑ n ∈ Icc α (α + j), z n‖ ≤
        (a (α + j) - a α) * C := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hPj := hP (α + j) (by omega) (by omega)
      have hm := hmono (α + j) (by omega)
      rw [show α + (j + 1) = α + j + 1 by omega, Finset.sum_Icc_succ_top (show α ≤ α + j + 1 by omega),
        Finset.sum_Icc_succ_top (show α ≤ α + j + 1 by omega)]
      have expand : (∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n + ((a (α + j + 1) : ℝ) : ℂ) * z (α + j + 1)) -
          ((a (α + j + 1) : ℝ) : ℂ) * (∑ n ∈ Icc α (α + j), z n + z (α + j + 1)) =
          (∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n - ((a (α + j) : ℝ) : ℂ) * ∑ n ∈ Icc α (α + j), z n) -
            (((a (α + j + 1) - a (α + j) : ℝ)) : ℂ) * ∑ n ∈ Icc α (α + j), z n := by
        push_cast; ring
      rw [expand]
      have hn2 : ‖(((a (α + j + 1) - a (α + j) : ℝ)) : ℂ) * ∑ n ∈ Icc α (α + j), z n‖ ≤
          (a (α + j + 1) - a (α + j)) * C := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hPj (by linarith)
      calc _ ≤ ‖∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n - ((a (α + j) : ℝ) : ℂ) *
              ∑ n ∈ Icc α (α + j), z n‖ +
            ‖(((a (α + j + 1) - a (α + j) : ℝ)) : ℂ) * ∑ n ∈ Icc α (α + j), z n‖ := norm_sub_le _ _
        _ ≤ (a (α + j) - a α) * C + (a (α + j + 1) - a (α + j)) * C := add_le_add ih' hn2
        _ = (a (α + j + 1) - a α) * C := by ring
  have h := key (β - α) (by omega)
  rw [show α + (β - α) = β by omega] at h
  have hPb := hP β hab le_rfl
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hP α le_rfl hab)
  have haβ := ha0 β hab
  have haα := ha0 α le_rfl
  have h2 : ‖((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ ≤ a β * C := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg haβ]
    exact mul_le_mul_of_nonneg_left hPb haβ
  calc ‖∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n‖
      = ‖(∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n - ((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n) +
          ((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ := by rw [sub_add_cancel]
    _ ≤ ‖∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n - ((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ +
          ‖((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ := norm_add_le _ _
    _ ≤ (a β - a α) * C + a β * C := add_le_add h h2
    _ ≤ 2 * a β * C := by nlinarith

/-- n106: `Cof2T12.T12Log`, with `Nlog = 4 (2𝔞²|ν|)²`, `Ce = 0`, `x0 = |ν| + 2`. -/
theorem t12Log : Cof2T12.T12Log := by
  intro c κ θ C2 B1 fa K0 hc hκ hθ hθκ hB1 hfa hK0 Cflat hCflat ν hν
  refine ⟨4 * ((mm fa ν : ℕ) : ℝ) ^ 2, 0, (ν.natAbs : ℝ) + 2, by positivity, le_refl 0, ?_⟩
  intro x hx X hXK ξ γ W Ct hBand hξ hγ hW hCt hU
  have hν1 : (1 : ℝ) ≤ ν.natAbs := by
    have : 1 ≤ ν.natAbs := Int.natAbs_pos.mpr hν
    exact_mod_cast this
  have hx3 : 3 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl : ⌊x⌋₊ + 1 ≤ ⌊2 * x⌋₊ := by
    rw [← Nat.floor_add_one hx0]
    exact Nat.floor_le_floor (by linarith)
  set B0 := Ct * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) with hB0def
  have hB0 : 0 ≤ B0 := by
    have h1 : 0 ≤ Real.log x ^ C2 := Real.rpow_nonneg hL.le _
    have h2 : 0 ≤ (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Real.rpow_nonneg hL.le _) _
    have h3 : 0 ≤ Ct * x := mul_nonneg hCt hx0
    exact mul_nonneg (mul_nonneg h3 h1) h2
  rw [diff_eq]
  have hβpos : (1 : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by
    have : 1 ≤ ⌊2 * x⌋₊ := by omega
    exact_mod_cast this
  have hβle : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hlogβ : Real.log (⌊2 * x⌋₊ : ℝ) ≤ 2 * Real.log x := by
    have h1 : Real.log (⌊2 * x⌋₊ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hβle
    have h2 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hab := abel_le (fun n : ℕ => Real.log (n : ℝ)) (zn X ξ γ fa ν x W (Real.log x ^ B1))
    (((mm fa ν : ℕ) : ℝ) ^ 2 * B0) (⌊x⌋₊ + 1) ⌊2 * x⌋₊ hfl
    (fun k hk => Real.log_nonneg (by
      have : 1 ≤ k := by omega
      exact_mod_cast this))
    (fun k hk => Real.log_le_log (by
      have : 1 ≤ k := by omega
      have : (1 : ℝ) ≤ k := by exact_mod_cast this
      linarith) (by push_cast; linarith))
    (fun k hk1 hk2 => block fa ν hfa hν x hx X ξ γ W (Real.log x ^ B1) B0 hξ hγ hW hU (⌊x⌋₊ + 1) k
      (by omega) hk1 hk2)
  have hm2 : 0 ≤ ((mm fa ν : ℕ) : ℝ) ^ 2 * B0 := mul_nonneg (by positivity) hB0
  calc _ ≤ 2 * Real.log (⌊2 * x⌋₊ : ℝ) * (((mm fa ν : ℕ) : ℝ) ^ 2 * B0) := hab
    _ ≤ 2 * (2 * Real.log x) * (((mm fa ν : ℕ) : ℝ) ^ 2 * B0) := by
        apply mul_le_mul_of_nonneg_right _ hm2
        linarith
    _ = (4 * ((mm fa ν : ℕ) : ℝ) ^ 2 * Ct + 0) * x * Real.log x ^ (C2 + 1) *
          (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_add_one hL.ne', hB0def]
        ring

end Cof2T12P1100
end


-- T12WR1100
section
/-!
# unit: Lean proof of `Cof2T12.T12Wrap` (n88)

Fresh module `T12WR1100`, fresh namespace `Cof2T12W1100`; imports the frozen `Cof2T12` by name and restates
none of its definitions. Follows steps 1-3 and 12 of the written proof n86:
`TypeIBody` at `k = 3` gives ONE `C2` before every stage parameter; with `f = L^{C_♭}` the four band
hypotheses give `TypeI.Bands` (disjointness from the spacing `w_{i+1} ≥ 8c w_i`), `VIn` gives `Vb ≤ v1`
once `C_♭ log L ≥ W0`, and `10 B1 ≤ C_♭` gives `1 ≤ R0 = L^{B1} ≤ f^{1/10}`; `cA = 2𝔞 + 1`.
Constants: `Ct = max C 0`, `x0 = max x1 (max e (exp (exp (W0 / C_♭))))`.
-/

namespace Cof2T12W1100

open Dirty EngineEnd Finset Cof2Plan Cof2T12

/-- The spacing `8 c w_i ≤ w_j` for every `i < j`. -/
theorem spacing (X : Data) (c : ℝ) (hc : 2 ≤ c)
    (hadj : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hpos : ∀ i : Fin X.K, 0 ≤ X.w i) :
    ∀ d : ℕ, ∀ i j : Fin X.K, (j : ℕ) = (i : ℕ) + 1 + d → 8 * c * X.w i ≤ X.w j := by
  intro d
  induction d with
  | zero => intro i j h; exact hadj i j (by omega)
  | succ d ih =>
    intro i j h
    have hj1 : (j : ℕ) - 1 < X.K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj1⟩ (by simp only; omega)
    have h2 := hadj ⟨(j : ℕ) - 1, hj1⟩ j (by simp only; omega)
    have h3 : X.w ⟨(j : ℕ) - 1, hj1⟩ ≤ 8 * c * X.w ⟨(j : ℕ) - 1, hj1⟩ := by
      have := hpos ⟨(j : ℕ) - 1, hj1⟩
      nlinarith
    linarith

/-- The four band hypotheses give `TypeI.Bands` with `f = L^{C_♭}`, once `L ≥ 1`. -/
theorem bands_of (c θ Cflat x : ℝ) (X : Data) (hc : 2 ≤ c) (hCflat : 0 < Cflat)
    (hL : 1 ≤ Real.log x) (hB : BandHyp c θ Cflat x X) :
    TypeI.Bands X x θ (Real.log x ^ Cflat) := by
  obtain ⟨hband, hadj, hlow, hup⟩ := hB
  have hLL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  have hpos : ∀ i, 0 ≤ X.w i := fun i => le_trans (mul_nonneg hCflat.le hLL) (hlow i)
  have hsp := spacing X c hc hadj hpos
  have hmem : ∀ i p, p ∈ P X i → Real.exp (X.w i) < p ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i p hp
    unfold P at hp
    rw [Finset.mem_filter, hband i, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hr, _, hlt⟩, _⟩ := hp
    refine ⟨hlt, ?_⟩
    have h1 : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
    calc (p : ℝ) ≤ (⌊Real.exp (c * X.w i)⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ Real.exp (c * X.w i) := Nat.floor_le (Real.exp_pos _).le
  have hsep : ∀ i j : Fin X.K, (i : ℕ) < (j : ℕ) → Real.exp (c * X.w i) ≤ Real.exp (X.w j) := by
    intro i j h
    have h1 := hsp ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
    have h2 := hpos i
    have h3 : c * X.w i ≤ X.w j := by nlinarith
    exact Real.exp_le_exp.mpr h3
  refine ⟨Real.one_le_rpow hL hCflat.le, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := hmem i p hpi
    have hj := hmem j p hpj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℕ) < (j : ℕ) := h
      have := hsep i j h'
      linarith [hi.2, hj.1]
    · have h' : (j : ℕ) < (i : ℕ) := h
      have := hsep j i h'
      linarith [hj.2, hi.1]
  · intro i p hp
    have hi := hmem i p hp
    constructor
    · have hf : Real.log x ^ Cflat = Real.exp (Real.log (Real.log x) * Cflat) :=
        Real.rpow_def_of_pos (by linarith) _
      rw [hf]
      calc Real.exp (Real.log (Real.log x) * Cflat) ≤ Real.exp (X.w i) := by
            apply Real.exp_le_exp.mpr
            have := hlow i
            linarith
        _ < p := hi.1
    · calc (p : ℝ) ≤ Real.exp (c * X.w i) := hi.2
        _ ≤ Real.exp (Real.log x ^ θ) := Real.exp_le_exp.mpr (hup i)

/-- n88: `Cof2T12.T12Wrap`. -/
theorem t12Wrap : Cof2T12.T12Wrap := by
  intro hTI hV
  obtain ⟨C2, hC2⟩ := hTI 3 (by norm_num)
  refine ⟨C2, ?_⟩
  intro c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCflat h10 ν hν
  have hθ1 : θ < 1 := by linarith
  obtain ⟨v0, v1, W0, hv0, hV'⟩ := hV c hc
  have hcA : (0 : ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C, x1, hC⟩ := hC2 K0 θ (2 * (fa : ℝ) + 1) v1 ν hK0 hθ hθ1 hcA hν
  refine ⟨max C 0, max x1 (max (Real.exp 1) (Real.exp (Real.exp (W0 / Cflat)))), le_max_right _ _, ?_⟩
  intro x hx X hXK hB
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxee : Real.exp (Real.exp (W0 / Cflat)) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLL : W0 / Cflat ≤ Real.log (Real.log x) := by
    have h1 : Real.exp (W0 / Cflat) ≤ Real.log x := by
      rw [← Real.log_exp (Real.exp (W0 / Cflat))]
      exact Real.log_le_log (Real.exp_pos _) hxee
    rw [← Real.log_exp (W0 / Cflat)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hW0 : W0 ≤ Cflat * Real.log (Real.log x) := by
    have := (div_le_iff₀ hCflat).mp hLL
    linarith
  have hBands := bands_of c θ Cflat x X hc hCflat hL hB
  have hVb : ∀ i : Fin X.K, Vb X i ≤ v1 := fun i =>
    (hV' X i (hB.1 i) (le_trans hW0 (hB.2.2.1 i))).2
  have hR1 : 1 ≤ Real.log x ^ B1 := Real.one_le_rpow hL hB1
  have hRf : Real.log x ^ B1 ≤ (Real.log x ^ Cflat) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  intro ξ' γ' W' lo hi hadm
  obtain ⟨hξ', hγ', hlo, hhi, hW'c, hW'b⟩ := hadm
  have hW'b3 : ∀ y : ℕ, ‖W' y‖ ≤ (TypeI.tau 3 y : ℝ) * Real.log x ^ ((3 : ℕ) : ℝ) := by
    intro y
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
    exact hW'b y
  have hmain := hC x hx1 X hXK (Real.log x ^ Cflat) (Real.log x ^ B1) ξ' γ' W' lo hi hBands hVb hR1 hRf
    hξ' hγ' hlo hhi hW'c hW'b3
  have h1 : 0 ≤ x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _))
      (Real.rpow_nonneg (Real.rpow_nonneg hLpos.le _) _)
  have h2 : C ≤ max C 0 := le_max_left _ _
  calc _ ≤ C * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := hmain
    _ = C * (x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) := by ring
    _ ≤ max C 0 * (x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 h1
    _ = max C 0 * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := by ring

end Cof2T12W1100
end


-- Cof2T12K
section
/-!
# Cof2T12K: the corrected weight statement of the split of `Cof2Plan.T12TypeI` (Cofactor2)

Imports the frozen `Cof2T12` (and through it `Cof2Plan`). Fresh namespace `Cof2T12K`. One closed `Prop`; no new
definitions and no proofs. It replaces `Cof2T12.T12Weights` (n97), which is false at `κ = 1` (n100: there
`Z = exp(L^0) = e < 3`, and for `𝔞 = 3`, `ν = 1` one has `W1a(3) = -1` while `(3, 2𝔞|ν|) = 3`, for every `x ≥ 243`).
The only change is the hypothesis `κ < 1`: then `Z = exp(L^{1-κ}) → ∞`, so `Z ≥ 2𝔞|ν|` for large `x`, and the
`R_Z`-rough factors `d`, `ℓ` of `W1a`, `W1`, `W2` are coprime to `2𝔞|ν|`. The range of the parent `T12TypeI`
(`0 < θ`, `2θ + 3κ < 1`) gives `κ < 1/3`.
-/

namespace Cof2T12K

open Cof2Plan Cof2T12

/-- For `0 < κ < 1`: `W1a`, `W1`, `W2` and `Wmod w` (every `L ≤ w ≤ Z`) are `WOK` for large `x`. -/
def T12Weights : Prop :=
  ∀ (κ : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → κ < 1 → 1 ≤ fa → ν ≠ 0 → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    WOK x fa ν (W1a x κ fa ν) ∧ WOK x fa ν (W1 x κ fa ν) ∧ WOK x fa ν (W2 x κ fa ν) ∧
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) → WOK x fa ν (Wmod x fa ν w)

end Cof2T12K
end


-- T12WT1100
section
/-!
# unit: Lean proof of `Cof2T12K.T12Weights` (n110) from `Cof2Plan.PrimeBounds` (n54)

Fresh module `T12WT1100`, fresh namespace `Cof2T12WT1100`; imports the frozen `Cof2T12K` by name and restates
none of its definitions. The theorem assumes exactly n54's frozen statement `Cof2Plan.PrimeBounds`
(gate: `--uses n54`); only its second conjunct (the Mertens product bound) is used, for `cZ(w) ≤ C log w`.
Follows steps 5-8 of the written proof n86 and the route of n110:

* coprimality: `Z = exp(L^{1-κ}) ≥ M0 = 2𝔞|ν|` once `L ≥ M0^{1/(1-κ)}` (`κ < 1`); an `R_Z`-rough `d ≠ 0` is then
 coprime to `M0`, and `e` with `μ_E(e) ≠ 0` is coprime to `M0` by `Pfr`; `Wmod` by `Pfr` for every `w`;
* size: `|W1a y| ≤ τ(y)`, `|W1 y| ≤ τ(y) L/5`, `|W2 y| ≤ τ_3(y) L/5` (`Λ(l) ≤ log l ≤ log U = L/5`),
 `|Wmod w y| ≤ cZ(w) ≤ C log w ≤ C L ≤ L^3` (`L ≤ w ≤ Z`, `L ≥ max 3 C`), and `τ(y) ≤ τ_3(y)`.
Threshold: `x0 = exp(max 3 (max C (M0^{1/(1-κ)})))`.
-/

namespace Cof2T12WT1100

open Cof2Plan Cof2T12 Finset

theorem abs_mu_le (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem abs_muE_le (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) : |muE x fa ν w e| ≤ 1 := by
  unfold muE
  split_ifs
  · exact abs_mu_le e
  · simp

theorem RZ_bounds (Z : ℝ) (d : ℕ) : 0 ≤ ArcsMS.RZ Z d ∧ ArcsMS.RZ Z d ≤ 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> norm_num

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  have h := RZ_bounds Z d
  rw [abs_of_nonneg h.1]
  exact h.2

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem coprime_of_RZ (Z : ℝ) (M : ℕ) (hM : 0 < M) (hZ : (M : ℝ) ≤ Z) (d : ℕ) (hd0 : d ≠ 0)
    (hd : ArcsMS.RZ Z d ≠ 0) : Nat.Coprime d M := by
  unfold ArcsMS.RZ at hd
  by_cases h : ∀ p ∈ d.primeFactors, Z < (p : ℝ)
  · apply Nat.coprime_of_dvd
    intro p hp hpd hpM
    have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
    have h1 := h p hmem
    have h2 : p ≤ M := Nat.le_of_dvd hM hpM
    have h3 : (p : ℝ) ≤ M := by exact_mod_cast h2
    linarith
  · rw [if_neg h] at hd
    exact absurd rfl hd

theorem coprime_of_muE (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (e : ℕ) (h : muE x fa ν w e ≠ 0) :
    Nat.Coprime e (M0 fa ν) := by
  unfold muE at h
  by_cases hP : Pfr fa ν w e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
  · exact hP.1.2.1
  · rw [if_neg hP] at h
    exact absurd rfl h

theorem RZ_ne_of (x : ℝ) (Z : ℝ) (a : ℕ → ℝ) (d : ℕ)
    (h : (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then a d * ArcsMS.RZ Z d else 0) ≠ 0) : ArcsMS.RZ Z d ≠ 0 := by
  by_cases hc : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)
  · rw [if_pos hc] at h
    exact right_ne_zero_of_mul h
  · rw [if_neg hc] at h
    exact absurd rfl h

theorem W1a_cop (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hM : 0 < M0 fa ν) (hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ)
    (y : ℕ) (hy : W1a x κ fa ν y ≠ 0) : Nat.Coprime y (M0 fa ν) := by
  unfold W1a at hy
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hdy, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hRZ := RZ_ne_of x _ mu d (left_ne_zero_of_mul hne)
  have hcd := coprime_of_RZ _ _ hM hZ d hd0 hRZ
  have hce := coprime_of_muE x fa ν _ _ (right_ne_zero_of_mul hne)
  rw [← Nat.mul_div_cancel' hdy]
  exact Nat.Coprime.mul_left hcd hce

theorem W1_cop (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hM : 0 < M0 fa ν) (hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ)
    (y : ℕ) (hy : W1 x κ fa ν y ≠ 0) : Nat.Coprime y (M0 fa ν) := by
  unfold W1 at hy
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hy)
  obtain ⟨hdy, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have h1 := left_ne_zero_of_mul hne
  have hRZ : ArcsMS.RZ (Rough.Zc x κ) d ≠ 0 := by
    by_cases hc : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)
    · rw [if_pos hc] at h1
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    · rw [if_neg hc] at h1
      exact absurd rfl h1
  have hcd := coprime_of_RZ _ _ hM hZ d hd0 hRZ
  have hce := coprime_of_muE x fa ν _ _ (right_ne_zero_of_mul hne)
  rw [← Nat.mul_div_cancel' hdy]
  exact Nat.Coprime.mul_left hcd hce

theorem W2_cop (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hM : 0 < M0 fa ν) (hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ)
    (y : ℕ) (hy : W2 x κ fa ν y ≠ 0) : Nat.Coprime y (M0 fa ν) := by
  unfold W2 at hy
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hdy, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hRZ := RZ_ne_of x _ mu d (left_ne_zero_of_mul hne)
  obtain ⟨l, hl, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨hly, _⟩ := Nat.mem_divisors.mp hl
  have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors hl).ne'
  have hRZl := RZ_ne_of x _ (fun l => ArithmeticFunction.vonMangoldt l) l (left_ne_zero_of_mul hne2)
  have hcd := coprime_of_RZ _ _ hM hZ d hd0 hRZ
  have hcl := coprime_of_RZ _ _ hM hZ l hl0 hRZl
  have hce := coprime_of_muE x fa ν _ _ (right_ne_zero_of_mul hne2)
  have hyd : y / d = l * (y / d / l) := (Nat.mul_div_cancel' hly).symm
  rw [← Nat.mul_div_cancel' hdy, hyd]
  exact Nat.Coprime.mul_left hcd (Nat.Coprime.mul_left hcl hce)

theorem Wmod_cop (x : ℝ) (fa : ℕ) (ν : ℤ) (w : ℝ) (y : ℕ) (hy : Wmod x fa ν w y ≠ 0) :
    Nat.Coprime y (M0 fa ν) := by
  unfold Wmod at hy
  exact coprime_of_muE x fa ν w y (right_ne_zero_of_mul hy)

/-- `τ_3(y) = ∑_{d ∣ y} τ(d)`. -/
theorem tau3_eq (y : ℕ) : TypeI.tau 3 y = ∑ d ∈ y.divisors, d.divisors.card := by
  unfold TypeI.tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [sq, ArithmeticFunction.zeta_mul_apply, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro i hi
  exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hi).ne'

theorem card_le_tau3 (y : ℕ) : (y.divisors.card : ℝ) ≤ (TypeI.tau 3 y : ℝ) := by
  rw [tau3_eq]
  have : y.divisors.card ≤ ∑ d ∈ y.divisors, d.divisors.card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro d hd
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hd).ne'⟩
  exact_mod_cast this

theorem sum_card_div_eq (y : ℕ) : ∑ d ∈ y.divisors, (y / d).divisors.card = TypeI.tau 3 y := by
  rw [tau3_eq]
  exact Nat.sum_div_divisors y (fun d => d.divisors.card)

theorem log_le_logU (x : ℝ) (hx : 0 < x) (d : ℕ) (hd : 1 ≤ d) (hdU : (d : ℝ) ≤ x ^ (1 / 5 : ℝ)) :
    0 ≤ Real.log d ∧ Real.log d ≤ Real.log x / 5 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Real.log_nonneg hd1, ?_⟩
  have h1 := Real.log_le_log (by linarith) hdU
  rw [Real.log_rpow hx] at h1
  linarith

theorem W1a_abs (x κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ) : |W1a x κ fa ν y| ≤ (y.divisors.card : ℝ) := by
  unfold W1a
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [Nat.cast_one]
  apply abs_mul_le_one _ (abs_muE_le _ _ _ _ _)
  split_ifs
  · exact abs_mul_le_one (abs_mu_le d) (abs_RZ_le _ d)
  · simp

theorem W1_abs (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hx : 0 < x) (hL : 0 ≤ Real.log x) (y : ℕ) :
    |W1 x κ fa ν y| ≤ (y.divisors.card : ℝ) * (Real.log x / 5) := by
  unfold W1
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  rw [abs_mul]
  have hE := abs_muE_le x fa ν (Rough.Zc x κ) (y / d)
  have hL0 : 0 ≤ Real.log x / 5 := by linarith
  have hA : |(if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ)
      else 0)| ≤ Real.log x / 5 := by
    split_ifs with hc
    · have hl := log_le_logU x hx d hd1 hc
      rw [abs_mul, abs_of_nonneg hl.1]
      have h1 := abs_mul_le_one (abs_mu_le d) (abs_RZ_le (Rough.Zc x κ) d)
      have h2 := abs_nonneg (mu d * ArcsMS.RZ (Rough.Zc x κ) d)
      nlinarith
    · simp only [abs_zero]
      exact hL0
  have h3 := abs_nonneg (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d *
    Real.log (d : ℝ) else 0)
  have h4 := abs_nonneg (muE x fa ν (Rough.Zc x κ) (y / d))
  nlinarith

theorem W2_abs (x κ : ℝ) (fa : ℕ) (ν : ℤ) (hx : 0 < x) (hL : 0 ≤ Real.log x) (y : ℕ) :
    |W2 x κ fa ν y| ≤ (TypeI.tau 3 y : ℝ) * (Real.log x / 5) := by
  unfold W2
  rw [← sum_card_div_eq, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul]
  have hA : |(if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0)| ≤ 1 := by
    split_ifs
    · exact abs_mul_le_one (abs_mu_le d) (abs_RZ_le _ d)
    · simp
  have hS : |∑ l ∈ (y / d).divisors,
      (if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l
        else 0) * muE x fa ν (Rough.Zc x κ) (y / d / l)| ≤
      (((y / d).divisors.card : ℕ) : ℝ) * (Real.log x / 5) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl
    rw [abs_mul]
    have hE := abs_muE_le x fa ν (Rough.Zc x κ) (y / d / l)
    have hB : |(if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
        ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0)| ≤ Real.log x / 5 := by
      split_ifs with hc
      · have hlg := log_le_logU x hx l hl1 hc
        have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
        have hΛ1 : ArithmeticFunction.vonMangoldt l ≤ Real.log l := ArithmeticFunction.vonMangoldt_le_log
        have hR := RZ_bounds (Rough.Zc x κ) l
        rw [abs_mul, abs_of_nonneg hΛ0, abs_of_nonneg hR.1]
        nlinarith
      · simp only [abs_zero]
        linarith
    have h3 := abs_nonneg (if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
        ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0)
    have h4 := abs_nonneg (muE x fa ν (Rough.Zc x κ) (y / d / l))
    simp only [Nat.cast_one, one_mul]
    nlinarith
  have h5 := abs_nonneg (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0)
  have h6 : 0 ≤ (((y / d).divisors.card : ℕ) : ℝ) * (Real.log x / 5) := by positivity
  calc _ ≤ 1 * ((((y / d).divisors.card : ℕ) : ℝ) * (Real.log x / 5)) :=
        mul_le_mul hA hS (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem cZ_eq (w : ℝ) :
    Rough.cZ w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  unfold Rough.cZ
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have h1 : (p : ℝ) ≠ 0 := by linarith
  rw [one_sub_div h1, inv_div]

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  apply div_nonneg <;> linarith

/-- n110: `Cof2T12K.T12Weights`, from n54 `Cof2Plan.PrimeBounds`. -/
theorem t12Weights (hPB : Cof2Plan.PrimeBounds) : Cof2T12K.T12Weights := by
  obtain ⟨C, hC⟩ := hPB.2
  intro κ fa ν hκ hκ1 hfa hν
  have hM : 0 < M0 fa ν := by
    have h1 : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
    unfold M0
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) h1
  refine ⟨Real.exp (max 3 (max C (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ))))), ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLT : max 3 (max C (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ)))) ≤ Real.log x := by
    rw [← Real.log_exp (max 3 (max C (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ)))))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL3 : 3 ≤ Real.log x := le_trans (le_max_left _ _) hLT
  have hLC : C ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLT
  have hLM : ((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ)) ≤ Real.log x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLT
  have hL1 : 1 ≤ Real.log x := by linarith
  have hk : 0 < 1 - κ := by linarith
  have hZ : ((M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ := by
    unfold Rough.Zc
    have h2 : (((M0 fa ν : ℕ) : ℝ) ^ (1 / (1 - κ))) ^ (1 - κ) = ((M0 fa ν : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      rw [show 1 / (1 - κ) * (1 - κ) = 1 by field_simp]
      exact Real.rpow_one _
    have h1 : ((M0 fa ν : ℕ) : ℝ) ≤ Real.log x ^ (1 - κ) := by
      rw [← h2]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hLM hk.le
    have h3 : Real.log x ^ (1 - κ) ≤ Real.exp (Real.log x ^ (1 - κ)) := by
      have := Real.add_one_le_exp (Real.log x ^ (1 - κ))
      linarith
    linarith
  have hL3r : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLc : 1 ≤ Real.log x ^ (3 : ℕ) := one_le_pow₀ hL1
  have hL5 : Real.log x / 5 ≤ Real.log x ^ (3 : ℕ) := by
    have := le_self_pow₀ hL1 (show (3 : ℕ) ≠ 0 by norm_num)
    linarith
  have htau0 : ∀ y : ℕ, (0 : ℝ) ≤ (TypeI.tau 3 y : ℝ) := fun y => Nat.cast_nonneg _
  refine ⟨⟨W1a_cop x κ fa ν hM hZ, ?_⟩, ⟨W1_cop x κ fa ν hM hZ, ?_⟩, ⟨W2_cop x κ fa ν hM hZ, ?_⟩, ?_⟩
  · intro y
    rw [hL3r]
    have h1 := W1a_abs x κ fa ν y
    have h2 := card_le_tau3 y
    have h3 := htau0 y
    nlinarith
  · intro y
    rw [hL3r]
    have h1 := W1_abs x κ fa ν hxpos (by linarith) y
    have h2 := card_le_tau3 y
    have h3 := htau0 y
    have h4 : (0 : ℝ) ≤ (y.divisors.card : ℝ) := Nat.cast_nonneg _
    have h5 : 0 ≤ Real.log x / 5 := by linarith
    nlinarith
  · intro y
    rw [hL3r]
    have h1 := W2_abs x κ fa ν hxpos (by linarith) y
    have h3 := htau0 y
    nlinarith
  · intro w hw1 hw2
    refine ⟨Wmod_cop x fa ν w, ?_⟩
    intro y
    rw [hL3r]
    unfold Wmod
    rw [abs_mul, abs_of_nonneg (cZ_nonneg w)]
    have hw3 : 3 ≤ w := le_trans hL3 hw1
    have hwpos : 0 < w := by linarith
    have hcz : Rough.cZ w ≤ C * Real.log w := by rw [cZ_eq]; exact hC w hw3
    have hlw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    have hlw : Real.log w ≤ Real.log x := by
      have h1 : Real.log w ≤ Real.log x ^ (1 - κ) := by
        have := Real.log_le_log hwpos hw2
        rwa [Real.log_exp] at this
      have h2 : Real.log x ^ (1 - κ) ≤ Real.log x := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 (show 1 - κ ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      linarith
    have hczL : Rough.cZ w ≤ Real.log x ^ (3 : ℕ) := by
      by_cases hC0 : 0 ≤ C
      · have h1 : C * Real.log w ≤ Real.log x * Real.log x := by
          have := mul_le_mul hLC hlw hlw0 (by linarith)
          linarith
        nlinarith
      · push_neg at hC0
        have : C * Real.log w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0.le hlw0
        nlinarith
    by_cases hE : muE x fa ν w y = 0
    · rw [hE, abs_zero, mul_zero]
      exact mul_nonneg (htau0 y) (by positivity)
    · have hE1 := abs_muE_le x fa ν w y
      have hy0 : y ≠ 0 := by
        intro hy
        apply hE
        unfold muE
        rw [if_neg]
        rintro ⟨hP, _⟩
        rw [hy] at hP
        exact not_squarefree_zero hP.1
      have htau1 : (1 : ℝ) ≤ (TypeI.tau 3 y : ℝ) := by
        have h1 := card_le_tau3 y
        have h2 : 1 ≤ y.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hy0⟩
        have h3 : (1 : ℝ) ≤ (y.divisors.card : ℝ) := by exact_mod_cast h2
        linarith
      have h4 := cZ_nonneg w
      have h5 := abs_nonneg (muE x fa ν w y)
      nlinarith

end Cof2T12WT1100
end


-- Cof2T12KRoot
section
/-! Local proof: `Cof2Plan.T12TypeI` from `Cof2T12.T12Wrap`, `Cof2T12.T12Classes`,
`Cof2T12.T12Log` and the corrected `Cof2T12K.T12Weights` (in this order; `κ < 1` from `0 < θ`, `2θ + 3κ < 1`);
`C3 = C2 + 1`. `ApBody` is not used. -/

namespace Cof2T12KRoot

open Dirty EngineEnd Finset Cof2Plan Cof2T12

theorem t12typeI (hW : T12Wrap) (hC : T12Classes) (hL : T12Log) (hG : Cof2T12K.T12Weights) :
    Cof2Plan.T12TypeI := by
  intro hTI _hAp hV
  obtain ⟨C2, hC2⟩ := hW hTI hV
  refine ⟨C2 + 1, ?_⟩
  intro c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCflat hCB ν hν
  obtain ⟨Ct, x1, hCt, hU⟩ := hC2 c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCflat hCB ν hν
  obtain ⟨Ncl, x2, hNcl, hCl⟩ := hC fa ν hfa hν
  obtain ⟨Nlog, Ce, x3, hNlog, hCe, hLg⟩ :=
    hL c κ θ C2 B1 fa K0 hc hκ hθ hθκ hB1 hfa hK0 Cflat hCflat ν hν
  obtain ⟨x4, hG4⟩ := hG κ fa ν hκ (by linarith) hfa hν
  refine ⟨Ncl * Ct + (Nlog * Ct + Ce), max (max x1 x2) (max (max x3 x4) 3), ?_⟩
  intro x hx X hXK ξ γ w hB hξ hγ hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx4 : x4 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx5 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxnn : 0 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hx5
  have hLpos : 0 < Real.log x := by linarith
  have hUnif := hU x hx1 X hXK hB
  obtain ⟨g1, g2, g3, g4⟩ := hG4 x hx4
  have hR : 0 ≤ (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_nonneg (Real.rpow_nonneg hLpos.le _) _
  have hpow : Real.log x ^ C2 ≤ Real.log x ^ (C2 + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP1 : 0 ≤ Real.log x ^ (C2 + 1) := Real.rpow_nonneg hLpos.le _
  set R := (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) with hRdef
  set P := Real.log x ^ (C2 + 1) with hPdef
  have hA : 0 ≤ Ncl * Ct * x * P * R := by positivity
  have hBnn : 0 ≤ (Nlog * Ct + Ce) * x * P * R := by
    have : 0 ≤ Nlog * Ct + Ce := by positivity
    positivity
  have one : ∀ W : ℕ → ℝ, WOK x fa ν W →
      ‖TI X ξ γ fa ν x (fun _ => 1) W - MT X ξ γ fa ν x (fun _ => 1) W (Real.log x ^ B1)‖ ≤
        (Ncl * Ct + (Nlog * Ct + Ce)) * x * P * R := by
    intro W hWok
    have h := hCl x hx2 X ξ γ W (Real.log x ^ B1) _ hξ hγ hWok hUnif
    have hm : Ncl * (Ct * x * Real.log x ^ C2 * R) ≤ Ncl * Ct * x * P * R := by
      have : Ct * x * Real.log x ^ C2 * R ≤ Ct * x * P * R := by
        have hcx : 0 ≤ Ct * x := mul_nonneg hCt hxnn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcx) hR
      calc Ncl * (Ct * x * Real.log x ^ C2 * R) ≤ Ncl * (Ct * x * P * R) :=
            mul_le_mul_of_nonneg_left this hNcl
        _ = Ncl * Ct * x * P * R := by ring
    calc _ ≤ Ncl * (Ct * x * Real.log x ^ C2 * R) := h
      _ ≤ Ncl * Ct * x * P * R := hm
      _ ≤ Ncl * Ct * x * P * R + (Nlog * Ct + Ce) * x * P * R := le_add_of_nonneg_right hBnn
      _ = (Ncl * Ct + (Nlog * Ct + Ce)) * x * P * R := by ring
  refine ⟨?_, one _ g2, one _ g3, one _ (g4 w hw1 hw2)⟩
  have h := hLg x hx3 X hXK ξ γ (W1a x κ fa ν) Ct hB hξ hγ g1 hCt hUnif
  calc _ ≤ (Nlog * Ct + Ce) * x * P * R := h
    _ ≤ Ncl * Ct * x * P * R + (Nlog * Ct + Ce) * x * P * R := le_add_of_nonneg_left hA
    _ = (Ncl * Ct + (Nlog * Ct + Ce)) * x * P * R := by ring

end Cof2T12KRoot
end


-- T12N49P1100
section
/-!
# unit: n49 `Cof2Plan.T12TypeI` in one packet (lead 16:25Z)

Fresh module `T12N49P1100`, fresh namespace `Cof2T12N49P1100`. The four pieces are proved inside the packet
(`T12CL1100`: T12Classes n93, T12Log n106; `T12WR1100`: T12Wrap n88; `T12WT1100`: T12Weights n110 from
PrimeBounds) and composed by the parent `Cof2T12KRoot.t12typeI` (n110's attached file, unchanged). The only
premise is n54's frozen statement `Cof2Plan.PrimeBounds` (gate: `--uses n54`; n54 is closed).
-/

namespace Cof2T12N49P1100

/-- n49: `Cof2Plan.T12TypeI` from n54 `Cof2Plan.PrimeBounds`. -/
theorem t12typeI (hPB : Cof2Plan.PrimeBounds) : Cof2Plan.T12TypeI :=
  Cof2T12KRoot.t12typeI Cof2T12W1100.t12Wrap Cof2T12P1100.t12Classes Cof2T12P1100.t12Log
    (Cof2T12WT1100.t12Weights hPB)

end Cof2T12N49P1100
end


-- Cof2Vr
section
/-!
# Cof2Vr: the split of `Cof2Plan.VrMain` (n52) into gate-sized pieces (Cofactor2)

Imports the frozen `Cof2Plan` (sha256 6715328d...) by name. Fresh namespace `Cof2Vr`. Only closed `Prop`s; NO new
definitions (the three weights below are written out inline in each statement) and no proofs.
Proof text: n76 (REPORT_n76.md, Lemmas 1-6 and the Assembly), checked in n95.

`L = log x`, `Q = ⌊x^{9/20}⌋`, `R0 = L^{B1}`, `Z = exp(L^{1-κ})`, `N = 𝔞n + ν`, and, written out inline:
* `b(r) = τ(r)/φ(r)` = `(r.divisors.card : ℝ) / (r.totient : ℝ)` (it majorizes the conductor coefficient
 `a_r = ∏_{p ∣ r} 1/(p-2)` of n76 on odd squarefree `r`, since `1/(p-2) ≤ 2/(p-1)` for `p ≥ 3`);
* `g(N) = ∏_{p ∣ N} (1 + 3/p)` = `∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))`;
* `T_w(N) = ∑_{p ∣ N, p > w} 1/p` = `∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)`.

`MT lam W R0` depends on `W` only through `V_r(N) = TypeI.Vr Q W r N`. The pieces:
* `VrSum` (VIn only): a pointwise bound
 `‖V_r(N; W) - V_r(N; W')‖ ≤ K (L^{-A-2B1-1} + b(r) g(N) (L^{-A-B1-2} + T_w(N)))` on `1 ≤ r ≤ R0`,
 `1 ≤ N ≤ (2𝔞+1)x` gives `‖MT lam W R0 - MT lam W' R0‖ ≤ C K x L^{-A}` for `lam = 1` and `lam = log`
 (n76 Lemmas 2a-2c, 3, the triangle inequality over `r, ψ, n`, and the exponent count).
* `VrW1aPt` (RoughABody only): `‖V_r(N; W1a)‖ ≤ K L^{-A-2B1-1}` (Lemma 6a, `Dsum`, Lemma 1).
* `VrW2Pt` (RoughABody only): `‖V_r(N; W2)‖ ≤ K L^{-A-2B1-1}` (Lemmas 6a, 6b).
* `VrW1modPt` (RoughABody only): the pointwise bound above for `W = W1`, `W' = Wmod w`, `L^{2B1} ≤ w ≤ Z`
 (Lemmas 4, 5a-5c, 6a and the four-term decomposition of the Assembly).
`VrMain` follows from the four with `c0 = 3` (local proof `Cof2VrRoot.vrMain`).
-/

namespace Cof2Vr

open Dirty EngineEnd Finset Cof2Plan

/-- The summation piece (VIn; no rough-number input): a pointwise bound on the difference of the two `V_r`
gives the bound on the difference of the two main terms, for `lam = 1` and `lam = log`. -/
def VrSum : Prop :=
  EngineAsm.VIn →
  ∀ (c θ A : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < A → 1 ≤ fa → A + 3 ≤ B1 →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → Real.log x ^ (2 * B1) ≤ w →
          ∀ (lam W W' : ℕ → ℝ) (K : ℝ), (lam = (fun _ => 1) ∨ lam = (fun n : ℕ => Real.log (n : ℝ))) → 0 ≤ K →
          (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
            ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) r N -
                TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) r N‖ ≤
              K * (Real.log x ^ (-A - 2 * B1 - 1) +
                ((r.divisors.card : ℝ) / (r.totient : ℝ)) * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
                  (Real.log x ^ (-A - B1 - 2) +
                    ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))) →
          ‖MT X ξ γ fa ν x lam W (Real.log x ^ B1) - MT X ξ γ fa ν x lam W' (Real.log x ^ B1)‖ ≤
            C * K * x * Real.log x ^ (-A)

/-- `V_r` of the `log n` part of `T1` is small: `‖V_r(N; W1a)‖ ≤ K L^{-A-2B1-1}` (`V_r = Dsum · S_{Z,E}`). -/
def VrW1aPt : Prop :=
  Rough.RoughABody →
  ∀ (κ A : ℝ) (fa : ℕ) (B1 : ℝ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa → A + 3 ≤ B1 → ∀ ν : ℤ, ν ≠ 0 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1a x κ fa ν y : ℝ) : ℂ)) r N‖ ≤
          K * Real.log x ^ (-A - 2 * B1 - 1)

/-- `V_r` of `T2` is small: `‖V_r(N; W2)‖ ≤ K L^{-A-2B1-1}` (`V_r = J_N · S_{Z,E}`, `J_N = Dsum · H_N + Δ_N`). -/
def VrW2Pt : Prop :=
  Rough.RoughABody →
  ∀ (κ A : ℝ) (fa : ℕ) (B1 : ℝ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa → A + 3 ≤ B1 → ∀ ν : ℤ, ν ≠ 0 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W2 x κ fa ν y : ℝ) : ℂ)) r N‖ ≤
          K * Real.log x ^ (-A - 2 * B1 - 1)

/-- `V_r` of the `-log d` part of `T1` against the model's, pointwise, for `L^{2B1} ≤ w ≤ Z`:
`‖V_r(N; W1) - V_r(N; Wmod w)‖ ≤ K (L^{-A-2B1-1} + b(r) g(N) (L^{-A-B1-2} + T_w(N)))`. -/
def VrW1modPt : Prop :=
  Rough.RoughABody →
  ∀ (κ A : ℝ) (fa : ℕ) (B1 : ℝ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa → A + 3 ≤ B1 → ∀ ν : ℤ, ν ≠ 0 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ w : ℝ, Real.log x ^ (2 * B1) ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1 x κ fa ν y : ℝ) : ℂ)) r N -
            TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((Wmod x fa ν w y : ℝ) : ℂ)) r N‖ ≤
          K * (Real.log x ^ (-A - 2 * B1 - 1) +
            ((r.divisors.card : ℝ) / (r.totient : ℝ)) * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
              (Real.log x ^ (-A - B1 - 2) +
                ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))

end Cof2Vr
end


-- Cof2VrRoot
section
/-! Local proof: `Cof2Plan.VrMain` (n52) from `Cof2Vr.VrSum`, `Cof2Vr.VrW1aPt`,
`Cof2Vr.VrW2Pt` and `Cof2Vr.VrW1modPt`, in this order, with `c0 = 3`. `κ < 1` comes from `0 < θ` and
`2θ + 3κ < 1`. The first two main terms are compared with the zero weight (`MT lam 0 = 0`). -/

namespace Cof2VrRoot

open Dirty EngineEnd Finset Cof2Plan Cof2Vr

lemma vr_zero (Q r N : ℕ) : TypeI.Vr Q (fun _ => (((0 : ℝ) : ℝ) : ℂ)) r N = 0 := by
  simp [TypeI.Vr]

lemma mt_zero (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam : ℕ → ℝ) (R0 : ℝ) :
    MT X ξ γ fa ν x lam (fun _ => 0) R0 = 0 := by
  simp [MT, TypeI.Vr]

lemma wt_nonneg (r N : ℕ) (w u : ℝ) (hu : 0 ≤ u) :
    0 ≤ ((r.divisors.card : ℝ) / (r.totient : ℝ)) * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
      (u + ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) := by
  apply mul_nonneg
  · apply mul_nonneg
    · positivity
    · exact Finset.prod_nonneg (fun p _ => by positivity)
  · exact add_nonneg hu (Finset.sum_nonneg (fun p _ => by positivity))

theorem vrMain (hS : VrSum) (h1 : VrW1aPt) (h2 : VrW2Pt) (h3 : VrW1modPt) : Cof2Plan.VrMain := by
  intro hR hV
  refine ⟨3, ?_⟩
  intro c κ θ A fa K0 B1 hc hκ hθ hθκ hA hfa _hK0 hB1 Cflat hCflat ν hν
  have hκ1 : κ < 1 := by linarith
  obtain ⟨CS, xS, hCS, hSum⟩ := hS hV c θ A fa K0 B1 hc hA hfa hB1 Cflat hCflat ν hν
  obtain ⟨K1, x1, hK1, hP1⟩ := h1 hR κ A fa B1 hκ hκ1 hA hfa hB1 ν hν
  obtain ⟨K2, x2, hK2, hP2⟩ := h2 hR κ A fa B1 hκ hκ1 hA hfa hB1 ν hν
  obtain ⟨K3, x3, hK3, hP3⟩ := h3 hR κ A fa B1 hκ hκ1 hA hfa hB1 ν hν
  refine ⟨CS * (K1 + K2 + K3), max (max xS x1) (max (max x2 x3) 3), ?_⟩
  intro x hx X hXK ξ γ w hB hξ hγ hw1 hw2
  have hxS : xS ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx3 : x3 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx5 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxnn : 0 ≤ x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hu1 : 0 ≤ Real.log x ^ (-A - B1 - 2) := Real.rpow_nonneg hLpos.le _
  have hXL : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hxnn hLA
  have hmono : ∀ K : ℝ, 0 ≤ K → K ≤ K1 + K2 + K3 →
      CS * K * x * Real.log x ^ (-A) ≤ CS * (K1 + K2 + K3) * x * Real.log x ^ (-A) := by
    intro K _ hK
    have : CS * K ≤ CS * (K1 + K2 + K3) := mul_le_mul_of_nonneg_left hK hCS
    calc CS * K * x * Real.log x ^ (-A) = (CS * K) * (x * Real.log x ^ (-A)) := by ring
      _ ≤ (CS * (K1 + K2 + K3)) * (x * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right this hXL
      _ = CS * (K1 + K2 + K3) * x * Real.log x ^ (-A) := by ring
  have hS' := hSum x hxS X hXK ξ γ w hB hξ hγ hw1
  refine ⟨?_, ?_, ?_⟩
  · -- `T1`, the `log n` part: compare with the zero weight
    have h := hS' (fun n : ℕ => Real.log (n : ℝ)) (W1a x κ fa ν) (fun _ => 0) K1 (Or.inr rfl) hK1
      (by
        intro r hr1 hr N hN1 hN
        rw [vr_zero, sub_zero]
        exact le_trans (hP1 x hx1 r hr1 hr N hN1 hN)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wt_nonneg r N w _ hu1)) hK1))
    rw [mt_zero, sub_zero] at h
    exact le_trans h (hmono K1 hK1 (by linarith))
  · -- `T2`: compare with the zero weight
    have h := hS' (fun _ => 1) (W2 x κ fa ν) (fun _ => 0) K2 (Or.inl rfl) hK2
      (by
        intro r hr1 hr N hN1 hN
        rw [vr_zero, sub_zero]
        exact le_trans (hP2 x hx2 r hr1 hr N hN1 hN)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wt_nonneg r N w _ hu1)) hK2))
    rw [mt_zero, sub_zero] at h
    exact le_trans h (hmono K2 hK2 (by linarith))
  · -- `T1`, the `-log d` part, against the model
    have h := hS' (fun _ => 1) (W1 x κ fa ν) (Wmod x fa ν w) K3 (Or.inl rfl) hK3
      (fun r hr1 hr N hN1 hN => hP3 x hx3 w hw1 hw2 r hr1 hr N hN1 hN)
    exact le_trans h (hmono K3 hK3 (by linarith))

end Cof2VrRoot
end


-- Cof2VrB
section
/-!
# Cof2VrB: the second level of the split of `Cof2Plan.VrMain` (Cofactor2)

Imports the frozen `Cof2Vr` (and through it `Cof2Plan`). Fresh namespace `Cof2VrB`. Only closed `Prop`s; NO new
definitions (weights are written out inline, as in `Cof2Vr`) and no proofs. The four pieces of `Cof2Vr` are to be
proved from these (gate `--uses`), each proof gate-sized:
* `Cof2Vr.VrSum` <- `FbMoment`, `CondCount`;
* `Cof2Vr.VrW1aPt` <- `VrFactor`, `SmoothL1` (and `RoughABody` for `Dsum`);
* `Cof2Vr.VrW2Pt` <- `VrFactor`, `SmoothL1`, `W2Defect`;
* `Cof2Vr.VrW1modPt` <- `VrFactor`, `CZPoly`, `SmoothTail`, `EulerEP`;
* `SmoothL1`, `CZPoly`, `W2Defect` <- `InvTotient`; `SmoothTail` <- `CZPoly`.
Proof text: n76 Lemmas 1 (`InvTotient`, `SmoothL1`), 2a-2c (`FbMoment`), 3 (`CondCount`), 4 (`CZPoly`),
5a-5b and (EP) (`EulerEP`), 5c (`SmoothTail`), 6a (`VrFactor`), 6b (`W2Defect`).

`S_{t,E}(N,r) = TypeI.Vr Q (muE x fa ν t) r N` (the smooth sum with the cutoff `e ≤ E = x^{1/100}`), and the
complete smooth sum `S_{t,∞}(N,r) = ∑ μ(e)/φ(e)` over the divisors `e` of `primorial ⌊t⌋` (the squarefree `e` with
every prime factor `≤ t`) with `(e, 2𝔞|ν|) = 1`, `r ∣ e`, `(e, N) = 1`.
-/

namespace Cof2VrB

open Dirty EngineEnd Finset Cof2Plan

/-- n76 Lemma 1: `∑_{n ≤ H} 1/φ(n) ≤ e (1 + log H)` for `H ≥ 1`. -/
def InvTotient : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∑ n ∈ Icc 1 ⌊H⌋₊, (1 : ℝ) / (n.totient : ℝ) ≤ Real.exp 1 * (1 + Real.log H)

/-- n76 Lemma 2c with VIn: the two weighted first moments of `𝔉 = TypeI.Fb X (sig ξ) γ`,
`∑_{N ≤ Y} |𝔉(N)| g(N) ≤ C Y` and `∑_{N ≤ Y} |𝔉(N)| g(N) T_w(N) ≤ C Y / w`, for every `Y ≥ 1`, `w ≥ 2`. -/
def FbMoment : Prop :=
  EngineAsm.VIn →
  ∀ (c θ : ℝ) (K0 : ℕ), 2 ≤ c → ∀ Cflat : ℝ, 0 < Cflat →
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
        ∀ Y w : ℝ, 1 ≤ Y → 2 ≤ w →
          ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) ≤ C * Y ∧
          ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
              (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤ C * Y / w

open Classical in
/-- n76 Lemma 3 (crude form): with `#prim(r)` the number of primitive characters mod `r`,
`∑_{r ≤ R} #prim(r) ≤ R²` and `∑_{r ≤ R} #prim(r) τ(r)/φ(r) ≤ R (1 + log R)`, `r = j + 1`. -/
def CondCount : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    ∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) ≤
      R ^ 2 ∧
    ∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) *
          (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) ≤
      R * (1 + Real.log R)

/-- n76 Lemma 6a: the exact factorizations, for `1 ≤ r ≤ Z` and `N ≥ 1`, once `x^{41/100} ≤ Q`:
`V_r(W1a) = Dsum · S_{Z,E}`, `V_r(W1) = Esum · S_{Z,E}`, `V_r(W2) = J_N · S_{Z,E}` with
`J_N = ∑_{d, ℓ ≤ U, (dℓ, N) = 1} μ(d) R_Z(d) Λ(ℓ) R_Z(ℓ) / φ(dℓ)` (totient of the product, not of the factors). -/
def VrFactor : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (κ : ℝ) (fa : ℕ) (ν : ℤ) (r N : ℕ), 1 ≤ r →
    (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → 1 ≤ N →
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1a x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Dsum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1 x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Esum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W2 x κ fa ν y : ℝ) : ℂ)) r N =
        (((∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
            ∑ l ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun l : ℕ => Nat.Coprime l N),
              mu d * ArcsMS.RZ (Rough.Zc x κ) d * ArithmeticFunction.vonMangoldt l *
                ArcsMS.RZ (Rough.Zc x κ) l / ((d * l).totient : ℝ)) : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N

/-- n76 Lemma 1 applied to the smooth sum: `‖S_{t,E}(N,r)‖ ≤ C L`, uniformly in `𝔞, ν, t, r, N`. -/
def SmoothL1 : Prop :=
  ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x → ∀ (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ),
    ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N‖ ≤ C * Real.log x

/-- n76 Lemma 4: `cZ(Z) ≤ C L²` (from RoughABody at `N = 1`, or from `Cof2Plan.PrimeBounds`) and
`|Esum(N)| ≤ C L²` for `N ≥ 1`. -/
def CZPoly : Prop :=
  Rough.RoughABody → ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
    Rough.cZ (Rough.Zc x κ) ≤ C * Real.log x ^ (2 : ℝ) ∧
    ∀ N : ℕ, 1 ≤ N → |Rough.Esum x κ N| ≤ C * Real.log x ^ (2 : ℝ)

/-- n76 Lemma 5c (Rankin): `‖S_{t,E}(N,r) - S_{t,∞}(N,r)‖ ≤ C L^{-J}` for every `J`, uniformly in
`2 ≤ t ≤ Z` and in `𝔞, ν, r, N`. -/
def SmoothTail : Prop :=
  Rough.RoughABody → ∀ κ J : ℝ, 0 < κ → κ < 1 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ), 2 ≤ t → t ≤ Real.exp (Real.log x ^ (1 - κ)) →
      ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N -
          (((∑ e ∈ (primorial ⌊t⌋₊).divisors.filter
              (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N),
              mu e / (e.totient : ℝ)) : ℝ) : ℂ)‖ ≤
        C * Real.log x ^ (-J)

/-- n76 Lemmas 5a, 5b and (EP), finite (no `x`): for `max(2𝔞|ν|, 3) ≤ w ≤ t`, `1 ≤ r ≤ w`, `N ≥ 1`,
with `S(s) = S_{s,∞}(N,r)`, `b = τ(r)/φ(r)`, `g = g(N)`, `C_M = ∏_{p ∣ 2𝔞|ν|} p/(p-1)`:
`|S(t)| ≤ b`, `cZ(t) |S(t)| ≤ C_M b g`, and `|cZ(t) S(t) - cZ(w) S(w)| ≤ C_M b g (8/w + 2 T_w(N))`. -/
def EulerEP : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ν ≠ 0 → ∀ (t w : ℝ) (r N : ℕ), 3 ≤ w → ((M0 fa ν : ℕ) : ℝ) ≤ w → w ≤ t →
    1 ≤ r → (r : ℝ) ≤ w → 1 ≤ N →
    let S : ℝ → ℝ := fun s => ∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
        (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)
    let b : ℝ := (r.divisors.card : ℝ) / (r.totient : ℝ)
    let g : ℝ := ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))
    let CM : ℝ := ∏ p ∈ (M0 fa ν).primeFactors, (p : ℝ) / ((p : ℝ) - 1)
    |S t| ≤ b ∧ Rough.cZ t * |S t| ≤ CM * b * g ∧
      |Rough.cZ t * S t - Rough.cZ w * S w| ≤
        CM * b * g * (8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))

/-- n76 Lemma 6b: `J_N = Dsum(N) H_N + Δ_N` with `0 ≤ H_N ≤ C L²` and `|Δ_N| ≤ C L²/Z²`, hence
`|J_N| ≤ C L² |Dsum(N)| + C L² / Z²` for `N ≥ 1`. -/
def W2Defect : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x → ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ∑ l ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun l : ℕ => Nat.Coprime l N),
          mu d * ArcsMS.RZ (Rough.Zc x κ) d * ArithmeticFunction.vonMangoldt l *
            ArcsMS.RZ (Rough.Zc x κ) l / ((d * l).totient : ℝ)| ≤
      C * Real.log x ^ (2 : ℝ) * |Rough.Dsum x κ N| +
        C * Real.log x ^ (2 : ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2

end Cof2VrB
end


-- VrFinite1105
section
namespace VrFinite1105

open Finset

theorem weighted_convolution (Q D E : ℕ) (hDE : D * E ≤ Q)
    (a b c : ℕ → ℂ)
    (ha : ∀ d, a d ≠ 0 → d ≤ D) (hb : ∀ e, b e ≠ 0 → e ≤ E) :
    (∑ y ∈ Icc 1 Q, (∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) * c y) =
      ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 E, a d * b e * c (d * e) := by
  classical
  simp_rw [sum_mul]
  rw [sum_sigma', ← sum_product']
  refine sum_bij_ne_zero (fun p _ _ => p.2) ?_ ?_ ?_ ?_
  · intro p hp hn
    rcases mem_sigma.mp hp with ⟨hy, hp⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, hpos⟩
    have hp0 : p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := mul_ne_zero_iff.mp (hprod.symm ▸ hpos)
    have hab : a p.2.1 ≠ 0 ∧ b p.2.2 ≠ 0 := (mul_ne_zero_iff.mp hn).1 |> mul_ne_zero_iff.mp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp0.1, ha _ hab.1⟩,
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp0.2, hb _ hab.2⟩⟩
  · intro p hp hn q hq hm heq
    rcases mem_sigma.mp hp with ⟨_, hp⟩
    rcases mem_sigma.mp hq with ⟨_, hq⟩
    have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hq' := (Nat.mem_divisorsAntidiagonal.mp hq).1
    have hy : p.1 = q.1 := by rw [← hp', ← hq', heq]
    cases p; cases q
    simp_all
  · intro p hp hn
    rcases mem_product.mp hp with ⟨hd, he⟩
    rcases mem_Icc.mp hd with ⟨hd1, hdD⟩
    rcases mem_Icc.mp he with ⟨he1, heE⟩
    have hp1 : 1 ≤ p.1 * p.2 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have hpQ : p.1 * p.2 ≤ Q := (Nat.mul_le_mul hdD heE).trans hDE
    refine ⟨⟨p.1 * p.2, p⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp1, hpQ⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
        show p.1 * p.2 ≠ 0 from Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hp1)⟩⟩, hn, rfl⟩
  · intro p hp hn
    rw [(Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1]

theorem separated_primes_coprime (z : ℝ) (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0)
    (hdp : ∀ p ∈ d.primeFactors, z < (p : ℝ))
    (hep : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ z) : Nat.Coprime d e := by
  by_contra h
  obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge (hep p (hp.mem_primeFactors hpe he)))
    (hdp p (hp.mem_primeFactors hpd hd))

theorem vr_truncate (Q E r N : ℕ) (hEQ : E ≤ Q) (b : ℕ → ℂ)
    (hb : ∀ e, b e ≠ 0 → e ≤ E) : TypeI.Vr Q b r N = TypeI.Vr E b r N := by
  classical
  unfold TypeI.Vr
  symm
  apply sum_subset
  · intro e he
    rcases mem_filter.mp he with ⟨he, hp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2.trans hEQ⟩, hp⟩
  · intro e he hn
    have heE : E < e := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp he).1).1, by omega⟩,
        (mem_filter.mp he).2⟩)
    have hb0 : b e = 0 := by
      by_contra hb0
      exact (not_le_of_gt heE) (hb e hb0)
    simp [hb0]

theorem vr_convolution (Q D E r N : ℕ) (hD : 1 ≤ D) (hDE : D * E ≤ Q)
    (a b : ℕ → ℂ)
    (ha : ∀ d, a d ≠ 0 → d ≤ D) (hb : ∀ e, b e ≠ 0 → e ≤ E)
    (hcop : ∀ d e, 1 ≤ d → 1 ≤ e → a d ≠ 0 → b e ≠ 0 → Nat.Coprime d e)
    (hr : ∀ d, 1 ≤ d → a d ≠ 0 → Nat.Coprime d r) :
    TypeI.Vr Q (fun y => ∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) r N =
      (∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d N), a d / (d.totient : ℂ)) *
        TypeI.Vr Q b r N := by
  classical
  let c : ℕ → ℂ := fun y => if r ∣ y ∧ Nat.Coprime y N then (y.totient : ℂ)⁻¹ else 0
  have hleft : TypeI.Vr Q (fun y => ∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) r N =
      ∑ y ∈ Icc 1 Q, (∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) * c y := by
    simp [TypeI.Vr, c, sum_filter, mul_ite, div_eq_mul_inv]
  rw [hleft, weighted_convolution Q D E hDE a b c ha hb]
  rw [vr_truncate Q E r N (by nlinarith) b hb]
  simp only [TypeI.Vr, sum_filter, div_eq_mul_inv]
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  by_cases had : a d = 0
  · simp [had]
  by_cases hbe : b e = 0
  · simp [hbe]
  have hd1 := (mem_Icc.mp hd).1
  have he1 := (mem_Icc.mp he).1
  have hde := hcop d e hd1 he1 had hbe
  have hrd := (hr d hd1 had).symm.dvd_mul_left (n := e)
  have hphi : ((d * e).totient : ℂ) = (d.totient : ℂ) * (e.totient : ℂ) := by
    rw [Nat.totient_mul hde, Nat.cast_mul]
  simp only [c, hrd, Nat.coprime_mul_iff_left, hphi, mul_inv_rev]
  split_ifs <;> simp_all <;> ring

theorem convolution_support (D E : ℕ) (a b : ArithmeticFunction ℂ)
    (ha : ∀ d, a d ≠ 0 → d ≤ D) (hb : ∀ e, b e ≠ 0 → e ≤ E)
    (n : ℕ) (hn : (a * b) n ≠ 0) : n ≤ D * E := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨p, hp, hab⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hprod]
  exact Nat.mul_le_mul (ha _ (mul_ne_zero_iff.mp hab).1) (hb _ (mul_ne_zero_iff.mp hab).2)

theorem convolution_rough (z : ℝ) (a b : ArithmeticFunction ℂ)
    (ha : ∀ d, a d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ))
    (hb : ∀ e, b e ≠ 0 → ∀ p ∈ e.primeFactors, z < (p : ℝ))
    (n : ℕ) (hn : (a * b) n ≠ 0) : ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨q, hq, hab⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hq).1
  have hq0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hq
  intro p hp
  rw [← hprod, Nat.primeFactors_mul hq0.1 hq0.2] at hp
  rcases mem_union.mp hp with hp | hp
  · exact ha q.1 (mul_ne_zero_iff.mp hab).1 p hp
  · exact hb q.2 (mul_ne_zero_iff.mp hab).2 p hp

theorem cutoff (x : ℝ) (hx : 1 ≤ x) :
    ⌊x ^ (1 / 5 : ℝ)⌋₊ ^ 2 * ⌊x ^ (1 / 100 : ℝ)⌋₊ ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := by
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  apply (Nat.le_floor_iff (Real.rpow_nonneg hxp.le _)).mpr
  push_cast
  calc
    (⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ) ^ 2 * (⌊x ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤
        (x ^ (1 / 5 : ℝ)) ^ 2 * x ^ (1 / 100 : ℝ) := by
      gcongr
      · exact Nat.floor_le (Real.rpow_nonneg hxp.le _)
      · exact Nat.floor_le (Real.rpow_nonneg hxp.le _)
    _ = x ^ (41 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
      norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

end VrFinite1105
end


-- VrFactor1105
section
namespace VrFactor1105

open Finset Cof2Plan VrFinite1105

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cut_rough_support (U z : ℝ) (f : ℕ → ℝ) (d : ℕ)
    (hd : ((if (d : ℝ) ≤ U then f d * ArcsMS.RZ z d else 0 : ℝ) : ℂ) ≠ 0) :
    d ≤ ⌊U⌋₊ ∧ ∀ p ∈ d.primeFactors, z < (p : ℝ) := by
  have hdU : (d : ℝ) ≤ U := by
    by_contra h
    simp [h] at hd
  have hz : ArcsMS.RZ z d ≠ 0 := by
    intro h
    simp [hdU, h] at hd
  refine ⟨(Nat.le_floor_iff ((Nat.cast_nonneg d).trans hdU)).mpr hdU, ?_⟩
  by_contra h
  exact hz (by rw [ArcsMS.RZ, if_neg h])

theorem factor_at_one (x κ : ℝ) (fa : ℕ) (ν : ℤ) (r N : ℕ)
    (hx : 1 ≤ x) (hr1 : 1 ≤ r) (hrz : (r : ℝ) ≤ Rough.Zc x κ) :
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1a x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Dsum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1 x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Esum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W2 x κ fa ν y : ℝ) : ℂ)) r N =
        (((∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
            ∑ l ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun l : ℕ => Nat.Coprime l N),
              mu d * ArcsMS.RZ (Rough.Zc x κ) d * ArithmeticFunction.vonMangoldt l *
                ArcsMS.RZ (Rough.Zc x κ) l / ((d * l).totient : ℝ)) : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N := by
  classical
  let U : ℝ := x ^ (1 / 5 : ℝ)
  let z : ℝ := Rough.Zc x κ
  let m : ℕ := ⌊U⌋₊
  let E : ℕ := ⌊x ^ (1 / 100 : ℝ)⌋₊
  let Q : ℕ := ⌊x ^ (9 / 20 : ℝ)⌋₊
  let a : ArithmeticFunction ℂ := ⟨fun d =>
    ((if (d : ℝ) ≤ U then mu d * ArcsMS.RZ z d else 0 : ℝ) : ℂ), by simp [mu]⟩
  let c : ArithmeticFunction ℂ := ⟨fun l =>
    ((if (l : ℝ) ≤ U then ArithmeticFunction.vonMangoldt l * ArcsMS.RZ z l else 0 : ℝ) : ℂ), by simp⟩
  let al : ArithmeticFunction ℂ := ⟨fun d => -a d * (Real.log (d : ℝ) : ℂ), by simp⟩
  let b : ArithmeticFunction ℂ := ⟨fun e => ((muE x fa ν z e : ℝ) : ℂ), by simp [muE, mu]⟩
  have hm : 1 ≤ m := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) _)).mpr
    (by simpa [U] using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 5))
  have hbound : m ^ 2 * E ≤ Q := cutoff x hx
  have hpair : m * E ≤ Q := (Nat.mul_le_mul_right E (by nlinarith : m ≤ m ^ 2)).trans hbound
  have ha : ∀ d, a d ≠ 0 → d ≤ m := by
    intro d hd
    exact (cut_rough_support U z mu d hd).1
  have hc : ∀ l, c l ≠ 0 → l ≤ m := by
    intro l hl
    exact (cut_rough_support U z ArithmeticFunction.vonMangoldt l hl).1
  have hap : ∀ d, a d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ) := by
    intro d hd
    exact (cut_rough_support U z mu d hd).2
  have hcp : ∀ l, c l ≠ 0 → ∀ p ∈ l.primeFactors, z < (p : ℝ) := by
    intro l hl
    exact (cut_rough_support U z ArithmeticFunction.vonMangoldt l hl).2
  have hal_a : ∀ d, al d ≠ 0 → a d ≠ 0 := by
    intro d hd h
    simp [al, h] at hd
  have hal : ∀ d, al d ≠ 0 → d ≤ m := fun d hd => ha d (hal_a d hd)
  have halp : ∀ d, al d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ) :=
    fun d hd => hap d (hal_a d hd)
  have hbprop : ∀ e, b e ≠ 0 → Pfr fa ν z e ∧ e ≤ E := by
    intro e he
    by_cases h : Pfr fa ν z e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
    · exact ⟨h.1, (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) _)).mpr h.2⟩
    · exact False.elim (he (by change ((muE x fa ν z e : ℝ) : ℂ) = 0; rw [muE, if_neg h]; rfl))
  have hb : ∀ e, b e ≠ 0 → e ≤ E := fun e he => (hbprop e he).2
  have hbp : ∀ e, b e ≠ 0 → ∀ p ∈ e.primeFactors, (p : ℝ) ≤ z :=
    fun e he => (hbprop e he).1.2.2
  have hrp : ∀ p ∈ r.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    exact (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans hrz
  have pair_cop (v : ArithmeticFunction ℂ)
      (hv : ∀ d, v d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ)) :
      (∀ d e, 1 ≤ d → 1 ≤ e → v d ≠ 0 → b e ≠ 0 → Nat.Coprime d e) ∧
      (∀ d, 1 ≤ d → v d ≠ 0 → Nat.Coprime d r) := by
    constructor
    · intro d e hd he hvd hbe
      exact separated_primes_coprime z d e (by omega) (by omega) (hv d hvd) (hbp e hbe)
    · intro d hd hvd
      exact separated_primes_coprime z d r (by omega) (by omega) (hv d hvd) hrp
  have hWa : ∀ y, ((W1a x κ fa ν y : ℝ) : ℂ) = (a * b) y := by
    intro y
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => a d * b e)]
    simp only [W1a, Complex.ofReal_sum, Complex.ofReal_mul]
    apply sum_congr rfl
    intro d hd
    rfl
  have hWl : ∀ y, ((W1 x κ fa ν y : ℝ) : ℂ) = (al * b) y := by
    intro y
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => al d * b e)]
    simp only [W1, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, sum_neg_distrib]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    dsimp [al, a, b, U, z]
    split_ifs <;> push_cast <;> ring
  have hWc : ∀ y, ((W2 x κ fa ν y : ℝ) : ℂ) = ((a * c) * b) y := by
    intro y
    rw [mul_assoc, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e => a d * (c * b) e)]
    simp_rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun l e => c l * b e)]
    simp only [W2, Complex.ofReal_sum, Complex.ofReal_mul]
    rfl
  have hdU : ∀ d ∈ Icc 1 m, (d : ℝ) ≤ U := by
    intro d hd
    exact (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) _)).mp (mem_Icc.mp hd).2
  have hDa : (∑ d ∈ (Icc 1 m).filter (fun d => Nat.Coprime d N), a d / (d.totient : ℂ)) =
      ((Rough.Dsum x κ N : ℝ) : ℂ) := by
    simp only [Rough.Dsum, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    apply sum_congr rfl
    intro d hd
    simp [a, hdU d (mem_filter.mp hd).1, z, mu, mul_comm]
  have hDl : (∑ d ∈ (Icc 1 m).filter (fun d => Nat.Coprime d N), al d / (d.totient : ℂ)) =
      ((Rough.Esum x κ N : ℝ) : ℂ) := by
    simp only [Rough.Esum, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    simp [al, a, hdU d (mem_filter.mp hd).1, z, mu]
    ring
  let J : ℝ := ∑ d ∈ (Icc 1 m).filter (fun d => Nat.Coprime d N),
    ∑ l ∈ (Icc 1 m).filter (fun l => Nat.Coprime l N),
      mu d * ArcsMS.RZ z d * ArithmeticFunction.vonMangoldt l * ArcsMS.RZ z l / ((d * l).totient : ℝ)
  have hDac : (∑ d ∈ (Icc 1 (m ^ 2)).filter (fun d => Nat.Coprime d N),
      (a * c) d / (d.totient : ℂ)) = (J : ℂ) := by
    let v : ℕ → ℂ := fun y => if Nat.Coprime y N then (y.totient : ℂ)⁻¹ else 0
    calc
      _ = ∑ y ∈ Icc 1 (m ^ 2), (∑ p ∈ y.divisorsAntidiagonal, a p.1 * c p.2) * v y := by
        simp [ArithmeticFunction.mul_apply, v, sum_filter, mul_ite, div_eq_mul_inv]
      _ = ∑ d ∈ Icc 1 m, ∑ l ∈ Icc 1 m, a d * c l * v (d * l) :=
        weighted_convolution (m ^ 2) m m (by nlinarith) a c v ha hc
      _ = (J : ℂ) := by
        simp only [J, sum_filter, apply_ite, Complex.ofReal_zero, Complex.ofReal_sum,
          Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
        apply sum_congr rfl
        intro d hd
        by_cases hdN : Nat.Coprime d N
        · simp only [if_pos hdN]
          apply sum_congr rfl
          intro l hl
          simp only [v, Nat.coprime_mul_iff_left, hdN, true_and]
          by_cases hlN : Nat.Coprime l N
          · simp [hlN, a, c, hdU d hd, hdU l hl]
            split_ifs <;> simp_all <;> ring
          · simp [hlN]
        · simp only [if_neg hdN]
          apply sum_eq_zero
          intro l hl
          simp [v, Nat.coprime_mul_iff_left, hdN]
  have hVa := vr_convolution Q m E r N hm hpair a b ha hb (pair_cop a hap).1 (pair_cop a hap).2
  have hVl := vr_convolution Q m E r N hm hpair al b hal hb (pair_cop al halp).1 (pair_cop al halp).2
  have hac := convolution_support m m a c ha hc
  have hacp := convolution_rough z a c hap hcp
  have hVc := vr_convolution Q (m ^ 2) E r N (by nlinarith) hbound (fun d => (a * c) d) b
    (by simpa [pow_two] using hac) hb (pair_cop (a * c) hacp).1 (pair_cop (a * c) hacp).2
  rw [hDa] at hVa
  rw [hDl] at hVl
  rw [hDac] at hVc
  simp_rw [← ArithmeticFunction.mul_apply] at hVa hVl hVc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hWa, b, ArithmeticFunction.coe_mk, Q, z] using hVa
  · simpa only [hWl, b, ArithmeticFunction.coe_mk, Q, z] using hVl
  · simpa only [hWc, b, ArithmeticFunction.coe_mk, Q, J, m, U, z] using hVc

theorem vrFactor : Cof2VrB.VrFactor := by
  refine ⟨1, ?_⟩
  intro x hx κ fa ν r N hr hrz hN
  exact factor_at_one x κ fa ν r N hx hr hrz


end VrFactor1105
end


-- VrSumFinite1105
section
namespace VrSumFinite1105

open Finset Cof2Plan Dirty EngineEnd

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_mt_bound (hcount : Cof2VrB.CondCount)
    (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x R w H K u v M : ℝ)
    (lam W W' : ℕ → ℝ)
    (hR : 1 ≤ R) (hw : 0 < w) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hlam : ∀ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)), |lam n| ≤ H)
    (hF : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
      ‖TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ *
        (∏ p ∈ (((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors, (1 + 3 / (p : ℝ))) ≤ M)
    (hFT : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
      ‖TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ *
        (∏ p ∈ (((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ ((((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors).filter
          (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤ M / w)
    (hpt : ∀ j ∈ range ⌊R⌋₊, ∀ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
      ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (((fa : ℤ) * (n : ℤ) + ν).toNat) -
        TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) (j + 1) (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
      K * (u + (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) *
        (∏ p ∈ (((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors, (1 + 3 / (p : ℝ))) *
        (v + ∑ p ∈ ((((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors).filter
          (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))) :
    ‖MT X ξ γ fa ν x lam W R - MT X ξ γ fa ν x lam W' R‖ ≤
      H * K * M * (u * R ^ 2 + (v + 1 / w) * (R * (1 + Real.log R))) := by
  classical
  let s := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν))
  let N : ℕ → ℕ := fun n => ((fa : ℤ) * (n : ℤ) + ν).toNat
  let F : ℕ → ℂ := fun n => TypeI.Fb X (sig ξ) γ (N n)
  let g : ℕ → ℝ := fun n => ∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))
  let T : ℕ → ℝ := fun n => ∑ p ∈ (N n).primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)
  let b : ℕ → ℝ := fun j => ((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)
  let delta : ℕ → ℕ → ℂ := fun j n =>
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (N n) -
      TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) (j + 1) (N n)
  have hg : ∀ n, 1 ≤ g n := by
    intro n
    apply one_le_prod₀
    intro p hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hdiv : (0 : ℝ) ≤ 3 / (p : ℝ) := div_nonneg (by norm_num) hp0
    linarith
  have hF0 : ∑ n ∈ s, ‖F n‖ ≤ M := by
    apply le_trans (sum_le_sum (fun n hn => ?_)) hF
    exact le_mul_of_one_le_right (norm_nonneg _) (hg n)
  have hb0 : ∀ j, 0 ≤ b j := by intro j; dsimp [b]; positivity
  have hinner : ∀ j ∈ range ⌊R⌋₊, ∀ ψ : DirichletCharacter ℂ (j + 1),
      ‖∑ n ∈ s, ((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1)) * delta j n‖ ≤
        H * K * M * (u + b j * (v + 1 / w)) := by
    intro j hj ψ
    calc
      _ ≤ ∑ n ∈ s, ‖((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1)) * delta j n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ s, H * ‖F n‖ * (K * (u + b j * g n * (v + T n))) := by
        apply sum_le_sum
        intro n hn
        have hcoef : ‖((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1))‖ ≤ H * ‖F n‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            _ ≤ H * ‖F n‖ * 1 := by gcongr; exact hlam n hn; exact ψ.norm_le_one _
            _ = H * ‖F n‖ := mul_one _
        rw [norm_mul]
        exact mul_le_mul hcoef (hpt j hj n hn) (norm_nonneg _) (mul_nonneg hH (norm_nonneg _))
      _ = (H * K * u) * (∑ n ∈ s, ‖F n‖) +
          (H * K * b j * v) * (∑ n ∈ s, ‖F n‖ * g n) +
          (H * K * b j) * (∑ n ∈ s, ‖F n‖ * g n * T n) := by
        calc
          _ = ∑ n ∈ s, ((H * K * u) * ‖F n‖ +
              (H * K * b j * v) * (‖F n‖ * g n) + (H * K * b j) * (‖F n‖ * g n * T n)) := by
            apply sum_congr rfl
            intro n hn
            ring
          _ = _ := by simp only [sum_add_distrib, ← mul_sum]
      _ ≤ (H * K * u) * M + (H * K * b j * v) * M + (H * K * b j) * (M / w) := by
        gcongr
      _ = H * K * M * (u + b j * (v + 1 / w)) := by ring
  have hdiff : MT X ξ γ fa ν x lam W R - MT X ξ γ fa ν x lam W' R =
      ∑ j ∈ range ⌊R⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
            ∑ n ∈ s, ((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1)) * delta j n := by
    simp only [MT, s, F, N, delta, mul_sub, sum_sub_distrib]
  rw [hdiff]
  calc
    _ ≤ ∑ j ∈ range ⌊R⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
          H * K * M * (u + b j * (v + 1 / w)) := by
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro j hj
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro ψ hψ
      rw [norm_mul, show ‖(starRingEnd ℂ) (ψ (ν : ZMod (j + 1)))‖ =
        ‖ψ (ν : ZMod (j + 1))‖ from Complex.norm_conj _]
      calc
        _ ≤ 1 * (H * K * M * (u + b j * (v + 1 / w))) :=
          mul_le_mul (ψ.norm_le_one _) (hinner j hj ψ) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ = H * K * M * (u * (∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ)) +
        (v + 1 / w) * (∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) * b j)) := by
      simp only [sum_const, nsmul_eq_mul]
      let count : ℕ → ℝ := fun j =>
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ)
      change (∑ j ∈ range ⌊R⌋₊, count j * (H * K * M * (u + b j * (v + 1 / w)))) =
        H * K * M * (u * (∑ j ∈ range ⌊R⌋₊, count j) +
          (v + 1 / w) * (∑ j ∈ range ⌊R⌋₊, count j * b j))
      calc
        _ = ∑ j ∈ range ⌊R⌋₊, ((H * K * M * u) * count j +
            (H * K * M * (v + 1 / w)) * (count j * b j)) := by
          apply sum_congr rfl
          intro j hj
          ring
        _ = _ := by simp only [sum_add_distrib, ← mul_sum]; ring
    _ ≤ H * K * M * (u * R ^ 2 + (v + 1 / w) * (R * (1 + Real.log R))) := by
      have hc := hcount R hR
      gcongr
      · exact hc.1
      · exact hc.2

end VrSumFinite1105
end


-- VrSum1105
section
namespace VrSum1105

open Finset Cof2Plan Dirty EngineEnd VrSumFinite1105

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem affine_range (x : ℝ) (fa : ℕ) (ν : ℤ) (hx : 1 ≤ x)
    (hfa : 1 ≤ fa) (hν : |(ν : ℝ)| + 1 ≤ x)
    (n : ℕ) (hn : n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :
    1 ≤ ((fa : ℤ) * (n : ℤ) + ν).toNat ∧
    ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) ≤ (2 * (fa : ℝ) + 1) * x ∧
    ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) = (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by
  have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hn2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * x)).mp (mem_Ioc.mp hn).2
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  have hmul : (n : ℝ) ≤ (fa : ℝ) * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) hfaR
  have hpos : (1 : ℝ) ≤ (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by
    have hv := neg_abs_le (ν : ℝ)
    linarith
  have hposZ : (0 : ℤ) ≤ (fa : ℤ) * (n : ℤ) + ν := by exact_mod_cast (show (0 : ℝ) ≤ (fa : ℝ) * (n : ℝ) + (ν : ℝ) by linarith)
  have hcastZ : (((fa : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (fa : ℤ) * (n : ℤ) + ν := Int.toNat_of_nonneg hposZ
  have hcast : ((((fa : ℤ) * (n : ℤ) + ν).toNat : ℕ) : ℝ) = (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by exact_mod_cast hcastZ
  refine ⟨?_, ?_, hcast⟩
  · exact_mod_cast (hcast ▸ hpos)
  · rw [hcast]
    have hv := le_abs_self (ν : ℝ)
    have hmul2 := mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg fa : (0 : ℝ) ≤ (fa : ℝ))
    nlinarith

theorem power_count (L A B w : ℝ) (hL : 1 ≤ L) (hA : 0 < A) (hB : A + 2 ≤ B)
    (hw : L ^ (2 * B) ≤ w) :
    L * (L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2 +
      (L ^ (-A - B - 2) + 1 / w) * (L ^ B * (1 + Real.log (L ^ B)))) ≤
        (3 + 2 * B) * L ^ (-A) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hB0 : 0 ≤ B := by linarith
  have hR1 : 1 ≤ L ^ B := Real.one_le_rpow hL hB0
  have hlog0 : 0 ≤ Real.log (L ^ B) := Real.log_nonneg hR1
  have hlog : 1 + Real.log (L ^ B) ≤ (1 + B) * L := by
    rw [Real.log_rpow hLp]
    have hl := Real.log_le_sub_one_of_pos hLp
    nlinarith [mul_le_mul_of_nonneg_left (le_trans hl (by linarith : L - 1 ≤ L)) hB0]
  have hwi : 1 / w ≤ L ^ (-2 * B) := by
    calc
      _ ≤ 1 / L ^ (2 * B) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLp _) hw
      _ = L ^ (-2 * B) := by rw [show -2 * B = -(2 * B) by ring, Real.rpow_neg hLp.le]; simp [one_div]
  have h0 : L * L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2 = L ^ (-A) := by
    conv_rhs => rw [show -A = 1 + (-A - 2 * B - 1) + B * 2 by ring]
    rw [Real.rpow_add hLp, Real.rpow_add hLp, Real.rpow_mul hLp.le]
    norm_num
  have h1 : L * L ^ (-A - B - 2) * L ^ B * L = L ^ (-A) := by
    conv_rhs => rw [show -A = 1 + (-A - B - 2) + B + 1 by ring]
    simp only [Real.rpow_add hLp, Real.rpow_one]
  have h2 : L * L ^ (-2 * B) * L ^ B * L = L ^ (2 - B) := by
    conv_rhs => rw [show 2 - B = 1 + (-2 * B) + B + 1 by ring]
    simp only [Real.rpow_add hLp, Real.rpow_one]
  have htail : L ^ (2 - B) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    _ ≤ L * (L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2 +
        (L ^ (-A - B - 2) + L ^ (-2 * B)) * (L ^ B * ((1 + B) * L))) := by
      gcongr
    _ = (L * L ^ (-A - 2 * B - 1) * (L ^ B) ^ 2) +
        (1 + B) * (L * L ^ (-A - B - 2) * L ^ B * L) +
        (1 + B) * (L * L ^ (-2 * B) * L ^ B * L) := by ring
    _ = L ^ (-A) + (1 + B) * L ^ (-A) + (1 + B) * L ^ (2 - B) := by rw [h0, h1, h2]
    _ ≤ L ^ (-A) + (1 + B) * L ^ (-A) + (1 + B) * L ^ (-A) := by gcongr
    _ = (3 + 2 * B) * L ^ (-A) := by ring

theorem vrSum (hmoment : Cof2VrB.FbMoment) (hcount : Cof2VrB.CondCount) : Cof2Vr.VrSum := by
  classical
  intro hV c θ A fa K0 B hc hA hfa hB Cflat hCflat ν hν
  obtain ⟨CF, xF, hCF, hmoment⟩ := hmoment hV c θ K0 hc Cflat hCflat
  refine ⟨2 * CF * (2 * (fa : ℝ) + 1) * (3 + 2 * B),
    max xF (max (Real.exp 2) (|(ν : ℝ)| + 1)), ?_, ?_⟩
  · have hB0 : 0 ≤ B := by linarith
    positivity
  · intro x hx X hX ξ γ w hband hξ hγ hw lam W W' K hlam hK hpt
    have hxF : xF ≤ x := (le_max_left _ _).trans hx
    have hxexp : Real.exp 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxν : |(ν : ℝ)| + 1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hxexp
    have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hL2 : 2 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 2) hxexp
    have hL1 : 1 ≤ Real.log x := by linarith
    have hLp : 0 < Real.log x := by linarith
    have hB0 : 0 ≤ B := by linarith
    have hR : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB0
    have hw2 : 2 ≤ w := by
      apply le_trans ?_ hw
      apply le_trans hL2
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 2 * B by linarith)
    have hwpos : 0 < w := by linarith
    let Y : ℝ := (2 * (fa : ℝ) + 1) * x
    have hY : 1 ≤ Y := by dsimp [Y]; nlinarith [show (0 : ℝ) ≤ (fa : ℝ) from Nat.cast_nonneg fa]
    have hm := hmoment x hxF X hX ξ γ hband hξ hγ Y w hY hw2
    let s := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν))
    let N : ℕ → ℕ := fun n => ((fa : ℤ) * (n : ℤ) + ν).toNat
    have hN : ∀ n ∈ s, 1 ≤ N n ∧ (N n : ℝ) ≤ Y ∧
        (N n : ℝ) = (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by
      intro n hn
      exact affine_range x fa ν hx1 hfa hxν n (mem_filter.mp hn).1
    have hNinj : Set.InjOn N s := by
      intro n hn m hm heq
      have hcast : (N n : ℝ) = (N m : ℝ) := by exact_mod_cast heq
      have hprod : (fa : ℝ) * (n : ℝ) = (fa : ℝ) * (m : ℝ) := by
        rw [(hN n hn).2.2, (hN m hm).2.2] at hcast
        linarith
      have hfa0 : (fa : ℝ) ≠ 0 := by
        have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
        linarith
      exact_mod_cast mul_left_cancel₀ hfa0 hprod
    have hsum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) : ∑ n ∈ s, f (N n) ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, f n := by
      apply sum_le_sum_of_injOn N hNinj
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        exact mem_Icc.mpr ⟨(hN n hn).1, (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ Y)).mpr (hN n hn).2.1⟩
      · intro n hn
        exact le_rfl
      · intro n hn hnot
        exact hf n
    have hFg : ∑ n ∈ s, ‖TypeI.Fb X (sig ξ) γ (N n)‖ *
        (∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))) ≤ CF * Y := by
      apply le_trans (hsum (fun n => ‖TypeI.Fb X (sig ξ) γ n‖ *
        (∏ p ∈ n.primeFactors, (1 + 3 / (p : ℝ)))) (by intro n; positivity)) hm.1
    have hFgT : ∑ n ∈ s, ‖TypeI.Fb X (sig ξ) γ (N n)‖ *
        (∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ (N n).primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤ CF * Y / w := by
      apply le_trans (hsum (fun n => ‖TypeI.Fb X (sig ξ) γ n‖ *
        (∏ p ∈ n.primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ n.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))
        (by intro n; positivity)) hm.2
    have hLam : ∀ n ∈ s, |lam n| ≤ 2 * Real.log x := by
      intro n hn
      obtain hlam | hlam := hlam
      · subst lam
        norm_num
        linarith
      · subst lam
        have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
        have hn2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * x)).mp
          (mem_Ioc.mp (mem_filter.mp hn).1).2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
        rw [abs_of_nonneg (Real.log_nonneg hn1)]
        have hl := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ)) hn2
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxp.ne'] at hl
        have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
    have hpoint : ∀ j ∈ range ⌊Real.log x ^ B⌋₊, ∀ n ∈ s,
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (N n) -
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) (j + 1) (N n)‖ ≤
          K * (Real.log x ^ (-A - 2 * B - 1) +
            (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) *
              (∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))) *
              (Real.log x ^ (-A - B - 2) +
                ∑ p ∈ (N n).primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))) := by
      intro j hj n hn
      apply hpt (j + 1) (by omega)
      · exact (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ Real.log x ^ B)).mp
          (Nat.succ_le_of_lt (mem_range.mp hj))
      · exact (hN n hn).1
      · exact (hN n hn).2.1
    have hb := finite_mt_bound hcount X ξ γ fa ν x (Real.log x ^ B) w (2 * Real.log x) K
      (Real.log x ^ (-A - 2 * B - 1)) (Real.log x ^ (-A - B - 2)) (CF * Y) lam W W'
      hR hwpos (by positivity) hK (by positivity) (by positivity) (by positivity) hLam hFg hFgT hpoint
    calc
      _ ≤ 2 * Real.log x * K * (CF * Y) *
          (Real.log x ^ (-A - 2 * B - 1) * (Real.log x ^ B) ^ 2 +
            (Real.log x ^ (-A - B - 2) + 1 / w) * (Real.log x ^ B * (1 + Real.log (Real.log x ^ B)))) := hb
      _ = (2 * CF * (2 * (fa : ℝ) + 1) * K * x) *
          (Real.log x * (Real.log x ^ (-A - 2 * B - 1) * (Real.log x ^ B) ^ 2 +
            (Real.log x ^ (-A - B - 2) + 1 / w) * (Real.log x ^ B * (1 + Real.log (Real.log x ^ B))))) := by
        dsimp [Y]
        ring
      _ ≤ (2 * CF * (2 * (fa : ℝ) + 1) * K * x) * ((3 + 2 * B) * Real.log x ^ (-A)) := by
        exact mul_le_mul_of_nonneg_left
          (power_count (Real.log x) A B w hL1 hA (by linarith) hw) (by positivity)
      _ = _ := by ring


end VrSum1105
end


-- EulerFinite1105
section
namespace EulerFinite1105

open Finset Cof2Plan

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sum_divisors_dvd (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (r q : ℕ) (hr : r ≠ 0) (hq : q ≠ 0) (hcop : Nat.Coprime r q) :
    (∑ e ∈ (r * q).divisors.filter (fun e => r ∣ e), f e) =
      f r * ∑ d ∈ q.divisors, f d := by
  classical
  rw [mul_sum]
  symm
  refine sum_bij (fun d _ => r * d) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hd), mul_ne_zero hr hq⟩, dvd_mul_right r d⟩
  · intro d hd e he hde
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) hde
  · intro e he
    rcases mem_filter.mp he with ⟨he, hre⟩
    obtain ⟨d, rfl⟩ := hre
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, hq⟩, rfl⟩
    exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr)).mp (Nat.dvd_of_mem_divisors he)
  · intro d hd
    exact (hf.map_mul_of_coprime (hcop.of_dvd_right (Nat.dvd_of_mem_divisors hd))).symm

theorem masked_multiplicative (M N : ℕ) :
    ArithmeticFunction.IsMultiplicative
      (⟨(fun e => if Nat.Coprime e M ∧ Nat.Coprime e N then mu e / (e.totient : ℝ) else 0),
        by simp [mu]⟩ : ArithmeticFunction ℝ) := by
  classical
  constructor
  · simp [mu]
  · intro a b hab
    change (if Nat.Coprime (a * b) M ∧ Nat.Coprime (a * b) N then
        mu (a * b) / ((a * b).totient : ℝ) else 0) =
      (if Nat.Coprime a M ∧ Nat.Coprime a N then mu a / (a.totient : ℝ) else 0) *
        (if Nat.Coprime b M ∧ Nat.Coprime b N then mu b / (b.totient : ℝ) else 0)
    have hmu : mu (a * b) = mu a * mu b := by
      dsimp [mu]
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
    rw [hmu, Nat.totient_mul hab, Nat.cast_mul]
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem primorial_divisor_identity (s : ℝ) (M N r : ℕ) (hr : r ≠ 0)
    (hrP : r ∣ primorial ⌊s⌋₊) :
    (∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
      (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)) =
      (if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
      ∏ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0)) := by
  classical
  let P : ℕ := primorial ⌊s⌋₊
  let q : ℕ := P / r
  let f : ArithmeticFunction ℝ := ⟨fun e =>
    if Nat.Coprime e M ∧ Nat.Coprime e N then mu e / (e.totient : ℝ) else 0, by simp [mu]⟩
  have hf : f.IsMultiplicative := masked_multiplicative M N
  have hP0 : P ≠ 0 := primorial_ne_zero _
  have hfactor : r * q = P := Nat.mul_div_cancel' hrP
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hfactor; exact hP0 hfactor.symm
  have hPsf : Squarefree P := squarefree_primorial _
  have hrsf : Squarefree (r * q) := hfactor ▸ hPsf
  have hcop : Nat.Coprime r q := Nat.coprime_of_squarefree_mul hrsf
  have hqsf : Squarefree q := hPsf.squarefree_of_dvd ⟨r, by simpa [mul_comm] using hfactor.symm⟩
  have hsum := sum_divisors_dvd f hf r q hr hq0 hcop
  rw [hfactor, ← hf.prodPrimeFactors_one_add_of_squarefree hqsf] at hsum
  calc
    _ = ∑ e ∈ P.divisors.filter (fun e => r ∣ e), f e := by
      simp only [sum_filter, f, ArithmeticFunction.coe_mk]
      apply sum_congr rfl
      intro e he
      split_ifs <;> simp_all
    _ = _ := hsum

theorem product_variation {ι : Type*} (s : Finset ι) (f : ι → ℝ) (H C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ t ⊆ s, |H * ∏ p ∈ t, f p| ≤ C) :
    |H * ∏ p ∈ s, f p - H| ≤ C * ∑ p ∈ s, |f p - 1| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have ih' := ih (fun t ht => hbound t (ht.trans (subset_insert _ _)))
    have hs := hbound s (subset_insert _ _)
    rw [prod_insert hp, sum_insert hp]
    calc
      _ = |(H * ∏ q ∈ s, f q) * (f p - 1) + (H * ∏ q ∈ s, f q - H)| := by congr 1; ring
      _ ≤ |(H * ∏ q ∈ s, f q) * (f p - 1)| + |H * ∏ q ∈ s, f q - H| := abs_add_le _ _
      _ ≤ C * |f p - 1| + C * ∑ q ∈ s, |f q - 1| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) ih'
      _ = _ := by ring

theorem reciprocal_square_tail (w : ℝ) (hw : 2 ≤ w) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, w < (p : ℝ) ∧ p ≤ n) :
    ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / w := by
  let k : ℕ := ⌊w⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff w).mpr (by linarith)
  have hk0 : k ≠ 0 := by omega
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkw : w / 2 ≤ (k : ℝ) := by
    have ht := Nat.lt_floor_add_one w
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp [k]
    dsimp [k] at hkR
    linarith
  calc
    _ = ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ := by simp only [one_div]
    _ ≤ ∑ p ∈ Ioc k (max k n), ((p : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : (0 : ℝ) ≤ w)).mpr (hs p hp).1,
          (hs p hp).2.trans (le_max_right _ _)⟩
      · intro p hp hnot
        positivity
    _ ≤ (k : ℝ)⁻¹ - ((max k n : ℕ) : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub hk0 (le_max_left _ _)
    _ ≤ 1 / (k : ℝ) := by simp only [one_div]; have h := inv_nonneg.mpr (Nat.cast_nonneg (max k n) : (0 : ℝ) ≤ _); linarith
    _ ≤ 2 / w := by
      calc
        _ ≤ 1 / (w / 2) := one_div_le_one_div_of_le (by linarith) hkw
        _ = 2 / w := by ring

theorem local_decrement (p : ℝ) (hp : 2 ≤ p) :
    |p * (p - 2) / (p - 1) ^ 2 - 1| ≤ 4 / p ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have heq : p * (p - 2) / (p - 1) ^ 2 - 1 = -(1 / (p - 1) ^ 2) := by
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (p - 1) ^ 2) (by positivity : (0 : ℝ) < p ^ 2)).mpr
  nlinarith

theorem local_increment (p : ℝ) (hp : 2 ≤ p) : |p / (p - 1) - 1| ≤ 2 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have heq : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  rw [heq, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ hp1 hp0).mpr
  nlinarith

theorem first_bound (s : ℝ) (M N r : ℕ) (hM : 2 ∣ M) (hr : 1 ≤ r) :
    |∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
      (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)| ≤
        1 / (r.totient : ℝ) := by
  classical
  by_cases hrP : r ∣ primorial ⌊s⌋₊
  · rw [primorial_divisor_identity s M N r (by omega) hrP, abs_mul]
    have hfactor : ∀ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        |1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0)| ≤ 1 := by
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      by_cases h : Nat.Coprime p M ∧ Nat.Coprime p N
      · rw [if_pos h]
        have hp2 : p ≠ 2 := by
          intro hh
          subst p
          exact (Nat.prime_two.coprime_iff_not_dvd.mp h.1) hM
        have hp3 : 3 ≤ p := by have := hpprime.two_le; omega
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have heq : mu p / (p.totient : ℝ) = -(1 / ((p : ℝ) - 1)) := by
          simp [mu, ArithmeticFunction.moebius_apply_prime hpprime, Nat.totient_prime hpprime,
            Nat.cast_sub hpprime.one_le, div_eq_mul_inv]
        rw [heq]
        have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hle : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
          apply (div_le_one hpos).mpr
          linarith
        rw [abs_of_nonneg (by linarith)]
        have hnonneg : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
        linarith
      · simp only [if_neg h, add_zero, abs_one, le_refl]
    have hprod : |∏ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0))| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) hfactor
    have hcoef : |if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0| ≤
        1 / (r.totient : ℝ) := by
      split_ifs
      · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (r.totient : ℝ) from Nat.cast_nonneg _)]
        apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        dsimp [mu]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      · simp only [abs_zero]
        positivity
    calc
      _ ≤ (1 / (r.totient : ℝ)) * 1 := mul_le_mul hcoef hprod (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  · have hz : (∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
        (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)) = 0 := by
      apply sum_eq_zero
      intro e he
      have hh := mem_filter.mp he
      exact False.elim (hrP (hh.2.2.1.trans (Nat.dvd_of_mem_divisors hh.1)))
    rw [hz, abs_zero]
    positivity


end EulerFinite1105
end


-- EulerProducts1105
section
namespace EulerProducts1105

open Finset Cof2Plan

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem quotient_primeFactors (s : ℝ) (r p : ℕ) (hr : r ≠ 0)
    (hrP : r ∣ primorial ⌊s⌋₊) :
    p ∈ (primorial ⌊s⌋₊ / r).primeFactors ↔ Nat.Prime p ∧ p ≤ ⌊s⌋₊ ∧ ¬ p ∣ r := by
  let P := primorial ⌊s⌋₊
  let q := P / r
  have hfactor : r * q = P := Nat.mul_div_cancel' hrP
  have hq : q ≠ 0 := by
    intro h
    have h0 := primorial_ne_zero ⌊s⌋₊
    rw [h, mul_zero] at hfactor
    exact h0 hfactor.symm
  have hcop : Nat.Coprime r q := Nat.coprime_of_squarefree_mul (hfactor ▸ squarefree_primorial ⌊s⌋₊)
  constructor
  · intro hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hpP : p ∣ P := hpq.trans (by rw [← hfactor]; exact dvd_mul_left q r)
    refine ⟨hpprime, hpprime.dvd_primorial_iff.mp hpP, ?_⟩
    intro hpr
    exact (hpprime.coprime_iff_not_dvd.mp (hcop.of_dvd_left hpr)) hpq
  · rintro ⟨hpprime, hps, hpr⟩
    have hpP : p ∣ P := hpprime.dvd_primorial_iff.mpr hps
    rw [← hfactor] at hpP
    have hpq : p ∣ q := (hpprime.dvd_mul.mp hpP).resolve_left hpr
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpq, hq⟩

theorem cutoff_primes (s : ℝ) : (primorial ⌊s⌋₊).primeFactors = (Icc 1 ⌊s⌋₊).filter Nat.Prime := by
  rw [primeFactors_primorial]
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · intro h
    exact ⟨⟨h.2.one_le, h.1⟩, h.2⟩
  · intro h
    exact ⟨h.1.2, h.2⟩

theorem conductor_bound (M N r : ℕ) (hr : Squarefree r) :
    |(if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
        (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1))| ≤
      (r.divisors.card : ℝ) / (r.totient : ℝ) := by
  classical
  have hprod0 : 0 ≤ ∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcard : (∏ p ∈ r.primeFactors, (2 : ℝ)) = (r.divisors.card : ℝ) := by
    have hz := (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℝ)).prodPrimeFactors_one_add_of_squarefree hr
    calc
      _ = ∏ p ∈ r.primeFactors, (1 + ((ArithmeticFunction.zeta p : ℕ) : ℝ)) := by
        apply prod_congr rfl
        intro p hp
        rw [ArithmeticFunction.zeta_apply_ne (Nat.prime_of_mem_primeFactors hp).ne_zero]
        norm_num
      _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.zeta d : ℕ) : ℝ) := hz
      _ = ∑ _d ∈ r.divisors, (1 : ℝ) := by
        apply sum_congr rfl
        intro d hd
        rw [ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']
        norm_num
      _ = _ := by simp
  have hprod : (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ (r.divisors.card : ℝ) := by
    rw [← hcard]
    apply prod_le_prod₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr
      linarith
  split_ifs
  · rw [abs_mul, abs_of_nonneg hprod0, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ (r.totient : ℝ) from Nat.cast_nonneg _)]
    have hmu : |mu r| ≤ 1 := by dsimp [mu]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    calc
      _ ≤ (1 / (r.totient : ℝ)) * (r.divisors.card : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hmu (Nat.cast_nonneg _)) hprod hprod0 (by positivity)
      _ = _ := by ring
  · simp only [zero_mul, abs_zero]
    positivity

theorem normalized_identity (s : ℝ) (M N r : ℕ) (hr : r ≠ 0)
    (hrP : r ∣ primorial ⌊s⌋₊) :
    Rough.cZ s * (∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
      (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)) =
      ((if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
        (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1))) *
      ∏ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
          else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) := by
  classical
  let P := primorial ⌊s⌋₊
  let q := P / r
  have hfactor : r * q = P := Nat.mul_div_cancel' hrP
  have hq : q ≠ 0 := by
    intro h
    have h0 := primorial_ne_zero ⌊s⌋₊
    rw [h, mul_zero] at hfactor
    exact h0 hfactor.symm
  have hcop : Nat.Coprime r q := Nat.coprime_of_squarefree_mul (hfactor ▸ squarefree_primorial ⌊s⌋₊)
  have hcZ : Rough.cZ s = (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
      ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Rough.cZ, ← cutoff_primes]
    change (∏ p ∈ P.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = _
    rw [← hfactor, Nat.primeFactors_mul hr hq,
      prod_union hcop.disjoint_primeFactors]
  rw [EulerFinite1105.primorial_divisor_identity s M N r hr hrP, hcZ]
  have hlocal : ∀ p ∈ q.primeFactors,
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0)) =
      (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
        else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [hpprime.coprime_iff_not_dvd]
    by_cases hM : p ∣ M <;> by_cases hN : p ∣ N <;> simp only [hM, hN, not_true_eq_false,
      not_false_eq_true, false_and, true_and, true_or, false_or, if_true, if_false, add_zero, mul_one]
    simp [mu, ArithmeticFunction.moebius_apply_prime hpprime, Nat.totient_prime hpprime,
      Nat.cast_sub hpprime.one_le]
    field_simp
    ring
  rw [show (∏ p ∈ q.primeFactors, (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) =
      (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) *
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0))) from
        prod_congr rfl (fun p hp => (hlocal p hp).symm), prod_mul_distrib]
  ring

theorem normalized_product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0) :
    (0 ≤ ∏ p ∈ s, (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) ∧
    (∏ p ∈ s, (if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) ≤
      (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) := by
  classical
  let F : ℕ → ℝ := fun p => if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
    else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
  let G : ℕ → ℝ := fun p => if p ∣ M then (p : ℝ) / ((p : ℝ) - 1) else 1
  let J : ℕ → ℝ := fun p => if p ∣ N then (1 + 3 / (p : ℝ)) else 1
  have hlocal : ∀ p ∈ s, 0 ≤ F p ∧ F p ≤ G p * J p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfrac : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      apply (le_div_iff₀ hp1).mpr
      linarith
    have hrat : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 3 / (p : ℝ) := by
      apply (div_le_iff₀ hp1).mpr
      field_simp
      nlinarith
    by_cases hpM : p ∣ M <;> by_cases hpN : p ∣ N
    · simp only [F, G, J, hpM, hpN, true_or, if_true]
      have hJ : (1 : ℝ) ≤ 1 + 3 / (p : ℝ) := by
        have h : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
        linarith
      exact ⟨by positivity, le_mul_of_one_le_right (by positivity) hJ⟩
    · simp only [F, G, J, hpM, hpN, true_or, if_true, if_false, mul_one]
      exact ⟨by positivity, le_rfl⟩
    · simp only [F, G, J, hpM, hpN, false_or, if_true, if_false, one_mul]
      exact ⟨by positivity, hrat⟩
    · simp only [F, G, J, hpM, hpN, or_self, if_false, one_mul]
      constructor
      · positivity
      · apply (div_le_one (by positivity : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)).mpr
        nlinarith
  have hG : (∏ p ∈ s, G p) ≤ ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    change (∏ p ∈ s, if p ∣ M then (p : ℝ) / ((p : ℝ) - 1) else 1) ≤ _
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hs p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hM⟩
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p (mem_filter.mp hp).1).two_le
      exact div_nonneg (Nat.cast_nonneg p) (by linarith)
    · intro p hp hpnot
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      apply (le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr
      linarith
  have hJ : (∏ p ∈ s, J p) ≤ ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) := by
    change (∏ p ∈ s, if p ∣ N then (1 + 3 / (p : ℝ)) else 1) ≤ _
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hs p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hN⟩
    · intro p hp
      positivity
    · intro p hp hpnot
      have h : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith
  refine ⟨prod_nonneg (fun p hp => (hlocal p hp).1), ?_⟩
  calc
    (∏ p ∈ s, F p) ≤ ∏ p ∈ s, G p * J p :=
      prod_le_prod₀ (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)
    _ = (∏ p ∈ s, G p) * ∏ p ∈ s, J p := prod_mul_distrib
    _ ≤ _ := by
      apply mul_le_mul hG hJ
      · apply prod_nonneg
        intro p hp
        dsimp [J]
        split_ifs <;> positivity
      · apply prod_nonneg
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (Nat.cast_nonneg p) (by linarith)

end EulerProducts1105
end


-- EulerMain1105
section
namespace EulerMain1105

open Finset Cof2Plan EulerFinite1105 EulerProducts1105

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem eulerEP : Cof2VrB.EulerEP := by
  classical
  intro fa ν hfa hν t w r N hw hMw hwt hr hrw hN
  dsimp only
  let M : ℕ := M0 fa ν
  let S : ℝ → ℝ := fun s => ∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
    (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)
  let b : ℝ := (r.divisors.card : ℝ) / (r.totient : ℝ)
  let g : ℝ := ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))
  let CM : ℝ := ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
  change |S t| ≤ b ∧ Rough.cZ t * |S t| ≤ CM * b * g ∧
    |Rough.cZ t * S t - Rough.cZ w * S w| ≤ CM * b * g *
      (8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))
  have hr0 : r ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hν0 : ν.natAbs ≠ 0 := by simpa using hν
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by omega : fa ≠ 0)) hν0
  have hMeven : 2 ∣ M := ⟨fa * ν.natAbs, by dsimp [M, M0]; ring⟩
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hCMg0 : 0 ≤ CM * g := by
    have h := (normalized_product_bound ∅ (by simp) M N hM0 hN0).2
    simp only [prod_empty] at h
    exact le_trans zero_le_one h
  have hA0 : 0 ≤ CM * b * g := by nlinarith [mul_nonneg hb0 hCMg0]
  have htail0 : 0 ≤ 8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
    have hwpos : 0 < w := by linarith
    positivity
  have hfirst : |S t| ≤ b := by
    apply le_trans (first_bound t M N r hMeven hr)
    apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hcard : 1 ≤ r.divisors.card := by
      have := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr0⟩
      omega
    exact_mod_cast hcard
  refine ⟨hfirst, ?_⟩
  by_cases hrPw : r ∣ primorial ⌊w⌋₊
  · have hrPt : r ∣ primorial ⌊t⌋₊ := hrPw.trans (primorial_dvd_primorial (Nat.floor_mono hwt))
    have hrsf : Squarefree r := (squarefree_primorial ⌊w⌋₊).squarefree_of_dvd hrPw
    let I : Finset ℕ := (primorial ⌊w⌋₊ / r).primeFactors
    let J : Finset ℕ := (primorial ⌊t⌋₊ / r).primeFactors
    let B : Finset ℕ := J \ I
    let F : ℕ → ℝ := fun p => if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
    let C : ℝ := (if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
      (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1))
    have hC : |C| ≤ b := conductor_bound M N r hrsf
    have hIprime : ∀ p ∈ I, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hJprime : ∀ p ∈ J, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hIJ : I ⊆ J := by
      intro p hp
      have hp' := (quotient_primeFactors w r p hr0 hrPw).mp hp
      exact (quotient_primeFactors t r p hr0 hrPt).mpr
        ⟨hp'.1, hp'.2.1.trans (Nat.floor_mono hwt), hp'.2.2⟩
    have hB : ∀ p ∈ B, Nat.Prime p ∧ w < (p : ℝ) ∧ p ≤ ⌊t⌋₊ ∧ ¬ p ∣ M := by
      intro p hp
      rcases mem_sdiff.mp hp with ⟨hpJ, hpI⟩
      have hp' := (quotient_primeFactors t r p hr0 hrPt).mp hpJ
      have hwp : ⌊w⌋₊ < p := by
        by_contra h
        exact hpI ((quotient_primeFactors w r p hr0 hrPw).mpr ⟨hp'.1, by omega, hp'.2.2⟩)
      have hwpR : w < (p : ℝ) := Nat.lt_of_floor_lt hwp
      refine ⟨hp'.1, hwpR, hp'.2.1, ?_⟩
      intro hpM
      have hpM' : p ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hpM
      have hpMR : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpM'
      linarith
    have hnw : Rough.cZ w * S w = C * ∏ p ∈ I, F p := normalized_identity w M N r hr0 hrPw
    have hnt : Rough.cZ t * S t = C * ∏ p ∈ J, F p := normalized_identity t M N r hr0 hrPt
    have hbound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : |C * ∏ p ∈ s, F p| ≤ CM * b * g := by
      have hp := normalized_product_bound s hs M N hM0 hN0
      rw [abs_mul, abs_of_nonneg hp.1]
      calc
        _ ≤ b * (CM * g) := mul_le_mul hC hp.2 hp.1 hb0
        _ = _ := by ring
    have hcz : 0 ≤ Rough.cZ t := by
      unfold Rough.cZ
      apply prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsecond : Rough.cZ t * |S t| ≤ CM * b * g := by
      have hh := hbound J hJprime
      rw [← hnt, abs_mul, abs_of_nonneg hcz] at hh
      exact hh
    refine ⟨hsecond, ?_⟩
    have hpartial : ∀ s ⊆ B, |(C * ∏ p ∈ I, F p) * ∏ p ∈ s, F p| ≤ CM * b * g := by
      intro s hs
      have hdisj : Disjoint I s := by
        apply disjoint_left.mpr
        intro p hpI hps
        exact (mem_sdiff.mp (hs hps)).2 hpI
      rw [mul_assoc, ← prod_union hdisj]
      apply hbound
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact hIprime p hp
      · exact hJprime p (mem_sdiff.mp (hs hp)).1
    have hvary := product_variation B F (C * ∏ p ∈ I, F p) (CM * b * g) hA0 hpartial
    have hsum : (∑ p ∈ B, |F p - 1|) ≤ 8 / w +
        2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
      have hsquare := reciprocal_square_tail w (by linarith) ⌊t⌋₊ B
        (fun p hp => ⟨(hB p hp).2.1, (hB p hp).2.2.1⟩)
      have hNT : (∑ p ∈ B.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpB, hpN⟩
          exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hB p hpB).1, hpN, hN0⟩, (hB p hpB).2.1⟩
        · intro p hp hnot
          positivity
      calc
        _ ≤ ∑ p ∈ B, (4 * (1 / (p : ℝ) ^ 2) + 2 * (if p ∣ N then 1 / (p : ℝ) else 0)) := by
          apply sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hB p hp).1.two_le
          have hpM := (hB p hp).2.2.2
          by_cases hpN : p ∣ N
          · simp only [F, hpM, hpN, false_or, if_true]
            have h := local_increment (p : ℝ) hp2
            have hsq : (0 : ℝ) ≤ 4 * (1 / (p : ℝ) ^ 2) := by positivity
            calc
              _ ≤ 2 / (p : ℝ) := h
              _ = 2 * (1 / (p : ℝ)) := by ring
              _ ≤ _ := le_add_of_nonneg_left hsq
          · simp only [F, hpM, hpN, or_self, if_false]
            simpa only [mul_one_div, mul_zero, add_zero] using local_decrement (p : ℝ) hp2
        _ = 4 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) +
            2 * (∑ p ∈ B.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)) := by
          simp only [sum_add_distrib, mul_sum, sum_filter]
        _ ≤ 8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
          calc
            _ ≤ 4 * (2 / w) + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hsquare (by norm_num))
                (mul_le_mul_of_nonneg_left hNT (by norm_num))
            _ = _ := by ring
    calc
      _ = |(C * ∏ p ∈ I, F p) * ∏ p ∈ B, F p - (C * ∏ p ∈ I, F p)| := by
        rw [hnt, hnw, ← prod_sdiff hIJ]
        congr 1
        ring
      _ ≤ (CM * b * g) * ∑ p ∈ B, |F p - 1| := hvary
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hA0
  · have hrPt : ¬ r ∣ primorial ⌊t⌋₊ := by
      intro hrPt
      have hrsf := (squarefree_primorial ⌊t⌋₊).squarefree_of_dvd hrPt
      have hrfloor : r ≤ ⌊w⌋₊ := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ w)).mpr hrw
      exact hrPw (hrsf.dvd_primorial.trans (primorial_dvd_primorial hrfloor))
    have hz (s : ℝ) (hs : ¬ r ∣ primorial ⌊s⌋₊) : S s = 0 := by
      apply sum_eq_zero
      intro e he
      have he' := mem_filter.mp he
      exact False.elim (hs (he'.2.2.1.trans (Nat.dvd_of_mem_divisors he'.1)))
    rw [hz t hrPt, hz w hrPw]
    simp only [abs_zero, mul_zero, sub_self]
    exact ⟨hA0, mul_nonneg hA0 htail0⟩


end EulerMain1105
end


-- VrF1106Aux
section
/-!
# VrF1106Aux: shared lemmas for the proofs of `Cof2Vr.VrW1aPt`, `Cof2Vr.VrW2Pt`, `Cof2Vr.VrW1modPt`

Cofactor2, Fresh namespace `VrF1106`. Helper lemmas only, no statements of record.
* `logpow_le_Z`: eventually `(log x)^B ≤ exp((log x)^{1-κ})`, every real `B`, `κ < 1`;
* `Vr_smul`: `TypeI.Vr` is linear in the weight (scalar multiples);
* `cZ_nonneg`, `cZ_mono`: `Rough.cZ` is nonnegative and monotone;
* `g_one_le`, `T_nonneg`, `b_nonneg`, `one_le_log`: elementary facts.
-/

namespace VrF1106

open Filter Asymptotics Finset Cof2Plan

/-- Eventually `(log x)^B ≤ exp((log x)^{1-κ})`, for every real `B` and every `κ < 1`. -/
theorem logpow_le_Z (B κ : ℝ) (hκ : κ < 1) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Real.log x ^ B ≤ Real.exp (Real.log x ^ (1 - κ)) := by
  have hs : 0 < 1 - κ := by linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have hc : (0:ℝ) < 1 / (|B| + 1) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hs).bound hc
  have h2 : ∀ᶠ u : ℝ in atTop, u ^ B ≤ Real.exp (u ^ (1 - κ)) := by
    filter_upwards [h1, eventually_ge_atTop (1:ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hpow0 : 0 ≤ u ^ (1 - κ) := Real.rpow_nonneg hu0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hu
    rw [Real.rpow_def_of_pos hu0]
    apply Real.exp_le_exp.mpr
    have hB : Real.log u * B ≤ Real.log u * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hlog0
    have h3 : Real.log u * |B| ≤ (1 / (|B| + 1) * u ^ (1 - κ)) * |B| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h5 : 1 / (|B| + 1) * |B| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hB1]; linarith
    have h4 : (1 / (|B| + 1) * u ^ (1 - κ)) * |B| ≤ u ^ (1 - κ) := by
      calc (1 / (|B| + 1) * u ^ (1 - κ)) * |B| = (1 / (|B| + 1) * |B|) * u ^ (1 - κ) := by ring
        _ ≤ 1 * u ^ (1 - κ) := mul_le_mul_of_nonneg_right h5 hpow0
        _ = u ^ (1 - κ) := one_mul _
    linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually h2)
  exact ⟨x0, hx0⟩

/-- `TypeI.Vr` commutes with real scalar multiples of the weight. -/
theorem Vr_smul (Q : ℕ) (c : ℝ) (f : ℕ → ℝ) (r N : ℕ) :
    TypeI.Vr Q (fun y => ((c * f y : ℝ) : ℂ)) r N = (c : ℂ) * TypeI.Vr Q (fun y => ((f y : ℝ) : ℂ)) r N := by
  unfold TypeI.Vr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  push_cast
  ring

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem cZ_mono {w Z : ℝ} (h : w ≤ Z) : Rough.cZ w ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono h)⟩, hp.2⟩
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    apply div_nonneg <;> linarith
  · intro p hp _
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem g_one_le (N : ℕ) : 1 ≤ ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) := by
  apply Finset.one_le_prod₀
  intro p _
  have : (0:ℝ) ≤ 3 / (p:ℝ) := by positivity
  linarith

theorem T_nonneg (w : ℝ) (N : ℕ) :
    0 ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
  apply Finset.sum_nonneg
  intro p _
  positivity

theorem b_nonneg (r : ℕ) : 0 ≤ (r.divisors.card : ℝ) / (r.totient : ℝ) := by positivity

theorem one_le_log {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

theorem le_log_of_exp_le {x a : ℝ} (hx : Real.exp a ≤ x) : a ≤ Real.log x := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

end VrF1106
end


-- VrF1106W1a
section
/-!
# VrF1106W1a: proof of `Cof2Vr.VrW1aPt` (n129) from `Cof2VrB.VrFactor` (n136) and `Cof2VrB.SmoothL1`

Cofactor2, Fresh namespace `VrF1106`.
`V_r(W1a) = Dsum · S_{Z,E}` (VrFactor, `r ≤ L^{B1} ≤ Z` eventually), `|Dsum| ≤ |C1| L^{-(A+2B1+2)}`
(RoughABody at `cA = 2𝔞+1`), `‖S_{Z,E}‖ ≤ C2 L` (SmoothL1); `K = |C1| C2`.
-/

namespace VrF1106

open Finset Cof2Plan

theorem vrW1aPt (hF : Cof2VrB.VrFactor) (hS : Cof2VrB.SmoothL1) : Cof2Vr.VrW1aPt := by
  intro hR κ A fa B1 hκ0 hκ1 hA _hfa hB1 ν _hν
  have hcA : (0:ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C1, x1, hC1⟩ := hR κ (2 * (fa : ℝ) + 1) (A + 2 * B1 + 2) hκ0 hκ1 hcA (by linarith)
  obtain ⟨xF, hxF⟩ := hF
  obtain ⟨C2, x2, hC2nn, hC2⟩ := hS
  obtain ⟨x3, hx3⟩ := logpow_le_Z B1 κ hκ1
  refine ⟨|C1| * C2, max (max x1 xF) (max x2 (max x3 (Real.exp 1))),
    mul_nonneg (abs_nonneg _) hC2nn, ?_⟩
  intro x hx r hr1 hrL N hN1 hNx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxF' : xF ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3' : x3 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hL1 : 1 ≤ Real.log x := one_le_log hxe
  have hL0 : 0 < Real.log x := by linarith
  have hrZ : (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) := hrL.trans (hx3 x hx3')
  have hfac := (hxF x hxF' κ fa ν r N hr1 hrZ hN1).1
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 2)) := Real.rpow_nonneg hL0.le _
  have hD : |Rough.Dsum x κ N| ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := by
    have := (hC1 x hx1 N hN1 hNx).1
    calc |Rough.Dsum x κ N| ≤ C1 * Real.log x ^ (-(A + 2 * B1 + 2)) := this
      _ ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
  have hSb := hC2 x hx2 fa ν (Rough.Zc x κ) r N
  have hexp : Real.log x ^ (-A - 2 * B1 - 1) = Real.log x ^ (-(A + 2 * B1 + 2)) * Real.log x := by
    rw [← Real.rpow_add_one hL0.ne']
    congr 1
    ring
  calc |Rough.Dsum x κ N| *
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N‖
      ≤ (|C1| * Real.log x ^ (-(A + 2 * B1 + 2))) * (C2 * Real.log x) :=
        mul_le_mul hD hSb (norm_nonneg _) (mul_nonneg (abs_nonneg _) hp)
    _ = |C1| * C2 * Real.log x ^ (-A - 2 * B1 - 1) := by rw [hexp]; ring

end VrF1106
end


-- VrF1106W2
section
/-!
# VrF1106W2: proof of `Cof2Vr.VrW2Pt` (n131) from `Cof2VrB.VrFactor` (n136), `Cof2VrB.SmoothL1`,
`Cof2VrB.W2Defect`

Cofactor2, Fresh namespace `VrF1106`.
`V_r(W2) = J_N · S_{Z,E}` (VrFactor), `|J_N| ≤ C3 L² |Dsum| + C3 L²/Z²` (W2Defect),
`|Dsum| ≤ |C1| L^{-(A+2B1+4)}` (RoughABody at `cA = 2𝔞+1`), `L^{A+2B1+4} ≤ Z ≤ Z²` eventually, so
`|J_N| ≤ C3 (|C1|+1) L^{-(A+2B1+2)}`; `‖S_{Z,E}‖ ≤ C2 L` (SmoothL1); `K = C2 C3 (|C1|+1)`.
-/

namespace VrF1106

open Finset Cof2Plan

theorem vrW2Pt (hF : Cof2VrB.VrFactor) (hS : Cof2VrB.SmoothL1) (hW : Cof2VrB.W2Defect) :
    Cof2Vr.VrW2Pt := by
  intro hR κ A fa B1 hκ0 hκ1 hA _hfa hB1 ν _hν
  have hcA : (0:ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C1, x1, hC1⟩ := hR κ (2 * (fa : ℝ) + 1) (A + 2 * B1 + 4) hκ0 hκ1 hcA (by linarith)
  obtain ⟨xF, hxF⟩ := hF
  obtain ⟨C2, x2, hC2nn, hC2⟩ := hS
  obtain ⟨C3, x4, hC3nn, hC3⟩ := hW κ hκ0 hκ1
  obtain ⟨x3, hx3⟩ := logpow_le_Z B1 κ hκ1
  obtain ⟨x5, hx5⟩ := logpow_le_Z (A + 2 * B1 + 4) κ hκ1
  refine ⟨C2 * C3 * (|C1| + 1), max (max (max x1 xF) (max x2 x4)) (max (max x3 x5) (Real.exp 1)),
    mul_nonneg (mul_nonneg hC2nn hC3nn) (by positivity), ?_⟩
  intro x hx r hr1 hrL N hN1 hNx
  have hA1 : max (max x1 xF) (max x2 x4) ≤ x := le_trans (le_max_left _ _) hx
  have hA2 : max (max x3 x5) (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA1
  have hxF' : xF ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA1
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA1
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA1
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA2
  have hx5' : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA2
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hA2
  have hL1 : 1 ≤ Real.log x := one_le_log hxe
  have hL0 : 0 < Real.log x := by linarith
  have hrZ : (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) := hrL.trans (hx3 x hx3')
  have hfac := (hxF x hxF' κ fa ν r N hr1 hrZ hN1).2.2
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hJ := hC3 x hx4 N hN1
  have hp4 : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 4)) := Real.rpow_nonneg hL0.le _
  have hp2 : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 2)) := Real.rpow_nonneg hL0.le _
  have hD : |Rough.Dsum x κ N| ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 4)) := by
    have := (hC1 x hx1 N hN1 hNx).1
    calc |Rough.Dsum x κ N| ≤ C1 * Real.log x ^ (-(A + 2 * B1 + 4)) := this
      _ ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 4)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp4
  have hZ1 : 1 ≤ Real.exp (Real.log x ^ (1 - κ)) := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hLp : 0 < Real.log x ^ (A + 2 * B1 + 4) := Real.rpow_pos_of_pos hL0 _
  have hZ2 : Real.log x ^ (A + 2 * B1 + 4) ≤ Real.exp (Real.log x ^ (1 - κ)) ^ 2 := by
    have hZ := hx5 x hx5'
    nlinarith
  have hq : Real.log x ^ (2:ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2 ≤
      Real.log x ^ (-(A + 2 * B1 + 2)) := by
    calc Real.log x ^ (2:ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2
        ≤ Real.log x ^ (2:ℝ) / Real.log x ^ (A + 2 * B1 + 4) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hLp hZ2
      _ = Real.log x ^ (-(A + 2 * B1 + 2)) := by
          rw [← Real.rpow_sub hL0]
          congr 1
          ring
  have e1 : Real.log x ^ (2:ℝ) * Real.log x ^ (-(A + 2 * B1 + 4)) = Real.log x ^ (-(A + 2 * B1 + 2)) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have t1 : C3 * Real.log x ^ (2:ℝ) * |Rough.Dsum x κ N| ≤
      C3 * |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := by
    calc C3 * Real.log x ^ (2:ℝ) * |Rough.Dsum x κ N|
        ≤ C3 * Real.log x ^ (2:ℝ) * (|C1| * Real.log x ^ (-(A + 2 * B1 + 4))) :=
          mul_le_mul_of_nonneg_left hD (mul_nonneg hC3nn (Real.rpow_nonneg hL0.le _))
      _ = C3 * |C1| * (Real.log x ^ (2:ℝ) * Real.log x ^ (-(A + 2 * B1 + 4))) := by ring
      _ = C3 * |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := by rw [e1]
  have t2 : C3 * Real.log x ^ (2:ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2 ≤
      C3 * Real.log x ^ (-(A + 2 * B1 + 2)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq hC3nn
  have hexp : Real.log x ^ (-A - 2 * B1 - 1) = Real.log x ^ (-(A + 2 * B1 + 2)) * Real.log x := by
    rw [← Real.rpow_add_one hL0.ne']
    congr 1
    ring
  have hSb := hC2 x hx2 fa ν (Rough.Zc x κ) r N
  calc _ ≤ (C3 * (|C1| + 1) * Real.log x ^ (-(A + 2 * B1 + 2))) * (C2 * Real.log x) := by
        apply mul_le_mul _ hSb (norm_nonneg _) (by positivity)
        calc _ ≤ _ := hJ
          _ ≤ C3 * |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) + C3 * Real.log x ^ (-(A + 2 * B1 + 2)) :=
              add_le_add t1 t2
          _ = C3 * (|C1| + 1) * Real.log x ^ (-(A + 2 * B1 + 2)) := by ring
    _ = C2 * C3 * (|C1| + 1) * Real.log x ^ (-A - 2 * B1 - 1) := by rw [hexp]; ring

end VrF1106
end


-- VrF1106Mod
section
/-!
# VrF1106Mod: proof of `Cof2Vr.VrW1modPt` (n134) from `Cof2VrB.VrFactor` (n136), `Cof2VrB.CZPoly`,
`Cof2VrB.SmoothTail`, `Cof2VrB.EulerEP` (n135)

Cofactor2, Fresh namespace `VrF1106`.
`V_r(W1) = Esum · S_{Z,E}` (VrFactor), `V_r(Wmod w) = cZ(w) · S_{w,E}` (linearity of `Vr`), and the four-term split
`Esum S_{Z,E} - cZ(w) S_{w,E} = (Esum - cZ(Z)) S_{Z,E} + cZ(Z)(S_{Z,E} - S_{Z,∞}) + (cZ(Z) S_{Z,∞} - cZ(w) S_{w,∞})
 + cZ(w)(S_{w,∞} - S_{w,E})`, bounded by RoughABody (at `A + B1 + 2`) with CZPoly, SmoothTail (at `J = A + 2B1 + 3`)
with CZPoly, EulerEP (iii) with `8/w ≤ 8 L^{-A-B1-2}`, and `cZ(w) ≤ cZ(Z)` with SmoothTail;
`‖S_{Z,E}‖ ≤ b + C5 L^{-J}` by EulerEP (i) and SmoothTail.
-/

namespace VrF1106

open Finset Cof2Plan

/-- The four-term estimate, with every quantity abstracted. -/
theorem four_term {E cz cw IZ Iw α C4 C5 CM b g T P1 P2 P3 L2 w : ℝ} {SZ Sw : ℂ}
    (hα : 0 ≤ α) (hC4 : 0 ≤ C4) (hC5 : 0 ≤ C5) (hCM : 0 ≤ CM) (hb : 0 ≤ b) (hg : 1 ≤ g) (hT : 0 ≤ T)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3) (hL2 : 0 ≤ L2)
    (hP1le : P1 ≤ 1) (hP3P2 : P3 ≤ P2) (hL2P3 : L2 * P3 = P2) (hw : 8 / w ≤ 8 * P1)
    (h1 : |IZ| ≤ b) (h3 : |cz * IZ - cw * Iw| ≤ CM * b * g * (8 / w + 2 * T))
    (hTZ : ‖SZ - (IZ : ℂ)‖ ≤ C5 * P3) (hTw : ‖Sw - (Iw : ℂ)‖ ≤ C5 * P3)
    (hcz : cz ≤ C4 * L2) (hcz0 : 0 ≤ cz) (hcw : cw ≤ cz) (hcw0 : 0 ≤ cw)
    (hEb : |E - cz| ≤ α * P1) :
    ‖(E : ℂ) * SZ - (cw : ℂ) * Sw‖ ≤
      (α + α * C5 + 2 * (C4 * C5) + 8 * CM) * (P2 + b * g * (P1 + T)) := by
  have hsplit : (E : ℂ) * SZ - (cw : ℂ) * Sw =
      ((E - cz : ℝ) : ℂ) * SZ + (cz : ℂ) * (SZ - (IZ : ℂ)) + ((cz * IZ - cw * Iw : ℝ) : ℂ) +
        (cw : ℂ) * ((Iw : ℂ) - Sw) := by
    push_cast
    ring
  have hg0 : 0 ≤ g := by linarith
  have hbg : b ≤ b * g := le_mul_of_one_le_right hb hg
  have hbg0 : 0 ≤ b * g := mul_nonneg hb hg0
  have hSZ : ‖SZ‖ ≤ b + C5 * P3 := by
    calc ‖SZ‖ = ‖(SZ - (IZ : ℂ)) + (IZ : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖SZ - (IZ : ℂ)‖ + ‖(IZ : ℂ)‖ := norm_add_le _ _
      _ = ‖SZ - (IZ : ℂ)‖ + |IZ| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C5 * P3 + b := add_le_add hTZ h1
      _ = b + C5 * P3 := by ring
  have hP1P3 : P1 * P3 ≤ P2 := (mul_le_of_le_one_left hP3 hP1le).trans hP3P2
  have t1 : ‖((E - cz : ℝ) : ℂ) * SZ‖ ≤ α * (b * g) * P1 + α * C5 * P2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |E - cz| * ‖SZ‖ ≤ (α * P1) * (b + C5 * P3) :=
          mul_le_mul hEb hSZ (norm_nonneg _) (mul_nonneg hα hP1)
      _ = α * b * P1 + α * C5 * (P1 * P3) := by ring
      _ ≤ α * (b * g) * P1 + α * C5 * P2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbg hα) hP1
          · exact mul_le_mul_of_nonneg_left hP1P3 (mul_nonneg hα hC5)
  have t2 : ‖(cz : ℂ) * (SZ - (IZ : ℂ))‖ ≤ C4 * C5 * P2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcz0]
    calc cz * ‖SZ - (IZ : ℂ)‖ ≤ (C4 * L2) * (C5 * P3) :=
          mul_le_mul hcz hTZ (norm_nonneg _) (mul_nonneg hC4 hL2)
      _ = C4 * C5 * (L2 * P3) := by ring
      _ = C4 * C5 * P2 := by rw [hL2P3]
  have t3 : ‖((cz * IZ - cw * Iw : ℝ) : ℂ)‖ ≤ 8 * CM * (b * g * (P1 + T)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |cz * IZ - cw * Iw| ≤ CM * b * g * (8 / w + 2 * T) := h3
      _ ≤ CM * b * g * (8 * P1 + 8 * T) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hCM hb) hg0)
          linarith
      _ = 8 * CM * (b * g * (P1 + T)) := by ring
  have t4 : ‖(cw : ℂ) * ((Iw : ℂ) - Sw)‖ ≤ C4 * C5 * P2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcw0, norm_sub_rev]
    calc cw * ‖Sw - (Iw : ℂ)‖ ≤ (C4 * L2) * (C5 * P3) :=
          mul_le_mul (hcw.trans hcz) hTw (norm_nonneg _) (mul_nonneg hC4 hL2)
      _ = C4 * C5 * (L2 * P3) := by ring
      _ = C4 * C5 * P2 := by rw [hL2P3]
  rw [hsplit]
  have hsum := norm_add₄_le (a := ((E - cz : ℝ) : ℂ) * SZ) (b := (cz : ℂ) * (SZ - (IZ : ℂ)))
    (c := ((cz * IZ - cw * Iw : ℝ) : ℂ)) (d := (cw : ℂ) * ((Iw : ℂ) - Sw))
  have e1 : 0 ≤ α * P2 := mul_nonneg hα hP2
  have e2 : 0 ≤ α * (b * g * T) := mul_nonneg hα (mul_nonneg hbg0 hT)
  have e3 : 0 ≤ α * C5 * (b * g * (P1 + T)) :=
    mul_nonneg (mul_nonneg hα hC5) (mul_nonneg hbg0 (by linarith))
  have e4 : 0 ≤ C4 * C5 * (b * g * (P1 + T)) :=
    mul_nonneg (mul_nonneg hC4 hC5) (mul_nonneg hbg0 (by linarith))
  have e5 : 0 ≤ CM * P2 := mul_nonneg hCM hP2
  linarith

theorem vrW1modPt (hF : Cof2VrB.VrFactor) (hCZ : Cof2VrB.CZPoly) (hST : Cof2VrB.SmoothTail)
    (hEP : Cof2VrB.EulerEP) : Cof2Vr.VrW1modPt := by
  intro hR κ A fa B1 hκ0 hκ1 hA hfa hB1 ν hν
  have hcA : (0:ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C1, x1, hC1⟩ := hR κ (2 * (fa : ℝ) + 1) (A + B1 + 2) hκ0 hκ1 hcA (by linarith)
  obtain ⟨xF, hxF⟩ := hF
  obtain ⟨C4, x4, hC4nn, hC4⟩ := hCZ hR κ hκ0 hκ1
  obtain ⟨C5, x5, hC5nn, hC5⟩ := hST hR κ (A + 2 * B1 + 3) hκ0 hκ1
  obtain ⟨x6, hx6⟩ := logpow_le_Z (A + B1 + 5) κ hκ1
  have hCMnn : 0 ≤ ∏ p ∈ (M0 fa ν).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    apply div_nonneg <;> linarith
  have hαnn : 0 ≤ |C1| * (C4 + 1) := mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨|C1| * (C4 + 1) + |C1| * (C4 + 1) * C5 + 2 * (C4 * C5) +
      8 * ∏ p ∈ (M0 fa ν).primeFactors, (p : ℝ) / ((p : ℝ) - 1),
    max (max x1 xF) (max (max x4 x5) (max x6 (Real.exp (((M0 fa ν : ℕ) : ℝ) + 3)))), ?_, ?_⟩
  · have := mul_nonneg hαnn hC5nn
    have := mul_nonneg hC4nn hC5nn
    linarith
  intro x hx w hLw hwZ r hr1 hrL N hN1 hNx
  have hA1 : max x1 xF ≤ x := le_trans (le_max_left _ _) hx
  have hA2 : max (max x4 x5) (max x6 (Real.exp (((M0 fa ν : ℕ) : ℝ) + 3))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hA1
  have hxF' : xF ≤ x := le_trans (le_max_right _ _) hA1
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA2
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA2
  have hx6' : x6 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA2
  have hxm : Real.exp (((M0 fa ν : ℕ) : ℝ) + 3) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA2
  have hm0 : (0:ℝ) ≤ ((M0 fa ν : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLm : ((M0 fa ν : ℕ) : ℝ) + 3 ≤ Real.log x := le_log_of_exp_le hxm
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hLL2 : Real.log x ≤ Real.log x ^ (2 * B1) := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1:ℝ) ≤ 2 * B1 by linarith)
    rwa [Real.rpow_one] at this
  have hB12 : Real.log x ^ B1 ≤ Real.log x ^ (2 * B1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hw3 : (3:ℝ) ≤ w := by linarith
  have hwM : ((M0 fa ν : ℕ) : ℝ) ≤ w := by linarith
  have hrw : (r : ℝ) ≤ w := by linarith
  have hwZ' : w ≤ Rough.Zc x κ := hwZ
  have hrZ : (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) := by linarith
  have hZpos : 0 < Rough.Zc x κ := Real.exp_pos _
  -- the two factorizations
  have hfac := (hxF x hxF' κ fa ν r N hr1 hrZ hN1).2.1
  have hmod : TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((Wmod x fa ν w y : ℝ) : ℂ)) r N =
      ((Rough.cZ w : ℝ) : ℂ) * TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν w y : ℝ) : ℂ)) r N :=
    Vr_smul _ (Rough.cZ w) (muE x fa ν w) r N
  rw [hfac, hmod]
  -- the leaves at this point
  have hE := hEP fa ν hfa hν (Rough.Zc x κ) w r N hw3 hwM hwZ' hr1 hrw hN1
  dsimp only at hE
  obtain ⟨hE1, -, hE3⟩ := hE
  have hTZ := hC5 x hx5 fa ν (Rough.Zc x κ) r N (by linarith) (le_refl _)
  have hTw := hC5 x hx5 fa ν w r N (by linarith) hwZ
  have hcz := (hC4 x hx4).1
  have hEs := (hC1 x hx1 N hN1 hNx).2
  -- exponents
  have hP1 : 0 ≤ Real.log x ^ (-A - B1 - 2) := Real.rpow_nonneg hL0.le _
  have hP2 : 0 ≤ Real.log x ^ (-A - 2 * B1 - 1) := Real.rpow_nonneg hL0.le _
  have hP3 : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 3)) := Real.rpow_nonneg hL0.le _
  have hL2 : 0 ≤ Real.log x ^ (2:ℝ) := Real.rpow_nonneg hL0.le _
  have hP1le : Real.log x ^ (-A - B1 - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hP3P2 : Real.log x ^ (-(A + 2 * B1 + 3)) ≤ Real.log x ^ (-A - 2 * B1 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL2P3 : Real.log x ^ (2:ℝ) * Real.log x ^ (-(A + 2 * B1 + 3)) = Real.log x ^ (-A - 2 * B1 - 1) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hRA : Real.log x ^ (-(A + B1 + 2)) = Real.log x ^ (-A - B1 - 2) := by
    congr 1
    ring
  have hLp : 0 < Real.log x ^ (A + B1 + 2) := Real.rpow_pos_of_pos hL0 _
  have hwge : Real.log x ^ (A + B1 + 2) ≤ w :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A + B1 + 2 ≤ 2 * B1)).trans hLw
  have hw8 : 8 / w ≤ 8 * Real.log x ^ (-A - B1 - 2) := by
    have h1w : 1 / w ≤ 1 / Real.log x ^ (A + B1 + 2) := one_div_le_one_div_of_le hLp hwge
    have e : 1 / Real.log x ^ (A + B1 + 2) = Real.log x ^ (-A - B1 - 2) := by
      rw [one_div, ← Real.rpow_neg hL0.le, show -A - B1 - 2 = -(A + B1 + 2) by ring]
    rw [e] at h1w
    calc 8 / w = 8 * (1 / w) := by ring
      _ ≤ 8 * Real.log x ^ (-A - B1 - 2) := by linarith
  have hLZ : Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ) ≤ C4 * Real.log x ^ (-A - B1 - 2) := by
    have hZb : Real.log x ^ (A + B1 + 5) ≤ Rough.Zc x κ := hx6 x hx6'
    have hLp5 : 0 < Real.log x ^ (A + B1 + 5) := Real.rpow_pos_of_pos hL0 _
    calc Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ)
        ≤ Real.log x / Rough.Zc x κ * (C4 * Real.log x ^ (2:ℝ)) :=
          mul_le_mul_of_nonneg_left hcz (div_nonneg hL0.le hZpos.le)
      _ = C4 * (Real.log x ^ (2:ℝ) * Real.log x / Rough.Zc x κ) := by ring
      _ = C4 * (Real.log x ^ ((2:ℝ) + 1) / Rough.Zc x κ) := by rw [Real.rpow_add_one hL0.ne']
      _ ≤ C4 * (Real.log x ^ ((2:ℝ) + 1) / Real.log x ^ (A + B1 + 5)) := by
          apply mul_le_mul_of_nonneg_left _ hC4nn
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hLp5 hZb
      _ = C4 * Real.log x ^ (-A - B1 - 2) := by
          rw [← Real.rpow_sub hL0]
          congr 2
          ring
  have hEb : |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
      |C1| * (C4 + 1) * Real.log x ^ (-A - B1 - 2) := by
    have hnn : 0 ≤ Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ) :=
      mul_nonneg (div_nonneg hL0.le hZpos.le) (cZ_nonneg _)
    calc |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)|
        ≤ C1 * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
            C1 * Real.log x ^ (-(A + B1 + 2)) := hEs
      _ = C1 * (Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ)) +
            C1 * Real.log x ^ (-A - B1 - 2) := by rw [hRA]; ring
      _ ≤ |C1| * (Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ)) +
            |C1| * Real.log x ^ (-A - B1 - 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hnn)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hP1)
      _ ≤ |C1| * (C4 * Real.log x ^ (-A - B1 - 2)) + |C1| * Real.log x ^ (-A - B1 - 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hLZ (abs_nonneg _)) le_rfl
      _ = |C1| * (C4 + 1) * Real.log x ^ (-A - B1 - 2) := by ring
  exact four_term hαnn hC4nn hC5nn hCMnn (b_nonneg r) (g_one_le N) (T_nonneg w N)
    hP1 hP2 hP3 hL2 hP1le hP3P2 hL2P3 hw8 hE1 hE3 hTZ hTw hcz (cZ_nonneg _) (cZ_mono hwZ')
    (cZ_nonneg w) hEb

end VrF1106
end


-- Inv1109
section
/-!
# Inv1109: a proof of the frozen `Cof2VrB.InvTotient` (Cofactor2)

`∑_{n ≤ H} 1/φ(n) ≤ e (1 + log H)` for real `H ≥ 1`. Route: `1/φ(n) = (1/n) ∏_{p ∣ n} (1 + 1/(p-1))`;
expand the product over subsets `T` of the primes `≤ ⌊H⌋`; the multiples of `∏ T` contribute at most
`(1 + log H)/∏ T`; then `∑_T ∏_{p ∈ T} 1/(p(p-1)) = ∏_p (1 + 1/(p(p-1))) ≤ exp (∑_{k=2}^{K} 1/(k(k-1))) ≤ e`.
-/

namespace Inv1109

open Finset

/-- `1/φ(n) = (1/n) ∏_{p ∣ n} (1 + 1/(p-1))` for `n ≥ 1`. -/
theorem inv_totient_eq (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / (n.totient : ℝ) = (1 / (n : ℝ)) * ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hR : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h2 := congrArg (fun k : ℕ => (k : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h2
    rw [h2]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast this
    linarith
  have hprod : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ n.primeFactors, (p : ℝ)) / ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := hpos p hp
    field_simp
    ring
  have hphi : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hQ : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := Finset.prod_pos hpos
  rw [hprod]
  field_simp
  linarith [hR]

/-- The multiples of `d` in `[1, K]`: `∑_{n ≤ K, d ∣ n} 1/n ≤ (1/d) ∑_{m ≤ K} 1/m`. -/
theorem sum_dvd_le (d K : ℕ) (hd : 0 < d) :
    ∑ n ∈ Icc 1 K, (if d ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
      (1 / (d : ℝ)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m : ℝ) := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hsub : (Icc 1 K).filter (fun n => d ∣ n) ⊆ (Icc 1 K).image (fun m => d * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    simp only [Finset.mem_Icc]
    refine ⟨hk, le_trans ?_ h2⟩
    exact Nat.le_mul_of_pos_left k hd
  calc ∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ (Icc 1 K).image (fun m => d * m), (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        positivity
    _ = ∑ m ∈ Icc 1 K, (1 : ℝ) / ((d * m : ℕ) : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hd hab
    _ = ∑ m ∈ Icc 1 K, 1 / (d : ℝ) * (1 / (m : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Nat.cast_mul]
        field_simp

/-- `∑_{m ≤ K} 1/m ≤ 1 + log K`. -/
theorem harm_le (K : ℕ) : ∑ m ∈ Icc 1 K, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- Telescoping: `∑_{k=2}^{K} 1/(k(k-1)) = 1 - 1/K` for `K ≥ 1`. -/
theorem tele (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), ih h0]
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [show (m : ℝ) + 1 - 1 = m by ring]
      field_simp
      ring

theorem tele_le (K : ℕ) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; simp
  · rw [tele K h0]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

/-- For `n ∈ [1, K]`, the subset expansion of `∏_{p ∣ n} (1 + c_p)` is dominated by the sum over subsets `T` of
the primes `≤ K` with `∏ T ∣ n`. -/
theorem expand_le (K n : ℕ) (hn : n ∈ Icc 1 K) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) ≤
      ∑ T ∈ ((Icc 1 K).filter Nat.Prime).powerset,
        (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
  rw [Finset.prod_one_add]
  have hsub : n.primeFactors ⊆ (Icc 1 K).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_Icc] at hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_lt.le, le_trans (Nat.le_of_mem_primeFactors hp) hn.2⟩, hpp⟩
  have hF : ∀ T : Finset ℕ, T ⊆ (Icc 1 K).filter Nat.Prime → 0 ≤ ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
    intro T hT
    refine Finset.prod_nonneg (fun p hp => ?_)
    have := (Finset.mem_filter.mp (hT hp)).2.one_lt
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  calc ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 1))
      = ∑ T ∈ n.primeFactors.powerset,
          (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hT' := Finset.mem_powerset.mp hT
        have hdvd : (∏ p ∈ T, p) ∣ n := by
          refine Finset.prod_primes_dvd n (fun a ha => ?_) (fun a ha => ?_)
          · exact (Nat.prime_of_mem_primeFactors (hT' ha)).prime
          · exact Nat.dvd_of_mem_primeFactors (hT' ha)
        simp only [hdvd, ↓reduceIte]
    _ ≤ ∑ T ∈ ((Icc 1 K).filter Nat.Prime).powerset,
          (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hsub) (fun T hT _ => ?_)
        split_ifs
        · exact hF T (Finset.mem_powerset.mp hT)
        · exact le_refl 0

/-- The frozen `Cof2VrB.InvTotient`. -/
theorem invTotient : Cof2VrB.InvTotient := by
  intro H hH
  set K := ⌊H⌋₊ with hKdef
  set P := (Icc 1 K).filter Nat.Prime with hP
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hH)
  have hKH : (K : ℝ) ≤ H := Nat.floor_le (by linarith)
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlogK : Real.log K ≤ Real.log H := Real.log_le_log hK0 hKH
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  -- positivity facts on primes of `P`
  have hPp : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2.one_lt
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast this
    linarith
  have hPp' : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) := by
    intro p hp; have := hPp p hp; linarith
  set F : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (1 / ((p : ℝ) - 1)) with hFdef
  have hF0 : ∀ T ∈ P.powerset, 0 ≤ F T := by
    intro T hT
    refine Finset.prod_nonneg (fun p hp => ?_)
    have := hPp p (Finset.mem_powerset.mp hT hp)
    positivity
  have hd0 : ∀ T ∈ P.powerset, 0 < ∏ p ∈ T, p := by
    intro T hT
    refine Finset.prod_pos (fun p hp => ?_)
    exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2.pos
  -- Step 1-2: expand and dominate
  have step12 : ∑ n ∈ Icc 1 K, (1 : ℝ) / (n.totient : ℝ) ≤
      ∑ n ∈ Icc 1 K, (1 / (n : ℝ)) * ∑ T ∈ P.powerset, (if (∏ p ∈ T, p) ∣ n then F T else 0) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn0 : 0 < n := by simp only [Finset.mem_Icc] at hn; omega
    rw [inv_totient_eq n hn0]
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (expand_le K n hn) this
  -- Step 3: swap
  have step3 : ∑ n ∈ Icc 1 K, (1 / (n : ℝ)) * ∑ T ∈ P.powerset, (if (∏ p ∈ T, p) ∣ n then F T else 0) =
      ∑ T ∈ P.powerset, F T * ∑ n ∈ Icc 1 K, (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) / (n : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun n _ => ?_))
    split_ifs <;> ring
  -- Step 4: multiples
  have step4 : ∑ T ∈ P.powerset, F T * ∑ n ∈ Icc 1 K, (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
      ∑ T ∈ P.powerset, F T * ((1 / ((∏ p ∈ T, p : ℕ) : ℝ)) * (1 + Real.log K)) := by
    refine Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left ?_ (hF0 T hT))
    refine le_trans (sum_dvd_le _ K (hd0 T hT)) ?_
    have : (0 : ℝ) ≤ 1 / ((∏ p ∈ T, p : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (harm_le K) this
  -- Step 5: recombine into an Euler product
  have step5 : ∑ T ∈ P.powerset, F T * ((1 / ((∏ p ∈ T, p : ℕ) : ℝ)) * (1 + Real.log K)) =
      (1 + Real.log K) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hT := Finset.mem_powerset.mp hT
    rw [hFdef]
    simp only
    rw [Nat.cast_prod]
    have hne : ∏ p ∈ T, (p : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hPp' p (hT hp)).ne')
    have key : ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (∏ p ∈ T, (1 / ((p : ℝ) - 1))) * (1 / ∏ p ∈ T, (p : ℝ)) := by
      rw [one_div (∏ p ∈ T, (p : ℝ)), ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have h1 := (hPp p (hT hp)).ne'
      have h2 := (hPp' p (hT hp)).ne'
      field_simp
    rw [key]
    ring
  -- Step 6: the Euler product is at most `e`
  have step6 : ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∏ p ∈ P, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have := hPp p hp; have := hPp' p hp; positivity
          · have := Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1))); linarith
      _ = Real.exp (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr (le_trans ?_ (tele_le K))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => ?_)
          · intro p hp
            have hpp := Finset.mem_filter.mp hp
            simp only [Finset.mem_Icc] at hpp ⊢
            exact ⟨hpp.2.two_le, hpp.1.2⟩
          · simp only [Finset.mem_Icc] at hk
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            have : (0 : ℝ) < (k : ℝ) := by linarith
            positivity
  calc ∑ n ∈ Icc 1 K, (1 : ℝ) / (n.totient : ℝ)
      ≤ (1 + Real.log K) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← step5]; rw [step3] at step12; exact le_trans step12 step4
    _ ≤ (1 + Real.log H) * Real.exp 1 := by
        refine mul_le_mul (by linarith) step6 ?_ (by linarith)
        refine Finset.prod_nonneg (fun p hp => ?_)
        have := hPp p hp; have := hPp' p hp; positivity
    _ = Real.exp 1 * (1 + Real.log H) := by ring

end Inv1109
end


-- Cond1109
section
/-!
# Cond1109: local proof of `Cof2VrB.CondCount` (Cofactor2)

Fresh namespace `Cond1109`. `#prim(r) ≤ #characters mod r = φ(r) ≤ r` gives the first bound;
`#prim(r) τ(r)/φ(r) ≤ τ(r)` and `∑_{r ≤ m} τ(r) = ∑_{d ≤ m} ⌊m/d⌋ ≤ m H_m ≤ m (1 + log m)` give the second.
-/

namespace Cond1109

open Finset

/-- `#prim(n) ≤ #characters mod n = φ(n)` (any `Fintype` and decidability instances). -/
theorem prim_card_le (n : ℕ) [NeZero n] [Fintype (DirichletCharacter ℂ n)]
    [DecidablePred (fun ψ : DirichletCharacter ℂ n => ψ.IsPrimitive)] :
    ((univ : Finset (DirichletCharacter ℂ n)).filter (fun ψ => ψ.IsPrimitive)).card ≤ n.totient := by
  calc ((univ : Finset (DirichletCharacter ℂ n)).filter (fun ψ => ψ.IsPrimitive)).card
      ≤ (univ : Finset (DirichletCharacter ℂ n)).card := Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ n) := Finset.card_univ
    _ = Nat.card (DirichletCharacter ℂ n) := Nat.card_eq_fintype_card.symm
    _ = n.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n

/-- Shift of the index: `∑_{j < m} f (j+1) = ∑_{0 < r ≤ m} f r`. -/
theorem sum_range_succ_eq_Ioc (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range m, f (j + 1) = ∑ r ∈ Ioc 0 m, f r := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 m 1]
  congr 1

/-- The divisor-count sum: `∑_{0 < r ≤ m} τ(r) = ∑_{0 < d ≤ m} ⌊m/d⌋`. -/
theorem sum_card_divisors (m : ℕ) :
    ∑ r ∈ Ioc 0 m, r.divisors.card = ∑ d ∈ Ioc 0 m, m / d := by
  have h1 : ∀ r ∈ Ioc 0 m, r.divisors.card = ∑ d ∈ r.divisors, 1 := by
    intro r _
    rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Ioc 0 m) (s' := fun d => (Ioc 0 m).filter (fun r => d ∣ r))]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.card_eq_sum_ones]
    exact Nat.Ioc_filter_dvd_card_eq_div m d
  · intro r d
    simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hr0, hrm⟩, hdr, -⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdr hr0
      have hdr' : d ≤ r := Nat.le_of_dvd hr0 hdr
      exact ⟨⟨⟨hr0, hrm⟩, hdr⟩, hd0, le_trans hdr' hrm⟩
    · rintro ⟨⟨⟨hr0, hrm⟩, hdr⟩, -, -⟩
      exact ⟨⟨hr0, hrm⟩, hdr, Nat.pos_iff_ne_zero.mp hr0⟩

/-- `∑_{0 < r ≤ m} τ(r) ≤ m (1 + log m)` in `ℝ`. -/
theorem sum_tau_le (m : ℕ) :
    ∑ r ∈ Ioc 0 m, (r.divisors.card : ℝ) ≤ m * (1 + Real.log m) := by
  have h1 : ∑ r ∈ Ioc 0 m, (r.divisors.card : ℝ) = ∑ d ∈ Ioc 0 m, ((m / d : ℕ) : ℝ) := by
    exact_mod_cast sum_card_divisors m
  rw [h1]
  have h2 : ∑ d ∈ Ioc 0 m, ((m / d : ℕ) : ℝ) ≤ ∑ d ∈ Ioc 0 m, (m : ℝ) * (d : ℝ)⁻¹ := by
    apply Finset.sum_le_sum
    intro d _
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  have h3 : ∑ d ∈ Ioc 0 m, (m : ℝ) * (d : ℝ)⁻¹ = (m : ℝ) * (harmonic m : ℝ) := by
    rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
    congr 1
    push_cast
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have h4 : (m : ℝ) * (harmonic m : ℝ) ≤ m * (1 + Real.log m) :=
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (Nat.cast_nonneg m)
  linarith

open Classical in
/-- `Cof2VrB.CondCount`, exactly as frozen. -/
theorem condCount : Cof2VrB.CondCount := by
  unfold Cof2VrB.CondCount
  intro R hR
  set m := ⌊R⌋₊ with hm
  have hR0 : 0 ≤ R := by linarith
  have hmR : (m : ℝ) ≤ R := Nat.floor_le hR0
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact hR)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  constructor
  · calc _ ≤ ∑ j ∈ range m, (m : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
          have h1 := prim_card_le (j + 1)
          have h2 : (j + 1).totient ≤ j + 1 := Nat.totient_le (j + 1)
          exact_mod_cast le_trans h1 (le_trans h2 hj')
      _ = (m : ℝ) * m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ R ^ 2 := by nlinarith
  · have hterm : ∀ j ∈ range m,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) *
          (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) ≤ ((j + 1).divisors.card : ℝ) := by
      intro j _
      have hphi : (0 : ℝ) < ((j + 1).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos j)
      have hP : ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) ≤ ((j + 1).totient : ℝ) := by
        exact_mod_cast prim_card_le (j + 1)
      calc _ ≤ ((j + 1).totient : ℝ) * (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) :=
            mul_le_mul_of_nonneg_right hP (div_nonneg (Nat.cast_nonneg _) hphi.le)
        _ = ((j + 1).divisors.card : ℝ) := mul_div_cancel₀ _ hphi.ne'
    have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1'
    have hlog : Real.log m ≤ Real.log R := Real.log_le_log (by linarith) hmR
    calc _ ≤ ∑ j ∈ range m, ((j + 1).divisors.card : ℝ) := Finset.sum_le_sum hterm
      _ = ∑ r ∈ Ioc 0 m, (r.divisors.card : ℝ) :=
          sum_range_succ_eq_Ioc m (fun r => (r.divisors.card : ℝ))
      _ ≤ m * (1 + Real.log m) := sum_tau_le m
      _ ≤ R * (1 + Real.log R) := by
          have e1 : 0 ≤ (R - m) * (1 + Real.log m) := mul_nonneg (by linarith) (by linarith)
          have e2 : 0 ≤ R * (Real.log R - Real.log m) := mul_nonneg hR0 (by linarith)
          nlinarith

end Cond1109
end


-- SmL1109
section
/-!
# SmL1109: `Cof2VrB.SmoothL1` from `Cof2VrB.InvTotient`

Cofactor2, Fresh namespace `SmL1109`.
`‖S_{t,E}(N,r)‖ ≤ ∑_{e ≤ E} 1/φ(e) ≤ e (1 + log E) = e (1 + L/100) ≤ 2 e L` for `x ≥ e`.
-/

namespace SmL1109

open Finset Cof2Plan

theorem abs_muE_le (x : ℝ) (fa : ℕ) (ν : ℤ) (t : ℝ) (e : ℕ) : |muE x fa ν t e| ≤ 1 := by
  unfold muE
  split_ifs
  · unfold mu
    have := ArithmeticFunction.abs_moebius_le_one (n := e)
    exact_mod_cast this
  · simp

theorem muE_eq_zero (x : ℝ) (fa : ℕ) (ν : ℤ) (t : ℝ) (e : ℕ) (h : ¬ ((e : ℝ) ≤ x ^ (1 / 100 : ℝ))) :
    muE x fa ν t e = 0 := by
  unfold muE
  split_ifs with h'
  · exact absurd h'.2 h
  · rfl

theorem smoothL1 (hI : Cof2VrB.InvTotient) : Cof2VrB.SmoothL1 := by
  refine ⟨2 * Real.exp 1, Real.exp 1, by positivity, ?_⟩
  intro x hx fa ν t r N
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  set E : ℝ := x ^ (1 / 100 : ℝ) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hx1 (by norm_num)
  have hlogE : Real.log E = (1/100) * Real.log x := by
    rw [hE, Real.log_rpow hx0]
  set S := (Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊).filter (fun y : ℕ => r ∣ y ∧ Nat.Coprime y N) with hS
  have h1 : ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N‖ ≤
      ∑ y ∈ S, |muE x fa ν t y| / (y.totient : ℝ) := by
    unfold TypeI.Vr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Nat.abs_cast]
  have h2 : ∑ y ∈ S, |muE x fa ν t y| / (y.totient : ℝ) =
      ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), |muE x fa ν t y| / (y.totient : ℝ) := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro y _ hy
    by_contra hc
    apply hy
    rw [muE_eq_zero x fa ν t y hc, abs_zero, zero_div]
  have h3 : ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), |muE x fa ν t y| / (y.totient : ℝ) ≤
      ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), (1 : ℝ) / (y.totient : ℝ) := by
    apply Finset.sum_le_sum
    intro y _
    exact div_le_div_of_nonneg_right (abs_muE_le x fa ν t y) (Nat.cast_nonneg _)
  have h4 : ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), (1 : ℝ) / (y.totient : ℝ) ≤
      ∑ y ∈ Icc 1 ⌊E⌋₊, (1 : ℝ) / (y.totient : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hy
      rw [Finset.mem_Icc]
      exact ⟨hy.1.1.1, Nat.le_floor hy.2⟩
    · intro y _ _
      positivity
  have h5 := hI E hE1
  rw [hlogE] at h5
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ ≤ _ := h4
    _ ≤ Real.exp 1 * (1 + (1/100) * Real.log x) := h5
    _ ≤ 2 * Real.exp 1 * Real.log x := by
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith

end SmL1109
end


-- CZ1109
section
/-!
# CZ1109: `Cof2VrB.CZPoly` from `Cof2VrB.InvTotient`

Cofactor2, Fresh namespace `CZ1109`.
* `|Esum x κ N| ≤ ∑_{d ≤ U} log U / φ(d) ≤ (L/5) e (1 + L/5) ≤ e L²` for `x ≥ e`, every `N`;
* `cZ(Z) ≤ |Esum 1| + |Esum 1 - cZ(Z)|`, with `RoughABody` at `cA = 1`, `A = 1`, `N = 1`, and eventually
 `|C1| L / Z ≤ 1/2` (from `L² ≤ Z` eventually and `L ≥ 2|C1| + 1`), so `cZ(Z) ≤ 2 e L² + 2 |C1|`.
-/

namespace CZ1109

open Filter Asymptotics Finset Cof2Plan

/-- Eventually `(log x)^B ≤ exp((log x)^{1-κ})`, for every real `B` and every `κ < 1`. -/
theorem logpow_le_Z (B κ : ℝ) (hκ : κ < 1) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Real.log x ^ B ≤ Real.exp (Real.log x ^ (1 - κ)) := by
  have hs : 0 < 1 - κ := by linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have hc : (0:ℝ) < 1 / (|B| + 1) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hs).bound hc
  have h2 : ∀ᶠ u : ℝ in atTop, u ^ B ≤ Real.exp (u ^ (1 - κ)) := by
    filter_upwards [h1, eventually_ge_atTop (1:ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hpow0 : 0 ≤ u ^ (1 - κ) := Real.rpow_nonneg hu0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hu
    rw [Real.rpow_def_of_pos hu0]
    apply Real.exp_le_exp.mpr
    have hB : Real.log u * B ≤ Real.log u * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hlog0
    have h3 : Real.log u * |B| ≤ (1 / (|B| + 1) * u ^ (1 - κ)) * |B| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h5 : 1 / (|B| + 1) * |B| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hB1]; linarith
    have h4 : (1 / (|B| + 1) * u ^ (1 - κ)) * |B| ≤ u ^ (1 - κ) := by
      calc (1 / (|B| + 1) * u ^ (1 - κ)) * |B| = (1 / (|B| + 1) * |B|) * u ^ (1 - κ) := by ring
        _ ≤ 1 * u ^ (1 - κ) := mul_le_mul_of_nonneg_right h5 hpow0
        _ = u ^ (1 - κ) := one_mul _
    linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually h2)
  exact ⟨x0, hx0⟩

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem le_log_of_exp_le {x a : ℝ} (hx : Real.exp a ≤ x) : a ≤ Real.log x := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> simp

/-- `|Esum x κ N| ≤ e L²` for `x ≥ e`, every `κ` and every `N`. -/
theorem abs_Esum_le (hI : Cof2VrB.InvTotient) (κ : ℝ) {x : ℝ} (hx : Real.exp 1 ≤ x) (N : ℕ) :
    |Rough.Esum x κ N| ≤ Real.exp 1 * Real.log x ^ 2 := by
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := le_log_of_exp_le hx
  unfold Rough.Esum
  set U : ℝ := x ^ (1 / 5 : ℝ) with hU
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hlogU : Real.log U = (1/5) * Real.log x := by rw [hU, Real.log_rpow hx0]
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
      |ArcsMS.RZ (Rough.Zc x κ) d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ)|
        ≤ Real.log U * (1 / (d.totient : ℝ)) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd.1.1
    have hdU : (d:ℝ) ≤ U := (Nat.le_floor_iff (by linarith)).1 hd.1.2
    have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hlogd : Real.log d ≤ Real.log U := Real.log_le_log (by linarith) hdU
    have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hphi : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [abs_div, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hlogd0, mul_one_div]
    apply div_le_div_of_nonneg_right _ hphi.le
    calc |ArcsMS.RZ (Rough.Zc x κ) d| * |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * Real.log d
        ≤ 1 * 1 * Real.log U := by
          apply mul_le_mul (mul_le_mul (abs_RZ_le _ _) hmu (abs_nonneg _) zero_le_one) hlogd hlogd0
            (by norm_num)
      _ = Real.log U := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N), (1 / (d.totient : ℝ)) ≤
      ∑ d ∈ Icc 1 ⌊U⌋₊, (1 : ℝ) / (d.totient : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have h4 := hI U hU1
  rw [hlogU] at h4 ⊢
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc 1 / 5 * Real.log x * ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N), (1 / (d.totient : ℝ))
      ≤ 1 / 5 * Real.log x * (Real.exp 1 * (1 + 1 / 5 * Real.log x)) := by
        apply mul_le_mul_of_nonneg_left (h3.trans h4)
        positivity
    _ ≤ Real.exp 1 * Real.log x ^ 2 := by
        have ha : 0 ≤ Real.exp 1 * Real.log x * (Real.log x - 1) :=
          mul_nonneg (mul_nonneg he.le (by linarith)) (by linarith)
        have hb : 0 ≤ Real.exp 1 * Real.log x := mul_nonneg he.le (by linarith)
        nlinarith

theorem czPoly (hI : Cof2VrB.InvTotient) : Cof2VrB.CZPoly := by
  intro hR κ hκ hκ1
  obtain ⟨C1, x1, hC1⟩ := hR κ 1 1 hκ hκ1 one_pos one_pos
  obtain ⟨x2, hx2⟩ := logpow_le_Z 2 κ hκ1
  set K : ℝ := |C1| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  refine ⟨2 * Real.exp 1 + 2 * K, max (max (Real.exp 1) x1) (max x2 (Real.exp (2 * K + 1))),
    by positivity, ?_⟩
  intro x hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : Real.exp (2 * K + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hxe
  have hL : 1 ≤ Real.log x := le_log_of_exp_le hxe
  have hLK : 2 * K + 1 ≤ Real.log x := le_log_of_exp_le hxK
  have hL2 : Real.log x ^ (2:ℝ) = Real.log x ^ 2 := Real.rpow_two _
  rw [hL2]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hE : ∀ N : ℕ, |Rough.Esum x κ N| ≤ Real.exp 1 * Real.log x ^ 2 :=
    fun N => abs_Esum_le hI κ hxe N
  have hL20 : 1 ≤ Real.log x ^ 2 := by nlinarith
  refine ⟨?_, fun N _ => (hE N).trans (by nlinarith)⟩
  have hN := (hC1 x hxx1 1 le_rfl (by rw [Nat.cast_one, one_mul]; exact hx1)).2
  have hZ : Real.log x ^ (2:ℝ) ≤ Rough.Zc x κ := hx2 x hxx2
  rw [hL2] at hZ
  set Z := Rough.Zc x κ with hZdef
  set c := Rough.cZ Z with hcdef
  have hc0 : 0 ≤ c := cZ_nonneg Z
  have hZpos : 0 < Z := Real.exp_pos _
  have hA : C1 * (Real.log x / Z) * c ≤ K * (Real.log x / Z) * c := by
    have h0 : 0 ≤ Real.log x / Z * c := mul_nonneg (div_nonneg (by linarith) hZpos.le) hc0
    calc C1 * (Real.log x / Z) * c = C1 * (Real.log x / Z * c) := by ring
      _ ≤ K * (Real.log x / Z * c) := mul_le_mul_of_nonneg_right (le_abs_self C1) h0
      _ = K * (Real.log x / Z) * c := by ring
  have hLinv : Real.log x ^ (-1:ℝ) = (Real.log x)⁻¹ := Real.rpow_neg_one _
  have hB : C1 * Real.log x ^ (-1:ℝ) ≤ K := by
    rw [hLinv]
    have h1 : 0 < (Real.log x)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    calc C1 * (Real.log x)⁻¹ ≤ K * (Real.log x)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C1) h1.le
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left h2 hK0
      _ = K := mul_one K
  have hKL : 2 * K * Real.log x ≤ Z := by nlinarith
  have hC : K * (Real.log x / Z) * c ≤ c / 2 := by
    rw [show K * (Real.log x / Z) * c = (K * Real.log x * c) / Z by ring, div_le_iff₀ hZpos]
    nlinarith [mul_le_mul_of_nonneg_left hKL hc0]
  have h1 : c ≤ |Rough.Esum x κ 1| + |Rough.Esum x κ 1 - c| := by
    have := abs_sub_abs_le_abs_sub c (Rough.Esum x κ 1)
    rw [abs_of_nonneg hc0, abs_sub_comm] at this
    linarith
  have hE1 := hE 1
  nlinarith

end CZ1109
end


-- ST1109
section
/-!
# ST1109: a proof of the frozen `Cof2VrB.SmoothTail` from `Cof2VrB.CZPoly` (Cofactor2)

Rankin's trick with `σ = 1/log Z = L^{-(1-κ)}`: the tail of the smooth sum beyond `E = x^{1/100}` is at most
`E^{-σ} ∑_{e ∣ P(t)} e^σ/φ(e) = exp(-L^κ/100) ∏_{p ≤ t} (1 + p^σ/(p-1)) ≤ exp(-L^κ/100) cZ(t)^3`,
and `cZ(t) ≤ cZ(Z) ≤ C L^2` by `CZPoly`.
-/

namespace ST1109

open Filter Asymptotics Finset Cof2Plan

/-- Eventually `(log x)^B ≤ exp((log x)^s / 100)`, every real `B`, `s > 0`. -/
theorem logpow_le_exp (B s : ℝ) (hs : 0 < s) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Real.log x ^ B ≤ Real.exp (Real.log x ^ s / 100) := by
  have hB1 : 0 < |B| + 1 := by positivity
  have hc : (0:ℝ) < 1 / (100 * (|B| + 1)) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hs).bound hc
  have h2 : ∀ᶠ u : ℝ in atTop, u ^ B ≤ Real.exp (u ^ s / 100) := by
    filter_upwards [h1, eventually_ge_atTop (1:ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hpow0 : 0 ≤ u ^ s := Real.rpow_nonneg hu0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hu
    rw [Real.rpow_def_of_pos hu0]
    apply Real.exp_le_exp.mpr
    have hB : Real.log u * B ≤ Real.log u * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hlog0
    have h3 : Real.log u * |B| ≤ (1 / (100 * (|B| + 1)) * u ^ s) * |B| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h5 : 1 / (100 * (|B| + 1)) * |B| ≤ 1 / 100 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg B]
    have h4 : (1 / (100 * (|B| + 1)) * u ^ s) * |B| ≤ u ^ s / 100 := by
      calc (1 / (100 * (|B| + 1)) * u ^ s) * |B| = (1 / (100 * (|B| + 1)) * |B|) * u ^ s := by ring
        _ ≤ (1 / 100) * u ^ s := mul_le_mul_of_nonneg_right h5 hpow0
        _ = u ^ s / 100 := by ring
    linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually h2)
  exact ⟨x0, hx0⟩

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_nonneg (fun p hp => ?_)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem cZ_mono {w Z : ℝ} (h : w ≤ Z) : Rough.cZ w ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono h)⟩, hp.2⟩
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    apply div_nonneg <;> linarith
  · intro p hp _
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem sqf_primorial (n : ℕ) : Squarefree (primorial n) := by
  unfold primorial
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hc : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hpq
    simp only [Function.onFun]
    exact Nat.coprime_iff_isRelPrime.mp hc
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact hp'.prime.squarefree

theorem pf_primorial (n : ℕ) : (primorial n).primeFactors = (range (n + 1)).filter Nat.Prime := by
  unfold primorial
  exact Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)

theorem dvd_primorial_iff (n e : ℕ) :
    e ∣ primorial n ↔ Squarefree e ∧ ∀ p ∈ e.primeFactors, p ≤ n := by
  constructor
  · intro h
    refine ⟨Squarefree.squarefree_of_dvd h (sqf_primorial n), fun p hp => ?_⟩
    have hp2 : p ∈ (primorial n).primeFactors :=
      Nat.primeFactors_mono h (primorial_pos n).ne' hp
    rw [pf_primorial] at hp2
    have := (Finset.mem_filter.mp hp2).1
    rw [Finset.mem_range] at this
    omega
  · rintro ⟨hsq, hle⟩
    have h1 := Nat.prod_primeFactors_of_squarefree hsq
    have h2 := Nat.prod_primeFactors_of_squarefree (sqf_primorial n)
    rw [← h1, ← h2, pf_primorial]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hle p hp; omega, Nat.prime_of_mem_primeFactors hp⟩

/-- `e ↦ e^σ/φ(e)` as an arithmetic function. -/
noncomputable def fsig (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun e => (e : ℝ) ^ σ / (e.totient : ℝ), by simp⟩

theorem fsig_apply (σ : ℝ) (e : ℕ) : fsig σ e = (e : ℝ) ^ σ / (e.totient : ℝ) := rfl

theorem fsig_mult (σ : ℝ) : (fsig σ).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [fsig_apply]; simp
  · intro m n hmn
    rw [fsig_apply, fsig_apply, fsig_apply, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.totient_mul hmn, Nat.cast_mul,
      mul_div_mul_comm]

/-- `∑_{e ∣ P(n)} e^σ/φ(e) = ∏_{p ≤ n} (1 + p^σ/(p-1))`. -/
theorem sum_rpow_div (n : ℕ) (σ : ℝ) :
    ∑ e ∈ (primorial n).divisors, (e : ℝ) ^ σ / (e.totient : ℝ) =
      ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := by
  have h := (fsig_mult σ).prodPrimeFactors_one_add_of_squarefree (sqf_primorial n)
  rw [pf_primorial] at h
  simp only [fsig_apply] at h
  rw [← h]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Nat.totient_prime (Finset.mem_filter.mp hp).2,
    Nat.cast_sub (Finset.mem_filter.mp hp).2.one_lt.le, Nat.cast_one]

theorem abs_mu_le (e : ℕ) : |mu e| ≤ 1 := by
  unfold mu
  rw [← Int.cast_abs]
  have := ArithmeticFunction.abs_moebius_le_one (n := e)
  exact_mod_cast this

/-- The truncated smooth sum is the restriction of the complete one to `e ≤ E` (for `x ≥ 1`). -/
theorem vr_eq (x : ℝ) (hx : 1 ≤ x) (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ) :
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N =
      (((∑ e ∈ ((primorial ⌊t⌋₊).divisors.filter
          (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N)).filter
            (fun e : ℕ => (e : ℝ) ≤ x ^ (1 / 100 : ℝ)),
          mu e / (e.totient : ℝ)) : ℝ) : ℂ) := by
  classical
  have hEQ : x ^ (1 / 100 : ℝ) ≤ x ^ (9 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hreal : ∑ y ∈ (Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊).filter (fun y : ℕ => r ∣ y ∧ Nat.Coprime y N),
      muE x fa ν t y / (y.totient : ℝ) =
      ∑ e ∈ ((primorial ⌊t⌋₊).divisors.filter
          (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N)).filter
            (fun e : ℕ => (e : ℝ) ≤ x ^ (1 / 100 : ℝ)),
          mu e / (e.totient : ℝ) := by
    unfold muE
    simp only [ite_div, zero_div]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext (fun y => ?_)) (fun _ _ => rfl)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisors]
    unfold Pfr
    constructor
    · rintro ⟨⟨⟨h1, hQ⟩, hr, hN⟩, ⟨hsq, hM, hp⟩, hE⟩
      refine ⟨⟨⟨?_, (primorial_pos _).ne'⟩, hM, hr, hN⟩, hE⟩
      refine (dvd_primorial_iff _ _).mpr ⟨hsq, fun p hpp => ?_⟩
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hpp).ne_zero
      exact (Nat.le_floor_iff' hp0).mpr (hp p hpp)
    · rintro ⟨⟨⟨hd, hP⟩, hM, hr, hN⟩, hE⟩
      have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hd (primorial_pos _)
      obtain ⟨hsq, hle⟩ := (dvd_primorial_iff _ _).mp hd
      refine ⟨⟨⟨hy0, ?_⟩, hr, hN⟩, ⟨hsq, hM, fun p hpp => ?_⟩, hE⟩
      · exact Nat.le_floor (le_trans hE hEQ)
      · have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hpp).ne_zero
        exact (Nat.le_floor_iff' hp0).mp (hle p hpp)
  unfold TypeI.Vr
  rw [← hreal]
  push_cast
  rfl

/-- Rankin: for `x ≥ 1`, `σ ≥ 0`, the tail is at most `E^{-σ} ∑_{e ∣ P(t)} e^σ/φ(e)`. -/
theorem tail_le (x : ℝ) (hx : 1 ≤ x) (fa : ℕ) (ν : ℤ) (t : ℝ) (r N : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N -
          (((∑ e ∈ (primorial ⌊t⌋₊).divisors.filter
              (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N),
              mu e / (e.totient : ℝ)) : ℝ) : ℂ)‖ ≤
      (x ^ (1 / 100 : ℝ)) ^ (-σ) * ∑ e ∈ (primorial ⌊t⌋₊).divisors, (e : ℝ) ^ σ / (e.totient : ℝ) := by
  classical
  rw [vr_eq x hx fa ν t r N, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set E := x ^ (1 / 100 : ℝ) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos (by linarith) _
  set D := (primorial ⌊t⌋₊).divisors.filter
    (fun e : ℕ => Nat.Coprime e (M0 fa ν) ∧ r ∣ e ∧ Nat.Coprime e N) with hD
  have hsplit := Finset.sum_filter_add_sum_filter_not D (fun e : ℕ => (e : ℝ) ≤ E)
    (fun e => mu e / (e.totient : ℝ))
  have hdiff : ∑ e ∈ D.filter (fun e : ℕ => (e : ℝ) ≤ E), mu e / (e.totient : ℝ) -
      ∑ e ∈ D, mu e / (e.totient : ℝ) =
      -∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), mu e / (e.totient : ℝ) := by
    rw [← hsplit]; ring
  rw [hdiff, abs_neg]
  have hsub : D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E) ⊆ (primorial ⌊t⌋₊).divisors :=
    fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  calc |∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), mu e / (e.totient : ℝ)|
      ≤ ∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), |mu e / (e.totient : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ D.filter (fun e : ℕ => ¬ (e : ℝ) ≤ E), ((e : ℝ) ^ σ * E ^ (-σ)) / (e.totient : ℝ) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have hlt : E < (e : ℝ) := lt_of_not_ge (Finset.mem_filter.mp he).2
        have he0 : (0 : ℝ) < (e : ℝ) := lt_trans hE0 hlt
        have hphi : (0 : ℝ) ≤ (e.totient : ℝ) := Nat.cast_nonneg _
        rw [abs_div, abs_of_nonneg hphi]
        apply div_le_div_of_nonneg_right _ hphi
        have h1 : 1 ≤ (e : ℝ) ^ σ * E ^ (-σ) := by
          rw [Real.rpow_neg hE0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hE0 σ)]
          exact Real.rpow_le_rpow hE0.le hlt.le hσ
        linarith [abs_mu_le e]
    _ ≤ ∑ e ∈ (primorial ⌊t⌋₊).divisors, ((e : ℝ) ^ σ * E ^ (-σ)) / (e.totient : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => ?_)
        have : (0 : ℝ) ≤ (e : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have : (0 : ℝ) ≤ E ^ (-σ) := Real.rpow_nonneg hE0.le _
        positivity
    _ = E ^ (-σ) * ∑ e ∈ (primorial ⌊t⌋₊).divisors, (e : ℝ) ^ σ / (e.totient : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        ring

theorem range_eq_Icc (n : ℕ) : (range (n + 1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

/-- The frozen `Cof2VrB.SmoothTail`, from `Cof2VrB.CZPoly`. -/
theorem smoothTail (hCZ : Cof2VrB.CZPoly) : Cof2VrB.SmoothTail := by
  intro hR κ J hκ0 hκ1
  obtain ⟨C1, x1, hC1, hx1⟩ := hCZ hR κ hκ0 hκ1
  obtain ⟨x2, hx2⟩ := logpow_le_exp (6 + J) κ hκ0
  refine ⟨C1 ^ 3, max (max x1 x2) (Real.exp 1), by positivity, ?_⟩
  intro x hx fa ν t r N ht2 htZ
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxone : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp 1]) hxe
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLs : 0 < L ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  set σ : ℝ := 1 / L ^ (1 - κ) with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  have hcz := (hx1 x hx1').1
  -- Rankin
  have hT := tail_le x hxone fa ν t r N σ hσ0
  rw [sum_rpow_div] at hT
  -- E^{-σ} = exp(-L^κ/100)
  have hLk : L / L ^ (1 - κ) = L ^ κ := by
    rw [div_eq_iff hLs.ne', ← Real.rpow_add hL0, show κ + (1 - κ) = 1 by ring, Real.rpow_one]
  have hE : (x ^ (1 / 100 : ℝ)) ^ (-σ) = Real.exp (-(L ^ κ / 100)) := by
    rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1
    rw [← hL, hσdef, ← hLk]
    ring
  -- each factor is at most (p/(p-1))^3
  have ht0 : 0 ≤ t := by linarith
  have hfac : ∀ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime,
      1 + (p : ℝ) ^ σ / ((p : ℝ) - 1) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hpn : p ≤ ⌊t⌋₊ := by have := (Finset.mem_filter.mp hp).1; rw [Finset.mem_range] at this; omega
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hpt : (p : ℝ) ≤ t := le_trans (Nat.cast_le.mpr hpn) (Nat.floor_le ht0)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpZ : Real.log p ≤ L ^ (1 - κ) := by
      have := Real.log_le_log hp0 (le_trans hpt htZ)
      rwa [Real.log_exp] at this
    have hps : (p : ℝ) ^ σ ≤ 3 := by
      rw [Real.rpow_def_of_pos hp0]
      have h1 : Real.log p * σ ≤ 1 := by
        rw [hσdef, mul_one_div, div_le_one hLs]; exact hpZ
      have h2 : Real.exp (Real.log p * σ) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; linarith
      linarith
    have hu : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    set u := 1 / ((p : ℝ) - 1) with hudef
    have hu0 : 0 < u := by positivity
    have hpu : (p : ℝ) / ((p : ℝ) - 1) = 1 + u := by rw [hudef]; field_simp; ring
    have hpsu : (p : ℝ) ^ σ / ((p : ℝ) - 1) ≤ 3 * u := by
      rw [hudef, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hps hu0.le
    rw [hpu]
    nlinarith [hu0, sq_nonneg u, pow_pos hu0 3]
  have hprod : ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) ≤
      (C1 * L ^ (2 : ℝ)) ^ 3 := by
    calc ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1))
        ≤ ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) hfac
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : (0 : ℝ) ≤ (p : ℝ) ^ σ := Real.rpow_nonneg (by linarith) _
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
      _ = (Rough.cZ t) ^ 3 := by
          rw [Finset.prod_pow, Rough.cZ, range_eq_Icc]
      _ ≤ (Rough.cZ (Rough.Zc x κ)) ^ 3 := by
          refine pow_le_pow_left₀ (cZ_nonneg t) (cZ_mono htZ) 3
      _ ≤ (C1 * L ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ (cZ_nonneg _) hcz 3
  -- the final saving
  have hfin : L ^ (6 : ℝ) * Real.exp (-(L ^ κ / 100)) ≤ L ^ (-J) := by
    have h := hx2 x hx2'
    have hpos : 0 < L ^ (6 + J) := Real.rpow_pos_of_pos hL0 _
    rw [Real.exp_neg]
    calc L ^ (6 : ℝ) * (Real.exp (L ^ κ / 100))⁻¹ ≤ L ^ (6 : ℝ) * (L ^ (6 + J))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL0.le _)
          exact inv_anti₀ hpos h
      _ = L ^ (-J) := by
          rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
          congr 1; ring
  have hexp0 : 0 ≤ Real.exp (-(L ^ κ / 100)) := (Real.exp_pos _).le
  calc _ ≤ (x ^ (1 / 100 : ℝ)) ^ (-σ) *
        ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := hT
    _ = Real.exp (-(L ^ κ / 100)) *
        ∏ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := by rw [hE]
    _ ≤ Real.exp (-(L ^ κ / 100)) * (C1 * L ^ (2 : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left hprod hexp0
    _ = C1 ^ 3 * (L ^ (6 : ℝ) * Real.exp (-(L ^ κ / 100))) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ (2 : ℝ)) 3, ← Real.rpow_mul hL0.le]
        norm_num
        ring
    _ ≤ C1 ^ 3 * L ^ (-J) := mul_le_mul_of_nonneg_left hfin (by positivity)

end ST1109
end


-- W2D1109
section
/-!
# W2D1109: `Cof2VrB.W2Defect` from `Cof2VrB.InvTotient` (Cofactor2)

`J_N = D_N H_N + Δ_N`, `H_N = ∑_{ℓ} Λ(ℓ) R_Z(ℓ)/φ(ℓ) ≤ e L²` (InvTotient at `H = U`), and
`Δ_N = ∑_{d,ℓ} μ(d) R_Z(d) Λ(ℓ) R_Z(ℓ) (1/φ(dℓ) - 1/(φ(d)φ(ℓ)))`. For `ℓ = p^k` (`p > Z`) the bracket is `0` if
`p ∤ d` and `-1/(p φ(d) φ(ℓ))` if `p ∣ d` (`Nat.totient_gcd_mul_totient_mul`); the multiples of `p` cost
`(1/(p-1)) ∑_{m ≤ U} 1/φ(m)`; reindexing `ℓ = p^k` by `(p, k)`, the geometric sum in `k` and the telescoping sum
over `p > Z` give `|Δ_N| ≤ e(1 + L/5) · 8 (L/5) / Z²`.
-/

namespace W2D1109

open Finset Cof2Plan

/-- For `ℓ = p^k`: `|1/φ(d p^k) - 1/(φ(d) φ(p^k))| ≤ [p ∣ d] / (p φ(d) φ(p^k))`. -/
theorem delta_le (p k d : ℕ) (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) :
    |(1 : ℝ) / ((d * p ^ k).totient : ℝ) - 1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ))| ≤
      if p ∣ d then 1 / ((p : ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ)) else 0 := by
  have hφd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd
  have hφl : (0:ℝ) < (p ^ k).totient := by exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos k)
  have hφT : (0:ℝ) < (d * p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.mul_pos hd (pow_pos hp.pos k))
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  split_ifs with hdvd
  · have hg := Nat.totient_gcd_mul_totient_mul d (p ^ k)
    obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right d (p ^ k))
    have hj1 : 1 ≤ j := by
      by_contra h
      have h0 : j = 0 := by omega
      rw [h0, pow_zero] at hgj
      have h2 : p ∣ Nat.gcd d (p ^ k) := Nat.dvd_gcd hdvd (dvd_pow_self p hk.ne')
      rw [hgj] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
    rw [hgj, Nat.totient_prime_pow hp (by omega : 0 < j)] at hg
    have h2 := congrArg (fun n : ℕ => (n : ℝ)) hg
    simp only [Nat.cast_mul, Nat.cast_pow] at h2
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h2
    have hpj : (p:ℝ) ^ j = (p:ℝ) ^ (j - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [hpj] at h2
    have hpj0 : (0:ℝ) < (p:ℝ) ^ (j - 1) := by positivity
    have hR : ((p:ℝ) - 1) * ((d * p ^ k).totient : ℝ) =
        (p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ) := by
      have h3 : (p:ℝ) ^ (j - 1) * (((p:ℝ) - 1) * ((d * p ^ k).totient : ℝ)) =
          (p:ℝ) ^ (j - 1) * ((p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ)) := by
        linear_combination h2
      exact mul_left_cancel₀ hpj0.ne' h3
    have hT : ((d * p ^ k).totient : ℝ) = (p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ) / ((p:ℝ) - 1) := by
      rw [eq_div_iff (by linarith)]; linarith [hR]
    rw [hT]
    have hne1 : (p:ℝ) - 1 ≠ 0 := by linarith
    have hval : (1:ℝ) / ((p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ) / ((p:ℝ) - 1)) -
        1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ)) =
        -(1 / ((p : ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ))) := by
      field_simp
      ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]
  · have hcop : Nat.Coprime d (p ^ k) :=
      Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).2 hdvd).symm
    rw [Nat.totient_mul hcop, Nat.cast_mul, sub_self, abs_zero]

/-- The multiples of a prime `p` in `[1, K]`: `∑_{d ≤ K, p ∣ d} 1/φ(d) ≤ (1/(p-1)) ∑_{m ≤ K} 1/φ(m)`. -/
theorem sum_mult_totient (p K : ℕ) (hp : p.Prime) :
    ∑ d ∈ Icc 1 K, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) ≤
      (1 / ((p : ℝ) - 1)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ) := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hsub : (Icc 1 K).filter (fun n => p ∣ n) ⊆ (Icc 1 K).image (fun m => p * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    simp only [Finset.mem_Icc]
    exact ⟨hk, le_trans (Nat.le_mul_of_pos_left k hp.pos) h2⟩
  calc ∑ n ∈ (Icc 1 K).filter (fun n => p ∣ n), (1 : ℝ) / (n.totient : ℝ)
      ≤ ∑ n ∈ (Icc 1 K).image (fun m => p * m), (1 : ℝ) / (n.totient : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        positivity
    _ = ∑ m ∈ Icc 1 K, (1 : ℝ) / ((p * m).totient : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    _ ≤ ∑ m ∈ Icc 1 K, 1 / ((p : ℝ) - 1) * (1 / (m.totient : ℝ)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm0 : 0 < m := by simp only [Finset.mem_Icc] at hm; omega
        have hsup := Nat.totient_super_multiplicative p m
        rw [Nat.totient_prime hp] at hsup
        have hsupR : ((p:ℝ) - 1) * (m.totient : ℝ) ≤ ((p * m).totient : ℝ) := by
          have h3 := (Nat.cast_le (α := ℝ)).2 hsup
          rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h3
          exact h3
        have hφm : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 hm0
        have hp1' : (0:ℝ) < (p:ℝ) - 1 := by linarith
        have hpos : (0:ℝ) < ((p:ℝ) - 1) * (m.totient : ℝ) := mul_pos hp1' hφm
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le hpos hsupR

/-- Geometric sum: `∑_{k=1}^{K} p^{-k} ≤ 1/(p-1)` for `p > 1`. -/
theorem geom_le (p : ℝ) (hp : 1 < p) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 / p) ^ k ≤ 1 / (p - 1) := by
  have h0 : (0:ℝ) ≤ 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) h0 h1
  have hIcc : Icc 1 K = Ico 1 (K + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  refine le_trans h (le_of_eq ?_)
  have hp0 : p ≠ 0 := by positivity
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp

/-- Telescoping: `∑_{p=a}^{a+n} 1/((p-1)(p-2)) = 1/(a-2) - 1/(a+n-1)` for `a ≥ 3`. -/
theorem tele_eq (a : ℕ) (ha : 3 ≤ a) (n : ℕ) :
    ∑ p ∈ Icc a (a + n), (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) =
      1 / ((a : ℝ) - 2) - 1 / ((a : ℝ) + n - 1) := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  induction n with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero]
    have h1 : (a:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (a:ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0:ℝ) ≤ m := by positivity
    have h1 : (a:ℝ) + m - 1 ≠ 0 := by linarith
    have h2 : (a:ℝ) + m ≠ 0 := by linarith
    have h3 : (a:ℝ) - 2 ≠ 0 := by linarith
    push_cast
    rw [show (a:ℝ) + m + 1 - 1 = a + m by ring, show (a:ℝ) + m + 1 - 2 = a + m - 1 by ring,
      show (a:ℝ) + (m + 1) - 1 = a + m by ring]
    field_simp
    ring

theorem tele_le (a b : ℕ) (ha : 3 ≤ a) :
    ∑ p ∈ Icc a b, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤ 1 / ((a : ℝ) - 2) := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  rcases Nat.lt_or_ge b a with hb | hb
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have : (0:ℝ) < (a:ℝ) - 2 := by linarith
    positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [tele_eq a ha n]
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hpos : (0:ℝ) < (a:ℝ) + n - 1 := by linarith
    have : (0:ℝ) ≤ 1 / ((a:ℝ) + n - 1) := by positivity
    linarith

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem RZ_nonneg (Z : ℝ) (d : ℕ) : 0 ≤ ArcsMS.RZ Z d := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem RZ_le_one (Z : ℝ) (d : ℕ) : ArcsMS.RZ Z d ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem le_log_of_exp_le {x a : ℝ} (hx : Real.exp a ≤ x) : a ≤ Real.log x := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

/-- The inner sum over `d` for a fixed `ℓ` with `Λ(ℓ) R_Z(ℓ) ≠ 0`. -/
theorem per_l (Z : ℝ) (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 K) (l : ℕ)
    (hb : ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0) :
    ∑ d ∈ S, |mu d * ArcsMS.RZ Z d| * |ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l| *
        |(1 : ℝ) / ((d * l).totient : ℝ) - 1 / ((d.totient : ℝ) * (l.totient : ℝ))| ≤
      (∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ)) *
        (ArithmeticFunction.vonMangoldt l / ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1))) := by
  have hΛ : ArithmeticFunction.vonMangoldt l ≠ 0 := left_ne_zero_of_mul hb
  obtain ⟨p, k, hp, hk, rfl⟩ :=
    (isPrimePow_nat_iff l).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
  rw [Nat.Prime.pow_minFac hp hk.ne']
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ k) := ArithmeticFunction.vonMangoldt_nonneg
  have hb' : |ArithmeticFunction.vonMangoldt (p ^ k) * ArcsMS.RZ Z (p ^ k)| ≤
      ArithmeticFunction.vonMangoldt (p ^ k) := by
    rw [abs_mul, abs_of_nonneg hΛ0]
    calc ArithmeticFunction.vonMangoldt (p ^ k) * |ArcsMS.RZ Z (p ^ k)|
        ≤ ArithmeticFunction.vonMangoldt (p ^ k) * 1 := mul_le_mul_of_nonneg_left (abs_RZ_le _ _) hΛ0
      _ = ArithmeticFunction.vonMangoldt (p ^ k) := mul_one _
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hφl : (0:ℝ) < (p ^ k).totient := by exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos k)
  have hterm : ∀ d ∈ S, |mu d * ArcsMS.RZ Z d| * |ArithmeticFunction.vonMangoldt (p ^ k) * ArcsMS.RZ Z (p ^ k)| *
        |(1 : ℝ) / ((d * p ^ k).totient : ℝ) - 1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ))| ≤
      ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
        (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) := by
    intro d hd
    have hd0 : 0 < d := by
      have := hS hd
      simp only [Finset.mem_Icc] at this
      omega
    have hmu : |mu d * ArcsMS.RZ Z d| ≤ 1 := by
      rw [abs_mul]
      have h1 : |mu d| ≤ 1 := by
        unfold mu
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      calc |mu d| * |ArcsMS.RZ Z d| ≤ 1 * 1 := mul_le_mul h1 (abs_RZ_le _ _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hδ := delta_le p k d hp hk hd0
    have hφd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd0
    calc |mu d * ArcsMS.RZ Z d| * |ArithmeticFunction.vonMangoldt (p ^ k) * ArcsMS.RZ Z (p ^ k)| *
          |(1 : ℝ) / ((d * p ^ k).totient : ℝ) - 1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ))|
        ≤ 1 * ArithmeticFunction.vonMangoldt (p ^ k) *
            (if p ∣ d then 1 / ((p : ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ)) else 0) := by
          apply mul_le_mul (mul_le_mul hmu hb' (abs_nonneg _) zero_le_one) hδ (abs_nonneg _)
          rw [one_mul]; exact hΛ0
      _ = ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
            (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) := by
          split_ifs
          · field_simp
          · simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hsub : ∑ d ∈ S, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) ≤
      ∑ d ∈ Icc 1 K, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => ?_)
    split_ifs
    · positivity
    · exact le_refl 0
  have hm := sum_mult_totient p K hp
  have hc0 : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) :=
    div_nonneg hΛ0 (by positivity)
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  calc ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
        ∑ d ∈ S, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0)
      ≤ ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
          ((1 / ((p : ℝ) - 1)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsub.trans hm) hc0
    _ = (∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ)) *
          (ArithmeticFunction.vonMangoldt (p ^ k) / (((p ^ k).totient : ℝ) * (p : ℝ) * ((p : ℝ) - 1))) := by
        field_simp

/-- The sum over `k` for a fixed prime `p ≤ U`. -/
theorem per_p (p K : ℕ) (hp : p.Prime) (U : ℝ) (hpU : (p:ℝ) ≤ U) :
    ∑ k ∈ Icc 1 K, ArithmeticFunction.vonMangoldt (p ^ k) /
        (((p ^ k).totient : ℝ) * ((p ^ k).minFac : ℝ) * (((p ^ k).minFac : ℝ) - 1)) ≤
      Real.log U * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hlog : Real.log p ≤ Real.log U := Real.log_le_log hp0 hpU
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  have hterm : ∀ k ∈ Icc 1 K, ArithmeticFunction.vonMangoldt (p ^ k) /
        (((p ^ k).totient : ℝ) * ((p ^ k).minFac : ℝ) * (((p ^ k).minFac : ℝ) - 1)) =
      Real.log p / ((p:ℝ) - 1) ^ 2 * (1 / (p:ℝ)) ^ k := by
    intro k hk
    have hk0 : 0 < k := by
      simp only [Finset.mem_Icc] at hk
      omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0.ne', ArithmeticFunction.vonMangoldt_apply_prime hp,
      Nat.Prime.pow_minFac hp hk0.ne', Nat.totient_prime_pow hp hk0]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have hpk : (p:ℝ) ^ k = (p:ℝ) ^ (k - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [one_div_pow, hpk]
    have hne2 : (p:ℝ) ^ (k - 1) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hg := geom_le (p:ℝ) hp1 K
  have hc : 0 ≤ Real.log p / ((p:ℝ) - 1) ^ 2 := div_nonneg hlog0 (sq_nonneg _)
  have hq : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h1 : 0 ≤ 1 / ((p:ℝ) - 1) := by positivity
  calc Real.log p / ((p:ℝ) - 1) ^ 2 * ∑ k ∈ Icc 1 K, (1 / (p:ℝ)) ^ k
      ≤ Real.log p / ((p:ℝ) - 1) ^ 2 * (1 / ((p:ℝ) - 1)) := mul_le_mul_of_nonneg_left hg hc
    _ ≤ Real.log U * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) := by
        rw [div_eq_mul_one_div (Real.log p)]
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_right hlog (by positivity)

/-- `1/(p-1)^3 ≤ (2/Z) / ((p-1)(p-2))` for `p > Z ≥ 2`. -/
theorem step_b (p : ℕ) (Z : ℝ) (hZ : 2 ≤ Z) (hZp : Z < p) (L : ℝ) (hL : 0 ≤ L) :
    L * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) ≤
      L * (2 / Z) * (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
  have h2 : 2 < p := by exact_mod_cast (lt_of_le_of_lt hZ hZp)
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h2
  have ha : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hb : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have hZ0 : 0 < Z := by linarith
  have h3 : 1 / ((p:ℝ) - 1) ≤ 2 / Z := by
    rw [div_le_div_iff₀ ha hZ0]; linarith
  have h4 : 1 / ((p:ℝ) - 1) ^ 2 ≤ 1 / (((p:ℝ) - 1) * ((p:ℝ) - 2)) := by
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    nlinarith
  have h5 : (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) ≤
      (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) * (2 / Z) :=
    mul_le_mul h4 h3 (by positivity) (by positivity)
  calc L * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1))
      = L * ((1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1))) := by ring
    _ ≤ L * ((1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) * (2 / Z)) := mul_le_mul_of_nonneg_left h5 hL
    _ = L * (2 / Z) * (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by ring

/-- The frozen `Cof2VrB.W2Defect`, from `Cof2VrB.InvTotient`; `C = 8 e`, `x0 = e`. -/
theorem w2Defect (hI : Cof2VrB.InvTotient) : Cof2VrB.W2Defect := by
  intro κ hκ hκ1
  refine ⟨8 * Real.exp 1, Real.exp 1, by positivity, ?_⟩
  intro x hx N hN
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := le_log_of_exp_le hx
  have hL2 : Real.log x ^ (2:ℝ) = Real.log x ^ 2 := Real.rpow_two _
  rw [hL2]
  have hZdef : Real.exp (Real.log x ^ (1 - κ)) = Rough.Zc x κ := rfl
  rw [hZdef]
  set Z := Rough.Zc x κ with hZ
  have hZe : Real.exp 1 ≤ Z := Real.exp_le_exp.2 (Real.one_le_rpow hL (by linarith))
  have he2 : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hZ27 : (2.7:ℝ) ≤ Z := le_trans he2 hZe
  have hZ0 : 0 < Z := by linarith
  set U : ℝ := x ^ (1 / 5 : ℝ) with hU
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hlogU : Real.log U = (1/5) * Real.log x := by rw [hU, Real.log_rpow hx0]
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  set K := ⌊U⌋₊ with hK
  set S := (Icc 1 K).filter (fun d : ℕ => Nat.Coprime d N) with hS
  have hSsub : S ⊆ Icc 1 K := Finset.filter_subset _ _
  set T1 := ∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ) with hT1
  have hT1le : T1 ≤ Real.exp 1 * (1 + (1/5) * Real.log x) := by rw [← hlogU]; exact hI U hU1
  have hT10 : 0 ≤ T1 := Finset.sum_nonneg (fun m _ => by positivity)
  set H := ∑ l ∈ S, ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l / (l.totient : ℝ) with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun l _ =>
    div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (RZ_nonneg _ _)) (by positivity))
  have hHle : H ≤ Real.log U * T1 := by
    rw [hT1, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun l hl => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun i _ _ => mul_nonneg hlogU0 (by positivity)))
    have hl' := hSsub hl
    simp only [Finset.mem_Icc] at hl'
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl'.1
    have hlU : (l:ℝ) ≤ U := (Nat.le_floor_iff (by linarith)).1 hl'.2
    have hΛ : ArithmeticFunction.vonMangoldt l ≤ Real.log U :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by linarith) hlU)
    have hφ : (0:ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ hφ.le
    calc ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≤ ArithmeticFunction.vonMangoldt l * 1 :=
          mul_le_mul_of_nonneg_left (RZ_le_one _ _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log U := by rw [mul_one]; exact hΛ
  have hLU : Real.log U * T1 ≤ Real.exp 1 * Real.log x ^ 2 := by
    rw [hlogU]
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hL0 : 0 ≤ Real.log x := by linarith
    have hL1 : 0 ≤ Real.log x - 1 := by linarith
    calc 1 / 5 * Real.log x * T1 ≤ 1 / 5 * Real.log x * (Real.exp 1 * (1 + 1 / 5 * Real.log x)) :=
          mul_le_mul_of_nonneg_left hT1le (by linarith)
      _ ≤ Real.exp 1 * Real.log x ^ 2 := by
          nlinarith [mul_nonneg he.le (mul_nonneg hL0 hL1), mul_nonneg he.le hL0]
  -- the decomposition `J = D H + E`
  have hdecomp : (∑ d ∈ S, ∑ l ∈ S, mu d * ArcsMS.RZ Z d * ArithmeticFunction.vonMangoldt l *
        ArcsMS.RZ Z l / ((d * l).totient : ℝ)) =
      Rough.Dsum x κ N * H + ∑ d ∈ S, ∑ l ∈ S, (mu d * ArcsMS.RZ Z d) *
        (ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l) *
          ((1 : ℝ) / ((d * l).totient : ℝ) - 1 / ((d.totient : ℝ) * (l.totient : ℝ))) := by
    have hD : Rough.Dsum x κ N = ∑ d ∈ S, ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) /
        (d.totient : ℝ) := rfl
    rw [hD, hH, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold mu
    ring
  rw [hdecomp]
  set E := ∑ d ∈ S, ∑ l ∈ S, (mu d * ArcsMS.RZ Z d) *
        (ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l) *
          ((1 : ℝ) / ((d * l).totient : ℝ) - 1 / ((d.totient : ℝ) * (l.totient : ℝ))) with hE
  have hEle : |E| ≤ T1 * ∑ l ∈ S, (if ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0 then
        ArithmeticFunction.vonMangoldt l / ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1))
        else 0) := by
    rw [hE]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun d _ => Finset.abs_sum_le_sum_abs _ _)) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun l hl => ?_)
    split_ifs with hb
    · refine le_trans (le_of_eq ?_) (per_l Z K S hSsub l hb)
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [abs_mul (mu d * ArcsMS.RZ Z d * (ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l)),
        abs_mul (mu d * ArcsMS.RZ Z d)]
    · simp only [ne_eq, not_not] at hb
      rw [mul_zero]
      apply le_of_eq
      refine Finset.sum_eq_zero (fun d _ => ?_)
      rw [hb]; simp
  -- the sum over `ℓ`, reindexed by `(p, k)`
  have hFsum : ∑ l ∈ S, (if ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0 then
        ArithmeticFunction.vonMangoldt l / ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1))
        else 0) ≤ Real.log U * (2 / Z) * (4 / Z) := by
    rw [← Finset.sum_filter]
    set P := (Icc 1 K).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)) with hP
    set f : ℕ → ℝ := fun l => ArithmeticFunction.vonMangoldt l /
      ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1)) with hf
    have hf0 : ∀ l, 0 ≤ f l := by
      intro l
      have h1 : (1:ℝ) ≤ l.minFac := by exact_mod_cast Nat.minFac_pos l
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    have himg : S.filter (fun l => ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0) ⊆
        (P ×ˢ Icc 1 K).image (fun q : ℕ × ℕ => q.1 ^ q.2) := by
      intro l hl
      rw [Finset.mem_filter] at hl
      obtain ⟨hlS, hb⟩ := hl
      have hl' := hSsub hlS
      simp only [Finset.mem_Icc] at hl'
      have hΛ : ArithmeticFunction.vonMangoldt l ≠ 0 := left_ne_zero_of_mul hb
      have hRZ : ArcsMS.RZ Z l ≠ 0 := right_ne_zero_of_mul hb
      obtain ⟨p, k, hp, hk, hpk⟩ :=
        (isPrimePow_nat_iff l).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      refine Finset.mem_image.2 ⟨(p, k), ?_, hpk⟩
      have hpl : p ≤ l := by
        rw [← hpk]
        exact Nat.le_self_pow hk.ne' p
      have hkl : k ≤ l := by
        rw [← hpk]
        exact (Nat.lt_pow_self hp.one_lt).le
      have hZp : Z < (p : ℝ) := by
        unfold ArcsMS.RZ at hRZ
        split_ifs at hRZ with hall
        · exact hall p (Nat.mem_primeFactors.2 ⟨hp, by rw [← hpk]; exact dvd_pow_self p hk.ne', by omega⟩)
        · exact absurd rfl hRZ
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.one_lt.le, le_trans hpl hl'.2⟩,
        hp, hZp⟩, Finset.mem_Icc.2 ⟨hk, le_trans hkl hl'.2⟩⟩
    have hM2 : 2 ≤ ⌊Z⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hMZ : Z < (⌊Z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Z
    have hPsub : P ⊆ Icc (⌊Z⌋₊ + 1) K := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 : ⌊Z⌋₊ < p := (Nat.floor_lt hZ0.le).2 hp.2.2
      rw [Finset.mem_Icc]
      exact ⟨h1, hp.1.2⟩
    calc ∑ l ∈ S.filter (fun l => ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0), f l
        ≤ ∑ l ∈ (P ×ˢ Icc 1 K).image (fun q : ℕ × ℕ => q.1 ^ q.2), f l :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => hf0 i)
      _ ≤ ∑ q ∈ P ×ˢ Icc 1 K, f (q.1 ^ q.2) := Finset.sum_image_le_of_nonneg (fun u _ => hf0 u)
      _ = ∑ p ∈ P, ∑ k ∈ Icc 1 K, f (p ^ k) := Finset.sum_product _ _ _
      _ ≤ ∑ p ∈ P, Real.log U * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) := by
          refine Finset.sum_le_sum (fun p hpP => ?_)
          rw [Finset.mem_filter, Finset.mem_Icc] at hpP
          have hpU : (p:ℝ) ≤ U := (Nat.le_floor_iff (by linarith)).1 hpP.1.2
          exact per_p p K hpP.2.1 U hpU
      _ ≤ ∑ p ∈ P, Real.log U * (2 / Z) * (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
          refine Finset.sum_le_sum (fun p hpP => ?_)
          rw [Finset.mem_filter] at hpP
          exact step_b p Z (by linarith) hpP.2.2 _ hlogU0
      _ = Real.log U * (2 / Z) * ∑ p ∈ P, (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
          rw [Finset.mul_sum]
      _ ≤ Real.log U * (2 / Z) * (4 / Z) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlogU0 (by positivity))
          have h3 : 3 ≤ ⌊Z⌋₊ + 1 := by omega
          calc ∑ p ∈ P, (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2)))
              ≤ ∑ p ∈ Icc (⌊Z⌋₊ + 1) K, (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun i hi _ => ?_)
                rw [Finset.mem_Icc] at hi
                have : (3:ℝ) ≤ i := by exact_mod_cast le_trans h3 hi.1
                have h1 : (0:ℝ) < (i:ℝ) - 1 := by linarith
                have h2 : (0:ℝ) < (i:ℝ) - 2 := by linarith
                positivity
            _ ≤ 1 / (((⌊Z⌋₊ + 1 : ℕ) : ℝ) - 2) := tele_le _ K h3
            _ ≤ 4 / Z := by
                push_cast
                have hM : (2:ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hM2
                have hpos : (0:ℝ) < (⌊Z⌋₊ : ℝ) + 1 - 2 := by linarith
                rw [div_le_div_iff₀ hpos hZ0]
                linarith
  -- assembly
  have hD0 : 0 ≤ |Rough.Dsum x κ N| := abs_nonneg _
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc |Rough.Dsum x κ N * H + E| ≤ |Rough.Dsum x κ N| * H + |E| := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_of_nonneg hH0]
    _ ≤ |Rough.Dsum x κ N| * (Real.exp 1 * Real.log x ^ 2) +
          T1 * (Real.log U * (2 / Z) * (4 / Z)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hHle.trans hLU) hD0
        · exact hEle.trans (mul_le_mul_of_nonneg_left hFsum hT10)
    _ = |Rough.Dsum x κ N| * (Real.exp 1 * Real.log x ^ 2) + 8 * (Real.log U * T1) / Z ^ 2 := by
        field_simp
        ring
    _ ≤ |Rough.Dsum x κ N| * (Real.exp 1 * Real.log x ^ 2) +
          8 * (Real.exp 1 * Real.log x ^ 2) / Z ^ 2 := by
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [hLU]
    _ ≤ 8 * Real.exp 1 * Real.log x ^ 2 * |Rough.Dsum x κ N| + 8 * Real.exp 1 * Real.log x ^ 2 / Z ^ 2 := by
        have h7 : 0 ≤ Real.exp 1 * Real.log x ^ 2 * |Rough.Dsum x κ N| := by positivity
        have h8 : 8 * (Real.exp 1 * Real.log x ^ 2) / Z ^ 2 = 8 * Real.exp 1 * Real.log x ^ 2 / Z ^ 2 := by
          ring
        rw [h8]
        nlinarith

end W2D1109
end


-- Fb1109
section
/-!
# Fb1109: a proof of the frozen `Cof2VrB.FbMoment` (Cofactor2)

Route. `‖𝔉(N)‖ ≤ #{a : av a ∣ N}`. For a weight `G φ n = ∏_{p ∣ n} (1 + φ p)` (`φ ≥ 0`), `G` is
submultiplicative, `∑_{h ≤ K} G φ h ≤ K exp (∑_{p ≤ K} φ p / p)` (subset expansion), hence
`∑_{N ≤ Y} ‖𝔉(N)‖ G φ N ≤ Y M ∏_i ∑_{p ∈ P_i} (1 + φ p)/p`. The first moment is `φ p = 3/p` (`M = e^3`);
the second uses `g(N) T_w(N) ≤ G φ_w N / w` with `1 + φ_w p = (1 + 3/p)(1 + w 1_{p > w}/p)` (`M = e^8`).
The band sums are bounded by `5/2 V_i + 5 ≤ 5/2 |v1| + 5` with `V_i ≤ v1` from `VIn`.
-/

namespace Fb1109

open Finset Dirty EngineEnd

/-- `G φ n = ∏_{p ∣ n} (1 + φ p)`. -/
noncomputable def G (φ : ℕ → ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + φ p)

theorem one_le_prod_of (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem G_one_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (n : ℕ) : 1 ≤ G φ n :=
  one_le_prod_of _ _ (fun p _ => by linarith [hφ p])

theorem G_nonneg (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (n : ℕ) : 0 ≤ G φ n :=
  le_trans zero_le_one (G_one_le φ hφ n)

theorem G_mul_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (m n : ℕ) : G φ (m * n) ≤ G φ m * G φ n := by
  unfold G
  have h1 : ∀ p, 1 ≤ 1 + φ p := fun p => by linarith [hφ p]
  have hsub : (m * n).primeFactors ⊆ m.primeFactors ∪ n.primeFactors := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hm0 : m ≠ 0 := fun h => by simp [h] at hp'
    have hn0 : n ≠ 0 := fun h => by simp [h] at hp'
    rw [Nat.primeFactors_mul hm0 hn0] at hp
    exact hp
  have hU0 : 0 ≤ ∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + φ p) :=
    le_trans zero_le_one (one_le_prod_of _ _ (fun p _ => h1 p))
  calc ∏ p ∈ (m * n).primeFactors, (1 + φ p)
      ≤ ∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + φ p) := by
        rw [← Finset.prod_sdiff hsub]
        have h0 : 0 ≤ ∏ p ∈ (m * n).primeFactors, (1 + φ p) :=
          le_trans zero_le_one (one_le_prod_of _ _ (fun p _ => h1 p))
        exact le_mul_of_one_le_left h0 (one_le_prod_of _ _ (fun p _ => h1 p))
    _ ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + φ p)) *
          ∏ p ∈ m.primeFactors ∩ n.primeFactors, (1 + φ p) :=
        le_mul_of_one_le_right hU0 (one_le_prod_of _ _ (fun p _ => h1 p))
    _ = (∏ p ∈ m.primeFactors, (1 + φ p)) * ∏ p ∈ n.primeFactors, (1 + φ p) :=
        Finset.prod_union_inter

theorem G_prod_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    G φ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, G φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc G φ (f a * ∏ i ∈ s, f i) ≤ G φ (f a) * G φ (∏ i ∈ s, f i) := G_mul_le φ hφ _ _
      _ ≤ G φ (f a) * ∏ i ∈ s, G φ (f i) := mul_le_mul_of_nonneg_left ih (G_nonneg φ hφ _)

theorem G_prime (φ : ℕ → ℝ) (p : ℕ) (hp : p.Prime) : G φ p = 1 + φ p := by
  unfold G
  rw [Nat.Prime.primeFactors hp, Finset.prod_singleton]

/-- Subset expansion of `G φ n`, dominated by the subsets of the primes `≤ K` whose product divides `n`. -/
theorem expand_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (K n : ℕ) (hn : n ∈ Icc 1 K) :
    G φ n ≤ ∑ T ∈ ((Icc 1 K).filter Nat.Prime).powerset,
        (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, φ p else 0) := by
  unfold G
  rw [Finset.prod_one_add]
  have hsub : n.primeFactors ⊆ (Icc 1 K).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_Icc] at hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_lt.le, le_trans (Nat.le_of_mem_primeFactors hp) hn.2⟩, hpp⟩
  have hF : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, φ p := fun T => Finset.prod_nonneg (fun p _ => hφ p)
  calc ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, φ p
      = ∑ T ∈ n.primeFactors.powerset, (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, φ p else 0) := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hT' := Finset.mem_powerset.mp hT
        have hdvd : (∏ p ∈ T, p) ∣ n := by
          refine Finset.prod_primes_dvd n (fun a ha => ?_) (fun a ha => ?_)
          · exact (Nat.prime_of_mem_primeFactors (hT' ha)).prime
          · exact Nat.dvd_of_mem_primeFactors (hT' ha)
        simp only [hdvd, ↓reduceIte]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hsub) (fun T _ _ => ?_)
        split_ifs
        · exact hF T
        · exact le_refl 0

theorem sum_ite_dvd (d K : ℕ) (c : ℝ) :
    ∑ h ∈ Icc 1 K, (if d ∣ h then c else 0) = ((K / d : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hI : Icc 1 K = Ioc 0 K := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div K d]

/-- The mean of `G φ`: `∑_{h ≤ K} G φ h ≤ K exp (∑_{p ≤ K} φ p / p)`. -/
theorem mean_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (K : ℕ) :
    ∑ h ∈ Icc 1 K, G φ h ≤ (K : ℝ) * Real.exp (∑ p ∈ (Icc 1 K).filter Nat.Prime, φ p / (p : ℝ)) := by
  set P := (Icc 1 K).filter Nat.Prime with hP
  have hPp : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) := fun p hp => by
    have := (Finset.mem_filter.mp hp).2.pos; exact_mod_cast this
  have hF : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, φ p := fun T => Finset.prod_nonneg (fun p _ => hφ p)
  calc ∑ h ∈ Icc 1 K, G φ h
      ≤ ∑ h ∈ Icc 1 K, ∑ T ∈ P.powerset, (if (∏ p ∈ T, p) ∣ h then ∏ p ∈ T, φ p else 0) :=
        Finset.sum_le_sum (fun h hh => expand_le φ hφ K h hh)
    _ = ∑ T ∈ P.powerset, ∑ h ∈ Icc 1 K, (if (∏ p ∈ T, p) ∣ h then ∏ p ∈ T, φ p else 0) :=
        Finset.sum_comm
    _ = ∑ T ∈ P.powerset, ((K / ∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, φ p := by
        refine Finset.sum_congr rfl (fun T _ => sum_ite_dvd _ K _)
    _ ≤ ∑ T ∈ P.powerset, (K : ℝ) * ∏ p ∈ T, (φ p / (p : ℝ)) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        have h1 : ((K / ∏ p ∈ T, p : ℕ) : ℝ) ≤ (K : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := Nat.cast_div_le
        have h2 : ∏ p ∈ T, (φ p / (p : ℝ)) = (∏ p ∈ T, φ p) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
          rw [Finset.prod_div_distrib, Nat.cast_prod]
        rw [h2]
        calc ((K / ∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, φ p
            ≤ (K : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, φ p := mul_le_mul_of_nonneg_right h1 (hF T)
          _ = _ := by ring
    _ = (K : ℝ) * ∏ p ∈ P, (1 + φ p / (p : ℝ)) := by
        rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ (K : ℝ) * Real.exp (∑ p ∈ P, φ p / (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have := hφ p; have := hPp p hp; positivity
        · have := Real.add_one_le_exp (φ p / (p : ℝ)); linarith

theorem tele (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), ih h0]
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [show (m : ℝ) + 1 - 1 = m by ring]
      field_simp
      ring

theorem tele_le (K : ℕ) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; simp
  · rw [tele K h0]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

theorem tele_from (m : ℕ) (hm : 1 ≤ m) (K : ℕ) :
    ∑ k ∈ Icc (m + 1) K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (m : ℝ) := by
  rcases le_or_gt m K with hmK | hmK
  · have key : ∀ K, m ≤ K →
        ∑ k ∈ Icc (m + 1) K, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (m : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => rw [Finset.Icc_eq_empty (by omega)]; simp
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (n : ℝ) + 1 - 1 = n by ring]
        field_simp
        ring
    rw [key K hmK]
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

theorem inv_sq_le (k : ℕ) (hk : 2 ≤ k) : (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (k : ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem sq_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        Finset.sum_le_sum (fun p hp => inv_sq_le p (hS p hp))
    _ ≤ ∑ k ∈ Icc 2 (S.sup id), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun k hk _ => ?_)
        · simp only [Finset.mem_Icc]
          exact ⟨hS p hp, Finset.le_sup (f := id) hp⟩
        · simp only [Finset.mem_Icc] at hk
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have : (0 : ℝ) < (k : ℝ) := by linarith
          positivity
    _ ≤ 1 := tele_le _

theorem sq_tail_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) (w : ℝ) (hw : 2 ≤ w) :
    ∑ p ∈ S.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / w := by
  set m := ⌊w⌋₊ with hm
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hw)
  have hmw : w < (m : ℝ) + 1 := Nat.lt_floor_add_one w
  calc ∑ p ∈ S.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ S.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        Finset.sum_le_sum (fun p hp => inv_sq_le p (hS p (Finset.mem_filter.mp hp).1))
    _ ≤ ∑ k ∈ Icc (m + 1) (S.sup id), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun k hk _ => ?_)
        · have hp' := Finset.mem_filter.mp hp
          simp only [Finset.mem_Icc]
          refine ⟨?_, Finset.le_sup (f := id) hp'.1⟩
          have : m < p := (Nat.floor_lt (by linarith)).mpr hp'.2
          omega
        · simp only [Finset.mem_Icc] at hk
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have : (0 : ℝ) < (k : ℝ) := by linarith
          positivity
    _ ≤ 1 / (m : ℝ) := tele_from m (by omega) _
    _ ≤ 2 / w := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        rw [div_le_div_iff₀ hm0 (by linarith)]
        linarith

theorem one_add_sum_le_prod (x : ℕ → ℝ) : ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ x i) →
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hx
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem norm_Fb_le (X : Data) (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1) (N : ℕ) :
    ‖TypeI.Fb X (sig ξ) γ N‖ ≤
      ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, (if TypeI.av a ∣ N then (1 : ℝ) else 0) := by
  unfold TypeI.Fb
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun a _ => ?_))
  split_ifs with h
  · rw [norm_mul]
    have h1 : ‖sig ξ (TypeI.av a)‖ ≤ 1 := by
      unfold sig
      rw [norm_prod]
      calc ∏ p ∈ (TypeI.av a).primeFactors, ‖ξ p‖ ≤ ∏ p ∈ (TypeI.av a).primeFactors, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)
        _ = 1 := Finset.prod_const_one
    have h2 := hγ (N / TypeI.av a)
    calc ‖sig ξ (TypeI.av a)‖ * ‖γ (N / TypeI.av a)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  · simp

theorem sum_mult_le (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (M : ℝ)
    (hM : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φ h ≤ (K : ℝ) * M) (A K : ℕ) (hA : 0 < A) :
    ∑ N ∈ Icc 1 K, (if A ∣ N then G φ N else 0) ≤ G φ A * ((K / A : ℕ) : ℝ) * M := by
  rw [← Finset.sum_filter]
  have hsub : (Icc 1 K).filter (fun n => A ∣ n) ⊆ (Icc 1 (K / A)).image (fun m => A * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    simp only [Finset.mem_Icc]
    refine ⟨hk, ?_⟩
    rw [Nat.le_div_iff_mul_le hA, Nat.mul_comm]
    exact h2
  calc ∑ n ∈ (Icc 1 K).filter (fun n => A ∣ n), G φ n
      ≤ ∑ n ∈ (Icc 1 (K / A)).image (fun m => A * m), G φ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => G_nonneg φ hφ i)
    _ = ∑ m ∈ Icc 1 (K / A), G φ (A * m) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hA hab
    _ ≤ ∑ m ∈ Icc 1 (K / A), G φ A * G φ m :=
        Finset.sum_le_sum (fun m _ => G_mul_le φ hφ A m)
    _ = G φ A * ∑ m ∈ Icc 1 (K / A), G φ m := by rw [Finset.mul_sum]
    _ ≤ G φ A * (((K / A : ℕ) : ℝ) * M) := mul_le_mul_of_nonneg_left (hM _) (G_nonneg φ hφ A)
    _ = G φ A * ((K / A : ℕ) : ℝ) * M := by ring

/-- The weighted first moment of `𝔉` against `G φ`. -/
theorem moment_le (X : Data) (ξ γ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1)
    (φ : ℕ → ℝ) (hφ : ∀ p, 0 ≤ φ p) (M : ℝ) (hM : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φ h ≤ (K : ℝ) * M)
    (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * G φ N ≤
      Y * M * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) := by
  set K := ⌊Y⌋₊ with hK
  have hM0 : 0 ≤ M := by
    have h := hM 1
    have hG1 : G φ 1 = 1 := by simp [G]
    simp only [Finset.Icc_self, Finset.sum_singleton, hG1, Nat.cast_one, one_mul] at h
    linarith
  have hKY : (K : ℝ) ≤ Y := Nat.floor_le hY
  have hA : ∀ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, 0 < TypeI.av a := by
    intro a
    unfold TypeI.av
    exact Finset.prod_pos (fun i _ => (Finset.mem_filter.mp (a i).2).2.pos)
  calc ∑ N ∈ Icc 1 K, ‖TypeI.Fb X (sig ξ) γ N‖ * G φ N
      ≤ ∑ N ∈ Icc 1 K, (∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
            (if TypeI.av a ∣ N then (1 : ℝ) else 0)) * G φ N :=
        Finset.sum_le_sum (fun N _ =>
          mul_le_mul_of_nonneg_right (norm_Fb_le X ξ γ hξ hγ N) (G_nonneg φ hφ N))
    _ = ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, ∑ N ∈ Icc 1 K,
            (if TypeI.av a ∣ N then G φ N else 0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun N _ => ?_))
        split_ifs <;> simp
    _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
          G φ (TypeI.av a) * (Y / (TypeI.av a : ℝ)) * M := by
        refine Finset.sum_le_sum (fun a _ => le_trans (sum_mult_le φ hφ M hM _ K (hA a)) ?_)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G_nonneg φ hφ _)) hM0
        have hA' : (0 : ℝ) < (TypeI.av a : ℝ) := by exact_mod_cast hA a
        calc ((K / TypeI.av a : ℕ) : ℝ) ≤ (K : ℝ) / (TypeI.av a : ℝ) := Nat.cast_div_le
          _ ≤ Y / (TypeI.av a : ℝ) := div_le_div_of_nonneg_right hKY hA'.le
    _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
          Y * M * ∏ i, (1 + φ (a i).1) / ((a i).1 : ℝ) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hG := G_prod_le φ hφ (Finset.univ : Finset (Fin X.K)) (fun i => (a i).1)
        have hpr : ∀ i, G φ (a i).1 = 1 + φ (a i).1 :=
          fun i => G_prime φ _ (Finset.mem_filter.mp (a i).2).2
        have hav : (TypeI.av a : ℝ) = ∏ i, ((a i).1 : ℝ) := by
          rw [TypeI.av, Nat.cast_prod]
        have hA' : (0 : ℝ) < (TypeI.av a : ℝ) := by exact_mod_cast hA a
        rw [Finset.prod_div_distrib, ← hav]
        have hG' : G φ (TypeI.av a) ≤ ∏ i, (1 + φ (a i).1) := by
          calc G φ (TypeI.av a) ≤ ∏ i, G φ (a i).1 := hG
            _ = ∏ i, (1 + φ (a i).1) := Finset.prod_congr rfl (fun i _ => hpr i)
        calc G φ (TypeI.av a) * (Y / (TypeI.av a : ℝ)) * M
            = Y * M * (G φ (TypeI.av a) / (TypeI.av a : ℝ)) := by ring
          _ ≤ Y * M * ((∏ i, (1 + φ (a i).1)) / (TypeI.av a : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hY hM0)
            exact div_le_div_of_nonneg_right hG' hA'.le
    _ = Y * M * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        have hc : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) =
            ∑ p : {p : ℕ // p ∈ P X i}, (1 + φ p.1) / (p.1 : ℝ) :=
          fun i => (Finset.sum_coe_sort (P X i) (fun p => (1 + φ p) / (p : ℝ))).symm
        simp_rw [hc]
        rw [Fintype.prod_sum]

/-- The frozen `Cof2VrB.FbMoment`. -/
theorem fbMoment : Cof2VrB.FbMoment := by
  intro hV c θ K0 hc Cflat hCflat
  obtain ⟨v0, v1, W0, hv0, hV'⟩ := hV c hc
  set B : ℝ := 5 / 2 * |v1| + 5 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨Real.exp 8 * B ^ K0, Real.exp (Real.exp (|W0| / Cflat)),
    mul_nonneg (Real.exp_pos 8).le (pow_nonneg hB0 K0), ?_⟩
  intro x hx X hXK ξ γ hBand hξ hγ Y w hY hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hBand
  have hY0 : 0 ≤ Y := by linarith
  have hw0 : 0 < w := by linarith
  -- (VIn) band masses
  have hVb : ∀ i : Fin X.K, Vb X i ≤ v1 := by
    intro i
    have hlx : Real.exp (|W0| / Cflat) ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have hllx : |W0| / Cflat ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos _) hlx
      rwa [Real.log_exp] at this
    have hW : W0 ≤ X.w i := by
      have h1 : |W0| ≤ Cflat * Real.log (Real.log x) := by
        rw [div_le_iff₀ hCflat] at hllx
        linarith [mul_comm Cflat (Real.log (Real.log x))]
      linarith [le_abs_self W0, hb3 i]
    exact (hV' X i (hb1 i) hW).2
  have hPp : ∀ i : Fin X.K, ∀ p ∈ P X i, 2 ≤ p := fun i p hp => (Finset.mem_filter.mp hp).2.two_le
  -- the first weight
  set φg : ℕ → ℝ := fun p => 3 / (p : ℝ) with hφg
  have hφg0 : ∀ p, 0 ≤ φg p := fun p => by simp only [hφg]; positivity
  have hMg : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φg h ≤ (K : ℝ) * Real.exp 3 := by
    intro K
    refine le_trans (mean_le φg hφg0 K) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
    refine Real.exp_le_exp.mpr ?_
    calc ∑ p ∈ (Icc 1 K).filter Nat.Prime, φg p / (p : ℝ)
        = ∑ p ∈ (Icc 1 K).filter Nat.Prime, 3 * (1 / ((p : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          simp only [hφg]; ring
      _ = 3 * ∑ p ∈ (Icc 1 K).filter Nat.Prime, (1 / ((p : ℝ) ^ 2)) := by rw [Finset.mul_sum]
      _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left
          (sq_sum_le _ (fun p hp => (Finset.mem_filter.mp hp).2.two_le)) (by norm_num)
      _ = 3 := by ring
  have hbandg : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φg p) / (p : ℝ) ≤ B := by
    intro i
    calc ∑ p ∈ P X i, (1 + φg p) / (p : ℝ) ≤ ∑ p ∈ P X i, 5 / 2 * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPp i p hp
          have h3 : 3 / (p : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
          simp only [hφg]
          rw [div_eq_mul_one_div (1 + 3 / (p : ℝ))]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 / 2 * ∑ p ∈ P X i, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 5 / 2 * |v1| := mul_le_mul_of_nonneg_left (le_trans (hVb i) (le_abs_self v1)) (by norm_num)
      _ ≤ B := by rw [hB]; linarith
  -- the second weight
  set u : ℕ → ℝ := fun p => if w < (p : ℝ) then 1 / (p : ℝ) else 0 with hu
  have hu0 : ∀ p, 0 ≤ u p := fun p => by simp only [hu]; split_ifs <;> positivity
  set φw : ℕ → ℝ := fun p => (1 + 3 / (p : ℝ)) * (1 + w * u p) - 1 with hφw
  have hφw0 : ∀ p, 0 ≤ φw p := by
    intro p
    simp only [hφw]
    have h1 : (1 : ℝ) ≤ 1 + 3 / (p : ℝ) := by
      have : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith
    have h2 : (1 : ℝ) ≤ 1 + w * u p := by
      have := mul_nonneg hw0.le (hu0 p)
      linarith
    nlinarith
  have hterm : ∀ p : ℕ, 2 ≤ p → φw p / (p : ℝ) ≤
      3 * (1 / (p : ℝ) ^ 2) + 5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpne : (p : ℝ) ≠ 0 := hp0.ne'
    have h3 : 3 / (p : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    simp only [hφw, hu]
    split_ifs with hwp
    · have e : ((1 + 3 / (p : ℝ)) * (1 + w * (1 / (p : ℝ))) - 1) / (p : ℝ) =
          3 * (1 / (p : ℝ) ^ 2) + (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) := by
        field_simp
        ring
      rw [e]
      have : (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) ≤ 5 / 2 * w * (1 / (p : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
      linarith
    · have e : ((1 + 3 / (p : ℝ)) * (1 + w * 0) - 1) / (p : ℝ) = 3 * (1 / (p : ℝ) ^ 2) := by
        field_simp
        ring
      rw [e]
      simp
  have hMw : ∀ K : ℕ, ∑ h ∈ Icc 1 K, G φw h ≤ (K : ℝ) * Real.exp 8 := by
    intro K
    refine le_trans (mean_le φw hφw0 K) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
    refine Real.exp_le_exp.mpr ?_
    have hS2 : ∀ p ∈ (Icc 1 K).filter Nat.Prime, 2 ≤ p :=
      fun p hp => (Finset.mem_filter.mp hp).2.two_le
    calc ∑ p ∈ (Icc 1 K).filter Nat.Prime, φw p / (p : ℝ)
        ≤ ∑ p ∈ (Icc 1 K).filter Nat.Prime, (3 * (1 / (p : ℝ) ^ 2) +
            5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum (fun p hp => hterm p (hS2 p hp))
      _ = 3 * ∑ p ∈ (Icc 1 K).filter Nat.Prime, 1 / (p : ℝ) ^ 2 +
            5 / 2 * w * ∑ p ∈ ((Icc 1 K).filter Nat.Prime).filter (fun p : ℕ => w < (p : ℝ)),
              1 / (p : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_filter (fun p : ℕ => w < (p : ℝ))]
      _ ≤ 3 * 1 + 5 / 2 * w * (2 / w) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sq_sum_le _ hS2) (by norm_num)) ?_
          exact mul_le_mul_of_nonneg_left (sq_tail_le _ hS2 w hw) (by linarith)
      _ = 8 := by
          have hwne : w ≠ 0 := hw0.ne'
          field_simp
          ring
  have hbandw : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φw p) / (p : ℝ) ≤ B := by
    intro i
    have hterm2 : ∀ p ∈ P X i, (1 + φw p) / (p : ℝ) ≤
        5 / 2 * (1 / (p : ℝ)) + 5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
      intro p hp
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPp i p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hpne : (p : ℝ) ≠ 0 := hp0.ne'
      have h3 : 3 / (p : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
      have h4 : (1 + 3 / (p : ℝ)) * (1 / (p : ℝ)) ≤ 5 / 2 * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      simp only [hφw, hu]
      split_ifs with hwp
      · have e : (1 + ((1 + 3 / (p : ℝ)) * (1 + w * (1 / (p : ℝ))) - 1)) / (p : ℝ) =
            (1 + 3 / (p : ℝ)) * (1 / (p : ℝ)) + (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) := by
          field_simp
          ring
        rw [e]
        have h5 : (1 + 3 / (p : ℝ)) * w * (1 / (p : ℝ) ^ 2) ≤ 5 / 2 * w * (1 / (p : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
        linarith
      · have e : (1 + ((1 + 3 / (p : ℝ)) * (1 + w * 0) - 1)) / (p : ℝ) =
            (1 + 3 / (p : ℝ)) * (1 / (p : ℝ)) := by
          field_simp
          ring
        rw [e]
        simp only [mul_zero, add_zero]
        exact h4
    calc ∑ p ∈ P X i, (1 + φw p) / (p : ℝ)
        ≤ ∑ p ∈ P X i, (5 / 2 * (1 / (p : ℝ)) +
            5 / 2 * w * (if w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum hterm2
      _ = 5 / 2 * ∑ p ∈ P X i, (1 : ℝ) / (p : ℝ) +
            5 / 2 * w * ∑ p ∈ (P X i).filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_filter (fun p : ℕ => w < (p : ℝ))]
      _ ≤ 5 / 2 * |v1| + 5 / 2 * w * (2 / w) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (hVb i) (le_abs_self v1))
            (by norm_num)) ?_
          exact mul_le_mul_of_nonneg_left (sq_tail_le (P X i) (hPp i) w hw) (by linarith)
      _ = B := by
          have hwne : w ≠ 0 := hw0.ne'
          rw [hB]
          field_simp
  -- products over the bands
  have hprod : ∀ φ : ℕ → ℝ, (∀ p, 0 ≤ φ p) → (∀ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) ≤ B) →
      ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) ≤ B ^ K0 := by
    intro φ hφ hb
    calc ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φ p) / (p : ℝ) ≤ ∏ _i : Fin X.K, B :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun p hp => by
            have := hφ p; positivity)) (fun i _ => hb i)
      _ = B ^ K0 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hXK]
  have hB1 := hprod φg hφg0 hbandg
  have hB2 := hprod φw hφw0 hbandw
  have hBK : 0 ≤ B ^ K0 := pow_nonneg hB0 K0
  constructor
  · calc ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)))
        = ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * G φg N := rfl
      _ ≤ Y * Real.exp 3 * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φg p) / (p : ℝ) :=
          moment_le X ξ γ hξ hγ φg hφg0 _ hMg Y hY0
      _ ≤ Y * Real.exp 3 * B ^ K0 :=
          mul_le_mul_of_nonneg_left hB1 (mul_nonneg hY0 (Real.exp_pos 3).le)
      _ = (B ^ K0 * Y) * Real.exp 3 := by ring
      _ ≤ (B ^ K0 * Y) * Real.exp 8 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (mul_nonneg hBK hY0)
      _ = Real.exp 8 * B ^ K0 * Y := by ring
  · have hpt : ∀ N : ℕ, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤
        (1 / w) * (‖TypeI.Fb X (sig ξ) γ N‖ * G φw N) := by
      intro N
      have hT : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) =
          ∑ p ∈ N.primeFactors, u p := by
        simp only [hu, Finset.sum_filter]
      have hGw : G φw N = (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
          ∏ p ∈ N.primeFactors, (1 + w * u p) := by
        unfold G
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        simp only [hφw]
        ring
      have hpr := one_add_sum_le_prod (fun p => w * u p) N.primeFactors
        (fun p _ => mul_nonneg hw0.le (hu0 p))
      have hg1 : 0 ≤ ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have key : w * ∑ p ∈ N.primeFactors, u p ≤ ∏ p ∈ N.primeFactors, (1 + w * u p) := by
        rw [Finset.mul_sum]
        linarith
      have hF := norm_nonneg (TypeI.Fb X (sig ξ) γ N)
      rw [hT, hGw]
      have e : (1 / w) * (‖TypeI.Fb X (sig ξ) γ N‖ * ((∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
          ∏ p ∈ N.primeFactors, (1 + w * u p))) =
          ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
            ((∏ p ∈ N.primeFactors, (1 + w * u p)) / w) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hF hg1)
      rw [le_div_iff₀ hw0]
      linarith [key, mul_comm (∑ p ∈ N.primeFactors, u p) w]
    calc ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
          (∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))
        ≤ ∑ N ∈ Icc 1 ⌊Y⌋₊, (1 / w) * (‖TypeI.Fb X (sig ξ) γ N‖ * G φw N) :=
          Finset.sum_le_sum (fun N _ => hpt N)
      _ = (1 / w) * ∑ N ∈ Icc 1 ⌊Y⌋₊, ‖TypeI.Fb X (sig ξ) γ N‖ * G φw N := by rw [Finset.mul_sum]
      _ ≤ (1 / w) * (Y * Real.exp 8 * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 + φw p) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (moment_le X ξ γ hξ hγ φw hφw0 _ hMw Y hY0)
            (one_div_pos.mpr hw0).le
      _ ≤ (1 / w) * (Y * Real.exp 8 * B ^ K0) := by
          refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hw0).le
          exact mul_le_mul_of_nonneg_left hB2 (mul_nonneg hY0 (Real.exp_pos 8).le)
      _ = Real.exp 8 * B ^ K0 * Y / w := by ring

end Fb1109
end


-- End1109
section
/-!
# End1109: an end-to-end LOCAL check that the local proofs of the VrMain split compose

Not for the gate (the gate takes each piece separately with `--uses`). This file only checks that every
piece of the split n128 of `Cof2Plan.VrMain` (n52) now has a local proof and that they fit together with no
hypothesis left: leaves (this issue, VrFactor/EulerEP), the four top pieces (VrSum, the component pieces) and the root `Cof2VrRoot.vrMain`.
-/

namespace End1109

theorem vrMain_local : Cof2Plan.VrMain :=
  Cof2VrRoot.vrMain
    (VrSum1105.vrSum Fb1109.fbMoment Cond1109.condCount)
    (VrF1106.vrW1aPt VrFactor1105.vrFactor (SmL1109.smoothL1 Inv1109.invTotient))
    (VrF1106.vrW2Pt VrFactor1105.vrFactor (SmL1109.smoothL1 Inv1109.invTotient)
      (W2D1109.w2Defect Inv1109.invTotient))
    (VrF1106.vrW1modPt VrFactor1105.vrFactor (CZ1109.czPoly Inv1109.invTotient)
      (ST1109.smoothTail (CZ1109.czPoly Inv1109.invTotient)) EulerMain1105.eulerEP)

end End1109
end

namespace AuditC2
theorem n59 : MertensV3.CorePins := MertensV3.corePins
theorem n63 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n59
theorem n65 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n59
theorem n68 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n65
theorem n69 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n65
theorem n61 : MertensV3.First := MertensV3.first_of n63 n68 n69
theorem n55 : Band.VsumPins := Band.vsumPins
theorem n70 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n59 n55
theorem n54 : Cof2Plan.PrimeBounds := Cof2PrimeBounds1086.primeBounds n61 n70
theorem n49 : Cof2Plan.T12TypeI := Cof2T12N49P1100.t12typeI n54
theorem n52 : Cof2Plan.VrMain := End1109.vrMain_local

theorem cofactor2 (he : EngineAsm.EngineBody) (hi : TypeI.TypeIBody) (ha : TypeI.ApBody)
    (hr : Rough.RoughABody) : Cof2.Cof2Body :=
  AuditNoShiu.rootNoShiu n37 n58 n62 n60 n47 n49 n52 he hi ha hr AuditEngineFinal.vin

#print axioms n49
#print axioms n52
#print axioms cofactor2
end AuditC2
