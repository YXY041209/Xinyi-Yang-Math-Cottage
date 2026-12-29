module

public import Determinant.ModeTotals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Finset

namespace MobiusDeterminant

/-- Sum the completed fixed-modulus costs over the balanced row window. -/
theorem total_row_cost {U : ℝ} (hU : 1 ≤ U) :
    (∑ r ∈ Icc 1 ⌊U⌋₊, (r.divisors.card : ℝ)*Real.sqrt r*(1+Real.log r)) ≤
      U * Real.sqrt U * (1+Real.log U)^2 := by
  let T := ⌊U⌋₊
  have hU0 : 0 ≤ U := by linarith
  have hT : 1 ≤ T := Nat.le_floor (by simpa using hU)
  have hTU : (T : ℝ) ≤ U := Nat.floor_le hU0
  have hlog : 0 ≤ Real.log U := Real.log_nonneg hU
  have hsum : (∑ r ∈ Icc 1 T, (r.divisors.card : ℝ)) ≤ U*(1+Real.log U) := by
    apply (sum_tau_le_log T).trans
    have hlogT := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT)
    gcongr
  calc
    _ ≤ ∑ r ∈ Icc 1 T, (r.divisors.card : ℝ) * (Real.sqrt U*(1+Real.log U)) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hr1,hrT⟩ := mem_Icc.mp hr
      have hpos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hrU : (r : ℝ) ≤ U := (Nat.cast_le.mpr hrT).trans hTU
      have hl := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr1)
      rw [mul_assoc]
      gcongr
    _ = (∑ r ∈ Icc 1 T, (r.divisors.card : ℝ))*(Real.sqrt U*(1+Real.log U)) := (sum_mul ..).symm
    _ ≤ (U*(1+Real.log U))*(Real.sqrt U*(1+Real.log U)) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

/-- Polynomial absorption of the logarithms from the modulus and divisor averages. -/
theorem small_cutoff_cost {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ}, 1 ≤ N → 1 ≤ D → (D : ℝ) ≤ (N : ℝ)^(4*ε) →
      let U := Real.sqrt (N : ℝ)
      U * Real.sqrt U * (1+Real.log U)^2 * D ≤ C*(N : ℝ)^(3/4+ε)*(D : ℝ)^(7/8 : ℝ) := by
  let s := ε/4
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨(1+1/s)^2, by positivity, ?_⟩
  intro N D hN hD hcut U
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hU : 1 ≤ U := Real.one_le_sqrt.mpr hN1
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hUN : U ≤ (N : ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hlog : 1 + Real.log U ≤ (1+1/s)*(N : ℝ)^s := by
    have hlg := Real.log_le_log (by linarith : 0 < U) hUN
    have H := Real.log_le_rpow_div (Nat.cast_nonneg N) hs
    have Hone := Real.one_le_rpow hN1 hs.le
    linarith [show ((N:ℝ)^s)/s = (1/s)*(N:ℝ)^s by ring]
  have hlog2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hU] : 0 ≤ 1 + Real.log U) hlog 2
  have hbase : U * Real.sqrt U = (N : ℝ)^(3/4 : ℝ) := by
    simp only [U,Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N), ← Real.rpow_add (by positivity : 0 < (N:ℝ))]
    norm_num
  have hDpow : (D : ℝ)^(1/8 : ℝ) ≤ (N : ℝ)^(ε/2) := by
    have H := Real.rpow_le_rpow (Nat.cast_nonneg D) hcut (by norm_num : 0 ≤ (1/8 : ℝ))
    rwa [← Real.rpow_mul (Nat.cast_nonneg N),show 4*ε*(1/8) = ε/2 by ring] at H
  have hdprod : (D : ℝ) = (D : ℝ)^(7/8 : ℝ)*(D : ℝ)^(1/8 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [hbase]
  calc
    _ ≤ (N : ℝ)^(3/4 : ℝ) * ((1+1/s)*(N : ℝ)^s)^2 * ((D : ℝ)^(7/8 : ℝ)*(N : ℝ)^(ε/2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
      · exact hdprod.le.trans (mul_le_mul_of_nonneg_left hDpow (by positivity))
      · positivity
      · positivity
    _ = _ := by
      rw [mul_pow, pow_two ((N : ℝ)^s), ← Real.rpow_add (by positivity : 0 < (N : ℝ)), ← two_mul s]
      have hjoin : (N : ℝ)^(3/4 : ℝ) * (N : ℝ)^(2*s) * (N : ℝ)^(ε/2) = (N : ℝ)^(3/4+ε) := by
        rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
        congr 1; dsimp [s]; ring
      rw [← hjoin]
      ring

end MobiusDeterminant
