module

public import Mathlib

@[expose] public section

namespace MobiusDeterminant

/-- Mean absolute size of the truncated Möbius divisor coefficient on a positive interval. -/
theorem alpha_L1 (T D : ℕ) (hD : 1 ≤ D) :
    (∑ m ∈ Finset.Icc 1 T, |∑ d ∈ m.divisors.filter (fun d => d ≤ D),
        (ArithmeticFunction.moebius d : ℝ)|) ≤ 3*(T : ℝ)*(D : ℝ)^(7/8 : ℝ) := by
  classical
  let I := Finset.Icc 1 T
  let J := Finset.Icc 1 D
  have hPoint (m : ℕ) (hm : m ∈ I) :
      |∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)| ≤
      ∑ d ∈ J, if d ∣ m then (1 : ℝ) else 0 := by
    have hmpos := (Finset.mem_Icc.mp hm).1
    have hs : m.divisors.filter (fun d => d ≤ D) = J.filter (fun d => d ∣ m) := by
      ext d
      simp only [J, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hle⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hmpos, hle⟩, hd⟩
      · rintro ⟨⟨_, hle⟩, hd⟩
        exact ⟨⟨hd, by omega⟩, hle⟩
    rw [hs, ← Finset.sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hCount (d : ℕ) (hd : d ∈ J) :
      (∑ m ∈ I, if d ∣ m then (1 : ℝ) else 0) ≤ (T : ℝ)*(d : ℝ)⁻¹ := by
    have hdpos := (Finset.mem_Icc.mp hd).1
    have hs : I.filter (fun m => d ∣ m) = (Finset.range (T+1)).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
      ext m
      simp only [I,Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, hs, Nat.card_multiples']
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast hdpos)).mpr
    exact_mod_cast Nat.div_mul_le_self T d
  have hOne : 1 ≤ (D : ℝ)^(7/8 : ℝ) := Real.one_le_rpow (by exact_mod_cast hD) (by norm_num)
  have hH : (∑ d ∈ J, (d : ℝ)⁻¹) ≤ 3 * (D : ℝ)^(7/8 : ℝ) := by
    have hh := harmonic_le_one_add_log D
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    exact hh.trans (by linarith [Real.log_le_rpow_div (Nat.cast_nonneg D) (show (0:ℝ)<7/8 by norm_num)])
  calc
    _ ≤ ∑ m ∈ I, ∑ d ∈ J, if d ∣ m then (1 : ℝ) else 0 := Finset.sum_le_sum hPoint
    _ = _ := Finset.sum_comm
    _ ≤ ∑ d ∈ J, (T : ℝ)*(d : ℝ)⁻¹ := Finset.sum_le_sum hCount
    _ = (T : ℝ)*∑ d ∈ J, (d : ℝ)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (T : ℝ)*(3*(D : ℝ)^(7/8 : ℝ)) := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg T)
    _ = _ := by ring

end MobiusDeterminant
