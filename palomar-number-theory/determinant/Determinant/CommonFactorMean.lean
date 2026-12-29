module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace MobiusDeterminant

/-- Average common-factor loss in completion on a varying modulus. -/
theorem gcd_sum_le_divisor_count (Y T : ℕ) (hY : 0 < Y) :
    (∑ m ∈ Finset.Icc 1 T, Y.gcd m) ≤ T * Y.divisors.card := by
  classical
  have hb (m : ℕ) : Y.gcd m ≤ ∑ d ∈ Y.divisors, if d ∣ m then d else 0 := by
    have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left Y m, hY.ne'⟩
    have h := Finset.single_le_sum (s := Y.divisors) (f := fun d => if d ∣ m then d else 0)
      (fun i _ => Nat.zero_le _) hmem
    simpa [Nat.gcd_dvd_right] using h
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 T, ∑ d ∈ Y.divisors, if d ∣ m then d else 0 :=
      Finset.sum_le_sum fun m _ => hb m
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _d ∈ Y.divisors, T := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hs : (Finset.Icc 1 T).filter (fun m => d ∣ m) =
          (Finset.range (T+1)).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
        ext m
        simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
        omega
      rw [← Finset.sum_filter,Finset.sum_const,hs,Nat.card_multiples',nsmul_eq_mul]
      exact Nat.div_mul_le_self _ _
    _ = _ := by simp [Nat.mul_comm]

end MobiusDeterminant
