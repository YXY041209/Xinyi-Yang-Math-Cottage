module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace MobiusDeterminant

def dyadicDivisors (A D : ℕ) := (Ico A (2*A)).filter (fun d => d ≤ D)

theorem sum_dyadic_divisors {G : Type*} [AddCommMonoid G] (D : ℕ) (f : ℕ → G) :
    (∑ d ∈ Icc 1 D, f d) =
      ∑ j ∈ range (Nat.log 2 D+1), ∑ d ∈ dyadicDivisors (2^j) D, f d := by
  have hm (d : ℕ) (hd : d ∈ Icc 1 D) : Nat.log 2 d ∈ range (Nat.log 2 D+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (mem_Icc.mp hd).2))
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  ext d
  simp only [dyadicDivisors, mem_filter, mem_Icc, mem_Ico]
  have hj : 0 < 2^j := pow_pos (by decide) _
  by_cases hd : d = 0
  · subst d; omega
  · rw [Nat.log_eq_iff (Or.inr ⟨by decide,hd⟩),pow_succ,Nat.mul_comm (2^j)]
    omega

theorem dyadic_count_le (D : ℕ) (hD : 1 ≤ D) :
    ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 1 + Real.log D / Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (2 : ℝ)^(Nat.log 2 D) ≤ D := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : D ≠ 0)
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  push_cast
  linarith [(le_div_iff₀ h₂).mpr h]

end MobiusDeterminant
