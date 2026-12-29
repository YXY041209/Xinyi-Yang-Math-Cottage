module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace MobiusDeterminant

/-- Exact divisor-fiber expansion on the frozen positive interval; each quotient
starts at 1, even when D exceeds the endpoint. -/
theorem divisor_fiber_expansion {R : Type*} [Semiring R] (T D : ℕ) (a F : ℕ → R) :
    (∑ m ∈ Finset.Icc 1 T, (∑ d ∈ m.divisors.filter (fun d => d ≤ D), a d)*F m) =
    ∑ d ∈ Finset.Icc 1 D, a d * ∑ l ∈ Finset.Icc 1 (T/d), F (d*l) := by
  classical
  let J := Finset.Icc 1 T
  let K := Finset.Icc 1 D
  have hrow (m : ℕ) (hm : m ∈ J) :
      (∑ d ∈ m.divisors.filter (fun d => d ≤ D), a d)*F m =
      ∑ d ∈ K, if d ∣ m then a d*F m else 0 := by
    have hpos := (Finset.mem_Icc.mp hm).1
    have hs : m.divisors.filter (fun d => d ≤ D) = K.filter (fun d => d ∣ m) := by
      ext d
      simp only [K, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd,_⟩,hD⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos,hD⟩,hd⟩
      · rintro ⟨⟨_,hD⟩,hd⟩
        exact ⟨⟨hd,by omega⟩,hD⟩
    rw [hs, Finset.sum_mul, Finset.sum_filter]
  calc
    _ = ∑ m ∈ J, ∑ d ∈ K, if d ∣ m then a d * F m else 0 := Finset.sum_congr rfl hrow
    _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos := (Finset.mem_Icc.mp hd).1
      have hset : J.filter (fun m => d ∣ m) = (Finset.Icc 1 (T/d)).image (fun x => d*x) := by
        ext m
        simp only [J, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm,hT⟩,⟨l,rfl⟩⟩
          refine ⟨l, ⟨?_,(Nat.le_div_iff_mul_le hdpos).mpr (by simpa [Nat.mul_comm] using hT)⟩,rfl⟩
          by_contra! h
          simp [show l = 0 by omega] at hm
        · rintro ⟨l,⟨hl,hT⟩,rfl⟩
          exact ⟨⟨Nat.mul_pos hdpos hl, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).mp hT⟩,
            dvd_mul_right d l⟩
      rw [← Finset.sum_filter,hset,Finset.sum_image, Finset.mul_sum]
      exact fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hdpos h

end MobiusDeterminant
