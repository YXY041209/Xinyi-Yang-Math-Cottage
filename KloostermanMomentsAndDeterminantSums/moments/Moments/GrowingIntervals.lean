module

public import Moments.IntervalFamily

@[expose] public section

/-! 任意大的偶数长度。用正交矩减去零频的平凡费用。 -/
open Finset
namespace ShortMoments
variable {p : ℕ} [Fact p.Prime]

lemma transfer_moment (n c k : ℕ) (hc : c+c=p+1) (hn : n<c)
    (hp : (2*n)^4 ≤ p) {B A : ℝ} (hb : 0 ≤ B)
    (ha : B+(2*(n:ℝ))^(2*k) < A)
    (hm : A*(p:ℝ)^2 ≤ M (vec p c) n (2*(k+2))) :
    B < joint p (interval c n) (2*(k+2)) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have h4 : (2*(n:ℝ))^4 ≤ (p:ℝ) := by exact_mod_cast hp
  have hs := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hp0)
  have hh := mul_le_mul_of_nonneg_right h4
    (show 0 ≤ (p:ℝ)*(2*(n:ℝ))^(2*k) by positivity)
  unfold joint
  rw [lt_div_iff₀ (mul_pos hp0 (by linarith : 0 < (p:ℝ)-1))]
  refine lt_of_lt_of_le ?_ (lower_all n c (k+2) hc hn)
  rw [show 2*(k+2) = 2*k+4 by omega, pow_add _ (2*k) 4]
  push_cast
  rw [show 2*(k+2) = 2*k+4 by omega] at hm
  linarith only [hs,hh,hm,mul_nonneg hb hp0.le]

set_option maxHeartbeats 600000 in
theorem growing (n : ℕ) (hn : 64 ≤ n) (bound : ℕ) :
    ∃ p : ℕ, ∃ h : Fact p.Prime, ∃ N : ℕ, bound ≤ p ∧ (2*n)^4 ≤ p ∧
      8*(2*n) ≤ p-1 ∧ (∀ j ∈ Icc (N+1) (N+2*n), j.Coprime p) ∧
      2*(2*(n:ℝ))^2 < @joint p h (Icc (N+1) (N+2*n)) 4 ∧
      13*(2*(n:ℝ))^3 < @joint p h (Icc (N+1) (N+2*n)) 6 ∧
      48*(2*(n:ℝ))^4 < @joint p h (Icc (N+1) (N+2*n)) 8 := by
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (max bound (max ((2*n)^4) (16*n+1)))
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd
  let c := (p+1)/2
  have hc : c+c=p+1 := by dsimp [c]; omega
  have hnc : n < c := by omega
  have hp4 : (2*n)^4 ≤ p := by omega
  have hi : Icc (c-n-1+1) (c-n-1+2*n) = interval c n := by
    ext j
    simp only [interval,mem_Icc,mem_Ico]
    omega
  refine ⟨p,inferInstance,c-n-1,by omega,hp4,by omega,?_,?_⟩
  · intro j hj
    rw [mem_Icc] at hj
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  rw [hi]
  obtain ⟨_,h4,h6,h8⟩ := full_bounds (vec p c) n
  have hx : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ n by positivity)
  have h2 := mul_le_mul_of_nonneg_right hx (sq_nonneg (n:ℝ))
  have h3 := mul_le_mul_of_nonneg_right hx (show 0 ≤ (n:ℝ)^3 by positivity)
  refine ⟨transfer_moment n c 0 hc hnc hp4 (by positivity) ?_ h4,
    transfer_moment n c 1 hc hnc hp4 (by positivity) ?_ h6,
    transfer_moment n c 2 hc hnc hp4 (by positivity) ?_ h8⟩ <;>
    norm_num <;> linarith only [hx,h1,h2,h3]

end ShortMoments
