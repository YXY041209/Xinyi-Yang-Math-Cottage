module

public import Determinant.FrozenDeterminantMean

@[expose] public section

open Finset
namespace MobiusDeterminant

private theorem general_prefix_box (r : ℕ) (c : ℕ → ℂ) [NeZero r] (h : ℤ) (hh : h≠0)
    {B : ℝ} (hB : 0≤B) (hc : ∀ m ∈ Icc 1 (4*r), ‖c m‖≤B) (t : ℕ) (ht : t≤4*r) :
    ‖detSample r (fun N => inversePrefix r t c ((h*N:ℤ):ZMod r))‖ ≤
      10*B*(r:ℝ)*h.natAbs := by
  have hr := NeZero.pos r
  have hH : 1≤(h.natAbs:ℝ) := by exact_mod_cast (show 1≤h.natAbs from Int.natAbs_pos.mpr hh)
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [detSample_sq]
  apply (inversePrefix_sum_determinants r t r ht c hB
    (fun m hm => hc m (Icc_subset_Icc_right ht hm)) h hh).trans
  rw [Nat.div_self hr]
  have h2 : 2*(h.natAbs:ℝ)≤4*(h.natAbs:ℝ)^2 := by nlinarith
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0≤(r:ℝ)^2*(5*B)^2)]

theorem bounded_cutoff_coeff (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T K : ℕ, ∀ (a b : ℕ → ℕ → ℂ),
      (∀ k∈range K, ∀ d : ℕ, ‖b k d‖≤1) →
      (∀ D d : ℕ, d≤4*T → (if d≤D then (1:ℂ) else 0)=∑ k∈range K, a k D*b k d) →
      ∃ c : ℕ → ℕ → ℂ, (∀ k∈range K, ∀ m∈Icc 1 (4*T), ‖c k m‖≤C*(T:ℝ)^η) ∧
        ∀ D : ℕ, ∀ m∈Icc 1 (4*T), meanMobius D m=∑ k∈range K, a k D*c k m := by
  obtain ⟨L,hL,HL⟩ := InverseCompletion.farey_divisors_card_le_rpow η hη
  have hL' : 0<L := zero_lt_one.trans_le hL
  refine ⟨L*(4:ℝ)^η,by positivity,?_⟩
  intro T K a b hb he
  let c := fun k (m : ℕ) => ∑ d∈m.divisors, b k d*(ArithmeticFunction.moebius d:ℂ)
  refine ⟨c,?_,?_⟩
  · intro k hk m hm
    have h1 := (mem_Icc.mp hm).1
    have h2 : (m:ℝ)≤4*(T:ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
    have hs (d : ℕ) (_ : d∈m.divisors) : ‖b k d*(ArithmeticFunction.moebius d:ℂ)‖≤1 := by
      rw [norm_mul,Complex.norm_intCast]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb k hk d)).trans
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d))
    apply (norm_sum_le ..).trans ((sum_le_sum hs).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply (HL m h1).trans
    rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Nat.cast_nonneg T)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 hη.le) hL'.le
  · intro D m hm
    simp only [meanMobius,Complex.ofReal_sum,c,mul_sum,sum_filter]
    rw [sum_comm (s:=range K)]
    apply sum_congr rfl; intro d hd
    have hdT := (Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hm).2
    simp_rw [←mul_assoc]
    rw [←sum_mul,←he D d hdT]
    split <;> simp

theorem separable_inverse_sample (r K : ℕ) [NeZero r] (h : ℤ) (hh : h≠0)
    (W : ℕ → ℕ → ℂ) {E B : ℝ} (hE : 0≤E) (hB : 0≤B)
    (hend : ∀ n<r, ‖W n (4*r)‖ ≤ E)
    (hstep : ∀ n<r, ∀ m ∈ Ico 1 (4*r), ‖W n (m+1)-W n m‖ ≤ E/r)
    (a c : ℕ → ℕ → ℂ) (M : ℕ → ℝ) (D : ℕ → ℕ)
    (hM : ∀ k∈range K, 0≤M k) (ha : ∀ k∈range K, ∀ d : ℕ, ‖a k d‖≤M k)
    (hc : ∀ k∈range K, ∀ m∈Icc 1 (4*r), ‖c k m‖≤B)
    (he : ∀ d : ℕ, ∀ m∈Icc 1 (4*r), meanMobius d m=∑ k∈range K, a k d*c k m) :
    ‖detSample r (fun n => movingInverseRow r (meanMobius (D n)) h W n)‖ ≤
      (∑ k∈range K, M k)*(5*E*(10*B*(r:ℝ)*h.natAbs)) := by
  let F := fun k n => a k (D n)*movingInverseRow r (c k) h W n
  have hid : (fun n => movingInverseRow r (meanMobius (D n)) h W n) = fun n => ∑ k∈range K, F k n := by
    funext n
    simp only [movingInverseRow,F,mul_sum]
    rw [sum_comm (s:=range K)]
    apply sum_congr rfl; intro m hm
    rw [he _ m (mem_filter.mp hm).1]
    simp only [sum_mul,mul_assoc]
  rw [hid,detSample_sum,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro k hk
  apply (detSample_dominate r (F k) (movingInverseRow r (c k) h W) (hM k hk) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (hM k hk)
    exact moving_inverse_sample r r (c k) h W hE (by positivity) hend hstep
      (general_prefix_box r (c k) h hh hB (hc k hk))
  · intro n _
    rw [show F k n=a k (D n)*movingInverseRow r (c k) h W n from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (ha k hk _) (norm_nonneg _)

end MobiusDeterminant
