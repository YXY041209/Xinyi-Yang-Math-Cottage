module

public import Determinant.MaximalFourthMean

@[expose] public section

open Finset
namespace MobiusDeterminant

noncomputable def residueCharge (S : Finset ℕ) (b : ℕ → ℝ) (r a : ℕ) : ℝ :=
  ∑ n∈S, if n%r=a then b n else 0

theorem charge_dual (S : Finset ℕ) (b f : ℕ → ℝ) {r : ℕ} (hr : 1≤r) :
    (∑ a∈range r, residueCharge S b r a*f a) =
    ∑ n∈S, b n*f (n%r) := by
  unfold residueCharge
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp [ite_mul,Nat.mod_lt n hr]

theorem collision_multiplicity (δ : ℝ) (hδ : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ ∀ T : ℕ, 1≤T → ∀ n m : ℕ, n<T^2 → m<T^2 →
    ((Icc 1 T |>.filter fun r => m%r=n%r).card:ℝ) ≤
      (if m=n then (T:ℝ) else 0)+K*(T:ℝ)^δ := by
  obtain ⟨K,hK,HK⟩ := InverseCompletion.farey_divisors_card_le_rpow (δ/2) (by positivity)
  refine ⟨K,hK,?_⟩
  intro T hT n m hn hm
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  have hk : 0<K := by linarith
  by_cases he : m=n
  · subst m
    simpa [Nat.card_Icc] using (show 0≤K*(T:ℝ)^δ by positivity)
  rw [ite_eq_right he,zero_add]
  let d := Nat.dist m n
  have hd : 0<d := by dsimp [d,Nat.dist]; omega
  have hdT : d≤T^2 := by dsimp [d,Nat.dist]; omega
  have hi : (Icc 1 T |>.filter fun r => m%r=n%r) ⊆ d.divisors := by
    intro r hr
    have hev : m ≡ n [MOD r] := (mem_filter.mp hr).2
    apply Nat.mem_divisors.mpr
    exact ⟨dvd_add hev.symm.dvd' hev.dvd',hd.ne'⟩
  apply ((Nat.cast_le.mpr (card_le_card hi)).trans (HK d hd)).trans
  apply mul_le_mul_of_nonneg_left _ hk.le
  have hd' : (d:ℝ)≤(T:ℝ)^2 := by exact_mod_cast hdT
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hd' (by positivity : 0≤δ/2)).trans_eq
  rw [←Real.rpow_natCast_mul ht.le]
  congr 1
  push_cast
  ring

theorem charge_square_total (S : Finset ℕ) (b : ℕ → ℝ) (T : ℕ) :
    (∑ r∈Icc 1 T, ∑ a∈range r, (residueCharge S b r a)^2) =
    ∑ n∈S, ∑ m∈S, b n*b m*((Icc 1 T |>.filter fun r => m%r=n%r).card:ℝ) := by
  have he (r : ℕ) (hr : r∈Icc 1 T) :
      (∑ a∈range r, (residueCharge S b r a)^2) =
        ∑ n∈S, ∑ m∈S, if m%r=n%r then b n*b m else 0 := by
    simp_rw [sq]
    rw [charge_dual S b (residueCharge S b r) (mem_Icc.mp hr).1]
    simp [residueCharge,mul_sum,mul_ite]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem weighted_charge_bound (δ : ℝ) (hδ : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ ∀ T : ℕ, 1≤T → ∀ S : Finset ℕ, S⊆range (T^2) →
      ∀ b : ℕ → ℝ, (∀ n∈S, 0≤b n) →
      (∑ r∈Icc 1 T, ∑ a∈range r, (residueCharge S b r a)^2) ≤
      ((T:ℝ)+K*(T:ℝ)^δ*S.card)*(∑ n∈S, (b n)^2) := by
  obtain ⟨K,hK,HK⟩ := collision_multiplicity δ hδ
  refine ⟨K,hK,?_⟩
  intro T hT S hS b hb
  have hk : 0<K := by linarith
  let A := K*(T:ℝ)^δ
  have ha : 0≤A := by dsimp [A]; positivity
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) b
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  rw [charge_square_total]
  calc
    _ ≤ ∑ n∈S, ∑ m∈S, b n*b m*((if m=n then (T:ℝ) else 0)+A) := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (HK T hT n m (mem_range.mp (hS hn)) (mem_range.mp (hS hm)))
        (mul_nonneg (hb n hn) (hb m hm))
    _ = (∑ n∈S, (b n)^2)*(T:ℝ)+(∑ n∈S,b n)^2*A := by
      simp only [mul_add,sum_add_distrib,mul_ite,mul_zero]
      congr 1
      · rw [sum_mul]
        apply sum_congr rfl
        intro n hn
        simp [hn,sq]
      · rw [sq,sum_mul_sum,sum_mul]
        simp_rw [sum_mul]
    _ ≤ (∑ n∈S, (b n)^2)*(T:ℝ)+((S.card:ℝ)*∑ n∈S,(b n)^2)*A :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hs ha)
    _ = _ := by dsimp only [A]; ring

end MobiusDeterminant
