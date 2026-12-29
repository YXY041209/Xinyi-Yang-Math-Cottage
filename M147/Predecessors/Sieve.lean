module

public import Predecessors.Partial

@[expose] public section

namespace OpenProblems.QEDM147
open Finset
noncomputable section

namespace RoughCount

/-- 大素数乘积除去一个素因子后，余因子不超过 x/y。 -/
def cofactors (y x : ℕ) : Finset ℕ :=
  (Icc 1 (x / y)).filter (fun k => ∀ p ∈ k.primeFactors, y < p)

private theorem coprime {y x k b : ℕ} (hk : k ∈ cofactors y x) (hb : b ∈ Icc 1 y) :
    k.Coprime b := by
  have hk0 : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  obtain ⟨hb0,hby⟩ := mem_Icc.mp hb
  apply Nat.coprime_of_dvd
  intro p hp hpk hpb
  have hgt := (mem_filter.mp hk).2 p (Nat.mem_primeFactors.mpr ⟨hp,hpk,hk0.ne'⟩)
  exact (not_le.mpr hgt) ((Nat.le_of_dvd hb0 hpb).trans hby)

/-- 乘上 1 到 y 之间的数具有唯一性，这些乘积仍然不超过 x。 -/
theorem harmonic_pack (y x : ℕ) (hy : 0 < y) :
    (∑ k ∈ cofactors y x, (k : ℝ)⁻¹) * (harmonic y : ℝ) ≤ (harmonic x : ℝ) := by
  let s := cofactors y x ×ˢ Icc 1 y
  let f (z : ℕ × ℕ) := z.1 * z.2
  have sub : s.image f ⊆ Icc 1 x := by
    intro n hn
    obtain ⟨⟨k,b⟩,hkb,rfl⟩ := mem_image.mp hn
    obtain ⟨hk,hb⟩ := mem_product.mp hkb
    obtain ⟨hk0,hk1⟩ := mem_Icc.mp (mem_filter.mp hk).1
    obtain ⟨hb0,hb1⟩ := mem_Icc.mp hb
    exact mem_Icc.mpr ⟨Nat.mul_pos hk0 hb0,
      (Nat.mul_le_mul_left k hb1).trans ((Nat.le_div_iff_mul_le hy).mp hk1)⟩
  have inj : Set.InjOn f ↑s := by
    rintro ⟨k,b⟩ h ⟨l,d⟩ h' he
    obtain ⟨hk,hb⟩ := mem_product.mp h
    obtain ⟨hl,hd⟩ := mem_product.mp h'
    change k * b = l * d at he
    have hkl : k ∣ l := (coprime hk hd).dvd_of_dvd_mul_right
      (show k ∣ l * d by rw [← he]; exact dvd_mul_right _ _)
    have hlk : l ∣ k := (coprime hl hb).dvd_of_dvd_mul_right
      (show l ∣ k * b by rw [he]; exact dvd_mul_right _ _)
    have eq := Nat.dvd_antisymm hkl hlk
    subst l
    have hk0 : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hk0 he)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  calc
    _ = ∑ n ∈ s.image f, (n : ℝ)⁻¹ := by
      rw [sum_image inj]
      unfold s f
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Nat.cast_mul,mul_inv_rev,mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem harmonic_bound (y x : ℕ) (hy : 0 < y) :
    (∑ k ∈ cofactors y x, (k : ℝ)⁻¹) * Real.log y ≤ 1 + Real.log x := by
  have h : Real.log y ≤ (harmonic y : ℝ) := by
    refine (Real.log_le_log (by positivity : 0 < (y : ℝ)) (show (y : ℝ) ≤ ↑(y+1) by
      push_cast; linarith)).trans (log_add_one_le_harmonic y)
  exact (mul_le_mul_of_nonneg_left h (sum_nonneg fun _ _ => by positivity)).trans
    ((harmonic_pack y x hy).trans (harmonic_le_one_add_log _))

def largePrimes (y x k : ℕ) : Finset ℕ := (x / k).primesLE.filter (fun p => y < p)

/-- 每个非空积 d 至少能分解成一对 (k,p)，其中 d = kp 且 p > y。 -/
theorem cover (y x : ℕ) (hy : 0 < y) :
    ((rough y x).erase 1).card ≤ ∑ k ∈ cofactors y x, (largePrimes y x k).card := by
  let s := (cofactors y x).sigma (fun k => largePrimes y x k)
  let f (z : Σ _ : ℕ, ℕ) := z.1 * z.2
  have hs : (rough y x).erase 1 ⊆ s.image f := by
    intro d hd
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    obtain ⟨hd,hfac⟩ := mem_filter.mp hd
    obtain ⟨hd0,hdx⟩ := mem_Icc.mp hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    have hyp := hfac.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(show d ≠ 0 by omega)⟩)
    let k := d / p
    have hk : k * p = d := Nat.div_mul_cancel hpd
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ d from ⟨p,hk.symm⟩) hd0
    refine mem_image.mpr ⟨⟨k,p⟩,mem_sigma.mpr ⟨?_,?_⟩,hk⟩
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hk0,(Nat.le_div_iff_mul_le hy).mpr
        ((Nat.mul_le_mul_left k hyp.le).trans (hk.le.trans hdx))⟩,?_⟩
      intro r hr
      exact hfac.2 r (Nat.primeFactors_mono (show k ∣ d from ⟨p,hk.symm⟩)
        (by omega) hr)
    · refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hk0).mpr ?_,hp⟩,hyp⟩
      rw [mul_comm p,hk]
      exact hdx
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_sigma _ _))

theorem prime_bound (y x k : ℕ) (hy : 0 < y) :
    ((largePrimes y x k).card : ℝ) * Real.log y ≤ 4 * (x : ℝ) * (k : ℝ)⁻¹ := by
  calc
    _ = ∑ _p ∈ largePrimes y x k, Real.log y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ largePrimes y x k, Real.log p := by
      refine sum_le_sum fun p hp => Real.log_le_log (by positivity) ?_
      exact Nat.cast_le.mpr (mem_filter.mp hp).2.le
    _ ≤ ∑ p ∈ (x / k).primesLE, Real.log p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Chebyshev.theta (x / (k : ℝ)) := by
      rw [Chebyshev.theta_eq_sum_primesLE,Nat.floor_div_natCast,Nat.floor_natCast]
    _ ≤ Real.log 4 * (x / (k : ℝ)) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 4 * (x / (k : ℝ)) := mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (by positivity)
    _ = _ := by ring

theorem count_log (y x : ℕ) (hy : 2 ≤ y) :
    (((rough y x).erase 1).card : ℝ) * (Real.log y)^2 ≤
      4 * (x : ℝ) * (1 + Real.log x) := by
  have hy0 : 0 < y := by omega
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  rw [sq,← mul_assoc]
  calc
    _ ≤ ((∑ k ∈ cofactors y x, (largePrimes y x k).card : ℕ) : ℝ) * Real.log y * Real.log y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cover y x hy0)) hl) hl
    _ ≤ (∑ k ∈ cofactors y x, 4 * (x : ℝ) * (k : ℝ)⁻¹) * Real.log y := by
      rw [Nat.cast_sum,sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum (fun k _ => prime_bound y x k hy0)) hl
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc (4 * (x : ℝ))]
      exact mul_le_mul_of_nonneg_left (harmonic_bound y x hy0) (by positivity)

end RoughCount

/-- 全部素因子大于 y 的无平方因子整数的显式计数上界。 -/
theorem rough_card_bound (y x : ℕ) (hy : 2 ≤ y) (hx : 1 ≤ x) :
    ((rough y x).card : ℝ) ≤ 1 + 4 * (x : ℝ) * (1 + Real.log x) / (Real.log y)^2 := by
  have h1 : 1 ∈ rough y x := by simp [rough,hx]
  have hc : ((rough y x).card : ℝ) = 1 + (((rough y x).erase 1).card : ℝ) := by
    exact_mod_cast ((Finset.card_erase_add_one h1).symm.trans (Nat.add_comm _ _))
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  rw [hc,add_le_add_iff_left]
  exact (le_div_iff₀ (by positivity)).mpr (RoughCount.count_log y x hy)

#print axioms RoughCount.harmonic_pack
#print axioms rough_card_bound
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
open Finset Filter
noncomputable section
namespace SieveBound

theorem harmonic_le (n : ℕ) : ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log n

theorem mult_diff_le {x d : ℕ} {w : ℕ → ℝ} {B : ℝ}
    (hb : ∀ m ∈ Icc 1 x, |w m - uniformWeight x m| ≤ B) :
    |multiples x d w - multiples x d (uniformWeight x)| ≤ (↑(x / d) : ℝ) * B := by
  have eq : ((Icc 1 x).filter (fun m => d ∣ m)).card = x / d := by
    rw [← Nat.card_multiples' x d]
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  unfold multiples
  rw [← sum_filter, ← sum_filter, ← sum_sub_distrib, ← eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun m hm => hb m (mem_filter.mp hm).1)

theorem rough_shrink (y x k : ℕ) :
    ((rough y x).filter (fun d => d ≤ x / k)) ⊆ rough y (x / k) := by
  intro d hd
  obtain ⟨hh,hle⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hh).1).1,hle⟩,
    (mem_filter.mp hh).2⟩

/-- 只用逐点上界，交换大除数和小余因子的次序。 -/
theorem tail_pairs (x y T : ℕ) (hT : 0 < T) :
    ∑ d ∈ (rough y x).filter (fun d => x / T < d), x / d ≤
      ∑ k ∈ Icc 1 T, (rough y (x / k)).card := by
  let S := (rough y x).filter (fun d => x / T < d)
  have hid (d : ℕ) (hd : d ∈ S) :
      x / d = ∑ k ∈ Icc 1 T, if d ≤ x / k then 1 else 0 := by
    obtain ⟨hr,he⟩ := mem_filter.mp hd
    have hd0 := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hdt : x / d < T := by
      rw [Nat.div_lt_iff_lt_mul hd0, mul_comm]
      exact (Nat.div_lt_iff_lt_mul hT).mp he
    have hset : ((Icc 1 T).filter (fun k => d ≤ x / k)) = Icc 1 (x / d) := by
      ext k
      rw [mem_filter, mem_Icc,mem_Icc,Nat.le_div_iff_mul_le hd0]
      constructor
      · rintro ⟨⟨hk,_⟩,h⟩
        exact ⟨hk, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp h⟩
      · rintro ⟨hk,h⟩
        exact ⟨⟨hk, le_trans ((Nat.le_div_iff_mul_le hd0).mpr h) hdt.le⟩,
          (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])⟩
    rw [← sum_filter,hset]
    simp [Nat.card_Icc]
  rw [sum_congr (s₁ := S) rfl hid, sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply card_le_card
  exact Subset.trans (filter_subset_filter _ (filter_subset _ _)) (rough_shrink y x k)

theorem discrepancy_split {x y T : ℕ} {w : ℕ → ℝ} {B A E : ℝ}
    (hT : 0 < T) (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hb : ∀ m ∈ Icc 1 x, |w m - uniformWeight x m| ≤ B)
    (hw : ∀ d ∈ rough y x, d ≤ x / T →
      |multiples x d w - multiples x d (uniformWeight x)| ≤ A + E * (d : ℝ)⁻¹) :
    discrepancy y x w (uniformWeight x) ≤ (↑(x / T) : ℝ) * A + E * (1 + Real.log x) +
      (↑(∑ k ∈ Icc 1 T, (rough y (x / k)).card) : ℝ) * B := by
  unfold discrepancy
  rw [← sum_filter_add_sum_filter_not _ (fun d => d ≤ x / T)]
  apply add_le_add
  · let S := (rough y x).filter (fun d => d ≤ x / T)
    have hs : S ⊆ Icc 1 x := (filter_subset _ _).trans (filter_subset _ _)
    have hs' : S.card ≤ x / T := by
      have h : S ⊆ Icc 1 (x / T) := (rough_shrink y x T).trans (filter_subset _ _)
      simpa [Nat.card_Icc] using card_le_card h
    refine (sum_le_sum fun d hd => hw d (mem_filter.mp hd).1 (mem_filter.mp hd).2).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs') hA)
      (mul_le_mul_of_nonneg_left ?_ hE)
    exact (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans (harmonic_le x)
  · simp only [not_le]
    refine (sum_le_sum fun d _ => mult_diff_le (d := d) hb).trans ?_
    rw [← sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tail_pairs x y T hT)) hB

#print axioms discrepancy_split
end SieveBound
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
open Finset Filter
noncomputable section
namespace SieveBound

def factor (x y : ℕ) : ℝ := 4 * (x : ℝ) * (1 + Real.log x) / (Real.log y)^2

theorem factor_nonneg (x y : ℕ) (hx : 1 ≤ x) : 0 ≤ factor x y := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx)
  unfold factor
  positivity

theorem rough_pairs_le (y x T : ℕ) (hy : 2 ≤ y) (hT : 0 < T) (ht : T ≤ x) :
    (↑(∑ k ∈ Icc 1 T, (rough y (x / k)).card) : ℝ) ≤
      T + factor x y * (1 + Real.log T) := by
  have hx : 1 ≤ x := hT.trans_le ht
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ k ∈ Icc 1 T, (1 + factor x y * (k : ℝ)⁻¹) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
      have hm := Nat.div_pos (hk₂.trans ht) hk₁
      have ha : ((x / k : ℕ) : ℝ) ≤ x * (k : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self x k
      have hb := Real.log_le_log (Nat.cast_pos.mpr hm)
        (Nat.cast_le.mpr (Nat.div_le_self x k))
      have hc := Real.log_nonneg (show (1 : ℝ) ≤ (x / k : ℕ) by exact_mod_cast hm)
      refine (rough_card_bound y _ hy hm).trans (add_le_add le_rfl ?_)
      unfold factor
      refine (div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4))
        (add_le_add le_rfl hb) (by positivity) (by positivity)) (sq_nonneg (Real.log y))).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      simpa [Nat.card_Icc] using add_le_add (le_rfl : (T : ℝ) ≤ T)
        (mul_le_mul_of_nonneg_left (harmonic_le T) (factor_nonneg x y hx))

def bound (y x T : ℕ) (B A E : ℝ) : ℝ :=
  (↑(x / T) : ℝ) * A + E * (1 + Real.log x) +
      (T + factor x y * (1 + Real.log T)) * B

/-- 较小除数用等差数列中的总量估计，较大除数只用权重逐点界。 -/
theorem discrepancy_le {x y T : ℕ} {w : ℕ → ℝ} {B A E : ℝ}
    (hy : 2 ≤ y) (hT : 0 < T) (ht : T ≤ x)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hb : ∀ m ∈ Icc 1 x, |w m - uniformWeight x m| ≤ B)
    (hw : ∀ d ∈ rough y x, d ≤ x / T →
      |multiples x d w - multiples x d (uniformWeight x)| ≤ A + E * (d : ℝ)⁻¹) :
    discrepancy y x w (uniformWeight x) ≤ bound y x T B A E :=
  (discrepancy_split hT hB hA hE hb hw).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (rough_pairs_le y x T hy hT ht) hB))

theorem discrepancy_tendsto (Y T : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (B A E : ℕ → ℝ)
    (hparam : ∀ᶠ x in atTop, 2 ≤ Y x ∧ 0 < T x ∧ T x ≤ x ∧
      0 ≤ B x ∧ 0 ≤ A x ∧ 0 ≤ E x)
    (hb : ∀ᶠ x in atTop, ∀ m ∈ Icc 1 x, |w x m - uniformWeight x m| ≤ B x)
    (hw : ∀ᶠ x in atTop, ∀ d ∈ rough (Y x) x, d ≤ x / T x →
      |multiples x d (w x) - multiples x d (uniformWeight x)| ≤ A x + E x * (d : ℝ)⁻¹)
    (hsmall : Tendsto (fun x => bound (Y x) x (T x) (B x) (A x) (E x)) atTop (nhds 0)) :
    Tendsto (fun x => discrepancy (Y x) x (w x) (uniformWeight x)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [hparam,hb,hw] with x hx hbx hwx
  obtain ⟨hy,hT,ht,hB,hA,hE⟩ := hx
  exact discrepancy_le hy hT ht hB hA hE hbx hwx

#print axioms rough_pairs_le
#print axioms discrepancy_tendsto
end SieveBound
end
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
open Finset

/-- 每个完整的长度 u 的区间有且只有一个解。 -/
theorem progression_count_nat (d u N : ℕ) (hu : 0 < u) (hc : Nat.Coprime d u) :
    N / u ≤ ((Icc 1 N).filter (fun k => u ∣ d*k+1)).card ∧
      ((Icc 1 N).filter (fun k => u ∣ d*k+1)).card ≤ N / u + 1 := by
  let s := (Icc 1 N).filter (fun k => u ∣ d*k+1)
  have : NeZero u := ⟨hu.ne'⟩
  let r := (-(d : ZMod u)⁻¹ - 1).val + 1
  have hr : 1 ≤ r := Nat.succ_pos _
  have hru : r ≤ u := ZMod.val_lt _
  have he : (r : ZMod u) = -(d : ZMod u)⁻¹ := by
    unfold r
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,sub_add_cancel]
  constructor
  · have h : (range (N / u)).card ≤ s.card := by
      apply card_le_card_of_injOn (fun i : ℕ => u * i + r)
      · intro i hi
        have hi' : i + 1 ≤ N / u := mem_range.mp hi
        have hiN : (i+1)*u ≤ N := (Nat.le_div_iff_mul_le hu).mp hi'
        rw [Nat.add_mul,one_mul,Nat.mul_comm i] at hiN
        change u * i + r ∈ s
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.trans (Nat.le_add_left _ _),
          (Nat.add_le_add_left hru _).trans hiN⟩,?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_self,
          zero_mul,zero_add,he,mul_neg,ZMod.coe_mul_inv_eq_one d hc,neg_add_cancel]
      · intro i _ j _ hij
        exact Nat.eq_of_mul_eq_mul_left hu (Nat.add_right_cancel hij)
    simpa only [card_range] using h
  · have h : s.card ≤ (range (N / u + 1)).card := by
      apply card_le_card_of_injOn (fun k : ℕ => k / u)
      · intro k hk
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (mem_Icc.mp (mem_filter.mp hk).1).2))
      · intro i hi j hj hij
        have hi' : d*i+1 ≡ 0 [MOD u] := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2
        have hj' : d*j+1 ≡ 0 [MOD u] := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2
        have hmod : i % u = j % u := Nat.ModEq.cancel_left_of_coprime hc.symm
          (Nat.ModEq.add_right_cancel' 1 (hi'.trans hj'.symm))
        change i / u = j / u at hij
        have heq := Nat.mod_add_div i u
        rw [hmod,hij,Nat.mod_add_div] at heq
        exact heq.symm
    simpa only [card_range] using h

/-- 非整段最多贡献一个解，除以模数得到显式误差。 -/
theorem progression_count (d u N : ℕ) (hu : 0 < u) (hc : Nat.Coprime d u) :
    |((((Finset.Icc 1 N).filter (fun k => u ∣ d*k+1)).card : ℝ) - (N:ℝ)/u)| ≤ 1 := by
  let s := (Icc 1 N).filter (fun k => u ∣ d*k+1)
  obtain ⟨hlo,hhi⟩ := progression_count_nat d u N hu hc
  have hl : ((N / u : ℕ) : ℝ) ≤ s.card := by exact_mod_cast hlo
  have hh : (s.card : ℝ) ≤ ((N / u : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have h1 : ((N / u : ℕ) : ℝ) ≤ (N : ℝ) / u :=
    (le_div_iff₀ hu').mpr (by exact_mod_cast Nat.div_mul_le_self N u)
  have h2 : (N : ℝ) / u < ((N / u : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hu',mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hu
  change |(s.card : ℝ) - (N:ℝ)/u| ≤ 1
  rw [abs_le]
  constructor <;> linarith

#print axioms progression_count
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
namespace Brun
open Finset
noncomputable section

def raw (N d u : ℕ) (s : Finset ℕ) : ℝ :=
  ((Icc 1 N).filter (fun k => u ∣ d*k+1 ∧ ∀ p ∈ s, ¬ p ∣ d*k+1)).card

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ)⁻¹)
def major (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + 2 / (p : ℝ))
def err (s : Finset ℕ) (r : ℕ) (v : ℝ) : ℝ :=
  ((s.card : ℝ) + 1)^r + v * major s / 2^r

theorem raw_insert (N d u p : ℕ) (s : Finset ℕ) (hc : Nat.Coprime u p) :
    raw N d u (insert p s) = raw N d u s - raw N d (u*p) s := by
  let A := (Icc 1 N).filter (fun k => u ∣ d*k+1 ∧ ∀ i ∈ s, ¬ i ∣ d*k+1)
  have he : A.filter (fun k => p ∣ d*k+1) =
      (Icc 1 N).filter (fun k => u*p ∣ d*k+1 ∧ ∀ i ∈ s, ¬ i ∣ d*k+1) := by
    ext k
    simp only [A, mem_filter]
    constructor
    · rintro ⟨⟨ha,hu,h⟩,hp⟩
      exact ⟨ha,hc.mul_dvd_of_dvd_of_dvd hu hp,h⟩
    · rintro ⟨ha,hu,h⟩
      exact ⟨⟨ha,dvd_trans (dvd_mul_right _ _) hu,h⟩,dvd_trans (dvd_mul_left _ _) hu⟩
  have he' : A.filter (fun k => ¬ p ∣ d*k+1) =
      (Icc 1 N).filter (fun k => u ∣ d*k+1 ∧ ∀ i ∈ insert p s, ¬ i ∣ d*k+1) := by
    ext k
    simp only [A,mem_filter,forall_mem_insert]
    tauto
  unfold raw
  rw [eq_sub_iff_add_eq,add_comm,← Nat.cast_add,← he,← he',card_filter_add_card_filter_not]

theorem density_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < density s ∧ density s ≤ 1 ∧ 1 ≤ major s := by
  refine ⟨prod_pos ?_, prod_le_one₀ ?_ ?_, one_le_prod₀ ?_⟩
  · intro p hp
    have h : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  · intro p hp
    have h : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).le
  · exact fun _ _ => sub_le_self _ (by positivity)
  · intro p hp
    exact le_add_of_nonneg_right (by positivity)

theorem err_step (s : Finset ℕ) (p r : ℕ) (v : ℝ) (hp : p ∉ s) :
    err s (r+1) v + err s r (v / p) ≤ err (insert p s) (r+1) v := by
  have hm : (((s.card : ℝ) + 1)^r) ≤ (((s.card : ℝ) + 1 + 1)^r) :=
    pow_le_pow_left₀ (by positivity) (by linarith) r
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ (s.card : ℝ) + 1 + 1 by positivity)
  unfold err major
  rw [prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
  simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
  linarith only [h]

/-- 截断深度 r 可自由选取，边界误差仅随素数个数的 r 次幂增长。 -/
theorem truncated (N d : ℕ)
    (base : ∀ u : ℕ, 0 < u → d.Coprime u →
      |raw N d u ∅ - (N : ℝ)/u| ≤ 1)
    (s : Finset ℕ) (r u : ℕ) (hu : 0 < u) (hc : d.Coprime u)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ u ∧ ¬ p ∣ d) :
    |raw N d u s - N / (u : ℝ) * density s| ≤ err s r (N / (u : ℝ)) := by
  induction s using Finset.induction_on generalizing r u with
  | empty =>
    simpa [density, err, major] using
      (base u hu hc).trans (le_add_of_nonneg_right
        (show 0 ≤ (N : ℝ) / u / 2^r by positivity))
  | @insert p s hp ih =>
    obtain ⟨hp',hpu,hpd⟩ := hs p (mem_insert_self _ _)
    have hs' := fun q h => hs q (mem_insert_of_mem (s := s) h)
    have hcu := (hp'.coprime_iff_not_dvd.mpr hpu).symm
    have hcd := (hp'.coprime_iff_not_dvd.mpr hpd).symm
    cases r with
    | zero =>
      obtain ⟨hl,hm,hr⟩ := density_bounds (insert p s) (fun i hi => (hs i hi).1)
      have hv : 0 ≤ (N : ℝ) / u := by positivity
      have hmax := mul_le_mul_of_nonneg_left hr hv
      have hmin := mul_le_mul_of_nonneg_left hm hv
      have hsub : raw N d u (insert p s) ≤ raw N d u ∅ := by
        apply Nat.cast_le.mpr
        apply card_le_card
        intro k hk
        obtain ⟨hh,hd,_⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hh,hd,by simp⟩
      have hpos : 0 ≤ raw N d u (insert p s) := Nat.cast_nonneg _
      simp only [err,pow_zero,div_one]
      rw [abs_le]
      constructor
      · linarith
      · linarith [(abs_le.mp (base u hu hc)).2, mul_nonneg hv hl.le]
    | succ r =>
      have h₁ := ih (r+1) u hu hc hs'
      have h₂ := ih r (u*p) (Nat.mul_pos hu hp'.pos) (hc.mul_right hcd) (by
        intro q hq
        obtain ⟨hpr,hn,hd⟩ := hs' q hq
        refine ⟨hpr,?_,hd⟩
        intro h
        rcases hpr.dvd_mul.mp h with h|h
        · exact hn h
        · exact hp ((Nat.prime_dvd_prime_iff_eq hpr hp').mp h ▸ hq))
      have he : (N : ℝ) / ↑(u*p : ℕ) = N / (u : ℝ) / p := by
        push_cast; ring
      rw [he] at h₂
      have hden : density (insert p s) = (1 - (p : ℝ)⁻¹) * density s :=
        prod_insert hp
      rw [raw_insert _ _ _ _ _ hcu,hden]
      refine le_trans (le_of_eq (congrArg abs (show _ =
         (raw N d u s - (N : ℝ) / u * density s) -
         (raw N d (u*p) s - (N : ℝ) / u / p * density s) by ring))) ?_
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (err_step s p r _ hp))

#print axioms truncated
end
end Brun
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147
namespace Brun
open Finset Filter
noncomputable section

def model (s : Finset ℕ) (x m : ℕ) : ℝ :=
  if ∀ p ∈ s, ¬ p ∣ m+1 then (density s)⁻¹ / x else 0

theorem model_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (x m : ℕ) :
    0 ≤ model s x m := by
  have h := (density_bounds s hs).1
  unfold model
  split <;> positivity

theorem model_cap (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (x m : ℕ) :
    |model s x m - uniformWeight x m| ≤ (density s)⁻¹ / x := by
  obtain ⟨hp,hl,_⟩ := density_bounds s hs
  have h : 1 / (x : ℝ) ≤ (density s)⁻¹ / x :=
    div_le_div_of_nonneg_right ((one_le_inv₀ hp).mpr hl) (by positivity)
  unfold model uniformWeight
  rw [abs_le]
  split <;> constructor <;> linarith [show 0 ≤ 1 / (x : ℝ) by positivity]

theorem model_multiples (s : Finset ℕ) (x d : ℕ) (hd : 0 < d) :
    multiples x d (model s x) = raw (x/d) d 1 s * ((density s)⁻¹ / x) := by
  unfold multiples model raw
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  refine card_bij' (fun m _ => m/d) (fun k _ => d*k) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hh,hm'⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    obtain ⟨hp,hx⟩ := mem_Icc.mp ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hb) hd,
      Nat.div_le_div_right hx⟩,one_dvd _,?_⟩
    rwa [Nat.mul_div_cancel' hb]
  · intro k hk
    obtain ⟨ha,_,hb⟩ := mem_filter.mp hk
    obtain ⟨hp,hx⟩ := mem_Icc.mp ha
    have hl := (Nat.le_div_iff_mul_le hd).mp hx
    rw [mul_comm] at hl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hp,hl⟩,dvd_mul_right _ _⟩,hb⟩
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hm).1).2
  · intro k _
    exact Nat.mul_div_cancel_left _ hd

theorem model_empty (x m : ℕ) : model ∅ x m = uniformWeight x m := by
  simp [model,density,uniformWeight]

def lossA (s : Finset ℕ) (r x : ℕ) := ((s.card : ℝ)+1)^r * ((density s)⁻¹ / x)
def lossE (s : Finset ℕ) (r : ℕ) := major s / 2^r * (density s)⁻¹

theorem model_diff (s : Finset ℕ) (r x d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ d) :
    |multiples x d (model s x) - multiples x d (uniformWeight x)| ≤
      lossA s r x + lossE s r * (d : ℝ)⁻¹ := by
  have hp := fun p h => (hs p h).1
  obtain ⟨hv,_,hm⟩ := density_bounds s hp
  have hw : 0 ≤ (density s)⁻¹ / x := by positivity
  have h := truncated (x/d) d (fun u hu hc => by
      simpa [raw] using progression_count d u (x/d) hu hc) s r 1 (by decide)
      (Nat.coprime_one_right _) (fun p h => ⟨hp p h,(hp p h).not_dvd_one,(hs p h).2⟩)
  simp only [Nat.cast_one,div_one,err] at h
  have hj := mul_le_mul_of_nonneg_right h hw
  have eq : multiples x d (uniformWeight x) = (↑(x/d : ℕ) : ℝ) * (1/(x : ℝ)) := by
    have hx : uniformWeight x = model ∅ x := funext fun m => (model_empty x m).symm
    rw [hx,model_multiples _ _ _ hd]
    simp [raw,density,Nat.card_Icc]
  rw [eq, model_multiples _ _ _ hd]
  rw [← abs_of_nonneg hw, ← abs_mul] at hj
  have id : (density s * (density s)⁻¹) = 1 := mul_inv_cancel₀ hv.ne'
  rw [sub_mul, mul_assoc (↑(x/d : ℕ) : ℝ) (density s), ← mul_div_assoc (density s), id, abs_of_nonneg hw] at hj
  refine hj.trans ?_
  have hxd : (↑(x/d : ℕ) : ℝ) ≤ (x : ℝ) / d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self x d
  have hm' : 0 ≤ major s := le_trans zero_le_one hm
  rw [add_mul]
  refine add_le_add le_rfl ?_
  by_cases hx : x = 0
  · subst x; simp only [Nat.cast_zero,div_zero,mul_zero]
    unfold lossE
    positivity
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hxd hm') (by positivity)) hw).trans_eq ?_
  unfold lossE
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  field_simp


def total (y x T r : ℕ) (s : Finset ℕ) :=
  SieveBound.bound y x T ((density s)⁻¹ / x) (lossA s r x) (lossE s r)

/-- 在模型的筛素数均不超过截断值时，误差只依赖筛参数和两个有限乘积。 -/
theorem model_sieve (s : Finset ℕ) (y x T r : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ y) (hy : 2 ≤ y) (hT : 0 < T) (ht : T ≤ x) :
    discrepancy y x (model s x) (uniformWeight x) ≤ total y x T r s := by
  have hp := fun p h => (hs p h).1
  obtain ⟨hv,_,hm⟩ := density_bounds s hp
  have hm' : 0 ≤ major s := le_trans zero_le_one hm
  unfold total
  refine SieveBound.discrepancy_le hy hT ht (by positivity) (by unfold lossA; positivity)
    (by unfold lossE; positivity) (fun m _ => model_cap s hp x m) ?_
  intro d hd _
  have hd0 := (mem_Icc.mp (mem_filter.mp hd).1).1
  apply model_diff s r x d hd0
  intro p h
  refine ⟨hp p h,?_⟩
  intro hdv
  exact not_lt.mpr (hs p h).2 ((mem_filter.mp hd).2.2 p
    (Nat.mem_primeFactors.mpr ⟨hp p h,hdv, (show 0 < d from hd0).ne'⟩))

#print axioms model_diff
#print axioms model_sieve
end
end Brun
end OpenProblems.QEDM147


namespace OpenProblems.QEDM147.Brun
open Filter Real
noncomputable section

def L (x : ℕ) := Real.log x
def level (x : ℕ) := ⌈Real.exp ((L x) ^ (1/4 : ℝ) / 2)⌉₊
def depth (x : ℕ) := ⌈10 * Real.log (L x)⌉₊
def cutoff (x : ℕ) := ⌈Real.exp ((L x) ^ (9/10 : ℝ))⌉₊

theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_power_small (C : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x in atTop, C * (Real.log (L x))^k ≤ (L x)^s := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).const_mul_left C).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_L.eventually h,tendsto_L.eventually (eventually_gt_atTop 0)] with x hx hL
  simp only [Real.norm_eq_abs,Real.rpow_natCast,one_mul,
    abs_of_pos (Real.rpow_pos_of_pos hL s)] at hx
  exact le_trans (le_abs_self _) hx

theorem ceil_exp_log {t : ℝ} (ht : 0 ≤ t) :
    t ≤ Real.log (⌈Real.exp t⌉₊ : ℝ) ∧ Real.log (⌈Real.exp t⌉₊ : ℝ) ≤ t + 1 := by
  have h := Nat.le_ceil (Real.exp t)
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h0 := (Real.exp_pos t).trans_le h
  refine ⟨by simpa using Real.log_le_log (Real.exp_pos t) h, ?_⟩
  have ha : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos t).le]
  have hb := Real.log_le_log h0 ha
  rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne',Real.log_exp] at hb
  linarith [Real.log_two_lt_d9]

theorem cutoff_log : Tendsto (fun x => Real.log (cutoff x) / Real.log x) atTop (nhds 0) := by
  have hz : Tendsto (fun x => (L x) ^ (-(1/10:ℝ)) + 1 / L x) atTop (nhds 0) := by
    simpa only [Function.comp_apply,add_zero] using!
      ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/10 by norm_num)).comp tendsto_L).add
        (tendsto_L.const_div_atTop (1:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0)] with x hx
    exact div_nonneg ((show 0 ≤ (L x)^(9/10:ℝ) by positivity).trans
      (ceil_exp_log (t := (L x)^(9/10:ℝ)) (by positivity)).1) hx.le
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0)] with x hx
  refine (div_le_div_of_nonneg_right (ceil_exp_log (t := (L x)^(9/10:ℝ))
    (by positivity)).2 hx.le).trans_eq ?_
  rw [add_div, show -(1/10:ℝ) = 9/10-1 by norm_num,Real.rpow_sub hx,Real.rpow_one]

theorem depth_bounds :
    ∀ᶠ x in atTop, (depth x : ℝ) ≤ 11 * Real.log (L x) ∧
        (L x)^3 ≤ (2 : ℝ)^(depth x) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp tendsto_L).eventually (eventually_ge_atTop 1)] with x hx hl
  change 1 ≤ Real.log (L x) at hl
  constructor
  · unfold depth
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log (L x) by linarith)]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    have hh : 10 * Real.log (L x) ≤ (depth x : ℝ) := Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (depth x))
    linarith

theorem level_bounds :
    ∀ᶠ x in atTop, (L x)^2 ≤ (level x : ℝ) ∧
      (level x : ℝ) ≤ Real.sqrt x ∧
      Real.log (level x) ≤ (L x)^(1/4 : ℝ) ∧
      (L x)^(1/4 : ℝ) / 2 ≤ Real.log (level x) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 4),
    ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp tendsto_L).eventually
      (eventually_ge_atTop 2),
    log_power_small 4 1 (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop (0:ℕ)] with x hx hl hlog hx0
  change 2 ≤ (L x)^(1/4:ℝ) at hl
  rw [pow_one] at hlog
  have hp : 0 < L x := by linarith
  have hlev : 0 < (level x : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have hb : (L x)^(1/4:ℝ)/2 ≤ Real.log (level x) ∧
      Real.log (level x) ≤ (L x)^(1/4:ℝ)/2 + 1 := ceil_exp_log (by positivity)
  have hu : Real.log (level x) ≤ (L x)^(1/4:ℝ) := by linarith
  refine ⟨?_,?_,hu,hb.1⟩
  · apply (Real.log_le_log_iff (by positivity) hlev).mp
    rw [Real.log_pow]
    push_cast
    linarith
  · apply (Real.log_le_log_iff hlev (by positivity)).mp
    rw [Real.log_sqrt (Nat.cast_nonneg x)]
    refine hu.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L x)
      (show (1/4:ℝ) ≤ 1/2 by norm_num)).trans ?_)
    rw [←Real.sqrt_eq_rpow]
    change Real.sqrt (L x) ≤ L x / 2
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem cap_depth (B : ℝ) (hB : 0 < B) (s : ℕ → Finset ℕ)
    (hc : ∀ᶠ x in atTop, ((s x).card : ℝ) ≤ L x ^ B) :
    ∀ᶠ x in atTop, (((s x).card : ℝ) + 1)^(depth x) ≤ Real.sqrt (level x) := by
  filter_upwards [depth_bounds, level_bounds, hc,
    log_power_small (44 * (1+B)) 2 (show (0:ℝ) < 1/4 by norm_num),
    (Real.tendsto_log_atTop.comp tendsto_L).eventually (eventually_ge_atTop 1),
    tendsto_L.eventually (eventually_ge_atTop 1)] with x hd ht hc' he hl hx
  change 1 ≤ Real.log (L x) at hl
  have hh := Real.one_le_rpow hx hB.le
  have hlog : Real.log ((↑(s x).card : ℝ)+1) ≤ (1+B)*Real.log (L x) := by
    have h := Real.log_le_log (show (0:ℝ)<(↑(s x).card : ℝ)+1 by positivity)
      (show (↑(s x).card : ℝ)+1 ≤ 2 * L x ^ B by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by linarith)] at h
    linarith [Real.log_two_lt_d9]
  have hlev : 0 < (level x : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_sqrt hlev.le]
  have hm := mul_le_mul hd.1 hlog (Real.log_nonneg (by simp)) (by positivity)
  linarith only [hm,he,ht.2.2.2]

#print axioms cutoff_log
#print axioms depth_bounds
#print axioms level_bounds
#print axioms cap_depth
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Finset
noncomputable section

/-
前五个辅助引理移植自 Hughes v1.0.0 的 MellinPrimeLog721、MellinRegularEuler721。
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
原作者 Scott D. Hughes 等，Apache-2.0 许可详见 LICENSE。
本地修改包括调整命名空间、限制可见性及推广到任意有限素数集。
-/
private lemma factorial_exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith

private lemma factorial_log_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp

private theorem prime_log_sum_nat_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤ Real.log n + Real.log 4 := by
  have hlow : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) -
      Chebyshev.theta n ≤ Real.log (n.factorial : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, factorial_log_primes, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have h := mul_le_mul_of_nonneg_right (factorial_exponent_lower n p hp') hlog
    convert! h using 1; ring
  have hfac : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hupper : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left hupper hpos

private theorem tsum_negative_rpow_le (beta : ℝ) (hbeta : 0 < beta) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - beta)) ≤ 1 + 1 / beta := by
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  have hanti : AntitoneOn (fun r : ℝ => r ^ s) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by linarith)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun r : ℝ => r ^ s) 1
    (by simpa only [Nat.cast_one] using hanti)
    (by simpa only [Nat.cast_one] using
      integrableOn_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1))
    (by intro t ht; apply Real.rpow_nonneg; have := Set.mem_Ioi.mp ht; norm_num at this; linarith)
  simp only [Nat.cast_one] at ht
  rw [integral_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1)] at ht
  have hval : -(1 : ℝ) ^ (s + 1) / (s + 1) = 1 / beta := by
    rw [Real.one_rpow]
    have heq : s + 1 = -beta := by dsimp [s]; ring
    rw [heq]
    simp
  rw [hval] at ht
  have hfull := Real.summable_nat_rpow.mpr hs
  have hsplit := hfull.sum_add_tsum_nat_add 2
  calc
    _ = 1 + ∑' n : ℕ, (n + 2 : ℝ) ^ s := by
      rw [← hsplit]
      norm_num [sum_range_succ, Real.zero_rpow (by linarith : s ≠ 0), Nat.cast_add]
    _ ≤ 1 + 1 / beta := add_le_add le_rfl (by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using ht)

private theorem regular_euler_product_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (beta : ℝ) (hbeta : 0 < beta) :
    (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - beta))⁻¹) ≤ 1 + 1 / beta := by
  classical
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intro m n; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }

  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    hP
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := hasSum_subtype_iff_indicator.mp H
  have hcomp : ∀ n : ℕ, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n ≤ (n : ℝ) ^ s := by
    intro n
    by_cases hn : n ∈ Nat.factoredNumbers P
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) s
  calc
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s :=
      hasSum_le hcomp Hnat (Real.summable_nat_rpow.mpr hs).hasSum
    _ ≤ 1 + 1 / beta := tsum_negative_rpow_le beta hbeta

private theorem unshift_factor (p : ℕ) (hp : p.Prime) (b : ℝ) (hb : 0 < b) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤
      (1 - (p : ℝ) ^ (-1 - b))⁻¹ * Real.exp ((2*b) * (Real.log (p : ℝ) / p)) := by
  let u := (p : ℝ)⁻¹
  let v := (p : ℝ) ^ (-1 - b)
  let d := b * Real.log p
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog := Real.log_nonneg (by linarith : (1 : ℝ) ≤ p)
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hum : u ≤ 1/2 := by
    unfold u
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have h1 : 0 < 1-u := by linarith
  have h2 : 0 < 1-v := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  have he : v = u * Real.exp (-d) := by
    unfold v u d
    rw [← Real.rpow_neg_one, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0, ← Real.exp_add]
    congr 1
    ring
  have hj := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) hu
  rw [← he] at hj
  have ha : (u-v) / (1-u) ≤ (2*b) * (Real.log (p : ℝ) / p) := by
    rw [div_le_iff₀ h1]
    calc
      _ ≤ u * d := by linarith
      _ ≤ 2 * u * d * (1-u) := by
        linarith only [mul_nonneg (mul_nonneg hu hd) (by linarith : 0 ≤ 1-2*u)]
      _ = _ := by unfold d u; ring
  have hr : (1-v)/(1-u) ≤ Real.exp ((2*b) * (Real.log (p : ℝ) / p)) := by
    calc
      _ = (u-v)/(1-u) + 1 := by field_simp; ring
      _ ≤ _ := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ha)
  change (1-u)⁻¹ ≤ (1-v)⁻¹ * _
  calc
    _ = (1-v)⁻¹ * ((1-v)/(1-u)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr h2.le)

/-- 对任意由不超过 w 的素数组成的集合，筛密度倒数至多按对数增长。 -/
theorem density_inv_le {s : Finset ℕ} {w : ℕ} (hw : 2 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (density s)⁻¹ ≤ 12 * (1 + Real.log (w : ℝ)) := by
  have hPr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ w by omega) : (1 : ℝ) ≤ w)
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  let L := Real.log w + Real.log 4
  let b := 1 / (2*L)
  have hL : 0 < L := by unfold L; linarith
  have hb : 0 < b := by unfold b; positivity
  have hsum : (∑ p ∈ s, Real.log (p : ℝ) / p) ≤ L := by
    refine le_trans ?_ (prime_log_sum_nat_le w (by omega))
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2, (hs p hp).1⟩
    · intro p hp _
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
  have he : 2*b*(∑ p ∈ s, Real.log (p : ℝ) / p) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*b)).trans_eq ?_
    unfold b
    field_simp
  have hreg : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ) ^ (-1 - b))⁻¹ := by
    apply prod_nonneg
    intro p hp
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (hPr p hp).one_lt : (1 : ℝ) < p)
      (show -1 - b < 0 by linarith)
    exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
  calc
    _ = ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ := by rw [density, prod_inv_distrib]
    _ ≤ ∏ p ∈ s, ((1 - (p : ℝ) ^ (-1-b))⁻¹ *
        Real.exp ((2*b) * (Real.log (p : ℝ) / p))) := by
      apply prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hPr p hp).one_lt : (1 : ℝ) < p)).le)
      exact fun p hp => unshift_factor p (hPr p hp) b hb
    _ = (∏ p ∈ s, (1 - (p : ℝ) ^ (-1-b))⁻¹) *
        Real.exp ((2*b) * ∑ p ∈ s, Real.log (p : ℝ) / p) := by
      rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
    _ ≤ (1+1/b) * 3 := mul_le_mul (regular_euler_product_le s hPr b hb)
      ((Real.exp_le_exp.mpr he).trans (by linarith [Real.exp_one_lt_d9]))
      (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      have h4' : Real.log 4 ≤ 1.5 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      unfold b L
      rw [one_div_one_div]
      linarith

/-- 误差中的增权乘积由筛密度倒数的平方控制。 -/
theorem major_le_density_inv_sq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    major s ≤ ((density s)⁻¹)^2 := by
  rw [major, density, ← prod_inv_distrib, ← prod_pow]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  have hi := inv_lt_one_of_one_lt₀ (by exact_mod_cast (hs p hp).one_lt : (1 : ℝ) < p)
  have h : 1 + (p : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [← one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ (sub_pos.mpr hi)]
    nlinarith [sq_nonneg (p : ℝ)⁻¹]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (p : ℝ)⁻¹]

theorem major_le {s : Finset ℕ} {w : ℕ} (hw : 2 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    major s ≤ (12 * (1 + Real.log (w : ℝ)))^2 :=
  (major_le_density_inv_sq (s := s) (fun p hp => (hs p hp).1)).trans
    (pow_le_pow_left₀ (inv_nonneg.mpr (density_bounds s (fun p hp => (hs p hp).1)).1.le)
      (density_inv_le hw hs) 2)

#print axioms density_inv_le
#print axioms major_le_density_inv_sq
#print axioms major_le
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Filter
noncomputable section

/-- 模型只需满足的逐点增长条件。这里 L = log x。 -/
def Parameters (y x T r : ℕ) (s : Finset ℕ) : Prop :=
  let L := Real.log x
  0 < density s ∧ (density s)⁻¹ ≤ L ^ (1 / 10 : ℝ) ∧
  0 ≤ major s ∧ major s ≤ L ^ (1 / 5 : ℝ) ∧
  L^2 ≤ (T : ℝ) ∧ (T : ℝ) ≤ Real.sqrt x ∧
  Real.log T ≤ L ^ (1 / 4 : ℝ) ∧
  ((s.card : ℝ) + 1)^r ≤ Real.sqrt T ∧
  L ^ 3 ≤ (2 : ℝ)^r ∧ L ^ (9 / 10 : ℝ) ≤ Real.log y

set_option maxRecDepth 4096 in
/-- 分别估计小除数取整、截断误差、以及大除数的两个尾项。 -/
private theorem bound_powers {X z V A D C M U P Q : ℝ}
    (hz : 1 ≤ z) (hX : 0 < X) (hV : 0 < V)
    (hD : 0 < D) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (ha : A ≤ X / V) (hd : D ≤ z^2) (hc : C ≤ Real.sqrt V)
    (hm : M ≤ z^4) (hu : z^60 ≤ U) (hp : P ≤ z^5) (hq : z^18 ≤ Q)
    (hv : z^20 ≤ Real.sqrt V) (hx : V^2 ≤ X) :
    A * (C * (D / X)) + M / U * D * (1 + z^20) +
      (V + 4 * X * (1 + z^20) / Q^2 * (1 + P)) * (D / X) ≤ 20 / z^9 := by
  have hz0 : 0 < z := by linarith
  have hu0 : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hL : 1 + z^20 ≤ 2 * z^20 := by linarith [one_le_pow₀ hz (n := 20)]
  have hP' : 1 + P ≤ 2 * z^5 := by linarith [one_le_pow₀ hz (n := 5)]
  have hz11 : z^11 ≤ Real.sqrt V :=
    (pow_le_pow_right₀ hz (show 11 ≤ (20 : ℕ) by decide)).trans hv
  have hv1 : 1 ≤ Real.sqrt V := (one_le_pow₀ hz (n := 11)).trans hz11
  have h1 : A * (C * (D / X)) ≤ 1 / z^9 := by
    calc
      _ ≤ (X / V) * (Real.sqrt V * (z^2 / X)) := by gcongr
      _ = z^2 / Real.sqrt V := by
        have hs : 0 < Real.sqrt V := by linarith
        field_simp
        rw [Real.sq_sqrt hV.le]
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
        exact hz11
  have h2 : M / U * D * (1 + z^20) ≤ 2 / z^9 := by
    calc
      _ ≤ z^4 / z^60 * z^2 * (2 * z^20) :=
        mul_le_mul (mul_le_mul (div_le_div₀ (by positivity : 0 ≤ z^4) hm (by positivity : 0 < z^60) hu) hd
          hD.le (by positivity)) hL (by positivity) (by positivity)
      _ = 2 / z^34 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hz (by decide))
  have h3 : V * (D / X) ≤ 1 / z^9 := by
    have hv' : z^11 ≤ V := hz11.trans
      ((le_mul_of_one_le_right (Real.sqrt_nonneg _) hv1).trans_eq (Real.mul_self_sqrt hV.le))
    calc
      _ ≤ V * (z^2 / V^2) := by gcongr
      _ = z^2 / V := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ hV (by positivity),one_mul,← pow_add]
        exact hv'
  have h4 : 4 * X * (1 + z^20) / Q^2 * (1 + P) * (D / X) ≤ 16 / z^9 := by
    calc
      _ ≤ 4 * X * (2 * z^20) / (z^18)^2 * (2 * z^5) * (z^2 / X) := by gcongr
      _ = _ := by field_simp; ring
  rw [add_mul V]
  exact (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by ring)

/-- 采用二十分之一次幂为单位，将所有指数化成自然数。 -/
theorem total_bound {y x T r : ℕ} {s : Finset ℕ} (hx : 0 < x)
    (hL : 1 ≤ Real.log x) (h : Parameters y x T r s) :
    0 ≤ total y x T r s ∧ total y x T r s ≤ 20 / Real.log x ^ (9 / 20 : ℝ) := by
  obtain ⟨hD,hd,hM,hm,hT,ht,hp,hc,hu,hq⟩ := h
  have hl : 0 < Real.log x := by linarith
  have hV : (1 : ℝ) ≤ T := (one_le_pow₀ hL).trans hT
  have hV0 : (0 : ℝ) < T := by linarith
  have hP := Real.log_nonneg hV
  have hX : (0 : ℝ) < x := by positivity
  have ha : ((x / T : ℕ) : ℝ) ≤ (x : ℝ) / T :=
    (le_div_iff₀ hV0).mpr (by exact_mod_cast Nat.div_mul_le_self x T)
  let z := Real.log x ^ (1 / 20 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hL (by norm_num)
  have p (n : ℕ) : z ^ n = Real.log x ^ ((1 / 20 : ℝ) * n) :=
    (Real.rpow_mul_natCast hl.le _ _).symm
  have e20 : z^20 = Real.log x := by rw [p]; norm_num
  have hd' : (density s)⁻¹ ≤ z^2 := by
    rw [p,show (1 / 20 : ℝ) * ↑(2 : ℕ) = 1/10 by norm_num]
    exact hd
  have hm' : major s ≤ z^4 := by
    rw [p,show (1 / 20 : ℝ) * ↑(4 : ℕ) = 1/5 by norm_num]
    exact hm
  have hp' : Real.log T ≤ z^5 := by
    rw [p,show (1 / 20 : ℝ) * ↑(5 : ℕ) = 1/4 by norm_num]
    exact hp
  have hq' : z^18 ≤ Real.log y := by
    rw [p,show (1 / 20 : ℝ) * ↑(18 : ℕ) = 9/10 by norm_num]
    exact hq
  have hu' : z^60 ≤ (2 : ℝ)^r := by rw [show 60 = 20 * 3 by decide,pow_mul,e20]; exact hu
  have hv' : z^20 ≤ Real.sqrt T := by rw [e20]; exact (Real.le_sqrt hl.le hV0.le).mpr hT
  have ht' : (T : ℝ)^2 ≤ x := (Real.le_sqrt hV0.le hX.le).mp ht
  unfold total SieveBound.bound SieveBound.factor lossA lossE
  constructor
  · positivity
  have h' := bound_powers hz hX hV0
    (inv_pos.mpr hD) (show 0 ≤ ((s.card : ℝ) + 1)^r by positivity)
    hP ha hd' hc hm' hu' hp' hq' hv' ht'
  rw [e20,p 9,show (1 / 20 : ℝ) * ↑(9 : ℕ) = 9/20 by norm_num] at h'
  exact h'

/-- 参数满足上述增长条件时，总筛误差趋于零。 -/
theorem total_tendsto (Y T r : ℕ → ℕ) (s : ℕ → Finset ℕ)
    (h : ∀ᶠ x in atTop, Parameters (Y x) x (T x) (r x) (s x)) :
    Tendsto (fun x => total (Y x) x (T x) (r x) (s x)) atTop (nhds 0) := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun x : ℕ => 20 / Real.log x ^ (9 / 20 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9 / 20)).comp hl)
  have hm := ((eventually_gt_atTop (0 : ℕ)).and ((hl.eventually_ge_atTop 1).and h)).mono
    (fun _ hx => total_bound hx.1 hx.2.1 hx.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (hm.mono fun _ hx => hx.1) (hm.mono fun _ hx => hx.2)

#print axioms total_bound
#print axioms total_tendsto
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Filter Real Finset
noncomputable section

def smallPrimes (B : ℝ) (x : ℕ) : Finset ℕ := (Icc 1 ⌊L x ^ B⌋₊).filter Nat.Prime

theorem small_spec {B : ℝ} {x p : ℕ} (h : p ∈ smallPrimes B x) :
    p.Prime ∧ p ≤ ⌊L x ^ B⌋₊ :=
  ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩

theorem small_mass {B : ℝ} (hB : 0 < B) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in atTop, (density (smallPrimes B x))⁻¹ ≤ L x ^ a := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop hB).comp tendsto_L).eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp tendsto_L).eventually (eventually_ge_atTop 1),
    log_power_small (12 * (1 + B)) 1 ha] with x hx h hl hm
  change 2 ≤ L x ^ B at h
  change 1 ≤ Real.log (L x) at hl
  have h₂ : 2 ≤ ⌊L x ^ B⌋₊ := Nat.le_floor (by simpa using h)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (show 0 < ⌊L x ^ B⌋₊ by omega))
    (Nat.floor_le (show 0 ≤ L x ^ B by positivity))
  rw [Real.log_rpow hx] at hlog
  refine (density_inv_le h₂ (s := smallPrimes B x) (fun _ h' => small_spec h')).trans ?_
  rw [pow_one] at hm
  linarith

theorem small_card {B : ℝ} :
    ∀ᶠ x in atTop, ((smallPrimes B x).card : ℝ) ≤ L x ^ B := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0)] with x hx
  have h : (smallPrimes B x).card ≤ ⌊L x ^ B⌋₊ := by
    simpa [smallPrimes,Nat.card_Icc] using (card_filter_le (Icc 1 ⌊L x ^ B⌋₊) Nat.Prime)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem cutoff_dominates (B : ℝ) :
    ∀ᶠ x in atTop, L x ^ B ≤ (cutoff x : ℝ) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    log_power_small B 1 (show (0:ℝ) < 9/10 by norm_num)] with x hx h
  rw [pow_one] at h
  rw [Real.rpow_def_of_pos hx,mul_comm]
  exact (Real.exp_le_exp.mpr h).trans (Nat.le_ceil _)

theorem cutoff_large : ∀ᶠ x in atTop, 2 ≤ cutoff x := by
  filter_upwards [cutoff_dominates 1,tendsto_L.eventually_ge_atTop 2] with x hx h
  rw [Real.rpow_one] at hx
  exact_mod_cast h.trans hx

theorem small_prime {B : ℝ} {x : ℕ} : ∀ p ∈ smallPrimes B x, p.Prime :=
  fun _ h => (small_spec h).1

theorem params {B : ℝ} (hB : 0 < B) :
    ∀ᶠ x in atTop, Parameters (cutoff x) x (level x) (depth x) (smallPrimes B x) := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    small_mass hB (show (0:ℝ) < 1/10 by norm_num), level_bounds,
    depth_bounds, cap_depth B hB (smallPrimes B) small_card] with x hx hd ht hr hc
  obtain ⟨hp,_,hm⟩ := density_bounds _ (small_prime (x := x) (B := B))
  refine ⟨hp,hd,le_trans zero_le_one hm,?_,ht.1,ht.2.1,ht.2.2.1,hc,hr.2,
    (ceil_exp_log (t := L x^(9/10:ℝ)) (by positivity)).1⟩
  refine (major_le_density_inv_sq small_prime).trans
    ((pow_le_pow_left₀ (by positivity) hd 2).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hx.le,show (1/10:ℝ) * ↑(2:ℕ) = 1/5 by norm_num]
  rfl

def weight (B : ℝ) (x : ℕ) := model (smallPrimes B x) x

/-- 筛素数的上限可以是 log x 的任意固定正次幂。 -/
theorem sieve_zero {B : ℝ} (hB : 0 < B) :
    Tendsto (fun x => discrepancy (cutoff x) x (weight B x) (uniformWeight x))
      atTop (nhds 0) := by
  have h := total_tendsto cutoff level depth (smallPrimes B) (params hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun x => sum_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [level_bounds,cutoff_dominates B,cutoff_large,
    tendsto_L.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with x ht hb hy hx hx'
  have htx : 1 ≤ level x := by
    have h' := (one_le_pow₀ hx (n := 2)).trans ht.1
    exact_mod_cast h'
  have htx' : level x ≤ x := by
    have hu : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ x by exact_mod_cast hx']⟩
    exact_mod_cast ht.2.1.trans hu
  apply model_sieve _ _ _ _ _ _ hy htx htx'
  intro p hp
  exact ⟨(small_spec hp).1,(small_spec hp).2.trans (Nat.floor_le_of_le hb)⟩

#print axioms small_mass
#print axioms params
#print axioms sieve_zero
end
end OpenProblems.QEDM147.Brun


namespace OpenProblems.QEDM147.Brun
open Finset
noncomputable section

/-- 对数端点为 t 和 16t 的素数区间，左开右闭。 -/
def intervalPrimes (t : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (16*t)⌋₊).filter (fun p => Nat.Prime p ∧ Real.exp t < (p : ℝ))

theorem mem_intervalPrimes {p : ℕ} {t : ℝ} :
    p ∈ intervalPrimes t ↔ p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (16*t) := by
  rw [intervalPrimes, mem_filter, mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1.2⟩, fun h => ⟨⟨h.1.one_le,h.2.2⟩,h.1,h.2.1⟩⟩

theorem intervalPrimes_disjoint {t u : ℝ} (h : 16*t ≤ u) :
    Disjoint (intervalPrimes t) (intervalPrimes u) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  exact (mem_intervalPrimes.mp hp').2.1.not_ge
    ((mem_intervalPrimes.mp hp).2.2.trans (Real.exp_le_exp.mpr h))

private theorem prime_log_sum_nat_lower (n : ℕ) (hn : 1 ≤ n) :
    (Real.log n - 1) / 2 ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (n : ℝ) * Real.log n - Real.log n.factorial ≤ n := by
    have h := Real.log_le_log (by positivity)
      (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n)
    rwa [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
  have hu : Real.log (n.factorial : ℝ) ≤
      2 * (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) := by
    rw [factorial_log_primes, mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hpd : p * n.factorial.factorization p ≤ 2 * n := by
      have he := Nat.sub_one_mul_factorization_factorial (n := n) hp'
      calc
        _ ≤ 2 * (p-1) * n.factorial.factorization p :=
          Nat.mul_le_mul_right _ (by have := hp'.two_le; omega)
        _ ≤ _ := by rw [mul_assoc, he]; omega
    have hv : (n.factorial.factorization p : ℝ) ≤ 2 * (n : ℝ) / p := by
      rw [le_div_iff₀ hp0, mul_comm]
      exact_mod_cast hpd
    have hlog := Real.log_nonneg (by exact_mod_cast hp'.one_le : (1 : ℝ) ≤ p)
    exact (mul_le_mul_of_nonneg_right hv hlog).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ hn'
  linarith

private theorem log_floor_exp_bounds (u : ℝ) (hu : 0 ≤ u) :
    1 ≤ ⌊Real.exp u⌋₊ ∧ u - 1 ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) ∧
      Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ u := by
  have h := Real.one_le_exp_iff.mpr hu
  have hn : 1 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by simpa using h)
  have hn' : (1 : ℝ) ≤ ⌊Real.exp u⌋₊ := by exact_mod_cast hn
  have hp : (0 : ℝ) < ⌊Real.exp u⌋₊ := by linarith
  have he : Real.exp u ≤ 2 * (⌊Real.exp u⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.exp u)]
  refine ⟨hn,?_,?_⟩
  · have hl := Real.log_le_log (Real.exp_pos u) he
    rw [Real.log_exp, Real.log_mul (by norm_num) hp.ne'] at hl
    linarith [Real.log_two_lt_d9]
  · simpa only [Real.log_exp] using Real.log_le_log hp (Nat.floor_le (Real.exp_pos u).le)

/-- 用阶乘的素因子分解控制区间中素数的倒数和，界与区间位置无关。 -/
theorem band_bounds (t : ℝ) (ht : 2 ≤ t) :
    1/8 ≤ (∑ p ∈ intervalPrimes t, (p : ℝ)⁻¹) ∧
      (∑ p ∈ intervalPrimes t, (p : ℝ)⁻¹) ≤ 64 := by
  let m := ⌊Real.exp t⌋₊
  let n := ⌊Real.exp (16*t)⌋₊
  have hm : m ≤ n := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hsub : Nat.primesLE m ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp1.trans hm,hp2⟩
  have he : intervalPrimes t = Nat.primesLE n \ Nat.primesLE m := by
    ext p
    rw [mem_intervalPrimes, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    unfold m n
    rw [Nat.le_floor_iff (Real.exp_pos _).le, Nat.le_floor_iff (Real.exp_pos _).le]
    constructor
    · rintro ⟨hp,hl,hr⟩
      exact ⟨⟨hr,hp⟩,fun h => hl.not_ge h.1⟩
    · rintro ⟨⟨hr,hp⟩,hn⟩
      exact ⟨hp,lt_of_not_ge (fun h => hn ⟨h,hp⟩),hr⟩
  have hs : (∑ p ∈ intervalPrimes t, Real.log (p : ℝ) / p) =
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) -
      (∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) / p) := by
    rw [he, sum_sdiff_eq_sub hsub]
  obtain ⟨hm1,_,hmu⟩ := log_floor_exp_bounds t (by linarith)
  obtain ⟨hn1,hnl,hnu⟩ := log_floor_exp_bounds (16*t) (by linarith)
  have hml : 0 ≤ ∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) / p := by
    apply sum_nonneg
    intro p hp
    have hp1 := (Nat.prime_of_mem_primesLE hp).one_le
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) (Nat.cast_nonneg _)
  have hl : t * (∑ p ∈ intervalPrimes t, (p : ℝ)⁻¹) ≤
      ∑ p ∈ intervalPrimes t, Real.log (p : ℝ) / p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have h := Real.log_lt_log (Real.exp_pos t) (mem_intervalPrimes.mp hp).2.1
    rw [Real.log_exp] at h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h.le (by positivity)
  have hu : (∑ p ∈ intervalPrimes t, Real.log (p : ℝ) / p) ≤
      16*t * (∑ p ∈ intervalPrimes t, (p : ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := mem_intervalPrimes.mp hp
    have h := Real.log_le_log (Nat.cast_pos.mpr hp'.1.pos) hp'.2.2
    rw [Real.log_exp] at h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have ht0 : 0 < t := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ ht0
    linarith only [ht, hu, hs, h4, hnl, hmu, prime_log_sum_nat_lower n hn1,
      prime_log_sum_nat_le m hm1]
  · apply le_of_mul_le_mul_left _ ht0
    linarith only [ht, hl, hs, h4, hnu, hml, prime_log_sum_nat_le n hn1]

#print axioms intervalPrimes_disjoint
#print axioms band_bounds
end
end OpenProblems.QEDM147.Brun
