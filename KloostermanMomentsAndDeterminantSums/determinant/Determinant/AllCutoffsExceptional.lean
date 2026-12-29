module

public import Determinant.RestrictedExceptional

@[expose] public section

open Finset
namespace MobiusDeterminant

/-- 当 m ≤ L 时，截断 D 与 min D L 收入完全相同的约数。 -/
lemma cutoff_cap (m D L : ℕ) (hm : m ≤ L) :
    m.divisors.filter (fun d => d ≤ D) =
    m.divisors.filter (fun d => d ≤ min D L) := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, le_min_iff]
  constructor
  · rintro ⟨⟨hd, hn⟩, h⟩
    exact ⟨⟨hd,hn⟩,h,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hm⟩
  · exact fun h => ⟨h.1,h.2.1⟩

lemma value_cap (w : Fin 4 → ℝ → ℝ) (N D L : ℕ) (β : ℕ → ℝ)
    (hL : ⌊Real.sqrt (N:ℝ)⌋₊ ≤ L) :
    frozenValue w N D β = frozenValue w N (min D L) β := by
  unfold frozenValue
  dsimp only
  apply sum_congr rfl
  intro mr hmr
  have hm := (mem_Icc.mp (mem_product.mp (mem_filter.mp hmr).1).1).2
  rw [cutoff_cap mr.1 D L (hm.trans hL)]

/-- 受限均方所给的同一个例外集可用于所有正整数截断。 -/
theorem all_cutoffs_exceptional (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∃ bad : Finset ℕ,
      bad ⊆ Ico (T^2) ((2*T)^2) ∧ (bad.card:ℝ)≤C*(T:ℝ)^(1-32*ε+η) ∧
      ∀ N ∈ Ico (T^2) ((2*T)^2), N∉bad → ∀ D : ℕ, 1≤D →
        ∀ β : ℕ → ℝ, (∀ r, |β r|≤1) →
          |frozenValue w N D β|≤(N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) := by
  classical
  let δ := min (ε/2) (η/29)
  let z := 32*ε-29*δ
  let p := 3+δ+z
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hdε : δ≤ε/2 := min_le_left _ _
  have hdη : δ≤η/29 := min_le_right _ _
  have hz : 0<z := by dsimp only [z]; linarith
  have hp : 0<p := by dsimp only [p]; positivity
  obtain ⟨A,hA,HA⟩ := fourth_row_total w hw hδ
  obtain ⟨M,hM,HM⟩ := restricted_determinant_mean w hw δ hδ
  let c := A^14 * M * (2:ℝ)^(3+δ)
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨C,hC,HC⟩ := restricted_absorption c z hc hz
  refine ⟨C,hC,?_⟩
  intro T hT
  have hT1 : 1≤(T:ℝ) := by exact_mod_cast hT
  have hT0 : 0<(T:ℝ) := by linarith
  let Ds : Finset ℕ := Icc 1 (2*T)
  let I : Finset ℕ := Ico (T^2) ((2*T)^2)
  let bad : Finset ℕ := I.filter (fun (N : ℕ) => ∃ D ∈ Ds,
    (N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) < frozenRowTotal w N D)
  have hsel (N : ℕ) : ∃ D : ℕ, N∈bad → D∈Ds ∧
      (N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) < frozenRowTotal w N D := by
    by_cases h : N∈bad
    · obtain ⟨D,hD,hgt⟩ := (mem_filter.mp h).2
      exact ⟨D,fun _ => ⟨hD,hgt⟩⟩
    · exact ⟨1,fun hn => (h hn).elim⟩
  choose D hDsel using hsel
  have hsub : bad ⊆ range ((2*T)^2) :=
    fun _ hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
  have hcost (N : ℕ) (hn : N∈bad) :
      (T:ℝ)^p ≤ A^14*(frozenRowTotal w N (D N))^2 := by
    obtain ⟨hD,hgt⟩ := hDsel N hn
    have hI := (mem_filter.mp hn).1
    have hn1 : 1≤N := (Nat.one_le_pow _ _ hT).trans (mem_Ico.mp hI).1
    have hnp : 0<(N:ℝ) := by exact_mod_cast hn1
    have hdp : 0<(D N:ℝ) := by exact_mod_cast (mem_Icc.mp hD).1
    have htN : (T:ℝ)^2≤(N:ℝ) := by exact_mod_cast (mem_Ico.mp hI).1
    have hN := Real.rpow_le_rpow (sq_nonneg _) htN hp.le
    rw [←Real.rpow_natCast_mul hT0.le] at hN
    push_cast at hN
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [←Real.rpow_mul_natCast hT0.le]
    push_cast
    rw [mul_comm p]
    apply hN.trans
    have hn4 := fourth_violation hnp hdp hA (by norm_num : (0:ℝ)≤28) hgt (HA N (D N) hn1)
    rw [show -((7:ℝ)/2-28/8)=0 by norm_num,Real.rpow_zero,one_mul,
      show 3+4*ε+(ε-δ)*28=p by dsimp only [p,z]; ring] at hn4
    apply hn4.trans_eq
    rw [show (28:ℝ) = ((28:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    ring
  have hb : (bad.card:ℝ)*(T:ℝ)^z ≤ c*(2*(T:ℝ)+bad.card) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(T:ℝ)^(3+δ))
    calc
      _ = ∑ _n∈bad, (T:ℝ)^p := by
        rw [sum_const,nsmul_eq_mul,mul_assoc,←Real.rpow_add hT0]
        dsimp only [p]; rw [add_comm z]
      _ ≤ ∑ n∈bad, A^14*(frozenRowTotal w n (D n))^2 := sum_le_sum hcost
      _ = A^14*∑ n∈bad, (frozenRowTotal w n (D n))^2 := (mul_sum ..).symm
      _ ≤ A^14*(M*((2*T:ℕ):ℝ)^(3+δ)*(((2*T:ℕ):ℝ)+bad.card)) :=
        mul_le_mul_of_nonneg_left (HM (2*T) (by omega) bad hsub D) (by positivity)
      _ = _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hT0.le]
        dsimp only [c]; ring
  refine ⟨bad,filter_subset ..,?_,?_⟩
  · have ht : (bad.card:ℝ) ≤ 4*(T:ℝ)^2 := by
      have ht' : bad.card≤(2*T)^2 := (card_le_card hsub).trans_eq (card_range _)
      apply (Nat.cast_le.mpr ht').trans_eq
      push_cast; ring
    apply (HC (T:ℝ) bad.card hT1 (Nat.cast_nonneg _) ht hb).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_le hT1
    dsimp only [z]; linarith
  · intro N hN hnb D hD β hβ
    have hsq : Real.sqrt (N:ℝ)≤((2*T:ℕ):ℝ) := Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg _,by exact_mod_cast (mem_Ico.mp hN).2.le⟩
    have hDs : min D (2*T) ∈ Ds := mem_Icc.mpr ⟨by omega, min_le_right ..⟩
    rw [value_cap w N D (2*T) β (Nat.floor_le_of_le hsq)]
    have hgood : frozenRowTotal w N (min D (2*T)) ≤
        (N:ℝ)^(3/4+ε)*((min D (2*T):ℕ):ℝ)^(7/8:ℝ) :=
      le_of_not_gt (fun h => hnb (mem_filter.mpr ⟨hN,_,hDs,h⟩))
    refine le_trans ((frozenValue_bound_iff_rows w N (min D (2*T)) _).mpr hgood β hβ) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (min_le_left ..)) (by norm_num))
      (by positivity)

end MobiusDeterminant
