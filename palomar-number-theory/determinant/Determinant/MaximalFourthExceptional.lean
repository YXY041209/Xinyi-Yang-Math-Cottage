module

public import Determinant.FrozenFourthExceptional
public import Determinant.MaximalFourthMean

@[expose] public section

open Finset
namespace MobiusDeterminant

/-- One exceptional set for all frozen cutoffs and all bounded real row
weights. Outside this set the bound has leading constant one. -/
theorem maximal_fourth_exceptional (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∃ bad : Finset ℕ,
      bad ⊆ Ico (T^2) ((2*T)^2) ∧ (bad.card:ℝ)≤C*(T:ℝ)^(2-64*ε+η) ∧
      ∀ N ∈ Ico (T^2) ((2*T)^2), N∉bad → ∀ D : ℕ, 1≤D → D^64≤N^17 →
        ∀ β : ℕ → ℝ, (∀ r, |β r|≤1) →
          |frozenValue w N D β|≤(N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) := by
  classical
  let δ := min (ε/2) (η/57)
  let k : ℝ := 28
  let p := 3+4*ε+(ε-δ)*k
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hdε : δ<ε := (min_le_left _ _).trans_lt (by linarith)
  have hdη : δ≤η/57 := min_le_right _ _
  have hk : 0<k := by norm_num [k]
  have hp : 0<p := by dsimp only [p]; have := sub_pos.mpr hdε; positivity
  have hexp : 8+δ ≤ 2-64*ε+η+2*p := by
    dsimp only [p,k]; linarith
  obtain ⟨A,hA,HA⟩ := fourth_row_total w hw hδ
  obtain ⟨M,hM,HM⟩ := maximal_fourth_mean w hw δ hδ
  let C := A^k * (M * (2:ℝ)^(8+δ))
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro T hT
  have hT1 : 1≤(T:ℝ) := by exact_mod_cast hT
  have hT0 : 0<(T:ℝ) := by linarith
  let Ds : Finset ℕ := Icc 1 (2*T)
  let I : Finset ℕ := Ico (T^2) ((2*T)^2)
  let bad : Finset ℕ := I.filter (fun (N : ℕ) => ∃ D ∈ Ds,
    (N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) < frozenRowTotal w N D)
  let V := (T:ℝ)^(2*p)
  have hsel (N : ℕ) : ∃ D : ℕ, N∈bad → D∈Ds ∧
      (N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) < frozenRowTotal w N D := by
    by_cases h : N∈bad
    · obtain ⟨D,hD,hgt⟩ := (mem_filter.mp h).2
      exact ⟨D,fun _ => ⟨hD,hgt⟩⟩
    · exact ⟨1,fun hn => (h hn).elim⟩
  choose D hDsel using hsel
  let energy := fun N => (frozenRowTotal w N (D N))^4
  have hV : 0<V := Real.rpow_pos_of_pos hT0 _
  have hcost (N : ℕ) (hn : N∈bad) : V≤A^k*energy N := by
    obtain ⟨hD,hgt⟩ := hDsel N hn
    have hI := (mem_filter.mp hn).1
    have hn1 : 1≤N := (Nat.one_le_pow _ _ hT).trans (mem_Ico.mp hI).1
    have hnp : 0<(N:ℝ) := by exact_mod_cast hn1
    have hdp : 0<(D N:ℝ) := by exact_mod_cast (mem_Icc.mp hD).1
    have htN : (T:ℝ)^2≤(N:ℝ) := by exact_mod_cast (mem_Ico.mp hI).1
    have hN := Real.rpow_le_rpow (sq_nonneg _) htN hp.le
    rw [←Real.rpow_natCast_mul hT0.le] at hN
    push_cast at hN
    apply hN.trans
    have hc := fourth_violation hnp hdp hA hk.le hgt (HA N (D N) hn1)
    rw [show -((7:ℝ)/2-k/8)=0 by norm_num [k],Real.rpow_zero,one_mul] at hc
    exact hc
  have hcard : (bad.card:ℝ)*V ≤ C*(T:ℝ)^(8+δ) := by
    calc
      _ = ∑ _n ∈ bad, V := by simp
      _ ≤ ∑ n ∈ bad, A^k*energy n := sum_le_sum hcost
      _ = A^k * ∑ n ∈ bad, energy n := (mul_sum ..).symm
      _ ≤ A^k * ∑ n ∈ range ((2*T)^2), energy n := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA.le _)
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
        · intro n _ _; dsimp only [energy]; positivity
      _ ≤ A^k * (M*((2*T:ℕ):ℝ)^(8+δ)) :=
        mul_le_mul_of_nonneg_left (HM (2*T) D (by omega)) (Real.rpow_nonneg hA.le _)
      _ = _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hT0.le]
        dsimp only [C]
        ring
  refine ⟨bad,filter_subset ..,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hV
    apply hcard.trans
    dsimp only [V]
    rw [mul_assoc C,←Real.rpow_add hT0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 hexp)
      (by dsimp only [C]; positivity)
  · intro N hN hnb D hD hcut β hβ
    have hN1 : 1≤N := (Nat.one_le_pow _ _ hT).trans (mem_Ico.mp hN).1
    have hr := frozen_cutoff_le_sqrt hN1 hcut
    have hsq : Real.sqrt (N:ℝ)≤((2*T:ℕ):ℝ) := Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg _,by exact_mod_cast (mem_Ico.mp hN).2.le⟩
    have hDs : D∈Ds := mem_Icc.mpr ⟨hD,Nat.cast_le.mp (hr.trans hsq)⟩
    apply (frozenValue_bound_iff_rows w N D _).mpr _ β hβ
    exact le_of_not_gt (fun h => hnb (mem_filter.mpr ⟨hN,D,hDs,h⟩))


end MobiusDeterminant
