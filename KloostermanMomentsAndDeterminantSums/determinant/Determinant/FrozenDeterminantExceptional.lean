module

public import Determinant.FrozenDeterminantMean
public import Determinant.MiddleFrozenTransfer

@[expose] public section

open Finset

namespace MobiusDeterminant

/-- The exact worst possible absolute discrepancy over bounded real row weights. -/
noncomputable def frozenRowTotal (w : Fin 4 → ℝ → ℝ) (N D : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊Real.sqrt (N:ℝ)⌋₊, |frozenRow w N D r|

theorem frozenRowTotal_nonneg (w : Fin 4 → ℝ → ℝ) (N D : ℕ) : 0≤frozenRowTotal w N D :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem mean_all_row_weights (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ T D : ℕ, 1≤T →
      (∑ N ∈ range (T^2), (frozenRowTotal w N D)^2) ≤ C*(T:ℝ)^(5+δ) := by
  obtain ⟨M,hM,HM⟩ := frozen_row_det_sample w hw (δ/2) (by positivity)
  refine ⟨M^2,by positivity,?_⟩
  intro T D hT
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  let X := T^2
  let R := Icc 1 T
  let G := fun (r N : ℕ) => ((|frozenRow w N D r|:ℝ):ℂ)
  have hg (r : ℕ) : ‖detSample X (G r)‖=‖detSample X (fun N => (frozenRow w N D r:ℂ))‖ := by
    apply le_antisymm
    · simpa only [one_mul] using detSample_dominate X (G r) _ zero_le_one
        (fun N _ => by simp [G,Real.norm_eq_abs])
    · simpa only [one_mul] using detSample_dominate X (fun N => (frozenRow w N D r:ℂ)) (G r) zero_le_one
        (fun N _ => by simp [G,Real.norm_eq_abs])
  have hdom (N : ℕ) (hn : N<X) : ‖(frozenRowTotal w N D:ℂ)‖≤1*‖∑ r ∈ R, G r N‖ := by
    have hf : ⌊Real.sqrt (N:ℝ)⌋₊≤T := Nat.floor_le_of_le
      (Real.sqrt_le_iff.mpr ⟨ht.le,by exact_mod_cast hn.le⟩)
    have hp : 0≤∑ r ∈ R, |frozenRow w N D r| := sum_nonneg (fun _ _ => abs_nonneg _)
    simp only [G,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,
      abs_of_nonneg (frozenRowTotal_nonneg ..),one_mul]
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hf) (fun _ _ _ => abs_nonneg _)
  have HX := detSample_dominate X (fun N => (frozenRowTotal w N D:ℂ)) (fun N => ∑ r ∈ R, G r N) zero_le_one hdom
  rw [one_mul,detSample_sum] at HX
  have Hbound := HX.trans ((norm_sum_le _ _).trans (sum_le_sum (fun r hr => (hg r).le.trans
      (HM T r D (mem_Icc.mp hr).1 (mem_Icc.mp hr).2))))
  simp only [sum_const,nsmul_eq_mul] at Hbound
  have hcard : R.card=T := by simp [R,Nat.card_Icc]
  rw [hcard] at Hbound
  have H2 := pow_le_pow_left₀ (norm_nonneg _) Hbound 2
  rw [detSample_sq] at H2
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at H2
  apply H2.trans_eq
  have hpow : ((T:ℝ)^(δ/2))^2=(T:ℝ)^δ := by
    rw [←Real.rpow_mul_natCast ht.le]; congr 1; ring
  rw [Real.rpow_add ht,show (T:ℝ)^(5:ℝ)=(T:ℝ)^5 by norm_num]
  simp only [mul_pow,hpow,Real.sq_sqrt ht.le]
  ring

/-- A single exceptional set can serve every admissible D because the
reciprocal D weight is summable at exponent 7/4. -/
theorem frozen_weighted_determinant_mean (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ T Dmax : ℕ, 1≤T →
      (∑ N ∈ range (T^2), ∑ D ∈ Icc 1 Dmax, (D:ℝ)^(-(7/4:ℝ))*(frozenRowTotal w N D)^2) ≤
        C*(T:ℝ)^(5+δ) := by
  obtain ⟨M,hM,HM⟩ := mean_all_row_weights w hw δ hδ
  let a := fun n : ℕ => (n:ℝ)^(-(7/4:ℝ))
  have hs : Summable a := Real.summable_nat_rpow.mpr (by norm_num)
  have ha (n : ℕ) : 0≤a n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  let Z := 1+∑' n, a n
  have hZ : 0<Z := by dsimp [Z]; linarith [show 0≤∑' n, a n from tsum_nonneg ha]
  refine ⟨Z*M,by positivity,?_⟩
  intro T Dmax hT
  rw [sum_comm]
  simp_rw [←mul_sum]
  apply (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (HM T d hT) (ha d)).trans
  rw [←sum_mul]
  have ht := hs.sum_le_tsum (Icc 1 Dmax) (fun i _ => ha i)
  have hz : (∑ d ∈ Icc 1 Dmax, a d) ≤ Z := ht.trans (by dsimp [Z]; linarith)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hz (show 0≤M*(T:ℝ)^(5+δ) by positivity)


/-- A single exceptional set of determinants serves all frozen cutoffs and all
bounded row weights simultaneously. Its cardinality has a power saving. -/
theorem frozen_except_sparse_determinants (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∃ bad : Finset ℕ,
      bad ⊆ Ico (T^2) ((2*T)^2) ∧ (bad.card:ℝ)≤C*(T:ℝ)^(2-2*ε) ∧
      ∀ N ∈ Ico (T^2) ((2*T)^2), N∉bad → ∀ D : ℕ, 1≤D → D^64≤N^17 →
        ∀ β : ℕ → ℝ, (∀ r, |β r|≤1) →
          |frozenValue w N D β|≤(N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) := by
  classical
  obtain ⟨M,hM,HM⟩ := frozen_weighted_determinant_mean w hw (2*ε) (by positivity)
  let C := M*(2:ℝ)^(5+2*ε)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T hT
  let Ds : Finset ℕ := Icc 1 (2*T)
  let I : Finset ℕ := Ico (T^2) ((2*T)^2)
  let bad : Finset ℕ := I.filter (fun (N : ℕ) => ∃ D ∈ Ds,
    (N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) < frozenRowTotal w N D)
  let V := (T:ℝ)^(3+4*ε)
  let energy := fun N => ∑ D ∈ Ds, (D:ℝ)^(-(7/4:ℝ))*(frozenRowTotal w N D)^2
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  have hV : 0<V := Real.rpow_pos_of_pos ht _
  have hcost (N : ℕ) (hn : N∈bad) : V≤energy N := by
    obtain ⟨hI,D,hD,hgt⟩ := mem_filter.mp hn
    have hdp : 0<(D:ℝ) := by exact_mod_cast (mem_Icc.mp hD).1
    have htN : (T:ℝ)^2≤(N:ℝ) := by exact_mod_cast (mem_Ico.mp hI).1
    have hN := Real.rpow_le_rpow (sq_nonneg _) htN (show 0≤3/4+ε by linarith)
    rw [←Real.rpow_natCast_mul ht.le] at hN
    have hs := (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hdp.le (7/8:ℝ))).trans hgt.le
    have hs2 := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow,←Real.rpow_mul_natCast ht.le,←Real.rpow_mul_natCast hdp.le] at hs2
    norm_num at hs2
    have htP : (2*(3/4+ε):ℝ)*2=3+4*ε := by ring
    have hdP : (7/8:ℝ)*2=7/4 := by norm_num
    try rw [htP,hdP] at hs2
    apply le_trans _ (single_le_sum (f := fun (d : ℕ) => (d:ℝ)^(-(7/4:ℝ))*(frozenRowTotal w N d)^2)
      (fun d _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (sq_nonneg _)) hD)
    rw [Real.rpow_neg hdp.le,inv_mul_eq_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hdp _)).mpr
    convert hs2 using 2
    dsimp only [V]
    congr 1
    ring
  have htotal := HM (2*T) (2*T) (by omega)
  have hcard : (bad.card:ℝ)*V ≤ M*((2*T:ℕ):ℝ)^(5+2*ε) := by
    calc
      _ = ∑ _n ∈ bad, V := by simp
      _ ≤ ∑ n ∈ bad, energy n := sum_le_sum hcost
      _ ≤ ∑ n ∈ range ((2*T)^2), energy n := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
        · intro n _ _
          exact sum_nonneg (fun d _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (sq_nonneg _))
      _ ≤ _ := htotal
  refine ⟨bad,filter_subset ..,?_,?_⟩
  · have hpow : (T:ℝ)^(5+2*ε)=(T:ℝ)^(2-2*ε)*V := by
      dsimp [V]
      rw [←Real.rpow_add ht]
      congr 1; ring
    have h2 : M*((2*T:ℕ):ℝ)^(5+2*ε)=(C*(T:ℝ)^(2-2*ε))*V := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) ht.le,hpow]
      dsimp only [C]; ring
    rw [h2] at hcard
    exact le_of_mul_le_mul_right hcard hV
  · intro N hN hnb D hD hcut β hβ
    have hN1 : 1≤N := (Nat.one_le_pow _ _ hT).trans (mem_Ico.mp hN).1
    have hr := frozen_cutoff_le_sqrt hN1 hcut
    have hsq : Real.sqrt (N:ℝ)≤((2*T:ℕ):ℝ) := Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg _,by exact_mod_cast (mem_Ico.mp hN).2.le⟩
    have hDs : D∈Ds := mem_Icc.mpr ⟨hD,Nat.cast_le.mp (hr.trans hsq)⟩
    apply (frozenValue_bound_iff_rows w N D _).mpr _ β hβ
    exact le_of_not_gt (fun h => hnb (mem_filter.mpr ⟨hN,D,hDs,h⟩))


end MobiusDeterminant
