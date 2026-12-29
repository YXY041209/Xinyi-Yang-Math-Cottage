module

public import Determinant.FrozenDeterminantExceptional
public import Determinant.BaselineFrozen
public import Determinant.FrozenFourthMean

@[expose] public section

open Finset

namespace MobiusDeterminant

theorem fourth_row_total (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N D : ℕ, 1 ≤ N →
      frozenRowTotal w N D ≤ A * (N : ℝ)^(3/4+δ) * D := by
  obtain ⟨B,hB,HB⟩ := baseline_frozen w hw
  refine ⟨B*(1+1/δ)^2,by positivity,?_⟩
  intro N D hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  let U := Real.sqrt (N:ℝ)
  have hu : 1 ≤ U := Real.one_le_sqrt.mpr hn
  have hu' : 0 < U := by linarith
  have hl : 1+Real.log U ≤ (1+1/δ)*U^δ := by
    calc
      _ ≤ U^δ+U^δ/δ := add_le_add (Real.one_le_rpow hu hδ.le) (Real.log_le_rpow_div hu'.le hδ)
      _ = _ := by ring
  have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg hu] : 0 ≤ 1+Real.log U) hl 2
  have hbase : U * Real.sqrt U = (N:ℝ)^(3/4 : ℝ) := by
    simp only [U,Real.sqrt_eq_rpow,← Real.rpow_mul hn'.le,← Real.rpow_add hn']
    norm_num
  have hp : (U^δ)^2 = (N:ℝ)^δ := by
    rw [← Real.rpow_two,← Real.rpow_mul hu'.le]
    dsimp only [U]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn'.le]
    congr 1
    ring
  apply (frozenValue_bound_iff_rows w N D _).mp
  intro β hβ
  apply (HB N D hN β hβ).trans
  change B * (U * Real.sqrt U * (1+Real.log U)^2) * D ≤ _
  rw [hbase]
  rw [mul_pow,hp] at hsq
  calc
    _ ≤ B * ((N:ℝ)^(3/4:ℝ) * ((1+1/δ)^2 * (N:ℝ)^δ)) * D := by gcongr
    _ = _ := by rw [Real.rpow_add hn']; ring

private theorem fourth_weighted_mean (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    {δ b : ℝ} (hδ : 0<δ) (hb : 1<b) :
    ∃ C : ℝ, 0<C ∧ ∀ T Dmax : ℕ, 1≤T →
      (∑ N ∈ range (T^2), ∑ D ∈ Icc 1 Dmax, (D:ℝ)^(-b)*(frozenRowTotal w N D)^4) ≤
        C*(T:ℝ)^(8+δ) := by
  obtain ⟨M,hM,HM⟩ := frozen_fourth_mean w hw δ hδ
  let a := fun n : ℕ => (n:ℝ)^(-b)
  have hs : Summable a := Real.summable_nat_rpow.mpr (by linarith)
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
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hz (show 0≤M*(T:ℝ)^(8+δ) by positivity)

/-- A violation forces the cutoff itself to be large. Raising this constraint
to any power below twenty keeps the residual cutoff weight summable. -/
theorem fourth_violation {N D V A ε δ k : ℝ}
    (hn : 0<N) (hd : 0<D) (ha : 0<A) (hk : 0≤k)
    (hbad : N^(3/4+ε)*D^(7/8:ℝ) < V)
    (hrow : V ≤ A*N^(3/4+δ)*D) :
    N^(3+4*ε+(ε-δ)*k) ≤ A^k * (D^(-(7/2-k/8)) * V^4) := by
  have hshift : N^(ε-δ) ≤ A * D^(1/8:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0<N^(3/4+δ)*D^(7/8:ℝ) by positivity)
    calc
      _ = N^(3/4+ε)*D^(7/8:ℝ) := by
        rw [mul_right_comm,←Real.rpow_add hn]
        congr 2
        ring
      _ ≤ A*N^(3/4+δ)*D := hbad.le.trans hrow
      _ = _ := by
        have he : D^(7/8:ℝ)*D^(1/8:ℝ) = D := by rw [←Real.rpow_add hd]; norm_num
        calc
          _ = A*N^(3/4+δ)*(D^(7/8:ℝ)*D^(1/8:ℝ)) := by rw [he]
          _ = _ := by ring
  have hpow := Real.rpow_le_rpow (by positivity) hshift hk
  rw [Real.mul_rpow ha.le (by positivity),←Real.rpow_mul hn.le,←Real.rpow_mul hd.le] at hpow
  have hs := pow_le_pow_left₀ (by positivity) hbad.le 4
  rw [mul_pow,←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hd.le] at hs
  rw [show (3/4+ε)*(↑(4:ℕ):ℝ) = 3+4*ε by push_cast; ring,
      show (7/8:ℝ)*(↑(4:ℕ):ℝ) = 7/2 by norm_num] at hs
  calc
    _ = N^((ε-δ)*k)*(D^(-(7/2:ℝ))*(N^(3+4*ε)*D^(7/2:ℝ))) := by
      rw [←mul_assoc (D^(-(7/2:ℝ))),mul_right_comm (D^(-(7/2:ℝ))),
        ←Real.rpow_add hd,neg_add_cancel,Real.rpow_zero,one_mul,
        ←Real.rpow_add hn,add_comm ((ε-δ)*k)]
    _ ≤ (A^k*D^((1/8:ℝ)*k))*(D^(-(7/2:ℝ))*V^4) := by gcongr
    _ = _ := by
      have he : D^((1/8:ℝ)*k)*D^(-(7/2:ℝ)) = D^(-(7/2-k/8)) := by
        rw [←Real.rpow_add hd]
        congr 1
        ring
      rw [←he]
      ring

/-- One exceptional set for all frozen cutoffs and all bounded real row
weights. Outside this set the bound has leading constant one. -/
theorem frozen_fourth_exceptional (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∃ bad : Finset ℕ,
      bad ⊆ Ico (T^2) ((2*T)^2) ∧ (bad.card:ℝ)≤C*(T:ℝ)^(2-48*ε+η) ∧
      ∀ N ∈ Ico (T^2) ((2*T)^2), N∉bad → ∀ D : ℕ, 1≤D → D^64≤N^17 →
        ∀ β : ℕ → ℝ, (∀ r, |β r|≤1) →
          |frozenValue w N D β|≤(N:ℝ)^(3/4+ε)*(D:ℝ)^(7/8:ℝ) := by
  classical
  let δ := min (ε/2) (η/81)
  let t := δ/ε
  let k := 20*(1-t)
  let b := 7/2-k/8
  let p := 3+4*ε+(ε-δ)*k
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hdε : δ<ε := (min_le_left _ _).trans_lt (by linarith)
  have hdη : δ≤η/81 := min_le_right _ _
  have ht : 0<t := by dsimp only [t]; positivity
  have htε : t*ε=δ := div_mul_cancel₀ _ hε.ne'
  have ht1 : t<1 := by dsimp only [t]; exact (div_lt_one hε).mpr hdε
  have hk : 0<k := by dsimp only [k]; linarith
  have hb : 1<b := by dsimp only [b,k]; linarith
  have hp : 0<p := by dsimp only [p]; have := sub_pos.mpr hdε; positivity
  have hexp : 8+δ ≤ 2-48*ε+η+2*p := by
    dsimp only [p,k]
    nlinarith [mul_pos ht hδ]
  obtain ⟨A,hA,HA⟩ := fourth_row_total w hw hδ
  obtain ⟨M,hM,HM⟩ := fourth_weighted_mean w hw hδ hb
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
  let energy := fun N => ∑ D ∈ Ds, (D:ℝ)^(-b)*(frozenRowTotal w N D)^4
  have hV : 0<V := Real.rpow_pos_of_pos hT0 _
  have hcost (N : ℕ) (hn : N∈bad) : V≤A^k*energy N := by
    obtain ⟨hI,D,hD,hgt⟩ := mem_filter.mp hn
    have hn1 : 1≤N := (Nat.one_le_pow _ _ hT).trans (mem_Ico.mp hI).1
    have hnp : 0<(N:ℝ) := by exact_mod_cast hn1
    have hdp : 0<(D:ℝ) := by exact_mod_cast (mem_Icc.mp hD).1
    have htN : (T:ℝ)^2≤(N:ℝ) := by exact_mod_cast (mem_Ico.mp hI).1
    have hN := Real.rpow_le_rpow (by positivity) htN hp.le
    rw [←Real.rpow_natCast_mul hT0.le] at hN
    push_cast at hN
    apply hN.trans
    apply (fourth_violation hnp hdp hA hk.le hgt (HA N D hn1)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA.le _)
    exact single_le_sum (f := fun (d : ℕ) => (d:ℝ)^(-b)*(frozenRowTotal w N d)^4)
      (fun d _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by positivity)) hD
  have hcard : (bad.card:ℝ)*V ≤ C*(T:ℝ)^(8+δ) := by
    calc
      _ = ∑ _n ∈ bad, V := by simp
      _ ≤ ∑ n ∈ bad, A^k*energy n := sum_le_sum hcost
      _ = A^k * ∑ n ∈ bad, energy n := (mul_sum ..).symm
      _ ≤ A^k * ∑ n ∈ range ((2*T)^2), energy n := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA.le _)
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
        · intro n _ _
          exact sum_nonneg (fun d _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by positivity))
      _ ≤ A^k * (M*((2*T:ℕ):ℝ)^(8+δ)) :=
        mul_le_mul_of_nonneg_left (HM (2*T) (2*T) (by omega)) (Real.rpow_nonneg hA.le _)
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
