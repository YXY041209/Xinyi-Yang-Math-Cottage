module

public import Determinant.MovingInverseMean
public import Determinant.DeterminantMeanWindow
public import Determinant.FrozenRowModes
public import Determinant.FrozenValue

@[expose] public section

open Finset InverseCompletion MeasureTheory
open scoped FourierTransform

namespace MobiusDeterminant

noncomputable def meanMobius (D m : ℕ) : ℂ :=
  ((∑ d ∈ m.divisors.filter (fun d => d≤D), (ArithmeticFunction.moebius d:ℝ)):ℝ)

noncomputable def meanRowMode (w : Fin 4 → ℝ → ℝ) (r : ℕ) [NeZero r] (D : ℕ) (h : ℤ) (N : ℕ) : ℂ :=
  if h=0 then 0 else movingInverseRow r (meanMobius D) h (determinantMeanWindow w r h) N

private theorem inverse_char_eq (r m N : ℕ) [NeZero r] (h : ℤ) :
    ZMod.stdAddChar (((h*N:ℤ):ZMod r)*(m:ZMod r)⁻¹) =
      eC ((((h*(N:ℤ):ℤ):ℝ)*(((m:ZMod r)⁻¹).val:ℝ))/r) := by
  have he : (((h*N:ℤ):ZMod r)*(m:ZMod r)⁻¹) =
      ((h*(N:ℤ)*(((m:ZMod r)⁻¹).val:ℕ):ℤ):ZMod r) := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe,eC]
  congr 1
  push_cast
  ring

theorem frozen_row_mean_series (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (r D N : ℕ) [NeZero r] : HasSum (fun h => meanRowMode w r D h N) (frozenRow w N D r : ℂ) := by
  classical
  let U := Real.sqrt (N:ℝ)
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  by_cases hc : r.Coprime N ∧ U/4≤(r:ℝ) ∧ (r:ℝ)≤U
  swap
  · have hrz : frozenRow w N D r = 0 := by
      by_cases hrN : r.Coprime N
      swap
      · simp [frozenRow,hrN]
      by_cases hN : N=0
      · simp [frozenRow,hN]
      have hu : 0<U := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.pos_of_ne_zero hN))
      have hweight : w 1 (r/U)=0 := by
        by_contra hn
        obtain ⟨hb,ht⟩ := (hw 1).2 hn
        exact hc ⟨hrN,by linarith [(le_div_iff₀ hu).mp hb],(div_le_one hu).mp ht⟩
      simp [frozenRow,U] at hweight ⊢
      simp [hweight]
    have hz (h : ℤ) : meanRowMode w r D h N=0 := by
      simp [meanRowMode,movingInverseRow,determinantMeanWindow,show ¬(r.Coprime N ∧ Real.sqrt (N:ℝ)/4≤r ∧ (r:ℝ)≤Real.sqrt N) from hc]
    simp_rw [hz,hrz,Complex.ofReal_zero]
    exact hasSum_zero
  have hu : 0<U := hrR.trans_le hc.2.2
  have hsq : U^2=(N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  let S := (Icc 1 ⌊U⌋₊).filter (fun m => m.Coprime r)
  let b := U/r
  let B := ((w 1 (r/U)*b:ℝ):ℂ)
  let F := fun (m : ℕ) (h : ℤ) => 𝓕 (normalizedWeight w ((m:ℝ)/U,b)) ((h:ℝ)*b)
  let ψ := fun (m : ℕ) (h : ℤ) => ZMod.stdAddChar (((h*N:ℤ):ZMod r)*(m:ZMod r)⁻¹)
  let term := fun (m : ℕ) (h : ℤ) => if h=0 then 0 else meanMobius D m*ψ m h*(B*F m h)
  let weight := fun (m : ℕ) (x : ℝ) => w 2 (x/U)*w 3 (((N:ℝ)-(m:ℝ)*x)/(r*U))
  let δ := fun m : ℕ => (∑ k ∈ (Icc 1 ⌊U⌋₊).filter (fun k => m*k≤N ∧ r∣N-m*k), weight m k) -
      (∫ x : ℝ, weight m x)/(r:ℝ)
  let value := fun m => meanMobius D m*((w 0 (m/U)*w 1 (r/U)*δ m:ℝ):ℂ)
  have hb : b∈Set.Icc (1:ℝ) 4 := ⟨(one_le_div hrR).mpr hc.2.2,(div_le_iff₀ hrR).mpr (by linarith [hc.2.1])⟩
  obtain ⟨K,hK,HK⟩ := frozen_weight_decay w hw 2
  have cell (m : ℕ) (hm : m∈S) : HasSum (term m) (value m) := by
    have hmU : (m:ℝ)≤U := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hm).1).2).trans (Nat.floor_le hu.le)
    have hm' : (m:ℝ)/U∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hu.le,(div_le_one hu).mpr hmU⟩
    let z := fun h : ℤ => if h=0 then 0 else F m h*ψ m h
    have sz : Summable z := by
      apply Summable.of_norm_bounded ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left K)
      intro h
      by_cases hh : h=0
      · simp [z,hh]
      simp only [z,ite_eq_right hh,norm_mul,ψ,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,mul_one_div]
      apply (le_div_iff₀ (sq_pos_of_ne_zero (by exact_mod_cast hh : (h:ℝ)≠0))).mpr
      have hbd := HK _ hm' b hb h
      rw [sq_abs] at hbd
      change (1+(h:ℝ)^2)*‖F m h‖≤K at hbd
      linarith [norm_nonneg (F m h)]
    have hval := frozen_normalized_cell w hw hu hr (mem_filter.mp hm).2 hsq
    simp_rw [bezout_fourier_eq_inverse m r N (mem_filter.mp hm).2,←inverse_char_eq] at hval
    change (w 0 (m/U):ℂ)*(δ m:ℝ) = (b:ℂ)*∑' h, z h at hval
    have H := sz.hasSum.mul_left (meanMobius D m*B)
    have he : meanMobius D m*B*(∑' h, z h)=value m := by
      simp only [B,value,Complex.ofReal_mul]
      linear_combination -(meanMobius D m*(w 1 (r/U):ℂ))*hval
    rw [he] at H
    apply H.congr_fun
    intro h
    by_cases hh : h=0 <;> simp [term,z,hh]; ring
  have hv : (∑ m ∈ S, value m) = (frozenRow w N D r:ℂ) := by
    have hset : (Icc 1 ⌊U⌋₊).filter (fun m => r.Coprime N ∧ m.Coprime r) = S := by
      ext m
      simp only [S,mem_filter]
      exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2.2⟩,fun ⟨h1,h2⟩ => ⟨h1,hc.1,h2⟩⟩
    rw [frozenRow,Complex.ofReal_sum,hset]
    apply sum_congr rfl
    intro m _
    simp only [value,meanMobius,Complex.ofReal_mul]
    simp only [U,δ,weight,mul_assoc]
  have hf : ⌊U⌋₊≤4*r := Nat.floor_le_of_le (by exact_mod_cast (show U≤4*(r:ℝ) by linarith [hc.2.1]))
  have hs (h : ℤ) : meanRowMode w r D h N = ∑ m ∈ S, term m h := by
    by_cases hh : h=0
    · simp [meanRowMode,term,hh]
    have hwin (m : ℕ) : determinantMeanWindow w r h N m = B*F m h := ite_eq_left hc
    simp only [meanRowMode,ite_eq_right hh,movingInverseRow,term,hwin]
    symm
    apply sum_subset (filter_subset_filter _ (Icc_subset_Icc_right hf))
    intro m hm hms
    have hlt : ⌊U⌋₊ < m := by
      by_contra! hn
      exact hms (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,hn⟩,(mem_filter.mp hm).2⟩)
    have hmu : U<(m:ℝ) := (Nat.floor_lt hu.le).mp hlt
    have h0 : w 0 (m/U)=0 := by
      by_contra hn
      exact (not_le_of_gt hmu) ((div_le_one hu).mp ((hw 0).2 hn).2)
    have hfz : normalizedWeight w ((m:ℝ)/U,b)=0 := by funext x; simp [normalizedWeight,h0]
    change _*(B*𝓕 (normalizedWeight w ((m:ℝ)/U,b)) ((h:ℝ)*b))=0
    rw [hfz,Real.fourier_real_eq_integral_exp_smul]
    simp
  rw [←hv]
  exact (hasSum_sum cell).congr_fun (fun h => hs h)


end MobiusDeterminant
