module

public import Determinant.PeriodicRowEnvelope
public import Determinant.PairCRTMean

@[expose] public section

open Finset
namespace MobiusDeterminant

/-- The fourth moment of the worst row weight is bounded by a sum over
pairs of moduli. The majorants are periodic although the original rows are not. -/
theorem frozen_fourth_mean (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ T D : ℕ, 1≤T →
      (∑ N ∈ range (T^2), (frozenRowTotal w N D)^4) ≤ C*(T:ℝ)^(8+δ) := by
  let η := δ/3
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨M,hM,HM⟩ := periodic_row_envelope w hw η hη
  obtain ⟨L,hL,HL⟩ := pair_gcd_total η hη
  refine ⟨2*M^2*L,by positivity,?_⟩
  intro T D hT
  obtain ⟨F,hF,hmod,hdom,hav⟩ := HM T D
  let R := Icc 1 T
  let X := range (T^2)
  let B := M*(T:ℝ)^(1+η)
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  have hB : 0≤B := by dsimp [B]; positivity
  have hb (N : ℕ) (hn : N∈X) :
      (frozenRowTotal w N D)^4 ≤ (T:ℝ)^2 * (∑ r∈R, ∑ s∈R, F r N*F s N) := by
    have hn' := mem_range.mp hn
    have hf : ⌊Real.sqrt (N:ℝ)⌋₊≤T := Nat.floor_le_of_le
      (Real.sqrt_le_iff.mpr ⟨ht.le,by exact_mod_cast hn'.le⟩)
    have h1 : frozenRowTotal w N D≤∑ r∈R, |frozenRow w N D r| :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hf) (fun _ _ _ => abs_nonneg _)
    have h2 := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun r => |frozenRow w N D r|)
    have hcard : R.card=T := by simp [R,Nat.card_Icc]
    simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,hcard] at h2
    have h3 := ((pow_le_pow_left₀ (frozenRowTotal_nonneg ..) h1 2).trans h2).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun r (_ : r∈R) => hdom r N hn')) ht.le)
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) h3 2).trans_eq
    rw [mul_pow,sq (∑ r∈R, F r N),sum_mul_sum]
  have hp (r : ℕ) (hr : r∈R) (s : ℕ) (hs : s∈R) :
      (∑ n∈X, F r n * F s n) ≤ 2*(T:ℝ)^2*B^2*(r.gcd s:ℝ) := by
    apply (pair_crt_mean T r s (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 (mem_Icc.mp hr).2 (mem_Icc.mp hs).2
      (F r) (F s) (hF r) (hF s) (hmod r) (hmod s)).trans
    have havr : (∑ n∈range r,F r n)/(r:ℝ)≤B := hav r hr
    have havs : (∑ n∈range s,F s n)/(s:ℝ)≤B := hav s hs
    have hs0 : 0≤(∑ n∈range s,F s n)/(s:ℝ) :=
      div_nonneg (sum_nonneg (fun _ _ => hF _ _)) (Nat.cast_nonneg _)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left havr (by positivity)) havs hs0 (by positivity)).trans_eq
    ring
  apply (sum_le_sum hb).trans
  rw [←mul_sum,sum_comm (s:=X) (t:=R)]
  conv_lhs => rhs; enter [2,r]; rw [sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr => sum_le_sum (hp r hr))) (sq_nonneg (T:ℝ))).trans
  simp_rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (HL T hT)
    (by positivity : 0≤2*(T:ℝ)^2*B^2)) (sq_nonneg (T:ℝ))).trans_eq
  have hpow : ((T:ℝ)^(1+η))^2*(T:ℝ)^(2+η)=(T:ℝ)^(4+δ) := by
    rw [←Real.rpow_mul_natCast ht.le,←Real.rpow_add ht]
    congr 1; dsimp [η]; ring
  have h8 : (T:ℝ)^(8+δ)=(T:ℝ)^4*(T:ℝ)^(4+δ) := by
    rw [show (8:ℝ)+δ=4+(4+δ) by ring,Real.rpow_add ht]
    norm_num
  dsimp only [B]
  rw [h8,←hpow]; ring

end MobiusDeterminant
