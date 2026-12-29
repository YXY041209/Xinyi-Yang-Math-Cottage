module

public import Determinant.DeterminantSample
public import Determinant.InversePhaseMean
public import Determinant.FiberAbel

@[expose] public section

open Finset

namespace MobiusDeterminant

noncomputable def movingInverseRow (r : ℕ) [NeZero r] (c : ℕ → ℂ) (h : ℤ)
    (W : ℕ → ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (4*r)).filter (fun m => m.Coprime r),
    c m * ZMod.stdAddChar (((h*N:ℤ):ZMod r)*(m:ZMod r)⁻¹) * W N m

/-- Abel summation in the physical variable keeps a determinant-dependent
window and gives one fixed set of prefixes for the determinant mean. -/
theorem moving_inverse_sample (r X : ℕ) [NeZero r] (c : ℕ → ℂ) (h : ℤ)
    (W : ℕ → ℕ → ℂ) {E B : ℝ} (hE : 0≤E) (hB : 0≤B)
    (hend : ∀ N<X, ‖W N (4*r)‖ ≤ E)
    (hstep : ∀ N<X, ∀ m ∈ Ico 1 (4*r), ‖W N (m+1)-W N m‖ ≤ E/r)
    (hprefix : ∀ t≤4*r, ‖detSample X (fun N => inversePrefix r t c ((h*N:ℤ):ZMod r))‖ ≤ B) :
    ‖detSample X (movingInverseRow r c h W)‖ ≤ 5*E*B := by
  let L := 4*r
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  let P := fun (t N : ℕ) => inversePrefix r t c ((h*N:ℤ):ZMod r)
  let a := fun (N i : ℕ) => if (1+i).Coprime r then
    c (1+i)*ZMod.stdAddChar (((h*N:ℤ):ZMod r)*((1+i:ℕ):ZMod r)⁻¹) else 0
  have hpr (N t : ℕ) : (∑ i ∈ range t, a N i)=P t N := by
    dsimp only [P,inversePrefix]
    rw [←Ico_add_one_right_eq_Icc,Nat.add_comm t 1,sum_filter,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have hl : 1+(L-1)=L := by dsimp [L]; omega
  let edge := fun N => P L N * W N L
  let changeTerm := fun i N => P (i+1) N * (W N (1+i+1)-W N (1+i))
  have heq (N : ℕ) : movingInverseRow r c h W N = edge N - ∑ i ∈ range (L-1), changeTerm i N := by
    have H := Finset.sum_range_by_parts' (a N) (fun i => W N (1+i)) L
    simp only [smul_eq_mul,hpr,hl] at H
    dsimp only [edge,changeTerm]
    rw [show (fun i : ℕ => P (i+1) N * (W N (1+i+1)-W N (1+i))) =
      (fun i : ℕ => P (i+1) N * (W N (1+(i+1))-W N (1+i))) by simp only [Nat.add_assoc]]
    rw [← H]
    unfold movingInverseRow
    change (∑ m ∈ (Icc 1 L).filter (fun m => m.Coprime r), _) = _
    rw [←Ico_add_one_right_eq_Icc,Nat.add_comm L 1,sum_filter,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro i _
    dsimp only [a]
    split <;> simp_all only [zero_mul]
  have hedge : ‖detSample X edge‖ ≤ E*B := by
    apply (detSample_dominate X edge (P L) hE (fun n hn => ?_)).trans
    · exact mul_le_mul_of_nonneg_left (hprefix L le_rfl) hE
    · simp only [edge,norm_mul]
      rw [mul_comm E]
      exact mul_le_mul_of_nonneg_left (hend n hn) (norm_nonneg (P L n))
  have ht (i : ℕ) (hi : i∈range (L-1)) : ‖detSample X (changeTerm i)‖ ≤ (E/r)*B := by
    have hi' := mem_range.mp hi
    have hs : 1+i∈Ico 1 (4*r) := mem_Ico.mpr ⟨by omega,by dsimp only [L] at hi'; omega⟩
    apply (detSample_dominate X (changeTerm i) (P (i+1)) (div_nonneg hE hrR.le) (fun n hn => ?_)).trans
    · exact mul_le_mul_of_nonneg_left (hprefix (i+1) (by dsimp only [L] at hi'; omega)) (div_nonneg hE hrR.le)
    · simp only [changeTerm,norm_mul]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hstep n hn (1+i) hs) (norm_nonneg (P (i+1) n))
  have hv : detSample X (movingInverseRow r c h W) =
      detSample X edge - ∑ i ∈ range (L-1), detSample X (changeTerm i) := by
    rw [←detSample_sum]
    apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin X => ℂ)).injective
    rw [map_sub]
    funext i
    exact heq i
  rw [hv]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hedge ((norm_sum_le _ _).trans (sum_le_sum ht))).trans
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hL : ((L-1:ℕ):ℝ) ≤ 4*(r:ℝ) := by exact_mod_cast (Nat.sub_le L 1)
  calc
    _ ≤ E*B+4*(r:ℝ)*(E/r*B) := by gcongr
    _ = _ := by field_simp; ring


end MobiusDeterminant
