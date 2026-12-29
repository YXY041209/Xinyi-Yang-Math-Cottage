module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace MobiusDeterminant

/-- The small-divisor and reciprocal estimates for a single block before losses. -/
noncomputable def middleBlockMin (U A : ℝ) : ℝ :=
  min (U^(3/2 : ℝ)*A) (U^2 / Real.sqrt A + U^(7/4 : ℝ)*A^(1/4 : ℝ))

theorem block_dual_cost {U A : ℝ} (hu : 0 < U) (ha : 0 < A) :
    middleBlockMin U A ≤ 2*(U^(7/4 : ℝ)*A^(1/4 : ℝ)) := by
  have hp : (U^(1/3 : ℝ))^(3/4 : ℝ) = U^(1/4 : ℝ) := by
    rw [← Real.rpow_mul hu.le]; norm_num
  have hU : U^(3/2 : ℝ)*U^(1/4 : ℝ) = U^(7/4 : ℝ) := by rw [← Real.rpow_add hu]; norm_num
  have hA : A^(3/4 : ℝ)*A^(1/4 : ℝ) = A := by rw [← Real.rpow_add ha]; norm_num
  by_cases h : A ≤ U^(1/3 : ℝ)
  · have hx := (Real.rpow_le_rpow ha.le h (by norm_num : 0 ≤ (3/4 : ℝ))).trans_eq hp
    apply (min_le_left _ _).trans
    calc
      _ = (U^(3/2 : ℝ)*A^(3/4 : ℝ))*A^(1/4 : ℝ) := by rw [mul_assoc,hA]
      _ ≤ (U^(3/2 : ℝ)*U^(1/4 : ℝ))*A^(1/4 : ℝ) := by gcongr
      _ ≤ _ := by rw [hU]; linarith [mul_nonneg (Real.rpow_nonneg hu.le (7/4)) (Real.rpow_nonneg ha.le (1/4))]
  · have hx : U^(1/4 : ℝ) ≤ A^(3/4 : ℝ) := by
      rw [← hp]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) (le_of_not_ge h) (by norm_num)
    have hdiv : U^2/Real.sqrt A ≤ U^(7/4 : ℝ)*A^(1/4 : ℝ) := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 ha)).2
      calc
        U^2 = U^(7/4 : ℝ)*U^(1/4 : ℝ) := by rw [← Real.rpow_add hu]; norm_num
        _ ≤ U^(7/4 : ℝ)*A^(3/4 : ℝ) := by gcongr
        _ = _ := by rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ha]; norm_num
    exact (min_le_right _ _).trans (by linarith)

theorem block_dual_transfer {U A D σ : ℝ} (hu : 0 < U) (ha : 0 ≤ A)
    (hd : 0 < D) (hAD : A ≤ D) (hx : U^(1/4-σ : ℝ) ≤ D^(5/8 : ℝ)) :
    U^(7/4 : ℝ)*A^(1/4 : ℝ) ≤ U^(3/2+σ)*D^(7/8 : ℝ) := by
  have hU : U^(3/2+σ)*U^(1/4-σ) = U^(7/4 : ℝ) := by rw [← Real.rpow_add hu]; congr 1; ring
  have hD : D^(5/8 : ℝ)*D^(1/4 : ℝ) = D^(7/8 : ℝ) := by rw [← Real.rpow_add hd]; norm_num
  rw [←hU,←hD,←mul_assoc]
  gcongr

/-- Uniform in 1 ≤ A ≤ D, with the 1/24 loss coming from the transition A = U^(1/3). -/
theorem middle_block_min_uniform {U A D : ℝ} (hU : 1 ≤ U) (hA : 1 ≤ A) (hAD : A ≤ D) :
    middleBlockMin U A ≤ 2*(U^(3/2+1/24 : ℝ)*D^(7/8 : ℝ)) := by
  have hu : 0 < U := by linarith
  have ha : 0 < A := by linarith
  have hd : 0 < D := by linarith
  by_cases h : D ≤ U^(1/3 : ℝ)
  · have hx := Real.rpow_le_rpow hd.le h (by norm_num : 0 ≤ (1/8 : ℝ))
    rw [← Real.rpow_mul hu.le, show (1/3 : ℝ)*(1/8) = 1/24 by norm_num] at hx
    have hD : D^(1/8 : ℝ)*D^(7/8 : ℝ) = D := by rw [← Real.rpow_add hd]; norm_num
    have hU' : U^(3/2 : ℝ)*U^(1/24 : ℝ) = U^(3/2+1/24 : ℝ) := (Real.rpow_add hu _ _).symm
    apply (min_le_left _ _).trans
    calc
      _ ≤ U^(3/2 : ℝ)*D := by gcongr
      _ = (U^(3/2 : ℝ)*D^(1/8 : ℝ))*D^(7/8 : ℝ) := by rw [mul_assoc,hD]
      _ ≤ (U^(3/2 : ℝ)*U^(1/24 : ℝ))*D^(7/8 : ℝ) := by gcongr
      _ ≤ _ := by rw [hU']; linarith [mul_nonneg (Real.rpow_nonneg hu.le (3/2+1/24)) (Real.rpow_nonneg hd.le (7/8))]
  · have hx := Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) (le_of_not_ge h) (by norm_num : 0 ≤ (5/8 : ℝ))
    rw [← Real.rpow_mul hu.le, show (1/3 : ℝ)*(5/8) = 1/4-1/24 by norm_num] at hx
    exact (block_dual_cost hu ha).trans (mul_le_mul_of_nonneg_left (block_dual_transfer hu ha.le hd hAD hx) (by norm_num))

/-- Above U^(2/5) the cutoff itself pays the entire gap in the dual estimate. -/
theorem middle_block_min_large {U A D : ℝ} (hU : 1 ≤ U) (hA : 1 ≤ A) (hAD : A ≤ D)
    (hlarge : U^(2/5 : ℝ) ≤ D) :
    middleBlockMin U A ≤ 2*(U^(3/2 : ℝ)*D^(7/8 : ℝ)) := by
  have hu : 0 < U := by linarith
  have ha : 0 < A := by linarith
  have hd : 0 < D := by linarith
  have hx := Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) hlarge (by norm_num : 0 ≤ (5/8 : ℝ))
  rw [← Real.rpow_mul hu.le, show (2/5 : ℝ)*(5/8) = 1/4 by norm_num] at hx
  have he := block_dual_transfer (σ := 0) hu ha.le hd hAD (by simpa using hx)
  simpa using (block_dual_cost hu ha).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))

private theorem block_attach_loss {X U A D C δ σ : ℝ} {h : ℤ} (hu : 0 < U) (hC : 0 ≤ C)
    (hx : X ≤ (C*U^δ/(1+|(h : ℝ)|^2))*middleBlockMin U A)
    (hb : middleBlockMin U A ≤ 2*(U^(3/2+σ)*D^(7/8 : ℝ))) :
    X ≤ 2*C*U^(3/2+δ+σ)*D^(7/8 : ℝ)/(1+|(h : ℝ)|^2) := by
  apply hx.trans
  calc
    _ ≤ (C*U^δ/(1+|(h : ℝ)|^2))*(2*(U^(3/2+σ)*D^(7/8 : ℝ))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      have he : U^δ*U^(3/2+σ) = U^(3/2+δ+σ) := by rw [← Real.rpow_add hu]; congr 1; ring
      rw [←he]; ring

theorem middle_block_power_uniform {X U A D C δ : ℝ} {h : ℤ}
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hA : 1 ≤ A) (hAD : A ≤ D)
    (hx : X ≤ (C*U^δ/(1+|(h : ℝ)|^2))*middleBlockMin U A) :
    X ≤ 2*C*U^(3/2+δ+1/24)*D^(7/8 : ℝ)/(1+|(h : ℝ)|^2) :=
  block_attach_loss (by linarith) hC hx (middle_block_min_uniform hU hA hAD)

theorem middle_block_power_large {X U A D C δ : ℝ} {h : ℤ}
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hA : 1 ≤ A) (hAD : A ≤ D) (hlarge : U^(2/5 : ℝ) ≤ D)
    (hx : X ≤ (C*U^δ/(1+|(h : ℝ)|^2))*middleBlockMin U A) :
    X ≤ 2*C*U^(3/2+δ)*D^(7/8 : ℝ)/(1+|(h : ℝ)|^2) := by
  have he := block_attach_loss (σ := 0) (by linarith : 0 < U) hC hx
    (by simpa using middle_block_min_large hU hA hAD hlarge)
  simpa using he

end MobiusDeterminant
