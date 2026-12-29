module

public import Determinant.MaximalFourthExceptional

@[expose] public section

namespace MobiusDeterminant

theorem restricted_absorption (c z : ℝ) (hc : 0<c) (hz : 0<z) :
    ∃ C : ℝ, 0<C ∧ ∀ t m : ℝ, 1≤t → 0≤ m → m≤4*t^2 →
      m*t^z≤c*(2*t+m) → m ≤ C*t^(1-z) := by
  let R := (2*c)^(1/z)
  have hr : 0<R := by dsimp only [R]; positivity
  refine ⟨4*c+8*c*R,by positivity,?_⟩
  intro t m ht hm hmt he
  have ht0 : 0<t := by linarith
  have hp : 0<t^z := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←Real.rpow_add ht0,sub_add_cancel,Real.rpow_one]
  rcases le_total (2*c) (t^z) with h|h
  · nlinarith only [he,mul_le_mul_of_nonneg_left h hm,
      show 0≤8*c*R*t by positivity]
  · have htR : t≤R := by
      apply le_trans _ (Real.rpow_le_rpow hp.le h (by positivity : 0≤1/z))
      rw [←Real.rpow_mul ht0.le,mul_one_div_cancel hz.ne',Real.rpow_one]
    calc
      _ ≤ 4*t^2*(2*c) := mul_le_mul hmt h hp.le (by positivity)
      _ = 8*c*t*t := by ring
      _ ≤ 8*c*R*t := by gcongr
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_left (by positivity)

end MobiusDeterminant
