module

public import Determinant.Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

@[expose] public section

open Finset InverseCompletion

namespace MobiusDeterminant

/-- Centering the interval removes precisely one scalar phase of norm one. -/
private theorem fiber_interval_shift (r d M L : ℕ) [NeZero r] (A : ℤ) (θ : ℝ) :
    (∑ l ∈ (Ico M (M + L)).filter (fun l => (d * l).Coprime r),
      eC (θ * (l : ℝ)) * eC (((A : ℝ) * (((((d * l : ℕ) : ZMod r)⁻¹).val : ℝ))) / r)) =
    eC (θ * (M : ℝ)) *
      ∑ t ∈ (range L).filter (fun t : ℕ =>
        IsUnit (((d : ℤ) * (t : ℤ) + (d : ℤ) * M : ℤ) : ZMod r)),
        eC (θ * (t : ℝ)) *
          eC (((A : ℝ) * (((((d : ℤ) * (t : ℤ) +
            (d : ℤ) * M : ℤ) : ZMod r)⁻¹).val : ℝ)) / r) := by
  classical
  simp only [Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have harg : (((d : ℤ) * (t : ℤ) + (d : ℤ) * M : ℤ) : ZMod r) =
      ((d * (M + t) : ℕ) : ZMod r) := by push_cast; ring
  simp only [harg, ZMod.isUnit_iff_coprime]
  simp only [Nat.cast_add, mul_add, eC_add, mul_assoc, mul_ite, mul_zero]

/-- Fixed divisor and fixed modulus in TH-8006, with a real linear twist on the
original interval and with the exact gcd remaining in both completion terms. -/
theorem fiber_inverse_linear_weil (r d M L N : ℕ) [NeZero r] (h : ℤ) (θ : ℝ)
    (hd : d.Coprime r) (hrN : r.Coprime N) :
    ‖∑ l ∈ (Ico M (M + L)).filter (fun l => (d * l).Coprime r),
      eC (θ * (l : ℝ)) *
        eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((((d * l : ℕ) : ZMod r)⁻¹).val : ℝ))) / r)‖ ≤
    ((L : ℝ) / r) * (r.divisors.card : ℝ) * ((h.natAbs.gcd r : ℕ) : ℝ) +
      (r.divisors.card : ℝ) * Real.sqrt (((h.natAbs.gcd r : ℕ) : ℝ) * r) *
        ((L : ℝ) / r + 2 * (Real.log (r : ℝ) + 2)) := by
  classical
  rw [fiber_interval_shift, norm_mul, norm_eC, one_mul]
  simpa only [Int.natAbs_mul, Int.natAbs_natCast,
    Nat.Coprime.gcd_mul_right_cancel h.natAbs hrN.symm] using
    (incomplete_kloosterman_ap_bound r L d ((d : ℤ) * M) (h * (N : ℤ)) θ hd)

/-- A shape suitable for summing the rapidly decreasing nonzero Poisson modes. -/
theorem fiber_inverse_linear_weil_height (r d M L N : ℕ) [NeZero r] (h : ℤ) (θ : ℝ)
    (hd : d.Coprime r) (hrN : r.Coprime N) (hh : h ≠ 0) :
    ‖∑ l ∈ (Ico M (M + L)).filter (fun l => (d * l).Coprime r),
      eC (θ * (l : ℝ)) *
        eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((((d * l : ℕ) : ZMod r)⁻¹).val : ℝ))) / r)‖ ≤
    ((L : ℝ) / r) * (r.divisors.card : ℝ) * (h.natAbs : ℝ) +
      (r.divisors.card : ℝ) * Real.sqrt ((h.natAbs : ℝ) * r) *
        ((L : ℝ) / r + 2 * (Real.log (r : ℝ) + 2)) := by
  apply (fiber_inverse_linear_weil r d M L N h θ hd hrN).trans
  have hg : ((h.natAbs.gcd r : ℕ) : ℝ) ≤ (h.natAbs : ℝ) := by
    exact_mod_cast Nat.gcd_le_left r (Int.natAbs_pos.mpr hh)
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr
  gcongr


/-- For the balanced box, the length is at most four moduli. The resulting
factor is uniform in the starting point and in the real linear frequency. -/
theorem fiber_inverse_linear_weil_balanced (r d M L N : ℕ) [NeZero r] (h : ℤ) (θ : ℝ)
    (hd : d.Coprime r) (hrN : r.Coprime N) (hh : h ≠ 0) (hL : L ≤ 4*r) :
    ‖∑ l ∈ (Ico M (M + L)).filter (fun l => (d * l).Coprime r),
      eC (θ * (l : ℝ)) *
        eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((((d * l : ℕ) : ZMod r)⁻¹).val : ℝ))) / r)‖ ≤
    (r.divisors.card : ℝ) * h.natAbs * Real.sqrt r * (12 + 2 * Real.log r) := by
  apply (fiber_inverse_linear_weil_height r d M L N h θ hd hrN hh).trans
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hh' : (1 : ℝ) ≤ h.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hh
  have hratio : (L : ℝ) / r ≤ 4 := (div_le_iff₀ (by linarith : 0 < (r : ℝ))).mpr
    (by exact_mod_cast hL)
  have hlog := Real.log_nonneg hr
  have hs : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr hr
  have hsh : Real.sqrt ((h.natAbs : ℝ) * r) ≤ h.natAbs * Real.sqrt r := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hh')) (Real.sqrt_nonneg _)
  have hτ : 0 ≤ (r.divisors.card : ℝ) := Nat.cast_nonneg _
  have hfirst : (L : ℝ)/r * (r.divisors.card : ℝ) * h.natAbs ≤
      4 * ((r.divisors.card : ℝ) * h.natAbs * Real.sqrt r) := by
    calc
      _ ≤ 4 * (r.divisors.card : ℝ) * h.natAbs := by gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hτ (Nat.cast_nonneg h.natAbs))]
  have hsecond : (r.divisors.card : ℝ) * Real.sqrt ((h.natAbs : ℝ) * r) *
      ((L : ℝ)/r + 2*(Real.log r + 2)) ≤
      ((r.divisors.card : ℝ) * h.natAbs * Real.sqrt r) * (4 + 2*(Real.log r + 2)) := by
    rw [mul_assoc (r.divisors.card : ℝ) (h.natAbs : ℝ) (Real.sqrt r)]
    gcongr
  linarith only [hfirst, hsecond]


end MobiusDeterminant
