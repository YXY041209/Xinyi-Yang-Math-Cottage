module

public import Determinant.Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

@[expose] public section

open InverseCompletion

namespace MobiusDeterminant

/-- Match the Bézout lift from frozen Poisson summation to the canonical inverse
used by the incomplete Kloosterman bound, for arbitrary signed frequency. -/
theorem bezout_fourier_eq_inverse (m r N : ℕ) [NeZero r] (hcp : m.Coprime r) (h : ℤ) :
    fourier h (((((Nat.gcdA m r * N : ℤ) : ℝ)/r) : ℝ) : UnitAddCircle) =
    eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((m : ZMod r)⁻¹.val : ℕ) : ℝ))/r) := by
  have hmod : ((m : ℤ)*Nat.gcdA m r) ≡ 1 [ZMOD (r : ℤ)] := by
    simpa [hcp.gcd_eq_one] using Int.gcd_a_modEq m r
  have hinv : (m : ZMod r)⁻¹ = (Nat.gcdA m r : ZMod r) := by
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  let v : ℕ := (m : ZMod r)⁻¹.val
  obtain ⟨t,ht⟩ : (r : ℤ) ∣ Nat.gcdA m r - (v : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ r).mp
    simpa only [v,Int.cast_natCast,ZMod.natCast_zmod_val] using hinv
  have htR : (Nat.gcdA m r : ℝ) - v = (r : ℝ)*t := by exact_mod_cast ht
  rw [fourier_coe_apply]
  calc
    _ = eC (((h : ℝ)*Nat.gcdA m r*N)/r) := by
      unfold eC
      congr 1
      push_cast
      ring
    _ = _ := by
      apply eC_eq_of_int_sub (k := h*N*t)
      change _ - (((h*(N : ℤ) : ℤ) : ℝ)*v)/r = _
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne r)]
      linear_combination (h : ℝ)*(N : ℝ)*htR

end MobiusDeterminant
