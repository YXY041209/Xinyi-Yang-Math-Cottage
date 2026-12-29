module

public import Mathlib

@[expose] public section

namespace MobiusDeterminant

/-- Support of both weights localizes the real summation variable before Poisson summation. -/
theorem weight_window {f g : ℝ → ℝ}
    (hf : Function.support f ⊆ Set.Icc (1 / 4 : ℝ) 1)
    (hg : Function.support g ⊆ Set.Icc (1 / 4 : ℝ) 1)
    {U N m r x : ℝ} (hU : 0 < U) (hr : 0 < r)
    (hx : f (x / U) * g ((N - m*x) / (r*U)) ≠ 0) :
    U / 4 ≤ x ∧ x ≤ U ∧ r*U/4 ≤ N-m*x ∧ N-m*x ≤ r*U := by
  have h1 := hf (show x / U ∈ Function.support f from left_ne_zero_of_mul hx)
  have h2 := hg (show (N-m*x)/(r*U) ∈ Function.support g from right_ne_zero_of_mul hx)
  have hrU := mul_pos hr hU
  obtain ⟨ha, hb⟩ := h1
  obtain ⟨hc, hd⟩ := h2
  have ha' := (le_div_iff₀ hU).mp ha
  have hb' := (div_le_iff₀ hU).mp hb
  have hc' := (le_div_iff₀ hrU).mp hc
  have hd' := (div_le_iff₀ hrU).mp hd
  exact ⟨by linarith, by simpa using hb', by linarith, by simpa using hd'⟩

/-- Every nonzero integer sample already lies in the frozen finite box. -/
theorem integer_sample_in_box {f g : ℝ → ℝ}
    (hf : Function.support f ⊆ Set.Icc (1 / 4 : ℝ) 1)
    (hg : Function.support g ⊆ Set.Icc (1 / 4 : ℝ) 1)
    {U : ℝ} {m r N : ℕ} {z : ℤ} (hU : 0 < U) (hr : 0 < r)
    (hx : f ((z : ℝ)/U) * g (((N : ℝ)-(m : ℝ)*z)/((r : ℝ)*U)) ≠ 0) :
    0 ≤ z ∧ z.toNat ∈ Finset.Icc 1 ⌊U⌋₊ ∧ m*z.toNat ≤ N := by
  obtain ⟨ha, hb, hc, _⟩ := weight_window hf hg hU (by exact_mod_cast hr) hx
  have hzR : (0 : ℝ) < z := by linarith
  have hz : 0 < z := by exact_mod_cast hzR
  have he : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
  have hmul : 0 ≤ (r : ℝ)*U := mul_nonneg (Nat.cast_nonneg _) hU.le
  refine ⟨hz.le, Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (he.trans_le hb)⟩, ?_⟩
  exact_mod_cast (show (m : ℝ) * z.toNat ≤ (N : ℝ) by rw [he]; linarith)

end MobiusDeterminant
