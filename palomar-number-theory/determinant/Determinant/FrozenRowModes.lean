module

public import Determinant.NormalizedCell
public import Determinant.PoissonInverse
public import Determinant.DivisorFibers
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

open MeasureTheory InverseCompletion
open scoped FourierTransform

namespace MobiusDeterminant

/-- Exact fixed-modulus expansion of the frozen real row, after grouping by the divisor
of m and interchanging each finite quotient sum with its absolutely convergent modes. -/
theorem frozen_row_modes (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1)
    (N D r : ℕ) {U : ℝ} (hU : 0 < U) (hsq : U^2 = (N : ℝ))
    (hrN : r.Coprime N) (hrlo : U/4 ≤ (r : ℝ)) (hrhi : (r : ℝ) ≤ U) :
    let J := Finset.Icc 1 ⌊U⌋₊
    let α := fun m : ℕ =>
      ∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)
    let W := fun (m : ℕ) (x : ℝ) => w 2 (x/U) * w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    let δ := fun m : ℕ => (∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m k) -
      (∫ x : ℝ, W m x)/(r : ℝ)
    ((∑ m ∈ J.filter (fun m => r.Coprime N ∧ m.Coprime r),
        α m * w 0 (m/U) * w 1 (r/U) * δ m : ℝ) : ℂ) =
      ((w 1 (r/U) : ℝ) : ℂ) * ((U/r : ℝ) : ℂ) *
        ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℂ) *
          ∑' h : ℤ, if h = 0 then 0 else
            ∑ l ∈ (Finset.Icc 1 (⌊U⌋₊/d)).filter (fun l => (d*l).Coprime r),
              𝓕 (normalizedWeight w (((d*l : ℕ) : ℝ)/U,U/r)) ((h : ℝ)*(U/r)) *
                eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((((d*l : ℕ) : ZMod r)⁻¹).val : ℕ) : ℝ))/r) := by
  classical
  intro J α W δ
  have hrR : (0 : ℝ) < r := by linarith
  have hr : 0 < r := by exact_mod_cast hrR
  let _ : NeZero r := ⟨hr.ne'⟩
  let b : ℝ := U/r
  let Y (m : ℕ) (h : ℤ) :=
    𝓕 (normalizedWeight w ((m : ℝ)/U,b)) ((h : ℝ)*b) *
      eC ((((h*(N : ℤ) : ℤ) : ℝ) * ((((m : ZMod r)⁻¹).val : ℕ) : ℝ))/r)
  let Z (m : ℕ) (h : ℤ) : ℂ := if h = 0 then 0 else Y m h
  let H (m : ℕ) : ℂ := if m.Coprime r then ∑' h : ℤ, Z m h else 0
  let μ (d : ℕ) : ℂ := ArithmeticFunction.moebius d
  have ha (m : ℕ) : ((α m : ℝ) : ℂ) = ∑ d ∈ m.divisors.filter (fun d => d ≤ D), μ d := by
    simp [α, μ, Complex.ofReal_sum]
  have hc (m : ℕ) (hm : m.Coprime r) :
      ((w 0 (m/U) : ℝ) : ℂ) * ((δ m : ℝ) : ℂ) = (b : ℂ) * ∑' h : ℤ, Z m h := by
    simpa only [Z,Y,b,bezout_fourier_eq_inverse m r N hm] using
      frozen_normalized_cell w hw hU hr hm hsq
  have hrow : ((∑ m ∈ J.filter (fun m => r.Coprime N ∧ m.Coprime r),
        α m * w 0 (m/U) * w 1 (r/U) * δ m : ℝ) : ℂ) =
      ((w 1 (r/U) : ℝ) : ℂ) * (b : ℂ) *
        ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, (∑ d ∈ m.divisors.filter (fun d => d ≤ D), μ d) * H m := by
    rw [Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.Coprime r
    · simp only [H, ite_eq_left hm, ite_eq_left (And.intro hrN hm), Complex.ofReal_mul]
      rw [show ((α m : ℝ) : ℂ) * (w 0 (m/U) : ℝ) * (w 1 (r/U) : ℝ) * (δ m : ℝ) =
          (w 1 (r/U) : ℝ) * ((α m : ℝ) : ℂ) * ((w 0 (m/U) : ℝ) * ((δ m : ℝ) : ℂ)) by ring,
        hc m hm,ha]
      ring
    · simp [hm,H]
  obtain ⟨C,hC,hdec⟩ := frozen_weight_decay w hw 2
  have hb : b ∈ Set.Icc (1 : ℝ) 4 :=
    ⟨(one_le_div hrR).mpr hrhi,(div_le_iff₀ hrR).mpr (by linarith)⟩
  have hs (m : ℕ) (hm : m ≤ ⌊U⌋₊) : Summable (Z m) := by
    have hu : (m : ℝ)/U ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hU.le,
       (div_le_one hU).mpr ((by exact_mod_cast hm : (m : ℝ) ≤ (⌊U⌋₊ : ℕ)).trans (Nat.floor_le hU.le))⟩
    have hsum : Summable (fun h : ℤ => 1/(h : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
    apply Summable.of_norm_bounded (hsum.mul_left C)
    intro h
    by_cases hh : h = 0
    · simp [Z,hh]
    · simp only [Z,hh,ite_false,Y,norm_mul,norm_eC,mul_one,mul_one_div]
      have hpos : 0 < (h : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hh)
      apply (le_div_iff₀ hpos).mpr
      have Hdec := hdec ((m : ℝ)/U) hu b hb h
      rw [sq_abs] at Hdec
      nlinarith [norm_nonneg (𝓕 (normalizedWeight w ((m : ℝ)/U,b)) ((h : ℝ)*b))]
  rw [hrow, divisor_fiber_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  let L := (Finset.Icc 1 (⌊U⌋₊/d)).filter (fun l => (d*l).Coprime r)
  have hswitch : (∑ l ∈ L, ∑' h : ℤ, Z (d*l) h) = ∑' h : ℤ, ∑ l ∈ L, Z (d*l) h := by
    symm
    apply Summable.tsum_finsetSum
    intro l hl
    apply hs
    exact (Nat.mul_le_mul_left d (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2).trans
      (by simpa [Nat.mul_comm] using Nat.div_mul_le_self ⌊U⌋₊ d)
  calc
    _ = ∑ l ∈ L, ∑' h : ℤ, Z (d*l) h := by simp only [L,Finset.sum_filter,H]
    _ = _ := hswitch
    _ = _ := by
      apply tsum_congr
      intro h
      by_cases hh : h = 0 <;> simp [hh,Z,Y,b,L]

end MobiusDeterminant
