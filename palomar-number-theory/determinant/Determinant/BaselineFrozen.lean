module

public import Determinant.FrozenValue
public import Determinant.FrozenRowModes
public import Determinant.WeightedFiber
public import Determinant.RowTotals

@[expose] public section

open MeasureTheory InverseCompletion Finset
open scoped FourierTransform

namespace MobiusDeterminant

/-- The original row before summation, including the unrestricted cutoff. -/
theorem baseline_frozen_row (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ), 1 ≤ N →
      let U := Real.sqrt (N : ℝ)
      ∀ r ∈ Icc 1 ⌊U⌋₊, |frozenRow w N D r| ≤ C*(D:ℝ)*((r.divisors.card:ℝ)*Real.sqrt r*(1+Real.log r)) := by
  classical
  obtain ⟨A,hA,hfiber⟩ := frozen_single_frequency_fiber w hw
  obtain ⟨K,hK,hmode⟩ := absolute_mode_sum
  have hc : HasCompactSupport (fun x => |w 1 x|) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1/4 : ℝ)) (b := 1))
    intro x hx
    apply (hw 1).2
    exact fun hz => hx (by simp [hz])
  obtain ⟨B,hB⟩ := ((hw 1).1 0).continuous.abs.bddAbove_range_of_hasCompactSupport hc
  let M := 1+|B|
  have hM : 0 < M := by dsimp [M]; positivity
  have hweight (x : ℝ) : |w 1 x| ≤ M := by
    dsimp [M]; linarith [hB (show |w 1 x| ∈ Set.range (fun y => |w 1 y|) from ⟨x,rfl⟩),le_abs_self B]
  refine ⟨4*M*K*A,by positivity,?_⟩
  intro N D hN U
  have hU1 : 1 ≤ U := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hU : 0 < U := by linarith
  have hsq : U^2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  let Q (r : ℕ) : ℝ := (r.divisors.card : ℝ)*Real.sqrt r*(1+Real.log r)
  have hrow (r : ℕ) (hr : r ∈ Icc 1 ⌊U⌋₊) :
      |frozenRow w N D r| ≤ (4*M*K*A)*(D : ℝ)*Q r := by
    obtain ⟨hr1,hrT⟩ := mem_Icc.mp hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hrpos : (0 : ℝ) < r := by linarith
    have hrU : (r : ℝ) ≤ U := (Nat.cast_le.mpr hrT).trans (Nat.floor_le hU.le)
    have hQ : 0 ≤ Q r := by dsimp [Q]; have := Real.log_nonneg hrR; positivity
    have hnonneg : 0 ≤ (4*M*K*A)*(D : ℝ)*Q r := by positivity
    by_cases hcop : r.Coprime N
    swap
    · simpa [frozenRow,hcop] using hnonneg
    by_cases hw1 : w 1 ((r : ℝ)/U) = 0
    · have hz : w 1 ((r : ℝ)/Real.sqrt (N : ℝ)) = 0 := hw1
      simpa [frozenRow,hz] using hnonneg
    have hrlo : U/4 ≤ (r : ℝ) := by
      have HH := (le_div_iff₀ hU).mp ((hw 1).2 hw1).1
      linarith
    let b : ℝ := U/r
    have hb0 : 0 ≤ b := (div_pos hU hrpos).le
    have hb : b ≤ 4 := (div_le_iff₀ hrpos).mpr (by linarith)
    let F (d : ℕ) (h : ℤ) : ℂ := if h = 0 then 0 else
      ∑ l ∈ (Icc 1 (⌊U⌋₊/d)).filter (fun l => (d*l).Coprime r),
        𝓕 (normalizedWeight w (((d*l : ℕ) : ℝ)/U,b)) ((h : ℝ)*b) *
          eC ((((h*(N : ℤ) : ℤ) : ℝ) * (((((d*l : ℕ) : ZMod r)⁻¹).val : ℕ) : ℝ))/r)
    have hF (d : ℕ) (hd : d ∈ Icc 1 D) :
        ‖∑' h : ℤ, F d h‖ ≤ K*(Q r*A) := by
      apply hmode (F d) (Q r*A) (mul_nonneg hQ hA.le) (by simp [F])
      intro h hh
      simpa only [F, ite_eq_right hh, b,Q,zero_mul,mul_zero,eC_zero,one_mul,mul_one,mul_comm] using
        hfiber U r d N h 0 hU (mem_Icc.mp hd).1 hrlo hrU hcop hh
    have hsum :
        ‖∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℂ)*(∑' h : ℤ, F d h)‖ ≤
          (D : ℝ)*(K*(Q r*A)) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _d ∈ Icc 1 D, K*(Q r*A) := by
          apply sum_le_sum
          intro d hd
          have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans
            (by simpa only [one_mul] using hF d hd)
        _ = _ := by simp [Nat.card_Icc]
    have heq : ((frozenRow w N D r : ℝ) : ℂ) = ((w 1 (r/U) : ℝ) : ℂ) * (b : ℂ) *
        ∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℂ)*(∑' h : ℤ, F d h) :=
      frozen_row_modes w hw N D r hU hsq hcop hrlo hrU
    calc
      _ = ‖((frozenRow w N D r : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ ≤ (M*4)*((D : ℝ)*(K*(Q r*A))) := by
        rw [heq,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
          Real.norm_eq_abs,abs_of_nonneg hb0]
        exact mul_le_mul (mul_le_mul (hweight _) hb hb0 hM.le) hsum (norm_nonneg _)
          (by positivity)
      _ = _ := by ring
  exact hrow

/-- The direct divisor-by-divisor Weil estimate, with unrestricted cutoff D. -/
theorem baseline_frozen (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ), 1 ≤ N →
      let U := Real.sqrt (N : ℝ)
      ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
        |frozenValue w N D β| ≤ C*(U*Real.sqrt U*(1+Real.log U)^2)*(D : ℝ) := by
  obtain ⟨C,hC,H⟩ := baseline_frozen_row w hw
  refine ⟨C,hC,?_⟩
  intro N D hN U
  apply (frozenValue_bound_iff_rows w N D _).mpr
  have hU1 : 1 ≤ U := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  let Q (r : ℕ) : ℝ := (r.divisors.card:ℝ)*Real.sqrt r*(1+Real.log r)
  calc
    _ ≤ ∑ r ∈ Icc 1 ⌊U⌋₊, C*(D : ℝ)*Q r := sum_le_sum (H N D hN)
    _ = C*(D : ℝ)*∑ r ∈ Icc 1 ⌊U⌋₊, Q r := (mul_sum ..).symm
    _ ≤ C*(D : ℝ)*(U*Real.sqrt U*(1+Real.log U)^2) :=
      mul_le_mul_of_nonneg_left (total_row_cost hU1) (by positivity)
    _ = _ := by ring

end MobiusDeterminant
