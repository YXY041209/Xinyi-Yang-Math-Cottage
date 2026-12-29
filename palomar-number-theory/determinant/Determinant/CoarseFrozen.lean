module

public import Determinant.FrozenRows
public import Determinant.AlphaMean
public import Determinant.CellBound

@[expose] public section

namespace MobiusDeterminant

/-- A uniform bound for a weighted cell and the first moment of the row's
arithmetic coefficient control the sum of absolute row errors. -/
theorem finite_rows_of_cell_l1
    (J : Finset ℕ) (good : ℕ → ℕ → Prop) [DecidableRel good]
    (α a b : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (cell : ∀ r ∈ J, ∀ m ∈ J, good m r → |a m * b r * Δ m r| ≤ K) :
    (∑ r ∈ J, |∑ m ∈ J.filter (fun m => good m r), α m*a m*b r*Δ m r|) ≤
    (J.card : ℝ) * (∑ m ∈ J, |α m|) * K := by
  classical
  calc
    _ ≤ ∑ r ∈ J, ((∑ m ∈ J, |α m|)*K) := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ ≤ ∑ m ∈ J.filter (fun m => good m r), |α m*a m*b r*Δ m r| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ J.filter (fun m => good m r), |α m| * K := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' := Finset.mem_filter.mp hm
          rw [show α m*a m*b r*Δ m r = α m*(a m*b r*Δ m r) by ring, abs_mul]
          exact mul_le_mul_of_nonneg_left (cell r hr m hm'.1 hm'.2) (abs_nonneg _)
        _ ≤ ∑ m ∈ J, |α m| * K :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m _ _ => mul_nonneg (abs_nonneg _) hK)
        _ = _ := (Finset.sum_mul ..).symm
    _ = _ := by simp [mul_assoc]

/-- The number of rows is at most the square root of the determinant size;
this gives the frozen power of N for every epsilon at least one fourth. -/
theorem square_floor_le_frozen_power {ε : ℝ} (hε : 1/4 ≤ ε)
    {N : ℕ} (hN : 1 ≤ N) :
    ((⌊Real.sqrt (N : ℝ)⌋₊ : ℕ) : ℝ)^2 ≤ (N : ℝ)^(3/4+ε) := by
  have ht := Nat.floor_le (Real.sqrt_nonneg (N : ℝ))
  calc
    _ ≤ (Real.sqrt (N : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2
    _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    _ = (N : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)


/-- Common pointwise interface for the compactly supported smooth test weights. -/
def FrozenCellCondition (w : Fin 4 → ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (N m r : ℕ), 4 ≤ N → m.Coprime r → 0 < r →
    let U := Real.sqrt N
    let J := Finset.Icc 1 ⌊U⌋₊
    let W := fun (x : ℝ) =>
      w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    |w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
      ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) -
        (∫ x : ℝ, W x)/(r : ℝ))| ≤ K

/-- The frozen determinant estimate, with the original range, sum and normalization. -/
def FrozenDeterminantBudget (w : Fin 4 → ℝ → ℝ) (ε C : ℝ) : Prop :=
  ∀ (N D : ℕ), 4 ≤ N → Even N → 1 ≤ D → D^64 ≤ N^17 →
    ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      let U := Real.sqrt N
      let J := Finset.Icc 1 ⌊U⌋₊
      let α := fun m : ℕ =>
        ∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)
      let W := fun (m r : ℕ) (x : ℝ) =>
        w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
      let B := (J.product J).filter (fun mr => mr.2.Coprime N ∧ mr.1.Coprime mr.2)
      |∑ mr ∈ B,
        let m := mr.1
        let r := mr.2
        α m * β r * w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
          ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m r k) -
            (∫ x : ℝ, W m r x)/(r : ℝ))| ≤ C*(N : ℝ)^(3/4+ε)*(D : ℝ)^(7/8 : ℝ)

/-- Combining a uniform cell bound with the unconditional truncated Möbius
first moment gives the frozen estimate for every epsilon at least one fourth. -/
theorem coarse_frozen_from_cells (w : Fin 4 → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hcell : FrozenCellCondition w K) {ε : ℝ} (hε : 1/4 ≤ ε) :
    FrozenDeterminantBudget w ε (3*K) := by
  classical
  intro N D hN _ hD _
  apply (frozen_bound_iff_rows w N D _).mpr
  let U := Real.sqrt (N : ℝ)
  let T := ⌊U⌋₊
  let J := Finset.Icc 1 T
  let α := fun m : ℕ => ∑ d ∈ m.divisors.filter (fun d => d ≤ D),
    (ArithmeticFunction.moebius d : ℝ)
  let a := fun m : ℕ => w 0 ((m : ℝ)/U)
  let b := fun r : ℕ => w 1 ((r : ℝ)/U)
  let W := fun (m r : ℕ) (x : ℝ) => w 2 (x/U)*w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
  let Δ := fun (m r : ℕ) =>
    (∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W m r k) - (∫ x : ℝ, W m r x)/(r : ℝ)
  let good := fun (m r : ℕ) => r.Coprime N ∧ m.Coprime r
  have hc : ∀ r ∈ J, ∀ m ∈ J, good m r → |a m * b r * Δ m r| ≤ K := by
    intro r hr m _ hg
    exact hcell N m r hN hg.2 (Finset.mem_Icc.mp hr).1
  have ht : (J.card : ℝ) = (T : ℝ) := by simp [J,Nat.card_Icc]
  have hs : (∑ m ∈ J, |α m|) ≤ 3*(T : ℝ)*(D : ℝ)^(7/8 : ℝ) := alpha_L1 T D hD
  have hPow : (T : ℝ)^2 ≤ (N : ℝ)^(3/4+ε) := square_floor_le_frozen_power hε (by omega)
  calc
    _ ≤ (J.card : ℝ) * (∑ m ∈ J, |α m|) * K := finite_rows_of_cell_l1 J good α a b Δ hK hc
    _ ≤ (T : ℝ) * (3*(T : ℝ)*(D : ℝ)^(7/8 : ℝ)) * K := by
      rw [ht]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) hK
    _ = 3*K*(T : ℝ)^2*(D : ℝ)^(7/8 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg D) _)



/-- The unconditional coarse branch of TH-8006 on its full frozen N,D,beta range. -/
theorem coarse_frozen (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1)
    (ε : ℝ) (hε : 1/4 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ FrozenDeterminantBudget w ε C := by
  obtain ⟨K,hK,hcell⟩ := frozen_cell_bound w hw
  exact ⟨3*K, by positivity, coarse_frozen_from_cells w hK.le hcell hε⟩


end MobiusDeterminant
