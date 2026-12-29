module

public import Predecessors.Low

@[expose] public section

namespace OpenProblems.QEDM147.Brun
open Finset Filter Real
noncomputable section

def start (x : ℕ) : ℝ := L x ^ (1 / 10 : ℝ)

def usable (x n : ℕ) : Prop :=
  1 ≤ L x ∧ 2 ≤ start x ∧ 16 * (128^n * start x) ≤ L x ^ (3/10 : ℝ)

open Classical in
def nb (x : ℕ) := Nat.findGreatest (usable x) x

theorem usable_at {x : ℕ} (hx : 0 < nb x) : usable x (nb x) := by
  classical
  exact (Nat.findGreatest_eq_iff (P := usable x) (k := x) (m := nb x) |>.mp rfl).2.1 hx.ne'

theorem growing : Tendsto nb atTop atTop := by
  classical
  rw [tendsto_atTop]
  intro n
  filter_upwards [eventually_ge_atTop n,tendsto_L.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp tendsto_L).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (show (0:ℝ)<1/5 by norm_num)).comp tendsto_L).eventually_ge_atTop
      (16 * 128^n)] with x hx hl hb hu
  change 16 * 128^n ≤ (L x)^(1/5:ℝ) at hu
  have hp : 0 < L x := by linarith
  apply Nat.le_findGreatest (P := usable x) hx
  refine ⟨hl,hb,?_⟩
  rw [← mul_assoc,show (3/10:ℝ) = 1/5 + 1/10 by norm_num, Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right hu (by unfold start; positivity)

def width (x : ℕ) (i : Fin (nb x)) : ℝ := 128^(i.val+1) * start x

theorem width_bounds (x : ℕ) (i : Fin (nb x)) :
    2 ≤ width x i ∧ Real.log (lowCut x) ≤ width x i ∧
      16 * width x i ≤ L x ^ (3/10:ℝ) := by
  obtain ⟨_,hb,hu⟩ := usable_at (Nat.zero_lt_of_lt i.isLt)
  have h₀ : 0 ≤ start x := by linarith
  have hl : 128 ≤ (128:ℝ)^(i.val+1) := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 128 by norm_num)
      (Nat.succ_le_succ (Nat.zero_le i.val))
  have hmul : 128 * start x ≤ width x i := mul_le_mul_of_nonneg_right hl h₀
  have hlog : Real.log (lowCut x) ≤ start x + 1 := (ceil_exp_log h₀).2
  refine ⟨by linarith,by linarith,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128)
      (show i.val+1 ≤ nb x from i.isLt)) h₀) (by norm_num)) hu

theorem width_step {x : ℕ} {i j : Fin (nb x)} (h : i < j) :
    16 * width x i ≤ width x j := by
  have hp := (width_bounds x i).1
  have h₀ := (usable_at (Nat.zero_lt_of_lt i.isLt)).2.1
  calc
    _ ≤ 128 * width x i := by linarith
    _ = (128:ℝ)^(i.val+1+1) * start x := by unfold width; rw [pow_succ _ (i.val+1)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128)
      (Nat.succ_le_succ (show i.val+1 ≤ j.val from h))) (by linarith)

/-- 取 c = 16、κ = 1/10、θ = 3/10，第一段从序号 1 起。 -/
def family (k x : ℕ) : Bands (cutoff x) where
  N := nb x
  K := k
  B := fun i => intervalPrimes (width x i)
  prime := fun _ _ h => (mem_intervalPrimes.mp h).1
  disj := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact intervalPrimes_disjoint (width_step h)
    · exact (intervalPrimes_disjoint (width_step h)).symm
  small := by
    intro i p hp
    have hx := (usable_at (Nat.zero_lt_of_lt i.isLt)).1
    have h := (width_bounds x i).2.2.trans (Real.rpow_le_rpow_of_exponent_le hx
      (show (3/10:ℝ) ≤ 9/10 by norm_num))
    exact Nat.cast_le (α := ℝ) |>.mp (((mem_intervalPrimes.mp hp).2.2.trans
      (Real.exp_le_exp.mpr h)).trans (Nat.le_ceil _))

theorem above_low (k x : ℕ) : ∀ i, ∀ p ∈ (family k x).B i, lowCut x < p := by
  intro i p hp
  have hp' : Real.exp (width x i) < p := (mem_intervalPrimes.mp hp).2.1
  have hpos : 0 < (lowCut x : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have he := Real.exp_le_exp.mpr (width_bounds x i).2.1
  rw [Real.exp_log hpos] at he
  exact_mod_cast he.trans_lt hp'

theorem band_mass (k x : ℕ) (i : Fin (family k x).N) :
    1/8 ≤ Bands.reciprocalMass ((family k x).B i) ∧
      Bands.reciprocalMass ((family k x).B i) ≤ 64 := by
  simpa only [family, Bands.reciprocalMass, one_div] using!
    band_bounds (width x i) (width_bounds x i).1

theorem mass_diverges (k : ℕ) :
    Tendsto (fun x => Bands.reciprocalMass (family k x).primes) atTop atTop := by
  have ht : Tendsto (fun x => (nb x : ℝ) * (1/8:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp growing).atTop_mul_const (by norm_num)
  refine tendsto_atTop_mono ?_ ht
  intro x
  let P := family k x
  have hd : (↑(univ : Finset (Fin P.N)) : Set (Fin P.N)).PairwiseDisjoint P.B :=
    fun i _ j _ h => P.disj i j h
  unfold Bands.reciprocalMass Bands.primes
  rw [sum_biUnion hd]
  have he := sum_le_sum (s := (univ : Finset (Fin P.N))) fun i _ => (band_mass k x i).1
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at he
  exact he

theorem size_family (k : ℕ) :
    ∀ᶠ x in atTop, (family k x).primes.card ≤ x := by
  filter_upwards [tendsto_L.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with x hx hx0
  have h : cutoff x ≤ x := by
    apply Nat.ceil_le.mpr
    refine (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hx
      (show (9/10:ℝ) ≤ 1 by norm_num))).trans_eq ?_
    rw [Real.rpow_one,L, Real.exp_log (by positivity)]
  have hs : (family k x).primes ⊆ Icc 1 x := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_Icc.mpr ⟨((family k x).prime i p hi).pos,((family k x).small i p hi).trans h⟩
  simpa [Nat.card_Icc] using card_le_card hs

theorem weight_nonneg (B : ℝ) (x m : ℕ) : 0 ≤ weight B x m :=
  model_nonneg _ small_prime x m

theorem square_zero {B : ℝ} (hB : 0 < B) (k : ℕ) :
    Tendsto (fun x => weighted x (weight B x) (family k x).squareHit) atTop (nhds 0) := by
  apply Bands.log_square_zero (family k) lowCut _ 1 (1/10) zero_le_one
    (weight_nonneg B) (Eventually.of_forall (above_low k)) (lowCut_dominates _)
  filter_upwards [small_mass hB (show (0:ℝ) < 1/10 by norm_num),
    tendsto_L.eventually_ge_atTop 1] with x hm hx
  intro m _
  rw [one_mul]
  change model _ _ _ ≤ L x ^ (1/10:ℝ) / x
  unfold model
  split
  · exact div_le_div_of_nonneg_right hm (by positivity)
  · positivity

theorem loss_zero {B : ℝ} (hB : 0 < B) (k : ℕ) :
    Tendsto (fun x => (family k x).loss x (weight B x)) atTop (nhds 0) :=
  Bands.model_loss_zero (family k) k 64 lowCut (weight B) (weight_nonneg B)
    (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun x i => (band_mass k x i).2)
    (size_family k) (mass_diverges k) (Eventually.of_forall (above_low k))
    (low_sieve_zero hB) (square_zero hB k)

/-- 对具体筛模型和区间族，尚需证明的余因子比较。 -/
def Cofactor : Prop :=
  ∃ (B : ℝ) (k : ℕ), 0 < B ∧ 1 ≤ k ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      weighted x (weight B x) ((family k x).expand f) - δ ≤
        primeAverage x ((family k x).expand f)

theorem claim_of_cofactor (h : Cofactor) : Claim := by
  obtain ⟨B,k,hB,_,hc⟩ := h
  exact claim_of_subpower_bands cutoff (family k) (weight B)
    (cutoff_large.mono fun _ h => le_trans (by decide : 1 ≤ 2) h) (weight_nonneg B)
    cutoff_log (sieve_zero hB) (loss_zero hB k) hc

#print axioms growing
#print axioms mass_diverges
#print axioms square_zero
#print axioms loss_zero
#print axioms claim_of_cofactor
end
end OpenProblems.QEDM147.Brun
