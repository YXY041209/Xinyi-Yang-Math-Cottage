module

public import Determinant.WeightWindow

@[expose] public section

open MeasureTheory

namespace MobiusDeterminant

private theorem window_sample_card_le_five {m r N : ℕ} {U : ℝ}
    (hU : 0 < U) (hr : 0 < r) (hm : m.Coprime r) (hwidth : U ≤ 4*(r : ℝ)) :
    ((Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k)).card ≤ 5 := by
  classical
  let S := (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k)
  have hmod {k : ℕ} (hk : k ∈ S) : m*k ≡ N [MOD r] := by
    obtain ⟨_, hle, hd⟩ := Finset.mem_filter.mp hk
    exact (Nat.modEq_iff_dvd' hle).mpr hd
  have hcount := Finset.card_le_card_of_injOn (s := S) (t := Finset.range 5)
    (fun k => k/r) (by
      intro k hk
      have hreal := (Nat.le_floor_iff hU.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hk4 : k ≤ 4*r := by exact_mod_cast hreal.trans hwidth
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr (by omega))) (by
      intro k hk j hj hq
      have he : k % r = j % r :=
        Nat.ModEq.cancel_left_of_coprime hm.symm.gcd_eq_one ((hmod hk).trans (hmod hj).symm)
      change k/r = j/r at hq
      have h := Nat.mod_add_div k r
      rw [he, hq, Nat.mod_add_div] at h
      exact h.symm)
  simpa only [Finset.card_range] using hcount

private theorem weight_abs_bound (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ i x, |w i x| ≤ M := by
  classical
  have hb (i : Fin 4) : ∃ B : ℝ, ∀ x : ℝ, |w i x| ≤ B := by
    have hc := (hw i).1 0 |>.continuous.abs
    have hcompact : HasCompactSupport (fun x => |w i x|) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1/4 : ℝ)) (b := 1))
      intro x hx
      apply (hw i).2
      intro hz
      exact hx (by simp [hz])
    obtain ⟨B, hB⟩ := hc.bddAbove_range_of_hasCompactSupport hcompact
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  choose b hb using hb
  refine ⟨1 + ∑ i : Fin 4, |b i|, by positivity, fun i x => ?_⟩
  have hs := Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin 4 => |b i|)
    (fun i _ => abs_nonneg (b i)) (Finset.mem_univ i)
  linarith [hb i x, le_abs_self (b i)]

/-- Uniform single-cell bound for TH-8006, with the two outer window weights included. -/
theorem frozen_cell_bound (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N m r : ℕ), 4 ≤ N → m.Coprime r → 0 < r →
      let U := Real.sqrt N
      let J := Finset.Icc 1 ⌊U⌋₊
      let W := fun x : ℝ => w 2 (x/U) * w 3 (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
      |w 0 ((m : ℝ)/U) * w 1 ((r : ℝ)/U) *
        ((∑ k ∈ J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) -
          (∫ x : ℝ, W x)/(r : ℝ))| ≤ K := by
  classical
  obtain ⟨M,hM,hb⟩ := weight_abs_bound w hw
  refine ⟨9*M^4, by positivity, ?_⟩
  intro N m r hN hm hr U J W
  have hU : 0 < U := by dsimp [U]; positivity
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  by_cases hz : w 1 ((r : ℝ)/U) = 0
  · simp [hz, hM.le]
  have hlow := ((hw 1).2 (Function.mem_support.mpr hz)).1
  have hwidth : U ≤ 4*(r : ℝ) := by
    have hh := (le_div_iff₀ hU).mp hlow
    linarith
  let S := J.filter (fun k => m*k ≤ N ∧ r ∣ N-m*k)
  have hcount : (S.card : ℝ) ≤ 5 := by
    exact_mod_cast window_sample_card_le_five (N := N) hU hr hm hwidth
  have hW (x : ℝ) : |W x| ≤ M^2 := by
    dsimp [W]
    rw [abs_mul, sq]
    exact mul_le_mul (hb 2 _) (hb 3 _) (abs_nonneg _) hM.le
  have hsum : |∑ k ∈ S, W k| ≤ 5*M^2 := calc
    _ ≤ ∑ k ∈ S, |W k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ S, M^2 := Finset.sum_le_sum fun k _ => hW k
    _ = (S.card : ℝ)*M^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg M)
  have hloc : (∫ x in Set.Icc 0 U, W x) = ∫ x : ℝ, W x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hn
    obtain ⟨h1,h2,_,_⟩ := weight_window (hw 2).2 (hw 3).2 hU hrR hn
    exact hx ⟨by linarith, h2⟩
  have hI : |∫ x : ℝ, W x| ≤ M^2*U := by
    rw [← hloc]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := W)
      (isCompact_Icc (a := 0) (b := U)).measure_lt_top (fun x _ => (Real.norm_eq_abs _).trans_le (hW x))
    simpa only [Real.norm_eq_abs, Real.volume_real_Icc_of_le hU.le, sub_zero] using h
  have hquot : |(∫ x : ℝ, W x)/(r : ℝ)| ≤ 4*M^2 := by
    rw [abs_div, abs_of_pos hrR, div_le_iff₀ hrR]
    calc
      _ ≤ M^2 * U := hI
      _ ≤ M^2 * (4*(r : ℝ)) := mul_le_mul_of_nonneg_left hwidth (sq_nonneg M)
      _ = _ := by ring
  have hdiff : |(∑ k ∈ S, W k) - (∫ x : ℝ, W x)/(r : ℝ)| ≤ 9*M^2 :=
    (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ M*M*(9*M^2) := mul_le_mul
      (mul_le_mul (hb 0 _) (hb 1 _) (abs_nonneg _) hM.le) hdiff (abs_nonneg _) (by positivity)
    _ = _ := by ring

end MobiusDeterminant
