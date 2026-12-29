module

public import Determinant.FrozenDyadic
public import Determinant.ModeTotals
public import Determinant.MiddlePower
public import Determinant.CoarseFrozen

@[expose] public section

open Finset

namespace MobiusDeterminant

/-- A uniform estimate of each genuine frozen divisor block, before the arithmetic crossover. -/
def MiddleBlockCondition (w : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ N D A : ℕ, 4 ≤ N → 1 ≤ A → A ≤ D →
    (D : ℝ) ≤ Real.sqrt (N : ℝ) → ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) → ∀ h : ℤ, h ≠ 0 →
      let U := Real.sqrt (N : ℝ)
      ‖frozenDyadicBlock w U N D β A h‖ ≤ (C*U^δ/(1+|(h : ℝ)|^2))*middleBlockMin U A

private theorem block_count_absorb {δ U : ℝ} (hδ : 0 < δ) (hu : 1 ≤ U) {D : ℕ} (hD : 1 ≤ D)
    (hDU : (D : ℝ) ≤ U) :
    ((Nat.log 2 D+1 : ℕ) : ℝ) ≤ (1+1/(δ*Real.log 2))*U^δ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by exact_mod_cast hD : 0 < (D : ℝ)) hDU
  have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ U) hδ
  have hr := div_le_div_of_nonneg_right (hl.trans hlog) h2.le
  have hp := Real.one_le_rpow hu hδ.le
  apply (dyadic_count_le D hD).trans
  linarith [show U^δ/δ/Real.log 2 = (1/(δ*Real.log 2))*U^δ by ring]

theorem frozen_cutoff_le_sqrt {N D : ℕ} (hN : 1 ≤ N) (hcut : D^64 ≤ N^17) :
    (D : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hpow : (D^2)^32 ≤ N^32 := by
    rw [← pow_mul]
    exact hcut.trans (Nat.pow_le_pow_right hN (by decide : 17 ≤ 32))
  have hd := le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0) (Nat.zero_le N) hpow
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast hd)

theorem value_from_blocks (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (hblocks : MiddleBlockCondition w) (σ ε : ℝ) (hε : σ/2 < ε)
    (gate : ℝ → ℝ → Prop)
    (hpower : ∀ {U A D : ℝ}, 1 ≤ U → 1 ≤ A → A ≤ D → gate U D →
      middleBlockMin U A ≤ 2*(U^(3/2+σ)*D^(7/8 : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ N D : ℕ, 4 ≤ N → 1 ≤ D → (D : ℝ) ≤ Real.sqrt (N : ℝ) →
      gate (Real.sqrt (N : ℝ)) D → ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
        |frozenValue w N D β| ≤ K*(N : ℝ)^(3/4+ε)*(D : ℝ)^(7/8 : ℝ) := by
  let δ := ε-σ/2
  have hδ : 0 < δ := sub_pos.mpr hε
  obtain ⟨C,hC,hblock⟩ := hblocks δ hδ
  obtain ⟨K,hK,hmode⟩ := absolute_mode_sum
  let V := 1+1/(δ*Real.log 2)
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨K*V*(2*C),by positivity,fun N D hN hD hDU hgate β hβ => ?_⟩
  let U := Real.sqrt (N : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hU : 1 ≤ U := Real.one_le_sqrt.mpr (by exact_mod_cast hN1)
  have hu : 0 < U := by linarith
  let J := Nat.log 2 D+1
  let F := fun h : ℤ => if h=0 then 0 else ∑ j ∈ range J, frozenDyadicBlock w U N D β (2^j) h
  let R := (2*C)*U^(3/2+σ+δ)*(D : ℝ)^(7/8 : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hUjoin : U^δ*U^(3/2+σ) = U^(3/2+σ+δ) := by rw [←Real.rpow_add hu]; congr 1; ring
  have hsingle (j : ℕ) (hj : j ∈ range J) (h : ℤ) (hh : h ≠ 0) :
      ‖frozenDyadicBlock w U N D β (2^j) h‖ ≤ R/(1+|(h : ℝ)|^2) := by
    have hj' : j ≤ Nat.log 2 D := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have ha : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
    have hAD : (2:ℕ)^j ≤ D :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj').trans (Nat.pow_log_le_self 2 (by omega))
    have hmin := hpower hU (by exact_mod_cast ha : (1:ℝ) ≤ ((2^j : ℕ):ℝ))
      (by exact_mod_cast hAD : ((2^j : ℕ):ℝ) ≤ D) hgate
    apply (hblock N D (2^j) hN ha hAD hDU β hβ h hh).trans
    calc
      _ ≤ (C*U^δ/(1+|(h : ℝ)|^2))*(2*(U^(3/2+σ)*(D : ℝ)^(7/8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = _ := by dsimp [R]; rw [←hUjoin]; ring
  have hm (h : ℤ) (hh : h ≠ 0) : ‖F h‖ ≤ ((J : ℝ)*R)/(1+|(h : ℝ)|^2) := by
    simp only [F,ite_eq_right hh]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range J, R/(1+|(h : ℝ)|^2) := sum_le_sum fun j hj => hsingle j hj h hh
      _ = _ := by simp; ring
  have hsum := hmode F ((J : ℝ)*R) (mul_nonneg (Nat.cast_nonneg _) hR) (by simp [F]) hm
  have heq := frozenValue_eq_dyadic_blocks w hw N D hN1 β
  change ((frozenValue w N D β : ℝ) : ℂ) = ∑' h : ℤ, F h at heq
  have hval : |frozenValue w N D β| ≤ K*((J : ℝ)*R) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
    exact hsum
  have hj := block_count_absorb hδ hU hD hDU
  have hNpow : U^δ * U^(3/2+σ+δ) = (N : ℝ)^(3/4+ε) := by
    rw [← Real.rpow_add hu]
    dsimp [U]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; dsimp [δ]; ring
  calc
    _ ≤ _ := hval
    _ ≤ K*((V*U^δ)*R) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hR) hK.le
    _ = _ := by dsimp [R]; rw [← hNpow]; ring

/-- End-to-end transfer to the exact frozen target from the genuine divisor-block estimates. -/
theorem middle_frozen_from_blocks (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (hblocks : MiddleBlockCondition w) (ε : ℝ) (hε : 1/48 < ε) :
    ∃ C : ℝ, 0 < C ∧ FrozenDeterminantBudget w ε C := by
  obtain ⟨C,hC,H⟩ := value_from_blocks w hw hblocks (1/24) ε (by linarith) (fun _ _ => True)
    (fun hu ha had _ => middle_block_min_uniform hu ha had)
  refine ⟨C,hC,fun N D hN _ hD hcut β hβ => ?_⟩
  exact H N D hN hD (frozen_cutoff_le_sqrt (by omega) hcut) trivial β hβ

/-- All positive epsilon on the large-cutoff range, including every parity of N. -/
theorem middle_large_frozen_from_blocks (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (hblocks : MiddleBlockCondition w) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ, 4 ≤ N → 1 ≤ D → (N : ℝ)^(1/5 : ℝ) ≤ D →
      (D : ℝ) ≤ Real.sqrt (N : ℝ) → ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
        |frozenValue w N D β| ≤ C*(N : ℝ)^(3/4+ε)*(D : ℝ)^(7/8 : ℝ) := by
  obtain ⟨C,hC,H⟩ := value_from_blocks w hw hblocks 0 ε (by simpa) (fun U D => U^(2/5 : ℝ) ≤ D)
    (fun hu ha had hlarge => by simpa using middle_block_min_large hu ha had hlarge)
  refine ⟨C,hC,fun N D hN hD hlarge hDU => H N D hN hD hDU ?_⟩
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num at *
  exact hlarge

end MobiusDeterminant
