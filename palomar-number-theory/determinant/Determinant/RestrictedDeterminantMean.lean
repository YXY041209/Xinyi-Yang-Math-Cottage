module

public import Determinant.DeterminantCollisions

@[expose] public section

open Finset

namespace MobiusDeterminant

theorem residue_dual_bound (T : ℕ) (S : Finset ℕ) (b : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ) (hf : ∀ r n, 0≤F r n) (hmod : ∀ r n, F r n=F r (n%r))
    (B : ℝ) (hB : 0≤B)
    (hav : ∀ r∈Icc 1 T, (∑ n∈range r, F r n)/(r:ℝ) ≤ B) :
    (∑ n∈S, b n*∑ r∈Icc 1 T, Real.sqrt (F r n))^2 ≤
      (∑ r∈Icc 1 T,∑ a∈range r,(residueCharge S b r a)^2)*((T:ℝ)^2*B) := by
  let R := Icc 1 T
  let P := R.sigma (fun r => range r)
  let f := fun p : Σ _ : ℕ, ℕ => residueCharge S b p.1 p.2
  let g := fun p : Σ _ : ℕ, ℕ => Real.sqrt (F p.1 p.2)
  have he : (∑ n∈S, b n*∑ r∈R, Real.sqrt (F r n)) = ∑ p∈P, f p*g p := by
    simp_rw [mul_sum]
    rw [sum_comm,sum_sigma]
    apply sum_congr rfl
    intro r hr
    rw [charge_dual S b (fun a => Real.sqrt (F r a)) (mem_Icc.mp hr).1]
    apply sum_congr rfl
    intro n _
    rw [←hmod]
  have hg : (∑ p∈P, (g p)^2)≤(T:ℝ)^2*B := by
    rw [sum_sigma]
    calc
      _ ≤ ∑ _r∈R, B*(T:ℝ) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hr1,hrT⟩ := mem_Icc.mp hr
        have hr0 : 0<(r:ℝ) := by exact_mod_cast hr1
        simp only [g,Real.sq_sqrt (hf _ _)]
        exact ((div_le_iff₀ hr0).mp (hav r hr)).trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr hrT) hB)
      _ = _ := by simp [R,Nat.card_Icc]; ring
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq P f g).trans
  apply (mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  rw [sum_sigma]

/-- A uniform second moment on an arbitrary selected set of determinants.
The cutoff can be chosen independently for each determinant. -/
theorem restricted_determinant_mean (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T → ∀ S : Finset ℕ, S⊆range (T^2) →
      ∀ D : ℕ → ℕ, (∑ n∈S, (frozenRowTotal w n (D n))^2) ≤
       C*(T:ℝ)^(3+η)*((T:ℝ)+S.card) := by
  let δ := η/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,HK⟩ := weighted_charge_bound δ hδ
  obtain ⟨M,hM,HM⟩ := maximal_row_envelope w hw δ hδ
  have hk : 0<K := by linarith
  refine ⟨K*M,by positivity,?_⟩
  intro T hT S hS D
  obtain ⟨F,hF,hmod,hdom,hav⟩ := HM T D
  let b := fun n => frozenRowTotal w n (D n)
  let E := ∑ n∈S, (b n)^2
  let B := M*(T:ℝ)^(1+δ)
  have ht1 : 1≤(T:ℝ) := by exact_mod_cast hT
  have ht : 0<(T:ℝ) := by linarith
  have hb (n : ℕ) : 0≤b n := frozenRowTotal_nonneg ..
  have hB : 0≤B := by dsimp [B]; positivity
  have he : 0≤E := sum_nonneg (fun _ _ => sq_nonneg _)
  have he' : E ≤ ∑ n∈S, b n*∑ r∈Icc 1 T, Real.sqrt (F r n) := by
    apply sum_le_sum
    intro n hn
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ (hb n)
    have hn' := mem_range.mp (hS hn)
    have hf : ⌊Real.sqrt (n:ℝ)⌋₊≤T := Nat.floor_le_of_le
      (Real.sqrt_le_iff.mpr ⟨ht.le,by exact_mod_cast hn'.le⟩)
    have hc : b n≤∑ r∈Icc 1 T, |frozenRow w n (D n) r| :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hf) (fun _ _ _ => abs_nonneg _)
    apply hc.trans
    apply sum_le_sum
    intro r _
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hdom r n hn')
  have hd := (pow_le_pow_left₀ he he' 2).trans
    (residue_dual_bound T S b F hF hmod B hB hav)
  have hc := HK T hT S hS b (fun n _ => hb n)
  have hp : 1≤K*(T:ℝ)^δ := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow ht1 hδ.le)
  have hcost : (T:ℝ)+K*(T:ℝ)^δ*S.card ≤ K*(T:ℝ)^δ*((T:ℝ)+S.card) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left ht.le hp) le_rfl
  change E≤_
  rcases he.eq_or_lt with hz|hz
  · rw [←hz]
    clear hz
    exact mul_nonneg (mul_nonneg (mul_nonneg hk.le hM.le) (Real.rpow_nonneg ht.le _))
      (add_nonneg ht.le (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ hz
  rw [←sq]
  apply hd.trans
  apply (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hcost he))
    (by positivity : 0≤(T:ℝ)^2*B)).trans_eq
  have hpow : (T:ℝ)^(3+η)=(T:ℝ)^δ*(T:ℝ)^2*(T:ℝ)^(1+δ) := by
    rw [←Real.rpow_two,←Real.rpow_add ht,←Real.rpow_add ht]
    congr 1; dsimp [δ]; ring
  rw [hpow]
  dsimp only [B,E]
  ring

end MobiusDeterminant
