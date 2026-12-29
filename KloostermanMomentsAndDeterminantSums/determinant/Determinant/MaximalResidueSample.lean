module

public import Determinant.SeparableRow
public import Determinant.CutoffExpansion

@[expose] public section

open Finset
namespace MobiusDeterminant

/-- Both the representative and the Möbius cutoff can vary from one residue class to another. -/
theorem maximal_residue_sample (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ M : ℝ, 0<M ∧ ∀ T r : ℕ, 1≤r → r≤T → ∀ D g : ℕ → ℕ,
      (∀ n, (g n:ZMod r)=(n:ZMod r)) →
      ‖detSample r (fun n => (frozenRow w (g n) (D n) r:ℂ))‖ ≤ M*(T:ℝ)^η*r := by
  obtain ⟨K,hK,HK⟩ := determinant_mean_window_control w hw 4
  obtain ⟨C,hC,HC⟩ := bounded_cutoff_coeff (η/2) (by positivity)
  obtain ⟨L₀,hL₀,HL₀⟩ := cutoff_expansion (η/2) (by positivity)
  let a := fun h : ℤ => 1/(h:ℝ)^2
  have sa : Summable a := Real.summable_one_div_int_pow.mpr (by decide)
  have ha (h : ℤ) : 0≤a h := by dsimp [a]; positivity
  let J := 1+∑' h, a h
  have hJ : 0<J := by dsimp [J]; linarith [show 0≤∑' h, a h from tsum_nonneg ha]
  refine ⟨J*(50*K*C*L₀),by positivity,?_⟩
  intro T r hr hrT D g hg
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨P,u,v,M,hM,htotal,hu,hv,hsep⟩ := HL₀ T (hr.trans hrT)
  obtain ⟨c,hc,hcid⟩ := HC T P u v hv hsep
  let B := C*(T:ℝ)^(η/2)
  have hB : 0≤B := by dsimp [B]; positivity
  let V := (r:ℝ)
  let L := L₀*(T:ℝ)^(η/2)*(50*K*B*V)
  have hL : 0≤L := by dsimp [L,V]; positivity
  have hsub : Icc 1 (4*r) ⊆ Icc 1 (4*T) := Icc_subset_Icc_right (Nat.mul_le_mul_left 4 hrT)
  let F := fun h => detSample r (fun n => meanRowMode w r (D n) h (g n))
  have hF (h : ℤ) : ‖F h‖≤L*a h := by
    by_cases hh : h=0
    · subst h
      have he : F 0=0 := by ext i; simp [F,detSample,meanRowMode]
      rw [he,norm_zero]
      exact mul_nonneg hL (ha _)
    let z := |(h:ℝ)|
    have hz : 1≤z := by dsimp only [z]; exact_mod_cast (Int.one_le_abs hh)
    have hz0 : 0<z := by linarith
    have hzn : (h.natAbs:ℝ)=z := by simp [z,Nat.cast_natAbs]
    let E := K/(1+z^4)
    have hE : 0≤E := by dsimp [E]; positivity
    let W := fun n => determinantMeanWindow w r h (g n)
    have hW := separable_inverse_sample r P h hh W hE hB
      (fun n _ => (HK r hr h (g n)).1 (4*r) le_rfl) (fun n _ => (HK r hr h (g n)).2)
      u c M D hM hu (fun k hk m hm => hc k hk m (hsub hm)) (fun d m hm => hcid d m (hsub hm))
    have he : F h=detSample r (fun n => movingInverseRow r (meanMobius (D n)) h W n) := by
      apply congrArg (detSample r)
      funext n
      simp only [meanRowMode,ite_eq_right hh,movingInverseRow,W,Int.cast_mul,Int.cast_natCast,hg]
    rw [he]
    apply (hW.trans (mul_le_mul_of_nonneg_right htotal (by positivity))).trans
    have hzsq : (h:ℝ)^2=z^2 := (sq_abs (h:ℝ)).symm
    dsimp only [a,L,E]
    rw [hzn,hzsq,mul_one_div]
    have hz3 : z^3≤1+z^4 := by nlinarith [mul_nonneg (pow_nonneg hz0.le 3) (sub_nonneg.mpr hz)]
    have HH : z/(1+z^4)≤1/z^2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hz3])
    calc
      _ = L*(z/(1+z^4)) := by dsimp only [L]; ring
      _ ≤ L*(1/z^2) := mul_le_mul_of_nonneg_left HH hL
      _ = _ := by dsimp only [L]; ring
  have hser := detSample_hasSum r (fun h n => meanRowMode w r (D n) h (g n))
    (fun n => (frozenRow w (g n) (D n) r:ℂ)) (fun n _ => frozen_row_mean_series w hw r (D n) (g n))
  have sM := sa.mul_left L
  have sF := Summable.of_nonneg_of_le (fun h => norm_nonneg (F h)) hF sM
  rw [←hser.tsum_eq]
  change ‖∑' h, F h‖≤_
  apply ((norm_tsum_le_tsum_norm sF).trans (sF.tsum_le_tsum hF sM)).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (show (∑' h, a h)≤J by dsimp [J]; linarith) hL).trans_eq
  have hp : 0<(T:ℝ) := by exact_mod_cast hr.trans hrT
  have he : (T:ℝ)^(η/2)*(T:ℝ)^(η/2)=(T:ℝ)^η := by rw [←Real.rpow_add hp]; congr 1; ring
  dsimp only [L,B,V]
  rw [←he]; ring


end MobiusDeterminant
