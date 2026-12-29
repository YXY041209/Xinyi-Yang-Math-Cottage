module

public import Determinant.FrozenRowMeanSeries
public import Mathlib.Analysis.PSeries

@[expose] public section

open Finset

namespace MobiusDeterminant

private theorem prefix_in_square_box (T r D : ℕ) [NeZero r] (hrT : r≤T) (h : ℤ) (hh : h≠0)
    {B : ℝ} (hB : 0≤B) (hc : ∀ m ∈ Icc 1 (4*r), ‖meanMobius D m‖≤B) (t : ℕ) (ht : t≤4*r) :
    ‖detSample (T^2) (fun N => inversePrefix r t (meanMobius D) ((h*N:ℤ):ZMod r))‖ ≤
      10*B*((T:ℝ)*Real.sqrt (T:ℝ))*h.natAbs := by
  let H := (h.natAbs:ℝ)
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hH : 1≤H := by dsimp [H]; exact_mod_cast (show 1≤h.natAbs from Int.natAbs_pos.mpr hh)
  have hT : 1≤T := hr.trans_le hrT
  have hr' : (r:ℝ)≤T := Nat.cast_le.mpr hrT
  have ht' : (1:ℝ)≤T := by exact_mod_cast hT
  have hsq : (((T^2/r+1:ℕ):ℝ)*(r:ℝ))≤2*(T:ℝ)^2 := by
    have hx : (T^2/r)*r≤T^2 := Nat.div_mul_le_self _ _
    have hx' : ((T^2/r:ℕ):ℝ)*(r:ℝ)≤(T:ℝ)^2 := by exact_mod_cast hx
    push_cast
    nlinarith [sq_nonneg ((T:ℝ)-1)]
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [detSample_sq]
  apply (inversePrefix_sum_determinants r t (T^2) ht (meanMobius D) hB
    (fun m hm => hc m (Icc_subset_Icc_right ht hm)) h hh).trans
  have hx := mul_le_mul hsq hr' (Nat.cast_nonneg r) (show (0:ℝ)≤2*(T:ℝ)^2 by positivity)
  have hy := mul_le_mul hx (show H≤H^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hH) (zero_le_one.trans hH)]) (by dsimp [H]; positivity : 0≤H)
    (show (0:ℝ)≤(2*(T:ℝ)^2)*(T:ℝ) by positivity)
  have hz := mul_le_mul_of_nonneg_right hy (sq_nonneg (5*B))
  change _ ≤ (10*B*((T:ℝ)*Real.sqrt T)*H)^2
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg T)]
  dsimp only [H] at *
  nlinarith only [hz,mul_nonneg (show 0≤(T:ℝ)^3 by positivity) (mul_nonneg (sq_nonneg B) (sq_nonneg ((h.natAbs):ℝ)))]

/-- Determinant mean for the exact frozen row, with a constant uniform in the
Möbius cutoff, box size and modulus. -/
theorem frozen_row_det_sample (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ M : ℝ, 0<M ∧ ∀ T r D : ℕ, 1≤r → r≤T →
      ‖detSample (T^2) (fun N => (frozenRow w N D r:ℂ))‖ ≤ M*(T:ℝ)^η*((T:ℝ)*Real.sqrt T) := by
  obtain ⟨K,hK,HK⟩ := determinant_mean_window_control w hw 4
  obtain ⟨C,hC1,HC⟩ := InverseCompletion.farey_divisors_card_le_rpow η hη
  have hC : 0<C := zero_lt_one.trans_le hC1
  let a := fun h : ℤ => 1/(h:ℝ)^2
  have sa : Summable a := Real.summable_one_div_int_pow.mpr (by decide)
  have ha (h : ℤ) : 0≤a h := by dsimp [a]; positivity
  let J := 1+∑' h, a h
  have hJ : 0<J := by dsimp [J]; linarith [show 0≤∑' h, a h from tsum_nonneg ha]
  refine ⟨J*(50*K*C*(4:ℝ)^η),by positivity,?_⟩
  intro T r D hr hrT
  let _ : NeZero r := ⟨by omega⟩
  let B := C*(4:ℝ)^η*(T:ℝ)^η
  have hB : 0≤B := by dsimp [B]; positivity
  have ht : (0:ℝ)≤T := Nat.cast_nonneg T
  let V := (T:ℝ)*Real.sqrt T
  let L := 50*K*B*V
  have hL : 0≤L := by dsimp [L,V]; positivity
  have hb (m : ℕ) (hm : m∈Icc 1 (4*r)) : ‖meanMobius D m‖≤B := by
    have h1 := (mem_Icc.mp hm).1
    have hmT : (m:ℝ)≤4*(T:ℝ) := by exact_mod_cast (mem_Icc.mp hm).2.trans (Nat.mul_le_mul_left 4 hrT)
    have hsmall : ‖meanMobius D m‖≤(m.divisors.card:ℝ) := by
      rw [meanMobius,Complex.norm_real,Real.norm_eq_abs]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply (sum_le_sum (fun d _ => (show |(ArithmeticFunction.moebius d:ℝ)|≤1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)))).trans
      simpa using (Nat.cast_le.mpr (card_filter_le ..) : (((m.divisors.filter (fun d => d≤D)).card:ℕ):ℝ) ≤ m.divisors.card)
    apply (hsmall.trans (HC m h1)).trans
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmT hη.le) hC.le).trans_eq
    dsimp [B]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) ht]
    ring
  let F := fun h => detSample (T^2) (meanRowMode w r D h)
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
    have hW := moving_inverse_sample r (T^2) (meanMobius D) h (determinantMeanWindow w r h) hE
      (show 0≤10*B*V*h.natAbs by dsimp [V]; positivity)
      (fun n _ => (HK r hr h n).1 (4*r) le_rfl) (fun n _ => (HK r hr h n).2)
      (prefix_in_square_box T r D hrT h hh hB hb)
    have he : F h=detSample (T^2) (movingInverseRow r (meanMobius D) h (determinantMeanWindow w r h)) := by
      apply congrArg (detSample (T^2))
      funext n
      exact ite_eq_right hh
    rw [he]
    apply hW.trans
    have hzsq : (h:ℝ)^2=z^2 := (sq_abs (h:ℝ)).symm
    dsimp only [a,L,E]
    rw [hzn,hzsq,mul_one_div]
    have hz3 : z^3≤1+z^4 := by nlinarith [mul_nonneg (pow_nonneg hz0.le 3) (sub_nonneg.mpr hz)]
    have HH : z/(1+z^4)≤1/z^2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hz3])
    calc
      _ = L*(z/(1+z^4)) := by dsimp only [L]; ring
      _ ≤ L*(1/z^2) := mul_le_mul_of_nonneg_left HH hL
      _ = _ := by dsimp only [L]; ring
  have hser := detSample_hasSum (T^2) (fun h => meanRowMode w r D h)
    (fun N => (frozenRow w N D r:ℂ)) (fun n _ => frozen_row_mean_series w hw r D n)
  have sM := sa.mul_left L
  have sF := Summable.of_nonneg_of_le (fun h => norm_nonneg (F h)) hF sM
  rw [←hser.tsum_eq]
  change ‖∑' h, F h‖≤_
  apply ((norm_tsum_le_tsum_norm sF).trans (sF.tsum_le_tsum hF sM)).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (show (∑' h, a h)≤J by dsimp [J]; linarith) hL).trans_eq
  dsimp [L,B,V]
  ring


end MobiusDeterminant
