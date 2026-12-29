module

public import Determinant.MiddleRowVariation
public import Determinant.MiddlePair
public import Determinant.FrozenRowModes
public import Determinant.FrozenValue
public import Determinant.DyadicPartition

@[expose] public section

open Finset Set InverseCompletion MeasureTheory
open scoped FourierTransform

namespace MobiusDeterminant

noncomputable def frozenDyadicEntry (w : Fin 4 → ℝ → ℝ) (U : ℝ) (N r l d : ℕ) (h : ℤ) : ℂ :=
  if U/4 ≤ ((d*l : ℕ) : ℝ) ∧ ((d*l : ℕ) : ℝ) ≤ U ∧ (d*l).Coprime r then
    (ArithmeticFunction.moebius d : ℂ)*middleRowAmplitude w (((d*l : ℕ) : ℝ)/U) ((r : ℝ)/U) h *
      middleInversePhase (d*l) r (-(h*(N : ℤ))) else 0

noncomputable def frozenDyadicBlock (w : Fin 4 → ℝ → ℝ) (U : ℝ) (N D : ℕ)
    (β : ℕ → ℝ) (A : ℕ) (h : ℤ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/A), ∑ r ∈ Finset.Icc ⌈U/4⌉₊ ⌊U⌋₊,
    (if r.Coprime N then ((β r * w 1 ((r : ℝ)/U) : ℝ) : ℂ) else 0) *
      ∑ d ∈ dyadicDivisors A D, frozenDyadicEntry w U N r l d h

private theorem middle_integer_lift {q a : ℕ} [NeZero q] (x : ℤ)
    (hx : (a : ZMod q)*(x : ZMod q) = 1) :
    ∃ n : ℤ, (x : ℝ)-(((a : ZMod q)⁻¹).val : ℝ) = (q : ℝ)*(n : ℝ) := by
  have he : (a : ZMod q)⁻¹ = (x : ZMod q) := ZMod.inv_eq_of_mul_eq_one q _ _ hx
  have hd : (q : ℤ) ∣ x-(((a : ZMod q)⁻¹).val : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using he
  obtain ⟨n,hn⟩ := hd
  exact ⟨n,by exact_mod_cast hn⟩

theorem frozen_inverse_reciprocity (U : ℝ) {N m r : ℕ} (hU : 0 < U)
    (hsq : U^2 = (N:ℝ)) (hm : 0 < m) (hr : 0 < r) (hc : m.Coprime r) (h : ℤ) :
    eC ((((h*(N : ℤ) : ℤ) : ℝ)*(((m : ZMod r)⁻¹).val : ℝ))/(r : ℝ)) =
      eC ((h : ℝ)*((r : ℝ)/U)⁻¹/((m : ℝ)/U)) * middleInversePhase m r (-(h*(N : ℤ))) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  have he : (1 : ℤ) = m*Nat.gcdA m r + r*Nat.gcdB m r := by
    simpa [hc.gcd_eq_one] using Nat.gcd_eq_gcd_ab m r
  have hR : (m : ZMod r)*(Nat.gcdA m r : ZMod r)=1 := by
    simpa using congrArg (fun x : ℤ => (x : ZMod r)) he.symm
  have hM : (r : ZMod m)*(Nat.gcdB m r : ZMod m)=1 := by
    simpa using congrArg (fun x : ℤ => (x : ZMod m)) he.symm
  obtain ⟨a,ha⟩ := middle_integer_lift (Nat.gcdA m r) hR
  obtain ⟨b,hb⟩ := middle_integer_lift (Nat.gcdB m r) hM
  have heR : (1:ℝ) = m*(Nat.gcdA m r : ℝ)+r*(Nat.gcdB m r : ℝ) := by exact_mod_cast he
  have hrec : (h : ℝ)*((r : ℝ)/U)⁻¹/((m : ℝ)/U) = (h : ℝ)*N/((m : ℝ)*r) := by
    rw [← hsq]
    field_simp [hU.ne',Nat.cast_ne_zero.mpr hm.ne',Nat.cast_ne_zero.mpr hr.ne']
  rw [hrec,middleInversePhase,← eC_add]
  apply eC_eq_of_int_sub (k := -(h*(N : ℤ)*(a+b)))
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hm.ne',Nat.cast_ne_zero.mpr hr.ne']
  linear_combination (h : ℝ)*(N : ℝ)*(-heR-(m : ℝ)*ha-(r : ℝ)*hb)


private theorem middle_amp_zero (w : Fin 4 → ℝ → ℝ) {u : ℝ} (s : ℝ) (h : ℤ)
    (hz : w 0 u = 0) : middleRowAmplitude w u s h = 0 := by
  have H : middleWeight w (u,s,s⁻¹) = 0 := by
    funext t; simp [middleWeight,hz]
  rw [middleRowAmplitude,H,Real.fourier_real_eq_integral_exp_smul]
  simp

/-- Swapping l and d on one dyadic interval, including its exact upper and lower cutoff. -/
theorem frozen_dyadic_reindex (w : Fin 4 → ℝ → ℝ) {U : ℝ} (_hU : 0 ≤ U)
    (N r D A : ℕ) (hA : 1 ≤ A) (h : ℤ) :
    (∑ d ∈ dyadicDivisors A D, ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/d), frozenDyadicEntry w U N r l d h) =
    ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/A), ∑ d ∈ dyadicDivisors A D, frozenDyadicEntry w U N r l d h := by
  rw [Finset.sum_comm (s := Finset.Icc 1 (⌊U⌋₊/A))]
  apply sum_congr rfl
  intro d hd
  have hAd := (mem_Ico.mp (mem_filter.mp hd).1).1
  have hd0 : 0 < d := hA.trans hAd
  apply sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_div_left hAd hA))
  intro l hl hnot
  have hlt : ¬ ((d*l : ℕ) : ℝ) ≤ U := by
    intro hle
    have H := Nat.le_floor hle
    exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hl).1,(Nat.le_div_iff_mul_le hd0).mpr
      (by simpa only [Nat.mul_comm] using H)⟩)
  exact ite_eq_right (fun H => hlt H.2.1)

private theorem summable_dyadic_entry (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    {U : ℝ} (hU : 0 < U) {r : ℕ} (hs : (r : ℝ)/U ∈ Set.Icc (1/4:ℝ) 1)
    (N l d : ℕ) : Summable (fun h : ℤ => if h = 0 then 0 else frozenDyadicEntry w U N r l d h) := by
  classical
  by_cases hg : U/4 ≤ ((d*l : ℕ) : ℝ) ∧ ((d*l : ℕ) : ℝ) ≤ U ∧ (d*l).Coprime r
  swap
  · simpa only [frozenDyadicEntry,ite_eq_right hg,ite_self] using (summable_zero : Summable (fun _ : ℤ => (0 : ℂ)))
  have hu : ((d*l : ℕ) : ℝ)/U ∈ Set.Icc (1/4 : ℝ) 1 :=
    ⟨(le_div_iff₀ hU).mpr (by linarith [hg.1]),(div_le_one hU).mpr hg.2.1⟩
  obtain ⟨C,hC,H⟩ := middleRowAmplitude_uniform w hw 2
  have hsum : Summable (fun h : ℤ => 1/(h : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  apply Summable.of_norm_bounded (hsum.mul_left (‖(ArithmeticFunction.moebius d : ℂ)‖*C))
  intro h
  by_cases hh : h = 0
  · simp [hh]
  · simp only [ite_eq_right hh, frozenDyadicEntry,ite_eq_left hg,norm_mul,middleInversePhase,
      norm_eC,mul_one,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_one_div,le_div_iff₀ (sq_pos_of_ne_zero (by exact_mod_cast hh))]
    have Hh := (H _ hu _ hs h).1
    have Hpow : (h : ℝ)^2 ≤ (1+|(h : ℝ)|)^2 := by nlinarith [sq_abs (h : ℝ),abs_nonneg (h : ℝ)]
    exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right Hpow (norm_nonneg _)).trans Hh)

theorem dyadic_single_fiber (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    {U : ℝ} (hU : 0 < U) {N r d : ℕ} (hsq : U^2 = (N : ℝ)) (hr : 0 < r) (hd : 0 < d) (h : ℤ) :
    ((U/r : ℝ) : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
      (∑ l ∈ (Finset.Icc 1 (⌊U⌋₊/d)).filter (fun l => (d*l).Coprime r),
        𝓕 (normalizedWeight w (((d*l : ℕ) : ℝ)/U,U/r)) ((h : ℝ)*(U/r)) *
        eC ((((h*(N : ℤ) : ℤ) : ℝ) * (((((d*l : ℕ) : ZMod r)⁻¹).val : ℕ) : ℝ))/r)) =
      ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/d), frozenDyadicEntry w U N r l d h := by
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro l hl
  have hl0 := (mem_Icc.mp hl).1
  have hm := Nat.mul_pos hd hl0
  have hle : ((d*l : ℕ) : ℝ) ≤ U := (Nat.le_floor_iff hU.le).mp
    (by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hl).2)
  by_cases hc : (d*l).Coprime r
  swap
  · simp [hc,frozenDyadicEntry]
  have hrU : 0 < (r : ℝ)/U := div_pos (by exact_mod_cast hr) hU
  have ha := middleRowAmplitude_eq w (((d*l : ℕ) : ℝ)/U) ((r : ℝ)/U) h hrU
  rw [inv_div] at ha
  have hp := frozen_inverse_reciprocity U hU hsq hm hr hc h
  rw [inv_div] at hp
  rw [ite_eq_left hc,hp]
  calc
    _ = (ArithmeticFunction.moebius d : ℂ) *
      middleRowAmplitude w (((d*l : ℕ) : ℝ)/U) ((r : ℝ)/U) h *
      middleInversePhase (d*l) r (-(h*(N : ℤ))) := by
        rw [ha]; ring
    _ = _ := by
      by_cases hlo : U/4 ≤ ((d*l : ℕ) : ℝ)
      · exact (ite_eq_left (And.intro hlo ⟨hle,hc⟩)).symm
      · have hz : w 0 (((d*l : ℕ) : ℝ)/U) = 0 := by
          by_contra hn
          have H' := (le_div_iff₀ hU).mp ((hw 0).2 hn).1
          exact hlo (by linarith)
        rw [middle_amp_zero w _ h hz,mul_zero,zero_mul]
        exact (ite_eq_right (fun H => hlo H.1)).symm


private noncomputable def dyadicRowMode (w : Fin 4 → ℝ → ℝ) (U : ℝ) (N D r : ℕ) (h : ℤ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/d),
    if h = 0 then 0 else frozenDyadicEntry w U N r l d h

private theorem dyadic_row_series (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (N D r : ℕ) (hN : 1 ≤ N) (hc : r.Coprime N)
    (hr : r ∈ Finset.Icc ⌈Real.sqrt (N:ℝ)/4⌉₊ ⌊Real.sqrt (N:ℝ)⌋₊) :
    let U := Real.sqrt (N:ℝ)
    Summable (dyadicRowMode w U N D r) ∧
      ((frozenRow w N D r : ℝ) : ℂ) = ((w 1 (r/U) : ℝ) : ℂ)*∑' h : ℤ, dyadicRowMode w U N D r h := by
  intro U
  have hU : 0 < U := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsq : U^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hrlo : U/4 ≤ (r:ℝ) := (Nat.ceil_le.mp (mem_Icc.mp hr).1)
  have hrhi : (r:ℝ) ≤ U := Nat.le_floor_iff hU.le |>.mp (mem_Icc.mp hr).2
  have hr0 : 0 < r := by exact_mod_cast (by linarith : (0:ℝ)<r)
  have hs : (r:ℝ)/U ∈ Set.Icc (1/4:ℝ) 1 :=
    ⟨(le_div_iff₀ hU).mpr (by linarith),(div_le_one hU).mpr hrhi⟩
  let G (d : ℕ) (h : ℤ) := ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/d), if h = 0 then 0 else frozenDyadicEntry w U N r l d h
  have hg (d : ℕ) : Summable (G d) :=
    summable_sum (fun l _ => summable_dyadic_entry w hw hU hs N l d)
  refine ⟨summable_sum (fun d _ => hg d),?_⟩
  let X (d : ℕ) (h : ℤ) := if h = 0 then 0 else
      ∑ l ∈ (Finset.Icc 1 (⌊U⌋₊/d)).filter (fun l => (d*l).Coprime r),
        𝓕 (normalizedWeight w (((d*l : ℕ) : ℝ)/U,U/r)) ((h : ℝ)*(U/r)) *
        eC ((((h*(N : ℤ) : ℤ) : ℝ) * (((((d*l : ℕ) : ZMod r)⁻¹).val : ℕ) : ℝ))/r)
  have hx (d : ℕ) (hd : d ∈ Finset.Icc 1 D) :
      ((U/r : ℝ) : ℂ) * ((ArithmeticFunction.moebius d : ℂ) * ∑' h : ℤ, X d h) = ∑' h : ℤ, G d h := by
    rw [←mul_assoc,←tsum_mul_left]
    apply tsum_congr
    intro h
    by_cases hh : h = 0
    · simp [X,G,hh]
    · simpa only [X,G,ite_eq_right hh] using dyadic_single_fiber w hw hU hsq hr0 (mem_Icc.mp hd).1 h
  calc
    _ = ((w 1 (r/U) : ℝ) : ℂ) * ((U/r : ℝ) : ℂ) *
        ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℂ)*∑' h : ℤ, X d h :=
      frozen_row_modes w hw N D r hU hsq hc hrlo hrhi
    _ = ((w 1 (r/U) : ℝ) : ℂ) * ∑ d ∈ Finset.Icc 1 D, ∑' h : ℤ, G d h := by
      rw [mul_assoc,mul_sum]
      exact congrArg _ (sum_congr rfl hx)
    _ = _ := congrArg _ (Summable.tsum_finsetSum (fun d _ => hg d)).symm


theorem frozenValue_as_sum (w : Fin 4 → ℝ → ℝ) (N D : ℕ) (β : ℕ → ℝ) :
    frozenValue w N D β = ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (N:ℝ)⌋₊, β r*frozenRow w N D r := by
  classical
  let U := Real.sqrt (N:ℝ)
  let J := Finset.Icc 1 ⌊U⌋₊
  let a (m : ℕ) := ∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)
  let W (m r : ℕ) (x : ℝ) := w 2 (x/U)*w 3 (((N:ℝ)-m*x)/((r:ℝ)*U))
  let Δ (m r : ℕ) := (∑ k ∈ J.filter (fun k => m*k≤N ∧ r ∣ N-m*k),W m r k) - (∫ x:ℝ,W m r x)/(r:ℝ)
  let E (m r : ℕ) := a m * w 0 (m/U)*w 1 (r/U)*Δ m r
  let good (m r : ℕ) := r.Coprime N ∧ m.Coprime r
  let S := (J.product J).filter (fun z => good z.1 z.2)
  calc
    _ = ∑ z ∈ S, β z.2 * E z.1 z.2 := by
      unfold frozenValue
      apply sum_congr rfl
      intro z _
      change a z.1 * β z.2 * w 0 (z.1/U) * w 1 (z.2/U) * Δ z.1 z.2 = _
      dsimp only [E]; ring
    _ = _ := weighted_pairs_by_row J good E β

/-- Expand the frozen real value into exact dyadic divisor blocks and nonzero modes. -/
theorem frozenValue_eq_dyadic_blocks (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (N D : ℕ) (hN : 1 ≤ N) (β : ℕ → ℝ) :
    let U := Real.sqrt (N:ℝ)
    ((frozenValue w N D β : ℝ) : ℂ) =
      ∑' h : ℤ, if h=0 then 0 else
        ∑ j ∈ range (Nat.log 2 D+1), frozenDyadicBlock w U N D β (2^j) h := by
  classical
  intro U
  have hU : 0 < U := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  let R := Finset.Icc ⌈U/4⌉₊ ⌊U⌋₊
  let J := Finset.Icc 1 ⌊U⌋₊
  let X := range (Nat.log 2 D+1)
  let L (j : ℕ) := Finset.Icc 1 (⌊U⌋₊/(2^j))
  let E (r j l : ℕ) (h : ℤ) := ∑ d ∈ dyadicDivisors (2^j) D, frozenDyadicEntry w U N r l d h
  let γ (r : ℕ) : ℂ := if r.Coprime N then ((β r * w 1 ((r:ℝ)/U) : ℝ) : ℂ) else 0
  let T (r : ℕ) (h : ℤ) := γ r*dyadicRowMode w U N D r h
  have hsub : R ⊆ J := Finset.Icc_subset_Icc_left (Nat.ceil_pos.mpr (by positivity))
  have hout (r : ℕ) (hr : r ∈ J) (hn : r ∉ R) : frozenRow w N D r = 0 := by
    have hz : w 1 ((r:ℝ)/U) = 0 := by
      by_contra hne
      have HH := (le_div_iff₀ hU).mp ((hw 1).2 hne).1
      exact hn (mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith),(mem_Icc.mp hr).2⟩)
    change w 1 ((r:ℝ)/Real.sqrt (N:ℝ)) = 0 at hz
    simp [frozenRow,hz]
  have ht (r : ℕ) (hr : r ∈ R) : Summable (T r) ∧
      ((β r*frozenRow w N D r : ℝ) : ℂ) = ∑' h : ℤ, T r h := by
    by_cases hc : r.Coprime N
    · obtain ⟨hs,he⟩ := dyadic_row_series w hw N D r hN hc hr
      refine ⟨hs.mul_left (γ r),?_⟩
      rw [Complex.ofReal_mul,he]
      simp only [T,tsum_mul_left,γ,ite_eq_left hc,Complex.ofReal_mul,mul_assoc,U]
    · simp [T,γ,hc,frozenRow]
  have hmode (r : ℕ) (h : ℤ) :
      dyadicRowMode w U N D r h = if h=0 then 0 else ∑ j ∈ X, ∑ l ∈ L j, E r j l h := by
    by_cases hh : h=0
    · simp [dyadicRowMode,hh]
    rw [dyadicRowMode,ite_eq_right hh]
    simp only [ite_eq_right hh]
    rw [sum_dyadic_divisors]
    apply sum_congr rfl
    intro j _
    exact frozen_dyadic_reindex w hU.le N r D (2^j) (Nat.one_le_pow _ _ (by decide)) h
  calc
    _ = ∑ r ∈ J, ((β r*frozenRow w N D r : ℝ) : ℂ) := by rw [frozenValue_as_sum,Complex.ofReal_sum]
    _ = ∑ r ∈ R, ((β r*frozenRow w N D r : ℝ) : ℂ) := by
      apply (sum_subset hsub ?_).symm
      intro r hr hn; simp [hout r hr hn]
    _ = ∑ r ∈ R, ∑' h : ℤ, T r h := sum_congr rfl (fun r hr => (ht r hr).2)
    _ = ∑' h : ℤ, ∑ r ∈ R, T r h := (Summable.tsum_finsetSum fun r hr => (ht r hr).1).symm
    _ = _ := by
      apply tsum_congr
      intro h
      by_cases hh : h=0
      · simp [T,hmode,hh]
      simp only [ite_eq_right hh,T,hmode]
      calc
        _ = ∑ r ∈ R, ∑ j ∈ X, γ r * ∑ l ∈ L j, E r j l h := by
          apply sum_congr rfl
          intro r _
          rw [mul_sum]
        _ = ∑ j ∈ X, ∑ r ∈ R, γ r * ∑ l ∈ L j, E r j l h := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro j _
          simp_rw [mul_sum]
          exact sum_comm



/-- Return one dyadic block to its original fixed-r, fixed-d fibers. -/
theorem frozenDyadicBlock_eq_rows (w : Fin 4 → ℝ → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (N D : ℕ) (β : ℕ → ℝ) (A : ℕ) (hA : 1 ≤ A) (h : ℤ) :
    frozenDyadicBlock w U N D β A h =
      ∑ r ∈ Finset.Icc ⌈U/4⌉₊ ⌊U⌋₊, (if r.Coprime N then ((β r*w 1 ((r:ℝ)/U) : ℝ) : ℂ) else 0) *
        ∑ d ∈ dyadicDivisors A D, ∑ l ∈ Finset.Icc 1 (⌊U⌋₊/d), frozenDyadicEntry w U N r l d h := by
  unfold frozenDyadicBlock
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [frozen_dyadic_reindex w hU N r D A hA h,mul_sum]


end MobiusDeterminant
