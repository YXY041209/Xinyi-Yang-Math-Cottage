module

public import Determinant.MiddleWindow
public import Determinant.Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

@[expose] public section

open Real Set InverseCompletion
open scoped FourierTransform

namespace MobiusDeterminant

noncomputable def middleRowAmplitude (w : Fin 4 → ℝ → ℝ) (u s : ℝ) (h : ℤ) : ℂ :=
  4 * 𝓕 (middleWeight w (u,s,s⁻¹)) (4*(h : ℝ)) * eC ((h : ℝ)*s⁻¹/u)

theorem middleRowAmplitude_eq (w : Fin 4 → ℝ → ℝ) (u s : ℝ) (h : ℤ) (hs : 0 < s) :
    middleRowAmplitude w u s h =
      (s⁻¹ : ℝ) * 𝓕 (normalizedWeight w (u,s⁻¹)) ((h : ℝ)*s⁻¹) * eC ((h : ℝ)*s⁻¹/u) := by
  rw [middleWeight_transform w u s s⁻¹ h hs (mul_inv_cancel₀ hs.ne')]
  rfl

private theorem middle_eC_lipschitz (x y : ℝ) : ‖eC x-eC y‖ ≤ 2*π*|x-y| := by
  have he : eC x-eC y = (eC (x-y)-1)*eC y := by
    rw [sub_mul, ← eC_add, sub_add_cancel, one_mul]
  rw [he, norm_mul,norm_eC,mul_one]
  have H := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*π*(x-y))
  simpa only [eC,mul_comm Complex.I,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)),abs_of_pos Real.pi_pos] using H

private theorem middle_inverse_box {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) 1) : s⁻¹ ∈ Icc (1 : ℝ) 4 := by
  have hs0 : 0 < s := by linarith [hs.1]
  rw [← one_div]
  exact ⟨(le_div_iff₀ hs0).mpr (by linarith [hs.2]),(div_le_iff₀ hs0).mpr (by linarith [hs.1])⟩

private theorem middle_inverse_diff {s t : ℝ}
    (hs : s ∈ Icc (1/4 : ℝ) 1) (ht : t ∈ Icc (1/4 : ℝ) 1) :
    |s⁻¹-t⁻¹| ≤ 16*|s-t| := by
  have hs0 : 0 < s := by linarith [hs.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have he : s⁻¹-t⁻¹ = -(s-t)/(s*t) := by field_simp; ring
  rw [he,abs_div,abs_neg,abs_of_pos (mul_pos hs0 ht0),div_le_iff₀ (mul_pos hs0 ht0)]
  have hst : 1 ≤ 16*(s*t) := by nlinarith [mul_le_mul hs.1 ht.1 (by norm_num) hs0.le]
  have HH := mul_le_mul_of_nonneg_right hst (abs_nonneg (s-t))
  linarith only [show 16*(s*t)*|s-t| = 16*|s-t| *(s*t) by ring,HH,one_mul |s-t|]

private theorem middle_mode_power (h : ℤ) (k : ℕ) :
    (1+|(h : ℝ)|)^k ≤ 1+|4*(h : ℝ)|^k := by
  by_cases hh : h = 0
  · subst h; simp
  have hx : (1:ℝ) ≤ |(h : ℝ)| := by exact_mod_cast Int.one_le_abs hh
  have hbase : 1+|(h : ℝ)| ≤ |4*(h : ℝ)| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+|(h : ℝ)|) hbase k]

/-- Uniform decay and modulus variation, measured on the normalized scale s = r/U. -/
theorem middleRowAmplitude_uniform (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Icc (1/4:ℝ) 1)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (1/4 : ℝ) 1, ∀ s ∈ Icc (1/4 : ℝ) 1,
      ∀ h : ℤ, (1+|(h : ℝ)|)^k * ‖middleRowAmplitude w u s h‖ ≤ C ∧
        ∀ t ∈ Icc (1/4 : ℝ) 1,
          (1+|(h : ℝ)|)^k * ‖middleRowAmplitude w u s h - middleRowAmplitude w u t h‖ ≤ C*|s-t| := by
  obtain ⟨A,hA,Ha,Hd⟩ := middleWeight_uniform w hw k
  obtain ⟨B,hB,Hb,_⟩ := middleWeight_uniform w hw (k+1)
  let C := 4*(17*A+128*π*B)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u hu s hs h
  let x := |(h : ℝ)|
  let T := (1+x)^k
  let p (s : ℝ) : ℝ × ℝ × ℝ := (u,s,s⁻¹)
  let F (s : ℝ) := 𝓕 (middleWeight w (p s)) (4*(h : ℝ))
  let P (s : ℝ) := eC ((h : ℝ)*s⁻¹/u)
  have hT : 0 ≤ T := by dsimp [T,x]; positivity
  have hp {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) 1) : p s ∈ middleBox := ⟨hu,hs,middle_inverse_box hs⟩
  have HF {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) 1) : T*‖F s‖ ≤ A :=
    (mul_le_mul_of_nonneg_right (middle_mode_power h k) (norm_nonneg _)).trans
      (Ha _ (hp hs) _)
  have HxF {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) 1) : T*x*‖F s‖ ≤ B := by
    have hTx : T*x ≤ (1+x)^(k+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) hT
    exact (mul_le_mul_of_nonneg_right (hTx.trans (middle_mode_power h (k+1))) (norm_nonneg _)).trans (Hb _ (hp hs) _)
  constructor
  · change T*‖4*F s*P s‖ ≤ C
    rw [norm_mul, norm_mul, norm_eC, mul_one]
    norm_num only [Complex.norm_ofNat]
    dsimp [C]
    nlinarith [HF hs, mul_nonneg Real.pi_pos.le hB.le]
  intro t ht
  let z := |s-t|
  have hz : 0 ≤ z := abs_nonneg _
  have hinv := middle_inverse_diff hs ht
  have hpdist : ‖p s - p t‖ ≤ 16*z := by
    simp only [p,Prod.norm_def, Prod.fst_sub, Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs]
    exact max_le (by positivity) (max_le (by dsimp [z]; linarith only [hz]) hinv)
  have Hdiff : T*‖F s-F t‖ ≤ A*(16*z) :=
    ((mul_le_mul_of_nonneg_right (middle_mode_power h k) (norm_nonneg _)).trans
      (Hd _ (hp hs) _ (hp ht) _)).trans (mul_le_mul_of_nonneg_left hpdist hA.le)
  have HP : ‖P s-P t‖ ≤ (128*π)*x*z := by
    have H := middle_eC_lipschitz ((h : ℝ)*s⁻¹/u) ((h : ℝ)*t⁻¹/u)
    have hu0 : 0 < u := by linarith [hu.1]
    have harg : (h : ℝ)*s⁻¹/u - (h : ℝ)*t⁻¹/u = (h : ℝ)*(s⁻¹-t⁻¹)*u⁻¹ := by ring
    rw [harg,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hu0)] at H
    apply H.trans
    calc
      _ ≤ 2*π*(x*(16*z)*4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
          (middle_inverse_box hu).2 (inv_pos.mpr hu0).le (by dsimp [x]; positivity)
      _ = _ := by ring
  have he : 4*F s*P s - 4*F t*P t = 4*((F s-F t)*P s + F t*(P s-P t)) := by ring
  have Hraw : ‖4*F s*P s - 4*F t*P t‖ ≤ 4*(‖F s-F t‖+‖F t‖*((128*π)*x*z)) := by
    rw [he,norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_eC,mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left HP (norm_nonneg _))
  change T*‖4*F s*P s-4*F t*P t‖ ≤ C*z
  calc
    _ ≤ T*(4*(‖F s-F t‖+‖F t‖*((128*π)*x*z))) := mul_le_mul_of_nonneg_left Hraw hT
    _ = 4*(T*‖F s-F t‖+(T*x*‖F t‖)*(128*π*z)) := by ring
    _ ≤ 4*(A*(16*z)+B*(128*π*z)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add Hdiff (mul_le_mul_of_nonneg_right (HxF ht) (by positivity))
    _ ≤ _ := by dsimp [C]; nlinarith [mul_nonneg hA.le hz]


/-- Uniform decay and variation after substituting the original row modulus r. -/
theorem middleRowAmplitude_rows (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Icc (1/4:ℝ) 1)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {U : ℝ}, 0 < U → ∀ u ∈ Icc (1/4 : ℝ) 1,
      ∀ r ∈ Icc (U/4) U, ∀ h : ℤ,
        ‖middleRowAmplitude w u (r/U) h‖ ≤ C/(1+|(h : ℝ)|)^k ∧ ∀ t ∈ Icc (U/4) U,
          ‖middleRowAmplitude w u (r/U) h - middleRowAmplitude w u (t/U) h‖ ≤
            (C/(1+|(h : ℝ)|)^k) * (|r-t|/U) := by
  obtain ⟨C,hC,H⟩ := middleRowAmplitude_uniform w hw k
  refine ⟨C,hC,?_⟩
  intro U hU u hu r hr h
  have hs {r : ℝ} (hr : r ∈ Icc (U/4) U) : r/U ∈ Icc (1/4 : ℝ) 1 :=
    ⟨(le_div_iff₀ hU).mpr (by linarith [hr.1]),(div_le_one hU).mpr hr.2⟩
  obtain ⟨Ha,Hd⟩ := H u hu (r/U) (hs hr) h
  have hp : 0 < (1+|(h : ℝ)|)^k := by positivity
  refine ⟨(le_div_iff₀ hp).mpr (by rwa [mul_comm]),?_⟩
  intro t ht
  have hd := Hd (t/U) (hs ht)
  rw [← sub_div,abs_div,abs_of_pos hU] at hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact hd


noncomputable def middleProductAmplitude (w : Fin 4 → ℝ → ℝ) (u v s : ℝ) (h j : ℤ) : ℂ :=
  middleRowAmplitude w u s h * starRingEnd ℂ (middleRowAmplitude w v s j)

/-- Decay in both independent frequencies survives the product used in the squared row. -/
theorem middleProductAmplitude_uniform (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Icc (1/4:ℝ) 1)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (1/4 : ℝ) 1, ∀ v ∈ Icc (1/4 : ℝ) 1,
      ∀ s ∈ Icc (1/4 : ℝ) 1, ∀ h j : ℤ,
        let T := (1+|(h : ℝ)|)^k * (1+|(j : ℝ)|)^k
        T * ‖middleProductAmplitude w u v s h j‖ ≤ C ∧ ∀ t ∈ Icc (1/4 : ℝ) 1,
        T * ‖middleProductAmplitude w u v s h j - middleProductAmplitude w u v t h j‖ ≤ C*|s-t| := by
  obtain ⟨C,hC,H⟩ := middleRowAmplitude_uniform w hw k
  refine ⟨2*(C*C),by positivity,?_⟩
  intro u hu v hv s hs h j
  let P := (1+|(h : ℝ)|)^k
  let Q := (1+|(j : ℝ)|)^k
  let F (s : ℝ) := middleRowAmplitude w u s h
  let G (s : ℝ) := middleRowAmplitude w v s j
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨Fs,DF⟩ := H u hu s hs h
  obtain ⟨Gs,DG⟩ := H v hv s hs j
  constructor
  · change P*Q*‖F s*starRingEnd ℂ (G s)‖ ≤ _
    rw [norm_mul,Complex.norm_conj]
    calc
      _ = (P*‖F s‖)*(Q*‖G s‖) := by ring
      _ ≤ C*C := mul_le_mul Fs Gs (by positivity) hC.le
      _ ≤ _ := by nlinarith [sq_nonneg C]
  intro t ht
  have Ft := (H u hu t ht h).1
  let z := |s-t|
  have hz : 0 ≤ z := abs_nonneg _
  have hdiff : F s*starRingEnd ℂ (G s) - F t*starRingEnd ℂ (G t) =
      (F s-F t)*starRingEnd ℂ (G s) + F t*starRingEnd ℂ (G s-G t) := by rw [map_sub]; ring
  change P*Q*‖F s*starRingEnd ℂ (G s)-F t*starRingEnd ℂ (G t)‖ ≤ 2*(C*C)*z
  rw [hdiff]
  calc
    _ ≤ P*Q*(‖(F s-F t)*starRingEnd ℂ (G s)‖+‖F t*starRingEnd ℂ (G s-G t)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (P*‖F s-F t‖)*(Q*‖G s‖)+(P*‖F t‖)*(Q*‖G s-G t‖) := by
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]; ring
    _ ≤ (C*z)*C+C*(C*z) := by
      exact add_le_add (mul_le_mul (DF t ht) Gs (by positivity) (by positivity))
        (mul_le_mul Ft (DG t ht) (by positivity) hC.le)
    _ = _ := by ring

end MobiusDeterminant
