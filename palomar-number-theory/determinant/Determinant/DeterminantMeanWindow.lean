module

public import Determinant.WindowVariation
public import Determinant.FrozenAmplitude

@[expose] public section

open Finset
open scoped FourierTransform

namespace MobiusDeterminant

noncomputable def determinantMeanWindow (w : Fin 4 → ℝ → ℝ) (r : ℕ) (h : ℤ) (N m : ℕ) : ℂ :=
  let U := Real.sqrt (N:ℝ)
  if r.Coprime N ∧ U/4≤(r:ℝ) ∧ (r:ℝ)≤U then
    ((w 1 (r/U)*(U/r):ℝ):ℂ)*𝓕 (normalizedWeight w ((m:ℝ)/U,U/r)) ((h:ℝ)*(U/r))
  else 0

/-- Endpoint and mesh variation throughout the fixed interval 1 through 4r,
including its extension past the support at m=√N. -/
theorem determinant_mean_window_control (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (k : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ (r : ℕ), 0<r → ∀ (h : ℤ) (N : ℕ),
      let E := C/(1+|(h:ℝ)|^k)
      (∀ m≤4*r, ‖determinantMeanWindow w r h N m‖ ≤ E) ∧
      ∀ m ∈ Ico 1 (4*r), ‖determinantMeanWindow w r h N (m+1)-determinantMeanWindow w r h N m‖ ≤ E/r := by
  let S := Set.Icc (0:ℝ) 4 ×ˢ Set.Icc (1:ℝ) 4
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hs := normalizedWeight_smooth w (fun i => (hw i).1)
  have hsup := fun (p : ℝ×ℝ) (_ : p∈S) => normalizedWeight_support w (hw 2).2 p
  obtain ⟨C,hC,HC⟩ := uniform_window_decay _ hs S hS hsup k
  obtain ⟨K,hK,HK⟩ := uniform_window_variation _ hs S hS hv hsup k
  obtain ⟨M,HM⟩ := (isCompact_Icc (a := (1/4:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := w 1) ((hw 1).1 0).continuous.continuousOn
  let P := 4*(1+|M|)
  have hP : 0<P := by dsimp [P]; positivity
  refine ⟨P*(C+K),by positivity,?_⟩
  intro r hr h N E
  let U := Real.sqrt (N:ℝ)
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hd : 0<1+|(h:ℝ)|^k := by positivity
  have hE : 0≤E := by dsimp [E]; positivity
  by_cases hc : r.Coprime N ∧ U/4≤(r:ℝ) ∧ (r:ℝ)≤U
  swap
  · simp only [determinantMeanWindow,show ¬(r.Coprime N ∧ Real.sqrt (N:ℝ)/4≤r ∧ (r:ℝ)≤Real.sqrt N) from hc,
      ite_false,sub_self,norm_zero]
    exact ⟨fun _ _ => hE,fun _ _ => div_nonneg hE hr0.le⟩
  have hu : 0<U := hr0.trans_le hc.2.2
  let b := U/r
  have hb : b∈Set.Icc (1:ℝ) 4 := ⟨(one_le_div hr0).mpr hc.2.2,(div_le_iff₀ hr0).mpr (by linarith [hc.2.1])⟩
  have hx : (r:ℝ)/U∈Set.Icc (1/4:ℝ) 1 := ⟨(le_div_iff₀ hu).mpr (by linarith [hc.2.1]),(div_le_one hu).mpr hc.2.2⟩
  let B : ℂ := ((w 1 (r/U)*b:ℝ):ℂ)
  have hB : ‖B‖≤P := by
    rw [show ‖B‖=|w 1 (r/U)| * |b| by simp [B],abs_of_nonneg (by linarith [hb.1] : 0≤b)]
    have ht := HM _ hx
    rw [Real.norm_eq_abs] at ht
    calc
      _ ≤ (1+|M|)*4 := mul_le_mul (ht.trans (by linarith [le_abs_self M])) hb.2 (by linarith [hb.1]) (by positivity)
      _ = _ := by dsimp [P]; ring
  let q := 1+|(h:ℝ)|^k
  have hq : q ≤ 1+|(h:ℝ)*b|^k := by
    apply add_le_add le_rfl
    rw [abs_mul,abs_of_nonneg (by linarith [hb.1] : 0≤b)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_right (abs_nonneg _) hb.1) k
  let p := fun m : ℕ => ((m:ℝ)/U,b)
  have hp {m : ℕ} (hm : m≤4*r) : p m∈S := by
    refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hu.le,(div_le_iff₀ hu).mpr ?_⟩,hb⟩
    have hm' : (m:ℝ)≤4*(r:ℝ) := by exact_mod_cast hm
    linarith [hc.2.2]
  have he (m : ℕ) : determinantMeanWindow w r h N m =
      B*𝓕 (normalizedWeight w (p m)) ((h:ℝ)*b) := ite_eq_left hc
  constructor
  · intro m hm
    rw [he,norm_mul]
    have hs' := (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (HC _ (hp hm) ((h:ℝ)*b))
    have hb' := (mul_le_mul_of_nonneg_right hB (norm_nonneg (𝓕 (normalizedWeight w (p m)) ((h:ℝ)*b))))
    apply hb'.trans
    apply (le_div_iff₀ hd).mpr
    dsimp only [q] at hs'
    linarith only [mul_le_mul_of_nonneg_left hs' hP.le,mul_pos hP hK]
  · intro m hm
    rw [he,he,←mul_sub,norm_mul]
    have hm' := (mem_Ico.mp hm).2
    have hs' := (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
      (HK _ (hp (show m+1≤4*r by omega)) _ (hp (by omega : m≤4*r)) ((h:ℝ)*b))
    have hp' : ‖p (m+1)-p m‖ = 1/U := by
      simp [p,Prod.norm_def,add_div,Real.norm_eq_abs,abs_of_pos hu,one_div,hu.le]
    rw [hp'] at hs'
    have hs'' : ‖𝓕 (normalizedWeight w (p (m+1))) ((h:ℝ)*b)-𝓕 (normalizedWeight w (p m)) ((h:ℝ)*b)‖ ≤
        (K/q)/U := by
      apply (le_div_iff₀ hu).mpr
      apply (le_div_iff₀ hd).mpr
      field_simp [hu.ne'] at hs'
      linarith only [hs']
    apply (mul_le_mul hB hs'' (norm_nonneg _) hP.le).trans
    calc
      _ ≤ P*((K/q)/r) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (div_nonneg hK.le hd.le) hr0 hc.2.2) hP.le
      _ ≤ E/r := by
        dsimp only [E,q]
        rw [←mul_div_assoc,←mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hr0.le
        apply div_le_div_of_nonneg_right _ hd.le
        linarith only [mul_pos hP hC]

end MobiusDeterminant
