module

public import Predecessors.Conclusion

@[expose] public section

set_option backward.privateInPublic true

/-
本文件的积分估计和参数换算改编自 Scott D. Hughes 等的 Hughes v1.0.0
中 ZsLargeU695、ParamsScalars699、ZsContour695，Apache-2.0 许可见 LICENSE。
这里仅在固定带宽、大高度上取轮廓界，常数允许依赖带宽。
-/

namespace M147Inputs

open ArcsZS ArcsZSRoute Complex

/-- 选择更小的长度指数后，二次幂的指数落在原轮廓估计的误差范围内。 -/
private lemma exponent_for_strip (δ C0 K : ℝ) (hδ : 0 < δ) (hC : 0 < C0)
    (hK : K ≤ C0 / δ) :
    K * (eta δ C0) ^ 2 ≤ 4.45 * (eta δ C0) ^ (3 / 2 : ℝ) := by
  let A := C0 / δ
  have hA : 0 < A := div_pos hC hδ
  have he : 0 < eta δ C0 := (Params699.eta_data δ C0 hδ hC).1
  have hs : Real.sqrt (eta δ C0) = 1 / (20 * (A + 1)) := by
    have hr : 0 ≤ 1 / (20 * (A + 1)) := by positivity
    have hid : eta δ C0 = (1 / (20 * (A + 1))) ^ 2 := by
      change 1 / (400 * (A + 1) ^ 2) = (1 / (20 * (A + 1))) ^ 2
      field_simp
      ring
    rw [hid, Real.sqrt_sq hr]
  have hthree : (eta δ C0) ^ (3 / 2 : ℝ) = eta δ C0 * Real.sqrt (eta δ C0) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hratio : K * Real.sqrt (eta δ C0) ≤ 4.45 := by
    rw [hs, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < 20 * (A + 1))).2
    change K ≤ A at hK
    linarith
  calc
    K * (eta δ C0) ^ 2 = (K * Real.sqrt (eta δ C0)) * (eta δ C0) ^ (3 / 2 : ℝ) := by
      rw [hthree]
      calc
        _ = K * eta δ C0 * Real.sqrt (eta δ C0) ^ 2 := by rw [Real.sq_sqrt he.le]; ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg he.le _)

/-- 在固定带宽上，令 u 足够大以吸收常数。右侧半平面使用已证明的对数界。 -/
private lemma zeta_on_contour (η K C : ℝ) (hη : 0 < η) (hC : 0 < C)
    (hexp : K * η ^ 2 ≤ 4.45 * η ^ (3 / 2 : ℝ))
    (hz : ∀ σ τ : ℝ, 1 - η ≤ σ → σ ≤ 1 → 3 ≤ |τ| →
      ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ (K * η ^ 2))
    (u : ℝ) (hu : Real.exp C ≤ u) (σ τ : ℝ)
    (hσ : 1 - η ≤ σ) (ht : 3 ≤ |τ|) (htu : |τ| ≤ 2 * u) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ zbd η u := by
  unfold zbd
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have he0 : (0 : ℝ) ≤ 4.45 * η ^ (3 / 2 : ℝ) := by positivity
  have hlog : C ≤ Real.log (2 * u + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * u + 2) := hC.le.trans hlog
  rcases le_total σ 1 with hs | hs
  · have hp : |τ| ^ (K * η ^ 2) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ |τ|) hexp)
        (Real.rpow_le_rpow (abs_nonneg _) htu he0)
    calc
      _ ≤ C * |τ| ^ (K * η ^ 2) := hz σ τ hσ hs ht
      _ ≤ (82 * Real.log (2 * u + 2)) * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) :=
        mul_le_mul (by linarith) hp (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = _ := by ring
  · have hl : Real.log (|τ| + 2) ≤ Real.log (2 * u + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hp : 1 ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) he0
    calc
      _ ≤ 5 * Real.log (|τ| + 2) := AuditZS.n14 σ τ hs (by linarith)
      _ ≤ 82 * 1 * Real.log (2 * u + 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hlog0

/-- 前缀和估计只用一个固定的 η，且只在大高度上使用轮廓界。 -/
private lemma prefix_of_contour (δ C0 U : ℝ) (hδ : 0 < δ) (hC0 : 0 < C0)
    (hcontour : ∀ u : ℝ, U ≤ u → ∀ σ τ : ℝ, 1 - eta δ C0 ≤ σ → 3 ≤ |τ| → |τ| ≤ 2 * u →
      ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ zbd (eta δ C0) u) :
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N → ‖pre y u‖ ≤ C * N ^ (1 - eta δ C0 / 8) := by
  obtain ⟨hη0, hη1, C, x0, hP⟩ := AuditZS.n44 δ C0 hδ hC0
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)) U
  obtain ⟨X, hX⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hδ) M
  refine ⟨C, max x0 X, ?_⟩
  intro x hx N u y hN hu1 hu2 hy1 hy2
  obtain ⟨hx0, hxX⟩ := max_le_iff.mp hx
  have hZ := hcontour u ((hM N ((hX x hxX).trans hN)).trans hu1.le)
  obtain ⟨_hN1, hh0, hh1, hT0, hTu, hE⟩ := hP x hx0 N u y hN hu1 hu2 hy1 hy2
  unfold err at hE
  generalize eta δ C0 = η at *
  generalize hp η N = h at *
  generalize Tp η N = T at *
  have hy0 : (0 : ℝ) < y := by linarith
  have hα1 : (1 : ℝ) < 1 + η / 4 := by linarith
  have hα2 : 1 + η / 4 ≤ (2 : ℝ) := by linarith
  have hσ0 : (0 : ℝ) < 1 - η := by linarith
  have hσα : 1 - η ≤ 1 + η / 4 := by linarith
  have hσ34 : (3 : ℝ) / 4 ≤ 1 - η := by linarith
  have hσ2 : 1 - η ≤ (2 : ℝ) := by linarith
  have hTu' : T < u := by linarith
  have hleft : ∀ t : ℝ, -T ≤ t → t ≤ T →
      ‖riemannZeta (((1 - η : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro t ht1 ht2
    apply hZ (1 - η) (t - u) le_rfl
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hhor : ∀ x : ℝ, 1 - η ≤ x → x ≤ 1 + η / 4 →
      ‖riemannZeta ((x : ℂ) + ((-T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u ∧
        ‖riemannZeta ((x : ℂ) + ((T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro x hx1 _hx2
    constructor
    · apply hZ x (-T - u) hx1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · apply hZ x (T - u) hx1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have e1 := AuditZS.n33 h y u hh0 hy0
  have e2 := AuditZS.n37 (1 + η / 4) h y u hα1 hα2 hh0 hh1 hy0
  have e3 := AuditZS.n39 (1 + η / 4) h y u T hα1 hα2 hh0 hh1 hy0 hT0
  have e4 := AuditZS.n40 (1 - η) (1 + η / 4) h y u T hσ0 hσα hh0 hy0 hT0 hTu'
  have e5 := AuditZS.n41 (1 - η) h y u T (zbd η u) hσ34 hσ2 hh0 hh1 hy0 hT0.le hleft
  have e6 := AuditZS.n42 (1 - η) (1 + η / 4) h y u T (zbd η u) hσ34 hσα hα2 hh0 hh1 hy1 hhor
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key : pre y u = (pre y u - smo h y u) +
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T) := by
    rw [← e4, ← e2]; ring
  have hCc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ ≤
      1 / (2 * Real.pi) * (16 * Real.pi * zbd η u * y ^ (1 - η) / h +
        32 * (1 + η / 4 - (1 - η)) * zbd η u * y ^ (1 + η / 4) / (h * (1 + T ^ 2))) := by
    rw [norm_mul, hc]
    gcongr
    calc ‖vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T‖
        ≤ ‖vert (1 - η) h y u T‖ + ‖I * horiz (1 - η) (1 + η / 4) h y u T‖ := norm_add_le _ _
      _ = ‖vert (1 - η) h y u T‖ + ‖horiz (1 - η) (1 + η / 4) h y u T‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ _ := add_le_add e5 e6
  have htri : ‖pre y u‖ ≤ ‖pre y u - smo h y u‖ +
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T‖ +
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ := by
    calc ‖pre y u‖ = ‖(pre y u - smo h y u) +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ := congrArg _ key
      _ ≤ _ := norm_add₃_le
  linarith [htri, e1, e3, hCc, hE]

/-- 只要有固定窄带内的二次指数界，就能推出 Hughes 的 ZBody。 -/
theorem zbody_of_quadratic
    (hz : ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 32 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 - η ≤ σ → σ ≤ 1 → 3 ≤ |τ| →
        ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * |τ| ^ (K * η ^ 2)) :
    ArcsZS.ZBody := by
  obtain ⟨K, hK, hzeta⟩ := hz
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  intro δ C0 hδ hC0
  let d := min δ (C0 / K)
  have hd : 0 < d := lt_min hδ (div_pos hC0 hK0)
  have hdδ : d ≤ δ := min_le_left _ _
  have hk : K ≤ C0 / d := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm]
    exact (le_div_iff₀ hK0).1 (min_le_right _ _)
  obtain ⟨he, he400, _⟩ := Params699.eta_data d C0 hd hC0
  obtain ⟨C, hC, hbound⟩ := hzeta (eta d C0) he (by linarith)
  have hcontour := zeta_on_contour (eta d C0) K C he hC
    (exponent_for_strip d C0 K hd hC0 hk) hbound
  obtain ⟨A, X, hpref⟩ := prefix_of_contour d C0 (Real.exp C) hd hC0 hcontour
  have hc : 0 < eta d C0 / 8 := by positivity
  obtain ⟨B, Y, hfull⟩ := AuditZS.n47 AuditZS.n13 d C0 (eta d C0 / 8) A X hd hC0 hc hpref
  refine ⟨eta d C0 / 8, B, max 1 Y, hc, ?_⟩
  intro x hx N u a b hN hu huX ha hb
  obtain ⟨hx1, hxY⟩ := max_le_iff.mp hx
  exact hfull x hxY N u a b ((Real.rpow_le_rpow_of_exponent_le hx1 hdδ).trans hN) hu huX ha hb

#print axioms zbody_of_quadratic

end M147Inputs
