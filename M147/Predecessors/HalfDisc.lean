module

public import Predecessors.Conclusion

@[expose] public section

set_option backward.privateInPublic true

namespace M147Inputs
open Metric Complex Set
noncomputable section

/-- 对解析函数 g 的差商再用一次 Schwarz 引理。 -/
private theorem slope_diff {g : ℂ → ℂ} {c : ℂ} {M : ℝ} (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball c (1/4)))
    (hm : ∀ z ∈ ball c (1/4), (g z).re - (g c).re ≤ M) :
    ∀ z ∈ ball c (1/8), dist (dslope g c z) (dslope g c c) ≤ 256*M*dist z c := by
  have hg' := hg.mono (ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/4))
  have hm' : MapsTo g (ball c (1/8)) (closedBall (g c) (2*M)) := by
    intro z hz
    have hz' := ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/4) hz
    have hx := AuditMS.n69 (fun w => g w - g c) c (1/4) M (by norm_num) hM
      (hg.sub_const _) (fun w hw => by simpa only [Complex.sub_re] using hm w hw)
      (sub_self _) z hz'
    rw [mem_closedBall, dist_eq_norm]
    refine hx.trans ?_
    rw [mem_ball,dist_eq_norm] at hz
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hd : DifferentiableOn ℂ (dslope g c) (ball c (1/8)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/8))).mpr hg'
  have hs : ∀ z ∈ ball c (1/8), ‖dslope g c z‖ ≤ 16 * M := by
    intro z hz
    exact (Complex.norm_dslope_le_div_of_mapsTo_ball hg' hm' hz).trans_eq (by ring)
  have hds : MapsTo (dslope g c) (ball c (1/8)) (closedBall (dslope g c c) (32 * M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [hs z hz, hs c (mem_ball_self (by norm_num))]
  intro z hz
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hds hz).trans_eq (by ring)

private theorem slope_real (g : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    r * (dslope g c (c+r)).re = (g (c+r)).re - (g c).re := by
  have h := sub_smul_dslope g c (c+(r:ℂ))
  rw [add_sub_cancel_left, smul_eq_mul] at h
  simpa using congrArg Complex.re h

private theorem triangle (u v : ℝ) : |u| ≤ |u-v| + |v| :=
  calc |u| = |u-v+v| := by rw [sub_add_cancel]
       _ ≤ _ := abs_add_le _ _

/-- 在两个右侧点的界控制一次项，因此向左延拓时大参数只乘以 h²。 -/
theorem log_extrapolation {f : ℂ → ℂ} {c : ℂ} {h B U : ℝ}
    (hh : 0 < h) (hs : h ≤ 1/32) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hf : DifferentiableOn ℂ f (ball c (1/4)))
    (hne : ∀ z ∈ ball c (1/4), f z ≠ 0)
    (hm : ∀ z ∈ ball c (1/4), Real.log ‖f z‖ ≤ U)
    (h0 : |Real.log ‖f c‖| ≤ B) (h1 : |Real.log ‖f (c+h)‖| ≤ B)
    (k : ℝ) (hk : |k| ≤ 2*h) :
    |Real.log ‖f (c+k)‖| ≤ 7*B + 1536*h^2*(U+1) := by
  obtain ⟨g,hg,hexp⟩ := AuditMS.n67 f c (1/4) hf hne
  have hlog (z : ℂ) (hz : z ∈ ball c (1/4)) : Real.log ‖f z‖ = (g z).re := by
    rw [← hexp z hz, Complex.norm_exp,Real.log_exp]
  have hdist (v : ℝ) : dist (c+(v:ℂ)) c = |v| := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]

  have hv (v : ℝ) (hv' : |v| ≤ 2 * h) : c+(v:ℂ) ∈ ball c (1/8) := by
    rw [mem_ball,hdist]
    linarith
  have hmemb := hv h (by rw [abs_of_pos hh]; linarith)
  have hinc : ball c (1/8) ⊆ ball c (1/4) := ball_subset_ball (by norm_num)
  rw [hlog _ (mem_ball_self (by norm_num))] at h0
  rw [hlog _ (hinc hmemb)] at h1
  rw [hlog _ (hinc (hv k hk))]
  let M := U+B+1
  have hM : 0 < M := by unfold M; linarith
  have hm' (z : ℂ) (hz : z ∈ ball c (1/4)) : (g z).re - (g c).re ≤ M := by
    have hb := hm z hz
    rw [hlog z hz] at hb
    unfold M
    linarith [(abs_le.mp h0).1]
  have hdiff : |(dslope g c (c+k)).re - (dslope g c (c+h)).re| ≤ 768*M*h := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ (dslope g c c)).trans ?_
    have hx := slope_diff hM hg hm' _ (hv k hk)
    have hy := slope_diff hM hg hm' _ hmemb
    rw [hdist] at hx
    rw [hdist,abs_of_pos hh] at hy
    nlinarith

  have hdk : h * |(dslope g c (c+h)).re| ≤ 2*B := by
    rw [show h * |(dslope g c (c+h)).re| = |h * (dslope g c (c+h)).re| by
      rw [abs_mul,abs_of_pos hh], slope_real]
    exact (abs_sub _ _).trans (by linarith)
  have he : |(g (c+k)).re - (g c).re| ≤ 4*B + 1536*h^2*M := by
    rw [← slope_real,abs_mul]
    have hc := triangle ((dslope g c (c+k)).re) ((dslope g c (c+h)).re)
    calc
      _ ≤ (2*h)*(768*M*h + |(dslope g c (c+h)).re|) :=
          mul_le_mul hk (by linarith) (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  refine (triangle (g (c+k)).re (g c).re).trans ?_
  have hsmall : 1536*h^2*B ≤ 2*B := by
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_self_le_mul_self hh.le hs]) hB
  unfold M at he
  linarith

#print axioms log_extrapolation
end
end M147Inputs
