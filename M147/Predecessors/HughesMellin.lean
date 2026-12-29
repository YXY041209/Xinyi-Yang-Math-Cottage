module

public import Predecessors.HughesDefs
public import Predecessors.HughesRoughMu

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 CoreCompRv752
section
/-!
# Verification review: kernel check of the written composition n88

`CoreMC` (n68) from the nine frozen pieces n52, n55, n56, n57, n58, n59, n61, n63, n65, with the witnesses
`K = K_P`, `X1 = max X0 X_P` of the written composition (P1 of n88). Fresh namespace; nothing frozen is restated.
-/

namespace CoreCompRv752

open ArcsMS ArcsMSCore ArcsMSChain Complex

/-- The final triangle inequality of P5: `P = (P - S) + (S - c Va) + c (Vs + I H)`. -/
theorem assemble (P S c Va Vs H : ℂ) (r e1 e3 e5 e6 : ℝ) (hc : ‖c‖ = r)
    (h1 : ‖P - S‖ ≤ e1) (h3 : ‖S - c * Va‖ ≤ e3) (h4 : Va = Vs + I * H)
    (h5 : ‖Vs‖ ≤ e5) (h6 : ‖H‖ ≤ e6) :
    ‖P‖ ≤ e1 + e3 + r * (e5 + e6) := by
  have hr : 0 ≤ r := hc ▸ norm_nonneg c
  have decomp : P = (P - S) + (S - c * Va) + c * (Vs + I * H) := by rw [← h4]; ring
  have hVH : ‖Vs + I * H‖ ≤ e5 + e6 := by
    calc ‖Vs + I * H‖ ≤ ‖Vs‖ + ‖I * H‖ := norm_add_le _ _
      _ = ‖Vs‖ + ‖H‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ e5 + e6 := add_le_add h5 h6
  calc ‖P‖ = ‖(P - S) + (S - c * Va) + c * (Vs + I * H)‖ := by rw [← decomp]
    _ ≤ ‖(P - S) + (S - c * Va)‖ + ‖c * (Vs + I * H)‖ := norm_add_le _ _
    _ ≤ (‖P - S‖ + ‖S - c * Va‖) + ‖c * (Vs + I * H)‖ := by
        gcongr; exact norm_add_le _ _
    _ = ‖P - S‖ + ‖S - c * Va‖ + r * ‖Vs + I * H‖ := by rw [norm_mul, hc]
    _ ≤ e1 + e3 + r * (e5 + e6) := by
        gcongr

/-- `CoreMC` from the nine frozen pieces, in the order of n68's `--uses` list. -/
theorem coreMC_of (hSm : SmoothErrMC) (hEx : ExactMC) (hRL : RightLineMC) (hTr : TruncG)
    (hSh : ShiftG) (hHo : HoloInvL) (hLB : LeftBoundG) (hHB : HorizBoundG) (hPa : ParamsMS) :
    CoreMC := by
  intro A α0 C1 C X0 hA hα0 hα01 hC1 hC hInv
  obtain ⟨K, XP, hP⟩ := hPa A α0 C1 C hA hα0 hα01 hC1 hC
  refine ⟨K, max X0 XP, ?_⟩
  intro X hX q hqNZ χ hq t ht1 ht2 y hy1 hy2
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hXP : XP ≤ X := le_trans (le_max_right _ _) hX
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨_hX3, _hXa, hy1', hh0, hh1, hT0, hTX, hTT1, hα1, hα2, hσ34, hσ1, herr⟩ :=
    hP X hXP q hq1 hq y hy1 hy2
  have hy0 : 0 < y := by linarith
  have hσα : sig1 q X ≤ alp y := by linarith
  have hσpos : 0 < sig1 q X := by linarith
  -- P3: every height of the closed rectangle stays in `11 ≤ |v + t| ≤ 2X`.
  have height : ∀ v : ℝ, |v| ≤ Tp A C1 X → 11 ≤ |v + t| ∧ |v + t| ≤ 2 * X := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht1 ht2
      have hpos : 0 ≤ v + t := by linarith
      rw [abs_of_nonneg hpos]
      constructor <;> linarith
    · rw [abs_of_neg ht0] at ht1 ht2
      have hneg : v + t ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      constructor <;> linarith
  -- P3: the `InvLAt` bound at every point of the rectangle.
  have bnd : ∀ u v : ℝ, sig1 q X ≤ u → |v| ≤ Tp A C1 X →
      ‖invL χ t ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.log X ^ C1 := by
    intro u v hu hv
    obtain ⟨hlo, hhi⟩ := height v hv
    have key := hInv X hX0 q χ hq u (v + t) hu hlo hhi
    have e : (u : ℂ) + (v : ℂ) * I + (t : ℂ) * I = (u : ℂ) + ((v + t : ℝ) : ℂ) * I := by
      push_cast; ring
    unfold invL
    rw [e]
    exact key.2
  -- P3: membership in the closed rectangle.
  have hRect : ∀ s ∈ (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)),
      sig1 q X ≤ s.re ∧ |s.im| ≤ Tp A C1 X := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, abs_le.mpr hs.2⟩
  -- P3 / n59: holomorphy on the rectangle (nonvanishing from InvLAt, pole excluded by height).
  have hDiff : DifferentiableOn ℂ (invL χ t)
      (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)) := by
    apply hHo q χ t
    intro s hs
    obtain ⟨hre, him⟩ := hRect s hs
    obtain ⟨hlo, hhi⟩ := height s.im him
    have key := hInv X hX0 q χ hq s.re (s.im + t) hre hlo hhi
    have e : s + (t : ℂ) * I = (s.re : ℂ) + ((s.im + t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    refine ⟨Or.inl ?_, key.1⟩
    intro h1
    have h2 : s.im + t = 0 := by
      have h3 := congrArg Complex.im h1
      simpa using h3
    rw [h2, abs_zero] at hlo
    norm_num at hlo
  -- P4: the nine applications.
  obtain ⟨hcont, hM⟩ := hRL q χ t (alp y) hα1
  have e1 := hSm q χ t (hp A X) y hh0 hy0
  have e2 := hEx q χ t (alp y) (hp A X) y hα1 hα2 hh0 hh1 hy0
  have e3 := hTr (invL χ t) (alp y) (hp A X) y (Tp A C1 X) (1 + 1 / (alp y - 1))
    (by linarith) hα2 hh0 hh1 hy0 hT0 hcont hM
  have e4 := hSh (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) hσpos hσα hh0 hy0 hT0.le hDiff
  have e5 := hLB (invL χ t) (sig1 q X) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 (by linarith) hh0 hh1 hy0 hT0.le
    (fun v hv1 hv2 => bnd (sig1 q X) v le_rfl (abs_le.mpr ⟨hv1, hv2⟩))
  have e6 := hHB (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 hσα hα2 hh0 hh1 hy1'
    (fun x hx1 _ => ⟨bnd x (-(Tp A C1 X)) hx1 (by rw [abs_neg, abs_of_pos hT0]),
                     bnd x (Tp A C1 X) hx1 (by rw [abs_of_pos hT0])⟩)
  rw [← e2] at e3
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- P5: the four error terms sum to `err` exactly (by definition of `err`).
  have hfin : ‖pre χ t y‖ ≤
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y :=
    assemble _ _ _ _ _ _ _ _ _ _ _ hc e1 e3 e4 e5 e6
  -- P6.
  exact hfin.trans herr

end CoreCompRv752
end


-- 原模块 HoloInvL747
section
namespace MSInvHol747

open ArcsMSCore ArcsMSChain Complex Set

/-- Line 867: the translated reciprocal is holomorphic on any set avoiding
the pole of the L-function and its zeros. -/
theorem holoInvL : HoloInvL := by
  intro q _ χ t R hR s hs
  have hpole := (hR s hs).1
  have hnz := (hR s hs).2
  have dL := DirichletCharacter.differentiableAt_LFunction χ (s + (t : ℂ) * I) hpole
  have dtrans : DifferentiableAt ℂ (fun z : ℂ => z + (t : ℂ) * I) s :=
    differentiableAt_id.add (differentiableAt_const _)
  exact ((dL.inv hnz).comp s dtrans).differentiableWithinAt

end MSInvHol747
end


-- 原模块 MellinReindex721
section
namespace MellinWork721
open Finset Complex

theorem sum_antidiagonal_interval (f : ℕ → ℕ → ℂ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    (∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ∑ ak ∈ d.divisorsAntidiagonal, f ak.1 ak.2) =
      ∑ u ∈ Icc 1 ⌊b⌋₊, ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊, f u k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun v _ => (⟨v.2.1, v.2.2⟩ : Σ _ : ℕ, ℕ))
  · intro v hv
    obtain ⟨hd, hak⟩ := mem_sigma.mp hv
    obtain ⟨hprod, hd0⟩ := Nat.mem_divisorsAntidiagonal.mp hak
    have hu0 : 0 < v.2.1 := Nat.pos_of_ne_zero (by
      intro h0
      apply hd0
      simpa [h0] using hprod.symm)
    have hk0 : 0 < v.2.2 := Nat.pos_of_ne_zero (by
      intro h0
      apply hd0
      simpa [h0] using hprod.symm)
    have hud : v.2.1 ≤ v.1 := by nlinarith
    have hlow : a ≤ (v.1 : ℝ) := (Nat.ceil_le.mp (mem_Icc.mp hd).1)
    have hhigh : (v.1 : ℝ) ≤ b := (Nat.floor_le hb).trans' (Nat.cast_le.mpr (mem_Icc.mp hd).2)
    have hup : (0 : ℝ) < v.2.1 := Nat.cast_pos.mpr hu0
    have hprodR : (v.2.1 : ℝ) * v.2.2 = (v.1 : ℝ) := by exact_mod_cast hprod
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨hu0, hud.trans (mem_Icc.mp hd).2⟩
    · apply mem_Icc.mpr
      constructor
      · apply Nat.ceil_le.mpr
        exact (div_le_iff₀ hup).mpr (by nlinarith)
      · apply Nat.le_floor
        exact (le_div_iff₀ hup).mpr (by nlinarith)
  · intro v hv w hw heq
    obtain ⟨_, hvp⟩ := mem_sigma.mp hv
    obtain ⟨_, hwp⟩ := mem_sigma.mp hw
    have hvprod := (Nat.mem_divisorsAntidiagonal.mp hvp).1
    have hwprod := (Nat.mem_divisorsAntidiagonal.mp hwp).1
    have hu : v.2.1 = w.2.1 := congrArg Sigma.fst heq
    have hk : v.2.2 = w.2.2 := by simpa using congrArg Sigma.snd heq
    have hd : v.1 = w.1 := hvprod.symm.trans (by simpa only [hu, hk] using hwprod)
    exact Sigma.ext hd (heq_of_eq (Prod.ext hu hk))
  · intro v hv
    obtain ⟨hu, hk⟩ := mem_sigma.mp hv
    have hu0 : 0 < v.1 := (mem_Icc.mp hu).1
    have huR : (0 : ℝ) < v.1 := Nat.cast_pos.mpr hu0
    have hlow : a ≤ (v.1 : ℝ) * v.2 := by
      have := Nat.ceil_le.mp (mem_Icc.mp hk).1
      simpa only [mul_comm] using (div_le_iff₀ huR).mp this
    have hhigh : (v.1 : ℝ) * v.2 ≤ b := by
      have hfloor := Nat.floor_le (div_nonneg hb huR.le)
      have hk' : (v.2 : ℝ) ≤ b / (v.1 : ℝ) := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hfloor
      simpa only [mul_comm] using (le_div_iff₀ huR).mp hk'
    have hk0 : 0 < v.2 := by
      have hprodpos : (0 : ℝ) < (v.1 : ℝ) * v.2 := ha.trans_le hlow
      by_contra hknot
      have hz : v.2 = 0 := Nat.eq_zero_of_not_pos hknot
      simpa only [hz, Nat.cast_zero, mul_zero, lt_self_iff_false] using hprodpos
    refine ⟨⟨v.1 * v.2, (v.1, v.2)⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    constructor
    · apply mem_Icc.mpr
      constructor
      · exact Nat.ceil_le.mpr (by exact_mod_cast hlow)
      · exact Nat.le_floor (by exact_mod_cast hhigh)
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hu0.ne' hk0.ne'⟩
  · intro v hv
    rfl

theorem factor_interval (hfactor : ArcsMSPlan.Factor) (Z a b t : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I)) =
      ∑ u ∈ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z),
        (χ u * (u : ℂ) ^ ((t : ℂ) * I)) *
          ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I) := by
  classical
  let f : ℕ → ℕ → ℂ := fun u k =>
    (if ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
        (χ u * (u : ℂ) ^ ((t : ℂ) * I)) * (χ k * (k : ℂ) ^ ((t : ℂ) * I))
  have hterm : ∀ d, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I) =
      ∑ ak ∈ d.divisorsAntidiagonal, f ak.1 ak.2 := by
    intro d
    have h := congrArg Complex.ofReal (hfactor Z d)
    push_cast at h
    rw [h, sum_mul, sum_mul]
    apply sum_congr rfl
    intro ak hak
    have hd := (Nat.mem_divisorsAntidiagonal.mp hak).1
    rw [← hd, Nat.cast_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    dsimp [f]
    split_ifs <;> norm_num <;> ring
  simp_rw [hterm]
  rw [sum_antidiagonal_interval f a b ha hb, sum_filter]
  apply sum_congr rfl
  intro u hu
  by_cases hsm : ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z
  · dsimp only [f]
    rw [ite_eq_left hsm]
    simp only [ite_eq_left hsm, one_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    ring
  · dsimp only [f]
    rw [ite_eq_right hsm]
    simp only [ite_eq_right hsm, zero_mul, sum_const_zero]

end MellinWork721
end


-- 原模块 MellinTrivial721
section
namespace MellinWork721
open Finset Complex

theorem norm_mobius_twist_le_one (q k : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hpow : ‖(k : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hkpos ((t : ℂ) * I)
    simpa using h
  rcases ArithmeticFunction.moebius_eq_or k with h | h | h
  · simp [h]
  · simpa only [h, Int.cast_one, one_mul, norm_mul, hpow, mul_one] using χ.norm_le_one k
  · simpa only [h, Int.cast_neg, Int.cast_one, neg_one_mul, norm_mul, norm_neg, hpow,
      mul_one] using χ.norm_le_one k

theorem norm_outer_twist_le_one (q u : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hu : 0 < u) : ‖χ u * (u : ℂ) ^ ((t : ℂ) * I)‖ ≤ 1 := by
  have hpow : ‖(u : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hu) ((t : ℂ) * I)
  simpa only [norm_mul, hpow, mul_one] using χ.norm_le_one u

theorem trivial_inner (D a b : ℝ) (hD : 0 < D) (ha : 0 < a) (hb : b ≤ 2 * D)
    (u q : ℕ) (hu : 0 < u) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ ≤
      2 * D / (u : ℝ) := by
  have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hsub : Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊ ⊆ Icc 1 ⌊2 * D / (u : ℝ)⌋₊ := by
    intro k hk
    apply mem_Icc.mpr
    constructor
    · exact (Nat.ceil_pos.mpr (div_pos ha huR)).trans_le (mem_Icc.mp hk).1
    · exact (mem_Icc.mp hk).2.trans
        (Nat.floor_mono (div_le_div_of_nonneg_right hb huR.le))
  calc
    _ ≤ ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
        ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊, (1 : ℝ) :=
      sum_le_sum (fun k _ => norm_mobius_twist_le_one q k χ t)
    _ = ((Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊).card : ℝ) := by simp
    _ ≤ ((Icc 1 ⌊2 * D / (u : ℝ)⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (⌊2 * D / (u : ℝ)⌋₊ : ℝ) := by simp
    _ ≤ 2 * D / (u : ℝ) := Nat.floor_le (by positivity)

end MellinWork721
end


-- 原模块 MellinDecay721
section
namespace MellinWork721
open Filter Asymptotics
open scoped Topology

/-- A logarithmic stretched exponential absorbs every prescribed logarithmic power. -/
theorem eventual_rankin_decay (κ c A F : ℝ) (hκ : 0 < κ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      F * Real.log x * Real.exp (-(c * Real.log x ^ κ)) ≤ Real.log x ^ (-A) := by
  let G := max F 0 + 1
  have hG : 0 < G := by dsimp [G]; positivity
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-(A + 1) / κ)).comp_tendsto
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)
  have hbound := hsmall.bound (one_div_pos.mpr hG)
  filter_upwards [hbound, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with x hx hlog
  have heq : (Real.log x ^ κ) ^ (-(A + 1) / κ) = Real.log x ^ (-(A + 1)) := by
    rw [← Real.rpow_mul hlog.le]
    congr 1
    field_simp
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos hlog κ) _)] at hx
  rw [heq] at hx
  have hF : F ≤ G := by dsimp [G]; linarith [le_max_left F 0]
  calc
    _ ≤ G * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hlog.le)
        (Real.exp_pos _).le
    _ ≤ G * Real.log x * ((1 / G) * Real.log x ^ (-(A + 1))) := by
      exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hx) (by positivity)
    _ = Real.log x * Real.log x ^ (-(A + 1)) := by field_simp
    _ = Real.log x ^ (-A) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hlog]
      congr 1
      ring

end MellinWork721
end


-- 原模块 MellinAssembly721
section
namespace MellinWork721
open Finset Complex Filter
set_option maxHeartbeats 1000000

theorem assembly : ArcsMSPlan.Assembly := by
  classical
  intro hshort hharm hfactor hrankin δ B C κ A hδ hB hC hκ hκ1 hA
  obtain ⟨K, xs, hs⟩ := hshort δ B C (A + 1) hδ hB hC (by linarith)
  obtain ⟨J, c, xr, hc, hr⟩ := hrankin κ δ hκ hκ1 hδ
  let P := max K 0
  let Q := max J 0
  have hP : 0 ≤ P := le_max_right _ _
  have hQ : 0 ≤ Q := le_max_right _ _
  obtain ⟨xe, he⟩ := eventually_atTop.mp (eventual_rankin_decay κ c A (2 * Q) hκ hc)
  refine ⟨2 * P + 1, max xs (max xr (max xe 3)), ?_⟩
  intro x hx D hDlo hDhi a b ha hb q χ hq hqB t ht
  have hx3 : 3 ≤ x := (le_max_right xe 3).trans
    ((le_max_right xr (max xe 3)).trans ((le_max_right xs _).trans hx))
  have hxpos : 0 < x := by linarith
  have hD : 0 < D := (Real.rpow_pos_of_pos hxpos δ).trans_le hDlo
  have hapos : 0 < a := hD.trans_le ha
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsave : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlog.le _
  have hfinal : 0 ≤ (2 * P + 1) * D * Real.log x ^ (-A) := by positivity
  by_cases hb0 : 0 ≤ b
  swap
  · have hceil : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr hapos
    rw [Nat.floor_of_nonpos (le_of_not_ge hb0), Icc_eq_empty_of_lt hceil, sum_empty, norm_zero]
    exact hfinal
  let Z := Real.exp (Real.log x ^ (1 - κ))
  let U : Finset ℕ := (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z)
  let S : Finset ℕ := U.filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt D)
  let T : Finset ℕ := U.filter (fun u : ℕ => ¬ (u : ℝ) ≤ Real.sqrt D)
  let inner : ℕ → ℂ := fun u =>
    ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)
  have hupos : ∀ u ∈ U, 0 < u := fun u hu => (mem_Icc.mp (mem_filter.mp hu).1).1
  have hsmall : ∀ u ∈ S, ‖inner u‖ ≤ P * D * Real.log x ^ (-(A + 1)) * (1 / (u : ℝ)) := by
    intro u hu
    obtain ⟨huU, husqrt⟩ := mem_filter.mp hu
    have hu0 : 0 < u := hupos u huU
    have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu0
    have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu0
    have hlow : x ^ (δ / 2) ≤ D / (u : ℝ) := by
      have hsqrtlo : x ^ (δ / 2) ≤ Real.sqrt D := by
        calc
          _ = Real.sqrt (x ^ δ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
            congr 1
            ring
          _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hDlo
      apply hsqrtlo.trans
      apply (le_div_iff₀ huR).mpr
      nlinarith [Real.sq_sqrt hD.le, mul_nonneg (Real.sqrt_nonneg D) (sub_nonneg.mpr husqrt)]
    have hhigh : D / (u : ℝ) ≤ 2 * x := by
      apply le_trans _ hDhi
      apply (div_le_iff₀ huR).mpr
      nlinarith
    have h' := hs x ((le_max_left xs _).trans hx) (D / (u : ℝ)) hlow hhigh q χ hq hqB t ht
      (a / (u : ℝ)) (b / (u : ℝ)) (div_le_div_of_nonneg_right ha huR.le) (by
        have := div_le_div_of_nonneg_right hb huR.le
        convert this using 1 <;> ring)
    calc
      _ ≤ K * (D / (u : ℝ)) * Real.log x ^ (-(A + 1)) := h'
      _ ≤ P * (D / (u : ℝ)) * Real.log x ^ (-(A + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left K 0) (div_nonneg hD.le huR.le)) hsave
      _ = _ := by ring
  have hlarge : ∀ u ∈ T, ‖inner u‖ ≤ 2 * D * (1 / (u : ℝ)) := by
    intro u hu
    have hu0 := hupos u (mem_filter.mp hu).1
    have h' := trivial_inner D a b hD hapos hb u q hu0 χ t
    simpa only [inner, div_eq_mul_inv, one_mul] using h'
  have hSharm : ∑ u ∈ S, (1 / (u : ℝ)) ≤ 2 * Real.log x := by
    have hsub : S ⊆ (Icc 1 ⌊Real.sqrt D⌋₊).filter
        (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z) := by
      intro u hu
      obtain ⟨huU, husqrt⟩ := mem_filter.mp hu
      obtain ⟨hubase, husmooth⟩ := mem_filter.mp huU
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hubase).1, Nat.le_floor husqrt⟩, husmooth⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans (hharm Z x D hx3 hDhi)
  have hTrankin : ∑ u ∈ T, (1 / (u : ℝ)) ≤ Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := by
    have hsub : T ⊆ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => Real.sqrt D < (u : ℝ) ∧
        ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z) := by
      intro u hu
      obtain ⟨huU, hunot⟩ := mem_filter.mp hu
      obtain ⟨hubase, husmooth⟩ := mem_filter.mp huU
      exact mem_filter.mpr ⟨hubase, lt_of_not_ge hunot, husmooth⟩
    have h' := hr x ((le_max_left xr _).trans ((le_max_right xs _).trans hx)) D hDlo ⌊b⌋₊
    calc
      _ ≤ ∑ u ∈ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => Real.sqrt D < (u : ℝ) ∧
          ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z), (1 / (u : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ J * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := h'
      _ ≤ Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left J 0) hlog.le)
          (Real.exp_pos _).le
  have hdec : 2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) ≤ Real.log x ^ (-A) :=
    he x ((le_max_left xe 3).trans
      ((le_max_right xr _).trans ((le_max_right xs _).trans hx)))
  have hlogcancel : Real.log x ^ (-(A + 1)) * Real.log x = Real.log x ^ (-A) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlog]
    congr 1
    ring
  rw [factor_interval hfactor Z a b t hapos hb0 q χ]
  calc
    _ ≤ ∑ u ∈ U, ‖(χ u * (u : ℂ) ^ ((t : ℂ) * I)) * inner u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ U, ‖inner u‖ := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_outer_twist_le_one q u χ t (hupos u hu)) (norm_nonneg (inner u))
    _ = (∑ u ∈ S, ‖inner u‖) + ∑ u ∈ T, ‖inner u‖ :=
      (sum_filter_add_sum_filter_not U (fun u => (u : ℝ) ≤ Real.sqrt D) _).symm
    _ ≤ (∑ u ∈ S, P * D * Real.log x ^ (-(A + 1)) * (1 / (u : ℝ))) +
        ∑ u ∈ T, 2 * D * (1 / (u : ℝ)) :=
      add_le_add (sum_le_sum hsmall) (sum_le_sum hlarge)
    _ = P * D * Real.log x ^ (-(A + 1)) * (∑ u ∈ S, (1 / (u : ℝ))) +
        2 * D * (∑ u ∈ T, (1 / (u : ℝ))) := by rw [mul_sum, mul_sum]
    _ ≤ P * D * Real.log x ^ (-(A + 1)) * (2 * Real.log x) +
        2 * D * (Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hSharm (by positivity))
        (mul_le_mul_of_nonneg_left hTrankin (by positivity))
    _ = 2 * P * D * Real.log x ^ (-A) +
        D * (2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) := by
      calc
        _ = 2 * P * D * (Real.log x ^ (-(A + 1)) * Real.log x) +
            D * (2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) := by ring
        _ = _ := by rw [hlogcancel]
    _ ≤ 2 * P * D * Real.log x ^ (-A) + D * Real.log x ^ (-A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec hD.le)
    _ = (2 * P + 1) * D * Real.log x ^ (-A) := by ring

end MellinWork721
end


-- 原模块 MellinFactor721
section
namespace MellinWork721
open Finset ArithmeticFunction
attribute [local instance] Classical.propDecidable

noncomputable def primeCut (P : ℕ → Prop) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if n = 0 then 0 else if ∀ p ∈ n.primeFactors, P p then 1 else 0, by simp⟩

theorem primeCut_apply (P : ℕ → Prop) (n : ℕ) (hn : n ≠ 0) :
    primeCut P n = if ∀ p ∈ n.primeFactors, P p then 1 else 0 := by
  classical
  simp [primeCut, hn]

theorem primeCut_one (P : ℕ → Prop) : primeCut P 1 = 1 := by
  classical
  rw [primeCut_apply P 1 one_ne_zero]
  simp

theorem primeCut_mult (P : ℕ → Prop) : (primeCut P).IsMultiplicative := by
  classical
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨primeCut_one P, ?_⟩
  intro m n hm hn _
  simp only [primeCut_apply P _ (mul_ne_zero hm hn), primeCut_apply P m hm,
    primeCut_apply P n hn, Nat.primeFactors_mul hm hn, forall_mem_union]
  split_ifs <;> simp_all

theorem primeCut_prime_pow (P : ℕ → Prop) (p k : ℕ) (hp : p.Prime) :
    primeCut P (p ^ (k + 1)) = if P p then 1 else 0 := by
  classical
  rw [primeCut_apply P _ (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow_succ,
    hp.primeFactors]
  simp

theorem mu_primeCut_prime_pow (P : ℕ → Prop) (p k : ℕ) (hp : p.Prime) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * primeCut P) (p ^ (k + 1)) =
      primeCut P (p ^ (k + 1)) - primeCut P (p ^ k) := by
  classical
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a * primeCut P b),
    Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ', sum_range_succ']
  have htail : ∑ i ∈ range k,
      ((ArithmeticFunction.moebius (p ^ (i + 1 + 1)) : ℤ) : ℝ) *
        primeCut P (p ^ (k + 1) / p ^ (i + 1 + 1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i + 1 + 1 ≠ 0)]
    simp
  simp only [Nat.zero_add, pow_zero, ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, one_mul, Nat.div_one, pow_one, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_neg, neg_mul, Int.cast_one]
  rw [htail]
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_left _ hp.pos]
  rw [hdiv]
  ring

theorem factor : ArcsMSPlan.Factor := by
  classical
  intro Z n
  let rough := primeCut (fun p => Z < (p : ℝ))
  let smooth := primeCut (fun p => (p : ℝ) ≤ Z)
  let μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  have hmul : ArithmeticFunction.pmul μ rough = μ * smooth := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (primeCut_mult _)) _
      (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (primeCut_mult _))).mpr
    intro p k hp
    cases k with
    | zero => simp [ArithmeticFunction.pmul_apply, primeCut_one, rough, smooth, μ]
    | succ k =>
      rw [mu_primeCut_prime_pow _ _ _ hp]
      simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply]
      change ((ArithmeticFunction.moebius (p ^ (k + 1)) : ℤ) : ℝ) *
        primeCut (fun p => Z < (p : ℝ)) (p ^ (k + 1)) =
        primeCut (fun p => (p : ℝ) ≤ Z) (p ^ (k + 1)) -
          primeCut (fun p => (p : ℝ) ≤ Z) (p ^ k)
      rw [primeCut_prime_pow _ _ _ hp, primeCut_prime_pow _ _ _ hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k + 1 ≠ 0)]
      cases k with
      | zero =>
        simp only [zero_add, pow_zero, primeCut_one, ite_true]
        by_cases hZ : (p : ℝ) ≤ Z
        · simp [hZ, not_lt.mpr hZ]
        · simp [hZ, lt_of_not_ge hZ]
      | succ k =>
        rw [primeCut_prime_pow _ _ _ hp]
        have hk : k + 1 + 1 ≠ 1 := by omega
        simp [hk]
  by_cases hn : n = 0
  · subst n
    simp
  have hrough : rough n = ArcsMS.RZ Z n := by
    simp [rough, primeCut_apply _ _ hn, ArcsMS.RZ]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hmul
  rw [ArithmeticFunction.pmul_apply, hrough, mul_comm μ smooth,
    ArithmeticFunction.mul_apply] at h
  change ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ArcsMS.RZ Z n = _ at h
  rw [h]
  apply sum_congr rfl
  intro ak hak
  have ha0 : ak.1 ≠ 0 := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hak).1
    intro heq
    rw [heq, zero_mul] at hprod
    exact hn hprod.symm
  simp [smooth, μ, primeCut_apply _ _ ha0]

end MellinWork721
end


-- 原模块 MellinHarm721
section
namespace MellinWork721
open Finset

theorem smoothHarm : ArcsMSPlan.SmoothHarm := by
  intro Z x D hx hD
  have hxpos : 0 < x := by linarith
  have hxnonneg : 0 ≤ x := hxpos.le
  have hlog1 : 1 ≤ Real.log x := by
    have hxe : Real.exp 1 ≤ x := (Real.exp_one_lt_three.le).trans hx
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hDx : D ≤ x ^ 2 := hD.trans (by nlinarith)
  have hsqrt : Real.sqrt D ≤ x := by
    calc
      Real.sqrt D ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hDx
      _ = x := Real.sqrt_sq hxnonneg
  let n : ℕ := ⌊Real.sqrt D⌋₊
  have hnx : (n : ℝ) ≤ x := (Nat.floor_le (Real.sqrt_nonneg D)).trans hsqrt
  have hsub : ∑ a ∈ (Icc 1 n).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z),
      (1 / (a : ℝ)) ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro a _ _
    positivity
  have heq : (∑ a ∈ Icc 1 n, (1 / (a : ℝ))) = (harmonic n : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  by_cases hn : n = 0
  · simpa [n, hn] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ Real.log x))
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) := hsub
      _ = (harmonic n : ℝ) := heq
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
      _ ≤ 1 + Real.log x := add_le_add le_rfl (Real.log_le_log hnpos hnx)
      _ ≤ 2 * Real.log x := by linarith

end MellinWork721
end


-- 原模块 MellinAbel721
section
namespace MellinWork721
open Finset Complex

/-- Finite Abel bound. The prefix assumption includes the full sum. -/
theorem norm_sum_smul_le (w : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (hprefix : ∀ k ≤ n, ‖∑ i ∈ range k, c i‖ ≤ M) :
    ‖∑ i ∈ range n, w i • c i‖ ≤ 2 * M * w (n - 1) := by
  cases n with
  | zero => simpa using mul_nonneg (mul_nonneg (by norm_num) hM) (hw 0)
  | succ n =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hstep : ∀ i, 0 ≤ w (i + 1) - w i :=
      fun i => sub_nonneg.mpr (hmono (Nat.le_succ i))
    calc
      ‖w n • (∑ i ∈ range (n + 1), c i) -
          ∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), c j‖
        ≤ ‖w n • (∑ i ∈ range (n + 1), c i)‖ +
            ∑ i ∈ range n, ‖(w (i + 1) - w i) • ∑ j ∈ range (i + 1), c j‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ w n * M + ∑ i ∈ range n, (w (i + 1) - w i) * M := by
          apply add_le_add
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
            exact mul_le_mul_of_nonneg_left (hprefix (n + 1) le_rfl) (hw n)
          · apply sum_le_sum
            intro i hi
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hstep i)]
            exact mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
              have := mem_range.mp hi
              omega)) (hstep i)
      _ = w n * M + (w n - w 0) * M := by
          rw [← sum_mul, sum_range_sub]
      _ ≤ 2 * M * w n := by nlinarith [mul_nonneg (hw 0) hM]

/-- Abel bound on any natural interval, including an empty one. -/
theorem norm_sum_Icc_smul_le (w : ℕ → ℝ) (c : ℕ → ℂ) (m n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (hprefix : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Icc m k, c i‖ ≤ M) :
    ‖∑ i ∈ Icc m n, w i • c i‖ ≤ 2 * M * w n := by
  by_cases hmn : m ≤ n
  · have hset : ∀ k, Icc m k = Ico m (k + 1) := by
      intro k
      ext i
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hset n, sum_Ico_eq_sum_range]
    have hp : ∀ k ≤ n + 1 - m, ‖∑ i ∈ range k, c (m + i)‖ ≤ M := by
      intro k hk
      cases k with
      | zero => simpa using hM
      | succ k =>
        have hk' : m + k ≤ n := by omega
        have heq : ∑ i ∈ range (k + 1), c (m + i) = ∑ i ∈ Icc m (m + k), c i := by
          rw [hset, sum_Ico_eq_sum_range]
          have hlen : m + k + 1 - m = k + 1 := by omega
          rw [hlen]
        rw [heq]
        exact hprefix (m + k) (by omega) hk'
    have h := norm_sum_smul_le (fun i => w (m + i)) (fun i => c (m + i))
      (n + 1 - m) M hM (fun i => hw (m + i))
      (fun i j hij => hmono (Nat.add_le_add_left hij m)) hp
    have hind : m + (n + 1 - m - 1) = n := by omega
    simpa only [hind] using h
  · rw [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hmn), sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (hw n)

/-- Removing a square-root weight needs no derivative of the twist. -/
theorem norm_sum_Icc_sqrt_mul_le (c : ℕ → ℂ) (m n : ℕ) (M H : ℝ)
    (hM : 0 ≤ M) (hn : (n : ℝ) ≤ 2 * H)
    (hprefix : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Icc m k, c i‖ ≤ M) :
    ‖∑ i ∈ Icc m n, (Real.sqrt i : ℂ) * c i‖ ≤ 2 * M * Real.sqrt (2 * H) := by
  have heq : ∑ i ∈ Icc m n, (Real.sqrt i : ℂ) * c i =
      ∑ i ∈ Icc m n, Real.sqrt i • c i := by simp only [Complex.real_smul]
  rw [heq]
  exact (norm_sum_Icc_smul_le (fun i => Real.sqrt i) c m n M hM
    (fun i => Real.sqrt_nonneg i)
    (fun i j hij => Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) hprefix).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
        (mul_nonneg (by norm_num) hM))

end MellinWork721
end


-- 原模块 MellinUnweight721
section
namespace MellinWork721
open Finset Complex

theorem sqrt_mul_mstt_term (l : ℕ) (hl : 0 < l) (z : ℂ) (t : ℝ) :
    (Real.sqrt l : ℂ) * (z / (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) =
      z * (l : ℂ) ^ ((t : ℂ) * I) := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hs : (Real.sqrt l : ℂ) = (l : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg l)]
    push_cast
    rfl
  rw [hs]
  simp only [div_eq_mul_inv]
  rw [← Complex.cpow_neg]
  calc
    (l : ℂ) ^ (1 / 2 : ℂ) *
        (z * (l : ℂ) ^ (-((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I))) =
        z * ((l : ℂ) ^ (1 / 2 : ℂ) *
          (l : ℂ) ^ (-((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I))) := by ring
    _ = z * (l : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ hl0]
      congr 2
      push_cast
      ring

/-- The elementary unweighted consequence of Mstt, with the same scale X.
The constant is nonnegative and uniform in character, twist and interval. -/
theorem mstt_unweighted_at_scale (hmstt : ArcsMS.MsttBody)
    (α E : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hE : 0 < E) :
    ∃ K X0 : ℝ, 0 ≤ K ∧ 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ E →
      ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
        ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
            (l : ℂ) ^ ((t : ℂ) * I)‖ ≤ K * X ^ α * Real.log X ^ (-E) := by
  obtain ⟨K, X0, h⟩ := hmstt α E hα hα1 hE
  refine ⟨2 * Real.sqrt 2 * max K 0, max X0 1, by positivity, le_max_right _ _, ?_⟩
  intro X hX q χ hq hqE t ht a b ha hb
  have hX1 : 1 ≤ X := (le_max_right X0 1).trans hX
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX1
  have hH : 0 < X ^ α := Real.rpow_pos_of_pos hX0 α
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  let M := max K 0 * X ^ (α / 2) * Real.log X ^ (-E)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : (⌊b⌋₊ : ℝ) ≤ 2 * X ^ α := by
    by_cases hb0 : 0 ≤ b
    · exact (Nat.floor_le hb0).trans hb
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb0)]
      simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hH).le
  let c : ℕ → ℂ := fun l => ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
    (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)
  have hp : ∀ k, ⌈a⌉₊ ≤ k → k ≤ ⌊b⌋₊ → ‖∑ l ∈ Icc ⌈a⌉₊ k, c l‖ ≤ M := by
    intro k hmk hkn
    have hkbound : (k : ℝ) ≤ 2 * X ^ α := (Nat.cast_le.mpr hkn).trans hn
    have h' := h X ((le_max_left X0 1).trans hX) q χ hq hqE (-t)
      (by simpa only [abs_neg] using ht) a (k : ℝ) ha hkbound
    simp only [Nat.floor_natCast] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (Real.rpow_nonneg hX0.le _)) (Real.rpow_nonneg hlog _))
  have habel := norm_sum_Icc_sqrt_mul_le c ⌈a⌉₊ ⌊b⌋₊ M (X ^ α) hM hn hp
  have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, (Real.sqrt l : ℂ) * c l) =
      ∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
        (l : ℂ) ^ ((t : ℂ) * I) := by
    apply sum_congr rfl
    intro l hl
    apply sqrt_mul_mstt_term
    exact lt_of_lt_of_le ((Nat.ceil_pos.mpr (hH.trans_le ha))) (mem_Icc.mp hl).1
  rw [heq] at habel
  have hhalf : X ^ (α / 2) = Real.sqrt (X ^ α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hs : Real.sqrt (2 * X ^ α) = Real.sqrt 2 * Real.sqrt (X ^ α) :=
    Real.sqrt_mul (by norm_num) _
  calc
    _ ≤ 2 * M * Real.sqrt (2 * X ^ α) := habel
    _ = (2 * Real.sqrt 2 * max K 0) * X ^ α * Real.log X ^ (-E) := by
      dsimp [M]
      rw [hhalf, hs]
      calc
        _ = (2 * Real.sqrt 2 * max K 0) * (Real.sqrt (X ^ α)) ^ 2 *
            Real.log X ^ (-E) := by ring
        _ = _ := by rw [Real.sq_sqrt hH.le]

end MellinWork721
end


-- 原模块 MellinPartSum721
section
namespace MellinWork721
open Finset Complex

theorem partSum : ArcsMSPlan.PartSum := by
  intro hscale δ B C A hδ hB hC hA
  obtain ⟨K, x0, h⟩ := hscale δ B C A hδ hB hC hA
  refine ⟨2 * Real.sqrt 2 * max K 0, max x0 2, ?_⟩
  intro x hx H hHlo hHhi q χ hq hqB t ht a b ha hb
  have hx2 : 2 ≤ x := (le_max_right x0 2).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hH : 0 < H := (Real.rpow_pos_of_pos hxpos (δ / 2)).trans_le hHlo
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let M := max K 0 * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : (⌊b⌋₊ : ℝ) ≤ 2 * H := by
    by_cases hb0 : 0 ≤ b
    · exact (Nat.floor_le hb0).trans hb
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb0)]
      simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hH).le
  let c : ℕ → ℂ := fun l => ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
    (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)
  have hp : ∀ k, ⌈a⌉₊ ≤ k → k ≤ ⌊b⌋₊ → ‖∑ l ∈ Icc ⌈a⌉₊ k, c l‖ ≤ M := by
    intro k hmk hkn
    have hkbound : (k : ℝ) ≤ 2 * H := (Nat.cast_le.mpr hkn).trans hn
    have h' := h x ((le_max_left x0 2).trans hx) H hHlo hHhi q χ hq hqB t ht a
      (k : ℝ) ha hkbound
    simp only [Nat.floor_natCast] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (Real.rpow_nonneg hH.le _)) (Real.rpow_nonneg hlog _))
  have habel := norm_sum_Icc_sqrt_mul_le c ⌈a⌉₊ ⌊b⌋₊ M H hM hn hp
  have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, (Real.sqrt l : ℂ) * c l) =
      ∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
        (l : ℂ) ^ ((t : ℂ) * I) := by
    apply sum_congr rfl
    intro l hl
    apply sqrt_mul_mstt_term
    exact lt_of_lt_of_le (Nat.ceil_pos.mpr (hH.trans_le ha)) (mem_Icc.mp hl).1
  rw [heq] at habel
  calc
    _ ≤ 2 * M * Real.sqrt (2 * H) := habel
    _ = (2 * Real.sqrt 2 * max K 0) * H * Real.log x ^ (-A) := by
      dsimp [M]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (2 * Real.sqrt 2 * max K 0) * (Real.sqrt H) ^ 2 * Real.log x ^ (-A) := by ring
        _ = _ := by rw [Real.sq_sqrt hH.le]

end MellinWork721
end


-- 原模块 MellinPlan721
section
namespace MellinWork721

theorem plan_of
    (hScale : ArcsMSPlan.Scale)
    (hPartSum : ArcsMSPlan.PartSum)
    (hSmoothHarm : ArcsMSPlan.SmoothHarm)
    (hFactor : ArcsMSPlan.Factor)
    (hRankin : ArcsMSPlan.Rankin)
    (hAssembly : ArcsMSPlan.Assembly) : ArcsMSPlan.MellinPlan :=
  ⟨hScale, hPartSum, hSmoothHarm, hFactor, hRankin, hAssembly⟩

end MellinWork721
end


-- 原模块 MellinPrimeLog721
section
/-! Adapted from the lower half of Mertens n17 (Price380,
Legendre380), as authorized by the lead's unit continuation note.
Fresh names and namespace; no old frozen object is redefined. -/

namespace MellinWork721
open Finset

lemma factorial_exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith

lemma factorial_log_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp

theorem prime_log_sum_nat_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤ Real.log n + Real.log 4 := by
  have hlow : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) -
      Chebyshev.theta n ≤ Real.log (n.factorial : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, factorial_log_primes, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have h := mul_le_mul_of_nonneg_right (factorial_exponent_lower n p hp') hlog
    convert h using 1 <;> ring
  have hfac : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hupper : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left hupper hpos

theorem prime_log_sum_exp_le (lam : ℝ) (hlam : 1 ≤ lam) :
    (∑ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊, Real.log (p : ℝ) / p) ≤ 4 * lam := by
  have hexp : 1 ≤ Real.exp lam := Real.one_le_exp_iff.mpr (by linarith)
  have hn : 1 ≤ ⌊Real.exp lam⌋₊ := Nat.le_floor (by simpa using hexp)
  have hnpos : (0 : ℝ) < ⌊Real.exp lam⌋₊ := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (⌊Real.exp lam⌋₊ : ℝ) ≤ lam := by
    simpa only [Real.log_exp] using Real.log_le_log hnpos (Nat.floor_le (Real.exp_pos lam).le)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  exact (prime_log_sum_nat_le _ hn).trans (by linarith)

end MellinWork721
end


-- 原模块 MellinFactorCompare721
section
namespace MellinWork721

lemma exp_one_sixteenth_le : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
  have h := Real.add_one_le_exp (-1 / 16 : ℝ)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 16 : ℝ)).le
  rw [← Real.exp_add] at h'
  norm_num at h'
  linarith

theorem euler_factor_compare (lam : ℝ) (hlam : 1 ≤ lam) (p : ℕ) (hp : p.Prime)
    (hpl : Real.log (p : ℝ) ≤ lam) :
    (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹ ≤
      (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ *
        Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p)) := by
  let alpha : ℝ := 1 / (16 * lam)
  let beta : ℝ := 1 / lam
  let a : ℝ := (p : ℝ) ^ (-1 + alpha)
  let b : ℝ := (p : ℝ) ^ (-1 - beta)
  let d : ℝ := (alpha + beta) * Real.log (p : ℝ)
  have hlampos : 0 < lam := by linarith
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpa : (p : ℝ) ^ alpha ≤ 16 / 15 := by
    rw [Real.rpow_def_of_pos hpR]
    apply le_trans _ exp_one_sixteenth_le
    apply Real.exp_le_exp.mpr
    calc
      Real.log (p : ℝ) * alpha ≤ lam * alpha := mul_le_mul_of_nonneg_right hpl halpha.le
      _ = 1 / 16 := by dsimp [alpha]; field_simp
  have haid : a = (p : ℝ) ^ alpha / p := by
    dsimp [a]
    rw [show -1 + alpha = alpha - 1 by ring, Real.rpow_sub hpR, Real.rpow_one]
  have ha : a ≤ (16 / 15 : ℝ) / p := by
    rw [haid]
    exact div_le_div_of_nonneg_right hpa hpR.le
  have ha8 : a ≤ 8 / 15 := ha.trans ((div_le_iff₀ hpR).mpr (by nlinarith))
  have ha0 : 0 ≤ a := Real.rpow_nonneg hpR.le _
  have hba : b ≤ a := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hda : 0 < 1 - a := by linarith
  have hdb : 0 < 1 - b := by linarith
  have hbid : b = a * Real.exp (-d) := by
    dsimp [b, a, d]
    rw [Real.rpow_def_of_pos hpR, Real.rpow_def_of_pos hpR, ← Real.exp_add]
    congr 1
    ring
  have hab : a - b ≤ a * d := by
    have h := Real.add_one_le_exp (-d)
    have h' := mul_le_mul_of_nonneg_left h ha0
    rw [← hbid] at h'
    nlinarith
  have hv : (a - b) / (1 - a) ≤ (16 / 7 : ℝ) * d / p := by
    apply (div_le_iff₀ hda).mpr
    calc
      a - b ≤ a * d := hab
      _ ≤ ((16 / 15 : ℝ) / p) * d := mul_le_mul_of_nonneg_right ha hd
      _ = ((16 / 7 : ℝ) * d / p) * (7 / 15) := by ring
      _ ≤ ((16 / 7 : ℝ) * d / p) * (1 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hv' : (a - b) / (1 - a) ≤ (17 / (7 * lam)) * (Real.log (p : ℝ) / p) := by
    convert hv using 1
    dsimp [d, alpha, beta]
    field_simp
    ring
  have hratio : (1 - b) / (1 - a) ≤
      Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p)) := by
    calc
      _ = (a - b) / (1 - a) + 1 := by field_simp; ring
      _ ≤ Real.exp ((a - b) / (1 - a)) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr hv'
  change (1 - a)⁻¹ ≤ (1 - b)⁻¹ * _
  calc
    _ = (1 - b)⁻¹ * ((1 - b) / (1 - a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hdb.le)

end MellinWork721
end


-- 原模块 MellinRankinReduction721
section
namespace MellinWork721
open Finset

/-- Precise reduction of the remaining Rankin statement to a finite smooth moment bound.
The moment estimate is an explicit hypothesis here, and is NOT claimed to be proved. -/
theorem rankin_of_smooth_moment (M : ℝ)
    (hmoment : ∀ (lam : ℝ), 1 ≤ lam → ∀ N : ℕ,
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam),
        (n : ℝ) ^ (-1 + 1 / (16 * lam)) ≤ M * lam) : ArcsMSPlan.Rankin := by
  classical
  have hM1 : 1 ≤ M := by
    have h := hmoment 1 le_rfl 1
    have hP : ∀ p ∈ (1 : ℕ).primeFactors, (p : ℝ) ≤ Real.exp 1 := by simp
    rw [Icc_self, filter_singleton, ite_eq_left hP, sum_singleton] at h
    simpa using h
  have hM : 0 ≤ M := zero_le_one.trans hM1
  intro κ δ hκ hκ1 hδ
  refine ⟨M, δ / 32, Real.exp 1, by positivity, ?_⟩
  intro x hx D hD N
  let L := Real.log x
  let lam := L ^ (1 - κ)
  let α := 1 / (16 * lam)
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL1 : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL : 0 < L := by linarith
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hL1 (by linarith)
  have hlam : 0 < lam := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hDpos : 0 < D := (Real.rpow_pos_of_pos hxpos δ).trans_le hD
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hlamL : lam ≤ L := by
    calc
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one L
  have hprod : lam * L ^ κ = L := by
    dsimp [lam]
    rw [← Real.rpow_add hL]
    have heq : (1 - κ) + κ = 1 := by ring
    rw [heq, Real.rpow_one]
  have hratio : L / lam = L ^ κ := (div_eq_iff hlam.ne').mpr (by nlinarith [hprod])
  have hlogD : δ * L ≤ Real.log D := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos δ) hD
    simpa only [Real.log_rpow hxpos] using h
  have hlogT : δ * L / 2 ≤ Real.log (Real.sqrt D) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hDpos]
    linarith
  have hTbound : (Real.sqrt D) ^ (-α) ≤ Real.exp (-(δ / 32 * L ^ κ)) := by
    rw [Real.rpow_def_of_pos hsqrt]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (δ * L / 2) * (-α) := mul_le_mul_of_nonpos_right hlogT (by linarith)
      _ = -(δ / 32 * (L / lam)) := by dsimp [α]; field_simp; ring
      _ = _ := by rw [hratio]
  let S : Finset ℕ := (Icc 1 N).filter (fun n : ℕ =>
    Real.sqrt D < (n : ℝ) ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam)
  let T : Finset ℕ := (Icc 1 N).filter (fun n : ℕ =>
    ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam)
  have hsub : S ⊆ T := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
  have hterm : ∀ n ∈ S, 1 / (n : ℝ) ≤ (Real.sqrt D) ^ (-α) * (n : ℝ) ^ (-1 + α) := by
    intro n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
    have hTn : Real.sqrt D ≤ (n : ℝ) := (mem_filter.mp hn).2.1.le
    have hneg : (n : ℝ) ^ (-α) ≤ (Real.sqrt D) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hsqrt hTn (by linarith)
    calc
      _ = (n : ℝ) ^ (-α) * (n : ℝ) ^ (-1 + α) := by
        rw [← Real.rpow_add hnp]
        have heq : -α + (-1 + α) = (-1 : ℝ) := by ring
        rw [heq, Real.rpow_neg_one]
        exact one_div _
      _ ≤ _ := mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hnp.le _)
  calc
    _ ≤ ∑ n ∈ S, (Real.sqrt D) ^ (-α) * (n : ℝ) ^ (-1 + α) := sum_le_sum hterm
    _ = (Real.sqrt D) ^ (-α) * (∑ n ∈ S, (n : ℝ) ^ (-1 + α)) := (mul_sum ..).symm
    _ ≤ (Real.sqrt D) ^ (-α) * (∑ n ∈ T, (n : ℝ) ^ (-1 + α)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (Real.rpow_nonneg hsqrt.le _)
    _ ≤ Real.exp (-(δ / 32 * L ^ κ)) * (M * lam) :=
      mul_le_mul hTbound (hmoment lam hlam1 N)
        (sum_nonneg (by intros; positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp (-(δ / 32 * L ^ κ)) * (M * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlamL hM) (Real.exp_pos _).le
    _ = M * Real.log x * Real.exp (-(δ / 32 * Real.log x ^ κ)) := by dsimp [L]; ring

end MellinWork721
end


-- 原模块 MellinEuler721
section
namespace MellinWork721
open Finset

/-- Finite smooth moments are bounded by the corresponding finite Euler product.
No global summability at the negative exponent is assumed. -/
theorem smooth_moment_le_product (Y s : ℝ) (hs : s < 0) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y), (n : ℝ) ^ s) ≤
      ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ s)⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by
        intro m n
        exact (by rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]) }
  let P : Finset ℕ := Nat.primesLE ⌊Y⌋₊
  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hs
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := by
    exact hasSum_subtype_iff_indicator.mp H
  let U : Finset ℕ := (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y)
  have hU : ∀ n ∈ U, n ∈ Nat.factoredNumbers P := by
    intro n hn
    obtain ⟨hnbase, hnsmooth⟩ := mem_filter.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (Nat.ne_of_gt (mem_Icc.mp hnbase).1)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hnsmooth p hp), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ n ∈ U, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n := by
      apply sum_congr rfl
      intro n hn
      rw [Set.indicator_of_mem (hU n hn)]
    _ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹ := by
      apply sum_le_hasSum U _ Hnat
      intro n hn
      by_cases hnP : n ∈ Nat.factoredNumbers P
      · rw [Set.indicator_of_mem hnP]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) s
      · rw [Set.indicator_of_notMem hnP]

/-- The exact remaining analytic inequality sufficient to close the frozen Rankin node.
The finite product bound is an explicit unproved premise of this helper. -/
theorem rankin_of_euler_bound (M : ℝ)
    (hEuler : ∀ lam : ℝ, 1 ≤ lam →
      (∏ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊,
        (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹) ≤ M * lam) : ArcsMSPlan.Rankin := by
  apply rankin_of_smooth_moment M
  intro lam hlam N
  have hden : 0 < 16 * lam := by linarith
  have hfrac : 1 / (16 * lam) < 1 := (div_lt_one hden).mpr (by linarith)
  exact (smooth_moment_le_product (Real.exp lam) (-1 + 1 / (16 * lam))
    (by linarith) N).trans (hEuler lam hlam)

end MellinWork721
end


-- 原模块 MellinRegularEuler721
section
namespace MellinWork721
open Finset

theorem tsum_negative_rpow_le (beta : ℝ) (hbeta : 0 < beta) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - beta)) ≤ 1 + 1 / beta := by
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  have hanti : AntitoneOn (fun r : ℝ => r ^ s) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by linarith)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun r : ℝ => r ^ s) 1
    (by simpa only [Nat.cast_one] using hanti)
    (by simpa only [Nat.cast_one] using
      integrableOn_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1))
    (by intro t ht; apply Real.rpow_nonneg; have := Set.mem_Ioi.mp ht; norm_num at this; linarith)
  simp only [Nat.cast_one] at ht
  rw [integral_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1)] at ht
  have hval : -(1 : ℝ) ^ (s + 1) / (s + 1) = 1 / beta := by
    rw [Real.one_rpow]
    have heq : s + 1 = -beta := by dsimp [s]; ring
    rw [heq]
    simp
  rw [hval] at ht
  have hfull := Real.summable_nat_rpow.mpr hs
  have hsplit := hfull.sum_add_tsum_nat_add 2
  calc
    _ = 1 + ∑' n : ℕ, (n + 2 : ℝ) ^ s := by
      rw [← hsplit]
      norm_num [sum_range_succ, Real.zero_rpow (by linarith : s ≠ 0), Nat.cast_add]
    _ ≤ 1 + 1 / beta := add_le_add le_rfl (by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using ht)

theorem regular_euler_product_le (Y beta : ℝ) (hbeta : 0 < beta) :
    (∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ (-1 - beta))⁻¹) ≤ 1 + 1 / beta := by
  classical
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intro m n; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  let P := Nat.primesLE ⌊Y⌋₊
  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := hasSum_subtype_iff_indicator.mp H
  have hcomp : ∀ n : ℕ, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n ≤ (n : ℝ) ^ s := by
    intro n
    by_cases hn : n ∈ Nat.factoredNumbers P
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) s
  calc
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s :=
      hasSum_le hcomp Hnat (Real.summable_nat_rpow.mpr hs).hasSum
    _ ≤ 1 + 1 / beta := tsum_negative_rpow_le beta hbeta

end MellinWork721
end


-- 原模块 MellinRankin721
section
namespace MellinWork721
open Finset

theorem shifted_euler_product_bound (lam : ℝ) (hlam : 1 ≤ lam) :
    (∏ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊,
      (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹) ≤
      (2 * Real.exp (68 / 7 : ℝ)) * lam := by
  classical
  have hlampos : 0 < lam := by linarith
  have hbeta : 0 < 1 / lam := by positivity
  let P := Nat.primesLE ⌊Real.exp lam⌋₊
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hplog : ∀ p ∈ P, Real.log (p : ℝ) ≤ lam := by
    intro p hp
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (hprime p hp).pos
    have hpexp : (p : ℝ) ≤ Real.exp lam :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (Real.exp_pos lam).le)
    simpa only [Real.log_exp] using Real.log_le_log hpR hpexp
  have hpowneg : -1 + 1 / (16 * lam) < 0 := by
    have h : 1 / (16 * lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hfirst : ∀ p ∈ P, 0 ≤ (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹ := by
    intro p hp
    apply inv_nonneg.mpr
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < p by exact_mod_cast (hprime p hp).one_lt) hpowneg
    linarith
  have hregular : 0 ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ := by
    apply prod_nonneg
    intro p hp
    apply inv_nonneg.mpr
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < p by exact_mod_cast (hprime p hp).one_lt)
      (show -1 - 1 / lam < 0 by linarith)
    linarith
  have hsum : (17 / (7 * lam)) * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ 68 / 7 := by
    have h := mul_le_mul_of_nonneg_left (prime_log_sum_exp_le lam hlam)
      (by positivity : 0 ≤ 17 / (7 * lam))
    have heq : (17 / (7 * lam)) * (4 * lam) = (68 / 7 : ℝ) := by field_simp; norm_num
    exact h.trans_eq heq
  have hreg1 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) ≤ 1 + lam := by
    simpa only [one_div_one_div] using regular_euler_product_le (Real.exp lam) (1 / lam) hbeta
  have hreg2 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) ≤ 2 * lam :=
    hreg1.trans (by linarith)
  calc
    _ ≤ ∏ p ∈ P, ((1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ *
        Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p))) := by
      apply prod_le_prod₀ hfirst
      intro p hp
      exact euler_factor_compare lam hlam p (hprime p hp) (hplog p hp)
    _ = (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) *
        Real.exp ((17 / (7 * lam)) * (∑ p ∈ P, Real.log (p : ℝ) / p)) := by
      rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
    _ ≤ (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) * Real.exp (68 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hregular
    _ ≤ (2 * lam) * Real.exp (68 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_right hreg2 (Real.exp_pos _).le
    _ = _ := by ring

theorem rankin : ArcsMSPlan.Rankin :=
  rankin_of_euler_bound (2 * Real.exp (68 / 7 : ℝ)) shifted_euler_product_bound

end MellinWork721
end


-- 原模块 MellinRoot721
section
namespace MellinWork721

theorem mellin_of
    (hscale : ArcsMSPlan.Scale)
    (hpart : ArcsMSPlan.PartSum)
    (hharm : ArcsMSPlan.SmoothHarm)
    (hfactor : ArcsMSPlan.Factor)
    (hrankin : ArcsMSPlan.Rankin)
    (hassembly : ArcsMSPlan.Assembly) : ArcsMS.Mellin := by
  intro hmstt
  exact hassembly (hpart (hscale hmstt)) hharm hfactor hrankin

end MellinWork721
end


-- 原模块 MellinScale721
section
namespace MellinWork721
open Finset Complex

theorem scale : ArcsMSPlan.Scale := by
  intro hmstt δ B C A hδ hB hC hA
  let R : ℝ := 1 + 2 * (C + 1) / δ
  have hfrac : 0 < 2 * (C + 1) / δ := div_pos (by linarith) hδ
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR : 0 < R := by linarith
  have hα : 0 < 1 / R := one_div_pos.mpr hR
  have hα1 : 1 / R ≤ 1 := (div_le_one hR).mpr hR1
  have hRE : C + 1 ≤ (δ / 2) * R := by
    dsimp [R]
    field_simp
    nlinarith
  let E : ℝ := max A B
  have hE : 0 < E := hA.trans_le (le_max_left _ _)
  obtain ⟨K, X0, h⟩ := hmstt (1 / R) E hα hα1 hE
  refine ⟨max K 0, max X0 (Real.exp 1), ?_⟩
  intro x hx H hHlo hHhi q χ hq hqB t ht a b ha hb
  have hxe : Real.exp 1 ≤ x := (le_max_right X0 (Real.exp 1)).trans hx
  have hx1 : 1 ≤ x := (by linarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ Real.exp 1).trans hxe
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hH : 0 < H := (Real.rpow_pos_of_pos hx0 (δ / 2)).trans_le hHlo
  have hXR : x ^ (C + 1) ≤ H ^ R := by
    calc
      _ ≤ x ^ ((δ / 2) * R) := Real.rpow_le_rpow_of_exponent_le hx1 hRE
      _ = (x ^ (δ / 2)) ^ R := Real.rpow_mul hx0.le _ _
      _ ≤ H ^ R := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hHlo hR.le
  have hxX : x ≤ H ^ R := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (C + 1) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ H ^ R := hXR
  have hX0 : X0 ≤ H ^ R := ((le_max_left X0 (Real.exp 1)).trans hx).trans hxX
  have hlogX : Real.log x ≤ Real.log (H ^ R) := Real.log_le_log hx0 hxX
  have hqE : (q : ℝ) ≤ Real.log (H ^ R) ^ E := by
    calc
      _ ≤ Real.log x ^ B := hqB
      _ ≤ Real.log x ^ E := Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
      _ ≤ Real.log (H ^ R) ^ E :=
        Real.rpow_le_rpow (by linarith) hlogX hE.le
  have htX : |-t| ≤ H ^ R := by
    rw [abs_neg]
    exact ht.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hXR)
  have hscale : (H ^ R) ^ (1 / R) = H := by
    rw [← Real.rpow_mul hH.le]
    have heq : R * (1 / R) = 1 := by field_simp
    rw [heq, Real.rpow_one]
  have hhalf : (H ^ R) ^ ((1 / R) / 2) = H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hH.le]
    congr 1
    field_simp
  have hsave : Real.log (H ^ R) ^ (-E) ≤ Real.log x ^ (-A) := by
    calc
      _ ≤ Real.log x ^ (-E) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogX (by linarith)
      _ ≤ Real.log x ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (le_max_left _ _))
  have h' := h (H ^ R) hX0 q χ hq hqE (-t) htX a b
    (by simpa only [hscale] using ha) (by simpa only [hscale] using hb)
  rw [hhalf] at h'
  calc
    _ ≤ K * H ^ (1 / 2 : ℝ) * Real.log (H ^ R) ^ (-E) := h'
    _ ≤ max K 0 * H ^ (1 / 2 : ℝ) * Real.log (H ^ R) ^ (-E) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hH.le _))
        (Real.rpow_nonneg (by linarith) _)
    _ ≤ max K 0 * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hsave (by positivity)

end MellinWork721
end


-- 原模块 MsttAssembly750
section
namespace MsttAssembly750
open ArcsMS ArcsMSCore ArcsMSChain Complex
/-- Frozen `InvL` (n26) gives the package `InvLAt` with the same `δ`. -/
theorem invL_unpack (hI : ArcsMSPlan.InvL) (hK : KhaleZF) (hF : FordHurwitz) (A : ℝ) (hA : 0 < A) :
    ∃ C1 C X0 : ℝ, InvLAt A C1 C X0 := by
  obtain ⟨C1, C, X0, H⟩ := hI hK hF A hA
  refine ⟨C1, C, X0, ?_⟩
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  exact H X hX q χ hq (dlt q X) rfl σ τ h1 h2 h3

/-- Sign normalization: `C1 ≥ 0`, `C ≥ 1`, `X ≥ 3` (so `log X ≥ 1`). -/
theorem invLAt_pos {A C1 C X0 : ℝ} (H : InvLAt A C1 C X0) :
    InvLAt A (max C1 0) (max C 1) (max X0 3) := by
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hne, hb⟩ := H X hX0 q χ hq σ τ h1 h2 h3
  refine ⟨hne, le_trans hb ?_⟩
  have hL1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he
  have hpow : Real.log X ^ C1 ≤ Real.log X ^ (max C1 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hpos : 0 < Real.log X ^ C1 := Real.rpow_pos_of_pos (by linarith) _
  have hpos' : 0 < Real.log X ^ (max C1 0) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt 0 C with hC | hC
  · calc C * Real.log X ^ C1 ≤ C * Real.log X ^ (max C1 0) := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ max C 1 * Real.log X ^ (max C1 0) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos'.le
  · have hneg : C * Real.log X ^ C1 < 0 := mul_neg_of_neg_of_pos hC hpos
    have hnn : 0 ≤ max C 1 * Real.log X ^ (max C1 0) :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hpos'.le
    linarith


theorem main : MsttAssembly := by
  intro hI hS hC hP hK hF hSW hMu α A hα hα1 hA
  obtain ⟨C1, C, X0, HI⟩ := invL_unpack hI hK hF A hA
  obtain ⟨KC, XC, HC⟩ := hC A α (max C1 0) (max C 1) (max X0 3)
    hA hα hα1 (le_max_right _ _) (le_trans zero_le_one (le_max_right _ _))
    (invLAt_pos HI)
  obtain ⟨KS, XS, HS⟩ := hS hSW hMu A α (2 * A + max C1 0 + 2)
    hA hα hα1 (by positivity)
  let K : ℝ := max (max KC KS) 0
  refine ⟨3 * K, max (max XC XS) (max 3 (Real.exp (Real.log 2 / α))), ?_⟩
  intro X hX q χ hq0 hq t ht a b ha hb
  have hXC : XC ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hXS : XS ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX
  have hXe : Real.exp (Real.log 2 / α) ≤ X :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX
  have hXp : 0 < X := by linarith
  have hN : (2 : ℝ) ≤ X ^ α := by
    rw [Real.rpow_def_of_pos hXp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log X * α) := Real.exp_le_exp.mpr (by
        have hl := Real.log_le_log (Real.exp_pos _) hXe
        rw [Real.log_exp] at hl
        have := (div_le_iff₀ hα).mp hl
        nlinarith)
  have hE : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKC : KC ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKS : KS ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hpref : ∀ u : ℝ, X ^ α / 2 ≤ u → u ≤ 2 * X ^ α →
      ‖pre χ t u‖ ≤ K * u * Real.log X ^ (-A) := by
    intro u hu hu2
    have hu0 : 0 ≤ u := by linarith
    rcases le_or_gt |t| (T1p A (max C1 0) X) with hsmall | hlarge
    · exact (HS X hXS q χ hq0 hq t hsmall u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKS hu0) hE)
    · haveI : NeZero q := ⟨by omega⟩
      exact (HC X hXC q χ hq t hlarge ht u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hu0) hE)
  have H := hP q χ t (X ^ α) K (Real.log X ^ (-A)) hN hK0 hE hpref a b ha hb
  have heq : (X ^ α) ^ (1 / 2 : ℝ) = X ^ (α / 2) := by
    rw [← Real.rpow_mul hXp.le]
    congr 1
    ring
  simpa only [heq, mul_assoc] using H
end MsttAssembly750
end


-- 原模块 Params758Bounds
section
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma log_small (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L^r := by
  have H := (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [H, eventually_ge_atTop (1:ℝ)] with L h hL
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] using h

lemma denominator (A L : ℝ) (q : ℕ) (hA : 0 ≤ A) (hL : 3 ≤ L)
    (hq : 1 ≤ q) (hqL : (q:ℝ) ≤ L^A) :
    let D := 10.5*Real.log ((q:ℝ)+2) +
      61.5*(L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
    1 ≤ D ∧ D ≤ 300*(A+1)*L^(5/6:ℝ) := by
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
    norm_num at H ⊢
    exact H
  have hlog3p : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let z := L + Real.log 3
  have hzp : 0 < z := by dsimp [z]; linarith
  have hz3 : 3 ≤ z := by dsimp [z]; linarith
  have hzupper : z ≤ 2*L := by dsimp [z]; linarith
  have hlogzp : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hQlower : 1 ≤ Real.log ((q:ℝ)+2) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((q:ℝ)+2) := Real.log_le_log (Real.exp_pos _) (by
        have := Real.exp_one_lt_d9; linarith)
  have hQupper : Real.log ((q:ℝ)+2) ≤ 2 + A*Real.log L := by
    have hqlog := Real.log_le_log hqp hqL
    rw [Real.log_rpow hLp] at hqlog
    calc
      Real.log ((q:ℝ)+2) ≤ Real.log (3*(q:ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + Real.log (q:ℝ) := Real.log_mul (by norm_num) hqp.ne'
      _ ≤ 2 + A*Real.log L := by linarith
  have half_log (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2*x^(1/2:ℝ) := by
    have := Real.log_le_rpow_div hx.le (show (0:ℝ)<1/2 by norm_num)
    linarith
  have htwo (r : ℝ) (hr : r ≤ 1) : (2:ℝ)^r ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hr
  have hprod : z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ 4*L^(5/6:ℝ) := by
    calc
      _ ≤ z^(2/3:ℝ)*(2*z^(1/2:ℝ))^(1/3:ℝ) := by
        gcongr
        exact half_log z hzp
      _ = (2:ℝ)^(1/3:ℝ)*z^(5/6:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hzp.le]
        rw [show (1/2:ℝ)*(1/3)=1/6 by norm_num]
        rw [show (5/6:ℝ)=2/3+1/6 by norm_num, Real.rpow_add hzp]
        ring
      _ ≤ 2*(2*L)^(5/6:ℝ) := by gcongr; exact htwo _ (by norm_num)
      _ = 2*((2:ℝ)^(5/6:ℝ)*L^(5/6:ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hLp.le]
      _ ≤ 4*L^(5/6:ℝ) := by
        have := htwo (5/6) (by norm_num)
        nlinarith [Real.rpow_pos_of_pos hLp (5/6:ℝ)]
  have hpow1 : 1 ≤ L^(5/6:ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hlogs : Real.log L ≤ 2*L^(5/6:ℝ) := by
    calc
      _ ≤ 2*L^(1/2:ℝ) := half_log L hLp
      _ ≤ 2*L^(5/6:ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1/2:ℝ)≤5/6)) (by norm_num)
  have hQfinal : Real.log ((q:ℝ)+2) ≤ (2+2*A)*L^(5/6:ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogs hA
    nlinarith
  dsimp only
  change 1 ≤ 10.5*Real.log ((q:ℝ)+2)+61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ∧
    10.5*Real.log ((q:ℝ)+2)+61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ _
  constructor
  · have hp : 0 ≤ z^(2/3:ℝ)*Real.log z^(1/3:ℝ) := by positivity
    nlinarith
  · have hAP : 0 ≤ A*L^(5/6:ℝ) := by positivity
    nlinarith

lemma log_y_bounds (a L y : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hL : 3 ≤ L) (haL : 4 ≤ a*L)
    (hylo : (Real.exp L)^a/2 ≤ y) (hyhi : y ≤ 2*(Real.exp L)^a) :
    0 < y ∧ 1 ≤ Real.log y ∧ a*L/2 ≤ Real.log y ∧ Real.log y ≤ 2*L := by
  have hxp : 0 < (Real.exp L)^a := Real.rpow_pos_of_pos (Real.exp_pos L) _
  have hyp : 0 < y := lt_of_lt_of_le (by positivity) hylo
  have hl2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H ⊢
    exact H
  have hlo := Real.log_le_log (show 0 < (Real.exp L)^a/2 by positivity) hylo
  rw [Real.log_div (ne_of_gt hxp) (by norm_num), Real.log_rpow (Real.exp_pos L),
    Real.log_exp] at hlo
  have hhi := Real.log_le_log hyp hyhi
  rw [Real.log_mul (by norm_num) hxp.ne', Real.log_rpow (Real.exp_pos L),
    Real.log_exp] at hhi
  have haLu : a*L ≤ L := by nlinarith
  exact ⟨hyp, by linarith, by linarith, by linarith⟩

lemma uniform_saving (A a b : ℝ) (hA : 0 < A) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L^A →
      ∀ y : ℝ, (Real.exp L)^a/2 ≤ y → y ≤ 2*(Real.exp L)^a →
        3/4 ≤ sig1 q (Real.exp L) ∧ sig1 q (Real.exp L) < 1 ∧
        y^(sig1 q (Real.exp L)) ≤ y*L^(-b) := by
  let M := 300*(A+1)
  have hMp : 0 < M := by dsimp [M]; positivity
  have hs := log_small (1/6) (a/(8*M*b)) (by norm_num) (by positivity)
  filter_upwards [hs, eventually_ge_atTop (3:ℝ), eventually_ge_atTop (4/a)]
    with L hlog hL haL
  intro q hq hqL y hylo hyhi
  have hLp : 0 < L := by linarith
  have haL' : 4 ≤ a*L := by
    have := (div_le_iff₀ ha).mp haL
    nlinarith
  obtain ⟨hyp, hly1, hlylo, hlyhi⟩ := log_y_bounds a L y ha ha1 hL haL' hylo hyhi
  let D := 10.5*Real.log ((q:ℝ)+2)+
    61.5*(L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
  obtain ⟨hD1,hDup⟩ := denominator A L q hA.le hL hq hqL
  change 1 ≤ D at hD1
  change D ≤ M*L^(5/6:ℝ) at hDup
  have hDp : 0 < D := by linarith
  have hd : dlt q (Real.exp L) = 1/D := by
    dsimp [dlt, D]
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp]
    ring
  have hdpos : 0 < dlt q (Real.exp L) := by rw [hd]; positivity
  have hd1 : dlt q (Real.exp L) ≤ 1 := by
    rw [hd]; exact (div_le_iff₀ hDp).2 (by simpa using hD1)
  refine ⟨by dsimp [sig1]; linarith, by dsimp [sig1]; linarith, ?_⟩
  have hsave : b*Real.log L ≤ Real.log y/(4*D) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*D)).2
    calc
      b*Real.log L*(4*D) ≤ b*(a/(8*M*b)*L^(1/6:ℝ))*(4*(M*L^(5/6:ℝ))) := by
        gcongr
      _ = a*L/2 := by
        rw [show (5/6:ℝ)=1-1/6 by norm_num, Real.rpow_sub hLp, Real.rpow_one]
        field_simp <;> ring
      _ ≤ Real.log y := hlylo
  rw [Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hLp,
    ← Real.exp_log hyp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  dsimp [sig1]
  rw [hd]
  calc
    Real.log y * (1-1/D/4) = Real.log y - Real.log y/(4*D) := by ring
    _ ≤ Real.log y - b*Real.log L := by linarith
    _ = Real.log y + Real.log L * -b := by ring
end ArcsMSParams758
end


-- 原模块 Params758Error
section
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma error_estimate (A C1 C L y s : ℝ) (hA : 0 < A) (hC1 : 0 ≤ C1)
    (hC : 0 ≤ C) (hL : 3 ≤ L) (hyp : 0 < y)
    (hly : 1 ≤ Real.log y) (hlyu : Real.log y ≤ 2*L)
    (hybig : L^A ≤ y) (hs : 3/4 ≤ s) (hs1 : s < 1)
    (hshift : y^s ≤ y*L^(-(2*A+C1))) :
    err (L^(-A)) (L^(2*A+C1+1)) (alp y) s (C*L^C1) y ≤
      (290+(16*Real.pi+192)*C)*y*L^(-A) := by
  let h := L^(-A)
  let T := L^(2*A+C1+1)
  let a := alp y
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hLp _
  have ht : 0 < T := Real.rpow_pos_of_pos hLp _
  have hlog : 0 < Real.log y := by linarith
  have hya : y^a ≤ 3*y := by
    have heq : y^a = y*Real.exp 1 := by
      dsimp [a, alp]
      rw [Real.rpow_def_of_pos hyp, show Real.log y*(1+1/Real.log y)=Real.log y+1 by field_simp]
      rw [Real.exp_add, Real.exp_log hyp]
    rw [heq]
    have he := Real.exp_one_lt_d9
    nlinarith
  have ha1 : 1 < a := by
    have : 0 < 1/Real.log y := by positivity
    dsimp [a,alp]; linarith
  have ha2 : a ≤ 2 := by
    have : 1/Real.log y ≤ 1 := (div_le_iff₀ hlog).2 (by simpa using hly)
    dsimp [a,alp]; linarith
  have has0 : 0 ≤ a-s := by linarith
  have has2 : a-s ≤ 2 := by linarith
  have hM : 1+1/(a-1) ≤ 3*L := by
    have heq : 1/(a-1)=Real.log y := by dsimp [a,alp]; field_simp <;> ring
    rw [heq]; linarith
  have hhT : h*h*T = L^(C1+1) := by
    dsimp [h,T]
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1; ring
  have hden : L ≤ h*h*T := by
    rw [hhT]
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(C1+1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hbig : 1 ≤ y*h := by
    dsimp [h]
    rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hLp A)).2 (by simpa using hybig)
  have trunc : 32*(1+1/(a-1))*y^a/(h*T) ≤ 288*y*h := by
    apply (div_le_iff₀ (mul_pos hh ht)).2
    calc
      _ ≤ 32*(3*L)*(3*y) := by gcongr
      _ = 288*y*L := by ring
      _ ≤ 288*y*(h*h*T) := by gcongr
      _ = _ := by ring
  have hlcancel : L^C1 * L^(-(2*A+C1)) / h = h := by
    dsimp [h]
    rw [← Real.rpow_add hLp, ← Real.rpow_sub hLp]
    congr 1; ring
  have left : 16*Real.pi*(C*L^C1)*y^s/h ≤ 16*Real.pi*C*y*h := by
    calc
      _ ≤ 16*Real.pi*(C*L^C1)*(y*L^(-(2*A+C1)))/h := by gcongr
      _ = 16*Real.pi*C*y*(L^C1*L^(-(2*A+C1))/h) := by ring
      _ = _ := by rw [hlcancel]
  have hden2 : L^C1 ≤ h*h*(1+T^2) := by
    have heq : h*h*T^2 = L^(2*A+2*C1+2) := by
      dsimp [h,T]
      rw [← Real.rpow_natCast (L^(2*A+C1+1)) 2, ← Real.rpow_mul hLp.le]
      rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
      congr 1; ring
    calc
      _ ≤ L^(2*A+2*C1+2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = h*h*T^2 := heq.symm
      _ ≤ h*h*(1+T^2) := by nlinarith [sq_nonneg h]
  have horiz : 32*(a-s)*(C*L^C1)*y^a/(h*(1+T^2)) ≤ 192*C*y*h := by
    apply (div_le_iff₀ (by positivity : 0<h*(1+T^2))).2
    calc
      _ ≤ 32*2*(C*L^C1)*(3*y) := by gcongr
      _ = 192*C*y*L^C1 := by ring
      _ ≤ 192*C*y*(h*h*(1+T^2)) := by gcongr
      _ = _ := by ring
  have hpi : 0 ≤ 1/(2*Real.pi) := by positivity
  have hpi1 : 1/(2*Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
    have := Real.pi_gt_three; linarith
  have hside : 0 ≤ 16*Real.pi*C*y*h+192*C*y*h := by positivity
  change (h*y+1)+32*(1+1/(a-1))*y^a/(h*T)+
    1/(2*Real.pi)*(16*Real.pi*(C*L^C1)*y^s/h+
      32*(a-s)*(C*L^C1)*y^a/(h*(1+T^2))) ≤ (290+(16*Real.pi+192)*C)*y*h
  calc
    _ ≤ 2*y*h+288*y*h+1/(2*Real.pi)*(16*Real.pi*C*y*h+192*C*y*h) := by
      gcongr
      linarith
    _ ≤ 2*y*h+288*y*h+1*(16*Real.pi*C*y*h+192*C*y*h) := by gcongr
    _ = _ := by ring
end ArcsMSParams758
end


-- 原模块 Params758
section
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics

/-- The exact frozen bookkeeping statement at the line-867 parameters. -/
theorem main : ParamsMS := by
  intro A a C1 C hA ha ha1 hC1 hC
  let K := 290+(16*Real.pi+192)*C
  have hb : 0 < 2*A+C1 := by linarith
  have ht := (isLittleO_rpow_exp_atTop (2*A+C1+1)).bound (show (0:ℝ)<1 by norm_num)
  have hg := log_small 1 (a/(2*A)) (by norm_num) (by positivity)
  have ev : ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L^A →
      ∀ y : ℝ, (Real.exp L)^a/2 ≤ y → y ≤ 2*(Real.exp L)^a →
      3 ≤ Real.exp L ∧ 2 ≤ (Real.exp L)^a ∧ 1 ≤ y ∧
      0 < hp A (Real.exp L) ∧ hp A (Real.exp L) ≤ 1 ∧
      0 < Tp A C1 (Real.exp L) ∧ Tp A C1 (Real.exp L) ≤ Real.exp L ∧
      Tp A C1 (Real.exp L)+11 ≤ T1p A C1 (Real.exp L) ∧
      1 < alp y ∧ alp y ≤ 2 ∧
      3/4 ≤ sig1 q (Real.exp L) ∧ sig1 q (Real.exp L) < 1 ∧
      err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp y)
        (sig1 q (Real.exp L)) (C*L^C1) y ≤ K*y*L^(-A) := by
    filter_upwards [ht, hg, uniform_saving A a (2*A+C1) hA ha ha1 hb,
      eventually_ge_atTop (12:ℝ), eventually_ge_atTop (4/a)]
      with L hT hg hsave hL haL
    intro q hq hqL y hylo hyhi
    have hL3 : 3 ≤ L := by linarith
    have hLp : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have haL' : 4 ≤ a*L := by
      have := (div_le_iff₀ ha).mp haL
      nlinarith
    obtain ⟨hyp, hly1, hlylo, hlyhi⟩ := log_y_bounds a L y ha ha1 hL3 haL' hylo hyhi
    have hlyp : 0 < Real.log y := by linarith
    obtain ⟨hs,hs1,hshift⟩ := hsave q hq hqL y hylo hyhi
    have hT' : L^(2*A+C1+1) ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hLp _), one_mul] using hT
    have hAlog : A*Real.log L ≤ a*L/2 := by
      rw [Real.rpow_one] at hg
      calc
        A*Real.log L ≤ A*(a/(2*A)*L) := mul_le_mul_of_nonneg_left hg hA.le
        _ = a*L/2 := by field_simp <;> ring
    have hl2 : Real.log 2 ≤ 1 := by
      have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      norm_num at H ⊢
      exact H
    have hbig : L^A ≤ (Real.exp L)^a/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      have H : Real.log L*A+Real.log 2 ≤ L*a := by nlinarith
      have Hexp := Real.exp_le_exp.mpr H
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)] at Hexp
      simpa only [Real.rpow_def_of_pos hLp, Real.rpow_def_of_pos (Real.exp_pos L),
        Real.log_exp] using Hexp
    have hXpow : 2 ≤ (Real.exp L)^a := by
      rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
      have := Real.add_one_le_exp (L*a)
      nlinarith
    have hTone : 1 ≤ Tp A C1 (Real.exp L) := by
      simpa only [Tp,Real.log_exp] using Real.one_le_rpow hL1 (by linarith : 0 ≤ 2*A+C1+1)
    have hheight : Tp A C1 (Real.exp L)+11 ≤ T1p A C1 (Real.exp L) := by
      have hEq : T1p A C1 (Real.exp L) = Tp A C1 (Real.exp L)*L := by
        simp only [Tp,T1p,Real.log_exp]
        rw [show 2*A+C1+2=(2*A+C1+1)+1 by ring, Real.rpow_add hLp, Real.rpow_one]
      rw [hEq]
      nlinarith
    have ha1' : 1 < alp y := by
      have : 0 < 1/Real.log y := by positivity
      dsimp [alp]; linarith
    have ha2' : alp y ≤ 2 := by
      have : 1/Real.log y ≤ 1 := (div_le_iff₀ hlyp).2 (by simpa using hly1)
      dsimp [alp]; linarith
    refine ⟨?_, hXpow, ?_, ?_, ?_, ?_, ?_, hheight, ha1', ha2', hs, hs1, ?_⟩
    · have := Real.add_one_le_exp L; linarith
    · linarith
    · simpa only [hp,Real.log_exp] using Real.rpow_pos_of_pos hLp (-A)
    · simpa only [hp,Real.log_exp] using
        Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith : -A ≤ 0)
    · simpa only [Tp,Real.log_exp] using Real.rpow_pos_of_pos hLp (2*A+C1+1)
    · simpa only [Tp,Real.log_exp] using hT'
    · simpa only [hp,Tp,Real.log_exp] using
        error_estimate A C1 C L y (sig1 q (Real.exp L)) hA hC1 hC hL3 hyp hly1 hlyhi
          (hbig.trans hylo) hs hs1 hshift
  obtain ⟨L0, HL⟩ := eventually_atTop.mp ev
  refine ⟨K, Real.exp L0, ?_⟩
  intro X hX q hq hqL y hylo hyhi
  have hXp : 0 < X := (Real.exp_pos L0).trans_le hX
  have hlog : L0 ≤ Real.log X := by
    calc
      L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L0) hX
  have H := HL (Real.log X) hlog q hq hqL y
  simpa only [Real.exp_log hXp] using H (by simpa only [Real.exp_log hXp] using hylo)
    (by simpa only [Real.exp_log hXp] using hyhi)

end ArcsMSParams758
end


-- 原模块 HalfAbel750
section
namespace HalfAbel750
open Finset Complex

/-- A discrete square-root comparison, valid for all positive real endpoints. -/
theorem weighted_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ 1 / Real.sqrt x - 1 / Real.sqrt y ∧
    x * (1 / Real.sqrt x - 1 / Real.sqrt y) ≤ Real.sqrt y - Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 (hx.trans_le hxy)
  have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hd : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.2 hsxy
  constructor
  · exact sub_nonneg.2 ((one_div_le_one_div hsy hsx).2 hsxy)
  · have hi : x * (1 / Real.sqrt x - 1 / Real.sqrt y) =
        (Real.sqrt x / Real.sqrt y) * (Real.sqrt y - Real.sqrt x) := by
      field_simp
      nlinarith [Real.sq_sqrt hx.le]
    rw [hi]
    exact mul_le_of_le_one_left hd ((div_le_one hsy).2 hsxy)

theorem inv_sqrt_mul {x : ℝ} (hx : 0 < x) : (1 / Real.sqrt x) * x = Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  apply (mul_left_cancel₀ hsx.ne')
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

/-- Abel's estimate with the growing prefix envelope `R i`, rather than a fixed envelope. -/
theorem norm_abel (c : ℕ → ℂ) (m n : ℕ) (R : ℝ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hR : 0 ≤ R)
    (hp : ∀ i : ℕ, m - 1 ≤ i → i ≤ n → ‖∑ j ∈ range (i + 1), c j‖ ≤ R * i) :
    ‖∑ i ∈ Ico m (n + 1), (1 / Real.sqrt i) • c i‖ ≤ 2 * R * Real.sqrt n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw : ∀ i : ℕ, 0 ≤ 1 / Real.sqrt i := fun i => by positivity
  have he : m - 1 + 1 = m := by omega
  rw [sum_Ico_by_parts (fun i : ℕ => 1 / Real.sqrt i) c (by omega : m < n + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have htop : ‖(1 / Real.sqrt n) • ∑ i ∈ range (n + 1), c i‖ ≤ R * Real.sqrt n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
    calc (1 / Real.sqrt n) * ‖∑ i ∈ range (n + 1), c i‖
      ≤ (1 / Real.sqrt n) * (R * n) := mul_le_mul_of_nonneg_left (hp n (by omega) le_rfl) (hw n)
      _ = R * Real.sqrt n := by rw [mul_left_comm, inv_sqrt_mul hn]
  have hbot : ‖(1 / Real.sqrt m) • ∑ i ∈ range m, c i‖ ≤ R * Real.sqrt m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw m)]
    calc (1 / Real.sqrt m) * ‖∑ i ∈ range m, c i‖
      ≤ (1 / Real.sqrt m) * (R * (m - 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [he] using hp (m - 1) le_rfl (by omega)) (hw m)
      _ ≤ (1 / Real.sqrt m) * (R * m) := by gcongr; exact_mod_cast Nat.sub_le m 1
      _ = R * Real.sqrt m := by rw [mul_left_comm, inv_sqrt_mul hm']
  have hdiff : ‖∑ i ∈ Ico m n, ((1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
      ∑ j ∈ range (i + 1), c j)‖ ≤ R * (Real.sqrt n - Real.sqrt m) := by
    calc _ ≤ ∑ i ∈ Ico m n, ‖(1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
          ∑ j ∈ range (i + 1), c j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Ico m n, R * (Real.sqrt (i + 1) - Real.sqrt i) := by
        apply sum_le_sum
        intro i hi
        have him : m ≤ i := (mem_Ico.1 hi).1
        have hin : i < n := (mem_Ico.1 hi).2
        have hip : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
        obtain ⟨hpos, hle⟩ := weighted_diff hip (show (i : ℝ) ≤ i + 1 by linarith)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by simpa using neg_nonpos.2 hpos)]
        calc _ = (1 / Real.sqrt i - 1 / Real.sqrt (i + 1)) * ‖∑ j ∈ range (i + 1), c j‖ := by ring
          _ ≤ (1 / Real.sqrt i - 1 / Real.sqrt (i + 1)) * (R * i) :=
            mul_le_mul_of_nonneg_left (hp i (by omega) (by omega)) hpos
          _ ≤ R * (Real.sqrt (i + 1) - Real.sqrt i) := by nlinarith [mul_le_mul_of_nonneg_left hle hR]
      _ = R * (Real.sqrt n - Real.sqrt m) := by
        rw [← mul_sum]
        congr 1
        simpa only [Nat.cast_add, Nat.cast_one] using sum_Ico_sub (fun i : ℕ => Real.sqrt (i : ℝ)) hmn
  calc _ ≤ ‖(1 / Real.sqrt n) • ∑ i ∈ range (n + 1), c i‖ +
          ‖(1 / Real.sqrt m) • ∑ i ∈ range m, c i‖ +
          ‖∑ i ∈ Ico m n, (1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
            ∑ j ∈ range (i + 1), c j‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 2 * R * Real.sqrt n := by linarith
end HalfAbel750
end


-- 原模块 PartSumHalf750
section
namespace PartSumHalf750
open Finset Complex ArcsMS ArcsMSCore ArcsMSChain

/-- The real square-root factor agrees with the principal complex power at positive naturals. -/
theorem term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (l : ℕ) (hl : 0 < l) :
    ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
      (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
    (1 / Real.sqrt l) • mc χ t l := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hs : (Real.sqrt l : ℂ) = (l : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg l)]
    push_cast
    rfl
  rw [Complex.real_smul, mc]
  push_cast
  rw [hs, Complex.cpow_add _ _ hl0, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A prefix on the closed interval from 1 equals the range sum, since `mc 0 = 0`. -/
theorem prefix_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (i : ℕ) :
    pre χ t (i : ℝ) = ∑ j ∈ range (i + 1), mc χ t j := by
  have hset : Icc 1 i = Ico 1 (i + 1) := by ext j; simp
  simp only [pre, Nat.floor_natCast]
  rw [hset, sum_Ico_eq_sub _ (by omega : 1 ≤ i + 1)]
  simp [mc]

/-- C11, with no dependencies on other graph statements. -/
theorem main : PartSumHalf := by
  intro q χ t N K E hN hK hE hp a b ha hb
  have hN0 : 0 ≤ N := by linarith
  have hR : 0 ≤ K * E := mul_nonneg hK hE
  have hright : 0 ≤ 3 * K * N ^ (1 / 2 : ℝ) * E := by positivity
  have hmR : N ≤ (⌈a⌉₊ : ℝ) := ha.trans (Nat.le_ceil a)
  have hm : 2 ≤ ⌈a⌉₊ := by exact_mod_cast (show (2 : ℝ) ≤ (⌈a⌉₊ : ℝ) by linarith)
  by_cases hb0 : 0 ≤ b
  · by_cases hmn : ⌈a⌉₊ ≤ ⌊b⌋₊
    · have hnR : (⌊b⌋₊ : ℝ) ≤ 2 * N := (Nat.floor_le hb0).trans hb
      have hlow : N / 2 ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ ⌈a⌉₊)]
        norm_num
        linarith
      have hprefix : ∀ i : ℕ, ⌈a⌉₊ - 1 ≤ i → i ≤ ⌊b⌋₊ →
          ‖∑ j ∈ range (i + 1), mc χ t j‖ ≤ (K * E) * i := by
        intro i hi hi2
        rw [← prefix_nat]
        have h := hp (i : ℝ) (hlow.trans (Nat.cast_le.mpr hi)) ((Nat.cast_le.mpr hi2).trans hnR)
        convert h using 1 <;> ring
      have H := HalfAbel750.norm_abel (mc χ t) ⌈a⌉₊ ⌊b⌋₊ (K * E) (by omega) hmn hR hprefix
      have hset : Icc ⌈a⌉₊ ⌊b⌋₊ = Ico ⌈a⌉₊ (⌊b⌋₊ + 1) := by ext j; simp
      have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
            (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ l ∈ Ico ⌈a⌉₊ (⌊b⌋₊ + 1), (1 / Real.sqrt l) • mc χ t l := by
        rw [← hset]
        apply sum_congr rfl
        intro l hl
        exact term_eq χ t l (by have := (mem_Icc.1 hl).1; omega)
      rw [heq]
      have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
      have hs : 2 * Real.sqrt (⌊b⌋₊ : ℝ) ≤ 3 * Real.sqrt N := by
        have hs0 := Real.sqrt_nonneg (⌊b⌋₊ : ℝ)
        have hs1 := Real.sq_sqrt (Nat.cast_nonneg ⌊b⌋₊ : (0 : ℝ) ≤ ⌊b⌋₊)
        have hs2 := Real.sq_sqrt hN0
        nlinarith
      calc _ ≤ 2 * (K * E) * Real.sqrt ⌊b⌋₊ := H
        _ ≤ 3 * K * N ^ (1 / 2 : ℝ) * E := by
          rw [← Real.sqrt_eq_rpow]
          nlinarith [mul_le_mul_of_nonneg_left hs hR]
    · rw [Icc_eq_empty_of_lt (by omega : ⌊b⌋₊ < ⌈a⌉₊), sum_empty, norm_zero]
      exact hright
  · rw [Nat.floor_of_nonpos (le_of_not_ge hb0), Icc_eq_empty_of_lt (by omega : 0 < ⌈a⌉₊), sum_empty, norm_zero]
    exact hright
end PartSumHalf750
end


-- 原模块 Probe732
section
namespace PrimProbe732
open Finset ArithmeticFunction
open scoped LSeries.notation
attribute [local instance] Classical.propDecidable

noncomputable def supp (q : ℕ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => if ∀ p ∈ n.primeFactors, p ∣ q then 1 else 0)

lemma supp_at {q n : ℕ} (hn : n ≠ 0) :
    supp q n = if ∀ p ∈ n.primeFactors, p ∣ q then 1 else 0 := by
  simp [supp, toArithmeticFunction, hn]

lemma supp_mult (q : ℕ) : (supp q).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · simp [supp, toArithmeticFunction]
  · intro m n hm hn hmn
    simp only [supp_at hm, supp_at hn, supp_at (mul_ne_zero hm hn),
      Nat.primeFactors_mul hm hn, forall_mem_union]
    split_ifs <;> simp_all


lemma supp_pow (q p k : ℕ) (hp : p.Prime) :
    supp q (p ^ k) = if k = 0 ∨ p ∣ q then 1 else 0 := by
  cases k with
  | zero => simp [supp, toArithmeticFunction]
  | succ k =>
    simp [supp_at (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow_succ,
      hp.primeFactors]

lemma mu_supp_pow (q p k : ℕ) (hp : p.Prime) :
    ((moebius : ArithmeticFunction ℂ) * supp q) (p ^ (k+1)) =
      supp q (p ^ (k+1)) - supp q (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (moebius : ArithmeticFunction ℂ) a * supp q b),
    Nat.sum_divisors_prime_pow hp]
  let f : ℕ → ℂ := fun i => (moebius : ArithmeticFunction ℂ) (p^i) *
    supp q (p^(k+1) / p^i)
  change ∑ i ∈ range (k+1+1), f i = _
  have hsmall : ∑ i ∈ range (k+1+1), f i = ∑ i ∈ range 2, f i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hi₂
    have hii : 2 ≤ i := by simp only [mem_range] at hi₂; omega
    simp [f, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i ≠ 0),
      show i ≠ 1 by omega]
  rw [hsmall]
  simp only [sum_range_succ, sum_range_zero, zero_add, f, pow_zero,
    ArithmeticFunction.intCoe_apply, moebius_apply_one, Int.cast_one, one_mul,
    Nat.div_one, pow_one, moebius_apply_prime hp, Int.cast_neg, neg_mul]
  rw [show p^(k+1) / p = p^k by rw [pow_succ, Nat.mul_div_left _ hp.pos]]
  ring

lemma mu_supp (q : ℕ) :
    (moebius : ArithmeticFunction ℂ) * supp q =
      (moebius : ArithmeticFunction ℂ).pmul
        (toArithmeticFunction ((1 : DirichletCharacter ℂ q) ·)) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_moebius.intCast.mul (supp_mult q)) _
    (isMultiplicative_moebius.intCast.pmul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction _))).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.mul_apply_one, ArithmeticFunction.pmul_apply]
    simp [supp, toArithmeticFunction]
  | succ k =>
    rw [mu_supp_pow q p k hp, supp_pow q p (k+1) hp, supp_pow q p k hp]
    rw [ArithmeticFunction.pmul_apply, ← DirichletCharacter.apply_eq_toArithmeticFunction_apply _ (pow_ne_zero _ hp.ne_zero), ArithmeticFunction.intCoe_apply]
    by_cases hd : p ∣ q
    · have hz : (1 : DirichletCharacter ℂ q) (p ^ (k+1) : ℕ) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff (by omega : 0 < k+1) p q).mp hc)) hd
      rw [hz, mul_zero]
      simp only [hd, or_true, ite_true, sub_self]
    · have hc : (p^(k+1)).Coprime q := (hp.coprime_iff_not_dvd.mpr hd).pow_left _
      have ho : (1 : DirichletCharacter ℂ q) (p ^ (k+1) : ℕ) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)
      rw [ho, mul_one, moebius_apply_prime_pow hp (by omega : k+1 ≠ 0)]
      cases k <;> simp [hd]

lemma primitive_times_principal {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.primitiveCharacter n * (1 : DirichletCharacter ℂ q) n = χ n := by
  by_cases hc : n.Coprime q
  · have hi : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have he := χ.primitiveCharacter_apply_of_isCoprime hi
    simpa [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)] using he
  · have hnu : ¬ IsUnit (n : ZMod q) := by simpa only [ZMod.isUnit_iff_coprime] using hc
    rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu, mul_zero]

lemma convolution (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ((moebius n : ℤ) : ℂ) * χ n =
      ∑ ak ∈ n.divisorsAntidiagonal,
        (if ∀ p ∈ ak.1.primeFactors, p ∣ q then χ.primitiveCharacter ak.1 else 0) *
          (((moebius ak.2 : ℤ) : ℂ) * χ.primitiveCharacter ak.2) := by
  have hc := congrArg (fun f : ArithmeticFunction ℂ => f n) (mu_supp q)
  by_cases hn : n = 0
  · subst n; simp
  have hprod : ∀ ak ∈ n.divisorsAntidiagonal,
      χ.primitiveCharacter ak.1 * χ.primitiveCharacter ak.2 = χ.primitiveCharacter n := by
    intro ak hak
    rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hak).1]
  rw [← primitive_times_principal χ n]
  calc
    ((moebius n : ℤ) : ℂ) * (χ.primitiveCharacter n * (1 : DirichletCharacter ℂ q) n) =
        χ.primitiveCharacter n * (((moebius : ArithmeticFunction ℂ) * supp q) n) := by
      rw [hc, ArithmeticFunction.pmul_apply]; simp [toArithmeticFunction, hn]; ring
    _ = ∑ ak ∈ n.divisorsAntidiagonal,
        (if ∀ p ∈ ak.1.primeFactors, p ∣ q then χ.primitiveCharacter ak.1 else 0) *
          (((moebius ak.2 : ℤ) : ℂ) * χ.primitiveCharacter ak.2) := by
      rw [mul_comm (moebius : ArithmeticFunction ℂ) (supp q), ArithmeticFunction.mul_apply, mul_sum]
      apply sum_congr rfl
      intro ak hak
      rw [supp_at (Nat.ne_zero_of_mem_divisorsAntidiagonal hak).1]
      by_cases hs : ∀ p ∈ ak.1.primeFactors, p ∣ q
      · simp only [ite_eq_left hs, one_mul, ArithmeticFunction.intCoe_apply]
        rw [← hprod ak hak]; ring
      · simp only [ite_eq_right hs, mul_zero, zero_mul]

end PrimProbe732
end


-- 原模块 Prefix732
section
namespace PrimProbe732
open Finset
lemma convolution_prefix_nat (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, ∑ ak ∈ n.divisorsAntidiagonal, F ak.1 ak.2 =
      ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / a), F a k := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun z _ => ⟨z.2.1, z.2.2⟩)
  · intro z hz
    obtain ⟨hzN, hzdiv⟩ := mem_sigma.mp hz
    obtain ⟨heq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hzdiv
    obtain ⟨ha, hk⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hzdiv
    have ha1 : 1 ≤ z.2.1 := Nat.one_le_iff_ne_zero.mpr ha
    have hk1 : 1 ≤ z.2.2 := Nat.one_le_iff_ne_zero.mpr hk
    apply mem_sigma.mpr
    constructor
    · apply mem_Icc.mpr
      exact ⟨ha1, (Nat.le_mul_of_pos_right _ hk1).trans (heq ▸ (mem_Icc.mp hzN).2)⟩
    · apply mem_Icc.mpr
      exact ⟨hk1, (Nat.le_div_iff_mul_le ha1).mpr (by simpa [mul_comm, heq] using (mem_Icc.mp hzN).2)⟩
  · intro z hz w hw heq
    have hp : z.2 = w.2 := by
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg (fun z : (_ : ℕ) × ℕ => z.2) heq
      exact Prod.ext hfst hsnd
    have hzprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    have hwprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hw).2).1
    have hn : z.1 = w.1 := by rw [← hzprod, ← hwprod, hp]
    exact Sigma.ext hn (heq_of_eq hp)
  · intro z hz
    obtain ⟨ha, hk⟩ := mem_sigma.mp hz
    have ha1 := (mem_Icc.mp ha).1
    have hk1 := (mem_Icc.mp hk).1
    have hprod : z.1 * z.2 ≤ N := by
      have := (Nat.le_div_iff_mul_le ha1).mp (mem_Icc.mp hk).2
      simpa [mul_comm] using this
    refine ⟨⟨z.1*z.2, (z.1,z.2)⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hk1, hprod⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha1 hk1)⟩
  · intro z hz; rfl

lemma summatory (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n =
      ∑ a ∈ Icc 1 ⌊x⌋₊,
        (if ∀ p ∈ a.primeFactors, p ∣ q then χ.primitiveCharacter a else 0) *
          ∑ k ∈ Icc 1 ⌊x/(a:ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ.primitiveCharacter k := by
  simp_rw [convolution q χ]
  rw [convolution_prefix_nat _ (fun a k => (if ∀ p ∈ a.primeFactors, p ∣ q then χ.primitiveCharacter a else 0) * (((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ.primitiveCharacter k))]
  apply sum_congr rfl
  intro a ha
  rw [Nat.floor_div_natCast, mul_sum]

end PrimProbe732
end


-- 原模块 Primitive732
section
namespace PrimProbe732
open Finset
lemma char_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro u
  have hu : u = 1 := by
    apply Units.ext
    have hne : (u : ZMod 2) ≠ 0 := Units.ne_zero u
    generalize heq : (u : ZMod 2) = v at *
    fin_cases v
    · exact (hne rfl).elim
    · rfl
  subst u
  simp

lemma no_primitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  rw [char_two χ, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  norm_num

lemma primitive_bound (hs : ArcsMS.SWIK) (hm : ArcsMS.MuPNT) :
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (d : ℕ) (ψ : DirichletCharacter ℂ d), 1 ≤ d → ψ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n‖ ≤
          K * Real.sqrt d * y * Real.log y ^ (-B) := by
  intro B hB
  obtain ⟨Cs, hCs⟩ := hs B hB
  obtain ⟨Cm, hCm⟩ := hm B hB
  let K := max 0 (max Cs Cm)
  have hK : 0 ≤ K := le_max_left _ _
  have hsK : Cs ≤ K := (le_max_left Cs Cm).trans (le_max_right _ _)
  have hmK : Cm ≤ K := (le_max_right Cs Cm).trans (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro d ψ hd hp y hy
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log y ^ (-B) := Real.rpow_nonneg hlog.le _
  by_cases hd1 : d = 1
  · subst d
    have hψ : ∀ n : ℕ, ψ n = 1 := fun n => congrFun DirichletCharacter.modOne_eq_one n
    simp_rw [hψ, mul_one]
    have hcast : (∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
        ((∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    simpa using (hCm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmK hy0) hpow)
  · have hd2 : d ≠ 2 := by
      intro h; subst d; exact no_primitive_two ψ hp
    have hd3 : 2 < d := by omega
    have hh := hCs d ψ hd3 hp y hy
    simp_rw [mul_comm (ψ _) _] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsK (Real.sqrt_nonneg _)) hy0) hpow)

end PrimProbe732
end


-- 原模块 Mass732
section
namespace PrimProbe732
open Finset
noncomputable def halfWeight : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev, mul_comm]

lemma halfWeight_small {p : ℕ} (hp : p.Prime) : ‖halfWeight p‖ < 1 := by
  change ‖(Real.sqrt p)⁻¹‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_lt_one₀ (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos))]
  have ht := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
    (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  simpa using ht

lemma half_factor_le {p : ℕ} (hp : p.Prime) :
    (1 - halfWeight p)⁻¹ ≤ (p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have hslo : (4/3:ℝ) ≤ Real.sqrt p := by nlinarith
  have hsp : 0 < Real.sqrt p := by linarith
  have hinv : (Real.sqrt p)⁻¹ ≤ (3/4:ℝ) := (inv_le_iff_one_le_mul₀ hsp).mpr (by linarith)
  change (1 - (Real.sqrt p)⁻¹)⁻¹ ≤ (p:ℝ)^2
  have hden : 0 < 1 - (Real.sqrt p)⁻¹ := by linarith
  have hfour : (1 - (Real.sqrt p)⁻¹)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hden).mpr (by linarith)
  exact hfour.trans (by nlinarith)

lemma half_product (q : ℕ) (hq : 0 < q) :
    ∏ p ∈ q.primeFactors with p.Prime, (1 - halfWeight p)⁻¹ ≤ (q:ℝ)^2 := by
  have hf : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    apply filter_eq_self.mpr
    intro p hp; exact Nat.prime_of_mem_primeFactors hp
  rw [hf]
  calc
    ∏ p ∈ q.primeFactors, (1-halfWeight p)⁻¹ ≤ ∏ p ∈ q.primeFactors, (p:ℝ)^2 := by
      apply prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have hh := halfWeight_small (Nat.prime_of_mem_primeFactors hp)
        have hval : halfWeight p ≤ ‖halfWeight p‖ := le_abs_self _
        linarith
      · intro p hp; exact half_factor_le (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ q.primeFactors, (p:ℝ))^2 := by rw [prod_pow]
    _ ≤ (q:ℝ)^2 := by
      have hn := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
      have hr : (∏ p ∈ q.primeFactors, (p:ℝ)) ≤ (q:ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast hn
      have hnon : 0 ≤ ∏ p ∈ q.primeFactors, (p:ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      nlinarith

lemma half_mass (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q) :
    ∑ n ∈ s, (Real.sqrt n)⁻¹ ≤ (q:ℝ)^2 := by
  classical
  have hmem : ∀ n ∈ s, n ∈ Nat.factoredNumbers q.primeFactors := by
    intro n hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (hs n hn).1
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, (hs n hn).2 p hp, Nat.ne_of_gt hq⟩
  let t : Finset (Nat.factoredNumbers q.primeFactors) :=
    s.attach.image (fun n => ⟨n.1, hmem n.1 n.2⟩)
  have he : ∑ n ∈ s, (Real.sqrt n)⁻¹ = ∑ n ∈ t, halfWeight n := by
    dsimp [t]
    rw [sum_image]
    · exact (sum_attach s (fun n => (Real.sqrt n)⁻¹)).symm
    · intro a ha b hb hab; exact Subtype.ext (congrArg (fun z : Nat.factoredNumbers q.primeFactors => (z : ℕ)) hab)
  rw [he]
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := halfWeight) halfWeight_small q.primeFactors).2
  apply le_trans _ (half_product q hq)
  exact sum_le_hasSum t (fun n _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) hsum

end PrimProbe732
end


-- 原模块 Estimate732
section
namespace PrimProbe732
open Finset

lemma sum_trivial (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (y : ℝ) (hy : 0 ≤ y) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤ y := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  calc
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        ∑ n ∈ Icc 1 ⌊y⌋₊, (1:ℝ) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_intCast]
      have hmu : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact mul_le_one₀ hmu (norm_nonneg _) (χ.norm_le_one _)
    _ = ⌊y⌋₊ := by simp
    _ ≤ y := Nat.floor_le hy

lemma reciprocal_mass (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ (q:ℝ)^2 := by
  apply le_trans _ (half_mass q hq s hs)
  apply sum_le_sum
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hs n hn).1
  have hn0 : (0:ℝ) < n := by linarith
  apply (inv_le_inv₀ hn0 (Real.sqrt_pos.mpr hn0)).mpr
  apply (Real.sqrt_le_left hn0.le).mpr
  nlinarith

lemma reciprocal_tail (q : ℕ) (hq : 0 < q) (s : Finset ℕ) (x : ℝ) (hx : 0 < x)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q)
    (hlarge : ∀ n ∈ s, Real.sqrt x < n) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 := by
  calc
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ ∑ n ∈ s, (Real.sqrt (Real.sqrt x))⁻¹ * (Real.sqrt n)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hs n hn).1
      have hs0 := Real.sqrt_pos.mpr hn0
      have he : (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn0.le]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hs0.le)
      apply (inv_le_inv₀ hs0 (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))).mpr
      exact Real.sqrt_le_sqrt (hlarge n hn).le
    _ = (Real.sqrt (Real.sqrt x))⁻¹ * ∑ n ∈ s, (Real.sqrt n)⁻¹ := (mul_sum ..).symm
    _ ≤ (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (half_mass q hq s hs) (by positivity)

end PrimProbe732
end


-- 原模块 Coarse732
section
namespace PrimProbe732
open Finset
noncomputable def sumChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n

lemma coarse (B K : ℝ) (hB : 0 < B) (hK : 0 ≤ K)
    (hinput : ∀ (d : ℕ) (ψ : DirichletCharacter ℂ d), 1 ≤ d → ψ.IsPrimitive →
      ∀ y : ℝ, 2 ≤ y → ‖sumChi ψ y‖ ≤ K * Real.sqrt d * y * Real.log y ^ (-B))
    (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 4 ≤ x) :
    ‖sumChi χ x‖ ≤
      (K * (q:ℝ) * x * (Real.log x / 2) ^ (-B) +
        x * (Real.sqrt (Real.sqrt x))⁻¹) * (q:ℝ)^2 := by
  classical
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hsq : Real.sqrt χ.conductor ≤ (q:ℝ) := by
    have hdqr : (χ.conductor:ℝ) ≤ (q:ℝ) := by exact_mod_cast hdq
    apply (Real.sqrt_le_sqrt hdqr).trans
    exact (Real.sqrt_le_left (show (0:ℝ) ≤ q by positivity)).mpr (by nlinarith)
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx2 : (2:ℝ) ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    norm_num at this ⊢
    exact this
  have hsxsq := Real.sq_sqrt hx0.le
  let s := (Icc 1 ⌊x⌋₊).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ∣ q)
  let C := K * (q:ℝ) * x * (Real.log x / 2)^(-B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsup : ∀ a ∈ s, a ≠ 0 ∧ ∀ p ∈ a.primeFactors, p ∣ q := by
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact ⟨Nat.ne_of_gt (mem_Icc.mp ha).1,hp⟩
  have heq : sumChi χ x = ∑ a ∈ s, χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a) := by
    rw [sumChi, summatory]
    simp only [s, sum_filter, sumChi]
    apply sum_congr rfl
    intro a ha
    split_ifs <;> simp
  have hsmall : ∀ a ∈ s, (a:ℝ) ≤ Real.sqrt x →
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤ C * (a:ℝ)⁻¹ := by
    intro a ha has
    have ha0 : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (hsup a ha).1
    have hy : Real.sqrt x ≤ x / (a:ℝ) := by
      apply (le_div_iff₀ ha0).mpr
      nlinarith [mul_le_mul_of_nonneg_left has hsx.le]
    have hy2 : 2 ≤ x/(a:ℝ) := hsx2.trans hy
    have hly : Real.log x / 2 ≤ Real.log (x/(a:ℝ)) := by
      rw [← Real.log_sqrt hx0.le]
      exact Real.log_le_log hsx hy
    have hpow : Real.log (x/(a:ℝ))^(-B) ≤ (Real.log x/2)^(-B) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hly (by linarith)
    have hh := hinput χ.conductor χ.primitiveCharacter hd χ.primitiveCharacter_isPrimitive (x/a) hy2
    calc
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
          ‖sumChi χ.primitiveCharacter (x/a)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      _ ≤ K * Real.sqrt χ.conductor * (x/(a:ℝ)) * Real.log (x/(a:ℝ))^(-B) := hh
      _ ≤ K * (q:ℝ) * (x/(a:ℝ)) * (Real.log x/2)^(-B) := by
        gcongr
        exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      _ = C * (a:ℝ)⁻¹ := by dsimp [C]; ring
  have hlarge : ∀ a ∈ s,
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤ x * (a:ℝ)⁻¹ := by
    intro a ha
    have ha0 : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (hsup a ha).1
    calc
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
          ‖sumChi χ.primitiveCharacter (x/a)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      _ ≤ x/(a:ℝ) := sum_trivial _ hd _ _ (by positivity)
      _ = x * (a:ℝ)⁻¹ := div_eq_mul_inv ..
  have hm1 : ∑ a ∈ s.filter (fun a : ℕ => (a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹ ≤ (q:ℝ)^2 :=
    reciprocal_mass q hq _ (fun a ha => hsup a (mem_filter.mp ha).1)
  have hm2 : ∑ a ∈ s.filter (fun a : ℕ => ¬(a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹ ≤
      (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 :=
    reciprocal_tail q hq _ x hx0 (fun a ha => hsup a (mem_filter.mp ha).1)
      (fun a ha => lt_of_not_ge (mem_filter.mp ha).2)
  rw [heq]
  calc
    ‖∑ a ∈ s, χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
        ∑ a ∈ s, if (a:ℝ) ≤ Real.sqrt x then C*(a:ℝ)⁻¹ else x*(a:ℝ)⁻¹ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro a ha
      split_ifs with h
      · exact hsmall a ha h
      · exact hlarge a ha
    _ = C * (∑ a ∈ s.filter (fun a : ℕ => (a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹) +
        x * (∑ a ∈ s.filter (fun a : ℕ => ¬(a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹) := by
      rw [sum_ite, mul_sum, mul_sum]
    _ ≤ C * (q:ℝ)^2 + x * ((Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hm1 hC) (mul_le_mul_of_nonneg_left hm2 hx0.le)
    _ = _ := by dsimp [C]; ring

end PrimProbe732
end


-- 原模块 Scalars732
section
namespace PrimProbe732
lemma quarter_root (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

lemma log_power_bound (A x : ℝ) (hA : 0 < A) (hx : 1 ≤ x) :
    Real.log x ^ (3*A) ≤ (12*A)^(3*A) * x^(1/4:ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h12 : 0 < 12*A := by positivity
  have hh := Real.log_le_rpow_div hx0 (inv_pos.mpr h12)
  rw [div_inv_eq_mul] at hh
  calc
    Real.log x ^ (3*A) ≤ (x^((12*A)⁻¹) * (12*A))^(3*A) :=
      Real.rpow_le_rpow (Real.log_nonneg hx) hh (by positivity)
    _ = (12*A)^(3*A) * x^(1/4:ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx0 _) h12.le, ← Real.rpow_mul hx0]
      have hexp : (12*A)⁻¹ * (3*A) = (1/4:ℝ) := by field_simp; ring
      rw [hexp, mul_comm]

lemma log_scale (L B : ℝ) (hL : 0 < L) :
    (L/2)^(-B) = (2:ℝ)^B * L^(-B) := by
  rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

lemma log_qpow (A L : ℝ) (hL : 0 < L) (q k : ℕ) (hq : (q:ℝ) ≤ L^A) :
    (q:ℝ)^k ≤ L^((k:ℝ)*A) := by
  calc
    (q:ℝ)^k ≤ (L^A)^k := by gcongr
    _ = L^((k:ℝ)*A) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; ring

lemma small_scalar (A K x : ℝ) (q : ℕ) (hA : 0 < A) (hK : 0 ≤ K)
    (hx : 2 ≤ x) (hq : (q:ℝ) ≤ Real.log x ^ A) :
    K * (q:ℝ) * x * (Real.log x/2)^(-(4*A)) * (q:ℝ)^2 ≤
      (K * (2:ℝ)^(4*A)) * x * Real.log x ^ (-A) := by
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [log_scale _ _ hL]
  calc
    K * (q:ℝ) * x * ((2:ℝ)^(4*A) * Real.log x^(-(4*A))) * (q:ℝ)^2 =
        K * (2:ℝ)^(4*A) * x * ((q:ℝ)^3 * Real.log x^(-(4*A))) := by ring
    _ ≤ K * (2:ℝ)^(4*A) * x * (Real.log x^(3*A) * Real.log x^(-(4*A))) := by
      have hp := log_qpow A (Real.log x) hL q 3 hq
      norm_num only [Nat.cast_ofNat] at hp
      gcongr
    _ = (K * (2:ℝ)^(4*A)) * x * Real.log x^(-A) := by
      rw [← Real.rpow_add hL]
      ring_nf

lemma tail_scalar (A x : ℝ) (q : ℕ) (hA : 0 < A)
    (hx : 2 ≤ x) (hq : (q:ℝ) ≤ Real.log x ^ A) :
    x * (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 ≤
      (12*A)^(3*A) * x * Real.log x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hroot : 0 < x^(1/4:ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp := log_qpow A (Real.log x) hL q 2 hq
  norm_num only [Nat.cast_ofNat] at hp
  have hh := log_power_bound A x hA (by linarith)
  have hid : Real.log x^(2*A) = Real.log x^(3*A) * Real.log x^(-A) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  rw [quarter_root x hx0.le]
  calc
    x * (x^(1/4:ℝ))⁻¹ * (q:ℝ)^2 ≤ x * (x^(1/4:ℝ))⁻¹ * Real.log x^(2*A) := by gcongr
    _ = x * (x^(1/4:ℝ))⁻¹ * (Real.log x^(3*A) * Real.log x^(-A)) := by rw [hid]
    _ ≤ x * (x^(1/4:ℝ))⁻¹ * (((12*A)^(3*A) * x^(1/4:ℝ)) * Real.log x^(-A)) := by
      gcongr
    _ = (12*A)^(3*A) * x * Real.log x^(-A) := by field_simp

lemma small_endpoint (A x : ℝ) (hA : 0 < A) (hx : 2 ≤ x) (hx4 : x ≤ 4) :
    1 ≤ Real.log 4 ^ A * Real.log x ^ (-A) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : Real.log x ^ A ≤ Real.log 4 ^ A :=
    Real.rpow_le_rpow hL.le (Real.log_le_log (by linarith) hx4) hA.le
  rw [Real.rpow_neg hL.le]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hL A)).mpr (by simpa using hp)

end PrimProbe732
end


-- 原模块 PrimRed732
section
namespace PrimProbe732

/-- The exact frozen PrimRed, with only the two original named inputs. -/
theorem main : ArcsMSPlan.PrimRed := by
  intro hs hm A hA
  obtain ⟨K, hK, hinput⟩ := primitive_bound hs hm (4*A) (by positivity)
  let c₀ := Real.log 4 ^ A
  let c₁ := K * (2:ℝ)^(4*A)
  let c₂ := (12*A)^(3*A)
  have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  refine ⟨c₀+c₁+c₂, ?_⟩
  intro x hx q χ hq hql
  change ‖sumChi χ x‖ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A)
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log x^(-A) := Real.rpow_nonneg hlog.le _
  by_cases hx4 : 4 ≤ x
  · have hh := coarse (4*A) K (by positivity) hK hinput q hq χ x hx4
    calc
      ‖sumChi χ x‖ ≤
          (K*(q:ℝ)*x*(Real.log x/2)^(-(4*A)) + x*(Real.sqrt (Real.sqrt x))⁻¹)*(q:ℝ)^2 := hh
      _ ≤ c₁*x*Real.log x^(-A) + c₂*x*Real.log x^(-A) := by
        rw [add_mul]
        exact add_le_add (small_scalar A K x q hA hK hx hql) (tail_scalar A x q hA hx hql)
      _ = (c₁+c₂)*x*Real.log x^(-A) := by ring
      _ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hpow
  · calc
      ‖sumChi χ x‖ ≤ x := sum_trivial q hq χ x hx0
      _ ≤ c₀*x*Real.log x^(-A) := by
        have hsmall := small_endpoint A x hA hx (le_of_not_ge hx4)
        dsimp [c₀]
        nlinarith [mul_le_mul_of_nonneg_left hsmall hx0]
      _ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hpow

end PrimProbe732
end


-- 原模块 RightLineMC747
section
namespace MSRight747

open ArcsMSCore ArcsMSChain ArcsMSInvL Complex Set

/-- Line 863: continuity on the entire right line, and the uniform bound
provided by the separately frozen FarRight statement (n71). -/
theorem rightLineMC (hfar : FarRight) : RightLineMC := by
  intro q _ χ t α hα
  have hre (v : ℝ) : (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I).re = α := by simp
  have hgt (v : ℝ) : 1 < (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I).re := by
    rw [hre]
    exact hα
  constructor
  · rw [continuous_iff_continuousAt]
    intro v
    have hne : ((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I ≠ 1 := by
      intro he
      have he' := congrArg Complex.re he
      simp only [hre, one_re] at he'
      linarith
    have dL := DirichletCharacter.differentiableAt_LFunction χ
      (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) (Or.inl hne)
    have hnz := (hfar q χ _ (hgt v)).1
    have dc : ContinuousAt (fun z : ℂ => (DirichletCharacter.LFunction χ z)⁻¹)
        (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) :=
      (dL.inv hnz).continuousAt
    have dl : ContinuousAt
        (fun w : ℝ => ((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I) v := by fun_prop
    have cc : ContinuousAt (fun w : ℝ =>
        (DirichletCharacter.LFunction χ
          (((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I))⁻¹) v :=
      ContinuousAt.comp
        (g := fun z : ℂ => (DirichletCharacter.LFunction χ z)⁻¹)
        (f := fun w : ℝ => ((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I) dc dl
    exact cc
  · intro v
    simpa only [invL, hre] using (hfar q χ _ (hgt v)).2

end MSRight747
end


-- 原模块 SmallTAbel754
section
namespace SmallT754
open Complex Finset MeasureTheory

lemma phase_deriv (t u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => (v : ℂ)^(-((t:ℂ)*I)))
      (-((t:ℂ)*I) * (u:ℂ)^(-((t:ℂ)*I)-1)) u := by
  exact (Complex.hasStrictDerivAt_cpow_const (c := -((t:ℂ)*I))
    (by simpa using hu : (u:ℂ) ∈ Complex.slitPlane)).hasDerivAt.comp_ofReal

lemma phase_norm (t u : ℝ) (hu : 0 < u) :
    ‖(u:ℂ)^(-((t:ℂ)*I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

lemma phase_deriv_norm (t u : ℝ) (hu : 0 < u) :
    ‖deriv (fun v : ℝ => (v:ℂ)^(-((t:ℂ)*I))) u‖ = |t| / u := by
  rw [(phase_deriv t u hu).deriv, norm_mul, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [Real.rpow_neg_one, div_eq_mul_inv]

lemma phase_deriv_integrable (t U y : ℝ) (hU : 0 < U) :
    IntegrableOn (deriv (fun v : ℝ => (v:ℂ)^(-((t:ℂ)*I)))) (Set.Icc U y) := by
  have hc : ContinuousOn (fun u : ℝ => -((t:ℂ)*I) * (u:ℂ)^(-((t:ℂ)*I)-1))
      (Set.Icc U y) := by
    apply continuousOn_const.mul
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const u _
      (Or.inr (ne_of_gt (hU.trans_le hu.1)))).continuousWithinAt
  exact (hc.integrableOn_Icc).congr_fun (fun u hu => (phase_deriv t u (hU.trans_le hu.1)).deriv.symm)
    measurableSet_Icc

lemma sum_Icc_zero (c : ℕ → ℂ) (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Icc 1 n, c k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le n), sum_cons, hc, zero_add,
    ← Icc_add_one_left_eq_Ioc]
  rfl

lemma trivial_sum (c : ℕ → ℂ) (hc : ∀ n, 1 ≤ n → ‖c n‖ ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) : ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ ≤ y := by
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, (1:ℝ) := (norm_sum_le _ _).trans
      (sum_le_sum fun n hn => hc n (mem_Icc.mp hn).1)
    _ = (⌊y⌋₊:ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

lemma abel_bound (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (hc : ∀ n, 1 ≤ n → ‖c n‖ ≤ 1) (t U y D : ℝ)
    (hU : 0 < U) (hUy : U ≤ y) (hD : 0 ≤ D)
    (hprefix : ∀ u : ℝ, U ≤ u → u ≤ y →
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ D * u) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n * (n:ℂ)^(-((t:ℂ)*I))‖ ≤
      2 * U + (1 + |t|) * D * y := by
  let f : ℝ → ℂ := fun u => (u:ℂ)^(-((t:ℂ)*I))
  have hn : ∀ u, 0 < u → ‖f u‖ = 1 := phase_norm t
  have hab := sum_mul_eq_sub_sub_integral_mul c hU.le hUy
    (fun u hu => (phase_deriv t u (hU.trans_le hu.1)).differentiableAt)
    (phase_deriv_integrable t U y hU)
  simp_rw [sum_Icc_zero c hc0] at hab
  have hsplit : (∑ n ∈ Icc 1 ⌊y⌋₊, c n * f n) =
      (∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n) + ∑ n ∈ Ioc ⌊U⌋₊ ⌊y⌋₊, f n * c n := by
    simp_rw [mul_comm (f _) (c _)]
    have hs : Icc 1 ⌊y⌋₊ = Icc 1 ⌊U⌋₊ ∪ Ioc ⌊U⌋₊ ⌊y⌋₊ := by
      ext n
      have := Nat.floor_le_floor hUy
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    rw [hs, sum_union]
    exact disjoint_left.mpr (by intro n hn hm; simp only [mem_Icc, mem_Ioc] at *; omega)
  have hlow : ‖∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n‖ ≤ U := by
    apply trivial_sum _ _ U hU.le
    intro n hn1
    rw [norm_mul, hn n (by exact_mod_cast (show 0 < n by omega)), mul_one]
    exact hc n hn1
  have hboundary : ‖f U * ∑ n ∈ Icc 1 ⌊U⌋₊, c n‖ ≤ U := by
    rw [norm_mul, hn U hU, one_mul]
    exact trivial_sum c hc U hU.le
  have htop : ‖f y * ∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ ≤ D*y := by
    rw [norm_mul, hn y (hU.trans_le hUy), one_mul]
    exact hprefix y hUy le_rfl
  have hint : ‖∫ u in Set.Ioc U y, deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤
      (y-U) * (|t| *D) := by
    have hb : ∀ u ∈ Set.Ioc U y, ‖deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ |t| *D := by
      intro u hu
      have hu0 := hU.trans hu.1
      rw [norm_mul, phase_deriv_norm t u hu0]
      calc
        |t|/u * ‖∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ |t|/u * (D*u) :=
          mul_le_mul_of_nonneg_left (hprefix u hu.1.le hu.2) (by positivity)
        _ = |t| *D := by field_simp
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_Ioc_lt_top : volume (Set.Ioc U y) < ⊤) hb
    simpa only [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hUy), mul_comm] using hi
  change ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n * f n‖ ≤ _
  rw [hsplit, hab]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n‖ +
        (‖f y * ∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ +
          ‖f U * ∑ n ∈ Icc 1 ⌊U⌋₊, c n‖ +
          ‖∫ u in Set.Ioc U y, deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖) := by
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ U + (D*y + U + (y-U)*(|t| *D)) := by gcongr
    _ ≤ 2*U + (1+|t|)*D*y := by nlinarith [mul_nonneg hU.le (mul_nonneg (abs_nonneg t) hD)]

end SmallT754
end


-- 原模块 SmallTScalars754
section
namespace SmallT754

lemma log_power_bound (A c X : ℝ) (hA : 0 < A) (hc : 0 < c) (hX : 1 ≤ X) :
    Real.log X ^ A ≤ (A / c)^A * X^c := by
  have hX0 : 0 ≤ X := by linarith
  have hh := Real.log_le_rpow_div hX0 (div_pos hc hA)
  calc
    Real.log X ^ A ≤ (X^(c/A) / (c/A))^A :=
      Real.rpow_le_rpow (Real.log_nonneg hX) hh hA.le
    _ = (A/c)^A * X^c := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hX0 _) (by positivity),
        ← Real.rpow_mul hX0]
      have he : c/A*A = c := by field_simp
      have hi : (c/A)⁻¹ = A/c := by field_simp
      rw [he, hi, mul_comm]

lemma modulus_transfer (A E c L : ℝ) (hc : 0 < c) (hL : 1 ≤ L)
    (hE : 0 ≤ E) (hlarge : c^(-(A+E+1)) ≤ L) :
    L^A ≤ (c*L)^(A+E+1) := by
  have hL0 : 0 < L := by linarith
  have hp : c^(-(A+E+1)) ≤ L^(E+1) := by
    exact hlarge.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1:ℝ) ≤ E+1 by linarith))
  have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hc.le (A+E+1))
  have hi : c^(A+E+1) * c^(-(A+E+1)) = 1 := by
    rw [← Real.rpow_add hc]; simp
  rw [hi] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hL0.le A)
  calc
    L^A = L^A*1 := by ring
    _ ≤ L^A*(c^(A+E+1)*L^(E+1)) := hfinal
    _ = (c*L)^(A+E+1) := by
      rw [Real.mul_rpow hc.le hL0.le]
      calc
        L^A * (c^(A+E+1)*L^(E+1)) = c^(A+E+1) * (L^A*L^(E+1)) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 2; ring

lemma low_scalar (A c X y : ℝ) (hA : 0 < A) (hc : 0 < c) (hX : 1 < X)
    (hy : X^(2*c)/2 ≤ y) :
    2*X^c ≤ (4*(A/c)^A) * y * Real.log X^(-A) := by
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have hU : 0 < X^c := Real.rpow_pos_of_pos hX0 c
  have hp := log_power_bound A c X hA hc hX.le
  have he : X^(2*c) = X^c * X^c := by rw [← Real.rpow_add hX0]; congr 1; ring
  rw [he] at hy
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*X^c by positivity)
  have hk : 0 ≤ (A/c)^A := by positivity
  have hbig : 2*X^c * Real.log X^A ≤ (4*(A/c)^A)*y := by
    nlinarith [mul_le_mul_of_nonneg_left hy hk]
  have hout := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hL.le (-A))
  have hid : Real.log X^A * Real.log X^(-A) = 1 := by rw [← Real.rpow_add hL]; simp
  simpa only [mul_assoc, hid, mul_one] using hout

lemma high_scalar (A E H L y t : ℝ) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hL : 1 ≤ L) (hy : 0 ≤ y) (ht : |t| ≤ L^E) :
    (1+|t|) * (H * L^(-(A+E+1))) * y ≤ (2*H) * y * L^(-A) := by
  have hL0 : 0 < L := by linarith
  have hone : 1 ≤ L^E := Real.one_le_rpow hL hE
  have htt : 1+|t| ≤ 2*L^E := by linarith
  have hp : L^(-A-1) ≤ L^(-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    (1+|t|) * (H * L^(-(A+E+1))) * y ≤ (2*L^E)*(H*L^(-(A+E+1)))*y := by gcongr
    _ = (2*H)*y*L^(-A-1) := by
      calc
        _ = (2*H)*y*(L^E*L^(-(A+E+1))) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
    _ ≤ _ := by gcongr

end SmallT754
end


-- 原模块 SmallT754
section
namespace SmallT754
open ArcsMS ArcsMSCore ArcsMSChain Finset Complex Filter

/-- Line 857, using only the frozen primitive-reduction statement. -/
theorem smallT_strong (hprim : ArcsMSPlan.PrimRed) :
    SWIK → MuPNT → ∀ A α E : ℝ, 0 < A → 0 < α → 0 ≤ E →
      ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        1 ≤ q → (q : ℝ) ≤ Real.log X^A → ∀ t : ℝ, |t| ≤ Real.log X^E →
          ∀ y : ℝ, X^α/2 ≤ y → ‖pre χ t y‖ ≤ K*y*Real.log X^(-A) := by
  intro hsw hmu A α E hA hα hE
  let B : ℝ := A+E+1
  let c : ℝ := α/2
  have hB : 0 < B := by dsimp [B]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C, hC⟩ := hprim hsw hmu B hB
  let H : ℝ := max C 0 * c^(-B)
  have hH : 0 ≤ H := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hc.le _)
  have hevent : ∀ᶠ X : ℝ in atTop,
      2 ≤ X ∧ 1 ≤ Real.log X ∧ c^(-B) ≤ Real.log X ∧ 2 ≤ X^c := by
    filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (c^(-B)),
      (tendsto_rpow_atTop hc).eventually_ge_atTop 2] with X hX hL hlarge hU
    exact ⟨hX,hL,hlarge,hU⟩
  obtain ⟨X1,hX1⟩ := eventually_atTop.mp hevent
  refine ⟨4*(A/c)^A + 2*H, X1, ?_⟩
  intro X hX q χ hq hqL t ht y hy
  obtain ⟨hX2,hL1,hlarge,hU2⟩ := hX1 X hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hU : 0 < X^c := Real.rpow_pos_of_pos hX0 c
  have hpow : X^α = X^c * X^c := by
    rw [← Real.rpow_add hX0]
    congr 1
    dsimp [c]
    ring
  have hUy : X^c ≤ y := by rw [hpow] at hy; nlinarith
  have hy0 : 0 ≤ y := (hU.trans_le hUy).le
  have hlogU : Real.log (X^c) = c * Real.log X := by
    rw [Real.log_rpow hX0]
  have hmod := modulus_transfer A E c (Real.log X) hc hL1 hE hlarge
  let a : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ):ℂ) * χ n
  have ha0 : a 0 = 0 := by simp [a]
  haveI : NeZero q := ⟨by omega⟩
  have ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1 := by
    intro n hn
    dsimp [a]
    rw [norm_mul, Complex.norm_intCast]
    have hm : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact (mul_le_mul hm (χ.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hp : ∀ u : ℝ, X^c ≤ u → u ≤ y →
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, a n‖ ≤ (H * Real.log X^(-B)) * u := by
    intro u hu huy
    have hu2 : 2 ≤ u := hU2.trans hu
    have hu0 : 0 < u := by linarith
    have hlogu : c*Real.log X ≤ Real.log u := by
      rw [← hlogU]
      exact Real.log_le_log hU hu
    have hqu : (q:ℝ) ≤ Real.log u^B := hqL.trans (hmod.trans
      (Real.rpow_le_rpow (mul_nonneg hc.le hL.le) hlogu hB.le))
    have hb := hC u hu2 q χ hq hqu
    have hneg := Real.rpow_le_rpow_of_nonpos (mul_pos hc hL) hlogu (neg_nonpos.mpr hB.le)
    calc
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, a n‖ ≤ C*u*Real.log u^(-B) := hb
      _ ≤ max C 0*u*Real.log u^(-B) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0.le)
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      _ ≤ max C 0*u*(c*Real.log X)^(-B) := by gcongr
      _ = (H*Real.log X^(-B))*u := by
        rw [Real.mul_rpow hc.le hL.le]
        dsimp [H]
        ring
  have hab := abel_bound a ha0 ha t (X^c) y (H*Real.log X^(-B)) hU hUy
    (mul_nonneg hH (Real.rpow_nonneg hL.le _)) hp
  change ‖pre χ t y‖ ≤ _ at hab
  have hlo := low_scalar A c X y hA hc (by linarith) (by
    convert hy using 2
    dsimp [c]
    congr 2
    ring)
  have hhi := high_scalar A E H (Real.log X) y t hE hH hL1 hy0 ht
  calc
    ‖pre χ t y‖ ≤ 2*X^c + (1+|t|)*(H*Real.log X^(-B))*y := hab
    _ ≤ (4*(A/c)^A)*y*Real.log X^(-A) + (2*H)*y*Real.log X^(-A) :=
      add_le_add hlo hhi
    _ = _ := by ring

theorem smallT (hprim : ArcsMSPlan.PrimRed) : ArcsMSChain.SmallT := by
  intro hsw hmu A α E hA hα _hα1 hE
  obtain ⟨K,X1,h⟩ := smallT_strong hprim hsw hmu A α E hA hα hE
  exact ⟨K,X1,fun X hX q χ hq hqL t ht y hy _hyupper => h X hX q χ hq hqL t ht y hy⟩

end SmallT754
end


-- 原模块 AuditMS
section
/-!
Outside audit of Mellin. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditMS

theorem n24 : ArcsMSPlan.PrimRed := PrimProbe732.main
theorem n72 : ArcsMSChain.SmallT := SmallT754.smallT n24
theorem n56 : ArcsMSChain.RightLineMC := MSRight747.rightLineMC n71
theorem n59 : ArcsMSChain.HoloInvL := MSInvHol747.holoInvL
theorem n65 : ArcsMSChain.ParamsMS := ArcsMSParams758.main
theorem n68 : ArcsMSChain.CoreMC := CoreCompRv752.coreMC_of n52 n55 n56 n57 n58 n59 n61 n63 n65
theorem n70 : ArcsMSChain.PartSumHalf := PartSumHalf750.main
theorem n74 : ArcsMSChain.MsttAssembly := MsttAssembly750.main
theorem n7 : ArcsMS.Mstt := Roots748.mstt_root n26 n72 n68 n70 n74
theorem n27 : ArcsMSPlan.Scale := MellinWork721.scale
theorem n28 : ArcsMSPlan.PartSum := MellinWork721.partSum
theorem n29 : ArcsMSPlan.SmoothHarm := MellinWork721.smoothHarm
theorem n30 : ArcsMSPlan.Factor := MellinWork721.factor
theorem n31 : ArcsMSPlan.Rankin := MellinWork721.rankin
theorem n32 : ArcsMSPlan.Assembly := MellinWork721.assembly
theorem n9 : ArcsMS.Mellin := MellinWork721.mellin_of n27 n28 n29 n30 n31 n32
theorem n33 : ArcsMSPlan.MellinPlan := MellinWork721.plan_of n27 n28 n29 n30 n31 n32

end AuditMS
end

#print axioms AuditMS.n7
#print axioms AuditMS.n9
