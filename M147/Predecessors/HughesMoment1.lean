module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 CountT1
section
/-!
T1, the paper line 650 and (eq:count), lines 651-653.
The two named assertions form one closed target `Count.T1`.
The determinant-one condition is the sole condition on the arbitrary `w`.
No nonvanishing, positivity, representation, or counting fact is assumed.
-/

namespace Count

def Representation : Prop :=
  ∀ (rho : ℝ) (P : PositionSet rho) (z : Vec), z ∈ P.points →
    ∀ (w : Vec), det z w = 1 → ∀ (j : ℤ) (z' : Vec),
      z' ∈ P.points → det z z' = j →
        ∃ h : ℤ, z' = j • w + h • z ∧
          (h : ℝ) + (j : ℝ) * r rho z w = tau rho z' / tau rho z

/-- The counting assertion is independent of any choice of companion. -/
def CountBound : Prop :=
  ∀ (rho : ℝ) (P : PositionSet rho) (z : Vec), z ∈ P.points →
    ∀ j : ℤ, (detFiber P z j).card ≤ 16

def T1 : Prop := Representation ∧ CountBound

end Count
end


-- 原模块 T1Proof
section
/-! Proof of the frozen target `Count.T1` (node n4), from the frozen `CountDefs`/`CountT1`.
Representation: h := det z' w, a ring identity using det z w = 1, then linearity of tau
and tau z ≠ 0 (forced by the diagonal ratio bound). CountBound: Bezout gives w; the map
z' ↦ det z' w is injective on the fibre and lands in Icc ⌈c⌉ (⌈c⌉+15), c = 1/16 - j r. -/

namespace Count
namespace T1Pf

theorem smul_mk' (j a b : ℤ) : (j • ((a, b) : Vec)) = (j * a, j * b) := rfl

theorem tau_e1' (rho : ℝ) : tau rho e1 = 1 := by simp [tau, e1]

theorem tau_ne {rho : ℝ} (P : PositionSet rho) {z : Vec} (hz : z ∈ P.points) :
    tau rho z ≠ 0 := by
  intro h0
  have h := (P.ratio_bounds z hz z hz).1
  rw [h0, div_zero] at h
  norm_num at h

theorem vec_rep (z w z' : Vec) (hw : det z w = 1) :
    z' = (det z z') • w + (det z' w) • z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨x, y⟩ := z'
  simp only [det] at hw ⊢
  rw [smul_mk', smul_mk', Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · linear_combination (-x) * hw
  · linear_combination (-y) * hw

theorem tau_lin (rho : ℝ) (j h : ℤ) (w z : Vec) :
    tau rho (j • w + h • z) = (j : ℝ) * tau rho w + (h : ℝ) * tau rho z := by
  obtain ⟨c, d⟩ := w
  obtain ⟨a, b⟩ := z
  rw [smul_mk', smul_mk', Prod.mk_add_mk]
  simp only [tau]
  push_cast
  ring

theorem scalar_rep {rho : ℝ} (P : PositionSet rho) {z : Vec} (hz : z ∈ P.points)
    (w z' : Vec) (hw : det z w = 1) :
    (det z' w : ℝ) + (det z z' : ℝ) * r rho z w = tau rho z' / tau rho z := by
  have hne := tau_ne P hz
  have hv := vec_rep z w z' hw
  have ht : tau rho z' = (det z z' : ℝ) * tau rho w + (det z' w : ℝ) * tau rho z := by
    have := tau_lin rho (det z z') (det z' w) w z
    rw [← hv] at this
    exact this
  rw [ht]
  unfold r
  field_simp
  ring

theorem representation : Representation := by
  intro rho P z hz w hw j z' hz' hj
  subst hj
  exact ⟨det z' w, vec_rep z w z' hw, scalar_rep P hz w z' hw⟩

theorem count_bound : CountBound := by
  intro rho P z hz j
  obtain ⟨w, hw⟩ : ∃ w : Vec, det z w = 1 := by
    refine ⟨(-(Int.gcdB z.1 z.2), Int.gcdA z.1 z.2), ?_⟩
    have h := Int.gcd_eq_gcd_ab z.1 z.2
    have hp : Int.gcd z.1 z.2 = 1 := P.primitive z hz
    rw [hp, Nat.cast_one] at h
    simp only [det]
    linear_combination -h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / 16 - (j : ℝ) * r rho z w := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈c⌉ := ⟨_, rfl⟩
  have key : ∀ z' ∈ detFiber P z j, det z' w ∈ Finset.Icc m (m + 15) := by
    intro z' hz'
    simp only [detFiber, Finset.mem_filter] at hz'
    obtain ⟨hz'P, hj⟩ := hz'
    have hrep := scalar_rep P hz w z' hw
    rw [hj] at hrep
    have hb := P.ratio_bounds z hz z' hz'P
    rw [Finset.mem_Icc]
    constructor
    · rw [hm, Int.ceil_le]
      linarith [hb.1]
    · have h1 : c ≤ (m : ℝ) := by rw [hm]; exact Int.le_ceil c
      have h3 : ((det z' w : ℤ) : ℝ) - (m : ℝ) < 16 := by linarith [hb.2]
      have h4 : det z' w - m < 16 := by exact_mod_cast h3
      omega
  have inj : Set.InjOn (fun z' => det z' w) (detFiber P z j : Set Vec) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, detFiber, Finset.mem_filter] at hx hy
    simp only at hxy
    rw [vec_rep z w x hw, vec_rep z w y hw, hx.2, hy.2, hxy]
  calc (detFiber P z j).card ≤ (Finset.Icc m (m + 15)).card :=
        Finset.card_le_card_of_injOn _ (fun x hx => key x hx) inj
    _ = 16 := by
        rw [Int.card_Icc]
        omega

theorem t1_holds : T1 := ⟨representation, count_bound⟩

end T1Pf
end Count
end


-- 原模块 DirtyT2
section
/-!
# T2 of Dirty (the paper lines 776-784), frozen statements. Imports `DirtyGen` by name.

Every statement is for every `Reg.Setup`, so it holds in particular for the paper's instance, whose matrices
are `Reg.MB D (Dirty.AAAof D good Ψ) St I B` (and the raw and comparison matrices are the same with `Ψ`
replaced by its raw or comparison part). The operator norm enters through `Reg.IsBound`, as in `Reg.Root`.
-/

namespace Dirty

open Reg Matrix

/-- (eq:schur), line 777, the weighted Schur test with the weight `g` of line 776 (`gw`), for every matrix on
`𝔅_B` (in particular `M_B^{St,I}`, `M^raw`, `M^comp`): if every weighted column sum is `≤ cF` and every
weighted row sum is `≤ cBk`, then `‖M‖ ≤ √(cF·cBk)`. With `cF = F`, `cBk = Bk` this is `‖M‖² ≤ F·Bk`. -/
def Schur : Prop :=
  ∀ (D : Setup) (B : ℕ) (M : Matrix (QuadB D B) (QuadB D B) ℂ) (cF cBk : ℝ),
    (∀ t, colW D M t ≤ cF) → (∀ s, rowW D M s ≤ cBk) → IsBound M (Real.sqrt (cF * cBk))

open Classical in
/-- (eq:summands), F part, lines 780-782: for `AAA` of the form (eq:A) and `V_i ≥ 0`, the weighted entry
`|M^{St,I}(s,t)| g(s)/g(t)` equals `|Ψ| ∏_i (J+1)^{-1} ∏_{i∈I} V_i^{-1} ∏_{i∉I} ν_i(b_i)` when the pair is
joined, both states are good and the lift conditions of (eq:lift) hold, and `0` otherwise. The `b_i`,
`i ∉ I`, are the sites of `G \ G'` whose band is not in `I`. -/
def SummandsF : Prop :=
  ∀ (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ), (∀ i, 0 ≤ D.V i) →
    ∀ (St I : Finset (Fin D.K)) (q q' : Quad D),
      ‖MSI D (AAAof D good κ) St I q q'‖ * (gw D q / gw D q') =
        if Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' then
          ‖κ q.1.1 q'.1.1‖ * (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
            ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), nu D p
        else 0

open Classical in
/-- (eq:summands), Bk part (line 782, mirror): `|M^{St,I}(s,t)| g(t)/g(s)` equals
`|Ψ| ∏_i (J+1)^{-1} ∏_{i∈St} V_i^{-1} ∏_{i∉St} ν_i(a_i)` under the same conditions, `0` otherwise. The
`a_i`, `i ∉ St`, are the sites of `G' \ G` whose band is not in `St`. -/
def SummandsBk : Prop :=
  ∀ (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ), (∀ i, 0 ≤ D.V i) →
    ∀ (St I : Finset (Fin D.K)) (q q' : Quad D),
      ‖MSI D (AAAof D good κ) St I q q'‖ * (gw D q' / gw D q) =
        if Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' then
          ‖κ q.1.1 q'.1.1‖ * (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ St, (D.V i)⁻¹) *
            ∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), nu D p
        else 0

/-- Line 784, "these data determine s": for a fixed column `q' = (z',G',E',λ')`, two rows `q₁, q₂` with
nonzero entries in `M^{St,I}` that have the same position `z`, the same omitted sites `G' \ G` (the `a_i`)
and the same arriving sites `G \ G'` (the `b_i`) are equal. No hypothesis on `AAA`. -/
def DetS : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (q₁ q₂ q' : Quad D),
    MSI D AAA St I q₁ q' ≠ 0 → MSI D AAA St I q₂ q' ≠ 0 →
    pos q₁.1.1 = pos q₂.1.1 → grp q'.1.1 \ grp q₁.1.1 = grp q'.1.1 \ grp q₂.1.1 →
    grp q₁.1.1 \ grp q'.1.1 = grp q₂.1.1 \ grp q'.1.1 → q₁ = q₂

/-- Line 784, mirror ("the sum for Bk is the mirror image"): for a fixed row `q`, two columns with nonzero
entries, the same position `z'`, the same omitted sites `G \ G'` and the same arriving sites `G' \ G` are
equal. No hypothesis on `AAA`. -/
def DetT : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (q t₁ t₂ : Quad D),
    MSI D AAA St I q t₁ ≠ 0 → MSI D AAA St I q t₂ ≠ 0 →
    pos t₁.1.1 = pos t₂.1.1 → grp q.1.1 \ grp t₁.1.1 = grp q.1.1 \ grp t₂.1.1 →
    grp t₁.1.1 \ grp q.1.1 = grp t₂.1.1 \ grp q.1.1 → t₁ = t₂

/-- T2 root: the Schur test, both summand identities and both "data determine" claims. -/
def T2 : Prop := Schur ∧ SummandsF ∧ SummandsBk ∧ DetS ∧ DetT

/-- Non-vacuity of T2 on `Reg.tiny` (`K = 1`, `J = 0`, `V = 1`): with every state good and kernel `1`,
the dirty matrix `M_1^{∅,I}` with `I = {0}` (all bands) has a nonzero entry, `V ≥ 0` holds, and the weighted F-summand of that entry
is nonzero. (The paper's instance is exhibited with T3.) -/
def T2NonVac : Prop :=
  (∀ i, 0 ≤ tiny.V i) ∧
  ∃ q q' : QuadB tiny 1,
    MB tiny (AAAof tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 q q' ≠ 0 ∧
    ‖MB tiny (AAAof tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 q q'‖ * (gw tiny q.1 / gw tiny q'.1) ≠ 0

end Dirty
end


-- 原模块 DirtySchur262
section
/-!
Proof of `Dirty.Schur` (node n8, frozen in DirtyT2.lean): the weighted Schur test (eq:schur),
the paper line 777, with the weight `gw` of line 776.

The argument. Write `w = gw` (positive, because every `L p` is nonempty, so `n p ≥ 1`). For a row `s`,
`|(Mx)_s| ≤ ∑_t |M(s,t)| |x_t|`, and by Cauchy–Schwarz with `r_t = |M(s,t)||x_t|`,
`f_t = |M(s,t)| w_t/w_s`, `g_t = |M(s,t)| (w_s/w_t) |x_t|²` (so `r_t² = f_t g_t`),
`|(Mx)_s|² ≤ (∑_t f_t)(∑_t g_t) ≤ cBk ∑_t g_t`. Summing over `s` and exchanging the sums,
`‖Mx‖² ≤ cBk ∑_t |x_t|² ∑_s |M(s,t)| w_s/w_t ≤ cBk cF ‖x‖²`. If the index type is empty both sides
are `0`; otherwise the hypotheses force `cF, cBk ≥ 0`, so `√(cF cBk)² = cF cBk`.
-/

namespace Dirty

open Reg Matrix

/-- The weight of line 776 is positive. -/
theorem gw_pos262 (D : Setup) (q : Quad D) : 0 < gw D q := by
  unfold gw
  apply Finset.prod_pos
  intro p _
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  have h : 0 < n D p := Fintype.card_pos
  exact_mod_cast h

/-- The weighted Schur test for an arbitrary finite index type and positive weight, squared form. -/
theorem weighted_schur262 {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (M : Matrix ι ι ℂ) (cF cBk : ℝ) (hcBk : 0 ≤ cBk)
    (hF : ∀ t, ∑ s, ‖M s t‖ * (w s / w t) ≤ cF)
    (hBk : ∀ s, ∑ t, ‖M s t‖ * (w t / w s) ≤ cBk) (x : ι → ℂ) :
    normSq (M *ᵥ x) ≤ cF * cBk * normSq x := by
  -- the row estimate
  have hrow : ∀ s, ‖(M *ᵥ x) s‖ ^ 2 ≤ cBk * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by
    intro s
    have h1 : ‖(M *ᵥ x) s‖ ≤ ∑ t, ‖M s t‖ * ‖x t‖ := by
      have hmv : (M *ᵥ x) s = ∑ t, M s t * x t := rfl
      rw [hmv]
      refine (norm_sum_le _ _).trans ?_
      exact le_of_eq (Finset.sum_congr rfl (fun t _ => norm_mul _ _))
    have h2 : ‖(M *ᵥ x) s‖ ^ 2 ≤ (∑ t, ‖M s t‖ * ‖x t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ t, ‖M s t‖ * ‖x t‖) ^ 2 ≤
        (∑ t, ‖M s t‖ * (w t / w s)) * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro t _
        exact mul_nonneg (norm_nonneg _) (div_nonneg (hw t).le (hw s).le)
      · intro t _
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (hw s).le (hw t).le))
          (sq_nonneg _)
      · intro t _
        have hs : w s ≠ 0 := (hw s).ne'
        have ht : w t ≠ 0 := (hw t).ne'
        have hr : (w t / w s) * (w s / w t) = 1 := by
          rw [div_mul_div_comm, mul_comm (w t) (w s), div_self (mul_ne_zero hs ht)]
        apply le_of_eq
        calc (‖M s t‖ * ‖x t‖) ^ 2
            = ‖M s t‖ * ‖M s t‖ * ‖x t‖ ^ 2 * ((w t / w s) * (w s / w t)) := by
              rw [hr]; ring
          _ = ‖M s t‖ * (w t / w s) * (‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2) := by ring
    have h4 : (∑ t, ‖M s t‖ * (w t / w s)) * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 ≤
        cBk * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right (hBk s)
      apply Finset.sum_nonneg
      intro t _
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (hw s).le (hw t).le))
        (sq_nonneg _)
    exact h2.trans (h3.trans h4)
  -- sum over the rows and exchange the sums
  have hswap : ∑ s, ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 =
      ∑ t, (∑ s, ‖M s t‖ * (w s / w t)) * ‖x t‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]
  have hcol : ∑ t, (∑ s, ‖M s t‖ * (w s / w t)) * ‖x t‖ ^ 2 ≤ cF * normSq x := by
    unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_right (hF t) (sq_nonneg _)
  calc normSq (M *ᵥ x) = ∑ s, ‖(M *ᵥ x) s‖ ^ 2 := rfl
    _ ≤ ∑ s, cBk * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := Finset.sum_le_sum (fun s _ => hrow s)
    _ = cBk * ∑ s, ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by rw [Finset.mul_sum]
    _ = cBk * ∑ t, (∑ s, ‖M s t‖ * (w s / w t)) * ‖x t‖ ^ 2 := by rw [hswap]
    _ ≤ cBk * (cF * normSq x) := mul_le_mul_of_nonneg_left hcol hcBk
    _ = cF * cBk * normSq x := by ring

/-- `Dirty.Schur` (n8). -/
theorem schur_proof262 : Schur := by
  intro D B M cF cBk hF hBk
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rcases isEmpty_or_nonempty (QuadB D B) with hE | ⟨⟨s0⟩⟩
  · -- empty index type: both sides are `0`
    have h0 : ∀ v : QuadB D B → ℂ, normSq v = 0 := by
      intro v
      unfold normSq
      exact Finset.sum_of_isEmpty _
    rw [h0, h0, mul_zero]
  · have hterm : ∀ s t : QuadB D B, 0 ≤ ‖M s t‖ * (gw D t.1 / gw D s.1) := fun s t =>
      mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos262 D t.1).le (gw_pos262 D s.1).le)
    have hBk0 : 0 ≤ cBk :=
      le_trans (Finset.sum_nonneg (fun t _ => hterm s0 t)) (hBk s0)
    have hterm' : ∀ s t : QuadB D B, 0 ≤ ‖M s t‖ * (gw D s.1 / gw D t.1) := fun s t =>
      mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos262 D s.1).le (gw_pos262 D t.1).le)
    have hF0 : 0 ≤ cF :=
      le_trans (Finset.sum_nonneg (fun s _ => hterm' s s0)) (hF s0)
    have hF' : ∀ t : QuadB D B, ∑ s : QuadB D B, ‖M s t‖ * (gw D s.1 / gw D t.1) ≤ cF := by
      intro t
      have h := hF t
      unfold colW at h
      exact h
    have hBk' : ∀ s : QuadB D B, ∑ t : QuadB D B, ‖M s t‖ * (gw D t.1 / gw D s.1) ≤ cBk := by
      intro s
      have h := hBk s
      unfold rowW at h
      exact h
    have hw : ∀ q : QuadB D B, 0 < gw D q.1 := fun q => gw_pos262 D q.1
    have hmain : normSq (M *ᵥ x) ≤ cF * cBk * normSq x :=
      weighted_schur262 (ι := QuadB D B) (fun q : QuadB D B => gw D q.1) hw M cF cBk hBk0
        hF' hBk' x
    rw [Real.sq_sqrt (mul_nonneg hF0 hBk0)]
    exact hmain

end Dirty
end


-- 原模块 T2LiftLem
section
/-!
Helper lemmas for the frozen T2 pieces `Dirty.SummandsF` (n9), `Dirty.SummandsBk` (n10), `Dirty.DetS` (n11)
and `Dirty.DetT` (n12) of `DirtyT2.lean`. Nothing frozen is restated; every definition used is the frozen one.

* `lift_of_ne` : a nonzero entry of `Reg.MSI` satisfies `Dirty.LiftCond` (every factor of the entry is
 nonzero, and each factor is an indicator of one clause of `LiftCond`).
* `msi_zero_of_not` : the entry of `MSI (AAAof good κ)` vanishes off joined good pairs.
* `msi_norm` : on a joined good pair with `LiftCond` and `V ≥ 0`,
 `‖MSI (AAAof good κ) q q'‖ = c ‖κ‖ a b`, `c = ∏_i (V_i (J+1))⁻¹`, `a = ∏ n_p^{-1/2}` over the sites of
 `G \ G'` with band outside `I`, `b` the same over `G' \ G` with band outside `St`.
* `gw_cross` : under `LiftCond`, `g(q) b = g(q') a` (the sets `(G ∪ E) ⊔ Y` and `(G' ∪ E') ⊔ X` agree).
* `band_prod` : if `G \ H` meets every band in exactly one site, `c a² = (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏ ν(p)`.
-/

namespace Dirty
namespace P263

open Reg

variable {D : Setup}

/-- A nonzero entry of `MSI` satisfies the lift conditions. -/
theorem lift_of_ne {AAA : Matrix (State D) (State D) ℂ} {St I : Finset (Fin D.K)} {q q' : Quad D}
    (h : MSI D AAA St I q q' ≠ 0) : LiftCond D St I q q' := by
  have h3 := right_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  rw [Finset.prod_ne_zero_iff] at h1 h2 h3
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hx := h1 p (Finset.mem_compl.mpr hp)
    by_contra hc
    exact hx (ite_eq_right hc)
  · have hx := h2 p hp
    by_cases hb : D.band p ∈ I
    · rw [ite_eq_left hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)
    · rw [ite_eq_right hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)
  · have hx := h3 p hp
    by_cases hb : D.band p ∈ St
    · rw [ite_eq_left hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)
    · rw [ite_eq_right hb] at hx ⊢
      by_contra hc
      exact hx (ite_eq_right hc)

/-- Off the lift conditions the entry of `MSI` is zero. -/
theorem msi_zero_of_not_lift {AAA : Matrix (State D) (State D) ℂ} {St I : Finset (Fin D.K)}
    {q q' : Quad D} (h : ¬ LiftCond D St I q q') : MSI D AAA St I q q' = 0 := by
  by_contra h0
  exact h (lift_of_ne h0)

/-- Two finsets with the same differences against a third are equal. -/
theorem finset_eq_of_sdiff {α : Type} [DecidableEq α] {A B H : Finset α}
    (h1 : H \ A = H \ B) (h2 : A \ H = B \ H) : A = B := by
  ext p
  constructor
  · intro hA
    by_cases hp : p ∈ H
    · by_contra hB
      have hm : p ∈ H \ B := Finset.mem_sdiff.mpr ⟨hp, hB⟩
      rw [← h1] at hm
      exact (Finset.mem_sdiff.mp hm).2 hA
    · have hm : p ∈ A \ H := Finset.mem_sdiff.mpr ⟨hA, hp⟩
      rw [h2] at hm
      exact (Finset.mem_sdiff.mp hm).1
  · intro hB
    by_cases hp : p ∈ H
    · by_contra hA
      have hm : p ∈ H \ A := Finset.mem_sdiff.mpr ⟨hp, hA⟩
      rw [h1] at hm
      exact (Finset.mem_sdiff.mp hm).2 hB
    · have hm : p ∈ B \ H := Finset.mem_sdiff.mpr ⟨hB, hp⟩
      rw [← h2] at hm
      exact (Finset.mem_sdiff.mp hm).1

/-- Quadruples are equal when their states and their `Option` functions agree. -/
theorem quad_ext {q₁ q₂ : Quad D} (hz : pos q₁.1.1 = pos q₂.1.1) (hG : grp q₁.1.1 = grp q₂.1.1)
    (hf : ∀ p, q₁.1.2 p = q₂.1.2 p) : q₁ = q₂ :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hz hG)) (funext hf))

open Classical in
/-- Off joined good pairs the entry of `MSI (AAAof good κ)` is zero. -/
theorem msi_zero_of_not (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (q q' : Quad D)
    (hA : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1)) :
    MSI D (AAAof D good κ) St I q q' = 0 := by
  have h0 : AAAof D good κ q.1.1 q'.1.1 = 0 := by
    simp only [AAAof]
    exact ite_eq_right hA
  simp only [MSI]
  rw [h0, zero_mul, zero_mul, zero_mul]

/-- The weight `g` is positive. -/
theorem gw_pos (q : Quad D) : 0 < gw D q := by
  unfold gw
  apply Finset.prod_pos
  intro p _
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- `‖n_p^{-1/2}‖ = n_p^{-1/2}` for the complex `ov`. -/
theorem norm_ov (p : D.S) : ‖ov D p‖ = (Real.sqrt (n D p : ℝ))⁻¹ := by
  unfold ov
  exact Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))

open Classical in
/-- The norm of an entry of `MSI (AAAof good κ)` on a joined good pair under the lift conditions. -/
theorem msi_norm (good : State D → Prop) (κ : State D → State D → ℂ) (hV : ∀ i, 0 ≤ D.V i)
    (St I : Finset (Fin D.K)) (q q' : Quad D)
    (hA : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1) (hL : LiftCond D St I q q') :
    ‖MSI D (AAAof D good κ) St I q q'‖ =
      (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) * ‖κ q.1.1 q'.1.1‖ *
      (∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) *
      (∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), (Real.sqrt (n D p : ℝ))⁻¹) := by
  have hc : 0 ≤ ∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg (hV i) (by positivity)))
  have hAAA : AAAof D good κ q.1.1 q'.1.1 =
      ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) * κ q.1.1 q'.1.1 := by
    simp only [AAAof]
    exact ite_eq_left hA
  have e1 : ‖∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ, (if q.1.2 p = q'.1.2 p then (1 : ℂ) else 0)‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro p hp
    rw [ite_eq_left (hL.1 p (Finset.mem_compl.mp hp)), norm_one]
  have e2 : ‖∏ p ∈ grp q.1.1 \ grp q'.1.1,
      (if D.band p ∈ I then (if q'.1.2 p = some (D.line (pos q.1.1) p) then (1 : ℂ) else 0)
        else (if q'.1.2 p = none then ov D p else 0))‖ =
      ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹ := by
    rw [norm_prod, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have hl := hL.2.1 p hp
    by_cases hb : D.band p ∈ I
    · rw [ite_eq_left hb] at hl
      rw [ite_eq_left hb, ite_eq_left hl, ite_eq_right (not_not.mpr hb), norm_one]
    · rw [ite_eq_right hb] at hl
      rw [ite_eq_right hb, ite_eq_left hl, ite_eq_left hb, norm_ov]
  have e3 : ‖∏ p ∈ grp q'.1.1 \ grp q.1.1,
      (if D.band p ∈ St then (if q.1.2 p = some (D.line (pos q'.1.1) p) then (1 : ℂ) else 0)
        else (if q.1.2 p = none then ov D p else 0))‖ =
      ∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), (Real.sqrt (n D p : ℝ))⁻¹ := by
    rw [norm_prod, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have hl := hL.2.2 p hp
    by_cases hb : D.band p ∈ St
    · rw [ite_eq_left hb] at hl
      rw [ite_eq_left hb, ite_eq_left hl, ite_eq_right (not_not.mpr hb), norm_one]
    · rw [ite_eq_right hb] at hl
      rw [ite_eq_right hb, ite_eq_left hl, ite_eq_left hb, norm_ov]
  simp only [MSI]
  rw [norm_mul, norm_mul, norm_mul, e1, e2, e3, hAAA, norm_mul, Complex.norm_of_nonneg hc]
  ring

/-- Under the lift conditions, `g(q) · b = g(q') · a`. -/
theorem gw_cross (St I : Finset (Fin D.K)) (q q' : Quad D) (hL : LiftCond D St I q q') :
    gw D q * ∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St), (Real.sqrt (n D p : ℝ))⁻¹ =
    gw D q' * ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hd1 : Disjoint (grp q.1.1 ∪ exc q)
      ((grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St)) := by
    rw [Finset.disjoint_left]
    intro p hp hpY
    rw [Finset.mem_filter, Finset.mem_sdiff] at hpY
    obtain ⟨⟨hG', hG⟩, hb⟩ := hpY
    have hf := h3 p (Finset.mem_sdiff.mpr ⟨hG', hG⟩)
    rw [ite_eq_right hb] at hf
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hG hp
    · simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hf] at hp
      simp at hp
  have hd2 : Disjoint (grp q'.1.1 ∪ exc q')
      ((grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I)) := by
    rw [Finset.disjoint_left]
    intro p hp hpX
    rw [Finset.mem_filter, Finset.mem_sdiff] at hpX
    obtain ⟨⟨hG, hG'⟩, hb⟩ := hpX
    have hf := h2 p (Finset.mem_sdiff.mpr ⟨hG, hG'⟩)
    rw [ite_eq_right hb] at hf
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hG' hp
    · simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hf] at hp
      simp at hp
  have hU : (grp q.1.1 ∪ exc q) ∪ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St) =
      (grp q'.1.1 ∪ exc q') ∪ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, exc, Finset.mem_univ, true_and]
    by_cases hG : p ∈ grp q.1.1
    · by_cases hG' : p ∈ grp q'.1.1
      · simp [hG, hG']
      · have hf := h2 p (Finset.mem_sdiff.mpr ⟨hG, hG'⟩)
        by_cases hb : D.band p ∈ I
        · rw [ite_eq_left hb] at hf
          simp [hG, hG', hb, hf]
        · rw [ite_eq_right hb] at hf
          simp [hG, hG', hb, hf]
    · by_cases hG' : p ∈ grp q'.1.1
      · have hf := h3 p (Finset.mem_sdiff.mpr ⟨hG', hG⟩)
        by_cases hb : D.band p ∈ St
        · rw [ite_eq_left hb] at hf
          simp [hG, hG', hb, hf]
        · rw [ite_eq_right hb] at hf
          simp [hG, hG', hb, hf]
      · have hf := h1 p (by simp [hG, hG'])
        simp [hG, hG', hf]
  unfold gw
  rw [← Finset.prod_union hd1, ← Finset.prod_union hd2, hU]

/-- If `G` meets band `i` in `J+1` sites and `G ∩ H` in `J`, then `G \ H` meets it in one. -/
theorem band_card (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (i : Fin D.K) :
    ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  have hsub : (G ∩ H).filter (fun p => D.band p = i) ⊆ G.filter (fun p => D.band p = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ H).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, hG i, hJ i]
  omega

/-- `band` maps the sites of `G \ H` with band outside `I` bijectively onto the complement of `I`. -/
theorem prod_compl_band (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (I : Finset (Fin D.K)) :
    ∏ i ∈ Iᶜ, (D.V i)⁻¹ = ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (D.V (D.band p))⁻¹ := by
  symm
  apply Finset.prod_bij (fun p _ => D.band p)
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_compl.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ he
    rw [Finset.mem_filter] at hp₁ hp₂
    have h1 := band_card G H hG hJ (D.band p₁)
    have m1 : p₁ ∈ (G \ H).filter (fun p => D.band p = D.band p₁) :=
      Finset.mem_filter.mpr ⟨hp₁.1, rfl⟩
    have m2 : p₂ ∈ (G \ H).filter (fun p => D.band p = D.band p₁) :=
      Finset.mem_filter.mpr ⟨hp₂.1, he.symm⟩
    exact Finset.card_le_one.mp (le_of_eq h1) p₁ m1 p₂ m2
  · intro i hi
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (band_card G H hG hJ i)
    have hm : p ∈ (G \ H).filter (fun p => D.band p = i) := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [Finset.mem_filter] at hm
    refine ⟨p, ?_, hm.2⟩
    rw [Finset.mem_filter]
    refine ⟨hm.1, ?_⟩
    rw [hm.2]
    exact Finset.mem_compl.mp hi
  · intro p _
    rfl

/-- The band computation: `c a² = (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏ ν(p)` over the sites of `G \ H` outside `I`. -/
theorem band_prod (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (I : Finset (Fin D.K)) :
    (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) *
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) *
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) =
    (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
      ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), nu D p := by
  have hc : (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) =
      (∏ i : Fin D.K, (D.V i)⁻¹) * (((D.J : ℝ) + 1) ^ D.K)⁻¹ := by
    simp_rw [mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hsplit : ∏ i : Fin D.K, (D.V i)⁻¹ = (∏ i ∈ I, (D.V i)⁻¹) * ∏ i ∈ Iᶜ, (D.V i)⁻¹ :=
    (Finset.prod_mul_prod_compl I _).symm
  have hsq : (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) *
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (Real.sqrt (n D p : ℝ))⁻¹) =
      ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), ((n D p : ℝ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hnu : ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), nu D p =
      (∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), (D.V (D.band p))⁻¹) *
        ∏ p ∈ (G \ H).filter (fun p => D.band p ∉ I), ((n D p : ℝ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [nu, mul_inv]
  rw [mul_assoc, hsq, hnu, hc, hsplit, prod_compl_band G H hG hJ I]
  ring

end P263
end Dirty
end


-- 原模块 T2SumFPf
section
/-!
Proof of the frozen `Dirty.SummandsF` (node n9, `DirtyT2.lean`; the paper lines 780-782).

Off joined good pairs `AAAof` is zero, and off `LiftCond` some factor of the entry is zero, so both sides
vanish. On the support, with `c = ∏_i (V_i (J+1))⁻¹ ≥ 0` (here `V ≥ 0` is used), `a` the product of
`n_p^{-1/2}` over the sites of `G \ G'` outside `I` and `b` over `G' \ G` outside `St`:
`‖MSI‖ = c ‖κ‖ a b` (`msi_norm`), `g(q) b = g(q') a` (`gw_cross`), and since a joined pair has exactly one
site of `G \ G'` in each band, `c a² = (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏ ν(b)` (`band_prod`). Hence
`‖MSI‖ g(q) = c ‖κ‖ a (g(q) b) = c a² ‖κ‖ g(q')`, which is the claim after dividing by `g(q') > 0`.
-/

namespace Dirty
namespace P263

open Reg

open Classical in
theorem summandsF_holds : SummandsF := by
  intro D good κ hV St I q q'
  by_cases hA : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1
  · by_cases hL : LiftCond D St I q q'
    · have hc : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' :=
        ⟨hA.1, hA.2.1, hA.2.2, hL⟩
      rw [ite_eq_left hc, mul_div_assoc', div_eq_iff (gw_pos q').ne',
        msi_norm good κ hV St I q q' hA hL]
      have hx := gw_cross St I q q' hL
      have hb := band_prod (grp q.1.1) (grp q'.1.1) q.1.1.2 hA.1 I
      linear_combination
        (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) * ‖κ q.1.1 q'.1.1‖ *
          (∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I),
            (Real.sqrt (n D p : ℝ))⁻¹) * hx +
        ‖κ q.1.1 q'.1.1‖ * gw D q' * hb
    · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
        fun h => hL h.2.2.2
      rw [ite_eq_right hc, msi_zero_of_not_lift hL, norm_zero, zero_mul]
  · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
      fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right hc, msi_zero_of_not good κ St I q q' hA, norm_zero, zero_mul]

end P263
end Dirty
end


-- 原模块 T2SumBkPf
section
/-!
Proof of the frozen `Dirty.SummandsBk` (node n10, `DirtyT2.lean`; the paper line 782, mirror).

As for `SummandsF`, with the roles of the two weights exchanged: on the support
`‖MSI‖ = c ‖κ‖ a b` (`msi_norm`), `g(q) b = g(q') a` (`gw_cross`), and since a joined pair has exactly one
site of `G' \ G` in each band (`Joined` is symmetric in the intersection), `c b² = (J+1)^{-K} ∏_{i∈St} V_i⁻¹
∏ ν(a)` (`band_prod` for `(G', G, St)`). Hence `‖MSI‖ g(q') = c ‖κ‖ b (g(q') a) = c b² ‖κ‖ g(q)`, and the
claim follows after dividing by `g(q) > 0`. Off the support both sides vanish.
-/

namespace Dirty
namespace P263

open Reg

open Classical in
theorem summandsBk_holds : SummandsBk := by
  intro D good κ hV St I q q'
  by_cases hA : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1
  · by_cases hL : LiftCond D St I q q'
    · have hc : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' :=
        ⟨hA.1, hA.2.1, hA.2.2, hL⟩
      rw [ite_eq_left hc, mul_div_assoc', div_eq_iff (gw_pos q).ne',
        msi_norm good κ hV St I q q' hA hL]
      have hx := gw_cross St I q q' hL
      have hJ : ∀ i : Fin D.K,
          ((grp q'.1.1 ∩ grp q.1.1).filter (fun p => D.band p = i)).card = D.J := by
        intro i
        rw [Finset.inter_comm]
        exact hA.1 i
      have hb := band_prod (grp q'.1.1) (grp q.1.1) q'.1.1.2 hJ St
      linear_combination
        (-((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) * ‖κ q.1.1 q'.1.1‖ *
          (∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St),
            (Real.sqrt (n D p : ℝ))⁻¹))) * hx +
        ‖κ q.1.1 q'.1.1‖ * gw D q * hb
    · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
        fun h => hL h.2.2.2
      rw [ite_eq_right hc, msi_zero_of_not_lift hL, norm_zero, zero_mul]
  · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
      fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right hc, msi_zero_of_not good κ St I q q' hA, norm_zero, zero_mul]

end P263
end Dirty
end


-- 原模块 T2DetSPf
section
/-!
Proof of the frozen `Dirty.DetS` (node n11, `DirtyT2.lean`; the paper line 784, "these data determine s").

Fix the column `q' = (z', G', E', λ')`. A nonzero entry `MSI q q'` satisfies `LiftCond` (`lift_of_ne`).
Given two rows `q₁, q₂` with nonzero entries, the same position, the same `G' \ G` and the same `G \ G'`:
* `G₁ = G₂` (`finset_eq_of_sdiff`: on `G'` membership is read off `G' \ G`, off `G'` off `G \ G'`);
* the `Option` functions agree at every site: on `G` both are `none`; on `G' \ G` both are forced by
 `LiftCond` (`some [z']_p` if the band is in `St`, else `none`); off `G ∪ G'` both equal `λ'`.
No hypothesis on `AAA` is used.
-/

namespace Dirty
namespace P263

open Reg

theorem detS_holds : DetS := by
  intro D AAA St I q₁ q₂ q' h1 h2 hz hom harr
  have L1 := lift_of_ne h1
  have L2 := lift_of_ne h2
  have hG : grp q₁.1.1 = grp q₂.1.1 := finset_eq_of_sdiff hom harr
  refine quad_ext hz hG (fun p => ?_)
  by_cases hp : p ∈ grp q₁.1.1
  · have hp2 : p ∈ grp q₂.1.1 := by rw [← hG]; exact hp
    rw [q₁.2 p hp, q₂.2 p hp2]
  · by_cases hp' : p ∈ grp q'.1.1
    · have m1 : p ∈ grp q'.1.1 \ grp q₁.1.1 := Finset.mem_sdiff.mpr ⟨hp', hp⟩
      have m2 : p ∈ grp q'.1.1 \ grp q₂.1.1 := by rw [← hom]; exact m1
      have e1 := L1.2.2 p m1
      have e2 := L2.2.2 p m2
      by_cases hb : D.band p ∈ St
      · rw [ite_eq_left hb] at e1 e2
        rw [e1, e2]
      · rw [ite_eq_right hb] at e1 e2
        rw [e1, e2]
    · have n1 : p ∉ grp q₁.1.1 ∪ grp q'.1.1 := by
        rw [Finset.mem_union]
        exact fun h => h.elim hp hp'
      have n2 : p ∉ grp q₂.1.1 ∪ grp q'.1.1 := by
        rw [← hG]
        exact n1
      rw [L1.1 p n1, L2.1 p n2]

end P263
end Dirty
end


-- 原模块 T2DetTPf
section
/-!
Proof of the frozen `Dirty.DetT` (node n12, `DirtyT2.lean`; the mirror of the paper line 784).

Fix the row `q = (z, G, E, λ)`. Given two columns `t₁, t₂` with nonzero entries `MSI q tₖ`, the same position,
the same `G \ G'` and the same `G' \ G`:
* `G'₁ = G'₂` (`finset_eq_of_sdiff` against `G`);
* the `Option` functions agree at every site: on `G'` both are `none`; on `G \ G'` both are forced by
 `LiftCond` (`some [z]_p` if the band is in `I`, else `none`); off `G ∪ G'` both equal `λ`.
No hypothesis on `AAA` is used.
-/

namespace Dirty
namespace P263

open Reg

theorem detT_holds : DetT := by
  intro D AAA St I q t₁ t₂ h1 h2 hz hom harr
  have L1 := lift_of_ne h1
  have L2 := lift_of_ne h2
  have hG : grp t₁.1.1 = grp t₂.1.1 := finset_eq_of_sdiff hom harr
  refine quad_ext hz hG (fun p => ?_)
  by_cases hp : p ∈ grp t₁.1.1
  · have hp2 : p ∈ grp t₂.1.1 := by rw [← hG]; exact hp
    rw [t₁.2 p hp, t₂.2 p hp2]
  · by_cases hq : p ∈ grp q.1.1
    · have m1 : p ∈ grp q.1.1 \ grp t₁.1.1 := Finset.mem_sdiff.mpr ⟨hq, hp⟩
      have m2 : p ∈ grp q.1.1 \ grp t₂.1.1 := by rw [← hom]; exact m1
      have e1 := L1.2.1 p m1
      have e2 := L2.2.1 p m2
      by_cases hb : D.band p ∈ I
      · rw [ite_eq_left hb] at e1 e2
        rw [e1, e2]
      · rw [ite_eq_right hb] at e1 e2
        rw [e1, e2]
    · have n1 : p ∉ grp q.1.1 ∪ grp t₁.1.1 := by
        rw [Finset.mem_union]
        exact fun h => h.elim hq hp
      have n2 : p ∉ grp q.1.1 ∪ grp t₂.1.1 := by
        rw [← hG]
        exact n1
      rw [← L1.1 p n1, ← L2.1 p n2]

end P263
end Dirty
end


-- 原模块 DirtyT2Root262
section
/-!
The T2 root `Dirty.T2` (node n7, DirtyT2.lean) from its five frozen pieces, taken as hypotheses in this
order: `Schur` (n8), `SummandsF` (n9), `SummandsBk` (n10), `DetS` (n11), `DetT` (n12). Nothing else is
assumed and none of them is reproved here.
-/

namespace Dirty

theorem t2_of (hSchur : Schur) (hSF : SummandsF) (hSBk : SummandsBk) (hDS : DetS) (hDT : DetT) :
    T2 :=
  ⟨hSchur, hSF, hSBk, hDS, hDT⟩

end Dirty
end


-- 原模块 DirtyT3
section
/-!
# T3 of Dirty: the raw bounds of lem:dirty (the paper lines 786-808), frozen statements.
Imports `DirtyDefs` by name. `M^raw = Reg.MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B`.
`good` is any predicate that implies the second test (4.15); the paper's `Good X k = Test1 ∧ Test2` is one,
so each bound holds for the paper's raw matrix (see the statement map for why dropping (4.14) is allowed:
`good ⊆ Test2` is all the proof of lines 800-808 uses). Constants: `C₀ = 16 ηm² ψm`,
`C₁ = 16 ηm² ψm max(1, v₀⁻¹)^K`, `ε = B (J+1)^{-K} + B^K f^{-1/4}`.
-/

namespace Dirty

open Reg Count

/-- Raw, `I = ∅` (line 798): every weighted column sum of `M^raw` is `≤ 16 ηm² ψm`. -/
def RawF0 : Prop :=
  ∀ (X : Data) (k : Kern) (ηm ψm : ℝ) (good : State (setup X) → Prop),
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) →
    ∀ (St : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B),
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St ∅ B) t ≤ 16 * ηm ^ 2 * ψm

/-- Raw, `I ≠ ∅` (lines 800-808): every weighted column sum of `M^raw` is `≤ C₁ ε`. -/
def RawF1 : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ s, good s → Test2 X s) →
    ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ (B : ℕ) (t : QuadB (setup X) B),
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) t ≤
        16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K *
          ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)))

/-- Mirror of `RawF0` (line 787, "mirror"): `St = ∅`, every weighted row sum of `M^raw` is `≤ 16 ηm² ψm`. -/
def RawBk0 : Prop :=
  ∀ (X : Data) (k : Kern) (ηm ψm : ℝ) (good : State (setup X) → Prop),
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) →
    ∀ (I : Finset (Fin X.K)) (B : ℕ) (s : QuadB (setup X) B),
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) ∅ I B) s ≤ 16 * ηm ^ 2 * ψm

/-- Mirror of `RawF1`: `St ≠ ∅`, every weighted row sum of `M^raw` is `≤ C₁ ε`. -/
def RawBk1 : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ s, good s → Test2 X s) →
    ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ (B : ℕ) (s : QuadB (setup X) B),
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) s ≤
        16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K *
          ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)))

/-- T3 root. -/
def T3 : Prop := RawF0 ∧ RawF1 ∧ RawBk0 ∧ RawBk1

/-- Non-vacuity of T3 with `I ≠ ∅`, on the paper's matrix: there are data satisfying every hypothesis of
`RawF1` with `good = Good X k` (both tests), a quadruple `t` whose state is good and has two distinct
omission products (two distinct values of `DZ`, `Z = 1`), and a nonempty `I` with a nonzero weighted
column sum of `M^raw` at `t`. -/
def T3NonVac : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ),
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧
    ∃ (St I : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B), I.Nonempty ∧
      Good X k t.1.1.1 ∧
      (∃ Dd Dd' : ℕ, IsOmission X (grp t.1.1.1) Dd ∧ IsOmission X (grp t.1.1.1) Dd' ∧ Dd ≠ Dd') ∧
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kRaw X k)) St I B) t ≠ 0

end Dirty
end


-- 原模块 Kernel268
section
namespace Dirty.P268
open Reg Count

theorem V_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  unfold Vb
  positivity

theorem env_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  unfold env
  split_ifs with hd hs
  · have hdpos : 0 < (Dd : ℝ) := by linarith [hs.1, hs.2]
    have hscale : |k.d0 / Dd| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hs.2]) hdpos.le)]
      exact (div_le_one hdpos).2 hs.1
    simp only [mul_one, abs_mul]
    calc |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| *
            |k.η ((b : ℝ) / k.Y)| * |k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by gcongr; exact hη _; exact hη _; exact hψ _
      _ = ηm ^ 2 * ψm := by ring
  · simp; positivity
  · simp; positivity

theorem raw_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm := by
  unfold PsiRaw
  split_ifs
  · simpa using env_bound k ηm ψm hη hψ z z' Dd a b
  · simp; exact mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hψ 0))

theorem raw_det (k : Kern) (z z' : Vec) (Dd a b : ℕ)
    (h : PsiRaw k z z' Dd a b ≠ 0) : det z z' = (Dd : ℤ) * ((b : ℤ) - a) := by
  have hd : (Dd : ℤ) ∣ det z z' := by
    by_contra hh
    simp [PsiRaw, env, hh] at h
  have ht : det z z' / Dd = (b : ℤ) - a := by
    by_contra hh
    simp [PsiRaw, hh] at h
  rw [← ht]
  exact (Int.mul_ediv_cancel' hd).symm

theorem det_antisymm (z w : Vec) : det z w = -det w z := by
  unfold det; ring
end Dirty.P268
end


-- 原模块 Choices268
section
namespace Dirty.P268
open Reg
open scoped BigOperators
noncomputable section

theorem joined_symm (D : Setup) (s t : State D) (h : Joined D s t) : Joined D t s := by
  intro i
  change ((grp t ∩ grp s).filter (fun p => D.band p = i)).card = D.J
  rw [Finset.inter_comm]
  exact h i

theorem diff_card (D : Setup) (s t : State D) (h : Joined D s t) (i : Fin D.K) :
    ((grp s \ grp t).filter (fun p => D.band p = i)).card = 1 := by
  have hg := s.2 i
  have hj := h i
  have hh : ((grp s \ grp t).filter (fun p => D.band p = i)) =
      (grp s).filter (fun p => D.band p = i) \
      (grp s ∩ grp t).filter (fun p => D.band p = i) := by
    ext p; simp; tauto
  have he : ((grp s).filter (fun p => D.band p = i)) ∩
      ((grp s ∩ grp t).filter (fun p => D.band p = i)) =
      (grp s ∩ grp t).filter (fun p => D.band p = i) := by
    ext p; simp; tauto
  have hc := Finset.card_sdiff_add_card_inter
    ((grp s).filter (fun p => D.band p = i))
    ((grp s ∩ grp t).filter (fun p => D.band p = i))
  rw [← hh, he] at hc
  change ((grp s).filter (fun p => D.band p = i)).card = D.J + 1 at hg
  omega

noncomputable def diffSite (D : Setup) (s t : State D) (h : Joined D s t) (i : Fin D.K) :
    {p : D.S // p ∈ grp s \ grp t ∧ D.band p = i} := by
  have he : ((grp s \ grp t).filter (fun p => D.band p = i)).Nonempty :=
    Finset.card_pos.1 (by rw [diff_card D s t h i]; omega)
  exact ⟨he.choose, Finset.mem_filter.1 he.choose_spec⟩

abbrev BandChoice (D : Setup) := (i : Fin D.K) → {p : D.S // D.band p = i}
abbrev GroupChoice (D : Setup) (s : State D) :=
  (i : Fin D.K) → {p : D.S // p ∈ grp s ∧ D.band p = i}

noncomputable def arrive (D : Setup) (s t : State D) (h : Joined D s t) : BandChoice D :=
  fun i => ⟨(diffSite D s t h i).1, (diffSite D s t h i).2.2⟩
noncomputable def omitChoice (D : Setup) (s t : State D) (h : Joined D s t) : GroupChoice D t :=
  fun i => ⟨(diffSite D t s (joined_symm D s t h) i).1,
    (Finset.mem_sdiff.1 (diffSite D t s (joined_symm D s t h) i).2.1).1,
    (diffSite D t s (joined_symm D s t h) i).2.2⟩

theorem diff_eq (D : Setup) (s t : State D) (h : Joined D s t) :
    grp s \ grp t = Finset.univ.image (fun i => (arrive D s t h i).1) := by
  ext p
  constructor
  · intro hp
    apply Finset.mem_image.2
    refine ⟨D.band p, Finset.mem_univ _, ?_⟩
    have hone := (diff_card D s t h (D.band p)).le
    have hp' : p ∈ (grp s \ grp t).filter (fun q => D.band q = D.band p) := by simp [hp]
    have hq := (diffSite D s t h (D.band p)).2
    exact Finset.card_le_one.1 hone _ (Finset.mem_filter.2 hq) _ hp'
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact (diffSite D s t h i).2.1

theorem omitChoice_eq (D : Setup) (s t : State D) (h : Joined D s t) :
    grp t \ grp s = Finset.univ.image (fun i => (omitChoice D s t h i).1) :=
  diff_eq D t s (joined_symm D s t h)

theorem group_choice_card (D : Setup) (s : State D) :
    Fintype.card (GroupChoice D s) = (D.J + 1) ^ D.K := by
  rw [Fintype.card_pi]
  have each (i : Fin D.K) : Fintype.card {p : D.S // p ∈ grp s ∧ D.band p = i} = D.J + 1 := by
    let fs := (grp s).filter (fun p => D.band p = i)
    let e : {p : D.S // p ∈ grp s ∧ D.band p = i} ≃ {p : D.S // p ∈ fs} :=
      Equiv.subtypeEquivRight (fun p => by simp [fs])
    have hc : Fintype.card {p : D.S // p ∈ grp s ∧ D.band p = i} = fs.card :=
      (Fintype.card_congr e).trans (Fintype.card_coe fs)
    exact hc.trans (s.2 i)
  simp_rw [each]
  simp
end
end Dirty.P268
end


-- 原模块 Mass268
section
namespace Dirty.P268
open Reg Count
noncomputable section
open Classical

theorem n_site (X : Data) (p : Site X) : n (setup X) p = val p + 1 := by
  haveI : NeZero p.2.1 := ⟨(Finset.mem_filter.1 p.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod p.2.1)) = p.2.1 + 1
  rw [Fintype.card_option, ZMod.card]

theorem nu_nonneg (X : Data) (p : Site X) : 0 ≤ nu (setup X) p := by
  unfold nu
  exact inv_nonneg.2 (mul_nonneg (V_nonneg X _) (Nat.cast_nonneg _))

theorem band_nu_mass (X : Data) (i : Fin (setup X).K) :
    ∑ p : {p : (setup X).S // (setup X).band p = i}, nu (setup X) p.1 ≤ 1 := by
  let e : {p : (setup X).S // (setup X).band p = i} ≃ {p : ℕ // p ∈ P X i} :=
    { toFun := fun p => by
        rcases p with ⟨⟨j, q⟩, hj⟩
        change j = i at hj
        subst j
        exact q
      invFun := fun p => ⟨⟨i, p⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, q⟩, hj⟩; change j = i at hj; subst j; rfl
      right_inv := by intro p; rfl }
  have he : (∑ p : {p : (setup X).S // (setup X).band p = i}, nu (setup X) p.1) =
      ∑ p : {p : ℕ // p ∈ P X i}, (Vb X i * ((p.1 : ℝ) + 1))⁻¹ := by
    symm
    apply Fintype.sum_equiv e.symm
    intro p
    change (Vb X i * ((p.1 : ℝ) + 1))⁻¹ = nu (setup X) ⟨i, p⟩
    change (Vb X i * ((p.1 : ℝ) + 1))⁻¹ =
      (Vb X i * (n (setup X) ⟨i, p⟩ : ℝ))⁻¹
    erw [n_site X ⟨i, p⟩]
    simp only [val, Nat.cast_add, Nat.cast_one]
  rw [he, ← Finset.sum_subtype (P X i) (by simp) (fun p : ℕ => (Vb X i * ((p : ℝ) + 1))⁻¹)]
  by_cases hz : Vb X i = 0
  · simp [hz]
  have hv : 0 < Vb X i := lt_of_le_of_ne (V_nonneg X i) (Ne.symm hz)
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹
      ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos
        rw [mul_inv]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hv.le)
        simpa [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p + 1) hp0).2 (by linarith)
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ = 1 := inv_mul_cancel₀ hz

theorem choice_mass (X : Data) :
    ∑ b : BandChoice (setup X), ∏ i, nu (setup X) (b i).1 ≤ 1 := by
  rw [← Fintype.prod_sum (fun i (p : {p : (setup X).S // (setup X).band p = i}) => nu (setup X) p.1)]
  apply Finset.prod_le_one₀
  · intro i _
    exact Finset.sum_nonneg (fun p _ => nu_nonneg X p.1)
  · intro i _
    exact band_nu_mass X i

theorem arrive_weight (D : Setup) (s t : State D) (h : Joined D s t) :
    ∏ p ∈ grp s \ grp t, nu D p = ∏ i, nu D (arrive D s t h i).1 := by
  rw [diff_eq D s t h]
  rw [Finset.prod_image]
  intro i _ j _ hij
  have hi := (arrive D s t h i).2
  have hj := (arrive D s t h j).2
  change (arrive D s t h i).1 = (arrive D s t h j).1 at hij
  exact hi.symm.trans ((congrArg D.band hij).trans hj)
end
end Dirty.P268
end


-- 原模块 Count268
section
namespace Dirty.P268
open Reg Count
noncomputable section
open Classical

def qstate {D : Setup} {B : ℕ} (q : QuadB D B) : State D := q.1.1.1

theorem entry_support (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (q t : Quad D)
    (h : MSI D (AAAof D good κ) St I q t ≠ 0) :
    Joined D q.1.1 t.1.1 ∧ good q.1.1 ∧ good t.1.1 ∧ κ q.1.1 t.1.1 ≠ 0 := by
  have ha : AAAof D good κ q.1.1 t.1.1 ≠ 0 := by
    intro hh
    simp [MSI, hh] at h
  classical
  unfold AAAof at ha
  split_ifs at ha with hh
  · exact ⟨hh.1, hh.2.1, hh.2.2, fun hz => ha (by rw [hz, mul_zero])⟩
  · exact (ha rfl).elim

abbrev Active (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B) :=
  {q : QuadB D B // MSI D (AAAof D good κ) St I q.1 t.1 ≠ 0}

noncomputable def dataKey (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B)
    (q : Active D good κ St I B t) : GroupChoice D (qstate t) × BandChoice D := by
  have h := (entry_support D good κ St I q.1.1 t.1 q.2).1
  exact ⟨omitChoice D (qstate q.1) (qstate t) h, arrive D (qstate q.1) (qstate t) h⟩

theorem key_diffs (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B)
    (a b : Active D good κ St I B t)
    (hk : dataKey D good κ St I B t a = dataKey D good κ St I B t b) :
    grp (qstate t) \ grp (qstate a.1) = grp (qstate t) \ grp (qstate b.1) ∧
    grp (qstate a.1) \ grp (qstate t) = grp (qstate b.1) \ grp (qstate t) := by
  have ha := (entry_support D good κ St I a.1.1 t.1 a.2).1
  have hb := (entry_support D good κ St I b.1.1 t.1 b.2).1
  constructor
  · rw [omitChoice_eq D (qstate a.1) (qstate t) ha, omitChoice_eq D (qstate b.1) (qstate t) hb]
    exact congrArg (fun x : GroupChoice D (qstate t) => Finset.univ.image (fun i => (x i).1))
      (congrArg Prod.fst hk)
  · rw [diff_eq D (qstate a.1) (qstate t) ha, diff_eq D (qstate b.1) (qstate t) hb]
    exact congrArg (fun x : BandChoice D => Finset.univ.image (fun i => (x i).1))
      (congrArg Prod.snd hk)

theorem key_pos_injective (hS : Dirty.DetS) (D : Setup) (good : State D → Prop)
    (κ : State D → State D → ℂ) (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B)
    (a b : Active D good κ St I B t)
    (hk : dataKey D good κ St I B t a = dataKey D good κ St I B t b)
    (hp : pos (qstate a.1) = pos (qstate b.1)) : a = b := by
  have hs := key_diffs D good κ St I B t a b hk
  apply Subtype.ext
  apply Subtype.ext
  exact hS D (AAAof D good κ) St I a.1.1 b.1.1 t.1 a.2 b.2 hp hs.1 hs.2

theorem fiber_card (h4 : Count.T1) (hS : Dirty.DetS) (X : Data)
    (good : State (setup X) → Prop) (κ : State (setup X) → State (setup X) → ℂ)
    (St I : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B)
    (hdet : ∀ s1 s2 : State (setup X), κ s1 (qstate t) ≠ 0 → κ s2 (qstate t) ≠ 0 →
      grp (qstate t) \ grp s1 = grp (qstate t) \ grp s2 →
      grp s1 \ grp (qstate t) = grp s2 \ grp (qstate t) →
      det (pos (qstate t)).1 (pos s1).1 = det (pos (qstate t)).1 (pos s2).1)
    (c : GroupChoice (setup X) (qstate t) × BandChoice (setup X)) :
    Fintype.card {a : Active (setup X) good κ St I B t // dataKey (setup X) good κ St I B t a = c} ≤ 16 := by
  classical
  let A := Active (setup X) good κ St I B t
  let F := {a : A // dataKey (setup X) good κ St I B t a = c}
  by_cases hn : Nonempty F
  · obtain ⟨a0⟩ := hn
    let j : ℤ := det (pos (qstate t)).1 (pos (qstate a0.1.1)).1
    let target := detFiber X.Zz (pos (qstate t)).1 j
    have hj (a : F) : (pos (qstate a.1.1)).1 ∈ target := by
      apply Finset.mem_filter.2
      refine ⟨(pos (qstate a.1.1)).2, ?_⟩
      have hk : dataKey (setup X) good κ St I B t a.1 = dataKey (setup X) good κ St I B t a0.1 :=
        a.2.trans a0.2.symm
      have hd := key_diffs (setup X) good κ St I B t a.1 a0.1 hk
      exact hdet _ _ (entry_support _ good κ St I _ _ a.1.2).2.2.2
        (entry_support _ good κ St I _ _ a0.1.2).2.2.2 hd.1 hd.2
    let f : F → {z : Vec // z ∈ target} := fun a => ⟨(pos (qstate a.1.1)).1, hj a⟩
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply key_pos_injective hS (setup X) good κ St I B t a.1 b.1
      · exact a.2.trans b.2.symm
      · have hpv : (pos (qstate a.1.1)).1 = (pos (qstate b.1.1)).1 :=
          congrArg (fun z : {z : Vec // z ∈ target} => z.1) hab
        apply Subtype.ext
        exact hpv
    have hcard := Fintype.card_le_of_injective f hinj
    have hc : Fintype.card {z : Vec // z ∈ target} = target.card := Fintype.card_coe _
    rw [hc] at hcard
    exact hcard.trans (h4.2 X.ρ X.Zz (pos (qstate t)).1 (pos (qstate t)).2 j)
  · haveI : IsEmpty F := not_nonempty_iff.1 hn
    change Fintype.card F ≤ 16
    simp
end
end Dirty.P268
end


-- 原模块 Weighted268
section
namespace Dirty.P268
open scoped BigOperators
noncomputable section

theorem fiber_sum_le {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (key : A → C) (f : A → ℝ) (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hf : ∀ a, f a ≤ w (key a))
    (hc : ∀ c, Fintype.card {a : A // key a = c} ≤ 16) :
    ∑ a, f a ≤ 16 * ∑ c, w c := by
  calc ∑ a, f a ≤ ∑ a, w (key a) := Finset.sum_le_sum (fun a _ => hf a)
    _ = ∑ c, ∑ a : {a : A // key a = c}, w (key a.1) :=
      (Fintype.sum_fiberwise key (fun a => w (key a))).symm
    _ = ∑ c, (Fintype.card {a : A // key a = c} : ℝ) * w c := by
      apply Finset.sum_congr rfl
      intro c _
      have he : (∑ a : {a : A // key a = c}, w (key a.1)) =
          ∑ _a : {a : A // key a = c}, w c := by
        apply Finset.sum_congr rfl
        intro a _
        rw [a.2]
      rw [he]
      simp
    _ ≤ ∑ c, 16 * w c := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_right _ (hw c)
      exact_mod_cast hc c
    _ = 16 * ∑ c, w c := (Finset.mul_sum _ _ _).symm
end
end Dirty.P268
end


-- 原模块 Col268
section
namespace Dirty.P268
open Reg Count
noncomputable section
open Classical

theorem col_bound (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS)
    (X : Data) (good : State (setup X) → Prop) (κ : State (setup X) → State (setup X) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hκ : ∀ s t, ‖κ s t‖ ≤ H)
    (hdet : ∀ s1 s2 t : State (setup X), κ s1 t ≠ 0 → κ s2 t ≠ 0 →
      grp t \ grp s1 = grp t \ grp s2 → grp s1 \ grp t = grp s2 \ grp t →
      det (pos t).1 (pos s1).1 = det (pos t).1 (pos s2).1)
    (St : Finset (Fin (setup X).K)) (B : ℕ) (t : QuadB (setup X) B) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good κ) St ∅ B) t ≤ 16 * H := by
  classical
  let D := setup X
  let Q := QuadB D B
  let A := Active D good κ St ∅ B t
  let key : A → GroupChoice D (qstate t) × BandChoice D := dataKey D good κ St ∅ B t
  let N : ℝ := (((X.J : ℝ) + 1) ^ X.K)⁻¹
  let w : BandChoice D → ℝ := fun b => ∏ i, nu D (b i).1
  let term : Q → ℝ := fun q => ‖MSI D (AAAof D good κ) St ∅ q.1 t.1‖ * (gw D q.1 / gw D t.1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hw (b : BandChoice D) : 0 ≤ w b := Finset.prod_nonneg (fun i _ => nu_nonneg X (b i).1)
  have hterm (a : A) : term a.1 ≤ H * N * w (key a).2 := by
    have hJ := (entry_support D good κ St ∅ a.1.1 t.1 a.2).1
    have he := hF D good κ (V_nonneg X) St ∅ a.1.1 t.1
    simp at he
    change ‖MSI D (AAAof D good κ) St ∅ a.1.1 t.1‖ * (gw D a.1.1 / gw D t.1) ≤ _
    rw [he]
    split_ifs with hc
    · erw [arrive_weight D (qstate a.1) (qstate t) hJ]
      change ‖κ (qstate a.1) (qstate t)‖ * N * w (key a).2 ≤ H * N * w (key a).2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ _ _) hN) (hw _)
    · exact mul_nonneg (mul_nonneg hH hN) (hw _)
  have hsum : (∑ q : Q, term q) = ∑ a : A, term a.1 := by
    let fs : Finset Q := Finset.univ.filter (fun q => MSI D (AAAof D good κ) St ∅ q.1 t.1 ≠ 0)
    have hs : (∑ q ∈ fs, term q) = ∑ a : A, term a.1 :=
      Finset.sum_subtype fs (by intro q; simp [fs]) term
    rw [← hs]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hn
    have hz : MSI D (AAAof D good κ) St ∅ q.1 t.1 = 0 := by simpa [fs] using hn
    simp [term, hz]
  have hcard (c : GroupChoice D (qstate t) × BandChoice D) :
      Fintype.card {a : A // key a = c} ≤ 16 :=
    fiber_card h4 hS X good κ St ∅ B t (fun s1 s2 => hdet s1 s2 (qstate t)) c
  have hweight : (∑ c : GroupChoice D (qstate t) × BandChoice D, H * N * w c.2) =
      (Fintype.card (GroupChoice D (qstate t)) : ℝ) * (H * N * ∑ b : BandChoice D, w b) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp <;> ring
  have hmass : ∑ b : BandChoice D, w b ≤ 1 := choice_mass X
  have hcancel : (Fintype.card (GroupChoice D (qstate t)) : ℝ) * N = 1 := by
    rw [group_choice_card]
    dsimp [N, D]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (by positivity : (X.J : ℝ) + 1 ≠ 0))
  change (∑ q : Q, term q) ≤ 16 * H
  rw [hsum]
  calc ∑ a : A, term a.1
      ≤ 16 * ∑ c : GroupChoice D (qstate t) × BandChoice D, H * N * w c.2 :=
        fiber_sum_le key (fun a => term a.1) (fun c => H * N * w c.2)
          (fun c => mul_nonneg (mul_nonneg hH hN) (hw _)) hterm hcard
    _ = 16 * ((Fintype.card (GroupChoice D (qstate t)) : ℝ) * N) * H * ∑ b : BandChoice D, w b := by
      rw [hweight]; ring
    _ ≤ 16 * ((Fintype.card (GroupChoice D (qstate t)) : ℝ) * N) * H * 1 := by
      apply mul_le_mul_of_nonneg_left hmass
      positivity
    _ = 16 * H := by rw [hcancel]; ring
end
end Dirty.P268
end


-- 原模块 Transpose268
section
namespace Dirty.P268
open Reg Count
noncomputable section

theorem common_eq_of_omitted {α : Type*} [DecidableEq α] (S1 S2 T : Finset α)
    (h : T \ S1 = T \ S2) : S1 ∩ T = S2 ∩ T := by
  ext p
  have hh := Finset.ext_iff.1 h p
  simp only [Finset.mem_sdiff, Finset.mem_inter] at hh ⊢
  tauto

theorem raw_det_const (X : Data) (k : Kern) (s1 s2 t : State (setup X))
    (h1 : kRaw X k s1 t ≠ 0) (h2 : kRaw X k s2 t ≠ 0)
    (ho : grp t \ grp s1 = grp t \ grp s2)
    (ha : grp s1 \ grp t = grp s2 \ grp t) :
    det (pos t).1 (pos s1).1 = det (pos t).1 (pos s2).1 := by
  have hd : Dprod X s1 t = Dprod X s2 t := by
    unfold Dprod
    rw [common_eq_of_omitted _ _ _ ho]
  have hao : aprod X s1 t = aprod X s2 t := by unfold aprod; rw [ho]
  have hba : bprod X s1 t = bprod X s2 t := by unfold bprod; rw [ha]
  have e1 := raw_det k (pos s1).1 (pos t).1 _ _ _ h1
  have e2 := raw_det k (pos s2).1 (pos t).1 _ _ _ h2
  rw [hd, hao, hba] at e1
  rw [det_antisymm (pos t).1 (pos s1).1, det_antisymm (pos t).1 (pos s2).1, e1, e2]

theorem raw_flip_det_const (X : Data) (k : Kern) (s1 s2 t : State (setup X))
    (h1 : kRaw X k t s1 ≠ 0) (h2 : kRaw X k t s2 ≠ 0)
    (ho : grp t \ grp s1 = grp t \ grp s2)
    (ha : grp s1 \ grp t = grp s2 \ grp t) :
    det (pos t).1 (pos s1).1 = det (pos t).1 (pos s2).1 := by
  have hd : Dprod X t s1 = Dprod X t s2 := by
    unfold Dprod
    rw [Finset.inter_comm (grp t) (grp s1), Finset.inter_comm (grp t) (grp s2),
      common_eq_of_omitted _ _ _ ho]
  have hao : aprod X t s1 = aprod X t s2 := by unfold aprod; rw [ha]
  have hba : bprod X t s1 = bprod X t s2 := by unfold bprod; rw [ho]
  have e1 := raw_det k (pos t).1 (pos s1).1 _ _ _ h1
  have e2 := raw_det k (pos t).1 (pos s2).1 _ _ _ h2
  rw [hd, hao, hba] at e1
  exact e1.trans e2.symm

theorem AAA_flip (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (s t : State D) : AAAof D good κ s t = AAAof D good (fun a b => κ b a) t s := by
  classical
  unfold AAAof
  have hj : Joined D s t ↔ Joined D t s := ⟨joined_symm D s t, joined_symm D t s⟩
  have hc : (Joined D s t ∧ good s ∧ good t) ↔ (Joined D t s ∧ good t ∧ good s) := by
    rw [hj]; tauto
  simp only [hc]

theorem MSI_flip (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (q t : Quad D) :
    MSI D (AAAof D good κ) St I q t =
      MSI D (AAAof D good (fun a b => κ b a)) I St t q := by
  classical
  unfold MSI
  rw [AAA_flip D good κ q.1.1 t.1.1]
  have hout : (∏ p ∈ (grp q.1.1 ∪ grp t.1.1)ᶜ, if q.1.2 p = t.1.2 p then (1 : ℂ) else 0) =
      ∏ p ∈ (grp t.1.1 ∪ grp q.1.1)ᶜ, if t.1.2 p = q.1.2 p then (1 : ℂ) else 0 := by
    rw [Finset.union_comm]
    apply Finset.prod_congr rfl
    intro p _
    simp only [eq_comm]
  rw [hout]
  ring

theorem row_as_col (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (I : Finset (Fin D.K)) (B : ℕ) (s : QuadB D B) :
    rowW D (MB D (AAAof D good κ) ∅ I B) s =
      colW D (MB D (AAAof D good (fun a b => κ b a)) I ∅ B) s := by
  unfold rowW colW
  apply Finset.sum_congr rfl
  intro t _
  change ‖MSI D (AAAof D good κ) ∅ I s.1 t.1‖ * _ =
    ‖MSI D (AAAof D good (fun a b => κ b a)) I ∅ t.1 s.1‖ * _
  rw [MSI_flip]
end
end Dirty.P268
end


-- 原模块 Raw268
section
namespace Dirty.P268
open Reg Count

theorem rawF0 (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS) : Dirty.RawF0 := by
  intro X k ηm ψm good hη hψ St B t
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hH : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψ0
  have hc := col_bound h4 hF hS X good (kRaw X k) (ηm ^ 2 * ψm) hH
    (fun s t => raw_bound k ηm ψm hη hψ (pos s).1 (pos t).1 _ _ _)
    (fun s1 s2 t => raw_det_const X k s1 s2 t) St B t
  convert hc using 1 <;> ring

theorem rawBk0 (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS) : Dirty.RawBk0 := by
  intro X k ηm ψm good hη hψ I B s
  erw [row_as_col (setup X) good (kRaw X k) I B s]
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hH : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψ0
  have hc := col_bound h4 hF hS X good (fun a b => kRaw X k b a) (ηm ^ 2 * ψm) hH
    (fun s t => raw_bound k ηm ψm hη hψ (pos t).1 (pos s).1 _ _ _)
    (fun s1 s2 t => raw_flip_det_const X k s1 s2 t) I B s
  convert hc using 1 <;> ring
end Dirty.P268
end


-- 原模块 R271Gen
section
/-! Generic facts for the proof of `Dirty.RawF1` (n20):
for joined states `G \ G'` and `G' \ G` meet every band once (line 661), transversals,
and facts about the sites of the paper's instance. -/

namespace Dirty
namespace R271

open Reg Count

section Gen

variable {D : Setup}

/-- If `G` meets every band in `J+1` sites and `G ∩ H` in `J`, then `G \ H` meets every band once. -/
theorem card_sdiff_band (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (i : Fin D.K) :
    ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  have hsub : (G ∩ H).filter (fun p => D.band p = i) ⊆ G.filter (fun p => D.band p = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ H).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, hG i, hJ i]
  omega

/-- Joined states: `G_s \ G_t` meets every band once. -/
theorem card_band_st {s t : State D} (hj : Joined D s t) (i : Fin D.K) :
    ((grp s \ grp t).filter (fun p => D.band p = i)).card = 1 :=
  card_sdiff_band (grp s) (grp t) s.2 hj i

/-- Joined states: `G_t \ G_s` meets every band once. -/
theorem card_band_ts {s t : State D} (hj : Joined D s t) (i : Fin D.K) :
    ((grp t \ grp s).filter (fun p => D.band p = i)).card = 1 :=
  card_sdiff_band (grp t) (grp s) t.2 (fun i => by rw [Finset.inter_comm]; exact hj i) i

/-- A set meeting every band once is the image of a transversal `o` with `band (o i) = i`. -/
theorem exists_transversal (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) :
    ∃ o : Fin D.K → D.S, (∀ i, o i ∈ A ∧ D.band (o i) = i) ∧ A = Finset.univ.image o ∧
      (∀ i, A.filter (fun p => D.band p = i) = {o i}) := by
  have h : ∀ i, ∃ a, A.filter (fun p => D.band p = i) = {a} := fun i => Finset.card_eq_one.1 (hA i)
  choose o ho using h
  have hmem : ∀ i, o i ∈ A ∧ D.band (o i) = i := by
    intro i
    have : o i ∈ A.filter (fun p => D.band p = i) := by rw [ho i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 this
  refine ⟨o, hmem, ?_, ho⟩
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hq
    refine ⟨D.band q, ?_⟩
    have : q ∈ A.filter (fun p => D.band p = D.band q) := Finset.mem_filter.2 ⟨hq, rfl⟩
    rw [ho] at this
    exact (Finset.mem_singleton.1 this).symm
  · rintro ⟨i, rfl⟩
    exact (hmem i).1

/-- A transversal is injective. -/
theorem transversal_inj {o : Fin D.K → D.S} (ho : ∀ i, D.band (o i) = i) : Function.Injective o := by
  intro i j h
  rw [← ho i, ← ho j, h]

end Gen

section Paper

variable {X : Data}

/-- The prime of a site, typed on the sites of `setup X`. -/
noncomputable def vS (q : (setup X).S) : ℕ := val (X := X) q

/-- The band of a site of the paper's instance is its first component. -/
theorem band_eq (q : (setup X).S) : (setup X).band q = q.1 := rfl

/-- Two sites with the same band and the same prime are equal. -/
theorem site_ext {q1 q2 : (setup X).S} (h1 : (setup X).band q1 = (setup X).band q2)
    (h2 : vS q1 = vS q2) : q1 = q2 := by
  obtain ⟨i1, p1, hp1⟩ := q1
  obtain ⟨i2, p2, hp2⟩ := q2
  change i1 = i2 at h1
  change p1 = p2 at h2
  subst h1
  subst h2
  rfl

/-- The prime of a site of band `i` lies in `P_i`. -/
theorem vS_mem {q : (setup X).S} {i : Fin (setup X).K} (h : (setup X).band q = i) :
    vS q ∈ P X i := by
  obtain ⟨i1, p1, hp1⟩ := q
  change i1 = i at h
  subst h
  exact hp1

/-- `BandHyp` gives `p > e^{w_i}` for the prime of every site of band `i`. -/
theorem vS_gt (hB : BandHyp X) (q : (setup X).S) : Real.exp (X.w ((setup X).band q)) < vS q :=
  (hB.1 q.1 q.2.1 (Finset.mem_filter.1 q.2.2).1).2

/-- Every site is a prime. -/
theorem vS_prime (q : (setup X).S) : (vS q).Prime := (Finset.mem_filter.1 q.2.2).2

/-- Disjoint bands make the prime of a site determine the site. -/
theorem vS_injective (hB : BandHyp X) : Function.Injective (vS (X := X)) := by
  intro q1 q2 h
  apply site_ext _ h
  obtain ⟨i1, p1, hp1⟩ := q1
  obtain ⟨i2, p2, hp2⟩ := q2
  change p1 = p2 at h
  subst h
  change i1 = i2
  by_contra hne
  exact Finset.disjoint_left.1 (hB.2 i1 i2 hne) (Finset.mem_filter.1 hp1).1
    (Finset.mem_filter.1 hp2).1

/-- `n_p = p + 1` at every site. -/
theorem n_eq (q : (setup X).S) : n (setup X) q = vS q + 1 := by
  have : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
  unfold n
  rw [show Fintype.card ((setup X).L q) = Fintype.card (Option (ZMod q.2.1)) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_option, ZMod.card]
  rfl

/-- `ν(q) = (V_i (p+1))⁻¹` for a site `q` of band `i` with prime `p`. -/
theorem nu_eq (q : (setup X).S) :
    nu (setup X) q = ((setup X).V ((setup X).band q) * ((vS q : ℝ) + 1))⁻¹ := by
  unfold nu
  rw [n_eq]
  push_cast
  rfl

end Paper

end R271
end Dirty
end


-- 原模块 R271Data
section
/-! The data of a row `s` of a column `t` (the paper lines 661, 800-801):
the tuples `T_f` (`xT`, the `b_i` with `i ∉ I`) and `Z` (`yT`, the `b_i` with `i ∈ I \ {i0}`),
`b = T_f · Z · p_*`, the weight `∏_{i∉I} ν_i(b_i)`, `D` as an omission product of `G'`,
`P = ∏ G' = D a`, the raw support `det(z,z') = D(b-a)` and `|Ψ^raw| ≤ ηm² ψm`.
Everything is stated over `setup X` (indices `Fin (setup X).K`); the frozen `X`-level sets
`TfTuples`, `ZTuples` are reached through the definitional copies `TfS`, `ZS`. -/

namespace Dirty
namespace R271

open Reg Count

variable (X : Data)

/-- The `T_f` tuple of the row `s` of the column `t`: `b_i` for `i ∉ I`, `1` on `I`. -/
noncomputable def xT (I : Finset (Fin (setup X).K)) (s t : State (setup X)) :
    Fin (setup X).K → ℕ := fun i =>
  if i ∈ I then 1 else ∏ q ∈ (grp s \ grp t).filter (fun q => (setup X).band q = i), vS q

/-- The `Z` tuple of the row `s` of the column `t`: `b_i` for `i ∈ I \ {i0}`, `1` elsewhere. -/
noncomputable def yT (I : Finset (Fin (setup X).K)) (i0 : Fin (setup X).K) (s t : State (setup X)) :
    Fin (setup X).K → ℕ :=
  fun i => if i ∈ I ∧ i ≠ i0 then
    ∏ q ∈ (grp s \ grp t).filter (fun q => (setup X).band q = i), vS q else 1

/-- `TfTuples`, typed over `Fin (setup X).K`. -/
noncomputable def TfS (I : Finset (Fin (setup X).K)) : Finset (Fin (setup X).K → ℕ) := TfTuples X I

/-- `ZTuples`, typed over `Fin (setup X).K`. -/
noncomputable def ZS (I : Finset (Fin (setup X).K)) (i0 : Fin (setup X).K) :
    Finset (Fin (setup X).K → ℕ) := ZTuples X I i0

/-- The mass `∏_{i∉I} (V_i (x_i+1))⁻¹` of a `T_f` tuple. -/
noncomputable def wS (I : Finset (Fin (setup X).K)) (x : Fin (setup X).K → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((setup X).V i * ((x i : ℝ) + 1))⁻¹

variable {X}

theorem dprod_def (s t : State (setup X)) : Dprod X s t = ∏ q ∈ grp s ∩ grp t, vS q := rfl
theorem aprod_def (s t : State (setup X)) : aprod X s t = ∏ q ∈ grp t \ grp s, vS q := rfl
theorem bprod_def (s t : State (setup X)) : bprod X s t = ∏ q ∈ grp s \ grp t, vS q := rfl

/-- The transversal `(b_i)` of `G_s \ G_t` for joined states. -/
theorem row_trans {s t : State (setup X)} (hj : Joined (setup X) s t) :
    ∃ bs : Fin (setup X).K → (setup X).S,
      (∀ i, bs i ∈ grp s \ grp t ∧ (setup X).band (bs i) = i) ∧
      grp s \ grp t = Finset.univ.image bs ∧
      (∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :=
  exists_transversal _ (card_band_st hj)

section Trans

variable {I : Finset (Fin (setup X).K)} {s t : State (setup X)} {bs : Fin (setup X).K → (setup X).S}

theorem xT_eq (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i})
    (i : Fin (setup X).K) : xT X I s t i = if i ∈ I then 1 else vS (bs i) := by
  unfold xT
  rw [hfil i, Finset.prod_singleton]

theorem yT_eq (i0 : Fin (setup X).K)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i})
    (i : Fin (setup X).K) : yT X I i0 s t i = if i ∈ I ∧ i ≠ i0 then vS (bs i) else 1 := by
  unfold yT
  rw [hfil i, Finset.prod_singleton]

theorem bprod_eq (hband : ∀ i, (setup X).band (bs i) = i)
    (himg : grp s \ grp t = Finset.univ.image bs) :
    bprod X s t = ∏ i, vS (bs i) := by
  rw [bprod_def, himg, Finset.prod_image (fun a _ b _ h => transversal_inj hband h)]

/-- `b = T_f · Z · p_*` (line 801). -/
theorem b_split (i0 : Fin (setup X).K) (hi0 : i0 ∈ I) (hband : ∀ i, (setup X).band (bs i) = i)
    (himg : grp s \ grp t = Finset.univ.image bs)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    bprod X s t = (∏ i, xT X I s t i) * (∏ i, yT X I i0 s t i) * vS (bs i0) := by
  rw [bprod_eq hband himg]
  have key : ∀ i, vS (bs i) =
      xT X I s t i * yT X I i0 s t i * (if i = i0 then vS (bs i0) else 1) := by
    intro i
    rw [xT_eq hfil, yT_eq i0 hfil]
    by_cases hi : i ∈ I
    · by_cases h0 : i = i0
      · subst h0; simp [hi]
      · simp [hi, h0]
    · have h0 : i ≠ i0 := fun h => hi (h ▸ hi0)
      simp [hi, h0]
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq']
  simp

theorem xT_mem (hband : ∀ i, (setup X).band (bs i) = i)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    xT X I s t ∈ TfS X I := by
  have h : ∀ i : Fin (setup X).K,
      xT X I s t i ∈ (if i ∈ I then ({1} : Finset ℕ) else P X i) := by
    intro i
    rw [xT_eq hfil]
    by_cases hi : i ∈ I
    · simp [hi]
    · simp only [hi, ite_false]
      exact vS_mem (hband i)
  exact Fintype.mem_piFinset.2 h

theorem yT_mem (i0 : Fin (setup X).K) (hband : ∀ i, (setup X).band (bs i) = i)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    yT X I i0 s t ∈ ZS X I i0 := by
  have h : ∀ i : Fin (setup X).K,
      yT X I i0 s t i ∈ (if i ∈ I ∧ i ≠ i0 then P X i else ({1} : Finset ℕ)) := by
    intro i
    rw [yT_eq i0 hfil]
    by_cases hi : i ∈ I ∧ i ≠ i0
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact vS_mem (hband i)
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact Finset.mem_singleton_self 1
  exact Fintype.mem_piFinset.2 h

/-- `∏ Z = ∏` over the sites `b_i`, `i ∈ I \ {i0}`. -/
theorem prod_yT (i0 : Fin (setup X).K) (hband : ∀ i, (setup X).band (bs i) = i)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    ∏ i, yT X I i0 s t i =
      ∏ q ∈ (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ i0)).image bs, vS q := by
  rw [Finset.prod_image (fun a _ b _ h => transversal_inj hband h), Finset.prod_filter]
  exact Finset.prod_congr rfl (fun i _ => yT_eq i0 hfil i)

/-- The weight of (eq:summands): `∏_{b ∈ G \ G', band b ∉ I} ν(b) = ∏_{i ∉ I} (V_i (x_i+1))⁻¹`. -/
theorem weight_eq (hband : ∀ i, (setup X).band (bs i) = i)
    (himg : grp s \ grp t = Finset.univ.image bs)
    (hfil : ∀ i, (grp s \ grp t).filter (fun p => (setup X).band p = i) = {bs i}) :
    ∏ p ∈ (grp s \ grp t).filter (fun p => (setup X).band p ∉ I), nu (setup X) p =
      wS X I (xT X I s t) := by
  rw [himg, Finset.filter_image, Finset.prod_image (fun a _ b _ h => transversal_inj hband h)]
  unfold wS
  have hf : Finset.univ.filter (fun i => (setup X).band (bs i) ∉ I) =
      Finset.univ.filter (fun i => i ∉ I) := by
    apply Finset.filter_congr
    intro i _
    rw [hband i]
  rw [hf]
  apply Finset.prod_congr rfl
  intro i hi
  rw [nu_eq, xT_eq hfil, ite_eq_right (Finset.mem_filter.1 hi).2, hband i]

end Trans

/-- `D` is an omission product of `G'` (line 661: `G ∩ G' = G' \ {a_i}`). -/
theorem dprod_omission {s t : State (setup X)} (hj : Joined (setup X) s t) :
    IsOmission X (grp t) (Dprod X s t) := by
  obtain ⟨as, has, himg, _⟩ := exists_transversal (grp t \ grp s) (card_band_ts hj)
  have hmem : ∀ q, q ∈ grp t \ grp s ↔ ∃ i, as i = q := by
    intro q
    rw [himg]
    simp
  refine ⟨as, fun i => ⟨(Finset.mem_sdiff.1 (has i).1).1, (has i).2⟩, ?_⟩
  have key : grp s ∩ grp t = grp t \ Finset.univ.image as := by
    ext q
    have hq := hmem q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      true_and] at hq ⊢
    rw [← hq]
    tauto
  show Dprod X s t = ∏ q ∈ (grp t \ Finset.univ.image as : Finset (setup X).S), vS q
  rw [dprod_def, key]

/-- `P = ∏ G' = D a` (line 801). -/
theorem prodG_eq (s t : State (setup X)) :
    ∏ q ∈ grp t, vS q = Dprod X s t * aprod X s t := by
  rw [dprod_def, aprod_def, Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]

/-- The raw support (eq:kernel): a nonzero raw entry has `det(z,z') = D (b - a)`. -/
theorem det_eq (k : Kern) {s t : State (setup X)} (hk : kRaw X k s t ≠ 0) :
    det (pos s).1 (pos t).1 =
      (Dprod X s t : ℤ) * ((bprod X s t : ℤ) - (aprod X s t : ℤ)) := by
  unfold kRaw PsiRaw env at hk
  by_cases hd : ((Dprod X s t : ℕ) : ℤ) ∣ det (pos s).1 (pos t).1
  · by_cases he : det (pos s).1 (pos t).1 / (Dprod X s t : ℤ) =
        (bprod X s t : ℤ) - (aprod X s t : ℤ)
    · rw [← he, Int.mul_ediv_cancel' hd]
    · simp [he] at hk
  · simp [hd] at hk

/-- `|Ψ^raw| ≤ ηm² ψm` (eq:kernel: `0 < d_0/D ≤ 1` on the support of the indicator). -/
theorem kRaw_le (k : Kern) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (s t : State (setup X)) : ‖kRaw X k s t‖ ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψm : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  unfold kRaw PsiRaw
  rw [norm_mul]
  have h1 : ‖(if det (pos s).1 (pos t).1 / (Dprod X s t : ℤ) =
      (bprod X s t : ℤ) - (aprod X s t : ℤ) then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have h2 : ‖((env k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t) : ℝ) : ℂ)‖ ≤
      ηm ^ 2 * ψm := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold env
    split_ifs with hd hind
    · have hd0 : 0 < k.d0 := by linarith [hind.1, hind.2]
      have hD : (0 : ℝ) < (Dprod X s t : ℝ) := by linarith [hind.1]
      have hq : |k.d0 / (Dprod X s t : ℝ)| ≤ 1 := by
        rw [abs_of_pos (div_pos hd0 hD)]
        exact (div_le_one hD).2 hind.1
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, mul_one]
      calc |k.d0 / (Dprod X s t : ℝ)| * |k.η ((aprod X s t : ℝ) / k.Y)| *
            |k.η ((bprod X s t : ℝ) / k.Y)| *
            |k.ψ1 (((det (pos s).1 (pos t).1 / (Dprod X s t : ℤ) : ℤ) : ℝ) / k.Y)|
          ≤ 1 * ηm * ηm * ψm := by
            gcongr
            · exact hη _
            · exact hη _
            · exact hψ _
        _ = ηm ^ 2 * ψm := by ring
    · simp only [mul_zero, zero_mul, abs_zero]
      positivity
    · simp only [abs_zero]
      positivity
  calc _ ≤ (ηm ^ 2 * ψm) * 1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ηm ^ 2 * ψm := mul_one _

end R271
end Dirty
end


-- 原模块 R271Summ
section
/-! The weighted entries of `M^raw` through (eq:summands) (`Dirty.SummandsF`,
node n37, taken as a hypothesis): a nonzero weighted entry comes from a joined pair of good states
satisfying the lift conditions with a nonzero raw kernel, and it is at most
`ηm² ψm (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν_i(b_i)`. -/

namespace Dirty
namespace R271

open Reg Count

variable (X : Data) (k : Kern) (good : State (setup X) → Prop) (St I : Finset (Fin (setup X).K))

/-- The weighted entry `|M(s,t)| g(s)/g(t)` of the raw matrix (line 777). -/
noncomputable def summ (q q' : Quad (setup X)) : ℝ :=
  ‖MSI (setup X) (AAAof (setup X) good (kRaw X k)) St I q q'‖ * (gw (setup X) q / gw (setup X) q')

variable {X k good St I}

theorem V_nonneg (i : Fin (setup X).K) : 0 ≤ (setup X).V i := by
  show 0 ≤ ∑ p ∈ P X i, (1 : ℝ) / p
  exact Finset.sum_nonneg (fun p _ => by positivity)

theorem colW_eq (B : ℕ) (t : QuadB (setup X) B) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) t =
      ∑ s : QuadB (setup X) B, summ X k good St I s.1 t.1 := rfl

theorem summ_nonneg (q q' : Quad (setup X)) : 0 ≤ summ X k good St I q q' := by
  unfold summ
  have hg : ∀ q : Quad (setup X), 0 < gw (setup X) q := by
    intro q
    unfold gw
    apply Finset.prod_pos
    intro p _
    apply inv_pos.2
    apply Real.sqrt_pos.2
    exact_mod_cast Fintype.card_pos
  exact mul_nonneg (norm_nonneg _) (div_nonneg (hg q).le (hg q').le)

theorem summ_facts (h37 : SummandsF) {q q' : Quad (setup X)} (h : summ X k good St I q q' ≠ 0) :
    Joined (setup X) q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond (setup X) St I q q' ∧
      kRaw X k q.1.1 q'.1.1 ≠ 0 ∧
      MSI (setup X) (AAAof (setup X) good (kRaw X k)) St I q q' ≠ 0 := by
  have hM : MSI (setup X) (AAAof (setup X) good (kRaw X k)) St I q q' ≠ 0 := by
    intro h0
    apply h
    unfold summ
    rw [h0, norm_zero, zero_mul]
  have e := h37 (setup X) good (kRaw X k) V_nonneg St I q q'
  unfold summ at h
  rw [e] at h
  split_ifs at h with hc
  · refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_, hM⟩
    intro hk
    apply h
    rw [hk, norm_zero]
    ring
  · exact absurd rfl h

theorem summ_le (h37 : SummandsF) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm)
    (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (q q' : Quad (setup X)) :
    summ X k good St I q q' ≤
      ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ * (∏ i ∈ I, ((setup X).V i)⁻¹) *
        ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => (setup X).band p ∉ I), nu (setup X) p := by
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψm : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hc0 : 0 ≤ ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ := by positivity
  have hcI : 0 ≤ ∏ i ∈ I, ((setup X).V i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (V_nonneg i))
  have hW : 0 ≤ ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => (setup X).band p ∉ I),
      nu (setup X) p :=
    Finset.prod_nonneg (fun p _ => inv_nonneg.2 (mul_nonneg (V_nonneg _) (Nat.cast_nonneg _)))
  have e := h37 (setup X) good (kRaw X k) V_nonneg St I q q'
  unfold summ
  rw [e]
  split_ifs
  · apply mul_le_mul_of_nonneg_right _ hW
    apply mul_le_mul_of_nonneg_right _ hcI
    apply mul_le_mul_of_nonneg_right _ hc0
    exact kRaw_le k ηm ψm hη hψ _ _
  · have : 0 ≤ ηm ^ 2 * ψm := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg this hc0) hcI) hW

end R271
end Dirty
end


-- 原模块 RawResidue
section
/-! Prototype. Projective residue step of the paper 802,
in pairwise form: two rows of one column that put the same line at `p*` have `h₁ ≡ h₂ (mod p*)`.
No primitivity of `z` and no explicit `h_*` is needed. -/

namespace Dirty
namespace RawProto

open Reg Count

/-- Equal lines at `p` (DirtyDefs chart) force `p ∣ det z₁ z₂`. -/
theorem lineP_eq_dvd_det (p : ℕ) [Fact p.Prime] (z1 z2 : Vec) (h : lineP p z1 = lineP p z2) :
    (p : ℤ) ∣ det z1 z2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold lineP at h
  simp only [det]
  push_cast
  by_cases h1 : ((z1.2 : ℤ) : ZMod p) = 0 <;> by_cases h2 : ((z2.2 : ℤ) : ZMod p) = 0
  · rw [h1, h2]; ring
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · simp only [h1, h2, ite_false, Option.some.injEq] at h
    have e : (z1.1 : ZMod p) * (z2.2 : ZMod p) = (z2.1 : ZMod p) * (z1.2 : ZMod p) := by
      calc (z1.1 : ZMod p) * (z2.2 : ZMod p)
          = ((z1.1 : ZMod p) * (z1.2 : ZMod p)⁻¹) * (z1.2 : ZMod p) * (z2.2 : ZMod p) := by
            rw [mul_assoc (z1.1 : ZMod p), inv_mul_cancel₀ h1, mul_one]
        _ = ((z2.1 : ZMod p) * (z2.2 : ZMod p)⁻¹) * (z1.2 : ZMod p) * (z2.2 : ZMod p) := by rw [h]
        _ = (z2.1 : ZMod p) * (z1.2 : ZMod p) := by
            rw [mul_assoc, mul_assoc, mul_comm (z1.2 : ZMod p), ← mul_assoc ((z2.2 : ZMod p)⁻¹),
              inv_mul_cancel₀ h2, one_mul]
    linear_combination e

/-- With `det z' w = 1`, `zₖ = jₖ w + hₖ z'`, `jₖ ≡ P (mod p)` and `p ∤ P`, `p ∣ det z₁ z₂` forces
`p ∣ h₁ - h₂`. -/
theorem residue (p : ℕ) (hp : p.Prime) (z' w z1 z2 : Vec) (j1 j2 h1 h2 P : ℤ)
    (hw : det z' w = 1) (hz1 : z1 = j1 • w + h1 • z') (hz2 : z2 = j2 • w + h2 • z')
    (hd : (p : ℤ) ∣ det z1 z2) (hj1 : (p : ℤ) ∣ j1 - P) (hj2 : (p : ℤ) ∣ j2 - P)
    (hP : ¬ (p : ℤ) ∣ P) : (p : ℤ) ∣ h1 - h2 := by
  have key : det z1 z2 = h1 * j2 - j1 * h2 := by
    subst hz1 hz2
    obtain ⟨a, b⟩ := z'
    obtain ⟨c, d⟩ := w
    simp only [det, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hw ⊢
    linear_combination (h1 * j2 - j1 * h2) * hw
  have h3 : (p : ℤ) ∣ P * (h1 - h2) := by
    have e : P * (h1 - h2) = det z1 z2 - h1 * (j2 - P) + h2 * (j1 - P) := by rw [key]; ring
    rw [e]
    exact dvd_add (dvd_sub hd (dvd_mul_of_dvd_right hj2 _)) (dvd_mul_of_dvd_right hj1 _)
  rcases Int.Prime.dvd_mul' hp h3 with h | h
  · exact absurd h hP
  · exact h

/-- The residue step against the frozen chart: same line at `p` ⇒ `h₁ ≡ h₂ (mod p)`. -/
theorem residue_line (p : ℕ) (hp : p.Prime) (z' w z1 z2 : Vec) (j1 j2 h1 h2 P : ℤ)
    (hw : det z' w = 1) (hz1 : z1 = j1 • w + h1 • z') (hz2 : z2 = j2 • w + h2 • z')
    (hl : lineP p z1 = lineP p z2) (hj1 : (p : ℤ) ∣ j1 - P) (hj2 : (p : ℤ) ∣ j2 - P)
    (hP : ¬ (p : ℤ) ∣ P) : (p : ℤ) ∣ h1 - h2 := by
  have : Fact p.Prime := ⟨hp⟩
  exact residue p hp z' w z1 z2 j1 j2 h1 h2 P hw hz1 hz2 (lineP_eq_dvd_det p z1 z2 hl) hj1 hj2 hP

end RawProto
end Dirty
end


-- 原模块 RawSep
section
/-! Prototype. Separation step of the paper 803-806 in
pairwise form: two integers `X₁ = D₁Z₁`, `X₂ = D₂Z₂` whose positions satisfy the ratio window and
whose `h` agree mod `p*` coincide, when (eq:sep) holds at this `T_f`. Stated against the frozen
`Dirty.Test2`. Uses `p* > e^{w_{i*}}` and nothing else from the bands. -/

namespace Dirty
namespace RawProto

open Reg Count

/-- `‖y‖ ≤ |y - m|` for every integer `m`. -/
theorem dZ_le (y : ℝ) (m : ℤ) : dZ y ≤ |y - m| := round_le y m

/-- Real core: two ratio windows `hₖ + (P - Xₖ p T) r ∈ [1/16, 16]` with `p ∣ h₁ - h₂` give
`‖(X₁-X₂) T r‖ ≤ 255/(16 p) < 100 e^{-w}` when `p > e^w`; so separation forces `X₁ = X₂`. -/
theorem sep_core (r w : ℝ) (p : ℕ) (P T X1 X2 h1 h2 : ℤ) (hp : Real.exp w < p)
    (hb1 : (1 : ℝ) / 16 ≤ h1 + ((P - X1 * p * T : ℤ) : ℝ) * r ∧
      (h1 : ℝ) + ((P - X1 * p * T : ℤ) : ℝ) * r ≤ 16)
    (hb2 : (1 : ℝ) / 16 ≤ h2 + ((P - X2 * p * T : ℤ) : ℝ) * r ∧
      (h2 : ℝ) + ((P - X2 * p * T : ℤ) : ℝ) * r ≤ 16)
    (hdiv : (p : ℤ) ∣ h1 - h2)
    (hsep : X1 ≠ X2 → 100 * Real.exp (-w) ≤ dZ (((X1 - X2 : ℤ) : ℝ) * T * r)) : X1 = X2 := by
  by_contra hne
  have hs := hsep hne
  obtain ⟨m, hm⟩ := hdiv
  have hpos : (0 : ℝ) < p := lt_trans (Real.exp_pos w) hp
  have hm' : (h1 : ℝ) - h2 = p * m := by exact_mod_cast hm
  have e : (p : ℝ) * (((X1 - X2 : ℤ) : ℝ) * T * r - m) =
      -((h1 + ((P - X1 * p * T : ℤ) : ℝ) * r) - (h2 + ((P - X2 * p * T : ℤ) : ℝ) * r)) := by
    push_cast
    linear_combination hm'
  have hdiff : |(p : ℝ) * (((X1 - X2 : ℤ) : ℝ) * T * r - m)| ≤ 255 / 16 := by
    rw [e, abs_neg, abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  have h3 : dZ (((X1 - X2 : ℤ) : ℝ) * T * r) ≤ 255 / 16 / p := by
    calc dZ _ ≤ |((X1 - X2 : ℤ) : ℝ) * T * r - m| := dZ_le _ m
      _ = |(p : ℝ) * (((X1 - X2 : ℤ) : ℝ) * T * r - m)| / p := by
          rw [abs_mul, abs_of_pos hpos]; field_simp
      _ ≤ 255 / 16 / p := by gcongr
  have h4 : 255 / 16 / (p : ℝ) < 100 * Real.exp (-w) := by
    rw [div_lt_iff₀ hpos, Real.exp_neg]
    have hinv : 0 < (Real.exp w)⁻¹ := inv_pos.2 (Real.exp_pos w)
    have h5 : (Real.exp w)⁻¹ * Real.exp w = 1 := inv_mul_cancel₀ (Real.exp_pos w).ne'
    have h6 : (Real.exp w)⁻¹ * Real.exp w < (Real.exp w)⁻¹ * p := mul_lt_mul_of_pos_left hp hinv
    nlinarith
  linarith

/-- "A good state allows at most one integer `DZ` in each residue window" (line 805), against the
frozen `Test2`: for a state satisfying `Test2` and nonempty `I` there is an exceptional set of the
frozen weight such that, for every `T_f`-tuple `x` outside it, every prime `p > e^{w_{i*}}`, every `P`
and all omission products `D₁, D₂` and `Z`-tuples `y₁, y₂`, two ratio windows with `h₁ ≡ h₂ (mod p)`
force `D₁ ∏ y₁ = D₂ ∏ y₂`. -/
theorem sep_window (X : Data) (t : State (setup X)) (h2 : Test2 X t)
    (I : Finset (Fin X.K)) (hI : I.Nonempty) :
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E → ∀ p : ℕ, Real.exp (X.w (I.max' hI)) < p →
        ∀ (P h1 h2 : ℤ) (Dd1 Dd2 : ℕ) (y1 y2 : Fin X.K → ℕ),
          IsOmission X (grp t) Dd1 → IsOmission X (grp t) Dd2 →
          y1 ∈ ZTuples X I (I.max' hI) → y2 ∈ ZTuples X I (I.max' hI) →
          ((1 : ℝ) / 16 ≤ h1 + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ∧
            (h1 : ℝ) + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ≤ 16) →
          ((1 : ℝ) / 16 ≤ h2 + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ∧
            (h2 : ℝ) + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ≤ 16) →
          (p : ℤ) ∣ h1 - h2 → Dd1 * ∏ i, y1 i = Dd2 * ∏ i, y2 i := by
  obtain ⟨E, hEsub, hEw, hE⟩ := h2 I hI
  refine ⟨E, hEsub, hEw, ?_⟩
  intro x hx hxE p hp P h1 h2 Dd1 Dd2 y1 y2 hD1 hD2 hy1 hy2 hb1 hb2 hdiv
  have key := sep_core (rz X t) (X.w (I.max' hI)) p P ((∏ i, x i : ℕ) : ℤ)
    ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) h1 h2 hp hb1 hb2 hdiv
    (by
      intro hne
      have hne' : Dd1 * ∏ i, y1 i ≠ Dd2 * ∏ i, y2 i := fun h => hne (by rw [h])
      have := hE x hx hxE Dd1 Dd2 hD1 hD2 y1 hy1 y2 hy2 hne'
      simpa [Int.cast_sub, Int.cast_natCast] using this)
  exact_mod_cast key

end RawProto
end Dirty
end


-- 原模块 RawFactor
section
/-! Prototype. Unique-factorization split of line 806:
the integer `DZ` fixes `D` (the common sites `G ∩ G'`, hence the omission) and `Z` (the promoted
sites of the bands `I \ {i*}`), because the primes of `D` lie in `G'` and those of `Z` in `E'`,
which is disjoint from `G'`. Uses only the disjointness of the bands (through injectivity of
`val`); primality comes from the definition of the sites. -/

namespace Dirty
namespace RawProto

open Reg Count

/-- Disjoint bands make the prime of a site determine the site. -/
theorem val_injective (X : Data) (hB : BandHyp X) : Function.Injective (val (X := X)) := by
  rintro ⟨i1, p1, hp1⟩ ⟨i2, p2, hp2⟩ h
  simp only [val] at h
  subst h
  have hi : i1 = i2 := by
    by_contra hne
    exact Finset.disjoint_left.1 (hB.2 i1 i2 hne) (Finset.mem_filter.1 hp1).1
      (Finset.mem_filter.1 hp2).1
  subst hi
  rfl

/-- Every site is a prime. -/
theorem val_prime (X : Data) (q : Site X) : (val q).Prime := (Finset.mem_filter.1 q.2.2).2

/-- A product of distinct primes determines its set (generic). -/
theorem prod_inj {α : Type*} [DecidableEq α] (v : α → ℕ) (S1 S2 : Finset α)
    (hinj : Function.Injective v) (hpr : ∀ q, (v q).Prime)
    (h : ∏ q ∈ S1, v q = ∏ q ∈ S2, v q) : S1 = S2 := by
  have e : ∀ S : Finset α, (∏ q ∈ S, v q).primeFactors = S.image v := by
    intro S
    have : ∏ q ∈ S, v q = ∏ x ∈ S.image v, x := by
      rw [Finset.prod_image (fun a _ b _ hab => hinj hab)]
    rw [this, Nat.primeFactors_prod]
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp
    exact hpr q
  have himg : S1.image v = S2.image v := by rw [← e S1, ← e S2, h]
  exact Finset.image_injective hinj himg

/-- Splitting a set `C ∪ Z` with `C ⊆ A` and `Z` disjoint from `A` (generic). -/
theorem split_eq {α : Type*} [DecidableEq α] (A C1 C2 Z1 Z2 : Finset α)
    (hC1 : C1 ⊆ A) (hC2 : C2 ⊆ A) (hZ1 : Disjoint Z1 A) (hZ2 : Disjoint Z2 A)
    (h : C1 ∪ Z1 = C2 ∪ Z2) : C1 = C2 ∧ Z1 = Z2 := by
  have eC : ∀ C Z : Finset α, C ⊆ A → Disjoint Z A → (C ∪ Z) ∩ A = C := by
    intro C Z hC hZ
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hC,
      Finset.disjoint_iff_inter_eq_empty.1 hZ, Finset.union_empty]
  have eZ : ∀ C Z : Finset α, C ⊆ A → Disjoint Z A → (C ∪ Z) \ A = Z := by
    intro C Z hC hZ
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hC, Finset.empty_union,
      Finset.sdiff_eq_self_of_disjoint hZ]
  exact ⟨by rw [← eC C1 Z1 hC1 hZ1, ← eC C2 Z2 hC2 hZ2, h],
    by rw [← eZ C1 Z1 hC1 hZ1, ← eZ C2 Z2 hC2 hZ2, h]⟩

/-- Line 806 against the frozen sites: if `D₁Z₁ = D₂Z₂` where `Dₖ = ∏_{Cₖ} val`, `Cₖ ⊆ A` (for the paper
`Cₖ = G ∩ G'`, `A = G'`) and `Zₖ = ∏_{Sₖ} val` with `Sₖ` disjoint from `A` (`Sₖ ⊆ E'`), then `C₁ = C₂`
and `S₁ = S₂`. -/
theorem dz_split (X : Data) (hB : BandHyp X) (A C1 C2 S1 S2 : Finset (Site X))
    (hC1 : C1 ⊆ A) (hC2 : C2 ⊆ A) (hS1 : Disjoint S1 A) (hS2 : Disjoint S2 A)
    (h : (∏ q ∈ C1, val q) * (∏ q ∈ S1, val q) = (∏ q ∈ C2, val q) * (∏ q ∈ S2, val q)) :
    C1 = C2 ∧ S1 = S2 := by
  have d1 : Disjoint C1 S1 := Finset.disjoint_of_subset_left hC1 hS1.symm
  have d2 : Disjoint C2 S2 := Finset.disjoint_of_subset_left hC2 hS2.symm
  rw [← Finset.prod_union d1, ← Finset.prod_union d2] at h
  exact split_eq A C1 C2 S1 S2 hC1 hC2 hS1 hS2
    (prod_inj (val (X := X)) _ _ (val_injective X hB) (val_prime X) h)

/-- The same for the frozen `Dprod`: two rows `s₁, s₂` of one column `t` with
`Dprod s₁ t · Z₁ = Dprod s₂ t · Z₂` (`Zₖ` supported off `G'`) have the same common sites. -/
theorem dprod_split (X : Data) (hB : BandHyp X) (s1 s2 t : State (setup X))
    (S1 S2 : Finset (Site X)) (hS1 : Disjoint S1 (grp t)) (hS2 : Disjoint S2 (grp t))
    (h : Dprod X s1 t * (∏ q ∈ S1, val q) = Dprod X s2 t * (∏ q ∈ S2, val q)) :
    grp s1 ∩ grp t = grp s2 ∩ grp t ∧ S1 = S2 :=
  dz_split X hB (grp t) _ _ S1 S2 Finset.inter_subset_right Finset.inter_subset_right hS1 hS2 h

/-- `p* ∤ P`: a site outside `G'` does not divide `∏ G'` (line 801, "because `E' ∩ G' = ∅`"). -/
theorem not_dvd_prod (X : Data) (hB : BandHyp X) (A : Finset (Site X)) (q : Site X) (hq : q ∉ A) :
    ¬ (val q ∣ ∏ r ∈ A, val r) := by
  intro hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff (val_prime X q).prime _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq (val_prime X q) (val_prime X r)).1 hqr
  exact hq (val_injective X hB this ▸ hr)

end RawProto
end Dirty
end


-- 原模块 R271Sep
section
/-! Lines 801-806 for two rows of one column: if the column state passes
(eq:sep) at the tuple `T_f` (it is outside the exceptional set `E` of `Test2`), two rows with the
same `T_f` tuple and the same `p_* = b_{i_*}` have the same omitted sites `G' \ G` and the same
arriving sites `G \ G'`. Steps: representation `z = j w + h z'` (T1, n4), residue `p_* | h₁ - h₂`
(RawResidue), separation `D₁Z₁ = D₂Z₂` (RawSep, against the frozen `Test2`), unique factorization
(RawFactor's generic `prod_inj`, `split_eq`). -/

namespace Dirty
namespace R271

open Reg Count

variable {X : Data}

/-- The separation property that `Test2` gives outside its exceptional set `E` (RawSep), over
`setup X`. -/
def SepProp (X : Data) (I : Finset (Fin (setup X).K)) (hI : I.Nonempty) (t : State (setup X))
    (E : Finset (Fin (setup X).K → ℕ)) : Prop :=
  ∀ x ∈ TfS X I, x ∉ E → ∀ p : ℕ, Real.exp (X.w (I.max' hI)) < p →
    ∀ (P h1 h2 : ℤ) (Dd1 Dd2 : ℕ) (y1 y2 : Fin (setup X).K → ℕ),
      IsOmission X (grp t) Dd1 → IsOmission X (grp t) Dd2 →
      y1 ∈ ZS X I (I.max' hI) → y2 ∈ ZS X I (I.max' hI) →
      ((1 : ℝ) / 16 ≤ h1 + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ∧
        (h1 : ℝ) + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ≤ 16) →
      ((1 : ℝ) / 16 ≤ h2 + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ∧
        (h2 : ℝ) + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
          * rz X t ≤ 16) →
      (p : ℤ) ∣ h1 - h2 → Dd1 * ∏ i, y1 i = Dd2 * ∏ i, y2 i

/-- `Test2` at the column state gives the exceptional set with its weight bound and `SepProp`. -/
theorem sepS (t : State (setup X)) (h2 : Test2 X t) (I : Finset (Fin (setup X).K))
    (hI : I.Nonempty) :
    ∃ E ⊆ TfS X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * (setup X).V i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧ SepProp X I hI t E := by
  obtain ⟨E, hEsub, hEw, hE⟩ := RawProto.sep_window X t h2 I hI
  exact ⟨E, hEsub, hEw, hE⟩

/-- A site outside `A` does not divide `∏ A` (disjoint bands). -/
theorem not_dvd_prodS (hB : BandHyp X) (A : Finset (setup X).S) (q : (setup X).S) (hq : q ∉ A) :
    ¬ (vS q ∣ ∏ r ∈ A, vS r) := by
  intro hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff (vS_prime q).prime _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq (vS_prime q) (vS_prime r)).1 hqr
  exact hq (vS_injective hB this ▸ hr)

/-- Unique factorization (line 806): `D₁Z₁ = D₂Z₂` with `Dₖ = ∏ (Gₖ ∩ G')` and `Zₖ = ∏ Sₖ`,
`Sₖ` off `G'`, forces `G₁ ∩ G' = G₂ ∩ G'` and `S₁ = S₂`. -/
theorem dz_splitS (hB : BandHyp X) (s1 s2 t : State (setup X)) (S1 S2 : Finset (setup X).S)
    (hS1 : Disjoint S1 (grp t)) (hS2 : Disjoint S2 (grp t))
    (h : Dprod X s1 t * (∏ q ∈ S1, vS q) = Dprod X s2 t * (∏ q ∈ S2, vS q)) :
    grp s1 ∩ grp t = grp s2 ∩ grp t ∧ S1 = S2 := by
  have d1 : Disjoint (grp s1 ∩ grp t) S1 :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right hS1.symm
  have d2 : Disjoint (grp s2 ∩ grp t) S2 :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right hS2.symm
  rw [dprod_def, dprod_def, ← Finset.prod_union d1, ← Finset.prod_union d2] at h
  exact RawProto.split_eq (grp t) _ _ S1 S2 Finset.inter_subset_right Finset.inter_subset_right
    hS1 hS2 (RawProto.prod_inj vS _ _ (vS_injective hB) vS_prime h)

/-- Lines 801-806 for two rows `s₁, s₂` of the column `t`. -/
theorem sep_rows (h4 : Count.T1) (hB : BandHyp X) (I : Finset (Fin (setup X).K))
    (hI : I.Nonempty) (t : State (setup X)) (E : Finset (Fin (setup X).K → ℕ))
    (hE : SepProp X I hI t E) {s1 s2 : State (setup X)}
    (hj1 : Joined (setup X) s1 t) (hj2 : Joined (setup X) s2 t)
    (hd1 : det (pos s1).1 (pos t).1 =
      (Dprod X s1 t : ℤ) * ((bprod X s1 t : ℤ) - (aprod X s1 t : ℤ)))
    (hd2 : det (pos s2).1 (pos t).1 =
      (Dprod X s2 t : ℤ) * ((bprod X s2 t : ℤ) - (aprod X s2 t : ℤ)))
    {ps : (setup X).S} (hps1 : ps ∈ grp s1 \ grp t) (hps2 : ps ∈ grp s2 \ grp t)
    (hband : (setup X).band ps = I.max' hI)
    (hline : (setup X).line (pos s1) ps = (setup X).line (pos s2) ps)
    (hx : xT X I s1 t = xT X I s2 t) (hxE : xT X I s1 t ∉ E) :
    grp t \ grp s1 = grp t \ grp s2 ∧ grp s1 \ grp t = grp s2 \ grp t := by
  have hi0 : I.max' hI ∈ I := I.max'_mem hI
  obtain ⟨b1, hb1, himg1, hfil1⟩ := row_trans hj1
  obtain ⟨b2, hb2, himg2, hfil2⟩ := row_trans hj2
  have hband1 : ∀ i, (setup X).band (b1 i) = i := fun i => (hb1 i).2
  have hband2 : ∀ i, (setup X).band (b2 i) = i := fun i => (hb2 i).2
  have hp1 : b1 (I.max' hI) = ps := by
    have hm : ps ∈ (grp s1 \ grp t).filter (fun p => (setup X).band p = I.max' hI) :=
      Finset.mem_filter.2 ⟨hps1, hband⟩
    rw [hfil1] at hm
    exact (Finset.mem_singleton.1 hm).symm
  have hp2 : b2 (I.max' hI) = ps := by
    have hm : ps ∈ (grp s2 \ grp t).filter (fun p => (setup X).band p = I.max' hI) :=
      Finset.mem_filter.2 ⟨hps2, hband⟩
    rw [hfil2] at hm
    exact (Finset.mem_singleton.1 hm).symm
  -- positions, companion, representation (T1) and ratio windows (line 650)
  have hz' : (pos t).1 ∈ X.Zz.points := (pos t).2
  have hz1 : (pos s1).1 ∈ X.Zz.points := (pos s1).2
  have hz2 : (pos s2).1 ∈ X.Zz.points := (pos s2).2
  have hw : det (pos t).1 (X.W.w (pos t)) = 1 := X.W.det_one (pos t)
  obtain ⟨h1, hzr1, hr1⟩ := h4.1 X.ρ X.Zz (pos t).1 hz' (X.W.w (pos t)) hw
    (det (pos t).1 (pos s1).1) (pos s1).1 hz1 rfl
  obtain ⟨h2, hzr2, hr2⟩ := h4.1 X.ρ X.Zz (pos t).1 hz' (X.W.w (pos t)) hw
    (det (pos t).1 (pos s2).1) (pos s2).1 hz2 rfl
  have hwin1 := X.Zz.ratio_bounds (pos t).1 hz' (pos s1).1 hz1
  have hwin2 := X.Zz.ratio_bounds (pos t).1 hz' (pos s2).1 hz2
  have hrz : rz X t = r X.ρ (pos t).1 (X.W.w (pos t)) := rfl
  -- j = P - (D Z) p_* T_f (line 801)
  have hP1 := prodG_eq s1 t
  have hP2 := prodG_eq s2 t
  have hbs1 := b_split (I.max' hI) hi0 hband1 himg1 hfil1
  have hbs2 := b_split (I.max' hI) hi0 hband2 himg2 hfil2
  rw [hp1] at hbs1
  rw [hp2, ← hx] at hbs2
  have hj1' : det (pos t).1 (pos s1).1 = ((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
      ((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) * (vS ps : ℤ) *
        ((∏ i, xT X I s1 t i : ℕ) : ℤ) := by
    have e : det (pos t).1 (pos s1).1 = - det (pos s1).1 (pos t).1 := by simp only [det]; ring
    rw [e, hd1, hP1, hbs1]
    push_cast
    ring
  have hj2' : det (pos t).1 (pos s2).1 = ((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
      ((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) * (vS ps : ℤ) *
        ((∏ i, xT X I s1 t i : ℕ) : ℤ) := by
    have e : det (pos t).1 (pos s2).1 = - det (pos s2).1 (pos t).1 := by simp only [det]; ring
    rw [e, hd2, hP2, hbs2]
    push_cast
    ring
  -- residue (line 802): p_* ∣ h₁ - h₂
  have hnP : ¬ ((vS ps : ℕ) : ℤ) ∣ ((∏ q ∈ grp t, vS q : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact not_dvd_prodS hB (grp t) ps (Finset.mem_sdiff.1 hps1).2
  have hres : ((vS ps : ℕ) : ℤ) ∣ h1 - h2 :=
    RawProto.residue_line (vS ps) (vS_prime ps) (pos t).1 (X.W.w (pos t)) (pos s1).1 (pos s2).1
      (det (pos t).1 (pos s1).1) (det (pos t).1 (pos s2).1) h1 h2 ((∏ q ∈ grp t, vS q : ℕ) : ℤ)
      hw hzr1 hzr2 hline
      ⟨-(((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ)), by rw [hj1']; ring⟩
      ⟨-(((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ)), by rw [hj2']; ring⟩
      hnP
  -- separation (lines 803-805)
  have hgt : Real.exp (X.w (I.max' hI)) < (vS ps : ℝ) := by
    have := vS_gt hB ps
    rw [hband] at this
    exact this
  have win1 : (1 : ℝ) / 16 ≤ h1 + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ∧
      (h1 : ℝ) + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s1 t * ∏ i, yT X I (I.max' hI) s1 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ≤ 16 := by
    rw [← hj1', hrz, hr1]
    exact hwin1
  have win2 : (1 : ℝ) / 16 ≤ h2 + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ∧
      (h2 : ℝ) + ((((∏ q ∈ grp t, vS q : ℕ) : ℤ) -
        ((Dprod X s2 t * ∏ i, yT X I (I.max' hI) s2 t i : ℕ) : ℤ) * (vS ps : ℤ) *
          ((∏ i, xT X I s1 t i : ℕ) : ℤ) : ℤ) : ℝ) * rz X t ≤ 16 := by
    rw [← hj2', hrz, hr2]
    exact hwin2
  have hsep := hE (xT X I s1 t) (xT_mem hband1 hfil1) hxE (vS ps) hgt
    ((∏ q ∈ grp t, vS q : ℕ) : ℤ) h1 h2 (Dprod X s1 t) (Dprod X s2 t)
    (yT X I (I.max' hI) s1 t) (yT X I (I.max' hI) s2 t)
    (dprod_omission hj1) (dprod_omission hj2)
    (yT_mem (I.max' hI) hband1 hfil1) (yT_mem (I.max' hI) hband2 hfil2) win1 win2 hres
  -- factorization (line 806)
  rw [prod_yT (I.max' hI) hband1 hfil1, prod_yT (I.max' hI) hband2 hfil2] at hsep
  have hsub1 : (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ I.max' hI)).image b1 ⊆ grp s1 \ grp t := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
    exact (hb1 i).1
  have hsub2 : (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ I.max' hI)).image b2 ⊆ grp s2 \ grp t := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
    exact (hb2 i).1
  have hdis : ∀ S : Finset (setup X).S, ∀ s : State (setup X), S ⊆ grp s \ grp t →
      Disjoint S (grp t) := by
    intro S s hS
    rw [Finset.disjoint_left]
    intro q hq hqt
    exact (Finset.mem_sdiff.1 (hS hq)).2 hqt
  obtain ⟨hC, hZ⟩ := dz_splitS hB s1 s2 t _ _ (hdis _ s1 hsub1) (hdis _ s2 hsub2) hsep
  constructor
  · ext q
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hqt, hq1⟩
      refine ⟨hqt, fun hq2 => hq1 ?_⟩
      have : q ∈ grp s2 ∩ grp t := Finset.mem_inter.2 ⟨hq2, hqt⟩
      rw [← hC] at this
      exact (Finset.mem_inter.1 this).1
    · rintro ⟨hqt, hq2⟩
      refine ⟨hqt, fun hq1 => hq2 ?_⟩
      have : q ∈ grp s1 ∩ grp t := Finset.mem_inter.2 ⟨hq1, hqt⟩
      rw [hC] at this
      exact (Finset.mem_inter.1 this).1
  · have hbb : b1 = b2 := by
      funext i
      by_cases hi : i ∈ I
      · by_cases h0 : i = I.max' hI
        · rw [h0, hp1, hp2]
        · have hm : b1 i ∈ (Finset.univ.filter (fun i => i ∈ I ∧ i ≠ I.max' hI)).image b1 :=
            Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h0⟩, rfl⟩
          rw [hZ] at hm
          obtain ⟨j, _, hbj⟩ := Finset.mem_image.1 hm
          have hji : j = i := by rw [← hband2 j, hbj, hband1 i]
          rw [← hbj, hji]
      · have e1 := xT_eq (I := I) hfil1 i
        have e2 := xT_eq (I := I) hfil2 i
        rw [ite_eq_right hi] at e1 e2
        have hv : vS (b1 i) = vS (b2 i) := by rw [← e1, ← e2, hx]
        exact site_ext (by rw [hband1, hband2]) hv
    rw [himg1, himg2, hbb]

end R271
end Dirty
end


-- 原模块 R271Count
section
/-! The fibre counts of lines 805-808 for a fixed column `t`:
* `fiber16`: rows with nonzero weighted entry and the same `G' \ G`, `G \ G'` have one value of
 `j = det(z', z)`, and `z` determines the row (DetS, n39), so there are at most 16 (T1, n4);
* `count_nonexc`: for a `T_f` tuple outside the exceptional set, at most `16 B` rows
 (one fibre per `p_* ∈ E'`, by `sep_rows`);
* `count_exc`: for any `T_f` tuple, at most `16 (J+1)^K B^K` rows (omissions, promoted sites). -/

namespace Dirty
namespace R271

open Reg Count

variable {X : Data} {k : Kern} {good : State (setup X) → Prop} {St I : Finset (Fin (setup X).K)}
  {B : ℕ}

theorem inter_eq_of_sdiff {s1 s2 t : State (setup X)} (h : grp t \ grp s1 = grp t \ grp s2) :
    grp s1 ∩ grp t = grp s2 ∩ grp t := by
  ext q
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hq1, hqt⟩
    refine ⟨?_, hqt⟩
    by_contra hq2
    have : q ∈ grp t \ grp s2 := Finset.mem_sdiff.2 ⟨hqt, hq2⟩
    rw [← h] at this
    exact (Finset.mem_sdiff.1 this).2 hq1
  · rintro ⟨hq2, hqt⟩
    refine ⟨?_, hqt⟩
    by_contra hq1
    have : q ∈ grp t \ grp s1 := Finset.mem_sdiff.2 ⟨hqt, hq1⟩
    rw [h] at this
    exact (Finset.mem_sdiff.1 this).2 hq2

/-- At most 16 rows share the data `G' \ G`, `G \ G'` (line 784 with (eq:count)). -/
theorem fiber16 (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) (t : QuadB (setup X) B)
    (S : Finset (QuadB (setup X) B)) (hS : ∀ s ∈ S, summ X k good St I s.1 t.1 ≠ 0)
    (hsame : ∀ s1 ∈ S, ∀ s2 ∈ S, grp t.1.1.1 \ grp s1.1.1.1 = grp t.1.1.1 \ grp s2.1.1.1 ∧
      grp s1.1.1.1 \ grp t.1.1.1 = grp s2.1.1.1 \ grp t.1.1.1) : S.card ≤ 16 := by
  rcases S.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
  · simp [hE]
  have hdet : ∀ s ∈ S, det (pos t.1.1.1).1 (pos s.1.1.1).1 =
      det (pos t.1.1.1).1 (pos s0.1.1.1).1 := by
    intro s hs
    obtain ⟨hA, hBd⟩ := hsame s hs s0 hs0
    have hk := (summ_facts h37 (hS s hs)).2.2.2.2.1
    have hk0 := (summ_facts h37 (hS s0 hs0)).2.2.2.2.1
    have e1 := det_eq k hk
    have e0 := det_eq k hk0
    have hD : Dprod X s.1.1.1 t.1.1.1 = Dprod X s0.1.1.1 t.1.1.1 := by
      rw [dprod_def, dprod_def, inter_eq_of_sdiff hA]
    have ha : aprod X s.1.1.1 t.1.1.1 = aprod X s0.1.1.1 t.1.1.1 := by
      rw [aprod_def, aprod_def, hA]
    have hb : bprod X s.1.1.1 t.1.1.1 = bprod X s0.1.1.1 t.1.1.1 := by
      rw [bprod_def, bprod_def, hBd]
    have e : ∀ z w : Vec, det z w = - det w z := by intro z w; simp only [det]; ring
    rw [e, e1, e (pos t.1.1.1).1, e0, hD, ha, hb]
  have hmaps : ∀ s ∈ S, (pos s.1.1.1).1 ∈
      detFiber X.Zz (pos t.1.1.1).1 (det (pos t.1.1.1).1 (pos s0.1.1.1).1) := by
    intro s hs
    exact Finset.mem_filter.2 ⟨(pos s.1.1.1).2, hdet s hs⟩
  have hinj : Set.InjOn (fun s : QuadB (setup X) B => (pos s.1.1.1).1) S := by
    intro s1 hs1 s2 hs2 h
    have hp : pos s1.1.1.1 = pos s2.1.1.1 := Subtype.ext h
    obtain ⟨hA, hBd⟩ := hsame s1 hs1 s2 hs2
    have hM1 := (summ_facts h37 (hS s1 hs1)).2.2.2.2.2
    have hM2 := (summ_facts h37 (hS s2 hs2)).2.2.2.2.2
    exact Subtype.ext (h39 (setup X) _ St I s1.1 s2.1 t.1 hM1 hM2 hp hA hBd)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
    (h4.2 X.ρ X.Zz (pos t.1.1.1).1 (pos t.1.1.1).2 _)

/-- The rows with nonzero weighted entry and a given `T_f` tuple. -/
noncomputable def rowsX (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin (setup X).K)) (B : ℕ) (t : QuadB (setup X) B)
    (x : Fin (setup X).K → ℕ) : Finset (QuadB (setup X) B) :=
  Finset.univ.filter (fun s : QuadB (setup X) B =>
    summ X k good St I s.1 t.1 ≠ 0 ∧ xT X I s.1.1.1 t.1.1.1 = x)

/-- The site `b_{i}` of a row is in `E'` when `i ∈ I` (lift conditions, line 724). -/
theorem mem_exc_of_lift {s t : Quad (setup X)} (hL : LiftCond (setup X) St I s t) {p : (setup X).S}
    (hp : p ∈ grp s.1.1 \ grp t.1.1) (hpI : (setup X).band p ∈ I) :
    p ∈ exc t ∧ t.1.2 p = some ((setup X).line (pos s.1.1) p) := by
  have hl := hL.2.1 p hp
  rw [ite_eq_left hpI] at hl
  refine ⟨?_, hl⟩
  unfold exc
  rw [Finset.mem_filter, hl]
  exact ⟨Finset.mem_univ _, rfl⟩

/-- Non-exceptional `T_f` (lines 805-807): at most `16 B` rows. -/
theorem count_nonexc (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) (hB : BandHyp X)
    (hI : I.Nonempty) (t : QuadB (setup X) B) (E : Finset (Fin (setup X).K → ℕ))
    (hE : SepProp X I hI t.1.1.1 E) (x : Fin (setup X).K → ℕ) (hxE : x ∉ E) :
    (rowsX X k good St I B t x).card ≤ 16 * B := by
  classical
  have hcov : rowsX X k good St I B t x ⊆ (exc t.1).biUnion (fun p =>
      (rowsX X k good St I B t x).filter (fun s =>
        p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI)) := by
    intro s hs
    obtain ⟨hsum, _⟩ := (Finset.mem_filter.1 hs).2
    obtain ⟨hj, -, -, hL, -, -⟩ := summ_facts h37 hsum
    obtain ⟨bs, hbs, -, -⟩ := row_trans hj
    have hI0 : (setup X).band (bs (I.max' hI)) ∈ I := by
      rw [(hbs _).2]
      exact I.max'_mem hI
    rw [Finset.mem_biUnion]
    exact ⟨bs (I.max' hI), (mem_exc_of_lift hL (hbs _).1 hI0).1,
      Finset.mem_filter.2 ⟨hs, (hbs _).1, (hbs _).2⟩⟩
  have hfib : ∀ p ∈ exc t.1, ((rowsX X k good St I B t x).filter (fun s =>
      p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI)).card ≤ 16 := by
    intro p _
    apply fiber16 h4 h37 h39 t
    · intro s hs
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2.1
    · intro s1 hs1 s2 hs2
      obtain ⟨hr1, hp1, hband⟩ := Finset.mem_filter.1 hs1
      obtain ⟨hr2, hp2, -⟩ := Finset.mem_filter.1 hs2
      obtain ⟨hsum1, hx1⟩ := (Finset.mem_filter.1 hr1).2
      obtain ⟨hsum2, hx2⟩ := (Finset.mem_filter.1 hr2).2
      obtain ⟨hj1, -, -, hL1, hk1, -⟩ := summ_facts h37 hsum1
      obtain ⟨hj2, -, -, hL2, hk2, -⟩ := summ_facts h37 hsum2
      have hpI : (setup X).band p ∈ I := by rw [hband]; exact I.max'_mem hI
      have hl1 := (mem_exc_of_lift hL1 hp1 hpI).2
      have hl2 := (mem_exc_of_lift hL2 hp2 hpI).2
      have hline : (setup X).line (pos s1.1.1.1) p = (setup X).line (pos s2.1.1.1) p :=
        Option.some.inj (hl1.symm.trans hl2)
      exact sep_rows h4 hB I hI t.1.1.1 E hE hj1 hj2 (det_eq k hk1) (det_eq k hk2) hp1 hp2
        hband hline (hx1.trans hx2.symm) (by rw [hx1]; exact hxE)
  calc (rowsX X k good St I B t x).card
      ≤ ((exc t.1).biUnion (fun p => (rowsX X k good St I B t x).filter (fun s =>
          p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ exc t.1, ((rowsX X k good St I B t x).filter (fun s =>
          p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ exc t.1, 16 := Finset.sum_le_sum hfib
    _ = 16 * (exc t.1).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 16 * B := Nat.mul_le_mul_left 16 t.2

/-- Any `T_f` (line 808): at most `16 (J+1)^K B^K` rows. -/
theorem count_exc (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) (hI : I.Nonempty)
    (t : QuadB (setup X) B) (x : Fin (setup X).K → ℕ) :
    (rowsX X k good St I B t x).card ≤ 16 * (((setup X).J + 1) ^ (setup X).K * B ^ (setup X).K) := by
  let FA : Fin (setup X).K → Finset (setup X).S := fun i =>
    (grp t.1.1.1).filter (fun p => (setup X).band p = i)
  let FB : Fin (setup X).K → Finset (setup X).S := fun i =>
    if i ∈ I then (exc t.1).filter (fun p => (setup X).band p = i)
    else Finset.univ.filter (fun p => (setup X).band p = i ∧ vS p = x i)
  let Aset : Finset (Finset (setup X).S) := (Fintype.piFinset FA).image (fun o => Finset.univ.image o)
  let Bset : Finset (Finset (setup X).S) := (Fintype.piFinset FB).image (fun o => Finset.univ.image o)
  have hmaps : ∀ s ∈ rowsX X k good St I B t x,
      (grp t.1.1.1 \ grp s.1.1.1, grp s.1.1.1 \ grp t.1.1.1) ∈ Aset ×ˢ Bset := by
    intro s hs
    obtain ⟨hsum, hxs⟩ := (Finset.mem_filter.1 hs).2
    obtain ⟨hj, -, -, hL, -, -⟩ := summ_facts h37 hsum
    obtain ⟨as, has, himgA, -⟩ := exists_transversal _ (card_band_ts hj)
    obtain ⟨bs, hbs, himgB, hfilB⟩ := row_trans hj
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · refine Finset.mem_image.2 ⟨as, Fintype.mem_piFinset.2 (fun i => ?_), himgA.symm⟩
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (has i).1).1, (has i).2⟩
    · refine Finset.mem_image.2 ⟨bs, Fintype.mem_piFinset.2 (fun i => ?_), himgB.symm⟩
      show bs i ∈ FB i
      by_cases hi : i ∈ I
      · simp only [FB, ite_eq_left hi]
        have hI0 : (setup X).band (bs i) ∈ I := by rw [(hbs i).2]; exact hi
        exact Finset.mem_filter.2 ⟨(mem_exc_of_lift hL (hbs i).1 hI0).1, (hbs i).2⟩
      · simp only [FB, ite_eq_right hi]
        have e := xT_eq (I := I) hfilB i
        rw [ite_eq_right hi, hxs] at e
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hbs i).2, e.symm⟩
  have hA : Aset.card ≤ ((setup X).J + 1) ^ (setup X).K := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have : ∀ i, (FA i).card = (setup X).J + 1 := fun i => t.1.1.1.2 i
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]
  have hBc : Bset.card ≤ B ^ (setup X).K := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin (setup X).K)),
        (FB i).card ≤ if i ∈ I then B else 1 := by
      intro i _
      by_cases hi : i ∈ I
      · simp only [FB, ite_eq_left hi]
        exact (Finset.card_filter_le _ _).trans t.2
      · simp only [FB, ite_eq_right hi]
        apply Finset.card_le_one.2
        intro a ha b hb
        obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        exact site_ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    refine (Finset.prod_le_prod hle).trans ?_
    rw [Fintype.prod_ite_mem, Finset.prod_const]
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · rw [h0, zero_pow (Finset.card_ne_zero.2 hI)]
      exact Nat.zero_le _
    · exact Nat.pow_le_pow_right hpos (by simpa using Finset.card_le_univ I)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ τ ∈ Aset ×ˢ Bset, ((rowsX X k good St I B t x).filter
        (fun s => (grp t.1.1.1 \ grp s.1.1.1, grp s.1.1.1 \ grp t.1.1.1) = τ)).card
      ≤ ∑ _τ ∈ Aset ×ˢ Bset, 16 := by
        apply Finset.sum_le_sum
        intro τ _
        apply fiber16 h4 h37 h39 t
        · intro s hs
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2.1
        · intro s1 hs1 s2 hs2
          have e1 := (Finset.mem_filter.1 hs1).2
          have e2 := (Finset.mem_filter.1 hs2).2
          have e := e1.trans e2.symm
          exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    _ = 16 * (Aset.card * Bset.card) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, mul_comm]
    _ ≤ 16 * (((setup X).J + 1) ^ (setup X).K * B ^ (setup X).K) := by
        gcongr

end R271
end Dirty
end


-- 原模块 RawMass
section
/-! Prototype. Mass accounting of lines 807-808:
`∏_{i∈I} V_i⁻¹ ≤ max(1,v₀⁻¹)^K` (uses `V_i ≥ v₀ > 0`), `e^{-w_{i*}/4} ≤ f^{-1/4}` (uses `w ≥ log f`,
`f ≥ 1`), the `ν`-mass of all `T_f`-tuples is `≤ 1` and of the exceptional ones is `≤ e^{-w/4}`. -/

namespace Dirty
namespace RawProto

open Reg Count

theorem vprod_le (X : Data) (v0 : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (I : Finset (Fin X.K)) : ∏ i ∈ I, (Vb X i)⁻¹ ≤ (max 1 v0⁻¹) ^ X.K := by
  calc ∏ i ∈ I, (Vb X i)⁻¹ ≤ ∏ _i ∈ I, max 1 v0⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (hv0.le.trans (hV i)))
          (fun i _ => (inv_anti₀ hv0 (hV i)).trans (le_max_right _ _))
    _ = (max 1 v0⁻¹) ^ I.card := Finset.prod_const _
    _ ≤ (max 1 v0⁻¹) ^ X.K := pow_le_pow_right₀ (le_max_left _ _)
        (by simpa using Finset.card_le_univ I)

theorem exp_le_rpow (f w : ℝ) (hf : 1 ≤ f) (hw : Real.log f ≤ w) :
    Real.exp (-w / 4) ≤ f ^ (-(1 / 4 : ℝ)) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.2 (by linarith)

theorem nu_le (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K) (p : ℕ) (hp : 0 < p) :
    (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ ((p : ℝ) * Vb X i)⁻¹ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply inv_anti₀ (mul_pos hp' (hV i))
  nlinarith [hV i]

theorem band_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K) :
    ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ 1 := by
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
        calc (Vb X i * ((p : ℝ) + 1))⁻¹ ≤ ((p : ℝ) * Vb X i)⁻¹ := nu_le X hV i p hp0
          _ = (Vb X i)⁻¹ * (1 / (p : ℝ)) := by rw [mul_inv, one_div, mul_comm]
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ = 1 := inv_mul_cancel₀ (hV i).ne'

theorem tot_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (I : Finset (Fin X.K)) :
    ∑ x ∈ TfTuples X I, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
      (Vb X i * ((x i : ℝ) + 1))⁻¹ ≤ 1 := by
  have hrw : ∀ x : Fin X.K → ℕ, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
      (Vb X i * ((x i : ℝ) + 1))⁻¹ =
      ∏ i, (fun i (j : ℕ) => if i ∈ I then (1 : ℝ) else (Vb X i * ((j : ℝ) + 1))⁻¹) i (x i) := by
    intro x
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ I <;> simp [h]
  simp_rw [hrw]
  unfold TfTuples
  have key := Finset.prod_univ_sum (fun i => if i ∈ I then ({1} : Finset ℕ) else P X i)
    (fun i (j : ℕ) => if i ∈ I then (1 : ℝ) else (Vb X i * ((j : ℝ) + 1))⁻¹)
  rw [← key]
  apply Finset.prod_le_one₀
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases h : i ∈ I
    · simp [h]
    · simp only [h, ite_false]; exact inv_nonneg.2 (mul_nonneg (hV i).le (by positivity))
  · intro i _
    by_cases h : i ∈ I
    · simp [h]
    · simpa [h] using band_mass X hV i

theorem exc_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (I : Finset (Fin X.K))
    (E : Finset (Fin X.K → ℕ)) (hE : E ⊆ TfTuples X I) :
    ∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), (Vb X i * ((x i : ℝ) + 1))⁻¹ ≤
      ∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹ := by
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.prod_le_prod₀
  · intro i _; exact inv_nonneg.2 (mul_nonneg (hV i).le (by positivity))
  · intro i hi
    have hxi : x i ∈ P X i := by
      have := Fintype.mem_piFinset.1 (hE hx) i
      simpa [(Finset.mem_filter.1 hi).2] using this
    exact nu_le X hV i (x i) (Finset.mem_filter.1 hxi).2.pos

end RawProto
end Dirty
end


-- 原模块 R271Root
section
/-! Root: `Dirty.RawF1` (n20, frozen in DirtyT3.lean e5141c93) from
`Count.T1` (n4), `Dirty.SummandsF` (n37) and `Dirty.DetS` (n39). Lines 800-808:
`colW t = ∑_s |M(s,t)| g(s)/g(t) ≤ C ∑_{x ∈ T_f tuples} m(x) #rows(x)`, with
`C = ηm² ψm (J+1)^{-K} ∏_{i∈I} V_i⁻¹`, `#rows(x) ≤ 16 B` off the exceptional set (mass `≤ 1`) and
`#rows(x) ≤ 16 (J+1)^K B^K` on it (mass `≤ e^{-w_{i*}/4} ≤ f^{-1/4}`). -/

namespace Dirty
namespace R271

open Reg Count

/-- RawF1 over `setup X` (indices `Fin (setup X).K`). -/
theorem main (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS)
    (X : Data) (k : Kern) (f v0 ηm ψm : ℝ) (good : State (setup X) → Prop)
    (hB : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ (setup X).V i) (hf : 1 ≤ f)
    (hw : ∀ i : Fin (setup X).K, Real.log f ≤ X.w i)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hgood : ∀ s, good s → Test2 X s)
    (St I : Finset (Fin (setup X).K)) (hI : I.Nonempty) (B : ℕ) (t : QuadB (setup X) B) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) t ≤
      16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ (setup X).K *
        ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
          (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
  rw [colW_eq]
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψm : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hVpos : ∀ i, 0 < (setup X).V i := fun i => hv0.trans_le (hV i)
  have hJpos : (0 : ℝ) < (((setup X).J : ℝ) + 1) ^ (setup X).K := by positivity
  have hfpos : 0 ≤ f ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hcI : 0 ≤ ∏ i ∈ I, ((setup X).V i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (hVpos i).le)
  have hcIle : ∏ i ∈ I, ((setup X).V i)⁻¹ ≤ (max 1 v0⁻¹) ^ (setup X).K :=
    RawProto.vprod_le X v0 hv0 hV I
  have hQ : 0 ≤ (B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
      (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ)) := by positivity
  have hRHS : 0 ≤ 16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ (setup X).K *
      ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
        (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
    have : 0 ≤ (max 1 v0⁻¹) ^ (setup X).K := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    positivity
  by_cases hgt : good t.1.1.1
  swap
  · have h0 : ∀ s : QuadB (setup X) B, summ X k good St I s.1 t.1 = 0 := by
      intro s
      by_contra h
      exact hgt (summ_facts h37 h).2.2.1
    rw [Finset.sum_eq_zero (fun s _ => h0 s)]
    exact hRHS
  obtain ⟨E, hEsub, hEw, hE⟩ := sepS t.1.1.1 (hgood _ hgt) I hI
  -- the constant `C = ηm² ψm (J+1)^{-K} ∏_{i∈I} V_i⁻¹`
  have hC : 0 ≤ ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
      ∏ i ∈ I, ((setup X).V i)⁻¹ := by positivity
  have hwS : ∀ x, 0 ≤ wS X I x := by
    intro x
    unfold wS
    exact Finset.prod_nonneg (fun i _ => inv_nonneg.2 (mul_nonneg (hVpos i).le (by positivity)))
  -- termwise bound (eq:summands)
  have hterm : ∀ s : QuadB (setup X) B, summ X k good St I s.1 t.1 ≤
      if summ X k good St I s.1 t.1 ≠ 0 then
        ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ * (∏ i ∈ I, ((setup X).V i)⁻¹) *
          wS X I (xT X I s.1.1.1 t.1.1.1) else 0 := by
    intro s
    split_ifs with h
    · obtain ⟨bs, hbs, himg, hfil⟩ := row_trans (summ_facts h37 h).1
      have hle := summ_le (good := good) (St := St) (I := I) h37 ηm ψm hη hψ s.1 t.1
      rw [weight_eq (fun i => (hbs i).2) himg hfil] at hle
      exact hle
    · rw [ne_eq, not_not] at h
      rw [h]
  -- every supported row has its `T_f` tuple in `TfTuples`
  have hmaps : ∀ s ∈ Finset.univ.filter (fun s : QuadB (setup X) B =>
      summ X k good St I s.1 t.1 ≠ 0), xT X I s.1.1.1 t.1.1.1 ∈ TfS X I := by
    intro s hs
    obtain ⟨bs, hbs, -, hfil⟩ := row_trans (summ_facts h37 (Finset.mem_filter.1 hs).2).1
    exact xT_mem (fun i => (hbs i).2) hfil
  -- the masses (lines 807-808)
  have htot : ∑ x ∈ TfS X I, wS X I x ≤ 1 := RawProto.tot_mass X hVpos I
  have hexc : ∑ x ∈ E, wS X I x ≤ f ^ (-(1 / 4 : ℝ)) :=
    ((RawProto.exc_mass X hVpos I E hEsub).trans hEw).trans
      (RawProto.exp_le_rpow f (X.w (I.max' hI)) hf (hw _))
  have hsub : ∑ x ∈ TfS X I \ E, wS X I x ≤ ∑ x ∈ TfS X I, wS X I x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hwS x)
  -- the counts (lines 805-808)
  have hcnt1 : ∀ x ∈ TfS X I \ E, ((rowsX X k good St I B t x).card : ℝ) ≤ 16 * (B : ℝ) := by
    intro x hx
    have := count_nonexc (k := k) (good := good) (St := St) h4 h37 h39 hB hI t E hE x
      (Finset.mem_sdiff.1 hx).2
    exact_mod_cast this
  have hcnt2 : ∀ x ∈ E, ((rowsX X k good St I B t x).card : ℝ) ≤
      16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K) := by
    intro x _
    have := count_exc (k := k) (good := good) (St := St) h4 h37 h39 hI t x
    exact_mod_cast this
  calc ∑ s : QuadB (setup X) B, summ X k good St I s.1 t.1
      ≤ ∑ s : QuadB (setup X) B, (if summ X k good St I s.1 t.1 ≠ 0 then
          ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I (xT X I s.1.1.1 t.1.1.1) else 0) :=
        Finset.sum_le_sum (fun s _ => hterm s)
    _ = ∑ s ∈ Finset.univ.filter (fun s : QuadB (setup X) B => summ X k good St I s.1 t.1 ≠ 0),
          ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I (xT X I s.1.1.1 t.1.1.1) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ x ∈ TfS X I, ∑ s ∈ (Finset.univ.filter (fun s : QuadB (setup X) B =>
            summ X k good St I s.1 t.1 ≠ 0)).filter (fun s => xT X I s.1.1.1 t.1.1.1 = x),
          ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I (xT X I s.1.1.1 t.1.1.1) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ x ∈ TfS X I, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * ((rowsX X k good St I B t x).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.filter_filter]
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2.2])]
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    _ = ∑ x ∈ TfS X I \ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * ((rowsX X k good St I B t x).card : ℝ) +
        ∑ x ∈ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * ((rowsX X k good St I B t x).card : ℝ) :=
        (Finset.sum_sdiff hEsub).symm
    _ ≤ ∑ x ∈ TfS X I \ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * (16 * (B : ℝ)) +
        ∑ x ∈ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) *
          (16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K)) := by
        apply add_le_add
        · exact Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hcnt1 x hx) (mul_nonneg hC (hwS x)))
        · exact Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hcnt2 x hx) (mul_nonneg hC (hwS x)))
    _ = (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * (16 * (B : ℝ))) * ∑ x ∈ TfS X I \ E, wS X I x +
        (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) *
          (16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K))) *
          ∑ x ∈ E, wS X I x := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun x _ => by ring)
        · exact Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * (16 * (B : ℝ))) * 1 +
        (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) *
          (16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K))) *
          f ^ (-(1 / 4 : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hsub.trans htot) (by positivity)
        · exact mul_le_mul_of_nonneg_left hexc (by positivity)
    _ = 16 * ηm ^ 2 * ψm * (∏ i ∈ I, ((setup X).V i)⁻¹) *
          ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
            (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
        field_simp
    _ ≤ 16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ (setup X).K *
          ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
            (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ hQ
        exact mul_le_mul_of_nonneg_left hcIle (by positivity)

/-- `Dirty.RawF1` (n20) from `Count.T1` (n4), `Dirty.SummandsF` (n37), `Dirty.DetS` (n39). -/
theorem rawF1 (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) : RawF1 := by
  intro X k f v0 ηm ψm good hB hv0 hV hf hw hη hψ hgood St I hI B t
  exact main h4 h37 h39 X k f v0 ηm ψm good hB hv0 hV hf hw hη hψ hgood St I hI B t

end R271
end Dirty
end


-- 原模块 RawMirrorCore272
section
/-! Exact raw-kernel reversal. No evenness assumption is imposed on ψ₁. -/

namespace Dirty.RawMirror272

open Reg Count

def reflect (k : Kern) : Kern := { k with ψ1 := fun x => k.ψ1 (-x) }

theorem det_swap (z z' : Vec) : det z' z = -det z z' := by
  unfold det
  ring

theorem neg_quotient {a d : ℤ} (h : d ∣ a) : -a / d = -(a / d) := by
  obtain ⟨c, rfl⟩ := h
  by_cases hd : d = 0
  · simp [hd]
  · rw [neg_mul_eq_mul_neg, Int.mul_ediv_cancel_left _ hd,
      Int.mul_ediv_cancel_left _ hd]

theorem env_reflect (k : Kern) (z z' : Vec) (D a b : ℕ) :
    env (reflect k) z' z D b a = env k z z' D a b := by
  classical
  unfold env
  rw [det_swap]
  by_cases hd : (D : ℤ) ∣ det z z'
  · rw [ite_eq_left hd, ite_eq_left (dvd_neg.mpr hd), neg_quotient hd]
    simp only [reflect, Int.cast_neg, neg_div, neg_neg]
    ac_rfl
  · rw [ite_eq_right hd, ite_eq_right (fun hn => hd (dvd_neg.mp hn))]

theorem psiRaw_reflect (k : Kern) (z z' : Vec) (D a b : ℕ) :
    PsiRaw (reflect k) z' z D b a = PsiRaw k z z' D a b := by
  classical
  unfold PsiRaw
  rw [env_reflect]
  by_cases hd : (D : ℤ) ∣ det z z'
  · rw [det_swap, neg_quotient hd]
    have hc : -(det z z' / (D : ℤ)) = (a : ℤ) - b ↔
        det z z' / (D : ℤ) = (b : ℤ) - a := by omega
    simp only [hc]
  · simp [env, hd]

theorem kRaw_reflect (X : Data) (k : Kern) (s t : State (setup X)) :
    kRaw X (reflect k) t s = kRaw X k s t := by
  unfold kRaw Dprod aprod bprod
  rw [Finset.inter_comm (grp t) (grp s)]
  exact psiRaw_reflect k (pos s).1 (pos t).1 _ _ _

theorem reflect_eta_bound (k : Kern) (m : ℝ) (h : ∀ x, |k.η x| ≤ m) :
    ∀ x, |(reflect k).η x| ≤ m := h

theorem reflect_psi_bound (k : Kern) (m : ℝ) (h : ∀ x, |k.ψ1 x| ≤ m) :
    ∀ x, |(reflect k).ψ1 x| ≤ m := fun x => h (-x)

end Dirty.RawMirror272
end


-- 原模块 RawMirrorLift272
section
/-! Swapping both masks and both states gives an exact transpose, including all lift indicators. -/

namespace Dirty.RawMirror272

open Reg Count

theorem msi_transpose (D : Setup) (A : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (q t : Quad D) :
    MSI D (fun s t => A t s) I St t q = MSI D A St I q t := by
  classical
  unfold MSI
  rw [Finset.union_comm (grp t.1.1) (grp q.1.1)]
  have h : (∏ p ∈ (grp q.1.1 ∪ grp t.1.1)ᶜ,
      if t.1.2 p = q.1.2 p then (1 : ℂ) else 0) =
      ∏ p ∈ (grp q.1.1 ∪ grp t.1.1)ᶜ,
      if q.1.2 p = t.1.2 p then (1 : ℂ) else 0 := by
    apply Finset.prod_congr rfl
    intro p _
    simp only [eq_comm]
  rw [h]
  ring

theorem aaa_transpose (D : Setup) (good : State D → Prop)
    (κ : State D → State D → ℂ) (s t : State D) :
    AAAof D good (fun s t => κ t s) t s = AAAof D good κ s t := by
  classical
  have hJ : Joined D t s ↔ Joined D s t := by
    simp only [Reg.Joined, Finset.inter_comm]
  have h : (Joined D t s ∧ good t ∧ good s) ↔ (Joined D s t ∧ good s ∧ good t) := by
    rw [hJ]
    tauto
  simp only [AAAof, h]

theorem rawAAA_transpose (X : Data) (k : Kern) (good : State (setup X) → Prop) :
    AAAof (setup X) good (kRaw X (reflect k)) =
      fun s t => AAAof (setup X) good (kRaw X k) t s := by
  have hκ : kRaw X (reflect k) = fun s t => kRaw X k t s := by
    funext s t
    exact kRaw_reflect X k t s
  rw [hκ]
  funext s t
  exact aaa_transpose (setup X) good (kRaw X k) t s

theorem rawMB_transpose (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (q t : QuadB (setup X) B) :
    MB (setup X) (AAAof (setup X) good (kRaw X (reflect k))) I St B t q =
      MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B q t := by
  rw [rawAAA_transpose]
  exact msi_transpose (setup X) (AAAof (setup X) good (kRaw X k)) St I q.1 t.1

theorem row_eq_col (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (q : QuadB (setup X) B) :
    rowW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) q =
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X (reflect k))) I St B) q := by
  unfold rowW colW
  apply Finset.sum_congr rfl
  intro t _
  rw [rawMB_transpose]

end Dirty.RawMirror272
end


-- 原模块 RawBk1Proof272
section
namespace Dirty.RawMirror272

open Reg Count

/-- The only premise is the frozen forward bound, supplied through --uses n20. -/
theorem rawBk1_of_rawF1 (hF : Dirty.RawF1) : Dirty.RawBk1 := by
  intro X k f v0 ηm ψm good hB hv0 hV hf hw hη hψ hg St I hSt B q
  rw [row_eq_col]
  exact hF X (reflect k) f v0 ηm ψm good hB hv0 hV hf hw
    (reflect_eta_bound k ηm hη) (reflect_psi_bound k ψm hψ) hg I St hSt B q

end Dirty.RawMirror272
end


-- 原模块 T3Root275
section
namespace Dirty.Root275

/-- Assemble precisely the four frozen raw bounds. -/
theorem root (hF0 : Dirty.RawF0) (hF1 : Dirty.RawF1)
    (hBk0 : Dirty.RawBk0) (hBk1 : Dirty.RawBk1) : Dirty.T3 :=
  And.intro hF0 (And.intro hF1 (And.intro hBk0 hBk1))

end Dirty.Root275
end


-- 原模块 CompChoices274
section
namespace Dirty.CompChoices274
open Reg Count
noncomputable section
open Classical

variable (D : Setup)

def transversal (U : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (U.filter (fun p => D.band p = i)).card = 1

theorem joined_difference (s t : State D) (h : Joined D s t) :
    transversal D (grp s \ grp t) := by
  intro i
  have he : (grp s \ grp t).filter (fun p => D.band p = i) =
      (grp s).filter (fun p => D.band p = i) \
        (grp s ∩ grp t).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hs : (grp s ∩ grp t).filter (fun p => D.band p = i) ⊆
      (grp s).filter (fun p => D.band p = i) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hg : ((grp s).filter (fun p => D.band p = i)).card = D.J + 1 := s.property i
  rw [he, Finset.card_sdiff_of_subset hs, hg, h i]
  omega

/-- A transversal is canonically enumerated by its bands. -/
def bandEquiv (U : Finset D.S) (h : transversal D U) : U ≃ Fin D.K :=
  Equiv.ofBijective (fun p => D.band p.1) (by
    constructor
    · intro p q hpq
      apply Subtype.ext
      have hp : p.1 ∈ U.filter (fun r => D.band r = D.band p.1) := by simp
      have hq : q.1 ∈ U.filter (fun r => D.band r = D.band p.1) := by simp [← hpq]
      exact Finset.card_le_one.mp (le_of_eq (h (D.band p.1))) _ hp _ hq
    · intro i
      have hn : (U.filter (fun r => D.band r = i)).Nonempty :=
        Finset.card_pos.mp (by rw [h i]; decide)
      obtain ⟨p, hp⟩ := hn
      exact ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, (Finset.mem_filter.mp hp).2⟩)

abbrev Arrivals := (i : Fin D.K) → {p : D.S // D.band p = i}
abbrev Omissions (t : State D) :=
  (i : Fin D.K) → {p : D.S // p ∈ grp t ∧ D.band p = i}

def enumerate (U : Finset D.S) (h : transversal D U) : Arrivals D :=
  fun i => ⟨((bandEquiv D U h).symm i).1, (bandEquiv D U h).apply_symm_apply i⟩

theorem enumeration_range (U : Finset D.S) (h : transversal D U) :
    Finset.univ.image (fun i => (enumerate D U h i).1) = U := by
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((bandEquiv D U h).symm i).property
  · intro hp
    refine ⟨D.band p, ?_⟩
    exact congrArg Subtype.val ((bandEquiv D U h).symm_apply_apply ⟨p, hp⟩)

theorem enumeration_product (U : Finset D.S) (h : transversal D U) (w : D.S → ℝ) :
    ∏ p ∈ U, w p = ∏ i, w (enumerate D U h i).1 := by
  calc
    ∏ p ∈ U, w p = ∏ p ∈ Finset.univ.image (fun i => (enumerate D U h i).1), w p := by
      rw [enumeration_range D U h]
    _ = ∏ i, w (enumerate D U h i).1 := by
      apply Finset.prod_image
      intro i _ j _ hij
      have he := congrArg D.band hij
      simpa only [(enumerate D U h i).property, (enumerate D U h j).property] using he

def omission (s t : State D) (h : Joined D s t) : Omissions D t := by
  have hh : Joined D t s := by simpa only [Reg.Joined, Finset.inter_comm] using h
  let a := enumerate D (grp t \ grp s) (joined_difference D t s hh)
  exact fun i => ⟨(a i).1,
    (Finset.mem_sdiff.mp (((bandEquiv D (grp t \ grp s) (joined_difference D t s hh)).symm i).property)).1,
    (a i).property⟩

theorem omission_range (s t : State D) (h : Joined D s t) :
    Finset.univ.image (fun i => (omission D s t h i).1) = grp t \ grp s :=
  enumeration_range D _ _

theorem omission_card (t : State D) :
    Fintype.card (Omissions D t) = (D.J + 1) ^ D.K := by
  rw [Fintype.card_pi]
  have hi (i : Fin D.K) : Fintype.card {p : D.S // p ∈ grp t ∧ D.band p = i} = D.J + 1 := by
    let e : {p : D.S // p ∈ grp t ∧ D.band p = i} ≃
        {p : D.S // p ∈ (grp t).filter (fun p => D.band p = i)} :=
      Equiv.subtypeEquivRight (fun p => by simp only [Finset.mem_filter])
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact t.property i
  simp_rw [hi]
  simp

variable (X : Data)

theorem V_positive_or_zero (i : Fin X.K) : 0 ≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem nu_ge_zero (p : Site X) : 0 ≤ nu (setup X) p := by
  exact inv_nonneg.mpr (mul_nonneg (V_positive_or_zero X _) (Nat.cast_nonneg _))

theorem site_card (p : Site X) : n (setup X) p = p.2.1 + 1 := by
  letI : NeZero p.2.1 := ⟨(Finset.mem_filter.mp p.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod p.2.1)) = _
  simp only [Fintype.card_option, ZMod.card]

theorem mass_one_band (i : Fin X.K) :
    ∑ p : {p : Site X // p.1 = i}, nu (setup X) p.1 ≤ 1 := by
  let e : {p : Site X // p.1 = i} ≃ (P X i) :=
    { toFun := fun p => by rcases p with ⟨⟨j,p⟩, h⟩; dsimp at h; subst j; exact p
      invFun := fun p => ⟨⟨i,p⟩, rfl⟩
      left_inv := by rintro ⟨⟨j,p⟩,h⟩; dsimp at h; subst j; rfl
      right_inv := by intro p; rfl }
  have he := e.sum_comp (fun p : P X i => (Vb X i * ((p.1 : ℝ) + 1))⁻¹)
  have hn (p : {p : Site X // p.1 = i}) :
      nu (setup X) p.1 = (Vb X i * (((e p).1 : ℝ) + 1))⁻¹ := by
    rcases p with ⟨⟨j,p⟩,h⟩
    dsimp at h
    subst j
    change (Vb X i * (n (setup X) ⟨i,p⟩ : ℝ))⁻¹ = _
    rw [site_card]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  simp_rw [hn]
  rw [he]
  rw [← Finset.sum_subtype (P X i) (by simp) (fun p : ℕ => (Vb X i * ((p : ℝ) + 1))⁻¹)]
  have hv := V_positive_or_zero X i
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹
      ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [mul_inv]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        simpa only [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p + 1) hp0).mpr (by linarith)
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ ≤ 1 := by by_cases hh : Vb X i = 0 <;> simp [hh]

theorem arrival_mass : (∑ b : Arrivals (setup X), ∏ i, nu (setup X) (b i).1) ≤ 1 := by
  rw [← Fintype.prod_sum (fun i (p : {p : (setup X).S // (setup X).band p = i}) => nu (setup X) p.1)]
  apply Finset.prod_le_one₀
  · intro i _
    exact Finset.sum_nonneg (fun p _ => nu_ge_zero X p.1)
  · intro i _
    exact mass_one_band X i

end
end Dirty.CompChoices274
end


-- 原模块 CompCount274
section
namespace Dirty.CompCount274
open Count
noncomputable section
open Classical

/-- Count a window of quotient values; zero divisors are harmless. -/
theorem window_count (hT : Count.T1) (rho : ℝ) (P : PositionSet rho)
    (z : Vec) (hz : z ∈ P.points) (D : ℤ) (T : ℝ) (hT0 : 0 ≤ T) :
    (((P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)).card : ℕ) : ℝ)
      ≤ 16 * (2 * T + 1) := by
  let Q : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋
  let S : Finset Vec := P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)
  have hin : S ⊆ Q.biUnion (fun j => detFiber P z (D * j)) := by
    intro w hw
    obtain ⟨hp, hd, hb⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_biUnion.mpr
    refine ⟨det z w / D, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      have hu : det z w / D ≤ ⌊T⌋ := Int.le_floor.mpr (le_trans (le_abs_self _) hb)
      have hl : -(det z w / D) ≤ ⌊T⌋ := by
        apply Int.le_floor.mpr
        push_cast
        exact le_trans (neg_le_abs _) hb
      exact ⟨by omega, hu⟩
    · apply Finset.mem_filter.mpr
      exact ⟨hp, (Int.mul_ediv_cancel' hd).symm⟩
  have hc : S.card ≤ Q.card * 16 := calc
    S.card ≤ (Q.biUnion (fun j => detFiber P z (D * j))).card := Finset.card_le_card hin
    _ ≤ ∑ j ∈ Q, (detFiber P z (D * j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Q, 16 := Finset.sum_le_sum (fun j _ => hT.2 rho P z hz (D*j))
    _ = Q.card * 16 := by simp
  have hf : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT0
  have hqZ : (Q.card : ℤ) = 2 * ⌊T⌋ + 1 := by
    dsimp [Q]
    rw [Int.card_Icc_of_le (a := -⌊T⌋) (b := ⌊T⌋) (by omega)]
    ring
  have hqR : (Q.card : ℝ) = 2 * (⌊T⌋ : ℝ) + 1 := by exact_mod_cast hqZ
  have hq : (Q.card : ℝ) ≤ 2 * T + 1 := by
    rw [hqR]
    linarith [Int.floor_le T]
  change (S.card : ℝ) ≤ _
  have hcR : (S.card : ℝ) ≤ (Q.card : ℝ) * 16 := by exact_mod_cast hc
  nlinarith

end
end Dirty.CompCount274
end


-- 原模块 DirtyT4
section
/-!
# T4 of Dirty: the comparison bound for `I = ∅` and its mirror (the paper line 810, first
sentence) and (eq:dirtynorm) (lines 793, 812), frozen statements. Imports `DirtyDefs` by name.
`Ψ^comp` enters only through the two properties line 810 uses: `|Ψ^comp| ≤ Cc L^{3A_0}/Y`, and
`Ψ^comp ≠ 0 → |t| ≤ Ct Y` with `t = det(z,z')/D`. The comparison bounds for `I` or `St` nonempty (line 810,
second and third sentences; they use (eq:box) from the proof of lem:clean) enter `DirtyNorm` as a named
hypothesis with constant `Cx`. The conclusion has the form `Reg.Root` consumes:
`IsBound (MB D AAA St I B) c` for the paper's `AAA = AAAof (setup X) good (kPsi X k)`.
-/

namespace Dirty

open Reg Count

/-- Line 810, first sentence: `F^comp ≤ 16 (2 Ct + 1) Cc L^{3A_0}` when `I = ∅`. -/
def CompF0 : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ (St : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B),
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St ∅ B) t ≤
        16 * (2 * Ct + 1) * Cc * L ^ (3 * A0)

/-- Line 810, first sentence, mirror: `Bk^comp ≤ 16 (2 Ct + 1) Cc L^{3A_0}` when `St = ∅`. -/
def CompBk0 : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ (I : Finset (Fin X.K)) (B : ℕ) (s : QuadB (setup X) B),
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) ∅ I B) s ≤
        16 * (2 * Ct + 1) * Cc * L ^ (3 * A0)

/-- (eq:dirtynorm), line 793 with the paragraph "Norms" (line 812): for `(St, I) ≠ (∅, ∅)`,
`‖M_B^{St,I}‖ ≤ C (ε^{1/2} + B^K L^{3A_0} (f^{-1/2} + Y^{-0.05}))` with `ε = B (J+1)^{-K} + B^K f^{-1/4} ≤ K+1`
and `C = 16 ηm² ψm max(1, v₀⁻¹)^K √(K+1) + 16 (2 Ct + 1) Cc + Cx`. Hypotheses: those of T3, the two
properties of `Ψ^comp`, and (named, line 810) the comparison bounds for `I ≠ ∅` and `St ≠ ∅`. -/
def DirtyNorm : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct Cx : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ s, good s → Test2 X s) →
    1 ≤ k.Y → 0 < L → 0 ≤ Ct → 0 ≤ Cx →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ B : ℕ, 1 ≤ B →
    (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1 →
    (∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) →
    (∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) B,
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) s ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) →
    ∀ (St I : Finset (Fin X.K)), ¬ (St = ∅ ∧ I = ∅) →
      IsBound (MB (setup X) (AAAof (setup X) good (kPsi X k)) St I B)
        ((16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K * Real.sqrt ((X.K : ℝ) + 1) +
            16 * (2 * Ct + 1) * Cc + Cx) *
          (Real.sqrt ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
            (B : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ)))))

/-- T4 root. -/
def T4 : Prop := CompF0 ∧ CompBk0 ∧ DirtyNorm

/-- Non-vacuity of T4 on the paper's matrix with the paper's comparison coefficient `cmpM1`: data
satisfying every hypothesis of `DirtyNorm` with `good = Good X k`, and a pair `(St, I) ≠ (∅, ∅)` for which
`M_B^{St,I}` has a nonzero entry. -/
def T4NonVac : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct Cx : ℝ) (B : ℕ),
    k.cmp = cmpM1 L A0 k.Y ∧
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧
    1 ≤ k.Y ∧ 0 < L ∧ 0 ≤ Ct ∧ 0 ≤ Cx ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) ∧
    1 ≤ B ∧
    (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1 ∧
    (∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) t ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) ∧
    (∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) B,
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) s ≤
        Cx * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) ∧
    ∃ (St I : Finset (Fin X.K)), ¬ (St = ∅ ∧ I = ∅) ∧
      MB (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) St I B ≠ 0

end Dirty
end


-- 原模块 CompCol274
section
set_option maxHeartbeats 1000000

namespace Dirty.CompCol274
open Reg Count CompChoices274 CompCount274
noncomputable section
open Classical

abbrev state {D : Setup} {B : ℕ} (q : QuadB D B) : State D := q.1.1.1

variable (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B)

abbrev Active := {q : QuadB (setup X) B //
  MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1 ≠ 0}

theorem support (q : Active X k good St B t) :
    Joined (setup X) (state q.1) (state t) ∧ kComp X k (state q.1) (state t) ≠ 0 := by
  have hh : AAAof (setup X) good (kComp X k) (state q.1) (state t) ≠ 0 := by
    intro hz
    exact q.property (by simp only [MSI, hz, zero_mul])
  unfold AAAof at hh
  split_ifs at hh with hc
  · exact ⟨hc.1, fun hz => hh (by rw [hz, mul_zero])⟩
  · exact (hh rfl).elim

def key (q : Active X k good St B t) :
    Omissions (setup X) (state t) × Arrivals (setup X) :=
  ⟨omission (setup X) (state q.1) (state t) (support X k good St B t q).1,
   enumerate (setup X) (grp (state q.1) \ grp (state t))
     (joined_difference (setup X) _ _ (support X k good St B t q).1)⟩

theorem differences (q r : Active X k good St B t)
    (h : key X k good St B t q = key X k good St B t r) :
    grp (state t) \ grp (state q.1) = grp (state t) \ grp (state r.1) ∧
    grp (state q.1) \ grp (state t) = grp (state r.1) \ grp (state t) := by
  constructor
  · rw [← omission_range (setup X) (state q.1) (state t) (support X k good St B t q).1,
      ← omission_range (setup X) (state r.1) (state t) (support X k good St B t r).1]
    exact congrArg (fun a : Omissions (setup X) (state t) => Finset.univ.image (fun i => (a i).1))
      (congrArg Prod.fst h)
  · rw [← enumeration_range (setup X) _ (joined_difference (setup X) _ _ (support X k good St B t q).1),
      ← enumeration_range (setup X) _ (joined_difference (setup X) _ _ (support X k good St B t r).1)]
    exact congrArg (fun b : Arrivals (setup X) => Finset.univ.image (fun i => (b i).1))
      (congrArg Prod.snd h)

theorem fixed_D (q r : Active X k good St B t)
    (h : key X k good St B t q = key X k good St B t r) :
    Dprod X (state q.1) (state t) = Dprod X (state r.1) (state t) := by
  have hd := (differences X k good St B t q r h).1
  have hi : grp (state q.1) ∩ grp (state t) = grp (state r.1) ∩ grp (state t) := by
    ext p
    have hh := Finset.ext_iff.mp hd p
    simp only [Finset.mem_sdiff, Finset.mem_inter] at *
    tauto
  unfold Dprod
  rw [hi]

theorem active_count (h4 : Count.T1) (hS : Dirty.DetS) (T : ℝ) (hT : 0 ≤ T)
    (hs : ∀ z z' D a b, PsiComp k z z' D a b ≠ 0 →
      |((det z z' / D : ℤ) : ℝ)| ≤ T)
    (c : Omissions (setup X) (state t) × Arrivals (setup X)) :
    (Fintype.card {q : Active X k good St B t // key X k good St B t q = c} : ℝ)
      ≤ 16 * (2 * T + 1) := by
  let F := {q : Active X k good St B t // key X k good St B t q = c}
  by_cases hne : Nonempty F
  · obtain ⟨r⟩ := hne
    let d := Dprod X (state r.1.1) (state t)
    let S := X.Zz.points.filter (fun z => (d : ℤ) ∣ det (pos (state t)).1 z ∧
      |((det (pos (state t)).1 z / d : ℤ) : ℝ)| ≤ T)
    have hm (q : F) : (pos (state q.1.1)).1 ∈ S := by
      have hn := (support X k good St B t q.1).2
      change PsiComp k (pos (state q.1.1)).1 (pos (state t)).1
        (Dprod X (state q.1.1) (state t)) (aprod X (state q.1.1) (state t))
        (bprod X (state q.1.1) (state t)) ≠ 0 at hn
      have hD := fixed_D X k good St B t q.1 r.1 (q.2.trans r.2.symm)
      rw [hD] at hn
      have hd : (d : ℤ) ∣ det (pos (state q.1.1)).1 (pos (state t)).1 := by
        by_contra hz
        exact hn (by simp [PsiComp, env, d, hz])
      have hb := hs _ _ _ _ _ hn
      have hrev : det (pos (state t)).1 (pos (state q.1.1)).1 =
          -det (pos (state q.1.1)).1 (pos (state t)).1 := by unfold det; ring
      refine Finset.mem_filter.mpr ⟨(pos (state q.1.1)).2, ?_, ?_⟩
      · rw [hrev]
        exact dvd_neg.mpr hd
      · rw [hrev, Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg]
        exact hb
    let f : F → S := fun q => ⟨(pos (state q.1.1)).1, hm q⟩
    have hf : Function.Injective f := by
      intro q r hqr
      have hvv : (pos (state q.1.1)).1 = (pos (state r.1.1)).1 :=
        congrArg (fun x : S => x.1) hqr
      have hv : pos (state q.1.1) = pos (state r.1.1) := Subtype.ext hvv
      have hd := differences X k good St B t q.1 r.1 (q.2.trans r.2.symm)
      have he := hS (setup X) (AAAof (setup X) good (kComp X k)) St ∅
        q.1.1.1 r.1.1.1 t.1 q.1.2 r.1.2 hv hd.1 hd.2
      exact Subtype.ext (Subtype.ext (Subtype.ext he))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hc
    have hcR : (Fintype.card F : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hc
    exact hcR.trans (window_count h4 X.ρ X.Zz (pos (state t)).1 (pos (state t)).2 d T hT)
  · haveI : IsEmpty F := not_nonempty_iff.mp hne
    change (Fintype.card F : ℝ) ≤ _
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero]
    positivity

theorem col_estimate (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS)
    (H T : ℝ) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hn : ∀ z z' D a b, ‖PsiComp k z z' D a b‖ ≤ H)
    (hs : ∀ z z' D a b, PsiComp k z z' D a b ≠ 0 →
      |((det z z' / D : ℤ) : ℝ)| ≤ T) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St ∅ B) t
      ≤ 16 * (2*T+1) * H := by
  let A := Active X k good St B t
  let C := Omissions (setup X) (state t) × Arrivals (setup X)
  let N : ℝ := (((X.J : ℝ) + 1) ^ X.K)⁻¹
  let w : C → ℝ := fun c => H * N * ∏ i, nu (setup X) (c.2 i).1
  let term : QuadB (setup X) B → ℝ := fun q =>
    ‖MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1‖ *
      (gw (setup X) q.1 / gw (setup X) t.1)
  have hw (c : C) : 0 ≤ w c := by
    apply mul_nonneg (mul_nonneg hH (by dsimp [N]; positivity))
    exact Finset.prod_nonneg (fun i _ => nu_ge_zero X (c.2 i).1)
  have ht (q : A) : term q.1 ≤ w (key X k good St B t q) := by
    have he := hF (setup X) good (kComp X k) (V_positive_or_zero X) St ∅ q.1.1 t.1
    simp at he
    dsimp [term]
    rw [he]
    split_ifs with hc
    · erw [enumeration_product (setup X) _
        (joined_difference (setup X) _ _ (support X k good St B t q).1)]
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right
        · exact hn _ _ _ _ _
        · positivity
      · exact Finset.prod_nonneg (fun i _ => nu_ge_zero X _)
    · exact hw _
  have hrestrict : (∑ q : QuadB (setup X) B, term q) = ∑ q : A, term q.1 := by
    let fs := Finset.univ.filter (fun q : QuadB (setup X) B =>
      MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1 ≠ 0)
    have hsub : (∑ q ∈ fs, term q) = ∑ q : A, term q.1 :=
      Finset.sum_subtype fs (by intro q; simp [fs]) term
    rw [← hsub]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hq
    have hz : MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1 = 0 :=
      by simpa [fs] using hq
    simp [term, hz]
  have hb : ∑ q : A, term q.1 ≤ 16 * (2*T+1) * ∑ c : C, w c := by
    calc
      ∑ q : A, term q.1 ≤ ∑ q : A, w (key X k good St B t q) :=
        Finset.sum_le_sum (fun q _ => ht q)
      _ = ∑ c : C, (Fintype.card {q : A // key X k good St B t q = c} : ℝ) * w c := by
        rw [← Fintype.sum_fiberwise (key X k good St B t)]
        apply Finset.sum_congr rfl
        intro c _
        calc
          (∑ q : {q : A // key X k good St B t q = c}, w (key X k good St B t q.1))
            = ∑ _q : {q : A // key X k good St B t q = c}, w c :=
              Finset.sum_congr rfl (fun q _ => congrArg w q.property)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ c : C, (16*(2*T+1)) * w c := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (active_count X k good St B t h4 hS T hT hs c) (hw c)
      _ = 16*(2*T+1) * ∑ c : C, w c := (Finset.mul_sum _ _ _).symm
  have hm : ∑ c : C, w c ≤ H := by
    have hcount : (Fintype.card (Omissions (setup X) (state t)) : ℝ) * N = 1 := by
      rw [omission_card]
      dsimp [N]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    have he : (∑ c : C, w c) =
        (Fintype.card (Omissions (setup X) (state t)) : ℝ) * N * H *
          (∑ b : Arrivals (setup X), ∏ i, nu (setup X) (b i).1) := by
      dsimp [C, w]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [he, hcount, one_mul]
    exact (mul_le_mul_of_nonneg_left (arrival_mass X) hH).trans_eq (mul_one H)
  change (∑ q : QuadB (setup X) B, term q) ≤ _
  rw [hrestrict]
  exact hb.trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem compF0 (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS) : Dirty.CompF0 := by
  intro X k L A0 Cc Ct good hY hCt hn hs St B t
  have hY0 : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have hH : 0 ≤ Cc * L ^ (3*A0) / k.Y :=
    (norm_nonneg (PsiComp k e1 e1 1 1 1)).trans (hn e1 e1 1 1 1)
  have hh := col_estimate X k good St B t h4 hF hS
    (Cc * L ^ (3*A0) / k.Y) (Ct*k.Y) hH (mul_nonneg hCt hY0.le) hn hs
  have hC : 0 ≤ Cc * L ^ (3*A0) := by
    have := (le_div_iff₀ hY0).mp hH
    simpa using this
  apply hh.trans
  calc
    16 * (2 * (Ct*k.Y) + 1) * (Cc * L ^ (3*A0) / k.Y)
        = 16 * (2 * Ct + 1/k.Y) * (Cc * L ^ (3*A0)) := by field_simp [ne_of_gt hY0] <;> ring
    _ ≤ 16 * (2*Ct+1) * (Cc * L ^ (3*A0)) := by
      apply mul_le_mul_of_nonneg_right _ hC
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := (div_le_one hY0).mpr hY
      linarith
    _ = 16 * (2*Ct+1) * Cc * L ^ (3*A0) := by ring

end
end Dirty.CompCol274
end


-- 原模块 CompMirror274
section
namespace Dirty.CompMirror274
open Reg Count
noncomputable section
open Classical

/-- Both asymmetric factors are reversed. No parity assumption is needed. -/
def reverse (k : Kern) : Kern :=
  { k with ψ1 := fun x => k.ψ1 (-x), cmp := fun j => k.cmp (-j) }

theorem det_reverse (z z' : Vec) : det z' z = -det z z' := by
  dsimp [det]
  ring

theorem env_reverse (k : Kern) (z z' : Vec) (D a b : ℕ) :
    env (reverse k) z z' D a b = env k z' z D b a := by
  dsimp [env, reverse]
  rw [det_reverse z z']
  by_cases hd : (D : ℤ) ∣ det z z'
  · simp only [hd, dvd_neg.mpr hd, ite_true, Int.neg_ediv_of_dvd hd,
      Int.cast_neg, neg_div]
    ring
  · simp only [dvd_neg, hd, ite_false]

theorem psi_reverse (k : Kern) (z z' : Vec) (D a b : ℕ) :
    PsiComp (reverse k) z z' D a b = PsiComp k z' z D b a := by
  by_cases hd : (D : ℤ) ∣ det z z'
  · rw [PsiComp, PsiComp, env_reverse, det_reverse z z', Int.neg_ediv_of_dvd hd]
    dsimp [reverse]
    congr 2
    ring
  · have hd' : ¬ (D : ℤ) ∣ det z' z := by simpa only [det_reverse z z', dvd_neg] using hd
    simp [PsiComp, env, hd, hd']

theorem kernel_reverse (X : Data) (k : Kern) (s t : State (setup X)) :
    kComp X (reverse k) s t = kComp X k t s := by
  dsimp [kComp, Dprod, aprod, bprod]
  rw [psi_reverse, Finset.inter_comm (grp s) (grp t)]

theorem transpose_entry (D : Setup) (A : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (q r : Quad D) :
    MSI D (fun s t => A t s) I St r q = MSI D A St I q r := by
  unfold MSI
  have he : (∏ p ∈ (grp r.1.1 ∪ grp q.1.1)ᶜ,
      if r.1.2 p = q.1.2 p then (1 : ℂ) else 0) =
      ∏ p ∈ (grp q.1.1 ∪ grp r.1.1)ᶜ,
      if q.1.2 p = r.1.2 p then (1 : ℂ) else 0 := by
    simp only [Finset.union_comm, eq_comm]
  rw [he]
  ring

theorem reverse_A (X : Data) (k : Kern) (good : State (setup X) → Prop) :
    AAAof (setup X) good (kComp X (reverse k)) =
      fun s t => AAAof (setup X) good (kComp X k) t s := by
  funext s t
  have hj : Joined (setup X) s t ↔ Joined (setup X) t s := by
    simp only [Reg.Joined, Finset.inter_comm]
  have hc : (Joined (setup X) s t ∧ good s ∧ good t) ↔
      (Joined (setup X) t s ∧ good t ∧ good s) := by tauto
  simp only [AAAof, kernel_reverse, hc]

theorem reverse_MB (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (s t : QuadB (setup X) B) :
    MB (setup X) (AAAof (setup X) good (kComp X (reverse k))) I St B t s =
      MB (setup X) (AAAof (setup X) good (kComp X k)) St I B s t := by
  rw [reverse_A]
  exact transpose_entry (setup X) (AAAof (setup X) good (kComp X k)) St I s.1 t.1

theorem compBk0 (hF : Dirty.CompF0) : Dirty.CompBk0 := by
  intro X k L A0 Cc Ct good hY hCt hnorm hsupp I B s
  have hn : ∀ (z z' : Vec) (D a b : ℕ),
      ‖PsiComp (reverse k) z z' D a b‖ ≤ Cc * L ^ (3 * A0) / (reverse k).Y := by
    intro z z' D a b
    rw [psi_reverse]
    exact hnorm z' z D b a
  have ht : ∀ (z z' : Vec) (D a b : ℕ),
      PsiComp (reverse k) z z' D a b ≠ 0 →
        |((det z z' / D : ℤ) : ℝ)| ≤ Ct * (reverse k).Y := by
    intro z z' D a b hh
    have hd : (D : ℤ) ∣ det z z' := by
      by_contra hd
      exact hh (by simp [PsiComp, env, hd])
    rw [psi_reverse] at hh
    have h := hsupp z' z D b a hh
    simpa only [det_reverse z z', Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg, reverse] using h
  have hb := hF X (reverse k) L A0 Cc Ct good hY hCt hn ht I B s
  have he : colW (setup X)
      (MB (setup X) (AAAof (setup X) good (kComp X (reverse k))) I ∅ B) s =
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) ∅ I B) s := by
    unfold colW rowW
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun v : ℂ => ‖v‖ * (gw (setup X) t.1 / gw (setup X) s.1))
      (reverse_MB X k good ∅ I B s t)
  rw [he] at hb
  exact hb

end
end Dirty.CompMirror274
end


-- 原模块 NormLinear279
section
namespace Dirty.Norm279
open Reg Matrix

lemma kPsi_sub (X : Data) (k : Kern) (s t : State (setup X)) :
    kPsi X k s t = kRaw X k s t - kComp X k s t := by
  simp only [kPsi, kRaw, kComp, Psi, PsiRaw, PsiComp, mul_sub]

lemma AAAof_sub (D : Setup) (good : State D → Prop)
    (a b : State D → State D → ℂ) :
    AAAof D good (fun s t => a s t - b s t) = AAAof D good a - AAAof D good b := by
  classical
  ext s t
  simp only [AAAof, Matrix.sub_apply]
  split_ifs <;> simp [mul_sub]

lemma MSI_sub (D : Setup) (a b : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) :
    MSI D (a - b) St I = MSI D a St I - MSI D b St I := by
  ext s t
  simp only [MSI, Matrix.sub_apply, sub_mul]

lemma MB_sub (D : Setup) (a b : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) :
    MB D (a - b) St I B = MB D a St I B - MB D b St I B := by
  ext s t
  simp only [MB, MSI, Matrix.submatrix_apply, Matrix.sub_apply, sub_mul]

lemma MB_kPsi (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin (setup X).K)) (B : ℕ) :
    MB (setup X) (AAAof (setup X) good (kPsi X k)) St I B =
      MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B -
      MB (setup X) (AAAof (setup X) good (kComp X k)) St I B := by
  have h : kPsi X k = fun s t => kRaw X k s t - kComp X k s t :=
    funext fun s => funext fun t => kPsi_sub X k s t
  rw [h, AAAof_sub, MB_sub]

lemma normSq_euclidean {ι : Type} [Fintype ι] (x : ι → ℂ) :
    normSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma bound_norm {m n : Type} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} {c : ℝ} (h : IsBound M c) (x : n → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.1 (norm_nonneg _))).mp
  simpa only [normSq_euclidean, mul_pow] using h.2 x

lemma isBound_sub {m n : Type} [Fintype m] [Fintype n]
    {M N : Matrix m n ℂ} {c d : ℝ} (hM : IsBound M c) (hN : IsBound N d) :
    IsBound (M - N) (c + d) := by
  refine ⟨add_nonneg hM.1 hN.1, fun x => ?_⟩
  have h : ‖(WithLp.toLp 2 ((M - N) *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      (c + d) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ := by
    calc
      _ = ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m) -
          WithLp.toLp 2 (N *ᵥ x)‖ := by rw [Matrix.sub_mulVec, WithLp.toLp_sub]
      _ ≤ ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ +
          ‖(WithLp.toLp 2 (N *ᵥ x) : EuclideanSpace ℂ m)‖ := norm_sub_le _ _
      _ ≤ c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ +
          d * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ :=
        add_le_add (bound_norm hM x) (bound_norm hN x)
      _ = _ := (add_mul _ _ _).symm
  simpa only [normSq_euclidean, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hM.1 hN.1) (norm_nonneg _))).mpr h

lemma isBound_mono {m n : Type} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} {c d : ℝ} (h : IsBound M c) (hcd : c ≤ d) : IsBound M d := by
  refine ⟨h.1.trans hcd, fun x => (h.2 x).trans ?_⟩
  apply mul_le_mul_of_nonneg_right ((sq_le_sq₀ h.1 (h.1.trans hcd)).mpr hcd)
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Dirty.Norm279
end


-- 原模块 NormScalar279
section
namespace Dirty.Norm279
open Reg Matrix

lemma sqrt_pair_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt ((a * b) * (a * c)) ≤ a * Real.sqrt c * Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hc]
    exact le_of_eq (by ring)

lemma sqrt_mixed_le (H δ u : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) (hd : δ ≤ u ^ 2) :
    Real.sqrt (H * (H * δ)) ≤ H * u := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hH hu, ?_⟩
  calc
    H * (H * δ) = H ^ 2 * δ := by ring
    _ ≤ H ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hd (sq_nonneg H)
    _ = _ := (mul_pow H u 2).symm

lemma schur_pair (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : ∀ t, colW D M t ≤ a * b) (hBk : ∀ s, rowW D M s ≤ a * c) :
    IsBound M (a * Real.sqrt c * Real.sqrt b) :=
  isBound_mono (hs D B M (a * b) (a * c) hF hBk) (sqrt_pair_le a b c ha hb hc)

lemma schur_mixed (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (H δ u : ℝ)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hd : δ ≤ u ^ 2)
    (hF : ∀ t, colW D M t ≤ H) (hBk : ∀ s, rowW D M s ≤ H * δ) :
    IsBound M (H * u) :=
  isBound_mono (hs D B M H (H * δ) hF hBk) (sqrt_mixed_le H δ u hH hu hd)

lemma schur_mixed_swap (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (H δ u : ℝ)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hd : δ ≤ u ^ 2)
    (hF : ∀ t, colW D M t ≤ H * δ) (hBk : ∀ s, rowW D M s ≤ H) :
    IsBound M (H * u) := by
  apply isBound_mono (hs D B M (H * δ) H hF hBk)
  simpa only [mul_comm (H * δ) H] using sqrt_mixed_le H δ u hH hu hd

lemma schur_equal (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ t, colW D M t ≤ H) (hBk : ∀ s, rowW D M s ≤ H) : IsBound M H := by
  simpa only [Real.sqrt_mul_self hH] using hs D B M H H hF hBk

lemma comp_powers (f Y : ℝ) (hf : 1 ≤ f) (hY : 1 ≤ Y) :
    let δ := f⁻¹ + Y ^ (-(0.1 : ℝ))
    let u := f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))
    0 ≤ δ ∧ 0 ≤ u ∧ δ ≤ u ∧ δ ≤ u ^ 2 := by
  dsimp only
  have hf0 : 0 ≤ f := le_trans zero_le_one hf
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  have ha : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hf0 _
  have hb : 0 ≤ Y ^ (-(0.05 : ℝ)) := Real.rpow_nonneg hY0 _
  have ha2 : (f ^ (-(1 / 2 : ℝ))) ^ 2 = f⁻¹ := by
    rw [← Real.rpow_mul_natCast hf0]
    norm_num [Real.rpow_neg_one]
  have hb2 : (Y ^ (-(0.05 : ℝ))) ^ 2 = Y ^ (-(0.1 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hY0]
    norm_num
  have hfstep : f⁻¹ ≤ f ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hYstep : Y ^ (-(0.1 : ℝ)) ≤ Y ^ (-(0.05 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  refine ⟨add_nonneg (inv_nonneg.mpr hf0) (Real.rpow_nonneg hY0 _),
    add_nonneg ha hb, add_le_add hfstep hYstep, ?_⟩
  nlinarith [mul_nonneg ha hb]

lemma comp_large (q x U Λ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hU : 1 ≤ U)
    (hΛ : 0 ≤ Λ) : q * Λ ≤ (q + x) * U * Λ := by
  apply mul_le_mul_of_nonneg_right _ hΛ
  calc
    q ≤ q + x := le_add_of_nonneg_right hx
    _ ≤ (q + x) * U := le_mul_of_one_le_right (add_nonneg hq hx) hU

lemma comp_small (q x U Λ δ : ℝ) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hΛ : 0 ≤ Λ) (hd : 0 ≤ δ) :
    x * U * Λ * δ ≤ ((q + x) * U * Λ) * δ := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hq) hU) hΛ) hd

lemma final_sum (a q r t : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ht : 0 ≤ t) : a * r + q * t ≤ (a + q) * (r + t) := by
  nlinarith [mul_nonneg ha ht, mul_nonneg hq hr]

end Dirty.Norm279
end


-- 原模块 DirtyNorm279
section
namespace Dirty.Norm279
open Reg Matrix

/-- Uses exactly the seven frozen pieces, in the order supplied to the gate. -/
theorem dirtyNorm (hs : Dirty.Schur) (hF0 : Dirty.RawF0) (hBk0 : Dirty.RawBk0)
    (hF1 : Dirty.RawF1) (hBk1 : Dirty.RawBk1)
    (hC0 : Dirty.CompF0) (hCB0 : Dirty.CompBk0) : Dirty.DirtyNorm := by
  intro X k f v0 ηm ψm L A0 Cc Ct Cx good hBand hv0 hV hf hw hη hψ hg
    hY hL hCt hCx hcomp hsupport B hB heps hCF hCB St I hdirty
  change Finset (Fin (setup X).K) at St I
  let e : ℝ := (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
    (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))
  let T : ℝ := (X.K : ℝ) + 1
  let c0 : ℝ := 16 * ηm ^ 2 * ψm
  let c1 : ℝ := c0 * (max 1 v0⁻¹) ^ X.K
  let Λ : ℝ := L ^ (3 * A0)
  let U : ℝ := (B : ℝ) ^ X.K
  let q : ℝ := 16 * (2 * Ct + 1) * Cc
  let δ : ℝ := f⁻¹ + k.Y ^ (-(0.1 : ℝ))
  let u : ℝ := f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ))
  let H : ℝ := (q + Cx) * U * Λ
  have hη0 : 0 ≤ ηm := (abs_nonneg (k.η 0)).trans (hη 0)
  have hψ0 : 0 ≤ ψm := (abs_nonneg (k.ψ1 0)).trans (hψ 0)
  have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
  have hw1 : 1 ≤ (max 1 v0⁻¹) ^ X.K := one_le_pow₀ (le_max_left _ _)
  have hc01 : c0 ≤ c1 := le_mul_of_one_le_right hc0 hw1
  have hc1 : 0 ≤ c1 := hc0.trans hc01
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have heT : e ≤ T := heps
  have hT1 : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hc0T : c0 ≤ c1 * T := hc01.trans (le_mul_of_one_le_right hc1 hT1)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hL _
  have hYpos : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have hCc : 0 ≤ Cc := by
    have hh : 0 ≤ Cc * (Λ / k.Y) := by
      simpa only [Λ, mul_div_assoc] using
        (norm_nonneg (PsiComp k (0, 0) (0, 0) 0 0 0)).trans (hcomp (0, 0) (0, 0) 0 0 0)
    have hp : 0 < Λ / k.Y := div_pos hΛ hYpos
    nlinarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hU1 : 1 ≤ U := one_le_pow₀ (by exact_mod_cast hB)
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  obtain ⟨hd0, hu0, hdu, hdu2⟩ := comp_powers f k.Y hf hY
  change 0 ≤ δ at hd0
  change 0 ≤ u at hu0
  change δ ≤ u at hdu
  change δ ≤ u ^ 2 at hdu2
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (add_nonneg hq hCx) hU0) hΛ.le
  let Mr := MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B
  let Mc := MB (setup X) (AAAof (setup X) good (kComp X k)) St I B
  have hrF : ∀ t, colW (setup X) Mr t ≤ c1 * T := by
    intro t
    by_cases hI : I = ∅
    · subst I
      exact (hF0 X k ηm ψm good hη hψ St B t).trans hc0T
    · exact (hF1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I
        (Finset.nonempty_iff_ne_empty.mpr hI) B t).trans (mul_le_mul_of_nonneg_left heT hc1)
  have hrBk : ∀ s, rowW (setup X) Mr s ≤ c1 * T := by
    intro s
    by_cases hSt : St = ∅
    · subst St
      exact (hBk0 X k ηm ψm good hη hψ I B s).trans hc0T
    · exact (hBk1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I
        (Finset.nonempty_iff_ne_empty.mpr hSt) B s).trans (mul_le_mul_of_nonneg_left heT hc1)
  have hr : IsBound Mr (c1 * Real.sqrt T * Real.sqrt e) := by
    by_cases hI : I = ∅
    · have hSt : St.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro hh
        exact hdirty ⟨hh, hI⟩)
      have hh := schur_pair hs (setup X) B Mr c1 T e hc1 hT0 he0 hrF
        (hBk1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I hSt B)
      convert hh using 1 <;> ring
    · exact schur_pair hs (setup X) B Mr c1 e T hc1 he0 hT0
        (hF1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I
          (Finset.nonempty_iff_ne_empty.mpr hI) B) hrBk
  have hsmallF (hI : I.Nonempty) : ∀ t, colW (setup X) Mc t ≤ H * δ := by
    intro t
    exact (hCF St I hI t).trans (comp_small q Cx U Λ δ hq hU0 hΛ.le hd0)
  have hsmallB (hSt : St.Nonempty) : ∀ s, rowW (setup X) Mc s ≤ H * δ := by
    intro s
    exact (hCB St I hSt s).trans (comp_small q Cx U Λ δ hq hU0 hΛ.le hd0)
  have hc : IsBound Mc (H * u) := by
    by_cases hI : I = ∅
    · have hSt : St.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro hh
        exact hdirty ⟨hh, hI⟩)
      apply schur_mixed hs (setup X) B Mc H δ u hH hu0 hdu2
      · intro t
        subst I
        exact (hC0 X k L A0 Cc Ct good hY hCt hcomp hsupport St B t).trans
          (comp_large q Cx U Λ hq hCx hU1 hΛ.le)
      · exact hsmallB hSt
    · have hIn : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
      by_cases hSt : St = ∅
      · apply schur_mixed_swap hs (setup X) B Mc H δ u hH hu0 hdu2 (hsmallF hIn)
        intro s
        subst St
        exact (hCB0 X k L A0 Cc Ct good hY hCt hcomp hsupport I B s).trans
          (comp_large q Cx U Λ hq hCx hU1 hΛ.le)
      · apply isBound_mono (schur_equal hs (setup X) B Mc (H * δ)
          (mul_nonneg hH hd0) (hsmallF hIn)
          (hsmallB (Finset.nonempty_iff_ne_empty.mpr hSt)))
        exact mul_le_mul_of_nonneg_left hdu hH
  have hsum : c1 * Real.sqrt T * Real.sqrt e + H * u ≤
      (c1 * Real.sqrt T + (q + Cx)) * (Real.sqrt e + U * Λ * u) := by
    calc
      _ = (c1 * Real.sqrt T) * Real.sqrt e + (q + Cx) * (U * Λ * u) := by
        dsimp [H]
        ring
      _ ≤ _ := final_sum (c1 * Real.sqrt T) (q + Cx) (Real.sqrt e) (U * Λ * u)
        (mul_nonneg hc1 (Real.sqrt_nonneg T)) (add_nonneg hq hCx)
        (Real.sqrt_nonneg e) (mul_nonneg (mul_nonneg hU0 hΛ.le) hu0)
  have hfinal := isBound_mono (isBound_sub hr hc) hsum
  rw [MB_kPsi]
  convert hfinal using 1 <;> dsimp [Mr, Mc, c1, c0, T, q, e, U, Λ, u] <;> ring

end Dirty.Norm279
end


-- 原模块 T4Root283
section
/-- Assemble the unchanged T4 root from exactly its three frozen pieces. -/
theorem Dirty.t4_from_pieces283
    (hF0 : Dirty.CompF0) (hBk0 : Dirty.CompBk0) (hNorm : Dirty.DirtyNorm) :
    Dirty.T4 :=
  And.intro hF0 (And.intro hBk0 hNorm)
end


-- 原模块 AuditWitness256
section
namespace Audit256
open Reg Dirty

def s : State Reg.tiny := ⟨((0 : Fin 2), ({(0 : Fin 2)} : Finset (Fin 2))), by decide⟩
def t : State Reg.tiny := ⟨((0 : Fin 2), ({(1 : Fin 2)} : Finset (Fin 2))), by decide⟩
def q : Quad Reg.tiny := ⟨(s, fun _ => none), by intro p hp; rfl⟩
def q' : Quad Reg.tiny :=
  ⟨(t, fun (p : Fin 2) => if p = (0 : Fin 2) then some (0 : Fin 3) else none), by decide⟩
def qb : QuadB Reg.tiny 1 := ⟨q, by decide⟩
def qb' : QuadB Reg.tiny 1 := ⟨q', by decide⟩

theorem root_positive (D : Setup) (p : D.S) : 0 < Real.sqrt (Reg.n D p : ℝ) := by
  apply Real.sqrt_pos.2
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (D.L p))

theorem overlap_nonzero (D : Setup) (p : D.S) : Reg.ov D p ≠ 0 := by
  unfold Reg.ov
  exact_mod_cast (inv_ne_zero (ne_of_gt (root_positive D p)))

theorem weight_positive (D : Setup) (r : Quad D) : 0 < gw D r := by
  unfold gw
  exact Finset.prod_pos (fun p _ => inv_pos.mpr (root_positive D p))

theorem aaa_entry : AAAof Reg.tiny (fun _ => True) (fun _ _ => 1) s t = 1 := by
  have hj : Reg.Joined Reg.tiny s t := by unfold Reg.Joined; decide +kernel
  have hc : (∏ i : Fin Reg.tiny.K, (Reg.tiny.V i * ((Reg.tiny.J : ℝ) + 1))⁻¹) = 1 := by
    have hv : ∀ i : Fin Reg.tiny.K, Reg.tiny.V i = 1 := by intro i; rfl
    have hj0 : (Reg.tiny.J : ℝ) = 0 := Nat.cast_zero
    simp only [hv, hj0, zero_add, mul_one, inv_one, Finset.prod_const_one]
  simp only [AAAof, hj, and_self, ite_true, hc, Complex.ofReal_one, mul_one]

theorem nonzero_entry :
    Reg.MB Reg.tiny (AAAof Reg.tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 qb qb' ≠ 0 := by
  have hout : ∀ p ∈ (Reg.grp s ∪ Reg.grp t)ᶜ, q.1.2 p = q'.1.2 p := by decide
  have harr : ∀ p ∈ Reg.grp s \ Reg.grp t,
      q'.1.2 p = some (Reg.tiny.line (Reg.pos s) p) := by decide
  have hdep : ∀ p ∈ Reg.grp t \ Reg.grp s, q.1.2 p = none := by decide
  change (((AAAof Reg.tiny (fun _ => True) (fun _ _ => 1) s t *
    (∏ p ∈ (Reg.grp s ∪ Reg.grp t)ᶜ, if q.1.2 p = q'.1.2 p then 1 else 0)) *
    (∏ p ∈ Reg.grp s \ Reg.grp t,
      if Reg.tiny.band p ∈ (Finset.univ : Finset (Fin Reg.tiny.K)) then
        (if q'.1.2 p = some (Reg.tiny.line (Reg.pos s) p) then 1 else 0)
      else (if q'.1.2 p = none then Reg.ov Reg.tiny p else 0))) *
    (∏ p ∈ Reg.grp t \ Reg.grp s,
      if Reg.tiny.band p ∈ (∅ : Finset (Fin Reg.tiny.K)) then
        (if q.1.2 p = some (Reg.tiny.line (Reg.pos t) p) then 1 else 0)
      else (if q.1.2 p = none then Reg.ov Reg.tiny p else 0))) ≠ 0
  rw [aaa_entry]
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero one_ne_zero
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => by simp only [hout p hp, ite_true]; exact one_ne_zero)
    · exact Finset.prod_ne_zero_iff.mpr (fun p hp => by
        simp only [Finset.mem_univ, ite_true, harr p hp]
        exact one_ne_zero)
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => by
      simp only [Finset.notMem_empty, ite_false, hdep p hp, ite_true]
      exact overlap_nonzero Reg.tiny p)

theorem nonzero_weighted :
    ‖Reg.MB Reg.tiny (AAAof Reg.tiny (fun _ => True) (fun _ _ => 1)) ∅ Finset.univ 1 qb qb'‖ *
      (gw Reg.tiny qb.1 / gw Reg.tiny qb'.1) ≠ 0 := by
  exact mul_ne_zero (norm_ne_zero_iff.mpr nonzero_entry)
    (ne_of_gt (div_pos (weight_positive Reg.tiny qb.1) (weight_positive Reg.tiny qb'.1)))

theorem nonvacuity : T2NonVac := by
  refine ⟨?_, qb, qb', nonzero_entry, nonzero_weighted⟩
  intro i
  change (0 : ℝ) ≤ 1
  norm_num

end Audit256
end


-- 原模块 DirtyT3Sep
section
/-!
# T3 of Dirty: non-vacuity with active separation (the paper lines 655, 800-808).
Imports `DirtyT3` (and through it `DirtyDefs`) by name; new statement only, no new definitions.

`T3NonVacSep` replaces `Dirty.T3NonVac` (DirtyT3.lean, node n24) as the non-vacuity target of T3 with
`I ≠ ∅`. `T3NonVac` allowed `f = 1`, `w_i = 0`, where the exceptional set of (4.15) may be every tuple,
so (eq:sep) need assert nothing at the witness. Here:
* `1 < f` (with `log f ≤ w_i`), the regime of the paper;
* every exceptional set `E` admissible for the witness state's `I` (the weight bound of `Test2`, written
 exactly as there) misses some tuple of `TfTuples X I`, so outside the `E` that `Good` provides
 (eq:sep) is asserted at some tuple;
* two omission products `D, D'` of the state and products `Z, Z'` from `ZTuples` with `DZ ≠ D'Z'`, so
 (eq:sep) at that tuple is asserted for at least two distinct values of `DZ`;
* `Good X k` (both tests) at the column state, and a nonzero weighted column sum of the paper's raw
 matrix `M^raw_{St,I}` with `good = Good X k`.
-/

namespace Dirty

open Reg Count

/-- Non-vacuity of T3 with `I ≠ ∅`, separation active: data satisfying every hypothesis of `RawF1`
(with `1 < f`) and `good = Good X k`; a quadruple `t` whose state is good; a nonempty `I` at which no
admissible exceptional set of (4.15) contains every tuple, and at which the state has two distinct values
of `DZ`; and a nonzero weighted column sum of `M^raw_{St,I}` at `t`. -/
def T3NonVacSep : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 ηm ψm : ℝ),
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 < f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧
    ∃ (St I : Finset (Fin X.K)) (hI : I.Nonempty) (B : ℕ) (t : QuadB (setup X) B),
      Good X k t.1.1.1 ∧
      (∀ E ⊆ TfTuples X I,
        (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
            ≤ Real.exp (-(X.w (I.max' hI)) / 4) →
          ∃ x ∈ TfTuples X I, x ∉ E) ∧
      (∃ Dd Dd' : ℕ, IsOmission X (grp t.1.1.1) Dd ∧ IsOmission X (grp t.1.1.1) Dd' ∧
        ∃ y ∈ ZTuples X I (I.max' hI), ∃ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i) ∧
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kRaw X k)) St I B) t ≠ 0

end Dirty
end


-- 原模块 Nv286Data
section
/-! unit: adapted from n34 gated proof by proof module.
New module and namespace, importing unchanged frozen DirtyT3Sep; cmp = 0.
Data and Good arguments reused; entry argument adapted to kRaw. -/

namespace Dirty
namespace Nv286

open Reg Count

def zu : Vec := (447, -3568)

def pts : Finset Vec := {e1, zu}

theorem mem_pts {z : Vec} (h : z ∈ pts) : z = e1 ∨ z = zu := by
  simpa [pts] using h

theorem zu_ne_e1 : zu ≠ e1 := by decide

theorem tau_pts (z : Vec) (h : z ∈ pts) : tau (-1/8 : ℝ) z = 1 := by
  rcases mem_pts h with rfl | rfl <;> norm_num [tau, e1, zu]

def Zz0 : PositionSet (-1/8 : ℝ) where
  points := pts
  primitive := by
    intro z hz
    rcases mem_pts hz with rfl | rfl
    · norm_num [Primitive, e1]
    · norm_num [Primitive, zu]
  root_mem := by simp [pts]
  ratio_bounds := by
    intro z hz z' hz'
    rw [tau_pts z hz, tau_pts z' hz']
    norm_num

def wfun (z : Zz0.Pos) : Vec := if z.1 = e1 then (0, 1) else (-56, 447)

def W0 : CompanionChoice Zz0 where
  w := wfun
  det_one := by
    rintro ⟨z, hz⟩
    rcases mem_pts hz with rfl | rfl
    · simp [wfun, det, e1]
    · show det zu (if zu = e1 then (0, 1) else (-56, 447)) = 1
      simp only [zu_ne_e1, ite_false]
      decide

noncomputable def X0 : Data where
  K := 1
  J := 1
  band := fun _ => {211, 223, 227}
  w := fun _ => Real.log 200
  ρ := -1/8
  Zz := Zz0
  W := W0

noncomputable def k0 : Kern where
  Y := 128
  d0 := 128
  η := fun _ => 1
  ψ1 := fun x => if |x| ≤ 4 then 1 else 0
  cmp := fun _ => 0

theorem X0_K : X0.K = 1 := rfl
theorem X0_J : X0.J = 1 := rfl

def i0 : Fin X0.K := ⟨0, Nat.one_pos⟩

theorem fin_eq (i j : Fin X0.K) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  change i.val < 1 at hi
  change j.val < 1 at hj
  omega

theorem fin_eq' (i j : Fin (setup X0).K) : i = j := fin_eq i j

theorem mem_P (i : Fin X0.K) (p : ℕ) : p ∈ P X0 i ↔ p = 211 ∨ p = 223 ∨ p = 227 := by
  simp only [P, X0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl | rfl <;> norm_num

def s211 : (setup X0).S := (⟨i0, ⟨211, (mem_P i0 211).2 (Or.inl rfl)⟩⟩ : Site X0)
def s223 : (setup X0).S := (⟨i0, ⟨223, (mem_P i0 223).2 (Or.inr (Or.inl rfl))⟩⟩ : Site X0)
def s227 : (setup X0).S := (⟨i0, ⟨227, (mem_P i0 227).2 (Or.inr (Or.inr rfl))⟩⟩ : Site X0)

theorem val_s211 : val (X := X0) s211 = 211 := rfl
theorem val_s223 : val (X := X0) s223 = 223 := rfl
theorem val_s227 : val (X := X0) s227 = 227 := rfl

theorem s211_ne_s223 : s211 ≠ s223 := fun h => by
  have := congrArg (val (X := X0)) h
  rw [val_s211, val_s223] at this
  exact absurd this (by decide)
theorem s211_ne_s227 : s211 ≠ s227 := fun h => by
  have := congrArg (val (X := X0)) h
  rw [val_s211, val_s227] at this
  exact absurd this (by decide)
theorem s223_ne_s227 : s223 ≠ s227 := fun h => by
  have := congrArg (val (X := X0)) h
  rw [val_s223, val_s227] at this
  exact absurd this (by decide)

/-- Every site is one of the three. -/
theorem site_cases (q : (setup X0).S) : q = s211 ∨ q = s223 ∨ q = s227 := by
  obtain ⟨i, p, hp⟩ := q
  have hi : i = i0 := fin_eq i i0
  subst hi
  rcases (mem_P i0 p).1 hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def posE : X0.Zz.Pos := ⟨e1, Zz0.root_mem⟩
def posU : X0.Zz.Pos := ⟨zu, show zu ∈ pts by simp [pts]⟩

theorem isG_pair (a b : (setup X0).S) (hab : a ≠ b) :
    IsG (setup X0) ({a, b} : Finset (setup X0).S) := by
  intro i
  rw [Finset.filter_true_of_mem (fun p _ => fin_eq' _ _), Finset.card_pair hab]
  rfl

noncomputable def Gt : Finset (setup X0).S := {s211, s223}
noncomputable def Gs : Finset (setup X0).S := {s223, s227}

/-- The column state `t = (e1, {211, 223})`. -/
noncomputable def stT : State (setup X0) := ⟨(posE, Gt), isG_pair s211 s223 s211_ne_s223⟩
/-- The row state `s = ((447,-3568), {223, 227})`. -/
noncomputable def stS : State (setup X0) := ⟨(posU, Gs), isG_pair s223 s227 s223_ne_s227⟩

theorem rz_T : rz X0 stT = 1/8 := by
  show tau (-1/8 : ℝ) (wfun posE) / tau (-1/8 : ℝ) e1 = 1/8
  have : wfun posE = (0, 1) := by simp [wfun, posE]
  rw [this]
  norm_num [tau, e1]

theorem rz_S : rz X0 stS = -1/8 := by
  show tau (-1/8 : ℝ) (wfun posU) / tau (-1/8 : ℝ) zu = -1/8
  have : wfun posU = (-56, 447) := by
    show (if zu = e1 then ((0, 1) : Vec) else (-56, 447)) = (-56, 447)
    simp only [zu_ne_e1, ite_false]
  rw [this]
  norm_num [tau, zu]

theorem Vb_eq (i : Fin X0.K) : Vb X0 i = 1/211 + 1/223 + 1/227 := by
  have hp211 : Nat.Prime 211 := by norm_num
  have hp223 : Nat.Prime 223 := by norm_num
  have hp227 : Nat.Prime 227 := by norm_num
  simp only [Vb, P, X0]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [hp211, hp223, hp227, ite_true]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  ring

theorem Vb_pos (i : Fin X0.K) : 0 < Vb X0 i := by
  rw [Vb_eq]; norm_num

theorem bandHyp : BandHyp X0 := by
  refine ⟨?_, fun i j hij => absurd (fin_eq i j) hij⟩
  intro i p hp
  have hexp : Real.exp (X0.w i) = 200 := Real.exp_log (by norm_num)
  rw [hexp]
  simp only [X0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

end Nv286
end Dirty
end
