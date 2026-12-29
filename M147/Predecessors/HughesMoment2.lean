module

public import Predecessors.HughesDefs
public import Predecessors.HughesMoment1
public import Predecessors.HughesShared

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- 略去仅用于 NonVac 自测的 Nv286 和 T4nv 模块。
-- 原模块 AuditDirty
section
/-!
Outside audit of Dirty, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in
the recorded order). Nothing is assumed.
-/

namespace AuditDirty

theorem t1 : Count.T1 := Count.T1Pf.t1_holds

theorem schur : Dirty.Schur := Dirty.schur_proof262
theorem summandsF : Dirty.SummandsF := Dirty.P263.summandsF_holds
theorem summandsBk : Dirty.SummandsBk := Dirty.P263.summandsBk_holds
theorem detS : Dirty.DetS := Dirty.P263.detS_holds
theorem detT : Dirty.DetT := Dirty.P263.detT_holds
theorem t2 : Dirty.T2 := Dirty.t2_of schur summandsF summandsBk detS detT

theorem rawF0 : Dirty.RawF0 := Dirty.P268.rawF0 t1 summandsF detS
theorem rawF1 : Dirty.RawF1 := Dirty.R271.rawF1 t1 summandsF detS
theorem rawBk0 : Dirty.RawBk0 := Dirty.P268.rawBk0 t1 summandsF detS
theorem rawBk1 : Dirty.RawBk1 := Dirty.RawMirror272.rawBk1_of_rawF1 rawF1
theorem t3 : Dirty.T3 := Dirty.Root275.root rawF0 rawF1 rawBk0 rawBk1

theorem compF0 : Dirty.CompF0 := Dirty.CompCol274.compF0 t1 summandsF detS
theorem compBk0 : Dirty.CompBk0 := Dirty.CompMirror274.compBk0 compF0
theorem dirtyNorm : Dirty.DirtyNorm :=
  Dirty.Norm279.dirtyNorm schur rawF0 rawBk0 rawF1 rawBk1 compF0 compBk0
theorem t4 : Dirty.T4 := Dirty.t4_from_pieces283 compF0 compBk0 dirtyNorm

end AuditDirty
end


-- 原模块 RegChain
section
/-!
# T3 (the register chain, the paper lines 709-731), frozen statements. Imports `RegDefs` by name.
The operator norm appears through `IsBound M c` (`‖M x‖ ≤ c ‖x‖` for all `x`, `c ≥ 0`); since the
operator norm is the least such `c` and the right-hand sides are monotone in `c`, each statement below
is equivalent to the paper's statement with `‖·‖` in place of `c`.
-/

namespace Reg

open Matrix

/-- (eq:split), line 711: `bold A = ∑_{St, I ⊆ {1..K}} bold A^{St,I}` when `AAA` vanishes off joined
pairs (line 665). -/
def Split : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA →
    bA D AAA = ∑ St : Finset (Fin D.K), ∑ I : Finset (Fin D.K), ASI D AAA St I

/-- Line 713: `bold A` and `bold A^*` raise the number of excited registers by at most `K`:
`Π_{B+K} X Π_B = X Π_B` for `X = bold A, bold A^*` and every `B`. -/
def Raise : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA → ∀ B : ℕ,
    PiB D (B + D.K) * bA D AAA * PiB D B = bA D AAA * PiB D B ∧
    PiB D (B + D.K) * (bA D AAA)ᴴ * PiB D B = (bA D AAA)ᴴ * PiB D B

/-- (eq:submult) with (eq:B), lines 713-719, on the register side: for `B ≥ K R`,
(i) `|⟨u,(A A^*)^R u⟩| ≤ ‖u‖² c^{2R}` for every bound `c` of `Π_B A Π_B`;
(ii) if `c_{St,I}` bounds `Π_B A^{St,I} Π_B` for each `St, I`, then `∑ c_{St,I}` bounds `Π_B A Π_B`. -/
def Submult : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA →
    ∀ R B : ℕ, D.K * R ≤ B →
      (∀ c : ℝ, IsBound (PiB D B * bA D AAA * PiB D B) c →
        ‖star (bu D) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ bu D)‖ ≤ normSq (bu D) * c ^ (2 * R)) ∧
      (∀ c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ,
        (∀ St I, IsBound (PiB D B * ASI D AAA St I * PiB D B) (c St I)) →
        IsBound (PiB D B * bA D AAA * PiB D B) (∑ St, ∑ I, c St I))

/-- The line-basis lift, lines 722-728: `bold A^{St,I} = ι bold M^{St,I} ι^*` for every `St, I`, and
`ι ι^* = 1` (so `ι^*` is an isometry). No hypothesis on `AAA`. -/
def Lift : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ),
    (∀ St I : Finset (Fin D.K), ASI D AAA St I = iota D * MSI D AAA St I * (iota D)ᴴ) ∧
    iota D * (iota D)ᴴ = 1

/-- `ι` maps the quadruple `(z,G,E,λ)` into the sector `E`: `Π_B ι = ι F_B` for every `B`. -/
def LiftGrading : Prop :=
  ∀ (D : Setup) (B : ℕ), PiB D B * iota D = iota D * FB D B

/-- (eq:liftnorm), line 730: `‖Π_B A^{St,I} Π_B‖ ≤ ‖M_B^{St,I}‖`, in the form: every bound of
`M_B^{St,I}` bounds `Π_B A^{St,I} Π_B`. No hypothesis on `AAA`. -/
def LiftNorm : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (B : ℕ) (c : ℝ),
    IsBound (MB D AAA St I B) c → IsBound (PiB D B * ASI D AAA St I * PiB D B) c

/-- T3 root: `M_R ≤ (∑_{St,I} ‖M_B^{St,I}‖)^{2R}` with `B = K R` (lines 715-731), stated as
`|M_R| ≤ (∑ c_{St,I})^{2R}` for every family of bounds `c_{St,I}` of `M_B^{St,I}`. Hypotheses: those of
T2 (`LinesAgree`, `V_i ≥ 0`, `∑_{p∈P_i} ν_i(p) ≤ 1`) and `JoinedSupport` (line 665). -/
def Root : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA → JoinedSupport D AAA →
    (∀ i, 0 ≤ D.V i) →
    (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) →
    ∀ (R : ℕ) (c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ),
      (∀ St I, IsBound (MB D AAA St I (D.K * R)) (c St I)) →
      ‖moment D AAA R‖ ≤ (∑ St, ∑ I, c St I) ^ (2 * R)

end Reg
end


-- 原模块 RegVacuum
section
/-!
# T2 (lem:vacuum, the paper lines 696-704), frozen statements. Imports `RegDefs` by name.
-/

namespace Reg

open Matrix

/-- T2, first part (line 697): `M_R = ⟨u, (A A^*)^R u⟩` for every `R`, for every `Setup` and every
complex matrix `AAA` on states such that a nonzero `AAA(s,t)` forces the lines of `z_s` and `z_t` to
agree at every site of `G_s ∩ G_t` (`LinesAgree`, line 701). -/
def VacuumIdentity : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA →
    ∀ R : ℕ, moment D AAA R = star (bu D) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ bu D)

/-- T2, second part (line 703), with `ν_i(p) = (V_i (p+1))^{-1}` and the hypotheses `V_i ≥ 0` and
`∑_{p ∈ P_i} ν_i(p) ≤ 1` of line 640: `‖u‖² = ∑_G ∏_i ((J+1)! ∏_{p ∈ G_i} ν_i(p))
≤ ∏_i (∑_{p ∈ P_i} ν_i(p))^{J+1} ≤ 1`, hence `‖u‖ ≤ 1`. -/
def VacuumNorm : Prop :=
  ∀ D : Setup, (∀ i, 0 ≤ D.V i) →
    (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) →
    normSq (bu D) = ∑ G ∈ Finset.univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p) ∧
    ∑ G ∈ Finset.univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p)
      ≤ ∏ i : Fin D.K, (∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) ∧
    ∏ i : Fin D.K, (∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) ≤ 1 ∧
    normSq (bu D) ≤ 1

end Reg
end


-- 原模块 RegRoot245
section
/-!
The T3 root `Reg.Root` (node n18, RegChain.lean) from four frozen lemma statements, taken as
hypotheses in this order: `VacuumIdentity` (n16), `VacuumNorm` (n17), `Submult` (n21),
`LiftNorm` (n24). Nothing else is assumed and none of them is reproved here.
-/

namespace Reg

open Matrix

theorem root_of (hVI : VacuumIdentity) (hVN : VacuumNorm) (hSub : Submult) (hLN : LiftNorm) :
    Root := by
  intro D AAA hLA hJS hV hnu R c hc
  -- (eq:liftnorm): each bound of `M_B^{St,I}` bounds `Π_B A^{St,I} Π_B`, with `B = K R`.
  have hc' : ∀ St I, IsBound (PiB D (D.K * R) * ASI D AAA St I * PiB D (D.K * R)) (c St I) :=
    fun St I => hLN D AAA St I (D.K * R) (c St I) (hc St I)
  -- (eq:submult) at `B = K R`: part (ii) sums the bounds, part (i) bounds the vacuum expression.
  obtain ⟨h1, h2⟩ := hSub D AAA hJS R (D.K * R) le_rfl
  have hbound : IsBound (PiB D (D.K * R) * bA D AAA * PiB D (D.K * R)) (∑ St, ∑ I, c St I) :=
    h2 c hc'
  have hmain := h1 _ hbound
  -- T2: `M_R = ⟨u, (A A^*)^R u⟩` and `‖u‖² ≤ 1`.
  rw [hVI D AAA hLA R]
  have hnorm : normSq (bu D) ≤ 1 := (hVN D hV hnu).2.2.2
  have hnn : 0 ≤ (∑ St, ∑ I, c St I) ^ (2 * R) := pow_nonneg hbound.1 _
  calc ‖star (bu D) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ bu D)‖
      ≤ normSq (bu D) * (∑ St, ∑ I, c St I) ^ (2 * R) := hmain
    _ ≤ 1 * (∑ St, ∑ I, c St I) ^ (2 * R) := mul_le_mul_of_nonneg_right hnorm hnn
    _ = (∑ St, ∑ I, c St I) ^ (2 * R) := one_mul _

end Reg
end


-- 原模块 RegVacuumCoordinates
section
namespace Reg.Vacuum
open Matrix
open scoped BigOperators

variable (D : Setup)

abbrev Pinned (s : State D) (w : Omega D) : Prop :=
  ∀ p ∈ grp s, w p = D.line (pos s) p

lemma prod_kd_ne_zero (T : Finset D.S) (w v : Omega D) :
    (∏ p ∈ T, kd (w p) (v p)) ≠ 0 ↔ ∀ p ∈ T, w p = v p := by
  classical
  simp [kd, Finset.prod_ne_zero_iff]

lemma xent_delta (x y : RegBasis D)
    (hc : ∀ p ∈ grp x.1.1 ∩ grp y.1.1,
      D.line (pos x.1.1) p = D.line (pos y.1.1) p) :
    Xent D x y = if x.1.2 = y.1.2 then 1 else 0 := by
  classical
  by_cases h : x.1.2 = y.1.2
  · rw [ite_eq_left h]
    unfold Xent
    have ha : (∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ,
        kd (x.1.2 p) (y.1.2 p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp [kd, congrFun h p]
    have hb : (∏ p ∈ grp x.1.1 \ grp y.1.1,
        kd (D.line (pos x.1.1) p) (y.1.2 p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have e := x.2 p (Finset.mem_sdiff.mp hp).1
      simp [kd, ← e, congrFun h p]
    have hd : (∏ p ∈ grp y.1.1 \ grp x.1.1,
        kd (x.1.2 p) (D.line (pos y.1.1) p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have e := y.2 p (Finset.mem_sdiff.mp hp).1
      simp [kd, ← e, congrFun h p]
    rw [ha, hb, hd, one_mul, one_mul]
  · rw [ite_eq_right h]
    by_contra hn
    unfold Xent at hn
    have ha := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
    have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    have hd := (mul_ne_zero_iff.mp hn).2
    have ea := (prod_kd_ne_zero D _ _ _).mp ha
    have eb := (prod_kd_ne_zero D _ _ _).mp hb
    have ed := (prod_kd_ne_zero D _ _ _).mp hd
    apply h
    funext p
    by_cases hs : p ∈ grp x.1.1
    · by_cases ht : p ∈ grp y.1.1
      · exact (x.2 p hs).trans ((hc p (Finset.mem_inter.mpr ⟨hs, ht⟩)).trans (y.2 p ht).symm)
      · exact (x.2 p hs).trans (eb p (Finset.mem_sdiff.mpr ⟨hs, ht⟩))
    · by_cases ht : p ∈ grp y.1.1
      · exact (ed p (Finset.mem_sdiff.mpr ⟨ht, hs⟩)).trans (y.2 p ht).symm
      · exact ea p (by simp [hs, ht])

lemma bA_delta (A : Matrix (State D) (State D) ℂ) (hA : LinesAgree D A)
    (x y : RegBasis D) : bA D A x y = if x.1.2 = y.1.2 then A x.1.1 y.1.1 else 0 := by
  classical
  by_cases h : A x.1.1 y.1.1 = 0
  · simp [bA, h]
  · rw [bA, xent_delta D x y (hA _ _ h)]
    split_ifs <;> simp

noncomputable def weight : ℂ := ∏ p : D.S, ov D p
noncomputable def rootVec : RegBasis D → ℂ :=
  fun x => if pos x.1.1 = D.root then (C D : ℂ) else 0

lemma bu_eq : bu D = weight D • rootVec D := by
  classical
  funext x
  simp only [bu, weight, rootVec, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [mul_assoc, Finset.prod_mul_prod_compl, mul_comm]
  · simp

lemma star_ov (p : D.S) : star (ov D p) = ov D p := by simp [ov]

lemma ov_sq (p : D.S) : ov D p * ov D p = (n D p : ℂ)⁻¹ := by
  unfold ov
  rw [← Complex.ofReal_mul, ← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

lemma weight_sq : star (weight D) * weight D = (Fintype.card (Omega D) : ℂ)⁻¹ := by
  classical
  simp only [weight, star_prod, star_ov]
  rw [← Finset.prod_mul_distrib]
  simp_rw [ov_sq]
  rw [Finset.prod_inv_distrib]
  simp [Omega, Fintype.card_pi, n]

lemma aom_entry (A : Matrix (State D) (State D) ℂ) (w : Omega D) (s t : State D) :
    Aom D A w s t = if Pinned D s w then (if Pinned D t w then A s t else 0) else 0 := by
  classical
  simp only [Aom, PiOm, Matrix.diagonal_mul, Matrix.mul_diagonal, Pinned]
  split_ifs <;> simp_all

lemma uom_entry (w : Omega D) (s : State D) :
    uom D w s = if Pinned D s w then (if pos s = D.root then (C D : ℂ) else 0) else 0 := by
  classical
  unfold uom
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · by_cases hr : pos s = D.root
    · simp [hr, PiOm, Matrix.mulVec_single_one, Pinned]
    · simp [hr]
  · intro t ht hts
    by_cases hr : pos t = D.root
    · simp [hr, PiOm, Matrix.mulVec_single_one, Matrix.col, Matrix.diagonal, hts, Ne.symm hts]
    · simp [hr]
  · simp

end Reg.Vacuum
end


-- 原模块 RegVacuumFinite
section
namespace Reg.Vacuum.Finite
open Matrix
open scoped BigOperators

variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable (p : I × W → Prop) [DecidablePred p]

noncomputable def extend (v : Subtype p → ℂ) (a : I × W) : ℂ :=
  if h : p a then v ⟨a,h⟩ else 0

lemma extend_at (v : Subtype p → ℂ) (a : Subtype p) : extend p v a.1 = v a := by
  simp [extend, a.2]

lemma sum_extend (v : Subtype p → ℂ) :
    ∑ a : I × W, extend p v a = ∑ a : Subtype p, v a := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.filter p, extend p v a := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : p a <;> simp [extend, h]
    _ = ∑ a : Subtype p, extend p v a.1 :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by simp only [extend_at]

lemma sum_fibre (v : Subtype p → ℂ) (w : W) (f : I → ℂ) :
    (∑ y : Subtype p, (if w = y.1.2 then f y.1.1 else 0) * v y) =
      ∑ t : I, f t * extend p v (t,w) := by
  classical
  rw [← sum_extend p]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t ht
  have e : (fun w' => extend p (fun y => (if w = y.1.2 then f y.1.1 else 0) * v y) (t,w')) =
      (fun w' => if w = w' then f t * extend p v (t,w') else 0) := by
    funext w'
    by_cases hp : p (t,w') <;> by_cases hw : w = w' <;> simp [extend, hp, hw]
  simp only [e]
  simp

lemma inner_extend (v z : Subtype p → ℂ) :
    (∑ w : W, ∑ s : I, star (extend p v (s,w)) * extend p z (s,w)) =
      star v ⬝ᵥ z := by
  classical
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type (fun a : I × W => star (extend p v a) * extend p z a)]
  have e : (fun a => star (extend p v a) * extend p z a) =
      extend p (fun a => star (v a) * z a) := by
    funext a
    by_cases h : p a <;> simp [extend, h]
  rw [e, sum_extend]
  rfl

noncomputable def fibre (A : Matrix I I ℂ) (w : W) : Matrix I I ℂ :=
  fun s t => if p (s,w) then (if p (t,w) then A s t else 0) else 0

noncomputable def reg (A : Matrix I I ℂ) : Matrix (Subtype p) (Subtype p) ℂ :=
  fun x y => if x.1.2 = y.1.2 then A x.1.1 y.1.1 else 0

lemma intertwine (A : Matrix I I ℂ) (v : Subtype p → ℂ) (w : W) (s : I) :
    extend p (reg p A *ᵥ v) (s,w) =
      (fibre p A w *ᵥ (fun t => extend p v (t,w))) s := by
  classical
  by_cases h : p (s,w)
  · simp only [extend, h, dite_eq_left, Matrix.mulVec, dotProduct, reg]
    rw [sum_fibre p]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hp : p (t,w) <;> simp [fibre, h, hp, extend]
  · simp only [extend, h, dite_eq_right, Matrix.mulVec, dotProduct]
    simp [fibre, h]

lemma reg_adjoint (A : Matrix I I ℂ) : reg p Aᴴ = (reg p A)ᴴ := by
  classical
  ext x y
  by_cases h : x.1.2 = y.1.2 <;> simp [reg, Matrix.conjTranspose_apply, h, Ne.symm, eq_comm]

lemma fibre_adjoint (A : Matrix I I ℂ) (w : W) :
    fibre p Aᴴ w = (fibre p A w)ᴴ := by
  classical
  ext s t
  by_cases hs : p (s,w) <;> by_cases ht : p (t,w) <;>
    simp [fibre, hs, ht, Matrix.conjTranspose_apply]

lemma intertwine_aa (A : Matrix I I ℂ) (v : Subtype p → ℂ) (w : W) :
    (fun s => extend p ((reg p A * (reg p A)ᴴ) *ᵥ v) (s,w)) =
      (fibre p A w * (fibre p A w)ᴴ) *ᵥ (fun s => extend p v (s,w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [← reg_adjoint]
  funext s
  rw [intertwine]
  have e : (fun t => extend p (reg p Aᴴ *ᵥ v) (t,w)) =
      (fibre p Aᴴ w) *ᵥ (fun t => extend p v (t,w)) := by
    funext t
    exact intertwine p _ _ _ _
  rw [e, fibre_adjoint]

lemma intertwine_pow (A : Matrix I I ℂ) (v : Subtype p → ℂ) (w : W) (R : ℕ) :
    (fun s => extend p ((reg p A * (reg p A)ᴴ)^R *ᵥ v) (s,w)) =
      (fibre p A w * (fibre p A w)ᴴ)^R *ᵥ (fun s => extend p v (s,w)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ', pow_succ']
    rw [← Matrix.mulVec_mulVec v (reg p A * (reg p A)ᴴ)]
    rw [← Matrix.mulVec_mulVec (fun s => extend p v (s,w))
      (fibre p A w * (fibre p A w)ᴴ)]
    rw [intertwine_aa, ih]

lemma moment_transfer (A : Matrix I I ℂ) (v : Subtype p → ℂ) (R : ℕ) :
    (∑ w : W, star (fun s => extend p v (s,w)) ⬝ᵥ
      ((fibre p A w * (fibre p A w)ᴴ)^R *ᵥ (fun s => extend p v (s,w)))) =
      star v ⬝ᵥ ((reg p A * (reg p A)ᴴ)^R *ᵥ v) := by
  simp_rw [← intertwine_pow]
  exact inner_extend p _ _

end Reg.Vacuum.Finite
end


-- 原模块 RegVacuumProof
section
namespace Reg.Vacuum
open Matrix
open scoped BigOperators

lemma identity : Reg.VacuumIdentity := by
  classical
  intro D A hA R
  let p : State D × Omega D → Prop := fun a => Pinned D a.1 a.2
  have hb : Finite.reg p A = bA D A := by
    ext x y
    exact (bA_delta D A hA x y).symm
  have hf (w : Omega D) : Finite.fibre p A w = Aom D A w := by
    ext s t
    exact (aom_entry D A w s t).symm
  have hu (w : Omega D) : (fun s => Finite.extend p (rootVec D) (s,w)) = uom D w := by
    funext s
    rw [uom_entry]
    simp only [Finite.extend, p, rootVec]
    split_ifs <;> rfl
  have hm := Finite.moment_transfer p A (rootVec D) R
  simp only [hb, hf, hu] at hm
  unfold Reg.moment
  rw [hm, bu_eq]
  rw [Matrix.mulVec_smul]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, mul_comm (weight D) (star (weight D)), weight_sq]

end Reg.Vacuum
end


-- 原模块 RegNormSq249
section
/-!
# `normSq (bu D)` in closed form
-/

namespace Reg.Norm249

open Finset

variable (D : Setup)

/-- `C_G^2 = ∏_i ((V_i^(J+1))⁻¹ (J+1)!)` when every `V_i ≥ 0`. -/
noncomputable def csq : ℝ := ∏ i : Fin D.K, ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ))

/-- `n_p⁻¹`. -/
noncomputable def rinv (p : D.S) : ℝ := ((n D p : ℕ) : ℝ)⁻¹

theorem C_sq (hV : ∀ i, 0 ≤ D.V i) : C D ^ 2 = csq D := by
  unfold C csq
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (hV i) _)) (Nat.cast_nonneg _)

theorem norm_ov_sq (p : D.S) : ‖ov D p‖ ^ 2 = rinv D p := by
  unfold ov rinv
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Step A: one coordinate of `bu`. -/
theorem norm_bu_sq (hV : ∀ i, 0 ≤ D.V i) (x : RegBasis D) :
    ‖bu D x‖ ^ 2 = if pos x.1.1 = D.root then
      csq D * ((∏ p ∈ grp x.1.1, rinv D p) * ∏ p ∈ (grp x.1.1)ᶜ, rinv D p) else 0 := by
  unfold bu
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_prod, norm_prod, mul_pow, mul_pow, ← prod_pow, ← prod_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, C_sq D hV]
    simp only [norm_ov_sq]
    ring
  · simp

/-- Step B, the free coordinates: summing `∏_{p ∉ G} n_p⁻¹` over the `ω` pinned on `G` gives `1`. -/
theorem sum_pinned (s : State D) :
    ∑ ω : Omega D, (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then ∏ p ∈ (grp s)ᶜ, rinv D p else 0)
      = 1 := by
  let h : (p : D.S) → D.L p → ℝ := fun p l =>
    if p ∈ grp s then (if l = D.line (pos s) p then 1 else 0) else rinv D p
  have hω : ∀ ω : Omega D,
      (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then ∏ p ∈ (grp s)ᶜ, rinv D p else 0) =
        ∏ p, h p (ω p) := by
    intro ω
    rw [← prod_mul_prod_compl (grp s) (fun p => h p (ω p))]
    have e1 : ∏ p ∈ grp s, h p (ω p) =
        ∏ p ∈ grp s, (if ω p = D.line (pos s) p then (1 : ℝ) else 0) := by
      apply prod_congr rfl
      intro p hp
      simp only [h, ite_eq_left hp]
    have e2 : ∏ p ∈ (grp s)ᶜ, h p (ω p) = ∏ p ∈ (grp s)ᶜ, rinv D p := by
      apply prod_congr rfl
      intro p hp
      simp only [h, ite_eq_right (mem_compl.mp hp)]
    rw [e1, e2, prod_boole]
    split_ifs <;> simp
  rw [sum_congr rfl (fun ω _ => hω ω), ← Fintype.prod_sum h]
  apply prod_eq_one
  intro p _
  by_cases hp : p ∈ grp s
  · simp only [h, ite_eq_left hp]
    simp
  · simp only [h, ite_eq_right hp]
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold rinv n
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Steps A and B: `‖bu‖² = ∑_{s, pos s = root} C² ∏_{p ∈ grp s} n_p⁻¹`. -/
theorem normSq_bu_root (hV : ∀ i, 0 ≤ D.V i) :
    normSq (bu D) = ∑ s : State D, if pos s = D.root then csq D * ∏ p ∈ grp s, rinv D p else 0 := by
  unfold normSq
  simp only [norm_bu_sq D hV]
  calc ∑ x : RegBasis D, (if pos x.1.1 = D.root then
          csq D * ((∏ p ∈ grp x.1.1, rinv D p) * ∏ p ∈ (grp x.1.1)ᶜ, rinv D p) else 0)
      = ∑ a ∈ univ.filter (fun a : State D × Omega D => ∀ p ∈ grp a.1, a.2 p = D.line (pos a.1) p),
          (if pos a.1 = D.root then
            csq D * ((∏ p ∈ grp a.1, rinv D p) * ∏ p ∈ (grp a.1)ᶜ, rinv D p) else 0) :=
        Eq.symm (sum_subtype _ (by simp) _)
    _ = ∑ a : State D × Omega D, if (∀ p ∈ grp a.1, a.2 p = D.line (pos a.1) p) then
          (if pos a.1 = D.root then
            csq D * ((∏ p ∈ grp a.1, rinv D p) * ∏ p ∈ (grp a.1)ᶜ, rinv D p) else 0) else 0 :=
        sum_filter _ _
    _ = ∑ s : State D, ∑ ω : Omega D, if (∀ p ∈ grp s, ω p = D.line (pos s) p) then
          (if pos s = D.root then
            csq D * ((∏ p ∈ grp s, rinv D p) * ∏ p ∈ (grp s)ᶜ, rinv D p) else 0) else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ s : State D, if pos s = D.root then csq D * ∏ p ∈ grp s, rinv D p else 0 := by
        apply sum_congr rfl
        intro s _
        by_cases hs : pos s = D.root
        · rw [ite_eq_left hs]
          simp only [ite_eq_left hs]
          have e : ∀ ω : Omega D, (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then
                csq D * ((∏ p ∈ grp s, rinv D p) * ∏ p ∈ (grp s)ᶜ, rinv D p) else 0) =
              (csq D * ∏ p ∈ grp s, rinv D p) *
                (if (∀ p ∈ grp s, ω p = D.line (pos s) p) then ∏ p ∈ (grp s)ᶜ, rinv D p else 0) := by
            intro ω
            split_ifs <;> ring
          rw [sum_congr rfl (fun ω _ => e ω), ← mul_sum, sum_pinned D s, mul_one]
        · rw [ite_eq_right hs]
          simp only [ite_eq_right hs]
          simp

/-- Step C: the states at the root are the `G` with `IsG`. -/
theorem sum_state_root (g : Finset D.S → ℝ) :
    ∑ s : State D, (if pos s = D.root then g (grp s) else 0) = ∑ G ∈ univ.filter (IsG D), g G := by
  calc ∑ s : State D, (if pos s = D.root then g (grp s) else 0)
      = ∑ a ∈ univ.filter (fun a : D.Pos × Finset D.S => IsG D a.2),
          (if a.1 = D.root then g a.2 else 0) :=
        Eq.symm (sum_subtype _ (by simp) _)
    _ = ∑ a : D.Pos × Finset D.S, if IsG D a.2 then (if a.1 = D.root then g a.2 else 0) else 0 :=
        sum_filter _ _
    _ = ∑ z : D.Pos, ∑ G : Finset D.S, if IsG D G then (if z = D.root then g G else 0) else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ G : Finset D.S, ∑ z : D.Pos, if IsG D G then (if z = D.root then g G else 0) else 0 :=
        sum_comm
    _ = ∑ G : Finset D.S, if IsG D G then g G else 0 := by
        apply sum_congr rfl
        intro G _
        by_cases hG : IsG D G
        · simp only [ite_eq_left hG]
          simp
        · simp only [ite_eq_right hG]
          simp
    _ = ∑ G ∈ univ.filter (IsG D), g G := (sum_filter _ _).symm

/-- Step D: `C² ∏_{p ∈ G} n_p⁻¹ = ∏_i ((J+1)! ∏_{p ∈ G_i} ν(p))` for `G` with `IsG`. -/
theorem prod_form (G : Finset D.S) (hG : IsG D G) :
    csq D * ∏ p ∈ G, rinv D p =
      ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p) := by
  have hband : ∀ i : Fin D.K,
      ((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p =
        ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ)) *
          ∏ p ∈ G.filter (fun p => D.band p = i), rinv D p := by
    intro i
    have e : ∏ p ∈ G.filter (fun p => D.band p = i), nu D p =
        ∏ p ∈ G.filter (fun p => D.band p = i), ((D.V i)⁻¹ * rinv D p) := by
      apply prod_congr rfl
      intro p hp
      have hb : D.band p = i := (mem_filter.mp hp).2
      unfold nu rinv
      rw [hb, mul_inv]
    rw [e, prod_mul_distrib, prod_const, hG i, inv_pow]
    ring
  rw [prod_congr rfl (fun i _ => hband i), prod_mul_distrib, prod_fiberwise G D.band (rinv D)]
  rfl

/-- The equality of `Reg.VacuumNorm` (line 703). -/
theorem normSq_bu_eq (hV : ∀ i, 0 ≤ D.V i) :
    normSq (bu D) = ∑ G ∈ univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p) := by
  rw [normSq_bu_root D hV]
  refine (sum_state_root D (fun G => csq D * ∏ p ∈ G, rinv D p)).trans ?_
  apply sum_congr rfl
  intro G hG
  exact prod_form D G (mem_filter.mp hG).2

end Reg.Norm249
end


-- 原模块 RegNormProof249
section
/-!
# `Reg.VacuumNorm` (n17, lem:vacuum second part, the paper line 703)
-/

namespace Reg.Norm249

open Finset

theorem vacuumNorm : Reg.VacuumNorm := by
  intro D hV hnu
  have hnu0 : ∀ p, 0 ≤ nu D p := fun p => inv_nonneg.mpr (mul_nonneg (hV _) (Nat.cast_nonneg _))
  have hband0 : ∀ i : Fin D.K, 0 ≤ ∑ p ∈ univ.filter (fun p => D.band p = i), nu D p :=
    fun i => sum_nonneg (fun p _ => hnu0 p)
  have heq := normSq_bu_eq D hV
  have hle : ∑ G ∈ univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p)
      ≤ ∏ i : Fin D.K, (∑ p ∈ univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) := by
    rw [sum_isG_prod D (fun i T => ((D.J + 1).factorial : ℝ) * ∏ p ∈ T, nu D p)]
    apply prod_le_prod₀
    · intro i _
      exact sum_nonneg (fun T _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun p _ => hnu0 p)))
    · intro i _
      rw [← mul_sum]
      exact factorial_mul_esymm_le (nu D) _ (fun p _ => hnu0 p) (D.J + 1)
  have hprod : ∏ i : Fin D.K, (∑ p ∈ univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) ≤ 1 :=
    prod_le_one₀ (fun i _ => pow_nonneg (hband0 i) _) (fun i _ => pow_le_one₀ (hband0 i) (hnu i))
  refine ⟨heq, hle, hprod, ?_⟩
  rw [heq]
  exact hle.trans hprod

end Reg.Norm249
end


-- 原模块 RegTens
section
/-!
# Site-factorised (tensor) calculus for the register matrices (helper for Raise and Submult).

A matrix on `RegBasis D` is described blockwise by matrices on `Omega D` (`IsLift`), which vanish
off the pinned rows/columns. The blocks of `PiB`, `bA` and `bu` are products over sites (`tens`,
`tensV`), and products of such matrices are computed site by site (`tens_mul`, `tens_mulVec`).
-/

namespace Reg

open Matrix Finset

variable {D : Setup}

/-- `ω` is pinned to the lines of `z_s` on `G_s`. -/
def Pinned (s : State D) (ω : Omega D) : Prop := ∀ p ∈ grp s, ω p = D.line (pos s) p

instance (s : State D) (ω : Omega D) : Decidable (Pinned s ω) := by unfold Pinned; infer_instance

/-- The product (tensor) matrix on `Ω` of site matrices. -/
def tens (m : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) : Matrix (Omega D) (Omega D) ℂ :=
  fun ω ω' => ∏ p, m p (ω p) (ω' p)

/-- The product vector on `Ω` of site vectors. -/
def tensV (f : ∀ p : D.S, D.L p → ℂ) : Omega D → ℂ := fun ω => ∏ p, f p (ω p)

theorem tens_mul (m m' : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) :
    tens m * tens m' = tens (fun p => m p * m' p) := by
  ext ω ω'
  simp only [tens, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tens_mulVec (m : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) (f : ∀ p : D.S, D.L p → ℂ) :
    tens m *ᵥ tensV f = tensV (fun p => m p *ᵥ f p) := by
  ext ω
  simp only [tens, tensV, Matrix.mulVec, dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tens_eq_zero (m : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) (p : D.S) (hp : m p = 0) :
    tens m = 0 := by
  ext ω ω'
  simp only [tens, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp]; rfl)

/-- Rank one site matrix `e_a e_b^T`. -/
def ee {α : Type} [DecidableEq α] (a b : α) : Matrix α α ℂ := fun u v => kd u a * kd v b

@[simp] theorem kd_self {α : Type} [DecidableEq α] (a : α) : kd a a = 1 := by simp [kd]

theorem kd_comm {α : Type} [DecidableEq α] (a b : α) : kd a b = kd b a := by
  unfold kd; by_cases h : a = b <;> simp [h, eq_comm]

theorem ee_mul_ee {α : Type} [Fintype α] [DecidableEq α] (a b c d : α) :
    ee a b * ee c d = kd b c • ee a d := by
  ext u v
  simp only [ee, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, kd]
  rw [Finset.sum_eq_single b]
  · by_cases h : b = c <;> simp [h]
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ b) h

/-! ### Single-site facts about `P` and `Q`. -/

theorem ov_mul_ov (p : D.S) : ov D p * ov D p = ((n D p : ℂ))⁻¹ := by
  unfold ov
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem n_ne_zero (p : D.S) : (n D p : ℂ) ≠ 0 := by
  unfold n
  exact_mod_cast (Fintype.card_pos (α := D.L p)).ne'

theorem sum_ov (p : D.S) : ∑ _l : D.L p, ov D p * ov D p = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ov_mul_ov]
  exact mul_inv_cancel₀ (n_ne_zero p)

theorem P_mul_P (p : D.S) : Pvac D p * Pvac D p = Pvac D p := by
  ext a b
  simp only [Pvac, Matrix.mul_apply]
  rw [← Finset.mul_sum, sum_ov, mul_one]

theorem Q_mul_P (p : D.S) : Qvac D p * Pvac D p = 0 := by
  rw [Qvac, Matrix.sub_mul, Matrix.one_mul, P_mul_P, sub_self]

theorem P_mul_Q (p : D.S) : Pvac D p * Qvac D p = 0 := by
  rw [Qvac, Matrix.mul_sub, Matrix.mul_one, P_mul_P, sub_self]

theorem Q_mul_Q (p : D.S) : Qvac D p * Qvac D p = Qvac D p := by
  rw [Qvac, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, P_mul_P, sub_self,
    sub_zero]

theorem Q_add_P (p : D.S) : Qvac D p + Pvac D p = 1 := by
  rw [Qvac, sub_add_cancel]

theorem P_mulVec_one (p : D.S) : Pvac D p *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  ext a
  simp only [Pvac, Matrix.mulVec, dotProduct, mul_one]
  exact sum_ov p

/-! ### Site factors of the blocks. -/

/-- Site factor of the sector projection at `s` for `E` (pin on `G_s`). -/
noncomputable def piS (s : State D) (E : Finset D.S) (p : D.S) : Matrix (D.L p) (D.L p) ℂ :=
  if p ∈ grp s then ee (D.line (pos s) p) (D.line (pos s) p)
  else if p ∈ E then Qvac D p else Pvac D p

/-- Site factor of the pin projection at `s`. -/
noncomputable def pinS (s : State D) (p : D.S) : Matrix (D.L p) (D.L p) ℂ :=
  if p ∈ grp s then ee (D.line (pos s) p) (D.line (pos s) p) else 1

/-- Site factor of the block `(s,t)` of `X` (pins included). -/
noncomputable def xS (s t : State D) (p : D.S) : Matrix (D.L p) (D.L p) ℂ :=
  if p ∈ grp s then
    (if p ∈ grp t then ee (D.line (pos s) p) (D.line (pos t) p)
      else ee (D.line (pos s) p) (D.line (pos s) p))
  else (if p ∈ grp t then ee (D.line (pos t) p) (D.line (pos t) p) else 1)

/-- Site vector of the pinned vacuum at `s`. -/
noncomputable def pinV (s : State D) (p : D.S) : D.L p → ℂ :=
  if p ∈ grp s then fun l => kd l (D.line (pos s) p) else fun _ => 1

/-! ### Lifts. -/

/-- Blockwise description of a matrix on `RegBasis` by matrices on `Ω`, vanishing off pins. -/
structure IsLift (M : Matrix (RegBasis D) (RegBasis D) ℂ)
    (L : State D → State D → Matrix (Omega D) (Omega D) ℂ) : Prop where
  eq : ∀ x y : RegBasis D, M x y = L x.1.1 y.1.1 x.1.2 y.1.2
  row : ∀ s t ω ω', ¬ Pinned s ω → L s t ω ω' = 0
  col : ∀ s t ω ω', ¬ Pinned t ω' → L s t ω ω' = 0

/-- Same for vectors. -/
structure IsLiftV (v : RegBasis D → ℂ) (L : State D → Omega D → ℂ) : Prop where
  eq : ∀ x : RegBasis D, v x = L x.1.1 x.1.2
  pin : ∀ s ω, ¬ Pinned s ω → L s ω = 0

theorem sum_regBasis (F : State D × Omega D → ℂ) (hF : ∀ q : State D × Omega D,
    ¬ Pinned q.1 q.2 → F q = 0) :
    ∑ w : RegBasis D, F w.1 = ∑ r : State D, ∑ ω : Omega D, F (r, ω) := by
  rw [← Fintype.sum_prod_type]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun q : State D × Omega D => Pinned q.1 q.2))
    (by intro q; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl) F]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs with h
  · rfl
  · exact (hF q h).symm

theorem IsLift.mul {M N : Matrix (RegBasis D) (RegBasis D) ℂ} {LM LN} (hM : IsLift M LM)
    (hN : IsLift N LN) : IsLift (M * N) (fun s t => ∑ r, LM s r * LN r t) where
  eq x y := by
    rw [Matrix.mul_apply]
    simp only [hM.eq, hN.eq, Matrix.sum_apply, Matrix.mul_apply]
    exact sum_regBasis (fun q => LM x.1.1 q.1 x.1.2 q.2 * LN q.1 y.1.1 q.2 y.1.2)
      (fun q hq => by simp only [hM.col _ _ _ _ hq, zero_mul])
  row s t ω ω' h := by simp [Matrix.sum_apply, Matrix.mul_apply, hM.row _ _ _ _ h]
  col s t ω ω' h := by simp [Matrix.sum_apply, Matrix.mul_apply, hN.col _ _ _ _ h]

theorem IsLift.mulVec {M : Matrix (RegBasis D) (RegBasis D) ℂ} {v : RegBasis D → ℂ} {LM Lv}
    (hM : IsLift M LM) (hv : IsLiftV v Lv) : IsLiftV (M *ᵥ v) (fun s => ∑ r, LM s r *ᵥ Lv r) where
  eq x := by
    simp only [Matrix.mulVec, dotProduct, hM.eq, hv.eq, Finset.sum_apply]
    exact sum_regBasis (fun q => LM x.1.1 q.1 x.1.2 q.2 * Lv q.1 q.2)
      (fun q hq => by simp only [hM.col _ _ _ _ hq, zero_mul])
  pin s ω h := by simp [Finset.sum_apply, Matrix.mulVec, dotProduct, hM.row _ _ _ _ h]

theorem IsLift.congr {M : Matrix (RegBasis D) (RegBasis D) ℂ} {L L'} (hM : IsLift M L)
    (h : ∀ s t, L s t = L' s t) : IsLift M L' where
  eq x y := by rw [hM.eq, h]
  row s t ω ω' hp := by rw [← h]; exact hM.row _ _ _ _ hp
  col s t ω ω' hp := by rw [← h]; exact hM.col _ _ _ _ hp

theorem IsLift.ext {M N : Matrix (RegBasis D) (RegBasis D) ℂ} {L} (hM : IsLift M L)
    (hN : IsLift N L) : M = N := by
  ext x y; rw [hM.eq, hN.eq]

theorem IsLiftV.ext {v w : RegBasis D → ℂ} {L} (hv : IsLiftV v L) (hw : IsLiftV w L) : v = w := by
  ext x; rw [hv.eq, hw.eq]

/-! ### The lift of `PiB`. -/

/-- The sectors at `s` with at most `B` excited registers. -/
abbrev secs (s : State D) (B : ℕ) : Finset (Finset D.S) :=
  (regs s).powerset.filter (fun E => E.card ≤ B)

/-- The block of `Π_B` at `s`. -/
noncomputable def PiBlk (s : State D) (B : ℕ) : Matrix (Omega D) (Omega D) ℂ :=
  ∑ E ∈ secs s B, tens (piS s E)

theorem pinned_mem {s : State D} {ω : Omega D} (h : ¬ Pinned s ω) :
    ∃ p ∈ grp s, ω p ≠ D.line (pos s) p := by
  unfold Pinned at h; push Not at h; exact h

theorem tens_piS_row (s : State D) (E : Finset D.S) (ω ω' : Omega D) (h : ¬ Pinned s ω) :
    tens (piS s E) ω ω' = 0 := by
  obtain ⟨p, hp, hne⟩ := pinned_mem h
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [piS, hp, ee, kd, hne])

theorem tens_piS_col (s : State D) (E : Finset D.S) (ω ω' : Omega D) (h : ¬ Pinned s ω') :
    tens (piS s E) ω ω' = 0 := by
  obtain ⟨p, hp, hne⟩ := pinned_mem h
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [piS, hp, ee, kd, hne])

theorem prod_ite_sub {S : Type} [DecidableEq S] (R E : Finset S) (hE : E ⊆ R) (f g : S → ℂ) :
    ∏ p ∈ R, (if p ∈ E then f p else g p) = (∏ p ∈ E, f p) * ∏ p ∈ R \ E, g p := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]

theorem secEnt_eq_tens (s : State D) (E : Finset D.S) (hE : E ⊆ regs s) (ω ω' : Omega D)
    (hω : Pinned s ω) (hω' : Pinned s ω') : secEnt D s E ω ω' = tens (piS s E) ω ω' := by
  unfold tens
  rw [← Finset.prod_mul_prod_compl (grp s)]
  have h1 : ∏ p ∈ grp s, piS s E p (ω p) (ω' p) = 1 := by
    refine Finset.prod_eq_one (fun p hp => ?_)
    simp [piS, hp, ee, kd, hω p hp, hω' p hp]
  have h2 : ∏ p ∈ (grp s)ᶜ, piS s E p (ω p) (ω' p) =
      ∏ p ∈ (grp s)ᶜ, (if p ∈ E then Qvac D p (ω p) (ω' p) else Pvac D p (ω p) (ω' p)) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have : p ∉ grp s := Finset.mem_compl.mp hp
    simp only [piS, this, ite_false]
    split_ifs <;> rfl
  rw [h1, h2, one_mul]
  exact (prod_ite_sub (regs s) E hE _ _).symm

theorem isLift_PiB (B : ℕ) :
    IsLift (PiB D B) (fun s t => if s = t then PiBlk s B else 0) where
  eq x y := by
    unfold PiB PiBlk
    by_cases h : x.1.1 = y.1.1
    · rw [ite_eq_left h, ite_eq_left h, Matrix.sum_apply]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      have hE' : E ⊆ regs x.1.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      exact secEnt_eq_tens _ E hE' _ _ x.2 (by rw [h]; exact y.2)
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  row s t ω ω' hp := by
    split_ifs
    · simp only [PiBlk, Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun E _ => tens_piS_row s E ω ω' hp)
    · rfl
  col s t ω ω' hp := by
    split_ifs with h
    · subst h
      simp only [PiBlk, Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun E _ => tens_piS_col s E ω ω' hp)
    · rfl

/-- Left multiplication by `Π_B` acts on lifts blockwise. -/
theorem IsLift.PiB_mul {N : Matrix (RegBasis D) (RegBasis D) ℂ} {LN} (B : ℕ) (hN : IsLift N LN) :
    IsLift (PiB D B * N) (fun s t => PiBlk s B * LN s t) := by
  refine (isLift_PiB B |>.mul hN).congr (fun s t => ?_)
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Right multiplication by `Π_B` acts on lifts blockwise. -/
theorem IsLift.mul_PiB {N : Matrix (RegBasis D) (RegBasis D) ℂ} {LN} (B : ℕ) (hN : IsLift N LN) :
    IsLift (N * PiB D B) (fun s t => LN s t * PiBlk t B) := by
  refine (hN.mul (isLift_PiB B)).congr (fun s t => ?_)
  rw [Finset.sum_eq_single t]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ t) h

/-! ### The lift of `bA`. -/

theorem xS_entry (s t : State D) (p : D.S) (ω ω' : Omega D) (hω : Pinned s ω) (hω' : Pinned t ω') :
    xS s t p (ω p) (ω' p) =
      (if p ∈ (grp s ∪ grp t)ᶜ then kd (ω p) (ω' p) else 1) *
      (if p ∈ grp s \ grp t then kd (D.line (pos s) p) (ω' p) else 1) *
      (if p ∈ grp t \ grp s then kd (ω p) (D.line (pos t) p) else 1) := by
  by_cases hs : p ∈ grp s <;> by_cases ht : p ∈ grp t
  · simp [xS, hs, ht, ee, kd, hω p hs, hω' p ht]
  · simp [xS, hs, ht, ee, hω p hs, kd_comm (ω' p), kd_self]
  · simp [xS, hs, ht, ee, kd, hω' p ht]
  · simp [xS, hs, ht, Matrix.one_apply, kd]

theorem Xent_eq_tens (x y : RegBasis D) : Xent D x y = tens (xS x.1.1 y.1.1) x.1.2 y.1.2 := by
  unfold tens Xent
  rw [Finset.prod_congr rfl (fun p _ => xS_entry x.1.1 y.1.1 p x.1.2 y.1.2 x.2 y.2),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.univ_inter]

theorem isLift_bA (AAA : Matrix (State D) (State D) ℂ) :
    IsLift (bA D AAA) (fun s t => AAA s t • tens (xS s t)) where
  eq x y := by
    simp only [bA, Matrix.smul_apply, smul_eq_mul, Xent_eq_tens]
  row s t ω ω' hp := by
    obtain ⟨p, hp, hne⟩ := pinned_mem hp
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show tens (xS s t) ω ω' = 0 from
      Finset.prod_eq_zero (Finset.mem_univ p) (by
        by_cases ht : p ∈ grp t <;> simp [xS, hp, ht, ee, kd, hne]), mul_zero]
  col s t ω ω' hp := by
    obtain ⟨p, hp, hne⟩ := pinned_mem hp
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show tens (xS s t) ω ω' = 0 from
      Finset.prod_eq_zero (Finset.mem_univ p) (by
        by_cases hs : p ∈ grp s <;> simp [xS, hp, hs, ee, kd, hne]), mul_zero]

/-! ### Completeness and orthogonality of the sectors. -/

theorem sum_tens_piS (s : State D) :
    ∑ E ∈ (regs s).powerset, tens (piS s E) = tens (pinS s) := by
  ext ω ω'
  rw [Matrix.sum_apply]
  unfold tens
  have key : ∀ E ∈ (regs s).powerset, ∏ p, piS s E p (ω p) (ω' p) =
      (∏ p ∈ grp s, pinS s p (ω p) (ω' p)) *
        ((∏ p ∈ E, Qvac D p (ω p) (ω' p)) * ∏ p ∈ regs s \ E, Pvac D p (ω p) (ω' p)) := by
    intro E hE
    rw [← Finset.prod_mul_prod_compl (grp s)]
    congr 1
    · exact Finset.prod_congr rfl (fun p hp => by simp [piS, pinS, hp])
    · rw [← prod_ite_sub (regs s) E (Finset.mem_powerset.mp hE)]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have : p ∉ grp s := Finset.mem_compl.mp hp
      simp only [piS, this, ite_false]
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum,
    ← Finset.prod_add (fun p => Qvac D p (ω p) (ω' p)) (fun p => Pvac D p (ω p) (ω' p)),
    ← Finset.prod_mul_prod_compl (grp s)]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have : p ∉ grp s := Finset.mem_compl.mp hp
  simp only [pinS, this, ite_false]
  rw [← Matrix.add_apply, Q_add_P]

theorem tens_piS_mul (s : State D) (E F : Finset D.S) (hE : E ⊆ regs s) (hF : F ⊆ regs s) :
    tens (piS s E) * tens (piS s F) = if E = F then tens (piS s E) else 0 := by
  rw [tens_mul]
  split_ifs with h
  · subst h
    congr 1
    funext p
    by_cases hp : p ∈ grp s
    · simp only [piS, hp, ite_true]
      rw [ee_mul_ee]
      simp [kd]
    · simp only [piS, hp, ite_false]
      split_ifs
      · exact Q_mul_Q p
      · exact P_mul_P p
  · have hex : (∃ p ∈ E, p ∉ F) ∨ (∃ p ∈ F, p ∉ E) := by
      by_contra hc
      push Not at hc
      exact h (Finset.Subset.antisymm (fun a ha => hc.1 a ha) (fun a ha => hc.2 a ha))
    rcases hex with ⟨p, hpE, hpF⟩ | ⟨p, hpF, hpE⟩
    · apply tens_eq_zero _ p
      have : p ∉ grp s := Finset.mem_compl.mp (hE hpE)
      simp only [piS, this, hpE, hpF, ite_false, ite_true]
      exact Q_mul_P p
    · apply tens_eq_zero _ p
      have : p ∉ grp s := Finset.mem_compl.mp (hF hpF)
      simp only [piS, this, hpE, hpF, ite_false, ite_true]
      exact P_mul_Q p

theorem pinS_mul_xS (s t : State D) (p : D.S) : pinS s p * xS s t p = xS s t p := by
  by_cases hs : p ∈ grp s
  · by_cases ht : p ∈ grp t <;> simp [pinS, xS, hs, ht, ee_mul_ee, kd]
  · simp [pinS, xS, hs]

end Reg
end


-- 原模块 RegSector
section
/-!
# Sector facts used by Submult: `Π_B Π_b = Π_b` for `b ≤ B`, `Π_0 bu = bu`, `Π_Bᴴ = Π_B`.
-/

namespace Reg

open Matrix Finset

variable {D : Setup}

theorem IsLiftV.congr {v : RegBasis D → ℂ} {L L'} (hv : IsLiftV v L) (h : ∀ s, L s = L' s) :
    IsLiftV v L' where
  eq x := by rw [hv.eq, h]
  pin s ω hp := by rw [← h]; exact hv.pin _ _ hp

theorem PiBlk_mul (s : State D) {b B : ℕ} (h : b ≤ B) : PiBlk s B * PiBlk s b = PiBlk s b := by
  unfold PiBlk
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun E hE => Finset.sum_congr rfl (fun F hF =>
    tens_piS_mul s E F (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)))]
  simp only [Finset.sum_ite_eq]
  rw [← Finset.sum_filter]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h'
    exact h'.2
  · intro h'
    exact ⟨⟨h'.1, h'.2.trans h⟩, h'⟩

theorem PiB_mono {b B : ℕ} (h : b ≤ B) : PiB D B * PiB D b = PiB D b := by
  refine ((isLift_PiB b).PiB_mul B).ext ((isLift_PiB b).congr (fun s t => ?_))
  show (if s = t then PiBlk s b else 0) = PiBlk s B * (if s = t then PiBlk s b else 0)
  split_ifs with hst
  · exact (PiBlk_mul s h).symm
  · simp

/-- The coefficient of `bu` at a state. -/
noncomputable def buC (s : State D) : ℂ :=
  if pos s = D.root then (C D : ℂ) * (∏ p ∈ grp s, ov D p) * (∏ p ∈ (grp s)ᶜ, ov D p) else 0

theorem isLiftV_bu : IsLiftV (bu D) (fun s => buC s • tensV (pinV s)) where
  eq x := by
    have h1 : tensV (pinV x.1.1) x.1.2 = 1 := Finset.prod_eq_one (fun p _ => by
      by_cases hp : p ∈ grp x.1.1
      · simp [pinV, hp, x.2 p hp]
      · simp [pinV, hp])
    simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one]
    rfl
  pin s ω h := by
    obtain ⟨p, hp, hne⟩ := pinned_mem h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show tensV (pinV s) ω = 0 from Finset.prod_eq_zero (Finset.mem_univ p)
      (by simp [pinV, hp, kd, hne]), mul_zero]

theorem ee_mulVec {α : Type} [Fintype α] [DecidableEq α] (a b : α) (f : α → ℂ) :
    ee a b *ᵥ f = fun u => kd u a * f b := by
  ext u
  simp only [ee, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single b]
  · simp [kd]
  · intro w _ hw
    simp [kd, hw]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem secs_zero (s : State D) : secs s 0 = {∅} := by
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Nat.le_zero,
    Finset.card_eq_zero]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨Finset.empty_subset _, rfl⟩

theorem piS_mulVec_pinV (s : State D) (p : D.S) : piS s ∅ p *ᵥ pinV s p = pinV s p := by
  by_cases hp : p ∈ grp s
  · simp only [piS, pinV, hp, ite_true]
    rw [ee_mulVec]
    simp [kd]
  · simp only [piS, pinV, hp, ite_false, Finset.notMem_empty]
    exact P_mulVec_one p

theorem PiB_bu : PiB D 0 *ᵥ bu D = bu D := by
  refine ((isLift_PiB 0).mulVec isLiftV_bu).ext (isLiftV_bu.congr (fun s => ?_))
  symm
  rw [Finset.sum_eq_single s]
  · simp only [ite_true, PiBlk, secs_zero, Finset.sum_singleton]
    rw [Matrix.mulVec_smul, tens_mulVec]
    congr 1
    congr 1
    funext p
    exact piS_mulVec_pinV s p
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem star_ov_lift (p : D.S) : star (ov D p) = ov D p := by
  simp [ov]

theorem star_Pvac (p : D.S) (a b : D.L p) : star (Pvac D p a b) = Pvac D p b a := by
  simp only [Pvac, star_mul', star_ov_lift]

theorem star_Qvac (p : D.S) (a b : D.L p) : star (Qvac D p a b) = Qvac D p b a := by
  simp only [Qvac, Matrix.sub_apply, star_sub, star_Pvac, Matrix.one_apply]
  congr 1
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem star_secEnt (s : State D) (E : Finset D.S) (ω ω' : Omega D) :
    star (secEnt D s E ω ω') = secEnt D s E ω' ω := by
  unfold secEnt
  simp only [star_mul', star_prod, star_Pvac, star_Qvac]

theorem PiB_herm (B : ℕ) : (PiB D B)ᴴ = PiB D B := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold PiB
  by_cases h : x.1.1 = y.1.1
  · rw [ite_eq_left h.symm, ite_eq_left h, star_sum, h]
    simp only [star_secEnt]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

end Reg
end


-- 原模块 RegBound
section
/-!
# Elementary facts about `normSq` and `IsBound` (helper for Submult): sums of bounds bound sums,
a bound of `M` bounds `Mᴴ`, Cauchy–Schwarz, and `⟨u, Q Qᴴ u⟩ = ‖Qᴴ u‖²`.
-/

namespace Reg

open Matrix

section

variable {m k : Type} [Fintype m] [Fintype k]

theorem normSq_nonneg' (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem normSq_eq (v : m → ℂ) : normSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  rfl

theorem isBound_iff (M : Matrix m k ℂ) (c : ℝ) (hc : 0 ≤ c) :
    IsBound M c ↔ ∀ x : k → ℂ, ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ := by
  unfold IsBound
  simp only [hc, true_and, normSq_eq]
  refine forall_congr' (fun x => ?_)
  rw [← mul_pow]
  exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))

theorem isBound_add {M N : Matrix m k ℂ} {a b : ℝ} (hM : IsBound M a) (hN : IsBound N b) :
    IsBound (M + N) (a + b) := by
  have ha := hM.1
  have hb := hN.1
  rw [isBound_iff _ _ ha] at hM
  rw [isBound_iff _ _ hb] at hN
  rw [isBound_iff _ _ (add_nonneg ha hb)]
  intro x
  rw [Matrix.add_mulVec, WithLp.toLp_add]
  calc _ ≤ ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ +
        ‖(WithLp.toLp 2 (N *ᵥ x) : EuclideanSpace ℂ m)‖ := norm_add_le _ _
    _ ≤ a * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ + b * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ :=
        add_le_add (hM x) (hN x)
    _ = (a + b) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ := by ring

theorem isBound_zero : IsBound (0 : Matrix m k ℂ) 0 := by
  refine ⟨le_refl 0, fun x => ?_⟩
  simp [normSq, Matrix.zero_mulVec]

theorem isBound_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (M : ι → Matrix m k ℂ) (c : ι → ℝ)
    (h : ∀ i ∈ s, IsBound (M i) (c i)) : IsBound (∑ i ∈ s, M i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isBound_zero (m := m) (k := k))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isBound_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem star_dot_self (v : m → ℂ) : star v ⬝ᵥ v = ((normSq v : ℝ) : ℂ) := by
  simp only [dotProduct, normSq, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.conj_mul']
  rfl

theorem norm_dot_le (x w : m → ℂ) : ‖star x ⬝ᵥ w‖ ≤
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ m)‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ m) (WithLp.toLp 2 w)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_comm] at this

theorem isBound_conjTranspose {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) : IsBound Mᴴ c := by
  have hc := h.1
  rw [isBound_iff _ _ hc] at h ⊢
  intro x
  have key : ((normSq (Mᴴ *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ x)) := by
    rw [← star_dot_self, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec]
  have h1 : ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ *
        (c * ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖) := by
    rw [← normSq_eq]
    have h2 := norm_dot_le x (M *ᵥ (Mᴴ *ᵥ x))
    rw [← key, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  by_cases hy : ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ = 0
  · rw [hy]
    exact mul_nonneg hc (norm_nonneg _)
  · have hpos : 0 < ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have h3 : ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ *
        ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ ≤
        (c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖) *
          ‖(WithLp.toLp 2 (Mᴴ *ᵥ x) : EuclideanSpace ℂ k)‖ := by
      nlinarith [h1]
    exact le_of_mul_le_mul_right h3 hpos

theorem dot_QQh (Q : Matrix m k ℂ) (u : m → ℂ) :
    star u ⬝ᵥ ((Q * Qᴴ) *ᵥ u) = ((normSq (Qᴴ *ᵥ u) : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← star_dot_self, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

end

end Reg
end


-- 原模块 RegSubmultProof
section
/-!
# Proof of `Reg.Submult` (n21, eq:submult with B ≥ K R, the paper lines 713-719) from
`Reg.Split` (n19) and `Reg.Raise` (n20).

(i) `bu` lies in the range of `Π_0`. By Raise, each factor `X ∈ {bA, bAᴴ}` sends the range of
`Π_b` into the range of `Π_{b+K}`; while `b + K ≤ B`, `X v = (Π_B X Π_B) v` (using `Π_B Π_b = Π_b`),
so `‖X v‖ ≤ c ‖v‖` (a bound of `Π_B bA Π_B` also bounds its adjoint `Π_B bAᴴ Π_B`). With
`W = (bA bAᴴ)^m` for `R = 2m` and `W = bAᴴ (bA bAᴴ)^m` for `R = 2m+1`, `(bA bAᴴ)^R = Wᴴ W`
and `⟨bu, (bA bAᴴ)^R bu⟩ = ‖W bu‖² ≤ c^{2R} ‖bu‖²`, the word having `R` factors and `K R ≤ B`.
(ii) By Split, `Π_B bA Π_B = ∑ Π_B bA^{St,I} Π_B`, and bounds add.
-/

namespace Reg

open Matrix

theorem submult_proof (hS : Split) (hR : Raise) : Submult := by
  intro D AAA hJ R B hRB
  have hRa : ∀ b, PiB D (b + D.K) * bA D AAA * PiB D b = bA D AAA * PiB D b :=
    fun b => (hR D AAA hJ b).1
  have hRh : ∀ b, PiB D (b + D.K) * (bA D AAA)ᴴ * PiB D b = (bA D AAA)ᴴ * PiB D b :=
    fun b => (hR D AAA hJ b).2
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- (i)
    have hcH : IsBound (PiB D B * (bA D AAA)ᴴ * PiB D B) c := by
      have := isBound_conjTranspose hc
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, PiB_herm, ← Matrix.mul_assoc]
        at this
    have step : ∀ X : Matrix (RegBasis D) (RegBasis D) ℂ,
        (∀ b, PiB D (b + D.K) * X * PiB D b = X * PiB D b) →
        IsBound (PiB D B * X * PiB D B) c →
        ∀ (b : ℕ) (v : RegBasis D → ℂ), PiB D b *ᵥ v = v → b + D.K ≤ B →
          PiB D (b + D.K) *ᵥ (X *ᵥ v) = X *ᵥ v ∧ normSq (X *ᵥ v) ≤ c ^ 2 * normSq v := by
      intro X hX hXc b v hv hb
      have e1 : PiB D (b + D.K) *ᵥ (X *ᵥ v) = X *ᵥ v := by
        have h := congrArg (fun M => M *ᵥ v) (hX b)
        simp only [← Matrix.mulVec_mulVec, hv] at h
        exact h
      refine ⟨e1, ?_⟩
      have e2 : PiB D B *ᵥ v = v := by
        rw [← hv, Matrix.mulVec_mulVec, PiB_mono (by omega : b ≤ B)]
      have e3 : PiB D B *ᵥ (X *ᵥ v) = X *ᵥ v := by
        rw [← e1, Matrix.mulVec_mulVec, PiB_mono hb]
      have e4 : (PiB D B * X * PiB D B) *ᵥ v = X *ᵥ v := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e2, e3]
      rw [← e4]
      exact hXc.2 v
    have chain : ∀ j : ℕ, 2 * j * D.K ≤ B →
        PiB D (2 * j * D.K) *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ bu D) =
          (bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ bu D ∧
        normSq ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ bu D) ≤ c ^ (4 * j) * normSq (bu D) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [PiB_bu]
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := ih (by nlinarith)
        obtain ⟨h3, h4⟩ := step _ hRh hcH (2 * j * D.K) _ h1 (by nlinarith)
        obtain ⟨h5, h6⟩ := step _ hRa hc (2 * j * D.K + D.K) _ h3 (by nlinarith)
        have ev : (bA D AAA * (bA D AAA)ᴴ) ^ (j + 1) *ᵥ bu D =
            bA D AAA *ᵥ ((bA D AAA)ᴴ *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ bu D)) := by
          rw [pow_succ', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [ev]
        refine ⟨?_, ?_⟩
        · rw [show 2 * (j + 1) * D.K = 2 * j * D.K + D.K + D.K by ring]
          exact h5
        · calc _ ≤ c ^ 2 * normSq ((bA D AAA)ᴴ *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ bu D)) := h6
            _ ≤ c ^ 2 * (c ^ 2 * normSq ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ bu D)) :=
                mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
            _ ≤ c ^ 2 * (c ^ 2 * (c ^ (4 * j) * normSq (bu D))) := by gcongr
            _ = c ^ (4 * (j + 1)) * normSq (bu D) := by ring
    have hX : (bA D AAA * (bA D AAA)ᴴ)ᴴ = bA D AAA * (bA D AAA)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' R
    · -- R = 2m: (bA bAᴴ)^(2m) = W Wᴴ with W = (bA bAᴴ)^m
      have hm := chain m (by rw [show 2 * m * D.K = D.K * (2 * m) by ring]; exact hRB)
      have e : (bA D AAA * (bA D AAA)ᴴ) ^ (2 * m) =
          (bA D AAA * (bA D AAA)ᴴ) ^ m * ((bA D AAA * (bA D AAA)ᴴ) ^ m)ᴴ := by
        rw [Matrix.conjTranspose_pow, hX, two_mul, pow_add]
      rw [e, dot_QQh, Matrix.conjTranspose_pow, hX, Complex.norm_real,
        Real.norm_of_nonneg (normSq_nonneg' _)]
      calc _ ≤ c ^ (4 * m) * normSq (bu D) := hm.2
        _ = normSq (bu D) * c ^ (2 * (2 * m)) := by ring
    · -- R = 2m+1: (bA bAᴴ)^(2m+1) = Q Qᴴ with Q = (bA bAᴴ)^m bA
      have hm := chain m (by nlinarith)
      have e : (bA D AAA * (bA D AAA)ᴴ) ^ (2 * m + 1) =
          ((bA D AAA * (bA D AAA)ᴴ) ^ m * bA D AAA) *
            ((bA D AAA * (bA D AAA)ᴴ) ^ m * bA D AAA)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
          show 2 * m + 1 = m + (m + 1) by ring, pow_add, pow_succ']
        simp only [Matrix.mul_assoc]
      obtain ⟨_, h4⟩ := step _ hRh hcH (2 * m * D.K) _ hm.1 (by nlinarith)
      rw [e, dot_QQh, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
        ← Matrix.mulVec_mulVec, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _)]
      calc _ ≤ c ^ 2 * normSq ((bA D AAA * (bA D AAA)ᴴ) ^ m *ᵥ bu D) := h4
        _ ≤ c ^ 2 * (c ^ (4 * m) * normSq (bu D)) := mul_le_mul_of_nonneg_left hm.2 (sq_nonneg c)
        _ = normSq (bu D) * c ^ (2 * (2 * m + 1)) := by ring
  · -- (ii)
    have e : PiB D B * bA D AAA * PiB D B =
        ∑ St : Finset (Fin D.K), ∑ I : Finset (Fin D.K), PiB D B * ASI D AAA St I * PiB D B := by
      rw [hS D AAA hJ]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [e]
    exact isBound_sum _ _ _ (fun St _ => isBound_sum _ _ _ (fun I _ => hc St I))

end Reg
end


-- 原模块 RegSplitProof
section
/-!
# Proof of `Reg.Split` (n19, eq:split, the paper line 711).

At an entry `(x, y)` with `AAA(s,t) ≠ 0` the states are joined, so `band` restricted to
`G_s \ G_t` (and to `G_t \ G_s`) is a bijection onto `Fin K`. Each factor `kd` is `Q + P`
(`kd a b = Qvac a b + ov * ov`), and expanding the product over a set on which `band` is a
bijection onto `Fin K` gives the sum over `I : Finset (Fin K)` (`prod_add_band`).
-/

namespace Reg

open Matrix Finset

/-- Expanding `∏ (f + g)` over a set meeting every band exactly once, indexed by subsets of bands. -/
theorem prod_add_band {S : Type} [DecidableEq S] {K : ℕ} (band : S → Fin K) (T : Finset S)
    (hT : ∀ i : Fin K, (T.filter (fun p => band p = i)).card = 1) (f g : S → ℂ) :
    ∏ p ∈ T, (f p + g p) = ∑ I : Finset (Fin K), ∏ p ∈ T, (if band p ∈ I then f p else g p) := by
  have hinj : ∀ p ∈ T, ∀ q ∈ T, band p = band q → p = q := by
    intro p hp q hq hpq
    exact Finset.card_le_one.mp (hT (band q)).le p (by simp [hp, hpq]) q (by simp [hq])
  have hsurj : ∀ i : Fin K, ∃ p ∈ T, band p = i := by
    intro i
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hT i]; norm_num)
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have key : ∀ U ∈ T.powerset, T.filter (fun p => band p ∈ U.image band) = U := by
    intro U hU
    have hU' : U ⊆ T := Finset.mem_powerset.mp hU
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, q, hq, hqp⟩
      rwa [hinj p hp q (hU' hq) hqp.symm]
    · intro hp
      exact ⟨hU' hp, p, hp, rfl⟩
  rw [Finset.prod_add]
  refine Finset.sum_nbij' (fun U => U.image band) (fun I => T.filter (fun p => band p ∈ I))
    ?_ ?_ ?_ ?_ ?_
  · intro U _
    simp
  · intro I _
    simp [Finset.filter_subset]
  · exact key
  · intro I _
    ext i
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpI⟩, rfl⟩
      exact hpI
    · intro hi
      obtain ⟨p, hp, rfl⟩ := hsurj i
      exact ⟨p, ⟨hp, hi⟩, rfl⟩
  · intro U hU
    rw [Finset.prod_ite, key U hU]
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    have hU' : U ⊆ T := Finset.mem_powerset.mp hU
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hp, hn⟩
      refine ⟨hp, ?_⟩
      rintro ⟨q, hq, hqp⟩
      exact hn (by rwa [hinj p hp q (hU' hq) hqp.symm])
    · rintro ⟨hp, hn⟩
      exact ⟨hp, fun hpU => hn ⟨p, hpU, rfl⟩⟩

/-- In a band where `G` has `J+1` sites and `G ∩ G'` has `J`, `G \ G'` has exactly one. -/
theorem card_sdiff_band {S : Type} [DecidableEq S] {K J : ℕ} (band : S → Fin K) (G G' : Finset S)
    (i : Fin K) (hG : (G.filter (fun p => band p = i)).card = J + 1)
    (hI : ((G ∩ G').filter (fun p => band p = i)).card = J) :
    ((G \ G').filter (fun p => band p = i)).card = 1 := by
  have e : (G \ G').filter (fun p => band p = i) =
      G.filter (fun p => band p = i) \ (G ∩ G').filter (fun p => band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have e2 : (G ∩ G').filter (fun p => band p = i) ∩ G.filter (fun p => band p = i) =
      (G ∩ G').filter (fun p => band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [e, Finset.card_sdiff, e2, hG, hI]
  omega

theorem kd_eq_Q_add (D : Setup) (p : D.S) (a b : D.L p) :
    kd a b = Qvac D p a b + ov D p * ov D p := by
  simp [kd, Qvac, Pvac, Matrix.sub_apply, Matrix.one_apply]

theorem split_proof : Split := by
  intro D AAA hJ
  ext x y
  simp only [Matrix.sum_apply]
  by_cases h0 : AAA x.1.1 y.1.1 = 0
  · simp [bA, ASI, h0]
  have hj := hJ _ _ h0
  have hB : ∀ i, ((grp x.1.1 \ grp y.1.1).filter (fun p => D.band p = i)).card = 1 := by
    intro i
    exact card_sdiff_band D.band _ _ i (x.1.1.2 i) (hj i)
  have hA : ∀ i, ((grp y.1.1 \ grp x.1.1).filter (fun p => D.band p = i)).card = 1 := by
    intro i
    refine card_sdiff_band D.band _ _ i (y.1.1.2 i) ?_
    rw [Finset.inter_comm]
    exact hj i
  have eB : (∏ p ∈ grp x.1.1 \ grp y.1.1, kd (D.line (pos x.1.1) p) (y.1.2 p)) =
      ∑ I : Finset (Fin D.K), ∏ p ∈ grp x.1.1 \ grp y.1.1,
        (if D.band p ∈ I then Qvac D p (D.line (pos x.1.1) p) (y.1.2 p) else ov D p * ov D p) := by
    rw [← prod_add_band D.band _ hB]
    exact Finset.prod_congr rfl (fun p _ => kd_eq_Q_add D p _ _)
  have eA : (∏ p ∈ grp y.1.1 \ grp x.1.1, kd (x.1.2 p) (D.line (pos y.1.1) p)) =
      ∑ St : Finset (Fin D.K), ∏ p ∈ grp y.1.1 \ grp x.1.1,
        (if D.band p ∈ St then Qvac D p (x.1.2 p) (D.line (pos y.1.1) p) else ov D p * ov D p) := by
    rw [← prod_add_band D.band _ hA]
    exact Finset.prod_congr rfl (fun p _ => kd_eq_Q_add D p _ _)
  show AAA x.1.1 y.1.1 * Xent D x y = _
  unfold Xent ASI
  rw [eB, eA]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun St _ => Finset.sum_congr rfl (fun I _ => ?_))
  ring

end Reg
end


-- 原模块 RegRaiseProof
section
/-!
# Proof of `Reg.Raise` (n20, the paper line 713).

Blockwise (`IsLift`), the block `(s,t)` of `Π_{B+K} bA Π_B` is
`∑_{E ≤ B+K} ∑_{E' ≤ B} AAA(s,t) tens(piS s E · xS s t · piS t E')`. For joined `s,t`, a sector `E`
at `s` with `|E| > B + K` and a sector `E'` at `t` with `|E'| ≤ B` leave a site `p ∈ E` outside
`G_s ∪ G_t ∪ E'` (`exists_low`, since `|G_t \ G_s| = K`), where the site factor is `Q · 1 · P = 0`.
Adding these zero terms, completeness `∑_{E ⊆ regs s} Π_{s,E} = pin_s` and `pin_s X = X` give the
block of `bA Π_B`. The adjoint case is the same statement for `AAAᴴ`, since `bAᴴ = bA (AAAᴴ)`
(`Xent` is symmetric and real) and `JoinedSupport` passes to `AAAᴴ`.
-/

namespace Reg

open Matrix Finset

variable {D : Setup}

theorem card_sdiff_one (G G' : Finset D.S) (i : Fin D.K)
    (hG : (G.filter (fun p => D.band p = i)).card = D.J + 1)
    (hI : ((G ∩ G').filter (fun p => D.band p = i)).card = D.J) :
    ((G \ G').filter (fun p => D.band p = i)).card = 1 := by
  have e : (G \ G').filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ G').filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have e2 : (G ∩ G').filter (fun p => D.band p = i) ∩ G.filter (fun p => D.band p = i) =
      (G ∩ G').filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [e, Finset.card_sdiff, e2, hG, hI]
  omega

/-- For joined `s, t`, `|G_t \ G_s| = K`. -/
theorem card_arrive (s t : State D) (hj : Joined D s t) : (grp t \ grp s).card = D.K := by
  rw [Finset.card_eq_sum_card_fiberwise (f := D.band) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  rw [Finset.sum_congr rfl (fun i _ => card_sdiff_one (grp t) (grp s) i (t.2 i)
    (by rw [Finset.inter_comm]; exact hj i))]
  simp

theorem exists_low (s t : State D) (hj : Joined D s t) (B : ℕ) (E E' : Finset D.S)
    (hE : E ⊆ regs s) (hEc : ¬ E.card ≤ B + D.K) (hE'c : E'.card ≤ B) :
    ∃ p ∈ E, p ∉ grp t ∧ p ∉ E' := by
  have hK := card_arrive s t hj
  by_contra hc
  push Not at hc
  have hsub : E ⊆ E' ∪ (grp t \ grp s) := by
    intro p hp
    by_cases ht : p ∈ grp t
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, Finset.mem_compl.mp (hE hp)⟩)
    · exact Finset.mem_union_left _ (hc p hp ht)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem block_low (s t : State D) (hj : Joined D s t) (B : ℕ) (E' : Finset D.S)
    (hE' : E' ∈ secs t B) :
    PiBlk s (B + D.K) * tens (xS s t) * tens (piS t E') = tens (xS s t) * tens (piS t E') := by
  have hE'c : E'.card ≤ B := (Finset.mem_filter.mp hE').2
  unfold PiBlk
  rw [Finset.sum_mul, Finset.sum_mul]
  have hz : ∑ E ∈ (regs s).powerset.filter (fun E => ¬ E.card ≤ B + D.K),
      tens (piS s E) * tens (xS s t) * tens (piS t E') = 0 := by
    refine Finset.sum_eq_zero (fun E hE => ?_)
    obtain ⟨hEs, hEc⟩ := Finset.mem_filter.mp hE
    have hEs' : E ⊆ regs s := Finset.mem_powerset.mp hEs
    obtain ⟨p, hpE, hpt, hpE'⟩ := exists_low s t hj B E E' hEs' hEc hE'c
    have hps : p ∉ grp s := Finset.mem_compl.mp (hEs' hpE)
    rw [tens_mul, tens_mul]
    apply tens_eq_zero _ p
    simp only [piS, xS, hps, hpt, hpE, hpE', ite_false, ite_true, Matrix.mul_one]
    exact Q_mul_P p
  rw [← add_zero (∑ E ∈ secs s (B + D.K), _), ← hz, Finset.sum_filter_add_sum_filter_not,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_tens_piS, tens_mul (pinS s), funext (pinS_mul_xS s t)]

theorem raise_main (AAA : Matrix (State D) (State D) ℂ) (hJ : JoinedSupport D AAA) (B : ℕ) :
    PiB D (B + D.K) * bA D AAA * PiB D B = bA D AAA * PiB D B := by
  have h1 := ((isLift_bA AAA).PiB_mul (B + D.K)).mul_PiB B
  have h2 := (isLift_bA AAA).mul_PiB B
  refine h1.ext (h2.congr (fun s t => ?_))
  by_cases h0 : AAA s t = 0
  · simp [h0]
  have hj := hJ s t h0
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  unfold PiBlk
  rw [Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun E' hE' => ?_)
  exact (block_low s t hj B E' hE').symm

theorem star_kd {α : Type} [DecidableEq α] (a b : α) : star (kd a b) = kd a b := by
  unfold kd
  split_ifs <;> simp

theorem star_Xent (x y : RegBasis D) : star (Xent D x y) = Xent D x y := by
  unfold Xent
  simp only [star_mul', star_prod, star_kd]

theorem Xent_symm (x y : RegBasis D) : Xent D y x = Xent D x y := by
  unfold Xent
  have e1 : ∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (y.1.2 p) (x.1.2 p) =
      ∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (x.1.2 p) (y.1.2 p) :=
    Finset.prod_congr rfl (fun p _ => kd_comm _ _)
  have e2 : ∏ p ∈ grp y.1.1 \ grp x.1.1, kd (D.line (pos y.1.1) p) (x.1.2 p) =
      ∏ p ∈ grp y.1.1 \ grp x.1.1, kd (x.1.2 p) (D.line (pos y.1.1) p) :=
    Finset.prod_congr rfl (fun p _ => kd_comm _ _)
  have e3 : ∏ p ∈ grp x.1.1 \ grp y.1.1, kd (y.1.2 p) (D.line (pos x.1.1) p) =
      ∏ p ∈ grp x.1.1 \ grp y.1.1, kd (D.line (pos x.1.1) p) (y.1.2 p) :=
    Finset.prod_congr rfl (fun p _ => kd_comm _ _)
  rw [Finset.union_comm (grp y.1.1), e1, e2, e3]
  ring

theorem bA_conjTranspose (AAA : Matrix (State D) (State D) ℂ) : (bA D AAA)ᴴ = bA D AAAᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold bA
  rw [star_mul', star_Xent, Xent_symm, Matrix.conjTranspose_apply]

theorem joinedSupport_conjTranspose (AAA : Matrix (State D) (State D) ℂ)
    (hJ : JoinedSupport D AAA) : JoinedSupport D AAAᴴ := by
  intro s t h i
  have h' : AAA t s ≠ 0 := by
    intro h0
    apply h
    simp [Matrix.conjTranspose_apply, h0]
  rw [Finset.inter_comm]
  exact hJ t s h' i

theorem raise_proof : Raise := by
  intro D AAA hJ B
  refine ⟨raise_main AAA hJ B, ?_⟩
  rw [bA_conjTranspose]
  exact raise_main _ (joinedSupport_conjTranspose AAA hJ) B

end Reg
end


-- 原模块 RegLocal
section
namespace Reg
open Matrix
open scoped BigOperators

theorem n_pos (D : Setup) (p : D.S) : 0 < n D p := Fintype.card_pos

@[simp] theorem star_ov (D : Setup) (p : D.S) : star (ov D p) = ov D p := by
  simp [ov]

theorem card_mul_ov_sq (D : Setup) (p : D.S) :
    (n D p : ℂ) * (ov D p * ov D p) = 1 := by
  have hn : (0 : ℝ) < n D p := by exact_mod_cast n_pos D p
  have hs : Real.sqrt (n D p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn)
  have hsq := Real.sq_sqrt (le_of_lt hn)
  have hr : (n D p : ℝ) * ((Real.sqrt (n D p : ℝ))⁻¹ *
      (Real.sqrt (n D p : ℝ))⁻¹) = 1 := by field_simp; nlinarith
  simpa [ov] using congrArg Complex.ofReal hr

@[simp] theorem Pvac_star (D : Setup) (p : D.S) (a b : D.L p) :
    star (Pvac D p a b) = Pvac D p a b := by simp [Pvac]

@[simp] theorem Pvac_symm (D : Setup) (p : D.S) (a b : D.L p) :
    Pvac D p b a = Pvac D p a b := rfl

@[simp] theorem Qvac_star (D : Setup) (p : D.S) (a b : D.L p) :
    star (Qvac D p a b) = Qvac D p a b := by
  classical
  simp [Qvac, Matrix.one_apply, star_sub]

theorem Qvac_symm (D : Setup) (p : D.S) (a b : D.L p) :
    Qvac D p b a = Qvac D p a b := by
  classical
  simp [Qvac, Matrix.one_apply, eq_comm]

theorem Pvac_sq (D : Setup) (p : D.S) : Pvac D p * Pvac D p = Pvac D p := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Pvac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := card_mul_ov_sq D p
  dsimp [n] at h
  calc
    _ = ((Fintype.card (D.L p) : ℂ) * (ov D p * ov D p)) * (ov D p * ov D p) := by ring
    _ = _ := by rw [h, one_mul]

theorem Qvac_sq (D : Setup) (p : D.S) : Qvac D p * Qvac D p = Qvac D p := by
  rw [Qvac, sub_mul, mul_sub, mul_sub, one_mul, mul_one, Pvac_sq]
  simp only [one_mul]
  abel

theorem Pvac_Qvac (D : Setup) (p : D.S) : Pvac D p * Qvac D p = 0 := by
  rw [Qvac, mul_sub, mul_one, Pvac_sq, sub_self]

theorem Qvac_Pvac (D : Setup) (p : D.S) : Qvac D p * Pvac D p = 0 := by
  rw [Qvac, sub_mul, one_mul, Pvac_sq, sub_self]

theorem Qvac_sum (D : Setup) (p : D.S) (a : D.L p) :
    ∑ b : D.L p, Qvac D p a b = 0 := by
  classical
  simp only [Qvac, Matrix.sub_apply, Matrix.one_apply, Pvac, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change 1 - (n D p : ℂ) * (ov D p * ov D p) = 0
  rw [card_mul_ov_sq, sub_self]

noncomputable def frame (D : Setup) (p : D.S) (a : D.L p) (f : Option (D.L p)) : ℂ :=
  f.elim (ov D p) (fun l => Qvac D p a l)

@[simp] theorem frame_none (D : Setup) (p : D.S) (a : D.L p) :
    frame D p a none = ov D p := rfl
@[simp] theorem frame_some (D : Setup) (p : D.S) (a l : D.L p) :
    frame D p a (some l) = Qvac D p a l := rfl
@[simp] theorem star_frame (D : Setup) (p : D.S) (a : D.L p) (f : Option (D.L p)) :
    star (frame D p a f) = frame D p a f := by cases f <;> simp

theorem frame_complete (D : Setup) (p : D.S) (a b : D.L p) :
    ∑ f : Option (D.L p), frame D p a f * star (frame D p b f) = kd a b := by
  classical
  rw [Fintype.sum_option]
  simp only [frame_none, frame_some, star_ov, Qvac_star]
  have h := congrArg (fun M : Matrix (D.L p) (D.L p) ℂ => M a b) (Qvac_sq D p)
  simp only [Matrix.mul_apply] at h
  have hr : (∑ l : D.L p, Qvac D p a l * Qvac D p b l) =
      ∑ l : D.L p, Qvac D p a l * Qvac D p l b := by
    apply Finset.sum_congr rfl
    intro l _
    rw [Qvac_symm D p b l]
  rw [hr]
  rw [h]
  simp [Qvac, Pvac, Matrix.one_apply, kd]

theorem proj_frame (D : Setup) (p : D.S) (a : D.L p)
    (f : Option (D.L p)) (excited : Bool) :
    (∑ b : D.L p, (if excited then Qvac D p a b else Pvac D p a b) * frame D p b f) =
    if excited = f.isSome then frame D p a f else 0 := by
  classical
  cases excited
  · cases f with
    | none =>
      simp only [Bool.false_eq_true, ite_false, Option.isSome_none, frame_none, ite_true]
      simp only [Pvac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h := card_mul_ov_sq D p
      dsimp [n] at h
      calc
        _ = ((Fintype.card (D.L p) : ℂ) * (ov D p * ov D p)) * ov D p := by ring
        _ = _ := by rw [h, one_mul]
    | some l =>
      simpa only [Bool.false_eq_true, ite_false, Option.isSome_some, frame_some, Matrix.mul_apply, Matrix.zero_apply] using
        congrArg (fun M : Matrix (D.L p) (D.L p) ℂ => M a l) (Pvac_Qvac D p)
  · cases f with
    | none =>
      simp only [Bool.true_eq, ite_true, Option.isSome_none, Bool.true_eq_false, ite_false, frame_none]
      rw [← Finset.sum_mul, Qvac_sum, zero_mul]
      simp
    | some l =>
      simpa only [Bool.true_eq, ite_true, Option.isSome_some, frame_some, Matrix.mul_apply] using
        congrArg (fun M : Matrix (D.L p) (D.L p) ℂ => M a l) (Qvac_sq D p)

end Reg
end


-- 原模块 RegFibres
section
namespace Reg
open Matrix
open scoped BigOperators

abbrev RegAt (D : Setup) (s : State D) := (p : ↑(regs s)) → D.L p.1
abbrev QuadAt (D : Setup) (s : State D) := (p : ↑(regs s)) → Option (D.L p.1)

abbrev makeReg (D : Setup) (s : State D) (w : RegAt D s) : RegBasis D :=
  ⟨(s, fun p => if hp : p ∈ regs s then w ⟨p, hp⟩ else D.line (pos s) p), by
    intro p hp
    simp [regs, hp]⟩

abbrev makeQuad (D : Setup) (s : State D) (f : QuadAt D s) : Quad D :=
  ⟨(s, fun p => if hp : p ∈ regs s then f ⟨p, hp⟩ else none), by
    intro p hp
    simp [regs, hp]⟩

def regEquiv (D : Setup) : (Σ s : State D, RegAt D s) ≃ RegBasis D where
  toFun x := makeReg D x.1 x.2
  invFun x := ⟨x.1.1, fun p => x.1.2 p.1⟩
  left_inv := by
    rintro ⟨s,w⟩
    simp only [makeReg]
    congr
    funext p
    simp [p.2]
  right_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext p
      dsimp [makeReg]
      split_ifs with hp
      · rfl
      · exact (x.2 p (by simpa [regs] using hp)).symm

def quadEquiv (D : Setup) : (Σ s : State D, QuadAt D s) ≃ Quad D where
  toFun x := makeQuad D x.1 x.2
  invFun x := ⟨x.1.1, fun p => x.1.2 p.1⟩
  left_inv := by
    rintro ⟨s,f⟩
    simp only [makeQuad]
    congr
    funext p
    simp [p.2]
  right_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext p
      dsimp [makeQuad]
      split_ifs with hp
      · rfl
      · exact (x.2 p (by simpa [regs] using hp)).symm

theorem sum_reg (D : Setup) (F : RegBasis D → ℂ) :
    ∑ x, F x = ∑ s : State D, ∑ w : RegAt D s, F (makeReg D s w) := by
  rw [← (regEquiv D).sum_comp F, Fintype.sum_sigma]
  rfl

theorem sum_quad (D : Setup) (F : Quad D → ℂ) :
    ∑ q, F q = ∑ s : State D, ∑ f : QuadAt D s, F (makeQuad D s f) := by
  rw [← (quadEquiv D).sum_comp F, Fintype.sum_sigma]
  rfl

theorem iota_at (D : Setup) (x : RegBasis D) (s : State D) (f : QuadAt D s) :
    iota D x (makeQuad D s f) =
    if x.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (x.1.2 p.1) (f p) else 0 := by
  classical
  unfold iota
  dsimp only [makeQuad]
  split_ifs with h
  · subst s
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p _
    simp [frame, p.2]
  · simp [h]

theorem iota_reg_at (D : Setup) (s : State D) (w : RegAt D s) (q : Quad D) :
    iota D (makeReg D s w) q =
    if s = q.1.1 then ∏ p : ↑(regs s), frame D p.1 (w p) (q.1.2 p.1) else 0 := by
  classical
  unfold iota
  dsimp only [makeReg]
  split_ifs with h
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p _
    simp [frame, p.2]
  · simp [h]

@[simp] theorem star_iota (D : Setup) (x : RegBasis D) (q : Quad D) :
    star (iota D x q) = iota D x q := by
  classical
  unfold iota
  split_ifs <;> simp only [star_prod, star_zero]
  apply Finset.prod_congr rfl
  intro p _
  change star (frame D p (x.1.2 p) (q.1.2 p)) = _
  rw [star_frame]
  rfl

theorem exc_subset (D : Setup) (q : Quad D) : exc q ⊆ regs q.1.1 := by
  intro p hp
  simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [regs, Finset.mem_compl]
  intro hg
  rw [q.2 p hg] at hp
  contradiction

theorem PiB_selfadjoint (D : Setup) (B : ℕ) : (PiB D B)ᴴ = PiB D B := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, PiB]
  by_cases h : x.1.1 = y.1.1
  · have hh : regs x.1.1 = regs y.1.1 := congrArg regs h
    simp only [h, ite_true, star_sum, secEnt, star_mul, star_prod, Qvac_star, Pvac_star]
    apply Finset.sum_congr rfl
    intro E _
    rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro p _
      exact Qvac_symm D p _ _
  · simp [h, Ne.symm h]

end Reg
end


-- 原模块 RegNormTools
section
set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem normSq_nonneg {α : Type} [Fintype α] (x : α → ℂ) : 0 ≤ normSq x := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)

theorem normSq_re_dot {α : Type} [Fintype α] (x : α → ℂ) :
    normSq x = (star x ⬝ᵥ x).re := by
  simp only [normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]
  <;> ring

theorem adjoint_dot {α β : Type} [Fintype α] [Fintype β]
    (T : Matrix α β ℂ) (x : α → ℂ) (y : β → ℂ) :
    star (Tᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (T *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

theorem coisometry_adjoint_norm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α β ℂ) (hT : T * Tᴴ = 1) (x : α → ℂ) :
    normSq (Tᴴ *ᵥ x) = normSq x := by
  rw [normSq_re_dot, adjoint_dot, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec,
    ← normSq_re_dot]

theorem coisometry_contract {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α β ℂ) (hT : T * Tᴴ = 1) (y : β → ℂ) :
    normSq (T *ᵥ y) ≤ normSq y := by
  have hpos := normSq_nonneg (y - Tᴴ *ᵥ (T *ᵥ y))
  have hp : normSq (y - Tᴴ *ᵥ (T *ᵥ y)) = normSq y - normSq (T *ᵥ y) := by
    rw [normSq_re_dot, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have ha := adjoint_dot T (T *ᵥ y) y
    have hb : star y ⬝ᵥ (Tᴴ *ᵥ (T *ᵥ y)) = star (T *ᵥ y) ⬝ᵥ (T *ᵥ y) := by
      rw [star_dotProduct, ha]
      exact (star_dotProduct _ _).symm
    rw [ha, hb, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      ← normSq_re_dot, ← normSq_re_dot, ← normSq_re_dot,
      coisometry_adjoint_norm T hT]
    ring
  rw [hp] at hpos
  linarith

theorem normSq_subtype_le {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (x : α → ℂ) : normSq (fun i : {i // P i} => x i.1) ≤ normSq x := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype P (fun i => ‖x i‖ ^ 2)
  have hn : 0 ≤ ∑ i : {i // ¬ P i}, ‖x i.1‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  unfold normSq
  dsimp only
  linarith

theorem normSq_extend {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (x : {i // P i} → ℂ) :
    normSq (fun i => if hi : P i then x ⟨i,hi⟩ else 0) = normSq x := by
  classical
  let y : α → ℂ := fun i => if hi : P i then x ⟨i,hi⟩ else 0
  have h := Fintype.sum_subtype_add_sum_subtype P (fun i => ‖y i‖ ^ 2)
  have hy1 (i : {i // P i}) : y i.1 = x i := by dsimp [y]; rw [dif_pos i.2]
  have hy2 (i : {i // ¬ P i}) : y i.1 = 0 := by dsimp [y]; rw [dif_neg i.2]
  simp_rw [hy1, hy2] at h
  simpa [normSq, y] using h.symm

end Reg
end


-- 原模块 RegCompression
section
set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

noncomputable def inclusion {α : Type} [DecidableEq α] (P : α → Prop) :
    Matrix α {i // P i} ℂ := fun i a => kd i a.1

theorem inclusion_mulVec {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (x : {i // P i} → ℂ) (i : α) :
    (inclusion P *ᵥ x) i = if hi : P i then x ⟨i,hi⟩ else 0 := by
  classical
  unfold Matrix.mulVec dotProduct
  by_cases hi : P i
  · rw [dif_pos hi]
    rw [Finset.sum_eq_single (⟨i,hi⟩ : {i // P i})]
    · simp [inclusion, kd]
    · intro b _ hb
      have hn : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [inclusion, kd, hn]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro b _
    have hn : i ≠ b.1 := fun h => hi (h ▸ b.2)
    simp [inclusion, kd, hn]

theorem inclusion_adjoint_mulVec {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (y : α → ℂ) :
    (inclusion P)ᴴ *ᵥ y = fun a : {i // P i} => y a.1 := by
  classical
  funext a
  simp [Matrix.mulVec, dotProduct, inclusion, kd, Matrix.conjTranspose_apply]

theorem inclusion_range {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    inclusion P * (inclusion P)ᴴ = diagonal (fun i => if P i then (1 : ℂ) else 0) := by
  classical
  ext i j
  change (inclusion P *ᵥ (fun a => star (inclusion P j a))) i = _
  rw [inclusion_mulVec]
  by_cases hi : P i <;> by_cases hij : i = j <;>
    simp [hi, hij, Ne.symm, inclusion, kd, Matrix.diagonal_apply]

theorem inclusion_restrict {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (M : Matrix α α ℂ) :
    (inclusion P)ᴴ * M * inclusion P = M.submatrix Subtype.val Subtype.val := by
  classical
  ext a b
  simp [Matrix.mul_apply, inclusion, kd, Matrix.conjTranspose_apply, Matrix.submatrix_apply]

theorem inclusion_norm {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (x : {i // P i} → ℂ) :
    normSq (inclusion P *ᵥ x) = normSq x := by
  have h : inclusion P *ᵥ x = fun i => if hi : P i then x ⟨i,hi⟩ else 0 :=
    funext (inclusion_mulVec P x)
  rw [h, normSq_extend]

theorem compression_bound {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Matrix α β ℂ) (hT : T * Tᴴ = 1)
    (P : β → Prop) [DecidablePred P] (M : Matrix {i // P i} {i // P i} ℂ)
    (c : ℝ) (hM : IsBound M c) :
    IsBound ((T * inclusion P) * M * (T * inclusion P)ᴴ) c := by
  classical
  refine ⟨hM.1, fun x => ?_⟩
  let U := T * inclusion P
  have hu (y : {i // P i} → ℂ) : normSq (U *ᵥ y) ≤ normSq y := by
    dsimp [U]
    rw [← Matrix.mulVec_mulVec]
    exact (coisometry_contract T hT _).trans_eq (inclusion_norm P y)
  have hua (x : α → ℂ) : normSq (Uᴴ *ᵥ x) ≤ normSq x := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, inclusion_adjoint_mulVec]
    exact (normSq_subtype_le P _).trans_eq (coisometry_adjoint_norm T hT x)
  change normSq ((U * M * Uᴴ) *ᵥ x) ≤ _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (hu _).trans ((hM.2 _).trans (mul_le_mul_of_nonneg_left (hua x) (sq_nonneg c)))

end Reg
end


-- 原模块 RegLiftNormProof
section
namespace Reg
open Matrix

theorem FB_selfadjoint (D : Setup) (B : ℕ) : (FB D B)ᴴ = FB D B := by
  classical
  ext q q'
  by_cases h : q = q'
  · subst q'
    simp only [FB, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [FB, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]

theorem liftnorm_main (hLift : Lift) (hGrade : LiftGrading) : LiftNorm := by
  classical
  intro D AAA St I B c hM
  let T := iota D
  let M := MSI D AAA St I
  let P : Quad D → Prop := fun q => (exc q).card ≤ B
  let J := inclusion P
  have hco : T * Tᴴ = 1 := (hLift D AAA).2
  have hA : ASI D AAA St I = T * M * Tᴴ := (hLift D AAA).1 St I
  have hg : PiB D B * T = T * FB D B := hGrade D B
  have hga : Tᴴ * PiB D B = FB D B * Tᴴ := by
    have h := congrArg Matrix.conjTranspose hg
    simpa only [Matrix.conjTranspose_mul, PiB_selfadjoint, FB_selfadjoint] using h
  have hj : J * Jᴴ = FB D B := inclusion_range P
  have hm : Jᴴ * M * J = MB D AAA St I B := inclusion_restrict P M
  have heq : PiB D B * ASI D AAA St I * PiB D B =
      (T * J) * MB D AAA St I B * (T * J)ᴴ := by
    rw [hA]
    calc
      _ = (PiB D B * T) * M * (Tᴴ * PiB D B) := by simp only [Matrix.mul_assoc]
      _ = (T * FB D B) * M * (FB D B * Tᴴ) := by rw [hg, hga]
      _ = (T * J) * (Jᴴ * M * J) * (T * J)ᴴ := by
        rw [← hj, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm]
  rw [heq]
  exact compression_bound T hco P (MB D AAA St I B) c hM

end Reg
end


-- 原模块 RegFullQuad
section
set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

abbrev QSite (D : Setup) (s : State D) (p : D.S) :=
  {l : Option (D.L p) // p ∈ grp s → l = none}
abbrev FullQuadAt (D : Setup) (s : State D) := (p : D.S) → QSite D s p

abbrev fullQuad (D : Setup) (s : State D) (f : FullQuadAt D s) : Quad D :=
  ⟨(s, fun p => (f p).1), fun p hp => (f p).2 hp⟩

def fullQuadEquiv (D : Setup) : (Σ s : State D, FullQuadAt D s) ≃ Quad D where
  toFun x := fullQuad D x.1 x.2
  invFun q := ⟨q.1.1, fun p => ⟨q.1.2 p, fun hp => q.2 p hp⟩⟩
  left_inv := by rintro ⟨s,f⟩; rfl
  right_inv := by intro q; rfl

theorem sum_fullQuad (D : Setup) (F : Quad D → ℂ) :
    ∑ q, F q = ∑ s : State D, ∑ f : FullQuadAt D s, F (fullQuad D s f) := by
  rw [← (fullQuadEquiv D).sum_comp F, Fintype.sum_sigma]
  rfl

theorem sum_QSite (D : Setup) (s : State D) (p : D.S) (F : Option (D.L p) → ℂ) :
    (∑ f : QSite D s p, F f.1) = if p ∈ grp s then F none else ∑ l, F l := by
  classical
  by_cases hp : p ∈ grp s
  · rw [ite_eq_left hp]
    let f0 : QSite D s p := ⟨none, fun _ => rfl⟩
    rw [Finset.sum_eq_single f0]
    · intro f _ hf
      exact (hf (Subtype.ext (f.2 hp))).elim
    · simp
  · rw [ite_eq_right hp]
    let e : QSite D s p ≃ Option (D.L p) :=
      { toFun := Subtype.val
        invFun := fun l => ⟨l, fun h => (hp h).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.sum_comp F

noncomputable def localLift (D : Setup) (s : State D) (ω : Omega D)
    (p : D.S) (f : Option (D.L p)) : ℂ :=
  if p ∈ grp s then 1 else frame D p (ω p) f

theorem full_iota (D : Setup) (x : RegBasis D) (s : State D) (f : FullQuadAt D s) :
    iota D x (fullQuad D s f) =
      if x.1.1 = s then ∏ p, localLift D s x.1.2 p (f p).1 else 0 := by
  classical
  by_cases hs : x.1.1 = s
  · subst s
    simp only [iota, fullQuad, ite_true, localLift]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul]
    have he : Finset.univ.filter (fun p : D.S => p ∉ grp x.1.1) = regs x.1.1 := by
      ext p; simp [regs]
    rw [he]
    rfl
  · simp [iota, hs]

noncomputable def localMSI (D : Setup) (s t : State D) (St I : Finset (Fin D.K))
    (p : D.S) (f g : Option (D.L p)) : ℂ :=
  if p ∈ grp s then
    if p ∈ grp t then 1 else
      if D.band p ∈ I then (if g = some (D.line (pos s) p) then 1 else 0)
      else (if g = none then ov D p else 0)
  else if p ∈ grp t then
    if D.band p ∈ St then (if f = some (D.line (pos t) p) then 1 else 0)
      else (if f = none then ov D p else 0)
  else if f = g then 1 else 0

theorem prod_three {α : Type} [Fintype α] [DecidableEq α]
    (G H : Finset α) (a b c : α → ℂ) :
    (∏ p, if p ∈ G then (if p ∈ H then 1 else b p) else (if p ∈ H then c p else a p)) =
      (∏ p ∈ (G ∪ H)ᶜ, a p) * (∏ p ∈ G \ H, b p) * (∏ p ∈ H \ G, c p) := by
  classical
  rw [Finset.prod_ite (s := Finset.univ) (p := fun p => p ∈ G)]
  rw [Finset.prod_ite (s := Finset.univ.filter (fun p => p ∈ G)) (p := fun p => p ∈ H)]
  rw [Finset.prod_ite (s := Finset.univ.filter (fun p => p ∉ G)) (p := fun p => p ∈ H)]
  simp only [Finset.prod_const_one, one_mul]
  have h1 : (Finset.univ.filter (fun p => p ∈ G)).filter (fun p => p ∉ H) = G \ H := by
    ext p; simp
  have h2 : (Finset.univ.filter (fun p => p ∉ G)).filter (fun p => p ∈ H) = H \ G := by
    ext p; simp [and_comm]
  have h3 : (Finset.univ.filter (fun p => p ∉ G)).filter (fun p => p ∉ H) = (G ∪ H)ᶜ := by
    ext p; simp
  rw [h1,h2,h3]
  ring

theorem full_msi (D : Setup) (AAA : Matrix (State D) (State D) ℂ)
    (s t : State D) (St I : Finset (Fin D.K))
    (f : FullQuadAt D s) (g : FullQuadAt D t) :
    MSI D AAA St I (fullQuad D s f) (fullQuad D t g) =
      AAA s t * ∏ p, localMSI D s t St I p (f p).1 (g p).1 := by
  classical
  unfold MSI localMSI
  dsimp only [fullQuad]
  rw [prod_three]
  ring

noncomputable def localASI (D : Setup) (s t : State D) (St I : Finset (Fin D.K))
    (ω ω' : Omega D) (p : D.S) : ℂ :=
  if p ∈ grp s then
    if p ∈ grp t then 1 else
      if D.band p ∈ I then Qvac D p (D.line (pos s) p) (ω' p) else ov D p * ov D p
  else if p ∈ grp t then
    if D.band p ∈ St then Qvac D p (ω p) (D.line (pos t) p) else ov D p * ov D p
  else kd (ω p) (ω' p)

theorem local_lift_sum (D : Setup) (s t : State D) (St I : Finset (Fin D.K))
    (ω ω' : Omega D) (p : D.S) :
    (∑ f : QSite D s p, ∑ g : QSite D t p,
      localLift D s ω p f.1 * localMSI D s t St I p f.1 g.1 * localLift D t ω' p g.1) =
      localASI D s t St I ω ω' p := by
  classical
  let F : Option (D.L p) → Option (D.L p) → ℂ := fun f g =>
    localLift D s ω p f * localMSI D s t St I p f g * localLift D t ω' p g
  change (∑ f : QSite D s p, ∑ g : QSite D t p, F f.1 g.1) = _
  have hg (f : Option (D.L p)) := sum_QSite D t p (F f)
  simp_rw [hg]
  rw [sum_QSite D s p (fun f => if p ∈ grp t then F f none else ∑ g, F f g)]
  dsimp only [F]
  by_cases hs : p ∈ grp s <;> by_cases ht : p ∈ grp t
  · simp [localLift, localMSI, localASI, hs, ht]
  · by_cases hi : D.band p ∈ I <;>
      simp [localLift, localMSI, localASI, hs, ht, hi, Fintype.sum_option, Qvac_symm]
  · by_cases hst : D.band p ∈ St <;>
      simp [localLift, localMSI, localASI, hs, ht, hst, Fintype.sum_option]
  · simp only [localLift, localMSI, localASI, hs, ht, ite_false]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_eq]
    simpa only [star_frame] using frame_complete D p (ω p) (ω' p)

end Reg
end


-- 原模块 RegCoisometry
section
set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem reg_ext_free (D : Setup) (x y : RegBasis D) (hs : x.1.1 = y.1.1)
    (hw : ∀ p ∈ regs x.1.1, x.1.2 p = y.1.2 p) : x = y := by
  apply Subtype.ext
  apply Prod.ext hs
  funext p
  by_cases hp : p ∈ regs x.1.1
  · exact hw p hp
  · have hx := x.2 p (by simpa [regs] using hp)
    have hy := y.2 p (by simpa [regs, ← hs] using hp)
    rw [hx, hy, hs]

theorem iota_coisometry (D : Setup) : iota D * (iota D)ᴴ = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply, sum_quad]
  simp only [Matrix.conjTranspose_apply]
  simp only [star_iota]
  simp only [iota_at]
  by_cases hs : x.1.1 = y.1.1
  · have hr :
        (∑ s : State D, ∑ f : QuadAt D s,
          (if x.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (x.1.2 p.1) (f p) else 0) *
          (if y.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (y.1.2 p.1) (f p) else 0)) =
        ∑ f : QuadAt D x.1.1,
          (∏ p : ↑(regs x.1.1), frame D p.1 (x.1.2 p.1) (f p)) *
          (∏ p : ↑(regs x.1.1), frame D p.1 (y.1.2 p.1) (f p)) := by
      simp [← hs, ite_mul, mul_ite]
    rw [hr]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (p : ↑(regs x.1.1)) (f : Option (D.L p.1)) =>
      frame D p.1 (x.1.2 p.1) f * frame D p.1 (y.1.2 p.1) f)]
    have hf (p : ↑(regs x.1.1)) :
        (∑ f : Option (D.L p.1), frame D p.1 (x.1.2 p.1) f * frame D p.1 (y.1.2 p.1) f) =
        kd (x.1.2 p.1) (y.1.2 p.1) := by
      simpa only [star_frame] using frame_complete D p.1 (x.1.2 p.1) (y.1.2 p.1)
    simp_rw [hf]
    simp only [kd, Finset.prod_ite_zero, Finset.prod_const_one, Matrix.one_apply]
    have heq : (∀ p : ↑(regs x.1.1), p ∈ Finset.univ → x.1.2 p.1 = y.1.2 p.1) ↔ x = y := by
      constructor
      · intro h
        exact reg_ext_free D x y hs (fun p hp => h ⟨p,hp⟩ (Finset.mem_univ _))
      · rintro rfl p _
        rfl
    simp only [heq]
  · have hz (s : State D) (f : QuadAt D s) :
        (if x.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (x.1.2 p.1) (f p) else 0) *
        (if y.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (y.1.2 p.1) (f p) else 0) = 0 := by
      split_ifs with hx hy
      · exact (hs (hx.trans hy.symm)).elim
      all_goals simp
    simp_rw [hz]
    have hxy : x ≠ y := fun h => hs (congrArg (fun a : RegBasis D => a.1.1) h)
    simp [Matrix.one_apply, hxy]

end Reg
end


-- 原模块 RegLiftProof
section
set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem double_tensor_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (B p)]
    (F : ∀ p, A p → B p → ℂ) :
    (∑ f : ∀ p, A p, ∑ g : ∀ p, B p, ∏ p, F p (f p) (g p)) =
    ∏ p, ∑ a, ∑ b, F p a b := by
  have h (f : ∀ p, A p) : (∑ g : ∀ p, B p, ∏ p, F p (f p) (g p)) =
      ∏ p, ∑ b, F p (f p) b := (Fintype.prod_sum (fun p b => F p (f p) b)).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun p a => ∑ b, F p a b)).symm

theorem full_asi (D : Setup) (AAA : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (x y : RegBasis D) :
    ASI D AAA St I x y = AAA x.1.1 y.1.1 *
      ∏ p, localASI D x.1.1 y.1.1 St I x.1.2 y.1.2 p := by
  classical
  unfold ASI localASI
  rw [prod_three]
  ring

theorem lift_entry (D : Setup) (AAA : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (x y : RegBasis D) :
    (iota D * MSI D AAA St I * (iota D)ᴴ) x y =
      AAA x.1.1 y.1.1 * ∏ p, localASI D x.1.1 y.1.1 St I x.1.2 y.1.2 p := by
  classical
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fullQuad]
  simp_rw [Matrix.mul_apply, Finset.mul_sum, sum_fullQuad D]
  simp only [Matrix.conjTranspose_apply]
  simp only [star_iota]
  simp only [full_iota, full_msi]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hterm (f : FullQuadAt D x.1.1) (g : FullQuadAt D y.1.1) :
      (∏ p, localLift D x.1.1 x.1.2 p (f p).1) *
        ((AAA x.1.1 y.1.1 * ∏ p, localMSI D x.1.1 y.1.1 St I p (f p).1 (g p).1) *
        (∏ p, localLift D y.1.1 y.1.2 p (g p).1)) =
      AAA x.1.1 y.1.1 * ∏ p,
        localLift D x.1.1 x.1.2 p (f p).1 *
        localMSI D x.1.1 y.1.1 St I p (f p).1 (g p).1 *
        localLift D y.1.1 y.1.2 p (g p).1 := by
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [double_tensor_sum (fun (p : D.S) (f : QSite D x.1.1 p) (g : QSite D y.1.1 p) =>
    localLift D x.1.1 x.1.2 p f.1 * localMSI D x.1.1 y.1.1 St I p f.1 g.1 *
      localLift D y.1.1 y.1.2 p g.1)]
  simp_rw [local_lift_sum]

theorem lift_main : Lift := by
  intro D AAA
  refine ⟨?_, iota_coisometry D⟩
  intro St I
  ext x y
  rw [full_asi, lift_entry]

end Reg
end


-- 原模块 RegGradingProof
section
set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem prod_partition {α : Type} [DecidableEq α] (R E : Finset α)
    (hE : E ⊆ R) (f g : α → ℂ) :
    (∏ p ∈ R, if p ∈ E then f p else g p) =
      (∏ p ∈ E, f p) * ∏ p ∈ R \ E, g p := by
  rw [← Finset.prod_sdiff hE]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    simp [hp]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_sdiff.mp hp).2]

theorem secEnt_tensor (D : Setup) (s : State D) (E : Finset D.S)
    (hE : E ⊆ regs s) (ω ω' : Omega D) :
    secEnt D s E ω ω' = ∏ p : ↑(regs s),
      if p.1 ∈ E then Qvac D p.1 (ω p.1) (ω' p.1)
      else Pvac D p.1 (ω p.1) (ω' p.1) := by
  rw [Finset.prod_coe_sort (regs s) (fun p => if p ∈ E then Qvac D p (ω p) (ω' p) else Pvac D p (ω p) (ω' p)), prod_partition _ _ hE]
  rfl

theorem sector_column (D : Setup) (s : State D) (E : Finset D.S)
    (hE : E ⊆ regs s) (ω : Omega D) (q : Quad D) (hq : q.1.1 = s) :
    (∑ w : RegAt D s, secEnt D s E ω (makeReg D s w).1.2 *
      iota D (makeReg D s w) q) =
      if E = exc q then (∏ p : ↑(regs s), frame D p.1 (ω p.1) (q.1.2 p.1)) else 0 := by
  classical
  simp only [secEnt_tensor D s E hE, iota_reg_at, hq, ite_true]
  have ht (w : RegAt D s) :
      (∏ p : ↑(regs s), if p.1 ∈ E then Qvac D p.1 (ω p.1) ((makeReg D s w).1.2 p.1)
        else Pvac D p.1 (ω p.1) ((makeReg D s w).1.2 p.1)) *
        (∏ p : ↑(regs s), frame D p.1 (w p) (q.1.2 p.1)) =
      ∏ p : ↑(regs s), (if p.1 ∈ E then Qvac D p.1 (ω p.1) (w p)
        else Pvac D p.1 (ω p.1) (w p)) * frame D p.1 (w p) (q.1.2 p.1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    simp [makeReg, p.2]
  simp_rw [ht]
  rw [← Fintype.prod_sum (fun (p : ↑(regs s)) (b : D.L p.1) =>
    (if p.1 ∈ E then Qvac D p.1 (ω p.1) b else Pvac D p.1 (ω p.1) b) *
      frame D p.1 b (q.1.2 p.1))]
  have hloc (p : ↑(regs s)) :
      (∑ b : D.L p.1, (if p.1 ∈ E then Qvac D p.1 (ω p.1) b
        else Pvac D p.1 (ω p.1) b) * frame D p.1 b (q.1.2 p.1)) =
      if (p.1 ∈ E ↔ p.1 ∈ exc q) then frame D p.1 (ω p.1) (q.1.2 p.1) else 0 := by
    have h := proj_frame D p.1 (ω p.1) (q.1.2 p.1) (decide (p.1 ∈ E))
    by_cases hp : p.1 ∈ E <;> cases hf : q.1.2 p.1 <;> simpa [hp, hf, exc] using h
  simp_rw [hloc]
  rw [Finset.prod_ite_zero]
  have heq : (∀ p : ↑(regs s), p ∈ Finset.univ → (p.1 ∈ E ↔ p.1 ∈ exc q)) ↔ E = exc q := by
    constructor
    · intro h
      apply Finset.ext
      intro p
      by_cases hp : p ∈ regs s
      · exact h ⟨p,hp⟩ (Finset.mem_univ _)
      · have hpE : p ∉ E := fun h => hp (hE h)
        have hpq : p ∉ exc q := fun h => hp (by simpa [hq] using exc_subset D q h)
        simp [hpE, hpq]
    · intro h p _
      rw [h]
  simp only [heq]

theorem grading_main : LiftGrading := by
  classical
  intro D B
  ext x q
  rw [Matrix.mul_apply, sum_reg]
  simp only [PiB, makeReg]
  -- State support first; all remaining sums are over the free register coordinates.
  have hsum :
      (∑ s : State D, ∑ w : RegAt D s,
        (if x.1.1 = s then ∑ E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B),
          secEnt D x.1.1 E x.1.2 (makeReg D s w).1.2 else 0) *
        iota D (makeReg D s w) q) =
      ∑ w : RegAt D x.1.1,
        (∑ E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B),
          secEnt D x.1.1 E x.1.2 (makeReg D x.1.1 w).1.2) *
        iota D (makeReg D x.1.1 w) q := by
    simp [ite_mul]
  change _ = (iota D * FB D B) x q
  rw [hsum]
  by_cases hq : q.1.1 = x.1.1
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have ht (E : Finset D.S) (hE : E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B)) :=
      sector_column D x.1.1 E (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) x.1.2 q hq
    rw [Finset.sum_congr rfl ht]
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_powerset]
    have he : exc q ⊆ regs x.1.1 := by simpa [hq] using exc_subset D q
    simp only [he, true_and]
    rw [FB, Matrix.mul_diagonal]
    have hi : iota D x q = ∏ p : ↑(regs x.1.1), frame D p.1 (x.1.2 p.1) (q.1.2 p.1) := by
      rw [iota, ite_eq_left hq.symm]
      exact (Finset.prod_coe_sort (regs x.1.1) (fun p => frame D p (x.1.2 p) (q.1.2 p))).symm
    rw [hi]
    split_ifs <;> simp
  · have hn : x.1.1 ≠ q.1.1 := Ne.symm hq
    simp only [iota_reg_at, hn, ite_false, mul_zero, Finset.sum_const_zero]
    rw [FB, Matrix.mul_diagonal]
    simp [iota, hn]

end Reg
end


-- 原模块 RegFacts
section
/-!
# Facts by which the paper's data satisfies the hypotheses of the T2/T3 statements (the paper).
Frozen statements only; no proofs. `[z]_p` is Mathlib's projectivization of `(ZMod p)^2`.
-/

namespace RegFacts

/-- Line 701 (with lines 644, 661): if `z, z'` are primitive and `D = ∏_{q ∈ Q} q` divides
`det(z, z')` for a finite set `Q` of primes, then `z, z'` reduce to nonzero vectors mod each `q ∈ Q`
and have the same line `[z]_q = [z']_q` in `P^1(F_q)`. -/
def LinesFact : Prop :=
  ∀ (Q : Finset ℕ), (∀ q ∈ Q, q.Prime) →
    ∀ z z' : Fin 2 → ℤ, IsCoprime (z 0) (z 1) → IsCoprime (z' 0) (z' 1) →
      (∏ q ∈ Q, (q : ℤ)) ∣ z 0 * z' 1 - z 1 * z' 0 →
      ∀ q ∈ Q, ∀ [Fact q.Prime],
        ∃ (hz : (fun i => (z i : ZMod q)) ≠ 0) (hz' : (fun i => (z' i : ZMod q)) ≠ 0),
          Projectivization.mk (ZMod q) (fun i => (z i : ZMod q)) hz =
            Projectivization.mk (ZMod q) (fun i => (z' i : ZMod q)) hz'

/-- `|P^1(F_p)| = p + 1` (line 685): the paper's `p+1` is `n_p = card (L p)`. -/
def CardFact : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Nat.card (Projectivization (ZMod p) (Fin 2 → ZMod p)) = p + 1

/-- Line 640: with `V = ∑_{p ∈ P} 1/p` over a finite set of primes, `V ≥ 0` and
`∑_{p ∈ P} ν(p) ≤ 1` for `ν(p) = (V (p+1))^{-1}`. -/
def NuFact : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
    0 ≤ ∑ p ∈ P, (1 / (p : ℝ)) ∧
    ∑ p ∈ P, ((∑ q ∈ P, (1 / (q : ℝ))) * ((p : ℝ) + 1))⁻¹ ≤ 1

/-- Line 640: the bands `P_i = {p : e^{w_i} < p ≤ e^{c w_i}}` are pairwise disjoint when `c ≥ 1`,
`w_i > 0` and `w_{i+1} > c w_i`. -/
def BandsFact : Prop :=
  ∀ (K : ℕ) (c : ℝ) (w : Fin K → ℝ), 1 ≤ c → (∀ i, 0 < w i) →
    (∀ i j : Fin K, i.val + 1 = j.val → c * w i < w j) →
    ∀ i j : Fin K, i ≠ j → ∀ x : ℝ,
      ¬ ((Real.exp (w i) < x ∧ x ≤ Real.exp (c * w i)) ∧ (Real.exp (w j) < x ∧ x ≤ Real.exp (c * w j)))

end RegFacts
end


-- 原模块 RegLines250
section
namespace RegFacts

lemma primitive_mod_nonzero250 (q : ℕ) [Fact q.Prime] (z : Fin 2 → ℤ)
    (hz : IsCoprime (z 0) (z 1)) : (fun i => (z i : ZMod q)) ≠ 0 := by
  intro hv
  have h0 : (z 0 : ZMod q) = 0 := congrFun hv 0
  have h1 : (z 1 : ZMod q) = 0 := congrFun hv 1
  obtain ⟨a, b, hab⟩ := hz.map (Int.castRingHom (ZMod q))
  change a * (z 0 : ZMod q) + b * (z 1 : ZMod q) = 1 at hab
  simpa [h0, h1] using hab

theorem lines250 : LinesFact := by
  intro Q _ z z' hz hz' hd q hq hprime
  have hv := primitive_mod_nonzero250 q z hz
  have hv' := primitive_mod_nonzero250 q z' hz'
  refine ⟨hv, hv', ?_⟩
  have hqd : (q : ℤ) ∣ z 0 * z' 1 - z 1 * z' 0 :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x : ℕ => (x : ℤ)) hq) hd
  have hdet : (z 0 : ZMod q) * (z' 1 : ZMod q) -
      (z 1 : ZMod q) * (z' 0 : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
    simpa only [Int.cast_sub, Int.cast_mul] using this
  obtain ⟨a, b, hab⟩ := hz'.map (Int.castRingHom (ZMod q))
  change a * (z' 0 : ZMod q) + b * (z' 1 : ZMod q) = 1 at hab
  apply (Projectivization.mk_eq_mk_iff' (ZMod q) _ _ hv hv').mpr
  refine ⟨a * (z 0 : ZMod q) + b * (z 1 : ZMod q), ?_⟩
  ext i
  fin_cases i
  · change (a * (z 0 : ZMod q) + b * (z 1 : ZMod q)) * (z' 0 : ZMod q) = (z 0 : ZMod q)
    linear_combination (z 0 : ZMod q) * hab - b * hdet
  · change (a * (z 0 : ZMod q) + b * (z 1 : ZMod q)) * (z' 1 : ZMod q) = (z 1 : ZMod q)
    linear_combination (z 1 : ZMod q) * hab + a * hdet


end RegFacts
end


-- 原模块 RegCard250
section
namespace RegFacts

theorem card250 : CardFact := by
  intro p hp
  simpa using Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p)
    (by simp)


end RegFacts
end


-- 原模块 RegNu250
section
namespace RegFacts

theorem nu250 : NuFact := by
  intro P hP
  have hnonneg : 0 ≤ ∑ p ∈ P, (1 / (p : ℝ)) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  refine ⟨hnonneg, ?_⟩
  by_cases he : P = ∅
  · simp [he]
  have hpos : 0 < ∑ p ∈ P, (1 / (p : ℝ)) := by
    apply Finset.sum_pos
    · intro p hp
      exact one_div_pos.mpr (by exact_mod_cast (hP p hp).pos)
    · exact Finset.nonempty_iff_ne_empty.mpr he
  calc
    ∑ p ∈ P, ((∑ q ∈ P, (1 / (q : ℝ))) * ((p : ℝ) + 1))⁻¹
        = (∑ p ∈ P, (1 / ((p : ℝ) + 1))) / (∑ q ∈ P, (1 / (q : ℝ))) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro p _
          simp only [mul_inv_rev, one_div, div_eq_mul_inv, one_mul]
    _ ≤ (∑ p ∈ P, (1 / (p : ℝ))) / (∑ q ∈ P, (1 / (q : ℝ))) := by
      apply div_le_div_of_nonneg_right _ hnonneg
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le
      · exact_mod_cast (hP p hp).pos
      · linarith
    _ = 1 := div_self (ne_of_gt hpos)


end RegFacts
end


-- 原模块 RegBands250
section
namespace RegFacts

theorem bands250 : BandsFact := by
  intro K c w hc hw hs
  have hscale (i : Fin K) : w i ≤ c * w i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (le_of_lt (hw i))
  have hm : StrictMono w := by
    cases K with
    | zero => exact fun i => Fin.elim0 i
    | succ N =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact lt_of_le_of_lt (hscale i.castSucc) (hs i.castSucc i.succ rfl)
  have hsep (i j : Fin K) (hij : i < j) : c * w i < w j := by
    let k : Fin K := ⟨i.val + 1, by have := j.isLt; change i.val < j.val at hij; omega⟩
    have hik : i.val + 1 = k.val := rfl
    have hkj : k ≤ j := by change i.val + 1 ≤ j.val; change i.val < j.val at hij; omega
    exact lt_of_lt_of_le (hs i k hik) (hm.monotone hkj)
  intro i j hij x hx
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have he := Real.exp_lt_exp.mpr (hsep i j hlt)
    exact (not_lt_of_ge hx.1.2) (lt_trans he hx.2.1)
  · have he := Real.exp_lt_exp.mpr (hsep j i hgt)
    exact (not_lt_of_ge hx.2.2) (lt_trans he hx.1.1)


end RegFacts
end


-- 原模块 AuditT23
section
/-!
Outside audit of T2 and T3 of Core (the paper head 306c6a03, lines 638-731).

Part 1 composes the whole chain outside the gate from the module's proof terms.
Part 2 puts the paper's own data into the module's abstract `Setup`:
* the bands of line 640, `P_i = {p prime : e^{w_i} < p ≤ e^{c w_i}}`;
* the lines `[z]_p ∈ P^1(F_p)` of line 667, Mathlib's projectivization of `(ZMod p)^2`;
* primitive positions with `e_1` (line 650);
* `V_i = ∑_{p ∈ P_i} 1/p` (line 640).

It then derives the T3 bound for every matrix `AAA` with the support that (eq:A), (eq:kernel) and
line 661 give the paper's matrix: zero off joined pairs, and zero unless
`D = ∏_{q ∈ G ∩ G'} q` divides `det(z, z')`. Every hypothesis of `Reg.Root` is discharged from these
facts. None is assumed.
-/

open Matrix

namespace AuditT23
open Reg

/-! ## 1. The chain, composed outside the gate -/

theorem vacuumIdentity : VacuumIdentity := Reg.Vacuum.identity
theorem vacuumNorm : VacuumNorm := Reg.Norm249.vacuumNorm
theorem split : Split := Reg.split_proof
theorem raise : Raise := Reg.raise_proof
theorem lift : Lift := Reg.lift_main
theorem liftGrading : LiftGrading := Reg.grading_main
theorem submult : Submult := Reg.submult_proof split raise
theorem liftNorm : LiftNorm := Reg.liftnorm_main lift liftGrading
theorem root : Root := Reg.root_of vacuumIdentity vacuumNorm submult liftNorm

theorem facts : RegFacts.LinesFact ∧ RegFacts.CardFact ∧ RegFacts.NuFact ∧ RegFacts.BandsFact :=
  ⟨RegFacts.lines250, RegFacts.card250, RegFacts.nu250, RegFacts.bands250⟩

/-! ## 2. The paper's data inside `Setup` -/

/-- A band of line 640: the primes `p` with `e^w < p ≤ e^{c w}`. -/
noncomputable def bandSet (c w : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (c * w)) + 1)).filter
    (fun p => p.Prime ∧ Real.exp w < p ∧ (p : ℝ) ≤ Real.exp (c * w))

lemma mem_bandSet {c w : ℝ} {p : ℕ} :
    p ∈ bandSet c w ↔ p.Prime ∧ Real.exp w < p ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  simp only [bandSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2), h⟩⟩

/-- The parameters of line 640 and the positions of line 650 that the register argument uses. The
paper has `c ≥ 2` and `w_1 ≥ log f ≥ log L > 0`, so the two inequalities below are weaker. -/
structure Params where
  K : ℕ
  J : ℕ
  c : ℝ
  w : Fin K → ℝ
  hc : 1 ≤ c
  hw : ∀ i, 0 < w i
  hstep : ∀ i j : Fin K, i.val + 1 = j.val → c * w i < w j
  Zz : Finset (Fin 2 → ℤ)
  prim : ∀ z ∈ Zz, IsCoprime (z 0) (z 1)
  e1 : (![1, 0] : Fin 2 → ℤ) ∈ Zz

variable (P : Params)

/-- The band primes `⋃_i P_i`. -/
noncomputable def U : Finset ℕ := Finset.univ.biUnion (fun i => bandSet P.c (P.w i))

/-- The sites: the band primes. -/
abbrev Sites : Type := {p : ℕ // p ∈ U P}

lemma site_mem (p : Sites P) : ∃ i, p.1 ∈ bandSet P.c (P.w i) := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp p.2
  exact ⟨i, hi⟩

lemma site_prime (p : Sites P) : p.1.Prime := (mem_bandSet.mp (site_mem P p).choose_spec).1

instance (p : Sites P) : Fact p.1.Prime := ⟨site_prime P p⟩

/-- The band of a site. -/
noncomputable def bandOf (p : Sites P) : Fin P.K := (site_mem P p).choose

lemma bands_disjoint {i j : Fin P.K} {x : ℕ} (hi : x ∈ bandSet P.c (P.w i))
    (hj : x ∈ bandSet P.c (P.w j)) : i = j := by
  by_contra hne
  have hi' := mem_bandSet.mp hi
  have hj' := mem_bandSet.mp hj
  exact RegFacts.bands250 P.K P.c P.w P.hc P.hw P.hstep i j hne x
    ⟨⟨hi'.2.1, hi'.2.2⟩, ⟨hj'.2.1, hj'.2.2⟩⟩

lemma bandOf_eq_iff (p : Sites P) (i : Fin P.K) :
    bandOf P p = i ↔ p.1 ∈ bandSet P.c (P.w i) := by
  constructor
  · rintro rfl
    exact (site_mem P p).choose_spec
  · intro h
    exact bands_disjoint P (site_mem P p).choose_spec h

/-- The lines at `p`: `P^1(F_p)` (line 667). -/
abbrev Line (p : Sites P) : Type := Projectivization (ZMod p.1) (Fin 2 → ZMod p.1)

/-- `[z]_p` for a primitive `z` (line 667). -/
noncomputable def lineOf (z : {z // z ∈ P.Zz}) (p : Sites P) : Line P p :=
  Projectivization.mk (ZMod p.1) (fun i => ((z.1 i : ℤ) : ZMod p.1))
    (RegFacts.primitive_mod_nonzero250 p.1 z.1 (P.prim z.1 z.2))

/-- `V_i = ∑_{p ∈ P_i} 1/p` (line 640). -/
noncomputable def Vband (i : Fin P.K) : ℝ := ∑ p ∈ bandSet P.c (P.w i), (1 / (p : ℝ))

/-- The paper's data as a `Setup`. -/
noncomputable def paperSetup : Setup where
  K := P.K
  J := P.J
  S := Sites P
  band := bandOf P
  L := Line P
  fL := fun _ => Fintype.ofFinite _
  dL := fun _ => Classical.decEq _
  neL := fun p => ⟨lineOf P ⟨![1, 0], P.e1⟩ p⟩
  Pos := {z // z ∈ P.Zz}
  root := ⟨![1, 0], P.e1⟩
  line := lineOf P
  V := Vband P

/-- `det(z, z')` (line 644). -/
def det (z z' : Fin 2 → ℤ) : ℤ := z 0 * z' 1 - z 1 * z' 0

/-- Where the paper's `AAA` can be nonzero, read off (eq:A) (line 663-665), (eq:kernel) (line 644-646)
and line 661: on joined states only, and only if `D = ∏_{q ∈ G ∩ G'} q` divides `det(z, z')`. -/
def PaperSupport (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ) : Prop :=
  ∀ s t, AAA s t ≠ 0 →
    Joined (paperSetup P) s t ∧
      (∏ q ∈ grp s ∩ grp t, (((q : Sites P)).1 : ℤ)) ∣ det (pos s).1 (pos t).1

/-- The support condition does not force `AAA = 0`: joined states at one position always pass. -/
lemma paperSupport_same_position (s t : State (paperSetup P)) (h : pos s = pos t) :
    (∏ q ∈ grp s ∩ grp t, (((q : Sites P)).1 : ℤ)) ∣ det (pos s).1 (pos t).1 := by
  rw [h]
  have : det (pos t).1 (pos t).1 = 0 := by unfold det; ring
  rw [this]
  exact dvd_zero _

/-- `LinesAgree` for the paper's data, from `LinesFact` (line 701). -/
theorem linesAgree (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ)
    (hA : PaperSupport P AAA) : LinesAgree (paperSetup P) AAA := by
  intro s t hst p hp
  obtain ⟨-, hd⟩ := hA s t hst
  have hprime : Fact (Nat.Prime (p : Sites P).1) := ⟨site_prime P p⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (Sites P), G = grp s ∩ grp t := ⟨_, rfl⟩
  let e : Sites P ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hQ : ∀ q ∈ G.map e, q.Prime := by
    intro q hq
    obtain ⟨q', -, rfl⟩ := Finset.mem_map.mp hq
    exact site_prime P q'
  have hd' : (∏ q ∈ G.map e, (q : ℤ)) ∣
      (pos s).1 0 * (pos t).1 1 - (pos s).1 1 * (pos t).1 0 := by
    rw [Finset.prod_map]
    subst hG
    exact hd
  have hpQ : (p : Sites P).1 ∈ G.map e := by
    subst hG
    exact Finset.mem_map_of_mem e hp
  obtain ⟨_hz, _hz', hline⟩ := @RegFacts.lines250 (G.map e) hQ (pos s).1 (pos t).1
    (P.prim _ (pos s).2) (P.prim _ (pos t).2) hd' (p : Sites P).1 hpQ hprime
  exact hline

/-- `n_p = p + 1`, from `CardFact` (line 685). -/
lemma n_eq (p : Sites P) : n (paperSetup P) p = p.1 + 1 :=
  (@Nat.card_eq_fintype_card _ ((paperSetup P).fL p)).symm.trans (RegFacts.card250 p.1)

/-- `V_i ≥ 0`, from `NuFact` (line 640). -/
theorem vNonneg : ∀ i, 0 ≤ (paperSetup P).V i := fun i =>
  (RegFacts.nu250 (bandSet P.c (P.w i)) (fun _ h => (mem_bandSet.mp h).1)).1

lemma filter_map_val (i : Fin P.K) :
    ((Finset.univ.filter (fun p : Sites P => bandOf P p = i)).map
      ⟨Subtype.val, Subtype.val_injective⟩) = bandSet P.c (P.w i) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (bandOf_eq_iff P p i).mp hp
  · intro hx
    have hU : x ∈ U P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact ⟨⟨x, hU⟩, (bandOf_eq_iff P ⟨x, hU⟩ i).mpr hx, rfl⟩

/-- `∑_{p ∈ P_i} ν_i(p) ≤ 1`, from `NuFact` and `CardFact` (line 640). -/
theorem nuSum' (i : Fin P.K) : ∑ p ∈ Finset.univ.filter (fun p : Sites P => bandOf P p = i),
    nu (paperSetup P) p ≤ 1 := by
  have hfact := (RegFacts.nu250 (bandSet P.c (P.w i)) (fun _ h => (mem_bandSet.mp h).1)).2
  have hcongr : ∀ p ∈ Finset.univ.filter (fun p : Sites P => bandOf P p = i),
      nu (paperSetup P) p = (Vband P i * ((p.1 : ℝ) + 1))⁻¹ := by
    intro p hp
    have hb : bandOf P p = i := (Finset.mem_filter.mp hp).2
    unfold nu
    rw [n_eq P p]
    change (Vband P (bandOf P p) * (((p.1 + 1 : ℕ)) : ℝ))⁻¹ = _
    rw [hb, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl hcongr]
  have hmap := Finset.sum_map (Finset.univ.filter (fun p : Sites P => bandOf P p = i))
    ⟨Subtype.val, Subtype.val_injective⟩ (fun x : ℕ => (Vband P i * ((x : ℝ) + 1))⁻¹)
  rw [filter_map_val P i] at hmap
  simp only [Function.Embedding.coeFn_mk] at hmap
  rw [← hmap]
  exact hfact

theorem nuSum : ∀ i, ∑ p ∈ Finset.univ.filter (fun p => (paperSetup P).band p = i),
    nu (paperSetup P) p ≤ 1 :=
  fun i => nuSum' P i

/-- The T3 bound for the paper's data: for every matrix `AAA` with the support of (eq:A), and every
family of bounds `c_{St,I}` of `M_B^{St,I}` with `B = K R`, `|M_R| ≤ (∑ c_{St,I})^{2R}`. -/
theorem paper_moment_bound (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ)
    (hA : PaperSupport P AAA) (R : ℕ) (c : Finset (Fin P.K) → Finset (Fin P.K) → ℝ)
    (hc : ∀ St I, IsBound (MB (paperSetup P) AAA St I (P.K * R)) (c St I)) :
    ‖moment (paperSetup P) AAA R‖ ≤ (∑ St, ∑ I, c St I) ^ (2 * R) :=
  root (paperSetup P) AAA (linesAgree P AAA hA) (fun s t h => (hA s t h).1) (vNonneg P)
    (nuSum P) R c hc

/-- T2 for the paper's data: `M_R = ⟨u, (A A^*)^R u⟩` and `‖u‖² ≤ 1`. -/
theorem paper_vacuum (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ)
    (hA : PaperSupport P AAA) (R : ℕ) :
    moment (paperSetup P) AAA R =
        star (bu (paperSetup P)) ⬝ᵥ ((bA (paperSetup P) AAA * (bA (paperSetup P) AAA)ᴴ) ^ R *ᵥ
          bu (paperSetup P)) ∧
      normSq (bu (paperSetup P)) ≤ 1 :=
  ⟨vacuumIdentity (paperSetup P) AAA (linesAgree P AAA hA) R,
    (vacuumNorm (paperSetup P) (vNonneg P) (nuSum P)).2.2.2⟩

end AuditT23
end

#print axioms AuditDirty.dirtyNorm
#print axioms AuditT23.paper_moment_bound
#print axioms AuditT23.paper_vacuum
