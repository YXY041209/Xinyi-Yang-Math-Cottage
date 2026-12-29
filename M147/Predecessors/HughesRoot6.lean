module

public import Predecessors.HughesDefs
public import Predecessors.HughesRoot1
public import Predecessors.HughesRoot2
public import Predecessors.HughesRoot3
public import Predecessors.HughesRoot4
public import Predecessors.HughesRoot5

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 RG534Region
section
/-! unit, module 3 of 4: the region of a key, written as four conditions
`mm * r ≤ G(s,t)` (one per inequality of `InW`), and the count of ambiguous cubes
per column. -/

namespace RG534

open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

/-- Key membership gives primitivity and `|z₂| ≤ T`. -/
theorem key_facts {X : Data} {ν : ℤ} {T : ℝ} {p : Key X} (hp : p ∈ keys X ν T) :
    Primitive p.1 ∧ |((p.1.2 : ℤ) : ℝ)| ≤ T := by
  classical
  unfold keys at hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hp1, _⟩ := hp
  rw [Finset.mem_product, Finset.mem_filter] at hp1
  obtain ⟨⟨hbox, hcnu⟩, _⟩ := hp1
  refine ⟨hcnu.1, ?_⟩
  unfold boxT at hbox
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hbox
  obtain ⟨_, h1, h2⟩ := hbox
  have hf : ((⌊T⌋ : ℤ) : ℝ) ≤ T := Int.floor_le T
  rw [abs_le]
  constructor
  · have : ((-⌊T⌋ : ℤ) : ℝ) ≤ ((p.1.2 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  · have : ((p.1.2 : ℤ) : ℝ) ≤ ((⌊T⌋ : ℤ) : ℝ) := by exact_mod_cast h2
    linarith

/-- The four inequalities of `InW` at the real root `q`. -/
def P1 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  A ≤ (gEr ν A B q.1 q.2.1 q.2.2 z).1
def P2 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  (gEr ν A B q.1 q.2.1 q.2.2 z).1 ≤ 16 * A
def P3 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  B ≤ (gEr ν A B q.1 q.2.1 q.2.2 z).2
def P4 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  (gEr ν A B q.1 q.2.1 q.2.2 z).2 ≤ 2 * B

theorem mem_region_iff {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {p : Key X}
    {q : ℝ × ℝ × ℝ} :
    q ∈ region X k ν A B p ↔ q ∈ rootBox ∧
      (P1 ν A B p.1 q ∧ P2 ν A B p.1 q ∧ P3 ν A B p.1 q ∧ P4 ν A B p.1 q) ∧
      badRoot X k ν p.2.1 q.2.2 := Iff.rfl

theorem le_iff_of_eq_mul {X Y c g w : ℝ} (hc : 0 < c) (e : X - Y = c * (g - w)) :
    Y ≤ X ↔ w ≤ g := by
  constructor
  · intro h
    have h0 : 0 ≤ c * (g - w) := by rw [← e]; linarith
    have := (mul_nonneg_iff_of_pos_left hc).mp h0
    linarith
  · intro h
    have h0 : 0 ≤ c * (g - w) := mul_nonneg hc.le (by linarith)
    rw [← e] at h0
    linarith

/-- `m = ν z₂` as a real. -/
noncomputable def mz (ν : ℤ) (z : Vec) : ℝ := (ν : ℝ) * (z.2 : ℝ)

noncomputable def G1 (z : Vec) (s _t : ℝ) : ℝ := (z.1 : ℝ) - 1 / s
noncomputable def G2 (z : Vec) (s _t : ℝ) : ℝ := 16 / s - (z.1 : ℝ)
noncomputable def G3 (ν : ℤ) (A B : ℝ) (z : Vec) (s t : ℝ) : ℝ :=
  (z.1 : ℝ) - 1 / t - mz ν z / (A * B * s * t)
noncomputable def G4 (ν : ℤ) (A B : ℝ) (z : Vec) (s t : ℝ) : ℝ :=
  2 / t + mz ν z / (A * B * s * t) - (z.1 : ℝ)

theorem P1_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hs : 0 < q.1) :
    P1 ν A B z q ↔ mz ν z * q.2.2 ≤ G1 z q.1 q.2.1 := by
  unfold P1 G1 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hA hs)
  have h1 : A * q.1 * (1 / q.1) = A := by field_simp
  linear_combination h1

theorem P2_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hs : 0 < q.1) :
    P2 ν A B z q ↔ (-mz ν z) * q.2.2 ≤ G2 z q.1 q.2.1 := by
  unfold P2 G2 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hA hs)
  have h1 : A * q.1 * (16 / q.1) = 16 * A := by field_simp
  linear_combination (-1 : ℝ) * h1

theorem P3_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : 0 < q.1) (ht : 0 < q.2.1) :
    P3 ν A B z q ↔ mz ν z * q.2.2 ≤ G3 ν A B z q.1 q.2.1 := by
  unfold P3 G3 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hB ht)
  have h1 : B * q.2.1 * (1 / q.2.1) = B := by field_simp
  have h2 : B * q.2.1 * ((ν : ℝ) * (z.2 : ℝ) / (A * B * q.1 * q.2.1)) =
      (ν : ℝ) * (z.2 : ℝ) / (A * q.1) := by
    field_simp
  linear_combination h1 + h2

theorem P4_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : 0 < q.1) (ht : 0 < q.2.1) :
    P4 ν A B z q ↔ (-mz ν z) * q.2.2 ≤ G4 ν A B z q.1 q.2.1 := by
  unfold P4 G4 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hB ht)
  have h1 : B * q.2.1 * (2 / q.2.1) = 2 * B := by field_simp
  have h2 : B * q.2.1 * ((ν : ℝ) * (z.2 : ℝ) / (A * B * q.1 * q.2.1)) =
      (ν : ℝ) * (z.2 : ℝ) / (A * q.1) := by
    field_simp
  linear_combination (-1 : ℝ) * h1 - h2

/-- The quotient term of `G3`, `G4` moves by at most `9h` when `(s,t)` moves by `h`. -/
theorem abs_quot_sub_le {m A B s t s0 t0 h : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hm : |m| ≤ A * B / 2) (hs : 1 ≤ s) (hs' : s ≤ 16) (ht : 1 ≤ t)
    (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (ht0' : t0 ≤ 2)
    (hds : |s - s0| ≤ h) (hdt : |t - t0| ≤ h) :
    |m / (A * B * s * t) - m / (A * B * s0 * t0)| ≤ 9 * h := by
  have hAB : 0 < A * B := mul_pos hA hB
  have hs0' : 0 < s := by linarith
  have ht0'' : 0 < t := by linarith
  have hs00 : 0 < s0 := by linarith
  have ht00 : 0 < t0 := by linarith
  have e : m / (A * B * s * t) - m / (A * B * s0 * t0) =
      (m / (A * B)) * (1 / (s * t) - 1 / (s0 * t0)) := by
    field_simp
  rw [e, abs_mul]
  have h1 : |m / (A * B)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hAB, div_le_iff₀ hAB]
    linarith
  have h2 : |1 / (s * t) - 1 / (s0 * t0)| ≤ |s * t - s0 * t0| :=
    abs_inv_sub_le (by nlinarith) (by nlinarith)
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have h3 : |s * t - s0 * t0| ≤ 18 * h := by
    have e2 : s * t - s0 * t0 = s * (t - t0) + t0 * (s - s0) := by ring
    rw [e2]
    have k1 : |s * (t - t0)| ≤ 16 * h := by
      rw [abs_mul, abs_of_pos hs0']
      exact mul_le_mul hs' hdt (abs_nonneg _) (by norm_num)
    have k2 : |t0 * (s - s0)| ≤ 2 * h := by
      rw [abs_mul, abs_of_pos ht00]
      exact mul_le_mul ht0' hds (abs_nonneg _) (by norm_num)
    calc |s * (t - t0) + t0 * (s - s0)| ≤ |s * (t - t0)| + |t0 * (s - s0)| := abs_add_le _ _
      _ ≤ 16 * h + 2 * h := add_le_add k1 k2
      _ = 18 * h := by ring
  calc |m / (A * B)| * |1 / (s * t) - 1 / (s0 * t0)| ≤ (1 / 2) * (18 * h) :=
        mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by norm_num)
    _ = 9 * h := by ring

section lip
variable {s t s0 t0 h : ℝ}

theorem G1_lip (z : Vec) (hs : 1 ≤ s) (hs0 : 1 ≤ s0) (hds : |s - s0| ≤ h) :
    |G1 z s t - G1 z s0 t0| ≤ 16 * h := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have e : G1 z s t - G1 z s0 t0 = 1 / s0 - 1 / s := by unfold G1; ring
  rw [e]
  calc |1 / s0 - 1 / s| ≤ |s0 - s| := abs_inv_sub_le hs0 hs
    _ = |s - s0| := abs_sub_comm _ _
    _ ≤ h := hds
    _ ≤ 16 * h := by linarith

theorem G2_lip (z : Vec) (hs : 1 ≤ s) (hs0 : 1 ≤ s0) (hds : |s - s0| ≤ h) :
    |G2 z s t - G2 z s0 t0| ≤ 16 * h := by
  have e : G2 z s t - G2 z s0 t0 = 16 * (1 / s - 1 / s0) := by unfold G2; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have := abs_inv_sub_le hs hs0
  have h2 : |1 / s - 1 / s0| ≤ h := this.trans hds
  linarith

theorem G3_lip (ν : ℤ) (A B : ℝ) (z : Vec) (hA : 0 < A) (hB : 0 < B)
    (hm : |mz ν z| ≤ A * B / 2) (hs : 1 ≤ s) (hs' : s ≤ 16) (ht : 1 ≤ t)
    (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (ht0' : t0 ≤ 2)
    (hds : |s - s0| ≤ h) (hdt : |t - t0| ≤ h) :
    |G3 ν A B z s t - G3 ν A B z s0 t0| ≤ 16 * h := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have e : G3 ν A B z s t - G3 ν A B z s0 t0 =
      (1 / t0 - 1 / t) - (mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)) := by
    unfold G3; ring
  rw [e]
  have k1 : |1 / t0 - 1 / t| ≤ h := by
    calc |1 / t0 - 1 / t| ≤ |t0 - t| := abs_inv_sub_le ht0 ht
      _ = |t - t0| := abs_sub_comm _ _
      _ ≤ h := hdt
  have k2 := abs_quot_sub_le hA hB hm hs hs' ht hs0 ht0 ht0' hds hdt
  calc _ ≤ |1 / t0 - 1 / t| +
        |mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)| := abs_sub _ _
    _ ≤ h + 9 * h := add_le_add k1 k2
    _ ≤ 16 * h := by linarith

theorem G4_lip (ν : ℤ) (A B : ℝ) (z : Vec) (hA : 0 < A) (hB : 0 < B)
    (hm : |mz ν z| ≤ A * B / 2) (hs : 1 ≤ s) (hs' : s ≤ 16) (ht : 1 ≤ t)
    (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (ht0' : t0 ≤ 2)
    (hds : |s - s0| ≤ h) (hdt : |t - t0| ≤ h) :
    |G4 ν A B z s t - G4 ν A B z s0 t0| ≤ 16 * h := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have e : G4 ν A B z s t - G4 ν A B z s0 t0 =
      2 * (1 / t - 1 / t0) + (mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)) := by
    unfold G4; ring
  rw [e]
  have k1 : |2 * (1 / t - 1 / t0)| ≤ 2 * h := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := (abs_inv_sub_le ht ht0).trans hdt
    linarith
  have k2 := abs_quot_sub_le hA hB hm hs hs' ht hs0 ht0 ht0' hds hdt
  calc _ ≤ |2 * (1 / t - 1 / t0)| +
        |mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)| := abs_add_le _ _
    _ ≤ 2 * h + 9 * h := add_le_add k1 k2
    _ ≤ 16 * h := by linarith

end lip

/-- A cell on which `P` takes both truth values. -/
def ambP (P : ℝ × ℝ × ℝ → Prop) (Q : Cell) : Prop :=
  ∃ q ∈ Q.set, ∃ q' ∈ Q.set, P q ∧ ¬ P q'

open Classical in
/-- Per column, a condition `mm * r ≤ G(s,t)` with `|mm| ≥ 1` and `G` moving by at most
`16/N` across a base rectangle is ambiguous on at most 34 cubes. -/
theorem column_bound {N : ℕ} (hN : 1 ≤ N) (P : ℝ × ℝ × ℝ → Prop) (mm : ℝ) (G : ℝ → ℝ → ℝ)
    (hP : ∀ q ∈ rootBox, P q ↔ mm * q.2.2 ≤ G q.1 q.2.1) (hmm : 1 ≤ |mm|)
    (hLip : ∀ s t s0 t0 : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t → t ≤ 2 → 1 ≤ s0 → s0 ≤ 16 →
      1 ≤ t0 → t0 ≤ 2 → |s - s0| ≤ 1 / (N : ℝ) → |t - t0| ≤ 1 / (N : ℝ) →
      |G s t - G s0 t0| ≤ 16 / (N : ℝ))
    {i j : ℕ} (hi : i < 15 * N) (hj : j < N) :
    ((Finset.range N).filter (fun k => ambP P (mkCell N i j k))).card ≤ 34 := by
  classical
  have hn := npos hN
  have hi' : (i : ℝ) ≤ 15 * (N : ℝ) := by
    have : i ≤ 15 * N := hi.le
    exact_mod_cast this
  have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hi15 : (i : ℝ) / N ≤ 15 := by rw [div_le_iff₀ hn]; linarith
  have hj1 : (j : ℝ) / N ≤ 1 := by rw [div_le_iff₀ hn]; linarith
  have ws : (1 + ((i : ℝ) + 1) / N) - (1 + (i : ℝ) / N) = 1 / (N : ℝ) := by ring
  have wt : (1 + ((j : ℝ) + 1) / N) - (1 + (j : ℝ) / N) = 1 / (N : ℝ) := by ring
  have hsub : (Finset.range N).filter (fun k => ambP P (mkCell N i j k)) ⊆
      (Finset.range N).filter (fun k : ℕ =>
        (N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) - 16 - 1 ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) + 16) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    obtain ⟨q, hq, q', hq', hPq, hPq'⟩ := hk.2
    have bq := mkCell_bounds hN hq
    have bq' := mkCell_bounds hN hq'
    have rq := mkCell_sub_rootBox hq
    have rq' := mkCell_sub_rootBox hq'
    obtain ⟨⟨rs1, rs2⟩, ⟨rt1, rt2⟩, _⟩ := rq
    obtain ⟨⟨rs1', rs2'⟩, ⟨rt1', rt2'⟩, _⟩ := rq'
    have dq1 : |q.1 - (1 + (i : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq.1.1, bq.1.2]
    have dq2 : |q.2.1 - (1 + (j : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq.2.1.1, bq.2.1.2]
    have dq1' : |q'.1 - (1 + (i : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq'.1.1, bq'.1.2]
    have dq2' : |q'.2.1 - (1 + (j : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq'.2.1.1, bq'.2.1.2]
    have hg := hLip q.1 q.2.1 (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) rs1 rs2 rt1 rt2
      (by linarith) (by linarith) (by linarith) (by linarith) dq1 dq2
    have hg' := hLip q'.1 q'.2.1 (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) rs1' rs2' rt1' rt2'
      (by linarith) (by linarith) (by linarith) (by linarith) dq1' dq2'
    exact amb_window hmm hn bq.2.2 bq'.2.2 hg hg' ((hP q (mkCell_sub_rootBox hq)).mp hPq)
      (fun h => hPq' ((hP q' (mkCell_sub_rootBox hq')).mpr h))
  refine le_trans (Finset.card_le_card hsub) ?_
  have hw := card_window N
    ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) - 16 - 1)
    ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) + 16) (by linarith)
  have h34 : ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) + 16) -
      ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) - 16 - 1) + 1 = (34 : ℝ) := by
    ring
  rw [h34] at hw
  exact_mod_cast hw

open Classical in
/-- A condition constant on `rootBox` is ambiguous on no cell. -/
theorem column_const {N : ℕ} (P : ℝ × ℝ × ℝ → Prop)
    (hc : (∀ q ∈ rootBox, P q) ∨ (∀ q ∈ rootBox, ¬ P q)) (i j : ℕ) :
    ((Finset.range N).filter (fun k => ambP P (mkCell N i j k))).card ≤ 34 := by
  classical
  have e : (Finset.range N).filter (fun k => ambP P (mkCell N i j k)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro k _ ⟨q, hq, q', hq', h1, h2⟩
    rcases hc with hc | hc
    · exact h2 (hc q' (mkCell_sub_rootBox hq'))
    · exact hc q (mkCell_sub_rootBox hq) h1
  rw [e]
  simp

/-- A nonzero integer has absolute value at least one as a real. -/
theorem one_le_abs_intCast {x : ℤ} (hx : x ≠ 0) : (1 : ℝ) ≤ |(x : ℝ)| := by
  have h := Int.one_le_abs hx
  have : ((1 : ℤ) : ℝ) ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs] at this
  simpa using this

/-- Standing data for one key. -/
structure Setup (ν : ℤ) (A B : ℝ) (z : Vec) : Prop where
  hν : ν ≠ 0
  hA : 2 ≤ A
  hB : 2 ≤ B
  hprim : Primitive z
  hm : |mz ν z| ≤ A * B / 2

/-- In the degenerate case `ν z₂ = 0`, each of the four conditions is constant on `rootBox`. -/
theorem degenerate {ν : ℤ} {A B : ℝ} {z : Vec} (S : Setup ν A B z) (h0 : mz ν z = 0) :
    ((∀ q ∈ rootBox, P1 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P1 ν A B z q)) ∧
    ((∀ q ∈ rootBox, P2 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P2 ν A B z q)) ∧
    ((∀ q ∈ rootBox, P3 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P3 ν A B z q)) ∧
    ((∀ q ∈ rootBox, P4 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P4 ν A B z q)) := by
  have hA : 0 < A := by linarith [S.hA]
  have hB : 0 < B := by linarith [S.hB]
  have hz2 : z.2 = 0 := by
    unfold mz at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (by exact_mod_cast h) S.hν
    · exact_mod_cast h
  have hz1 : z.1 = 1 ∨ z.1 = -1 := by
    have hp := S.hprim
    unfold Primitive at hp
    rw [hz2, Int.gcd_zero_right] at hp
    exact Int.natAbs_eq_iff.mp hp
  have hz1r : (z.1 : ℝ) = 1 ∨ (z.1 : ℝ) = -1 := by
    rcases hz1 with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  have hmz : mz ν z = 0 := h0
  -- facts on rootBox
  have box : ∀ q ∈ rootBox, 0 < q.1 ∧ 1 / q.1 ≤ 1 ∧ 1 ≤ 16 / q.1 ∧ 0 < q.2.1 ∧
      1 / q.2.1 ≤ 1 ∧ 1 ≤ 2 / q.2.1 ∧ 0 < 1 / q.1 ∧ 0 < 1 / q.2.1 ∧ 0 < 16 / q.1 ∧
      0 < 2 / q.2.1 := by
    intro q hq
    obtain ⟨⟨s1, s2⟩, ⟨t1, t2⟩, _⟩ := hq
    have hs : 0 < q.1 := by linarith
    have ht : 0 < q.2.1 := by linarith
    refine ⟨hs, (div_le_one hs).mpr s1, (one_le_div hs).mpr s2, ht, (div_le_one ht).mpr t1,
      (one_le_div ht).mpr t2, by positivity, by positivity, by positivity, by positivity⟩
  rcases hz1r with ha | ha
  · refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
    · intro q hq
      obtain ⟨hs, i1, _, _, _, _, _, _, _, _⟩ := box q hq
      rw [P1_iff hA hs, hmz]; unfold G1; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, i2, _, _, _, _, _, _, _⟩ := box q hq
      rw [P2_iff hA hs, hmz]; unfold G2; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, i3, _, _, _, _, _⟩ := box q hq
      rw [P3_iff hA hB hs ht]; unfold G3; rw [hmz, ha]; simp only [zero_div]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, _, i4, _, _, _, _⟩ := box q hq
      rw [P4_iff hA hB hs ht]; unfold G4; rw [hmz, ha]; simp only [zero_div]; linarith
  · refine ⟨Or.inr ?_, Or.inl ?_, Or.inr ?_, Or.inl ?_⟩
    · intro q hq
      obtain ⟨hs, _, _, _, _, _, p1, _, _, _⟩ := box q hq
      rw [P1_iff hA hs, hmz]; unfold G1; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, _, _, _, _, _, _, p3, _⟩ := box q hq
      rw [P2_iff hA hs, hmz]; unfold G2; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, _, _, _, p2, _, _⟩ := box q hq
      rw [P3_iff hA hB hs ht]; unfold G3; rw [hmz, ha]; simp only [zero_div]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, _, _, _, _, _, p4⟩ := box q hq
      rw [P4_iff hA hB hs ht]; unfold G4; rw [hmz, ha]; simp only [zero_div]; linarith

open Classical in
/-- The column bound for each of the four conditions. -/
theorem columns {ν : ℤ} {A B : ℝ} {z : Vec} (S : Setup ν A B z) {N : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hi : i < 15 * N) (hj : j < N) :
    ((Finset.range N).filter (fun k => ambP (P1 ν A B z) (mkCell N i j k))).card ≤ 34 ∧
    ((Finset.range N).filter (fun k => ambP (P2 ν A B z) (mkCell N i j k))).card ≤ 34 ∧
    ((Finset.range N).filter (fun k => ambP (P3 ν A B z) (mkCell N i j k))).card ≤ 34 ∧
    ((Finset.range N).filter (fun k => ambP (P4 ν A B z) (mkCell N i j k))).card ≤ 34 := by
  have hA : 0 < A := by linarith [S.hA]
  have hB : 0 < B := by linarith [S.hB]
  by_cases h0 : mz ν z = 0
  · obtain ⟨c1, c2, c3, c4⟩ := degenerate S h0
    exact ⟨column_const _ c1 i j, column_const _ c2 i j, column_const _ c3 i j,
      column_const _ c4 i j⟩
  · have hint : mz ν z = ((ν * z.2 : ℤ) : ℝ) := by unfold mz; push_cast; ring
    have hne : ν * z.2 ≠ 0 := by
      intro h
      apply h0
      rw [hint, h]
      simp
    have hm1 : 1 ≤ |mz ν z| := by rw [hint]; exact one_le_abs_intCast hne
    have hm1' : 1 ≤ |-mz ν z| := by rw [abs_neg]; exact hm1
    have hh : ∀ x : ℝ, 16 * (1 / (N : ℝ)) = 16 / (N : ℝ) := fun _ => by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine column_bound hN _ (mz ν z) (G1 z) ?_ hm1 ?_ hi hj
      · intro q hq
        exact P1_iff hA (by linarith [hq.1.1])
      · intro s t s0 t0 hs _ _ _ hs0 _ _ _ hds _
        rw [← hh 0]
        exact G1_lip z hs hs0 hds
    · refine column_bound hN _ (-mz ν z) (G2 z) ?_ hm1' ?_ hi hj
      · intro q hq
        exact P2_iff hA (by linarith [hq.1.1])
      · intro s t s0 t0 hs _ _ _ hs0 _ _ _ hds _
        rw [← hh 0]
        exact G2_lip z hs hs0 hds
    · refine column_bound hN _ (mz ν z) (G3 ν A B z) ?_ hm1 ?_ hi hj
      · intro q hq
        exact P3_iff hA hB (by linarith [hq.1.1]) (by linarith [hq.2.1.1])
      · intro s t s0 t0 hs hs' ht _ hs0 _ ht0 ht0' hds hdt
        rw [← hh 0]
        exact G3_lip ν A B z hA hB S.hm hs hs' ht hs0 ht0 ht0' hds hdt
    · refine column_bound hN _ (-mz ν z) (G4 ν A B z) ?_ hm1' ?_ hi hj
      · intro q hq
        exact P4_iff hA hB (by linarith [hq.1.1]) (by linarith [hq.2.1.1])
      · intro s t s0 t0 hs hs' ht _ hs0 _ ht0 ht0' hds hdt
        rw [← hh 0]
        exact G4_lip ν A B z hA hB S.hm hs hs' ht hs0 ht0 ht0' hds hdt

end RG534
end


-- 原模块 RG534Main
section
/-! unit, module 4 of 4: assembly of `RootEdge487.RegionGrid`.
Gap bound proved: `δ * (2040 + 30 * cuts.card)`, then weakened to the frozen
`δ * (10240 * (|ν| T + 1) + 30 * cuts.card)`. -/

namespace RG534

open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

/-- Ambiguity of region membership on a cell gives ambiguity of one of its five conditions. -/
theorem amb_split {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {p : Key X} {Q : Cell}
    (hQ : Q.set ⊆ rootBox)
    (h1 : ∃ q ∈ Q.set, q ∈ region X k ν A B p) (h2 : ¬ Q.set ⊆ region X k ν A B p) :
    ambP (P1 ν A B p.1) Q ∨ ambP (P2 ν A B p.1) Q ∨ ambP (P3 ν A B p.1) Q ∨
    ambP (P4 ν A B p.1) Q ∨ ambP (fun q => badRoot X k ν p.2.1 q.2.2) Q := by
  obtain ⟨q, hq, hqR⟩ := h1
  rw [Set.not_subset] at h2
  obtain ⟨q', hq', hq'R⟩ := h2
  rw [mem_region_iff] at hqR hq'R
  obtain ⟨_, ⟨a1, a2, a3, a4⟩, a5⟩ := hqR
  have hbox' := hQ hq'
  by_cases b1 : P1 ν A B p.1 q'
  · by_cases b2 : P2 ν A B p.1 q'
    · by_cases b3 : P3 ν A B p.1 q'
      · by_cases b4 : P4 ν A B p.1 q'
        · by_cases b5 : badRoot X k ν p.2.1 q'.2.2
          · exact absurd ⟨hbox', ⟨b1, b2, b3, b4⟩, b5⟩ hq'R
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, q', hq', a5, b5⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, q', hq', a4, b4⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨q, hq, q', hq', a3, b3⟩))
    · exact Or.inr (Or.inl ⟨q, hq, q', hq', a2, b2⟩)
  · exact Or.inl ⟨q, hq, q', hq', a1, b1⟩

/-- If badness is ambiguous on a cell, a cut lies in the closed hull of its `r`-slab. -/
theorem bad_slab {X : Data} {k : Kern} {ν : ℤ} {G : Finset (Site X)} {cuts : Finset ℝ}
    (hcuts : BadCuts X k ν G cuts) {N : ℕ} (hN : 1 ≤ N) {i j kk : ℕ}
    (hamb : ambP (fun q => badRoot X k ν G q.2.2) (mkCell N i j kk)) :
    ∃ b ∈ cuts, (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨q, hq, q', hq', h1, h2⟩ := hamb
  have bq := (mkCell_bounds hN hq).2.2
  have bq' := (mkCell_bounds hN hq').2.2
  obtain ⟨_, _, rq⟩ := mkCell_sub_rootBox hq
  obtain ⟨_, _, rq'⟩ := mkCell_sub_rootBox hq'
  apply h2
  refine (hcuts q.2.2 q'.2.2 rq rq' ?_).mp h1
  intro b hb
  by_cases hlo : (kk : ℝ) / N ≤ b
  · have hhi := hcon b hb hlo
    right
    exact max_lt (lt_of_le_of_lt bq.2 hhi) (lt_of_le_of_lt bq'.2 hhi)
  · left
    push_neg at hlo
    exact lt_min (lt_of_lt_of_le hlo bq.1) (lt_of_lt_of_le hlo bq'.1)

/-- At most two closed slabs `[k/N, (k+1)/N]` contain a given real. -/
theorem slabs_of_point (N : ℕ) (hN : 1 ≤ N) (b : ℝ) :
    ((Finset.range N).filter
      (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)).card ≤ 2 := by
  have hn := npos hN
  have hsub : (Finset.range N).filter
      (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N) ⊆
      (Finset.range N).filter
      (fun kk : ℕ => (N : ℝ) * b - 1 ≤ (kk : ℝ) ∧ (kk : ℝ) ≤ (N : ℝ) * b) := by
    intro kk hkk
    rw [Finset.mem_filter] at hkk ⊢
    obtain ⟨hr, h1, h2⟩ := hkk
    refine ⟨hr, ?_, ?_⟩
    · rw [le_div_iff₀ hn] at h2
      linarith [mul_comm b (N : ℝ)]
    · rw [div_le_iff₀ hn] at h1
      linarith [mul_comm b (N : ℝ)]
  refine le_trans (Finset.card_le_card hsub) ?_
  have hw := card_window N ((N : ℝ) * b - 1) ((N : ℝ) * b) (by linarith)
  have e : (N : ℝ) * b - ((N : ℝ) * b - 1) + 1 = 2 := by ring
  rw [e] at hw
  exact_mod_cast hw

open Classical in
/-- At most `2 * cuts.card` slabs contain a cut. -/
theorem marked_slabs (N : ℕ) (hN : 1 ≤ N) (cuts : Finset ℝ) :
    ((Finset.range N).filter (fun kk : ℕ =>
      ∃ b ∈ cuts, (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)).card ≤ 2 * cuts.card := by
  have hsub : (Finset.range N).filter (fun kk : ℕ =>
      ∃ b ∈ cuts, (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N) ⊆
      cuts.biUnion (fun b => (Finset.range N).filter
        (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)) := by
    intro kk hkk
    rw [Finset.mem_filter] at hkk
    obtain ⟨hr, b, hb, h1, h2⟩ := hkk
    rw [Finset.mem_biUnion]
    exact ⟨b, hb, Finset.mem_filter.mpr ⟨hr, h1, h2⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ cuts, ((Finset.range N).filter
          (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ cuts, 2 := Finset.sum_le_sum (fun b _ => slabs_of_point N hN b)
    _ = 2 * cuts.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `card_filter_prod3` on `dom N`. -/
theorem card_filter_dom (N c : ℕ) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ i < 15 * N, ∀ j < N, ((Finset.range N).filter (fun k => P (i, j, k))).card ≤ c) :
    ((dom N).filter P).card ≤ 15 * N * N * c :=
  card_filter_prod3 (15 * N) N N c P h

open Classical in
/-- The number of cells in `outside \ inside`. -/
theorem card_out_in {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {p : Key X} {cuts : Finset ℝ}
    (S : Setup ν A B p.1) (hcuts : BadCuts X k ν p.2.1 cuts) {N : ℕ} (hN : 1 ≤ N) :
    (((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p)) \
      ((cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p))).card ≤
    15 * N * N * (4 * 34 + 2 * cuts.card) := by
  have c1 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P1 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).1)
  have c2 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P2 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).2.1)
  have c3 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P3 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).2.2.1)
  have c4 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P4 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).2.2.2)
  have cb := card_filter_dom N (2 * cuts.card)
    (fun x : ℕ × ℕ × ℕ => ∃ b ∈ cuts, (x.2.2 : ℝ) / N ≤ b ∧ b ≤ ((x.2.2 : ℝ) + 1) / N)
    (fun i _ j _ => marked_slabs N hN cuts)
  have hsub : ((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p)) \
      ((cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)) ⊆
      Finset.image (fun x : ℕ × ℕ × ℕ => mkCell N x.1 x.2.1 x.2.2)
      (((((dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P1 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2)) ∪
        (dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P2 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))) ∪
        (dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P3 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))) ∪
        (dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P4 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))) ∪
        (dom N).filter
          (fun x : ℕ × ℕ × ℕ => ∃ b ∈ cuts, (x.2.2 : ℝ) / N ≤ b ∧ b ≤ ((x.2.2 : ℝ) + 1) / N)) := by
    intro Q hQ
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hQ
    obtain ⟨⟨hQc, hex⟩, hnot⟩ := hQ
    have hns : ¬ Q.set ⊆ region X k ν A B p := fun h => hnot ⟨hQc, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQc
    rw [Finset.mem_image]
    refine ⟨x, ?_, rfl⟩
    have hsp := amb_split mkCell_sub_rootBox hex hns
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hsp with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hx, h⟩))
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, bad_slab hcuts hN h⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  refine le_trans (Finset.card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) ?_
  have e : 15 * N * N * (4 * 34 + 2 * cuts.card) =
      15 * N * N * 34 + 15 * N * N * 34 + 15 * N * N * 34 + 15 * N * N * 34 +
        15 * N * N * (2 * cuts.card) := by ring
  rw [e]
  omega

/-- RootEdge487.RegionGrid (paper lines 994-996, 1000). -/
theorem regionGrid : RootEdge487.RegionGrid := by
  classical
  intro X k ν A B T δ p cuts hν hA hB hT hδ hδ' hνT hp hcuts
  obtain ⟨hprim, hz2⟩ := key_facts hp
  -- the mesh `N = ⌈1/δ⌉₊`
  have hδinv : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hNge : 1 / δ ≤ ((⌈1 / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hNlt : ((⌈1 / δ⌉₊ : ℕ) : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈1 / δ⌉₊ := ⟨_, rfl⟩
  rw [← hNdef] at hNge hNlt
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hn := npos hN1
  -- standing data of the key
  have hm : |mz ν p.1| ≤ A * B / 2 := by
    unfold mz
    rw [abs_mul]
    have h1 : |(ν : ℝ)| * |((p.1.2 : ℤ) : ℝ)| ≤ |(ν : ℝ)| * T :=
      mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
    linarith
  have S : Setup ν A B p.1 := ⟨hν, hA, hB, hprim, hm⟩
  have hin_out : (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p) ⊆
      (cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    refine ⟨hQ.1, ?_⟩
    obtain ⟨hQc, hQs⟩ := hQ
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQc
    obtain ⟨h1, h2, h3⟩ := mem_dom.mp hx
    exact ⟨_, mkCell_corner hN1 h1 h2 h3, hQs (mkCell_corner hN1 h1 h2 h3)⟩
  refine ⟨cellsOf N, (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p),
    (cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p),
    ?_, hin_out, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · -- the number of cells
    have hd0 : δ ≠ 0 := hδ.ne'
    have hNd : (N : ℝ) * δ ≤ 5 / 4 := by
      have h1 : (N : ℝ) * δ < (1 / δ + 1) * δ := mul_lt_mul_of_pos_right hNlt hδ
      have e : (1 / δ + 1) * δ = 1 + δ := by field_simp
      linarith
    have hNd0 : 0 ≤ (N : ℝ) * δ := by positivity
    have hcube : ((N : ℝ) * δ) ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ hNd0 hNd 3
    have ez : δ ^ (-(3 : ℤ)) = 1 / δ ^ 3 := by
      rw [zpow_neg, one_div]
      norm_cast
    have hc : ((cellsOf N).card : ℝ) ≤ ((15 * N * N * N : ℕ) : ℝ) := by
      exact_mod_cast cellsOf_card
    have e2 : ((15 * N * N * N : ℕ) : ℝ) = 15 * ((N : ℝ) * δ) ^ 3 / δ ^ 3 := by
      push_cast
      field_simp
    have hd3 : 0 < δ ^ 3 := by positivity
    rw [ez]
    calc ((cellsOf N).card : ℝ) ≤ 15 * ((N : ℝ) * δ) ^ 3 / δ ^ 3 := by rw [← e2]; exact hc
      _ ≤ 15 * (5 / 4) ^ 3 / δ ^ 3 := by gcongr
      _ ≤ 64 / δ ^ 3 := by
          apply div_le_div_of_nonneg_right _ hd3.le
          norm_num
      _ = 64 * (1 / δ ^ 3) := by ring
  · -- validity
    intro Q hQ
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQ
    obtain ⟨h1, h2, h3⟩ := mem_dom.mp hx
    exact mkCell_valid hN1 h1 h2 h3
  · -- pairwise disjointness
    intro Q hQ Q' hQ' hne
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQ
    obtain ⟨y, hy, rfl⟩ := mem_cellsOf.mp hQ'
    have hxy : x ≠ y := by
      intro e
      exact hne (by rw [e])
    exact mkCell_disjoint hxy
  · -- cellUnion inside ⊆ region
    intro q hq
    obtain ⟨Q, hQ, hqQ⟩ := hq
    rw [Finset.mem_filter] at hQ
    exact hQ.2 hqQ
  · -- region ⊆ cellUnion outside
    intro q hq
    have hbox : q ∈ rootBox := (mem_region_iff.mp hq).1
    obtain ⟨x, hx, hqx⟩ := mem_cover hN1 hbox
    refine ⟨mkCell N x.1 x.2.1 x.2.2, ?_, hqx⟩
    rw [Finset.mem_filter]
    exact ⟨mem_cellsOf.mpr ⟨x, hx, rfl⟩, q, hqx, hq⟩
  · -- the volume gap
    have hsd := Finset.sum_sdiff hin_out (f := Cell.vol)
    have hvol : ∀ Q ∈ (cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p),
        Q.vol = 1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ)) := by
      intro Q hQ
      rw [Finset.mem_sdiff, Finset.mem_filter] at hQ
      obtain ⟨x, _, rfl⟩ := mem_cellsOf.mp hQ.1.1
      exact mkCell_vol
    rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul] at hsd
    have hcard := card_out_in S hcuts hN1
    have hcardR : (((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)).card : ℝ) ≤
        15 * (N : ℝ) * N * (136 + 2 * (cuts.card : ℝ)) := by
      have : ((((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)).card : ℕ) : ℝ) ≤
          ((15 * N * N * (4 * 34 + 2 * cuts.card) : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at this
      linarith
    have hN3 : 0 ≤ 1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ)) := by positivity
    have hstep : (((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)).card : ℝ) *
        (1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ))) ≤
        (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) := by
      have e : 15 * (N : ℝ) * N * (136 + 2 * (cuts.card : ℝ)) *
          (1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ))) =
          (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) := by
        field_simp
        ring
      rw [← e]
      exact mul_le_mul_of_nonneg_right hcardR hN3
    have h1N : 1 / (N : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn]
      have := mul_le_mul_of_nonneg_left hNge hδ.le
      rw [mul_one_div_cancel hδ.ne'] at this
      linarith
    have hc0 : (0 : ℝ) ≤ 2040 + 30 * (cuts.card : ℝ) := by positivity
    have hνT0 : 0 ≤ |(ν : ℝ)| * T := mul_nonneg (abs_nonneg _) (by linarith)
    have hfin : (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) ≤
        δ * (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ)) := by
      calc (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) ≤
            (2040 + 30 * (cuts.card : ℝ)) * δ := mul_le_mul_of_nonneg_left h1N hc0
        _ ≤ (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ)) * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ.le
            linarith
        _ = δ * (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ)) := by ring
    linarith

end RG534
end


-- 原模块 RootEdgeRegionCount487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def RegionCount : Prop :=
  ∃ C0 : ℝ, 1 ≤ C0 ∧
    ∀ (X : Data) (k : Kern) (ν : ℤ) (c L A B T : ℝ) (p : Key X),
      ν ≠ 0 → 2 ≤ A → 2 ≤ B → 1 ≤ T → 3600 * Real.log 4 ≤ L →
      Real.exp (L / 6) ≤ A → Real.exp (L / 6) ≤ B →
      |(ν : ℝ)| * T ≤ A * B / 2 → BandHyp X →
      (∀ i : Fin X.K, 0 ≤ c * X.w i) →
      (∀ i : Fin X.K, ∀ q ∈ P X i, (q : ℝ) ≤ Real.exp (c * X.w i) ∧ ¬ (q : ℤ) ∣ ν) →
      1 ≤ k.Y → p ∈ keys X ν T →
      |(count X k ν A B p : ℝ) -
        A * B / (Real.pi ^ 2 / 6) * density X p * (volume (region X k ν A B p)).toReal| ≤
      A * B * (64 * C0 * (modulus X p : ℝ) ^ 4 * Real.exp (-L / 1200) +
        boundary X k ν c T * Real.exp (-L / 3600))

end RootEdge487
end


-- 原模块 Rv526Lines
section
/-! Reviewer check, steps R2-R3 of the n113 proof:
BandHyp gives injective site values; the line merge (L); the density and the
ClassEstimate main term in the RegionCount normalization. -/

namespace Rv526
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

theorem val_inj (X : Data) (hB : BandHyp X) : Function.Injective (val (X := X)) := by
  rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ h
  simp only [val] at h
  subst h
  have hai : a ∈ X.band i := (Finset.mem_filter.1 ha).1
  have haj : a ∈ X.band j := (Finset.mem_filter.1 hb).1
  by_cases hij : i = j
  · subst hij; rfl
  · exact ((Finset.disjoint_left.1 (hB.2 i j hij)) hai haj).elim

open Classical in
noncomputable def lamOf (X : Data) (p : Key X) : (n : ℕ) → Option (ZMod n) :=
  fun n => if n ∈ p.2.1.image val then lineP n e1 else lineP n p.1

open Classical in
theorem linesAt_iff (X : Data) (hB : BandHyp X) (ν : ℤ) (T : ℝ) (p : Key X)
    (hp : p ∈ keys X ν T) (Q : Vec) :
    linesAt X ν p Q ↔ ∀ n ∈ primes X p, ellP n ν Q.1 (cOf Q) = lamOf X p n := by
  have hp' := hp
  simp only [keys, Finset.mem_filter] at hp'
  have hcoh : ∀ q ∈ p.2.1 ∩ p.2.2, lineP (val q) e1 = lineP (val q) p.1 := hp'.2.2
  constructor
  · rintro ⟨hG, hH⟩ n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
    by_cases hqG : val q ∈ p.2.1.image val
    · obtain ⟨q', hq', hqq'⟩ := Finset.mem_image.1 hqG
      have hqq : q' = q := val_inj X hB hqq'
      subst hqq
      simp only [lamOf, ite_eq_left hqG]
      exact hG q' hq'
    · simp only [lamOf, ite_eq_right hqG]
      rcases Finset.mem_union.1 hq with h | h
      · exact absurd (Finset.mem_image_of_mem val h) hqG
      · exact hH q h
  · intro h
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have hn : val q ∈ primes X p :=
        Finset.mem_image_of_mem val (Finset.mem_union_left _ hq)
      have := h (val q) hn
      simp only [lamOf, ite_eq_left (Finset.mem_image_of_mem val hq)] at this
      exact this
    · have hn : val q ∈ primes X p :=
        Finset.mem_image_of_mem val (Finset.mem_union_right _ hq)
      have := h (val q) hn
      by_cases hqG : val q ∈ p.2.1.image val
      · obtain ⟨q', hq', hqq'⟩ := Finset.mem_image.1 hqG
        have hqq : q' = q := val_inj X hB hqq'
        subst hqq
        simp only [lamOf, ite_eq_left hqG] at this
        rw [this]
        exact hcoh q' (Finset.mem_inter.2 ⟨hq', hq⟩)
      · simp only [lamOf, ite_eq_right hqG] at this
        exact this

open Classical in
theorem density_eq (X : Data) (hB : BandHyp X) (p : Key X) :
    density X p = ∏ n ∈ primes X p, ((n : ℝ) + 1)⁻¹ := by
  unfold density densG primes
  rw [Finset.prod_image (by intro a _ b _ h; exact val_inj X hB h)]

/-- The n66 main term at a cell equals the RegionCount main term times the cell volume. -/
theorem mainterm_eq (X : Data) (hB : BandHyp X) (p : Key X) (A B a1 b1 a2 b2 a3 b3 : ℝ) :
    A * B * (b1 - a1) * (b2 - a2) * (b3 - a3) / (Real.pi ^ 2 / 6) *
        ∏ n ∈ primes X p, ((n : ℝ) + 1)⁻¹ =
      A * B / (Real.pi ^ 2 / 6) * density X p * ((b1 - a1) * (b2 - a2) * (b3 - a3)) := by
  rw [density_eq X hB p]; ring

/-- The n66 modulus is the RegionCount modulus. -/
theorem modulus_eq (X : Data) (p : Key X) :
    (RootEdge487.modulus X p : ℕ) = RootDecomp479.modulus (primes X p) := rfl

/-- 0 ≤ κ ≤ A B for κ = A B / ζ · density. -/
theorem kappa_bounds (X : Data) (hB : BandHyp X) (p : Key X) (A B : ℝ) (hA : 0 ≤ A)
    (hB' : 0 ≤ B) :
    0 ≤ A * B / (Real.pi ^ 2 / 6) * density X p ∧
      A * B / (Real.pi ^ 2 / 6) * density X p ≤ A * B := by
  have hd0 : 0 ≤ density X p := by
    rw [density_eq X hB p]
    exact Finset.prod_nonneg (fun n _ => by positivity)
  have hd1 : density X p ≤ 1 := by
    rw [density_eq X hB p]
    exact Finset.prod_le_one₀ (fun n _ => by positivity)
      (fun n _ => inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hz : 1 ≤ Real.pi ^ 2 / 6 := by nlinarith
  have hAB : 0 ≤ A * B := mul_nonneg hA hB'
  have hq : A * B / (Real.pi ^ 2 / 6) ≤ A * B := div_le_self hAB hz
  have hq0 : 0 ≤ A * B / (Real.pi ^ 2 / 6) := div_nonneg hAB (by positivity)
  refine ⟨mul_nonneg hq0 hd0, ?_⟩
  calc A * B / (Real.pi ^ 2 / 6) * density X p ≤ A * B / (Real.pi ^ 2 / 6) * 1 :=
        mul_le_mul_of_nonneg_left hd1 hq0
    _ ≤ A * B := by rw [mul_one]; exact hq

end Rv526
end


-- 原模块 Rv526Region
section
/-! Reviewer check: RegionCount (n113) from BadBoundary (n110),
RegionGrid (n112) and ClassEstimate (n66), following steps R1-R9 of the report. -/

namespace Rv526
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

open Classical in
/-- The filtered lattice points whose root coordinate lies in `U`, with the key's lines. -/
noncomputable def Ept (X : Data) (ν : ℤ) (A B : ℝ) (p : Key X) (U : Set (ℝ × ℝ × ℝ)) :
    Finset Vec :=
  (boxPts A B).filter (fun Q =>
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ U ∧ linesAt X ν p Q)

open Classical in
theorem count_eq (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) :
    count X k ν A B p = (Ept X ν A B p (region X k ν A B p)).card := by
  unfold count Ept
  apply congrArg Finset.card
  ext Q
  simp only [Finset.mem_filter]

open Classical in
theorem Ept_mono (X : Data) (ν : ℤ) (A B : ℝ) (p : Key X) {U U' : Set (ℝ × ℝ × ℝ)}
    (h : U ⊆ U') : Ept X ν A B p U ⊆ Ept X ν A B p U' := by
  intro Q hQ
  simp only [Ept, Finset.mem_filter] at hQ ⊢
  exact ⟨hQ.1, h hQ.2.1, hQ.2.2⟩

open Classical in
theorem Ept_cell (X : Data) (hB : BandHyp X) (ν : ℤ) (T A B : ℝ) (p : Key X)
    (hp : p ∈ keys X ν T) (Qc : Cell) :
    (Ept X ν A B p Qc.set).card =
      lineCount A B ν (primes X p) (lamOf X p) Qc.I1 Qc.I2 Qc.I3 := by
  unfold lineCount Ept
  apply congrArg Finset.card
  ext Q
  simp only [Finset.mem_filter, Cell.set, Set.mem_prod]
  rw [linesAt_iff X hB ν T p hp Q]
  simp only [and_assoc]

open Classical in
theorem Ept_union (X : Data) (ν : ℤ) (A B : ℝ) (p : Key X) (J : Finset Cell)
    (hd : ∀ Q ∈ J, ∀ Q' ∈ J, Q ≠ Q' → Disjoint Q.set Q'.set) :
    ((Ept X ν A B p (cellUnion J)).card : ℝ) =
      ∑ Qc ∈ J, ((Ept X ν A B p Qc.set).card : ℝ) := by
  have h1 : Ept X ν A B p (cellUnion J) = J.biUnion (fun Qc => Ept X ν A B p Qc.set) := by
    ext Q
    simp only [Ept, Finset.mem_filter, Finset.mem_biUnion, cellUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hQ, ⟨Qc, hQc, hm⟩, hl⟩
      exact ⟨Qc, hQc, hQ, hm, hl⟩
    · rintro ⟨Qc, hQc, hQ, hm, hl⟩
      exact ⟨hQ, ⟨Qc, hQc, hm⟩, hl⟩
  rw [h1, Finset.card_biUnion]
  · push_cast
    rfl
  · intro Qc hQc Qc' hQc' hne
    show Disjoint (Ept X ν A B p Qc.set) (Ept X ν A B p Qc'.set)
    rw [Finset.disjoint_left]
    intro Q hQ hQ'
    simp only [Ept, Finset.mem_filter] at hQ hQ'
    exact Set.disjoint_left.1
      (hd Qc (Finset.mem_coe.1 hQc) Qc' (Finset.mem_coe.1 hQc') hne) hQ.2.1 hQ'.2.1

theorem interval_vol {a b : ℝ} {I : Set ℝ} (h1 : Set.Ioo a b ⊆ I) (h2 : I ⊆ Set.Icc a b) :
    volume I = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · calc volume I ≤ volume (Set.Icc a b) := measure_mono h2
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
  · calc ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := Real.volume_Ioo.symm
      _ ≤ volume I := measure_mono h1

theorem cell_vol (Q : Cell) (hQ : Q.valid) :
    volume Q.set ≠ ⊤ ∧ (volume Q.set).toReal = Q.vol := by
  obtain ⟨_, h12, _, _, h22, _, _, h32, _, s1, s1', s2, s2', s3, s3', _, _, _, _⟩ := hQ
  have v1 := interval_vol s1 s1'
  have v2 := interval_vol s2 s2'
  have v3 := interval_vol s3 s3'
  have hset : volume Q.set = ENNReal.ofReal (Q.b1 - Q.a1) *
      (ENNReal.ofReal (Q.b2 - Q.a2) * ENNReal.ofReal (Q.b3 - Q.a3)) := by
    rw [Cell.set, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, v1, v2, v3]
  rw [hset]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 h12),
    ENNReal.toReal_ofReal (sub_nonneg.2 h22), ENNReal.toReal_ofReal (sub_nonneg.2 h32)]
  unfold Cell.vol
  ring

open Classical in
theorem union_vol (J : Finset Cell) (hv : ∀ Q ∈ J, Q.valid)
    (hd : ∀ Q ∈ J, ∀ Q' ∈ J, Q ≠ Q' → Disjoint Q.set Q'.set) :
    volume (cellUnion J) ≠ ⊤ ∧ (volume (cellUnion J)).toReal = ∑ Q ∈ J, Q.vol := by
  have hU : cellUnion J = ⋃ Q ∈ J, Q.set := by
    ext q
    simp [cellUnion]
  have hsum : volume (cellUnion J) = ∑ Q ∈ J, volume Q.set := by
    rw [hU]
    apply measure_biUnion_finset
    · intro Q hQ Q' hQ' hne
      exact hd Q hQ Q' hQ' hne
    · intro Q hQ
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m1, m2, m3⟩ := hv Q hQ
      exact m1.prod (m2.prod m3)
  rw [hsum]
  refine ⟨ENNReal.sum_ne_top.2 (fun Q hQ => (cell_vol Q (hv Q hQ)).1), ?_⟩
  rw [ENNReal.toReal_sum (fun Q hQ => (cell_vol Q (hv Q hQ)).1)]
  exact Finset.sum_congr rfl (fun Q hQ => (cell_vol Q (hv Q hQ)).2)

open Classical in
theorem regionCount_of (hBB : BadBoundary) (hRG : RegionGrid) (hCE : ClassEstimate) :
    RegionCount := by
  -- R1: the constant, chosen before all data.
  obtain ⟨Cc, hCc0, hCE⟩ := hCE
  refine ⟨max 1 Cc, le_max_left _ _, ?_⟩
  intro X k ν c L A B T p hν hA2 hB2 hT1 hL hexpA hexpB hνT hB hcw hP hY hp
  have hp' := hp
  simp only [keys, Finset.mem_filter, Finset.mem_product] at hp'
  have hG : IsG (setup X) p.2.1 := by
    have h := hp'.1.2.1
    unfold lists at h
    exact (Finset.mem_filter.1 h).2
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hAB : 0 ≤ A * B := mul_nonneg hA0.le hB0.le
  -- R2: primes of the key are primes not dividing ν.
  have hprimes : ∀ n ∈ primes X p, n.Prime ∧ ¬ (n : ℤ) ∣ ν := by
    intro n hn
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hn
    have hq := q.2.2
    exact ⟨(Finset.mem_filter.1 hq).2, (hP q.1 q.2.1 hq).2⟩
  -- R7: the mesh and the grid.
  set δ : ℝ := Real.exp (-L / 3600) with hδdef
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ4 : δ ≤ 1 / 4 := by
    have h4 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
    rw [hδdef, ← h4]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨cuts, hcuts, hBC⟩ := hBB X k ν c p.2.1 hν hY hG hcw (fun i q hq => (hP i q hq).1)
  obtain ⟨cells, inside, outside, hcard, hIO, hOD, hvalid, hdisj, hin, hout, hgap0⟩ :=
    hRG X k ν A B T δ p cuts hν hA2 hB2 hT1 hδ0 hδ4 hνT hp hBC
  have hgap : (∑ Q ∈ outside, Q.vol) - (∑ Q ∈ inside, Q.vol) ≤ δ * boundary X k ν c T := by
    refine le_trans hgap0 (mul_le_mul_of_nonneg_left ?_ hδ0.le)
    unfold boundary
    linarith
  -- R4/R5: volumes and counts of the cell unions.
  have hdI : ∀ Q ∈ inside, ∀ Q' ∈ inside, Q ≠ Q' → Disjoint Q.set Q'.set :=
    fun Q hQ Q' hQ' => hdisj Q (hOD (hIO hQ)) Q' (hOD (hIO hQ'))
  have hdO : ∀ Q ∈ outside, ∀ Q' ∈ outside, Q ≠ Q' → Disjoint Q.set Q'.set :=
    fun Q hQ Q' hQ' => hdisj Q (hOD hQ) Q' (hOD hQ')
  obtain ⟨hIfin, hIvol⟩ := union_vol inside (fun Q hQ => hvalid Q (hOD (hIO hQ))) hdI
  obtain ⟨hOfin, hOvol⟩ := union_vol outside (fun Q hQ => hvalid Q (hOD hQ)) hdO
  -- R3/R6: the per-cell estimate.
  set κ : ℝ := A * B / (Real.pi ^ 2 / 6) * density X p with hκdef
  obtain ⟨hκ0, hκ1⟩ := kappa_bounds X hB p A B hA0.le hB0.le
  have hm0 : 0 < min A B := lt_min hA0 hB0
  have hrp0 : 0 ≤ (min A B) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hm0.le _
  have hS0 : (0 : ℝ) ≤ (modulus X p : ℝ) ^ 4 := by positivity
  set ε : ℝ := Cc * A * B * (modulus X p : ℝ) ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc0 hA0.le) hB0.le) hS0) hrp0
  have hcell : ∀ Qc ∈ cells,
      |((Ept X ν A B p Qc.set).card : ℝ) - κ * Qc.vol| ≤ ε := by
    intro Qc hQc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, s1, s1', s2, s2', s3, s3', s3'', _, _, _⟩ :=
      hvalid Qc hQc
    have h := hCE A B ν (primes X p) (lamOf X p) Qc.a1 Qc.b1 Qc.a2 Qc.b2 Qc.a3 Qc.b3
      Qc.I1 Qc.I2 Qc.I3 hA2 hB2 hprimes h1 h2 h3 h4 h5 h6 h7 h8 h9 s1 s1' s2 s2' s3 s3' s3''
    rw [← Ept_cell X hB ν T A B p hp Qc, mainterm_eq X hB p] at h
    exact h
  have hsumJ : ∀ J ⊆ cells,
      |(∑ Qc ∈ J, ((Ept X ν A B p Qc.set).card : ℝ)) - κ * ∑ Qc ∈ J, Qc.vol| ≤
        (cells.card : ℝ) * ε := by
    intro J hJ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ Qc ∈ J, (((Ept X ν A B p Qc.set).card : ℝ) - κ * Qc.vol)|
        ≤ ∑ Qc ∈ J, |((Ept X ν A B p Qc.set).card : ℝ) - κ * Qc.vol| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ Qc ∈ J, ε := Finset.sum_le_sum (fun Qc hQc => hcell Qc (hJ hQc))
      _ = (J.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cells.card : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hJ) hε0
  -- R8: the exponents.
  have hδ3 : δ ^ (-(3 : ℤ)) = Real.exp (L / 1200) := by
    rw [hδdef, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast,
      ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hm : (min A B) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-L / 600) := by
    have hlog : L / 6 ≤ Real.log (min A B) := by
      have h := Real.log_le_log (Real.exp_pos _) (le_min hexpA hexpB)
      rwa [Real.log_exp] at h
    rw [Real.rpow_def_of_pos hm0]
    exact Real.exp_le_exp.2 (by linarith)
  have hCcle : Cc ≤ max 1 Cc := le_max_right _ _
  have hEb : (cells.card : ℝ) * ε ≤
      A * B * (64 * max 1 Cc * (modulus X p : ℝ) ^ 4 * Real.exp (-L / 1200)) := by
    have hAB4 : 0 ≤ A * B * (modulus X p : ℝ) ^ 4 := mul_nonneg hAB hS0
    have hexp : Real.exp (L / 1200) * Real.exp (-L / 600) = Real.exp (-L / 1200) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (cells.card : ℝ) * ε ≤ 64 * δ ^ (-(3 : ℤ)) * ε := mul_le_mul_of_nonneg_right hcard hε0
      _ = 64 * Real.exp (L / 1200) *
            (Cc * (A * B * (modulus X p : ℝ) ^ 4) * (min A B) ^ (-(1 / 100 : ℝ))) := by
          rw [hδ3, hεdef]; ring
      _ ≤ 64 * Real.exp (L / 1200) *
            (max 1 Cc * (A * B * (modulus X p : ℝ) ^ 4) * Real.exp (-L / 600)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hCcle hAB4) hm hrp0
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hAB4)
      _ = A * B * (64 * max 1 Cc * (modulus X p : ℝ) ^ 4 *
            (Real.exp (L / 1200) * Real.exp (-L / 600))) := by ring
      _ = A * B * (64 * max 1 Cc * (modulus X p : ℝ) ^ 4 * Real.exp (-L / 1200)) := by
          rw [hexp]
  -- R9: the sandwich.
  have hNI : ((Ept X ν A B p (cellUnion inside)).card : ℝ) ≤ (count X k ν A B p : ℝ) := by
    rw [count_eq]
    exact_mod_cast Finset.card_le_card (Ept_mono X ν A B p hin)
  have hNO : (count X k ν A B p : ℝ) ≤ ((Ept X ν A B p (cellUnion outside)).card : ℝ) := by
    rw [count_eq]
    exact_mod_cast Finset.card_le_card (Ept_mono X ν A B p hout)
  have hvI : (∑ Q ∈ inside, Q.vol) ≤ (volume (region X k ν A B p)).toReal := by
    rw [← hIvol]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hOfin (measure_mono hout))
      (measure_mono hin)
  have hvO : (volume (region X k ν A B p)).toReal ≤ ∑ Q ∈ outside, Q.vol := by
    rw [← hOvol]
    exact ENNReal.toReal_mono hOfin (measure_mono hout)
  have hI := hsumJ inside (fun Q hQ => hOD (hIO hQ))
  have hO := hsumJ outside hOD
  rw [← Ept_union X ν A B p inside hdI] at hI
  rw [← Ept_union X ν A B p outside hdO] at hO
  rw [abs_le] at hI hO
  set vR : ℝ := (volume (region X k ν A B p)).toReal with hvRdef
  set vI : ℝ := ∑ Q ∈ inside, Q.vol with hvIdef
  set vO : ℝ := ∑ Q ∈ outside, Q.vol with hvOdef
  have k1 : κ * (vO - vR) ≤ κ * (vO - vI) := mul_le_mul_of_nonneg_left (by linarith) hκ0
  have k2 : κ * (vR - vI) ≤ κ * (vO - vI) := mul_le_mul_of_nonneg_left (by linarith) hκ0
  have k3 : κ * (vO - vI) ≤ A * B * (vO - vI) := mul_le_mul_of_nonneg_right hκ1 (by linarith)
  have k4 : A * B * (vO - vI) ≤ A * B * (δ * boundary X k ν c T) :=
    mul_le_mul_of_nonneg_left hgap hAB
  rw [abs_le]
  constructor
  · linarith [hI.1, hI.2, hO.1, hO.2, hEb, k1, k2, k3, k4, hNI, hNO]
  · linarith [hI.1, hI.2, hO.1, hO.2, hEb, k1, k2, k3, k4, hNI, hNO]

end Rv526
end


-- 原模块 RootEdgeErrorAbsorption487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ErrorAbsorption : Prop :=
  ∀ F : Fixed, Valid F → ∀ C0 : ℝ, 1 ≤ C0 → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x →
      Real.exp (CM F * Real.log x ^ u F) *
        (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
           Real.exp (-(Real.log x) / 1200) +
         Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)) ≤
        x ^ (-(1 / 4000 : ℝ))

end RootEdge487
end


-- 原模块 ErrorAbsorptionProof510
section
open Filter Topology

namespace ErrorAbsorptionProof510
open RootEdge487

/-- Any affine expression in a sublinear real power is eventually below a positive linear term. -/
lemma sublinear_bound (q a b ε : ℝ) (hq : q < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, a * L ^ q + b ≤ ε * L := by
  have ht : Tendsto (fun L : ℝ => a * L ^ (-(1-q)) + b * L ^ (-(1:ℝ)))
      atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1-q by linarith)).const_mul a).add
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).const_mul b)
    simpa using h
  have hb := ht.eventually (gt_mem_nhds hε)
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with L hL hL1
  have hLp : 0 < L := by linarith
  have he1 : L ^ (-(1-q)) * L = L ^ q := by
    calc L ^ (-(1-q)) * L = L ^ (-(1-q)) * L ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = L ^ q := by rw [← Real.rpow_add hLp]; congr 1; ring
  have he2 : L ^ (-(1:ℝ)) * L = 1 := by
    calc L ^ (-(1:ℝ)) * L = L ^ (-(1:ℝ)) * L ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = 1 := by rw [← Real.rpow_add hLp]; norm_num
  have h := mul_le_mul_of_nonneg_right hL.le hLp.le
  simpa only [add_mul, mul_assoc, he1, he2, mul_one] using h

/-- Both exponentially decaying terms are at most half the target, with a common threshold. -/
theorem errorAbsorption : RootEdge487.ErrorAbsorption := by
  intro F hF C0 hC0
  have hq : u F < 1 := by
    have hκ := hF.2.2.1
    have hθ := hF.2.2.2.1
    have hbudget := hF.2.2.2.2.1
    unfold u
    linarith
  have hC0p : 0 < C0 := by linarith
  have ev1 := sublinear_bound (u F) (CM F + 12 * alpha) (Real.log (128 * C0))
    (1/1200 - 1/4000) hq (by norm_num)
  have ev2 := sublinear_bound (u F) (CM F + CB F) (Real.log 2)
    (1/3600 - 1/4000) hq (by norm_num)
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨max 2 (Real.exp L0), le_max_left _ _, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxp : 0 < x := by linarith
  have hlog : L0 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxp).mpr
    exact le_trans (le_max_right _ _) hx
  obtain ⟨he1, he2⟩ := hL0 (Real.log x) hlog
  have hb1 : Real.log (128 * C0) +
      (CM F + 12 * alpha) * Real.log x ^ u F - Real.log x / 1200 ≤
      -(Real.log x) / 4000 := by linarith
  have hb2 : Real.log 2 + (CM F + CB F) * Real.log x ^ u F - Real.log x / 3600 ≤
      -(Real.log x) / 4000 := by linarith
  have ht1 : 128 * C0 * Real.exp (CM F * Real.log x ^ u F) *
      Real.exp (12 * alpha * Real.log x ^ u F) * Real.exp (-(Real.log x) / 1200) ≤
      Real.exp (-(Real.log x) / 4000) := by
    calc _ = Real.exp (Real.log (128 * C0) +
          (CM F + 12 * alpha) * Real.log x ^ u F - Real.log x / 1200) := by
            have he : Real.log (128 * C0) +
                (CM F + 12 * alpha) * Real.log x ^ u F - Real.log x / 1200 =
                ((Real.log (128 * C0) + CM F * Real.log x ^ u F) +
                  12 * alpha * Real.log x ^ u F) + (-(Real.log x) / 1200) := by ring
            rw [he]
            simp only [Real.exp_add, Real.exp_log (by positivity : 0 < 128 * C0)]
      _ ≤ _ := Real.exp_le_exp.mpr hb1
  have ht2 : 2 * Real.exp (CM F * Real.log x ^ u F) *
      Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600) ≤
      Real.exp (-(Real.log x) / 4000) := by
    calc _ = Real.exp (Real.log 2 + (CM F + CB F) * Real.log x ^ u F - Real.log x / 3600) := by
            have he : Real.log 2 + (CM F + CB F) * Real.log x ^ u F - Real.log x / 3600 =
                ((Real.log 2 + CM F * Real.log x ^ u F) + CB F * Real.log x ^ u F) +
                  (-(Real.log x) / 3600) := by ring
            rw [he]
            simp only [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr hb2
  rw [Real.rpow_def_of_pos hxp]
  have he : Real.log x * (-(1 / 4000 : ℝ)) = -(Real.log x) / 4000 := by ring
  rw [he]
  nlinarith [ht1, ht2]

end ErrorAbsorptionProof510
end


-- 原模块 RootEdgeEdgeComparison487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def EdgeComparison : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k → ∀ comp rev : Bool,
      |oneMass X k (Real.log x) F.A0 F.ν A B comp rev -
        A * B / (Real.pi ^ 2 / 6) * modelIntegral X k F.ν A B (size F k) comp rev| ≤
      A * B * x ^ (-(1 / 4000 : ℝ))

end RootEdge487
end


-- 原模块 EdgeComparisonProof522
section
/-! unit: n122 `RootEdge487.EdgeComparison` from n109 `ArithmeticExpansion`,
n106 `ModelIntegralFormula`, n113 `RegionCount`, n119 `Envelopes` and n120 `ErrorAbsorption`
(paper line 1000).

For `x` past both thresholds, the arithmetic mass is `C^2 Σ_p w_p N_p` (n109) and the model
integral is `C^2 Σ_p w_p dens_p vol_p` (n106), over the same keys with `T = size F k`.
So the difference is `C^2 Σ_p w_p (N_p - S dens_p vol_p)`, `S = AB/(π²/6)`. Each bracket is at
most `AB · Err` by n113 with the envelopes of n119 (`modulus ≤ exp(3α L^u)`, hence
`modulus^4 ≤ exp(12α L^u)`, and `boundary ≤ exp(CB L^u)`), and `C^2 Σ_p w_p ≤ exp(CM L^u)`
by n119. Then n120 at n113's `C0` bounds `exp(CM L^u) · Err` by `x^(-1/4000)`. -/

namespace EdgeComparisonProof522
open RootEdge487 MeasureTheory

/-- The weighted per-key summation, over an arbitrary finite index set. -/
theorem sum_bound {ι : Type*} (s : Finset ι) (Cc S M E : ℝ) (w a d v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hE : 0 ≤ E)
    (hab : ∀ i ∈ s, |a i - S * d i * v i| ≤ E)
    (hM : Cc ^ 2 * ∑ i ∈ s, w i ≤ M) :
    |Cc ^ 2 * ∑ i ∈ s, w i * a i - S * (Cc ^ 2 * ∑ i ∈ s, w i * d i * v i)| ≤ M * E := by
  have h1 : Cc ^ 2 * ∑ i ∈ s, w i * a i - S * (Cc ^ 2 * ∑ i ∈ s, w i * d i * v i)
      = Cc ^ 2 * ∑ i ∈ s, w i * (a i - S * d i * v i) := by
    have e1 : Cc ^ 2 * ∑ i ∈ s, w i * a i = ∑ i ∈ s, Cc ^ 2 * (w i * a i) :=
      Finset.mul_sum _ _ _
    have e2 : S * (Cc ^ 2 * ∑ i ∈ s, w i * d i * v i) =
        ∑ i ∈ s, S * (Cc ^ 2 * (w i * d i * v i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e3 : Cc ^ 2 * ∑ i ∈ s, w i * (a i - S * d i * v i) =
        ∑ i ∈ s, Cc ^ 2 * (w i * (a i - S * d i * v i)) :=
      Finset.mul_sum _ _ _
    rw [e1, e2, e3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1]
  have hC : 0 ≤ Cc ^ 2 := sq_nonneg _
  calc |Cc ^ 2 * ∑ i ∈ s, w i * (a i - S * d i * v i)|
      = Cc ^ 2 * |∑ i ∈ s, w i * (a i - S * d i * v i)| := by
        rw [abs_mul, abs_of_nonneg hC]
    _ ≤ Cc ^ 2 * ∑ i ∈ s, |w i * (a i - S * d i * v i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hC
    _ ≤ Cc ^ 2 * ∑ i ∈ s, w i * E := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)
    _ = (Cc ^ 2 * ∑ i ∈ s, w i) * E := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ M * E := mul_le_mul_of_nonneg_right hM hE

/-- `x^(1/6) = exp(log x / 6)` for `x > 0`. -/
theorem rpow_sixth (x : ℝ) (hx : 0 < x) : x ^ (1 / 6 : ℝ) = Real.exp (Real.log x / 6) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- `m ≤ exp(3αt)` with `0 ≤ m` gives `m^4 ≤ exp(12αt)`. -/
theorem pow_four_le (m t : ℝ) (hm0 : 0 ≤ m) (hm : m ≤ Real.exp (3 * alpha * t)) :
    m ^ 4 ≤ Real.exp (12 * alpha * t) := by
  have h : Real.exp (12 * alpha * t) = Real.exp (3 * alpha * t) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]
  exact pow_le_pow_left₀ hm0 hm 4

theorem edgeComparison (hAE : RootEdge487.ArithmeticExpansion)
    (hMI : RootEdge487.ModelIntegralFormula) (hRC : RootEdge487.RegionCount)
    (hEnv : RootEdge487.Envelopes) (hEA : RootEdge487.ErrorAbsorption) :
    RootEdge487.EdgeComparison := by
  intro F hF
  obtain ⟨C0, hC0, HRC⟩ := hRC
  obtain ⟨xE, hxE, HE⟩ := hEnv F hF
  obtain ⟨xA, _hxA, HA⟩ := hEA F hF C0 hC0
  refine ⟨max xE xA, le_trans hxE (le_max_left _ _), ?_⟩
  intro x hx X hX k A B hAt hact comp rev
  have hxE' : xE ≤ x := le_trans (le_max_left _ _) hx
  have hxA' : xA ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hlog, hA2, hB2, hT1, hvT, hBand, hcw, hprimes, hPB, hmod, hbdry, hmass⟩ :=
    HE x hxE' X hX k A B hAt hact
  obtain ⟨hRH, hxA6, hxB6⟩ := hAt
  have hY : 1 ≤ k.Y := hRH.1.2.2.2.2.1
  have hcmp : k.cmp = Dirty.cmpM1 (Real.log x) F.A0 k.Y := hRH.2.2.2.1
  have hν : F.ν ≠ 0 := hF.1
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hexpA : Real.exp (Real.log x / 6) ≤ A := by rw [← rpow_sixth x hx0]; exact hxA6
  have hexpB : Real.exp (Real.log x / 6) ≤ B := by rw [← rpow_sixth x hx0]; exact hxB6
  have hvT' : |(F.ν : ℝ)| * size F k ≤ A * B / 2 := hvT
  -- n109 and n106 at `L = log x`, `T = size F k`.
  have hAEq := hAE X k (Real.log x) F.A0 F.ν A B (size F k) hν hA0 hB0 hT1 hBand
    (fun i p hp => (hprimes i p hp).2) hcmp hPB comp rev
  have hMIq := (hMI X k F.ν A B (size F k) comp rev).2.2
  rw [hAEq, hMIq]
  -- The per-key error, uniform over the keys.
  have hErr0 : 0 ≤ 64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
      Real.exp (-(Real.log x) / 1200) +
      Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600) := by
    have h64 : 0 ≤ 64 * C0 := by linarith
    exact add_nonneg (mul_nonneg (mul_nonneg h64 (Real.exp_pos _).le) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hAB : 0 ≤ A * B := mul_nonneg hA0.le hB0.le
  have hkey : ∀ p ∈ keys X F.ν (size F k),
      |(count X k F.ν A B p : ℝ) -
        A * B / (Real.pi ^ 2 / 6) * density X p * (volume (region X k F.ν A B p)).toReal| ≤
      A * B * (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
        Real.exp (-(Real.log x) / 1200) +
        Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)) := by
    intro p hp
    refine le_trans (HRC X k F.ν F.c (Real.log x) A B (size F k) p hν hA2 hB2 hT1 hlog
      hexpA hexpB hvT' hBand hcw hprimes hY hp) ?_
    apply mul_le_mul_of_nonneg_left _ hAB
    have hm4 : (modulus X p : ℝ) ^ 4 ≤ Real.exp (12 * alpha * Real.log x ^ u F) :=
      pow_four_le _ _ (Nat.cast_nonneg _) (hmod p hp)
    have hC0' : 0 ≤ 64 * C0 := by linarith
    have h1 : 64 * C0 * (modulus X p : ℝ) ^ 4 * Real.exp (-(Real.log x) / 1200) ≤
        64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
          Real.exp (-(Real.log x) / 1200) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4 hC0') (Real.exp_pos _).le
    have h2 : boundary X k F.ν F.c (size F k) * Real.exp (-(Real.log x) / 3600) ≤
        Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600) :=
      mul_le_mul_of_nonneg_right hbdry (Real.exp_pos _).le
    exact add_le_add h1 h2
  have hS := sum_bound (keys X F.ν (size F k)) (Reg.C (Dirty.setup X))
    (A * B / (Real.pi ^ 2 / 6)) (Real.exp (CM F * Real.log x ^ u F))
    (A * B * (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
        Real.exp (-(Real.log x) / 1200) +
        Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)))
    (weight X k comp rev) (fun p => (count X k F.ν A B p : ℝ)) (density X)
    (fun p => (volume (region X k F.ν A B p)).toReal)
    (fun p _ => norm_nonneg _) (mul_nonneg hAB hErr0) hkey (hmass comp rev)
  refine le_trans hS ?_
  have hfin := HA x hxA'
  calc Real.exp (CM F * Real.log x ^ u F) *
        (A * B * (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
          Real.exp (-(Real.log x) / 1200) +
          Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)))
      = A * B * (Real.exp (CM F * Real.log x ^ u F) *
          (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
            Real.exp (-(Real.log x) / 1200) +
            Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600))) := by
        ring
    _ ≤ A * B * x ^ (-(1 / 4000 : ℝ)) := mul_le_mul_of_nonneg_left hfin hAB

end EdgeComparisonProof522
end


-- 原模块 RootEdgeAssembly507
section
namespace RootEdgeAssembly507
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

theorem target (hSplit : BadSplit) (hEmpty : EmptyEdges) (hModel : ModelBound)
    (hEnvelope : Envelopes) (hCompare : EdgeComparison) : EngineRoot.E := by
  classical
  intro ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ
    hν hc hκ hθ hκθ hA0 hflat hcY hcθ hψ hψsupport
  let F : Fixed := ⟨ν, K0, hK0, c, κ, θ, A0, Cflat, cY, cθ, ηm, ψm, T0, ψ⟩
  have hF : Valid F :=
    ⟨hν, hc, hκ, hθ, hκθ, hA0, hflat, hcY, hcθ, hψ, hψsupport⟩
  obtain ⟨Cbad, xm, hCbad, hxm, hModelAt⟩ := hModel F hF
  obtain ⟨xe, hxe, hEnvelopeAt⟩ := hEnvelope F hF
  obtain ⟨xc, hxc, hCompareAt⟩ := hCompare F hF
  let d : ℝ := 15 * sumConstant F * Cbad / (Real.pi ^ 2 / 6)
  have hζ : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hs : 0 ≤ sumConstant F := by
    unfold sumConstant U
    positivity
  have hd : 0 ≤ d := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hs) (by linarith)) hζ.le
  refine ⟨2 * (d + 1), max xm (max xe xc), ?_⟩
  intro x hx X hX k A B hroot hA hB
  have hxm' : xm ≤ x := (le_max_left _ _).trans hx
  have hxe' : xe ≤ x := (le_max_left xe xc).trans ((le_max_right _ _).trans hx)
  have hxc' : xc ≤ x := (le_max_right xe xc).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hxm.trans hxm')
  have hAB : 0 ≤ A * B := mul_nonneg
    ((Real.rpow_nonneg hxpos.le _).trans hA) ((Real.rpow_nonneg hxpos.le _).trans hB)
  have hAt : At F x X hX k A B := ⟨hroot, hA, hB⟩
  let y : ℝ := Real.log x ^ (3 * F.A0) * f F X hX ^ (-(1 / 3 : ℝ))
  let z : ℝ := x ^ (-(1 / 4000 : ℝ))
  have hy : 0 ≤ y := by
    apply mul_nonneg
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith [hxm.trans hxm'])) _
    · apply Real.rpow_nonneg
      unfold f BFirst
      positivity
  have hz : 0 ≤ z := Real.rpow_nonneg hxpos.le _
  have hRHS : 0 ≤ 2 * (d + 1) * (A * B) * (y + z) := by positivity
  have hmode (comp : Bool) :
      edgeMass X k ν A B (arithK X k (Real.log x) A0 ν A B comp false) ≤
        2 * (d + 1) * (A * B) * (y + z) := by
    by_cases hactive : active X k
    · have hsize : 1 ≤ size F k := (hEnvelopeAt x hxe' X hX k A B hAt hactive).2.2.2.1
      have hone (rev : Bool) :
          oneMass X k (Real.log x) A0 ν A B comp rev ≤ A * B * (d * y + z) := by
        have hm := (hModelAt x hxm' X hX k A B (size F k) hAt hsize comp rev).2
        have he := (abs_le.mp (hCompareAt x hxc' X hX k A B hAt hactive comp rev)).2
        have hscale := mul_le_mul_of_nonneg_left hm (div_nonneg hAB hζ.le)
        have heq : A * B / (Real.pi ^ 2 / 6) *
            (15 * sumConstant F * Cbad * Real.log x ^ (3 * F.A0) *
              f F X hX ^ (-(1 / 3 : ℝ))) = A * B * (d * y) := by
          dsimp [d, y]
          ring
        rw [heq] at hscale
        change oneMass X k (Real.log x) A0 ν A B comp rev -
          A * B / (Real.pi ^ 2 / 6) * modelIntegral X k ν A B (size F k) comp rev ≤
            A * B * z at he
        linarith
      calc
        _ ≤ oneMass X k (Real.log x) A0 ν A B comp false +
            oneMass X k (Real.log x) A0 ν A B comp true :=
          hSplit X k (Real.log x) A0 ν A B comp
        _ ≤ 2 * (A * B * (d * y + z)) := by linarith [hone false, hone true]
        _ ≤ 2 * (d + 1) * (A * B) * (y + z) := by
          nlinarith [mul_nonneg hAB hy, mul_nonneg hAB (mul_nonneg hd hz)]
    · have hno : NoOmissionWindow461 X k := by
        simpa only [active, not_not] using hactive
      have hb := hSplit X k (Real.log x) A0 ν A B comp
      rw [hEmpty X k (Real.log x) A0 ν A B hno comp false,
        hEmpty X k (Real.log x) A0 ν A B hno comp true, add_zero] at hb
      exact hb.trans hRHS
  constructor
  · have hraw := hmode false
    have hk : arithK X k (Real.log x) A0 ν A B false false = kNuRaw X k ν A B := by
      funext s t
      rfl
    rw [hk] at hraw
    simpa only [y, z, f, F] using hraw
  · have hcomp := hmode true
    have hk : arithK X k (Real.log x) A0 ν A B true false =
        kNuComp X k (Real.log x) A0 ν A B := by
      funext s t
      rfl
    rw [hk] at hcomp
    simpa only [y, z, f, F] using hcomp

end RootEdgeAssembly507
end


-- 原模块 RootEdgeEFromParts487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def EFromParts : Prop :=
  BadSplit → EmptyEdges → ModelBound → Envelopes → EdgeComparison → EngineRoot.E

end RootEdge487
end


-- 原模块 RootEdgeImplication507
section
theorem RootEdgeAssembly507.assembly : RootEdge487.EFromParts :=
  RootEdgeAssembly507.target
end


-- 原模块 RootEdgeZFibres487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ZFibres : Prop :=
  ∀ (ν : ℤ) (A B T s t r : ℝ), ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T →
    (s,t,r) ∈ rootBox → ∀ j : ℤ,
      ((Zset ν A B T s t r).filter (fun z => det e1 z = j)).card ≤ 16

end RootEdge487
end


-- 原模块 ZFibresProof509
section
namespace RootEdgeProof509
open Count EngineRoot RootEdge487

theorem zFibres (hZ : EngineRoot.Z) : ZFibres := by
  classical
  intro ν A B T s t r hν hA hB hT hbox j
  rcases hbox with ⟨hs, ht, hr⟩
  have hz := hZ.1 ν A B T s t r hν hA hB hT hs.1 hs.2 ht.1 ht.2 hr.1 hr.2
  let c : ℝ := 1 / 16 + ((ν : ℝ) * r) * (j : ℝ)
  let m : ℤ := ⌈c⌉
  have hit : ∀ z ∈ (Zset ν A B T s t r).filter (fun z => det e1 z = j),
      z.1 ∈ Finset.Icc m (m + 15) := by
    intro z h
    rcases Finset.mem_filter.mp h with ⟨hm, hd⟩
    have hj : z.2 = j := by simpa [det, e1] using hd
    have hb := hz.2.2.1 e1 hz.1 z hm
    simp only [tau, e1, Int.cast_one, Int.cast_zero, mul_zero, sub_zero,
      div_one, hj] at hb
    apply Finset.mem_Icc.mpr
    constructor
    · change ⌈c⌉ ≤ z.1
      apply Int.ceil_le.mpr
      dsimp [c]
      linarith [hb.1]
    · have hc : c ≤ (m : ℝ) := Int.le_ceil c
      have hlt : (z.1 : ℝ) - (m : ℝ) < 16 := by
        dsimp [c] at hc
        linarith [hb.2]
      have hi : z.1 - m < 16 := by exact_mod_cast hlt
      omega
  have hinj : Set.InjOn (fun z : Vec => z.1)
      (↑((Zset ν A B T s t r).filter (fun z => det e1 z = j)) : Set Vec) := by
    intro z hz' w hw hfirst
    have hzj : z.2 = j := by
      simpa [det, e1] using (Finset.mem_filter.mp hz').2
    have hwj : w.2 = j := by
      simpa [det, e1] using (Finset.mem_filter.mp hw).2
    exact Prod.ext hfirst (hzj.trans hwj.symm)
  calc
    _ ≤ (Finset.Icc m (m + 15)).card :=
      Finset.card_le_card_of_injOn _ hit hinj
    _ = 16 := by rw [Int.card_Icc]; omega

end RootEdgeProof509
end


-- 原模块 PinsA514
section
/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93, RootEdgeDefs487.lean,
sha256 61c14e72...), part A: the scalar helpers of `Fixed`, the eight signed kernel modes and the
zero guards of `modelK`, the endpoint-aware cells and the four `arithK` modes.
Proof only: every definition is imported from the frozen chain and none is restated. The
abbreviations below are local names for the literal fixtures of `DefsPins`, nothing more. -/

namespace PinsA514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

open Classical in
/-- The literal `F` of `DefsPins`. -/
noncomputable abbrev F0 : Fixed := ⟨1, 1, Nat.le_refl 1, 2, 1/100, 2/5, 1, 2, 1, 1, 1, 0, 0, fun _ => 0⟩
open Classical in
noncomputable abbrev kz : Kern := ⟨1, 0, fun _ => 0, fun _ => 0, cmpM1 1 1 1⟩
open Classical in
noncomputable abbrev kp : Kern := ⟨1, 1, fun _ => 1, fun t => if t = 1 then 1 else 0,
    fun n => ((n + 2 : ℤ) : ℂ)⟩
open Classical in
noncomputable abbrev km : Kern := {kp with ψ1 := fun t => if t = -1 then 1 else 0}
open Classical in
noncomputable abbrev ku : Kern := ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
open Classical in
noncomputable abbrev Q1 : Cell := ⟨1,16,1,2,0,1,Set.Icc 1 16,Set.Icc 1 2,Set.Ico 0 1⟩

/-! ### Fixed, Valid and the scalar helpers -/

lemma valid_F : Valid F0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun t => by simp, fun t _ => rfl⟩

lemma not_valid_F : ¬ Valid {F0 with ν := 0} := fun h => h.1 rfl

lemma U_F : U F0 = 0 := by simp [U]
lemma U_F' : U {F0 with T0 := -1} = 0 := by norm_num [U]
lemma v_F : v F0 = 1 := by simp [v]
lemma cp_F : cp F0 = 32 := by norm_num [cp, v, U]
lemma size_kz : size F0 kz = 0 := by simp [size]
lemma size_ku : size F0 ku = 32 := by norm_num [size, cp_F]
lemma sum_F : sumConstant F0 = 0 := by simp [sumConstant, U]
lemma sum_F' : sumConstant {F0 with ψm := 1} = 64 := by norm_num [sumConstant, U]
lemma u_F : u F0 = 41/100 := by norm_num [u]
lemma alpha_val : alpha = 16/15 := rfl
lemma CT_F : CT F0 = Real.log 32 + 31/15 := by
  rw [CT, cp_F, alpha]; norm_num; ring
lemma W_F : W F0 = 1 := by norm_num [W]
lemma CM_F : CM F0 = 22/3 + 2 * Real.log 3 + 2 * Real.log 32 := by
  rw [CM, CT_F, W_F, alpha]; simp; ring

lemma e_pos : 0 < Real.exp 1 := Real.exp_pos 1

lemma D1_F : D1 F0 = Real.log 2 + 1 / (41 * Real.exp 1) + 22/15 := by
  rw [D1, u_F, alpha]
  have := e_pos
  simp only [Nat.cast_one, one_mul]
  field_simp
  ring

lemma D2_F : D2 F0 = 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 := by
  rw [D2, u_F, alpha]
  have := e_pos
  simp only [Nat.cast_one, mul_one]
  field_simp
  ring

lemma D1_le_D2 : D1 F0 ≤ D2 F0 := by
  rw [D1_F, D2_F]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : 0 ≤ 1 / (41 * Real.exp 1) := by have := e_pos; positivity
  have : 2 / (41 * Real.exp 1) = 2 * (1 / (41 * Real.exp 1)) := by ring
  rw [this]
  linarith

lemma CN_F : CN F0 = Real.log 10 + 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 := by
  rw [CN, max_eq_right D1_le_D2, D2_F, v_F]
  norm_num
  ring

lemma CT_le_CN : CT F0 ≤ CN F0 := by
  rw [CT_F, CN_F]
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h4 : 2 * Real.log 2 ≤ Real.log 10 := by
    rw [← Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact Real.log_le_log (by positivity) (by norm_num)
  have he : 0 ≤ 2 / (41 * Real.exp 1) := by have := e_pos; positivity
  linarith

lemma CB_F : CB F0 = Real.log 20510 + Real.log 10 + 3 * Real.log 2 +
    2 / (41 * Real.exp 1) + 64/15 := by
  rw [CB, max_eq_right CT_le_CN, CN_F, v_F]
  norm_num
  ring

lemma D1_F0 : D1 {F0 with κ := 0, θ := 0} = Real.log 2 + 22/15 := by
  norm_num [D1, u, alpha]; ring
lemma D2_F0 : D2 {F0 with κ := 0, θ := 0} = 3 * Real.log 2 + 64/15 := by
  norm_num [D2, u, alpha]

/-! ### The eight signed kernel modes and the zero guards of `modelK` -/

lemma mk_kp_ff : modelK kp false false e1 (1,1) 1 2 3 = 1 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_kp_ft : modelK kp false true e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_kp_tf : modelK kp true false e1 (1,1) 1 2 3 = 2 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]
lemma mk_kp_tt : modelK kp true true e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]
lemma mk_km_ff : modelK km false false e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_km_ft : modelK km false true e1 (1,1) 1 2 3 = 1 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_km_tf : modelK km true false e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]
lemma mk_km_tt : modelK km true true e1 (1,1) 1 2 3 = 2 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]

lemma mk_zero : ∀ comp rev : Bool, modelK kp comp rev e1 (1,1) 0 2 3 = 0 ∧
    modelK ku comp rev e1 e1 0 1 1 = 0 ∧
    modelK {kp with Y := 0} comp rev e1 (1,1) 1 2 3 = 0 ∧
    modelK {kp with d0 := 0} comp rev e1 (1,1) 1 2 3 = 0 := by
  intro comp rev
  cases comp <;> cases rev <;> norm_num [modelK, PsiRaw, PsiComp, env, Count.det, e1]

lemma mk_kuY : modelK {ku with Y := 0} false false e1 (1,1) 1 2 3 = 1 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]

/-! ### Endpoint-aware cells -/

lemma Q_set : Q1.set = rootBox := rfl
lemma Q_vol : Q1.vol = 15 := by norm_num [Cell.vol]
lemma Q_valid : Q1.valid :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Set.Ioo_subset_Icc_self, subset_rfl,
    Set.Ioo_subset_Icc_self, subset_rfl, Set.Ioo_subset_Ico_self, Set.Ico_subset_Icc_self,
    subset_rfl, measurableSet_Icc, measurableSet_Icc, measurableSet_Ico⟩
lemma cellUnion_Q : cellUnion {Q1} = rootBox := by
  ext q; simp [cellUnion, Cell.set, rootBox]
lemma cellUnion_empty : cellUnion ∅ = ∅ := by
  ext q; simp [cellUnion]

lemma Q0_pins : (let Q0 : Cell := ⟨1,1,1,1,0,0,{1},{1},{0}⟩
    Q0.set = {(1,1,0)} ∧ Q0.vol = 0 ∧ Q0.valid) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Cell.set]
  · simp [Cell.vol]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, measurableSet_singleton _, measurableSet_singleton _,
      measurableSet_singleton _⟩

lemma Q_not_valid : ¬ Cell.valid {Q1 with I3 := Set.Icc 0 1} := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := h
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have h2 := h16 h1
  simp at h2

/-! ### The four modes of `arithK` -/

lemma arithK_modes : ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (s t : AState X A B),
    arithK X k L A0 ν A B false false s t = kNuRaw X k ν A B s t ∧
    arithK X k L A0 ν A B false true s t = kNuRaw X k ν A B t s ∧
    arithK X k L A0 ν A B true false s t = kNuComp X k L A0 ν A B s t ∧
    arithK X k L A0 ν A B true true s t = kNuComp X k L A0 ν A B t s :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

end PinsA514
end


-- 原模块 PinsB514
section
/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93), part B: the pins under
`∀ X : Data`, for the empty-band instance `Xe` (`K = 1`, empty band) and the `K = 0` diagnostic
`X0`. Proof only; `Xe` and `X0` below are local names for the literal structure updates of
`DefsPins`. -/

namespace PinsB514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory PinsA514

/-- The literal `Xe` of `DefsPins`. -/
abbrev Xe (X : Data) : Data := {X with K := 1, J := 0, band := fun _ => ∅, w := fun _ => 0}
/-- The literal `X0` of `DefsPins`. -/
abbrev X0 (X : Data) : Data := {X with K := 0, J := 0, band := Fin.elim0, w := Fin.elim0}

/-! Filter lemmas with the decidability instance as an ordinary implicit argument, so that
rewriting unifies it with the (classical) instance inside the frozen definitions. -/
theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem filter_true_of_mem' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α}
    (h : ∀ x ∈ s, p x) : @Finset.filter α p inst s = s := Finset.filter_true_of_mem h

theorem filter_eq_empty_iff' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} :
    @Finset.filter α p inst s = ∅ ↔ ∀ ⦃x⦄, x ∈ s → ¬ p x := Finset.filter_eq_empty_iff

theorem filter_congr' {α : Type} {p q : α → Prop} {ip : DecidablePred p} [iq : DecidablePred q]
    {s : Finset α} (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p ip s = @Finset.filter α q iq s := Finset.filter_congr h

/-! ### Sites, lists and omissions of the two instances -/

lemma site_Xe_empty (X : Data) : IsEmpty (Site (Xe X)) :=
  ⟨fun q => by obtain ⟨i, p, hp⟩ := q; simp [P] at hp⟩

lemma site_X0_empty (X : Data) : IsEmpty (Site (X0 X)) :=
  ⟨fun q => q.1.elim0⟩

lemma not_isG_Xe (X : Data) (G : Finset (Site (Xe X))) : ¬ IsG (setup (Xe X)) G := by
  intro h
  have hS : IsEmpty (setup (Xe X)).S := site_Xe_empty X
  have hc : ∀ s : Finset (setup (Xe X)).S, s.card = 0 := fun s => by
    rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty s
  have h0 := h (⟨0, Nat.one_pos⟩ : Fin 1)
  rw [hc] at h0
  omega

lemma isG_X0 (X : Data) (G : Finset (Site (X0 X))) : IsG (setup (X0 X)) G :=
  fun i => i.elim0

lemma noOm_Xe (X : Data) (G : Finset (Site (Xe X))) (Dd : ℕ) : ¬ IsOmission (Xe X) G Dd := by
  have := site_Xe_empty X
  rintro ⟨o, -, -⟩
  exact isEmptyElim (o (⟨0, Nat.one_pos⟩ : Fin 1))

lemma om_X0 (X : Data) (G : Finset (Site (X0 X))) : IsOmission (X0 X) G 1 := by
  have := site_X0_empty X
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
  rw [Finset.eq_empty_of_isEmpty G]
  simp

lemma lists_Xe (X : Data) : lists (Xe X) = ∅ := by
  unfold lists
  apply Finset.eq_empty_of_forall_notMem
  intro G hG
  exact not_isG_Xe X G (mem_filter'.mp hG).2

lemma lists_X0 (X : Data) : lists (X0 X) = {∅} := by
  have := site_X0_empty X
  ext G
  rw [Finset.eq_empty_of_isEmpty G]
  simp only [Finset.mem_singleton, iff_true]
  unfold lists
  exact mem_filter'.mpr ⟨Finset.mem_univ _, isG_X0 X ∅⟩

/-! ### Boxes -/

lemma boxT_one : boxT 1 = Finset.Icc (-1:ℤ) 1 ×ˢ Finset.Icc (-1:ℤ) 1 := by simp [boxT]

lemma boxT_half : boxT (1/2) = {(0,0)} := by
  have h : ⌊(1/2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [boxT, h]; decide

lemma boxT_neg : boxT (-1) = ∅ := by
  have h : ⌊(-1 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  simp [boxT, h]

lemma boxPts11 : boxPts 1 1 = (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter
    (fun z => Int.gcd z.1 z.2 = 1) := by
  ext z
  rw [boxPts, mem_filter', Finset.mem_filter]
  unfold Primitive
  norm_num

lemma boxPts11_card : (boxPts 1 1).card = 24 := by rw [boxPts11]; decide

lemma boxPts00 : boxPts 0 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨a, b⟩ hz
  rw [boxPts, mem_filter'] at hz
  obtain ⟨hz, hp⟩ := hz
  simp only [mul_zero, Int.ceil_zero, Int.floor_zero, Finset.mem_product, Finset.mem_Icc] at hz
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  simp [Primitive] at hp

/-! ### Keys -/

lemma keys_Xe (X : Data) : keys (Xe X) 1 1 = ∅ := by
  unfold keys; rw [lists_Xe]; simp

lemma keys_X0_card (X : Data) : (keys (X0 X) 1 1).card = 8 := by
  have := site_X0_empty X
  unfold keys
  rw [filter_true_of_mem', lists_X0, Finset.card_product, Finset.card_product]
  · simp only [Finset.card_singleton, mul_one]
    rw [boxT_one, filter_congr' (q := fun z : Vec => Int.gcd z.1 z.2 = 1)]
    · decide
    · intro z _
      simp [Cnu, Primitive]
  · intro p _
    refine ⟨fun i => i.elim0, ?_⟩
    intro q hq
    rw [Finset.eq_empty_of_isEmpty (p.2.1 ∩ p.2.2)] at hq
    exact absurd hq (Finset.notMem_empty q)

lemma keys_X0_half (X : Data) : keys (X0 X) 1 (1/2) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨z, G1, G2⟩ h
  unfold keys at h
  rw [mem_filter', Finset.mem_product, mem_filter', boxT_half, Finset.mem_singleton] at h
  obtain ⟨⟨⟨hz, hc⟩, -⟩, -⟩ := h
  subst hz
  simp [Cnu, Primitive] at hc

lemma keys_X0_neg (X : Data) : keys (X0 X) 1 (-1) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨z, G1, G2⟩ h
  unfold keys at h
  rw [mem_filter', Finset.mem_product, mem_filter', boxT_neg] at h
  exact Finset.notMem_empty z h.1.1.1

lemma e1_mem_keys (X : Data) : ((e1, ∅, ∅) : Key (X0 X)) ∈ keys (X0 X) 1 1 := by
  unfold keys
  rw [mem_filter', Finset.mem_product, mem_filter', lists_X0]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [boxT_one]; simp [e1]
  · simp [Cnu, Primitive, e1]
  · simp
  · intro i; exact i.elim0
  · intro q hq; simp at hq

/-! ### Weights, densities, primes and modulus -/

lemma edgeC_Xe (X : Data) : edgeC (Xe X) = 0 := by
  simp [edgeC, Vb, P]

lemma edgeC_X0 (X : Data) : edgeC (X0 X) = 1 := by
  simp [edgeC]

lemma weight_Xe (X : Data) : weight (Xe X) ku false false (e1, ∅, ∅) = 0 := by
  simp [weight, edgeC_Xe]

lemma weight_X0 (X : Data) : weight (X0 X) ku false false (e1, ∅, ∅) = 1 := by
  simp only [weight, edgeC_X0, DprodG, aprodG, bprodG]
  norm_num [modelK, PsiRaw, env, Count.det, e1]

lemma densG_Xe (X : Data) : densG (Xe X) ∅ = 1 := by simp [densG]
lemma density_Xe (X : Data) : density (Xe X) (e1, ∅, ∅) = 1 := by simp [density, densG]
lemma primes_Xe (X : Data) : primes (Xe X) (e1, ∅, ∅) = ∅ := by simp [primes]
lemma modulus_Xe (X : Data) : RootEdge487.modulus (Xe X) (e1, ∅, ∅) = 1 := by
  simp [RootEdge487.modulus, primes, RootDecomp479.modulus]

/-! ### The tests, `bad` and `badRoot` -/

lemma test1_Xe (X : Data) (k : Kern) (G : Finset (Site (Xe X))) (r : ℝ) : Test1r (Xe X) k G r :=
  fun Dd hD => absurd hD (noOm_Xe X G Dd)

lemma test2_Xe (X : Data) (G : Finset (Site (Xe X))) (r : ℝ) : Test2r (Xe X) G r := by
  intro I hI
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · simp only [Finset.sum_empty]; exact (Real.exp_pos _).le
  · intro x _ _ Dd Dd' hD
    exact absurd hD (noOm_Xe X G Dd)

lemma not_bad_Xe (X : Data) (k : Kern) (G : Finset (Site (Xe X))) (r : ℝ) :
    ¬ bad (Xe X) k G r :=
  fun h => h ⟨test1_Xe X k G r, test2_Xe X G r⟩

lemma not_badRoot_Xe (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site (Xe X))) (r : ℝ) :
    ¬ badRoot (Xe X) k ν G r := not_bad_Xe X k G _

lemma not_test1_X0 (X : Data) (G : Finset (Site (X0 X))) (r : ℝ) : ¬ Test1r (X0 X) ku G r := by
  intro h
  have h1 := h 1 (om_X0 X G) (by norm_num) (by norm_num) 1 le_rfl (by norm_num)
  have h2 : dZ ((1:ℕ) * (1:ℕ) * r) ≤ 1/2 := abs_sub_round _
  norm_num at h1 h2
  linarith

lemma bad_X0 (X : Data) (G : Finset (Site (X0 X))) (r : ℝ) : bad (X0 X) ku G r :=
  fun h => not_test1_X0 X G r h.1

lemma badRoot_X0 (X : Data) (ν : ℤ) (G : Finset (Site (X0 X))) (r : ℝ) :
    badRoot (X0 X) ku ν G r := bad_X0 X G _

/-! ### Regions, lines and counts -/

lemma gEr_e1 (ν : ℤ) (A B s t0 r : ℝ) : gEr ν A B s t0 r e1 = (A * s, B * t0) := by
  simp [gEr, tau, e1]

lemma gEr_zero (ν : ℤ) (s t0 r : ℝ) (z : Vec) : gEr ν 0 0 s t0 r z = (0, 0) := by
  simp [gEr]

lemma region_Xe (X : Data) : region (Xe X) ku 1 1 1 (e1, ∅, ∅) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨-, -, h⟩
  exact not_badRoot_Xe X ku 1 ∅ q.2.2 h

lemma region_X0 (X : Data) : region (X0 X) ku 1 1 1 (e1, ∅, ∅) = rootBox := by
  ext ⟨s, t0, r⟩
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, badRoot_X0 X 1 ∅ r⟩
    obtain ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩, -⟩ := h
    show InW 1 1 (gEr 1 1 1 s t0 r e1)
    rw [gEr_e1]
    simp only [InW, one_mul, mul_one]
    exact ⟨hs1, hs2, ht1, ht2⟩

lemma region_X0_00 (X : Data) : region (X0 X) ku 1 0 0 ((1,1), ∅, ∅) = rootBox := by
  ext ⟨s, t0, r⟩
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, badRoot_X0 X 1 ∅ r⟩
    show InW 0 0 (gEr 1 0 0 s t0 r (1,1))
    rw [gEr_zero]
    simp [InW]

lemma linesAt_Xe (X : Data) : linesAt (Xe X) 1 (e1, ∅, ∅) (0,0) :=
  ⟨fun q hq => absurd hq (Finset.notMem_empty q), fun q hq => absurd hq (Finset.notMem_empty q)⟩

lemma count_Xe (X : Data) : count (Xe X) ku 1 1 1 (e1, ∅, ∅) = 0 := by
  unfold count
  rw [Finset.card_eq_zero, filter_eq_empty_iff']
  intro Q _ h
  rw [region_Xe] at h
  exact Set.notMem_empty _ h.1

lemma cof_bounds (Q : Vec) (h1 : 1 ≤ Q.1) : 0 ≤ cOf Q ∧ cOf Q < Q.1 := by
  unfold cOf
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

lemma count_X0 (X : Data) : count (X0 X) ku 1 1 1 (e1, ∅, ∅) = 24 := by
  unfold count
  rw [filter_true_of_mem', boxPts11_card]
  intro Q hQ
  rw [boxPts11, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hQ
  obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, -⟩ := hQ
  obtain ⟨hc0, hc1⟩ := cof_bounds Q ha1
  refine ⟨?_, ⟨fun q hq => absurd hq (Finset.notMem_empty q),
    fun q hq => absurd hq (Finset.notMem_empty q)⟩⟩
  rw [region_X0]
  have ha1' : (1:ℝ) ≤ (Q.1:ℝ) := by exact_mod_cast ha1
  have ha2' : (Q.1:ℝ) ≤ 16 := by exact_mod_cast ha2
  have hb1' : (1:ℝ) ≤ (Q.2:ℝ) := by exact_mod_cast hb1
  have hb2' : (Q.2:ℝ) ≤ 2 := by exact_mod_cast hb2
  have hc0' : (0:ℝ) ≤ (cOf Q:ℝ) := by exact_mod_cast hc0
  have hc1' : (cOf Q:ℝ) < (Q.1:ℝ) := by exact_mod_cast hc1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa using ha1'
  · simpa using ha2'
  · simpa using hb1'
  · simpa using hb2'
  · exact div_nonneg hc0' (by linarith)
  · rw [div_lt_one (by linarith)]; exact hc1'

lemma count_X0_00 (X : Data) : count (X0 X) ku 1 0 0 (e1, ∅, ∅) = 0 := by
  unfold count; rw [boxPts00]; simp

end PinsB514
end


-- 原模块 PinsC514
section
/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93), part C: the literal
empty-band `At` instance, `f`, `active`, the finite models and their integrals, `oneMass`, the
`K = 0` state count, `H`, `rootBound`, `boundary` and `BadCuts`. Proof only. -/

namespace PinsC514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory PinsA514 PinsB514

/-! ### The empty-band `At` instance, `f` and `active` -/

lemma exp_sixth_le : Real.exp 1 ^ (1/6 : ℝ) ≤ 2 := by
  rw [Real.exp_one_rpow, ← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma at_Xe (X : Data) : At F0 (Real.exp 1) (Xe X) rfl kz 2 2 := by
  have hL : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  refine ⟨?_, exp_sixth_le, exp_sixth_le⟩
  unfold RootHyp BHyp
  rw [hL]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show (∅ : Finset ℕ) = _
    symm
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [mem_filter'] at hp
    obtain ⟨hr, hpr, -⟩ := hp
    simp at hr
    have := hpr.two_le
    omega
  · intro i j h
    have hi : (i : ℕ) < 1 := i.isLt
    have hj : (j : ℕ) < 1 := j.isLt
    omega
  · intro i; simp
  · simp
  · simp
  · simp [BFirst]
  · intro i; simp
  · simp
  · rfl
  · intro x; simp
  · intro x _; rfl
  · rfl

lemma f_Xe (X : Data) : RootEdge487.f F0 (Xe X) rfl = 1 := by
  simp [RootEdge487.f, BFirst]

lemma not_active_Xe (X : Data) : ¬ active (Xe X) ku := by
  unfold active
  intro h; apply h
  intro G hG; exact absurd hG (not_isG_Xe X G)

lemma active_X0 (X : Data) : active (X0 X) ku := by
  unfold active
  intro h
  exact h ∅ (isG_X0 X ∅) 1 (om_X0 X ∅) ⟨by norm_num, by norm_num⟩

/-! ### Models, integrals and `oneMass` on `Xe`; the `kz` zeros on `X0` -/

lemma model_Xe (X : Data) (comp rev : Bool) (q : ℝ × ℝ × ℝ) :
    model (Xe X) ku 1 1 1 1 comp rev q = 0 := by
  rw [model, keys_Xe]; simp

lemma modelInt_Xe (X : Data) (comp rev : Bool) : modelIntegral (Xe X) ku 1 1 1 1 comp rev = 0 := by
  rw [modelIntegral]; simp only [model_Xe]; simp

lemma astate_Xe_empty (X : Data) : IsEmpty (AState (Xe X) 1 1) :=
  ⟨fun x => not_isG_Xe X x.1.2 x.2.1⟩

lemma oneMass_Xe (X : Data) (comp rev : Bool) : oneMass (Xe X) ku 0 1 1 1 1 comp rev = 0 := by
  have := astate_Xe_empty X
  simp [oneMass]

lemma arithK_kz (X : Data) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (comp rev : Bool) (s t : AState X A B) :
    arithK X kz L A0 ν A B comp rev s t = 0 := by
  cases comp <;> cases rev <;> simp [arithK, kNuRaw, kNuComp, PsiRawNu, PsiCompNu, envNu]

lemma oneMass_kz (X : Data) (comp rev : Bool) : oneMass (X0 X) kz 0 1 1 1 1 comp rev = 0 := by
  simp [oneMass, arithK_kz]

lemma inner_comp_rev (X : Data) : ∀ comp rev : Bool,
    model (Xe X) ku 1 1 1 1 comp rev (1,1,0) = 0 ∧
    modelIntegral (Xe X) ku 1 1 1 1 comp rev = 0 ∧
    oneMass (Xe X) ku 0 1 1 1 1 comp rev = 0 ∧
    oneMass (X0 X) kz 0 1 1 1 1 comp rev = 0 ∧
    (∀ s t : AState (X0 X) 1 1, arithK (X0 X) kz 0 1 1 1 1 comp rev s t = 0) :=
  fun comp rev => ⟨model_Xe X comp rev _, modelInt_Xe X comp rev, oneMass_Xe X comp rev,
    oneMass_kz X comp rev, fun s t => arithK_kz (X0 X) 0 1 1 1 1 comp rev s t⟩

/-! ### The `K = 0` states -/

/-- `AState X0 1 1` is `boxPts 1 1`: the only list of the empty site type is `∅`. -/
def astateEquiv (X : Data) : AState (X0 X) 1 1 ≃ {P : Vec // P ∈ boxPts 1 1} where
  toFun x := x.1.1
  invFun P := ⟨(P, ∅), isG_X0 X ∅, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  left_inv x := by
    have := site_X0_empty X
    obtain ⟨⟨P, G⟩, h⟩ := x
    have hG : G = ∅ := Finset.eq_empty_of_isEmpty G
    subst hG
    rfl
  right_inv P := rfl

lemma card_X0 (X : Data) : Nat.card (AState (X0 X) 1 1) = 24 := by
  rw [Nat.card_congr (astateEquiv X), Nat.card_eq_finsetCard, boxPts11_card]

lemma C_X0 (X : Data) : C (setup (X0 X)) = 1 := by
  have : IsEmpty (Fin (setup (X0 X)).K) := Fin.isEmpty'
  exact Fintype.prod_empty _

/-! ### The model of `X0`: it is the indicator of `rootBox` -/

lemma model_X0 (X : Data) (q : ℝ × ℝ × ℝ) (hq : q ∈ rootBox) :
    model (X0 X) ku 1 1 1 1 false false q = 1 := by
  have := site_X0_empty X
  rw [model, C_X0, one_pow, one_mul]
  rw [Finset.sum_eq_single_of_mem ((e1, ∅, ∅) : Key (X0 X)) (e1_mem_keys X)]
  · rw [weight_X0, region_X0]
    simp [density, densG, hq]
  · rintro ⟨⟨a, b⟩, G1, G2⟩ hp hne
    have hG1 : G1 = ∅ := Finset.eq_empty_of_isEmpty G1
    have hG2 : G2 = ∅ := Finset.eq_empty_of_isEmpty G2
    subst hG1 hG2
    have hab : (a, b) ∈ boxT 1 := by
      unfold keys at hp
      rw [mem_filter', Finset.mem_product, mem_filter'] at hp
      exact hp.1.1.1
    rw [boxT_one, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 1 := fun h => hne (by subst h; rfl)
      have hnot : q ∉ region (X0 X) ku 1 1 1 ((a, 0), ∅, ∅) := by
        rintro ⟨hq', hW, -⟩
        obtain ⟨⟨hs1, -⟩, -, -⟩ := hq'
        have h1 := hW.1
        simp [gEr, tau] at h1
        have ha0 : (a:ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
        nlinarith
      simp [hnot]
    · have hw : weight (X0 X) ku false false ((a, b), ∅, ∅) = 0 := by
        simp only [weight, edgeC_X0, DprodG, aprodG, bprodG]
        simp [modelK, PsiRaw, Count.det, e1, hb]
      simp [hw]

lemma measurableSet_rootBox : MeasurableSet rootBox :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

lemma vol_rootBox : volume rootBox = 15 := by
  change (volume.prod (volume.prod volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

lemma model_X0_pt (X : Data) : model (X0 X) ku 1 1 1 1 false false (1,1,0) = 1 :=
  model_X0 X _ ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩

lemma modelInt_X0 (X : Data) : modelIntegral (X0 X) ku 1 1 1 1 false false = 15 := by
  rw [modelIntegral, setIntegral_congr_fun measurableSet_rootBox (fun q hq => model_X0 X q hq)]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, vol_rootBox]
  norm_num

/-! ### `oneMass` on `X0` with `ku` -/

lemma goodA_X0 (X : Data) (ν : ℤ) (P : Vec) (G : Finset (Site (X0 X))) :
    ¬ GoodA (X0 X) ku ν P G := by
  rintro ⟨cP, dP, -, h1, -⟩
  exact not_test1_X0 X G _ h1

lemma det_box_aux :
    ∀ P ∈ (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter (fun z => Int.gcd z.1 z.2 = 1),
    ∀ P' ∈ (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter (fun z => Int.gcd z.1 z.2 = 1),
      P.1 * P'.2 - P.2 * P'.1 = 0 → P = P' := by
  decide

lemma det_box_eq (P P' : Vec) (hP : P ∈ boxPts 1 1) (hP' : P' ∈ boxPts 1 1) :
    Count.det P P' = 0 → P = P' := by
  rw [boxPts11] at hP hP'
  exact det_box_aux P hP P' hP'

lemma arithK_ku_X0 (X : Data) (s t : AState (X0 X) 1 1) :
    ‖arithK (X0 X) ku 0 1 1 1 1 false false s t‖ = if s = t then 1 else 0 := by
  have := site_X0_empty X
  show ‖kNuRaw (X0 X) ku 1 1 1 s t‖ = _
  rw [kNuRaw, ite_eq_left (show JoinedG (X0 X) (grpA s) (grpA t) from fun i => i.elim0), edgeC_X0]
  have hG : ∀ G : Finset (Site (X0 X)), G = ∅ := fun G => Finset.eq_empty_of_isEmpty G
  rw [hG (grpA s), hG (grpA t)]
  simp only [DprodG, aprodG, bprodG, Finset.inter_self, Finset.sdiff_self, Finset.prod_empty]
  have hst : s = t ↔ posA s = posA t := by
    constructor
    · intro h; rw [h]
    · intro h
      obtain ⟨⟨⟨P, hP⟩, G⟩, hs⟩ := s
      obtain ⟨⟨⟨P', hP'⟩, G'⟩, ht⟩ := t
      have h1 : G = ∅ := hG G
      have h2 : G' = ∅ := hG G'
      subst h1 h2
      simp only [posA] at h
      subst h
      rfl
  have hdet : Count.det (posA s) (posA t) = 0 ↔ posA s = posA t := by
    constructor
    · exact det_box_eq _ _ s.1.1.2 t.1.1.2
    · intro h; rw [h]; simp [Count.det]; ring
  by_cases h : s = t
  · rw [ite_eq_left h]
    have h' := hdet.mpr (hst.mp h)
    simp [PsiRawNu, envNu, h']
  · rw [ite_eq_right h]
    have h' : ¬ Count.det (posA s) (posA t) = 0 := fun hd => h (hst.mpr (hdet.mp hd))
    simp [PsiRawNu, envNu, h']

lemma oneMass_X0 (X : Data) : oneMass (X0 X) ku 0 1 1 1 1 false false = 24 := by
  rw [oneMass, C_X0]
  simp only [arithK_ku_X0, goodA_X0, ite_false, mul_one, one_pow, one_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [← @Nat.card_eq_fintype_card _ (EngineRoot.instFintypeAState (X0 X) 1 1), card_X0]
  norm_num

/-! ### `H`, `rootBound`, `boundary` and `BadCuts` -/

lemma H_Xe (X : Data) : RootEdge487.H (Xe X) 2 = 0 := by simp [RootEdge487.H]

lemma rootBound_Xe (X : Data) : rootBound (Xe X) ku 1 2 = 14 := by
  simp only [rootBound, H_Xe]
  norm_num

lemma boundary_Xe (X : Data) : boundary (Xe X) ku 1 2 0 = 10660 := by
  rw [boundary, rootBound_Xe]; norm_num

lemma badCuts_Xe (X : Data) : BadCuts (Xe X) ku 1 ∅ ∅ :=
  fun r r' _ _ _ => iff_of_false (not_badRoot_Xe X ku 1 ∅ r) (not_badRoot_Xe X ku 1 ∅ r')

lemma badCuts_X0 (X : Data) : BadCuts (X0 X) ku 1 ∅ ∅ :=
  fun r r' _ _ _ => iff_of_true (badRoot_X0 X 1 ∅ r) (badRoot_X0 X 1 ∅ r')

end PinsC514
end


-- 原模块 RootEdgeDefsProof514
section
/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93, RootEdgeDefs487.lean,
sha256 61c14e72...), assembled from the lemmas of PinsA514, PinsB514 and PinsC514 in the order of
the frozen statement. Proof only: no frozen definition is restated. -/

namespace RootEdgeDefsProof514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory
open PinsA514 PinsB514 PinsC514

theorem pins : RootEdge487.DefsPins := by
  unfold RootEdge487.DefsPins
  exact ⟨valid_F, not_valid_F, U_F, U_F', v_F, cp_F, size_kz, size_ku, sum_F, sum_F', u_F,
    alpha_val, CT_F, W_F, CM_F, D1_F, D2_F, CN_F, CB_F, D1_F0, D2_F0,
    mk_kp_ff, mk_kp_ft, mk_kp_tf, mk_kp_tt, mk_km_ff, mk_km_ft, mk_km_tf, mk_km_tt,
    mk_zero, mk_kuY, Q_set, Q_vol, Q_valid, cellUnion_Q, cellUnion_empty, Q0_pins, Q_not_valid,
    arithK_modes,
    fun X => ⟨at_Xe X, f_Xe X, not_active_Xe X, active_X0 X, lists_Xe X, lists_X0 X,
      keys_Xe X, keys_X0_card X, keys_X0_half X, keys_X0_neg X, rfl, rfl, rfl,
      weight_Xe X, weight_X0 X, densG_Xe X, density_Xe X, primes_Xe X, modulus_Xe X,
      not_bad_Xe X ku ∅ 0, not_badRoot_Xe X ku 0 ∅ 0, bad_X0 X ∅ 0, badRoot_X0 X 1 ∅ 0,
      region_Xe X, region_X0 X, linesAt_Xe X, count_Xe X, count_X0 X, count_X0_00 X,
      region_X0_00 X, inner_comp_rev X, card_X0 X, model_X0_pt X, modelInt_X0 X, oneMass_X0 X,
      H_Xe X, rootBound_Xe X, boundary_Xe X, badCuts_Xe X, badCuts_X0 X⟩⟩


end RootEdgeDefsProof514
end


-- 原模块 AuditRoot
section
/-! Outside audit of Root: the closed proofs applied in `uses` order. -/
namespace AuditRoot

theorem n6 : Engine.DefsPins := EnginePinsProof.pins
theorem n18 : EngineRoot.AnalyticEdgePins461 := EngineRoot.analyticEdges461
theorem n9 : EngineRoot.Pins := RootPinsProof.pins
theorem n19 : EngineRoot.EmptyScalePin461 := EngineRoot.emptyScale461
theorem n13 : EngineRoot.ZNonvac := RootNonvacProof.z n9
theorem n20 : EngineRoot.EmptyWindow461 := EngineRoot.emptyWindow461
theorem n14 : EngineRoot.ANonvac := RootANonvacProof.a
theorem n8 : EngineRoot.RootHypExact := EngineRoot.rootHypCertificate461
theorem n10 : EngineRoot.Z := RootZProof.target
theorem n12 : EngineRoot.A := RootAProof.A_holds
theorem n57 : RootDecomp479.AltPath := ModelPath484.altPath
theorem n58 : RootDecomp479.PathBound := PathProof483.pathBound
theorem n59 : RootDecomp479.ModelPath := ModelPath484.modelPath n57
theorem n111 : RootDecompPins492.Pins := RootDecompPinsProof492.pins
theorem n74 : RootDecomp479.ImZero := Rev489.imZero
theorem n61 : RootDecomp479.ArithPath := ArithPathProof496.arithPath n57
theorem n63 : RootDecomp479.PathClassMap := RootPathClassMap503.target
theorem n70 : RootDecomp479.VMeas := VMeasProof505.vmeas
theorem n72 : RootDecomp479.ModelIntegral := RV498.main n59 n70
theorem n64 : RootDecomp479.ClassAlgebra := ClassAlgebraProof504.algebra
theorem n65 : RootDecomp479.ClassPartition := ClassPartitionProof504.partition
theorem n103 : Rootcount.C := RootcountCopies507.target
theorem n66 : RootDecomp479.ClassEstimate := ClassEstimateFrom504.estimate n64 n65 n103
theorem n68 : RootDecomp479.GoodConst := GoodConstProof505.goodConst
theorem n69 : RootDecomp479.Sandwich := SandwichProof505.sandwich
theorem n71 : RootDecomp479.SlabEstimate := SlabProof506.slabEstimate n63 n66 n68 n69 n70
theorem n73 : RootDecomp479.PathMass := PathMassProof513.pathMass
theorem n75 : RootDecomp479.HypFacts := HF516.hypFacts
theorem n76 : RootDecomp479.Param := P523.param
theorem n15 : EngineRoot.R := RootR494.target n58 n61 n63 n72 n71 n73 n74 n75 n76 n20
theorem n127 : RootDecompPins492.Pins := RootDecompPinsProof492.pins
theorem n49 : RootDecomp479.DefsPins := RootDecompDefsProof500.pins
theorem n7 : Engine.B := EngineBRoot499.target
theorem n51 : Rootcount.BindingPins := Rootcount.binding_pins
theorem n67 : RootDecomp479.CountClasses := CountClassesProof504.countClasses n63 n64 n65 n66
theorem n94 : RootEdge487.BadSplit := RootEdgeProof509.badSplit
theorem n95 : RootEdge487.EmptyEdges := RootEdgeProof509.emptyEdges
theorem n96 : RootEdge487.BadRegularity := BadRegProof514.badRegularity
theorem n97 : RootEdge487.BadPullback := Pullback528.badPullback n96
theorem n106 : RootEdge487.ModelIntegralFormula := Integral528.n106_of_n96 n96
theorem n101 : RootEdge487.KernelSums := KernelSumsProof532.kernelSums
theorem n104 : RootEdge487.ListMass := ListProof524.listMass
theorem n107 : RootEdge487.ModelMajorant := ModelMajorantProof533.majorant n10 n101 n104
theorem n108 : RootEdge487.ModelBound := ModelBound528.n108_of_parts n7 n97 n106 n107 n104
theorem n114 : RootEdge487.ScaleFacts := ScaleFactsProof510.scaleFacts
theorem n115 : RootEdge487.StartFacts := StartFactsProof529.startFacts n114
theorem n116 : RootEdge487.GeometryEnvelopes := GeometryEnvelopeProof535.geometryEnvelopes n114
theorem n117 : RootEdge487.MassEnvelope := MassEnvelopeProof535.massEnvelope n114
theorem n119 : RootEdge487.Envelopes := EnvelopesProof522.envelopes n115 n116 n117
theorem n109 : RootEdge487.ArithmeticExpansion := AE519Main.arithmeticExpansion
theorem n110 : RootEdge487.BadBoundary := BoundaryProof524.badBoundary
theorem n112 : RootEdge487.RegionGrid := RG534.regionGrid
theorem n113 : RootEdge487.RegionCount := Rv526.regionCount_of n110 n112 n66
theorem n120 : RootEdge487.ErrorAbsorption := ErrorAbsorptionProof510.errorAbsorption
theorem n122 : RootEdge487.EdgeComparison := EdgeComparisonProof522.edgeComparison n109 n106 n113 n119 n120
theorem n16 : EngineRoot.E := RootEdgeAssembly507.target n94 n95 n108 n119 n122
theorem n123 : RootEdge487.EFromParts := RootEdgeAssembly507.assembly
theorem n99 : RootEdge487.ZFibres := RootEdgeProof509.zFibres n10
theorem n93 : RootEdge487.DefsPins := RootEdgeDefsProof514.pins


end AuditRoot
end

#print axioms AuditRoot.n12
#print axioms AuditRoot.n15
#print axioms AuditRoot.n16
